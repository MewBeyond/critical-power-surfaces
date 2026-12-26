"""Rebuild and inspect the A4 paper. No network is needed on a warm cache."""
from argparse import ArgumentParser
from io import BytesIO
from pathlib import Path
import os
import re
import shutil
import subprocess
import tempfile
import unicodedata
from xml.sax.saxutils import escape

from fontTools.cffLib import CFFFontSet
import pymupdf as pdf
from pypdf import PdfReader

ROOT = Path(__file__).resolve().parents[1]
PAPER = ROOT/'paper'
FILE = PAPER/'critical.pdf'
CIDS = {4270: "由", 4304: "与", 4162: "一", 3087: "起", 3739: "完", 1262: "成"}
CREDIT = "由Gemini4Neon与GPT-6.3Astra一起完成"


def convert(src, dst):
    """Supply a missing Fandol ToUnicode map after checking the embedded CIDs."""
    with pdf.open(src) as doc:
        contents = [page.read_contents() for page in doc]
        fonts = {item[0] for page in doc for item in page.get_fonts()}
        for xref in sorted(fonts):
            if doc.xref_get_key(xref, 'ToUnicode')[0] != 'null':
                continue
            name, kind, typ, data = doc.extract_font(xref)
            assert name.endswith('+FandolSong-Regular-Identity-H') and typ == 'Type0'
            assert kind == 'cid' and doc.xref_get_key(xref, 'Encoding')[1] == '/Identity-H'
            f = CFFFontSet()
            f.decompile(BytesIO(data), None)
            assert {int(c[3:]) for c in f[f.fontNames[0]].charset
                    if c.startswith('cid')} == set(CIDS)
            rows = '\n'.join(f'<{k:04X}> <{ord(v):04X}>' for k,v in sorted(CIDS.items()))
            program = f"""/CIDInit /ProcSet findresource begin
12 dict begin
begincmap
/CIDSystemInfo << /Registry (Adobe) /Ordering (UCS) /Supplement 0 >> def
/CMapName /ProgressionsUnicode def
/CMapType 2 def
1 begincodespacerange
<0000> <FFFF>
endcodespacerange
{len(CIDS)} beginbfchar
{rows}
endbfchar
endcmap
CMapName currentdict /CMap defineresource pop
end
end
"""
            key = doc.get_new_xref()
            doc.update_object(key, '<<>>')
            doc.update_stream(key, program.encode('ascii'))
            doc.xref_set_key(xref, 'ToUnicode', f'{key} 0 R')
        info = int(doc.xref_get_key(-1, 'Info')[1].split()[0])
        for key in ('Author','CreationDate','ModDate','Creator','Producer'):
            doc.xref_set_key(info, key, 'null')
        doc.save(dst, no_new_id=True)
    with pdf.open(dst) as doc:
        assert [page.read_contents() for page in doc] == contents


def inspect(path):
    with pdf.open(path) as doc:
        assert not doc.is_encrypted and not doc.is_repaired and not doc.embfile_names()
        assert all(not doc.metadata[k] for k in ['author', 'creationDate', 'modDate'])
        assert doc.metadata['title'] == 'Quadratic progressions at the three critical exponents'
        toc = doc.get_toc()
        assert len(toc) >= 60 and all(1 <= x[2] <= len(doc) for x in toc)
        assert toc[0][1] == "Abstract and main theorems"
        dest = doc.resolve_names()
        ext = set()
        fonts = set()
        text = []
        for p in doc:
            assert abs(p.rect.width-210*72/25.4) < 0.05
            assert abs(p.rect.height-297*72/25.4) < 0.05
            assert not p.get_images()
            words = p.get_text("words")
            assert words and all(69 < x0 < x1 < p.rect.width-69 and
                                 23 < y0 < y1 < p.rect.height-22
                                 for x0,y0,x1,y1,*_ in words), p.number+1
            txt = p.get_text()
            assert len(txt) > 380 and '??' not in txt, (p.number+1, len(txt), txt[:72])
            assert all(c != '\ufffd' and unicodedata.category(c) not in ['Co','Cn']
                       for c in txt)
            text.append(txt)
            fonts.update(i[0] for i in p.get_fonts())
            for link in p.get_links():
                if link['kind'] == pdf.LINK_URI:
                    uri = link['uri']
                    assert uri.startswith("https://") and ' ' not in uri
                    ext.add(uri)
                else:
                    assert 0 <= link['page'] < len(doc)
                    if 'nameddest' in link:
                        assert dest[link['nameddest']]['page'] == link['page']
        assert sum('/lean/ComparatorChallenges/' in url for url in ext) == 8
        assert CREDIT in ''.join(text[0].split())
        for xref in fonts:
            assert doc.extract_font(xref)[3]
            assert doc.xref_get_key(xref, 'ToUnicode')[0] == 'xref'
        reader = PdfReader(path, strict=True)
        assert len(reader.pages) == len(doc)
        assert CREDIT in ''.join(reader.pages[0].extract_text().split())
        print(f"A4 PDF: {len(doc)} pages, {len(toc)} bookmarks, {len(fonts)} mapped fonts, "
              f"{len(ext)} unique external links.")
        return text, sorted(ext), toc


def build(update=False, offline=True):
    with tempfile.TemporaryDirectory(dir=ROOT, prefix='.paper-') as tmp:
        base = Path(tmp)
        src = base/'source'
        src.mkdir()
        for f in PAPER.glob('*.tex'):
            shutil.copyfile(f, src/f.name)
        env = dict(os.environ, SOURCE_DATE_EPOCH='1782864000')
        if os.name == 'nt':
            # Keep the font cache under the scratch directory.
            fonts = escape((Path(env['WINDIR'])/'Fonts').as_posix())
            config = base/'fontconfig.xml'
            (base/'font-cache').mkdir()
            config.write_text(f'<fontconfig><dir>{fonts}</dir>'
                              '<cachedir>../font-cache</cachedir></fontconfig>',encoding='utf8')
            env['FONTCONFIG_FILE'] = str(config)
        cmd = ['tectonic','--keep-logs']
        if offline:
            cmd.append('--only-cached')
        r = subprocess.run([*cmd, 'main.tex'], cwd=src, env=env, capture_output=True)
        out = (r.stdout+r.stderr).decode('utf8', errors='replace')
        if r.returncode:
            raise RuntimeError(out[-1300:])
        log = (src/'main.log').read_text(encoding='utf8', errors='replace')
        matches = re.findall(r'^.*(?:warning:|warning |overfull|underfull|missing character|^! ).*$',
                             log+'\n'+out, re.M | re.I)
        assert not matches, matches
        print("TeX build passed with no errors, warnings or box diagnostics.")
        built = base/'mapped.pdf'
        convert(src/'main.pdf',built)
        signatures = inspect(built)
        if update:
            built.replace(FILE)
        else:
            assert signatures == inspect(FILE)
            with pdf.open(built) as first, pdf.open(FILE) as second:
                assert [p.read_contents() for p in first] == [p.read_contents() for p in second]
            print("Rebuild matches the released text, outline, links and page streams.")


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Enable assertions.")
    ap = ArgumentParser()
    ap.add_argument('--write', action='store_true', help='replace the paper after checking')
    ap.add_argument('--compare', action='store_true', help='compare a fresh build')
    ap.add_argument('--fetch', action='store_true', help='allow missing TeX packages')
    args = ap.parse_args()
    if args.write or args.compare:
        build(args.write, not args.fetch)
    else:
        inspect(FILE)
