"""Check the source distribution, the claim map, and the release checksums."""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
import json
import os
import re
import sys
import unicodedata

import pymupdf as pdf
from lean import graph
from paper import inspect

ROOT = Path(__file__).resolve().parents[1]
MANIFEST = ROOT/'MANIFEST.sha256'
PDF = ROOT/'paper/critical.pdf'
TEXT = {'.tex', '.lean', '.py', '.toml', '.txt', '.json', '.md'}
SPECIAL = {'.gitattributes', '.gitignore', 'lean-toolchain'}
CREDIT = '由 **Gemini 4 Neon** 与 **GPT-6.3 Astra** 一起完成'
# Patterns apply to the entire distribution, including the checks themselves.
PATH = re.compile(r"(?i)(?:\b[A-Z]:(?!\\(?:(?:Q|C|Z|quad|d)\b|sum\b|sum_))[\\/]|[/\\](?:users|home|tmp)[/\\]|"
                  r"file:[/\\]{2}|\b(?:local[h]ost|127[.]0[.]0[.]1)\b)")
CONTACT = re.compile(r"(?i)(?:[a-z0-9._%+-]+@[a-z0-9.-]+\.[a-z]{2,}|"
                     r"\b(?:gh[pousr]_|github_pat_)[a-z0-9_]{16,}|"
                     r"\b\d{1,2}:\d\d:\d\d\b|"
                     r"\b\d+(?:\.\d+)?\s*(?:hours?|minutes?|seconds?)\b)")
BANNED = re.compile(r"\b(?:sorry|sorryAx|admit|axiom|unsafe|implemented_by|"
                    r"native_decide|extern|partial\s+def|mkSorry|set_option\s+debug\.skipKernelTC)\b")
HIDDEN = ('\u200b', '\u200c', '\u200d', '\ufeff', '\u202e', '\u2066', '\u2067', '\u2068')


def clean(s, name):
    t = unicodedata.normalize('NFKC', s)
    for pattern in PATH, CONTACT:
        match = pattern.search(t)
        if match:
            raise ValueError(f"Review {name} near offset {match.start()}.")
    assert not any(c in s for c in HIDDEN), name


def inventory():
    entries = {}
    for root, dirs, files in os.walk(ROOT):
        dirs[:] = [d for d in dirs if d not in ('.git', '.lake', '__pycache__')]
        assert all(not (Path(root)/d).is_symlink() for d in dirs)
        for name in files:
            p = Path(root)/name
            assert p.is_file() and not p.is_symlink(), name
            if p == MANIFEST:
                continue
            rel = p.relative_to(ROOT).as_posix()
            assert re.fullmatch(r'[a-zA-Z0-9_/.-]+', rel), rel
            data = p.read_bytes()
            if p != PDF:
                assert rel in SPECIAL or p.suffix in TEXT, rel
                assert data.endswith(b'\n') and b'\r' not in data and b'\0' not in data, rel
                s = data.decode('utf8')
                clean(s, rel)
                if p.suffix == '.lean':
                    assert not BANNED.search(s), rel
                if p.suffix == '.json':
                    json.loads(s)
            entries[rel] = sha256(data).hexdigest()
    return entries


def statements(files):
    read = lambda name: (ROOT/name).read_text(encoding='utf8')
    claims = read('paper/claims.tex')
    body = read('paper/main.tex')
    md = read('README.md')
    lean = read('Critical.lean')
    assert md.count(CREDIT) == 1
    assert body.count(r'\input{claims}') == 1
    assert body.index('Abstract and main theorems') < body.index(r'\input{claims}')
    assert set(re.findall(r'\\input\{([a-z]+)\}',body)) == {
        Path(k).stem for k in files if k.endswith('.tex') and k != 'paper/main.tex'}
    source = '\n'.join(read(k) for k in files if k.endswith('.tex'))
    labels = re.findall(r'\\label\{([^}]+)\}',source)
    keys = re.findall(r'\\refitem\{([^}]+)\}',source)
    for group in labels,keys:
        assert len(group)==len(set(group)), [s for s in group if group.count(s)>1]
    refs = re.findall(r'\\(?:ref|eqref|pageref|nameref)\{([^}]+)\}',source)
    assert set(refs)-set(labels) <= {'sec:#1'}
    assert {'sec:'+s for s in re.findall(r'\\entry\{(\w+)\}',source)} <= set(labels)
    cites = set(re.findall(r'(?<![\w^$])\[([A-Z][A-Za-z0-9]*)(?=[,\]])',source))
    assert cites <= set(keys), cites-set(keys)
    assert set(keys)-cites <= {'TV','EV','EZ','RV'}
    words = re.findall(r'^\\claim\{(\d+)\}\{(.+)\}$',claims,re.M)
    assert [i for i,s in words] == list('1234567')
    assert claims.strip().splitlines() == [r'\claim{'+i+'}{'+s+'}' for i,s in words]
    assert re.findall(r'^\*\*Theorem (\d+)\.\*\* (.+)$',md,re.M) == words
    assert re.findall(r'^/-- Theorem (\d+)\. (.+)$',lean,re.M) == words
    for i,s in words:
        phrase = '/-- Theorem '+i+'. '+s
        assert re.search(re.escape(phrase)+r'\n\nFormal scope: [^-].*? -/\ntheorem theorem'+
                         i+r'\b',lean,re.S)
    assert re.findall(r'^theorem theorem(\d+)\b',lean,re.M) == list('1234567')
    assert 'does not formalize the full' in md and 'not\nbeen formalized' in read('paper/verification.tex')
    for url in re.findall(r'\]\(([^)]*)\)', md):
        if url.startswith('https://'):
            continue
        if url.startswith('#'):
            assert ('\n## '+url[1:].replace('-',' ')+'\n') in md.lower()
            continue
        assert url in files or url == MANIFEST.name, url
    no_code = re.sub(r'(?s)```.*?```','',md)
    stripped = re.sub(r'\$\$\n[^$]+?\n\$\$|\$[^\n$]+\$(?!\w)','',no_code)
    assert '$' not in stripped and '```' not in no_code and '@@' not in no_code
    assert '25d68c071b4859f800ddbe07a3d51f37830104d2' in read('paper/references.tex')
    assert set(k for k in files if k.endswith('.lean')) == {
        s.relative_to(ROOT).as_posix() for name,s,imports in graph()} | {'audit/Kernel.lean'}
    print('Seven verbatim paper statements matched to README and scoped Lean quotations.')
    print(f'All {len(graph())} local Lean modules are reachable from the entry point.')


def document():
    text, urls, outline = inspect(PDF)
    clean('\n'.join(text+urls+[x[1] for x in outline]),'PDF text or links')
    with pdf.open(PDF) as doc:
        clean(str(doc.metadata), 'PDF properties')
        assert not doc.get_xml_metadata()
        for page in doc:
            assert not list(page.widgets())
        for x in range(1, doc.xref_length()):
            obj = doc.xref_object(x,compressed=False)
            clean(obj, f'PDF object {x}')
            assert not re.search(r'/(?:Launch|JavaScript|JS|EmbeddedFiles?)\b',obj)
            if '/OpenAction' in obj:
                assert x == doc.pdf_catalog()
                kind, destination = doc.xref_get_key(x, 'OpenAction')
                assert kind == 'array'
                assert re.fullmatch(rf'\[\s*{doc[0].xref} 0 R\s*/Fit\s*\]', destination)
            if not doc.xref_is_stream(x):
                continue
            stream = doc.xref_stream(x)
            # Include decoded streams and any readable strings in the embedded fonts.
            for piece in re.findall(rb'[\x20-\x7e]{8,}', stream):
                clean(piece.decode('ascii'), f'PDF stream {x}')
    print('Source, document properties, decoded streams and links passed screening.')


def main():
    if not __debug__:
        sys.exit("Enable assertions.")
    opts = ArgumentParser()
    opts.add_argument('--write',action='store_true',help='refresh the release manifest')
    args = opts.parse_args()
    files = inventory()
    statements(files)
    document()
    manifest = ''.join(f'{files[k]}  {k}\n' for k in sorted(files)).encode('ascii')
    if args.write:
        MANIFEST.write_bytes(manifest)
    assert MANIFEST.read_bytes() == manifest
    print(f'Manifest verified for {len(files)} files.')


if __name__ == '__main__':
    main()
