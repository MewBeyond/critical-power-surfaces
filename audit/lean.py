"""One-worker, resumable Lean check against an installed mathlib build."""
import argparse
import ctypes
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
PIN = (ROOT/'lean-toolchain').read_text(encoding='utf8').strip().split(':v')[-1]
LOCK = ROOT/'lake-manifest.json'
CACHE = ROOT/'.lake'/'audit'
os.environ['LEAN_NUM_THREADS'] = '1'


def gate():
    if os.name != 'nt':
        return
    # Use native Windows counters. Leave the cache usable on a busy host.
    cmd = ['powershell.exe', '-NoProfile', '-Command',
           '(Get-Process -Name lean -ErrorAction SilentlyContinue | Measure-Object).Count']
    count = int(subprocess.check_output(cmd, encoding='ascii').strip())
    class Memory(ctypes.Structure):
        _fields_ = [('length',ctypes.c_uint32),('load',ctypes.c_uint32),
                    ('total',ctypes.c_uint64),('available',ctypes.c_uint64),
                    ('rest',ctypes.c_uint64*5)]
    status = Memory()
    status.length = ctypes.sizeof(status)
    if not ctypes.windll.kernel32.GlobalMemoryStatusEx(ctypes.byref(status)):
        raise OSError("Cannot determine free memory")
    mib = status.available//2**20
    print(f"Preflight: {count} Lean workers, {mib} MiB free.", flush=True)
    if count >= 3 or mib < 5120:
        print("Busy host. Rerun the same command to resume.")
        raise SystemExit(75)


def graph():
    src = {'Critical': ROOT/'Critical.lean'}
    for path in (ROOT/'Critical').rglob('*.lean'):
        src['.'.join(path.relative_to(ROOT).with_suffix('').parts)] = path
    order = []
    visiting = set()
    done = set()

    def visit(name):
        if name in done:
            return
        if name in visiting or name not in src:
            raise ValueError(f"Invalid dependency {name}")
        visiting.add(name)
        imports = re.findall(r'^import (\S+)',src[name].read_text(encoding='utf8'),re.M)
        for dep in imports:
            if dep.split('.')[0] == 'Critical':
                visit(dep)
            elif not dep.startswith('Mathlib.'):
                raise ValueError(dep)
        visiting.remove(name)
        done.add(name)
        order.append((name,src[name],imports))

    visit('Critical')
    if done != set(src):
        raise ValueError(f"Unreachable modules: {set(src)-done}")
    return order


def check(math, fresh):
    lean = shutil.which('lean')
    if not lean:
        raise SystemExit('Lean must be installed.')
    manifest = json.loads(LOCK.read_text(encoding='utf8'))
    pins = {p['name']:p['rev'] for p in manifest['packages']}
    if math is None:
        pkgs = ROOT/'.lake'/'packages'
        math = pkgs/'mathlib'
    else:
        math = math.resolve()
        pkgs = math/'.lake'/'packages'
    if not (math/'lean-toolchain').is_file():
        raise SystemExit("Install the pinned dependencies and cache first.")
    if (math/'lean-toolchain').read_text().strip() != 'leanprover/lean4:v'+PIN:
        raise SystemExit('Incorrect dependency toolchain.')
    dependencies = json.loads((math/'lake-manifest.json').read_text(encoding='utf8'))
    if any(pins.get(x['name']) != x['rev'] for x in dependencies['packages']):
        raise SystemExit('Dependency lock mismatch.')
    roots = [math]+[pkgs/x['name'] for x in dependencies['packages']]
    libraries = [p/'.lake'/'build'/'lib'/'lean' for p in roots]
    if not libraries[0].is_dir():
        raise SystemExit('Missing mathlib cache.')
    os.environ['LEAN_PATH'] = os.pathsep.join(str(p) for p in [CACHE,*libraries]
                                             if p == CACHE or p.is_dir())
    CACHE.mkdir(parents=True,exist_ok=True)
    gate()
    version = subprocess.check_output([lean,'--version'],cwd=ROOT,encoding='utf8')
    if 'version '+PIN+',' not in version:
        raise SystemExit(f"Expected Lean {PIN}.")
    print(f"Checking with Lean {PIN}, mathlib {pins['mathlib']}.")
    digests = {}
    order = graph()
    args = [lean, '-j1','-s65536','-DautoImplicit=false','-DwarningAsError=true']
    for name,src,imports in order:
        rel = src.relative_to(ROOT)
        obj = (CACHE/rel).with_suffix('.olean')
        record = obj.with_suffix('.sha256')
        stamp = hashlib.sha256(LOCK.read_bytes()+version.encode()+src.read_bytes()+
                               ''.join(digests.get(x,'') for x in imports).encode()).hexdigest()
        digests[name] = stamp
        if not fresh and obj.exists() and record.exists():
            expected = stamp+':'+hashlib.sha256(obj.read_bytes()).hexdigest()
            if record.read_text(encoding='ascii') == expected:
                continue
        obj.parent.mkdir(parents=True,exist_ok=True)
        gate()
        print(f"Checking {name}", flush=True)
        subprocess.run([*args, str(rel), '-o', str(obj)], cwd=ROOT, check=True)
        record.write_text(stamp+':'+hashlib.sha256(obj.read_bytes()).hexdigest(), encoding='ascii')
    gate()
    subprocess.run([*args, 'audit/Kernel.lean'], cwd=ROOT,check=True)
    print(f"All {len(order)} project modules and the kernel audit passed.")


if __name__ == '__main__':
    ap = argparse.ArgumentParser()
    ap.add_argument('--mathlib', type=Path, help='a separate pinned mathlib checkout with its cache')
    ap.add_argument('--fresh', action='store_true', help='recheck each source even if cache matches')
    opts = ap.parse_args()
    check(opts.mathlib, opts.fresh)
