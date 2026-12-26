"""Run every mathematical audit with assertions enabled, in a fresh interpreter."""
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent

if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Enable assertions.")
    jobs = ('geometry', 'duals', 'indicial', 'tables', 'picard', 'recount',
            'split', 'jets', 'runs', 'extensions', 'shift', 'strata', 'torsion',
            'correspondences', 'orbits', 'moment', 'windows')
    for job in jobs:
        print(f"\n[{job}]", flush=True)
        subprocess.run([sys.executable, '-B', '-X', 'utf8', f'{job}.py'],
                       cwd=HERE, check=True)
    print(f"\nAll {len(jobs)} mathematical audits passed.")
