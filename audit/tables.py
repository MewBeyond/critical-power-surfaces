"""Translate the integer witnesses to Lean, or compare by default."""
from pathlib import Path
from argparse import ArgumentParser
import json

ROOT = Path(__file__).resolve().parents[1]


def vector(row):
    return '[' + ', '.join(str(x) for x in row) + ']'


def table(M):
    return '[\n      ' + ',\n      '.join(vector(row) for row in M) + ']'


def lean(key, a):
    n = len(a['r'])
    mass = 12*10**12 if key.startswith('side') else 4*10**6
    m = max(abs(x) for row in a['w'] for x in row)
    return f"""import Critical.Dual

/-! Integer certificate for {key}. See the exact translation in audit/tables.py. -/
namespace Critical.Dual

def {key} : Data {n} where
  tick i := ({vector(a['r'])} : List ℤ).getD i.val 0
  w i j := (({table([r[:-1] for r in a['w']])} : List (List ℤ)).getD i.val []).getD j.val 0
  last i := ({vector([r[-1] for r in a['w']])} : List ℤ).getD i.val 0
  q i j := (({table(a['q'])} : List (List ℤ)).getD i.val []).getD j.val 0
  t i j := (({table(a['t'])} : List (List ℤ)).getD i.val []).getD j.val 0
  scale := {a['d']}
  cap := {m}

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem {key}_valid : check {key} {mass} := by decide +kernel

theorem {key}_free {{x : Fin {n} → ℝ}} (hx : fits {key} x) :
    Free x {mass} := certified {key}_valid hx

end Critical.Dual
"""


def verify(update=False):
    d = json.loads((ROOT/'audit/duals.json').read_text(encoding="utf8"))
    for key, data in d.items():
        f = ROOT/'Critical'/(key.capitalize()+'.lean')
        if update:
            f.write_text(lean(key, data), encoding="utf8", newline="\n")
        assert f.read_text(encoding="utf8") == lean(key, data)
    print("Lean integer tables match all six certificates.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions.")
    ap = ArgumentParser()
    ap.add_argument('--update', action='store_true')
    verify(ap.parse_args().update)
