"""A second auxiliary prime for each necessary Frobenius obstruction.

Choose a finite field where the characteristic polynomial of the
individual character splits. A short list of roots suffices to check the
upper bound by scalar powers. The Lean input consists of the two Euler
coefficient histograms (or rational coefficients), not eigenvalue estimates.
"""
from functools import cache
from itertools import combinations, product
from pathlib import Path
from argparse import ArgumentParser
from math import prod
from sympy import primerange, primitive_root, factorint
from flint import nmod_poly
from picard import orbits, counts, polynomial, bound, hyperelliptic, real_class
from picard import POWER, centered

ROOT = Path(__file__).resolve().parents[1]
SPECIAL = {(3, '011211'), (3, '112110'), (5, '12421'), (5, '13231'),
           (5, '11332'), (5, '14433')}


@cache
def primes(k):
    return [(int(q), pow(int(primitive_root(q)), (q-1)//k, q))
            for q in primerange(401, 4000) if q % k == 1]


def yield_coeff(v, A, B, p, q, z):
    # For a rational genus-two quotient A,B are one-entry signed coefficients.
    if len(A) == 1:
        a, b = A[0], B[0]
        return [1, a % q, b % q, a*p % q, p*p % q]

    def h(t):
        a = (1+sum(x*pow(t, i, q) for i, x in enumerate(A))) % q
        b = (a+sum(x*pow(t, i, q) for i, x in enumerate(B))) % q
        return [1, a, b]

    F = h(z)
    G = h(pow(z, -1, q))
    i = next((i for i in range(v-2, 3) if G[i]), None)
    if i is None:
        return None
    det = F[v-i]*pow(p, i, q)*pow(G[i], -1, q) % q
    F.extend(det*G[v-j]*pow(p, j-v, q) % q for j in range(3, v+1))
    assert all((F[v-i]*p**i-F[v]*G[i]) % q == 0 for i in range(3))
    return F


def split(k, key, p, A, B, v, limit, rigid):
    for q, z in primes(k):
        F = yield_coeff(v, A, B, p, q, z)
        if F is None:
            continue
        r = sorted(int(x) for x, _ in nmod_poly(F[::-1], q).roots())
        if len(r) != v:
            continue
        powers = [pow(x, POWER, q) for x in r]
        if rigid and len(set(powers)) < v:
            continue
        if sum((x*y-pow(p, POWER, q)) % q == 0 for x,y in combinations(powers, 2)) != limit:
            continue
        # Recover the coefficients from the split factors, independently.
        C = [1]
        for x in r:
            C = [(u-x*w) % q for u,w in zip(C+[0], [0]+C)]
        assert C == F
        return (k, list(key), p, q, z, A, B, r, limit, rigid)
    raise ArithmeticError((k, key, p))


def specimens():
    rows = []
    for T in [*combinations(range(8), 6), (0, 1, 9, 25, 49)]:
        symmetric = len(T) == 6 and all(x+y == T[0]+T[-1] for x,y in zip(T,T[::-1]))
        seen = set()
        for p in (11,13,17,19,23,29,31,37,41):
            H = hyperelliptic(T, p)
            if bound(H, p, distinct=True) != 2 or real_class(H,p) in seen:
                continue
            seen.add(real_class(H,p))
            rows.append(split(2, T, p, [centered(H[1])], [centered(H[2])], 4, 2, True))
            if symmetric or len(seen) == 2:
                break
        assert len(seen) == (1 if symmetric else 2)
    for n,k,ps in [(6,3,[7,13,19,31,37,43,61]), (5,5,[11,31])]:
        cases = [a for a in orbits(n,k) if sum(x != 0 for x in a) > 4]
        hist = {p:counts(n,k,p,cases) for p in ps}
        for a in cases:
            rigid = k == 3 and all(x+y == 3 for x,y in zip(a,a[::-1]))
            v = sum(x != 0 for x in a)-2
            r = 2 if rigid else int((k, ''.join(map(str,a))) in SPECIAL)
            seen = set()
            for p, M in hist.items():
                H = polynomial(M,a,p,k)
                if bound(H,p,distinct=rigid) != r:
                    continue
                if rigid:
                    if real_class(H,p) in seen:
                        continue
                    seen.add(real_class(H,p))
                else:
                    seen.add(0)
                rows.append(split(k,a,p,M[a,1],M[a,2],v,r,rigid))
                if not rigid or len(seen) == 2:
                    break
            assert len(seen) == (2 if rigid else 1)
    assert len(rows) == 50+30+11+4+51
    return rows


def literal(row):
    return "  ⟨" + ", ".join(str(x).lower() for x in row) + "⟩"


def source(rows):
    txt = """import Critical.Spectrum

/-! Split polynomial witnesses for the finite reductions. This file is
generated deterministically by audit/split.py. -/
namespace Critical.Spectrum

"""
    for i in range(0,len(rows),8):
        txt += f"def rows{i//8} : List Witness := [\n"
        txt += ",\n".join(literal(r) for r in rows[i:i+8]) + "]\n\n"
        txt += f"""set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
theorem valid{i//8} : rows{i//8}.all Witness.valid = true := by decide +kernel

"""
    t = [f"rows{i//8}" for i in range(0,len(rows),8)]
    txt += "def ledger := " + " ++ ".join(t) + "\n\n"
    txt += "theorem validated : ledger.all Witness.valid = true := by\n"
    txt += "  simp only [ledger,List.all_append,"+",".join("valid"+s[4:] for s in t)+",Bool.and_self]\n\n"
    txt += "end Critical.Spectrum\n"
    return txt


def verify(update=False):
    rows = specimens()
    f = ROOT/'Critical'/'SpectrumData.lean'
    if update:
        f.write_text(source(rows), encoding='utf8', newline='\n')
    assert f.read_text(encoding='utf8') == source(rows)
    print(f"Split auxiliary field tests: {len(rows)} witnesses, "
          f"{len(set(a[3] for a in rows))} primes, maximum {max(a[3] for a in rows)}.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions.")
    ap = ArgumentParser()
    ap.add_argument("--update", action="store_true")
    verify(ap.parse_args().update)
