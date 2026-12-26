"""Integer witnesses excluding short relations on rounded real vectors.

Generate candidate bases only with --propose. The verifier reads the stored
matrices and multiplies them over the integers without using an LLL oracle.
"""
from argparse import ArgumentParser
import json

from flint import fmpz_mat as Z, arb as R
from polygons import polygon, HERE


def identity(n):
    return Z([[int(i == j) for j in range(n)] for i in range(n)])


def rows(M):
    return [[int(x) for x in row] for row in M.tolist()]


def propose(r):
    n = len(r)
    A = Z([row+[x] for row, x in zip(rows(identity(n)), r)])
    V, U = A.lll(transform=True)
    G = V*V.transpose()
    d = int(G.det())
    W, den = (G.inv()*d*V).numer_denom()
    assert den == 1
    Q, den = U.transpose().inv().numer_denom()
    if den == -1:
        Q = -Q
    assert abs(den) == 1
    return dict(d=d, r=r, w=rows(W), q=rows(Q), t=rows(U.transpose()))


def check(C, bound):
    r, d = C["r"], C["d"]
    W, Q, T = (Z(C[k]) for k in ("w", "q", "t"))
    I = identity(len(r))
    A = Z([row+[x] for row, x in zip(rows(I), r)])
    assert W*A.transpose() == d*Q and T*Q == I
    peak = max(abs(int(v)) for v in W.entries())
    assert 0 < 2*bound*peak < d
    return d//peak


def datasets(k):
    ls, u = polygon(k)
    assert len(ls) == {2: 6, 3: 5, 5: 4}[k]
    assert 2 < u < 64
    assert 65*3**10 < 4*10**6
    print(f"k={k}   lengths " + "  ".join(t.str(13, radius=False) for t in ls)
          + "   trace " + u.str(13, radius=False))
    yield f"side{k}", ls, 12*10**12
    yield f"trace{k}", [u**i for i in range(12)], 4*10**6


def verify(generate=False):
    path = HERE/'duals.json'
    db = {} if generate else json.loads(path.read_text(encoding='utf8'))
    # A subdivision into at most 42 chambers, each with fewer sides.
    for n in (4, 5, 6):
        assert (2*10**12+1)**n > (42*n*2*10**12+1)**(n-1)
    for k in (2, 3, 5):
        for name, entries, bound in datasets(k):
            if generate:
                r = [int((z*10**84+R(1)/2).floor().unique_fmpz()) for z in entries]
                db[name] = propose(r)
            data = db[name]
            for z, x in zip(entries, data['r'], strict=True):
                assert abs(z*10**84-x) < 1
            gap = check(data, bound)
            print(f"  {name}   D/max|W| >= {gap} > {2*bound}")
    assert len(db) == 6
    if generate:
        path.write_text(json.dumps(db, indent=1)+"\n", encoding="ascii")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions.")
    parser = ArgumentParser()
    parser.add_argument("--propose", action="store_true")
    verify(parser.parse_args().propose)
