"""Geometric Picard numbers via cyclic quotients.

All Galois-orbit counts, Hodge dimensions and Frobenius tests use integers.
No computation of periods, numerical factorization or Tate conjecture is used.
The good-reduction arguments and the lower bounds are proved in the paper.
"""
from itertools import combinations, product
from collections import Counter
from math import comb, gcd, lcm, prod
from sympy import isprime, primitive_root, factorint, totient
from flint import nmod_mat, nmod_poly

ELL = 1000000021
POWER = 720720
assert isprime(ELL) and (ELL-1) % 30 == 0
# phi(h)^2 >= h/2, so h <= 288 if phi(h) <= 12.
assert lcm(*(h for h in range(1, 289) if totient(h) <= 12)) == POWER


def orbits(n, k):
    return [a for a in product(range(k), repeat=n)
            if sum(a) % k == 0 and sum(bool(v) for v in a) >= 4
            and next(v for v in a if v) == 1]


def hodge(a, j, k):
    s = sum(j*i % k for i in a)
    assert s % k == 0
    return s//k-1


def expand(a):
    return ''.join(map(str, a))


def counts(n, k, p, cases):
    """Euler product through degree two. Zero-weight marks are unramified."""
    assert isprime(p) and p > n-1 and p % k == 1
    t = [-1]*p
    g = int(primitive_root(p))
    for e in range(p-1):
        t[pow(g, e, p)] = e % k
    answer = {}
    for j in [1, 2]:
        V = Counter()
        for c in product(range(p), repeat=j):
            row = tuple(t[(pow(i, j, p)+sum(b*i**l for l, b in enumerate(c))) % p]
                        for i in range(n))
            V[row] += 1
        for a in cases:
            cols = [i for i, x in enumerate(a) if x]
            N = [0]*k
            for row, multiplicity in V.items():
                if all(row[i] >= 0 for i in cols):
                    N[sum(row[i]*a[i] for i in cols) % k] += multiplicity
            answer[a, j] = N
    return answer


def polynomial(A, a, p, k):
    """P(T)=det(1-T Frob) reduced at one split auxiliary place."""
    d = sum(bool(t) for t in a)-2
    assert 2 <= d <= 4
    z = pow(int(primitive_root(ELL)), (ELL-1)//k, ELL)
    assert pow(z, k, ELL) == 1 and z != 1

    def first_two(w):
        c = [1]
        for j in (1, 2):
            c.append((c[-1]+sum(v*pow(w, i, ELL)
                                 for i, v in enumerate(A[a, j]))) % ELL)
        return c

    H = first_two(z)
    K = first_two(pow(z, -1, ELL))
    if d > 2:
        # h_(d-i) = h_d conjugate(h_i) / p^i by duality.
        i = next((i for i in range(d-2, 3) if K[i]), None)
        if i is None:
            return None
        det = H[d-i]*pow(p, i, ELL)*pow(K[i], -1, ELL) % ELL
        H += [det*K[d-j]*pow(p, j-d, ELL) % ELL for j in range(3, d+1)]
    if not H[-1]:
        return None
    for i in range(3):
        assert (H[d-i]*p**i-H[d]*K[i]) % ELL == 0
    return H


def bound(H, p, *, distinct=False):
    """Upper bound on dimension of finite-order eigenspaces after twist."""
    if H is None:
        return None
    f = nmod_poly(list(reversed(H)), ELL)
    if f.gcd(f.derivative()).degree() != 0:
        return None
    d = len(H)-1
    M = nmod_mat([[(-H[d-i] if j == d-1 else int(i == j+1)) % ELL
                  for j in range(d)] for i in range(d)], ELL)
    assert M.charpoly() == f
    F = M**POWER
    if distinct:
        fp = F.charpoly()
        if fp.gcd(fp.derivative()).degree() != 0:
            return None
    pairs = list(combinations(range(d), 2))
    W = nmod_mat([[int(F[i, u]*F[j, v]-F[i, v]*F[j, u])
                   for u, v in pairs] for i, j in pairs], ELL)
    Id = nmod_mat([[int(i == j) for j in pairs] for i in pairs], ELL)
    return len(pairs)-(W-Id*pow(p, POWER, ELL)).rank()


def centered(x):
    return (x+ELL//2) % ELL-ELL//2


def real_class(H, p):
    a, b = map(centered, H[1:3])
    assert a*a <= 16*p and abs(b) <= 6*p and 12*p < ELL
    assert H[3] == a*p % ELL and H[4] == p*p % ELL
    d = a*a-4*(b-2*p)
    assert d > 0
    return prod(u for u, v in factorint(d).items() if v % 2)


def hyperelliptic(T, p):
    """Genus two. In the degree-five model infinity is ramified."""
    assert len(T) in (5, 6) and len(set(j % p for j in T)) == len(T)
    chi = [-1]*p
    chi[0] = 0
    for u in range(1, p):
        chi[u*u % p] = 1
    a = sum(prod(chi[(i-x) % p] for x in T) for i in range(p))+int(len(T) == 6)
    b = sum(prod(chi[(x*x+i*x+j) % p] for x in T)
            for i, j in product(range(p), repeat=2)) + a*int(len(T) == 6)
    return [1, a % ELL, b % ELL, p*a % ELL, p*p % ELL]


def squares(verbose):
    split = []
    generic = []
    for T in [*combinations(range(8), 6), (0, 1, 9, 25, 49)]:
        seen = {}
        for p in [11, 13, 17, 19, 23, 29, 31, 37, 41]:
            H = hyperelliptic(T, p)
            if bound(H, p, distinct=True) == 2:
                seen.setdefault(real_class(H, p), p)
            if len(seen) == 2:
                break
        if len(T) == 6 and all(u+v == T[0]+T[-1] for u, v in zip(T, reversed(T))):
            assert seen and set(seen) == {1}
            split.append(T)
        else:
            assert len(seen) == 2, (T, seen)
            generic.append(T)
        if verbose:
            print("  branch", T, "square class to prime", seen)
    assert len(split) == 8 and len(generic) == 21
    out = 1+comb(8, 4)+2*len(split)+(len(generic)-1)+2
    assert out == 109
    print("  squares: 70 four-sets, 8 split and 20 other six-sets, full set contributes 2.")
    return out


def triples_map():
    # For t=-2,-1,0,1,2 put z=2/t. z^3-3z has critical
    # values 2,-2 and infinity. The output records ramified pullback weights.
    a = []
    for t in (-2, -1, 0, 1, 2):
        if t == 0:
            a.append(3)
        else:
            z = 2//t
            v = z**3-3*z
            assert abs(v) == 2
            a.append((1 if v == -2 else 3)*(2 if abs(z) == 1 else 1) % 5)
    assert expand(a) == "11332"
    assert expand([3*i % 5 for i in reversed(a)]) == "14433"


def triangle(a, k):
    key = expand(a)
    if k == 5 and key in ("11332", "14433"):
        return (1, 3, 1) if key == "11332" else (3, 4, 3)
    b = [j for j in a if j]
    assert len(b) == 5 and b == b[::-1]
    assert [i for i, j in enumerate(a) if j] in [list(range(5)), list(range(1, 6))]
    return (b[0], b[1], b[2]*pow(2, -1, k) % k)


def odd(n, k, verbose):
    cases = orbits(n, k)
    t = {a: (99, 0) for a in cases}
    real = {}
    primes = {3: (7, 13, 19, 31, 37, 43, 61), 5: (11, 31)}[k]
    for p in primes:
        A = counts(n, k, p, cases)
        for a in cases:
            H = polynomial(A, a, p, k)
            up = bound(H, p)
            if up is None:
                continue
            t[a] = min(t[a], (up, p))
            if (k == 3 and 0 not in a and all(i+j == 3 for i, j in zip(a, a[::-1]))
                    and up == 2 and bound(H, p, distinct=True) == 2):
                real.setdefault(a, {}).setdefault(real_class(H, p), p)
    assert max(r[0] for r in t.values()) < 99
    T = Counter()
    for a, (b, p) in t.items():
        size = sum(bool(x) for x in a)
        if verbose:
            print(" ", expand(a), "upper bound", b, "at", p, real.get(a, ""))
        if size == 4:
            assert b == int(all(hodge(a, j, k) == 1 for j in range(1, k)))
        elif size == 5 and b:
            target = triangle(a, k)
            assert b == 1 and all(hodge(a, j, k)-hodge(target, j, k) == 1
                                  for j in range(1, k))
        elif size == 6 and b:
            assert b == 2 and a in real and len(real[a]) >= 2
            b = 1
        else:
            assert b == 0
        T[size, b] += 1
    rank = 1+(k-1)*sum(b*c for (_, b), c in T.items())
    print(f"  k={k}: orbit counts (support, rank per character)", dict(sorted(T.items())))
    assert rank == {3: 103, 5: 197}[k]
    return rank


def verify(verbose=False):
    triples_map()
    for n, k in ((8, 2), (6, 3), (5, 5)):
        X = orbits(n, k)
        dims = [sum(bool(j) for j in a)-2 for a in X]
        b2 = 1+(k-1)*sum(comb(d, 2) for d in dims)
        pg = sum(comb(hodge(a, j, k), 2) for a in X for j in range(1, k))
        assert (b2, pg) == {2: (254, 31), 3: (403, 53), 5: (873, 124)}[k]
        rho = squares(verbose) if k == 2 else odd(n, k, verbose)
        print(f"  X({n},{k})  b2={b2}  pg={pg}  geometric Picard rank={rho}")


if __name__ == "__main__":
    from sys import argv
    if not __debug__:
        raise SystemExit("Enable assertions.")
    verify("--verbose" in argv)
