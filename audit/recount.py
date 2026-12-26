"""Independent point counts and polynomial checks for the Picard audit.

No monic-polynomial enumeration, companion matrices or FLINT ranks here.
For p^2 evaluate at x+y sqrt(d) using its norm to the prime field.
All the polynomial operations below are elementary modular integer arithmetic.
"""
from itertools import combinations
from math import comb, prod
from picard import (ELL as L, POWER, counts, polynomial, hyperelliptic, bound,
                    orbits, primitive_root, isprime, real_class, centered)


def trace_pair(T, a, k, p, infinity):
    """Return the first two Euler coefficients, then the inverse-character pair."""
    u, v = int(primitive_root(p)), int(primitive_root(L))
    d = next(t for t in range(2, p) if pow(t, (p-1)//2, p) == p-1)
    wp = pow(u, (p-1)//k, p)
    wl = pow(v, (L-1)//k, L)
    emb = {pow(wp, j, p): pow(wl, j, L) for j in range(k)}
    chi = [0]+[emb[pow(x, (p-1)//k, p)] for x in range(1, p)]
    anti = [pow(x, k-1, L) for x in chi]
    ans = []
    poles = [(i, e) for i, e in zip(T, a, strict=True) if e]
    for r in (1, 2):
        A = B = infinity
        for x in range(p):
            for y in range(1 if r == 1 else p):
                value = 1
                for i, e in poles:
                    w = (x-i if r == 1 else (x-i)**2-d*y*y)
                    value = value*pow(w, e, p) % p
                A += chi[value]
                B += anti[value]
        ans.append((A % L, B % L))
    return [[1, h, ((h*h+g)*pow(2, -1, L)) % L]
            for h, g in zip(*ans, strict=True)]


def trim(a):
    while a and a[-1] % L == 0:
        a.pop()
    return [v % L for v in a]


def divrem(a, b):
    a = a[:]
    q = [0]*max(0, len(a)-len(b)+1)
    inv = pow(b[-1], -1, L)
    while len(a) >= len(b):
        j = len(a)-len(b)
        q[j] = a[-1]*inv % L
        for i in range(len(b)):
            a[i+j] -= q[j]*b[i]
        a = trim(a)
    return trim(q), a


def common(a, b):
    while b:
        a, b = b, divrem(a, b)[1]
    return [(v*pow(a[-1], -1, L)) % L for v in a]


def dot(a, b, f):
    z = [0]*(len(a)+len(b))
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            z[i+j] += x*y
    return divrem(trim(z), f)[1]


def power_x(f):
    base, out, e = [0, 1], [1], POWER
    while e:
        if e & 1:
            out = dot(out, base, f)
        base = dot(base, base, f)
        e //= 2
    return out


def power_separates(f):
    xp = power_x(f)
    leaders = {}
    u = [1]
    for i in range(len(f)-1):
        t = u[:]
        while t and len(t) in leaders:
            w = leaders[len(t)]
            t = trim([a-t[-1]*b for a, b in zip(t, w, strict=True)])
        if not t:
            return False
        leaders[len(t)] = [a*pow(t[-1], -1, L) % L for a in t]
        u = dot(u, xp, f)
    return True


def wedge(H):
    """Power sums of pair products followed by Newton identities."""
    d = len(H)-1
    degree = comb(d, 2)
    s = [d]
    for j in range(1, 2*degree+1):
        z = j*H[j] if j <= d else 0
        z += sum(H[t]*s[j-t] for t in range(1, min(d+1, j)))
        s.append(-z % L)
    pairs = [(s[j]**2-s[2*j])*pow(2, -1, L) % L for j in range(degree+1)]
    g = [1]
    for j in range(1, degree+1):
        u = sum(g[i]*pairs[j-i] for i in range(j))
        g.append(-u*pow(j, -1, L) % L)
    return g[::-1]


def multiplicity(H, p):
    f = H[::-1]
    if len(common(f, trim([i*f[i] for i in range(1, len(f))]))) > 1:
        return None
    g = wedge(H)
    w = power_x(g)
    assert w
    w[0] -= pow(p, POWER, L)
    w = trim(w)
    n = 0
    while True:
        b = common(g, w)
        if len(b) == 1:
            return n
        g, rest = divrem(g, b)
        n += len(b)-1
        assert not rest


def compare_tables(genus_two, records):
    """Read every printed witness and orbit count directly from the TeX source."""
    from collections import Counter, defaultdict
    from pathlib import Path
    import re

    source = (Path(__file__).resolve().parents[1]/'paper/reduction.tex').read_text(encoding='utf8')
    tables = re.findall(r'\\begin\{tabular\}.*?\\midrule(.*?)\\bottomrule', source, re.S)
    assert len(tables) == 3

    def rows(table):
        for line in table.strip().splitlines():
            if '&' in line:
                assert line.endswith(r'\\')
                yield [x.strip().strip('$') for x in line[:-2].split('&')]

    def pair(cell):
        assert re.fullmatch(r'\(-?\d+,-?\d+\)', cell)
        return tuple(map(int, cell[1:-1].split(',')))

    ledger = Counter()
    ledger[2, 4, 1] = comb(8, 4)
    ledger[2, 8, 2] = 1
    binary = {}
    for T, tests in genus_two:
        if len(T) == 6 and len({i+j for i, j in zip(T, reversed(T))}) == 1:
            assert any(p in (13, 17, 29) for p, *_ in tests)
            ledger[2, 6, 2] += 1
        else:
            key = 'B' if len(T) == 5 else ''.join(map(str, T))
            binary[key] = {(p, c): (a, b) for p, c, a, b in tests}
            if key != 'B':
                ledger[2, 6, 1] += 1
    for support, left, right in rows(tables[0]):
        x, y = pair(left), pair(right)
        assert x[1] != y[1]
        for word in support.split(','):
            key = word.strip('\\ ')
            tests = binary.pop(key)
            assert x in tests and y in tests
            if key == '012346':
                assert tests[x] == tests[y] == (4, 6)
    assert not binary

    cubic = defaultdict(dict)
    minima = {}
    for a, p, H, r in records:
        minima[a] = min(minima.get(a, r), r)
        if (len(a) == 6 and all(i+j == 3 for i, j in zip(a, reversed(a)))
                and r == 2 and power_separates(H[::-1])):
            key = ''.join(map(str, a))
            cubic[key][p, real_class(H, p)] = (centered(H[1]), centered(H[2]))
    reduced = set()
    for word, left, right, ab, cd in rows(tables[1]):
        tests = cubic.pop(word)
        x, y = pair(left), pair(right)
        assert x[1] != y[1] and tests[x] == pair(ab) and tests[y] == pair(cd)
        reduced.add(tuple(map(int, word)))
    assert not cubic and len(reduced) == 4

    assert set(minima) == set(orbits(6, 3)+orbits(5, 5))
    for a, r in minima.items():
        if a in reduced:
            assert r == 2
            r = 1
        ledger[3 if len(a) == 6 else 5, sum(bool(i) for i in a), r] += 1
    printed = Counter()
    k = None
    for exponent, support, size, *counts0 in rows(tables[2]):
        if exponent:
            k = int(exponent)
        assert k and len(counts0) == 3 and int(size) == sum(map(int, counts0))
        for rank, count in enumerate(counts0):
            key = k, int(support), rank
            assert key not in printed and int(count) == ledger[key]
            printed[key] = int(count)
    assert printed == ledger and len(printed) == 24
    print("Printed reduction tables agree with both counts: 25 pairs of witnesses and 8 rows.")


def verify(collect=False):
    assert isprime(L)
    number = reliable = 0
    genus_two = []
    records = []
    for T in [*combinations(range(8), 6), (0, 1, 9, 25, 49)]:
        pair = []
        for p in (11, 13, 17, 19, 23, 29, 31, 37, 41):
            H = hyperelliptic(T, p)
            h, g = trace_pair(T, [1]*len(T), 2, p, int(len(T) == 6))
            assert H[:3] == h == g
            n = multiplicity(H, p)
            assert n == bound(H, p)
            number += 1
            if n == 2 and power_separates(H[::-1]):
                pair.append((p, real_class(H, p), centered(H[1]), centered(H[2])))
                reliable += 1
        assert pair
        shape = len(T) == 6 and all(x+y == T[0]+T[-1] for x, y in zip(T, T[::-1]))
        assert len(set(t[1] for t in pair)) >= (1 if shape else 2)
        genus_two.append((T, pair))
    for n, k, primes in [(6, 3, (7, 13, 19, 31, 37, 43, 61)), (5, 5, (11, 31))]:
        cases = orbits(n, k)
        for p in primes:
            cache = counts(n, k, p, cases)
            for a in cases:
                h, g = trace_pair(range(n), a, k, p, 1)
                H = polynomial(cache, a, p, k)
                if H is None:
                    continue
                assert H[:3] == h
                degree = len(H)-1
                for j in range(3):
                    assert (H[degree-j]*p**j-H[-1]*g[j]) % L == 0
                r = multiplicity(H, p)
                assert r == bound(H, p)
                number += 1
                if r is None:
                    continue
                if k == 3 and all(i+j == 3 for i, j in zip(a, a[::-1])) and r == 2:
                    assert h == g and degree == 4
                    assert power_separates(H[::-1]) == (bound(H, p, distinct=True) == 2)
                    if power_separates(H[::-1]):
                        reliable += 1
                records.append((a, p, H, r))
    print("Independent prime and quadratic-field counts with polynomial tests:", number)
    print("Genus-two witnesses with distinct powered eigenvalues:", reliable)
    compare_tables(genus_two, records)
    if collect:
        return genus_two, records


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions.")
    verify()
