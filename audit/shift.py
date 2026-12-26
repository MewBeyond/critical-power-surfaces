"""Kummer class ranks from branch valuations, including non-disjoint translates."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import prod
from sympy import symbols, expand, cancel


def rank(a, p):
    a = [list(r) for r in a]
    n = 0
    for j in range(len(a[0])):
        pivot = next((i for i in range(n, len(a)) if a[i][j] % p), None)
        if pivot is None:
            continue
        a[n], a[pivot] = a[pivot], a[n]
        inverse = pow(a[n][j], -1, p)
        a[n] = [t * inverse % p for t in a[n]]
        for i, r in enumerate(a):
            if i != n and r[j]:
                a[i] = [(x-r[j]*y) % p for x, y in zip(r, a[n])]
        n += 1
    return n


def components(vertices, edges):
    remaining = set(vertices)
    c = 0
    while remaining:
        c += 1
        todo = [remaining.pop()]
        while todo:
            u = todo.pop()
            for v, w in edges:
                if v == u and w in remaining:
                    todo.append(w)
                    remaining.remove(w)
                if w == u and v in remaining:
                    todo.append(v)
                    remaining.remove(v)
    return c


def cover(k, centers):
    # Independent generators rho,tau (ratio sqrt(5)/2), or a,zeta*a.
    offsets = [[(-1, 0), (1, 0)], [(0, -1), (0, 1)]] if k == 2 else [
        [(1, 0), (0, 1), (-1, -1)]]
    edges = [[(x+i, y+j) for i, j in e] for x, y in centers for e in offsets]
    vertices = sorted(set().union(*map(set, edges)))
    b, m = len(vertices), len(centers)
    mat = [[int(v in e) for v in vertices] for e in edges]
    r = rank(mat, k)
    assert r == (b-components(vertices, edges) if k == 2 else m)
    if k == 2:
        sums = [tuple((x+y) % 2 for x, y in zip(mat[i], mat[i+1]))
                for i in range(0, 2*m, 2)]
        assert len(set(sums)) == m and all(sum(s) == 4 for s in sums)
    N = k**r
    d = 4 if k == 2 else 3
    assert d**m % N == N % d == 0
    genus = 1 + Q(N*(b*(k-1)-2*k), 2*k)
    assert genus.denominator == 1
    return b, d**m//N, N, int(genus), 3*m*N//d


def check():
    A, C = symbols("A C")
    values = [i*i*A+C for i in [1, 3, 5, 7]]
    u, v, w, z = values
    assert expand(w-3*v+2*u) == expand(z-6*v+5*u) == 0
    assert cancel(prod(values)/A**4-prod(i*i+C/A for i in (1, 3, 5, 7))) == 0
    a, b, c, d = (1, 9, 25, 49)
    t = Q((a-c)*(b-d), (a-d)*(b-c))
    j = 256*(1-t+t*t)**3/(t*t*(1-t)**2)
    assert t == Q(5, 4) and j == Q(148176, 25)
    assert cover(2, [(1, 0), (1, 2), (0, 1), (2, 1)]) == (9, 2, 128, 161, 384)
    assert cover(3, [(0, 0), (1, -1)]) == (5, 1, 9, 7, 18)
    tests = 0
    for k in [2, 3]:
        for m in range(2, 6):
            for centers in combinations(product(range(3), repeat=2), m):
                cover(k, centers)
                tests += 1
    print(f"Shifted covers: j = {j}, both collision examples and {tests} grid checks.")


if __name__ == "__main__":
    check()
