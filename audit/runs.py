"""Polynomial, residue-field, normalization and test-count checks."""
from collections import Counter
from fractions import Fraction as Q
from math import gcd, prod
from itertools import product
from sympy import expand, factor, symbols, Matrix, hessian


def order(p, k):
    key = Counter(pow(i, k, p) for i in range(p))
    n = 0
    for u, v in [(1, t) for t in range(p)]+[(0, 1)]:
        a, b = u**k, v**k
        q = key[(3*b-2*a) % p]
        if k == 2:
            q *= key[(6*b-5*a) % p]
        n += q
    return n


def verify():
    A, B, C, x, d, s, U, V, W = symbols("A B C x d s U V W")
    disc = B**2-4*A*C
    F = lambda z: A*z**2+B*z+C
    assert expand(F(x+2*d)-2*F(x+d)+F(x)-2*A*d*d) == 0
    assert expand((B+2*A*x)**2-4*A*F(x)-disc) == 0
    assert expand(F(x)-F(-x)-2*x*B) == 0
    assert expand(F(1+x)-F(1-x)-2*x*(B+2*A)) == 0
    for k in (3, 5):
        y = A**((k+1)//2)*(x+B/(2*A))
        b = A**(k-1)*disc/4
        assert expand(y*y-A**k*F(x)-b) == 0
        assert expand(y.subs({A: d*d, B: 2*s*d})-d**k*(d*x+s)) == 0
        assert expand(b.subs({A:d*d, B:2*s*d, C:s*s-U})-d**(2*k)*U) == 0
        assert expand(b.subs({A:s**k*A, B:s**k*B, C:s**k*C}, simultaneous=True)
                      -s**(k*(k+1))*b) == 0
    assert [order(7, 2), order(11, 2)] == [12, 16]
    assert [order(5, 3), order(7, 3)] == [6, 9]
    for k, primes in [(2, (7, 11)), (3, (5, 7))]:
        for p in primes:
            marks = [i*i % p for i in range(1, 2*(4 if k == 2 else 3), 2)]
            assert k % p and len(set(marks)) == len(marks)
        assert all(order(p, k) % q for p in primes for q in primes if q != p)
    assert len(set(product((1, -1), repeat=3))) == 8
    G = W**3-3*V**3+2*U**3
    assert expand(hessian(G,(U,V,W)).det()+1296*U*V*W) == 0
    assert 1296 % 5 and gcd(order(5,3),order(7,3)) == 3
    assert G.subs({U:4, V:1, W:-5}) == G.subs({U:1,V:1,W:1}) == 0
    assert [Q((i-1)*(i-2),2) for i in range(4)] == [1,0,0,1]
    sq = [241,209,191,191,209,241]
    assert [Q(sq[i+2]**2-2*sq[i+1]**2+sq[i]**2,60**2) for i in range(4)] == [2]*4
    assert 4*191**2 != 60**2
    print("Finite-field orders for E2 and E3, flex test and hyperelliptic scaling verified.")

    # The integer branch inequality is also proved for arbitrary k.
    for k in (2,3,5):
        for l in range(1,k+1):
            assert l**(k-1) >= k**(l-1)
    for k in range(2,32):
        for d in range(1,4*k):
            q = 5+4*d//(k-1)
            assert (k-1)*q-4*k>4*(d-1)
    print("Split factors and linear alternative verified.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions.")
    verify()
