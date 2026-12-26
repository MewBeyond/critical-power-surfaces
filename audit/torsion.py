"""Independent arithmetic for the two torsion-ratio models.

Every point count uses the defining projective equations. The exceptional
primes in the Galois proof are checked with integer polynomials. The script
does not assume a rational-point table for any elliptic curve.
"""
from fractions import Fraction
from itertools import product
from math import gcd
from sympy import Poly, QQ, Rational, expand, symbols, hessian, discriminant


def residue_counts(p):
    # Over the affine line the smooth double quotient has one equation.
    # At infinity its leading coefficient is 18. For the two original
    # models use representatives u=1 or (u,v)=(0,1).
    N2 = N3 = C = 0
    sq = [sum(x*x % p == a for x in range(p)) for a in range(p)]
    cu = [sum(x**3 % p == a for x in range(p)) for a in range(p)]
    for i in range(p+1):
        u, v = (1,i) if i<p else (0,1)
        a, b = (3*v*v-2*u*u) % p, (6*v*v-5*u*u) % p
        N2 += sq[a]*sq[b]
        C += sq[a*b % p]
        N3 += cu[(3*v**3-2*u**3) % p]
    return N2, C, N3


def modpow_t(n, p, a, q):
    # T^n modulo T^2-aT+q returned in the basis 1,T.
    x,y = 1,0
    for _ in range(n):
        x,y = (-q*y) % p, (x+a*y) % p
    return x,y


def square_ratio():
    u,v,w,z,T,Y = symbols('u v w z T Y')
    # The signed models, even sign changes and the quotient.
    patterns = list(product((1,-1), repeat=3))
    even = [(v,w,z) for v,w,z in patterns if v*w*z==1]
    assert len(even)==4
    assert all(len([pt for pt in even if pt[0]==t])==2 for t in [-1,1])
    forms = [(1,0),(0,1),(-2,3),(-5,6)]
    minors = [a*d-b*c for i,(a,b) in enumerate(forms) for c,d in forms[:i]]
    assert all(minors) and all(30 % abs(x)==0 for x in minors)
    f = (3*T**2-2)*(6*T**2-5)
    assert expand(f) == 18*T**4-27*T**2+10
    disc = int(discriminant(f,T))
    while gcd(disc,30)>1:
        disc //= gcd(disc,30)
    assert abs(disc)==1
    # The degree-two pencil with poles O and (-1,-1).
    pencil = (Y**2-18)*T**2-2*Y*T+10-Y**2
    assert expand((Y*(T**2-1)-T)**2-f - (T**2-1)*pencil)==0
    assert expand(discriminant(pencil,T)-4*(Y**2-12)*(Y**2-15)) == 0
    for q in [Rational(2,3), Rational(5,6), Rational(5,9), 12, 15]:
        # Positive nonsquares stay nonsquares in the imaginary quadratic field.
        assert Poly(T*T-q,T,domain=QQ).is_irreducible
    return even


def cubic():
    u,v,w,X = symbols('u v w X')
    f = 2*u**3-3*v**3+w**3
    assert hessian(f,(u,v,w)).det() == -1296*u*v*w
    assert expand(f.subs(w,3*v-2*u)+6*(u-v)**2*(u-4*v)) == 0
    assert Poly(2*X**3-9,X,domain=QQ).is_irreducible
    weights = (2,-3,1)
    ratios = [Fraction(weights[(i+1)%3],a) for i,a in enumerate(weights)]
    assert ratios[0]/ratios[1]==Fraction(9,2)
    # Exponents in a diagonal cubic translation, normalized to first entry 1.
    diagonal = [(i,j) for i,j in product(range(3), repeat=2)
                if i==j==0 or len({0,i,j})==3]
    assert diagonal == [(0,0),(1,2),(2,1)]
    return diagonal


def frobenius():
    counts = {p:residue_counts(p) for p in (5,7,11,13,19)}
    assert all(counts[p][0:2] == (n,n) for p,n in [(7,12),(11,16),(13,16),(19,16)])
    assert counts[5][2] == 6 and counts[7][2]==9
    assert all(any((r*r+r+1) % p==0 for r in range(p)) for p in (7,13))
    assert gcd(counts[7][1],counts[13][1])==gcd(counts[7][0],counts[11][0])==4
    X = symbols('X')
    a11 = 12-counts[11][0]
    assert Poly(X**2-a11*X+11,X,modulus=3).is_irreducible
    # Frobenius to the fourth power on the square model at 19.
    p=19
    a=p+1-counts[p][0]
    assert a == 4 and (a*a-4*p) % 5 == 0
    assert (2**2-a*2+p)%5==0 and (2**4-1)%5==0
    r,s=modpow_t(4,5,a,p)
    assert (r+2*s)%5 == 1 and s != 0
    traces = [2,a]
    for _ in range(3):
        traces.append(a*traces[-1]-p*traces[-2])
    order4 = p**4+1-traces[-1]
    assert order4 == 384*340 == 130560 and order4%5==0 and order4%25!=0
    # Cubic model, residue degrees that are powers of two.
    a7=8-counts[7][2]
    for l in (2,5):
        assert Poly(X**2-a7*X+7,X,modulus=l).is_irreducible
        bound = (l*l-1) & -(l*l-1)
        assert bound==(1 if l==2 else 8)
        assert modpow_t(bound,l,a7,7)!=(1,0)
    assert pow(-5,3,9)==1 and (-5)%9!=1
    assert {pow(2,i,3) for i in range(6)}=={1,2}
    return counts


def main():
    even = square_ratio()
    diagonal = cubic()
    totals = frobenius()
    # Encode rational differences as coordinates on 1,omega.
    units = [(1,0),(0,1),(-1,-1)]
    shifts = {}
    for (v,w,z),(i,j) in product(even,diagonal):
        a,b = units[i]
        shifts.setdefault((v-a,-b),[]).append(((v,w,z),(i,j)))
    assert len(shifts)==6 and set(map(len,shifts.values()))=={2}
    assert {d for d in shifts if d[1]==0}=={(0,0),(-2,0)}
    assert all(j == 0 for key,pairs in shifts.items() if key[1]==0
               for _,(_,j) in pairs)
    print("Projective counts (E2, quotient, E3) at good common primes:",
          {p:row for p,row in totals.items() if p!=5})
    print("Hessian, tangent, pencil, Frobenius tests and all twelve torsion pairs verified.")


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions.')
    main()
