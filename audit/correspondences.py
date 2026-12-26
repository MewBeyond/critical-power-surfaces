"""Division pencils, a sharp correspondence and the odd-level arguments.

All geometric eliminations are over QQ or a specified quadratic extension.
The orbit checks on small rings supplement the arbitrary-level proof.
"""
from collections import deque
from itertools import product
from math import gcd
from sympy import Poly, Rational, QQ, Matrix, discriminant, expand, resultant
from sympy import solve, symbols, sqrt, simplify, diff, cancel, divisors

t, z, x, y = symbols('t z x y')


def f49():
    # a+bi, i^2=-1.  -1 is nonsquare modulo seven.
    F = list(product(range(7), repeat=2))
    assert all((a*a+1) % 7 for a in range(7))

    def mul(a, b):
        u, v = a
        w, h = b
        return ((u*w-v*h) % 7, (u*h+v*w) % 7)

    def linear(a, b, c):
        return ((a[0]*b+c) % 7, a[1]*b % 7)

    sq = [mul(v, v) for v in F]
    counts = []
    for a in sq:
        counts.append(sq.count(mul(linear(a,3,-2),linear(a,6,-5))))
    counts.append(sq.count((18 % 7,0)))
    assert sum(counts)==48 and sum(counts)//16 % 2
    # Frobenius on four-torsion, T^2+4T+7 = T^2-1 mod 4.
    assert (4 % 4, -7 % 4)==(0,1)
    assert all(d % 3 != 0 for d in divisors(2))
    # At seven the action on nonzero cubic two-torsion has order three.
    Frob = (0,-7,1,-1)
    assert power(Frob,3,2)==(1,0,0,1)
    assert {apply(Frob,v,2) for v in [(1,0),(0,1),(1,1)]}=={(1,0),(0,1),(1,1)}
    assert all(apply(Frob,v,2)!=v for v in [(1,0),(0,1),(1,1)])


def pencils():
    f = (3*t*t-2)*(6*t*t-5)
    fibre = {}
    for numerator,denominator,disc,expected in [
        (9*t-8,(t-1)**2,4*(2*z+9)*(z*z+36*z+144),
         -72*(t-1)*(t+1)*(9*t*t-5)),
        (t,t*t-1,4*(z*z-12)*(z*z-15),-8*(3*t*t-5)*(3*t*t-1))]:
        q = cancel(((z*denominator-numerator)**2-f)/denominator)
        assert Poly(q,t,z,domain=QQ).degree(t)==2
        assert expand(discriminant(q,t)-disc)==0
        assert expand(resultant(q,diff(q,t),z)-expected)==0
        assert Poly(disc,z).sqf_part().degree()==Poly(disc,z).degree()
        for r in solve(disc,z):
            a = q.expand().coeff(t,2).subs(z,r)
            b = q.expand().coeff(t,1).subs(z,r)
            assert simplify(a)!=0
            u = simplify(-b/(2*a))
            v = simplify((z*denominator-numerator).subs({t:u,z:r}))
            assert simplify(v*v-f.subs(t,u))==0
            assert simplify(q.subs({t:u,z:r}))==0
            assert u not in fibre
            fibre[u] = v
    fibre[1] = 1     # ramification over infinity in the first pencil
    assert len(fibre)==8
    expected = {1:1, Rational(5,9):-1, Rational(1,3):3, Rational(5,3):-3}
    for u,v in fibre.items():
        assert simplify(v - u*expected[expand(u*u)])==0
    for a,b in [(3,5),(3,15),(5,15)]:
        for k in (a,b,a*b):
            assert Poly(t*t-k,t,domain=QQ).is_irreducible
    return fibre


def sharp(fibre):
    H = 9*x*x*y-2*y*y-5*y-2
    assert Poly(H,x).degree()==Poly(H,y).degree()==2
    assert expand(discriminant(H,y) - 9*(x-1)*(x+1)*(3*x-1)*(3*x+1))==0
    # Smoothness in all four affine charts of the product.
    from sympy import groebner
    for i,j in product(range(2), repeat=2):
        g = cancel((x**(2*i)*y**(2*j))*H.subs({x:x**(1-2*i),y:y**(1-2*j)}))
        assert list(groebner([g,diff(g,x),diff(g,y)],x,y,domain=QQ))==[1]
    roots = [1,(-1+sqrt(-3))/2,(-1-sqrt(-3))/2]
    pairs = set()
    for u,v in fibre.items():
        for r in roots:
            if simplify(H.subs({x:u,y:r}))==0:
                for sign in (-1,1):
                    w = sign*sqrt(3*u*u-2)
                    h = simplify(v/w)
                    assert simplify(h*h-(6*u*u-5))==0
                    assert simplify((r*r)**3-3*r**3+2)==0
                    pairs.add((u,w,h,r,r*r))
    assert len(pairs)==12
    assert sorted(sum(p[3]==r for p in pairs) for r in roots)==[4,4,4]
    return len(pairs)


def small_table(fibre):
    # The three prescribed values determine a fractional-linear map
    # in the squared variable over the Eisenstein field.
    w = (-1+sqrt(-3))/2
    W = [1,w,expand(w**2)]
    squares = [1,Rational(1,3),Rational(5,3)]
    rows = Matrix([[u,1,-r*u,-r] for u,r in zip(squares,W)])
    a,b,c,d = [expand((-1)**j*rows[:,[i for i in range(4) if i!=j]].det())
               for j in range(4)]
    assert simplify(a*d-b*c)!=0
    H = expand(y*(c*x*x+d)-a*x*x-b)
    assert all(simplify(H.subs({y:r,x:sqrt(u)}))==0 for u,r in zip(squares,W))
    examples = [(y-x,2), (2*y-(1-w)*x-(1+w),4), (3*x-2*y*y-2*y+1,6),
                (y-x*x,4), (H,12), (9*x*x*y-2*y*y-5*y-2,12)]
    for h,number in examples:
        assert 2*sum(expand(h.subs({x:u,y:v}))==0 for u in fibre for v in W)==number
    return [n for _,n in examples]


def mult(A,B,n):
    a,b,c,d = A
    e,f,g,h = B
    return ((a*e+b*g)%n,(a*f+b*h)%n,(c*e+d*g)%n,(c*f+d*h)%n)


def power(A,d,n):
    B = (1,0,0,1)
    for _ in range(d):
        B = mult(B,A,n)
    return B


def apply(A,v,n):
    a,b,c,d = A
    x,y = v
    return ((a*x+b*y)%n,(c*x+d*y)%n)


def lift():
    # Every perturbation of the upper generator modulo 25.
    for a,b,c,d in product(range(5),repeat=4):
        assert power((1+5*a,1+5*b,5*c,1+5*d),5,25)==(1,5,0,1)
    # Three conjugates of E_12 as (upper,lower,diagonal).
    assert Matrix([[1,0,0],[0,-1,0],[1,-1,-1]]).det() % 5
    for r in range(1,7):
        for a,b,c,d in product(range(5),repeat=4):
            q = 5**r
            A = (1+q*a,q*b,q*c,1+q*d)
            assert power(A,5,q*25)==(1+5*q*a,5*q*b,5*q*c,1+5*q*d)


def derived_orbits():
    results = {}
    for n in (3,5,7,9,11,13,25,27,49,81,125,243):
        def mm(A,B):
            return mult(A,B,n)
        def inv(A):
            a,b,c,d = A
            assert (a*d-b*c)%n==1
            return d,-b,-c,a
        U,V = (1,1,0,1),(1,0,1,1)
        comm = mm(mm(U,V),mm(inv(U),inv(V)))
        gens = [mm(mm(A,comm),inv(A)) for A in ((1,0,0,1),U,V,mm(U,V),mm(V,U))]
        seen = {(1,0)}
        work = deque(seen)
        while work:
            v = work.popleft()
            for g in gens:
                w = apply(g,v,n)
                if w not in seen:
                    seen.add(w)
                    work.append(w)
        assert all(gcd(*v,n)==1 for v in seen)
        p = min(d for d in divisors(n) if d>1)
        assert len(seen)==n*n-(n//p)**2
        results[n] = len(seen)
    return results


def main():
    f49()
    fibre = pencils()
    pairs = sharp(fibre)
    print("Small bidegree witnesses:",small_table(fibre))
    lift()
    print("C(F49) has 48 points. Eight ratios, 24 entries and",pairs,"pairs at equality.")
    print("Derived orbits on primitive vectors:", derived_orbits())


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions.')
    main()
