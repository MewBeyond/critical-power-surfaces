"""The mod-eight obstruction and exact witnesses for the three-row construction."""
from itertools import product
from math import prod
from sympy import (Poly, QQ, Rational, cancel, discriminant, expand, resultant,
                   simplify, sqrt, symbols)

t, Y, u, v, w, R = symbols('t Y u v w R')
theta = sqrt(-3)
omega = (theta-1)/2


def quartic(X, s=theta):
    return 36*X**4-(45+15*s)*X**2+10+10*s


def division():
    f = (3*t**2-2)*(6*t**2-5)
    q = cancel(((R*(t-1)**2-9*t+8)**2-f)/(t-1)**2)
    a = expand(q.subs(R, (u-9)/2))
    b = a.diff(t)
    g = u*(u**2+54*u+9)
    assert expand(b*b - 4*a*a.coeff(t, 2)-g) == 0
    d = u**2-18*u+9
    assert expand(2*b-d*t+u**2-9) == 0
    # Check the duplication law using the tangent, independently of the pencil.
    assert expand(g.diff(u)**2 - 4*g*(54+2*u)-(u**2-9)**2) == 0
    # The points doubling to a finite point of order two have six abscissae.
    x = cancel((u*u-9)**2/(4*g))
    D4 = (u*u-9)*((u*u+9)**2+108*u*(u*u+9)+36*u*u)
    assert expand(cancel((4*g)**3*g.subs(u, x)) - D4**2) == 0
    D8 = cancel((4*g)**6*D4.subs(u, x))
    # Project all points of each exact order to t. Each ratio must occur once.
    reg = ((u*u-18*u+9)*t-u*u+9)**2-4*g
    factors = {}
    for k, polynomial, sizes, ext_sizes in [
            (4, D4, [2,2,8], [2,2,4,4]),
            (8, D8, [8,8,32], [4,4,8,16,16])]:
        assert Poly(polynomial, u).is_sqf
        assert Poly(polynomial, u).gcd(Poly(g*d, u)).degree() == 0
        out = Poly(resultant(polynomial, reg, u), t, domain=QQ).monic()
        assert out.degree() == 3*k*k//4 and out.is_sqf
        for ext, want in [(QQ, sizes), (QQ.algebraic_field(theta), ext_sizes)]:
            h = out.set_domain(ext)
            scale, data = h.factor_list()
            assert sorted(z.degree() for z, _ in data) == want
            assert scale*prod(z**m for z, m in data) == h
        factors[k] = out
        print('Exact order', k, 'rational orbit sizes', sizes, 'over L', ext_sizes)
    expected = (3*t*t-1)*(3*t*t-5)*quartic(t)*quartic(t,-theta)
    assert Poly(expand(expected), t, domain=QQ).monic() == factors[4]
    assert factors[4].gcd(factors[8]).degree() == 0
    return factors


def norms():
    b = -27+12*sqrt(5)
    c = -27-12*sqrt(5)
    assert expand((b*b-9)*(c*c-9)) == -5*72**2
    h = theta*(sqrt(5)-2)
    assert expand(h*h) == b
    assert expand((u*u-9)**2-4*b*u*(u*u+54*u+9)-(u*u-2*b*u+9)**2) == 0

    def value(root):
        z = root**2
        return (root+1)**2*(z**2-9)/(z*(z-9)**2)

    m = theta*(-sqrt(5)-2)
    assert simplify(36*(t*t-value(h))*(t*t-value(m))-quartic(t)) == 0
    for a, rad, root in [(3,15,6+12*sqrt(5)), (-3,3,-6+24*sqrt(-1))]:
        assert Rational(a*(a*a+54*a+9),rad) in [36,144]
        assert expand(root**2-4*a*root-36-216*a) == 0
        assert expand((root**2-36)*((4*a-root)**2-36)) == 5*288**2
        assert Poly(t*t-5,t,extension=sqrt(rad)).is_irreducible
        assert Poly(t*t+1,t,extension=sqrt(rad)).is_irreducible


def exceptional(order):
    P = (t-1)*(9*t*t-5)*(3*t*t-1)*(t-2)*(t-3)
    G = (t+1)*(3*t*t-5)*quartic(t)
    J = (t+1)*(3*t*t-5)*quartic(t,-theta)
    H = expand((1+Y+Y*Y)*P + (1+omega**2*Y+omega*Y**2)*G
               + (1+omega*Y+omega**2*Y**2)*J)
    assert Poly(H,t,Y,domain=QQ).degree_list() == (7,2)
    delta = Poly(discriminant(H,Y),t,domain=QQ)
    assert delta.degree() == 14 and delta.LC() == 85293 and delta.is_sqf
    low = (t*t-1)*(9*t*t-5)*order[4].as_expr()
    ring = QQ.algebraic_field(theta)
    C4 = Poly(low, t, domain=ring)
    passed = []
    for val, F in [(1,P),(omega,G),(omega**2,J)]:
        z = expand(H.subs(Y,val))
        assert expand(z-3*F)==0
        z = Poly(z,t,domain=ring)
        assert z.degree()==7 and z.is_sqf
        factor = z.gcd(C4)
        passed.append(factor.degree())
        rem = z.exquo(factor).monic()
        if val == 1:
            assert rem == Poly((t-2)*(t-3),t,domain=ring)
        else:
            assert rem.degree()==0
    assert passed==[5,7,7] and 2*sum(passed)==38
    print('Genus six, rational bidegree (7,2), row counts', passed, 'and 38 torsion pairs.')


def allocation():
    # Exact low orbit inventory. Label 0 for unused, 1 for the rational
    # row, and 2 for the same orbit in both conjugate rows.
    sizes = (1,1,2,2,2)
    pairs = set()
    for labels in product(range(3),repeat=len(sizes)):
        pairs.add(tuple(sum(d for d,j in zip(sizes,labels) if j==i) for i in (1,2)))
    for r in range(8):
        # Outside S the additional row sizes are multiples of 8 and 4.
        deficit = min((r-a)%8+2*((r-b)%4) for a,b in pairs)
        assert deficit==(2 if r==7 else 0)
        assert (r%4,r%4) in pairs
        assert ((r,r) if r<=4 else (r-deficit,r-4)) in pairs
    # The two columns use disjoint primary supports. Compare total
    # sizes with the binary digit expansions for a finite test range.
    for q in range(1<<12):
        columns = [0,0]
        seen = set()
        for j in range(q.bit_length()):
            if not (q >> j) & 1:
                continue
            a = j//2
            for i in range(2):
                # The tags describe the odd part and the subset on the 2-side.
                if j%2==0:
                    tag, n = (1,i,a+1), 2*4**(a+1)
                elif j==1:
                    tag, n = (3,i,0), 8*2
                else:
                    tag, n = (3,i,a), 8*2*4**a
                assert tag not in seen and n==8*2**j
                seen.add(tag)
                columns[i] += n
        assert columns==[8*q,8*q]
    print('Only residue 7 loses two entries. Both column counts checked through q = 4095.')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions.')
    norms()
    exceptional(division())
    allocation()
