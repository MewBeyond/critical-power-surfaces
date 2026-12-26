"""Recompute Frobenius bases after clearing the rational ODE denominator.

This test starts at each rational trial centre. It does not use partial
fractions to form the transformed equation or the two moving sums to
evaluate the power series. The comparison uses the enclosing intervals,
not just the decimal displays. See polygons.py for the full box proof.
"""
from fractions import Fraction as Q
from itertools import product
from math import prod
from sympy import Poly, QQ, symbols
from flint import arb as R, ctx

import polygons as source

u = symbols('u')
ONE = Poly(1, u, domain=QQ)
U = Poly(u, u, domain=QQ)


def lift(q):
    return R(int(q.numerator))/int(q.denominator)


def data(k):
    T = {2: range(-7, 8, 2), 3: range(-5, 6, 2), 5: range(-2, 3)}[k]
    coeff = dict.fromkeys(T,Q(0))
    s = Q(k*k-1,4*k*k)
    for j,t in zip([j for j in T if 0 < j < max(T)],source.CENTRES[str(k)],strict=True):
        coeff[j] = Q(t)
        coeff[-j] = -coeff[j]
    b = max(T)
    coeff[b] = -(len(T)*s + sum(j*coeff[j] for j in T))/(2*b)
    coeff[-b] = -coeff[b]
    for m in range(3):
        assert not sum(coeff[j]*j**m+(s*m*j**(m-1) if m else 0) for j in T)
    return coeff,s


def potential(coeff,s,A,B):
    """u^2 Q(A/B) (d(A/B)/du)^2 as a reduced fraction over Q."""
    W = A.diff()*B-A*B.diff()
    assert W.degree() == 0 and W.nth(0) != 0
    forms = {j:A-B*j for j in coeff}
    P = prod((F*F for F in forms.values()),start=ONE)
    D = B**3*P
    N = U**2*W**2*sum((P.exquo(F**2)*B*s+P.exquo(F)*coeff[j]
                       for j,F in forms.items()),start=ONE-ONE)
    G = N.gcd(D)
    D, N = D.exquo(G), N.exquo(G)
    assert D.nth(0)
    base = D.nth(0)
    return ([Q(D.nth(i)/base) for i in range(max(N.degree(),D.degree())+1)],
            [Q(N.nth(i)/base) for i in range(max(N.degree(),D.degree())+1)])


def one(D,N,k,outer,dps):
    # Work in u=2t. The original t-derivative is twice the u-derivative.
    with ctx.workdps(dps):
        assert D[0] == 1 and N[0] == Q(k*k-1,4*k*k)
        if k == 1:
            assert N[1] == 0
        K, rho = (2750,Q(9,10)) if outer else (950,Q(5,8))
        # Infinite tail, bounded by summing the same analytic majorant
        # with a further common factor of two.
        cutoff = Q(1,10**(109 if outer else 175))
        assert 2000*rho**(K+1)*((2*K+4)/(1-rho)+2*rho/(1-rho)**2) < cutoff
        ds,ns = [[lift(x) for x in a] for a in (D,N)]
        out = []
        for sign in [-1,1]:
            lam = Q(k+sign,2*k)
            assert lam*(lam-1)+N[0] == 0
            a = [R(1)]
            f = [lift(-N[0])]
            y = R(1)
            dy = 2*lift(lam)
            mag = R(0)
            for i in range(1,K+1):
                if (k,sign,i) == (1,-1,1):
                    w = R(0)
                else:
                    # a_i (u^i) and f_i = (i+lambda)(i+lambda-1) a_i
                    total = sum(ds[j]*f[-j]+ns[j]*a[-j] for j in range(1,min(i,len(D)-1)+1))
                    w = -k*total/(i*(k*i+sign))
                a.append(w)
                f.append(w*((2*i+1)*k+sign)*((2*i-1)*k+sign)/(4*k*k))
                y += w
                dy += w*((2*i+1)*k+sign)/k
                mag += abs(w)
                if i <= 100:
                    assert abs(w) < 1000*lift(rho**i)
            if not (y.rad() < lift(cutoff) and dy.rad() < lift(cutoff)):
                return
            assert mag+lift(cutoff) < 1
            eps = R(0, lift(cutoff).upper())
            out.append((y+eps,dy+eps))
        return out[0][0],out[1][0],out[0][1],out[1][1]


def checks():
    entries = 0
    for k in (2,3,5):
        coeff,s = data(k)
        x = [R(j) for j in source.CENTRES[str(k)]]
        p,bb,h = source.parameters(k,x)
        assert set(p)==set(coeff) and h==sorted(coeff)[1]-min(coeff)
        assert all(p[j].overlaps(lift(coeff[j])) for j in p)
        b = max(coeff)
        L = {2: Q(21,4),3: Q(9,2),5: Q(2)}[k]
        found = 0
        for left,reverse in product(range(0 if k==5 else -1,b+1,h), (False,True)):
            t = (ONE*2-U if reverse else U)*Q(1,2)
            outer = left == b
            if outer:
                A,B = (ONE-t)*b+t*L,ONE-t
                poles = {}
                for j,v in p.items():
                    if j-b+L:
                        r = Q(j-b)/(j-b+L)
                        poles[r] = source.ball(L)*v/source.ball((1-r)**2)+2*bb/source.ball(1-r)
            else:
                A,B = ONE*left+t*h, ONE
                poles = {Q(j-left,h):h*v for j,v in p.items()}
            if reverse:
                poles = {1-j:-v for j,v in poles.items()}
            D,N = potential(coeff,s,A,B)
            order = 1 if reverse and outer else k
            for prec in (320,760,1740,3900):
                val = one(D,N,order,outer,prec)
                if val is not None:
                    break
            assert val is not None, (k,left,reverse)
            check = source.frobenius(poles,bb,order,outer,True)
            assert all(y.overlaps(z) and abs(y-z) < R("1e-107")
                       for y,z in zip(check,val,strict=True))
            entries += 4
            found += 1
        print(f"Exponent {k}: {found} oriented ODE charts verified.")
    assert entries == 96
    return entries


if __name__ == '__main__':
    print(f'Cleared-denominator and pole recurrences agree on {checks()} midpoint entries.')
