"""Certified accessory parameters, hyperbolic polygons and lattice exclusions.

All tests use outward balls (Arb) or integers. Decimal centres are only
proposals. No stored distance, trace, inversion or LLL result is trusted.
"""
from fractions import Fraction as Q
from pathlib import Path
import json

from flint import arb as R, acb as C, arb_mat as Matrix, fmpz_mat as Z, ctx

ctx.dps = 218
ctx.threads = 1
HERE = Path(__file__).resolve().parent
CENTRES = json.loads((HERE / 'centres.json').read_text(encoding="utf8"))


def ball(q):
    return R(q.numerator) / q.denominator


def parameters(k, x):
    h = 1 if k == 5 else 2
    pos = {2: [1, 3, 5, 7], 3: [1, 3, 5], 5: [1, 2]}[k]
    s = (1 - R(1) / k**2) / 4
    count = 2 * len(pos) + int(k == 5)
    last = (-count*s/2 - sum(j*a for j, a in zip(pos, x))) / pos[-1]
    residues = dict(zip(pos, x + [last], strict=True))
    residues.update({-j: -a for j, a in list(residues.items())})
    if k == 5:
        residues[0] = R(0)
    return residues, s, h


def frobenius(P, s, k, outer, test):
    """P lists the transformed simple coefficients, including t=0 if singular.
    All listed double coefficients are s. A regular origin has k=1.
    Return columns at t=1/2, with derivative in the incoming coordinate.
    """
    r, rho, N = ((Q(5, 6), Q(9, 10), 2750) if outer else
                 (Q(1, 2), Q(5, 8), 950))
    assert (0 in P) == (k != 1)
    assert len(P) <= 8 and 0 < s < R(1)/4
    first = P.get(0, R(0)) / 2
    assert abs(first) < 32*ball(r)
    slots = []
    for v, c in P.items():
        if v == 0:
            continue
        q = Q(1, 2)/v
        assert abs(q) <= r and abs(c) < 3
        t = ball(q)
        slots.append((t, t*t, -c*t/2))
    # |c_j| <= 32 j r^j. For n>100, extend |w_n| <= 1000 rho^n.
    assert 32*r*rho/(rho-r)**2 < 100*101
    # Covers both the value and derivative, and the absolute tail.
    tail = 1000*rho**(N+1)*((2*N+4)/(1-rho)+2*rho/(1-rho)**2)
    assert tail < Q(1, 10**(110 if outer else 176))
    err = R(0, ball(tail).upper())

    def sol(sign):
        e = 1 + R(sign)/k
        a, b, w = R(1), e, R(1)
        U = [R(0)]*len(slots)
        V = U[:]
        magnitudes = R(0)
        for i in range(1, N+1):
            z = first*w
            for j, (t, tt, fac) in enumerate(slots):
                u = U[j]
                V[j] = tt*u + t*V[j]
                z += s*V[j] + fac*u
                U[j] = w + t*u
            if k == 1 and sign == -1 and i == 1:
                w = R(0)
            else:
                w = -z/(i*(i+e-1))
            a += w
            b += w*(2*i+e)
            if i <= 100:
                assert abs(w) < 1000*ball(rho**i)
            if test:
                magnitudes += abs(w)
        if test:
            assert magnitudes + err < 1, magnitudes
        # A complex Taylor tail can move either coordinate. The complex
        # polydisc is used for Cauchy bounds, the real box for lengths.
        radius = C(err, err) if isinstance(a, C) or isinstance(b, C) else err
        return a+radius, b+radius

    y, dy = sol(-1)
    z, dz = sol(1)
    return y, z, dy, dz


def connection(P, s, k, outer=False, test=False):
    u, v, du, dv = frobenius(P, s, k, outer, test)
    other = {1-p: -x for p, x in P.items()}
    f, g, df, dg = frobenius(other, s, 1 if outer else k, outer, test)
    # The right basis is evaluated in 1-t. The left Wronskian is 2/k.
    a, b = (dv*f + v*df)*k/2, (-du*f - u*df)*k/2
    c, d = (dv*g + v*dg)*k/2, (-du*g - u*dg)*k/2
    if test:
        assert a > 0 and (outer or b < 0) and c > 0 and d < 0, (a, b, c, d)
        assert (a*d-b*c).contains(-k if outer else -1)
        assert a+b*(v/u) > 0 and c+d*(v/u) > 0
        assert -d+b*(g/f) > 0
    return a, b, c, d


def left(m):
    a, b, c, d = m
    return a*c/(b*d)


def right(m):
    a, b, c, d = m
    return c*d/(a*b)


def edges(k, x, test=False):
    P, s, h = parameters(k, x)
    return [connection({Q(j-p, h): h*v for j, v in P.items()}, s, k,
                       test=test) for p in range(0 if k == 5 else -1, max(P), h)]


def outer_edge(k, x):
    P, s, h = parameters(k, x)
    end = max(P)
    L = {2: Q(21, 4), 3: Q(9, 2), 5: Q(2)}[k]
    T = {}
    for j, v in P.items():
        if j-end+L == 0:
            continue
        a = Q(j-end)/(j-end+L)
        T[a] = ball(L)*v/ball((1-a)**2) + 2*s/ball(1-a)
    return connection(T, s, k, outer=True, test=True), ball(L/h).root(k)


def matching(k, x):
    ms = edges(k, x)
    return [right(a)-left(b) for a, b in zip(ms, ms[1:])]


def maxnorm(m):
    return max(sum(abs(m[i, j]) for j in range(m.ncols())).upper()
               for i in range(m.nrows()))


def root_box(k):
    a = [R(t) for t in CENTRES[str(k)]]
    n = len(a)
    D, step, radius = R('1e-10'), R('1e-55'), R('1e-115')
    # Complex polydisc, for a Cauchy estimate on each radial slice.
    spread = R(0, D.upper())
    values = matching(k, [C(x+spread, spread) for x in a])
    assert all(isinstance(y, C) and abs(y) < 1000 for y in values)
    f = matching(k, a)
    assert all(abs(y) < R('1e-140') for y in f)
    J = Matrix([[(y-z)/step for y, z in zip(matching(k, [
        x+(step if i == j else 0) for i, x in enumerate(a)]), f)]
                for j in range(n)]).transpose()
    # Use an actual dyadic matrix, checked without trusting the inverse.
    B = J.mid().inv().mid()
    I = Matrix([[int(i == j) for j in range(n)] for i in range(n)])
    assert maxnorm(B) < 1000 and maxnorm(I-B*J) < R('1e-30')
    defect = (R('1e-30')+1000*n*2000*step/(D*D))*radius
    assert defect+1000*(R('1e-140')+2000*(radius/D)**2) < radius/2
    return [x+R(0, radius.upper()) for x in a]


def klein(z):
    return 2*z/(1+abs(z)**2)


def det(a, b, c):
    return ((b-a).conjugate()*(c-a)).imag


def convex(vertices):
    assert all(abs(z) < 1 for z in vertices)
    v = [klein(z) for z in vertices]
    for i, p in enumerate(v):
        j = (i+1) % len(v)
        for l, q in enumerate(v):
            if l != i and l != j:
                assert det(p, v[j], q) > R('1e-6'), (i, j, l, det(p, v[j], q))


def distance(u, v):
    return 2*(abs((u-v)/(1-u.conjugate()*v))).atanh()


def polygon(k, picture=False):
    x = root_box(k)
    ms = edges(k, x, test=True)
    last, scale = outer_edge(k, x)
    theta = R(1)/k
    turn = C(theta.cos_pi(), -theta.sin_pi())
    radius = left(ms[0]).sqrt()
    a, b, c, d = last
    assert scale*(-c/d) < right(ms[-1]).sqrt()

    def back(j, w):
        for a, b, c, d in reversed(ms[:j]):
            u = w*turn
            w = (c-a*u)/(b*u-d)
        return w/radius

    vertices = [back(j, C(0)) for j in range(len(ms)+1)]
    inf = back(len(ms), C(-scale*c/d))
    a, b, c, d = ms[0]

    def mirror(z):
        if k == 5:
            return turn.conjugate()*z.conjugate()
        w = radius*z.conjugate()
        return (c+d*w)/(a+b*w)/radius

    assert abs(inf-mirror(inf)) < R('1e-85')
    if k == 5:
        lo = vertices[0]
    else:
        assert abs(left(ms[0])-right(ms[0])) < R('1e-85')
        lo = C((distance(*vertices[:2])/4).tanh())
    assert abs(lo-mirror(lo)) < R('1e-85')
    # The fundamental half is ordered from the symmetry axis to infinity.
    half = [lo] + vertices[1:] + [inf]
    convex(half)
    convex(vertices+[mirror(z) for z in reversed(vertices[1 if k == 5 else 2:])])
    lengths = [distance(p, q) for p, q in zip(half, half[1:]+half[:1])]
    ell = distance(*vertices[-2:])
    trace = (2+2*(ell.cosh()-1)*theta.sin_pi()**2)**2-2
    if picture:
        # Conjugate the axis to a diameter with its midpoint at the origin.
        w = (inf-lo)/(1-lo.conjugate()*inf)
        c = (abs(w).atanh()/2).tanh()
        def display(z):
            p = (z-lo)/(1-lo.conjugate()*z)*w.conjugate()/abs(w)
            return klein(C(0,1)*(p-c)/(1-c*p))
        return [display(z) for z in half]
    return lengths, trace


if __name__ == '__main__':
    for key in (2, 3, 5):
        lengths, u = polygon(key)
        print(key, [z.str(16) for z in lengths], u.str(16))
