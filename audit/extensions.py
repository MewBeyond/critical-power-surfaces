"""Coefficient identities for the all-exponent extension."""
from sympy import symbols, expand


def check():
    p,h = symbols('p h')
    assert expand((16*h+9)-(4*h+3))==12*h+6
    # Signed linear squares and the double form in even exponent.
    assert expand((4*h+3)-4-2*(2*h-1)) == 1
    assert expand((h+2)-4+h+1-(2*h-1)) == 0
    assert expand((5*(p-1)-2*p)-(3*p-5)) == 0
    print("General exponents: signed linear case and repeated-root slope.")


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions.')
    check()
