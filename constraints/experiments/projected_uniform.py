import sympy as sp

from constraint_cost import t, y, z
from projected_channels import model
from projected_profile import check, equal_span, fields_to_matrix, projected, verify_center


def blocks():
    u, fields, *_ = model()
    return [F.jacobian(u) for F in fields]


powers = (0,0,0,0,0,0,1,1,2,2)


def tests(m, fields, fixed=None):
    for j, C in enumerate(fields):
        for i, p in enumerate(powers):
            if fixed is not None:
                if j < 3-m + int(fixed == 0 and p > 0):
                    yield C[:,i].subs(t, fixed)
            elif j < 4-m:
                field = C[:,i].applyfunc(sp.expand)
                degree = max(sp.degree(q,t) for q in field)
                if degree < 0:
                    continue
                count = (degree+1 if j < 3-m else
                         max(0, int(sp.ceiling(p*(4-m-j)))))
                for a in range(count):
                    yield field.applyfunc(lambda q: q.coeff(t,a))


def basis(tests):
    terms = [v for v in tests if not v.is_zero_matrix]
    if not terms:
        return []
    variables = sp.symbols(f"q0:{len(terms)}")
    expression = sum((s*v for s,v in zip(variables, terms)), sp.zeros(4,1))
    M = fields_to_matrix(expression, variables)[1]
    return [terms[i] for i in M.rref()[1]]


def crossovers(E):
    powers2 = list(range(9))
    spaces = [basis(tests(sp.Rational(k,2), E)) for k in powers2]
    print("uniform, m=0, 1/2, ..., 4", [len(v) for v in spaces])
    for k in range(8):
        check(equal_span(spaces[k], spaces[k]+spaces[k+1]), "strata not nested")
    def pair(F):
        return sp.expand(-F[0].diff(y)-2*F[0].diff(z))
    check(all(pair(F) == 0 for F in spaces[5]),
          f"upper bound on dipole {[(list(F),pair(F)) for F in spaces[5]]}")
    check(all(pair(F) == 0 for F in tests(2,E,0)), "centered bound on dipole")
    check(all(pair(F) == 0 for F in tests(2,E,1)), "off-center bound on dipole")
    q = sp.expand(pair(E[1][:,8]))
    check(q == t/3, "missing linear slope")
    print("dipole rho=(partial_y+2 partial_z) psi pairs with E_8 at order one as",q)
    for k in [0,2,4,6]:
        if len(spaces[k]) != len(spaces[k+1]):
            print("  measures that obstruct m =",k//2,"at the transition")
            S = spaces[k+1]
            for F in spaces[k]:
                if not equal_span(S, S+[F]):
                    S = S+[F]
                    print("   ",list(F))


def report():
    E = blocks()
    crossovers(E)
    for a in [0,1,-1,sp.Rational(1,3),None]:
        d = 3 if a not in (0,None) else 4
        profile = {m:basis(tests(m, E, fixed=a)) for m in range(d+1)}
        print("t =",a if a is not None else "uniform", [len(v) for v in profile.values()])
        if a is not None:
            backup = projected(d, a)
            for m in range(d):
                check(equal_span(profile[m], backup[m]), "different observable spaces")
        if a == 0:
            verify_center(profile)
        if a is None:
            for m in [3,2]:
                for v in profile[m]:
                    print(" ",m,list(v))


if __name__ == "__main__":
    report()
