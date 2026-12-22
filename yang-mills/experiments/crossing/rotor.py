from functools import lru_cache
import numpy as np
from scipy.special import roots_legendre


@lru_cache(maxsize=None)
def rule(n):
    return roots_legendre(n)


def integrate(a, b, n):
    t, w = rule(n)
    return (a+b)/2 + t*((b-a)/2), w*((b-a)/2)


def bump(t):
    return np.exp(-1/(1-t*t))


def step(t):
    out = (t >= 1).astype(float)
    one = np.zeros_like(t)
    two = np.zeros_like(t)
    r, w = rule(240)
    norm = w@bump(r)
    live = abs(t) < 1
    x = t[live]
    y = -1+(1-abs(x[:, None]))*(1+r)/2
    cdf = (1-abs(x))*(bump(y)@w)/(2*norm)
    out[live] = np.where(x < 0, cdf, 1-cdf)
    one[live] = bump(x)/norm
    two[live] = -2*x*one[live]/(1-x*x)**2
    return out, one, two


def T(b, z):
    return 8*b*z*z*(4*z*z-3)


def stationary(b, n):
    knots = np.arccos([1., 31/32, 29/32, b**-2, -b**-2, -1.])
    points, weights = zip(*(integrate(a, c, n) for a, c in zip(knots, knots[1:])))
    z = np.cos(np.concatenate(points))
    wt = (1-z)*np.concatenate(weights)*np.exp(2*b*(z**4-1))/np.pi
    wt /= wt.sum()
    t = T(b, z)
    a = 1-z*z

    def stats(x, scale):
        f, p, q = step(x)
        p *= scale
        q *= scale**2
        v = (wt*a*t)@(p*p)
        return f, p, q, v

    f, p, q, neg = stats(b*b*z, b*b)
    g, r, s, pos = stats(32*z-30, 32)
    assert neg < 0 < pos and np.max(abs(p*r)) == 0
    alpha = np.sqrt(-neg/pos)
    F, G, K = f+alpha*g, p+alpha*r, q+alpha*s
    norm = wt@((F-wt@F)**2)
    energy = (wt*a)@(G*G)
    first = energy/norm
    signed = (wt*a*t)@(G*G)
    residual = np.sqrt((wt*a*t*t)@(G*G)/energy)
    generator = a*K + (-1-2*z+8*b*z**3*a)*G
    second = wt@(generator**2)
    bend = wt@((a*K-z*G)**2 + .5*((1+z)*G)**2)
    assert abs(second-bend-.5*energy-signed) <= 2e-8*second
    assert abs(signed) < 2e-12*abs(neg)
    assert residual <= np.sqrt(192)/b
    return np.array([first, residual, second/energy, alpha, signed/energy])


def evolve(b, n):
    theta = np.pi*(np.arange(6*n)+.5)/(6*n)
    z = np.cos(theta)
    w = (1-z)/len(theta)
    j = np.arange(n)
    phase = theta[:, None]*(j+.5)
    F = np.sin(phase)/np.sin(theta[:, None]/2)
    d = -((j+.5)*np.cos(phase)-.5*F*np.cos(theta[:, None]/2))
    d /= (np.sin(theta)*np.sin(theta/2))[:, None]
    U = b*(12*z**2-4*z**3-20*z**4)+16*b*b*z**6*(1-z*z)
    G = d - (4*b*z**3)[:, None]*F
    H = np.diag(j*(j+1)) + F.T@((w*U)[:, None]*F)
    kinetic = G.T@((w*(1-z*z))[:, None]*G)
    assert np.max(abs(H-kinetic)) < 1e-8
    V = G.T@((w*(1-z*z)*T(b,z))[:, None]*G)
    e, y = np.linalg.eigh(H)
    assert abs(e[0]) < 1e-9 and 0 < e[1] < .5
    e = e[1:16]
    y = y[:,1:16]*np.sign(y[0,1:16])
    V = y.T@V@y
    V = (V+V.T)/2
    high = np.linalg.eigh(V[1:,1:])[1][:,-1]
    high *= np.sign(high[np.argmax(abs(high))])
    g = np.r_[0., high]
    A, B, C = g@V@g, V[0]@g, V[0,0]
    assert C < 0 < A
    x = np.eye(len(g))[0] + ((-B+np.sqrt(B*B-A*C))/A)*g
    out = []
    for t in (0., .0001, .001, .01, .1, 1., 10.):
        f = x*np.exp(-t*(e-e[0])/2)
        f /= np.linalg.norm(f)
        cost = (f*f)@e
        ratio = (f*f)@(e*e)/cost
        signed = (f@V@f)/cost
        assert signed <= ratio-.5+1e-8
        out.append([t,cost,ratio,signed])
    assert abs(out[0][-1]) < 1e-8 and out[-1][-1] < 0
    return np.array(out)


def main():
    print("SU(2) center-even class rotor. Analytic positive vacuum exp(b z^4).")
    print(" b       mean E        residual     M2/M1          alpha           V/M1")
    last = np.inf
    for b in (2., 4., 8., 16., 32., 64.):
        z = stationary(b, 256)
        assert np.allclose(z[:4], stationary(b, 384)[:4], rtol=2e-7, atol=0)
        assert z[0] < last
        last = z[0]
        print(f"{b:2.0f}  "+"  ".join(f"{u:12.5e}" for u in z))
    print("\nDifferent reading built from 15 excited modes, b=4. Evolution exp(-tH/2).")
    print("    t             mean E          M2/M1           V/M1")
    rows = evolve(4.,72)
    assert np.allclose(rows, evolve(4.,100), rtol=1e-7, atol=1e-8)
    for row in rows:
        print("  ".join(f"{u:14.8f}" for u in row))
    print("All checks passed.")


if __name__ == "__main__":
    main()
