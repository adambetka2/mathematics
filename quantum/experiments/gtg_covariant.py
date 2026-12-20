"""Numerical tests of the covariant GTG estimates. Each line compares a measured
value with the bound or identity stated in Lean."""
import numpy as np

rng = np.random.default_rng(7)


def rk4(f, x, h, n):
    out = [x]
    for _ in range(n):
        a = f(x); b = f(x + h*a/2); c = f(x + h*b/2); d = f(x + h*c)
        x = x + h*(a + 2*b + 2*c + d)/6
        out.append(x)
    return np.array(out)


def lorenz():
    s, r, b = 10.0, 28.0, 8/3

    def f(v):
        x, y, z, u, w = v
        return np.array([s*(y-x), x*(r-z)-y, x*y-b*z, x*(r-w)-u, x*u-b*w])

    h, n = 1e-3, 200000
    o = rk4(f, np.array([1.0, 2.0, 30.0, -15.0, 5.0]), h, n)
    x, y, z, u, w = o.T
    trap = lambda g: h*(g.sum() - (g[0]+g[-1])/2)
    err = (y-u)**2 + (z-w)**2
    k = 5000
    print("Lorenz")
    print(f"  sync error t=5        {err[k]:.3e}  bound {np.exp(-2*5.0)*err[0]:.3e}")
    left = trap(x**2 - b*z)
    right = (z[-1]-x[-1]**2/(2*s)) - (z[0]-x[0]**2/(2*s))
    print(f"  square identity       {left:.5f}  endpoint value {right:.5f}")
    print(f"  height integral       {b*(r-1)*trap(z-(r-1)):.1f}  bound {(y[0]**2+(z[0]-(r-1))**2)/2+x[0]**2/(2*s):.3f}")
    print(f"  mean height           {trap(z)/(h*n):.4f}  ceiling {r-1:.1f}")
    rad = x**2+y**2+(z-(r+s))**2
    k0 = min(2*s, 2, b)
    lim = b*(r+s)**2/k0
    t = h*np.arange(n+1)
    print(f"  absorbing margin      {(lim+np.exp(-k0*t)*(rad[0]-lim)-rad).min():.3f}  must be nonnegative")


def tent():
    f = lambda x: x**2
    g = lambda x: np.cos(3*x)
    m = 1 << 20
    x = (np.arange(m)+0.5)/m
    y = x.copy()
    print("Tent map, f=x^2 with slope 2, g=cos 3x")
    for n in range(0, 9):
        if n in (0, 2, 4, 6, 8):
            c = abs(np.mean(f(x)*g(y)) - np.mean(f(x))*np.mean(g(y)))
            print(f"  n={n}  correlation {c:.3e}  bound {2*0.5**n:.3e}")
        y = 1-np.abs(2*y-1)


def relax():
    def force(a):
        return sum(np.cross(a[j], np.cross(a[j], a)) for j in range(len(a)))

    def mag(a):
        return sum(np.sum(np.cross(a[i], a[j])**2) for i in range(len(a)) for j in range(len(a)))/4

    print("Constant su(2) potentials in four directions")
    h, n = 2e-3, 10000
    worst = np.inf
    for _ in range(20):
        o = rk4(force, rng.normal(size=(4, 3)), h, n)[::500]
        v = np.array([mag(a) for a in o]); q = np.array([np.sum(a**2)/2 for a in o])
        worst = min(worst, (q[0]-q-4*h*500*np.arange(len(o))*v).min())
    print(f"  size-4tV margin       {worst:.3e}  must be nonnegative, zero at t=0")
    o = rk4(force, np.eye(3), h, n)
    for t in (1, 5, 20):
        print(f"  round t={t:<3}           {mag(o[int(t/h)]):.6e}  formula {1.5/(1+4*t)**2:.6e}")


def gauge():
    m, beta = 1200, 0.25
    q = rng.normal(size=(2, m, 4))
    q /= np.linalg.norm(q, axis=2, keepdims=True)

    def mul(a, b):
        return np.concatenate([a[:, :1]*b[:, :1]-np.sum(a[:, 1:]*b[:, 1:], 1, keepdims=True),
                               a[:, :1]*b[:, 1:]+b[:, :1]*a[:, 1:]+np.cross(a[:, 1:], b[:, 1:])], 1)
    inv = lambda a: a*np.array([1, -1, -1, -1])
    com = mul(mul(q[0], q[1]), mul(inv(q[0]), inv(q[1])))[:, 0]
    tr = q[0] @ q[0].T + q[1] @ q[1].T
    B = np.exp(-beta*(2-tr))
    rate = 1-np.exp(-beta*2*2)
    obs = q[0][:, 0]
    print(f"SU(2), two links sharing a commutator plaquette, beta={beta}, rate {rate:.4f}")
    for mag in (0.0, 2.0, 20.0):
        d = np.exp(-mag*(1-com)/2)
        K = d[:, None]*B*d[None, :]/m
        h, f = np.ones(m), obs.copy()
        row = []
        for n in range(1, 7):
            h, f = K@h, K@f
            c = h.max(); h /= c; f /= c
            if n in (1, 3, 6):
                row.append(f"n={n} {np.ptp(f/h):.3e}/{rate**n*np.ptp(obs):.3e}")
        print(f"  magnetic coupling {mag:<5} measured/bound  " + "  ".join(row))


def matter():
    m = 256
    x = np.arange(m)/m
    k = 2j*np.pi*np.fft.fftfreq(m, 1/m)

    def trig():
        c = rng.normal(size=(3, 2, 3))
        return sum(np.cos(2*np.pi*n*x)[:, None]*c[n, 0]+np.sin(2*np.pi*n*x)[:, None]*c[n, 1] for n in range(3))
    dx = lambda f: np.fft.ifft(k[:, None]*np.fft.fft(f, axis=0), axis=0).real
    dot = lambda f, g: np.sum(f*g, 1)
    nu, rho, kap = 0.3, 0.7, 0.2
    print("Covariant reaction-diffusion on a circle, su(2)")
    for size in (0, 1, 10):
        u, a, q = trig(), size*trig(), size*trig()
        w = dx(u)+np.cross(a, u); z = dx(w)+np.cross(a, w)
        v = nu*z+rho*u-kap*dot(u, u)[:, None]*u-np.cross(q, u)
        left = 2*np.mean(dot(u, v))
        right = 2*rho*np.mean(dot(u, u))-np.mean(2*nu*dot(w, w)+2*kap*dot(u, u)**2)
        print(f"  potential size {size:<3}    rate {left:.8f}  balance {right:.8f}")


if __name__ == "__main__":
    lorenz(); tent(); relax(); matter(); gauge()
