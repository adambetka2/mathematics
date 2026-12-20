"""SU(2) gauge averaging in a Wilson transfer layer at a flat background.

Checkerboard heat bath on a 3-torus. One global rotation is integrated
analytically per observation. The batch errors do not bound equilibration.
"""
import numpy as np


def heat(field, rng):
    k = np.linalg.norm(field, axis=-1)
    assert np.min(k) > 0
    v = field / k[:, None]
    # The law of u=1-v.q is proportional to exp(-k*u) sqrt(u*(2-u)).
    u = rng.gamma(1.5, size=k.shape) / k
    retry = 2*rng.random(k.shape)**2+u > 2
    while retry.any():
        ids = np.flatnonzero(retry)
        u[ids] = rng.gamma(1.5, size=ids.size) / k[ids]
        retry[ids] = 2*rng.random(ids.size)**2+u[ids] > 2
    g = rng.normal(size=field.shape)
    g -= (g*v).sum(1)[:, None]*v
    return v*(1-u[:, None])+g*(np.sqrt(u*(2-u))/np.linalg.norm(g, axis=1))[:, None]


def left_pair(x, y):
    scalar = (x*y).sum(axis=1)
    vec = x[:, 1:]*y[:, :1]-x[:, :1]*y[:, 1:]+np.cross(y[:, 1:], x[:, 1:])
    return scalar, vec


def shc(t):
    return np.sinh(t)/t if t > 1e-8 else 1+t*t/6


def observation(x, y, b, profile):
    p, j = left_pair(x, y)
    # Right multiplication by i.
    z = y[:, [1, 0, 3, 2]]*np.array([-1, 1, 1, -1])
    q, d = left_pair(x, z)
    # The global left axis is uniform on the 2-sphere.
    def ratio(a, c):
        l = a/np.sqrt(b)
        r = c/np.sqrt(b)
        cl, sl, cr, sr = np.cos(l), np.sin(l), np.cos(r), np.sin(r)
        s = b*((cl*cr-1)@p-(cl*sr)@q)
        v = b*((sl*cr)@j-(sl*sr)@d)
        return np.exp(s)*shc(np.linalg.norm(v))
    u, g = profile
    m = (u*u)@p
    stiffness = m-b*((u@j)**2).sum()/3
    return [stiffness, ratio(u, 0*u), ratio(u, u), ratio(g, 0*g)]


def run(L, b, draws=2400):
    rng = np.random.default_rng(8642+L+int(b))
    V = L**3
    grid = np.arange(V).reshape(L, L, L)
    nbr = np.array([np.roll(grid, s, axis=i).ravel()
                    for i in range(3) for s in (-1, 1)]).T
    pos = np.indices(grid.shape).reshape(3, V)
    colors = [np.flatnonzero(pos.sum(0)%2 == j) for j in (0, 1)]
    # One component in direction 0, varying either transversely or along 0.
    # The second shape is a periodic gradient, exactly gauge equivalent to zero.
    profile = np.cos(2*np.pi*pos[[1, 0]]/L)*np.sqrt(2/V)
    x = np.zeros((V, 4))
    x[:, 0] = 1.
    out, orbit = [], []
    orient = np.random.default_rng(1287+L+int(b))
    # Constant noncommuting holonomies in directions 0 and 1.
    # This profile is outside any fixed rescaled norm ball as b*L grows.
    angles = np.pi/np.array([3*L,4*L])
    loss = 1-np.cos(angles)
    cost = V*loss.sum()
    for i in range(300+draws):
        for c in colors:
            x[c] = heat(b*x[nbr[c]].sum(1), rng)
        if i >= 300:
            y = x[nbr[:, 0]]
            out.append(observation(x, y, b, profile))
            # Global rotation and simultaneous reversal preserve the spin law.
            g = orient.normal(size=4)
            g /= np.linalg.norm(g)
            axis = 2*np.outer(g[1:],g[1:]) + (2*g[0]**2-1)*np.eye(3)
            axis += 2*g[0]*np.cross(g[1:], np.eye(3))
            pay, current = 0., 0.
            for j in (0, 1):
                p, q = left_pair(x, x[nbr[:, 2*j]])
                pay += loss[j]*(1-p).sum()
                current += np.sin(angles[j])*(q.sum(axis=0)@axis[j])
            orbit.append(np.exp(b*pay)*np.cosh(b*current))
    out = np.array(out)
    def summarize(a):
        s, left, both, pure = a.mean(0)
        return np.array([s, left, both, left/np.sqrt(both), pure])
    val = summarize(out)
    err = np.std([summarize(chunk) for chunk in np.split(out, 20)], axis=0, ddof=1)/np.sqrt(20)
    assert abs(val[-1]-1) < max(.14, 6*err[-1])
    log_ratio = 1-np.log(np.mean(orbit))/(b*cost)
    batch = np.array([1-np.log(chunk.mean())/(b*cost) for chunk in np.split(np.array(orbit),20)])
    return val, err, b*cost, log_ratio, batch.std(ddof=1)/np.sqrt(20)


if __name__ == '__main__':
    print(' L   b    stiffness      left       both    normalized  pure_gauge')
    target = np.array([1., np.exp(-.5), np.exp(-1)*shc(1.), 1/np.sqrt(shc(1.)), 1.])
    print('  limit ', ' '.join(f'{v:10.6f}' for v in target))
    for L in (4, 8):
        for b in (3, 12, 48):
            val, err, energy, frac, se = run(L, b)
            print(f'{L:2d} {b:3d}   '+' '.join(f'{v:10.6f}' for v in val))
            print('  batch  '+' '.join(f'{v:10.6f}' for v in err))
            print(f'  noncommuting b*s={energy:.4f} cost/(b*s)={frac:.6f} batch={se:.6f}')
            if b == 48:
                assert .9 < frac <= 1.
                assert np.max(abs(val[:4]-target[:4])) < .03
