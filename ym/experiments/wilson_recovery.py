from itertools import combinations, product
from math import exp, log, pi

import numpy as np


def require(ok, label):
    if not ok:
        raise ArithmeticError(label)


def close(x, y, label, tol=1e-10):
    require(np.max(np.abs(np.asarray(x) - y)) < tol, label)


def step(x, i, shape, periodic):
    y = list(x)
    y[i] += 1
    if y[i] == shape[i]:
        if not periodic:
            return None
        y[i] = 0
    return tuple(y)


def complex4(shape, periodic):
    sites = list(product(*map(range, shape)))
    edges = [(x, i) for x in sites for i in range(4)
             if step(x, i, shape, periodic) is not None]
    ids = {e: k for k, e in enumerate(edges)}
    faces, rows = [], []
    for x in sites:
        for i, j in combinations(range(4), 2):
            if (x, i) in ids and (x, j) in ids:
                y, z = step(x, i, shape, periodic), step(x, j, shape, periodic)
                faces.append((x, i, j))
                rows.append([ids[x, i], ids[y, j], ids[z, i], ids[x, j]])
    rows = np.array(rows)
    d = np.zeros((len(faces), len(edges)))
    d[np.arange(len(d))[:, None], rows] = [1, 1, -1, -1]
    return sites, edges, faces, rows, d


def projector(d):
    u, s, _ = np.linalg.svd(d, full_matrices=False)
    u = u[:, s > 1e-9]
    return u @ u.T, u.shape[1]


def geometry():
    dims = (4, 2, 2, 2)
    sites, edges, faces, _, d = complex4(dims, True)
    p, rank = projector(d)
    require(rank == 3 * (len(sites) - 1), "periodic curl rank")
    r = np.eye(len(faces))
    for offset in (0, 2):
        ss, ee, ff, _, small = complex4((2, 2, 2, 2), False)
        q, k = projector(small)
        require(k == len(ee)-len(ss)+1, "open curl rank")
        ix = [faces.index(((x[0]+offset, *x[1:]), i, j)) for x, i, j in ff]
        r[np.ix_(ix, ix)] = q
    close(r @ p, p, "restriction of a periodic curl is a local curl")
    close((r-p) @ (r-p), r-p, "rank loss is an orthogonal projector")
    print("Projection ranks, periodic / cut / excess", rank, round(r.trace()),
          round((r-p).trace()))
    dims = (3, 3, 3, 3)
    sites, edges, faces, _, d = complex4(dims, True)
    p, rank = projector(d)
    close(p.diagonal(), (1-3**(-4))/2, "one color variance by trace")
    origin = (0, 0, 0, 0)
    actual = p[faces.index((origin, 0, 1)), faces.index(((0, 0, 0, 1), 0, 1))]
    _, k1 = gaussian(3, 1, [0, 1])
    close(k1, actual, "Fourier vs direct pseudoinverse")


def mul(a, b):
    a0, a1 = a[..., :1], a[..., 1:]
    b0, b1 = b[..., :1], b[..., 1:]
    return np.concatenate([a0*b0 - (a1*b1).sum(axis=-1, keepdims=True),
                           a0*b1 + b0*a1 + np.cross(a1, b1)], axis=-1)


def inv(a):
    return a * [1, -1, -1, -1]


def quaternion_checks():
    rng = np.random.default_rng(14023)

    def unit(n):
        q = rng.normal(size=(n, 4))
        return q / np.linalg.norm(q, axis=1, keepdims=True)

    shape = (4, 3, 3, 3)
    sites, edges, faces, rows, d = complex4(shape, False)
    eid = {e: i for i, e in enumerate(edges)}
    ix = {x: i for i, x in enumerate(sites)}
    tails = [ix[x] for x, _ in edges]
    heads = [ix[step(x, i, shape, False)] for x, i in edges]
    paths, tree = [], set()
    for x in sites:
        y = [0]*4
        path = []
        for i in range(4):
            for _ in range(x[i]):
                path.append(eid[tuple(y), i])
                y[i] += 1
        paths.append(path)
        tree.update(path)
    require(len(tree) == len(sites)-1, "tree count")
    keep = sorted(set(range(len(edges)))-tree)
    require(np.linalg.matrix_rank(d[:, keep]) == len(keep), "injectivity")

    def plaquettes(u):
        a,b,c,e = (u[ii] for ii in rows.T)
        return mul(mul(a,b), inv(mul(e,c)))

    def fix(u):
        g = np.zeros((len(sites), 4))
        g[:, 0] = 1
        for i, path in enumerate(paths):
            for e in path:
                g[i] = mul(g[i], u[e])
        return mul(mul(g[tails], u), inv(g[heads]))

    def packet(u):
        field = plaquettes(fix(u))
        return sum(field[i, 1:] for i, (x, a, b) in enumerate(faces)
                   if (a,b) == (0,1) and x[3] == 0)

    u, v = unit(len(edges)), unit(len(sites))
    u2 = mul(mul(v[tails], u), inv(v[heads]))
    f = fix(u)
    close(f[list(tree)], [1, 0, 0, 0], "tree fixing")
    close(plaquettes(f)[:, 0], plaquettes(u)[:, 0], "action unchanged")
    close(mul(mul(v[0], np.r_[0, packet(u)]), inv(v[0]))[1:],
          packet(u2), "packet gauge covariance")
    close(np.linalg.norm(packet(u)), np.linalg.norm(packet(u2)), "scalar invariance")
    for e, (x, i) in enumerate(edges):
        cur = np.array(x)
        cur[i+1:] = 0
        bound = 0.
        for j in range(i+1, 4):
            for _ in range(x[j]):
                bound += np.linalg.norm(plaquettes(u)[faces.index((tuple(cur), i, j))]
                                        - [1,0,0,0])
                cur[j] += 1
        require(np.linalg.norm(f[e]-[1,0,0,0]) <= bound + 1e-11, "strip bound")
    for scale in (.01, .5, 2.):
        a = rng.normal(size=(len(edges), 3))*scale
        a[list(tree)] = 0
        norm = np.linalg.norm(a, axis=1, keepdims=True)
        u = np.c_[np.cos(norm), np.sinc(norm/pi)*a]
        p = plaquettes(u)
        rem = np.linalg.norm(p - np.c_[np.ones(len(faces)), d @ a], axis=1)
        require(np.all(rem <= .5*norm[rows,0].sum(axis=1)**2+1e-12), "global Taylor")
    print("Noncommuting tree, ordered strip, Taylor and frame tests passed")


def gaussian(n, m, times):
    k = np.arange(n//2+1)
    z = np.fft.fftfreq(n)*n
    shape = np.maximum(1-4*(z/m)**2, 0)**6
    weights = np.abs(np.fft.rfft(shape))**2/n
    weights[1:] *= 2
    if n % 2 == 0:
        weights[-1] /= 2
    keep = weights >= weights.max()*1e-16
    k, weights = k[keep], weights[keep]
    b = 4*np.sin(pi*k/n)**2
    s = b[:, None] + b[None, :]
    w = weights[:, None] * weights[None, :]*s/m**2
    ans = np.zeros(len(times))
    for bz, wz in zip(b, weights):
        g = 2*np.arcsinh(np.sqrt(s+bz)/2)
        g[0, 0] = 1
        a = w*wz / (2*np.sinh(g)*(-np.expm1(-n*g)))
        for j, t in enumerate(times):
            ans[j] += (a*(np.exp(-t*g)+np.exp(-(n-t)*g))).sum()
    return ans


def compare_packets():
    print("Gaussian reference only. n = 12 m. b = m/8.")
    print(" m       v_m       r(b)       C(b)-C(2b)    drop ratio   spectral upper x m")
    for m in (8,16,32,64,128):
        b = m//8
        k = gaussian(12*m,m,[0,b,2*b])
        rho = k/k[0]
        c = (4-rho*rho)**(-1.5)
        r = (c[1]-c[2])/(c[0]-c[1])
        require(0 < r < 1 and k[0] > 0, "packet drops")
        print(f"{m:3}  {k[0]:.9f}   {rho[1]:.6f}    {c[1]-c[2]:.8f}"
              f"       {r:.6f}       {-m*log(r)/b:.6f}")
    ts = [0,2,4,8,16,32]
    k = gaussian(384,1,ts)
    close(k[0], (1-384.**(-4))/2, "kernel diagonal")
    print("Single-face Gaussian reference. Expected t^4 K(t) ->", 1/pi**2)
    for t, kt in zip(ts[1:],k[1:]):
        print(f"t = {t:2}  t^4 K(t) = {t**4 * kt:.7f}   normalized C = {(kt/k[0])**2:.5g}")


def spectral_tests():
    for a in (1e-2,1e-4,1e-6):
        w = np.sqrt(a)
        h = np.array([0.,1.,a])
        lam = np.exp(-a*h)
        mass = np.array([3.,1.-w,w])
        d = np.sqrt(-np.expm1(-a*h))
        f = np.sqrt(mass)
        mu = np.sqrt(a)
        j = d*f/(d*d+mu*a)
        cost = a*j@j + np.linalg.norm(f-d*j)**2/mu
        close(cost, a*np.sum(mass/(d*d+a*mu)), "regularized duality", 1e-8)
        m = round(1/a)
        corr = np.array([mass@(lam**(m*i)) for i in range(3)])
        ratio = (corr[1]-corr[2])/(corr[0]-corr[1])
        require(np.exp(-1)-1e-8 <= ratio < 1, "drop as weighted average")
    t1 = np.array([[.5,.25],[.25,.5]])
    t2 = np.array([[.5,.25],[.25,.875]])
    for p in (1,2):
        close(np.linalg.matrix_power(t1,p)[0,0], np.linalg.matrix_power(t2,p)[0,0],
              "same observations")
    close(np.linalg.eigvalsh(t1)[1], .75, "gapped example")
    close(np.linalg.eigvalsh(t2)[1], 1, "hidden mode")
    print("Regularization, zero modes, and finite-probe counterexample passed")


def slab_checks():
    spins = np.array([-1., 1.])
    print("Cyclic two-state bridge. Columns L n lambda ratio near/D far/D one-plane error/D.")
    for L, n, lam in [(36, 3, .7), (44, 4, .94), (22, 4, .94), (72, 4, .99995)]:
        P = (1 + lam*spins[:, None]*spins[None, :])/2

        def K(d):
            return np.linalg.matrix_power(P, d)

        def conditional(left, right, j):
            def spin(t):
                return K(t-left) @ np.diag(spins) @ K(right-t) / K(right-left)
            return spin(2*j+1) - spin(2*j+3)

        def reflected(j):
            x = conditional(0, L, j)
            d = (K(L)**2 * x**2).sum()/K(2*L).trace()
            formula = (1-lam**2)**2*(lam**(4*j+2)+lam**(2*L-4*j-6))/(1+lam**(2*L))
            require(abs(d/formula-1) < 1e-8, "bridge vs spectral reflection")
            return d

        ds = np.array([reflected(j) for j in range((L-3)//2+1)])
        require(np.min(np.diff(ds[1:]/ds[:-1])) >= -1e-8, "backwards contraction")
        probabilities = np.einsum("ab,bc,cd,da->abcd", K(2), K(L-2), K(2), K(L-2))
        probabilities /= probabilities.sum()
        y = conditional(2, L, n+1)[None, :, :, None]

        def predict(x, axes):
            w = probabilities.sum(axis=axes, keepdims=True)
            return (probabilities*x).sum(axis=axes, keepdims=True)/w

        def norm2(x):
            return (probabilities*x*x).sum()
        near = norm2(y-predict(y, (1, 3)))
        far = norm2(y-predict(y, (0, 2)))
        v = predict(y, (0, 2, 3))
        err = norm2(y-v)
        fresh = norm2(v-predict(v, (1, 3)))
        ratio = ds[n+1]/ds[n]
        close((near-far)/ds[n], 1-ratio, "signed two-boundary identity", 2e-8)
        require(far <= err + 1e-12, "one-plane predictor")
        require(near-far >= fresh-2*np.sqrt(fresh*err)-1e-12, "sufficient test")
        print(f"{L:2}  {n:2} {lam:.5f}   {ratio:.7f}   {near/ds[n]:.7f}"
              f"   {far/ds[n]:.7f}    {err/ds[n]:.7f}")
        if L == 4*n+6:
            close(ratio, 1, "midpoint equality")
            require(near > .01*ds[n], "positive near loss can cancel")
        if L == 36:
            require(err < .01*fresh, "one-plane certificate in a solvable chain")


def threshold_checks():
    m = 1.7
    p = np.linspace(.001, .5, 200)
    close(-(m*m+p*p)-p*p+m*m, -2*p*p, "free scalar coefficient")
    w = np.linspace(-.2, .2, 129)
    z = w[:,None] + 1j*w[None,:]
    upper = m-np.sqrt(m*m-w*w)
    require(np.max(m-np.sqrt(m*m+z*z).real-upper[None,:]) < 1e-12,
            "saturated momentum envelope")
    en = np.array([0., .001, 1.])
    weight = np.array([3., 1e-30, 1.])
    def D(j):
        return weight @ ((1-np.exp(-en))**2*np.exp(-2*j*en))
    require(D(5)/D(4) < .14 and D(101)/D(100) > .99, "rare positive mode")
    print("Rare-mode ratios at n = 4, 100", D(5)/D(4), D(101)/D(100))
    ang = np.linspace(0, np.pi, 10001)
    bound = (2*ang/np.pi-1)*np.cos(ang)-np.sin(ang)
    require(bound.max() < -.9, "angular bound in the quadrant lemma")
    print("Free-field threshold, slit-bound saturation and quadrant sign tests passed")


def free_profile(mass, t, order=64):
    u, wt = np.polynomial.laguerre.laggauss(order)
    z, wz = np.polynomial.legendre.leggauss(28)
    p = np.sqrt((u/t)*(2*mass+u/t))
    ep = mass + u/t
    pp, qq = p[:, None, None], p[None, :, None]
    a, b = ep[:, None, None], ep[None, :, None]
    dot = pp*qq*z
    total2 = pp**2 + qq**2 + 2*dot
    density = np.einsum("i,j,k->ijk", wt*p, wt*p, wz)
    diff = a*b-dot
    norm_stress = ((a*a+pp*pp)*(b*b+qq*qq)+(a*b+dot)**2)/2 + mass**2*(diff+mass**2)
    full = ((a+b)**2+total2)*norm_stress
    i, j, k = 6, 9, 17
    r = np.array([-ep[i], 1j*p[i], 0, 0])
    s = np.array([-ep[j], 1j*p[j]*z[k], 1j*p[j]*np.sqrt(1-z[k]**2), 0])
    tensor = (np.outer(r, s)+np.outer(s, r)-np.eye(4)*(r@s+mass**2))/2
    close(np.vdot(tensor, tensor).real/norm_stress[i, j, k], 1., "tensor contraction")
    full_norm = np.sum(density*full)
    ratio = np.sum(density*full*np.sinc(np.sqrt(t*total2)/pi))/full_norm
    if mass == 0:
        return ratio, None, None, None
    h = np.exp(-(u[:, None, None]**2+u[None, :, None]**2)/(4*mass*t))
    cross = (a+b)*(dot+1.5*(diff+mass**2))*h
    fidelity2 = (np.sum(density*cross)**2/(full_norm*np.sum(density*3*h*h)))
    require(0 < fidelity2 <= 1+1e-10, "optimal projection fidelity")
    error = np.sqrt(max(0., 1/fidelity2-1))
    ratio_v = np.sum(density*h*h*np.sinc(np.sqrt(t*total2)/pi))/np.sum(density*h*h)
    eta = np.sqrt(2-2*ratio_v)
    lo = np.clip((1/t-pp**2-qq**2)/(2*pp*qq), -1, 1)
    hi = np.clip((9/t-pp**2-qq**2)/(2*pp*qq), -1, 1)
    density_band = np.einsum("i,j->ij", wt*p, wt*p)[:,:,None]*(hi-lo)
    mean_dot = pp*qq*(lo+hi)/2
    cross_band = (a+b)*(1.5*(a*b+mass**2)-.5*mean_dot)*h
    overlap = ((density_band*cross_band).sum()**2 /
               (full_norm*(density_band*3*h*h).sum()))
    return ratio, error, eta, overlap


def field_checks():
    print("Continuum free field. x = sqrt(t). Relative error uses the fitted trial norm.")
    print("  t     massless    m=1        trial error    shift of trial  band overlap^2")
    for t in (8, 32, 128, 512, 2048):
        r, _, _, _ = free_profile(0., t)
        s, err, eta, band = free_profile(1., t)
        print(f"{t:4}   {r:.7f}   {s:.7f}    {err:.7f}     {eta:.7f}      {band:.7f}")
    require(.99 < r < 1 and abs(s-exp(-1)) < .003, "spatial width")
    require(2*err < eta, "predictor certifies a nonzero loss")
    check = free_profile(1., 2048, 96)
    close([s, err, eta], check[:3], "quadrature refinement", .0003)
    from math import erf, sqrt
    def maxwell(r):
        return erf(r/2)-r*exp(-r*r/4)/sqrt(pi)
    expected_band = maxwell(3)-maxwell(1)
    print("Limiting squared overlap for 1 <= sqrt(t)|P| <= 3", expected_band)
    close(band, expected_band, "limiting Gaussian band overlap", .008)
    close(band, check[3], "band quadrature refinement", .008)
    rng = np.random.default_rng(576)
    L = rng.normal(size=(11, 11))
    Q = L.T @ L + np.eye(11)
    A = rng.normal(size=(11, 11))
    A = (A+A.T)/2
    c = rng.normal(size=11)
    for _ in range(10):
        x = rng.normal(size=11)
        u = np.linalg.solve(Q, c+A@x)
        adjoint = x@Q@u - np.trace(np.linalg.solve(Q, A))
        residual = c@x + x@A@x - np.trace(A@np.linalg.inv(Q))
        close(adjoint, residual, "Gaussian slab divergence")
    print("Free tensor contraction, spatial profile, trial field and Gaussian divergence passed")


if __name__ == "__main__":
    geometry()
    quaternion_checks()
    spectral_tests()
    compare_packets()
    slab_checks()
    threshold_checks()
    field_checks()
