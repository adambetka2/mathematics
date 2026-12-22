import numpy as np
from scipy.linalg import eigh_tridiagonal
from scipy.special import eval_gegenbauer, roots_chebyu


def calc(b, modes=40, nodes=128, rank=6):
    x, w = roots_chebyu(nodes)
    q = 1 - x*x
    n = np.arange(modes)
    e, v = eigh_tridiagonal(n*(n+2.), np.full(modes-1, -b/2), select='i',
                            select_range=(0, 1), lapack_driver="stebz")
    m = e[1]-e[0]

    def values(k):
        j = np.arange(k, modes)
        return (1, 2, 8)[k]*eval_gegenbauer(j[None, :]-k, k+1, x[:, None]) @ v[k:]

    psi, excited = values(0).T
    dp, de = values(1).T
    ddp, dde = values(2).T
    rho = w*psi**2*(2/np.pi)
    assert np.min(np.abs(psi)) > 1.e-9
    assert abs(rho.sum()-1) < 1.e-12
    f = excited/psi
    df = (de-f*dp)/psi
    ddf = (dde-f*ddp-2*df*dp)/psi
    dl = dp/psi
    ddl = ddp/psi-dl**2

    def energy(u, du):
        return rho @ ((q*du-x*u)**2+2*u*u)

    M = rho @ (q*df**2)
    K = energy(df, ddf)
    T = rho @ ((q*df**2)**2)
    contact = 1.5*b*(rho @ x)
    mixed = rho @ (q*df**2*(q*ddl-x*dl))
    np.testing.assert_allclose([M, K-2*mixed, energy(dl, ddl)],
                               [m, m*M, contact], rtol=2.e-8, atol=2.e-10)

    k = np.arange(rank)
    P = eval_gegenbauer(k[None, :], 1, x[:, None])
    dP = np.zeros_like(P)
    dP[:, 1:] = 2*eval_gegenbauer(k[None, 1:]-1, 2, x[:, None])
    A = q[:, None]*dP - x[:, None]*P
    G = A.T @ (rho[:, None]*A) + 2*P.T @ (rho[:, None]*P)
    d = (rho*b*q) @ P
    l = (rho*q*df**2) @ A
    g = np.linalg.cholesky(G)
    a, r = np.linalg.solve(g, np.column_stack((d, l))).T
    z = contact-np.cumsum(a*a)
    y = T-np.cumsum(r*r)
    projected = np.cumsum(a*r)
    assert min(z) >= -1e-10*max(1., contact) and min(y) >= -1e-10*max(1., T)
    assert np.all((mixed-projected)**2 <= z*y + 2e-8*max(1., T*contact))
    return m, M, K, y, z, projected


def floors(out, copies):
    m, M, K, y, z, projected = out
    residual = np.maximum(0., z)*(y+(copies-1)*M*M)
    bound = (K-2*(projected + np.sqrt(residual)))/M
    assert np.max(bound) <= m+1.e-6
    assert np.min(np.diff(bound)) >= -1.e-6
    return bound


if __name__ == "__main__":
    print("b   copies     true_gap       rank1       rank2       rank4       rank6")
    for coupling in (1., 4., 9., 16., 25.):
        result = calc(coupling)
        check = calc(coupling, modes=64, nodes=256)
        for boxes in (1, 16, 256, 4096):
            row = floors(result, boxes)
            np.testing.assert_allclose(row, floors(check, boxes), rtol=2e-6, atol=2e-5)
            print(f"{coupling:2.0f} {boxes:7d} {result[0]:12.6f}", end="")
            print("".join(f"{row[i]:12.6f}" for i in [0, 1, 3, 5]))
