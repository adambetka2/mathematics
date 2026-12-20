#!/usr/bin/env -S uv run python
"""How much of an excitation's electric cost can the vacuum cancel?

Checks for ym/notes/compensation.md. Every section prints the two sides of an
identity or the value of a control. Nothing here is evidence about
four-dimensional Yang-Mills beyond the stated finite models.

  A  one SU(2) plaquette: energy split and coupling derivative
  B  circle: softening of the gap equals the strain of the vacuum flow
  C  two-dimensional torus: the same identity for two different flow fields
  D  transverse-field Ising ring: cancellation becomes complete at criticality
  E  large-N rotor chain: asymptotically free, cancellation never complete
"""
import numpy as np
from scipy.linalg import eigh
from scipy.optimize import brentq
from scipy.integrate import quad


def header(s):
    print()
    print("=" * 72)
    print(s)
    print("=" * 72)


# ---------------------------------------------------------------------------
# A. One SU(2) plaquette in the character basis.
#    W(lam) = E + lam * B,  E chi_j = 4 j (j+1) chi_j,  B = 4 - 2 chi_{1/2}.
# ---------------------------------------------------------------------------
def plaquette(lam, n=200):
    j = np.arange(n) / 2.0
    E = np.diag(4.0 * j * (j + 1.0))
    hop = np.zeros((n, n))
    for i in range(n - 1):
        hop[i, i + 1] = hop[i + 1, i] = 1.0
    B = 4.0 * np.eye(n) - 2.0 * hop
    w, v = eigh(E + lam * B)
    return w, v, E, B


def section_a():
    header("A. One SU(2) plaquette: f = K + U and lam f' = U")
    print(f"{'lam':>8} {'gap f':>12} {'K':>12} {'U':>12} {'K+U-f':>10} "
          f"{'lam f` - U':>11} {'f/K':>8}")
    worst = 0.0
    for lam in [0.05, 0.2, 1.0, 5.0, 25.0, 125.0]:
        w, v, E, B = plaquette(lam)
        f = w[1] - w[0]
        ex = lambda M, k: v[:, k] @ M @ v[:, k]
        K = ex(E, 1) - ex(E, 0)
        U = lam * (ex(B, 1) - ex(B, 0))
        h = 1e-5 * lam
        wp = plaquette(lam + h)[0]
        wm = plaquette(lam - h)[0]
        fp = ((wp[1] - wp[0]) - (wm[1] - wm[0])) / (2 * h)
        worst = max(worst, abs(K + U - f), abs(lam * fp - U))
        print(f"{lam:8.2f} {f:12.7f} {K:12.7f} {U:12.7f} {K+U-f:10.1e} "
              f"{lam*fp-U:11.1e} {f/K:8.4f}")
    print(f"largest identity error {worst:.2e}")
    print("One plaquette gives nothing back: U > 0, and U/K tends to 1 (harmonic).")
    return worst


# ---------------------------------------------------------------------------
# B. Circle. Two families of measures:
#    (i)  Gibbs family       nu = exp(-lam V) / Z
#    (ii) ground-state family nu = Omega^2 for H = -d^2/dx^2 + lam V
#    Gap of the Dirichlet form int h'^2 dnu.  Flow field: (v nu)' = -d nu/d lam.
# ---------------------------------------------------------------------------
N1 = 301                                    # odd: no Nyquist mode
X1 = 2 * np.pi * np.arange(N1) / N1
DX1 = 2 * np.pi / N1
K1 = np.fft.fftfreq(N1, d=1.0 / N1)


def potential1(x):
    return np.cos(x) + 0.6 * np.cos(2 * x + 0.7) + 0.3 * np.sin(3 * x)


def d1(u):
    return np.real(np.fft.ifft(1j * K1 * np.fft.fft(u)))


def antiderivative1(u):
    """Mean-zero periodic antiderivative of a mean-zero function."""
    uh = np.fft.fft(u)
    out = np.zeros_like(uh)
    nz = K1 != 0
    out[nz] = uh[nz] / (1j * K1[nz])
    return np.real(np.fft.ifft(out))


D1 = np.column_stack([d1(e) for e in np.eye(N1)])   # differentiation matrix


def gibbs1(lam):
    w = np.exp(-lam * potential1(X1))
    return w / (w.sum() * DX1)


def ground1(lam):
    H = -D1 @ D1 + np.diag(lam * potential1(X1))
    H = 0.5 * (H + H.T)
    w, v = eigh(H, subset_by_index=[0, 1])
    om = np.abs(v[:, 0])
    nu = om**2 / ((om**2).sum() * DX1)
    return nu, w[1] - w[0]


def dirichlet_gap1(nu):
    """Smallest nonzero eigenvalue of int h'^2 dnu on L^2(nu), with eigenfunction."""
    A = D1.T @ (nu[:, None] * D1)               # int h' k' dnu, up to DX1
    A = 0.5 * (A + A.T)
    s = 1.0 / np.sqrt(nu)
    w, v = eigh(A * s[:, None] * s[None, :], subset_by_index=[0, 1])
    h = v[:, 1] * s
    h /= np.sqrt((h**2 * nu).sum() * DX1)
    return w[1], h


def strain_side1(nu, dnu, h, c=0.0):
    flux = -antiderivative1(dnu) + c            # v nu, any constant c allowed
    v = flux / nu
    hp = d1(h)
    return -2.0 * (d1(v) * hp**2 * nu).sum() * DX1


def section_b():
    header("B. Circle: f'(lam) = -2 int v' (h')^2 dnu  for every flow field v")
    worst = 0.0
    print("(i) Gibbs family nu = exp(-lam V)/Z")
    print(f"{'lam':>6} {'gap f':>12} {'f` (difference)':>17} {'strain c=0':>13} "
          f"{'strain c=.3':>13}")
    for lam in [0.5, 1.0, 2.0, 3.0]:
        h_ = 1e-4
        nu = gibbs1(lam)
        f, h = dirichlet_gap1(nu)
        fp = (dirichlet_gap1(gibbs1(lam + h_))[0]
              - dirichlet_gap1(gibbs1(lam - h_))[0]) / (2 * h_)
        dnu = (gibbs1(lam + h_) - gibbs1(lam - h_)) / (2 * h_)
        s0 = strain_side1(nu, dnu, h, 0.0)
        s1 = strain_side1(nu, dnu, h, 0.3)
        worst = max(worst, abs(fp - s0) / abs(fp), abs(fp - s1) / abs(fp))
        print(f"{lam:6.2f} {f:12.8f} {fp:17.8f} {s0:13.8f} {s1:13.8f}")
    print("(ii) ground-state family nu = Omega^2, H = -d^2/dx^2 + lam V")
    print(f"{'lam':>6} {'E1-E0':>12} {'Dirichlet gap':>14} {'f` (difference)':>17} "
          f"{'strain':>13} {'-b':>13}")
    for lam in [0.5, 1.0, 2.0, 3.0]:
        h_ = 1e-4
        nu, gapH = ground1(lam)
        f, h = dirichlet_gap1(nu)
        nup, gp = ground1(lam + h_)
        num_, gm = ground1(lam - h_)
        fp = (gp - gm) / (2 * h_)
        dnu = (nup - num_) / (2 * h_)
        s0 = strain_side1(nu, dnu, h, 0.0)
        V = potential1(X1)
        b = (V * nu).sum() * DX1 - (V * h**2 * nu).sum() * DX1
        worst = max(worst, abs(fp - s0) / abs(fp), abs(fp + b) / abs(fp),
                    abs(f - gapH) / gapH)
        print(f"{lam:6.2f} {gapH:12.8f} {f:14.8f} {fp:17.8f} {s0:13.8f} {-b:13.8f}")
    print(f"largest relative error {worst:.2e}")
    return worst


# ---------------------------------------------------------------------------
# C. Two-dimensional torus, Gibbs family. Two flow fields with the same
#    divergence: the gradient field and the gradient field plus a
#    nu-divergence-free field. Both must give f'.
# ---------------------------------------------------------------------------
N2 = 37                                     # odd: no Nyquist mode
G2 = 2 * np.pi * np.arange(N2) / N2
XX, YY = np.meshgrid(G2, G2, indexing="ij")
DA = (2 * np.pi / N2) ** 2
KX = np.fft.fftfreq(N2, d=1.0 / N2)[:, None] * np.ones((1, N2))
KY = np.ones((N2, 1)) * np.fft.fftfreq(N2, d=1.0 / N2)[None, :]


def potential2(x, y):
    return np.cos(x) + np.cos(y) + 0.7 * np.cos(x - 2 * y + 0.4) + 0.4 * np.sin(2 * x + y)


def dx2(u):
    return np.real(np.fft.ifft2(1j * KX * np.fft.fft2(u)))


def dy2(u):
    return np.real(np.fft.ifft2(1j * KY * np.fft.fft2(u)))


def gibbs2(lam):
    w = np.exp(-lam * potential2(XX, YY))
    return w / (w.sum() * DA)


def generator2(nu):
    """Matrix of L u = -(1/nu) div(nu grad u) in the Fourier-collocation basis."""
    n = N2 * N2
    L = np.zeros((n, n))
    for a in range(n):
        e = np.zeros(n)
        e[a] = 1.0
        u = e.reshape(N2, N2)
        Lu = -(dx2(nu * dx2(u)) + dy2(nu * dy2(u))) / nu
        L[:, a] = Lu.reshape(n)
    return L


def section_c():
    header("C. Torus: same f' from two flow fields with equal nu-divergence")
    worst = 0.0
    print(f"{'lam':>6} {'gap f':>12} {'f` (difference)':>17} {'gradient field':>16} "
          f"{'plus rotation':>15}")
    for lam in [0.4, 0.9]:
        def gap_and_mode(l):
            nu = gibbs2(l)
            L = generator2(nu)
            s = np.sqrt(nu).reshape(-1)
            S = (L * s[:, None]) / s[None, :]
            S = 0.5 * (S + S.T)
            w, v = eigh(S, subset_by_index=[0, 1])
            h = (v[:, 1] / s).reshape(N2, N2)
            h /= np.sqrt((h**2 * nu).sum() * DA)
            return w[1], h, nu, L
        f, h, nu, L = gap_and_mode(lam)
        h_ = 1e-4
        fp = (gap_and_mode(lam + h_)[0] - gap_and_mode(lam - h_)[0]) / (2 * h_)
        V = potential2(XX, YY)
        src = V - (V * nu).sum() * DA          # d log nu / d lam = -(V - <V>)
        # gradient field v = grad u with  div_nu v = -L u = V - <V>
        u = np.linalg.lstsq(L, -src.reshape(-1), rcond=None)[0].reshape(N2, N2)
        vx, vy = dx2(u), dy2(u)
        hx, hy = dx2(h), dy2(h)

        def strain(vx, vy):
            sxx, syy = dx2(vx), dy2(vy)
            sxy = 0.5 * (dy2(vx) + dx2(vy))
            return -2.0 * ((sxx * hx**2 + 2 * sxy * hx * hy + syy * hy**2) * nu).sum() * DA
        s_grad = strain(vx, vy)
        # add w = (1/nu) * rot(psi): div(nu w) = 0
        psi = np.sin(XX + YY) + 0.5 * np.cos(2 * XX - YY)
        wx, wy = dy2(psi) / nu, -dx2(psi) / nu
        s_rot = strain(vx + 0.2 * wx, vy + 0.2 * wy)
        worst = max(worst, abs(fp - s_grad) / abs(fp), abs(fp - s_rot) / abs(fp))
        print(f"{lam:6.2f} {f:12.8f} {fp:17.8f} {s_grad:16.8f} {s_rot:15.8f}")
        # force-balance form: with P = -V,  f' = int h <grad h, grad V> dnu
        #                                     = (1/2) int h^2 (lam |grad V|^2 - Lap V) dnu
        Vx, Vy = dx2(V), dy2(V)
        lapV = dx2(Vx) + dy2(Vy)
        fb1 = (h * (hx * Vx + hy * Vy) * nu).sum() * DA
        fb2 = 0.5 * (h**2 * (lam * (Vx**2 + Vy**2) - lapV) * nu).sum() * DA
        vac = ((lam * (Vx**2 + Vy**2) - lapV) * nu).sum() * DA
        worst = max(worst, abs(fp - fb1) / abs(fp), abs(fp - fb2) / abs(fp))
        print(f"       force balance: {fb1:14.8f} {fb2:14.8f}   vacuum defect {vac:9.1e}")
    print(f"largest relative error {worst:.2e}")
    return worst


# ---------------------------------------------------------------------------
# D. Transverse-field Ising ring: W = sum (1 - X_i) + lam sum (1 - Z_i Z_{i+1}).
#    Infinite chain: gap 2(1 - lam), so K = 2 and U = -2 lam.
# ---------------------------------------------------------------------------
def ising(lam, n=14):
    from scipy.sparse import coo_matrix, diags
    from scipy.sparse.linalg import eigsh
    dim = 1 << n
    states = np.arange(dim)
    rows, cols, vals = [states], [states], [np.full(dim, float(n))]
    Bdiag = np.zeros(dim)
    for i in range(n):
        rows.append(states)
        cols.append(states ^ (1 << i))
        vals.append(np.full(dim, -1.0))
        j = (i + 1) % n
        zz = 1 - 2 * (((states >> i) ^ (states >> j)) & 1)
        Bdiag += 1.0 - zz
    E = coo_matrix((np.concatenate(vals), (np.concatenate(rows), np.concatenate(cols))),
                   shape=(dim, dim)).tocsr()
    B = diags(Bdiag).tocsr()
    w, v = eigsh(E + lam * B, k=2, which="SA", tol=1e-12)
    order = np.argsort(w)
    w, v = w[order], v[:, order]
    ex = lambda M, k: v[:, k] @ (M @ v[:, k])
    f = w[1] - w[0]
    return f, ex(E, 1) - ex(E, 0), lam * (ex(B, 1) - ex(B, 0))


def section_d():
    header("D. Ising ring (14 sites): cancellation completes at the critical point")
    print(f"{'lam':>6} {'gap f':>10} {'2(1-lam)':>10} {'K':>10} {'U':>10} "
          f"{'-U/K':>8} {'f/K':>8}")
    for lam in [0.1, 0.3, 0.5, 0.7, 0.8]:
        f, K, U = ising(lam)
        print(f"{lam:6.2f} {f:10.6f} {2*(1-lam):10.6f} {K:10.6f} {U:10.6f} "
              f"{-U/K:8.4f} {f/K:8.4f}")
    print("Infinite chain: K = 2, U = -2 lam, surviving fraction 1 - lam -> 0.")


# ---------------------------------------------------------------------------
# E. Large-N rotor chain H = (g^2/2) sum L_i^2 - (1/g^2) sum n_i.n_{i+1},
#    t = g^2 N fixed. Gap equation:
#        int_{-pi}^{pi} dk/(2 pi)  1/sqrt(m^2 + 4 sin^2(k/2)) = 2/t .
#    Then (K-U)/(K+U) = d log m / d log t  (coupling derivative of the gap).
# ---------------------------------------------------------------------------
def lhs(m):
    val, _ = quad(lambda k: 1.0 / np.sqrt(m * m + 4 * np.sin(k / 2) ** 2),
                  0.0, np.pi, limit=400, points=[0.0])
    return val / np.pi


def gap_largeN(t):
    return brentq(lambda lm: lhs(np.exp(lm)) - 2.0 / t, -60.0, 8.0, xtol=1e-13)


def section_e():
    header("E. Large-N rotor chain: asymptotic freedom, cancellation never complete")
    print(f"{'t=g^2N':>8} {'gap m':>14} {'8 exp(-2pi/t)':>15} {'dlog m/dlog t':>14} "
          f"{'-U/K':>9} {'f/K':>9} {'t/pi':>8}")
    for t in [4.0, 2.0, 1.2, 0.8, 0.6, 0.45, 0.35]:
        lm = gap_largeN(t)
        h = 1e-4
        dl = (gap_largeN(t * (1 + h)) - gap_largeN(t * (1 - h))) / (2 * h)
        r = dl                                   # (K-U)/(K+U)
        print(f"{t:8.2f} {np.exp(lm):14.6e} {8*np.exp(-2*np.pi/t):15.6e} {dl:14.5f} "
              f"{(r-1)/(r+1):9.5f} {2/(1+r):9.5f} {t/np.pi:8.5f}")
    print("The surviving fraction f/K tends to t/pi: small, positive for every t > 0.")
    print()
    print("Flow field of the Gaussian vacuum, mode by mode. Variance of mode k is")
    print("t/(2 N w_k), w_k^2 = m^2 + 4 sin^2(k/2). Toward weak coupling, per unit")
    print("decrease of log t, mode k is stretched at the rate")
    print("    sigma_k = (1/2) [ m^2 r / w_k^2 - 1 ],   r = d log m / d log t.")
    print(f"{'t':>6} {'sigma at k=0':>14} {'(r-1)/2':>10} {'sigma at k=pi':>15} "
          f"{'-dlog(m/t)/dlog t /2':>22}")
    for t in [2.0, 0.8, 0.45, 0.35]:
        lm = gap_largeN(t)
        m = np.exp(lm)
        h = 1e-4
        r = (gap_largeN(t * (1 + h)) - gap_largeN(t * (1 - h))) / (2 * h)
        # check the rate against a difference quotient of the variances
        def logvar(tt, k):
            mm = np.exp(gap_largeN(tt))
            return np.log(tt) - 0.5 * np.log(mm * mm + 4 * np.sin(k / 2) ** 2)
        s0 = -0.5 * (logvar(t * (1 + h), 0.0) - logvar(t * (1 - h), 0.0)) / (2 * h)
        spi = -0.5 * (logvar(t * (1 + h), np.pi) - logvar(t * (1 - h), np.pi)) / (2 * h)
        print(f"{t:6.2f} {s0:14.5f} {(r-1)/2:10.5f} {spi:15.5f} {(r-1)/2:22.5f}")
    print("Only modes with |k| of order m are stretched. The rate is the same in")
    print("every volume, and the lowest mode loses exactly twice its stretching.")


# ---------------------------------------------------------------------------
# F. The variational inequality. E0 is concave in lam, and the excited state
#    at lam is a trial state for the vacuum at lam + d:
#        <B>_0(lam) - <B>_1(lam)  <=  f(lam)/d + [ <B>_0(lam) - <B>_0(lam+d) ].
# ---------------------------------------------------------------------------
def ising_means(lam, n=12):
    from scipy.sparse import coo_matrix, diags
    from scipy.sparse.linalg import eigsh
    dim = 1 << n
    states = np.arange(dim)
    rows, cols, vals = [states], [states], [np.full(dim, float(n))]
    Bdiag = np.zeros(dim)
    for i in range(n):
        rows.append(states)
        cols.append(states ^ (1 << i))
        vals.append(np.full(dim, -1.0))
        j = (i + 1) % n
        Bdiag += 1.0 - (1 - 2 * (((states >> i) ^ (states >> j)) & 1))
    E = coo_matrix((np.concatenate(vals), (np.concatenate(rows), np.concatenate(cols))),
                   shape=(dim, dim)).tocsr()
    B = diags(Bdiag).tocsr()
    w, v = eigsh(E + lam * B, k=2, which="SA", tol=1e-12)
    order = np.argsort(w)
    w, v = w[order], v[:, order]
    return w[1] - w[0], v[:, 0] @ (B @ v[:, 0]), v[:, 1] @ (B @ v[:, 1])


def section_f():
    header("F. Variational inequality: give-back <= f/d + what the vacuum sheds over d")
    n = 12
    print(f"Ising ring, {n} sites. Trivial bound on the give-back: 2n = {2*n}.")
    print(f"{'lam':>6} {'gap f':>9} {'give-back b':>12} {'best bound':>11} {'at d':>7} "
          f"{'2 sqrt(f chi)':>14}")
    ok = True
    for lam in [0.3, 0.6, 0.8]:
        f, b0, b1 = ising_means(lam, n)
        b = b0 - b1
        best, arg = np.inf, None
        for d in np.geomspace(0.01, 2.0, 40):
            _, b0d, _ = ising_means(lam + d, n)
            rhs = f / d + (b0 - b0d)
            ok = ok and (b <= rhs + 1e-9)
            if rhs < best:
                best, arg = rhs, d
        eps = 1e-3
        chi = (ising_means(lam - eps, n)[1] - ising_means(lam + eps, n)[1]) / (2 * eps)
        print(f"{lam:6.2f} {f:9.5f} {b:12.5f} {best:11.5f} {arg:7.3f} {2*np.sqrt(f*chi):14.5f}")
    print("inequality held at every tested d:", ok)
    return ok


# ---------------------------------------------------------------------------
# G. The vacuum term of the balance as a strain. The field -grad log(rho)
#    carries rho along the heat flow, and its strain is -2 Hess(l), l = log psi.
#    Flat torus, kappa = 1, no curvature:
#       d/ds gap(e^{s Lap} rho) at s = 0  =  4 int Hess l (grad h, grad h) drho
#                                         =  -2 m^2 + 2 int |Hess h|^2 drho .
# ---------------------------------------------------------------------------
def section_g():
    header("G. Balance: the vacuum term is the strain of the heat flow of the vacuum")
    n = N2 * N2
    Lap = np.zeros((n, n))
    for a in range(n):
        e = np.zeros(n)
        e[a] = 1.0
        u = e.reshape(N2, N2)
        Lap[:, a] = (dx2(dx2(u)) + dy2(dy2(u))).reshape(n)
    V = potential2(XX, YY)

    def gap_of(r):
        L = generator2(r)
        sq = np.sqrt(r).reshape(-1)
        S = (L * sq[:, None]) / sq[None, :]
        S = 0.5 * (S + S.T)
        ww, vv = eigh(S, subset_by_index=[0, 1])
        hh = (vv[:, 1] / sq).reshape(N2, N2)
        hh /= np.sqrt((hh**2 * r).sum() * DA)
        return ww[1], hh

    def heat(r, sgm):
        return np.real(np.fft.ifft2(np.exp(-sgm * (KX**2 + KY**2)) * np.fft.fft2(r)))

    worst = 0.0
    print(f"{'lam':>6} {'E1-E0':>11} {'Dirichlet gap':>14} {'d gap/ds':>12} "
          f"{'4 int Hess l':>13} {'-2m^2+2 bend':>13} {'mean part':>10} {'connected':>10}")
    for lam in [0.6, 1.5]:
        H = -Lap + np.diag(lam * V.reshape(n))
        H = 0.5 * (H + H.T)
        w, v = eigh(H, subset_by_index=[0, 1])
        om = np.abs(v[:, 0]).reshape(N2, N2)
        rho = om**2 / ((om**2).sum() * DA)
        m = w[1] - w[0]
        f, h = gap_of(rho)
        ds = 2e-4
        fp = (gap_of(heat(rho, ds))[0] - gap_of(heat(rho, -ds))[0]) / (2 * ds)
        ell = 0.5 * np.log(rho)
        lx, ly = dx2(ell), dy2(ell)
        lxx, lyy, lxy = dx2(lx), dy2(ly), dx2(ly)
        hx, hy = dx2(h), dy2(h)
        strain = 4 * ((lxx * hx**2 + 2 * lxy * hx * hy + lyy * hy**2) * rho).sum() * DA
        hxx, hyy, hxy = dx2(hx), dy2(hy), dx2(hy)
        bend = ((hxx**2 + 2 * hxy**2 + hyy**2) * rho).sum() * DA
        bal = -2 * f**2 + 2 * bend
        # mean of Hess l is -2 <grad l (x) grad l>; split the strain accordingly
        mean_xx = (lxx * rho).sum() * DA
        mean_yy = (lyy * rho).sum() * DA
        mean_xy = (lxy * rho).sum() * DA
        fish_xx = (lx * lx * rho).sum() * DA
        fish_yy = (ly * ly * rho).sum() * DA
        fish_xy = (lx * ly * rho).sum() * DA
        gxx = (hx * hx * rho).sum() * DA
        gyy = (hy * hy * rho).sum() * DA
        gxy = (hx * hy * rho).sum() * DA
        mean_part = 4 * (mean_xx * gxx + 2 * mean_xy * gxy + mean_yy * gyy)
        worst = max(worst, abs(fp - strain) / abs(fp), abs(fp - bal) / abs(fp),
                    abs(f - m) / m, abs(mean_xx + 2 * fish_xx), abs(mean_yy + 2 * fish_yy),
                    abs(mean_xy + 2 * fish_xy))
        print(f"{lam:6.2f} {m:11.7f} {f:14.7f} {fp:12.7f} {strain:13.7f} {bal:13.7f} "
              f"{mean_part:10.5f} {strain-mean_part:10.5f}")
    print("The vacuum term is -(1/2) times the strain column (kappa = 1). Its mean part is")
    print("never negative. Only the connected part can make the vacuum term negative.")
    print(f"largest error {worst:.2e}")
    return worst


if __name__ == "__main__":
    ea = section_a()
    eb = section_b()
    ec = section_c()
    section_d()
    section_e()
    section_f()
    eg = section_g()
    header("Summary")
    print(f"A identity error {ea:.1e}   B relative error {eb:.1e}   C relative error {ec:.1e}"
          f"   G error {eg:.1e}")
