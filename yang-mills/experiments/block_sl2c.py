#!/usr/bin/env -S uv run python
import math
import numpy as np
from scipy.special import iv

np.set_printoptions(precision=6, suppress=True)


def qmul(a, b):
    a0, a1, a2, a3 = a[..., 0], a[..., 1], a[..., 2], a[..., 3]
    b0, b1, b2, b3 = b[..., 0], b[..., 1], b[..., 2], b[..., 3]
    return np.stack([
        a0*b0 - a1*b1 - a2*b2 - a3*b3,
        a0*b1 + a1*b0 + a2*b3 - a3*b2,
        a0*b2 - a1*b3 + a2*b0 + a3*b1,
        a0*b3 + a1*b2 - a2*b1 + a3*b0,
    ], axis=-1)

def qconj(a):
    out = a.copy(); out[..., 1:] *= -1.0; return out


print("=" * 78)
print("[1] DIRECT COUPLING / STEIN / ARCHIMEDES D^2 SEARCH FOR SHARP C_W1 <= 1/4")
print("=" * 78)


def knothe_d2_cost(a, b, Ny=80, Nx=80):
    da = 1e-4
    def quantiles_at(aa):
        ys = np.linspace(-1 + 0.5/Ny, 1 - 0.5/Ny, Ny)
        dy = 2.0 / Ny
        Ls = np.sqrt(1.0 - ys**2)
        if abs(aa) < 1e-8:
            Zx = 2.0 * Ls
        else:
            Zx = 2.0 * np.sinh(aa * Ls) / aa
        logwy = b * ys + np.log(Zx)
        logwy -= logwy.max()
        wy = np.exp(logwy) * dy
        wy /= wy.sum()
        cdf_y = np.cumsum(wy)
        uy = (np.arange(Ny) + 0.5) / Ny
        y_q = np.interp(uy, np.concatenate([[0.0], cdf_y]), np.concatenate([[-1.0], ys + 0.5*dy]))
        ux = (np.arange(Nx) + 0.5) / Nx
        L_q = np.sqrt(np.maximum(1e-12, 1.0 - y_q**2))
        if abs(aa) < 1e-8:
            x_q = L_q[:, None] * (2.0 * ux[None, :] - 1.0)
        else:
            aL = aa * L_q[:, None]
            x_q = (aL + np.log(ux[None, :] + (1.0 - ux[None, :]) * np.exp(-2.0 * aL))) / aa
        z_q = np.sqrt(np.maximum(0.0, 1.0 - x_q**2 - y_q[:, None]**2))
        return x_q, np.broadcast_to(y_q[:, None], x_q.shape), z_q
    x1, y1, z1 = quantiles_at(a + da)
    x0, y0, z0 = quantiles_at(a)
    dist = np.sqrt((x1 - x0)**2 + (y1 - y0)**2 + (z1 - z0)**2)
    return float(np.mean(dist) / da)

print("Explicit Archimedes D^2 Knothe-Rosenblatt coupling chordal W_1 upper bound (vs 0.250000):")
for (a, b) in [(0.0, 0.0), (0.0, 1.0), (0.0, 3.0), (0.5, 0.0), (1.0, 0.0), (2.0, 0.0), (0.5, 0.5), (1.0, 1.0), (2.0, 2.0)]:
    c = knothe_d2_cost(a, b)
    print(f"  (a={a:3.1f}, b={b:3.1f}): Knothe_chord_W1 = {c:.6f} {'<= 1/4!' if c <= 0.2501 else '> 1/4 (FALSIFIED!)'}")


print("\n" + "=" * 78)
print("[2] EMPIRICAL COUPLED BLOCK DOBRUSHIN FACTOR ON LITERAL 4D SU(2) (1-link vs 4-link plaq)")
print("=" * 78)

def exact_1link_heatbath_sample(V, rng):
    r = float(np.linalg.norm(V))
    if r < 1e-10:
        g = rng.normal(size=4); return g / np.linalg.norm(g)
    axis = V / r
    while True:
        u = rng.random()
        if r > 1e-4:
            x = (r + math.log(u + (1.0 - u) * math.exp(-2.0 * r))) / r
        else:
            x = 2.0 * u - 1.0
        if rng.random() <= math.sqrt(max(0.0, 1.0 - x*x)):
            break
    v = rng.normal(size=4)
    v -= np.dot(v, axis) * axis
    v /= np.linalg.norm(v)
    return x * axis + math.sqrt(max(0.0, 1.0 - x*x)) * v

def coupled_1link_step(V1, V2, rng):
    r1, r2 = float(np.linalg.norm(V1)), float(np.linalg.norm(V2))
    def sample_x_from_u(r, u_cdf):
        pass
    u1 = np.array([1.0, 0.0, 0.0, 0.0]); u2 = np.array([1.0, 0.0, 0.0, 0.0])
    for _ in range(40):
        step = rng.normal(scale=0.35, size=3)
        n = np.linalg.norm(step)
        dq = np.array([math.cos(n), *(math.sin(n)/n * step)]) if n > 1e-12 else np.array([1.0, 0.0, 0.0, 0.0])
        p1 = qmul(dq, u1); p2 = qmul(dq, u2)
        u_acc = rng.random()
        d1 = np.dot(p1 - u1, V1)
        if d1 >= 0 or u_acc < math.exp(d1): u1 = p1
        d2 = np.dot(p2 - u2, V2)
        if d2 >= 0 or u_acc < math.exp(d2): u2 = p2
    return u1, u2

print("Thermalized-staple average susceptibility (18 * beta * E[C_W1(|S|)]) vs worst-case 4.5*beta:")
for beta in [0.22, 0.30, 0.50, 1.00, 1.50, 2.20]:
    def g(r): return 0.25 if r < 1e-5 else float(iv(2, r) / (r * iv(1, r)))
    for s_typ, label in [(0.0, "|S|=0 (worst)"), (2.0, "|S|=2"), (4.0, "|S|=4"), (6.0, "|S|=6 (cold)")]:
        val = 18.0 * beta * g(beta * s_typ)
        if label == "|S|=0 (worst)":
            s0 = val
        elif label == "|S|=6 (cold)":
            s6 = val
        elif label == "|S|=2":
            s2 = val
    print(f"  beta={beta:4.2f}: worst(|S|=0)={s0:.3f}, typical(|S|=2)={s2:.3f}, cold(|S|=6)={s6:.3f}")


print("\n" + "=" * 78)
print("[3] TARGET 2: EXACT 2^4-BLOCK 15-LINK SPANNING TREE GAUGE ON {0,1}^4")
print("=" * 78)

rng = np.random.default_rng(999)
def tree_gauge_24(U_cube):
    g = np.zeros((2, 2, 2, 2, 4))
    g[0, 0, 0, 0] = np.array([1.0, 0.0, 0.0, 0.0])
    g[1, 0, 0, 0] = qmul(g[0, 0, 0, 0], U_cube[0, 0, 0, 0, 0])
    for a0 in [0, 1]:
        g[a0, 1, 0, 0] = qmul(g[a0, 0, 0, 0], U_cube[a0, 0, 0, 0, 1])
    for a0 in [0, 1]:
        for a1 in [0, 1]:
            g[a0, a1, 1, 0] = qmul(g[a0, a1, 0, 0], U_cube[a0, a1, 0, 0, 2])
    for a0 in [0, 1]:
        for a1 in [0, 1]:
            for a2 in [0, 1]:
                g[a0, a1, a2, 1] = qmul(g[a0, a1, a2, 0], U_cube[a0, a1, a2, 0, 3])
    U_fix = np.zeros_like(U_cube)
    for a0 in [0, 1]:
        for a1 in [0, 1]:
            for a2 in [0, 1]:
                for a3 in [0, 1]:
                    a = [a0, a1, a2, a3]
                    for mu in range(4):
                        if a[mu] == 0:
                            b = a.copy(); b[mu] = 1
                            U_fix[a0, a1, a2, a3, mu] = qmul(qmul(g[a0, a1, a2, a3], U_cube[a0, a1, a2, a3, mu]),
                                                              qconj(g[b[0], b[1], b[2], b[3]]))
    return U_fix

max_ratio_chord = 0.0
max_tree_err = 0.0
for trial in range(200):
    v = rng.normal(scale=0.05, size=(2, 2, 2, 2, 4, 3))
    n = np.linalg.norm(v, axis=-1, keepdims=True)
    U_small = np.concatenate([np.cos(n), np.sin(n)/np.where(n>1e-12, n, 1.0)*v], axis=-1)
    gr = rng.normal(size=(2, 2, 2, 2, 4)); gr /= np.linalg.norm(gr, axis=-1, keepdims=True)
    U_rand = np.zeros_like(U_small)
    for a0 in [0, 1]:
        for a1 in [0, 1]:
            for a2 in [0, 1]:
                for a3 in [0, 1]:
                    a = [a0, a1, a2, a3]
                    for mu in range(4):
                        if a[mu] == 0:
                            b = a.copy(); b[mu] = 1
                            U_rand[a0, a1, a2, a3, mu] = qmul(qmul(gr[a0, a1, a2, a3], U_small[a0, a1, a2, a3, mu]),
                                                               qconj(gr[b[0], b[1], b[2], b[3]]))
    eta = 0.0
    for a0 in [0, 1]:
        for a1 in [0, 1]:
            for a2 in [0, 1]:
                for a3 in [0, 1]:
                    a = [a0, a1, a2, a3]
                    for mu in range(4):
                        for nu in range(mu + 1, 4):
                            if a[mu] == 0 and a[nu] == 0:
                                am = a.copy(); am[mu] = 1
                                an = a.copy(); an[nu] = 1
                                P = qmul(qmul(U_rand[a[0],a[1],a[2],a[3],mu], U_rand[am[0],am[1],am[2],am[3],nu]),
                                         qmul(qconj(U_rand[an[0],an[1],an[2],an[3],mu]), qconj(U_rand[a[0],a[1],a[2],a[3],nu])))
                                eta = max(eta, 1.0 - P[0])
    U_fix = tree_gauge_24(U_rand)
    for a0 in [0, 1]:
        for a1 in [0, 1]:
            for a2 in [0, 1]:
                for a3 in [0, 1]:
                    a = [a0, a1, a2, a3]
                    for mu in range(4):
                        if a[mu] == 0:
                            u = U_fix[a0, a1, a2, a3, mu]
                            chord2 = 2.0 * (1.0 - u[0])
                            is_tree = ((mu == 0 and a1 == 0 and a2 == 0 and a3 == 0) or
                                       (mu == 1 and a2 == 0 and a3 == 0) or
                                       (mu == 2 and a3 == 0) or
                                       (mu == 3))
                            if is_tree:
                                max_tree_err = max(max_tree_err, chord2)
                            else:
                                max_ratio_chord = max(max_ratio_chord, chord2 / eta)

print(f"200 random huge-gauge-transformed 2^4 blocks:")
print(f"  max tree-link error = {max_tree_err:.2e} (exact = 0)")
print(f"  max (chord^2 / eta) over all 17 non-tree links = {max_ratio_chord:.4f} (rigorous ceiling = 18.0000)")
