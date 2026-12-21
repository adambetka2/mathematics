"""
Test TWO things on #298 (FEI Conjecture):
1. Continuous relaxation: Maximize H_{!=0}(g_hat^2) / I^{(1)}(g) over g in [-1, 1]^{2^n}
   using projected gradient ascent (with analytic gradients!).
   Also check if any continuous g in [-1, 1]^{2^n} beats the Boolean optimum,
   OR if the maximum is ALWAYS attained at Boolean vertices {-1, 1}^{2^n} (or exceeds 6.5)!
2. Inspect the n=6 SA-found 6.27895 function and test structured non-monotone /
   recursive / generalized-addressing / Hod-lexicographic families up to n=16!
"""
import math
import numpy as np

def fwht(a):
    x = a.astype(np.float64, copy=True)
    n = x.shape[0]
    h = 1
    while h < n:
        x = x.reshape(-1, 2 * h)
        u = x[:, :h].copy()
        v = x[:, h:].copy()
        x[:, :h] = u + v
        x[:, h:] = u - v
        h <<= 1
    return x.ravel() / n

def fwht_unnorm(a):
    x = a.astype(np.float64, copy=True)
    n = x.shape[0]
    h = 1
    while h < n:
        x = x.reshape(-1, 2 * h)
        u = x[:, :h].copy()
        v = x[:, h:].copy()
        x[:, :h] = u + v
        x[:, h:] = u - v
        h <<= 1
    return x.ravel()

def l1_influence_and_grad(g, n):
    """I^(1)(g) = sum_{i=1}^n E_x |g(x) - g(x^i)| / 2, plus subgradient wrt g."""
    N = 1 << n
    total = 0.0
    grad = np.zeros(N, dtype=np.float64)
    for b in range(n):
        step = 1 << b
        gr = g.reshape(-1, 2 * step)
        diff = gr[:, :step] - gr[:, step:]
        total += float(np.sum(np.abs(diff))) / N  # each pair counted twice in E_x, divided by 2 -> sum|diff|/N
        sgn = np.sign(diff) / N
        grad_r = grad.reshape(-1, 2 * step)
        grad_r[:, :step] += sgn
        grad_r[:, step:] -= sgn
    return total, grad

def entropy_and_grad(g, exclude_empty=True):
    """H(g_hat^2) (optionally excluding S=empty) and gradient wrt g."""
    N = g.shape[0]
    ghat = fwht(g)
    w = ghat * ghat
    if exclude_empty:
        w_use = w.copy()
        w_use[0] = 0.0
    else:
        w_use = w
    nz = w_use > 1e-300
    H = float(-np.sum(w_use[nz] * np.log2(w_use[nz])))
    # dH / d(ghat_S) = -2 * ghat_S * (log2(w_S) + 1/ln(2))
    dH_dghat = np.zeros(N, dtype=np.float64)
    inv_ln2 = 1.0 / math.log(2.0)
    dH_dghat[nz] = -2.0 * ghat[nz] * (np.log2(w_use[nz]) + inv_ln2)
    if exclude_empty:
        dH_dghat[0] = 0.0
    # ghat = (1/N) W g => dH/dg = (1/N) W (dH/dghat) = fwht(dH_dghat)
    dH_dg = fwht(dH_dghat)
    return H, dH_dg

def test_l1_relaxation(n, restarts=8, steps=600):
    rng = np.random.default_rng(2026 + n)
    N = 1 << n
    best_ratio = 0.0
    best_g = None
    best_bool_dist = 0.0
    for rep in range(restarts):
        if rep == 0:
            g = rng.uniform(-1.0, 1.0, size=N)
        elif rep == 1:
            g = rng.normal(0.0, 0.3, size=N)
            g = np.clip(g, -1.0, 1.0)
        elif rep == 2:
            # Start near clipped linear function!
            idx = np.arange(N, dtype=np.uint32)
            pc = np.zeros(N, dtype=np.float64)
            for b in range(n):
                pc += 1.0 - 2.0 * ((idx >> b) & 1)
            g = np.clip(pc / math.sqrt(n), -1.0, 1.0)
        elif rep == 3:
            # Start near random Boolean
            g = rng.choice([-1.0, 1.0], size=N)
        else:
            # Start near small-amplitude or skewed function
            scale = 0.1 * (rep - 2)
            g = np.clip(rng.uniform(-scale, scale, size=N), -1.0, 1.0)

        for st in range(steps):
            H, dH = entropy_and_grad(g, exclude_empty=True)
            I1, dI = l1_influence_and_grad(g, n)
            if I1 < 1e-12:
                g += rng.normal(0, 0.01, size=N)
                g = np.clip(g, -1.0, 1.0)
                continue
            r = H / I1
            if r > best_ratio:
                best_ratio = r
                best_g = g.copy()
            # Gradient of H / I1 = (dH * I1 - H * dI) / I1^2
            grad = (dH * I1 - H * dI) / (I1 * I1)
            gnorm = float(np.linalg.norm(grad))
            if gnorm > 1e-12:
                lr = 0.15 * (0.05 ** (st / steps)) * math.sqrt(N)
                g = np.clip(g + lr * grad / gnorm, -1.0, 1.0)

    H, _ = entropy_and_grad(best_g, exclude_empty=True)
    H_full, _ = entropy_and_grad(best_g, exclude_empty=False)
    I1, _ = l1_influence_and_grad(best_g, n)
    # Check how close best_g is to Boolean (or 2-valued)
    max_abs = float(np.max(np.abs(best_g)))
    mean_abs = float(np.mean(np.abs(best_g)))
    frac_ext = float(np.mean(np.abs(best_g) > 0.99))
    print(f"n={n:2d}: max H_!=0 / I^(1) = {best_ratio:.5f} (H_!=0={H:.4f}, H_full={H_full:.4f}, I1={I1:.4f}, "
          f"mean|g|={mean_abs:.3f}, max|g|={max_abs:.3f}, frac(|g|>.99)={frac_ext:.3f})")
    return best_ratio, best_g

def test_l1_special_families():
    print("\n=== Test Specific Non-Boolean [-1, 1] Candidates for H_!=0 / I^(1) ===")
    for n in [6, 8, 10, 12, 14]:
        N = 1 << n
        idx = np.arange(N, dtype=np.uint32)
        s = np.zeros(N, dtype=np.float64)
        for b in range(n):
            s += 1.0 - 2.0 * ((idx >> b) & 1)
        # 1. Clipped linear with various slopes
        best_clip = (0.0, 0.0)
        for c in [0.2, 0.5, 1.0, 2.0, 4.0]:
            g = np.clip(c * s / math.sqrt(n), -1.0, 1.0)
            H, _ = entropy_and_grad(g, exclude_empty=True)
            I1, _ = l1_influence_and_grad(g, n)
            if H / I1 > best_clip[0]:
                best_clip = (H / I1, c)
        # 2. Indicator of small Hamming ball (or Gaussian kernel exp(-alpha * |x|))
        g_ham = np.exp(-0.5 * (n - s) / 2.0)  # product function!
        H_h, _ = entropy_and_grad(g_ham, exclude_empty=True)
        I1_h, _ = l1_influence_and_grad(g_ham, n)
        # 3. Smooth Tribes: prod_t (1 - prod_j (1 + x_{t,j})/2) -> wait, that's Boolean!
        # Try g(x) = tanh(c * s / sqrt(n))
        g_th = np.tanh(1.5 * s / math.sqrt(n))
        H_t, _ = entropy_and_grad(g_th, exclude_empty=True)
        I1_t, _ = l1_influence_and_grad(g_th, n)
        # 4. Random noise-smoothed Boolean: T_rho f for AND_n and Tribes!
        # For AND_n: T_rho(1_{all 1})(x) = ((1+rho)/2)^{#1} ((1-rho)/2)^{#0}, wait rescale to [-1,1]:
        # T_rho(f) has hat(T_rho f)(S) = rho^{|S|} hat(f)(S)
        f_and = np.ones(N); f_and[0] = -1.0
        fhat = fwht(f_and)
        pc = np.zeros(N, dtype=np.int32)
        for b in range(n): pc += (idx >> b) & 1
        best_trho = (0.0, 0.0)
        for rho in [0.5, 0.7, 0.85, 0.95, 1.0]:
            ghat = (rho ** pc) * fhat
            g_r = fwht_unnorm(ghat)
            H_r, _ = entropy_and_grad(g_r, exclude_empty=True)
            I1_r, _ = l1_influence_and_grad(g_r, n)
            if I1_r > 1e-12 and H_r / I1_r > best_trho[0]:
                best_trho = (H_r / I1_r, rho)
        print(f"n={n:2d}: clip_lin={best_clip[0]:.4f}(c={best_clip[1]}), exp_ham={H_h/I1_h:.4f}, "
              f"tanh={H_t/I1_t:.4f}, T_rho(AND_n)={best_trho[0]:.4f}(rho={best_trho[1]})")

if __name__ == "__main__":
    print("=== Continuous [-1, 1] Optimization of H_!=0(g_hat^2) / I^(1)(g) ===")
    for n in [3, 4, 5, 6, 7, 8, 9, 10]:
        test_l1_relaxation(n, restarts=8, steps=500 if n <= 8 else 300)
    test_l1_special_families()
