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

def fei_basic(f):
    N = f.shape[0]
    n = int(round(math.log2(N)))
    fhat = fwht(f)
    w = fhat * fhat
    idx = np.arange(N, dtype=np.uint32)
    pc = np.zeros(N, dtype=np.int32)
    for b in range(n): pc += (idx >> b) & 1
    I = float(np.sum(pc * w))
    nz = w[w > 1e-300]
    H = float(-np.sum(nz * np.log2(nz)))
    mean = float(fhat[0])
    br = H / (I - 1.0) if (abs(mean) < 1e-12 and I > 1.0 + 1e-12) else float('nan')
    return H, I, H / I if I > 1e-12 else 0.0, mean, br, fhat

def step_ratio_all(f):
    N = f.shape[0]
    n = int(round(math.log2(N)))
    H, I, r, mean, br, _ = fei_basic(f)
    ratios = []
    for b in range(n):
        step = 1 << b
        fr = f.reshape(-1, 2 * step)
        fp = fr[:, :step].ravel()
        fm = fr[:, step:].ravel()
        inf_b = float(np.mean(fp != fm))
        if inf_b > 1e-12:
            Hp, _, _, _, _, _ = fei_basic(fp)
            Hm, _, _, _, _, _ = fei_basic(fm)
            ratios.append((H - 0.5 * (Hp + Hm)) / inf_b)
    return H, I, r, mean, min(ratios), max(ratios)

def test_alternating_and_or():
    print("=== 1. Alternating Read-Once AND-OR Formulas (Han's Obstruction Check) ===")
    def build_and_or(depth, top_is_or=True):
        if depth == 0:
            return np.array([1.0, -1.0])
        sub = build_and_or(depth - 1, not top_is_or)
        a = sub[:, None]
        b = sub[None, :]
        if top_is_or:
            res = np.where((a < 0) | (b < 0), -1.0, 1.0)
        else:
            res = np.where((a < 0) & (b < 0), -1.0, 1.0)
        return res.ravel()

    for d in [2, 3, 4]:
        for top in [True, False]:
            f = build_and_or(d, top)
            H, I, r, mean, mn, mx = step_ratio_all(f)
            print(f"AltAND-OR(d={d}, n={1<<d:2d}, top={'OR' if top else 'AND':3s}): H={H:.4f}, I={I:.4f}, H/I={r:.4f}, mean={mean:.4f}, step_ratio=[{mn:.4f}, {mx:.4f}]")

    def build_maj3(depth):
        if depth == 0:
            return np.array([1.0, -1.0])
        sub = build_maj3(depth - 1)
        a = sub[:, None, None]
        b = sub[None, :, None]
        c = sub[None, None, :]
        return np.where(a + b + c > 0, 1.0, -1.0).ravel()

    for d in [1, 2]:
        f = build_maj3(d)
        H, I, r, mean, mn, mx = step_ratio_all(f)
        print(f"RecMaj3(d={d}, n={3**d:2d}): H={H:.4f}, I={I:.4f}, H/I={r:.4f}, H/(I-1)={H/(I-1):.4f}, step_ratio=[{mn:.4f}, {mx:.4f}]")

def exact_odonnell_tan_unbalanced_composition():
    print("\n=== 2. Recovering Exact n=6 Record (6.27895) & Lifted Search n=7,8,9 ===")
    rng = np.random.default_rng(7)
    n = 6; N = 64
    f = np.ones(N); f[N//2:] = -1.0
    f = np.ones(N); f[rng.choice(N, size=N//2, replace=False)] = -1.0
    H, I, _, _, cur, _ = fei_basic(f)
    if math.isnan(cur): cur = 0.0
    best = (cur, f.copy())
    pos = list(np.where(f > 0)[0]); neg = list(np.where(f < 0)[0])
    for st in range(5000):
        T = 0.2 * (0.002 ** (st / 5000))
        pi = rng.integers(len(pos)); ni = rng.integers(len(neg))
        a, b = pos[pi], neg[ni]
        f[a] = -1.0; f[b] = 1.0
        Hn, In, _, _, val, _ = fei_basic(f)
        if math.isnan(val): val = 0.0
        if val >= cur or rng.random() < math.exp((val - cur) / T):
            cur = val; pos[pi] = b; neg[ni] = a
            if val > best[0]: best = (val, f.copy())
        else:
            f[a] = 1.0; f[b] = -1.0
    val, f6 = best
    H, I, r, mean, br, fhat = fei_basic(f6)
    infs = []
    for b in range(n):
        step = 1 << b
        fr = f6.reshape(-1, 2 * step)
        infs.append(float(np.mean(fr[:, :step] != fr[:, step:])))
    print(f"n=6 best: H/(I-1) = {br:.6f} (H={H:.6f}, I={I:.6f}), coord infs = {[round(x, 4) for x in sorted(infs, reverse=True)]}")
    print("\n=== 3. Hod's Balanced Two-Branch Lexicographic Functions (n=6..14) ===")
    for nn in [6, 8, 10, 12, 14]:
        M = 1 << (nn - 1)
        best_hod = (0.0, None)
        cands = list(range(1, min(M // 2, 120)))
        for frac in np.linspace(0.01, 0.49, 100):
            w = int(round(frac * M))
            if 1 <= w < M // 2:
                cands.append(w)
        for num, den in [(1,3),(2,5),(3,7),(3,8),(5,12),(5,16),(7,16),(11,32),(13,32),(21,64),(43,128),(85,256),(171,512),(341,1024)]:
            w = int(round(M * num / den))
            if 1 <= w < M // 2:
                cands.append(w)
        for w in sorted(set(cands)):
            gp = np.ones(M); gp[w:] = -1.0
            gm = np.ones(M); gm[M - w:] = -1.0
            fb = np.concatenate([gp, gm])
            Hb, Ib, _, _, brb, _ = fei_basic(fb)
            if brb > best_hod[0]:
                best_hod = (brb, w, Hb, Ib)
        print(f"n={nn:2d}: Hod-monotone-lex best H/(I-1) = {best_hod[0]:.6f} (w={best_hod[1]}/{M}={best_hod[1]/M:.5f}, H={best_hod[2]:.4f}, I={best_hod[3]:.4f})")

    print("\n=== 4. General Multi-Branch Lexicographic & XOR-Masked Non-Monotone Tests (n=12) ===")
    nn = 12
    M = 1 << (nn - 2)
    rng = np.random.default_rng(999)
    best_4 = (0.0, None)
    for _ in range(400):
        w0 = int(rng.integers(0, M // 2))
        w1 = int(rng.integers(w0, M))
        w2 = int(rng.integers(w0, M))
        w3 = 2 * M - w0 - w1 - w2
        if not (max(w1, w2) <= w3 <= M):
            continue
        branches = []
        for w in [w0, w1, w2, w3]:
            g = np.ones(M); g[w:] = -1.0
            branches.append(g)
        fb = np.concatenate(branches)
        Hb, Ib, _, _, brb, _ = fei_basic(fb)
        if not math.isnan(brb) and brb > best_4[0]:
            best_4 = (brb, (w0, w1, w2, w3), Hb, Ib)
    print(f"4-branch monotone lex (n=12): best H/(I-1) = {best_4[0]:.6f} at weights={best_4[1]} (H={best_4[2]:.4f}, I={best_4[3]:.4f})")

    for w_frac in [0.05, 0.1, 0.2, 0.3, 1/3, 0.4]:
        M12 = 1 << 12
        w = int(round(w_frac * M12))
        g = np.ones(M12); g[w:] = -1.0
        idx = np.arange(M12, dtype=np.uint32)
        q1 = np.where(((idx & 1) & ((idx >> 1) & 1)) == 1, -1.0, 1.0)
        q2 = np.where((((idx >> 10) & 1) & ((idx >> 11) & 1)) == 1, -1.0, 1.0)
        H1, I1, r1, _, _, _ = fei_basic(g * q1)
        H2, I2, r2, _, _, _ = fei_basic(g * q2)
        print(f"Lex(frac={w_frac:.2f}) * quad_low: H/I={r1:.4f} | * quad_high: H/I={r2:.4f}")

if __name__ == "__main__":
    test_alternating_and_or()
    exact_odonnell_tan_unbalanced_composition()
