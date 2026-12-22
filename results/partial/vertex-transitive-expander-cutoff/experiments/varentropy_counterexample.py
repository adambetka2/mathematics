import math
import numpy as np

def run_check(q=2, c_mult=9, ks=(2, 3, 4, 5)):
    print(f"\n=== G_n = Z_{q} \\wr (Z_L x (Z_k)^3) at t = {c_mult} * M^2 (M = k^3) ===")
    rng = np.random.default_rng(777 + q * 100 + c_mult)
    for k in ks:
        M = k ** 3
        t = c_mult * M * M
        n_trials = 600 if t <= 40000 else 250
        ranges = np.empty(n_trials)
        z_spans = np.empty(n_trials)
        nonzero_lamps = np.empty(n_trials)
        for tr in range(n_trials):
            steps = rng.poisson(t)
            dirs = rng.integers(0, 8, size=steps)
            dz = np.where(dirs == 0, 1, np.where(dirs == 1, -1, 0))
            dx0 = np.where(dirs == 2, 1, np.where(dirs == 3, -1, 0))
            dx1 = np.where(dirs == 4, 1, np.where(dirs == 5, -1, 0))
            dx2 = np.where(dirs == 6, 1, np.where(dirs == 7, -1, 0))
            z = np.cumsum(dz)
            x0 = np.cumsum(dx0) % k
            x1 = np.cumsum(dx1) % k
            x2 = np.cumsum(dx2) % k
            zmin = min(0, int(z.min())) if steps > 0 else 0
            zmax = max(0, int(z.max())) if steps > 0 else 0
            z_spans[tr] = (zmax - zmin + 1) * M / t
            if steps > 0:
                codes = (z - zmin) * M + (x0 * k * k + x1 * k + x2)
                origin_code = (-zmin) * M
                R = len(np.unique(np.append(codes, origin_code)))
            else:
                R = 1
            ranges[tr] = R / t
            nonzero_lamps[tr] = rng.binomial(R, (q - 1.0) / q) / t

        best_lb = 0.0
        best_info = None
        for a0 in np.linspace(0.05, 0.35, 61):
            maskA = z_spans <= a0
            pA = float(np.mean(maskA))
            if pA < 0.03:
                continue
            ezA_ub = a0 * math.log(q) + (math.log(max(1.0, a0 * a0 * t * t / M)) + math.log(1.0 / pA)) / t
            for b0 in np.linspace(a0 + 0.01, 0.50, 50):
                maskB = (~maskA) & (nonzero_lamps >= b0)
                pB = float(np.mean(maskB))
                if pB < 0.03:
                    continue
                ezB_lb = float(np.mean(nonzero_lamps[maskB])) * math.log(q)
                if ezB_lb > ezA_ub:
                    lb = (pA * pB / (pA + pB)) * (ezB_lb - ezA_ub) ** 2
                    if lb > best_lb:
                        best_lb = lb
                        best_info = (a0, pA, ezA_ub, b0, pB, ezB_lb)
        print(f"k={k} M={M:3d} t={t:6d} | R/t={ranges.mean():.4f}+/-{ranges.std():.4f} "
              f"| box_frac q10/50/90=({np.quantile(z_spans,0.1):.3f},{np.quantile(z_spans,0.5):.3f},{np.quantile(z_spans,0.9):.3f}) "
              f"| K/t q50/90=({np.quantile(nonzero_lamps,0.5):.3f},{np.quantile(nonzero_lamps,0.9):.3f}) "
              f"| RIGOROUS V/t^2 >= {best_lb:.6f}")
        if best_info:
            a0, pA, ezA_ub, b0, pB, ezB_lb = best_info
            print(f"   witness: a0={a0:.3f} (pA={pA:.3f}, E[Z/t|A]<={ezA_ub:.4f}), b0={b0:.3f} (pB={pB:.3f}, E[Z/t|B]>={ezB_lb:.4f})")

if __name__ == "__main__":
    run_check(q=2, c_mult=16, ks=(2, 3, 4))
    run_check(q=8, c_mult=4, ks=(2, 3, 4, 5))
