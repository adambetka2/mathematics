#!/usr/bin/env python3
"""
Deterministic verification of the symmetrized S^3 Wilson staple-splitting
identity, chordal radial generator equivalence, and concave odd cubic
reflection-coupling metric f(rho) = rho - (1/112) rho^3 lifting unconditional
zero-gauge contraction past 1/8 to 2/15 (temporal 3/20 to 4/25). Zero MC.
"""

import math
import numpy as np


def verify_symmetrized_staple_identity():
    print("section 1: exact symmetrized s3 wilson staple-splitting identity")
    # Deterministic unit vectors on S^3 (zero RNG)
    pts = []
    for k in range(8):
        a = 0.37 * (k + 1)
        b = 0.61 * (k + 2)
        c = 0.83 * (k + 3)
        v = np.array([math.cos(a) * math.cos(b), math.cos(a) * math.sin(b),
                      math.sin(a) * math.cos(c), math.sin(a) * math.sin(c)])
        v /= np.linalg.norm(v)
        pts.append(v)

    max_id_err = 0.0
    max_para_err = 0.0
    for q in pts[:4]:
        for qp in pts[2:6]:
            for s in pts[1:5]:
                for sp in pts[4:8]:
                    c = float(np.dot(q, qp))
                    s_bar = 0.5 * (s + sp)
                    ds = s - sp
                    lhs = (float(np.dot(s, qp)) - float(np.dot(q, s)) * c) + (
                        float(np.dot(q, sp)) - float(np.dot(qp, sp)) * c
                    )
                    rhs = (1.0 - c) * float(np.dot(q + qp, s_bar)) + 0.5 * (
                        1.0 + c
                    ) * float(np.dot(qp - q, ds))
                    max_id_err = max(max_id_err, abs(lhs - rhs))
                    para = float(np.dot(s_bar, s_bar)) + 0.25 * float(np.dot(ds, ds))
                    max_para_err = max(max_para_err, abs(para - 1.0))

    assert max_id_err < 1e-14 and max_para_err < 1e-14
    print(
        f"  symmetrized identity max_err={max_id_err:.2e}, "
        f"parallelogram law max_err={max_para_err:.2e}"
    )


def verify_cubic_metric_lift():
    print("\nsection 2: concave cubic metric f(rho) = rho - (1/112) rho^3 lift past 1/8")
    a = 1.0 / 112.0
    r = np.linspace(1e-4, math.pi - 1e-4, 20000)
    rho = 2.0 * np.sin(0.5 * r)
    f = rho - a * (rho ** 3)
    f1 = 1.0 - 3.0 * a * (rho ** 2)
    f2 = -6.0 * a * rho

    # Verify equivalence, monotonicity, and unit Lipschitz bound
    assert np.all(f >= (27.0 / 28.0) * rho - 1e-15)
    assert np.all(f <= rho + 1e-15)
    assert np.all(f1 >= 25.0 / 28.0 - 1e-15)
    assert np.all((1.0 - 0.25 * rho ** 2) * f1 <= 1.0 + 1e-15)

    # Verify S^3 radial generator equivalence in geodesic coordinate r vs chordal rho
    g1 = f1 * np.cos(0.5 * r)
    g2 = f2 * (np.cos(0.5 * r) ** 2) - 0.5 * f1 * np.sin(0.5 * r)
    gen_r = 4.0 * g2 - 4.0 * np.tan(0.5 * r) * g1
    gen_rho = (4.0 - rho ** 2) * f2 - 3.0 * rho * f1
    max_gen_err = float(np.max(np.abs(gen_r - gen_rho)))
    assert max_gen_err < 1e-12

    # Check exact contraction at beta = 2/15 (zero-gauge) and beta = 4/25 (temporal)
    sq = np.sqrt(np.maximum(0.0, 1.0 - 0.25 * rho ** 2))
    beta_zg = 2.0 / 15.0
    beta_tg = 4.0 / 25.0
    kappa_cert = 3.0 / 3640.0

    drift_zg = gen_rho + 6.0 * beta_zg * rho * sq * f1 + 18.0 * beta_zg * rho
    drift_tg = gen_rho + 5.0 * beta_tg * rho * sq * f1 + 15.0 * beta_tg * rho
    rate_zg = float(np.min(-drift_zg / f))
    rate_tg = float(np.min(-drift_tg / f))
    assert rate_zg >= kappa_cert
    assert rate_tg >= kappa_cert

    # Gate-1 contrast on S^1 = U(1) at beta = 2/15
    u1_drift_coeff = -1.0 + 24.0 * beta_zg
    assert u1_drift_coeff > 2.0

    print(f"  generator equivalence max_err = {max_gen_err:.2e}")
    print(
        f"  zero-gauge SU(2) at beta=2/15={beta_zg:.6f} (> 1/8=0.125): "
        f"min_rate={rate_zg:.6f} >= cert {kappa_cert:.6f}"
    )
    print(
        f"  temporal   SU(2) at beta=4/25={beta_tg:.6f} (> 3/20=0.150): "
        f"min_rate={rate_tg:.6f} >= cert {kappa_cert:.6f}"
    )
    print(
        f"  gate-1 U(1) S^1 chordal drift at beta=2/15: -1 + 24*beta = +{u1_drift_coeff:.4f} > 0"
    )


if __name__ == "__main__":
    verify_symmetrized_staple_identity()
    verify_cubic_metric_lift()
    print("\nall deterministic wall-3 checks passed")
