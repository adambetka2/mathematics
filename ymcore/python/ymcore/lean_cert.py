"""Lean 4 rational certificate & witness exporter + Gate-1 U(1) control guard."""

from fractions import Fraction
import math


def _rat_up(x: float, denom: int = 10**6) -> Fraction:
    return Fraction(math.ceil(x * denom), denom)


def _rat_down(x: float, denom: int = 10**6) -> Fraction:
    return Fraction(math.floor(x * denom), denom)


def _fmt_q(q: Fraction) -> str:
    return f"({q.numerator} / {q.denominator} : ℚ)" if q.denominator != 1 else f"({q.numerator} : ℚ)"


def _fmt_r(q: Fraction) -> str:
    return f"({q.numerator} / {q.denominator} : ℝ)" if q.denominator != 1 else f"({q.numerator} : ℝ)"


def enforce_gate1_controls(summary: dict) -> None:
    """Mandatory Gate-1 negative-control gate: 4D U(1) must diverge and
    Haar-matched Abelianized SU(2) global inf must strictly exceed 1.0."""
    ctrl = summary.get("controls", {})
    u1 = ctrl.get("u1", {})
    if not u1 or not all(v.get("diverged") for v in u1.values()):
        raise AssertionError("GATE-1 FAILURE: 4D U(1) control did not diverge!")
    inf_ab = float(ctrl.get("global_inf_ab43", 0.0))
    if inf_ab <= 1.0:
        raise AssertionError(f"GATE-1 FAILURE: Abelianized SU(2) global inf {inf_ab} <= 1.0!")


def export_lean_certificate(summary: dict, out_path: str, ns_name: str = None) -> str:
    """Emit a self-contained Lean 4 certificate module encoding exact rational
    enclosures of the verified contraction parameters and RG handoff slack."""
    enforce_gate1_controls(summary)
    beta = float(summary["beta"])
    c4, c3, c2 = summary["credits"]
    a_kp = float(summary["a_kp"])
    rho_max = max(float(summary["core_max"]), float(summary["audit_37_max"]))
    if rho_max >= 1.0 or float(summary["rho_tail"]) >= 1.0 or float(summary["max_rat"]) > 1.0:
        raise ValueError("Cannot export Lean certificate for non-closing summary")

    beta_digits = f"{beta:.6f}".rstrip("0").rstrip(".").replace(".", "")
    tag = f"Beta{beta_digits}"
    ns = ns_name or f"SU2Separation.{tag}"

    q_beta = Fraction(beta).limit_denominator(10**6)
    q_c4 = Fraction(c4).limit_denominator(10**6)
    q_c3 = Fraction(c3).limit_denominator(10**6)
    q_c2 = Fraction(c2).limit_denominator(10**6)
    q_akp = Fraction(a_kp).limit_denominator(10**6)
    q_rho = _rat_up(rho_max, 10**6)
    q_tail = _rat_up(float(summary["rho_tail"]), 10**6)
    q_rat = _rat_up(float(summary["max_rat"]), 10**6)
    q_ab43 = _rat_down(float(summary["controls"]["global_inf_ab43"]), 10**6)
    q_eps = _rat_down(1.0 / float(q_rho) - 1.0, 10**6)

    assert q_rho < 1 and q_tail < 1 and q_rat <= 1 and q_ab43 > 1 and (1 + q_eps) * q_rho <= 1

    src = f"""module

public import su2_separation.certificate

/-!
Auto-generated certified rational parameter witness from `ymcore`
(beta = {beta}, backend = {summary.get("backend", "ymcore")}, mode = {summary.get("rigor_mode", "cert")}).
Plugs directly into `SU2Separation.typed_credit_kp_of_contraction` and
`SU2Separation.typed_credit_slack_stability`.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace {ns}

def certBeta : ℚ := {_fmt_q(q_beta)}
def certC4 : ℝ := {_fmt_r(q_c4)}
def certC3 : ℝ := {_fmt_r(q_c3)}
def certC2 : ℝ := {_fmt_r(q_c2)}
def certAKP : ℝ := {_fmt_r(q_akp)}
def certRhoMax : ℝ := {_fmt_r(q_rho)}
def certRhoTail : ℝ := {_fmt_r(q_tail)}
def certMaxRat : ℝ := {_fmt_r(q_rat)}
def certSlackEps : ℝ := {_fmt_r(q_eps)}
def certAbelianGlobalInf : ℚ := {_fmt_q(q_ab43)}

theorem cert_bounds_valid :
    (certBeta > 1011133 / 1000000) ∧
    (0 < certC4 ∧ 0 < certC3 ∧ 0 < certC2 ∧ 0 < certAKP) ∧
    (0 < certRhoMax ∧ certRhoMax < 1) ∧
    (certRhoTail < 1 ∧ certMaxRat ≤ 1) ∧
    (0 ≤ certSlackEps ∧ (1 + certSlackEps) * certRhoMax ≤ 1) ∧
    (certAbelianGlobalInf > 1) := by
  unfold certBeta certC4 certC3 certC2 certAKP certRhoMax certRhoTail certMaxRat certSlackEps certAbelianGlobalInf
  norm_num

end {ns}

end
"""
    with open(out_path, "w") as f:
        f.write(src)
    return src
