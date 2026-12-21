module

public import su2_separation.certificate

/-!
Auto-generated certified rational parameter witness from `ymcore`
(beta = 1.0235, backend = cpu, mode = cert-cpu).
Plugs directly into `SU2Separation.typed_credit_kp_of_contraction` and
`SU2Separation.typed_credit_slack_stability`.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace SU2Separation.Beta10235

def certBeta : ℚ := (2047 / 2000 : ℚ)
def certC4 : ℝ := (5603 / 5000 : ℝ)
def certC3 : ℝ := (1337 / 1250 : ℝ)
def certC2 : ℝ := (1919 / 5000 : ℝ)
def certAKP : ℝ := (1 / 20000 : ℝ)
def certRhoMax : ℝ := (996479 / 1000000 : ℝ)
def certRhoTail : ℝ := (471177 / 500000 : ℝ)
def certMaxRat : ℝ := (498903 / 500000 : ℝ)
def certSlackEps : ℝ := (3533 / 1000000 : ℝ)
def certAbelianGlobalInf : ℚ := (523591 / 500000 : ℚ)

theorem cert_bounds_valid :
    (certBeta > 1011133 / 1000000) ∧
    (0 < certC4 ∧ 0 < certC3 ∧ 0 < certC2 ∧ 0 < certAKP) ∧
    (0 < certRhoMax ∧ certRhoMax < 1) ∧
    (certRhoTail < 1 ∧ certMaxRat ≤ 1) ∧
    (0 ≤ certSlackEps ∧ (1 + certSlackEps) * certRhoMax ≤ 1) ∧
    (certAbelianGlobalInf > 1) := by
  unfold certBeta certC4 certC3 certC2 certAKP certRhoMax certRhoTail certMaxRat certSlackEps certAbelianGlobalInf
  norm_num

end SU2Separation.Beta10235

end
