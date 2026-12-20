import ym_mass_gap.thermal_bridge.pressure

/-! A bounded initial pressure and strictly subunit excited ratios on
each finite torus do not imply finite stopping uniformly in the mesh.
This is a transfer table, not a Yang--Mills construction. -/
noncomputable section
set_option autoImplicit false
open Real Filter Gromov.Quantum.Thermal YMMassGap.ThermalBridge
namespace YMMassGap.PressurePlateau

def z (D a b c t : ℕ) : ℝ :=
  log (1 + exp (-(a:ℝ)*b*c*t/(D:ℝ)^5))

def r (D a b c i : ℕ) : ℝ :=
  if i = 0 then exp (-(a:ℝ)*b*c/(D:ℝ)^5) else 0

theorem strict {D a b c : ℕ} (h : 0 < D) (ha : 3 ≤ a) (hb : 3 ≤ b) (hc : 3 ≤ c)
    (i : ℕ) : r D a b c i ∈ Set.Ico (0:ℝ) 1 := by
  unfold r
  split
  · have neg : -(a:ℝ)*b*c/(D:ℝ)^5 < 0 := by
      rw [neg_mul, neg_mul, neg_div]
      exact neg_neg_of_pos (by positivity)
    exact ⟨(exp_pos _).le,exp_lt_one_iff.mpr neg⟩
  · exact ⟨le_rfl,one_pos⟩

def transfer (D : ℕ) (h : 0 < D) : Tori (z D) where
  c _ _ _ := 0
  r := r D
  ratios a b c ha hb hc i := (Set.Ico_subset_Icc_self (strict h ha hb hc i))
  trace a b c t _ _ _ ht := by
    have e : exp (z D a b c t - (t:ℝ) * 0) - 1 = (r D a b c 0)^t := by
      simp only [z,r,ite_true,mul_zero,sub_zero,exp_log (by positivity :
        0 < 1 + exp (-(a:ℝ)*b*c*t/(D:ℝ)^5)),← exp_natCast_mul]
      rw [add_comm,add_sub_cancel_right]
      congr 1
      ring
    rw [e]
    apply hasSum_single 0
    intro i hi
    simp [r,hi,show t ≠ 0 by omega]
  axes a b c t _ _ _ _ := by
    unfold z
    constructor
    · congr 4; ring
    · constructor <;> congr 4 <;> ring

theorem cap (D t : ℕ) : cube (z D) t ≤ 1 := by
  unfold cube z
  have neg : -(t:ℝ)*t*t*t/(D:ℝ)^5 ≤ 0 := by
    rw [neg_mul,neg_mul,neg_mul,neg_div]
    exact neg_nonpos.mpr (by positivity)
  have h := log_le_sub_one_of_pos (by positivity :
    0 < 1 + exp (-(t:ℝ)*t*t*t/(D:ℝ)^5))
  linarith only [h,exp_le_one_iff.mpr neg]

theorem bounded (D t : ℕ) : pressure (z D) t ≤ 81 := by
  have pos : 0 ≤ cube (z D) (3*t) := log_nonneg (le_add_of_nonneg_right (exp_pos _).le)
  unfold pressure
  linarith only [cap D t,pos]

/-- Every fixed physical test eventually fails, simultaneously over any
bounded interval of physical scales. -/
theorem plateau (L : ℕ) :
    ∀ᶠ D in atTop, ∀ t : ℕ, t ≤ L*D → 20 ≤ pressure (z D) t := by
  filter_upwards [eventually_gt_atTop (2*L^4)] with D hd t ht
  have d : 0 < D := by omega
  have hd' : 2*(L:ℝ)^4 < D := by exact_mod_cast hd
  have ht' : (t:ℝ) ≤ L*(D:ℝ) := by exact_mod_cast ht
  have e : (t:ℝ)^4/(D:ℝ)^5 ≤ 1/2 := by
    rw [div_le_iff₀ (by positivity : 0 < (D:ℝ)^5)]
    calc
      _ ≤ ((L:ℝ)*D)^4 := pow_le_pow_left₀ (by positivity) ht' _
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right hd'.le (by positivity : 0 ≤ (D:ℝ)^4)]
  have l : 1/3 ≤ cube (z D) t := by
    unfold cube z
    rw [show -(t:ℝ)*t*t*t/(D:ℝ)^5 = -(t^4/(D:ℝ)^5) by ring]
    have h := add_one_le_exp (-((t:ℝ)^4/(D:ℝ)^5))
    have low : 1/3 ≤ log (3/2) := by
      have u := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (3/2)⁻¹)
      rw [log_inv] at u
      linarith
    exact low.trans (log_le_log (by norm_num) (by linarith))
  unfold pressure
  linarith only [l,cap D (3*t)]

end YMMassGap.PressurePlateau
#print axioms YMMassGap.PressurePlateau.strict
#print axioms YMMassGap.PressurePlateau.transfer
#print axioms YMMassGap.PressurePlateau.bounded
#print axioms YMMassGap.PressurePlateau.plateau
