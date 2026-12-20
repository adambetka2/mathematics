module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import ym_mass_gap.quantum_rigidity.stress_limit

/-!
# Packing a translated stress response

The finite projection and limit arguments of ym/notes/wightman/stress-packing.md.
Spatial orthogonality of full divergences and the conditional variance identity
are hypotheses. The odd probes need not be orthogonal.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Filter Real
open scoped InnerProductSpace ComplexConjugate Topology
namespace YMMassGap.StressPacking

variable {G : Type*} [AddGroup G] [Fintype G]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem average (P : Finset G) (f : G → ℝ) :
    (∑ s : G, ∑ x ∈ P, f (x+s)) / Fintype.card G =
      (P.card : ℝ) / Fintype.card G * ∑ x, f x := by
  rw [sum_comm]
  have e (x : G) : ∑ s, f (x+s) = ∑ s, f s := Equiv.sum_comp (Equiv.addLeft x) f
  simp_rw [e, sum_const, nsmul_eq_mul]
  ring

theorem offset (P : Finset G) (f : G → ℝ) :
    ∃ s : G, (P.card : ℝ) / Fintype.card G * ∑ x, f x ≤ ∑ x ∈ P, f (x+s) := by
  rw [← average]
  obtain ⟨s,_,h⟩ := exists_max_image univ (fun s => ∑ x ∈ P, f (x+s)) univ_nonempty
  refine ⟨s, (div_le_iff₀ (by exact_mod_cast Fintype.card_pos (α := G))).mpr ?_⟩
  exact (sum_le_sum h).trans_eq (by rw [sum_const, card_univ, nsmul_eq_mul, mul_comm])

def combine (P : Finset G) (s : G) (c : G → ℂ) (V : G → E) :=
  ∑ x ∈ P, c (x+s) • V (x+s)

def coeff (F : E) (Z : G → E) (d : ℝ) (x : G) := conj ⟪F,Z x⟫_ℂ / (d : ℂ)

omit [Fintype G] in
theorem projection (P : Finset G) (s : G) (F : E) (Z : G → E)
    {d : ℝ} (hd : 0 < d) (cost : ∀ x, ‖Z x‖^2 = d)
    (orth : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → ⟪Z (x+s),Z (y+s)⟫_ℂ = 0) :
    let V := combine P s (coeff F Z d) Z
    ⟪F,V⟫_ℂ = (‖V‖^2 : ℝ) ∧
    ‖V‖^2 = (∑ x ∈ P, ‖⟪F,Z (x+s)⟫_ℂ‖^2) / d := by
  let V := combine P s (coeff F Z d) Z
  have residual (x : G) (hx : x ∈ P) : ⟪Z (x+s),V⟫_ℂ = ⟪Z (x+s),F⟫_ℂ := by
    unfold V combine
    rw [inner_sum, sum_eq_single_of_mem x hx]
    · rw [inner_smul_right, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, cost,
        coeff, div_mul_cancel₀ _ (by exact_mod_cast hd.ne'), inner_conj_symm]
    · intro y hy he
      rw [inner_smul_right, orth x hx y hy he.symm, mul_zero]
  have e : ⟪F,V⟫_ℂ = (‖V‖^2 : ℝ) := by
    rw [Complex.ofReal_pow, ← RCLike.ofReal_eq_complex_ofReal, ← inner_self_eq_norm_sq_to_K]
    unfold V combine
    rw [inner_sum, inner_sum]
    apply sum_congr rfl
    intro x hx
    rw [inner_smul_right, inner_smul_right]
    congr 1
    rw [← inner_conj_symm F, ← residual x hx, inner_conj_symm]
    rfl
  refine ⟨e, Complex.ofReal_injective ?_⟩
  rw [← e, Complex.ofReal_div, Complex.ofReal_sum, sum_div]
  unfold V combine
  rw [inner_sum]
  apply sum_congr rfl
  intro x _
  rw [inner_smul_right, coeff, div_mul_eq_mul_div, ← Complex.normSq_eq_conj_mul_self,
    Complex.normSq_eq_norm_sq]

/-- The subtracted variance is the squared norm of the pin prediction C.
Its pairing with F is unchanged because F is pin measurable. -/
theorem variance {F A V U C : E}
    (resp : ⟪A,U⟫_ℂ = (‖V‖^2 : ℝ))
    (pins : ⟪F,C⟫_ℂ = (‖V‖^2 : ℝ))
    (cost : ‖U‖^2 + ‖C‖^2 = ‖V‖^2) (pos : 0 < ‖V‖^2) :
    U ≠ 0 ∧ ‖V‖^2 < ‖F‖^2 ∧
    ‖U‖^2 * ‖F‖^2 ≤ ‖V‖^2 * (‖F‖^2 - ‖V‖^2) := by
  have hu : U ≠ 0 := by
    intro he
    rw [he, inner_zero_right] at resp
    exact pos.ne (by exact_mod_cast resp)
  have hc := pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜 := ℂ) F C) 2
  rw [pins, Complex.norm_real, Real.norm_eq_abs, abs_of_pos pos, mul_pow] at hc
  have hl := mul_le_mul_of_nonneg_left cost.le (sq_nonneg ‖F‖)
  have bound : ‖U‖^2 * ‖F‖^2 ≤ ‖V‖^2 * (‖F‖^2 - ‖V‖^2) := by linarith
  have hf : 0 < ‖F‖^2 := by
    by_contra! h
    linarith [mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg ‖C‖), pow_pos pos 2]
  have h := (mul_pos (pow_pos (norm_pos_iff.mpr hu) 2) hf).trans_le bound
  exact ⟨hu, sub_pos.mp (pos_of_mul_pos_right h pos.le), bound⟩

/-- One successful packing gives one common offset and an explicit
combination of its odd trials. The success hypothesis rules out zero
denominators with the usual zero-quotient convention. -/
theorem packed (P : Finset G) (A F : E) (W Z : G → E) {a d : ℝ}
    (ha : 0 < a) (hlt : a < 1) (cost : ∀ x, ‖Z x‖^2 = d)
    (pair : ∀ x, ⟪A,W x⟫_ℂ = ⟪F,Z x⟫_ℂ)
    (orth : ∀ s, ∀ x ∈ P, ∀ y ∈ P, x ≠ y → ⟪Z (x+s),Z (y+s)⟫_ℂ = 0)
    (split : ∀ s c, ∃ C : E, ⟪F,C⟫_ℂ = ⟪F,combine P s c Z⟫_ℂ ∧
      ‖combine P s c W‖^2 + ‖C‖^2 = ‖combine P s c Z‖^2)
    (hit : a ≤ ((P.card : ℝ) / Fintype.card G * ∑ x, ‖⟪F,Z x⟫_ℂ‖^2) / (‖F‖^2 * d)) :
    ∃ s : G, let U := combine P s (coeff F Z d) W
             U ≠ 0 ∧ 2*a/(1-a)*‖F‖^2 ≤ 2*‖⟪A,U⟫_ℂ‖^2/‖U‖^2 := by
  have hd : 0 < d := by
    apply lt_of_le_of_ne (show 0 ≤ d from (cost 0) ▸ sq_nonneg _)
    intro e
    rw [← e, mul_zero, div_zero] at hit
    exact ha.not_ge hit
  have hf : 0 < ‖F‖^2 := by
    apply lt_of_le_of_ne (sq_nonneg _)
    intro e
    rw [← e, zero_mul, div_zero] at hit
    exact ha.not_ge hit
  obtain ⟨s,hs⟩ := offset P (fun x => ‖⟪F,Z x⟫_ℂ‖^2)
  let c := coeff F Z d
  let V := combine P s c Z
  let U := combine P s c W
  have ⟨e,f⟩ := projection P s F Z hd cost (orth s)
  have h : a * ‖F‖^2 ≤ ‖V‖^2 := by
    change a * ‖F‖^2 ≤ ‖combine P s (coeff F Z d) Z‖^2
    rw [f, le_div_iff₀ hd, mul_assoc]
    exact ((le_div_iff₀ (mul_pos hf hd)).mp hit).trans hs
  obtain ⟨C,hC,hU⟩ := split s c
  have r : ⟪A,U⟫_ℂ = (‖V‖^2 : ℝ) := by
    apply Eq.trans _ e
    unfold U combine
    simp only [inner_sum, inner_smul_right, pair, c]
  have pv := (mul_pos ha hf).trans_le h
  obtain ⟨hu,_,hb⟩ := variance r (hC.trans e) hU pv
  refine ⟨s,hu,?_⟩
  change 2*a/(1-a)*‖F‖^2 ≤ 2*‖⟪A,U⟫_ℂ‖^2/‖U‖^2
  rw [r, Complex.norm_real, Real.norm_eq_abs, abs_of_pos pv, div_mul_eq_mul_div,
    div_le_div_iff₀ (sub_pos.mpr hlt) (pow_pos (norm_pos_iff.mpr hu) 2)]
  linarith only [mul_le_mul_of_nonneg_left hb ha.le, mul_le_mul_of_nonneg_left h pv.le]

/-- The trial lower bound uses the later norm B. The odd estimate is
applied two indices earlier. No convergence of the trial is assumed. -/
theorem drop {ι : Type*} {l : Filter ι} {A B S : ι → ℝ} {C : ℕ → ι → ℝ}
    {a x y : ℝ} {c : ℕ → ℝ} (hlt : a < 1)
    (hx : Tendsto A l (𝓝 x)) (hy : Tendsto B l (𝓝 y))
    (hc : ∀ q, Tendsto (C q) l (𝓝 (c q))) (hxy : y ≤ x) (px : 0 ≤ x)
    (bound : ∀ q, c q ≤ x) (box : StressLimit.Estimate l A B C S)
    (hit : ∃ᶠ i in l, 2*a/(1-a)*B i ≤ S i) :
    (1+a)/(1-a) * y ≤ x := by
  by_contra! h
  have e : (1+a)/(1-a) * y = y + 2*a/(1-a)*y := by
    field_simp [sub_pos.mpr hlt]
    ring
  obtain ⟨r,lo,hi⟩ := exists_between (show x-y < 2*a/(1-a)*y by linarith)
  obtain ⟨i,win,h₁,h₂⟩ := (hit.and_eventually
    ((StressLimit.eventual hx hy hc hxy px bound box r lo).and
      ((hy.const_mul (2*a/(1-a))).eventually_const_lt hi))).exists
  exact h₂.not_ge (win.trans h₁.le)

/-- The one-step exponent is twice the edge exponent in (2). -/
theorem step {a x y z : ℝ} (ha : 0 < a) (hlt : a < 1) (px : 0 ≤ x)
    (reflect : y^2 ≤ x*z) (gain : (1+a)/(1-a) * z ≤ x) :
    exp (2 * (log ((1+a)/(1-a))/4)) * y ≤ x := by
  have p : 0 < (1+a)/(1-a) := div_pos (by linarith) (sub_pos.mpr hlt)
  apply le_of_sq_le_sq _ px
  rw [mul_pow, sq (exp _), ← exp_add, show
    2 * (log ((1+a)/(1-a))/4) + 2 * (log ((1+a)/(1-a))/4) =
    log ((1+a)/(1-a)) by ring, exp_log p]
  linarith only [mul_le_mul_of_nonneg_left reflect p.le, mul_le_mul_of_nonneg_left gain px]

end YMMassGap.StressPacking
