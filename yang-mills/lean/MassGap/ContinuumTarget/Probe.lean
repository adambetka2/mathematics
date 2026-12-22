module

public import MassGap.ContinuumTarget.Sector

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Topology

namespace YMMassGap.ContinuumTarget.Sector

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (S : Sector H) {Δ : ℝ} {x y : H}

def center (x : H) : H := x - inner ℂ S.Ω x • S.Ω

theorem centered (x : H) : inner ℂ S.Ω (S.center x) = 0 := by
  simp [center, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, S.unit]

theorem nonneg (x : H) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ (inner ℂ x (S.T t x)).re := by
  rw [S.laplace x ht]
  exact integral_nonneg fun _ => (Real.exp_pos _).le

theorem positive (hx : x ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    0 < (inner ℂ x (S.T t x)).re := by
  rw [S.laplace x ht]
  refine (integral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall fun _ => (Real.exp_pos _).le) (S.integrable x ht)).mpr ?_
  have hu : Function.support (fun p : X => Real.exp (-p 0 * t)) = univ :=
    Set.eq_univ_of_forall fun _ => (Real.exp_pos _).ne'
  rw [hu]
  exact pos_iff_ne_zero.mpr fun he =>
    (sq_pos_of_pos (norm_pos_iff.mpr hx)).ne' ((S.mass x).symm.trans
      (by simp [Measure.real, he]))

theorem bounded (ho : inner ℂ S.Ω x = 0) (hx : x ≠ 0) :
    BddAbove {m | S.HasGap m} := by
  let c := (inner ℂ x (S.T 1 x)).re / ‖x‖^2
  have hn := sq_pos_of_pos (norm_pos_iff.mpr hx)
  have hc : 0 < c := div_pos (S.positive hx zero_le_one) hn
  refine ⟨-Real.log c, ?_⟩
  intro m hm
  have hle : c ≤ Real.exp (-m) :=
    (div_le_iff₀ hn).mpr (by simpa using (S.gap_iff_decay.mp hm).2 1 zero_le_one x ho)
  have hl := Real.log_le_log hc hle
  rw [Real.log_exp] at hl
  linarith

theorem sparse_add (hx : S.Sparse x Δ) (hy : S.Sparse y Δ) : S.Sparse (x+y) Δ := by
  refine ⟨2 * (‖x‖^2 + ‖y‖^2),fun R => ⟨max 0 R,le_max_right _ _,?_⟩⟩
  have ht := le_max_left (0:ℝ) R
  have ha := S.decay_of_support (S.support_of_sparse hx) ht
  have hb := S.decay_of_support (S.support_of_sparse hy) ht
  have hc := S.nonneg (x-y) ht
  simp only [map_sub, inner_sub_left, inner_sub_right, Complex.sub_re] at hc
  simp only [map_add, inner_add_left, inner_add_right, Complex.add_re]
  linarith

theorem sparse_smul (c : ℂ) (hx : S.Sparse x Δ) : S.Sparse (c • x) Δ := by
  refine ⟨‖c‖^2 * ‖x‖^2,fun R => ⟨max 0 R,le_max_right _ _,?_⟩⟩
  have ha := S.decay_of_support (S.support_of_sparse hx) (le_max_left (0:ℝ) R)
  rw [map_smul, inner_smul_left, inner_smul_right, ← mul_assoc, Complex.conj_mul',
    ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, mul_left_comm (Real.exp _) _ _]
  exact mul_le_mul_of_nonneg_left ha (sq_nonneg _)

theorem gap_iff_total {P : Set H} (hd : Dense (Submodule.span ℂ P : Set H)) :
    S.HasGap Δ ↔ 0 < Δ ∧ ∀ x ∈ P, S.Sparse (S.center x) Δ := by
  constructor
  · intro hg
    refine ⟨hg.1,fun x _ => ⟨‖S.center x‖^2,fun R => ⟨max 0 R, le_max_right _ _,?_⟩⟩⟩
    exact (S.gap_iff_decay.mp hg).2 _ (le_max_left _ _) _ (S.centered x)
  rintro ⟨hΔ,hP⟩
  have hs : ∀ x ∈ Submodule.span ℂ P, S.Sparse (S.center x) Δ := by
    intro x hx
    refine Submodule.span_induction (p := fun v _ => S.Sparse (S.center v) Δ)
      hP ?_ ?_ ?_ hx
    · exact ⟨0,fun R => ⟨R,le_rfl,by simp [center]⟩⟩
    · intro a b _ _ ha hb
      rw [show S.center (a+b) = S.center a + S.center b by
        simp only [center, inner_add_right, add_smul]; abel]
      exact S.sparse_add ha hb
    · intro c a _ ha
      rw [show S.center (c • a) = c • S.center a by
        simp only [center, inner_smul_right, smul_sub, smul_smul]]
      exact S.sparse_smul c ha
  refine S.gap_iff_decay.mpr ⟨hΔ,fun t ht x hx => ?_⟩
  have hc : Continuous S.center :=
    continuous_id.sub ((continuous_const.inner (𝕜 := ℂ) continuous_id).smul continuous_const)
  have h : (inner ℂ (S.center x) (S.T t (S.center x))).re ≤
      Real.exp (-Δ*t) * ‖S.center x‖^2 := by
    refine hd.denseRange_subtypeVal.induction_on (p := fun y =>
      (inner ℂ (S.center y) (S.T t (S.center y))).re ≤ Real.exp (-Δ*t) * ‖S.center y‖^2)
      x ?_ (fun y => S.decay_of_support (S.support_of_sparse (hs y.1 y.2)) ht)
    exact isClosed_le
      (Complex.continuous_re.comp (hc.inner (𝕜 := ℂ) ((S.T t).continuous.comp hc)))
      (continuous_const.mul (hc.norm.pow 2))
  simpa [center,hx] using h

end YMMassGap.ContinuumTarget.Sector
