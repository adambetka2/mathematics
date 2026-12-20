module

public import gromov.mollify

@[expose] public section

/-! The residual (1 − A)^p gains any number of powers up to p. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Convolution Topology
open Gromov.Targets Filter Metric Set MeasureTheory ContinuousLinearMap

namespace Gromov.Nash

variable {n : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f : R n → F} {B : ℝ} {j : ℕ}

def rest : ℕ → (R n → F) → (R n → F)
  | 0, f => f
  | p+1, f => rest p f - avg (rest p f)

lemma rest_smooth (hf : ContDiff ℝ ∞ f) (p : ℕ) : ContDiff ℝ ∞ (rest p f) := by
  induction p with
  | zero => exact hf
  | succ p ih => exact ih.sub (avg_smooth ih)

lemma rest_compact (hc : HasCompactSupport f) (p : ℕ) : HasCompactSupport (rest p f) := by
  induction p with
  | zero => exact hc
  | succ p ih => exact ih.sub (avg_compact ih)

lemma rest_low (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (h : Bound j f B) (p : ℕ) : Bound j (rest p f) (2^p * B) := by
  induction p with
  | zero => simpa [rest]
  | succ p ih =>
    have u := rest_smooth hf p
    have e := ih.sub (avg_low u (rest_compact hc p) ih) u (avg_smooth u)
    exact e.mono (by rw [pow_succ]; exact le_of_eq (by ring))

lemma rest_gain [CompleteSpace F] (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    {r p : ℕ} (hr : r ≤ p) (h : Bound (j+r) f B) : Bound j (rest p f) (2^p * B) := by
  induction r generalizing j p with
  | zero => exact rest_low hf hc h p
  | succ r ih =>
    cases p with
    | zero => omega
    | succ p =>
      have t := ih (j := j+1) (p := p) (by omega) (by rwa [show j+1+r = j+(r+1) by omega])
      have a := avg_error (rest_smooth hf p) (rest_compact hc p) t
      exact a.mono (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num) (by omega : p ≤ p+1)) h.nonneg)

lemma rest_local [CompleteSpace F] (p : ℕ) (x : R n)
    (hz : ∀ y, dist y x ≤ p → f y = 0) : rest p f x = 0 := by
  induction p generalizing x with
  | zero => exact hz x (by simp)
  | succ p ih =>
    have t : rest p f x = 0 := ih x (fun y hy => hz y (hy.trans (by simp)))
    have e : avg (rest p f) x = rest p f x := by
      apply ContDiffBump.normed_convolution_eq_right
      intro y hy
      rw [t]
      apply ih
      intro z hz'
      refine hz z ((dist_triangle z y x).trans ?_)
      rw [Nat.cast_succ]
      exact add_le_add hz' (mem_ball.mp hy).le
    rw [rest,Pi.sub_apply,e,sub_self]

theorem remove_high (n : ℕ) (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {g : R n → F} {b : ℝ}, ContDiff ℝ ∞ g →
      HasCompactSupport g → Bound 0 g b → ∀ p : ℕ,
      Bound j (g - rest p g) (C * (2^p * b)) := by
  obtain ⟨C,hC,H⟩ := avg_high n F j
  refine ⟨C,hC,fun {g b} hg hc hb p => ?_⟩
  induction p with
  | zero =>
    rw [rest,sub_self]
    intro x
    have hb' := hb.nonneg
    simp [mul_nonneg hC hb']
  | succ p ih =>
    have u := rest_smooth hg p
    have h := H u.continuous (rest_low hg hc hb p)
    rw [rest,sub_sub_eq_add_sub,add_sub_right_comm]
    exact (ih.add h (hg.sub u) (avg_smooth u)).mono
      (le_of_eq (by ring))

def scale (s : ℝ) (f : R n → F) : R n → F := fun x => f (s • x)

lemma scale_smooth (hf : ContDiff ℝ ∞ f) (s : ℝ) : ContDiff ℝ ∞ (scale s f) :=
  hf.comp (s • (ContinuousLinearMap.id ℝ (R n))).contDiff

omit [NormedSpace ℝ F] in
lemma scale_compact (hc : HasCompactSupport f) {s : ℝ} (hs : s ≠ 0) :
    HasCompactSupport (scale s f) :=
  hc.comp_homeomorph (Homeomorph.smulOfNeZero s hs)

lemma scale_bound (hf : ContDiff ℝ ∞ f) (h : Bound j f B) {s : ℝ} (hs : 0 ≤ s) :
    Bound j (scale s f) (s^j * B) := by
  intro x
  let L : R n →L[ℝ] R n := s • ContinuousLinearMap.id ℝ _
  change ‖iteratedFDeriv ℝ j (f ∘ L) x‖ ≤ _
  rw [L.iteratedFDeriv_comp_right hf _ (by simp)]
  have he : (iteratedFDeriv ℝ j f (L x)).compContinuousLinearMap (fun _ => L) =
      (s^j) • (iteratedFDeriv ℝ j f (L x)) := by
    ext v
    simpa [L] using (iteratedFDeriv ℝ j f (L x)).map_smul_univ (fun _ => s) v
  rw [he,norm_smul,Real.norm_of_nonneg (pow_nonneg hs j)]
  exact mul_le_mul_of_nonneg_left (h _) (pow_nonneg hs j)

end Gromov.Nash
end
