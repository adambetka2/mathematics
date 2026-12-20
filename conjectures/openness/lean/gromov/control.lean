module

public import gromov.smoothing
public import gromov.quadratic

@[expose] public section

/-! Derivative estimates at a point, with one frequency scale above order k. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff
open Gromov.Targets Filter Metric Set Topology

namespace Gromov.Nash

variable {n q k j : ℕ} {F G H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
  {f : R n → F} {g : R n → G} {x : R n} {B C t : ℝ}

def Control (k : ℕ) {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (x : E) (B : ℝ) :=
  ∀ i ≤ k, ‖iteratedFDeriv ℝ i f x‖ ≤ B

def Growth (k j : ℕ) (f : R n → F) (x : R n) (B t : ℝ) :=
  ∀ i ≤ k+j, ‖iteratedFDeriv ℝ i f x‖ ≤ B * t^(i-k)

def Reg {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (x : E) :=
  ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : E → F} {y : E}

lemma Reg.atPt (h : Reg u y) : ContDiffAt ℝ ∞ u y := h.self_of_nhds

lemma Reg.openSet (h : Reg u y) : ∃ U, IsOpen U ∧ y ∈ U ∧ ContDiffOn ℝ ∞ u U := by
  obtain ⟨U,hu,hU,hy⟩ := _root_.mem_nhds_iff.mp h
  exact ⟨U,hU,hy,fun z hz => (show ContDiffAt ℝ ∞ u z from hu hz).contDiffWithinAt⟩

lemma Control.mono (h : Control k u y B) {l : ℕ} (hl : l ≤ k) (hBC : B ≤ C) :
    Control l u y C := fun i hi => (h i (hi.trans hl)).trans hBC

lemma Control.nonneg (h : Control k u y B) : 0 ≤ B := (norm_nonneg _).trans (h 0 (Nat.zero_le _))

lemma Control.val (h : Control k u y B) : ‖u y‖ ≤ B := by
  simpa only [norm_iteratedFDeriv_zero] using h 0 (Nat.zero_le _)

lemma Control.add {v : E → F} (h : Control k u y B) (h' : Control k v y C)
    (hu : ContDiffAt ℝ ∞ u y) (hv : ContDiffAt ℝ ∞ v y) : Control k (u+v) y (B+C) := by
  intro i hi
  rw [iteratedFDeriv_add_apply (hu.of_le (by simp)) (hv.of_le (by simp))]
  exact (norm_add_le _ _).trans (add_le_add (h i hi) (h' i hi))

lemma Control.sub {v : E → F} (h : Control k u y B) (h' : Control k v y C)
    (hu : ContDiffAt ℝ ∞ u y) (hv : ContDiffAt ℝ ∞ v y) : Control k (u-v) y (B+C) := by
  intro i hi
  rw [iteratedFDeriv_sub_apply (hu.of_le (by simp)) (hv.of_le (by simp))]
  exact (norm_sub_le _ _).trans (add_le_add (h i hi) (h' i hi))

lemma compact_control {K : Set E} (hK : IsCompact K) (hu : ∀ y ∈ K, ContDiffAt ℝ ∞ u y)
    (k : ℕ) : ∃ B, 1 ≤ B ∧ ∀ y ∈ K, Control k u y B := by
  induction k with
  | zero =>
    obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn
      (show ContinuousOn u K from fun z hz => (hu z hz).continuousAt.continuousWithinAt)
    refine ⟨max 1 B,le_max_left _ _,fun y hy i hi => ?_⟩
    rw [show i = 0 by omega,norm_iteratedFDeriv_zero]
    exact (hB y hy).trans (le_max_right _ _)
  | succ k ih =>
    obtain ⟨B,hB,h⟩ := ih
    obtain ⟨D,hD⟩ := hK.exists_bound_of_continuousOn
      (show ContinuousOn (iteratedFDeriv ℝ (k+1) u) K from fun z hz =>
        ((hu z hz).iteratedFDeriv_right (m := ∞) (by simp)).continuousAt.continuousWithinAt)
    refine ⟨max B D,hB.trans (le_max_left _ _),fun y hy i hi => ?_⟩
    rcases Nat.eq_or_lt_of_le hi with rfl|hi'
    · exact (hD y hy).trans (le_max_right _ _)
    · exact (h y hy i (by omega)).trans (le_max_left _ _)
end

lemma control_iff : Control k f x B ↔ ‖jet k f x‖ ≤ B := by
  constructor
  · intro h
    exact (pi_norm_le_iff_of_nonneg h.nonneg).mpr fun i => h i.val (by omega)
  · intro h i hi
    exact (norm_le_pi_norm (jet k f x) ⟨i,by omega⟩).trans h

lemma Growth.low (h : Growth k j f x B t) : Control k f x B := by
  intro i hi
  simpa [Nat.sub_eq_zero_of_le hi] using h i (by omega)

lemma Growth.mono (h : Growth k j f x B t) (ht : 1 ≤ t) {l a : ℕ}
    (hl : l ≤ k) (ha : l+a ≤ k+j) (hBC : B ≤ C) : Growth l a f x C t := by
  have hp := h.low.nonneg
  exact fun i hi => (h i (hi.trans ha)).trans
    (mul_le_mul hBC (pow_le_pow_right₀ ht (by omega)) (pow_nonneg (zero_le_one.trans ht) _)
      (hp.trans hBC))

lemma Control.growth (h : Control (k+j) f x B) (ht : 1 ≤ t) : Growth k j f x B t :=
  fun i hi => (h i hi).trans (le_mul_of_one_le_right h.nonneg (one_le_pow₀ ht))

lemma Growth.add {v : R n → F} (h : Growth k j f x B t) (h' : Growth k j v x C t)
    (hf : ContDiffAt ℝ ∞ f x) (hv : ContDiffAt ℝ ∞ v x) : Growth k j (f+v) x (B+C) t := by
  intro i hi
  rw [iteratedFDeriv_add_apply (hf.of_le (by simp)) (hv.of_le (by simp)),add_mul]
  exact (norm_add_le _ _).trans (add_le_add (h i hi) (h' i hi))

lemma Growth.sub {v : R n → F} (h : Growth k j f x B t) (h' : Growth k j v x C t)
    (hf : ContDiffAt ℝ ∞ f x) (hv : ContDiffAt ℝ ∞ v x) : Growth k j (f-v) x (B+C) t := by
  intro i hi
  rw [iteratedFDeriv_sub_apply (hf.of_le (by simp)) (hv.of_le (by simp)),add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (h i hi) (h' i hi))

lemma Growth.deriv (h : Growth (k+1) j f x B t) : Growth k j (fderiv ℝ f) x B t := by
  intro i hi
  rw [norm_iteratedFDeriv_fderiv]
  simpa using h (i+1) (by omega)

lemma Growth.clm (h : Growth k j f x B t) (hf : ContDiffAt ℝ ∞ f x) (L : F →L[ℝ] G) :
    Growth k j (L ∘ f) x (‖L‖*B) t := by
  intro i hi
  rw [mul_assoc]
  exact (L.norm_iteratedFDeriv_comp_left hf (by simp)).trans
    (mul_le_mul_of_nonneg_left (h i hi) (norm_nonneg L))

end Gromov.Nash
end
