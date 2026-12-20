module

public import gromov.rapid
public import Mathlib.Analysis.Calculus.SmoothSeries

@[expose] public section

/-! Convergence of every derivative of the displacements, including at the support boundary. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff
open Gromov.Targets Filter Metric Set Topology

namespace Gromov.Nash

variable {n q k j : ℕ} {F G H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
  {f : R n → F} {g : R n → G} {x : R n} {B C t : ℝ}

variable {m i d : ℕ} {S : Machine n q k} {c : Clock m}
  {X u : R n → R q} {g₀ : R n → Mat n} {Z : Setup S m}

def solution (S : Machine n q k) (c : Clock m) (X : R n → R q) (g₀ : R n → Mat n)
    (x : R n) : R q := ∑' i, increment S c X g₀ i x

namespace Run

theorem limit_smooth (R₀ : Run Z c X g₀) :
    ContDiff ℝ ∞ (solution S c X g₀) := by
  choose v hv h using R₀.majorant
  exact contDiff_tsum (N := ⊤) R₀.smooth (fun j _ => hv j) (fun j i x _ => h j i x)

lemma sums (R₀ : Run Z c X g₀) (x : R n) :
    Summable (fun i => increment S c X g₀ i x) := by
  obtain ⟨v,hv,h⟩ := R₀.majorant 0
  exact hv.of_norm_bounded fun i => bound_zero.mp (h i) x

lemma limit_value (R₀ : Run Z c X g₀) (x : R n) :
    Tendsto (fun i => path S c X g₀ i x) atTop (𝓝 (solution S c X g₀ x)) := by
  have he (i : ℕ) : path S c X g₀ i x = ∑ l ∈ Finset.range i, increment S c X g₀ l x := by
    induction i with
    | zero => rw [Finset.sum_range_zero]; rfl
    | succ i ih => rw [path_next,Pi.add_apply,ih,Finset.sum_range_succ]
  simp_rw [he]
  exact (R₀.sums x).hasSum.tendsto_sum_nat

lemma limit_order (R₀ : Run Z c X g₀) (x : R n) (j : ℕ) :
    Tendsto (fun i => iteratedFDeriv ℝ j (path S c X g₀ i) x)
      atTop (𝓝 (iteratedFDeriv ℝ j (solution S c X g₀) x)) := by
  choose v hv h using R₀.majorant
  have he (i : ℕ) : iteratedFDeriv ℝ j (path S c X g₀ i) x =
      ∑ l ∈ Finset.range i, iteratedFDeriv ℝ j (increment S c X g₀ l) x := by
    induction i with
    | zero =>
      change iteratedFDeriv ℝ j (0 : R n → R q) x = _
      simp
    | succ i ih =>
      rw [path_next,iteratedFDeriv_add_apply ((R₀.valid i).smooth.contDiffAt.of_le (by simp))
        ((R₀.smooth i).contDiffAt.of_le (by simp)),ih,Finset.sum_range_succ]
  have hb : Summable (fun i => iteratedFDeriv ℝ j (increment S c X g₀ i) x) :=
    (hv j).of_norm_bounded fun i => h j i x
  unfold solution
  rw [iteratedFDeriv_tsum_apply (N := ⊤) R₀.smooth (fun a _ => hv a)
    (fun a i y _ => h a i y) (by simp)]
  simp_rw [he]
  exact hb.hasSum.tendsto_sum_nat

lemma limit_deriv (R₀ : Run Z c X g₀) (x : R n) :
    Tendsto (fun i => fderiv ℝ (path S c X g₀ i) x)
      atTop (𝓝 (fderiv ℝ (solution S c X g₀) x)) := by
  obtain ⟨v,hv,h⟩ := R₀.majorant 1
  have hd (i : ℕ) (x : R n) : ‖fderiv ℝ (increment S c X g₀ i) x‖ ≤ v i := by
    rw [← norm_iteratedFDeriv_one]
    exact h i x
  have he (i : ℕ) : fderiv ℝ (path S c X g₀ i) x =
      ∑ l ∈ Finset.range i, fderiv ℝ (increment S c X g₀ l) x := by
    induction i with
    | zero =>
      change fderiv ℝ (0 : R n → R q) x = _
      simp
    | succ i ih =>
      rw [path_next,fderiv_add ((R₀.valid i).smooth.differentiable (by simp) x)
        ((R₀.smooth i).differentiable (by simp) x),ih,Finset.sum_range_succ]
  have hb : Summable (fun i => fderiv ℝ (increment S c X g₀ i) x) :=
    hv.of_norm_bounded fun i => hd i x
  unfold solution
  rw [fderiv_tsum_apply hv (fun i => (R₀.smooth i).differentiable (by simp)) hd (R₀.sums x)]
  simp_rw [he]
  exact hb.hasSum.tendsto_sum_nat

lemma small (R₀ : Run Z c X g₀) : Small m (solution S c X g₀) Z.δ :=
  fun x j hj => le_of_tendsto (R₀.limit_order x j).norm
    (Eventually.of_forall fun i => (R₀.valid i).small x j hj)

lemma off_outer (R₀ : Run Z c X g₀) : Off Z.outer (solution S c X g₀) := by
  intro x hx
  refine tendsto_nhds_unique (R₀.limit_value x) (tendsto_const_nhds.congr' ?_)
  exact Eventually.of_forall fun i => ((R₀.valid i).off x (fun h => hx (Z.sub i h))).symm

end Run
end Gromov.Nash
end
