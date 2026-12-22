module

public import MassGap.SelfRotor.Cumulant
public import MassGap.Shared.Diagonal

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Real Filter Topology MeasureTheory
open scoped RealInnerProductSpace
namespace YMMassGap.SelfRotor

open YMMassGap.ContinuumTarget
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] (S : Sector H) (x : H) {s t h Δ : ℝ}

def Drops (K : ℝ → ℕ → ℝ) (Δ : ℝ) : Prop :=
  ∃ h > 0, ∃ᶠ t : ℝ in atTop, ∃ᶠ n in atTop, K (t+h) n ≤ exp (-Δ*h)*K t n

theorem drop_support {K : ℝ → ℕ → ℝ}
    (hm : ∀ t > 0, Matches (K t) (diag S x t)) (hd : Drops K Δ) :
    S.Sparse x Δ := by
  obtain ⟨u,hu,ht⟩ := hd
  refine late_drop S x hu ?_
  refine (ht.and_eventually (eventually_gt_atTop 0)).mono ?_
  intro r hr
  exact le_of_tendsto_of_tendsto_of_frequently
    (cumulant_limit (hm (r+u) (add_pos hr.2 hu)))
    ((cumulant_limit (hm r hr.2)).const_mul _) hr.1

theorem gap {P : Set H} (total : Dense (Submodule.span ℂ P : Set H))
    {K : H → ℝ → ℕ → ℝ}
    (hm : ∀ y ∈ P, ∀ t > 0, Matches (K y t) (diag S (S.center y) t))
    (hΔ : 0 < Δ) (hd : ∀ y ∈ P, Drops (K y) Δ) : S.HasGap Δ :=
  (S.gap_iff_total total).mpr ⟨hΔ,fun y hy => drop_support S _ (hm y hy) (hd y hy)⟩

end YMMassGap.SelfRotor
