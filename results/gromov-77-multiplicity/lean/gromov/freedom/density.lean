module

public import gromov.freedom.upper

@[expose] public section

/-! The exact leading coefficient is the excess of the number of unknowns over that of metric components. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Freedom

open scoped ContDiff Manifold
open Filter Topology Set Targets Jets Jets.RealChart
open Curved Curved.Atlas Bendings.Ambient
variable {n q : ℕ} {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (R n) M] [ChartedSpace (R q) N]
    {f : M → N} {U : Set (M → N)} {h : Tensors q N} {g : Tensors n M}
    {V Y : Chart q N → M → R q} {D : Set M}
    {c : Chart n M} {d : Chart q N}

def Rate (n : ℕ) (u : ℕ → ℕ) (a : ℝ) :=
  Tendsto (fun k : ℕ => (u (k+1) : ℝ) / ((k : ℝ)+1)^n) atTop (𝓝 a)

lemma normalized (n q s : ℕ) (b : ℝ) :
    Tendsto (fun k : ℕ => (q : ℝ) - s * (((k : ℝ) + b) / (k + 1)) ^ n) atTop
      (𝓝 ((q : ℝ) - s)) := by
  have he : Tendsto (fun k : ℕ => ((k : ℝ) + b) / (k + 1)) atTop (𝓝 1) := by
    have hu := (tendsto_natCast_div_add_atTop (1 : ℝ)).add
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul b)
    simpa only [add_div,← mul_div_assoc,mul_one,mul_zero,add_zero] using hu
  simpa only [one_pow,mul_one] using (tendsto_const_nhds (x := (q : ℝ))).sub
    ((he.pow n).const_mul (s : ℝ))

theorem squeeze {u : ℕ → ℕ} {n q s b : ℕ}
    (hl : ∀ k, q*k^n ≤ u k + s*(k+b)^n)
    (hu : ∀ k, s*k^n + u (k+1) ≤ q*(k+1)^n) :
    Rate n u ((q : ℝ) - s) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (normalized n q s (1+(b : ℝ))) (normalized n q s 0)
  · apply Eventually.of_forall
    intro k
    have ht : (q : ℝ) * (k+1 : ℝ)^n ≤ (u (k+1) : ℝ) + s * (k+1+(b : ℝ))^n := by
      exact_mod_cast hl (k+1)
    rw [← add_assoc,div_pow,← mul_div_assoc,sub_le_iff_le_add,← add_div,
      le_div_iff₀ (by positivity)]
    exact ht
  apply Eventually.of_forall
  intro k
  have ht : (s : ℝ) * (k : ℝ)^n + (u (k+1) : ℝ) ≤ q * (k+1 : ℝ)^n := by
    exact_mod_cast hu k
  rw [add_zero,div_pow,← mul_div_assoc,le_sub_iff_add_le,← add_div,div_le_iff₀ (by positivity),
    add_comm]
  exact ht

variable [T2Space M] [SecondCountableTopology M]
variable [IsManifold 𝓘(ℝ,R n) ∞ M] [IsManifold 𝓘(ℝ,R q) ∞ N]

theorem density (inv : Inverts n h U) (hh : SmoothTensor h) (hf : Curved.Smooth n q f)
    (hu : f ∈ U) (p : Curved.domain f c d) (hd : IsClosed D)
    (hi : c.val.symm p.val ∈ interior D) : Rate n (modes h D p) ((q : ℝ) - slots n) := by
  obtain ⟨_,hb⟩ := lower inv hh hf hu p
  exact squeeze (hb D hd hi) (upper (onto inv hf hu) hh hf p D)

end Gromov.Freedom
end
