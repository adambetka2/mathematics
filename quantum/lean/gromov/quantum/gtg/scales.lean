module

public import gromov.quantum.gtg.dynamics

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
namespace Gromov.Quantum.GTG

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K]
variable {ι : Type*} [Fintype ι] {L : ℝ} {w : ι → K} {j : ι → H}
open Transfer
variable {T : H →L[ℝ] H} {Ω : H}

variable {U : ℕ → Submodule ℝ K} {z u : ℕ → ι → K}

/-- Remove the directions already present at the previous resolution. -/
def detail (z u : ℕ → ι → K) (n : ℕ) (i : ι) := z n i - u n i

omit [Fintype ι] in
theorem separate (nested : Monotone U) (loc : ∀ n i, z n i ∈ U (n+1))
    (fit : ∀ n i, Best (U n) (z n i) (u n i)) {a b : ℕ} (h : a ≠ b) (i k : ι) :
    ⟪detail z u a i, detail z u b k⟫ = 0 := by
  have aux (m n : ℕ) (hm : m < n) (r s : ι) :
      ⟪detail z u n s, detail z u m r⟫ = 0 :=
    (fit n s).normal _ ((U n).sub_mem (nested hm (loc m r))
      (nested hm.le (fit m r).mem))
  rcases lt_or_gt_of_ne h with h|h
  · rw [real_inner_comm]
    exact aux _ _ h _ _
  · exact aux _ _ h _ _

/-- Uniform in depth. Only within-scale Gram row sums enter the budget. -/
theorem layers (nested : Monotone U) (loc : ∀ n i, z n i ∈ U (n+1))
    (fit : ∀ n i, Best (U n) (z n i) (u n i))
    (N : ℕ) (rows : ∀ n < N, ∀ i, ∑ k, |⟪detail z u n i,detail z u n k⟫| ≤ L) :
    Overlap (fun p : Fin N × ι => detail z u p.1 p.2) L := by
  apply of_rows
  rintro ⟨a,i⟩
  rw [Fintype.sum_prod_type, sum_eq_single a]
  · exact rows a a.isLt i
  · intro b _ h
    exact sum_eq_zero fun k _ => by
      rw [separate nested loc fit (fun he => h (Fin.ext he.symm)) i k, abs_zero]
  · simp

theorem multiscale (nested : Monotone U) (loc : ∀ n i, z n i ∈ U (n+1))
    (fit : ∀ n i, Best (U n) (z n i) (u n i))
    {N : ℕ} (rows : ∀ n < N, ∀ i, ∑ k, |⟪detail z u n i,detail z u n k⟫| ≤ L)
    (hL : 0 < L) (B : Block T Ω) {J : Fin N × ι → H}
    (tests : Tests T (fun p : Fin N × ι => detail z u p.1 p.2) J)
    {a : ℝ} (cover : ∀ x, ⟪x,Ω⟫ = 0 → a * ‖x‖^2 ≤
      ∑ n : Fin N, ∑ i, ⟪J (n,i),x⟫^2) :
    Coercive T Ω (a/L) := by
  apply tests.coercive B (layers nested loc fit N rows) hL
  intro x hx
  rw [power, Fintype.sum_prod_type]
  exact cover x hx

end Gromov.Quantum.GTG
