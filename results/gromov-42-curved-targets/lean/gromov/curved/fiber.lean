module

public import gromov.curved.seed

@[expose] public section

/-! Finite recovery on each prescribed zero and first jet, including singular first jets. These combinations are formed after evaluation. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Poly
open Gromov.Universal Gromov.Jets Gromov.Curved.Adjoint MvPolynomial

variable {n q k : ℕ}

open Gromov.Curved.Symbol

/-- Hold all low variables fixed, independently of the higher ones. -/
def freeze (z : Index n q → ℝ) : RingX n q →ₐ[ℝ] RingX n q :=
  aeval fun t => if deg t.2 ≤ 1 then C (z t) else X t

lemma freeze_mem (z : Index n q → ℝ) {v : RingX n q} (hv : v ∈ layer n q k) :
    freeze z v ∈ layer n q k := by
  change v ∈ Algebra.adjoin ℝ (generating n q k) at hv
  change freeze z v ∈ Algebra.adjoin ℝ (generating n q k)
  induction hv using Algebra.adjoin_induction with
  | mem u hu =>
    obtain ⟨t,ht,rfl⟩ := hu
    rw [freeze,aeval_X]
    split
    · exact (Algebra.adjoin ℝ (generating n q k)).algebraMap_mem _
    · exact variable_mem t.1 ht
  | algebraMap a => rw [AlgHom.commutes]; exact Subalgebra.algebraMap_mem _ _
  | add u v _ _ hu hv => rw [map_add]; exact add_mem hu hv
  | mul u v _ _ hu hv => rw [map_mul]; exact mul_mem hu hv

lemma freeze_top (z : Index n q → ℝ) (i : Rows n q k) (t : Cols n k) :
    freeze z (top coordX i t) = top coordX i t := by
  unfold top
  split
  · have h : ¬ deg (coord i.2 + pairIndex t.1) ≤ 1 := by rw [deg_add,pair_degree]; omega
    simp [coordX,freeze,h]
  · exact map_zero _

/-- A common denominator for every value row of a polynomial matrix. -/
lemma common {ι τ σ : Type} [Fintype ι] [Fintype τ] [Fintype σ] [DecidableEq τ]
    (M : ι → τ → RingX n q) (b : σ → τ)
    (h : ∀ u : τ → K n q, (∀ i, ∑ t, incl n q (M i t) * u t = 0) →
      ∀ s, u (b s) = 0) :
    ∃ d : RingX n q, d ≠ 0 ∧ ∃ c : σ → ι → RingX n q,
      ∀ s t, (∑ i, c s i * M i t) = if t = b s then d else 0 := by
  classical
  choose d hd c f hf he using fun s => Descent.lift (incl n q) fractions M (b s)
    (fun u hu => h u hu s)
  have hc (s t) : (∑ i, c s i * M i t) = if t = b s then d s else 0 := by
    have hz : f s t = 0 := (map_eq_zero_iff _ (inj n q)).mp (hf s t)
    simpa only [hz,add_zero] using (he s t).symm
  refine ⟨∏ s, d s,Finset.prod_ne_zero_iff.mpr (fun s _ hx => hd s (by
    rw [hx]; exact Ideal.zero_mem _)),fun s i => (∏ j ∈ Finset.univ.erase s, d j)*c s i,?_⟩
  intro s t
  rw [← Finset.mul_prod_erase _ d (Finset.mem_univ s)]
  simp only [mul_assoc,← Finset.mul_sum,hc]
  split <;> simp [mul_comm]

/-- At every prescribed first jet, recover all density values by polynomial
combinations of the specialized rows away from one nonzero polynomial. -/
theorem fiber (hq : slots n < q) (z : Index n q → ℝ)
    (B : Rows n q (side n) → Cols n (side n) → RingX n q)
    (hb : ∀ i t, B i t ∈ layer n q (order i + 1)) :
    ∃ d : RingX n q, d ≠ 0 ∧ ∃ c : SymSlot n → Rows n q (side n) → RingX n q,
      ∀ s t, (∑ i, c s i * freeze z (top coordX i t + B i t)) =
        if t = base s then d else 0 := by
  let p : RingX n q →ₐ[ℝ] K n q := IsScalarTower.toAlgHom _ _ _
  refine common _ base fun u hu => ?_
  simp only [map_add,freeze_top] at hu
  have hfree : Free (incl n q) coordX (layer n q) := free_of p (inj n q)
  exact recover hq (triangular hfree (fun i t => freeze z (B i t))
    (fun i t => freeze_mem z (hb i t))) u (by simpa only [map_add] using hu)

/-- Both statements refer to the same module. The denominator for the
specialized matrix is allowed to depend on z. -/
theorem fiber_rows (hq : slots n < q) {J : Perturbation n q}
    (hJ : ∀ r i j, J r i j ∈ layer n q 1) :
    ∃ M : Rows n q (side n) → Cols n (side n) → RingX n q,
      (∀ i, ∑ t, M i t • E q t.1 (coord t.2) ∈ equations (rows J)) ∧
      ∀ z, ∃ d : RingX n q, d ≠ 0 ∧ ∃ c : SymSlot n → Rows n q (side n) → RingX n q,
        ∀ s t, (∑ i, c s i * freeze z (M i t)) = if t = base s then d else 0 := by
  classical
  choose w hw he using fun i : Rows n q (side n) => prolong (data hJ) i.1 (coord i.2)
  choose b hb hb' using fun i => (hw i).collect
  refine ⟨fun i t => top coordX i t + b i t,?_,fun z => fiber hq z b hb⟩
  intro i
  simp only [add_smul,Finset.sum_add_distrib,decode,hb']
  exact he i

end Gromov.Curved.Poly
end
