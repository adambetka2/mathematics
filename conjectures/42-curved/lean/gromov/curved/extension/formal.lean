module

public import gromov.curved.extension.model
public import Mathlib.Algebra.MvPolynomial.Funext

@[expose] public section

/-! Option for every table of formal connection coefficients, every formal
tensor datum and an open dense set of map jets in each fiber. No
smallness, convergence or metric signature is involved. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Extension
open Gromov.Jets Ambient MvPolynomial

variable {n q : ℕ} {S : Type} [CommRing S]

variable (a : Table q ℝ)

def Rich (b : Maps n q (Series q ℝ)) :=
  ∀ (x : Fin q → ℝ) (A : Universal.Index n q → Set ℝ), (∀ t, (A t).Infinite) →
    ∃ v : MapTable n q, (∀ r, v (r,0) = x r) ∧ (∀ t, t.2 ≠ 0 → v t ∈ A t) ∧
      atCenter v b ≠ 0

theorem fiber_at (x : Fin q → ℝ) (v : MapTable n q) (b : Maps n q (Series q ℝ)) :
    eval v (fiber MvPowerSeries.constantCoeff x n b) =
      atCenter (fun t => if t.2 = 0 then x t.1 else v t) b := by
  induction b using MvPolynomial.induction_on with
  | C s => simp [fiber,atCenter]
  | add b c hb hc => simp only [map_add,hb,hc]
  | mul_X b t hb =>
    rw [map_mul,map_mul,hb,map_mul,fiber_X]
    split <;> simp_all [atCenter]

/-- A fixed denominator and a fixed finite collection of triangular tests.
At a bad point, the determinant of one test is nonzero in positive jet directions. -/
theorem denominator (hn : 0 < n) (hq : slots n < q) :
    ∃ b ∈ ideal (read (formal a) n), Rich b ∧
      ∃ G : Finset (Test n q (Series q ℝ)), ∀ v : MapTable n q, atCenter v b = 0 →
        ∃ z ∈ G, z.holds (RingHom.ker (atCenter v)) := by
  classical
  obtain ⟨B,G,H⟩ := formal_tests a hn hq
  let b := ∑ d ∈ B, (d.val : Maps n q (Series q ℝ))^2
  have hb : b ∈ ideal (read (formal a) n) :=
    (ideal _).sum_mem fun d _ => by rw [sq]; exact (ideal _).mul_mem_left _ d.property
  have zero (v : MapTable n q) (h : atCenter v b = 0) : ∀ d ∈ B, atCenter v d.val = 0 := by
    simpa only [b,map_sum,map_pow,Finset.sum_eq_zero_iff_of_nonneg
      (fun _ _ => sq_nonneg _),sq_eq_zero_iff] using h
  refine ⟨b,hb,?_,G,fun v hv => H _ (RingHom.ker_isPrime _) (zero v hv)⟩
  intro x A hA
  by_contra! h
  let χ := fiber (S := Series q ℝ) MvPowerSeries.constantCoeff x n
  have hz : ∀ d ∈ B, d.val ∈ RingHom.ker χ := by
    intro d hd
    rw [RingHom.mem_ker]
    apply MvPolynomial.funext_set A hA
    intro v hv
    let V : MapTable n q := fun t => if t.2 = 0 then x t.1 else v t
    have hx : ∀ r, V (r,0) = x r := fun r => by simp [V]
    have hm : ∀ t, t.2 ≠ 0 → V t ∈ A t := fun t ht => by
      simpa only [V,ite_eq_right ht] using hv t (Set.mem_univ _)
    rw [map_zero,fiber_at]
    exact zero V (h V hx hm) d hd
  obtain ⟨z,_,hz'⟩ := H _ (RingHom.ker_isPrime _) hz
  let i : Fin (n+1) := ⟨0,by omega⟩
  have he : χ (z.f i) = 0 := (hz'.1 i).1
  apply (hz'.1 i).2
  rw [RingHom.mem_ker,← fiber_diff _ _ _ (z.pos i),he,map_zero]

/-- Formal right inverse of the connection-dependent linearized
metric operator. The unknown is written in covector components. -/
theorem formal_inverse (hn : 0 < n) (hq : slots n < q) :
    ∃ (b : Maps n q (Series q ℝ)) (F : Inverse n q (Maps n q (Series q ℝ)))
      (G : Finset (Test n q (Series q ℝ))), Rich b ∧
      (∀ v : MapTable n q, atCenter v b = 0 → ∃ z ∈ G, z.holds (RingHom.ker (atCenter v))) ∧
      ∀ v : MapTable n q, atCenter v b ≠ 0 → ∀ g : SymSlot n → Series n ℝ, ∀ i j,
        metricLinear a v
          (solve (model a v) (substitute a v) F (substitute a v b)⁻¹ g) i j =
            g (Sym2.mk i j) := by
  obtain ⟨b,hb,hr,G,hG⟩ := denominator a hn hq
  obtain ⟨F,hF⟩ := inverse hb
  refine ⟨b,F,G,hr,hG,?_⟩
  intro v hv g i j
  have hu : MvPowerSeries.constantCoeff (substitute a v b) ≠ 0 := by
    rw [constant_substitute]
    exact hv
  have ht : substitute a v b * (substitute a v b)⁻¹ = 1 :=
    MvPowerSeries.mul_inv_cancel _ hu
  rw [← model_op]
  exact hF (model a v) (substitute a v) (fun _ => rfl) _ ht g i j

end Gromov.Curved.Conormal.Extension
