module

public import gromov.curved.extension.series

@[expose] public section

/-! Specialize the target point and zero jet only after proving the
identities. The same finite lists work over every field-valued point
of the chosen coefficient ring. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Extension
open Gromov.Jets Ambient MvPolynomial

variable {n q : ℕ} {S : Type} [CommRing S]

variable {K : Type} [Field K] (χ : S →+* K) (x : Fin q → K)

open scoped Classical in
def fiber (n : ℕ) : Maps n q S →+* Maps n q K :=
  eval₂Hom (C.comp χ) (fun t => if t.2 = 0 then C (x t.1) else X t)

theorem fiber_X (n : ℕ) (t : Universal.Index n q) :
    fiber χ x n (X t) = if t.2 = 0 then C (x t.1) else X t := by
  classical
  simp [fiber]

theorem fiber_diff (t : Universal.Index n q) (ht : t.2 ≠ 0) (f : Maps n q S) :
    pderiv t (fiber χ x n f) = fiber χ x n (pderiv t f) := by
  classical
  induction f using MvPolynomial.induction_on with
  | C a => simp [fiber]
  | add a b ha hb => simp only [map_add,ha,hb]
  | mul_X a i ha =>
    rw [map_mul,pderiv_mul,pderiv_mul,ha,map_add,map_mul,map_mul]
    suffices hh : pderiv t (fiber χ x n (X i)) = fiber χ x n (pderiv t (X i)) by rw [hh]
    by_cases h : i = t
    · simp [h,ht,fiber_X]
    rw [pderiv_X_of_ne h,map_zero,fiber_X]
    split <;> simp [pderiv_X_of_ne h]

def evaluated (χ : S →+* K) (x : Fin q → K) (z : Test n q S) : Test n q K :=
  ⟨fun i => fiber χ x n (z.f i), z.t, z.pos⟩

theorem fiber_test (z : Test n q S) {P : Ideal (Maps n q K)}
    (h : z.holds (Ideal.comap (fiber χ x n) P)) : (evaluated χ x z).holds P := by
  unfold Test.holds evaluated
  simp only [fiber_diff χ x _ (z.pos _)]
  exact h

theorem FiniteTests.specialize {I : Ideal (Maps n q S)} (ht : FiniteTests I) :
    FiniteTests (I.map (fiber χ x n)) := by
  classical
  obtain ⟨B,G,H⟩ := ht
  let f : ↥I → ↥(I.map (fiber χ x n)) := fun b =>
    ⟨fiber χ x n b,Ideal.mem_map_of_mem _ b.property⟩
  refine ⟨B.image f,G.image (evaluated χ x),?_⟩
  intro P hp hP
  obtain ⟨z,hz,hH⟩ := H (Ideal.comap (fiber χ x n) P) (Ideal.comap_isPrime _ _)
    (fun b hb => hP (f b) (Finset.mem_image_of_mem f hb))
  exact ⟨_,Finset.mem_image_of_mem _ hz,fiber_test χ x z hH⟩

theorem FiniteTests.survives {I : Ideal (Maps n q S)} (ht : FiniteTests I) :
    ∃ b ∈ I, fiber χ x n b ≠ 0 := by
  obtain ⟨B,G,H⟩ := ht
  by_contra! h
  obtain ⟨z,_,hz⟩ := H (RingHom.ker (fiber χ x n)) (RingHom.ker_isPrime _)
    (fun b _ => h b b.property)
  let i : Fin (n+1) := ⟨0,by omega⟩
  have he : fiber χ x n (z.f i) = 0 := (hz.1 i).1
  apply (hz.1 i).2
  rw [RingHom.mem_ker,← fiber_diff χ x _ (z.pos i),he,map_zero]

variable [CharZero K] [Algebra ℝ K] (a : Table q K)

theorem formal_fiber (hn : 0 < n) (hq : slots n < q) :
    FiniteTests ((ideal (read (formal a) n)).map
      (fiber MvPowerSeries.constantCoeff x n)) :=
  (formal_tests a hn hq).specialize _ _

theorem formal_survival (hn : 0 < n) (hq : slots n < q) :
    ∃ b ∈ ideal (read (formal a) n), fiber MvPowerSeries.constantCoeff x n b ≠ 0 :=
  (formal_tests a hn hq).survives _ _

end Gromov.Curved.Conormal.Extension
