module

public import gromov.curved.low_order
public import gromov.frame

@[expose] public section

/-! Omission of arbitrary coordinates followed by a finite branching argument. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Poly
open Gromov.Universal Gromov.Jets Gromov.Curved.Adjoint MvPolynomial

variable {n q k : ℕ}

open Gromov.TwoJet
variable {L : Type} [Field L] [Algebra ℝ L] {a : ℕ} {J : Perturbation n q}

theorem avoids (hn : 0 < n) (hq : slots n < q) (h : Lower J)
    (B : Finset (Index n q)) (hc : B.card ≤ n) :
    ∃ f ∈ I J, f ≠ 0 ∧ Disjoint f.vars B := by
  let A := supported ℝ (↑B : Set (Index n q))ᶜ
  let T : Submonoid (RingX n q) := {
    carrier := {u | u ∈ A ∧ u ≠ 0}
    one_mem' := ⟨one_mem _,one_ne_zero⟩
    mul_mem' := fun {u v} hu hv => ⟨mul_mem hu.1 hv.1,mul_ne_zero hu.2 hv.2⟩ }
  have nd : ¬Disjoint (I J : Set (RingX n q)) T := by
    intro dis
    obtain ⟨Q,hQ,hcQ,hdis⟩ := Ideal.exists_le_prime_disjoint (I J) T dis
    obtain ⟨P,hP,hPQ⟩ := Ideal.exists_minimalPrimes_le hcQ
    have := hP.1.1
    let D := RingX n q ⧸ P
    let F := FractionRing D
    let p : Point n q F := (IsScalarTower.toAlgHom ℝ D F).comp (Ideal.Quotient.mkₐ ℝ P)
    have : CharZero F := charZero_of_injective_algebraMap (algebraMap ℝ F).injective
    have he : RingHom.ker p.toRingHom = P := by
      ext f
      exact (map_eq_zero_iff _ (IsFractionRing.injective D F)
        (x := Ideal.Quotient.mk P f)).trans Ideal.Quotient.eq_zero_iff_mem
    apply exclusion hn hq h p (he.symm ▸ hP) hc
    intro S hs f hf hz
    by_contra hn
    have hp : f ∈ P := by rw [← he]; exact hz
    have hm : f ∈ A := mem_supported.mpr fun _ ht =>
      Finset.disjoint_left.mp hs (mem_supported.mp hf ht)
    exact Set.disjoint_left.mp hdis (hPQ hp) ⟨hm,hn⟩
  obtain ⟨f,hf,hm⟩ := Set.not_disjoint_iff.mp nd
  exact ⟨f,hf,hm.2,Finset.disjoint_left.mpr fun _ ht => mem_supported.mp hm.1 ht⟩

/-- Although the ambient polynomial ring is infinite, only finitely many
witnesses are needed. Any new forbidden set either misses the current
polynomial or contains at least one of its finitely many variables. -/
theorem selection_of (A₀ : Ideal (RingX n q))
    (h : ∀ B : Finset (Index n q), B.card ≤ n → ∃ f ∈ A₀, f ≠ 0 ∧ Disjoint f.vars B)
    (d : ℕ) (A : Finset (Index n q)) (ha : A.card + d ≤ n) :
    ∃ F : Finset (RingX n q), (∀ f ∈ F, f ∈ A₀ ∧ f ≠ 0) ∧
      ∀ B : Finset (Index n q), B.card ≤ d → ∃ f ∈ F, Disjoint f.vars (A ∪ B) := by
  classical
  induction d generalizing A with
  | zero =>
    obtain ⟨f,hf,hne,hb⟩ := h A (by omega)
    refine ⟨{f},by simpa using And.intro hf hne,fun B hB => ?_⟩
    have he := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hB)
    exact ⟨f,Finset.mem_singleton_self _,by simpa [he] using hb⟩
  | succ d ih =>
    obtain ⟨f,hf,hne,hb⟩ := h A (by omega)
    have bound (t : ↥f.vars) : (insert t.val A).card + d ≤ n := by
      have := Finset.card_insert_le t.val A
      omega
    choose F hF hs using fun t => ih _ (bound t)
    refine ⟨insert f (Finset.univ.biUnion F),fun g hg => ?_,fun B hB => ?_⟩
    · rcases Finset.mem_insert.mp hg with rfl | hg
      · exact ⟨hf,hne⟩
      obtain ⟨t,_,ht⟩ := Finset.mem_biUnion.mp hg
      exact hF t _ ht
    · by_cases hd : Disjoint f.vars B
      · exact ⟨f,Finset.mem_insert_self _ _,Finset.disjoint_union_right.mpr ⟨hb,hd⟩⟩
      obtain ⟨t,ht,htB⟩ := Finset.not_disjoint_iff.mp hd
      let u : ↥f.vars := ⟨t,ht⟩
      obtain ⟨g,hg,hg'⟩ := hs u (B.erase t) (by rw [Finset.card_erase_of_mem htB]; omega)
      refine ⟨g,Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
        ⟨u,Finset.mem_univ _,hg⟩),hg'.mono_right ?_⟩
      intro i hi
      rcases Finset.mem_union.mp hi with hi | hi
      · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem hi)
      by_cases he : i = t
      · exact Finset.mem_union_left _ (Finset.mem_insert.mpr (.inl he))
      · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨he,hi⟩)

theorem selection (hn : 0 < n) (hq : slots n < q) (h : Lower J)
    (d : ℕ) (A : Finset (Index n q)) (ha : A.card + d ≤ n) :
    ∃ F : Finset (RingX n q), (∀ f ∈ F, f ∈ I J ∧ f ≠ 0) ∧
      ∀ B : Finset (Index n q), B.card ≤ d → ∃ f ∈ F, Disjoint f.vars (A ∪ B) :=
  selection_of (I J) (avoids hn hq h) d A ha

end Gromov.Curved.Poly
end
