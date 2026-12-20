module

public import gromov.curved.extension.chain

@[expose] public section

/-! Finitely many coefficients and finitely many full-rank tests suffice
simultaneously at all primes over a Noetherian differential algebra.
The order is allowed to depend on the algebra and the connection. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Extension
open Gromov.Jets Ambient MvPolynomial

variable {n q : ℕ} {S : Type} [CommRing S]

open Filter

structure Test (n q : ℕ) (S : Type) [CommRing S] where
  f : Fin (n+1) → Maps n q S
  t : Fin (n+1) → Universal.Index n q
  pos : ∀ i, (t i).2 ≠ 0

def Test.holds (z : Test n q S) (Y : Ideal (Maps n q S)) :=
  (∀ i, z.f i ∈ Y ∧ pderiv (z.t i) (z.f i) ∉ Y) ∧
  ∀ i j, i < j → pderiv (z.t j) (z.f i) ∈ Y

def FiniteTests (I : Ideal (Maps n q S)) :=
  ∃ (B : Finset ↥I) (G : Finset (Test n q S)), ∀ Y : Ideal (Maps n q S), Y.IsPrime →
    (∀ b ∈ B, b.val ∈ Y) → ∃ z ∈ G, z.holds Y

theorem transfer {α : Type} (p : α → Ideal (Maps n q S)) (u : Ultrafilter α)
    (z : Test n q S) (h : z.holds (Surface.lim p u)) :
    ∀ᶠ i in (u : Filter α), z.holds (p i) := by
  have ha (j) : ∀ᶠ i in (u : Filter α), z.f j ∈ p i ∧ pderiv (z.t j) (z.f j) ∉ p i :=
    Eventually.and (h.1 j).1 (Surface.out_lim p u (h.1 j).2)
  have hc (j k) : ∀ᶠ i in (u : Filter α), j < k → pderiv (z.t k) (z.f j) ∈ p i := by
    by_cases hj : j < k
    · exact (show ∀ᶠ i in (u : Filter α), pderiv (z.t k) (z.f j) ∈ p i from h.2 j k hj).mono
        (fun _ hi _ => hi)
    exact Eventually.of_forall fun _ h => (hj h).elim
  exact (eventually_all.mpr ha).and (eventually_all.mpr fun j => eventually_all.mpr (hc j))

theorem finite_of {I : Ideal (Maps n q S)}
    (hh : ∀ Y : Ideal (Maps n q S), Y.IsPrime → I ≤ Y → ∃ z, Test.holds z Y) :
    FiniteTests I := by
  classical
  unfold FiniteTests
  by_contra! h
  let α := Finset ↥I × Finset (Test n q S)
  choose p hp ha ht using fun a : α => h a.1 a.2
  let u := Ultrafilter.of (atTop : Filter α)
  have he (a : α) : ∀ᶠ i in (u : Filter α), a ≤ i :=
    (eventually_ge_atTop a).filter_mono (Ultrafilter.of_le _)
  have hz : I ≤ Surface.lim p u := by
    intro b hb
    let x : ↥I := ⟨b,hb⟩
    exact (he ({x},∅)).mono fun i hi => ha i x (hi.1 (Finset.mem_singleton_self _))
  obtain ⟨z,hL⟩ := hh _ (Surface.prime_lim p u hp) hz
  obtain ⟨i,hi,hu⟩ := ((he (∅,{z})).and (transfer p u z hL)).exists
  exact ht i z (hi.2 (Finset.mem_singleton_self _)) hu

theorem many (Y : Ideal (Maps n q S))
    (h : ∀ A : Finset (Universal.Index n q), ∃ i ∉ A, ∃ f ∈ Y, pderiv i f ∉ Y) (k : ℕ) :
    ∃ (f : Fin k → Maps n q S) (t : Fin k → Universal.Index n q),
      (∀ j, (t j).2 ≠ 0 ∧ f j ∈ Y ∧ pderiv (t j) (f j) ∉ Y) ∧
        ∀ i j, i < j → pderiv (t j) (f i) ∈ Y := by
  classical
  induction k with
  | zero => exact ⟨Fin.elim0,Fin.elim0,fun j => Fin.elim0 j,fun j => Fin.elim0 j⟩
  | succ k ih =>
    obtain ⟨f,t,hf,ht⟩ := ih
    let A := Finset.univ.biUnion (fun j => (f j).vars) ∪
      Finset.univ.image (fun i : Fin q => ((i,0) : Universal.Index n q))
    obtain ⟨v,hv,g,hg,hd⟩ := h A
    have hn (i) : pderiv v (f i) = 0 := by
      exact pderiv_eq_zero_of_notMem_vars (fun hi => hv (Finset.mem_union.mpr
        (.inl (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hi⟩))))
    have hv0 : v.2 ≠ 0 := fun he => hv (Finset.mem_union.mpr (.inr
      (Finset.mem_image.mpr ⟨v.1,Finset.mem_univ _,by rw [← he]⟩)))
    refine ⟨Fin.snoc f g,Fin.snoc t v,?_,?_⟩
    · intro i
      cases i using Fin.lastCases with
      | last => simpa only [Fin.snoc_last] using
          (show v.2 ≠ 0 ∧ g ∈ Y ∧ pderiv v g ∉ Y from ⟨hv0,hg,hd⟩)
      | cast j => simpa only [Fin.snoc_castSucc] using hf j
    intro i j hij
    cases i using Fin.lastCases with
    | last => exact (not_lt_of_ge (Fin.le_last _) hij).elim
    | cast i =>
      cases j using Fin.lastCases with
      | last => simp only [Fin.snoc_last,Fin.snoc_castSucc,hn,Y.zero_mem]
      | cast j => simpa only [Fin.snoc_castSucc] using ht i j (Fin.castSucc_lt_castSucc_iff.mp hij)

theorem size (hn : 0 < n) (hq : slots n < q) : 2*n ≤ q := by
  by_cases h : 3 ≤ n
  · have hh := Nat.mul_le_mul_left n (show 4 ≤ n + 1 from by omega)
    rw [mul_comm n 4] at hh
    unfold slots at hq
    omega
  interval_cases n <;> simp [slots] at hq <;> omega

variable [Algebra ℝ S] [Algebra ℚ S] [IsNoetherianRing S] (G : Coefficients q S)

/-- Uniform algebraic avoidance for a fixed coefficient algebra and a fixed connection. -/
theorem tests (hn : 0 < n) (hq : slots n < q) : FiniteTests (ideal (read G n)) := by
  apply finite_of
  intro Y hy hi
  by_cases hh : Y.height ≠ ⊤
  · obtain ⟨f,t,hf,ht⟩ := tests_of_height hn hq (size hn hq) (extend G n) (vertical G n) hy hh hi
    refine ⟨⟨fun i => read G n (f i),t,fun i => (hf i).1⟩,fun i => ⟨(hf i).2.1,?_⟩,?_⟩
    · change pderiv (t i) (read G n (f i)) ∉ Y
      rw [read_diff]
      exact (hf i).2.2.1
    intro i j hj
    change pderiv (t j) (read G n (f i)) ∈ Y
    rw [read_diff]
    exact ht i j hj
  have hv : ∀ A : Finset (Universal.Index n q), ∃ i ∉ A, ∃ f ∈ Y, pderiv i f ∉ Y := by
    intro A
    by_contra! h
    exact hh (finite_height_of_tail Y hy h)
  obtain ⟨f,t,hf,ht⟩ := many Y hv (n+1)
  exact ⟨⟨f,t,fun i => (hf i).1⟩,fun i => (hf i).2,ht⟩

end Gromov.Curved.Conormal.Extension
