module

public import gromov.strict
public import Mathlib.Algebra.CharP.Algebra

@[expose] public section

/-! Uniform algebraic avoidance bound. This is a statement about *every*
field-valued zero of the contracted multiplier ideal. It includes all
specializations, even those mapping to smaller subsets of a component. -/

set_option autoImplicit false
noncomputable section

open Gromov.Jets Gromov.TwoJet MvPolynomial

namespace Gromov.Universal

variable {K : Type*} [Field K] [Algebra ℝ K] {n q k a d : ℕ}

lemma level_mono (h : a ≤ k) : level n q a ⊆ level n q k := by
  intro t ht
  obtain ⟨hn,ha⟩ := mem_level.mp ht
  exact mem_level.mpr ⟨hn,ha.trans h⟩

lemma realize (e : coeffs n q k →ₐ[ℝ] K) :
    ∃ p : Point n q K, ∀ f : coeffs n q k, p f.val = e f := by
  classical
  let z : Index n q → K := fun t =>
    if h : t ∈ level n q k then e ⟨X t,coeff_X t.1 (a := t.2) (mem_level.mp h)⟩ else 0
  let p : Point n q K := MvPolynomial.aeval z
  refine ⟨p,?_⟩
  rintro ⟨f,hf⟩
  change p f = e ⟨f,hf⟩
  unfold coeffs at hf
  induction hf using Algebra.adjoin_induction with
  | mem z' hz =>
    obtain ⟨t,h,rfl⟩ := hz
    rw [show p = MvPolynomial.aeval z from rfl,aeval_X]
    exact dite_eq_left (mem_level.mpr h)
  | algebraMap r => exact (p.commutes r).trans (e.commutes r).symm
  | add x y hx hy dx dy =>
    rw [map_add,dx,dy,← map_add]
    rfl
  | mul x y hx hy dx dy =>
    rw [map_mul,dx,dy,← map_mul]
    rfl

theorem realize_prime (Q : Ideal (coeffs n q k)) (hq : Q.IsPrime) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra ℝ L) (y : Point n q L),
      component k y.toRingHom = Q := by
  let A := coeffs n q k
  let B := A ⧸ Q
  let L := FractionRing B
  have hh : Function.Injective (algebraMap B L) := IsFractionRing.injective B L
  let e : A →ₐ[ℝ] L := (IsScalarTower.toAlgHom ℝ B L).comp (Ideal.Quotient.mkₐ ℝ Q)
  obtain ⟨y,hy⟩ := realize e
  refine ⟨L, inferInstance,inferInstance,y,?_⟩
  ext f
  change y f.val = 0 ↔ f ∈ Q
  rw [hy]
  exact (map_eq_zero_iff _ hh (x := Ideal.Quotient.mk Q f)).trans Ideal.Quotient.eq_zero_iff_mem

def Bad (p : Point n q K) (k : ℕ) :=
  contracted n q k ≤ component k p.toRingHom

lemma bad_iff (p : Point n q K) :
    Bad p k ↔ ∀ f ∈ coeffs n q k, f ∈ ideal n q → p f = 0 := by
  constructor
  · intro h f hf hi
    exact h (x := (⟨f,hf⟩ : coeffs n q k)) hi
  · intro h f hi
    exact h _ f.property hi

lemma bad_down (p : Point n q K) (h : Bad p (k+1)) : Bad p k :=
  (bad_iff p).mpr fun f hf => (bad_iff p).mp h f (coeff_mono (Nat.le_succ k) hf)

/-- At every bad field point, deleting d coordinates cannot yield an
algebraically independent family. -/
def Large (n q k d : ℕ) : Prop :=
  ∀ (L : Type) [Field L] [Algebra ℝ L] (p : Point n q L), Bad p k → ¬ Small p k d

theorem initial_large (hq : slots n < q) : Large n q (start n) 0 := by
  rintro L _ _ p hp ⟨S,hS,hi,hb⟩
  have he : level n q (start n) = S := by
    have := Finset.card_sdiff_of_subset hS
    exact (Finset.eq_of_subset_of_card_le hS (by omega)).symm
  obtain ⟨f,hf,hg,hn⟩ := first_multiplier hq
  have hm : f ∈ subringOf S := by rw [← he,subring_level]; exact hf
  exact hn (hi _ hm ((bad_iff p).mp hp f hf hg))

variable {L : Type} [Field L] [Algebra ℝ L]

lemma insert_small (p : Point n q L) {S : Finset (Index n q)}
    (hs : S ⊆ level n q k) (hc : (level n q k \ S).card ≤ d+1)
    {t : Index n q} (ht : t ∈ level n q k \ S) (hi : Independent p (insert t S)) :
    Small p k d := by
  obtain ⟨hm,hn⟩ := Finset.mem_sdiff.mp ht
  have he := Finset.insert_subset hm hs
  refine ⟨insert t S,he,hi,?_⟩
  rw [Finset.card_sdiff_of_subset he, Finset.card_insert_of_notMem hn]
  rw [Finset.card_sdiff_of_subset hs] at hc
  omega

lemma minimal_if_tight (h : Large n q k d) (p : Point n q L) (hp : Bad p k)
    (S : Finset (Index n q)) (hs : S ⊆ level n q k) (hi : Independent p S)
    (hc : (level n q k \ S).card ≤ d+1) :
    component k p.toRingHom ∈ (contracted n q k).minimalPrimes := by
  refine ⟨⟨RingHom.ker_isPrime _,hp⟩,?_⟩
  intro Q hQ le
  by_contra hn
  obtain ⟨M,_,_,y,hy⟩ := realize_prime Q hQ.1
  have hybad : Bad y k := by unfold Bad; rw [hy]; exact hQ.2
  rw [← hy] at le hn
  have incl (f : RingX n q) (hf : f ∈ coeffs n q k) (hz : y f = 0) : p f = 0 :=
    le (x := (⟨f,hf⟩ : coeffs n q k)) hz
  have proper : ∃ f ∈ coeffs n q k, p f = 0 ∧ y f ≠ 0 := by
    by_contra! h'
    exact hn fun f hf => h' f.val f.property hf
  obtain ⟨t,ht,ht'⟩ := enlarge p y incl proper S hs hi
  exact h M y hybad (insert_small y hs hc ht ht')

theorem growth (hn : 0 < n) (hq : slots n < q) (hk : start n ≤ k)
    (hd : d+1 ≤ n) (h : Large n q k d) : Large n q (k+1) (d+1) := by
  intro L _ _ p hp small
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℝ L).injective
  have hprev := bad_down p hp
  have hk2 : 2 ≤ k+1 := by
    have hpos : 0 < start n := Nat.mul_pos hn (Nat.succ_pos _)
    omega
  have low := (low_of_small p hk2 small).trans hd
  obtain ⟨S,hS,hi,hc⟩ := small
  let T := level n q k ∩ S
  have ht : T ⊆ level n q k := Finset.inter_subset_left
  have hT : Independent p T := independent_mono p hi Finset.inter_subset_right
  have incl : level n q k \ T ⊆ level n q (k+1) \ S := by
    intro t h
    obtain ⟨ht,hn⟩ := Finset.mem_sdiff.mp h
    exact Finset.mem_sdiff.mpr ⟨level_mono (Nat.le_succ _) ht,
      fun hs => hn (Finset.mem_inter.mpr ⟨ht,hs⟩)⟩
  have htcard := (Finset.card_le_card incl).trans hc
  have generic := minimal_if_tight h p hprev T ht hT htcard
  have equal : level n q k \ T = level n q (k+1) \ S := by
    apply Finset.eq_of_subset_of_card_le incl
    have hlt : ¬ (level n q k \ T).card ≤ d := fun he => h L p hprev ⟨T,ht,hT,he⟩
    omega
  apply top_constraint hn hq p hk generic hp low
  intro j hj he
  obtain ⟨δ,hδ⟩ := prescribe p hi (fun u => if u = j then 1 else 0)
  have old (t : Index n q) (hv : t ∈ T) : δ (p (X t)) = 0 := by
    obtain ⟨hu,hs⟩ := Finset.mem_inter.mp hv
    have ne : t ≠ j := by
      intro e
      have := (mem_level.mp hu).2
      rw [e,he] at this
      omega
    simpa [ne] using hδ t hs
  refine ⟨δ,?_⟩
  intro t hv
  by_cases hs : t ∈ S
  · exact hδ t hs
  have hmiss : t ∈ level n q k \ T := equal.symm ▸ Finset.mem_sdiff.mpr ⟨hv,hs⟩
  have ne : t ≠ j := by
    intro e
    have := (mem_level.mp (Finset.mem_sdiff.mp hmiss).1).2
    rw [e,he] at this
    omega
  have dep : ¬Independent p (insert t T) :=
    fun hind => h L p hprev (insert_small p ht htcard hmiss hind)
  simpa [ne] using fixed_of_dependent p hT t dep δ old

def limit (n : ℕ) := start n + n

theorem large (hn : 0 < n) (hq : slots n < q) :
    Large n q (limit n) n := by
  suffices ∀ d ≤ n, Large n q (start n+d) d from this n le_rfl
  intro d
  induction d with
  | zero => intro _; exact initial_large hq
  | succ d ih =>
    intro h
    exact growth hn hq (Nat.le_add_right _ _) h (ih (by omega))

end Gromov.Universal
end
