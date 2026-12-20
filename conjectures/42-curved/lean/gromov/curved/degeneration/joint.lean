module

public import gromov.curved.degeneration.consequence

@[expose] public section

/-! The symbol obstruction and the independent target equations occur at the same specialization. For a jump the field exhibiting the smaller kernel is also a field of independence. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Degeneration

open Gromov.Jets Ambient Ambient.Graded MvPolynomial Coisotropic
variable {n q : ℕ} {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L]
    {p : Pol n q →+* K} {ξ : Fin n → K}
    {P Q : Ideal (Pol n q)} {J : Ideal (Symb n q)}

def LossAt (P : Ideal (Pol n q)) : Prop :=
  Collapse P ∧ ∀ Q ∈ (I n q).minimalPrimes, Q ≤ P → InfiniteLoss Q P

lemma loss_at (hn : 0 < n) (hq : slots n < q) (hu : 2*n ≤ q)
    (hp : P.IsPrime) (hI : I n q ≤ P) (ht : ¬Ambient.Tests P) : LossAt P := by
  have hh := collapse hn hq hu hp hI ht
  exact ⟨hh,fun _ => infinite_loss hh⟩

theorem stable_rates (hn : 0 < n) (h : LossAt P) (hs : Stable (horizontal q) P) :
    ∀ l a f, f ∈ P → hit l a f ∈ P := by
  intro l a f hf
  exact core_le (core_hit hn h.1.2.2.2.1 l a (into_core le_rfl hs hf))

omit [CharZero K] in
lemma under (Q : Ideal (Pol n q))
    (hl : Slice.cone (horizontal q) Q ≤ RingHom.ker (eval₂Hom p ξ)) :
    Q ≤ RingHom.ker p := by
  intro f hf
  have hh : C f ∈ Slice.cone (horizontal q) Q := by
    change f ∈ baseIdeal (Slice.cone (horizontal q) Q)
    rwa [projection_cone]
  have hv := hl hh
  rwa [RingHom.mem_ker,eval₂Hom_C] at hv

def StationaryAt (n q k : ℕ) :=
  ∃ (K : Type) (_ : Field K) (_ : CharZero K) (p : Pol n q →+* K) (ξ : Fin n → K)
      (ν : Type) (_ : Fintype ν) (A : Adapter p ν),
    Stable (horizontal q) (RingHom.ker p) ∧ (∃ i, ξ i = 1) ∧
    Surviving A ξ (ann n q) (n-1) ∧ nullity (A.B ξ) = k ∧
    LossAt (RingHom.ker p) ∧ ∀ l a f, p f = 0 → p (hit l a f) = 0

def JumpAt (n q k k₀ : ℕ) :=
  ∃ (K : Type) (_ : Field K) (_ : CharZero K) (p : Pol n q →+* K) (ξ : Fin n → K)
      (ν : Type) (_ : Fintype ν) (A : Adapter p ν) (Q : Ideal (Pol n q)),
    Q ∈ (I n q).minimalPrimes ∧ Q < RingHom.ker p ∧
    LossAt (RingHom.ker p) ∧ Surviving A ξ (Slice.cone (horizontal q) Q) n ∧
    nullity (A.B ξ) = k ∧
    ∃ (L : Type) (_ : Field L) (_ : CharZero L) (φ : Symb n q →+* L),
      RingHom.ker φ = Slice.cone (horizontal q) Q ∧
      nullity (A.bundle.map φ) = k₀ ∧ RingHom.ker (φ.comp C) = Q ∧
      ∀ E, Sequence E (φ.comp C) (RingHom.ker p)

theorem at_stationary (hn : 0 < n) (hq : slots n < q) (hu : 2*n ≤ q) (h : Persistent n q) :
    ∃ k, 2 ≤ k ∧ k * (q - slots n + k) ≤ n-1 ∧ StationaryAt n q k := by
  obtain ⟨K,hK,_,p,ξ,ν,hν,A,hs,hm,hI,hξ,hv⟩ := h
  have ha := loss_at hn hq hu (RingHom.ker_isPrime p) hI (Graded.no_tests hm)
  obtain ⟨_,_,_,_,_,_,_,hk,hc,_⟩ := id hv
  exact ⟨_,hk,hc,K,hK,inferInstance,p,ξ,ν,hν,A,hs,hξ,hv,rfl,ha,stable_rates hn ha hs⟩

theorem at_jump (hn : 0 < n) (hq : slots n < q) (hu : 2*n ≤ q) (h : Moving n q) :
    ∃ k k₀, 2 ≤ k ∧ k * (q - slots n + k) ≤ n ∧ 0 < k₀ ∧ k₀ < k ∧ JumpAt n q k k₀ := by
  obtain ⟨K,hK,_,p,ξ,ν,hν,A,Q,hQ,hv,L,hL,φ,hφ,hk₀,hlt⟩ := h
  have : CharZero L := (RingHom.charZero_iff
    (φ.comp (algebraMap ℚ (Symb n q))).injective).mp inferInstance
  obtain ⟨_,hf,_,hb,_,hi,_,hk,hc,_⟩ := id hv
  have hl := under Q hi
  have ha := loss_at hn hq hu (RingHom.ker_isPrime p) (hQ.1.2.trans hl) hf.no_tests
  have he : RingHom.ker (φ.comp C) = Q := by
    change baseIdeal (RingHom.ker φ) = Q
    rw [hφ]
    exact projection_cone Q
  obtain ⟨hs,hb',_⟩ := ha.1.2.2.2.2.2 Q hQ hl
  refine ⟨_,_,hk,hc,hk₀,hlt,K,hK,inferInstance,p,ξ,ν,hν,A,Q,hQ,hs,ha,hv,rfl,
    L,hL,inferInstance,φ,hφ,rfl,he,fun E => ?_⟩
  exact sequence E (RingHom.ker_isPrime p) hb (by rwa [he]) (by rwa [he])

def Simultaneous (n q : ℕ) : Prop :=
  (∃ k, 2 ≤ k ∧ k * (q - slots n + k) ≤ n-1 ∧ StationaryAt n q k) ∨
  (∃ k k₀, 2 ≤ k ∧ k * (q - slots n + k) ≤ n ∧ 0 < k₀ ∧ k₀ < k ∧ JumpAt n q k k₀)

theorem joint (hn : 0 < n) (hq : slots n < q) (h : ¬Case42 n q) :
    10 ≤ n ∧ q - slots n ≤ (n-6)/3 ∧ Simultaneous n q := by
  obtain ⟨hl,hr,_⟩ := necessary hn hq h
  have hu : 2*n ≤ q := by
    have := Nat.mul_le_mul_left n (show 4 ≤ n+1 from by omega)
    rw [mul_comm n 4] at this
    unfold slots at hq
    omega
  exact ⟨hl,hr,(Coisotropic.alternative hn hq h).2.2.imp
    (at_stationary hn hq hu) (at_jump hn hq hu)⟩

theorem two_only (hn : 0 < n) (hq : slots n < q)
    (hu : n < 3 * (q - slots n + 3)) (h : ¬Case42 n q) :
    StationaryAt n q 2 ∨ JumpAt n q 2 1 := by
  have small (k : ℕ) (hk : 2 ≤ k) (hc : k * (q - slots n + k) ≤ n) : k = 2 := by
    by_contra he
    have := Nat.mul_le_mul (show 3 ≤ k by omega)
      (show q - slots n + 3 ≤ q - slots n + k by omega)
    omega
  rcases (joint hn hq h).2.2 with ⟨k,hk,hc,hs⟩|⟨k,k₀,hk,hc,hp,hl,hj⟩
  · have := small k hk (by omega)
    subst k
    exact .inl hs
  have := small k hk hc
  have he : k₀ = 1 := by omega
  subst k k₀
  exact .inr hj

theorem first_gap (h : ¬Case42 10 56) : StationaryAt 10 56 2 ∨ JumpAt 10 56 2 1 :=
  two_only (by decide) (by decide) (by decide) h

theorem joint_sufficient (h : ∀ n q, 10 ≤ n → slots n < q → q - slots n ≤ (n-6)/3 →
    ¬Simultaneous n q) : Conjecture42 := by
  intro n q hn hq
  by_contra he
  obtain ⟨hl,hr,hs⟩ := joint hn hq he
  exact h n q hl hq hr hs

end Gromov.Curved.Conormal.Degeneration
end
