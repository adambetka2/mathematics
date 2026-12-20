module

public import gromov.curved.syzygy.box
public import gromov.curved.syzygy.bending

@[expose] public section

/-! Two uses of the leading coefficients. One coefficient surviving flat specialization removes persistence. Avoidance of their common zero set suffices for arbitrary curved targets. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Syzygy

open Gromov.Jets Ambient Ambient.Graded Adjoint Descent MvPolynomial
open Gromov.Jets.RealChart
variable {n q : ℕ} {P : Ideal (Pol n q)}
    {t : Universal.Index n q} {a : MI n} {v : Row n q}

variable {T : Finset (Universal.Index n q)} {c : Universal.Index n q → Pol n q} {d : ℕ}

def SymbolAt (P : Ideal (Pol n q)) : Prop :=
  ∃ (T : Finset (Universal.Index n q)) (c : Universal.Index n q → Pol n q)
    (t : Universal.Index n q), Relation T c ∧ BoundedBy T (deg t.2) ∧ t ∈ T ∧ c t ∉ P

theorem certificate_at (hp : P.IsPrime) (h : SymbolAt P) : ¬ I n q ≤ P := by
  obtain ⟨T,c,t,hr,hd,ht,hn⟩ := h
  exact fun hi => solve hp hr hd ht rfl hn ((ideal_le T).trans hi)

theorem program (hc : Relation T c) (hd : BoundedBy T d) (ht : t ∈ T) (he : deg t.2 = d) :
    ∃ (k : ℕ) (Y : Program n q), (c t)^k ∈ ideal T ∧ Ambient.Inverts ((c t)^k) Y := by
  obtain ⟨k,hk⟩ := power hc hd ht he
  obtain ⟨Y,hY⟩ := Ambient.inverses (ideal_le T hk)
  exact ⟨k,Y,hk,hY⟩

theorem bounded_multiplier (hq : slots n < q) :
    ∃ (T : Finset (Universal.Index n q)) (f : Pol n q),
      f ≠ 0 ∧ f ∈ ideal T ∧ (∀ j ∈ T, ∀ i, j.2 i < side n) ∧
        ∃ Y : Program n q, Ambient.Inverts f Y := by
  obtain ⟨T,c,t,hc,ht,hn,hd,hb⟩ := exists_relation hq
  obtain ⟨k,Y,hk,hY⟩ := program hc hd ht rfl
  exact ⟨T,_,pow_ne_zero _ hn,hk,hb,Y,hY⟩

theorem symbol_somewhere (hq : slots n < q) :
    SymbolAt (⊥ : Ideal (Pol n q)) := by
  obtain ⟨T,c,t,hc,ht,hn,hd,_⟩ := exists_relation hq
  exact ⟨T,c,t,hc,hd,ht,hn⟩

theorem flat_lift (h : SymbolAt (Dilation.zeroPrime n q)) : Dilation.Lift n q := by
  have hh := certificate_at (RingHom.ker_isPrime Dilation.project) h
  obtain ⟨f,hf,hn⟩ := Set.not_subset.mp hh
  exact ⟨f,hf,hn⟩

theorem no_persistent (hn : 0 < n) (hq : slots n < q)
    (h : SymbolAt (Dilation.zeroPrime n q)) : ¬ Coisotropic.Persistent n q :=
  fun hp => (Dilation.persistent_iff hn hq (Background.twice hn hq)).mp hp (flat_lift h)

theorem all_targets (hq : 0 < q)
    (h : ∀ P : Ideal (Pol n q), P.IsPrime → ¬ Tests P → SymbolAt P) : Case42 n q := by
  apply of_tests hq
  apply Ambient.finite_of
  intro P hp hi
  by_contra ht
  exact certificate_at hp (h P hp ht) hi

theorem first_gap (h : ¬Case42 10 56) (hs : SymbolAt (Dilation.zeroPrime 10 56)) :
    Degeneration.JumpAt 10 56 2 1 :=
  (Dilation.first_gap h).resolve_left (not_not.mpr (flat_lift hs))

end Gromov.Curved.Conormal.Syzygy
end
