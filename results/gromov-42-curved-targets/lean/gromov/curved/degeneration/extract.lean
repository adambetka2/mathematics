module

public import gromov.curved.degeneration.letters

@[expose] public section

/-! Compare polynomial vanishing at a point and after setting the map jets to zero on any collection closed under map differentiation. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Degeneration

open Gromov.Jets Ambient Ambient.Graded MvPolynomial Coisotropic
variable {n q : ℕ} {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L]
    {p : Pol n q →+* K} {ξ : Fin n → K}
    {P Q : Ideal (Pol n q)} {J : Ideal (Symb n q)}

variable (E : Finset (Address n q))

variable {A : Set (Pol n q)}

theorem extract (p : Pol n q →+* K)
    (hd : ∀ f ∈ A, ∀ t, Ambient.diff t f ∈ A)
    {f : Pol n q} (hf : f ∈ A) (hn : freeze p f ≠ 0) :
    ∃ g ∈ A, ∀ v, eval v (freeze p g) ≠ 0 := by
  classical
  suffices hh : ∀ k g, g ∈ A → (freeze p g).totalDegree < k → freeze p g ≠ 0 →
      ∃ g ∈ A, ∀ v, eval v (freeze p g) ≠ 0 from hh _ _ hf (Nat.lt_succ_self _) hn
  intro k
  induction k with
  | zero => intro g hg hk; omega
  | succ k ih =>
    intro g hg hk hz
    by_cases h : (freeze p g).vars.Nonempty
    · obtain ⟨t,ht⟩ := h
      obtain ⟨hne,hlt⟩ := lower_degree ht
      rw [derivative] at hne hlt
      split at hne
      · exact (hne rfl).elim
      rename_i ne
      rw [ite_eq_right ne] at hlt
      exact ih _ (hd _ hg t) (by omega) hne
    have hc := vars_eq_empty_iff_eq_C.mp (Finset.not_nonempty_iff_eq_empty.mp h)
    refine ⟨g,hg,fun v he => hz ?_⟩
    rw [hc,eval_C] at he
    rw [hc,he,map_zero]

theorem discard_iff (p : Pol n q →+* K)
    (hd : ∀ f ∈ A, ∀ t, Ambient.diff t f ∈ A)
    (hz : ∀ f ∈ A, ∀ l, Ambient.diff (l,0) f = 0) :
    (∀ f ∈ A, p f = 0) ↔ (∀ f ∈ A, p (discardMap f) = 0) := by
  constructor
  · intro h f hf
    rw [at_zero p (hz f hf)]
    by_contra hn
    obtain ⟨g,hg,hne⟩ := extract p hd hf (by intro he; simp [he] at hn)
    apply hne (fun t => p (Ambient.coord t.1 t.2))
    rw [back,h _ hg]
  intro h f hf
  by_contra hn
  obtain ⟨g,hg,hne⟩ := extract p hd hf (by
    intro he
    apply hn
    rw [← back p f,he,map_zero])
  apply hne (fun _ => 0)
  rw [← at_zero p (hz _ hg),h _ hg]

theorem prime_iff (hQ : Q.IsPrime)
    (hd : ∀ f ∈ A, ∀ t, Ambient.diff t f ∈ A)
    (hz : ∀ f ∈ A, ∀ l, Ambient.diff (l,0) f = 0) :
    (∀ f ∈ A, f ∈ Q) ↔ (∀ f ∈ A, discardMap f ∈ Q) := by
  obtain ⟨K,hK,p,rfl,_⟩ := fraction_at Q hQ
  have : CharZero K := (RingHom.charZero_iff
    (p.comp (algebraMap ℚ (Pol n q))).injective).mp inferInstance
  exact discard_iff p hd hz

end Gromov.Curved.Conormal.Degeneration
end
