module

public import gromov.curved.extension.unbounded

@[expose] public section

/-! Map derivatives are independent variables in the new coefficient ring.
If a multiplier component passes through an exceptional point, its
height cannot be finite. This uses height in the larger ring. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Extension
open Gromov.Jets Ambient MvPolynomial

variable {n q : ℕ} {S : Type} [CommRing S]

variable [Algebra ℚ S] {ρ : Pol n q →+* S} {Q Y : Ideal S}

/-- Map partial derivatives survive the change of coefficients. -/
def Vertical (ρ : Pol n q →+* S) :=
  ∀ t : Universal.Index n q, 2 ≤ deg t.2 →
    ∃ d : Derivation ℚ S S, ∀ f, d (ρ f) = ρ (Ambient.diff t f)

theorem tower (h : Vertical ρ) (hb : ¬Bounded (Ideal.comap ρ Q)) (k : ℕ) :
    ∃ F : Finset (Pol n q), (∀ f ∈ F, ρ f ∈ Q) ∧ Slice.Floor Q (ρ '' (F : Set _)) k := by
  classical
  induction k with
  | zero =>
    exact ⟨∅,by simp,fun _ _ _ _ => by simp⟩
  | succ k ih =>
    obtain ⟨F,hF,hk⟩ := ih
    let A := F.biUnion MvPolynomial.vars
    unfold Bounded at hb
    push Not at hb
    obtain ⟨t,ht,g,hg,hdg⟩ := hb (A.sup Ambient.height + 2)
    obtain ⟨d,hd⟩ := h t (by omega)
    have hz : ∀ s ∈ ρ '' (F : Set _), d s = 0 := by
      rintro s ⟨f,hf,rfl⟩
      rw [hd, Ambient.diff, pderiv_eq_zero_of_notMem_vars, map_zero]
      intro hi
      have hh : Sum.inl t ∈ A := Finset.mem_biUnion.mpr ⟨f,hf,hi⟩
      have hx : deg t.2 ≤ A.sup Ambient.height := Finset.le_sup (f := Ambient.height) hh
      omega
    refine ⟨insert g F,?_,?_⟩
    · intro f hf
      rcases Finset.mem_insert.mp hf with rfl|hf
      · exact hg
      exact hF _ hf
    rw [Finset.coe_insert,Set.image_insert_eq]
    exact Slice.higher hk d hz _ (by rw [hd]; exact hdg)

theorem infinite_height (h : Vertical ρ) (hp : Q.IsPrime)
    (hb : ¬Bounded (Ideal.comap ρ Q)) : Q.height = ⊤ := by
  have hh (k : ℕ) : (k : ℕ∞) ≤ Q.height := by
    obtain ⟨F,hF,hk⟩ := tower h hb k
    exact hk Q hp (Ideal.span_le.mpr (by rintro _ ⟨f,hf,rfl⟩; exact hF _ hf)) le_rfl
  by_contra ht
  obtain ⟨m,hm⟩ := ENat.ne_top_iff_exists.mp ht
  have hu := hh (m+1)
  rw [← hm] at hu
  have : m+1 ≤ m := by exact_mod_cast hu
  omega

theorem bad_minimal_height (hn : 0 < n) (hq : slots n < q) (hu : 2*n ≤ q)
    (L : Horizontal ρ) (h : Vertical ρ)
    (hy : Y.IsPrime) (ht : ¬Ambient.Tests (Ideal.comap ρ Y))
    (hQ : Q ∈ (ideal ρ).minimalPrimes) (hl : Q ≤ Y) : Q.height = ⊤ :=
  infinite_height h hQ.1.1 (contracted_unbounded hn hq hu L hy ht hQ hl)

theorem tests_of_height (hn : 0 < n) (hq : slots n < q) (hu : 2*n ≤ q)
    (L : Horizontal ρ) (h : Vertical ρ) (hy : Y.IsPrime)
    (hh : Y.height ≠ ⊤) (hi : ideal ρ ≤ Y) : Ambient.Tests (Ideal.comap ρ Y) := by
  by_contra ht
  obtain ⟨Q,hQ,hl⟩ := Ideal.exists_minimalPrimes_le hi
  have hm := Ideal.height_mono hl
  rw [bad_minimal_height hn hq hu L h hy ht hQ hl] at hm
  exact hh (top_unique hm)

end Gromov.Curved.Conormal.Extension
