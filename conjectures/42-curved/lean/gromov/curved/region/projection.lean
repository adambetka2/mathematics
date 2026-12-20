module

public import gromov.curved.background.metric

@[expose] public section

/-! For a completely arbitrary smooth background an exceptional prime must project away from every generic component of the target identities. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Region

open Gromov.Jets Ambient Ambient.Graded MvPolynomial
variable {n q : ℕ} {K : Type} [Field K] [CharZero K]
    {p : Pol n q →+* K} {P Q J : Ideal (Pol n q)}
open Background
variable {L B : Ideal (Data q)} {g : Data q}

def includeTarget (n q : ℕ) : Data q →ₐ[ℝ] Pol n q :=
  aeval (fun j => X (.inr j))

lemma recover {f : Pol n q} (h : ∀ a ∈ f.vars, ∃ j, a = Sum.inr j) :
    includeTarget n q (forget n q f) = f := by
  rw [forget,comp_aeval_apply]
  conv_rhs => rw [← MvPolynomial.aeval_X_left_apply f]
  apply eval₂Hom_congr' rfl _ rfl
  intro t ht _
  obtain ⟨j,rfl⟩ := h t ht
  simp [includeTarget]

abbrev restriction (P : Ideal (Pol n q)) : Ideal (Data q) :=
  Ideal.comap (includeTarget n q).toRingHom P

lemma restrict_mono (h : Q ≤ P) : restriction Q ≤ restriction P :=
  fun _ hf => h hf

theorem projection (hn : 0 < n) (hq : slots n < q)
    (hs : Stable (horizontal q) J) (hp : P.IsPrime) (hi : Background.ideal J ≤ P)
    (ht : ¬Ambient.Tests P) :
    ∃ Q ∈ (Background.ideal J).minimalPrimes, Q ≤ P ∧ restriction Q < restriction P := by
  obtain ⟨Q,hQ,hl⟩ := Ideal.exists_minimalPrimes_le hi
  have hb : Bounded P := by by_contra h; exact ht (Conditions.tests (many h _))
  have hu := Background.unbounded hn hq (Background.twice hn hq) hs hp ht hQ hl
  obtain ⟨f,hf,hq,hT⟩ := Degeneration.distant hp hQ.1.1 hb hl hu ∅
  have he := recover (f := f) fun a ha => (hT a ha).2
  refine ⟨Q,hQ,hl,lt_of_le_not_ge (restrict_mono hl) fun h => hq ?_⟩
  have hP' : forget n q f ∈ restriction P := by
    change includeTarget n q _ ∈ P
    rwa [he]
  have hQ' : includeTarget n q (forget n q f) ∈ Q := h hP'
  rwa [he] at hQ'

theorem generic_tests (hn : 0 < n) (hq : slots n < q)
    (hs : Stable (horizontal q) J) (hl : L ≤ restriction J)
    (hb : B ∈ L.minimalPrimes) (hp : P.IsPrime) (hi : Background.ideal J ≤ P)
    (he : restriction P ≤ B) : Ambient.Tests P := by
  by_contra ht
  obtain ⟨Q,hQ,hqp,hlt⟩ := projection hn hq hs hp hi ht
  have hQ' : (restriction Q).IsPrime := hQ.1.1.comap _
  have hx : B ≤ restriction Q :=
    hb.2 ⟨hQ',hl.trans (restrict_mono ((base_le J).trans hQ.1.2))⟩ (hlt.le.trans he)
  exact hlt.not_ge (he.trans hx)

end Gromov.Curved.Conormal.Region
end
