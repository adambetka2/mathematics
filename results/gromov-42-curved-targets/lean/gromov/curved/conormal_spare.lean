module

public import gromov.curved.conormal_budget

@[expose] public section

/-! A direction invisible to a matrix either descends to the field or saves one of its constraints. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal
open MvPolynomial

namespace Ambient
open Gromov.Jets
variable {n q : ℕ}

open Matrix
variable {K ν σ : Type} [Field K] [CharZero K] {p : Pol n q →+* K}

omit [CharZero K] in
lemma Valid.correct {D E : Pol n q → K} (hD : Valid p D) (hE : Valid p E) (x : K) :
    Valid p (fun g => D g - x * E g) := by
  refine ⟨?_,?_,?_⟩
  · intro a b
    simp only [hD.1,hE.1]
    ring
  · intro a b
    simp only [hD.2.1,hE.2.1]
    ring
  · intro g hg
    simp only [hD.2.2 _ hg,hE.2.2 _ hg,mul_zero,sub_zero]

theorem Prescribe.save {k : ℕ} {M : ν → σ → Pol n q} (H : Prescribe p M)
    (h : Control p ∅ (k+1)) {E : Pol n q → K} (hE : Valid p E)
    (h0 : ∀ i j, E (M i j) = 0) {g : Pol n q} (hg : p g = 0) (hne : E g ≠ 0) :
    Budget k (Matrix.of fun l s => p (M l s)) := by
  obtain ⟨L,hL⟩ := H
  obtain ⟨f,hf⟩ := h
  obtain ⟨t,ht⟩ : ∃ t, E (f t) ≠ 0 := by
    by_contra! hz
    exact hne (hf E hE hz g ⟨hg,by simp⟩)
  let gain := (E (f t))⁻¹ • L (f t)
  let obs := LinearMap.pi (fun i => L (f (t.succAbove i)) - E (f (t.succAbove i)) • gain)
  refine ⟨obs,fun B hB => ?_⟩
  let D := fun g => L g B - gain B * E g
  have hd : Valid p D := (hL B).1.correct hE _
  have hz : ∀ i, D (f i) = 0 := by
    refine Fin.succAboveCases t ?_ (fun i => ?_)
    · simp [D,gain,mul_right_comm (E (f t))⁻¹,inv_mul_cancel₀ ht]
    · have he : L (f (t.succAbove i)) B - E (f (t.succAbove i)) * gain B = 0 := congrFun hB i
      simpa only [D,mul_comm (gain B)] using he
  obtain ⟨δ,hδ⟩ := descend p hd (fun g hg => hf _ hd hz _ ⟨hg,by simp⟩)
  exact ⟨δ,fun i j => (hδ _).trans (by simp [D,h0,(hL B).2])⟩

theorem Prescribe.free {k : ℕ} {M : ν → σ → Pol n q} (H : Prescribe p M)
    (h : Control p ∅ k) (hm : ∀ d, Budget d (Matrix.of fun l s => p (M l s)) → k ≤ d)
    {E : Pol n q → K} (hE : Valid p E) (h0 : ∀ i j, E (M i j) = 0) :
    ∃ δ : Derivation ℚ K K, ∀ g, δ (p g) = E g := by
  apply descend p hE
  intro g hg
  cases k with
  | zero =>
    obtain ⟨f,hf⟩ := h
    exact hf _ hE (fun i => Fin.elim0 i) g ⟨hg,by simp⟩
  | succ k =>
    by_contra hn
    have := hm k (H.save h hE h0 hg hn)
    omega

end Ambient

end Gromov.Curved.Conormal
end
