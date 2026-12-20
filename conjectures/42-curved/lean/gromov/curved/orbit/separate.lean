module

public import gromov.curved.orbit.weights

@[expose] public section

/-! Only the last parameter can survive. The identities first kill the last three coordinates, then two applications of invariance kill the rest. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Orbit


variable {K : Type} [Field K] [CharZero K] {x y z : K} {v : Nine K}

def Unseen (x y z : K) (v : Nine K) :=
  ∃ P : Nine K → Prop, P v ∧ (∀ u, P u → see x y z u = 0) ∧
    ∀ u, P u → ∀ i, P (next x y z u i)

omit [CharZero K] in
lemma Unseen.step (h : Unseen x y z v) (i : Op) : Unseen x y z (next x y z v i) := by
  obtain ⟨P,hv,ho,hs⟩ := h
  exact ⟨P,hs _ hv i,ho,hs⟩

omit [CharZero K] in
lemma Unseen.silent (h : Unseen x y z v) : Silent x y z v := by
  obtain ⟨P,hv,ho,hs⟩ := h
  intro w
  exact ho _ (hs _ (hs _ (hs _ (hs _ hv _) _) _) _)

lemma Unseen.last (h : Unseen x y z v) (hn : x ≠ 0 ∨ y ≠ 0) :
    v .k6 = 0 ∧ v .k7 = 0 ∧ v .k8 = 0 := by
  rcases hn with hx|hy
  · have hh := pow_ne_zero 5 hx
    exact ⟨(mul_eq_zero.mp (certificate x y z h.silent checked_x6)).resolve_left hh,
      (mul_eq_zero.mp (certificate x y z h.silent checked_x7)).resolve_left hh,
      (mul_eq_zero.mp (certificate x y z h.silent checked_x8)).resolve_left hh⟩
  have hh := pow_ne_zero 5 hy
  exact ⟨(mul_eq_zero.mp (certificate x y z h.silent checked_y6)).resolve_left hh,
    (mul_eq_zero.mp (certificate x y z h.silent checked_y7)).resolve_left hh,
    (mul_eq_zero.mp (certificate x y z h.silent checked_y8)).resolve_left hh⟩

lemma Unseen.middle (h : Unseen x y z v) (hn : x ≠ 0 ∨ y ≠ 0) :
    v .k3 = 0 ∧ v .k4 = 0 ∧ v .k5 = 0 := by
  obtain ⟨h6,h7,h8⟩ := h.last hn
  by_cases hx : x = 0
  · have hy := hn.resolve_left (not_not.mpr hx)
    have hh := (h.step .a).last hn
    simp [next,h6,h7,h8,hx,hy] at hh
    refine ⟨hh.1,?_,?_⟩
    · apply mul_left_cancel₀ hy
      linear_combination -hh.2.1 / 2
    apply mul_left_cancel₀ hy
    linear_combination -hh.2.2 / 2
  have hh := (h.step .c).last hn
  simp [next,h6,h7,h8,hx,← two_mul] at hh
  exact ⟨hh.1,hh.2.1, (mul_eq_zero.mp (by simpa [hh.1] using hh.2.2 : x * v .k5 = 0)).resolve_left hx⟩

theorem separate (h : Unseen x y z v) (hn : x ≠ 0 ∨ y ≠ 0) : v = 0 := by
  obtain ⟨h6,h7,h8⟩ := h.last hn
  obtain ⟨h3,h4,h5⟩ := h.middle hn
  have hf : v .k0 = 0 ∧ v .k1 = 0 ∧ v .k2 = 0 := by
    rcases hn with hx|hy
    · simpa [next,h3,h4,h5,h6,h7,h8,hx] using (h.step .c).middle (.inl hx)
    simpa [next,h3,h4,h5,h6,h7,h8,hy] using (h.step .a).middle (.inr hy)
  funext i
  cases i <;> simp [hf,h3,h4,h5,h6,h7,h8]

end Gromov.Curved.Conormal.Orbit
end
