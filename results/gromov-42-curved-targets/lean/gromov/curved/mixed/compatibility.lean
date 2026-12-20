module

public import gromov.curved.mixed.dynamics

@[expose] public section

/-! Differentiating orthogonality leaves a scalar polynomial identity. If the limiting ratio can move, the identity holds in every direction. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Mixed

open Polynomial
variable {R K L : Type} [CommRing R] [Field K] [Field L]
    {p : R →+* K} {φ : R →+* L} {t : K} {u : L}
    {f g : H → R}
    {P : R → R → R}
variable [CharZero L] {D : H → Derivation ℚ L L}

def response (B T : Block R) (a w : H → R) : H → R :=
  fun i => pairing a (B i) + pairing w (fun j => T j i)

def test (B : Block R) (a : H → R) := pairing a (fun i => pairing a (B i))

omit [CharZero L] in
lemma cancel_cycle {a w z : H → L} {e : L}
    (hw : ∃ i, w i ≠ 0) (ha : pairing a w = 0)
    (hh : ∀ i, e * a i + z (nxt i) * w (prv i) - z (prv i) * w (nxt i) = 0) :
    pairing a z = 0 := by
  obtain ⟨i,hi⟩ := hw
  apply mul_right_cancel₀ hi
  rw [zero_mul]
  have h₁ := hh (nxt i)
  have h₂ := hh (prv i)
  fin_cases i <;> simp [nxt,prv,pairing,-mul_eq_zero] at h₁ h₂ ha ⊢
  · linear_combination z 0 * ha + a 2 * h₁ - a 1 * h₂
  · linear_combination z 1 * ha + a 0 * h₁ - a 2 * h₂
  · linear_combination z 2 * ha + a 1 * h₁ - a 0 * h₂

lemma scalar {B T : Block L} {a w : H → L}
    (hw : ∃ i, w i ≠ 0) (hz : pairing a w = 0)
    (hg : ∀ h i, D h (w i) = transport B h i w)
    (ha : ∀ h i, D h (a i) = axial B i * a h + change T h i w) :
    pairing a (response B T a w) = 0 := by
  apply cancel_cycle (e := pairing (axial B) w) hw hz
  intro i
  have he := congrArg (D i) hz
  simp only [pairing,map_add,Derivation.leibniz,smul_eq_mul,hg,ha,map_zero,
    transport,change] at he
  simp only [response,pairing]
  linear_combination he

theorem continuum [CharZero K] (hd : Direction p φ f g u t) (h : Evolution P p φ f g u D)
    (hg : ∀ i, p (g i) = 0) (hne : ∃ i, atAxis p t (axis P f g) i ≠ 0)
    (y : K) : test (atBlock p y (crossBlock P f g)) (atAxis p y (axis P f g)) = 0 := by
  obtain ⟨i,hi⟩ := hne
  let a := axis P f g
  let F := pairing a (response (crossBlock P f g) (triple P f g) a (Polynomial.C ∘ g))
  have he : eval₂RingHom φ u F = 0 := by
    have H := scalar hd.live h.orthogonal h.column h.motion
    simpa only [F,a,atAxis,atBlock,pairing,response,Function.comp_apply,map_add,map_mul,
      send_C] using H
  have hz : eval₂RingHom p y F = 0 := by
    rw [← send_eval,(h.along i).free hi hd.passes he,eval_zero]
  simpa only [test,F,a,atAxis,atBlock,pairing,response,Function.comp_apply,map_add,map_mul,
    send_C,hg,zero_mul,add_zero] using hz

end Gromov.Curved.Conormal.Mixed
end
