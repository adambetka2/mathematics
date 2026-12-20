module

public import gromov.curved.conormal_ray

@[expose] public section

/-! Two jets with the same first three orders cannot both be bad if the fourth-order change forces incompatible mixed partials. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal
open MvPolynomial

namespace Ambient
open Gromov.Jets
variable {n q : ℕ}

variable {K : Type} [Field K] {p p' : Pol n q →+* K} {x y : Space n → K}
  {a b : Fin n}

def jump (a b i j : Fin n) (K : Type) [Field K] : Vector n K :=
  if i = a ∧ j = a then Pi.single (pair a b) 1 else 0

lemma no_twist (hab : a ≠ b) (z : Fin n → Fin n → Vector n K)
    (hs : ∀ i j, z i j = z j i)
    (hd : ∀ k j, ∑ i, z k i (pair i j) = 0)
    (ht : ∀ i j, ∃ t : K, z i j + jump a b i j K = t • eye n K) : False := by
  choose t he using ht
  have hh (i j) : z i j = t i j • eye n K - jump a b i j K :=
    eq_sub_of_add_eq (he i j)
  have heq : t a b = t b a := by
    have hu := congrFun (hs a b) (pair a a)
    rw [hh,hh] at hu
    simpa [jump,hab,Ne.symm hab] using hu
  have ha := hd a b
  simp_rw [hh,Pi.sub_apply,Pi.smul_apply,eye_pair,smul_eq_mul] at ha
  have h₁ : t a b = 1 := by
    simpa [Finset.sum_sub_distrib,mul_ite,jump,ite_apply,sub_eq_zero] using ha
  have hb := hd b a
  simp_rw [hh,Pi.sub_apply,Pi.smul_apply,eye_pair,smul_eq_mul] at hb
  have h₂ : t b a = 0 := by simpa [mul_ite,jump,Ne.symm hab] using hb
  exact one_ne_zero (h₁.symm.trans (heq.trans h₂))

structure Twist (p p' : Pol n q →+* K) (a b : Fin n) : Prop where
  start : Ray p
  fixed : ∀ r z, read p' (Z r) z = read p (Z r) z
  linear : ∀ r i z, read p' (Z1 r i) z = read p (Z1 r i) z
  bend : ∀ r i j, read p' (Z2 r i j) (eye n K) =
    read p (Z2 r i j) (eye n K) + read p (Z r) (jump a b i j K)

theorem Twist.contradiction (h : Twist p p' a b) (hab : a ≠ b)
    (hp : I n q ≤ RingHom.ker p) (hp' : I n q ≤ RingHom.ker p') : False := by
  obtain ⟨x,hx,h0⟩ := normalized hp h.start
  have hr' : Ray p' := fun z hz => h.start z (fun r => by rw [← h.fixed]; exact hz r)
  obtain ⟨y,hy,h0'⟩ := normalized hp' hr'
  have hf : ∀ i, first y i = first x i := by
    suffices ∀ i, first y i - first x i = 0 from fun i => sub_eq_zero.mp (this i)
    refine h.start.joint (fun i => first y i - first x i) ?_ ?_
    · intro i r
      rw [read_sub,sub_eq_zero]
      have ht := hy.one r i
      rw [h.linear,h.fixed,h0',← h0] at ht
      exact add_left_cancel (ht.trans (hx.one r i).symm)
    · intro j
      simp only [Pi.sub_apply,Finset.sum_sub_distrib,hx.div,hy.div,h0',h0,sub_self]
  refine no_twist hab (fun i j => second y i j - second x i j) ?_ ?_ ?_
  · intro i j
    rw [hx.sym,hy.sym]
  · intro k j
    simp only [Pi.sub_apply,Finset.sum_sub_distrib,hx.grad_div,hy.grad_div,hf,sub_self]
  · intro i j
    apply h.start
    intro r
    rw [read_add,read_sub]
    have ht := hy.two r i j
    rw [h0',h.bend,h.linear,h.linear,h.fixed,hf,hf,← h0] at ht
    linear_combination ht - hx.two r i j

end Ambient

end Gromov.Curved.Conormal
end
