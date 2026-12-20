module

public import gromov.curved.surface_char

@[expose] public section

/-! Eliminate the common direction of a quadratic normal row and a cubic condition. This resultant can survive when both normal rows become proportional. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets

namespace Gromov.Curved.Surface

variable {R W : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup W] [Module R W]

variable {D : Fin 2 → Derivation ℚ R R} {L : Fin 2 → W →+ W}
    {A : Data R} {e : Triple W} {P : Ideal R}

abbrev Four (E : Type*) := Fin 4 → E

def cubic (D : Fin 2 → Derivation ℚ R R) (b : Triple R) : Four R :=
  ![D 0 (b 2), D 1 (b 2) - 2*D 0 (b 1), D 0 (b 0) - 2*D 1 (b 1), D 1 (b 0)]

def two (u : Triple R) (x y : R) := u 0 * x^2 + u 1 * x * y + u 2 * y^2

def three (c : Four R) (x y : R) := c 0 * x^3 + c 1*x^2*y + c 2*x*y^2 + c 3*y^3

def r0 (u : Triple R) (c : Four R) :=
  u 2^2*c 0 - u 0*(u 2*c 2 - u 1*c 3)

def r1 (u : Triple R) (c : Four R) :=
  u 2^2*c 1 - u 0*u 2*c 3 - u 1*(u 2*c 2 - u 1*c 3)

def resultant (u : Triple R) (c : Four R) :=
  two u (r1 u c) (-r0 u c)

omit [Algebra ℚ R] in
lemma joint_root (hp : P.IsPrime) {x y : R} {u : Triple R} {c : Four R}
    (hx : x ∉ P) (ha : two u x y ∈ P) (hb : three c x y ∈ P) :
    resultant u c ∈ P := by
  have hh : x^2 * (r0 u c*x + r1 u c*y) = u 2^2 * three c x y -
      ((u 2*c 2 - u 1*c 3)*x + u 2*c 3*y) * two u x y := by
    unfold r0 r1 two three
    ring
  have hx' : x^2 ∉ P := mt (hp.mem_of_pow_mem _) hx
  have hw : r0 u c*x + r1 u c*y ∈ P :=
    (hp.mem_or_mem (x := x^2) (y := r0 u c*x + r1 u c*y) (by
      rw [hh]
      exact P.sub_mem (P.mul_mem_left _ hb) (P.mul_mem_left _ ha))).resolve_left hx'
  have he : x^2 * resultant u c = (r1 u c)^2 * two u x y +
      (u 2 * (r0 u c*x - r1 u c*y) - u 1*x*r1 u c) * (r0 u c*x + r1 u c*y) := by
    unfold resultant two
    ring
  apply (hp.mem_or_mem (x := x^2) (y := resultant u c) ?_).resolve_left hx'
  rw [he]
  exact P.add_mem (P.mul_mem_left _ ha) (P.mul_mem_left _ hw)

omit [Algebra ℚ R] in
lemma normal_dot (A : Data R) : eval A.u A.b = 0 := by
  simp [eval,Data.b,cross]
  ring

omit [Algebra ℚ R] in
lemma normal_two (hd : A.Δ ∈ P) : two A.u (A.b 0) (A.b 1) ∈ P := by
  have hh : two A.u (A.b 0) (A.b 1) = A.b 0 * eval A.u A.b - A.u 2 * A.Δ := by
    simp only [two,eval,smul_eq_mul,Data.Δ,disc]
    ring
  rw [hh,normal_dot,mul_zero,zero_sub]
  exact P.neg_mem (P.mul_mem_left _ hd)

lemma normal_three (hd : A.Δ ∈ P) (ht : T D A.b A.Δ ∈ P) :
    three (cubic D A.b) (A.b 0) (A.b 1) ∈ P := by
  have he : three (cubic D A.b) (A.b 0) (A.b 1) =
      A.b 0 * T D A.b A.Δ - T D A.b (A.b 0) * A.Δ := by
    simp [three,cubic,T,Data.Δ,disc,Derivation.leibniz]
    ring
  rw [he]
  exact P.sub_mem (P.mul_mem_left _ ht) (P.mul_mem_left _ hd)

theorem System.residual (H : System D L A e) (hp : P ∈ (kill R e).minimalPrimes)
    (hd : A.Δ ∈ P) (hu : A.u 2 ∉ P) (hn : ∃ i, A.b i ∉ P) :
    resultant A.u (cubic D A.b) ∈ P := by
  have h0 : A.b 0 ∉ P := by
    intro h0
    have h1 : A.b 1 ∈ P := by
      have hh := P.sub_mem (P.mul_mem_right (A.b 2) h0) hd
      rw [Data.Δ,disc,sub_sub_cancel,← sq] at hh
      exact hp.1.1.mem_of_pow_mem _ hh
    have h2 : A.b 2 ∈ P := by
      apply (hp.1.1.mem_or_mem (x := A.u 2) (y := A.b 2) ?_).resolve_left hu
      have hh := normal_dot A
      simp only [eval,smul_eq_mul] at hh
      rw [eq_neg_of_add_eq_zero_right hh]
      exact P.neg_mem (P.add_mem (P.mul_mem_left _ h0) (P.mul_mem_left _ h1))
    obtain ⟨i,hi⟩ := hn
    fin_cases i <;> first | exact hi h0 | exact hi h1 | exact hi h2
  exact joint_root hp.1.1 h0 (normal_two hd) (normal_three hd (H.constraints hp hd).1)

end Gromov.Curved.Surface
end
