module

public import gromov.curved.pencil.pole

@[expose] public section

/-! The minor equations persist through any word of their Hamiltonians. Scaling the form or the state preserves every vanishing. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Pencil

open Quadratic
variable {K : Type} [Field K] [CharZero K]

def run (Ω : Form K) (z : State K) : List Cut → State K
  | [] => z
  | i :: w => step Ω i (run Ω z w)

def Silent (Ω : Form K) (z : State K) :=
  symm z ∧ ∀ w i, Quadratic.eval (run Ω z w) i = 0

variable {Ω : Form K} {z : State K}

omit [CharZero K] in
lemma run_scale (Ω : Form K) (z : State K) (s t : K) (w : List Cut) :
    run (s • Ω) (t • z) w = (s^w.length*t) • run Ω z w := by
  induction w with
  | nil => simp [run]
  | cons i w ih =>
    rw [run,run,ih,List.length_cons,pow_succ]
    funext j
    simp only [step,part,Pi.smul_apply,smul_eq_mul]
    ring

omit [CharZero K] in
lemma Silent.scale (h : Silent Ω z) (s t : K) : Silent (s • Ω) (t • z) := by
  refine ⟨fun i j => by simp only [Pi.smul_apply,h.1 i j],fun w i => ?_⟩
  rw [run_scale]
  change (s^w.length*t) * _ - (s^w.length*t) * _ = 0
  rw [← mul_sub]
  exact mul_eq_zero_of_right _ (h.2 w i)

open MvPolynomial
variable {ι R : Type} [Fintype ι] [CommRing R] [Algebra ℚ R]
    {D : ι → Derivation ℚ R R} {p : MvPolynomial ι R →+* K}
    {J : Ideal (MvPolynomial ι R)} {f : I → MvPolynomial ι R}

omit [CharZero K] in
theorem obstruction (hp : J.IsPrime) (hl : J ≤ RingHom.ker p)
    (hJ : Closed D J) (hm : ∀ i, Quadratic.minor f i ∈ J) (hf : ∀ i, p (f i) = 0)
    (hn : ∃ i j, form D p f i j ≠ 0) : ∃ z, z ≠ 0 ∧ Silent (form D p f) z := by
  obtain ⟨i,j,hij⟩ := hn
  have hv : multipliers J (Quadratic.product f) ≤ RingHom.ker p := by
    intro a ha
    by_contra ht
    have hu (k) : f k ∈ J := hp.mem_of_pow_mem 2 (by
      rw [pow_two]
      exact (hp.mem_or_mem (show a * (f k * f k) ∈ J from ha (k,k))).resolve_left
        (fun h => ht (hl h)))
    exact hij (hl (hJ _ (hu i) _ (hu j)))
  obtain ⟨z,hz,h⟩ := witness hv
  refine ⟨z,hz,symmetric h,fun w => detected (p := p) hm ?_⟩
  induction w with
  | nil => exact h
  | cons a w ih => exact stable hJ hm hf ih a

def plane (x y : K) (i j : I) :=
  if (i,j) = (0,4) ∨ (i,j) = (1,2) ∨ (i,j) = (3,5) then x
  else if (j,i) = (0,4) ∨ (j,i) = (1,2) ∨ (j,i) = (3,5) then -x
  else if (i,j) = (1,5) ∨ (i,j) = (2,3) ∨ (i,j) = (2,4) then y
  else if (j,i) = (1,5) ∨ (j,i) = (2,3) ∨ (j,i) = (2,4) then -y else 0

/-- Hold the tail fixed for one simplification pass, so zero coefficients
    disappear before any expressions for the next stage are expanded. -/
def tailState (Ω : Form K) (z : State K) (w : List Cut) := run Ω z w

omit [CharZero K] in
lemma strip (Ω : Form K) (z : State K) (a : Cut) (w : List Cut) :
    run Ω z (a::w) = step Ω a (tailState Ω z w) := rfl

end Gromov.Curved.Conormal.Pencil
end
