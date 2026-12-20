module

public import gromov.curved.mixed.symmetric

@[expose] public section

/-! A nonconstant projective quadratic gives three independent products. One evaluation at zero followed by cancellation suffices. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Mixed

variable {K : Type} [Field K] [CharZero K]
variable {U : Data K}

open Polynomial

def scalarLine (U : Data K) (i : H) : K[X] :=
  C (U.1 i) + X * C (axial U.2.1 i) + X^2 * C (U.2.2 i)

omit [CharZero K] in
lemma eval_scalarLine (i : H) (t : K) :
    eval t (scalarLine U i) = quadLine U t i := by simp only [scalarLine,quadLine,eval_add,eval_mul,eval_C,eval_X,eval_pow]

lemma independent_products {P Q : K[X]} (hp : eval 0 P ≠ 0) (hq : eval 0 Q = 0)
    (hu : Q ≠ 0) {x y z : K} (hn : ∀ n : ℕ, x * (eval (n:K) P)^2 +
      y * eval (n:K) P * eval (n:K) Q + z * (eval (n:K) Q)^2 = 0) :
    x = 0 ∧ y = 0 ∧ z = 0 := by
  have hx : x = 0 := by simpa [hq,hp] using hn 0
  have he : (C y * P + C z * Q) * Q = 0 := by
    apply eq_of_infinite_eval_eq
    refine (Set.infinite_range_of_injective (Nat.cast_injective (R := K))).mono ?_
    rintro _ ⟨n,rfl⟩
    change eval (n:K) _ = eval (n:K) _
    simp only [eval_mul,eval_add,eval_C,eval_zero]
    rw [add_mul,mul_assoc (z : K),← pow_two]
    simpa only [hx,zero_mul,zero_add] using hn n
  have hh := (mul_eq_zero.mp he).resolve_right hu
  have hy : y = 0 := by simpa [hq,hp] using congrArg (eval (0 : K)) hh
  exact ⟨hx,hy,by simpa [hy,hu] using hh⟩

omit [CharZero K] in
lemma pairing_unit (i : H) (v : H → K) : pairing (unit i) v = v i := by
  fin_cases i <;> simp [pairing,unit]

theorem Rich.nonzero (h : Rich U) : ¬∀ y, test U.2.1 (quadLine U y) = 0 := by
  intro hz
  obtain ⟨i,hi⟩ := h.live
  obtain ⟨j,t,ht⟩ := h.diverge hi
  let P := scalarLine U i
  let Q := C (U.1 i) * scalarLine U j - C (U.1 j) * scalarLine U i
  have hp : eval 0 P ≠ 0 := by simpa [P,eval_scalarLine,quadLine] using hi
  have hq : eval 0 Q = 0 := by simp [Q,eval_scalarLine,quadLine,mul_comm]
  have hu : Q ≠ 0 := by
    intro he
    apply ht
    simpa only [Q,eval_sub,eval_mul,eval_scalarLine,eval_C,eval_zero] using congrArg (eval t) he
  let w : H → K := U.1 i • unit (K := K) j - U.1 j • unit (K := K) i
  have hw (r : K) : pairing w (quadLine U r) = eval r Q := by
    rw [show ∀ v, pairing w v = U.1 i * pairing (unit j) v - U.1 j * pairing (unit i) v by
      intro v; simp only [w,pairing,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]; ring]
    simp only [Q,pairing_unit,eval_sub,eval_mul,eval_C,eval_scalarLine]
  obtain ⟨x,y,z,hn,hv⟩ := h.products hz (unit i) w
  have ha := independent_products hp hq hu (x := x) (y := y) (z := z) (by
    intro n
    simpa only [hw,pairing_unit,P,eval_scalarLine] using hv n)
  simp [ha.1,ha.2.1,ha.2.2] at hn

variable {R : Type} [CommRing R] {p : R →+* K} {P : R → R → R} {f g : H → R}

theorem must_stop (hP : ∀ x y, P x y = -P y x)
    (h : Rich (encode P p f g)) (ha : Alternative P p f g) :
    ∃ t, (∀ i, quadLine (encode P p f g) t i = 0) ∧
      ¬Steering (atBlock p t (crossBlock P f g)) (atBlock p t (triple P f g)) := by
  obtain ⟨t,⟨_,h0⟩|⟨h0,h1⟩⟩ := ha
  · exact (h.nonzero (fun y => by simpa only [read_axis hP,test_axis hP] using h0 y)).elim
  rw [read_axis hP] at h0
  exact ⟨t,h0,h1⟩

end Gromov.Curved.Conormal.Mixed
end
