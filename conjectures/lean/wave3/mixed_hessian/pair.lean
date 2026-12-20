module
public import wave3.mixed_hessian.waves
public import Mathlib.Tactic.LinearCombination
@[expose] public section
noncomputable section
namespace Wave3.MixedHessian
open Wave3.FreeTori Real
abbrev Idx := Fin 3 ⊕ Fin 3
abbrev Freq := Idx → ℤ
def carrier (i : Fin 5) : Freq := Sum.elim (p i) (q i)
def harmonic (l : Fin 4) : Freq := Sum.elim (h l) (h l)
def phaseX (z : Domain) := z (.inl 0) + z (.inr 0)
def phaseY (z : Domain) := z (.inl 1) + z (.inr 1)

lemma harmonic_angle (l : Fin 4) (z : Domain) :
    angle (harmonic l) z = theta l (phaseX z) (phaseY z) := by
  have h2 : h l 2 = 0 := by revert l; decide
  simp [angle_apply,Fintype.sum_sum_type,harmonic,Fin.sum_univ_three,theta,phaseX,phaseY,h2]
  ring

lemma side_angles (w v : Freq) (z : Domain) :
    angle (w+v) z = angle w z + angle v z ∧ angle (w-v) z = angle w z - angle v z := by
  simp [angle_apply,add_mul,sub_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib]

/-- Demodulate a single frequency pair after taking the two derivatives. -/
lemma rotate (P R A B : ℝ) :
    cos P * (A*cos (P+R)+B*sin (P+R)) + sin P * (-B*cos (P+R)+A*sin (P+R)) =
      A*cos R+B*sin R ∧
    -sin P * (A*cos (P+R)+B*sin (P+R)) + cos P * (-B*cos (P+R)+A*sin (P+R)) =
      -B*cos R+A*sin R := by
  rw [cos_add,sin_add]
  constructor
  · linear_combination (A*cos R+B*sin R) * Real.sin_sq_add_cos_sq P
  · linear_combination (-B*cos R+A*sin R) * Real.sin_sq_add_cos_sq P

def partR (w v : Freq) (a b c d : ℝ) :=
  wave (w+v) ((d+b)/2) ((-a-c)/2) + wave (w-v) ((d-b)/2) ((c-a)/2)
def partI (w v : Freq) (a b c d : ℝ) :=
  wave (w+v) (-((-a-c)/2)) ((d+b)/2) + wave (w-v) (-((c-a)/2)) ((d-b)/2)

lemma rotated_part (w v : Freq) (a b c d : ℝ) (j k : Idx) (z : Domain) :
    let P := angle w z
    let T := angle v z
    let X := (w j:ℝ)*w k + (v j:ℝ)*v k
    let Y := (w j:ℝ)*v k + (v j:ℝ)*w k
    let R := H (partR w v a b c d) j k z
    let S := H (partI w v a b c d) j k z;
    -(cos P * R + sin P * S) = (d*cos T-c*sin T)*X + (b*cos T-a*sin T)*Y ∧
    -(-sin P * R + cos P * S) = (a*cos T+b*sin T)*X + (c*cos T+d*sin T)*Y := by
  let P := angle w z
  let T := angle v z
  have plus := rotate P T ((d+b)/2) ((-a-c)/2)
  have minus := rotate P (-T) ((d-b)/2) ((c-a)/2)
  rw [Real.cos_neg,Real.sin_neg] at minus
  let u := ((w j:ℝ)+v j)*((w k:ℝ)+v k)
  let t := ((w j:ℝ)-v j)*((w k:ℝ)-v k)
  simp only [partR,partI,add_h (wave_ok ..) (wave_ok ..),wave_h]
  simp only [wave,
    (side_angles w v z).1,(side_angles w v z).2,Pi.add_apply,Pi.sub_apply,Int.cast_add,Int.cast_sub]
  simp only [sub_eq_add_neg (angle w z) (angle v z)]
  constructor
  · linear_combination u * plus.1 + t * minus.1
  · linear_combination u * plus.2 + t * minus.2
end Wave3.MixedHessian
