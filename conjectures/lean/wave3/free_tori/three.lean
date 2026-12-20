module
public import wave3.free_tori.three_calc
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
@[expose] public section
noncomputable section
namespace Wave3.FreeTori
namespace Tri
open Wave3.MixedHessian Real Matrix
def F : Fin 9 → P → ℝ :=
  ![wave ![1,0,0] 1 0,wave ![1,0,0] 0 1,wave ![0,1,0] 1 0,wave ![0,1,0] 0 1,
    modR 0 (amp 8 1 1) (amp (-1) 2 (-2)) (w 1) z,
    modI 0 (amp 8 1 1) (amp (-1) 2 (-2)) (w 1) z,
    modR 0 (amp (-2) 0 1) (amp 0 1 0) (w (-1)) z,
    modI 0 (amp (-2) 0 1) (amp 0 1 0) (w (-1)) z,wave z 1 0]
lemma regular (i : Fin 9) : Periodic (F i) := by
  fin_cases i <;> simp [F] <;> first | exact wave_ok .. | exact modR_ok _ (ok ..) (ok ..) _ _ | exact modI_ok _ (ok ..) (ok ..) _ _

def jet (f : P → ℝ) (x : P) : Fin 9 → ℝ :=
  ![D f 0 x,D f 1 x,H f 0 0 x,H f 1 1 x,D f 2 x,H f 2 2 x,H f 0 1 x,H f 0 2 x,H f 1 2 x]
def M (x : P) := Matrix.of fun i j => jet (F i) x j
lemma row (x : P) (r : Fin 9 → ℝ) (hr : M x *ᵥ r = 0) (i : Fin 9) :
    D (F i) 0 x*r 0+D (F i) 1 x*r 1+H (F i) 0 0 x*r 2+H (F i) 1 1 x*r 3+
      test (F i) x (r 4) (r 5) (r 6) (r 7) (r 8) = 0 := by
  simpa [M,mulVec,dotProduct,jet,Fin.sum_univ_succ,test,add_assoc] using congrFun hr i

lemma pair (a u v : ℝ) (p : -sin a*u + -cos a*v=0) (q : cos a*u + -sin a*v=0) :
    u = 0 ∧ v = 0 := by
  constructor
  · linear_combination -sin a*p+cos a*q-u*sin_sq_add_cos_sq a
  · linear_combination -cos a*p-sin a*q-v*sin_sq_add_cos_sq a

set_option maxHeartbeats 2400000 in
lemma nonsing (x : P) : (M x).det ≠ 0 := by
  intro hd
  obtain ⟨r,hr,h⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  have p := row x r h 0
  have q := row x r h 1
  have u := row x r h 2
  have v := row x r h 3
  simp [F,test,wave_h,wave_d,wave] at p q u v
  obtain ⟨h0,h2⟩ := pair (angle ![1,0,0] x) (r 0) (r 2) (by linarith) (by linarith)
  obtain ⟨h1,h3⟩ := pair (angle ![0,1,0] x) (r 1) (r 3) (by linarith) (by linarith)
  have tail (i) : test (F i) x (r 4) (r 5) (r 6) (r 7) (r 8) = 0 := by
    simpa [h0,h1,h2,h3] using row x r h i
  have a := project (ok 8 1 1) (ok (-1) 2 (-2)) 1 x _ _ _ _ _ (tail 4) (tail 5)
  have b := project (ok (-2) 0 1) (ok 0 1 0) (-1) x _ _ _ _ _ (tail 6) (tail 7)
  simp only [da,Int.cast_one,Int.cast_neg] at a b
  simp only [amp] at a b
  have last := tail 8
  change test (wave z 1 0) x _ _ _ _ _ = 0 at last
  have z0 : z 0 = 0 := rfl
  have z1 : z 1 = 0 := rfl
  have z2 : z 2 = 1 := rfl
  simp [test,wave_h,wave_d,wave,z0,z1,z2] at last
  obtain ⟨h4,h5,h6,hs,hdif⟩ := rank5 _ _ (r 4) (r 5) (r 6) (r 7+r 8) (r 7-r 8)
    (sin_sq_add_cos_sq (angle z x)) (by linear_combination a.1) (by linear_combination a.2)
    (by linear_combination b.1) (by linear_combination b.2) (by linarith only [last])
  apply hr
  have h7 : r 7 = 0 := by linarith only [hs,hdif]
  have h8 : r 8 = 0 := by linarith only [hs,hdif]
  funext j
  fin_cases j <;> assumption
lemma free : Free F := by
  refine ⟨regular,?_⟩
  intro x g h hh
  obtain ⟨c,hc⟩ := vecMul_surjective_iff_isUnit.mpr
    ((M x).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr (nonsing x)))
      ![g 0,g 1,h 0 0,h 1 1,g 2,h 2 2,h 0 1,h 0 2,h 1 2]
  refine ⟨c,?_,?_⟩
  · intro i
    fin_cases i
    · exact congrFun hc 0
    · exact congrFun hc 1
    · exact congrFun hc 4
  intro i j
  have swap (a b : Fin 3) (hab : ∑ l, c l * H (F l) a b x = h a b) :
      ∑ l, c l * H (F l) b a x = h b a := by
    rw [hh b a]
    exact (Finset.sum_congr rfl fun l _ =>
      congrArg (fun t => c l * t) (H_sym (regular l).smooth b a x)).trans hab
  fin_cases i <;> fin_cases j
  · exact congrFun hc 2
  · exact congrFun hc 6
  · exact congrFun hc 7
  · exact swap 0 1 (congrFun hc 6)
  · exact congrFun hc 3
  · exact congrFun hc 8
  · exact swap 0 2 (congrFun hc 7)
  · exact swap 1 2 (congrFun hc 8)
  · exact congrFun hc 5
end Tri

theorem three : ExistsFree 3 :=
  ⟨Fin 3,Fin 9,inferInstance,inferInstance,inferInstance,by simp,by simp,Tri.F,Tri.free⟩
end Wave3.FreeTori
