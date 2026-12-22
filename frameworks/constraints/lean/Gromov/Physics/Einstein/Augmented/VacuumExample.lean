module

public import Gromov.Physics.Einstein.Augmented.Nonlinear

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff BigOperators Matrix Topology
open Filter Topology Set Metric
open Gromov.Targets Gromov.Nash Gromov.Lifting
open Gromov.Physics Gromov.Physics.ScalarCurvature Gromov.Physics.Einstein

namespace Gromov.Physics.Einstein.Augmented

lemma vacPatch3_isOpen : IsOpen vacPatch3 :=
  isOpen_lt continuous_const (continuous_apply 0)

lemma zero_mem_vacPatch3 : (0 : Vec 3) ∈ vacPatch3 := by
  change (-1 : ℝ) < (0 : Vec 3) 0; norm_num

lemma vacA_pos {x : Vec 3} (hx : x ∈ vacPatch3) : 0 < vacA x := by
  unfold vacA
  apply Real.sqrt_pos.mpr
  have h1 : 0 < 1 + x 0 := by change -1 < x 0 at hx; linarith
  positivity

lemma vacA_sq (x : Vec 3) :
    vacA x ^ 2 = (1 + x 0) ^ 2 + (x 1) ^ 2 := by
  unfold vacA
  exact Real.sq_sqrt (by positivity)

lemma vacV_sq_add_vacW_sq {x : Vec 3} (hx : x ∈ vacPatch3) :
    vacV x ^ 2 + vacW x ^ 2 = 1 := by
  have ha_ne : vacA x ≠ 0 := (vacA_pos hx).ne'
  have hsq : vacA x ^ 2 = (1 + x 0) ^ 2 + (x 1) ^ 2 := vacA_sq x
  unfold vacV vacW
  field_simp [ha_ne]
  linarith

lemma vacMetric3_isMetric : IsMetric vacMetric3 :=
  ⟨contDiff_const, fun _ => ⟨isSymm_one, posDef_one⟩⟩

lemma vacK3_symm (t : ℝ) (x : Vec 3) : IsSymm (vacK3 t x) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [vacK3]

lemma vacA_contDiffAt {x : Vec 3} (hx : x ∈ vacPatch3) : ContDiffAt ℝ ∞ vacA x := by
  have ha_sq_pos : 0 < (1 + x 0) ^ 2 + (x 1) ^ 2 := by
    have h1 : 0 < 1 + x 0 := by change -1 < x 0 at hx; linarith
    positivity
  have hcoord : ∀ i : Fin 3, ContDiffAt ℝ ∞ (fun y : Vec 3 => y i) x :=
    fun i => (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) i).contDiffAt
  unfold vacA
  exact (Real.contDiffAt_sqrt ha_sq_pos.ne').comp x
    (((contDiffAt_const.add (hcoord 0)).pow 2).add ((hcoord 1).pow 2))

lemma vacV_contDiffAt {x : Vec 3} (hx : x ∈ vacPatch3) : ContDiffAt ℝ ∞ vacV x :=
  ((contDiff_apply ℝ (fun _ : Fin 3 => ℝ) (1 : Fin 3)).contDiffAt.neg).div
    (vacA_contDiffAt hx) (vacA_pos hx).ne'

lemma vacW_contDiffAt {x : Vec 3} (hx : x ∈ vacPatch3) : ContDiffAt ℝ ∞ vacW x :=
  (contDiffAt_const.add (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) (0 : Fin 3)).contDiffAt).div
    (vacA_contDiffAt hx) (vacA_pos hx).ne'

lemma vacK3_contDiffAt_patch (t : ℝ) {x : Vec 3} (hx : x ∈ vacPatch3) :
    ContDiffAt ℝ ∞ (vacK3 t) x := by
  have hcoord : ∀ i : Fin 3, ContDiffAt ℝ ∞ (fun y : Vec 3 => y i) x :=
    fun i => (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) i).contDiffAt
  refine contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j => ?_
  fin_cases i <;> fin_cases j
  · exact contDiffAt_const.mul (hcoord 2)
  · exact hcoord 2
  · exact vacV_contDiffAt hx
  · exact hcoord 2
  · exact contDiffAt_const.sub (contDiffAt_const.mul (hcoord 2))
  · exact vacW_contDiffAt hx
  · exact vacV_contDiffAt hx
  · exact vacW_contDiffAt hx
  · exact (((contDiffAt_const.add (contDiffAt_const.mul (hcoord 2))).pow 2).add
      ((hcoord 2).pow 2)).neg.div_const 2

private lemma pderiv_eq_of_hasDerivAt {f : Vec 3 → ℝ} {x : Vec 3} {k : Fin 3} {v : ℝ}
    (hf : DifferentiableAt ℝ f x)
    (hd : HasDerivAt (fun s : ℝ => f (x + s • eVec k)) v 0) :
    pderiv k f x = v :=
  (hasDerivAt_pderiv_line (f := f) (x := x) k hf).unique hd

lemma pderiv_vacA {x : Vec 3} (hx : x ∈ vacPatch3) (l : Fin 3) :
    pderiv l vacA x = match l with
      | ⟨0, _⟩ => vacW x
      | ⟨1, _⟩ => -vacV x
      | ⟨2, _⟩ => 0 := by
  have ha_pos := vacA_pos hx
  have ha_ne : vacA x ≠ 0 := ha_pos.ne'
  have hsq_pos : 0 < (1 + x 0) ^ 2 + (x 1) ^ 2 := by
    have h1 : 0 < 1 + x 0 := by change -1 < x 0 at hx; linarith
    positivity
  have hdiff : DifferentiableAt ℝ vacA x := (vacA_contDiffAt hx).differentiableAt (by simp)
  fin_cases l <;> dsimp only
  · refine pderiv_eq_of_hasDerivAt hdiff ?_
    change HasDerivAt (fun s : ℝ => vacA (x + s • eVec 0)) (vacW x) 0
    have hfun : (fun s : ℝ => vacA (x + s • eVec 0)) =
        fun s => Real.sqrt ((1 + (x 0 + s)) ^ 2 + (x 1) ^ 2) := by
      funext s; simp [vacA, eVec]
    rw [hfun]
    have hinner : HasDerivAt (fun s : ℝ => (1 + (x 0 + s)) ^ 2 + (x 1) ^ 2)
        (2 * (1 + x 0)) 0 := by
      have h1 : HasDerivAt (fun s : ℝ => 1 + (x 0 + s)) 1 0 := by
        simpa using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add
          ((hasDerivAt_const (0 : ℝ) (x 0)).fun_add (hasDerivAt_id (0 : ℝ)))
      have h2 := (h1.pow 2).add_const ((x 1) ^ 2)
      convert h2 using 1; ring
    have hrt := (Real.hasDerivAt_sqrt (by simpa using hsq_pos.ne')).comp (0 : ℝ) hinner
    change HasDerivAt ((fun r => Real.sqrt r) ∘ fun s => (1 + (x 0 + s)) ^ 2 + (x 1) ^ 2) (vacW x) 0
    convert hrt using 1
    unfold vacW vacA; simp only [add_zero]; field_simp [ha_ne]
  · refine pderiv_eq_of_hasDerivAt hdiff ?_
    change HasDerivAt (fun s : ℝ => vacA (x + s • eVec 1)) (-vacV x) 0
    have hfun : (fun s : ℝ => vacA (x + s • eVec 1)) =
        fun s => Real.sqrt ((1 + x 0) ^ 2 + (x 1 + s) ^ 2) := by
      funext s; simp [vacA, eVec]
    rw [hfun]
    have hinner : HasDerivAt (fun s : ℝ => (1 + x 0) ^ 2 + (x 1 + s) ^ 2)
        (2 * x 1) 0 := by
      have h1 : HasDerivAt (fun s : ℝ => x 1 + s) 1 0 := by
        simpa using (hasDerivAt_const (0 : ℝ) (x 1)).fun_add (hasDerivAt_id (0 : ℝ))
      have h2 := (hasDerivAt_const (0 : ℝ) ((1 + x 0) ^ 2)).fun_add (h1.pow 2)
      convert h2 using 1; ring
    have hrt := (Real.hasDerivAt_sqrt (by simpa using hsq_pos.ne')).comp (0 : ℝ) hinner
    change HasDerivAt ((fun r => Real.sqrt r) ∘ fun s => (1 + x 0) ^ 2 + (x 1 + s) ^ 2) (-vacV x) 0
    convert hrt using 1
    unfold vacV vacA; simp only [add_zero]; field_simp [ha_ne]
  · refine pderiv_eq_of_hasDerivAt hdiff ?_
    change HasDerivAt (fun s : ℝ => vacA (x + s • eVec 2)) 0 0
    have hfun : (fun s : ℝ => vacA (x + s • eVec 2)) = fun _ => vacA x := by
      funext s; simp [vacA, eVec]
    rw [hfun]; exact hasDerivAt_const 0 (vacA x)

lemma pderiv_vacA_inv {x : Vec 3} (hx : x ∈ vacPatch3) (l : Fin 3) :
    pderiv l (fun y => (vacA y)⁻¹) x = match l with
      | ⟨0, _⟩ => -vacW x * (vacA x)⁻¹ ^ 2
      | ⟨1, _⟩ => vacV x * (vacA x)⁻¹ ^ 2
      | ⟨2, _⟩ => 0 := by
  have ha_ne : vacA x ≠ 0 := (vacA_pos hx).ne'
  have hda : DifferentiableAt ℝ vacA x := (vacA_contDiffAt hx).differentiableAt (by simp)
  have hd_inv : DifferentiableAt ℝ (fun y => (vacA y)⁻¹) x := hda.inv ha_ne
  refine pderiv_eq_of_hasDerivAt hd_inv ?_
  have h1 := (hasDerivAt_pderiv_line (f := vacA) (x := x) l hda).fun_inv (by simpa using ha_ne)
  convert h1 using 1
  rw [pderiv_vacA hx l]
  simp only [zero_smul, add_zero]
  fin_cases l
  · dsimp only; field_simp [ha_ne]
  · dsimp only; field_simp [ha_ne]
  · dsimp only; simp

lemma pderiv_vacV {x : Vec 3} (hx : x ∈ vacPatch3) (l : Fin 3) :
    pderiv l vacV x = match l with
      | ⟨0, _⟩ => -vacV x * vacW x * (vacA x)⁻¹
      | ⟨1, _⟩ => -vacW x ^ 2 * (vacA x)⁻¹
      | ⟨2, _⟩ => 0 := by
  have ha_ne : vacA x ≠ 0 := (vacA_pos hx).ne'
  have hda : DifferentiableAt ℝ vacA x := (vacA_contDiffAt hx).differentiableAt (by simp)
  have hdv : DifferentiableAt ℝ vacV x := (vacV_contDiffAt hx).differentiableAt (by simp)
  have hv_sq := vacV_sq_add_vacW_sq hx
  refine pderiv_eq_of_hasDerivAt hdv ?_
  have hnum : HasDerivAt (fun s : ℝ => -((x + s • eVec l) 1))
      (if l = 1 then -1 else 0) 0 := by
    fin_cases l <;> dsimp only
    · change HasDerivAt (fun s : ℝ => -((x + s • eVec (0 : Fin 3)) 1)) (if (0 : Fin 3) = 1 then -1 else 0) 0
      have hfun : (fun s : ℝ => -((x + s • eVec (0 : Fin 3)) 1)) = fun _ => -x 1 := by
        funext s; simp [eVec]
      rw [hfun]; simpa using hasDerivAt_const (0 : ℝ) (-x 1)
    · change HasDerivAt (fun s : ℝ => -((x + s • eVec (1 : Fin 3)) 1)) (if (1 : Fin 3) = 1 then -1 else 0) 0
      have hfun : (fun s : ℝ => -((x + s • eVec (1 : Fin 3)) 1)) = fun s => -(x 1 + s) := by
        funext s; simp [eVec]
      rw [hfun]
      simpa using ((hasDerivAt_const (0 : ℝ) (x 1)).fun_add (hasDerivAt_id (0 : ℝ))).fun_neg
    · change HasDerivAt (fun s : ℝ => -((x + s • eVec (2 : Fin 3)) 1)) (if (2 : Fin 3) = 1 then -1 else 0) 0
      have hfun : (fun s : ℝ => -((x + s • eVec (2 : Fin 3)) 1)) = fun _ => -x 1 := by
        funext s; simp [eVec]
      rw [hfun]; simpa using hasDerivAt_const (0 : ℝ) (-x 1)
  have hdiv := hnum.fun_div (hasDerivAt_pderiv_line (f := vacA) (x := x) l hda) (by simpa using ha_ne)
  change HasDerivAt (fun s => -(x + s • eVec l) 1 / vacA (x + s • eVec l)) _ 0
  convert hdiv using 1
  rw [pderiv_vacA hx l]
  simp only [zero_smul, add_zero]
  have hv_def : x 1 = -vacV x * vacA x := by unfold vacV; field_simp [ha_ne]
  fin_cases l
  · simp; rw [hv_def]; field_simp [ha_ne]
  · simp; rw [hv_def]; field_simp [ha_ne]; nlinarith [hv_sq]
  · simp

lemma pderiv_vacW {x : Vec 3} (hx : x ∈ vacPatch3) (l : Fin 3) :
    pderiv l vacW x = match l with
      | ⟨0, _⟩ => vacV x ^ 2 * (vacA x)⁻¹
      | ⟨1, _⟩ => vacV x * vacW x * (vacA x)⁻¹
      | ⟨2, _⟩ => 0 := by
  have ha_ne : vacA x ≠ 0 := (vacA_pos hx).ne'
  have hda : DifferentiableAt ℝ vacA x := (vacA_contDiffAt hx).differentiableAt (by simp)
  have hdw : DifferentiableAt ℝ vacW x := (vacW_contDiffAt hx).differentiableAt (by simp)
  have hv_sq := vacV_sq_add_vacW_sq hx
  refine pderiv_eq_of_hasDerivAt hdw ?_
  have hnum : HasDerivAt (fun s : ℝ => 1 + (x + s • eVec l) 0)
      (if l = 0 then 1 else 0) 0 := by
    fin_cases l <;> dsimp only
    · change HasDerivAt (fun s : ℝ => 1 + (x + s • eVec (0 : Fin 3)) 0) (if (0 : Fin 3) = 0 then 1 else 0) 0
      have hfun : (fun s : ℝ => 1 + (x + s • eVec (0 : Fin 3)) 0) = fun s => 1 + (x 0 + s) := by
        funext s; simp [eVec]
      rw [hfun]
      simpa using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add
        ((hasDerivAt_const (0 : ℝ) (x 0)).fun_add (hasDerivAt_id (0 : ℝ)))
    · change HasDerivAt (fun s : ℝ => 1 + (x + s • eVec (1 : Fin 3)) 0) (if (1 : Fin 3) = 0 then 1 else 0) 0
      have hfun : (fun s : ℝ => 1 + (x + s • eVec (1 : Fin 3)) 0) = fun _ => 1 + x 0 := by
        funext s; simp [eVec]
      rw [hfun]; simpa using hasDerivAt_const (0 : ℝ) (1 + x 0)
    · change HasDerivAt (fun s : ℝ => 1 + (x + s • eVec (2 : Fin 3)) 0) (if (2 : Fin 3) = 0 then 1 else 0) 0
      have hfun : (fun s : ℝ => 1 + (x + s • eVec (2 : Fin 3)) 0) = fun _ => 1 + x 0 := by
        funext s; simp [eVec]
      rw [hfun]; simpa using hasDerivAt_const (0 : ℝ) (1 + x 0)
  have hdiv := hnum.fun_div (hasDerivAt_pderiv_line (f := vacA) (x := x) l hda) (by simpa using ha_ne)
  change HasDerivAt (fun s => (1 + (x + s • eVec l) 0) / vacA (x + s • eVec l)) _ 0
  convert hdiv using 1
  rw [pderiv_vacA hx l]
  simp only [zero_smul, add_zero]
  have hw_def : 1 + x 0 = vacW x * vacA x := by unfold vacW; field_simp [ha_ne]
  fin_cases l
  · simp; rw [hw_def]; field_simp [ha_ne]; nlinarith [hv_sq]
  · simp; rw [hw_def]; field_simp [ha_ne]
  · simp

def vacDKFormula (t v w s z : ℝ) : Fin 3 → SMat 3 :=
  ![ ![![0, 0, -v * w * s], ![0, 0, v ^ 2 * s], ![-v * w * s, v ^ 2 * s, 0]],
     ![![0, 0, -w ^ 2 * s], ![0, 0, v * w * s], ![-w ^ 2 * s, v * w * s, 0]],
     ![![t, 1, 0], ![1, -t, 0], ![0, 0, -t - (t ^ 2 + 1) * z]] ]

private lemma pderiv_coord_3 (l j : Fin 3) (x : Vec 3) :
    pderiv l (fun y : Vec 3 => y j) x = if l = j then 1 else 0 := by
  have hd : DifferentiableAt ℝ (fun y : Vec 3 => y j) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j).differentiableAt
  refine pderiv_eq_of_hasDerivAt hd ?_
  by_cases hlj : l = j
  · subst hlj
    have hfun : (fun s : ℝ => (x + s • eVec l) l) = fun s => x l + s := by funext s; simp [eVec]
    rw [hfun]; simp only [↓reduceIte]
    simpa using (hasDerivAt_const (0 : ℝ) (x l)).fun_add (hasDerivAt_id (0 : ℝ))
  · have hfun : (fun s : ℝ => (x + s • eVec l) j) = fun _ => x j := by
      funext s; simp [eVec, Ne.symm hlj]
    rw [hfun]; simp only [hlj, ↓reduceIte]; exact hasDerivAt_const 0 (x j)

lemma pderiv_vacK3 (t : ℝ) {x : Vec 3} (hx : x ∈ vacPatch3) (l i j : Fin 3) :
    pderiv l (fun y => vacK3 t y i j) x = vacDKFormula t (vacV x) (vacW x) (vacA x)⁻¹ (x 2) l i j := by
  have h2_d : DifferentiableAt ℝ (fun y : Vec 3 => y 2) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) (2 : Fin 3)).differentiableAt
  fin_cases i <;> fin_cases j
  ·
    change pderiv l (fun y => t * y 2) x = _
    rw [pderiv_const_mul l t h2_d, pderiv_coord_3]
    fin_cases l <;> simp [vacDKFormula]
  ·
    change pderiv l (fun y => y 2) x = _
    rw [pderiv_coord_3]
    fin_cases l <;> simp [vacDKFormula]
  ·
    change pderiv l vacV x = _
    rw [pderiv_vacV hx l]
    fin_cases l <;> simp [vacDKFormula]
  ·
    change pderiv l (fun y => y 2) x = _
    rw [pderiv_coord_3]
    fin_cases l <;> simp [vacDKFormula]
  ·
    change pderiv l (fun y => (-2 : ℝ) - t * y 2) x = _
    rw [pderiv_sub l (differentiableAt_const (-2 : ℝ)) (h2_d.const_mul t),
      pderiv_const, pderiv_const_mul l t h2_d, pderiv_coord_3]
    fin_cases l <;> simp [vacDKFormula]
  ·
    change pderiv l vacW x = _
    rw [pderiv_vacW hx l]
    fin_cases l <;> simp [vacDKFormula]
  ·
    change pderiv l vacV x = _
    rw [pderiv_vacV hx l]
    fin_cases l <;> simp [vacDKFormula]
  ·
    change pderiv l vacW x = _
    rw [pderiv_vacW hx l]
    fin_cases l <;> simp [vacDKFormula]
  ·
    change pderiv l (fun y => -((1 + t * y 2) ^ 2 + (y 2) ^ 2) / 2) x = _
    have hcd : DifferentiableAt ℝ (fun y : Vec 3 => -((1 + t * y 2) ^ 2 + (y 2) ^ 2) / 2) x :=
      (contDiffAt_pi.mp (contDiffAt_pi.mp (vacK3_contDiffAt_patch t hx) 2) 2).differentiableAt (by simp)
    refine pderiv_eq_of_hasDerivAt hcd ?_
    fin_cases l <;> dsimp only
    · change HasDerivAt (fun s : ℝ => -((1 + t * (x + s • eVec (0 : Fin 3)) 2) ^ 2 +
          ((x + s • eVec (0 : Fin 3)) 2) ^ 2) / 2) _ 0
      have hfun : (fun s : ℝ => -((1 + t * (x + s • eVec (0 : Fin 3)) 2) ^ 2 + ((x + s • eVec (0 : Fin 3)) 2) ^ 2) / 2) =
          fun _ => -((1 + t * x 2) ^ 2 + (x 2) ^ 2) / 2 := by funext s; simp [eVec]
      rw [hfun]
      convert hasDerivAt_const (0 : ℝ) (-((1 + t * x 2) ^ 2 + (x 2) ^ 2) / 2) using 1
      simp [vacDKFormula]
    · change HasDerivAt (fun s : ℝ => -((1 + t * (x + s • eVec (1 : Fin 3)) 2) ^ 2 +
          ((x + s • eVec (1 : Fin 3)) 2) ^ 2) / 2) _ 0
      have hfun : (fun s : ℝ => -((1 + t * (x + s • eVec (1 : Fin 3)) 2) ^ 2 + ((x + s • eVec (1 : Fin 3)) 2) ^ 2) / 2) =
          fun _ => -((1 + t * x 2) ^ 2 + (x 2) ^ 2) / 2 := by funext s; simp [eVec]
      rw [hfun]
      convert hasDerivAt_const (0 : ℝ) (-((1 + t * x 2) ^ 2 + (x 2) ^ 2) / 2) using 1
      simp [vacDKFormula]
    · change HasDerivAt (fun s : ℝ => -((1 + t * (x + s • eVec (2 : Fin 3)) 2) ^ 2 +
          ((x + s • eVec (2 : Fin 3)) 2) ^ 2) / 2) _ 0
      have hfun : (fun s : ℝ => -((1 + t * (x + s • eVec (2 : Fin 3)) 2) ^ 2 + ((x + s • eVec (2 : Fin 3)) 2) ^ 2) / 2) =
          fun s => -((1 + t * (x 2 + s)) ^ 2 + (x 2 + s) ^ 2) / 2 := by funext s; simp [eVec]
      rw [hfun]
      have hz : HasDerivAt (fun s : ℝ => x 2 + s) 1 0 := by
        simpa using (hasDerivAt_const (0 : ℝ) (x 2)).fun_add (hasDerivAt_id (0 : ℝ))
      have h1 : HasDerivAt (fun s : ℝ => 1 + t * (x 2 + s)) t 0 := by
        simpa using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add (hz.const_mul t)
      have htot := (((h1.fun_pow 2).fun_add (hz.fun_pow 2)).fun_neg).div_const 2
      convert htot using 1
      simp [vacDKFormula]
      ring

lemma vacMetric3_invMetric (y : Vec 3) (i j : Fin 3) :
    invMetric vacMetric3 y i j = if i = j then 1 else 0 := by
  have h : toMat (matOne 3) * (1 : Matrix (Fin 3) (Fin 3) ℝ) = 1 := by
    rw [mul_one]; ext a b; rfl
  exact congrFun (congrFun (Matrix.inv_eq_right_inv h) i) j

lemma vacMetric3_christoffel (y : Vec 3) (l i j : Fin 3) :
    christoffel vacMetric3 y l i j = 0 := by
  unfold christoffel vacMetric3; simp [pderiv_const]

lemma vacMetric3_riemann (y : Vec 3) (l j k i : Fin 3) :
    riemann vacMetric3 y l j k i = 0 := by
  unfold riemann; simp [vacMetric3_christoffel, pderiv_const]

lemma vacMetric3_ricci (y : Vec 3) (j i : Fin 3) :
    ricci vacMetric3 y j i = 0 := by
  unfold ricci; simp [vacMetric3_riemann]

lemma vacMetric3_scalarCurvature (y : Vec 3) :
    scalarCurvature vacMetric3 y = 0 := by
  unfold scalarCurvature; simp [vacMetric3_ricci]

lemma vacMetric3_covDerivMat (K : Vec 3 → SMat 3) (y : Vec 3) (l i j : Fin 3) :
    covDerivMat vacMetric3 K y l i j = pderiv l (fun z => K z i j) y := by
  unfold covDerivMat; simp [vacMetric3_christoffel]

lemma vacMetric3_innerMat (A B : SMat 3) (y : Vec 3) :
    innerMat vacMetric3 A B y = ∑ i : Fin 3, ∑ j : Fin 3, A i j * B i j := by
  unfold innerMat
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp [vacMetric3_invMetric]

lemma vacK3_trace (t : ℝ) (x : Vec 3) :
    traceMat vacMetric3 (vacK3 t) x = -2 - ((1 + t * x 2) ^ 2 + (x 2) ^ 2) / 2 := by
  unfold traceMat
  simp only [vacMetric3_invMetric, Fin.sum_univ_three, vacK3,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
    ↓reduceIte, show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
    show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
    show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]
  ring

lemma vacK3_inner (t : ℝ) {x : Vec 3} (hx : x ∈ vacPatch3) :
    innerMat vacMetric3 (vacK3 t x) (vacK3 t x) x = (traceMat vacMetric3 (vacK3 t) x) ^ 2 := by
  rw [vacK3_trace, vacMetric3_innerMat]
  simp only [Fin.sum_univ_three, vacK3,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  have hv2 := vacV_sq_add_vacW_sq hx
  nlinarith [hv2]

theorem vacK3_hamiltonian_zero (t : ℝ) {x : Vec 3} (hx : x ∈ vacPatch3) :
    hamiltonian vacMetric3 (vacK3 t) x = 0 := by
  unfold hamiltonian
  rw [vacMetric3_scalarCurvature, vacK3_inner t hx]
  ring

theorem vacK3_momentum_zero (t : ℝ) {x : Vec 3} (hx : x ∈ vacPatch3) :
    momentum vacMetric3 (vacK3 t) x = 0 := by
  funext j
  unfold momentum
  simp only [vacMetric3_invMetric, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, vacMetric3_covDerivMat, Fin.sum_univ_three,
    pderiv_vacK3 t hx, Pi.zero_apply]
  fin_cases j <;> simp [vacDKFormula]

theorem vacK3_vacuum (t : ℝ) {x : Vec 3} (hx : x ∈ vacPatch3) :
    einsteinMap vacMetric3 (vacK3 t) x = (0, 0) :=
  Prod.ext (vacK3_hamiltonian_zero t hx) (vacK3_momentum_zero t hx)

def kidConnApplyFlat (K : SMat 3) (dK : Fin 3 → SMat 3) (k : Fin 3) (W : KIDIdx 3 → ℝ) :
    KIDIdx 3 → ℝ :=
  let Nv : ℝ := W (Sum.inl ())
  let pv : Vec 3 := fun i => W (Sum.inr (Sum.inl i))
  let Yv : Vec 3 := fun i => W (Sum.inr (Sum.inr (Sum.inl i)))
  let Om : SMat 3 := fun i j => omegaEntry W i j
  let tau : ℝ := ∑ i : Fin 3, K i i
  let Ksq : ℝ := ∑ i : Fin 3, ∑ j : Fin 3, K i j * K i j
  let divK : Vec 3 := fun l => ∑ a : Fin 3, dK a a l
  let Xmat : SMat 3 := fun i j =>
    -Nv * (tau * K i j) +
    ∑ l : Fin 3, (Yv l * dK l i j + Om i l * K l j + Om j l * K l i)
  let trX : ℝ := ∑ i : Fin 3, Xmat i i
  let YdivK : ℝ := ∑ l : Fin 3, Yv l * divK l
  let phiScal : ℝ := (trX + Nv * Ksq - YdivK) / 2
  fun idx =>
    match idx with
    | Sum.inl () => pv k
    | Sum.inr (Sum.inl j) => -Xmat k j + (if k = j then phiScal else 0)
    | Sum.inr (Sum.inr (Sum.inl j)) => Om k j - Nv * K k j
    | Sum.inr (Sum.inr (Sum.inr ⟨(i, j), _⟩)) =>
        (-pv i * K j k + pv j * K i k) - Nv * (dK i j k - dK j i k)

def kidConnMatFlat (K : SMat 3) (dK : Fin 3 → SMat 3) (k : Fin 3) :
    Matrix (Fin 10) (Fin 10) ℝ :=
  fun r c => kidConnApplyFlat K dK k
    (Pi.single (M := fun _ : KIDIdx 3 => ℝ) (kidIdxEquiv3 c) (1 : ℝ)) (kidIdxEquiv3 r)

def kidConnApplyFlatDeriv (K K' : SMat 3) (_dK dK' : Fin 3 → SMat 3) (k : Fin 3)
    (W : KIDIdx 3 → ℝ) : KIDIdx 3 → ℝ :=
  let Nv : ℝ := W (Sum.inl ())
  let pv : Vec 3 := fun i => W (Sum.inr (Sum.inl i))
  let Yv : Vec 3 := fun i => W (Sum.inr (Sum.inr (Sum.inl i)))
  let Om : SMat 3 := fun i j => omegaEntry W i j
  let tau : ℝ := ∑ i : Fin 3, K i i
  let tau' : ℝ := ∑ i : Fin 3, K' i i
  let Ksq' : ℝ := ∑ i : Fin 3, ∑ j : Fin 3, (K' i j * K i j + K i j * K' i j)
  let divK' : Vec 3 := fun l => ∑ a : Fin 3, dK' a a l
  let Xmat' : SMat 3 := fun i j =>
    -Nv * (tau' * K i j + tau * K' i j) +
    ∑ l : Fin 3, (Yv l * dK' l i j + Om i l * K' l j + Om j l * K' l i)
  let trX' : ℝ := ∑ i : Fin 3, Xmat' i i
  let YdivK' : ℝ := ∑ l : Fin 3, Yv l * divK' l
  let phiScal' : ℝ := (trX' + Nv * Ksq' - YdivK') / 2
  fun idx =>
    match idx with
    | Sum.inl () => 0
    | Sum.inr (Sum.inl j) => -Xmat' k j + (if k = j then phiScal' else 0)
    | Sum.inr (Sum.inr (Sum.inl j)) => -Nv * K' k j
    | Sum.inr (Sum.inr (Sum.inr ⟨(i, j), _⟩)) =>
        (-pv i * K' j k + pv j * K' i k) - Nv * (dK' i j k - dK' j i k)

def kidConnMatFlatDeriv (K K' : SMat 3) (dK dK' : Fin 3 → SMat 3) (k : Fin 3) :
    Matrix (Fin 10) (Fin 10) ℝ :=
  fun r c => kidConnApplyFlatDeriv K K' dK dK' k
    (Pi.single (M := fun _ : KIDIdx 3 => ℝ) (kidIdxEquiv3 c) (1 : ℝ)) (kidIdxEquiv3 r)

lemma kidConnApply_vacMetric3_eq (K : Vec 3 → SMat 3) (y : Vec 3) (k : Fin 3) (W : KIDIdx 3 → ℝ) :
    kidConnApply vacMetric3 K y k W =
      kidConnApplyFlat (K y) (fun l i j => pderiv l (fun z => K z i j) y) k W := by
  funext idx
  unfold kidConnApply kidConnApplyFlat traceMat innerMat
  have hmat1 : ∀ a b : Fin 3, vacMetric3 y a b = if a = b then 1 else 0 := fun a b => by
    simp [vacMetric3, matOne, Matrix.one_apply]
  have hn2 : ((3 : ℕ) : ℝ) - 1 = 2 := by norm_num
  cases idx with
  | inl u => cases u; rfl
  | inr r1 =>
    cases r1 with
    | inl j =>
      simp only [vacMetric3_ricci, vacMetric3_christoffel, vacMetric3_invMetric,
        vacMetric3_covDerivMat, hmat1, hn2, zero_add, zero_mul, Finset.sum_const_zero, add_zero,
        ite_mul, one_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      by_cases hkj : k = j <;> simp [hkj]
    | inr r2 =>
      cases r2 with
      | inl j => simp [vacMetric3_christoffel]
      | inr q =>
        rcases q with ⟨⟨i, j⟩, _⟩
        simp [vacMetric3_riemann, vacMetric3_christoffel, vacMetric3_covDerivMat]

lemma kidConnMat3_vacMetric3_eq (K : Vec 3 → SMat 3) (y : Vec 3) (k : Fin 3) :
    kidConnMat3 vacMetric3 K y k =
      kidConnMatFlat (K y) (fun l i j => pderiv l (fun z => K z i j) y) k := by
  ext r c
  exact congrFun (kidConnApply_vacMetric3_eq K y k _) (kidIdxEquiv3 r)

lemma hasDerivAt_kidConnApplyFlat {K : ℝ → SMat 3} {K' : SMat 3}
    {dK : ℝ → Fin 3 → SMat 3} {dK' : Fin 3 → SMat 3} {τ₀ : ℝ}
    (hK : ∀ i j, HasDerivAt (fun τ => K τ i j) (K' i j) τ₀)
    (hdK : ∀ l i j, HasDerivAt (fun τ => dK τ l i j) (dK' l i j) τ₀)
    (k : Fin 3) (W : KIDIdx 3 → ℝ) (idx : KIDIdx 3) :
    HasDerivAt (fun τ => kidConnApplyFlat (K τ) (dK τ) k W idx)
      (kidConnApplyFlatDeriv (K τ₀) K' (dK τ₀) dK' k W idx) τ₀ := by
  unfold kidConnApplyFlat kidConnApplyFlatDeriv
  dsimp only
  cases idx with
  | inl u => exact hasDerivAt_const τ₀ _
  | inr r1 =>
    cases r1 with
    | inl j =>
      have htau : HasDerivAt (fun τ => ∑ i : Fin 3, K τ i i) (∑ i : Fin 3, K' i i) τ₀ :=
        HasDerivAt.fun_sum fun i _ => hK i i
      have hKsq : HasDerivAt (fun τ => ∑ i : Fin 3, ∑ a : Fin 3, K τ i a * K τ i a)
          (∑ i : Fin 3, ∑ a : Fin 3, (K' i a * K τ₀ i a + K τ₀ i a * K' i a)) τ₀ :=
        HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun a _ => (hK i a).mul (hK i a)
      have hdivK : ∀ l, HasDerivAt (fun τ => ∑ a : Fin 3, dK τ a a l) (∑ a : Fin 3, dK' a a l) τ₀ :=
        fun l => HasDerivAt.fun_sum fun a _ => hdK a a l
      have hX : ∀ a b, HasDerivAt (fun τ =>
          -(W (Sum.inl ())) * ((∑ i : Fin 3, K τ i i) * K τ a b) +
          ∑ l : Fin 3, (W (Sum.inr (Sum.inr (Sum.inl l))) * dK τ l a b +
            omegaEntry W a l * K τ l b + omegaEntry W b l * K τ l a))
          (-(W (Sum.inl ())) * ((∑ i : Fin 3, K' i i) * K τ₀ a b + (∑ i : Fin 3, K τ₀ i i) * K' a b) +
          ∑ l : Fin 3, (W (Sum.inr (Sum.inr (Sum.inl l))) * dK' l a b +
            omegaEntry W a l * K' l b + omegaEntry W b l * K' l a)) τ₀ := fun a b =>
        ((htau.mul (hK a b)).const_mul (-W (Sum.inl ()))).fun_add
          (HasDerivAt.fun_sum fun l _ =>
            (((hdK l a b).const_mul _).fun_add ((hK l b).const_mul _)).fun_add ((hK l a).const_mul _))
      have hphi : HasDerivAt (fun τ =>
          ((∑ a : Fin 3, (-(W (Sum.inl ())) * ((∑ i : Fin 3, K τ i i) * K τ a a) +
              ∑ l : Fin 3, (W (Sum.inr (Sum.inr (Sum.inl l))) * dK τ l a a +
                omegaEntry W a l * K τ l a + omegaEntry W a l * K τ l a))) +
            W (Sum.inl ()) * (∑ i : Fin 3, ∑ a : Fin 3, K τ i a * K τ i a) -
            ∑ l : Fin 3, W (Sum.inr (Sum.inr (Sum.inl l))) * (∑ a : Fin 3, dK τ a a l)) / 2)
          (((∑ a : Fin 3, (-(W (Sum.inl ())) * ((∑ i : Fin 3, K' i i) * K τ₀ a a + (∑ i : Fin 3, K τ₀ i i) * K' a a) +
              ∑ l : Fin 3, (W (Sum.inr (Sum.inr (Sum.inl l))) * dK' l a a +
                omegaEntry W a l * K' l a + omegaEntry W a l * K' l a))) +
            W (Sum.inl ()) * (∑ i : Fin 3, ∑ a : Fin 3, (K' i a * K τ₀ i a + K τ₀ i a * K' i a)) -
            ∑ l : Fin 3, W (Sum.inr (Sum.inr (Sum.inl l))) * (∑ a : Fin 3, dK' a a l)) / 2) τ₀ :=
        (((HasDerivAt.fun_sum fun a _ => hX a a).fun_add (hKsq.const_mul _)).fun_sub
          (HasDerivAt.fun_sum fun l _ => (hdivK l).const_mul _)).div_const 2
      by_cases hkj : k = j
      · simp only [hkj, ↓reduceIte]
        exact (hX j j).fun_neg.fun_add hphi
      · simp only [hkj, ↓reduceIte]
        simpa using (hX k j).fun_neg.fun_add (hasDerivAt_const τ₀ (0 : ℝ))
    | inr r2 =>
      cases r2 with
      | inl j =>
        simpa [sub_eq_add_neg, neg_mul] using
          (hasDerivAt_const τ₀ (omegaEntry W k j)).fun_sub ((hK k j).const_mul (W (Sum.inl ())))
      | inr q =>
        rcases q with ⟨⟨i, j⟩, _⟩
        exact (((hK j k).const_mul _).fun_add ((hK i k).const_mul _)).fun_sub
          (((hdK i j k).fun_sub (hdK j i k)).const_mul _)

lemma pderiv_kidConnMat3_vacMetric3 {K : Vec 3 → SMat 3} {y : Vec 3}
    (hK : Reg K y) (m k : Fin 3) {K' : SMat 3} {dK' : Fin 3 → SMat 3}
    (hK' : ∀ i j, pderiv m (fun z => K z i j) y = K' i j)
    (hdK' : ∀ l i j, pderiv m (fun z => pderiv l (fun w => K w i j) z) y = dK' l i j)
    (r c : Fin 10) :
    pderiv m (fun z => kidConnMat3 vacMetric3 K z k r c) y =
      kidConnMatFlatDeriv (K y) K' (fun l i j => pderiv l (fun w => K w i j) y) dK' k r c := by
  have hcd : DifferentiableAt ℝ (fun z => kidConnMat3 vacMetric3 K z k r c) y :=
    (kidConnMat_contDiffAt (vacMetric3_isMetric.atPt y) hK.atPt k (kidIdxEquiv3 r) (kidIdxEquiv3 c)).differentiableAt (by simp)
  refine pderiv_eq_of_hasDerivAt hcd ?_
  have hfun : (fun τ : ℝ => kidConnMat3 vacMetric3 K (y + τ • eVec m) k r c) =
      fun τ => kidConnMatFlat (K (y + τ • eVec m))
        (fun l i j => pderiv l (fun w => K w i j) (y + τ • eVec m)) k r c :=
    funext fun τ => congrFun (congrFun (kidConnMat3_vacMetric3_eq K (y + τ • eVec m) k) r) c
  rw [hfun]
  have h1 : ∀ i j, HasDerivAt (fun τ : ℝ => K (y + τ • eVec m) i j) (K' i j) 0 := fun i j => by
    rw [← hK' i j]
    exact hasDerivAt_pderiv_line (f := fun z => K z i j) (x := y) m
      ((contDiffAt_pi.mp (contDiffAt_pi.mp hK.atPt i) j).differentiableAt (by simp))
  have h2 : ∀ l i j, HasDerivAt (fun τ : ℝ => pderiv l (fun w => K w i j) (y + τ • eVec m)) (dK' l i j) 0 :=
    fun l i j => by
      rw [← hdK' l i j]
      exact hasDerivAt_pderiv_line (f := fun z => pderiv l (fun w => K w i j) z) (x := y) m
        ((pderiv_contDiffAt l (contDiffAt_pi.mp (contDiffAt_pi.mp hK.atPt i) j)).differentiableAt (by simp))
  have hres := hasDerivAt_kidConnApplyFlat h1 h2 k
    (Pi.single (M := fun _ : KIDIdx 3 => ℝ) (kidIdxEquiv3 c) (1 : ℝ)) (kidIdxEquiv3 r)
  simpa [kidConnMatFlat, kidConnMatFlatDeriv] using hres

def vacK_axis : SMat 3 :=
  ![ ![0, 0, 0], ![0, -2, 1], ![0, 1, -1 / 2] ]

def vacDK_axis (t s : ℝ) : Fin 3 → SMat 3 :=
  ![ 0,
     ![![0, 0, -s], ![0, 0, 0], ![-s, 0, 0]],
     ![![t, 1, 0], ![1, -t, 0], ![0, 0, -t]] ]

def vacDDK_axis (m : Fin 3) (t s : ℝ) : Fin 3 → SMat 3 :=
  ![ ![0, ![![0, 0, s ^ 2], ![0, 0, 0], ![s ^ 2, 0, 0]], 0],
     ![![![0, 0, s ^ 2], ![0, 0, 0], ![s ^ 2, 0, 0]],
       ![![0, 0, 0], ![0, 0, -s ^ 2], ![0, -s ^ 2, 0]], 0],
     ![0, 0, ![![0, 0, 0], ![0, 0, 0], ![0, 0, -(t ^ 2 + 1)]]] ] m

lemma xaxis_mem_vacPatch3 {u : ℝ} (hu : -1 < u) : (![u, 0, 0] : Vec 3) ∈ vacPatch3 := by
  simpa [vacPatch3] using hu

lemma vacA_xaxis {u : ℝ} (hu : -1 < u) : vacA ![u, 0, 0] = 1 + u := by
  unfold vacA
  have hpos : 0 ≤ 1 + u := by linarith
  simp [Real.sqrt_sq hpos]

lemma vacV_xaxis {u : ℝ} : vacV ![u, 0, 0] = 0 := by
  simp [vacV]

lemma vacW_xaxis {u : ℝ} (hu : -1 < u) : vacW ![u, 0, 0] = 1 := by
  unfold vacW
  rw [vacA_xaxis hu]
  have hne : 1 + u ≠ 0 := by linarith
  simp [hne]

lemma vacK3_xaxis (t : ℝ) {u : ℝ} (hu : -1 < u) :
    vacK3 t ![u, 0, 0] = vacK_axis := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [vacK3, vacK_axis, vacV_xaxis, vacW_xaxis hu]

lemma vacDK3_xaxis (t : ℝ) {u : ℝ} (hu : -1 < u) (l i j : Fin 3) :
    pderiv l (fun y => vacK3 t y i j) ![u, 0, 0] = vacDK_axis t (1 + u)⁻¹ l i j := by
  rw [pderiv_vacK3 t (xaxis_mem_vacPatch3 hu) l i j, vacV_xaxis, vacW_xaxis hu, vacA_xaxis hu]
  fin_cases l <;> fin_cases i <;> fin_cases j <;> simp [vacDKFormula, vacDK_axis]

lemma vacDDK3_xaxis (t : ℝ) {u : ℝ} (hu : -1 < u) (m l i j : Fin 3) :
    pderiv m (fun z => pderiv l (fun y => vacK3 t y i j) z) ![u, 0, 0] =
      vacDDK_axis m t (1 + u)⁻¹ l i j := by
  have hx := xaxis_mem_vacPatch3 hu
  have hev : (fun z => pderiv l (fun y => vacK3 t y i j) z) =ᶠ[𝓝 ![u, 0, 0]]
      fun z => vacDKFormula t (vacV z) (vacW z) (vacA z)⁻¹ (z 2) l i j := by
    filter_upwards [vacPatch3_isOpen.mem_nhds hx] with z hz
    exact pderiv_vacK3 t hz l i j
  rw [pderiv_congr m hev]
  have hv_d : DifferentiableAt ℝ vacV ![u, 0, 0] := (vacV_contDiffAt hx).differentiableAt (by simp)
  have hw_d : DifferentiableAt ℝ vacW ![u, 0, 0] := (vacW_contDiffAt hx).differentiableAt (by simp)
  have hs_d : DifferentiableAt ℝ (fun z => (vacA z)⁻¹) ![u, 0, 0] :=
    ((vacA_contDiffAt hx).inv (vacA_pos hx).ne').differentiableAt (by simp)
  have hz_d : DifferentiableAt ℝ (fun z : Vec 3 => z 2) ![u, 0, 0] :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) (2 : Fin 3)).differentiableAt
  have hv0 : vacV ![u, 0, 0] = 0 := vacV_xaxis
  have hw0 : vacW ![u, 0, 0] = 1 := vacW_xaxis hu
  have hs0 : (vacA ![u, 0, 0])⁻¹ = (1 + u)⁻¹ := by rw [vacA_xaxis hu]
  have hdv : ∀ a : Fin 3, pderiv a vacV ![u, 0, 0] = if a = 1 then -(1 + u)⁻¹ else 0 := fun a => by
    rw [pderiv_vacV hx a, hv0, hw0, hs0]; fin_cases a <;> simp
  have hdw : ∀ a : Fin 3, pderiv a vacW ![u, 0, 0] = 0 := fun a => by
    rw [pderiv_vacW hx a, hv0, hw0, hs0]; fin_cases a <;> simp
  have hds : ∀ a : Fin 3, pderiv a (fun z => (vacA z)⁻¹) ![u, 0, 0] =
      if a = 0 then -((1 + u)⁻¹) ^ 2 else 0 := fun a => by
    rw [pderiv_vacA_inv hx a, hv0, hw0, hs0]; fin_cases a <;> simp
  have hdz : ∀ a : Fin 3, pderiv a (fun z : Vec 3 => z 2) ![u, 0, 0] = if a = 2 then 1 else 0 :=
    fun a => pderiv_coord_3 a 2 ![u, 0, 0]
  have h_v2s : ∀ a : Fin 3, pderiv a (fun z => vacV z ^ 2 * (vacA z)⁻¹) ![u, 0, 0] = 0 := fun a => by
    have heq : (fun z => vacV z ^ 2 * (vacA z)⁻¹) = fun z => (vacV z * vacV z) * (vacA z)⁻¹ :=
      funext fun _ => by ring
    rw [heq, pderiv_mul a (hv_d.fun_mul hv_d) hs_d, pderiv_mul a hv_d hv_d, hv0]; ring
  have h_w2s : ∀ a : Fin 3, pderiv a (fun z => vacW z ^ 2 * (vacA z)⁻¹) ![u, 0, 0] =
      if a = 0 then -((1 + u) ^ 2)⁻¹ else 0 := fun a => by
    have heq : (fun z => vacW z ^ 2 * (vacA z)⁻¹) = fun z => (vacW z * vacW z) * (vacA z)⁻¹ :=
      funext fun _ => by ring
    rw [heq, pderiv_mul a (hw_d.fun_mul hw_d) hs_d, pderiv_mul a hw_d hw_d, hw0, hs0, hdw a, hds a]
    fin_cases a <;> simp
  have h_pvws : ∀ a : Fin 3, pderiv a (fun z => vacV z * vacW z * (vacA z)⁻¹) ![u, 0, 0] =
      if a = 1 then -((1 + u) ^ 2)⁻¹ else 0 := fun a => by
    rw [pderiv_mul a (hv_d.fun_mul hw_d) hs_d, pderiv_mul a hv_d hw_d,
      hv0, hw0, hs0, hdv a, hdw a, hds a]
    fin_cases a <;> simp [sq]
  have h_zz : ∀ a : Fin 3, pderiv a (fun z => -t - (t ^ 2 + 1) * z 2) ![u, 0, 0] =
      if a = 2 then -(t ^ 2 + 1) else 0 := fun a => by
    rw [pderiv_sub a (differentiableAt_const (-t)) (hz_d.const_mul (t ^ 2 + 1)),
      pderiv_const, pderiv_const_mul a (t ^ 2 + 1) hz_d, hdz a]
    fin_cases a <;> simp
  fin_cases l <;> fin_cases i <;> fin_cases j <;>
    (simp [vacDKFormula, pderiv_const, pderiv_neg, h_v2s, h_w2s, h_pvws, h_zz];
     fin_cases m <;> simp [vacDDK_axis])

def vacF_axis (t s : ℝ) (m k : Fin 3) : Matrix (Fin 10) (Fin 10) ℝ :=
  kidConnMatFlatDeriv vacK_axis (vacDK_axis t s m) (vacDK_axis t s) (vacDDK_axis m t s) k -
  kidConnMatFlatDeriv vacK_axis (vacDK_axis t s k) (vacDK_axis t s) (vacDDK_axis k t s) m +
  (kidConnMatFlat vacK_axis (vacDK_axis t s) k * kidConnMatFlat vacK_axis (vacDK_axis t s) m -
   kidConnMatFlat vacK_axis (vacDK_axis t s) m * kidConnMatFlat vacK_axis (vacDK_axis t s) k)

theorem kidCurvMat3_vacK3_xaxis (t : ℝ) {u : ℝ} (hu : -1 < u) (m k : Fin 3) :
    kidCurvMat3 vacMetric3 (vacK3 t) ![u, 0, 0] m k = vacF_axis t (1 + u)⁻¹ m k := by
  have hx := xaxis_mem_vacPatch3 hu
  have hKreg : Reg (vacK3 t) ![u, 0, 0] := by
    filter_upwards [vacPatch3_isOpen.mem_nhds hx] with z hz
    exact vacK3_contDiffAt_patch t hz
  have hM : ∀ a : Fin 3,
      kidConnMat3 vacMetric3 (vacK3 t) ![u, 0, 0] a =
        kidConnMatFlat vacK_axis (vacDK_axis t (1 + u)⁻¹) a := fun a => by
    rw [kidConnMat3_vacMetric3_eq, vacK3_xaxis t hu]
    congr 1; funext l i j; exact vacDK3_xaxis t hu l i j
  have hdM : ∀ a b : Fin 3, ∀ r c : Fin 10,
      pderiv a (fun z => kidConnMat3 vacMetric3 (vacK3 t) z b r c) ![u, 0, 0] =
        kidConnMatFlatDeriv vacK_axis (vacDK_axis t (1 + u)⁻¹ a)
          (vacDK_axis t (1 + u)⁻¹) (vacDDK_axis a t (1 + u)⁻¹) b r c := fun a b r c => by
    have h1 := pderiv_kidConnMat3_vacMetric3 hKreg a b
      (K' := vacDK_axis t (1 + u)⁻¹ a)
      (dK' := vacDDK_axis a t (1 + u)⁻¹)
      (fun i j => vacDK3_xaxis t hu a i j)
      (fun l i j => vacDDK3_xaxis t hu a l i j) r c
    rw [h1, vacK3_xaxis t hu]
    have hdk_eq : (fun l i j => pderiv l (fun w => vacK3 t w i j) ![u, 0, 0]) =
        vacDK_axis t (1 + u)⁻¹ := by
      funext l i j; exact vacDK3_xaxis t hu l i j
    rw [hdk_eq]
  ext r c
  unfold kidCurvMat3 kidCurvMat vacF_axis
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply]
  have hpd1 : pderiv m (fun y => kidConnMat vacMetric3 (vacK3 t) y k (kidIdxEquiv3 r) (kidIdxEquiv3 c)) ![u, 0, 0] =
      kidConnMatFlatDeriv vacK_axis (vacDK_axis t (1 + u)⁻¹ m)
        (vacDK_axis t (1 + u)⁻¹) (vacDDK_axis m t (1 + u)⁻¹) k r c := hdM m k r c
  have hpd2 : pderiv k (fun y => kidConnMat vacMetric3 (vacK3 t) y m (kidIdxEquiv3 r) (kidIdxEquiv3 c)) ![u, 0, 0] =
      kidConnMatFlatDeriv vacK_axis (vacDK_axis t (1 + u)⁻¹ k)
        (vacDK_axis t (1 + u)⁻¹) (vacDDK_axis k t (1 + u)⁻¹) m r c := hdM k m r c
  have hmul1 : ∑ s : KIDIdx 3,
      kidConnMat vacMetric3 (vacK3 t) ![u, 0, 0] k (kidIdxEquiv3 r) s *
        kidConnMat vacMetric3 (vacK3 t) ![u, 0, 0] m s (kidIdxEquiv3 c) =
      ∑ s : Fin 10,
        kidConnMatFlat vacK_axis (vacDK_axis t (1 + u)⁻¹) k r s *
          kidConnMatFlat vacK_axis (vacDK_axis t (1 + u)⁻¹) m s c := by
    rw [← Equiv.sum_comp kidIdxEquiv3]
    exact Finset.sum_congr rfl fun s _ => by
      rw [← congrFun (congrFun (hM k) r) s, ← congrFun (congrFun (hM m) s) c]; rfl
  have hmul2 : ∑ s : KIDIdx 3,
      kidConnMat vacMetric3 (vacK3 t) ![u, 0, 0] m (kidIdxEquiv3 r) s *
        kidConnMat vacMetric3 (vacK3 t) ![u, 0, 0] k s (kidIdxEquiv3 c) =
      ∑ s : Fin 10,
        kidConnMatFlat vacK_axis (vacDK_axis t (1 + u)⁻¹) m r s *
          kidConnMatFlat vacK_axis (vacDK_axis t (1 + u)⁻¹) k s c := by
    rw [← Equiv.sum_comp kidIdxEquiv3]
    exact Finset.sum_congr rfl fun s _ => by
      rw [← congrFun (congrFun (hM m) r) s, ← congrFun (congrFun (hM k) s) c]; rfl
  rw [hpd1, hpd2, hmul1, hmul2]

private lemma mat_eq_of_apply_eq {A : Matrix (Fin 10) (Fin 10) ℝ}
    {F : (KIDIdx 3 → ℝ) → KIDIdx 3 → ℝ}
    (h : ∀ W r, F W (kidIdxEquiv3 r) = (A *ᵥ fun c => W (kidIdxEquiv3 c)) r) :
    (fun r c => F (Pi.single (M := fun _ : KIDIdx 3 => ℝ) (kidIdxEquiv3 c) (1 : ℝ)) (kidIdxEquiv3 r)) = A := by
  ext r c
  rw [h]
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

private lemma mat_eq_of_mulVec {m n : ℕ} {A B : Matrix (Fin m) (Fin n) ℝ}
    (h : ∀ (v : Fin n → ℝ) (r : Fin m), (A *ᵥ v) r = (B *ᵥ v) r) : A = B := by
  ext r c
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using h (Pi.single c 1) r

private lemma row_eq_of_mulVec {A : Matrix (Fin 10) (Fin 10) ℝ} {r : Fin 10} {w : Fin 10 → ℝ}
    (h : ∀ v : Fin 10 → ℝ, (A *ᵥ v) r = dotProduct w v) (c : Fin 10) : A r c = w c := by
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using h (Pi.single c 1)

private def vacM0_axis (t s : ℝ) : Matrix (Fin 10) (Fin 10) ℝ :=
  ![ ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, -t, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, -1, 2, -1, 0],
     ![0, 0, 0, 0, 0, s, 0, -1, 1 / 2, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![t, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![1 + s, 0, 0, 0, 0, 0, 0, 0, 0, 0] ]

private def vacM1_axis (t _s : ℝ) : Matrix (Fin 10) (Fin 10) ℝ :=
  ![ ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, -1, 2, -1, 0],
     ![5, 0, 0, 0, 0, 0, t, 0, 0, -2],
     ![-5 / 2, 0, 0, 0, 0, 0, 0, 0, 0, -3 / 2],
     ![0, 0, 0, 0, 0, 0, 0, -1, 0, 0],
     ![2, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![-1, 0, 0, 0, 0, 0, 0, 0, 0, 1],
     ![0, 2, 0, 0, 0, 0, 0, 0, 0, 0],
     ![1, -1, 0, 0, 0, 0, 0, 0, 0, 0],
     ![-t, 0, -1, -2, 0, 0, 0, 0, 0, 0] ]

private def vacM2_axis (t s : ℝ) : Matrix (Fin 10) (Fin 10) ℝ :=
  ![ ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, s, 0, -1, 1 / 2, 0],
     ![-5 / 2, 0, 0, 0, 0, 0, 0, 0, 0, -3 / 2],
     ![5 / 4, 0, 0, 0, 0, 0, t, 0, 0, 2],
     ![0, 0, 0, 0, 0, 0, 0, 0, -1, 0],
     ![-1, 0, 0, 0, 0, 0, 0, 0, 0, -1],
     ![1 / 2, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![-s, -1, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 1 / 2, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 1 / 2, 1, 0, 0, 0, 0, 0, 0] ]

private def vacDM02_axis (s : ℝ) : Matrix (Fin 10) (Fin 10) ℝ :=
  ![ ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, -s ^ 2, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![s ^ 2, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0] ]

private def vacDM10_axis (s : ℝ) : Matrix (Fin 10) (Fin 10) ℝ :=
  ![ ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 2 * s, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, s],
     ![5 / 2 * s, 0, 0, 0, -s ^ 2, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![s, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![-s ^ 2, s, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, s, 0, 0, 0, 0, 0, 0, 0] ]

private def vacDM12_axis (s : ℝ) : Matrix (Fin 10) (Fin 10) ℝ :=
  ![ ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![5 / 2 * s, 0, 0, 0, -s ^ 2, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, s ^ 2, 0, -s, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, -2 * s, 0],
     ![s, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, -s, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, -s, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0] ]

private def vacDM20_axis (t : ℝ) : Matrix (Fin 10) (Fin 10) ℝ :=
  ![ ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![-5 / 2 * t, 0, 0, 0, 0, 0, 0, -2, 0, 0],
     ![-5 / 2, 0, 0, 0, 0, 0, 0, 2 * t, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 2 * t, 1],
     ![-t, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![-1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, -1, t, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, t, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0] ]

private def vacDM21_axis (t : ℝ) : Matrix (Fin 10) (Fin 10) ℝ :=
  ![ ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![-5 / 2, 0, 0, 0, 0, 0, 0, 2 * t, 0, 0],
     ![9 / 2 * t, 0, 0, 0, 0, 0, 0, 2, 0, 0],
     ![-t, 0, 0, 0, 0, 0, 0, 0, 1, 0],
     ![-1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![t, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![0, t, 1, 0, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
     ![0, 0, 0, -t, 0, 0, 0, 0, 0, 0] ]

private lemma sum_fin10 (f : Fin 10 → ℝ) :
    ∑ i : Fin 10, f i =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
  simp [Fin.sum_univ_succ]
  ring

private lemma sum_fin6 (f : Fin 6 → ℝ) :
    ∑ i : Fin 6, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := by
  simp [Fin.sum_univ_succ]
  ring

private lemma v10_0 {α} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : α) : ![a0,a1,a2,a3,a4,a5,a6,a7,a8,a9] 0 = a0 := rfl
private lemma v10_1 {α} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : α) : ![a0,a1,a2,a3,a4,a5,a6,a7,a8,a9] 1 = a1 := rfl
private lemma v10_2 {α} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : α) : ![a0,a1,a2,a3,a4,a5,a6,a7,a8,a9] 2 = a2 := rfl
private lemma v10_3 {α} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : α) : ![a0,a1,a2,a3,a4,a5,a6,a7,a8,a9] 3 = a3 := rfl
private lemma v10_4 {α} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : α) : ![a0,a1,a2,a3,a4,a5,a6,a7,a8,a9] 4 = a4 := rfl
private lemma v10_5 {α} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : α) : ![a0,a1,a2,a3,a4,a5,a6,a7,a8,a9] 5 = a5 := rfl
private lemma v10_6 {α} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : α) : ![a0,a1,a2,a3,a4,a5,a6,a7,a8,a9] 6 = a6 := rfl
private lemma v10_7 {α} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : α) : ![a0,a1,a2,a3,a4,a5,a6,a7,a8,a9] 7 = a7 := rfl
private lemma v10_8 {α} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : α) : ![a0,a1,a2,a3,a4,a5,a6,a7,a8,a9] 8 = a8 := rfl
private lemma v10_9 {α} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : α) : ![a0,a1,a2,a3,a4,a5,a6,a7,a8,a9] 9 = a9 := rfl

private lemma v6_0 {α} (a0 a1 a2 a3 a4 a5 : α) : ![a0,a1,a2,a3,a4,a5] 0 = a0 := rfl
private lemma v6_1 {α} (a0 a1 a2 a3 a4 a5 : α) : ![a0,a1,a2,a3,a4,a5] 1 = a1 := rfl
private lemma v6_2 {α} (a0 a1 a2 a3 a4 a5 : α) : ![a0,a1,a2,a3,a4,a5] 2 = a2 := rfl
private lemma v6_3 {α} (a0 a1 a2 a3 a4 a5 : α) : ![a0,a1,a2,a3,a4,a5] 3 = a3 := rfl
private lemma v6_4 {α} (a0 a1 a2 a3 a4 a5 : α) : ![a0,a1,a2,a3,a4,a5] 4 = a4 := rfl
private lemma v6_5 {α} (a0 a1 a2 a3 a4 a5 : α) : ![a0,a1,a2,a3,a4,a5] 5 = a5 := rfl

private lemma v4_0 {α} (a0 a1 a2 a3 : α) : ![a0, a1, a2, a3] 0 = a0 := rfl
private lemma v4_1 {α} (a0 a1 a2 a3 : α) : ![a0, a1, a2, a3] 1 = a1 := rfl
private lemma v4_2 {α} (a0 a1 a2 a3 : α) : ![a0, a1, a2, a3] 2 = a2 := rfl
private lemma v4_3 {α} (a0 a1 a2 a3 : α) : ![a0, a1, a2, a3] 3 = a3 := rfl

private lemma v3_0 {α} (a0 a1 a2 : α) : ![a0, a1, a2] 0 = a0 := rfl
private lemma v3_1 {α} (a0 a1 a2 : α) : ![a0, a1, a2] 1 = a1 := rfl
private lemma v3_2 {α} (a0 a1 a2 : α) : ![a0, a1, a2] 2 = a2 := rfl

private lemma vec10_dot (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : ℝ) (v : Fin 10 → ℝ) :
    dotProduct ![a0, a1, a2, a3, a4, a5, a6, a7, a8, a9] v =
      a0 * v 0 + a1 * v 1 + a2 * v 2 + a3 * v 3 + a4 * v 4 +
      a5 * v 5 + a6 * v 6 + a7 * v 7 + a8 * v 8 + a9 * v 9 := by
  unfold dotProduct
  rw [sum_fin10]
  rfl

private lemma vec6_dot (a0 a1 a2 a3 a4 a5 : ℝ) (v : Fin 6 → ℝ) :
    dotProduct ![a0, a1, a2, a3, a4, a5] v =
      a0 * v 0 + a1 * v 1 + a2 * v 2 + a3 * v 3 + a4 * v 4 + a5 * v 5 := by
  unfold dotProduct
  rw [sum_fin6]
  rfl

private lemma vec10_mulVec (r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 : Fin 10 → ℝ) (v : Fin 10 → ℝ) :
    (![r0, r1, r2, r3, r4, r5, r6, r7, r8, r9] : Matrix (Fin 10) (Fin 10) ℝ) *ᵥ v =
      ![dotProduct r0 v, dotProduct r1 v, dotProduct r2 v, dotProduct r3 v, dotProduct r4 v,
        dotProduct r5 v, dotProduct r6 v, dotProduct r7 v, dotProduct r8 v, dotProduct r9 v] := by
  ext i; fin_cases i <;> rfl

private lemma vec10x6_mulVec (r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 : Fin 6 → ℝ) (v : Fin 6 → ℝ) :
    (![r0, r1, r2, r3, r4, r5, r6, r7, r8, r9] : Matrix (Fin 10) (Fin 6) ℝ) *ᵥ v =
      ![dotProduct r0 v, dotProduct r1 v, dotProduct r2 v, dotProduct r3 v, dotProduct r4 v,
        dotProduct r5 v, dotProduct r6 v, dotProduct r7 v, dotProduct r8 v, dotProduct r9 v] := by
  ext i; fin_cases i <;> rfl

private lemma vec6_mulVec (r0 r1 r2 r3 r4 r5 : Fin 10 → ℝ) (v : Fin 10 → ℝ) :
    (![r0, r1, r2, r3, r4, r5] : Matrix (Fin 6) (Fin 10) ℝ) *ᵥ v =
      ![dotProduct r0 v, dotProduct r1 v, dotProduct r2 v,
        dotProduct r3 v, dotProduct r4 v, dotProduct r5 v] := by
  ext i; fin_cases i <;> rfl

private lemma vec10_eq {α : Type*} {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : α}
    (h0 : a0 = b0) (h1 : a1 = b1) (h2 : a2 = b2) (h3 : a3 = b3) (h4 : a4 = b4)
    (h5 : a5 = b5) (h6 : a6 = b6) (h7 : a7 = b7) (h8 : a8 = b8) (h9 : a9 = b9) :
    (![a0, a1, a2, a3, a4, a5, a6, a7, a8, a9] : Fin 10 → α) =
      ![b0, b1, b2, b3, b4, b5, b6, b7, b8, b9] := by
  subst h0 h1 h2 h3 h4 h5 h6 h7 h8 h9; rfl

private lemma vec6_eq {α : Type*} {a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 : α}
    (h0 : a0 = b0) (h1 : a1 = b1) (h2 : a2 = b2) (h3 : a3 = b3) (h4 : a4 = b4) (h5 : a5 = b5) :
    (![a0, a1, a2, a3, a4, a5] : Fin 6 → α) = ![b0, b1, b2, b3, b4, b5] := by
  subst h0 h1 h2 h3 h4 h5; rfl

private lemma fin3_forall {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) :
    ∀ r : Fin 3, P r := by
  intro r; fin_cases r
  · exact h0
  · exact h1
  · exact h2

private lemma fin4_forall {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ r : Fin 4, P r := by
  intro r; fin_cases r
  · exact h0
  · exact h1
  · exact h2
  · exact h3

private lemma fin10_forall {P : Fin 10 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4)
    (h5 : P 5) (h6 : P 6) (h7 : P 7) (h8 : P 8) (h9 : P 9) : ∀ r : Fin 10, P r := by
  intro r; fin_cases r
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9

private lemma vacM0_axis_mulVec (t s : ℝ) (v : Fin 10 → ℝ) :
    vacM0_axis t s *ᵥ v =
      ![v 1, -t * v 6, -v 6 + 2 * v 7 - v 8, s * v 5 - v 7 + (1 / 2) * v 8,
        0, v 7, v 8, 0, t * v 0, (1 + s) * v 0] := by
  unfold vacM0_axis; rw [vec10_mulVec]; simp only [vec10_dot]
  exact vec10_eq (by ring) (by ring) (by ring) (by ring) (by ring)
    (by ring) (by ring) (by ring) (by ring) (by ring)

private lemma vacM1_axis_mulVec (t s : ℝ) (v : Fin 10 → ℝ) :
    vacM1_axis t s *ᵥ v =
      ![v 2, -v 6 + 2 * v 7 - v 8, 5 * v 0 + t * v 6 - 2 * v 9,
        (-5 / 2) * v 0 - (3 / 2) * v 9, -v 7, 2 * v 0, -v 0 + v 9,
        2 * v 1, v 0 - v 1, -t * v 0 - v 2 - 2 * v 3] := by
  unfold vacM1_axis; rw [vec10_mulVec]; simp only [vec10_dot]
  exact vec10_eq (by ring) (by ring) (by ring) (by ring) (by ring)
    (by ring) (by ring) (by ring) (by ring) (by ring)

private lemma vacM2_axis_mulVec (t s : ℝ) (v : Fin 10 → ℝ) :
    vacM2_axis t s *ᵥ v =
      ![v 3, s * v 5 - v 7 + (1 / 2) * v 8, (-5 / 2) * v 0 - (3 / 2) * v 9,
        (5 / 4) * v 0 + t * v 6 + 2 * v 9, -v 8, -v 0 - v 9,
        (1 / 2) * v 0, -s * v 0 - v 1, (1 / 2) * v 1, (1 / 2) * v 2 + v 3] := by
  unfold vacM2_axis; rw [vec10_mulVec]; simp only [vec10_dot]
  exact vec10_eq (by ring) (by ring) (by ring) (by ring) (by ring)
    (by ring) (by ring) (by ring) (by ring) (by ring)

private lemma vacDM02_axis_mulVec (s : ℝ) (v : Fin 10 → ℝ) :
    vacDM02_axis s *ᵥ v = ![0, -s ^ 2 * v 5, 0, 0, 0, 0, 0, s ^ 2 * v 0, 0, 0] := by
  unfold vacDM02_axis; rw [vec10_mulVec]; simp only [vec10_dot]
  exact vec10_eq (by ring) (by ring) (by ring) (by ring) (by ring)
    (by ring) (by ring) (by ring) (by ring) (by ring)

private lemma vacDM10_axis_mulVec (s : ℝ) (v : Fin 10 → ℝ) :
    vacDM10_axis s *ᵥ v =
      ![0, 2 * s * v 8, s * v 9, 5 / 2 * s * v 0 - s ^ 2 * v 4,
        0, 0, s * v 0, 0, -s ^ 2 * v 0 + s * v 1, s * v 2] := by
  unfold vacDM10_axis; rw [vec10_mulVec]; simp only [vec10_dot]
  exact vec10_eq (by ring) (by ring) (by ring) (by ring) (by ring)
    (by ring) (by ring) (by ring) (by ring) (by ring)

private lemma vacDM12_axis_mulVec (s : ℝ) (v : Fin 10 → ℝ) :
    vacDM12_axis s *ᵥ v =
      ![0, 5 / 2 * s * v 0 - s ^ 2 * v 4, s ^ 2 * v 5 - s * v 7, -2 * s * v 8,
        s * v 0, 0, 0, -s * v 2, -s * v 3, 0] := by
  unfold vacDM12_axis; rw [vec10_mulVec]; simp only [vec10_dot]
  exact vec10_eq (by ring) (by ring) (by ring) (by ring) (by ring)
    (by ring) (by ring) (by ring) (by ring) (by ring)

private lemma vacDM20_axis_mulVec (t : ℝ) (v : Fin 10 → ℝ) :
    vacDM20_axis t *ᵥ v =
      ![0, -5 / 2 * t * v 0 - 2 * v 7, -5 / 2 * v 0 + 2 * t * v 7, 2 * t * v 8 + v 9,
        -t * v 0, -v 0, 0, -v 1 + t * v 2, t * v 3, v 3] := by
  unfold vacDM20_axis; rw [vec10_mulVec]; simp only [vec10_dot]
  exact vec10_eq (by ring) (by ring) (by ring) (by ring) (by ring)
    (by ring) (by ring) (by ring) (by ring) (by ring)

private lemma vacDM21_axis_mulVec (t : ℝ) (v : Fin 10 → ℝ) :
    vacDM21_axis t *ᵥ v =
      ![0, -5 / 2 * v 0 + 2 * t * v 7, 9 / 2 * t * v 0 + 2 * v 7, -t * v 0 + v 8,
        -v 0, t * v 0, 0, t * v 1 + v 2, v 3, -t * v 3] := by
  unfold vacDM21_axis; rw [vec10_mulVec]; simp only [vec10_dot]
  exact vec10_eq (by ring) (by ring) (by ring) (by ring) (by ring)
    (by ring) (by ring) (by ring) (by ring) (by ring)

private lemma kidConnMatFlat_vacM0 (t s : ℝ) :
    kidConnMatFlat vacK_axis (vacDK_axis t s) 0 = vacM0_axis t s :=
  mat_eq_of_apply_eq fun W => by
    rw [vacM0_axis_mulVec]
    refine fin10_forall ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals
      simp only [v10_0, v10_1, v10_2, v10_3, v10_4, v10_5, v10_6, v10_7, v10_8, v10_9]
      simp [kidConnApplyFlat, kidIdxEquiv3, kidIdxOfFin10, omegaEntry,
        vacK_axis, vacDK_axis, Fin.sum_univ_three]
    all_goals ring

private lemma kidConnMatFlat_vacM1 (t s : ℝ) :
    kidConnMatFlat vacK_axis (vacDK_axis t s) 1 = vacM1_axis t s :=
  mat_eq_of_apply_eq fun W => by
    rw [vacM1_axis_mulVec]
    refine fin10_forall ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals
      simp only [v10_0, v10_1, v10_2, v10_3, v10_4, v10_5, v10_6, v10_7, v10_8, v10_9]
      simp [kidConnApplyFlat, kidIdxEquiv3, kidIdxOfFin10, omegaEntry,
        vacK_axis, vacDK_axis, Fin.sum_univ_three]
    all_goals ring

private lemma kidConnMatFlat_vacM2 (t s : ℝ) :
    kidConnMatFlat vacK_axis (vacDK_axis t s) 2 = vacM2_axis t s :=
  mat_eq_of_apply_eq fun W => by
    rw [vacM2_axis_mulVec]
    refine fin10_forall ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals
      simp only [v10_0, v10_1, v10_2, v10_3, v10_4, v10_5, v10_6, v10_7, v10_8, v10_9]
      simp [kidConnApplyFlat, kidIdxEquiv3, kidIdxOfFin10, omegaEntry,
        vacK_axis, vacDK_axis, Fin.sum_univ_three]
    all_goals ring

private lemma kidConnMatFlatDeriv_vacDM01 (t s : ℝ) :
    kidConnMatFlatDeriv vacK_axis (vacDK_axis t s 0) (vacDK_axis t s) (vacDDK_axis 0 t s) 1 = 0 :=
  mat_eq_of_apply_eq fun W => by
    refine fin10_forall ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp [kidConnApplyFlatDeriv, kidIdxEquiv3, kidIdxOfFin10, omegaEntry,
        vacK_axis, vacDK_axis, vacDDK_axis, Fin.sum_univ_three]

private lemma kidConnMatFlatDeriv_vacDM02 (t s : ℝ) :
    kidConnMatFlatDeriv vacK_axis (vacDK_axis t s 0) (vacDK_axis t s) (vacDDK_axis 0 t s) 2 =
      vacDM02_axis s :=
  mat_eq_of_apply_eq fun W => by
    rw [vacDM02_axis_mulVec]
    refine fin10_forall ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals
      simp only [v10_0, v10_1, v10_2, v10_3, v10_4, v10_5, v10_6, v10_7, v10_8, v10_9]
      simp [kidConnApplyFlatDeriv, kidIdxEquiv3, kidIdxOfFin10, omegaEntry,
        vacK_axis, vacDK_axis, vacDDK_axis, Fin.sum_univ_three]
    all_goals ring

private lemma kidConnMatFlatDeriv_vacDM10 (t s : ℝ) :
    kidConnMatFlatDeriv vacK_axis (vacDK_axis t s 1) (vacDK_axis t s) (vacDDK_axis 1 t s) 0 =
      vacDM10_axis s :=
  mat_eq_of_apply_eq fun W => by
    rw [vacDM10_axis_mulVec]
    refine fin10_forall ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals
      simp only [v10_0, v10_1, v10_2, v10_3, v10_4, v10_5, v10_6, v10_7, v10_8, v10_9]
      simp [kidConnApplyFlatDeriv, kidIdxEquiv3, kidIdxOfFin10, omegaEntry,
        vacK_axis, vacDK_axis, vacDDK_axis, Fin.sum_univ_three]
    all_goals ring

private lemma kidConnMatFlatDeriv_vacDM12 (t s : ℝ) :
    kidConnMatFlatDeriv vacK_axis (vacDK_axis t s 1) (vacDK_axis t s) (vacDDK_axis 1 t s) 2 =
      vacDM12_axis s :=
  mat_eq_of_apply_eq fun W => by
    rw [vacDM12_axis_mulVec]
    refine fin10_forall ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals
      simp only [v10_0, v10_1, v10_2, v10_3, v10_4, v10_5, v10_6, v10_7, v10_8, v10_9]
      simp [kidConnApplyFlatDeriv, kidIdxEquiv3, kidIdxOfFin10, omegaEntry,
        vacK_axis, vacDK_axis, vacDDK_axis, Fin.sum_univ_three]
    all_goals ring

private lemma kidConnMatFlatDeriv_vacDM20 (t s : ℝ) :
    kidConnMatFlatDeriv vacK_axis (vacDK_axis t s 2) (vacDK_axis t s) (vacDDK_axis 2 t s) 0 =
      vacDM20_axis t :=
  mat_eq_of_apply_eq fun W => by
    rw [vacDM20_axis_mulVec]
    refine fin10_forall ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals
      simp only [v10_0, v10_1, v10_2, v10_3, v10_4, v10_5, v10_6, v10_7, v10_8, v10_9]
      simp [kidConnApplyFlatDeriv, kidIdxEquiv3, kidIdxOfFin10, omegaEntry,
        vacK_axis, vacDK_axis, vacDDK_axis, Fin.sum_univ_three]
    all_goals ring

private lemma kidConnMatFlatDeriv_vacDM21 (t s : ℝ) :
    kidConnMatFlatDeriv vacK_axis (vacDK_axis t s 2) (vacDK_axis t s) (vacDDK_axis 2 t s) 1 =
      vacDM21_axis t :=
  mat_eq_of_apply_eq fun W => by
    rw [vacDM21_axis_mulVec]
    refine fin10_forall ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals
      simp only [v10_0, v10_1, v10_2, v10_3, v10_4, v10_5, v10_6, v10_7, v10_8, v10_9]
      simp [kidConnApplyFlatDeriv, kidIdxEquiv3, kidIdxOfFin10, omegaEntry,
        vacK_axis, vacDK_axis, vacDDK_axis, Fin.sum_univ_three]
    all_goals ring

private lemma vacF_axis_01_eq (t s : ℝ) :
    vacF_axis t s 0 1 =
      -vacDM10_axis s + (vacM1_axis t s * vacM0_axis t s - vacM0_axis t s * vacM1_axis t s) := by
  unfold vacF_axis
  rw [kidConnMatFlatDeriv_vacDM01, kidConnMatFlatDeriv_vacDM10,
    kidConnMatFlat_vacM0, kidConnMatFlat_vacM1, zero_sub]

private lemma vacF_axis_02_eq (t s : ℝ) :
    vacF_axis t s 0 2 =
      vacDM02_axis s - vacDM20_axis t +
        (vacM2_axis t s * vacM0_axis t s - vacM0_axis t s * vacM2_axis t s) := by
  unfold vacF_axis
  rw [kidConnMatFlatDeriv_vacDM02, kidConnMatFlatDeriv_vacDM20,
    kidConnMatFlat_vacM0, kidConnMatFlat_vacM2]

private lemma vacF_axis_12_eq (t s : ℝ) :
    vacF_axis t s 1 2 =
      vacDM12_axis s - vacDM21_axis t +
        (vacM2_axis t s * vacM1_axis t s - vacM1_axis t s * vacM2_axis t s) := by
  unfold vacF_axis
  rw [kidConnMatFlatDeriv_vacDM12, kidConnMatFlatDeriv_vacDM21,
    kidConnMatFlat_vacM1, kidConnMatFlat_vacM2]

def vacMinorAtZeroMat (t : ℝ) : Matrix (Fin 10) (Fin 10) ℝ :=
  ![ ![-2 * t, 0, 0, 0, 0, 0, 0, 0, -3, t],
     ![-4, 0, 0, 0, 0, 0, 0, 0, t, 0],
     ![-8, 0, 0, 0, 1, 0, 0, 0, 0, 0],
     ![0, -t, -3, 0, 0, -2, 1, 0, 0, 0],
     ![7 / 2 * t, 0, 0, 0, 0, -1, 0, 3, 0, 0],
     ![0, 0, 0, -3, 0, 1, -1 / 2, 0, 0, 0],
     ![2 + t ^ 2, -4, 0, 0, 0, 0, 0, 0, 0, 1],
     ![6, -8, 0, 0, -2, 0, 0, 0, 0, 0],
     ![0, 0, 2, 0, 0, 2, 3 + t ^ 2, -8, 4, 0],
     ![0, 7 / 2 * t, 0, 0, 0, 2, 0, -2, 0, 0] ]

private def vacF01_row2 (t s : ℝ) : Fin 10 → ℝ := ![-2 - 2 * s, 0, 0, 0, 0, 0, 0, 0, t, 1 - s]
private def vacF01_row3 (_t s : ℝ) : Fin 10 → ℝ := ![-2 - 6 * s, 0, 0, 0, s ^ 2, 0, 0, 0, 0, 0]
private def vacF01_row9 (t s : ℝ) : Fin 10 → ℝ := ![0, -t, -1 - 2 * s, 0, 0, -2 * s, 1, 0, 0, 0]
private def vacF02_row1 (t s : ℝ) : Fin 10 → ℝ := ![7 / 2 * t, 0, 0, 0, 0, -s ^ 2, 0, 2 + s, 0, 0]

private lemma vacF_axis_01_row1 (t s : ℝ) (c : Fin 10) :
    vacF_axis t s 0 1 1 c = (![-2 * t, 0, 0, 0, 0, 0, 0, 0, -1 - 2 * s, t] : Fin 10 → ℝ) c :=
  row_eq_of_mulVec (fun v => by
    rw [vacF_axis_01_eq]
    simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec,
      vacDM10_axis_mulVec, vacM0_axis_mulVec, vacM1_axis_mulVec, Pi.add_apply, Pi.sub_apply,
      Pi.neg_apply, vec10_dot, v10_0, v10_1, v10_2, v10_3, v10_5, v10_6, v10_7, v10_8, v10_9]
    ring) c

private lemma vacF_axis_01_row2 (t s : ℝ) (c : Fin 10) :
    vacF_axis t s 0 1 2 c = vacF01_row2 t s c :=
  row_eq_of_mulVec (fun v => by
    rw [vacF_axis_01_eq]
    simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec,
      vacDM10_axis_mulVec, vacM0_axis_mulVec, vacM1_axis_mulVec, vacF01_row2, Pi.add_apply,
      Pi.sub_apply, Pi.neg_apply, vec10_dot, v10_0, v10_1, v10_2, v10_3, v10_5, v10_6,
      v10_7, v10_8, v10_9]
    ring) c

private lemma vacF_axis_01_row3 (t s : ℝ) (c : Fin 10) :
    vacF_axis t s 0 1 3 c = vacF01_row3 t s c :=
  row_eq_of_mulVec (fun v => by
    rw [vacF_axis_01_eq]
    simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec,
      vacDM10_axis_mulVec, vacM0_axis_mulVec, vacM1_axis_mulVec, vacF01_row3, Pi.add_apply,
      Pi.sub_apply, Pi.neg_apply, vec10_dot, v10_0, v10_1, v10_2, v10_3, v10_5, v10_6,
      v10_7, v10_8, v10_9]
    ring) c

private lemma vacF_axis_01_row9 (t s : ℝ) (c : Fin 10) :
    vacF_axis t s 0 1 9 c = vacF01_row9 t s c :=
  row_eq_of_mulVec (fun v => by
    rw [vacF_axis_01_eq]
    simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec,
      vacDM10_axis_mulVec, vacM0_axis_mulVec, vacM1_axis_mulVec, vacF01_row9, Pi.add_apply,
      Pi.sub_apply, Pi.neg_apply, vec10_dot, v10_0, v10_1, v10_2, v10_3, v10_5, v10_6,
      v10_7, v10_8, v10_9]
    ring) c

private lemma vacF_axis_02_row1 (t s : ℝ) (c : Fin 10) :
    vacF_axis t s 0 2 1 c = vacF02_row1 t s c :=
  row_eq_of_mulVec (fun v => by
    rw [vacF_axis_02_eq]
    simp only [Matrix.add_mulVec, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec,
      vacDM02_axis_mulVec, vacDM20_axis_mulVec, vacM0_axis_mulVec, vacM2_axis_mulVec,
      vacF02_row1, Pi.add_apply, Pi.sub_apply, vec10_dot, v10_0, v10_1, v10_2, v10_3,
      v10_5, v10_6, v10_7, v10_8, v10_9]
    ring) c

private lemma vacF_axis_02_row9 (t s : ℝ) (c : Fin 10) :
    vacF_axis t s 0 2 9 c = (![0, 0, 0, -2 - s, 0, s, -1 / 2, 0, 0, 0] : Fin 10 → ℝ) c :=
  row_eq_of_mulVec (fun v => by
    rw [vacF_axis_02_eq]
    simp only [Matrix.add_mulVec, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec,
      vacDM02_axis_mulVec, vacDM20_axis_mulVec, vacM0_axis_mulVec, vacM2_axis_mulVec,
      Pi.add_apply, Pi.sub_apply, vec10_dot, v10_0, v10_1, v10_2, v10_3, v10_5, v10_6,
      v10_7, v10_8, v10_9]
    ring) c

private lemma pderiv0_of_inv_poly {f : Vec 3 → ℝ} (hf : DifferentiableAt ℝ f 0) (a b d : ℝ)
    (h : ∀ u : ℝ, -1 < u → f ![u, 0, 0] = a + b * (1 + u)⁻¹ + d * ((1 + u)⁻¹) ^ 2) :
    pderiv 0 f 0 = -b - 2 * d := by
  refine pderiv_eq_of_hasDerivAt hf ?_
  have hev : (fun u : ℝ => f (0 + u • eVec 0)) =ᶠ[𝓝 (0 : ℝ)]
      fun u => a + b * (1 + u)⁻¹ + d * ((1 + u)⁻¹) ^ 2 := by
    filter_upwards [Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 0)] with u hu
    have hpt : (0 : Vec 3) + u • eVec 0 = ![u, 0, 0] := by
      ext i; fin_cases i <;> simp [eVec]
    rw [hpt, h u hu]
  have h1 : HasDerivAt (fun u : ℝ => (1 + u)⁻¹) (-1 : ℝ) 0 := by
    have ha : HasDerivAt (fun u : ℝ => 1 + u) 1 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add (hasDerivAt_id (0 : ℝ))
    simpa using ha.fun_inv (by norm_num : (1 + (0 : ℝ)) ≠ 0)
  have hpoly : HasDerivAt (fun u : ℝ => a + b * (1 + u)⁻¹ + d * ((1 + u)⁻¹) ^ 2) (-b - 2 * d) 0 := by
    have h2 : HasDerivAt (fun u : ℝ => ((1 + u)⁻¹) ^ 2) (-2 : ℝ) 0 := by
      convert h1.fun_pow 2 using 1; norm_num
    convert ((hasDerivAt_const (0 : ℝ) a).fun_add (h1.const_mul b)).fun_add (h2.const_mul d) using 1
    ring
  exact hpoly.congr_of_eventuallyEq hev

theorem augMinor3_vacK3_zero_eq (t : ℝ) :
    augMinor3 vacMetric3 (vacK3 t) vacRows 0 = vacMinorAtZeroMat t := by
  have h0_eq : (0 : Vec 3) = ![(0 : ℝ), 0, 0] := by ext i; fin_cases i <;> rfl
  have hM0 : kidConnMat3 vacMetric3 (vacK3 t) 0 0 = vacM0_axis t 1 := by
    rw [h0_eq, kidConnMat3_vacMetric3_eq, vacK3_xaxis t (by norm_num : (-1 : ℝ) < 0)]
    have hdk : (fun l i j => pderiv l (fun z => vacK3 t z i j) ![0, 0, 0]) = vacDK_axis t 1 := by
      funext l i j; simpa using vacDK3_xaxis t (by norm_num : (-1 : ℝ) < 0) l i j
    rw [hdk, kidConnMatFlat_vacM0]
  have hF0 : ∀ m k, kidCurvMat3 vacMetric3 (vacK3 t) 0 m k = vacF_axis t 1 m k := fun m k => by
    rw [h0_eq]; simpa using kidCurvMat3_vacK3_xaxis t (by norm_num : (-1 : ℝ) < 0) m k
  have horig_d : ∀ r c, DifferentiableAt ℝ (fun y => origStack3 vacMetric3 (vacK3 t) y r c) 0 :=
    fun r c => (origStack3_contDiffAt (vacMetric3_isMetric.atPt 0)
      (vacK3_contDiffAt_patch t zero_mem_vacPatch3) r c).differentiableAt (by simp)
  have hpd_row : ∀ (r : Fin 30) (c : Fin 10) (a b d : ℝ),
      (∀ u : ℝ, -1 < u → origStack3 vacMetric3 (vacK3 t) ![u, 0, 0] r c =
        a + b * (1 + u)⁻¹ + d * ((1 + u)⁻¹) ^ 2) →
      pderiv 0 (fun y => origStack3 vacMetric3 (vacK3 t) y r c) 0 = -b - 2 * d :=
    fun r c a b d h => pderiv0_of_inv_poly (horig_d r c) a b d h
  ext i c
  fin_cases i
  ·
    change kidCurvMat3 vacMetric3 (vacK3 t) 0 0 1 1 c = vacMinorAtZeroMat t 0 c
    rw [hF0, vacF_axis_01_row1]; fin_cases c <;> simp [vacMinorAtZeroMat]; ring
  ·
    change kidCurvMat3 vacMetric3 (vacK3 t) 0 0 1 2 c = vacMinorAtZeroMat t 1 c
    rw [hF0, vacF_axis_01_row2]; fin_cases c <;> simp [vacMinorAtZeroMat, vacF01_row2]; ring
  ·
    change kidCurvMat3 vacMetric3 (vacK3 t) 0 0 1 3 c = vacMinorAtZeroMat t 2 c
    rw [hF0, vacF_axis_01_row3]; fin_cases c <;> simp [vacMinorAtZeroMat, vacF01_row3]; ring
  ·
    change kidCurvMat3 vacMetric3 (vacK3 t) 0 0 1 9 c = vacMinorAtZeroMat t 3 c
    rw [hF0, vacF_axis_01_row9]; fin_cases c <;> simp [vacMinorAtZeroMat, vacF01_row9]; ring
  ·
    change kidCurvMat3 vacMetric3 (vacK3 t) 0 0 2 1 c = vacMinorAtZeroMat t 4 c
    rw [hF0, vacF_axis_02_row1]; fin_cases c <;> simp [vacMinorAtZeroMat, vacF02_row1]; ring
  ·
    change kidCurvMat3 vacMetric3 (vacK3 t) 0 0 2 9 c = vacMinorAtZeroMat t 5 c
    rw [hF0, vacF_axis_02_row9]; fin_cases c <;> simp [vacMinorAtZeroMat]; ring
  ·
    change pderiv 0 (fun y => origStack3 vacMetric3 (vacK3 t) y 2 c) 0 +
        (∑ j : Fin 10, kidCurvMat3 vacMetric3 (vacK3 t) 0 0 1 2 j *
          kidConnMat3 vacMetric3 (vacK3 t) 0 0 j c) = vacMinorAtZeroMat t 6 c
    have hpd2 : pderiv 0 (fun y => origStack3 vacMetric3 (vacK3 t) y 2 c) 0 =
        (![2, 0, 0, 0, 0, 0, 0, 0, 0, 1] : Fin 10 → ℝ) c := by
      fin_cases c
      · exact (hpd_row 2 0 (-2) (-2) 0 fun u hu => by
          change kidCurvMat3 vacMetric3 (vacK3 t) ![u, 0, 0] 0 1 2 0 = _
          rw [kidCurvMat3_vacK3_xaxis t hu, vacF_axis_01_row2]; simp [vacF01_row2]; ring).trans (by norm_num)
      · exact (hpd_row 2 1 0 0 0 fun u hu => by
          change kidCurvMat3 vacMetric3 (vacK3 t) ![u, 0, 0] 0 1 2 1 = _
          rw [kidCurvMat3_vacK3_xaxis t hu, vacF_axis_01_row2]; simp [vacF01_row2]).trans (by norm_num)
      · exact (hpd_row 2 2 0 0 0 fun u hu => by
          change kidCurvMat3 vacMetric3 (vacK3 t) ![u, 0, 0] 0 1 2 2 = _
          rw [kidCurvMat3_vacK3_xaxis t hu, vacF_axis_01_row2]; simp [vacF01_row2]).trans (by norm_num)
      · exact (hpd_row 2 3 0 0 0 fun u hu => by
          change kidCurvMat3 vacMetric3 (vacK3 t) ![u, 0, 0] 0 1 2 3 = _
          rw [kidCurvMat3_vacK3_xaxis t hu, vacF_axis_01_row2]; simp [vacF01_row2]).trans (by norm_num)
      · exact (hpd_row 2 4 0 0 0 fun u hu => by
          change kidCurvMat3 vacMetric3 (vacK3 t) ![u, 0, 0] 0 1 2 4 = _
          rw [kidCurvMat3_vacK3_xaxis t hu, vacF_axis_01_row2]; simp [vacF01_row2]).trans (by norm_num)
      · exact (hpd_row 2 5 0 0 0 fun u hu => by
          change kidCurvMat3 vacMetric3 (vacK3 t) ![u, 0, 0] 0 1 2 5 = _
          rw [kidCurvMat3_vacK3_xaxis t hu, vacF_axis_01_row2]; simp [vacF01_row2]).trans (by norm_num)
      · exact (hpd_row 2 6 0 0 0 fun u hu => by
          change kidCurvMat3 vacMetric3 (vacK3 t) ![u, 0, 0] 0 1 2 6 = _
          rw [kidCurvMat3_vacK3_xaxis t hu, vacF_axis_01_row2]; simp [vacF01_row2]).trans (by norm_num)
      · exact (hpd_row 2 7 0 0 0 fun u hu => by
          change kidCurvMat3 vacMetric3 (vacK3 t) ![u, 0, 0] 0 1 2 7 = _
          rw [kidCurvMat3_vacK3_xaxis t hu, vacF_axis_01_row2]; simp [vacF01_row2]).trans (by norm_num)
      · exact (hpd_row 2 8 t 0 0 fun u hu => by
          change kidCurvMat3 vacMetric3 (vacK3 t) ![u, 0, 0] 0 1 2 8 = _
          rw [kidCurvMat3_vacK3_xaxis t hu, vacF_axis_01_row2]; simp [vacF01_row2]).trans (by norm_num)
      · exact (hpd_row 2 9 1 (-1) 0 fun u hu => by
          change kidCurvMat3 vacMetric3 (vacK3 t) ![u, 0, 0] 0 1 2 9 = _
          rw [kidCurvMat3_vacK3_xaxis t hu, vacF_axis_01_row2]; simp [vacF01_row2]; ring).trans (by norm_num)
    rw [hpd2, hF0, hM0]
    simp_rw [vacF_axis_01_row2]
    rw [sum_fin10]
    clear hpd2
    revert c
    refine fin10_forall ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      (simp only [vacF01_row2, vacMinorAtZeroMat, vacM0_axis,
        v10_0, v10_1, v10_2, v10_3, v10_4, v10_5, v10_6, v10_7, v10_8, v10_9]; ring)
  ·
    change pderiv 0 (fun y => origStack3 vacMetric3 (vacK3 t) y 3 c) 0 +
        (∑ j : Fin 10, kidCurvMat3 vacMetric3 (vacK3 t) 0 0 1 3 j *
          kidConnMat3 vacMetric3 (vacK3 t) 0 0 j c) = vacMinorAtZeroMat t 7 c
    have hpd3 : pderiv 0 (fun y => origStack3 vacMetric3 (vacK3 t) y 3 c) 0 =
        (![6, 0, 0, 0, -2, 0, 0, 0, 0, 0] : Fin 10 → ℝ) c := by
      fin_cases c
      · exact (hpd_row 3 0 (-2) (-6) 0 fun u hu => by
          change kidCurvMat3 vacMetric3 (vacK3 t) ![u, 0, 0] 0 1 3 0 = _
          rw [kidCurvMat3_vacK3_xaxis t hu, vacF_axis_01_row3]; simp [vacF01_row3]; ring).trans (by norm_num)
      · exact (hpd_row 3 1 0 0 0 fun u hu => by
          change kidCurvMat3 vacMetric3 (vacK3 t) ![u, 0, 0] 0 1 3 1 = _
          rw [kidCurvMat3_vacK3_xaxis t hu, vacF_axis_01_row3]; simp [vacF01_row3]).trans (by norm_num)
      · exact (hpd_row 3 2 0 0 0 fun u hu => by
          change kidCurvMat3 vacMetric3 (vacK3 t) ![u, 0, 0] 0 1 3 2 = _
          rw [kidCurvMat3_vacK3_xaxis t hu, vacF_axis_01_row3]; simp [vacF01_row3]).trans (by norm_num)
      · exact (hpd_row 3 3 0 0 0 fun u hu => by
          change kidCurvMat3 vacMetric3 (vacK3 t) ![u, 0, 0] 0 1 3 3 = _
          rw [kidCurvMat3_vacK3_xaxis t hu, vacF_axis_01_row3]; simp [vacF01_row3]).trans (by norm_num)
      · exact (hpd_row 3 4 0 0 1 fun u hu => by
          change kidCurvMat3 vacMetric3 (vacK3 t) ![u, 0, 0] 0 1 3 4 = _
          rw [kidCurvMat3_vacK3_xaxis t hu, vacF_axis_01_row3]; simp [vacF01_row3]).trans (by norm_num)
      · exact (hpd_row 3 5 0 0 0 fun u hu => by
          change kidCurvMat3 vacMetric3 (vacK3 t) ![u, 0, 0] 0 1 3 5 = _
          rw [kidCurvMat3_vacK3_xaxis t hu, vacF_axis_01_row3]; simp [vacF01_row3]).trans (by norm_num)
      · exact (hpd_row 3 6 0 0 0 fun u hu => by
          change kidCurvMat3 vacMetric3 (vacK3 t) ![u, 0, 0] 0 1 3 6 = _
          rw [kidCurvMat3_vacK3_xaxis t hu, vacF_axis_01_row3]; simp [vacF01_row3]).trans (by norm_num)
      · exact (hpd_row 3 7 0 0 0 fun u hu => by
          change kidCurvMat3 vacMetric3 (vacK3 t) ![u, 0, 0] 0 1 3 7 = _
          rw [kidCurvMat3_vacK3_xaxis t hu, vacF_axis_01_row3]; simp [vacF01_row3]).trans (by norm_num)
      · exact (hpd_row 3 8 0 0 0 fun u hu => by
          change kidCurvMat3 vacMetric3 (vacK3 t) ![u, 0, 0] 0 1 3 8 = _
          rw [kidCurvMat3_vacK3_xaxis t hu, vacF_axis_01_row3]; simp [vacF01_row3]).trans (by norm_num)
      · exact (hpd_row 3 9 0 0 0 fun u hu => by
          change kidCurvMat3 vacMetric3 (vacK3 t) ![u, 0, 0] 0 1 3 9 = _
          rw [kidCurvMat3_vacK3_xaxis t hu, vacF_axis_01_row3]; simp [vacF01_row3]).trans (by norm_num)
    rw [hpd3, hF0, hM0]
    simp_rw [vacF_axis_01_row3]
    rw [sum_fin10]
    clear hpd3
    revert c
    refine fin10_forall ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      (simp only [vacF01_row3, vacMinorAtZeroMat, vacM0_axis,
        v10_0, v10_1, v10_2, v10_3, v10_4, v10_5, v10_6, v10_7, v10_8, v10_9]; ring)
  ·
    change pderiv 0 (fun y => origStack3 vacMetric3 (vacK3 t) y 9 c) 0 +
        (∑ j : Fin 10, kidCurvMat3 vacMetric3 (vacK3 t) 0 0 1 9 j *
          kidConnMat3 vacMetric3 (vacK3 t) 0 0 j c) = vacMinorAtZeroMat t 8 c
    have hpd9 : pderiv 0 (fun y => origStack3 vacMetric3 (vacK3 t) y 9 c) 0 =
        (![0, 0, 2, 0, 0, 2, 0, 0, 0, 0] : Fin 10 → ℝ) c := by
      fin_cases c
      · exact (hpd_row 9 0 0 0 0 fun u hu => by
          change kidCurvMat3 vacMetric3 (vacK3 t) ![u, 0, 0] 0 1 9 0 = _
          rw [kidCurvMat3_vacK3_xaxis t hu, vacF_axis_01_row9]; simp [vacF01_row9]).trans (by norm_num)
      · exact (hpd_row 9 1 (-t) 0 0 fun u hu => by
          change kidCurvMat3 vacMetric3 (vacK3 t) ![u, 0, 0] 0 1 9 1 = _
          rw [kidCurvMat3_vacK3_xaxis t hu, vacF_axis_01_row9]; simp [vacF01_row9]).trans (by norm_num)
      · exact (hpd_row 9 2 (-1) (-2) 0 fun u hu => by
          change kidCurvMat3 vacMetric3 (vacK3 t) ![u, 0, 0] 0 1 9 2 = _
          rw [kidCurvMat3_vacK3_xaxis t hu, vacF_axis_01_row9]; simp [vacF01_row9]; ring).trans (by norm_num)
      · exact (hpd_row 9 3 0 0 0 fun u hu => by
          change kidCurvMat3 vacMetric3 (vacK3 t) ![u, 0, 0] 0 1 9 3 = _
          rw [kidCurvMat3_vacK3_xaxis t hu, vacF_axis_01_row9]; simp [vacF01_row9]).trans (by norm_num)
      · exact (hpd_row 9 4 0 0 0 fun u hu => by
          change kidCurvMat3 vacMetric3 (vacK3 t) ![u, 0, 0] 0 1 9 4 = _
          rw [kidCurvMat3_vacK3_xaxis t hu, vacF_axis_01_row9]; simp [vacF01_row9]).trans (by norm_num)
      · exact (hpd_row 9 5 0 (-2) 0 fun u hu => by
          change kidCurvMat3 vacMetric3 (vacK3 t) ![u, 0, 0] 0 1 9 5 = _
          rw [kidCurvMat3_vacK3_xaxis t hu, vacF_axis_01_row9]; simp [vacF01_row9]).trans (by norm_num)
      · exact (hpd_row 9 6 1 0 0 fun u hu => by
          change kidCurvMat3 vacMetric3 (vacK3 t) ![u, 0, 0] 0 1 9 6 = _
          rw [kidCurvMat3_vacK3_xaxis t hu, vacF_axis_01_row9]; simp [vacF01_row9]).trans (by norm_num)
      · exact (hpd_row 9 7 0 0 0 fun u hu => by
          change kidCurvMat3 vacMetric3 (vacK3 t) ![u, 0, 0] 0 1 9 7 = _
          rw [kidCurvMat3_vacK3_xaxis t hu, vacF_axis_01_row9]; simp [vacF01_row9]).trans (by norm_num)
      · exact (hpd_row 9 8 0 0 0 fun u hu => by
          change kidCurvMat3 vacMetric3 (vacK3 t) ![u, 0, 0] 0 1 9 8 = _
          rw [kidCurvMat3_vacK3_xaxis t hu, vacF_axis_01_row9]; simp [vacF01_row9]).trans (by norm_num)
      · exact (hpd_row 9 9 0 0 0 fun u hu => by
          change kidCurvMat3 vacMetric3 (vacK3 t) ![u, 0, 0] 0 1 9 9 = _
          rw [kidCurvMat3_vacK3_xaxis t hu, vacF_axis_01_row9]; simp [vacF01_row9]).trans (by norm_num)
    rw [hpd9, hF0, hM0]
    simp_rw [vacF_axis_01_row9]
    rw [sum_fin10]
    clear hpd9
    revert c
    refine fin10_forall ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      (simp only [vacF01_row9, vacMinorAtZeroMat, vacM0_axis,
        v10_0, v10_1, v10_2, v10_3, v10_4, v10_5, v10_6, v10_7, v10_8, v10_9]; ring)
  ·
    change pderiv 0 (fun y => origStack3 vacMetric3 (vacK3 t) y 11 c) 0 +
        (∑ j : Fin 10, kidCurvMat3 vacMetric3 (vacK3 t) 0 0 2 1 j *
          kidConnMat3 vacMetric3 (vacK3 t) 0 0 j c) = vacMinorAtZeroMat t 9 c
    have hpd11 : pderiv 0 (fun y => origStack3 vacMetric3 (vacK3 t) y 11 c) 0 =
        (![0, 0, 0, 0, 0, 2, 0, -1, 0, 0] : Fin 10 → ℝ) c := by
      fin_cases c
      · exact (hpd_row 11 0 (7 / 2 * t) 0 0 fun u hu => by
          change kidCurvMat3 vacMetric3 (vacK3 t) ![u, 0, 0] 0 2 1 0 = _
          rw [kidCurvMat3_vacK3_xaxis t hu, vacF_axis_02_row1]; simp [vacF02_row1]).trans (by norm_num)
      · exact (hpd_row 11 1 0 0 0 fun u hu => by
          change kidCurvMat3 vacMetric3 (vacK3 t) ![u, 0, 0] 0 2 1 1 = _
          rw [kidCurvMat3_vacK3_xaxis t hu, vacF_axis_02_row1]; simp [vacF02_row1]).trans (by norm_num)
      · exact (hpd_row 11 2 0 0 0 fun u hu => by
          change kidCurvMat3 vacMetric3 (vacK3 t) ![u, 0, 0] 0 2 1 2 = _
          rw [kidCurvMat3_vacK3_xaxis t hu, vacF_axis_02_row1]; simp [vacF02_row1]).trans (by norm_num)
      · exact (hpd_row 11 3 0 0 0 fun u hu => by
          change kidCurvMat3 vacMetric3 (vacK3 t) ![u, 0, 0] 0 2 1 3 = _
          rw [kidCurvMat3_vacK3_xaxis t hu, vacF_axis_02_row1]; simp [vacF02_row1]).trans (by norm_num)
      · exact (hpd_row 11 4 0 0 0 fun u hu => by
          change kidCurvMat3 vacMetric3 (vacK3 t) ![u, 0, 0] 0 2 1 4 = _
          rw [kidCurvMat3_vacK3_xaxis t hu, vacF_axis_02_row1]; simp [vacF02_row1]).trans (by norm_num)
      · exact (hpd_row 11 5 0 0 (-1) fun u hu => by
          change kidCurvMat3 vacMetric3 (vacK3 t) ![u, 0, 0] 0 2 1 5 = _
          rw [kidCurvMat3_vacK3_xaxis t hu, vacF_axis_02_row1]; simp [vacF02_row1]).trans (by norm_num)
      · exact (hpd_row 11 6 0 0 0 fun u hu => by
          change kidCurvMat3 vacMetric3 (vacK3 t) ![u, 0, 0] 0 2 1 6 = _
          rw [kidCurvMat3_vacK3_xaxis t hu, vacF_axis_02_row1]; simp [vacF02_row1]).trans (by norm_num)
      · exact (hpd_row 11 7 2 1 0 fun u hu => by
          change kidCurvMat3 vacMetric3 (vacK3 t) ![u, 0, 0] 0 2 1 7 = _
          rw [kidCurvMat3_vacK3_xaxis t hu, vacF_axis_02_row1]; simp [vacF02_row1]).trans (by norm_num)
      · exact (hpd_row 11 8 0 0 0 fun u hu => by
          change kidCurvMat3 vacMetric3 (vacK3 t) ![u, 0, 0] 0 2 1 8 = _
          rw [kidCurvMat3_vacK3_xaxis t hu, vacF_axis_02_row1]; simp [vacF02_row1]).trans (by norm_num)
      · exact (hpd_row 11 9 0 0 0 fun u hu => by
          change kidCurvMat3 vacMetric3 (vacK3 t) ![u, 0, 0] 0 2 1 9 = _
          rw [kidCurvMat3_vacK3_xaxis t hu, vacF_axis_02_row1]; simp [vacF02_row1]).trans (by norm_num)
    rw [hpd11, hF0, hM0]
    simp_rw [vacF_axis_02_row1]
    rw [sum_fin10]
    clear hpd11
    revert c
    refine fin10_forall ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      (simp only [vacF02_row1, vacMinorAtZeroMat, vacM0_axis,
        v10_0, v10_1, v10_2, v10_3, v10_4, v10_5, v10_6, v10_7, v10_8, v10_9]; ring)

theorem vacMinorAtZeroMat_det (t : ℝ) :
    (vacMinorAtZeroMat t).det = vacDetPoly t := by
  let σr : Equiv.Perm (Fin 10) :=
    Equiv.swap 0 6 * Equiv.swap 0 2 * Equiv.swap 1 4 * Equiv.swap 1 7 * Equiv.swap 1 5 * Equiv.swap 8 9
  let σc : Equiv.Perm (Fin 10) :=
    Equiv.swap 0 4 * Equiv.swap 1 5 * Equiv.swap 1 8 * Equiv.swap 1 6 * Equiv.swap 1 9 *
      Equiv.swap 1 2 * Equiv.swap 1 3
  have hsr : Equiv.Perm.sign σr = 1 := by
    simp only [σr, map_mul]
    rw [Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide),
      Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide),
      Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide)]
    decide
  have hsc : Equiv.Perm.sign σc = -1 := by
    simp only [σc, map_mul]
    rw [Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide),
      Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide),
      Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide),
      Equiv.Perm.sign_swap (by decide)]
    decide
  have hσr : ∀ i : Fin 10, σr i = (![2, 5, 6, 3, 1, 7, 0, 4, 9, 8] : Fin 10 → Fin 10) i := by
    intro i; fin_cases i <;> decide
  have hσc : ∀ j : Fin 10, σc j = (![4, 3, 9, 2, 0, 1, 8, 7, 5, 6] : Fin 10 → Fin 10) j := by
    intro j; fin_cases j <;> decide
  let MP : Matrix (Fin 10) (Fin 10) ℝ := (vacMinorAtZeroMat t).submatrix σr σc
  have hMP_eq : ∀ i j : Fin 10, MP i j =
      vacMinorAtZeroMat t ((![2, 5, 6, 3, 1, 7, 0, 4, 9, 8] : Fin 10 → Fin 10) i)
        ((![4, 3, 9, 2, 0, 1, 8, 7, 5, 6] : Fin 10 → Fin 10) j) := fun i j => by
    simp [MP, hσr, hσc]
  have hMP_det : MP.det = -(vacMinorAtZeroMat t).det := by
    have hsub : MP = ((vacMinorAtZeroMat t).submatrix σr id).submatrix id σc := by
      ext i j; rfl
    rw [hsub, Matrix.det_permute', Matrix.det_permute, hsr, hsc]
    simp

  let L₀ : Matrix (Fin 10) (Fin 10) ℝ := fun i j =>
    if i = j then (if i = 9 then 3 else 1)
    else if i = 5 ∧ j = 0 then 2
    else if i = 6 ∧ j = 2 then -t
    else if i = 9 ∧ j = 3 then 2
    else 0
  have hL0_tri : L₀.IsLowerTriangular := by
    intro i j hij
    have hlt : i.val < j.val := hij
    have hne : i ≠ j := fun h => by subst h; exact lt_irrefl _ hlt
    have h1 : ¬ (i = 5 ∧ j = 0) := by rintro ⟨rfl, rfl⟩; omega
    have h2 : ¬ (i = 6 ∧ j = 2) := by rintro ⟨rfl, rfl⟩; omega
    have h3 : ¬ (i = 9 ∧ j = 3) := by rintro ⟨rfl, rfl⟩; omega
    simp [L₀, hne, h1, h2, h3]
  have hL0_det : L₀.det = 3 := by
    rw [Matrix.det_of_isLowerTriangular L₀ hL0_tri]
    have hprod10 : ∀ f : Fin 10 → ℝ, ∏ i : Fin 10, f i =
        f 0 * f 1 * f 2 * f 3 * f 4 * f 5 * f 6 * f 7 * f 8 * f 9 := fun f => by
      simp [Fin.prod_univ_succ]; ring
    rw [hprod10]; simp [L₀]

  let e10 : Fin 10 ≃ Fin 4 ⊕ (Fin 3 ⊕ Fin 3) :=
    { toFun := fun i =>
        if h4 : i.val < 4 then Sum.inl ⟨i.val, h4⟩
        else if h7 : i.val < 7 then Sum.inr (Sum.inl ⟨i.val - 4, by omega⟩)
        else Sum.inr (Sum.inr ⟨i.val - 7, by omega⟩)
      invFun := fun s =>
        match s with
        | Sum.inl i => ⟨i.val, by omega⟩
        | Sum.inr (Sum.inl i) => ⟨i.val + 4, by omega⟩
        | Sum.inr (Sum.inr i) => ⟨i.val + 7, by omega⟩
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun s => by
        rcases s with i | (i | i) <;> fin_cases i <;> rfl }
  let A : Matrix (Fin 10) (Fin 10) ℝ := L₀ * MP
  have hA_entry : ∀ i j : Fin 10, A i j =
      if i = 5 then MP 5 j + 2 * MP 0 j
      else if i = 6 then MP 6 j - t * MP 2 j
      else if i = 9 then 3 * MP 9 j + 2 * MP 3 j
      else MP i j := fun i j => by
    change ∑ k : Fin 10, L₀ i k * MP k j = _
    rw [sum_fin10]
    revert i
    refine fin10_forall ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals simp [L₀]
    all_goals ring
  let D₄ : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![1, -3, 1, -3]
  let B₁ : Matrix (Fin 3) (Fin 3) ℝ :=
    ![ ![-4, 0, t], ![-10, -8, 0], ![-4 * t - t ^ 3, 4 * t, -3] ]
  let B₂ : Matrix (Fin 3) (Fin 3) ℝ :=
    ![ ![3, -1, 0], ![-2, 2, 0], ![-24, 2, 11 + 3 * t ^ 2] ]
  let Xblk : Matrix (Fin 4) (Fin 3 ⊕ Fin 3) ℝ :=
    fun i j => A (e10.symm (Sum.inl i)) (e10.symm (Sum.inr j))
  let Yblk : Matrix (Fin 3) (Fin 3) ℝ :=
    fun i j => A (e10.symm (Sum.inr (Sum.inr i))) (e10.symm (Sum.inr (Sum.inl j)))
  have he10_l : ∀ i : Fin 4, e10.symm (Sum.inl i) = (![0, 1, 2, 3] : Fin 4 → Fin 10) i := fun i => by
    fin_cases i <;> rfl
  have he10_m : ∀ i : Fin 3, e10.symm (Sum.inr (Sum.inl i)) = (![4, 5, 6] : Fin 3 → Fin 10) i := fun i => by
    fin_cases i <;> rfl
  have he10_r : ∀ i : Fin 3, e10.symm (Sum.inr (Sum.inr i)) = (![7, 8, 9] : Fin 3 → Fin 10) i := fun i => by
    fin_cases i <;> rfl
  have hA_blocks : Matrix.reindex e10 e10 A =
      Matrix.fromBlocks D₄ Xblk 0 (Matrix.fromBlocks B₁ 0 Yblk B₂) := by
    ext r c
    rcases r with i4 | (i3 | i3) <;> rcases c with j4 | (j3 | j3)
    on_goal 8 => rfl
    on_goal 3 => rfl
    on_goal 2 => rfl
    on_goal 6 =>
      change A (e10.symm (Sum.inr (Sum.inr i3))) (e10.symm (Sum.inr (Sum.inr j3))) = B₂ i3 j3
      rw [he10_r, he10_r]
      revert i3 j3; refine fin3_forall ?_ ?_ ?_ <;> refine fin3_forall ?_ ?_ ?_
    on_goal 5 =>
      change A (e10.symm (Sum.inr (Sum.inr i3))) (e10.symm (Sum.inl j4)) = 0
      rw [he10_r, he10_l]
      revert i3 j4; refine fin3_forall ?_ ?_ ?_ <;> refine fin4_forall ?_ ?_ ?_ ?_
    on_goal 4 =>
      change A (e10.symm (Sum.inr (Sum.inl i3))) (e10.symm (Sum.inr (Sum.inr j3))) = 0
      rw [he10_m, he10_r]
      revert i3 j3; refine fin3_forall ?_ ?_ ?_ <;> refine fin3_forall ?_ ?_ ?_
    on_goal 3 =>
      change A (e10.symm (Sum.inr (Sum.inl i3))) (e10.symm (Sum.inr (Sum.inl j3))) = B₁ i3 j3
      rw [he10_m, he10_m]
      revert i3 j3; refine fin3_forall ?_ ?_ ?_ <;> refine fin3_forall ?_ ?_ ?_
    on_goal 2 =>
      change A (e10.symm (Sum.inr (Sum.inl i3))) (e10.symm (Sum.inl j4)) = 0
      rw [he10_m, he10_l]
      revert i3 j4; refine fin3_forall ?_ ?_ ?_ <;> refine fin4_forall ?_ ?_ ?_ ?_
    on_goal 1 =>
      change A (e10.symm (Sum.inl i4)) (e10.symm (Sum.inl j4)) = D₄ i4 j4
      rw [he10_l, he10_l]
      revert i4 j4; refine fin4_forall ?_ ?_ ?_ ?_ <;> refine fin4_forall ?_ ?_ ?_ ?_
    all_goals
      simp only [v4_0, v4_1, v4_2, v4_3, v3_0, v3_1, v3_2,
        hA_entry, Fin.reduceEq, ite_true, ite_false, hMP_eq,
        vacMinorAtZeroMat, D₄, B₁, B₂, Matrix.diagonal_apply,
        v10_0, v10_1, v10_2, v10_3, v10_4, v10_5, v10_6, v10_7, v10_8, v10_9]
    all_goals ring
  have hA_det : A.det = 9 * (-8 * (t ^ 4 + 9 * t ^ 2 + 12)) * (4 * (3 * t ^ 2 + 11)) := by
    rw [← Matrix.det_reindex_self e10 A, hA_blocks,
      Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₁₂]
    have hD4 : D₄.det = 9 := by simp [D₄, Fin.prod_univ_four]; norm_num
    have hB1 : B₁.det = -8 * (t ^ 4 + 9 * t ^ 2 + 12) := by
      rw [Matrix.det_fin_three]; simp [B₁]; ring
    have hB2 : B₂.det = 4 * (3 * t ^ 2 + 11) := by
      rw [Matrix.det_fin_three]; simp [B₂]; ring
    rw [hD4, hB1, hB2]; ring
  have hmul : A.det = L₀.det * MP.det := Matrix.det_mul L₀ MP
  rw [hL0_det, hMP_det] at hmul
  unfold vacDetPoly
  linarith

theorem vacK3_augMinor_at_zero_det (t : ℝ) :
    (augMinor3 vacMetric3 (vacK3 t) vacRows 0).det = vacDetPoly t := by
  rw [augMinor3_vacK3_zero_eq, vacMinorAtZeroMat_det]

theorem vacDetPoly_pos (t : ℝ) : 0 < vacDetPoly t := by
  unfold vacDetPoly
  have h1 : 0 < 3 * t ^ 2 + 11 := by nlinarith [sq_nonneg t]
  have h2 : 0 < t ^ 4 + 9 * t ^ 2 + 12 := by nlinarith [sq_nonneg t, sq_nonneg (t ^ 2)]
  positivity

theorem vacK3_augNoKIDJet_zero (t : ℝ) :
    AugNoKIDJet vacMetric3 (vacK3 t) vacRows 0 := by
  refine ⟨isSymm_one, posDef_one, vacK3_symm t 0, ?_⟩
  rw [vacK3_augMinor_at_zero_det]
  exact (vacDetPoly_pos t).ne'

private def vacOrigBasis0 : Matrix (Fin 6) (Fin 10) ℝ :=
  ![ ![0, 0, 0, 0, 0, 0, 0, 0, -3, 0],
     ![-4, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     ![-8, 0, 0, 0, 1, 0, 0, 0, 0, 0],
     ![0, 0, -3, 0, 0, -2, 1, 0, 0, 0],
     ![0, 0, 0, 0, 0, -1, 0, 3, 0, 0],
     ![0, 0, 0, -3, 0, 1, -1 / 2, 0, 0, 0] ]

private def vacOrigCoeff0_blk0 : Matrix (Fin 10) (Fin 6) ℝ :=
  ![ ![0, 0, 0, 0, 0, 0],
     ![1, 0, 0, 0, 0, 0],
     ![0, 1, 0, 0, 0, 0],
     ![0, 0, 1, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0],
     ![0, -1 / 4, 0, 0, 0, 0],
     ![0, 0, 0, 1, 0, 0] ]

private def vacOrigCoeff0_blk1 : Matrix (Fin 10) (Fin 6) ℝ :=
  ![ ![0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 1, 0],
     ![0, -1 / 2, 0, 0, 0, 0],
     ![0, -1, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0],
     ![0, -1 / 4, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 1] ]

private def vacOrigCoeff0_blk2 : Matrix (Fin 10) (Fin 6) ℝ :=
  ![ ![0, 0, 0, 0, 0, 0],
     ![0, -1 / 2, -1, 0, 0, 0],
     ![0, 0, 0, 0, -1, 0],
     ![1, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 0, 0, 0],
     ![0, 0, 0, 1, 0, 0],
     ![0, 0, 0, 0, 0, 1],
     ![0, 0, 0, 0, 0, 0] ]

private def vacOrigCoeff0_blk (blk : Fin 3) : Matrix (Fin 10) (Fin 6) ℝ :=
  ![vacOrigCoeff0_blk0, vacOrigCoeff0_blk1, vacOrigCoeff0_blk2] blk

private def vacOrigCoeff0 : Matrix (Fin 30) (Fin 6) ℝ :=
  fun r j => vacOrigCoeff0_blk ⟨r.val / 10, by omega⟩ ⟨r.val % 10, by omega⟩ j

private lemma vacOrigBasis0_mulVec (v : Fin 10 → ℝ) :
    vacOrigBasis0 *ᵥ v =
      ![-3 * v 8, -4 * v 0, -8 * v 0 + v 4, -3 * v 2 - 2 * v 5 + v 6,
        -v 5 + 3 * v 7, -3 * v 3 + v 5 - (1 / 2) * v 6] := by
  unfold vacOrigBasis0; rw [vec6_mulVec]; simp only [vec10_dot]
  exact vec6_eq (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)

private lemma vacOrigCoeff0_blk0_mulVec (u : Fin 6 → ℝ) :
    vacOrigCoeff0_blk 0 *ᵥ u =
      ![0, u 0, u 1, u 2, 0, 0, 0, 0, (-1 / 4) * u 1, u 3] := by
  change vacOrigCoeff0_blk0 *ᵥ u = _
  unfold vacOrigCoeff0_blk0; rw [vec10x6_mulVec]; simp only [vec6_dot]
  exact vec10_eq (by ring) (by ring) (by ring) (by ring) (by ring)
    (by ring) (by ring) (by ring) (by ring) (by ring)

private lemma vacOrigCoeff0_blk1_mulVec (u : Fin 6 → ℝ) :
    vacOrigCoeff0_blk 1 *ᵥ u =
      ![0, u 4, (-1 / 2) * u 1, -u 1, 0, 0, 0, (-1 / 4) * u 1, 0, u 5] := by
  change vacOrigCoeff0_blk1 *ᵥ u = _
  unfold vacOrigCoeff0_blk1; rw [vec10x6_mulVec]; simp only [vec6_dot]
  exact vec10_eq (by ring) (by ring) (by ring) (by ring) (by ring)
    (by ring) (by ring) (by ring) (by ring) (by ring)

private lemma vacOrigCoeff0_blk2_mulVec (u : Fin 6 → ℝ) :
    vacOrigCoeff0_blk 2 *ᵥ u =
      ![0, (-1 / 2) * u 1 - u 2, -u 4, u 0, 0, 0, 0, u 3, u 5, 0] := by
  change vacOrigCoeff0_blk2 *ᵥ u = _
  unfold vacOrigCoeff0_blk2; rw [vec10x6_mulVec]; simp only [vec6_dot]
  exact vec10_eq (by ring) (by ring) (by ring) (by ring) (by ring)
    (by ring) (by ring) (by ring) (by ring) (by ring)

private lemma vacF_axis_01_t0_eq_mul :
    vacF_axis 0 1 0 1 = vacOrigCoeff0_blk 0 * vacOrigBasis0 :=
  mat_eq_of_mulVec fun v => by
    rw [vacF_axis_01_eq]
    simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec,
      vacDM10_axis_mulVec, vacM0_axis_mulVec, vacM1_axis_mulVec, vacOrigBasis0_mulVec,
      vacOrigCoeff0_blk0_mulVec, Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
    refine fin10_forall ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      (simp only [v10_0, v10_1, v10_2, v10_3, v10_4, v10_5, v10_6, v10_7, v10_8, v10_9,
        v6_0, v6_1, v6_2, v6_3]; ring)

private lemma vacF_axis_02_t0_eq_mul :
    vacF_axis 0 1 0 2 = vacOrigCoeff0_blk 1 * vacOrigBasis0 :=
  mat_eq_of_mulVec fun v => by
    rw [vacF_axis_02_eq]
    simp only [Matrix.add_mulVec, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec,
      vacDM02_axis_mulVec, vacDM20_axis_mulVec, vacM0_axis_mulVec, vacM2_axis_mulVec,
      vacOrigBasis0_mulVec, vacOrigCoeff0_blk1_mulVec, Pi.add_apply, Pi.sub_apply]
    refine fin10_forall ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      (simp only [v10_0, v10_1, v10_2, v10_3, v10_4, v10_5, v10_6, v10_7, v10_8, v10_9,
        v6_1, v6_4, v6_5]; ring)

private lemma vacF_axis_12_t0_eq_mul :
    vacF_axis 0 1 1 2 = vacOrigCoeff0_blk 2 * vacOrigBasis0 :=
  mat_eq_of_mulVec fun v => by
    rw [vacF_axis_12_eq]
    simp only [Matrix.add_mulVec, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec,
      vacDM12_axis_mulVec, vacDM21_axis_mulVec, vacM1_axis_mulVec, vacM2_axis_mulVec,
      vacOrigBasis0_mulVec, vacOrigCoeff0_blk2_mulVec, Pi.add_apply, Pi.sub_apply]
    refine fin10_forall ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      (simp only [v10_0, v10_1, v10_2, v10_3, v10_4, v10_5, v10_6, v10_7, v10_8, v10_9,
        v6_0, v6_1, v6_2, v6_3, v6_4, v6_5]; ring)

private lemma origStack3_vacK3_zero_t0_eq_mul :
    origStack3 vacMetric3 (vacK3 0) 0 = vacOrigCoeff0 * vacOrigBasis0 := by
  have h0_eq : (0 : Vec 3) = ![(0 : ℝ), 0, 0] := by ext i; fin_cases i <;> rfl
  have hF0 : ∀ m k, kidCurvMat3 vacMetric3 (vacK3 0) 0 m k = vacF_axis 0 1 m k := fun m k => by
    rw [h0_eq]; simpa using kidCurvMat3_vacK3_xaxis 0 (by norm_num : (-1 : ℝ) < 0) m k
  ext r c
  let blk : Fin 3 := ⟨r.val / 10, by omega⟩
  let idx : Fin 10 := ⟨r.val % 10, by omega⟩
  have hblk : origStack3 vacMetric3 (vacK3 0) 0 r c =
      vacF_axis 0 1 (curvPair3 blk).1 (curvPair3 blk).2 idx c := by
    dsimp only [origStack3]; rw [hF0]
  have hmul_blk : (vacOrigCoeff0_blk blk * vacOrigBasis0) idx c =
      (vacOrigCoeff0 * vacOrigBasis0) r c := rfl
  rw [hblk, ← hmul_blk]
  exact fin3_forall
    (P := fun b => vacF_axis 0 1 (curvPair3 b).1 (curvPair3 b).2 idx c =
      (vacOrigCoeff0_blk b * vacOrigBasis0) idx c)
    (congrFun (congrFun vacF_axis_01_t0_eq_mul idx) c)
    (congrFun (congrFun vacF_axis_02_t0_eq_mul idx) c)
    (congrFun (congrFun vacF_axis_12_t0_eq_mul idx) c) blk

theorem vacK3_origStack_rank_six_at_zero :
    (origStack3 vacMetric3 (vacK3 0) 0).rank = 6 := by
  have hle : (origStack3 vacMetric3 (vacK3 0) 0).rank ≤ 6 := by
    rw [origStack3_vacK3_zero_t0_eq_mul]
    exact (Matrix.rank_mul_le_right vacOrigCoeff0 vacOrigBasis0).trans
      (Matrix.rank_le_height vacOrigBasis0)
  let rsel : Fin 6 → Fin 30 := ![1, 2, 3, 9, 11, 19]
  let csel : Fin 6 → Fin 10 := ![8, 0, 4, 2, 7, 3]
  let P : Matrix (Fin 6) (Fin 30) ℝ := fun i r => if r = rsel i then 1 else 0
  let Q : Matrix (Fin 10) (Fin 6) ℝ := fun c j => if c = csel j then 1 else 0
  let S : Matrix (Fin 6) (Fin 6) ℝ := P * origStack3 vacMetric3 (vacK3 0) 0 * Q
  have hS_eq : S =
      ![ ![-3, 0, 0, 0, 0, 0],
         ![0, -4, 0, 0, 0, 0],
         ![0, -8, 1, 0, 0, 0],
         ![0, 0, 0, -3, 0, 0],
         ![0, 0, 0, 0, 3, 0],
         ![0, 0, 0, 0, 0, -3] ] := by
    ext i j
    dsimp only [S]
    rw [origStack3_vacK3_zero_t0_eq_mul, Matrix.mul_apply]
    have hPQ : ∑ c : Fin 10, (P * (vacOrigCoeff0 * vacOrigBasis0)) i c * Q c j =
        (vacOrigCoeff0 * vacOrigBasis0) (rsel i) (csel j) := by
      have h1 : ∀ c : Fin 10, (P * (vacOrigCoeff0 * vacOrigBasis0)) i c =
          (vacOrigCoeff0 * vacOrigBasis0) (rsel i) c := fun c => by
        rw [Matrix.mul_apply]; simp [P]
      simp_rw [h1]; simp [Q]
    rw [hPQ, Matrix.mul_apply, sum_fin6]
    fin_cases i <;> fin_cases j <;>
      simp [rsel, csel, vacOrigCoeff0, vacOrigCoeff0_blk,
        vacOrigCoeff0_blk0, vacOrigCoeff0_blk1, vacOrigBasis0]
  have hS_tri : S.IsLowerTriangular := by
    rw [hS_eq]
    intro i j hij
    have hlt : i.val < j.val := hij
    fin_cases i <;> fin_cases j <;> first | exact absurd hlt (by decide) | simp
  have hS_det : S.det = 324 := by
    rw [Matrix.det_of_isLowerTriangular S hS_tri, hS_eq]
    simp [Fin.prod_univ_succ]; norm_num
  have hS_unit : IsUnit S :=
    (Matrix.isUnit_iff_isUnit_det S).mpr (isUnit_iff_ne_zero.mpr (by rw [hS_det]; norm_num))
  have hge : 6 ≤ (origStack3 vacMetric3 (vacK3 0) 0).rank := by
    have h6 : S.rank = 6 := by
      simpa using Matrix.rank_of_isUnit S hS_unit
    rw [← h6]
    exact (Matrix.rank_mul_le_left (P * origStack3 vacMetric3 (vacK3 0) 0) Q).trans
      (Matrix.rank_mul_le_right P (origStack3 vacMetric3 (vacK3 0) 0))
  omega

theorem vacK3_kidGram_det_zero_at_zero :
    (kidGram vacMetric3 (vacK3 0) 0).det = 0 := by
  let w : KIDIdx 3 → ℝ := Pi.single (M := fun _ : KIDIdx 3 => ℝ) (kidIdxEquiv3 1) (1 : ℝ)
  have hw_ne : w ≠ 0 := by
    intro h0
    have := congrFun h0 (kidIdxEquiv3 1)
    simp [w] at this
  have hF0_ker : ∀ r : Fin 30, (origStack3 vacMetric3 (vacK3 0) 0 *ᵥ Pi.single (1 : Fin 10) (1 : ℝ)) r = 0 := by
    intro r
    rw [origStack3_vacK3_zero_t0_eq_mul, Matrix.mulVec, dotProduct]
    simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [Matrix.mul_apply]
    exact Finset.sum_eq_zero fun j _ => by fin_cases j <;> simp [vacOrigBasis0]
  have hcurv_ker : ∀ m k : Fin 3, kidCurvMat vacMetric3 (vacK3 0) 0 m k *ᵥ w = 0 := by
    have hpair_zero : ∀ blk : Fin 3,
        kidCurvMat vacMetric3 (vacK3 0) 0 (curvPair3 blk).1 (curvPair3 blk).2 *ᵥ w = 0 := fun blk => by
      funext r
      let idx10 : Fin 10 := kidIdxEquiv3.symm r
      let row30 : Fin 30 := ⟨blk.val * 10 + idx10.val, by omega⟩
      have hrow := hF0_ker row30
      have hdiv : row30.val / 10 = blk.val := by dsimp [row30]; omega
      have hmod : row30.val % 10 = idx10.val := by dsimp [row30]; omega
      have hker_eq : (kidCurvMat vacMetric3 (vacK3 0) 0 (curvPair3 blk).1 (curvPair3 blk).2 *ᵥ w) r =
          (origStack3 vacMetric3 (vacK3 0) 0 *ᵥ Pi.single (1 : Fin 10) (1 : ℝ)) row30 := by
        simp only [Matrix.mulVec, dotProduct, w, Pi.single_apply, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, origStack3, kidCurvMat3]
        have h1 : (⟨row30.val / 10, by omega⟩ : Fin 3) = blk := Fin.ext hdiv
        have h2 : (⟨row30.val % 10, by omega⟩ : Fin 10) = idx10 := Fin.ext hmod
        rw [h1, h2]
        simp [idx10]
      rw [hker_eq, hrow]; rfl
    have hp01 : kidCurvMat vacMetric3 (vacK3 0) 0 0 1 *ᵥ w = 0 := hpair_zero 0
    have hp02 : kidCurvMat vacMetric3 (vacK3 0) 0 0 2 *ᵥ w = 0 := hpair_zero 1
    have hp12 : kidCurvMat vacMetric3 (vacK3 0) 0 1 2 *ᵥ w = 0 := hpair_zero 2
    have hanti : ∀ m k : Fin 3,
        kidCurvMat vacMetric3 (vacK3 0) 0 m k = -kidCurvMat vacMetric3 (vacK3 0) 0 k m := fun m k => by
      ext r c
      change kidCurvMat vacMetric3 (vacK3 0) 0 m k r c = -(kidCurvMat vacMetric3 (vacK3 0) 0 k m r c)
      unfold kidCurvMat; simp only [Matrix.sub_apply]; ring
    have hdiag : ∀ m : Fin 3, kidCurvMat vacMetric3 (vacK3 0) 0 m m = 0 := fun m => by
      ext r c; unfold kidCurvMat; simp
    refine fin3_forall ?_ ?_ ?_ <;> refine fin3_forall ?_ ?_ ?_
    · rw [hdiag, Matrix.zero_mulVec]
    · exact hp01
    · exact hp02
    · rw [hanti 1 0, Matrix.neg_mulVec, hp01, neg_zero]
    · rw [hdiag, Matrix.zero_mulVec]
    · exact hp12
    · rw [hanti 2 0, Matrix.neg_mulVec, hp02, neg_zero]
    · rw [hanti 2 1, Matrix.neg_mulVec, hp12, neg_zero]
    · rw [hdiag, Matrix.zero_mulVec]
  have hG_ker : kidGram vacMetric3 (vacK3 0) 0 *ᵥ w = 0 := by
    unfold kidGram
    simp only [Matrix.sum_mulVec]
    refine Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun k _ => ?_
    rw [← Matrix.mulVec_mulVec, hcurv_ker m k, Matrix.mulVec_zero]
  by_contra hdet
  have h1 : w = 0 := by
    have hmul : ((kidGram vacMetric3 (vacK3 0) 0).det⁻¹ • (kidGram vacMetric3 (vacK3 0) 0).adjugate) *
        kidGram vacMetric3 (vacK3 0) 0 = 1 := by
      rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, inv_mul_cancel₀ hdet, one_smul]
    calc w = (1 : Matrix (KIDIdx 3) (KIDIdx 3) ℝ) *ᵥ w := (Matrix.one_mulVec w).symm
      _ = (((kidGram vacMetric3 (vacK3 0) 0).det⁻¹ • (kidGram vacMetric3 (vacK3 0) 0).adjugate) *
            kidGram vacMetric3 (vacK3 0) 0) *ᵥ w := by rw [hmul]
      _ = ((kidGram vacMetric3 (vacK3 0) 0).det⁻¹ • (kidGram vacMetric3 (vacK3 0) 0).adjugate) *ᵥ
            (kidGram vacMetric3 (vacK3 0) 0 *ᵥ w) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hG_ker, Matrix.mulVec_zero]
  exact hw_ne h1

theorem vacK3_not_noKIDJet_at_zero : ¬ NoKIDJet vacMetric3 (vacK3 0) 0 := by
  rintro ⟨_, _, _, hpos⟩
  rw [vacK3_kidGram_det_zero_at_zero] at hpos
  exact lt_irrefl 0 hpos

def vacK3_0 (x : Vec 3) : SMat 3 :=
  ![ ![0, x 2, vacV x], ![x 2, -2, vacW x], ![vacV x, vacW x, -(1 + (x 2) ^ 2) / 2] ]

def vacK3_1 (x : Vec 3) : SMat 3 :=
  ![ ![x 2, 0, 0], ![0, -x 2, 0], ![0, 0, -x 2] ]

def vacK3_2 (x : Vec 3) : SMat 3 :=
  ![ ![0, 0, 0], ![0, 0, 0], ![0, 0, -(x 2) ^ 2 / 2] ]

lemma vacK3_eq_poly_t (t : ℝ) (x : Vec 3) :
    vacK3 t x = vacK3_0 x + t • vacK3_1 x + (t ^ 2) • vacK3_2 x := by
  ext i j
  fin_cases i <;> fin_cases j
  all_goals simp [vacK3, vacK3_0, vacK3_1, vacK3_2]
  all_goals ring

lemma vacK3_0_contDiffAt {x : Vec 3} (hx : x ∈ vacPatch3) : ContDiffAt ℝ ∞ vacK3_0 x := by
  have hz : ContDiffAt ℝ ∞ (fun y : Vec 3 => y 2) x :=
    (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) (2 : Fin 3)).contDiffAt
  refine contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j => ?_
  fin_cases i <;> fin_cases j
  · exact contDiffAt_const
  · exact hz
  · exact vacV_contDiffAt hx
  · exact hz
  · exact contDiffAt_const
  · exact vacW_contDiffAt hx
  · exact vacV_contDiffAt hx
  · exact vacW_contDiffAt hx
  · exact ((contDiffAt_const.add (hz.pow 2)).neg).div_const 2

lemma vacK3_1_smooth : ContDiff ℝ ∞ vacK3_1 := by
  have hz : ContDiff ℝ ∞ (fun y : Vec 3 => y 2) :=
    contDiff_apply ℝ (fun _ : Fin 3 => ℝ) (2 : Fin 3)
  refine contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => ?_
  fin_cases i <;> fin_cases j <;> simp [vacK3_1] <;>
    first | exact contDiff_const | exact hz | exact hz.neg

lemma vacK3_2_smooth : ContDiff ℝ ∞ vacK3_2 := by
  have hz : ContDiff ℝ ∞ (fun y : Vec 3 => y 2) :=
    contDiff_apply ℝ (fun _ : Fin 3 => ℝ) (2 : Fin 3)
  refine contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => ?_
  fin_cases i <;> fin_cases j <;> simp [vacK3_2] <;>
    first | exact contDiff_const | exact ((hz.pow 2).neg).div_const 2

private lemma family_scalar_param {P : Type} [TopologicalSpace P] {c : P → ℝ}
    (hc : Continuous c) (p : P) (x : Vec 3) :
    Family (fun (a : P) (_ : Vec 3) => c a) p x := by
  refine ⟨Eventually.of_forall fun _ => contDiffAt_const, fun j => ?_⟩
  cases j with
  | zero =>
    exact JointAt.zero.mpr (hc.continuousAt.comp continuousAt_fst)
  | succ j =>
    have h0 : (fun z : P × Vec 3 => iteratedFDeriv ℝ (j + 1) (fun _ : Vec 3 => c z.1) z.2) =
        fun _ => 0 := funext fun z =>
      congrFun (iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j) (c z.1)) z.2
    rw [JointAt, h0]
    exact continuousAt_const

theorem vacK3_pair_family (t : ℝ) {x : Vec 3} (hx : x ∈ vacPatch3) :
    Family (fun (s : ℝ) (y : Vec 3) => (vacMetric3 y, vacK3 s y)) t x := by
  have h0 : Reg (fun y => (vacMetric3 y, vacK3_0 y)) x := by
    filter_upwards [vacPatch3_isOpen.mem_nhds hx] with y hy
    exact contDiffAt_const.prodMk (vacK3_0_contDiffAt hy)
  have h1 : Reg (fun y => ((0 : SMat 3), vacK3_1 y)) x :=
    Reg.of_global (contDiff_const.prodMk vacK3_1_smooth)
  have h2 : Reg (fun y => ((0 : SMat 3), vacK3_2 y)) x :=
    Reg.of_global (contDiff_const.prodMk vacK3_2_smooth)
  let L : Lin ℝ (Lin (SMat 3 × SMat 3) (SMat 3 × SMat 3)) :=
    ContinuousLinearMap.lsmul ℝ ℝ
  have hf0 : Family (fun (_ : ℝ) y => (vacMetric3 y, vacK3_0 y)) t x := Family.const h0
  have hf1 : Family (fun (s : ℝ) y => L s (0, vacK3_1 y)) t x :=
    (family_scalar_param continuous_id t x).bilin (Family.const h1) L
  have hf2 : Family (fun (s : ℝ) y => L (s ^ 2) (0, vacK3_2 y)) t x :=
    (family_scalar_param (continuous_id.pow 2) t x).bilin (Family.const h2) L
  refine ((hf0.add hf1).add hf2).congr (Eventually.of_forall fun y s => ?_)
  apply Prod.ext
  · simp [L]
  · exact (vacK3_eq_poly_t s y).symm

theorem vacK3_common_neighborhood :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
      Metric.closedBall (0 : Vec 3) δ ⊆ vacPatch3 ∧
      ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ x ∈ Metric.closedBall (0 : Vec 3) δ,
        AugNoKIDJet vacMetric3 (vacK3 t) vacRows x := by

  have hloc : ∀ t : ℝ, ∃ U : Set ℝ, ∃ r : ℝ, IsOpen U ∧ t ∈ U ∧ 0 < r ∧ r < 1 ∧
      ∀ s ∈ U, ∀ x ∈ Metric.ball (0 : Vec 3) r,
        (augMinorJet4 vacRows (jet 4 (fun y => (vacMetric3 y, vacK3 s y)) x)).det ≠ 0 := fun t => by
    have hj : ContinuousAt (fun p : ℝ × Vec 3 => jet 4 (fun y => (vacMetric3 y, vacK3 p.1 y)) p.2)
        (t, (0 : Vec 3)) := (vacK3_pair_family t zero_mem_vacPatch3).jets 4
    have hKreg0 : Reg (vacK3 t) 0 := by
      filter_upwards [vacPatch3_isOpen.mem_nhds zero_mem_vacPatch3] with y hy
      exact vacK3_contDiffAt_patch t hy
    have hmem : jet 4 (fun y => (vacMetric3 y, vacK3 t y)) 0 ∈ augNoKIDJetDomain4 vacRows := by
      refine ⟨jet_mem_einsteinMetricJetDomain 4 (vacMetric3_isMetric.atPt 0)
        (vacK3_contDiffAt_patch t zero_mem_vacPatch3), ?_⟩
      rw [augMinorJet4_jet vacRows (vacMetric3_isMetric.atPt 0) hKreg0, vacK3_augMinor_at_zero_det]
      exact (vacDetPoly_pos t).ne'
    have hnhds : ∀ᶠ p : ℝ × Vec 3 in 𝓝 (t, (0 : Vec 3)),
        jet 4 (fun y => (vacMetric3 y, vacK3 p.1 y)) p.2 ∈ augNoKIDJetDomain4 vacRows :=
      hj.preimage_mem_nhds ((isOpen_augNoKIDJetDomain4 vacRows).mem_nhds hmem)
    rw [nhds_prod_eq, Filter.eventually_prod_iff] at hnhds
    obtain ⟨p, hp, q, hq, hpq⟩ := hnhds
    obtain ⟨U, hUp, hUopen, htU⟩ := _root_.eventually_nhds_iff.mp hp
    obtain ⟨r₀, hr₀, hball⟩ := Metric.eventually_nhds_iff_ball.mp hq
    refine ⟨U, min r₀ (1 / 2), hUopen, htU, lt_min hr₀ (by norm_num),
      (min_le_right _ _).trans_lt (by norm_num), fun s hs x hx => ?_⟩
    exact (hpq (hUp s hs) (hball x (Metric.ball_subset_ball (min_le_left _ _) hx))).2
  choose U r hUopen htU hr_pos hr_lt hdet_ok using hloc
  have hcov : Set.Icc (-1 : ℝ) 1 ⊆ ⋃ t ∈ Set.Icc (-1 : ℝ) 1, U t :=
    fun t ht => Set.mem_biUnion ht (htU t)
  obtain ⟨F, _, hF_fin, hF_cov⟩ :=
    isCompact_Icc.elim_finite_subcover_image (fun t _ => hUopen t) hcov
  let Fs : Finset ℝ := hF_fin.toFinset
  have hFs_cov : Set.Icc (-1 : ℝ) 1 ⊆ ⋃ t ∈ Fs, U t := by
    intro t ht
    have hmem := hF_cov ht
    simp only [Set.mem_iUnion, exists_prop] at hmem ⊢
    rcases hmem with ⟨t₀, ht₀F, htUt₀⟩
    exact ⟨t₀, hF_fin.mem_toFinset.mpr ht₀F, htUt₀⟩
  have hFs_ne : Fs.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have h0 : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have := hFs_cov h0
    simp [h] at this
  let rmin : ℝ := Fs.inf' hFs_ne r
  have hrmin_pos : 0 < rmin := (Finset.lt_inf'_iff hFs_ne).mpr fun t _ => hr_pos t
  have hrmin_lt : rmin < 1 := by
    obtain ⟨t₀, ht₀⟩ := hFs_ne
    exact (Finset.inf'_le r ht₀).trans_lt (hr_lt t₀)
  let δ : ℝ := rmin / 2
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt : δ < 1 := by dsimp [δ]; linarith
  have hcb_sub : Metric.closedBall (0 : Vec 3) δ ⊆ vacPatch3 := by
    intro x hx
    change -1 < x 0
    have hnorm : |x 0| ≤ δ := by
      have h1 : ‖x 0‖ ≤ ‖x‖ := norm_le_pi_norm x 0
      rw [Real.norm_eq_abs] at h1
      exact h1.trans (mem_closedBall_zero_iff.mp hx)
    linarith [neg_abs_le (x 0)]
  refine ⟨δ, hδ_pos, hδ_lt, hcb_sub, fun t ht x hx => ?_⟩
  have hmemU := hFs_cov ht
  simp only [Set.mem_iUnion, exists_prop] at hmemU
  obtain ⟨t₀, ht₀F, htUt₀⟩ := hmemU
  have hx_ball : x ∈ Metric.ball (0 : Vec 3) (r t₀) := by
    have hle : rmin ≤ r t₀ := Finset.inf'_le r ht₀F
    exact Metric.closedBall_subset_ball (by dsimp [δ]; linarith : δ < r t₀) hx
  have hKreg : Reg (vacK3 t) x := by
    filter_upwards [vacPatch3_isOpen.mem_nhds (hcb_sub hx)] with y hy
    exact vacK3_contDiffAt_patch t hy
  refine ⟨isSymm_one, posDef_one, vacK3_symm t x, ?_⟩
  rw [← augMinorJet4_jet vacRows (vacMetric3_isMetric.atPt x) hKreg]
  exact hdet_ok t₀ t htUt₀ x hx_ball

theorem targetVacuumApplication_proved : TargetVacuumApplication :=
  ⟨fun t x hx => ⟨vacK3_contDiffAt_patch t hx, vacK3_symm t x, vacK3_vacuum t hx⟩,
   vacK3_augMinor_at_zero_det,
   ⟨vacK3_origStack_rank_six_at_zero, vacK3_kidGram_det_zero_at_zero, vacK3_not_noKIDJet_at_zero⟩,
   vacK3_common_neighborhood⟩

theorem vacK3_linear_right_inverse_common :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ Metric.closedBall (0 : Vec 3) δ ⊆ vacPatch3 ∧
      ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ {ρ : Vec 3 → ℝ} {J : Vec 3 → Vec 3},
        (∀ x ∈ Metric.ball (0 : Vec 3) δ, ContDiffAt ℝ ∞ ρ x) →
        (∀ x ∈ Metric.ball (0 : Vec 3) δ, ContDiffAt ℝ ∞ J x) →
        let h := fun y => (augRightInv vacMetric3 (vacK3 t) vacRows ρ J y).1
        let k := fun y => (augRightInv vacMetric3 (vacK3 t) vacRows ρ J y).2
        (∀ x ∈ Metric.ball (0 : Vec 3) δ, ContDiffAt ℝ ∞ h x ∧ ContDiffAt ℝ ∞ k x) ∧
        (∀ x, IsSymm (h x) ∧ IsSymm (k x)) ∧
        (∀ {Kset : Set (Vec 3)}, IsClosed Kset → Off Kset ρ → Off Kset J → Off Kset h ∧ Off Kset k) ∧
        (∀ x, h x = scalarMetricWeight vacMetric3
          ((augLeftInvH vacMetric3 (vacK3 t) vacRows).adj.apply
            (einsteinInputWeight vacMetric3 ρ J)) x) ∧
        (∀ x ∈ Metric.ball (0 : Vec 3) δ, linEinstein vacMetric3 (vacK3 t) h k x = (ρ x, J x)) := by
  obtain ⟨δ, hδ0, hδ1, hcb, haug⟩ := vacK3_common_neighborhood
  refine ⟨δ, hδ0, hδ1, hcb, fun t ht ρ J hρ hJ => ?_⟩
  have hres := targetLinearRightInverse_proved Metric.isOpen_ball vacRows
    (fun x _ => vacMetric3_isMetric.atPt x)
    (fun x hx => ⟨vacK3_contDiffAt_patch t (hcb (Metric.ball_subset_closedBall hx)), vacK3_symm t x⟩)
    (fun x hx => haug t ht x (Metric.ball_subset_closedBall hx))
    hρ hJ
  exact ⟨hres.1, hres.2.1, hres.2.2.1, hres.2.2.2.1, hres.2.2.2.2.2⟩

theorem vacK3_nonlinear_family_germ :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ Metric.closedBall (0 : Vec 3) δ ⊆ vacPatch3 ∧
      ∀ {r : ℝ}, 0 < r →
      ∃ ε : ℝ, 0 < ε ∧
        ∀ {ρ : Set.Icc (-1 : ℝ) 1 → Vec 3 → ℝ} {J : Set.Icc (-1 : ℝ) 1 → Vec 3 → Vec 3},
          (∀ t, ContDiff ℝ ∞ (ρ t)) → (∀ t, ContDiff ℝ ∞ (J t)) →
          (∀ t, Off (Metric.closedBall (0 : Vec 3) (δ / 2)) (ρ t)) →
          (∀ t, Off (Metric.closedBall (0 : Vec 3) (δ / 2)) (J t)) →
          (∀ t, Small (loss 9) (fun y => (ρ t y, J t y)) ε) →
          ∃ h k : Set.Icc (-1 : ℝ) 1 → Vec 3 → SMat 3,
            (∀ t, ContDiff ℝ ∞ (h t)) ∧ (∀ t, ContDiff ℝ ∞ (k t)) ∧
            (∀ t, Off (Metric.closedBall (0 : Vec 3) δ) (h t)) ∧
            (∀ t, Off (Metric.closedBall (0 : Vec 3) δ) (k t)) ∧
            (∀ t x, IsSymm (h t x)) ∧ (∀ t x, IsSymm (k t x)) ∧
            (∀ t, ∀ x ∈ vacPatch3, IsMetricAt (vacMetric3 + h t) x) ∧
            (∀ t, Small 9 (fun y => (h t y, k t y)) r) ∧
            (∀ t, ∀ x ∈ vacPatch3,
              einsteinMap (vacMetric3 + h t) (vacK3 t.1 + k t) x = (ρ t x, J t x)) ∧
            (∀ t, ρ t = 0 → J t = 0 → h t = 0 ∧ k t = 0) := by
  obtain ⟨δ, hδ0, hδ1, hcb, haug⟩ := vacK3_common_neighborhood
  refine ⟨δ, hδ0, hδ1, hcb, fun {r} hr => ?_⟩
  have hKL : Metric.closedBall (0 : Vec 3) (δ / 2) ⊆ interior (Metric.closedBall (0 : Vec 3) δ) :=
    (Metric.closedBall_subset_ball (by linarith : δ / 2 < δ)).trans
      (interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball)
  have hfam : OnSet (Metric.closedBall (0 : Vec 3) δ)
      (fun (t : Set.Icc (-1 : ℝ) 1) (y : Vec 3) => (vacMetric3 y, vacK3 t.1 y)) := fun t x hx =>
    (vacK3_pair_family t.1 (hcb hx)).reparam continuous_subtypeVal.continuousAt rfl
  obtain ⟨ε, hε, Hfam⟩ := aug_einstein_localized_family_on vacRows vacPatch3_isOpen
    (isCompact_closedBall 0 (δ / 2)) (isCompact_closedBall 0 δ) hKL hcb
    (fun _ x _ => vacMetric3_isMetric.atPt x)
    (fun t x hx => ⟨vacK3_contDiffAt_patch t.1 hx, vacK3_symm t.1 x⟩)
    hfam (fun t x hx => haug t.1 t.2 x hx) hr
  refine ⟨ε, hε, fun {ρ J} hρ hJ hρo hJo hsm => ?_⟩
  obtain ⟨h, k, hh_cd, hk_cd, hh_off, hk_off, hh_sym, hk_sym, hmet, hsm_hk, heq, hstat, _⟩ :=
    Hfam hρ hJ hρo hJo hsm
  refine ⟨h, k, hh_cd, hk_cd, hh_off, hk_off, hh_sym, hk_sym, hmet, hsm_hk, fun t x hx => ?_, hstat⟩
  rw [heq t x hx, vacK3_hamiltonian_zero t.1 hx, vacK3_momentum_zero t.1 hx]
  simp

theorem vacK3Global_properties {r₁ r₂ : ℝ} (h1 : 0 < r₁) (h2 : r₁ < r₂) (hr₂ : r₂ < 1) (t : ℝ) :
    ContDiff ℝ ∞ (vacK3Global r₁ r₂ h1 h2 t) ∧
    (∀ x, IsSymm (vacK3Global r₁ r₂ h1 h2 t x)) ∧
    (∀ x ∈ Metric.closedBall (0 : Vec 3) r₁, vacK3Global r₁ r₂ h1 h2 t x = vacK3 t x) ∧
    (∀ x ∉ Metric.ball (0 : Vec 3) r₂, vacK3Global r₁ r₂ h1 h2 t x = 0) ∧
    (∀ x ∈ Metric.ball (0 : Vec 3) r₁,
      einsteinMap vacMetric3 (vacK3Global r₁ r₂ h1 h2 t) x = (0, 0)) := by
  let b := vacCutoffBump r₁ r₂ h1 h2
  have hball_sub : Metric.closedBall (0 : Vec 3) r₂ ⊆ vacPatch3 := by
    intro x hx
    change -1 < x 0
    have hnorm : |x 0| ≤ r₂ := by
      have h' : ‖x 0‖ ≤ ‖x‖ := norm_le_pi_norm x 0
      rw [Real.norm_eq_abs] at h'
      exact h'.trans (mem_closedBall_zero_iff.mp hx)
    linarith [neg_abs_le (x 0)]
  have htsupp : tsupport b ⊆ vacPatch3 := by
    rw [b.tsupport_eq]; exact hball_sub
  have hcd : ContDiff ℝ ∞ (vacK3Global r₁ r₂ h1 h2 t) := by
    rw [contDiff_iff_contDiffAt]; intro x
    by_cases hx : x ∈ vacPatch3
    · exact b.contDiff.contDiffAt.smul (vacK3_contDiffAt_patch t hx)
    · have h0 : vacK3Global r₁ r₂ h1 h2 t =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isClosed_tsupport b).isOpen_compl.mem_nhds fun hm => hx (htsupp hm)] with y hy
        simp [vacK3Global, b, image_eq_zero_of_notMem_tsupport hy]
      exact contDiffAt_const.congr_of_eventuallyEq h0
  have hsym : ∀ x, IsSymm (vacK3Global r₁ r₂ h1 h2 t x) := fun x i j => by
    change b x * vacK3 t x i j = b x * vacK3 t x j i
    rw [vacK3_symm t x i j]
  have heq_in : ∀ x ∈ Metric.closedBall (0 : Vec 3) r₁, vacK3Global r₁ r₂ h1 h2 t x = vacK3 t x :=
    fun x hx => by
      change b x • vacK3 t x = vacK3 t x
      rw [b.one_of_mem_closedBall hx, one_smul]
  have hzero_out : ∀ x ∉ Metric.ball (0 : Vec 3) r₂, vacK3Global r₁ r₂ h1 h2 t x = 0 :=
    fun x hx => by
      change b x • vacK3 t x = 0
      have hle : b.rOut ≤ dist x 0 := by
        change r₂ ≤ dist x 0
        exact not_lt.mp (by simpa [Metric.mem_ball] using hx)
      rw [b.zero_of_le_dist hle, zero_smul]
  have hvac_in : ∀ x ∈ Metric.ball (0 : Vec 3) r₁,
      einsteinMap vacMetric3 (vacK3Global r₁ r₂ h1 h2 t) x = (0, 0) := fun x hx => by
    have hev : vacK3Global r₁ r₂ h1 h2 t =ᶠ[𝓝 x] vacK3 t :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hx) fun y hy =>
        heq_in y (Metric.ball_subset_closedBall hy)
    have hjet_eq : jet 2 (fun y => (vacMetric3 y, vacK3Global r₁ r₂ h1 h2 t y)) x =
        jet 2 (fun y => (vacMetric3 y, vacK3 t y)) x := by
      have hp_ev : (fun y => (vacMetric3 y, vacK3Global r₁ r₂ h1 h2 t y)) =ᶠ[𝓝 x]
          fun y => (vacMetric3 y, vacK3 t y) := hev.mono fun y hy => Prod.ext rfl hy
      exact funext fun j => (hp_ev.iteratedFDeriv ℝ j.val).self_of_nhds
    have hxU : x ∈ vacPatch3 := hball_sub (Metric.closedBall_subset_closedBall h2.le
      (Metric.ball_subset_closedBall hx))
    rw [← einsteinOp_eval (vacMetric3_isMetric.atPt x) hcd.contDiffAt,
      GenOp.eval, hjet_eq, ← GenOp.eval,
      einsteinOp_eval (vacMetric3_isMetric.atPt x) (vacK3_contDiffAt_patch t hxU)]
    exact vacK3_vacuum t hxU
  exact ⟨hcd, hsym, heq_in, hzero_out, hvac_in⟩

theorem vacK3_nonlinear_family_global :
    ∃ (δ r₂ : ℝ) (h1 : 0 < δ) (h2 : δ < r₂), r₂ < 1 ∧
      (∀ t : ℝ, ContDiff ℝ ∞ (vacK3Global δ r₂ h1 h2 t) ∧
        (∀ x, IsSymm (vacK3Global δ r₂ h1 h2 t x)) ∧
        (∀ x ∈ Metric.closedBall (0 : Vec 3) δ, vacK3Global δ r₂ h1 h2 t x = vacK3 t x)) ∧
      ∀ {r : ℝ}, 0 < r →
      ∃ ε : ℝ, 0 < ε ∧
        ∀ {ρ : Set.Icc (-1 : ℝ) 1 → Vec 3 → ℝ} {J : Set.Icc (-1 : ℝ) 1 → Vec 3 → Vec 3},
          (∀ t, ContDiff ℝ ∞ (ρ t)) → (∀ t, ContDiff ℝ ∞ (J t)) →
          (∀ t, Off (Metric.closedBall (0 : Vec 3) (δ / 4)) (ρ t)) →
          (∀ t, Off (Metric.closedBall (0 : Vec 3) (δ / 4)) (J t)) →
          (∀ t, Small (loss 9) (fun y => (ρ t y, J t y)) ε) →
          ∃ h k : Set.Icc (-1 : ℝ) 1 → Vec 3 → SMat 3,
            (∀ t, ContDiff ℝ ∞ (h t)) ∧ (∀ t, ContDiff ℝ ∞ (k t)) ∧
            (∀ t, Off (Metric.closedBall (0 : Vec 3) (δ / 2)) (h t)) ∧
            (∀ t, Off (Metric.closedBall (0 : Vec 3) (δ / 2)) (k t)) ∧
            (∀ t x, IsSymm (h t x)) ∧ (∀ t x, IsSymm (k t x)) ∧
            (∀ t, IsMetric (vacMetric3 + h t)) ∧
            (∀ t, Small 9 (fun y => (h t y, k t y)) r) ∧
            (∀ t x, einsteinMap (vacMetric3 + h t) (vacK3Global δ r₂ h1 h2 t.1 + k t) x =
              (hamiltonian vacMetric3 (vacK3Global δ r₂ h1 h2 t.1) x + ρ t x,
               momentum vacMetric3 (vacK3Global δ r₂ h1 h2 t.1) x + J t x)) ∧
            (∀ t, ∀ x ∈ Metric.ball (0 : Vec 3) δ,
              einsteinMap (vacMetric3 + h t) (vacK3Global δ r₂ h1 h2 t.1 + k t) x = (ρ t x, J t x)) ∧
            (∀ t, ρ t = 0 → J t = 0 → h t = 0 ∧ k t = 0) := by
  obtain ⟨δ, hδ0, hδ1, hcb, haug⟩ := vacK3_common_neighborhood
  let r₂ : ℝ := (δ + 1) / 2
  have h2 : δ < r₂ := by dsimp [r₂]; linarith
  have hr₂ : r₂ < 1 := by dsimp [r₂]; linarith
  refine ⟨δ, r₂, hδ0, h2, hr₂, fun t =>
    let hp := vacK3Global_properties hδ0 h2 hr₂ t
    ⟨hp.1, hp.2.1, hp.2.2.1⟩, fun {r} hr => ?_⟩
  have hKL : Metric.closedBall (0 : Vec 3) (δ / 4) ⊆ interior (Metric.closedBall (0 : Vec 3) (δ / 2)) :=
    (Metric.closedBall_subset_ball (by linarith : δ / 4 < δ / 2)).trans
      (interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball)
  have hsub_ball : Metric.closedBall (0 : Vec 3) (δ / 2) ⊆ Metric.ball (0 : Vec 3) δ :=
    Metric.closedBall_subset_ball (by linarith)
  have hfam : OnSet (Metric.closedBall (0 : Vec 3) (δ / 2))
      (fun (t : Set.Icc (-1 : ℝ) 1) (y : Vec 3) => (vacMetric3 y, vacK3Global δ r₂ hδ0 h2 t.1 y)) := by
    intro t x hx
    have hf0 := (vacK3_pair_family t.1 (hcb (Metric.ball_subset_closedBall (hsub_ball hx)))).reparam
      continuous_subtypeVal.continuousAt rfl
    refine hf0.congr ?_
    filter_upwards [Metric.isOpen_ball.mem_nhds (hsub_ball hx)] with y hy s
    exact Prod.ext rfl ((vacK3Global_properties hδ0 h2 hr₂ s.1).2.2.1 y
      (Metric.ball_subset_closedBall hy)).symm
  have haug_glob : ∀ (t : Set.Icc (-1 : ℝ) 1), ∀ x ∈ Metric.closedBall (0 : Vec 3) (δ / 2),
      AugNoKIDJet vacMetric3 (vacK3Global δ r₂ hδ0 h2 t.1) vacRows x := fun t x hx => by
    have hev : vacK3Global δ r₂ hδ0 h2 t.1 =ᶠ[𝓝 x] vacK3 t.1 :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (hsub_ball hx)) fun y hy =>
        (vacK3Global_properties hδ0 h2 hr₂ t.1).2.2.1 y (Metric.ball_subset_closedBall hy)
    have hp_ev : (fun y => (vacMetric3 y, vacK3Global δ r₂ hδ0 h2 t.1 y)) =ᶠ[𝓝 x]
        fun y => (vacMetric3 y, vacK3 t.1 y) := hev.mono fun y hy => Prod.ext rfl hy
    have hjet4 : jet 4 (fun y => (vacMetric3 y, vacK3Global δ r₂ hδ0 h2 t.1 y)) x =
        jet 4 (fun y => (vacMetric3 y, vacK3 t.1 y)) x :=
      funext fun j => (hp_ev.iteratedFDeriv ℝ j.val).self_of_nhds
    have hKreg_g : Reg (vacK3Global δ r₂ hδ0 h2 t.1) x :=
      Reg.of_global (vacK3Global_properties hδ0 h2 hr₂ t.1).1
    have hKreg_loc : Reg (vacK3 t.1) x := by
      filter_upwards [vacPatch3_isOpen.mem_nhds (hcb (Metric.ball_subset_closedBall (hsub_ball hx)))]
        with y hy
      exact vacK3_contDiffAt_patch t.1 hy
    have hdet_ne : (augMinor3 vacMetric3 (vacK3 t.1) vacRows x).det ≠ 0 := by
      rcases haug t.1 t.2 x (Metric.ball_subset_closedBall (hsub_ball hx)) with ⟨_, _, _, hd⟩
      exact hd
    refine ⟨isSymm_one, posDef_one, (vacK3Global_properties hδ0 h2 hr₂ t.1).2.1 x, ?_⟩
    rw [← augMinorJet4_jet vacRows (vacMetric3_isMetric.atPt x) hKreg_g, hjet4,
      augMinorJet4_jet vacRows (vacMetric3_isMetric.atPt x) hKreg_loc]
    exact hdet_ne
  obtain ⟨ε, hε, Hfam⟩ := aug_einstein_localized_family vacRows
    (isCompact_closedBall 0 (δ / 4)) (isCompact_closedBall 0 (δ / 2)) hKL
    (fun _ : Set.Icc (-1 : ℝ) 1 => vacMetric3_isMetric)
    (fun t : Set.Icc (-1 : ℝ) 1 => (vacK3Global_properties hδ0 h2 hr₂ t.1).1)
    (fun t : Set.Icc (-1 : ℝ) 1 => (vacK3Global_properties hδ0 h2 hr₂ t.1).2.1)
    hfam haug_glob hr
  refine ⟨ε, hε, fun {ρ J} hρ hJ hρo hJo hsm => ?_⟩
  obtain ⟨h, k, hh_cd, hk_cd, hh_off, hk_off, hh_sym, hk_sym, hmet, hsm_hk, heq, hstat, _⟩ :=
    Hfam hρ hJ hρo hJo hsm
  refine ⟨h, k, hh_cd, hk_cd, hh_off, hk_off, hh_sym, hk_sym, hmet, hsm_hk, heq,
    fun t x hx => ?_, hstat⟩
  have hvac := (vacK3Global_properties hδ0 h2 hr₂ t.1).2.2.2.2 x hx
  have hH0 : hamiltonian vacMetric3 (vacK3Global δ r₂ hδ0 h2 t.1) x = 0 := congrArg Prod.fst hvac
  have hM0 : momentum vacMetric3 (vacK3Global δ r₂ hδ0 h2 t.1) x = 0 := congrArg Prod.snd hvac
  rw [heq t x, hH0, hM0]; simp

end Gromov.Physics.Einstein.Augmented
end
