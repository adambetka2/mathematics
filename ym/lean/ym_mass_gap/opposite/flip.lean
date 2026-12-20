module

public import ym_mass_gap.opposite.harnack

/-! Flipping one unobserved temporal link forces at least one of the
two spatial prediction fields away from the boundary. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open MeasureTheory Real
open Gromov.Quantum.ThermalScale YMMassGap.RigidityStep
open YMMassGap.MasterAssembly.SU2SchwingerDyson

namespace YMMassGap.Opposite.Field

variable {L T : ℕ} [NeZero L] [NeZero T]
  (e : Link4 L T) (U : Config4 L T)

def flip (U : Config4 L T) := singleLinkMul (e.1,3) SU2.negOne U
def arm (U : Config4 L T) := fwdStaple4 U e.1 e.2 3

theorem flip_sum (hL : 2 ≤ L) (hT : 2 ≤ T) (sp : e.2 ≠ 3) :
    stapleSum4 (flip e U) e = stapleSum4 U e - (fun i => 2*(arm e U).1 i) := by
  have far : backSite4 e.1 3 ≠ e.1 := by
    intro eq
    have d := stepSite4_backSite4 e.1 3
    rw [eq] at d
    exact stepSite4_ne_self hL hT _ _ d
  have diff : stepSite4 (backSite4 e.1 3) e.2 ≠ e.1 := by
    intro eq
    apply far
    have a : (stepSite4 (backSite4 e.1 3) e.2).2.2.2 = (backSite4 e.1 3).2.2.2 := by
      generalize e.2 = μ at *
      fin_cases μ <;> first | rfl | contradiction
    rw [eq] at a
    exact Prod.ext rfl (Prod.ext rfl (Prod.ext rfl a.symm))
  have same (ν : Fin 4) (ne : ν ≠ 3) :
      fwdStaple4 (flip e U) e.1 e.2 ν = fwdStaple4 U e.1 e.2 ν ∧
      bwdStaple4 (flip e U) e.1 e.2 ν = bwdStaple4 U e.1 e.2 ν := by
    simp [fwdStaple4,bwdStaple4,flip,singleLinkMul,ne,sp]
  have f : fwdStaple4 (flip e U) e.1 e.2 3 = SU2.negOne * arm e U := by
    simp [fwdStaple4,arm,flip,singleLinkMul,stepSite4_ne_self hL hT,sp,mul_assoc]
  have g : bwdStaple4 (flip e U) e.1 e.2 3 = bwdStaple4 U e.1 e.2 3 := by
    simp [bwdStaple4,flip,singleLinkMul,far,diff,sp]
  let S := Finset.univ.filter (fun ν : Fin 4 => ν ≠ e.2)
  have mem : (3:Fin 4) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,sp.symm⟩
  funext k
  unfold stapleSum4
  rw [Pi.sub_apply,← Finset.add_sum_erase S _ mem,← Finset.add_sum_erase S _ mem,f,g,
    SU2.negOne_mul_coord]
  have h := Finset.sum_congr (s₁:=S.erase 3) (s₂:=S.erase 3) rfl
    (fun ν hn => congrArg₂ (· + ·)
      (congrArg (fun z : SU2 => z.1 k) (same ν (Finset.mem_erase.mp hn).1).1)
      (congrArg (fun z : SU2 => z.1 k) (same ν (Finset.mem_erase.mp hn).1).2))
  rw [h]
  unfold arm
  ring

theorem five (sp : e.2 ≠ 3) : qnormSq (stapleSum4 U e - (arm e U).1) ≤ 25 := by
  let v := stapleSum4 U e - (arm e U).1
  obtain ⟨a,ha⟩ := axis_exists v
  have proj : qdot a.1 v = len v := by
    calc
      _ = qdot a.1 (axis (len v) a) := by rw [ha]
      _ = len v * qnormSq a.1 := by unfold qnormSq qdot axis; ring
      _ = _ := by rw [qnormSq_su2,mul_one]
  let S := Finset.univ.filter (fun ν : Fin 4 => ν ≠ e.2)
  have mem : (3:Fin 4) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,sp.symm⟩
  have card : S.card = 3 := by
    unfold S
    generalize e.2 = μ
    fin_cases μ <;> decide
  have l (g : SU2) : qdot a.1 g.1 ≤ 1 := by
    rw [qdot_su2_eq_normTrace_mul_inv]
    exact (abs_le.mp (SU2.abs_normTrace_le_one _)).2
  have eq : qdot a.1 v = qdot a.1 (stapleSum4 U e)-qdot a.1 (arm e U).1 := by
    simp only [v,qdot,Pi.sub_apply];ring
  have h : len v ≤ 5 := by
    rw [← proj,eq]
    unfold stapleSum4
    rw [qdot_sum_right,← Finset.add_sum_erase S _ mem,qdot_add_right]
    have s := Finset.sum_le_sum (s:=S.erase 3) fun ν _ => add_le_add
      (l (fwdStaple4 U e.1 e.2 ν)) (l (bwdStaple4 U e.1 e.2 ν))
    rw [Finset.sum_const,Finset.card_erase_of_mem mem,card] at s
    simp_rw [qdot_add_right]
    unfold arm
    norm_num at s
    linarith [l (bwdStaple4 U e.1 e.2 3)]
  change qnormSq v ≤ _
  nlinarith [len_sq v,len_nn v]


theorem alternative (hL : 2 ≤ L) (hT : 2 ≤ T) (sp : e.2 ≠ 3) {b : ℝ} (hb : 3 ≤ |b|) :
    len (external b e U) + 2 ≤ 6*|b| ∨ len (external b e (flip e U)) + 2 ≤ 6*|b| := by
  have one (V : Config4 L T) (h : qnormSq (stapleSum4 V e) ≤ 26) :
      len (external b e V) + 2 ≤ 6*|b| := by
    have eq : qnormSq (external b e V) = b^2 * qnormSq (stapleSum4 V e) := by
      unfold external qnormSq qdot
      ring
    have z : len (external b e V) ≤ 16/3*|b| := by
      rw [len,eq]
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity,?_⟩
      rw [mul_pow,sq_abs]
      linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg b),sq_nonneg b]
    linarith
  have eq : qnormSq (stapleSum4 U e)+qnormSq (stapleSum4 (flip e U) e) =
      2*qnormSq (stapleSum4 U e-(arm e U).1)+2*qnormSq (arm e U).1 := by
    rw [flip_sum e U hL hT sp]
    simp only [qnormSq,qdot,Pi.sub_apply]
    ring
  by_cases h : qnormSq (stapleSum4 U e) ≤ 26
  · exact Or.inl (one U h)
  · exact Or.inr (one _ (by linarith [five e U sp,qnormSq_su2 (arm e U)]))

lemma flip_weight (hL : 2 ≤ L) (hT : 2 ≤ T) (b : ℝ) :
    exp (-(12*|b|))*wilsonWeight4 b U ≤ wilsonWeight4 b (flip e U) := by
  let d : Link4 L T := (e.1,3)
  have bd (g : SU2) : |qdot g.1 (stapleSum4 U d)| ≤ 6 := by
    have h := qdot_sq_le g.1 (stapleSum4 U d)
    rw [qnormSq_su2] at h
    exact abs_le.mpr ⟨by nlinarith [qnormSq_stapleSum4_le U d],
      by nlinarith [qnormSq_stapleSum4_le U d]⟩
  have u (g : SU2) : |b*qdot g.1 (stapleSum4 U d)| ≤ |b| * 6 := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (bd g) (abs_nonneg _)
  have scale (W : Config4 L T) : wilsonAction4 b W = b * wilsonAction4 1 W := by
    simp [wilsonAction4]
  unfold wilsonWeight4 flip
  rw [← exp_add,exp_le_exp,scale,scale,wilsonAction4_singleLinkMul hL hT]
  unfold linkPlaqSum4
  unfold d at u
  linarith only [(abs_le.mp (u (SU2.negOne*U (e.1,3)))).1,(abs_le.mp (u (U (e.1,3)))).2]

omit [NeZero L] [NeZero T] in
lemma flip_integral (H : Config4 L T → ℝ) :
    (∫ U, H (flip e U) ∂configHaar4 L T) = ∫ U, H U ∂configHaar4 L T := by
  have h := (measurePreserving_singleLinkMulEquiv (e.1,3) SU2.negOne).integral_comp' H
  simpa only [singleLinkMulEquiv_apply,flip] using h

end YMMassGap.Opposite.Field
