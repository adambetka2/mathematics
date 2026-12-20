module

public import ym_mass_gap.entropy.prediction

/-! Transport around one square bounds the color commutator. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Real
open YMMassGap.MasterAssembly.SU2SchwingerDyson
namespace YMMassGap.LinkRotation

/-- Half the squared chord between p and the parallel transport of q. -/
def jump (g p q : SU2) := 1 - SU2.normTrace (g*q*g⁻¹*p⁻¹)

theorem chord (p q : SU2) :
    2*(1 - SU2.normTrace (p*q⁻¹)) = qnormSq (p.1-q.1) := by
  rw [← qdot_su2_eq_normTrace_mul_inv]
  have e := qnormSq_su2 p
  have f := qnormSq_su2 q
  simp only [qnormSq,qdot,Pi.sub_apply] at *
  linarith only [e,f]

theorem join (g h p q r : SU2) :
    jump (g*h) p r ≤ 2*(jump g p q + jump h q r) := by
  let a := (g*h)*r*(g*h)⁻¹
  let b := g*q*g⁻¹
  have step : SU2.normTrace (h*r*h⁻¹*q⁻¹) = SU2.normTrace (a*b⁻¹) := by
    rw [← SU2.normTrace_conj g (h*r*h⁻¹*q⁻¹)]
    congr 1
    unfold a b
    group
  unfold jump
  rw [step]
  have t : 0 ≤ qnormSq ((a.1-b.1)-(b.1-p.1)) := qnormSq_nonneg _
  have bound : qnormSq (a.1-p.1) ≤ 2*(qnormSq (a.1-b.1)+qnormSq (b.1-p.1)) := by
    simp only [qnormSq,qdot,Pi.sub_apply] at *
    linarith only [t]
  change 1-SU2.normTrace (a*p⁻¹) ≤ 2*((1-SU2.normTrace (b*p⁻¹))+(1-SU2.normTrace (a*b⁻¹)))
  linarith only [bound,chord a p,chord b p,chord a b]

theorem reverse (g p q : SU2) : jump g⁻¹ q p = jump g p q := by
  unfold jump
  rw [← SU2.normTrace_conj g (g⁻¹*p*(g⁻¹)⁻¹*q⁻¹),← SU2.normTrace_inv (g*q*g⁻¹*p⁻¹)]
  congr 2
  group

theorem square (g h j k p q r s : SU2) :
    2*torque (g*h*j⁻¹*k⁻¹) p.1 ≤
      4*(jump g p q + jump h q r + jump j s r + jump k p s) := by
  have one := join (g*h) (j⁻¹*k⁻¹) p r p
  have two := join g h p q r
  have three := join j⁻¹ k⁻¹ r s p
  rw [reverse,reverse] at three
  rw [← mul_assoc, jump,commutator,cross] at one
  linarith only [one,two,three]

variable {L T : ℕ} [NeZero L] [NeZero T]

/-- Field values p,q,r,s are listed around the square starting at x.
The last two edges have been turned back to positive coordinate directions. -/
def strain (x : Site4 L T) (U : Config4 L T) (p q r s : SU2) :=
  jump (U (x,0)) p q + jump (U (stepSite4 x 0,1)) q r +
  jump (U (stepSite4 x 1,0)) s r + jump (U (x,1)) p s

theorem transport (hL : 2 ≤ L) (hT : 2 ≤ T) {b : ℝ} (hb : 0 ≤ b)
    (x : Site4 L T) (p q r s : Config4 L T → SU2)
    (cp : Continuous p) (cq : Continuous q) (cr : Continuous r) (cs : Continuous s)
    (a : Config4 L T → Fin 4 → ℝ) (ca : Continuous a)
    (blind : ∀ h U, a (singleLinkMul (x,0) h U) = a U) :
    wilsonExpect4 L T b (fun U => imag (p U)) ≤
      wilsonExpect4 L T b (fun U =>
        4*loss b*strain x U (p U) (q U) (r U) (s U) +
        (2*loss b+2)*sizeSq ((p U).1 - a U)) := by
  have cv : Continuous (fun U => (p U).1) := continuous_subtypeVal.comp cp
  refine (prediction hL hT hb x _ _ cv ca blind).trans ?_
  unfold wilsonExpect4
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (wilsonPartition4_pos L T b).le)
  have cw : Continuous (fun U : Config4 L T => wilsonWeight4 b U) :=
    (continuous_wilsonAction4 b).rexp
  have ct : Continuous (fun U => torque (plaquetteHol4 U x 0 1) (p U).1) := by
    have d (i) := (continuous_su2_coord i).comp
      (continuous_plaquetteHol4 (L := L) (T := T) x 0 1)
    have m (i j) := (((d i).mul ((continuous_apply j).comp cv)).sub
      ((d j).mul ((continuous_apply i).comp cv))).pow 2
    exact ((m 1 2).add (m 2 3)).add (m 3 1)
  have ce : Continuous (fun U => sizeSq ((p U).1 - a U)) := by
    have m (i) := ((continuous_apply i).comp (cv.sub ca)).pow 2
    exact ((m 1).add (m 2)).add (m 3)
  have cj : Continuous (fun U => strain x U (p U) (q U) (r U) (s U)) := by
    unfold strain jump
    have := SU2.continuous_normTrace
    fun_prop
  have int {f : Config4 L T → ℝ} (c : Continuous f) :
      Integrable (fun U => f U * wilsonWeight4 b U) (configHaar4 L T) :=
    (c.mul cw).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine integral_mono (int ?_) (int ?_) fun U => ?_
  · exact (continuous_const.mul ct).add (continuous_const.mul ce)
  · exact (continuous_const.mul cj).add (continuous_const.mul ce)
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  have h : 2*torque (plaquetteHol4 U x 0 1) (p U).1 ≤
      4*strain x U (p U) (q U) (r U) (s U) := square _ _ _ _ _ _ _ _
  linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ loss b by unfold loss; positivity)]

end YMMassGap.LinkRotation
