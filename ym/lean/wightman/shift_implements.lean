import ShiftLocality

/-!
# The local time translation identity at finite radius

Specialize the published implementation law to constant Lorentz
path and unit time velocity. Every letter of the word uses the same
compact spacetime charge throughout the full interval of times.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open YangMills YangMills.Wilson YangMills.Reconstruction MeasureTheory Filter Set
open scoped Topology InnerProductSpace

namespace YMMassGap.Shift.OpenAI.Ward

open TubeWave Charge


open Metric
open scoped Matrix.Norms.Frobenius ComplexConjugate

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}
    {χ : T.Character} {H : HilbertSpace} {A : WightmanTheory H T.labels}
    (P : PhaseSource T χ H A)

def label (T : Hierarchy C) := minkowskiStress T timeAxis timeAxis

def Q (T : Hierarchy C) (A : WightmanTheory H T.labels) (n : ℕ) (s : ℝ) : Op A :=
  A.fields.field (label T) (wide n s)

theorem speed (y : Spacetime) (i : Axis) :
    affineVelocity (clock 1) 0 y i = if i = timeAxis then 1 else 0 := by
  simp [affineVelocity,clock,EuclideanSpace.single,PiLp.single_apply]

theorem only_time {n : ℕ} {s : ℝ} (J : Axis → TestFunction)
    (h : ∀ a x, J a x = (affineVelocity (clock 1) 0 x a : ℂ) *
      (sheet n (YangMills.spatial x) * shutter s (time x))) :
    (∑ b, A.fields.field (minkowskiStress T timeAxis b) (J b)) = Q T A n s := by
  have t : J timeAxis = wide n s := by
    ext x
    simp [h,speed,wide_val]
  rw [Finset.sum_eq_single timeAxis,t]
  · rfl
  · intro j _ hj
    have e : J j = 0 := by ext x; simp [h,speed,hj]
    rw [e,map_zero]
  · simp

theorem only_test (l : T.labels.carrier) (f : TestFunction) (D : Axis → TestFunction)
    (h : ∀ a x, D a x = -Maxwell.partialD a
      (fun y => (affineVelocity (clock 1) 0 y a : ℂ)*f y) x) :
    (∑ a, A.fields.field l (D a)) = A.fields.field l (delta (clock 1) f) := by
  have t : D timeAxis = delta (clock 1) f := by
    ext x
    simp [h,speed,Maxwell.partialD,delta_at]
    rfl
  rw [Finset.sum_eq_single timeAxis,t]
  · intro j _ hj
    have e : D j = 0 := by ext x; simp [h,speed,hj,Maxwell.partialD]
    rw [e,map_zero]
  · simp

include P in
theorem letter_charge (recon : T.Reconstructed) (ward : ContinuedStress T A)
    {R s : ℝ} {n : ℕ} (hn : 0 < (n:ℝ)) (hs : |s| ≤ n-(2*R+5))
    (l : T.labels.carrier) (f : TestFunction) (hf : tsupport f ⊆ closedBall 0 R) :
    Complex.I • ((Q T A n s).comp (A.fields.field l f) -
      (A.fields.field l f).comp (Q T A n s)) = A.fields.field l (delta (clock 1) f) := by
  obtain ⟨⟨d,B⟩,rfl⟩ := recon.covers l
  obtain ⟨W,Wdot,we,wd,act⟩ := ward.implements d B (fun _ => boost 0) boost_zero 0
    (hasDerivAt_const _ _) (clock 1)
  have id : A.poincare.coordinates.symm (boost 0,0) = 1 := by
    apply A.poincare.coordinates.injective
    rw [A.poincare.coordinates.apply_symm_apply]
    exact Prod.ext (Subtype.ext (boost_zero.trans A.poincare.identityCoordinates.1.symm))
      A.poincare.identityCoordinates.2.symm
  have e : W = fun _ => B := funext fun τ =>
    recon.injective d ((we τ).trans (by rw [id,P.axioms.w2.labelIdentity]))
  rw [e] at wd
  have z : Wdot = 0 := wd.unique (hasDerivAt_const _ _)
  have real (t : ℝ) : ((shutter s t).re : ℂ) = shutter s t := by simp [shutter_val]
  obtain ⟨J,D,hJ,hD,u⟩ := act (closedBall 0 R) (isCompact_closedBall _ _) (shutter s)
    (shutter_compact _) real (shutter_one _) (sheet n) (sheet_compact _)
    ⟨0,n,hn,sheet_one n,fun _ hx hfar _ hz => exterior hs hx hfar hz⟩ f hf
  dsimp only at u
  rw [only_time J hJ,only_test _ f D hD,z,map_zero,map_zero,LinearMap.zero_apply,zero_add] at u
  exact u

include P in
theorem local_charge (recon : T.Reconstructed) (ward : ContinuedStress T A)
    {R s : ℝ} {n : ℕ} (hn : 0 < (n:ℝ)) (hs : |s| ≤ n-(2*R+5))
    (w : Word T.labels) (hw : near R w) :
    Complex.I • ((Q T A n s).comp (op A w) - (op A w).comp (Q T A n s)) =
      dop A (clock 1) w := by
  induction w with
  | nil => simp [op,dop]
  | cons a w ih =>
    have l := letter_charge P recon ward hn hs a.1 a.2 (hw _ List.mem_cons_self)
    have r := ih (fun _ h => hw _ (List.mem_cons_of_mem _ h))
    rw [op,dop,← l,← r,LinearMap.smul_comp,LinearMap.comp_smul,
      LinearMap.sub_comp,LinearMap.comp_sub]
    simp only [LinearMap.comp_assoc,smul_sub]
    abel

include P in
theorem Q_star (n : ℕ) (s : ℝ) (u v : A.fields.domain) :
    ⟪(Q T A n s u).val,v.val⟫_ℂ = ⟪u.val,(Q T A n s v).val⟫_ℂ := by
  have e : conjugateTest (wide n s) = wide n s := by
    ext x
    change conj (wide n s x) = _
    rw [wide_val,sheet_val,shutter_val,map_mul,Complex.conj_ofReal,Complex.conj_ofReal]
  unfold Q label
  rw [P.axioms.w1.adjoint,P.stressAdjoint,e]

end YMMassGap.Shift.OpenAI.Ward
