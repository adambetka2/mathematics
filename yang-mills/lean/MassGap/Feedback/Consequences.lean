module

public import MassGap.Feedback.Rigidity

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Topology Real
open scoped RealInnerProductSpace
namespace YMMassGap.Feedback

section Physical
variable {C : ContinuousOSSystem} {D : ℕ → DiscreteOSSystem} {a η : ℕ → ℝ}
  {Ω : ℕ → Type*} {B : ∀ i, MeasurableSpace (Ω i)} [m : ∀ i, MeasurableSpace (Ω i)]
  {μ : ∀ i, Measure (Ω i)} [∀ i, Fact (B i ≤ m i)]
  (h : Survival.Scaling C D a)
  (W : ∀ i, Window (D i) (Ω i) (B i) (μ i))
  (hf : ∀ i, (W i).Flexible (η i)) (hp : ∀ i, 0 < η i) (hl : ∀ i, η i < 1)

include h hf hp hl

theorem physical_gap {δ : ℝ} (hd : 0 < δ)
    (ht : ∃ᶠ i in atTop, δ * a i ≤ η i) :
    HasContinuousGap (osContSemigroup C) (osContVac C) δ :=
  Survival.of_frequent h (fun i => (W i).gap (hf i) (hp i) (hl i)) hd
    (ht.mono fun i hi => hi.trans (energy_ge (hp i) (hl i)))

theorem linearly_small (hs : Survival.Survives C) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ i in atTop, η i < L*a i := by
  obtain ⟨L,hL,hb⟩ := Survival.bounded_rate h
    (fun i => (W i).gap (hf i) (hp i) (hl i)) hs
  exact ⟨L,hL,hb.mono fun i hi => lt_of_le_of_lt (energy_ge (hp i) (hl i)) hi⟩

end Physical

section Lattice
variable {L T : ℕ} [NeZero L] [NeZero T] {b : ℝ}

theorem influence (hb : 0 < b) (e f : Link4 L T) (hne : f ≠ e)
    (U V : Config4 L T) (he : ∀ z, z ≠ f → U z = V z)
    (g : SU2 → ℝ) (hg : Measurable g) (hr : ∀ x, g x ∈ Set.Icc (0:ℝ) 1) :
    |singleLinkCond (wilsonAction4 b) e (fun A => g (A e)) U -
      singleLinkCond (wilsonAction4 b) e (fun A => g (A e)) V| ≤
      wilson4DMatrix (b/4) e f := by
  let v (i : Link4 L T) : ℝ := if i = e then 1 else 0
  have hv : IsLinkLip (fun A : Config4 L T => g (A e)) v := by
    refine ⟨fun i => by unfold v; split <;> norm_num,?_⟩
    intro X Y z hz
    unfold v
    split
    · obtain ⟨hx,hx'⟩ := hr (X e)
      obtain ⟨hy,hy'⟩ := hr (Y e)
      rw [abs_le]
      constructor <;> linarith
    · next h => simp [hz e (Ne.symm h)]
  have hs : ∃ r : ℝ, ∀ U : Config4 L T, |wilsonAction4 b U| ≤ r := by
    rw [wilsonAction4_eq_weighted]
    exact bounded_wilsonWeightedAction4 _
  have ha :
      HasSingleLinkVarBound (wilsonAction4 b) (fun i j => 4 * wilson4DMatrix (b/4) i j) e := by
    simp_rw [Slab.matrix_four]
    rw [wilsonAction4_eq_weighted]
    exact hasSingleLinkVarBound_wilsonWeightedAction4 (fun _ _ => by rw [abs_of_pos hb]) e
  have hu := Slab.update_four (continuous_wilsonAction4 b).measurable hs
    (hg.comp (measurable_pi_apply e))
    ⟨1,fun X => (abs_of_nonneg (hr (X e)).1).le.trans (hr _).2⟩ hv
    (wilson4DMatrix_nonneg (show 0 ≤ b/4 by positivity) e) ha
  simpa only [dobrushinUpdate,v,hne,↓reduceIte,mul_one,zero_add,Function.comp_def] using
    hu.2 U V f he

theorem wilson_norm {b : ℝ} (hb : 0 < b ∧ b < 1 / 72) (n : ℕ)
    {x : OSHilbert (wilson4DInfiniteOS b hb)}
    (hx : ⟪x,osVac (wilson4DInfiniteOS b hb)⟫ = 0) :
    ‖(osTransfer (wilson4DInfiniteOS b hb))^[n] x‖ ≤ exp (-rate b)^n * ‖x‖ ∧
    exp (-rate b) < 2*b := by
  refine ⟨?_,improved hb.1 hb.2⟩
  have h := hasTransferGap_iter_norm (wilson_gap hb).1 n hx
  rwa [mul_comm (-rate b),Real.exp_natCast_mul] at h

theorem wilson_rayleigh {b : ℝ} (hb : 0 < b ∧ b < 1 / 72)
    {x : OSHilbert (wilson4DInfiniteOS b hb)}
    (hx : ⟪x,osVac (wilson4DInfiniteOS b hb)⟫ = 0) :
    ⟪x,osTransfer (wilson4DInfiniteOS b hb) x⟫ ≤ (2*b)*‖x‖^2 :=
  ((wilson_gap hb).1.2.2.2.2.2.2 x hx).trans
    (mul_le_mul_of_nonneg_right (improved hb.1 hb.2).le (sq_nonneg _))

end Lattice
end YMMassGap.Feedback
