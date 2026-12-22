module

public import MassGap.Response.Signs

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Real Filter Topology MeasureTheory
open scoped RealInnerProductSpace
namespace YMMassGap.Crossing

variable {X E : Type*} [TopologicalSpace X] [CompactSpace X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure Jet (l : X → ℝ) (d : X → E) (T : X → E →L[ℝ] E) : Prop where
  value : Continuous l
  gradient : Continuous d
  hessian : Continuous T
  paths : ∀ x v, ∃ c : ℝ → X, c 0 = x ∧
    HasDerivAt (fun t => l (c t)) ⟪d x,v⟫ 0 ∧
    HasDerivAt (fun t => ‖d (c t)‖^2) (-⟪T x (d x),v⟫) 0

variable {l : X → ℝ} {d : X → E} {T : X → E →L[ℝ] E}

theorem peak (J : Jet l d T) (y : X) {s w : ℝ}
    (osc : ∀ x, |l x-l y| ≤ w) (budget : |s| * w < ‖d y‖^2) :
    ∃ x, 0 < ‖d x‖^2 ∧ T x (d x) = s • d x ∧
      ∀ z, ‖d z‖^2+s*l z ≤ ‖d x‖^2+s*l x := by
  let W z := ‖d z‖^2+s*l z
  have hc : Continuous W := (J.gradient.norm.pow 2).add (continuous_const.mul J.value)
  obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMaxOn (show (univ : Set X).Nonempty from
    ⟨y,mem_univ _⟩) hc.continuousOn
  have hxy : ‖d y‖^2+s*l y ≤ ‖d x‖^2+s*l x := hx (mem_univ y)
  have he : s*(l x-l y) < ‖d y‖^2 := by
    refine lt_of_le_of_lt (le_abs_self _) ?_
    rw [abs_mul]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (osc x) (abs_nonneg s)) budget
  refine ⟨x,by linarith only [he,hxy],?_,fun z => hx (mem_univ z)⟩
  have hi (v : E) : ⟪T x (d x) - s • d x,v⟫ = 0 := by
    obtain ⟨c,hc₀,hl,hg⟩ := J.paths x v
    have hm : IsLocalMax (fun t => W (c t)) 0 := by
      refine Eventually.of_forall fun t => ?_
      change W (c t) ≤ W (c 0)
      rw [hc₀]
      exact hx (mem_univ _)
    have h := hm.hasDerivAt_eq_zero (hg.add (hl.const_mul s))
    rw [inner_sub_left,real_inner_smul_left]
    linarith only [h]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (hi _))

theorem zero_peak (J : Jet l d T) (y : X) (h : d y ≠ 0) :
    ∃ x, 0 < ‖d x‖^2 ∧ T x (d x) = 0 ∧ ∀ z, ‖d z‖^2 ≤ ‖d x‖^2 := by
  obtain ⟨w,hw⟩ := (isCompact_univ.image
    ((J.value.sub (continuous_const (y := l y))).abs)).bddAbove
  have ho : ∀ x, |l x-l y| ≤ w := fun x => hw ⟨x,mem_univ _,rfl⟩
  simpa using peak J y (s:=0) ho (by simpa using pow_pos (norm_pos_iff.mpr h) 2)

end YMMassGap.Crossing
