module

public import MassGap.AxisContinuum.Weak
public import MassGap.AxisContinuum.Translate
public import MassGap.ContinuumTarget.Spectrum

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open YMMassGap.ContinuumTarget

namespace YMMassGap.AxisContinuum

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {g : Gauge} {S : Sector H} {F : Fields g S} {T : Stress F} {P : Profiles}
  {N : ℕ} {U : Descent.Channel (H →L[ℝ] H) N} {s B M : ℝ} {x : H}

theorem translate_law (S : Sector H) (a : X) (x : H) : S.law (S.U a x) = S.law x := by
  have := S.finite x
  symm
  apply S.unique_law
  intro b
  rw [← S.fourier,← S.u_add,add_comm,S.u_add,(S.U a).inner_map_map]

theorem EnergyCuts.translate (C : EnergyCuts S U s) (hx : Axis.Low U x) (a : X) :
    Axis.Low U (S.U a x) := by
  intro j
  have he : ‖U.cut.P j (S.U a x)‖^2 = ‖S.U a x‖^2 := by
    rw [C,translate_law,← C,hx j, (S.U a).norm_map]
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [norm_sub_sq_real, projection_pair, he]
  ring

theorem constant_pair {y d : H}
    (hd : ∀ (v : F.D) (t : ℝ), HasDerivAt
      (fun z : ℝ => inner ℂ (v : H) (S.U (space z) y))
      (inner ℂ (v : H) (S.U (space t) d)) t)
    (hz : ∀ t, inner ℂ x (S.U (space t) d) = 0) (t : ℝ) :
    inner ℂ x (S.U (space t) y) = inner ℂ x y := by
  let A := {v : H | ‖inner ℂ v (S.U (space t) y) - inner ℂ v y‖ ≤
    ‖v - x‖ * ‖d‖ * ‖t‖}
  have closed : IsClosed A :=
    isClosed_le (by exact ((continuous_id.inner continuous_const).sub
      (continuous_id.inner continuous_const)).norm) (by fun_prop)
  have incl : (F.D : Set H) ⊆ A := by
    intro w hw
    let v : F.D := ⟨w,hw⟩
    let f (z : ℝ) := inner ℂ (v : H) (S.U (space z) y)
    have bound (z : ℝ) (_ : z ∈ univ) : ‖deriv f z‖ ≤ ‖w-x‖ * ‖d‖ := by
      rw [show deriv f z = _ from (hd v z).deriv]
      have h := norm_inner_le_norm (𝕜 := ℂ) (w - x) (S.U (space z) d)
      rw [inner_sub_left,hz,sub_zero,(S.U (space z)).norm_map] at h
      exact h
    have h := (convex_univ (𝕜 := ℝ)).norm_image_sub_le_of_norm_deriv_le
      (fun z _ => (hd v z).differentiableAt) bound (mem_univ 0) (mem_univ t)
    have h0 : space 0 = 0 := zero_smul _ _
    rw [h0,S.u_zero,sub_zero] at h
    exact h
  have he : ‖inner ℂ x (S.U (space t) y) - inner ℂ x y‖ ≤
      ‖x - x‖ * ‖d‖ * ‖t‖ := closure_minimal incl closed (F.dense x)
  simpa [sub_eq_zero] using he

theorem word_pair (m : Match T P U s) (test : U.BandTest B M) (vol : Volume T P)
    (hx : Axis.Low U x) (t : ℝ) {y : H} (hy : y ∈ compactStates F) :
    inner ℂ x (S.U (space t) y) = inner ℂ x y := by
  obtain ⟨A,a,hA,rfl⟩ := hy
  obtain ⟨n,L,f,hf,eq⟩ := hA.represent
  subst A
  refine constant_pair (translated_derivative F n L f) (fun u => ?_) t
  have e := (product_word F n L f hf).derivative_zero m test vol
    (m.cuts.translate hx (-(space u)))
  have ht := shift_pair (S := S) (space u) 0 x (tangent F n L f F.vacuum)
  rw [S.u_zero,add_zero] at ht
  exact ht.symm.trans e

theorem space_fixed (m : Match T P U s) (test : U.BandTest B M) (vol : Volume T P)
    (hx : Axis.Low U x) (t : ℝ) : S.U (space t) x = x := by
  let d := S.U (space t) x - x
  have h : ∀ y ∈ compactStates F, inner ℂ d y = 0 := by
    intro y hy
    have he := shift_pair (S := S) (space (-t)) 0 x y
    rw [S.u_zero,add_zero,word_pair m test vol hx _ hy] at he
    have hn : -(space (-t)) = space t := by simp [space]
    rw [hn] at he
    exact (inner_sub_left _ _ _).trans (sub_eq_zero.mpr he)
  have inc : (Submodule.span ℂ (compactStates F) : Set H) ⊆ {y | inner ℂ d y = 0} := by
    intro y hy
    change inner ℂ d y = 0
    induction hy using Submodule.span_induction with
    | mem y hy => exact h y hy
    | zero => exact inner_zero_right _
    | add _ _ _ _ ha hb => rw [inner_add_right,ha,hb,add_zero]
    | smul _ _ _ ha => rw [inner_smul_right,ha,mul_zero]
  have hc : IsClosed {y | inner ℂ d y = 0} :=
    isClosed_eq (continuous_const.inner continuous_id) continuous_const
  have hz : inner ℂ d d = 0 := closure_minimal inc hc (total F d)
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hz)

theorem gap_of_band (m : Match T P U s) (test : U.BandTest B M) (vol : Volume T P) :
    S.HasGap (s/2) :=
  gap F m.cuts m.positive fun _ => space_fixed m test vol

end YMMassGap.AxisContinuum
