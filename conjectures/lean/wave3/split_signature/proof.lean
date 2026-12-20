module
public import wave3.split_signature.statement
@[expose] public section
noncomputable section
namespace Wave3.Split
open Module
open scoped RealInnerProductSpace
variable {E G P N : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup P] [InnerProductSpace ℝ P]
  [NormedAddCommGroup N] [InnerProductSpace ℝ N]

variable {U : Set (E × G)} {Q : E → G →L[ℝ] ℝ} {A : E × G → P} {C : E × G → N}
  {x : E × G}

lemma Rule.parts (h : Rule U Q A C) (hx : x ∈ U) (v : E) (hv : v ≠ 0) (u : G) :
    B (fderiv ℝ A x (v,0)) (fderiv ℝ C x (v,0))
      (fderiv ℝ A x (0,u)) (fderiv ℝ C x (0,u)) = 0 ∧
    B (fderiv ℝ A x (0,u)) (fderiv ℝ C x (0,u))
      (fderiv ℝ A x (0,u)) (fderiv ℝ C x (0,u)) = 0 := by
  have a := h.metric x hx v hv u
  have b := h.metric x hx v hv (-u)
  have c := h.metric x hx v hv 0
  rw [show (v,u) = (v,0)+(0,u) by simp] at a
  rw [show (v,-u) = (v,0)-(0,u) by simp] at b
  simp only [B,map_add,map_sub,inner_add_left,inner_add_right,inner_sub_left,inner_sub_right] at *
  rw [← real_inner_comm (fderiv ℝ A x (0,u)) (fderiv ℝ A x (v,0)),
    ← real_inner_comm (fderiv ℝ C x (0,u)) (fderiv ℝ C x (v,0))] at a b
  constructor <;> linarith

abbrev d (A : E × G → P) (v : E × G) (x : E × G) := fderiv ℝ A x v
lemma dd (ha : ContDiffAt ℝ 2 A x) (v w : E × G) :
    DifferentiableAt ℝ (d A v) x ∧
    fderiv ℝ (d A v) x w = fderiv ℝ (fderiv ℝ A) x w v := by
  have hg := (ha.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have hd := hg.hasFDerivAt.clm_apply (hasFDerivAt_const (𝕜 := ℝ) v x)
  exact ⟨hd.differentiableAt,by unfold d; rw [hd.fderiv]; simp⟩

def gram (A : E × G → P) (C : E × G → N) (v w x : E × G) :=
  B (d A v x) (d C v x) (d A w x) (d C w x)

lemma diff (h : Rule U Q A C) (hx : x ∈ U) (v w t : E × G) :
    fderiv ℝ (gram A C v w) x t =
      (⟪d A v x,fderiv ℝ (fderiv ℝ A) x t w⟫ + ⟪fderiv ℝ (fderiv ℝ A) x t v,d A w x⟫) -
      (⟪d C v x,fderiv ℝ (fderiv ℝ C) x t w⟫ + ⟪fderiv ℝ (fderiv ℝ C) x t v,d C w x⟫) := by
  have a := dd (h.plus x hx)
  have b := dd (h.minus x hx)
  unfold gram B
  rw [fderiv_fun_sub ((a v t).1.inner ℝ (a w t).1) ((b v t).1.inner ℝ (b w t).1)]
  change fderiv ℝ (fun y => ⟪d A v y,d A w y⟫) x t - fderiv ℝ (fun y => ⟪d C v y,d C w y⟫) x t = _
  rw [fderiv_inner_apply ℝ (a v t).1 (a w t).1,
    fderiv_inner_apply ℝ (b v t).1 (b w t).1,(a v t).2,(a w t).2,(b v t).2,(b w t).2]

lemma Rule.vertical (h : Rule U Q A C) (hx : x ∈ U) (u : G)
    (ha : d A (0,u) x = 0) (hc : d C (0,u) x = 0) : u = 0 := by
  apply h.separates
  intro v hv
  let V : E × G := (v,0)
  let W : E × G := (0,u)
  let L := (Q v).comp (ContinuousLinearMap.snd ℝ E G)
  have he : gram A C V V =ᶠ[nhds x] L := by
    filter_upwards [h.domain.mem_nhds hx] with y hy
    exact h.metric y hy v hv 0
  have he' : gram A C V W =ᶠ[nhds x] fun _ => (0:ℝ) := by
    filter_upwards [h.domain.mem_nhds hx] with y hy
    exact (h.parts hy v hv u).1
  have a := diff h hx V V W
  have b := diff h hx V W V
  rw [he.fderiv_eq,L.fderiv, (h.plus x hx).isSymmSndFDerivAt (by norm_num) W V,
    (h.minus x hx).isSymmSndFDerivAt (by norm_num) W V,
    real_inner_comm (d A V x),real_inner_comm (d C V x)] at a
  change Q v u = _ at a
  rw [he'.fderiv_eq,fderiv_const_apply,ha,hc,inner_zero_right,inner_zero_right] at b
  simp at b
  linarith

theorem obstruction [Nontrivial E] [FiniteDimensional ℝ E] [FiniteDimensional ℝ G]
    [FiniteDimensional ℝ P] [FiniteDimensional ℝ N] : Bound E G P N := by
  rintro U Q A C ⟨x,hx⟩ h
  obtain ⟨v,hv⟩ := exists_ne (0:E)
  have null (u : G) := (h.parts hx v hv u).2
  let L := (fderiv ℝ C x).toLinearMap.comp (LinearMap.inr ℝ E G)
  have inj : Function.Injective L := by
    apply (injective_iff_map_eq_zero _).2
    intro u hu
    change fderiv ℝ C x (0,u) = 0 at hu
    apply h.vertical hx u _ hu
    have e := null u
    simpa [B,hu,d] using e
  have pos : Function.Injective (fderiv ℝ A x).toLinearMap := by
    apply (injective_iff_map_eq_zero _).2
    rintro ⟨w,u⟩ hw
    change fderiv ℝ A x (w,u) = 0 at hw
    by_cases hw' : w = 0
    · subst w
      have e := null u
      have k : fderiv ℝ C x (0,u) = 0 := by simpa [B,hw] using e
      rw [h.vertical hx u hw k]
      rfl
    have e := h.metric x hx w hw' u
    simp only [B,hw,inner_zero_left] at e
    linarith [h.pos x hx w hw',real_inner_self_nonneg (x := fderiv ℝ C x (w,u))]
  exact ⟨LinearMap.finrank_le_finrank_of_injective inj,by
    simpa [Module.finrank_prod] using LinearMap.finrank_le_finrank_of_injective pos⟩
end Wave3.Split
