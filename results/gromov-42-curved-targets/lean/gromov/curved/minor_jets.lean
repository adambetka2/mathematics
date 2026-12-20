module

public import gromov.curved.minor_scan

@[expose] public section

/-! Prescribe cubic jets to move the contracted derivative while leaving the entire two-jet fixed. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets

namespace Gromov.Curved.Minor

variable {n q : ℕ}

open Gromov.Jets Gromov.Jets.RealChart Gromov.Universal

open Gromov.Curved.FreeMap

variable {ι : Type} [Fintype ι] {O : Set (R n)} {p : O} {K : Correction q}
    {X : Fields p q} {Y : ι → Fields p q} {u : Params ι} {x : R n}

lemma realize {hO : IsOpen O} (hY : Rich hO Y) (X : Fields p q)
    (u : Params ι) (x : R n) (hx : x ∈ O) (f : MI n → R q) :
    ∃ v : Params ι, ∀ t : ℝ,
      raw hO X Y (u + t • v,x) = raw hO X Y (u,x) + t • (fun a => f (FreeMap.code a)) ∧
      ∀ d : R n, spatial (raw hO X Y) (u + t • v,x) d =
        spatial (raw hO X Y) (u,x) d + t • response f d := by
  obtain ⟨v,hv⟩ := hY ⟨x,hx⟩ f
  refine ⟨v,fun t => ⟨?_,?_⟩⟩
  · funext a r
    have hh := hv (FreeMap.code a) ((code_deg a).trans (by decide)) r
    have he : retract p x = ⟨x,hx⟩ := by simp [retract,hx]
    simp only [raw,FreeMap.pack,map_add,map_smul,he,hh,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_assoc]
  intro d
  have he (i : Fin n) (a : Option (Tag n)) (r : Fin q) :
      spatial (raw hO X Y) (u+t • v,x) (basisVector i) a r =
        spatial (raw hO X Y) (u,x) (basisVector i) a r +
        t * f (FreeMap.code a + unitMI i) r := by
    have h := hv (FreeMap.code a + unitMI i) (by rw [deg_step]; exact Nat.succ_le_succ (code_deg a)) r
    rw [spatial_sample hO X Y _ ⟨x,hx⟩,spatial_sample hO X Y u ⟨x,hx⟩]
    simp only [map_add,map_smul,h,smul_eq_mul,add_assoc]
  funext a r
  conv_lhs => rw [← basis_sum d]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  conv_rhs => lhs; rw [← basis_sum d]
  simp only [response,map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    he,mul_add,Finset.sum_add_distrib,Finset.mul_sum,mul_left_comm _ t]

lemma raw_onto {hO : IsOpen O} (hY : Rich hO Y) (X : Fields p q)
    (u : Params ι) (x : R n) (hx : x ∈ O) (z : Packet n q) :
    ∃ v : Params ι, ∀ t : ℝ, raw hO X Y (u+t • v,x) = raw hO X Y (u,x) + t • z := by
  let f := fun a => z (Function.invFun (@FreeMap.code n) a)
  obtain ⟨v,hv⟩ := realize hY X u x hx f
  exact ⟨v,fun t => by simpa [f,Function.leftInverse_invFun code_inj _] using (hv t).1⟩

lemma onto {hO : IsOpen O} (hY : Rich hO Y) (hK : Regular K) (X : Fields p q)
    (u : Params ι) (x : R n) (hx : x ∈ O) :
    Function.Surjective (fderiv ℝ (family hO K X Y) (u,x)) := by
  have hd := (raw_smooth hO X Y u x hx).differentiableAt (by simp)
  have he : family hO K X Y = FreeMap.frame K ∘ raw hO X Y := rfl
  rw [he,fderiv_comp _ ((smooth_frame hK).differentiable (by simp) _) hd]
  apply (frame_onto hK _).comp
  intro z
  obtain ⟨v,hv⟩ := raw_onto hY X u x hx z
  refine ⟨(v,0),?_⟩
  have hh := hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 (line (u,x) (v,0)) (by simp)
  have hr (t : ℝ) : raw hO X Y ((u,x)+t • (v,0)) = raw hO X Y (u,x)+t • z := by
    simpa using hv t
  simp only [Function.comp_def,hr] at hh
  exact hh.unique (line _ _)

lemma spatial_reg (hO : IsOpen O) (hK : Regular K) (X : Fields p q) (Y : ι → Fields p q)
    (u : Params ι) (x : R n) (hx : x ∈ O) :
    ContDiffAt ℝ ∞ (spatial (family hO K X Y)) (u,x) := by
  apply spatial_smooth
  filter_upwards [continuousAt_snd.preimage_mem_nhds (hO.mem_nhds hx)] with z hz
  exact family_smooth hO hK X Y _ _ hz

lemma high {hO : IsOpen O} (hY : Rich hO Y) (hK : Regular K) (X : Fields p q)
    (u : Params ι) (x : R n) (hx : x ∈ O) :
    High (family hO K X Y) (spatial (family hO K X Y)) (u,x) := by
  intro b hb d hd w
  obtain ⟨f,hf,hw⟩ := cubic hb hd w
  obtain ⟨v,hv⟩ := realize hY X u x hx f
  have he (t : ℝ) : raw hO X Y (u+t • v,x) = raw hO X Y (u,x) := by
    have h0 : (fun a => f (FreeMap.code a)) = 0 := funext fun a => hf _ (code_deg a)
    rw [(hv t).1,h0,smul_zero,add_zero]
  let Z := family hO K X Y
  let W := project (response f d)
  have h1 (t : ℝ) : Z ((u,x)+t • (v,0)) = Z (u,x) + t • (0 : Frame n q) := by
    have ho : (u,x)+t • (v,0) = (u+t • v,x) := by simp
    rw [ho,smul_zero,add_zero]
    exact congrArg (FreeMap.frame K) (he t)
  have h2 (t : ℝ) :
      spatial Z ((u,x)+t • (v,0)) d = spatial Z (u,x) d + t • W := by
    have ho : (u,x)+t • (v,0) = (u+t • v,x) := by simp
    rw [ho,spatial_family hO hK X Y _ x hx,spatial_family hO hK X Y u x hx,
      ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,he,(hv t).2,
      map_add,map_smul,df_pure hK _ (response_pure hf d)]
  refine ⟨(v,0),?_,?_⟩
  · have hh : DifferentiableAt ℝ Z (u,x) := (family_smooth hO hK X Y _ _ hx).differentiableAt (by simp)
    have h := hh.hasFDerivAt.comp_hasDerivAt_of_eq 0 (line (u,x) (v,0)) (by simp)
    simp only [Function.comp_def,h1] at h
    exact h.unique (line _ _)
  · let T := ContinuousLinearMap.apply ℝ (Frame n q) d
    have hh : DifferentiableAt ℝ (spatial Z) (u,x) :=
      (spatial_reg hO hK X Y _ _ hx).differentiableAt (by simp)
    have h := (T.hasFDerivAt.comp (u,x) hh.hasFDerivAt).comp_hasDerivAt_of_eq 0
      (line (u,x) (v,0)) (by simp)
    have heq : (T ∘ spatial Z) ∘ (fun t : ℝ => (u,x)+t • (v,0)) =
        fun t : ℝ => spatial Z (u,x) d + t • W := funext h2
    rw [heq] at h
    have e : fderiv ℝ (spatial Z) (u,x) (v,0) d = W := h.unique (line _ _)
    rw [e]
    exact hw

end Gromov.Curved.Minor
end
