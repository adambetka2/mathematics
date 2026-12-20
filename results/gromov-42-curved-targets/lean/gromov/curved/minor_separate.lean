module

public import gromov.curved.minor_manifold

@[expose] public section

/-! Independent motions in two distinct contraction directions from the same cubic jets. -/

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

lemma realize_top {hO : IsOpen O} (hY : Rich hO Y) (hK : Regular K) (X : Fields p q)
    (u : Params ι) (x : R n) (hx : x ∈ O) :
    ∀ f : MI n → R q, (∀ a, deg a ≤ 2 → f a = 0) →
      let Z := family hO K X Y
      ∃ v, fderiv ℝ Z (u,x) v = 0 ∧
        ∀ d : R n, fderiv ℝ (spatial Z) (u,x) v d = project (response f d) := by
  intro f hf
  obtain ⟨v,hv⟩ := realize hY X u x hx f
  have he (t : ℝ) : raw hO X Y (u+t • v,x) = raw hO X Y (u,x) := by
    have h0 : (fun a => f (FreeMap.code a)) = 0 := funext fun a => hf _ (code_deg a)
    rw [(hv t).1,h0,smul_zero,add_zero]
  let Z := family hO K X Y
  have h1 (t : ℝ) : Z ((u,x)+t • (v,0)) = Z (u,x) + t • (0 : Frame n q) := by
    have ho : (u,x)+t • (v,0) = (u+t • v,x) := by simp
    rw [ho,smul_zero,add_zero]
    exact congrArg (FreeMap.frame K) (he t)
  refine ⟨(v,0),?_,?_⟩
  · have hh : DifferentiableAt ℝ Z (u,x) := (family_smooth hO hK X Y _ _ hx).differentiableAt (by simp)
    have h := hh.hasFDerivAt.comp_hasDerivAt_of_eq 0 (line (u,x) (v,0)) (by simp)
    simp only [Function.comp_def,h1] at h
    exact h.unique (line _ _)
  · intro d
    let W := project (response f d)
    have h2 (t : ℝ) :
        spatial Z ((u,x)+t • (v,0)) d = spatial Z (u,x) d + t • W := by
      have ho : (u,x)+t • (v,0) = (u+t • v,x) := by simp
      rw [ho,spatial_family hO hK X Y _ x hx,spatial_family hO hK X Y u x hx,
        ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,he,(hv t).2,
        map_add,map_smul,df_pure hK _ (response_pure hf d)]
    let T := ContinuousLinearMap.apply ℝ (Frame n q) d
    have hh : DifferentiableAt ℝ (spatial Z) (u,x) :=
      (spatial_reg hO hK X Y _ _ hx).differentiableAt (by simp)
    have h := (T.hasFDerivAt.comp (u,x) hh.hasFDerivAt).comp_hasDerivAt_of_eq 0
      (line (u,x) (v,0)) (by simp)
    have heq : (T ∘ spatial Z) ∘ (fun t : ℝ => (u,x)+t • (v,0)) =
        fun t : ℝ => spatial Z (u,x) d + t • W := funext h2
    rw [heq] at h
    exact h.unique (line _ _)

def responseAt (f : MI n → R q) (b : Vec n) (u : R n) := columns _ _ (project (response f u)) b

lemma response_lin (f : MI n → R q) (b : Vec n) (u v : R n) (a : ℝ) :
    responseAt f b (v - a • u) = responseAt f b v - a • responseAt f b u := by
  have he : project (response f (v - a • u)) = project (response f v) - a • project (response f u) := by
    funext j
    simp only [response,project,Pi.sub_apply,Pi.smul_apply,sub_smul,smul_eq_mul,mul_smul,
      Finset.sum_sub_distrib,Finset.smul_sum]
  rw [responseAt,he,map_sub,map_smul]
  rfl

lemma scalar_cubic {b : Vec n} (hb : ∃ s, b (.inr s) ≠ 0) {d : R n} (hd : d ≠ 0)
    (w : R q) : ∃ f : MI n → R q, (∀ a, deg a ≤ 2 → f a = 0) ∧
      responseAt f b d = w ∧ ∀ u, ∃ t : ℝ, responseAt f b u = t • w := by
  obtain ⟨g,hg,h⟩ := cubic (q := 1) hb hd (fun _ => 1)
  let f := fun a => g a 0 • w
  have hh (u) : responseAt f b u = responseAt g b u 0 • w := by
    simp only [responseAt,columns_apply,project,response,f,Finset.sum_apply,Pi.smul_apply,
      smul_eq_mul,Finset.sum_smul,mul_smul]
  exact ⟨f,fun a ha => by simp [f,hg a ha],by rw [hh]; unfold responseAt; rw [h]; simp,
    fun u => ⟨_,hh u⟩⟩


def Separate {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (Z : P × R n → Frame n q) (L : P × R n → Rate n q) (z : P × R n) :=
  ∀ a : Vec n, (∃ s, a (.inr s) ≠ 0) → ∀ u v : R n, u ≠ 0 →
    (∀ t : ℝ, v ≠ t • u) → ∀ w : R q, ∃ d, fderiv ℝ Z z d = 0 ∧
      columns _ _ (fderiv ℝ L z d u) a = 0 ∧ columns _ _ (fderiv ℝ L z d v) a = w

lemma separate {hO : IsOpen O} (hY : Rich hO Y) (hK : Regular K) (X : Fields p q)
    (u : Params ι) (x : R n) (hx : x ∈ O) :
    Separate (family hO K X Y) (spatial (family hO K X Y)) (u,x) := by
  intro b hb r s hr hs w
  let Z := family hO K X Y
  let T := fderiv ℝ (spatial Z) (u,x)
  obtain ⟨f,hf,he,ha⟩ := scalar_cubic hb hr w
  obtain ⟨a,ha⟩ := ha s
  obtain ⟨g,hg,hg',hg''⟩ := scalar_cubic hb (sub_ne_zero.mpr (hs a)) w
  obtain ⟨c,hc⟩ := hg'' r
  obtain ⟨v,hv,hv'⟩ := realize_top hY hK X u x hx f hf
  obtain ⟨d,hd,hd'⟩ := realize_top hY hK X u x hx g hg
  rw [response_lin,hc] at hg'
  have eq (z : R n) : columns _ _ (T (d-c • v) z) b =
      responseAt g b z - c • responseAt f b z := by
    rw [map_sub,map_smul,show (T d - c • T v) z = T d z - c • T v z from rfl,
      show T d z = _ from hd' z,show T v z = _ from hv' z,map_sub,map_smul]
    rfl
  refine ⟨d - c • v,by rw [map_sub,map_smul,hv,hd,smul_zero,sub_zero],?_,?_⟩
  · rw [eq,hc,he,sub_self]
  · rw [eq,ha,smul_comm]
    exact hg'

end Gromov.Curved.Minor
end
