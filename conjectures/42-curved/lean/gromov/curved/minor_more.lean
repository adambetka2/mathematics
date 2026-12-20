module

public import gromov.curved.minor_manifold

@[expose] public section

/-! An extra scalar equation on a regular incidence locus. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets

namespace Gromov.Curved.Minor

variable {n q : ℕ}

open Gromov.Jets Gromov.Jets.RealChart Gromov.Universal

open Gromov.Curved.FreeMap

open Module
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {O : Set (R n)} {Z : P × R n → Frame n q} {L : P × R n → Rate n q}
    {p : P} {x : R n} {b c : Vec n} {i : Tag n}

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {z : E} {A : E → F} {B : E → ℝ}

lemma extend_regular (ha : z ∈ Avoid.regular A) (hb : ContDiffAt ℝ ∞ B z)
    (he : B z = 0) {v : E} (hv : fderiv ℝ A z v = 0) (hn : fderiv ℝ B z v ≠ 0) :
    z ∈ Avoid.regular (fun w => (A w,B w)) := by
  obtain ⟨hz,T,hT,ht⟩ := ha
  have hd := hb.hasStrictFDerivAt (hb.differentiableAt (by simp)).hasFDerivAt (by simp)
  refine ⟨Prod.ext hz he,_,hT.prodMk hd,LinearMap.range_eq_top.mpr ?_⟩
  rw [hT.hasFDerivAt.fderiv] at hv
  rintro ⟨w,r⟩
  obtain ⟨u,hu⟩ := LinearMap.range_eq_top.mp ht w
  let L := fderiv ℝ B z
  let a := (r - L u) / L v
  refine ⟨u+a • v,Prod.ext ?_ ?_⟩
  · change T (u+a • v) = w
    rw [map_add,map_smul,hv,smul_zero,add_zero]
    exact hu
  · change L (u+a • v) = r
    rw [map_add,map_smul,smul_eq_mul,show a * L v = r - L u from div_mul_cancel₀ _ hn]
    abel
end

def secondNorm (l : Tag n) (z : Source P n) := z.2.2.2 l - 1

lemma double_regular (hZ : ContDiffAt ℝ ∞ Z (p,x)) (hL : ContDiffAt ℝ ∞ L (p,x))
    (h : Function.Surjective (fderiv ℝ Z (p,x)))
    (hi : b i = 1) (hc : c i = 0) (hb : columns _ _ (Z (p,x)) b = 0)
    (he : columns _ _ (Z (p,x)) c = 0) {l} (hl : c l = 1) :
    (p,x,b,c) ∈ Avoid.regular (fun z => (joint Z L i none z,secondNorm l z)) := by
  have hn : c ≠ 0 := by intro h; rw [h] at hl; exact zero_ne_one hl
  let z := (p,x,b,c)
  let v : Source P n := (0,0,0,c)
  have hh : ContDiffAt ℝ ∞ (secondNorm l) z := by unfold secondNorm; fun_prop
  refine extend_regular (singular hZ hL h hi hc hb he hn) hh (sub_eq_zero.mpr hl) (v := v) ?_ ?_
  · have hh' := ((joint_smooth hZ hL i none b c).differentiableAt (by simp)).hasFDerivAt
    have hu := hh'.comp_hasDerivAt_of_eq 0 (line z v) (by simp [z])
    have hv : joint Z L i none ∘ (fun t : ℝ => z + t • v) = fun _ => (0 : Output q) := by
      funext t
      simp [z,v,joint,term,hi,hc,hb,he]
    rw [hv] at hu
    exact hu.unique (hasDerivAt_const _ _)
  · have hu := (hh.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0
      (line z v) (by simp)
    have hv : secondNorm l ∘ (fun t : ℝ => z + t • v) = id := by
      funext t
      simp [secondNorm,z,v,hl]
    rw [hv] at hu
    exact (hu.unique (hasDerivAt_id _)).trans_ne one_ne_zero

end Gromov.Curved.Minor
end
