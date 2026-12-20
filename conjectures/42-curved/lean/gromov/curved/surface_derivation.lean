module

public import gromov.curved.surface_direction

@[expose] public section

/-! The jet shifts are derivations and the commutator is given by differentiating the shift direction. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets

namespace Gromov.Curved.Surface.ChartRing

open Gromov.Jets Gromov.Universal Gromov.Curved.FreeMap

variable {Ω : Region} {ι κ : Type} [Fintype ι] [Fintype κ] {z : Seq}
    {K : Param} {a : ι → Key} {g : Param → (ι → ℝ) → ℝ}

def diff (Ω : Region) (d : Axis) : Derivation ℝ (Obs Ω) (Obs Ω) where
  toFun := act Ω d
  map_add' := by
    intro f h
    apply equal
    intro K z hz
    rw [map_add,act_eq,act_eq,act_eq]
    let w := d.rate z
    apply (slope_deriv _ _ hz w).unique
    apply ((slope_deriv f K hz w).add (slope_deriv h K hz w)).congr_of_eventuallyEq
    filter_upwards [Ω.lines z hz w] with t ht
    simp [val_eq _ K ht]
  map_smul' := by
    intro r f
    apply equal
    intro K z hz
    change slope (r • f) K z (d.rate z) = r * slope f K z (d.rate z)
    apply (slope_deriv _ _ hz _).unique
    apply ((slope_deriv f K hz _).const_mul r).congr_of_eventuallyEq
    filter_upwards [Ω.lines z hz (d.rate z)] with t ht
    simp only [val_eq _ K ht]
    rfl
  map_one_eq_zero' := by
    apply equal
    intro K z hz
    change point K hz (act Ω d 1) = _
    rw [act_eq,map_zero]
    apply (slope_deriv _ _ hz _).unique
    apply (hasDerivAt_const (0:ℝ) (1:ℝ)).congr_of_eventuallyEq
    filter_upwards [Ω.lines z hz (d.rate z)] with t ht
    simp [val_eq _ K ht]
  leibniz' := by
    intro f h
    apply equal
    intro K z hz
    change point K hz (act Ω d (f * h)) = point K hz (f * act Ω d h + h * act Ω d f)
    rw [map_add,map_mul (point K hz),map_mul (point K hz),act_eq,act_eq,act_eq,
      add_comm,mul_comm (point K hz h)]
    let w := d.rate z
    apply (slope_deriv _ _ hz w).unique
    have H := (slope_deriv f K hz w).mul (slope_deriv h K hz w)
    simp only [zero_smul,add_zero,val_eq _ K hz] at H
    apply H.congr_of_eventuallyEq
    filter_upwards [Ω.lines z hz w] with t ht
    simp [val_eq _ K ht]

lemma diff_eq (d : Axis) (f : Obs Ω) (K : Param) (hz : z ∈ Ω.dom) :
    point K hz (diff Ω d f) = slope f K z (d.rate z) := rfl

lemma second {f : Obs Ω} (h : ReadsAt Ω f.val a g) (K : Param) (hz : z ∈ Ω.dom) (d v : Axis) :
    point K hz (diff Ω d (diff Ω v f)) =
      fderiv ℝ (fderiv ℝ (g K)) (draw a z) (draw a (d.rate z)) (draw a (v.rate z)) +
      slope f K z (v.delta (d.rate z)) := by
  let y := draw a z
  let w := draw a (d.rate z)
  let r := draw a (v.rate z)
  let b := draw a (v.delta (d.rate z))
  have hd := ((h K z hz).2.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have he := (hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 (line y w) (by simp [y])).clm_apply (line r b)
  simp only [Function.comp_apply,zero_smul,add_zero] at he
  rw [diff_eq,slope_eq h K hz]
  apply (slope_deriv _ _ hz _).unique
  apply he.congr_of_eventuallyEq
  filter_upwards [Ω.lines z hz (d.rate z)] with t ht
  rw [val_eq _ _ ht,diff_eq,slope_eq h K ht,v.along]
  rfl

lemma bracket (d v : Axis) (f : Obs Ω) (K : Param) (hz : z ∈ Ω.dom) :
    point K hz (diff Ω d (diff Ω v f)) + slope f K z (d.delta (v.rate z)) =
    point K hz (diff Ω v (diff Ω d f)) + slope f K z (v.delta (d.rate z)) := by
  obtain ⟨_,_,a,g,h⟩ := has_reader f
  rw [second h K hz,second h K hz,((h K z hz).2.isSymmSndFDerivAt (by simp)) _ _,add_right_comm]

lemma slope_zero (f : Obs Ω) (K : Param) (hz : z ∈ Ω.dom) : slope f K z 0 = 0 := by
  obtain ⟨_,_,a,_,h⟩ := has_reader f
  rw [slope_eq h K hz,show draw a 0 = 0 from rfl,map_zero]

end Gromov.Curved.Surface.ChartRing
end
