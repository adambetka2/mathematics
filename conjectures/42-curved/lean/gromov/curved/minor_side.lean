module

public import gromov.curved.minor_more
public import gromov.curved.minor_separate

@[expose] public section

/-! Check an additional derivative of the signed minor in a second direction. -/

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

def side (Z : P × R n → Frame n q) (L : P × R n → Rate n q)
    (i : Tag n) (k : Fin n) (z : Source P n) :=
  diffRes i (Z (z.1,z.2.1)) (L (z.1,z.2.1) (axis k z.2.2.1))

lemma smooth_side (hZ : ContDiffAt ℝ ∞ Z (p,x)) (hL : ContDiffAt ℝ ∞ L (p,x))
    (i : Tag n) (k : Fin n) (b c : Vec n) :
    ContDiffAt ℝ ∞ (side Z L i k) (p,x,b,c) := by
  let z := (p,x,b,c)
  have he : ContDiffAt ℝ ∞ (fun w : Source P n => (w.1,w.2.1)) z := by fun_prop
  have ha : ContDiffAt ℝ ∞ (fun w : Source P n => w.2.2.1) z := by fun_prop
  have hd : ContDiff ℝ ∞ (diffRes (q := q) i) :=
    (smooth_residue i).fderiv_right (by simp)
  exact (hd.contDiffAt.comp z (hZ.comp z he)).clm_apply
    ((hL.comp z he).clm_apply ((axis k).contDiff.contDiffAt.comp z ha))

lemma side_motion (hZ : ContDiffAt ℝ ∞ Z (p,x)) (hL : ContDiffAt ℝ ∞ L (p,x))
    (i : Tag n) (k : Fin n) (b c : Vec n) {v : P × R n} (hv : fderiv ℝ Z (p,x) v = 0) :
    fderiv ℝ (side Z L i k) (p,x,b,c) (v.1,v.2,0,0) =
      diffRes i (Z (p,x)) (fderiv ℝ L (p,x) v (axis k b)) := by
  let z := (p,x,b,c)
  let a : Source P n := (v.1,v.2,0,0)
  have hh := ((smooth_side hZ hL i k b c).differentiableAt (by simp)).hasFDerivAt
  have hh' := hh.comp_hasDerivAt_of_eq 0 (line z a) (by simp [z])
  have hd : ContDiff ℝ ∞ (diffRes (q := q) i) :=
    (smooth_residue i).fderiv_right (by simp)
  have h1 := (hZ.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0
    (line (p,x) v) (by simp)
  have h2 := (hL.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0
    (line (p,x) v) (by simp)
  rw [hv] at h1
  have h3 := (hd.differentiable (by simp) (Z (p,x))).hasFDerivAt.comp_hasDerivAt_of_eq 0
    h1 (by simp)
  rw [map_zero] at h3
  have h4 := h3.clm_apply (h2.clm_apply (hasDerivAt_const (0 : ℝ) (axis k b)))
  have he : side Z L i k ∘ (fun t : ℝ => z+t • a) =
      fun t : ℝ => diffRes i (Z ((p,x)+t • v)) (L ((p,x)+t • v) (axis k b)) := by
    funext t
    simp [side,z,a]
    rfl
  rw [he] at hh'
  have H := hh'.unique h4
  simp only [Function.comp_apply,zero_smul,add_zero,map_zero] at H
  exact H.trans (zero_add _)

end Gromov.Curved.Minor
end
