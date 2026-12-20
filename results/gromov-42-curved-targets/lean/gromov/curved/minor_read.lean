module

public import gromov.curved.minor_cancel

@[expose] public section

/-! Read the correction coefficients and their directional derivatives from finite jets. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets

namespace Gromov.Curved.Minor

variable {n q : ℕ}

open Gromov.Jets Gromov.Jets.RealChart Gromov.Universal

open Gromov.Curved.FreeMap

variable {m : R q → Mat q} {O : Set (R n)} {X w : R n → R q} {x : R n}
    {Z : R n → Frame n q} {c : R n → Coords (Aux n q)} {g : R n → Mat n}

variable {K : Correction q} {z : Tower n 4 (R q)} {u : Tower n 3 (R q)}

def jointSol (K : Correction q) (u : Tower n 3 (R q)) :=
  (solve (readStack K u)).comp (FreeMap.data n)

def primary (K : Correction q) (u : Tower n 3 (R q)) :=
  (main q (Aux n q)).comp (jointSol K u)

def coeff (K : Correction q) (u : Tower n 3 (R q)) :=
  (extra q (Aux n q)).comp (jointSol K u)

def primaryField (K : Correction q) (X : R n → R q) (g : R n → Mat n) (x : R n) :=
  primary K (jet 3 X x) (g x)

def coeffField (K : Correction q) (X : R n → R q) (g : R n → Mat n) (x : R n) :=
  coeff K (jet 3 X x) (g x)

lemma joint_smooth_at (hK : Regular K) (hu : u ∈ good K) : ContDiffAt ℝ ∞ (jointSol K) u :=
  ((solve_smooth hu).comp (f := readStack K) u (read_smooth hK).contDiffAt).clm_comp contDiffAt_const

lemma coeff_smooth (hK : Regular K) (hu : u ∈ good K) : ContDiffAt ℝ ∞ (coeff K) u :=
  contDiffAt_const.clm_comp (joint_smooth_at hK hu)

lemma joint_spec (hK : Regular K) (hx : ContDiffAt ℝ ∞ X x) (ht : jet 3 X x ∈ good K)
    (g : R n → Mat n) (s : Tag n) :
    let Z := along K X
    dot (Z x s) (primaryField K X g x) +
      ∑ p, entries (Z x) (fderiv ℝ Z x) s p * coeffField K X g x p =
    FreeMap.data n (g x) s := by
  let W := jointSol K (jet 3 X x) (g x)
  have he : dot (readStack K (jet 3 X x) s) W = FreeMap.data n (g x) s :=
    solve_spec ht (FreeMap.data n (g x)) s
  rw [readStack,stack,split_dot,moving_jet hK hx] at he
  exact he

def down (n q : ℕ) : Tower n 4 (R q) →L[ℝ] Tower n 3 (R q) :=
  truncateTower (by decide)

def dg (n : ℕ) (d : R n) : Tower n 4 (Mat n) →L[ℝ] Mat n :=
  (value n 0 (Mat n)).comp ((rate n 0 (Mat n) d).comp (truncateTower (by decide)))

lemma dg_jet (hg : ContDiffAt ℝ ∞ g x) (d : R n) :
    dg n d (jet 4 g x) = fderiv ℝ g x d := by
  have he : value n 0 (Mat n) ∘ jet 0 g = g := funext fun _ => value_jet _ _ _
  have hh := DFunLike.congr_fun (congrArg (fun F => fderiv ℝ F x) he) d
  rw [fderiv_comp _ (value n 0 (Mat n)).differentiableAt
    ((jet_smooth hg 0).differentiableAt (by simp)),(value n 0 (Mat n)).fderiv,
    ContinuousLinearMap.comp_apply,rate_jet hg] at hh
  exact hh

def first (K : Correction q) (z : Tower n 4 (R q)) (d : R n) :
    Tower n 4 (Mat n) →L[ℝ] Coords (Aux n q) :=
  (coeff K (down n q z)).comp (dg n d) +
    (fderiv ℝ (coeff K) (down n q z) (rate n 3 (R q) d z)).comp (value n 4 (Mat n))

lemma first_smooth (hK : Regular K) (hz : down n q z ∈ good K) (d : R n) :
    ContDiffAt ℝ ∞ (fun w => first K w d) z := by
  have hc := coeff_smooth hK hz
  have ht := (down n q).contDiff.contDiffAt (x := z) (n := ∞)
  have hd := (hc.fderiv_right (m := ∞) (by simp)).comp (f := down n q) z ht
  have hr : ContDiffAt ℝ ∞ (fun w => rate n 3 (R q) d w) z :=
    (rate n 3 (R q) d).contDiff.contDiffAt
  exact ((hc.comp (f := down n q) z ht).clm_comp contDiffAt_const).add
    ((hd.clm_apply hr).clm_comp contDiffAt_const)

lemma first_jet (hK : Regular K) (hx : ContDiffAt ℝ ∞ X x) (ht : jet 3 X x ∈ good K)
    (hg : ContDiffAt ℝ ∞ g x) (d : R n) :
    first K (jet 4 X x) d (jet 4 g x) = fderiv ℝ (coeffField K X g) x d := by
  have hc := (coeff_smooth hK ht).differentiableAt (by simp)
  have hd := (jet_smooth hx 3).differentiableAt (by simp)
  change _ = fderiv ℝ (fun y => (coeff K ∘ jet 3 X) y (g y)) x d
  rw [fderiv_clm_apply (hc.comp x hd) (hg.differentiableAt (by simp)),fderiv_comp _ hc hd]
  change coeff K (jet 3 X x) (dg n d (jet 4 g x)) +
    fderiv ℝ (coeff K) (jet 3 X x) (rate n 3 (R q) d (jet 4 X x))
      (value n 4 (Mat n) (jet 4 g x)) =
    coeff K (jet 3 X x) (fderiv ℝ g x d) +
    fderiv ℝ (coeff K) (jet 3 X x) (fderiv ℝ (jet 3 X) x d) (g x)
  rw [dg_jet hg,value_jet,rate_jet hx]

end Gromov.Curved.Minor
end
