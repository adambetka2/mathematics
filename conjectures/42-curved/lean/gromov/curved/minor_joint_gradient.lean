module

public import gromov.curved.minor_gradient

@[expose] public section

/-! A simple relation permits an arbitrary first variation of one minor gradient at fixed two-jet. -/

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
    {p : P} {x : R n} {b c : Vec n} {i : Tag n} {r : Fin q}

lemma gradient_smooth (hZ : ContDiffAt ℝ ∞ Z (p,x)) (hL : ContDiffAt ℝ ∞ L (p,x))
    (i : Tag n) (r : Fin q) : ContDiffAt ℝ ∞ (gradient Z L i r) (p,x) := by
  have hd : ContDiff ℝ ∞ (diffRes (q := q) i) :=
    (smooth_residue i).fderiv_right (by simp)
  exact contDiffAt_pi.mpr fun j => contDiffAt_pi.mp
    ((hd.contDiffAt.comp (p,x) hZ).clm_apply (hL.clm_apply (contDiffAt_const (c := basisVector j)))) r

lemma gradient_d (hZ : ContDiffAt ℝ ∞ Z (p,x)) (hL : ContDiffAt ℝ ∞ L (p,x))
    (i : Tag n) (r : Fin q) (u : R n) {v : P × R n} (hv : fderiv ℝ Z (p,x) v = 0) :
    dot u (fderiv ℝ (gradient Z L i r) (p,x) v) =
      diffRes i (Z (p,x)) (fderiv ℝ L (p,x) v u) r := by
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
  have h4 := apply_component (h3.clm_apply (h2.clm_apply (hasDerivAt_const (0:ℝ) u))) r
  let G := gradient Z L i r
  have h5 := ((gradient_smooth hZ hL i r).differentiableAt (by simp)).hasFDerivAt
    |>.comp_hasDerivAt_of_eq 0 (line (p,x) v) (by simp)
  have hh := HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
    (apply_component h5 j).const_mul (u j)
  change HasDerivAt (fun t : ℝ => dot u (G ((p,x)+t • v)))
    (dot u (fderiv ℝ G (p,x) v)) 0 at hh
  simp only [G,gradient_apply] at hh
  simp only [Function.comp_def,zero_smul,map_zero,add_zero] at h4
  refine (hh.unique h4).trans ?_
  exact zero_add ((diffRes i (Z (p,x)) (fderiv ℝ L (p,x) v u)) r)

def bundle (Z : P × R n → Frame n q) (L : P × R n → Rate n q)
    (i : Tag n) (r : Fin q) (z : P × R n) := (Z z,gradient Z L i r z)

lemma bundle_submersion (hZ : ContDiffAt ℝ ∞ Z (p,x)) (hL : ContDiffAt ℝ ∞ L (p,x))
    (h : Function.Surjective (fderiv ℝ Z (p,x))) (hl : High Z L (p,x))
    (hq : Fintype.card (Tag n) ≤ q) (hz : columns _ _ (Z (p,x)) b = 0)
    (hi : b i = 1) (hs : Single (Z (p,x)) i) (hn : ∃ s, b (.inr s) ≠ 0) :
    ∃ r : Fin q, Function.Surjective (fderiv ℝ (bundle Z L i r) (p,x)) := by
  obtain ⟨r,w,hw⟩ := select_row hq hz hi hs
  let J := fderiv ℝ Z (p,x)
  let G := fderiv ℝ (gradient Z L i r) (p,x)
  let T := G.toLinearMap.domRestrict J.toLinearMap.ker
  have hh : Function.Surjective T := by
    apply onto_by_dot
    intro a ha
    obtain ⟨v,hv,he⟩ := hl b hn a ha w
    exact ⟨⟨v,hv⟩,(gradient_d hZ hL i r a hv).trans_ne (hw _ he)⟩
  have hb := ((hZ.differentiableAt (by simp)).hasFDerivAt.prodMk
    ((gradient_smooth hZ hL i r).differentiableAt (by simp)).hasFDerivAt).fderiv
  refine ⟨r,?_⟩
  unfold bundle
  rw [hb]
  rintro ⟨A,u⟩
  obtain ⟨v,hv⟩ := h A
  obtain ⟨⟨d,hd⟩,he⟩ := hh (u - G v)
  change J d = 0 at hd
  change G d = u - G v at he
  refine ⟨d+v,Prod.ext ?_ ?_⟩
  · change J (d+v) = A
    rw [map_add,hd,zero_add]
    exact hv
  · change G (d+v) = u
    rw [map_add,he,sub_add_cancel]

end Gromov.Curved.Minor
end
