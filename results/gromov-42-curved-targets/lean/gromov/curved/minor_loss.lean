module

public import gromov.curved.minor_full

@[expose] public section

/-! Incidences for the simple and multiple rank losses. At a double relation normalize the entire two-by-two pivot. -/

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

abbrev One (P : Type) (n : ℕ) := P × R n × Vec n
abbrev Choice (n q : ℕ) := Tag n × Fin q × Bool

def sampleOne (Z : P × R n → Frame n q) (L : P × R n → Rate n q)
    (i : Tag n) (r : Fin q) (z : One P n) : Full n q :=
  (bundle Z L i r (z.1,z.2.1),z.2.2)

def one (Z : P × R n → Frame n q) (L : P × R n → Rate n q)
    (a : Choice n q) := equations a.1 a.2.2 ∘ sampleOne Z L a.1 a.2.1

def two (Z : P × R n → Frame n q) (L : P × R n → Rate n q)
    (a : Tag n × Tag n) (z : Source P n) :=
  ((joint Z L a.1 none z,secondNorm a.2 z),z.2.2.1 a.2)

lemma simple_loss (hZ : ContDiffAt ℝ ∞ Z (p,x)) (hL : ContDiffAt ℝ ∞ L (p,x))
    (h : Function.Surjective (fderiv ℝ Z (p,x))) (hl : High Z L (p,x))
    (hq : Fintype.card (Tag n) ≤ q) (hz : columns _ _ (Z (p,x)) b = 0)
    (hi : b i = 1) (hs : Single (Z (p,x)) i) (hn : ∃ s, b (.inr s) ≠ 0)
    (hh : ∀ j, diffRes i (Z (p,x)) (L (p,x) (axis j b)) = 0) :
    ∃ a : Choice n q, (p,x,b) ∈ Avoid.regular (one Z L a) := by
  obtain ⟨r,hr⟩ := bundle_submersion hZ hL h hl hq hz hi hs hn
  let G := bundle Z L i r
  let B := sampleOne Z L i r
  have he : action (gradient Z L i r (p,x)) b = 0 := by
    funext j
    rw [action_apply,gradient_apply,hh]
    rfl
  obtain ⟨d,h0,T,ht,hT⟩ := eq_regular hi hz he
  let z : One P n := (p,x,b)
  let A : One P n →L[ℝ] P × R n :=
    (ContinuousLinearMap.fst _ _ _).prod
      ((ContinuousLinearMap.fst _ _ _).comp (ContinuousLinearMap.snd _ _ _))
  let C : One P n →L[ℝ] Vec n :=
    (ContinuousLinearMap.snd _ _ _).comp (ContinuousLinearMap.snd _ _ _)
  have hg : ContDiffAt ℝ ∞ G (A z) := hZ.prodMk (gradient_smooth hZ hL i r)
  have H := hg.hasStrictFDerivAt (hg.differentiableAt (by simp)).hasFDerivAt (by simp)
  have HA := (H.comp z A.hasStrictFDerivAt).prodMk C.hasStrictFDerivAt
  have hb : HasStrictFDerivAt B _ z := HA
  have ht' : HasStrictFDerivAt (equations i d) T (B z) := ht
  refine ⟨(i,r,d),h0,_,ht'.comp z hb,LinearMap.range_eq_top.mpr ?_⟩
  intro w
  obtain ⟨⟨u,v⟩,hw⟩ := LinearMap.range_eq_top.mp hT w
  obtain ⟨e,he⟩ := hr u
  refine ⟨(e.1,e.2,v),?_⟩
  change T (fderiv ℝ (bundle Z L i r) (p,x) e,v) = w
  rw [he]
  exact hw

lemma double_loss (hZ : ContDiffAt ℝ ∞ Z (p,x)) (hL : ContDiffAt ℝ ∞ L (p,x))
    (h : Function.Surjective (fderiv ℝ Z (p,x))) (hz : columns _ _ (Z (p,x)) b = 0)
    (hi : b i = 1) (hs : ¬Single (Z (p,x)) i) :
    ∃ (a : Tag n × Tag n) (b c : Vec n), (p,x,b,c) ∈ Avoid.regular (two Z L a) := by
  unfold Single at hs
  push Not at hs
  obtain ⟨e,hei,he,hne⟩ := hs
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hne
  change e j ≠ 0 at hj
  let c := (e j)⁻¹ • e
  let u := b - b j • c
  have hc : columns _ _ (Z (p,x)) c = 0 := by simp [c,he]
  have hu : columns _ _ (Z (p,x)) u = 0 := by simp [u,hz,hc]
  have ci : c i = 0 := by simp [c,hei]
  have cj : c j = 1 := inv_mul_cancel₀ hj
  have ui : u i = 1 := by simp [u,hi,ci]
  have uj : u j = 0 := by simp [u,cj]
  let z := (p,x,u,c)
  let v : Source P n := (0,0,c,0)
  let A := fun w => (joint Z L i none w,secondNorm j w)
  let B := fun w : Source P n => w.2.2.1 j
  have Ha : ContDiffAt ℝ ∞ A z :=
    (joint_smooth hZ hL i none u c).prodMk (by unfold secondNorm; fun_prop)
  have Hb : ContDiffAt ℝ ∞ B z := by unfold B; fun_prop
  refine ⟨(i,j),u,c,extend_regular (double_regular hZ hL h ui ci hu hc cj) Hb uj (v := v) ?_ ?_⟩
  · have hd := (Ha.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0
      (line z v) (by simp)
    have H : A ∘ (fun t : ℝ => z+t • v) = fun _ => (0 : Output q × ℝ) := by
      funext t
      simp [A,joint,z,v,term,hu,hc,ui,ci,secondNorm,cj]
    rw [H] at hd
    exact hd.unique (hasDerivAt_const _ _)
  · have hd := (Hb.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0
      (line z v) (by simp)
    have H : B ∘ (fun t : ℝ => z+t • v) = id := by
      funext t
      simp [B,z,v,uj,cj]
    rw [H] at hd
    exact (hd.unique (hasDerivAt_id _)).trans_ne one_ne_zero

end Gromov.Curved.Minor
end
