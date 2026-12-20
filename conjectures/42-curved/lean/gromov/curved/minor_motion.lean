module

public import gromov.curved.minor_incidence

@[expose] public section

/-! Move the second frame equation independently by a second-order or third-order perturbation. -/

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

def High (Z : P × R n → Frame n q) (L : P × R n → Rate n q) (z : P × R n) :=
  ∀ a : Vec n, (∃ s, a (.inr s) ≠ 0) → ∀ u : R n, u ≠ 0 → ∀ w : R q,
    ∃ v, fderiv ℝ Z z v = 0 ∧ columns _ _ (fderiv ℝ L z v u) a = w

lemma pick {ι : Type} [Fintype ι] [DecidableEq ι] (a : Coords ι) (i : ι) (w : R q) :
    columns _ _ (Pi.single i w) a = a i • w := by
  rw [columns_apply,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp
  intro j _ hj
  simp [Pi.single_eq_of_ne hj]

lemma first_onto (hZ : ContDiffAt ℝ ∞ Z (p,x)) (h : Function.Surjective (fderiv ℝ Z (p,x)))
    (hi : b i = 1) (w : R q) : ∃ v, fderiv ℝ (fstCol Z b) (p,x) v = w := by
  obtain ⟨v,hv⟩ := h (Pi.single i w)
  exact ⟨v,by rw [first_deriv hZ,hv,pick,hi,one_smul]⟩

lemma singular (hZ : ContDiffAt ℝ ∞ Z (p,x)) (hL : ContDiffAt ℝ ∞ L (p,x))
    (h : Function.Surjective (fderiv ℝ Z (p,x)))
    (hi : b i = 1) (hc : c i = 0) (hb : columns _ _ (Z (p,x)) b = 0)
    (he : columns _ _ (Z (p,x)) c = 0) (hn : c ≠ 0) :
    (p,x,b,c) ∈ Avoid.regular (joint Z L i none) := by
  have eq : sndCol Z L none b c = fstCol Z c := funext fun _ => add_zero _
  refine regular hZ hL hi hc hb (by rw [eq]; exact he) (first_onto hZ h hi) ?_
  intro w
  obtain ⟨j,hj⟩ : ∃ j, c j ≠ 0 := by
    by_contra! h
    exact hn (funext h)
  let a := (c j)⁻¹ • w
  obtain ⟨v,hv⟩ := h (Pi.single j a - Pi.single i (b j • a))
  have hs (d : Vec n) (A B : Frame n q) : columns _ _ (A-B) d =
      columns _ _ A d - columns _ _ B d := by rw [map_sub]; rfl
  refine ⟨v,?_,?_⟩
  · rw [first_deriv hZ,hv,hs,pick,pick,hi,one_smul,sub_self]
  · rw [eq,first_deriv hZ,hv,hs,pick,pick,hc,zero_smul,sub_zero]
    exact smul_inv_smul₀ hj w

lemma snd_deriv (hZ : ContDiffAt ℝ ∞ Z (p,x)) (hL : ContDiffAt ℝ ∞ L (p,x))
    (b c : Vec n) (j : Fin n) (v : P × R n) :
    fderiv ℝ (sndCol Z L (some j) b c) (p,x) v =
    columns _ _ (fderiv ℝ Z (p,x) v) c + columns _ _ (fderiv ℝ L (p,x) v (axis j b)) b := by
  let T := (ContinuousLinearMap.apply ℝ (R q) c).comp (columns (Tag n) q)
  let B := ((ContinuousLinearMap.apply ℝ (R q) b).comp (columns (Tag n) q)).comp
    (ContinuousLinearMap.apply ℝ (Frame n q) (axis j b))
  have hs := T.hasFDerivAt.comp (p,x) (hZ.differentiableAt (by simp)).hasFDerivAt
  have hm := B.hasFDerivAt.comp (p,x) (hL.differentiableAt (by simp)).hasFDerivAt
  change fderiv ℝ (T ∘ Z + B ∘ L) (p,x) v = _
  rw [(hs.add hm).fderiv]
  rfl

lemma tangent (hZ : ContDiffAt ℝ ∞ Z (p,x)) (hL : ContDiffAt ℝ ∞ L (p,x))
    (h : Function.Surjective (fderiv ℝ Z (p,x))) (hl : High Z L (p,x))
    (hi : b i = 1) (hc : c i = 0) (hb : columns _ _ (Z (p,x)) b = 0)
    {j : Fin n} (hj : axis j b ≠ 0) (he : sndCol Z L (some j) b c (p,x) = 0) :
    (p,x,b,c) ∈ Avoid.regular (joint Z L i (some j)) := by
  have hs : ∃ s, b (.inr s) ≠ 0 := by
    by_contra! h
    apply hj
    simp [axis,columns_apply,Fintype.sum_sum_type,h,symAxis]
  refine regular hZ hL hi hc hb he (first_onto hZ h hi) ?_
  intro w
  obtain ⟨v,hv,hv'⟩ := hl b hs _ hj w
  exact ⟨v,by rw [first_deriv hZ,hv,map_zero]; rfl,
    by rw [snd_deriv hZ hL,hv',hv,map_zero,show (0 : Vec n →L[ℝ] R q) c = 0 from rfl,zero_add]⟩

end Gromov.Curved.Minor
end
