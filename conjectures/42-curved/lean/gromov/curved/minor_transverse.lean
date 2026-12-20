module

public import gromov.curved.minor_side

@[expose] public section

/-! The derivative of the signed minor detects every direction transverse to the image at a simple relation. -/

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
variable {A : Frame n q} {B : Frame n q}

lemma moves (hz : columns _ _ A b = 0) (hi : b i = 1) (hs : Single A i)
    (hh : diffRes i A B = 0) :
    ∃ c : Vec n, c i = 0 ∧ columns _ _ A c + columns _ _ B b = 0 := by
  obtain ⟨hn,hl⟩ := simple hz hi hs
  let r := left A i i
  have rm (a : Vec n) (ha : columns _ _ A a = 0) : a = a i • b :=
    sub_eq_zero.mp (hs (a-a i • b) (by simp [hi]) (by rw [map_sub,map_smul,hz,ha]; simp))
  have hr : r ≠ 0 := by
    intro hr
    apply hn
    rw [rm _ hl,show left A i i = 0 from hr,zero_smul]
  let w := fderiv ℝ (fun V => left V i) A B
  have hd : columns _ _ A w + columns _ _ B (r • b) = 0 := by
    rw [show r • b = left A i from (rm _ hl).symm]
    exact (diffRes_apply _ _ _).symm.trans hh
  rw [map_smul] at hd
  refine ⟨r⁻¹ • (w - w i • b),by simp [hi],?_⟩
  rw [map_smul,map_sub,map_smul,hz,smul_zero,sub_zero]
  have ht := congrArg (r⁻¹ • ·) hd
  rwa [smul_add,inv_smul_smul₀ hr,smul_zero] at ht


lemma outside (hq : Fintype.card (Tag n) ≤ q) (hb : columns _ _ A b = 0) (hi : b i = 1) :
    ∃ w : R q, ∀ c, columns _ _ A c + w ≠ 0 := by
  let T := (columns _ _ A).toLinearMap
  have hp : 0 < finrank ℝ (LinearMap.ker T) := by
    refine (finrank_pos_iff (R := ℝ) (M := ↥(LinearMap.ker T))).mpr ?_
    have hn : (⟨b,hb⟩ : LinearMap.ker T) ≠ 0 := by
      intro h
      have h' : b = 0 := congrArg Subtype.val h
      rw [h'] at hi
      exact zero_ne_one hi
    exact ⟨_,_,hn⟩
  have hd := T.finrank_range_add_finrank_ker
  by_contra! h
  have hT : LinearMap.range T = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro w
    obtain ⟨c,hc⟩ := h (-w)
    exact ⟨c,sub_eq_zero.mp hc⟩
  rw [hT,finrank_top] at hd
  simp only [Coords,R,finrank_pi,Fintype.card_fin] at hd
  apply (Nat.not_lt_of_ge hq)
  exact lt_of_lt_of_eq (Nat.lt_add_of_pos_right hp) hd

end

lemma fixed_joint (hZ : ContDiffAt ℝ ∞ Z (p,x)) (hL : ContDiffAt ℝ ∞ L (p,x))
    (i : Tag n) (j : Fin n) (b c : Vec n) {v : P × R n} (hv : fderiv ℝ Z (p,x) v = 0)
    (he : columns _ _ (fderiv ℝ L (p,x) v (axis j b)) b = 0) :
    fderiv ℝ (joint Z L i (some j)) (p,x,b,c) (v.1,v.2,0,0) = 0 := by
  let z := (p,x,b,c)
  let A := joint Z L i (some j)
  let B := fun w : P × R n => (w.1,w.2,b,c)
  have hh := joint_smooth hZ hL i (some j) b c
  have hd : HasFDerivAt A (fderiv ℝ A z) z := (hh.differentiableAt (by simp)).hasFDerivAt
  have hB : DifferentiableAt ℝ B (p,x) := by unfold B; fun_prop
  have hA := hd.comp (p,x) hB.hasFDerivAt
  have H₁ : HasFDerivAt (fstCol Z b) _ (p,x) := hA.fst.fst
  have H₂ : HasFDerivAt (sndCol Z L (some j) b c) _ (p,x) := hA.fst.snd
  have H₃ : HasFDerivAt (fun _ : P × R n => (b i-1,c i)) _ (p,x) := hA.snd
  have h : fderiv ℝ B (p,x) v = (v.1,v.2,0,0) := by
    have hh' := hB.hasFDerivAt.comp_hasDerivAt_of_eq 0 (line (p,x) v) (by simp)
    have h : B ∘ (fun t : ℝ => (p,x)+t • v) =
        fun t : ℝ => B (p,x)+t • (v.1,v.2,0,0) := by
      funext t
      simp [B]
    rw [h] at hh'
    exact hh'.unique (line _ _)
  rw [← h]
  refine Prod.ext (Prod.ext ?_ ?_) (DFunLike.congr_fun (H₃.unique (hasFDerivAt_const _ _)) v)
  · have hh' := first_deriv hZ b v
    rw [H₁.fderiv,hv,map_zero] at hh'
    exact hh'
  · have hh' := snd_deriv hZ hL b c j v
    rw [H₂.fderiv,hv,map_zero,he,add_zero] at hh'
    exact hh'


lemma side_regular (hZ : ContDiffAt ℝ ∞ Z (p,x)) (hL : ContDiffAt ℝ ∞ L (p,x))
    (h : Function.Surjective (fderiv ℝ Z (p,x))) (hl : High Z L (p,x))
    (hi : b i = 1) (hc : c i = 0) (hb : columns _ _ (Z (p,x)) b = 0)
    {j : Fin n} (hj : axis j b ≠ 0) (he : sndCol Z L (some j) b c (p,x) = 0)
    (hq : Fintype.card (Tag n) ≤ q) (hs : Single (Z (p,x)) i)
    (ht : Separate Z L (p,x)) {k : Fin n} (hk : ∀ t : ℝ, axis k b ≠ t • axis j b)
    (hz : side Z L i k (p,x,b,c) = 0) :
    ∃ r : Fin q, (p,x,b,c) ∈ Avoid.regular
      (fun z => (joint Z L i (some j) z,side Z L i k z r)) := by
  obtain ⟨w,hw⟩ := outside hq hb hi
  have hn : ∃ s, b (.inr s) ≠ 0 := by
    by_contra! h
    apply hj
    simp [axis,columns_apply,Fintype.sum_sum_type,h,symAxis]
  obtain ⟨v,hv,hv',hv''⟩ := ht b hn _ _ hj hk w
  have hm : diffRes i (Z (p,x)) (fderiv ℝ L (p,x) v (axis k b)) ≠ 0 := by
    intro h0
    obtain ⟨a,_,ha⟩ := moves hb hi hs h0
    rw [hv''] at ha
    exact hw a ha
  have hD := smooth_side hZ hL i k b c
  obtain ⟨r,hr⟩ := Function.ne_iff.mp hm
  refine ⟨r,extend_regular (tangent hZ hL h hl hi hc hb hj he)
    (contDiffAt_pi.mp hD r) (congrFun hz r) (fixed_joint hZ hL i j b c hv hv') ?_⟩
  let T : R q →L[ℝ] ℝ := ContinuousLinearMap.proj r
  change fderiv ℝ (T ∘ side Z L i k) _ _ ≠ 0
  rw [fderiv_comp _ T.differentiableAt (hD.differentiableAt (by simp)),T.fderiv,
    ContinuousLinearMap.comp_apply,side_motion hZ hL i k b c hv]
  exact hr
end Gromov.Curved.Minor
end
