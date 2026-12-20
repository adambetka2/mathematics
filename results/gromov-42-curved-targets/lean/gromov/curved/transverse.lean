module

public import gromov.curved.certificate
public import gromov.curved.real_jets
public import gromov.patch

@[expose] public section

/-! Transversality for arbitrary finite sets of map jets including the position. Adapted from Submersion, Local and Patch. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Poly
open Gromov.Universal Gromov.Jets Gromov.Curved.Adjoint MvPolynomial

variable {n q k : ℕ}

open scoped ContDiff
open Gromov.Targets Gromov.Jets.RealChart Module

variable {d : ℕ} {O : Set (Space n)} {p : O} {ι : Type} [Fintype ι]
    {hO : IsOpen O} {Y : ι → Fields p q} {S : Finset (Index n q)}

def AllDirs (hO : IsOpen O) (S : Finset (Index n q)) (Y : ι → Fields p q) :=
  ∀ (x : O) (t : Index n q), t ∈ S → ∃ v : Params ι,
    ∀ w ∈ S, sample hO p x w (vary Y v) = if w = t then 1 else 0

lemma scan_deriv (hO : IsOpen O) (Z : Fields p q) (Y : ι → Fields p q)
    (u : Params ι) (x : O) (t : Index n q) (v : Params ι)
    (hv : ∀ w ∈ S, sample hO p x w (vary Y v) = if w = t then 1 else 0)
    (f : RingX n q) (hf : f ∈ subringOf S) :
    HasDerivAt (fun a : ℝ => raw (Z + vary Y (u + a • v)) x f)
      (raw (Z + vary Y u) x (pderiv t f)) 0 := by
  rw [subringOf,supported_eq_adjoin_X] at hf
  induction hf using Algebra.adjoin_induction with
  | mem z hz =>
    obtain ⟨w,hw,rfl⟩ := hz
    simp only [raw_X hO,map_add,map_smul,smul_eq_mul,hv w hw]
    have he : raw (Z + vary Y u) x (pderiv t (X w)) = if w = t then 1 else 0 := by
      by_cases hw : w = t
      · subst w; simp
      simp [pderiv_X,hw]
    rw [he]
    simpa using (((hasDerivAt_id' (0 : ℝ)).mul_const (if w = t then (1:ℝ) else 0)).const_add
      (sample hO p x w (vary Y u))).const_add (sample hO p x w Z)
  | algebraMap a =>
    simpa using (hasDerivAt_const (0 : ℝ) a)
  | add f g _ _ hf hg =>
    simp only [map_add]
    have e := hf.add hg
    simp only [map_add] at e
    exact e
  | mul f g _ _ hf hg =>
    simp only [Derivation.leibniz,smul_eq_mul,map_add,map_mul]
    have h := hf.mul hg
    simp only [map_add,zero_smul,add_zero] at h
    rw [add_comm,mul_comm (raw (Z + vary Y u) x g)]
    exact h

lemma column_at (hO : IsOpen O) (Z : Fields p q) (Y : ι → Fields p q)
    (u : Params ι) (x : O) (t : Index n q) (v : Params ι)
    (hv : ∀ w ∈ S, sample hO p x w (vary Y v) = if w = t then 1 else 0)
    (f : RingX n q) (hf : f ∈ subringOf S) :
    fderiv ℝ (scan Z Y f) (u,x.val) (v,0) = raw (Z + vary Y u) x (pderiv t f) := by
  have hd := ((scan_smooth hO Z Y f u x).differentiableAt (by simp)).hasFDerivAt
  have he : HasDerivAt (fun a : ℝ => (u,x.val) + a • (v,(0:Space n))) (v,0) 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const (v,(0:Space n))).const_add (u,x.val))
  have hl := hd.comp_hasDerivAt_of_eq 0 he (by simp)
  apply HasDerivAt.unique hl
  simpa [Function.comp_def,scan] using scan_deriv hO Z Y u x t v hv f hf

theorem is_regular (hY : AllDirs hO S Y) (Z : Fields p q) (u : Params ι) (x : O)
    (g : Fin d → RingX n q) (t : Fin d → Index n q)
    (hg : ∀ i, g i ∈ subringOf S ∧ raw (Z + vary Y u) x (g i) = 0 ∧ t i ∈ S)
    (hj : (jac (raw (Z + vary Y u) x) g t).det ≠ 0) :
    (u,x.val) ∈ Avoid.regular (fun w i => scan Z Y (g i) w) := by
  let L := fun i => fderiv ℝ (scan Z Y (g i)) (u,x.val)
  refine ⟨funext (fun i => ?_),ContinuousLinearMap.pi L,?_,?_⟩
  · simpa [scan] using (hg i).2.1
  · apply hasStrictFDerivAt_pi.mpr
    intro i
    have hh := scan_smooth hO Z Y (g i) u x
    exact hh.hasStrictFDerivAt (hh.differentiableAt (by simp)).hasFDerivAt (by simp)
  · choose v hv using fun j => hY x (t j) (hg j).2.2
    let A := jac (raw (Z + vary Y u) x) g t
    have hs : Function.Surjective A.mulVec :=
      Matrix.mulVec_surjective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det A).mpr
        (isUnit_iff_ne_zero.mpr hj))
    apply LinearMap.range_eq_top.mpr
    intro y
    obtain ⟨c,rfl⟩ := hs y
    refine ⟨∑ j, c j • (v j,(0:Space n)),funext fun i => ?_⟩
    change L i (∑ j, c j • (v j,(0:Space n))) = ∑ j, A i j * c j
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul,smul_eq_mul,mul_comm]
    exact congrArg (· * c j) (column_at hO Z Y u x (t j) (v j) (hv j) (g i) (hg i).1)

theorem avoids_all {hO : IsOpen O} {b : RingX n q} {G : Finset (RingX n q)} (hG : Cover S G b)
    {Y : ι → Fields p q} (hY : AllDirs hO S Y) (hp : 0 < finrank ℝ (Params ι))
    (Z : Fields p q) : Dense {u : Params ι | Clear b (Z + vary Y u)} := by
  classical
  let S : Set (Params ι × Space n) :=
    {w | ∃ x : O, w.2 = x.val ∧ raw (Z + vary Y w.1) x b = 0}
  let f : (Fin (n+1) → ↥G) → Params ι × Space n → Fin (n+1) → ℝ :=
    fun a w i => scan Z Y (a i).val w
  have he : ∀ w ∈ S, ∃ a, w ∈ Avoid.regular (f a) := by
    rintro ⟨u,y⟩ ⟨x,hy,hx⟩
    change y = x.val at hy
    subst y
    obtain ⟨g,t,hg,hj⟩ := hG _ hx
    exact ⟨fun i => ⟨g i,(hg i).1⟩,is_regular hY Z u x g t (fun i => (hg i).2) hj⟩
  apply (Avoid.simultaneous hp S f he).mono
  intro u hu x hx
  exact hu x.val ⟨x,rfl,hx⟩

theorem dense_patch {G : Finset (RingX n q)} {b : RingX n q} (hs : S.Nonempty) (hb : Cover S G b)
    (hk : Expr.weight b ≤ k) (hO : IsOpen O) (p : O) :
    ∃ Y : ↥S → R n → R q, (∀ i, OnPatch O (Y i)) ∧
      ∀ X : R n → R q, OnPatch O X →
        Dense {u : Params (↥S) | Fits O (addFamily X Y u) b k} := by
  obtain ⟨B,hY⟩ := prescribe_family hO p S
  have hB : AllDirs hO S B := fun x t _ => hY x (fun w => if w = t then 1 else 0)
  have hp : 0 < finrank ℝ (Params ↥S) := by
    rw [finrank_pi]
    exact Fintype.card_pos_iff.mpr (by obtain ⟨t,ht⟩ := hs; exact ⟨⟨t,ht⟩⟩)
  let Y : ↥S → R n → R q := fun i x r => (B i r).val (retract p x)
  have hy : ∀ i, OnPatch O (Y i) :=
    fun i x => contDiffAt_pi.mpr fun r => (show RealChart.Smooth p _ from (B i r).property) x
  refine ⟨Y,hy,?_⟩
  intro X hX
  apply (avoids_all hb hB hp (fields hO p hX)).mono
  intro u hu
  apply (fits_iff hO p (addFamily_onPatch hX hy u) b hk).mpr
  have he : fields hO p (addFamily_onPatch hX hy u) = fields hO p hX + vary B u := by
    funext r
    apply Subtype.ext
    funext x
    change (X x.val + ∑ i, u i • Y i x.val) r =
      X x.val r + (smoothRing p).val (vary B u r) x
    simp [vary,Fintype.linearCombination_apply,Finset.sum_apply,map_sum,Y]
  rw [he]
  exact hu


end Gromov.Curved.Poly
end
