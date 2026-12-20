module

public import gromov.curved.minor_cubic

@[expose] public section

/-! Read a two-jet and its spatial derivative on the same polynomial parameter family. -/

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

def raw (hO : IsOpen O) (X : Fields p q) (Y : ι → Fields p q)
    (z : Params ι × R n) : Packet n q :=
  pack hO (X + vary Y z.1) (retract p z.2)

lemma raw_smooth (hO : IsOpen O) (X : Fields p q) (Y : ι → Fields p q)
    (u : Params ι) (x : R n) (hx : x ∈ O) :
    ContDiffAt ℝ ∞ (raw hO X Y) (u,x) := by
  refine contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun r => ?_
  have he : (fun w : Params ι × R n => raw hO X Y w i r) =
      scan X Y (MvPolynomial.X (r,FreeMap.code i)) := by
    funext w
    rw [scan,raw_X hO]
    rfl
  rw [he]
  exact scan_smooth hO X Y _ u ⟨x,hx⟩

def spatial {P E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (F : P × R n → E) (z : P × R n) :=
  fderiv ℝ (fun y => F (z.1,y)) z.2

section
variable {P E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {F : P × R n → E} {z : P × R n}

lemma spatial_eq (hf : ContDiffAt ℝ ∞ F z) :
    spatial F z = (fderiv ℝ F z).comp (ContinuousLinearMap.inr ℝ P (R n)) := by
  have he := (hasFDerivAt_const (𝕜 := ℝ) z.1 z.2).prodMk (hasFDerivAt_id (𝕜 := ℝ) z.2)
  exact ((hf.differentiableAt (by simp)).hasFDerivAt.comp z.2 he).fderiv

lemma spatial_smooth (hf : Nash.Reg F z) : ContDiffAt ℝ ∞ (spatial F) z := by
  have he := (hf.atPt.fderiv_right (m := ∞) (by simp)).clm_comp
    (contDiffAt_const (c := ContinuousLinearMap.inr ℝ P (R n)))
  exact he.congr_of_eventuallyEq (hf.mono fun _ hy => spatial_eq hy)

end

lemma spatial_sample (hO : IsOpen O) (X : Fields p q) (Y : ι → Fields p q)
    (u : Params ι) (x : O) (i : Fin n) (a : Option (Tag n)) (r : Fin q) :
    spatial (raw hO X Y) (u,x.val) (basisVector i) a r =
      sample hO p x (r,FreeMap.code a + unitMI i) (X + vary Y u) := by
  let Z := X + vary Y u
  let A := fun y => raw hO X Y (u,y)
  let T : Packet n q →L[ℝ] ℝ := (ContinuousLinearMap.proj r : R q →L[ℝ] ℝ).comp
    (ContinuousLinearMap.proj a)
  have hc : ContDiffAt ℝ ∞ A x.val := (raw_smooth hO X Y u _ x.property).comp
    (f := fun y => (u,y)) x.val (contDiffAt_const.prodMk contDiffAt_id)
  have he : T ∘ A = fun y => RealChart.lift p (Z r).val (retract p y) (FreeMap.code a) :=
    funext fun _ => sample_apply hO _ _ Z
  have ht := (T.hasFDerivAt.comp x.val (hc.differentiableAt (by simp)).hasFDerivAt).fderiv
  rw [he] at ht
  rw [sample_apply,← (lift_regular (Z r).property hO).deriv]
  exact (DFunLike.congr_fun ht (basisVector i)).symm

lemma spatial_family (hO : IsOpen O) (hK : Regular K) (X : Fields p q) (Y : ι → Fields p q)
    (u : Params ι) (x : R n) (hx : x ∈ O) :
    spatial (family hO K X Y) (u,x) = (fderiv ℝ (FreeMap.frame K) (raw hO X Y (u,x))).comp
      (spatial (raw hO X Y) (u,x)) := by
  rw [spatial_eq (family_smooth hO hK X Y u x hx),spatial_eq (raw_smooth hO X Y u x hx)]
  have he : family hO K X Y = FreeMap.frame K ∘ raw hO X Y := rfl
  rw [he,fderiv_comp _ ((smooth_frame hK).differentiable (by simp) _)
    ((raw_smooth hO X Y u x hx).differentiableAt (by simp))]
  rfl

def Rich (hO : IsOpen O) (Y : ι → Fields p q) :=
  ∀ (x : O) (f : MI n → R q), ∃ v : Params ι,
    ∀ a, deg a ≤ 3 → ∀ r, sample hO p x (r,a) (vary Y v) = f a r

end Gromov.Curved.Minor
end
