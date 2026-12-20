module

public import gromov.read_tower

@[expose] public section

/-! A smooth common rule on the actual finite-dimensional jet spaces
in the statement. The tensor input is a continuous linear argument. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff
open Filter Topology Gromov.Jets Gromov.Jets.RealChart Gromov.Universal

namespace Gromov.Targets

variable {n q k : ℕ} {O : Set (R n)} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

def denom (b : RingX n q) (k : ℕ) (z : Tower n k (R q)) : ℝ :=
  MvPolynomial.aeval (gather k z) b

def domain (b : RingX n q) (k : ℕ) : Set (Inputs n q k) :=
  {z | denom b k z.2 ≠ 0}

def recipe (A : Plan.System n q) (b : RingX n q) (k : ℕ) : Rule n q k k :=
  fun z => ContinuousLinearMap.pi fun r =>
    Expr.component A b r (gather k z.2) (tensorData k)

theorem gather_smooth (k : ℕ) (t : Index n q) :
    ContDiff ℝ ∞ (fun w : Tower n k (R q) => gather k w t) :=
  (ContinuousLinearMap.proj t.1 : R q →L[ℝ] ℝ).contDiff.comp
    (probe (F := R q) k (word_exists t.2).choose).contDiff

theorem denom_smooth (b : RingX n q) (k : ℕ) : ContDiff ℝ ∞ (denom b k) :=
  contDiff_iff_contDiffAt.mpr fun _ =>
    Expr.polynomial_smooth (z := gather k) (fun t => (gather_smooth k t).contDiffAt) b

theorem domain_open (b : RingX n q) (k : ℕ) : IsOpen (domain b k) :=
  isOpen_ne_fun ((denom_smooth b k).continuous.comp continuous_snd) continuous_const

theorem recipe_smooth (A : Plan.System n q) (b : RingX n q) (k : ℕ) :
    ContDiffOn ℝ ∞ (recipe A b k) (domain b k) := by
  intro z hz
  let L : (Fin q → Tower n k (Mat n) →L[ℝ] ℝ) ≃L[ℝ] (Tower n k (Mat n) →L[ℝ] R q) :=
    ContinuousLinearMap.piEquivL ℝ (Tower n k (Mat n)) (fun _ : Fin q => ℝ)
  let c : Inputs n q k → Fin q → (Tower n k (Mat n) →L[ℝ] ℝ) :=
    fun w r => Expr.component A b r (gather k w.2) (tensorData k)
  have hc : ContDiffAt ℝ ∞ c z := by
    refine contDiffAt_pi.mpr fun r => ?_
    apply Expr.component_smooth (z := fun w : Inputs n q k => gather k w.2)
      (H := fun _ => tensorData k) _ _ A b hz r
    · exact fun t => (gather_smooth k t).contDiffAt.comp (f := Prod.snd) z contDiffAt_snd
    · exact fun _ _ => contDiffAt_const
  have hL : ContDiff ℝ ∞ (fun w : Fin q → Tower n k (Mat n) →L[ℝ] ℝ => L w) :=
    ContinuousLinearEquiv.contDiff (𝕜 := ℝ) (E := Fin q → Tower n k (Mat n) →L[ℝ] ℝ)
      (F := Tower n k (Mat n) →L[ℝ] R q) L
  exact (hL.contDiffAt.comp (f := c) z hc).contDiffWithinAt

lemma jet_smooth {X : R n → F} {x : R n} (hX : ContDiffAt ℝ ∞ X x) (k : ℕ) :
    ContDiffAt ℝ ∞ (jet k X) x :=
  contDiffAt_pi.mpr fun i => hX.iteratedFDeriv_right (i := i.val) (by simp)

def Fits (O : Set (R n)) (X : R n → R q) (b : RingX n q) (k : ℕ) :=
  ∀ x ∈ O, (x,jet k X x) ∈ domain b k

lemma fits_iff (hO : IsOpen O) (p : O) {X : R n → R q} (hX : OnPatch O X)
    (b : RingX n q) (hk : Expr.weight b ≤ k) :
    Fits O X b k ↔ Clear b (fields hO p hX) := by
  have he (x : O) : denom b k (jet k X x.val) = raw (fields hO p hX) x b :=
    Expr.read_weight (gather_reads hO p x hX k) hk
  constructor
  · intro h x
    rw [← he]
    exact h x x.property
  · intro h x hx
    exact (he ⟨x,hx⟩).trans_ne (h ⟨x,hx⟩)

def displacement (A : Plan.System n q) (b : RingX n q) (k : ℕ)
    (X : R n → R q) (h : R n → Mat n) (x : R n) : R q :=
  recipe A b k (x,jet k X x) (jet k h x)

theorem displacement_smooth (A : Plan.System n q) (b : RingX n q) (k : ℕ)
    {X : R n → R q} {h : R n → Mat n} (hX : OnPatch O X)
    (hf : Fits O X b k) (hh : OnPatch O h) :
    OnPatch O (displacement A b k X h) := by
  intro x
  have hu := (recipe_smooth A b k).contDiffAt
    ((domain_open b k).mem_nhds (hf x.val x.property))
  have hi : ContDiffAt ℝ ∞ (fun y => (y,jet k X y)) x.val :=
    contDiffAt_id.prodMk (jet_smooth (hX x) k)
  exact (hu.comp (f := fun y => (y,jet k X y)) x.val hi).clm_apply (jet_smooth (hh x) k)

def variation (X Y : R n → R q) (x : R n) (i j : Fin n) : ℝ :=
  ∑ r, (fderiv ℝ X x (basisVector i) r * fderiv ℝ Y x (basisVector j) r +
        fderiv ℝ X x (basisVector j) r * fderiv ℝ Y x (basisVector i) r)

lemma partial_eq (hO : IsOpen O) (p x : O) {X : R n → R q} (hX : OnPatch O X)
    (i : Fin n) (r : Fin q) :
    partialD p i (fun y => X y.val r) x = fderiv ℝ X x.val (basisVector i) r := by
  rw [partialD,(restrict_germ hO p x (fun y => X y r)).fderiv_eq]
  have e : X = fun y s => X y s := rfl
  conv_rhs => rw [e,fderiv_pi (φ := fun s y => X y s)
    (fun s => (contDiffAt_pi.mp (hX x) s).differentiableAt (by simp))]
  rfl

lemma variation_eq (hO : IsOpen O) (p x : O) {X Y : R n → R q} (hX : OnPatch O X)
    (hY : OnPatch O Y) (i j : Fin n) :
    variation X Y x.val i j = linearMetric p (fun r y => X y.val r)
      (fun r y => Y y.val r) x i j := by
  simp only [variation,linearMetric,partial_eq hO p x hX,partial_eq hO p x hY]

end Gromov.Targets
end
