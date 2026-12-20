module
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import wave3.minimum_width.proof
public import higher_order_pde.waring.cone.line
@[expose] public section
noncomputable section
namespace Wave3.Width
open HigherOrderPDE.Waring.Exact.Lower
open HigherOrderPDE.Waring.Cone (Plane e v stable_pattern)
open Filter Topology
open scoped ContDiff

def Realizes (H : Plane → V) : Prop :=
  ∀ x y b : ℝ, powerSum 3 (fderiv ℝ H (x,y) (1,b)) = y

/-- A vertical derivative cannot vanish identically on a horizontal interval. -/
lemma motion {H : Plane → V} (hs : ContDiff ℝ ∞ H) (h : Realizes H) (x y : ℝ)
    (hz : ∀ᶠ z in 𝓝 x, fderiv ℝ H (z,y) v = 0) : False := by
  have hd := (hs.fderiv_right (m := ∞) (by simp)).differentiable (by simp) (x,y)
  have he : HasDerivAt (fun z : ℝ => (z,y)) e x :=
    (hasDerivAt_id' x).prodMk (hasDerivAt_const _ _)
  have hv : HasDerivAt (fun t : ℝ => (x,t)) v y :=
    (hasDerivAt_const y x).prodMk (hasDerivAt_id' y)
  have dx := (hd.hasFDerivAt.clm_apply (hasFDerivAt_const (𝕜 := ℝ) v _)).comp_hasDerivAt x he
  have dy := (hd.hasFDerivAt.clm_apply (hasFDerivAt_const (𝕜 := ℝ) e _)).comp_hasDerivAt y hv
  have zero : fderiv ℝ (fderiv ℝ H) (x,y) e v = 0 := by
    have d : HasDerivAt (fun z : ℝ => fderiv ℝ H (z,y) v) 0 x :=
      (hasDerivAt_const x (0 : V)).congr_of_eventuallyEq hz
    simpa using dx.unique d
  rw [(hs.contDiffAt (x := (x,y))).isSymmSndFDerivAt (by simp) e v] at zero
  have d := ((power_smooth 3 5).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt y dy
  have de : HasDerivAt (fun t : ℝ => powerSum 3 (fderiv ℝ H (x,t) e)) 1 y :=
    (hasDerivAt_id' y).congr_of_eventuallyEq (Eventually.of_forall fun t => h x t 0)
  have bad := d.unique de
  simp [zero] at bad

def parametrized (D B : ℝ → V) (t : Plane → ℝ) (z : Plane) := D z.1 + t z • B z.1
variable {D B : ℝ → V} {t : Plane → ℝ}

lemma jets (hd : ContDiff ℝ ∞ D) (hb : ContDiff ℝ ∞ B) (ht : ContDiff ℝ ∞ t)
    (x y : ℝ) (u : Plane) :
    fderiv ℝ (parametrized D B t) (x,y) u =
      u.1 • deriv D x + (t (x,y) • (u.1 • deriv B x) + fderiv ℝ t (x,y) u • B x) := by
  have fst : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ ℝ ℝ) (x,y) := hasFDerivAt_fst
  have d := ((hd.differentiable (by simp) x).hasFDerivAt.comp (x,y) fst).add
    ((ht.differentiable (by simp) (x,y)).hasFDerivAt.smul
      ((hb.differentiable (by simp) x).hasFDerivAt.comp (x,y) fst))
  have eq : fderiv ℝ (parametrized D B t) (x,y) = _ := d.fderiv
  rw [eq]
  simp [add_comm]

theorem no_lines (hd : ContDiff ℝ ∞ D) (hb : ContDiff ℝ ∞ B) (ht : ContDiff ℝ ∞ t)
    (h : Realizes (parametrized D B t)) : False := by
  have hs : ContDiff ℝ ∞ (parametrized D B t) := by unfold parametrized; fun_prop
  obtain ⟨x,hx⟩ := stable_pattern B hb.continuous
  have supp (i : Fin 5) (hi : B x i = 0) : deriv B x i = 0 := by
    have d := (hb.differentiable (by simp) x).hasDerivAt
    have de : HasDerivAt (fun z => B z i) 0 x :=
      (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq (hx.mono fun z hz => (hz i).mp hi)
    exact (hasDerivAt_pi.mp d i).unique de
  apply no_reparam (deriv D x) (B x) (deriv B x) supp (fun y => t (x,y))
    ((ht.differentiable (by simp)).comp (differentiable_const _ |>.prodMk differentiable_id))
  intro y s
  let P (z : ℝ) := powerSum 3 (deriv D z + (t (z,y) • deriv B z + s • B z))
  have cp : Continuous P := by
    have dD := hd.continuous_deriv (by simp)
    have dB := hb.continuous_deriv (by simp)
    exact (power_smooth 3 5).continuous.comp
      (dD.add (((ht.continuous.comp (continuous_id.prodMk continuous_const)).smul dB).add
        ((continuous_const (y := s)).smul hb.continuous)))
  suffices P x = y by
    simpa [P,powerSum,add_assoc] using this
  by_contra hn
  apply motion hs h x y
  filter_upwards [cp.continuousAt.eventually_ne hn] with z hz
  rw [jets hd hb ht]
  by_cases hv : fderiv ℝ t (z,y) v = 0
  · rw [hv]; simp [v]
  let b := (s - fderiv ℝ t (z,y) e) / fderiv ℝ t (z,y) v
  have e1 : fderiv ℝ t (z,y) (1,b) = s := by
    rw [show ((1,b) : Plane) = e + b • v by ext <;> simp [e,v],map_add,map_smul,
      smul_eq_mul,show b = _ from rfl,div_mul_cancel₀ _ hv]
    ring
  have hp := h z y b
  rw [jets hd hb ht,e1] at hp
  exact False.elim (hz (by simpa [P] using hp))
end Wave3.Width
