module

public import gromov.curved_nonlinear.statement
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-! Smooth second-order Taylor remainder bounds for the curved induced metric operator
`Φ_h(X) = X^* h`, together with the `ShiftGrowth` derivative-scale calculus used by the
sharpened `κ = 4/3` Nash-Moser iteration. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff
open Gromov.Targets Gromov.Nash Filter Metric Set Topology MeasureTheory

namespace Gromov.CurvedNonlinear

variable {n q k j m r : ℕ}
variable {E F G H : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-! ### 1. Continuous trilinear contraction for `Curved.induced` and `Curved.change` -/

lemma reg_clm (L : E →L[ℝ] F) (y : E) : Reg L y :=
  Eventually.of_forall fun _ => L.contDiff.contDiffAt

/-- Bilinear contraction `(d, e) ↦ (i, l) ↦ Curved.contract m (d e_i) (e e_l)` for fixed `m`. -/
def curvedTri2 (n q : ℕ) (m : Mat q) : Slope n q →ₗ[ℝ] Slope n q →ₗ[ℝ] Mat n := by
  refine LinearMap.mk₂ ℝ
    (fun d e i l => Curved.contract m (d (basisVector i)) (e (basisVector l)))
    ?_ ?_ ?_ ?_
  · intro d₁ d₂ e
    ext i l
    simp only [Curved.contract, Pi.add_apply]
    change ∑ a, ∑ b, m a b * (d₁ (basisVector i) a + d₂ (basisVector i) a) * e (basisVector l) b = _
    simp only [mul_add, add_mul, Finset.sum_add_distrib]
  · intro c d e
    ext i l
    simp only [Curved.contract, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    change ∑ a, ∑ b, m a b * (c * d (basisVector i) a) * e (basisVector l) b = _
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  · intro d e₁ e₂
    ext i l
    simp only [Curved.contract, Pi.add_apply]
    change ∑ a, ∑ b, m a b * d (basisVector i) a * (e₁ (basisVector l) b + e₂ (basisVector l) b) = _
    simp only [mul_add, Finset.sum_add_distrib]
  · intro c d e
    ext i l
    simp only [Curved.contract, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    change ∑ a, ∑ b, m a b * d (basisVector i) a * (c * e (basisVector l) b) = _
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- Continuous bilinear contraction for fixed ambient matrix `m`. -/
def curvedTri2CLM (n q : ℕ) (m : Mat q) : Lin (Slope n q) (Lin (Slope n q) (Mat n)) :=
  LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp (curvedTri2 n q m))

/-- Linear map `m ↦ curvedTri2CLM n q m`. -/
def curvedTriLinear (n q : ℕ) : Mat q →ₗ[ℝ] Lin (Slope n q) (Lin (Slope n q) (Mat n)) where
  toFun := curvedTri2CLM n q
  map_add' m₁ m₂ := by
    ext d e i l
    change Curved.contract (m₁ + m₂) (d (basisVector i)) (e (basisVector l)) =
      Curved.contract m₁ (d (basisVector i)) (e (basisVector l)) +
      Curved.contract m₂ (d (basisVector i)) (e (basisVector l))
    simp only [Curved.contract, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c m := by
    ext d e i l
    change Curved.contract (c • m) (d (basisVector i)) (e (basisVector l)) =
      c * Curved.contract m (d (basisVector i)) (e (basisVector l))
    simp only [Curved.contract, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- Continuous trilinear contraction `Mat q →L Slope n q →L Slope n q →L Mat n`. -/
def curvedTri (n q : ℕ) : Lin (Mat q) (Lin (Slope n q) (Lin (Slope n q) (Mat n))) :=
  LinearMap.toContinuousLinearMap (curvedTriLinear n q)

@[simp]
lemma curvedTri_apply (m : Mat q) (d e : Slope n q) (i l : Fin n) :
    curvedTri n q m d e i l = Curved.contract m (d (basisVector i)) (e (basisVector l)) := rfl

lemma induced_eq_curvedTri (h : R q → Mat q) (X : R n → R q) (x : R n) :
    Curved.induced h X x = curvedTri n q (h (X x)) (fderiv ℝ X x) (fderiv ℝ X x) := rfl

lemma change_eq_curvedTri (h : R q → Mat q) (X V : R n → R q) (x : R n) :
    Curved.change h X V x =
      curvedTri n q (fderiv ℝ h (X x) (V x)) (fderiv ℝ X x) (fderiv ℝ X x) +
      curvedTri n q (h (X x)) (fderiv ℝ X x) (fderiv ℝ V x) +
      curvedTri n q (h (X x)) (fderiv ℝ V x) (fderiv ℝ X x) := by
  ext i l
  simp only [Curved.change, Pi.add_apply, curvedTri_apply]
  ring

lemma induced_symm {h : R q → Mat q} {X : R n → R q} {x : R n}
    (hs : ∀ a b, h (X x) a b = h (X x) b a) (i l : Fin n) :
    Curved.induced h X x i l = Curved.induced h X x l i :=
  Curved.contract_comm hs _ _

lemma reg_curvedTri {M : R n → Mat q} {D₁ D₂ : R n → Slope n q} {x : R n}
    (hM : Reg M x) (hD₁ : Reg D₁ x) (hD₂ : Reg D₂ x) :
    Reg (fun y => curvedTri n q (M y) (D₁ y) (D₂ y)) x :=
  (((reg_clm (curvedTri n q) (M x)).comp hM).bilin
    hD₁ (ContinuousLinearMap.id ℝ _)).bilin hD₂ (ContinuousLinearMap.id ℝ _)

lemma reg_induced {h : R q → Mat q} {X : R n → R q} {x : R n}
    (hh : Reg h (X x)) (hX : Reg X x) :
    Reg (Curved.induced h X) x :=
  reg_curvedTri (hh.comp hX) hX.deriv hX.deriv

lemma reg_change {h : R q → Mat q} {X V : R n → R q} {x : R n}
    (hh : Reg h (X x)) (hX : Reg X x) (hV : Reg V x) :
    Reg (Curved.change h X V) x := by
  have hdh : Reg (fun y => fderiv ℝ h (X y) (V y)) x :=
    (hh.deriv.comp hX).bilin hV (ContinuousLinearMap.id ℝ _)
  have heq : Curved.change h X V =
      (fun y => curvedTri n q (fderiv ℝ h (X y) (V y)) (fderiv ℝ X y) (fderiv ℝ X y)) +
      (fun y => curvedTri n q (h (X y)) (fderiv ℝ X y) (fderiv ℝ V y)) +
      (fun y => curvedTri n q (h (X y)) (fderiv ℝ V y) (fderiv ℝ X y)) := by
    funext y; exact change_eq_curvedTri h X V y
  rw [heq]
  exact ((reg_curvedTri hdh hX.deriv hX.deriv).add
    (reg_curvedTri (hh.comp hX) hX.deriv hV.deriv)).add
    (reg_curvedTri (hh.comp hX) hV.deriv hX.deriv)

lemma change_sub {h : R q → Mat q} {X V Y : R n → R q} {x : R n}
    (hV : DifferentiableAt ℝ V x) (hY : DifferentiableAt ℝ Y x) :
    Curved.change h X (V - Y) x = Curved.change h X V x - Curved.change h X Y x := by
  have subA {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
      [NormedAddCommGroup B] [NormedSpace ℝ B] (a b : Lin A B) (z : A) :
      (a - b) z = a z - b z := rfl
  simp only [change_eq_curvedTri, Pi.sub_apply, fderiv_sub hV hY, map_sub, subA]
  abel

/-! ### 2. `ShiftGrowth` derivative-scale calculus -/

/-- Derivative growth with zero exponent up to order `m`, and scale `t^(i - m)` above `m`,
up to total order `r`. Unlike `Growth k j`, `m` can exceed `r` and is preserved cleanly
under bilinear products, composition, and `jet` formation. -/
def ShiftGrowth (m r : ℕ) (f : R n → F) (x : R n) (B t : ℝ) : Prop :=
  ∀ i ≤ r, ‖iteratedFDeriv ℝ i f x‖ ≤ B * t ^ (i - m)

namespace ShiftGrowth

lemma nonneg {f : R n → F} {x : R n} {B t : ℝ} (h : ShiftGrowth m r f x B t) : 0 ≤ B := by
  have h0 := h 0 (Nat.zero_le r)
  simp only [Nat.zero_sub, pow_zero, mul_one] at h0
  exact (norm_nonneg _).trans h0

lemma control_of_le {f : R n → F} {x : R n} {B t : ℝ}
    (h : ShiftGrowth m r f x B t) {l : ℕ} (hlm : l ≤ m) (hlr : l ≤ r) :
    Control l f x B := by
  intro i hi
  have := h i (hi.trans hlr)
  rwa [Nat.sub_eq_zero_of_le (hi.trans hlm), pow_zero, mul_one] at this

lemma mono {f : R n → F} {x : R n} {B C t : ℝ}
    (h : ShiftGrowth m r f x B t) (ht : 1 ≤ t) {m' r' : ℕ}
    (hm : m' ≤ m) (hr : r' ≤ r) (hBC : B ≤ C) :
    ShiftGrowth m' r' f x C t := by
  have hB := h.nonneg
  intro i hi
  refine (h i (hi.trans hr)).trans ?_
  exact mul_le_mul hBC (pow_le_pow_right₀ ht (by omega))
    (pow_nonneg (zero_le_one.trans ht) _) (hB.trans hBC)

lemma of_control {f : R n → F} {x : R n} {B t : ℝ}
    (h : Control r f x B) (ht : 1 ≤ t) (m : ℕ) :
    ShiftGrowth m r f x B t :=
  fun i hi => (h i hi).trans (le_mul_of_one_le_right h.nonneg (one_le_pow₀ ht))

lemma congr {f g : R n → F} {x : R n} {B t : ℝ}
    (h : ShiftGrowth m r f x B t) (he : f =ᶠ[𝓝 x] g) :
    ShiftGrowth m r g x B t := fun i hi => by
  rw [← (he.iteratedFDeriv ℝ i).eq_of_nhds]
  exact h i hi

lemma add {f g : R n → F} {x : R n} {B C t : ℝ}
    (hf : ShiftGrowth m r f x B t) (hg : ShiftGrowth m r g x C t)
    (hfr : ContDiffAt ℝ ∞ f x) (hgr : ContDiffAt ℝ ∞ g x) :
    ShiftGrowth m r (f + g) x (B + C) t := by
  intro i hi
  rw [iteratedFDeriv_add_apply (hfr.of_le (by simp)) (hgr.of_le (by simp)), add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hf i hi) (hg i hi))

lemma sub {f g : R n → F} {x : R n} {B C t : ℝ}
    (hf : ShiftGrowth m r f x B t) (hg : ShiftGrowth m r g x C t)
    (hfr : ContDiffAt ℝ ∞ f x) (hgr : ContDiffAt ℝ ∞ g x) :
    ShiftGrowth m r (f - g) x (B + C) t := by
  intro i hi
  rw [iteratedFDeriv_sub_apply (hfr.of_le (by simp)) (hgr.of_le (by simp)), add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (hf i hi) (hg i hi))

lemma clm {f : R n → F} {x : R n} {B t : ℝ}
    (hf : ShiftGrowth m r f x B t) (hfr : ContDiffAt ℝ ∞ f x) (L : F →L[ℝ] G) :
    ShiftGrowth m r (L ∘ f) x (‖L‖ * B) t := by
  intro i hi
  rw [mul_assoc]
  exact (L.norm_iteratedFDeriv_comp_left hfr (by simp)).trans
    (mul_le_mul_of_nonneg_left (hf i hi) (norm_nonneg L))

lemma deriv {f : R n → F} {x : R n} {B t : ℝ}
    (hf : ShiftGrowth (m + 1) (r + 1) f x B t) :
    ShiftGrowth m r (fderiv ℝ f) x B t := by
  intro i hi
  rw [norm_iteratedFDeriv_fderiv]
  simpa only [Nat.succ_sub_succ_eq_sub] using hf (i + 1) (by omega)

lemma bilin {f : R n → F} {g : R n → G} {x : R n} {B C t : ℝ}
    (hf : ShiftGrowth m r f x B t) (hg : ShiftGrowth m r g x C t)
    (ht : 1 ≤ t) (hfr : Reg f x) (hgr : Reg g x) (L : F →L[ℝ] G →L[ℝ] H) :
    ShiftGrowth m r (fun y => L (f y) (g y)) x (‖L‖ * 2 ^ r * B * C) t := by
  obtain ⟨U, hu, hx, hs⟩ := hfr.openSet
  obtain ⟨V, hv, hy, hr'⟩ := hgr.openSet
  have hw := hu.inter hv
  have hxw : x ∈ U ∩ V := ⟨hx, hy⟩
  have hB := hf.nonneg
  have hC := hg.nonneg
  have ht0 : 0 ≤ t := zero_le_one.trans ht
  intro i hi
  have e := L.norm_iteratedFDerivWithin_le_of_bilinear (hs.mono inter_subset_left)
    (hr'.mono inter_subset_right) hw.uniqueDiffOn hxw (n := i) (by simp)
  have he {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (u : R n → A) (a : ℕ) :=
    iteratedFDerivWithin_of_isOpen (𝕜 := ℝ) (f := u) a hw hxw
  simp only [he] at e
  refine e.trans ?_
  calc
    _ ≤ ‖L‖ * ∑ a ∈ Finset.range (i + 1), (i.choose a : ℝ) * (B * C * t ^ (i - m)) := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg L)
      refine Finset.sum_le_sum fun a ha => ?_
      have ha' := Finset.mem_range.mp ha
      calc
        _ ≤ (i.choose a : ℝ) * (B * t ^ (a - m)) * (C * t ^ (i - a - m)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hf a (by omega)) (by positivity))
            (hg (i - a) (by omega)) (by positivity) (by positivity)
        _ = (i.choose a : ℝ) * (B * C * t ^ ((a - m) + (i - a - m))) := by
          rw [pow_add]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht (by omega)) (by positivity))
          (by positivity)
    _ = ‖L‖ * 2 ^ i * B * C * t ^ (i - m) := by
      rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
      ring
    _ ≤ _ := by gcongr; norm_num

lemma prodMk {f : R n → F} {g : R n → G} {x : R n} {B t : ℝ}
    (hf : ShiftGrowth m r f x B t) (hg : ShiftGrowth m r g x B t)
    (hfr : ContDiffAt ℝ ∞ f x) (hgr : ContDiffAt ℝ ∞ g x) :
    ShiftGrowth m r (fun y => (f y, g y)) x B t := by
  intro i hi
  have hle : ‖iteratedFDeriv ℝ i (fun y => (f y, g y)) x‖ ≤
      max ‖iteratedFDeriv ℝ i f x‖ ‖iteratedFDeriv ℝ i g x‖ := by
    refine ContinuousMultilinearMap.opNorm_le_bound (le_max_of_le_left (norm_nonneg _)) fun v => ?_
    have h1 := ContinuousLinearMap.iteratedFDeriv_comp_left (ContinuousLinearMap.fst ℝ F G)
      (hfr.prodMk hgr) (i := i) (by simp)
    have h2 := ContinuousLinearMap.iteratedFDeriv_comp_left (ContinuousLinearMap.snd ℝ F G)
      (hfr.prodMk hgr) (i := i) (by simp)
    have hfst : (iteratedFDeriv ℝ i (fun y => (f y, g y)) x v).1 =
        iteratedFDeriv ℝ i f x v := by
      have := congrArg (fun M : ContinuousMultilinearMap ℝ (fun _ : Fin i => R n) F => M v) h1
      simpa [Function.comp_def] using this.symm
    have hsnd : (iteratedFDeriv ℝ i (fun y => (f y, g y)) x v).2 =
        iteratedFDeriv ℝ i g x v := by
      have := congrArg (fun M : ContinuousMultilinearMap ℝ (fun _ : Fin i => R n) G => M v) h2
      simpa [Function.comp_def] using this.symm
    rw [Prod.norm_def, hfst, hsnd]
    exact max_le
      ((iteratedFDeriv ℝ i f x).le_opNorm v |>.trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Finset.prod_nonneg fun _ _ => norm_nonneg _)))
      ((iteratedFDeriv ℝ i g x).le_opNorm v |>.trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Finset.prod_nonneg fun _ _ => norm_nonneg _)))
  exact hle.trans (max_le (hf i hi) (hg i hi))

lemma id_bound (m r : ℕ) (x : R n) {t : ℝ} (ht : 1 ≤ t) :
    ShiftGrowth m r (id : R n → R n) x (max 1 ‖x‖) t := by
  have h1 : 1 ≤ max 1 ‖x‖ := le_max_left _ _
  have h0 : 0 ≤ max 1 ‖x‖ := zero_le_one.trans h1
  intro i _
  have hpow : 1 ≤ t ^ (i - m) := one_le_pow₀ ht
  match i with
  | 0 =>
    rw [norm_iteratedFDeriv_zero]
    exact (le_max_right 1 ‖x‖).trans (le_mul_of_one_le_right h0 hpow)
  | 1 =>
    rw [norm_iteratedFDeriv_one, fderiv_id]
    exact (ContinuousLinearMap.norm_id_le.trans h1).trans (le_mul_of_one_le_right h0 hpow)
  | i + 2 =>
    have hconst : fderiv ℝ (id : R n → R n) = fun _ => ContinuousLinearMap.id ℝ (R n) := by
      funext y; exact fderiv_id
    have hfd : iteratedFDeriv ℝ (i + 1) (fderiv ℝ (id : R n → R n)) x = 0 := by
      rw [hconst]
      exact congrFun (iteratedFDeriv_const_of_ne (𝕜 := ℝ) (Nat.succ_ne_zero i)
        (ContinuousLinearMap.id ℝ (R n))) x
    rw [← norm_iteratedFDeriv_fderiv, hfd, norm_zero]
    positivity

/-- Composition estimate preserving `ShiftGrowth m r` with zero extra derivative loss. -/
theorem comp_exists (n r : ℕ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (m : ℕ) {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      [NormedAddCommGroup G] [NormedSpace ℝ G]
      {f : R n → F} {u : F → G} {x : R n} {B C t : ℝ},
      Reg f x → Reg u (f x) → 1 ≤ t → 1 ≤ B →
      Control r u (f x) C → ShiftGrowth m r f x B t →
      ShiftGrowth m r (u ∘ f) x (K * C * B ^ r) t := by
  induction r with
  | zero =>
    refine ⟨1, le_rfl, fun m {F G} _ _ _ _ {f u x B C t} _ _ _ _ hC _ i hi => ?_⟩
    have hi0 : i = 0 := Nat.eq_zero_of_le_zero hi
    subst hi0
    rw [norm_iteratedFDeriv_zero, Function.comp_apply, pow_zero, Nat.zero_sub, pow_zero,
      one_mul, mul_one, mul_one]
    exact hC.val
  | succ r ih =>
    obtain ⟨K, hK, H⟩ := ih
    let K' : ℝ := max (((r + 1).factorial : ℝ)) (2 ^ r * K)
    have hK'1 : 1 ≤ K' := by
      refine le_trans ?_ (le_max_left _ _)
      exact_mod_cast Nat.factorial_pos (r + 1)
    refine ⟨K', hK'1, fun m {F G} _ _ _ _ {f u x B C t} hf hu ht hB hC hfg => ?_⟩
    have hC0 : 0 ≤ C := hC.nonneg
    have hB0 : 0 ≤ B := zero_le_one.trans hB
    have ht0 : 0 ≤ t := zero_le_one.trans ht
    cases m with
    | zero =>
      have hg0 : Growth 0 (r + 1) f x B t := fun i hi => by
        rw [Nat.zero_add] at hi
        exact hfg i hi
      have hres := hg0.comp ht hB hf hu hC
      intro i hi
      have h1 := hres i (by omega)
      refine h1.trans ?_
      have hfac : ((r + 1).factorial : ℝ) ≤ K' := le_max_left _ _
      gcongr
    | succ m' =>
      intro i hi
      cases i with
      | zero =>
        rw [norm_iteratedFDeriv_zero, Function.comp_apply, Nat.zero_sub, pow_zero, mul_one]
        exact hC.val.trans ((le_mul_of_one_le_left hC0 hK'1).trans
          (le_mul_of_one_le_right (mul_nonneg (zero_le_one.trans hK'1) hC0) (one_le_pow₀ hB)))
      | succ j =>
        rw [← norm_iteratedFDeriv_fderiv]
        let L : Lin (Lin F G) (Lin (Lin (R n) F) (Lin (R n) G)) :=
          ContinuousLinearMap.compL ℝ (R n) F G
        have hcomp_eq : fderiv ℝ (u ∘ f) =ᶠ[𝓝 x]
            fun y => L (fderiv ℝ u (f y)) (fderiv ℝ f y) := by
          filter_upwards [hf, hf.atPt.continuousAt.eventually hu] with y hyf hyu
          exact fderiv_comp y (hyu.differentiableAt (by simp)) (hyf.differentiableAt (by simp))
        have hCu : Control r (fderiv ℝ u) (f x) C := fun a ha => by
          rw [norm_iteratedFDeriv_fderiv]
          exact hC (a + 1) (by omega)
        have hfg' : ShiftGrowth m' r f x B t :=
          hfg.mono ht (Nat.le_succ m') (Nat.le_succ r) le_rfl
        have hu_deriv : Reg (fderiv ℝ u) (f x) :=
          hu.mono fun _ hy => hy.fderiv_right (m := ∞) (by simp)
        have hdu : ShiftGrowth m' r (fderiv ℝ u ∘ f) x (K * C * B ^ r) t :=
          H m' hf hu_deriv ht hB hCu hfg'
        have hdf : ShiftGrowth m' r (fderiv ℝ f) x B t := hfg.deriv
        have hbil := hdu.bilin hdf ht (hu_deriv.comp hf) hf.deriv L
        have hbil' := hbil.congr hcomp_eq.symm
        have hnormL : ‖L‖ ≤ 1 := by
          refine ContinuousLinearMap.opNorm_le_bound L zero_le_one fun A => ?_
          rw [one_mul]
          refine ContinuousLinearMap.opNorm_le_bound (L A) (norm_nonneg A) fun B' => ?_
          exact A.opNorm_comp_le B'
        refine (hbil' j (by omega)).trans ?_
        rw [Nat.succ_sub_succ_eq_sub]
        have hle : ‖L‖ * 2 ^ r * (K * C * B ^ r) * B ≤ K' * C * B ^ (r + 1) := by
          calc
            ‖L‖ * 2 ^ r * (K * C * B ^ r) * B
              ≤ 1 * 2 ^ r * (K * C * B ^ r) * B := by gcongr
            _ = (2 ^ r * K) * C * B ^ (r + 1) := by rw [pow_succ]; ring
            _ ≤ K' * C * B ^ (r + 1) := by gcongr; exact le_max_right _ _
        exact mul_le_mul_of_nonneg_right hle (pow_nonneg ht0 _)

/-- `jet k f` lowers the shift index from `m` to `m - k` whenever `k ≤ m`. -/
theorem tower_estimate (n : ℕ) (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k r : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {m : ℕ}, k ≤ m → ∀ {f : R n → F} {x : R n} {B t : ℝ},
      Reg f x → 1 ≤ t → ShiftGrowth m (k + r) f x B t →
      ShiftGrowth (m - k) r (jet k f) x (C * B) t := by
  induction r generalizing k with
  | zero =>
    refine ⟨1, le_rfl, fun {m} hkm {f x B t} _ _ h i hi => ?_⟩
    have hi0 : i = 0 := Nat.eq_zero_of_le_zero hi
    subst hi0
    rw [norm_iteratedFDeriv_zero, Nat.zero_sub, pow_zero, mul_one, one_mul]
    exact control_iff.mp (h.control_of_le hkm (by omega))
  | succ r ih =>
    obtain ⟨C, hC, H⟩ := ih (k + 1)
    obtain ⟨C₀, hC₀, H₀⟩ := Nash.tower_estimate n F k (r + 1)
    let L : Lin (Tower n (k + 1) F) (Lin (R n) (Tower n k F)) := (rate n k F).flip
    let K : ℝ := max (max 1 (‖L‖ * C)) C₀
    have hK1 : 1 ≤ K := (le_max_left _ _).trans (le_max_left _ _)
    refine ⟨K, hK1, fun {m} hkm {f x B t} hf ht h => ?_⟩
    have hB : 0 ≤ B := h.nonneg
    rcases Nat.eq_or_lt_of_le hkm with rfl | hlt
    · rw [Nat.sub_self]
      have hg : Growth k (r + 1) f x B t := h
      have h0 := H₀ hf ht hg
      intro i hi
      refine (h0 i (by omega)).trans ?_
      have hC₀K : C₀ ≤ K := le_max_right _ _
      gcongr
    · intro i hi
      cases i with
      | zero =>
        rw [norm_iteratedFDeriv_zero, Nat.zero_sub, pow_zero, mul_one]
        exact (control_iff.mp (h.control_of_le hkm (by omega))).trans
          (le_mul_of_one_le_left hB hK1)
      | succ j =>
        have he : fderiv ℝ (jet k f) =ᶠ[𝓝 x] L ∘ jet (k + 1) f := by
          filter_upwards [hf] with y hy
          exact ContinuousLinearMap.ext fun v => rate_jet hy k v
        have h' : ShiftGrowth m ((k + 1) + r) f x B t := by
          intro a ha; exact h a (by omega)
        have hd := (H (by omega) hf ht h').clm (hf.jet_reg (k + 1)).atPt L
        rw [← norm_iteratedFDeriv_fderiv, (he.iteratedFDeriv ℝ j).eq_of_nhds]
        refine (hd j (by omega)).trans ?_
        have hexp : j - (m - (k + 1)) = (j + 1) - (m - k) := by omega
        rw [hexp, ← mul_assoc]
        have hle : ‖L‖ * C ≤ K := (le_max_right _ _).trans (le_max_left _ _)
        gcongr

/-- Explicit `ShiftGrowth (m - 1) r` estimate for `Curved.induced h X`. -/
theorem induced_estimate (n q r : ℕ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {m : ℕ}, 1 ≤ m →
      ∀ {h : R q → Mat q} {X : R n → R q} {x : R n} {M B t : ℝ},
        Reg h (X x) → Reg X x → 1 ≤ t → 1 ≤ B →
        Control r h (X x) M → ShiftGrowth m (r + 1) X x B t →
        ShiftGrowth (m - 1) r (Curved.induced h X) x (K * M * B ^ (r + 2)) t := by
  obtain ⟨Kc, hKc, Hc⟩ := comp_exists n r
  let K : ℝ := max 1 (‖curvedTri n q‖ * 2 ^ r * 2 ^ r * Kc)
  refine ⟨K, le_max_left _ _, fun {m} hm {h X x M B t} hh hX ht hB hM hXg => ?_⟩
  have hM0 : 0 ≤ M := hM.nonneg
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  have hht : ShiftGrowth (m - 1) r (h ∘ X) x (Kc * M * B ^ r) t :=
    Hc (m - 1) hX hh ht hB hM (hXg.mono ht (Nat.sub_le _ _) (Nat.le_succ r) le_rfl)
  have hdX : ShiftGrowth (m - 1) r (fderiv ℝ X) x B t := by
    have hX' : ShiftGrowth ((m - 1) + 1) (r + 1) X x B t := by
      rwa [Nat.sub_add_cancel hm]
    exact hX'.deriv
  have h1 : ShiftGrowth (m - 1) r (fun y => curvedTri n q (h (X y))) x
      (‖curvedTri n q‖ * (Kc * M * B ^ r)) t :=
    hht.clm (hh.comp hX).atPt (curvedTri n q)
  have h1r : Reg (fun y => curvedTri n q (h (X y))) x :=
    (reg_clm (curvedTri n q) ((h ∘ X) x)).comp (f := h ∘ X) (hh.comp hX)
  have h2 : ShiftGrowth (m - 1) r (fun y => curvedTri n q (h (X y)) (fderiv ℝ X y)) x
      (‖ContinuousLinearMap.id ℝ (Lin (Slope n q) (Lin (Slope n q) (Mat n)))‖ * 2 ^ r *
        (‖curvedTri n q‖ * (Kc * M * B ^ r)) * B) t :=
    h1.bilin hdX ht h1r hX.deriv (ContinuousLinearMap.id ℝ _)
  have h2r : Reg (fun y => curvedTri n q (h (X y)) (fderiv ℝ X y)) x :=
    h1r.bilin hX.deriv (ContinuousLinearMap.id ℝ _)
  have h3 := h2.bilin hdX ht h2r hX.deriv (ContinuousLinearMap.id ℝ _)
  intro i hi
  change ‖iteratedFDeriv ℝ i (fun y => curvedTri n q (h (X y)) (fderiv ℝ X y) (fderiv ℝ X y)) x‖ ≤ _
  refine (h3 i hi).trans ?_
  have hid1 : ‖ContinuousLinearMap.id ℝ (Lin (Slope n q) (Lin (Slope n q) (Mat n)))‖ ≤ 1 :=
    ContinuousLinearMap.norm_id_le
  have hid2 : ‖ContinuousLinearMap.id ℝ (Lin (Slope n q) (Mat n))‖ ≤ 1 :=
    ContinuousLinearMap.norm_id_le
  have hcoef : ‖ContinuousLinearMap.id ℝ (Lin (Slope n q) (Mat n))‖ * 2 ^ r *
      (‖ContinuousLinearMap.id ℝ (Lin (Slope n q) (Lin (Slope n q) (Mat n)))‖ * 2 ^ r *
        (‖curvedTri n q‖ * (Kc * M * B ^ r)) * B) * B ≤ K * M * B ^ (r + 2) := by
    calc
      _ ≤ 1 * 2 ^ r * (1 * 2 ^ r * (‖curvedTri n q‖ * (Kc * M * B ^ r)) * B) * B := by
        gcongr
      _ = (‖curvedTri n q‖ * 2 ^ r * 2 ^ r * Kc) * M * B ^ (r + 2) := by
        rw [pow_add]; ring
      _ ≤ K * M * B ^ (r + 2) := by gcongr; exact le_max_right _ _
  exact mul_le_mul_of_nonneg_right hcoef (pow_nonneg (zero_le_one.trans ht) _)

end ShiftGrowth

/-! ### 3. Control helpers for composition and bilinear products -/

lemma control_bilin {f : R n → F} {g : R n → G} {x : R n} {B C : ℝ}
    (hf : Control k f x B) (hg : Control k g x C)
    (hfr : Reg f x) (hgr : Reg g x) (L : F →L[ℝ] G →L[ℝ] H) :
    Control k (fun y => L (f y) (g y)) x (‖L‖ * 2 ^ k * B * C) := by
  have h1 : ShiftGrowth k k f x B 1 := ShiftGrowth.of_control hf le_rfl k
  have h2 : ShiftGrowth k k g x C 1 := ShiftGrowth.of_control hg le_rfl k
  exact (h1.bilin h2 le_rfl hfr hgr L).control_of_le le_rfl le_rfl

lemma control_eval {f : R n → Lin F G} {g : R n → F} {x : R n} {B C : ℝ}
    (hf : Control k f x B) (hg : Control k g x C)
    (hfr : Reg f x) (hgr : Reg g x) :
    Control k (fun y => f y (g y)) x (2 ^ k * B * C) := by
  refine (control_bilin hf hg hfr hgr (ContinuousLinearMap.id ℝ (Lin F G))).mono le_rfl ?_
  have hB := hf.nonneg
  have hC := hg.nonneg
  have hid : ‖ContinuousLinearMap.id ℝ (Lin F G)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  calc
    ‖ContinuousLinearMap.id ℝ (Lin F G)‖ * 2 ^ k * B * C ≤ 1 * 2 ^ k * B * C := by gcongr
    _ = 2 ^ k * B * C := by ring

lemma control_clm {f : R n → F} {x : R n} {B : ℝ}
    (hf : Control k f x B) (hfr : ContDiffAt ℝ ∞ f x) (L : F →L[ℝ] G) :
    Control k (L ∘ f) x (‖L‖ * B) := by
  have h1 : ShiftGrowth k k f x B 1 := ShiftGrowth.of_control hf le_rfl k
  exact (h1.clm hfr L).control_of_le le_rfl le_rfl

lemma control_deriv {f : R n → F} {x : R n} {B : ℝ}
    (hf : Control (k + 1) f x B) : Control k (fderiv ℝ f) x B := fun i hi => by
  rw [norm_iteratedFDeriv_fderiv]
  exact hf (i + 1) (by omega)

lemma control_prodMk {f : R n → F} {g : R n → G} {x : R n} {B : ℝ}
    (hf : Control k f x B) (hg : Control k g x B)
    (hfr : ContDiffAt ℝ ∞ f x) (hgr : ContDiffAt ℝ ∞ g x) :
    Control k (fun y => (f y, g y)) x B :=
  ((ShiftGrowth.of_control hf le_rfl k).prodMk (ShiftGrowth.of_control hg le_rfl k)
    hfr hgr).control_of_le le_rfl le_rfl

lemma control_comp {f : R n → F} {u : F → G} {x : R n} {B C : ℝ}
    (hf : Control k f x B) (hB : 1 ≤ B) (hfr : Reg f x) (hur : Reg u (f x))
    (hu : Control k u (f x) C) :
    Control k (u ∘ f) x (k.factorial * C * B ^ k) := by
  have hg : Growth 0 k f x B 1 := by
    intro i hi
    simpa using hf i (by omega)
  have hres := hg.comp le_rfl hB hfr hur hu
  intro i hi
  simpa using hres i (by omega)

lemma control_curvedTri {M : R n → Mat q} {D₁ D₂ : R n → Slope n q} {x : R n} {A B C : ℝ}
    (hM : Control k M x A) (hD₁ : Control k D₁ x B) (hD₂ : Control k D₂ x C)
    (hMr : Reg M x) (hD₁r : Reg D₁ x) (hD₂r : Reg D₂ x) :
    Control k (fun y => curvedTri n q (M y) (D₁ y) (D₂ y)) x
      (‖curvedTri n q‖ * 4 ^ k * A * B * C) := by
  have h1 := control_clm hM hMr.atPt (curvedTri n q)
  have h1r : Reg (fun y => curvedTri n q (M y)) x :=
    (reg_clm (curvedTri n q) (M x)).comp hMr
  have h2 := control_eval h1 hD₁ h1r hD₁r
  have h2r : Reg (fun y => curvedTri n q (M y) (D₁ y)) x :=
    h1r.bilin hD₁r (ContinuousLinearMap.id ℝ _)
  have h3 := control_eval h2 hD₂ h2r hD₂r
  refine h3.mono le_rfl (le_of_eq ?_)
  have h4 : (4 : ℝ) ^ k = 2 ^ k * 2 ^ k := by rw [← mul_pow]; norm_num
  rw [h4]; ring

lemma control_induced {h : R q → Mat q} {X : R n → R q} {x : R n} {M B : ℝ}
    (hh : Reg h (X x)) (hX : Reg X x) (hB : 1 ≤ B)
    (hM : Control k h (X x) M) (hXg : Control (k + 1) X x B) :
    Control k (Curved.induced h X) x
      (‖curvedTri n q‖ * 4 ^ k * (k.factorial * M * B ^ k) * B * B) :=
  control_curvedTri (control_comp (hXg.mono (Nat.le_succ k) le_rfl) hB hX hh hM)
    (control_deriv hXg) (control_deriv hXg) (hh.comp hX) hX.deriv hX.deriv

lemma control_change {h : R q → Mat q} {X V : R n → R q} {x : R n} {M B C : ℝ}
    (hh : Reg h (X x)) (hX : Reg X x) (hV : Reg V x) (hB : 1 ≤ B)
    (hM : Control (k + 1) h (X x) M)
    (hXg : Control (k + 1) X x B) (hVg : Control (k + 1) V x C) :
    Control k (Curved.change h X V) x
      (‖curvedTri n q‖ * 4 ^ k * (2 ^ k + 2) * (k.factorial * M * B ^ k) * B ^ 2 * C) := by
  have hM0 : 0 ≤ M := hM.nonneg
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  have hC0 : 0 ≤ C := hVg.nonneg
  have hdhX : Control k (fderiv ℝ h ∘ X) x (k.factorial * M * B ^ k) :=
    control_comp (hXg.mono (Nat.le_succ k) le_rfl) hB hX hh.deriv (control_deriv hM)
  have hdhV : Control k (fun y => fderiv ℝ h (X y) (V y)) x
      (2 ^ k * (k.factorial * M * B ^ k) * C) :=
    control_eval hdhX (hVg.mono (Nat.le_succ k) le_rfl) (hh.deriv.comp hX) hV
  have hdhVr : Reg (fun y => fderiv ℝ h (X y) (V y)) x :=
    (hh.deriv.comp hX).bilin hV (ContinuousLinearMap.id ℝ _)
  have h1 := control_curvedTri hdhV (control_deriv hXg) (control_deriv hXg)
    hdhVr hX.deriv hX.deriv
  have hhX : Control k (h ∘ X) x (k.factorial * M * B ^ k) :=
    control_comp (hXg.mono (Nat.le_succ k) le_rfl) hB hX hh (hM.mono (Nat.le_succ k) le_rfl)
  have h2 := control_curvedTri hhX (control_deriv hXg) (control_deriv hVg)
    (hh.comp hX) hX.deriv hV.deriv
  have h3 := control_curvedTri hhX (control_deriv hVg) (control_deriv hXg)
    (hh.comp hX) hV.deriv hX.deriv
  have h1r := reg_curvedTri hdhVr hX.deriv hX.deriv
  have h2r := reg_curvedTri (hh.comp hX) hX.deriv hV.deriv
  have h3r := reg_curvedTri (hh.comp hX) hV.deriv hX.deriv
  have hsum := (h1.add h2 h1r.atPt h2r.atPt).add h3 (h1r.add h2r).atPt h3r.atPt
  have heq : Curved.change h X V =
      (fun y => curvedTri n q (fderiv ℝ h (X y) (V y)) (fderiv ℝ X y) (fderiv ℝ X y)) +
      (fun y => curvedTri n q (h (X y)) (fderiv ℝ X y) (fderiv ℝ V y)) +
      (fun y => curvedTri n q (h (X y)) (fderiv ℝ V y) (fderiv ℝ X y)) := by
    funext y; exact change_eq_curvedTri h X V y
  rw [heq]
  refine hsum.mono le_rfl ?_
  have hBsq : B ≤ B ^ 2 := by nlinarith
  have hfac0 : 0 ≤ ‖curvedTri n q‖ * 4 ^ k * (k.factorial * M * B ^ k) * C := by positivity
  calc
    ‖curvedTri n q‖ * 4 ^ k * (2 ^ k * (k.factorial * M * B ^ k) * C) * B * B +
        ‖curvedTri n q‖ * 4 ^ k * (k.factorial * M * B ^ k) * B * C +
        ‖curvedTri n q‖ * 4 ^ k * (k.factorial * M * B ^ k) * C * B
      = (‖curvedTri n q‖ * 4 ^ k * (k.factorial * M * B ^ k) * C) * (2 ^ k * B ^ 2 + 2 * B) := by
          ring
    _ ≤ (‖curvedTri n q‖ * 4 ^ k * (k.factorial * M * B ^ k) * C) * (2 ^ k * B ^ 2 + 2 * B ^ 2) := by
          exact mul_le_mul_of_nonneg_left (by linarith) hfac0
    _ = ‖curvedTri n q‖ * 4 ^ k * (2 ^ k + 2) * (k.factorial * M * B ^ k) * B ^ 2 * C := by ring

/-! ### 4. Hadamard integral Taylor remainder for smooth ambient tensors `h` -/

/-- Coordinate Hessian representation `Fin q → Fin q → Mat q`, avoiding nested CLM
topology diamonds while remaining isometrically dominated by `fderiv ℝ (fderiv ℝ h)`. -/
abbrev HessMat (q : ℕ) := Fin q → Fin q → Mat q

/-- Evaluation of a bilinear map `R q →L R q →L Mat q` on standard basis vectors. -/
def toHessMatLinear (q : ℕ) : Lin (R q) (Lin (R q) (Mat q)) →ₗ[ℝ] HessMat q where
  toFun A a b := A (basisVector a) (basisVector b)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def toHessMat (q : ℕ) : Lin (Lin (R q) (Lin (R q) (Mat q))) (HessMat q) :=
  LinearMap.toContinuousLinearMap (toHessMatLinear q)

lemma opNorm_toHessMat_le (q : ℕ) : ‖toHessMat q‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun A => ?_
  rw [one_mul]
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg A)).mpr fun a =>
    (pi_norm_le_iff_of_nonneg (norm_nonneg A)).mpr fun b => ?_
  have h1 : ‖A (basisVector a) (basisVector b)‖ ≤ ‖A (basisVector a)‖ * ‖basisVector b‖ :=
    (A (basisVector a)).le_opNorm (basisVector b)
  have h2 : ‖A (basisVector a)‖ ≤ ‖A‖ * ‖basisVector a‖ := A.le_opNorm (basisVector a)
  have hba : ‖basisVector a‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
    rw [basisVector, Pi.single_apply]
    split <;> norm_num
  have hbb : ‖basisVector b‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
    rw [basisVector, Pi.single_apply]
    split <;> norm_num
  calc
    ‖A (basisVector a) (basisVector b)‖ ≤ (‖A‖ * ‖basisVector a‖) * ‖basisVector b‖ :=
      h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
    _ ≤ (‖A‖ * 1) * 1 := by gcongr
    _ = ‖A‖ := by ring

/-- Bilinear application of a coordinate Hessian `H : HessMat q` to two vectors `v, w : R q`. -/
def hessEval2 (q : ℕ) (H : HessMat q) : R q →ₗ[ℝ] R q →ₗ[ℝ] Mat q := by
  refine LinearMap.mk₂ ℝ (fun v w => ∑ a, ∑ b, (v a * w b) • H a b) ?_ ?_ ?_ ?_
  · intro v₁ v₂ w
    simp only [Pi.add_apply, add_mul, add_smul, Finset.sum_add_distrib]
  · intro c v w
    simp only [Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [mul_assoc]
  · intro v w₁ w₂
    simp only [Pi.add_apply, mul_add, add_smul, Finset.sum_add_distrib]
  · intro c v w
    simp only [Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
      congr 1; ring

def hessEvalLinear (q : ℕ) : HessMat q →ₗ[ℝ] Lin (R q) (Lin (R q) (Mat q)) where
  toFun H := LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp (hessEval2 q H))
  map_add' H₁ H₂ := by
    ext v w i j
    change (∑ a, ∑ b, (v a * w b) • (H₁ a b + H₂ a b)) i j =
      (∑ a, ∑ b, (v a * w b) • H₁ a b) i j + (∑ a, ∑ b, (v a * w b) • H₂ a b) i j
    simp only [smul_add, Finset.sum_add_distrib, Pi.add_apply]
  map_smul' c H := by
    ext v w i j
    change (∑ a, ∑ b, (v a * w b) • (c • H a b)) i j =
      c * (∑ a, ∑ b, (v a * w b) • H a b) i j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- Continuous linear map reconstructing a bilinear map from its coordinate Hessian `HessMat q`. -/
def hessEval (q : ℕ) : Lin (HessMat q) (Lin (R q) (Lin (R q) (Mat q))) :=
  LinearMap.toContinuousLinearMap (hessEvalLinear q)

lemma hessEval_toHessMat (A : Lin (R q) (Lin (R q) (Mat q))) (v w : R q) :
    hessEval q (toHessMat q A) v w = A v w := by
  have hbasis (u : R q) : ∑ a : Fin q, u a • basisVector a = u := by
    funext i
    simp [Finset.sum_apply, basisVector, Pi.single_apply]
  change ∑ a, ∑ b, (v a * w b) • A (basisVector a) (basisVector b) = A v w
  conv_rhs => rw [← hbasis v, ← hbasis w]
  rw [map_sum (A : R q →L[ℝ] Lin (R q) (Mat q))]
  change ∑ a, ∑ b, (v a * w b) • A (basisVector a) (basisVector b) =
    ContinuousLinearMap.apply ℝ (Mat q) (∑ b, w b • basisVector b)
      (∑ a, A (v a • basisVector a))
  rw [map_sum (ContinuousLinearMap.apply ℝ (Mat q) _)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [ContinuousLinearMap.apply_apply, map_smul]
  change ∑ b, (v a * w b) • A (basisVector a) (basisVector b) =
    v a • (A (basisVector a) (∑ b, w b • basisVector b))
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_smul, smul_smul]

/-- Second-order Hadamard integral kernel for `h : R q → Mat q` in coordinates `HessMat q`:
`Q_h(u, v) = ∫ s ∈ [0, 1], (1 - s) • toHessMat q (D²h(u + s v))`. -/
def hadamardKernel (h : R q → Mat q) (p : R q × R q) : HessMat q :=
  ∫ s in (0 : ℝ)..1, (1 - s) • toHessMat q (fderiv ℝ (fderiv ℝ h) (p.1 + s • p.2))

/-- Open set of pairs `(u, v)` whose closed segment `[u, u + v]` lies in `U`. -/
def segOpen (U : Set (R q)) : Set (R q × R q) :=
  { p | ∀ s ∈ Set.Icc (0 : ℝ) 1, p.1 + s • p.2 ∈ U }

lemma segOpen_isOpen {U : Set (R q)} (hU : IsOpen U) : IsOpen (segOpen U) := by
  have hcont : Continuous (fun z : (R q × R q) × ℝ => z.1.1 + z.2 • z.1.2) :=
    (continuous_fst.comp continuous_fst).add
      (continuous_snd.smul (continuous_snd.comp continuous_fst))
  rw [isOpen_iff_forall_mem_open]
  intro p hp
  have hpre : IsOpen ((fun z : (R q × R q) × ℝ => z.1.1 + z.2 • z.1.2) ⁻¹' U) :=
    hU.preimage hcont
  have hsub : {p} ×ˢ Set.Icc (0 : ℝ) 1 ⊆
      (fun z : (R q × R q) × ℝ => z.1.1 + z.2 • z.1.2) ⁻¹' U := by
    rintro ⟨p', s⟩ ⟨hp', hs⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hp' ⊢
    subst hp'
    exact hp s hs
  obtain ⟨W, V, hWo, hVo, hpW, hIccV, hWV⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc hpre hsub
  refine ⟨W, fun q' hq' s hs => hWV (⟨hq', hIccV hs⟩ : (q', s) ∈ W ×ˢ V), hWo, hpW rfl⟩

lemma hadamard_identity {h : R q → Mat q} {U : Set (R q)} (hU : IsOpen U)
    (hh : ContDiffOn ℝ ∞ h U) {u v : R q} (hseg : (u, v) ∈ segOpen U) :
    h (u + v) - h u - fderiv ℝ h u v = hessEval q (hadamardKernel h (u, v)) v v := by
  have huIcc : Set.uIcc (0 : ℝ) 1 = Set.Icc (0 : ℝ) 1 := Set.uIcc_of_le zero_le_one
  have hmem (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) : u + s • v ∈ U := hseg s hs
  have hline (s : ℝ) : HasDerivAt (fun t : ℝ => u + t • v) v s := by
    simpa using ((hasDerivAt_id s).smul_const v).const_add u
  have hdh (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
      HasDerivAt (fun t : ℝ => h (u + t • v)) (fderiv ℝ h (u + s • v) v) s :=
    ((hh.contDiffAt (hU.mem_nhds (hmem s hs))).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
      s (hline s)
  have hd2h (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
      HasDerivAt (fun t : ℝ => fderiv ℝ h (u + t • v) v)
        (fderiv ℝ (fderiv ℝ h) (u + s • v) v v) s := by
    have hfd : DifferentiableAt ℝ (fderiv ℝ h) (u + s • v) :=
      ((hh.contDiffAt (hU.mem_nhds (hmem s hs))).fderiv_right (m := ∞) (by simp)).differentiableAt
        (by simp)
    have h1 := hfd.hasFDerivAt.comp_hasDerivAt s (hline s)
    exact (ContinuousLinearMap.apply ℝ (Mat q) v).hasFDerivAt.comp_hasDerivAt s h1
  let F : ℝ → Mat q := fun s => h (u + s • v) + (1 - s) • fderiv ℝ h (u + s • v) v
  have hF (s : ℝ) (hs : s ∈ Set.uIcc (0 : ℝ) 1) :
      HasDerivAt F ((1 - s) • fderiv ℝ (fderiv ℝ h) (u + s • v) v v) s := by
    rw [huIcc] at hs
    have h1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) s :=
      (hasDerivAt_id s).const_sub (1 : ℝ)
    have h2 := h1.smul (hd2h s hs)
    have h3 := (hdh s hs).add h2
    convert h3 using 1
    simp only [neg_smul, one_smul]
    abel
  have hcont : ContinuousOn
      (fun s : ℝ => (1 - s) • toHessMat q (fderiv ℝ (fderiv ℝ h) (u + s • v)))
      (Set.uIcc (0 : ℝ) 1) := by
    rw [huIcc]
    have hline_cont : Continuous (fun s : ℝ => u + s • v) :=
      continuous_const.add (continuous_id.smul continuous_const)
    refine (continuous_const.sub continuous_id).continuousOn.smul ?_
    intro s hs
    have hcd : ContDiffAt ℝ ∞ (toHessMat q ∘ fderiv ℝ (fderiv ℝ h)) (u + s • v) :=
      (toHessMat q).contDiff.contDiffAt.comp _
        (((hh.contDiffAt (hU.mem_nhds (hmem s hs))).fderiv_right (m := ∞)
          (by simp)).fderiv_right (m := ∞) (by simp))
    exact (hcd.continuousAt.comp (f := fun s : ℝ => u + s • v)
      hline_cont.continuousAt).continuousWithinAt
  have hint : IntervalIntegrable
      (fun s : ℝ => (1 - s) • toHessMat q (fderiv ℝ (fderiv ℝ h) (u + s • v)))
      volume 0 1 := hcont.intervalIntegrable
  let evalV : Lin (HessMat q) (Mat q) :=
    ((ContinuousLinearMap.apply ℝ (Mat q) v).comp
      (ContinuousLinearMap.apply ℝ (Lin (R q) (Mat q)) v)).comp (hessEval q)
  have hcongr (s : ℝ) : (1 - s) • fderiv ℝ (fderiv ℝ h) (u + s • v) v v =
      evalV ((1 - s) • toHessMat q (fderiv ℝ (fderiv ℝ h) (u + s • v))) := by
    rw [map_smul]
    exact congrArg ((1 - s) • ·) (hessEval_toHessMat _ v v).symm
  have hFT := intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    ((evalV.continuous.comp_continuousOn hcont).congr (fun s _ => hcongr s)).intervalIntegrable
  have heval : (∫ s in (0 : ℝ)..1, (1 - s) • fderiv ℝ (fderiv ℝ h) (u + s • v) v v) =
      hessEval q (hadamardKernel h (u, v)) v v := by
    simp_rw [hcongr]
    exact evalV.intervalIntegral_comp_comm hint
  rw [← heval, hFT]
  simp only [F, one_smul, zero_smul, add_zero, sub_self, sub_zero]
  abel

lemma hadamardKernel_contDiffOn {h : R q → Mat q} {U : Set (R q)} (hU : IsOpen U)
    (hh : ContDiffOn ℝ ∞ h U) :
    ContDiffOn ℝ ∞ (hadamardKernel h) (segOpen U) := by
  let g : (R q × R q) → ℝ → HessMat q :=
    fun p s => (1 - s) • toHessMat q (fderiv ℝ (fderiv ℝ h) (p.1 + s • p.2))
  change ContDiffOn ℝ ∞ (fun p => ∫ s in (0 : ℝ)..1, g p s) (segOpen U)
  refine ContDiffOn.parametric_intervalIntegral (segOpen_isOpen hU) ?_
  have hsub : MapsTo (fun z : (R q × R q) × ℝ => z.1.1 + z.2 • z.1.2)
      (segOpen U ×ˢ Set.uIcc (0 : ℝ) 1) U := by
    rintro ⟨p, s⟩ ⟨hp, hs⟩
    rw [Set.uIcc_of_le zero_le_one] at hs
    exact hp s hs
  have hd2 : ContDiffOn ℝ ∞ (toHessMat q ∘ fderiv ℝ (fderiv ℝ h)) U := fun y hy =>
    ((toHessMat q).contDiff.contDiffAt.comp y
      (((hh.contDiffAt (hU.mem_nhds hy)).fderiv_right (m := ∞)
        (by simp)).fderiv_right (m := ∞) (by simp))).contDiffWithinAt
  have hmap : ContDiff ℝ ∞ (fun z : (R q × R q) × ℝ => z.1.1 + z.2 • z.1.2) :=
    (contDiff_fst.comp contDiff_fst).add (contDiff_snd.smul (contDiff_snd.comp contDiff_fst))
  exact (contDiff_const.sub contDiff_snd).contDiffOn.smul (hd2.comp hmap.contDiffOn hsub)

/-- Spatial `iteratedFDeriv` of a 2-variable smooth function `f : A → ℝ → B` equals the
restriction of `iteratedFDeriv ℝ j f.uncurry` along `inl : A →L A × ℝ`. -/
lemma iteratedFDeriv_fst_eq_comp_inl {A B : Type}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    {f : A → ℝ → B} {W : Set A} {V : Set ℝ} (hW : IsOpen W) (hV : IsOpen V)
    (hf : ContDiffOn ℝ ∞ f.uncurry (W ×ˢ V)) (j : ℕ) :
    ∀ a ∈ W, ∀ s ∈ V,
      iteratedFDeriv ℝ j (fun y => f y s) a =
        (iteratedFDeriv ℝ j f.uncurry (a, s)).compContinuousLinearMap
          (fun _ => ContinuousLinearMap.inl ℝ A ℝ) := by
  induction j with
  | zero =>
    intro a _ s _
    ext v; rfl
  | succ j ih =>
    intro a ha s hs
    have hWV : IsOpen (W ×ˢ V) := hW.prod hV
    let inl : A →L[ℝ] A × ℝ := ContinuousLinearMap.inl ℝ A ℝ
    let compInl : ContinuousMultilinearMap ℝ (fun _ : Fin j => A × ℝ) B →L[ℝ]
        ContinuousMultilinearMap ℝ (fun _ : Fin j => A) B :=
      ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin j => inl)
    have hev : iteratedFDeriv ℝ j (fun y => f y s) =ᶠ[𝓝 a]
        fun y => compInl (iteratedFDeriv ℝ j f.uncurry (y, s)) := by
      filter_upwards [hW.eventually_mem ha] with y hy
      exact ih y hy s hs
    have hcdj : DifferentiableAt ℝ (iteratedFDeriv ℝ j f.uncurry) (a, s) :=
      ((hf.contDiffAt (hWV.mem_nhds ⟨ha, hs⟩)).iteratedFDeriv_right (m := ∞)
        (by simp)).differentiableAt (by simp)
    have hinl : HasFDerivAt (fun y : A => (y, s)) inl a :=
      (hasFDerivAt_id a).prodMk (hasFDerivAt_const s a)
    have hfd : fderiv ℝ (iteratedFDeriv ℝ j (fun y => f y s)) a =
        compInl.comp ((fderiv ℝ (iteratedFDeriv ℝ j f.uncurry) (a, s)).comp inl) := by
      rw [hev.fderiv_eq]
      exact (compInl.hasFDerivAt.comp a (hcdj.hasFDerivAt.comp a hinl)).fderiv
    rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, hfd]
    ext v
    simp only [continuousMultilinearCurryLeftEquiv_symm_apply, ContinuousLinearMap.comp_apply,
      ContinuousMultilinearMap.compContinuousLinearMap_apply, compInl,
      ContinuousMultilinearMap.compContinuousLinearMapL_apply]
    rw [iteratedFDeriv_succ_eq_comp_left]
    rfl

/-- Differentiating a parametric interval integral `j` times commutes with `∫ s in 0..1`
when evaluated on any tuple `v : Fin j → A` (keeping every integral inside `B`). -/
lemma iteratedFDeriv_parametric_intervalIntegral_apply {A B : Type}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    [CompleteSpace B]
    {f : A → ℝ → B} {W : Set A} {V : Set ℝ}
    (hW : IsOpen W) (hV : IsOpen V) (hIcc : Set.uIcc (0 : ℝ) 1 ⊆ V)
    (hf : ContDiffOn ℝ ∞ f.uncurry (W ×ˢ V)) (j : ℕ) :
    ∀ x ∈ W, ∀ v : Fin j → A,
      iteratedFDeriv ℝ j (fun a => ∫ s in (0 : ℝ)..1, f a s) x v =
      ∫ s in (0 : ℝ)..1, iteratedFDeriv ℝ j (fun a => f a s) x v := by
  induction j with
  | zero =>
    intro x _ v
    rfl
  | succ j ih =>
    intro x hx v
    have hWV : IsOpen (W ×ˢ V) := hW.prod hV
    let v₀ : A := v 0
    let v' : Fin j → A := Fin.tail v
    let h_val : A → ℝ → B := fun a s => iteratedFDeriv ℝ j (fun y => f y s) a v'
    have hh_smooth : ContDiffOn ℝ ∞ h_val.uncurry (W ×ˢ V) := by
      let ev : ContinuousMultilinearMap ℝ (fun _ : Fin j => A × ℝ) B →L[ℝ] B :=
        ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => A × ℝ) B
          (fun l => ContinuousLinearMap.inl ℝ A ℝ (v' l))
      have hcdj : ContDiffOn ℝ ∞ (iteratedFDeriv ℝ j f.uncurry) (W ×ˢ V) := fun p hp =>
        ((hf.contDiffAt (hWV.mem_nhds hp)).iteratedFDeriv_right (m := ∞)
          (by simp)).contDiffWithinAt
      refine (ev.contDiff.comp_contDiffOn hcdj).congr ?_
      rintro ⟨a, s⟩ ⟨ha, hs⟩
      change iteratedFDeriv ℝ j (fun y => f y s) a v' =
        iteratedFDeriv ℝ j f.uncurry (a, s) (fun l => ContinuousLinearMap.inl ℝ A ℝ (v' l))
      rw [iteratedFDeriv_fst_eq_comp_inl hW hV hf j a ha s hs]
      rfl
    have hev : (fun a => iteratedFDeriv ℝ j (fun b => ∫ s in (0 : ℝ)..1, f b s) a v') =ᶠ[𝓝 x]
        fun a => ∫ s in (0 : ℝ)..1, h_val a s := by
      filter_upwards [hW.eventually_mem hx] with y hy
      exact ih y hy v'
    -- Take directional derivative along `t ↦ x + t • v₀`
    have hline_cont : Continuous (fun t : ℝ => x + t • v₀) :=
      continuous_const.add (continuous_id.smul continuous_const)
    obtain ⟨U₀, hU₀_sub, hU₀_open, h0U₀⟩ := _root_.mem_nhds_iff.mp
      (hline_cont.continuousAt (x := (0 : ℝ)) (by simpa using hW.mem_nhds hx))
    let g_line : ℝ → ℝ → B := fun t s => h_val (x + t • v₀) s
    have hg_smooth : ContDiffOn ℝ ∞ g_line.uncurry (U₀ ×ˢ V) := by
      have hmap : ContDiff ℝ ∞ (fun z : ℝ × ℝ => (x + z.1 • v₀, z.2)) :=
        (contDiff_const.add (contDiff_fst.smul contDiff_const)).prodMk contDiff_snd
      exact hh_smooth.comp hmap.contDiffOn fun z hz => ⟨hU₀_sub hz.1, hz.2⟩
    have hcd1 : ContDiffOn ℝ 1 g_line.uncurry (U₀ ×ˢ Set.uIcc (0 : ℝ) 1) :=
      (hg_smooth.mono (Set.prod_mono Subset.rfl hIcc)).of_le (by simp)
    have hfd_int := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
      (hU₀_open.mem_nhds h0U₀) hcd1
    have hderiv_int : HasDerivAt (fun t : ℝ => ∫ s in (0 : ℝ)..1, g_line t s)
        (∫ s in (0 : ℝ)..1, deriv (fun t => g_line t s) 0) 0 := by
      have h1 := hfd_int.hasDerivAt
      have heval1 : (∫ s in (0 : ℝ)..1, fderiv ℝ (fun t => g_line t s) 0) (1 : ℝ) =
          ∫ s in (0 : ℝ)..1, deriv (fun t => g_line t s) 0 := by
        let ev1 : (ℝ →L[ℝ] B) →L[ℝ] B := ContinuousLinearMap.apply ℝ B (1 : ℝ)
        have hcont_fd : ContinuousOn (fun s => fderiv ℝ (fun t => g_line t s) 0)
            (Set.uIcc (0 : ℝ) 1) := by
          have hU₀V : IsOpen (U₀ ×ˢ V) := hU₀_open.prod hV
          have hfd_s : ContDiffOn ℝ ∞ (fderiv ℝ g_line.uncurry) (U₀ ×ˢ V) := fun p hp =>
            ((hg_smooth.contDiffAt (hU₀V.mem_nhds hp)).fderiv_right (m := ∞)
              (by simp)).contDiffWithinAt
          let compInl : (ℝ × ℝ →L[ℝ] B) →L[ℝ] (ℝ →L[ℝ] B) :=
            (ContinuousLinearMap.compL ℝ ℝ (ℝ × ℝ) B).flip (ContinuousLinearMap.inl ℝ ℝ ℝ)
          have hcont_all : ContinuousOn (fun p : ℝ × ℝ => compInl (fderiv ℝ g_line.uncurry p))
              (U₀ ×ˢ V) :=
            (compInl.contDiff.comp_contDiffOn hfd_s).continuousOn
          refine (hcont_all.comp (continuousOn_const.prodMk continuousOn_id)
            (fun s hs => ⟨h0U₀, hIcc hs⟩)).congr fun s hs => ?_
          have hdiff : DifferentiableAt ℝ g_line.uncurry (0, s) :=
            (hg_smooth.contDiffAt (hU₀V.mem_nhds ⟨h0U₀, hIcc hs⟩)).differentiableAt (by simp)
          have hinl : HasFDerivAt (fun t : ℝ => (t, s)) (ContinuousLinearMap.inl ℝ ℝ ℝ) 0 :=
            (hasFDerivAt_id (0 : ℝ)).prodMk (hasFDerivAt_const s 0)
          exact (hdiff.hasFDerivAt.comp 0 hinl).fderiv
        have hcomm := ev1.intervalIntegral_comp_comm (hcont_fd.intervalIntegrable (μ := volume))
        exact hcomm.symm
      rwa [heval1] at h1
    -- Relate LHS to `deriv (fun t => ∫ s in 0..1, g_line t s) 0`
    have hF_smooth : ContDiffOn ℝ ∞ (fun a => ∫ s in (0 : ℝ)..1, f a s) W :=
      ContDiffOn.parametric_intervalIntegral hW (hf.mono (Set.prod_mono Subset.rfl hIcc))
    have hF_j_diff : DifferentiableAt ℝ
        (iteratedFDeriv ℝ j (fun a => ∫ s in (0 : ℝ)..1, f a s)) x :=
      ((hF_smooth.contDiffAt (hW.mem_nhds hx)).iteratedFDeriv_right (m := ∞)
        (by simp)).differentiableAt (by simp)
    have hline_deriv : HasDerivAt (fun t : ℝ => x + t • v₀) v₀ 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v₀).const_add x
    have hlhs_deriv : HasDerivAt
        (fun t : ℝ => iteratedFDeriv ℝ j (fun a => ∫ s in (0 : ℝ)..1, f a s) (x + t • v₀) v')
        (iteratedFDeriv ℝ (j + 1) (fun a => ∫ s in (0 : ℝ)..1, f a s) x v) 0 := by
      let ev' : ContinuousMultilinearMap ℝ (fun _ : Fin j => A) B →L[ℝ] B :=
        ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => A) B v'
      have h1 := (ev'.hasFDerivAt.comp x hF_j_diff.hasFDerivAt).comp_hasDerivAt_of_eq 0
        hline_deriv (by simp)
      have h2 : iteratedFDeriv ℝ (j + 1) (fun a => ∫ s in (0 : ℝ)..1, f a s) x v =
          (ev'.comp (fderiv ℝ (iteratedFDeriv ℝ j (fun a => ∫ s in (0 : ℝ)..1, f a s)) x)) v₀ := by
        rw [iteratedFDeriv_succ_apply_left]
        rfl
      rw [h2]
      exact h1
    have htend : Tendsto (fun t : ℝ => x + t • v₀) (𝓝 (0 : ℝ)) (𝓝 x) := by
      simpa using (hline_cont.continuousAt (x := (0 : ℝ))).tendsto
    have hev_line : (fun t : ℝ => ∫ s in (0 : ℝ)..1, g_line t s) =ᶠ[𝓝 (0 : ℝ)]
        fun t => iteratedFDeriv ℝ j (fun a => ∫ s in (0 : ℝ)..1, f a s) (x + t • v₀) v' :=
      hev.symm.comp_tendsto htend
    have heq_deriv : iteratedFDeriv ℝ (j + 1) (fun a => ∫ s in (0 : ℝ)..1, f a s) x v =
        ∫ s in (0 : ℝ)..1, deriv (fun t => g_line t s) 0 :=
      (hlhs_deriv.congr_of_eventuallyEq hev_line).unique hderiv_int
    rw [heq_deriv]
    refine intervalIntegral.integral_congr fun s hs => ?_
    have hsV : s ∈ V := hIcc hs
    have hf_s_smooth : ContDiffAt ℝ ∞ (fun a => f a s) x := by
      have hmap : ContDiffAt ℝ ∞ (fun a : A => (a, s)) x := contDiffAt_id.prodMk contDiffAt_const
      exact (hf.contDiffAt (hWV.mem_nhds ⟨hx, hsV⟩)).comp x hmap
    have hf_sj_diff : DifferentiableAt ℝ (iteratedFDeriv ℝ j (fun a => f a s)) x :=
      (hf_s_smooth.iteratedFDeriv_right (m := ∞) (by simp)).differentiableAt (by simp)
    let ev' : ContinuousMultilinearMap ℝ (fun _ : Fin j => A) B →L[ℝ] B :=
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => A) B v'
    have h1 := (ev'.hasFDerivAt.comp x hf_sj_diff.hasFDerivAt).comp_hasDerivAt_of_eq 0
      hline_deriv (by simp)
    have hval := h1.deriv
    change deriv (fun t => g_line t s) 0 = iteratedFDeriv ℝ (j + 1) (fun a => f a s) x v
    rw [iteratedFDeriv_succ_apply_left]
    exact hval

lemma hadamardKernel_control {h : R q → Mat q} {U : Set (R q)} (hU : IsOpen U)
    (hh : ContDiffOn ℝ ∞ h U) {u v : R q} (hseg : (u, v) ∈ segOpen U) {M : ℝ}
    (hM : ∀ s ∈ Set.Icc (0 : ℝ) 1, Control (k + 2) h (u + s • v) M) :
    Control k (hadamardKernel h) (u, v) (2 ^ k * M) := by
  have hM0 : 0 ≤ M := (hM 0 ⟨le_rfl, zero_le_one⟩).nonneg
  have hcont_map : Continuous (fun z : (R q × R q) × ℝ => z.1.1 + z.2 • z.1.2) :=
    (continuous_fst.comp continuous_fst).add
      (continuous_snd.smul (continuous_snd.comp continuous_fst))
  have hpre : IsOpen ((fun z : (R q × R q) × ℝ => z.1.1 + z.2 • z.1.2) ⁻¹' U) :=
    hU.preimage hcont_map
  have hsub : {(u, v)} ×ˢ Set.Icc (0 : ℝ) 1 ⊆
      (fun z : (R q × R q) × ℝ => z.1.1 + z.2 • z.1.2) ⁻¹' U := by
    rintro ⟨p', s⟩ ⟨hp', hs⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hp' ⊢
    subst hp'
    exact hseg s hs
  obtain ⟨W, V, hWo, hVo, hpW, hIccV, hWV⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc hpre hsub
  have huIcc : Set.uIcc (0 : ℝ) 1 = Set.Icc (0 : ℝ) 1 := Set.uIcc_of_le zero_le_one
  let g : (R q × R q) → ℝ → HessMat q :=
    fun p s => (1 - s) • toHessMat q (fderiv ℝ (fderiv ℝ h) (p.1 + s • p.2))
  have hg_smooth : ContDiffOn ℝ ∞ g.uncurry (W ×ˢ V) := by
    have hd2 : ContDiffOn ℝ ∞ (toHessMat q ∘ fderiv ℝ (fderiv ℝ h)) U := fun y hy =>
      ((toHessMat q).contDiff.contDiffAt.comp y
        (((hh.contDiffAt (hU.mem_nhds hy)).fderiv_right (m := ∞)
          (by simp)).fderiv_right (m := ∞) (by simp))).contDiffWithinAt
    have hmap : ContDiff ℝ ∞ (fun z : (R q × R q) × ℝ => z.1.1 + z.2 • z.1.2) :=
      (contDiff_fst.comp contDiff_fst).add (contDiff_snd.smul (contDiff_snd.comp contDiff_fst))
    exact (contDiff_const.sub contDiff_snd).contDiffOn.smul
      (hd2.comp hmap.contDiffOn fun z hz => hWV hz)
  intro i hi
  have hbound : ∀ s ∈ Set.uIoc (0 : ℝ) 1,
      ‖iteratedFDeriv ℝ i (fun a => g a s) (u, v)‖ ≤ 2 ^ k * M := by
    intro s hs
    have hs' : s ∈ Set.Icc (0 : ℝ) 1 := by
      have := Set.uIoc_subset_uIcc hs
      rwa [huIcc] at this
    let As : (R q × R q) →L[ℝ] R q :=
      ContinuousLinearMap.fst ℝ (R q) (R q) + s • ContinuousLinearMap.snd ℝ (R q) (R q)
    have hAs_norm : ‖As‖ ≤ 2 := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun p => ?_
      change ‖p.1 + s • p.2‖ ≤ 2 * ‖p‖
      calc
        ‖p.1 + s • p.2‖ ≤ ‖p.1‖ + ‖s • p.2‖ := norm_add_le _ _
        _ = ‖p.1‖ + |s| * ‖p.2‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ ‖p‖ + 1 * ‖p‖ := by
          gcongr
          · exact norm_fst_le p
          · rw [abs_of_nonneg hs'.1]; exact hs'.2
          · exact norm_snd_le p
        _ = 2 * ‖p‖ := by ring
    have hcd_h : ContDiffAt ℝ ∞ (toHessMat q ∘ fderiv ℝ (fderiv ℝ h)) (As (u, v)) :=
      (toHessMat q).contDiff.contDiffAt.comp _
        (((hh.contDiffAt (hU.mem_nhds (hseg s hs'))).fderiv_right (m := ∞)
          (by simp)).fderiv_right (m := ∞) (by simp))
    have hcomp_s : (fun a => g a s) =
        (1 - s) • ((toHessMat q ∘ fderiv ℝ (fderiv ℝ h)) ∘ As) := rfl
    rw [hcomp_s, iteratedFDeriv_const_smul_apply
      ((hcd_h.comp (u, v) As.contDiff.contDiffAt).of_le (by simp)),
      norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hs'.2)]
    have hlin : ‖iteratedFDeriv ℝ i ((toHessMat q ∘ fderiv ℝ (fderiv ℝ h)) ∘ As) (u, v)‖ ≤
        ‖iteratedFDeriv ℝ i (toHessMat q ∘ fderiv ℝ (fderiv ℝ h)) (As (u, v))‖ * ‖As‖ ^ i := by
      have hcd_open : ContDiffOn ℝ ∞ (toHessMat q ∘ fderiv ℝ (fderiv ℝ h)) U := fun y hy =>
        ((toHessMat q).contDiff.contDiffAt.comp y
          (((hh.contDiffAt (hU.mem_nhds hy)).fderiv_right (m := ∞)
            (by simp)).fderiv_right (m := ∞) (by simp))).contDiffWithinAt
      have hpre_s : IsOpen (As ⁻¹' U) := hU.preimage As.continuous
      have hmem_pre : (u, v) ∈ As ⁻¹' U := hseg s hs'
      have hmem_U : As (u, v) ∈ U := hseg s hs'
      have heq_w : iteratedFDerivWithin ℝ i ((toHessMat q ∘ fderiv ℝ (fderiv ℝ h)) ∘ As)
            (As ⁻¹' U) (u, v) =
          (iteratedFDerivWithin ℝ i (toHessMat q ∘ fderiv ℝ (fderiv ℝ h)) U (As (u, v))).compContinuousLinearMap
            (fun _ => As) :=
        As.iteratedFDerivWithin_comp_right (hcd_open.of_le (by simp : (i : WithTop ℕ∞) ≤ ∞))
          hU.uniqueDiffOn hpre_s.uniqueDiffOn hmem_pre le_rfl
      rw [iteratedFDerivWithin_of_isOpen i hpre_s hmem_pre,
        iteratedFDerivWithin_of_isOpen i hU hmem_U] at heq_w
      rw [heq_w]
      calc
        ‖(iteratedFDeriv ℝ i (toHessMat q ∘ fderiv ℝ (fderiv ℝ h)) (As (u, v))).compContinuousLinearMap
            (fun _ => As)‖
          ≤ ‖iteratedFDeriv ℝ i (toHessMat q ∘ fderiv ℝ (fderiv ℝ h)) (As (u, v))‖ *
              ∏ _ : Fin i, ‖As‖ :=
            ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
        _ = ‖iteratedFDeriv ℝ i (toHessMat q ∘ fderiv ℝ (fderiv ℝ h)) (As (u, v))‖ * ‖As‖ ^ i := by
            simp
    have hnorm_d2 : ‖iteratedFDeriv ℝ i (toHessMat q ∘ fderiv ℝ (fderiv ℝ h)) (u + s • v)‖ ≤ M := by
      have hcd_d2 : ContDiffAt ℝ ∞ (fderiv ℝ (fderiv ℝ h)) (u + s • v) :=
        ((hh.contDiffAt (hU.mem_nhds (hseg s hs'))).fderiv_right (m := ∞)
          (by simp)).fderiv_right (m := ∞) (by simp)
      calc
        ‖iteratedFDeriv ℝ i (toHessMat q ∘ fderiv ℝ (fderiv ℝ h)) (u + s • v)‖
          ≤ ‖toHessMat q‖ * ‖iteratedFDeriv ℝ i (fderiv ℝ (fderiv ℝ h)) (u + s • v)‖ :=
            (toHessMat q).norm_iteratedFDeriv_comp_left hcd_d2 (by simp)
        _ ≤ 1 * ‖iteratedFDeriv ℝ (i + 2) h (u + s • v)‖ := by
            rw [norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_fderiv]
            exact mul_le_mul_of_nonneg_right (opNorm_toHessMat_le q) (norm_nonneg _)
        _ ≤ M := by rw [one_mul]; exact hM s hs' (i + 2) (by omega)
    calc
      (1 - s) * ‖iteratedFDeriv ℝ i ((toHessMat q ∘ fderiv ℝ (fderiv ℝ h)) ∘ As) (u, v)‖
        ≤ 1 * (‖iteratedFDeriv ℝ i (toHessMat q ∘ fderiv ℝ (fderiv ℝ h)) (As (u, v))‖ * ‖As‖ ^ i) := by
          gcongr
          · linarith [hs'.1]
      _ ≤ 1 * (M * 2 ^ i) := by
          change 1 * (‖iteratedFDeriv ℝ i (toHessMat q ∘ fderiv ℝ (fderiv ℝ h)) (u + s • v)‖ *
            ‖As‖ ^ i) ≤ _
          gcongr
      _ = 2 ^ i * M := by ring
      _ ≤ 2 ^ k * M := by gcongr; norm_num
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun w => ?_
  have heq := iteratedFDeriv_parametric_intervalIntegral_apply hWo hVo (by rwa [huIcc])
    hg_smooth i (u, v) (hpW rfl) w
  change ‖iteratedFDeriv ℝ i (fun a => ∫ s in (0 : ℝ)..1, g a s) (u, v) w‖ ≤ _
  rw [heq]
  have hbound_w : ∀ s ∈ Set.uIoc (0 : ℝ) 1,
      ‖iteratedFDeriv ℝ i (fun a => g a s) (u, v) w‖ ≤ (2 ^ k * M) * ∏ l, ‖w l‖ := by
    intro s hs
    exact (iteratedFDeriv ℝ i (fun a => g a s) (u, v)).le_opNorm w |>.trans
      (mul_le_mul_of_nonneg_right (hbound s hs) (Finset.prod_nonneg fun _ _ => norm_nonneg _))
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const hbound_w

/-! ### 5. Smooth second-order curved Taylor remainder bound -/

/-- Explicit quadratic remainder constant for `curvedRemainder h X Y` at regularity order `k`. -/
def curvedRemConst (n q k : ℕ) (M B R_Y : ℝ) : ℝ :=
  ‖curvedTri n q‖ * 4 ^ k *
    (4 ^ k * (‖hessEval q‖ * (k.factorial * (2 ^ k * M) * (max B R_Y) ^ k)) * (B + R_Y) ^ 2 +
      2 * (2 ^ k * (k.factorial * M * B ^ k)) * B +
      (2 ^ k * (k.factorial * M * B ^ k)) * R_Y +
      (k.factorial * M * B ^ k))

lemma curvedRemConst_nonneg (n q k : ℕ) {M B R_Y : ℝ} (hM : 0 ≤ M) (hB : 0 ≤ B) (hR : 0 ≤ R_Y) :
    0 ≤ curvedRemConst n q k M B R_Y := by
  unfold curvedRemConst
  have hmax : 0 ≤ max B R_Y := le_max_of_le_left hB
  positivity

/-- Smooth second-order curved Taylor remainder estimate:
`‖Φ_h(X + Y) - Φ_h(X) - L_X^h Y‖_k ≤ C(n, q, k, M, B_X, R_Y) · ‖Y‖_{k+1}²`,
requiring only a cap `Control (k+1) Y x R_Y` keeping `[X x, X x + Y x]` inside the
smoothness domain `U` of `h` and an arbitrary bound `Control (k+1) Y x B_Y`. -/
theorem curvedRemainder_bound {h : R q → Mat q} {U : Set (R q)} (hU : IsOpen U)
    (hh : ContDiffOn ℝ ∞ h U) {X Y : R n → R q} {x : R n} {M B_X R_Y B_Y : ℝ}
    (hX : Reg X x) (hY : Reg Y x)
    (hseg : (X x, Y x) ∈ segOpen U)
    (hM : ∀ s ∈ Set.Icc (0 : ℝ) 1, Control (k + 2) h (X x + s • Y x) M)
    (hBX1 : 1 ≤ B_X)
    (hX_ctrl : Control (k + 1) X x B_X)
    (hY_cap : Control (k + 1) Y x R_Y)
    (hY_ctrl : Control (k + 1) Y x B_Y) :
    Control k (curvedRemainder h X Y) x (curvedRemConst n q k M B_X R_Y * B_Y ^ 2) := by
  have hM0 : 0 ≤ M := (hM 0 ⟨le_rfl, zero_le_one⟩).nonneg
  have hBX0 : 0 ≤ B_X := zero_le_one.trans hBX1
  have hR0 : 0 ≤ R_Y := hY_cap.nonneg
  have hBY0 : 0 ≤ B_Y := hY_ctrl.nonneg
  have hmax1 : 1 ≤ max B_X R_Y := hBX1.trans (le_max_left _ _)
  have hX0 : X x ∈ U := by simpa using hseg 0 ⟨le_rfl, zero_le_one⟩
  have hhX_reg : Reg h (X x) := by
    filter_upwards [hU.eventually_mem hX0] with z hz
    exact hh.contDiffAt (hU.mem_nhds hz)
  have hhM0 : Control (k + 2) h (X x) M := by
    simpa using hM 0 ⟨le_rfl, zero_le_one⟩
  -- Hadamard remainder term `R_h(y) = h(X y + Y y) - h(X y) - Dh(X y)(Y y)`
  let Rh : R n → Mat q := fun y => hessEval q (hadamardKernel h (X y, Y y)) (Y y) (Y y)
  have hQ_reg : Reg (hadamardKernel h) (X x, Y x) := by
    filter_upwards [(segOpen_isOpen hU).eventually_mem hseg] with p hp
    exact (hadamardKernel_contDiffOn hU hh).contDiffAt ((segOpen_isOpen hU).mem_nhds hp)
  have hZ_reg : Reg (fun y => (X y, Y y)) x :=
    (hX.and hY).mono fun _ hz => hz.1.prodMk hz.2
  have hQZ_reg : Reg (hadamardKernel h ∘ fun y => (X y, Y y)) x :=
    hQ_reg.comp (f := fun y => (X y, Y y)) hZ_reg
  have hEQZ_reg : Reg (hessEval q ∘ (hadamardKernel h ∘ fun y => (X y, Y y))) x :=
    (reg_clm (hessEval q) _).comp (f := hadamardKernel h ∘ fun y => (X y, Y y)) hQZ_reg
  have hRh_reg : Reg Rh x :=
    (hEQZ_reg.bilin hY (ContinuousLinearMap.id ℝ _)).bilin hY (ContinuousLinearMap.id ℝ _)
  have hQ_ctrl : Control k (hadamardKernel h) (X x, Y x) (2 ^ k * M) :=
    hadamardKernel_control hU hh hseg hM
  have hZ_ctrl : Control k (fun y => (X y, Y y)) x (max B_X R_Y) :=
    control_prodMk (hX_ctrl.mono (Nat.le_succ k) (le_max_left _ _))
      (hY_cap.mono (Nat.le_succ k) (le_max_right _ _)) hX.atPt hY.atPt
  have hQZ_ctrl : Control k (hadamardKernel h ∘ fun y => (X y, Y y)) x
      (k.factorial * (2 ^ k * M) * (max B_X R_Y) ^ k) :=
    control_comp hZ_ctrl hmax1 hZ_reg hQ_reg hQ_ctrl
  have hEQZ_ctrl := control_clm hQZ_ctrl hQZ_reg.atPt (hessEval q)
  have hRh_ctrl_raw :=
    control_eval
      (control_eval hEQZ_ctrl (hY_ctrl.mono (Nat.le_succ k) le_rfl) hEQZ_reg hY)
      (hY_ctrl.mono (Nat.le_succ k) le_rfl)
      (hEQZ_reg.bilin hY (ContinuousLinearMap.id ℝ _)) hY
  have hRh_ctrl : Control k Rh x
      (4 ^ k * (‖hessEval q‖ * (k.factorial * (2 ^ k * M) * (max B_X R_Y) ^ k)) * B_Y ^ 2) := by
    refine hRh_ctrl_raw.mono le_rfl (le_of_eq ?_)
    have h4 : (4 : ℝ) ^ k = 2 ^ k * 2 ^ k := by rw [← mul_pow]; norm_num
    rw [h4]; ring
  -- `Dh(X) Y` and `h(X)` controls
  have hdhX_ctrl : Control k (fderiv ℝ h ∘ X) x (k.factorial * M * B_X ^ k) :=
    control_comp (hX_ctrl.mono (Nat.le_succ k) le_rfl) hBX1 hX hhX_reg.deriv
      (control_deriv (hhM0.mono (by omega) le_rfl))
  have hdhY_reg : Reg (fun y => fderiv ℝ h (X y) (Y y)) x :=
    (hhX_reg.deriv.comp hX).bilin hY (ContinuousLinearMap.id ℝ _)
  have hdhY_B : Control k (fun y => fderiv ℝ h (X y) (Y y)) x
      (2 ^ k * (k.factorial * M * B_X ^ k) * B_Y) :=
    control_eval hdhX_ctrl (hY_ctrl.mono (Nat.le_succ k) le_rfl) (hhX_reg.deriv.comp hX) hY
  have hdhY_R : Control k (fun y => fderiv ℝ h (X y) (Y y)) x
      (2 ^ k * (k.factorial * M * B_X ^ k) * R_Y) :=
    control_eval hdhX_ctrl (hY_cap.mono (Nat.le_succ k) le_rfl) (hhX_reg.deriv.comp hX) hY
  have hhX_ctrl : Control k (h ∘ X) x (k.factorial * M * B_X ^ k) :=
    control_comp (hX_ctrl.mono (Nat.le_succ k) le_rfl) hBX1 hX hhX_reg
      (hhM0.mono (by omega) le_rfl)
  -- Five constituent terms
  let T1 : R n → Mat n := fun y =>
    curvedTri n q (Rh y) (fderiv ℝ X y + fderiv ℝ Y y) (fderiv ℝ X y + fderiv ℝ Y y)
  let T2 : R n → Mat n := fun y =>
    curvedTri n q (fderiv ℝ h (X y) (Y y)) (fderiv ℝ X y) (fderiv ℝ Y y)
  let T3 : R n → Mat n := fun y =>
    curvedTri n q (fderiv ℝ h (X y) (Y y)) (fderiv ℝ Y y) (fderiv ℝ X y)
  let T4 : R n → Mat n := fun y =>
    curvedTri n q (fderiv ℝ h (X y) (Y y)) (fderiv ℝ Y y) (fderiv ℝ Y y)
  let T5 : R n → Mat n := fun y =>
    curvedTri n q (h (X y)) (fderiv ℝ Y y) (fderiv ℝ Y y)
  have hT1_r : Reg T1 x := reg_curvedTri hRh_reg (hX.deriv.add hY.deriv) (hX.deriv.add hY.deriv)
  have hT2_r : Reg T2 x := reg_curvedTri hdhY_reg hX.deriv hY.deriv
  have hT3_r : Reg T3 x := reg_curvedTri hdhY_reg hY.deriv hX.deriv
  have hT4_r : Reg T4 x := reg_curvedTri hdhY_reg hY.deriv hY.deriv
  have hT5_r : Reg T5 x := reg_curvedTri (hhX_reg.comp hX) hY.deriv hY.deriv
  have hdXY_cap : Control k (fderiv ℝ X + fderiv ℝ Y) x (B_X + R_Y) :=
    (control_deriv hX_ctrl).add (control_deriv hY_cap) hX.deriv.atPt hY.deriv.atPt
  have hT1 : Control k T1 x
      (‖curvedTri n q‖ * 4 ^ k *
        (4 ^ k * (‖hessEval q‖ * (k.factorial * (2 ^ k * M) * (max B_X R_Y) ^ k)) * B_Y ^ 2) *
        (B_X + R_Y) * (B_X + R_Y)) :=
    control_curvedTri hRh_ctrl hdXY_cap hdXY_cap hRh_reg (hX.deriv.add hY.deriv) (hX.deriv.add hY.deriv)
  have hT2 : Control k T2 x
      (‖curvedTri n q‖ * 4 ^ k *
        (2 ^ k * (k.factorial * M * B_X ^ k) * B_Y) * B_X * B_Y) :=
    control_curvedTri hdhY_B (control_deriv hX_ctrl) (control_deriv hY_ctrl)
      hdhY_reg hX.deriv hY.deriv
  have hT3 : Control k T3 x
      (‖curvedTri n q‖ * 4 ^ k *
        (2 ^ k * (k.factorial * M * B_X ^ k) * B_Y) * B_Y * B_X) :=
    control_curvedTri hdhY_B (control_deriv hY_ctrl) (control_deriv hX_ctrl)
      hdhY_reg hY.deriv hX.deriv
  have hT4 : Control k T4 x
      (‖curvedTri n q‖ * 4 ^ k *
        (2 ^ k * (k.factorial * M * B_X ^ k) * R_Y) * B_Y * B_Y) :=
    control_curvedTri hdhY_R (control_deriv hY_ctrl) (control_deriv hY_ctrl)
      hdhY_reg hY.deriv hY.deriv
  have hT5 : Control k T5 x
      (‖curvedTri n q‖ * 4 ^ k * (k.factorial * M * B_X ^ k) * B_Y * B_Y) :=
    control_curvedTri hhX_ctrl (control_deriv hY_ctrl) (control_deriv hY_ctrl)
      (hhX_reg.comp hX) hY.deriv hY.deriv
  -- Germ identity `curvedRemainder h X Y =ᶠ[𝓝 x] T1 + T2 + T3 + T4 + T5`
  have heq : curvedRemainder h X Y =ᶠ[𝓝 x] T1 + T2 + T3 + T4 + T5 := by
    have hseg_ev : ∀ᶠ y in 𝓝 x, (X y, Y y) ∈ segOpen U :=
      hZ_reg.atPt.continuousAt ((segOpen_isOpen hU).mem_nhds hseg)
    have addA {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
        [NormedAddCommGroup B] [NormedSpace ℝ B] (a b : Lin A B) (z : A) :
        (a + b) z = a z + b z := rfl
    filter_upwards [hX, hY, hseg_ev] with y hyX hyY hyseg
    have hdX : DifferentiableAt ℝ X y := hyX.differentiableAt (by simp)
    have hdY : DifferentiableAt ℝ Y y := hyY.differentiableAt (by simp)
    have hhad : h (X y + Y y) = h (X y) + fderiv ℝ h (X y) (Y y) + Rh y := by
      have := hadamard_identity hU hh hyseg
      change h (X y + Y y) - h (X y) - fderiv ℝ h (X y) (Y y) = Rh y at this
      rw [← this]; abel
    have hadd_fd : fderiv ℝ (X + Y) y = fderiv ℝ X y + fderiv ℝ Y y := fderiv_add hdX hdY
    change Curved.induced h (X + Y) y - Curved.induced h X y - Curved.change h X Y y =
      T1 y + T2 y + T3 y + T4 y + T5 y
    simp only [induced_eq_curvedTri, change_eq_curvedTri, Pi.add_apply, hadd_fd, hhad,
      T1, T2, T3, T4, T5, map_add, addA]
    abel
  have hsum := (((hT1.add hT2 hT1_r.atPt hT2_r.atPt).add hT3
    (hT1_r.add hT2_r).atPt hT3_r.atPt).add hT4
    ((hT1_r.add hT2_r).add hT3_r).atPt hT4_r.atPt).add hT5
    (((hT1_r.add hT2_r).add hT3_r).add hT4_r).atPt hT5_r.atPt
  refine (hsum.congr heq.symm).mono le_rfl (le_of_eq ?_)
  unfold curvedRemConst
  ring

/-- Linear-plus-quadratic curved step bound replacing `Nash.step_bound`. -/
theorem curved_step_bound {h : R q → Mat q} {U : Set (R q)} (hU : IsOpen U)
    (hh : ContDiffOn ℝ ∞ h U) {X Y V : R n → R q} {g₀ : R n → Mat n} {x : R n}
    {M B_X R_Y B_Y B_err : ℝ}
    (hX : Reg X x) (hY : Reg Y x) (hV : Reg V x)
    (he : Curved.change h X V =ᶠ[𝓝 x] g₀ - Curved.induced h X)
    (hseg : (X x, Y x) ∈ segOpen U)
    (hM : ∀ s ∈ Set.Icc (0 : ℝ) 1, Control (k + 2) h (X x + s • Y x) M)
    (hBX1 : 1 ≤ B_X)
    (hX_ctrl : Control (k + 1) X x B_X)
    (hY_cap : Control (k + 1) Y x R_Y)
    (hY_ctrl : Control (k + 1) Y x B_Y)
    (hV_ctrl : Control (k + 1) (V - Y) x B_err) :
    Control k (g₀ - Curved.induced h (X + Y)) x
      (‖curvedTri n q‖ * 4 ^ k * (2 ^ k + 2) * (k.factorial * M * B_X ^ k) * B_X ^ 2 * B_err +
        curvedRemConst n q k M B_X R_Y * B_Y ^ 2) := by
  have hX0 : X x ∈ U := by simpa using hseg 0 ⟨le_rfl, zero_le_one⟩
  have hXY0 : X x + Y x ∈ U := by simpa using hseg 1 ⟨zero_le_one, le_rfl⟩
  have hhX_reg : Reg h (X x) := by
    filter_upwards [hU.eventually_mem hX0] with z hz
    exact hh.contDiffAt (hU.mem_nhds hz)
  have hhXY_reg : Reg h ((X + Y) x) := by
    filter_upwards [hU.eventually_mem hXY0] with z hz
    exact hh.contDiffAt (hU.mem_nhds hz)
  have hhM0 : Control (k + 1) h (X x) M :=
    (by simpa using hM 0 ⟨le_rfl, zero_le_one⟩ : Control (k + 2) h (X x) M).mono
      (Nat.le_succ _) le_rfl
  have hlin := control_change hhX_reg hX (hV.sub hY) hBX1 hhM0 hX_ctrl hV_ctrl
  have hrem := curvedRemainder_bound hU hh hX hY hseg hM hBX1 hX_ctrl hY_cap hY_ctrl
  have hrem_reg : Reg (curvedRemainder h X Y) x :=
    ((reg_induced hhXY_reg (hX.add hY)).sub (reg_induced hhX_reg hX)).sub
      (reg_change hhX_reg hX hY)
  have hstep_eq : g₀ - Curved.induced h (X + Y) =ᶠ[𝓝 x]
      Curved.change h X (V - Y) - curvedRemainder h X Y := by
    filter_upwards [he, hV, hY] with y hy hyV hyY
    have hcs := change_sub (h := h) (X := X) (hyV.differentiableAt (by simp))
      (hyY.differentiableAt (by simp))
    simp only [Pi.sub_apply, curvedRemainder] at hy ⊢
    rw [hcs, hy]
    abel
  exact (hlin.sub hrem (reg_change hhX_reg hX (hV.sub hY)).atPt hrem_reg.atPt).congr hstep_eq.symm

end Gromov.CurvedNonlinear
end
