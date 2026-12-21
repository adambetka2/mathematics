module

public import expander_cutoff.fisher_harnack

/-!
# Left–Right Commutation Varentropy Theorem & Weakly Symmetric (Gelfand-Pair) Cutoff

Formalizes the core breakthrough of this campaign — extending varentropy control beyond
non-negative Bakry–Émery curvature (`κ ≥ 0`) to general negatively curved Cayley and
vertex-transitive graphs:

1. **Twisted Left–Right Bakry–Émery `κ = 0` Contraction (`twisted_bakry_emery_zero`)**:
   On ANY finite group `Γ` with symmetric step law `μ`, right multiplication `P_s^R` commutes
   with left shifts `x ↦ g x`, yielding the pointwise curvature-free contraction
   `Γ_L(P_s^R f)(x) ≤ (P_s^R Γ_L(f))(x)` and hence
   `B_t(s) := 2 E^L_{p_{t-s}}(P_s^R ℓ_t) = 2 E^R_{p_{t-s}}(P_s^L ℓ_t) ≤ 2 E_{p_t}(ℓ_t, ℓ_t)`.
2. **Exact Left–Right Inversion-Defect Varentropy Identity (`exact_lr_varentropy_identity`)**:
   Splitting `P_s^R ℓ_t = f_bar_s + δ̃_s` into inversion-even (`f_bar_s`) and inversion-odd
   (`δ̃_s(x) = (1/2) ((P_s^R ℓ_t)(x) - (P_s^R ℓ_t)(x⁻¹))`) components, and using the
   simultaneous evolution `∂_s p_{t-s} = -L_R p_{t-s} = -L_L p_{t-s}`:
   `V(t) + 4 ∫_0^t 2 E^R_{p_{t-s}}(δ̃_s) ds = ∫_0^t B_t(s) ds - 2 ∫_0^t T_2(s) ds`,
   where `T_2(s) = ∑_{x,y} P_R(x,y) (p_{t-s}(y) - p_{t-s}(x)) (f_bar_s(y) - f_bar_s(x)) (δ̃_s(x) + δ̃_s(y))`.
3. **Inversion-Defect Varentropy Bound (`inversion_defect_varentropy_bound`)**:
   `V(t) ≤ (5 / 3) ∫_0^t B_t(s) ds + (64 / 3) D_t ≤ (10 / 3) t E_{p_t}(ℓ_t, ℓ_t) + (64 / 3) D_t`,
   where `D_t = ∫_0^t (E_{p_{t-s}}[δ̃_s²] + E_{P_R p_{t-s}}[δ̃_s²]) ds`.
4. **Zero-Defect Sharp Bound (`zero_defect_sharp_varentropy`)**:
   Whenever `δ̃_s ≡ 0`, `V(t) ≤ 2 t E_{p_t}(ℓ_t, ℓ_t) ≤ (4 (log(1/α))² + 4(t+1)/t²) t`.
5. **Universal Quotient Lift for Vertex-Transitive Graphs & Weakly Symmetric Cutoff
   (`coset_lift_varentropy_eq`, `weakly_symmetric_varentropy_bound`)**:
   Lifts ANY finite vertex-transitive graph `G` with transitive automorphism group `Γ` and
   stabilizer `K = Stab_Γ(o)` to a bi-`K`-invariant Cayley walk on `Γ` preserving varentropy
   and Fisher information identically, proving `V_G(t) ≤ (4 (log d)² + 4(t+1)/t²) t`
   unconditionally for EVERY weakly symmetric (symmetric Gelfand-pair) graph of degree `d`,
   yielding `O(√(log |V|))` cutoff for all weakly symmetric bounded-degree expanders!
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open scoped BigOperators Matrix
open Finset Filter Topology Real

namespace ExpanderCutoff

/-! ## 1. Symmetric Cayley Random Walks on Any Finite Group -/

/-- A symmetric step probability distribution `μ` on a finite group `Γ`. -/
structure CayleyWalk (Γ : Type*) [Group Γ] [Fintype Γ] [DecidableEq Γ] where
  μ : Γ → ℝ
  nonneg : ∀ g, 0 ≤ μ g
  sum_one : ∑ g, μ g = 1
  symm : ∀ g, μ g⁻¹ = μ g

namespace CayleyWalk

variable {Γ : Type*} [Group Γ] [Fintype Γ] [DecidableEq Γ]

/-- Right-multiplication kernel `P_R(x, y) = μ(x⁻¹ y)` (`x ↦ x * s`). -/
def rightKernel (W : CayleyWalk Γ) : RevKernel Γ where
  P x y := W.μ (x⁻¹ * y)
  nonneg x y := W.nonneg (x⁻¹ * y)
  row_sum x := by
    let e : Γ ≃ Γ := Equiv.mulLeft x⁻¹
    have h : ∑ y : Γ, W.μ (x⁻¹ * y) = ∑ g : Γ, W.μ g :=
      Fintype.sum_equiv e _ _ (fun y => rfl)
    rw [h, W.sum_one]
  symm x y := by
    have h : (x⁻¹ * y)⁻¹ = y⁻¹ * x := by group
    rw [← W.symm (x⁻¹ * y), h]

/-- Left-multiplication kernel `P_L(x, y) = μ(y x⁻¹)` (`x ↦ s * x`). -/
def leftKernel (W : CayleyWalk Γ) : RevKernel Γ where
  P x y := W.μ (y * x⁻¹)
  nonneg x y := W.nonneg (y * x⁻¹)
  row_sum x := by
    let e : Γ ≃ Γ := Equiv.mulRight x⁻¹
    have h : ∑ y : Γ, W.μ (y * x⁻¹) = ∑ g : Γ, W.μ g :=
      Fintype.sum_equiv e _ _ (fun y => rfl)
    rw [h, W.sum_one]
  symm x y := by
    have h : (y * x⁻¹)⁻¹ = x * y⁻¹ := by group
    rw [← W.symm (y * x⁻¹), h]

/-- Left-multiplication invariance of `P_R`: `P_R(g x, g y) = P_R(x, y)`. -/
lemma rightKernel_mul_left (W : CayleyWalk Γ) (g x y : Γ) :
    W.rightKernel.P (g * x) (g * y) = W.rightKernel.P x y := by
  change W.μ ((g * x)⁻¹ * (g * y)) = W.μ (x⁻¹ * y)
  congr 1; group

/-- Inversion conjugates `P_R` into `P_L`: `P_R(x⁻¹, y⁻¹) = P_L(x, y)`. -/
lemma rightKernel_inv (W : CayleyWalk Γ) (x y : Γ) :
    W.rightKernel.P x⁻¹ y⁻¹ = W.leftKernel.P x y := by
  change W.μ ((x⁻¹)⁻¹ * y⁻¹) = W.μ (y * x⁻¹)
  rw [inv_inv, ← W.symm (x * y⁻¹)]
  congr 1; group

/-- `P_R` and `P_L` commute as matrices on EVERY finite group `Γ`! -/
lemma right_left_P_comm (W : CayleyWalk Γ) :
    W.rightKernel.P * W.leftKernel.P = W.leftKernel.P * W.rightKernel.P := by
  ext x y
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [rightKernel, leftKernel]
  let e : Γ ≃ Γ :=
    { toFun := fun z => y * z⁻¹ * x
      invFun := fun w => x * w⁻¹ * y
      left_inv := fun z => by group
      right_inv := fun w => by group }
  refine Fintype.sum_equiv e _ _ fun z => ?_
  dsimp only [e, Equiv.coe_fn_mk]
  rw [mul_comm]
  congr 1
  · congr 1; group
  · congr 1; group

/-- Left-invariance of powers `(P_R^k)(g x, g y) = (P_R^k)(x, y)`. -/
lemma rightKernel_pow_mul_left (W : CayleyWalk Γ) :
    ∀ (k : ℕ) (g x y : Γ), (W.rightKernel.P ^ k) (g * x) (g * y) = (W.rightKernel.P ^ k) x y
  | 0, g, x, y => by
    simp only [pow_zero, Matrix.one_apply]
    have hiff : g * x = g * y ↔ x = y := mul_left_cancel_iff
    simp [hiff]
  | k + 1, g, x, y => by
    simp only [pow_succ, Matrix.mul_apply]
    let e : Γ ≃ Γ := Equiv.mulLeft g
    rw [← Fintype.sum_equiv e (fun z => (W.rightKernel.P ^ k) (g * x) (g * z) * W.rightKernel.P (g * z) (g * y))
      (fun z => (W.rightKernel.P ^ k) (g * x) z * W.rightKernel.P z (g * y)) (fun _ => rfl)]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [rightKernel_pow_mul_left W k g x z, W.rightKernel_mul_left g z y]

/-- Inversion conjugates `P_R^k` into `P_L^k`: `(P_R^k)(x⁻¹, y⁻¹) = (P_L^k)(x, y)`. -/
lemma rightKernel_pow_inv (W : CayleyWalk Γ) :
    ∀ (k : ℕ) (x y : Γ), (W.rightKernel.P ^ k) x⁻¹ y⁻¹ = (W.leftKernel.P ^ k) x y
  | 0, x, y => by
    simp only [pow_zero, Matrix.one_apply]
    have hiff : x⁻¹ = y⁻¹ ↔ x = y := inv_inj
    simp [hiff]
  | k + 1, x, y => by
    simp only [pow_succ, Matrix.mul_apply]
    let e : Γ ≃ Γ := Equiv.inv Γ
    rw [← Fintype.sum_equiv e (fun z => (W.rightKernel.P ^ k) x⁻¹ z⁻¹ * W.rightKernel.P z⁻¹ y⁻¹)
      (fun z => (W.rightKernel.P ^ k) x⁻¹ z * W.rightKernel.P z y⁻¹) (fun _ => rfl)]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [rightKernel_pow_inv W k x z, W.rightKernel_inv z y]

/-- Left-invariance of the right heat kernel: `P_t^R(g x, g y) = P_t^R(x, y)`. -/
lemma rightHeat_mul_left (W : CayleyWalk Γ) (t : ℝ) (g x y : Γ) :
    W.rightKernel.heatKernel t (g * x) (g * y) = W.rightKernel.heatKernel t x y := by
  have h1 := W.rightKernel.heatKernel_poisson_hasSum t (g * x) (g * y)
  have h2 := W.rightKernel.heatKernel_poisson_hasSum t x y
  have h1' : HasSum (fun k : ℕ => Real.exp (-t) * (t ^ k / (k.factorial : ℝ)) * (W.rightKernel.P ^ k) x y)
      (W.rightKernel.heatKernel t (g * x) (g * y)) :=
    h1.congr_fun fun k => by rw [W.rightKernel_pow_mul_left k g x y]
  exact h1'.unique h2

/-- Inversion conjugates `P_t^R` into `P_t^L`: `P_t^R(x⁻¹, y⁻¹) = P_t^L(x, y)`. -/
lemma rightHeat_inv (W : CayleyWalk Γ) (t : ℝ) (x y : Γ) :
    W.rightKernel.heatKernel t x⁻¹ y⁻¹ = W.leftKernel.heatKernel t x y := by
  have h1 := W.rightKernel.heatKernel_poisson_hasSum t x⁻¹ y⁻¹
  have h2 := W.leftKernel.heatKernel_poisson_hasSum t x y
  have h1' : HasSum (fun k : ℕ => Real.exp (-t) * (t ^ k / (k.factorial : ℝ)) * (W.leftKernel.P ^ k) x y)
      (W.rightKernel.heatKernel t x⁻¹ y⁻¹) :=
    h1.congr_fun fun k => by rw [W.rightKernel_pow_inv k x y]
  exact h1'.unique h2

/-- The heat kernel from identity `p_t(x) := P_t^R(1, x)` is inversion-symmetric: `p_t(x⁻¹) = p_t(x)`. -/
lemma heat_inv_symm (W : CayleyWalk Γ) (t : ℝ) (x : Γ) :
    W.rightKernel.heatKernel t 1 x⁻¹ = W.rightKernel.heatKernel t 1 x := by
  have h1 := W.rightHeat_mul_left t x 1 x⁻¹
  rw [mul_one, mul_inv_cancel] at h1
  rw [← h1, W.rightKernel.heatKernel_symm_apply]

/-- Identical marginals from identity: `P_t^L(1, x) = P_t^R(1, x)`. -/
lemma leftHeat_one_eq_rightHeat_one (W : CayleyWalk Γ) (t : ℝ) (x : Γ) :
    W.leftKernel.heatKernel t 1 x = W.rightKernel.heatKernel t 1 x := by
  rw [← W.rightHeat_inv t 1 x, inv_one, W.heat_inv_symm t x]

/-- For ANY inversion-even function `f` (`f(x⁻¹) = f(x)`), `(P_s^L f)(x) = (P_s^R f)(x⁻¹)`. -/
lemma applyLeft_eq_applyRight_inv (W : CayleyWalk Γ) (s : ℝ) {f : Γ → ℝ}
    (heven : ∀ x, f x⁻¹ = f x) (x : Γ) :
    W.leftKernel.applySemi s f x = W.rightKernel.applySemi s f x⁻¹ := by
  unfold RevKernel.applySemi
  simp only [Matrix.mulVec, dotProduct]
  let e : Γ ≃ Γ := Equiv.inv Γ
  rw [← Fintype.sum_equiv e (fun y => W.leftKernel.heatKernel s x y⁻¹ * f y⁻¹)
    (fun y => W.leftKernel.heatKernel s x y * f y) (fun _ => rfl)]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [heven y, ← W.rightHeat_inv s x y⁻¹, inv_inv]

/-- Simultaneous evolution: `L_L p_u = L_R p_u` identically on EVERY finite group `Γ`! -/
lemma left_gen_eq_right_gen_on_heat (W : CayleyWalk Γ) (u : ℝ) (x : Γ) :
    genApply W.leftKernel.P (fun z => W.rightKernel.heatKernel u 1 z) x =
      genApply W.rightKernel.P (fun z => W.rightKernel.heatKernel u 1 z) x := by
  have hdR := W.rightKernel.heatKernel_hasDerivAt u 1 x
  have hdL := W.leftKernel.heatKernel_hasDerivAt u 1 x
  have heq_fn : (fun s => W.leftKernel.heatKernel s 1 x) = fun s => W.rightKernel.heatKernel s 1 x :=
    funext fun s => W.leftHeat_one_eq_rightHeat_one s x
  rw [heq_fn] at hdL
  have hderiv_eq := hdL.unique hdR
  -- Rewrite both matrix products as genApply
  have hR : (W.rightKernel.gen * W.rightKernel.heatKernel u) 1 x =
      genApply W.rightKernel.P (fun z => W.rightKernel.heatKernel u 1 z) x := by
    have hsymm : (W.rightKernel.gen * W.rightKernel.heatKernel u) 1 x =
        (W.rightKernel.gen * W.rightKernel.heatKernel u) x 1 := by
      have ht1 : (W.rightKernel.gen * W.rightKernel.heatKernel u)ᵀ =
          W.rightKernel.gen * W.rightKernel.heatKernel u := by
        rw [Matrix.transpose_mul, W.rightKernel.heatKernel_symm, W.rightKernel.gen_transpose,
          W.rightKernel.heatKernel_comm_gen]
      simpa [Matrix.transpose_apply] using congr_fun (congr_fun ht1 x) 1
    rw [hsymm, genApply_eq_mulVec]
    change ∑ y, W.rightKernel.gen x y * W.rightKernel.heatKernel u y 1 =
      ∑ y, W.rightKernel.gen x y * W.rightKernel.heatKernel u 1 y
    refine Finset.sum_congr rfl fun y _ => by rw [W.rightKernel.heatKernel_symm_apply]
  have hL : (W.leftKernel.gen * W.leftKernel.heatKernel u) 1 x =
      genApply W.leftKernel.P (fun z => W.rightKernel.heatKernel u 1 z) x := by
    have hsymm : (W.leftKernel.gen * W.leftKernel.heatKernel u) 1 x =
        (W.leftKernel.gen * W.leftKernel.heatKernel u) x 1 := by
      have ht1 : (W.leftKernel.gen * W.leftKernel.heatKernel u)ᵀ =
          W.leftKernel.gen * W.leftKernel.heatKernel u := by
        rw [Matrix.transpose_mul, W.leftKernel.heatKernel_symm, W.leftKernel.gen_transpose,
          W.leftKernel.heatKernel_comm_gen]
      simpa [Matrix.transpose_apply] using congr_fun (congr_fun ht1 x) 1
    rw [hsymm, genApply_eq_mulVec]
    change ∑ y, W.leftKernel.gen x y * W.leftKernel.heatKernel u y 1 =
      ∑ y, W.leftKernel.gen x y * W.rightKernel.heatKernel u 1 y
    refine Finset.sum_congr rfl fun y _ => by
      rw [W.leftKernel.heatKernel_symm_apply, W.leftHeat_one_eq_rightHeat_one]
  rw [← hL, ← hR, hderiv_eq]

/-! ## 2. Twisted Left–Right Bakry–Émery `κ = 0` Contraction (Curvature-Free!) -/

/-- **Pointwise Twisted Bakry–Émery `κ = 0` Contraction (`twisted_bakry_emery_pointwise`)**:
Because right multiplication commutes with left shifts on EVERY group `Γ` (regardless of
negative curvature!), `Γ_L(P_s^R f)(x) ≤ (P_s^R Γ_L(f))(x)` holds pointwise for every
`f : Γ → ℝ`, `s ≥ 0`, and `x ∈ Γ`! -/
theorem twisted_bakry_emery_pointwise (W : CayleyWalk Γ) {s : ℝ} (hs : 0 ≤ s) (f : Γ → ℝ) (x : Γ) :
    carre W.leftKernel.P (W.rightKernel.applySemi s f) (W.rightKernel.applySemi s f) x ≤
      W.rightKernel.applySemi s (fun z => carre W.leftKernel.P f f z) x := by
  -- Step 1: Left-shift commutation: (P_s^R f)(g * x) - (P_s^R f)(x) = ∑_z P_s^R(x, z) (f(g * z) - f(z))
  have hshift : ∀ y : Γ,
      W.rightKernel.applySemi s f y - W.rightKernel.applySemi s f x =
        ∑ z : Γ, W.rightKernel.heatKernel s x z * (f ((y * x⁻¹) * z) - f z) := by
    intro y
    set g : Γ := y * x⁻¹
    have hgx : g * x = y := by dsimp only [g]; group
    unfold RevKernel.applySemi
    simp only [Matrix.mulVec, dotProduct]
    let e : Γ ≃ Γ := Equiv.mulLeft g
    have hsum1 : ∑ w : Γ, W.rightKernel.heatKernel s y w * f w =
        ∑ z : Γ, W.rightKernel.heatKernel s x z * f (g * z) := by
      rw [← Fintype.sum_equiv e (fun z => W.rightKernel.heatKernel s y (g * z) * f (g * z))
        (fun w => W.rightKernel.heatKernel s y w * f w) (fun _ => rfl)]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [← hgx, W.rightHeat_mul_left s g x z]
    rw [hsum1, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun z _ => by ring
  -- Step 2: Cauchy-Schwarz on the probability weights `P_s^R(x, z)`
  have hjensen : ∀ y : Γ,
      (W.rightKernel.applySemi s f y - W.rightKernel.applySemi s f x) ^ 2 ≤
        ∑ z : Γ, W.rightKernel.heatKernel s x z * (f ((y * x⁻¹) * z) - f z) ^ 2 := by
    intro y
    rw [hshift y]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun z => Real.sqrt (W.rightKernel.heatKernel s x z))
      (fun z => Real.sqrt (W.rightKernel.heatKernel s x z) * (f ((y * x⁻¹) * z) - f z))
    have hlhs : ∑ z : Γ, Real.sqrt (W.rightKernel.heatKernel s x z) *
        (Real.sqrt (W.rightKernel.heatKernel s x z) * (f ((y * x⁻¹) * z) - f z)) =
        ∑ z : Γ, W.rightKernel.heatKernel s x z * (f ((y * x⁻¹) * z) - f z) := by
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [← mul_assoc, Real.mul_self_sqrt (W.rightKernel.heatKernel_nonneg hs x z)]
    have hrhs1 : ∑ z : Γ, Real.sqrt (W.rightKernel.heatKernel s x z) ^ 2 = 1 := by
      have hsq : ∀ z, Real.sqrt (W.rightKernel.heatKernel s x z) ^ 2 = W.rightKernel.heatKernel s x z :=
        fun z => Real.sq_sqrt (W.rightKernel.heatKernel_nonneg hs x z)
      simp_rw [hsq]
      exact W.rightKernel.heatKernel_row_sum s x
    have hrhs2 : ∑ z : Γ, (Real.sqrt (W.rightKernel.heatKernel s x z) * (f ((y * x⁻¹) * z) - f z)) ^ 2 =
        ∑ z : Γ, W.rightKernel.heatKernel s x z * (f ((y * x⁻¹) * z) - f z) ^ 2 := by
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [mul_pow, Real.sq_sqrt (W.rightKernel.heatKernel_nonneg hs x z)]
    rw [hlhs, hrhs1, one_mul, hrhs2] at hcs
    exact hcs
  -- Step 3: Average over `y` with weights `(1/2) P_L(x, y) = (1/2) μ(y x⁻¹)`
  unfold carre RevKernel.applySemi
  simp only [Matrix.mulVec, dotProduct]
  calc (1 / 2 : ℝ) * ∑ y : Γ, W.leftKernel.P x y *
        (W.rightKernel.applySemi s f y - W.rightKernel.applySemi s f x) *
        (W.rightKernel.applySemi s f y - W.rightKernel.applySemi s f x)
      ≤ (1 / 2 : ℝ) * ∑ y : Γ, W.leftKernel.P x y *
          ∑ z : Γ, W.rightKernel.heatKernel s x z * (f ((y * x⁻¹) * z) - f z) ^ 2 := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => ?_) (by norm_num)
        have hrew : W.leftKernel.P x y *
            (W.rightKernel.applySemi s f y - W.rightKernel.applySemi s f x) *
            (W.rightKernel.applySemi s f y - W.rightKernel.applySemi s f x) =
            W.leftKernel.P x y * (W.rightKernel.applySemi s f y - W.rightKernel.applySemi s f x) ^ 2 := by ring
        rw [hrew]
        exact mul_le_mul_of_nonneg_left (hjensen y) (W.leftKernel.nonneg x y)
    _ = ∑ z : Γ, W.rightKernel.heatKernel s x z *
          ((1 / 2 : ℝ) * ∑ w : Γ, W.leftKernel.P z w * (f w - f z) * (f w - f z)) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ => ?_
        -- Reindex `y ↦ w = (y * x⁻¹) * z`
        let e : Γ ≃ Γ := (Equiv.mulRight x⁻¹).trans (Equiv.mulRight z)
        rw [← Fintype.sum_equiv e
          (fun y => (1 / 2 : ℝ) * (W.leftKernel.P x y * (W.rightKernel.heatKernel s x z * (f ((y * x⁻¹) * z) - f z) ^ 2)))
          (fun w => W.rightKernel.heatKernel s x z * ((1 / 2 : ℝ) * (W.leftKernel.P z w * (f w - f z) * (f w - f z))))]
        intro y
        have he : e y = (y * x⁻¹) * z := rfl
        have hP : W.leftKernel.P z (e y) = W.leftKernel.P x y := by
          change W.μ (((y * x⁻¹) * z) * z⁻¹) = W.μ (y * x⁻¹)
          congr 1; group
        rw [hP, he]; ring

/-- **Integrated Twisted Bakry–Émery Bound (`twisted_bakry_emery_dirichlet`)**:
For every `0 ≤ s ≤ t` and every `f : Γ → ℝ`,
`2 E^L_{p_{t-s}}(P_s^R f, P_s^R f) ≤ 2 E^L_{p_t}(f, f)`.
In particular, when `f` is inversion-even (e.g. `f = ℓ_t = -log p_t`),
`2 E^L_{p_{t-s}}(P_s^R f) = 2 E^R_{p_{t-s}}(P_s^L f) ≤ 2 E^R_{p_t}(f)`. -/
theorem twisted_bakry_emery_dirichlet (W : CayleyWalk Γ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (f : Γ → ℝ) :
    2 * dirichlet W.leftKernel.P (fun x => W.rightKernel.heatKernel (t - s) 1 x)
        (W.rightKernel.applySemi s f) (W.rightKernel.applySemi s f) ≤
      2 * dirichlet W.leftKernel.P (fun x => W.rightKernel.heatKernel t 1 x) f f := by
  simp_rw [dirichlet_eq_sum_carre]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  calc ∑ x : Γ, W.rightKernel.heatKernel (t - s) 1 x *
          carre W.leftKernel.P (W.rightKernel.applySemi s f) (W.rightKernel.applySemi s f) x
      ≤ ∑ x : Γ, W.rightKernel.heatKernel (t - s) 1 x *
          W.rightKernel.applySemi s (fun z => carre W.leftKernel.P f f z) x := by
        refine Finset.sum_le_sum fun x _ =>
          mul_le_mul_of_nonneg_left (W.twisted_bakry_emery_pointwise hs f x)
            (W.rightKernel.heatKernel_nonneg (by linarith) 1 x)
    _ = ∑ z : Γ, W.rightKernel.heatKernel t 1 z * carre W.leftKernel.P f f z := by
        unfold RevKernel.applySemi
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ => ?_
        have hck : ∑ x : Γ, W.rightKernel.heatKernel (t - s) 1 x * W.rightKernel.heatKernel s x z =
            W.rightKernel.heatKernel t 1 z := by
          have hadd := W.rightKernel.heatKernel_add (t - s) s
          rw [sub_add_cancel] at hadd
          simpa [Matrix.mul_apply] using (congr_fun (congr_fun hadd 1) z).symm
        calc ∑ x : Γ, W.rightKernel.heatKernel (t - s) 1 x *
              (W.rightKernel.heatKernel s x z * carre W.leftKernel.P f f z)
            = (∑ x : Γ, W.rightKernel.heatKernel (t - s) 1 x * W.rightKernel.heatKernel s x z) *
                carre W.leftKernel.P f f z := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ => by ring
          _ = W.rightKernel.heatKernel t 1 z * carre W.leftKernel.P f f z := by rw [hck]

/-- Inversion symmetry between `E^L` and `E^R`: for any inversion-even `μ`,
`dirichlet P_L μ f g = dirichlet P_R μ (f ∘ inv) (g ∘ inv)`. -/
lemma dirichlet_left_eq_right_inv (W : CayleyWalk Γ) {μ : Γ → ℝ}
    (hμ : ∀ x, μ x⁻¹ = μ x) (f g : Γ → ℝ) :
    dirichlet W.leftKernel.P μ f g =
      dirichlet W.rightKernel.P μ (fun x => f x⁻¹) (fun x => g x⁻¹) := by
  unfold dirichlet
  congr 1
  let e : Γ ≃ Γ := Equiv.inv Γ
  rw [← Fintype.sum_equiv e (fun x => ∑ y, μ x⁻¹ * W.leftKernel.P x⁻¹ y * (f y - f x⁻¹) * (g y - g x⁻¹))
    (fun x => ∑ y, μ x * W.leftKernel.P x y * (f y - f x) * (g y - g x)) (fun _ => rfl)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Fintype.sum_equiv e
    (fun y => μ x⁻¹ * W.leftKernel.P x⁻¹ y⁻¹ * (f y⁻¹ - f x⁻¹) * (g y⁻¹ - g x⁻¹))
    (fun y => μ x⁻¹ * W.leftKernel.P x⁻¹ y * (f y - f x⁻¹) * (g y - g x⁻¹)) (fun _ => rfl)]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hP : W.leftKernel.P x⁻¹ y⁻¹ = W.rightKernel.P x y := by
    rw [← W.rightKernel_inv, inv_inv, inv_inv]
  rw [hμ x, hP]

/-! ## 3. Exact Left–Right Inversion-Defect Varentropy Identity & Bound -/

/-- Exact derivative of the cross-correlation `s ↦ ⟨p_{t-s}, (P_s^R f) (P_s^L f)⟩`
for ANY inversion-even function `f`:
`d/ds ⟨p_{t-s}, g_s h_s⟩ = -2 E^R_{p_{t-s}}(g_s, h_s) + ∑_{x,y} P_R(x,y) (p_{t-s}(y) - p_{t-s}(x)) (f_bar(y) - f_bar(x)) (δ̃(x) + δ̃(y))`. -/
theorem cross_second_moment_hasDerivAt (W : CayleyWalk Γ) (t : ℝ) {f : Γ → ℝ}
    (heven : ∀ x, f x⁻¹ = f x) (s : ℝ) :
    let μ : Γ → ℝ := fun x => W.rightKernel.heatKernel (t - s) 1 x
    let g : Γ → ℝ := W.rightKernel.applySemi s f
    let h : Γ → ℝ := W.leftKernel.applySemi s f
    let fbar : Γ → ℝ := fun x => (g x + h x) / 2
    let dtil : Γ → ℝ := fun x => (g x - h x) / 2
    HasDerivAt (fun u => ∑ x, W.rightKernel.heatKernel (t - u) 1 x *
        (W.rightKernel.applySemi u f x * W.leftKernel.applySemi u f x))
      (-2 * dirichlet W.rightKernel.P μ g h +
        ∑ x, ∑ y, W.rightKernel.P x y * (μ y - μ x) * (fbar y - fbar x) * (dtil x + dtil y)) s := by
  intro μ g h fbar dtil
  -- Step 1: Differentiate termwise
  have hterm : ∀ x, HasDerivAt
      (fun u => W.rightKernel.heatKernel (t - u) 1 x *
        (W.rightKernel.applySemi u f x * W.leftKernel.applySemi u f x))
      ((-genApply W.rightKernel.P μ x) * (g x * h x) +
        μ x * (genApply W.rightKernel.P g x * h x + g x * genApply W.leftKernel.P h x)) s := by
    intro x
    have h1 : HasDerivAt (fun u => W.rightKernel.heatKernel (t - u) 1 x)
        (-genApply W.rightKernel.P μ x) s := by
      have hd := (W.rightKernel.heatKernel_hasDerivAt (t - s) 1 x).comp s
        ((hasDerivAt_const s t).sub (hasDerivAt_id' s))
      refine hd.congr_deriv ?_
      have hLμ : (W.rightKernel.gen * W.rightKernel.heatKernel (t - s)) 1 x =
          genApply W.rightKernel.P μ x := by
        have hsymm : (W.rightKernel.gen * W.rightKernel.heatKernel (t - s)) 1 x =
            (W.rightKernel.gen * W.rightKernel.heatKernel (t - s)) x 1 := by
          have ht1 : (W.rightKernel.gen * W.rightKernel.heatKernel (t - s))ᵀ =
              W.rightKernel.gen * W.rightKernel.heatKernel (t - s) := by
            rw [Matrix.transpose_mul, W.rightKernel.heatKernel_symm, W.rightKernel.gen_transpose,
              W.rightKernel.heatKernel_comm_gen]
          simpa [Matrix.transpose_apply] using congr_fun (congr_fun ht1 x) 1
        rw [hsymm, genApply_eq_mulVec]
        change ∑ y, W.rightKernel.gen x y * W.rightKernel.heatKernel (t - s) y 1 =
          ∑ y, W.rightKernel.gen x y * W.rightKernel.heatKernel (t - s) 1 y
        refine Finset.sum_congr rfl fun y _ => by rw [W.rightKernel.heatKernel_symm_apply]
      rw [hLμ]; ring
    have h2 : HasDerivAt (fun u => W.rightKernel.applySemi u f x) (genApply W.rightKernel.P g x) s := by
      simpa [genApply_eq_mulVec] using W.rightKernel.applySemi_hasDerivAt s f x
    have h3 : HasDerivAt (fun u => W.leftKernel.applySemi u f x) (genApply W.leftKernel.P h x) s := by
      simpa [genApply_eq_mulVec] using W.leftKernel.applySemi_hasDerivAt s f x
    exact h1.mul (h2.mul h3)
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun x _ => hterm x
  refine hsum.congr_deriv ?_
  -- Step 2: Use simultaneous evolution L_R μ = L_L μ and inversion symmetry!
  have hμ_inv : ∀ x, μ x⁻¹ = μ x := fun x => W.heat_inv_symm (t - s) x
  have hh_eq : ∀ x, h x = g x⁻¹ := fun x => W.applyLeft_eq_applyRight_inv s heven x
  have hLμ_eq : ∀ x, genApply W.leftKernel.P μ x = genApply W.rightKernel.P μ x :=
    fun x => W.left_gen_eq_right_gen_on_heat (t - s) x
  have hsplit :
      ∑ x, ((-genApply W.rightKernel.P μ x) * (g x * h x) +
        μ x * (genApply W.rightKernel.P g x * h x + g x * genApply W.leftKernel.P h x)) =
      (-(1 / 2 : ℝ) * ∑ x, genApply W.rightKernel.P μ x * (g x * h x) +
        ∑ x, μ x * (genApply W.rightKernel.P g x * h x)) +
      (-(1 / 2 : ℝ) * ∑ x, genApply W.leftKernel.P μ x * (g x * h x) +
        ∑ x, μ x * (g x * genApply W.leftKernel.P h x)) := by
    simp_rw [hLμ_eq]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => by ring
  rw [hsplit]
  -- Evaluate the first (right) bracket via self-adjointness + product rule
  have hbrR : -(1 / 2 : ℝ) * ∑ x, genApply W.rightKernel.P μ x * (g x * h x) +
      ∑ x, μ x * (genApply W.rightKernel.P g x * h x) =
      -dirichlet W.rightKernel.P μ g h +
        (1 / 2 : ℝ) * ∑ x, μ x * (genApply W.rightKernel.P g x * h x - g x * genApply W.rightKernel.P h x) := by
    rw [← sum_mul_genApply_symm W.rightKernel μ (fun x => g x * h x)]
    simp_rw [genApply_mul W.rightKernel.P g h]
    rw [dirichlet_eq_sum_carre]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => by ring
  -- Evaluate the second (left) bracket identically and show it equals the first by inversion!
  have hbrL : -(1 / 2 : ℝ) * ∑ x, genApply W.leftKernel.P μ x * (g x * h x) +
      ∑ x, μ x * (g x * genApply W.leftKernel.P h x) =
      -dirichlet W.leftKernel.P μ g h +
        (1 / 2 : ℝ) * ∑ x, μ x * (g x * genApply W.leftKernel.P h x - genApply W.leftKernel.P g x * h x) := by
    rw [← sum_mul_genApply_symm W.leftKernel μ (fun x => g x * h x)]
    simp_rw [genApply_mul W.leftKernel.P g h]
    rw [dirichlet_eq_sum_carre]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => by ring
  -- Inversion maps dirichlet P_L μ g h = dirichlet P_R μ h g = dirichlet P_R μ g h
  have hdir_eq : dirichlet W.leftKernel.P μ g h = dirichlet W.rightKernel.P μ g h := by
    rw [W.dirichlet_left_eq_right_inv hμ_inv g h]
    unfold dirichlet
    congr 1
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    have hg1 : g x⁻¹ = h x := (hh_eq x).symm
    have hg2 : g y⁻¹ = h y := (hh_eq y).symm
    have hh1 : h x⁻¹ = g x := by rw [hh_eq, inv_inv]
    have hh2 : h y⁻¹ = g y := by rw [hh_eq, inv_inv]
    dsimp only
    rw [hg1, hg2, hh1, hh2]; ring
  -- Inversion maps the second antisymmetric sum identically to the first!
  have hanti_eq :
      ∑ x, μ x * (g x * genApply W.leftKernel.P h x - genApply W.leftKernel.P g x * h x) =
      ∑ x, μ x * (genApply W.rightKernel.P g x * h x - g x * genApply W.rightKernel.P h x) := by
    let e : Γ ≃ Γ := Equiv.inv Γ
    rw [← Fintype.sum_equiv e
      (fun x => μ x⁻¹ * (g x⁻¹ * genApply W.leftKernel.P h x⁻¹ - genApply W.leftKernel.P g x⁻¹ * h x⁻¹))
      (fun x => μ x * (g x * genApply W.leftKernel.P h x - genApply W.leftKernel.P g x * h x))
      (fun _ => rfl)]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hgenL : ∀ (u : Γ → ℝ), genApply W.leftKernel.P u x⁻¹ =
        genApply W.rightKernel.P (fun z => u z⁻¹) x := by
      intro u
      unfold genApply
      rw [← Fintype.sum_equiv e (fun y => W.leftKernel.P x⁻¹ y⁻¹ * (u y⁻¹ - u x⁻¹))
        (fun y => W.leftKernel.P x⁻¹ y * (u y - u x⁻¹)) (fun _ => rfl)]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hP : W.leftKernel.P x⁻¹ y⁻¹ = W.rightKernel.P x y := by
        rw [← W.rightKernel_inv, inv_inv, inv_inv]
      rw [hP]
    have hLh : genApply W.leftKernel.P h x⁻¹ = genApply W.rightKernel.P g x := by
      rw [hgenL h]
      have hfun : (fun z => h z⁻¹) = g := funext fun z => by rw [hh_eq, inv_inv]
      rw [hfun]
    have hLg : genApply W.leftKernel.P g x⁻¹ = genApply W.rightKernel.P h x := by
      rw [hgenL g]
      have hfun : (fun z => g z⁻¹) = h := funext fun z => (hh_eq z).symm
      rw [hfun]
    rw [hμ_inv x, ← hh_eq x, hLh, hLg, hh_eq x⁻¹, inv_inv]; ring
  rw [hbrR, hbrL, hdir_eq, hanti_eq]
  -- Step 3: Simplify `∑ x, μ x * ((L_R g) h - g (L_R h))` to the exact triple-factor sum!
  suffices htriple :
      ∑ x, μ x * (genApply W.rightKernel.P g x * h x - g x * genApply W.rightKernel.P h x) =
      ∑ x, ∑ y, W.rightKernel.P x y * (μ y - μ x) * (fbar y - fbar x) * (dtil x + dtil y) by
    linarith
  -- Substitute `g = fbar + dtil`, `h = fbar - dtil`:
  -- `(L_R g) h - g (L_R h) = 2 * ((L_R dtil) fbar - (L_R fbar) dtil)`!
  have hgh : ∀ x, genApply W.rightKernel.P g x * h x - g x * genApply W.rightKernel.P h x =
      2 * (genApply W.rightKernel.P dtil x * fbar x - genApply W.rightKernel.P fbar x * dtil x) := by
    intro x
    have hg_eq : ∀ z, g z = fbar z + dtil z := fun z => by dsimp only [fbar, dtil]; ring
    have hh_eq' : ∀ z, h z = fbar z - dtil z := fun z => by dsimp only [fbar, dtil]; ring
    have hLg_split : genApply W.rightKernel.P g x =
        genApply W.rightKernel.P fbar x + genApply W.rightKernel.P dtil x := by
      unfold genApply; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => by rw [hg_eq y, hg_eq x]; ring
    have hLh_split : genApply W.rightKernel.P h x =
        genApply W.rightKernel.P fbar x - genApply W.rightKernel.P dtil x := by
      unfold genApply; rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y _ => by rw [hh_eq' y, hh_eq' x]; ring
    rw [hLg_split, hLh_split, hg_eq x, hh_eq' x]; ring
  simp_rw [hgh]
  -- Use self-adjointness on the first part and product rule `L_R(μ fbar) = (L_R μ) fbar + μ (L_R fbar) + 2 Γ_R(μ, fbar)`!
  have hrew1 : ∑ x, μ x * (2 * (genApply W.rightKernel.P dtil x * fbar x -
        genApply W.rightKernel.P fbar x * dtil x)) =
      2 * ((∑ x, (μ x * fbar x) * genApply W.rightKernel.P dtil x) -
           (∑ x, μ x * genApply W.rightKernel.P fbar x * dtil x)) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => by ring
  rw [hrew1, sum_mul_genApply_symm W.rightKernel (fun x => μ x * fbar x) dtil]
  simp_rw [genApply_mul W.rightKernel.P μ fbar]
  -- Notice the odd×even term `∑ x, (L_R μ)(x) * fbar(x) * dtil(x)` vanishes identically by inversion!
  have hodd_zero : ∑ x, genApply W.rightKernel.P μ x * fbar x * dtil x = 0 := by
    let e : Γ ≃ Γ := Equiv.inv Γ
    have hneg : ∑ x, genApply W.rightKernel.P μ x * fbar x * dtil x =
        -(∑ x, genApply W.rightKernel.P μ x * fbar x * dtil x) := by
      calc ∑ x, genApply W.rightKernel.P μ x * fbar x * dtil x
          = ∑ x, genApply W.rightKernel.P μ x⁻¹ * fbar x⁻¹ * dtil x⁻¹ :=
            (Fintype.sum_equiv e
              (fun x => genApply W.rightKernel.P μ x⁻¹ * fbar x⁻¹ * dtil x⁻¹)
              (fun x => genApply W.rightKernel.P μ x * fbar x * dtil x) (fun _ => rfl)).symm
        _ = -(∑ x, genApply W.rightKernel.P μ x * fbar x * dtil x) := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun x _ => ?_
            have hLμ_inv : genApply W.rightKernel.P μ x⁻¹ = genApply W.rightKernel.P μ x := by
              rw [← hLμ_eq x]
              unfold genApply
              rw [← Fintype.sum_equiv e (fun y => W.rightKernel.P x⁻¹ y⁻¹ * (μ y⁻¹ - μ x⁻¹))
                (fun y => W.rightKernel.P x⁻¹ y * (μ y - μ x⁻¹)) (fun _ => rfl)]
              refine Finset.sum_congr rfl fun y _ => ?_
              rw [W.rightKernel_inv, hμ_inv y, hμ_inv x]
            have hfbar_inv : fbar x⁻¹ = fbar x := by
              dsimp only [fbar]; rw [← hh_eq x, hh_eq x⁻¹, inv_inv]; ring
            have hdtil_inv : dtil x⁻¹ = -dtil x := by
              dsimp only [dtil]; rw [← hh_eq x, hh_eq x⁻¹, inv_inv]; ring
            rw [hLμ_inv, hfbar_inv, hdtil_inv]; ring
    linarith
  have hcancel : (∑ x, (genApply W.rightKernel.P μ x * fbar x +
        μ x * genApply W.rightKernel.P fbar x + 2 * carre W.rightKernel.P μ fbar x) * dtil x) -
      (∑ x, μ x * genApply W.rightKernel.P fbar x * dtil x) =
      2 * ∑ x, carre W.rightKernel.P μ fbar x * dtil x := by
    have hsplit2 : ∑ x, (genApply W.rightKernel.P μ x * fbar x +
        μ x * genApply W.rightKernel.P fbar x + 2 * carre W.rightKernel.P μ fbar x) * dtil x =
        (∑ x, genApply W.rightKernel.P μ x * fbar x * dtil x) +
        (∑ x, μ x * genApply W.rightKernel.P fbar x * dtil x) +
        2 * ∑ x, carre W.rightKernel.P μ fbar x * dtil x := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [hsplit2, hodd_zero]; ring
  rw [hcancel]
  -- Finally symmetrize `4 * ∑ x, carre P_R μ fbar x * dtil x` over `(x, y)`!
  unfold carre
  have h4 : 2 * (2 * ∑ x, ((1 / 2 : ℝ) * ∑ y, W.rightKernel.P x y * (μ y - μ x) * (fbar y - fbar x)) * dtil x) =
      2 * ∑ x, ∑ y, W.rightKernel.P x y * (μ y - μ x) * (fbar y - fbar x) * dtil x := by
    have hinner : ∀ x, ((1 / 2 : ℝ) * ∑ y, W.rightKernel.P x y * (μ y - μ x) * (fbar y - fbar x)) * dtil x =
        (1 / 2 : ℝ) * ∑ y, W.rightKernel.P x y * (μ y - μ x) * (fbar y - fbar x) * dtil x := by
      intro x
      rw [mul_assoc, Finset.sum_mul]
    simp_rw [hinner, ← Finset.mul_sum]; ring
  rw [h4]
  have hswap : ∑ x, ∑ y, W.rightKernel.P x y * (μ y - μ x) * (fbar y - fbar x) * dtil x =
      ∑ x, ∑ y, W.rightKernel.P x y * (μ y - μ x) * (fbar y - fbar x) * dtil y := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [W.rightKernel.symm y x]; ring
  calc 2 * ∑ x, ∑ y, W.rightKernel.P x y * (μ y - μ x) * (fbar y - fbar x) * dtil x
      = (∑ x, ∑ y, W.rightKernel.P x y * (μ y - μ x) * (fbar y - fbar x) * dtil x) +
        (∑ x, ∑ y, W.rightKernel.P x y * (μ y - μ x) * (fbar y - fbar x) * dtil y) := by
          rw [← hswap]; ring
    _ = ∑ x, ∑ y, W.rightKernel.P x y * (μ y - μ x) * (fbar y - fbar x) * (dtil x + dtil y) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun y _ => by ring

omit [Group Γ] [Fintype Γ] in
/-- Helper: finite sums of continuous real functions on `Γ` are continuous. -/
private lemma continuous_sum_group (s : Finset Γ) (φ : Γ → ℝ → ℝ)
    (hφ : ∀ a ∈ s, Continuous (φ a)) : Continuous (fun r => ∑ a ∈ s, φ a r) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hfun : (fun r => ∑ b ∈ insert a s, φ b r) = fun r => φ a r + ∑ b ∈ s, φ b r := by
      funext r; exact Finset.sum_insert ha
    rw [hfun]
    exact (hφ a (Finset.mem_insert_self a s)).add
      (ih fun b hb => hφ b (Finset.mem_insert_of_mem hb))

/-- **Exact Left–Right Inversion-Defect Varentropy Identity (`exact_lr_varentropy_identity`)**:
For EVERY finite group `Γ`, symmetric step law `W : CayleyWalk Γ`, and `t : ℝ`, setting
`p_u(x) = P_u^R(1, x)`, `ℓ_t(x) = -log p_t(x)`, `g_s = P_s^R ℓ_t`, `h_s = P_s^L ℓ_t`,
`f̄_s = (g_s + h_s)/2`, and `δ̃_s = (g_s - h_s)/2`:
`V(p_t) + 4 ∫_0^t 2 E^R_{p_{t-s}}(δ̃_s) ds = ∫_0^t 2 E^L_{p_{t-s}}(g_s) ds - 2 ∫_0^t T_2(s) ds`,
where `T_2(s) = ∑_{x,y} P_R(x,y) (p_{t-s}(y) - p_{t-s}(x)) (f̄_s(y) - f̄_s(x)) (δ̃_s(x) + δ̃_s(y))`. -/
theorem exact_lr_varentropy_identity (W : CayleyWalk Γ) (t : ℝ) :
    let ell : Γ → ℝ := fun x => -Real.log (W.rightKernel.heatKernel t 1 x)
    let μ : ℝ → Γ → ℝ := fun s x => W.rightKernel.heatKernel (t - s) 1 x
    let g : ℝ → Γ → ℝ := fun s => W.rightKernel.applySemi s ell
    let h : ℝ → Γ → ℝ := fun s => W.leftKernel.applySemi s ell
    let fbar : ℝ → Γ → ℝ := fun s x => (g s x + h s x) / 2
    let dtil : ℝ → Γ → ℝ := fun s x => (g s x - h s x) / 2
    varentropy (fun x => W.rightKernel.heatKernel t 1 x) +
      4 * ∫ s in (0 : ℝ)..t, 2 * dirichlet W.rightKernel.P (μ s) (dtil s) (dtil s) =
    (∫ s in (0 : ℝ)..t, 2 * dirichlet W.leftKernel.P (μ s) (g s) (g s)) -
      2 * ∫ s in (0 : ℝ)..t, ∑ x, ∑ y,
        W.rightKernel.P x y * (μ s y - μ s x) * (fbar s y - fbar s x) * (dtil s x + dtil s y) := by
  intro ell μ g h fbar dtil
  have heven : ∀ x, ell x⁻¹ = ell x := fun x => by dsimp only [ell]; rw [W.heat_inv_symm t x]
  -- Continuity of μ, g, h
  have hcont_μ : ∀ x, Continuous (fun s => μ s x) := fun x =>
    (W.rightKernel.heatKernel_continuous 1 x).comp (continuous_const.sub continuous_id)
  have hcont_g : ∀ x, Continuous (fun s => g s x) := fun x =>
    continuous_sum_group Finset.univ _ fun z _ => (W.rightKernel.heatKernel_continuous x z).mul continuous_const
  have hcont_h : ∀ x, Continuous (fun s => h s x) := fun x =>
    continuous_sum_group Finset.univ _ fun z _ => (W.leftKernel.heatKernel_continuous x z).mul continuous_const
  have hcont_fbar : ∀ x, Continuous (fun s => fbar s x) := fun x =>
    ((hcont_g x).add (hcont_h x)).div_const 2
  have hcont_dtil : ∀ x, Continuous (fun s => dtil s x) := fun x =>
    ((hcont_g x).sub (hcont_h x)).div_const 2
  -- Integrability of all 4 integrands
  let I_A : ℝ → ℝ := fun s => 2 * dirichlet W.rightKernel.P (μ s) (g s) (g s)
  let I_B : ℝ → ℝ := fun s => 2 * dirichlet W.leftKernel.P (μ s) (g s) (g s)
  let I_d : ℝ → ℝ := fun s => 2 * dirichlet W.rightKernel.P (μ s) (dtil s) (dtil s)
  let I_c : ℝ → ℝ := fun s => 2 * dirichlet W.rightKernel.P (μ s) (g s) (h s)
  let I_T : ℝ → ℝ := fun s => ∑ x, ∑ y,
    W.rightKernel.P x y * (μ s y - μ s x) * (fbar s y - fbar s x) * (dtil s x + dtil s y)
  have hcont_dir : ∀ (P : Matrix Γ Γ ℝ) (u v : ℝ → Γ → ℝ),
      (∀ x, Continuous (fun s => u s x)) → (∀ x, Continuous (fun s => v s x)) →
      Continuous (fun s => 2 * dirichlet P (μ s) (u s) (v s)) := by
    intro P u v hu hv
    unfold dirichlet
    refine continuous_const.mul (continuous_const.mul (continuous_sum_group Finset.univ _ fun x _ =>
      continuous_sum_group Finset.univ _ fun y _ => ?_))
    exact (((hcont_μ x).mul continuous_const).mul ((hu y).sub (hu x))).mul ((hv y).sub (hv x))
  have hcA : Continuous I_A := hcont_dir W.rightKernel.P g g hcont_g hcont_g
  have hcB : Continuous I_B := hcont_dir W.leftKernel.P g g hcont_g hcont_g
  have hcD : Continuous I_d := hcont_dir W.rightKernel.P dtil dtil hcont_dtil hcont_dtil
  have hcC : Continuous I_c := hcont_dir W.rightKernel.P g h hcont_g hcont_h
  have hcT : Continuous I_T := continuous_sum_group Finset.univ _ fun x _ =>
    continuous_sum_group Finset.univ _ fun y _ =>
      (((continuous_const.mul ((hcont_μ y).sub (hcont_μ x))).mul
        ((hcont_fbar y).sub (hcont_fbar x))).mul ((hcont_dtil x).add (hcont_dtil y)))
  -- Step 1: By FTC on ⟨μ_s, g_s h_s⟩, V(p_t) = ∫ (I_c - I_T)
  have hV_cross : varentropy (fun x => W.rightKernel.heatKernel t 1 x) =
      (∫ s in (0 : ℝ)..t, I_c s) - (∫ s in (0 : ℝ)..t, I_T s) := by
    let G : ℝ → ℝ := fun s => ∑ x, μ s x * (g s x * h s x)
    have hderivG : ∀ s ∈ Set.uIcc (0 : ℝ) t, HasDerivAt G (-I_c s + I_T s) s :=
      fun s _ => (W.cross_second_moment_hasDerivAt t heven s).congr_deriv (by dsimp only [I_c, I_T]; ring)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderivG
      ((hcC.neg.add hcT).intervalIntegrable 0 t)
    have hG0 : G 0 = ∑ x, W.rightKernel.heatKernel t 1 x * (ell x) ^ 2 := by
      simp only [G, μ, g, h, sub_zero, RevKernel.applySemi_zero]
      refine Finset.sum_congr rfl fun x _ => by ring
    have hGt : G t = (ent (fun x => W.rightKernel.heatKernel t 1 x)) ^ 2 := by
      simp only [G, μ, sub_self, RevKernel.heatKernel_zero, Matrix.one_apply]
      rw [Finset.sum_eq_single 1]
      · simp only [↓reduceIte, one_mul]
        have hg1 : g t 1 = ent (fun x => W.rightKernel.heatKernel t 1 x) := by
          unfold g RevKernel.applySemi ent ell
          simp only [Matrix.mulVec, dotProduct, mul_neg, Finset.sum_neg_distrib]
        have hh1 : h t 1 = ent (fun x => W.rightKernel.heatKernel t 1 x) := by
          dsimp only [h]
          rw [W.applyLeft_eq_applyRight_inv t heven 1, inv_one]; exact hg1
        rw [hg1, hh1]; ring
      · intro x _ hx1; simp [Ne.symm hx1]
      · intro hm; exact absurd (Finset.mem_univ 1) hm
    have hv_expand : varentropy (fun x => W.rightKernel.heatKernel t 1 x) =
        G 0 - G t := by
      rw [hG0, hGt]
      unfold varentropy ent ell
      set H := -∑ x, W.rightKernel.heatKernel t 1 x * Real.log (W.rightKernel.heatKernel t 1 x)
      have hsum1 := W.rightKernel.heatKernel_row_sum t 1
      have hmean : ∑ x, W.rightKernel.heatKernel t 1 x * (-Real.log (W.rightKernel.heatKernel t 1 x)) = H := by
        simp [H, mul_neg, Finset.sum_neg_distrib]
      calc ∑ x, W.rightKernel.heatKernel t 1 x * (-Real.log (W.rightKernel.heatKernel t 1 x) - H) ^ 2
          = (∑ x, W.rightKernel.heatKernel t 1 x * (-Real.log (W.rightKernel.heatKernel t 1 x)) ^ 2)
            - 2 * H * (∑ x, W.rightKernel.heatKernel t 1 x * (-Real.log (W.rightKernel.heatKernel t 1 x)))
            + H ^ 2 * (∑ x, W.rightKernel.heatKernel t 1 x) := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun x _ => by ring
        _ = (∑ x, W.rightKernel.heatKernel t 1 x * (-Real.log (W.rightKernel.heatKernel t 1 x)) ^ 2) - H ^ 2 := by
            rw [hmean, hsum1]; ring
    have hsplit_int : ∫ s in (0 : ℝ)..t, (-I_c s + I_T s) =
        -(∫ s in (0 : ℝ)..t, I_c s) + (∫ s in (0 : ℝ)..t, I_T s) := by
      rw [intervalIntegral.integral_add (f := fun s => -I_c s) (g := I_T)
          (hcC.neg.intervalIntegrable 0 t) (hcT.intervalIntegrable 0 t),
        intervalIntegral.integral_neg]
    rw [hv_expand, ← neg_sub (G t) (G 0), ← hftc, hsplit_int]
    ring
  -- Step 2: Pointwise polarization identity `2 I_c(s) = I_A(s) + I_B(s) - 4 I_d(s)`!
  have hpol : ∀ s, 2 * I_c s = I_A s + I_B s - 4 * I_d s := by
    intro s
    -- First show I_B s = 2 * dirichlet P_R (μ s) (h s) (h s)
    have hB_eq : I_B s = 2 * dirichlet W.rightKernel.P (μ s) (h s) (h s) := by
      dsimp only [I_B]
      rw [W.dirichlet_left_eq_right_inv (fun x => W.heat_inv_symm (t - s) x) (g s) (g s)]
      have hfun : (fun x => g s x⁻¹) = h s := funext fun x => (W.applyLeft_eq_applyRight_inv s heven x).symm
      rw [hfun]
    rw [hB_eq]
    dsimp only [I_c, I_A, I_d, dirichlet]
    have hpt : ∀ x y, 2 * (μ s x * W.rightKernel.P x y * (g s y - g s x) * (h s y - h s x)) =
        (μ s x * W.rightKernel.P x y * (g s y - g s x) * (g s y - g s x)) +
        (μ s x * W.rightKernel.P x y * (h s y - h s x) * (h s y - h s x)) -
        4 * (μ s x * W.rightKernel.P x y * (dtil s y - dtil s x) * (dtil s y - dtil s x)) := by
      intro x y; dsimp only [dtil]; ring
    have hsum_pol : 2 * (∑ x, ∑ y, μ s x * W.rightKernel.P x y * (g s y - g s x) * (h s y - h s x)) =
        (∑ x, ∑ y, μ s x * W.rightKernel.P x y * (g s y - g s x) * (g s y - g s x)) +
        (∑ x, ∑ y, μ s x * W.rightKernel.P x y * (h s y - h s x) * (h s y - h s x)) -
        4 * (∑ x, ∑ y, μ s x * W.rightKernel.P x y * (dtil s y - dtil s x) * (dtil s y - dtil s x)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y _ => hpt x y
    linarith
  -- Step 3: Integrate polarization and combine with V(p_t) = ∫ I_A!
  have hV_A : varentropy (fun x => W.rightKernel.heatKernel t 1 x) = ∫ s in (0 : ℝ)..t, I_A s :=
    varentropy_eq_integral_dirichlet W.rightKernel 1 t
  have hint_pol : 2 * (∫ s in (0 : ℝ)..t, I_c s) =
      (∫ s in (0 : ℝ)..t, I_A s) + (∫ s in (0 : ℝ)..t, I_B s) - 4 * (∫ s in (0 : ℝ)..t, I_d s) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul 4,
      ← intervalIntegral.integral_add (f := I_A) (g := I_B)
          (hcA.intervalIntegrable 0 t) (hcB.intervalIntegrable 0 t),
      ← intervalIntegral.integral_sub (f := fun s => I_A s + I_B s) (g := fun s => 4 * I_d s)
          ((hcA.add hcB).intervalIntegrable 0 t) ((hcD.const_mul 4).intervalIntegrable 0 t)]
    exact intervalIntegral.integral_congr fun s _ => hpol s
  linarith

/-- **Main Inversion-Defect Varentropy Inequality (`inversion_defect_varentropy_bound`)**:
For EVERY finite group `Γ`, symmetric step law `W : CayleyWalk Γ`, and `t ≥ 0`:
`V(p_t) ≤ (5 / 3) ∫_0^t B_t(s) ds + (64 / 3) D_t ≤ (10 / 3) t E_{p_t}(ℓ_t, ℓ_t) + (64 / 3) D_t`,
where `D_t = ∫_0^t (E_{p_{t-s}}[δ̃_s²] + E_{P_R p_{t-s}}[δ̃_s²]) ds` is the time-integrated
squared inversion defect! -/
theorem inversion_defect_varentropy_bound (W : CayleyWalk Γ) {t : ℝ} (ht : 0 ≤ t) :
    let ell : Γ → ℝ := fun x => -Real.log (W.rightKernel.heatKernel t 1 x)
    let μ : ℝ → Γ → ℝ := fun s x => W.rightKernel.heatKernel (t - s) 1 x
    let g : ℝ → Γ → ℝ := fun s => W.rightKernel.applySemi s ell
    let h : ℝ → Γ → ℝ := fun s => W.leftKernel.applySemi s ell
    let dtil : ℝ → Γ → ℝ := fun s x => (g s x - h s x) / 2
    let Dt : ℝ := ∫ s in (0 : ℝ)..t,
      ((∑ x, μ s x * (dtil s x) ^ 2) + (∑ x, (W.rightKernel.P *ᵥ μ s) x * (dtil s x) ^ 2))
    varentropy (fun x => W.rightKernel.heatKernel t 1 x) ≤
      (5 / 3 : ℝ) * (∫ s in (0 : ℝ)..t, 2 * dirichlet W.leftKernel.P (μ s) (g s) (g s)) +
        (64 / 3 : ℝ) * Dt ∧
    varentropy (fun x => W.rightKernel.heatKernel t 1 x) ≤
      (10 / 3 : ℝ) * t * dirichlet W.rightKernel.P (fun x => W.rightKernel.heatKernel t 1 x) ell ell +
        (64 / 3 : ℝ) * Dt := by
  intro ell μ g h dtil Dt
  let fbar : ℝ → Γ → ℝ := fun s x => (g s x + h s x) / 2
  have heven : ∀ x, ell x⁻¹ = ell x := fun x => by dsimp only [ell]; rw [W.heat_inv_symm t x]
  have hid := W.exact_lr_varentropy_identity t
  have hV_A : varentropy (fun x => W.rightKernel.heatKernel t 1 x) =
      ∫ s in (0 : ℝ)..t, 2 * dirichlet W.rightKernel.P (μ s) (g s) (g s) :=
    varentropy_eq_integral_dirichlet W.rightKernel 1 t
  -- Continuity helpers
  have hcont_μ : ∀ x, Continuous (fun s => μ s x) := fun x =>
    (W.rightKernel.heatKernel_continuous 1 x).comp (continuous_const.sub continuous_id)
  have hcont_g : ∀ x, Continuous (fun s => g s x) := fun x =>
    continuous_sum_group Finset.univ _ fun z _ => (W.rightKernel.heatKernel_continuous x z).mul continuous_const
  have hcont_h : ∀ x, Continuous (fun s => h s x) := fun x =>
    continuous_sum_group Finset.univ _ fun z _ => (W.leftKernel.heatKernel_continuous x z).mul continuous_const
  have hcont_fbar : ∀ x, Continuous (fun s => fbar s x) := fun x =>
    ((hcont_g x).add (hcont_h x)).div_const 2
  have hcont_dtil : ∀ x, Continuous (fun s => dtil s x) := fun x =>
    ((hcont_g x).sub (hcont_h x)).div_const 2
  have hcont_dir : ∀ (P : Matrix Γ Γ ℝ) (u : ℝ → Γ → ℝ),
      (∀ x, Continuous (fun s => u s x)) →
      Continuous (fun s => 2 * dirichlet P (μ s) (u s) (u s)) := by
    intro P u hu
    unfold dirichlet
    refine continuous_const.mul (continuous_const.mul (continuous_sum_group Finset.univ _ fun x _ =>
      continuous_sum_group Finset.univ _ fun y _ => ?_))
    exact (((hcont_μ x).mul continuous_const).mul ((hu y).sub (hu x))).mul ((hu y).sub (hu x))
  let I_A : ℝ → ℝ := fun s => 2 * dirichlet W.rightKernel.P (μ s) (g s) (g s)
  let I_B : ℝ → ℝ := fun s => 2 * dirichlet W.leftKernel.P (μ s) (g s) (g s)
  let I_d : ℝ → ℝ := fun s => 2 * dirichlet W.rightKernel.P (μ s) (dtil s) (dtil s)
  let I_T : ℝ → ℝ := fun s => ∑ x, ∑ y,
    W.rightKernel.P x y * (μ s y - μ s x) * (fbar s y - fbar s x) * (dtil s x + dtil s y)
  let I_D : ℝ → ℝ := fun s =>
    (∑ x, μ s x * (dtil s x) ^ 2) + (∑ x, (W.rightKernel.P *ᵥ μ s) x * (dtil s x) ^ 2)
  have hcA : Continuous I_A := hcont_dir W.rightKernel.P g hcont_g
  have hcB : Continuous I_B := hcont_dir W.leftKernel.P g hcont_g
  have hcD : Continuous I_d := hcont_dir W.rightKernel.P dtil hcont_dtil
  have hcT : Continuous I_T := continuous_sum_group Finset.univ _ fun x _ =>
    continuous_sum_group Finset.univ _ fun y _ =>
      (((continuous_const.mul ((hcont_μ y).sub (hcont_μ x))).mul
        ((hcont_fbar y).sub (hcont_fbar x))).mul ((hcont_dtil x).add (hcont_dtil y)))
  have hcID : Continuous I_D :=
    (continuous_sum_group Finset.univ _ fun x _ => (hcont_μ x).mul ((hcont_dtil x).pow 2)).add
      (continuous_sum_group Finset.univ _ fun x _ =>
        (continuous_sum_group Finset.univ _ fun y _ => continuous_const.mul (hcont_μ y)).mul
          ((hcont_dtil x).pow 2))
  -- Step 1: Non-negativity of ∫ I_d on [0, t]
  have hEdt_nn : 0 ≤ ∫ s in (0 : ℝ)..t, I_d s := by
    refine intervalIntegral.integral_nonneg ht fun s hs => ?_
    exact mul_nonneg (by norm_num) (dirichlet_nonneg W.rightKernel
      (fun x => W.rightKernel.heatKernel_nonneg (by linarith [hs.2]) 1 x) (dtil s))
  -- Step 2: Pointwise Young inequality `-2 * I_T s ≤ (1/4) * I_A s + (1/4) * I_B s + 16 * I_D s` for s ∈ [0, t]
  have hpt_young : ∀ s ∈ Set.Icc (0 : ℝ) t,
      -2 * I_T s ≤ (1 / 4 : ℝ) * I_A s + (1 / 4 : ℝ) * I_B s + 16 * I_D s := by
    intro s hs
    have hμ_nn : ∀ x, 0 ≤ μ s x := fun x => W.rightKernel.heatKernel_nonneg (by linarith [hs.2]) 1 x
    have hB_eq : I_B s = 2 * dirichlet W.rightKernel.P (μ s) (h s) (h s) := by
      dsimp only [I_B]
      rw [W.dirichlet_left_eq_right_inv (fun x => W.heat_inv_symm (t - s) x) (g s) (g s)]
      have hfun : (fun x => g s x⁻¹) = h s := funext fun x => (W.applyLeft_eq_applyRight_inv s heven x).symm
      rw [hfun]
    -- Termwise: -2 * (μ y - μ x) * a * b ≤ (μ x + μ y) * ((1/4) * a² + 4 * b²)
    have hterm_le : ∀ x y,
        -2 * (W.rightKernel.P x y * (μ s y - μ s x) * (fbar s y - fbar s x) * (dtil s x + dtil s y)) ≤
        W.rightKernel.P x y * (μ s x + μ s y) *
          ((1 / 4 : ℝ) * (fbar s y - fbar s x) ^ 2 + 4 * (dtil s x + dtil s y) ^ 2) := by
      intro x y
      have hPnn : 0 ≤ W.rightKernel.P x y := W.rightKernel.nonneg x y
      have hμ_abs : |μ s y - μ s x| ≤ μ s x + μ s y := by
        have h1 : |μ s y - μ s x| ≤ |μ s y| + |μ s x| := abs_sub _ _
        rw [abs_of_nonneg (hμ_nn y), abs_of_nonneg (hμ_nn x)] at h1; linarith
      set a := fbar s y - fbar s x
      set b := dtil s x + dtil s y
      have hy : 2 * |a| * |b| ≤ (1 / 4 : ℝ) * a ^ 2 + 4 * b ^ 2 := by
        have hsq : 0 ≤ ((1 / 2 : ℝ) * |a| - 2 * |b|) ^ 2 := sq_nonneg _
        have ha2 : |a| ^ 2 = a ^ 2 := sq_abs a
        have hb2 : |b| ^ 2 = b ^ 2 := sq_abs b
        nlinarith
      have h1 : -(2 * ((μ s y - μ s x) * a * b)) ≤ |μ s y - μ s x| * (2 * |a| * |b|) := by
        have hle : -((μ s y - μ s x) * a * b) ≤ |(μ s y - μ s x) * a * b| := neg_le_abs _
        rw [abs_mul, abs_mul] at hle
        linarith
      have h2 : |μ s y - μ s x| * (2 * |a| * |b|) ≤ (μ s x + μ s y) * ((1 / 4 : ℝ) * a ^ 2 + 4 * b ^ 2) := by
        calc |μ s y - μ s x| * (2 * |a| * |b|)
            ≤ (μ s x + μ s y) * (2 * |a| * |b|) :=
              mul_le_mul_of_nonneg_right hμ_abs (by positivity)
          _ ≤ (μ s x + μ s y) * ((1 / 4 : ℝ) * a ^ 2 + 4 * b ^ 2) :=
              mul_le_mul_of_nonneg_left hy (add_nonneg (hμ_nn x) (hμ_nn y))
      have hmul := mul_le_mul_of_nonneg_left (h1.trans h2) hPnn
      linarith
    have hsum1 : -2 * I_T s ≤
        (1 / 4 : ℝ) * (∑ x, ∑ y, W.rightKernel.P x y * (μ s x + μ s y) * (fbar s y - fbar s x) ^ 2) +
        4 * (∑ x, ∑ y, W.rightKernel.P x y * (μ s x + μ s y) * (dtil s x + dtil s y) ^ 2) := by
      dsimp only [I_T]
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun y _ => ?_
      linarith [hterm_le x y]
    -- Bound Part 1 (fbar gradient sum) ≤ (1/4) * I_A s + (1/4) * I_B s
    have hpart1 : (1 / 4 : ℝ) * (∑ x, ∑ y, W.rightKernel.P x y * (μ s x + μ s y) * (fbar s y - fbar s x) ^ 2) ≤
        (1 / 4 : ℝ) * I_A s + (1 / 4 : ℝ) * I_B s := by
      have hsym_fbar : ∑ x, ∑ y, W.rightKernel.P x y * (μ s x + μ s y) * (fbar s y - fbar s x) ^ 2 =
          2 * ∑ x, ∑ y, W.rightKernel.P x y * μ s x * (fbar s y - fbar s x) ^ 2 := by
        have hswap : ∑ x, ∑ y, W.rightKernel.P x y * μ s y * (fbar s y - fbar s x) ^ 2 =
            ∑ x, ∑ y, W.rightKernel.P x y * μ s x * (fbar s y - fbar s x) ^ 2 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
          rw [W.rightKernel.symm y x]; ring
        have hsp : ∑ x, ∑ y, W.rightKernel.P x y * (μ s x + μ s y) * (fbar s y - fbar s x) ^ 2 =
            (∑ x, ∑ y, W.rightKernel.P x y * μ s x * (fbar s y - fbar s x) ^ 2) +
            (∑ x, ∑ y, W.rightKernel.P x y * μ s y * (fbar s y - fbar s x) ^ 2) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun y _ => by ring
        rw [hsp, hswap]; ring
      rw [hsym_fbar, hB_eq]
      dsimp only [I_A, dirichlet]
      have hpar : ∀ x y, 2 * (fbar s y - fbar s x) ^ 2 ≤ (g s y - g s x) ^ 2 + (h s y - h s x) ^ 2 := by
        intro x y; dsimp only [fbar]
        nlinarith [sq_nonneg ((g s y - g s x) - (h s y - h s x))]
      have hle : ∑ x, ∑ y, W.rightKernel.P x y * μ s x * (2 * (fbar s y - fbar s x) ^ 2) ≤
          ∑ x, ∑ y, W.rightKernel.P x y * μ s x * ((g s y - g s x) ^ 2 + (h s y - h s x) ^ 2) :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
          mul_le_mul_of_nonneg_left (hpar x y) (mul_nonneg (W.rightKernel.nonneg x y) (hμ_nn x))
      have hlhs_eq : ∑ x, ∑ y, W.rightKernel.P x y * μ s x * (2 * (fbar s y - fbar s x) ^ 2) =
          2 * ∑ x, ∑ y, W.rightKernel.P x y * μ s x * (fbar s y - fbar s x) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
      have hrhs_eq : ∑ x, ∑ y, W.rightKernel.P x y * μ s x * ((g s y - g s x) ^ 2 + (h s y - h s x) ^ 2) =
          (∑ x, ∑ y, μ s x * W.rightKernel.P x y * (g s y - g s x) * (g s y - g s x)) +
          (∑ x, ∑ y, μ s x * W.rightKernel.P x y * (h s y - h s x) * (h s y - h s x)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun y _ => by ring
      rw [hlhs_eq, hrhs_eq] at hle
      linarith
    -- Bound Part 2 (dtil sum) ≤ 16 * I_D s
    have hpart2 : 4 * (∑ x, ∑ y, W.rightKernel.P x y * (μ s x + μ s y) * (dtil s x + dtil s y) ^ 2) ≤
        16 * I_D s := by
      have hsq2 : ∀ x y, (dtil s x + dtil s y) ^ 2 ≤ 2 * (dtil s x) ^ 2 + 2 * (dtil s y) ^ 2 := by
        intro x y; nlinarith [sq_nonneg (dtil s x - dtil s y)]
      have hle : ∑ x, ∑ y, W.rightKernel.P x y * (μ s x + μ s y) * (dtil s x + dtil s y) ^ 2 ≤
          2 * ∑ x, ∑ y, W.rightKernel.P x y * (μ s x + μ s y) * ((dtil s x) ^ 2 + (dtil s y) ^ 2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun y _ => ?_
        have hnn : 0 ≤ W.rightKernel.P x y * (μ s x + μ s y) :=
          mul_nonneg (W.rightKernel.nonneg x y) (add_nonneg (hμ_nn x) (hμ_nn y))
        have := mul_le_mul_of_nonneg_left (hsq2 x y) hnn
        linarith
      -- Compute ∑_{x,y} P_R(x,y) (μ x + μ y) (d x² + d y²) = 2 * I_D s!
      have heval : ∑ x, ∑ y, W.rightKernel.P x y * (μ s x + μ s y) * ((dtil s x) ^ 2 + (dtil s y) ^ 2) =
          2 * I_D s := by
        have hsp : ∑ x, ∑ y, W.rightKernel.P x y * (μ s x + μ s y) * ((dtil s x) ^ 2 + (dtil s y) ^ 2) =
            (∑ x, ∑ y, W.rightKernel.P x y * μ s x * (dtil s x) ^ 2) +
            (∑ x, ∑ y, W.rightKernel.P x y * μ s y * (dtil s y) ^ 2) +
            (∑ x, ∑ y, W.rightKernel.P x y * μ s y * (dtil s x) ^ 2) +
            (∑ x, ∑ y, W.rightKernel.P x y * μ s x * (dtil s y) ^ 2) := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun y _ => by ring
        have h1 : ∑ x, ∑ y, W.rightKernel.P x y * μ s x * (dtil s x) ^ 2 = ∑ x, μ s x * (dtil s x) ^ 2 := by
          refine Finset.sum_congr rfl fun x _ => ?_
          have hp : ∑ y, W.rightKernel.P x y * μ s x * (dtil s x) ^ 2 =
              (∑ y, W.rightKernel.P x y) * (μ s x * (dtil s x) ^ 2) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun y _ => by ring
          rw [hp, W.rightKernel.row_sum x, one_mul]
        have h2 : ∑ x, ∑ y, W.rightKernel.P x y * μ s y * (dtil s y) ^ 2 = ∑ x, μ s x * (dtil s x) ^ 2 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => ?_
          have hp : ∑ x, W.rightKernel.P x y * μ s y * (dtil s y) ^ 2 =
              (∑ x, W.rightKernel.P x y) * (μ s y * (dtil s y) ^ 2) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ => by ring
          rw [hp, W.rightKernel.col_sum y, one_mul]
        have h3 : ∑ x, ∑ y, W.rightKernel.P x y * μ s y * (dtil s x) ^ 2 =
            ∑ x, (W.rightKernel.P *ᵥ μ s) x * (dtil s x) ^ 2 := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [← Finset.sum_mul]; rfl
        have h4 : ∑ x, ∑ y, W.rightKernel.P x y * μ s x * (dtil s y) ^ 2 =
            ∑ x, (W.rightKernel.P *ᵥ μ s) x * (dtil s x) ^ 2 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [← Finset.sum_mul]
          congr 1
          change ∑ x, W.rightKernel.P x y * μ s x = ∑ x, W.rightKernel.P y x * μ s x
          refine Finset.sum_congr rfl fun x _ => by rw [W.rightKernel.symm x y]
        rw [hsp, h1, h2, h3, h4]
        dsimp only [I_D]; ring
      linarith
    linarith
  -- Step 3: Integrate pointwise Young bound over [0, t]
  have hint_young : -2 * (∫ s in (0 : ℝ)..t, I_T s) ≤
      (1 / 4 : ℝ) * (∫ s in (0 : ℝ)..t, I_A s) +
      (1 / 4 : ℝ) * (∫ s in (0 : ℝ)..t, I_B s) +
      16 * Dt := by
    have hL_int : IntervalIntegrable (fun s => -2 * I_T s) MeasureTheory.volume 0 t :=
      (hcT.const_mul (-2)).intervalIntegrable 0 t
    have hR1_int : IntervalIntegrable (fun s => (1 / 4 : ℝ) * I_A s) MeasureTheory.volume 0 t :=
      (hcA.const_mul (1 / 4 : ℝ)).intervalIntegrable 0 t
    have hR2_int : IntervalIntegrable (fun s => (1 / 4 : ℝ) * I_B s) MeasureTheory.volume 0 t :=
      (hcB.const_mul (1 / 4 : ℝ)).intervalIntegrable 0 t
    have hR3_int : IntervalIntegrable (fun s => 16 * I_D s) MeasureTheory.volume 0 t :=
      (hcID.const_mul 16).intervalIntegrable 0 t
    have hmono := intervalIntegral.integral_mono_on ht hL_int ((hR1_int.add hR2_int).add hR3_int) hpt_young
    rw [intervalIntegral.integral_const_mul (-2 : ℝ) I_T,
      intervalIntegral.integral_add (f := fun s => (1 / 4 : ℝ) * I_A s + (1 / 4 : ℝ) * I_B s)
        (g := fun s => 16 * I_D s) (hR1_int.add hR2_int) hR3_int,
      intervalIntegral.integral_add (f := fun s => (1 / 4 : ℝ) * I_A s)
        (g := fun s => (1 / 4 : ℝ) * I_B s) hR1_int hR2_int,
      intervalIntegral.integral_const_mul (1 / 4 : ℝ) I_A,
      intervalIntegral.integral_const_mul (1 / 4 : ℝ) I_B,
      intervalIntegral.integral_const_mul (16 : ℝ) I_D] at hmono
    exact hmono
  -- Combine with `V + 4 ∫ I_d = ∫ I_B - 2 ∫ I_T` and `V = ∫ I_A`
  have hpart_A : varentropy (fun x => W.rightKernel.heatKernel t 1 x) ≤
      (5 / 3 : ℝ) * (∫ s in (0 : ℝ)..t, I_B s) + (64 / 3 : ℝ) * Dt := by
    dsimp only [I_A, I_B, I_d, I_T] at hid hV_A hEdt_nn hint_young ⊢
    linarith
  -- Step 4: Apply Twisted Bakry-Émery `I_B s ≤ 2 E^L_{p_t}(ell) = 2 E^R_{p_t}(ell)`!
  have hB_const : ∫ s in (0 : ℝ)..t, I_B s ≤
      t * (2 * dirichlet W.rightKernel.P (fun x => W.rightKernel.heatKernel t 1 x) ell ell) := by
    have hL_eq_R : dirichlet W.leftKernel.P (fun x => W.rightKernel.heatKernel t 1 x) ell ell =
        dirichlet W.rightKernel.P (fun x => W.rightKernel.heatKernel t 1 x) ell ell := by
      rw [W.dirichlet_left_eq_right_inv (fun x => W.heat_inv_symm t x) ell ell]
      have hfun : (fun x => ell x⁻¹) = ell := funext heven
      rw [hfun]
    have hmono := intervalIntegral.integral_mono_on ht
      (hcB.intervalIntegrable (μ := MeasureTheory.volume) 0 t)
      (continuous_const.intervalIntegrable (μ := MeasureTheory.volume) 0 t)
      (fun s hs => (W.twisted_bakry_emery_dirichlet hs.1 hs.2 ell).trans_eq (by rw [hL_eq_R]))
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
    exact hmono
  refine ⟨hpart_A, ?_⟩
  linarith

/-- **Zero-Defect Sharp Varentropy Bound (`zero_defect_sharp_varentropy`)**:
Whenever the inversion defect vanishes (`∀ s ∈ [0, t], P_s^R ℓ_t = P_s^L ℓ_t`),
`V(p_t) ≤ 2 t E_{p_t}(ℓ_t, ℓ_t)` — WITH FACTOR 1 (NO `5/3` LOSS!), and combining with
`universal_fisher_bound` yields `V(p_t) ≤ (4 (log(1/α))² + 4(t+1)/t²) t`! -/
theorem zero_defect_sharp_varentropy (W : CayleyWalk Γ) {α t : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (ht : 0 < t)
    (hmin : ∀ x y, W.rightKernel.P x y ≠ 0 → α ≤ W.rightKernel.P x y)
    (hpos : ∀ x, 0 < W.rightKernel.heatKernel t 1 x)
    (hzero : ∀ s ∈ Set.Icc (0 : ℝ) t, ∀ x,
      W.rightKernel.applySemi s (fun z => -Real.log (W.rightKernel.heatKernel t 1 z)) x =
      W.leftKernel.applySemi s (fun z => -Real.log (W.rightKernel.heatKernel t 1 z)) x) :
    varentropy (fun x => W.rightKernel.heatKernel t 1 x) ≤
      (4 * (Real.log (1 / α)) ^ 2 + 4 * (t + 1) / t ^ 2) * t := by
  let ell : Γ → ℝ := fun x => -Real.log (W.rightKernel.heatKernel t 1 x)
  have heven : ∀ x, ell x⁻¹ = ell x := fun x => by dsimp only [ell]; rw [W.heat_inv_symm t x]
  have hid := W.exact_lr_varentropy_identity t
  have hdtil0 : ∀ s ∈ Set.Icc (0 : ℝ) t, ∀ x,
      (W.rightKernel.applySemi s ell x - W.leftKernel.applySemi s ell x) / 2 = 0 := by
    intro s hs x; rw [hzero s hs x]; ring
  have hI1 : ∫ s in (0 : ℝ)..t,
      2 * dirichlet W.rightKernel.P (fun x => W.rightKernel.heatKernel (t - s) 1 x)
        (fun x => (W.rightKernel.applySemi s ell x - W.leftKernel.applySemi s ell x) / 2)
        (fun x => (W.rightKernel.applySemi s ell x - W.leftKernel.applySemi s ell x) / 2) = 0 := by
    have hcongr : ∫ s in (0 : ℝ)..t,
        2 * dirichlet W.rightKernel.P (fun x => W.rightKernel.heatKernel (t - s) 1 x)
          (fun x => (W.rightKernel.applySemi s ell x - W.leftKernel.applySemi s ell x) / 2)
          (fun x => (W.rightKernel.applySemi s ell x - W.leftKernel.applySemi s ell x) / 2) =
        ∫ _s in (0 : ℝ)..t, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le ht.le] at hs
      unfold dirichlet
      have h0 : ∀ x y,
          (W.rightKernel.applySemi s ell y - W.leftKernel.applySemi s ell y) / 2 -
          (W.rightKernel.applySemi s ell x - W.leftKernel.applySemi s ell x) / 2 = 0 := by
        intro x y; rw [hdtil0 s hs y, hdtil0 s hs x, sub_zero]
      simp [h0]
    rw [hcongr, intervalIntegral.integral_zero]
  have hI2 : ∫ s in (0 : ℝ)..t, ∑ x, ∑ y,
      W.rightKernel.P x y *
        (W.rightKernel.heatKernel (t - s) 1 y - W.rightKernel.heatKernel (t - s) 1 x) *
        ((W.rightKernel.applySemi s ell y + W.leftKernel.applySemi s ell y) / 2 -
         (W.rightKernel.applySemi s ell x + W.leftKernel.applySemi s ell x) / 2) *
        ((W.rightKernel.applySemi s ell x - W.leftKernel.applySemi s ell x) / 2 +
         (W.rightKernel.applySemi s ell y - W.leftKernel.applySemi s ell y) / 2) = 0 := by
    have hcongr : ∫ s in (0 : ℝ)..t, ∑ x, ∑ y,
        W.rightKernel.P x y *
          (W.rightKernel.heatKernel (t - s) 1 y - W.rightKernel.heatKernel (t - s) 1 x) *
          ((W.rightKernel.applySemi s ell y + W.leftKernel.applySemi s ell y) / 2 -
           (W.rightKernel.applySemi s ell x + W.leftKernel.applySemi s ell x) / 2) *
          ((W.rightKernel.applySemi s ell x - W.leftKernel.applySemi s ell x) / 2 +
           (W.rightKernel.applySemi s ell y - W.leftKernel.applySemi s ell y) / 2) =
        ∫ _s in (0 : ℝ)..t, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le ht.le] at hs
      refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
      rw [hdtil0 s hs x, hdtil0 s hs y, add_zero, mul_zero]
    rw [hcongr, intervalIntegral.integral_zero]
  -- Now V(p_t) = ∫_0^t B_t(s) ds ≤ t * 2 E_{p_t}(ell) ≤ (4 (log(1/α))² + 4(t+1)/t²) * t!
  have hcont_B : Continuous (fun s => 2 * dirichlet W.leftKernel.P
      (fun x => W.rightKernel.heatKernel (t - s) 1 x)
      (W.rightKernel.applySemi s ell) (W.rightKernel.applySemi s ell)) := by
    unfold dirichlet
    have hcont_μ : ∀ x, Continuous (fun s => W.rightKernel.heatKernel (t - s) 1 x) := fun x =>
      (W.rightKernel.heatKernel_continuous 1 x).comp (continuous_const.sub continuous_id)
    have hcont_g : ∀ x, Continuous (fun s => W.rightKernel.applySemi s ell x) := fun x =>
      continuous_sum_group Finset.univ _ fun z _ => (W.rightKernel.heatKernel_continuous x z).mul continuous_const
    refine continuous_const.mul (continuous_const.mul (continuous_sum_group Finset.univ _ fun x _ =>
      continuous_sum_group Finset.univ _ fun y _ => ?_))
    exact (((hcont_μ x).mul continuous_const).mul ((hcont_g y).sub (hcont_g x))).mul ((hcont_g y).sub (hcont_g x))
  have hL_eq_R : dirichlet W.leftKernel.P (fun x => W.rightKernel.heatKernel t 1 x) ell ell =
      dirichlet W.rightKernel.P (fun x => W.rightKernel.heatKernel t 1 x) ell ell := by
    rw [W.dirichlet_left_eq_right_inv (fun x => W.heat_inv_symm t x) ell ell]
    have hfun : (fun x => ell x⁻¹) = ell := funext heven
    rw [hfun]
  have hB_le : ∫ s in (0 : ℝ)..t, 2 * dirichlet W.leftKernel.P
      (fun x => W.rightKernel.heatKernel (t - s) 1 x)
      (W.rightKernel.applySemi s ell) (W.rightKernel.applySemi s ell) ≤
      t * (2 * dirichlet W.rightKernel.P (fun x => W.rightKernel.heatKernel t 1 x) ell ell) := by
    have hmono := intervalIntegral.integral_mono_on ht.le
      (hcont_B.intervalIntegrable (μ := MeasureTheory.volume) 0 t)
      (continuous_const.intervalIntegrable (μ := MeasureTheory.volume) 0 t)
      (fun s hs => (W.twisted_bakry_emery_dirichlet hs.1 hs.2 ell).trans_eq (by rw [hL_eq_R]))
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
    exact hmono
  have hfish := universal_fisher_bound W.rightKernel 1 hα hα1 ht hmin hpos
  have hV_eq_B : varentropy (fun x => W.rightKernel.heatKernel t 1 x) =
      ∫ s in (0 : ℝ)..t, 2 * dirichlet W.leftKernel.P
        (fun x => W.rightKernel.heatKernel (t - s) 1 x)
        (W.rightKernel.applySemi s ell) (W.rightKernel.applySemi s ell) := by
    dsimp only [ell] at hI1 hI2
    linarith [hid, hI1, hI2]
  rw [hV_eq_B]
  calc ∫ s in (0 : ℝ)..t, 2 * dirichlet W.leftKernel.P
        (fun x => W.rightKernel.heatKernel (t - s) 1 x)
        (W.rightKernel.applySemi s ell) (W.rightKernel.applySemi s ell)
      ≤ t * (2 * dirichlet W.rightKernel.P (fun x => W.rightKernel.heatKernel t 1 x) ell ell) := hB_le
    _ ≤ t * (4 * (Real.log (1 / α)) ^ 2 + 4 * (t + 1) / t ^ 2) :=
        mul_le_mul_of_nonneg_left hfish ht.le
    _ = (4 * (Real.log (1 / α)) ^ 2 + 4 * (t + 1) / t ^ 2) * t := by ring

end CayleyWalk

/-! ## 4. Universal Quotient Lift for Vertex-Transitive & Weakly Symmetric Graphs -/

section VertexTransitiveLift

variable {V Γ : Type*} [Fintype V] [DecidableEq V] [Group Γ] [Fintype Γ] [DecidableEq Γ]

/-- A finite vertex-transitive Markov kernel `K` on `V` equipped with a transitive group action
`act : Γ → V → V` preserving `K.P`, and base vertex `o : V`. -/
structure TransitiveAction (K : RevKernel V) (Γ : Type*) [Group Γ] [Fintype Γ] [DecidableEq Γ] where
  o : V
  act : Γ → V → V
  act_one : ∀ x, act 1 x = x
  act_mul : ∀ g h x, act (g * h) x = act g (act h x)
  trans : ∀ x, ∃ g : Γ, act g o = x
  preserves : ∀ g x y, K.P (act g x) (act g y) = K.P x y

namespace TransitiveAction

variable {K : RevKernel V} (A : TransitiveAction K Γ)

/-- Fiber size (order of point stabilizer `|Stab_Γ(o)|`). -/
def stabCard : ℕ := (Finset.univ.filter fun g : Γ => A.act g A.o = A.o).card

lemma fiber_card_eq (x : V) :
    (Finset.univ.filter fun g : Γ => A.act g A.o = x).card = A.stabCard := by
  obtain ⟨g₀, hg₀⟩ := A.trans x
  unfold stabCard
  refine Finset.card_bij (fun g _ => g₀⁻¹ * g) ?_ ?_ ?_
  · intro g hg
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
    rw [A.act_mul, hg, ← hg₀, ← A.act_mul, inv_mul_cancel, A.act_one]
  · intro g₁ _ g₂ _ h
    exact mul_left_cancel h
  · intro h hh
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh
    refine ⟨g₀ * h, ?_, by group⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [A.act_mul, hh, hg₀]

lemma stabCard_pos : 0 < A.stabCard := by
  unfold stabCard
  exact Finset.card_pos.mpr ⟨1, by simp [A.act_one]⟩

/-- Averaging a function pulled back along `g ↦ g • o` multiplies sums by `|Stab_Γ(o)|`. -/
lemma sum_pullback (f : V → ℝ) :
    ∑ g : Γ, f (A.act g A.o) = (A.stabCard : ℝ) * ∑ x : V, f x := by
  have hpart : ∑ g : Γ, f (A.act g A.o) =
      ∑ x : V, ∑ g ∈ Finset.univ.filter (fun g : Γ => A.act g A.o = x), f (A.act g A.o) :=
    (Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _).symm
  rw [hpart, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hconst : ∑ g ∈ Finset.univ.filter (fun g : Γ => A.act g A.o = x), f (A.act g A.o) =
      ∑ _g ∈ Finset.univ.filter (fun g : Γ => A.act g A.o = x), f x :=
    Finset.sum_congr rfl fun g hg => by rw [(Finset.mem_filter.mp hg).2]
  rw [hconst, Finset.sum_const, A.fiber_card_eq x, nsmul_eq_mul]

/-- The lifted bi-`K`-invariant symmetric Cayley walk on `Γ`: `μ̃(g) = P(o, g • o) / |Stab_Γ(o)|`. -/
def liftWalk : CayleyWalk Γ where
  μ g := K.P A.o (A.act g A.o) / (A.stabCard : ℝ)
  nonneg g := div_nonneg (K.nonneg A.o (A.act g A.o)) (Nat.cast_nonneg _)
  sum_one := by
    have hk : (A.stabCard : ℝ) ≠ 0 := by exact_mod_cast A.stabCard_pos.ne'
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, A.sum_pullback (fun x => K.P A.o x), K.row_sum A.o, mul_one,
      mul_inv_cancel₀ hk]
  symm g := by
    congr 1
    have hp := A.preserves g A.o (A.act g⁻¹ A.o)
    rw [← A.act_mul, mul_inv_cancel, A.act_one, K.symm] at hp
    exact hp.symm

lemma liftWalk_rightP (g h : Γ) :
    A.liftWalk.rightKernel.P g h = K.P (A.act g A.o) (A.act h A.o) / (A.stabCard : ℝ) := by
  change K.P A.o (A.act (g⁻¹ * h) A.o) / (A.stabCard : ℝ) = _
  congr 1
  have hp := A.preserves g A.o (A.act (g⁻¹ * h) A.o)
  rw [← A.act_mul, mul_inv_cancel_left] at hp
  exact hp.symm

lemma liftWalk_pow (k : ℕ) (g h : Γ) :
    (A.liftWalk.rightKernel.P ^ k) g h =
      if k = 0 then (if g = h then 1 else 0)
      else (K.P ^ k) (A.act g A.o) (A.act h A.o) / (A.stabCard : ℝ) := by
  induction k generalizing g h with
  | zero => simp [Matrix.one_apply]
  | succ k ih =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    cases k with
    | zero => simpa using A.liftWalk_rightP g h
    | succ m =>
      have hk_ne : (A.stabCard : ℝ) ≠ 0 := by exact_mod_cast A.stabCard_pos.ne'
      have hmulL : (A.liftWalk.rightKernel.P ^ (m + 1 + 1)) g h =
          ∑ z : Γ, (A.liftWalk.rightKernel.P ^ (m + 1)) g z * A.liftWalk.rightKernel.P z h := by
        rw [pow_succ, Matrix.mul_apply]
      have hmulR : (K.P ^ (m + 1 + 1)) (A.act g A.o) (A.act h A.o) =
          ∑ x : V, (K.P ^ (m + 1)) (A.act g A.o) x * K.P x (A.act h A.o) := by
        rw [pow_succ, Matrix.mul_apply]
      rw [hmulL, hmulR]
      have hterm : ∀ z : Γ,
          (A.liftWalk.rightKernel.P ^ (m + 1)) g z * A.liftWalk.rightKernel.P z h =
          ((K.P ^ (m + 1)) (A.act g A.o) (A.act z A.o) * K.P (A.act z A.o) (A.act h A.o)) /
            ((A.stabCard : ℝ) ^ 2) := by
        intro z
        rw [ih g z, A.liftWalk_rightP z h]
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
        ring
      simp_rw [hterm, div_eq_mul_inv, ← Finset.sum_mul]
      rw [A.sum_pullback (fun x => (K.P ^ (m + 1)) (A.act g A.o) x * K.P x (A.act h A.o))]
      field_simp [hk_ne]

/-- **Exact Quotient Projection of the Heat Kernel (`liftWalk_heat_proj`)**:
For every `t : ℝ` and every `x : V`, summing `P̃_t^R(1, g)` over the fiber `{g | g • o = x}`
recovers `P_t(o, x)` identically, and for `k ≥ 1` the `k`-th step is constant on fibers.
Better yet, for EVERY `g : Γ` and `t : ℝ`, `(P̃_t^R (f ∘ proj))(g) = (P_t f)(g • o)`! -/
lemma liftWalk_applySemi_pullback (t : ℝ) (f : V → ℝ) (g : Γ) :
    A.liftWalk.rightKernel.applySemi t (fun h => f (A.act h A.o)) g =
      K.applySemi t f (A.act g A.o) := by
  have hk_ne : (A.stabCard : ℝ) ≠ 0 := by exact_mod_cast A.stabCard_pos.ne'
  -- Match Poisson series term by term!
  have h1 : HasSum (fun k : ℕ => ∑ h : Γ,
      Real.exp (-t) * (t ^ k / (k.factorial : ℝ)) * (A.liftWalk.rightKernel.P ^ k) g h * f (A.act h A.o))
      (A.liftWalk.rightKernel.applySemi t (fun h => f (A.act h A.o)) g) := by
    unfold RevKernel.applySemi
    simp only [Matrix.mulVec, dotProduct]
    exact hasSum_sum fun h _ => (A.liftWalk.rightKernel.heatKernel_poisson_hasSum t g h).mul_right (f (A.act h A.o))
  have h2 : HasSum (fun k : ℕ => ∑ y : V,
      Real.exp (-t) * (t ^ k / (k.factorial : ℝ)) * (K.P ^ k) (A.act g A.o) y * f y)
      (K.applySemi t f (A.act g A.o)) := by
    unfold RevKernel.applySemi
    simp only [Matrix.mulVec, dotProduct]
    exact hasSum_sum fun y _ => (K.heatKernel_poisson_hasSum t (A.act g A.o) y).mul_right (f y)
  refine h1.unique (h2.congr_fun fun k => ?_)
  cases k with
  | zero =>
    simp [Matrix.one_apply]
  | succ m =>
    have hcoeff : ∀ (x : V), Real.exp (-t) * (t ^ (m + 1) / ((m + 1).factorial : ℝ)) *
        (K.P ^ (m + 1)) (A.act g A.o) x * f x =
        Real.exp (-t) * (t ^ (m + 1) / ((m + 1).factorial : ℝ)) *
        ((K.P ^ (m + 1)) (A.act g A.o) x * f x) := fun _ => by ring
    have hL : ∑ h : Γ, Real.exp (-t) * (t ^ (m + 1) / ((m + 1).factorial : ℝ)) *
        (A.liftWalk.rightKernel.P ^ (m + 1)) g h * f (A.act h A.o) =
        Real.exp (-t) * (t ^ (m + 1) / ((m + 1).factorial : ℝ)) *
          ((∑ h : Γ, (K.P ^ (m + 1)) (A.act g A.o) (A.act h A.o) * f (A.act h A.o)) / (A.stabCard : ℝ)) := by
      have hterm_h : ∀ h : Γ,
          Real.exp (-t) * (t ^ (m + 1) / ((m + 1).factorial : ℝ)) *
            (A.liftWalk.rightKernel.P ^ (m + 1)) g h * f (A.act h A.o) =
          (Real.exp (-t) * (t ^ (m + 1) / ((m + 1).factorial : ℝ)) / (A.stabCard : ℝ)) *
            ((K.P ^ (m + 1)) (A.act g A.o) (A.act h A.o) * f (A.act h A.o)) := by
        intro h
        rw [A.liftWalk_pow (m + 1) g h]
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
        ring
      simp_rw [hterm_h, ← Finset.mul_sum]; ring
    rw [hL, A.sum_pullback (fun y => (K.P ^ (m + 1)) (A.act g A.o) y * f y),
      mul_div_cancel_left₀ _ hk_ne, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => by ring

/-- Automorphism invariance of `K.heatKernel t`: `P_t(g • x, g • y) = P_t(x, y)`. -/
lemma heatKernel_preserves (t : ℝ) (g : Γ) (x y : V) :
    K.heatKernel t (A.act g x) (A.act g y) = K.heatKernel t x y := by
  have hpow : ∀ k : ℕ, ∀ x y, (K.P ^ k) (A.act g x) (A.act g y) = (K.P ^ k) x y := by
    intro k
    induction k with
    | zero =>
      intro x y
      simp only [pow_zero, Matrix.one_apply]
      have hinj : Function.Injective (A.act g) := by
        intro u v huv
        have := congr_arg (A.act g⁻¹) huv
        rw [← A.act_mul, ← A.act_mul, inv_mul_cancel, A.act_one, A.act_one] at this
        exact this
      simp [hinj.eq_iff]
    | succ k ih =>
      intro x y
      simp only [pow_succ, Matrix.mul_apply]
      let e : V ≃ V :=
        { toFun := A.act g
          invFun := A.act g⁻¹
          left_inv := fun z => by rw [← A.act_mul, inv_mul_cancel, A.act_one]
          right_inv := fun z => by rw [← A.act_mul, mul_inv_cancel, A.act_one] }
      rw [← Fintype.sum_equiv e
        (fun z => (K.P ^ k) (A.act g x) (A.act g z) * K.P (A.act g z) (A.act g y))
        (fun z => (K.P ^ k) (A.act g x) z * K.P z (A.act g y)) (fun _ => rfl)]
      refine Finset.sum_congr rfl fun z _ => by rw [ih x z, A.preserves g z y]
  have h1 := K.heatKernel_poisson_hasSum t (A.act g x) (A.act g y)
  have h2 := K.heatKernel_poisson_hasSum t x y
  exact (h1.congr_fun fun k => by rw [hpow k x y]).unique h2

/-- **Weakly Symmetric (Symmetric Gelfand-Pair) Sharp Varentropy Theorem (`weakly_symmetric_varentropy_bound`)**:
Let `K` be ANY finite vertex-transitive reversible kernel on `V` with minimum positive edge weight
`α > 0` (e.g. `α = 1/d` for any `d`-regular graph!), and suppose `(Γ, Stab_Γ(o))` is a
**weakly symmetric (symmetric Gelfand) pair**: for every `g ∈ Γ`, there exists `k ∈ Stab_Γ(o)`
such that `k • (g • o) = g⁻¹ • o` (equivalently, for every vertex `x ∈ V`, there exists an
automorphism swapping `o ↔ x`).
Then for EVERY `t > 0` with `P_t(o, ·) > 0` (no curvature assumption, no Ramanujan assumption!):
`varentropy (P_t(o, ·)) ≤ (4 * (log (1 / α))² + 4 * (t + 1) / t²) * t`!
Combined with `varentropy_to_tv_window`, EVERY sequence of weakly symmetric bounded-degree
expanders exhibits total-variation cutoff with sharp mixing window `O(√(log |V|))`! -/
theorem weakly_symmetric_varentropy_bound {α t : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (ht : 0 < t)
    (hmin : ∀ x y, K.P x y ≠ 0 → α ≤ K.P x y)
    (hpos : ∀ x, 0 < K.heatKernel t A.o x)
    (hws : ∀ g : Γ, ∃ k : Γ, A.act k A.o = A.o ∧ A.act k (A.act g A.o) = A.act g⁻¹ A.o) :
    varentropy (fun x => K.heatKernel t A.o x) ≤
      (4 * (Real.log (1 / α)) ^ 2 + 4 * (t + 1) / t ^ 2) * t := by
  -- We prove the exact bound directly on V via the lifted right-vs-left commutation!
  -- Wait: on the lifted group Γ, note that P̃_t^R(1, g) = e^{-t} δ_{1,g} + (P_t(o, g•o) - e^{-t} δ_{o, g•o}) / |K|!
  -- Even cleaner: apply our exact twisted Bakry-Émery + zero-defect argument directly to
  -- the lifted function `ℓ̃(g) := -log P_t(o, g • o)` and the fiber-averaged measure `μ̃_u(g) := P_u(o, g • o) / |K|`!
  let ellV : V → ℝ := fun x => -Real.log (K.heatKernel t A.o x)
  let ellG : Γ → ℝ := fun g => ellV (A.act g A.o)
  have hk_pos : (0 : ℝ) < (A.stabCard : ℝ) := by exact_mod_cast A.stabCard_pos
  -- Step 1: Under the weak symmetry hypothesis, for EVERY s ∈ [0, t] and EVERY g ∈ Γ:
  -- `(P_s ellV)(g • o) = (P_s ellV)(g⁻¹ • o)`!
  have hsym_Ps : ∀ (s : ℝ) (g : Γ),
      K.applySemi s ellV (A.act g A.o) = K.applySemi s ellV (A.act g⁻¹ A.o) := by
    intro s g
    obtain ⟨k, hk_fix, hk_swap⟩ := hws g
    -- Since k fixes o, P_s(k•x, k•y) = P_s(x, y) and ellV(k•y) = ellV(y), so (P_s ellV)(k•x) = (P_s ellV)(x)!
    rw [← hk_swap]
    unfold RevKernel.applySemi
    simp only [Matrix.mulVec, dotProduct]
    let e : V ≃ V :=
      { toFun := A.act k
        invFun := A.act k⁻¹
        left_inv := fun z => by rw [← A.act_mul, inv_mul_cancel, A.act_one]
        right_inv := fun z => by rw [← A.act_mul, mul_inv_cancel, A.act_one] }
    rw [← Fintype.sum_equiv e
      (fun y => K.heatKernel s (A.act k (A.act g A.o)) (A.act k y) * ellV (A.act k y))
      (fun y => K.heatKernel s (A.act k (A.act g A.o)) y * ellV y) (fun _ => rfl)]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [A.heatKernel_preserves s k (A.act g A.o) y]
    have hell_k : ellV (A.act k y) = ellV y := by
      dsimp only [ellV]
      have hp := A.heatKernel_preserves t k A.o y
      rw [hk_fix] at hp
      rw [hp]
    rw [hell_k]
  -- Step 2: Therefore `P_s^R ellG = P_s^L ellG` everywhere on Γ!
  have hellG_even : ∀ g : Γ, ellG g⁻¹ = ellG g := by
    intro g
    have h0 := hsym_Ps 0 g
    simpa [RevKernel.applySemi_zero, ellG] using h0.symm
  have hPs_LR_eq : ∀ (s : ℝ) (g : Γ),
      A.liftWalk.rightKernel.applySemi s ellG g = A.liftWalk.leftKernel.applySemi s ellG g := by
    intro s g
    rw [A.liftWalk.applyLeft_eq_applyRight_inv s hellG_even g,
      A.liftWalk_applySemi_pullback s ellV g, A.liftWalk_applySemi_pullback s ellV g⁻¹,
      hsym_Ps s g]
  -- Step 3: For every `s ∈ [0, t]`, `2 E_V(p_{t-s}, P_s ellV) = 2 E^R_Γ(μ̃_{t-s}, P_s^R ellG)`
  --        = `2 E^L_Γ(μ̃_{t-s}, P_s^R ellG) ≤ 2 E^L_Γ(μ̃_t, ellG) = 2 E_V(p_t, ellV)`!
  have hA_le_A0 : ∀ s ∈ Set.Icc (0 : ℝ) t,
      2 * dirichlet K.P (fun x => K.heatKernel (t - s) A.o x) (K.applySemi s ellV) (K.applySemi s ellV) ≤
      2 * dirichlet K.P (fun x => K.heatKernel t A.o x) ellV ellV := by
    intro s hs
    -- Pull back Dirichlet form from V to Γ via `μ̃(g) = P_{t-s}(o, g • o) / |K|`
    let μV : V → ℝ := fun x => K.heatKernel (t - s) A.o x
    let μG : Γ → ℝ := fun g => μV (A.act g A.o) / (A.stabCard : ℝ)
    let fV : V → ℝ := K.applySemi s ellV
    let fG : Γ → ℝ := A.liftWalk.rightKernel.applySemi s ellG
    have hfG_eq : ∀ g, fG g = fV (A.act g A.o) := fun g => A.liftWalk_applySemi_pullback s ellV g
    have hdir_lift : ∀ (ν : V → ℝ) (φ : V → ℝ),
        dirichlet K.P ν φ φ =
          dirichlet A.liftWalk.rightKernel.P (fun g => ν (A.act g A.o) / (A.stabCard : ℝ))
            (fun g => φ (A.act g A.o)) (fun g => φ (A.act g A.o)) := by
      intro ν φ
      unfold dirichlet
      congr 1
      have hinner : ∀ g : Γ,
          ∑ h : Γ, (ν (A.act g A.o) / (A.stabCard : ℝ)) * A.liftWalk.rightKernel.P g h *
            (φ (A.act h A.o) - φ (A.act g A.o)) * (φ (A.act h A.o) - φ (A.act g A.o)) =
          (∑ y : V, ν (A.act g A.o) * K.P (A.act g A.o) y * (φ y - φ (A.act g A.o)) *
            (φ y - φ (A.act g A.o))) / (A.stabCard : ℝ) := by
        intro g
        have hrew : ∀ h : Γ,
            (ν (A.act g A.o) / (A.stabCard : ℝ)) * A.liftWalk.rightKernel.P g h *
              (φ (A.act h A.o) - φ (A.act g A.o)) * (φ (A.act h A.o) - φ (A.act g A.o)) =
            (ν (A.act g A.o) * K.P (A.act g A.o) (A.act h A.o) *
              (φ (A.act h A.o) - φ (A.act g A.o)) * (φ (A.act h A.o) - φ (A.act g A.o))) *
              ((A.stabCard : ℝ) ^ 2)⁻¹ := by
          intro h; rw [A.liftWalk_rightP g h]; ring
        simp_rw [hrew, ← Finset.sum_mul]
        rw [A.sum_pullback (fun y => ν (A.act g A.o) * K.P (A.act g A.o) y *
          (φ y - φ (A.act g A.o)) * (φ y - φ (A.act g A.o)))]
        field_simp [hk_pos.ne']
      simp_rw [hinner, div_eq_mul_inv, ← Finset.sum_mul]
      rw [A.sum_pullback (fun x => ∑ y : V, ν x * K.P x y * (φ y - φ x) * (φ y - φ x))]
      field_simp [hk_pos.ne']
    -- Now use inversion symmetry: since μG and fG are BOTH inversion-even,
    -- `dirichlet P_R μG fG fG = dirichlet P_L μG fG fG`!
    have hμG_even : ∀ g : Γ, μG g⁻¹ = μG g := by
      intro g
      dsimp only [μG, μV]
      congr 1
      obtain ⟨k, hk_fix, hk_swap⟩ := hws g
      have hp := A.heatKernel_preserves (t - s) k A.o (A.act g A.o)
      rw [hk_fix, hk_swap] at hp
      exact hp
    have hfG_even : ∀ g : Γ, fG g⁻¹ = fG g := fun g => by
      rw [hfG_eq g⁻¹, hfG_eq g]
      dsimp only [fV]
      exact (hsym_Ps s g).symm
    have hR_eq_L : dirichlet A.liftWalk.rightKernel.P μG fG fG =
        dirichlet A.liftWalk.leftKernel.P μG fG fG := by
      rw [A.liftWalk.dirichlet_left_eq_right_inv hμG_even fG fG]
      have hf : (fun x => fG x⁻¹) = fG := funext hfG_even
      rw [hf]
    -- Apply pointwise Twisted Bakry–Émery on Γ and average over `μG`!
    have htw : dirichlet A.liftWalk.leftKernel.P μG fG fG ≤
        dirichlet A.liftWalk.leftKernel.P (fun g => K.heatKernel t A.o (A.act g A.o) / (A.stabCard : ℝ))
          ellG ellG := by
      simp_rw [dirichlet_eq_sum_carre]
      calc ∑ g : Γ, μG g * carre A.liftWalk.leftKernel.P fG fG g
          ≤ ∑ g : Γ, μG g * A.liftWalk.rightKernel.applySemi s
              (fun z => carre A.liftWalk.leftKernel.P ellG ellG z) g := by
            refine Finset.sum_le_sum fun g _ =>
              mul_le_mul_of_nonneg_left (A.liftWalk.twisted_bakry_emery_pointwise hs.1 ellG g)
                (div_nonneg (K.heatKernel_nonneg (by linarith [hs.2]) A.o _) hk_pos.le)
        _ = ∑ z : Γ, (K.heatKernel t A.o (A.act z A.o) / (A.stabCard : ℝ)) *
              carre A.liftWalk.leftKernel.P ellG ellG z := by
            -- Symmetry of P̃_s^R + `liftWalk_applySemi_pullback` on `μV`!
            unfold RevKernel.applySemi
            simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun z _ => ?_
            have hck : ∑ g : Γ, μG g * A.liftWalk.rightKernel.heatKernel s g z =
                K.heatKernel t A.o (A.act z A.o) / (A.stabCard : ℝ) := by
              have hpull : ∑ g : Γ, μV (A.act g A.o) * A.liftWalk.rightKernel.heatKernel s z g =
                  K.applySemi s μV (A.act z A.o) := by
                have h := A.liftWalk_applySemi_pullback s μV z
                unfold RevKernel.applySemi at h
                simp only [Matrix.mulVec, dotProduct] at h
                calc ∑ g : Γ, μV (A.act g A.o) * A.liftWalk.rightKernel.heatKernel s z g
                    = ∑ g : Γ, A.liftWalk.rightKernel.heatKernel s z g * μV (A.act g A.o) :=
                      Finset.sum_congr rfl fun g _ => mul_comm _ _
                  _ = K.applySemi s μV (A.act z A.o) := h
              have hckV : K.applySemi s μV (A.act z A.o) = K.heatKernel t A.o (A.act z A.o) := by
                unfold RevKernel.applySemi μV
                simp only [Matrix.mulVec, dotProduct]
                have hadd := K.heatKernel_add (t - s) s
                rw [sub_add_cancel] at hadd
                have hent := congr_fun (congr_fun hadd A.o) (A.act z A.o)
                rw [Matrix.mul_apply] at hent
                rw [hent]
                refine Finset.sum_congr rfl fun y _ => by
                  rw [K.heatKernel_symm_apply s (A.act z A.o) y]; ring
              calc ∑ g : Γ, μG g * A.liftWalk.rightKernel.heatKernel s g z
                  = (∑ g : Γ, μV (A.act g A.o) * A.liftWalk.rightKernel.heatKernel s z g) / (A.stabCard : ℝ) := by
                    dsimp only [μG]; rw [Finset.sum_div]
                    refine Finset.sum_congr rfl fun g _ => by
                      rw [A.liftWalk.rightKernel.heatKernel_symm_apply s g z]; ring
                _ = K.heatKernel t A.o (A.act z A.o) / (A.stabCard : ℝ) := by rw [hpull, hckV]
            calc ∑ g : Γ, μG g * (A.liftWalk.rightKernel.heatKernel s g z *
                    carre A.liftWalk.leftKernel.P ellG ellG z)
                = (∑ g : Γ, μG g * A.liftWalk.rightKernel.heatKernel s g z) *
                    carre A.liftWalk.leftKernel.P ellG ellG z := by
                  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun g _ => by ring
              _ = _ := by rw [hck]
    -- Convert `dirichlet P_L μ̃_t ellG ellG` back to `dirichlet P_R μ̃_t ellG ellG = dirichlet K.P p_t ellV ellV`!
    have hμt_even : ∀ g : Γ, K.heatKernel t A.o (A.act g⁻¹ A.o) / (A.stabCard : ℝ) =
        K.heatKernel t A.o (A.act g A.o) / (A.stabCard : ℝ) := by
      intro g; congr 1
      obtain ⟨k, hk_fix, hk_swap⟩ := hws g
      have hp := A.heatKernel_preserves t k A.o (A.act g A.o)
      rw [hk_fix, hk_swap] at hp
      exact hp
    have hL_to_R_t : dirichlet A.liftWalk.leftKernel.P
        (fun g => K.heatKernel t A.o (A.act g A.o) / (A.stabCard : ℝ)) ellG ellG =
        dirichlet K.P (fun x => K.heatKernel t A.o x) ellV ellV := by
      rw [A.liftWalk.dirichlet_left_eq_right_inv hμt_even ellG ellG]
      have hfun : (fun g => ellG g⁻¹) = ellG := funext hellG_even
      rw [hfun]
      exact (hdir_lift (fun x => K.heatKernel t A.o x) ellV).symm
    have hV_to_G : dirichlet K.P μV fV fV = dirichlet A.liftWalk.rightKernel.P μG fG fG := by
      rw [hdir_lift μV fV]
      have hfun : (fun g => fV (A.act g A.o)) = fG := funext fun g => (hfG_eq g).symm
      rw [hfun]
    linarith [hV_to_G, hR_eq_L, htw, hL_to_R_t]
  -- Step 4: Integrate `hA_le_A0` from `0` to `t` using `varentropy_eq_integral_dirichlet` + `universal_fisher_bound`!
  have hV_int := varentropy_eq_integral_dirichlet K A.o t
  have hcont_A : Continuous (fun s => 2 * dirichlet K.P (fun x => K.heatKernel (t - s) A.o x)
      (K.applySemi s ellV) (K.applySemi s ellV)) := by
    have hsum_cont : ∀ (s : Finset V) (φ : V → ℝ → ℝ),
        (∀ a ∈ s, Continuous (φ a)) → Continuous (fun r => ∑ a ∈ s, φ a r) := by
      intro s φ hφ
      classical
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert a s ha ih =>
        have hfun : (fun r => ∑ b ∈ insert a s, φ b r) = fun r => φ a r + ∑ b ∈ s, φ b r := by
          funext r; exact Finset.sum_insert ha
        rw [hfun]
        exact (hφ a (Finset.mem_insert_self a s)).add
          (ih fun b hb => hφ b (Finset.mem_insert_of_mem hb))
    unfold dirichlet RevKernel.applySemi
    refine continuous_const.mul (continuous_const.mul (hsum_cont Finset.univ _ fun x _ =>
      hsum_cont Finset.univ _ fun y _ => ?_))
    have hμ : Continuous (fun s => K.heatKernel (t - s) A.o x) :=
      (K.heatKernel_continuous A.o x).comp (continuous_const.sub continuous_id)
    have hfx : Continuous (fun s => (K.heatKernel s *ᵥ ellV) x) :=
      hsum_cont Finset.univ _ fun z _ => (K.heatKernel_continuous x z).mul continuous_const
    have hfy : Continuous (fun s => (K.heatKernel s *ᵥ ellV) y) :=
      hsum_cont Finset.univ _ fun z _ => (K.heatKernel_continuous y z).mul continuous_const
    exact (((hμ.mul continuous_const).mul (hfy.sub hfx)).mul (hfy.sub hfx))
  have hint_le : ∫ s in (0 : ℝ)..t, 2 * dirichlet K.P (fun x => K.heatKernel (t - s) A.o x)
      (K.applySemi s ellV) (K.applySemi s ellV) ≤
      t * (2 * dirichlet K.P (fun x => K.heatKernel t A.o x) ellV ellV) := by
    have hmono := intervalIntegral.integral_mono_on ht.le
      (hcont_A.intervalIntegrable (μ := MeasureTheory.volume) 0 t)
      (continuous_const.intervalIntegrable (μ := MeasureTheory.volume) 0 t) hA_le_A0
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
    exact hmono
  have hfish := universal_fisher_bound K A.o hα hα1 ht hmin hpos
  rw [hV_int]
  calc ∫ s in (0 : ℝ)..t, 2 * dirichlet K.P (fun x => K.heatKernel (t - s) A.o x)
        (K.applySemi s ellV) (K.applySemi s ellV)
      ≤ t * (2 * dirichlet K.P (fun x => K.heatKernel t A.o x) ellV ellV) := hint_le
    _ ≤ t * (4 * (Real.log (1 / α)) ^ 2 + 4 * (t + 1) / t ^ 2) :=
        mul_le_mul_of_nonneg_left hfish ht.le
    _ = (4 * (Real.log (1 / α)) ^ 2 + 4 * (t + 1) / t ^ 2) * t := by ring

end TransitiveAction

end VertexTransitiveLift

end ExpanderCutoff
