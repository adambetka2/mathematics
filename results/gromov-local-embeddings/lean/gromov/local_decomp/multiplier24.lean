module

public import gromov.local_decomp.flat_germ_one

@[expose] public section

/-!
Universal `2 → 4` polynomial multiplier in `coeffs 2 4 5 ∩ ideal 2 4`.

Given the 4 divergence equations `F 2 4 r` (`r : Fin 4`) over `RingX 2 4`,
forming the `4 × 5` matrix `M = [H_{·,00}, 2 H_{·,01}, H_{·,11}, U_{·,0}, U_{·,1}]`
with `4 × 4` signed minors `c₀, c₁, c₂, c₃, c₄ ∈ coeffs 2 4 2`, Cramer's rule
eliminates `(E₁, E₂, v₀, v₁)` in terms of `E₀`, producing a `2 × 2` first-order
system `Δ ∂₀ E₀ + W₀ E₀ ≡ 0`, `Δ ∂₁ E₀ + W₁ E₀ ≡ 0`. Cross-differentiation yields
`Ω ∈ coeffs 2 4 4` and a further `∂₀`-derivative yields `Ω₁ ∈ coeffs 2 4 5` such that
`(c₀ * Ω)^2 + (c₀ * Ω₁)^2 ∈ coeffs 2 4 5 ∩ ideal 2 4`.
-/

set_option autoImplicit false
noncomputable section

open scoped Matrix
open MvPolynomial Gromov Gromov.Jets Gromov.Universal

namespace Gromov.LocalDecomp.Multiplier24

/-- Shorthand for first-order jet variables `U r i` in `RingX 2 4`. -/
def u24 (r : Fin 4) (i : Fin 2) : RingX 2 4 := U (n := 2) (q := 4) r i

/-- Shorthand for second-order jet variables `H_{r, i j} = total 4 i (U r j)` in `RingX 2 4`. -/
def h24 (r : Fin 4) (i j : Fin 2) : RingX 2 4 := total 4 i (u24 r j)

lemma h24_symm (r : Fin 4) : h24 r 0 1 = h24 r 1 0 := by
  simp only [h24, u24, U, total_X, add_comm]

lemma u24_mem (r : Fin 4) (i : Fin 2) : u24 r i ∈ coeffs 2 4 2 :=
  coeff_mono (by decide : 1 ≤ 2) (first_mem (k := 0) r i)

lemma h24_mem (r : Fin 4) (i j : Fin 2) : h24 r i j ∈ coeffs 2 4 2 :=
  deriv_raises (k := 1) i (first_mem (k := 0) r j)

/-- The `4 × 5` matrix `[H_{·,00}, 2 H_{·,01}, H_{·,11}, U_{·,0}, U_{·,1}]` over `RingX 2 4`. -/
def matM : Matrix (Fin 4) (Fin 5) (RingX 2 4) :=
  Matrix.of fun r k =>
    match k with
    | ⟨0, _⟩ => h24 r 0 0
    | ⟨1, _⟩ => 2 * h24 r 0 1
    | ⟨2, _⟩ => h24 r 1 1
    | ⟨3, _⟩ => u24 r 0
    | ⟨4, _⟩ => u24 r 1

lemma matM_mem (r : Fin 4) (k : Fin 5) : matM r k ∈ coeffs 2 4 2 := by
  fin_cases k
  · exact h24_mem r 0 0
  · exact mul_mem (natCast_mem _ 2) (h24_mem r 0 1)
  · exact h24_mem r 1 1
  · exact u24_mem r 0
  · exact u24_mem r 1

/-- Delete column `k : Fin 5` from `matM` to obtain a `4 × 4` matrix. -/
def delCol (k : Fin 5) : Matrix (Fin 4) (Fin 4) (RingX 2 4) :=
  matM.submatrix id k.succAbove

/-- Signed `4 × 4` minors `c_k = (-1)^k det(delCol k) ∈ coeffs 2 4 2`. -/
def cMinor (k : Fin 5) : RingX 2 4 :=
  (-1 : RingX 2 4) ^ k.val * (delCol k).det

lemma det_mem_coeffs {m k : ℕ} (A : Matrix (Fin m) (Fin m) (RingX 2 4))
    (hA : ∀ i j, A i j ∈ coeffs 2 4 k) : A.det ∈ coeffs 2 4 k := by
  rw [Matrix.det_apply]
  refine (coeffs 2 4 k).sum_mem fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  exact mul_mem (intCast_mem _ _) ((coeffs 2 4 k).prod_mem fun i _ => hA (σ i) i)

lemma cMinor_mem (k : Fin 5) : cMinor k ∈ coeffs 2 4 2 := by
  unfold cMinor
  exact mul_mem (pow_mem (neg_mem (one_mem _)) _) (det_mem_coeffs _ fun r j => matM_mem r _)

-- Basis of 5 rows for `F 2 4`: `E₀ = 2 e₀₀`, `E₁ = e₀₁`, `E₂ = 2 e₁₁`, `v₀`, `v₁`.
def E0 : Row 2 4 := (2 : RingX 2 4) • valueRow 4 (Sym2.mk (0 : Fin 2) 0)
def E1 : Row 2 4 := valueRow 4 (Sym2.mk (0 : Fin 2) 1)
def E2 : Row 2 4 := (2 : RingX 2 4) • valueRow 4 (Sym2.mk (1 : Fin 2) 1)
def v0 : Row 2 4 := next 4 0 E0 + next 4 1 E1
def v1 : Row 2 4 := next 4 0 E1 + next 4 1 E2

def basis5 : Fin 5 → Row 2 4
  | ⟨0, _⟩ => E0
  | ⟨1, _⟩ => E1
  | ⟨2, _⟩ => E2
  | ⟨3, _⟩ => v0
  | ⟨4, _⟩ => v1

lemma F24_expand (r : Fin 4) :
    F 2 4 r = ∑ k : Fin 5, matM r k • basis5 k := by
  rw [F_div, divergence_expansion (rationalTotal 4) (next 4) (next_product 4)]
  simp only [hessian, Fin.sum_univ_two, weighted_mk, Fin.sum_univ_five, matM, Matrix.of_apply,
    basis5, E0, E1, E2, v0, v1, h24, u24, rationalTotal, Derivation.restrictScalars_apply]
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hsym : Sym2.mk (1 : Fin 2) 0 = Sym2.mk 0 1 := Sym2.eq_swap
  have hH : total 4 1 (U (n := 2) (q := 4) r 0) = total 4 0 (U (n := 2) (q := 4) r 1) :=
    (h24_symm r).symm
  simp only [↓reduceIte, h01, h10, hsym, hH, map_add, smul_add, two_smul,
    two_mul, add_smul]
  abel

/-- Generic Cramer identity for a `4 × 5` matrix over any commutative ring:
`(delCol 0).adjugate *ᵥ (M · 0)` equals `- ((-1)^(a+1) * det(delCol a.succ))` at entry `a`. -/
lemma cramer_col0 {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 5) R) (a : Fin 4) :
    ((M.submatrix id (Fin.succAbove 0)).adjugate *ᵥ (fun r => M r 0)) a =
      -((-1 : R) ^ a.succ.val * (M.submatrix id a.succ.succAbove).det) := by
  let N := M.submatrix id (Fin.succAbove 0)
  have hupd : (N.adjugate *ᵥ (fun r => M r 0)) a = (N.updateCol a (fun r => M r 0)).det := by
    rw [← Matrix.cramer_eq_adjugate_mulVec, Matrix.cramer_apply]
  rw [hupd]
  -- Permute columns of `N.updateCol a (M · 0)` to `M.submatrix id a.succ.succAbove`
  let σ : Equiv.Perm (Fin 4) :=
    match a with
    | ⟨0, _⟩ => 1
    | ⟨1, _⟩ => Equiv.swap 0 1
    | ⟨2, _⟩ => Equiv.swap 0 1 * Equiv.swap 1 2
    | ⟨3, _⟩ => Equiv.swap 0 1 * (Equiv.swap 1 2 * Equiv.swap 2 3)
  have hsub : N.updateCol a (fun r => M r 0) =
      (M.submatrix id a.succ.succAbove).submatrix id σ := by
    ext r j
    fin_cases a <;> fin_cases j <;>
      simp [N, σ, Matrix.submatrix_apply, Fin.succAbove, Equiv.swap_apply_def]
  rw [hsub, Matrix.det_permute']
  fin_cases a
  · simp [σ]
  · simp [σ, Equiv.Perm.sign_swap (by decide : (0 : Fin 4) ≠ 1)]
  · simp [σ, map_mul, Equiv.Perm.sign_swap (by decide : (1 : Fin 4) ≠ 2),
      Equiv.Perm.sign_swap (by decide : (0 : Fin 4) ≠ 1)]
    ring
  · simp [σ, map_mul, Equiv.Perm.sign_swap (by decide : (2 : Fin 4) ≠ 3),
      Equiv.Perm.sign_swap (by decide : (1 : Fin 4) ≠ 2),
      Equiv.Perm.sign_swap (by decide : (0 : Fin 4) ≠ 1)]
    ring

/-- Cramer elimination in `equations (F 2 4)`: for each `a : Fin 4`,
`c₀ • basis5 a.succ - c_{a+1} • E₀ ∈ equations (F 2 4)`. -/
lemma cramer_elim (a : Fin 4) :
    cMinor 0 • basis5 a.succ - cMinor a.succ • E0 ∈ equations (F 2 4) := by
  let N := delCol 0
  have hmem : ∑ r : Fin 4, N.adjugate a r • F 2 4 r ∈ equations (F 2 4) :=
    (equations (F 2 4)).sum_mem fun r _ =>
      (equations (F 2 4)).smul_mem _ (word_mem (F 2 4) r [])
  have hcomb : (∑ r : Fin 4, N.adjugate a r • F 2 4 r) =
      cMinor 0 • basis5 a.succ - cMinor a.succ • E0 := by
    simp_rw [F24_expand, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul]
    rw [Fin.sum_univ_succ]
    have h0 : (∑ r : Fin 4, N.adjugate a r * matM r 0) = -cMinor a.succ := by
      simpa [N, delCol, cMinor, Matrix.mulVec, dotProduct] using cramer_col0 matM a
    have hrest (j : Fin 4) : (∑ r : Fin 4, N.adjugate a r * matM r j.succ) =
        if a = j then cMinor 0 else 0 := by
      have hmul := congrFun (congrFun (Matrix.adjugate_mul N) a) j
      simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite,
        mul_one, mul_zero] at hmul
      have hN (r : Fin 4) : N r j = matM r j.succ := rfl
      simp_rw [hN] at hmul
      rw [hmul]
      simp [cMinor, N]
    simp_rw [h0, hrest]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ite_smul, zero_smul,
      neg_smul, basis5]
    abel
  rwa [hcomb] at hmem

-- ============================================================================
-- Higher-order elimination to `Ω ∈ coeffs 2 4 4` and `Ω₁ ∈ coeffs 2 4 5`
-- ============================================================================

def D0 (f : RingX 2 4) : RingX 2 4 := total 4 0 f
def D1 (f : RingX 2 4) : RingX 2 4 := total 4 1 f

def c0 : RingX 2 4 := cMinor 0
def c1 : RingX 2 4 := cMinor 1
def c2 : RingX 2 4 := cMinor 2
def c3 : RingX 2 4 := cMinor 3
def c4 : RingX 2 4 := cMinor 4

def P1 : RingX 2 4 := c0 * D1 c1 - c1 * D1 c0 - c0 * c3
def P2 : RingX 2 4 := c0 * D0 c1 - c1 * D0 c0 + c0 * D1 c2 - c2 * D1 c0 - c0 * c4
def Δ24 : RingX 2 4 := c0 * (c0 * c2 - c1 ^ 2)
def W0 : RingX 2 4 := c2 * P1 - c1 * P2
def W1 : RingX 2 4 := c0 * P2 - c1 * P1
def Ω24 : RingX 2 4 := Δ24 * (D1 W0 - D0 W1) - D1 Δ24 * W0 + D0 Δ24 * W1
def Ω24_1 : RingX 2 4 := Δ24 * D0 Ω24 - Ω24 * W0

/-- The explicit universal `2 → 4` multiplier `(c₀ Ω)^2 + (c₀ Ω₁)^2 ∈ coeffs 2 4 5 ∩ ideal 2 4`. -/
def hopfMultiplier24 : RingX 2 4 := (c0 * Ω24) ^ 2 + (c0 * Ω24_1) ^ 2

lemma P1_mem : P1 ∈ coeffs 2 4 3 := by
  unfold P1 D1 c0 c1 c3
  have hc (k : Fin 5) : cMinor k ∈ coeffs 2 4 3 := coeff_mono (by decide : 2 ≤ 3) (cMinor_mem k)
  have hd (k : Fin 5) : total 4 1 (cMinor k) ∈ coeffs 2 4 3 := deriv_raises 1 (cMinor_mem k)
  exact sub_mem (sub_mem (mul_mem (hc 0) (hd 1)) (mul_mem (hc 1) (hd 0))) (mul_mem (hc 0) (hc 3))

lemma P2_mem : P2 ∈ coeffs 2 4 3 := by
  unfold P2 D0 D1 c0 c1 c2 c4
  have hc (k : Fin 5) : cMinor k ∈ coeffs 2 4 3 := coeff_mono (by decide : 2 ≤ 3) (cMinor_mem k)
  have hd0 (k : Fin 5) : total 4 0 (cMinor k) ∈ coeffs 2 4 3 := deriv_raises 0 (cMinor_mem k)
  have hd1 (k : Fin 5) : total 4 1 (cMinor k) ∈ coeffs 2 4 3 := deriv_raises 1 (cMinor_mem k)
  exact sub_mem (sub_mem (add_mem (sub_mem (mul_mem (hc 0) (hd0 1)) (mul_mem (hc 1) (hd0 0)))
    (mul_mem (hc 0) (hd1 2))) (mul_mem (hc 2) (hd1 0))) (mul_mem (hc 0) (hc 4))

lemma Δ24_mem : Δ24 ∈ coeffs 2 4 2 := by
  unfold Δ24 c0 c1 c2
  exact mul_mem (cMinor_mem 0) (sub_mem (mul_mem (cMinor_mem 0) (cMinor_mem 2))
    (pow_mem (cMinor_mem 1) 2))

lemma W0_mem : W0 ∈ coeffs 2 4 3 := by
  unfold W0 c1 c2
  have hc (k : Fin 5) : cMinor k ∈ coeffs 2 4 3 := coeff_mono (by decide : 2 ≤ 3) (cMinor_mem k)
  exact sub_mem (mul_mem (hc 2) P1_mem) (mul_mem (hc 1) P2_mem)

lemma W1_mem : W1 ∈ coeffs 2 4 3 := by
  unfold W1 c0 c1
  have hc (k : Fin 5) : cMinor k ∈ coeffs 2 4 3 := coeff_mono (by decide : 2 ≤ 3) (cMinor_mem k)
  exact sub_mem (mul_mem (hc 0) P2_mem) (mul_mem (hc 1) P1_mem)

lemma Ω24_mem : Ω24 ∈ coeffs 2 4 4 := by
  unfold Ω24 D0 D1
  have hΔ : Δ24 ∈ coeffs 2 4 4 := coeff_mono (by decide : 2 ≤ 4) Δ24_mem
  have hW0 : W0 ∈ coeffs 2 4 4 := coeff_mono (by decide : 3 ≤ 4) W0_mem
  have hW1 : W1 ∈ coeffs 2 4 4 := coeff_mono (by decide : 3 ≤ 4) W1_mem
  have hdΔ0 : total 4 0 Δ24 ∈ coeffs 2 4 4 :=
    coeff_mono (by decide : 3 ≤ 4) (deriv_raises 0 Δ24_mem)
  have hdΔ1 : total 4 1 Δ24 ∈ coeffs 2 4 4 :=
    coeff_mono (by decide : 3 ≤ 4) (deriv_raises 1 Δ24_mem)
  exact add_mem (sub_mem (mul_mem hΔ (sub_mem (deriv_raises 1 W0_mem) (deriv_raises 0 W1_mem)))
    (mul_mem hdΔ1 hW0)) (mul_mem hdΔ0 hW1)

lemma Ω24_1_mem : Ω24_1 ∈ coeffs 2 4 5 := by
  unfold Ω24_1 D0
  have hΔ : Δ24 ∈ coeffs 2 4 5 := coeff_mono (by decide : 2 ≤ 5) Δ24_mem
  have hW0 : W0 ∈ coeffs 2 4 5 := coeff_mono (by decide : 3 ≤ 5) W0_mem
  have hΩ : Ω24 ∈ coeffs 2 4 5 := coeff_mono (by decide : 4 ≤ 5) Ω24_mem
  exact sub_mem (mul_mem hΔ (deriv_raises 0 Ω24_mem)) (mul_mem hΩ hW0)

theorem hopfMultiplier24_mem_coeffs : hopfMultiplier24 ∈ coeffs 2 4 5 := by
  unfold hopfMultiplier24 c0
  have hc0 : cMinor 0 ∈ coeffs 2 4 5 := coeff_mono (by decide : 2 ≤ 5) (cMinor_mem 0)
  have hΩ : Ω24 ∈ coeffs 2 4 5 := coeff_mono (by decide : 4 ≤ 5) Ω24_mem
  exact add_mem (pow_mem (mul_mem hc0 hΩ) 2) (pow_mem (mul_mem hc0 Ω24_1_mem) 2)

-- Helpers for working modulo `equations (F 2 4)`
private lemma next_eq_mem (i : Fin 2) {w : Row 2 4} (hw : w ∈ equations (F 2 4)) :
    next 4 i w ∈ equations (F 2 4) :=
  equations_closed (F 2 4) i w hw

private lemma next_smul_eq (i : Fin 2) (f : RingX 2 4) (w : Row 2 4) :
    next 4 i (f • w) = total 4 i f • w + f • next 4 i w :=
  next_product 4 i f w

private lemma next_comm_E0 : next 4 1 (next 4 0 E0) = next 4 0 (next 4 1 E0) := by
  have h2 : ∀ i : Fin 2, rationalTotal 4 i (2 : RingX 2 4) = 0 := fun i => by
    rw [show (2 : RingX 2 4) = 1 + 1 by norm_num, map_add, Derivation.map_one_eq_zero, add_zero]
  unfold E0 valueRow
  simp only [next_product, h2, zero_smul, zero_add, next_single,
    Derivation.map_one_eq_zero, Finsupp.single_zero, inc]
  rw [add_comm (unitMI (0 : Fin 2))]

private lemma elim_E1 : c0 • E1 - c1 • E0 ∈ equations (F 2 4) := cramer_elim 0
private lemma elim_E2 : c0 • E2 - c2 • E0 ∈ equations (F 2 4) := cramer_elim 1
private lemma elim_v0 : c0 • v0 - c3 • E0 ∈ equations (F 2 4) := cramer_elim 2
private lemma elim_v1 : c0 • v1 - c4 • E0 ∈ equations (F 2 4) := cramer_elim 3

/-- First PDE on `E₀`: `c₀² ∂₀ E₀ + (c₀ c₁) ∂₁ E₀ + P₁ E₀ ∈ equations (F 2 4)`. -/
lemma pde1_mem :
    (c0 * c0) • next 4 0 E0 + (c0 * c1) • next 4 1 E0 + P1 • E0 ∈ equations (F 2 4) := by
  let S := equations (F 2 4)
  have h1 : c0 • (c0 • v0 - c3 • E0) ∈ S := S.smul_mem c0 elim_v0
  have h2 : c0 • next 4 1 (c0 • E1 - c1 • E0) ∈ S := S.smul_mem c0 (next_eq_mem 1 elim_E1)
  have h3 : D1 c0 • (c0 • E1 - c1 • E0) ∈ S := S.smul_mem (D1 c0) elim_E1
  have hcomb : c0 • (c0 • v0 - c3 • E0) - c0 • next 4 1 (c0 • E1 - c1 • E0) +
      D1 c0 • (c0 • E1 - c1 • E0) ∈ S :=
    S.add_mem (S.sub_mem h1 h2) h3
  have heq : c0 • (c0 • v0 - c3 • E0) - c0 • next 4 1 (c0 • E1 - c1 • E0) +
      D1 c0 • (c0 • E1 - c1 • E0) =
      (c0 * c0) • next 4 0 E0 + (c0 * c1) • next 4 1 E0 + P1 • E0 := by
    simp only [v0, map_sub, next_smul_eq, smul_add, smul_sub, smul_smul, P1, D1]
    have hsub : ∀ a b : RingX 2 4, (a - b) • E0 = a • E0 - b • E0 := fun a b => sub_smul a b E0
    simp only [hsub, mul_comm (total 4 1 c0) c0, mul_comm c1 (total 4 1 c0)]
    abel
  rwa [heq] at hcomb

/-- Second PDE on `E₀`: `(c₀ c₁) ∂₀ E₀ + (c₀ c₂) ∂₁ E₀ + P₂ E₀ ∈ equations (F 2 4)`. -/
lemma pde2_mem :
    (c0 * c1) • next 4 0 E0 + (c0 * c2) • next 4 1 E0 + P2 • E0 ∈ equations (F 2 4) := by
  let S := equations (F 2 4)
  have h1 : c0 • (c0 • v1 - c4 • E0) ∈ S := S.smul_mem c0 elim_v1
  have h2 : c0 • next 4 0 (c0 • E1 - c1 • E0) ∈ S := S.smul_mem c0 (next_eq_mem 0 elim_E1)
  have h3 : D0 c0 • (c0 • E1 - c1 • E0) ∈ S := S.smul_mem (D0 c0) elim_E1
  have h4 : c0 • next 4 1 (c0 • E2 - c2 • E0) ∈ S := S.smul_mem c0 (next_eq_mem 1 elim_E2)
  have h5 : D1 c0 • (c0 • E2 - c2 • E0) ∈ S := S.smul_mem (D1 c0) elim_E2
  have hcomb : c0 • (c0 • v1 - c4 • E0) - c0 • next 4 0 (c0 • E1 - c1 • E0) +
      D0 c0 • (c0 • E1 - c1 • E0) - c0 • next 4 1 (c0 • E2 - c2 • E0) +
      D1 c0 • (c0 • E2 - c2 • E0) ∈ S :=
    S.add_mem (S.sub_mem (S.add_mem (S.sub_mem h1 h2) h3) h4) h5
  have heq : c0 • (c0 • v1 - c4 • E0) - c0 • next 4 0 (c0 • E1 - c1 • E0) +
      D0 c0 • (c0 • E1 - c1 • E0) - c0 • next 4 1 (c0 • E2 - c2 • E0) +
      D1 c0 • (c0 • E2 - c2 • E0) =
      (c0 * c1) • next 4 0 E0 + (c0 * c2) • next 4 1 E0 + P2 • E0 := by
    simp only [v1, map_sub, next_smul_eq, smul_add, smul_sub, smul_smul, P2, D0, D1]
    simp only [add_smul, sub_smul, mul_comm (total 4 0 c0) c0, mul_comm (total 4 1 c0) c0,
      mul_comm c1 (total 4 0 c0), mul_comm c2 (total 4 1 c0)]
    abel
  rwa [heq] at hcomb

/-- Solved `∂₀ E₀` equation: `Δ ∂₀ E₀ + W₀ E₀ ∈ equations (F 2 4)`. -/
lemma solve_d0_mem : Δ24 • next 4 0 E0 + W0 • E0 ∈ equations (F 2 4) := by
  let S := equations (F 2 4)
  have hcomb := S.sub_mem (S.smul_mem c2 pde1_mem) (S.smul_mem c1 pde2_mem)
  have heq : c2 • ((c0 * c0) • next 4 0 E0 + (c0 * c1) • next 4 1 E0 + P1 • E0) -
      c1 • ((c0 * c1) • next 4 0 E0 + (c0 * c2) • next 4 1 E0 + P2 • E0) =
      Δ24 • next 4 0 E0 + W0 • E0 := by
    simp only [smul_add, smul_smul, Δ24, W0]
    have h1 : c2 * (c0 * c0) - c1 * (c0 * c1) = c0 * (c0 * c2 - c1 ^ 2) := by ring
    have h2 : c2 * (c0 * c1) = c1 * (c0 * c2) := by ring
    rw [h2]
    have h3 : (c2 * (c0 * c0)) • next 4 0 E0 - (c1 * (c0 * c1)) • next 4 0 E0 =
        (c0 * (c0 * c2 - c1 ^ 2)) • next 4 0 E0 := by rw [← sub_smul, h1]
    have h4 : (c2 * P1) • E0 - (c1 * P2) • E0 = (c2 * P1 - c1 * P2) • E0 := (sub_smul _ _ _).symm
    rw [← h3, ← h4]
    abel
  rwa [heq] at hcomb

/-- Solved `∂₁ E₀` equation: `Δ ∂₁ E₀ + W₁ E₀ ∈ equations (F 2 4)`. -/
lemma solve_d1_mem : Δ24 • next 4 1 E0 + W1 • E0 ∈ equations (F 2 4) := by
  let S := equations (F 2 4)
  have hcomb := S.sub_mem (S.smul_mem c0 pde2_mem) (S.smul_mem c1 pde1_mem)
  have heq : c0 • ((c0 * c1) • next 4 0 E0 + (c0 * c2) • next 4 1 E0 + P2 • E0) -
      c1 • ((c0 * c0) • next 4 0 E0 + (c0 * c1) • next 4 1 E0 + P1 • E0) =
      Δ24 • next 4 1 E0 + W1 • E0 := by
    simp only [smul_add, smul_smul, Δ24, W1]
    have h1 : c0 * (c0 * c2) - c1 * (c0 * c1) = c0 * (c0 * c2 - c1 ^ 2) := by ring
    have h2 : c0 * (c0 * c1) = c1 * (c0 * c0) := by ring
    rw [h2]
    have h3 : (c0 * (c0 * c2)) • next 4 1 E0 - (c1 * (c0 * c1)) • next 4 1 E0 =
        (c0 * (c0 * c2 - c1 ^ 2)) • next 4 1 E0 := by rw [← sub_smul, h1]
    have h4 : (c0 * P2) • E0 - (c1 * P1) • E0 = (c0 * P2 - c1 * P1) • E0 := (sub_smul _ _ _).symm
    rw [← h3, ← h4]
    abel
  rwa [heq] at hcomb

/-- Compatibility (cross-differentiation) gives `Ω • E₀ ∈ equations (F 2 4)`. -/
lemma Ω24_E0_mem : Ω24 • E0 ∈ equations (F 2 4) := by
  let S := equations (F 2 4)
  have h1 : Δ24 • next 4 1 (Δ24 • next 4 0 E0 + W0 • E0) ∈ S :=
    S.smul_mem Δ24 (next_eq_mem 1 solve_d0_mem)
  have h2 : Δ24 • next 4 0 (Δ24 • next 4 1 E0 + W1 • E0) ∈ S :=
    S.smul_mem Δ24 (next_eq_mem 0 solve_d1_mem)
  have h3 : D1 Δ24 • (Δ24 • next 4 0 E0 + W0 • E0) ∈ S := S.smul_mem (D1 Δ24) solve_d0_mem
  have h4 : W0 • (Δ24 • next 4 1 E0 + W1 • E0) ∈ S := S.smul_mem W0 solve_d1_mem
  have h5 : D0 Δ24 • (Δ24 • next 4 1 E0 + W1 • E0) ∈ S := S.smul_mem (D0 Δ24) solve_d1_mem
  have h6 : W1 • (Δ24 • next 4 0 E0 + W0 • E0) ∈ S := S.smul_mem W1 solve_d0_mem
  have hcomb :
      (Δ24 • next 4 1 (Δ24 • next 4 0 E0 + W0 • E0) - D1 Δ24 • (Δ24 • next 4 0 E0 + W0 • E0) -
        W0 • (Δ24 • next 4 1 E0 + W1 • E0)) -
      (Δ24 • next 4 0 (Δ24 • next 4 1 E0 + W1 • E0) - D0 Δ24 • (Δ24 • next 4 1 E0 + W1 • E0) -
        W1 • (Δ24 • next 4 0 E0 + W0 • E0)) ∈ S :=
    S.sub_mem (S.sub_mem (S.sub_mem h1 h3) h4) (S.sub_mem (S.sub_mem h2 h5) h6)
  have heq :
      (Δ24 • next 4 1 (Δ24 • next 4 0 E0 + W0 • E0) - D1 Δ24 • (Δ24 • next 4 0 E0 + W0 • E0) -
        W0 • (Δ24 • next 4 1 E0 + W1 • E0)) -
      (Δ24 • next 4 0 (Δ24 • next 4 1 E0 + W1 • E0) - D0 Δ24 • (Δ24 • next 4 1 E0 + W1 • E0) -
        W1 • (Δ24 • next 4 0 E0 + W0 • E0)) = Ω24 • E0 := by
    simp only [map_add, next_smul_eq, smul_add, smul_smul, next_comm_E0, Ω24, D0, D1]
    simp only [add_smul, sub_smul, mul_sub, mul_comm (total 4 1 Δ24) Δ24,
      mul_comm (total 4 0 Δ24) Δ24, mul_comm W0 Δ24, mul_comm W1 Δ24, mul_comm W1 W0]
    abel
  rwa [heq] at hcomb

/-- Differentiating `Ω • E₀ ≡ 0` along `∂₀` gives `Ω₁ • E₀ ∈ equations (F 2 4)`. -/
lemma Ω24_1_E0_mem : Ω24_1 • E0 ∈ equations (F 2 4) := by
  let S := equations (F 2 4)
  have h1 : Δ24 • next 4 0 (Ω24 • E0) ∈ S := S.smul_mem Δ24 (next_eq_mem 0 Ω24_E0_mem)
  have h2 : Ω24 • (Δ24 • next 4 0 E0 + W0 • E0) ∈ S := S.smul_mem Ω24 solve_d0_mem
  have hcomb : Δ24 • next 4 0 (Ω24 • E0) - Ω24 • (Δ24 • next 4 0 E0 + W0 • E0) ∈ S :=
    S.sub_mem h1 h2
  have heq : Δ24 • next 4 0 (Ω24 • E0) - Ω24 • (Δ24 • next 4 0 E0 + W0 • E0) = Ω24_1 • E0 := by
    simp only [next_smul_eq, smul_add, smul_smul, Ω24_1, D0, sub_smul, mul_comm Ω24 Δ24]
    abel
  rwa [heq] at hcomb

/-- Any `f : RingX 2 4` annihilating `E₀` modulo `equations (F 2 4)` yields `c₀ * f ∈ ideal 2 4`. -/
lemma c0_mul_mem_ideal {f : RingX 2 4} (hf : f • E0 ∈ equations (F 2 4)) :
    c0 * f ∈ ideal 2 4 := by
  let S := equations (F 2 4)
  have half_cancel : ∀ g : RingX 2 4, (C (1 / 2 : ℝ)) * g * (2 : RingX 2 4) = g := by
    intro g
    have h2 : (2 : RingX 2 4) = C (2 : ℝ) := (map_ofNat C 2).symm
    rw [h2, mul_right_comm, ← map_mul]
    norm_num
  have hE0 : (c0 * f) • E0 ∈ S := by
    rw [mul_smul]; exact S.smul_mem c0 hf
  have hE1 : (c0 * f) • E1 ∈ S := by
    have h1 : f • (c0 • E1 - c1 • E0) ∈ S := S.smul_mem f elim_E1
    have h2 : c1 • (f • E0) ∈ S := S.smul_mem c1 hf
    have h3 : f • (c0 • E1 - c1 • E0) + c1 • (f • E0) ∈ S := S.add_mem h1 h2
    have heq : f • (c0 • E1 - c1 • E0) + c1 • (f • E0) = (c0 * f) • E1 := by
      simp only [smul_sub, smul_smul, mul_comm f c0, mul_comm c1 f]
      abel
    rwa [heq] at h3
  have hE2 : (c0 * f) • E2 ∈ S := by
    have h1 : f • (c0 • E2 - c2 • E0) ∈ S := S.smul_mem f elim_E2
    have h2 : c2 • (f • E0) ∈ S := S.smul_mem c2 hf
    have h3 : f • (c0 • E2 - c2 • E0) + c2 • (f • E0) ∈ S := S.add_mem h1 h2
    have heq : f • (c0 • E2 - c2 • E0) + c2 • (f • E0) = (c0 * f) • E2 := by
      simp only [smul_sub, smul_smul, mul_comm f c0, mul_comm c2 f]
      abel
    rwa [heq] at h3
  intro d
  rcases d with ⟨i, j⟩
  fin_cases i <;> fin_cases j
  · have h := S.smul_mem (C (1 / 2 : ℝ)) hE0
    unfold E0 at h
    rw [smul_smul, smul_smul, half_cancel] at h
    exact h
  · exact hE1
  · change (c0 * f) • valueRow 4 (Sym2.mk (1 : Fin 2) 0) ∈ S
    rw [Sym2.eq_swap]
    exact hE1
  · have h := S.smul_mem (C (1 / 2 : ℝ)) hE2
    unfold E2 at h
    rw [smul_smul, smul_smul, half_cancel] at h
    exact h

theorem hopfMultiplier24_mem_ideal : hopfMultiplier24 ∈ ideal 2 4 := by
  unfold hopfMultiplier24
  have h1 : c0 * Ω24 ∈ ideal 2 4 := c0_mul_mem_ideal Ω24_E0_mem
  have h2 : c0 * Ω24_1 ∈ ideal 2 4 := c0_mul_mem_ideal Ω24_1_E0_mem
  refine (ideal 2 4).add_mem ?_ ?_
  · rw [pow_two]; exact Ideal.mul_mem_left _ _ h1
  · rw [pow_two]; exact Ideal.mul_mem_left _ _ h2

theorem limit_two_ge_five : 5 ≤ limit 2 := by
  unfold limit Universal.start side slots
  decide

end Gromov.LocalDecomp.Multiplier24
end
