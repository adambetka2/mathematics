module

public import gromov.multiplier
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
Higher-order extensions of `Gromov.Multiplier`:
1. Generalized first-order multiplier elimination for arbitrary cleared flux families
   `v : κ → ι → W` (not restricted to the bilinear metric shape `flux U slot e`).
2. Second-order divergence / Hessian symbol elimination:
   from `b^a * f^{r+1} • v_{ij} ∈ S`, `b^a * f^{r+1} • u_i ∈ S`, and
   `∑_{i,j} ∇_i (∇_j (v_{ij})) + ∑_i ∇_i u_i ∈ S`,
   extract `(b^{a+3} * f^r) • ∑_{i,j} (D_i f) (D_j f) • v_{ij} ∈ S`.
-/

set_option autoImplicit false
noncomputable section

open scoped BigOperators
open Gromov Matrix

namespace HigherOrderPDE.Engine

variable {R : Type*} [CommRing R] [Algebra ℚ R] {W : Type*} [AddCommGroup W] [Module R W]
variable {ι κ σ : Type*} [Fintype ι] [Fintype κ] [Fintype σ] [DecidableEq σ]

/-- Generalized first-order stacked predicate allowing arbitrary flux families `v : κ → ι → W`. -/
def GenStacked (S : Submodule R W) (D : ι → Derivation ℚ R R)
    (v : κ → ι → W) (e : σ → W) (f : R) (A : Matrix σ σ R) : Prop :=
  ∀ i, ∃ d : κ → R, rows A e i - ∑ k, d k • symb D (v k) f ∈ S

/-- Generalized first-order power removal for any family of fluxes `v k` whose entries
are cleared whenever `e` is cleared. -/
theorem gen_remove_powers (S : Submodule R W) (D : ι → Derivation ℚ R R)
    (nabla : ι → W →+ W)
    (product : ∀ i c x, nabla i (c • x) = D i c • x + c • nabla i x)
    (closed : ∀ i x, x ∈ S → nabla i x ∈ S)
    (v : κ → ι → W) (e : σ → W)
    (v_cleared : ∀ c, Clears S e c → ∀ k, Clears S (v k) c)
    (eqs : ∀ k, Gromov.div nabla (v k) ∈ S)
    (f : R) (A : Matrix σ σ R) (stack : GenStacked S D v e f A)
    (m a : ℕ) (h : Clears S e (A.det ^ a * f ^ m)) :
    Clears S e (A.det ^ (a + 2 * m)) := by
  induction m generalizing a with
  | zero => simpa using h
  | succ r ih =>
    have step : Clears S (rows A e) (A.det ^ (a + 1) * f ^ r) := by
      intro i
      obtain ⟨d, hi⟩ := stack i
      have hsum : (A.det ^ (a + 1) * f ^ r) •
          (∑ k, d k • symb D (v k) f) ∈ S := by
        rw [Finset.smul_sum]
        refine S.sum_mem fun k _ => ?_
        rw [smul_comm]
        have hv := v_cleared _ h k
        exact S.smul_mem _ (symb_power_step S D _ _ _ a r hv
          (symb_mem S D nabla product closed _ (eqs k) _ hv))
      have tmp := S.smul_mem (A.det ^ (a + 1) * f ^ r) hi
      rw [smul_sub] at tmp
      exact (S.sub_mem_iff_left hsum).mp tmp
    have next := clear_adjugate A e S _ step
    rw [← mul_assoc, ← pow_succ'] at next
    rw [show a + 2 * (r + 1) = a + 1 + 1 + 2 * r by omega]
    exact ih _ next

theorem gen_minor_power (S : Submodule R W) (D : ι → Derivation ℚ R R)
    (nabla : ι → W →+ W)
    (product : ∀ i c x, nabla i (c • x) = D i c • x + c • nabla i x)
    (closed : ∀ i x, x ∈ S → nabla i x ∈ S)
    (v : κ → ι → W) (e : σ → W)
    (v_cleared : ∀ c, Clears S e c → ∀ k, Clears S (v k) c)
    (eqs : ∀ k, Gromov.div nabla (v k) ∈ S)
    (f : R) (A : Matrix σ σ R) (stack : GenStacked S D v e f A)
    (m : ℕ) (hf : f ^ m ∈ multipliers S e) :
    A.det ^ (2 * m) ∈ multipliers S e := by
  have h : Clears S e (A.det ^ 0 * f ^ m) := by rw [pow_zero, one_mul]; exact hf
  change Clears S e (A.det ^ (2 * m))
  simpa only [zero_add] using
    gen_remove_powers S D nabla product closed v e v_cleared eqs f A stack m 0 h

/-! ### Second-order divergence / Hessian symbol elimination -/

/-- Second-order divergence `∑_{i,j} ∇_i (∇_j (v_{ij}))`. -/
def div2 (nabla : ι → W →+ W) (v : ι → ι → W) : W :=
  ∑ i, ∑ j, nabla i (nabla j (v i j))

/-- Second-order principal symbol `∑_{i,j} (D_i f) (D_j f) • v_{ij}`. -/
def symb2 (D : ι → Derivation ℚ R R) (v : ι → ι → W) (f : R) : W :=
  ∑ i, ∑ j, (D i f * D j f) • v i j

private lemma deriv_nat (D : Derivation ℚ R R) (m : ℕ) : D (m : R) = 0 := by
  rw [show (m : R) = algebraMap ℚ R (m : ℚ) by simp]
  exact D.map_algebraMap (m : ℚ)

private lemma deriv_nat_mul (D : Derivation ℚ R R) (m : ℕ) (x : R) :
    D ((m : R) * x) = (m : R) * D x := by
  rw [Derivation.leibniz, deriv_nat]
  simp [smul_eq_mul]

omit [Fintype ι] in
lemma nabla2_comm_mem (S : Submodule R W) (D : ι → Derivation ℚ R R)
    (nabla : ι → W →+ W)
    (product : ∀ i c x, nabla i (c • x) = D i c • x + c • nabla i x)
    (closed : ∀ i x, x ∈ S → nabla i x ∈ S)
    (i j : ι) (w : R) (x : W) (hx : w • x ∈ S) :
    D i (D j w) • x + D j w • nabla i x + D i w • nabla j x + w • nabla i (nabla j x) ∈ S := by
  have h1 : nabla i (nabla j (w • x)) ∈ S := closed i _ (closed j _ hx)
  rw [product j w x, map_add, product i (D j w) x, product i w (nabla j x)] at h1
  convert h1 using 1
  abel

/-- Second-order symbol extraction lemma:
from `div2 nabla v + div nabla u ∈ S` and `b^a * f^{r+1}` clearing both `v` and `u`,
extract `(b^{a+3} * f^r) • symb2 D v f ∈ S`. -/
theorem symb2_power_step (S : Submodule R W) (D : ι → Derivation ℚ R R)
    (nabla : ι → W →+ W)
    (product : ∀ i c x, nabla i (c • x) = D i c • x + c • nabla i x)
    (closed : ∀ i x, x ∈ S → nabla i x ∈ S)
    (v : ι → ι → W) (u : ι → W)
    (heq : div2 nabla v + Gromov.div nabla u ∈ S)
    (b f : R) (a r : ℕ)
    (hv : ∀ i j, (b ^ a * f ^ (r + 1)) • v i j ∈ S)
    (hu : ∀ i, (b ^ a * f ^ (r + 1)) • u i ∈ S) :
    (b ^ (a + 3) * f ^ r) • symb2 D v f ∈ S := by
  let w : R := b ^ a * f ^ (r + 1)
  have hDw (k : ι) : b * D k w =
      (a : R) * D k b * w + ((↑(r + 1 : ℕ) : R) * (b ^ (a + 1) * f ^ r)) * D k f :=
    derivative_power_step (D k) b f a r
  have h1 (i p q : ι) :
      b • (w • nabla i (v p q)) + ((↑(r + 1 : ℕ) : R) * (b ^ (a + 1) * f ^ r) * D i f) • v p q ∈ S := by
    have hmem : nabla i (w • v p q) ∈ S := closed i _ (hv p q)
    rw [product i w (v p q)] at hmem
    have hb := S.smul_mem b hmem
    rw [smul_add, ← mul_smul, hDw i, add_smul] at hb
    have hkill : ((a : R) * D i b * w) • v p q ∈ S := by
      rw [mul_smul]; exact S.smul_mem _ (hv p q)
    convert S.sub_mem hb hkill using 1
    abel
  have hterm (i j : ι) :
      (b ^ 3 * f) • (w • nabla i (nabla j (v i j))) -
      ((↑(r + 1 : ℕ) : R) * (↑(r + 2 : ℕ) : R) * (b ^ (a + 3) * f ^ r) * (D i f * D j f)) • v i j ∈ S := by
    have hcomm := S.smul_mem (b ^ 3 * f) (nabla2_comm_mem S D nabla product closed i j w (v i j) (hv i j))
    have hD2 : ∃ c₀ : R,
        b ^ 3 * f * D i (D j w) =
          c₀ * w + ((↑(r + 1 : ℕ) : R) * (↑r : R) * (b ^ (a + 3) * f ^ r)) * (D i f * D j f) := by
      have hd1 := congrArg (fun z => b ^ 2 * f * D i z) (hDw j)
      have hL : D i (b * D j w) = D i b * D j w + b * D i (D j w) := by
        rw [Derivation.leibniz]; simp [smul_eq_mul]; ring
      rw [hL, mul_add] at hd1
      have hL1 : b ^ 2 * f * (D i b * D j w) = b * f * D i b * (b * D j w) := by ring
      rw [hL1, hDw j] at hd1
      have hR1 : D i ((a : R) * D j b * w) = D i ((a : R) * D j b) * w + (a : R) * D j b * D i w := by
        rw [Derivation.leibniz]; simp [smul_eq_mul]; ring
      have hR2 : D i (((↑(r + 1 : ℕ) : R) * (b ^ (a + 1) * f ^ r)) * D j f) =
          (↑(r + 1 : ℕ) : R) * D i (b ^ (a + 1) * f ^ r) * D j f +
          (↑(r + 1 : ℕ) : R) * (b ^ (a + 1) * f ^ r) * D i (D j f) := by
        rw [Derivation.leibniz, deriv_nat_mul]; simp [smul_eq_mul]; ring
      have hpow_d' : b ^ 2 * f * D i (b ^ (a + 1) * f ^ r) =
          ((↑(a + 1 : ℕ) : R) * b ^ 2 * D i b) * w + (↑r : R) * (b ^ (a + 3) * f ^ r) * D i f := by
        cases r with
        | zero =>
          rw [pow_zero, mul_one, Derivation.leibniz_pow]
          simp only [Nat.add_sub_cancel, smul_eq_mul, nsmul_eq_mul, w,
            Nat.cast_zero, zero_mul, add_zero]
          rw [pow_succ]
          ring
        | succ r' =>
          rw [Derivation.leibniz, Derivation.leibniz_pow, Derivation.leibniz_pow]
          simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel, pow_succ, w]
          ring
      have hmul_w : b ^ 2 * f * (b ^ (a + 1) * f ^ r) = b ^ 3 * w := by
        dsimp only [w]; rw [pow_succ, pow_succ]; ring
      have hR1' : b ^ 2 * f * (D i ((a : R) * D j b) * w + (a : R) * D j b * D i w) =
          (b ^ 2 * f * D i ((a : R) * D j b) + (a : R) * D j b * b * f * ((a : R) * D i b) +
            (a : R) * D j b * ((↑(r + 1 : ℕ) : R) * b ^ 2 * D i f)) * w := by
        have hstep : b ^ 2 * f * ((a : R) * D j b * D i w) = (a : R) * D j b * b * f * (b * D i w) := by ring
        rw [mul_add, hstep, hDw i]
        dsimp only [w]; rw [pow_succ, pow_succ]; ring
      have hR2' : b ^ 2 * f * ((↑(r + 1 : ℕ) : R) * D i (b ^ (a + 1) * f ^ r) * D j f +
            (↑(r + 1 : ℕ) : R) * (b ^ (a + 1) * f ^ r) * D i (D j f)) =
          ((↑(r + 1 : ℕ) : R) * ((↑(a + 1 : ℕ) : R) * b ^ 2 * D i b) * D j f +
            (↑(r + 1 : ℕ) : R) * b ^ 3 * D i (D j f)) * w +
          ((↑(r + 1 : ℕ) : R) * (↑r : R) * (b ^ (a + 3) * f ^ r)) * (D i f * D j f) := by
        rw [mul_add]
        have t1 : b ^ 2 * f * ((↑(r + 1 : ℕ) : R) * D i (b ^ (a + 1) * f ^ r) * D j f) =
            (↑(r + 1 : ℕ) : R) * (b ^ 2 * f * D i (b ^ (a + 1) * f ^ r)) * D j f := by ring
        have t2 : b ^ 2 * f * ((↑(r + 1 : ℕ) : R) * (b ^ (a + 1) * f ^ r) * D i (D j f)) =
            (↑(r + 1 : ℕ) : R) * (b ^ 2 * f * (b ^ (a + 1) * f ^ r)) * D i (D j f) := by ring
        rw [t1, hpow_d', t2, hmul_w]
        ring
      have hL1' : b * f * D i b * ((a : R) * D j b * w + (↑(r + 1 : ℕ) : R) * (b ^ (a + 1) * f ^ r) * D j f) =
          (b * f * D i b * ((a : R) * D j b) + D i b * ((↑(r + 1 : ℕ) : R) * b ^ 2) * D j f) * w := by
        dsimp only [w]; rw [pow_succ, pow_succ]; ring
      rw [map_add, hR1, hR2] at hd1
      refine ⟨(b ^ 2 * f * D i ((a : R) * D j b) + (a : R) * D j b * b * f * ((a : R) * D i b) +
          (a : R) * D j b * ((↑(r + 1 : ℕ) : R) * b ^ 2 * D i f)) +
        ((↑(r + 1 : ℕ) : R) * ((↑(a + 1 : ℕ) : R) * b ^ 2 * D i b) * D j f +
          (↑(r + 1 : ℕ) : R) * b ^ 3 * D i (D j f)) -
        (b * f * D i b * ((a : R) * D j b) + D i b * ((↑(r + 1 : ℕ) : R) * b ^ 2) * D j f), ?_⟩
      linear_combination hd1 + hR1' + hR2' - hL1'
    obtain ⟨c₀, hc₀⟩ := hD2
    have hfw (k : ι) : b * f * D k w = ((a : R) * f * D k b + (↑(r + 1 : ℕ) : R) * b * D k f) * w := by
      have h := congrArg (fun z => f * z) (hDw k)
      calc b * f * D k w = f * (b * D k w) := by ring
        _ = f * ((a : R) * D k b * w + ((↑(r + 1 : ℕ) : R) * (b ^ (a + 1) * f ^ r)) * D k f) := h
        _ = ((a : R) * f * D k b + (↑(r + 1 : ℕ) : R) * b * D k f) * w := by
            dsimp only [w]; rw [pow_succ, pow_succ]; ring
    have hB (p q : ι) :
        (b ^ 3 * f * D q w) • nabla p (v i j) +
        ((↑(r + 1 : ℕ) : R) * (↑(r + 1 : ℕ) : R) * (b ^ (a + 3) * f ^ r) * (D p f * D q f)) • v i j ∈ S := by
      have hmul : (b ^ 3 * f * D q w) • nabla p (v i j) =
          (b * ((a : R) * f * D q b + (↑(r + 1 : ℕ) : R) * b * D q f)) • (b • (w • nabla p (v i j))) := by
        rw [← mul_smul, ← mul_smul]
        congr 1
        have := hfw q
        linear_combination b ^ 2 * this
      have hstep := S.smul_mem (b * ((a : R) * f * D q b + (↑(r + 1 : ℕ) : R) * b * D q f)) (h1 p i j)
      rw [smul_add, ← hmul, ← mul_smul] at hstep
      have hcoeff :
          b * ((a : R) * f * D q b + (↑(r + 1 : ℕ) : R) * b * D q f) *
            ((↑(r + 1 : ℕ) : R) * (b ^ (a + 1) * f ^ r) * D p f) =
          (a : R) * (↑(r + 1 : ℕ) : R) * b ^ 2 * D q b * D p f * w +
          ((↑(r + 1 : ℕ) : R) * (↑(r + 1 : ℕ) : R) * (b ^ (a + 3) * f ^ r) * (D p f * D q f)) := by
        dsimp only [w]; rw [pow_succ, pow_succ]; ring
      rw [hcoeff, add_smul] at hstep
      have hkill : ((a : R) * (↑(r + 1 : ℕ) : R) * b ^ 2 * D q b * D p f * w) • v i j ∈ S := by
        rw [mul_smul]; exact S.smul_mem _ (hv i j)
      convert S.sub_mem hstep hkill using 1
      abel
    have hA : (b ^ 3 * f * D i (D j w)) • v i j -
        (((↑(r + 1 : ℕ) : R) * (↑r : R) * (b ^ (a + 3) * f ^ r)) * (D i f * D j f)) • v i j ∈ S := by
      rw [hc₀, add_smul, add_sub_cancel_right, mul_smul]
      exact S.smul_mem _ (hv i j)
    rw [smul_add, smul_add, smul_add, ← mul_smul, ← mul_smul, ← mul_smul] at hcomm
    have hcomb2 :
        ((b ^ 3 * f * D i (D j w)) • v i j + (b ^ 3 * f * D j w) • nabla i (v i j) +
          (b ^ 3 * f * D i w) • nabla j (v i j) + (b ^ 3 * f) • (w • nabla i (nabla j (v i j)))) -
        ((b ^ 3 * f * D i (D j w)) • v i j -
          (((↑(r + 1 : ℕ) : R) * (↑r : R) * (b ^ (a + 3) * f ^ r)) * (D i f * D j f)) • v i j) -
        ((b ^ 3 * f * D j w) • nabla i (v i j) +
          ((↑(r + 1 : ℕ) : R) * (↑(r + 1 : ℕ) : R) * (b ^ (a + 3) * f ^ r) * (D i f * D j f)) • v i j) -
        ((b ^ 3 * f * D i w) • nabla j (v i j) +
          ((↑(r + 1 : ℕ) : R) * (↑(r + 1 : ℕ) : R) * (b ^ (a + 3) * f ^ r) * (D j f * D i f)) • v i j) ∈ S :=
      S.sub_mem (S.sub_mem (S.sub_mem hcomm hA) (hB i j)) (hB j i)
    convert hcomb2 using 1
    have hscalar :
        ((↑(r + 1 : ℕ) : R) * (↑r : R) * (b ^ (a + 3) * f ^ r) * (D i f * D j f) -
          (↑(r + 1 : ℕ) : R) * (↑(r + 1 : ℕ) : R) * (b ^ (a + 3) * f ^ r) * (D i f * D j f) -
          (↑(r + 1 : ℕ) : R) * (↑(r + 1 : ℕ) : R) * (b ^ (a + 3) * f ^ r) * (D j f * D i f)) =
        -((↑(r + 1 : ℕ) : R) * (↑(r + 2 : ℕ) : R) * (b ^ (a + 3) * f ^ r) * (D i f * D j f)) := by
      push_cast; ring
    rw [sub_eq_add_neg, ← neg_smul, ← hscalar, sub_smul, sub_smul]
    abel
  have hu_mem : (b ^ 3 * f) • (w • Gromov.div nabla u) ∈ S := by
    have hsum_u : (∑ i, nabla i (w • u i)) ∈ S := S.sum_mem fun i _ => closed i _ (hu i)
    simp_rw [product] at hsum_u
    rw [Finset.sum_add_distrib, ← Finset.smul_sum] at hsum_u
    have hmul := S.smul_mem (b ^ 3 * f) hsum_u
    rw [smul_add, Finset.smul_sum] at hmul
    have hkill : (∑ i, (b ^ 3 * f) • (D i w • u i)) ∈ S := S.sum_mem fun i _ => by
      rw [← mul_smul]
      have hfw : b * f * D i w = ((a : R) * f * D i b + (↑(r + 1 : ℕ) : R) * b * D i f) * w := by
        have h := congrArg (fun z => f * z) (hDw i)
        calc b * f * D i w = f * (b * D i w) := by ring
          _ = f * ((a : R) * D i b * w + ((↑(r + 1 : ℕ) : R) * (b ^ (a + 1) * f ^ r)) * D i f) := h
          _ = ((a : R) * f * D i b + (↑(r + 1 : ℕ) : R) * b * D i f) * w := by
              dsimp only [w]; rw [pow_succ, pow_succ]; ring
      have hc : b ^ 3 * f * D i w = (b ^ 2 * ((a : R) * f * D i b + (↑(r + 1 : ℕ) : R) * b * D i f)) * w := by
        linear_combination b ^ 2 * hfw
      rw [hc, mul_smul]
      exact S.smul_mem _ (hu i)
    exact (S.add_mem_iff_right hkill).mp hmul
  have hsum_v : (∑ i, ∑ j, ((b ^ 3 * f) • (w • nabla i (nabla j (v i j))) -
      ((↑(r + 1 : ℕ) : R) * (↑(r + 2 : ℕ) : R) * (b ^ (a + 3) * f ^ r) * (D i f * D j f)) • v i j)) ∈ S :=
    S.sum_mem fun i _ => S.sum_mem fun j _ => hterm i j
  simp_rw [Finset.sum_sub_distrib, ← Finset.smul_sum] at hsum_v
  have htot : (b ^ 3 * f) • (w • (div2 nabla v + Gromov.div nabla u)) ∈ S :=
    S.smul_mem _ (S.smul_mem _ heq)
  rw [smul_add, smul_add] at htot
  have hdiv2 : (b ^ 3 * f) • (w • div2 nabla v) ∈ S :=
    (S.add_mem_iff_left hu_mem).mp htot
  have hsymb_scaled : ((↑(r + 1 : ℕ) : R) * (↑(r + 2 : ℕ) : R)) •
      ((b ^ (a + 3) * f ^ r) • symb2 D v f) ∈ S := by
    have hrem := (S.sub_mem_iff_right hdiv2).mp hsum_v
    convert hrem using 1
    unfold symb2
    simp_rw [Finset.smul_sum, ← mul_smul]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    congr 1; ring
  have hunit : IsUnit ((↑(r + 1 : ℕ) : R) * (↑(r + 2 : ℕ) : R)) := by
    have h1u : IsUnit (↑(r + 1 : ℕ) : R) := by
      have hq : (↑(r + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      simpa using (isUnit_iff_ne_zero.mpr hq).map (algebraMap ℚ R)
    have h2u : IsUnit (↑(r + 2 : ℕ) : R) := by
      have hq : (↑(r + 2 : ℕ) : ℚ) ≠ 0 := by positivity
      have hu := (isUnit_iff_ne_zero.mpr hq).map (algebraMap ℚ R)
      rwa [map_natCast] at hu
    exact h1u.mul h2u
  obtain ⟨u₀, hu₀⟩ := hunit
  rw [← hu₀] at hsymb_scaled
  have hfin := S.smul_mem (↑(u₀⁻¹) : R) hsymb_scaled
  rwa [← mul_smul, Units.inv_mul, one_smul] at hfin

end HigherOrderPDE.Engine
end
