module

public import ym_mass_gap.quantum_rigidity.bridge_loss
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FieldSimp

/-!
# Simultaneous shortened pieces and Hilbert–Schmidt summation in (1)

The bridge measure is unnormalized. Its total mass is the original kernel
at the chosen endpoints. No independence of the marked pieces is used.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Finset
namespace YMMassGap.BridgeTail

variable {k : ℕ}

def lists (k j : ℕ) := (univ : Finset (Fin k)).powersetCard j

def hit (A S : Finset (Fin k)) : ℝ := if S ⊆ A then 1 else 0

theorem count (A : Finset (Fin k)) {δ : ℝ} (hd : 0 ≤ δ)
    {j : ℕ} (hj : j = ⌈k*δ/4⌉₊) :
    (∑ i : Fin k, hit A {i}) ≤ k * (∑ S ∈ lists k j, hit A S) + k*δ/4 := by
  have eq : (∑ i : Fin k, hit A {i}) = (A.card : ℝ) := by
    simp [hit]
  rw [eq]
  have nn (S : Finset (Fin k)) : 0 ≤ hit A S := by unfold hit; split <;> norm_num
  by_cases h : j ≤ A.card
  · obtain ⟨S,hS,he⟩ := exists_subset_card_eq h
    have mem : S ∈ lists k j := mem_powersetCard.mpr ⟨subset_univ _,he⟩
    have l := single_le_sum (f := hit A) (fun i _ => nn i) mem
    rw [hit, ite_eq_left hS] at l
    have a : (A.card:ℝ) ≤ k := by exact_mod_cast (card_le_univ A).trans_eq (Fintype.card_fin k)
    apply a.trans
    exact le_add_of_le_of_nonneg (le_mul_of_one_le_right (by positivity) l) (by positivity)
  · rw [hj] at h
    exact le_add_of_nonneg_of_le
      (mul_nonneg (by positivity) (sum_nonneg fun i _ => nn i))
      (Nat.lt_ceil.mp (not_le.mp h)).le

variable {Ω : Type*} [MeasurableSpace Ω]

/-- At least a δ/4 fraction of the bridge mass is covered by the sum of
the j-fold intersection masses. The single-piece lower bound comes from
BridgeShortening.piece and the equal shortened marginal identities. -/
theorem simultaneous (μ : Measure Ω) [IsFiniteMeasure μ] (A : Ω → Finset (Fin k))
    {δ : ℝ} (hd : 0 ≤ δ) (hk : 0 < k) {j : ℕ} (hj : j = ⌈k*δ/4⌉₊)
    (hi : ∀ S, Integrable (fun w => hit (A w) S) μ)
    (piece : ∀ i, δ/2 * μ.real Set.univ ≤ ∫ w, hit (A w) {i} ∂μ) :
    δ/4 * μ.real Set.univ ≤ ∑ S ∈ lists k j, ∫ w, hit (A w) S ∂μ := by
  let f (i : Fin k) (w : Ω) := hit (A w) {i}
  let g (S : Finset (Fin k)) (w : Ω) := hit (A w) S
  have hf (i : Fin k) (_ : i ∈ univ) : Integrable (f i) μ := hi _
  have hg (S : Finset (Fin k)) (_ : S ∈ lists k j) : Integrable (g S) μ := hi _
  apply BridgeShortening.many (count := ∫ w, ∑ i, f i w ∂μ)
    (by exact_mod_cast hk : (0:ℝ) < k)
  · rw [integral_finsetSum _ hf]
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
      sum_le_sum (s := univ) (fun i _ => piece i)
  · have ig := (integrable_finsetSum _ hg).const_mul (k:ℝ)
    have h := integral_mono (integrable_finsetSum _ hf)
      (ig.add (integrable_const (k*δ/4))) (fun w => count (A w) hd hj)
    simp only [Pi.add_apply] at h
    rw [integral_add ig (integrable_const _), integral_const_mul, integral_finsetSum _ hg,
      integral_const,smul_eq_mul,mul_comm (μ.real Set.univ)] at h
    exact h

variable {X : Type*} [MeasurableSpace X] {ν : Measure X}

/-- Squared form of (1). B S is the kernel for the prescribed j marked
positions. The product norm bound and bridge representation enter here. -/
theorem tail (p short : X → ℝ) (B : Finset (Fin k) → X → ℝ)
    {δ : ℝ} (hd : 0 < δ) {j : ℕ} {C : ℝ}
    (iE : Integrable (BridgeLoss.adverse p short δ) ν)
    (iB : ∀ S ∈ lists k j, Integrable (fun x => B S x ^ 2) ν)
    (hs : ∀ S ∈ lists k j, (∫ x, B S x ^ 2 ∂ν) ≤ (C^j)^2)
    (hp : ∀ x, 0 ≤ p x)
    (cover : ∀ x, short x < (1-δ)*p x → δ/4 * p x ≤ ∑ S ∈ lists k j, B S x) :
    (∫ x, BridgeLoss.adverse p short δ x ∂ν) ≤ (4/δ * k.choose j * C^j)^2 := by
  let n : ℝ := k.choose j
  have hn : 0 ≤ n := by unfold n; positivity
  have card : ((lists k j).card : ℝ) = n := by simp [lists,card_powersetCard,n]
  have pt (x : X) : (δ/4)^2 * BridgeLoss.adverse p short δ x ≤
      n * ∑ S ∈ lists k j, B S x ^ 2 := by
    unfold BridgeLoss.adverse
    split
    · rename_i h
      rw [← mul_pow]
      apply (pow_le_pow_left₀ (mul_nonneg (by positivity) (hp x)) (cover x h) 2).trans
      rw [← card]
      exact sq_sum_le_card_mul_sum_sq
    · rw [mul_zero]
      exact mul_nonneg hn (sum_nonneg fun i _ => sq_nonneg _)
  have h := integral_mono (iE.const_mul ((δ/4)^2)) ((integrable_finsetSum _ iB).const_mul n) pt
  rw [integral_const_mul, integral_const_mul, integral_finsetSum _ iB] at h
  have a := sum_le_sum hs
  rw [sum_const,nsmul_eq_mul,card] at a
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (δ/4)^2)
  apply (h.trans (mul_le_mul_of_nonneg_left a hn)).trans_eq
  unfold n
  field_simp

/-- Equation (1) from bridge masses, a shortened kernel for each local
ratio and the marked product bound. No operator model is assumed for X. -/
theorem bridge_bound (p short : X → ℝ) (μ : X → Measure Ω) [∀ x, IsFiniteMeasure (μ x)]
    (R : X → Fin k → Ω → ℝ) (A : X → Ω → Finset (Fin k))
    {δ : ℝ} (hd : 0 < δ) (hk : 0 < k) {j : ℕ} (hj : j = ⌈k*δ/4⌉₊)
    (u b : ℕ) (Z : ℝ)
    (mass : ∀ x, (μ x).real Set.univ = p x)
    (piece : ∀ x i, Integrable (R x i) (μ x) ∧ (∫ w, R x i w ∂μ x) = short x)
    (nonneg : ∀ x i w, 0 ≤ R x i w)
    (marks : ∀ x i w, i ∈ A x w ↔ R x i w < 1-δ/2)
    (hi : ∀ x S, Integrable (fun w => hit (A x w) S) (μ x))
    (iE : Integrable (BridgeLoss.adverse p short δ) ν)
    (iB : ∀ S ∈ lists k j, Integrable (fun x => (∫ w, hit (A x w) S ∂μ x)^2) ν)
    (hs : ∀ S ∈ lists k j, (∫ x, (∫ w, hit (A x w) S ∂μ x)^2 ∂ν) ≤
      ((8*u*Real.sqrt Z/(δ*b))^j)^2) :
    (∫ x, BridgeLoss.adverse p short δ x ∂ν) ≤
      (4/δ * k.choose j * (8*u*Real.sqrt Z/(δ*b))^j)^2 := by
  apply tail p short (fun S x => ∫ w, hit (A x w) S ∂μ x) hd iE iB hs
  · intro x
    rw [← mass]
    positivity
  intro x hx
  rw [← mass] at hx ⊢
  apply simultaneous (μ x) (A x) hd.le hk hj (hi x)
  intro i
  have pos (w : Ω) : 0 ≤ hit (A x w) {i} := by unfold hit; split <;> norm_num
  apply BridgeShortening.piece hd.le (integral_nonneg pos) hx.le
  have one := integrable_const (μ := μ x) (1:ℝ)
  have h := integral_mono ((one.sub (hi x {i})).const_mul (1-δ/2)) (piece x i).1 (by
    intro w
    simp only [Pi.sub_apply,hit,singleton_subset_iff,marks]
    split
    · simpa using nonneg x i w
    · rename_i h
      simpa using not_lt.mp h)
  simp only [Pi.sub_apply] at h
  rw [(piece x i).2, integral_const_mul, integral_sub one (hi x {i}), integral_const,
    smul_eq_mul, mul_one] at h
  exact h

end YMMassGap.BridgeTail
