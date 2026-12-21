module

public import plurality_stablest.negative_rho
public import Mathlib.Data.ZMod.Basic
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Circular Riesz–Baernstein Rearrangement Inequality on `S¹`

Proves the **exact continuum Circular Riesz–Baernstein Rearrangement Inequality** for the
Von Mises kernel `exp(±z cos(2π(x - y)))` (and equivalently `exp(±z cos(θ₁ - θ₂))` on `(-π, π)`),
100% from first principles in Lean 4 (zero `sorry`, standard axioms only):

1. **Discrete Two-Point Polarization on `ZMod (2 * M)` (`discrete_circular_riesz`):**
   For any `z ≥ 0` and subsets `A, B ⊆ ZMod (2 * M)`, the discrete Von Mises overlap
   `∑_{x ∈ A, y ∈ B} exp(z cos(θ_x - θ_y))` is maximized by the centered discrete arcs
   `discreteArc M A.card`, `discreteArc M B.card`.
   Proof: strict linear tie-breaker `g(x) = cos(θ_x - π / (4M))` satisfies the exact trig
   factorization `g(x) - g(σ x) = C * sin(θ_x - α)` and
   `cos(θ_x - θ_y) - cos(θ_x - θ_{σ y}) = (2 / C²) (g(x) - g(σ x)) (g(y) - g(σ y))`,
   so every reflection polarization weakly increases the Riesz sum and strictly increases the
   tie-breaker sum unless both sets are initial segments of `g`.
2. **Continuum Positive-`z` Rearrangement (`circular_riesz_baernstein_pos` & `circular_riesz_Ioo_pos`):**
   Lifts `discrete_circular_riesz` to arbitrary measurable sets `E, F ⊆ [0, 1)` (and `(-π, π)`)
   via `Integrable.exists_hasCompactSupport_integral_sub_le` + uniform grid thresholding.
3. **Continuum Negative-`-z` Rearrangement (`circular_riesz_baernstein_neg` & `circular_riesz_Ioo_neg`):**
   4-line half-turn complement corollary:
   `∬_{E × F} exp(-z cos(2π(x - y))) ≥ psiVM (-z) |E| |F|`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open scoped BigOperators
open Real Set Filter Topology MeasureTheory

namespace PluralityStablest

/-! ## 1. Discrete Circular Riesz–Baernstein on `ZMod (2 * M)` via Two-Point Polarization -/

/-- Angle `θ_N(x) = 2π x.val / N` for `x : ZMod N`. -/
def thetaN (N : ℕ) (x : ZMod N) : ℝ :=
  2 * Real.pi * (x.val : ℝ) / (N : ℝ)

/-- Strict tie-breaking linear potential `g_N(x) = cos(θ_N(x) - π / (2N))`. -/
def tieBreak (N : ℕ) (x : ZMod N) : ℝ :=
  Real.cos (thetaN N x - Real.pi / (2 * (N : ℝ)))

/-- Discrete Von Mises kernel on `ZMod N`. -/
def vmWeight (N : ℕ) (z : ℝ) (x y : ZMod N) : ℝ :=
  Real.exp (z * Real.cos (thetaN N x - thetaN N y))

/-- Discrete Riesz overlap functional on `ZMod N`. -/
def discreteRiesz (N : ℕ) (z : ℝ) (A B : Finset (ZMod N)) : ℝ :=
  ∑ x ∈ A, ∑ y ∈ B, vmWeight N z x y

private lemma thetaN_add_sub_eq {N : ℕ} [NeZero N] (u v x : ZMod N) :
    ∃ k : ℤ, thetaN N (u + v - x) + thetaN N x = thetaN N u + thetaN N v + k * (2 * Real.pi) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hmod : ((u + v - x).val + x.val) % N = (u.val + v.val) % N := by
    have h1 : (((u + v - x).val + x.val : ℕ) : ZMod N) = ((u.val + v.val : ℕ) : ZMod N) := by
      simp only [Nat.cast_add, ZMod.natCast_zmod_val]
      ring
    have h2 := congr_arg ZMod.val h1
    rw [ZMod.val_natCast, ZMod.val_natCast] at h2
    exact h2
  have hdvd : (N : ℤ) ∣ (((u + v - x).val + x.val : ℤ) - (u.val + v.val : ℤ)) := by
    have hmeq : ((u.val + v.val : ℕ) : ℤ) ≡ (((u + v - x).val + x.val : ℕ) : ℤ) [ZMOD (N : ℤ)] := by
      rw [Int.natCast_modEq_iff]
      exact hmod.symm
    have hd := Int.modEq_iff_dvd.mp hmeq
    simpa [Nat.cast_add] using hd
  rcases hdvd with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  unfold thetaN
  have hkR : ((u + v - x).val : ℝ) + (x.val : ℝ) - ((u.val : ℝ) + (v.val : ℝ)) = (N : ℝ) * (k : ℝ) := by
    exact_mod_cast hk
  field_simp [hN]
  linarith

private lemma cos_thetaN_refl {N : ℕ} [NeZero N] (u v x : ZMod N) (φ : ℝ) :
    Real.cos (thetaN N (u + v - x) - φ) = Real.cos (thetaN N u + thetaN N v - thetaN N x - φ) := by
  rcases thetaN_add_sub_eq u v x with ⟨k, hk⟩
  have h : thetaN N (u + v - x) - φ = (thetaN N u + thetaN N v - thetaN N x - φ) + k * (2 * Real.pi) := by
    linarith
  rw [h, Real.cos_add_int_mul_two_pi]

private lemma sin_thetaN_refl {N : ℕ} [NeZero N] (u v x : ZMod N) (φ : ℝ) :
    Real.sin (thetaN N (u + v - x) - φ) = Real.sin (thetaN N u + thetaN N v - thetaN N x - φ) := by
  rcases thetaN_add_sub_eq u v x with ⟨k, hk⟩
  have h : thetaN N (u + v - x) - φ = (thetaN N u + thetaN N v - thetaN N x - φ) + k * (2 * Real.pi) := by
    linarith
  rw [h, Real.sin_add_int_mul_two_pi]

private lemma tieBreak_sub_refl {N : ℕ} [NeZero N] (u v x : ZMod N) :
    let α := (thetaN N u + thetaN N v) / 2
    let ε := Real.pi / (2 * (N : ℝ))
    tieBreak N x - tieBreak N (u + v - x) = (-2 * Real.sin (α - ε)) * Real.sin (thetaN N x - α) := by
  dsimp only
  set α : ℝ := (thetaN N u + thetaN N v) / 2
  set ε : ℝ := Real.pi / (2 * (N : ℝ))
  unfold tieBreak
  rw [cos_thetaN_refl u v x (Real.pi / (2 * (N : ℝ)))]
  have h1 : thetaN N x - Real.pi / (2 * (N : ℝ)) = (thetaN N x - α) + (α - ε) := by
    simp only [α, ε]; ring
  have h2 : thetaN N u + thetaN N v - thetaN N x - Real.pi / (2 * (N : ℝ)) = (α - ε) - (thetaN N x - α) := by
    simp only [α, ε]; ring
  rw [h1, h2, Real.cos_add (thetaN N x - α) (α - ε), Real.cos_sub (α - ε) (thetaN N x - α)]
  ring

private lemma cos_sub_refl_eq {N : ℕ} [NeZero N] (u v x y : ZMod N) :
    let α := (thetaN N u + thetaN N v) / 2
    Real.cos (thetaN N x - thetaN N y) - Real.cos (thetaN N x - thetaN N (u + v - y)) =
      2 * Real.sin (thetaN N x - α) * Real.sin (thetaN N y - α) := by
  dsimp only
  set α : ℝ := (thetaN N u + thetaN N v) / 2
  have hcos : Real.cos (thetaN N x - thetaN N (u + v - y)) =
      Real.cos (thetaN N (u + v - y) - thetaN N x) := by rw [← Real.cos_neg, neg_sub]
  rw [hcos, cos_thetaN_refl u v y (thetaN N x)]
  have h1 : thetaN N x - thetaN N y = (thetaN N x - α) - (thetaN N y - α) := by ring
  have h2 : thetaN N u + thetaN N v - thetaN N y - thetaN N x =
      -((thetaN N x - α) + (thetaN N y - α)) := by simp only [α]; ring
  rw [h1, h2, Real.cos_neg, Real.cos_sub, Real.cos_add]
  ring

private lemma vmWeight_refl_refl {N : ℕ} [NeZero N] (u v x y : ZMod N) (z : ℝ) :
    vmWeight N z (u + v - x) (u + v - y) = vmWeight N z x y := by
  unfold vmWeight
  congr 2
  rw [cos_thetaN_refl u v x (thetaN N (u + v - y))]
  have h1 : thetaN N u + thetaN N v - thetaN N x - thetaN N (u + v - y) =
      -(thetaN N (u + v - y) - (thetaN N u + thetaN N v - thetaN N x)) := by ring
  rw [h1, Real.cos_neg, cos_thetaN_refl u v y (thetaN N u + thetaN N v - thetaN N x)]
  have h2 : thetaN N u + thetaN N v - thetaN N y - (thetaN N u + thetaN N v - thetaN N x) =
      thetaN N x - thetaN N y := by ring
  rw [h2]

private lemma vmWeight_refl_left {N : ℕ} [NeZero N] (u v x y : ZMod N) (z : ℝ) :
    vmWeight N z (u + v - x) y = vmWeight N z x (u + v - y) := by
  have h := vmWeight_refl_refl u v x (u + v - y) z
  have hinv : u + v - (u + v - y) = y := by abel
  rw [hinv] at h
  exact h

/-- Two-point polarization of a finite subset `A ⊆ ZMod N` across the reflection `σ(x) = u + v - x`,
oriented by `g(x) > g(σ x)`. -/
private def polarizeSet {N : ℕ} [NeZero N] (u v : ZMod N) (A : Finset (ZMod N)) : Finset (ZMod N) :=
  let σ : ZMod N → ZMod N := fun x => u + v - x
  Finset.univ.filter fun x =>
    if tieBreak N (σ x) < tieBreak N x then x ∈ A ∨ σ x ∈ A
    else if tieBreak N x < tieBreak N (σ x) then x ∈ A ∧ σ x ∈ A
    else x ∈ A

private lemma polarizeSet_card {N : ℕ} [NeZero N] (u v : ZMod N) (A : Finset (ZMod N)) :
    (polarizeSet u v A).card = A.card := by
  let σ : ZMod N → ZMod N := fun x => u + v - x
  have hσ_inv : ∀ x, σ (σ x) = x := fun x => by dsimp only [σ]; abel
  have hσ_eq : ∀ x, u + v - (u + v - x) = x := fun x => by abel
  have hsum : ∀ S : Finset (ZMod N),
      2 * (S.card : ℤ) = ∑ x : ZMod N, ((if x ∈ S then (1 : ℤ) else 0) + (if σ x ∈ S then 1 else 0)) := by
    intro S
    rw [Finset.sum_add_distrib]
    have h1 : ∑ x : ZMod N, (if x ∈ S then (1 : ℤ) else 0) = (S.card : ℤ) := by
      simp
    have h2 : ∑ x : ZMod N, (if σ x ∈ S then (1 : ℤ) else 0) = (S.card : ℤ) := by
      have hbij : ∑ x : ZMod N, (if σ x ∈ S then (1 : ℤ) else 0) =
          ∑ x : ZMod N, (if x ∈ S then (1 : ℤ) else 0) :=
        Finset.sum_bij (fun x _ => σ x) (fun _ _ => Finset.mem_univ _)
          (fun a _ b _ h => by have := congr_arg σ h; simpa [hσ_inv] using this)
          (fun b _ => ⟨σ b, Finset.mem_univ _, hσ_inv b⟩)
          (fun _ _ => rfl)
      rw [hbij, h1]
    linarith
  have heq : 2 * ((polarizeSet u v A).card : ℤ) = 2 * (A.card : ℤ) := by
    rw [hsum (polarizeSet u v A), hsum A]
    refine Finset.sum_congr rfl fun x _ => ?_
    unfold polarizeSet
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, σ, hσ_eq]
    rcases lt_trichotomy (tieBreak N (u + v - x)) (tieBreak N x) with hlt | heq | hgt
    · have hnot : ¬ (tieBreak N x < tieBreak N (u + v - x)) := not_lt.mpr (le_of_lt hlt)
      simp only [hlt, hnot, ite_true, ite_false]
      by_cases hx : x ∈ A <;> by_cases hσx : u + v - x ∈ A <;> simp [hx, hσx]
    · simp [heq]
    · have hnot : ¬ (tieBreak N (u + v - x) < tieBreak N x) := not_lt.mpr (le_of_lt hgt)
      simp only [hgt, hnot, ite_true, ite_false]
      by_cases hx : x ∈ A <;> by_cases hσx : u + v - x ∈ A <;> simp [hx, hσx]
  omega

private lemma polarizeSet_riesz_ge {N : ℕ} [NeZero N] {z : ℝ} (hz : 0 ≤ z)
    {u v : ZMod N} (huv : tieBreak N v < tieBreak N u) (A B : Finset (ZMod N)) :
    discreteRiesz N z A B ≤ discreteRiesz N z (polarizeSet u v A) (polarizeSet u v B) := by
  let σ : ZMod N → ZMod N := fun x => u + v - x
  have hσ_inv : ∀ x, σ (σ x) = x := fun x => by dsimp only [σ]; abel
  have hσ_eq : ∀ x, u + v - (u + v - x) = x := fun x => by abel
  set α : ℝ := (thetaN N u + thetaN N v) / 2
  set ε : ℝ := Real.pi / (2 * (N : ℝ))
  set C : ℝ := -2 * Real.sin (α - ε)
  have hC_ne : C ≠ 0 := by
    have h := tieBreak_sub_refl u v u
    have hσu : u + v - u = v := by abel
    rw [hσu] at h
    intro h0
    have : tieBreak N u - tieBreak N v = 0 := by dsimp only [C, α, ε] at h0; rw [h, h0, zero_mul]
    linarith
  have hsin_ne : Real.sin (α - ε) ≠ 0 := by
    intro h0; apply hC_ne; dsimp only [C]; rw [h0, mul_zero]
  have hsign : ∀ x y : ZMod N,
      Real.cos (thetaN N x - thetaN N y) - Real.cos (thetaN N x - thetaN N (σ y)) =
        (2 / C ^ 2) * (tieBreak N x - tieBreak N (σ x)) * (tieBreak N y - tieBreak N (σ y)) := by
    intro x y
    have hx : tieBreak N x - tieBreak N (σ x) = C * Real.sin (thetaN N x - α) :=
      tieBreak_sub_refl u v x
    have hy : tieBreak N y - tieBreak N (σ y) = C * Real.sin (thetaN N y - α) :=
      tieBreak_sub_refl u v y
    have hxy : Real.cos (thetaN N x - thetaN N y) - Real.cos (thetaN N x - thetaN N (σ y)) =
        2 * Real.sin (thetaN N x - α) * Real.sin (thetaN N y - α) :=
      cos_sub_refl_eq u v x y
    rw [hx, hy, hxy]
    field_simp [hC_ne]
  let ind : Finset (ZMod N) → ZMod N → ℝ := fun S x => if x ∈ S then 1 else 0
  have h4 : ∀ S T : Finset (ZMod N),
      4 * discreteRiesz N z S T =
        ∑ x : ZMod N, ∑ y : ZMod N,
          (vmWeight N z x y * (ind S x * ind T y + ind S (σ x) * ind T (σ y))
            + vmWeight N z x (σ y) * (ind S x * ind T (σ y) + ind S (σ x) * ind T y)) := by
    intro S T
    have hI : ∀ f : ZMod N → ZMod N → ℝ,
        ∑ x ∈ S, ∑ y ∈ T, f x y = ∑ x : ZMod N, ∑ y : ZMod N, f x y * (ind S x * ind T y) := by
      intro f
      simp only [ind]
      rw [← Finset.sum_subset (Finset.subset_univ S) (by intro x _ hx; simp [hx])]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [← Finset.sum_subset (Finset.subset_univ T) (by intro y _ hy; simp [hy])]
      refine Finset.sum_congr rfl fun y hy => by simp [hx, hy]
    have h1 : discreteRiesz N z S T = ∑ x : ZMod N, ∑ y : ZMod N, vmWeight N z x y * (ind S x * ind T y) :=
      hI _
    have h2 : discreteRiesz N z S T = ∑ x : ZMod N, ∑ y : ZMod N, vmWeight N z x y * (ind S (σ x) * ind T (σ y)) := by
      rw [h1]
      refine Finset.sum_bij (fun x _ => σ x) (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ h => by have := congr_arg σ h; simpa [hσ_inv] using this)
        (fun b _ => ⟨σ b, Finset.mem_univ _, hσ_inv b⟩) fun x _ => ?_
      refine Finset.sum_bij (fun y _ => σ y) (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ h => by have := congr_arg σ h; simpa [hσ_inv] using this)
        (fun b _ => ⟨σ b, Finset.mem_univ _, hσ_inv b⟩) fun y _ => ?_
      dsimp only [σ]; rw [vmWeight_refl_refl, hσ_eq, hσ_eq]
    have h3 : discreteRiesz N z S T = ∑ x : ZMod N, ∑ y : ZMod N, vmWeight N z x (σ y) * (ind S x * ind T (σ y)) := by
      rw [h1]
      refine Finset.sum_congr rfl fun x _ => ?_
      refine Finset.sum_bij (fun y _ => σ y) (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ h => by have := congr_arg σ h; simpa [hσ_inv] using this)
        (fun b _ => ⟨σ b, Finset.mem_univ _, hσ_inv b⟩) fun y _ => by simp only [hσ_inv]
    have h4' : discreteRiesz N z S T = ∑ x : ZMod N, ∑ y : ZMod N, vmWeight N z x (σ y) * (ind S (σ x) * ind T y) := by
      rw [h1]
      refine Finset.sum_bij (fun x _ => σ x) (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ h => by have := congr_arg σ h; simpa [hσ_inv] using this)
        (fun b _ => ⟨σ b, Finset.mem_univ _, hσ_inv b⟩) fun x _ => ?_
      refine Finset.sum_congr rfl fun y _ => ?_
      dsimp only [σ]; rw [vmWeight_refl_left, hσ_eq, hσ_eq]
    have hsum4 : 4 * discreteRiesz N z S T =
        (∑ x : ZMod N, ∑ y : ZMod N, vmWeight N z x y * (ind S x * ind T y))
        + (∑ x : ZMod N, ∑ y : ZMod N, vmWeight N z x y * (ind S (σ x) * ind T (σ y)))
        + (∑ x : ZMod N, ∑ y : ZMod N, vmWeight N z x (σ y) * (ind S x * ind T (σ y)))
        + (∑ x : ZMod N, ∑ y : ZMod N, vmWeight N z x (σ y) * (ind S (σ x) * ind T y)) := by
      linarith [h1, h2, h3, h4']
    rw [hsum4]
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  suffices h : 4 * discreteRiesz N z A B ≤ 4 * discreteRiesz N z (polarizeSet u v A) (polarizeSet u v B) by linarith
  rw [h4 A B, h4 (polarizeSet u v A) (polarizeSet u v B)]
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
  set a1 : ℝ := ind A x; set a2 : ℝ := ind A (σ x)
  set b1 : ℝ := ind B y; set b2 : ℝ := ind B (σ y)
  set a1' : ℝ := ind (polarizeSet u v A) x; set a2' : ℝ := ind (polarizeSet u v A) (σ x)
  set b1' : ℝ := ind (polarizeSet u v B) y; set b2' : ℝ := ind (polarizeSet u v B) (σ y)
  have hsum_a : a1' + a2' = a1 + a2 := by
    simp only [a1', a2', a1, a2, ind, polarizeSet, Finset.mem_filter, Finset.mem_univ, true_and, σ, hσ_eq]
    rcases lt_trichotomy (tieBreak N (u + v - x)) (tieBreak N x) with hlt | heq | hgt
    · have hnot : ¬ (tieBreak N x < tieBreak N (u + v - x)) := not_lt.mpr (le_of_lt hlt)
      simp only [hlt, hnot, ite_true, ite_false]
      by_cases hx : x ∈ A <;> by_cases hσx : u + v - x ∈ A <;> simp [hx, hσx]
    · simp [heq]
    · have hnot : ¬ (tieBreak N (u + v - x) < tieBreak N x) := not_lt.mpr (le_of_lt hgt)
      simp only [hgt, hnot, ite_true, ite_false]
      by_cases hx : x ∈ A <;> by_cases hσx : u + v - x ∈ A <;> simp [hx, hσx]
  have hsum_b : b1' + b2' = b1 + b2 := by
    simp only [b1', b2', b1, b2, ind, polarizeSet, Finset.mem_filter, Finset.mem_univ, true_and, σ, hσ_eq]
    rcases lt_trichotomy (tieBreak N (u + v - y)) (tieBreak N y) with hlt | heq | hgt
    · have hnot : ¬ (tieBreak N y < tieBreak N (u + v - y)) := not_lt.mpr (le_of_lt hlt)
      simp only [hlt, hnot, ite_true, ite_false]
      by_cases hy : y ∈ B <;> by_cases hσy : u + v - y ∈ B <;> simp [hy, hσy]
    · simp [heq]
    · have hnot : ¬ (tieBreak N (u + v - y) < tieBreak N y) := not_lt.mpr (le_of_lt hgt)
      simp only [hgt, hnot, ite_true, ite_false]
      by_cases hy : y ∈ B <;> by_cases hσy : u + v - y ∈ B <;> simp [hy, hσy]
  have hdiff_id :
      (vmWeight N z x y * (a1' * b1' + a2' * b2') + vmWeight N z x (σ y) * (a1' * b2' + a2' * b1'))
      - (vmWeight N z x y * (a1 * b1 + a2 * b2) + vmWeight N z x (σ y) * (a1 * b2 + a2 * b1))
      = (1 / 2 : ℝ) * (vmWeight N z x y - vmWeight N z x (σ y))
          * ((a1' - a2') * (b1' - b2') - (a1 - a2) * (b1 - b2)) := by
    have hprod_eq : (a1' + a2') * (b1' + b2') = (a1 + a2) * (b1 + b2) := by rw [hsum_a, hsum_b]
    have htot : (a1' * b1' + a2' * b2') + (a1' * b2' + a2' * b1') =
        (a1 * b1 + a2 * b2) + (a1 * b2 + a2 * b1) := by linarith [hprod_eq]
    have hsq : 2 * ((a1' * b1' + a2' * b2') - (a1 * b1 + a2 * b2)) =
        (a1' - a2') * (b1' - b2') - (a1 - a2) * (b1 - b2) := by linarith [hprod_eq]
    have h1 : (a1' * b2' + a2' * b1') - (a1 * b2 + a2 * b1) = -((a1' * b1' + a2' * b2') - (a1 * b1 + a2 * b2)) := by
      linarith [htot]
    calc (vmWeight N z x y * (a1' * b1' + a2' * b2') + vmWeight N z x (σ y) * (a1' * b2' + a2' * b1'))
          - (vmWeight N z x y * (a1 * b1 + a2 * b2) + vmWeight N z x (σ y) * (a1 * b2 + a2 * b1))
        = vmWeight N z x y * ((a1' * b1' + a2' * b2') - (a1 * b1 + a2 * b2))
          + vmWeight N z x (σ y) * ((a1' * b2' + a2' * b1') - (a1 * b2 + a2 * b1)) := by ring
      _ = (vmWeight N z x y - vmWeight N z x (σ y)) * ((a1' * b1' + a2' * b2') - (a1 * b1 + a2 * b2)) := by
          rw [h1]; ring
      _ = (1 / 2 : ℝ) * (vmWeight N z x y - vmWeight N z x (σ y))
          * ((a1' - a2') * (b1' - b2') - (a1 - a2) * (b1 - b2)) := by rw [← hsq]; ring
  have hda_pos : tieBreak N (σ x) < tieBreak N x → a1' - a2' = |a1 - a2| := by
    intro hlt
    have hlt' : tieBreak N (u + v - x) < tieBreak N x := hlt
    have hnot : ¬ (tieBreak N x < tieBreak N (u + v - x)) := not_lt.mpr (le_of_lt hlt')
    simp only [a1', a2', a1, a2, ind, polarizeSet, Finset.mem_filter, Finset.mem_univ, true_and, σ, hσ_eq, hlt', hnot, ite_true, ite_false]
    by_cases hx : x ∈ A <;> by_cases hσx : u + v - x ∈ A <;> simp [hx, hσx]
  have hda_neg : tieBreak N x < tieBreak N (σ x) → a1' - a2' = -|a1 - a2| := by
    intro hgt
    have hgt' : tieBreak N x < tieBreak N (u + v - x) := hgt
    have hnot : ¬ (tieBreak N (u + v - x) < tieBreak N x) := not_lt.mpr (le_of_lt hgt')
    simp only [a1', a2', a1, a2, ind, polarizeSet, Finset.mem_filter, Finset.mem_univ, true_and, σ, hσ_eq, hgt', hnot, ite_true, ite_false]
    by_cases hx : x ∈ A <;> by_cases hσx : u + v - x ∈ A <;> simp [hx, hσx]
  have hdb_pos : tieBreak N (σ y) < tieBreak N y → b1' - b2' = |b1 - b2| := by
    intro hlt
    have hlt' : tieBreak N (u + v - y) < tieBreak N y := hlt
    have hnot : ¬ (tieBreak N y < tieBreak N (u + v - y)) := not_lt.mpr (le_of_lt hlt')
    simp only [b1', b2', b1, b2, ind, polarizeSet, Finset.mem_filter, Finset.mem_univ, true_and, σ, hσ_eq, hlt', hnot, ite_true, ite_false]
    by_cases hy : y ∈ B <;> by_cases hσy : u + v - y ∈ B <;> simp [hy, hσy]
  have hdb_neg : tieBreak N y < tieBreak N (σ y) → b1' - b2' = -|b1 - b2| := by
    intro hgt
    have hgt' : tieBreak N y < tieBreak N (u + v - y) := hgt
    have hnot : ¬ (tieBreak N (u + v - y) < tieBreak N y) := not_lt.mpr (le_of_lt hgt')
    simp only [b1', b2', b1, b2, ind, polarizeSet, Finset.mem_filter, Finset.mem_univ, true_and, σ, hσ_eq, hgt', hnot, ite_true, ite_false]
    by_cases hy : y ∈ B <;> by_cases hσy : u + v - y ∈ B <;> simp [hy, hσy]
  have hmul_abs : (a1 - a2) * (b1 - b2) ≤ |a1 - a2| * |b1 - b2| := by
    rw [← abs_mul]; exact le_abs_self _
  have hmul_neg_abs : -(|a1 - a2| * |b1 - b2|) ≤ (a1 - a2) * (b1 - b2) := by
    rw [← abs_mul]; exact neg_abs_le _
  have hC2 : 0 < 2 / C ^ 2 := by positivity
  have hnonneg : 0 ≤ (vmWeight N z x y - vmWeight N z x (σ y)) * ((a1' - a2') * (b1' - b2') - (a1 - a2) * (b1 - b2)) := by
    rcases lt_trichotomy (tieBreak N (σ x)) (tieBreak N x) with hx1 | hx0 | hx2 <;>
    rcases lt_trichotomy (tieBreak N (σ y)) (tieBreak N y) with hy1 | hy0 | hy2
    · have hw : vmWeight N z x (σ y) ≤ vmWeight N z x y := by
        unfold vmWeight; apply Real.exp_le_exp.mpr
        have h := hsign x y
        have hpos : 0 ≤ (2 / C ^ 2) * (tieBreak N x - tieBreak N (σ x)) * (tieBreak N y - tieBreak N (σ y)) :=
          mul_nonneg (mul_nonneg (le_of_lt hC2) (by linarith)) (by linarith)
        nlinarith [hz, h, hpos]
      rw [hda_pos hx1, hdb_pos hy1]; nlinarith
    · have hw : vmWeight N z x y = vmWeight N z x (σ y) := by
        unfold vmWeight; congr 2; have h := hsign x y; rw [hy0, sub_self, mul_zero] at h; linarith
      rw [hw, sub_self, zero_mul]
    · have hw : vmWeight N z x y ≤ vmWeight N z x (σ y) := by
        unfold vmWeight; apply Real.exp_le_exp.mpr
        have h := hsign x y
        have hneg : (2 / C ^ 2) * (tieBreak N x - tieBreak N (σ x)) * (tieBreak N y - tieBreak N (σ y)) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (le_of_lt hC2) (by linarith)) (by linarith)
        nlinarith [hz, h, hneg]
      rw [hda_pos hx1, hdb_neg hy2]; nlinarith
    · have hw : vmWeight N z x y = vmWeight N z x (σ y) := by
        unfold vmWeight; congr 2; have h := hsign x y; rw [hx0, sub_self, mul_zero, zero_mul] at h; linarith
      rw [hw, sub_self, zero_mul]
    · have hw : vmWeight N z x y = vmWeight N z x (σ y) := by
        unfold vmWeight; congr 2; have h := hsign x y; rw [hx0, sub_self, mul_zero, zero_mul] at h; linarith
      rw [hw, sub_self, zero_mul]
    · have hw : vmWeight N z x y = vmWeight N z x (σ y) := by
        unfold vmWeight; congr 2; have h := hsign x y; rw [hx0, sub_self, mul_zero, zero_mul] at h; linarith
      rw [hw, sub_self, zero_mul]
    · have hw : vmWeight N z x y ≤ vmWeight N z x (σ y) := by
        unfold vmWeight; apply Real.exp_le_exp.mpr
        have h := hsign x y
        have hneg : (2 / C ^ 2) * (tieBreak N x - tieBreak N (σ x)) * (tieBreak N y - tieBreak N (σ y)) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (le_of_lt hC2) (by linarith)) (by linarith)
        nlinarith [hz, h, hneg]
      rw [hda_neg hx2, hdb_pos hy1]; nlinarith
    · have hw : vmWeight N z x y = vmWeight N z x (σ y) := by
        unfold vmWeight; congr 2; have h := hsign x y; rw [hy0, sub_self, mul_zero] at h; linarith
      rw [hw, sub_self, zero_mul]
    · have hw : vmWeight N z x (σ y) ≤ vmWeight N z x y := by
        unfold vmWeight; apply Real.exp_le_exp.mpr
        have h := hsign x y
        have hpos : 0 ≤ (2 / C ^ 2) * (tieBreak N x - tieBreak N (σ x)) * (tieBreak N y - tieBreak N (σ y)) :=
          mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (le_of_lt hC2) (by linarith)) (by linarith)
        nlinarith [hz, h, hpos]
      rw [hda_neg hx2, hdb_neg hy2]; nlinarith
  linarith

private lemma polarizeSet_tieBreak_ge {N : ℕ} [NeZero N] (u v : ZMod N) (A : Finset (ZMod N)) :
    ∑ x ∈ A, tieBreak N x ≤ ∑ x ∈ polarizeSet u v A, tieBreak N x := by
  let σ : ZMod N → ZMod N := fun x => u + v - x
  have hσ_inv : ∀ x, σ (σ x) = x := fun x => by dsimp only [σ]; abel
  have hσ_eq : ∀ x, u + v - (u + v - x) = x := fun x => by abel
  let ind : Finset (ZMod N) → ZMod N → ℝ := fun S x => if x ∈ S then 1 else 0
  have h2 : ∀ S : Finset (ZMod N),
      2 * (∑ x ∈ S, tieBreak N x) =
        ∑ x : ZMod N, (tieBreak N x * ind S x + tieBreak N (σ x) * ind S (σ x)) := by
    intro S
    rw [Finset.sum_add_distrib]
    have h1 : ∑ x : ZMod N, tieBreak N x * ind S x = ∑ x ∈ S, tieBreak N x := by
      simp only [ind]
      rw [← Finset.sum_subset (Finset.subset_univ S) (by intro x _ hx; simp [hx])]
      exact Finset.sum_congr rfl fun x hx => by simp [hx]
    have h2' : ∑ x : ZMod N, tieBreak N (σ x) * ind S (σ x) = ∑ x ∈ S, tieBreak N x := by
      rw [← h1]
      exact Finset.sum_bij (fun x _ => σ x) (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ h => by have := congr_arg σ h; simpa [hσ_inv] using this)
        (fun b _ => ⟨σ b, Finset.mem_univ _, hσ_inv b⟩) (fun _ _ => rfl)
    linarith
  suffices h : 2 * (∑ x ∈ A, tieBreak N x) ≤ 2 * (∑ x ∈ polarizeSet u v A, tieBreak N x) by linarith
  rw [h2 A, h2 (polarizeSet u v A)]
  refine Finset.sum_le_sum fun x _ => ?_
  simp only [ind, polarizeSet, Finset.mem_filter, Finset.mem_univ, true_and, σ, hσ_eq]
  rcases lt_trichotomy (tieBreak N (u + v - x)) (tieBreak N x) with hlt | heq | hgt
  · have hnot : ¬ (tieBreak N x < tieBreak N (u + v - x)) := not_lt.mpr (le_of_lt hlt)
    simp only [hlt, hnot, ite_true, ite_false]
    by_cases hx : x ∈ A <;> by_cases hσx : u + v - x ∈ A <;> simp [hx, hσx]; linarith
  · simp [heq]
  · have hnot : ¬ (tieBreak N (u + v - x) < tieBreak N x) := not_lt.mpr (le_of_lt hgt)
    simp only [hgt, hnot, ite_true, ite_false]
    by_cases hx : x ∈ A <;> by_cases hσx : u + v - x ∈ A <;> simp [hx, hσx]; linarith

private lemma polarizeSet_tieBreak_gt {N : ℕ} [NeZero N] {u v : ZMod N}
    (huv : tieBreak N v < tieBreak N u) {A : Finset (ZMod N)} (hv : v ∈ A) (hu : u ∉ A) :
    ∑ x ∈ A, tieBreak N x < ∑ x ∈ polarizeSet u v A, tieBreak N x := by
  let σ : ZMod N → ZMod N := fun x => u + v - x
  have hσ_inv : ∀ x, σ (σ x) = x := fun x => by dsimp only [σ]; abel
  have hσ_eq : ∀ x, u + v - (u + v - x) = x := fun x => by abel
  let ind : Finset (ZMod N) → ZMod N → ℝ := fun S x => if x ∈ S then 1 else 0
  have h2 : ∀ S : Finset (ZMod N),
      2 * (∑ x ∈ S, tieBreak N x) =
        ∑ x : ZMod N, (tieBreak N x * ind S x + tieBreak N (σ x) * ind S (σ x)) := by
    intro S
    rw [Finset.sum_add_distrib]
    have h1 : ∑ x : ZMod N, tieBreak N x * ind S x = ∑ x ∈ S, tieBreak N x := by
      simp only [ind]
      rw [← Finset.sum_subset (Finset.subset_univ S) (by intro x _ hx; simp [hx])]
      exact Finset.sum_congr rfl fun x hx => by simp [hx]
    have h2' : ∑ x : ZMod N, tieBreak N (σ x) * ind S (σ x) = ∑ x ∈ S, tieBreak N x := by
      rw [← h1]
      exact Finset.sum_bij (fun x _ => σ x) (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ h => by have := congr_arg σ h; simpa [hσ_inv] using this)
        (fun b _ => ⟨σ b, Finset.mem_univ _, hσ_inv b⟩) (fun _ _ => rfl)
    linarith
  suffices h : 2 * (∑ x ∈ A, tieBreak N x) < 2 * (∑ x ∈ polarizeSet u v A, tieBreak N x) by linarith
  rw [h2 A, h2 (polarizeSet u v A)]
  refine Finset.sum_lt_sum (fun x _ => ?_) ⟨u, Finset.mem_univ u, ?_⟩
  · simp only [ind, polarizeSet, Finset.mem_filter, Finset.mem_univ, true_and, σ, hσ_eq]
    rcases lt_trichotomy (tieBreak N (u + v - x)) (tieBreak N x) with hlt | heq | hgt
    · have hnot : ¬ (tieBreak N x < tieBreak N (u + v - x)) := not_lt.mpr (le_of_lt hlt)
      simp only [hlt, hnot, ite_true, ite_false]
      by_cases hx : x ∈ A <;> by_cases hσx : u + v - x ∈ A <;> simp [hx, hσx]; linarith
    · simp [heq]
    · have hnot : ¬ (tieBreak N (u + v - x) < tieBreak N x) := not_lt.mpr (le_of_lt hgt)
      simp only [hgt, hnot, ite_true, ite_false]
      by_cases hx : x ∈ A <;> by_cases hσx : u + v - x ∈ A <;> simp [hx, hσx]; linarith
  · have hσu : u + v - u = v := by abel
    have hσv : u + v - v = u := by abel
    have hnot : ¬ (tieBreak N u < tieBreak N v) := not_lt.mpr (le_of_lt huv)
    simp only [ind, polarizeSet, Finset.mem_filter, Finset.mem_univ, true_and, σ, hσu, hσv,
      huv, hnot, ite_true, ite_false, hu, hv, or_true, and_false]
    linarith

/-- Enumeration `0, +1, -1, +2, -2, ..., -(M-1), M` of `ZMod (2 * M)` in strictly decreasing
order of `tieBreak (2 * M)`. -/
def arcEnum (M : ℕ) (j : Fin (2 * M)) : ZMod (2 * M) :=
  if j.val = 0 then 0
  else if j.val % 2 = 1 then (((j.val / 2 + 1 : ℕ)) : ZMod (2 * M))
  else (-(((j.val / 2 : ℕ)) : ZMod (2 * M)))

private lemma tieBreak_arcEnum {M : ℕ} (hM : 0 < M) (j : Fin (2 * M)) :
    tieBreak (2 * M) (arcEnum M j) =
      Real.cos ((2 * (j.val : ℝ) + 1) * Real.pi / (4 * (M : ℝ))) := by
  have : NeZero (2 * M) := ⟨by omega⟩
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold tieBreak thetaN arcEnum
  split_ifs with h0 hodd
  · rw [h0]; simp only [ZMod.val_zero, Nat.cast_zero, mul_zero, zero_div, zero_sub, Real.cos_neg]
    congr 1; push_cast; field_simp [hM_ne]; ring
  · have hlt : j.val / 2 + 1 < 2 * M := by omega
    have hval : (((j.val / 2 + 1 : ℕ) : ZMod (2 * M))).val = j.val / 2 + 1 := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    rw [hval]
    have hj : (j.val : ℝ) = 2 * ((j.val / 2 : ℕ) : ℝ) + 1 := by
      have : j.val = 2 * (j.val / 2) + 1 := by omega
      exact_mod_cast this
    congr 1; push_cast; rw [hj]; field_simp [hM_ne]; ring
  · have hpos : 0 < j.val / 2 := by omega
    have hlt : j.val / 2 < 2 * M := by omega
    have hval_pos : (((j.val / 2 : ℕ) : ZMod (2 * M))).val = j.val / 2 := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    have hne0 : (((j.val / 2 : ℕ) : ZMod (2 * M))) ≠ 0 := by
      intro h; have := congr_arg ZMod.val h; rw [hval_pos, ZMod.val_zero] at this; omega
    have hval_neg : (-(((j.val / 2 : ℕ) : ZMod (2 * M)))).val = 2 * M - j.val / 2 := by
      rw [ZMod.neg_val]; simp [hne0, hval_pos]
    rw [hval_neg]
    have hj : (j.val : ℝ) = 2 * ((j.val / 2 : ℕ) : ℝ) := by
      have : j.val = 2 * (j.val / 2) := by omega
      exact_mod_cast this
    have hsub : ((2 * M - j.val / 2 : ℕ) : ℝ) = 2 * (M : ℝ) - ((j.val / 2 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have heq : 2 * Real.pi * ((2 * M - j.val / 2 : ℕ) : ℝ) / ((2 * M : ℕ) : ℝ) - Real.pi / (2 * ((2 * M : ℕ) : ℝ)) =
        2 * Real.pi - (2 * (j.val : ℝ) + 1) * Real.pi / (4 * (M : ℝ)) := by
      rw [hsub, hj]; push_cast; field_simp [hM_ne]; ring
    rw [heq, Real.cos_two_pi_sub]

private lemma tieBreak_arcEnum_strictAnti {M : ℕ} (hM : 0 < M) :
    StrictAnti (fun j : Fin (2 * M) => tieBreak (2 * M) (arcEnum M j)) := by
  intro i j hij
  dsimp only
  rw [tieBreak_arcEnum hM i, tieBreak_arcEnum hM j]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hi_lt : (i.val : ℝ) < (j.val : ℝ) := Nat.cast_lt.mpr hij
  have hj_le : (j.val : ℝ) ≤ 2 * (M : ℝ) - 1 := by
    have : j.val + 1 ≤ 2 * M := j.isLt
    have hR : (j.val : ℝ) + 1 ≤ 2 * (M : ℝ) := by exact_mod_cast this
    linarith
  have hi_mem : (2 * (i.val : ℝ) + 1) * Real.pi / (4 * (M : ℝ)) ∈ Set.Icc 0 Real.pi := by
    constructor
    · positivity
    · rw [div_le_iff₀ (by positivity)]; nlinarith
  have hj_mem : (2 * (j.val : ℝ) + 1) * Real.pi / (4 * (M : ℝ)) ∈ Set.Icc 0 Real.pi := by
    constructor
    · positivity
    · rw [div_le_iff₀ (by positivity)]; nlinarith
  have hlt : (2 * (i.val : ℝ) + 1) * Real.pi / (4 * (M : ℝ)) <
      (2 * (j.val : ℝ) + 1) * Real.pi / (4 * (M : ℝ)) := by
    exact div_lt_div_of_pos_right (by nlinarith) (by positivity)
  exact Real.strictAntiOn_cos hi_mem hj_mem hlt

private lemma arcEnum_bijective {M : ℕ} (hM : 0 < M) : Function.Bijective (arcEnum M) := by
  have hinj : Function.Injective (arcEnum M) := fun i j hij => by
    have h := congr_arg (tieBreak (2 * M)) hij
    exact (tieBreak_arcEnum_strictAnti hM).injective h
  have : NeZero (2 * M) := ⟨by omega⟩
  have hcard : Fintype.card (Fin (2 * M)) = Fintype.card (ZMod (2 * M)) := by
    rw [Fintype.card_fin, ZMod.card]
  exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcard⟩

/-- Centered discrete arc of cardinality `k ≤ 2 * M` in `ZMod (2 * M)`. -/
def discreteArc (M k : ℕ) : Finset (ZMod (2 * M)) :=
  (Finset.univ.filter fun j : Fin (2 * M) => j.val < k).image (arcEnum M)

private lemma discreteArc_card {M k : ℕ} (hM : 0 < M) (hk : k ≤ 2 * M) :
    (discreteArc M k).card = k := by
  unfold discreteArc
  rw [Finset.card_image_of_injective _ (arcEnum_bijective hM).1]
  have hbij : (Finset.univ.filter fun j : Fin (2 * M) => j.val < k).card = (Finset.range k).card := by
    refine Finset.card_bij (fun j _ => j.val) (fun j hj => by simp at hj ⊢; exact hj)
      (fun a _ b _ h => Fin.ext h) (fun n hn => ?_)
    rw [Finset.mem_range] at hn
    exact ⟨⟨n, by omega⟩, by simp [hn], rfl⟩
  rw [hbij, Finset.card_range]

private lemma eq_discreteArc_of_downward_closed {M : ℕ} (hM : 0 < M)
    {A : Finset (ZMod (2 * M))}
    (hclosed : ∀ u v : ZMod (2 * M), tieBreak (2 * M) v < tieBreak (2 * M) u → v ∈ A → u ∈ A) :
    A = discreteArc M A.card := by
  have hbij := arcEnum_bijective hM
  have : NeZero (2 * M) := ⟨by omega⟩
  have hle : A.card ≤ 2 * M := by
    calc A.card ≤ Fintype.card (ZMod (2 * M)) := Finset.card_le_univ A
      _ = 2 * M := ZMod.card _
  have hsub : discreteArc M A.card ⊆ A := by
    by_contra hnot
    rw [Finset.not_subset] at hnot
    rcases hnot with ⟨u, hu_arc, hu_notA⟩
    unfold discreteArc at hu_arc
    rw [Finset.mem_image] at hu_arc
    rcases hu_arc with ⟨ju, hju_lt, rfl⟩
    rw [Finset.mem_filter] at hju_lt
    -- Since `A` misses `arcEnum M ju` (with `ju.val < A.card`), `A` must contain some `arcEnum M jv` with `jv.val ≥ A.card`!
    have hex : ∃ jv : Fin (2 * M), A.card ≤ jv.val ∧ arcEnum M jv ∈ A := by
      by_contra hno
      push Not at hno
      have hsub2 : A ⊆ (Finset.univ.filter fun j : Fin (2 * M) => j.val < A.card).image (arcEnum M) \ {arcEnum M ju} := by
        intro x hx
        rcases hbij.2 x with ⟨jx, rfl⟩
        rw [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_image]
        refine ⟨⟨jx, by simp; by_contra hge; push Not at hge; exact hno jx hge hx, rfl⟩, ?_⟩
        intro heq; rw [heq] at hx; exact hu_notA hx
      have hc1 : A.card ≤ ((Finset.univ.filter fun j : Fin (2 * M) => j.val < A.card).image (arcEnum M) \ {arcEnum M ju}).card :=
        Finset.card_le_card hsub2
      have hmem : arcEnum M ju ∈ (Finset.univ.filter fun j : Fin (2 * M) => j.val < A.card).image (arcEnum M) :=
        Finset.mem_image.mpr ⟨ju, by simp [hju_lt.2], rfl⟩
      rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hmem), Finset.card_singleton] at hc1
      have hc2 : ((Finset.univ.filter fun j : Fin (2 * M) => j.val < A.card).image (arcEnum M)).card = A.card :=
        discreteArc_card hM hle
      have hpos : 0 < A.card := by omega
      omega
    rcases hex with ⟨jv, hjv_ge, hjv_inA⟩
    have hlt_idx : ju < jv := Fin.mk_lt_mk.mpr (by omega)
    have htb : tieBreak (2 * M) (arcEnum M jv) < tieBreak (2 * M) (arcEnum M ju) :=
      tieBreak_arcEnum_strictAnti hM hlt_idx
    exact hu_notA (hclosed _ _ htb hjv_inA)
  exact (Finset.eq_of_subset_of_card_le hsub (by rw [discreteArc_card hM hle])).symm

/-- **Discrete Circular Riesz–Baernstein Inequality on `ZMod (2 * M)`**:
For every `M ≥ 1`, `z ≥ 0`, and subsets `A, B ⊆ ZMod (2 * M)`,
`discreteRiesz (2 * M) z A B ≤ discreteRiesz (2 * M) z (discreteArc M A.card) (discreteArc M B.card)`. -/
theorem discrete_circular_riesz {M : ℕ} (hM : 0 < M) {z : ℝ} (hz : 0 ≤ z)
    (A B : Finset (ZMod (2 * M))) :
    discreteRiesz (2 * M) z A B ≤
      discreteRiesz (2 * M) z (discreteArc M A.card) (discreteArc M B.card) := by
  have : NeZero (2 * M) := ⟨by omega⟩
  -- Consider the finite nonempty set `S` of all pairs `(A', B')` with `|A'| = |A|, |B'| = |B|`.
  let S : Finset (Finset (ZMod (2 * M)) × Finset (ZMod (2 * M))) :=
    (Finset.univ.filter fun A' : Finset (ZMod (2 * M)) => A'.card = A.card) ×ˢ
    (Finset.univ.filter fun B' : Finset (ZMod (2 * M)) => B'.card = B.card)
  have hAB_mem : (A, B) ∈ S := by simp [S]
  have hS_ne : S.Nonempty := ⟨(A, B), hAB_mem⟩
  -- Pick `Imax` maximizing `discreteRiesz (2 * M) z` over `S`.
  obtain ⟨p0, hp0_mem, hp0_max⟩ := Finset.exists_max_image S (fun p => discreteRiesz (2 * M) z p.1 p.2) hS_ne
  let maxVal : ℝ := discreteRiesz (2 * M) z p0.1 p0.2
  -- Among all pairs in `S` achieving `maxVal`, pick `(A*, B*)` maximizing the tie-breaker sum!
  let Smax := S.filter fun p => discreteRiesz (2 * M) z p.1 p.2 = maxVal
  have hSmax_ne : Smax.Nonempty := ⟨p0, by simp [Smax, maxVal, hp0_mem]⟩
  obtain ⟨⟨As, Bs⟩, hAsBs_mem, hAsBs_max⟩ :=
    Finset.exists_max_image Smax (fun p => (∑ x ∈ p.1, tieBreak (2 * M) x) + (∑ y ∈ p.2, tieBreak (2 * M) y)) hSmax_ne
  have hAsBs_S : (As, Bs) ∈ S := (Finset.mem_filter.mp hAsBs_mem).1
  have hAsBs_val : discreteRiesz (2 * M) z As Bs = maxVal := (Finset.mem_filter.mp hAsBs_mem).2
  have hAs_card : As.card = A.card := by simp [S] at hAsBs_S; exact hAsBs_S.1
  have hBs_card : Bs.card = B.card := by simp [S] at hAsBs_S; exact hAsBs_S.2
  -- Show `As` and `Bs` are downward-closed under `tieBreak`!
  have hAs_closed : ∀ u v : ZMod (2 * M), tieBreak (2 * M) v < tieBreak (2 * M) u → v ∈ As → u ∈ As := by
    intro u v huv hv
    by_contra hu
    let As' := polarizeSet u v As
    let Bs' := polarizeSet u v Bs
    have hmemS : (As', Bs') ∈ S := by
      simp [S, As', Bs', polarizeSet_card, hAs_card, hBs_card]
    have hge := polarizeSet_riesz_ge hz huv As Bs
    have hle := hp0_max (As', Bs') hmemS
    have heq : discreteRiesz (2 * M) z As' Bs' = maxVal := le_antisymm hle (by linarith [hAsBs_val])
    have hmemMax : (As', Bs') ∈ Smax := Finset.mem_filter.mpr ⟨hmemS, heq⟩
    have htbA := polarizeSet_tieBreak_gt huv hv hu
    have htbB := polarizeSet_tieBreak_ge u v Bs
    have hmax := hAsBs_max (As', Bs') hmemMax
    dsimp only at hmax
    linarith
  have hBs_closed : ∀ u v : ZMod (2 * M), tieBreak (2 * M) v < tieBreak (2 * M) u → v ∈ Bs → u ∈ Bs := by
    intro u v huv hv
    by_contra hu
    let As' := polarizeSet u v As
    let Bs' := polarizeSet u v Bs
    have hmemS : (As', Bs') ∈ S := by
      simp [S, As', Bs', polarizeSet_card, hAs_card, hBs_card]
    have hge := polarizeSet_riesz_ge hz huv As Bs
    have hle := hp0_max (As', Bs') hmemS
    have heq : discreteRiesz (2 * M) z As' Bs' = maxVal := le_antisymm hle (by linarith [hAsBs_val])
    have hmemMax : (As', Bs') ∈ Smax := Finset.mem_filter.mpr ⟨hmemS, heq⟩
    have htbA := polarizeSet_tieBreak_ge u v As
    have htbB := polarizeSet_tieBreak_gt huv hv hu
    have hmax := hAsBs_max (As', Bs') hmemMax
    dsimp only at hmax
    linarith
  have hAs_eq : As = discreteArc M A.card := by
    rw [← hAs_card]; exact eq_discreteArc_of_downward_closed hM hAs_closed
  have hBs_eq : Bs = discreteArc M B.card := by
    rw [← hBs_card]; exact eq_discreteArc_of_downward_closed hM hBs_closed
  calc discreteRiesz (2 * M) z A B
      ≤ maxVal := hp0_max (A, B) hAB_mem
    _ = discreteRiesz (2 * M) z As Bs := hAsBs_val.symm
    _ = discreteRiesz (2 * M) z (discreteArc M A.card) (discreteArc M B.card) := by rw [hAs_eq, hBs_eq]

/-! ## 2. Continuum Circular Riesz–Baernstein on `[0, 1)` and `(-π, π)` -/

/-- Exact Lipschitz bound `|exp(z cos(2π t₁)) - exp(z cos(2π t₂))| ≤ 2π z e^z |t₁ - t₂|` for `z ≥ 0`. -/
private lemma exp_cos_lipschitz {z : ℝ} (hz : 0 ≤ z) (t1 t2 : ℝ) :
    |Real.exp (z * Real.cos (2 * Real.pi * t1)) - Real.exp (z * Real.cos (2 * Real.pi * t2))|
      ≤ 2 * Real.pi * z * Real.exp z * |t1 - t2| := by
  let f : ℝ → ℝ := fun t => Real.exp (z * Real.cos (2 * Real.pi * t))
  have hderiv : ∀ t : ℝ, HasDerivAt f
      (-(2 * Real.pi * z * Real.sin (2 * Real.pi * t) * Real.exp (z * Real.cos (2 * Real.pi * t)))) t := by
    intro t
    have h1 : HasDerivAt (fun s => 2 * Real.pi * s) (2 * Real.pi) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
    have h2 := ((Real.hasDerivAt_cos (2 * Real.pi * t)).comp t h1).const_mul z
    have h3 := (Real.hasDerivAt_exp (z * Real.cos (2 * Real.pi * t))).comp t h2
    exact h3.congr_deriv (by ring)
  have hbound : ∀ t : ℝ, ‖-(2 * Real.pi * z * Real.sin (2 * Real.pi * t) * Real.exp (z * Real.cos (2 * Real.pi * t)))‖
      ≤ 2 * Real.pi * z * Real.exp z := by
    intro t
    rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_mul, abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi), abs_of_nonneg hz,
        abs_of_nonneg (le_of_lt (Real.exp_pos _))]
    have hsin : |Real.sin (2 * Real.pi * t)| ≤ 1 := Real.abs_sin_le_one _
    have hexp : Real.exp (z * Real.cos (2 * Real.pi * t)) ≤ Real.exp z :=
      Real.exp_le_exp.mpr (by nlinarith [Real.cos_le_one (2 * Real.pi * t)])
    have h1 : 2 * Real.pi * z * |Real.sin (2 * Real.pi * t)| ≤ 2 * Real.pi * z := by
      have hpz : 0 ≤ 2 * Real.pi * z := by positivity
      nlinarith [hsin, hpz]
    exact mul_le_mul h1 hexp (le_of_lt (Real.exp_pos _)) (by positivity)
  have hlip := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (s := Set.univ) (f := f) (C := 2 * Real.pi * z * Real.exp z)
    (fun t _ => (hderiv t).hasDerivWithinAt) (fun t _ => hbound t) convex_univ (Set.mem_univ t2) (Set.mem_univ t1)
  simpa only [Real.norm_eq_abs, f] using hlip

/-- Uniform grid approximation of a measurable subset `E ⊆ [0, 1)` by a discrete subset `A ⊆ ZMod (2 * M)`. -/
private lemma exists_grid_approx {E : Set ℝ} (hE_meas : MeasurableSet E) (hE_sub : E ⊆ Set.Ico 0 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (δ : ℝ), 0 < δ ∧ ∀ M : ℕ, 0 < M → 1 / ((2 * M : ℕ) : ℝ) < δ →
      ∃ A : Finset (ZMod (2 * M)),
        ∫ x in Set.Ico (0 : ℝ) 1,
          |E.indicator (fun _ => (1 : ℝ)) x
            - ∑ k ∈ A, (Set.Ico ((k.val : ℝ) / (2 * M : ℕ)) (((k.val : ℝ) + 1) / (2 * M : ℕ))).indicator (fun _ => (1 : ℝ)) x| ≤ ε := by
  have hE_int : Integrable (E.indicator (fun _ => (1 : ℝ))) volume := by
    have hfin : volume E < ⊤ := lt_of_le_of_lt (measure_mono hE_sub) (by simp [Real.volume_Ico])
    exact (integrableOn_const hfin.ne).integrable_indicator hE_meas
  obtain ⟨g, _, hg_L1, hg_cont, hg_int⟩ :=
    hE_int.exists_hasCompactSupport_integral_sub_le (show 0 < ε / 4 by linarith)
  have huc : UniformContinuousOn g (Set.Icc 0 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hg_cont.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ_pos, hδ⟩ := huc (ε / 4) (by linarith)
  refine ⟨δ, hδ_pos, fun M hM hgrid => ?_⟩
  have : NeZero (2 * M) := ⟨by omega⟩
  let N : ℕ := 2 * M
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  let A : Finset (ZMod N) := Finset.univ.filter fun k => (1 / 2 : ℝ) < g ((k.val : ℝ) / (N : ℝ))
  refine ⟨A, ?_⟩
  let hA : ℝ → ℝ := fun x =>
    ∑ k ∈ A, (Set.Ico ((k.val : ℝ) / (N : ℝ)) (((k.val : ℝ) + 1) / (N : ℝ))).indicator (fun _ => (1 : ℝ)) x
  -- Pointwise bound on `x ∈ [0, 1)`: `|1_E(x) - hA(x)| ≤ 2 |1_E(x) - g(x)| + ε / 2`!
  have hpt : ∀ x ∈ Set.Ico (0 : ℝ) 1, |E.indicator (fun _ => (1 : ℝ)) x - hA x| ≤
      2 * |E.indicator (fun _ => (1 : ℝ)) x - g x| + ε / 2 := by
    intro x hx
    -- Find the unique cell `k0 ∈ ZMod N` with `x ∈ [k0/N, (k0+1)/N)`.
    let n0 : ℕ := Nat.floor ((N : ℝ) * x)
    have hn0_lt : n0 < N := by
      rw [Nat.floor_lt (mul_nonneg (le_of_lt hNpos) hx.1)]
      nlinarith [hx.2]
    let k0 : ZMod N := (n0 : ZMod N)
    have hk0_val : k0.val = n0 := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hn0_lt]
    have hx_lo : (k0.val : ℝ) / (N : ℝ) ≤ x := by
      rw [hk0_val, div_le_iff₀ hNpos, mul_comm]; exact Nat.floor_le (by nlinarith [hx.1])
    have hx_hi : x < ((k0.val : ℝ) + 1) / (N : ℝ) := by
      rw [hk0_val, lt_div_iff₀ hNpos, mul_comm]; exact Nat.lt_floor_add_one _
    -- Every other `k ≠ k0` has `x ∉ [k/N, (k+1)/N)`!
    have hdisj : ∀ k : ZMod N, k ≠ k0 →
        x ∉ Set.Ico ((k.val : ℝ) / (N : ℝ)) (((k.val : ℝ) + 1) / (N : ℝ)) := by
      intro k hne hmem
      have hval_ne : k.val ≠ k0.val := fun h => hne (by
        have h1 := ZMod.natCast_zmod_val k
        have h2 := ZMod.natCast_zmod_val k0
        rw [← h1, ← h2, h])
      rcases lt_or_gt_of_ne hval_ne with hlt | hgt
      · have hle : (k.val : ℝ) + 1 ≤ (k0.val : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hlt)
        have : ((k.val : ℝ) + 1) / (N : ℝ) ≤ (k0.val : ℝ) / (N : ℝ) :=
          div_le_div_of_nonneg_right hle (le_of_lt hNpos)
        linarith [hmem.2, hx_lo]
      · have hle : (k0.val : ℝ) + 1 ≤ (k.val : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hgt)
        have : ((k0.val : ℝ) + 1) / (N : ℝ) ≤ (k.val : ℝ) / (N : ℝ) :=
          div_le_div_of_nonneg_right hle (le_of_lt hNpos)
        linarith [hmem.1, hx_hi]
    have hhA_eq : hA x = if k0 ∈ A then 1 else 0 := by
      dsimp only [hA]
      by_cases hk0 : k0 ∈ A
      · simp only [hk0, ite_true]
        rw [Finset.sum_eq_single k0]
        · exact Set.indicator_of_mem (s := Set.Ico ((k0.val : ℝ) / (N : ℝ)) (((k0.val : ℝ) + 1) / (N : ℝ))) ⟨hx_lo, hx_hi⟩ _
        · intro k _ hne; exact Set.indicator_of_notMem (hdisj k hne) _
        · intro hnot; exact absurd hk0 hnot
      · simp only [hk0, ite_false]
        refine Finset.sum_eq_zero fun k hk => ?_
        have hne : k ≠ k0 := fun h => hk0 (h ▸ hk)
        exact Set.indicator_of_notMem (hdisj k hne) _
    -- Distance bound `|g(x) - g(k0.val / N)| < ε / 4`!
    have hdist : |g x - g ((k0.val : ℝ) / (N : ℝ))| < ε / 4 := by
      have hk0_mem : (k0.val : ℝ) / (N : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
        constructor
        · positivity
        · rw [div_le_one hNpos]; exact_mod_cast (le_of_lt (ZMod.val_lt k0))
      have hx_mem : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx.1, le_of_lt hx.2⟩
      have hd : dist x ((k0.val : ℝ) / (N : ℝ)) < δ := by
        rw [Real.dist_eq, abs_of_nonneg (by linarith)]
        have h1 : x - (k0.val : ℝ) / (N : ℝ) < 1 / (N : ℝ) := by
          have : ((k0.val : ℝ) + 1) / (N : ℝ) - (k0.val : ℝ) / (N : ℝ) = 1 / (N : ℝ) := by ring
          linarith
        exact lt_trans h1 hgrid
      simpa [Real.dist_eq] using hδ x hx_mem ((k0.val : ℝ) / (N : ℝ)) hk0_mem hd
    rw [hhA_eq]
    by_cases hxE : x ∈ E <;> by_cases hk0A : k0 ∈ A
    · simp only [Set.indicator_of_mem hxE, hk0A, ite_true, sub_self, abs_zero]
      have := abs_nonneg (1 - g x); linarith
    · simp only [Set.indicator_of_mem hxE, hk0A, ite_false, sub_zero, abs_one]
      have hgk : g ((k0.val : ℝ) / (N : ℝ)) ≤ 1 / 2 := by
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hk0A; exact hk0A
      have htri : |1 - g ((k0.val : ℝ) / (N : ℝ))| ≤ |1 - g x| + |g x - g ((k0.val : ℝ) / (N : ℝ))| := by
        simpa [sub_add_sub_cancel] using abs_add_le (1 - g x) (g x - g ((k0.val : ℝ) / (N : ℝ)))
      have hge : 1 / 2 ≤ |1 - g ((k0.val : ℝ) / (N : ℝ))| := by
        rw [abs_of_nonneg (by linarith)]; linarith
      linarith
    · simp only [Set.indicator_of_notMem hxE, hk0A, ite_true, zero_sub, abs_neg, abs_one]
      have hgk : 1 / 2 < g ((k0.val : ℝ) / (N : ℝ)) := by
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hk0A; exact hk0A
      have htri : |g ((k0.val : ℝ) / (N : ℝ))| ≤ |g x| + |g x - g ((k0.val : ℝ) / (N : ℝ))| := by
        have := abs_add_le (g x) (g ((k0.val : ℝ) / (N : ℝ)) - g x)
        rw [add_sub_cancel, abs_sub_comm] at this; exact this
      have hge : 1 / 2 < |g ((k0.val : ℝ) / (N : ℝ))| := by
        rw [abs_of_pos (by linarith)]; exact hgk
      linarith
    · simp only [Set.indicator_of_notMem hxE, hk0A, ite_false, sub_self, abs_zero, zero_sub, abs_neg]
      have := abs_nonneg (g x); linarith
  -- Integrate the pointwise bound over `[0, 1)`!
  have hhA_int : IntegrableOn hA (Set.Ico (0 : ℝ) 1) volume := by
    have hterm : ∀ k : ZMod N, IntegrableOn ((Set.Ico ((k.val : ℝ) / (N : ℝ)) (((k.val : ℝ) + 1) / (N : ℝ))).indicator (fun _ => (1 : ℝ)))
        (Set.Ico (0 : ℝ) 1) volume := fun k =>
      ((integrableOn_const (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top :
        volume (Set.Ico ((k.val : ℝ) / (N : ℝ)) (((k.val : ℝ) + 1) / (N : ℝ))) ≠ ⊤)).integrable_indicator measurableSet_Ico).integrableOn
    have hgen : ∀ S : Finset (ZMod N),
        IntegrableOn (fun x => ∑ k ∈ S, (Set.Ico ((k.val : ℝ) / (N : ℝ)) (((k.val : ℝ) + 1) / (N : ℝ))).indicator (fun _ => (1 : ℝ)) x)
          (Set.Ico (0 : ℝ) 1) volume := by
      intro S; classical
      induction S using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        have hfun : (fun x => ∑ k ∈ insert a s, (Set.Ico ((k.val : ℝ) / (N : ℝ)) (((k.val : ℝ) + 1) / (N : ℝ))).indicator (fun _ => (1 : ℝ)) x) =
            fun x => (Set.Ico ((a.val : ℝ) / (N : ℝ)) (((a.val : ℝ) + 1) / (N : ℝ))).indicator (fun _ => (1 : ℝ)) x +
              ∑ k ∈ s, (Set.Ico ((k.val : ℝ) / (N : ℝ)) (((k.val : ℝ) + 1) / (N : ℝ))).indicator (fun _ => (1 : ℝ)) x := by
          funext x; exact Finset.sum_insert ha
        rw [hfun]; exact (hterm a).add ih
    exact hgen A
  have hlhs_int : IntegrableOn (fun x => |E.indicator (fun _ => (1 : ℝ)) x - hA x|) (Set.Ico (0 : ℝ) 1) volume :=
    (hE_int.integrableOn.sub hhA_int).norm
  have hrhs_int : IntegrableOn (fun x => 2 * |E.indicator (fun _ => (1 : ℝ)) x - g x| + ε / 2) (Set.Ico (0 : ℝ) 1) volume := by
    have h2 : IntegrableOn (fun x => |E.indicator (fun _ => (1 : ℝ)) x - g x|) (Set.Ico (0 : ℝ) 1) volume :=
      (hE_int.integrableOn.sub (hg_cont.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self)).norm
    exact (h2.const_mul 2).add (integrableOn_const (by simp [Real.volume_Ico]))
  have hmono : ∫ x in Set.Ico (0 : ℝ) 1, |E.indicator (fun _ => (1 : ℝ)) x - hA x| ≤
      ∫ x in Set.Ico (0 : ℝ) 1, (2 * |E.indicator (fun _ => (1 : ℝ)) x - g x| + ε / 2) :=
    setIntegral_mono_on hlhs_int hrhs_int measurableSet_Ico hpt
  have hrhs_eval : ∫ x in Set.Ico (0 : ℝ) 1, (2 * |E.indicator (fun _ => (1 : ℝ)) x - g x| + ε / 2) ≤ ε := by
    have h2 : IntegrableOn (fun x => |E.indicator (fun _ => (1 : ℝ)) x - g x|) (Set.Ico (0 : ℝ) 1) volume :=
      (hE_int.integrableOn.sub (hg_cont.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self)).norm
    rw [integral_add (h2.const_mul 2) (integrableOn_const (by simp [Real.volume_Ico])),
        integral_const_mul, setIntegral_const, smul_eq_mul, Real.volume_real_Ico_of_le (by norm_num)]
    have hsub_le : ∫ x in Set.Ico (0 : ℝ) 1, |E.indicator (fun _ => (1 : ℝ)) x - g x| ≤
        ∫ x, ‖E.indicator (fun _ => (1 : ℝ)) x - g x‖ ∂volume :=
      setIntegral_le_integral (hE_int.sub hg_int).norm (Filter.Eventually.of_forall fun _ => abs_nonneg _)
    linarith
  exact le_trans hmono hrhs_eval

/-- Exact identification of `discreteArc M k` with a contiguous integer interval `[a_lo, a_hi]` modulo `2 * M`. -/
private lemma discreteArc_eq_Icc_image {M k : ℕ} (hM : 0 < M) (hk0 : 0 < k) (hk : k ≤ 2 * M) :
    discreteArc M k =
      (Finset.Icc (-((k - 1) / 2 : ℤ)) ((k / 2 : ℕ) : ℤ)).image (fun i : ℤ => (i : ZMod (2 * M))) := by
  have : NeZero (2 * M) := ⟨by omega⟩
  have hinj : Set.InjOn (fun i : ℤ => (i : ZMod (2 * M))) (Finset.Icc (-((k - 1) / 2 : ℤ)) ((k / 2 : ℕ) : ℤ)) := by
    intro a ha b hb hab
    dsimp only at hab
    simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb
    have hdvd : ((2 * M : ℕ) : ℤ) ∣ (a - b) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hab, sub_self]
    rcases hdvd with ⟨q, hq⟩
    have hM2 : ((2 * M : ℕ) : ℤ) = 2 * (M : ℤ) := by push_cast; ring
    rw [hM2] at hq
    have hdiff_lt : -(2 * (M : ℤ)) < a - b ∧ a - b < 2 * (M : ℤ) := by omega
    have hq0 : q = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
    rw [hq0, mul_zero] at hq
    omega
  have hcard : ((Finset.Icc (-((k - 1) / 2 : ℤ)) ((k / 2 : ℕ) : ℤ)).image (fun i : ℤ => (i : ZMod (2 * M)))).card = k := by
    rw [Finset.card_image_of_injOn hinj, Int.card_Icc]
    omega
  refine (Finset.eq_of_subset_of_card_le ?_ (by rw [discreteArc_card hM hk, hcard])).symm
  intro x hx
  rw [Finset.mem_image] at hx
  rcases hx with ⟨i, hi, rfl⟩
  rw [Finset.mem_Icc] at hi
  unfold discreteArc
  rw [Finset.mem_image]
  by_cases hi0 : i = 0
  · refine ⟨⟨0, by omega⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hk0, ?_⟩
    simp [arcEnum, hi0]
  · by_cases hipos : 0 < i
    · have hi_nat : 1 ≤ i.toNat := by omega
      have hj_lt : 2 * i.toNat - 1 < k := by omega
      refine ⟨⟨2 * i.toNat - 1, by omega⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hj_lt, ?_⟩
      unfold arcEnum
      have h1 : 2 * i.toNat - 1 ≠ 0 := by omega
      have h2 : (2 * i.toNat - 1) % 2 = 1 := by omega
      have h3 : (2 * i.toNat - 1) / 2 + 1 = i.toNat := by omega
      simp only [h1, h2, h3, ite_false, ite_true]
      have : (i.toNat : ℤ) = i := Int.toNat_of_nonneg (by omega)
      rw [← Int.cast_natCast (R := ZMod (2 * M)) i.toNat, this]
    · have hineg : i < 0 := by omega
      let m : ℕ := (-i).toNat
      have hm_pos : 1 ≤ m := by omega
      have hj_lt : 2 * m < k := by omega
      refine ⟨⟨2 * m, by omega⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hj_lt, ?_⟩
      unfold arcEnum
      have h1 : 2 * m ≠ 0 := by omega
      have h2 : (2 * m) % 2 ≠ 1 := by omega
      have h3 : (2 * m) / 2 = m := by omega
      simp only [h1, h2, h3, ite_false]
      have : (m : ℤ) = -i := Int.toNat_of_nonneg (by omega)
      have : -(m : ℤ) = i := by omega
      rw [← this, Int.cast_neg, Int.cast_natCast]

/-- Periodicity of `x ↦ exp(z cos(2π x))` on `ℝ` with period `1`. -/
private lemma exp_cos_periodic (z : ℝ) : Function.Periodic (fun t => Real.exp (z * Real.cos (2 * Real.pi * t))) 1 := by
  intro t
  dsimp only
  have : 2 * Real.pi * (t + 1) = 2 * Real.pi * t + 2 * Real.pi := by ring
  rw [this, Real.cos_add_two_pi]

private lemma intervalIntegral_finset_sum_cr {ι : Type*} (s : Finset ι) (a b : ℝ) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ x in a..b, (∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert u t hu ih =>
    have ht_int : IntervalIntegrable (fun x => ∑ i ∈ t, f i x) volume a b := by
      have hgen : ∀ s' : Finset ι, (∀ i ∈ s', IntervalIntegrable (f i) volume a b) →
          IntervalIntegrable (fun x => ∑ i ∈ s', f i x) volume a b := by
        intro s' hs'
        induction s' using Finset.induction_on with
        | empty => simp
        | insert v r hv ihr =>
          have hfun : (fun x => ∑ i ∈ insert v r, f i x) = fun x => f v x + ∑ i ∈ r, f i x := by
            funext x; exact Finset.sum_insert hv
          rw [hfun]
          exact (hs' v (Finset.mem_insert_self v r)).add (ihr fun i hi => hs' i (Finset.mem_insert_of_mem hi))
      exact hgen t fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hfun : (fun x => ∑ i ∈ insert u t, f i x) = fun x => f u x + ∑ i ∈ t, f i x := by
      funext x; exact Finset.sum_insert hu
    rw [hfun, intervalIntegral.integral_add (hf u (Finset.mem_insert_self u t)) ht_int,
        Finset.sum_insert hu, ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

private lemma integrableOn_finset_sum_cr {ι : Type*} (s : Finset ι) (E : Set ℝ) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, IntegrableOn (f i) E volume) :
    IntegrableOn (fun x => ∑ i ∈ s, f i x) E volume := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert u t hu ih =>
    have hfun : (fun x => ∑ i ∈ insert u t, f i x) = fun x => f u x + ∑ i ∈ t, f i x := by
      funext x; exact Finset.sum_insert hu
    rw [hfun]
    exact (hf u (Finset.mem_insert_self u t)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma setIntegral_finset_sum_cr {ι : Type*} (s : Finset ι) (E : Set ℝ) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, IntegrableOn (f i) E volume) :
    ∫ x in E, (∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in E, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert u t hu ih =>
    have ht_int := integrableOn_finset_sum_cr t E f fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hfun : (fun x => ∑ i ∈ insert u t, f i x) = fun x => f u x + ∑ i ∈ t, f i x := by
      funext x; exact Finset.sum_insert hu
    rw [hfun, integral_add (hf u (Finset.mem_insert_self u t)) ht_int, Finset.sum_insert hu,
        ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

private lemma discreteArc_riesz_le_psiVM {M kA kB : ℕ} (hM : 0 < M)
    (hkA : kA ≤ 2 * M) (hkB : kB ≤ 2 * M) {z : ℝ} (hz : 0 ≤ z) :
    (1 / ((2 * M : ℕ) : ℝ) ^ 2) * discreteRiesz (2 * M) z (discreteArc M kA) (discreteArc M kB)
      ≤ psiVM z ((kA : ℝ) / (2 * M : ℕ)) ((kB : ℝ) / (2 * M : ℕ))
        + 6 * Real.pi * z * Real.exp z / ((2 * M : ℕ) : ℝ) := by
  have : NeZero (2 * M) := ⟨by omega⟩
  let N : ℕ := 2 * M
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  by_cases hA0 : kA = 0
  · subst hA0
    have hdis : discreteArc M 0 = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro x hx; unfold discreteArc at hx
      rw [Finset.mem_image] at hx; rcases hx with ⟨j, hj, _⟩; simp at hj
    rw [hdis]; unfold discreteRiesz psiVM; simp; positivity
  by_cases hB0 : kB = 0
  · subst hB0
    have hdis : discreteArc M 0 = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro x hx; unfold discreteArc at hx
      rw [Finset.mem_image] at hx; rcases hx with ⟨j, hj, _⟩; simp at hj
    rw [hdis]; unfold discreteRiesz psiVM; simp; positivity
  have hkA0 : 0 < kA := Nat.pos_of_ne_zero hA0
  have hkB0 : 0 < kB := Nat.pos_of_ne_zero hB0
  rw [discreteArc_eq_Icc_image hM hkA0 hkA, discreteArc_eq_Icc_image hM hkB0 hkB]
  let aLo : ℤ := -((kA - 1) / 2 : ℤ)
  let aHi : ℤ := ((kA / 2 : ℕ) : ℤ)
  let bLo : ℤ := -((kB - 1) / 2 : ℤ)
  let bHi : ℤ := ((kB / 2 : ℕ) : ℤ)
  have hinjA : Set.InjOn (fun i : ℤ => (i : ZMod N)) (Finset.Icc aLo aHi) := by
    intro a ha b hb hab
    dsimp only at hab
    simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb
    have hdvd : ((N : ℕ) : ℤ) ∣ (a - b) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hab, sub_self]
    rcases hdvd with ⟨q, hq⟩
    have hN2 : ((N : ℕ) : ℤ) = 2 * (M : ℤ) := by dsimp only [N]; push_cast; ring
    rw [hN2] at hq
    have hdiff_lt : -(2 * (M : ℤ)) < a - b ∧ a - b < 2 * (M : ℤ) := by dsimp only [aLo, aHi] at ha hb; omega
    have hq0 : q = 0 := by by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
    rw [hq0, mul_zero] at hq
    omega
  have hinjB : Set.InjOn (fun i : ℤ => (i : ZMod N)) (Finset.Icc bLo bHi) := by
    intro a ha b hb hab
    dsimp only at hab
    simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb
    have hdvd : ((N : ℕ) : ℤ) ∣ (a - b) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hab, sub_self]
    rcases hdvd with ⟨q, hq⟩
    have hN2 : ((N : ℕ) : ℤ) = 2 * (M : ℤ) := by dsimp only [N]; push_cast; ring
    rw [hN2] at hq
    have hdiff_lt : -(2 * (M : ℤ)) < a - b ∧ a - b < 2 * (M : ℤ) := by dsimp only [bLo, bHi] at ha hb; omega
    have hq0 : q = 0 := by by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
    rw [hq0, mul_zero] at hq
    omega
  -- Express `vmWeight N z (i : ZMod N) (j : ZMod N) = exp(z cos(2π (i - j) / N))`!
  have hvm_int : ∀ i j : ℤ, vmWeight N z (i : ZMod N) (j : ZMod N) =
      Real.exp (z * Real.cos (2 * Real.pi * ((i : ℝ) / (N : ℝ) - (j : ℝ) / (N : ℝ)))) := by
    intro i j
    unfold vmWeight thetaN
    congr 2
    have hi : ∃ qi : ℤ, (((i : ZMod N).val : ℤ)) = i + qi * N := by
      have hdvd : (N : ℤ) ∣ (((i : ZMod N).val : ℤ) - i) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val, sub_self]
      rcases hdvd with ⟨qi, hqi⟩; exact ⟨qi, by linarith⟩
    have hj : ∃ qj : ℤ, (((j : ZMod N).val : ℤ)) = j + qj * N := by
      have hdvd : (N : ℤ) ∣ (((j : ZMod N).val : ℤ) - j) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val, sub_self]
      rcases hdvd with ⟨qj, hqj⟩; exact ⟨qj, by linarith⟩
    rcases hi with ⟨qi, hqi⟩; rcases hj with ⟨qj, hqj⟩
    have hiR : ((i : ZMod N).val : ℝ) = (i : ℝ) + (qi : ℝ) * (N : ℝ) := by exact_mod_cast hqi
    have hjR : ((j : ZMod N).val : ℝ) = (j : ℝ) + (qj : ℝ) * (N : ℝ) := by exact_mod_cast hqj
    have heq : 2 * Real.pi * ((i : ZMod N).val : ℝ) / (N : ℝ) - 2 * Real.pi * ((j : ZMod N).val : ℝ) / (N : ℝ) =
        2 * Real.pi * ((i : ℝ) / (N : ℝ) - (j : ℝ) / (N : ℝ)) + ((qi - qj : ℤ) : ℝ) * (2 * Real.pi) := by
      rw [hiR, hjR]; push_cast; field_simp [ne_of_gt hNpos]; ring
    rw [heq, Real.cos_add_int_mul_two_pi]
  -- Now compare the `(aHi - aLo + 1) × (bHi - bLo + 1)` Riemann sum against `psiVM z (kA/N) (kB/N)`!
  -- Notice `aLo + kA = aHi + 1` and `bLo + kB = bHi + 1`!
  -- Shift `psiVM`: `x = aLo/N + (u + kA/(2N))` where `u ∈ [-kA/(2N), kA/(2N)]`,
  -- i.e. `x ∈ [aLo/N, (aHi+1)/N]` has center `(aLo + aHi + 1)/(2N) ∈ {1/(2N), 1/N}`!
  let δA : ℝ := ((aLo : ℝ) + (kA : ℝ) / 2) / (N : ℝ)
  let δB : ℝ := ((bLo : ℝ) + (kB : ℝ) / 2) / (N : ℝ)
  have hδA_abs : |δA| ≤ 1 / (N : ℝ) := by
    have hnum : |(aLo : ℝ) + (kA : ℝ) / 2| ≤ 1 := by
      have h1 : (2 : ℝ) * (aLo : ℝ) + (kA : ℝ) = 1 ∨ (2 : ℝ) * (aLo : ℝ) + (kA : ℝ) = 2 := by
        have : 2 * aLo + (kA : ℤ) = 1 ∨ 2 * aLo + (kA : ℤ) = 2 := by dsimp only [aLo]; omega
        rcases this with h | h <;> [left; right] <;> exact_mod_cast h
      rcases h1 with h | h <;> rw [abs_le] <;> constructor <;> linarith
    dsimp only [δA]; rw [abs_div, abs_of_pos hNpos]; exact div_le_div_of_nonneg_right hnum (le_of_lt hNpos)
  have hδB_abs : |δB| ≤ 1 / (N : ℝ) := by
    have hnum : |(bLo : ℝ) + (kB : ℝ) / 2| ≤ 1 := by
      have h1 : (2 : ℝ) * (bLo : ℝ) + (kB : ℝ) = 1 ∨ (2 : ℝ) * (bLo : ℝ) + (kB : ℝ) = 2 := by
        have : 2 * bLo + (kB : ℤ) = 1 ∨ 2 * bLo + (kB : ℤ) = 2 := by dsimp only [bLo]; omega
        rcases this with h | h <;> [left; right] <;> exact_mod_cast h
      rcases h1 with h | h <;> rw [abs_le] <;> constructor <;> linarith
    dsimp only [δB]; rw [abs_div, abs_of_pos hNpos]; exact div_le_div_of_nonneg_right hnum (le_of_lt hNpos)
  -- Express `psiVM z (kA/N) (kB/N)` as a double sum over `i ∈ Icc aLo aHi`, `j ∈ Icc bLo bHi` of cell integrals!
  have hpsi_sum :
      psiVM z ((kA : ℝ) / (N : ℝ)) ((kB : ℝ) / (N : ℝ)) =
        ∑ i ∈ Finset.Icc aLo aHi, ∑ j ∈ Finset.Icc bLo bHi,
          ∫ x in ((i : ℝ) / (N : ℝ))..(((i : ℝ) + 1) / (N : ℝ)),
            ∫ y in ((j : ℝ) / (N : ℝ))..(((j : ℝ) + 1) / (N : ℝ)),
              Real.exp (z * Real.cos (2 * Real.pi * ((x - δA) - (y - δB)))) := by
    -- Helper: splitting `∫_{aLo/N}^{(aHi+1)/N} F = ∑_{i ∈ Icc aLo aHi} ∫_{i/N}^{(i+1)/N} F`!
    have hsplit : ∀ (lo : ℤ) (len : ℕ) (F : ℝ → ℝ), Continuous F →
        ∫ t in ((lo : ℝ) / (N : ℝ))..(((lo + len : ℤ) : ℝ) / (N : ℝ)), F t =
          ∑ i ∈ Finset.Icc lo (lo + len - 1), ∫ t in ((i : ℝ) / (N : ℝ))..(((i : ℝ) + 1) / (N : ℝ)), F t := by
      intro lo len F hF
      induction len with
      | zero =>
        simp only [Nat.cast_zero, add_zero, intervalIntegral.integral_same]
        symm; apply Finset.sum_eq_zero; intro i hi; rw [Finset.mem_Icc] at hi; omega
      | succ m ih =>
        have hIcc : Finset.Icc lo (lo + (m + 1 : ℕ) - 1) = insert (lo + m) (Finset.Icc lo (lo + m - 1)) := by
          ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot : (lo + (m : ℤ)) ∉ Finset.Icc lo (lo + m - 1) := by simp
        rw [hIcc, Finset.sum_insert hnot, ← ih]
        have hstep := intervalIntegral.integral_add_adjacent_intervals
          (hF.intervalIntegrable (μ := volume) ((lo : ℝ) / (N : ℝ)) (((lo + m : ℤ) : ℝ) / (N : ℝ)))
          (hF.intervalIntegrable (μ := volume) (((lo + m : ℤ) : ℝ) / (N : ℝ)) (((lo + (m + 1 : ℕ) : ℤ) : ℝ) / (N : ℝ)))
        have heq1 : (((lo + (m + 1 : ℕ) : ℤ) : ℝ) / (N : ℝ)) = ((((lo + (m : ℤ) : ℤ) : ℝ) + 1) / (N : ℝ)) := by
          push_cast; ring
        rw [heq1] at hstep ⊢
        exact hstep.symm.trans (add_comm _ _)
    -- Substitute `x' = x + δA`, `y' = y + δB` in `psiVM`!
    unfold psiVM
    have hA_lo : -( (kA : ℝ) / (N : ℝ)) / 2 + δA = (aLo : ℝ) / (N : ℝ) := by dsimp only [δA]; ring
    have hA_hi : (kA : ℝ) / (N : ℝ) / 2 + δA = ((aLo + kA : ℤ) : ℝ) / (N : ℝ) := by
      dsimp only [δA]; push_cast; ring
    have hB_lo : -( (kB : ℝ) / (N : ℝ)) / 2 + δB = (bLo : ℝ) / (N : ℝ) := by dsimp only [δB]; ring
    have hB_hi : (kB : ℝ) / (N : ℝ) / 2 + δB = ((bLo + kB : ℤ) : ℝ) / (N : ℝ) := by
      dsimp only [δB]; push_cast; ring
    have hinner_shift : ∀ x : ℝ,
        (∫ y in (-((kB : ℝ) / (N : ℝ)) / 2)..((kB : ℝ) / (N : ℝ) / 2),
          Real.exp (z * Real.cos (2 * Real.pi * (x - y)))) =
        ∑ j ∈ Finset.Icc bLo bHi,
          ∫ y in ((j : ℝ) / (N : ℝ))..(((j : ℝ) + 1) / (N : ℝ)),
            Real.exp (z * Real.cos (2 * Real.pi * (x - (y - δB)))) := by
      intro x
      have hs := intervalIntegral.integral_comp_sub_right
        (fun y => Real.exp (z * Real.cos (2 * Real.pi * (x - y)))) δB
        (a := (bLo : ℝ) / (N : ℝ)) (b := ((bLo + kB : ℤ) : ℝ) / (N : ℝ))
      have h1 : (bLo : ℝ) / (N : ℝ) - δB = -((kB : ℝ) / (N : ℝ)) / 2 := by linarith [hB_lo]
      have h2 : ((bLo + kB : ℤ) : ℝ) / (N : ℝ) - δB = (kB : ℝ) / (N : ℝ) / 2 := by linarith [hB_hi]
      rw [h1, h2] at hs
      rw [← hs]
      have hsp := hsplit bLo kB (fun y => Real.exp (z * Real.cos (2 * Real.pi * (x - (y - δB))))) (by fun_prop)
      have hbHi : bLo + (kB : ℤ) - 1 = bHi := by dsimp only [bLo, bHi]; omega
      rwa [hbHi] at hsp
    have houter_shift :
        (∫ x in (-((kA : ℝ) / (N : ℝ)) / 2)..((kA : ℝ) / (N : ℝ) / 2),
          ∫ y in (-((kB : ℝ) / (N : ℝ)) / 2)..((kB : ℝ) / (N : ℝ) / 2),
            Real.exp (z * Real.cos (2 * Real.pi * (x - y)))) =
        ∫ x in ((aLo : ℝ) / (N : ℝ))..(((aLo + kA : ℤ) : ℝ) / (N : ℝ)),
          ∑ j ∈ Finset.Icc bLo bHi,
            ∫ y in ((j : ℝ) / (N : ℝ))..(((j : ℝ) + 1) / (N : ℝ)),
              Real.exp (z * Real.cos (2 * Real.pi * ((x - δA) - (y - δB)))) := by
      simp_rw [hinner_shift]
      have hs := intervalIntegral.integral_comp_sub_right
        (fun x => ∑ j ∈ Finset.Icc bLo bHi,
          ∫ y in ((j : ℝ) / (N : ℝ))..(((j : ℝ) + 1) / (N : ℝ)),
            Real.exp (z * Real.cos (2 * Real.pi * (x - (y - δB))))) δA
        (a := (aLo : ℝ) / (N : ℝ)) (b := ((aLo + kA : ℤ) : ℝ) / (N : ℝ))
      have h1 : (aLo : ℝ) / (N : ℝ) - δA = -((kA : ℝ) / (N : ℝ)) / 2 := by linarith [hA_lo]
      have h2 : ((aLo + kA : ℤ) : ℝ) / (N : ℝ) - δA = (kA : ℝ) / (N : ℝ) / 2 := by linarith [hA_hi]
      rw [h1, h2] at hs
      exact hs.symm
    rw [houter_shift]
    have hcont_sum : Continuous (fun x : ℝ => ∑ j ∈ Finset.Icc bLo bHi,
        ∫ y in ((j : ℝ) / (N : ℝ))..(((j : ℝ) + 1) / (N : ℝ)),
          Real.exp (z * Real.cos (2 * Real.pi * ((x - δA) - (y - δB))))) := by
      have hterm_c : ∀ j : ℤ, Continuous (fun x : ℝ =>
          ∫ y in ((j : ℝ) / (N : ℝ))..(((j : ℝ) + 1) / (N : ℝ)),
            Real.exp (z * Real.cos (2 * Real.pi * ((x - δA) - (y - δB))))) := fun j =>
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by fun_prop) _ _
      let Fj : ℤ → ℝ → ℝ := fun j x =>
        ∫ y in ((j : ℝ) / (N : ℝ))..(((j : ℝ) + 1) / (N : ℝ)),
          Real.exp (z * Real.cos (2 * Real.pi * ((x - δA) - (y - δB))))
      have hgen : ∀ S : Finset ℤ, Continuous (fun x : ℝ => ∑ j ∈ S, Fj j x) := by
        intro S; classical
        induction S using Finset.induction_on with
        | empty => simpa using continuous_const
        | insert a s ha ih =>
          have hfun : (fun x : ℝ => ∑ j ∈ insert a s, Fj j x) = fun x => Fj a x + ∑ j ∈ s, Fj j x := by
            funext x; exact Finset.sum_insert ha
          rw [hfun]; exact (hterm_c a).add ih
      exact hgen (Finset.Icc bLo bHi)
    rw [hsplit aLo kA _ hcont_sum]
    have haHi : aLo + (kA : ℤ) - 1 = aHi := by dsimp only [aLo, aHi]; omega
    rw [haHi]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact intervalIntegral_finset_sum_cr _ _ _ _ fun j _ =>
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by fun_prop) _ _).intervalIntegrable _ _
  -- Rewrite discreteRiesz over `Icc aLo aHi × Icc bLo bHi` and bound cell-by-cell!
  unfold discreteRiesz
  rw [Finset.sum_image hinjA]
  have hdis_rw : ∑ i ∈ Finset.Icc aLo aHi, ∑ y ∈ (Finset.Icc bLo bHi).image (fun j : ℤ => (j : ZMod N)),
        vmWeight N z (i : ZMod N) y =
      ∑ i ∈ Finset.Icc aLo aHi, ∑ j ∈ Finset.Icc bLo bHi,
        Real.exp (z * Real.cos (2 * Real.pi * ((i : ℝ) / (N : ℝ) - (j : ℝ) / (N : ℝ)))) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_image hinjB]
    exact Finset.sum_congr rfl fun j _ => hvm_int i j
  rw [hdis_rw, hpsi_sum, Finset.mul_sum]
  have hcell : ∀ i ∈ Finset.Icc aLo aHi, ∀ j ∈ Finset.Icc bLo bHi,
      (1 / (N : ℝ) ^ 2) * Real.exp (z * Real.cos (2 * Real.pi * ((i : ℝ) / (N : ℝ) - (j : ℝ) / (N : ℝ)))) ≤
        (∫ x in ((i : ℝ) / (N : ℝ))..(((i : ℝ) + 1) / (N : ℝ)),
          ∫ y in ((j : ℝ) / (N : ℝ))..(((j : ℝ) + 1) / (N : ℝ)),
            Real.exp (z * Real.cos (2 * Real.pi * ((x - δA) - (y - δB)))))
        + (1 / (N : ℝ) ^ 2) * (6 * Real.pi * z * Real.exp z / (N : ℝ)) := by
    intro i _ j _
    have hle_i : (i : ℝ) / (N : ℝ) ≤ ((i : ℝ) + 1) / (N : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) (le_of_lt hNpos)
    have hle_j : (j : ℝ) / (N : ℝ) ≤ ((j : ℝ) + 1) / (N : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) (le_of_lt hNpos)
    set val := Real.exp (z * Real.cos (2 * Real.pi * ((i : ℝ) / (N : ℝ) - (j : ℝ) / (N : ℝ))))
    set err := 6 * Real.pi * z * Real.exp z / (N : ℝ)
    have hpt : ∀ x ∈ Set.Icc ((i : ℝ) / (N : ℝ)) (((i : ℝ) + 1) / (N : ℝ)),
        ∀ y ∈ Set.Icc ((j : ℝ) / (N : ℝ)) (((j : ℝ) + 1) / (N : ℝ)),
          val - err ≤ Real.exp (z * Real.cos (2 * Real.pi * ((x - δA) - (y - δB)))) := by
      intro x hx y hy
      have hlip := exp_cos_lipschitz hz ((i : ℝ) / (N : ℝ) - (j : ℝ) / (N : ℝ)) ((x - δA) - (y - δB))
      have hd : |((i : ℝ) / (N : ℝ) - (j : ℝ) / (N : ℝ)) - ((x - δA) - (y - δB))| ≤ 3 / (N : ℝ) := by
        have h1 : |(i : ℝ) / (N : ℝ) - x| ≤ 1 / (N : ℝ) := by
          rw [abs_le]; constructor
          · have : ((i : ℝ) + 1) / (N : ℝ) - (i : ℝ) / (N : ℝ) = 1 / (N : ℝ) := by ring
            linarith [hx.2]
          · linarith [hx.1, show (0 : ℝ) ≤ 1 / (N : ℝ) by positivity]
        have h2 : |y - (j : ℝ) / (N : ℝ)| ≤ 1 / (N : ℝ) := by
          rw [abs_le]; constructor
          · linarith [hy.1, show (0 : ℝ) ≤ 1 / (N : ℝ) by positivity]
          · have : ((j : ℝ) + 1) / (N : ℝ) - (j : ℝ) / (N : ℝ) = 1 / (N : ℝ) := by ring
            linarith [hy.2]
        have h3 : |δA - δB| ≤ 2 / (N : ℝ) := by
          have habs : |δA - δB| ≤ |δA| + |δB| := by simpa using abs_sub_le δA 0 δB
          have h2 : 1 / (N : ℝ) + 1 / (N : ℝ) = 2 / (N : ℝ) := by ring
          linarith [hδA_abs, hδB_abs]
        have h12 : |(x - (i : ℝ) / (N : ℝ)) - (y - (j : ℝ) / (N : ℝ))| ≤ 1 / (N : ℝ) := by
          have hx1 : 0 ≤ x - (i : ℝ) / (N : ℝ) := by linarith [hx.1]
          have hx2 : x - (i : ℝ) / (N : ℝ) ≤ 1 / (N : ℝ) := by
            have : ((i : ℝ) + 1) / (N : ℝ) - (i : ℝ) / (N : ℝ) = 1 / (N : ℝ) := by ring
            linarith [hx.2]
          have hy1 : 0 ≤ y - (j : ℝ) / (N : ℝ) := by linarith [hy.1]
          have hy2 : y - (j : ℝ) / (N : ℝ) ≤ 1 / (N : ℝ) := by
            have : ((j : ℝ) + 1) / (N : ℝ) - (j : ℝ) / (N : ℝ) = 1 / (N : ℝ) := by ring
            linarith [hy.2]
          rw [abs_le]; constructor <;> linarith
        have hrew : ((i : ℝ) / (N : ℝ) - (j : ℝ) / (N : ℝ)) - ((x - δA) - (y - δB)) =
            (δA - δB) - ((x - (i : ℝ) / (N : ℝ)) - (y - (j : ℝ) / (N : ℝ))) := by ring
        rw [hrew]
        have habs : |(δA - δB) - ((x - (i : ℝ) / (N : ℝ)) - (y - (j : ℝ) / (N : ℝ)))| ≤
            |δA - δB| + |(x - (i : ℝ) / (N : ℝ)) - (y - (j : ℝ) / (N : ℝ))| := by
          have h := abs_sub_le (δA - δB) 0 ((x - (i : ℝ) / (N : ℝ)) - (y - (j : ℝ) / (N : ℝ)))
          rwa [sub_zero, zero_sub, abs_neg] at h
        have h3eq : 2 / (N : ℝ) + 1 / (N : ℝ) = 3 / (N : ℝ) := by ring
        linarith
      have hlip2 : |val - Real.exp (z * Real.cos (2 * Real.pi * ((x - δA) - (y - δB))))| ≤ err := by
        calc |val - Real.exp (z * Real.cos (2 * Real.pi * ((x - δA) - (y - δB))))|
            ≤ 2 * Real.pi * z * Real.exp z * |((i : ℝ) / (N : ℝ) - (j : ℝ) / (N : ℝ)) - ((x - δA) - (y - δB))| := hlip
          _ ≤ 2 * Real.pi * z * Real.exp z * (3 / (N : ℝ)) :=
              mul_le_mul_of_nonneg_left hd (by positivity)
          _ = err := by dsimp only [err]; ring
      linarith [(abs_le.mp hlip2).2]
    have hinner : ∀ x ∈ Set.Icc ((i : ℝ) / (N : ℝ)) (((i : ℝ) + 1) / (N : ℝ)),
        (1 / (N : ℝ)) * (val - err) ≤
          ∫ y in ((j : ℝ) / (N : ℝ))..(((j : ℝ) + 1) / (N : ℝ)),
            Real.exp (z * Real.cos (2 * Real.pi * ((x - δA) - (y - δB)))) := by
      intro x hx
      have hm := intervalIntegral.integral_mono_on hle_j intervalIntegrable_const
        ((by fun_prop : Continuous _).intervalIntegrable _ _) (hpt x hx)
      rw [intervalIntegral.integral_const, smul_eq_mul] at hm
      have hlen : ((j : ℝ) + 1) / (N : ℝ) - (j : ℝ) / (N : ℝ) = 1 / (N : ℝ) := by ring
      rwa [hlen] at hm
    have houter := intervalIntegral.integral_mono_on hle_i intervalIntegrable_const
      ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by fun_prop) _ _).intervalIntegrable _ _) hinner
    rw [intervalIntegral.integral_const, smul_eq_mul] at houter
    have hlen : ((i : ℝ) + 1) / (N : ℝ) - (i : ℝ) / (N : ℝ) = 1 / (N : ℝ) := by ring
    rw [hlen] at houter
    have : (1 / (N : ℝ)) * ((1 / (N : ℝ)) * (val - err)) =
        (1 / (N : ℝ) ^ 2) * val - (1 / (N : ℝ) ^ 2) * err := by ring
    linarith
  have hsum_le :
      ∑ i ∈ Finset.Icc aLo aHi, (1 / (N : ℝ) ^ 2) * ∑ j ∈ Finset.Icc bLo bHi,
        Real.exp (z * Real.cos (2 * Real.pi * ((i : ℝ) / (N : ℝ) - (j : ℝ) / (N : ℝ)))) ≤
      ∑ i ∈ Finset.Icc aLo aHi, ∑ j ∈ Finset.Icc bLo bHi,
        ((∫ x in ((i : ℝ) / (N : ℝ))..(((i : ℝ) + 1) / (N : ℝ)),
            ∫ y in ((j : ℝ) / (N : ℝ))..(((j : ℝ) + 1) / (N : ℝ)),
              Real.exp (z * Real.cos (2 * Real.pi * ((x - δA) - (y - δB)))))
          + (1 / (N : ℝ) ^ 2) * (6 * Real.pi * z * Real.exp z / (N : ℝ))) := by
    refine Finset.sum_le_sum fun i hi => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j hj => hcell i hi j hj
  have hcard_prod : ((Finset.Icc aLo aHi).card : ℝ) * ((Finset.Icc bLo bHi).card : ℝ) ≤ (N : ℝ) ^ 2 := by
    have hcA : (Finset.Icc aLo aHi).card = kA := by
      rw [Int.card_Icc]; dsimp only [aLo, aHi]; omega
    have hcB : (Finset.Icc bLo bHi).card = kB := by
      rw [Int.card_Icc]; dsimp only [bLo, bHi]; omega
    rw [hcA, hcB]
    have h1 : (kA : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hkA
    have h2 : (kB : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hkB
    nlinarith
  have herr_sum : ∑ i ∈ Finset.Icc aLo aHi, ∑ j ∈ Finset.Icc bLo bHi,
      (1 / (N : ℝ) ^ 2) * (6 * Real.pi * z * Real.exp z / (N : ℝ)) ≤
      6 * Real.pi * z * Real.exp z / (N : ℝ) := by
    simp only [Finset.sum_const, nsmul_eq_mul]
    have hrew : ((Finset.Icc aLo aHi).card : ℝ) * (((Finset.Icc bLo bHi).card : ℝ) *
        ((1 / (N : ℝ) ^ 2) * (6 * Real.pi * z * Real.exp z / (N : ℝ)))) =
        (((Finset.Icc aLo aHi).card : ℝ) * ((Finset.Icc bLo bHi).card : ℝ) / (N : ℝ) ^ 2) *
          (6 * Real.pi * z * Real.exp z / (N : ℝ)) := by ring
    rw [hrew]
    have hle1 : ((Finset.Icc aLo aHi).card : ℝ) * ((Finset.Icc bLo bHi).card : ℝ) / (N : ℝ) ^ 2 ≤ 1 :=
      (div_le_one (by positivity)).mpr hcard_prod
    exact mul_le_of_le_one_left (by positivity) hle1
  simp_rw [Finset.sum_add_distrib] at hsum_le
  linarith

/-- Lipschitz continuity of `psiVM z a b` in `(a, b) ∈ [0, 1]^2` for `z ≥ 0`. -/
private lemma psiVM_lipschitz_ab {z : ℝ} (hz : 0 ≤ z) {a1 a2 b1 b2 : ℝ}
    (ha1 : 0 ≤ a1) (ha1' : a1 ≤ 1) (ha2 : 0 ≤ a2) (_ha2' : a2 ≤ 1)
    (hb1 : 0 ≤ b1) (_hb1' : b1 ≤ 1) (hb2 : 0 ≤ b2) (hb2' : b2 ≤ 1) :
    |psiVM z a1 b1 - psiVM z a2 b2| ≤ Real.exp z * (|a1 - a2| + |b1 - b2|) := by
  have hK_le : ∀ x y : ℝ, |Real.exp (z * Real.cos (2 * Real.pi * (x - y)))| ≤ Real.exp z := fun x y => by
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (by nlinarith [Real.cos_le_one (2 * Real.pi * (x - y))])
  -- First compare `psiVM z a1 b1 - psiVM z a1 b2`, then `psiVM z a1 b2 - psiVM z a2 b2`!
  have h1d : ∀ (u v : ℝ) (f : ℝ → ℝ), Continuous f → (∀ t, |f t| ≤ Real.exp z) → 0 ≤ u → 0 ≤ v →
      |(∫ t in (-u / 2)..(u / 2), f t) - (∫ t in (-v / 2)..(v / 2), f t)| ≤ Real.exp z * |u - v| := by
    intro u v f hf hfb hu hv
    have hsplit : (∫ t in (-u / 2)..(u / 2), f t) - (∫ t in (-v / 2)..(v / 2), f t) =
        (∫ t in (v / 2)..(u / 2), f t) + (∫ t in (-u / 2)..(-v / 2), f t) := by
      have ha := intervalIntegral.integral_add_adjacent_intervals
        (hf.intervalIntegrable (μ := volume) (-u / 2) (-v / 2))
        (hf.intervalIntegrable (μ := volume) (-v / 2) (v / 2))
      have hb := intervalIntegral.integral_add_adjacent_intervals
        (hf.intervalIntegrable (μ := volume) (-u / 2) (v / 2))
        (hf.intervalIntegrable (μ := volume) (v / 2) (u / 2))
      linarith
    rw [hsplit]
    have hr1 : |∫ t in (v / 2)..(u / 2), f t| ≤ Real.exp z * |u / 2 - v / 2| := by
      rw [← Real.norm_eq_abs]
      exact intervalIntegral.norm_integral_le_of_norm_le_const fun t _ => by
        rw [Real.norm_eq_abs]; exact hfb t
    have hr2 : |∫ t in (-u / 2)..(-v / 2), f t| ≤ Real.exp z * |-v / 2 - (-u / 2)| := by
      rw [← Real.norm_eq_abs]
      exact intervalIntegral.norm_integral_le_of_norm_le_const fun t _ => by
        rw [Real.norm_eq_abs]; exact hfb t
    have habs1 : |u / 2 - v / 2| = |u - v| / 2 := by
      rw [show u / 2 - v / 2 = (u - v) / 2 by ring, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have habs2 : |-v / 2 - (-u / 2)| = |u - v| / 2 := by
      rw [show -v / 2 - (-u / 2) = (u - v) / 2 by ring, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [habs1] at hr1; rw [habs2] at hr2
    have htri := abs_add_le (∫ t in (v / 2)..(u / 2), f t) (∫ t in (-u / 2)..(-v / 2), f t)
    linarith
  have hstep1 : |psiVM z a1 b1 - psiVM z a1 b2| ≤ Real.exp z * |b1 - b2| := by
    unfold psiVM
    have hc1 : Continuous (fun x => ∫ y in (-b1 / 2)..(b1 / 2), Real.exp (z * Real.cos (2 * Real.pi * (x - y)))) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by fun_prop) _ _
    have hc2 : Continuous (fun x => ∫ y in (-b2 / 2)..(b2 / 2), Real.exp (z * Real.cos (2 * Real.pi * (x - y)))) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by fun_prop) _ _
    rw [← intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (C := Real.exp z * |b1 - b2|)
      (a := -a1 / 2) (b := a1 / 2) fun x _ => by
        rw [Real.norm_eq_abs]
        exact h1d b1 b2 (fun y => Real.exp (z * Real.cos (2 * Real.pi * (x - y))))
          (by fun_prop) (fun y => hK_le x y) hb1 hb2
    rw [Real.norm_eq_abs, show a1 / 2 - (-a1 / 2) = a1 by ring, abs_of_nonneg ha1] at hle
    exact le_trans hle (mul_le_of_le_one_right (by positivity) ha1')
  have hstep2 : |psiVM z a1 b2 - psiVM z a2 b2| ≤ Real.exp z * |a1 - a2| := by
    unfold psiVM
    have hc2 : Continuous (fun x => ∫ y in (-b2 / 2)..(b2 / 2), Real.exp (z * Real.cos (2 * Real.pi * (x - y)))) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by fun_prop) _ _
    have hfb : ∀ x, |∫ y in (-b2 / 2)..(b2 / 2), Real.exp (z * Real.cos (2 * Real.pi * (x - y)))| ≤ Real.exp z := by
      intro x
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (C := Real.exp z) (a := -b2 / 2) (b := b2 / 2)
        fun y _ => by rw [Real.norm_eq_abs]; exact hK_le x y
      rw [Real.norm_eq_abs, show b2 / 2 - (-b2 / 2) = b2 by ring, abs_of_nonneg hb2] at h
      exact le_trans h (mul_le_of_le_one_right (le_of_lt (Real.exp_pos z)) hb2')
    exact h1d a1 a2 _ hc2 hfb ha1 ha2
  have htri : |psiVM z a1 b1 - psiVM z a2 b2| ≤ |psiVM z a1 b1 - psiVM z a1 b2| + |psiVM z a1 b2 - psiVM z a2 b2| := by
    simpa [sub_add_sub_cancel] using abs_add_le (psiVM z a1 b1 - psiVM z a1 b2) (psiVM z a1 b2 - psiVM z a2 b2)
  linarith

/-- **Continuum Positive-`z` Circular Riesz–Baernstein Inequality on `[0, 1)`**:
For every `z ≥ 0` and measurable subsets `E, F ⊆ [0, 1)`,
`∫ x in [0, 1), ∫ y in [0, 1), 1_E(x) 1_F(y) exp(z cos(2π(x - y))) ≤ psiVM z (vol E) (vol F)`. -/
theorem circular_riesz_baernstein_pos {z : ℝ} (hz : 0 ≤ z)
    {E F : Set ℝ} (hE_meas : MeasurableSet E) (hF_meas : MeasurableSet F)
    (hE_sub : E ⊆ Set.Ico 0 1) (hF_sub : F ⊆ Set.Ico 0 1) :
    ∫ x in Set.Ico (0 : ℝ) 1, ∫ y in Set.Ico (0 : ℝ) 1,
      E.indicator (fun _ => (1 : ℝ)) x * F.indicator (fun _ => (1 : ℝ)) y *
        Real.exp (z * Real.cos (2 * Real.pi * (x - y)))
      ≤ psiVM z (volume.real E) (volume.real F) := by
  -- Prove LHS ≤ RHS + η for every `η > 0`!
  refine le_of_forall_pos_le_add fun η hη => ?_
  let K : ℝ → ℝ → ℝ := fun x y => Real.exp (z * Real.cos (2 * Real.pi * (x - y)))
  have hK_pos : ∀ x y, 0 < K x y := fun x y => Real.exp_pos _
  have hK_le : ∀ x y, K x y ≤ Real.exp z := fun x y =>
    Real.exp_le_exp.mpr (by nlinarith [Real.cos_le_one (2 * Real.pi * (x - y))])
  -- Choose `ε > 0` small enough that `(4 * exp z) * ε ≤ η / 2`!
  let ε : ℝ := η / (8 * Real.exp z + 1)
  have hε : 0 < ε := by positivity
  obtain ⟨δE, hδE_pos, hgridE⟩ := exists_grid_approx hE_meas hE_sub hε
  obtain ⟨δF, hδF_pos, hgridF⟩ := exists_grid_approx hF_meas hF_sub hε
  -- Choose `M : ℕ` large enough that `1 / (2M) < min(δE, δF)` AND `8π z e^z / (2M) ≤ η / 2`!
  obtain ⟨M, hM_gt⟩ := exists_nat_gt (max (max (1 / δE) (1 / δF)) (16 * Real.pi * z * Real.exp z / η) + 1)
  have hM : 0 < M := by
    by_contra h0; push Not at h0
    have hM0 : M = 0 := by omega
    subst hM0
    have : (0 : ℝ) < max (max (1 / δE) (1 / δF)) (16 * Real.pi * z * Real.exp z / η) + 1 := by positivity
    simp only [Nat.cast_zero] at hM_gt; linarith
  have : NeZero (2 * M) := ⟨by omega⟩
  let N : ℕ := 2 * M
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hgrid_ltE : 1 / (N : ℝ) < δE := by
    rw [div_lt_iff₀ hNpos]
    have h1 : 1 / δE < (M : ℝ) := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (by linarith))) hM_gt
    have h2 : 1 < (M : ℝ) * δE := (div_lt_iff₀ hδE_pos).mp h1
    have hN_eq : (N : ℝ) = 2 * (M : ℝ) := by dsimp only [N]; push_cast; ring
    rw [hN_eq]; nlinarith
  have hgrid_ltF : 1 / (N : ℝ) < δF := by
    rw [div_lt_iff₀ hNpos]
    have h1 : 1 / δF < (M : ℝ) := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (by linarith))) hM_gt
    have h2 : 1 < (M : ℝ) * δF := (div_lt_iff₀ hδF_pos).mp h1
    have hN_eq : (N : ℝ) = 2 * (M : ℝ) := by dsimp only [N]; push_cast; ring
    rw [hN_eq]; nlinarith
  obtain ⟨A, hA_err⟩ := hgridE M hM hgrid_ltE
  obtain ⟨B, hB_err⟩ := hgridF M hM hgrid_ltF
  let hA : ℝ → ℝ := fun x =>
    ∑ k ∈ A, (Set.Ico ((k.val : ℝ) / (N : ℝ)) (((k.val : ℝ) + 1) / (N : ℝ))).indicator (fun _ => (1 : ℝ)) x
  let hB : ℝ → ℝ := fun y =>
    ∑ l ∈ B, (Set.Ico ((l.val : ℝ) / (N : ℝ)) (((l.val : ℝ) + 1) / (N : ℝ))).indicator (fun _ => (1 : ℝ)) y
  -- Helper: `hA` and `hB` take values in `[0, 1]` and integrate to `A.card / N` and `B.card / N`!
  have hcell_sub : ∀ k : ZMod N, Set.Ico ((k.val : ℝ) / (N : ℝ)) (((k.val : ℝ) + 1) / (N : ℝ)) ⊆ Set.Ico 0 1 := by
    intro k x hx
    refine ⟨le_trans (by positivity) hx.1, lt_of_lt_of_le hx.2 ?_⟩
    rw [div_le_one hNpos]
    have : k.val + 1 ≤ N := ZMod.val_lt k
    exact_mod_cast this
  have hcell_disj : ∀ k1 k2 : ZMod N, k1 ≠ k2 →
      Disjoint (Set.Ico ((k1.val : ℝ) / (N : ℝ)) (((k1.val : ℝ) + 1) / (N : ℝ)))
               (Set.Ico ((k2.val : ℝ) / (N : ℝ)) (((k2.val : ℝ) + 1) / (N : ℝ))) := by
    intro k1 k2 hne
    rw [Set.disjoint_left]
    intro x h1 h2
    have hval_ne : k1.val ≠ k2.val := fun h => hne (by
      rw [← ZMod.natCast_zmod_val k1, ← ZMod.natCast_zmod_val k2, h])
    rcases lt_or_gt_of_ne hval_ne with hlt | hgt
    · have : ((k1.val : ℝ) + 1) / (N : ℝ) ≤ (k2.val : ℝ) / (N : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hlt) (le_of_lt hNpos)
      linarith [h1.2, h2.1]
    · have : ((k2.val : ℝ) + 1) / (N : ℝ) ≤ (k1.val : ℝ) / (N : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hgt) (le_of_lt hNpos)
      linarith [h2.2, h1.1]
  have hAB_bounds : ∀ (S : Finset (ZMod N)) (x : ℝ),
      0 ≤ (∑ k ∈ S, (Set.Ico ((k.val : ℝ) / (N : ℝ)) (((k.val : ℝ) + 1) / (N : ℝ))).indicator (fun _ => (1 : ℝ)) x) ∧
      (∑ k ∈ S, (Set.Ico ((k.val : ℝ) / (N : ℝ)) (((k.val : ℝ) + 1) / (N : ℝ))).indicator (fun _ => (1 : ℝ)) x) ≤ 1 := by
    intro S x
    constructor
    · exact Finset.sum_nonneg fun k _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _
    · by_cases hex : ∃ k0 ∈ S, x ∈ Set.Ico ((k0.val : ℝ) / (N : ℝ)) (((k0.val : ℝ) + 1) / (N : ℝ))
      · rcases hex with ⟨k0, hk0, hx0⟩
        rw [Finset.sum_eq_single k0]
        · rw [Set.indicator_of_mem hx0]
        · intro k _ hne; exact Set.indicator_of_notMem (Set.disjoint_left.mp (hcell_disj k0 k hne.symm) hx0) _
        · intro hnot; exact absurd hk0 hnot
      · push Not at hex
        have h0 : ∑ k ∈ S, (Set.Ico ((k.val : ℝ) / (N : ℝ)) (((k.val : ℝ) + 1) / (N : ℝ))).indicator (fun _ => (1 : ℝ)) x = 0 :=
          Finset.sum_eq_zero fun k hk => Set.indicator_of_notMem (hex k hk) _
        linarith
  have hcell_int : ∀ S : Finset (ZMod N),
      ∫ x in Set.Ico (0 : ℝ) 1,
        (∑ k ∈ S, (Set.Ico ((k.val : ℝ) / (N : ℝ)) (((k.val : ℝ) + 1) / (N : ℝ))).indicator (fun _ => (1 : ℝ)) x) =
      (S.card : ℝ) / (N : ℝ) := by
    intro S
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      have ht : ∀ k : ZMod N, IntegrableOn ((Set.Ico ((k.val : ℝ) / (N : ℝ)) (((k.val : ℝ) + 1) / (N : ℝ))).indicator (fun _ => (1 : ℝ)))
          (Set.Ico (0 : ℝ) 1) volume := fun k =>
        ((integrableOn_const (by simp [Real.volume_Ico] : volume (Set.Ico ((k.val : ℝ) / (N : ℝ)) (((k.val : ℝ) + 1) / (N : ℝ))) ≠ ⊤)).integrable_indicator measurableSet_Ico).integrableOn
      have hs_int : IntegrableOn (fun x => ∑ k ∈ s, (Set.Ico ((k.val : ℝ) / (N : ℝ)) (((k.val : ℝ) + 1) / (N : ℝ))).indicator (fun _ => (1 : ℝ)) x)
          (Set.Ico (0 : ℝ) 1) volume := by
        clear ih ha a
        induction s using Finset.induction_on with
        | empty => simp
        | insert b t hb iht =>
          have hfun : (fun x => ∑ k ∈ insert b t, (Set.Ico ((k.val : ℝ) / (N : ℝ)) (((k.val : ℝ) + 1) / (N : ℝ))).indicator (fun _ => (1 : ℝ)) x) =
              fun x => (Set.Ico ((b.val : ℝ) / (N : ℝ)) (((b.val : ℝ) + 1) / (N : ℝ))).indicator (fun _ => (1 : ℝ)) x +
                ∑ k ∈ t, (Set.Ico ((k.val : ℝ) / (N : ℝ)) (((k.val : ℝ) + 1) / (N : ℝ))).indicator (fun _ => (1 : ℝ)) x := by
            funext x; exact Finset.sum_insert hb
          rw [hfun]; exact (ht b).add iht
      have hfun : (fun x => ∑ k ∈ insert a s, (Set.Ico ((k.val : ℝ) / (N : ℝ)) (((k.val : ℝ) + 1) / (N : ℝ))).indicator (fun _ => (1 : ℝ)) x) =
          fun x => (Set.Ico ((a.val : ℝ) / (N : ℝ)) (((a.val : ℝ) + 1) / (N : ℝ))).indicator (fun _ => (1 : ℝ)) x +
            ∑ k ∈ s, (Set.Ico ((k.val : ℝ) / (N : ℝ)) (((k.val : ℝ) + 1) / (N : ℝ))).indicator (fun _ => (1 : ℝ)) x := by
        funext x; exact Finset.sum_insert ha
      rw [hfun, integral_add (ht a) hs_int, ih, setIntegral_indicator measurableSet_Ico,
          Set.inter_eq_right.mpr (hcell_sub a), setIntegral_const, smul_eq_mul, mul_one,
          Real.volume_real_Ico_of_le (div_le_div_of_nonneg_right (by linarith) (le_of_lt hNpos)),
          Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
      ring
  -- Step 1: Measure discrepancy `|vol E - A.card / N| ≤ ε` and `|vol F - B.card / N| ≤ ε`!
  have hE_vol : ∫ x in Set.Ico (0 : ℝ) 1, E.indicator (fun _ => (1 : ℝ)) x = volume.real E := by
    rw [setIntegral_indicator hE_meas, Set.inter_eq_right.mpr hE_sub, setIntegral_const, smul_eq_mul, mul_one]
  have hF_vol : ∫ y in Set.Ico (0 : ℝ) 1, F.indicator (fun _ => (1 : ℝ)) y = volume.real F := by
    rw [setIntegral_indicator hF_meas, Set.inter_eq_right.mpr hF_sub, setIntegral_const, smul_eq_mul, mul_one]
  have hE_intOn : IntegrableOn (E.indicator (fun _ => (1 : ℝ))) (Set.Ico 0 1) volume :=
    ((integrableOn_const (lt_of_le_of_lt (measure_mono hE_sub) (by simp [Real.volume_Ico])).ne).integrable_indicator hE_meas).integrableOn
  have hF_intOn : IntegrableOn (F.indicator (fun _ => (1 : ℝ))) (Set.Ico 0 1) volume :=
    ((integrableOn_const (lt_of_le_of_lt (measure_mono hF_sub) (by simp [Real.volume_Ico])).ne).integrable_indicator hF_meas).integrableOn
  have hAB_intOn : ∀ S : Finset (ZMod N),
      IntegrableOn (fun x => ∑ k ∈ S, (Set.Ico ((k.val : ℝ) / (N : ℝ)) (((k.val : ℝ) + 1) / (N : ℝ))).indicator (fun _ => (1 : ℝ)) x)
        (Set.Ico 0 1) volume := by
    intro S; classical
    induction S using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      have hfun : (fun x => ∑ k ∈ insert a s, (Set.Ico ((k.val : ℝ) / (N : ℝ)) (((k.val : ℝ) + 1) / (N : ℝ))).indicator (fun _ => (1 : ℝ)) x) =
          fun x => (Set.Ico ((a.val : ℝ) / (N : ℝ)) (((a.val : ℝ) + 1) / (N : ℝ))).indicator (fun _ => (1 : ℝ)) x +
            ∑ k ∈ s, (Set.Ico ((k.val : ℝ) / (N : ℝ)) (((k.val : ℝ) + 1) / (N : ℝ))).indicator (fun _ => (1 : ℝ)) x := by
        funext x; exact Finset.sum_insert ha
      rw [hfun]
      exact (((integrableOn_const (by simp [Real.volume_Ico] : volume (Set.Ico ((a.val : ℝ) / (N : ℝ)) (((a.val : ℝ) + 1) / (N : ℝ))) ≠ ⊤)).integrable_indicator measurableSet_Ico).integrableOn).add ih
  have hvol_A : |volume.real E - (A.card : ℝ) / (N : ℝ)| ≤ ε := by
    rw [← hE_vol, ← hcell_int A, ← integral_sub hE_intOn (hAB_intOn A)]
    exact le_trans (abs_integral_le_integral_abs) hA_err
  have hvol_B : |volume.real F - (B.card : ℝ) / (N : ℝ)| ≤ ε := by
    rw [← hF_vol, ← hcell_int B, ← integral_sub hF_intOn (hAB_intOn B)]
    exact le_trans (abs_integral_le_integral_abs) hB_err
  -- Step 2: Compare `∬ 1_E 1_F K` with `∬ hA hB K` (diff ≤ 2 e^z ε)!
  have hstep_AB :
      (∫ x in Set.Ico (0 : ℝ) 1, ∫ y in Set.Ico (0 : ℝ) 1,
        E.indicator (fun _ => (1 : ℝ)) x * F.indicator (fun _ => (1 : ℝ)) y * K x y) ≤
      (∫ x in Set.Ico (0 : ℝ) 1, ∫ y in Set.Ico (0 : ℝ) 1, hA x * hB y * K x y)
      + 2 * Real.exp z * ε := by
    have hpt_xy : ∀ x ∈ Set.Ico (0 : ℝ) 1, ∀ y ∈ Set.Ico (0 : ℝ) 1,
        E.indicator (fun _ => (1 : ℝ)) x * F.indicator (fun _ => (1 : ℝ)) y * K x y ≤
          hA x * hB y * K x y + Real.exp z * (|E.indicator (fun _ => (1 : ℝ)) x - hA x| + |F.indicator (fun _ => (1 : ℝ)) y - hB y|) := by
      intro x _ y _
      set e := E.indicator (fun _ => (1 : ℝ)) x
      set f := F.indicator (fun _ => (1 : ℝ)) y
      have he0 : 0 ≤ e := Set.indicator_nonneg (fun _ _ => zero_le_one) _
      have he1 : e ≤ 1 := by dsimp only [e]; by_cases h : x ∈ E <;> simp [h]
      have hf0 : 0 ≤ f := Set.indicator_nonneg (fun _ _ => zero_le_one) _
      have hf1 : f ≤ 1 := by dsimp only [f]; by_cases h : y ∈ F <;> simp [h]
      have ha0 := (hAB_bounds A x).1; have ha1 := (hAB_bounds A x).2
      have hb0 := (hAB_bounds B y).1; have hb1 := (hAB_bounds B y).2
      have hdiff : e * f - hA x * hB y ≤ |e - hA x| + |f - hB y| := by
        have h1 : e * f - hA x * hB y = (e - hA x) * f + hA x * (f - hB y) := by ring
        have h2 : (e - hA x) * f ≤ |e - hA x| := by
          calc (e - hA x) * f ≤ |e - hA x| * f := mul_le_mul_of_nonneg_right (le_abs_self _) hf0
            _ ≤ |e - hA x| * 1 := mul_le_mul_of_nonneg_left hf1 (abs_nonneg _)
            _ = |e - hA x| := mul_one _
        have h3 : hA x * (f - hB y) ≤ |f - hB y| := by
          calc hA x * (f - hB y) ≤ hA x * |f - hB y| := mul_le_mul_of_nonneg_left (le_abs_self _) ha0
            _ ≤ 1 * |f - hB y| := mul_le_mul_of_nonneg_right ha1 (abs_nonneg _)
            _ = |f - hB y| := one_mul _
        linarith
      have hK_nn : 0 ≤ K x y := le_of_lt (hK_pos x y)
      have hK1 : (e * f - hA x * hB y) * K x y ≤ (|e - hA x| + |f - hB y|) * Real.exp z := by
        calc (e * f - hA x * hB y) * K x y
            ≤ (|e - hA x| + |f - hB y|) * K x y := mul_le_mul_of_nonneg_right hdiff hK_nn
          _ ≤ (|e - hA x| + |f - hB y|) * Real.exp z :=
              mul_le_mul_of_nonneg_left (hK_le x y) (by positivity)
      linarith
    have hK_cont : Continuous (fun p : ℝ × ℝ => K p.1 p.2) := by unfold K; fun_prop
    have hfinIco : IsFiniteMeasure (volume.restrict (Set.Ico (0 : ℝ) 1)) :=
      ⟨by simp [Real.volume_Ico]⟩
    have hμ_int : ∀ (u v : ℝ → ℝ), IntegrableOn u (Set.Ico 0 1) volume → IntegrableOn v (Set.Ico 0 1) volume →
        (∀ x, |u x| ≤ 1) → (∀ y, |v y| ≤ 1) →
        Integrable (fun p : ℝ × ℝ => u p.1 * v p.2 * K p.1 p.2)
          ((volume.restrict (Set.Ico (0 : ℝ) 1)).prod (volume.restrict (Set.Ico (0 : ℝ) 1))) := by
      intro u v hu hv hub hvb
      refine (integrable_const (Real.exp z)).mono' ?_ ?_
      · exact ((hu.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
          (hv.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)).mul
          hK_cont.aestronglyMeasurable
      · filter_upwards with p
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (hK_pos p.1 p.2)]
        have h1 : |u p.1| * |v p.2| ≤ 1 := by nlinarith [hub p.1, hvb p.2, abs_nonneg (u p.1), abs_nonneg (v p.2)]
        exact le_trans (mul_le_of_le_one_left (le_of_lt (hK_pos p.1 p.2)) h1) (hK_le p.1 p.2)
    have hEF_prod := hμ_int (E.indicator (fun _ => (1 : ℝ))) (F.indicator (fun _ => (1 : ℝ))) hE_intOn hF_intOn
      (fun x => by by_cases h : x ∈ E <;> simp [h]) (fun y => by by_cases h : y ∈ F <;> simp [h])
    have hAB_prod := hμ_int hA hB (hAB_intOn A) (hAB_intOn B)
      (fun x => by rw [abs_of_nonneg (hAB_bounds A x).1]; exact (hAB_bounds A x).2)
      (fun y => by rw [abs_of_nonneg (hAB_bounds B y).1]; exact (hAB_bounds B y).2)
    have hE_diff : IntegrableOn (fun x => |E.indicator (fun _ => (1 : ℝ)) x - hA x|) (Set.Ico (0 : ℝ) 1) volume :=
      (hE_intOn.sub (hAB_intOn A)).norm
    have hF_diff : IntegrableOn (fun y => |F.indicator (fun _ => (1 : ℝ)) y - hB y|) (Set.Ico (0 : ℝ) 1) volume :=
      (hF_intOn.sub (hAB_intOn B)).norm
    have herr_sum_prod : Integrable (fun p : ℝ × ℝ =>
        |E.indicator (fun _ => (1 : ℝ)) p.1 - hA p.1| + |F.indicator (fun _ => (1 : ℝ)) p.2 - hB p.2|)
        ((volume.restrict (Set.Ico (0 : ℝ) 1)).prod (volume.restrict (Set.Ico (0 : ℝ) 1))) := by
      have h1 : Integrable (fun p : ℝ × ℝ => |E.indicator (fun _ => (1 : ℝ)) p.1 - hA p.1|)
          ((volume.restrict (Set.Ico (0 : ℝ) 1)).prod (volume.restrict (Set.Ico (0 : ℝ) 1))) := by
        simpa using hE_diff.mul_prod (integrable_const (μ := volume.restrict (Set.Ico (0 : ℝ) 1)) (1 : ℝ))
      have h2 : Integrable (fun p : ℝ × ℝ => |F.indicator (fun _ => (1 : ℝ)) p.2 - hB p.2|)
          ((volume.restrict (Set.Ico (0 : ℝ) 1)).prod (volume.restrict (Set.Ico (0 : ℝ) 1))) := by
        simpa using (integrable_const (μ := volume.restrict (Set.Ico (0 : ℝ) 1)) (1 : ℝ)).mul_prod hF_diff
      exact h1.add h2
    have herr_prod : Integrable (fun p : ℝ × ℝ => Real.exp z *
        (|E.indicator (fun _ => (1 : ℝ)) p.1 - hA p.1| + |F.indicator (fun _ => (1 : ℝ)) p.2 - hB p.2|))
        ((volume.restrict (Set.Ico (0 : ℝ) 1)).prod (volume.restrict (Set.Ico (0 : ℝ) 1))) :=
      herr_sum_prod.const_mul (Real.exp z)
    rw [← integral_prod _ hEF_prod, ← integral_prod _ hAB_prod]
    have hadd_prod : Integrable (fun p : ℝ × ℝ =>
        hA p.1 * hB p.2 * K p.1 p.2 + Real.exp z *
          (|E.indicator (fun _ => (1 : ℝ)) p.1 - hA p.1| + |F.indicator (fun _ => (1 : ℝ)) p.2 - hB p.2|))
        ((volume.restrict (Set.Ico (0 : ℝ) 1)).prod (volume.restrict (Set.Ico (0 : ℝ) 1))) :=
      hAB_prod.add herr_prod
    have hmono := integral_mono_ae hEF_prod hadd_prod (by
      have hae : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Set.Ico (0 : ℝ) 1)).prod (volume.restrict (Set.Ico (0 : ℝ) 1))),
          p.1 ∈ Set.Ico (0 : ℝ) 1 ∧ p.2 ∈ Set.Ico (0 : ℝ) 1 :=
        (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ico)).and
          (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ico))
      filter_upwards [hae] with p hp
      exact hpt_xy p.1 hp.1 p.2 hp.2)
    have herr_eval : ∫ p : ℝ × ℝ, Real.exp z *
        (|E.indicator (fun _ => (1 : ℝ)) p.1 - hA p.1| + |F.indicator (fun _ => (1 : ℝ)) p.2 - hB p.2|)
        ∂((volume.restrict (Set.Ico (0 : ℝ) 1)).prod (volume.restrict (Set.Ico (0 : ℝ) 1))) ≤
        2 * Real.exp z * ε := by
      rw [integral_const_mul, integral_prod _ herr_sum_prod]
      have hinner : ∀ x : ℝ, ∫ y in Set.Ico (0 : ℝ) 1,
          (|E.indicator (fun _ => (1 : ℝ)) x - hA x| + |F.indicator (fun _ => (1 : ℝ)) y - hB y|) =
          |E.indicator (fun _ => (1 : ℝ)) x - hA x| + ∫ y in Set.Ico (0 : ℝ) 1, |F.indicator (fun _ => (1 : ℝ)) y - hB y| := by
        intro x
        rw [integral_add (integrableOn_const (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)) hF_diff,
            setIntegral_const, smul_eq_mul, Real.volume_real_Ico_of_le (by norm_num), sub_zero, one_mul]
      simp_rw [hinner]
      rw [integral_add hE_diff (integrableOn_const (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)),
          setIntegral_const, smul_eq_mul, Real.volume_real_Ico_of_le (by norm_num), sub_zero, one_mul]
      nlinarith [Real.exp_pos z, hA_err, hB_err]
    rw [integral_add hAB_prod herr_prod] at hmono
    linarith
  -- Step 3: Compare `∬ hA hB K` with `(1/N²) discreteRiesz N z A B` (diff ≤ 2π z e^z / N)!
  have hstep_disc :
      (∫ x in Set.Ico (0 : ℝ) 1, ∫ y in Set.Ico (0 : ℝ) 1, hA x * hB y * K x y) ≤
      (1 / (N : ℝ) ^ 2) * discreteRiesz N z A B + 2 * Real.pi * z * Real.exp z / (N : ℝ) := by
    have hK_cont : Continuous (fun p : ℝ × ℝ => K p.1 p.2) := by unfold K; fun_prop
    -- Expand `hA x * hB y * K x y` as `∑ k ∈ A, ∑ l ∈ B, 1_{I_k}(x) 1_{I_l}(y) K x y`!
    have hexpand : ∀ x y : ℝ, hA x * hB y * K x y =
        ∑ k ∈ A, ∑ l ∈ B,
          (Set.Ico ((k.val : ℝ) / (N : ℝ)) (((k.val : ℝ) + 1) / (N : ℝ))).indicator (fun _ => (1 : ℝ)) x *
          (Set.Ico ((l.val : ℝ) / (N : ℝ)) (((l.val : ℝ) + 1) / (N : ℝ))).indicator (fun _ => (1 : ℝ)) y * K x y := by
      intro x y; dsimp only [hA, hB]
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
    have hcell_int_kl : ∀ (k l : ZMod N),
        (∫ x in Set.Ico (0 : ℝ) 1, ∫ y in Set.Ico (0 : ℝ) 1,
          (Set.Ico ((k.val : ℝ) / (N : ℝ)) (((k.val : ℝ) + 1) / (N : ℝ))).indicator (fun _ => (1 : ℝ)) x *
          (Set.Ico ((l.val : ℝ) / (N : ℝ)) (((l.val : ℝ) + 1) / (N : ℝ))).indicator (fun _ => (1 : ℝ)) y * K x y) ≤
        (1 / (N : ℝ) ^ 2) * vmWeight N z k l + (1 / (N : ℝ) ^ 2) * (2 * Real.pi * z * Real.exp z / (N : ℝ)) := by
      intro k l
      set Ik := Set.Ico ((k.val : ℝ) / (N : ℝ)) (((k.val : ℝ) + 1) / (N : ℝ))
      set Il := Set.Ico ((l.val : ℝ) / (N : ℝ)) (((l.val : ℝ) + 1) / (N : ℝ))
      have hinner : ∀ x : ℝ, (∫ y in Set.Ico (0 : ℝ) 1,
          Ik.indicator (fun _ => (1 : ℝ)) x * Il.indicator (fun _ => (1 : ℝ)) y * K x y) =
          Ik.indicator (fun x => ∫ y in Il, K x y) x := by
        intro x
        by_cases hx : x ∈ Ik
        · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
          have hrew : (fun y => (1 : ℝ) * Il.indicator (fun _ => (1 : ℝ)) y * K x y) =
              Il.indicator (fun y => K x y) := by
            funext y; by_cases hy : y ∈ Il <;> simp [hy]
          rw [hrew, setIntegral_indicator measurableSet_Ico, Set.inter_eq_right.mpr (hcell_sub l)]
        · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]
          simp
      simp_rw [hinner]
      rw [setIntegral_indicator measurableSet_Ico, Set.inter_eq_right.mpr (hcell_sub k)]
      -- Now bound `K x y ≤ vmWeight N z k l + 2π z e^z / N` on `Ik × Il`!
      have hpt : ∀ x ∈ Ik, ∀ y ∈ Il, K x y ≤ vmWeight N z k l + 2 * Real.pi * z * Real.exp z / (N : ℝ) := by
        intro x hx y hy
        have hvm : vmWeight N z k l = K ((k.val : ℝ) / (N : ℝ)) ((l.val : ℝ) / (N : ℝ)) := by
          unfold vmWeight thetaN K; congr 3; ring
        rw [hvm]
        have hlip := exp_cos_lipschitz hz (x - y) ((k.val : ℝ) / (N : ℝ) - (l.val : ℝ) / (N : ℝ))
        have hd : |(x - y) - ((k.val : ℝ) / (N : ℝ) - (l.val : ℝ) / (N : ℝ))| ≤ 1 / (N : ℝ) := by
          have hx1 : 0 ≤ x - (k.val : ℝ) / (N : ℝ) := by linarith [hx.1]
          have hx2 : x - (k.val : ℝ) / (N : ℝ) ≤ 1 / (N : ℝ) := by
            have : ((k.val : ℝ) + 1) / (N : ℝ) - (k.val : ℝ) / (N : ℝ) = 1 / (N : ℝ) := by ring
            linarith [hx.2]
          have hy1 : 0 ≤ y - (l.val : ℝ) / (N : ℝ) := by linarith [hy.1]
          have hy2 : y - (l.val : ℝ) / (N : ℝ) ≤ 1 / (N : ℝ) := by
            have : ((l.val : ℝ) + 1) / (N : ℝ) - (l.val : ℝ) / (N : ℝ) = 1 / (N : ℝ) := by ring
            linarith [hy.2]
          rw [show (x - y) - ((k.val : ℝ) / (N : ℝ) - (l.val : ℝ) / (N : ℝ)) =
              (x - (k.val : ℝ) / (N : ℝ)) - (y - (l.val : ℝ) / (N : ℝ)) by ring, abs_le]
          constructor <;> linarith
        have hlip2 : |K x y - K ((k.val : ℝ) / (N : ℝ)) ((l.val : ℝ) / (N : ℝ))| ≤ 2 * Real.pi * z * Real.exp z / (N : ℝ) := by
          calc |K x y - K ((k.val : ℝ) / (N : ℝ)) ((l.val : ℝ) / (N : ℝ))|
              ≤ 2 * Real.pi * z * Real.exp z * |(x - y) - ((k.val : ℝ) / (N : ℝ) - (l.val : ℝ) / (N : ℝ))| := hlip
            _ ≤ 2 * Real.pi * z * Real.exp z * (1 / (N : ℝ)) :=
                mul_le_mul_of_nonneg_left hd (by positivity)
            _ = 2 * Real.pi * z * Real.exp z / (N : ℝ) := by ring
        linarith [(abs_le.mp hlip2).2]
      have hlen_k : volume.real Ik = 1 / (N : ℝ) := by
        dsimp only [Ik]; rw [Real.volume_real_Ico_of_le (div_le_div_of_nonneg_right (by linarith) (le_of_lt hNpos))]; ring
      have hlen_l : volume.real Il = 1 / (N : ℝ) := by
        dsimp only [Il]; rw [Real.volume_real_Ico_of_le (div_le_div_of_nonneg_right (by linarith) (le_of_lt hNpos))]; ring
      have hinner_le : ∀ x ∈ Ik, ∫ y in Il, K x y ≤ (1 / (N : ℝ)) * (vmWeight N z k l + 2 * Real.pi * z * Real.exp z / (N : ℝ)) := by
        intro x hx
        have hint_K : IntegrableOn (fun y => K x y) Il volume :=
          (by unfold K; fun_prop : Continuous _).integrableOn_Icc.mono_set Set.Ico_subset_Icc_self
        have hm := setIntegral_mono_on hint_K (integrableOn_const (by simp [Il, Real.volume_Ico])) measurableSet_Ico (hpt x hx)
        rwa [setIntegral_const, smul_eq_mul, hlen_l] at hm
      have hcont_in : Continuous (fun x => ∫ y in Il, K x y) := by
        have heq : (fun x => ∫ y in Il, K x y) = fun x => ∫ y in ((l.val : ℝ) / (N : ℝ))..(((l.val : ℝ) + 1) / (N : ℝ)), K x y := by
          funext x
          rw [intervalIntegral.integral_of_le (div_le_div_of_nonneg_right (by linarith) (le_of_lt hNpos)),
              ← integral_Ico_eq_integral_Ioc]
        rw [heq]
        exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by unfold K; fun_prop) _ _
      have hm := setIntegral_mono_on (hcont_in.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self)
        (integrableOn_const (μ := volume) (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)) measurableSet_Ico hinner_le
      rw [setIntegral_const, smul_eq_mul, hlen_k] at hm
      have hmul : 1 / (N : ℝ) * (1 / (N : ℝ) * (vmWeight N z k l + 2 * Real.pi * z * Real.exp z / (N : ℝ))) =
          1 / (N : ℝ) ^ 2 * vmWeight N z k l + 1 / (N : ℝ) ^ 2 * (2 * Real.pi * z * Real.exp z / (N : ℝ)) := by
        ring
      linarith
    have hterm_y : ∀ (x : ℝ) (k l : ZMod N),
        IntegrableOn (fun y =>
          (Set.Ico ((k.val : ℝ) / (N : ℝ)) (((k.val : ℝ) + 1) / (N : ℝ))).indicator (fun _ => (1 : ℝ)) x *
          (Set.Ico ((l.val : ℝ) / (N : ℝ)) (((l.val : ℝ) + 1) / (N : ℝ))).indicator (fun _ => (1 : ℝ)) y * K x y)
          (Set.Ico 0 1) volume := fun x k l => by
      have hK_i : IntegrableOn (fun y => K x y) (Set.Ico 0 1) volume :=
        (by unfold K; fun_prop : Continuous _).integrableOn_Icc.mono_set Set.Ico_subset_Icc_self
      have hrew : (fun y =>
          (Set.Ico ((k.val : ℝ) / (N : ℝ)) (((k.val : ℝ) + 1) / (N : ℝ))).indicator (fun _ => (1 : ℝ)) x *
          (Set.Ico ((l.val : ℝ) / (N : ℝ)) (((l.val : ℝ) + 1) / (N : ℝ))).indicator (fun _ => (1 : ℝ)) y * K x y) =
          (Set.Ico ((l.val : ℝ) / (N : ℝ)) (((l.val : ℝ) + 1) / (N : ℝ))).indicator
            (fun y => (Set.Ico ((k.val : ℝ) / (N : ℝ)) (((k.val : ℝ) + 1) / (N : ℝ))).indicator (fun _ => (1 : ℝ)) x * K x y) := by
        funext y
        by_cases hy : y ∈ Set.Ico ((l.val : ℝ) / (N : ℝ)) (((l.val : ℝ) + 1) / (N : ℝ))
        · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]; ring
        · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy]; ring
      rw [hrew]
      exact (hK_i.const_mul _).indicator measurableSet_Ico
    have hterm_x : ∀ (k l : ZMod N),
        IntegrableOn (fun x => ∫ y in Set.Ico (0 : ℝ) 1,
          (Set.Ico ((k.val : ℝ) / (N : ℝ)) (((k.val : ℝ) + 1) / (N : ℝ))).indicator (fun _ => (1 : ℝ)) x *
          (Set.Ico ((l.val : ℝ) / (N : ℝ)) (((l.val : ℝ) + 1) / (N : ℝ))).indicator (fun _ => (1 : ℝ)) y * K x y)
          (Set.Ico 0 1) volume := fun k l => by
      set Ik := Set.Ico ((k.val : ℝ) / (N : ℝ)) (((k.val : ℝ) + 1) / (N : ℝ))
      set Il := Set.Ico ((l.val : ℝ) / (N : ℝ)) (((l.val : ℝ) + 1) / (N : ℝ))
      have hrew : (fun x => ∫ y in Set.Ico (0 : ℝ) 1, Ik.indicator (fun _ => (1 : ℝ)) x * Il.indicator (fun _ => (1 : ℝ)) y * K x y) =
          Ik.indicator (fun x => ∫ y in ((l.val : ℝ) / (N : ℝ))..(((l.val : ℝ) + 1) / (N : ℝ)), K x y) := by
        funext x
        by_cases hx : x ∈ Ik
        · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
          have h1 : (fun y => (1 : ℝ) * Il.indicator (fun _ => (1 : ℝ)) y * K x y) = Il.indicator (fun y => K x y) := by
            funext y; by_cases hy : y ∈ Il <;> simp [hy]
          rw [h1, setIntegral_indicator measurableSet_Ico, Set.inter_eq_right.mpr (hcell_sub l),
              intervalIntegral.integral_of_le (div_le_div_of_nonneg_right (by linarith) (le_of_lt hNpos)),
              ← integral_Ico_eq_integral_Ioc]
        · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]; simp
      rw [hrew]
      have hcont : Continuous (fun x => ∫ y in ((l.val : ℝ) / (N : ℝ))..(((l.val : ℝ) + 1) / (N : ℝ)), K x y) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by unfold K; fun_prop) _ _
      exact (hcont.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self).indicator measurableSet_Ico
    have hrew_int : (∫ x in Set.Ico (0 : ℝ) 1, ∫ y in Set.Ico (0 : ℝ) 1, hA x * hB y * K x y) =
        ∑ k ∈ A, ∑ l ∈ B, ∫ x in Set.Ico (0 : ℝ) 1, ∫ y in Set.Ico (0 : ℝ) 1,
          (Set.Ico ((k.val : ℝ) / (N : ℝ)) (((k.val : ℝ) + 1) / (N : ℝ))).indicator (fun _ => (1 : ℝ)) x *
          (Set.Ico ((l.val : ℝ) / (N : ℝ)) (((l.val : ℝ) + 1) / (N : ℝ))).indicator (fun _ => (1 : ℝ)) y * K x y := by
      simp_rw [hexpand]
      have h1 : ∀ x : ℝ, (∫ y in Set.Ico (0 : ℝ) 1,
          ∑ k ∈ A, ∑ l ∈ B,
            (Set.Ico ((k.val : ℝ) / (N : ℝ)) (((k.val : ℝ) + 1) / (N : ℝ))).indicator (fun _ => (1 : ℝ)) x *
            (Set.Ico ((l.val : ℝ) / (N : ℝ)) (((l.val : ℝ) + 1) / (N : ℝ))).indicator (fun _ => (1 : ℝ)) y * K x y) =
          ∑ k ∈ A, ∑ l ∈ B, ∫ y in Set.Ico (0 : ℝ) 1,
            (Set.Ico ((k.val : ℝ) / (N : ℝ)) (((k.val : ℝ) + 1) / (N : ℝ))).indicator (fun _ => (1 : ℝ)) x *
            (Set.Ico ((l.val : ℝ) / (N : ℝ)) (((l.val : ℝ) + 1) / (N : ℝ))).indicator (fun _ => (1 : ℝ)) y * K x y := by
        intro x
        rw [setIntegral_finset_sum_cr A _ _ fun k _ => integrableOn_finset_sum_cr B _ _ fun l _ => hterm_y x k l]
        exact Finset.sum_congr rfl fun k _ => setIntegral_finset_sum_cr B _ _ fun l _ => hterm_y x k l
      simp_rw [h1]
      rw [setIntegral_finset_sum_cr A _ _ fun k _ => integrableOn_finset_sum_cr B _ _ fun l _ => hterm_x k l]
      exact Finset.sum_congr rfl fun k _ => setIntegral_finset_sum_cr B _ _ fun l _ => hterm_x k l
    rw [hrew_int]
    have hsum_le :
        ∑ k ∈ A, ∑ l ∈ B,
          ∫ x in Set.Ico (0 : ℝ) 1, ∫ y in Set.Ico (0 : ℝ) 1,
            (Set.Ico ((k.val : ℝ) / (N : ℝ)) (((k.val : ℝ) + 1) / (N : ℝ))).indicator (fun _ => (1 : ℝ)) x *
            (Set.Ico ((l.val : ℝ) / (N : ℝ)) (((l.val : ℝ) + 1) / (N : ℝ))).indicator (fun _ => (1 : ℝ)) y * K x y ≤
        ∑ k ∈ A, ∑ l ∈ B,
          ((1 / (N : ℝ) ^ 2) * vmWeight N z k l + (1 / (N : ℝ) ^ 2) * (2 * Real.pi * z * Real.exp z / (N : ℝ))) :=
      Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => hcell_int_kl k l
    simp_rw [Finset.sum_add_distrib] at hsum_le
    have hA_leN : (A.card : ℝ) ≤ (N : ℝ) := by
      have : A.card ≤ Fintype.card (ZMod N) := Finset.card_le_univ A
      rw [ZMod.card] at this; exact_mod_cast this
    have hB_leN : (B.card : ℝ) ≤ (N : ℝ) := by
      have : B.card ≤ Fintype.card (ZMod N) := Finset.card_le_univ B
      rw [ZMod.card] at this; exact_mod_cast this
    have herr : ∑ k ∈ A, ∑ l ∈ B, (1 / (N : ℝ) ^ 2) * (2 * Real.pi * z * Real.exp z / (N : ℝ)) ≤
        2 * Real.pi * z * Real.exp z / (N : ℝ) := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      have hrew : (A.card : ℝ) * ((B.card : ℝ) * ((1 / (N : ℝ) ^ 2) * (2 * Real.pi * z * Real.exp z / (N : ℝ)))) =
          ((A.card : ℝ) * (B.card : ℝ) / (N : ℝ) ^ 2) * (2 * Real.pi * z * Real.exp z / (N : ℝ)) := by ring
      rw [hrew]
      exact mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).mpr (by nlinarith))
    unfold discreteRiesz
    simp_rw [Finset.mul_sum]
    linarith
  -- Step 4: Apply `discrete_circular_riesz` + `discreteArc_riesz_le_psiVM` + `psiVM_lipschitz_ab`!
  have hA_leN : A.card ≤ 2 * M := by
    have := Finset.card_le_univ A; rwa [ZMod.card] at this
  have hB_leN : B.card ≤ 2 * M := by
    have := Finset.card_le_univ B; rwa [ZMod.card] at this
  have hdisc := mul_le_mul_of_nonneg_left (discrete_circular_riesz hM hz A B) (by positivity : 0 ≤ 1 / (N : ℝ) ^ 2)
  have harc := discreteArc_riesz_le_psiVM hM hA_leN hB_leN hz
  have hvolE_le1 : volume.real E ≤ 1 := by
    have h1 := measureReal_mono hE_sub (by simp [Real.volume_Ico] : volume (Set.Ico (0 : ℝ) 1) ≠ ⊤)
    rwa [Real.volume_real_Ico_of_le (by norm_num), sub_zero] at h1
  have hvolF_le1 : volume.real F ≤ 1 := by
    have h1 := measureReal_mono hF_sub (by simp [Real.volume_Ico] : volume (Set.Ico (0 : ℝ) 1) ≠ ⊤)
    rwa [Real.volume_real_Ico_of_le (by norm_num), sub_zero] at h1
  have hlip := psiVM_lipschitz_ab hz
    (a1 := (A.card : ℝ) / (N : ℝ)) (a2 := volume.real E)
    (b1 := (B.card : ℝ) / (N : ℝ)) (b2 := volume.real F)
    (by positivity) ((div_le_one hNpos).mpr (by exact_mod_cast hA_leN))
    measureReal_nonneg hvolE_le1
    (by positivity) ((div_le_one hNpos).mpr (by exact_mod_cast hB_leN))
    measureReal_nonneg hvolF_le1
  have hlip_err : psiVM z ((A.card : ℝ) / (N : ℝ)) ((B.card : ℝ) / (N : ℝ)) ≤
      psiVM z (volume.real E) (volume.real F) + 2 * Real.exp z * ε := by
    have h1 : |(A.card : ℝ) / (N : ℝ) - volume.real E| ≤ ε := by rwa [abs_sub_comm]
    have h2 : |(B.card : ℝ) / (N : ℝ) - volume.real F| ≤ ε := by rwa [abs_sub_comm]
    have h3 := (abs_le.mp hlip).2
    nlinarith [Real.exp_pos z]
  -- Combine all error terms: `4 e^z ε + 8π z e^z / N ≤ η`!
  have herr_eps : 4 * Real.exp z * ε ≤ η / 2 := by
    dsimp only [ε]
    rw [show 4 * Real.exp z * (η / (8 * Real.exp z + 1)) = η * (4 * Real.exp z / (8 * Real.exp z + 1)) by ring]
    have hfrac : 4 * Real.exp z / (8 * Real.exp z + 1) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith [Real.exp_pos z]
    nlinarith
  have herr_N : 8 * Real.pi * z * Real.exp z / (N : ℝ) ≤ η / 2 := by
    have h1 : 16 * Real.pi * z * Real.exp z / η < (M : ℝ) :=
      lt_of_le_of_lt (le_trans (le_max_right _ _) (by linarith)) hM_gt
    have h2 : 16 * Real.pi * z * Real.exp z < (M : ℝ) * η := (div_lt_iff₀ hη).mp h1
    have hN_eq : (N : ℝ) = 2 * (M : ℝ) := by dsimp only [N]; push_cast; ring
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    rw [hN_eq, div_le_iff₀ (by positivity)]
    have hmul : η / 2 * (2 * (M : ℝ)) = (M : ℝ) * η := by ring
    have hnn : 0 ≤ Real.pi * z * Real.exp z := by positivity
    linarith
  have h8 : 2 * Real.pi * z * Real.exp z / (N : ℝ) + 6 * Real.pi * z * Real.exp z / (N : ℝ) =
      8 * Real.pi * z * Real.exp z / (N : ℝ) := by ring
  linarith

/-- Exact negative-`z` complement identity for `psiVM`:
`psiVM (-z) a b = a * (∫ t in 0..1, exp(z cos(2π t))) - psiVM z a (1 - b)`. -/
private lemma psiVM_neg_eq_sub_comp (z : ℝ) {a b : ℝ} (_hb0 : 0 ≤ b) (_hb1 : b ≤ 1) :
    psiVM (-z) a b =
      a * (∫ t in (0 : ℝ)..(1 : ℝ), Real.exp (z * Real.cos (2 * Real.pi * t)))
      - psiVM z a (1 - b) := by
  unfold psiVM
  have hinner : ∀ x : ℝ,
      (∫ y in (-b / 2)..(b / 2), Real.exp ((-z) * Real.cos (2 * Real.pi * (x - y)))) =
        (∫ t in (0 : ℝ)..(1 : ℝ), Real.exp (z * Real.cos (2 * Real.pi * t)))
        - (∫ u in (-(1 - b) / 2)..((1 - b) / 2), Real.exp (z * Real.cos (2 * Real.pi * (x - u)))) := by
    intro x
    have hcos_shift : ∀ y : ℝ, Real.exp ((-z) * Real.cos (2 * Real.pi * (x - y))) =
        Real.exp (z * Real.cos (2 * Real.pi * (x - (y + 1 / 2)))) := by
      intro y
      have : 2 * Real.pi * (x - (y + 1 / 2)) = 2 * Real.pi * (x - y) - Real.pi := by ring
      rw [this, Real.cos_sub_pi]; ring_nf
    simp_rw [hcos_shift]
    have hsub := intervalIntegral.integral_comp_add_right
      (fun u => Real.exp (z * Real.cos (2 * Real.pi * (x - u)))) (1 / 2 : ℝ) (a := -b / 2) (b := b / 2)
    have heq1 : -b / 2 + 1 / 2 = (1 - b) / 2 := by ring
    have heq2 : b / 2 + 1 / 2 = 1 - (1 - b) / 2 := by ring
    rw [heq1, heq2] at hsub
    rw [hsub]
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      ((by fun_prop : Continuous fun u => Real.exp (z * Real.cos (2 * Real.pi * (x - u)))).intervalIntegrable (μ := volume) (-(1 - b) / 2) ((1 - b) / 2))
      ((by fun_prop : Continuous fun u => Real.exp (z * Real.cos (2 * Real.pi * (x - u)))).intervalIntegrable (μ := volume) ((1 - b) / 2) (1 - (1 - b) / 2))
    have hper : ∫ u in (-(1 - b) / 2)..(1 - (1 - b) / 2), Real.exp (z * Real.cos (2 * Real.pi * (x - u))) =
        ∫ t in (0 : ℝ)..(1 : ℝ), Real.exp (z * Real.cos (2 * Real.pi * t)) := by
      have hlen : 1 - (1 - b) / 2 = -(1 - b) / 2 + 1 := by ring
      rw [hlen]
      have h1 : Function.Periodic (fun u => Real.exp (z * Real.cos (2 * Real.pi * (x - u)))) 1 := by
        intro u; dsimp only
        have : 2 * Real.pi * (x - (u + 1)) = 2 * Real.pi * (x - u) - 2 * Real.pi := by ring
        rw [this, Real.cos_sub_two_pi]
      rw [h1.intervalIntegral_add_eq (-(1 - b) / 2) 0, zero_add]
      -- Now substitute `t = x - u`: `∫_0^1 f(x - u) du = ∫_{x-1}^x f(t) dt = ∫_0^1 f(t) dt`!
      have hs := intervalIntegral.integral_comp_sub_left
        (fun t => Real.exp (z * Real.cos (2 * Real.pi * t))) x (a := (0 : ℝ)) (b := (1 : ℝ))
      rw [sub_zero] at hs
      rw [hs, show x = (x - 1) + 1 by ring]
      simpa using (exp_cos_periodic z).intervalIntegral_add_eq (x - 1) 0
    linarith
  simp_rw [hinner]
  have hc : Continuous (fun x => ∫ u in (-(1 - b) / 2)..((1 - b) / 2), Real.exp (z * Real.cos (2 * Real.pi * (x - u)))) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by fun_prop) _ _
  rw [intervalIntegral.integral_sub intervalIntegrable_const (hc.intervalIntegrable _ _),
      intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- **Continuum Negative-`-z` Circular Riesz–Baernstein Inequality on `[0, 1)`**:
For every `z ≥ 0` and measurable subsets `E, F ⊆ [0, 1)`,
`psiVM (-z) (vol E) (vol F) ≤ ∫ x in [0, 1), ∫ y in [0, 1), 1_E(x) 1_F(y) exp(-z cos(2π(x - y)))`. -/
theorem circular_riesz_baernstein_neg {z : ℝ} (hz : 0 ≤ z)
    {E F : Set ℝ} (hE_meas : MeasurableSet E) (hF_meas : MeasurableSet F)
    (hE_sub : E ⊆ Set.Ico 0 1) (hF_sub : F ⊆ Set.Ico 0 1) :
    psiVM (-z) (volume.real E) (volume.real F) ≤
      ∫ x in Set.Ico (0 : ℝ) 1, ∫ y in Set.Ico (0 : ℝ) 1,
        E.indicator (fun _ => (1 : ℝ)) x * F.indicator (fun _ => (1 : ℝ)) y *
          Real.exp ((-z) * Real.cos (2 * Real.pi * (x - y))) := by
  let Fc : Set ℝ := Set.Ico 0 1 \ F
  have hFc_meas : MeasurableSet Fc := measurableSet_Ico.diff hF_meas
  let F1 : Set ℝ := (fun u => u + 1 / 2) ⁻¹' (Fc ∩ Set.Ico (1 / 2) 1)
  let F2 : Set ℝ := (fun u => u - 1 / 2) ⁻¹' (Fc ∩ Set.Ico 0 (1 / 2))
  let F' : Set ℝ := F1 ∪ F2
  have hF1_meas : MeasurableSet F1 := measurableSet_preimage (by fun_prop) (hFc_meas.inter measurableSet_Ico)
  have hF2_meas : MeasurableSet F2 := measurableSet_preimage (by fun_prop) (hFc_meas.inter measurableSet_Ico)
  have hF'_meas : MeasurableSet F' := hF1_meas.union hF2_meas
  have hF1_sub : F1 ⊆ Set.Ico 0 (1 / 2) := by
    intro u hu; simp only [F1, Set.mem_preimage, Set.mem_inter_iff, Set.mem_Ico] at hu
    exact ⟨by linarith [hu.2.1], by linarith [hu.2.2]⟩
  have hF2_sub : F2 ⊆ Set.Ico (1 / 2) 1 := by
    intro u hu; simp only [F2, Set.mem_preimage, Set.mem_inter_iff, Set.mem_Ico] at hu
    exact ⟨by linarith [hu.2.1], by linarith [hu.2.2]⟩
  have hF'_sub : F' ⊆ Set.Ico 0 1 := Set.union_subset
    (Set.Subset.trans hF1_sub (Set.Ico_subset_Ico_right (by norm_num)))
    (Set.Subset.trans hF2_sub (Set.Ico_subset_Ico_left (by norm_num)))
  have hF12_disj : Disjoint F1 F2 := Set.disjoint_left.mpr fun u h1 h2 => by
    have := (hF1_sub h1).2; have := (hF2_sub h2).1; linarith
  -- Measure of `F'` equals `1 - volume.real F`!
  have hvol_F' : volume.real F' = 1 - volume.real F := by
    have h1 : volume F1 = volume (Fc ∩ Set.Ico (1 / 2) 1) := by
      dsimp only [F1]
      exact measure_preimage_add_right volume (1 / 2) (Fc ∩ Set.Ico (1 / 2) 1)
    have h2 : volume F2 = volume (Fc ∩ Set.Ico 0 (1 / 2)) := by
      dsimp only [F2]
      have hrew : (fun u : ℝ => u - 1 / 2) = fun u => u + (-(1 / 2)) := by funext u; ring
      rw [hrew]
      exact measure_preimage_add_right volume (-(1 / 2)) (Fc ∩ Set.Ico 0 (1 / 2))
    have hFc_split : (Fc ∩ Set.Ico (1 / 2) 1) ∪ (Fc ∩ Set.Ico 0 (1 / 2)) = Fc := by
      ext u; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_Ico, Fc, Set.mem_sdiff]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · rintro ⟨⟨hu0, hu1⟩, hnotF⟩
        rcases le_or_gt (1 / 2 : ℝ) u with hge | hlt
        · left; exact ⟨⟨⟨hu0, hu1⟩, hnotF⟩, ⟨hge, hu1⟩⟩
        · right; exact ⟨⟨⟨hu0, hu1⟩, hnotF⟩, ⟨hu0, hlt⟩⟩
    have hFc_disj : Disjoint (Fc ∩ Set.Ico (1 / 2) 1) (Fc ∩ Set.Ico 0 (1 / 2)) :=
      Set.disjoint_left.mpr fun u h1 h2 => by linarith [h1.2.1, h2.2.2]
    have hvol_eq : volume F' = volume Fc := by
      dsimp only [F']
      rw [measure_union hF12_disj hF2_meas, h1, h2, ← measure_union hFc_disj (hFc_meas.inter measurableSet_Ico), hFc_split]
    rw [Measure.real, hvol_eq]
    have hfinIco : volume (Set.Ico (0 : ℝ) 1) ≠ ⊤ := by simp [Real.volume_Ico]
    have hFc_v : volume Fc = volume (Set.Ico (0 : ℝ) 1) - volume F :=
      measure_sdiff hF_sub hF_meas.nullMeasurableSet ((lt_of_le_of_lt (measure_mono hF_sub) (by simp [Real.volume_Ico])).ne)
    rw [hFc_v, ENNReal.toReal_sub_of_le (measure_mono hF_sub) hfinIco]
    simp only [Measure.real]
    have : (volume (Set.Ico (0 : ℝ) 1)).toReal = 1 := by simp [Real.volume_Ico]
    linarith
  have hvolF_le1 : volume.real F ≤ 1 := by
    have h1 := measureReal_mono hF_sub (by simp [Real.volume_Ico] : volume (Set.Ico (0 : ℝ) 1) ≠ ⊤)
    rwa [Real.volume_real_Ico_of_le (by norm_num), sub_zero] at h1
  -- Apply `circular_riesz_baernstein_pos` to `(E, F')`!
  have hpos := circular_riesz_baernstein_pos hz hE_meas hF'_meas hE_sub hF'_sub
  rw [hvol_F'] at hpos
  -- Identity: for every `x`, `∫_{y ∈ [0,1)} 1_F(y) exp(-z cos(2π(x-y))) = C₀ - ∫_{u ∈ [0,1)} 1_{F'}(u) exp(z cos(2π(x-u)))`!
  set C0 : ℝ := ∫ t in (0 : ℝ)..(1 : ℝ), Real.exp (z * Real.cos (2 * Real.pi * t))
  have hinner_eq : ∀ x : ℝ,
      (∫ y in Set.Ico (0 : ℝ) 1, F.indicator (fun _ => (1 : ℝ)) y * Real.exp ((-z) * Real.cos (2 * Real.pi * (x - y)))) =
        C0 - ∫ u in Set.Ico (0 : ℝ) 1, F'.indicator (fun _ => (1 : ℝ)) u * Real.exp (z * Real.cos (2 * Real.pi * (x - u))) := by
    intro x
    have hshift : ∀ y : ℝ, Real.exp ((-z) * Real.cos (2 * Real.pi * (x - y))) =
        Real.exp (z * Real.cos (2 * Real.pi * (x - (y + 1 / 2)))) := by
      intro y
      have : 2 * Real.pi * (x - (y + 1 / 2)) = 2 * Real.pi * (x - y) - Real.pi := by ring
      rw [this, Real.cos_sub_pi]; ring_nf
    have hC0_x : ∫ y in Set.Ico (0 : ℝ) 1, Real.exp ((-z) * Real.cos (2 * Real.pi * (x - y))) = C0 := by
      simp_rw [hshift]
      rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      have hs := intervalIntegral.integral_comp_sub_left
        (fun t => Real.exp (z * Real.cos (2 * Real.pi * t))) (x - 1 / 2) (a := (0 : ℝ)) (b := (1 : ℝ))
      have hrew : (fun y => Real.exp (z * Real.cos (2 * Real.pi * (x - (y + 1 / 2))))) =
          fun y => Real.exp (z * Real.cos (2 * Real.pi * ((x - 1 / 2) - y))) := by funext y; congr 3; ring
      rw [hrew, hs, sub_zero, show x - 1 / 2 = (x - 3 / 2) + 1 by ring]
      simpa [C0] using (exp_cos_periodic z).intervalIntegral_add_eq (x - 3 / 2) 0
    have hFc_int : (∫ y in Set.Ico (0 : ℝ) 1, Fc.indicator (fun _ => (1 : ℝ)) y * Real.exp ((-z) * Real.cos (2 * Real.pi * (x - y)))) =
        ∫ u in Set.Ico (0 : ℝ) 1, F'.indicator (fun _ => (1 : ℝ)) u * Real.exp (z * Real.cos (2 * Real.pi * (x - u))) := by
      have hK_c : Continuous (fun u => Real.exp (z * Real.cos (2 * Real.pi * (x - u)))) := by fun_prop
      have hLHS_rew : (∫ y in Set.Ico (0 : ℝ) 1, Fc.indicator (fun _ => (1 : ℝ)) y * Real.exp ((-z) * Real.cos (2 * Real.pi * (x - y)))) =
          (∫ y in Fc ∩ Set.Ico (1 / 2) 1, Real.exp (z * Real.cos (2 * Real.pi * (x - (y - 1 / 2)))))
          + (∫ y in Fc ∩ Set.Ico 0 (1 / 2), Real.exp (z * Real.cos (2 * Real.pi * (x - (y + 1 / 2))))) := by
        have hrew : (fun y => Fc.indicator (fun _ => (1 : ℝ)) y * Real.exp ((-z) * Real.cos (2 * Real.pi * (x - y)))) =
            Fc.indicator (fun y => Real.exp ((-z) * Real.cos (2 * Real.pi * (x - y)))) := by
          funext y; by_cases hy : y ∈ Fc <;> simp [hy]
        rw [hrew, setIntegral_indicator hFc_meas, Set.inter_eq_right.mpr Set.sdiff_subset]
        have hsplit : Set.Ico (0 : ℝ) 1 \ F = (Fc ∩ Set.Ico (1 / 2) 1) ∪ (Fc ∩ Set.Ico 0 (1 / 2)) := by
          ext y; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_Ico, Fc, Set.mem_sdiff]
          constructor
          · rintro ⟨⟨hy0, hy1⟩, hnotF⟩
            rcases le_or_gt (1 / 2 : ℝ) y with hge | hlt
            · left; exact ⟨⟨⟨hy0, hy1⟩, hnotF⟩, ⟨hge, hy1⟩⟩
            · right; exact ⟨⟨⟨hy0, hy1⟩, hnotF⟩, ⟨hy0, hlt⟩⟩
          · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        have hdisj : Disjoint (Fc ∩ Set.Ico (1 / 2) 1) (Fc ∩ Set.Ico 0 (1 / 2)) :=
          Set.disjoint_left.mpr fun y h1 h2 => by linarith [h1.2.1, h2.2.2]
        rw [hsplit]
        rw [setIntegral_union hdisj (hFc_meas.inter measurableSet_Ico)
            ((by fun_prop : Continuous _).integrableOn_Icc.mono_set
              (Set.Subset.trans (Set.inter_subset_right.trans (Set.Ico_subset_Ico_left (by norm_num : (0 : ℝ) ≤ 1 / 2))) Set.Ico_subset_Icc_self))
            ((by fun_prop : Continuous _).integrableOn_Icc.mono_set
              (Set.Subset.trans (Set.inter_subset_right.trans (Set.Ico_subset_Ico_right (by norm_num : (1 / 2 : ℝ) ≤ 1))) Set.Ico_subset_Icc_self))]
        congr 1
        · refine setIntegral_congr_fun (hFc_meas.inter measurableSet_Ico) fun y _ => ?_
          have : 2 * Real.pi * (x - (y - 1 / 2)) = 2 * Real.pi * (x - y) + Real.pi := by ring
          rw [this, Real.cos_add_pi]; ring_nf
        · refine setIntegral_congr_fun (hFc_meas.inter measurableSet_Ico) fun y _ => hshift y
      have hRHS_rew : (∫ u in Set.Ico (0 : ℝ) 1, F'.indicator (fun _ => (1 : ℝ)) u * Real.exp (z * Real.cos (2 * Real.pi * (x - u)))) =
          (∫ u in F1, Real.exp (z * Real.cos (2 * Real.pi * (x - u))))
          + (∫ u in F2, Real.exp (z * Real.cos (2 * Real.pi * (x - u)))) := by
        have hrew : (fun u => F'.indicator (fun _ => (1 : ℝ)) u * Real.exp (z * Real.cos (2 * Real.pi * (x - u)))) =
            F'.indicator (fun u => Real.exp (z * Real.cos (2 * Real.pi * (x - u)))) := by
          funext u; by_cases hu : u ∈ F' <;> simp [hu]
        rw [hrew, setIntegral_indicator hF'_meas, Set.inter_eq_right.mpr hF'_sub]
        exact setIntegral_union hF12_disj hF2_meas
          (hK_c.integrableOn_Icc.mono_set (Set.Subset.trans hF1_sub (Set.Subset.trans (Set.Ico_subset_Ico_right (by norm_num : (1 / 2 : ℝ) ≤ 1)) Set.Ico_subset_Icc_self)))
          (hK_c.integrableOn_Icc.mono_set (Set.Subset.trans hF2_sub (Set.Subset.trans (Set.Ico_subset_Ico_left (by norm_num : (0 : ℝ) ≤ 1 / 2)) Set.Ico_subset_Icc_self)))
      rw [hLHS_rew, hRHS_rew]
      congr 1
      · have h := integral_add_right_eq_self (μ := volume) (fun u => (Fc ∩ Set.Ico (1 / 2) 1).indicator (fun y => Real.exp (z * Real.cos (2 * Real.pi * (x - (y - 1 / 2))))) u) (1 / 2 : ℝ)
        rw [← integral_indicator (hFc_meas.inter measurableSet_Ico), ← h, ← integral_indicator hF1_meas]
        refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
        dsimp only
        by_cases hu : u ∈ F1
        · have hu' : u + 1 / 2 ∈ Fc ∩ Set.Ico (1 / 2) 1 := hu
          rw [Set.indicator_of_mem hu', Set.indicator_of_mem hu]; congr 3; ring
        · have hu' : u + 1 / 2 ∉ Fc ∩ Set.Ico (1 / 2) 1 := hu
          rw [Set.indicator_of_notMem hu', Set.indicator_of_notMem hu]
      · have h := integral_add_right_eq_self (μ := volume) (fun u => (Fc ∩ Set.Ico 0 (1 / 2)).indicator (fun y => Real.exp (z * Real.cos (2 * Real.pi * (x - (y + 1 / 2))))) u) (-(1 / 2 : ℝ))
        rw [← integral_indicator (hFc_meas.inter measurableSet_Ico), ← h, ← integral_indicator hF2_meas]
        refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
        dsimp only
        by_cases hu : u ∈ F2
        · have hu' : u + -(1 / 2) ∈ Fc ∩ Set.Ico 0 (1 / 2) := by
            rw [← sub_eq_add_neg]; exact hu
          rw [Set.indicator_of_mem hu', Set.indicator_of_mem hu]; congr 3; ring
        · have hu' : u + -(1 / 2) ∉ Fc ∩ Set.Ico 0 (1 / 2) := by
            rw [← sub_eq_add_neg]; exact hu
          rw [Set.indicator_of_notMem hu', Set.indicator_of_notMem hu]
    -- `1_F + 1_{Fc} = 1` on `[0, 1)`!
    have hsum_F : ∫ y in Set.Ico (0 : ℝ) 1,
        (F.indicator (fun _ => (1 : ℝ)) y * Real.exp ((-z) * Real.cos (2 * Real.pi * (x - y)))
         + Fc.indicator (fun _ => (1 : ℝ)) y * Real.exp ((-z) * Real.cos (2 * Real.pi * (x - y)))) = C0 := by
      rw [← hC0_x]
      refine setIntegral_congr_fun measurableSet_Ico fun y hy => ?_
      by_cases hyF : y ∈ F
      · have hnot : y ∉ Fc := fun h => h.2 hyF
        simp [hyF, hnot]
      · have hmem : y ∈ Fc := ⟨hy, hyF⟩
        simp [hyF, hmem]
    have hKneg_int : IntegrableOn (fun y => Real.exp ((-z) * Real.cos (2 * Real.pi * (x - y)))) (Set.Ico 0 1) volume :=
      (by fun_prop : Continuous _).integrableOn_Icc.mono_set Set.Ico_subset_Icc_self
    have hFi : IntegrableOn (fun y => F.indicator (fun _ => (1 : ℝ)) y * Real.exp ((-z) * Real.cos (2 * Real.pi * (x - y)))) (Set.Ico 0 1) volume := by
      have : (fun y => F.indicator (fun _ => (1 : ℝ)) y * Real.exp ((-z) * Real.cos (2 * Real.pi * (x - y)))) =
          F.indicator (fun y => Real.exp ((-z) * Real.cos (2 * Real.pi * (x - y)))) := by
        funext y; by_cases hy : y ∈ F <;> simp [hy]
      rw [this]; exact hKneg_int.indicator hF_meas
    have hFci : IntegrableOn (fun y => Fc.indicator (fun _ => (1 : ℝ)) y * Real.exp ((-z) * Real.cos (2 * Real.pi * (x - y)))) (Set.Ico 0 1) volume := by
      have : (fun y => Fc.indicator (fun _ => (1 : ℝ)) y * Real.exp ((-z) * Real.cos (2 * Real.pi * (x - y)))) =
          Fc.indicator (fun y => Real.exp ((-z) * Real.cos (2 * Real.pi * (x - y)))) := by
        funext y; by_cases hy : y ∈ Fc <;> simp [hy]
      rw [this]; exact hKneg_int.indicator hFc_meas
    rw [integral_add hFi hFci] at hsum_F
    linarith
  -- Multiply by `1_E(x)` and integrate over `x ∈ [0, 1)`!
  have houter_eq :
      (∫ x in Set.Ico (0 : ℝ) 1, ∫ y in Set.Ico (0 : ℝ) 1,
        E.indicator (fun _ => (1 : ℝ)) x * F.indicator (fun _ => (1 : ℝ)) y *
          Real.exp ((-z) * Real.cos (2 * Real.pi * (x - y)))) =
      volume.real E * C0 -
        ∫ x in Set.Ico (0 : ℝ) 1, ∫ u in Set.Ico (0 : ℝ) 1,
          E.indicator (fun _ => (1 : ℝ)) x * F'.indicator (fun _ => (1 : ℝ)) u *
            Real.exp (z * Real.cos (2 * Real.pi * (x - u))) := by
    have hrew1 : ∀ x : ℝ, (∫ y in Set.Ico (0 : ℝ) 1,
        E.indicator (fun _ => (1 : ℝ)) x * F.indicator (fun _ => (1 : ℝ)) y *
          Real.exp ((-z) * Real.cos (2 * Real.pi * (x - y)))) =
        E.indicator (fun _ => (1 : ℝ)) x * C0
        - ∫ u in Set.Ico (0 : ℝ) 1,
            E.indicator (fun _ => (1 : ℝ)) x * F'.indicator (fun _ => (1 : ℝ)) u *
              Real.exp (z * Real.cos (2 * Real.pi * (x - u))) := by
      intro x
      have ha : (fun y => E.indicator (fun _ => (1 : ℝ)) x * F.indicator (fun _ => (1 : ℝ)) y *
          Real.exp ((-z) * Real.cos (2 * Real.pi * (x - y)))) =
          fun y => E.indicator (fun _ => (1 : ℝ)) x * (F.indicator (fun _ => (1 : ℝ)) y *
            Real.exp ((-z) * Real.cos (2 * Real.pi * (x - y)))) := by funext y; ring
      have hb : (fun u => E.indicator (fun _ => (1 : ℝ)) x * F'.indicator (fun _ => (1 : ℝ)) u *
          Real.exp (z * Real.cos (2 * Real.pi * (x - u)))) =
          fun u => E.indicator (fun _ => (1 : ℝ)) x * (F'.indicator (fun _ => (1 : ℝ)) u *
            Real.exp (z * Real.cos (2 * Real.pi * (x - u)))) := by funext u; ring
      rw [ha, hb, integral_const_mul, integral_const_mul, hinner_eq x]; ring
    simp_rw [hrew1]
    have hE_i : IntegrableOn (fun x => E.indicator (fun _ => (1 : ℝ)) x * C0) (Set.Ico 0 1) volume :=
      (((integrableOn_const (lt_of_le_of_lt (measure_mono hE_sub) (by simp [Real.volume_Ico])).ne).integrable_indicator hE_meas).integrableOn).mul_const C0
    have hF'_x : IntegrableOn (fun x => ∫ u in Set.Ico (0 : ℝ) 1,
        E.indicator (fun _ => (1 : ℝ)) x * F'.indicator (fun _ => (1 : ℝ)) u *
          Real.exp (z * Real.cos (2 * Real.pi * (x - u)))) (Set.Ico 0 1) volume := by
      have hrew : (fun x => ∫ u in Set.Ico (0 : ℝ) 1,
          E.indicator (fun _ => (1 : ℝ)) x * F'.indicator (fun _ => (1 : ℝ)) u *
            Real.exp (z * Real.cos (2 * Real.pi * (x - u)))) =
          E.indicator (fun x => ∫ u in F', Real.exp (z * Real.cos (2 * Real.pi * (x - u)))) := by
        funext x; by_cases hx : x ∈ E
        · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
          have h1 : (fun u => (1 : ℝ) * F'.indicator (fun _ => (1 : ℝ)) u * Real.exp (z * Real.cos (2 * Real.pi * (x - u)))) =
              F'.indicator (fun u => Real.exp (z * Real.cos (2 * Real.pi * (x - u)))) := by
            funext u; by_cases hu : u ∈ F' <;> simp [hu]
          rw [h1, setIntegral_indicator hF'_meas, Set.inter_eq_right.mpr hF'_sub]
        · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]; simp
      rw [hrew]
      have hcont : Continuous (fun x => ∫ u in F', Real.exp (z * Real.cos (2 * Real.pi * (x - u)))) := by
        have hfinF' : IsFiniteMeasure (volume.restrict F') :=
          ⟨by rw [Measure.restrict_apply_univ]; exact lt_of_le_of_lt (measure_mono hF'_sub) (by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top)⟩
        exact MeasureTheory.continuous_of_dominated (bound := fun _ => Real.exp z)
          (fun x => (by fun_prop : Continuous _).aestronglyMeasurable)
          (fun x => Filter.Eventually.of_forall fun u => by
            rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
            exact Real.exp_le_exp.mpr (by nlinarith [Real.cos_le_one (2 * Real.pi * (x - u))]))
          (integrable_const _)
          (Filter.Eventually.of_forall fun u => by fun_prop)
      exact (hcont.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self).indicator hE_meas
    rw [integral_sub hE_i hF'_x, integral_mul_const, setIntegral_indicator hE_meas,
        Set.inter_eq_right.mpr hE_sub, setIntegral_const, smul_eq_mul, mul_one]
  rw [houter_eq, psiVM_neg_eq_sub_comp z measureReal_nonneg hvolF_le1]
  linarith

/-! ## 3. Rescaled Form on `(-π, π)` for Polar Coordinates -/

/-- **Circular Riesz–Baernstein Inequality on `(-π, π)` (Positive `z ≥ 0`)**:
Directly compatible with `polarCoord.target = Ioi 0 ×ˢ Ioo (-π) π`. -/
theorem circular_riesz_Ioo_pos {z : ℝ} (hz : 0 ≤ z)
    {S T : Set ℝ} (hS_meas : MeasurableSet S) (hT_meas : MeasurableSet T) :
    (1 / (2 * Real.pi) ^ 2) *
      (∫ θ₁ in Set.Ioo (-Real.pi) Real.pi, ∫ θ₂ in Set.Ioo (-Real.pi) Real.pi,
        S.indicator (fun _ => (1 : ℝ)) θ₁ * T.indicator (fun _ => (1 : ℝ)) θ₂ *
          Real.exp (z * Real.cos (θ₁ - θ₂)))
      ≤ psiVM z ((volume.real (S ∩ Set.Ioo (-Real.pi) Real.pi)) / (2 * Real.pi))
               ((volume.real (T ∩ Set.Ioo (-Real.pi) Real.pi)) / (2 * Real.pi)) := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  let aff : ℝ → ℝ := fun x => 2 * Real.pi * x - Real.pi
  let E : Set ℝ := (aff ⁻¹' S) ∩ Set.Ioo 0 1
  let F : Set ℝ := (aff ⁻¹' T) ∩ Set.Ioo 0 1
  have hE_meas : MeasurableSet E := (measurableSet_preimage (by fun_prop) hS_meas).inter measurableSet_Ioo
  have hF_meas : MeasurableSet F := (measurableSet_preimage (by fun_prop) hT_meas).inter measurableSet_Ioo
  have hE_sub : E ⊆ Set.Ico 0 1 := Set.inter_subset_right.trans Set.Ioo_subset_Ico_self
  have hF_sub : F ⊆ Set.Ico 0 1 := Set.inter_subset_right.trans Set.Ioo_subset_Ico_self
  -- Change of variables `θ = aff x = 2π x - π` maps `(0, 1)` onto `(-π, π)` with Jacobian `2π`!
  have hvol_map : ∀ U : Set ℝ, MeasurableSet U →
      volume.real ((aff ⁻¹' U) ∩ Set.Ioo 0 1) = volume.real (U ∩ Set.Ioo (-Real.pi) Real.pi) / (2 * Real.pi) := by
    intro U hU
    have hpre : aff ⁻¹' (U ∩ Set.Ioo (-Real.pi) Real.pi) = (aff ⁻¹' U) ∩ Set.Ioo 0 1 := by
      ext x; simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_Ioo, aff]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨h1, by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
      · rintro ⟨h1, h2, h3⟩; exact ⟨h1, by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
    rw [← hpre, Measure.real, Measure.real]
    have haff_vol : volume (aff ⁻¹' (U ∩ Set.Ioo (-Real.pi) Real.pi)) =
        ENNReal.ofReal |(2 * Real.pi)⁻¹| * volume (U ∩ Set.Ioo (-Real.pi) Real.pi) := by
      have hcomp : aff ⁻¹' (U ∩ Set.Ioo (-Real.pi) Real.pi) =
          (fun x => (2 * Real.pi) * x) ⁻¹' ((fun y => y + (-Real.pi)) ⁻¹' (U ∩ Set.Ioo (-Real.pi) Real.pi)) := by
        ext x; simp [aff, sub_eq_add_neg]
      rw [hcomp, Real.volume_preimage_mul_left (ne_of_gt h2pi), measure_preimage_add_right]
    rw [haff_vol, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _),
        abs_of_pos (inv_pos.mpr h2pi), inv_mul_eq_div]
  have hcov : ∀ f : ℝ → ℝ,
      (∫ θ in Set.Ioo (-Real.pi) Real.pi, f θ) =
        (2 * Real.pi) * ∫ x in Set.Ico (0 : ℝ) 1, f (aff x) := by
    intro f
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
        integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    have h1 := intervalIntegral.integral_comp_sub_right f Real.pi (a := (0 : ℝ)) (b := 2 * Real.pi)
    rw [zero_sub, show 2 * Real.pi - Real.pi = Real.pi by ring] at h1
    rw [← h1]
    have h2 := intervalIntegral.integral_comp_mul_left (f := fun t => f (t - Real.pi)) (c := 2 * Real.pi) (ne_of_gt h2pi) (a := (0 : ℝ)) (b := (1 : ℝ))
    rw [mul_zero, mul_one, smul_eq_mul] at h2
    have haff_rw : (fun x => f (aff x)) = fun x => f (2 * Real.pi * x - Real.pi) := rfl
    rw [haff_rw, h2]
    field_simp [ne_of_gt h2pi]
  have hLHS :
      (1 / (2 * Real.pi) ^ 2) *
        (∫ θ₁ in Set.Ioo (-Real.pi) Real.pi, ∫ θ₂ in Set.Ioo (-Real.pi) Real.pi,
          S.indicator (fun _ => (1 : ℝ)) θ₁ * T.indicator (fun _ => (1 : ℝ)) θ₂ *
            Real.exp (z * Real.cos (θ₁ - θ₂))) =
      ∫ x in Set.Ico (0 : ℝ) 1, ∫ y in Set.Ico (0 : ℝ) 1,
        E.indicator (fun _ => (1 : ℝ)) x * F.indicator (fun _ => (1 : ℝ)) y *
          Real.exp (z * Real.cos (2 * Real.pi * (x - y))) := by
    rw [hcov]
    simp_rw [hcov]
    rw [integral_const_mul]
    have hfac : (1 / (2 * Real.pi) ^ 2) * (2 * Real.pi * (2 * Real.pi *
        ∫ x in Set.Ico (0 : ℝ) 1, ∫ y in Set.Ico (0 : ℝ) 1,
          S.indicator (fun _ => (1 : ℝ)) (aff x) * T.indicator (fun _ => (1 : ℝ)) (aff y) *
            Real.exp (z * Real.cos (aff x - aff y)))) =
        ∫ x in Set.Ico (0 : ℝ) 1, ∫ y in Set.Ico (0 : ℝ) 1,
          S.indicator (fun _ => (1 : ℝ)) (aff x) * T.indicator (fun _ => (1 : ℝ)) (aff y) *
            Real.exp (z * Real.cos (aff x - aff y)) := by
      field_simp [ne_of_gt h2pi]
    rw [hfac, ← setIntegral_congr_set Ioo_ae_eq_Ico, ← setIntegral_congr_set Ioo_ae_eq_Ico]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
    rw [← setIntegral_congr_set Ioo_ae_eq_Ico, ← setIntegral_congr_set Ioo_ae_eq_Ico]
    refine setIntegral_congr_fun measurableSet_Ioo fun y hy => ?_
    have haff_diff : aff x - aff y = 2 * Real.pi * (x - y) := by dsimp only [aff]; ring
    rw [haff_diff]
    have hEx : x ∈ E ↔ aff x ∈ S := by simp [E, hx]
    have hFy : y ∈ F ↔ aff y ∈ T := by simp [F, hy]
    by_cases h1 : aff x ∈ S <;> by_cases h2 : aff y ∈ T
    · simp [h1, h2, hEx.mpr h1, hFy.mpr h2]
    · simp [h1, h2, hEx.mpr h1, mt hFy.mp h2]
    · simp [h1, h2, mt hEx.mp h1, hFy.mpr h2]
    · simp [h1, h2, mt hEx.mp h1, mt hFy.mp h2]
  rw [hLHS, ← hvol_map S hS_meas, ← hvol_map T hT_meas]
  exact circular_riesz_baernstein_pos hz hE_meas hF_meas hE_sub hF_sub

/-- **Circular Riesz–Baernstein Inequality on `(-π, π)` (Negative `-z ≤ 0`)**:
Directly compatible with `polarCoord.target = Ioi 0 ×ˢ Ioo (-π) π`. -/
theorem circular_riesz_Ioo_neg {z : ℝ} (hz : 0 ≤ z)
    {S T : Set ℝ} (hS_meas : MeasurableSet S) (hT_meas : MeasurableSet T) :
    psiVM (-z) ((volume.real (S ∩ Set.Ioo (-Real.pi) Real.pi)) / (2 * Real.pi))
               ((volume.real (T ∩ Set.Ioo (-Real.pi) Real.pi)) / (2 * Real.pi)) ≤
    (1 / (2 * Real.pi) ^ 2) *
      (∫ θ₁ in Set.Ioo (-Real.pi) Real.pi, ∫ θ₂ in Set.Ioo (-Real.pi) Real.pi,
        S.indicator (fun _ => (1 : ℝ)) θ₁ * T.indicator (fun _ => (1 : ℝ)) θ₂ *
          Real.exp ((-z) * Real.cos (θ₁ - θ₂))) := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  let aff : ℝ → ℝ := fun x => 2 * Real.pi * x - Real.pi
  let E : Set ℝ := (aff ⁻¹' S) ∩ Set.Ioo 0 1
  let F : Set ℝ := (aff ⁻¹' T) ∩ Set.Ioo 0 1
  have hE_meas : MeasurableSet E := (measurableSet_preimage (by fun_prop) hS_meas).inter measurableSet_Ioo
  have hF_meas : MeasurableSet F := (measurableSet_preimage (by fun_prop) hT_meas).inter measurableSet_Ioo
  have hE_sub : E ⊆ Set.Ico 0 1 := Set.inter_subset_right.trans Set.Ioo_subset_Ico_self
  have hF_sub : F ⊆ Set.Ico 0 1 := Set.inter_subset_right.trans Set.Ioo_subset_Ico_self
  have hvol_map : ∀ U : Set ℝ, MeasurableSet U →
      volume.real ((aff ⁻¹' U) ∩ Set.Ioo 0 1) = volume.real (U ∩ Set.Ioo (-Real.pi) Real.pi) / (2 * Real.pi) := by
    intro U _
    have hpre : aff ⁻¹' (U ∩ Set.Ioo (-Real.pi) Real.pi) = (aff ⁻¹' U) ∩ Set.Ioo 0 1 := by
      ext x; simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_Ioo, aff]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨h1, by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
      · rintro ⟨h1, h2, h3⟩; exact ⟨h1, by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
    rw [← hpre, Measure.real, Measure.real]
    have haff_vol : volume (aff ⁻¹' (U ∩ Set.Ioo (-Real.pi) Real.pi)) =
        ENNReal.ofReal |(2 * Real.pi)⁻¹| * volume (U ∩ Set.Ioo (-Real.pi) Real.pi) := by
      have hcomp : aff ⁻¹' (U ∩ Set.Ioo (-Real.pi) Real.pi) =
          (fun x => (2 * Real.pi) * x) ⁻¹' ((fun y => y + (-Real.pi)) ⁻¹' (U ∩ Set.Ioo (-Real.pi) Real.pi)) := by
        ext x; simp [aff, sub_eq_add_neg]
      rw [hcomp, Real.volume_preimage_mul_left (ne_of_gt h2pi), measure_preimage_add_right]
    rw [haff_vol, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _),
        abs_of_pos (inv_pos.mpr h2pi), inv_mul_eq_div]
  have hcov : ∀ f : ℝ → ℝ,
      (∫ θ in Set.Ioo (-Real.pi) Real.pi, f θ) =
        (2 * Real.pi) * ∫ x in Set.Ico (0 : ℝ) 1, f (aff x) := by
    intro f
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
        integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    have h1 := intervalIntegral.integral_comp_sub_right f Real.pi (a := (0 : ℝ)) (b := 2 * Real.pi)
    rw [zero_sub, show 2 * Real.pi - Real.pi = Real.pi by ring] at h1
    rw [← h1]
    have h2 := intervalIntegral.integral_comp_mul_left (f := fun t => f (t - Real.pi)) (c := 2 * Real.pi) (ne_of_gt h2pi) (a := (0 : ℝ)) (b := (1 : ℝ))
    rw [mul_zero, mul_one, smul_eq_mul] at h2
    have haff_rw : (fun x => f (aff x)) = fun x => f (2 * Real.pi * x - Real.pi) := rfl
    rw [haff_rw, h2]
    field_simp [ne_of_gt h2pi]
  have hRHS :
      (1 / (2 * Real.pi) ^ 2) *
        (∫ θ₁ in Set.Ioo (-Real.pi) Real.pi, ∫ θ₂ in Set.Ioo (-Real.pi) Real.pi,
          S.indicator (fun _ => (1 : ℝ)) θ₁ * T.indicator (fun _ => (1 : ℝ)) θ₂ *
            Real.exp ((-z) * Real.cos (θ₁ - θ₂))) =
      ∫ x in Set.Ico (0 : ℝ) 1, ∫ y in Set.Ico (0 : ℝ) 1,
        E.indicator (fun _ => (1 : ℝ)) x * F.indicator (fun _ => (1 : ℝ)) y *
          Real.exp ((-z) * Real.cos (2 * Real.pi * (x - y))) := by
    rw [hcov]
    simp_rw [hcov]
    rw [integral_const_mul]
    have hfac : (1 / (2 * Real.pi) ^ 2) * (2 * Real.pi * (2 * Real.pi *
        ∫ x in Set.Ico (0 : ℝ) 1, ∫ y in Set.Ico (0 : ℝ) 1,
          S.indicator (fun _ => (1 : ℝ)) (aff x) * T.indicator (fun _ => (1 : ℝ)) (aff y) *
            Real.exp ((-z) * Real.cos (aff x - aff y)))) =
        ∫ x in Set.Ico (0 : ℝ) 1, ∫ y in Set.Ico (0 : ℝ) 1,
          S.indicator (fun _ => (1 : ℝ)) (aff x) * T.indicator (fun _ => (1 : ℝ)) (aff y) *
            Real.exp ((-z) * Real.cos (aff x - aff y)) := by
      field_simp [ne_of_gt h2pi]
    rw [hfac, ← setIntegral_congr_set Ioo_ae_eq_Ico, ← setIntegral_congr_set Ioo_ae_eq_Ico]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
    rw [← setIntegral_congr_set Ioo_ae_eq_Ico, ← setIntegral_congr_set Ioo_ae_eq_Ico]
    refine setIntegral_congr_fun measurableSet_Ioo fun y hy => ?_
    have haff_diff : aff x - aff y = 2 * Real.pi * (x - y) := by dsimp only [aff]; ring
    rw [haff_diff]
    have hEx : x ∈ E ↔ aff x ∈ S := by simp [E, hx]
    have hFy : y ∈ F ↔ aff y ∈ T := by simp [F, hy]
    by_cases h1 : aff x ∈ S <;> by_cases h2 : aff y ∈ T
    · simp [h1, h2, hEx.mpr h1, hFy.mpr h2]
    · simp [h1, h2, hEx.mpr h1, mt hFy.mp h2]
    · simp [h1, h2, mt hEx.mp h1, hFy.mpr h2]
    · simp [h1, h2, mt hEx.mp h1, mt hFy.mp h2]
  rw [hRHS, ← hvol_map S hS_meas, ← hvol_map T hT_meas]
  exact circular_riesz_baernstein_neg hz hE_meas hF_meas hE_sub hF_sub

end PluralityStablest
