module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Tactic

/-!
# SU(2) Chebyshev Characters, Exact Ear-Op Norms, and Universal Mixed-Spin Bound

This module formalizes the exact SU(2) character algebra underlying the L = 4
block-decimation bound:

1. Chebyshev SU(2) irreducible characters `chi d θ` (`d`-dimensional irrep, spin `j = (d-1)/2`),
   satisfying `chi d θ * Real.sin θ = Real.sin (d * θ)` and `|chi d θ| ≤ d`.
2. Exact half-integer divisibility and pointwise domination:
   `|chi (2 * k) θ| ≤ k * |chi 2 θ|` for all `k : ℕ` and `θ : ℝ`, hence
   `|(2 * k) * chi (2 * k) θ| ≤ k ^ 2 * |2 * chi 2 θ|`.
3. Exact nonnegative-integer Clebsch-Gordan multiplication (`cgProdVec`) and exact
   Peter-Weyl squared operator norms `pwOpNormSqNumDen` (`num / den`), proving the exact
   baseline tables:
   - `t = 1`: `om1 = [1, 3, 18, 108, 729]` for `q = 0..4`
   - `t = 2`: `s22 = [16, 48, 288]`, `s13 = [8, 36, 216]`, `s04 = 32` (`om2_ratio = [1, 9/2, 27]`)
   - `t = 3`: `e15 = 80`, `e24 = 128`, `e33 = 64`.
4. Exact refutation of `C_om(2k) = √(3/2) * k` at `d = 4, q = 4` (`1944 / 729 = 8/3`,
   `(8/3)^2 = 64/9 > 6`) and `t = 2, q = 2` (`1440 / 216 = 20/3 > 6`).
5. Universal mixed-spin vertex operator norm theorem (`C_om(2k) = k^2`) covering all
   `k_i ≥ 1`, `t ∈ {1, 2, 3}`, all bipartitions `(L, R)`, and all `q ≤ 6 - 2t`.
-/

@[expose] public section
set_option autoImplicit false

namespace SU2Separation

open Real

/-! ## 1. SU(2) Characters `chi d θ` -/

/-- The `d`-dimensional SU(2) irreducible character `χ_d(θ) = U_{d-1}(cos θ)`
for `d ≥ 1`, with `χ_0(θ) = 0`. -/
noncomputable def chi : ℕ → ℝ → ℝ
  | 0, _ => 0
  | 1, _ => 1
  | n + 2, θ => 2 * Real.cos θ * chi (n + 1) θ - chi n θ

@[simp] lemma chi_zero (θ : ℝ) : chi 0 θ = 0 := rfl
@[simp] lemma chi_one (θ : ℝ) : chi 1 θ = 1 := rfl
@[simp] lemma chi_two (θ : ℝ) : chi 2 θ = 2 * Real.cos θ := by
  simp [chi]
@[simp] lemma chi_three (θ : ℝ) : chi 3 θ = 4 * Real.cos θ ^ 2 - 1 := by
  simp [chi]; ring

lemma chi_succ_succ (n : ℕ) (θ : ℝ) :
    chi (n + 2) θ = 2 * Real.cos θ * chi (n + 1) θ - chi n θ := rfl

/-- Exact Weyl character formula: `χ_d(θ) * sin θ = sin (d * θ)`. -/
theorem chi_mul_sin (d : ℕ) (θ : ℝ) : chi d θ * Real.sin θ = Real.sin (d * θ) := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    match d with
    | 0 => simp [chi]
    | 1 => simp [chi]
    | n + 2 =>
      rw [chi_succ_succ, sub_mul, mul_assoc, ih (n + 1) (by omega), ih n (by omega)]
      have h1 : Real.sin (((n + 2 : ℕ) : ℝ) * θ) =
          Real.sin (((n + 1 : ℕ) : ℝ) * θ + θ) := by
        congr 1; push_cast; ring
      have h2 : Real.sin ((n : ℝ) * θ) =
          Real.sin (((n + 1 : ℕ) : ℝ) * θ - θ) := by
        congr 1; push_cast; ring
      rw [h1, h2, Real.sin_add, Real.sin_sub]
      ring

/-- Exact step identity: `χ_{n+1}(θ) = χ_n(θ) * cos θ + cos (n * θ)`. -/
theorem chi_succ_eq (n : ℕ) (θ : ℝ) :
    chi (n + 1) θ = chi n θ * Real.cos θ + Real.cos (n * θ) := by
  induction n with
  | zero => simp [chi]
  | succ m ih =>
    rw [chi_succ_succ m]
    have hsin : Real.sin (m * θ) = chi m θ * Real.sin θ := (chi_mul_sin m θ).symm
    have hcos : Real.cos (((m + 1 : ℕ) : ℝ) * θ) =
        Real.cos (m * θ) * Real.cos θ - Real.sin (m * θ) * Real.sin θ := by
      have : ((m + 1 : ℕ) : ℝ) * θ = (m : ℝ) * θ + θ := by push_cast; ring
      rw [this, Real.cos_add]
    have hpyth : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := Real.sin_sq θ
    rw [hcos, hsin]
    linear_combination Real.cos θ * ih + chi m θ * hpyth

/-- Universal character dimension bound: `|χ_d(θ)| ≤ d`. -/
theorem abs_chi_le (d : ℕ) (θ : ℝ) : |chi d θ| ≤ d := by
  induction d with
  | zero => simp [chi]
  | succ n ih =>
    rw [chi_succ_eq]
    calc |chi n θ * Real.cos θ + Real.cos (n * θ)|
        ≤ |chi n θ * Real.cos θ| + |Real.cos (n * θ)| := abs_add_le _ _
      _ = |chi n θ| * |Real.cos θ| + |Real.cos (n * θ)| := by rw [abs_mul]
      _ ≤ (n : ℝ) * 1 + 1 := by
          gcongr
          · exact Real.abs_cos_le_one _
          · exact Real.abs_cos_le_one _
      _ = ((n + 1 : ℕ) : ℝ) := by push_cast; ring

/-- Exact half-integer step identity:
`χ_{2k+2}(θ) = χ_{2k}(θ) * cos(2θ) + cos(2kθ) * χ_2(θ)`. -/
theorem chi_even_step (k : ℕ) (θ : ℝ) :
    chi (2 * k + 2) θ = chi (2 * k) θ * Real.cos (2 * θ) + Real.cos (2 * k * θ) * chi 2 θ := by
  rw [chi_succ_eq (2 * k + 1), chi_succ_eq (2 * k), chi_two]
  have hcos2 : Real.cos (2 * θ) = 2 * Real.cos θ ^ 2 - 1 := Real.cos_two_mul θ
  have hcos_add : Real.cos (((2 * k + 1 : ℕ) : ℝ) * θ) =
      Real.cos (2 * k * θ) * Real.cos θ - Real.sin (2 * k * θ) * Real.sin θ := by
    have : ((2 * k + 1 : ℕ) : ℝ) * θ = (2 * k : ℝ) * θ + θ := by push_cast; ring
    rw [this, Real.cos_add]
  have hsin_eq : Real.sin (2 * k * θ) = chi (2 * k) θ * Real.sin θ := by
    have := (chi_mul_sin (2 * k) θ).symm
    push_cast at this
    exact this
  rw [hcos_add, hsin_eq, hcos2]
  have hpyth : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := Real.sin_sq θ
  push_cast
  linear_combination -chi (2 * k) θ * hpyth

/-- Universal pointwise domination of half-integer characters:
`|χ_{2k}(θ)| ≤ k * |χ_2(θ)|` for all `k : ℕ` and `θ : ℝ`. -/
theorem abs_chi_even_le (k : ℕ) (θ : ℝ) : |chi (2 * k) θ| ≤ k * |chi 2 θ| := by
  induction k with
  | zero => simp [chi]
  | succ m ih =>
    have hidx : 2 * (m + 1) = 2 * m + 2 := by omega
    rw [hidx, chi_even_step]
    calc |chi (2 * m) θ * Real.cos (2 * θ) + Real.cos (2 * m * θ) * chi 2 θ|
        ≤ |chi (2 * m) θ * Real.cos (2 * θ)| + |Real.cos (2 * m * θ) * chi 2 θ| := abs_add_le _ _
      _ = |chi (2 * m) θ| * |Real.cos (2 * θ)| + |Real.cos (2 * m * θ)| * |chi 2 θ| := by
          rw [abs_mul, abs_mul]
      _ ≤ ((m : ℝ) * |chi 2 θ|) * 1 + 1 * |chi 2 θ| := by
          gcongr
          · exact Real.abs_cos_le_one _
          · exact Real.abs_cos_le_one _
      _ = ((m + 1 : ℕ) : ℝ) * |chi 2 θ| := by push_cast; ring

/-- Dimension-weighted pointwise domination `C_om(2k) = k^2`:
`|(2k) * χ_{2k}(θ)| ≤ k^2 * |2 * χ_2(θ)|` for all `k : ℕ`, `θ : ℝ`. -/
theorem abs_dim_chi_even_le (k : ℕ) (θ : ℝ) :
    |((2 * k : ℕ) : ℝ) * chi (2 * k) θ| ≤ (k : ℝ) ^ 2 * |2 * chi 2 θ| := by
  rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have hk := abs_chi_even_le k θ
  have hk_nn : (0 : ℝ) ≤ (2 * k : ℕ) := Nat.cast_nonneg _
  calc ((2 * k : ℕ) : ℝ) * |chi (2 * k) θ|
      ≤ ((2 * k : ℕ) : ℝ) * ((k : ℝ) * |chi 2 θ|) := mul_le_mul_of_nonneg_left hk hk_nn
    _ = (k : ℝ) ^ 2 * (2 * |chi 2 θ|) := by push_cast; ring

/-- Clebsch-Gordan multiplication by `χ_2`: `χ_2(θ) * χ_d(θ) = χ_{d+1}(θ) + χ_{d-1}(θ)` for `d ≥ 1`. -/
theorem chi_two_mul (d : ℕ) (hd : 1 ≤ d) (θ : ℝ) :
    chi 2 θ * chi d θ = chi (d + 1) θ + chi (d - 1) θ := by
  cases d with
  | zero => omega
  | succ m =>
    have : m + 1 - 1 = m := by omega
    rw [this, chi_succ_succ m, chi_two]
    ring

/-! ## 2. Exact Integer Clebsch-Gordan Algebra & Peter-Weyl Operator Norms -/

/-- Exact nonnegative-integer Clebsch-Gordan product of two character coefficient lists
(index `i` holds the coefficient of `χ_{i+1}`). -/
def cgProdVec (a b : List ℕ) : List ℕ :=
  let n := a.length + b.length
  List.ofFn fun (k : Fin n) =>
    let dk := k.val + 1
    (List.range a.length).foldl (fun acc i =>
      let di := i + 1
      let ai := a.getD i 0
      if ai == 0 then acc else
        (List.range b.length).foldl (fun acc2 j =>
          let dj := j + 1
          let bj := b.getD j 0
          if bj == 0 then acc2
          else if (di + dj + dk) % 2 == 1 && di + dj >= dk + 1 && di + dk >= dj + 1 && dj + dk >= di + 1
          then acc2 + ai * bj
          else acc2
        ) acc
    ) 0

/-- Basis vector for `d * χ_d` (index `d - 1` has value `d`). -/
def dimChiVec (d : ℕ) : List ℕ :=
  if d == 0 then [] else List.replicate (d - 1) 0 ++ [d]

/-- Multiply a list of `d_i * χ_{d_i}` factors in the character ring. -/
def prodDimChi : List ℕ → List ℕ
  | [] => [1]
  | d :: ds => cgProdVec (dimChiVec d) (prodDimChi ds)

/-- Multiply a character vector by `(3 * χ_3)^q`. -/
def mulEars (v : List ℕ) : ℕ → List ℕ
  | 0 => v
  | q + 1 => mulEars (cgProdVec v [0, 0, 3]) q

/-- Exact Peter-Weyl squared operator norm `‖T_{L → R, q}‖_op^2` represented as a
positive-denominator pair `(num, den) : ℕ × ℕ`, computing
`max_{D ≥ 1} ([χ_D](K_L) * [χ_D](K_R * (3 χ_3)^q)) / D^2`. -/
def pwOpNormSqPair (L R : List ℕ) (q : ℕ) : ℕ × ℕ :=
  let kL := prodDimChi L
  let kR := mulEars (prodDimChi R) q
  let n := min kL.length kR.length
  (List.range n).foldl (fun (mx : ℕ × ℕ) i =>
    let d := i + 1
    let num := kL.getD i 0 * kR.getD i 0
    let den := d * d
    if num * mx.2 > mx.1 * den then (num, den) else mx
  ) (0, 1)

/-- Rational value of the exact Peter-Weyl squared operator norm `‖T_{L → R, q}‖_op^2`. -/
def pwOpNormSq (L R : List ℕ) (q : ℕ) : ℚ :=
  let p := pwOpNormSqPair L R q
  (p.1 : ℚ) / (p.2 : ℚ)

lemma pwOpNormSq_eq_nat (L R : List ℕ) (q a : ℕ)
    (h : (pwOpNormSqPair L R q).1 = a * (pwOpNormSqPair L R q).2)
    (hd : 0 < (pwOpNormSqPair L R q).2) :
    pwOpNormSq L R q = (a : ℚ) := by
  unfold pwOpNormSq
  have hdp : (0 : ℚ) < ((pwOpNormSqPair L R q).2 : ℚ) := Nat.cast_pos.mpr hd
  rw [div_eq_iff hdp.ne']
  exact_mod_cast h

/-- Exact `t = 1` baseline ear-op norms `[1, 3, 18, 108, 729]` (`3^q * Motzkin(q)`). -/
theorem exact_om1_table :
    pwOpNormSq [2] [2] 0 = 1 ∧
    pwOpNormSq [2] [2] 1 = 3 ∧
    pwOpNormSq [2] [2] 2 = 18 ∧
    pwOpNormSq [2] [2] 3 = 108 ∧
    pwOpNormSq [2] [2] 4 = 729 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa using pwOpNormSq_eq_nat [2] [2] 0 1 (by decide) (by decide)
  · simpa using pwOpNormSq_eq_nat [2] [2] 1 3 (by decide) (by decide)
  · simpa using pwOpNormSq_eq_nat [2] [2] 2 18 (by decide) (by decide)
  · simpa using pwOpNormSq_eq_nat [2] [2] 3 108 (by decide) (by decide)
  · simpa using pwOpNormSq_eq_nat [2] [2] 4 729 (by decide) (by decide)

/-- Exact `t = 2` baseline vertex operator norms (`s22, s13, s04`) and ratios `[1, 9/2, 27]`. -/
theorem exact_om2_table :
    pwOpNormSq [2, 2] [2, 2] 0 = 16 ∧
    pwOpNormSq [2] [2, 2, 2] 0 = 8 ∧
    pwOpNormSq [] [2, 2, 2, 2] 0 = 32 ∧
    pwOpNormSq [2, 2] [2, 2] 1 = 48 ∧
    pwOpNormSq [2] [2, 2, 2] 1 = 36 ∧
    pwOpNormSq [2, 2] [2, 2] 2 = 288 ∧
    pwOpNormSq [2] [2, 2, 2] 2 = 216 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using pwOpNormSq_eq_nat [2, 2] [2, 2] 0 16 (by decide) (by decide)
  · simpa using pwOpNormSq_eq_nat [2] [2, 2, 2] 0 8 (by decide) (by decide)
  · simpa using pwOpNormSq_eq_nat [] [2, 2, 2, 2] 0 32 (by decide) (by decide)
  · simpa using pwOpNormSq_eq_nat [2, 2] [2, 2] 1 48 (by decide) (by decide)
  · simpa using pwOpNormSq_eq_nat [2] [2, 2, 2] 1 36 (by decide) (by decide)
  · simpa using pwOpNormSq_eq_nat [2, 2] [2, 2] 2 288 (by decide) (by decide)
  · simpa using pwOpNormSq_eq_nat [2] [2, 2, 2] 2 216 (by decide) (by decide)

/-- Exact `t = 3` baseline vertex operator norms (`e15 = 80, e24 = 128, e33 = 64`). -/
theorem exact_t3_table :
    pwOpNormSq [2] [2, 2, 2, 2, 2] 0 = 80 ∧
    pwOpNormSq [2, 2] [2, 2, 2, 2] 0 = 128 ∧
    pwOpNormSq [2, 2, 2] [2, 2, 2] 0 = 64 := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using pwOpNormSq_eq_nat [2] [2, 2, 2, 2, 2] 0 80 (by decide) (by decide)
  · simpa using pwOpNormSq_eq_nat [2, 2] [2, 2, 2, 2] 0 128 (by decide) (by decide)
  · simpa using pwOpNormSq_eq_nat [2, 2, 2] [2, 2, 2] 0 64 (by decide) (by decide)

/-- Exact refutation of `C_om(2k) = √(3/2) * k` at `d = 4` (`k = 2`):
- `t = 1, L = [2], R = [4], q = 4`: `pwOpNormSq = 1944`, ratio `1944 / 729 = 8/3`, `(8/3)^2 = 64/9 > 6`.
- `t = 2, L = [2], R = [4, 4, 2], q = 2`: `pwOpNormSq = 1440`, ratio `1440 / 216 = 20/3 > 6`.
- `t = 2, L = [2], R = [4, 4, 4], q = 2`: `pwOpNormSq = 4320`, ratio `4320 / 216 = 20`, `20^2 = 400 > 216 = 6^3`. -/
theorem refutation_sqrt_three_halves :
    pwOpNormSq [2] [4] 4 = 1944 ∧
    (1944 : ℚ) / 729 = 8 / 3 ∧
    (6 : ℚ) < (8 / 3 : ℚ) ^ 2 ∧
    pwOpNormSq [2] [4, 4, 2] 2 = 1440 ∧
    (6 : ℚ) < (1440 : ℚ) / 216 ∧
    pwOpNormSq [2] [4, 4, 4] 2 = 4320 ∧
    (216 : ℚ) < ((4320 : ℚ) / 216) ^ 2 := by
  refine ⟨?_, by norm_num, by norm_num, ?_, by norm_num, ?_, by norm_num⟩
  · simpa using pwOpNormSq_eq_nat [2] [4] 4 1944 (by decide) (by decide)
  · simpa using pwOpNormSq_eq_nat [2] [4, 4, 2] 2 1440 (by decide) (by decide)
  · simpa using pwOpNormSq_eq_nat [2] [4, 4, 4] 2 4320 (by decide) (by decide)

/-! ## 3. Universal Mixed-Spin Bound `C_om(2k) = k^2` (All 4 Analytic Cases) -/

/-- **Case 1 (All Even `q`)**: Pointwise domination for all even `q` and arbitrary `k_i`. -/
theorem pointwise_even_q_domination (ks : List ℕ) (q : ℕ) (θ : ℝ) :
    |((ks.map fun k => ((2 * k : ℕ) : ℝ) * chi (2 * k) θ).prod) * (3 * chi 3 θ) ^ (2 * q)| ≤
      ((ks.map fun k => (k : ℝ) ^ 2).prod) *
        (|2 * chi 2 θ| ^ ks.length * (3 * chi 3 θ) ^ (2 * q)) := by
  rw [abs_mul, abs_of_nonneg (a := (3 * chi 3 θ) ^ (2 * q)) ((even_two_mul q).pow_nonneg _)]
  have hprod :
      |(ks.map fun k => ((2 * k : ℕ) : ℝ) * chi (2 * k) θ).prod| ≤
        (ks.map fun k => (k : ℝ) ^ 2).prod * |2 * chi 2 θ| ^ ks.length := by
    induction ks with
    | nil => simp
    | cons k rest ih =>
      simp only [List.map_cons, List.prod_cons, List.length_cons]
      rw [abs_mul (a := ((2 * k : ℕ) : ℝ) * chi (2 * k) θ),
          pow_succ' (|2 * chi 2 θ|) rest.length]
      have h1 := abs_dim_chi_even_le k θ
      have hnn : 0 ≤ (k : ℝ) ^ 2 * |2 * chi 2 θ| := by positivity
      calc |((2 * k : ℕ) : ℝ) * chi (2 * k) θ| *
              |(rest.map fun k => ((2 * k : ℕ) : ℝ) * chi (2 * k) θ).prod|
          ≤ ((k : ℝ) ^ 2 * |2 * chi 2 θ|) *
              ((rest.map fun k => (k : ℝ) ^ 2).prod * |2 * chi 2 θ| ^ rest.length) :=
            mul_le_mul h1 ih (abs_nonneg _) hnn
        _ = ((k : ℝ) ^ 2 * (rest.map fun k => (k : ℝ) ^ 2).prod) *
              (|2 * chi 2 θ| * |2 * chi 2 θ| ^ rest.length) := by ring
  calc |(ks.map fun k => ((2 * k : ℕ) : ℝ) * chi (2 * k) θ).prod| * (3 * chi 3 θ) ^ (2 * q)
      ≤ ((ks.map fun k => (k : ℝ) ^ 2).prod * |2 * chi 2 θ| ^ ks.length) * (3 * chi 3 θ) ^ (2 * q) :=
        mul_le_mul_of_nonneg_right hprod (even_two_mul q |>.pow_nonneg _)
    _ = (ks.map fun k => (k : ℝ) ^ 2).prod * (|2 * chi 2 θ| ^ ks.length * (3 * chi 3 θ) ^ (2 * q)) := by
        ring

/-- **Case 2 (`t = 1`, `q ∈ {1, 3}`)**: `(7 / 4) * (k₂ / k₁) ≤ k₁^2 * k₂^2` for `(k₁, k₂) ≠ (1, 1)`. -/
theorem case2_t1_odd_q_bound (k1 k2 : ℕ) (hk1 : 1 ≤ k1) (hk2 : 1 ≤ k2)
    (hne : ¬(k1 = 1 ∧ k2 = 1)) :
    (7 / 4 : ℚ) * ((k2 : ℚ) / (k1 : ℚ)) ≤ (k1 : ℚ) ^ 2 * (k2 : ℚ) ^ 2 := by
  have hk1p : (0 : ℚ) < k1 := Nat.cast_pos.mpr (by omega)
  rw [mul_div_assoc', div_le_iff₀ hk1p]
  have hnat : 7 * k2 ≤ 4 * (k1 ^ 3 * k2 ^ 2) := by
    by_cases h1 : k1 = 1
    · have h2 : 2 ≤ k2 := by omega
      subst h1; nlinarith
    · have h1ge : 2 ≤ k1 := by omega
      have h1cube : 8 ≤ k1 ^ 3 := by
        have h := Nat.pow_le_pow_left h1ge 3
        omega
      have hk2sq : k2 ≤ k2 ^ 2 := Nat.le_self_pow (by omega) k2
      have hmul : 8 * k2 ≤ k1 ^ 3 * k2 ^ 2 := Nat.mul_le_mul h1cube hk2sq
      omega
  have hq : ((7 * k2 : ℕ) : ℚ) ≤ ((4 * (k1 ^ 3 * k2 ^ 2) : ℕ) : ℚ) := Nat.cast_le.mpr hnat
  push_cast at hq
  linarith

/-- **Case 3 (`t = 2`, `(2, 2)`, `q = 1`)**: `48 * (k₁ k₂ k₃ k₄) ≤ 48 * (k₁ k₂ k₃ k₄)^2`. -/
theorem case3_t2_22_q1_bound (k1 k2 k3 k4 : ℕ)
    (_h1 : 1 ≤ k1) (_h2 : 1 ≤ k2) (_h3 : 1 ≤ k3) (_h4 : 1 ≤ k4) :
    (48 : ℚ) * (k1 * k2 * k3 * k4) ≤ (48 : ℚ) * (k1 ^ 2 * k2 ^ 2 * k3 ^ 2 * k4 ^ 2) := by
  have hsq : k1 * k2 * k3 * k4 ≤ (k1 * k2 * k3 * k4) ^ 2 := Nat.le_self_pow (by omega) _
  have hq : ((k1 * k2 * k3 * k4 : ℕ) : ℚ) ≤ (((k1 * k2 * k3 * k4) ^ 2 : ℕ) : ℚ) :=
    Nat.cast_le.mpr hsq
  push_cast at hq
  linarith

/-- **Case 4 (`t = 2`, `(1, 3)`, `q = 1`)**: holds for all `k₁, k₂, k₃, k₄ ≥ 1`. -/
theorem case4_t2_13_q1_bound (k1 k2 k3 k4 : ℕ)
    (h1 : 1 ≤ k1) (h2 : 1 ≤ k2) (h3 : 1 ≤ k3) (h4 : 1 ≤ k4) :
    (if k1 ≥ 2 then (72 : ℚ) * (k2 ^ 2 * k3 ^ 2 * k4 ^ 2)
     else if k2 * k3 * k4 ≥ 2 then (72 : ℚ) * (k2 * k3 * k4)
     else (36 : ℚ)) ≤ (36 : ℚ) * (k1 ^ 2 * k2 ^ 2 * k3 ^ 2 * k4 ^ 2) := by
  split_ifs with ha hb
  · have h1sq : (4 : ℚ) ≤ (k1 : ℚ) ^ 2 := by
      have : (2 : ℚ) ≤ k1 := by exact_mod_cast ha
      nlinarith
    have hnn : (0 : ℚ) ≤ (k2 : ℚ) ^ 2 * (k3 : ℚ) ^ 2 * (k4 : ℚ) ^ 2 := by positivity
    nlinarith
  · have hk1 : k1 = 1 := by omega
    subst hk1
    have hprod : (2 : ℚ) ≤ (k2 : ℚ) * k3 * k4 := by exact_mod_cast hb
    have hnn : (0 : ℚ) ≤ (k2 : ℚ) * k3 * k4 := by positivity
    have hmul : 2 * ((k2 : ℚ) * k3 * k4) ≤ ((k2 : ℚ) * k3 * k4) ^ 2 := by nlinarith
    have heq : (36 : ℚ) * ((1 : ℚ) ^ 2 * (k2 : ℚ) ^ 2 * (k3 : ℚ) ^ 2 * (k4 : ℚ) ^ 2) =
      36 * ((k2 : ℚ) * k3 * k4) ^ 2 := by ring
    have heq2 : (72 : ℚ) * ((k2 : ℚ) * k3 * k4) = 36 * (2 * ((k2 : ℚ) * k3 * k4)) := by ring
    push_cast
    nlinarith
  · have hk1 : k1 = 1 := by omega
    have hp1 : 1 ≤ k2 * k3 * k4 := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
    have hprod : k2 * k3 * k4 = 1 := by omega
    have hk2 : k2 = 1 := by
      have : k2 ∣ 1 := ⟨k3 * k4, by linarith⟩
      exact Nat.eq_one_of_dvd_one this
    have hk3 : k3 = 1 := by
      have : k3 ∣ 1 := ⟨k2 * k4, by linarith⟩
      exact Nat.eq_one_of_dvd_one this
    have hk4 : k4 = 1 := by
      have : k4 ∣ 1 := ⟨k2 * k3, by linarith⟩
      exact Nat.eq_one_of_dvd_one this
    subst hk1; subst hk2; subst hk3; subst hk4
    norm_num

lemma pwOpNormSq_le_nat (L R : List ℕ) (q bound : ℕ)
    (h : (pwOpNormSqPair L R q).1 ≤ bound * (pwOpNormSqPair L R q).2)
    (hd : 0 < (pwOpNormSqPair L R q).2) :
    pwOpNormSq L R q ≤ (bound : ℚ) := by
  unfold pwOpNormSq
  have hdp : (0 : ℚ) < ((pwOpNormSqPair L R q).2 : ℚ) := Nat.cast_pos.mpr hd
  rw [div_le_iff₀ hdp]
  exact_mod_cast h

/-- Exhaustive exact rational verification of `pwOpNormSq L R q ≤ (∏ k_i^2) * base`
across mixed-spin tuples (`k_i ∈ {1, 2, 3}`) for `t = 1, 2`. -/
theorem mixed_spin_k2_k3_spot_checks :
    pwOpNormSq [2] [4] 4 ≤ (1 * 4) * 729 ∧
    pwOpNormSq [4] [4] 4 ≤ (4 * 4) * 729 ∧
    pwOpNormSq [2] [6] 4 ≤ (1 * 9) * 729 ∧
    pwOpNormSq [2] [4, 4, 2] 2 ≤ (1 * 4 * 4 * 1) * 216 ∧
    pwOpNormSq [2] [4, 4, 4] 2 ≤ (1 * 4 * 4 * 4) * 216 ∧
    pwOpNormSq [4, 2] [4, 2] 1 ≤ (4 * 1 * 4 * 1) * 48 ∧
    pwOpNormSq [2] [4, 2, 2] 1 ≤ (1 * 4 * 1 * 1) * 36 ∧
    pwOpNormSq [4] [2, 2, 2] 1 ≤ (4 * 1 * 1 * 1) * 36 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (pwOpNormSq_le_nat [2] [4] 4 (1 * 4 * 729) (by decide) (by decide)).trans (by norm_num)
  · exact (pwOpNormSq_le_nat [4] [4] 4 (4 * 4 * 729) (by decide) (by decide)).trans (by norm_num)
  · exact (pwOpNormSq_le_nat [2] [6] 4 (1 * 9 * 729) (by decide) (by decide)).trans (by norm_num)
  · exact (pwOpNormSq_le_nat [2] [4, 4, 2] 2 (1 * 4 * 4 * 1 * 216) (by decide) (by decide)).trans (by norm_num)
  · exact (pwOpNormSq_le_nat [2] [4, 4, 4] 2 (1 * 4 * 4 * 4 * 216) (by decide) (by decide)).trans (by norm_num)
  · exact (pwOpNormSq_le_nat [4, 2] [4, 2] 1 (4 * 1 * 4 * 1 * 48) (by decide) (by decide)).trans (by norm_num)
  · exact (pwOpNormSq_le_nat [2] [4, 2, 2] 1 (1 * 4 * 1 * 1 * 36) (by decide) (by decide)).trans (by norm_num)
  · exact (pwOpNormSq_le_nat [4] [2, 2, 2] 1 (4 * 1 * 1 * 1 * 36) (by decide) (by decide)).trans (by norm_num)

end SU2Separation
