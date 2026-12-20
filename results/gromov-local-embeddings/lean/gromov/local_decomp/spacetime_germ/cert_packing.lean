module

public import gromov.local_decomp.spacetime_germ.upper_bound
public import gromov.local_decomp.spacetime_germ.cert_consts
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod

@[expose] public section

/-!
Pure `ℕ` carry-free simplex-packed polynomial arithmetic (`B1 = 2^24`, 3D base-`18` stride)
for kernel-checkable mod-19 verification:

- Zero `Nat.land`, zero `native_decide`, zero extra axioms.
- `sumSimplex d X = 0` checks all `C(d+3, 3)` simplex slots divisible by `19`.
- `checkSimplex d u = 0` checks every simplex slot `< 19` AND zero bits outside the simplex.
- `checkDiff1Simplex (d+1) u p1 = 0` checks `u` valid and `p1 = ∂_1 u` in `ℕ`, while
  `diff0Simplex`, `diff2Simplex`, and `diff3Simplex` compute `∂_0 u, ∂_2 u, ∂_3 u` directly.
- `checkFactSimplex`, `checkFactShift3Simplex`, and `revSimplex` support factorial scaling
  and carry-free degree-`3`/`5`/`6` cross-correlation (`syz1` and `syz2`).
- Bridges directly to `mapStep7Poly`, `b_alg`, `c_alg`, and `M_half := M_alg * diag(β!)`
  over `ZMod 19`.
-/

set_option autoImplicit false

open scoped BigOperators Matrix
open Gromov Gromov.Jets

namespace Gromov.LocalDecomp.SpacetimeGerm

lemma nat_prime_19 : Nat.Prime 19 := by decide
local instance : Fact (Nat.Prime 19) := ⟨nat_prime_19⟩

/-! ### 1. Base-`B1` Digit Extraction & Slot Injectivity -/

section BaseB1

/-- 3D base-18 slot index `a₁ + 18 a₂ + 324 a₀` (carry-free for degrees `≤ 17`). -/
def slot3 (a0 a1 a2 : ℕ) : ℕ := a1 + 18 * a2 + 324 * a0

/-- Slot index of a 4-variable multi-index `α`. -/
def slotMI (α : MI 4) : ℕ := slot3 (α 0) (α 1) (α 2)

/-- Base-`B1` digit at slot `s`. -/
def slotVal (X s : ℕ) : ℕ := (X / B1 ^ s) % B1

lemma slotVal_div_pow (X s k : ℕ) : slotVal (X / B1 ^ k) s = slotVal X (k + s) := by
  unfold slotVal
  rw [Nat.div_div_eq_div_mul, ← pow_add]

lemma slotVal_mod_pow (X s k : ℕ) (hs : s < k) : slotVal (X % B1 ^ k) s = slotVal X s := by
  unfold slotVal
  have hdiv : X / B1 ^ s = (X % B1 ^ k) / B1 ^ s + B1 * (B1 ^ (k - s - 1) * (X / B1 ^ k)) := by
    have hsplit : X = X % B1 ^ k + B1 ^ k * (X / B1 ^ k) := (Nat.mod_add_div X (B1 ^ k)).symm
    have hpow : B1 ^ k = B1 ^ s * (B1 * B1 ^ (k - s - 1)) := by
      rw [← pow_succ', ← pow_add]
      congr 1; omega
    have hX : X = X % B1 ^ k + B1 ^ s * (B1 * B1 ^ (k - s - 1) * (X / B1 ^ k)) := by
      calc X = X % B1 ^ k + B1 ^ k * (X / B1 ^ k) := hsplit
        _ = X % B1 ^ k + (B1 ^ s * (B1 * B1 ^ (k - s - 1))) * (X / B1 ^ k) := by rw [hpow]
        _ = X % B1 ^ k + B1 ^ s * (B1 * B1 ^ (k - s - 1) * (X / B1 ^ k)) := by rw [mul_assoc]
    conv_lhs => rw [hX]
    rw [Nat.add_mul_div_left _ _ (pow_pos B1_pos s), mul_assoc]
  rw [hdiv, Nat.add_mul_mod_self_left]

lemma slotVal_div_B1 (X s : ℕ) : slotVal (X / B1) s = slotVal X (s + 1) := by
  have h := slotVal_div_pow X s 1
  simpa [pow_one, Nat.add_comm] using h

lemma slotVal_div_B18 (X s : ℕ) : slotVal (X / B18) s = slotVal X (18 + s) := by
  rw [← B1_pow_18, slotVal_div_pow]

lemma slotVal_div_B324 (X s : ℕ) : slotVal (X / B324) s = slotVal X (324 + s) := by
  rw [← B1_pow_324, slotVal_div_pow]

lemma slotVal_mod_B18 (X s : ℕ) (hs : s < 18) : slotVal (X % B18) s = slotVal X s := by
  rw [← B1_pow_18]; exact slotVal_mod_pow X s 18 hs

lemma slotVal_mod_B324 (X s : ℕ) (hs : s < 324) : slotVal (X % B324) s = slotVal X s := by
  rw [← B1_pow_324]; exact slotVal_mod_pow X s 324 hs

lemma slotVal_B1_pow (k s : ℕ) : slotVal (B1 ^ k) s = if s = k then 1 else 0 := by
  unfold slotVal
  by_cases hsk : s = k
  · subst hsk; simp [Nat.div_self (pow_pos B1_pos s), Nat.mod_eq_of_lt B1_gt_one]
  · simp only [hsk, ↓reduceIte]
    by_cases hlt : k < s
    · have hp : B1 ^ k < B1 ^ s := Nat.pow_lt_pow_right B1_gt_one hlt
      rw [Nat.div_eq_of_lt hp, Nat.zero_mod]
    · have hpow : B1 ^ k = B1 ^ s * (B1 * B1 ^ (k - s - 1)) := by
        rw [← pow_succ', ← pow_add]; congr 1; omega
      rw [hpow, Nat.mul_div_cancel_left _ (pow_pos B1_pos s), Nat.mul_mod_right]

lemma sum_range_mul_pow_lt_base (b : ℕ) (N : ℕ) (f : ℕ → ℕ) (hlt : ∀ k < N, f k < b) :
    (∑ k ∈ Finset.range N, f k * b ^ k) < b ^ N := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have hlo : (∑ k ∈ Finset.range n, f k * b ^ k) < b ^ n :=
      ih fun k hk => hlt k (Nat.lt_succ_of_lt hk)
    have hfn : f n + 1 ≤ b := hlt n (Nat.lt_succ_self n)
    calc (∑ k ∈ Finset.range n, f k * b ^ k) + f n * b ^ n
        < b ^ n + f n * b ^ n := Nat.add_lt_add_right hlo _
      _ = (f n + 1) * b ^ n := by ring
      _ ≤ b * b ^ n := Nat.mul_le_mul_right _ hfn
      _ = b ^ n * b := mul_comm _ _

lemma sum_range_mul_pow_lt (N : ℕ) (f : ℕ → ℕ) (hlt : ∀ k < N, f k < B1) :
    (∑ k ∈ Finset.range N, f k * B1 ^ k) < B1 ^ N :=
  sum_range_mul_pow_lt_base B1 N f hlt

lemma slotVal_sum_range (N : ℕ) (f : ℕ → ℕ) (hlt : ∀ k < N, f k < B1) (t : ℕ) :
    slotVal (∑ k ∈ Finset.range N, f k * B1 ^ k) t = if t < N then f t else 0 := by
  unfold slotVal
  by_cases ht : t < N
  · simp only [ht, ↓reduceIte]
    have hsplit :
        (∑ k ∈ Finset.range N, f k * B1 ^ k) =
        (∑ k ∈ Finset.range t, f k * B1 ^ k) +
          B1 ^ t * (f t + B1 * ∑ j ∈ Finset.range (N - t - 1), f (t + 1 + j) * B1 ^ j) := by
      have h1 : N = (t + 1) + (N - t - 1) := by omega
      conv_lhs => rw [h1, Finset.sum_range_add, Finset.sum_range_succ]
      rw [mul_add, mul_comm (B1 ^ t) (f t), ← add_assoc]
      congr 1
      rw [← mul_assoc, ← pow_succ, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pow_add]; ring
    rw [hsplit, Nat.add_mul_div_left _ _ (pow_pos B1_pos t)]
    have hlo : (∑ k ∈ Finset.range t, f k * B1 ^ k) / B1 ^ t = 0 :=
      Nat.div_eq_of_lt (sum_range_mul_pow_lt t f fun k hk => hlt k (lt_trans hk ht))
    rw [hlo, zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hlt t ht)]
  · simp only [ht, ↓reduceIte]
    have hle : B1 ^ N ≤ B1 ^ t := Nat.pow_le_pow_right B1_pos (by omega)
    have hlt' : (∑ k ∈ Finset.range N, f k * B1 ^ k) < B1 ^ t :=
      lt_of_lt_of_le (sum_range_mul_pow_lt N f hlt) hle
    rw [Nat.div_eq_of_lt hlt', Nat.zero_mod]

lemma slotVal_sum_inj {ι : Type*} [DecidableEq ι] (S : Finset ι) (idx : ι → ℕ) (c : ι → ℕ)
    (N : ℕ) (hinj : ∀ a ∈ S, ∀ b ∈ S, idx a = idx b → a = b)
    (hidx : ∀ a ∈ S, idx a < N) (hlt : ∀ a ∈ S, c a < B1) (t : ℕ) :
    slotVal (∑ x ∈ S, c x * B1 ^ (idx x)) t =
      if h : ∃ a ∈ S, idx a = t then c h.choose else 0 := by
  classical
  let f : ℕ → ℕ := fun k => if h : ∃ a ∈ S, idx a = k then c h.choose else 0
  have hf_lt : ∀ k < N, f k < B1 := by
    intro k _
    dsimp only [f]
    split_ifs with h
    · exact hlt h.choose h.choose_spec.1
    · exact B1_pos
  have hsum : (∑ x ∈ S, c x * B1 ^ (idx x)) = ∑ k ∈ Finset.range N, f k * B1 ^ k := by
    symm
    rw [← Finset.sum_subset (s₁ := S.image idx) (fun k hk => by
      rcases Finset.mem_image.mp hk with ⟨a, ha, rfl⟩
      exact Finset.mem_range.mpr (hidx a ha))]
    · rw [Finset.sum_image (fun a ha b hb h => hinj a ha b hb h)]
      refine Finset.sum_congr rfl fun a ha => ?_
      have hex : ∃ b ∈ S, idx b = idx a := ⟨a, ha, rfl⟩
      have heq : hex.choose = a := hinj _ hex.choose_spec.1 a ha hex.choose_spec.2
      simp only [f, hex, ↓reduceDIte, heq]
    · intro k _ hnot
      have hno : ¬∃ a ∈ S, idx a = k := by
        rintro ⟨a, ha, rfl⟩
        exact hnot (Finset.mem_image_of_mem idx ha)
      simp only [f, hno, ↓reduceDIte, zero_mul]
  rw [hsum, slotVal_sum_range N f hf_lt t]
  by_cases hex : ∃ a ∈ S, idx a = t
  · have ht : t < N := by rcases hex with ⟨a, ha, rfl⟩; exact hidx a ha
    simp only [ht, ↓reduceIte, f, hex, ↓reduceDIte]
  · split_ifs <;> simp [f, hex]

lemma slotVal_sum_inj_mem {ι : Type*} [DecidableEq ι] (S : Finset ι) (idx : ι → ℕ) (c : ι → ℕ)
    (N : ℕ) (hinj : ∀ a ∈ S, ∀ b ∈ S, idx a = idx b → a = b)
    (hidx : ∀ a ∈ S, idx a < N) (hlt : ∀ a ∈ S, c a < B1) {a : ι} (ha : a ∈ S) :
    slotVal (∑ x ∈ S, c x * B1 ^ (idx x)) (idx a) = c a := by
  rw [slotVal_sum_inj S idx c N hinj hidx hlt (idx a)]
  have hex : ∃ b ∈ S, idx b = idx a := ⟨a, ha, rfl⟩
  simp only [hex, ↓reduceDIte]
  exact congrArg c (hinj _ hex.choose_spec.1 a ha hex.choose_spec.2)

lemma slot3_inj {a0 a1 a2 b0 b1 b2 : ℕ}
    (ha1 : a1 < 18) (ha2 : a2 < 18) (hb1 : b1 < 18) (hb2 : b2 < 18)
    (h : slot3 a0 a1 a2 = slot3 b0 b1 b2) : a0 = b0 ∧ a1 = b1 ∧ a2 = b2 := by
  unfold slot3 at h; omega

lemma slot3_lt {a0 a1 a2 : ℕ} (h0 : a0 < 18) (h1 : a1 < 18) (h2 : a2 < 18) :
    slot3 a0 a1 a2 < 5832 := by
  unfold slot3; omega

lemma slotMI_inj {d : ℕ} (hd : d ≤ 17) {α β : HomMI d}
    (h : slotMI α.val = slotMI β.val) : α = β := by
  have hα := α.property; rw [miDeg_eq] at hα
  have hβ := β.property; rw [miDeg_eq] at hβ
  have h3 := slot3_inj (by omega) (by omega) (by omega) (by omega) h
  apply Subtype.ext
  funext i
  fin_cases i <;> simp <;> omega

lemma slotMI_lt {d : ℕ} (hd : d ≤ 17) (α : HomMI d) : slotMI α.val < 5832 := by
  have hα := α.property; rw [miDeg_eq] at hα
  exact slot3_lt (by omega) (by omega) (by omega)

lemma slotMI_add (α β : MI 4) : slotMI (α + β) = slotMI α + slotMI β := by
  unfold slotMI slot3
  simp only [Pi.add_apply]
  ring

end BaseB1

/-! ### 2. Simplex-Packed Polynomials, `sumSimplex`, and `checkSimplex` -/

section SimplexPacking

/-- `X : ℕ` is an exact carry-free simplex-packed homogeneous degree-`d` polynomial with
every simplex slot `< M` and zero bits outside the simplex. -/
def IsSimplexPacked (d M X : ℕ) : Prop :=
  (∀ α : HomMI d, slotVal X (slotMI α.val) < M) ∧
  X = ∑ α : HomMI d, slotVal X (slotMI α.val) * B1 ^ (slotMI α.val)

/-- Decode a degree-`d` packed `ℕ` to a homogeneous degree-`d` `MvPolynomial` over `ZMod 19`. -/
noncomputable def decodeZ19 (d X : ℕ) : MvPolynomial (Fin 4) (ZMod 19) :=
  ∑ α : HomMI d, MvPolynomial.monomial (miToFinsupp α.val) ((slotVal X (slotMI α.val) : ℕ) : ZMod 19)

lemma isDeg_decodeZ19 (d X : ℕ) : IsDeg d (decodeZ19 d X) := by
  unfold decodeZ19
  refine isDeg_sum Finset.univ _ fun α _ => ?_
  intro γ hγ
  rw [MvPolynomial.coeff_monomial] at hγ
  split_ifs at hγ with h
  · subst h
    simpa [miDeg, miToFinsupp_apply] using α.property
  · exact (hγ rfl).elim

lemma coeff_decodeZ19 (d X : ℕ) (α : HomMI d) :
    (decodeZ19 d X).coeff (miToFinsupp α.val) = ((slotVal X (slotMI α.val) : ℕ) : ZMod 19) := by
  unfold decodeZ19
  rw [MvPolynomial.coeff_sum, Finset.sum_eq_single α]
  · simp
  · intro β _ hne
    rw [MvPolynomial.coeff_monomial]
    have hne' : miToFinsupp β.val ≠ miToFinsupp α.val := by
      intro h
      apply hne
      apply Subtype.ext
      funext k
      simpa [miToFinsupp_apply] using congrFun (congrArg DFunLike.coe h) k
    simp [hne'.symm]
  · intro h; exact (h (Finset.mem_univ _)).elim

lemma isSimplexPacked_mono {d M₁ M₂ X : ℕ} (h : IsSimplexPacked d M₁ X) (hle : M₁ ≤ M₂) :
    IsSimplexPacked d M₂ X :=
  ⟨fun α => lt_of_lt_of_le (h.1 α) hle, h.2⟩

/-- Helper: reindex nested simplex sums `(a0, a2, a1)` to `HomMI d`. -/
lemma sum_homMI_eq_nested (d : ℕ) {M : Type*} [AddCommMonoid M] (F : HomMI d → M) :
    (∑ α : HomMI d, F α) =
      ∑ a0 ∈ Finset.range (d + 1),
        ∑ a2 ∈ Finset.range (d - a0 + 1),
          ∑ a1 ∈ Finset.range (d - a0 - a2 + 1),
            if h : a0 + a1 + a2 ≤ d then
              F ⟨![a0, a1, a2, d - a0 - a1 - a2], by
                rw [miDeg_eq]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; omega⟩
            else 0 := by
  let g : ℕ → ℕ → ℕ → M := fun a0 a2 a1 =>
    if h : a0 + a1 + a2 ≤ d then
      F ⟨![a0, a1, a2, d - a0 - a1 - a2], by
        rw [miDeg_eq]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; omega⟩
    else 0
  have h1 :
      (∑ a0 ∈ Finset.range (d + 1),
        ∑ a2 ∈ Finset.range (d - a0 + 1),
          ∑ a1 ∈ Finset.range (d - a0 - a2 + 1), g a0 a2 a1) =
      ∑ a0 : Fin (d + 1), ∑ a2 : Fin (d + 1 - a0.val), ∑ a1 : Fin (d + 1 - a0.val - a2.val),
        F ⟨![a0.val, a1.val, a2.val, d - a0.val - a1.val - a2.val], by
          rw [miDeg_eq]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; omega⟩ := by
    have hrew :
        (∑ a0 : Fin (d + 1), ∑ a2 : Fin (d + 1 - a0.val), ∑ a1 : Fin (d + 1 - a0.val - a2.val),
          F ⟨![a0.val, a1.val, a2.val, d - a0.val - a1.val - a2.val], by
            rw [miDeg_eq]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; omega⟩) =
        ∑ a0 : Fin (d + 1), ∑ a2 : Fin (d + 1 - a0.val), ∑ a1 : Fin (d + 1 - a0.val - a2.val),
          g a0.val a2.val a1.val := by
      refine Finset.sum_congr rfl fun a0 _ => Finset.sum_congr rfl fun a2 _ => Finset.sum_congr rfl fun a1 _ => ?_
      have hle : a0.val + a1.val + a2.val ≤ d := by omega
      simp only [g, hle, ↓reduceDIte]
    rw [hrew]
    symm
    rw [Fin.sum_univ_eq_sum_range (fun a0 => ∑ a2 : Fin (d + 1 - a0), ∑ a1 : Fin (d + 1 - a0 - a2.val), g a0 a2.val a1.val)]
    refine Finset.sum_congr rfl fun a0 ha0 => ?_
    have ha0' : a0 ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha0)
    have hr1 : d + 1 - a0 = d - a0 + 1 := by omega
    rw [Fin.sum_univ_eq_sum_range (fun a2 => ∑ a1 : Fin (d + 1 - a0 - a2), g a0 a2 a1.val), hr1]
    refine Finset.sum_congr rfl fun a2 ha2 => ?_
    have ha2' : a2 ≤ d - a0 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha2)
    have hr2 : d - a0 + 1 - a2 = d - a0 - a2 + 1 := by omega
    rw [Fin.sum_univ_eq_sum_range (fun a1 => g a0 a2 a1), hr2]
  change _ = ∑ a0 ∈ Finset.range (d + 1), ∑ a2 ∈ Finset.range (d - a0 + 1),
    ∑ a1 ∈ Finset.range (d - a0 - a2 + 1), g a0 a2 a1
  rw [h1]
  let e : HomMI d ≃ Σ a0 : Fin (d + 1), Σ a2 : Fin (d + 1 - a0.val), Fin (d + 1 - a0.val - a2.val) :=
    { toFun := fun ⟨α, hα⟩ =>
        have hsum : α 0 + α 1 + α 2 + α 3 = d := by rw [← miDeg_eq]; exact hα
        ⟨⟨α 0, by omega⟩, ⟨α 2, by dsimp; omega⟩, ⟨α 1, by dsimp; omega⟩⟩
      invFun := fun ⟨a0, a2, a1⟩ =>
        ⟨![a0.val, a1.val, a2.val, d - a0.val - a1.val - a2.val], by
          rw [miDeg_eq]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; omega⟩
      left_inv := fun ⟨α, hα⟩ => by
        have hsum : α 0 + α 1 + α 2 + α 3 = d := by rw [← miDeg_eq]; exact hα
        apply Subtype.ext; funext i; fin_cases i <;> simp; omega
      right_inv := fun ⟨a0, a2, a1⟩ => by
        dsimp only
        exact Sigma.ext (Fin.ext rfl) (heq_of_eq (Sigma.ext (Fin.ext rfl) (heq_of_eq (Fin.ext rfl)))) }
  rw [Fintype.sum_equiv e F (fun p => F (e.symm p)) (fun α => by simp)]
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun a0 _ => ?_
  rw [Fintype.sum_sigma]
  rfl

/-- Sum of `slot % 19` over `n + 1` consecutive slots. -/
def sumLine : ℕ → ℕ → ℕ
  | 0, x => (x % B1) % 19
  | n + 1, x => (x % B1) % 19 + sumLine n (x / B1)

/-- Sum of `slot % 19` over a 2D simplex `{a1 + a2 ≤ r}` in stride-18 packing. -/
def sumPlane : ℕ → ℕ → ℕ
  | 0, x => (x % B1) % 19
  | r + 1, x => sumLine (r + 1) (x % B18) + sumPlane r (x / B18)

/-- Sum of `slot % 19` over a 3D simplex `{a0 + a1 + a2 ≤ d}` in stride-(324,1,18) packing. -/
def sumSimplex : ℕ → ℕ → ℕ
  | 0, x => (x % B1) % 19
  | d + 1, x => sumPlane (d + 1) (x % B324) + sumSimplex d (x / B324)

lemma sumLine_eq_zero (n x : ℕ) (h : sumLine n x = 0) :
    ∀ a1 ≤ n, slotVal x a1 % 19 = 0 := by
  induction n generalizing x with
  | zero =>
    intro a1 ha1
    have : a1 = 0 := by omega
    subst this
    simpa [sumLine, slotVal] using h
  | succ n ih =>
    simp only [sumLine, Nat.add_eq_zero_iff] at h
    intro a1 ha1
    rcases a1 with _ | a1
    · simpa [slotVal] using h.1
    · rw [← slotVal_div_B1]
      exact ih (x / B1) h.2 a1 (by omega)

lemma sumPlane_eq_zero (r x : ℕ) (hr : r ≤ 17) (h : sumPlane r x = 0) :
    ∀ a1 a2, a1 + a2 ≤ r → slotVal x (a1 + 18 * a2) % 19 = 0 := by
  induction r generalizing x with
  | zero =>
    intro a1 a2 ha
    have h1 : a1 = 0 := by omega
    have h2 : a2 = 0 := by omega
    subst h1; subst h2
    simpa [sumPlane, slotVal] using h
  | succ r ih =>
    simp only [sumPlane, Nat.add_eq_zero_iff] at h
    intro a1 a2 ha
    rcases a2 with _ | a2
    · have ha1 : a1 < 18 := by omega
      have hmod := sumLine_eq_zero (r + 1) (x % B18) h.1 a1 (by omega)
      rw [slotVal_mod_B18 x a1 ha1] at hmod
      simpa using hmod
    · have hdiv := ih (x / B18) (by omega) h.2 a1 a2 (by omega)
      rw [slotVal_div_B18] at hdiv
      have hidx : 18 + (a1 + 18 * a2) = a1 + 18 * (a2 + 1) := by ring
      rwa [hidx] at hdiv

lemma sumSimplex_eq_zero (d x : ℕ) (hd : d ≤ 17) (h : sumSimplex d x = 0) :
    ∀ α : HomMI d, slotVal x (slotMI α.val) % 19 = 0 := by
  have hmain : ∀ a0 a1 a2, a0 + a1 + a2 ≤ d → slotVal x (slot3 a0 a1 a2) % 19 = 0 := by
    induction d generalizing x with
    | zero =>
      intro a0 a1 a2 ha
      have h0 : a0 = 0 := by omega
      have h1 : a1 = 0 := by omega
      have h2 : a2 = 0 := by omega
      subst h0; subst h1; subst h2
      simpa [sumSimplex, slotVal, slot3] using h
    | succ d ih =>
      simp only [sumSimplex, Nat.add_eq_zero_iff] at h
      intro a0 a1 a2 ha
      rcases a0 with _ | a0
      · have hs : a1 + 18 * a2 < 324 := by omega
        have hmod := sumPlane_eq_zero (d + 1) (x % B324) hd h.1 a1 a2 (by omega)
        rw [slotVal_mod_B324 x (a1 + 18 * a2) hs] at hmod
        simpa [slot3] using hmod
      · have hdiv := ih (x / B324) (by omega) h.2 a0 a1 a2 (by omega)
        rw [slotVal_div_B324] at hdiv
        have hidx : 324 + slot3 a0 a1 a2 = slot3 (a0 + 1) a1 a2 := by unfold slot3; ring
        rwa [hidx] at hdiv
  intro α
  have hα := α.property; rw [miDeg_eq] at hα
  exact hmain (α.val 0) (α.val 1) (α.val 2) (by omega)

lemma decodeZ19_eq_zero_of_sumSimplex {d X : ℕ} (hd : d ≤ 17) (h : sumSimplex d X = 0) :
    decodeZ19 d X = 0 := by
  unfold decodeZ19
  refine Finset.sum_eq_zero fun α _ => ?_
  have hmod := sumSimplex_eq_zero d X hd h α
  have hz : ((slotVal X (slotMI α.val) : ℕ) : ZMod 19) = 0 :=
    (ZMod.natCast_eq_zero_iff _ 19).mpr (Nat.dvd_of_mod_eq_zero hmod)
  rw [hz, map_zero]

/-- Check every slot `< 19` AND zero bits above slot `n`. -/
def checkLine : ℕ → ℕ → ℕ
  | 0, u => u / 19
  | n + 1, u => (u % B1) / 19 + checkLine n (u / B1)

/-- Check every 2D simplex slot `< 19` AND zero bits outside the 2D simplex. -/
def checkPlane : ℕ → ℕ → ℕ
  | 0, u => u / 19
  | r + 1, u => checkLine (r + 1) (u % B18) + checkPlane r (u / B18)

/-- Check every 3D simplex slot `< 19` AND zero bits outside the 3D simplex. -/
def checkSimplex : ℕ → ℕ → ℕ
  | 0, u => u / 19
  | d + 1, u => checkPlane (d + 1) (u % B324) + checkSimplex d (u / B324)

lemma checkLine_eq_zero (n u : ℕ) (h : checkLine n u = 0) :
    (∀ a1 ≤ n, slotVal u a1 < 19) ∧
    u = ∑ a1 ∈ Finset.range (n + 1), slotVal u a1 * B1 ^ a1 := by
  induction n generalizing u with
  | zero =>
    simp only [checkLine] at h
    have hlt : u < 19 := by omega
    have hltB : u < B1 := lt_trans hlt (by decide)
    constructor
    · intro a1 ha1
      have : a1 = 0 := by omega
      subst this; simpa [slotVal, Nat.mod_eq_of_lt hltB] using hlt
    · simp [slotVal, Nat.mod_eq_of_lt hltB]
  | succ n ih =>
    simp only [checkLine, Nat.add_eq_zero_iff] at h
    have h0 : u % B1 < 19 := by omega
    obtain ⟨ih_lt, ih_eq⟩ := ih (u / B1) h.2
    constructor
    · intro a1 ha1
      rcases a1 with _ | a1
      · simpa [slotVal] using h0
      · rw [← slotVal_div_B1]; exact ih_lt a1 (by omega)
    · rw [Finset.sum_range_succ']
      have hdiv : u = u % B1 + B1 * (u / B1) := (Nat.mod_add_div u B1).symm
      conv_lhs => rw [hdiv, ih_eq]
      rw [Finset.mul_sum, add_comm]
      congr 1
      · refine Finset.sum_congr rfl fun a1 _ => ?_
        rw [slotVal_div_B1, pow_succ']; ring
      · simp [slotVal]

lemma checkPlane_eq_zero (r u : ℕ) (hr : r ≤ 17) (h : checkPlane r u = 0) :
    (∀ a2 ≤ r, ∀ a1 ≤ r - a2, slotVal u (a1 + 18 * a2) < 19) ∧
    u = ∑ a2 ∈ Finset.range (r + 1), ∑ a1 ∈ Finset.range (r - a2 + 1),
      slotVal u (a1 + 18 * a2) * B1 ^ (a1 + 18 * a2) := by
  induction r generalizing u with
  | zero =>
    simp only [checkPlane] at h
    have hlt : u < 19 := by omega
    have hltB : u < B1 := lt_trans hlt (by decide)
    constructor
    · intro a2 ha2 a1 ha1
      have : a2 = 0 := by omega
      have : a1 = 0 := by omega
      subst_vars; simpa [slotVal, Nat.mod_eq_of_lt hltB] using hlt
    · simp [slotVal, Nat.mod_eq_of_lt hltB]
  | succ r ih =>
    simp only [checkPlane, Nat.add_eq_zero_iff] at h
    obtain ⟨h0_lt, h0_eq⟩ := checkLine_eq_zero (r + 1) (u % B18) h.1
    obtain ⟨ih_lt, ih_eq⟩ := ih (u / B18) (by omega) h.2
    constructor
    · intro a2 ha2 a1 ha1
      rcases a2 with _ | a2
      · have := h0_lt a1 (by omega)
        rw [slotVal_mod_B18 u a1 (by omega)] at this
        simpa using this
      · have := ih_lt a2 (by omega) a1 (by omega)
        rw [slotVal_div_B18] at this
        have hidx : 18 + (a1 + 18 * a2) = a1 + 18 * (a2 + 1) := by ring
        rwa [hidx] at this
    · rw [Finset.sum_range_succ']
      have hdiv : u = u % B18 + B18 * (u / B18) := (Nat.mod_add_div u B18).symm
      conv_lhs => rw [hdiv, h0_eq, ih_eq]
      rw [add_comm]
      congr 1
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a2 ha2 => ?_
        have ha2' : a2 ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha2)
        have hsub : r + 1 - (a2 + 1) = r - a2 := by omega
        rw [hsub, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a1 _ => ?_
        rw [slotVal_div_B18, ← B1_pow_18]
        have hidx : 18 + (a1 + 18 * a2) = a1 + 18 * (a2 + 1) := by ring
        rw [hidx, ← mul_assoc, mul_comm (B1 ^ 18), mul_assoc, ← pow_add,
          show 18 + (a1 + 18 * a2) = a1 + 18 * (a2 + 1) by ring]
      · simp only [Nat.sub_zero, mul_zero, add_zero]
        refine Finset.sum_congr rfl fun a1 ha1 => ?_
        have ha1' : a1 < 18 := by have := Finset.mem_range.mp ha1; omega
        rw [slotVal_mod_B18 u a1 ha1']

lemma isSimplexPacked_of_checkSimplex (d u : ℕ) (hd : d ≤ 17) (h : checkSimplex d u = 0) :
    IsSimplexPacked d 19 u := by
  have hmain :
      (∀ a0 ≤ d, ∀ a2 ≤ d - a0, ∀ a1 ≤ d - a0 - a2, slotVal u (slot3 a0 a1 a2) < 19) ∧
      u = ∑ a0 ∈ Finset.range (d + 1),
            ∑ a2 ∈ Finset.range (d - a0 + 1),
              ∑ a1 ∈ Finset.range (d - a0 - a2 + 1),
                slotVal u (slot3 a0 a1 a2) * B1 ^ (slot3 a0 a1 a2) := by
    induction d generalizing u with
    | zero =>
      simp only [checkSimplex] at h
      have hlt : u < 19 := by omega
      have hltB : u < B1 := lt_trans hlt (by decide)
      constructor
      · intro a0 ha0 a2 ha2 a1 ha1
        have : a0 = 0 := by omega
        have : a2 = 0 := by omega
        have : a1 = 0 := by omega
        subst_vars; simpa [slotVal, slot3, Nat.mod_eq_of_lt hltB] using hlt
      · simp [slotVal, slot3, Nat.mod_eq_of_lt hltB]
    | succ d ih =>
      simp only [checkSimplex, Nat.add_eq_zero_iff] at h
      obtain ⟨h0_lt, h0_eq⟩ := checkPlane_eq_zero (d + 1) (u % B324) hd h.1
      obtain ⟨ih_lt, ih_eq⟩ := ih (u / B324) (by omega) h.2
      constructor
      · intro a0 ha0 a2 ha2 a1 ha1
        rcases a0 with _ | a0
        · have := h0_lt a2 (by omega) a1 (by omega)
          rw [slotVal_mod_B324 u (a1 + 18 * a2) (by omega)] at this
          simpa [slot3] using this
        · have := ih_lt a0 (by omega) a2 (by omega) a1 (by omega)
          rw [slotVal_div_B324] at this
          have hidx : 324 + slot3 a0 a1 a2 = slot3 (a0 + 1) a1 a2 := by unfold slot3; ring
          rwa [hidx] at this
      · rw [Finset.sum_range_succ']
        have hdiv : u = u % B324 + B324 * (u / B324) := (Nat.mod_add_div u B324).symm
        conv_lhs => rw [hdiv, h0_eq, ih_eq]
        rw [add_comm]
        congr 1
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a0 ha0 => ?_
          have hsub : d + 1 - (a0 + 1) = d - a0 := by omega
          rw [hsub, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a2 _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a1 _ => ?_
          rw [slotVal_div_B324, ← B1_pow_324]
          have hidx : 324 + slot3 a0 a1 a2 = slot3 (a0 + 1) a1 a2 := by unfold slot3; ring
          rw [hidx, ← mul_assoc, mul_comm (B1 ^ 324), mul_assoc, ← pow_add,
            show 324 + slot3 a0 a1 a2 = slot3 (a0 + 1) a1 a2 by unfold slot3; ring]
        · simp only [Nat.sub_zero]
          refine Finset.sum_congr rfl fun a2 ha2 => ?_
          refine Finset.sum_congr rfl fun a1 ha1 => ?_
          have ha2' : a2 ≤ d + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha2)
          have ha1' : a1 ≤ d + 1 - a2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha1)
          rw [slotVal_mod_B324 u (a1 + 18 * a2) (by omega)]
          simp [slot3]
  constructor
  · intro α
    have hα := α.property; rw [miDeg_eq] at hα
    exact hmain.1 (α.val 0) (by omega) (α.val 2) (by omega) (α.val 1) (by omega)
  · conv_lhs => rw [hmain.2]
    conv_rhs => rw [sum_homMI_eq_nested d]
    refine Finset.sum_congr rfl fun a0 ha0 => Finset.sum_congr rfl fun a2 ha2 =>
      Finset.sum_congr rfl fun a1 ha1 => ?_
    have ha0' : a0 ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha0)
    have ha2' : a2 ≤ d - a0 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha2)
    have ha1' : a1 ≤ d - a0 - a2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha1)
    have hle : a0 + a1 + a2 ≤ d := by omega
    simp only [hle, ↓reduceDIte]
    rfl

end SimplexPacking

/-! ### 3. Carry-Free Linear Operations, Multiplication, and Differentiation -/

section CarryFreeOps

lemma isSimplexPacked_of_sum {d M : ℕ} (hd : d ≤ 17) (hM : M ≤ B1) (c : HomMI d → ℕ)
    (hc : ∀ α : HomMI d, c α < M) :
    let X := ∑ α : HomMI d, c α * B1 ^ (slotMI α.val)
    IsSimplexPacked d M X ∧ ∀ α : HomMI d, slotVal X (slotMI α.val) = c α := by
  intro X
  have hslot (α : HomMI d) : slotVal X (slotMI α.val) = c α :=
    slotVal_sum_inj_mem Finset.univ (fun β : HomMI d => slotMI β.val) c 5832
      (fun a _ b _ h => slotMI_inj hd h) (fun a _ => slotMI_lt hd a)
      (fun a _ => lt_of_lt_of_le (hc a) hM) (Finset.mem_univ α)
  refine ⟨⟨fun α => by rw [hslot]; exact hc α, ?_⟩, hslot⟩
  exact Finset.sum_congr rfl fun α _ => by rw [hslot]

lemma isSimplexPacked_zero (d : ℕ) : IsSimplexPacked d 1 0 := by
  refine ⟨fun α => by simp [slotVal], ?_⟩
  simp [slotVal]

lemma isSimplexPacked_add {d M₁ M₂ X₁ X₂ : ℕ} (hd : d ≤ 17)
    (h1 : IsSimplexPacked d M₁ X₁) (h2 : IsSimplexPacked d M₂ X₂) (hB : M₁ + M₂ ≤ B1) :
    IsSimplexPacked d (M₁ + M₂) (X₁ + X₂) ∧
    (∀ α : HomMI d, slotVal (X₁ + X₂) (slotMI α.val) =
      slotVal X₁ (slotMI α.val) + slotVal X₂ (slotMI α.val)) ∧
    decodeZ19 d (X₁ + X₂) = decodeZ19 d X₁ + decodeZ19 d X₂ := by
  have heq : X₁ + X₂ = ∑ α : HomMI d, (slotVal X₁ (slotMI α.val) + slotVal X₂ (slotMI α.val)) * B1 ^ (slotMI α.val) := by
    conv_lhs => rw [h1.2, h2.2]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ => by ring
  obtain ⟨hp, hslot⟩ := isSimplexPacked_of_sum hd hB
    (fun α => slotVal X₁ (slotMI α.val) + slotVal X₂ (slotMI α.val))
    (fun α => Nat.add_lt_add (h1.1 α) (h2.1 α))
  rw [← heq] at hp hslot
  refine ⟨hp, hslot, ?_⟩
  ext γ
  by_cases hγ : miDeg (fun i => γ i) = d
  · let α : HomMI d := ⟨fun i => γ i, hγ⟩
    have hα : miToFinsupp α.val = γ := by ext i; rfl
    rw [← hα, AddMonoidAlgebra.coeff_add, add_apply, coeff_decodeZ19, coeff_decodeZ19, coeff_decodeZ19,
      hslot α, Nat.cast_add]
  · have h0 (Y : ℕ) : (decodeZ19 d Y).coeff γ = 0 := by
      by_contra hne
      exact hγ (isDeg_decodeZ19 d Y γ hne)
    rw [AddMonoidAlgebra.coeff_add, add_apply, h0, h0, h0, add_zero]

lemma isSimplexPacked_const_mul {d M X : ℕ} (hd : d ≤ 17) (c : ℕ)
    (hX : IsSimplexPacked d M X) (hB : c * M ≤ B1) :
    IsSimplexPacked d (max 1 (c * M)) (c * X) ∧
    (∀ α : HomMI d, slotVal (c * X) (slotMI α.val) = c * slotVal X (slotMI α.val)) ∧
    decodeZ19 d (c * X) = MvPolynomial.C (c : ZMod 19) * decodeZ19 d X := by
  have heq : c * X = ∑ α : HomMI d, (c * slotVal X (slotMI α.val)) * B1 ^ (slotMI α.val) := by
    conv_lhs => rw [hX.2]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => by ring
  have hlt (α : HomMI d) : c * slotVal X (slotMI α.val) < max 1 (c * M) := by
    rcases c with _ | c
    · simp
    · exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (hX.1 α) (Nat.succ_pos c)) (le_max_right _ _)
  have hB' : max 1 (c * M) ≤ B1 := max_le (le_of_lt B1_gt_one) hB
  obtain ⟨hp, hslot⟩ := isSimplexPacked_of_sum hd hB' (fun α => c * slotVal X (slotMI α.val)) hlt
  rw [← heq] at hp hslot
  refine ⟨hp, hslot, ?_⟩
  ext γ
  by_cases hγ : miDeg (fun i => γ i) = d
  · let α : HomMI d := ⟨fun i => γ i, hγ⟩
    have hα : miToFinsupp α.val = γ := by ext i; rfl
    rw [← hα, MvPolynomial.coeff_C_mul, coeff_decodeZ19, coeff_decodeZ19, hslot α, Nat.cast_mul]
  · have h0 (Y : ℕ) : (decodeZ19 d Y).coeff γ = 0 := by
      by_contra hne; exact hγ (isDeg_decodeZ19 d Y γ hne)
    rw [MvPolynomial.coeff_C_mul, h0, h0, mul_zero]

lemma isSimplexPacked_sum {ι : Type*} (S : Finset ι) {d : ℕ} (hd : d ≤ 17)
    (M X : ι → ℕ) (hX : ∀ k ∈ S, IsSimplexPacked d (M k) (X k))
    (hB : (∑ k ∈ S, M k) ≤ B1) :
    IsSimplexPacked d (max 1 (∑ k ∈ S, M k)) (∑ k ∈ S, X k) ∧
    (∀ α : HomMI d, slotVal (∑ k ∈ S, X k) (slotMI α.val) = ∑ k ∈ S, slotVal (X k) (slotMI α.val)) ∧
    decodeZ19 d (∑ k ∈ S, X k) = ∑ k ∈ S, decodeZ19 d (X k) := by
  have heq : (∑ k ∈ S, X k) =
      ∑ α : HomMI d, (∑ k ∈ S, slotVal (X k) (slotMI α.val)) * B1 ^ (slotMI α.val) := by
    calc (∑ k ∈ S, X k)
        = ∑ k ∈ S, ∑ α : HomMI d, slotVal (X k) (slotMI α.val) * B1 ^ (slotMI α.val) :=
          Finset.sum_congr rfl fun k hk => (hX k hk).2
      _ = ∑ α : HomMI d, ∑ k ∈ S, slotVal (X k) (slotMI α.val) * B1 ^ (slotMI α.val) :=
          Finset.sum_comm
      _ = ∑ α : HomMI d, (∑ k ∈ S, slotVal (X k) (slotMI α.val)) * B1 ^ (slotMI α.val) :=
          Finset.sum_congr rfl fun α _ => (Finset.sum_mul _ _ _).symm
  have hlt (α : HomMI d) : (∑ k ∈ S, slotVal (X k) (slotMI α.val)) < max 1 (∑ k ∈ S, M k) := by
    by_cases hne : S.Nonempty
    · exact lt_of_lt_of_le (Finset.sum_lt_sum_of_nonempty hne fun k hk => (hX k hk).1 α) (le_max_right _ _)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
  obtain ⟨hp, hslot⟩ := isSimplexPacked_of_sum hd (max_le (le_of_lt B1_gt_one) hB)
    (fun α => ∑ k ∈ S, slotVal (X k) (slotMI α.val)) hlt
  rw [← heq] at hp hslot
  refine ⟨hp, hslot, ?_⟩
  ext γ
  by_cases hγ : miDeg (fun i => γ i) = d
  · let α : HomMI d := ⟨fun i => γ i, hγ⟩
    have hα : miToFinsupp α.val = γ := by ext i; rfl
    rw [← hα, MvPolynomial.coeff_sum, coeff_decodeZ19, hslot α, Nat.cast_sum]
    refine Finset.sum_congr rfl fun k _ => (coeff_decodeZ19 d (X k) α).symm
  · have h0 (Y : ℕ) : (decodeZ19 d Y).coeff γ = 0 := by
      by_contra hne; exact hγ (isDeg_decodeZ19 d Y γ hne)
    rw [MvPolynomial.coeff_sum, h0]
    exact (Finset.sum_eq_zero fun k _ => h0 (X k)).symm

/-- Carry-free homogeneous polynomial multiplication in `ℕ`. -/
lemma isSimplexPacked_mul {d1 d2 M1 M2 P Q : ℕ} (hd : d1 + d2 ≤ 17)
    (hP : IsSimplexPacked d1 M1 P) (hQ : IsSimplexPacked d2 M2 Q)
    (hB : Fintype.card (HomMI (min d1 d2)) * (M1 * M2) ≤ B1) :
    IsSimplexPacked (d1 + d2) (max 1 (Fintype.card (HomMI (min d1 d2)) * (M1 * M2))) (P * Q) ∧
    decodeZ19 (d1 + d2) (P * Q) = decodeZ19 d1 P * decodeZ19 d2 Q := by
  let c : HomMI (d1 + d2) → ℕ := fun γ =>
    ∑ p ∈ Finset.univ.filter (fun p : HomMI d1 × HomMI d2 => p.1.val + p.2.val = γ.val),
      slotVal P (slotMI p.1.val) * slotVal Q (slotMI p.2.val)
  have hprod_eq : P * Q = ∑ γ : HomMI (d1 + d2), c γ * B1 ^ (slotMI γ.val) := by
    conv_lhs => rw [hP.2, hQ.2]
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_product', Finset.univ_product_univ]
    have hfiber :
        (∑ p : HomMI d1 × HomMI d2,
          (slotVal P (slotMI p.1.val) * B1 ^ (slotMI p.1.val)) *
          (slotVal Q (slotMI p.2.val) * B1 ^ (slotMI p.2.val))) =
        ∑ γ : HomMI (d1 + d2),
          ∑ p ∈ Finset.univ.filter (fun p : HomMI d1 × HomMI d2 =>
            (⟨p.1.val + p.2.val, by rw [miDeg_add, p.1.property, p.2.property]⟩ : HomMI (d1 + d2)) = γ),
            (slotVal P (slotMI p.1.val) * slotVal Q (slotMI p.2.val)) * B1 ^ (slotMI γ.val) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : HomMI d1 × HomMI d2 =>
        (⟨p.1.val + p.2.val, by rw [miDeg_add, p.1.property, p.2.property]⟩ : HomMI (d1 + d2)))
        (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun p hp => ?_
      have hpeq : p.1.val + p.2.val = γ.val := congrArg Subtype.val (Finset.mem_filter.mp hp).2
      rw [← hpeq, slotMI_add, pow_add]; ring
    rw [hfiber]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [← Finset.sum_mul]
    congr 1
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext p
    simp [Subtype.ext_iff]
  have hc_lt (γ : HomMI (d1 + d2)) :
      c γ < max 1 (Fintype.card (HomMI (min d1 d2)) * (M1 * M2)) := by
    let S := Finset.univ.filter (fun p : HomMI d1 × HomMI d2 => p.1.val + p.2.val = γ.val)
    have hcard : S.card ≤ Fintype.card (HomMI (min d1 d2)) := by
      by_cases hle : d1 ≤ d2
      · rw [Nat.min_eq_left hle]
        have hinj : Set.InjOn Prod.fst (S : Set (HomMI d1 × HomMI d2)) := by
          intro p hp q hq hfst
          have hp' := (Finset.mem_filter.mp hp).2
          have hq' := (Finset.mem_filter.mp hq).2
          have hsnd : p.2 = q.2 := Subtype.ext (funext fun i => by
            have h1 := congrFun hp' i; have h2 := congrFun hq' i
            have h3 := congrFun (congrArg Subtype.val hfst) i
            simp only [Pi.add_apply] at h1 h2; omega)
          exact Prod.ext hfst hsnd
        calc S.card = (S.image Prod.fst).card := (Finset.card_image_of_injOn hinj).symm
          _ ≤ Finset.univ.card := Finset.card_le_card (Finset.subset_univ _)
          _ = Fintype.card (HomMI d1) := rfl
      · rw [Nat.min_eq_right (by omega)]
        have hinj : Set.InjOn Prod.snd (S : Set (HomMI d1 × HomMI d2)) := by
          intro p hp q hq hsnd
          have hp' := (Finset.mem_filter.mp hp).2
          have hq' := (Finset.mem_filter.mp hq).2
          have hfst : p.1 = q.1 := Subtype.ext (funext fun i => by
            have h1 := congrFun hp' i; have h2 := congrFun hq' i
            have h3 := congrFun (congrArg Subtype.val hsnd) i
            simp only [Pi.add_apply] at h1 h2; omega)
          exact Prod.ext hfst hsnd
        calc S.card = (S.image Prod.snd).card := (Finset.card_image_of_injOn hinj).symm
          _ ≤ Finset.univ.card := Finset.card_le_card (Finset.subset_univ _)
          _ = Fintype.card (HomMI d2) := rfl
    by_cases hne : S.Nonempty
    · have hlt_term : ∀ p ∈ S, slotVal P (slotMI p.1.val) * slotVal Q (slotMI p.2.val) < M1 * M2 := by
        intro p _
        have h1 := hP.1 p.1
        have h2 := hQ.1 p.2
        have hM1 : 0 < M1 := Nat.lt_of_le_of_lt (Nat.zero_le _) h1
        have hM2 : 0 < M2 := Nat.lt_of_le_of_lt (Nat.zero_le _) h2
        calc slotVal P (slotMI p.1.val) * slotVal Q (slotMI p.2.val)
            ≤ (M1 - 1) * (M2 - 1) := Nat.mul_le_mul (by omega) (by omega)
          _ < M1 * M2 := by
            have h1' : M1 - 1 < M1 := by omega
            have h2' : M2 - 1 ≤ M2 := Nat.sub_le _ _
            exact lt_of_le_of_lt (Nat.mul_le_mul_left _ h2') (Nat.mul_lt_mul_of_pos_right h1' hM2)
      have hsum_lt : c γ < S.card * (M1 * M2) := by
        have := Finset.sum_lt_sum_of_nonempty hne hlt_term
        simpa [c, S, Finset.sum_const, smul_eq_mul] using this
      exact lt_of_lt_of_le (lt_of_lt_of_le hsum_lt (Nat.mul_le_mul_right _ hcard)) (le_max_right _ _)
    · have hc0 : c γ = 0 := by
        simp [c, S, Finset.not_nonempty_iff_eq_empty.mp hne]
      rw [hc0]; exact lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  obtain ⟨hp, hslot⟩ := isSimplexPacked_of_sum hd (max_le (le_of_lt B1_gt_one) hB) c hc_lt
  rw [← hprod_eq] at hp hslot
  refine ⟨hp, ?_⟩
  ext γ
  by_cases hγ : miDeg (fun i => γ i) = d1 + d2
  · let α : HomMI (d1 + d2) := ⟨fun i => γ i, hγ⟩
    have hα : miToFinsupp α.val = γ := by ext i; rfl
    rw [← hα, coeff_decodeZ19, hslot α]
    unfold decodeZ19
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum, MvPolynomial.monomial_mul_monomial]
    rw [MvPolynomial.coeff_sum]
    simp_rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    rw [← Finset.sum_product', Finset.univ_product_univ]
    dsimp only [c]
    rw [Nat.cast_sum, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun p _ => by rw [Nat.cast_mul]
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      ext k
      have hk := congrFun h k
      simpa [miToFinsupp_apply, add_apply] using hk.symm
    · intro h
      funext k
      have hk := congrFun (congrArg DFunLike.coe h) k
      simpa [miToFinsupp_apply, add_apply] using hk.symm
  · have h0l : (decodeZ19 (d1 + d2) (P * Q)).coeff γ = 0 := by
      by_contra hne; exact hγ (isDeg_decodeZ19 (d1 + d2) (P * Q) γ hne)
    have h0r : (decodeZ19 d1 P * decodeZ19 d2 Q).coeff γ = 0 := by
      by_contra hne; exact hγ (isDeg_mul (isDeg_decodeZ19 d1 P) (isDeg_decodeZ19 d2 Q) γ hne)
    rw [h0l, h0r]

/-- `a0`-shift by `3` (`B_a0_3 * e`), mapping `HomMI d` into `NonPiv` of `HomMI (d + 3)`. -/
lemma isSimplexPacked_shift_a0_3 {d M e : ℕ} (hd : d + 3 ≤ 17) (hM : M ≤ B1)
    (he : IsSimplexPacked d M e) :
    IsSimplexPacked (d + 3) M (B_a0_3 * e) ∧
    (∀ α : HomMI (d + 3), slotVal (B_a0_3 * e) (slotMI α.val) =
      if 3 ≤ α.val 0 then
        slotVal e (slotMI (α.val - 3 • unitMI 0))
      else 0) := by
  let c : HomMI (d + 3) → ℕ := fun α =>
    if 3 ≤ α.val 0 then slotVal e (slotMI (α.val - 3 • unitMI 0)) else 0
  have hc_lt (α : HomMI (d + 3)) : c α < M := by
    dsimp only [c]
    split_ifs with h3
    · let β : HomMI d := ⟨α.val - 3 • unitMI 0, by
        have hα := α.property; rw [miDeg_eq] at hα ⊢
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, unitMI, ↓reduceIte,
          show (1 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 0 by decide,
          show (3 : Fin 4) ≠ 0 by decide, mul_one, mul_zero, Nat.sub_zero]
        omega⟩
      exact he.1 β
    · have ⟨β⟩ : Nonempty (HomMI d) := ⟨⟨![d, 0, 0, 0], by rw [miDeg_eq]; simp⟩⟩
      exact Nat.lt_of_le_of_lt (Nat.zero_le _) (he.1 β)
  have heq : B_a0_3 * e = ∑ α : HomMI (d + 3), c α * B1 ^ (slotMI α.val) := by
    conv_lhs => rw [he.2, Finset.mul_sum]
    symm
    let emb : HomMI d → HomMI (d + 3) := fun β =>
      ⟨β.val + 3 • unitMI 0, by
        have hβ := β.property; rw [miDeg_eq] at hβ ⊢
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, unitMI, ↓reduceIte,
          show (1 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 0 by decide,
          show (3 : Fin 4) ≠ 0 by decide, mul_one, mul_zero, add_zero]
        omega⟩
    have hemb_inj : Function.Injective emb := by
      intro β₁ β₂ h
      apply Subtype.ext; funext i
      have hi := congrFun (congrArg Subtype.val h) i
      simp only [emb, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi
      omega
    rw [← Finset.sum_subset (s₁ := Finset.univ.image emb) (Finset.subset_univ _)]
    · rw [Finset.sum_image (fun a _ b _ h => hemb_inj h)]
      refine Finset.sum_congr rfl fun β _ => ?_
      have h3 : 3 ≤ (emb β).val 0 := by simp [emb, unitMI]
      have hsub : (emb β).val - 3 • unitMI 0 = β.val := by
        funext i; fin_cases i <;> simp [emb, unitMI]
      have hslot : slotMI (emb β).val = 972 + slotMI β.val := by
        unfold slotMI slot3
        simp only [emb, Pi.add_apply, Pi.smul_apply, smul_eq_mul, unitMI, ↓reduceIte,
          show (1 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 0 by decide,
          mul_one, mul_zero, add_zero]
        ring
      simp only [c, h3, ↓reduceIte, hsub, hslot, pow_add, B1_pow_a0_3]
      ring
    · intro α _ hnot
      have hlt3 : ¬(3 ≤ α.val 0) := by
        intro h3
        apply hnot
        refine Finset.mem_image.mpr ⟨⟨α.val - 3 • unitMI 0, by
          have hα := α.property; rw [miDeg_eq] at hα ⊢
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, unitMI, ↓reduceIte,
            show (1 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 0 by decide,
            show (3 : Fin 4) ≠ 0 by decide, mul_one, mul_zero, Nat.sub_zero]
          omega⟩, Finset.mem_univ _, ?_⟩
        apply Subtype.ext; funext i; fin_cases i <;> simp [emb, unitMI]; omega
      simp [c, hlt3]
  obtain ⟨hp, hslot⟩ := isSimplexPacked_of_sum hd hM c hc_lt
  rw [← heq] at hp hslot
  exact ⟨hp, fun α => by simpa [c] using hslot α⟩

/-- Pure `ℕ` distance `|a - b|` (`distNat a b = 0 ↔ a = b`). -/
def distNat (a b : ℕ) : ℕ := (a - b) + (b - a)

lemma distNat_eq_zero {a b : ℕ} (h : distNat a b = 0) : a = b := by
  unfold distNat at h; omega

/-- Joint checker for `u` (deg `n`, `< 19`, zero garbage) AND `p = ∂_1 u` in `ℕ`. -/
def checkDiff1Line : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, u, p => u / 19 + p
  | n + 1, c, u, p =>
      (u % B1) / 19 + distNat (p % B1) (c * ((u / B1) % B1)) +
      checkDiff1Line n (c + 1) (u / B1) (p / B1)

def checkDiff1Plane : ℕ → ℕ → ℕ → ℕ
  | 0, u, p => u / 19 + p
  | r + 1, u, p => checkDiff1Line (r + 1) 1 (u % B18) (p % B18) + checkDiff1Plane r (u / B18) (p / B18)

def checkDiff1Simplex : ℕ → ℕ → ℕ → ℕ
  | 0, u, p => u / 19 + p
  | d + 1, u, p => checkDiff1Plane (d + 1) (u % B324) (p % B324) + checkDiff1Simplex d (u / B324) (p / B324)

lemma checkDiff1Line_sound (n c u p : ℕ) (h : checkDiff1Line n c u p = 0) :
    (∀ a1 ≤ n, slotVal u a1 < 19) ∧
    (u = ∑ a1 ∈ Finset.range (n + 1), slotVal u a1 * B1 ^ a1) ∧
    (∀ a1 < n, slotVal p a1 = (c + a1) * slotVal u (a1 + 1)) ∧
    (p = ∑ a1 ∈ Finset.range n, slotVal p a1 * B1 ^ a1) := by
  induction n generalizing c u p with
  | zero =>
    simp only [checkDiff1Line, Nat.add_eq_zero_iff] at h
    have hlt : u < 19 := by omega
    have hltB : u < B1 := lt_trans hlt (by decide)
    refine ⟨?_, ?_, fun a1 ha1 => by omega, by simp [h.2]⟩
    · intro a1 ha1; have : a1 = 0 := by omega
      subst this; simpa [slotVal, Nat.mod_eq_of_lt hltB] using hlt
    · simp [slotVal, Nat.mod_eq_of_lt hltB]
  | succ n ih =>
    simp only [checkDiff1Line, Nat.add_eq_zero_iff] at h
    have hu0 : u % B1 < 19 := by omega
    have hp0 : p % B1 = c * ((u / B1) % B1) := distNat_eq_zero h.1.2
    obtain ⟨ihu_lt, ihu_eq, ihp_eq, ihp_sum⟩ := ih (c + 1) (u / B1) (p / B1) h.2
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro a1 ha1
      rcases a1 with _ | a1
      · simpa [slotVal] using hu0
      · rw [← slotVal_div_B1]; exact ihu_lt a1 (by omega)
    · rw [Finset.sum_range_succ']
      have hdiv : u = u % B1 + B1 * (u / B1) := (Nat.mod_add_div u B1).symm
      conv_lhs => rw [hdiv, ihu_eq]
      rw [Finset.mul_sum, add_comm]
      congr 1
      · refine Finset.sum_congr rfl fun a1 _ => ?_
        rw [slotVal_div_B1, pow_succ']; ring
      · simp [slotVal]
    · intro a1 ha1
      rcases a1 with _ | a1
      · simpa [slotVal, Nat.add_zero] using hp0
      · rw [← slotVal_div_B1, ihp_eq a1 (by omega), slotVal_div_B1]
        congr 1; omega
    · rw [Finset.sum_range_succ']
      have hdiv : p = p % B1 + B1 * (p / B1) := (Nat.mod_add_div p B1).symm
      conv_lhs => rw [hdiv, ihp_sum]
      rw [Finset.mul_sum, add_comm]
      congr 1
      · refine Finset.sum_congr rfl fun a1 _ => ?_
        rw [slotVal_div_B1, pow_succ']; ring
      · simp [slotVal]

lemma checkDiff1Plane_sound (r u p : ℕ) (hr : r ≤ 17) (h : checkDiff1Plane r u p = 0) :
    (∀ a2 ≤ r, ∀ a1 ≤ r - a2, slotVal u (a1 + 18 * a2) < 19) ∧
    (u = ∑ a2 ∈ Finset.range (r + 1), ∑ a1 ∈ Finset.range (r - a2 + 1),
      slotVal u (a1 + 18 * a2) * B1 ^ (a1 + 18 * a2)) ∧
    (∀ a2 a1, a1 + a2 < r → slotVal p (a1 + 18 * a2) = (a1 + 1) * slotVal u ((a1 + 1) + 18 * a2)) ∧
    (p = ∑ a2 ∈ Finset.range r, ∑ a1 ∈ Finset.range (r - a2),
      slotVal p (a1 + 18 * a2) * B1 ^ (a1 + 18 * a2)) := by
  induction r generalizing u p with
  | zero =>
    simp only [checkDiff1Plane, Nat.add_eq_zero_iff] at h
    have hlt : u < 19 := by omega
    have hltB : u < B1 := lt_trans hlt (by decide)
    refine ⟨?_, ?_, fun _ _ hlt0 => by omega, by simp [h.2]⟩
    · intro a2 ha2 a1 ha1
      have : a2 = 0 := by omega
      have : a1 = 0 := by omega
      subst_vars; simpa [slotVal, Nat.mod_eq_of_lt hltB] using hlt
    · simp [slotVal, Nat.mod_eq_of_lt hltB]
  | succ r ih =>
    simp only [checkDiff1Plane, Nat.add_eq_zero_iff] at h
    obtain ⟨h0u_lt, h0u_eq, h0p_eq, h0p_sum⟩ := checkDiff1Line_sound (r + 1) 1 (u % B18) (p % B18) h.1
    obtain ⟨ihu_lt, ihu_eq, ihp_eq, ihp_sum⟩ := ih (u / B18) (p / B18) (by omega) h.2
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro a2 ha2 a1 ha1
      rcases a2 with _ | a2
      · have := h0u_lt a1 (by omega)
        rw [slotVal_mod_B18 u a1 (by omega)] at this; simpa using this
      · have := ihu_lt a2 (by omega) a1 (by omega)
        rw [slotVal_div_B18] at this
        have hidx : 18 + (a1 + 18 * a2) = a1 + 18 * (a2 + 1) := by ring
        rwa [hidx] at this
    · rw [Finset.sum_range_succ']
      have hdiv : u = u % B18 + B18 * (u / B18) := (Nat.mod_add_div u B18).symm
      conv_lhs => rw [hdiv, h0u_eq, ihu_eq]
      rw [add_comm]
      congr 1
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a2 _ => ?_
        have hsub : r + 1 - (a2 + 1) = r - a2 := by omega
        rw [hsub, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a1 _ => ?_
        rw [slotVal_div_B18, ← B1_pow_18]
        have hidx : 18 + (a1 + 18 * a2) = a1 + 18 * (a2 + 1) := by ring
        rw [hidx, ← mul_assoc, mul_comm (B1 ^ 18), mul_assoc, ← pow_add,
          show 18 + (a1 + 18 * a2) = a1 + 18 * (a2 + 1) by ring]
      · simp only [Nat.sub_zero, mul_zero, add_zero]
        refine Finset.sum_congr rfl fun a1 ha1 => ?_
        have ha1' : a1 < 18 := by have := Finset.mem_range.mp ha1; omega
        rw [slotVal_mod_B18 u a1 ha1']
    · intro a2 a1 ha
      rcases a2 with _ | a2
      · have := h0p_eq a1 (by omega)
        rw [slotVal_mod_B18 p a1 (by omega), slotVal_mod_B18 u (a1 + 1) (by omega)] at this
        simpa [Nat.add_comm] using this
      · have := ihp_eq a2 a1 (by omega)
        rw [slotVal_div_B18, slotVal_div_B18] at this
        have hi1 : 18 + (a1 + 18 * a2) = a1 + 18 * (a2 + 1) := by ring
        have hi2 : 18 + (a1 + 1 + 18 * a2) = a1 + 1 + 18 * (a2 + 1) := by ring
        rwa [hi1, hi2] at this
    · rw [Finset.sum_range_succ']
      have hdiv : p = p % B18 + B18 * (p / B18) := (Nat.mod_add_div p B18).symm
      conv_lhs => rw [hdiv, h0p_sum, ihp_sum]
      rw [add_comm]
      congr 1
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a2 _ => ?_
        have hsub : r + 1 - (a2 + 1) = r - a2 := by omega
        rw [hsub, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a1 _ => ?_
        rw [slotVal_div_B18, ← B1_pow_18]
        have hidx : 18 + (a1 + 18 * a2) = a1 + 18 * (a2 + 1) := by ring
        rw [hidx, ← mul_assoc, mul_comm (B1 ^ 18), mul_assoc, ← pow_add,
          show 18 + (a1 + 18 * a2) = a1 + 18 * (a2 + 1) by ring]
      · simp only [Nat.sub_zero, mul_zero, add_zero]
        refine Finset.sum_congr rfl fun a1 ha1 => ?_
        have ha1' : a1 < 18 := by have := Finset.mem_range.mp ha1; omega
        rw [slotVal_mod_B18 p a1 ha1']

lemma checkDiff1Simplex_sound (d u p : ℕ) (hd : d + 1 ≤ 17) (h : checkDiff1Simplex (d + 1) u p = 0) :
    IsSimplexPacked (d + 1) 19 u ∧
    IsSimplexPacked d (19 * (d + 1)) p ∧
    (∀ α : HomMI d, slotVal p (slotMI α.val) = (α.val 1 + 1) * slotVal u (slotMI (α.val + unitMI 1))) ∧
    decodeZ19 d p = MvPolynomial.pderiv 1 (decodeZ19 (d + 1) u) := by
  have hmain :
      ∀ n u p, n ≤ 17 → checkDiff1Simplex n u p = 0 →
      (∀ a0 ≤ n, ∀ a2 ≤ n - a0, ∀ a1 ≤ n - a0 - a2, slotVal u (slot3 a0 a1 a2) < 19) ∧
      (u = ∑ a0 ∈ Finset.range (n + 1), ∑ a2 ∈ Finset.range (n - a0 + 1),
        ∑ a1 ∈ Finset.range (n - a0 - a2 + 1), slotVal u (slot3 a0 a1 a2) * B1 ^ (slot3 a0 a1 a2)) ∧
      (∀ a0 a1 a2, a0 + a1 + a2 < n →
        slotVal p (slot3 a0 a1 a2) = (a1 + 1) * slotVal u (slot3 a0 (a1 + 1) a2)) ∧
      (p = ∑ a0 ∈ Finset.range n, ∑ a2 ∈ Finset.range (n - a0),
        ∑ a1 ∈ Finset.range (n - a0 - a2), slotVal p (slot3 a0 a1 a2) * B1 ^ (slot3 a0 a1 a2)) := by
    intro n
    induction n with
    | zero =>
      intro u p _ h0
      simp only [checkDiff1Simplex, Nat.add_eq_zero_iff] at h0
      have hlt : u < 19 := by omega
      have hltB : u < B1 := lt_trans hlt (by decide)
      refine ⟨?_, ?_, fun _ _ _ hlt0 => by omega, by simp [h0.2]⟩
      · intro a0 ha0 a2 ha2 a1 ha1
        have : a0 = 0 := by omega
        have : a2 = 0 := by omega
        have : a1 = 0 := by omega
        subst_vars; simpa [slotVal, slot3, Nat.mod_eq_of_lt hltB] using hlt
      · simp [slotVal, slot3, Nat.mod_eq_of_lt hltB]
    | succ n ih =>
      intro u p hn hs
      simp only [checkDiff1Simplex, Nat.add_eq_zero_iff] at hs
      obtain ⟨h0u_lt, h0u_eq, h0p_eq, h0p_sum⟩ := checkDiff1Plane_sound (n + 1) (u % B324) (p % B324) hn hs.1
      obtain ⟨ihu_lt, ihu_eq, ihp_eq, ihp_sum⟩ := ih (u / B324) (p / B324) (by omega) hs.2
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro a0 ha0 a2 ha2 a1 ha1
        rcases a0 with _ | a0
        · have := h0u_lt a2 (by omega) a1 (by omega)
          rw [slotVal_mod_B324 u (a1 + 18 * a2) (by omega)] at this; simpa [slot3] using this
        · have := ihu_lt a0 (by omega) a2 (by omega) a1 (by omega)
          rw [slotVal_div_B324] at this
          have hidx : 324 + slot3 a0 a1 a2 = slot3 (a0 + 1) a1 a2 := by unfold slot3; ring
          rwa [hidx] at this
      · rw [Finset.sum_range_succ']
        have hdiv : u = u % B324 + B324 * (u / B324) := (Nat.mod_add_div u B324).symm
        conv_lhs => rw [hdiv, h0u_eq, ihu_eq]
        rw [add_comm]
        congr 1
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a0 _ => ?_
          have hsub : n + 1 - (a0 + 1) = n - a0 := by omega
          rw [hsub, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a2 _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a1 _ => ?_
          rw [slotVal_div_B324, ← B1_pow_324]
          have hidx : 324 + slot3 a0 a1 a2 = slot3 (a0 + 1) a1 a2 := by unfold slot3; ring
          rw [hidx, ← mul_assoc, mul_comm (B1 ^ 324), mul_assoc, ← pow_add,
            show 324 + slot3 a0 a1 a2 = slot3 (a0 + 1) a1 a2 by unfold slot3; ring]
        · simp only [Nat.sub_zero]
          refine Finset.sum_congr rfl fun a2 ha2 => Finset.sum_congr rfl fun a1 ha1 => ?_
          have ha2' : a2 ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha2)
          have ha1' : a1 ≤ n + 1 - a2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha1)
          rw [slotVal_mod_B324 u (a1 + 18 * a2) (by omega)]; simp [slot3]
      · intro a0 a1 a2 ha
        rcases a0 with _ | a0
        · have := h0p_eq a2 a1 (by omega)
          rw [slotVal_mod_B324 p (a1 + 18 * a2) (by omega),
            slotVal_mod_B324 u (a1 + 1 + 18 * a2) (by omega)] at this
          simpa [slot3] using this
        · have := ihp_eq a0 a1 a2 (by omega)
          rw [slotVal_div_B324, slotVal_div_B324] at this
          have hi1 : 324 + slot3 a0 a1 a2 = slot3 (a0 + 1) a1 a2 := by unfold slot3; ring
          have hi2 : 324 + slot3 a0 (a1 + 1) a2 = slot3 (a0 + 1) (a1 + 1) a2 := by unfold slot3; ring
          rwa [hi1, hi2] at this
      · rw [Finset.sum_range_succ']
        have hdiv : p = p % B324 + B324 * (p / B324) := (Nat.mod_add_div p B324).symm
        conv_lhs => rw [hdiv, h0p_sum, ihp_sum]
        rw [add_comm]
        congr 1
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a0 _ => ?_
          have hsub : n + 1 - (a0 + 1) = n - a0 := by omega
          rw [hsub, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a2 _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a1 _ => ?_
          rw [slotVal_div_B324, ← B1_pow_324]
          have hidx : 324 + slot3 a0 a1 a2 = slot3 (a0 + 1) a1 a2 := by unfold slot3; ring
          rw [hidx, ← mul_assoc, mul_comm (B1 ^ 324), mul_assoc, ← pow_add,
            show 324 + slot3 a0 a1 a2 = slot3 (a0 + 1) a1 a2 by unfold slot3; ring]
        · simp only [Nat.sub_zero]
          refine Finset.sum_congr rfl fun a2 ha2 => Finset.sum_congr rfl fun a1 ha1 => ?_
          have ha2' : a2 < n + 1 := Finset.mem_range.mp ha2
          have ha1' : a1 < n + 1 - a2 := Finset.mem_range.mp ha1
          rw [slotVal_mod_B324 p (a1 + 18 * a2) (by omega)]; simp [slot3]
  obtain ⟨hu_lt, hu_sum, hp_eq, hp_sum⟩ := hmain (d + 1) u p hd h
  have hu_pack : IsSimplexPacked (d + 1) 19 u := by
    constructor
    · intro α; have hα := α.property; rw [miDeg_eq] at hα
      exact hu_lt (α.val 0) (by omega) (α.val 2) (by omega) (α.val 1) (by omega)
    · conv_lhs => rw [hu_sum]
      conv_rhs => rw [sum_homMI_eq_nested (d + 1)]
      refine Finset.sum_congr rfl fun a0 ha0 => Finset.sum_congr rfl fun a2 ha2 =>
        Finset.sum_congr rfl fun a1 ha1 => ?_
      have ha0' : a0 ≤ d + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha0)
      have ha2' : a2 ≤ d + 1 - a0 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha2)
      have ha1' : a1 ≤ d + 1 - a0 - a2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha1)
      have hle : a0 + a1 + a2 ≤ d + 1 := by omega
      simp only [hle, ↓reduceDIte]; rfl
  have hp_val (α : HomMI d) :
      slotVal p (slotMI α.val) = (α.val 1 + 1) * slotVal u (slotMI (α.val + unitMI 1)) := by
    have hα := α.property; rw [miDeg_eq] at hα
    have h1 := hp_eq (α.val 0) (α.val 1) (α.val 2) (by omega)
    have hslot : slotMI (α.val + unitMI 1) = slot3 (α.val 0) (α.val 1 + 1) (α.val 2) := by
      unfold slotMI slot3; simp [unitMI]
    rwa [← hslot] at h1
  have hp_pack : IsSimplexPacked d (19 * (d + 1)) p := by
    constructor
    · intro α
      rw [hp_val α]
      have hα := α.property; rw [miDeg_eq] at hα
      have hle : α.val 1 + 1 ≤ d + 1 := by omega
      let β : HomMI (d + 1) := ⟨α.val + unitMI 1, by rw [miDeg_add, α.property, miDeg_unitMI]⟩
      have hu19 := hu_pack.1 β
      calc (α.val 1 + 1) * slotVal u (slotMI (α.val + unitMI 1))
          ≤ (d + 1) * slotVal u (slotMI β.val) := Nat.mul_le_mul_right _ hle
        _ < (d + 1) * 19 := Nat.mul_lt_mul_of_pos_left hu19 (Nat.succ_pos d)
        _ = 19 * (d + 1) := mul_comm _ _
    · conv_lhs => rw [hp_sum]
      conv_rhs => rw [sum_homMI_eq_nested d]
      refine Finset.sum_congr rfl fun a0 ha0 => ?_
      have ha0' : a0 ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha0)
      have hr1 : d + 1 - a0 = d - a0 + 1 := by omega
      rw [hr1]
      refine Finset.sum_congr rfl fun a2 ha2 => ?_
      have ha2' : a2 ≤ d - a0 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha2)
      have hr2 : d - a0 + 1 - a2 = d - a0 - a2 + 1 := by omega
      rw [hr2]
      refine Finset.sum_congr rfl fun a1 ha1 => ?_
      have ha1' : a1 ≤ d - a0 - a2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha1)
      have hle : a0 + a1 + a2 ≤ d := by omega
      simp only [hle, ↓reduceDIte]; rfl
  refine ⟨hu_pack, hp_pack, hp_val, ?_⟩
  ext γ
  by_cases hγ : miDeg (fun i => γ i) = d
  · let α : HomMI d := ⟨fun i => γ i, hγ⟩
    let β : HomMI (d + 1) := ⟨α.val + unitMI 1, by rw [miDeg_add, α.property, miDeg_unitMI]⟩
    have hα : miToFinsupp α.val = γ := by ext i; rfl
    have hβ : miToFinsupp β.val = γ + Finsupp.single 1 1 := by
      ext i; fin_cases i <;> simp [β, α, unitMI, miToFinsupp_apply, add_apply]
    rw [← hα, coeff_decodeZ19, MvPolynomial.coeff_pderiv, hα, ← hβ, coeff_decodeZ19, hp_val α,
      Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    change ((α.val 1 : ZMod 19) + 1) * _ = _ * ((γ 1 : ZMod 19) + 1)
    rw [mul_comm]
  · have h0l : (decodeZ19 d p).coeff γ = 0 := by
      by_contra hne; exact hγ (isDeg_decodeZ19 d p γ hne)
    have h0r : (MvPolynomial.pderiv 1 (decodeZ19 (d + 1) u)).coeff γ = 0 := by
      by_contra hne
      exact hγ (isDeg_pderiv 1 (isDeg_decodeZ19 (d + 1) u) γ hne)
    rw [h0l, h0r]

/-- Direct `O(d)` computation of `∂_0 u` in `ℕ` (zero extra certificate data). -/
def diff0Aux : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | n + 1, c, u => c * (u % B324) + B324 * diff0Aux n (c + 1) (u / B324)

def diff0Simplex (d u : ℕ) : ℕ := diff0Aux d 1 (u / B324)

lemma diff0Simplex_sound {d u : ℕ} (hd : d + 1 ≤ 17) (hu : IsSimplexPacked (d + 1) 19 u) :
    IsSimplexPacked d (19 * (d + 1)) (diff0Simplex (d + 1) u) ∧
    (∀ α : HomMI d, slotVal (diff0Simplex (d + 1) u) (slotMI α.val) =
      (α.val 0 + 1) * slotVal u (slotMI (α.val + unitMI 0))) ∧
    decodeZ19 d (diff0Simplex (d + 1) u) = MvPolynomial.pderiv 0 (decodeZ19 (d + 1) u) := by
  have haux : ∀ n c x, diff0Aux n c x =
      ∑ k ∈ Finset.range n, (c + k) * ((x / B324 ^ k) % B324) * B324 ^ k := by
    intro n
    induction n with
    | zero => intro c x; simp [diff0Aux]
    | succ n ih =>
      intro c x
      rw [diff0Aux, ih (c + 1) (x / B324), Finset.sum_range_succ', Finset.mul_sum, add_comm]
      congr 1
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [Nat.div_div_eq_div_mul, ← pow_succ', pow_succ']
        have : c + 1 + k = c + (k + 1) := by omega
        rw [this]; ring
      · simp
  have hval : diff0Simplex (d + 1) u =
      ∑ α : HomMI d, ((α.val 0 + 1) * slotVal u (slotMI (α.val + unitMI 0))) * B1 ^ (slotMI α.val) := by
    unfold diff0Simplex
    rw [haux (d + 1) 1 (u / B324)]
    have hslice (k : ℕ) (hk : k ≤ d) :
        ((u / B324) / B324 ^ k) % B324 =
        ∑ a2 ∈ Finset.range (d - k + 1), ∑ a1 ∈ Finset.range (d - k - a2 + 1),
          slotVal u (slot3 (k + 1) a1 a2) * B1 ^ (a1 + 18 * a2) := by
      have hu_nest := hu.2
      rw [sum_homMI_eq_nested (d + 1)] at hu_nest
      let block : ℕ → ℕ := fun a0 =>
        ∑ a2 ∈ Finset.range (d + 1 - a0 + 1), ∑ a1 ∈ Finset.range (d + 1 - a0 - a2 + 1),
          slotVal u (slot3 a0 a1 a2) * B1 ^ (a1 + 18 * a2)
      have hblock_lt (a0 : ℕ) (ha0 : a0 ≤ d + 1) : block a0 < B324 := by
        let g : ℕ → ℕ := fun s =>
          if h : s % 18 + s / 18 ≤ d + 1 - a0 then slotVal u (slot3 a0 (s % 18) (s / 18)) else 0
        have hg_lt (s : ℕ) (_ : s < 324) : g s < B1 := by
          dsimp only [g]; split_ifs with h
          · let β : HomMI (d + 1) := ⟨![a0, s % 18, s / 18, d + 1 - a0 - s % 18 - s / 18], by
              rw [miDeg_eq]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; omega⟩
            exact lt_trans (hu.1 β) (by decide)
          · exact B1_pos
        have hbeq : block a0 = ∑ s ∈ Finset.range 324, g s * B1 ^ s := by
          dsimp only [block]
          symm
          rw [← Finset.sum_subset (s₁ := (Finset.range (d + 1 - a0 + 1)).biUnion fun a2 =>
              (Finset.range (d + 1 - a0 - a2 + 1)).image fun a1 => a1 + 18 * a2)
            (fun s hs => by
              rcases Finset.mem_biUnion.mp hs with ⟨a2, ha2, hs2⟩
              rcases Finset.mem_image.mp hs2 with ⟨a1, ha1, rfl⟩
              have := Finset.mem_range.mp ha2; have := Finset.mem_range.mp ha1
              exact Finset.mem_range.mpr (by omega))]
          · rw [Finset.sum_biUnion]
            · refine Finset.sum_congr rfl fun a2 ha2 => ?_
              have ha2' : a2 ≤ d + 1 - a0 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha2)
              rw [Finset.sum_image (fun x _ y _ h => by omega)]
              refine Finset.sum_congr rfl fun a1 ha1 => ?_
              have ha1' : a1 ≤ d + 1 - a0 - a2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha1)
              have hm : (a1 + 18 * a2) % 18 = a1 := by omega
              have hq : (a1 + 18 * a2) / 18 = a2 := by omega
              have hle : a1 + a2 ≤ d + 1 - a0 := by omega
              simp only [g, hm, hq, hle, ↓reduceDIte]
            · intro x hx y hy hxy
              simp only [Function.onFun, Finset.disjoint_left]
              intro s hsx hsy
              rcases Finset.mem_image.mp hsx with ⟨a1, ha1, rfl⟩
              rcases Finset.mem_image.mp hsy with ⟨b1, hb1, heq⟩
              have := Finset.mem_range.mp ha1; have := Finset.mem_range.mp hb1
              have := Finset.mem_range.mp hx; have := Finset.mem_range.mp hy
              exact hxy (by omega)
          · intro s hs hnot
            have hs324 : s < 324 := Finset.mem_range.mp hs
            have hno : ¬(s % 18 + s / 18 ≤ d + 1 - a0) := by
              intro hle; apply hnot
              refine Finset.mem_biUnion.mpr ⟨s / 18, Finset.mem_range.mpr (by omega),
                Finset.mem_image.mpr ⟨s % 18, Finset.mem_range.mpr (by omega), by omega⟩⟩
            simp [g, hno]
        rw [hbeq, ← B1_pow_324]
        exact sum_range_mul_pow_lt 324 g hg_lt
      have hu_blocks : u = ∑ a0 ∈ Finset.range (d + 2), block a0 * B324 ^ a0 := by
        rw [hu_nest]
        refine Finset.sum_congr rfl fun a0 ha0 => ?_
        have ha0' : a0 ≤ d + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha0)
        dsimp only [block]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a2 ha2 => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a1 ha1 => ?_
        have ha2' : a2 ≤ d + 1 - a0 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha2)
        have ha1' : a1 ≤ d + 1 - a0 - a2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha1)
        have hle : a0 + a1 + a2 ≤ d + 1 := by omega
        simp only [hle, ↓reduceDIte]
        rw [← B1_pow_324, ← pow_mul, mul_assoc, ← pow_add]
        rfl
      have hB324_pos : 0 < B324 := by rw [← B1_pow_324]; exact pow_pos B1_pos 324
      have hlt_lo_gen : ∀ m ≤ d + 1, (∑ a0 ∈ Finset.range m, block a0 * B324 ^ a0) < B324 ^ m := by
        intro m
        induction m with
        | zero => intro _; simp
        | succ m ihm =>
          intro hm
          rw [Finset.sum_range_succ, pow_succ]
          calc (∑ a0 ∈ Finset.range m, block a0 * B324 ^ a0) + block m * B324 ^ m
              < B324 ^ m + block m * B324 ^ m := Nat.add_lt_add_right (ihm (by omega)) _
            _ = (block m + 1) * B324 ^ m := by ring
            _ ≤ B324 * B324 ^ m := Nat.mul_le_mul_right _ (hblock_lt m (by omega))
            _ = B324 ^ m * B324 := mul_comm _ _
      have hdiv_block : ((u / B324) / B324 ^ k) % B324 = block (k + 1) := by
        rw [Nat.div_div_eq_div_mul, ← pow_succ', hu_blocks]
        have hlt_lo : (∑ a0 ∈ Finset.range (k + 1), block a0 * B324 ^ a0) < B324 ^ (k + 1) :=
          hlt_lo_gen (k + 1) (by omega)
        have hsplit : (∑ a0 ∈ Finset.range (d + 2), block a0 * B324 ^ a0) =
            (∑ a0 ∈ Finset.range (k + 1), block a0 * B324 ^ a0) +
            B324 ^ (k + 1) * (block (k + 1) + B324 * ∑ j ∈ Finset.range (d - k), block (k + 2 + j) * B324 ^ j) := by
          have hd2 : d + 2 = (k + 2) + (d - k) := by omega
          conv_lhs => rw [hd2, Finset.sum_range_add, Finset.sum_range_succ]
          rw [mul_add, mul_comm (B324 ^ (k + 1)) (block (k + 1)), ← add_assoc]
          congr 1
          rw [← mul_assoc, ← pow_succ, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [pow_add]; ring
        rw [hsplit, Nat.add_mul_div_left _ _ (pow_pos hB324_pos (k + 1)),
          Nat.div_eq_of_lt hlt_lo, zero_add, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt (hblock_lt (k + 1) (by omega))]
      rw [hdiv_block]
      have hsub : d + 1 - (k + 1) = d - k := by omega
      simp only [block, hsub]
    rw [sum_homMI_eq_nested d]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [hslice k hk', Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a2 ha2 => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a1 ha1 => ?_
    have ha2' : a2 ≤ d - k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha2)
    have ha1' : a1 ≤ d - k - a2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha1)
    have hle : k + a1 + a2 ≤ d := by omega
    simp only [hle, ↓reduceDIte]
    rw [← B1_pow_324, ← pow_mul]
    have hslot0 : slotMI (![k, a1, a2, d - k - a1 - a2] + unitMI 0) = slot3 (k + 1) a1 a2 := by
      unfold slotMI slot3; simp [unitMI]
    have hslot : slotMI ![k, a1, a2, d - k - a1 - a2] = (a1 + 18 * a2) + 324 * k := rfl
    simp only [Matrix.cons_val_zero, hslot0, hslot, pow_add]
    ring
  have hlt (α : HomMI d) : (α.val 0 + 1) * slotVal u (slotMI (α.val + unitMI 0)) < 19 * (d + 1) := by
    have hα := α.property; rw [miDeg_eq] at hα
    let β : HomMI (d + 1) := ⟨α.val + unitMI 0, by rw [miDeg_add, α.property, miDeg_unitMI]⟩
    calc (α.val 0 + 1) * slotVal u (slotMI (α.val + unitMI 0))
        ≤ (d + 1) * slotVal u (slotMI β.val) := Nat.mul_le_mul_right _ (by omega)
      _ < (d + 1) * 19 := Nat.mul_lt_mul_of_pos_left (hu.1 β) (Nat.succ_pos d)
      _ = 19 * (d + 1) := mul_comm _ _
  have hB : 19 * (d + 1) ≤ B1 := by have : B1 = 16777216 := rfl; omega
  obtain ⟨hp, hslot⟩ := isSimplexPacked_of_sum (by omega) hB
    (fun α : HomMI d => (α.val 0 + 1) * slotVal u (slotMI (α.val + unitMI 0))) hlt
  rw [← hval] at hp hslot
  refine ⟨hp, hslot, ?_⟩
  ext γ
  by_cases hγ : miDeg (fun i => γ i) = d
  · let α : HomMI d := ⟨fun i => γ i, hγ⟩
    let β : HomMI (d + 1) := ⟨α.val + unitMI 0, by rw [miDeg_add, α.property, miDeg_unitMI]⟩
    have hα : miToFinsupp α.val = γ := by ext i; rfl
    have hβ : miToFinsupp β.val = γ + Finsupp.single 0 1 := by
      ext i; fin_cases i <;> simp [β, α, unitMI, miToFinsupp_apply, add_apply]
    rw [← hα, coeff_decodeZ19, MvPolynomial.coeff_pderiv, hα, ← hβ, coeff_decodeZ19, hslot α,
      Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    change ((α.val 0 : ZMod 19) + 1) * _ = _ * ((γ 0 : ZMod 19) + 1)
    rw [mul_comm]
  · have h0l : (decodeZ19 d (diff0Simplex (d + 1) u)).coeff γ = 0 := by
      by_contra hne; exact hγ (isDeg_decodeZ19 d _ γ hne)
    have h0r : (MvPolynomial.pderiv 0 (decodeZ19 (d + 1) u)).coeff γ = 0 := by
      by_contra hne; exact hγ (isDeg_pderiv 0 (isDeg_decodeZ19 (d + 1) u) γ hne)
    rw [h0l, h0r]

/-- Direct `O(d^2)` computation of `∂_2 u` in `ℕ` (zero extra certificate data). -/
def diff2Aux : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | n + 1, c, u => c * (u % B18) + B18 * diff2Aux n (c + 1) (u / B18)

def diff2Simplex : ℕ → ℕ → ℕ
  | 0, _ => 0
  | d + 1, u => diff2Aux (d + 1) 1 ((u % B324) / B18) + B324 * diff2Simplex d (u / B324)

lemma diff2Simplex_sound {d u : ℕ} (hd : d + 1 ≤ 17) (hu : IsSimplexPacked (d + 1) 19 u) :
    IsSimplexPacked d (19 * (d + 1)) (diff2Simplex (d + 1) u) ∧
    (∀ α : HomMI d, slotVal (diff2Simplex (d + 1) u) (slotMI α.val) =
      (α.val 2 + 1) * slotVal u (slotMI (α.val + unitMI 2))) ∧
    decodeZ19 d (diff2Simplex (d + 1) u) = MvPolynomial.pderiv 2 (decodeZ19 (d + 1) u) := by
  have haux2 : ∀ n c x, diff2Aux n c x =
      ∑ k ∈ Finset.range n, (c + k) * ((x / B18 ^ k) % B18) * B18 ^ k := by
    intro n
    induction n with
    | zero => intro c x; simp [diff2Aux]
    | succ n ih =>
      intro c x
      rw [diff2Aux, ih (c + 1) (x / B18), Finset.sum_range_succ', Finset.mul_sum, add_comm]
      congr 1
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [Nat.div_div_eq_div_mul, ← pow_succ', pow_succ']
        have : c + 1 + k = c + (k + 1) := by omega
        rw [this]; ring
      · simp
  have hsimp : ∀ n x, diff2Simplex n x =
      ∑ a0 ∈ Finset.range n,
        diff2Aux (n - a0) 1 ((((x / B324 ^ a0) % B324) / B18)) * B324 ^ a0 := by
    intro n
    induction n with
    | zero => intro x; simp [diff2Simplex]
    | succ n ih =>
      intro x
      rw [diff2Simplex, ih (x / B324), Finset.sum_range_succ', Finset.mul_sum, add_comm]
      congr 1
      · refine Finset.sum_congr rfl fun a0 _ => ?_
        rw [Nat.div_div_eq_div_mul, ← pow_succ', pow_succ']
        have hsub : n + 1 - (a0 + 1) = n - a0 := by omega
        rw [hsub]; ring
      · simp
  have hval : diff2Simplex (d + 1) u =
      ∑ α : HomMI d, ((α.val 2 + 1) * slotVal u (slotMI (α.val + unitMI 2))) * B1 ^ (slotMI α.val) := by
    rw [hsimp (d + 1) u]
    have hline_slice (a0 a2 : ℕ) (ha0 : a0 ≤ d) (ha2 : a2 ≤ d - a0) :
        ((((u / B324 ^ a0) % B324) / B18) / B18 ^ a2) % B18 =
        ∑ a1 ∈ Finset.range (d - a0 - a2 + 1),
          slotVal u (slot3 a0 a1 (a2 + 1)) * B1 ^ a1 := by
      have hdiv_eq : ((((u / B324 ^ a0) % B324) / B18) / B18 ^ a2) % B18 =
          (u / B1 ^ (18 * (a2 + 1) + 324 * a0)) % B1 ^ 18 := by
        rw [Nat.div_div_eq_div_mul, ← pow_succ', ← B1_pow_324, ← B1_pow_18, ← pow_mul, ← pow_mul]
        have hmod_div (Y : ℕ) : (Y % B1 ^ 324) / B1 ^ (18 * (a2 + 1)) % B1 ^ 18 =
            (Y / B1 ^ (18 * (a2 + 1))) % B1 ^ 18 := by
          have hpow : B1 ^ 324 = B1 ^ (18 * (a2 + 1)) * (B1 ^ 18 * B1 ^ (324 - 18 * (a2 + 2))) := by
            rw [← pow_add, ← pow_add]
            congr 1; omega
          have hY : Y = Y % B1 ^ 324 + B1 ^ (18 * (a2 + 1)) * (B1 ^ 18 * B1 ^ (324 - 18 * (a2 + 2)) * (Y / B1 ^ 324)) := by
            calc Y = Y % B1 ^ 324 + B1 ^ 324 * (Y / B1 ^ 324) := (Nat.mod_add_div Y _).symm
              _ = Y % B1 ^ 324 + (B1 ^ (18 * (a2 + 1)) * (B1 ^ 18 * B1 ^ (324 - 18 * (a2 + 2)))) * (Y / B1 ^ 324) := by
                  rw [hpow]
              _ = Y % B1 ^ 324 + B1 ^ (18 * (a2 + 1)) * (B1 ^ 18 * B1 ^ (324 - 18 * (a2 + 2)) * (Y / B1 ^ 324)) := by
                  rw [mul_assoc]
          conv_rhs => rw [hY]
          rw [Nat.add_mul_div_left _ _ (pow_pos B1_pos _), mul_assoc, Nat.add_mul_mod_self_left]
        rw [hmod_div, Nat.div_div_eq_div_mul, ← pow_add, Nat.add_comm (324 * a0)]
      rw [hdiv_eq]
      -- Compute directly from `hu.2`!
      have hsum_range_u : u = ∑ s ∈ Finset.range 5832,
          (if h : ∃ β : HomMI (d + 1), slotMI β.val = s then slotVal u s else 0) * B1 ^ s := by
        conv_lhs => rw [hu.2]
        symm
        rw [← Finset.sum_subset (s₁ := Finset.univ.image (fun β : HomMI (d + 1) => slotMI β.val))
          (fun s hs => by
            rcases Finset.mem_image.mp hs with ⟨β, _, rfl⟩
            exact Finset.mem_range.mpr (slotMI_lt hd β))]
        · rw [Finset.sum_image (fun a _ b _ h => slotMI_inj hd h)]
          refine Finset.sum_congr rfl fun β _ => ?_
          have hex : ∃ γ : HomMI (d + 1), slotMI γ.val = slotMI β.val := ⟨β, rfl⟩
          simp only [hex, ↓reduceDIte]
        · intro s _ hnot
          have hno : ¬∃ β : HomMI (d + 1), slotMI β.val = s := by
            rintro ⟨β, rfl⟩; exact hnot (Finset.mem_image_of_mem _ (Finset.mem_univ β))
          simp only [hno, ↓reduceDIte, zero_mul]
      let k0 := 18 * (a2 + 1) + 324 * a0
      have hk0 : k0 + 18 ≤ 5832 := by omega
      let g : ℕ → ℕ := fun s =>
        if ∃ β : HomMI (d + 1), slotMI β.val = s then slotVal u s else 0
      have hg_lt (s : ℕ) : g s < B1 := by
        dsimp only [g]; split_ifs with h
        · rcases h with ⟨β, rfl⟩; exact lt_trans (hu.1 β) (by decide)
        · exact B1_pos
      have hchunk_gen (f : ℕ → ℕ) (b k0_ m N : ℕ) (hb : 0 < b) (hf_lt : ∀ s, f s < b) (hN : k0_ + m ≤ N) :
          ((∑ s ∈ Finset.range N, f s * b ^ s) / b ^ k0_) % b ^ m =
            ∑ a1 ∈ Finset.range m, f (k0_ + a1) * b ^ a1 := by
        have hsp1 : (∑ s ∈ Finset.range N, f s * b ^ s) =
            (∑ s ∈ Finset.range k0_, f s * b ^ s) +
            b ^ k0_ * ((∑ a1 ∈ Finset.range m, f (k0_ + a1) * b ^ a1) +
              b ^ m * ∑ j ∈ Finset.range (N - k0_ - m), f (k0_ + m + j) * b ^ j) := by
          have hN_eq : N = (k0_ + m) + (N - k0_ - m) := by omega
          conv_lhs => rw [hN_eq, Finset.sum_range_add, Finset.sum_range_add]
          rw [mul_add, ← add_assoc]
          congr 1
          · congr 1
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a1 _ => ?_
            rw [pow_add]; ring
          · rw [← mul_assoc, ← pow_add, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [pow_add]; ring
        rw [hsp1, Nat.add_mul_div_left _ _ (pow_pos hb k0_),
          Nat.div_eq_of_lt (sum_range_mul_pow_lt_base b k0_ f fun s _ => hf_lt s), zero_add,
          Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt (sum_range_mul_pow_lt_base b m (fun a1 => f (k0_ + a1)) fun _ _ => hf_lt _)]
      have hchunk : (u / B1 ^ k0) % B1 ^ 18 = ∑ a1 ∈ Finset.range 18, g (k0 + a1) * B1 ^ a1 := by
        rw [hsum_range_u]
        exact hchunk_gen g B1 k0 18 5832 B1_pos hg_lt hk0
      rw [hchunk]
      rw [← Finset.sum_subset (s₁ := Finset.range (d - a0 - a2 + 1))
        (Finset.range_mono (by omega))]
      · refine Finset.sum_congr rfl fun a1 ha1 => ?_
        have ha1' : a1 ≤ d - a0 - a2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha1)
        have hex : ∃ β : HomMI (d + 1), slotMI β.val = k0 + a1 :=
          ⟨⟨![a0, a1, a2 + 1, d - a0 - a2 - a1], by
            rw [miDeg_eq]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; omega⟩,
            by unfold slotMI slot3 k0; simp; ring⟩
        have hk_eq : k0 + a1 = slot3 a0 a1 (a2 + 1) := by unfold k0 slot3; ring
        simp only [g, hex, ↓reduceIte]
        rw [hk_eq]
      · intro a1 ha1 hnot
        have ha1_18 : a1 < 18 := Finset.mem_range.mp ha1
        have ha1_gt : d - a0 - a2 < a1 := by
          have := Finset.mem_range.not.mp hnot; omega
        have hno : ¬∃ β : HomMI (d + 1), slotMI β.val = k0 + a1 := by
          rintro ⟨β, hβ⟩
          have hβd := β.property; rw [miDeg_eq] at hβd
          have h3 := slot3_inj (a0 := β.val 0) (a1 := β.val 1) (a2 := β.val 2)
            (b0 := a0) (b1 := a1) (b2 := a2 + 1) (by omega) (by omega) ha1_18 (by omega)
            (by rw [← slotMI, hβ]; unfold k0 slot3; ring)
          omega
        simp [g, hno]
    rw [sum_homMI_eq_nested d]
    refine Finset.sum_congr rfl fun a0 ha0 => ?_
    have ha0' : a0 ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha0)
    have hsub : d + 1 - a0 = d - a0 + 1 := by omega
    rw [hsub, haux2 (d - a0 + 1) 1, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a2 ha2 => ?_
    have ha2' : a2 ≤ d - a0 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha2)
    rw [hline_slice a0 a2 ha0' ha2', Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a1 ha1 => ?_
    have ha1' : a1 ≤ d - a0 - a2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha1)
    have hle : a0 + a1 + a2 ≤ d := by omega
    simp only [hle, ↓reduceDIte]
    rw [← B1_pow_18, ← B1_pow_324, ← pow_mul, ← pow_mul]
    have hslot2 : slotMI (![a0, a1, a2, d - a0 - a1 - a2] + unitMI 2) = slot3 a0 a1 (a2 + 1) := by
      unfold slotMI slot3; simp [unitMI]
    have hslot : slotMI ![a0, a1, a2, d - a0 - a1 - a2] = a1 + 18 * a2 + 324 * a0 := rfl
    simp only [Matrix.cons_val, hslot2, hslot, pow_add]
    ring
  have hlt (α : HomMI d) : (α.val 2 + 1) * slotVal u (slotMI (α.val + unitMI 2)) < 19 * (d + 1) := by
    have hα := α.property; rw [miDeg_eq] at hα
    let β : HomMI (d + 1) := ⟨α.val + unitMI 2, by rw [miDeg_add, α.property, miDeg_unitMI]⟩
    calc (α.val 2 + 1) * slotVal u (slotMI (α.val + unitMI 2))
        ≤ (d + 1) * slotVal u (slotMI β.val) := Nat.mul_le_mul_right _ (by omega)
      _ < (d + 1) * 19 := Nat.mul_lt_mul_of_pos_left (hu.1 β) (Nat.succ_pos d)
      _ = 19 * (d + 1) := mul_comm _ _
  have hB : 19 * (d + 1) ≤ B1 := by have : B1 = 16777216 := rfl; omega
  obtain ⟨hp, hslot⟩ := isSimplexPacked_of_sum (by omega) hB
    (fun α : HomMI d => (α.val 2 + 1) * slotVal u (slotMI (α.val + unitMI 2))) hlt
  rw [← hval] at hp hslot
  refine ⟨hp, hslot, ?_⟩
  ext γ
  by_cases hγ : miDeg (fun i => γ i) = d
  · let α : HomMI d := ⟨fun i => γ i, hγ⟩
    let β : HomMI (d + 1) := ⟨α.val + unitMI 2, by rw [miDeg_add, α.property, miDeg_unitMI]⟩
    have hα : miToFinsupp α.val = γ := by ext i; rfl
    have hβ : miToFinsupp β.val = γ + Finsupp.single 2 1 := by
      ext i; fin_cases i <;> simp [β, α, unitMI, miToFinsupp_apply, add_apply]
    rw [← hα, coeff_decodeZ19, MvPolynomial.coeff_pderiv, hα, ← hβ, coeff_decodeZ19, hslot α,
      Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    change ((α.val 2 : ZMod 19) + 1) * _ = _ * ((γ 2 : ZMod 19) + 1)
    rw [mul_comm]
  · have h0l : (decodeZ19 d (diff2Simplex (d + 1) u)).coeff γ = 0 := by
      by_contra hne; exact hγ (isDeg_decodeZ19 d _ γ hne)
    have h0r : (MvPolynomial.pderiv 2 (decodeZ19 (d + 1) u)).coeff γ = 0 := by
      by_contra hne; exact hγ (isDeg_pderiv 2 (isDeg_decodeZ19 (d + 1) u) γ hne)
    rw [h0l, h0r]

/-- Direct `O(1)` Euler-identity computation of `∂_3 u` in `ℕ` with zero underflow! -/
def diff3Simplex (d u p1 : ℕ) : ℕ :=
  d * u - (B324 * diff0Simplex d u + B1 * p1 + B18 * diff2Simplex d u)

lemma diff3Simplex_sound {d u p1 : ℕ} (hd : d + 1 ≤ 17)
    (h1 : checkDiff1Simplex (d + 1) u p1 = 0) :
    IsSimplexPacked d (19 * (d + 1)) (diff3Simplex (d + 1) u p1) ∧
    (∀ α : HomMI d, slotVal (diff3Simplex (d + 1) u p1) (slotMI α.val) =
      (α.val 3 + 1) * slotVal u (slotMI (α.val + unitMI 3))) ∧
    decodeZ19 d (diff3Simplex (d + 1) u p1) = MvPolynomial.pderiv 3 (decodeZ19 (d + 1) u) := by
  obtain ⟨hu, hp1, hp1_val, _⟩ := checkDiff1Simplex_sound d u p1 hd h1
  obtain ⟨hp0, hp0_val, _⟩ := diff0Simplex_sound hd hu
  obtain ⟨hp2, hp2_val, _⟩ := diff2Simplex_sound hd hu
  let target := ∑ α : HomMI d,
    ((α.val 3 + 1) * slotVal u (slotMI (α.val + unitMI 3))) * B1 ^ (slotMI α.val)
  have hshift (i : Fin 4) (sh : ℕ)
      (hsh : ∀ α : MI 4, slotMI (α + unitMI i) = sh + slotMI α) :
      B1 ^ sh * (∑ α : HomMI d, ((α.val i + 1) * slotVal u (slotMI (α.val + unitMI i))) * B1 ^ (slotMI α.val)) =
      ∑ β : HomMI (d + 1), (β.val i * slotVal u (slotMI β.val)) * B1 ^ (slotMI β.val) := by
    let emb : HomMI d → HomMI (d + 1) := fun α =>
      ⟨α.val + unitMI i, by rw [miDeg_add, α.property, miDeg_unitMI]⟩
    have hinj : Function.Injective emb := by
      intro a b h; apply Subtype.ext; funext k
      have hk := congrFun (congrArg Subtype.val h) k
      simp only [emb, Pi.add_apply] at hk; omega
    rw [Finset.mul_sum]
    symm
    rw [← Finset.sum_subset (s₁ := Finset.univ.image emb) (Finset.subset_univ _)]
    · rw [Finset.sum_image (fun a _ b _ h => hinj h)]
      refine Finset.sum_congr rfl fun α _ => ?_
      have hi : (emb α).val i = α.val i + 1 := by simp [emb, unitMI]
      have hsl : slotMI (emb α).val = sh + slotMI α.val := hsh α.val
      have heval : slotMI (α.val + unitMI i) = slotMI (emb α).val := rfl
      rw [hi, heval, hsl, pow_add]
      ring
    · intro β _ hnot
      have h0 : β.val i = 0 := by
        by_contra hne
        apply hnot
        refine Finset.mem_image.mpr ⟨⟨β.val - unitMI i, by
          have hβ := β.property; rw [miDeg_eq] at hβ ⊢
          fin_cases i <;> simp [unitMI, Pi.sub_apply] at hne ⊢ <;> omega⟩, Finset.mem_univ _, ?_⟩
        apply Subtype.ext; funext k; by_cases hki : k = i
        · subst hki; simp [emb, unitMI]; omega
        · simp [emb, unitMI, hki]
      simp [h0]
  have heuler : B324 * diff0Simplex (d + 1) u + B1 * p1 + B18 * diff2Simplex (d + 1) u + target =
      (d + 1) * u := by
    have h0 : B324 * diff0Simplex (d + 1) u =
        ∑ β : HomMI (d + 1), (β.val 0 * slotVal u (slotMI β.val)) * B1 ^ (slotMI β.val) := by
      rw [← B1_pow_324, hp0.2]
      have hrew : (∑ α : HomMI d, slotVal (diff0Simplex (d + 1) u) (slotMI α.val) * B1 ^ slotMI α.val) =
          ∑ α : HomMI d, ((α.val 0 + 1) * slotVal u (slotMI (α.val + unitMI 0))) * B1 ^ slotMI α.val :=
        Finset.sum_congr rfl fun α _ => by rw [hp0_val α]
      rw [hrew]
      exact hshift 0 324 fun α => by unfold slotMI slot3; simp [unitMI]; ring
    have h1' : B1 * p1 =
        ∑ β : HomMI (d + 1), (β.val 1 * slotVal u (slotMI β.val)) * B1 ^ (slotMI β.val) := by
      rw [← pow_one B1, hp1.2]
      have hrew : (∑ α : HomMI d, slotVal p1 (slotMI α.val) * B1 ^ slotMI α.val) =
          ∑ α : HomMI d, ((α.val 1 + 1) * slotVal u (slotMI (α.val + unitMI 1))) * B1 ^ slotMI α.val :=
        Finset.sum_congr rfl fun α _ => by rw [hp1_val α]
      rw [hrew]
      exact hshift 1 1 fun α => by unfold slotMI slot3; simp [unitMI]; ring
    have h2 : B18 * diff2Simplex (d + 1) u =
        ∑ β : HomMI (d + 1), (β.val 2 * slotVal u (slotMI β.val)) * B1 ^ (slotMI β.val) := by
      rw [← B1_pow_18, hp2.2]
      have hrew : (∑ α : HomMI d, slotVal (diff2Simplex (d + 1) u) (slotMI α.val) * B1 ^ slotMI α.val) =
          ∑ α : HomMI d, ((α.val 2 + 1) * slotVal u (slotMI (α.val + unitMI 2))) * B1 ^ slotMI α.val :=
        Finset.sum_congr rfl fun α _ => by rw [hp2_val α]
      rw [hrew]
      exact hshift 2 18 fun α => by unfold slotMI slot3; simp [unitMI]; ring
    have h3 : target =
        ∑ β : HomMI (d + 1), (β.val 3 * slotVal u (slotMI β.val)) * B1 ^ (slotMI β.val) := by
      have := hshift 3 0 fun α => by unfold slotMI slot3; simp [unitMI]
      simpa [target] using this
    rw [h0, h1', h2, h3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    conv_rhs => rw [hu.2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    have hβ := β.property; rw [miDeg_eq] at hβ
    calc (β.val 0 * slotVal u (slotMI β.val)) * B1 ^ slotMI β.val +
          (β.val 1 * slotVal u (slotMI β.val)) * B1 ^ slotMI β.val +
          (β.val 2 * slotVal u (slotMI β.val)) * B1 ^ slotMI β.val +
          (β.val 3 * slotVal u (slotMI β.val)) * B1 ^ slotMI β.val
        = (β.val 0 + β.val 1 + β.val 2 + β.val 3) * (slotVal u (slotMI β.val) * B1 ^ slotMI β.val) := by ring
      _ = (d + 1) * (slotVal u (slotMI β.val) * B1 ^ slotMI β.val) := by rw [hβ]
  have hdiff3_eq : diff3Simplex (d + 1) u p1 = target := by
    unfold diff3Simplex
    rw [← heuler, Nat.add_sub_cancel_left]
  have hlt (α : HomMI d) : (α.val 3 + 1) * slotVal u (slotMI (α.val + unitMI 3)) < 19 * (d + 1) := by
    have hα := α.property; rw [miDeg_eq] at hα
    let β : HomMI (d + 1) := ⟨α.val + unitMI 3, by rw [miDeg_add, α.property, miDeg_unitMI]⟩
    calc (α.val 3 + 1) * slotVal u (slotMI (α.val + unitMI 3))
        ≤ (d + 1) * slotVal u (slotMI β.val) := Nat.mul_le_mul_right _ (by omega)
      _ < (d + 1) * 19 := Nat.mul_lt_mul_of_pos_left (hu.1 β) (Nat.succ_pos d)
      _ = 19 * (d + 1) := mul_comm _ _
  have hB : 19 * (d + 1) ≤ B1 := by have : B1 = 16777216 := rfl; omega
  obtain ⟨hp, hslot⟩ := isSimplexPacked_of_sum (by omega) hB
    (fun α : HomMI d => (α.val 3 + 1) * slotVal u (slotMI (α.val + unitMI 3))) hlt
  change IsSimplexPacked d (19 * (d + 1)) target at hp
  change ∀ α : HomMI d, slotVal target (slotMI α.val) = _ at hslot
  rw [← hdiff3_eq] at hp hslot
  refine ⟨hp, hslot, ?_⟩
  ext γ
  by_cases hγ : miDeg (fun i => γ i) = d
  · let α : HomMI d := ⟨fun i => γ i, hγ⟩
    let β : HomMI (d + 1) := ⟨α.val + unitMI 3, by rw [miDeg_add, α.property, miDeg_unitMI]⟩
    have hα : miToFinsupp α.val = γ := by ext i; rfl
    have hβ : miToFinsupp β.val = γ + Finsupp.single 3 1 := by
      ext i; fin_cases i <;> simp [β, α, unitMI, miToFinsupp_apply, add_apply]
    rw [← hα, coeff_decodeZ19, MvPolynomial.coeff_pderiv, hα, ← hβ, coeff_decodeZ19, hslot α,
      Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    change ((α.val 3 : ZMod 19) + 1) * _ = _ * ((γ 3 : ZMod 19) + 1)
    rw [mul_comm]
  · have h0l : (decodeZ19 d (diff3Simplex (d + 1) u p1)).coeff γ = 0 := by
      by_contra hne; exact hγ (isDeg_decodeZ19 d _ γ hne)
    have h0r : (MvPolynomial.pderiv 3 (decodeZ19 (d + 1) u)).coeff γ = 0 := by
      by_contra hne; exact hγ (isDeg_pderiv 3 (isDeg_decodeZ19 (d + 1) u) γ hne)
    rw [h0l, h0r]

/-- Unified partial derivative `diffSimplex i d u p1` for `i : Fin 4`. -/
def diffSimplex (i : Fin 4) (d u p1 : ℕ) : ℕ :=
  match i with
  | ⟨0, _⟩ => diff0Simplex d u
  | ⟨1, _⟩ => p1
  | ⟨2, _⟩ => diff2Simplex d u
  | ⟨3, _⟩ => diff3Simplex d u p1

lemma diffSimplex_sound (i : Fin 4) {d u p1 : ℕ} (hd : d + 1 ≤ 17)
    (h1 : checkDiff1Simplex (d + 1) u p1 = 0) :
    IsSimplexPacked d (19 * (d + 1)) (diffSimplex i (d + 1) u p1) ∧
    decodeZ19 d (diffSimplex i (d + 1) u p1) = MvPolynomial.pderiv i (decodeZ19 (d + 1) u) := by
  have hu := (checkDiff1Simplex_sound d u p1 hd h1).1
  fin_cases i
  · have h := diff0Simplex_sound hd hu; exact ⟨h.1, h.2.2⟩
  · have h := checkDiff1Simplex_sound d u p1 hd h1; exact ⟨h.2.1, h.2.2.2⟩
  · have h := diff2Simplex_sound hd hu; exact ⟨h.1, h.2.2⟩
  · have h := diff3Simplex_sound hd h1; exact ⟨h.1, h.2.2⟩

end CarryFreeOps

/-! ### 4. Factorial Scaling & Carry-Free Reversed Cross-Correlation -/

section FactAndRev

/-- `n! % 19` for `n ≤ 14`. -/
def fact19 : ℕ → ℕ
  | 0 => 1 | 1 => 1 | 2 => 2 | 3 => 6 | 4 => 5 | 5 => 6 | 6 => 17
  | 7 => 5 | 8 => 2 | 9 => 18 | 10 => 9 | 11 => 4 | 12 => 10 | 13 => 16 | 14 => 15
  | _ => 0

lemma fact19_eq_mod (n : ℕ) (hn : n ≤ 14) : (fact19 n : ZMod 19) = (n.factorial : ZMod 19) := by
  interval_cases n <;> decide

/-- Check `q, qs` both `< 19` with zero garbage bits AND `qs ≡ miFact α * q (mod 19)` (with optional `a0` offset `off`). -/
def checkFactLine (f02 : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, a1, q, qs =>
      q / 19 + qs / 19 + distNat qs ((f02 * fact19 a1 * q) % 19)
  | n + 1, a1, q, qs =>
      (q % B1) / 19 + (qs % B1) / 19 +
      distNat (qs % B1) ((f02 * fact19 a1 * fact19 (n + 1) * (q % B1)) % 19) +
      checkFactLine f02 n (a1 + 1) (q / B1) (qs / B1)

def checkFactPlane (f0 : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, a2, q, qs =>
      q / 19 + qs / 19 + distNat qs ((f0 * fact19 a2 * q) % 19)
  | r + 1, a2, q, qs =>
      checkFactLine ((f0 * fact19 a2) % 19) (r + 1) 0 (q % B18) (qs % B18) +
      checkFactPlane f0 r (a2 + 1) (q / B18) (qs / B18)

def checkFactSimplexOff : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, a0, q, qs =>
      q / 19 + qs / 19 + distNat qs ((fact19 a0 * q) % 19)
  | d + 1, a0, q, qs =>
      checkFactPlane (fact19 a0) (d + 1) 0 (q % B324) (qs % B324) +
      checkFactSimplexOff d (a0 + 1) (q / B324) (qs / B324)

lemma checkFactLine_sound (f02 n a1 q qs : ℕ) (h : checkFactLine f02 n a1 q qs = 0) :
    (∀ j ≤ n, slotVal q j < 19 ∧ slotVal qs j < 19 ∧
      (slotVal qs j : ZMod 19) = (f02 : ZMod 19) * (fact19 (a1 + j) : ZMod 19) *
        (fact19 (n - j) : ZMod 19) * (slotVal q j : ZMod 19)) ∧
    q = ∑ j ∈ Finset.range (n + 1), slotVal q j * B1 ^ j ∧
    qs = ∑ j ∈ Finset.range (n + 1), slotVal qs j * B1 ^ j := by
  induction n generalizing a1 q qs with
  | zero =>
    simp only [checkFactLine, Nat.add_eq_zero_iff] at h
    have hq : q < 19 := by omega
    have hqs : qs < 19 := by omega
    have heq := distNat_eq_zero h.2
    have hqB : q < B1 := lt_trans hq (by decide)
    have hqsB : qs < B1 := lt_trans hqs (by decide)
    refine ⟨?_, by simp [slotVal, Nat.mod_eq_of_lt hqB], by simp [slotVal, Nat.mod_eq_of_lt hqsB]⟩
    intro j hj; have : j = 0 := by omega
    subst this
    simp only [slotVal, pow_zero, Nat.div_one, Nat.mod_eq_of_lt hqB, Nat.mod_eq_of_lt hqsB,
      Nat.add_zero, Nat.sub_zero, show fact19 0 = 1 from rfl, Nat.cast_one, mul_one]
    refine ⟨hq, hqs, ?_⟩
    rw [heq, ZMod.natCast_mod]; push_cast; ring
  | succ n ih =>
    simp only [checkFactLine, Nat.add_eq_zero_iff] at h
    have hq0 : q % B1 < 19 := by omega
    have hqs0 : qs % B1 < 19 := by omega
    have heq0 := distNat_eq_zero h.1.2
    obtain ⟨ih_all, ih_q, ih_qs⟩ := ih (a1 + 1) (q / B1) (qs / B1) h.2
    refine ⟨?_, ?_, ?_⟩
    · intro j hj
      rcases j with _ | j
      · simp only [slotVal, pow_zero, Nat.div_one, Nat.add_zero, Nat.sub_zero]
        refine ⟨hq0, hqs0, ?_⟩
        rw [heq0, ZMod.natCast_mod]; push_cast; ring
      · rw [← slotVal_div_B1, ← slotVal_div_B1]
        have := ih_all j (by omega)
        have h1 : a1 + 1 + j = a1 + (j + 1) := by omega
        have h2 : n + 1 - (j + 1) = n - j := by omega
        rwa [h1, ← h2] at this
    · rw [Finset.sum_range_succ']
      have hdiv : q = q % B1 + B1 * (q / B1) := (Nat.mod_add_div q B1).symm
      conv_lhs => rw [hdiv, ih_q]
      rw [Finset.mul_sum, add_comm]
      congr 1
      · refine Finset.sum_congr rfl fun j _ => ?_; rw [slotVal_div_B1, pow_succ']; ring
      · simp [slotVal]
    · rw [Finset.sum_range_succ']
      have hdiv : qs = qs % B1 + B1 * (qs / B1) := (Nat.mod_add_div qs B1).symm
      conv_lhs => rw [hdiv, ih_qs]
      rw [Finset.mul_sum, add_comm]
      congr 1
      · refine Finset.sum_congr rfl fun j _ => ?_; rw [slotVal_div_B1, pow_succ']; ring
      · simp [slotVal]

lemma checkFactPlane_sound (f0 r a2 q qs : ℕ) (hr : r ≤ 17) (h : checkFactPlane f0 r a2 q qs = 0) :
    (∀ j2 ≤ r, ∀ a1 ≤ r - j2, slotVal q (a1 + 18 * j2) < 19 ∧ slotVal qs (a1 + 18 * j2) < 19 ∧
      (slotVal qs (a1 + 18 * j2) : ZMod 19) =
        (f0 : ZMod 19) * (fact19 (a2 + j2) : ZMod 19) * (fact19 a1 : ZMod 19) *
        (fact19 (r - j2 - a1) : ZMod 19) * (slotVal q (a1 + 18 * j2) : ZMod 19)) ∧
    q = ∑ j2 ∈ Finset.range (r + 1), ∑ a1 ∈ Finset.range (r - j2 + 1),
      slotVal q (a1 + 18 * j2) * B1 ^ (a1 + 18 * j2) ∧
    qs = ∑ j2 ∈ Finset.range (r + 1), ∑ a1 ∈ Finset.range (r - j2 + 1),
      slotVal qs (a1 + 18 * j2) * B1 ^ (a1 + 18 * j2) := by
  induction r generalizing a2 q qs with
  | zero =>
    simp only [checkFactPlane, Nat.add_eq_zero_iff] at h
    have hq : q < 19 := by omega
    have hqs : qs < 19 := by omega
    have heq := distNat_eq_zero h.2
    have hqB : q < B1 := lt_trans hq (by decide)
    have hqsB : qs < B1 := lt_trans hqs (by decide)
    refine ⟨?_, by simp [slotVal, Nat.mod_eq_of_lt hqB], by simp [slotVal, Nat.mod_eq_of_lt hqsB]⟩
    intro j2 hj2 a1 ha1
    have hj20 : j2 = 0 := by omega
    have ha10 : a1 = 0 := by omega
    subst hj20; subst ha10
    simp only [slotVal, mul_zero, add_zero, pow_zero, Nat.div_one,
      Nat.mod_eq_of_lt hqB, Nat.mod_eq_of_lt hqsB, Nat.sub_zero, show fact19 0 = 1 from rfl, Nat.cast_one, mul_one]
    refine ⟨hq, hqs, ?_⟩
    rw [heq, ZMod.natCast_mod]; push_cast; ring
  | succ r ih =>
    simp only [checkFactPlane, Nat.add_eq_zero_iff] at h
    obtain ⟨h0_all, h0_q, h0_qs⟩ :=
      checkFactLine_sound ((f0 * fact19 a2) % 19) (r + 1) 0 (q % B18) (qs % B18) h.1
    obtain ⟨ih_all, ih_q, ih_qs⟩ := ih (a2 + 1) (q / B18) (qs / B18) (by omega) h.2
    refine ⟨?_, ?_, ?_⟩
    · intro j2 hj2 a1 ha1
      rcases j2 with _ | j2
      · have := h0_all a1 (by omega)
        rw [slotVal_mod_B18 q a1 (by omega), slotVal_mod_B18 qs a1 (by omega),
          ZMod.natCast_mod] at this
        simp only [mul_zero, add_zero, Nat.sub_zero, zero_add] at this ⊢
        refine ⟨this.1, this.2.1, ?_⟩
        rw [this.2.2]; push_cast; ring
      · have := ih_all j2 (by omega) a1 (by omega)
        rw [slotVal_div_B18, slotVal_div_B18] at this
        have hidx : 18 + (a1 + 18 * j2) = a1 + 18 * (j2 + 1) := by ring
        have ha2' : a2 + 1 + j2 = a2 + (j2 + 1) := by omega
        have hsub : r + 1 - (j2 + 1) - a1 = r - j2 - a1 := by omega
        rwa [hidx, ha2', ← hsub] at this
    · rw [Finset.sum_range_succ']
      have hdiv : q = q % B18 + B18 * (q / B18) := (Nat.mod_add_div q B18).symm
      conv_lhs => rw [hdiv, h0_q, ih_q]
      rw [add_comm]
      congr 1
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j2 _ => ?_
        have hsub : r + 1 - (j2 + 1) = r - j2 := by omega
        rw [hsub, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a1 _ => ?_
        rw [slotVal_div_B18, ← B1_pow_18]
        have hidx : 18 + (a1 + 18 * j2) = a1 + 18 * (j2 + 1) := by ring
        rw [hidx, ← mul_assoc, mul_comm (B1 ^ 18), mul_assoc, ← pow_add,
          show 18 + (a1 + 18 * j2) = a1 + 18 * (j2 + 1) by ring]
      · simp only [Nat.sub_zero, mul_zero, add_zero]
        refine Finset.sum_congr rfl fun a1 ha1 => ?_
        have ha1' : a1 < 18 := by have := Finset.mem_range.mp ha1; omega
        rw [slotVal_mod_B18 q a1 ha1']
    · rw [Finset.sum_range_succ']
      have hdiv : qs = qs % B18 + B18 * (qs / B18) := (Nat.mod_add_div qs B18).symm
      conv_lhs => rw [hdiv, h0_qs, ih_qs]
      rw [add_comm]
      congr 1
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j2 _ => ?_
        have hsub : r + 1 - (j2 + 1) = r - j2 := by omega
        rw [hsub, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a1 _ => ?_
        rw [slotVal_div_B18, ← B1_pow_18]
        have hidx : 18 + (a1 + 18 * j2) = a1 + 18 * (j2 + 1) := by ring
        rw [hidx, ← mul_assoc, mul_comm (B1 ^ 18), mul_assoc, ← pow_add,
          show 18 + (a1 + 18 * j2) = a1 + 18 * (j2 + 1) by ring]
      · simp only [Nat.sub_zero, mul_zero, add_zero]
        refine Finset.sum_congr rfl fun a1 ha1 => ?_
        have ha1' : a1 < 18 := by have := Finset.mem_range.mp ha1; omega
        rw [slotVal_mod_B18 qs a1 ha1']

lemma checkFactSimplexOff_sound (d off q qs : ℕ) (hd : d + off ≤ 14)
    (h : checkFactSimplexOff d off q qs = 0) :
    IsSimplexPacked d 19 q ∧ IsSimplexPacked d 19 qs ∧
    ∀ α : HomMI d,
      (slotVal qs (slotMI α.val) : ZMod 19) =
        (miFact (α.val + off • unitMI 0) : ZMod 19) * (slotVal q (slotMI α.val) : ZMod 19) := by
  have hmain :
      ∀ n a0 q qs, n + a0 ≤ 14 → checkFactSimplexOff n a0 q qs = 0 →
      (∀ j0 ≤ n, ∀ a2 ≤ n - j0, ∀ a1 ≤ n - j0 - a2,
        slotVal q (slot3 j0 a1 a2) < 19 ∧ slotVal qs (slot3 j0 a1 a2) < 19 ∧
        (slotVal qs (slot3 j0 a1 a2) : ZMod 19) =
          (fact19 (a0 + j0) : ZMod 19) * (fact19 a2 : ZMod 19) * (fact19 a1 : ZMod 19) *
          (fact19 (n - j0 - a2 - a1) : ZMod 19) * (slotVal q (slot3 j0 a1 a2) : ZMod 19)) ∧
      q = ∑ j0 ∈ Finset.range (n + 1), ∑ a2 ∈ Finset.range (n - j0 + 1),
        ∑ a1 ∈ Finset.range (n - j0 - a2 + 1), slotVal q (slot3 j0 a1 a2) * B1 ^ (slot3 j0 a1 a2) ∧
      qs = ∑ j0 ∈ Finset.range (n + 1), ∑ a2 ∈ Finset.range (n - j0 + 1),
        ∑ a1 ∈ Finset.range (n - j0 - a2 + 1), slotVal qs (slot3 j0 a1 a2) * B1 ^ (slot3 j0 a1 a2) := by
    intro n
    induction n with
    | zero =>
      intro a0 q qs _ h0
      simp only [checkFactSimplexOff, Nat.add_eq_zero_iff] at h0
      have hq : q < 19 := by omega
      have hqs : qs < 19 := by omega
      have heq := distNat_eq_zero h0.2
      have hqB : q < B1 := lt_trans hq (by decide)
      have hqsB : qs < B1 := lt_trans hqs (by decide)
      refine ⟨?_, by simp [slotVal, slot3, Nat.mod_eq_of_lt hqB],
        by simp [slotVal, slot3, Nat.mod_eq_of_lt hqsB]⟩
      intro j0 hj0 a2 ha2 a1 ha1
      have hj00 : j0 = 0 := by omega
      have ha20 : a2 = 0 := by omega
      have ha10 : a1 = 0 := by omega
      subst hj00; subst ha20; subst ha10
      simp only [slotVal, slot3, mul_zero, add_zero, pow_zero, Nat.div_one,
        Nat.mod_eq_of_lt hqB, Nat.mod_eq_of_lt hqsB, Nat.sub_zero, show fact19 0 = 1 from rfl, Nat.cast_one, mul_one]
      refine ⟨hq, hqs, ?_⟩
      rw [heq, ZMod.natCast_mod]; push_cast; ring
    | succ n ih =>
      intro a0 q qs hna hs
      simp only [checkFactSimplexOff, Nat.add_eq_zero_iff] at hs
      obtain ⟨h0_all, h0_q, h0_qs⟩ :=
        checkFactPlane_sound (fact19 a0) (n + 1) 0 (q % B324) (qs % B324) (by omega) hs.1
      obtain ⟨ih_all, ih_q, ih_qs⟩ := ih (a0 + 1) (q / B324) (qs / B324) (by omega) hs.2
      refine ⟨?_, ?_, ?_⟩
      · intro j0 hj0 a2 ha2 a1 ha1
        rcases j0 with _ | j0
        · have := h0_all a2 (by omega) a1 (by omega)
          rw [slotVal_mod_B324 q (a1 + 18 * a2) (by omega),
            slotVal_mod_B324 qs (a1 + 18 * a2) (by omega)] at this
          simpa [slot3] using this
        · have := ih_all j0 (by omega) a2 (by omega) a1 (by omega)
          rw [slotVal_div_B324, slotVal_div_B324] at this
          have hidx : 324 + slot3 j0 a1 a2 = slot3 (j0 + 1) a1 a2 := by unfold slot3; ring
          have ha0' : a0 + 1 + j0 = a0 + (j0 + 1) := by omega
          have hsub : n + 1 - (j0 + 1) - a2 - a1 = n - j0 - a2 - a1 := by omega
          rwa [hidx, ha0', ← hsub] at this
      · rw [Finset.sum_range_succ']
        have hdiv : q = q % B324 + B324 * (q / B324) := (Nat.mod_add_div q B324).symm
        conv_lhs => rw [hdiv, h0_q, ih_q]
        rw [add_comm]
        congr 1
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j0 _ => ?_
          have hsub : n + 1 - (j0 + 1) = n - j0 := by omega
          rw [hsub, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a2 _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a1 _ => ?_
          rw [slotVal_div_B324, ← B1_pow_324]
          have hidx : 324 + slot3 j0 a1 a2 = slot3 (j0 + 1) a1 a2 := by unfold slot3; ring
          rw [hidx, ← mul_assoc, mul_comm (B1 ^ 324), mul_assoc, ← pow_add,
            show 324 + slot3 j0 a1 a2 = slot3 (j0 + 1) a1 a2 by unfold slot3; ring]
        · simp only [Nat.sub_zero]
          refine Finset.sum_congr rfl fun a2 ha2 => Finset.sum_congr rfl fun a1 ha1 => ?_
          have ha2' : a2 ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha2)
          have ha1' : a1 ≤ n + 1 - a2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha1)
          rw [slotVal_mod_B324 q (a1 + 18 * a2) (by omega)]; simp [slot3]
      · rw [Finset.sum_range_succ']
        have hdiv : qs = qs % B324 + B324 * (qs / B324) := (Nat.mod_add_div qs B324).symm
        conv_lhs => rw [hdiv, h0_qs, ih_qs]
        rw [add_comm]
        congr 1
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j0 _ => ?_
          have hsub : n + 1 - (j0 + 1) = n - j0 := by omega
          rw [hsub, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a2 _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a1 _ => ?_
          rw [slotVal_div_B324, ← B1_pow_324]
          have hidx : 324 + slot3 j0 a1 a2 = slot3 (j0 + 1) a1 a2 := by unfold slot3; ring
          rw [hidx, ← mul_assoc, mul_comm (B1 ^ 324), mul_assoc, ← pow_add,
            show 324 + slot3 j0 a1 a2 = slot3 (j0 + 1) a1 a2 by unfold slot3; ring]
        · simp only [Nat.sub_zero]
          refine Finset.sum_congr rfl fun a2 ha2 => Finset.sum_congr rfl fun a1 ha1 => ?_
          have ha2' : a2 ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha2)
          have ha1' : a1 ≤ n + 1 - a2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha1)
          rw [slotVal_mod_B324 qs (a1 + 18 * a2) (by omega)]; simp [slot3]
  obtain ⟨hall, hq_sum, hqs_sum⟩ := hmain d off q qs hd h
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro α; have hα := α.property; rw [miDeg_eq] at hα
    exact (hall (α.val 0) (by omega) (α.val 2) (by omega) (α.val 1) (by omega)).1
  · conv_lhs => rw [hq_sum]
    conv_rhs => rw [sum_homMI_eq_nested d]
    refine Finset.sum_congr rfl fun a0 ha0 => Finset.sum_congr rfl fun a2 ha2 =>
      Finset.sum_congr rfl fun a1 ha1 => ?_
    have := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha0)
    have := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha2)
    have := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha1)
    have hle : a0 + a1 + a2 ≤ d := by omega
    simp only [hle, ↓reduceDIte]; rfl
  · intro α; have hα := α.property; rw [miDeg_eq] at hα
    exact (hall (α.val 0) (by omega) (α.val 2) (by omega) (α.val 1) (by omega)).2.1
  · conv_lhs => rw [hqs_sum]
    conv_rhs => rw [sum_homMI_eq_nested d]
    refine Finset.sum_congr rfl fun a0 ha0 => Finset.sum_congr rfl fun a2 ha2 =>
      Finset.sum_congr rfl fun a1 ha1 => ?_
    have := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha0)
    have := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha2)
    have := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha1)
    have hle : a0 + a1 + a2 ≤ d := by omega
    simp only [hle, ↓reduceDIte]; rfl
  · intro α
    have hα := α.property; rw [miDeg_eq] at hα
    have h1 := (hall (α.val 0) (by omega) (α.val 2) (by omega) (α.val 1) (by omega)).2.2
    have ha3 : d - α.val 0 - α.val 2 - α.val 1 = α.val 3 := by omega
    rw [ha3, fact19_eq_mod _ (by omega), fact19_eq_mod _ (by omega),
      fact19_eq_mod _ (by omega), fact19_eq_mod _ (by omega)] at h1
    unfold slotMI
    rw [h1]
    have hmf : (miFact (α.val + off • unitMI 0) : ZMod 19) =
        ((off + α.val 0).factorial : ZMod 19) * ((α.val 2).factorial : ZMod 19) *
        ((α.val 1).factorial : ZMod 19) * ((α.val 3).factorial : ZMod 19) := by
      unfold miFact
      rw [Fin.prod_univ_four]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, unitMI, ↓reduceIte,
        show (1 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 0 by decide,
        show (3 : Fin 4) ≠ 0 by decide, mul_one, mul_zero, add_zero, Nat.add_comm (α.val 0) off]
      push_cast; ring
    rw [hmf]

/-- Horner-style exact cube reversal `revSimplex d W`, placing `W(δ)` at `slot3 (d - δ 0) (d - δ 1) (d - δ 2)`. -/
def revLineAcc : ℕ → ℕ → ℕ → ℕ
  | 0, x, acc => acc * B1 + (x % B1)
  | n + 1, x, acc => revLineAcc n (x / B1) (acc * B1 + (x % B1))

def revPlaneAcc (d : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, x, acc => acc * B18 + revLineAcc d (x % B18) 0
  | n + 1, x, acc => revPlaneAcc d n (x / B18) (acc * B18 + revLineAcc d (x % B18) 0)

def revCubeAcc (d : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, x, acc => acc * B324 + revPlaneAcc d d (x % B324) 0
  | n + 1, x, acc => revCubeAcc d n (x / B324) (acc * B324 + revPlaneAcc d d (x % B324) 0)

def revSimplex (d W : ℕ) : ℕ := revCubeAcc d d W 0

lemma revLineAcc_eq (n x acc : ℕ) :
    revLineAcc n x acc =
      acc * B1 ^ (n + 1) + ∑ a1 ∈ Finset.range (n + 1), slotVal x a1 * B1 ^ (n - a1) := by
  induction n generalizing x acc with
  | zero => simp [revLineAcc, slotVal]
  | succ n ih =>
    rw [revLineAcc, ih (x / B1) (acc * B1 + x % B1)]
    conv_rhs => rw [Finset.sum_range_succ']
    simp only [slotVal_div_B1, Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
    have h0 : x % B1 = slotVal x 0 := by simp [slotVal]
    rw [h0, show B1 ^ (n + 1 + 1) = B1 * B1 ^ (n + 1) by rw [pow_succ']]
    ring

lemma revPlaneAcc_eq (d n x acc : ℕ) (hd : d ≤ 17) :
    revPlaneAcc d n x acc =
      acc * B18 ^ (n + 1) +
        ∑ a2 ∈ Finset.range (n + 1), ∑ a1 ∈ Finset.range (d + 1),
          slotVal x (a1 + 18 * a2) * B1 ^ (d - a1 + 18 * (n - a2)) := by
  induction n generalizing x acc with
  | zero =>
    simp only [revPlaneAcc, revLineAcc_eq, zero_mul, zero_add, pow_one, Finset.sum_range_one,
      mul_zero, add_zero, Nat.sub_zero]
    congr 1
    refine Finset.sum_congr rfl fun a1 ha1 => ?_
    have ha1' : a1 < 18 := by have := Finset.mem_range.mp ha1; omega
    rw [slotVal_mod_B18 x a1 ha1']
  | succ n ih =>
    rw [revPlaneAcc, ih (x / B18) (acc * B18 + revLineAcc d (x % B18) 0),
      revLineAcc_eq, zero_mul, zero_add]
    conv_rhs => rw [Finset.sum_range_succ']
    rw [add_mul, mul_assoc, ← pow_succ', add_assoc]
    congr 1
    rw [add_comm (∑ k ∈ Finset.range (n + 1), _)]
    congr 1
    · rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a1 ha1 => ?_
      have ha1' : a1 < 18 := by have := Finset.mem_range.mp ha1; omega
      rw [slotVal_mod_B18 x a1 ha1', ← B1_pow_18, ← pow_mul, mul_assoc, ← pow_add]
      simp only [mul_zero, add_zero, Nat.sub_zero]
    · refine Finset.sum_congr rfl fun a2 _ => Finset.sum_congr rfl fun a1 _ => ?_
      rw [slotVal_div_B18]
      have h1 : 18 + (a1 + 18 * a2) = a1 + 18 * (a2 + 1) := by ring
      have h2 : n + 1 - (a2 + 1) = n - a2 := by omega
      rw [h1, h2]

lemma revCubeAcc_eq (d n x acc : ℕ) (hd : d ≤ 17) :
    revCubeAcc d n x acc =
      acc * B324 ^ (n + 1) +
        ∑ a0 ∈ Finset.range (n + 1), ∑ a2 ∈ Finset.range (d + 1), ∑ a1 ∈ Finset.range (d + 1),
          slotVal x (slot3 a0 a1 a2) * B1 ^ (slot3 (n - a0) (d - a1) (d - a2)) := by
  induction n generalizing x acc with
  | zero =>
    simp only [revCubeAcc, revPlaneAcc_eq d d _ 0 hd, zero_mul, zero_add, pow_one,
      Finset.sum_range_one, Nat.sub_zero]
    congr 1
    refine Finset.sum_congr rfl fun a2 ha2 => Finset.sum_congr rfl fun a1 ha1 => ?_
    have := Finset.mem_range.mp ha2; have := Finset.mem_range.mp ha1
    rw [slotVal_mod_B324 x (a1 + 18 * a2) (by omega)]
    simp [slot3]
  | succ n ih =>
    rw [revCubeAcc, ih (x / B324) (acc * B324 + revPlaneAcc d d (x % B324) 0),
      revPlaneAcc_eq d d _ 0 hd, zero_mul, zero_add]
    conv_rhs => rw [Finset.sum_range_succ']
    rw [add_mul, mul_assoc, ← pow_succ', add_assoc]
    congr 1
    rw [add_comm (∑ k ∈ Finset.range (n + 1), _)]
    congr 1
    · rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a2 ha2 => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a1 ha1 => ?_
      have := Finset.mem_range.mp ha2; have := Finset.mem_range.mp ha1
      rw [slotVal_mod_B324 x (a1 + 18 * a2) (by omega), ← B1_pow_324, ← pow_mul, mul_assoc, ← pow_add]
      simp only [Nat.sub_zero, slot3, mul_zero, add_zero]
    · refine Finset.sum_congr rfl fun a0 _ => Finset.sum_congr rfl fun a2 _ =>
        Finset.sum_congr rfl fun a1 _ => ?_
      rw [slotVal_div_B324]
      have h1 : 324 + slot3 a0 a1 a2 = slot3 (a0 + 1) a1 a2 := by unfold slot3; ring
      have h2 : n + 1 - (a0 + 1) = n - a0 := by omega
      rw [h1, h2]

lemma revSimplex_eq_sum {d M W : ℕ} (hd : d ≤ 17) (hM : M ≤ B1) (hW : IsSimplexPacked d M W) :
    revSimplex d W =
      ∑ δ : HomMI d, slotVal W (slotMI δ.val) * B1 ^ (slot3 (d - δ.val 0) (d - δ.val 1) (d - δ.val 2)) := by
  unfold revSimplex
  rw [revCubeAcc_eq d d W 0 hd, zero_mul, zero_add, sum_homMI_eq_nested d]
  have hzero_out (a0 a1 a2 : ℕ) (h0 : a0 ≤ d) (h1 : a1 ≤ d) (h2 : a2 ≤ d) (hgt : ¬(a0 + a1 + a2 ≤ d)) :
      slotVal W (slot3 a0 a1 a2) = 0 := by
    rw [hW.2, slotVal_sum_inj Finset.univ (fun δ : HomMI d => slotMI δ.val)
      (fun δ => slotVal W (slotMI δ.val)) 5832 (fun a _ b _ h => slotMI_inj hd h)
      (fun a _ => slotMI_lt hd a) (fun a _ => lt_of_lt_of_le (hW.1 a) hM)]
    have hno : ¬∃ δ ∈ (Finset.univ : Finset (HomMI d)), slotMI δ.val = slot3 a0 a1 a2 := by
      rintro ⟨δ, _, hδ⟩
      have hδd := δ.property; rw [miDeg_eq] at hδd
      have h3 := slot3_inj (a0 := δ.val 0) (a1 := δ.val 1) (a2 := δ.val 2)
        (b0 := a0) (b1 := a1) (b2 := a2) (by omega) (by omega) (by omega) (by omega) hδ
      omega
    simp only [hno, ↓reduceDIte]
  refine Finset.sum_congr rfl fun a0 ha0 => ?_
  have ha0' : a0 ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha0)
  rw [← Finset.sum_subset (s₁ := Finset.range (d - a0 + 1)) (Finset.range_mono (by omega))]
  · refine Finset.sum_congr rfl fun a2 ha2 => ?_
    have ha2' : a2 ≤ d - a0 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha2)
    rw [← Finset.sum_subset (s₁ := Finset.range (d - a0 - a2 + 1)) (Finset.range_mono (by omega))]
    · refine Finset.sum_congr rfl fun a1 ha1 => ?_
      have ha1' : a1 ≤ d - a0 - a2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha1)
      have hle : a0 + a1 + a2 ≤ d := by omega
      simp only [hle, ↓reduceDIte]; rfl
    · intro a1 ha1 hnot
      have ha1' : a1 ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha1)
      have hgt : ¬(a0 + a1 + a2 ≤ d) := by have := Finset.mem_range.not.mp hnot; omega
      rw [hzero_out a0 a1 a2 ha0' ha1' (by omega) hgt, zero_mul]
  · intro a2 ha2 hnot
    have ha2' : a2 ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha2)
    have hgt2 : d - a0 < a2 := by have := Finset.mem_range.not.mp hnot; omega
    refine Finset.sum_eq_zero fun a1 ha1 => ?_
    have ha1' : a1 ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha1)
    rw [hzero_out a0 a1 a2 ha0' ha1' ha2' (by omega), zero_mul]

/-- **Carry-free reversed cross-correlation identity**:
for `A : Fin 4 → ℕ` (degree `d1`) and `W : Fin 4 → ℕ` (degree `d2 ≤ d1`, `d1 + d2 ≤ 17`),
extracting slot `slotMI γ` after dividing `∑ m, A m * revSimplex d2 (W m)` by `B1 ^ (d2 * 343)`
gives the EXACT inner product `∑ m, ∑ α : HomMI d1, (x^γ * decodeZ19 d2 (W m)).coeff α * A_m(α)`! -/
theorem slotVal_rev_mul_div {d1 d2 : ℕ} (hle : d2 ≤ d1) (hsum : d1 + d2 ≤ 17)
    (A W : Fin 4 → ℕ)
    (hA : ∀ m : Fin 4, IsSimplexPacked d1 19 (A m))
    (hW : ∀ m : Fin 4, IsSimplexPacked d2 19 (W m))
    (hB : 4 * Fintype.card (HomMI d2) * 361 < B1)
    (γ : HomMI (d1 - d2)) :
    (slotVal ((∑ m : Fin 4, A m * revSimplex d2 (W m)) / B1 ^ (d2 * 343)) (slotMI γ.val) : ZMod 19) =
      ∑ m : Fin 4, ∑ α : HomMI d1,
        (MvPolynomial.monomial (miToFinsupp γ.val) (1 : ZMod 19) * decodeZ19 d2 (W m)).coeff
          (miToFinsupp α.val) * ((slotVal (A m) (slotMI α.val) : ℕ) : ZMod 19) := by
  let S := (Finset.univ : Finset (Fin 4)) ×ˢ ((Finset.univ : Finset (HomMI d1)) ×ˢ (Finset.univ : Finset (HomMI d2)))
  let idx : Fin 4 × HomMI d1 × HomMI d2 → ℕ := fun p =>
    slot3 (p.2.1.val 0 + (d2 - p.2.2.val 0))
          (p.2.1.val 1 + (d2 - p.2.2.val 1))
          (p.2.1.val 2 + (d2 - p.2.2.val 2))
  have hexpand : (∑ m : Fin 4, A m * revSimplex d2 (W m)) =
      ∑ s ∈ Finset.range 5832,
        (∑ p ∈ S.filter (fun p => idx p = s),
          slotVal (A p.1) (slotMI p.2.1.val) * slotVal (W p.1) (slotMI p.2.2.val)) * B1 ^ s := by
    have h1 : (∑ m : Fin 4, A m * revSimplex d2 (W m)) =
        ∑ p ∈ S, (slotVal (A p.1) (slotMI p.2.1.val) * slotVal (W p.1) (slotMI p.2.2.val)) * B1 ^ (idx p) := by
      have hterm (m : Fin 4) : A m * revSimplex d2 (W m) =
          ∑ α : HomMI d1, ∑ δ : HomMI d2,
            (slotVal (A m) (slotMI α.val) * slotVal (W m) (slotMI δ.val)) * B1 ^ (idx (m, α, δ)) := by
        conv_lhs => rw [(hA m).2, revSimplex_eq_sum (by omega) (by decide) (hW m)]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun δ _ => ?_
        have hidx : slotMI α.val + slot3 (d2 - δ.val 0) (d2 - δ.val 1) (d2 - δ.val 2) = idx (m, α, δ) := by
          unfold idx slotMI slot3; ring
        conv_rhs => rw [← hidx, pow_add]
        ring
      simp_rw [hterm]
      rw [← Finset.sum_product']
      have h2 : (∑ x ∈ (Finset.univ : Finset (Fin 4)) ×ˢ (Finset.univ : Finset (HomMI d1)),
          ∑ δ : HomMI d2, (slotVal (A x.1) (slotMI x.2.val) * slotVal (W x.1) (slotMI δ.val)) *
            B1 ^ idx (x.1, x.2, δ)) =
          ∑ p ∈ S, (slotVal (A p.1) (slotMI p.2.1.val) * slotVal (W p.1) (slotMI p.2.2.val)) * B1 ^ idx p := by
        simp only [S, Finset.sum_product]
      exact h2
    rw [h1]
    rw [← Finset.sum_fiberwise_of_maps_to (g := idx) (t := Finset.range 5832) (fun p _ => by
      have hα := p.2.1.property; rw [miDeg_eq] at hα
      have hδ := p.2.2.property; rw [miDeg_eq] at hδ
      exact Finset.mem_range.mpr (slot3_lt (by omega) (by omega) (by omega)))]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2]
  let coeff_s : ℕ → ℕ := fun s =>
    ∑ p ∈ S.filter (fun p => idx p = s),
      slotVal (A p.1) (slotMI p.2.1.val) * slotVal (W p.1) (slotMI p.2.2.val)
  have hcoeff_lt (s : ℕ) (_ : s < 5832) : coeff_s s < B1 := by
    let F := S.filter (fun p => idx p = s)
    have hcard : F.card ≤ 4 * Fintype.card (HomMI d2) := by
      have hinj : Set.InjOn (fun p : Fin 4 × HomMI d1 × HomMI d2 => (p.1, p.2.2)) (F : Set _) := by
        intro p hp q hq heq
        have hp' := (Finset.mem_filter.mp hp).2
        have hq' := (Finset.mem_filter.mp hq).2
        have hpair := Prod.mk.inj heq
        have hm : p.1 = q.1 := hpair.1
        have hδ : p.2.2 = q.2.2 := hpair.2
        have hαp := p.2.1.property; rw [miDeg_eq] at hαp
        have hαq := q.2.1.property; rw [miDeg_eq] at hαq
        have hδp := p.2.2.property; rw [miDeg_eq] at hδp
        have hδq := q.2.2.property; rw [miDeg_eq] at hδq
        have h3 := slot3_inj (by omega) (by omega) (by omega) (by omega) (hp'.trans hq'.symm)
        have hα : p.2.1 = q.2.1 := by
          apply Subtype.ext; funext i
          have hd0 : p.2.2.val 0 = q.2.2.val 0 := congrFun (congrArg Subtype.val hδ) 0
          have hd1 : p.2.2.val 1 = q.2.2.val 1 := congrFun (congrArg Subtype.val hδ) 1
          have hd2 : p.2.2.val 2 = q.2.2.val 2 := congrFun (congrArg Subtype.val hδ) 2
          fin_cases i <;> simp <;> omega
        exact Prod.ext hm (Prod.ext hα hδ)
      calc F.card = (F.image fun p => (p.1, p.2.2)).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.univ : Finset (Fin 4 × HomMI d2)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = 4 * Fintype.card (HomMI d2) := by simp [Fintype.card_prod]
    calc coeff_s s
        ≤ ∑ _p ∈ F, 361 := Finset.sum_le_sum fun p _ => by
          have h1 := (hA p.1).1 p.2.1
          have h2 := (hW p.1).1 p.2.2
          have : slotVal (A p.1) (slotMI p.2.1.val) * slotVal (W p.1) (slotMI p.2.2.val) ≤ 18 * 18 :=
            Nat.mul_le_mul (by omega) (by omega)
          omega
      _ = F.card * 361 := by simp [Finset.sum_const]
      _ ≤ 4 * Fintype.card (HomMI d2) * 361 := Nat.mul_le_mul_right _ hcard
      _ < B1 := hB
  rw [slotVal_div_pow, hexpand, slotVal_sum_range 5832 coeff_s hcoeff_lt]
  have hγ := γ.property; rw [miDeg_eq] at hγ
  have htarget_eq : d2 * 343 + slotMI γ.val = slot3 (γ.val 0 + d2) (γ.val 1 + d2) (γ.val 2 + d2) := by
    unfold slotMI slot3; ring
  have htarget_lt : d2 * 343 + slotMI γ.val < 5832 := by
    rw [htarget_eq]; exact slot3_lt (by omega) (by omega) (by omega)
  simp only [htarget_lt, ↓reduceIte]
  dsimp only [coeff_s]
  rw [Nat.cast_sum]
  have hiff (p : Fin 4 × HomMI d1 × HomMI d2) :
      idx p = d2 * 343 + slotMI γ.val ↔ p.2.1.val = γ.val + p.2.2.val := by
    have hα := p.2.1.property; rw [miDeg_eq] at hα
    have hδ := p.2.2.property; rw [miDeg_eq] at hδ
    rw [htarget_eq]
    constructor
    · intro h
      have h3 := slot3_inj (by omega) (by omega) (by omega) (by omega) h
      funext i; fin_cases i <;> simp <;> omega
    · intro h
      have h0 := congrFun h 0; have h1 := congrFun h 1; have h2 := congrFun h 2
      simp only [Pi.add_apply] at h0 h1 h2
      unfold idx slot3; omega
  have hfilt : S.filter (fun p => idx p = d2 * 343 + slotMI γ.val) =
      S.filter (fun p => p.2.1.val = γ.val + p.2.2.val) := by
    ext p; simp [hiff]
  rw [hfilt]
  have hrhs_term (m : Fin 4) (α : HomMI d1) :
      (MvPolynomial.monomial (miToFinsupp γ.val) (1 : ZMod 19) * decodeZ19 d2 (W m)).coeff
        (miToFinsupp α.val) =
      ∑ δ ∈ (Finset.univ : Finset (HomMI d2)).filter (fun δ => α.val = γ.val + δ.val),
        ((slotVal (W m) (slotMI δ.val) : ℕ) : ZMod 19) := by
    unfold decodeZ19
    rw [Finset.mul_sum, MvPolynomial.coeff_sum]
    simp_rw [MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.coeff_monomial]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext δ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h; funext k; have hk := congrFun (congrArg DFunLike.coe h) k
      simpa [miToFinsupp_apply, add_apply] using hk
    · intro h; ext k; have hk := congrFun h k
      simpa [miToFinsupp_apply, add_apply] using hk
  simp_rw [hrhs_term, Finset.sum_mul]
  rw [Finset.sum_filter]
  simp only [S, Finset.sum_product]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun δ _ => ?_
  split_ifs <;> simp [Nat.cast_mul, mul_comm]

end FactAndRev

/-! ### 5. Bridging to `mapStep7Poly`, `b_alg`, `c_alg`, and `M_half` over `ZMod 19` -/

section BridgeZ19

/-- `X : Fin (D + 1) → ℕ` encodes the exact degree-`≤ D` truncation of `P` over `ZMod 19`. -/
def PolyTrunc19 (D : ℕ) (P : MvPolynomial (Fin 4) (ZMod 19)) (X : Fin (D + 1) → ℕ) : Prop :=
  ∀ d : Fin (D + 1),
    IsSimplexPacked d.val 19 (X d) ∧
    ∀ α : HomMI d.val, P.coeff (miToFinsupp α.val) = ((slotVal (X d) (slotMI α.val) : ℕ) : ZMod 19)

lemma polyTrunc19_coeff {D : ℕ} {P : MvPolynomial (Fin 4) (ZMod 19)} {X : Fin (D + 1) → ℕ}
    (h : PolyTrunc19 D P X) {α : MI 4} (hα : miDeg α ≤ D) :
    P.coeff (miToFinsupp α) =
      ((slotVal (X ⟨miDeg α, by omega⟩) (slotMI α) : ℕ) : ZMod 19) :=
  (h ⟨miDeg α, by omega⟩).2 ⟨α, rfl⟩

lemma polyTrunc19_mono {D₁ D₂ : ℕ} (hle : D₁ ≤ D₂) {P : MvPolynomial (Fin 4) (ZMod 19)}
    {X : Fin (D₂ + 1) → ℕ} (h : PolyTrunc19 D₂ P X) :
    PolyTrunc19 D₁ P (fun d => X ⟨d.val, by omega⟩) :=
  fun d => h ⟨d.val, by omega⟩

/-- Verify degree-`d` slice of a product `P * Q = R` (mod `x^{D+1}`). -/
lemma polyTrunc19_mul {D : ℕ} (hD : D ≤ 14)
    {P Q R : MvPolynomial (Fin 4) (ZMod 19)}
    {XP XQ XR : Fin (D + 1) → ℕ}
    (hP : PolyTrunc19 D P XP) (hQ : PolyTrunc19 D Q XQ)
    (hR_chk : ∀ d : Fin (D + 1), checkSimplex d.val (XR d) = 0)
    (hsum : ∀ d : Fin (D + 1),
      sumSimplex d.val
        ((∑ k : Fin (d.val + 1), XP ⟨k.val, Nat.lt_of_lt_of_le k.isLt d.isLt⟩ *
            XQ ⟨d.val - k.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) d.isLt⟩) +
          18 * XR d) = 0)
    (hPR : ∀ α : MI 4, miDeg α ≤ D → R.coeff (miToFinsupp α) = (P * Q).coeff (miToFinsupp α)) :
    PolyTrunc19 D R XR := by
  intro d
  have hR_pack : IsSimplexPacked d.val 19 (XR d) :=
    isSimplexPacked_of_checkSimplex d.val (XR d) (by omega) (hR_chk d)
  refine ⟨hR_pack, fun α => ?_⟩
  have hterm_pack (k : Fin (d.val + 1)) :
      IsSimplexPacked d.val (max 1 (Fintype.card (HomMI (min k.val (d.val - k.val))) * (19 * 19)))
        (XP ⟨k.val, Nat.lt_of_lt_of_le k.isLt d.isLt⟩ *
          XQ ⟨d.val - k.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) d.isLt⟩) ∧
      decodeZ19 d.val (XP ⟨k.val, Nat.lt_of_lt_of_le k.isLt d.isLt⟩ *
          XQ ⟨d.val - k.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) d.isLt⟩) =
        decodeZ19 k.val (XP ⟨k.val, Nat.lt_of_lt_of_le k.isLt d.isLt⟩) *
        decodeZ19 (d.val - k.val) (XQ ⟨d.val - k.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) d.isLt⟩) := by
    have heq : k.val + (d.val - k.val) = d.val := by omega
    have hmin_le : min k.val (d.val - k.val) ≤ 7 := by omega
    have hcard_le : Fintype.card (HomMI (min k.val (d.val - k.val))) ≤ 120 := by
      have : ∀ m ≤ 7, Fintype.card (HomMI m) ≤ 120 := by
        intro m hm; interval_cases m <;>
          simp [card_HomMI_formula, Fin.sum_univ_succ]
      exact this _ hmin_le
    have hB1 : Fintype.card (HomMI (min k.val (d.val - k.val))) * (19 * 19) ≤ B1 := by
      have : B1 = 16777216 := rfl; omega
    have h := isSimplexPacked_mul (d1 := k.val) (d2 := d.val - k.val) (by omega)
      (hP ⟨k.val, Nat.lt_of_lt_of_le k.isLt d.isLt⟩).1
      (hQ ⟨d.val - k.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) d.isLt⟩).1 hB1
    rw [heq] at h
    exact h
  have hsum_B : (∑ k : Fin (d.val + 1), max 1 (Fintype.card (HomMI (min k.val (d.val - k.val))) * (19 * 19))) ≤ B1 - 361 := by
    have hle : (∑ k : Fin (d.val + 1), max 1 (Fintype.card (HomMI (min k.val (d.val - k.val))) * (19 * 19))) ≤
        ∑ _k : Fin (d.val + 1), (120 * 361 : ℕ) := by
      refine Finset.sum_le_sum fun k _ => ?_
      have hmin_le : min k.val (d.val - k.val) ≤ 7 := by omega
      have hcard_le : Fintype.card (HomMI (min k.val (d.val - k.val))) ≤ 120 := by
        have : ∀ m ≤ 7, Fintype.card (HomMI m) ≤ 120 := by
          intro m hm; interval_cases m <;> simp [card_HomMI_formula, Fin.sum_univ_succ]
        exact this _ hmin_le
      omega
    have hcard_d : (∑ _k : Fin (d.val + 1), (120 * 361 : ℕ)) = (d.val + 1) * (120 * 361) := by
      simp [Finset.sum_const]
    have : B1 = 16777216 := rfl
    omega
  have hsum_pack := isSimplexPacked_sum Finset.univ (d := d.val) (by omega)
    (fun k : Fin (d.val + 1) => max 1 (Fintype.card (HomMI (min k.val (d.val - k.val))) * (19 * 19)))
    (fun k => XP ⟨k.val, Nat.lt_of_lt_of_le k.isLt d.isLt⟩ *
      XQ ⟨d.val - k.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) d.isLt⟩)
    (fun k _ => (hterm_pack k).1) (by omega)
  have h18_pack := isSimplexPacked_const_mul (d := d.val) (by omega) 18 hR_pack (by decide)
  have htot := isSimplexPacked_add (by omega) hsum_pack.1 h18_pack.1 (by
    have : B1 = 16777216 := rfl; omega)
  have hdec0 : decodeZ19 d.val
      ((∑ k : Fin (d.val + 1), XP ⟨k.val, Nat.lt_of_lt_of_le k.isLt d.isLt⟩ *
          XQ ⟨d.val - k.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) d.isLt⟩) + 18 * XR d) = 0 :=
    decodeZ19_eq_zero_of_sumSimplex (by omega) (hsum d)
  rw [htot.2.2, hsum_pack.2.2, h18_pack.2.2] at hdec0
  have h18_eq : ((18 : ℕ) : ZMod 19) = (-1 : ZMod 19) := by decide
  rw [h18_eq, map_neg, map_one, neg_mul, one_mul, add_neg_eq_zero] at hdec0
  have hcoeff := congrArg (fun p : MvPolynomial (Fin 4) (ZMod 19) => p.coeff (miToFinsupp α.val)) hdec0
  rw [coeff_decodeZ19, MvPolynomial.coeff_sum] at hcoeff
  rw [hPR α.val (by rw [α.property]; omega), MvPolynomial.coeff_mul, ← hcoeff]
  simp_rw [(hterm_pack _).2, MvPolynomial.coeff_mul]
  have hanti_eq (k : Fin (d.val + 1)) :
      (∑ p ∈ Finset.antidiagonal (miToFinsupp α.val),
        (decodeZ19 k.val (XP ⟨k.val, Nat.lt_of_lt_of_le k.isLt d.isLt⟩)).coeff p.1 *
        (decodeZ19 (d.val - k.val) (XQ ⟨d.val - k.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) d.isLt⟩)).coeff p.2) =
      ∑ p ∈ (Finset.antidiagonal (miToFinsupp α.val)).filter (fun p => miDeg (fun i => p.1 i) = k.val),
        P.coeff p.1 * Q.coeff p.2 := by
    let S := (Finset.antidiagonal (miToFinsupp α.val)).filter (fun p => miDeg (fun i => p.1 i) = k.val)
    rw [← Finset.sum_subset (s₁ := S) (Finset.filter_subset _ _)]
    · refine Finset.sum_congr rfl fun p hp => ?_
      have hmem := Finset.mem_filter.mp hp
      have hadd := Finset.mem_antidiagonal.mp hmem.1
      have hd1 : miDeg (fun i => p.1 i) = k.val := hmem.2
      have hd2 : miDeg (fun i => p.2 i) = d.val - k.val := by
        have hsum_deg : miDeg (fun i => p.1 i) + miDeg (fun i => p.2 i) = d.val := by
          unfold miDeg; rw [← Finset.sum_add_distrib]
          have : (∑ i : Fin 4, (p.1 i + p.2 i)) = miDeg α.val := by
            refine Finset.sum_congr rfl fun i _ => ?_
            have hi := congrFun (congrArg DFunLike.coe hadd) i
            simpa [miToFinsupp_apply] using hi
          rw [this, α.property]
        omega
      let β₁ : HomMI k.val := ⟨fun i => p.1 i, hd1⟩
      let β₂ : HomMI (d.val - k.val) := ⟨fun i => p.2 i, hd2⟩
      have hb1 : miToFinsupp β₁.val = p.1 := by ext i; rfl
      have hb2 : miToFinsupp β₂.val = p.2 := by ext i; rfl
      rw [← hb1, ← hb2, coeff_decodeZ19, coeff_decodeZ19,
        (hP ⟨k.val, Nat.lt_of_lt_of_le k.isLt d.isLt⟩).2 β₁,
        (hQ ⟨d.val - k.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) d.isLt⟩).2 β₂]
    · intro p _ hnot
      have hne : miDeg (fun i => p.1 i) ≠ k.val := fun hk => hnot (Finset.mem_filter.mpr ⟨‹_›, hk⟩)
      have hz : (decodeZ19 k.val (XP ⟨k.val, Nat.lt_of_lt_of_le k.isLt d.isLt⟩)).coeff p.1 = 0 := by
        by_contra h0; exact hne (isDeg_decodeZ19 k.val _ p.1 h0)
      rw [hz, zero_mul]
  simp_rw [hanti_eq]
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun p : (Fin 4 →₀ ℕ) × (Fin 4 →₀ ℕ) =>
      (⟨min (miDeg (fun i => p.1 i)) d.val, by omega⟩ : Fin (d.val + 1)))
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr ?_ fun _ _ => rfl
  ext p
  simp only [Finset.mem_filter, Finset.mem_antidiagonal, Fin.ext_iff]
  refine ⟨fun ⟨hp, hm⟩ => ⟨hp, ?_⟩, fun ⟨hp, hm⟩ => ⟨hp, ?_⟩⟩
  · have hle : miDeg (fun i => p.1 i) ≤ d.val := by
      have hsum_deg : miDeg (fun i => p.1 i) + miDeg (fun i => p.2 i) = d.val := by
        unfold miDeg; rw [← Finset.sum_add_distrib]
        have hsum : (∑ i : Fin 4, (p.1 i + p.2 i)) = miDeg α.val := by
          refine Finset.sum_congr rfl fun i _ => ?_
          have hi := congrFun (congrArg DFunLike.coe hp) i
          simpa [miToFinsupp_apply] using hi
        rw [hsum, α.property]
      omega
    simpa [Nat.min_eq_left hle] using hm
  · rw [hm, Nat.min_eq_left (by omega)]

/-- Bounded-degree uniqueness of `b_alg` (`miDeg α ≤ 12`). -/
theorem b_alg_unique_le {K : Type*} [CommRing K] {inv2 inv6 : K} (h2 : (2 : K) * inv2 = 1)
    {A0inv : Matrix (Fin 7) (Fin 7) K}
    (hinv : A0inv * A0_int.map (Int.cast : ℤ → K) = 1)
    (b' : Fin 10 → Fin 3 → MI 4 → K)
    (hfree : ∀ (c' c : Fin 3) (α : MI 4), miDeg α ≤ 12 →
      b' ⟨7 + c'.val, by omega⟩ c α = if c' = c ∧ α = 0 then 1 else 0)
    (heq : ∀ (a : Fin 7) (c : Fin 3) (α : MI 4), miDeg α ≤ 12 →
      (∑ s : Fin 7, ∑ γ ∈ miLeFinset α,
        (A_poly K inv2 inv6 a s).coeff (miToFinsupp γ) * b' ⟨s.val, by omega⟩ c (α - γ)) +
        (F_poly K inv2 inv6 a c).coeff (miToFinsupp α) = 0)
    (s : Fin 10) (c : Fin 3) (α : MI 4) (hα : miDeg α ≤ 12) :
    b' s c α = b_alg inv2 inv6 A0inv s c α := by
  induction hd : miDeg α using Nat.strong_induction_on generalizing α s with
  | ind d ih =>
    by_cases hs : s.val < 7
    · let s0 : Fin 7 := ⟨s.val, hs⟩
      have hs_eq : s = ⟨s0.val, by omega⟩ := rfl
      rw [hs_eq, b_alg_pivot]
      have hsplit (a : Fin 7) :
          (∑ s' : Fin 7, (A0_int a s' : K) * b' ⟨s'.val, by omega⟩ c α) =
          -((F_poly K inv2 inv6 a c).coeff (miToFinsupp α) +
            ∑ s' : Fin 7, ∑ γ ∈ (miLeFinset α).erase 0,
              (A_poly K inv2 inv6 a s').coeff (miToFinsupp γ) *
                b_alg inv2 inv6 A0inv ⟨s'.val, by omega⟩ c (α - γ)) := by
        have h0 := heq a c α hα
        have hterm (s' : Fin 7) :
            (∑ γ ∈ miLeFinset α, (A_poly K inv2 inv6 a s').coeff (miToFinsupp γ) *
              b' ⟨s'.val, by omega⟩ c (α - γ)) =
            (A0_int a s' : K) * b' ⟨s'.val, by omega⟩ c α +
            ∑ γ ∈ (miLeFinset α).erase 0, (A_poly K inv2 inv6 a s').coeff (miToFinsupp γ) *
              b_alg inv2 inv6 A0inv ⟨s'.val, by omega⟩ c (α - γ) := by
          have h0mem : (0 : MI 4) ∈ miLeFinset α := mem_miLeFinset.mpr fun _ => Nat.zero_le _
          have hα0 : α - (0 : MI 4) = α := funext fun i => Nat.sub_zero (α i)
          rw [← Finset.add_sum_erase _ _ h0mem, miToFinsupp_zero, coeff_zero_A_poly h2, hα0]
          congr 1
          refine Finset.sum_congr rfl fun γ hγ => ?_
          have hmem := Finset.mem_erase.mp hγ
          have hlt : miDeg (α - γ) < d := hd ▸ miDeg_sub_lt (mem_miLeFinset.mp hmem.2) hmem.1
          rw [ih (miDeg (α - γ)) hlt _ _ (by omega) rfl]
        simp_rw [hterm, Finset.sum_add_distrib] at h0
        calc (∑ s' : Fin 7, (A0_int a s' : K) * b' ⟨s'.val, by omega⟩ c α)
            = ((∑ s' : Fin 7, (A0_int a s' : K) * b' ⟨s'.val, by omega⟩ c α) +
                (∑ s' : Fin 7, ∑ γ ∈ (miLeFinset α).erase 0,
                  (A_poly K inv2 inv6 a s').coeff (miToFinsupp γ) *
                    b_alg inv2 inv6 A0inv ⟨s'.val, by omega⟩ c (α - γ)) +
                (F_poly K inv2 inv6 a c).coeff (miToFinsupp α)) -
              ((F_poly K inv2 inv6 a c).coeff (miToFinsupp α) +
                ∑ s' : Fin 7, ∑ γ ∈ (miLeFinset α).erase 0,
                  (A_poly K inv2 inv6 a s').coeff (miToFinsupp γ) *
                    b_alg inv2 inv6 A0inv ⟨s'.val, by omega⟩ c (α - γ)) := by ring
          _ = -((F_poly K inv2 inv6 a c).coeff (miToFinsupp α) +
                ∑ s' : Fin 7, ∑ γ ∈ (miLeFinset α).erase 0,
                  (A_poly K inv2 inv6 a s').coeff (miToFinsupp γ) *
                    b_alg inv2 inv6 A0inv ⟨s'.val, by omega⟩ c (α - γ)) := by rw [h0, zero_sub]
      calc b' ⟨s0.val, by omega⟩ c α
          = ∑ s' : Fin 7, (if s0 = s' then (1 : K) else 0) * b' ⟨s'.val, by omega⟩ c α := by
            rw [Finset.sum_eq_single s0]
            · simp
            · intro s' _ hne; simp [Ne.symm hne]
            · intro h; exact (h (Finset.mem_univ _)).elim
        _ = ∑ s' : Fin 7, (∑ a : Fin 7, A0inv s0 a * (A0_int a s' : K)) * b' ⟨s'.val, by omega⟩ c α := by
            refine Finset.sum_congr rfl fun s' _ => ?_
            have hm := congrFun (congrFun hinv s0) s'
            simp only [Matrix.mul_apply, Matrix.one_apply, Matrix.map_apply] at hm
            rw [← hm]
        _ = ∑ a : Fin 7, A0inv s0 a * ∑ s' : Fin 7, (A0_int a s' : K) * b' ⟨s'.val, by omega⟩ c α := by
            simp_rw [Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun s' _ => by ring
        _ = -∑ a : Fin 7, A0inv s0 a *
              ((F_poly K inv2 inv6 a c).coeff (miToFinsupp α) +
                ∑ s' : Fin 7, ∑ γ ∈ (miLeFinset α).erase 0,
                  (A_poly K inv2 inv6 a s').coeff (miToFinsupp γ) *
                    b_alg inv2 inv6 A0inv ⟨s'.val, by omega⟩ c (α - γ)) := by
            simp_rw [hsplit, mul_neg, Finset.sum_neg_distrib]
    · have hs7 : 7 ≤ s.val := Nat.not_lt.mp hs
      let c' : Fin 3 := ⟨s.val - 7, by omega⟩
      have hseq : s = ⟨7 + c'.val, by omega⟩ := Fin.ext (by simp [c']; omega)
      rw [hseq, hfree c' c α hα, b_alg_free]

/-- `A0inv` specialized to `ZMod 19`. -/
noncomputable def A0inv_19 : Matrix (Fin 7) (Fin 7) (ZMod 19) := A0inv_Z6.map phi19

lemma A0inv_19_mul_A0 : A0inv_19 * A0_int.map (Int.cast : ℤ → ZMod 19) = 1 := by
  ext i j
  have h := congrArg phi19 (congrFun (congrFun A0inv_Z6_mul_A0_Z6 i) j)
  simpa [A0inv_19, Matrix.mul_apply, Matrix.one_apply, Matrix.map_apply, map_sum, map_mul] using h

/-- The `5460 × 5460` reduced matrix over `ZMod 19`. -/
noncomputable def M_19 : Matrix RowIdx ColIdx (ZMod 19) := M_alg (10 : ZMod 19) (16 : ZMod 19) A0inv_19

lemma map_M_alg_phi19 : (M_alg inv2_Z6 inv6_Z6 A0inv_Z6).map phi19 = M_19 := by
  rw [map_M_alg, phi19_inv2, phi19_inv6]; rfl

/-- Column-factorial-scaled matrix `M_half := M_19 * diag(β!)`, which has identical rank to `M_19`
and exact monomial-basis polynomial-operator action! -/
noncomputable def M_half : Matrix RowIdx ColIdx (ZMod 19) :=
  M_19 * Matrix.diagonal (fun col : ColIdx => (miFact col.1.val : ZMod 19))

lemma miFact_ne_zero_z19 {α : MI 4} (hα : miDeg α ≤ 12) : (miFact α : ZMod 19) ≠ 0 := by
  have hle (i : Fin 4) : α i ≤ 12 := by
    have := Finset.single_le_sum (f := α) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    exact le_trans this hα
  unfold miFact
  rw [Fin.prod_univ_four]
  push_cast
  have hf (n : ℕ) (hn : n ≤ 12) : (n.factorial : ZMod 19) ≠ 0 := by
    interval_cases n <;> decide
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (hf _ (hle 0)) (hf _ (hle 1))) (hf _ (hle 2))) (hf _ (hle 3))

lemma M_half_rank_eq : M_half.rank = M_19.rank := by
  let D : Matrix ColIdx ColIdx (ZMod 19) :=
    Matrix.diagonal (fun col : ColIdx => (miFact col.1.val : ZMod 19))
  let Dinv : Matrix ColIdx ColIdx (ZMod 19) :=
    Matrix.diagonal (fun col : ColIdx => (miFact col.1.val : ZMod 19)⁻¹)
  have hDD : D * Dinv = 1 := by
    ext i j; simp only [D, Dinv, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with h
    · exact mul_inv_cancel₀ (miFact_ne_zero_z19 i.1.property)
    · rfl
  have hle1 : M_half.rank ≤ M_19.rank := by
    rw [← Matrix.finrank_range_mulVecLin, ← Matrix.finrank_range_mulVecLin]
    refine Submodule.finrank_mono ?_
    rintro _ ⟨v, rfl⟩
    refine ⟨D *ᵥ v, ?_⟩
    simp only [M_half, D, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]
  have hle2 : M_19.rank ≤ M_half.rank := by
    rw [← Matrix.finrank_range_mulVecLin, ← Matrix.finrank_range_mulVecLin]
    refine Submodule.finrank_mono ?_
    rintro _ ⟨v, rfl⟩
    refine ⟨Dinv *ᵥ v, ?_⟩
    have hM : M_half = M_19 * D := rfl
    simp only [Matrix.mulVecLin_apply, hM, Matrix.mulVec_mulVec, Matrix.mul_assoc, hDD, Matrix.mul_one]
  exact le_antisymm hle1 hle2

lemma miFall_mul_miFact_eq {α β : MI 4} (hle : ∀ k : Fin 4, β k ≤ α k) :
    miFall α (α - β) * miFact β = miFact α := by
  unfold miFall miFact
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  have hk := hle k
  have h1 : (α k).descFactorial (α k - β k) = (α k - β k).factorial * (α k).choose (α k - β k) :=
    Nat.descFactorial_eq_factorial_mul_choose (α k) (α k - β k)
  have h2 : (α k).choose (α k - β k) * (α k - β k).factorial * (β k).factorial = (α k).factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (Nat.sub_le (α k) (β k))
    rwa [Nat.sub_sub_self hk] at this
  calc (α k).descFactorial (α k - β k) * (β k).factorial
      = (α k).choose (α k - β k) * (α k - β k).factorial * (β k).factorial := by rw [h1]; ring
    _ = (α k).factorial := h2

lemma miFact_add_unitMI (β : MI 4) (i : Fin 4) :
    miFact (β + unitMI i) = (β i + 1) * miFact β := by
  unfold miFact
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have hi : (β + unitMI i) i = β i + 1 := by simp [unitMI]
  rw [hi, Nat.factorial_succ, mul_assoc]
  congr 2
  refine Finset.prod_congr rfl fun j hj => ?_
  have hne : j ≠ i := (Finset.mem_erase.mp hj).1
  simp [unitMI, hne]

lemma sum_miLeFinset_eq_sum_coeff_mul {d : ℕ} (f : MI 4 → ZMod 19)
    (g : Fin (d + 1) → MvPolynomial (Fin 4) (ZMod 19))
    (_hg : ∀ r : Fin (d + 1), IsDeg r.val (g r))
    (α : MI 4) (hα : miDeg α = d) :
    (∑ γ ∈ miLeFinset α,
      f γ * (g ⟨miDeg (α - γ), Nat.lt_succ_of_le (hα ▸ miDeg_le_of_le (fun _k => Nat.sub_le _ _))⟩).coeff
          (miToFinsupp (α - γ))) =
    ∑ k : Fin (d + 1),
      (polyOfHom (fun γ : HomMI k.val => f γ.val) *
        g ⟨d - k.val, Nat.lt_succ_of_le (Nat.sub_le d k.val)⟩).coeff
        (miToFinsupp α) := by
  cases hα
  have hrhs_term (k : Fin (miDeg α + 1)) :
      (polyOfHom (fun γ : HomMI k.val => f γ.val) *
        g ⟨miDeg α - k.val, Nat.lt_succ_of_le (Nat.sub_le (miDeg α) k.val)⟩).coeff (miToFinsupp α) =
      ∑ γ ∈ (miLeFinset α).filter (fun γ => miDeg γ = k.val),
        f γ * (g ⟨miDeg (α - γ), Nat.lt_succ_of_le (miDeg_le_of_le (fun k => Nat.sub_le _ _))⟩).coeff
            (miToFinsupp (α - γ)) := by
    rw [MvPolynomial.coeff_mul]
    let S := (Finset.antidiagonal (miToFinsupp α)).filter (fun p => miDeg (fun i => p.1 i) = k.val)
    rw [← Finset.sum_subset (s₁ := S) (Finset.filter_subset _ _)]
    · refine Finset.sum_bij'
        (fun p _ => fun i => p.1 i)
        (fun γ _ => (miToFinsupp γ, miToFinsupp (α - γ)))
        ?_ ?_ ?_ ?_ ?_
      · intro p hp
        have hmem := Finset.mem_filter.mp hp
        have hadd := Finset.mem_antidiagonal.mp hmem.1
        refine Finset.mem_filter.mpr ⟨mem_miLeFinset.mpr fun i => ?_, hmem.2⟩
        have hi := congrFun (congrArg DFunLike.coe hadd) i
        simp only [add_apply, miToFinsupp_apply] at hi
        omega
      · intro γ hγ
        have hmem := Finset.mem_filter.mp hγ
        have hle := mem_miLeFinset.mp hmem.1
        refine Finset.mem_filter.mpr ⟨Finset.mem_antidiagonal.mpr ?_, ?_⟩
        · ext i; simp only [add_apply, miToFinsupp_apply, Pi.sub_apply]
          exact Nat.add_sub_of_le (hle i)
        · exact hmem.2
      · intro p hp
        have hadd := Finset.mem_antidiagonal.mp (Finset.mem_filter.mp hp).1
        refine Prod.ext (by ext i; rfl) (by
          ext i
          have hi := congrFun (congrArg DFunLike.coe hadd) i
          simp only [add_apply, miToFinsupp_apply, Pi.sub_apply] at hi ⊢
          omega)
      · intro γ _; funext i; rfl
      · intro p hp
        have hmem := Finset.mem_filter.mp hp
        have hadd := Finset.mem_antidiagonal.mp hmem.1
        let γ : HomMI k.val := ⟨fun i => p.1 i, hmem.2⟩
        have hp1 : p.1 = miToFinsupp γ.val := by ext i; rfl
        have hp2 : p.2 = miToFinsupp (α - γ.val) := by
          ext i
          have hi := congrFun (congrArg DFunLike.coe hadd) i
          simp only [add_apply, miToFinsupp_apply, Pi.sub_apply, γ] at hi ⊢
          omega
        have hdeg_sub : miDeg (α - γ.val) = miDeg α - k.val := by
          have hle : ∀ i, γ.val i ≤ α i := fun i => by
            have hi := congrFun (congrArg DFunLike.coe hadd) i
            simp only [add_apply, miToFinsupp_apply] at hi
            have hg : γ.val i = p.1 i := rfl
            omega
          have hadd_deg : miDeg γ.val + miDeg (α - γ.val) = miDeg α := by
            unfold miDeg; rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => Nat.add_sub_of_le (hle i)
          have hγd := γ.property; omega
        have hfin : (⟨miDeg α - k.val, Nat.lt_succ_of_le (Nat.sub_le (miDeg α) k.val)⟩ : Fin (miDeg α + 1)) =
            ⟨miDeg (α - γ.val), Nat.lt_succ_of_le (miDeg_le_of_le (fun j => Nat.sub_le _ _))⟩ :=
          Fin.ext hdeg_sub.symm
        rw [hp1, hp2, coeff_polyOfHom_eq, hfin]
        simp only [miToFinsupp_apply]
    · intro p _ hnot
      have hne : miDeg (fun i => p.1 i) ≠ k.val := fun hk => hnot (Finset.mem_filter.mpr ⟨‹_›, hk⟩)
      have hz : (polyOfHom (fun γ : HomMI k.val => f γ.val)).coeff p.1 = 0 := by
        by_contra h0
        exact hne (isDeg_polyOfHom _ p.1 h0)
      rw [hz, zero_mul]
  simp_rw [hrhs_term]
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun γ : MI 4 => (⟨min (miDeg γ) (miDeg α), by omega⟩ : Fin (miDeg α + 1)))
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr ?_ fun _ _ => rfl
  ext γ
  simp only [Finset.mem_filter, Fin.ext_iff]
  refine ⟨fun ⟨hγ, hm⟩ => ⟨hγ, ?_⟩, fun ⟨hγ, hm⟩ => ⟨hγ, ?_⟩⟩
  · have hle : miDeg γ ≤ miDeg α := miDeg_le_of_le (mem_miLeFinset.mp hγ)
    simpa [Nat.min_eq_left hle] using hm
  · rw [hm, Nat.min_eq_left (by omega)]

/-- Exact polynomial-operator action of `M_half` on a monomial-basis polynomial triple `U c d`. -/
theorem M_half_mulVec_eq (U : Fin 3 → Fin 13 → MvPolynomial (Fin 4) (ZMod 19))
    (hU : ∀ c d, IsDeg d.val (U c d)) (α : LeMI 11) (m : Fin 4) :
    let v : ColIdx → ZMod 19 := fun col => (U col.2 ⟨miDeg col.1.val, by have := col.1.property; omega⟩).coeff (miToFinsupp col.1.val)
    (M_half *ᵥ v) (α, m) =
      (miFact α.val : ZMod 19) *
        ∑ c : Fin 3, (
          (∑ k : Fin (miDeg α.val + 1),
            (polyOfHom (fun γ : HomMI k.val => c_alg (10 : ZMod 19) (16 : ZMod 19) A0inv_19 m c γ.val) *
              U c ⟨miDeg α.val - k.val, by have := α.property; omega⟩).coeff (miToFinsupp α.val)) +
          ∑ i : Fin 4, ∑ k : Fin (miDeg α.val + 1),
            (polyOfHom (fun γ : HomMI k.val => b_alg (10 : ZMod 19) (16 : ZMod 19) A0inv_19 (symId i m) c γ.val) *
              MvPolynomial.pderiv i (U c ⟨miDeg α.val - k.val + 1, by have := α.property; omega⟩)).coeff (miToFinsupp α.val)) := by
  intro v
  have hMhalf (col : ColIdx) :
      M_half (α, m) col = M_19 (α, m) col * (miFact col.1.val : ZMod 19) := by
    simp [M_half, Matrix.mul_diagonal]
  conv_rhs => rw [Finset.mul_sum]
  simp only [Matrix.mulVec, dotProduct, hMhalf, mul_assoc]
  unfold M_19 M_alg
  simp only [Matrix.of_apply, add_mul, Finset.sum_add_distrib]
  rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [mul_add]
  refine congrArg₂ (· + ·) ?_ ?_
  · -- `C` term
    rw [← sum_miLeFinset_eq_sum_coeff_mul (d := miDeg α.val)
      (f := fun γ => c_alg (10 : ZMod 19) (16 : ZMod 19) A0inv_19 m c γ)
      (g := fun r => U c ⟨r.val, by have := α.property; omega⟩)
      (fun r => hU c ⟨r.val, by have := α.property; omega⟩) α.val rfl]
    let S := (Finset.univ : Finset (LeMI 12)).filter (fun β => ∀ k : Fin 4, β.val k ≤ α.val k)
    rw [← Finset.sum_subset (s₁ := S) (Finset.filter_subset _ _)]
    · rw [Finset.mul_sum]
      refine Finset.sum_bij'
        (fun β _ => α.val - β.val)
        (fun γ _ => ⟨α.val - γ, le_trans (miDeg_le_of_le fun k => Nat.sub_le _ _) (le_trans α.property (by omega))⟩)
        ?_ ?_ ?_ ?_ ?_
      · intro β _; exact mem_miLeFinset.mpr fun k => Nat.sub_le _ _
      · intro γ _
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun k => Nat.sub_le _ _⟩
      · intro β hβ
        have hle := (Finset.mem_filter.mp hβ).2
        apply Subtype.ext; funext k; exact Nat.sub_sub_self (hle k)
      · intro γ hγ
        have hle := mem_miLeFinset.mp hγ
        funext k; exact Nat.sub_sub_self (hle k)
      · intro β hβ
        have hle := (Finset.mem_filter.mp hβ).2
        have hsub : α.val - (α.val - β.val) = β.val := funext fun k => Nat.sub_sub_self (hle k)
        have hmf : ((miFall α.val (α.val - β.val) : ℕ) : ZMod 19) * (miFact β.val : ZMod 19) =
            (miFact α.val : ZMod 19) := by
          rw [← Nat.cast_mul, miFall_mul_miFact_eq hle]
        split_ifs with h
        swap; · exact (h hle).elim
        dsimp only [v]
        simp_rw [hsub]
        calc ((miFall α.val (α.val - β.val) : ℕ) : ZMod 19) *
              c_alg 10 16 A0inv_19 m c (α.val - β.val) *
              ((miFact β.val : ZMod 19) * (U c ⟨miDeg β.val, _⟩).coeff (miToFinsupp β.val))
            = (((miFall α.val (α.val - β.val) : ℕ) : ZMod 19) * (miFact β.val : ZMod 19)) *
              (c_alg 10 16 A0inv_19 m c (α.val - β.val) *
                (U c ⟨miDeg β.val, _⟩).coeff (miToFinsupp β.val)) := by ring
          _ = (miFact α.val : ZMod 19) *
              (c_alg 10 16 A0inv_19 m c (α.val - β.val) *
                (U c ⟨miDeg β.val, _⟩).coeff (miToFinsupp β.val)) := by rw [hmf]
    · intro β _ hnot
      have hne : ¬(∀ k : Fin 4, β.val k ≤ α.val k) := fun h =>
        hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      split_ifs with h
      · exact (hne h).elim
      · exact zero_mul _
  · -- `B` term
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← sum_miLeFinset_eq_sum_coeff_mul (d := miDeg α.val)
      (f := fun γ => b_alg (10 : ZMod 19) (16 : ZMod 19) A0inv_19 (symId i m) c γ)
      (g := fun r => MvPolynomial.pderiv i (U c ⟨r.val + 1, by have := α.property; omega⟩))
      (fun r => by simpa using isDeg_pderiv i (hU c ⟨r.val + 1, by have := α.property; omega⟩)) α.val rfl]
    let S := (Finset.univ : Finset (LeMI 12)).filter
      (fun β => 1 ≤ β.val i ∧ ∀ k : Fin 4, (β.val - unitMI i) k ≤ α.val k)
    rw [← Finset.sum_subset (s₁ := S) (Finset.filter_subset _ _)]
    · rw [Finset.mul_sum]
      refine Finset.sum_bij'
        (fun β _ => α.val - (β.val - unitMI i))
        (fun γ _ => ⟨(α.val - γ) + unitMI i, by
          rw [miDeg_add, miDeg_unitMI]
          have hle := miDeg_le_of_le (β := α.val - γ) (α := α.val) (fun k => Nat.sub_le _ _)
          have := α.property; omega⟩)
        ?_ ?_ ?_ ?_ ?_
      · intro β _; exact mem_miLeFinset.mpr fun k => Nat.sub_le _ _
      · intro γ _
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
        · simp [unitMI]
        · intro k
          have hsub : ((α.val - γ) + unitMI i - unitMI i) k = (α.val - γ) k := by
            simp only [Pi.sub_apply, Pi.add_apply]; omega
          rw [hsub]; exact Nat.sub_le _ _
      · intro β hβ
        have hmem := (Finset.mem_filter.mp hβ).2
        apply Subtype.ext; funext k
        have hsub : (α.val - (α.val - (β.val - unitMI i))) k = (β.val - unitMI i) k :=
          Nat.sub_sub_self (hmem.2 k)
        simp only [Pi.add_apply, hsub, Pi.sub_apply]
        by_cases hki : k = i
        · subst hki; simp only [unitMI, ↓reduceIte]; have := hmem.1; omega
        · simp only [unitMI, hki, ↓reduceIte, Nat.sub_zero, add_zero]
      · intro γ hγ
        have hle := mem_miLeFinset.mp hγ
        funext k
        have hsub : ((α.val - γ) + unitMI i - unitMI i) k = (α.val - γ) k := by
          simp only [Pi.sub_apply, Pi.add_apply]; omega
        simp only [Pi.sub_apply, hsub]
        exact Nat.sub_sub_self (hle k)
      · intro β hβ
        have hmem := (Finset.mem_filter.mp hβ).2
        let β' := β.val - unitMI i
        have hβ_eq : β.val = β' + unitMI i := by
          funext k; by_cases hki : k = i
          · subst hki; simp only [β', Pi.add_apply, Pi.sub_apply, unitMI, ↓reduceIte]
            have := hmem.1; omega
          · simp only [β', Pi.add_apply, Pi.sub_apply, unitMI, hki, ↓reduceIte, Nat.sub_zero, add_zero]
        have hsub : α.val - (α.val - β') = β' := funext fun k => Nat.sub_sub_self (hmem.2 k)
        have hdeg : miDeg β.val = miDeg β' + 1 := by rw [hβ_eq, miDeg_add, miDeg_unitMI]
        have hmf : ((miFall α.val (α.val - β') : ℕ) : ZMod 19) * (miFact β.val : ZMod 19) =
            (miFact α.val : ZMod 19) * ((β' i + 1 : ℕ) : ZMod 19) := by
          rw [hβ_eq, miFact_add_unitMI]
          have h1 := miFall_mul_miFact_eq hmem.2
          have hnat : miFall α.val (α.val - β') * ((β' i + 1) * miFact β') =
              miFact α.val * (β' i + 1) := by
            calc miFall α.val (α.val - β') * ((β' i + 1) * miFact β')
                = (miFall α.val (α.val - β') * miFact β') * (β' i + 1) := by ring
              _ = miFact α.val * (β' i + 1) := by rw [h1]
          rw [← Nat.cast_mul, ← Nat.cast_mul, hnat]
        have hpd : (MvPolynomial.pderiv i (U c ⟨miDeg β' + 1, by
            have := miDeg_le_of_le hmem.2; have := α.property; omega⟩)).coeff (miToFinsupp β') =
            (U c ⟨miDeg β.val, by have := β.property; omega⟩).coeff (miToFinsupp β.val) *
              ((β' i + 1 : ℕ) : ZMod 19) := by
          rw [MvPolynomial.coeff_pderiv]
          have hfs : miToFinsupp β' + Finsupp.single i 1 = miToFinsupp β.val := by
            ext k; rw [hβ_eq]; by_cases hki : k = i
            · subst hki; simp [miToFinsupp_apply, unitMI]
            · simp [miToFinsupp_apply, unitMI, hki]
          have hfin : (⟨miDeg β' + 1, by
              have := miDeg_le_of_le hmem.2; have := α.property; omega⟩ : Fin 13) =
              ⟨miDeg β.val, by have := β.property; omega⟩ := Fin.ext hdeg.symm
          rw [hfs, hfin, miToFinsupp_apply, Nat.cast_add, Nat.cast_one]
        simp only [hmem]
        dsimp only [v]
        change ((miFall α.val (α.val - β') : ℕ) : ZMod 19) *
            b_alg 10 16 A0inv_19 (symId i m) c (α.val - β') *
            ((miFact β.val : ZMod 19) * (U c ⟨miDeg β.val, _⟩).coeff (miToFinsupp β.val)) =
          (miFact α.val : ZMod 19) *
            (b_alg 10 16 A0inv_19 (symId i m) c (α.val - β') *
              (MvPolynomial.pderiv i (U c ⟨miDeg (α.val - (α.val - β')) + 1, _⟩)).coeff
                (miToFinsupp (α.val - (α.val - β'))))
        simp_rw [hsub, hpd]
        calc ((miFall α.val (α.val - β') : ℕ) : ZMod 19) *
              b_alg 10 16 A0inv_19 (symId i m) c (α.val - β') *
              ((miFact β.val : ZMod 19) * (U c ⟨miDeg β.val, _⟩).coeff (miToFinsupp β.val))
            = (((miFall α.val (α.val - β') : ℕ) : ZMod 19) * (miFact β.val : ZMod 19)) *
              (b_alg 10 16 A0inv_19 (symId i m) c (α.val - β') *
                (U c ⟨miDeg β.val, _⟩).coeff (miToFinsupp β.val)) := by ring
          _ = ((miFact α.val : ZMod 19) * ((β' i + 1 : ℕ) : ZMod 19)) *
              (b_alg 10 16 A0inv_19 (symId i m) c (α.val - β') *
                (U c ⟨miDeg β.val, _⟩).coeff (miToFinsupp β.val)) := by rw [hmf]
          _ = (miFact α.val : ZMod 19) *
              (b_alg 10 16 A0inv_19 (symId i m) c (α.val - β') *
                ((U c ⟨miDeg β.val, _⟩).coeff (miToFinsupp β.val) * ((β' i + 1 : ℕ) : ZMod 19))) := by ring
    · intro β _ hnot
      have hne : ¬(1 ≤ β.val i ∧ ∀ k : Fin 4, (β.val - unitMI i) k ≤ α.val k) := fun h =>
        hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      simp only [hne, ↓reduceIte, zero_mul]

/-! ### 6. Direct Raw-to-Factorial Checker, `diffByIdx`, and Single-Call Packed Helpers -/

/-- Check `qs` (`< 19`, zero garbage) equals `(miFact * raw) % 19` directly from an unreduced
`raw` (`< B1` per slot) in a single pass! -/
def checkFactFromRawLine (fPre : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, a1, raw, qs => qs / 19 + distNat qs (((raw % B1) * fPre * fact19 a1) % 19)
  | r + 1, a1, raw, qs =>
      (qs % B1) / 19 + distNat (qs % B1) (((raw % B1) * fPre * fact19 a1 * fact19 (r + 1)) % 19) +
      checkFactFromRawLine fPre r (a1 + 1) (raw / B1) (qs / B1)

def checkFactFromRawPlane (f0 : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, a2, raw, qs => qs / 19 + distNat qs (((raw % B1) * (f0 * fact19 a2)) % 19)
  | r + 1, a2, raw, qs =>
      checkFactFromRawLine (f0 * fact19 a2) (r + 1) 0 (raw % B18) (qs % B18) +
      checkFactFromRawPlane f0 r (a2 + 1) (raw / B18) (qs / B18)

def checkFactFromRawSimplexOff : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, a0, raw, qs => qs / 19 + distNat qs (((raw % B1) * fact19 a0) % 19)
  | d + 1, a0, raw, qs =>
      checkFactFromRawPlane (fact19 a0) (d + 1) 0 (raw % B324) (qs % B324) +
      checkFactFromRawSimplexOff d (a0 + 1) (raw / B324) (qs / B324)

lemma checkFactFromRawLine_sound (fPre r a1 raw qs : ℕ)
    (h : checkFactFromRawLine fPre r a1 raw qs = 0) :
    (∀ j ≤ r, slotVal qs j < 19 ∧
      (slotVal qs j : ZMod 19) =
        (fPre : ZMod 19) * (fact19 (a1 + j) : ZMod 19) * (fact19 (r - j) : ZMod 19) *
        (slotVal raw j : ZMod 19)) ∧
    qs = ∑ j ∈ Finset.range (r + 1), slotVal qs j * B1 ^ j := by
  induction r generalizing a1 raw qs with
  | zero =>
    simp only [checkFactFromRawLine, Nat.add_eq_zero_iff] at h
    have hqs : qs < 19 := by omega
    have heq := distNat_eq_zero h.2
    have hqsB : qs < B1 := lt_trans hqs (by decide)
    refine ⟨?_, by simp [slotVal, Nat.mod_eq_of_lt hqsB]⟩
    intro j hj
    have hj0 : j = 0 := by omega
    subst hj0
    simp only [slotVal, Nat.add_zero, Nat.sub_zero, pow_zero, Nat.div_one,
      Nat.mod_eq_of_lt hqsB, show fact19 0 = 1 from rfl, Nat.cast_one, mul_one]
    refine ⟨hqs, ?_⟩
    rw [heq, ZMod.natCast_mod]; push_cast; ring
  | succ r ih =>
    simp only [checkFactFromRawLine, Nat.add_eq_zero_iff] at h
    have hqs0 : qs % B1 < 19 := by omega
    have heq0 := distNat_eq_zero h.1.2
    obtain ⟨ih_all, ih_qs⟩ := ih (a1 + 1) (raw / B1) (qs / B1) h.2
    refine ⟨?_, ?_⟩
    · intro j hj
      rcases j with _ | j
      · simp only [slotVal, pow_zero, Nat.div_one, Nat.add_zero, Nat.sub_zero]
        refine ⟨hqs0, ?_⟩
        rw [heq0, ZMod.natCast_mod]; push_cast; ring
      · have := ih_all j (by omega)
        rw [slotVal_div_B1, slotVal_div_B1] at this
        have ha : a1 + 1 + j = a1 + (j + 1) := by omega
        have hr : r + 1 - (j + 1) = r - j := by omega
        rwa [ha, ← hr] at this
    · rw [Finset.sum_range_succ']
      have hdiv : qs = qs % B1 + B1 * (qs / B1) := (Nat.mod_add_div qs B1).symm
      conv_lhs => rw [hdiv, ih_qs]
      rw [Finset.mul_sum, add_comm]
      congr 1
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [slotVal_div_B1, pow_succ']; ring
      · simp [slotVal]

lemma checkFactFromRawPlane_sound (f0 r a2 raw qs : ℕ) (hr : r ≤ 17)
    (h : checkFactFromRawPlane f0 r a2 raw qs = 0) :
    (∀ j2 ≤ r, ∀ a1 ≤ r - j2, slotVal qs (a1 + 18 * j2) < 19 ∧
      (slotVal qs (a1 + 18 * j2) : ZMod 19) =
        (f0 : ZMod 19) * (fact19 (a2 + j2) : ZMod 19) * (fact19 a1 : ZMod 19) *
        (fact19 (r - j2 - a1) : ZMod 19) * (slotVal raw (a1 + 18 * j2) : ZMod 19)) ∧
    qs = ∑ j2 ∈ Finset.range (r + 1), ∑ a1 ∈ Finset.range (r - j2 + 1),
      slotVal qs (a1 + 18 * j2) * B1 ^ (a1 + 18 * j2) := by
  induction r generalizing a2 raw qs with
  | zero =>
    simp only [checkFactFromRawPlane, Nat.add_eq_zero_iff] at h
    have hqs : qs < 19 := by omega
    have heq := distNat_eq_zero h.2
    have hqsB : qs < B1 := lt_trans hqs (by decide)
    refine ⟨?_, by simp [slotVal, Nat.mod_eq_of_lt hqsB]⟩
    intro j2 hj2 a1 ha1
    have hj20 : j2 = 0 := by omega
    have ha10 : a1 = 0 := by omega
    subst hj20; subst ha10
    simp only [slotVal, mul_zero, add_zero, pow_zero, Nat.div_one,
      Nat.mod_eq_of_lt hqsB, Nat.sub_zero, show fact19 0 = 1 from rfl, Nat.cast_one, mul_one]
    refine ⟨hqs, ?_⟩
    rw [heq, ZMod.natCast_mod]; push_cast; ring
  | succ r ih =>
    simp only [checkFactFromRawPlane, Nat.add_eq_zero_iff] at h
    obtain ⟨h0_all, h0_qs⟩ :=
      checkFactFromRawLine_sound (f0 * fact19 a2) (r + 1) 0 (raw % B18) (qs % B18) h.1
    obtain ⟨ih_all, ih_qs⟩ := ih (a2 + 1) (raw / B18) (qs / B18) (by omega) h.2
    refine ⟨?_, ?_⟩
    · intro j2 hj2 a1 ha1
      rcases j2 with _ | j2
      · have := h0_all a1 (by omega)
        rw [slotVal_mod_B18 raw a1 (by omega), slotVal_mod_B18 qs a1 (by omega)] at this
        simpa [Nat.cast_mul, mul_assoc] using this
      · have := ih_all j2 (by omega) a1 (by omega)
        rw [slotVal_div_B18, slotVal_div_B18] at this
        have hidx : 18 + (a1 + 18 * j2) = a1 + 18 * (j2 + 1) := by ring
        have ha2' : a2 + 1 + j2 = a2 + (j2 + 1) := by omega
        have hsub : r + 1 - (j2 + 1) - a1 = r - j2 - a1 := by omega
        rwa [hidx, ha2', ← hsub] at this
    · rw [Finset.sum_range_succ']
      have hdiv : qs = qs % B18 + B18 * (qs / B18) := (Nat.mod_add_div qs B18).symm
      conv_lhs => rw [hdiv, h0_qs, ih_qs]
      rw [add_comm]
      congr 1
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j2 _ => ?_
        have hsub : r + 1 - (j2 + 1) = r - j2 := by omega
        rw [hsub, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a1 _ => ?_
        rw [slotVal_div_B18, ← B1_pow_18]
        have hidx : 18 + (a1 + 18 * j2) = a1 + 18 * (j2 + 1) := by ring
        rw [hidx, ← mul_assoc, mul_comm (B1 ^ 18), mul_assoc, ← pow_add,
          show 18 + (a1 + 18 * j2) = a1 + 18 * (j2 + 1) by ring]
      · simp only [Nat.sub_zero, mul_zero, add_zero]
        refine Finset.sum_congr rfl fun a1 ha1 => ?_
        have ha1' : a1 < 18 := by have := Finset.mem_range.mp ha1; omega
        rw [slotVal_mod_B18 qs a1 ha1']

lemma checkFactFromRawSimplexOff_sound (d off raw qs : ℕ) (hd : d + off ≤ 14)
    (h : checkFactFromRawSimplexOff d off raw qs = 0) :
    IsSimplexPacked d 19 qs ∧
    ∀ α : HomMI d,
      (slotVal qs (slotMI α.val) : ZMod 19) =
        (miFact (α.val + off • unitMI 0) : ZMod 19) * (slotVal raw (slotMI α.val) : ZMod 19) := by
  have hmain :
      ∀ n a0 raw qs, n + a0 ≤ 14 → checkFactFromRawSimplexOff n a0 raw qs = 0 →
      (∀ j0 ≤ n, ∀ a2 ≤ n - j0, ∀ a1 ≤ n - j0 - a2,
        slotVal qs (slot3 j0 a1 a2) < 19 ∧
        (slotVal qs (slot3 j0 a1 a2) : ZMod 19) =
          (fact19 (a0 + j0) : ZMod 19) * (fact19 a2 : ZMod 19) * (fact19 a1 : ZMod 19) *
          (fact19 (n - j0 - a2 - a1) : ZMod 19) * (slotVal raw (slot3 j0 a1 a2) : ZMod 19)) ∧
      qs = ∑ j0 ∈ Finset.range (n + 1), ∑ a2 ∈ Finset.range (n - j0 + 1),
        ∑ a1 ∈ Finset.range (n - j0 - a2 + 1), slotVal qs (slot3 j0 a1 a2) * B1 ^ (slot3 j0 a1 a2) := by
    intro n
    induction n with
    | zero =>
      intro a0 raw qs _ h0
      simp only [checkFactFromRawSimplexOff, Nat.add_eq_zero_iff] at h0
      have hqs : qs < 19 := by omega
      have heq := distNat_eq_zero h0.2
      have hqsB : qs < B1 := lt_trans hqs (by decide)
      refine ⟨?_, by simp [slotVal, slot3, Nat.mod_eq_of_lt hqsB]⟩
      intro j0 hj0 a2 ha2 a1 ha1
      have hj00 : j0 = 0 := by omega
      have ha20 : a2 = 0 := by omega
      have ha10 : a1 = 0 := by omega
      subst hj00; subst ha20; subst ha10
      simp only [slotVal, slot3, mul_zero, add_zero, pow_zero, Nat.div_one,
        Nat.mod_eq_of_lt hqsB, Nat.sub_zero, show fact19 0 = 1 from rfl, Nat.cast_one, mul_one]
      refine ⟨hqs, ?_⟩
      rw [heq, ZMod.natCast_mod]; push_cast; ring
    | succ n ih =>
      intro a0 raw qs hna hs
      simp only [checkFactFromRawSimplexOff, Nat.add_eq_zero_iff] at hs
      obtain ⟨h0_all, h0_qs⟩ :=
        checkFactFromRawPlane_sound (fact19 a0) (n + 1) 0 (raw % B324) (qs % B324) (by omega) hs.1
      obtain ⟨ih_all, ih_qs⟩ := ih (a0 + 1) (raw / B324) (qs / B324) (by omega) hs.2
      refine ⟨?_, ?_⟩
      · intro j0 hj0 a2 ha2 a1 ha1
        rcases j0 with _ | j0
        · have := h0_all a2 (by omega) a1 (by omega)
          rw [slotVal_mod_B324 raw (a1 + 18 * a2) (by omega),
            slotVal_mod_B324 qs (a1 + 18 * a2) (by omega)] at this
          simpa [slot3] using this
        · have := ih_all j0 (by omega) a2 (by omega) a1 (by omega)
          rw [slotVal_div_B324, slotVal_div_B324] at this
          have hidx : 324 + slot3 j0 a1 a2 = slot3 (j0 + 1) a1 a2 := by unfold slot3; ring
          have ha0' : a0 + 1 + j0 = a0 + (j0 + 1) := by omega
          have hsub : n + 1 - (j0 + 1) - a2 - a1 = n - j0 - a2 - a1 := by omega
          rwa [hidx, ha0', ← hsub] at this
      · rw [Finset.sum_range_succ']
        have hdiv : qs = qs % B324 + B324 * (qs / B324) := (Nat.mod_add_div qs B324).symm
        conv_lhs => rw [hdiv, h0_qs, ih_qs]
        rw [add_comm]
        congr 1
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j0 _ => ?_
          have hsub : n + 1 - (j0 + 1) = n - j0 := by omega
          rw [hsub, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a2 _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a1 _ => ?_
          rw [slotVal_div_B324, ← B1_pow_324]
          have hidx : 324 + slot3 j0 a1 a2 = slot3 (j0 + 1) a1 a2 := by unfold slot3; ring
          rw [hidx, ← mul_assoc, mul_comm (B1 ^ 324), mul_assoc, ← pow_add,
            show 324 + slot3 j0 a1 a2 = slot3 (j0 + 1) a1 a2 by unfold slot3; ring]
        · simp only [Nat.sub_zero]
          refine Finset.sum_congr rfl fun a2 ha2 => Finset.sum_congr rfl fun a1 ha1 => ?_
          have ha2' : a2 ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha2)
          have ha1' : a1 ≤ n + 1 - a2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha1)
          rw [slotVal_mod_B324 qs (a1 + 18 * a2) (by omega)]; simp [slot3]
  obtain ⟨hall, hqs_sum⟩ := hmain d off raw qs hd h
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro α; have hα := α.property; rw [miDeg_eq] at hα
    exact (hall (α.val 0) (by omega) (α.val 2) (by omega) (α.val 1) (by omega)).1
  · conv_lhs => rw [hqs_sum]
    conv_rhs => rw [sum_homMI_eq_nested d]
    refine Finset.sum_congr rfl fun a0 ha0 => Finset.sum_congr rfl fun a2 ha2 =>
      Finset.sum_congr rfl fun a1 ha1 => ?_
    have := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha0)
    have := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha2)
    have := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha1)
    have hle : a0 + a1 + a2 ≤ d := by omega
    simp only [hle, ↓reduceDIte]; rfl
  · intro α
    have hα := α.property; rw [miDeg_eq] at hα
    have h1 := (hall (α.val 0) (by omega) (α.val 2) (by omega) (α.val 1) (by omega)).2
    have ha3 : d - α.val 0 - α.val 2 - α.val 1 = α.val 3 := by omega
    rw [ha3, fact19_eq_mod _ (by omega), fact19_eq_mod _ (by omega),
      fact19_eq_mod _ (by omega), fact19_eq_mod _ (by omega)] at h1
    unfold slotMI
    rw [h1]
    have hmf : (miFact (α.val + off • unitMI 0) : ZMod 19) =
        ((off + α.val 0).factorial : ZMod 19) * ((α.val 2).factorial : ZMod 19) *
        ((α.val 1).factorial : ZMod 19) * ((α.val 3).factorial : ZMod 19) := by
      unfold miFact
      rw [Fin.prod_univ_four]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, unitMI, ↓reduceIte,
        show (1 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 0 by decide,
        show (3 : Fin 4) ≠ 0 by decide, mul_one, mul_zero, add_zero, Nat.add_comm (α.val 0) off]
      push_cast; ring
    rw [hmf]

/-- Dispatch partial derivative `∂_i u` in `ℕ` using only `u` and `p1 = ∂_1 u`. -/
def diffByIdx (i : Fin 4) (d u p1 : ℕ) : ℕ :=
  match i with
  | ⟨0, _⟩ => diff0Simplex d u
  | ⟨1, _⟩ => p1
  | ⟨2, _⟩ => diff2Simplex d u
  | ⟨3, _⟩ => diff3Simplex d u p1

lemma diffByIdx_sound (i : Fin 4) {d u p1 : ℕ} (hd : d + 1 ≤ 17)
    (h1 : checkDiff1Simplex (d + 1) u p1 = 0) :
    IsSimplexPacked d (19 * (d + 1)) (diffByIdx i (d + 1) u p1) ∧
    decodeZ19 d (diffByIdx i (d + 1) u p1) = MvPolynomial.pderiv i (decodeZ19 (d + 1) u) := by
  obtain ⟨hu, hp1, _, hp1_dec⟩ := checkDiff1Simplex_sound d u p1 hd h1
  fin_cases i
  · obtain ⟨hp, _, hdec⟩ := diff0Simplex_sound hd hu; exact ⟨hp, hdec⟩
  · exact ⟨hp1, hp1_dec⟩
  · obtain ⟨hp, _, hdec⟩ := diff2Simplex_sound hd hu; exact ⟨hp, hdec⟩
  · obtain ⟨hp, _, hdec⟩ := diff3Simplex_sound hd h1; exact ⟨hp, hdec⟩

/-- `PolyTrunc19` for linear combinations `R = ∑ r : Fin n, C (cNat r) * P r` (`n ≤ 16`). -/
lemma polyTrunc19_linComb {D n : ℕ} (hD : D ≤ 14) (hn : n ≤ 16)
    (cNat : Fin n → ℕ) (hc : ∀ r, cNat r < 19)
    {P : Fin n → MvPolynomial (Fin 4) (ZMod 19)} {R : MvPolynomial (Fin 4) (ZMod 19)}
    {XP : Fin n → Fin (D + 1) → ℕ} {XR : Fin (D + 1) → ℕ}
    (hP : ∀ r, PolyTrunc19 D (P r) (XP r))
    (hR_chk : ∀ d : Fin (D + 1), checkSimplex d.val (XR d) = 0)
    (hsum : ∀ d : Fin (D + 1),
      sumSimplex d.val ((∑ r : Fin n, cNat r * XP r d) + 18 * XR d) = 0)
    (hPR : ∀ α : MI 4, miDeg α ≤ D →
      R.coeff (miToFinsupp α) =
        (∑ r : Fin n, MvPolynomial.C (cNat r : ZMod 19) * P r).coeff (miToFinsupp α)) :
    PolyTrunc19 D R XR := by
  intro d
  have hR_pack := isSimplexPacked_of_checkSimplex d.val (XR d) (by omega) (hR_chk d)
  refine ⟨hR_pack, fun α => ?_⟩
  have hterm (r : Fin n) :
      IsSimplexPacked d.val (max 1 (cNat r * 19)) (cNat r * XP r d) ∧
      decodeZ19 d.val (cNat r * XP r d) =
        MvPolynomial.C (cNat r : ZMod 19) * decodeZ19 d.val (XP r d) := by
    have hB : cNat r * 19 ≤ B1 := by
      have := hc r; have : B1 = 16777216 := rfl; omega
    have h := isSimplexPacked_const_mul (d := d.val) (by omega) (cNat r) (hP r d).1 hB
    exact ⟨h.1, h.2.2⟩
  have hsum_B : (∑ r : Fin n, max 1 (cNat r * 19)) ≤ B1 - 361 := by
    have hle : (∑ r : Fin n, max 1 (cNat r * 19)) ≤ ∑ _r : Fin n, (361 : ℕ) :=
      Finset.sum_le_sum fun r _ => by have := hc r; omega
    have hc' : (∑ _r : Fin n, (361 : ℕ)) = n * 361 := by simp [Finset.sum_const]
    have : B1 = 16777216 := rfl; omega
  have hsum_pack := isSimplexPacked_sum Finset.univ (d := d.val) (by omega)
    (fun r : Fin n => max 1 (cNat r * 19)) (fun r => cNat r * XP r d)
    (fun r _ => (hterm r).1) (by omega)
  have h18_pack := isSimplexPacked_const_mul (d := d.val) (by omega) 18 hR_pack (by decide)
  have htot := isSimplexPacked_add (by omega) hsum_pack.1 h18_pack.1 (by
    have : B1 = 16777216 := rfl; omega)
  have hdec0 := decodeZ19_eq_zero_of_sumSimplex (by omega) (hsum d)
  rw [htot.2.2, hsum_pack.2.2, h18_pack.2.2] at hdec0
  have h18_eq : ((18 : ℕ) : ZMod 19) = (-1 : ZMod 19) := by decide
  rw [h18_eq, map_neg, map_one, neg_mul, one_mul, add_neg_eq_zero] at hdec0
  have hcoeff := congrArg (fun p : MvPolynomial (Fin 4) (ZMod 19) => p.coeff (miToFinsupp α.val)) hdec0
  rw [coeff_decodeZ19, MvPolynomial.coeff_sum] at hcoeff
  rw [hPR α.val (by rw [α.property]; omega), MvPolynomial.coeff_sum, ← hcoeff]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [(hterm r).2, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul, coeff_decodeZ19, (hP r d).2 α]

/-- `PolyTrunc19` for a partial derivative `∂_i P` using `diffByIdx`. -/
lemma polyTrunc19_pderiv {D : ℕ} (hD : D ≤ 13) (i : Fin 4)
    {P : MvPolynomial (Fin 4) (ZMod 19)} {XP : Fin (D + 2) → ℕ}
    {P1 XdP : Fin (D + 1) → ℕ}
    (hP : PolyTrunc19 (D + 1) P XP)
    (h1 : ∀ d : Fin (D + 1), checkDiff1Simplex (d.val + 1) (XP ⟨d.val + 1, by omega⟩) (P1 d) = 0)
    (hdP_chk : ∀ d : Fin (D + 1), checkSimplex d.val (XdP d) = 0)
    (hsum : ∀ d : Fin (D + 1),
      sumSimplex d.val (diffByIdx i (d.val + 1) (XP ⟨d.val + 1, by omega⟩) (P1 d) + 18 * XdP d) = 0) :
    PolyTrunc19 D (MvPolynomial.pderiv i P) XdP := by
  intro d
  have hdP_pack := isSimplexPacked_of_checkSimplex d.val (XdP d) (by omega) (hdP_chk d)
  refine ⟨hdP_pack, fun α => ?_⟩
  obtain ⟨hdiff_pack, hdiff_dec⟩ := diffByIdx_sound i (d := d.val) (by omega) (h1 d)
  have h18_pack := isSimplexPacked_const_mul (d := d.val) (by omega) 18 hdP_pack (by decide)
  have htot := isSimplexPacked_add (by omega) hdiff_pack h18_pack.1 (by
    have : B1 = 16777216 := rfl; omega)
  have hdec0 := decodeZ19_eq_zero_of_sumSimplex (by omega) (hsum d)
  rw [htot.2.2, hdiff_dec, h18_pack.2.2] at hdec0
  have h18_eq : ((18 : ℕ) : ZMod 19) = (-1 : ZMod 19) := by decide
  rw [h18_eq, map_neg, map_one, neg_mul, one_mul, add_neg_eq_zero] at hdec0
  have hcoeff := congrArg (fun p : MvPolynomial (Fin 4) (ZMod 19) => p.coeff (miToFinsupp α.val)) hdec0
  rw [coeff_decodeZ19, MvPolynomial.coeff_pderiv] at hcoeff
  rw [MvPolynomial.coeff_pderiv]
  let β : HomMI (d.val + 1) := ⟨α.val + unitMI i, by rw [miDeg_add, α.property, miDeg_unitMI]⟩
  have hfs : miToFinsupp α.val + Finsupp.single i 1 = miToFinsupp β.val := by
    ext k; by_cases hki : k = i
    · subst hki; simp [β, miToFinsupp_apply, unitMI]
    · simp [β, miToFinsupp_apply, unitMI, hki]
  rw [hfs, coeff_decodeZ19] at hcoeff
  rw [hfs, (hP ⟨d.val + 1, by omega⟩).2 β, ← hcoeff]

/-- `PolyTrunc19` for the coordinate variable `MvPolynomial.X i` (`mapStep0Poly`). -/
def packXVar (i : Fin 4) (d : Fin 15) : ℕ :=
  if d.val = 1 then
    match i with
    | ⟨0, _⟩ => B324
    | ⟨1, _⟩ => B1
    | ⟨2, _⟩ => B18
    | ⟨3, _⟩ => 1
  else 0

lemma polyTrunc19_mapStep0 (i : Fin 4) :
    PolyTrunc19 14 (mapStep0Poly (ZMod 19) i) (packXVar i) := by
  intro d
  rcases d with ⟨dv, hdv⟩
  by_cases hd1 : dv = 1
  · subst hd1
    have hchk : checkSimplex 1 (packXVar i ⟨1, hdv⟩) = 0 := by
      have hclosed : checkSimplex 1 (packXVar i ⟨1, by decide⟩) = 0 := by fin_cases i <;> decide
      exact hclosed
    have hpack := isSimplexPacked_of_checkSimplex 1 (packXVar i ⟨1, hdv⟩) (by omega) hchk
    refine ⟨hpack, fun α => ?_⟩
    have hdec : decodeZ19 1 (packXVar i ⟨1, hdv⟩) = MvPolynomial.X i := by
      ext γ
      by_cases hγ : miDeg (fun k => γ k) = 1
      · let β : HomMI 1 := ⟨fun k => γ k, hγ⟩
        have hβ : miToFinsupp β.val = γ := by ext k; rfl
        rw [← hβ, coeff_decodeZ19, MvPolynomial.X, MvPolynomial.coeff_monomial]
        have h1 : β.val 0 + β.val 1 + β.val 2 + β.val 3 = 1 := by
          have := β.property; rw [miDeg_eq] at this; exact this
        have h0 : β.val 0 ≤ 1 := by omega
        have h1' : β.val 1 ≤ 1 := by omega
        have h2 : β.val 2 ≤ 1 := by omega
        have h3 : β.val 3 ≤ 1 := by omega
        have hcas : β.val = unitMI 0 ∨ β.val = unitMI 1 ∨ β.val = unitMI 2 ∨ β.val = unitMI 3 := by
          interval_cases h0v : β.val 0 <;> interval_cases h1v : β.val 1 <;>
          interval_cases h2v : β.val 2 <;> interval_cases h3v : β.val 3 <;> try omega
          · right; right; right; funext k; fin_cases k <;> simp [unitMI, h0v, h1v, h2v, h3v]
          · right; right; left; funext k; fin_cases k <;> simp [unitMI, h0v, h1v, h2v, h3v]
          · right; left; funext k; fin_cases k <;> simp [unitMI, h0v, h1v, h2v, h3v]
          · left; funext k; fin_cases k <;> simp [unitMI, h0v, h1v, h2v, h3v]
        have hfs (j : Fin 4) : miToFinsupp (unitMI j) = Finsupp.single j 1 := by
          ext k; by_cases h : k = j <;> simp [miToFinsupp_apply, unitMI, h]
        have hpack_pow (j : Fin 4) : packXVar j ⟨1, hdv⟩ = B1 ^ (slotMI (unitMI j)) := by
          fin_cases j
          · simp [packXVar, slotMI, slot3, unitMI, B1_pow_324]
          · simp [packXVar, slotMI, slot3, unitMI]
          · simp [packXVar, slotMI, slot3, unitMI, B1_pow_18]
          · simp [packXVar, slotMI, slot3, unitMI]
        rcases hcas with heq | heq | heq | heq <;>
        · rw [heq, hfs, hpack_pow, slotVal_B1_pow]
          fin_cases i <;> simp [slotMI, slot3, unitMI, Finsupp.single_eq_single_iff]
      · have h0l : (decodeZ19 1 (packXVar i ⟨1, hdv⟩)).coeff γ = 0 := by
          by_contra hne; exact hγ (isDeg_decodeZ19 1 _ γ hne)
        have h0r : (MvPolynomial.X i : MvPolynomial (Fin 4) (ZMod 19)).coeff γ = 0 := by
          rw [MvPolynomial.X, MvPolynomial.coeff_monomial]
          split_ifs with heq
          · exfalso; apply hγ; subst heq
            unfold miDeg; simp
          · rfl
        rw [h0l, h0r]
    have hc := congrArg (fun p => p.coeff (miToFinsupp α.val)) hdec
    rw [coeff_decodeZ19] at hc
    simpa [mapStep0Poly] using hc.symm
  · have hp0 : packXVar i ⟨dv, hdv⟩ = 0 := by simp [packXVar, hd1]
    rw [hp0]
    refine ⟨isSimplexPacked_mono (isSimplexPacked_zero dv) (by omega), fun α => ?_⟩
    simp only [slotVal, Nat.zero_div, Nat.zero_mod, Nat.cast_zero, mapStep0Poly, MvPolynomial.X,
      MvPolynomial.coeff_monomial]
    split_ifs with h
    · exfalso; apply hd1
      have hα := α.property
      have h1 : miDeg α.val = 1 := by
        unfold miDeg
        have : ∀ k : Fin 4, α.val k = (Finsupp.single i 1) k := fun k => by
          have hk := congrFun (congrArg DFunLike.coe h) k
          simpa [miToFinsupp_apply] using hk
        simp_rw [this]; simp [Finsupp.single_apply]
      rw [hα] at h1; exact h1
    · rfl

/-- Exact packed representation of `b_alg` over `ZMod 19` through degree `12`. -/
def IsPackedB19 (XB : Fin 10 → Fin 3 → Fin 13 → ℕ) : Prop :=
  ∀ (s : Fin 10) (c : Fin 3) (d : Fin 13),
    IsSimplexPacked d.val 19 (XB s c d) ∧
    ∀ α : HomMI d.val,
      b_alg (10 : ZMod 19) (16 : ZMod 19) A0inv_19 s c α.val =
        ((slotVal (XB s c d) (slotMI α.val) : ℕ) : ZMod 19)

/-- Exact packed representation of `c_alg` over `ZMod 19` through degree `11`. -/
def IsPackedC19 (XC : Fin 4 → Fin 3 → Fin 12 → ℕ) : Prop :=
  ∀ (m : Fin 4) (c : Fin 3) (d : Fin 12),
    IsSimplexPacked d.val 19 (XC m c d) ∧
    ∀ α : HomMI d.val,
      c_alg (10 : ZMod 19) (16 : ZMod 19) A0inv_19 m c α.val =
        ((slotVal (XC m c d) (slotMI α.val) : ℕ) : ZMod 19)

lemma isPackedB19_of_sumSimplex
    {XA : Fin 7 → Fin 7 → Fin 13 → ℕ} {XF : Fin 7 → Fin 3 → Fin 13 → ℕ}
    {XB : Fin 10 → Fin 3 → Fin 13 → ℕ}
    (hA : ∀ a s, PolyTrunc19 12 (A_poly (ZMod 19) 10 16 a s) (XA a s))
    (hF : ∀ a c, PolyTrunc19 12 (F_poly (ZMod 19) 10 16 a c) (XF a c))
    (hB_chk : ∀ s c (d : Fin 13), checkSimplex d.val (XB s c d) = 0)
    (hB_free : ∀ (c' c : Fin 3) (d : Fin 13),
      XB ⟨7 + c'.val, by omega⟩ c d = if c' = c ∧ d.val = 0 then 1 else 0)
    (hsum : ∀ (a : Fin 7) (c : Fin 3) (d : Fin 13),
      sumSimplex d.val
        ((∑ s : Fin 7, ∑ k : Fin (d.val + 1),
            XA a s ⟨k.val, Nat.lt_of_lt_of_le k.isLt d.isLt⟩ *
            XB ⟨s.val, Nat.lt_trans s.isLt (by decide)⟩ c
              ⟨d.val - k.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) d.isLt⟩) +
          XF a c d) = 0) :
    IsPackedB19 XB := by
  have hB_pack (s : Fin 10) (c : Fin 3) (d : Fin 13) : IsSimplexPacked d.val 19 (XB s c d) :=
    isSimplexPacked_of_checkSimplex d.val (XB s c d) (by omega) (hB_chk s c d)
  let b' : Fin 10 → Fin 3 → MI 4 → ZMod 19 := fun s c α =>
    if h : miDeg α ≤ 12 then ((slotVal (XB s c ⟨miDeg α, by omega⟩) (slotMI α) : ℕ) : ZMod 19)
    else 0
  have hb'_eq : ∀ s c α, miDeg α ≤ 12 → b' s c α = b_alg (10 : ZMod 19) (16 : ZMod 19) A0inv_19 s c α := by
    refine b_alg_unique_le (by decide) A0inv_19_mul_A0 b' ?_ ?_
    · intro c' c α hα
      simp only [b', hα, ↓reduceDIte, hB_free]
      by_cases hcc : c' = c
      · by_cases h0 : α = 0
        · subst h0; simp [hcc, miDeg_zero, slotMI, slot3, slotVal, B1]
        · have hdeg_pos : miDeg α ≠ 0 := fun hd => h0 (funext fun i => by
            have hle := Finset.single_le_sum (f := α) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
            unfold miDeg at hd; show α i = 0; omega)
          simp [hcc, h0, hdeg_pos, slotVal]
      · simp [hcc, slotVal]
    · intro a c α hα
      let d : Fin 13 := ⟨miDeg α, by omega⟩
      let hα_hom : HomMI d.val := ⟨α, rfl⟩
      have hterm_pack (s : Fin 7) (k : Fin (d.val + 1)) :
          IsSimplexPacked d.val (max 1 (Fintype.card (HomMI (min k.val (d.val - k.val))) * (19 * 19)))
            (XA a s ⟨k.val, Nat.lt_of_lt_of_le k.isLt d.isLt⟩ *
              XB ⟨s.val, Nat.lt_trans s.isLt (by decide)⟩ c
                ⟨d.val - k.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) d.isLt⟩) ∧
          decodeZ19 d.val (XA a s ⟨k.val, Nat.lt_of_lt_of_le k.isLt d.isLt⟩ *
              XB ⟨s.val, Nat.lt_trans s.isLt (by decide)⟩ c
                ⟨d.val - k.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) d.isLt⟩) =
            decodeZ19 k.val (XA a s ⟨k.val, Nat.lt_of_lt_of_le k.isLt d.isLt⟩) *
            decodeZ19 (d.val - k.val) (XB ⟨s.val, Nat.lt_trans s.isLt (by decide)⟩ c
              ⟨d.val - k.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) d.isLt⟩) := by
        have heq : k.val + (d.val - k.val) = d.val := by omega
        have hcard_le : Fintype.card (HomMI (min k.val (d.val - k.val))) ≤ 84 := by
          have hmin : min k.val (d.val - k.val) ≤ 6 := by omega
          have : ∀ m ≤ 6, Fintype.card (HomMI m) ≤ 84 := by
            intro m hm; interval_cases m <;> simp [card_HomMI_formula, Fin.sum_univ_succ]
          exact this _ hmin
        have hB1 : Fintype.card (HomMI (min k.val (d.val - k.val))) * (19 * 19) ≤ B1 := by
          have : B1 = 16777216 := rfl; omega
        have h := isSimplexPacked_mul (d1 := k.val) (d2 := d.val - k.val) (by omega)
          (hA a s ⟨k.val, Nat.lt_of_lt_of_le k.isLt d.isLt⟩).1
          (hB_pack ⟨s.val, Nat.lt_trans s.isLt (by decide)⟩ c
            ⟨d.val - k.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) d.isLt⟩) hB1
        rw [heq] at h; exact h
      have hinner_B (s : Fin 7) :
          (∑ k : Fin (d.val + 1), max 1 (Fintype.card (HomMI (min k.val (d.val - k.val))) * (19 * 19))) ≤
            13 * (84 * 361) := by
        calc (∑ k : Fin (d.val + 1), max 1 (Fintype.card (HomMI (min k.val (d.val - k.val))) * (19 * 19)))
            ≤ ∑ _k : Fin (d.val + 1), (84 * 361 : ℕ) := Finset.sum_le_sum fun k _ => by
              have hmin : min k.val (d.val - k.val) ≤ 6 := by omega
              have hcard_le : Fintype.card (HomMI (min k.val (d.val - k.val))) ≤ 84 := by
                have : ∀ m ≤ 6, Fintype.card (HomMI m) ≤ 84 := by
                  intro m hm; interval_cases m <;> simp [card_HomMI_formula, Fin.sum_univ_succ]
                exact this _ hmin
              omega
          _ = (d.val + 1) * (84 * 361) := by simp [Finset.sum_const]
          _ ≤ 13 * (84 * 361) := Nat.mul_le_mul_right _ (by omega)
      have hinner_pack (s : Fin 7) := isSimplexPacked_sum Finset.univ (d := d.val) (by omega)
        (fun k : Fin (d.val + 1) => max 1 (Fintype.card (HomMI (min k.val (d.val - k.val))) * (19 * 19)))
        (fun k => XA a s ⟨k.val, Nat.lt_of_lt_of_le k.isLt d.isLt⟩ *
          XB ⟨s.val, Nat.lt_trans s.isLt (by decide)⟩ c
            ⟨d.val - k.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) d.isLt⟩)
        (fun k _ => (hterm_pack s k).1) (by
          have := hinner_B s; have : B1 = 16777216 := rfl; omega)
      have houter_B : (∑ s : Fin 7, max 1 (∑ k : Fin (d.val + 1),
          max 1 (Fintype.card (HomMI (min k.val (d.val - k.val))) * (19 * 19)))) ≤ B1 - 19 := by
        have hle : (∑ s : Fin 7, max 1 (∑ k : Fin (d.val + 1),
            max 1 (Fintype.card (HomMI (min k.val (d.val - k.val))) * (19 * 19)))) ≤
            ∑ _s : Fin 7, (13 * (84 * 361) : ℕ) :=
          Finset.sum_le_sum fun s _ => by have := hinner_B s; omega
        have hc7 : (∑ _s : Fin 7, (13 * (84 * 361) : ℕ)) = 7 * (13 * (84 * 361)) := by
          simp [Finset.sum_const]
        have : B1 = 16777216 := rfl; omega
      have houter_pack := isSimplexPacked_sum Finset.univ (d := d.val) (by omega)
        (fun s : Fin 7 => max 1 (∑ k : Fin (d.val + 1),
          max 1 (Fintype.card (HomMI (min k.val (d.val - k.val))) * (19 * 19))))
        (fun s => ∑ k : Fin (d.val + 1),
          XA a s ⟨k.val, Nat.lt_of_lt_of_le k.isLt d.isLt⟩ *
          XB ⟨s.val, Nat.lt_trans s.isLt (by decide)⟩ c
            ⟨d.val - k.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) d.isLt⟩)
        (fun s _ => (hinner_pack s).1) (by omega)
      have htot := isSimplexPacked_add (by omega) houter_pack.1 (hF a c d).1 (by
        have : B1 = 16777216 := rfl; omega)
      have hdec0 := decodeZ19_eq_zero_of_sumSimplex (by omega) (hsum a c d)
      rw [htot.2.2, houter_pack.2.2] at hdec0
      have hcoeff := congrArg (fun p : MvPolynomial (Fin 4) (ZMod 19) => p.coeff (miToFinsupp α)) hdec0
      simp only [AddMonoidAlgebra.coeff_add, add_apply, AddMonoidAlgebra.coeff_zero,
        zero_apply, MvPolynomial.coeff_sum] at hcoeff
      have hF_c : (decodeZ19 d.val (XF a c d)).coeff (miToFinsupp α) =
          (F_poly (ZMod 19) 10 16 a c).coeff (miToFinsupp α) :=
        (coeff_decodeZ19 d.val (XF a c d) hα_hom).trans ((hF a c d).2 hα_hom).symm
      rw [hF_c] at hcoeff
      rw [← hcoeff]
      refine congrArg (· + (F_poly (ZMod 19) 10 16 a c).coeff (miToFinsupp α)) ?_
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [(hinner_pack s).2.2, MvPolynomial.coeff_sum]
      simp_rw [(hterm_pack s _).2]
      have hmatch := sum_miLeFinset_eq_sum_coeff_mul
        (f := fun γ => (A_poly (ZMod 19) 10 16 a s).coeff (miToFinsupp γ))
        (g := fun r => decodeZ19 r.val (XB ⟨s.val, Nat.lt_trans s.isLt (by decide)⟩ c
          ⟨r.val, Nat.lt_of_lt_of_le r.isLt d.isLt⟩))
        (fun r => isDeg_decodeZ19 r.val _) α rfl
      have hLHS : (∑ γ ∈ miLeFinset α,
          (A_poly (ZMod 19) 10 16 a s).coeff (miToFinsupp γ) *
            b' ⟨s.val, by omega⟩ c (α - γ)) =
          ∑ γ ∈ miLeFinset α,
            (A_poly (ZMod 19) 10 16 a s).coeff (miToFinsupp γ) *
              (decodeZ19 (miDeg (α - γ)) (XB ⟨s.val, Nat.lt_trans s.isLt (by decide)⟩ c
                ⟨miDeg (α - γ), Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (miDeg_le_of_le (fun k => Nat.sub_le _ _))) d.isLt⟩)).coeff
                  (miToFinsupp (α - γ)) := by
        refine Finset.sum_congr rfl fun γ _ => ?_
        have hle_deg : miDeg (α - γ) ≤ 12 :=
          le_trans (miDeg_le_of_le fun k => Nat.sub_le _ _) hα
        dsimp only [b']
        simp only [hle_deg, ↓reduceDIte]
        let β : HomMI (miDeg (α - γ)) := ⟨α - γ, rfl⟩
        rw [← coeff_decodeZ19 (miDeg (α - γ)) _ β]
      rw [hLHS, hmatch]
      refine Finset.sum_congr rfl fun k _ => ?_
      refine congrArg (fun p : MvPolynomial (Fin 4) (ZMod 19) =>
        (p * decodeZ19 (d.val - k.val) (XB ⟨s.val, Nat.lt_trans s.isLt (by decide)⟩ c
          ⟨d.val - k.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) d.isLt⟩)).coeff (miToFinsupp α)) ?_
      ext γ
      by_cases hγ : miDeg (fun i => γ i) = k.val
      · let β : HomMI k.val := ⟨fun i => γ i, hγ⟩
        have hβ : miToFinsupp β.val = γ := by ext i; rfl
        rw [← hβ, coeff_polyOfHom_eq, coeff_decodeZ19,
          (hA a s ⟨k.val, Nat.lt_of_lt_of_le k.isLt d.isLt⟩).2 β]
      · have h0l : (polyOfHom (fun β : HomMI k.val =>
            (A_poly (ZMod 19) 10 16 a s).coeff (miToFinsupp β.val))).coeff γ = 0 := by
          by_contra hne; exact hγ (isDeg_polyOfHom _ γ hne)
        have h0r : (decodeZ19 k.val (XA a s ⟨k.val, Nat.lt_of_lt_of_le k.isLt d.isLt⟩)).coeff γ = 0 := by
          by_contra hne; exact hγ (isDeg_decodeZ19 k.val _ γ hne)
        rw [h0l, h0r]
  intro s c d
  refine ⟨hB_pack s c d, fun α => ?_⟩
  have hle : miDeg α.val ≤ 12 := by rw [α.property]; omega
  have h := hb'_eq s c α.val hle
  simp only [b', hle, ↓reduceDIte] at h
  have hfin : (⟨miDeg α.val, by omega⟩ : Fin 13) = d := Fin.ext α.property
  rw [hfin] at h
  exact h.symm

lemma isPackedC19_of_sumSimplex
    {XB : Fin 10 → Fin 3 → Fin 13 → ℕ}
    {PB1 : Fin 10 → Fin 3 → Fin 12 → ℕ}
    {XC : Fin 4 → Fin 3 → Fin 12 → ℕ}
    (hB : IsPackedB19 XB)
    (hPB1 : ∀ s c (d : Fin 12),
      checkDiff1Simplex (d.val + 1) (XB s c ⟨d.val + 1, by omega⟩) (PB1 s c d) = 0)
    (hC_chk : ∀ m c (d : Fin 12), checkSimplex d.val (XC m c d) = 0)
    (hsum : ∀ m c (d : Fin 12),
      sumSimplex d.val
        ((∑ i : Fin 4, diffByIdx i (d.val + 1) (XB (symId i m) c ⟨d.val + 1, by omega⟩)
            (PB1 (symId i m) c d)) + 18 * XC m c d) = 0) :
    IsPackedC19 XC := by
  intro m c d
  have hC_pack := isSimplexPacked_of_checkSimplex d.val (XC m c d) (by omega) (hC_chk m c d)
  refine ⟨hC_pack, fun α => ?_⟩
  have hdiff (i : Fin 4) := diffByIdx_sound i (d := d.val) (by omega) (hPB1 (symId i m) c d)
  have hsum_pack := isSimplexPacked_sum Finset.univ (d := d.val) (by omega)
    (fun _ : Fin 4 => 19 * (d.val + 1))
    (fun i => diffByIdx i (d.val + 1) (XB (symId i m) c ⟨d.val + 1, by omega⟩) (PB1 (symId i m) c d))
    (fun i _ => (hdiff i).1) (by
      have hc : (∑ _i : Fin 4, 19 * (d.val + 1)) = 4 * (19 * (d.val + 1)) := by
        simp [Finset.sum_const]
      have : B1 = 16777216 := rfl; omega)
  have h18_pack := isSimplexPacked_const_mul (d := d.val) (by omega) 18 hC_pack (by decide)
  have htot := isSimplexPacked_add (by omega) hsum_pack.1 h18_pack.1 (by
    have hc : (∑ _i : Fin 4, 19 * (d.val + 1)) = 4 * (19 * (d.val + 1)) := by
      simp [Finset.sum_const]
    have : B1 = 16777216 := rfl; omega)
  have hdec0 := decodeZ19_eq_zero_of_sumSimplex (by omega) (hsum m c d)
  rw [htot.2.2, hsum_pack.2.2, h18_pack.2.2] at hdec0
  have h18_eq : ((18 : ℕ) : ZMod 19) = (-1 : ZMod 19) := by decide
  rw [h18_eq, map_neg, map_one, neg_mul, one_mul, add_neg_eq_zero] at hdec0
  have hcoeff := congrArg (fun p : MvPolynomial (Fin 4) (ZMod 19) => p.coeff (miToFinsupp α.val)) hdec0
  rw [coeff_decodeZ19, MvPolynomial.coeff_sum] at hcoeff
  rw [← hcoeff]
  unfold c_alg
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(hdiff i).2, MvPolynomial.coeff_pderiv]
  let β : HomMI (d.val + 1) := ⟨α.val + unitMI i, by rw [miDeg_add, α.property, miDeg_unitMI]⟩
  have hfs : miToFinsupp α.val + Finsupp.single i 1 = miToFinsupp β.val := by
    ext k; by_cases hki : k = i
    · subst hki; simp [β, miToFinsupp_apply, unitMI]
    · simp [β, miToFinsupp_apply, unitMI, hki]
  rw [hfs, coeff_decodeZ19, (hB (symId i m) c ⟨d.val + 1, by omega⟩).2 β, miToFinsupp_apply,
    Nat.cast_add, Nat.cast_one, mul_comm]

/-- Homogeneous column vector `homColVec k U : ColIdx → ZMod 19` supported purely at degree `k`. -/
def homColVec (k : ℕ) (U : Fin 3 → ℕ) : ColIdx → ZMod 19 := fun col =>
  if miDeg col.1.val = k then ((slotVal (U col.2) (slotMI col.1.val) : ℕ) : ZMod 19) else 0

/-- Raw principal block `M_half` output for homogeneous degree-`k` input `U` on row degree `k - 1`. -/
def evalMHalfHomPrinc (XB : Fin 10 → Fin 3 → Fin 13 → ℕ) (k : ℕ)
    (U P1 : Fin 3 → ℕ) (m : Fin 4) : ℕ :=
  ∑ c : Fin 3, ∑ i : Fin 4, XB (symId i m) c 0 * diffByIdx i k (U c) (P1 c)

/-- Raw lower block `M_half` output for homogeneous degree-`k` input `U` on row degree `d ≥ k`. -/
def evalMHalfHomRow (XB : Fin 10 → Fin 3 → Fin 13 → ℕ) (XC : Fin 4 → Fin 3 → Fin 12 → ℕ)
    (k : ℕ) (U P1 : Fin 3 → ℕ) (d : Fin 12) (hd : k ≤ d.val) (m : Fin 4) : ℕ :=
  ∑ c : Fin 3,
    (XC m c ⟨d.val - k, by omega⟩ * U c +
      ∑ i : Fin 4, XB (symId i m) c ⟨d.val - k + 1, by omega⟩ * diffByIdx i k (U c) (P1 c))

lemma M_half_homColVec_lt_zero {k : ℕ} (hk : k ≤ 12) (U : Fin 3 → ℕ)
    (α : LeMI 11) (hα : miDeg α.val + 1 < k) (m : Fin 4) :
    (M_half *ᵥ homColVec k U) (α, m) = 0 := by
  let Upoly : Fin 3 → Fin 13 → MvPolynomial (Fin 4) (ZMod 19) := fun c r =>
    if r.val = k then decodeZ19 k (U c) else 0
  have hUdeg (c : Fin 3) (r : Fin 13) : IsDeg r.val (Upoly c r) := by
    dsimp only [Upoly]; split_ifs with h
    · subst h; exact isDeg_decodeZ19 r.val _
    · exact isDeg_zero r.val
  have hv_eq : homColVec k U =
      fun col : ColIdx => (Upoly col.2 ⟨miDeg col.1.val, by have := col.1.property; omega⟩).coeff
        (miToFinsupp col.1.val) := by
    funext col; dsimp only [homColVec, Upoly]
    split_ifs with h
    · let β : HomMI k := ⟨col.1.val, h⟩
      change ((slotVal (U col.2) (slotMI β.val) : ℕ) : ZMod 19) = _
      rw [← coeff_decodeZ19]
    · simp
  rw [hv_eq, M_half_mulVec_eq Upoly hUdeg α m]
  have hzero : (∑ c : Fin 3,
      ((∑ j : Fin (miDeg α.val + 1),
          (polyOfHom (fun γ : HomMI j.val => c_alg 10 16 A0inv_19 m c γ.val) *
            Upoly c ⟨miDeg α.val - j.val, by have := α.property; omega⟩).coeff (miToFinsupp α.val)) +
        ∑ i : Fin 4, ∑ j : Fin (miDeg α.val + 1),
          (polyOfHom (fun γ : HomMI j.val => b_alg 10 16 A0inv_19 (symId i m) c γ.val) *
            MvPolynomial.pderiv i (Upoly c ⟨miDeg α.val - j.val + 1, by have := α.property; omega⟩)).coeff
              (miToFinsupp α.val))) = 0 := by
    refine Finset.sum_eq_zero fun c _ => ?_
    have h1 : (∑ j : Fin (miDeg α.val + 1),
        (polyOfHom (fun γ : HomMI j.val => c_alg 10 16 A0inv_19 m c γ.val) *
          Upoly c ⟨miDeg α.val - j.val, by have := α.property; omega⟩).coeff (miToFinsupp α.val)) = 0 :=
      Finset.sum_eq_zero fun j _ => by
        have hne : miDeg α.val - j.val ≠ k := by omega
        simp [Upoly, hne]
    have h2 : (∑ i : Fin 4, ∑ j : Fin (miDeg α.val + 1),
        (polyOfHom (fun γ : HomMI j.val => b_alg 10 16 A0inv_19 (symId i m) c γ.val) *
          MvPolynomial.pderiv i (Upoly c ⟨miDeg α.val - j.val + 1, by have := α.property; omega⟩)).coeff
            (miToFinsupp α.val)) = 0 :=
      Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by
        have hne : miDeg α.val - j.val + 1 ≠ k := by omega
        simp [Upoly, hne]
    rw [h1, h2, add_zero]
  rw [hzero, mul_zero]

lemma M_half_homColVec_princ_zero
    {XB : Fin 10 → Fin 3 → Fin 13 → ℕ} (hB : IsPackedB19 XB)
    {k : ℕ} (hk1 : 1 ≤ k) (hk12 : k ≤ 12) (U P1 : Fin 3 → ℕ)
    (hU1 : ∀ c, checkDiff1Simplex k (U c) (P1 c) = 0)
    (m : Fin 4) (hsum : sumSimplex (k - 1) (evalMHalfHomPrinc XB k U P1 m) = 0) :
    ∀ α : HomMI (k - 1),
      (M_half *ᵥ homColVec k U) (⟨α.val, by rw [α.property]; omega⟩, m) = 0 := by
  intro α
  let d := k - 1
  have hk_eq : d + 1 = k := by omega
  have hdiff (c : Fin 3) (i : Fin 4) :=
    diffByIdx_sound i (d := d) (by omega) (hk_eq ▸ hU1 c)
  have hterm (c : Fin 3) (i : Fin 4) :
      IsSimplexPacked d (max 1 (1 * (19 * (19 * k))))
        (XB (symId i m) c 0 * diffByIdx i k (U c) (P1 c)) ∧
      decodeZ19 d (XB (symId i m) c 0 * diffByIdx i k (U c) (P1 c)) =
        decodeZ19 0 (XB (symId i m) c 0) * MvPolynomial.pderiv i (decodeZ19 k (U c)) := by
    have hcard0 : Fintype.card (HomMI (min 0 d)) = 1 := by
      simp [card_HomMI_formula]
    have hB1 : Fintype.card (HomMI (min 0 d)) * (19 * (19 * (d + 1))) ≤ B1 := by
      rw [hcard0]; have : B1 = 16777216 := rfl; omega
    have h := isSimplexPacked_mul (d1 := 0) (d2 := d) (by omega)
      (hB (symId i m) c 0).1 (hdiff c i).1 hB1
    rw [hcard0, Nat.zero_add, (hdiff c i).2, hk_eq] at h
    exact h
  have hinner (c : Fin 3) := isSimplexPacked_sum Finset.univ (d := d) (by omega)
    (fun _ : Fin 4 => max 1 (1 * (19 * (19 * k))))
    (fun i => XB (symId i m) c 0 * diffByIdx i k (U c) (P1 c))
    (fun i _ => (hterm c i).1) (by
      have hc : (∑ _i : Fin 4, max 1 (1 * (19 * (19 * k)))) = 4 * max 1 (1 * (19 * (19 * k))) := by
        simp [Finset.sum_const]
      have : B1 = 16777216 := rfl; omega)
  have houter := isSimplexPacked_sum Finset.univ (d := d) (by omega)
    (fun _ : Fin 3 => max 1 (∑ _i : Fin 4, max 1 (1 * (19 * (19 * k)))))
    (fun c => ∑ i : Fin 4, XB (symId i m) c 0 * diffByIdx i k (U c) (P1 c))
    (fun c _ => (hinner c).1) (by
      have hc1 : (∑ _i : Fin 4, max 1 (1 * (19 * (19 * k)))) = 4 * max 1 (1 * (19 * (19 * k))) := by
        simp [Finset.sum_const]
      have hc2 : (∑ _c : Fin 3, max 1 (4 * max 1 (1 * (19 * (19 * k))))) =
          3 * max 1 (4 * max 1 (1 * (19 * (19 * k)))) := by
        simp [Finset.sum_const]
      rw [hc1, hc2]
      have : B1 = 16777216 := rfl; omega)
  have hdec0 : decodeZ19 d (evalMHalfHomPrinc XB k U P1 m) = 0 :=
    decodeZ19_eq_zero_of_sumSimplex (by omega) hsum
  unfold evalMHalfHomPrinc at hdec0
  rw [houter.2.2] at hdec0
  have hcoeff0 := congrArg (fun p : MvPolynomial (Fin 4) (ZMod 19) => p.coeff (miToFinsupp α.val)) hdec0
  simp only [MvPolynomial.coeff_sum, AddMonoidAlgebra.coeff_zero, zero_apply] at hcoeff0
  let Upoly : Fin 3 → Fin 13 → MvPolynomial (Fin 4) (ZMod 19) := fun c r =>
    if r.val = k then decodeZ19 k (U c) else 0
  have hUdeg (c : Fin 3) (r : Fin 13) : IsDeg r.val (Upoly c r) := by
    dsimp only [Upoly]; split_ifs with h
    · subst h; exact isDeg_decodeZ19 r.val _
    · exact isDeg_zero r.val
  have hv_eq : homColVec k U =
      fun col : ColIdx => (Upoly col.2 ⟨miDeg col.1.val, by have := col.1.property; omega⟩).coeff
        (miToFinsupp col.1.val) := by
    funext col; dsimp only [homColVec, Upoly]
    split_ifs with h
    · let β : HomMI k := ⟨col.1.val, h⟩
      change ((slotVal (U col.2) (slotMI β.val) : ℕ) : ZMod 19) = _
      rw [← coeff_decodeZ19]
    · simp
  have hαd : miDeg α.val = k - 1 := α.property
  rw [hv_eq, M_half_mulVec_eq Upoly hUdeg ⟨α.val, by omega⟩ m]
  have hsum_eq :
      (∑ c : Fin 3,
        ((∑ j : Fin (miDeg α.val + 1),
            (polyOfHom (fun γ : HomMI j.val => c_alg 10 16 A0inv_19 m c γ.val) *
              Upoly c ⟨miDeg α.val - j.val, by omega⟩).coeff (miToFinsupp α.val)) +
          ∑ i : Fin 4, ∑ j : Fin (miDeg α.val + 1),
            (polyOfHom (fun γ : HomMI j.val => b_alg 10 16 A0inv_19 (symId i m) c γ.val) *
              MvPolynomial.pderiv i (Upoly c ⟨miDeg α.val - j.val + 1, by omega⟩)).coeff
                (miToFinsupp α.val))) = 0 := by
    rw [← hcoeff0]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hc0 : (∑ j : Fin (miDeg α.val + 1),
        (polyOfHom (fun γ : HomMI j.val => c_alg 10 16 A0inv_19 m c γ.val) *
          Upoly c ⟨miDeg α.val - j.val, by omega⟩).coeff (miToFinsupp α.val)) = 0 :=
      Finset.sum_eq_zero fun j _ => by
        have hne : miDeg α.val - j.val ≠ k := by omega
        simp [Upoly, hne]
    rw [hc0, zero_add, (hinner c).2.2, MvPolynomial.coeff_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin (miDeg α.val + 1))]
    · have hk' : miDeg α.val - 0 + 1 = k := by omega
      simp only [Upoly, hk', ↓reduceIte, (hterm c i).2]
      refine congrArg (fun p : MvPolynomial (Fin 4) (ZMod 19) =>
        (p * MvPolynomial.pderiv i (decodeZ19 k (U c))).coeff (miToFinsupp α.val)) ?_
      ext γ
      by_cases hγ : miDeg (fun t => γ t) = 0
      · let β : HomMI 0 := ⟨fun t => γ t, hγ⟩
        have hβ : miToFinsupp β.val = γ := by ext t; rfl
        rw [← hβ, coeff_polyOfHom_eq, coeff_decodeZ19, (hB (symId i m) c 0).2 β]
      · have h0l : (polyOfHom (fun β : HomMI 0 =>
            b_alg 10 16 A0inv_19 (symId i m) c β.val)).coeff γ = 0 := by
          by_contra hne; exact hγ (isDeg_polyOfHom _ γ hne)
        have h0r : (decodeZ19 0 (XB (symId i m) c 0)).coeff γ = 0 := by
          by_contra hne; exact hγ (isDeg_decodeZ19 0 _ γ hne)
        rw [h0l, h0r]
    · intro j _ hj0
      have hne : miDeg α.val - j.val + 1 ≠ k := by
        have : j.val ≠ 0 := fun h => hj0 (Fin.ext h)
        omega
      simp [Upoly, hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hsum_eq, mul_zero]

lemma M_half_homColVec_row_of_checkFact
    {XB : Fin 10 → Fin 3 → Fin 13 → ℕ} {XC : Fin 4 → Fin 3 → Fin 12 → ℕ}
    (hB : IsPackedB19 XB) (hC : IsPackedC19 XC)
    {k : ℕ} (hk1 : 1 ≤ k) (hk12 : k ≤ 12) (U P1 : Fin 3 → ℕ)
    (hU1 : ∀ c, checkDiff1Simplex k (U c) (P1 c) = 0)
    (d : Fin 12) (hd : k ≤ d.val) (m : Fin 4) (qs : ℕ)
    (hchk : checkFactFromRawSimplexOff d.val 0 (evalMHalfHomRow XB XC k U P1 d hd m) qs = 0) :
    IsSimplexPacked d.val 19 qs ∧
    ∀ α : HomMI d.val,
      (M_half *ᵥ homColVec k U) (⟨α.val, by rw [α.property]; omega⟩, m) =
        ((slotVal qs (slotMI α.val) : ℕ) : ZMod 19) := by
  have hk_eq : (k - 1) + 1 = k := by omega
  have hU_pack (c : Fin 3) : IsSimplexPacked k 19 (U c) := by
    have h1 := (checkDiff1Simplex_sound (k - 1) (U c) (P1 c) (by omega) (hk_eq ▸ hU1 c)).1
    rwa [hk_eq] at h1
  have hdiff (c : Fin 3) (i : Fin 4) :=
    diffByIdx_sound i (d := k - 1) (by omega) (hk_eq ▸ hU1 c)
  have hcard_le (n : ℕ) (hn : n ≤ 6) : Fintype.card (HomMI n) ≤ 84 := by
    interval_cases n <;> simp [card_HomMI_formula, Fin.sum_univ_succ]
  have hB_mul_bound : Fintype.card (HomMI (min (d.val - k + 1) (k - 1))) * (19 * (19 * k)) ≤ 84 * (19 * (19 * 12)) :=
    Nat.mul_le_mul (hcard_le _ (by omega)) (Nat.mul_le_mul_left 19 (Nat.mul_le_mul_left 19 hk12))
  have hC_term (c : Fin 3) :
      IsSimplexPacked d.val (max 1 (Fintype.card (HomMI (min (d.val - k) k)) * (19 * 19)))
        (XC m c ⟨d.val - k, by omega⟩ * U c) ∧
      decodeZ19 d.val (XC m c ⟨d.val - k, by omega⟩ * U c) =
        decodeZ19 (d.val - k) (XC m c ⟨d.val - k, by omega⟩) * decodeZ19 k (U c) := by
    have heq : (d.val - k) + k = d.val := by omega
    have hB1 : Fintype.card (HomMI (min (d.val - k) k)) * (19 * 19) ≤ B1 := by
      have := hcard_le (min (d.val - k) k) (by omega)
      have : B1 = 16777216 := rfl; omega
    have h := isSimplexPacked_mul (d1 := d.val - k) (d2 := k) (by omega)
      (hC m c ⟨d.val - k, by omega⟩).1 (hU_pack c) hB1
    rw [heq] at h; exact h
  have hB_term (c : Fin 3) (i : Fin 4) :
      IsSimplexPacked d.val (max 1 (Fintype.card (HomMI (min (d.val - k + 1) (k - 1))) * (19 * (19 * k))))
        (XB (symId i m) c ⟨d.val - k + 1, by omega⟩ * diffByIdx i k (U c) (P1 c)) ∧
      decodeZ19 d.val (XB (symId i m) c ⟨d.val - k + 1, by omega⟩ * diffByIdx i k (U c) (P1 c)) =
        decodeZ19 (d.val - k + 1) (XB (symId i m) c ⟨d.val - k + 1, by omega⟩) *
          MvPolynomial.pderiv i (decodeZ19 k (U c)) := by
    have heq : (d.val - k + 1) + (k - 1) = d.val := by omega
    have hB1 : Fintype.card (HomMI (min (d.val - k + 1) (k - 1))) * (19 * (19 * ((k - 1) + 1))) ≤ B1 := by
      rw [hk_eq]; have : B1 = 16777216 := rfl; omega
    have h := isSimplexPacked_mul (d1 := d.val - k + 1) (d2 := k - 1) (by omega)
      (hB (symId i m) c ⟨d.val - k + 1, by omega⟩).1 (hdiff c i).1 hB1
    rw [(hdiff c i).2, hk_eq, heq] at h
    exact h
  have hB_sum (c : Fin 3) := isSimplexPacked_sum Finset.univ (d := d.val) (by omega)
    (fun _ : Fin 4 => max 1 (Fintype.card (HomMI (min (d.val - k + 1) (k - 1))) * (19 * (19 * k))))
    (fun i => XB (symId i m) c ⟨d.val - k + 1, by omega⟩ * diffByIdx i k (U c) (P1 c))
    (fun i _ => (hB_term c i).1) (by
      have hs : (∑ _i : Fin 4, max 1 (Fintype.card (HomMI (min (d.val - k + 1) (k - 1))) * (19 * (19 * k)))) =
          4 * max 1 (Fintype.card (HomMI (min (d.val - k + 1) (k - 1))) * (19 * (19 * k))) := by
        simp [Finset.sum_const]
      have : B1 = 16777216 := rfl; omega)
  have hC_B (c : Fin 3) := isSimplexPacked_add (by omega) (hC_term c).1 (hB_sum c).1 (by
    have hc1 := hcard_le (min (d.val - k) k) (by omega)
    have hs : (∑ _i : Fin 4, max 1 (Fintype.card (HomMI (min (d.val - k + 1) (k - 1))) * (19 * (19 * k)))) =
        4 * max 1 (Fintype.card (HomMI (min (d.val - k + 1) (k - 1))) * (19 * (19 * k))) := by
      simp [Finset.sum_const]
    have : B1 = 16777216 := rfl; omega)
  have hraw := isSimplexPacked_sum Finset.univ (d := d.val) (by omega)
    (fun _ : Fin 3 =>
      max 1 (Fintype.card (HomMI (min (d.val - k) k)) * (19 * 19)) +
      max 1 (∑ _i : Fin 4, max 1 (Fintype.card (HomMI (min (d.val - k + 1) (k - 1))) * (19 * (19 * k)))))
    (fun c => XC m c ⟨d.val - k, by omega⟩ * U c +
      ∑ i : Fin 4, XB (symId i m) c ⟨d.val - k + 1, by omega⟩ * diffByIdx i k (U c) (P1 c))
    (fun c _ => (hC_B c).1) (by
      have hc1 := hcard_le (min (d.val - k) k) (by omega)
      have hs4 : (∑ _i : Fin 4, max 1 (Fintype.card (HomMI (min (d.val - k + 1) (k - 1))) * (19 * (19 * k)))) =
          4 * max 1 (Fintype.card (HomMI (min (d.val - k + 1) (k - 1))) * (19 * (19 * k))) := by
        simp [Finset.sum_const]
      have hs3 : (∑ _c : Fin 3,
          (max 1 (Fintype.card (HomMI (min (d.val - k) k)) * (19 * 19)) +
           max 1 (4 * max 1 (Fintype.card (HomMI (min (d.val - k + 1) (k - 1))) * (19 * (19 * k)))))) =
          3 * (max 1 (Fintype.card (HomMI (min (d.val - k) k)) * (19 * 19)) +
           max 1 (4 * max 1 (Fintype.card (HomMI (min (d.val - k + 1) (k - 1))) * (19 * (19 * k))))) := by
        simp [Finset.sum_const]
      rw [hs4, hs3]
      have : B1 = 16777216 := rfl; omega)
  obtain ⟨hqs_pack, hqs_val⟩ := checkFactFromRawSimplexOff_sound d.val 0 _ qs (by omega) hchk
  refine ⟨hqs_pack, fun α => ?_⟩
  have hval := hqs_val α
  simp only [zero_smul, add_zero] at hval
  rw [hval]
  let Upoly : Fin 3 → Fin 13 → MvPolynomial (Fin 4) (ZMod 19) := fun c r =>
    if r.val = k then decodeZ19 k (U c) else 0
  have hUdeg (c : Fin 3) (r : Fin 13) : IsDeg r.val (Upoly c r) := by
    dsimp only [Upoly]; split_ifs with h
    · subst h; exact isDeg_decodeZ19 r.val _
    · exact isDeg_zero r.val
  have hv_eq : homColVec k U =
      fun col : ColIdx => (Upoly col.2 ⟨miDeg col.1.val, by have := col.1.property; omega⟩).coeff
        (miToFinsupp col.1.val) := by
    funext col; dsimp only [homColVec, Upoly]
    split_ifs with h
    · let β : HomMI k := ⟨col.1.val, h⟩
      change ((slotVal (U col.2) (slotMI β.val) : ℕ) : ZMod 19) = _
      rw [← coeff_decodeZ19]
    · simp
  rw [hv_eq, M_half_mulVec_eq Upoly hUdeg ⟨α.val, by rw [α.property]; omega⟩ m]
  congr 1
  rw [← coeff_decodeZ19 d.val _ α]
  unfold evalMHalfHomRow
  rw [hraw.2.2, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [(hC_B c).2.2, AddMonoidAlgebra.coeff_add, add_apply, (hC_term c).2,
    (hB_sum c).2.2, MvPolynomial.coeff_sum]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [Finset.sum_eq_single (⟨d.val - k, by rw [α.property]; omega⟩ : Fin (miDeg α.val + 1))]
    · have hk' : miDeg α.val - (d.val - k) = k := by rw [α.property]; omega
      simp only [Upoly, hk', ↓reduceIte]
      refine congrArg (fun p : MvPolynomial (Fin 4) (ZMod 19) => (p * decodeZ19 k (U c)).coeff (miToFinsupp α.val)) ?_
      ext γ
      by_cases hγ : miDeg (fun t => γ t) = d.val - k
      · let β : HomMI (d.val - k) := ⟨fun t => γ t, hγ⟩
        have hβ : miToFinsupp β.val = γ := by ext t; rfl
        rw [← hβ, coeff_polyOfHom_eq, coeff_decodeZ19, (hC m c ⟨d.val - k, by omega⟩).2 β]
      · have h0l : (polyOfHom (fun β : HomMI (d.val - k) => c_alg 10 16 A0inv_19 m c β.val)).coeff γ = 0 := by
          by_contra hne; exact hγ (isDeg_polyOfHom _ γ hne)
        have h0r : (decodeZ19 (d.val - k) (XC m c ⟨d.val - k, by omega⟩)).coeff γ = 0 := by
          by_contra hne; exact hγ (isDeg_decodeZ19 (d.val - k) _ γ hne)
        rw [h0l, h0r]
    · intro j _ hne
      have hne' : miDeg α.val - j.val ≠ k := by
        have : j.val ≠ d.val - k := fun h => hne (Fin.ext h)
        have hαd := α.property; omega
      simp [Upoly, hne']
    · intro h; exact (h (Finset.mem_univ _)).elim
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single (⟨d.val - k + 1, by rw [α.property]; omega⟩ : Fin (miDeg α.val + 1))]
    · have hk' : miDeg α.val - (d.val - k + 1) + 1 = k := by rw [α.property]; omega
      simp only [Upoly, hk', ↓reduceIte, (hB_term c i).2]
      refine congrArg (fun p : MvPolynomial (Fin 4) (ZMod 19) =>
        (p * MvPolynomial.pderiv i (decodeZ19 k (U c))).coeff (miToFinsupp α.val)) ?_
      ext γ
      by_cases hγ : miDeg (fun t => γ t) = d.val - k + 1
      · let β : HomMI (d.val - k + 1) := ⟨fun t => γ t, hγ⟩
        have hβ : miToFinsupp β.val = γ := by ext t; rfl
        rw [← hβ, coeff_polyOfHom_eq, coeff_decodeZ19, (hB (symId i m) c ⟨d.val - k + 1, by omega⟩).2 β]
      · have h0l : (polyOfHom (fun β : HomMI (d.val - k + 1) =>
            b_alg 10 16 A0inv_19 (symId i m) c β.val)).coeff γ = 0 := by
          by_contra hne; exact hγ (isDeg_polyOfHom _ γ hne)
        have h0r : (decodeZ19 (d.val - k + 1) (XB (symId i m) c ⟨d.val - k + 1, by omega⟩)).coeff γ = 0 := by
          by_contra hne; exact hγ (isDeg_decodeZ19 (d.val - k + 1) _ γ hne)
        rw [h0l, h0r]
    · intro j _ hne
      have hne' : miDeg α.val - j.val + 1 ≠ k := by
        have : j.val ≠ d.val - k + 1 := fun h => hne (Fin.ext h)
        have hαd := α.property; omega
      simp [Upoly, hne']
    · intro h; exact (h (Finset.mem_univ _)).elim

/-- Multi-degree column vector `fullColVec U : ColIdx → ZMod 19`. -/
def fullColVec (U : Fin 3 → Fin 13 → ℕ) : ColIdx → ZMod 19 := fun col =>
  ((slotVal (U col.2 ⟨miDeg col.1.val, by have := col.1.property; omega⟩) (slotMI col.1.val) : ℕ) : ZMod 19)

/-- Raw `M_half` output for multi-degree input `U` (with low-degree cutoff `L`, so `U c r = 0` for `r < L`). -/
def evalMHalfFullRow (L : ℕ) (XB : Fin 10 → Fin 3 → Fin 13 → ℕ) (XC : Fin 4 → Fin 3 → Fin 12 → ℕ)
    (U P1 : Fin 3 → Fin 13 → ℕ) (d : Fin 12) (m : Fin 4) : ℕ :=
  ∑ c : Fin 3,
    ((∑ k : Fin (d.val + 1 - L),
        XC m c ⟨k.val, Nat.lt_of_lt_of_le k.isLt (le_trans (Nat.sub_le (d.val + 1) L) d.isLt)⟩ *
        U c ⟨d.val - k.val, Nat.lt_of_le_of_lt (Nat.sub_le d.val k.val) (Nat.lt_succ_of_lt d.isLt)⟩) +
      ∑ i : Fin 4, ∑ k : Fin (min (d.val + 1) (d.val + 2 - L)),
        XB (symId i m) c ⟨k.val, Nat.lt_of_lt_of_le k.isLt (le_trans (Nat.min_le_left _ _) (Nat.le_succ_of_le d.isLt))⟩ *
          diffByIdx i (d.val - k.val + 1)
            (U c ⟨d.val - k.val + 1, Nat.succ_lt_succ (Nat.lt_of_le_of_lt (Nat.sub_le d.val k.val) d.isLt)⟩)
            (P1 c ⟨d.val - k.val + 1, Nat.succ_lt_succ (Nat.lt_of_le_of_lt (Nat.sub_le d.val k.val) d.isLt)⟩))

lemma sum_card_HomMI_B_bound (d : Fin 12) :
    (∑ k : Fin (d.val + 1),
      max 1 (Fintype.card (HomMI (min k.val (d.val - k.val))) * (19 * (19 * (d.val - k.val + 1))))) ≤
      591318 := by
  have hcard : ∀ n ≤ 5, Fintype.card (HomMI n) = (n + 3).choose 3 := fun n hn => by
    interval_cases n <;> simp [card_HomMI_formula, Fin.sum_univ_succ] <;> decide
  rcases d with ⟨dv, hdv⟩
  dsimp only
  interval_cases dv <;> simp [Fin.sum_univ_succ, hcard] <;> decide

lemma sum_card_HomMI_C_bound (d : Fin 12) :
    (∑ k : Fin (d.val + 1),
      max 1 (Fintype.card (HomMI (min k.val (d.val - k.val))) * (19 * 19))) ≤ 90972 := by
  have hcard : ∀ n ≤ 5, Fintype.card (HomMI n) = (n + 3).choose 3 := fun n hn => by
    interval_cases n <;> simp [card_HomMI_formula, Fin.sum_univ_succ] <;> decide
  rcases d with ⟨dv, hdv⟩
  dsimp only
  interval_cases dv <;> simp [Fin.sum_univ_succ, hcard] <;> decide

lemma evalMHalfFullRow_spec (L : ℕ)
    {XB : Fin 10 → Fin 3 → Fin 13 → ℕ} {XC : Fin 4 → Fin 3 → Fin 12 → ℕ}
    (hB : IsPackedB19 XB) (hC : IsPackedC19 XC)
    (U P1 : Fin 3 → Fin 13 → ℕ)
    (hU0 : ∀ c (r : Fin 13), r.val < L → U c r = 0)
    (hU0_chk : ∀ c, checkSimplex 0 (U c 0) = 0)
    (hU1 : ∀ c (r : Fin 12), L ≤ r.val + 1 →
      checkDiff1Simplex (r.val + 1) (U c ⟨r.val + 1, by omega⟩) (P1 c ⟨r.val + 1, by omega⟩) = 0)
    (d : Fin 12) (m : Fin 4) :
    IsSimplexPacked d.val (3 * (90972 + 4 * 591318)) (evalMHalfFullRow L XB XC U P1 d m) ∧
    ∀ α : HomMI d.val,
      (M_half *ᵥ fullColVec U) (⟨α.val, by rw [α.property]; omega⟩, m) =
        (miFact α.val : ZMod 19) *
          ((slotVal (evalMHalfFullRow L XB XC U P1 d m) (slotMI α.val) : ℕ) : ZMod 19) := by
  have hU_pack (c : Fin 3) (r : Fin 13) : IsSimplexPacked r.val 19 (U c r) := by
    by_cases hr0 : r.val = 0
    · have : r = 0 := Fin.ext hr0; subst this
      exact isSimplexPacked_of_checkSimplex 0 (U c 0) (by omega) (hU0_chk c)
    · by_cases hrL : r.val < L
      · rw [hU0 c r hrL]
        exact isSimplexPacked_mono (isSimplexPacked_zero r.val) (by omega)
      · have h1 := hU1 c ⟨r.val - 1, by omega⟩ (by dsimp; omega)
        have hfin : (⟨r.val - 1 + 1, by omega⟩ : Fin 13) = r := Fin.ext (by dsimp; omega)
        have hdeg : r.val - 1 + 1 = r.val := by omega
        rw [hfin] at h1
        have hs := (checkDiff1Simplex_sound (r.val - 1) (U c r) (P1 c r) (by omega) h1).1
        simpa [hdeg] using hs
  have hcard5 (n : ℕ) (hn : n ≤ 5) : Fintype.card (HomMI n) ≤ 56 := by
    interval_cases n <;> simp [card_HomMI_formula, Fin.sum_univ_succ]
  have hC_term (c : Fin 3) (k : Fin (d.val + 1 - L)) :
      IsSimplexPacked d.val (max 1 (Fintype.card (HomMI (min k.val (d.val - k.val))) * (19 * 19)))
        (XC m c ⟨k.val, Nat.lt_of_lt_of_le k.isLt (le_trans (Nat.sub_le (d.val + 1) L) d.isLt)⟩ *
          U c ⟨d.val - k.val, Nat.lt_of_le_of_lt (Nat.sub_le d.val k.val) (Nat.lt_succ_of_lt d.isLt)⟩) ∧
      decodeZ19 d.val
        (XC m c ⟨k.val, Nat.lt_of_lt_of_le k.isLt (le_trans (Nat.sub_le (d.val + 1) L) d.isLt)⟩ *
          U c ⟨d.val - k.val, Nat.lt_of_le_of_lt (Nat.sub_le d.val k.val) (Nat.lt_succ_of_lt d.isLt)⟩) =
        decodeZ19 k.val (XC m c ⟨k.val, Nat.lt_of_lt_of_le k.isLt (le_trans (Nat.sub_le (d.val + 1) L) d.isLt)⟩) *
        decodeZ19 (d.val - k.val)
          (U c ⟨d.val - k.val, Nat.lt_of_le_of_lt (Nat.sub_le d.val k.val) (Nat.lt_succ_of_lt d.isLt)⟩) := by
    have heq : k.val + (d.val - k.val) = d.val := by omega
    have hB1 : Fintype.card (HomMI (min k.val (d.val - k.val))) * (19 * 19) ≤ B1 := by
      have := hcard5 (min k.val (d.val - k.val)) (by omega)
      have : B1 = 16777216 := rfl; omega
    have h := isSimplexPacked_mul (d1 := k.val) (d2 := d.val - k.val) (by omega)
      (hC m c ⟨k.val, Nat.lt_of_lt_of_le k.isLt (le_trans (Nat.sub_le (d.val + 1) L) d.isLt)⟩).1
      (hU_pack c ⟨d.val - k.val, Nat.lt_of_le_of_lt (Nat.sub_le d.val k.val) (Nat.lt_succ_of_lt d.isLt)⟩) hB1
    rw [heq] at h; exact h
  have hB_term (c : Fin 3) (i : Fin 4) (k : Fin (min (d.val + 1) (d.val + 2 - L))) :
      IsSimplexPacked d.val
        (max 1 (Fintype.card (HomMI (min k.val (d.val - k.val))) * (19 * (19 * (d.val - k.val + 1)))))
        (XB (symId i m) c ⟨k.val, Nat.lt_of_lt_of_le k.isLt (le_trans (Nat.min_le_left _ _) (Nat.le_succ_of_le d.isLt))⟩ *
          diffByIdx i (d.val - k.val + 1)
            (U c ⟨d.val - k.val + 1, Nat.succ_lt_succ (Nat.lt_of_le_of_lt (Nat.sub_le d.val k.val) d.isLt)⟩)
            (P1 c ⟨d.val - k.val + 1, Nat.succ_lt_succ (Nat.lt_of_le_of_lt (Nat.sub_le d.val k.val) d.isLt)⟩)) ∧
      decodeZ19 d.val
        (XB (symId i m) c ⟨k.val, Nat.lt_of_lt_of_le k.isLt (le_trans (Nat.min_le_left _ _) (Nat.le_succ_of_le d.isLt))⟩ *
          diffByIdx i (d.val - k.val + 1)
            (U c ⟨d.val - k.val + 1, Nat.succ_lt_succ (Nat.lt_of_le_of_lt (Nat.sub_le d.val k.val) d.isLt)⟩)
            (P1 c ⟨d.val - k.val + 1, Nat.succ_lt_succ (Nat.lt_of_le_of_lt (Nat.sub_le d.val k.val) d.isLt)⟩)) =
        decodeZ19 k.val
          (XB (symId i m) c ⟨k.val, Nat.lt_of_lt_of_le k.isLt (le_trans (Nat.min_le_left _ _) (Nat.le_succ_of_le d.isLt))⟩) *
          MvPolynomial.pderiv i (decodeZ19 (d.val - k.val + 1)
            (U c ⟨d.val - k.val + 1, Nat.succ_lt_succ (Nat.lt_of_le_of_lt (Nat.sub_le d.val k.val) d.isLt)⟩)) := by
    have heq : k.val + (d.val - k.val) = d.val := by omega
    have hL : L ≤ (d.val - k.val) + 1 := by omega
    have hdiff := diffByIdx_sound i (d := d.val - k.val) (by omega)
      (hU1 c ⟨d.val - k.val, Nat.lt_of_le_of_lt (Nat.sub_le d.val k.val) d.isLt⟩ hL)
    have hB1 : Fintype.card (HomMI (min k.val (d.val - k.val))) * (19 * (19 * (d.val - k.val + 1))) ≤ B1 := by
      have hmul_le :
          Fintype.card (HomMI (min k.val (d.val - k.val))) * (19 * (19 * (d.val - k.val + 1))) ≤
            56 * (19 * (19 * 12)) :=
        Nat.mul_le_mul (hcard5 _ (by omega)) (Nat.mul_le_mul_left 19 (Nat.mul_le_mul_left 19 (by omega)))
      have : B1 = 16777216 := rfl; omega
    have h := isSimplexPacked_mul (d1 := k.val) (d2 := d.val - k.val) (by omega)
      (hB (symId i m) c ⟨k.val, Nat.lt_of_lt_of_le k.isLt (le_trans (Nat.min_le_left _ _) (Nat.le_succ_of_le d.isLt))⟩).1
      hdiff.1 hB1
    rw [hdiff.2] at h
    rw [heq] at h; exact h
  have hC_sum_le :
      (∑ k : Fin (d.val + 1 - L),
        max 1 (Fintype.card (HomMI (min k.val (d.val - k.val))) * (19 * 19))) ≤ 90972 := by
    let emb : Fin (d.val + 1 - L) ↪ Fin (d.val + 1) :=
      ⟨fun k => ⟨k.val, by omega⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
    calc (∑ k : Fin (d.val + 1 - L),
            max 1 (Fintype.card (HomMI (min k.val (d.val - k.val))) * (19 * 19)))
        = ∑ k ∈ Finset.univ.map emb,
            max 1 (Fintype.card (HomMI (min k.val (d.val - k.val))) * (19 * 19)) := by
          rw [Finset.sum_map]; rfl
      _ ≤ ∑ k : Fin (d.val + 1),
            max 1 (Fintype.card (HomMI (min k.val (d.val - k.val))) * (19 * 19)) :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      _ ≤ 90972 := sum_card_HomMI_C_bound d
  have hB_sum_le :
      (∑ k : Fin (min (d.val + 1) (d.val + 2 - L)),
        max 1 (Fintype.card (HomMI (min k.val (d.val - k.val))) * (19 * (19 * (d.val - k.val + 1))))) ≤
        591318 := by
    let emb : Fin (min (d.val + 1) (d.val + 2 - L)) ↪ Fin (d.val + 1) :=
      ⟨fun k => ⟨k.val, by omega⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
    calc (∑ k : Fin (min (d.val + 1) (d.val + 2 - L)),
            max 1 (Fintype.card (HomMI (min k.val (d.val - k.val))) * (19 * (19 * (d.val - k.val + 1)))))
        = ∑ k ∈ Finset.univ.map emb,
            max 1 (Fintype.card (HomMI (min k.val (d.val - k.val))) * (19 * (19 * (d.val - k.val + 1)))) := by
          rw [Finset.sum_map]; rfl
      _ ≤ ∑ k : Fin (d.val + 1),
            max 1 (Fintype.card (HomMI (min k.val (d.val - k.val))) * (19 * (19 * (d.val - k.val + 1)))) :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      _ ≤ 591318 := sum_card_HomMI_B_bound d
  have hC_sum (c : Fin 3) := isSimplexPacked_sum Finset.univ (d := d.val) (by omega)
    (fun k : Fin (d.val + 1 - L) => max 1 (Fintype.card (HomMI (min k.val (d.val - k.val))) * (19 * 19)))
    (fun k => XC m c ⟨k.val, Nat.lt_of_lt_of_le k.isLt (le_trans (Nat.sub_le (d.val + 1) L) d.isLt)⟩ *
      U c ⟨d.val - k.val, Nat.lt_of_le_of_lt (Nat.sub_le d.val k.val) (Nat.lt_succ_of_lt d.isLt)⟩)
    (fun k _ => (hC_term c k).1) (by have : B1 = 16777216 := rfl; omega)
  have hB_inner (c : Fin 3) (i : Fin 4) := isSimplexPacked_sum Finset.univ (d := d.val) (by omega)
    (fun k : Fin (min (d.val + 1) (d.val + 2 - L)) =>
      max 1 (Fintype.card (HomMI (min k.val (d.val - k.val))) * (19 * (19 * (d.val - k.val + 1)))))
    (fun k => XB (symId i m) c ⟨k.val, Nat.lt_of_lt_of_le k.isLt (le_trans (Nat.min_le_left _ _) (Nat.le_succ_of_le d.isLt))⟩ *
      diffByIdx i (d.val - k.val + 1)
        (U c ⟨d.val - k.val + 1, Nat.succ_lt_succ (Nat.lt_of_le_of_lt (Nat.sub_le d.val k.val) d.isLt)⟩)
        (P1 c ⟨d.val - k.val + 1, Nat.succ_lt_succ (Nat.lt_of_le_of_lt (Nat.sub_le d.val k.val) d.isLt)⟩))
    (fun k _ => (hB_term c i k).1) (by have : B1 = 16777216 := rfl; omega)
  have hB_outer (c : Fin 3) := isSimplexPacked_sum Finset.univ (d := d.val) (by omega)
    (fun _ : Fin 4 => max 1 (∑ k : Fin (min (d.val + 1) (d.val + 2 - L)),
      max 1 (Fintype.card (HomMI (min k.val (d.val - k.val))) * (19 * (19 * (d.val - k.val + 1))))))
    (fun i => ∑ k : Fin (min (d.val + 1) (d.val + 2 - L)),
      XB (symId i m) c ⟨k.val, Nat.lt_of_lt_of_le k.isLt (le_trans (Nat.min_le_left _ _) (Nat.le_succ_of_le d.isLt))⟩ *
        diffByIdx i (d.val - k.val + 1)
          (U c ⟨d.val - k.val + 1, Nat.succ_lt_succ (Nat.lt_of_le_of_lt (Nat.sub_le d.val k.val) d.isLt)⟩)
          (P1 c ⟨d.val - k.val + 1, Nat.succ_lt_succ (Nat.lt_of_le_of_lt (Nat.sub_le d.val k.val) d.isLt)⟩))
    (fun i _ => (hB_inner c i).1) (by
      have hs : (∑ _i : Fin 4, max 1 (∑ k : Fin (min (d.val + 1) (d.val + 2 - L)),
          max 1 (Fintype.card (HomMI (min k.val (d.val - k.val))) * (19 * (19 * (d.val - k.val + 1)))))) ≤
          4 * 591318 := by
        calc _ ≤ ∑ _i : Fin 4, (591318 : ℕ) := Finset.sum_le_sum fun _ _ => by omega
          _ = 4 * 591318 := by simp [Finset.sum_const]
      have : B1 = 16777216 := rfl; omega)
  have hCB (c : Fin 3) := isSimplexPacked_add (by omega) (hC_sum c).1 (hB_outer c).1 (by
    have hs : (∑ _i : Fin 4, max 1 (∑ k : Fin (min (d.val + 1) (d.val + 2 - L)),
        max 1 (Fintype.card (HomMI (min k.val (d.val - k.val))) * (19 * (19 * (d.val - k.val + 1)))))) ≤
        4 * 591318 := by
      calc _ ≤ ∑ _i : Fin 4, (591318 : ℕ) := Finset.sum_le_sum fun _ _ => by omega
        _ = 4 * 591318 := by simp [Finset.sum_const]
    have : B1 = 16777216 := rfl; omega)
  have hCB_mono (c : Fin 3) : IsSimplexPacked d.val (90972 + 4 * 591318)
      ((∑ k : Fin (d.val + 1 - L),
          XC m c ⟨k.val, Nat.lt_of_lt_of_le k.isLt (le_trans (Nat.sub_le (d.val + 1) L) d.isLt)⟩ *
          U c ⟨d.val - k.val, Nat.lt_of_le_of_lt (Nat.sub_le d.val k.val) (Nat.lt_succ_of_lt d.isLt)⟩) +
        ∑ i : Fin 4, ∑ k : Fin (min (d.val + 1) (d.val + 2 - L)),
          XB (symId i m) c ⟨k.val, Nat.lt_of_lt_of_le k.isLt (le_trans (Nat.min_le_left _ _) (Nat.le_succ_of_le d.isLt))⟩ *
            diffByIdx i (d.val - k.val + 1)
              (U c ⟨d.val - k.val + 1, Nat.succ_lt_succ (Nat.lt_of_le_of_lt (Nat.sub_le d.val k.val) d.isLt)⟩)
              (P1 c ⟨d.val - k.val + 1, Nat.succ_lt_succ (Nat.lt_of_le_of_lt (Nat.sub_le d.val k.val) d.isLt)⟩)) := by
    have hs : (∑ _i : Fin 4, max 1 (∑ k : Fin (min (d.val + 1) (d.val + 2 - L)),
        max 1 (Fintype.card (HomMI (min k.val (d.val - k.val))) * (19 * (19 * (d.val - k.val + 1)))))) ≤
        4 * 591318 := by
      calc _ ≤ ∑ _i : Fin 4, (591318 : ℕ) := Finset.sum_le_sum fun _ _ => by omega
        _ = 4 * 591318 := by simp [Finset.sum_const]
    refine ⟨fun α => lt_of_lt_of_le ((hCB c).1.1 α) (by omega), (hCB c).1.2⟩
  have htot := isSimplexPacked_sum Finset.univ (d := d.val) (by omega)
    (fun _ : Fin 3 => 90972 + 4 * 591318)
    (fun c => (∑ k : Fin (d.val + 1 - L),
        XC m c ⟨k.val, Nat.lt_of_lt_of_le k.isLt (le_trans (Nat.sub_le (d.val + 1) L) d.isLt)⟩ *
        U c ⟨d.val - k.val, Nat.lt_of_le_of_lt (Nat.sub_le d.val k.val) (Nat.lt_succ_of_lt d.isLt)⟩) +
      ∑ i : Fin 4, ∑ k : Fin (min (d.val + 1) (d.val + 2 - L)),
        XB (symId i m) c ⟨k.val, Nat.lt_of_lt_of_le k.isLt (le_trans (Nat.min_le_left _ _) (Nat.le_succ_of_le d.isLt))⟩ *
          diffByIdx i (d.val - k.val + 1)
            (U c ⟨d.val - k.val + 1, Nat.succ_lt_succ (Nat.lt_of_le_of_lt (Nat.sub_le d.val k.val) d.isLt)⟩)
            (P1 c ⟨d.val - k.val + 1, Nat.succ_lt_succ (Nat.lt_of_le_of_lt (Nat.sub_le d.val k.val) d.isLt)⟩))
    (fun c _ => hCB_mono c) (by
      have hc : (∑ _c : Fin 3, (90972 + 4 * 591318 : ℕ)) = 3 * (90972 + 4 * 591318) := by
        simp [Finset.sum_const]
      have : B1 = 16777216 := rfl; omega)
  have htot_pack : IsSimplexPacked d.val (3 * (90972 + 4 * 591318)) (evalMHalfFullRow L XB XC U P1 d m) := by
    have hc : (∑ _c : Fin 3, (90972 + 4 * 591318 : ℕ)) = 3 * (90972 + 4 * 591318) := by
      simp [Finset.sum_const]
    have h1 := htot.1; rw [hc] at h1
    exact ⟨fun α => lt_of_lt_of_le (h1.1 α) (by omega), h1.2⟩
  refine ⟨htot_pack, fun α => ?_⟩
  let Upoly : Fin 3 → Fin 13 → MvPolynomial (Fin 4) (ZMod 19) := fun c r => decodeZ19 r.val (U c r)
  have hv_eq : fullColVec U =
      fun col : ColIdx => (Upoly col.2 ⟨miDeg col.1.val, by have := col.1.property; omega⟩).coeff
        (miToFinsupp col.1.val) := by
    funext col; dsimp only [fullColVec, Upoly]
    let β : HomMI (miDeg col.1.val) := ⟨col.1.val, rfl⟩
    change ((slotVal (U col.2 ⟨miDeg col.1.val, _⟩) (slotMI β.val) : ℕ) : ZMod 19) = _
    rw [← coeff_decodeZ19]
  rw [hv_eq, M_half_mulVec_eq Upoly (fun c r => isDeg_decodeZ19 r.val _) ⟨α.val, by rw [α.property]; omega⟩ m]
  congr 1
  rw [← coeff_decodeZ19 d.val _ α]
  unfold evalMHalfFullRow
  rw [htot.2.2, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [(hCB c).2.2, AddMonoidAlgebra.coeff_add, add_apply, (hC_sum c).2.2,
    MvPolynomial.coeff_sum, (hB_outer c).2.2]
  have hdec0_fn (n : ℕ) : decodeZ19 n 0 = 0 := by simp [decodeZ19, slotVal]
  refine congrArg₂ (· + ·) ?_ ?_
  · let emb : Fin (d.val + 1 - L) ↪ Fin (miDeg α.val + 1) :=
      ⟨fun k => ⟨k.val, by rw [α.property]; omega⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
    rw [← Finset.sum_subset (s₁ := Finset.univ.map emb) (Finset.subset_univ _)]
    · rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [(hC_term c k).2]
      have hd_eq : miDeg α.val - k.val = d.val - k.val := by rw [α.property]
      have hemb : (emb k).val = k.val := rfl
      simp only [hemb, Upoly]
      have hfin : (⟨miDeg α.val - k.val, by rw [α.property]; omega⟩ : Fin 13) =
          ⟨d.val - k.val, Nat.lt_of_le_of_lt (Nat.sub_le d.val k.val) (Nat.lt_succ_of_lt d.isLt)⟩ := Fin.ext hd_eq
      rw [hfin, hd_eq]
      refine congrArg (fun p : MvPolynomial (Fin 4) (ZMod 19) =>
        (p * decodeZ19 (d.val - k.val)
          (U c ⟨d.val - k.val, Nat.lt_of_le_of_lt (Nat.sub_le d.val k.val) (Nat.lt_succ_of_lt d.isLt)⟩)).coeff
          (miToFinsupp α.val)) ?_
      ext γ
      by_cases hγ : miDeg (fun t => γ t) = k.val
      · let β : HomMI k.val := ⟨fun t => γ t, hγ⟩
        have hβ : miToFinsupp β.val = γ := by ext t; rfl
        rw [← hβ, coeff_polyOfHom_eq, coeff_decodeZ19,
          (hC m c ⟨k.val, Nat.lt_of_lt_of_le k.isLt (le_trans (Nat.sub_le (d.val + 1) L) d.isLt)⟩).2 β]
      · have h0l : (polyOfHom (fun β : HomMI k.val => c_alg 10 16 A0inv_19 m c β.val)).coeff γ = 0 := by
          by_contra hne; exact hγ (isDeg_polyOfHom _ γ hne)
        have h0r : (decodeZ19 k.val
            (XC m c ⟨k.val, Nat.lt_of_lt_of_le k.isLt (le_trans (Nat.sub_le (d.val + 1) L) d.isLt)⟩)).coeff γ = 0 := by
          by_contra hne; exact hγ (isDeg_decodeZ19 k.val _ γ hne)
        exact h0l.trans h0r.symm
    · intro k _ hnot
      have hαd : miDeg α.val = d.val := α.property
      have hlt : miDeg α.val - k.val < L := by
        by_contra hge
        apply hnot
        refine Finset.mem_map.mpr ⟨⟨k.val, by omega⟩, Finset.mem_univ _, rfl⟩
      have hu0 : U c ⟨miDeg α.val - k.val, by omega⟩ = 0 := hU0 c _ hlt
      simp [Upoly, hu0, hdec0_fn]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [(hB_inner c i).2.2, MvPolynomial.coeff_sum]
    let emb : Fin (min (d.val + 1) (d.val + 2 - L)) ↪ Fin (miDeg α.val + 1) :=
      ⟨fun k => ⟨k.val, by rw [α.property]; omega⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
    rw [← Finset.sum_subset (s₁ := Finset.univ.map emb) (Finset.subset_univ _)]
    · rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [(hB_term c i k).2]
      have hd_eq : miDeg α.val - k.val + 1 = d.val - k.val + 1 := by rw [α.property]
      have hemb : (emb k).val = k.val := rfl
      simp only [hemb, Upoly]
      have hfin : (⟨miDeg α.val - k.val + 1, by rw [α.property]; omega⟩ : Fin 13) =
          ⟨d.val - k.val + 1, Nat.succ_lt_succ (Nat.lt_of_le_of_lt (Nat.sub_le d.val k.val) d.isLt)⟩ := Fin.ext hd_eq
      rw [hfin, hd_eq]
      refine congrArg (fun p : MvPolynomial (Fin 4) (ZMod 19) =>
        (p * MvPolynomial.pderiv i (decodeZ19 (d.val - k.val + 1)
          (U c ⟨d.val - k.val + 1, Nat.succ_lt_succ (Nat.lt_of_le_of_lt (Nat.sub_le d.val k.val) d.isLt)⟩))).coeff
          (miToFinsupp α.val)) ?_
      ext γ
      by_cases hγ : miDeg (fun t => γ t) = k.val
      · let β : HomMI k.val := ⟨fun t => γ t, hγ⟩
        have hβ : miToFinsupp β.val = γ := by ext t; rfl
        rw [← hβ, coeff_polyOfHom_eq, coeff_decodeZ19,
          (hB (symId i m) c ⟨k.val, Nat.lt_of_lt_of_le k.isLt (le_trans (Nat.min_le_left _ _) (Nat.le_succ_of_le d.isLt))⟩).2 β]
      · have h0l : (polyOfHom (fun β : HomMI k.val =>
            b_alg 10 16 A0inv_19 (symId i m) c β.val)).coeff γ = 0 := by
          by_contra hne; exact hγ (isDeg_polyOfHom _ γ hne)
        have h0r : (decodeZ19 k.val
            (XB (symId i m) c ⟨k.val, Nat.lt_of_lt_of_le k.isLt (le_trans (Nat.min_le_left _ _) (Nat.le_succ_of_le d.isLt))⟩)).coeff γ = 0 := by
          by_contra hne; exact hγ (isDeg_decodeZ19 k.val _ γ hne)
        exact h0l.trans h0r.symm
    · intro k _ hnot
      have hαd : miDeg α.val = d.val := α.property
      have hlt : miDeg α.val - k.val + 1 < L := by
        by_contra hge
        apply hnot
        refine Finset.mem_map.mpr ⟨⟨k.val, by have := k.isLt; omega⟩, Finset.mem_univ _, rfl⟩
      have hu0 : U c ⟨miDeg α.val - k.val + 1, by omega⟩ = 0 := hU0 c _ hlt
      simp [Upoly, hu0, hdec0_fn]

lemma M_half_fullColVec_row_zero (L : ℕ)
    {XB : Fin 10 → Fin 3 → Fin 13 → ℕ} {XC : Fin 4 → Fin 3 → Fin 12 → ℕ}
    (hB : IsPackedB19 XB) (hC : IsPackedC19 XC)
    (U P1 : Fin 3 → Fin 13 → ℕ)
    (hU0 : ∀ c (r : Fin 13), r.val < L → U c r = 0)
    (hU0_chk : ∀ c, checkSimplex 0 (U c 0) = 0)
    (hU1 : ∀ c (r : Fin 12), L ≤ r.val + 1 →
      checkDiff1Simplex (r.val + 1) (U c ⟨r.val + 1, by omega⟩) (P1 c ⟨r.val + 1, by omega⟩) = 0)
    (d : Fin 12) (m : Fin 4)
    (hsum : sumSimplex d.val (evalMHalfFullRow L XB XC U P1 d m) = 0) :
    ∀ α : HomMI d.val,
      (M_half *ᵥ fullColVec U) (⟨α.val, by rw [α.property]; omega⟩, m) = 0 := by
  intro α
  obtain ⟨_, hact⟩ := evalMHalfFullRow_spec L hB hC U P1 hU0 hU0_chk hU1 d m
  rw [hact α]
  have hdec0 := decodeZ19_eq_zero_of_sumSimplex (by omega) hsum
  have hc0 := congrArg (fun p : MvPolynomial (Fin 4) (ZMod 19) => p.coeff (miToFinsupp α.val)) hdec0
  rw [coeff_decodeZ19] at hc0
  simp only [AddMonoidAlgebra.coeff_zero, zero_apply] at hc0
  rw [hc0, mul_zero]

lemma M_half_fullColVec_row_of_checkFact (L : ℕ)
    {XB : Fin 10 → Fin 3 → Fin 13 → ℕ} {XC : Fin 4 → Fin 3 → Fin 12 → ℕ}
    (hB : IsPackedB19 XB) (hC : IsPackedC19 XC)
    (U P1 : Fin 3 → Fin 13 → ℕ)
    (hU0 : ∀ c (r : Fin 13), r.val < L → U c r = 0)
    (hU0_chk : ∀ c, checkSimplex 0 (U c 0) = 0)
    (hU1 : ∀ c (r : Fin 12), L ≤ r.val + 1 →
      checkDiff1Simplex (r.val + 1) (U c ⟨r.val + 1, by omega⟩) (P1 c ⟨r.val + 1, by omega⟩) = 0)
    (d : Fin 12) (m : Fin 4) (qs : ℕ)
    (hchk : checkFactFromRawSimplexOff d.val 0 (evalMHalfFullRow L XB XC U P1 d m) qs = 0) :
    IsSimplexPacked d.val 19 qs ∧
    ∀ α : HomMI d.val,
      (M_half *ᵥ fullColVec U) (⟨α.val, by rw [α.property]; omega⟩, m) =
        ((slotVal qs (slotMI α.val) : ℕ) : ZMod 19) := by
  obtain ⟨_, hact⟩ := evalMHalfFullRow_spec L hB hC U P1 hU0 hU0_chk hU1 d m
  obtain ⟨hqs_pack, hqs_val⟩ := checkFactFromRawSimplexOff_sound d.val 0 _ qs (by omega) hchk
  refine ⟨hqs_pack, fun α => ?_⟩
  rw [hact α]
  have hv := hqs_val α
  simp only [zero_smul, add_zero] at hv
  exact hv.symm

end BridgeZ19

end Gromov.LocalDecomp.SpacetimeGerm
