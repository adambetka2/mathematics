import dpcoloring.loops
open Polynomial
namespace DP
noncomputable section
open scoped Classical
variable {q : ℕ}

def product (p : Cover q) : List Block → ℝ
  | [] => 1
  | b::bs => weight p b * product p bs

def ideal : List Block → Polynomial ℝ
  | [] => 1
  | b::bs => (if balanced b then X else 0) * ideal bs

theorem ideal_cons (b : Block) (bs : List Block) (q : ℕ) :
    (ideal (b::bs)).eval (q : ℝ) = base q b * (ideal bs).eval (q : ℝ) := by
  by_cases hb : balanced b <;> simp [ideal,base,hb]

theorem ideal_bound (bs : List Block) (q : ℕ) :
    |(ideal bs).eval (q : ℝ)| ≤ (q : ℝ)^bs.length := by
  induction bs with
  | nil => simp [ideal]
  | cons b bs ih =>
    rw [ideal_cons, abs_mul, List.length_cons, pow_succ']
    apply mul_le_mul _ ih (abs_nonneg _) (Nat.cast_nonneg _)
    by_cases h : balanced b <;> simp [base,h]

theorem product_error (p : Cover q) (bs : List Block) (B : ℝ)
    (hB : 0 ≤ B) (h : ∀ b ∈ bs, |weight p b - base q b| ≤ B) :
    |product p bs - (ideal bs).eval (q : ℝ)| * q ≤
      bs.length * B * (q : ℝ)^bs.length := by
  induction bs with
  | nil => simp [product,ideal]
  | cons b bs ih =>
    have hw := weight_bound p b
    have hu := h b (by simp)
    specialize ih (fun c hc => h c (by simp [hc]))
    let z := (ideal bs).eval (q : ℝ)
    rw [ideal_cons,product, List.length_cons, Nat.cast_add, Nat.cast_one, pow_succ]
    have eq : weight p b * product p bs - base q b * z =
        weight p b * (product p bs-z) + (weight p b - base q b) * z := by ring
    rw [eq]
    calc
      _ ≤ (|weight p b * (product p bs-z)| + |(weight p b - base q b)*z|) * q :=
        mul_le_mul_of_nonneg_right (abs_add_le _ _) (Nat.cast_nonneg _)
      _ = weight p b * (|product p bs-z| * q) +
            (|weight p b - base q b| * |z|)*q := by
              rw [abs_mul,abs_mul,abs_of_nonneg hw.1]; ring
      _ ≤ (q : ℝ) * (bs.length * B * (q : ℝ)^bs.length) +
              (B * (q : ℝ)^bs.length)*q := by
        exact add_le_add (mul_le_mul hw.2 ih (by positivity) (by positivity))
          (mul_le_mul_of_nonneg_right
            (mul_le_mul hu (ideal_bound bs q) (abs_nonneg _) hB) (by positivity))
      _ = _ := by ring

/-- All rank ≥ 4 terms and the balanced terms of rank 3. -/
structure Term where
  blocks : List Block
  sign : ℝ
  unit : |sign| ≤ 1
  size : blocks.length ≤ 16 ∨ (blocks.length ≤ 17 ∧ ∀ b ∈ blocks, balanced b)

def err (p : Cover q) := 34 * D p * (q : ℝ)^16 + 16 * F p * (q : ℝ)^15

theorem term_bound (p : Cover q) (ht : p 64 = 1) (hq : 1 ≤ (q : ℝ)) (t : Term) :
    |t.sign * product p t.blocks - t.sign * (ideal t.blocks).eval (q : ℝ)| ≤ err p := by
  rw [← mul_sub,abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) t.unit).trans ?_
  have hd := D0 p
  have hf := F0 p
  have hq' : 0 < (q : ℝ) := by linarith
  apply le_of_mul_le_mul_right _ hq'
  rcases t.size with h|⟨h,hb⟩
  · have hh (b : Block) : |weight p b - base q b| ≤ 2*D p + F p := by
      by_cases he : balanced b
      · exact le_add_of_le_of_nonneg (even_error p ht b he) hf
      have hh := abs_le.mp (odd_error p ht b he)
      rw [base, ite_eq_right he, sub_zero,abs_of_nonneg (weight_bound p b).1]
      linarith
    refine (product_error p t.blocks (2*D p + F p) (by positivity) (fun b _ => hh b)).trans ?_
    have hl : (t.blocks.length : ℝ) ≤ 16 := by exact_mod_cast h
    calc
      _ ≤ 16 * (2*D p+F p) * (q : ℝ)^16 :=
          mul_le_mul (mul_le_mul_of_nonneg_right hl (by positivity))
            (pow_le_pow_right₀ hq h) (by positivity) (by positivity)
      _ ≤ err p * q := by
        unfold err
        nlinarith only [mul_nonneg hd (show 0 ≤ (q : ℝ)^16 by positivity),
          mul_nonneg (mul_nonneg hd (show 0 ≤ (q : ℝ)^16 by positivity)) (sub_nonneg.mpr hq)]
  · refine (product_error p t.blocks (2*D p) (by positivity)
        (fun b hi => even_error p ht b (hb b hi))).trans ?_
    have hl : (t.blocks.length : ℝ) ≤ 17 := by exact_mod_cast h
    calc
      _ ≤ 17 * (2*D p) * (q : ℝ)^17 :=
          mul_le_mul (mul_le_mul_of_nonneg_right hl (by positivity))
            (pow_le_pow_right₀ hq h) (by positivity) (by positivity)
      _ ≤ err p * q := by
        unfold err
        nlinarith only [mul_nonneg hf (show 0 ≤ (q : ℝ)^16 by positivity)]

end
end DP
