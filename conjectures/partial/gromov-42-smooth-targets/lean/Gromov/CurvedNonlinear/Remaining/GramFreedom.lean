module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FieldSimp

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Frontier.Gram

open Matrix

abbrev Idx := Fin 3
abbrev Mat (K : Type) := Matrix Idx Idx K

variable {K : Type} [Field K] [CharZero K]

def Wide (Q S : Mat K) : Prop :=
  ∀ c : Fin 10 → K, ∃ δ : Derivation ℚ K K, (∀ i, δ (c i) = 0) ∧
    ¬ ((∀ i j, δ (Q i j) = 0) ∧ ∀ i j, δ (S i j) = 0)

def gram {L : Type} [CommRing L] (Q : Mat L) : Mat L := Matrix.of fun i j =>
  Q i 1 * Q j 1 - 2 * (Q i 0 * Q j 2 + Q i 2 * Q j 0)

variable {Q S : Mat K} {δ : Derivation ℚ K K}

omit [CharZero K] in
lemma symmetric (Q : Mat K) (i j : Idx) : gram Q i j = gram Q j i := by
  simp only [gram, Matrix.of_apply]
  ring

lemma deriv_two (δ : Derivation ℚ K K) : δ 2 = 0 := by simpa using δ.map_natCast 2

lemma deriv_four (δ : Derivation ℚ K K) : δ 4 = 0 := by simpa using δ.map_natCast 4

lemma quadratic {a b c x : K} (ha : a ≠ 0) (he : a*x*x + b*x + c = 0)
    (h₁ : δ a = 0) (h₂ : δ b = 0) (h₃ : δ c = 0) : δ x = 0 := by
  have hd := congrArg δ he
  simp only [map_add, Derivation.leibniz, smul_eq_mul, h₁, h₂, h₃, map_zero] at hd
  have hf : (2*a*x+b)*δ x = 0 := by linear_combination hd
  rcases mul_eq_zero.mp hf with h | h
  · have hd' := congrArg δ h
    simp only [map_add, Derivation.leibniz, smul_eq_mul, h₁, h₂, deriv_two, map_zero] at hd'
    apply (mul_eq_zero.mp (show 2*a*δ x = 0 by linear_combination hd')).resolve_left
    exact mul_ne_zero two_ne_zero ha
  exact h

lemma other_row {i j : Idx} (hi : gram Q i i ≠ 0)
    (he : gram Q i i * gram Q j j = gram Q i j * gram Q i j) :
    ∃ t, ∀ δ : Derivation ℚ K K, (∀ k, δ (Q i k) = 0) → δ (Q j 1) = 0 → δ t = 0 →
      ∀ k, δ (Q j k) = 0 := by
  simp only [gram, Matrix.of_apply] at hi he
  by_cases hx : Q i 0 ≠ 0
  · refine ⟨Q j 0, fun δ h hy h₀ => ?_⟩
    let a := -(2 * Q i 0) * (2 * Q i 0)
    let d := Q i 1 * Q i 1 - 4 * Q i 0 * Q i 2
    let e := Q i 1 * Q j 1 - 2 * Q i 2 * Q j 0
    let b := -4 * d * Q j 0 + 4 * Q i 0 * e
    let c := d * Q j 1 * Q j 1 - e * e
    have hz : δ (Q j 2) = 0 := by
      apply quadratic (a := a) (b := b) (c := c)
      · exact mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero two_ne_zero hx)) (mul_ne_zero two_ne_zero hx)
      · unfold a b c d e
        linear_combination he
      all_goals simp [a, b, c, d, e, Derivation.leibniz, deriv_two, deriv_four, h, h₀, hy]
    intro k
    fin_cases k <;> assumption
  push Not at hx
  by_cases hz : Q i 2 ≠ 0
  · refine ⟨Q j 2, fun δ h hy h₂ => ?_⟩
    let a := -(2 * Q i 2) * (2 * Q i 2)
    let d := Q i 1 * Q i 1 - 4 * Q i 0 * Q i 2
    let e := Q i 1 * Q j 1 - 2 * Q i 0 * Q j 2
    let b := -4 * d * Q j 2 + 4 * Q i 2 * e
    let c := d * Q j 1 * Q j 1 - e * e
    have h₀ : δ (Q j 0) = 0 := by
      apply quadratic (a := a) (b := b) (c := c)
      · exact mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero two_ne_zero hz)) (mul_ne_zero two_ne_zero hz)
      · unfold a b c d e
        linear_combination he
      all_goals simp [a, b, c, d, e, Derivation.leibniz, deriv_two, deriv_four, h, h₂, hy]
    intro k
    fin_cases k <;> assumption
  push Not at hz
  simp only [hx, hz, zero_mul, mul_zero, add_zero, sub_zero] at hi he
  have h₁ : Q i 1 ≠ 0 := left_ne_zero_of_mul hi
  have hp : (4 * Q i 1 * Q i 1) * (Q j 0 * Q j 2) = 0 := by linear_combination -he
  rcases mul_eq_zero.mp ((mul_eq_zero.mp hp).resolve_left
    (mul_ne_zero (mul_ne_zero (by norm_num) h₁) h₁)) with h | h
  · refine ⟨Q j 2, fun δ _ hy h₂ k => ?_⟩
    fin_cases k <;> simp [h, hy, h₂]
  · refine ⟨Q j 0, fun δ _ hy h₀ k => ?_⟩
    fin_cases k <;> simp [h, hy, h₀]


def Triple (i j k : Idx) : Prop :=
  (i = 0 ∧ j = 1 ∧ k = 2) ∨ (i = 0 ∧ j = 2 ∧ k = 1) ∨
  (i = 1 ∧ j = 0 ∧ k = 2) ∨ (i = 1 ∧ j = 2 ∧ k = 0) ∨
  (i = 2 ∧ j = 0 ∧ k = 1) ∨ (i = 2 ∧ j = 1 ∧ k = 0)

lemma complete (i j : Idx) (h : i ≠ j) : ∃ k, Triple i j k := by
  revert h j i
  unfold Triple
  decide

lemma triple (i : Idx) : ∃ j k, Triple i j k := by
  revert i
  unfold Triple
  decide

variable {i j k : Idx}

lemma Triple.cases (h : Triple i j k) (t : Idx) : t = i ∨ t = j ∨ t = k := by
  revert h t k j i
  unfold Triple
  decide

omit [CharZero K] in
lemma Triple.total (h : Triple i j k) (f : Idx → K) :
    ∑ r, f r = f i + f j + f k := by
  rw [Fin.sum_univ_three]
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> ring

def change (δ : Derivation ℚ K K) (S : Mat K) : Mat K := Matrix.of fun i j => δ (S i j)

lemma derivative {c : K} (h : S * gram Q = c • (1 : Mat K))
    (hQ : ∀ i j, δ (Q i j) = 0) (hc : δ c = 0) : change δ S * gram Q = 0 := by
  have hg (i j : Idx) : δ (gram Q i j) = 0 := by
    simp [gram, Derivation.leibniz, hQ, deriv_two]
  ext i j
  have he := congrArg δ (congrFun (congrFun h i) j)
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
    map_sum, Derivation.leibniz, hg, hc, mul_zero, zero_add, change, Matrix.of_apply,
    Matrix.zero_apply] at he ⊢
  split_ifs at he <;> simpa [mul_comm] using he

lemma Wide.freeze (h : Wide Q S) (x : K) :
    ∃ δ : Derivation ℚ K K, (∀ i j, δ (Q i j) = 0) ∧ δ x = 0 ∧ change δ S ≠ 0 := by
  obtain ⟨δ, e, he⟩ := h ![Q 0 0, Q 0 1, Q 0 2, Q 1 0, Q 1 1, Q 1 2, Q 2 0, Q 2 1, Q 2 2, x]
  have hQ : ∀ i j, δ (Q i j) = 0 := by
    intro i j
    fin_cases i <;> fin_cases j
    exacts [e 0,e 1,e 2,e 3,e 4,e 5,e 6,e 7,e 8]
  exact ⟨δ, hQ, e 9, fun h₀ => he ⟨hQ, fun i j => congrFun (congrFun h₀ i) j⟩⟩

lemma Wide.singular (h : Wide Q S) {c : K} (he : S * gram Q = c • (1 : Mat K)) : c = 0 := by
  by_contra hc
  obtain ⟨δ, hQ, hd, hn⟩ := h.freeze c
  have hz := derivative he hQ hd
  have hi : (c⁻¹ • S) * gram Q = 1 := by rw [smul_mul_assoc, he, inv_smul_smul₀ hc]
  have hr : gram Q * (c⁻¹ • S) = 1 := mul_eq_one_comm.mp hi
  apply hn
  calc change δ S = change δ S * 1 := (Matrix.mul_one _).symm
    _ = 0 := by rw [← hr, ← Matrix.mul_assoc, hz, Matrix.zero_mul]


lemma change_zero (he : S * gram Q = 0) (hQ : ∀ i j, δ (Q i j) = 0) :
    change δ S * gram Q = 0 :=
  derivative (c := 0) (by rwa [zero_smul]) hQ (map_zero _)

omit [CharZero K] in
lemma kill_row {Z : Mat K} (hz : Z * gram Q = 0) (ht : Triple i j k)
    (hp : gram Q i i * gram Q j j ≠ gram Q i j * gram Q i j)
    (u : Idx) (hu : Z u k = 0) : ∀ l, Z u l = 0 := by
  have h₁ := congrFun (congrFun hz u) i
  have h₂ := congrFun (congrFun hz u) j
  rw [Matrix.mul_apply, ht.total, hu, zero_mul, add_zero, symmetric Q j i, Matrix.zero_apply] at h₁
  rw [Matrix.mul_apply, ht.total, hu, zero_mul, add_zero, Matrix.zero_apply] at h₂
  have hh := sub_ne_zero.mpr hp
  intro l
  rcases ht.cases l with rfl | rfl | rfl
  · apply (mul_eq_zero.mp (show _ * Z u l = 0 by
      linear_combination gram Q j j * h₁ - gram Q l j * h₂)).resolve_left hh
  · apply (mul_eq_zero.mp (show _ * Z u l = 0 by
      linear_combination gram Q i i * h₂ - gram Q i l * h₁)).resolve_left hh
  exact hu

lemma Wide.rank_one (h : Wide Q S) (hs : ∀ i j, S i j = S j i) (he : S * gram Q = 0)
    (i j : Idx) : gram Q i i * gram Q j j = gram Q i j * gram Q i j := by
  by_contra hp
  obtain ⟨k, ht⟩ := complete i j (fun hij => hp (by rw [hij]))
  obtain ⟨δ, hQ, hk, hn⟩ := h.freeze (S k k)
  have hz := change_zero he hQ
  have hw := kill_row hz ht hp k hk
  apply hn
  ext u v
  apply kill_row hz ht hp u _ v
  change δ (S u k) = 0
  rw [hs]
  exact hw u

lemma Wide.zero_diag (h : Wide Q S) (hs : ∀ i j, S i j = S j i)
    (he : S * gram Q = 0) (i : Idx) : gram Q i i = 0 := by
  by_contra hi
  obtain ⟨j, k, ht⟩ := triple i
  obtain ⟨a, ha⟩ := other_row hi (h.rank_one hs he i j)
  obtain ⟨b, hb⟩ := other_row hi (h.rank_one hs he i k)
  obtain ⟨δ, e, hn⟩ := h ![Q i 0,Q i 1,Q i 2,Q j 1,a,Q k 1,b,S j j,S j k,S k k]
  have h₁ (l : Idx) : δ (Q i l) = 0 := by
    fin_cases l
    exacts [e 0,e 1,e 2]
  have hQ (r l : Idx) : δ (Q r l) = 0 := by
    rcases ht.cases r with rfl | rfl | rfl
    · exact h₁ l
    · exact ha δ h₁ (e 3) (e 4) l
    exact hb δ h₁ (e 5) (e 6) l
  have hz := change_zero he hQ
  have h₂ (u : Idx) (hj : δ (S u j) = 0) (hk : δ (S u k) = 0) : δ (S u i) = 0 := by
    have hu := congrFun (congrFun hz u) i
    rw [Matrix.mul_apply, ht.total, change, Matrix.of_apply, Matrix.of_apply, Matrix.of_apply,
      hj, hk, zero_mul, zero_mul, add_zero, add_zero, Matrix.zero_apply] at hu
    exact (mul_eq_zero.mp hu).resolve_right hi
  have hj : δ (S j i) = 0 := h₂ j (e 7) (e 8)
  have hk : δ (S k i) = 0 := h₂ k (by rw [hs]; exact e 8) (e 9)
  have hii : δ (S i i) = 0 := h₂ i (by rwa [hs]) (by rwa [hs])
  apply hn
  refine ⟨hQ, fun u v => ?_⟩
  rcases ht.cases u with rfl | rfl | rfl <;> rcases ht.cases v with rfl | rfl | rfl
  exacts [hii, by rwa [hs], by rwa [hs], hj, e 7, e 8, hk, by rw [hs]; exact e 8, e 9]


lemma Wide.symmetric_freeze (h : Wide Q S) (hs : ∀ i j, S i j = S j i) (a b c d : K) :
    ∃ δ : Derivation ℚ K K, δ a = 0 ∧ δ b = 0 ∧ δ c = 0 ∧ δ d = 0 ∧
      ¬ ∀ i j, δ (Q i j) = 0 := by
  obtain ⟨δ, e, hn⟩ := h ![a,b,c,d,S 0 0,S 0 1,S 0 2,S 1 1,S 1 2,S 2 2]
  refine ⟨δ,e 0,e 1,e 2,e 3,fun hQ => hn ⟨hQ, ?_⟩⟩
  intro i j
  fin_cases i <;> fin_cases j
  exacts [e 4,e 5,e 6,by rw [hs]; exact e 5,e 7,e 8,by rw [hs]; exact e 6,by rw [hs]; exact e 8,e 9]

lemma isotropic (hg : ∀ i j, gram Q i j = 0) (i j : Idx) :
    Q i 0 * Q j 1 = Q i 1 * Q j 0 ∧ Q i 0 * Q j 2 = Q i 2 * Q j 0 := by
  have ha := hg i i
  have hb := hg j j
  have hc := hg i j
  simp only [gram, Matrix.of_apply] at ha hb hc
  have hx : Q i 0 * Q j 1 = Q i 1 * Q j 0 := by
    apply sub_eq_zero.mp
    apply eq_zero_of_pow_eq_zero (n := 2)
    linear_combination Q j 0 ^ 2 * ha + Q i 0 ^ 2 * hb - 2 * Q i 0 * Q j 0 * hc
  refine ⟨hx, ?_⟩
  by_cases h : Q i 0 = 0
  · rw [h, zero_mul] at ha hx ⊢
    have h' : Q i 1 = 0 := by
      apply eq_zero_of_pow_eq_zero (n := 2)
      linear_combination ha
    rw [h', h] at hc
    apply mul_left_cancel₀ (two_ne_zero (α := K))
    linear_combination hc
  apply mul_left_cancel₀ (mul_ne_zero (two_ne_zero (α := K)) h)
  linear_combination Q i 1 * hx + Q j 0 * ha - Q i 0 * hc

theorem Wide.not_scalar (h : Wide Q S) (hs : ∀ i j, S i j = S j i)
    (c : K) (he : S * gram Q = c • (1 : Mat K)) : False := by
  rw [h.singular he, zero_smul] at he
  have hg (i j : Idx) : gram Q i j = 0 := by
    have e := h.rank_one hs he i j
    rw [h.zero_diag hs he i, zero_mul, eq_comm, mul_self_eq_zero] at e
    exact e
  by_cases hx : ∃ i, Q i 0 ≠ 0
  · obtain ⟨i, hi⟩ := hx
    obtain ⟨δ, h₀, h₁, h₂, hy, hn⟩ :=
      h.symmetric_freeze hs (Q 0 0) (Q 1 0) (Q 2 0) (Q i 1)
    have hx (j : Idx) : δ (Q j 0) = 0 := by
      fin_cases j <;> assumption
    have hz : δ (Q i 2) = 0 := by
      have hh := hg i i
      simp only [gram, Matrix.of_apply] at hh
      have ht := congrArg δ hh
      simp only [map_sub, map_add, Derivation.leibniz, smul_eq_mul, deriv_two,
        hx, hy, map_zero] at ht
      apply mul_left_cancel₀ (mul_ne_zero (show (4 : K) ≠ 0 by norm_num) hi)
      linear_combination -ht
    apply hn
    intro j k
    rcases isotropic hg i j with ⟨e, f⟩
    have e' := congrArg δ e
    have f' := congrArg δ f
    simp only [Derivation.leibniz, smul_eq_mul, hx, hy, hz, mul_zero, add_zero] at e' f'
    fin_cases k
    · exact hx j
    · exact (mul_eq_zero.mp e').resolve_left hi
    · exact (mul_eq_zero.mp f').resolve_left hi
  push Not at hx
  obtain ⟨δ,h₀,h₁,h₂,_,hn⟩ := h.symmetric_freeze hs (Q 0 2) (Q 1 2) (Q 2 2) 0
  apply hn
  intro i j
  have hy : Q i 1 = 0 := by simpa [gram, hx] using hg i i
  fin_cases j
  · simp [hx]
  · simp [hy]
  · fin_cases i <;> assumption

end Gromov.CurvedNonlinear.Frontier.Gram
end
