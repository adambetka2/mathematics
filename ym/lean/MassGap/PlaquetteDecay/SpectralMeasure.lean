module

public import Gromov.Quantum.Susceptibility
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.InnerProductSpace.l2Space

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped BigOperators RealInnerProductSpace NNReal ENNReal Topology lp
open Filter MeasureTheory Set Gromov.Quantum

namespace YMMassGap.PlaquetteDecay

abbrev I01 : Type := Set.Icc (0 : ℝ) 1

def moment (ν : Measure I01) (k : ℕ) : ℝ :=
  ∫ x : I01, (x : ℝ) ^ k ∂ν

def rEdge (ν : Measure I01) : ℝ :=
  sSup { r : ℝ | r ∈ Set.Icc (0 : ℝ) 1 ∧ (0 : ℝ≥0∞) < ν { x : I01 | r ≤ (x : ℝ) } }

theorem discreteOS_block (S : DiscreteOSSystem) : Transfer.Block (osTransfer S) (osVac S) where
  unit := osVac_norm S
  fixed := osTransfer_vac S
  symm := osTransfer_symm S
  pos := osTransfer_nonneg S
  upper := osTransfer_le_one S

section BernsteinSpectral

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {T : H →L[ℝ] H} {Ω : H}

private lemma clm_mul_apply (A B : H →L[ℝ] H) (x : H) : (A * B) x = A (B x) := rfl

private lemma clm_one_apply (x : H) : (1 : H →L[ℝ] H) x = x := rfl

private lemma clm_sub_apply (A B : H →L[ℝ] H) (x : H) : (A - B) x = A x - B x := rfl

private lemma clm_smul_apply (c : ℝ) (A : H →L[ℝ] H) (x : H) : (c • A) x = c • (A x) := rfl

private lemma clm_sum_apply {ι : Type*} (s : Finset ι) (f : ι → H →L[ℝ] H) (x : H) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    change (f a) x + (∑ i ∈ t, f i) x = _
    rw [ih]

lemma clm_pow_apply (A : H →L[ℝ] H) (n : ℕ) (x : H) : (A ^ n) x = A^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', clm_mul_apply, ih, Function.iterate_succ_apply']

lemma block_IminusT_symm (B : Transfer.Block T Ω) (x y : H) :
    ⟪((1 : H →L[ℝ] H) - T) x, y⟫ = ⟪x, ((1 : H →L[ℝ] H) - T) y⟫ := by
  rw [clm_sub_apply, clm_sub_apply, clm_one_apply, clm_one_apply, inner_sub_left, inner_sub_right,
    B.symm]

lemma block_IminusT_pos (B : Transfer.Block T Ω) (x : H) :
    0 ≤ ⟪x, ((1 : H →L[ℝ] H) - T) x⟫ := by
  rw [clm_sub_apply, clm_one_apply, inner_sub_right, real_inner_self_eq_norm_sq]
  linarith [B.upper x]

lemma block_commute_T_IminusT (T : H →L[ℝ] H) : Commute T ((1 : H →L[ℝ] H) - T) := by
  rw [commute_iff_eq]
  ext x
  change T (x - T x) = T x - T (T x)
  exact map_sub T x (T x)

private lemma block_pow_symm {A : H →L[ℝ] H} (hA : ∀ x y : H, ⟪A x, y⟫ = ⟪x, A y⟫)
    (n : ℕ) (x y : H) : ⟪(A ^ n) x, y⟫ = ⟪x, (A ^ n) y⟫ := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', clm_mul_apply, hA, ih, ← clm_mul_apply, ← pow_succ, pow_succ', clm_mul_apply]

private lemma block_next_sq (B : Transfer.Block T Ω) (x : H) :
    ‖T x‖ ^ 2 ≤ ⟪x, T x⟫ := by
  have hc := YMMassGap.psdBilin_cauchy_schwarz (fun u v : H => ⟪u, T v⟫)
    (fun _ _ _ => inner_add_left _ _ _) (fun _ _ _ => real_inner_smul_left _ _ _)
    (fun u v => by rw [← B.symm, real_inner_comm]) B.pos x (T x)
  rw [← B.symm x (T x), real_inner_self_eq_norm_sq] at hc
  by_cases hp : 0 < ‖T x‖ ^ 2
  · apply le_of_mul_le_mul_right _ hp
    rw [← sq]
    exact hc.trans (mul_le_mul_of_nonneg_left (B.upper _) (B.pos _))
  · exact (le_of_not_gt hp).trans (B.pos _)

lemma block_T_IminusT_pos (B : Transfer.Block T Ω) (x : H) :
    0 ≤ ⟪x, (T * ((1 : H →L[ℝ] H) - T)) x⟫ := by
  rw [clm_mul_apply, clm_sub_apply, clm_one_apply, map_sub, inner_sub_right, ← B.symm x (T x),
    real_inner_self_eq_norm_sq]
  linarith [block_next_sq B x]

theorem block_cm_nonneg (B : Transfer.Block T Ω) (ψ : H) (n m : ℕ) :
    0 ≤ ⟪ψ, (T ^ n * ((1 : H →L[ℝ] H) - T) ^ m) ψ⟫ := by
  have hcomm : Commute T ((1 : H →L[ℝ] H) - T) := block_commute_T_IminusT T
  have hT_pow_symm : ∀ k x y, ⟪(T ^ k) x, y⟫ = ⟪x, (T ^ k) y⟫ :=
    fun k => block_pow_symm B.symm k
  have hS_pow_symm : ∀ k x y, ⟪(((1 : H →L[ℝ] H) - T) ^ k) x, y⟫ =
      ⟪x, (((1 : H →L[ℝ] H) - T) ^ k) y⟫ :=
    fun k => block_pow_symm (block_IminusT_symm B) k
  set S : H →L[ℝ] H := (1 : H →L[ℝ] H) - T
  rcases Nat.even_or_odd n with ⟨p, rfl⟩ | ⟨p, rfl⟩ <;>
    rcases Nat.even_or_odd m with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · have hrew : T ^ (p + p) * S ^ (q + q) = (T ^ p * S ^ q) * (T ^ p * S ^ q) := by
      rw [pow_add, pow_add]
      calc T ^ p * T ^ p * (S ^ q * S ^ q)
          = T ^ p * (T ^ p * S ^ q) * S ^ q := by noncomm_ring
        _ = T ^ p * (S ^ q * T ^ p) * S ^ q := by rw [(hcomm.pow_left p).pow_right q]
        _ = (T ^ p * S ^ q) * (T ^ p * S ^ q) := by noncomm_ring
    rw [hrew, clm_mul_apply, clm_mul_apply, ← hT_pow_symm p, ← hS_pow_symm q]
    have hback : (S ^ q) ((T ^ p) ψ) = (T ^ p * S ^ q) ψ := by
      rw [← clm_mul_apply, (hcomm.pow_left p).pow_right q]
    rw [hback, real_inner_self_eq_norm_sq]
    exact sq_nonneg _
  · have hrew : T ^ (p + p) * S ^ (2 * q + 1) = (T ^ p * S ^ q) * (S * (T ^ p * S ^ q)) := by
      have hm : 2 * q + 1 = q + (1 + q) := by omega
      rw [pow_add, hm, pow_add, pow_add, pow_one]
      calc T ^ p * T ^ p * (S ^ q * (S * S ^ q))
          = T ^ p * (T ^ p * S ^ q) * (S * S ^ q) := by noncomm_ring
        _ = T ^ p * (S ^ q * T ^ p) * (S * S ^ q) := by rw [(hcomm.pow_left p).pow_right q]
        _ = T ^ p * S ^ q * ((T ^ p * S) * S ^ q) := by noncomm_ring
        _ = T ^ p * S ^ q * ((S * T ^ p) * S ^ q) := by rw [hcomm.pow_left p]
        _ = (T ^ p * S ^ q) * (S * (T ^ p * S ^ q)) := by noncomm_ring
    rw [hrew, clm_mul_apply, clm_mul_apply, ← hT_pow_symm p, ← hS_pow_symm q]
    have hback : (S ^ q) ((T ^ p) ψ) = (T ^ p * S ^ q) ψ := by
      rw [← clm_mul_apply, (hcomm.pow_left p).pow_right q]
    rw [hback, clm_mul_apply]
    exact block_IminusT_pos B _
  · have hrew : T ^ (2 * p + 1) * S ^ (q + q) = (T ^ p * S ^ q) * (T * (T ^ p * S ^ q)) := by
      have hn : 2 * p + 1 = p + (1 + p) := by omega
      rw [hn, pow_add, pow_add, pow_one, pow_add]
      calc T ^ p * (T * T ^ p) * (S ^ q * S ^ q)
          = T ^ p * (T * (T ^ p * S ^ q)) * S ^ q := by noncomm_ring
        _ = T ^ p * (T * (S ^ q * T ^ p)) * S ^ q := by rw [(hcomm.pow_left p).pow_right q]
        _ = T ^ p * ((T * S ^ q) * T ^ p) * S ^ q := by noncomm_ring
        _ = T ^ p * ((S ^ q * T) * T ^ p) * S ^ q := by rw [hcomm.pow_right q]
        _ = (T ^ p * S ^ q) * (T * (T ^ p * S ^ q)) := by noncomm_ring
    rw [hrew, clm_mul_apply, clm_mul_apply, ← hT_pow_symm p, ← hS_pow_symm q]
    have hback : (S ^ q) ((T ^ p) ψ) = (T ^ p * S ^ q) ψ := by
      rw [← clm_mul_apply, (hcomm.pow_left p).pow_right q]
    rw [hback, clm_mul_apply]
    exact B.pos _
  · have hrew : T ^ (2 * p + 1) * S ^ (2 * q + 1) =
        (T ^ p * S ^ q) * ((T * S) * (T ^ p * S ^ q)) := by
      have hn : 2 * p + 1 = p + (1 + p) := by omega
      have hm : 2 * q + 1 = q + (1 + q) := by omega
      rw [hn, hm, pow_add, pow_add, pow_one, pow_add, pow_add, pow_one]
      calc T ^ p * (T * T ^ p) * (S ^ q * (S * S ^ q))
          = T ^ p * (T * (T ^ p * S ^ q)) * (S * S ^ q) := by noncomm_ring
        _ = T ^ p * (T * (S ^ q * T ^ p)) * (S * S ^ q) := by rw [(hcomm.pow_left p).pow_right q]
        _ = T ^ p * ((T * S ^ q) * T ^ p) * (S * S ^ q) := by noncomm_ring
        _ = T ^ p * ((S ^ q * T) * T ^ p) * (S * S ^ q) := by rw [hcomm.pow_right q]
        _ = (T ^ p * S ^ q) * (T * (T ^ p * S) * S ^ q) := by noncomm_ring
        _ = (T ^ p * S ^ q) * (T * (S * T ^ p) * S ^ q) := by rw [hcomm.pow_left p]
        _ = (T ^ p * S ^ q) * ((T * S) * (T ^ p * S ^ q)) := by noncomm_ring
    rw [hrew, clm_mul_apply, clm_mul_apply, ← hT_pow_symm p, ← hS_pow_symm q]
    have hback : (S ^ q) ((T ^ p) ψ) = (T ^ p * S ^ q) ψ := by
      rw [← clm_mul_apply, (hcomm.pow_left p).pow_right q]
    rw [hback, clm_mul_apply]
    exact block_T_IminusT_pos B _

def bernsteinWeight (T : H →L[ℝ] H) (ψ : H) (N j : ℕ) : ℝ :=
  (N.choose j : ℝ) * ⟪ψ, (T ^ j * ((1 : H →L[ℝ] H) - T) ^ (N - j)) ψ⟫

lemma bernsteinWeight_nonneg (B : Transfer.Block T Ω) (ψ : H) (N j : ℕ) :
    0 ≤ bernsteinWeight T ψ N j :=
  mul_nonneg (Nat.cast_nonneg _) (block_cm_nonneg B ψ j (N - j))

private lemma sum_bernstein_op (T : H →L[ℝ] H) (M : ℕ) :
    ∑ j ∈ Finset.range (M + 1),
      (M.choose j : ℝ) • (T ^ j * ((1 : H →L[ℝ] H) - T) ^ (M - j)) = (1 : H →L[ℝ] H) := by
  have h := (block_commute_T_IminusT T).add_pow M
  rw [add_sub_cancel, one_pow] at h
  conv_rhs => rw [h]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Nat.cast_smul_eq_nsmul ℝ, nsmul_eq_mul']

lemma sum_bernsteinWeight (T : H →L[ℝ] H) (ψ : H) (N : ℕ) :
    ∑ j ∈ Finset.range (N + 1), bernsteinWeight T ψ N j = ‖ψ‖ ^ 2 := by
  have hpow := sum_bernstein_op T N
  have happ : (∑ j ∈ Finset.range (N + 1),
      (N.choose j : ℝ) • (T ^ j * ((1 : H →L[ℝ] H) - T) ^ (N - j))) ψ = ψ := by
    rw [hpow, clm_one_apply]
  have hinner : ⟪ψ, (∑ j ∈ Finset.range (N + 1),
      (N.choose j : ℝ) • (T ^ j * ((1 : H →L[ℝ] H) - T) ^ (N - j))) ψ⟫ = ‖ψ‖ ^ 2 := by
    rw [happ, real_inner_self_eq_norm_sq]
  rw [← hinner, clm_sum_apply, inner_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [bernsteinWeight, clm_smul_apply, real_inner_smul_right]

private lemma descFactorial_mul_choose_eq (N j k : ℕ) (hj : j ≤ N) (hkj : k ≤ j) :
    j.descFactorial k * N.choose j = N.descFactorial k * (N - k).choose (j - k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hih := ih (by omega)
    have hstep : (j - k) * (N - k).choose (j - k) = (N - k) * (N - (k + 1)).choose (j - (k + 1)) := by
      have h := Nat.add_one_mul_choose_eq (N - (k + 1)) (j - (k + 1))
      have h1 : N - (k + 1) + 1 = N - k := by omega
      have h2 : j - (k + 1) + 1 = j - k := by omega
      rw [h1, h2] at h
      linarith
    calc j.descFactorial (k + 1) * N.choose j
        = (j - k) * (j.descFactorial k * N.choose j) := by rw [Nat.descFactorial_succ]; ring
      _ = (j - k) * (N.descFactorial k * (N - k).choose (j - k)) := by rw [hih]
      _ = N.descFactorial k * ((j - k) * (N - k).choose (j - k)) := by ring
      _ = N.descFactorial k * ((N - k) * (N - (k + 1)).choose (j - (k + 1))) := by rw [hstep]
      _ = N.descFactorial (k + 1) * (N - (k + 1)).choose (j - (k + 1)) := by
            rw [Nat.descFactorial_succ]; ring

lemma sum_descFactorial_bernsteinWeight (T : H →L[ℝ] H) (ψ : H) {N k : ℕ} (hk : k ≤ N) :
    ∑ j ∈ Finset.range (N + 1), (j.descFactorial k : ℝ) * bernsteinWeight T ψ N j =
      (N.descFactorial k : ℝ) * ⟪ψ, T^[k] ψ⟫ := by
  have hident : ∀ j ≤ N,
      (j.descFactorial k : ℝ) * (N.choose j : ℝ) =
        if k ≤ j then (N.descFactorial k : ℝ) * ((N - k).choose (j - k) : ℝ) else 0 := by
    intro j hj
    by_cases hkj : k ≤ j
    · simp only [hkj, ↓reduceIte]
      exact_mod_cast descFactorial_mul_choose_eq N j k hj hkj
    · simp only [hkj, ↓reduceIte]
      have h0 : j.descFactorial k = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
      simp [h0]
  have hsum1 : ∑ j ∈ Finset.range (N + 1), (j.descFactorial k : ℝ) * bernsteinWeight T ψ N j =
      ∑ j ∈ Finset.range (N + 1),
        if k ≤ j then (N.descFactorial k : ℝ) * ((N - k).choose (j - k) : ℝ) *
          ⟪ψ, (T ^ j * ((1 : H →L[ℝ] H) - T) ^ (N - j)) ψ⟫ else 0 := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjle : j ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    unfold bernsteinWeight
    rw [← mul_assoc, hident j hjle]
    split_ifs <;> ring
  rw [hsum1, ← Finset.sum_filter]
  have hbij : ∑ j ∈ (Finset.range (N + 1)).filter (fun j => k ≤ j),
        (N.descFactorial k : ℝ) * ((N - k).choose (j - k) : ℝ) *
          ⟪ψ, (T ^ j * ((1 : H →L[ℝ] H) - T) ^ (N - j)) ψ⟫ =
      ∑ m ∈ Finset.range (N - k + 1),
        (N.descFactorial k : ℝ) * ((N - k).choose m : ℝ) *
          ⟪ψ, (T ^ (m + k) * ((1 : H →L[ℝ] H) - T) ^ ((N - k) - m)) ψ⟫ := by
    refine Finset.sum_bij (fun j _ => j - k) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
      omega
    · intro j₁ hj₁ j₂ hj₂ h
      simp only [Finset.mem_filter, Finset.mem_range] at hj₁ hj₂
      omega
    · intro m hm
      simp only [Finset.mem_range] at hm
      refine ⟨m + k, ?_, by omega⟩
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj
      have h1 : j - k + k = j := by omega
      have h2 : N - k - (j - k) = N - j := by omega
      rw [h1, h2]
  rw [hbij]
  have hpow := sum_bernstein_op T (N - k)
  have hfact : ∀ m ≤ N - k,
      T ^ (m + k) * ((1 : H →L[ℝ] H) - T) ^ ((N - k) - m) =
        (T ^ m * ((1 : H →L[ℝ] H) - T) ^ ((N - k) - m)) * T ^ k := by
    intro m _
    rw [pow_add, mul_assoc, ((block_commute_T_IminusT T).pow_left k).pow_right (N - k - m),
      ← mul_assoc]
  have hsum2 : ∑ m ∈ Finset.range (N - k + 1),
        (N.descFactorial k : ℝ) * ((N - k).choose m : ℝ) *
          ⟪ψ, (T ^ (m + k) * ((1 : H →L[ℝ] H) - T) ^ ((N - k) - m)) ψ⟫ =
      (N.descFactorial k : ℝ) *
        ⟪ψ, (∑ m ∈ Finset.range (N - k + 1),
          ((N - k).choose m : ℝ) • (T ^ m * ((1 : H →L[ℝ] H) - T) ^ ((N - k) - m))) ((T ^ k) ψ)⟫ := by
    rw [clm_sum_apply, inner_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hmle : m ≤ N - k := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
    rw [clm_smul_apply, real_inner_smul_right, ← clm_mul_apply, hfact m hmle]
    ring
  rw [hsum2, hpow, clm_one_apply, clm_pow_apply]

private lemma abs_pow_div_sub_descFactorial_div (N j k : ℕ) (hN : 0 < N) (hj : j ≤ N) :
    |((j : ℝ) / N) ^ k - (j.descFactorial k : ℝ) / (N : ℝ) ^ k| ≤
      (k : ℝ) ^ 2 / (N : ℝ) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hjle : (j : ℝ) / N ≤ 1 := (div_le_one hNpos).mpr (Nat.cast_le.mpr hj)
  have hdesc_le : ∀ m : ℕ, (j.descFactorial m : ℝ) / (N : ℝ) ^ m ≤ 1 := fun m => by
    have h1 : j.descFactorial m ≤ j ^ m := Nat.descFactorial_le_pow j m
    have h2 : j ^ m ≤ N ^ m := Nat.pow_le_pow_left hj m
    rw [div_le_one (pow_pos hNpos m)]
    exact_mod_cast h1.trans h2
  have hdesc_nn : ∀ m : ℕ, 0 ≤ (j.descFactorial m : ℝ) / (N : ℝ) ^ m := fun m => by positivity
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : (j.descFactorial (k + 1) : ℝ) / (N : ℝ) ^ (k + 1) =
        ((j.descFactorial k : ℝ) / (N : ℝ) ^ k) * (((j - k : ℕ) : ℝ) / N) := by
      rw [Nat.descFactorial_succ, pow_succ, Nat.cast_mul]
      ring
    rw [pow_succ, hstep]
    have hsplit : ((j : ℝ) / N) ^ k * ((j : ℝ) / N) -
        ((j.descFactorial k : ℝ) / (N : ℝ) ^ k) * (((j - k : ℕ) : ℝ) / N) =
        (((j : ℝ) / N) ^ k - (j.descFactorial k : ℝ) / (N : ℝ) ^ k) * ((j : ℝ) / N) +
        ((j.descFactorial k : ℝ) / (N : ℝ) ^ k) * (((j : ℝ) / N) - ((j - k : ℕ) : ℝ) / N) := by
      ring
    rw [hsplit]
    have hdiff_jk : |((j : ℝ) / N) - ((j - k : ℕ) : ℝ) / N| ≤ (k : ℝ) / N := by
      rw [← sub_div, abs_div, abs_of_pos hNpos]
      apply div_le_div_of_nonneg_right _ hNpos.le
      by_cases hkj : k ≤ j
      · rw [Nat.cast_sub hkj, sub_sub_cancel, abs_of_nonneg (Nat.cast_nonneg k)]
      · have h0 : j - k = 0 := Nat.sub_eq_zero_of_le (le_of_not_ge hkj)
        rw [h0, Nat.cast_zero, sub_zero, abs_of_nonneg (Nat.cast_nonneg j)]
        exact Nat.cast_le.mpr (by omega)
    have ht1 : |(((j : ℝ) / N) ^ k - (j.descFactorial k : ℝ) / (N : ℝ) ^ k) * ((j : ℝ) / N)| ≤
        (k : ℝ) ^ 2 / N := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (j : ℝ) / N)]
      calc _ ≤ ((k : ℝ) ^ 2 / N) * 1 :=
            mul_le_mul ih hjle (by positivity) (by positivity)
        _ = (k : ℝ) ^ 2 / N := mul_one _
    have ht2 : |((j.descFactorial k : ℝ) / (N : ℝ) ^ k) *
        (((j : ℝ) / N) - ((j - k : ℕ) : ℝ) / N)| ≤ (k : ℝ) / N := by
      rw [abs_mul, abs_of_nonneg (hdesc_nn k)]
      calc _ ≤ 1 * ((k : ℝ) / N) :=
            mul_le_mul (hdesc_le k) hdiff_jk (abs_nonneg _) zero_le_one
        _ = (k : ℝ) / N := one_mul _
    calc _ ≤ _ := abs_add_le _ _
      _ ≤ (k : ℝ) ^ 2 / N + (k : ℝ) / N := add_le_add ht1 ht2
      _ ≤ ((k + 1 : ℕ) : ℝ) ^ 2 / N := by
        rw [← add_div]
        apply div_le_div_of_nonneg_right _ hNpos.le
        push_cast
        nlinarith [Nat.cast_nonneg (α := ℝ) k]

def gridPoint (N j : ℕ) (hN : 0 < N) (hj : j ≤ N) : I01 :=
  ⟨(j : ℝ) / N, by positivity, (div_le_one (Nat.cast_pos.mpr hN)).mpr (Nat.cast_le.mpr hj)⟩

private lemma measure_finset_sum_univ {α : Type*} [MeasurableSpace α] {ι : Type*}
    (s : Finset ι) (μ : ι → Measure α) :
    (∑ i ∈ s, μ i) Set.univ = ∑ i ∈ s, μ i Set.univ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

private lemma integrable_finset_sum_measure {α : Type*} [MeasurableSpace α] {ι : Type*}
    (s : Finset ι) (μ : ι → Measure α) {f : α → ℝ}
    (hf : ∀ i ∈ s, Integrable f (μ i)) :
    Integrable f (∑ i ∈ s, μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add_measure
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_measure' {α : Type*} [MeasurableSpace α] {ι : Type*}
    (s : Finset ι) (μ : ι → Measure α) {f : α → ℝ}
    (hf : ∀ i ∈ s, Integrable f (μ i)) :
    ∫ x, f x ∂(∑ i ∈ s, μ i) = ∑ i ∈ s, ∫ x, f x ∂(μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      integral_add_measure (hf a (Finset.mem_insert_self a t))
        (integrable_finset_sum_measure t μ fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

def bernsteinProbMeasure (B : Transfer.Block T Ω) {ψ : H} (hψ : ψ ≠ 0) (N : ℕ) :
    ProbabilityMeasure I01 :=
  let M := N + 1
  have hM : 0 < M := Nat.succ_pos N
  let μ : Measure I01 :=
    ∑ j ∈ (Finset.range (M + 1)).attach,
      ENNReal.ofReal (bernsteinWeight T ψ M j.1 / ‖ψ‖ ^ 2) •
        Measure.dirac (gridPoint M j.1 hM (Nat.le_of_lt_succ (Finset.mem_range.mp j.2)))
  ⟨μ, ⟨by
    have hnorm : 0 < ‖ψ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hψ)
    dsimp only [μ]
    rw [measure_finset_sum_univ]
    have hterm : ∀ j ∈ (Finset.range (M + 1)).attach,
        (ENNReal.ofReal (bernsteinWeight T ψ M j.1 / ‖ψ‖ ^ 2) •
          Measure.dirac (gridPoint M j.1 hM (Nat.le_of_lt_succ (Finset.mem_range.mp j.2))))
            Set.univ =
          ENNReal.ofReal (bernsteinWeight T ψ M j.1 / ‖ψ‖ ^ 2) := fun j _ => by
      simp [Measure.dirac_apply' _ MeasurableSet.univ]
    rw [Finset.sum_congr rfl hterm, ← ENNReal.ofReal_sum_of_nonneg (fun j _ =>
      div_nonneg (bernsteinWeight_nonneg B ψ M j.1) hnorm.le)]
    have hsum : ∑ j ∈ (Finset.range (M + 1)).attach, bernsteinWeight T ψ M j.1 / ‖ψ‖ ^ 2 = 1 := by
      rw [Finset.sum_attach (Finset.range (M + 1)) (fun j => bernsteinWeight T ψ M j / ‖ψ‖ ^ 2),
        ← Finset.sum_div, sum_bernsteinWeight, div_self hnorm.ne']
    rw [hsum, ENNReal.ofReal_one]⟩⟩

lemma integral_bernsteinProbMeasure (B : Transfer.Block T Ω) {ψ : H} (hψ : ψ ≠ 0) (N : ℕ)
    (f : I01 → ℝ) :
    ∫ x : I01, f x ∂(bernsteinProbMeasure B hψ N : Measure I01) =
      (∑ j ∈ (Finset.range (N + 2)).attach,
        (bernsteinWeight T ψ (N + 1) j.1 / ‖ψ‖ ^ 2) *
          f (gridPoint (N + 1) j.1 (Nat.succ_pos N)
            (Nat.le_of_lt_succ (Finset.mem_range.mp j.2)))) := by
  have hnorm : 0 < ‖ψ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hψ)
  change ∫ x : I01, f x ∂(∑ j ∈ (Finset.range (N + 2)).attach,
    ENNReal.ofReal (bernsteinWeight T ψ (N + 1) j.1 / ‖ψ‖ ^ 2) •
      Measure.dirac (gridPoint (N + 1) j.1 (Nat.succ_pos N)
        (Nat.le_of_lt_succ (Finset.mem_range.mp j.2)))) = _
  have hint : ∀ j ∈ (Finset.range (N + 2)).attach,
      Integrable f (ENNReal.ofReal (bernsteinWeight T ψ (N + 1) j.1 / ‖ψ‖ ^ 2) •
        Measure.dirac (gridPoint (N + 1) j.1 (Nat.succ_pos N)
          (Nat.le_of_lt_succ (Finset.mem_range.mp j.2)))) := fun j _ =>
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [integral_finset_sum_measure' _ _ hint]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal
    (div_nonneg (bernsteinWeight_nonneg B ψ (N + 1) j.1) hnorm.le), smul_eq_mul]

lemma tendsto_moment_bernsteinProbMeasure (B : Transfer.Block T Ω) {ψ : H} (hψ : ψ ≠ 0) (k : ℕ) :
    Tendsto (fun N : ℕ => ∫ x : I01, (x : ℝ) ^ k ∂(bernsteinProbMeasure B hψ N : Measure I01))
      atTop (𝓝 (⟪ψ, T^[k] ψ⟫ / ‖ψ‖ ^ 2)) := by
  have hnorm : 0 < ‖ψ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hψ)
  simp_rw [integral_bernsteinProbMeasure B hψ _ (fun x : I01 => (x : ℝ) ^ k)]
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * (k : ℝ) ^ 2 / ε)
  refine ⟨max N₀ k, fun N hN => ?_⟩
  have hkM : k ≤ N + 1 := by omega
  have hMpos : 0 < N + 1 := Nat.succ_pos N
  have hMreal : (0 : ℝ) < (N + 1 : ℕ) := Nat.cast_pos.mpr hMpos
  have hsum_eq : ∑ j ∈ (Finset.range (N + 2)).attach,
        (bernsteinWeight T ψ (N + 1) j.1 / ‖ψ‖ ^ 2) *
          ((gridPoint (N + 1) j.1 hMpos (Nat.le_of_lt_succ (Finset.mem_range.mp j.2)) : ℝ) ^ k) =
      (∑ j ∈ Finset.range (N + 2),
        bernsteinWeight T ψ (N + 1) j * (((j : ℝ) / ((N + 1 : ℕ) : ℝ)) ^ k)) / ‖ψ‖ ^ 2 := by
    simp only [gridPoint]
    rw [Finset.sum_attach (Finset.range (N + 2))
      (fun j => (bernsteinWeight T ψ (N + 1) j / ‖ψ‖ ^ 2) * (((j : ℝ) / ((N + 1 : ℕ) : ℝ)) ^ k)),
      Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => div_mul_eq_mul_div _ _ _
  rw [Real.dist_eq, hsum_eq, ← sub_div, abs_div, abs_of_pos hnorm]
  have hdesc := sum_descFactorial_bernsteinWeight T ψ hkM
  have hsplit : (∑ j ∈ Finset.range (N + 2),
      bernsteinWeight T ψ (N + 1) j * (((j : ℝ) / ((N + 1 : ℕ) : ℝ)) ^ k)) - ⟪ψ, T^[k] ψ⟫ =
      (∑ j ∈ Finset.range (N + 2),
        bernsteinWeight T ψ (N + 1) j *
          ((((j : ℝ) / ((N + 1 : ℕ) : ℝ)) ^ k) - (j.descFactorial k : ℝ) / ((N + 1 : ℕ) : ℝ) ^ k)) +
      (((N + 1).descFactorial k : ℝ) / ((N + 1 : ℕ) : ℝ) ^ k - 1) * ⟪ψ, T^[k] ψ⟫ := by
    have hmul : ∑ j ∈ Finset.range (N + 2),
        bernsteinWeight T ψ (N + 1) j * ((j.descFactorial k : ℝ) / ((N + 1 : ℕ) : ℝ) ^ k) =
        (((N + 1).descFactorial k : ℝ) / ((N + 1 : ℕ) : ℝ) ^ k) * ⟪ψ, T^[k] ψ⟫ := by
      have h' : ∑ j ∈ Finset.range (N + 2),
          bernsteinWeight T ψ (N + 1) j * ((j.descFactorial k : ℝ) / ((N + 1 : ℕ) : ℝ) ^ k) =
          (∑ j ∈ Finset.range (N + 2), (j.descFactorial k : ℝ) * bernsteinWeight T ψ (N + 1) j) /
            ((N + 1 : ℕ) : ℝ) ^ k := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [h', hdesc, mul_div_right_comm]
    simp_rw [mul_sub, Finset.sum_sub_distrib, hmul]
    ring
  rw [hsplit]
  have hterm1 : |∑ j ∈ Finset.range (N + 2),
      bernsteinWeight T ψ (N + 1) j *
        ((((j : ℝ) / ((N + 1 : ℕ) : ℝ)) ^ k) - (j.descFactorial k : ℝ) / ((N + 1 : ℕ) : ℝ) ^ k)| ≤
      ((k : ℝ) ^ 2 / ((N + 1 : ℕ) : ℝ)) * ‖ψ‖ ^ 2 := by
    calc _ ≤ ∑ j ∈ Finset.range (N + 2),
          |bernsteinWeight T ψ (N + 1) j *
            ((((j : ℝ) / ((N + 1 : ℕ) : ℝ)) ^ k) - (j.descFactorial k : ℝ) / ((N + 1 : ℕ) : ℝ) ^ k)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range (N + 2),
          bernsteinWeight T ψ (N + 1) j * ((k : ℝ) ^ 2 / ((N + 1 : ℕ) : ℝ)) := by
          refine Finset.sum_le_sum fun j hj => ?_
          rw [abs_mul, abs_of_nonneg (bernsteinWeight_nonneg B ψ (N + 1) j)]
          exact mul_le_mul_of_nonneg_left
            (abs_pow_div_sub_descFactorial_div (N + 1) j k hMpos
              (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
            (bernsteinWeight_nonneg B ψ (N + 1) j)
      _ = ((k : ℝ) ^ 2 / ((N + 1 : ℕ) : ℝ)) * ‖ψ‖ ^ 2 := by
          rw [← Finset.sum_mul, sum_bernsteinWeight, mul_comm]
  have hterm2 : |(((N + 1).descFactorial k : ℝ) / ((N + 1 : ℕ) : ℝ) ^ k - 1) * ⟪ψ, T^[k] ψ⟫| ≤
      ((k : ℝ) ^ 2 / ((N + 1 : ℕ) : ℝ)) * ‖ψ‖ ^ 2 := by
    rw [abs_mul]
    have hcoeff := abs_pow_div_sub_descFactorial_div (N + 1) (N + 1) k hMpos le_rfl
    rw [div_self hMreal.ne', one_pow, abs_sub_comm] at hcoeff
    have hmom_nn : 0 ≤ ⟪ψ, T^[k] ψ⟫ := Susceptibility.nonneg B ψ k
    have hmom_le : ⟪ψ, T^[k] ψ⟫ ≤ ‖ψ‖ ^ 2 := by
      have hdec := Susceptibility.decreasing B ψ (Nat.zero_le k)
      simpa only [Function.iterate_zero_apply, real_inner_self_eq_norm_sq] using hdec
    rw [abs_of_nonneg hmom_nn]
    exact mul_le_mul hcoeff hmom_le hmom_nn (by positivity)
  have hnum : |(∑ j ∈ Finset.range (N + 2),
        bernsteinWeight T ψ (N + 1) j *
          ((((j : ℝ) / ((N + 1 : ℕ) : ℝ)) ^ k) - (j.descFactorial k : ℝ) / ((N + 1 : ℕ) : ℝ) ^ k)) +
        (((N + 1).descFactorial k : ℝ) / ((N + 1 : ℕ) : ℝ) ^ k - 1) * ⟪ψ, T^[k] ψ⟫| ≤
      (2 * (k : ℝ) ^ 2 / ((N + 1 : ℕ) : ℝ)) * ‖ψ‖ ^ 2 := by
    calc _ ≤ _ := abs_add_le _ _
      _ ≤ ((k : ℝ) ^ 2 / ((N + 1 : ℕ) : ℝ)) * ‖ψ‖ ^ 2 +
          ((k : ℝ) ^ 2 / ((N + 1 : ℕ) : ℝ)) * ‖ψ‖ ^ 2 := add_le_add hterm1 hterm2
      _ = (2 * (k : ℝ) ^ 2 / ((N + 1 : ℕ) : ℝ)) * ‖ψ‖ ^ 2 := by ring
  have hdiv : (2 * (k : ℝ) ^ 2 / ((N + 1 : ℕ) : ℝ)) * ‖ψ‖ ^ 2 / ‖ψ‖ ^ 2 =
      2 * (k : ℝ) ^ 2 / ((N + 1 : ℕ) : ℝ) := mul_div_cancel_right₀ _ hnorm.ne'
  calc _ ≤ (2 * (k : ℝ) ^ 2 / ((N + 1 : ℕ) : ℝ)) * ‖ψ‖ ^ 2 / ‖ψ‖ ^ 2 :=
        div_le_div_of_nonneg_right hnum hnorm.le
    _ = 2 * (k : ℝ) ^ 2 / ((N + 1 : ℕ) : ℝ) := hdiv
    _ < ε := by
      rw [div_lt_iff₀ hMreal]
      have hNge : (N₀ : ℝ) < ((N + 1 : ℕ) : ℝ) := by
        exact_mod_cast (show N₀ < N + 1 by omega)
      have h1 : 2 * (k : ℝ) ^ 2 < ε * (N₀ : ℝ) := by
        have := (div_lt_iff₀ hε).mp hN₀
        linarith
      nlinarith

theorem exists_spectralMeasure (B : Transfer.Block T Ω) (ψ : H) :
    ∃ ν : Measure I01, IsFiniteMeasure ν ∧ ν Set.univ = ENNReal.ofReal (‖ψ‖ ^ 2) ∧
      ∀ k : ℕ, moment ν k = ⟪ψ, T^[k] ψ⟫ := by
  by_cases hψ : ψ = 0
  · subst hψ
    refine ⟨0, inferInstance, by simp, fun k => ?_⟩
    unfold moment
    have h0 : T^[k] (0 : H) = 0 := by
      induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', ih, map_zero]
    simp [h0]
  · have hnorm : 0 < ‖ψ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hψ)
    let Pseq : ℕ → ProbabilityMeasure I01 := fun N => bernsteinProbMeasure B hψ N
    obtain ⟨P, _, hP⟩ := isCompact_univ.exists_mapClusterPt (f := atTop) (u := Pseq)
      (Filter.tendsto_principal.mpr (Filter.Eventually.of_forall fun _ => Set.mem_univ _))
    let ν : Measure I01 := ENNReal.ofReal (‖ψ‖ ^ 2) • (P : Measure I01)
    have : IsFiniteMeasure ν := by
      refine ⟨?_⟩
      simp only [ν, smul_apply, measure_univ, smul_eq_mul, mul_one]
      exact ENNReal.ofReal_lt_top
    refine ⟨ν, inferInstance, ?_, fun k => ?_⟩
    · simp only [ν, smul_apply, measure_univ, smul_eq_mul, mul_one]
    · let f : BoundedContinuousFunction I01 ℝ :=
        BoundedContinuousFunction.mkOfCompact
          ⟨fun x : I01 => (x : ℝ) ^ k, continuous_subtypeVal.pow k⟩
      have hcont : Continuous (fun Q : ProbabilityMeasure I01 => ∫ x : I01, f x ∂(Q : Measure I01)) :=
        ProbabilityMeasure.continuous_integral f
      have hcl : ClusterPt (∫ x : I01, f x ∂(P : Measure I01))
          (Filter.map (fun N => ∫ x : I01, f x ∂(Pseq N : Measure I01)) atTop) := by
        change ClusterPt _
          (Filter.map ((fun Q : ProbabilityMeasure I01 => ∫ x : I01, f x ∂(Q : Measure I01)) ∘ Pseq) atTop)
        rw [← Filter.map_map]
        exact hP.map hcont.continuousAt tendsto_map
      have hlim : Tendsto (fun N => ∫ x : I01, f x ∂(Pseq N : Measure I01))
          atTop (𝓝 (⟪ψ, T^[k] ψ⟫ / ‖ψ‖ ^ 2)) :=
        tendsto_moment_bernsteinProbMeasure B hψ k
      have hne : (𝓝 (∫ x : I01, f x ∂(P : Measure I01)) ⊓ 𝓝 (⟪ψ, T^[k] ψ⟫ / ‖ψ‖ ^ 2)).NeBot :=
        hcl.mono hlim
      have heq : ∫ x : I01, (x : ℝ) ^ k ∂(P : Measure I01) = ⟪ψ, T^[k] ψ⟫ / ‖ψ‖ ^ 2 :=
        eq_of_nhds_neBot hne
      unfold moment
      rw [integral_smul_measure, ENNReal.toReal_ofReal hnorm.le, smul_eq_mul, heq,
        mul_div_cancel₀ _ hnorm.ne']

theorem spectralMeasure_unique {ν₁ ν₂ : Measure I01} [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂]
    (hmom : ∀ k : ℕ, moment ν₁ k = moment ν₂ k) : ν₁ = ν₂ := by
  have hpoly : ∀ (p : Polynomial ℝ),
      ∫ x : I01, p.eval (x : ℝ) ∂ν₁ = ∫ x : I01, p.eval (x : ℝ) ∂ν₂ := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q ihp ihq =>
      have hp1 : Integrable (fun x : I01 => p.eval (x : ℝ)) ν₁ :=
        (p.continuous.comp continuous_subtypeVal).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hq1 : Integrable (fun x : I01 => q.eval (x : ℝ)) ν₁ :=
        (q.continuous.comp continuous_subtypeVal).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hp2 : Integrable (fun x : I01 => p.eval (x : ℝ)) ν₂ :=
        (p.continuous.comp continuous_subtypeVal).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hq2 : Integrable (fun x : I01 => q.eval (x : ℝ)) ν₂ :=
        (q.continuous.comp continuous_subtypeVal).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      simp only [Polynomial.eval_add]
      rw [integral_add hp1 hq1, integral_add hp2 hq2, ihp, ihq]
    | monomial n a =>
      simp only [Polynomial.eval_monomial]
      rw [integral_const_mul, integral_const_mul]
      exact congrArg (a * ·) (hmom n)
  have hcont : ∀ (f : BoundedContinuousFunction I01 ℝ),
      ∫ x : I01, f x ∂ν₁ = ∫ x : I01, f x ∂ν₂ := by
    intro f
    let g : C(unitInterval, ℝ) := ⟨fun x => f x, f.continuous⟩
    have happrox := bernsteinApproximation_uniform g
    have hbern_eq : ∀ n : ℕ,
        ∫ x : I01, (bernsteinApproximation n g) x ∂ν₁ =
          ∫ x : I01, (bernsteinApproximation n g) x ∂ν₂ := by
      intro n
      let P : Polynomial ℝ :=
        ∑ k : Fin (n + 1), Polynomial.C (g (bernstein.z k)) * bernsteinPolynomial ℝ n k
      have hP_eval : ∀ x : I01, (bernsteinApproximation n g) x = P.eval (x : ℝ) := by
        intro x
        rw [bernsteinApproximation.apply]
        dsimp only [P]
        rw [show Polynomial.eval (x : ℝ) _ =
          Polynomial.evalRingHom (x : ℝ) (∑ k : Fin (n + 1),
            Polynomial.C (g (bernstein.z k)) * bernsteinPolynomial ℝ n k) from rfl, map_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        change bernstein n k x • g (bernstein.z k) =
          Polynomial.eval (x : ℝ) (Polynomial.C (g (bernstein.z k)) * bernsteinPolynomial ℝ n k)
        rw [Polynomial.eval_mul, Polynomial.eval_C, smul_eq_mul, bernstein_apply, mul_comm]
        congr 1
        simp [bernsteinPolynomial, mul_comm]
      simp_rw [hP_eval]
      exact hpoly P
    have htend : ∀ (ν : Measure I01) [IsFiniteMeasure ν],
        Tendsto (fun n => ∫ x : I01, (bernsteinApproximation n g) x ∂ν)
          atTop (𝓝 (∫ x : I01, f x ∂ν)) := by
      intro ν _
      rw [Metric.tendsto_atTop] at happrox ⊢
      intro ε hε
      let M : ℝ := (ν Set.univ).toReal + 1
      have hM : 0 < M := by positivity
      obtain ⟨N, hN⟩ := happrox (ε / M) (div_pos hε hM)
      refine ⟨N, fun n hn => ?_⟩
      have hpt : ∀ x : I01, |(bernsteinApproximation n g) x - f x| ≤ ε / M := fun x => by
        have hdist := (ContinuousMap.dist_lt_iff (div_pos hε hM)).mp (hN n hn) x
        rw [Real.dist_eq] at hdist
        exact hdist.le
      have hint1 : Integrable (fun x : I01 => (bernsteinApproximation n g) x) ν :=
        (bernsteinApproximation n g).continuous.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hint2 : Integrable (fun x : I01 => f x) ν :=
        f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      rw [Real.dist_eq, ← integral_sub hint1 hint2]
      calc |∫ x : I01, ((bernsteinApproximation n g) x - f x) ∂ν|
          ≤ ∫ x : I01, |(bernsteinApproximation n g) x - f x| ∂ν := abs_integral_le_integral_abs
        _ ≤ ∫ _x : I01, (ε / M) ∂ν :=
            integral_mono (hint1.sub hint2).abs (integrable_const _) hpt
        _ = (ν Set.univ).toReal * (ε / M) := by simp [integral_const, measureReal_def]
        _ < M * (ε / M) := by
            apply mul_lt_mul_of_pos_right _ (div_pos hε hM)
            dsimp only [M]; linarith
        _ = ε := mul_div_cancel₀ ε hM.ne'
    have ht1 := htend ν₁
    have ht2 := htend ν₂
    simp_rw [hbern_eq] at ht1
    exact tendsto_nhds_unique ht1 ht2
  have hfin : (⟨ν₁, inferInstance⟩ : FiniteMeasure I01) = ⟨ν₂, inferInstance⟩ :=
    FiniteMeasure.ext_of_forall_integral_eq hcont
  exact congrArg FiniteMeasure.toMeasure hfin

end BernsteinSpectral

section EssentialEdge

variable {ν : Measure I01}

private def edgeSet (ν : Measure I01) : Set ℝ :=
  { r : ℝ | r ∈ Set.Icc (0 : ℝ) 1 ∧ (0 : ℝ≥0∞) < ν { x : I01 | r ≤ (x : ℝ) } }

private lemma bddAbove_edgeSet (ν : Measure I01) : BddAbove (edgeSet ν) :=
  ⟨1, fun _ hr => hr.1.2⟩

lemma rEdge_nonneg (ν : Measure I01) : 0 ≤ rEdge ν := by
  change 0 ≤ sSup (edgeSet ν)
  by_cases hne : (edgeSet ν).Nonempty
  · obtain ⟨r, hr⟩ := hne
    exact hr.1.1.trans (le_csSup (bddAbove_edgeSet ν) hr)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]

lemma rEdge_le_one (ν : Measure I01) : rEdge ν ≤ 1 := by
  change sSup (edgeSet ν) ≤ 1
  by_cases hne : (edgeSet ν).Nonempty
  · exact csSup_le hne fun _ hr => hr.1.2
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]; norm_num

private lemma zero_mem_edgeSet_of_ne_zero (hν : ν ≠ 0) : (0 : ℝ) ∈ edgeSet ν := by
  refine ⟨⟨le_rfl, zero_le_one⟩, ?_⟩
  have huniv : { x : I01 | (0 : ℝ) ≤ (x : ℝ) } = Set.univ := by
    ext x; simp [x.2.1]
  rw [huniv]
  exact pos_iff_ne_zero.mpr (mt Measure.measure_univ_eq_zero.mp hν)

theorem rEdge_thick {a : ℝ} (ha0 : 0 ≤ a) (ha : a < rEdge ν) :
    (0 : ℝ≥0∞) < ν { x : I01 | a ≤ (x : ℝ) } := by
  have hne : (edgeSet ν).Nonempty := by
    by_contra h
    have he : rEdge ν = 0 := by
      change sSup (edgeSet ν) = 0
      rw [Set.not_nonempty_iff_eq_empty.mp h, Real.sSup_empty]
    linarith
  obtain ⟨r, hr, har⟩ := exists_lt_of_lt_csSup hne ha
  exact lt_of_lt_of_le hr.2 (measure_mono fun x hx => har.le.trans hx)

theorem rEdge_ae_le (ν : Measure I01) : ∀ᵐ x : I01 ∂ν, (x : ℝ) ≤ rEdge ν := by
  have hstep : ∀ n : ℕ, ν { x : I01 | rEdge ν + 1 / ((n : ℝ) + 1) ≤ (x : ℝ) } = 0 := by
    intro n
    set r := rEdge ν + 1 / ((n : ℝ) + 1)
    by_cases hr1 : r ≤ 1
    · by_contra hne0
      have hpos : (0 : ℝ≥0∞) < ν { x : I01 | r ≤ (x : ℝ) } := pos_iff_ne_zero.mpr hne0
      have hr0 : 0 ≤ r := by have := rEdge_nonneg ν; positivity
      have hmem : r ∈ edgeSet ν := ⟨⟨hr0, hr1⟩, hpos⟩
      have hle : r ≤ rEdge ν := le_csSup (bddAbove_edgeSet ν) hmem
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    · have hempty : { x : I01 | r ≤ (x : ℝ) } = ∅ := by
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
        exact lt_of_le_of_lt x.2.2 (lt_of_not_ge hr1)
      rw [hempty, measure_empty]
  have hall : ∀ᵐ x : I01 ∂ν, ∀ n : ℕ, ¬ (rEdge ν + 1 / ((n : ℝ) + 1) ≤ (x : ℝ)) := by
    rw [ae_all_iff]
    intro n
    rw [ae_iff]
    simpa only [not_not] using hstep n
  filter_upwards [hall] with x hx
  by_contra hgt
  push Not at hgt
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hgt)
  exact hx n (by linarith)

lemma moment_integrable [IsFiniteMeasure ν] (k : ℕ) :
    Integrable (fun x : I01 => (x : ℝ) ^ k) ν :=
  (continuous_subtypeVal.pow k).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

lemma moment_zero (ν : Measure I01) : moment ν 0 = (ν Set.univ).toReal := by
  unfold moment
  simp [integral_const, measureReal_def]

lemma moment_nonneg (ν : Measure I01) (k : ℕ) : 0 ≤ moment ν k :=
  integral_nonneg fun x => pow_nonneg x.2.1 k

theorem moment_le_rEdge_pow [IsFiniteMeasure ν] (k : ℕ) :
    moment ν k ≤ (rEdge ν) ^ k * moment ν 0 := by
  unfold moment
  have hae : ∀ᵐ x : I01 ∂ν, (x : ℝ) ^ k ≤ (rEdge ν) ^ k := by
    filter_upwards [rEdge_ae_le ν] with x hx
    exact pow_le_pow_left₀ x.2.1 hx k
  have hmono := integral_mono_ae (moment_integrable k) (integrable_const ((rEdge ν) ^ k)) hae
  rw [integral_const, smul_eq_mul, measureReal_def] at hmono
  have h0 : moment ν 0 = (ν Set.univ).toReal := moment_zero ν
  unfold moment at h0
  rw [h0, mul_comm]
  exact hmono

theorem moment_ge_of_lt_rEdge [IsFiniteMeasure ν] {a : ℝ} (ha0 : 0 ≤ a) (k : ℕ) :
    a ^ k * (ν { x : I01 | a ≤ (x : ℝ) }).toReal ≤ moment ν k := by
  let S : Set I01 := { x : I01 | a ≤ (x : ℝ) }
  have hS_meas : MeasurableSet S := measurableSet_le measurable_const continuous_subtypeVal.measurable
  have hle : ∀ x : I01, S.indicator (fun _ => a ^ k) x ≤ (x : ℝ) ^ k := fun x => by
    by_cases hx : x ∈ S
    · simp only [Set.indicator_of_mem hx]
      exact pow_le_pow_left₀ ha0 hx k
    · simp only [Set.indicator_of_notMem hx]
      exact pow_nonneg x.2.1 k
  have hint_ind : Integrable (S.indicator (fun _ : I01 => a ^ k)) ν :=
    (integrable_const (a ^ k)).indicator hS_meas
  have hmono := integral_mono hint_ind (moment_integrable k) hle
  rw [integral_indicator_const _ hS_meas, smul_eq_mul, measureReal_def, mul_comm] at hmono
  exact hmono

theorem rEdge_pos_iff_moment_one_pos [IsFiniteMeasure ν] :
    0 < rEdge ν ↔ 0 < moment ν 1 := by
  constructor
  · intro hpos
    have ha0 : (0 : ℝ) ≤ rEdge ν / 2 := by linarith
    have ha : rEdge ν / 2 < rEdge ν := by linarith
    have hthick := rEdge_thick ha0 ha
    have htoReal : 0 < (ν { x : I01 | rEdge ν / 2 ≤ (x : ℝ) }).toReal :=
      ENNReal.toReal_pos hthick.ne' (measure_ne_top ν _)
    have hge := moment_ge_of_lt_rEdge (ν := ν) ha0 1
    rw [pow_one] at hge
    exact lt_of_lt_of_le (mul_pos (by linarith) htoReal) hge
  · intro h1
    by_contra hle
    have h0 : rEdge ν = 0 := le_antisymm (le_of_not_gt hle) (rEdge_nonneg ν)
    have hup := moment_le_rEdge_pow (ν := ν) 1
    rw [h0, pow_one, zero_mul] at hup
    linarith

theorem moment_pos_of_rEdge_pos [IsFiniteMeasure ν] (hpos : 0 < rEdge ν) (k : ℕ) :
    0 < moment ν k := by
  have ha0 : (0 : ℝ) ≤ rEdge ν / 2 := by linarith
  have ha : rEdge ν / 2 < rEdge ν := by linarith
  have hthick := rEdge_thick ha0 ha
  have htoReal : 0 < (ν { x : I01 | rEdge ν / 2 ≤ (x : ℝ) }).toReal :=
    ENNReal.toReal_pos hthick.ne' (measure_ne_top ν _)
  have hge := moment_ge_of_lt_rEdge (ν := ν) ha0 k
  exact lt_of_lt_of_le (mul_pos (pow_pos (by linarith) k) htoReal) hge

theorem moment_log_convex [IsFiniteMeasure ν] {k : ℕ} (hk : 1 ≤ k) :
    (moment ν k) ^ 2 ≤ moment ν (k - 1) * moment ν (k + 1) := by
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * moment ν (k - 1) + 2 * t * moment ν k + moment ν (k + 1) := by
    intro t
    have hnn : 0 ≤ ∫ x : I01, (x : ℝ) ^ (k - 1) * (t + (x : ℝ)) ^ 2 ∂ν :=
      integral_nonneg fun x => mul_nonneg (pow_nonneg x.2.1 _) (sq_nonneg _)
    have hexp : (fun x : I01 => (x : ℝ) ^ (k - 1) * (t + (x : ℝ)) ^ 2) =
        fun x : I01 => (t ^ 2 * (x : ℝ) ^ (k - 1) + (2 * t) * (x : ℝ) ^ k) + (x : ℝ) ^ (k + 1) := by
      funext x
      have hx1 : (x : ℝ) ^ k = (x : ℝ) ^ (k - 1) * (x : ℝ) := by
        rw [← pow_succ, Nat.sub_add_cancel hk]
      have hx2 : (x : ℝ) ^ (k + 1) = (x : ℝ) ^ (k - 1) * (x : ℝ) ^ 2 := by
        rw [← pow_add, show (k - 1) + 2 = k + 1 by omega]
      rw [hx1, hx2]
      ring
    have i1 : Integrable (fun x : I01 => t ^ 2 * (x : ℝ) ^ (k - 1)) ν :=
      (moment_integrable (k - 1)).const_mul (t ^ 2)
    have i2 : Integrable (fun x : I01 => (2 * t) * (x : ℝ) ^ k) ν :=
      (moment_integrable k).const_mul (2 * t)
    have i12 : Integrable (fun x : I01 => t ^ 2 * (x : ℝ) ^ (k - 1) + (2 * t) * (x : ℝ) ^ k) ν :=
      i1.add i2
    have i3 : Integrable (fun x : I01 => (x : ℝ) ^ (k + 1)) ν := moment_integrable (k + 1)
    rw [hexp, integral_add i12 i3, integral_add i1 i2, integral_const_mul,
      integral_const_mul] at hnn
    exact hnn
  by_cases ha : moment ν (k - 1) = 0
  · by_cases hb : moment ν k = 0
    · rw [ha, hb]; norm_num
    · exfalso
      have ht := hquad (-(moment ν (k + 1) + 1) / (2 * moment ν k))
      rw [ha, mul_zero, zero_add] at ht
      have hmul : 2 * (-(moment ν (k + 1) + 1) / (2 * moment ν k)) * moment ν k =
          -(moment ν (k + 1) + 1) := by field_simp [hb]
      linarith
  · have hapos : 0 < moment ν (k - 1) := lt_of_le_of_ne (moment_nonneg ν _) (Ne.symm ha)
    have ht := hquad (-moment ν k / moment ν (k - 1))
    have hmul : ((-moment ν k / moment ν (k - 1)) ^ 2 * moment ν (k - 1) +
        2 * (-moment ν k / moment ν (k - 1)) * moment ν k + moment ν (k + 1)) *
        moment ν (k - 1) =
        moment ν (k - 1) * moment ν (k + 1) - (moment ν k) ^ 2 := by
      field_simp [ha]; ring
    nlinarith

theorem moment_ratio_mono [IsFiniteMeasure ν] (hpos : 0 < rEdge ν) :
    Monotone (fun k : ℕ => moment ν (k + 1) / moment ν k) := by
  refine monotone_nat_of_le_succ fun k => ?_
  have hk0 := moment_pos_of_rEdge_pos hpos k
  have hk1 := moment_pos_of_rEdge_pos hpos (k + 1)
  rw [div_le_div_iff₀ hk0 hk1]
  have hlc := moment_log_convex (ν := ν) (k := k + 1) (by omega)
  rw [Nat.add_sub_cancel] at hlc
  nlinarith

theorem moment_ratio_le_rEdge [IsFiniteMeasure ν] (hpos : 0 < rEdge ν) (k : ℕ) :
    moment ν (k + 1) / moment ν k ≤ rEdge ν := by
  have hk := moment_pos_of_rEdge_pos hpos k
  rw [div_le_iff₀ hk]
  unfold moment
  have hae : ∀ᵐ x : I01 ∂ν, (x : ℝ) ^ (k + 1) ≤ rEdge ν * (x : ℝ) ^ k := by
    filter_upwards [rEdge_ae_le ν] with x hx
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_right hx (pow_nonneg x.2.1 k)
  have hmono := integral_mono_ae (moment_integrable (k + 1))
    ((moment_integrable k).const_mul (rEdge ν)) hae
  rwa [integral_const_mul] at hmono

theorem tendsto_log_moment_div_eq_log_rEdge [IsFiniteMeasure ν] (hpos : 0 < rEdge ν) :
    Tendsto (fun k : ℕ => Real.log (moment ν k) / (k : ℝ)) atTop (𝓝 (Real.log (rEdge ν))) := by
  rw [Metric.tendsto_atTop]
  intro ε hε

  have hm0 : 0 < moment ν 0 := moment_pos_of_rEdge_pos hpos 0
  have hup_lim : Tendsto (fun k : ℕ => Real.log (moment ν 0) / (k : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hup_lim) ε hε

  let a : ℝ := rEdge ν * Real.exp (-(ε / 2))
  have ha_pos : 0 < a := mul_pos hpos (Real.exp_pos _)
  have ha_lt : a < rEdge ν := by
    dsimp only [a]
    have hexp : Real.exp (-(ε / 2)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    nlinarith
  have hlog_a : Real.log a = Real.log (rEdge ν) - ε / 2 := by
    dsimp only [a]
    rw [Real.log_mul hpos.ne' (Real.exp_pos _).ne', Real.log_exp]
    ring
  have hthick := rEdge_thick ha_pos.le ha_lt
  set c : ℝ := (ν { x : I01 | a ≤ (x : ℝ) }).toReal
  have hc_pos : 0 < c := ENNReal.toReal_pos hthick.ne' (measure_ne_top ν _)
  have hlow_lim : Tendsto (fun k : ℕ => Real.log c / (k : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp hlow_lim) (ε / 2) (by linarith)
  refine ⟨max (max N₁ N₂) 1, fun k hk => ?_⟩
  have hk1 : 1 ≤ k := (le_max_right _ _).trans hk
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmk : 0 < moment ν k := moment_pos_of_rEdge_pos hpos k

  have hle_k : Real.log (moment ν k) / (k : ℝ) ≤
      Real.log (rEdge ν) + Real.log (moment ν 0) / (k : ℝ) := by
    have hlog := Real.log_le_log hmk (moment_le_rEdge_pow (ν := ν) k)
    rw [Real.log_mul (pow_pos hpos k).ne' hm0.ne', Real.log_pow] at hlog
    rw [div_le_iff₀ hkpos, add_mul, div_mul_cancel₀ _ hkpos.ne']
    linarith
  have h1 : Real.log (moment ν 0) / (k : ℝ) < ε := by
    have hd := hN₁ k ((le_max_left N₁ N₂).trans ((le_max_left _ 1).trans hk))
    rw [Real.dist_eq, sub_zero] at hd
    exact lt_of_le_of_lt (le_abs_self _) hd

  have hge_k : Real.log a + Real.log c / (k : ℝ) ≤ Real.log (moment ν k) / (k : ℝ) := by
    have hlog := Real.log_le_log (mul_pos (pow_pos ha_pos k) hc_pos)
      (moment_ge_of_lt_rEdge (ν := ν) ha_pos.le k)
    rw [Real.log_mul (pow_pos ha_pos k).ne' hc_pos.ne', Real.log_pow] at hlog
    rw [le_div_iff₀ hkpos, add_mul, div_mul_cancel₀ _ hkpos.ne']
    linarith
  have h2 : -(ε / 2) < Real.log c / (k : ℝ) := by
    have hd := hN₂ k ((le_max_right N₁ N₂).trans ((le_max_left _ 1).trans hk))
    rw [Real.dist_eq, sub_zero] at hd
    have := neg_abs_le (Real.log c / (k : ℝ))
    linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

theorem moment_ratio_tendsto_rEdge [IsFiniteMeasure ν] (hpos : 0 < rEdge ν) :
    Tendsto (fun k : ℕ => moment ν (k + 1) / moment ν k) atTop (𝓝 (rEdge ν)) := by
  let R : ℕ → ℝ := fun k => moment ν (k + 1) / moment ν k
  have hmono : Monotone R := moment_ratio_mono hpos
  have hbdd : BddAbove (Set.range R) := ⟨rEdge ν, by rintro _ ⟨k, rfl⟩; exact moment_ratio_le_rEdge hpos k⟩
  have hlim : Tendsto R atTop (𝓝 (⨆ k, R k)) := tendsto_atTop_ciSup hmono hbdd
  set L : ℝ := ⨆ k, R k
  have hL_le : L ≤ rEdge ν := ciSup_le fun k => moment_ratio_le_rEdge hpos k
  have hR_le : ∀ k, R k ≤ L := fun k => le_ciSup hbdd k
  have hR_pos : 0 < R 0 := div_pos (moment_pos_of_rEdge_pos hpos 1) (moment_pos_of_rEdge_pos hpos 0)
  have hL_pos : 0 < L := lt_of_lt_of_le hR_pos (hR_le 0)
  have hpow : ∀ k : ℕ, moment ν k ≤ L ^ k * moment ν 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hk : 0 < moment ν k := moment_pos_of_rEdge_pos hpos k
      have hstep : moment ν (k + 1) ≤ L * moment ν k := (div_le_iff₀ hk).mp (hR_le k)
      calc moment ν (k + 1) ≤ L * moment ν k := hstep
        _ ≤ L * (L ^ k * moment ν 0) := mul_le_mul_of_nonneg_left ih hL_pos.le
        _ = L ^ (k + 1) * moment ν 0 := by rw [pow_succ']; ring
  have hlog_le : Real.log (rEdge ν) ≤ Real.log L := by
    have ht1 := tendsto_log_moment_div_eq_log_rEdge hpos
    have ht2 : Tendsto (fun k : ℕ => Real.log L + Real.log (moment ν 0) / (k : ℝ))
        atTop (𝓝 (Real.log L)) := by
      have hdiv : Tendsto (fun k : ℕ => Real.log (moment ν 0) / (k : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      simpa only [add_zero] using (tendsto_const_nhds (x := Real.log L)).add hdiv
    refine le_of_tendsto_of_tendsto ht1 ht2 ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hmk : 0 < moment ν k := moment_pos_of_rEdge_pos hpos k
    have hm0 : 0 < moment ν 0 := moment_pos_of_rEdge_pos hpos 0
    have hlog := Real.log_le_log hmk (hpow k)
    rw [Real.log_mul (pow_pos hL_pos k).ne' hm0.ne', Real.log_pow] at hlog
    rw [div_le_iff₀ hkpos, add_mul, div_mul_cancel₀ _ hkpos.ne']
    linarith
  have hL_eq : L = rEdge ν := le_antisymm hL_le ((Real.log_le_log_iff hpos hL_pos).mp hlog_le)
  rwa [hL_eq] at hlim

theorem discrete_tilt {r R : ℝ} (hr : 0 ≤ r) (hR : 0 ≤ R) {m n h : ℕ} (hmn : m ≤ n) :
    R ^ (n - m) * (r ^ (m + h) - R ^ h * r ^ m) ≤ r ^ (n + h) - R ^ h * r ^ n := by
  have hfac : ∀ k : ℕ, r ^ (k + h) - R ^ h * r ^ k = r ^ k * (r ^ h - R ^ h) := fun k => by
    rw [pow_add]; ring
  rw [hfac m, hfac n]
  have hpow : R ^ (n - m) * r ^ m ≤ r ^ n ↔
      0 ≤ (r ^ (n - m) - R ^ (n - m)) * r ^ m := by
    have h1 : r ^ n = r ^ (n - m) * r ^ m := by rw [← pow_add, Nat.sub_add_cancel hmn]
    rw [h1]; constructor <;> intro h <;> linarith
  rcases le_total r R with hle | hle
  · have h1 : r ^ h - R ^ h ≤ 0 := sub_nonpos.mpr (pow_le_pow_left₀ hr hle h)
    have h2 : r ^ (n - m) * r ^ m ≤ R ^ (n - m) * r ^ m :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr hle (n - m)) (pow_nonneg hr m)
    have hn_eq : r ^ n = r ^ (n - m) * r ^ m := by rw [← pow_add, Nat.sub_add_cancel hmn]
    rw [hn_eq, ← mul_assoc]
    exact mul_le_mul_of_nonpos_right h2 h1
  · have h1 : 0 ≤ r ^ h - R ^ h := sub_nonneg.mpr (pow_le_pow_left₀ hR hle h)
    have h2 : R ^ (n - m) * r ^ m ≤ r ^ (n - m) * r ^ m :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hR hle (n - m)) (pow_nonneg hr m)
    have hn_eq : r ^ n = r ^ (n - m) * r ^ m := by rw [← pow_add, Nat.sub_add_cancel hmn]
    rw [hn_eq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h2 h1

theorem discrete_earlier_drop [IsFiniteMeasure ν] {R : ℝ} (hR : 0 < R) {m n h : ℕ}
    (hmn : m ≤ n) (hn : moment ν (n + h) ≤ R ^ h * moment ν n) :
    moment ν (m + h) ≤ R ^ h * moment ν m := by
  have hi : ∀ k : ℕ, Integrable (fun x : I01 => (x : ℝ) ^ (k + h) - R ^ h * (x : ℝ) ^ k) ν :=
    fun k => (moment_integrable (k + h)).sub ((moment_integrable k).const_mul (R ^ h))
  have hb := integral_mono ((hi m).const_mul (R ^ (n - m))) (hi n) fun x =>
    discrete_tilt x.2.1 hR.le hmn
  rw [integral_const_mul, integral_sub (moment_integrable (m + h)) ((moment_integrable m).const_mul _),
    integral_sub (moment_integrable (n + h)) ((moment_integrable n).const_mul _),
    integral_const_mul, integral_const_mul] at hb
  have hneg : R ^ (n - m) * (moment ν (m + h) - R ^ h * moment ν m) ≤ 0 :=
    hb.trans (sub_nonpos.mpr hn)
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right hneg (pow_pos hR (n - m)))

theorem rEdge_le_of_frequent_drop [IsFiniteMeasure ν] {R : ℝ} (hR : 0 < R) {h : ℕ} (hh : 0 < h)
    (hfreq : ∃ᶠ n : ℕ in atTop, moment ν (n + h) ≤ R ^ h * moment ν n) :
    rEdge ν ≤ R := by
  have he : ∀ j : ℕ, moment ν (j * h) ≤ R ^ (j * h) * moment ν 0 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      obtain ⟨n, hn, hdrop⟩ := frequently_atTop.mp hfreq (j * h)
      have h1 := discrete_earlier_drop (ν := ν) hR hn hdrop
      rw [Nat.succ_mul, pow_add, mul_comm (R ^ (j * h)), mul_assoc]
      exact h1.trans (mul_le_mul_of_nonneg_left ih (pow_nonneg hR.le h))
  by_cases hpos : 0 < rEdge ν
  · have hsub : Tendsto (fun j : ℕ => Real.log (moment ν (j * h)) / ((j * h : ℕ) : ℝ))
        atTop (𝓝 (Real.log (rEdge ν))) :=
      (tendsto_log_moment_div_eq_log_rEdge hpos).comp
        (tendsto_atTop_mono (fun j => Nat.le_mul_of_pos_right j hh) tendsto_id)
    have hup : Tendsto (fun j : ℕ => Real.log R + Real.log (moment ν 0) / ((j * h : ℕ) : ℝ))
        atTop (𝓝 (Real.log R)) := by
      have hdiv : Tendsto (fun j : ℕ => Real.log (moment ν 0) / ((j * h : ℕ) : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.comp
            (tendsto_atTop_mono (fun j => Nat.le_mul_of_pos_right j hh) tendsto_id))
      simpa only [add_zero] using (tendsto_const_nhds (x := Real.log R)).add hdiv
    have hlog_le : Real.log (rEdge ν) ≤ Real.log R := by
      refine le_of_tendsto_of_tendsto hsub hup ?_
      filter_upwards [eventually_ge_atTop 1] with j hj
      have hjh : 0 < j * h := Nat.mul_pos (by omega) hh
      have hjh_r : (0 : ℝ) < ((j * h : ℕ) : ℝ) := Nat.cast_pos.mpr hjh
      have hmj : 0 < moment ν (j * h) := moment_pos_of_rEdge_pos hpos (j * h)
      have hm0 : 0 < moment ν 0 := moment_pos_of_rEdge_pos hpos 0
      have hlog := Real.log_le_log hmj (he j)
      rw [Real.log_mul (pow_pos hR (j * h)).ne' hm0.ne', Real.log_pow] at hlog
      rw [div_le_iff₀ hjh_r, add_mul, div_mul_cancel₀ _ hjh_r.ne']
      linarith
    exact (Real.log_le_log_iff hpos hR).mp hlog_le
  · linarith [le_of_not_gt hpos]

end EssentialEdge

section TotalFamilyGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {T : H →L[ℝ] H} {Ω : H}

theorem hasTransferGap_iff_total_rEdge (B : Transfer.Block T Ω) {P : Set H}
    (hP : Dense (Submodule.span ℝ P : Set H)) {Δ : ℝ} :
    HasTransferGap T Ω Δ ↔
      0 < Δ ∧ ∀ x ∈ P, ∀ (ν : Measure I01), IsFiniteMeasure ν →
        (∀ k : ℕ, moment ν k = ⟪Transfer.center Ω x, T^[k] (Transfer.center Ω x)⟫) →
        rEdge ν ≤ Real.exp (-Δ) := by
  constructor
  · intro hgap
    refine ⟨hgap.1, fun x _ ν hfin hmom => ?_⟩
    have horth : ⟪Transfer.center Ω x, Ω⟫ = 0 := B.orth x
    refine rEdge_le_of_frequent_drop (R := Real.exp (-Δ)) (Real.exp_pos _) (h := 1) one_pos ?_
    refine Filter.Eventually.frequently (Filter.Eventually.of_forall fun n => ?_)
    rw [pow_one, hmom (n + 1), hmom n]
    have hiter_orth : ∀ m : ℕ, ⟪T^[m] (Transfer.center Ω x), Ω⟫ = 0 := by
      intro m; induction m with
      | zero => exact horth
      | succ m ih => rw [Function.iterate_succ_apply', B.symm, B.fixed, ih]
    rcases Nat.even_or_odd n with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · rw [show q + q = 2 * q by omega, show 2 * q + 1 = 2 * q + 1 from rfl,
        Susceptibility.odd B, Susceptibility.even B]
      exact hgap.2.2.2.2.2.2 _ (hiter_orth q)
    · rw [show 2 * q + 1 + 1 = 2 * (q + 1) by omega, Susceptibility.even B,
        Susceptibility.odd B, Function.iterate_succ_apply']
      set y := T^[q] (Transfer.center Ω x)
      have hy : ⟪y, Ω⟫ = 0 := hiter_orth q
      have hcs := YMMassGap.psdBilin_cauchy_schwarz (fun u v : H => ⟪u, T v⟫)
        (fun _ _ _ => inner_add_left _ _ _) (fun _ _ _ => real_inner_smul_left _ _ _)
        (fun u v => by rw [← B.symm, real_inner_comm]) B.pos y (T y)
      rw [← B.symm y (T y), real_inner_self_eq_norm_sq] at hcs
      have hTy_orth : ⟪T y, Ω⟫ = 0 := by rw [B.symm, B.fixed, hy]
      have hTy_gap := hgap.2.2.2.2.2.2 (T y) hTy_orth
      by_cases h0 : ‖T y‖ ^ 2 = 0
      · rw [h0]; exact mul_nonneg (Real.exp_pos _).le (B.pos y)
      · have hp : 0 < ‖T y‖ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm h0)
        have h4 : (‖T y‖ ^ 2) ^ 2 ≤ (Real.exp (-Δ) * ⟪y, T y⟫) * ‖T y‖ ^ 2 := by
          calc (‖T y‖ ^ 2) ^ 2 ≤ ⟪y, T y⟫ * ⟪T y, T (T y)⟫ := hcs
            _ ≤ ⟪y, T y⟫ * (Real.exp (-Δ) * ‖T y‖ ^ 2) :=
                mul_le_mul_of_nonneg_left hTy_gap (B.pos y)
            _ = (Real.exp (-Δ) * ⟪y, T y⟫) * ‖T y‖ ^ 2 := by ring
        nlinarith
  · rintro ⟨hΔ, hedge⟩
    refine ⟨hΔ, B.unit, B.fixed, B.symm, B.pos, B.upper, ?_⟩

    have hP_norm : ∀ x ∈ P, ∀ k : ℕ,
        ‖T^[k] (Transfer.center Ω x)‖ ≤ Real.exp (-Δ * (k : ℝ)) * ‖Transfer.center Ω x‖ := by
      intro x hx k
      obtain ⟨ν, hfin, _, hmom⟩ := exists_spectralMeasure B (Transfer.center Ω x)
      have hr : rEdge ν ≤ Real.exp (-Δ) := hedge x hx ν hfin hmom
      have h2k : ‖T^[k] (Transfer.center Ω x)‖ ^ 2 ≤
          (Real.exp (-Δ * (k : ℝ)) * ‖Transfer.center Ω x‖) ^ 2 := by
        rw [← Susceptibility.even B, ← hmom (2 * k)]
        have hle := moment_le_rEdge_pow (ν := ν) (2 * k)
        have h0 : moment ν 0 = ‖Transfer.center Ω x‖ ^ 2 := by
          rw [hmom 0, Function.iterate_zero_apply, real_inner_self_eq_norm_sq]
        rw [h0] at hle
        have hpow : (rEdge ν) ^ (2 * k) ≤ (Real.exp (-Δ * (k : ℝ))) ^ 2 := by
          calc (rEdge ν) ^ (2 * k) ≤ (Real.exp (-Δ)) ^ (2 * k) :=
                pow_le_pow_left₀ (rEdge_nonneg ν) hr (2 * k)
            _ = (Real.exp (-Δ * (k : ℝ))) ^ 2 := by
                rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul]; congr 1; push_cast; ring
        calc moment ν (2 * k) ≤ (rEdge ν) ^ (2 * k) * ‖Transfer.center Ω x‖ ^ 2 := hle
          _ ≤ (Real.exp (-Δ * (k : ℝ))) ^ 2 * ‖Transfer.center Ω x‖ ^ 2 :=
              mul_le_mul_of_nonneg_right hpow (sq_nonneg _)
          _ = (Real.exp (-Δ * (k : ℝ)) * ‖Transfer.center Ω x‖) ^ 2 := by ring
      nlinarith [norm_nonneg (T^[k] (Transfer.center Ω x)),
        mul_nonneg (Real.exp_pos (-Δ * (k : ℝ))).le (norm_nonneg (Transfer.center Ω x))]

    have hspan_decay : ∀ v ∈ Submodule.span ℝ P, ∃ C : ℝ, ∀ k : ℕ,
        ‖T^[k] (Transfer.center Ω v)‖ ≤ C * Real.exp (-Δ * (k : ℝ)) := by
      intro v hv
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
      · intro x hx
        exact ⟨‖Transfer.center Ω x‖, fun k => by rw [mul_comm]; exact hP_norm x hx k⟩
      · refine ⟨0, fun k => ?_⟩
        have h0 : ∀ n : ℕ, T^[n] (0 : H) = 0 := fun n => by
          induction n with
          | zero => rfl
          | succ n ih => rw [Function.iterate_succ_apply', ih, map_zero]
        rw [map_zero, h0 k, norm_zero, zero_mul]
      · rintro u w _ _ ⟨Cu, hCu⟩ ⟨Cw, hCw⟩
        refine ⟨Cu + Cw, fun k => ?_⟩
        have hiter_add : ∀ (n : ℕ) (a b : H), T^[n] (a + b) = T^[n] a + T^[n] b := fun n => by
          induction n with
          | zero => intro _ _; rfl
          | succ n ih =>
            intro a b
            rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
              Function.iterate_succ_apply', ih, map_add]
        rw [map_add, hiter_add]
        calc ‖T^[k] (Transfer.center Ω u) + T^[k] (Transfer.center Ω w)‖
            ≤ ‖T^[k] (Transfer.center Ω u)‖ + ‖T^[k] (Transfer.center Ω w)‖ := norm_add_le _ _
          _ ≤ Cu * Real.exp (-Δ * (k : ℝ)) + Cw * Real.exp (-Δ * (k : ℝ)) :=
              add_le_add (hCu k) (hCw k)
          _ = (Cu + Cw) * Real.exp (-Δ * (k : ℝ)) := by ring
      · rintro c u _ ⟨Cu, hCu⟩
        refine ⟨|c| * Cu, fun k => ?_⟩
        have hiter_smul : ∀ (n : ℕ) (a : H), T^[n] (c • a) = c • T^[n] a := fun n => by
          induction n with
          | zero => intro _; rfl
          | succ n ih =>
            intro a
            rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, map_smul]
        rw [map_smul, hiter_smul, norm_smul, Real.norm_eq_abs, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hCu k) (abs_nonneg c)
    have hspan_gap : ∀ v ∈ Submodule.span ℝ P,
        ⟪Transfer.center Ω v, T (Transfer.center Ω v)⟫ ≤
          Real.exp (-Δ) * ‖Transfer.center Ω v‖ ^ 2 := by
      intro v hv
      obtain ⟨C, hC⟩ := hspan_decay v hv
      let a : ℕ → ℝ := fun k => ⟪Transfer.center Ω v, T^[k] (Transfer.center Ω v)⟫
      have ha_nn : ∀ k, 0 ≤ a k := fun k => Susceptibility.nonneg B _ k
      have ha_cs : ∀ m, (a m) ^ 2 ≤ a 0 * a (2 * m) := fun m => by
        dsimp only [a]
        rw [Function.iterate_zero_apply, real_inner_self_eq_norm_sq, Susceptibility.even B]
        have h := abs_real_inner_le_norm (Transfer.center Ω v) (T^[m] (Transfer.center Ω v))
        have hsq : |⟪Transfer.center Ω v, T^[m] (Transfer.center Ω v)⟫| ^ 2 ≤
            (‖Transfer.center Ω v‖ * ‖T^[m] (Transfer.center Ω v)‖) ^ 2 :=
          sq_le_sq₀ (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)) |>.mpr h
        rw [sq_abs, mul_pow] at hsq
        exact hsq
      have ha_bd : ∀ k, a k ≤ (‖Transfer.center Ω v‖ * C) * Real.exp (-Δ * (k : ℝ)) := fun k => by
        dsimp only [a]
        calc ⟪Transfer.center Ω v, T^[k] (Transfer.center Ω v)⟫
            ≤ ‖Transfer.center Ω v‖ * ‖T^[k] (Transfer.center Ω v)‖ := real_inner_le_norm _ _
          _ ≤ ‖Transfer.center Ω v‖ * (C * Real.exp (-Δ * (k : ℝ))) :=
              mul_le_mul_of_nonneg_left (hC k) (norm_nonneg _)
          _ = (‖Transfer.center Ω v‖ * C) * Real.exp (-Δ * (k : ℝ)) := by ring
      have hle := psd_one_le_exp_of_exp_decay ha_nn ha_cs ha_bd
      simpa only [a, Function.iterate_one, Function.iterate_zero_apply,
        real_inner_self_eq_norm_sq] using hle

    have hall : ∀ x : H,
        ⟪Transfer.center Ω x, T (Transfer.center Ω x)⟫ ≤
          Real.exp (-Δ) * ‖Transfer.center Ω x‖ ^ 2 := by
      have hclosed : IsClosed { x : H | ⟪Transfer.center Ω x, T (Transfer.center Ω x)⟫ ≤
          Real.exp (-Δ) * ‖Transfer.center Ω x‖ ^ 2 } :=
        isClosed_le
          (Continuous.inner (Transfer.center Ω).continuous
            (T.continuous.comp (Transfer.center Ω).continuous))
          (continuous_const.mul ((continuous_norm.comp (Transfer.center Ω).continuous).pow 2))
      have hsub : (Submodule.span ℝ P : Set H) ⊆ { x : H |
          ⟪Transfer.center Ω x, T (Transfer.center Ω x)⟫ ≤
            Real.exp (-Δ) * ‖Transfer.center Ω x‖ ^ 2 } :=
        fun v hv => hspan_gap v hv
      have hclos := closure_minimal hsub hclosed
      rw [hP.closure_eq] at hclos
      intro x
      exact hclos (Set.mem_univ x)
    intro ψ hψ
    have h := hall ψ
    rwa [Transfer.center_eq hψ] at h

end TotalFamilyGap

section StrategyCounterexamples

theorem overlap_strategy_counterexample :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (T : H →L[ℝ] H) (Ω ψ : H) (ν : Measure I01),
      Transfer.Block T Ω ∧
      ⟪ψ, Ω⟫ = 0 ∧ ψ ≠ 0 ∧
      IsFiniteMeasure ν ∧
      (∀ k : ℕ, moment ν k = ⟪ψ, T^[k] ψ⟫) ∧
      rEdge ν = 1 / 4 ∧
      HasTransferGap T Ω (-Real.log (1 / 2)) ∧
      ¬ HasTransferGap T Ω (-Real.log (1 / 4)) := by
  let H := EuclideanSpace ℝ (Fin 3)
  let e : Fin 3 → H := fun i => EuclideanSpace.single i (1 : ℝ)
  let diag : Fin 3 → ℝ := ![1, 1 / 2, 1 / 4]
  let Tlm : H →ₗ[ℝ] H :=
    { toFun := fun x => WithLp.toLp 2 (fun i => diag i * x.ofLp i)
      map_add' := fun x y => by ext i; change diag i * (x.ofLp i + y.ofLp i) = diag i * x.ofLp i + diag i * y.ofLp i; ring
      map_smul' := fun c x => by ext i; change diag i * (c * x.ofLp i) = c * (diag i * x.ofLp i); ring }
  let T : H →L[ℝ] H := Tlm.toContinuousLinearMap
  let Ω : H := e 0
  let ψ : H := e 2
  have hT_apply : ∀ (x : H) (i : Fin 3), (T x).ofLp i = diag i * x.ofLp i := fun _ _ => rfl
  have hT_iter : ∀ (k : ℕ) (x : H) (i : Fin 3), (T^[k] x).ofLp i = (diag i) ^ k * x.ofLp i := by
    intro k
    induction k with
    | zero => intro x i; simp
    | succ k ih =>
      intro x i
      rw [Function.iterate_succ_apply', hT_apply, ih, pow_succ', mul_assoc]
  have hinner : ∀ x y : H, ⟪x, y⟫ = ∑ i : Fin 3, x.ofLp i * y.ofLp i := fun x y => by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, mul_comm]
  have hnorm_sq : ∀ x : H, ‖x‖ ^ 2 = ∑ i : Fin 3, (x.ofLp i) ^ 2 := fun x => by
    rw [← real_inner_self_eq_norm_sq, hinner]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hB : Transfer.Block T Ω := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have h1 : ‖Ω‖ ^ 2 = 1 := by
        rw [hnorm_sq, Fin.sum_univ_three]
        simp [Ω, e]
      nlinarith [norm_nonneg Ω]
    · ext i; fin_cases i <;> simp [hT_apply, Ω, e, diag]
    · intro x y; rw [hinner, hinner]; refine Finset.sum_congr rfl fun i _ => by rw [hT_apply, hT_apply]; ring
    · intro x
      rw [hinner]
      refine Finset.sum_nonneg fun i _ => ?_
      rw [hT_apply]
      have hd : 0 ≤ diag i := by fin_cases i <;> norm_num [diag]
      nlinarith [sq_nonneg (x.ofLp i)]
    · intro x
      rw [hinner, hnorm_sq]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [hT_apply]
      have hd : diag i ≤ 1 := by fin_cases i <;> norm_num [diag]
      nlinarith [sq_nonneg (x.ofLp i)]
  let r4 : I01 := ⟨1 / 4, by norm_num, by norm_num⟩
  let ν : Measure I01 := Measure.dirac r4
  have hmom : ∀ k : ℕ, moment ν k = ⟪ψ, T^[k] ψ⟫ := by
    intro k
    unfold moment
    rw [integral_dirac, hinner, Fin.sum_univ_three]
    simp [r4, ψ, e, hT_iter, diag]
  have hrEdge : rEdge ν = 1 / 4 := by
    have hset : edgeSet ν = Set.Icc (0 : ℝ) (1 / 4) := by
      ext r
      have hmeas : MeasurableSet { x : I01 | r ≤ (x : ℝ) } :=
        measurableSet_le measurable_const continuous_subtypeVal.measurable
      have hdir : ν { x : I01 | r ≤ (x : ℝ) } = if r ≤ 1 / 4 then 1 else 0 := by
        dsimp only [ν]
        rw [Measure.dirac_apply' r4 hmeas, Set.indicator_apply]
        have hmem : r4 ∈ { x : I01 | r ≤ (x : ℝ) } ↔ r ≤ 1 / 4 := Iff.rfl
        simp [hmem]
      simp only [edgeSet, Set.mem_ofPred_eq, Set.mem_Icc, hdir]
      constructor
      · rintro ⟨⟨h0, _⟩, hpos⟩
        by_cases hle : r ≤ 1 / 4
        · exact ⟨h0, hle⟩
        · simp only [hle, ↓reduceIte] at hpos
          exact absurd hpos (lt_irrefl 0)
      · rintro ⟨h0, hle⟩
        refine ⟨⟨h0, by linarith⟩, ?_⟩
        simp only [hle, ↓reduceIte]
        exact zero_lt_one
    change sSup (edgeSet ν) = 1 / 4
    rw [hset, csSup_Icc (by norm_num)]
  have hgap2 : HasTransferGap T Ω (-Real.log (1 / 2)) := by
    refine ⟨neg_pos.mpr (Real.log_neg (by norm_num) (by norm_num)), hB.unit, hB.fixed,
      hB.symm, hB.pos, hB.upper, ?_⟩
    intro v hv
    rw [neg_neg, Real.exp_log (by norm_num : (0 : ℝ) < 1 / 2)]
    have hv0 : v.ofLp 0 = 0 := by
      have h := hv; rw [hinner, Fin.sum_univ_three] at h; simpa [Ω, e] using h
    have hd1 : diag 1 = 1 / 2 := rfl
    have hd2 : diag 2 = 1 / 4 := rfl
    rw [hinner, hnorm_sq, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [hT_apply, hv0, hd1, hd2, mul_zero, zero_add]
    nlinarith [sq_nonneg (v.ofLp 1), sq_nonneg (v.ofLp 2)]
  have hnotgap4 : ¬ HasTransferGap T Ω (-Real.log (1 / 4)) := by
    intro hgap
    have he1_orth : ⟪e 1, Ω⟫ = 0 := by rw [hinner, Fin.sum_univ_three]; simp [Ω, e]
    have hspec := hgap.2.2.2.2.2.2 (e 1) he1_orth
    rw [neg_neg, Real.exp_log (by norm_num : (0 : ℝ) < 1 / 4), hinner, hnorm_sq,
      Fin.sum_univ_three, Fin.sum_univ_three] at hspec
    simp [e, hT_apply, diag] at hspec
    linarith
  refine ⟨H, inferInstance, inferInstance, inferInstance, T, Ω, ψ, ν, hB, ?_, ?_,
    inferInstance, hmom, hrEdge, hgap2, hnotgap4⟩
  · rw [hinner, Fin.sum_univ_three]; simp [Ω, ψ, e]
  · intro h0; have := congrArg (fun x : H => x.ofLp 2) h0; simp [ψ, e] at this

private def obsWeight (n : ℕ) : ℝ :=
  12 / (((n : ℝ) + 2) * ((n : ℝ) + 3) * ((n : ℝ) + 4))

private def obsPoint (n : ℕ) : I01 :=
  ⟨1 - 1 / ((n : ℝ) + 2), by
    have h2 : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have h1 : 1 / ((n : ℝ) + 2) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    linarith,
   by
    have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    linarith⟩

private lemma obsWeight_pos (n : ℕ) : 0 < obsWeight n := by
  unfold obsWeight; positivity

private lemma hasSum_obsWeight : HasSum obsWeight 1 := by
  have hpart : ∀ N : ℕ, ∑ n ∈ Finset.range N, obsWeight n =
      1 - 6 / (((N : ℝ) + 2) * ((N : ℝ) + 3)) := by
    intro N
    induction N with
    | zero => norm_num
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      unfold obsWeight
      push_cast
      have h2 : (N : ℝ) + 2 ≠ 0 := by positivity
      have h3 : (N : ℝ) + 3 ≠ 0 := by positivity
      have h4 : (N : ℝ) + 4 ≠ 0 := by positivity
      field_simp
      ring
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun n => (obsWeight_pos n).le)]
  simp_rw [hpart]
  have hlim : Tendsto (fun N : ℕ => 6 / (((N : ℝ) + 2) * ((N : ℝ) + 3))) atTop (𝓝 0) := by
    refine tendsto_const_nhds.div_atTop ?_
    exact Filter.Tendsto.atTop_mul_atTop₀
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  simpa only [sub_zero] using tendsto_const_nhds.sub hlim

private lemma hasSum_obsWeight_div :
    HasSum (fun n : ℕ => obsWeight n / (1 - (obsPoint n : ℝ))) 4 := by
  have hsimp : ∀ n : ℕ, obsWeight n / (1 - (obsPoint n : ℝ)) =
      12 / (((n : ℝ) + 3) * ((n : ℝ) + 4)) := by
    intro n
    unfold obsWeight obsPoint
    dsimp only
    have h2 : (n : ℝ) + 2 ≠ 0 := by positivity
    have h3 : (n : ℝ) + 3 ≠ 0 := by positivity
    have h4 : (n : ℝ) + 4 ≠ 0 := by positivity
    field_simp
    ring
  simp_rw [hsimp]
  have hpart : ∀ N : ℕ, ∑ n ∈ Finset.range N, (12 / (((n : ℝ) + 3) * ((n : ℝ) + 4))) =
      4 - 12 / ((N : ℝ) + 3) := by
    intro N
    induction N with
    | zero => norm_num
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      have h3 : (N : ℝ) + 3 ≠ 0 := by positivity
      have h4 : (N : ℝ) + 4 ≠ 0 := by positivity
      field_simp
      ring
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun n => by positivity)]
  simp_rw [hpart]
  have hlim : Tendsto (fun N : ℕ => 12 / ((N : ℝ) + 3)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  simpa only [sub_zero] using tendsto_const_nhds.sub hlim

private abbrev ObsH : Type := lp (fun _ : ℕ => ℝ) 2

private def obsEv : ℕ → ℝ
  | 0 => 1
  | n + 1 => (obsPoint n : ℝ)

private lemma obsEv_mem (i : ℕ) : 0 ≤ obsEv i ∧ obsEv i ≤ 1 := by
  cases i with
  | zero => exact ⟨zero_le_one, le_rfl⟩
  | succ n => exact (obsPoint n).2

private lemma obsOp_memℓp (x : ObsH) : Memℓp (fun i => obsEv i * x i) 2 := by
  have hx := lp.memℓp x
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)] at hx ⊢
  refine hx.of_nonneg_of_le (fun i => by positivity) fun i => ?_
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, abs_mul, mul_pow]
  have hsq : |obsEv i| ^ 2 ≤ 1 := by
    rw [abs_of_nonneg (obsEv_mem i).1]
    nlinarith [(obsEv_mem i).1, (obsEv_mem i).2]
  nlinarith [sq_nonneg |x i|]

private def obsOpLM : ObsH →ₗ[ℝ] ObsH where
  toFun x := ⟨fun i => obsEv i * x i, obsOp_memℓp x⟩
  map_add' x y := by ext i; simp [mul_add]
  map_smul' c x := by ext i; simp [mul_left_comm]

private lemma obsOpLM_bound (x : ObsH) : ‖obsOpLM x‖ ≤ 1 * ‖x‖ := by
  rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine Summable.tsum_le_tsum (fun i => ?_) (lp.summable_inner _ _) (lp.summable_inner _ _)
  simp only [RCLike.inner_apply, conj_trivial]
  change (obsEv i * x i) * (obsEv i * x i) ≤ x i * x i
  have hsq : (obsEv i) ^ 2 ≤ 1 := by nlinarith [(obsEv_mem i).1, (obsEv_mem i).2]
  nlinarith [sq_nonneg (x i)]

private def obsOp : ObsH →L[ℝ] ObsH :=
  obsOpLM.mkContinuous 1 obsOpLM_bound

private lemma obsOp_apply (x : ObsH) (i : ℕ) : obsOp x i = obsEv i * x i := rfl

private lemma obsOp_iter (k : ℕ) (x : ObsH) (i : ℕ) : (obsOp^[k] x) i = (obsEv i) ^ k * x i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', obsOp_apply, ih, pow_succ', mul_assoc]

private lemma obsSingle_val (j i : ℕ) : (lp.single 2 j (1 : ℝ) : ObsH) i = if i = j then 1 else 0 := by
  rw [lp.single_apply]
  by_cases h : i = j
  · subst h; simp
  · simp [h]

private lemma obsSingle_norm (j : ℕ) : ‖(lp.single 2 j (1 : ℝ) : ObsH)‖ = 1 := by
  have hsq : ‖(lp.single 2 j (1 : ℝ) : ObsH)‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, lp.inner_single_left, obsSingle_val j j]
    simp
  nlinarith [norm_nonneg (lp.single 2 j (1 : ℝ) : ObsH)]

private def obsVac : ObsH := lp.single 2 0 (1 : ℝ)

private def obsVec : ObsH :=
  ⟨fun i : ℕ => match i with | 0 => 0 | n + 1 => Real.sqrt (obsWeight n), by
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
    rw [← summable_nat_add_iff 1]
    have heq : (fun n : ℕ => (Real.sqrt (obsWeight n)) ^ 2) = obsWeight := by
      funext n; exact Real.sq_sqrt (obsWeight_pos n).le
    rw [heq]
    exact hasSum_obsWeight.summable⟩

private lemma obsVec_zero : obsVec 0 = 0 := rfl

private lemma obsVec_succ (n : ℕ) : obsVec (n + 1) = Real.sqrt (obsWeight n) := rfl

theorem susceptibility_upgrade_obstruction :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (T : H →L[ℝ] H) (Ω ψ : H) (ν : Measure I01),
      Transfer.Block T Ω ∧
      ⟪ψ, Ω⟫ = 0 ∧ ‖ψ‖ = 1 ∧
      IsProbabilityMeasure ν ∧
      (∀ k : ℕ, moment ν k = ⟪ψ, T^[k] ψ⟫) ∧
      Susceptibility.Integrated T ψ 4 ∧
      (∫ x : I01, (1 - (x : ℝ))⁻¹ ∂ν) = 4 ∧
      rEdge ν = 1 ∧
      Tendsto (fun k : ℕ => Real.log ⟪ψ, T^[k] ψ⟫ / (k : ℝ)) atTop (𝓝 0) ∧
      (∀ Δ : ℝ, 0 < Δ → ¬ HasTransferGap T Ω Δ) := by
  have hB : Transfer.Block obsOp obsVac := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact obsSingle_norm 0
    · ext i; cases i with
      | zero => rw [obsOp_apply, obsVac, obsSingle_val]; simp [obsEv]
      | succ n => rw [obsOp_apply, obsVac, obsSingle_val]; simp
    · intro x y
      rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
      refine tsum_congr fun i => ?_
      simp only [RCLike.inner_apply, conj_trivial, obsOp_apply]
      ring
    · intro x
      rw [lp.inner_eq_tsum]
      refine tsum_nonneg fun i => ?_
      simp only [RCLike.inner_apply, conj_trivial, obsOp_apply]
      nlinarith [(obsEv_mem i).1, sq_nonneg (x i)]
    · intro x
      rw [← real_inner_self_eq_norm_sq, lp.inner_eq_tsum, lp.inner_eq_tsum]
      refine Summable.tsum_le_tsum (fun i => ?_) (lp.summable_inner _ _) (lp.summable_inner _ _)
      simp only [RCLike.inner_apply, conj_trivial, obsOp_apply]
      nlinarith [(obsEv_mem i).2, sq_nonneg (x i)]
  have hψ_orth : ⟪obsVec, obsVac⟫ = 0 := by
    rw [obsVac, lp.inner_single_right, obsVec_zero]; simp
  have hψ_inner_iter : ∀ k : ℕ, ⟪obsVec, obsOp^[k] obsVec⟫ =
      ∑' n : ℕ, obsWeight n * (obsPoint n : ℝ) ^ k := by
    intro k
    rw [lp.inner_eq_tsum]
    have hsum : Summable (fun i : ℕ => ⟪obsVec i, (obsOp^[k] obsVec) i⟫) :=
      lp.summable_inner obsVec (obsOp^[k] obsVec)
    rw [hsum.tsum_eq_zero_add]
    have h0 : ⟪obsVec 0, (obsOp^[k] obsVec) 0⟫ = 0 := by rw [obsVec_zero, inner_zero_left]
    rw [h0, zero_add]
    refine tsum_congr fun n => ?_
    simp only [RCLike.inner_apply, conj_trivial, obsOp_iter, obsVec_succ, obsEv]
    have hsq : Real.sqrt (obsWeight n) * Real.sqrt (obsWeight n) = obsWeight n :=
      Real.mul_self_sqrt (obsWeight_pos n).le
    calc ((obsPoint n : ℝ) ^ k * Real.sqrt (obsWeight n)) * Real.sqrt (obsWeight n)
        = (Real.sqrt (obsWeight n) * Real.sqrt (obsWeight n)) * (obsPoint n : ℝ) ^ k := by ring
      _ = obsWeight n * (obsPoint n : ℝ) ^ k := by rw [hsq]
  have hψ_norm_sq : ‖obsVec‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    have h0 := hψ_inner_iter 0
    simp only [Function.iterate_zero_apply, pow_zero, mul_one] at h0
    rw [h0, hasSum_obsWeight.tsum_eq]
  have hψ_norm : ‖obsVec‖ = 1 := by nlinarith [norm_nonneg obsVec]

  let ν : Measure I01 := Measure.sum (fun n : ℕ => ENNReal.ofReal (obsWeight n) • Measure.dirac (obsPoint n))
  have hν_prob : IsProbabilityMeasure ν := ⟨by
    simp only [ν, Measure.sum_apply _ MeasurableSet.univ, smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => (obsWeight_pos n).le) hasSum_obsWeight.summable,
      hasSum_obsWeight.tsum_eq, ENNReal.ofReal_one]⟩
  have hν_integral : ∀ (g : I01 → ℝ),
      ∫ x : I01, g x ∂ν = ∑' n : ℕ, obsWeight n * g (obsPoint n) := by
    intro g
    dsimp only [ν]
    rw [integral_sum_dirac (fun _ => ENNReal.ofReal_ne_top)]
    refine tsum_congr fun n => ?_
    rw [ENNReal.toReal_ofReal (obsWeight_pos n).le, smul_eq_mul]
  have hmom : ∀ k : ℕ, moment ν k = ⟪obsVec, obsOp^[k] obsVec⟫ := by
    intro k
    unfold moment
    rw [hψ_inner_iter k]
    exact hν_integral (fun x : I01 => (x : ℝ) ^ k)
  have hinteg : Susceptibility.Integrated obsOp obsVec 4 := by
    intro m
    rw [hψ_norm, one_pow, mul_one]
    simp_rw [hψ_inner_iter]
    have hsum_k : ∀ k : ℕ, Summable (fun n : ℕ => obsWeight n * (obsPoint n : ℝ) ^ k) := fun k =>
      hasSum_obsWeight.summable.of_nonneg_of_le
        (fun n => mul_nonneg (obsWeight_pos n).le (pow_nonneg (obsPoint n).2.1 k))
        (fun n => mul_le_of_le_one_right (obsWeight_pos n).le
          (pow_le_one₀ (obsPoint n).2.1 (obsPoint n).2.2))
    rw [← Summable.tsum_finsetSum (fun k _ => hsum_k k)]
    have hle : ∀ n : ℕ, ∑ k ∈ Finset.range m, obsWeight n * (obsPoint n : ℝ) ^ k ≤
        obsWeight n / (1 - (obsPoint n : ℝ)) := by
      intro n
      rw [← Finset.mul_sum, div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_left ?_ (obsWeight_pos n).le
      have hr1 : (obsPoint n : ℝ) < 1 := by
        unfold obsPoint
        dsimp only
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
        linarith
      rw [geom_sum_eq hr1.ne, ← neg_div_neg_eq, neg_sub, neg_sub, inv_eq_one_div]
      refine div_le_div_of_nonneg_right ?_ (sub_pos.mpr hr1).le
      linarith [pow_nonneg (obsPoint n).2.1 m]
    have hsum_range : Summable (fun n : ℕ => ∑ k ∈ Finset.range m, obsWeight n * (obsPoint n : ℝ) ^ k) := by
      clear hle
      induction m with
      | zero => simp [summable_zero]
      | succ m ih =>
        have hrew : (fun n : ℕ => ∑ k ∈ Finset.range (m + 1), obsWeight n * (obsPoint n : ℝ) ^ k) =
            fun n => (∑ k ∈ Finset.range m, obsWeight n * (obsPoint n : ℝ) ^ k) +
              obsWeight n * (obsPoint n : ℝ) ^ m := by
          funext n; exact Finset.sum_range_succ _ m
        rw [hrew]
        exact ih.add (hsum_k m)
    calc _ ≤ ∑' n : ℕ, obsWeight n / (1 - (obsPoint n : ℝ)) :=
          Summable.tsum_le_tsum hle hsum_range hasSum_obsWeight_div.summable
      _ = 4 := hasSum_obsWeight_div.tsum_eq
  have hinv_int : (∫ x : I01, (1 - (x : ℝ))⁻¹ ∂ν) = 4 := by
    rw [hν_integral (fun x : I01 => (1 - (x : ℝ))⁻¹)]
    simpa only [div_eq_mul_inv] using hasSum_obsWeight_div.tsum_eq
  have hrEdge : rEdge ν = 1 := by
    refine le_antisymm (rEdge_le_one ν) ?_
    by_contra hlt
    push Not at hlt
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
    have hpt_gt : rEdge ν < (obsPoint n : ℝ) := by
      unfold obsPoint; dsimp only
      have hle : 1 / ((n : ℝ) + 2) ≤ 1 / ((n : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      linarith
    have hmem : (obsPoint n : ℝ) ∈ edgeSet ν := by
      refine ⟨(obsPoint n).2, ?_⟩
      have hmeas : MeasurableSet { x : I01 | (obsPoint n : ℝ) ≤ (x : ℝ) } :=
        measurableSet_le measurable_const continuous_subtypeVal.measurable
      rw [Measure.sum_apply _ hmeas]
      have hle_tsum : (ENNReal.ofReal (obsWeight n) • Measure.dirac (obsPoint n))
            { x : I01 | (obsPoint n : ℝ) ≤ (x : ℝ) } ≤
          ∑' m : ℕ, (ENNReal.ofReal (obsWeight m) • Measure.dirac (obsPoint m))
            { x : I01 | (obsPoint n : ℝ) ≤ (x : ℝ) } :=
        le_tsum (fun m : ℕ => (ENNReal.ofReal (obsWeight m) • Measure.dirac (obsPoint m))
          { x : I01 | (obsPoint n : ℝ) ≤ (x : ℝ) }) n
      refine lt_of_lt_of_le ?_ hle_tsum
      simp only [smul_apply, Measure.dirac_apply' _ hmeas, Set.indicator_apply,
        Set.mem_ofPred_eq, le_rfl, ↓reduceIte, Pi.one_apply, smul_eq_mul, mul_one]
      exact ENNReal.ofReal_pos.mpr (obsWeight_pos n)
    exact hpt_gt.not_ge (le_csSup (bddAbove_edgeSet ν) hmem)
  have hlog_lim : Tendsto (fun k : ℕ => Real.log ⟪obsVec, obsOp^[k] obsVec⟫ / (k : ℝ)) atTop (𝓝 0) := by
    have h := tendsto_log_moment_div_eq_log_rEdge (ν := ν) (by rw [hrEdge]; norm_num)
    simp_rw [hmom, hrEdge, Real.log_one] at h
    exact h
  have hnogap : ∀ Δ : ℝ, 0 < Δ → ¬ HasTransferGap obsOp obsVac Δ := by
    intro Δ hΔ hgap
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hΔ)))
    let v : ObsH := lp.single 2 (n + 1) (1 : ℝ)
    have hv_orth : ⟪v, obsVac⟫ = 0 := by
      rw [obsVac, lp.inner_single_right, obsSingle_val]
      simp
    have hspec := hgap.2.2.2.2.2.2 v hv_orth
    have hv_norm : ‖v‖ ^ 2 = 1 := by rw [obsSingle_norm (n + 1), one_pow]
    have hv_inner : ⟪v, obsOp v⟫ = (obsPoint n : ℝ) := by
      rw [lp.inner_single_left, obsOp_apply, obsSingle_val (n + 1) (n + 1)]
      simp [obsEv]
    rw [hv_norm, mul_one, hv_inner] at hspec
    unfold obsPoint at hspec; dsimp only at hspec
    have hle : 1 / ((n : ℝ) + 2) ≤ 1 / ((n : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    linarith
  exact ⟨ObsH, inferInstance, inferInstance, inferInstance, obsOp, obsVac, obsVec, ν, hB, hψ_orth,
    hψ_norm, hν_prob, hmom, hinteg, hinv_int, hrEdge, hlog_lim, hnogap⟩

end StrategyCounterexamples

section SusceptibilityUpgrade

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {T : H →L[ℝ] H} {Ω : H}

theorem integrated_implies_no_atom_one (B : Transfer.Block T Ω) {ψ : H} {M : ℝ}
    (hInt : Susceptibility.Integrated T ψ M) {ν : Measure I01} [IsFiniteMeasure ν]
    (hmom : ∀ k : ℕ, moment ν k = ⟪ψ, T^[k] ψ⟫) :
    ν {⟨1, zero_le_one, le_rfl⟩} = 0 ∧
      (∀ k : ℕ, moment ν k ≤ M / ((k : ℝ) + 1) * ‖ψ‖ ^ 2) ∧
      Tendsto (moment ν) atTop (𝓝 0) := by
  have hdec : ∀ k : ℕ, moment ν k ≤ M / ((k : ℝ) + 1) * ‖ψ‖ ^ 2 := by
    intro k
    have hsum := hInt (k + 1)
    have hle : ∑ _j ∈ Finset.range (k + 1), ⟪ψ, T^[k] ψ⟫ ≤
        ∑ j ∈ Finset.range (k + 1), ⟪ψ, T^[j] ψ⟫ :=
      Finset.sum_le_sum fun j hj =>
        Susceptibility.decreasing B ψ (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
    have hmul : ((k : ℝ) + 1) * moment ν k ≤ M * ‖ψ‖ ^ 2 := by
      have h1 := hle.trans hsum
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
        ← hmom k] at h1
      exact h1
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  have htend : Tendsto (moment ν) atTop (𝓝 0) := by
    have hup : Tendsto (fun k : ℕ => M / ((k : ℝ) + 1) * ‖ψ‖ ^ 2) atTop (𝓝 0) := by
      simpa only [zero_mul] using
        (tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).mul_const (‖ψ‖ ^ 2)
    exact squeeze_zero (moment_nonneg ν) hdec hup
  have hatom : ν {⟨1, zero_le_one, le_rfl⟩} = 0 := by
    have hge : ∀ k : ℕ, (ν {⟨1, zero_le_one, le_rfl⟩}).toReal ≤ moment ν k := by
      intro k
      have h1 := moment_ge_of_lt_rEdge (ν := ν) (a := 1) zero_le_one k
      rw [one_pow, one_mul] at h1
      have hset : { x : I01 | (1 : ℝ) ≤ (x : ℝ) } = {⟨1, zero_le_one, le_rfl⟩} := by
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Subtype.ext_iff]
        exact ⟨fun hx => le_antisymm x.2.2 hx, fun hx => hx.ge⟩
      rwa [hset] at h1
    have hle0 : (ν {⟨1, zero_le_one, le_rfl⟩}).toReal ≤ 0 :=
      ge_of_tendsto htend (Filter.Eventually.of_forall hge)
    have h0 : (ν {⟨1, zero_le_one, le_rfl⟩}).toReal = 0 := le_antisymm hle0 ENNReal.toReal_nonneg
    exact (ENNReal.toReal_eq_zero_iff _).mp h0 |>.resolve_right (measure_ne_top ν _)
  exact ⟨hatom, hdec, htend⟩

theorem rEdge_le_of_propagated_integrated (B : Transfer.Block T Ω) {ψ : H} {M : ℝ}
    (hM : 1 ≤ M) (hprop : ∀ w : ℕ, Susceptibility.Integrated T (T^[w] ψ) M)
    {ν : Measure I01} [IsFiniteMeasure ν]
    (hmom : ∀ k : ℕ, moment ν k = ⟪ψ, T^[k] ψ⟫) :
    rEdge ν ≤ 1 - 1 / M := by
  have hdrop : ∀ w : ℕ, moment ν (2 * w + 1) ≤ (1 - 1 / M) * moment ν (2 * w) := by
    intro w
    have hdir := Susceptibility.dirichlet B (hprop w) 1
    simp only [Nat.cast_one, one_mul, sub_add_cancel, Function.iterate_one, inner_sub_right,
      real_inner_self_eq_norm_sq] at hdir
    rw [hmom (2 * w + 1), hmom (2 * w), Susceptibility.odd B, Susceptibility.even B]
    have hMpos : 0 < M := by linarith
    have h1 : (1 - 1 / M) * ‖T^[w] ψ‖ ^ 2 = ‖T^[w] ψ‖ ^ 2 - (1 / M) * ‖T^[w] ψ‖ ^ 2 := by ring
    rw [h1]
    have h2 : (1 / M) * ‖T^[w] ψ‖ ^ 2 ≤ ‖T^[w] ψ‖ ^ 2 - ⟪T^[w] ψ, T (T^[w] ψ)⟫ := by
      rw [one_div_mul_eq_div, div_le_iff₀ hMpos]; linarith
    linarith
  by_cases hM1 : M = 1
  · subst hM1
    have h1 := hdrop 0
    simp only [mul_zero, zero_add, div_one, sub_self, zero_mul] at h1
    have h0 : rEdge ν ≤ 0 := by
      by_contra hpos
      exact (moment_pos_of_rEdge_pos (lt_of_not_ge hpos) 1).not_ge h1
    linarith
  · have hR : 0 < 1 - 1 / M := by
      have hgt : 1 < M := lt_of_le_of_ne hM (Ne.symm hM1)
      have hlt : 1 / M < 1 := (div_lt_one (by linarith)).mpr hgt
      linarith
    refine rEdge_le_of_frequent_drop (ν := ν) hR (h := 1) one_pos ?_
    rw [Filter.frequently_atTop]
    intro N
    refine ⟨2 * N, by omega, ?_⟩
    simpa only [pow_one] using hdrop N

theorem rEdge_le_of_propagated_finite_block (B : Transfer.Block T Ω) {ψ : H}
    {b N : ℕ} (hb : 0 < b) (hN : 0 < N) {C : ℝ} (hC : 0 ≤ C) (hC_lt : C < 2 * (N : ℝ))
    (hfreq : ∃ᶠ w : ℕ in atTop,
      ∑ k ∈ Finset.range (2 * (b * N) + 1), ⟪T^[w] ψ, T^[k] (T^[w] ψ)⟫ ≤
        C * (b : ℝ) * ‖T^[w] ψ‖ ^ 2)
    {ν : Measure I01} [IsFiniteMeasure ν]
    (hmom : ∀ k : ℕ, moment ν k = ⟪ψ, T^[k] ψ⟫) :
    rEdge ν ≤ (C / (2 * (N : ℝ))) ^ (1 / ((2 * (b * N) : ℕ) : ℝ)) ∧
      (C / (2 * (N : ℝ))) ^ (1 / ((2 * (b * N) : ℕ) : ℝ)) < 1 := by
  have h2bN_pos : 0 < 2 * (b * N) := by positivity
  have h2N_pos : (0 : ℝ) < 2 * (N : ℝ) := by positivity
  have hratio_lt : C / (2 * (N : ℝ)) < 1 := (div_lt_one h2N_pos).mpr hC_lt
  have hratio_nn : 0 ≤ C / (2 * (N : ℝ)) := div_nonneg hC h2N_pos.le
  have hexp_pos : (0 : ℝ) < 1 / ((2 * (b * N) : ℕ) : ℝ) := by positivity
  have hrpow_lt : (C / (2 * (N : ℝ))) ^ (1 / ((2 * (b * N) : ℕ) : ℝ)) < 1 :=
    Real.rpow_lt_one hratio_nn hratio_lt hexp_pos
  refine ⟨?_, hrpow_lt⟩
  have hdrop_w : ∀ w : ℕ,
      (∑ k ∈ Finset.range (2 * (b * N) + 1), ⟪T^[w] ψ, T^[k] (T^[w] ψ)⟫ ≤
        C * (b : ℝ) * ‖T^[w] ψ‖ ^ 2) →
      moment ν (2 * w + 2 * (b * N)) ≤ (C / (2 * (N : ℝ))) * moment ν (2 * w) := by
    intro w hsum
    have hfb := (Susceptibility.finite_block B hb hN hC hsum).2
    rw [Susceptibility.telescope, sub_sub_cancel] at hfb
    have hsq : ‖T^[b * N] (T^[w] ψ)‖ ^ 2 ≤ (C / (2 * (N : ℝ))) * ‖T^[w] ψ‖ ^ 2 := by
      have h1 : ‖T^[b * N] (T^[w] ψ)‖ ^ 2 ≤ (Real.sqrt (C / (2 * (N : ℝ))) * ‖T^[w] ψ‖) ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mpr hfb
      rw [mul_pow, Real.sq_sqrt hratio_nn] at h1
      exact h1
    rw [hmom (2 * w + 2 * (b * N)), hmom (2 * w), Susceptibility.even B]
    have hiter : ⟪ψ, T^[2 * w + 2 * (b * N)] ψ⟫ = ‖T^[b * N] (T^[w] ψ)‖ ^ 2 := by
      rw [show 2 * w + 2 * (b * N) = 2 * (b * N + w) by omega, Susceptibility.even B,
        Function.iterate_add_apply]
    rw [hiter]
    exact hsq
  by_cases hC0 : C = 0
  · subst hC0
    obtain ⟨w, _, hw⟩ := frequently_atTop.mp hfreq 0
    have hd := hdrop_w w hw
    simp only [zero_div, zero_mul] at hd
    have hr0 : rEdge ν ≤ 0 := by
      by_contra hpos
      exact (moment_pos_of_rEdge_pos (lt_of_not_ge hpos) (2 * w + 2 * (b * N))).not_ge hd
    have hz : (0 : ℝ) ^ (1 / ((2 * (b * N) : ℕ) : ℝ)) = 0 := Real.zero_rpow hexp_pos.ne'
    rw [zero_div, hz]
    exact hr0
  · have hCpos : 0 < C := lt_of_le_of_ne hC (Ne.symm hC0)
    have hratio_pos : 0 < C / (2 * (N : ℝ)) := div_pos hCpos h2N_pos
    set R : ℝ := (C / (2 * (N : ℝ))) ^ (1 / ((2 * (b * N) : ℕ) : ℝ))
    have hRpos : 0 < R := Real.rpow_pos_of_pos hratio_pos _
    have hRpow : R ^ (2 * (b * N)) = C / (2 * (N : ℝ)) := by
      dsimp only [R]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hratio_pos.le,
        one_div_mul_cancel (Nat.cast_ne_zero.mpr h2bN_pos.ne'), Real.rpow_one]
    refine rEdge_le_of_frequent_drop (ν := ν) hRpos h2bN_pos ?_
    rw [Filter.frequently_atTop]
    intro M
    obtain ⟨w, hwM, hsum⟩ := frequently_atTop.mp hfreq M
    refine ⟨2 * w, by omega, ?_⟩
    rw [hRpow]
    exact hdrop_w w hsum

theorem hasTransferGap_of_total_propagated_susceptibility [CompleteSpace H]
    (B : Transfer.Block T Ω) {P : Set H} (hP : Dense (Submodule.span ℝ P : Set H))
    {M : ℝ} (hM : 1 < M)
    (hprop : ∀ x ∈ P, ∀ w : ℕ, Susceptibility.Integrated T (T^[w] (Transfer.center Ω x)) M) :
    HasTransferGap T Ω (-Real.log (1 - 1 / M)) := by
  have h1 : 0 < 1 - 1 / M := by
    have : 1 / M < 1 := (div_lt_one (by linarith)).mpr hM
    linarith
  have h2 : 1 - 1 / M < 1 := by
    have : 0 < 1 / M := div_pos one_pos (by linarith)
    linarith
  have hΔ : 0 < -Real.log (1 - 1 / M) := neg_pos.mpr (Real.log_neg h1 h2)
  rw [hasTransferGap_iff_total_rEdge B hP]
  refine ⟨hΔ, fun x hx ν hfin hmom => ?_⟩
  rw [neg_neg, Real.exp_log h1]
  exact rEdge_le_of_propagated_integrated B hM.le (hprop x hx) hmom

end SusceptibilityUpgrade

end YMMassGap.PlaquetteDecay
end
