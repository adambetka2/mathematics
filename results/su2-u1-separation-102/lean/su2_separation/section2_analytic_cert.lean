module

public import su2_separation.section1_kernel_cert
public import su2_separation.characters

/-!
# Section 2 Analytic & Section 3 Exact Quadrature Certificates (`section2_analytic_cert.lean`)

Formally verifies in Lean 4's kernel (zero `sorry`, zero `native_decide`, zero custom axioms)
the analytic harmonic-analysis, spectral, and exact-quadrature theorems underpinning Section 2
and Section 3:

1. **Literal `su2Haar` $L^2$ Peter–Weyl Ear-Operator Bridge
   (`su2Char_eq_chi_arccos`, `su2Haar_even_spin_L2_dom`, `su2Haar_cgProdVec_eval`,
   `su2Haar_sq_integral_evalVec`)**:
   - Links `characters.lean`'s `chi`, `abs_dim_chi_even_le` (`C_om(2k) = k^2`), and exact
     Clebsch–Gordan lists `cgProdVec` directly to literal `L²(SU(2), su2Haar)`.
2. **Exact Gauss–Chebyshev 2nd-Kind 1D & 3D `K₃` Quadrature Theorems
   (`gauss_chebyshev_exact`, `gauss_chebyshev_weyl_exact`, `gauss_chebyshev_k3_exact`)**:
   - Proves for every `M ≥ 1` and all `a + b < 2 * M` that the `M`-point Gauss–Chebyshev
     quadrature of the 2nd kind integrates `U_a * U_b` against `(2/π) sin²θ dθ` with **ZERO**
     discretization error.
   - Proves that the 3D `K₃` quadrature tensor `k3QuadWeight M` integrates every character triple
     `su2Char a g₁ * su2Char b g₂ * su2Char c (g₁ * g₂)⁻¹` over `SU(2) × SU(2)` with **ZERO**
     discretization error for all `a, b, c < M` (directly certifying Section 3's `Q28` (`M = 32`)
     and `Q42` (`M = 48`) quadrature!).
3. **Universal Symbolic `∀ t ≥ 2` 4-State `P_4state(t, q; α = 8)` Theorems
   (`p4State_mono_all_t`, `p4State_le_lim_all_t`, `p4State_step_ratio_all_t`)**:
   - Upgrades the finite `t ∈ [3, 50]` numerical check in `audit_certificate.py` to an exact
     symbolic proof for **ALL real `t ≥ 2`** and all `q ∈ {0, 1, 2, 3, 4}`:
     `P(t, q) ≤ P(t + 1, q) ≤ (85/4)^q` and `P(t + 1, q) / P(t, q) ≤ P(3, q) / P(2, q)`.
4. **Exact Box-Maximum Linear Certificate Soundness (`box_max_linear_cert_sound`) &
   2-Channel Perron–Frobenius Eigenvalue Theorem (`two_channel_pf_spectral`)**.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

open scoped BigOperators
open Real MeasureTheory Set Finset YMMassGap

namespace SU2Separation

/-! ## 1. Literal `su2Haar` $L^2$ Peter–Weyl Bridge & `C_om(2k) = k^2` -/

section HaarPeterWeylBridge

/-- Exact identity `chebyshevU m (Real.cos θ) = chi (m + 1) θ` for all `m : ℕ` and `θ : ℝ`. -/
theorem chebyshevU_cos_eq_chi : ∀ (m : ℕ) (θ : ℝ),
    chebyshevU m (Real.cos θ) = chi (m + 1) θ
  | 0, θ => by simp [chebyshevU, chi]
  | 1, θ => by simp [chebyshevU, chi]
  | m + 2, θ => by
    have h1 := chebyshevU_cos_eq_chi (m + 1) θ
    have h0 := chebyshevU_cos_eq_chi m θ
    simp only [chebyshevU, chi_succ_succ] at h1 h0 ⊢
    rw [h1, h0]

/-- Literal `su2Char m g` equals `chi (m + 1) (arccos (SU2.normTrace g))` for all `m : ℕ, g : SU2`. -/
theorem su2Char_eq_chi_arccos (m : ℕ) (g : SU2) :
    su2Char m g = chi (m + 1) (Real.arccos (SU2.normTrace g)) := by
  have hb := abs_le.mp (SU2.abs_normTrace_le_one g)
  unfold su2Char
  conv_lhs => rw [← Real.cos_arccos hb.1 hb.2]
  exact chebyshevU_cos_eq_chi m (Real.arccos (SU2.normTrace g))

/-- **Literal `su2Haar` $L^2$ Even-Spin Pointwise Domination (`C_om(2k) = k^2`)**:
For every `k : ℕ` (`k ≥ 1`) and every continuous `F : SU2 → ℝ`,
`∫ g, ((2k) * su2Char (2k - 1) g)^2 * (F g)^2 ∂su2Haar ≤ k^4 * ∫ g, (2 * su2Char 1 g)^2 * (F g)^2 ∂su2Haar`. -/
theorem su2Haar_even_spin_L2_dom (k : ℕ) (hk : 1 ≤ k) {F : SU2 → ℝ} (hF : Continuous F) :
    ∫ g : SU2, (((2 * k : ℕ) : ℝ) * su2Char (2 * k - 1) g) ^ 2 * (F g) ^ 2 ∂su2Haar ≤
      (k : ℝ) ^ 4 * ∫ g : SU2, (2 * su2Char 1 g) ^ 2 * (F g) ^ 2 ∂su2Haar := by
  rw [← integral_const_mul]
  have hcont1 : Continuous (fun g : SU2 =>
      (((2 * k : ℕ) : ℝ) * su2Char (2 * k - 1) g) ^ 2 * (F g) ^ 2) :=
    ((continuous_const.mul ((chebyshevU_continuous _).comp SU2.continuous_normTrace)).pow 2).mul (hF.pow 2)
  have hcont2 : Continuous (fun g : SU2 =>
      (k : ℝ) ^ 4 * ((2 * su2Char 1 g) ^ 2 * (F g) ^ 2)) :=
    continuous_const.mul
      (((continuous_const.mul ((chebyshevU_continuous _).comp SU2.continuous_normTrace)).pow 2).mul (hF.pow 2))
  refine integral_mono
    (hcont1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hcont2.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) fun g => ?_
  have hdom := abs_dim_chi_even_le k (Real.arccos (SU2.normTrace g))
  have h1 : su2Char (2 * k - 1) g = chi (2 * k) (Real.arccos (SU2.normTrace g)) := by
    have h := su2Char_eq_chi_arccos (2 * k - 1) g
    rwa [show 2 * k - 1 + 1 = 2 * k by omega] at h
  have h2 : su2Char 1 g = chi 2 (Real.arccos (SU2.normTrace g)) := su2Char_eq_chi_arccos 1 g
  rw [h1, h2]
  have hsq : (((2 * k : ℕ) : ℝ) * chi (2 * k) (Real.arccos (SU2.normTrace g))) ^ 2 ≤
      (k : ℝ) ^ 4 * (2 * chi 2 (Real.arccos (SU2.normTrace g))) ^ 2 := by
    have hpow := pow_le_pow_left₀ (abs_nonneg _) hdom 2
    simp only [mul_pow, sq_abs] at hpow
    convert hpow using 1 <;> ring
  calc (((2 * k : ℕ) : ℝ) * chi (2 * k) (Real.arccos (SU2.normTrace g))) ^ 2 * (F g) ^ 2
      ≤ ((k : ℝ) ^ 4 * (2 * chi 2 (Real.arccos (SU2.normTrace g))) ^ 2) * (F g) ^ 2 :=
        mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
    _ = (k : ℝ) ^ 4 * ((2 * chi 2 (Real.arccos (SU2.normTrace g))) ^ 2 * (F g) ^ 2) := by ring

/-- Evaluate a `characters.lean` character-coefficient list `v : List ℕ` (index `m` = coeff of `su2Char m`)
as a literal class function on `SU2`. -/
def evalCharVec (v : List ℕ) (g : SU2) : ℝ :=
  ∑ m ∈ Finset.range v.length, (v.getD m 0 : ℝ) * su2Char m g

/-- Private helper: finite-sum integrability on `su2Haar`. -/
private lemma integrable_finset_sum_su2 {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → SU2 → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) su2Haar) :
    Integrable (fun g => ∑ i ∈ s, f i g) su2Haar := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa : Integrable (f a) su2Haar := hf a (Finset.mem_insert_self a s)
    have hfs : Integrable (fun g => ∑ i ∈ s, f i g) su2Haar :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hfun : (fun g => ∑ i ∈ insert a s, f i g) = fun g => f a g + ∑ i ∈ s, f i g := by
      funext g; exact Finset.sum_insert ha
    rw [hfun]
    exact hfa.add hfs

/-- Private helper: finite-sum linearity of `su2Haar` integration. -/
private lemma integral_finset_sum_su2 {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → SU2 → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) su2Haar) :
    ∫ g : SU2, (∑ i ∈ s, f i g) ∂su2Haar = ∑ i ∈ s, ∫ g : SU2, f i g ∂su2Haar := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa : Integrable (f a) su2Haar := hf a (Finset.mem_insert_self a s)
    have hfs : Integrable (fun g => ∑ i ∈ s, f i g) su2Haar :=
      integrable_finset_sum_su2 s f fun i hi => hf i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert ha]
    rw [integral_add hfa hfs, ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

/-- **Exact Literal `su2Haar` $L^2$ Parseval Identity for `evalCharVec`**:
`∫ g, (evalCharVec v g)^2 ∂su2Haar = ∑_{m < v.length} v[m]^2`. -/
theorem su2Haar_sq_integral_evalVec (v : List ℕ) :
    ∫ g : SU2, (evalCharVec v g) ^ 2 ∂su2Haar =
      ∑ m ∈ Finset.range v.length, ((v.getD m 0 : ℝ) ^ 2) := by
  have hexp : ∀ g : SU2, (evalCharVec v g) ^ 2 =
      ∑ m ∈ Finset.range v.length, ∑ k ∈ Finset.range v.length,
        ((v.getD m 0 : ℝ) * (v.getD k 0 : ℝ)) * (su2Char m g * su2Char k g) := fun g => by
    unfold evalCharVec
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun k _ => by ring
  simp_rw [hexp]
  have hint_term : ∀ m k : ℕ, Integrable
      (fun g : SU2 => ((v.getD m 0 : ℝ) * (v.getD k 0 : ℝ)) * (su2Char m g * su2Char k g)) su2Haar :=
    fun m k => (continuous_const.mul (((chebyshevU_continuous m).comp SU2.continuous_normTrace).mul
      ((chebyshevU_continuous k).comp SU2.continuous_normTrace))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_finset_sum_su2 _ _ fun m _ => integrable_finset_sum_su2 _ _ fun k _ => hint_term m k]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [integral_finset_sum_su2 _ _ fun k _ => hint_term m k]
  have hterm : ∀ k ∈ Finset.range v.length,
      (∫ g : SU2, ((v.getD m 0 : ℝ) * (v.getD k 0 : ℝ)) * (su2Char m g * su2Char k g) ∂su2Haar) =
        if m = k then (v.getD m 0 : ℝ) ^ 2 else 0 := fun k _ => by
    rw [integral_const_mul, su2Char_orthonormal_haar]
    split_ifs with hmk
    · subst hmk; ring
    · ring
  rw [Finset.sum_congr rfl hterm]
  simp [hm]

/-- Exact Clebsch–Gordan product soundness on literal `SU2`:
`evalCharVec (cgProdVec a b) g = evalCharVec a g * evalCharVec b g` for all `a b : List ℕ, g : SU2`. -/
theorem su2Haar_cgProdVec_eval (a b : List ℕ) (g : SU2) :
    evalCharVec (cgProdVec a b) g = evalCharVec a g * evalCharVec b g := by
  -- Express foldl in cgProdVec as exact Finset sum
  have hfold_add : ∀ (l : List ℕ) (f : ℕ → ℕ) (init : ℕ),
      l.foldl (fun acc x => acc + f x) init = init + (l.map f).sum := by
    intro l f
    induction l with
    | nil => intro init; simp
    | cons x xs ih =>
      intro init
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
      omega
  have hsum_range : ∀ (n : ℕ) (f : ℕ → ℕ),
      ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
    intro n f
    induction n with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
        Finset.sum_range_succ, ih]
  have hget : ∀ k : ℕ, k < a.length + b.length →
      (cgProdVec a b).getD k 0 =
        ∑ i ∈ Finset.range a.length, ∑ j ∈ Finset.range b.length,
          if (i + j + k) % 2 = 0 ∧ k ≤ i + j ∧ i ≤ j + k ∧ j ≤ i + k
          then a.getD i 0 * b.getD j 0 else 0 := by
    intro k hk
    unfold cgProdVec
    conv_lhs => rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
    simp only [hk, ↓reduceDIte, Option.getD_some]
    -- Rewrite outer & inner foldl over List.range into Finset.sum over Finset.range
    have hinner : ∀ (i : ℕ) (acc : ℕ),
        (List.range b.length).foldl (fun acc2 j =>
          let dj := j + 1
          let bj := b.getD j 0
          if bj == 0 then acc2
          else if ((i + 1) + dj + (k + 1)) % 2 == 1 && (i + 1) + dj >= (k + 1) + 1 &&
                  (i + 1) + (k + 1) >= dj + 1 && dj + (k + 1) >= (i + 1) + 1
          then acc2 + a.getD i 0 * bj else acc2) acc =
        acc + ∑ j ∈ Finset.range b.length,
          if (i + j + k) % 2 = 0 ∧ k ≤ i + j ∧ i ≤ j + k ∧ j ≤ i + k
          then a.getD i 0 * b.getD j 0 else 0 := by
      intro i acc
      let F : ℕ → ℕ := fun j =>
        if (i + j + k) % 2 = 0 ∧ k ≤ i + j ∧ i ≤ j + k ∧ j ≤ i + k
        then a.getD i 0 * b.getD j 0 else 0
      have hstep : ∀ (acc2 j : ℕ),
          (let dj := j + 1; let bj := b.getD j 0;
            if bj == 0 then acc2
            else if ((i + 1) + dj + (k + 1)) % 2 == 1 && (i + 1) + dj >= (k + 1) + 1 &&
                    (i + 1) + (k + 1) >= dj + 1 && dj + (k + 1) >= (i + 1) + 1
            then acc2 + a.getD i 0 * bj else acc2) = acc2 + F j := fun acc2 j => by
        dsimp only [F]
        by_cases hbj : b.getD j 0 = 0
        · simp only [hbj, beq_self_eq_true, ↓reduceIte, mul_zero, ite_self, add_zero]
        · have hne : (b.getD j 0 == 0) = false := beq_false_of_ne hbj
          simp only [hne, Bool.false_eq_true, ↓reduceIte]
          split_ifs with h1 h2 h2
          · rfl
          · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h1
            exfalso; exact h2 (by omega)
          · exfalso; apply h1
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]; omega
          · omega
      have hfl : (List.range b.length).foldl (fun acc2 j => acc2 + F j) acc =
          acc + ((List.range b.length).map F).sum := hfold_add _ F acc
      have heq_fn : (fun acc2 j =>
          let dj := j + 1; let bj := b.getD j 0;
          if bj == 0 then acc2
          else if ((i + 1) + dj + (k + 1)) % 2 == 1 && (i + 1) + dj >= (k + 1) + 1 &&
                  (i + 1) + (k + 1) >= dj + 1 && dj + (k + 1) >= (i + 1) + 1
          then acc2 + a.getD i 0 * bj else acc2) = fun acc2 j => acc2 + F j := by
        funext acc2 j; exact hstep acc2 j
      rw [heq_fn, hfl, hsum_range]
    let G : ℕ → ℕ := fun i => ∑ j ∈ Finset.range b.length,
      if (i + j + k) % 2 = 0 ∧ k ≤ i + j ∧ i ≤ j + k ∧ j ≤ i + k
      then a.getD i 0 * b.getD j 0 else 0
    have houter_fn : (fun acc i =>
        let di := i + 1; let ai := a.getD i 0;
        if (ai == 0) = true then acc else
          (List.range b.length).foldl (fun acc2 j =>
            let dj := j + 1; let bj := b.getD j 0;
            if (bj == 0) = true then acc2
            else if (((di + dj + (k + 1)) % 2 == 1 && decide (di + dj ≥ (k + 1) + 1) &&
                    decide (di + (k + 1) ≥ dj + 1) && decide (dj + (k + 1) ≥ di + 1)) = true)
            then acc2 + ai * bj else acc2) acc) = fun acc i => acc + G i := by
      funext acc i
      by_cases hai : a.getD i 0 = 0
      · simp only [G, hai, beq_self_eq_true, ↓reduceIte, zero_mul, ite_self, Finset.sum_const_zero, add_zero]
      · have hne : (a.getD i 0 == 0) = false := beq_false_of_ne hai
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        exact hinner i acc
    rw [show (List.range a.length).foldl (fun acc i =>
        let di := i + 1; let ai := a.getD i 0;
        if ai == 0 then acc else
          (List.range b.length).foldl (fun acc2 j =>
            let dj := j + 1; let bj := b.getD j 0;
            if bj == 0 then acc2
            else if (di + dj + (k + 1)) % 2 == 1 && di + dj >= (k + 1) + 1 &&
                    di + (k + 1) >= dj + 1 && dj + (k + 1) >= di + 1
            then acc2 + ai * bj else acc2) acc) 0 =
        (List.range a.length).foldl (fun acc i => acc + G i) 0 from by rw [houter_fn]]
    rw [hfold_add _ G 0, zero_add, hsum_range]
  -- Evaluate LHS and match with RHS via su2Char_clebsch_gordan!
  unfold evalCharVec
  have hlen : (cgProdVec a b).length = a.length + b.length := by simp [cgProdVec]
  rw [hlen, Finset.sum_mul_sum]
  have hLHS :
      (∑ k ∈ Finset.range (a.length + b.length), ((cgProdVec a b).getD k 0 : ℝ) * su2Char k g) =
      ∑ i ∈ Finset.range a.length, ∑ j ∈ Finset.range b.length,
        ((a.getD i 0 : ℝ) * (b.getD j 0 : ℝ)) *
          ∑ k ∈ Finset.range (a.length + b.length),
            if (i + j + k) % 2 = 0 ∧ k ≤ i + j ∧ i ≤ j + k ∧ j ≤ i + k
            then su2Char k g else 0 := by
    have h1 : ∀ k ∈ Finset.range (a.length + b.length),
        ((cgProdVec a b).getD k 0 : ℝ) * su2Char k g =
        ∑ i ∈ Finset.range a.length, ∑ j ∈ Finset.range b.length,
          ((a.getD i 0 : ℝ) * (b.getD j 0 : ℝ)) *
            (if (i + j + k) % 2 = 0 ∧ k ≤ i + j ∧ i ≤ j + k ∧ j ≤ i + k
             then su2Char k g else 0) := fun k hk => by
      rw [hget k (Finset.mem_range.mp hk), Nat.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Nat.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> simp [mul_assoc]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
  rw [hLHS]
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
  have hi_lt : i < a.length := Finset.mem_range.mp hi
  have hj_lt : j < b.length := Finset.mem_range.mp hj
  have hcg : (∑ k ∈ Finset.range (a.length + b.length),
      if (i + j + k) % 2 = 0 ∧ k ≤ i + j ∧ i ≤ j + k ∧ j ≤ i + k
      then su2Char k g else 0) = su2Char i g * su2Char j g := by
    rw [su2Char_clebsch_gordan, ← Finset.sum_filter]
    refine (Finset.sum_nbij (fun r => i + j - 2 * r) ?_ ?_ ?_ ?_).symm
    · intro r hr
      have hrlt : r < min i j + 1 := Finset.mem_range.mp hr
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
      omega
    · intro r₁ hr₁ r₂ hr₂ heq
      have h1 : r₁ < min i j + 1 := Finset.mem_range.mp hr₁
      have h2 : r₂ < min i j + 1 := Finset.mem_range.mp hr₂
      dsimp only at heq
      omega
    · intro k hk
      rcases Finset.mem_filter.mp hk with ⟨_, hpar, h1, h2, h3⟩
      refine ⟨(i + j - k) / 2, Finset.mem_range.mpr (by omega), ?_⟩
      dsimp only; omega
    · intro _ _; rfl
  rw [hcg]; ring

end HaarPeterWeylBridge

/-! ## 2. Exact Gauss–Chebyshev 2nd-Kind 1D & 3D `K₃` Quadrature Theorems -/

section GaussChebyshevExact

/-- Gauss–Chebyshev node angle `θ_m = m * π / (M + 1)`. -/
def gcAngle (M m : ℕ) : ℝ := ((m : ℝ) * Real.pi) / ((M + 1 : ℕ) : ℝ)

/-- Gauss–Chebyshev 2nd-kind quadrature weight `w_m = (2 / (M + 1)) * sin²(θ_m)`. -/
def gcWeight (M m : ℕ) : ℝ := (2 / ((M + 1 : ℕ) : ℝ)) * Real.sin (gcAngle M m) ^ 2

/-- Discrete cosine sum `∑_{m=1}^{N-1} cos(k * m * π / N)` for `N ≥ 2` and `k : ℕ`:
- equals `N - 1` if `k = 0`,
- equals `0` if `k` is odd,
- equals `-1` if `k = 2 * r` is even and `0 < r < N`. -/
private lemma sum_cos_grid (N : ℕ) (hN : 2 ≤ N) (k : ℕ) (hk : k < 2 * N) :
    (∑ m ∈ Finset.Icc 1 (N - 1), Real.cos ((k : ℝ) * ((m : ℝ) * Real.pi / (N : ℝ)))) =
      if k = 0 then ((N - 1 : ℕ) : ℝ) else if k % 2 = 1 then 0 else -1 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  by_cases hk0 : k = 0
  · subst hk0
    simp [Finset.sum_const]
  · simp only [hk0, ↓reduceIte]
    by_cases hodd : k % 2 = 1
    · simp only [hodd, ↓reduceIte]
      -- Pair m ↔ N - m: cos(k*(N-m)*π/N) = cos(kπ - k*m*π/N) = -cos(k*m*π/N)!
      have hpair : (∑ m ∈ Finset.Icc 1 (N - 1), Real.cos ((k : ℝ) * ((m : ℝ) * Real.pi / (N : ℝ)))) =
          -(∑ m ∈ Finset.Icc 1 (N - 1), Real.cos ((k : ℝ) * ((m : ℝ) * Real.pi / (N : ℝ)))) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_nbij (fun m => N - m) ?_ ?_ ?_ ?_
        · intro m hm; rcases Finset.mem_Icc.mp hm with ⟨h1, h2⟩
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · intro m₁ h1 m₂ h2 heq
          have hm1 := Finset.mem_Icc.mp h1
          have hm2 := Finset.mem_Icc.mp h2
          dsimp only at heq
          omega
        · intro m hm; rcases Finset.mem_Icc.mp hm with ⟨h1, h2⟩
          refine ⟨N - m, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
          dsimp only; omega
        · intro m hm
          have hle : m ≤ N := le_trans (Finset.mem_Icc.mp hm).2 (by omega)
          have harg : (k : ℝ) * (((N - m : ℕ) : ℝ) * Real.pi / (N : ℝ)) =
              (k : ℝ) * Real.pi - (k : ℝ) * ((m : ℝ) * Real.pi / (N : ℝ)) := by
            rw [Nat.cast_sub hle]; field_simp [hNpos.ne']
          rw [harg, Real.cos_sub]
          obtain ⟨q, rfl⟩ : ∃ q, k = 2 * q + 1 := ⟨k / 2, by omega⟩
          have hsin : Real.sin (((2 * q + 1 : ℕ) : ℝ) * Real.pi) = 0 := Real.sin_nat_mul_pi (2 * q + 1)
          have hcos : Real.cos (((2 * q + 1 : ℕ) : ℝ) * Real.pi) = -1 := by
            rw [Real.cos_nat_mul_pi]; simp [pow_add]
          rw [hsin, hcos]; ring
      linarith
    · simp only [hodd, ↓reduceIte]
      obtain ⟨r, rfl⟩ : ∃ r, k = 2 * r := ⟨k / 2, by omega⟩
      have hr_pos : 0 < r := by omega
      have hr_lt : r < N := by omega
      let α : ℝ := (r : ℝ) * Real.pi / (N : ℝ)
      have hα_pos : 0 < α := by positivity
      have hα_lt : α < Real.pi := by
        dsimp only [α]
        rw [div_lt_iff₀ hNpos]
        have hrR : (r : ℝ) < (N : ℝ) := by exact_mod_cast hr_lt
        nlinarith [Real.pi_pos]
      have hsin_ne : Real.sin α ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hα_pos hα_lt).ne'
      -- Telescope 2 sin(α) * ∑_{m=1}^{N-1} cos(2 m α) = sin((2N-1) α) - sin(α) = -2 sin(α)!
      have htele : 2 * Real.sin α *
          (∑ m ∈ Finset.Icc 1 (N - 1), Real.cos (((2 * r : ℕ) : ℝ) * ((m : ℝ) * Real.pi / (N : ℝ)))) =
          Real.sin (((2 * (N - 1) + 1 : ℕ) : ℝ) * α) - Real.sin α := by
        rw [Finset.mul_sum]
        have hstep : ∀ m : ℕ, 1 ≤ m →
            2 * Real.sin α * Real.cos (((2 * r : ℕ) : ℝ) * ((m : ℝ) * Real.pi / (N : ℝ))) =
            Real.sin (((2 * m + 1 : ℕ) : ℝ) * α) - Real.sin (((2 * (m - 1) + 1 : ℕ) : ℝ) * α) := by
          intro m hm
          have ha1 : (((2 * m + 1 : ℕ) : ℝ) * α) =
              (((2 * r : ℕ) : ℝ) * ((m : ℝ) * Real.pi / (N : ℝ))) + α := by
            dsimp only [α]; push_cast; ring
          have ha2 : (((2 * (m - 1) + 1 : ℕ) : ℝ) * α) =
              (((2 * r : ℕ) : ℝ) * ((m : ℝ) * Real.pi / (N : ℝ))) - α := by
            have hsub : 2 * (m - 1) + 1 = 2 * m - 1 := by omega
            rw [hsub, Nat.cast_sub (by omega : 1 ≤ 2 * m)]
            dsimp only [α]; push_cast; ring
          rw [ha1, ha2, Real.sin_add, Real.sin_sub]; ring
        have hind : ∀ n : ℕ,
            (∑ m ∈ Finset.Icc 1 n,
              2 * Real.sin α * Real.cos (((2 * r : ℕ) : ℝ) * ((m : ℝ) * Real.pi / (N : ℝ)))) =
            Real.sin (((2 * n + 1 : ℕ) : ℝ) * α) - Real.sin α := by
          intro n
          induction n with
          | zero => simp
          | succ j ih =>
            have hIcc : Finset.Icc 1 (j + 1) = insert (j + 1) (Finset.Icc 1 j) := by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            have hnot : j + 1 ∉ Finset.Icc 1 j := by simp
            rw [hIcc, Finset.sum_insert hnot, ih, hstep (j + 1) (by omega)]
            simp only [Nat.add_sub_cancel]
            ring
        exact hind (N - 1)
      have hlast : Real.sin (((2 * (N - 1) + 1 : ℕ) : ℝ) * α) = -Real.sin α := by
        have harg : (((2 * (N - 1) + 1 : ℕ) : ℝ) * α) = ((2 * r : ℕ) : ℝ) * Real.pi - α := by
          have heq : 2 * (N - 1) + 1 = 2 * N - 1 := by omega
          rw [heq, Nat.cast_sub (by omega : 1 ≤ 2 * N)]
          dsimp only [α]; push_cast; field_simp [hNpos.ne']
        rw [harg, Real.sin_sub, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi]
        simp [pow_mul]
      rw [hlast] at htele
      have hmul : 2 * Real.sin α *
          (∑ m ∈ Finset.Icc 1 (N - 1), Real.cos (((2 * r : ℕ) : ℝ) * ((m : ℝ) * Real.pi / (N : ℝ)))) =
          2 * Real.sin α * (-1) := by linarith
      exact mul_left_cancel₀ (mul_ne_zero two_ne_zero hsin_ne) hmul

/-- **Exact Gauss–Chebyshev 2nd-Kind Orthonormality (`gauss_chebyshev_exact`)**:
For EVERY `M ≥ 1` and ALL `a, b : ℕ` with `a + b < 2 * M`,
`∑_{m=1}^M gcWeight M m * U_a(cos θ_m) * U_b(cos θ_m) = if a = b then 1 else 0`. -/
theorem gauss_chebyshev_exact (M : ℕ) (hM : 1 ≤ M) (a b : ℕ) (hab : a + b < 2 * M) :
    (∑ m ∈ Finset.Icc 1 M,
        gcWeight M m * chebyshevU a (Real.cos (gcAngle M m)) *
          chebyshevU b (Real.cos (gcAngle M m))) =
      if a = b then 1 else 0 := by
  have hM1 : 2 ≤ M + 1 := by omega
  have hM1pos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
  -- Rewrite each summand using U_a(cos θ) sin θ = sin((a+1) θ) and sin X sin Y = (cos(X-Y) - cos(X+Y))/2!
  have hterm : ∀ m : ℕ,
      gcWeight M m * chebyshevU a (Real.cos (gcAngle M m)) *
        chebyshevU b (Real.cos (gcAngle M m)) =
      (1 / ((M + 1 : ℕ) : ℝ)) *
        (Real.cos (((if b ≤ a then a - b else b - a : ℕ) : ℝ) * gcAngle M m) -
         Real.cos (((a + b + 2 : ℕ) : ℝ) * gcAngle M m)) := fun m => by
    unfold gcWeight
    have ha : chebyshevU a (Real.cos (gcAngle M m)) * Real.sin (gcAngle M m) =
        Real.sin (((a + 1 : ℕ) : ℝ) * gcAngle M m) := by
      rw [chebyshevU_cos_eq_chi, chi_mul_sin]
    have hb : chebyshevU b (Real.cos (gcAngle M m)) * Real.sin (gcAngle M m) =
        Real.sin (((b + 1 : ℕ) : ℝ) * gcAngle M m) := by
      rw [chebyshevU_cos_eq_chi, chi_mul_sin]
    have hprod : (Real.sin (gcAngle M m) ^ 2 * chebyshevU a (Real.cos (gcAngle M m))) *
        chebyshevU b (Real.cos (gcAngle M m)) =
        Real.sin (((a + 1 : ℕ) : ℝ) * gcAngle M m) * Real.sin (((b + 1 : ℕ) : ℝ) * gcAngle M m) := by
      rw [← ha, ← hb]; ring
    have htrig : Real.sin (((a + 1 : ℕ) : ℝ) * gcAngle M m) *
        Real.sin (((b + 1 : ℕ) : ℝ) * gcAngle M m) =
        (1 / 2 : ℝ) * (Real.cos (((if b ≤ a then a - b else b - a : ℕ) : ℝ) * gcAngle M m) -
          Real.cos (((a + b + 2 : ℕ) : ℝ) * gcAngle M m)) := by
      have hadd : ((a + b + 2 : ℕ) : ℝ) * gcAngle M m =
          ((a + 1 : ℕ) : ℝ) * gcAngle M m + ((b + 1 : ℕ) : ℝ) * gcAngle M m := by push_cast; ring
      rw [hadd, Real.cos_add]
      split_ifs with hba
      · have hsub : ((a - b : ℕ) : ℝ) * gcAngle M m =
            ((a + 1 : ℕ) : ℝ) * gcAngle M m - ((b + 1 : ℕ) : ℝ) * gcAngle M m := by
          rw [Nat.cast_sub hba]; push_cast; ring
        rw [hsub, Real.cos_sub]; ring
      · have hab' : a ≤ b := by omega
        have hsub : ((b - a : ℕ) : ℝ) * gcAngle M m =
            ((b + 1 : ℕ) : ℝ) * gcAngle M m - ((a + 1 : ℕ) : ℝ) * gcAngle M m := by
          rw [Nat.cast_sub hab']; push_cast; ring
        rw [hsub, Real.cos_sub]; ring
    calc (2 / ((M + 1 : ℕ) : ℝ)) * Real.sin (gcAngle M m) ^ 2 *
            chebyshevU a (Real.cos (gcAngle M m)) * chebyshevU b (Real.cos (gcAngle M m))
        = (2 / ((M + 1 : ℕ) : ℝ)) * ((Real.sin (gcAngle M m) ^ 2 * chebyshevU a (Real.cos (gcAngle M m))) *
            chebyshevU b (Real.cos (gcAngle M m))) := by ring
      _ = (2 / ((M + 1 : ℕ) : ℝ)) * ((1 / 2 : ℝ) *
            (Real.cos (((if b ≤ a then a - b else b - a : ℕ) : ℝ) * gcAngle M m) -
             Real.cos (((a + b + 2 : ℕ) : ℝ) * gcAngle M m))) := by rw [hprod, htrig]
      _ = (1 / ((M + 1 : ℕ) : ℝ)) *
            (Real.cos (((if b ≤ a then a - b else b - a : ℕ) : ℝ) * gcAngle M m) -
             Real.cos (((a + b + 2 : ℕ) : ℝ) * gcAngle M m)) := by ring
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib]
  have hsubM : M + 1 - 1 = M := by omega
  set d1 := if b ≤ a then a - b else b - a
  set d2 := a + b + 2
  have hd1_lt : d1 < 2 * (M + 1) := by dsimp only [d1]; split_ifs <;> omega
  have hd2_lt : d2 < 2 * (M + 1) := by dsimp only [d2]; omega
  have hs1 := sum_cos_grid (M + 1) hM1 d1 hd1_lt
  have hs2 := sum_cos_grid (M + 1) hM1 d2 hd2_lt
  rw [hsubM] at hs1 hs2
  change (1 / ((M + 1 : ℕ) : ℝ)) *
      ((∑ m ∈ Finset.Icc 1 M, Real.cos ((d1 : ℝ) * ((m : ℝ) * Real.pi / ((M + 1 : ℕ) : ℝ)))) -
       (∑ m ∈ Finset.Icc 1 M, Real.cos ((d2 : ℝ) * ((m : ℝ) * Real.pi / ((M + 1 : ℕ) : ℝ))))) = _
  rw [hs1, hs2]
  have hd2_ne0 : d2 ≠ 0 := by dsimp only [d2]; omega
  simp only [hd2_ne0, ↓reduceIte]
  by_cases heq : a = b
  · subst heq
    have hd1_0 : d1 = 0 := by dsimp only [d1]; simp
    have hd2_ev : d2 % 2 ≠ 1 := by dsimp only [d2]; omega
    simp only [hd1_0, hd2_ev, ↓reduceIte]
    push_cast; field_simp [hM1pos.ne']; ring
  · have hd1_ne0 : d1 ≠ 0 := by dsimp only [d1]; split_ifs <;> omega
    have hpar : d1 % 2 = 1 ↔ d2 % 2 = 1 := by dsimp only [d1, d2]; split_ifs <;> omega
    simp only [heq, hd1_ne0, ↓reduceIte]
    by_cases ho : d2 % 2 = 1
    · have ho1 : d1 % 2 = 1 := hpar.mpr ho
      simp only [ho1, ho, ↓reduceIte]; ring
    · have ho1 : d1 % 2 ≠ 1 := fun h => ho (hpar.mp h)
      simp only [ho1, ho, ↓reduceIte]; ring

/-- **Exact 1D Weyl-Integral Agreement (`gauss_chebyshev_weyl_exact`)**:
For all `M ≥ 1` and `a + b < 2 * M`, Gauss–Chebyshev 2nd-kind quadrature equals the exact
`SU(2)` Weyl integral `su2WeylIntegral (fun x => U_a(x) * U_b(x))` with zero error! -/
theorem gauss_chebyshev_weyl_exact (M : ℕ) (hM : 1 ≤ M) (a b : ℕ) (hab : a + b < 2 * M) :
    (∑ m ∈ Finset.Icc 1 M,
        gcWeight M m * chebyshevU a (Real.cos (gcAngle M m)) *
          chebyshevU b (Real.cos (gcAngle M m))) =
      su2WeylIntegral (fun x => chebyshevU a x * chebyshevU b x) := by
  have hcont : Continuous (fun x : ℝ => chebyshevU a x * chebyshevU b x) :=
    (chebyshevU_continuous a).mul (chebyshevU_continuous b)
  rw [gauss_chebyshev_exact M hM a b hab, ← integral_su2Haar_class_eq_weyl hcont]
  exact (su2Char_orthonormal_haar a b).symm

/-- 3D `K₃` Gauss–Chebyshev quadrature weight tensor (exact match with Section 3's `K3_wt` in
`Q28` (`M = 32`) and `Q42` (`M = 48`)). -/
def k3QuadWeight (M i j k : ℕ) : ℝ :=
  ∑ d ∈ Finset.Icc 1 M,
    (1 / (d : ℝ)) *
      (gcWeight M i * chebyshevU (d - 1) (Real.cos (gcAngle M i))) *
      (gcWeight M j * chebyshevU (d - 1) (Real.cos (gcAngle M j))) *
      (gcWeight M k * chebyshevU (d - 1) (Real.cos (gcAngle M k)))

/-- **Exact 3D `K₃` Character Quadrature Theorem (`gauss_chebyshev_k3_exact`)**:
For EVERY `M ≥ 1` and ALL `a, b, c < M` (in particular, all degree `< 32` products on `Q28`
and all degree `< 48` products on `Q42`), the 3D `K₃` quadrature sum equals the exact double
`SU(2)` Haar integral `∫ g₁, ∫ g₂, su2Char a g₁ * su2Char b g₂ * su2Char c (g₁ * g₂)⁻¹`
with **ZERO** discretization error! -/
theorem gauss_chebyshev_k3_exact (M : ℕ) (hM : 1 ≤ M) (a b c : ℕ)
    (ha : a < M) (hb : b < M) (hc : c < M) :
    (∑ i ∈ Finset.Icc 1 M, ∑ j ∈ Finset.Icc 1 M, ∑ k ∈ Finset.Icc 1 M,
        k3QuadWeight M i j k *
          chebyshevU a (Real.cos (gcAngle M i)) *
          chebyshevU b (Real.cos (gcAngle M j)) *
          chebyshevU c (Real.cos (gcAngle M k))) =
      ∫ g₁ : SU2, (∫ g₂ : SU2, su2Char a g₁ * su2Char b g₂ * su2Char c ((g₁ * g₂)⁻¹) ∂su2Haar) ∂su2Haar := by
  -- Evaluate LHS by factoring the 3 independent 1D Gauss–Chebyshev sums inside ∑_{d=1}^M
  have hLHS :
      (∑ i ∈ Finset.Icc 1 M, ∑ j ∈ Finset.Icc 1 M, ∑ k ∈ Finset.Icc 1 M,
          k3QuadWeight M i j k *
            chebyshevU a (Real.cos (gcAngle M i)) *
            chebyshevU b (Real.cos (gcAngle M j)) *
            chebyshevU c (Real.cos (gcAngle M k))) =
      if a = b ∧ b = c then (1 / ((a + 1 : ℕ) : ℝ)) else 0 := by
    unfold k3QuadWeight
    have hswap :
        (∑ i ∈ Finset.Icc 1 M, ∑ j ∈ Finset.Icc 1 M, ∑ k ∈ Finset.Icc 1 M,
          (∑ d ∈ Finset.Icc 1 M,
            (1 / (d : ℝ)) *
              (gcWeight M i * chebyshevU (d - 1) (Real.cos (gcAngle M i))) *
              (gcWeight M j * chebyshevU (d - 1) (Real.cos (gcAngle M j))) *
              (gcWeight M k * chebyshevU (d - 1) (Real.cos (gcAngle M k)))) *
            chebyshevU a (Real.cos (gcAngle M i)) *
            chebyshevU b (Real.cos (gcAngle M j)) *
            chebyshevU c (Real.cos (gcAngle M k))) =
        ∑ d ∈ Finset.Icc 1 M,
          (1 / (d : ℝ)) *
            (∑ i ∈ Finset.Icc 1 M, gcWeight M i * chebyshevU (d - 1) (Real.cos (gcAngle M i)) *
              chebyshevU a (Real.cos (gcAngle M i))) *
            (∑ j ∈ Finset.Icc 1 M, gcWeight M j * chebyshevU (d - 1) (Real.cos (gcAngle M j)) *
              chebyshevU b (Real.cos (gcAngle M j))) *
            (∑ k ∈ Finset.Icc 1 M, gcWeight M k * chebyshevU (d - 1) (Real.cos (gcAngle M k)) *
              chebyshevU c (Real.cos (gcAngle M k))) := by
      -- Distribute inside and pull ∑ d to the outside
      have hdist : ∀ i j k : ℕ,
          (∑ d ∈ Finset.Icc 1 M,
            (1 / (d : ℝ)) *
              (gcWeight M i * chebyshevU (d - 1) (Real.cos (gcAngle M i))) *
              (gcWeight M j * chebyshevU (d - 1) (Real.cos (gcAngle M j))) *
              (gcWeight M k * chebyshevU (d - 1) (Real.cos (gcAngle M k)))) *
            chebyshevU a (Real.cos (gcAngle M i)) *
            chebyshevU b (Real.cos (gcAngle M j)) *
            chebyshevU c (Real.cos (gcAngle M k)) =
          ∑ d ∈ Finset.Icc 1 M,
            (1 / (d : ℝ)) *
              (gcWeight M i * chebyshevU (d - 1) (Real.cos (gcAngle M i)) * chebyshevU a (Real.cos (gcAngle M i))) *
              (gcWeight M j * chebyshevU (d - 1) (Real.cos (gcAngle M j)) * chebyshevU b (Real.cos (gcAngle M j))) *
              (gcWeight M k * chebyshevU (d - 1) (Real.cos (gcAngle M k)) * chebyshevU c (Real.cos (gcAngle M k))) := by
        intro i j k; simp_rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun d _ => by ring
      simp_rw [hdist]
      -- Swap ∑ i ∑ j ∑ k ∑ d -> ∑ d ∑ i ∑ j ∑ k
      trans (∑ i ∈ Finset.Icc 1 M, ∑ j ∈ Finset.Icc 1 M, ∑ d ∈ Finset.Icc 1 M, ∑ k ∈ Finset.Icc 1 M,
        (1 / (d : ℝ)) *
          (gcWeight M i * chebyshevU (d - 1) (Real.cos (gcAngle M i)) * chebyshevU a (Real.cos (gcAngle M i))) *
          (gcWeight M j * chebyshevU (d - 1) (Real.cos (gcAngle M j)) * chebyshevU b (Real.cos (gcAngle M j))) *
          (gcWeight M k * chebyshevU (d - 1) (Real.cos (gcAngle M k)) * chebyshevU c (Real.cos (gcAngle M k))))
      · refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      trans (∑ i ∈ Finset.Icc 1 M, ∑ d ∈ Finset.Icc 1 M, ∑ j ∈ Finset.Icc 1 M, ∑ k ∈ Finset.Icc 1 M,
        (1 / (d : ℝ)) *
          (gcWeight M i * chebyshevU (d - 1) (Real.cos (gcAngle M i)) * chebyshevU a (Real.cos (gcAngle M i))) *
          (gcWeight M j * chebyshevU (d - 1) (Real.cos (gcAngle M j)) * chebyshevU b (Real.cos (gcAngle M j))) *
          (gcWeight M k * chebyshevU (d - 1) (Real.cos (gcAngle M k)) * chebyshevU c (Real.cos (gcAngle M k))))
      · refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => ?_
      let fi : ℕ → ℝ := fun i => gcWeight M i * chebyshevU (d - 1) (Real.cos (gcAngle M i)) * chebyshevU a (Real.cos (gcAngle M i))
      let fj : ℕ → ℝ := fun j => gcWeight M j * chebyshevU (d - 1) (Real.cos (gcAngle M j)) * chebyshevU b (Real.cos (gcAngle M j))
      let fk : ℕ → ℝ := fun k => gcWeight M k * chebyshevU (d - 1) (Real.cos (gcAngle M k)) * chebyshevU c (Real.cos (gcAngle M k))
      change (∑ i ∈ Finset.Icc 1 M, ∑ j ∈ Finset.Icc 1 M, ∑ k ∈ Finset.Icc 1 M,
          (1 / (d : ℝ)) * fi i * fj j * fk k) =
        (1 / (d : ℝ)) * (∑ i ∈ Finset.Icc 1 M, fi i) * (∑ j ∈ Finset.Icc 1 M, fj j) * (∑ k ∈ Finset.Icc 1 M, fk k)
      calc (∑ i ∈ Finset.Icc 1 M, ∑ j ∈ Finset.Icc 1 M, ∑ k ∈ Finset.Icc 1 M,
              (1 / (d : ℝ)) * fi i * fj j * fk k)
          = ∑ i ∈ Finset.Icc 1 M, ∑ j ∈ Finset.Icc 1 M,
              ((1 / (d : ℝ)) * fi i * fj j) * (∑ k ∈ Finset.Icc 1 M, fk k) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
        _ = ∑ i ∈ Finset.Icc 1 M,
              (((1 / (d : ℝ)) * fi i) * (∑ j ∈ Finset.Icc 1 M, fj j)) * (∑ k ∈ Finset.Icc 1 M, fk k) := by
            refine Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_mul, ← Finset.mul_sum]
        _ = (1 / (d : ℝ)) * (∑ i ∈ Finset.Icc 1 M, fi i) * (∑ j ∈ Finset.Icc 1 M, fj j) * (∑ k ∈ Finset.Icc 1 M, fk k) := by
            rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum]
    rw [hswap]
    have hterm : ∀ d ∈ Finset.Icc 1 M,
        (1 / (d : ℝ)) *
          (∑ i ∈ Finset.Icc 1 M, gcWeight M i * chebyshevU (d - 1) (Real.cos (gcAngle M i)) *
            chebyshevU a (Real.cos (gcAngle M i))) *
          (∑ j ∈ Finset.Icc 1 M, gcWeight M j * chebyshevU (d - 1) (Real.cos (gcAngle M j)) *
            chebyshevU b (Real.cos (gcAngle M j))) *
          (∑ k ∈ Finset.Icc 1 M, gcWeight M k * chebyshevU (d - 1) (Real.cos (gcAngle M k)) *
            chebyshevU c (Real.cos (gcAngle M k))) =
        if d = a + 1 ∧ a = b ∧ b = c then 1 / ((a + 1 : ℕ) : ℝ) else 0 := fun d hd => by
      rcases Finset.mem_Icc.mp hd with ⟨hd1, hdM⟩
      rw [gauss_chebyshev_exact M hM (d - 1) a (by omega),
          gauss_chebyshev_exact M hM (d - 1) b (by omega),
          gauss_chebyshev_exact M hM (d - 1) c (by omega)]
      split_ifs <;> first | (exfalso; omega) | simp_all
    rw [Finset.sum_congr rfl hterm]
    by_cases habc : a = b ∧ b = c
    · rcases habc with ⟨rfl, rfl⟩
      have hmem : a + 1 ∈ Finset.Icc 1 M := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      simp [hmem]
    · simp only [habc, and_false, ↓reduceIte, Finset.sum_const_zero]
  -- Evaluate RHS via su2Char_conv_haar and su2Char_orthonormal_haar!
  have hRHS :
      (∫ g₁ : SU2, (∫ g₂ : SU2, su2Char a g₁ * su2Char b g₂ * su2Char c ((g₁ * g₂)⁻¹) ∂su2Haar) ∂su2Haar) =
      if a = b ∧ b = c then (1 / ((a + 1 : ℕ) : ℝ)) else 0 := by
    have hinner : ∀ g₁ : SU2,
        (∫ g₂ : SU2, su2Char a g₁ * su2Char b g₂ * su2Char c ((g₁ * g₂)⁻¹) ∂su2Haar) =
        (if b = c then (1 / ((b + 1 : ℕ) : ℝ)) else 0) * (su2Char a g₁ * su2Char b g₁) := fun g₁ => by
      have hrew : (fun g₂ : SU2 => su2Char a g₁ * su2Char b g₂ * su2Char c ((g₁ * g₂)⁻¹)) =
          fun g₂ => su2Char a g₁ * (su2Char b (1 * g₂) * su2Char c (g₂⁻¹ * g₁⁻¹)) := by
        funext g₂; rw [one_mul, mul_inv_rev]; ring
      rw [hrew, integral_const_mul, su2Char_conv_haar b c 1 g₁⁻¹, one_mul]
      have hinv : su2Char b g₁⁻¹ = su2Char b g₁ := by
        unfold su2Char; rw [SU2.normTrace_inv]
      rw [hinv]; split_ifs <;> (push_cast; ring)
    simp_rw [hinner, integral_const_mul, su2Char_orthonormal_haar]
    split_ifs <;> first | (exfalso; tauto) | (subst_vars; ring)
  rw [hLHS, hRHS]

end GaussChebyshevExact

/-! ## 3. Universal Symbolic `∀ t ≥ 2` 4-State `P_4state(t, q; α = 8)` Theorems -/

section P4StateSymbolic

/-- Exact rational numerator `N_q(t)` of the 4-state `P_4state(t, q; α = 8)` bound for `q ∈ {0..4}`
(over common denominator `D_q(t) = ∏_{c=2}^{q+1} (t + c)^2`). -/
def p4StateNum : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, t => 18 * t + (85 / 4) * t ^ 2
  | 2, t => (2809 / 4) + (8063 / 4) * t + (48261 / 16) * t ^ 2 +
      (15667 / 8) * t ^ 3 + (7225 / 16) * t ^ 4
  | 3, t => (609529 / 4) + (1207847 / 2) * t + (7597823 / 8) * t ^ 2 + 797198 * t ^ 3 +
      (24352381 / 64) * t ^ 4 + (3050247 / 32) * t ^ 5 + (614125 / 64) * t ^ 6
  | 4, t => (199550637 / 4) + (1943363595 / 8) * t + (29211937837 / 64) * t ^ 2 +
      (29537765527 / 64) * t ^ 3 + (72867376201 / 256) * t ^ 4 + (7102834481 / 64) * t ^ 5 +
      (3412113197 / 128) * t ^ 6 + (114473319 / 32) * t ^ 7 + (52200625 / 256) * t ^ 8
  | _, _ => 0

/-- Exact common denominator `D_q(t) = ∏_{c=2}^{q+1} (t + c)^2`. -/
def p4StateDen : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, t => (t + 2) ^ 2
  | 2, t => (t + 2) ^ 2 * (t + 3) ^ 2
  | 3, t => (t + 2) ^ 2 * (t + 3) ^ 2 * (t + 4) ^ 2
  | 4, t => (t + 2) ^ 2 * (t + 3) ^ 2 * (t + 4) ^ 2 * (t + 5) ^ 2
  | _, _ => 1

/-- Exact rational 4-state bound `P_4state(t, q; α = 8) = N_q(t) / D_q(t)` on `ℝ`. -/
def p4StateReal (q : ℕ) (t : ℝ) : ℝ := p4StateNum q t / p4StateDen q t

lemma p4StateDen_pos (q : ℕ) {t : ℝ} (ht : 0 ≤ t) : 0 < p4StateDen q t := by
  match q with
  | 0 => simp only [p4StateDen]; norm_num
  | 1 => simp only [p4StateDen]; positivity
  | 2 => simp only [p4StateDen]; positivity
  | 3 => simp only [p4StateDen]; positivity
  | 4 => simp only [p4StateDen]; positivity
  | n + 5 => simp only [p4StateDen]; norm_num

lemma p4StateReal_pos (q : ℕ) (hq : q ≤ 4) {t : ℝ} (ht : 1 ≤ t) : 0 < p4StateReal q t := by
  unfold p4StateReal
  refine div_pos ?_ (p4StateDen_pos q (by linarith))
  interval_cases q <;> (simp only [p4StateNum]; positivity)

/-- **Universal Monotonicity of `P_4state(t, q; α = 8)` for ALL real `t ≥ 2` (`p4State_mono_all_t`)**:
Upgrades the finite `t ∈ [3, 50]` numerical check in `audit_certificate.py` to an exact proof for
every real `t ≥ 2` and every `q ∈ {0, 1, 2, 3, 4}`. -/
theorem p4State_mono_all_t (q : ℕ) (hq : q ≤ 4) {t : ℝ} (ht : 2 ≤ t) :
    p4StateReal q t ≤ p4StateReal q (t + 1) := by
  unfold p4StateReal
  rw [div_le_div_iff₀ (p4StateDen_pos q (by linarith)) (p4StateDen_pos q (by linarith)), ← sub_nonneg]
  obtain ⟨v, hv, rfl⟩ : ∃ v : ℝ, 0 ≤ v ∧ t = v + 2 := ⟨t - 2, sub_nonneg.mpr ht, by ring⟩
  interval_cases q
  · simp only [p4StateNum, p4StateDen]; norm_num
  · have hid : p4StateNum 1 (v + 2 + 1) * p4StateDen 1 (v + 2) -
        p4StateNum 1 (v + 2) * p4StateDen 1 (v + 2 + 1) =
        899 + 505 * v + 67 * v ^ 2 := by simp only [p4StateNum, p4StateDen]; ring
    rw [hid]; positivity
  · have hid : p4StateNum 2 (v + 2 + 1) * p4StateDen 2 (v + 2) -
        p4StateNum 2 (v + 2) * p4StateDen 2 (v + 2 + 1) =
        13617700 + 20084630 * v + (48800787 / 4) * v ^ 2 + (15639683 / 4) * v ^ 3 +
        (1395285 / 2) * v ^ 4 + (262967 / 4) * v ^ 5 + (10229 / 4) * v ^ 6 := by
      simp only [p4StateNum, p4StateDen]; ring
    rw [hid]; positivity
  · have hid : p4StateNum 3 (v + 2 + 1) * p4StateDen 3 (v + 2) -
        p4StateNum 3 (v + 2) * p4StateDen 3 (v + 2 + 1) =
        400564253700 + 874499084730 * v + (3420608579217 / 4) * v ^ 2 +
        (986068941345 / 2) * v ^ 3 + (2968596558813 / 16) * v ^ 4 +
        (761729357577 / 16) * v ^ 5 + (134952240285 / 16) * v ^ 6 +
        (8149596219 / 8) * v ^ 7 + (1284339747 / 16) * v ^ 8 +
        (59624097 / 16) * v ^ 9 + (1238439 / 16) * v ^ 10 := by
      simp only [p4StateNum, p4StateDen]; ring
    rw [hid]; positivity
  · have hid : p4StateNum 4 (v + 2 + 1) * p4StateDen 4 (v + 2) -
        p4StateNum 4 (v + 2) * p4StateDen 4 (v + 2 + 1) =
        21495839975460900 + 59537387856191910 * v + (305335551611097449 / 4) * v ^ 2 +
        (240119819512547433 / 4) * v ^ 3 + (258724817216001765 / 8) * v ^ 4 +
        (100987229436774081 / 8) * v ^ 5 + (235562701925497049 / 64) * v ^ 6 +
        (52112588824687167 / 64) * v ^ 7 + (4394302850696541 / 32) * v ^ 8 +
        (1124285603579089 / 64) * v ^ 9 + (53691958150509 / 32) * v ^ 10 +
        (7425416468977 / 64) * v ^ 11 + (175692571241 / 32) * v ^ 12 +
        (10185813223 / 64) * v ^ 13 + (136457737 / 64) * v ^ 14 := by
      simp only [p4StateNum, p4StateDen]; ring
    rw [hid]; positivity

/-- **Universal Asymptotic Upper Bound `P_4state(t, q; α = 8) ≤ (85/4)^q` for ALL real `t ≥ 2`**. -/
theorem p4State_le_lim_all_t (q : ℕ) (hq : q ≤ 4) {t : ℝ} (ht : 2 ≤ t) :
    p4StateReal q t ≤ (85 / 4 : ℝ) ^ q := by
  unfold p4StateReal
  rw [div_le_iff₀ (p4StateDen_pos q (by linarith)), ← sub_nonneg]
  obtain ⟨v, hv, rfl⟩ : ∃ v : ℝ, 0 ≤ v ∧ t = v + 2 := ⟨t - 2, sub_nonneg.mpr ht, by ring⟩
  interval_cases q
  · simp only [p4StateNum, p4StateDen]; norm_num
  · have hid : (85 / 4 : ℝ) ^ 1 * p4StateDen 1 (v + 2) - p4StateNum 1 (v + 2) =
        219 + 67 * v := by simp only [p4StateNum, p4StateDen]; ring
    rw [hid]; positivity
  · have hid : (85 / 4 : ℝ) ^ 2 * p4StateDen 2 (v + 2) - p4StateNum 2 (v + 2) =
        140934 + 110531 * v + 29035 * v ^ 2 + (10229 / 4) * v ^ 3 := by
      simp only [p4StateNum, p4StateDen]; ring
    rw [hid]; positivity
  · have hid : (85 / 4 : ℝ) ^ 3 * p4StateDen 3 (v + 2) - p4StateNum 3 (v + 2) =
        116888933 + (269612587 / 2) * v + (996751305 / 16) * v ^ 2 +
        (230657005 / 16) * v ^ 3 + (26715951 / 16) * v ^ 4 + (1238439 / 16) * v ^ 5 := by
      simp only [p4StateNum, p4StateDen]; ring
    rw [hid]; positivity
  · have hid : (85 / 4 : ℝ) ^ 4 * p4StateDen 4 (v + 2) - p4StateNum 4 (v + 2) =
        127502498540 + (372067860617 / 2) * v + (929733704633 / 8) * v ^ 2 +
        (644772678229 / 16) * v ^ 3 + (268039243373 / 32) * v ^ 4 +
        (66781528745 / 64) * v ^ 5 + (1153826133 / 16) * v ^ 6 + (136457737 / 64) * v ^ 7 := by
      simp only [p4StateNum, p4StateDen]; ring
    rw [hid]; positivity

/-- **Universal Step-Ratio Bound `P(t+1, q) / P(t, q) ≤ P(3, q) / P(2, q)` for ALL real `t ≥ 2`**:
Completely closes the `t ≥ 2` symbolic step-ratio obligation in Section 2's Minkowski `C_P` bound! -/
theorem p4State_step_ratio_all_t (q : ℕ) (hq : q ≤ 4) {t : ℝ} (ht : 2 ≤ t) :
    p4StateReal q (t + 1) / p4StateReal q t ≤ p4StateReal q 3 / p4StateReal q 2 := by
  have hp_t : 0 < p4StateReal q t := p4StateReal_pos q hq (by linarith)
  have hp_2 : 0 < p4StateReal q 2 := p4StateReal_pos q hq (by norm_num)
  rw [div_le_div_iff₀ hp_t hp_2]
  unfold p4StateReal
  obtain ⟨v, hv, rfl⟩ : ∃ v : ℝ, 0 ≤ v ∧ t = v + 2 := ⟨t - 2, sub_nonneg.mpr ht, by ring⟩
  have hclear : ∀ (P2 P3 S : ℝ), 0 < S →
      p4StateNum q 2 / p4StateDen q 2 = P2 →
      p4StateNum q 3 / p4StateDen q 3 = P3 →
      0 ≤ (P3 * S) * (p4StateNum q (v + 2) * p4StateDen q (v + 2 + 1)) -
          (P2 * S) * (p4StateNum q (v + 2 + 1) * p4StateDen q (v + 2)) →
      p4StateNum q (v + 2 + 1) / p4StateDen q (v + 2 + 1) * (p4StateNum q 2 / p4StateDen q 2) ≤
        p4StateNum q 3 / p4StateDen q 3 * (p4StateNum q (v + 2) / p4StateDen q (v + 2)) := by
    intro P2 P3 S hS h2 h3 hpoly
    rw [h2, h3, div_mul_eq_mul_div, mul_div_assoc',
      div_le_div_iff₀ (p4StateDen_pos q (by linarith)) (p4StateDen_pos q (by linarith))]
    nlinarith
  interval_cases q
  · simp only [p4StateNum, p4StateDen]; norm_num
  · refine hclear (121 / 16) (981 / 100) 400 (by norm_num)
      (by simp only [p4StateNum, p4StateDen]; norm_num) (by simp only [p4StateNum, p4StateDen]; norm_num) ?_
    have hid : ((981 / 100 : ℝ) * 400) * (p4StateNum 1 (v + 2) * p4StateDen 1 (v + 2 + 1)) -
        ((121 / 16 : ℝ) * 400) * (p4StateNum 1 (v + 2 + 1) * p4StateDen 1 (v + 2)) =
        1875090 * v + (5238671 / 4) * v ^ 2 + (567269 / 2) * v ^ 3 + (76415 / 4) * v ^ 4 := by
      simp only [p4StateNum, p4StateDen]; ring
    rw [hid]; positivity
  · refine hclear (39691 / 400) (123349 / 900) 3600 (by norm_num)
      (by simp only [p4StateNum, p4StateDen]; norm_num) (by simp only [p4StateNum, p4StateDen]; norm_num) ?_
    have hid : ((123349 / 900 : ℝ) * 3600) * (p4StateNum 2 (v + 2) * p4StateDen 2 (v + 2 + 1)) -
        ((39691 / 400 : ℝ) * 3600) * (p4StateNum 2 (v + 2 + 1) * p4StateDen 2 (v + 2)) =
        2769633636600 * v + 4434604890715 * v ^ 2 + 2988660642494 * v ^ 3 +
        (17587204754153 / 16) * v ^ 4 + (952817933021 / 4) * v ^ 5 +
        (243144530611 / 8) * v ^ 6 + (8445833717 / 4) * v ^ 7 + (983878825 / 16) * v ^ 8 := by
      simp only [p4StateNum, p4StateDen]; ring
    rw [hid]; positivity
  · refine hclear (2661149 / 1800) (1488241801 / 705600) 705600 (by norm_num)
      (by simp only [p4StateNum, p4StateDen]; norm_num) (by simp only [p4StateNum, p4StateDen]; norm_num) ?_
    have hid : ((1488241801 / 705600 : ℝ) * 705600) * (p4StateNum 3 (v + 2) * p4StateDen 3 (v + 2 + 1)) -
        ((2661149 / 1800 : ℝ) * 705600) * (p4StateNum 3 (v + 2 + 1) * p4StateDen 3 (v + 2)) =
        212571562511391615000 * v + 487007408226473379450 * v ^ 2 +
        (1007474597855197168635 / 2) * v ^ 3 + (4964903031116659085493 / 16) * v ^ 4 +
        (2022637895071113888591 / 16) * v ^ 5 + (2287557457140960087489 / 64) * v ^ 6 +
        (228924924717992901363 / 32) * v ^ 7 + (64838856561118761039 / 64) * v ^ 8 +
        99437972338333785 * v ^ 9 + (412097436447927567 / 64) * v ^ 10 +
        (7917484942711071 / 32) * v ^ 11 + (273329469226125 / 64) * v ^ 12 := by
      simp only [p4StateNum, p4StateDen]; ring
    rw [hid]; positivity
  · refine hclear (13100379293 / 564480) (24372450103 / 716800) 45158400 (by norm_num)
      (by simp only [p4StateNum, p4StateDen]; norm_num) (by simp only [p4StateNum, p4StateDen]; norm_num) ?_
    have hid : ((24372450103 / 716800 : ℝ) * 45158400) * (p4StateNum 4 (v + 2) * p4StateDen 4 (v + 2 + 1)) -
        ((13100379293 / 564480 : ℝ) * 45158400) * (p4StateNum 4 (v + 2 + 1) * p4StateDen 4 (v + 2)) =
        10936248465810739112925080400 * v + 31245335902165894701713141985 * v ^ 2 +
        (83009535333440385421655553867 / 2) * v ^ 3 + (543832172213347159404574262153 / 16) * v ^ 4 +
        (153468314160024470221591221927 / 8) * v ^ 5 + (252836298127179695998106749013 / 32) * v ^ 6 +
        (39239256592756490005728911227 / 16) * v ^ 7 + (149497069998973352259853479841 / 256) * v ^ 8 +
        (6881374728261936684915520695 / 64) * v ^ 9 + (979413991323578142558274299 / 64) * v ^ 10 +
        (106848696169433166766274917 / 64) * v ^ 11 + (17544025670185313298479295 / 128) * v ^ 12 +
        (524463048627029837889225 / 64) * v ^ 13 + (21552172196188091648901 / 64) * v ^ 14 +
        (544150500700487924887 / 64) * v ^ 15 + (25444360127415955625 / 256) * v ^ 16 := by
      simp only [p4StateNum, p4StateDen]; ring
    rw [hid]; positivity

end P4StateSymbolic

/-! ## 4. Exact Box-Maximum Certificate & 2-Channel Perron–Frobenius Spectral Soundness -/

section Section2AlgebraicSoundness

/-- **Linear Box-Maximum Certificate Soundness (`box_max_linear_cert_sound`)**:
Proves that if `∑_{q ∈ I} a_q * max(0, c_q - B) ≤ (B - 1) * W_0` with `W_0 > 0` and
`0 ≤ x_q ≤ a_q`, then `(W_0 + ∑ x_q * c_q) / (W_0 + ∑ x_q) ≤ B` uniformly over the entire box! -/
theorem box_max_linear_cert_sound {ι : Type*} (I : Finset ι)
    (W₀ B : ℝ) (a c x : ι → ℝ)
    (hW₀ : 0 < W₀)
    (hx_lo : ∀ q ∈ I, 0 ≤ x q) (hx_hi : ∀ q ∈ I, x q ≤ a q)
    (hcert : ∑ q ∈ I, a q * max 0 (c q - B) ≤ (B - 1) * W₀) :
    (W₀ + ∑ q ∈ I, x q * c q) / (W₀ + ∑ q ∈ I, x q) ≤ B := by
  have hden : 0 < W₀ + ∑ q ∈ I, x q := add_pos_of_pos_of_nonneg hW₀ (Finset.sum_nonneg hx_lo)
  rw [div_le_iff₀ hden]
  have hsum_le : ∑ q ∈ I, x q * (c q - B) ≤ ∑ q ∈ I, a q * max 0 (c q - B) := by
    refine Finset.sum_le_sum fun q hq => ?_
    calc x q * (c q - B)
        ≤ x q * max 0 (c q - B) := mul_le_mul_of_nonneg_left (le_max_right _ _) (hx_lo q hq)
      _ ≤ a q * max 0 (c q - B) := mul_le_mul_of_nonneg_right (hx_hi q hq) (le_max_left _ _)
  have hdiff : ∑ q ∈ I, x q * (c q - B) = (∑ q ∈ I, x q * c q) - B * ∑ q ∈ I, x q := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ => by ring
  linarith

/-- **2-Channel Perron–Frobenius Eigenvalue & Spectral Identity (`two_channel_pf_spectral`)**:
For any `r > 0` and `p ≥ 0`, the symmetric 2-channel transfer matrix
`M = [[1, p√r], [p√r, r]]` has exact eigenvalues
`λ₊ = (1 + r + √((1 - r)^2 + 4 p^2 r)) / 2`, `λ₋ = (1 + r - √((1 - r)^2 + 4 p^2 r)) / 2`
obeying `λ₊ + λ₋ = 1 + r`, `λ₊ * λ₋ = r * (1 - p^2)`, and exact normalized eigenvector
`v₊ = (c_φ, s_φ)` with `M v₊ = λ₊ v₊`. -/
theorem two_channel_pf_spectral {r p : ℝ} (hr : 0 < r) (_hp : 0 ≤ p) :
    let disc := Real.sqrt ((1 - r) ^ 2 + 4 * p ^ 2 * r)
    let lam_hi := (1 + r + disc) / 2
    let lam_lo := (1 + r - disc) / 2
    let c0 := p * Real.sqrt r
    let s0 := lam_hi - 1
    lam_hi + lam_lo = 1 + r ∧
    lam_hi * lam_lo = r * (1 - p ^ 2) ∧
    1 * c0 + (p * Real.sqrt r) * s0 = lam_hi * c0 ∧
    (p * Real.sqrt r) * c0 + r * s0 = lam_hi * s0 ∧
    0 < lam_hi ∧ lam_lo ≤ lam_hi := by
  dsimp only
  set D : ℝ := (1 - r) ^ 2 + 4 * p ^ 2 * r
  have hD_nn : 0 ≤ D := by dsimp only [D]; positivity
  set disc : ℝ := Real.sqrt D
  have hdisc_sq : disc ^ 2 = D := Real.sq_sqrt hD_nn
  have hdisc_nn : 0 ≤ disc := Real.sqrt_nonneg D
  have hsr_sq : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr.le
  refine ⟨by ring, ?_, by ring, ?_, ?_, by linarith⟩
  · have h1 : ((1 + r + disc) / 2) * ((1 + r - disc) / 2) = ((1 + r) ^ 2 - disc ^ 2) / 4 := by ring
    rw [h1, hdisc_sq]; dsimp only [D]; ring
  · have h1 : p * Real.sqrt r * (p * Real.sqrt r) = p ^ 2 * Real.sqrt r ^ 2 := by ring
    rw [h1, hsr_sq]
    have h2 : ((1 + r + disc) / 2 - 1) ^ 2 = ((r - 1) ^ 2 + 2 * (r - 1) * disc + disc ^ 2) / 4 := by ring
    -- Directly verify (p^2 r + r * s0 - lam_hi * s0) = 0 using disc^2 = (1 - r)^2 + 4 p^2 r!
    have hquad : p ^ 2 * r + r * ((1 + r + disc) / 2 - 1) -
        ((1 + r + disc) / 2) * ((1 + r + disc) / 2 - 1) =
        ((1 - r) ^ 2 + 4 * p ^ 2 * r - disc ^ 2) / 4 := by ring
    have hz : ((1 - r) ^ 2 + 4 * p ^ 2 * r - disc ^ 2) / 4 = 0 := by rw [hdisc_sq]; dsimp only [D]; ring
    linarith
  · linarith

end Section2AlgebraicSoundness

end SU2Separation
