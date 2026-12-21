module

public import ym_mass_gap.quantum_rigidity.su2_vmf_poincare
public import ym_mass_gap.lattice.mass_gap_transfer
public import su2_separation.wigner6j
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Exact Literal `SU(2)` Haar Integration, Peter–Weyl Expansion, and `K₂/K₃/K₄` Identities

Establishes the exact harmonic analysis on the literal compact group `YMMassGap.SU2` with its
normalized bi-invariant Haar probability measure `YMMassGap.su2Haar`:

1. **Weyl Integration Theorem on `su2Haar` (`integral_su2Haar_class_eq_weyl`)**:
   For every continuous class function `f : ℝ → ℝ`,
   `∫ g : SU2, f (SU2.normTrace g) ∂su2Haar = su2WeylIntegral f`.
2. **Peter–Weyl Orthonormality & Exact Clebsch–Gordan (`su2Char_orthonormal_haar`,
   `chebyshevU_clebsch_gordan`, `su2Char_clebsch_gordan`, `su2Char_triple_haar`)**:
   Orthonormality of `su2Char m` on literal `su2Haar`, exact product decomposition, and exact
   `K₃` 3-character Haar integral equal to the triangle indicator.
3. **Exact `K₂` Link Convolution (`su2Char_conv_haar`)**:
   For all `m k : ℕ` and all `a b : SU2`,
   `∫ g : SU2, su2Char m (a * g) * su2Char k (g⁻¹ * b) ∂su2Haar = (if m = k then 1 / (m + 1) else 0) * su2Char m (a * b)`.
4. **Exact Wilson Plaquette Character Expansion (`su2_wilson_boltzmann_char_expansion`,
   `su2_wilson_boltzmann_bessel_expansion`)**:
   Pointwise identity `exp (β * SU2.normTrace g) = ∑' m, wilsonCharCoeff β m * su2Char m g`
   for all `β : ℝ` and all `g : SU2`.
5. **Exact Fundamental `K₄` Tetrahedral Corner Integral (`su2_k4_tetrahedron_fundamental_haar`)**:
   Proves directly on literal `su2Haar` that the 6-plaquette tetrahedral corner integral for
   spins `(1/2, 1/2, 1; 1/2, 1/2, 1)` equals `1 / 36 = wigner6jSq 1 1 2 1 1 2`, demonstrating
   the exact non-Abelian Racah–Wigner `6j²` suppression on `SU(2)^3`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

open scoped BigOperators Classical
open MeasureTheory Set Real Topology Filter Finset
open YMMassGap YMMassGap.QuantumRigidity.SU2VMFPoincare

namespace SU2Separation

/-! ## 0. Small Helper Lemmas -/

private lemma su2_mul_val (p q : SU2) : (p * q).1 = SU2.qmul p.1 q.1 := rfl
private lemma su2_inv_val (p : SU2) : (p⁻¹).1 = SU2.qconj p.1 := rfl
private lemma su2_one_coord (k : Fin 4) : (1 : SU2).1 k = SU2.qone k := rfl

private lemma integrable_finset_sum_haar {ι : Type*} (s : Finset ι) (f : ι → SU2 → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) su2Haar) :
    Integrable (fun g => ∑ i ∈ s, f i g) su2Haar := by
  induction s using Finset.induction_on with
  | empty => simp [integrable_zero]
  | insert a s ha ih =>
    have hstep : (fun g => ∑ i ∈ insert a s, f i g) = fun g => f a g + ∑ i ∈ s, f i g := by
      funext g; exact Finset.sum_insert ha
    rw [hstep]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private lemma integral_finset_sum_haar {ι : Type*} (s : Finset ι) (f : ι → SU2 → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) su2Haar) :
    ∫ g : SU2, (∑ i ∈ s, f i g) ∂su2Haar = ∑ i ∈ s, ∫ g : SU2, f i g ∂su2Haar := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa : Integrable (f a) su2Haar := hf a (Finset.mem_insert_self a s)
    have hfs : Integrable (fun g => ∑ i ∈ s, f i g) su2Haar :=
      integrable_finset_sum_haar s f (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hstep : (fun g => ∑ i ∈ insert a s, f i g) = fun g => f a g + ∑ i ∈ s, f i g := by
      funext g; exact Finset.sum_insert ha
    rw [hstep, integral_add hfa hfs, Finset.sum_insert ha,
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

private lemma continuous_finset_sum_su2 {ι : Type*} (s : Finset ι) (f : ι → SU2 → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun g : SU2 => ∑ i ∈ s, f i g) := by
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hstep : (fun g => ∑ i ∈ insert a s, f i g) = fun g => f a g + ∑ i ∈ s, f i g := by
      funext g; exact Finset.sum_insert ha
    rw [hstep]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private lemma continuousOn_finset_sum_real {ι : Type*} (s : Finset ι) (S : Set ℝ)
    (f : ι → ℝ → ℝ) (hf : ∀ i ∈ s, ContinuousOn (f i) S) :
    ContinuousOn (fun x => ∑ i ∈ s, f i x) S := by
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    have hstep : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [hstep]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

/-! ## 1. Weyl Integration Theorem on Literal `su2Haar` -/

private lemma integral_sin_zero_pi : ∫ φ in (0 : ℝ)..Real.pi, Real.sin φ = 2 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun φ => -Real.cos φ) (f' := Real.sin)
    (fun φ _ => by
      have hd := (Real.hasDerivAt_cos φ).neg
      convert hd using 1
      ring)
    (Real.continuous_sin.intervalIntegrable 0 Real.pi)
  rw [h, Real.cos_pi, Real.cos_zero]
  norm_num

/-- **Weyl Integration Theorem on literal `su2Haar` (`integral_su2Haar_class_eq_weyl`)**:
For every continuous `f : ℝ → ℝ`, integrating `f (SU2.normTrace g)` against `su2Haar` equals
the Weyl integral `(2 / π) ∫_0^π sin²θ · f(cos θ) dθ`. -/
theorem integral_su2Haar_class_eq_weyl {f : ℝ → ℝ} (hf : Continuous f) :
    ∫ g : SU2, f (SU2.normTrace g) ∂su2Haar = su2WeylIntegral f := by
  have hcont : Continuous (fun g : SU2 => f (SU2.normTrace g)) :=
    hf.comp SU2.continuous_normTrace
  rw [su2Haar_sph_eq hcont]
  unfold sphInt su2WeylIntegral
  have hnt : ∀ θ φ ψ : ℝ, SU2.normTrace (su2Sph θ φ ψ) = Real.cos θ := fun θ φ ψ => rfl
  simp_rw [hnt]
  have hψ : ∀ θ : ℝ, ∫ _ψ in (0 : ℝ)..(2 * Real.pi), f (Real.cos θ) =
      (2 * Real.pi) * f (Real.cos θ) := fun θ => by
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  simp_rw [hψ]
  have hφ : ∀ θ : ℝ,
      ∫ φ in (0 : ℝ)..Real.pi, Real.sin φ * ((2 * Real.pi) * f (Real.cos θ)) =
      (4 * Real.pi) * f (Real.cos θ) := fun θ => by
    have hpull : (fun φ => Real.sin φ * ((2 * Real.pi) * f (Real.cos θ))) =
        fun φ => ((2 * Real.pi) * f (Real.cos θ)) * Real.sin φ := by funext φ; ring
    rw [hpull, intervalIntegral.integral_const_mul, integral_sin_zero_pi]
    ring
  simp_rw [hφ]
  have hθ : (fun θ => Real.sin θ ^ 2 * ((4 * Real.pi) * f (Real.cos θ))) =
      fun θ => (4 * Real.pi) * (Real.sin θ ^ 2 * f (Real.cos θ)) := by funext θ; ring
  rw [hθ, intervalIntegral.integral_const_mul]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp [hpi]; ring

/-- Exact Peter–Weyl character orthonormality on literal `su2Haar`. -/
theorem su2Char_orthonormal_haar (m k : ℕ) :
    ∫ g : SU2, su2Char m g * su2Char k g ∂su2Haar = if m = k then 1 else 0 := by
  have hcont : Continuous (fun x : ℝ => chebyshevU m x * chebyshevU k x) :=
    (chebyshevU_continuous m).mul (chebyshevU_continuous k)
  change ∫ g : SU2, chebyshevU m (SU2.normTrace g) * chebyshevU k (SU2.normTrace g) ∂su2Haar = _
  rw [integral_su2Haar_class_eq_weyl hcont]
  exact su2_char_orthonormal m k

/-! ## 2. Exact Clebsch–Gordan Product Rule and `K₃` Triple Character Integral -/

private lemma chebyshevU_cg_le : ∀ (a b : ℕ), a ≤ b → ∀ x : ℝ,
    chebyshevU a x * chebyshevU b x =
      ∑ r ∈ Finset.range (a + 1), chebyshevU (a + b - 2 * r) x
  | 0, b, _, x => by simp [chebyshevU]
  | 1, b, hab, x => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    have h0 : 1 + (k + 1) - 2 * 0 = k + 2 := by omega
    have h1 : 1 + (k + 1) - 2 * 1 = k := by omega
    rw [h0, h1, chebyshevU_mul_one]
  | a + 2, b, hab, x => by
    have hrec : chebyshevU (a + 2) x = chebyshevU 1 x * chebyshevU (a + 1) x - chebyshevU a x := by
      have := chebyshevU_mul_one a x; linarith
    have ih1 := chebyshevU_cg_le (a + 1) b (by omega) x
    have ih0 := chebyshevU_cg_le a b (by omega) x
    have hstep : chebyshevU 1 x * (chebyshevU (a + 1) x * chebyshevU b x) =
        (∑ r ∈ Finset.range (a + 2), chebyshevU (a + 2 + b - 2 * r) x) +
        (∑ r ∈ Finset.range (a + 2), chebyshevU (a + b - 2 * r) x) := by
      rw [ih1, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hr_le : r ≤ a + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a + 1 + b - 2 * r ≠ 0)
      rw [hk, chebyshevU_mul_one]
      have hk1 : k + 2 = a + 2 + b - 2 * r := by omega
      have hk2 : k = a + b - 2 * r := by omega
      rw [hk1, hk2]
    have hsplit2 : (∑ r ∈ Finset.range (a + 2), chebyshevU (a + b - 2 * r) x) =
        (∑ r ∈ Finset.range (a + 1), chebyshevU (a + b - 2 * r) x) +
        chebyshevU (a + b - 2 * (a + 1)) x :=
      Finset.sum_range_succ (fun r => chebyshevU (a + b - 2 * r) x) (a + 1)
    have htail : a + b - 2 * (a + 1) = a + 2 + b - 2 * (a + 2) := by omega
    have hrhs : (∑ r ∈ Finset.range (a + 2 + 1), chebyshevU (a + 2 + b - 2 * r) x) =
        (∑ r ∈ Finset.range (a + 2), chebyshevU (a + 2 + b - 2 * r) x) +
        chebyshevU (a + 2 + b - 2 * (a + 2)) x :=
      Finset.sum_range_succ (fun r => chebyshevU (a + 2 + b - 2 * r) x) (a + 2)
    rw [hrec, sub_mul, mul_assoc, hstep, ih0, hsplit2, htail, hrhs]
    ring

/-- **Exact Clebsch–Gordan product rule (`chebyshevU_clebsch_gordan`)**:
For all `a b : ℕ` and `x : ℝ`, `U_a(x) * U_b(x) = ∑_{r=0}^{min a b} U_{a + b - 2r}(x)`. -/
theorem chebyshevU_clebsch_gordan (a b : ℕ) (x : ℝ) :
    chebyshevU a x * chebyshevU b x =
      ∑ r ∈ Finset.range (min a b + 1), chebyshevU (a + b - 2 * r) x := by
  by_cases h : a ≤ b
  · rw [min_eq_left h]; exact chebyshevU_cg_le a b h x
  · have h' : b ≤ a := by omega
    rw [mul_comm, min_eq_right h', chebyshevU_cg_le b a h' x]
    refine Finset.sum_congr rfl fun r _ => by congr 1; omega

/-- Exact Clebsch–Gordan product rule on literal `SU2`. -/
theorem su2Char_clebsch_gordan (a b : ℕ) (g : SU2) :
    su2Char a g * su2Char b g =
      ∑ r ∈ Finset.range (min a b + 1), su2Char (a + b - 2 * r) g :=
  chebyshevU_clebsch_gordan a b (SU2.normTrace g)

/-- **Exact `K₃` triple character Haar integral (`su2Char_triple_haar`)**:
`∫ g : SU2, χ_a(g) χ_b(g) χ_c(g) ∂su2Haar = 1` if `(a, b, c)` obeys the `SU(2)` triangle rule
(`a + b + c` even and `a ≤ b + c, b ≤ a + c, c ≤ a + b`), and `0` otherwise. -/
theorem su2Char_triple_haar (a b c : ℕ) :
    ∫ g : SU2, su2Char a g * su2Char b g * su2Char c g ∂su2Haar =
      if Even (a + b + c) ∧ a ≤ b + c ∧ b ≤ a + c ∧ c ≤ a + b then 1 else 0 := by
  have hfun : (fun g : SU2 => su2Char a g * su2Char b g * su2Char c g) =
      fun g => ∑ r ∈ Finset.range (min a b + 1), (su2Char (a + b - 2 * r) g * su2Char c g) := by
    funext g; rw [su2Char_clebsch_gordan, Finset.sum_mul]
  rw [hfun, integral_finset_sum_haar]
  · simp_rw [su2Char_orthonormal_haar]
    by_cases htri : Even (a + b + c) ∧ a ≤ b + c ∧ b ≤ a + c ∧ c ≤ a + b
    · rw [ite_eq_left htri]
      rcases htri with ⟨⟨s, hs⟩, hab, hba, hca⟩
      have hr0_mem : (a + b - c) / 2 ∈ Finset.range (min a b + 1) := by
        rw [Finset.mem_range]; omega
      rw [Finset.sum_eq_single ((a + b - c) / 2)]
      · rw [ite_eq_left (by omega)]
      · intro r hr hne
        rw [Finset.mem_range] at hr
        rw [ite_eq_right (by omega)]
      · intro hnot; exact absurd hr0_mem hnot
    · rw [ite_eq_right htri]
      refine Finset.sum_eq_zero fun r hr => ?_
      rw [Finset.mem_range] at hr
      rw [ite_eq_right]
      intro heq
      apply htri
      refine ⟨⟨a + b - r, by omega⟩, by omega, by omega, by omega⟩
  · intro r _
    have hc : Continuous (fun g : SU2 => su2Char (a + b - 2 * r) g * su2Char c g) :=
      ((chebyshevU_continuous _).comp SU2.continuous_normTrace).mul
        ((chebyshevU_continuous _).comp SU2.continuous_normTrace)
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-! ## 3. Exact `K₂` Link Convolution on Literal `su2Haar` -/

/-- Chebyshev polynomials of the first kind `T_n(x)`. -/
def chebyshevT : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, x => x
  | n + 2, x => 2 * x * chebyshevT (n + 1) x - chebyshevT n x

private lemma chebyshevT_cos : ∀ (n : ℕ) (θ : ℝ),
    chebyshevT n (Real.cos θ) = Real.cos ((n : ℝ) * θ)
  | 0, θ => by simp [chebyshevT]
  | 1, θ => by simp [chebyshevT]
  | n + 2, θ => by
    have h1 := chebyshevT_cos (n + 1) θ
    have h0 := chebyshevT_cos n θ
    have hadd : Real.cos (((n + 2 : ℕ) : ℝ) * θ) =
        Real.cos (((n + 1 : ℕ) : ℝ) * θ) * Real.cos θ -
        Real.sin (((n + 1 : ℕ) : ℝ) * θ) * Real.sin θ := by
      rw [← Real.cos_add]; congr 1; push_cast; ring
    have hsub : Real.cos ((n : ℝ) * θ) =
        Real.cos (((n + 1 : ℕ) : ℝ) * θ) * Real.cos θ +
        Real.sin (((n + 1 : ℕ) : ℝ) * θ) * Real.sin θ := by
      rw [← Real.cos_sub]; congr 1; push_cast; ring
    simp only [chebyshevT]
    linear_combination 2 * Real.cos θ * h1 - h0 - hadd - hsub

private lemma chebyshevT_eq_U_sub : ∀ (n : ℕ) (x : ℝ),
    chebyshevT (n + 1) x = chebyshevU (n + 1) x - x * chebyshevU n x
  | 0, x => by simp [chebyshevT, chebyshevU]; ring
  | 1, x => by simp [chebyshevT, chebyshevU]; ring
  | n + 2, x => by
    have h1 := chebyshevT_eq_U_sub (n + 1) x
    have h0 := chebyshevT_eq_U_sub n x
    simp only [chebyshevT, chebyshevU] at h1 h0 ⊢
    linear_combination 2 * x * h1 - h0

private lemma hasDerivAt_chebyshevT : ∀ (n : ℕ) (x : ℝ),
    HasDerivAt (chebyshevT (n + 1)) (((n : ℝ) + 1) * chebyshevU n x) x
  | 0, x => by
    have h : chebyshevT 1 = id := by funext y; simp [chebyshevT]
    rw [h]; simpa [chebyshevU] using hasDerivAt_id x
  | 1, x => by
    have h : chebyshevT 2 = fun y => 2 * y * y - 1 := by funext y; simp [chebyshevT]
    rw [h]
    have hd : HasDerivAt (fun y : ℝ => 2 * y * y - 1) (2 * 1 * x + 2 * x * 1 - 0) x := by
      exact (((hasDerivAt_id x).const_mul 2).mul (hasDerivAt_id x)).sub (hasDerivAt_const x 1)
    convert hd using 1
    simp [chebyshevU]; ring
  | n + 2, x => by
    have h1 := hasDerivAt_chebyshevT (n + 1) x
    have h0 := hasDerivAt_chebyshevT n x
    have hdef : chebyshevT (n + 3) = fun y => 2 * y * chebyshevT (n + 2) y - chebyshevT (n + 1) y := by
      funext y; simp [chebyshevT]
    rw [hdef]
    have hd := (((hasDerivAt_id x).const_mul 2).mul h1).sub h0
    have hval : (((n + 2 : ℕ) : ℝ) + 1) * chebyshevU (n + 2) x =
        2 * 1 * chebyshevT (n + 2) x + 2 * x * ((((n + 1 : ℕ) : ℝ) + 1) * chebyshevU (n + 1) x) -
          (((n : ℝ) + 1) * chebyshevU n x) := by
      have hTU := chebyshevT_eq_U_sub (n + 1) x
      have hU : chebyshevU (n + 2) x = 2 * x * chebyshevU (n + 1) x - chebyshevU n x := rfl
      push_cast
      linear_combination -2 * hTU + ((n : ℝ) + 1) * hU
    rw [hval]
    exact hd

private lemma integral_sin_mul_chebyshevU (k : ℕ) (θ α : ℝ) :
    ∫ φ in (0 : ℝ)..Real.pi,
        Real.sin φ * chebyshevU k (Real.cos θ * Real.cos α + Real.sin θ * Real.sin α * Real.cos φ) =
      (2 / ((k : ℝ) + 1)) * chebyshevU k (Real.cos θ) * chebyshevU k (Real.cos α) := by
  by_cases hs : Real.sin θ * Real.sin α = 0
  · simp_rw [hs, zero_mul, add_zero]
    rw [intervalIntegral.integral_mul_const, integral_sin_zero_pi]
    rcases mul_eq_zero.mp hs with hst | hsa
    · have hct : Real.cos θ = 1 ∨ Real.cos θ = -1 := by
        have hsq := Real.sin_sq_add_cos_sq θ
        rw [hst] at hsq
        have : Real.cos θ ^ 2 = 1 := by linarith
        exact sq_eq_one_iff.mp this
      rcases hct with h1 | hm1
      · rw [h1, one_mul, chebyshevU_one]
        have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
        field_simp [hk]
      · rw [hm1, neg_one_mul, chebyshevU_neg, chebyshevU_neg_one]
        have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
        field_simp [hk]
    · have hca : Real.cos α = 1 ∨ Real.cos α = -1 := by
        have hsq := Real.sin_sq_add_cos_sq α
        rw [hsa] at hsq
        have : Real.cos α ^ 2 = 1 := by linarith
        exact sq_eq_one_iff.mp this
      rcases hca with h1 | hm1
      · rw [h1, mul_one, chebyshevU_one]
        have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
        field_simp [hk]
      · rw [hm1, mul_neg_one, chebyshevU_neg, chebyshevU_neg_one]
        have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
        field_simp [hk]
  · set c := Real.sin θ * Real.sin α
    have hc : c ≠ 0 := hs
    have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
    let F : ℝ → ℝ := fun φ =>
      -(chebyshevT (k + 1) (Real.cos θ * Real.cos α + c * Real.cos φ)) / (((k : ℝ) + 1) * c)
    have hderiv : ∀ φ ∈ Set.uIcc (0 : ℝ) Real.pi,
        HasDerivAt F
          (Real.sin φ * chebyshevU k (Real.cos θ * Real.cos α + c * Real.cos φ)) φ := fun φ _ => by
      have harg0 : HasDerivAt (fun φ => Real.cos θ * Real.cos α + c * Real.cos φ)
          (0 + c * (-Real.sin φ)) φ :=
        (hasDerivAt_const φ (Real.cos θ * Real.cos α)).add ((Real.hasDerivAt_cos φ).const_mul c)
      have hcomp := (hasDerivAt_chebyshevT k (Real.cos θ * Real.cos α + c * Real.cos φ)).comp φ harg0
      have hF := (hcomp.neg).div_const (((k : ℝ) + 1) * c)
      have hFeq : F = fun x =>
          (-(chebyshevT (k + 1) ∘ fun φ => Real.cos θ * Real.cos α + c * Real.cos φ)) x /
            (((k : ℝ) + 1) * c) := rfl
      have hval : Real.sin φ * chebyshevU k (Real.cos θ * Real.cos α + c * Real.cos φ) =
          -(((k : ℝ) + 1) * chebyshevU k (Real.cos θ * Real.cos α + c * Real.cos φ) *
            (0 + c * -Real.sin φ)) / (((k : ℝ) + 1) * c) := by
        field_simp [hk, hc]; ring
      rw [hFeq, hval]
      exact hF
    have hcont : Continuous (fun φ => Real.sin φ * chebyshevU k (Real.cos θ * Real.cos α + c * Real.cos φ)) :=
      Real.continuous_sin.mul ((chebyshevU_continuous k).comp
        (continuous_const.add (continuous_const.mul Real.continuous_cos)))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 Real.pi)]
    have h0 : Real.cos θ * Real.cos α + c * Real.cos 0 = Real.cos (θ - α) := by
      rw [Real.cos_zero, mul_one, Real.cos_sub]
    have hpi : Real.cos θ * Real.cos α + c * Real.cos Real.pi = Real.cos (θ + α) := by
      rw [Real.cos_pi, Real.cos_add]; ring
    dsimp only [F]
    rw [h0, hpi, chebyshevT_cos, chebyshevT_cos]
    have htrig : Real.cos (((k + 1 : ℕ) : ℝ) * (θ - α)) - Real.cos (((k + 1 : ℕ) : ℝ) * (θ + α)) =
        2 * (Real.sin (((k : ℝ) + 1) * θ) * Real.sin (((k : ℝ) + 1) * α)) := by
      have h1 : Real.cos (((k + 1 : ℕ) : ℝ) * (θ - α)) =
          Real.cos (((k : ℝ) + 1) * θ) * Real.cos (((k : ℝ) + 1) * α) +
          Real.sin (((k : ℝ) + 1) * θ) * Real.sin (((k : ℝ) + 1) * α) := by
        rw [← Real.cos_sub]; congr 1; push_cast; ring
      have h2 : Real.cos (((k + 1 : ℕ) : ℝ) * (θ + α)) =
          Real.cos (((k : ℝ) + 1) * θ) * Real.cos (((k : ℝ) + 1) * α) -
          Real.sin (((k : ℝ) + 1) * θ) * Real.sin (((k : ℝ) + 1) * α) := by
        rw [← Real.cos_add]; congr 1; push_cast; ring
      linarith
    have hUθ := chebyshevU_cos_mul_sin k θ
    have hUα := chebyshevU_cos_mul_sin k α
    have hprod_sin : Real.sin (((k : ℝ) + 1) * θ) * Real.sin (((k : ℝ) + 1) * α) =
        chebyshevU k (Real.cos θ) * chebyshevU k (Real.cos α) * c := by
      calc Real.sin (((k : ℝ) + 1) * θ) * Real.sin (((k : ℝ) + 1) * α)
          = (chebyshevU k (Real.cos θ) * Real.sin θ) * (chebyshevU k (Real.cos α) * Real.sin α) := by
            rw [hUθ, hUα]
        _ = chebyshevU k (Real.cos θ) * chebyshevU k (Real.cos α) * c := by ring
    have hdiff : -(Real.cos (((k + 1 : ℕ) : ℝ) * (θ + α))) / (((k : ℝ) + 1) * c) -
        -(Real.cos (((k + 1 : ℕ) : ℝ) * (θ - α))) / (((k : ℝ) + 1) * c) =
        (Real.cos (((k + 1 : ℕ) : ℝ) * (θ - α)) - Real.cos (((k + 1 : ℕ) : ℝ) * (θ + α))) /
          (((k : ℝ) + 1) * c) := by ring
    rw [hdiff, htrig, hprod_sin]
    field_simp [hk, hc]

/-- Every element `c : SU2` is conjugate in `SU2` to the maximal-torus element
`su2Sph (Real.arccos (SU2.normTrace c)) 0 0`. -/
lemma su2_exists_conj_to_torus (c : SU2) :
    ∃ h : SU2, h * c * h⁻¹ = su2Sph (Real.arccos (SU2.normTrace c)) 0 0 := by
  set α := Real.arccos (SU2.normTrace c)
  set r := Real.sin α
  have hcos : Real.cos α = c.1 0 := Real.cos_arccos (abs_le.mp (SU2.abs_normTrace_le_one c)).1
    (abs_le.mp (SU2.abs_normTrace_le_one c)).2
  have hr_nn : 0 ≤ r := Real.sin_nonneg_of_nonneg_of_le_pi (Real.arccos_nonneg _) (Real.arccos_le_pi _)
  have hr_sq : r ^ 2 = c.1 1 ^ 2 + c.1 2 ^ 2 + c.1 3 ^ 2 := by
    have hc := c.2
    have hsc := Real.sin_sq_add_cos_sq α
    rw [hcos] at hsc; linarith
  have htorus : (su2Sph α 0 0).1 = ![c.1 0, r, 0, 0] := by
    funext i; fin_cases i <;> simp [su2Sph, hcos, r]
  by_cases hr0 : r = 0
  · refine ⟨1, ?_⟩
    apply Subtype.ext; rw [one_mul, inv_one, mul_one, htorus]
    have h1 : c.1 1 = 0 := by nlinarith [sq_nonneg (c.1 2), sq_nonneg (c.1 3)]
    have h2 : c.1 2 = 0 := by nlinarith [sq_nonneg (c.1 1), sq_nonneg (c.1 3)]
    have h3 : c.1 3 = 0 := by nlinarith [sq_nonneg (c.1 1), sq_nonneg (c.1 2)]
    funext i; fin_cases i <;> simp [h1, h2, h3, hr0]
  · have hr_pos : 0 < r := lt_of_le_of_ne hr_nn (Ne.symm hr0)
    by_cases hneg : c.1 1 = -r
    · have h2 : c.1 2 = 0 := by nlinarith [sq_nonneg (c.1 3)]
      have h3 : c.1 3 = 0 := by nlinarith [sq_nonneg (c.1 2)]
      let h : SU2 := ⟨![0, 0, 1, 0], by norm_num⟩
      refine ⟨h, ?_⟩
      apply Subtype.ext; rw [htorus]
      funext i
      rw [su2_mul_val, su2_mul_val, su2_inv_val]
      fin_cases i <;> simp [h, SU2.qmul, SU2.qconj, hneg, h2, h3]
    · have hc1_ge : -r ≤ c.1 1 := by
        have : c.1 1 ^ 2 ≤ r ^ 2 := by nlinarith [sq_nonneg (c.1 2), sq_nonneg (c.1 3)]
        nlinarith
      have hsum_pos : 0 < r + c.1 1 := by
        have hne : r + c.1 1 ≠ 0 := fun h => hneg (by linarith)
        exact lt_of_le_of_ne (by linarith) (Ne.symm hne)
      set d := Real.sqrt (2 * r * (r + c.1 1))
      have hd_pos : 0 < d := Real.sqrt_pos.mpr (by positivity)
      have hd_sq : d ^ 2 = 2 * r * (r + c.1 1) := Real.sq_sqrt (by positivity)
      let h : SU2 := ⟨![0, (c.1 1 + r) / d, c.1 2 / d, c.1 3 / d], by
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        field_simp [hd_pos.ne']
        linear_combination -hr_sq - hd_sq⟩
      refine ⟨h, ?_⟩
      apply Subtype.ext; rw [htorus]
      funext i
      have hd_ne : d ≠ 0 := hd_pos.ne'
      rw [su2_mul_val, su2_mul_val, su2_inv_val]
      fin_cases i
      · change SU2.qmul (SU2.qmul h.1 c.1) (SU2.qconj h.1) 0 = c.1 0
        simp only [h, SU2.qmul, SU2.qconj, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        field_simp [hd_ne]; linear_combination -c.1 0 * hd_sq - c.1 0 * hr_sq
      · change SU2.qmul (SU2.qmul h.1 c.1) (SU2.qconj h.1) 1 = r
        simp only [h, SU2.qmul, SU2.qconj, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        field_simp [hd_ne]; linear_combination -r * hd_sq - (c.1 1 + 2 * r) * hr_sq
      · change SU2.qmul (SU2.qmul h.1 c.1) (SU2.qconj h.1) 2 = 0
        simp only [h, SU2.qmul, SU2.qconj, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        field_simp [hd_ne]; linear_combination -c.1 2 * hr_sq
      · change SU2.qmul (SU2.qmul h.1 c.1) (SU2.qconj h.1) 3 = 0
        simp only [h, SU2.qmul, SU2.qconj, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        field_simp [hd_ne]; linear_combination -c.1 3 * hr_sq

/-- **Exact `K₂` Link Convolution Identity on Literal `su2Haar` (`su2Char_conv_haar`)**:
For all `m k : ℕ` and all `a b : SU2`,
`∫ g : SU2, su2Char m (a * g) * su2Char k (g⁻¹ * b) ∂su2Haar = (if m = k then 1 / (m + 1) else 0) * su2Char m (a * b)`. -/
theorem su2Char_conv_haar (m k : ℕ) (a b : SU2) :
    ∫ g : SU2, su2Char m (a * g) * su2Char k (g⁻¹ * b) ∂su2Haar =
      (if m = k then (1 : ℝ) / ((m : ℝ) + 1) else 0) * su2Char m (a * b) := by
  have hshift :
      (∫ g : SU2, su2Char m (a * g) * su2Char k (g⁻¹ * b) ∂su2Haar) =
      ∫ g : SU2, su2Char m g * su2Char k (g⁻¹ * (a * b)) ∂su2Haar := by
    rw [← integral_su2Haar_mul_left a⁻¹ (fun g => su2Char m (a * g) * su2Char k (g⁻¹ * b))]
    refine integral_congr_ae (Eventually.of_forall fun g => ?_)
    dsimp only
    have h1 : a * (a⁻¹ * g) = g := by group
    have h2 : (a⁻¹ * g)⁻¹ * b = g⁻¹ * (a * b) := by group
    rw [h1, h2]
  rw [hshift]
  set c := a * b
  set α := Real.arccos (SU2.normTrace c)
  obtain ⟨h, hh⟩ := su2_exists_conj_to_torus c
  have hconj :
      (∫ g : SU2, su2Char m g * su2Char k (g⁻¹ * c) ∂su2Haar) =
      ∫ g : SU2, su2Char m g * su2Char k (g⁻¹ * su2Sph α 0 0) ∂su2Haar := by
    have h1 := integral_su2Haar_mul_left h⁻¹ (fun g => su2Char m g * su2Char k (g⁻¹ * c))
    have h2 := integral_su2Haar_mul_right h (fun g => su2Char m (h⁻¹ * g) * su2Char k ((h⁻¹ * g)⁻¹ * c))
    rw [← h1, ← h2]
    refine integral_congr_ae (Eventually.of_forall fun g => ?_)
    dsimp only
    have hm : SU2.normTrace (h⁻¹ * (g * h)) = SU2.normTrace g := by
      rw [← mul_assoc, SU2.normTrace_mul_comm, ← mul_assoc, mul_inv_cancel, one_mul]
    have hk : SU2.normTrace ((h⁻¹ * (g * h))⁻¹ * c) = SU2.normTrace (g⁻¹ * su2Sph α 0 0) := by
      have heq : (h⁻¹ * (g * h))⁻¹ * c = h⁻¹ * (g⁻¹ * (h * c * h⁻¹)) * h := by group
      rw [heq, ← hh]
      have hconj_nt : SU2.normTrace (h⁻¹ * (g⁻¹ * (h * c * h⁻¹)) * h) =
          SU2.normTrace (g⁻¹ * (h * c * h⁻¹)) := by
        rw [SU2.normTrace_mul_comm, ← mul_assoc, mul_inv_cancel, one_mul]
      rw [hconj_nt]
    simp only [su2Char, hm, hk]
  rw [hconj]
  have hcont : Continuous (fun g : SU2 => su2Char m g * su2Char k (g⁻¹ * su2Sph α 0 0)) :=
    ((chebyshevU_continuous m).comp SU2.continuous_normTrace).mul
      ((chebyshevU_continuous k).comp
        (SU2.continuous_normTrace.comp ((continuous_inv (G := SU2)).mul continuous_const)))
  rw [su2Haar_sph_eq hcont]
  unfold sphInt
  have hnt1 : ∀ θ φ ψ : ℝ, su2Char m (su2Sph θ φ ψ) = chebyshevU m (Real.cos θ) := fun _ _ _ => rfl
  have hnt2 : ∀ θ φ ψ : ℝ, su2Char k ((su2Sph θ φ ψ)⁻¹ * su2Sph α 0 0) =
      chebyshevU k (Real.cos θ * Real.cos α + Real.sin θ * Real.sin α * Real.cos φ) := fun θ φ ψ => by
    unfold su2Char
    congr 1
    rw [SU2.normTrace_mul_comm, SU2.normTrace_mul_inv]
    simp only [SU2.inner, su2Sph, Real.cos_zero, Real.sin_zero, mul_one, mul_zero,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  simp_rw [hnt1, hnt2]
  have hψ : ∀ θ φ : ℝ,
      ∫ _ψ in (0 : ℝ)..(2 * Real.pi),
        chebyshevU m (Real.cos θ) *
          chebyshevU k (Real.cos θ * Real.cos α + Real.sin θ * Real.sin α * Real.cos φ) =
      (2 * Real.pi) * (chebyshevU m (Real.cos θ) *
        chebyshevU k (Real.cos θ * Real.cos α + Real.sin θ * Real.sin α * Real.cos φ)) := fun θ φ => by
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  simp_rw [hψ]
  have hφ : ∀ θ : ℝ,
      ∫ φ in (0 : ℝ)..Real.pi,
        Real.sin φ * ((2 * Real.pi) * (chebyshevU m (Real.cos θ) *
          chebyshevU k (Real.cos θ * Real.cos α + Real.sin θ * Real.sin α * Real.cos φ))) =
      ((4 * Real.pi) / ((k : ℝ) + 1)) * chebyshevU k (Real.cos α) *
        (chebyshevU m (Real.cos θ) * chebyshevU k (Real.cos θ)) := fun θ => by
    have hpull : (fun φ => Real.sin φ * ((2 * Real.pi) * (chebyshevU m (Real.cos θ) *
          chebyshevU k (Real.cos θ * Real.cos α + Real.sin θ * Real.sin α * Real.cos φ)))) =
        fun φ => ((2 * Real.pi) * chebyshevU m (Real.cos θ)) *
          (Real.sin φ * chebyshevU k (Real.cos θ * Real.cos α + Real.sin θ * Real.sin α * Real.cos φ)) := by
      funext φ; ring
    rw [hpull, intervalIntegral.integral_const_mul, integral_sin_mul_chebyshevU]
    ring
  simp_rw [hφ]
  have hθ : (fun θ => Real.sin θ ^ 2 * (((4 * Real.pi) / ((k : ℝ) + 1)) * chebyshevU k (Real.cos α) *
        (chebyshevU m (Real.cos θ) * chebyshevU k (Real.cos θ)))) =
      fun θ => (((4 * Real.pi) / ((k : ℝ) + 1)) * chebyshevU k (Real.cos α)) *
        (Real.sin θ ^ 2 * (chebyshevU m (Real.cos θ) * chebyshevU k (Real.cos θ))) := by
    funext θ; ring
  rw [hθ, intervalIntegral.integral_const_mul]
  have horth := su2_char_orthonormal m k
  unfold su2WeylIntegral at horth
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hint_eq : ∫ θ in (0 : ℝ)..Real.pi,
      Real.sin θ ^ 2 * (chebyshevU m (Real.cos θ) * chebyshevU k (Real.cos θ)) =
      (Real.pi / 2) * (if m = k then (1 : ℝ) else 0) := by
    have h1 := congr_arg (fun z => (Real.pi / 2) * z) horth
    dsimp only at h1
    have hcancel : (Real.pi / 2) * (2 / Real.pi) = 1 := by field_simp [hpi]
    rw [← mul_assoc, hcancel, one_mul] at h1
    exact h1
  rw [hint_eq]
  have hcosα : Real.cos α = SU2.normTrace c := Real.cos_arccos
    (abs_le.mp (SU2.abs_normTrace_le_one c)).1 (abs_le.mp (SU2.abs_normTrace_le_one c)).2
  by_cases hmk : m = k
  · subst hmk
    simp only [ite_true, su2Char, hcosα]
    have hm : ((m : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hpi, hm]; ring
  · simp [hmk]

/-! ## 4. Exact Peter–Weyl Character Expansion of the Wilson Boltzmann Weight -/

private lemma su2WeylIntegral_mul_pow_eq_zero {h : ℝ → ℝ} (hh : ContinuousOn h (Icc (-1) 1))
    (horth : ∀ k : ℕ, su2WeylIntegral (fun x => h x * chebyshevU k x) = 0) :
    ∀ n : ℕ, su2WeylIntegral (fun x => h x * x ^ n) = 0 := by
  suffices hlin : ∀ n : ℕ, ∃ c : ℕ → ℝ, ∀ x : ℝ,
      x ^ n = ∑ k ∈ Finset.range (n + 1), c k * chebyshevU k x by
    intro n
    obtain ⟨c, hc⟩ := hlin n
    have hfun : (fun x => h x * x ^ n) =
        fun x => ∑ k ∈ Finset.range (n + 1), (c k * (h x * chebyshevU k x)) := by
      funext x; rw [hc x, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hfun]
    have hsum : ∀ s : Finset ℕ,
        su2WeylIntegral (fun x => ∑ k ∈ s, c k * (h x * chebyshevU k x)) =
          ∑ k ∈ s, c k * su2WeylIntegral (fun x => h x * chebyshevU k x) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [su2WeylIntegral]
      | insert a s ha ih =>
        have hstep : (fun x => ∑ k ∈ insert a s, c k * (h x * chebyshevU k x)) =
            fun x => c a * (h x * chebyshevU a x) + ∑ k ∈ s, c k * (h x * chebyshevU k x) := by
          funext x; exact Finset.sum_insert ha
        rw [hstep, Finset.sum_insert ha, ← ih, su2WeylIntegral_add, su2WeylIntegral_smul]
        · exact continuousOn_const.mul (hh.mul (chebyshevU_continuous a).continuousOn)
        · exact continuousOn_finset_sum_real s (Icc (-1) 1) _ fun k _ =>
            continuousOn_const.mul (hh.mul (chebyshevU_continuous k).continuousOn)
    rw [hsum]
    exact Finset.sum_eq_zero fun k _ => by rw [horth k, mul_zero]
  intro n
  induction n with
  | zero =>
    refine ⟨fun _ => 1, fun x => by simp [chebyshevU]⟩
  | succ n ih =>
    obtain ⟨c, hc⟩ := ih
    let c' : ℕ → ℝ := fun j =>
      (if 1 ≤ j ∧ j - 1 ≤ n then c (j - 1) / 2 else 0) +
      (if j + 1 ≤ n then c (j + 1) / 2 else 0)
    refine ⟨c', fun x => ?_⟩
    rw [pow_succ', hc x, Finset.mul_sum]
    have hterm : ∀ k ∈ Finset.range (n + 1),
        x * (c k * chebyshevU k x) =
          (c k / 2) * chebyshevU (k + 1) x +
          if 1 ≤ k then (c k / 2) * chebyshevU (k - 1) x else 0 := fun k _ => by
      cases k with
      | zero => simp [chebyshevU]; ring
      | succ k =>
        have hcg : 2 * x * chebyshevU (k + 1) x = chebyshevU (k + 2) x + chebyshevU k x := by
          have h1 := chebyshevU_mul_one k x
          change (2 * x) * chebyshevU (k + 1) x = chebyshevU (k + 2) x + chebyshevU k x at h1
          exact h1
        have h1 : 1 ≤ k + 1 := by omega
        rw [ite_eq_left h1, Nat.add_sub_cancel]
        linear_combination (c (k + 1) / 2) * hcg
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    have h1 : (∑ k ∈ Finset.range (n + 1), (c k / 2) * chebyshevU (k + 1) x) =
        ∑ j ∈ Finset.range (n + 2),
          (if 1 ≤ j ∧ j - 1 ≤ n then c (j - 1) / 2 else 0) * chebyshevU j x := by
      symm
      rw [Finset.sum_range_succ']
      simp only [show ¬(1 ≤ 0 ∧ 0 - 1 ≤ n) by omega, ↓reduceIte, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_range] at hk
      rw [ite_eq_left (by omega), Nat.add_sub_cancel]
    have h2 : (∑ k ∈ Finset.range (n + 1), if 1 ≤ k then (c k / 2) * chebyshevU (k - 1) x else 0) =
        ∑ j ∈ Finset.range (n + 2),
          (if j + 1 ≤ n then c (j + 1) / 2 else 0) * chebyshevU j x := by
      rw [Finset.sum_range_succ']
      simp only [show ¬(1 ≤ 0) by omega, ↓reduceIte, add_zero]
      symm
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      simp only [show ¬(n + 1 + 1 ≤ n) by omega, show ¬(n + 1 ≤ n) by omega, ↓reduceIte,
        zero_mul, add_zero]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_range] at hk
      rw [ite_eq_left (by omega), ite_eq_left (by omega), Nat.add_sub_cancel]
    rw [h1, h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by simp only [c']; ring

private lemma su2WeylIntegral_eq_zero_of_orth {h : ℝ → ℝ} (hh : ContinuousOn h (Icc (-1) 1))
    (horth : ∀ k : ℕ, su2WeylIntegral (fun x => h x * chebyshevU k x) = 0) :
    ∀ x ∈ Icc (-1 : ℝ) 1, h x = 0 := by
  have hpow := su2WeylIntegral_mul_pow_eq_zero hh horth
  let K := Set.Icc (-1 : ℝ) 1
  let proj : ℝ → K := Set.projIcc (-1 : ℝ) 1 (by norm_num)
  have hproj_cont : Continuous proj := continuous_projIcc
  have hproj_eq : ∀ x (hx : x ∈ K), proj x = ⟨x, hx⟩ := fun x hx => Set.projIcc_of_mem _ hx
  let idC : C(K, ℝ) := ⟨fun x => (x : ℝ), continuous_subtypeVal⟩
  let polyAlg : Subalgebra ℝ C(K, ℝ) := Algebra.adjoin ℝ ({idC} : Set C(K, ℝ))
  have hsep : polyAlg.SeparatesPoints := fun x y hxy => by
    refine ⟨idC, ⟨idC, Algebra.subset_adjoin (Set.mem_singleton idC), rfl⟩,
      fun heq => hxy (Subtype.ext heq)⟩
  have hdense := ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints polyAlg hsep
  let hC : C(K, ℝ) := ⟨fun x => h x.1, hh.comp_continuous continuous_subtypeVal fun x => x.2⟩
  have hpoly_zero : ∀ p ∈ polyAlg,
      su2WeylIntegral (fun x => h x * p (proj x)) = 0 := by
    let monSpan : Submodule ℝ C(K, ℝ) := Submodule.span ℝ {m | ∃ n : ℕ, m = idC ^ n}
    have hmul : ∀ f ∈ monSpan, ∀ g ∈ monSpan, f * g ∈ monSpan := by
      intro f hf
      refine Submodule.span_induction (p := fun f _ => ∀ g ∈ monSpan, f * g ∈ monSpan) ?_ ?_ ?_ ?_ hf
      · rintro _ ⟨n1, rfl⟩ g hg
        refine Submodule.span_induction (p := fun g _ => idC ^ n1 * g ∈ monSpan) ?_ ?_ ?_ ?_ hg
        · rintro _ ⟨n2, rfl⟩; exact Submodule.subset_span ⟨n1 + n2, by rw [pow_add]⟩
        · simp
        · intro u v _ _ hu hv; rw [mul_add]; exact monSpan.add_mem hu hv
        · intro r u _ hu; rw [mul_smul_comm]; exact monSpan.smul_mem r hu
      · intro g _; simp
      · intro u v _ _ hu hv g hg; rw [add_mul]; exact monSpan.add_mem (hu g hg) (hv g hg)
      · intro r u _ hu g hg; rw [smul_mul_assoc]; exact monSpan.smul_mem r (hu g hg)
    let monAlg : Subalgebra ℝ C(K, ℝ) :=
      { carrier := monSpan
        one_mem' := Submodule.subset_span ⟨0, by simp⟩
        mul_mem' := fun {x y} hx hy => hmul x hx y hy
        add_mem' := fun {x y} hx hy => monSpan.add_mem hx hy
        zero_mem' := monSpan.zero_mem
        algebraMap_mem' := fun r => by
          rw [Algebra.algebraMap_eq_smul_one]
          exact monSpan.smul_mem r (Submodule.subset_span ⟨0, by simp⟩) }
    have hle : polyAlg ≤ monAlg :=
      Algebra.adjoin_le (Set.singleton_subset_iff.mpr (Submodule.subset_span ⟨1, by simp⟩))
    intro p hp
    have hp' : p ∈ monSpan := hle hp
    refine Submodule.span_induction
      (p := fun p _ => su2WeylIntegral (fun x => h x * p (proj x)) = 0)
      ?_ ?_ ?_ ?_ hp'
    · rintro _ ⟨n, rfl⟩
      have heq : su2WeylIntegral (fun x => h x * (idC ^ n) (proj x)) =
          su2WeylIntegral (fun x => h x * x ^ n) := by
        unfold su2WeylIntegral
        congr 1
        refine intervalIntegral.integral_congr fun θ _ => ?_
        dsimp only
        have hmem : Real.cos θ ∈ K := ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩
        rw [hproj_eq (Real.cos θ) hmem]
        simp [idC]
      rw [heq, hpow n]
    · simp [su2WeylIntegral]
    · intro u v _ _ hu hv
      have hadd : (fun x => h x * (u + v) (proj x)) =
          fun x => h x * u (proj x) + h x * v (proj x) := by
        funext x; simp [mul_add]
      have hcu : ContinuousOn (fun x => h x * u (proj x)) K :=
        hh.mul (u.continuous.comp hproj_cont).continuousOn
      have hcv : ContinuousOn (fun x => h x * v (proj x)) K :=
        hh.mul (v.continuous.comp hproj_cont).continuousOn
      rw [hadd, su2WeylIntegral_add hcu hcv, hu, hv, add_zero]
    · intro r u _ hu
      have hsm : (fun x => h x * (r • u) (proj x)) =
          fun x => r * (h x * u (proj x)) := by
        funext x; simp [mul_left_comm]
      rw [hsm, su2WeylIntegral_smul, hu, mul_zero]
  have hh2_zero : su2WeylIntegral (fun x => h x * h x) = 0 := by
    have hnn : 0 ≤ su2WeylIntegral (fun x => h x * h x) :=
      su2WeylIntegral_nonneg fun x _ => mul_self_nonneg (h x)
    have hle_eps : ∀ ε > 0, su2WeylIntegral (fun x => h x * h x) ≤ ε := by
      intro ε hε
      have hM : ∃ M > 0, ∀ x ∈ K, |h x| ≤ M := by
        obtain ⟨x₀, _, hx₀⟩ := isCompact_Icc.exists_isMaxOn ⟨0, by norm_num⟩ hh.abs
        exact ⟨|h x₀| + 1, by positivity, fun x hx => le_trans (hx₀ hx) (by linarith)⟩
      rcases hM with ⟨M, hMpos, hMle⟩
      have hmem : hC ∈ polyAlg.topologicalClosure := by rw [hdense]; trivial
      change hC ∈ closure (polyAlg : Set C(K, ℝ)) at hmem
      rw [Metric.mem_closure_iff] at hmem
      obtain ⟨p, hp_mem, hdist⟩ := hmem (ε / M) (div_pos hε hMpos)
      have hpt : ∀ x : K, |h x.1 - p x| ≤ ε / M := fun x => by
        have hle := ContinuousMap.dist_apply_le_dist x (f := hC) (g := p)
        exact le_trans (by simpa [Real.dist_eq, hC] using hle) hdist.le
      have h0 := hpoly_zero p hp_mem
      have hsub_eq : su2WeylIntegral (fun x => h x * h x) =
          su2WeylIntegral (fun x => h x * (h x - p (proj x))) := by
        rw [← sub_zero (su2WeylIntegral (fun x => h x * h x)), ← h0]
        have hc1 : ContinuousOn (fun x => h x * h x) K := hh.mul hh
        have hc2 : ContinuousOn (fun x => h x * p (proj x)) K :=
          hh.mul (p.continuous.comp hproj_cont).continuousOn
        rw [← su2WeylIntegral_sub hc1 hc2]
        unfold su2WeylIntegral; congr 1
        refine intervalIntegral.integral_congr fun θ _ => by ring
      rw [hsub_eq]
      have hdom : su2WeylIntegral (fun x => h x * (h x - p (proj x))) ≤
          su2WeylIntegral (fun _ => ε) := by
        refine su2WeylIntegral_mono
          (hh.mul (hh.sub (p.continuous.comp hproj_cont).continuousOn))
          continuousOn_const fun x hx => ?_
        rw [hproj_eq x hx]
        calc h x * (h x - p ⟨x, hx⟩)
            ≤ |h x * (h x - p ⟨x, hx⟩)| := le_abs_self _
          _ = |h x| * |h x - p ⟨x, hx⟩| := abs_mul _ _
          _ ≤ M * (ε / M) := mul_le_mul (hMle x hx) (hpt ⟨x, hx⟩) (abs_nonneg _) hMpos.le
          _ = ε := mul_div_cancel₀ ε hMpos.ne'
      have hconst : su2WeylIntegral (fun _ => ε) = ε := by
        have := su2WeylIntegral_smul ε (fun _ => (1 : ℝ))
        simpa [su2WeylIntegral_one] using this
      linarith
    by_contra hne
    have hpos : 0 < su2WeylIntegral (fun x => h x * h x) := lt_of_le_of_ne hnn (Ne.symm hne)
    linarith [hle_eps (su2WeylIntegral (fun x => h x * h x) / 2) (half_pos hpos)]
  have hopen : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, h x = 0 := by
    intro x hx
    by_contra hne
    have hθ_pos : 0 < Real.arccos x := Real.arccos_pos.mpr hx.2
    have hθ_lt : Real.arccos x < Real.pi := Real.arccos_lt_pi.mpr hx.1
    have hcos : Real.cos (Real.arccos x) = x := Real.cos_arccos hx.1.le hx.2.le
    have hgt := su2WeylIntegral_pos (f := fun y => h y * h y) (hh.mul hh)
      (fun y _ => mul_self_nonneg (h y)) ⟨hθ_pos, hθ_lt⟩
      (by rw [hcos]; exact mul_self_pos.mpr hne)
    linarith
  intro x hx
  have hcl : x ∈ closure (Set.Ioo (-1 : ℝ) 1) := by
    rw [closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)]; exact hx
  have hsub : Set.Ioo (-1 : ℝ) 1 ⊆ K := Set.Ioo_subset_Icc_self
  have hlim := hh.continuousWithinAt hx
  have hlim_ioo : Tendsto h (𝓝[Set.Ioo (-1 : ℝ) 1] x) (𝓝 (h x)) :=
    hlim.mono_left (nhdsWithin_mono x hsub)
  have hlim_zero : Tendsto h (𝓝[Set.Ioo (-1 : ℝ) 1] x) (𝓝 0) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun y hy => (hopen y hy).symm)
  have hnebot : (𝓝[Set.Ioo (-1 : ℝ) 1] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl
  exact tendsto_nhds_unique hlim_ioo hlim_zero

/-- **Exact Wilson Plaquette Boltzmann Weight Character Expansion on Literal `SU2`
(`su2_wilson_boltzmann_char_expansion`)**:
For every real coupling `β` and every `g : SU2`,
`exp (β * SU2.normTrace g) = ∑' m : ℕ, wilsonCharCoeff β m * su2Char m g`. -/
theorem su2_wilson_boltzmann_char_expansion (β : ℝ) (g : SU2) :
    Real.exp (β * SU2.normTrace g) = ∑' m : ℕ, wilsonCharCoeff β m * su2Char m g := by
  let F : ℕ → ℝ → ℝ := fun m x => wilsonCharCoeff β m * chebyshevU m x
  let M : ℕ → ℝ := fun m => ((m : ℝ) + 1) * |wilsonCharCoeff β m|
  have hMsum : Summable M := wilsonCharCoeff_summable β
  have hFbound : ∀ m, ∀ x ∈ Icc (-1 : ℝ) 1, |F m x| ≤ M m := fun m x hx => by
    dsimp only [F, M]
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (abs_chebyshevU_le_of_abs_le_one m (abs_le.mpr hx)) (abs_nonneg _)
  have hScont : ContinuousOn (fun x => ∑' m, F m x) (Icc (-1) 1) := by
    have hK : Continuous (fun x : Icc (-1 : ℝ) 1 => ∑' m, F m x.1) :=
      continuous_tsum (fun m => (continuous_const.mul (chebyshevU_continuous m)).comp continuous_subtypeVal)
        hMsum (fun m x => by simpa [Real.norm_eq_abs] using hFbound m x.1 x.2)
    exact continuousOn_iff_continuous_domRestrict.mpr hK
  let h : ℝ → ℝ := fun x => Real.exp (β * x) - ∑' m, F m x
  have hhcont : ContinuousOn h (Icc (-1) 1) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.sub hScont
  have horth : ∀ k : ℕ, su2WeylIntegral (fun x => h x * chebyshevU k x) = 0 := fun k => by
    have hsplit : (fun x => h x * chebyshevU k x) =
        fun x => Real.exp (β * x) * chebyshevU k x - (∑' m, F m x) * chebyshevU k x := by
      funext x; dsimp only [h]; ring
    have hcA : ContinuousOn (fun x => Real.exp (β * x) * chebyshevU k x) (Icc (-1) 1) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
        (chebyshevU_continuous k).continuousOn
    have hcB : ContinuousOn (fun x => (∑' m, F m x) * chebyshevU k x) (Icc (-1) 1) :=
      hScont.mul (chebyshevU_continuous k).continuousOn
    rw [hsplit, su2WeylIntegral_sub hcA hcB]
    have htsum_mul : (fun x => (∑' m, F m x) * chebyshevU k x) =
        fun x => ∑' m, (F m x * chebyshevU k x) := by
      funext x; exact (tsum_mul_right (a := chebyshevU k x)).symm
    rw [htsum_mul, su2WeylIntegral_tsum (F := fun m x => F m x * chebyshevU k x)
      (M := fun m => ((k : ℝ) + 1) * M m)
      (fun m => (continuous_const.mul (chebyshevU_continuous m)).continuousOn.mul
        (chebyshevU_continuous k).continuousOn)
      (fun m x hx => by
        rw [abs_mul, mul_comm ((k : ℝ) + 1)]
        exact mul_le_mul (hFbound m x hx)
          (abs_chebyshevU_le_of_abs_le_one k (abs_le.mpr hx)) (abs_nonneg _) (by positivity))
      (hMsum.mul_left _)]
    have heval : ∀ m : ℕ, su2WeylIntegral (fun x => F m x * chebyshevU k x) =
        if m = k then wilsonCharCoeff β k else 0 := fun m => by
      have hsm : (fun x => F m x * chebyshevU k x) =
          fun x => wilsonCharCoeff β m * (chebyshevU m x * chebyshevU k x) := by
        funext x; dsimp only [F]; ring
      rw [hsm, su2WeylIntegral_smul, su2_char_orthonormal m k]
      split_ifs with hmk
      · subst hmk; ring
      · ring
    simp_rw [heval]
    have hts : (∑' m : ℕ, if m = k then wilsonCharCoeff β k else 0) = wilsonCharCoeff β k :=
      tsum_ite_eq k (fun _ => wilsonCharCoeff β k)
    rw [hts]
    change wilsonCharCoeff β k - wilsonCharCoeff β k = 0
    ring
  have hzero := su2WeylIntegral_eq_zero_of_orth hhcont horth (SU2.normTrace g)
    (abs_le.mp (SU2.abs_normTrace_le_one g))
  dsimp only [h, F] at hzero
  change Real.exp (β * SU2.normTrace g) = ∑' m, wilsonCharCoeff β m * chebyshevU m (SU2.normTrace g)
  linarith

/-- Normalized Bessel-ratio form of the literal Wilson plaquette expansion on `SU2` (`β ≠ 0`). -/
theorem su2_wilson_boltzmann_bessel_expansion {β : ℝ} (hβ : β ≠ 0) (g : SU2) :
    Real.exp (β * SU2.normTrace g) / wilsonCharCoeff β 0 =
      ∑' m : ℕ, (((m : ℝ) + 1) * (su2BesselI (m + 1) β / su2BesselI 1 β)) * su2Char m g := by
  rw [su2_wilson_boltzmann_char_expansion β g, ← tsum_div_const]
  congr 1; funext m
  have hrat := su2WilsonRatio_eq_besselI_div hβ m
  unfold su2WilsonRatio at hrat
  have hm : ((m : ℝ) + 1) ≠ 0 := by positivity
  have hc0 : wilsonCharCoeff β 0 ≠ 0 := (wilsonCharCoeff_zero_pos β).ne'
  rw [← hrat]
  field_simp [hm, hc0]

/-! ## 5. Exact Fundamental `K₄` Tetrahedral Corner Integral on Literal `su2Haar` -/

private lemma su2Haar_normTrace_sq :
    ∫ g : SU2, (SU2.normTrace g) ^ 2 ∂su2Haar = 1 / 4 := by
  rw [integral_su2Haar_class_eq_weyl (f := fun x : ℝ => x ^ 2) (continuous_pow 2)]
  have hpoly : (fun x : ℝ => x ^ 2) = fun x => (1 / 4 : ℝ) * chebyshevU 2 x + (1 / 4 : ℝ) * chebyshevU 0 x := by
    funext x; simp [chebyshevU]; ring
  rw [hpoly, su2WeylIntegral_add
    (f := fun x => (1 / 4 : ℝ) * chebyshevU 2 x) (g := fun x => (1 / 4 : ℝ) * chebyshevU 0 x)
    (continuousOn_const.mul (chebyshevU_continuous 2).continuousOn)
    (continuousOn_const.mul (chebyshevU_continuous 0).continuousOn),
    su2WeylIntegral_smul, su2WeylIntegral_smul]
  have h20 : su2WeylIntegral (chebyshevU 2) = 0 := by
    simpa [chebyshevU] using su2_char_orthonormal 2 0
  have h00 : su2WeylIntegral (chebyshevU 0) = 1 := by
    simpa [chebyshevU] using su2WeylIntegral_one
  rw [h20, h00]; norm_num

private lemma su2Haar_normTrace_pow_four :
    ∫ g : SU2, (SU2.normTrace g) ^ 4 ∂su2Haar = 1 / 8 := by
  rw [integral_su2Haar_class_eq_weyl (f := fun x : ℝ => x ^ 4) (continuous_pow 4)]
  have hpoly : (fun x : ℝ => x ^ 4) =
      fun x => (1 / 16 : ℝ) * (chebyshevU 2 x * chebyshevU 2 x) +
               (1 / 8 : ℝ) * chebyshevU 2 x + (1 / 16 : ℝ) * chebyshevU 0 x := by
    funext x; simp [chebyshevU]; ring
  have hc1 : ContinuousOn (fun x => (1 / 16 : ℝ) * (chebyshevU 2 x * chebyshevU 2 x)) (Icc (-1) 1) :=
    continuousOn_const.mul ((chebyshevU_continuous 2).mul (chebyshevU_continuous 2)).continuousOn
  have hc2 : ContinuousOn (fun x => (1 / 8 : ℝ) * chebyshevU 2 x) (Icc (-1) 1) :=
    continuousOn_const.mul (chebyshevU_continuous 2).continuousOn
  have hc3 : ContinuousOn (fun x => (1 / 16 : ℝ) * chebyshevU 0 x) (Icc (-1) 1) :=
    continuousOn_const.mul (chebyshevU_continuous 0).continuousOn
  rw [hpoly,
    su2WeylIntegral_add
      (f := fun x => (1 / 16 : ℝ) * (chebyshevU 2 x * chebyshevU 2 x) + (1 / 8 : ℝ) * chebyshevU 2 x)
      (g := fun x => (1 / 16 : ℝ) * chebyshevU 0 x) (hc1.add hc2) hc3,
    su2WeylIntegral_add
      (f := fun x => (1 / 16 : ℝ) * (chebyshevU 2 x * chebyshevU 2 x))
      (g := fun x => (1 / 8 : ℝ) * chebyshevU 2 x) hc1 hc2,
    su2WeylIntegral_smul, su2WeylIntegral_smul, su2WeylIntegral_smul]
  have h22 : su2WeylIntegral (fun x => chebyshevU 2 x * chebyshevU 2 x) = 1 := by
    simpa using su2_char_orthonormal 2 2
  have h20 : su2WeylIntegral (chebyshevU 2) = 0 := by
    simpa [chebyshevU] using su2_char_orthonormal 2 0
  have h00 : su2WeylIntegral (chebyshevU 0) = 1 := by
    simpa [chebyshevU] using su2WeylIntegral_one
  rw [h22, h20, h00]; norm_num

private lemma su2Haar_coord_mul (i j : Fin 4) :
    ∫ g : SU2, g.1 i * g.1 j ∂su2Haar = if i = j then 1 / 4 else 0 := by
  have hsym : ∀ a : SU2, ∫ g : SU2, g.1 0 * (a * g).1 0 ∂su2Haar = (1 / 4 : ℝ) * a.1 0 := fun a => by
    have hconv := su2Char_conv_haar 1 1 1 a⁻¹
    simp only [ite_true, one_mul, su2Char, chebyshevU, SU2.normTrace_inv] at hconv
    have hrewrite : (fun g : SU2 => (2 * SU2.normTrace g) * (2 * SU2.normTrace (g⁻¹ * a⁻¹))) =
        fun g => 4 * (g.1 0 * (a * g).1 0) := by
      funext g
      have hinv : SU2.normTrace (g⁻¹ * a⁻¹) = SU2.normTrace (a * g) := by
        rw [← SU2.normTrace_inv, mul_inv_rev, inv_inv, inv_inv]
      rw [hinv]; simp only [SU2.normTrace]; ring
    rw [hrewrite, integral_const_mul] at hconv
    have hnt : SU2.normTrace a = a.1 0 := rfl
    rw [hnt] at hconv
    linarith
  let qbasis : Fin 4 → SU2
    | 0 => ⟨![1, 0, 0, 0], by norm_num⟩
    | 1 => ⟨![0, 1, 0, 0], by norm_num⟩
    | 2 => ⟨![0, 0, 1, 0], by norm_num⟩
    | 3 => ⟨![0, 0, 0, 1], by norm_num⟩
  have hbasis_mul : ∀ k : Fin 4, ∀ g : SU2, ((qbasis k)⁻¹ * g).1 0 = g.1 k := fun k g => by
    rw [su2_mul_val, su2_inv_val]
    fin_cases k <;> simp [qbasis, SU2.qmul, SU2.qconj]
  have h1 : (∫ g : SU2, g.1 i * g.1 j ∂su2Haar) =
      ∫ g : SU2, g.1 0 * ((qbasis j)⁻¹ * qbasis i * g).1 0 ∂su2Haar := by
    rw [← integral_su2Haar_mul_left (qbasis i) (fun g => g.1 i * g.1 j)]
    refine integral_congr_ae (Eventually.of_forall fun g => ?_)
    dsimp only
    have hi : (qbasis i * g).1 i = g.1 0 := by
      have := hbasis_mul i (qbasis i * g)
      simpa [← mul_assoc] using this.symm
    have hj : (qbasis i * g).1 j = ((qbasis j)⁻¹ * qbasis i * g).1 0 := by
      rw [mul_assoc, hbasis_mul j (qbasis i * g)]
    rw [hi, hj]
  rw [h1, hsym ((qbasis j)⁻¹ * qbasis i), su2_mul_val, su2_inv_val]
  fin_cases i <;> fin_cases j <;> simp [qbasis, SU2.qmul, SU2.qconj]

private lemma su2Haar_inner_mul_inner (a b : SU2) :
    ∫ g : SU2, SU2.inner a g * SU2.inner b g ∂su2Haar = (1 / 4 : ℝ) * SU2.inner a b := by
  have hexp : (fun g : SU2 => SU2.inner a g * SU2.inner b g) =
      fun g => ∑ i : Fin 4, ∑ j : Fin 4, (a.1 i * b.1 j) * (g.1 i * g.1 j) := by
    funext g
    simp only [SU2.inner, Fin.sum_univ_four]
    ring
  rw [hexp, integral_finset_sum_haar]
  · have hinner : ∀ i : Fin 4,
        (∫ g : SU2, (∑ j : Fin 4, (a.1 i * b.1 j) * (g.1 i * g.1 j)) ∂su2Haar) =
        ∑ j : Fin 4, (a.1 i * b.1 j) * (if i = j then (1 / 4 : ℝ) else 0) := fun i => by
      rw [integral_finset_sum_haar]
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [integral_const_mul, su2Haar_coord_mul]
      · intro j _
        exact (continuous_const.mul ((continuous_su2_coord i).mul (continuous_su2_coord j))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    simp_rw [hinner]
    simp only [Fin.sum_univ_four, Fin.isValue, SU2.inner]
    norm_num; ring
  · intro i _
    exact (continuous_finset_sum_su2 _ _ fun j _ =>
      continuous_const.mul ((continuous_su2_coord i).mul (continuous_su2_coord j))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

private lemma su2Haar_coord0_sq_mul_inner (a b : SU2) :
    ∫ g : SU2, g.1 0 ^ 2 * (SU2.inner a g * SU2.inner b g) ∂su2Haar =
      (1 / 24 : ℝ) * (SU2.inner a b + 2 * a.1 0 * b.1 0) := by
  have hdiag_0 : ∫ g : SU2, g.1 0 ^ 2 * (g.1 0 * g.1 0) ∂su2Haar = 1 / 8 := by
    have heq : (fun g : SU2 => g.1 0 ^ 2 * (g.1 0 * g.1 0)) = fun g => (SU2.normTrace g) ^ 4 := by
      funext g; simp only [SU2.normTrace]; ring
    rw [heq, su2Haar_normTrace_pow_four]
  have hconj_imag : ∀ (p : SU2), (∀ g : SU2, (p * g * p⁻¹).1 0 = g.1 0) →
      ∀ f : SU2 → ℝ, ∫ g : SU2, f (p * g * p⁻¹) ∂su2Haar = ∫ g : SU2, f g ∂su2Haar := fun p _ f => by
    rw [show (fun g : SU2 => f (p * g * p⁻¹)) = fun g => f (p * (g * p⁻¹)) by funext g; group]
    rw [integral_su2Haar_mul_right p⁻¹ (fun g => f (p * g)), integral_su2Haar_mul_left p f]
  let rot123 : SU2 := ⟨![1 / 2, 1 / 2, 1 / 2, 1 / 2], by norm_num⟩
  let flip1 : SU2 := ⟨![0, 1, 0, 0], by norm_num⟩
  let flip2 : SU2 := ⟨![0, 0, 1, 0], by norm_num⟩
  let flip3 : SU2 := ⟨![0, 0, 0, 1], by norm_num⟩
  have hrot_eq : ∀ g : SU2,
      (rot123 * g * rot123⁻¹).1 0 = g.1 0 ∧
      (rot123 * g * rot123⁻¹).1 1 = g.1 3 ∧
      (rot123 * g * rot123⁻¹).1 2 = g.1 1 ∧
      (rot123 * g * rot123⁻¹).1 3 = g.1 2 := fun g => by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      (rw [su2_mul_val, su2_mul_val, su2_inv_val];
       simp [rot123, SU2.qmul, SU2.qconj]; ring)
  have hflip1 : ∀ g : SU2,
      (flip1 * g * flip1⁻¹).1 0 = g.1 0 ∧ (flip1 * g * flip1⁻¹).1 1 = g.1 1 ∧
      (flip1 * g * flip1⁻¹).1 2 = -g.1 2 ∧ (flip1 * g * flip1⁻¹).1 3 = -g.1 3 := fun g => by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      (rw [su2_mul_val, su2_mul_val, su2_inv_val];
       simp [flip1, SU2.qmul, SU2.qconj])
  have hflip2 : ∀ g : SU2,
      (flip2 * g * flip2⁻¹).1 0 = g.1 0 ∧ (flip2 * g * flip2⁻¹).1 1 = -g.1 1 ∧
      (flip2 * g * flip2⁻¹).1 2 = g.1 2 ∧ (flip2 * g * flip2⁻¹).1 3 = -g.1 3 := fun g => by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      (rw [su2_mul_val, su2_mul_val, su2_inv_val];
       simp [flip2, SU2.qmul, SU2.qconj])
  have hflip3 : ∀ g : SU2,
      (flip3 * g * flip3⁻¹).1 0 = g.1 0 ∧ (flip3 * g * flip3⁻¹).1 1 = -g.1 1 ∧
      (flip3 * g * flip3⁻¹).1 2 = -g.1 2 ∧ (flip3 * g * flip3⁻¹).1 3 = g.1 3 := fun g => by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      (rw [su2_mul_val, su2_mul_val, su2_inv_val];
       simp [flip3, SU2.qmul, SU2.qconj])
  have h12 : ∫ g : SU2, g.1 0 ^ 2 * (g.1 2 * g.1 2) ∂su2Haar =
      ∫ g : SU2, g.1 0 ^ 2 * (g.1 1 * g.1 1) ∂su2Haar := by
    have h := hconj_imag rot123 (fun g => (hrot_eq g).1) (fun g => g.1 0 ^ 2 * (g.1 2 * g.1 2))
    rw [← h]; refine integral_congr_ae (Eventually.of_forall fun g => ?_)
    dsimp only; rw [(hrot_eq g).1, (hrot_eq g).2.2.1]
  have h32 : ∫ g : SU2, g.1 0 ^ 2 * (g.1 3 * g.1 3) ∂su2Haar =
      ∫ g : SU2, g.1 0 ^ 2 * (g.1 2 * g.1 2) ∂su2Haar := by
    have h := hconj_imag rot123 (fun g => (hrot_eq g).1) (fun g => g.1 0 ^ 2 * (g.1 3 * g.1 3))
    rw [← h]; refine integral_congr_ae (Eventually.of_forall fun g => ?_)
    dsimp only; rw [(hrot_eq g).1, (hrot_eq g).2.2.2]
  have hsum_diag :
      (∫ g : SU2, g.1 0 ^ 2 * (g.1 0 * g.1 0) ∂su2Haar) +
      (∫ g : SU2, g.1 0 ^ 2 * (g.1 1 * g.1 1) ∂su2Haar) +
      (∫ g : SU2, g.1 0 ^ 2 * (g.1 2 * g.1 2) ∂su2Haar) +
      (∫ g : SU2, g.1 0 ^ 2 * (g.1 3 * g.1 3) ∂su2Haar) = 1 / 4 := by
    have htot : ∫ g : SU2, (∑ k : Fin 4, g.1 0 ^ 2 * (g.1 k * g.1 k)) ∂su2Haar = 1 / 4 := by
      have heq : (fun g : SU2 => ∑ k : Fin 4, g.1 0 ^ 2 * (g.1 k * g.1 k)) =
          fun g => (SU2.normTrace g) ^ 2 := by
        funext g; have hg := g.2; simp only [Fin.sum_univ_four, SU2.normTrace]
        linear_combination g.1 0 ^ 2 * hg
      rw [heq, su2Haar_normTrace_sq]
    rw [integral_finset_sum_haar] at htot
    · simpa only [Fin.sum_univ_four] using htot
    · intro k _
      exact (((continuous_su2_coord 0).pow 2).mul
        ((continuous_su2_coord k).mul (continuous_su2_coord k))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hdiag_1 : ∫ g : SU2, g.1 0 ^ 2 * (g.1 1 * g.1 1) ∂su2Haar = 1 / 24 := by linarith
  have hdiag_2 : ∫ g : SU2, g.1 0 ^ 2 * (g.1 2 * g.1 2) ∂su2Haar = 1 / 24 := by linarith
  have hdiag_3 : ∫ g : SU2, g.1 0 ^ 2 * (g.1 3 * g.1 3) ∂su2Haar = 1 / 24 := by linarith
  have hoff_0k : ∀ k : Fin 4, k ≠ 0 →
      ∫ g : SU2, g.1 0 ^ 2 * (g.1 0 * g.1 k) ∂su2Haar = 0 := fun k hk => by
    have hinv := integral_su2Haar_inv (fun g => g.1 0 ^ 2 * (g.1 0 * g.1 k))
    have hneg : (fun g : SU2 => g⁻¹.1 0 ^ 2 * (g⁻¹.1 0 * g⁻¹.1 k)) =
        fun g => -(g.1 0 ^ 2 * (g.1 0 * g.1 k)) := by
      funext g; rw [su2_inv_val]
      fin_cases k
      · exact absurd rfl hk
      · simp [SU2.qconj]
      · simp [SU2.qconj]
      · simp [SU2.qconj]
    rw [hneg, integral_neg] at hinv; linarith
  have hoff_12 : ∫ g : SU2, g.1 0 ^ 2 * (g.1 1 * g.1 2) ∂su2Haar = 0 := by
    have h := hconj_imag flip1 (fun g => (hflip1 g).1) (fun g => g.1 0 ^ 2 * (g.1 1 * g.1 2))
    have hneg : (fun g : SU2 => (flip1 * g * flip1⁻¹).1 0 ^ 2 *
        ((flip1 * g * flip1⁻¹).1 1 * (flip1 * g * flip1⁻¹).1 2)) =
        fun g => -(g.1 0 ^ 2 * (g.1 1 * g.1 2)) := by
      funext g; rw [(hflip1 g).1, (hflip1 g).2.1, (hflip1 g).2.2.1]; ring
    rw [hneg, integral_neg] at h; linarith
  have hoff_13 : ∫ g : SU2, g.1 0 ^ 2 * (g.1 1 * g.1 3) ∂su2Haar = 0 := by
    have h := hconj_imag flip1 (fun g => (hflip1 g).1) (fun g => g.1 0 ^ 2 * (g.1 1 * g.1 3))
    have hneg : (fun g : SU2 => (flip1 * g * flip1⁻¹).1 0 ^ 2 *
        ((flip1 * g * flip1⁻¹).1 1 * (flip1 * g * flip1⁻¹).1 3)) =
        fun g => -(g.1 0 ^ 2 * (g.1 1 * g.1 3)) := by
      funext g; rw [(hflip1 g).1, (hflip1 g).2.1, (hflip1 g).2.2.2]; ring
    rw [hneg, integral_neg] at h; linarith
  have hoff_23 : ∫ g : SU2, g.1 0 ^ 2 * (g.1 2 * g.1 3) ∂su2Haar = 0 := by
    have h := hconj_imag flip2 (fun g => (hflip2 g).1) (fun g => g.1 0 ^ 2 * (g.1 2 * g.1 3))
    have hneg : (fun g : SU2 => (flip2 * g * flip2⁻¹).1 0 ^ 2 *
        ((flip2 * g * flip2⁻¹).1 2 * (flip2 * g * flip2⁻¹).1 3)) =
        fun g => -(g.1 0 ^ 2 * (g.1 2 * g.1 3)) := by
      funext g; rw [(hflip2 g).1, (hflip2 g).2.2.1, (hflip2 g).2.2.2]; ring
    rw [hneg, integral_neg] at h; linarith
  have hswap_ij : ∀ p q : Fin 4,
      ∫ g : SU2, g.1 0 ^ 2 * (g.1 q * g.1 p) ∂su2Haar =
      ∫ g : SU2, g.1 0 ^ 2 * (g.1 p * g.1 q) ∂su2Haar := fun p q => by
    refine integral_congr_ae (Eventually.of_forall fun g => by ring)
  have hcell : ∀ i j : Fin 4, ∫ g : SU2, g.1 0 ^ 2 * (g.1 i * g.1 j) ∂su2Haar =
      if i = j then (if i = 0 then (1 / 8 : ℝ) else 1 / 24) else 0 := fun i j => by
    fin_cases i <;> fin_cases j <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, ↓reduceIte]
    · exact hdiag_0
    · exact hoff_0k 1 (by decide)
    · exact hoff_0k 2 (by decide)
    · exact hoff_0k 3 (by decide)
    · change ∫ g : SU2, g.1 0 ^ 2 * (g.1 1 * g.1 0) ∂su2Haar = 0
      rw [hswap_ij 0 1]; exact hoff_0k 1 (by decide)
    · exact hdiag_1
    · exact hoff_12
    · exact hoff_13
    · change ∫ g : SU2, g.1 0 ^ 2 * (g.1 2 * g.1 0) ∂su2Haar = 0
      rw [hswap_ij 0 2]; exact hoff_0k 2 (by decide)
    · change ∫ g : SU2, g.1 0 ^ 2 * (g.1 2 * g.1 1) ∂su2Haar = 0
      rw [hswap_ij 1 2]; exact hoff_12
    · exact hdiag_2
    · exact hoff_23
    · change ∫ g : SU2, g.1 0 ^ 2 * (g.1 3 * g.1 0) ∂su2Haar = 0
      rw [hswap_ij 0 3]; exact hoff_0k 3 (by decide)
    · change ∫ g : SU2, g.1 0 ^ 2 * (g.1 3 * g.1 1) ∂su2Haar = 0
      rw [hswap_ij 1 3]; exact hoff_13
    · change ∫ g : SU2, g.1 0 ^ 2 * (g.1 3 * g.1 2) ∂su2Haar = 0
      rw [hswap_ij 2 3]; exact hoff_23
    · exact hdiag_3
  have hexp : (fun g : SU2 => g.1 0 ^ 2 * (SU2.inner a g * SU2.inner b g)) =
      fun g => ∑ i : Fin 4, ∑ j : Fin 4, (a.1 i * b.1 j) * (g.1 0 ^ 2 * (g.1 i * g.1 j)) := by
    funext g; simp only [SU2.inner, Fin.sum_univ_four]; ring
  rw [hexp, integral_finset_sum_haar]
  · have hinner : ∀ i : Fin 4,
        (∫ g : SU2, (∑ j : Fin 4, (a.1 i * b.1 j) * (g.1 0 ^ 2 * (g.1 i * g.1 j))) ∂su2Haar) =
        ∑ j : Fin 4, (a.1 i * b.1 j) * (if i = j then (if i = 0 then (1 / 8 : ℝ) else 1 / 24) else 0) := fun i => by
      rw [integral_finset_sum_haar]
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [integral_const_mul, hcell]
      · intro j _
        exact (continuous_const.mul (((continuous_su2_coord 0).pow 2).mul
          ((continuous_su2_coord i).mul (continuous_su2_coord j)))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    simp_rw [hinner]
    simp only [Fin.sum_univ_four, Fin.isValue, SU2.inner]
    norm_num; ring
  · intro i _
    exact (continuous_finset_sum_su2 _ _ fun j _ =>
      continuous_const.mul (((continuous_su2_coord 0).pow 2).mul
        ((continuous_su2_coord i).mul (continuous_su2_coord j)))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

/-- **Exact Fundamental `K₄` Tetrahedral Corner Integral on Literal `su2Haar`
(`su2_k4_tetrahedron_fundamental_haar`)**:
Integrating the 6 plaquette characters `(j_01, j_02, j_03, j_12, j_13, j_23) = (1/2, 1/2, 1, 1, 1/2, 1/2)`
over `SU(2)^3` with literal `su2Haar` gives `1 / 36 = wigner6jSq 1 1 2 1 1 2`! -/
theorem su2_k4_tetrahedron_fundamental_haar :
    (∫ g₁ : SU2, ∫ g₂ : SU2, ∫ g₃ : SU2,
        su2Char 1 g₁ * su2Char 1 g₂ * su2Char 2 g₃ *
          su2Char 2 (g₁ * g₂⁻¹) * su2Char 1 (g₁ * g₃⁻¹) * su2Char 1 (g₂ * g₃⁻¹)
      ∂su2Haar ∂su2Haar ∂su2Haar) = (1 / 36 : ℝ) ∧
    (1 / 36 : ℝ) = ((wigner6jSq 1 1 2 1 1 2 : ℚ) : ℝ) := by
  have hg3 : ∀ g₁ g₂ : SU2,
      (∫ g₃ : SU2,
        su2Char 1 g₁ * su2Char 1 g₂ * su2Char 2 g₃ *
          su2Char 2 (g₁ * g₂⁻¹) * su2Char 1 (g₁ * g₃⁻¹) * su2Char 1 (g₂ * g₃⁻¹) ∂su2Haar) =
      (4 * g₁.1 0 * g₂.1 0 * (4 * (SU2.inner g₁ g₂) ^ 2 - 1)) *
        ((4 / 3 : ℝ) * g₁.1 0 * g₂.1 0 - (1 / 3 : ℝ) * SU2.inner g₁ g₂) := fun g₁ g₂ => by
    have hpull : (fun g₃ : SU2 =>
        su2Char 1 g₁ * su2Char 1 g₂ * su2Char 2 g₃ *
          su2Char 2 (g₁ * g₂⁻¹) * su2Char 1 (g₁ * g₃⁻¹) * su2Char 1 (g₂ * g₃⁻¹)) =
      fun g₃ => (4 * g₁.1 0 * g₂.1 0 * (4 * (SU2.inner g₁ g₂) ^ 2 - 1)) *
        (16 * (g₃.1 0 ^ 2 * (SU2.inner g₁ g₃ * SU2.inner g₂ g₃)) -
          4 * (SU2.inner g₁ g₃ * SU2.inner g₂ g₃)) := by
      funext g₃
      simp only [su2Char, chebyshevU, SU2.normTrace_mul_inv]
      change (2 * g₁.1 0) * (2 * g₂.1 0) * (2 * g₃.1 0 * (2 * g₃.1 0) - 1) *
        (2 * SU2.inner g₁ g₂ * (2 * SU2.inner g₁ g₂) - 1) *
        (2 * SU2.inner g₁ g₃) * (2 * SU2.inner g₂ g₃) = _
      ring
    rw [hpull, integral_const_mul, integral_sub]
    · rw [integral_const_mul, integral_const_mul, su2Haar_coord0_sq_mul_inner, su2Haar_inner_mul_inner]
      ring
    · exact (continuous_const.mul (((continuous_su2_coord 0).pow 2).mul
        ((SU2.continuous_inner.comp (continuous_const.prodMk continuous_id)).mul
          (SU2.continuous_inner.comp (continuous_const.prodMk continuous_id))))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    · exact (continuous_const.mul
        ((SU2.continuous_inner.comp (continuous_const.prodMk continuous_id)).mul
          (SU2.continuous_inner.comp (continuous_const.prodMk continuous_id)))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  simp_rw [hg3]
  have hshift : ∀ g₂ : SU2,
      (∫ g₁ : SU2,
        (4 * g₁.1 0 * g₂.1 0 * (4 * (SU2.inner g₁ g₂) ^ 2 - 1)) *
          ((4 / 3 : ℝ) * g₁.1 0 * g₂.1 0 - (1 / 3 : ℝ) * SU2.inner g₁ g₂) ∂su2Haar) =
      ∫ h : SU2,
        (4 * (4 * h.1 0 ^ 2 - 1)) *
          ((4 / 3 : ℝ) * (g₂.1 0 ^ 2 * (SU2.inner h⁻¹ g₂ * SU2.inner h⁻¹ g₂)) -
            (1 / 3 : ℝ) * h.1 0 * (g₂.1 0 * SU2.inner h⁻¹ g₂)) ∂su2Haar := fun g₂ => by
    rw [← integral_su2Haar_mul_right g₂]
    refine integral_congr_ae (Eventually.of_forall fun h => ?_)
    dsimp only
    have hin : SU2.inner (h * g₂) g₂ = h.1 0 := by
      rw [← SU2.normTrace_mul_inv, mul_inv_cancel_right]; rfl
    have h0 : (h * g₂).1 0 = SU2.inner h⁻¹ g₂ := by
      rw [← SU2.normTrace_mul_inv, SU2.normTrace_mul_comm, ← SU2.normTrace_inv, mul_inv_rev, inv_inv, inv_inv]
      rfl
    rw [hin, h0]; ring
  have hF_cont : Continuous (fun p : SU2 × SU2 =>
      (4 * p.1.1 0 * p.2.1 0 * (4 * (SU2.inner p.1 p.2) ^ 2 - 1)) *
        ((4 / 3 : ℝ) * p.1.1 0 * p.2.1 0 - (1 / 3 : ℝ) * SU2.inner p.1 p.2)) := by
    have c1 : Continuous (fun p : SU2 × SU2 => p.1.1 0) := (continuous_su2_coord 0).comp continuous_fst
    have c2 : Continuous (fun p : SU2 × SU2 => p.2.1 0) := (continuous_su2_coord 0).comp continuous_snd
    have ci : Continuous (fun p : SU2 × SU2 => SU2.inner p.1 p.2) := SU2.continuous_inner
    exact (((((continuous_const.mul c1).mul c2).mul ((continuous_const.mul (ci.pow 2)).sub continuous_const))).mul
      (((continuous_const.mul c1).mul c2).sub (continuous_const.mul ci)))
  rw [integral_integral_swap (hF_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  simp_rw [hshift]
  have hG_cont : Continuous (fun p : SU2 × SU2 =>
      (4 * (4 * p.2.1 0 ^ 2 - 1)) *
        ((4 / 3 : ℝ) * (p.1.1 0 ^ 2 * (SU2.inner p.2⁻¹ p.1 * SU2.inner p.2⁻¹ p.1)) -
          (1 / 3 : ℝ) * p.2.1 0 * (p.1.1 0 * SU2.inner p.2⁻¹ p.1))) := by
    have c1 : Continuous (fun p : SU2 × SU2 => p.1.1 0) := (continuous_su2_coord 0).comp continuous_fst
    have c2 : Continuous (fun p : SU2 × SU2 => p.2.1 0) := (continuous_su2_coord 0).comp continuous_snd
    have ci : Continuous (fun p : SU2 × SU2 => SU2.inner p.2⁻¹ p.1) :=
      SU2.continuous_inner.comp (((continuous_inv (G := SU2)).comp continuous_snd).prodMk continuous_fst)
    exact ((continuous_const.mul ((continuous_const.mul (c2.pow 2)).sub continuous_const)).mul
      (((continuous_const.mul ((c1.pow 2).mul (ci.mul ci))).sub
        ((continuous_const.mul c2).mul (c1.mul ci)))))
  rw [integral_integral_swap (hG_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  have hg2 : ∀ h : SU2,
      (∫ g₂ : SU2,
        (4 * (4 * h.1 0 ^ 2 - 1)) *
          ((4 / 3 : ℝ) * (g₂.1 0 ^ 2 * (SU2.inner h⁻¹ g₂ * SU2.inner h⁻¹ g₂)) -
            (1 / 3 : ℝ) * h.1 0 * (g₂.1 0 * SU2.inner h⁻¹ g₂)) ∂su2Haar) =
      (1 / 18 : ℝ) * (8 * (SU2.normTrace h) ^ 4 + 14 * (SU2.normTrace h) ^ 2 - 4) := fun h => by
    rw [integral_const_mul, integral_sub]
    · rw [integral_const_mul, integral_const_mul, su2Haar_coord0_sq_mul_inner]
      have hlin : ∫ g₂ : SU2, g₂.1 0 * SU2.inner h⁻¹ g₂ ∂su2Haar = (1 / 4 : ℝ) * h.1 0 := by
        have h1 : (fun g₂ : SU2 => g₂.1 0 * SU2.inner h⁻¹ g₂) =
            fun g₂ => SU2.inner (1 : SU2) g₂ * SU2.inner h⁻¹ g₂ := by
          funext g₂; simp [SU2.inner, su2_one_coord, SU2.qone]
        rw [h1, su2Haar_inner_mul_inner]
        simp [SU2.inner, su2_one_coord, su2_inv_val, SU2.qone, SU2.qconj]
      rw [hlin]
      have hself : SU2.inner h⁻¹ h⁻¹ = 1 := by
        rw [← SU2.normTrace_mul_inv, mul_inv_cancel]; rfl
      have hh0 : h⁻¹.1 0 = h.1 0 := rfl
      have hnt : SU2.normTrace h = h.1 0 := rfl
      rw [hself, hh0, hnt]; ring
    · exact (continuous_const.mul (((continuous_su2_coord 0).pow 2).mul
        ((SU2.continuous_inner.comp (continuous_const.prodMk continuous_id)).mul
          (SU2.continuous_inner.comp (continuous_const.prodMk continuous_id))))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    · exact (continuous_const.mul ((continuous_su2_coord 0).mul
        (SU2.continuous_inner.comp (continuous_const.prodMk continuous_id)))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  simp_rw [hg2]
  have hfinal :
      (∫ h : SU2, (1 / 18 : ℝ) * (8 * (SU2.normTrace h) ^ 4 + 14 * (SU2.normTrace h) ^ 2 - 4) ∂su2Haar) =
        1 / 36 := by
    have h4i : Integrable (fun h : SU2 => 8 * (SU2.normTrace h) ^ 4) su2Haar :=
      (continuous_const.mul (SU2.continuous_normTrace.pow 4)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have h2i : Integrable (fun h : SU2 => 14 * (SU2.normTrace h) ^ 2) su2Haar :=
      (continuous_const.mul (SU2.continuous_normTrace.pow 2)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hadd_i : Integrable (fun h : SU2 => 8 * (SU2.normTrace h) ^ 4 + 14 * (SU2.normTrace h) ^ 2) su2Haar :=
      h4i.add h2i
    rw [integral_const_mul,
      integral_sub (f := fun h : SU2 => 8 * (SU2.normTrace h) ^ 4 + 14 * (SU2.normTrace h) ^ 2)
        (g := fun _ : SU2 => (4 : ℝ)) hadd_i (integrable_const 4),
      integral_add (f := fun h : SU2 => 8 * (SU2.normTrace h) ^ 4)
        (g := fun h : SU2 => 14 * (SU2.normTrace h) ^ 2) h4i h2i,
      integral_const_mul, integral_const_mul, integral_const,
      probReal_univ, one_smul, su2Haar_normTrace_pow_four, su2Haar_normTrace_sq]
    norm_num
  refine ⟨hfinal, ?_⟩
  have hw' : wigner6jSq 1 1 2 1 1 2 = 1 / 36 := by
    simpa using wigner6jSq_eq_of_pair (a := 1) (b := 1) (c := 2) (d := 1) (e := 1) (f := 2)
      (p := 1) (q := 36) (by decide) (by decide)
  rw [hw']
  norm_num

end SU2Separation
