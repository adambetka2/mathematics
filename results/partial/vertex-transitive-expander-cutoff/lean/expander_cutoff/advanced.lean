module

public import expander_cutoff.basic
public import expander_cutoff.fisher_harnack
public import expander_cutoff.left_right
public import expander_cutoff.subadditive
public import Mathlib.Data.Nat.Log
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Advanced Varentropy Evolution, Supermodular Left–Right Surface, Duhamel Commutator,
# Product Tensorization, and the Shift-Lipschitz Concentration Barrier

Proves five deep structural theorems advancing ProofAtlas Rank 455 (Peres's Vertex-Transitive
Expander Cutoff Conjecture) and isolating the exact remaining mathematical frontier:

1. **Exact Varentropy Evolution & Bihari Entropy-Production-Variance Criterion**
   (`ent_hasDerivAt`, `varentropy_hasDerivAt`, `bihari_sqrt_bound`, `varentropy_le_entropy_prod_var`):
   For EVERY finite reversible Markov chain `K`,
   `d/dt V(p_t) = 2 E_{p_t}(ℓ_t, ℓ_t) - 2 H'(t) + 2 Cov_{p_t}(ℓ_t, L ℓ_t)`,
   yielding the exact Bihari integral bound
   `√V(p_t) ≤ √(V(p_{t₀}) + (4(log(1/α))² + 4(t₀+1)/t₀²)(t - t₀)) + ∫_{t₀}^t √Var_{p_u}(L ℓ_u) du`.
   This reduces cutoff (even for chains with macroscopic concave entropy bends!) to
   local entropy-production concentration `(1/t) ∫ √Var_{p_u}(L ℓ_u) du → 0`.

2. **Two-Parameter Supermodular Left–Right Variance Surface & First-Half Dominance**
   (`lr_surface_supermodular`, `martingale_first_half_dominance`):
   On EVERY finite group `Γ` with symmetric step law `μ`, the variance surface
   `F(a, b) = Var_{p_{t-a-b}}(P_a^R P_b^L ℓ_t)` on `{a, b ≥ 0, a + b ≤ t}` is
   **supermodular**: `F(a₂, b₂) + F(a₁, b₁) ≥ F(a₁, b₂) + F(a₂, b₁)`.
   Consequently, `v_t(a) + v_t(t - a) ≤ V(p_t)` for every `a ∈ [0, t]`, and
   `∫_{t/2}^t A_t(u) du ≤ ∫_0^{t/2} A_t(u) du` (at least half of the varentropy is
   always generated in the first half `[0, t/2]`).

3. **Exact Left–Right Duhamel Commutator Representation & Middle-Insertion `χ²` Bound**
   (`inversion_defect_duhamel`, `inversion_defect_l2_le_odd_entropy_prod`, `middle_insertion_chi2_bound`):
   `2 δ̃_s = (P_s^R - P_s^L) ℓ_t = ∫_0^s P_u^R P_{s-u}^L ((L_R - L_L) ℓ_t) du`, giving
   `E_{p_{t-s}}[δ̃_s²] ≤ (s/2)² E_{p_t}[((L_R - L_L) ℓ_t)²]`.
   Moreover, for every `a ∈ [0, t]` and generator `g` with `μ(g) > 0`, the middle-inserted
   law `q_{a,g} = p_{t-a} * δ_g * p_a` obeys `∑_z q_{a,g}(z)² / p_t(z) ≤ (1 / μ(g)) (1 + 2 / t)`.

4. **Exact Weighted Cartesian Product Tensorization of Entropy & Varentropy**
   (`prodKernel_heatKernel_eq`, `product_ent_add`, `product_varentropy_add`):
   For any weighted product `w₁ (P₁ ⊗ I) + w₂ (I ⊗ P₂)` (`w₁ + w₂ = 1`),
   `H_{1□2}(t) = H₁(w₁ t) + H₂(w₂ t)` and `V_{1□2}(t) = V₁(w₁ t) + V₂(w₂ t)`.

5. **Exact Shift-Lipschitz Inversion-Even No-Go Barrier** (`shift_lipschitz_barrier`):
   On `{0, 1}^{2M}` (`M ≥ 16`), the reversal-symmetric nearest-rare-run-to-midpoint functional
   `runDist M r` (`r = Nat.log 2 (2 M) + 1`) is EXACTLY reversal-symmetric (`runDist (rev x) = runDist x`)
   and EXACTLY 1-Lipschitz under window shift (`|runDist (shift x b) - runDist x| ≤ 1`),
   yet satisfies `Var(runDist) ≥ M² / 304`!
   This proves rigorously that NO proof of Peres's conjecture can rely solely on
   inversion-symmetry plus pointwise bi-Lipschitz / Fisher gradient bounds.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open scoped BigOperators Matrix
open Finset Filter Topology Real

namespace ExpanderCutoff

/-! ## 1. Exact Varentropy Evolution & Bihari Entropy-Production-Variance Criterion -/

section VarentropyEvolution

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Helper: `HasDerivAt` for `s ↦ K.heatKernel s o x` equals `genApply K.P (K.heatKernel t o) x`. -/
private lemma heatKernel_hasDerivAt_genApply (K : RevKernel V) (o : V) (t : ℝ) (x : V) :
    HasDerivAt (fun s => K.heatKernel s o x) (genApply K.P (fun z => K.heatKernel t o z) x) t := by
  have h1 := K.heatKernel_hasDerivAt_right t o x
  refine h1.congr_deriv ?_
  rw [Matrix.mul_apply]
  unfold genApply RevKernel.gen
  simp only [Matrix.sub_apply, Matrix.one_apply, mul_sub, Finset.sum_sub_distrib]
  have h1x : ∑ y : V, K.heatKernel t o y * (if y = x then (1 : ℝ) else 0) = K.heatKernel t o x := by
    rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hyx; simp [hyx]
    · intro hm; exact absurd (Finset.mem_univ x) hm
  rw [h1x, ← Finset.sum_mul, K.row_sum x, one_mul]
  congr 1
  refine Finset.sum_congr rfl fun y _ => by rw [K.symm x y]; ring

/-- Exact time derivative of Shannon entropy:
`d/dt H(p_t) = ∑ x, p_t(x) * (L ℓ_t)(x)` (instantaneous entropy production rate). -/
theorem ent_hasDerivAt (K : RevKernel V) (o : V) {t : ℝ}
    (hpos : ∀ x, 0 < K.heatKernel t o x) :
    let p : V → ℝ := fun x => K.heatKernel t o x
    let ell : V → ℝ := fun x => -Real.log (p x)
    HasDerivAt (fun s => ent (fun x => K.heatKernel s o x))
      (∑ x, p x * genApply K.P ell x) t := by
  intro p ell
  have hdp : ∀ x, HasDerivAt (fun s => K.heatKernel s o x) (genApply K.P p x) t :=
    fun x => heatKernel_hasDerivAt_genApply K o t x
  have hterm : ∀ x, HasDerivAt (fun s => K.heatKernel s o x * Real.log (K.heatKernel s o x))
      (genApply K.P p x * Real.log (p x) + genApply K.P p x) t := by
    intro x
    have hlog : HasDerivAt (fun s => Real.log (K.heatKernel s o x))
        (genApply K.P p x / p x) t := (hdp x).log (hpos x).ne'
    have hmul := (hdp x).mul hlog
    refine hmul.congr_deriv ?_
    have hne : p x ≠ 0 := (hpos x).ne'
    dsimp only [p] at hne ⊢
    field_simp [hne]
  have hsum := (HasDerivAt.fun_sum (u := Finset.univ) fun x _ => hterm x).neg
  refine hsum.congr_deriv ?_
  have hsum_L0 : ∑ x : V, genApply K.P p x = 0 := by
    have h := sum_mul_genApply_symm K (fun _ => (1 : ℝ)) p
    have h1 : ∀ x, genApply K.P (fun _ => (1 : ℝ)) x = 0 := fun x => by simp [genApply]
    simp only [one_mul, h1, zero_mul, Finset.sum_const_zero] at h
    exact h
  rw [Finset.sum_add_distrib, hsum_L0, add_zero, ← Finset.sum_neg_distrib]
  have hsym := sum_mul_genApply_symm K ell p
  calc ∑ x, -(genApply K.P p x * Real.log (p x))
      = ∑ x, ell x * genApply K.P p x := by
        refine Finset.sum_congr rfl fun x _ => by dsimp only [ell]; ring
    _ = ∑ x, p x * genApply K.P ell x := by
        rw [hsym]
        refine Finset.sum_congr rfl fun x _ => mul_comm _ _

/-- **Exact Varentropy Derivative Identity (`varentropy_hasDerivAt`)**:
For EVERY finite reversible Markov chain `K`, origin `o`, and `t` with `p_t > 0`:
`d/dt V(p_t) = 2 * E_{p_t}(ℓ_t, ℓ_t) - 2 * H'(t) + 2 * Cov_{p_t}(ℓ_t, L ℓ_t)`. -/
theorem varentropy_hasDerivAt (K : RevKernel V) (o : V) {t : ℝ}
    (hpos : ∀ x, 0 < K.heatKernel t o x) :
    let p : V → ℝ := fun x => K.heatKernel t o x
    let ell : V → ℝ := fun x => -Real.log (p x)
    let H : ℝ := ent p
    let Hp : ℝ := ∑ x, p x * genApply K.P ell x
    HasDerivAt (fun s => varentropy (fun x => K.heatKernel s o x))
      (2 * dirichlet K.P p ell ell - 2 * Hp +
        2 * ∑ x, p x * (ell x - H) * (genApply K.P ell x - Hp)) t := by
  intro p ell H Hp
  have hdp : ∀ x, HasDerivAt (fun s => K.heatKernel s o x) (genApply K.P p x) t :=
    fun x => heatKernel_hasDerivAt_genApply K o t x
  have hdH : HasDerivAt (fun s => ent (fun x => K.heatKernel s o x)) Hp t :=
    ent_hasDerivAt K o hpos
  have hterm : ∀ x, HasDerivAt
      (fun s => K.heatKernel s o x *
        (-Real.log (K.heatKernel s o x) - ent (fun y => K.heatKernel s o y)) ^ 2)
      (genApply K.P p x * (ell x - H) ^ 2 +
        2 * p x * (ell x - H) * (-(genApply K.P p x / p x) - Hp)) t := by
    intro x
    have hd_ell : HasDerivAt (fun s => -Real.log (K.heatKernel s o x))
        (-(genApply K.P p x / p x)) t := ((hdp x).log (hpos x).ne').neg
    have hd_sq : HasDerivAt
        (fun s => (-Real.log (K.heatKernel s o x) - ent (fun y => K.heatKernel s o y)) ^ 2)
        (2 * (ell x - H) * (-(genApply K.P p x / p x) - Hp)) t := by
      have hd := (hd_ell.sub hdH).pow 2
      refine hd.congr_deriv ?_
      simp only [Pi.sub_apply]
      dsimp only [ell, H, p]
      ring
    have hmul := (hdp x).mul hd_sq
    refine hmul.congr_deriv ?_; dsimp only [ell, H, p]; ring
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun x _ => hterm x
  refine hsum.congr_deriv ?_
  have hmean0 : ∑ x, p x * (ell x - H) = 0 := by
    have hrow : ∑ x, p x = 1 := K.heatKernel_row_sum t o
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hrow, one_mul]
    have hH : ∑ x, p x * ell x = H := by
      unfold H ent ell p; simp only [mul_neg, Finset.sum_neg_distrib]
    linarith
  have hsum_L0 : ∑ x : V, genApply K.P p x = 0 := by
    have h := sum_mul_genApply_symm K (fun _ => (1 : ℝ)) p
    have h1 : ∀ x, genApply K.P (fun _ => (1 : ℝ)) x = 0 := fun x => by simp [genApply]
    simp only [one_mul, h1, zero_mul, Finset.sum_const_zero] at h
    exact h
  have hHp_eq : ∑ x, genApply K.P p x * ell x = Hp := by
    have hsym := sum_mul_genApply_symm K ell p
    calc ∑ x, genApply K.P p x * ell x
        = ∑ x, ell x * genApply K.P p x := Finset.sum_congr rfl fun x _ => mul_comm _ _
      _ = ∑ x, p x * genApply K.P ell x := by
          rw [hsym]; exact Finset.sum_congr rfl fun x _ => mul_comm _ _
  have hpart2 : ∑ x, 2 * p x * (ell x - H) * (-(genApply K.P p x / p x) - Hp) = -2 * Hp := by
    have hpt : ∀ x, 2 * p x * (ell x - H) * (-(genApply K.P p x / p x) - Hp) =
        -2 * (genApply K.P p x * ell x) + (2 * H) * genApply K.P p x -
        (2 * Hp) * (p x * (ell x - H)) := by
      intro x
      have hne : p x ≠ 0 := (hpos x).ne'
      field_simp [hne]; ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      hHp_eq, hsum_L0, hmean0]
    ring
  have hpart1 : ∑ x, genApply K.P p x * (ell x - H) ^ 2 =
      2 * dirichlet K.P p ell ell + 2 * ∑ x, p x * (ell x - H) * (genApply K.P ell x - Hp) := by
    have hsym := sum_mul_genApply_symm K (fun x => (ell x - H) ^ 2) p
    have hsq_eq : ∑ x, genApply K.P p x * (ell x - H) ^ 2 =
        ∑ x, p x * genApply K.P (fun z => (ell z - H) ^ 2) x := by
      calc ∑ x, genApply K.P p x * (ell x - H) ^ 2
          = ∑ x, (ell x - H) ^ 2 * genApply K.P p x := Finset.sum_congr rfl fun x _ => mul_comm _ _
        _ = ∑ x, genApply K.P (fun z => (ell z - H) ^ 2) x * p x := hsym
        _ = ∑ x, p x * genApply K.P (fun z => (ell z - H) ^ 2) x :=
            Finset.sum_congr rfl fun x _ => mul_comm _ _
    rw [hsq_eq]
    have hchain : ∀ x, genApply K.P (fun z => (ell z - H) ^ 2) x =
        2 * (ell x - H) * genApply K.P ell x + 2 * carre K.P ell ell x := by
      intro x
      have h := genApply_mul K.P (fun z => ell z - H) (fun z => ell z - H) x
      have hsqf : (fun z => (ell z - H) * (ell z - H)) = (fun z => (ell z - H) ^ 2) :=
        funext fun z => (sq _).symm
      rw [hsqf] at h
      have hLsub : genApply K.P (fun z => ell z - H) x = genApply K.P ell x := by
        unfold genApply; exact Finset.sum_congr rfl fun y _ => by ring
      have hcsub : carre K.P (fun z => ell z - H) (fun z => ell z - H) x = carre K.P ell ell x := by
        unfold carre; congr 1; exact Finset.sum_congr rfl fun y _ => by ring
      rw [h, hLsub, hcsub]; ring
    simp_rw [hchain]
    have hsplit : ∑ x, p x * (2 * (ell x - H) * genApply K.P ell x + 2 * carre K.P ell ell x) =
        2 * (∑ x, p x * (ell x - H) * genApply K.P ell x) + 2 * ∑ x, p x * carre K.P ell ell x := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [hsplit, ← dirichlet_eq_sum_carre]
    have hcov : ∑ x, p x * (ell x - H) * (genApply K.P ell x - Hp) =
        ∑ x, p x * (ell x - H) * genApply K.P ell x := by
      have hpt : ∀ x, p x * (ell x - H) * (genApply K.P ell x - Hp) =
          p x * (ell x - H) * genApply K.P ell x - Hp * (p x * (ell x - H)) := fun _ => by ring
      simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, hmean0, mul_zero, sub_zero]
    rw [hcov]; ring
  rw [Finset.sum_add_distrib, hpart1, hpart2]
  ring

omit [Fintype V] [DecidableEq V] in
/-- **Sharp Bihari Differential Inequality (`bihari_sqrt_bound`)**:
If `V ≥ 0` satisfies `V'(s) ≤ A(s) + 2 B(s) √V(s)` on `[t₀, t]` with continuous `A, B ≥ 0`, then
`√V(t) ≤ √(V(t₀) + ∫_{t₀}^t A(u) du) + ∫_{t₀}^t B(u) du`. -/
theorem bihari_sqrt_bound {Vfn V' A B : ℝ → ℝ} {t₀ t : ℝ} (ht : t₀ ≤ t)
    (hV_nn : ∀ s ∈ Set.Icc t₀ t, 0 ≤ Vfn s)
    (hderiv : ∀ s ∈ Set.Icc t₀ t, HasDerivAt Vfn (V' s) s)
    (hA_nn : ∀ s ∈ Set.Icc t₀ t, 0 ≤ A s)
    (hB_nn : ∀ s ∈ Set.Icc t₀ t, 0 ≤ B s)
    (hA_cont : ContinuousOn A (Set.Icc t₀ t))
    (hB_cont : ContinuousOn B (Set.Icc t₀ t))
    (hineq : ∀ s ∈ Set.Icc t₀ t, V' s ≤ A s + 2 * B s * Real.sqrt (Vfn s)) :
    Real.sqrt (Vfn t) ≤
      Real.sqrt (Vfn t₀ + ∫ u in t₀..t, A u) + ∫ u in t₀..t, B u := by
  have hVt0_nn : 0 ≤ Vfn t₀ := hV_nn t₀ (Set.left_mem_Icc.mpr ht)
  have hA_int_full : IntervalIntegrable A MeasureTheory.volume t₀ t :=
    hA_cont.intervalIntegrable_of_Icc ht
  have hB_int_full : IntervalIntegrable B MeasureTheory.volume t₀ t :=
    hB_cont.intervalIntegrable_of_Icc ht
  -- Strict supersolution for every ε > 0, δ > 0
  have hstrict : ∀ {ε δ : ℝ}, 0 < ε → 0 < δ →
      Real.sqrt (Vfn t) ≤ Real.sqrt (Vfn t₀ + ε + ∫ u in t₀..t, A u) +
        (∫ u in t₀..t, B u) + δ * (t - t₀) := by
    intro ε δ hε hδ
    let IA : ℝ → ℝ := fun s => Vfn t₀ + ε + ∫ u in t₀..s, A u
    let IB : ℝ → ℝ := fun s => (∫ u in t₀..s, B u) + δ * (s - t₀)
    let R : ℝ → ℝ := fun s => Real.sqrt (IA s) + IB s
    let g : ℝ → ℝ := fun s => Vfn s - (R s) ^ 2
    have hIA_pos : ∀ s ∈ Set.Icc t₀ t, 0 < IA s := by
      intro s hs
      have hint_nn : 0 ≤ ∫ u in t₀..s, A u :=
        intervalIntegral.integral_nonneg hs.1 fun u hu => hA_nn u ⟨hu.1, hu.2.trans hs.2⟩
      dsimp only [IA]; linarith
    have hIB_nn : ∀ s ∈ Set.Icc t₀ t, 0 ≤ IB s := by
      intro s hs
      have hint_nn : 0 ≤ ∫ u in t₀..s, B u :=
        intervalIntegral.integral_nonneg hs.1 fun u hu => hB_nn u ⟨hu.1, hu.2.trans hs.2⟩
      dsimp only [IB]; nlinarith [hs.1]
    have hR_pos : ∀ s ∈ Set.Icc t₀ t, 0 < R s := fun s hs =>
      add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr (hIA_pos s hs)) (hIB_nn s hs)
    have hIA_cont : ContinuousOn IA (Set.Icc t₀ t) := by
      refine continuousOn_const.add ?_
      have hAi : MeasureTheory.IntegrableOn A (Set.uIcc t₀ t) MeasureTheory.volume := by
        rw [Set.uIcc_of_le ht]; exact hA_cont.integrableOn_Icc
      have h1 := intervalIntegral.continuousOn_primitive_interval hAi
      rwa [Set.uIcc_of_le ht] at h1
    have hIB_cont : ContinuousOn IB (Set.Icc t₀ t) := by
      have hBi : MeasureTheory.IntegrableOn B (Set.uIcc t₀ t) MeasureTheory.volume := by
        rw [Set.uIcc_of_le ht]; exact hB_cont.integrableOn_Icc
      have h1 := intervalIntegral.continuousOn_primitive_interval hBi
      rw [Set.uIcc_of_le ht] at h1
      exact h1.add (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
    have hV_cont : ContinuousOn Vfn (Set.Icc t₀ t) :=
      fun s hs => (hderiv s hs).continuousAt.continuousWithinAt
    have hg_cont : ContinuousOn g (Set.Icc t₀ t) :=
      hV_cont.sub (((hIA_cont.sqrt).add hIB_cont).pow 2)
    have hgt0 : g t₀ < 0 := by
      have hIA0 : IA t₀ = Vfn t₀ + ε := by simp [IA]
      have hIB0 : IB t₀ = 0 := by simp [IB]
      have hR0 : R t₀ ^ 2 = Vfn t₀ + ε := by
        dsimp only [R]; rw [hIA0, hIB0, add_zero, Real.sq_sqrt (by linarith)]
      dsimp only [g]; rw [hR0]; linarith
    have hg_le : g t ≤ 0 := by
      by_contra hnot
      push Not at hnot
      let S : Set ℝ := {s ∈ Set.Icc t₀ t | 0 ≤ g s}
      have hS_ne : S.Nonempty := ⟨t, ⟨Set.right_mem_Icc.mpr ht, hnot.le⟩⟩
      have hS_bdd : BddBelow S := ⟨t₀, fun s hs => hs.1.1⟩
      set sstar : ℝ := sInf S
      have hS_closed : IsClosed S :=
        hg_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
      have hsstar_mem : sstar ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
      have hsstar_Icc : sstar ∈ Set.Icc t₀ t := hsstar_mem.1
      have hsstar_gt : t₀ < sstar := by
        rcases eq_or_lt_of_le hsstar_Icc.1 with heq | hlt
        · have hge0 : 0 ≤ g t₀ := heq ▸ hsstar_mem.2
          linarith
        · exact hlt
      have hg_lt_left : ∀ s ∈ Set.Ico t₀ sstar, g s < 0 := by
        intro s hs
        by_contra hge
        push Not at hge
        have hmem : s ∈ S := ⟨⟨hs.1, hs.2.le.trans hsstar_Icc.2⟩, hge⟩
        have hle : sstar ≤ s := csInf_le hS_bdd hmem
        linarith [hs.2]
      have hlt_le_Icc : 𝓝[<] sstar ≤ 𝓝[Set.Icc t₀ t] sstar :=
        nhdsWithin_le_iff.mpr
          (Filter.mem_of_superset (Ioo_mem_nhdsLT hsstar_gt)
            (fun s hs => ⟨hs.1.le, hs.2.le.trans hsstar_Icc.2⟩))
      have hg_tend_lt : Tendsto g (𝓝[<] sstar) (𝓝 (g sstar)) :=
        (hg_cont sstar hsstar_Icc).mono_left hlt_le_Icc
      have hgsstar_eq : g sstar = 0 := by
        have hle0 : g sstar ≤ 0 := by
          refine le_of_tendsto hg_tend_lt ?_
          exact Filter.mem_of_superset (Ioo_mem_nhdsLT hsstar_gt)
            (fun s hs => (hg_lt_left s ⟨hs.1.le, hs.2⟩).le)
        linarith [hsstar_mem.2]
      -- Compute left derivative of g at sstar on Iic sstar: strictly negative!
      have hIic_le_Icc : 𝓝[Set.Iic sstar] sstar ≤ 𝓝[Set.Icc t₀ t] sstar :=
        nhdsWithin_le_iff.mpr
          (Filter.mem_of_superset (Ioc_mem_nhdsLE hsstar_gt)
            (fun s hs => ⟨hs.1.le, hs.2.trans hsstar_Icc.2⟩))
      have hIA_deriv : HasDerivWithinAt IA (A sstar) (Set.Iic sstar) sstar := by
        have hmeasA : StronglyMeasurableAtFilter A (𝓝[Set.Iic sstar] sstar) MeasureTheory.volume := by
          obtain ⟨u, hu, hmu⟩ := hA_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc sstar
          exact ⟨u, hIic_le_Icc hu, hmu⟩
        have h1 := intervalIntegral.integral_hasDerivWithinAt_right
          (s := Set.Iic sstar) (t := Set.Iic sstar)
          (hA_cont.mono (Set.Icc_subset_Icc_right hsstar_Icc.2) |>.intervalIntegrable_of_Icc hsstar_Icc.1)
          hmeasA
          ((hA_cont sstar hsstar_Icc).mono_left hIic_le_Icc)
        exact (hasDerivWithinAt_const sstar (Set.Iic sstar) (Vfn t₀ + ε)).add h1 |>.congr_deriv (by ring)
      have hIB_deriv : HasDerivWithinAt IB (B sstar + δ) (Set.Iic sstar) sstar := by
        have hmeasB : StronglyMeasurableAtFilter B (𝓝[Set.Iic sstar] sstar) MeasureTheory.volume := by
          obtain ⟨u, hu, hmu⟩ := hB_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc sstar
          exact ⟨u, hIic_le_Icc hu, hmu⟩
        have h1 := intervalIntegral.integral_hasDerivWithinAt_right
          (s := Set.Iic sstar) (t := Set.Iic sstar)
          (hB_cont.mono (Set.Icc_subset_Icc_right hsstar_Icc.2) |>.intervalIntegrable_of_Icc hsstar_Icc.1)
          hmeasB
          ((hB_cont sstar hsstar_Icc).mono_left hIic_le_Icc)
        have h2 : HasDerivWithinAt (fun s => δ * (s - t₀)) δ (Set.Iic sstar) sstar := by
          have hd := ((hasDerivAt_id' sstar).sub_const t₀).const_mul δ
          exact hd.hasDerivWithinAt.congr_deriv (by ring)
        exact h1.add h2
      have hR_deriv : HasDerivWithinAt R
          (A sstar / (2 * Real.sqrt (IA sstar)) + (B sstar + δ)) (Set.Iic sstar) sstar := by
        have hsq : HasDerivWithinAt (fun s => Real.sqrt (IA s))
            (A sstar / (2 * Real.sqrt (IA sstar))) (Set.Iic sstar) sstar :=
          ((Real.hasDerivAt_sqrt (hIA_pos sstar hsstar_Icc).ne').comp_hasDerivWithinAt sstar hIA_deriv).congr_deriv
            (by ring)
        exact hsq.add hIB_deriv
      have hg_deriv : HasDerivWithinAt g
          (V' sstar - 2 * R sstar * (A sstar / (2 * Real.sqrt (IA sstar)) + (B sstar + δ)))
          (Set.Iic sstar) sstar := by
        have hdR2 : HasDerivWithinAt (fun s => R s ^ 2)
            (2 * R sstar * (A sstar / (2 * Real.sqrt (IA sstar)) + (B sstar + δ)))
            (Set.Iic sstar) sstar :=
          (hR_deriv.pow 2).congr_deriv (by push_cast; ring)
        exact (hderiv sstar hsstar_Icc).hasDerivWithinAt.sub hdR2
      set dg : ℝ := V' sstar - 2 * R sstar * (A sstar / (2 * Real.sqrt (IA sstar)) + (B sstar + δ))
      have hdg_neg : dg < 0 := by
        have hVs : Vfn sstar = R sstar ^ 2 := by dsimp only [g] at hgsstar_eq; linarith
        have hsqV : Real.sqrt (Vfn sstar) = R sstar := by
          rw [hVs, Real.sqrt_sq (hR_pos sstar hsstar_Icc).le]
        have hineq_s := hineq sstar hsstar_Icc
        rw [hsqV] at hineq_s
        have hIA_sq : 0 < Real.sqrt (IA sstar) := Real.sqrt_pos.mpr (hIA_pos sstar hsstar_Icc)
        have htermA : A sstar ≤ 2 * R sstar * (A sstar / (2 * Real.sqrt (IA sstar))) := by
          have hRge : Real.sqrt (IA sstar) ≤ R sstar := by
            dsimp only [R]; linarith [hIB_nn sstar hsstar_Icc]
          have hdiv : 1 ≤ R sstar / Real.sqrt (IA sstar) := (one_le_div hIA_sq).mpr hRge
          have hrew : 2 * R sstar * (A sstar / (2 * Real.sqrt (IA sstar))) =
              A sstar * (R sstar / Real.sqrt (IA sstar)) := by field_simp [hIA_sq.ne']
          rw [hrew]
          nlinarith [hA_nn sstar hsstar_Icc]
        have hδR : 0 < 2 * δ * R sstar := by nlinarith [hR_pos sstar hsstar_Icc]
        dsimp only [dg]
        nlinarith
      -- Left slope tends to dg < 0, contradicting g s < 0 = g sstar for s < sstar!
      have hslope : Tendsto (fun s => (s - sstar)⁻¹ * (g s - g sstar)) (𝓝[<] sstar) (𝓝 dg) := by
        have h2 : Tendsto (fun s => slope g sstar s) (𝓝[<] sstar) (𝓝 dg) :=
          (hasDerivWithinAt_iff_tendsto_slope.mp hg_deriv).mono_left
            (nhdsWithin_le_iff.mpr (Filter.mem_of_superset self_mem_nhdsWithin
              (fun s hs => ⟨le_of_lt hs, ne_of_lt hs⟩)))
        simpa [slope_def_field, div_eq_inv_mul] using h2
      have hev_neg : ∀ᶠ s in 𝓝[<] sstar, (s - sstar)⁻¹ * (g s - g sstar) < 0 :=
        hslope.eventually (gt_mem_nhds hdg_neg)
      have hev_both : ∀ᶠ s in 𝓝[<] sstar, s ∈ Set.Ioo t₀ sstar ∧ (s - sstar)⁻¹ * (g s - g sstar) < 0 :=
        Filter.Eventually.and (Ioo_mem_nhdsLT hsstar_gt) hev_neg
      obtain ⟨s, hs_oo, hs_neg⟩ := hev_both.exists
      have hgs_lt : g s < 0 := hg_lt_left s ⟨hs_oo.1.le, hs_oo.2⟩
      have hinv_neg : (s - sstar)⁻¹ < 0 := inv_lt_zero.mpr (by linarith [hs_oo.2])
      have hprod_pos : 0 < (s - sstar)⁻¹ * (g s - g sstar) := by
        rw [hgsstar_eq, sub_zero]
        exact mul_pos_of_neg_of_neg hinv_neg hgs_lt
      linarith
    have hVle : Vfn t ≤ R t ^ 2 := by dsimp only [g] at hg_le; linarith
    have hRnn : 0 ≤ R t := (hR_pos t (Set.right_mem_Icc.mpr ht)).le
    have hsq := Real.sqrt_le_sqrt hVle
    rw [Real.sqrt_sq hRnn] at hsq
    simpa [R, IA, IB, add_assoc] using hsq
  -- Take ε, δ → 0⁺ via elementary √(a + ε) ≤ √a + √ε!
  by_contra hlt
  push Not at hlt
  set L : ℝ := Real.sqrt (Vfn t)
  set M : ℝ := Real.sqrt (Vfn t₀ + ∫ u in t₀..t, A u) + ∫ u in t₀..t, B u
  set gap : ℝ := L - M
  have hgap : 0 < gap := by dsimp only [gap]; linarith
  set ε : ℝ := (gap / 4) ^ 2
  set δ : ℝ := gap / (4 * (t - t₀ + 1))
  have hε : 0 < ε := sq_pos_of_pos (by linarith)
  have hδ : 0 < δ := div_pos hgap (by linarith)
  have hs := hstrict hε hδ
  have hintA_nn : 0 ≤ Vfn t₀ + ∫ u in t₀..t, A u := by
    have h1 : 0 ≤ ∫ u in t₀..t, A u := intervalIntegral.integral_nonneg ht fun u hu => hA_nn u hu
    linarith
  have hsqrt_add : Real.sqrt (Vfn t₀ + ε + ∫ u in t₀..t, A u) ≤
      Real.sqrt (Vfn t₀ + ∫ u in t₀..t, A u) + Real.sqrt ε := by
    have hrew : Vfn t₀ + ε + ∫ u in t₀..t, A u = (Vfn t₀ + ∫ u in t₀..t, A u) + ε := by ring
    rw [hrew]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have h1 : (Real.sqrt (Vfn t₀ + ∫ u in t₀..t, A u)) ^ 2 = Vfn t₀ + ∫ u in t₀..t, A u :=
      Real.sq_sqrt hintA_nn
    have h2 : (Real.sqrt ε) ^ 2 = ε := Real.sq_sqrt hε.le
    have h3 : 0 ≤ Real.sqrt (Vfn t₀ + ∫ u in t₀..t, A u) * Real.sqrt ε := by positivity
    nlinarith
  have hsqε : Real.sqrt ε = gap / 4 := Real.sqrt_sq (by linarith)
  have hδt : δ * (t - t₀) ≤ gap / 4 := by
    have hden : 0 < t - t₀ + 1 := by linarith
    have h1 : (t - t₀) / (t - t₀ + 1) ≤ 1 := (div_le_one hden).mpr (by linarith)
    have hrew : δ * (t - t₀) = (gap / 4) * ((t - t₀) / (t - t₀ + 1)) := by
      dsimp only [δ]; field_simp [hden.ne']
    rw [hrew]
    nlinarith
  dsimp only [L, M, gap] at hs hsqrt_add hsqε hδt hgap ⊢
  linarith

/-- Helper: finite sums of continuous real functions on `V` are continuous on `Icc t₀ t`. -/
private lemma continuousOn_sum_finset {ι : Type*} (s : Finset ι) (φ : ι → ℝ → ℝ) {S : Set ℝ}
    (hφ : ∀ a ∈ s, ContinuousOn (φ a) S) : ContinuousOn (fun r => ∑ a ∈ s, φ a r) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    have hfun : (fun r => ∑ b ∈ insert a s, φ b r) = fun r => φ a r + ∑ b ∈ s, φ b r := by
      funext r; exact Finset.sum_insert ha
    rw [hfun]
    exact (hφ a (Finset.mem_insert_self a s)).add
      (ih fun b hb => hφ b (Finset.mem_insert_of_mem hb))

/-- **Universal Bounded-Degree Varentropy Bound via Local Entropy-Production Variance
(`varentropy_le_entropy_prod_var`)**:
For EVERY finite reversible Markov kernel `K` with minimum positive edge weight `α ∈ (0, 1]`,
origin `o`, and `0 < t₀ ≤ t` with `p_u > 0` on `[t₀, t]`:
`√V(p_t) ≤ √(V(p_{t₀}) + (4 (log (1/α))² + 4(t₀+1)/t₀²) (t - t₀)) + ∫_{t₀}^t √Var_{p_u}(L ℓ_u) du`.
Combined with `varentropy_to_tv_window`, any bounded-degree expander sequence whose local
entropy production rate `L ℓ_u` concentrates in `L²(p_u)` (`(1/t) ∫ √Var(L ℓ_u) du → 0`)
exhibits total-variation cutoff (even when `H(t)` has macroscopic concave bends!). -/
theorem varentropy_le_entropy_prod_var (K : RevKernel V) (o : V) {α t₀ t : ℝ}
    (hα : 0 < α) (hα1 : α ≤ 1) (ht₀ : 0 < t₀) (ht : t₀ ≤ t)
    (hmin : ∀ x y, K.P x y ≠ 0 → α ≤ K.P x y)
    (hpos : ∀ u ∈ Set.Icc t₀ t, ∀ x, 0 < K.heatKernel u o x) :
    let C : ℝ := 4 * (Real.log (1 / α)) ^ 2 + 4 * (t₀ + 1) / t₀ ^ 2
    let varPhi : ℝ → ℝ := fun u =>
      let p : V → ℝ := fun x => K.heatKernel u o x
      let ell : V → ℝ := fun x => -Real.log (p x)
      let Hp : ℝ := ∑ x, p x * genApply K.P ell x
      ∑ x, p x * (genApply K.P ell x - Hp) ^ 2
    Real.sqrt (varentropy (fun x => K.heatKernel t o x)) ≤
      Real.sqrt (varentropy (fun x => K.heatKernel t₀ o x) + C * (t - t₀)) +
        ∫ u in t₀..t, Real.sqrt (varPhi u) := by
  intro C varPhi
  let Vfn : ℝ → ℝ := fun u => varentropy (fun x => K.heatKernel u o x)
  let V' : ℝ → ℝ := fun u =>
    let p : V → ℝ := fun x => K.heatKernel u o x
    let ell : V → ℝ := fun x => -Real.log (p x)
    let H : ℝ := ent p
    let Hp : ℝ := ∑ x, p x * genApply K.P ell x
    2 * dirichlet K.P p ell ell - 2 * Hp +
      2 * ∑ x, p x * (ell x - H) * (genApply K.P ell x - Hp)
  have hV_nn : ∀ u ∈ Set.Icc t₀ t, 0 ≤ Vfn u := fun u hu =>
    Finset.sum_nonneg fun x _ => mul_nonneg (hpos u hu x).le (sq_nonneg _)
  have hderiv : ∀ u ∈ Set.Icc t₀ t, HasDerivAt Vfn (V' u) u := fun u hu =>
    varentropy_hasDerivAt K o (hpos u hu)
  have hC_nn : 0 ≤ C := by dsimp only [C]; positivity
  have hvarPhi_nn : ∀ u ∈ Set.Icc t₀ t, 0 ≤ varPhi u := fun u hu =>
    Finset.sum_nonneg fun x _ => mul_nonneg (hpos u hu x).le (sq_nonneg _)
  have hB_cont : ContinuousOn (fun u => Real.sqrt (varPhi u)) (Set.Icc t₀ t) := by
    refine ContinuousOn.sqrt ?_
    have hp_cont : ∀ x : V, ContinuousOn (fun u => K.heatKernel u o x) (Set.Icc t₀ t) :=
      fun x => (K.heatKernel_continuous o x).continuousOn
    have hell_cont : ∀ x : V, ContinuousOn (fun u => -Real.log (K.heatKernel u o x)) (Set.Icc t₀ t) :=
      fun x => ((hp_cont x).log fun u hu => (hpos u hu x).ne').neg
    have hLell_cont : ∀ x : V, ContinuousOn
        (fun u => genApply K.P (fun z => -Real.log (K.heatKernel u o z)) x) (Set.Icc t₀ t) := by
      intro x; unfold genApply
      exact continuousOn_sum_finset Finset.univ _ fun y _ =>
        continuousOn_const.mul ((hell_cont y).sub (hell_cont x))
    have hHp_cont : ContinuousOn
        (fun u => ∑ x, K.heatKernel u o x *
          genApply K.P (fun z => -Real.log (K.heatKernel u o z)) x) (Set.Icc t₀ t) :=
      continuousOn_sum_finset Finset.univ _ fun x _ => (hp_cont x).mul (hLell_cont x)
    exact continuousOn_sum_finset Finset.univ _ fun x _ =>
      (hp_cont x).mul (((hLell_cont x).sub hHp_cont).pow 2)
  have hineq : ∀ u ∈ Set.Icc t₀ t, V' u ≤ C + 2 * Real.sqrt (varPhi u) * Real.sqrt (Vfn u) := by
    intro u hu
    have hu_pos : 0 < u := lt_of_lt_of_le ht₀ hu.1
    set p : V → ℝ := fun x => K.heatKernel u o x
    set ell : V → ℝ := fun x => -Real.log (p x)
    set H : ℝ := ent p
    set Hp : ℝ := ∑ x, p x * genApply K.P ell x
    -- 1. Fisher bound: 2 * dirichlet K.P p ell ell ≤ C
    have hfish := universal_fisher_bound K o hα hα1 hu_pos hmin (hpos u hu)
    have hmono_t : (u + 1) / u ^ 2 ≤ (t₀ + 1) / t₀ ^ 2 := by
      have h1 : (u + 1) / u ^ 2 = 1 / u + 1 / u ^ 2 := by field_simp [hu_pos.ne']
      have h2 : (t₀ + 1) / t₀ ^ 2 = 1 / t₀ + 1 / t₀ ^ 2 := by field_simp [ht₀.ne']
      rw [h1, h2]
      have ha : 1 / u ≤ 1 / t₀ := one_div_le_one_div_of_le ht₀ hu.1
      have hb : 1 / u ^ 2 ≤ 1 / t₀ ^ 2 :=
        one_div_le_one_div_of_le (sq_pos_of_pos ht₀) (pow_le_pow_left₀ ht₀.le hu.1 2)
      linarith
    have hfishC : 2 * dirichlet K.P p ell ell ≤ C := by
      have hfish' : 2 * dirichlet K.P p ell ell ≤
          4 * (Real.log (1 / α)) ^ 2 + 4 * (u + 1) / u ^ 2 := hfish
      have h4 : 4 * (u + 1) / u ^ 2 ≤ 4 * (t₀ + 1) / t₀ ^ 2 := by
        rw [mul_div_assoc, mul_div_assoc]; linarith
      dsimp only [C]; linarith
    -- 2. Non-negativity of entropy production Hp ≥ 0
    have hHp_nn : 0 ≤ Hp := by
      -- Hp = ∑ x, p x * ∑ y, P x y * (ell y - ell x) = (1/2) ∑_{x,y} P(x,y) (p x - p y)(log(p x) - log(p y)) ≥ 0
      have hsym_Hp : Hp = (1 / 2 : ℝ) * ∑ x, ∑ y, K.P x y * (p x - p y) * (Real.log (p x) - Real.log (p y)) := by
        have h1 : Hp = ∑ x, ∑ y, K.P x y * p x * (Real.log (p x) - Real.log (p y)) := by
          dsimp only [Hp, genApply, ell]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => by ring
        have hswap : ∑ x, ∑ y, K.P x y * p x * (Real.log (p x) - Real.log (p y)) =
            ∑ x, ∑ y, K.P x y * (-p y) * (Real.log (p x) - Real.log (p y)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
          rw [K.symm y x]; ring
        have h2 : 2 * Hp = ∑ x, ∑ y, K.P x y * (p x - p y) * (Real.log (p x) - Real.log (p y)) := by
          calc 2 * Hp = Hp + Hp := by ring
            _ = (∑ x, ∑ y, K.P x y * p x * (Real.log (p x) - Real.log (p y))) +
                (∑ x, ∑ y, K.P x y * (-p y) * (Real.log (p x) - Real.log (p y))) := by
                  rw [h1]; nth_rw 2 [hswap]
            _ = _ := by
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun x _ => ?_
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun y _ => by ring
        linarith
      rw [hsym_Hp]
      refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => ?_)
      have hmono : 0 ≤ (p x - p y) * (Real.log (p x) - Real.log (p y)) := by
        rcases le_total (p y) (p x) with hle | hle
        · exact mul_nonneg (by linarith) (sub_nonneg.mpr (Real.log_le_log (hpos u hu y) hle))
        · exact mul_nonneg_of_nonpos_of_nonpos (by linarith)
            (sub_nonpos.mpr (Real.log_le_log (hpos u hu x) hle))
      rw [mul_assoc]
      exact mul_nonneg (K.nonneg x y) hmono
    -- 3. Cauchy–Schwarz on covariance: ∑ p (ell - H)(L ell - Hp) ≤ √(varPhi u) * √(Vfn u)
    have hcov_le : ∑ x, p x * (ell x - H) * (genApply K.P ell x - Hp) ≤
        Real.sqrt (varPhi u) * Real.sqrt (Vfn u) := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset V)
        (fun x => Real.sqrt (p x) * (genApply K.P ell x - Hp))
        (fun x => Real.sqrt (p x) * (ell x - H))
      have hlhs : ∑ x, (Real.sqrt (p x) * (genApply K.P ell x - Hp)) *
          (Real.sqrt (p x) * (ell x - H)) =
          ∑ x, p x * (ell x - H) * (genApply K.P ell x - Hp) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        have hsq := Real.mul_self_sqrt (hpos u hu x).le
        calc (Real.sqrt (p x) * (genApply K.P ell x - Hp)) * (Real.sqrt (p x) * (ell x - H))
            = (Real.sqrt (p x) * Real.sqrt (p x)) * (ell x - H) * (genApply K.P ell x - Hp) := by ring
          _ = _ := by rw [hsq]
      have hr1 : ∑ x, (Real.sqrt (p x) * (genApply K.P ell x - Hp)) ^ 2 = varPhi u := by
        dsimp only [varPhi]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [mul_pow, Real.sq_sqrt (hpos u hu x).le]
      have hr2 : ∑ x, (Real.sqrt (p x) * (ell x - H)) ^ 2 = Vfn u := by
        dsimp only [Vfn, varentropy, ell, H, p]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [mul_pow, Real.sq_sqrt (hpos u hu x).le]
      rw [hlhs, hr1, hr2] at hcs
      have hprod_nn : 0 ≤ Real.sqrt (varPhi u) * Real.sqrt (Vfn u) := by positivity
      have hsq_prod : (Real.sqrt (varPhi u) * Real.sqrt (Vfn u)) ^ 2 = varPhi u * Vfn u := by
        rw [mul_pow, Real.sq_sqrt (hvarPhi_nn u hu), Real.sq_sqrt (hV_nn u hu)]
      nlinarith
    dsimp only [V']
    linarith
  have hbih := bihari_sqrt_bound ht hV_nn hderiv (fun _ _ => hC_nn)
    (fun u hu => Real.sqrt_nonneg _) continuousOn_const hB_cont hineq
  have hintC : ∫ _u in t₀..t, C = C * (t - t₀) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  rw [hintC] at hbih
  exact hbih

end VarentropyEvolution

/-! ## 2. Supermodular Two-Parameter Left–Right Variance Surface & First-Half Dominance -/

section SupermodularSurface

variable {Γ : Type*} [Group Γ] [Fintype Γ] [DecidableEq Γ]

namespace CayleyWalk

/-- Right-twisted Bakry–Émery (`Γ_R(P_s^L f) ≤ P_s^L(Γ_R f)`) — exact mirror image of
`twisted_bakry_emery_pointwise` via inversion symmetry `x ↦ x⁻¹`! -/
theorem right_twisted_bakry_emery_pointwise (W : CayleyWalk Γ) {s : ℝ} (hs : 0 ≤ s)
    (f : Γ → ℝ) (x : Γ) :
    carre W.rightKernel.P (W.leftKernel.applySemi s f) (W.leftKernel.applySemi s f) x ≤
      W.leftKernel.applySemi s (fun z => carre W.rightKernel.P f f z) x := by
  let g : Γ → ℝ := fun z => f z⁻¹
  have hL : W.leftKernel.applySemi s f x = W.rightKernel.applySemi s g x⁻¹ := by
    unfold RevKernel.applySemi
    simp only [Matrix.mulVec, dotProduct]
    let e : Γ ≃ Γ := Equiv.inv Γ
    rw [← Fintype.sum_equiv e
      (fun y => W.leftKernel.heatKernel s x y⁻¹ * f y⁻¹)
      (fun y => W.leftKernel.heatKernel s x y * f y) (fun _ => rfl)]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hH : W.leftKernel.heatKernel s x y⁻¹ = W.rightKernel.heatKernel s x⁻¹ y := by
      have h1 := W.rightHeat_inv s x y⁻¹
      rw [inv_inv] at h1
      exact h1.symm
    rw [hH]
  have hL_all : ∀ y, W.leftKernel.applySemi s f y = W.rightKernel.applySemi s g y⁻¹ := by
    intro y
    unfold RevKernel.applySemi
    simp only [Matrix.mulVec, dotProduct]
    let e : Γ ≃ Γ := Equiv.inv Γ
    rw [← Fintype.sum_equiv e
      (fun z => W.leftKernel.heatKernel s y z⁻¹ * f z⁻¹)
      (fun z => W.leftKernel.heatKernel s y z * f z) (fun _ => rfl)]
    refine Finset.sum_congr rfl fun z _ => ?_
    have hH : W.leftKernel.heatKernel s y z⁻¹ = W.rightKernel.heatKernel s y⁻¹ z := by
      have h1 := W.rightHeat_inv s y z⁻¹
      rw [inv_inv] at h1
      exact h1.symm
    rw [hH]
  have hcarre_inv : ∀ (u : Γ → ℝ) (z : Γ),
      carre W.rightKernel.P u u z = carre W.leftKernel.P (fun w => u w⁻¹) (fun w => u w⁻¹) z⁻¹ := by
    intro u z
    unfold carre
    congr 1
    let e : Γ ≃ Γ := Equiv.inv Γ
    rw [← Fintype.sum_equiv e
      (fun y => W.rightKernel.P z y⁻¹ * (u y⁻¹ - u z) * (u y⁻¹ - u z))
      (fun y => W.rightKernel.P z y * (u y - u z) * (u y - u z)) (fun _ => rfl)]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hP : W.rightKernel.P z y⁻¹ = W.leftKernel.P z⁻¹ y := by
      have h := W.rightKernel_inv z⁻¹ y
      rw [inv_inv] at h
      exact h
    rw [hP]
    simp only [inv_inv]
  have h1 := W.twisted_bakry_emery_pointwise hs g x⁻¹
  have hlhs : carre W.rightKernel.P (W.leftKernel.applySemi s f) (W.leftKernel.applySemi s f) x =
      carre W.leftKernel.P (W.rightKernel.applySemi s g) (W.rightKernel.applySemi s g) x⁻¹ := by
    rw [hcarre_inv]
    have hfun : (fun w => W.leftKernel.applySemi s f w⁻¹) = W.rightKernel.applySemi s g :=
      funext fun w => by rw [hL_all w⁻¹, inv_inv]
    rw [hfun]
  have hrhs : W.leftKernel.applySemi s (fun z => carre W.rightKernel.P f f z) x =
      W.rightKernel.applySemi s (fun z => carre W.leftKernel.P g g z) x⁻¹ := by
    unfold RevKernel.applySemi
    simp only [Matrix.mulVec, dotProduct]
    let e : Γ ≃ Γ := Equiv.inv Γ
    rw [← Fintype.sum_equiv e
      (fun y => W.leftKernel.heatKernel s x y⁻¹ * carre W.rightKernel.P f f y⁻¹)
      (fun y => W.leftKernel.heatKernel s x y * carre W.rightKernel.P f f y) (fun _ => rfl)]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hH : W.leftKernel.heatKernel s x y⁻¹ = W.rightKernel.heatKernel s x⁻¹ y := by
      have h := W.rightHeat_inv s x y⁻¹
      rw [inv_inv] at h
      exact h.symm
    have hC : carre W.rightKernel.P f f y⁻¹ = carre W.leftKernel.P g g y := by
      rw [hcarre_inv f y⁻¹, inv_inv]
    rw [hH, hC]
  rw [hlhs, hrhs]
  exact h1

/-- Two-parameter left–right variance surface on the triangle `{a, b ≥ 0, a + b ≤ t}`:
`F(a, b) = E_{p_{t - a - b}}[(P_a^R P_b^L ℓ_t)²] - H(p_t)²`. -/
def lrSurface (W : CayleyWalk Γ) (t a b : ℝ) : ℝ :=
  let ell : Γ → ℝ := fun x => -Real.log (W.rightKernel.heatKernel t 1 x)
  (∑ x, W.rightKernel.heatKernel (t - a - b) 1 x *
    (W.rightKernel.applySemi a (W.leftKernel.applySemi b ell) x) ^ 2) -
    (ent (fun x => W.rightKernel.heatKernel t 1 x)) ^ 2

/-- Exact partial derivative `-∂_a F(a, b) = 2 E^R_{p_{t-a-b}}(P_a^R P_b^L ℓ_t)`. -/
lemma lrSurface_hasDerivAt_a (W : CayleyWalk Γ) (t b a : ℝ) :
    let ell : Γ → ℝ := fun x => -Real.log (W.rightKernel.heatKernel t 1 x)
    HasDerivAt (fun u => W.lrSurface t u b)
      (-2 * dirichlet W.rightKernel.P (fun x => W.rightKernel.heatKernel (t - a - b) 1 x)
        (W.rightKernel.applySemi a (W.leftKernel.applySemi b ell))
        (W.rightKernel.applySemi a (W.leftKernel.applySemi b ell))) a := by
  intro ell
  have h1 := martingale_second_moment_hasDerivAt W.rightKernel 1 (t - b)
    (W.leftKernel.applySemi b ell) a
  have hfun : (fun u => W.lrSurface t u b) =
      fun u => (∑ x, W.rightKernel.heatKernel ((t - b) - u) 1 x *
        (W.rightKernel.applySemi u (W.leftKernel.applySemi b ell) x) ^ 2) -
        (ent (fun x => W.rightKernel.heatKernel t 1 x)) ^ 2 := by
    funext u; unfold lrSurface; dsimp only
    congr 1; refine Finset.sum_congr rfl fun x _ => ?_
    have htime : t - u - b = (t - b) - u := by ring
    rw [htime]
  rw [hfun]
  have hd := h1.sub_const ((ent (fun x => W.rightKernel.heatKernel t 1 x)) ^ 2)
  refine hd.congr_deriv ?_
  have : (t - b) - a = t - a - b := by ring
  rw [this]

/-- `P_a^R` and `P_b^L` commute on functions (`P_a^R (P_b^L f) = P_b^L (P_a^R f)`). -/
lemma applyRight_applyLeft_comm (W : CayleyWalk Γ) (a b : ℝ) (f : Γ → ℝ) :
    W.rightKernel.applySemi a (W.leftKernel.applySemi b f) =
      W.leftKernel.applySemi b (W.rightKernel.applySemi a f) := by
  have hcomm_gen : Commute (a • W.rightKernel.gen) (b • W.leftKernel.gen) := by
    have h0 : Commute W.rightKernel.gen W.leftKernel.gen := by
      show W.rightKernel.gen * W.leftKernel.gen = W.leftKernel.gen * W.rightKernel.gen
      simp only [RevKernel.gen, mul_sub, sub_mul, mul_one, one_mul, W.right_left_P_comm]
      abel
    exact (h0.smul_left a).smul_right b
  have hcomm_H : W.rightKernel.heatKernel a * W.leftKernel.heatKernel b =
      W.leftKernel.heatKernel b * W.rightKernel.heatKernel a := by
    unfold RevKernel.heatKernel
    rw [← Matrix.exp_add_of_commute _ _ hcomm_gen, add_comm,
      Matrix.exp_add_of_commute _ _ hcomm_gen.symm]
  ext x
  unfold RevKernel.applySemi
  rw [Matrix.mulVec_mulVec, hcomm_H, ← Matrix.mulVec_mulVec]

/-- Monotonicity of `-∂_a F(a, b)` in `b`: by right-twisted Bakry–Émery (`κ = 0`),
for `b₁ ≤ b₂` and `a + b₂ ≤ t`, `2 E^R_{p_{t-a-b₂}}(P_a^R P_{b₂}^L ℓ_t) ≤ 2 E^R_{p_{t-a-b₁}}(P_a^R P_{b₁}^L ℓ_t)`. -/
lemma lrSurface_deriv_a_antitone_b (W : CayleyWalk Γ) {t a b₁ b₂ : ℝ}
    (hb : b₁ ≤ b₂) (hab : a + b₂ ≤ t) :
    let ell : Γ → ℝ := fun x => -Real.log (W.rightKernel.heatKernel t 1 x)
    2 * dirichlet W.rightKernel.P (fun x => W.rightKernel.heatKernel (t - a - b₂) 1 x)
        (W.rightKernel.applySemi a (W.leftKernel.applySemi b₂ ell))
        (W.rightKernel.applySemi a (W.leftKernel.applySemi b₂ ell)) ≤
      2 * dirichlet W.rightKernel.P (fun x => W.rightKernel.heatKernel (t - a - b₁) 1 x)
        (W.rightKernel.applySemi a (W.leftKernel.applySemi b₁ ell))
        (W.rightKernel.applySemi a (W.leftKernel.applySemi b₁ ell)) := by
  intro ell
  set f₁ : Γ → ℝ := W.rightKernel.applySemi a (W.leftKernel.applySemi b₁ ell)
  have hf₂ : W.rightKernel.applySemi a (W.leftKernel.applySemi b₂ ell) =
      W.leftKernel.applySemi (b₂ - b₁) f₁ := by
    dsimp only [f₁]
    rw [W.applyRight_applyLeft_comm a b₂ ell,
      show b₂ = (b₂ - b₁) + b₁ by ring,
      W.leftKernel.applySemi_add (b₂ - b₁) b₁ (W.rightKernel.applySemi a ell),
      ← W.applyRight_applyLeft_comm a b₁ ell]
    simp only [add_sub_cancel_right]
  rw [hf₂]
  have hdir : dirichlet W.rightKernel.P (fun x => W.rightKernel.heatKernel (t - a - b₂) 1 x)
        (W.leftKernel.applySemi (b₂ - b₁) f₁) (W.leftKernel.applySemi (b₂ - b₁) f₁) ≤
      dirichlet W.rightKernel.P (fun x => W.rightKernel.heatKernel (t - a - b₁) 1 x) f₁ f₁ := by
    simp_rw [dirichlet_eq_sum_carre]
    calc ∑ x, W.rightKernel.heatKernel (t - a - b₂) 1 x *
            carre W.rightKernel.P (W.leftKernel.applySemi (b₂ - b₁) f₁)
              (W.leftKernel.applySemi (b₂ - b₁) f₁) x
        ≤ ∑ x, W.rightKernel.heatKernel (t - a - b₂) 1 x *
            W.leftKernel.applySemi (b₂ - b₁) (fun z => carre W.rightKernel.P f₁ f₁ z) x := by
          refine Finset.sum_le_sum fun x _ =>
            mul_le_mul_of_nonneg_left
              (W.right_twisted_bakry_emery_pointwise (by linarith) f₁ x)
              (W.rightKernel.heatKernel_nonneg (by linarith) 1 x)
      _ = ∑ z, W.rightKernel.heatKernel (t - a - b₁) 1 z * carre W.rightKernel.P f₁ f₁ z := by
          unfold RevKernel.applySemi
          simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z _ => ?_
          have hck : ∑ x, W.rightKernel.heatKernel (t - a - b₂) 1 x *
              W.leftKernel.heatKernel (b₂ - b₁) x z =
              W.rightKernel.heatKernel (t - a - b₁) 1 z := by
            -- P_u^R(1, x) = P_u^L(1, x), so ∑_x P_{t-a-b₂}^L(1, x) P_{b₂-b₁}^L(x, z) = P_{t-a-b₁}^L(1, z) = P_{t-a-b₁}^R(1, z)!
            have hL1 : ∀ x, W.rightKernel.heatKernel (t - a - b₂) 1 x =
                W.leftKernel.heatKernel (t - a - b₂) 1 x := fun x =>
              (W.leftHeat_one_eq_rightHeat_one (t - a - b₂) x).symm
            have hL2 : W.rightKernel.heatKernel (t - a - b₁) 1 z =
                W.leftKernel.heatKernel (t - a - b₁) 1 z :=
              (W.leftHeat_one_eq_rightHeat_one (t - a - b₁) z).symm
            simp_rw [hL1]
            rw [hL2]
            have hadd := congr_fun (congr_fun
              (W.leftKernel.heatKernel_add (t - a - b₂) (b₂ - b₁)) 1) z
            rw [Matrix.mul_apply] at hadd
            have htime : (t - a - b₂) + (b₂ - b₁) = t - a - b₁ := by ring
            rw [htime] at hadd
            exact hadd.symm
          calc ∑ x, W.rightKernel.heatKernel (t - a - b₂) 1 x *
                  (W.leftKernel.heatKernel (b₂ - b₁) x z * carre W.rightKernel.P f₁ f₁ z)
              = (∑ x, W.rightKernel.heatKernel (t - a - b₂) 1 x *
                  W.leftKernel.heatKernel (b₂ - b₁) x z) * carre W.rightKernel.P f₁ f₁ z := by
                rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ => by ring
            _ = _ := by rw [hck]
  linarith

/-- **Supermodularity of the Two-Parameter Left–Right Variance Surface (`lr_surface_supermodular`)**:
For EVERY finite group `Γ`, symmetric step law `W`, and rectangle `[a₁, a₂] × [b₁, b₂]`
inside `{a, b ≥ 0, a + b ≤ t}`:
`F(a₂, b₂) + F(a₁, b₁) ≥ F(a₁, b₂) + F(a₂, b₁)`. -/
theorem lr_surface_supermodular (W : CayleyWalk Γ) {t a₁ a₂ b₁ b₂ : ℝ}
    (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) (hab : a₂ + b₂ ≤ t) :
    W.lrSurface t a₁ b₂ + W.lrSurface t a₂ b₁ ≤ W.lrSurface t a₂ b₂ + W.lrSurface t a₁ b₁ := by
  let ell : Γ → ℝ := fun x => -Real.log (W.rightKernel.heatKernel t 1 x)
  have hcont_dir : ∀ b : ℝ, Continuous (fun u =>
      -2 * dirichlet W.rightKernel.P (fun x => W.rightKernel.heatKernel (t - u - b) 1 x)
        (W.rightKernel.applySemi u (W.leftKernel.applySemi b ell))
        (W.rightKernel.applySemi u (W.leftKernel.applySemi b ell))) := by
    intro b
    have hsum_c : ∀ (s : Finset Γ) (φ : Γ → ℝ → ℝ),
        (∀ a ∈ s, Continuous (φ a)) → Continuous (fun r => ∑ a ∈ s, φ a r) := by
      intro s φ hφ; classical
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert a s ha ih =>
        have hf : (fun r => ∑ x ∈ insert a s, φ x r) = fun r => φ a r + ∑ x ∈ s, φ x r := by
          funext r; exact Finset.sum_insert ha
        rw [hf]
        exact (hφ a (Finset.mem_insert_self a s)).add (ih fun x hx => hφ x (Finset.mem_insert_of_mem hx))
    unfold dirichlet RevKernel.applySemi
    refine continuous_const.mul (continuous_const.mul (hsum_c Finset.univ _ fun x _ =>
      hsum_c Finset.univ _ fun y _ => ?_))
    have hμ : Continuous (fun u => W.rightKernel.heatKernel (t - u - b) 1 x) :=
      (W.rightKernel.heatKernel_continuous 1 x).comp ((continuous_const.sub continuous_id).sub continuous_const)
    have hfx : Continuous (fun u => (W.rightKernel.heatKernel u *ᵥ W.leftKernel.applySemi b ell) x) :=
      hsum_c Finset.univ _ fun z _ => (W.rightKernel.heatKernel_continuous x z).mul continuous_const
    have hfy : Continuous (fun u => (W.rightKernel.heatKernel u *ᵥ W.leftKernel.applySemi b ell) y) :=
      hsum_c Finset.univ _ fun z _ => (W.rightKernel.heatKernel_continuous y z).mul continuous_const
    exact (((hμ.mul continuous_const).mul (hfy.sub hfx)).mul (hfy.sub hfx))
  have hftc1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ => W.lrSurface_hasDerivAt_a t b₁ u) ((hcont_dir b₁).intervalIntegrable a₁ a₂)
  have hftc2 := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ => W.lrSurface_hasDerivAt_a t b₂ u) ((hcont_dir b₂).intervalIntegrable a₁ a₂)
  have hmono := intervalIntegral.integral_mono_on ha
    ((hcont_dir b₁).intervalIntegrable (μ := MeasureTheory.volume) a₁ a₂)
    ((hcont_dir b₂).intervalIntegrable (μ := MeasureTheory.volume) a₁ a₂)
    fun u hu => by
      have h := W.lrSurface_deriv_a_antitone_b (t := t) (a := u) hb (by linarith [hu.2])
      linarith
  rw [hftc1, hftc2] at hmono
  linarith

/-- Symmetry `F(a, b) = F(b, a)` of the left–right variance surface. -/
lemma lrSurface_symm (W : CayleyWalk Γ) (t a b : ℝ) :
    W.lrSurface t a b = W.lrSurface t b a := by
  unfold lrSurface; dsimp only
  congr 1
  let ell : Γ → ℝ := fun x => -Real.log (W.rightKernel.heatKernel t 1 x)
  have heven : ∀ x, ell x⁻¹ = ell x := fun x => by dsimp only [ell]; rw [W.heat_inv_symm t x]
  let e : Γ ≃ Γ := Equiv.inv Γ
  rw [← Fintype.sum_equiv e
    (fun x => W.rightKernel.heatKernel (t - a - b) 1 x⁻¹ *
      (W.rightKernel.applySemi a (W.leftKernel.applySemi b ell) x⁻¹) ^ 2)
    (fun x => W.rightKernel.heatKernel (t - a - b) 1 x *
      (W.rightKernel.applySemi a (W.leftKernel.applySemi b ell) x) ^ 2) (fun _ => rfl)]
  refine Finset.sum_congr rfl fun x _ => ?_
  have htime : t - a - b = t - b - a := by ring
  rw [htime, W.heat_inv_symm (t - b - a) x]
  congr 1; congr 1
  -- Show (P_a^R P_b^L ell)(x⁻¹) = (P_b^R P_a^L ell)(x)
  have hstep : ∀ (u : ℝ) (f : Γ → ℝ) (z : Γ),
      W.rightKernel.applySemi u f z⁻¹ = W.leftKernel.applySemi u (fun w => f w⁻¹) z := by
    intro u f z
    unfold RevKernel.applySemi
    simp only [Matrix.mulVec, dotProduct]
    rw [← Fintype.sum_equiv e
      (fun y => W.rightKernel.heatKernel u z⁻¹ y⁻¹ * f y⁻¹)
      (fun y => W.rightKernel.heatKernel u z⁻¹ y * f y) (fun _ => rfl)]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [W.rightHeat_inv u z y]
  rw [hstep a _ x]
  have hinner : (fun w => W.leftKernel.applySemi b ell w⁻¹) = W.rightKernel.applySemi b ell := by
    funext w
    rw [W.applyLeft_eq_applyRight_inv b heven w⁻¹, inv_inv]
  rw [hinner, ← W.applyRight_applyLeft_comm b a ell]

/-- **Universal Martingale First-Half Dominance (`martingale_first_half_dominance`)**:
On EVERY finite group `Γ` with symmetric step law `W` (ZERO curvature, ZERO weak-symmetry
assumptions!), letting `A_t(s) = 2 E^R_{p_{t-s}}(P_s^R ℓ_t)` be the martingale density of
varentropy:
1. For every `a ∈ [0, t]`: `F(a, 0) + F(t - a, 0) ≤ V(p_t)`.
2. At `a = t / 2`: `∫_{t/2}^t A_t(s) ds ≤ ∫_0^{t/2} A_t(s) ds`
   (at least half of the varentropy is ALWAYS produced in the first half `[0, t/2]`!). -/
theorem martingale_first_half_dominance (W : CayleyWalk Γ) {t a : ℝ}
    (ha0 : 0 ≤ a) (hat : a ≤ t) :
    let ell : Γ → ℝ := fun x => -Real.log (W.rightKernel.heatKernel t 1 x)
    let A : ℝ → ℝ := fun s =>
      2 * dirichlet W.rightKernel.P (fun x => W.rightKernel.heatKernel (t - s) 1 x)
        (W.rightKernel.applySemi s ell) (W.rightKernel.applySemi s ell)
    W.lrSurface t a 0 + W.lrSurface t (t - a) 0 ≤ varentropy (fun x => W.rightKernel.heatKernel t 1 x) ∧
    (a = t / 2 → ∫ s in (t / 2)..t, A s ≤ ∫ s in (0 : ℝ)..(t / 2), A s) := by
  intro ell A
  have hsup := W.lr_surface_supermodular (t := t) (a₁ := 0) (a₂ := a) (b₁ := 0) (b₂ := t - a)
    ha0 (by linarith) (by linarith)
  have hF00 : W.lrSurface t 0 0 = varentropy (fun x => W.rightKernel.heatKernel t 1 x) := by
    unfold lrSurface
    simp only [sub_zero, RevKernel.applySemi_zero]
    unfold varentropy ent
    set H := -∑ x, W.rightKernel.heatKernel t 1 x * Real.log (W.rightKernel.heatKernel t 1 x)
    have hsum1 := W.rightKernel.heatKernel_row_sum t 1
    have hmean : ∑ x, W.rightKernel.heatKernel t 1 x * (-Real.log (W.rightKernel.heatKernel t 1 x)) = H := by
      simp [H, mul_neg, Finset.sum_neg_distrib]
    calc (∑ x, W.rightKernel.heatKernel t 1 x * (-Real.log (W.rightKernel.heatKernel t 1 x)) ^ 2) - H ^ 2
        = (∑ x, W.rightKernel.heatKernel t 1 x * (-Real.log (W.rightKernel.heatKernel t 1 x)) ^ 2)
          - 2 * H * (∑ x, W.rightKernel.heatKernel t 1 x * (-Real.log (W.rightKernel.heatKernel t 1 x)))
          + H ^ 2 * (∑ x, W.rightKernel.heatKernel t 1 x) := by rw [hmean, hsum1]; ring
      _ = ∑ x, W.rightKernel.heatKernel t 1 x * (-Real.log (W.rightKernel.heatKernel t 1 x) - H) ^ 2 := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x _ => by ring
  have hFhyp : W.lrSurface t a (t - a) = 0 := by
    unfold lrSurface
    have htime : t - a - (t - a) = 0 := by ring
    rw [htime, RevKernel.heatKernel_zero]
    simp only [Matrix.one_apply]
    rw [Finset.sum_eq_single 1]
    · simp only [↓reduceIte, one_mul]
      have hval : W.rightKernel.applySemi a (W.leftKernel.applySemi (t - a) ell) 1 =
          ent (fun x => W.rightKernel.heatKernel t 1 x) := by
        unfold RevKernel.applySemi
        simp only [Matrix.mulVec, dotProduct]
        have hck : ∑ y, W.rightKernel.heatKernel a 1 y *
            (∑ z, W.leftKernel.heatKernel (t - a) y z * ell z) =
            ∑ z, W.rightKernel.heatKernel t 1 z * ell z := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z _ => ?_
          have h1 : ∀ y, W.rightKernel.heatKernel a 1 y = W.leftKernel.heatKernel a 1 y := fun y =>
            (W.leftHeat_one_eq_rightHeat_one a y).symm
          have h2 : W.rightKernel.heatKernel t 1 z = W.leftKernel.heatKernel t 1 z :=
            (W.leftHeat_one_eq_rightHeat_one t z).symm
          calc ∑ y, W.rightKernel.heatKernel a 1 y * (W.leftKernel.heatKernel (t - a) y z * ell z)
              = (∑ y, W.leftKernel.heatKernel a 1 y * W.leftKernel.heatKernel (t - a) y z) * ell z := by
                rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun y _ => by rw [h1 y]; ring
            _ = W.leftKernel.heatKernel (a + (t - a)) 1 z * ell z := by
                have hadd := congr_fun (congr_fun (W.leftKernel.heatKernel_add a (t - a)) 1) z
                rw [Matrix.mul_apply] at hadd; rw [← hadd]
            _ = W.rightKernel.heatKernel t 1 z * ell z := by
                have : a + (t - a) = t := by ring
                rw [this, ← h2]
        rw [hck]
        unfold ent ell; simp only [mul_neg, Finset.sum_neg_distrib]
      rw [hval]; ring
    · intro x _ hx1; simp [Ne.symm hx1]
    · intro hm; exact absurd (Finset.mem_univ 1) hm
  have hpart1 : W.lrSurface t a 0 + W.lrSurface t (t - a) 0 ≤
      varentropy (fun x => W.rightKernel.heatKernel t 1 x) := by
    rw [W.lrSurface_symm t 0 (t - a), hFhyp, hF00, zero_add] at hsup
    linarith
  refine ⟨hpart1, fun hhalf => ?_⟩
  subst hhalf
  have hF_le : 2 * W.lrSurface t (t / 2) 0 ≤ varentropy (fun x => W.rightKernel.heatKernel t 1 x) := by
    have : t - t / 2 = t / 2 := by ring
    rw [this] at hpart1; linarith
  -- Connect F(t/2, 0) = ∫_{t/2}^t A s ds and V = ∫_0^{t/2} A s ds + ∫_{t/2}^t A s ds!
  have hcont_A : Continuous A := by
    have hsum_c : ∀ (s : Finset Γ) (φ : Γ → ℝ → ℝ),
        (∀ x ∈ s, Continuous (φ x)) → Continuous (fun r => ∑ x ∈ s, φ x r) := by
      intro s φ hφ; classical
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert x s hx ih =>
        have hf : (fun r => ∑ y ∈ insert x s, φ y r) = fun r => φ x r + ∑ y ∈ s, φ y r := by
          funext r; exact Finset.sum_insert hx
        rw [hf]
        exact (hφ x (Finset.mem_insert_self x s)).add (ih fun y hy => hφ y (Finset.mem_insert_of_mem hy))
    unfold A dirichlet RevKernel.applySemi
    refine continuous_const.mul (continuous_const.mul (hsum_c Finset.univ _ fun x _ =>
      hsum_c Finset.univ _ fun y _ => ?_))
    have hμ : Continuous (fun s => W.rightKernel.heatKernel (t - s) 1 x) :=
      (W.rightKernel.heatKernel_continuous 1 x).comp (continuous_const.sub continuous_id)
    have hfx : Continuous (fun s => (W.rightKernel.heatKernel s *ᵥ ell) x) :=
      hsum_c Finset.univ _ fun z _ => (W.rightKernel.heatKernel_continuous x z).mul continuous_const
    have hfy : Continuous (fun s => (W.rightKernel.heatKernel s *ᵥ ell) y) :=
      hsum_c Finset.univ _ fun z _ => (W.rightKernel.heatKernel_continuous y z).mul continuous_const
    exact (((hμ.mul continuous_const).mul (hfy.sub hfx)).mul (hfy.sub hfx))
  have hderiv0 : ∀ u ∈ Set.uIcc (t / 2) t, HasDerivAt (fun s => W.lrSurface t s 0) (-A u) u := by
    intro u _
    have h := W.lrSurface_hasDerivAt_a t 0 u
    refine h.congr_deriv ?_
    dsimp only [A]
    simp only [sub_zero, RevKernel.applySemi_zero]
    ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv0
    (hcont_A.neg.intervalIntegrable (t / 2) t)
  have hFt0 : W.lrSurface t t 0 = 0 := by
    unfold lrSurface
    simp only [sub_self, RevKernel.heatKernel_zero, RevKernel.applySemi_zero, Matrix.one_apply]
    rw [Finset.sum_eq_single 1]
    · simp only [↓reduceIte, one_mul]
      have hval : W.rightKernel.applySemi t ell 1 = ent (fun x => W.rightKernel.heatKernel t 1 x) := by
        unfold RevKernel.applySemi ent ell
        simp only [Matrix.mulVec, dotProduct, mul_neg, Finset.sum_neg_distrib]
      rw [hval]; ring
    · intro x _ hx1; simp [Ne.symm hx1]
    · intro hm; exact absurd (Finset.mem_univ 1) hm
  have htail : ∫ s in (t / 2)..t, A s = W.lrSurface t (t / 2) 0 := by
    rw [intervalIntegral.integral_neg] at hftc
    rw [hFt0] at hftc
    linarith
  have hV_eq : varentropy (fun x => W.rightKernel.heatKernel t 1 x) =
      (∫ s in (0 : ℝ)..(t / 2), A s) + (∫ s in (t / 2)..t, A s) := by
    rw [varentropy_eq_integral_dirichlet W.rightKernel 1 t]
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hcont_A.intervalIntegrable 0 (t / 2)) (hcont_A.intervalIntegrable (t / 2) t)).symm
  linarith

end CayleyWalk

end SupermodularSurface

/-! ## 3. Exact Left–Right Duhamel Commutator & Middle-Insertion `χ²` Bound -/

section DuhamelAndMiddleInsertion

variable {Γ : Type*} [Group Γ] [Fintype Γ] [DecidableEq Γ]

namespace CayleyWalk

set_option backward.isDefEq.respectTransparency false in
/-- **Exact Left–Right Duhamel Commutator Representation (`inversion_defect_duhamel`)**:
For EVERY finite group `Γ`, symmetric step law `W`, `s : ℝ`, `f : Γ → ℝ`, and `x : Γ`:
`(P_s^R f)(x) - (P_s^L f)(x) = ∫_0^s (P_u^R P_{s-u}^L ((L_R - L_L) f))(x) du`. -/
theorem inversion_defect_duhamel (W : CayleyWalk Γ) (s : ℝ) (f : Γ → ℝ) (x : Γ) :
    W.rightKernel.applySemi s f x - W.leftKernel.applySemi s f x =
      ∫ u in (0 : ℝ)..s,
        W.rightKernel.applySemi u
          (W.leftKernel.applySemi (s - u)
            (fun z => genApply W.rightKernel.P f z - genApply W.leftKernel.P f z)) x := by
  let φ : ℝ → ℝ := fun u => W.rightKernel.applySemi u (W.leftKernel.applySemi (s - u) f) x
  let dφ : ℝ → ℝ := fun u =>
    W.rightKernel.applySemi u
      (W.leftKernel.applySemi (s - u)
        (fun z => genApply W.rightKernel.P f z - genApply W.leftKernel.P f z)) x
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) s, HasDerivAt φ (dφ u) u := by
    intro u _
    have hφ_eq : φ = fun r => ∑ y, W.rightKernel.heatKernel r x y *
        W.leftKernel.applySemi (s - r) f y := by
      funext r; unfold φ RevKernel.applySemi; simp [Matrix.mulVec, dotProduct]
    rw [hφ_eq]
    have hterm : ∀ y, HasDerivAt
        (fun r => W.rightKernel.heatKernel r x y * W.leftKernel.applySemi (s - r) f y)
        ((W.rightKernel.heatKernel u * W.rightKernel.gen) x y * W.leftKernel.applySemi (s - u) f y +
         W.rightKernel.heatKernel u x y * (-(W.leftKernel.gen *ᵥ W.leftKernel.applySemi (s - u) f) y)) u := by
      intro y
      have hd1 := W.rightKernel.heatKernel_hasDerivAt_right u x y
      have hd2 : HasDerivAt (fun r => W.leftKernel.applySemi (s - r) f y)
          (-(W.leftKernel.gen *ᵥ W.leftKernel.applySemi (s - u) f) y) u := by
        have hcomp := (W.leftKernel.applySemi_hasDerivAt (s - u) f y).comp u
          ((hasDerivAt_const u s).sub (hasDerivAt_id' u))
        refine hcomp.congr_deriv ?_; ring
      exact hd1.mul hd2
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun y _ => hterm y
    refine hsum.congr_deriv ?_
    rw [Finset.sum_add_distrib]
    -- First sum: (P_u^R * L_R * P_{s-u}^L f)(x) = (P_u^R * P_{s-u}^L * L_R f)(x)
    -- Second sum: -(P_u^R * L_L * P_{s-u}^L f)(x) = -(P_u^R * P_{s-u}^L * L_L f)(x)
    have hL_comm_R : W.rightKernel.gen * W.leftKernel.heatKernel (s - u) =
        W.leftKernel.heatKernel (s - u) * W.rightKernel.gen := by
      open scoped Matrix.Norms.Operator in
      unfold RevKernel.heatKernel
      have hcomm : Commute W.rightKernel.gen W.leftKernel.gen := by
        show W.rightKernel.gen * W.leftKernel.gen = W.leftKernel.gen * W.rightKernel.gen
        simp only [RevKernel.gen, mul_sub, sub_mul, mul_one, one_mul, W.right_left_P_comm]
        abel
      exact (hcomm.smul_right (s - u)).exp_right
    have hsum1 : ∑ y, (W.rightKernel.heatKernel u * W.rightKernel.gen) x y *
        W.leftKernel.applySemi (s - u) f y =
        W.rightKernel.applySemi u (W.leftKernel.applySemi (s - u) (genApply W.rightKernel.P f)) x := by
      have hg : genApply W.rightKernel.P f = W.rightKernel.gen *ᵥ f :=
        funext fun z => genApply_eq_mulVec W.rightKernel f z
      rw [hg]
      unfold RevKernel.applySemi
      change ((W.rightKernel.heatKernel u * W.rightKernel.gen) *ᵥ (W.leftKernel.heatKernel (s - u) *ᵥ f)) x =
        (W.rightKernel.heatKernel u *ᵥ (W.leftKernel.heatKernel (s - u) *ᵥ (W.rightKernel.gen *ᵥ f))) x
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        Matrix.mul_assoc, hL_comm_R, ← Matrix.mul_assoc]
    have hsum2 : ∑ y, W.rightKernel.heatKernel u x y *
        (-(W.leftKernel.gen *ᵥ W.leftKernel.applySemi (s - u) f) y) =
        -(W.rightKernel.applySemi u (W.leftKernel.applySemi (s - u) (genApply W.leftKernel.P f)) x) := by
      have hg : genApply W.leftKernel.P f = W.leftKernel.gen *ᵥ f :=
        funext fun z => genApply_eq_mulVec W.leftKernel f z
      rw [hg]
      have hcommL : W.leftKernel.gen * W.leftKernel.heatKernel (s - u) =
          W.leftKernel.heatKernel (s - u) * W.leftKernel.gen :=
        W.leftKernel.heatKernel_comm_gen (s - u)
      unfold RevKernel.applySemi
      simp only [mul_neg, Finset.sum_neg_distrib]
      congr 1
      change (W.rightKernel.heatKernel u *ᵥ (W.leftKernel.gen *ᵥ (W.leftKernel.heatKernel (s - u) *ᵥ f))) x =
        (W.rightKernel.heatKernel u *ᵥ (W.leftKernel.heatKernel (s - u) *ᵥ (W.leftKernel.gen *ᵥ f))) x
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        Matrix.mul_assoc, hcommL, ← Matrix.mul_assoc]
    rw [hsum1, hsum2]
    dsimp only [dφ]
    unfold RevKernel.applySemi
    simp only [Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib]
    ring
  have hcont : Continuous dφ := by
    have hsum_c : ∀ (S : Finset Γ) (ψ : Γ → ℝ → ℝ),
        (∀ a ∈ S, Continuous (ψ a)) → Continuous (fun r => ∑ a ∈ S, ψ a r) := by
      intro S ψ hψ; classical
      induction S using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert a S ha ih =>
        have hf : (fun r => ∑ b ∈ insert a S, ψ b r) = fun r => ψ a r + ∑ b ∈ S, ψ b r := by
          funext r; exact Finset.sum_insert ha
        rw [hf]
        exact (hψ a (Finset.mem_insert_self a S)).add (ih fun b hb => hψ b (Finset.mem_insert_of_mem hb))
    unfold dφ RevKernel.applySemi
    simp only [Matrix.mulVec, dotProduct]
    refine hsum_c Finset.univ _ fun y _ => (W.rightKernel.heatKernel_continuous x y).mul ?_
    refine hsum_c Finset.univ _ fun z _ =>
      ((W.leftKernel.heatKernel_continuous y z).comp (continuous_const.sub continuous_id)).mul continuous_const
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 s)
  have hφs : φ s = W.rightKernel.applySemi s f x := by simp [φ, RevKernel.applySemi_zero]
  have hφ0 : φ 0 = W.leftKernel.applySemi s f x := by simp [φ, RevKernel.applySemi_zero]
  rw [hftc, hφs, hφ0]

/-- **Inversion-Defect `L²` Bound via Odd Local Entropy Production
(`inversion_defect_l2_le_odd_entropy_prod`)**:
For EVERY finite group `Γ`, symmetric step law `W`, `0 ≤ s ≤ t`, and `f : Γ → ℝ`:
`E_{p_{t-s}}[((P_s^R f - P_s^L f) / 2)²] ≤ (s / 2)² * E_{p_t}[((L_R - L_L) f)²]`.
In particular for `f = ℓ_t = -log p_t`, `‖δ̃_s‖_{L²(p_{t-s})} ≤ (s/2) ‖(L_R - L_L) ℓ_t‖_{L²(p_t)}`. -/
theorem inversion_defect_l2_le_odd_entropy_prod (W : CayleyWalk Γ) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (f : Γ → ℝ) :
    let η : Γ → ℝ := fun z => genApply W.rightKernel.P f z - genApply W.leftKernel.P f z
    ∑ x, W.rightKernel.heatKernel (t - s) 1 x *
        ((W.rightKernel.applySemi s f x - W.leftKernel.applySemi s f x) / 2) ^ 2 ≤
      (s / 2) ^ 2 * ∑ z, W.rightKernel.heatKernel t 1 z * (η z) ^ 2 := by
  intro η
  let K_u : ℝ → Γ → ℝ := fun u x =>
    W.rightKernel.applySemi u (W.leftKernel.applySemi (s - u) η) x
  have hcont_K : ∀ x : Γ, Continuous (fun u => K_u u x) := by
    intro x
    have hsum_c : ∀ (S : Finset Γ) (ψ : Γ → ℝ → ℝ),
        (∀ a ∈ S, Continuous (ψ a)) → Continuous (fun r => ∑ a ∈ S, ψ a r) := by
      intro S ψ hψ; classical
      induction S using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert a S ha ih =>
        have hf : (fun r => ∑ b ∈ insert a S, ψ b r) = fun r => ψ a r + ∑ b ∈ S, ψ b r := by
          funext r; exact Finset.sum_insert ha
        rw [hf]
        exact (hψ a (Finset.mem_insert_self a S)).add (ih fun b hb => hψ b (Finset.mem_insert_of_mem hb))
    unfold K_u RevKernel.applySemi
    simp only [Matrix.mulVec, dotProduct]
    refine hsum_c Finset.univ _ fun y _ => (W.rightKernel.heatKernel_continuous x y).mul ?_
    refine hsum_c Finset.univ _ fun z _ =>
      ((W.leftKernel.heatKernel_continuous y z).comp (continuous_const.sub continuous_id)).mul continuous_const
  -- Pointwise Cauchy–Schwarz in u ∈ [0, s]: (∫_0^s K_u u x du)² ≤ s * ∫_0^s (K_u u x)² du
  have hcs_u : ∀ x : Γ, (∫ u in (0 : ℝ)..s, K_u u x) ^ 2 ≤ s * ∫ u in (0 : ℝ)..s, (K_u u x) ^ 2 := by
    intro x
    rcases eq_or_lt_of_le hs with rfl | hs_pos
    · simp
    · set m : ℝ := (∫ u in (0 : ℝ)..s, K_u u x) / s
      have hnn : 0 ≤ ∫ u in (0 : ℝ)..s, (K_u u x - m) ^ 2 :=
        intervalIntegral.integral_nonneg hs fun u _ => sq_nonneg _
      have hexp : ∫ u in (0 : ℝ)..s, (K_u u x - m) ^ 2 =
          (∫ u in (0 : ℝ)..s, (K_u u x) ^ 2) - 2 * m * (∫ u in (0 : ℝ)..s, K_u u x) + m ^ 2 * s := by
        have h1 : (fun u => (K_u u x - m) ^ 2) =
            fun u => ((K_u u x) ^ 2 - (2 * m) * K_u u x) + m ^ 2 := by funext u; ring
        rw [h1]
        have hi1 : IntervalIntegrable (fun u => (K_u u x) ^ 2) MeasureTheory.volume 0 s :=
          ((hcont_K x).pow 2).intervalIntegrable 0 s
        have hi2 : IntervalIntegrable (fun u => (2 * m) * K_u u x) MeasureTheory.volume 0 s :=
          ((hcont_K x).const_mul (2 * m)).intervalIntegrable 0 s
        have hi3 : IntervalIntegrable (fun _ => m ^ 2) MeasureTheory.volume 0 s :=
          continuous_const.intervalIntegrable (μ := MeasureTheory.volume) 0 s
        rw [intervalIntegral.integral_add (f := fun u => (K_u u x) ^ 2 - (2 * m) * K_u u x)
              (g := fun _ => m ^ 2) (hi1.sub hi2) hi3,
            intervalIntegral.integral_sub (f := fun u => (K_u u x) ^ 2)
              (g := fun u => (2 * m) * K_u u x) hi1 hi2,
            intervalIntegral.integral_const_mul (2 * m) (fun u => K_u u x),
            intervalIntegral.integral_const, sub_zero, smul_eq_mul]
        ring
      rw [hexp] at hnn
      have hms : m * s = ∫ u in (0 : ℝ)..s, K_u u x := div_mul_cancel₀ _ hs_pos.ne'
      have hmul := mul_nonneg hs hnn
      have hrew : s * ((∫ u in (0 : ℝ)..s, (K_u u x) ^ 2) - 2 * m * (∫ u in (0 : ℝ)..s, K_u u x) + m ^ 2 * s) =
          s * (∫ u in (0 : ℝ)..s, (K_u u x) ^ 2) - (∫ u in (0 : ℝ)..s, K_u u x) ^ 2 := by
        calc s * ((∫ u in (0 : ℝ)..s, (K_u u x) ^ 2) - 2 * m * (∫ u in (0 : ℝ)..s, K_u u x) + m ^ 2 * s)
            = s * (∫ u in (0 : ℝ)..s, (K_u u x) ^ 2) - 2 * (m * s) * (∫ u in (0 : ℝ)..s, K_u u x) + (m * s) ^ 2 := by ring
          _ = s * (∫ u in (0 : ℝ)..s, (K_u u x) ^ 2) - (∫ u in (0 : ℝ)..s, K_u u x) ^ 2 := by rw [hms]; ring
      linarith
  -- For each u ∈ [0, s], Jensen + Chapman-Kolmogorov gives ∑_x p_{t-s}(x) (K_u u x)² ≤ ∑_z p_t(z) η(z)²!
  have hjensen_u : ∀ u ∈ Set.Icc (0 : ℝ) s,
      ∑ x, W.rightKernel.heatKernel (t - s) 1 x * (K_u u x) ^ 2 ≤
        ∑ z, W.rightKernel.heatKernel t 1 z * (η z) ^ 2 := by
    intro u hu
    have hpt : ∀ x, (K_u u x) ^ 2 ≤
        W.rightKernel.applySemi u (W.leftKernel.applySemi (s - u) (fun z => (η z) ^ 2)) x := by
      intro x
      -- Apply Jensen twice (first to P_u^R, then to P_{s-u}^L)
      have hsq1 : (W.rightKernel.applySemi u (W.leftKernel.applySemi (s - u) η) x) ^ 2 ≤
          W.rightKernel.applySemi u (fun y => (W.leftKernel.applySemi (s - u) η y) ^ 2) x := by
        unfold RevKernel.applySemi
        simp only [Matrix.mulVec, dotProduct]
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset Γ)
          (fun y => Real.sqrt (W.rightKernel.heatKernel u x y))
          (fun y => Real.sqrt (W.rightKernel.heatKernel u x y) * (W.leftKernel.heatKernel (s - u) *ᵥ η) y)
        have hl : ∑ y, Real.sqrt (W.rightKernel.heatKernel u x y) *
            (Real.sqrt (W.rightKernel.heatKernel u x y) * (W.leftKernel.heatKernel (s - u) *ᵥ η) y) =
            ∑ y, W.rightKernel.heatKernel u x y * (W.leftKernel.heatKernel (s - u) *ᵥ η) y :=
          Finset.sum_congr rfl fun y _ => by
            rw [← mul_assoc, Real.mul_self_sqrt (W.rightKernel.heatKernel_nonneg hu.1 x y)]
        have hr1 : ∑ y, (Real.sqrt (W.rightKernel.heatKernel u x y)) ^ 2 = 1 := by
          calc ∑ y, (Real.sqrt (W.rightKernel.heatKernel u x y)) ^ 2
              = ∑ y, W.rightKernel.heatKernel u x y :=
                Finset.sum_congr rfl fun y _ => Real.sq_sqrt (W.rightKernel.heatKernel_nonneg hu.1 x y)
            _ = 1 := W.rightKernel.heatKernel_row_sum u x
        have hr2 : ∑ y, (Real.sqrt (W.rightKernel.heatKernel u x y) * (W.leftKernel.heatKernel (s - u) *ᵥ η) y) ^ 2 =
            ∑ y, W.rightKernel.heatKernel u x y * ((W.leftKernel.heatKernel (s - u) *ᵥ η) y) ^ 2 :=
          Finset.sum_congr rfl fun y _ => by
            rw [mul_pow, Real.sq_sqrt (W.rightKernel.heatKernel_nonneg hu.1 x y)]
        rw [hl, hr1, hr2, one_mul] at hcs
        exact hcs
      have hsq2 : ∀ y, (W.leftKernel.applySemi (s - u) η y) ^ 2 ≤
          W.leftKernel.applySemi (s - u) (fun z => (η z) ^ 2) y := by
        intro y
        unfold RevKernel.applySemi
        simp only [Matrix.mulVec, dotProduct]
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset Γ)
          (fun z => Real.sqrt (W.leftKernel.heatKernel (s - u) y z))
          (fun z => Real.sqrt (W.leftKernel.heatKernel (s - u) y z) * η z)
        have hl : ∑ z, Real.sqrt (W.leftKernel.heatKernel (s - u) y z) *
            (Real.sqrt (W.leftKernel.heatKernel (s - u) y z) * η z) =
            ∑ z, W.leftKernel.heatKernel (s - u) y z * η z :=
          Finset.sum_congr rfl fun z _ => by
            rw [← mul_assoc, Real.mul_self_sqrt (W.leftKernel.heatKernel_nonneg (by linarith [hu.2]) y z)]
        have hr1 : ∑ z, (Real.sqrt (W.leftKernel.heatKernel (s - u) y z)) ^ 2 = 1 := by
          calc ∑ z, (Real.sqrt (W.leftKernel.heatKernel (s - u) y z)) ^ 2
              = ∑ z, W.leftKernel.heatKernel (s - u) y z :=
                Finset.sum_congr rfl fun z _ =>
                  Real.sq_sqrt (W.leftKernel.heatKernel_nonneg (by linarith [hu.2]) y z)
            _ = 1 := W.leftKernel.heatKernel_row_sum (s - u) y
        have hr2 : ∑ z, (Real.sqrt (W.leftKernel.heatKernel (s - u) y z) * η z) ^ 2 =
            ∑ z, W.leftKernel.heatKernel (s - u) y z * (η z) ^ 2 :=
          Finset.sum_congr rfl fun z _ => by
            rw [mul_pow, Real.sq_sqrt (W.leftKernel.heatKernel_nonneg (by linarith [hu.2]) y z)]
        rw [hl, hr1, hr2, one_mul] at hcs
        exact hcs
      refine hsq1.trans ?_
      unfold RevKernel.applySemi
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.sum_le_sum fun y _ =>
        mul_le_mul_of_nonneg_left (hsq2 y) (W.rightKernel.heatKernel_nonneg hu.1 x y)
    calc ∑ x, W.rightKernel.heatKernel (t - s) 1 x * (K_u u x) ^ 2
        ≤ ∑ x, W.rightKernel.heatKernel (t - s) 1 x *
            W.rightKernel.applySemi u (W.leftKernel.applySemi (s - u) (fun z => (η z) ^ 2)) x :=
          Finset.sum_le_sum fun x _ =>
            mul_le_mul_of_nonneg_left (hpt x) (W.rightKernel.heatKernel_nonneg (by linarith) 1 x)
      _ = ∑ z, W.rightKernel.heatKernel t 1 z * (η z) ^ 2 := by
          -- Step 1: fold p_{t-s} * P_u^R = p_{t-s+u}
          have hstep1 : ∑ x, W.rightKernel.heatKernel (t - s) 1 x *
              W.rightKernel.applySemi u (W.leftKernel.applySemi (s - u) (fun z => (η z) ^ 2)) x =
              ∑ y, W.rightKernel.heatKernel (t - s + u) 1 y *
                W.leftKernel.applySemi (s - u) (fun z => (η z) ^ 2) y := by
            let gsq : Γ → ℝ := W.leftKernel.applySemi (s - u) (fun z => (η z) ^ 2)
            change ∑ x, W.rightKernel.heatKernel (t - s) 1 x * (W.rightKernel.heatKernel u *ᵥ gsq) x =
              ∑ y, W.rightKernel.heatKernel (t - s + u) 1 y * gsq y
            simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y _ => ?_
            have hck := congr_fun (congr_fun (W.rightKernel.heatKernel_add (t - s) u) 1) y
            rw [Matrix.mul_apply] at hck
            calc ∑ x, W.rightKernel.heatKernel (t - s) 1 x * (W.rightKernel.heatKernel u x y * gsq y)
                = (∑ x, W.rightKernel.heatKernel (t - s) 1 x * W.rightKernel.heatKernel u x y) * gsq y := by
                  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ => by ring
              _ = W.rightKernel.heatKernel (t - s + u) 1 y * gsq y := by rw [← hck]
          -- Step 2: fold p_{t-s+u} * P_{s-u}^L = p_t
          rw [hstep1]
          unfold RevKernel.applySemi
          simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z _ => ?_
          have hL1 : ∀ y, W.rightKernel.heatKernel (t - s + u) 1 y =
              W.leftKernel.heatKernel (t - s + u) 1 y := fun y =>
            (W.leftHeat_one_eq_rightHeat_one (t - s + u) y).symm
          have hL2 : W.rightKernel.heatKernel t 1 z = W.leftKernel.heatKernel t 1 z :=
            (W.leftHeat_one_eq_rightHeat_one t z).symm
          calc ∑ y, W.rightKernel.heatKernel (t - s + u) 1 y *
                  (W.leftKernel.heatKernel (s - u) y z * (η z) ^ 2)
              = (∑ y, W.leftKernel.heatKernel (t - s + u) 1 y * W.leftKernel.heatKernel (s - u) y z) *
                  (η z) ^ 2 := by
                rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun y _ => by rw [hL1 y]; ring
            _ = W.leftKernel.heatKernel ((t - s + u) + (s - u)) 1 z * (η z) ^ 2 := by
                have hck := congr_fun (congr_fun (W.leftKernel.heatKernel_add (t - s + u) (s - u)) 1) z
                rw [Matrix.mul_apply] at hck; rw [← hck]
            _ = W.rightKernel.heatKernel t 1 z * (η z) ^ 2 := by
                have htime : (t - s + u) + (s - u) = t := by ring
                rw [htime, ← hL2]
  -- Combine Duhamel + hcs_u + swap finite sum and integral + hjensen_u!
  have h1 : ∑ x, W.rightKernel.heatKernel (t - s) 1 x *
        ((W.rightKernel.applySemi s f x - W.leftKernel.applySemi s f x) / 2) ^ 2 ≤
      (s / 4) * ∫ u in (0 : ℝ)..s, ∑ x, W.rightKernel.heatKernel (t - s) 1 x * (K_u u x) ^ 2 := by
    have hpt_le : ∀ x, W.rightKernel.heatKernel (t - s) 1 x *
        ((W.rightKernel.applySemi s f x - W.leftKernel.applySemi s f x) / 2) ^ 2 ≤
        (s / 4) * ∫ u in (0 : ℝ)..s, W.rightKernel.heatKernel (t - s) 1 x * (K_u u x) ^ 2 := by
      intro x
      rw [W.inversion_defect_duhamel s f x]
      have hrew : ((∫ u in (0 : ℝ)..s, K_u u x) / 2) ^ 2 = (1 / 4 : ℝ) * (∫ u in (0 : ℝ)..s, K_u u x) ^ 2 := by ring
      rw [hrew, intervalIntegral.integral_const_mul (W.rightKernel.heatKernel (t - s) 1 x)]
      have hts : 0 ≤ t - s := by linarith
      have hnn : 0 ≤ W.rightKernel.heatKernel (t - s) 1 x := W.rightKernel.heatKernel_nonneg hts 1 x
      have hcs := hcs_u x
      nlinarith
    have hcont_fin : ∀ (S : Finset Γ) (ψ : Γ → ℝ → ℝ),
        (∀ a ∈ S, Continuous (ψ a)) → Continuous (fun u => ∑ a ∈ S, ψ a u) := by
      intro S ψ hψ; classical
      induction S using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert a S ha ih =>
        have hf : (fun u => ∑ b ∈ insert a S, ψ b u) = fun u => ψ a u + ∑ b ∈ S, ψ b u := by
          funext u; exact Finset.sum_insert ha
        rw [hf]
        exact (hψ a (Finset.mem_insert_self a S)).add (ih fun b hb => hψ b (Finset.mem_insert_of_mem hb))
    have hint_sum : ∀ (S : Finset Γ) (ψ : Γ → ℝ → ℝ),
        (∀ a ∈ S, Continuous (ψ a)) →
        ∑ a ∈ S, ∫ u in (0 : ℝ)..s, ψ a u = ∫ u in (0 : ℝ)..s, ∑ a ∈ S, ψ a u := by
      intro S ψ hψ; classical
      induction S using Finset.induction_on with
      | empty => simp
      | insert a S ha ih =>
        have hcontS : Continuous (fun u => ∑ b ∈ S, ψ b u) :=
          hcont_fin S ψ fun b hb => hψ b (Finset.mem_insert_of_mem hb)
        have hf : (fun u => ∑ b ∈ insert a S, ψ b u) = fun u => ψ a u + ∑ b ∈ S, ψ b u := by
          funext u; exact Finset.sum_insert ha
        rw [Finset.sum_insert ha, hf,
          intervalIntegral.integral_add
            ((hψ a (Finset.mem_insert_self a S)).intervalIntegrable (μ := MeasureTheory.volume) 0 s)
            (hcontS.intervalIntegrable (μ := MeasureTheory.volume) 0 s),
          ih fun b hb => hψ b (Finset.mem_insert_of_mem hb)]
    calc ∑ x, W.rightKernel.heatKernel (t - s) 1 x *
            ((W.rightKernel.applySemi s f x - W.leftKernel.applySemi s f x) / 2) ^ 2
        ≤ ∑ x, (s / 4) * ∫ u in (0 : ℝ)..s, W.rightKernel.heatKernel (t - s) 1 x * (K_u u x) ^ 2 :=
          Finset.sum_le_sum fun x _ => hpt_le x
      _ = (s / 4) * ∑ x, ∫ u in (0 : ℝ)..s, W.rightKernel.heatKernel (t - s) 1 x * (K_u u x) ^ 2 :=
          (Finset.mul_sum _ _ _).symm
      _ = (s / 4) * ∫ u in (0 : ℝ)..s, ∑ x, W.rightKernel.heatKernel (t - s) 1 x * (K_u u x) ^ 2 := by
          congr 1
          exact hint_sum Finset.univ (fun x u => W.rightKernel.heatKernel (t - s) 1 x * (K_u u x) ^ 2)
            fun x _ => continuous_const.mul ((hcont_K x).pow 2)
  have hcont_sum : Continuous (fun u => ∑ x, W.rightKernel.heatKernel (t - s) 1 x * (K_u u x) ^ 2) := by
    have hsum_c : ∀ (S : Finset Γ) (ψ : Γ → ℝ → ℝ),
        (∀ a ∈ S, Continuous (ψ a)) → Continuous (fun r => ∑ a ∈ S, ψ a r) := by
      intro S ψ hψ; classical
      induction S using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert a S ha ih =>
        have hf : (fun r => ∑ b ∈ insert a S, ψ b r) = fun r => ψ a r + ∑ b ∈ S, ψ b r := by
          funext r; exact Finset.sum_insert ha
        rw [hf]
        exact (hψ a (Finset.mem_insert_self a S)).add (ih fun b hb => hψ b (Finset.mem_insert_of_mem hb))
    exact hsum_c Finset.univ _ fun x _ => continuous_const.mul ((hcont_K x).pow 2)
  have hint_le : ∫ u in (0 : ℝ)..s, ∑ x, W.rightKernel.heatKernel (t - s) 1 x * (K_u u x) ^ 2 ≤
      s * ∑ z, W.rightKernel.heatKernel t 1 z * (η z) ^ 2 := by
    have hmono := intervalIntegral.integral_mono_on hs
      (hcont_sum.intervalIntegrable (μ := MeasureTheory.volume) 0 s)
      (continuous_const.intervalIntegrable (μ := MeasureTheory.volume) 0 s) hjensen_u
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
    exact hmono
  have hs4 : 0 ≤ s / 4 := by linarith
  have hmul := mul_le_mul_of_nonneg_left hint_le hs4
  have hrew : (s / 4) * (s * ∑ z, W.rightKernel.heatKernel t 1 z * (η z) ^ 2) =
      (s / 2) ^ 2 * ∑ z, W.rightKernel.heatKernel t 1 z * (η z) ^ 2 := by ring
  linarith

/-- Elementary finite `χ²`-divergence data-processing inequality under any Markov matrix `M`. -/
lemma chi2_data_processing {V : Type*} [Fintype V] (M : Matrix V V ℝ)
    (hM_nn : ∀ x y, 0 ≤ M x y) (hM_row : ∀ x, ∑ y, M x y = 1)
    {ν μ : V → ℝ} (hμ_pos : ∀ x, 0 < μ x)
    (hMμ_pos : ∀ y, 0 < ∑ x, μ x * M x y) :
    ∑ y, (∑ x, ν x * M x y) ^ 2 / (∑ x, μ x * M x y) ≤
      ∑ x, (ν x) ^ 2 / μ x := by
  have hpt : ∀ y, (∑ x, ν x * M x y) ^ 2 / (∑ x, μ x * M x y) ≤
      ∑ x, ((ν x) ^ 2 / μ x) * M x y := by
    intro y
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset V)
      (fun x => Real.sqrt (μ x * M x y))
      (fun x => (ν x / Real.sqrt (μ x)) * Real.sqrt (M x y))
    have hl : ∑ x, Real.sqrt (μ x * M x y) * ((ν x / Real.sqrt (μ x)) * Real.sqrt (M x y)) =
        ∑ x, ν x * M x y := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Real.sqrt_mul (hμ_pos x).le]
      have hsqμ : Real.sqrt (μ x) ≠ 0 := (Real.sqrt_pos.mpr (hμ_pos x)).ne'
      have hsqM : Real.sqrt (M x y) * Real.sqrt (M x y) = M x y := Real.mul_self_sqrt (hM_nn x y)
      calc Real.sqrt (μ x) * Real.sqrt (M x y) * (ν x / Real.sqrt (μ x) * Real.sqrt (M x y))
          = (Real.sqrt (μ x) / Real.sqrt (μ x)) * ν x * (Real.sqrt (M x y) * Real.sqrt (M x y)) := by ring
        _ = ν x * M x y := by rw [div_self hsqμ, one_mul, hsqM]
    have hr1 : ∑ x, (Real.sqrt (μ x * M x y)) ^ 2 = ∑ x, μ x * M x y :=
      Finset.sum_congr rfl fun x _ => Real.sq_sqrt (mul_nonneg (hμ_pos x).le (hM_nn x y))
    have hr2 : ∑ x, ((ν x / Real.sqrt (μ x)) * Real.sqrt (M x y)) ^ 2 =
        ∑ x, ((ν x) ^ 2 / μ x) * M x y :=
      Finset.sum_congr rfl fun x _ => by
        rw [mul_pow, div_pow, Real.sq_sqrt (hμ_pos x).le, Real.sq_sqrt (hM_nn x y)]
    rw [hl, hr1, hr2] at hcs
    exact (div_le_iff₀ (hMμ_pos y)).mpr (by linarith)
  calc ∑ y, (∑ x, ν x * M x y) ^ 2 / (∑ x, μ x * M x y)
      ≤ ∑ y, ∑ x, ((ν x) ^ 2 / μ x) * M x y := Finset.sum_le_sum fun y _ => hpt y
    _ = ∑ x, ((ν x) ^ 2 / μ x) * ∑ y, M x y := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
    _ = ∑ x, (ν x) ^ 2 / μ x := by simp [hM_row]

/-- **Universal Middle-Insertion `χ²` Bound (`middle_insertion_chi2_bound`)**:
For EVERY finite group `Γ`, symmetric step law `W`, `t > 0`, `a ∈ [0, t]`, and generator `g ∈ Γ`
with `W.μ g > 0`: letting `q(z) = (p_{t-a} * δ_g * p_a)(z) = ∑ x, p_{t-a}(x) p_a((x g)⁻¹ z)`
be the distribution obtained by inserting a single jump `g` at time `t - a`, if `p_t > 0`
(and `p_{t-a} > 0` when `a ≤ t/2`, `p_a > 0` when `t/2 ≤ a`), then:
`∑ z, q(z)² / p_t(z) ≤ (1 / W.μ g) * (1 + 2 / t)`! -/
theorem middle_insertion_chi2_bound (W : CayleyWalk Γ) {t a : ℝ} (ht : 0 < t)
    (ha0 : 0 ≤ a) (hat : a ≤ t) {g : Γ} (hg : 0 < W.μ g)
    (hpos_t : ∀ z, 0 < W.rightKernel.heatKernel t 1 z)
    (hpos_left : a ≤ t / 2 → ∀ z, 0 < W.rightKernel.heatKernel (t - a) 1 z)
    (hpos_right : t / 2 ≤ a → ∀ z, 0 < W.rightKernel.heatKernel a 1 z) :
    let q : Γ → ℝ := fun z =>
      ∑ x, W.rightKernel.heatKernel (t - a) 1 x * W.rightKernel.heatKernel a (x * g) z
    ∑ z, (q z) ^ 2 / W.rightKernel.heatKernel t 1 z ≤ (1 / W.μ g) * (1 + 2 / t) := by
  intro q
  rcases le_total a (t / 2) with hle | hge
  · -- Case `a ≤ t / 2`: `t - a ≥ t / 2 > 0`.
    -- Rewrite q(z) = ∑ y, ν(y) * P_a^R(y, z) where ν(y) = P_{t-a}^R(g⁻¹, y) = P_{t-a}^R(1, y g⁻¹)!
    -- Wait: x * g = y ⇔ x = y * g⁻¹. So q(z) = ∑ y, P_{t-a}^R(1, y g⁻¹) P_a^R(y, z) = ∑ y, P_{t-a}^R(g, y) P_a^R(y, z)?
    -- Wait: P_{t-a}^R(1, y g⁻¹) = P_{t-a}^R(g, y) ONLY if right-invariant; actually left-invariance gives:
    -- P_{t-a}^R(1, y g⁻¹) = P_{t-a}^L(g⁻¹, y) = P_{t-a}^R(g, y⁻¹)!
    -- Even better: substitute y = x * g directly so ν(y) = P_{t-a}^L(g, y) and μ(y) = P_{t-a}^L(1, y)!
    -- Check: P_{t-a}^R(1, y * g⁻¹) = P_{t-a}^L(1, y * g⁻¹) = P_{t-a}^L(g, y) (right-invariance of P^L!!)!
    have hta_pos : 0 < t - a := by linarith
    let ν : Γ → ℝ := fun y => W.leftKernel.heatKernel (t - a) g y
    let μ : Γ → ℝ := fun y => W.leftKernel.heatKernel (t - a) 1 y
    have hμ_eq : ∀ y, μ y = W.rightKernel.heatKernel (t - a) 1 y := fun y =>
      W.leftHeat_one_eq_rightHeat_one (t - a) y
    have hν_eq : ∀ x, ν (x * g) = W.rightKernel.heatKernel (t - a) 1 x := by
      intro x
      dsimp only [ν]
      -- Use P_L(1, x) = P_L(g, x * g) via right-invariance of P_L!
      have hL_right : ∀ k : ℕ, ∀ u v : Γ, (W.leftKernel.P ^ k) (u * g) (v * g) = (W.leftKernel.P ^ k) u v := by
        intro k
        induction k with
        | zero =>
          intro u v; simp only [pow_zero, Matrix.one_apply, mul_right_cancel_iff]
        | succ k ih =>
          intro u v; simp only [pow_succ, Matrix.mul_apply]
          let e : Γ ≃ Γ := Equiv.mulRight g
          rw [← Fintype.sum_equiv e
            (fun w => (W.leftKernel.P ^ k) (u * g) (w * g) * W.leftKernel.P (w * g) (v * g))
            (fun w => (W.leftKernel.P ^ k) (u * g) w * W.leftKernel.P w (v * g)) (fun _ => rfl)]
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [ih u w]
          congr 1
          change W.μ ((v * g) * (w * g)⁻¹) = W.μ (v * w⁻¹)
          congr 1; group
      have hH_right : W.leftKernel.heatKernel (t - a) (1 * g) (x * g) = W.leftKernel.heatKernel (t - a) 1 x := by
        have h1 := W.leftKernel.heatKernel_poisson_hasSum (t - a) (1 * g) (x * g)
        have h2 := W.leftKernel.heatKernel_poisson_hasSum (t - a) 1 x
        exact (h1.congr_fun fun k => by rw [hL_right k 1 x]).unique h2
      rw [one_mul] at hH_right
      rw [hH_right, W.leftHeat_one_eq_rightHeat_one (t - a) x]
    have hq_eq : ∀ z, q z = ∑ y, ν y * W.rightKernel.heatKernel a y z := by
      intro z
      dsimp only [q]
      let e : Γ ≃ Γ := Equiv.mulRight g
      rw [← Fintype.sum_equiv e
        (fun x => ν (x * g) * W.rightKernel.heatKernel a (x * g) z)
        (fun y => ν y * W.rightKernel.heatKernel a y z) (fun _ => rfl)]
      refine Finset.sum_congr rfl fun x _ => by rw [hν_eq x]
    have hpt_eq : ∀ z, W.rightKernel.heatKernel t 1 z = ∑ y, μ y * W.rightKernel.heatKernel a y z := by
      intro z
      have hadd := congr_fun (congr_fun (W.rightKernel.heatKernel_add (t - a) a) 1) z
      rw [sub_add_cancel, Matrix.mul_apply] at hadd
      rw [hadd]
      exact Finset.sum_congr rfl fun y _ => by rw [hμ_eq y]
    have hdp := chi2_data_processing (W.rightKernel.heatKernel a)
      (fun x y => W.rightKernel.heatKernel_nonneg ha0 x y)
      (fun x => W.rightKernel.heatKernel_row_sum a x)
      (ν := ν) (μ := μ)
      (fun y => by rw [hμ_eq y]; exact hpos_left hle y)
      (fun z => by rw [← hpt_eq z]; exact hpos_t z)
    have hP1g : W.leftKernel.P 1 g = W.μ g := by change W.μ (g * 1⁻¹) = W.μ g; simp
    have hpois := poisson_shift_chi2_bound W.leftKernel hta_pos (x := 1) (y := g)
      (by rw [hP1g]; exact hg) (fun y => by rw [W.leftHeat_one_eq_rightHeat_one (t - a) y]; exact hpos_left hle y)
    rw [hP1g] at hpois
    have hmono : (1 / W.μ g) * (1 + 1 / (t - a)) ≤ (1 / W.μ g) * (1 + 2 / t) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have h1 : 1 / (t - a) ≤ 1 / (t / 2) := one_div_le_one_div_of_le (by linarith) (by linarith)
      have h2 : 1 / (t / 2) = 2 / t := by field_simp [ht.ne']
      linarith
    calc ∑ z, (q z) ^ 2 / W.rightKernel.heatKernel t 1 z
        = ∑ z, (∑ y, ν y * W.rightKernel.heatKernel a y z) ^ 2 /
            (∑ y, μ y * W.rightKernel.heatKernel a y z) :=
          Finset.sum_congr rfl fun z _ => by rw [hq_eq z, hpt_eq z]
      _ ≤ ∑ y, (ν y) ^ 2 / μ y := hdp
      _ ≤ (1 / W.μ g) * (1 + 1 / (t - a)) := hpois
      _ ≤ (1 / W.μ g) * (1 + 2 / t) := hmono
  · -- Case `t / 2 ≤ a`: `a ≥ t / 2 > 0`.
    -- Apply data processing with M = P_{t-a}^L to ν(y) = P_a^R(g, y) vs μ(y) = P_a^R(1, y)!
    have ha_pos : 0 < a := by linarith
    let ν : Γ → ℝ := fun y => W.rightKernel.heatKernel a g y
    let μ : Γ → ℝ := fun y => W.rightKernel.heatKernel a 1 y
    have hq_eq : ∀ z, q z = ∑ y, ν y * W.leftKernel.heatKernel (t - a) y z := by
      intro z
      dsimp only [q]
      -- Substitute y = x⁻¹ * z so P_a^R(x g, z) = P_a^R(g, x⁻¹ z) = ν(x⁻¹ z) (left-invariance of P^R!)
      -- and P_{t-a}^R(1, x) = P_{t-a}^L(1, x) = P_{t-a}^L(x⁻¹ z, z) (right-invariance of P^L!)
      let e : Γ ≃ Γ :=
        { toFun := fun x => x⁻¹ * z
          invFun := fun y => z * y⁻¹
          left_inv := fun x => by group
          right_inv := fun y => by group }
      rw [← Fintype.sum_equiv e
        (fun x => W.rightKernel.heatKernel (t - a) 1 x * W.rightKernel.heatKernel a (x * g) z)
        (fun y => ν y * W.leftKernel.heatKernel (t - a) y z)]
      intro x
      have h1 : W.rightKernel.heatKernel a (x * g) z = ν (x⁻¹ * z) := by
        dsimp only [ν]
        have h := W.rightHeat_mul_left a x g (x⁻¹ * z)
        rw [← mul_assoc, mul_inv_cancel, one_mul] at h
        exact h
      have h2 : W.rightKernel.heatKernel (t - a) 1 x = W.leftKernel.heatKernel (t - a) (x⁻¹ * z) z := by
        -- P_{t-a}^R(1, x) = P_{t-a}^L(1, x) = P_{t-a}^L(x⁻¹ z, z) since z * (x⁻¹ z)⁻¹ = x!
        have hL_eq : W.rightKernel.heatKernel (t - a) 1 x = W.leftKernel.heatKernel (t - a) 1 x :=
          (W.leftHeat_one_eq_rightHeat_one (t - a) x).symm
        rw [hL_eq]
        have hL_right : ∀ k : ℕ, ∀ u v : Γ,
            (W.leftKernel.P ^ k) (u * (x⁻¹ * z)) (v * (x⁻¹ * z)) = (W.leftKernel.P ^ k) u v := by
          intro k; induction k with
          | zero => intro u v; simp only [pow_zero, Matrix.one_apply, mul_right_cancel_iff]
          | succ k ih =>
            intro u v; simp only [pow_succ, Matrix.mul_apply]
            let er : Γ ≃ Γ := Equiv.mulRight (x⁻¹ * z)
            rw [← Fintype.sum_equiv er
              (fun w => (W.leftKernel.P ^ k) (u * (x⁻¹ * z)) (w * (x⁻¹ * z)) *
                W.leftKernel.P (w * (x⁻¹ * z)) (v * (x⁻¹ * z)))
              (fun w => (W.leftKernel.P ^ k) (u * (x⁻¹ * z)) w * W.leftKernel.P w (v * (x⁻¹ * z)))
              (fun _ => rfl)]
            refine Finset.sum_congr rfl fun w _ => ?_
            rw [ih u w]
            congr 1; change W.μ ((v * (x⁻¹ * z)) * (w * (x⁻¹ * z))⁻¹) = W.μ (v * w⁻¹)
            congr 1; group
        have hH : W.leftKernel.heatKernel (t - a) (1 * (x⁻¹ * z)) (x * (x⁻¹ * z)) =
            W.leftKernel.heatKernel (t - a) 1 x := by
          have h1' := W.leftKernel.heatKernel_poisson_hasSum (t - a) (1 * (x⁻¹ * z)) (x * (x⁻¹ * z))
          have h2' := W.leftKernel.heatKernel_poisson_hasSum (t - a) 1 x
          exact (h1'.congr_fun fun k => by rw [hL_right k 1 x]).unique h2'
        have hx1 : 1 * (x⁻¹ * z) = x⁻¹ * z := one_mul _
        have hx2 : x * (x⁻¹ * z) = z := by group
        rw [hx1, hx2] at hH
        exact hH.symm
      dsimp only [e, Equiv.coe_fn_mk]
      rw [h1, h2, mul_comm]
    have hpt_eq : ∀ z, W.rightKernel.heatKernel t 1 z = ∑ y, μ y * W.leftKernel.heatKernel (t - a) y z := by
      intro z
      have hL1 : ∀ y, μ y = W.leftKernel.heatKernel a 1 y := fun y =>
        (W.leftHeat_one_eq_rightHeat_one a y).symm
      have hL2 : W.rightKernel.heatKernel t 1 z = W.leftKernel.heatKernel t 1 z :=
        (W.leftHeat_one_eq_rightHeat_one t z).symm
      have hadd := congr_fun (congr_fun (W.leftKernel.heatKernel_add a (t - a)) 1) z
      rw [add_sub_cancel, Matrix.mul_apply] at hadd
      rw [hL2, hadd]
      exact Finset.sum_congr rfl fun y _ => by rw [hL1 y]
    have hdp := chi2_data_processing (W.leftKernel.heatKernel (t - a))
      (fun x y => W.leftKernel.heatKernel_nonneg (by linarith) x y)
      (fun x => W.leftKernel.heatKernel_row_sum (t - a) x)
      (ν := ν) (μ := μ)
      (hpos_right hge)
      (fun z => by rw [← hpt_eq z]; exact hpos_t z)
    have hP1g : W.rightKernel.P 1 g = W.μ g := by change W.μ (1⁻¹ * g) = W.μ g; simp
    have hpois := poisson_shift_chi2_bound W.rightKernel ha_pos (x := 1) (y := g)
      (by rw [hP1g]; exact hg) (hpos_right hge)
    rw [hP1g] at hpois
    have hmono : (1 / W.μ g) * (1 + 1 / a) ≤ (1 / W.μ g) * (1 + 2 / t) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have h1 : 1 / a ≤ 1 / (t / 2) := one_div_le_one_div_of_le (by linarith) hge
      have h2 : 1 / (t / 2) = 2 / t := by field_simp [ht.ne']
      linarith
    calc ∑ z, (q z) ^ 2 / W.rightKernel.heatKernel t 1 z
        = ∑ z, (∑ y, ν y * W.leftKernel.heatKernel (t - a) y z) ^ 2 /
            (∑ y, μ y * W.leftKernel.heatKernel (t - a) y z) :=
          Finset.sum_congr rfl fun z _ => by rw [hq_eq z, hpt_eq z]
      _ ≤ ∑ y, (ν y) ^ 2 / μ y := hdp
      _ ≤ (1 / W.μ g) * (1 + 1 / a) := hpois
      _ ≤ (1 / W.μ g) * (1 + 2 / t) := hmono

end CayleyWalk

end DuhamelAndMiddleInsertion

/-! ## 4. Exact Weighted Cartesian Product Tensorization of Entropy & Varentropy -/

section ProductTensorization

variable {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]

/-- Weighted Cartesian product of two reversible Markov kernels:
`P_{1□2}((x₁,x₂),(y₁,y₂)) = w₁ P₁(x₁,y₁) 1_{x₂=y₂} + w₂ 1_{x₁=y₁} P₂(x₂,y₂)`. -/
def prodKernel (K₁ : RevKernel V₁) (K₂ : RevKernel V₂) {w₁ w₂ : ℝ}
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw : w₁ + w₂ = 1) : RevKernel (V₁ × V₂) where
  P := Matrix.of fun p q =>
    w₁ * K₁.P p.1 q.1 * (if p.2 = q.2 then (1 : ℝ) else 0) +
    w₂ * (if p.1 = q.1 then (1 : ℝ) else 0) * K₂.P p.2 q.2
  nonneg p q := by
    simp only [Matrix.of_apply]
    refine add_nonneg (mul_nonneg (mul_nonneg hw₁ (K₁.nonneg _ _)) (by split_ifs <;> norm_num))
      (mul_nonneg (mul_nonneg hw₂ (by split_ifs <;> norm_num)) (K₂.nonneg _ _))
  row_sum p := by
    simp only [Matrix.of_apply, Fintype.sum_prod_type, Finset.sum_add_distrib]
    have h1 : ∑ x₁ : V₁, ∑ x₂ : V₂, w₁ * K₁.P p.1 x₁ * (if p.2 = x₂ then (1 : ℝ) else 0) = w₁ := by
      have hinner : ∀ x₁ : V₁, ∑ x₂ : V₂, w₁ * K₁.P p.1 x₁ * (if p.2 = x₂ then (1 : ℝ) else 0) =
          w₁ * K₁.P p.1 x₁ := fun x₁ => by
        rw [Finset.sum_eq_single p.2]
        · simp
        · intro x₂ _ hx; simp [Ne.symm hx]
        · intro hm; exact absurd (Finset.mem_univ p.2) hm
      simp_rw [hinner, ← Finset.mul_sum, K₁.row_sum p.1, mul_one]
    have h2 : ∑ x₁ : V₁, ∑ x₂ : V₂, w₂ * (if p.1 = x₁ then (1 : ℝ) else 0) * K₂.P p.2 x₂ = w₂ := by
      rw [Finset.sum_eq_single p.1]
      · simp only [↓reduceIte, mul_one, ← Finset.mul_sum, K₂.row_sum p.2, mul_one]
      · intro x₁ _ hx; simp [Ne.symm hx]
      · intro hm; exact absurd (Finset.mem_univ p.1) hm
    rw [h1, h2, hw]
  symm p q := by
    simp only [Matrix.of_apply, K₁.symm p.1 q.1, K₂.symm p.2 q.2, eq_comm]

/-- **Exact Heat-Kernel Factorization for Weighted Products (`prodKernel_heatKernel_eq`)**:
`P_t^{1□2}((x₁,x₂),(y₁,y₂)) = P_{w₁ t}^{(1)}(x₁, y₁) * P_{w₂ t}^{(2)}(x₂, y₂)`. -/
theorem prodKernel_heatKernel_eq (K₁ : RevKernel V₁) (K₂ : RevKernel V₂) {w₁ w₂ : ℝ}
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw : w₁ + w₂ = 1) (t : ℝ) (x y : V₁ × V₂) :
    (prodKernel K₁ K₂ hw₁ hw₂ hw).heatKernel t x y =
      K₁.heatKernel (w₁ * t) x.1 y.1 * K₂.heatKernel (w₂ * t) x.2 y.2 := by
  -- Lift K₁.gen ⊗ I and I ⊗ K₂.gen as commuting matrices on V₁ × V₂!
  let L₁ : Matrix (V₁ × V₂) (V₁ × V₂) ℝ :=
    Matrix.of fun p q => K₁.gen p.1 q.1 * (if p.2 = q.2 then (1 : ℝ) else 0)
  let L₂ : Matrix (V₁ × V₂) (V₁ × V₂) ℝ :=
    Matrix.of fun p q => (if p.1 = q.1 then (1 : ℝ) else 0) * K₂.gen p.2 q.2
  have hgen : t • (prodKernel K₁ K₂ hw₁ hw₂ hw).gen = (w₁ * t) • L₁ + (w₂ * t) • L₂ := by
    ext p q
    simp only [RevKernel.gen, prodKernel, L₁, L₂, Matrix.smul_apply, Matrix.sub_apply,
      Matrix.add_apply, Matrix.of_apply, Matrix.one_apply, smul_eq_mul]
    have hprod_eq : (if p = q then (1 : ℝ) else 0) =
        (if p.1 = q.1 then (1 : ℝ) else 0) * (if p.2 = q.2 then (1 : ℝ) else 0) := by
      rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩
      by_cases h1 : p1 = q1 <;> by_cases h2 : p2 = q2 <;> simp [h1, h2]
    rw [hprod_eq]
    calc t * (w₁ * K₁.P p.1 q.1 * (if p.2 = q.2 then 1 else 0) +
              w₂ * (if p.1 = q.1 then 1 else 0) * K₂.P p.2 q.2 -
              (if p.1 = q.1 then 1 else 0) * (if p.2 = q.2 then 1 else 0))
        = t * (w₁ * K₁.P p.1 q.1 * (if p.2 = q.2 then 1 else 0) +
              w₂ * (if p.1 = q.1 then 1 else 0) * K₂.P p.2 q.2 -
              (w₁ + w₂) * ((if p.1 = q.1 then 1 else 0) * (if p.2 = q.2 then 1 else 0))) := by
            rw [hw, one_mul]
      _ = _ := by ring
  have hcomm : Commute ((w₁ * t) • L₁) ((w₂ * t) • L₂) := by
    refine ((Commute.smul_left ?_ _).smul_right _)
    show L₁ * L₂ = L₂ * L₁
    ext p q
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, L₁, L₂, Matrix.of_apply]
    have hL : ∑ a : V₁, ∑ b : V₂,
        K₁.gen p.1 a * (if p.2 = b then (1 : ℝ) else 0) *
          ((if a = q.1 then (1 : ℝ) else 0) * K₂.gen b q.2) =
        K₁.gen p.1 q.1 * K₂.gen p.2 q.2 := by
      rw [Finset.sum_eq_single q.1]
      · rw [Finset.sum_eq_single p.2]
        · simp
        · intro b _ hb; simp [Ne.symm hb]
        · intro hm; exact absurd (Finset.mem_univ p.2) hm
      · intro a _ ha; simp [ha]
      · intro hm; exact absurd (Finset.mem_univ q.1) hm
    have hR : ∑ a : V₁, ∑ b : V₂,
        (if p.1 = a then (1 : ℝ) else 0) * K₂.gen p.2 b *
          (K₁.gen a q.1 * (if b = q.2 then (1 : ℝ) else 0)) =
        K₁.gen p.1 q.1 * K₂.gen p.2 q.2 := by
      rw [Finset.sum_eq_single p.1]
      · rw [Finset.sum_eq_single q.2]
        · simp [mul_comm]
        · intro b _ hb; simp [hb]
        · intro hm; exact absurd (Finset.mem_univ q.2) hm
      · intro a _ ha; simp [Ne.symm ha]
      · intro hm; exact absurd (Finset.mem_univ p.1) hm
    rw [hL, hR]
  have hpow1 : ∀ k : ℕ, ∀ p q : V₁ × V₂,
      (((w₁ * t) • L₁) ^ k) p q =
        (((w₁ * t) • K₁.gen) ^ k) p.1 q.1 * (if p.2 = q.2 then (1 : ℝ) else 0) := by
    intro k; induction k with
    | zero =>
      intro p q; simp only [pow_zero, Matrix.one_apply]
      rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩
      by_cases h1 : p1 = q1 <;> by_cases h2 : p2 = q2 <;> simp [h1, h2]
    | succ k ih =>
      intro p q
      rw [pow_succ, Matrix.mul_apply, Fintype.sum_prod_type]
      simp_rw [ih]
      simp only [L₁, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
      have hinner : ∀ a : V₁, ∑ b : V₂,
          (((w₁ * t) • K₁.gen) ^ k) p.1 a * (if p.2 = b then (1 : ℝ) else 0) *
            ((w₁ * t) * (K₁.gen a q.1 * (if b = q.2 then (1 : ℝ) else 0))) =
          (((w₁ * t) • K₁.gen) ^ k) p.1 a * ((w₁ * t) • K₁.gen) a q.1 *
            (if p.2 = q.2 then (1 : ℝ) else 0) := by
        intro a
        rw [Finset.sum_eq_single p.2]
        · simp only [↓reduceIte, mul_one, Matrix.smul_apply, smul_eq_mul]; ring
        · intro b _ hb; simp [Ne.symm hb]
        · intro hm; exact absurd (Finset.mem_univ p.2) hm
      simp_rw [hinner, ← Finset.sum_mul, ← Matrix.mul_apply, ← pow_succ]
  have hpow2 : ∀ k : ℕ, ∀ p q : V₁ × V₂,
      (((w₂ * t) • L₂) ^ k) p q =
        (if p.1 = q.1 then (1 : ℝ) else 0) * (((w₂ * t) • K₂.gen) ^ k) p.2 q.2 := by
    intro k; induction k with
    | zero =>
      intro p q; simp only [pow_zero, Matrix.one_apply]
      rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩
      by_cases h1 : p1 = q1 <;> by_cases h2 : p2 = q2 <;> simp [h1, h2]
    | succ k ih =>
      intro p q
      rw [pow_succ, Matrix.mul_apply, Fintype.sum_prod_type]
      simp_rw [ih]
      simp only [L₂, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
      rw [Finset.sum_eq_single p.1]
      · simp only [↓reduceIte, one_mul]
        have hrew : ∀ b : V₂,
            (((w₂ * t) • K₂.gen) ^ k) p.2 b * ((w₂ * t) * ((if p.1 = q.1 then (1 : ℝ) else 0) * K₂.gen b q.2)) =
            (if p.1 = q.1 then (1 : ℝ) else 0) * ((((w₂ * t) • K₂.gen) ^ k) p.2 b * ((w₂ * t) • K₂.gen) b q.2) := by
          intro b; simp only [Matrix.smul_apply, smul_eq_mul]; ring
        simp_rw [hrew, ← Finset.mul_sum, ← Matrix.mul_apply, ← pow_succ]
      · intro a _ ha; simp [Ne.symm ha]
      · intro hm; exact absurd (Finset.mem_univ p.1) hm
  have hexp1 : ∀ p q, NormedSpace.exp ((w₁ * t) • L₁) p q =
      K₁.heatKernel (w₁ * t) p.1 q.1 * (if p.2 = q.2 then (1 : ℝ) else 0) := by
    intro p q
    have h1 := RevKernel.exp_matrix_hasSum_apply ((w₁ * t) • L₁) p q
    have h2 := (RevKernel.exp_matrix_hasSum_apply ((w₁ * t) • K₁.gen) p.1 q.1).mul_right
      (if p.2 = q.2 then (1 : ℝ) else 0)
    exact h1.unique (h2.congr_fun fun k => by
      simp only [Matrix.smul_apply, smul_eq_mul, hpow1 k p q]; ring)
  have hexp2 : ∀ p q, NormedSpace.exp ((w₂ * t) • L₂) p q =
      (if p.1 = q.1 then (1 : ℝ) else 0) * K₂.heatKernel (w₂ * t) p.2 q.2 := by
    intro p q
    have h1 := RevKernel.exp_matrix_hasSum_apply ((w₂ * t) • L₂) p q
    have h2 := (RevKernel.exp_matrix_hasSum_apply ((w₂ * t) • K₂.gen) p.2 q.2).mul_left
      (if p.1 = q.1 then (1 : ℝ) else 0)
    exact h1.unique (h2.congr_fun fun k => by
      simp only [Matrix.smul_apply, smul_eq_mul, hpow2 k p q]; ring)
  have hmat : (prodKernel K₁ K₂ hw₁ hw₂ hw).heatKernel t =
      NormedSpace.exp ((w₁ * t) • L₁) * NormedSpace.exp ((w₂ * t) • L₂) := by
    unfold RevKernel.heatKernel
    rw [hgen, Matrix.exp_add_of_commute _ _ hcomm]
  rw [hmat, Matrix.mul_apply, Fintype.sum_prod_type]
  simp_rw [hexp1, hexp2]
  rw [Finset.sum_eq_single y.1]
  · rw [Finset.sum_eq_single x.2]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · intro hm; exact absurd (Finset.mem_univ x.2) hm
  · intro a _ ha; simp [ha]
  · intro hm; exact absurd (Finset.mem_univ y.1) hm

/-- **Exact Entropy Tensorization for Weighted Products (`product_ent_add`)**:
`H_{1□2}(t) = H₁(w₁ t) + H₂(w₂ t)`. -/
theorem product_ent_add (K₁ : RevKernel V₁) (K₂ : RevKernel V₂) {w₁ w₂ : ℝ}
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw : w₁ + w₂ = 1) (t : ℝ) (o : V₁ × V₂)
    (hpos₁ : ∀ x₁, 0 < K₁.heatKernel (w₁ * t) o.1 x₁)
    (hpos₂ : ∀ x₂, 0 < K₂.heatKernel (w₂ * t) o.2 x₂) :
    ent (fun x => (prodKernel K₁ K₂ hw₁ hw₂ hw).heatKernel t o x) =
      ent (fun x₁ => K₁.heatKernel (w₁ * t) o.1 x₁) +
      ent (fun x₂ => K₂.heatKernel (w₂ * t) o.2 x₂) := by
  unfold ent
  simp_rw [prodKernel_heatKernel_eq, Fintype.sum_prod_type]
  have hterm : ∀ x₁ x₂,
      K₁.heatKernel (w₁ * t) o.1 x₁ * K₂.heatKernel (w₂ * t) o.2 x₂ *
        Real.log (K₁.heatKernel (w₁ * t) o.1 x₁ * K₂.heatKernel (w₂ * t) o.2 x₂) =
      (K₁.heatKernel (w₁ * t) o.1 x₁ * Real.log (K₁.heatKernel (w₁ * t) o.1 x₁)) *
        K₂.heatKernel (w₂ * t) o.2 x₂ +
      K₁.heatKernel (w₁ * t) o.1 x₁ *
        (K₂.heatKernel (w₂ * t) o.2 x₂ * Real.log (K₂.heatKernel (w₂ * t) o.2 x₂)) := by
    intro x₁ x₂
    rw [Real.log_mul (hpos₁ x₁).ne' (hpos₂ x₂).ne']; ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, K₂.heatKernel_row_sum (w₂ * t) o.2,
    mul_one, ← Finset.sum_mul, K₁.heatKernel_row_sum (w₁ * t) o.1, one_mul]
  ring

/-- **Exact Varentropy Tensorization for Weighted Products (`product_varentropy_add`)**:
`V_{1□2}(t) = V₁(w₁ t) + V₂(w₂ t)` for arbitrary positive weights `w₁ + w₂ = 1`!
Thus arbitrary imbalanced products of weakly symmetric (or cutoff-obeying) expanders
inherit sharp `O(√(log |V|))` cutoff even when `H(t)` has macroscopic concave bends. -/
theorem product_varentropy_add (K₁ : RevKernel V₁) (K₂ : RevKernel V₂) {w₁ w₂ : ℝ}
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw : w₁ + w₂ = 1) (t : ℝ) (o : V₁ × V₂)
    (hpos₁ : ∀ x₁, 0 < K₁.heatKernel (w₁ * t) o.1 x₁)
    (hpos₂ : ∀ x₂, 0 < K₂.heatKernel (w₂ * t) o.2 x₂) :
    varentropy (fun x => (prodKernel K₁ K₂ hw₁ hw₂ hw).heatKernel t o x) =
      varentropy (fun x₁ => K₁.heatKernel (w₁ * t) o.1 x₁) +
      varentropy (fun x₂ => K₂.heatKernel (w₂ * t) o.2 x₂) := by
  unfold varentropy
  rw [product_ent_add K₁ K₂ hw₁ hw₂ hw t o hpos₁ hpos₂]
  set H₁ := ent (fun x₁ => K₁.heatKernel (w₁ * t) o.1 x₁)
  set H₂ := ent (fun x₂ => K₂.heatKernel (w₂ * t) o.2 x₂)
  simp_rw [prodKernel_heatKernel_eq, Fintype.sum_prod_type]
  have hterm : ∀ x₁ x₂,
      K₁.heatKernel (w₁ * t) o.1 x₁ * K₂.heatKernel (w₂ * t) o.2 x₂ *
        (-Real.log (K₁.heatKernel (w₁ * t) o.1 x₁ * K₂.heatKernel (w₂ * t) o.2 x₂) - (H₁ + H₂)) ^ 2 =
      (K₁.heatKernel (w₁ * t) o.1 x₁ * (-Real.log (K₁.heatKernel (w₁ * t) o.1 x₁) - H₁) ^ 2) *
        K₂.heatKernel (w₂ * t) o.2 x₂ +
      2 * (K₁.heatKernel (w₁ * t) o.1 x₁ * (-Real.log (K₁.heatKernel (w₁ * t) o.1 x₁) - H₁)) *
        (K₂.heatKernel (w₂ * t) o.2 x₂ * (-Real.log (K₂.heatKernel (w₂ * t) o.2 x₂) - H₂)) +
      K₁.heatKernel (w₁ * t) o.1 x₁ *
        (K₂.heatKernel (w₂ * t) o.2 x₂ * (-Real.log (K₂.heatKernel (w₂ * t) o.2 x₂) - H₂) ^ 2) := by
    intro x₁ x₂
    rw [Real.log_mul (hpos₁ x₁).ne' (hpos₂ x₂).ne']; ring
  have hmean₂ : ∑ x₂ : V₂, K₂.heatKernel (w₂ * t) o.2 x₂ *
      (-Real.log (K₂.heatKernel (w₂ * t) o.2 x₂) - H₂) = 0 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, K₂.heatKernel_row_sum (w₂ * t) o.2,
      one_mul]
    have : ∑ x₂, K₂.heatKernel (w₂ * t) o.2 x₂ * (-Real.log (K₂.heatKernel (w₂ * t) o.2 x₂)) = H₂ := by
      unfold H₂ ent; simp [mul_neg, Finset.sum_neg_distrib]
    linarith
  simp_rw [hterm, Finset.sum_add_distrib]
  have hS1 : ∑ x₁ : V₁, ∑ x₂ : V₂,
      (K₁.heatKernel (w₁ * t) o.1 x₁ * (-Real.log (K₁.heatKernel (w₁ * t) o.1 x₁) - H₁) ^ 2) *
        K₂.heatKernel (w₂ * t) o.2 x₂ =
      ∑ x₁ : V₁, K₁.heatKernel (w₁ * t) o.1 x₁ * (-Real.log (K₁.heatKernel (w₁ * t) o.1 x₁) - H₁) ^ 2 := by
    refine Finset.sum_congr rfl fun x₁ _ => ?_
    rw [← Finset.mul_sum, K₂.heatKernel_row_sum (w₂ * t) o.2, mul_one]
  have hS2 : ∑ x₁ : V₁, ∑ x₂ : V₂,
      2 * (K₁.heatKernel (w₁ * t) o.1 x₁ * (-Real.log (K₁.heatKernel (w₁ * t) o.1 x₁) - H₁)) *
        (K₂.heatKernel (w₂ * t) o.2 x₂ * (-Real.log (K₂.heatKernel (w₂ * t) o.2 x₂) - H₂)) = 0 := by
    refine Finset.sum_eq_zero fun x₁ _ => ?_
    rw [← Finset.mul_sum, hmean₂, mul_zero]
  have hS3 : ∑ x₁ : V₁, ∑ x₂ : V₂,
      K₁.heatKernel (w₁ * t) o.1 x₁ *
        (K₂.heatKernel (w₂ * t) o.2 x₂ * (-Real.log (K₂.heatKernel (w₂ * t) o.2 x₂) - H₂) ^ 2) =
      ∑ x₂ : V₂, K₂.heatKernel (w₂ * t) o.2 x₂ * (-Real.log (K₂.heatKernel (w₂ * t) o.2 x₂) - H₂) ^ 2 := by
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul, K₁.heatKernel_row_sum (w₁ * t) o.1, one_mul]
  rw [hS1, hS2, hS3, add_zero]

end ProductTensorization

/-! ## 5. Exact Shift-Lipschitz Inversion-Even No-Go Barrier -/

section ShiftLipschitzBarrier

/-- Reversal involution on binary strings of even length `2 * M`. -/
def revWord (M : ℕ) (x : Fin (2 * M) → Bool) : Fin (2 * M) → Bool :=
  fun i => x ⟨2 * M - 1 - i.1, by omega⟩

/-- One-step left window shift `(x₁, …, x_{2M-1}, b)` (mirroring `Z_k = ξ_k⁻¹ Z_{k-1} η_k`). -/
def shiftWord (M : ℕ) (x : Fin (2 * M) → Bool) (b : Bool) : Fin (2 * M) → Bool :=
  fun i => if h : i.1 + 1 < 2 * M then x ⟨i.1 + 1, h⟩ else b

/-- Predicate: `x` contains a run of `r` consecutive `true` bits starting at index `j`. -/
def hasRunAt {M : ℕ} (x : Fin (2 * M) → Bool) (r j : ℕ) : Prop :=
  ∃ _ : j + r ≤ 2 * M, ∀ i : ℕ, (hi : i < r) → x ⟨j + i, by omega⟩ = true

instance {M : ℕ} (x : Fin (2 * M) → Bool) (r j : ℕ) : Decidable (hasRunAt x r j) :=
  if h : j + r ≤ 2 * M then
    if h2 : ∀ i : Fin r, x ⟨j + i.1, by omega⟩ = true then
      isTrue ⟨h, fun i hi => h2 ⟨i, hi⟩⟩
    else
      isFalse fun ⟨_, h2'⟩ => h2 fun i => h2' i.1 i.2
  else
    isFalse fun ⟨h', _⟩ => h h'

/-- Distance from the center of block `[j, j + r - 1]` to the center of `[0, 2M - 1]`. -/
def blockDist (M r j : ℕ) : ℝ := |(j : ℝ) + (r : ℝ) / 2 - (M : ℝ)|

/-- The reversal-symmetric, shift-1-Lipschitz nearest-rare-run-to-midpoint functional:
minimum of `blockDist M r j` over all `r`-runs in `x`, capped at `M - r / 2`. -/
def runDist (M r : ℕ) (x : Fin (2 * M) → Bool) : ℝ :=
  (Finset.range (2 * M + 1)).fold min ((M : ℝ) - (r : ℝ) / 2)
    (fun j => if hasRunAt x r j then blockDist M r j else (M : ℝ) - (r : ℝ) / 2)

lemma fold_min_le_init {ι : Type*} (s : Finset ι) (c : ℝ) (f : ι → ℝ) :
    s.fold min c f ≤ c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.fold_insert ha]
    exact (min_le_right _ _).trans ih

lemma fold_min_le_of_mem {ι : Type*} {s : Finset ι} {c : ℝ} {f : ι → ℝ} {a : ι} (ha : a ∈ s) :
    s.fold min c f ≤ f a := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd ha (Finset.notMem_empty _)
  | insert b s hb ih =>
    rw [Finset.fold_insert hb]
    rcases Finset.mem_insert.mp ha with rfl | hmem
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih hmem)

lemma le_fold_min_iff {ι : Type*} (s : Finset ι) (c a : ℝ) (f : ι → ℝ) :
    a ≤ s.fold min c f ↔ a ≤ c ∧ ∀ x ∈ s, a ≤ f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih =>
    rw [Finset.fold_insert hb, le_min_iff, ih]
    constructor
    · rintro ⟨hab, hac, hall⟩
      refine ⟨hac, fun x hx => ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | hmem
      · exact hab
      · exact hall x hmem
    · rintro ⟨hac, hall⟩
      exact ⟨hall b (Finset.mem_insert_self b s), hac,
        fun x hx => hall x (Finset.mem_insert_of_mem hx)⟩

lemma hasRunAt_rev_iff {M r j : ℕ} (x : Fin (2 * M) → Bool) (hjr : j + r ≤ 2 * M) :
    hasRunAt (revWord M x) r j ↔ hasRunAt x r (2 * M - r - j) := by
  unfold hasRunAt revWord
  constructor
  · rintro ⟨_, hall⟩
    refine ⟨by omega, fun i hi => ?_⟩
    have h := hall (r - 1 - i) (by omega)
    have hidx : (⟨2 * M - 1 - (j + (r - 1 - i)), by omega⟩ : Fin (2 * M)) =
        ⟨2 * M - r - j + i, by omega⟩ := by ext; simp; omega
    rwa [hidx] at h
  · rintro ⟨_, hall⟩
    refine ⟨hjr, fun i hi => ?_⟩
    have h := hall (r - 1 - i) (by omega)
    have hidx : (⟨2 * M - r - j + (r - 1 - i), by omega⟩ : Fin (2 * M)) =
        ⟨2 * M - 1 - (j + i), by omega⟩ := by ext; simp; omega
    rwa [hidx] at h

/-- **Exact Reversal / Inversion Symmetry (`runDist_rev`)**: `runDist M r (revWord M x) = runDist M r x`. -/
theorem runDist_rev (M r : ℕ) (x : Fin (2 * M) → Bool) :
    runDist M r (revWord M x) = runDist M r x := by
  have hle : ∀ y : Fin (2 * M) → Bool, runDist M r (revWord M y) ≤ runDist M r y := by
    intro y
    unfold runDist
    rw [le_fold_min_iff]
    refine ⟨fold_min_le_init _ _ _, fun j hj => ?_⟩
    by_cases hrun : hasRunAt y r j
    · simp only [hrun, ↓reduceIte]
      have hjr : j + r ≤ 2 * M := hrun.1
      set j' : ℕ := 2 * M - r - j
      have hj'_mem : j' ∈ Finset.range (2 * M + 1) := Finset.mem_range.mpr (by omega)
      have hrun' : hasRunAt (revWord M y) r j' := by
        rw [hasRunAt_rev_iff y (by omega)]
        have : 2 * M - r - j' = j := by omega
        rwa [this]
      have hbd : blockDist M r j' = blockDist M r j := by
        unfold blockDist
        have hj'cast : (j' : ℝ) = (2 * M : ℝ) - (r : ℝ) - (j : ℝ) := by
          dsimp only [j']
          have h1 : r + j ≤ 2 * M := by omega
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
          push_cast; ring
        rw [hj'cast]
        have hneg : 2 * (M : ℝ) - (r : ℝ) - (j : ℝ) + (r : ℝ) / 2 - (M : ℝ) =
            -((j : ℝ) + (r : ℝ) / 2 - (M : ℝ)) := by ring
        rw [hneg, abs_neg]
      have hfold := fold_min_le_of_mem
        (f := fun k => if hasRunAt (revWord M y) r k then blockDist M r k else (M : ℝ) - (r : ℝ) / 2)
        (c := (M : ℝ) - (r : ℝ) / 2) hj'_mem
      simpa [hrun', hbd] using hfold
    · simp only [hrun, ↓reduceIte]
      exact fold_min_le_init _ _ _
  have hrev_inv : revWord M (revWord M x) = x := by
    funext i; unfold revWord; congr 1; ext; simp; omega
  have h1 := hle x
  have h2 := hle (revWord M x)
  rw [hrev_inv] at h2
  linarith

/-- **Exact Shift-1-Lipschitz Property (`runDist_shift_lip`)**:
For EVERY `M`, `r` (`r ≤ 2 * M`), binary word `x`, and appended bit `b`:
`|runDist M r (shiftWord M x b) - runDist M r x| ≤ 1`. -/
theorem runDist_shift_lip {M r : ℕ} (hr : r ≤ 2 * M) (x : Fin (2 * M) → Bool) (b : Bool) :
    |runDist M r (shiftWord M x b) - runDist M r x| ≤ 1 := by
  have hcap_nonneg : ∀ j : ℕ, j + r ≤ 2 * M → blockDist M r j ≤ (M : ℝ) - (r : ℝ) / 2 := by
    intro j hjr
    unfold blockDist
    rw [abs_le]
    have hjr' : (j : ℝ) + (r : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast hjr
    constructor <;> linarith
  have hdir1 : runDist M r (shiftWord M x b) ≤ runDist M r x + 1 := by
    have hsub : runDist M r (shiftWord M x b) - 1 ≤ runDist M r x := by
      unfold runDist
      rw [le_fold_min_iff]
      have hinit0 := fold_min_le_init (Finset.range (2 * M + 1)) ((M : ℝ) - (r : ℝ) / 2)
        (fun j => if hasRunAt (shiftWord M x b) r j then blockDist M r j else (M : ℝ) - (r : ℝ) / 2)
      refine ⟨by linarith, fun j hj => ?_⟩
      by_cases hrun : hasRunAt x r j
      · simp only [hrun, ↓reduceIte]
        rcases eq_or_ne j 0 with rfl | hj0
        · have hbd0 : blockDist M r 0 = (M : ℝ) - (r : ℝ) / 2 := by
            unfold blockDist
            have hle : (r : ℝ) / 2 - (M : ℝ) ≤ 0 := by
              have : (r : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast hr
              linarith
            simp only [Nat.cast_zero, zero_add, abs_of_nonpos hle]; ring
          rw [hbd0]
          have hinit := fold_min_le_init (Finset.range (2 * M + 1)) ((M : ℝ) - (r : ℝ) / 2)
            (fun k => if hasRunAt (shiftWord M x b) r k then blockDist M r k else (M : ℝ) - (r : ℝ) / 2)
          linarith
        · have hrun' : hasRunAt (shiftWord M x b) r (j - 1) := by
            refine ⟨by have := hrun.1; omega, fun i hi => ?_⟩
            unfold shiftWord
            have hlt : j - 1 + i + 1 < 2 * M := by have := hrun.1; omega
            simp only [hlt, ↓reduceDIte]
            have h := hrun.2 i hi
            have hidx : (⟨j - 1 + i + 1, hlt⟩ : Fin (2 * M)) = ⟨j + i, by have := hrun.1; omega⟩ := by
              ext; simp; omega
            rwa [hidx]
          have hmem' : j - 1 ∈ Finset.range (2 * M + 1) := Finset.mem_range.mpr (by have := hrun.1; omega)
          have hfold := fold_min_le_of_mem
            (f := fun k => if hasRunAt (shiftWord M x b) r k then blockDist M r k else (M : ℝ) - (r : ℝ) / 2)
            (c := (M : ℝ) - (r : ℝ) / 2) hmem'
          simp only [hrun', ↓reduceIte] at hfold
          have hdiff : blockDist M r (j - 1) - 1 ≤ blockDist M r j := by
            unfold blockDist
            have hjm1 : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
              rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hj0)]; simp
            rw [hjm1]
            have htri := abs_sub_abs_le_abs_sub ((j : ℝ) - 1 + (r : ℝ) / 2 - (M : ℝ))
              ((j : ℝ) + (r : ℝ) / 2 - (M : ℝ))
            have hsimp : ((j : ℝ) - 1 + (r : ℝ) / 2 - (M : ℝ)) - ((j : ℝ) + (r : ℝ) / 2 - (M : ℝ)) = -1 := by ring
            rw [hsimp, abs_neg, abs_one] at htri
            linarith
          linarith
      · simp only [hrun, ↓reduceIte]
        have hinit := fold_min_le_init (Finset.range (2 * M + 1)) ((M : ℝ) - (r : ℝ) / 2)
          (fun k => if hasRunAt (shiftWord M x b) r k then blockDist M r k else (M : ℝ) - (r : ℝ) / 2)
        linarith
    linarith
  have hdir2 : runDist M r x ≤ runDist M r (shiftWord M x b) + 1 := by
    have hsub : runDist M r x - 1 ≤ runDist M r (shiftWord M x b) := by
      unfold runDist
      rw [le_fold_min_iff]
      have hinit0 := fold_min_le_init (Finset.range (2 * M + 1)) ((M : ℝ) - (r : ℝ) / 2)
        (fun j => if hasRunAt x r j then blockDist M r j else (M : ℝ) - (r : ℝ) / 2)
      refine ⟨by linarith, fun j hj => ?_⟩
      by_cases hrun : hasRunAt (shiftWord M x b) r j
      · simp only [hrun, ↓reduceIte]
        rcases eq_or_lt_of_le hrun.1 with hlast | hlt
        · have hbdlast : blockDist M r j = (M : ℝ) - (r : ℝ) / 2 := by
            unfold blockDist
            have hjcast : (j : ℝ) = 2 * (M : ℝ) - (r : ℝ) := by
              have : (j : ℝ) + (r : ℝ) = 2 * (M : ℝ) := by exact_mod_cast hlast
              linarith
            rw [hjcast]
            have hnn : 0 ≤ 2 * (M : ℝ) - (r : ℝ) + (r : ℝ) / 2 - (M : ℝ) := by
              have : (r : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast hr
              linarith
            rw [abs_of_nonneg hnn]; ring
          rw [hbdlast]
          have hinit := fold_min_le_init (Finset.range (2 * M + 1)) ((M : ℝ) - (r : ℝ) / 2)
            (fun k => if hasRunAt x r k then blockDist M r k else (M : ℝ) - (r : ℝ) / 2)
          linarith
        · have hrun' : hasRunAt x r (j + 1) := by
            refine ⟨by omega, fun i hi => ?_⟩
            have h := hrun.2 i hi
            unfold shiftWord at h
            have hlt' : j + i + 1 < 2 * M := by omega
            simp only [hlt', ↓reduceDIte] at h
            have hidx : (⟨j + i + 1, hlt'⟩ : Fin (2 * M)) = ⟨j + 1 + i, by omega⟩ := by ext; simp; omega
            rwa [← hidx]
          have hmem' : j + 1 ∈ Finset.range (2 * M + 1) := Finset.mem_range.mpr (by omega)
          have hfold := fold_min_le_of_mem
            (f := fun k => if hasRunAt x r k then blockDist M r k else (M : ℝ) - (r : ℝ) / 2)
            (c := (M : ℝ) - (r : ℝ) / 2) hmem'
          simp only [hrun', ↓reduceIte] at hfold
          have hdiff : blockDist M r (j + 1) - 1 ≤ blockDist M r j := by
            unfold blockDist
            push_cast
            have htri := abs_sub_abs_le_abs_sub ((j : ℝ) + 1 + (r : ℝ) / 2 - (M : ℝ))
              ((j : ℝ) + (r : ℝ) / 2 - (M : ℝ))
            have hsimp : ((j : ℝ) + 1 + (r : ℝ) / 2 - (M : ℝ)) - ((j : ℝ) + (r : ℝ) / 2 - (M : ℝ)) = 1 := by ring
            rw [hsimp, abs_one] at htri
            linarith
          linarith
      · simp only [hrun, ↓reduceIte]
        have hinit := fold_min_le_init (Finset.range (2 * M + 1)) ((M : ℝ) - (r : ℝ) / 2)
          (fun k => if hasRunAt x r k then blockDist M r k else (M : ℝ) - (r : ℝ) / 2)
        linarith
    linarith
  rw [abs_le]
  constructor <;> linarith

/-- Elementary helper: exact cardinality of binary strings matching a fixed assignment on a finset `S`. -/
private lemma card_filter_eq_on {n : ℕ} (S : Finset (Fin n)) (val : Fin n → Bool) :
    (Finset.univ.filter fun x : Fin n → Bool => ∀ i ∈ S, x i = val i).card = 2 ^ (n - S.card) := by
  -- Biject with `(i : {i : Fin n // i ∉ S}) → Bool`!
  let T : Type := {i : Fin n // i ∉ S}
  let e : {x : Fin n → Bool // ∀ i ∈ S, x i = val i} ≃ (T → Bool) :=
    { toFun := fun x i => x.1 i.1
      invFun := fun y =>
        ⟨fun i => if hi : i ∈ S then val i else y ⟨i, hi⟩,
          fun i hi => by simp [hi]⟩
      left_inv := fun x => by
        ext i
        by_cases hi : i ∈ S
        · simp [hi, x.2 i hi]
        · simp [hi]
      right_inv := fun y => by
        ext i; simp [i.2] }
  have h1 : (Finset.univ.filter fun x : Fin n → Bool => ∀ i ∈ S, x i = val i).card =
      Fintype.card {x : Fin n → Bool // ∀ i ∈ S, x i = val i} := (Fintype.card_subtype _).symm
  rw [h1, Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool]
  congr 1
  have hT : Fintype.card T = (Finset.univ \ S).card := by
    rw [Fintype.card_subtype]
    congr 1; ext i; simp
  rw [hT, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]

/-- Elementary two-event variance lower bound on a finite uniform space:
if `X ≥ b` on `A` and `X ≤ a` on `B` (`a ≤ b`), then `Var(X) ≥ (pA * pB / (pA + pB)) * (b - a)²`. -/
private lemma two_event_var_ge {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (X : Ω → ℝ) (A B : Finset Ω) {a b : ℝ} (hab : a ≤ b)
    (hA : ∀ ω ∈ A, b ≤ X ω) (hB : ∀ ω ∈ B, X ω ≤ a)
    (hdisj : Disjoint A B) (hAB_pos : 0 < (A.card : ℝ) + (B.card : ℝ)) :
    let N : ℝ := (Fintype.card Ω : ℝ)
    let μ : ℝ := (∑ ω, X ω) / N
    let pA : ℝ := (A.card : ℝ) / N
    let pB : ℝ := (B.card : ℝ) / N
    (pA * pB / (pA + pB)) * (b - a) ^ 2 ≤ (∑ ω, (X ω - μ) ^ 2) / N := by
  intro N μ pA pB
  have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hp_pos : 0 < pA + pB := by
    dsimp only [pA, pB]; rw [← add_div]; exact div_pos hAB_pos hN_pos
  -- Minimizer over μ of pA (b - μ)² + pB (a - μ)² is (pA pB / (pA + pB)) (b - a)²!
  have hquad : (pA * pB / (pA + pB)) * (b - a) ^ 2 ≤
      pA * (max (b - μ) 0) ^ 2 + pB * (max (μ - a) 0) ^ 2 := by
    have h1 : b - a ≤ max (b - μ) 0 + max (μ - a) 0 := by
      linarith [le_max_left (b - μ) 0, le_max_left (μ - a) 0]
    have hsq := pow_le_pow_left₀ (by linarith) h1 2
    -- Cauchy–Schwarz: pA * u² + pB * v² ≥ (pA pB / (pA + pB)) * (u + v)²
    set u := max (b - μ) 0
    set v := max (μ - a) 0
    have hcs : (pA * pB / (pA + pB)) * (u + v) ^ 2 ≤ pA * u ^ 2 + pB * v ^ 2 := by
      have halg : (pA + pB) * (pA * u ^ 2 + pB * v ^ 2) - pA * pB * (u + v) ^ 2 =
          (pA * u - pB * v) ^ 2 := by ring
      have hnn : 0 ≤ (pA * u - pB * v) ^ 2 := sq_nonneg _
      rw [div_mul_eq_mul_div, div_le_iff₀ hp_pos]
      linarith
    have hcoeff : 0 ≤ pA * pB / (pA + pB) :=
      div_nonneg (mul_nonneg (div_nonneg (Nat.cast_nonneg _) hN_pos.le)
        (div_nonneg (Nat.cast_nonneg _) hN_pos.le)) hp_pos.le
    exact (mul_le_mul_of_nonneg_left hsq hcoeff).trans hcs
  have hsum_ge : pA * (max (b - μ) 0) ^ 2 + pB * (max (μ - a) 0) ^ 2 ≤
      (∑ ω, (X ω - μ) ^ 2) / N := by
    have hA_le : (A.card : ℝ) * (max (b - μ) 0) ^ 2 ≤ ∑ ω ∈ A, (X ω - μ) ^ 2 := by
      calc (A.card : ℝ) * (max (b - μ) 0) ^ 2
          = ∑ _ω ∈ A, (max (b - μ) 0) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ ω ∈ A, (X ω - μ) ^ 2 := by
            refine Finset.sum_le_sum fun ω hω => ?_
            have hle : max (b - μ) 0 ≤ max (X ω - μ) 0 := max_le_max_right 0 (by linarith [hA ω hω])
            have h1 := pow_le_pow_left₀ (le_max_right _ _) hle 2
            have h2 : (max (X ω - μ) 0) ^ 2 ≤ (X ω - μ) ^ 2 := by
              rcases le_total 0 (X ω - μ) with h | h
              · rw [max_eq_left h]
              · rw [max_eq_right h]; norm_num; exact sq_nonneg _
            exact h1.trans h2
    have hB_le : (B.card : ℝ) * (max (μ - a) 0) ^ 2 ≤ ∑ ω ∈ B, (X ω - μ) ^ 2 := by
      calc (B.card : ℝ) * (max (μ - a) 0) ^ 2
          = ∑ _ω ∈ B, (max (μ - a) 0) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ ω ∈ B, (X ω - μ) ^ 2 := by
            refine Finset.sum_le_sum fun ω hω => ?_
            have hle : max (μ - a) 0 ≤ max (μ - X ω) 0 := max_le_max_right 0 (by linarith [hB ω hω])
            have h1 := pow_le_pow_left₀ (le_max_right _ _) hle 2
            have h2 : (max (μ - X ω) 0) ^ 2 ≤ (X ω - μ) ^ 2 := by
              rcases le_total 0 (μ - X ω) with h | h
              · rw [max_eq_left h]; nlinarith
              · rw [max_eq_right h]; norm_num; exact sq_nonneg _
            exact h1.trans h2
    have hU_le : (∑ ω ∈ A, (X ω - μ) ^ 2) + (∑ ω ∈ B, (X ω - μ) ^ 2) ≤ ∑ ω, (X ω - μ) ^ 2 := by
      classical
      rw [← Finset.sum_union hdisj]
      exact Finset.sum_le_univ_sum_of_nonneg fun ω => sq_nonneg _
    dsimp only [pA, pB]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
    exact div_le_div_of_nonneg_right (by linarith) hN_pos.le
  exact hquad.trans hsum_ge

/-- **Exact Shift-Lipschitz Inversion-Even No-Go Barrier (`shift_lipschitz_barrier`)**:
For EVERY `M ≥ 16`, setting `r := Nat.log 2 (2 * M) + 1`, the functional `runDist M r` on
`{0, 1}^{2M}` satisfies ALL THREE simultaneously:
1. Exact reversal/inversion symmetry: `runDist M r (revWord M x) = runDist M r x`,
2. Exact shift-1-Lipschitz: `|runDist M r (shiftWord M x b) - runDist M r x| ≤ 1`,
3. Macroscopic quadratic variance under uniform measure:
   `Var(runDist M r) ≥ (M : ℝ) ^ 2 / 304`!
This rigorously blocks any proof of Rank 455 relying only on inversion-symmetry and
pointwise bi-Lipschitz / bounded Fisher gradient estimates. -/
theorem shift_lipschitz_barrier {M : ℕ} (hM : 16 ≤ M) :
    let r : ℕ := Nat.log 2 (2 * M) + 1
    let Ω := Fin (2 * M) → Bool
    let N : ℝ := (Fintype.card Ω : ℝ)
    let μ : ℝ := (∑ x : Ω, runDist M r x) / N
    (∀ x : Ω, runDist M r (revWord M x) = runDist M r x) ∧
    (∀ (x : Ω) (b : Bool), |runDist M r (shiftWord M x b) - runDist M r x| ≤ 1) ∧
    (M : ℝ) ^ 2 / 304 ≤ (∑ x : Ω, (runDist M r x - μ) ^ 2) / N := by
  intro r Ω N μ
  have hk_ge5 : 5 ≤ Nat.log 2 (2 * M) := by
    have h32 : 2 ^ 5 ≤ 2 * M := by omega
    exact (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr h32
  have hr_ge6 : 6 ≤ r := by dsimp only [r]; omega
  have h2r_gt : 2 * M < 2 ^ r := Nat.lt_pow_succ_log_self (by norm_num) (2 * M)
  have h2k_le : 2 ^ (Nat.log 2 (2 * M)) ≤ 2 * M := Nat.pow_log_le_self 2 (by omega)
  have h2r_le : 2 ^ r ≤ 4 * M := by
    have : 2 ^ r = 2 * 2 ^ (Nat.log 2 (2 * M)) := by dsimp only [r]; rw [pow_succ']
    omega
  have h4k_le : ∀ k : ℕ, 5 ≤ k → 4 * (k + 1) ≤ 2 ^ k := by
    intro k hk
    induction k with
    | zero => omega
    | succ m ih =>
      rcases eq_or_lt_of_le (show 5 ≤ m + 1 from hk) with heq | hlt
      · have hm : m = 4 := by omega
        subst hm; norm_num
      · have ih' := ih (by omega)
        rw [pow_succ']
        omega
  have h2r_le_M : 2 * r ≤ M := by
    have h := h4k_le (Nat.log 2 (2 * M)) hk_ge5
    dsimp only [r]; omega
  refine ⟨fun x => runDist_rev M r x, fun x b => runDist_shift_lip (by omega) x b, ?_⟩
  -- Define the two disjoint events A (no r-run anywhere) and B (false-preceded r-run in middle half)
  let Run_at : ℕ → Finset Ω := fun j => Finset.univ.filter fun x => hasRunAt x r j
  let A : Finset Ω := ((Finset.range (2 * M + 1)).biUnion Run_at)ᶜ
  let Imid : Finset ℕ := Finset.Icc (M / 2) (3 * M / 2 - r)
  let B_at : ℕ → Finset Ω := fun j =>
    Finset.univ.filter fun x =>
      (if hj : j - 1 < 2 * M then x ⟨j - 1, hj⟩ = false else False) ∧ hasRunAt x r j
  let B : Finset Ω := Finset.univ.filter fun x => ∃ j ∈ Imid, x ∈ B_at j
  have hN_eq : N = (2 : ℝ) ^ (2 * M) := by
    dsimp only [N, Ω]
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    norm_cast
  have hN_pos : 0 < N := by rw [hN_eq]; positivity
  -- Bound values of runDist on A and B:
  have hval_A : ∀ x ∈ A, (3 / 4 : ℝ) * (M : ℝ) ≤ runDist M r x := by
    intro x hx
    have hno : ∀ j ∈ Finset.range (2 * M + 1), ¬ hasRunAt x r j := by
      intro j hj hrun
      have hmem : x ∈ (Finset.range (2 * M + 1)).biUnion Run_at :=
        Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hrun⟩⟩
      exact (Finset.mem_compl.mp hx) hmem
    have heq : runDist M r x = (M : ℝ) - (r : ℝ) / 2 := by
      unfold runDist
      refine le_antisymm (fold_min_le_init _ _ _) ?_
      rw [le_fold_min_iff]
      refine ⟨le_refl _, fun j hj => ?_⟩
      simp [hno j hj]
    rw [heq]
    have hrM : (2 : ℝ) * (r : ℝ) ≤ (M : ℝ) := by exact_mod_cast h2r_le_M
    linarith
  have hval_B : ∀ x ∈ B, runDist M r x ≤ (M : ℝ) / 2 := by
    intro x hx
    obtain ⟨j, hjImid, hjB⟩ := (Finset.mem_filter.mp hx).2
    have hrun : hasRunAt x r j := (Finset.mem_filter.mp hjB).2.2
    have hj_mem : j ∈ Finset.range (2 * M + 1) := Finset.mem_range.mpr (by have := hrun.1; omega)
    have hfold := fold_min_le_of_mem
      (f := fun k => if hasRunAt x r k then blockDist M r k else (M : ℝ) - (r : ℝ) / 2)
      (c := (M : ℝ) - (r : ℝ) / 2) hj_mem
    simp only [hrun, ↓reduceIte] at hfold
    have hj_lo : M / 2 ≤ j := (Finset.mem_Icc.mp hjImid).1
    have hj_hi : j ≤ 3 * M / 2 - r := (Finset.mem_Icc.mp hjImid).2
    have hbd : blockDist M r j ≤ (M : ℝ) / 2 := by
      unfold blockDist
      rw [abs_le]
      have hlo' : (M : ℝ) - 1 ≤ 2 * (j : ℝ) := by
        have : M - 1 ≤ 2 * j := by omega
        have h1 : (M : ℝ) - 1 ≤ ((M - 1 : ℕ) : ℝ) := by
          rw [Nat.cast_sub (by omega)]; simp
        have h2 : ((M - 1 : ℕ) : ℝ) ≤ (2 * j : ℕ) := by exact_mod_cast this
        push_cast at h2; linarith
      have hhi' : 2 * (j : ℝ) + 2 * (r : ℝ) ≤ 3 * (M : ℝ) := by
        have : 2 * j + 2 * r ≤ 3 * M := by omega
        exact_mod_cast this
      have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show 1 ≤ r by omega)
      constructor <;> linarith
    exact hfold.trans hbd
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    obtain ⟨j, _, hjB⟩ := (Finset.mem_filter.mp hxB).2
    have hrun : hasRunAt x r j := (Finset.mem_filter.mp hjB).2.2
    have hmem : x ∈ (Finset.range (2 * M + 1)).biUnion Run_at :=
      Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr (by have := hrun.1; omega),
        Finset.mem_filter.mpr ⟨Finset.mem_univ x, hrun⟩⟩
    exact (Finset.mem_compl.mp hxA) hmem
  -- Helper: cardinality of B_at j for 1 ≤ j and j + r ≤ 2 * M
  have hcard_Bat : ∀ j : ℕ, 1 ≤ j → j + r ≤ 2 * M → (B_at j).card = 2 ^ (2 * M - (r + 1)) := by
    intro j hj1 hjr
    let S : Finset (Fin (2 * M)) := Finset.univ.filter fun i => j - 1 ≤ i.1 ∧ i.1 < j + r
    let val : Fin (2 * M) → Bool := fun i => if i.1 = j - 1 then false else true
    have hScard : S.card = r + 1 := by
      have hbij : S.card = (Finset.Ico (j - 1) (j + r)).card := by
        refine Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_
        · intro i hi
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact Finset.mem_Ico.mpr hi
        · intro i₁ _ i₂ _ h; exact Fin.ext h
        · intro k hk
          rcases Finset.mem_Ico.mp hk with ⟨hk1, hk2⟩
          refine ⟨⟨k, by omega⟩, ?_, rfl⟩
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hk1, hk2⟩
      rw [hbij, Nat.card_Ico]; omega
    have hfeq : B_at j = Finset.univ.filter (fun x : Ω => ∀ i ∈ S, x i = val i) := by
      ext x
      simp only [B_at, Finset.mem_filter, Finset.mem_univ, true_and]
      have hjlt : j - 1 < 2 * M := by omega
      simp only [hjlt, ↓reduceDIte]
      constructor
      · rintro ⟨hfalse, ⟨_, htrue⟩⟩ i hi
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        dsimp only [val]
        by_cases hjm : i.1 = j - 1
        · simp only [hjm, ↓reduceIte]
          have : i = ⟨j - 1, hjlt⟩ := Fin.ext hjm
          rwa [this]
        · simp only [hjm, ↓reduceIte]
          have h := htrue (i.1 - j) (by omega)
          have : (⟨j + (i.1 - j), by omega⟩ : Fin (2 * M)) = i := by ext; simp; omega
          rwa [← this]
      · intro hall
        refine ⟨?_, ⟨hjr, fun i hi => ?_⟩⟩
        · have h := hall ⟨j - 1, hjlt⟩ (by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; omega)
          simpa [val] using h
        · have h := hall ⟨j + i, by omega⟩ (by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; omega)
          have hne : j + i ≠ j - 1 := by omega
          simpa [val, hne] using h
    rw [hfeq, card_filter_eq_on S val, hScard]
  -- 1. Lower bound on |A|: |Aᶜ| ≤ 2^(2M - r) + (2M - r) * 2^(2M - r - 1) ≤ (2M) * 2^(2M - r - 1) < 2^(2M) / 2!
  have hA_card : (1 / 2 : ℝ) ≤ (A.card : ℝ) / N := by
    let B0 : Finset Ω := Finset.univ.filter fun x => hasRunAt x r 0
    have hcard_B0 : B0.card = 2 ^ (2 * M - r) := by
      let S : Finset (Fin (2 * M)) := Finset.univ.filter fun i => i.1 < r
      have hScard : S.card = r := by
        have hbij : S.card = (Finset.range r).card := by
          refine Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_
          · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
          · intro i₁ _ i₂ _ h; exact Fin.ext h
          · intro k hk; refine ⟨⟨k, by have := Finset.mem_range.mp hk; omega⟩, ?_, rfl⟩
            simp [S, Finset.mem_range.mp hk]
        rw [hbij, Finset.card_range]
      have hfeq : B0 = Finset.univ.filter (fun x : Ω => ∀ i ∈ S, x i = true) := by
        ext x; simp only [B0, Finset.mem_filter, Finset.mem_univ, true_and]
        unfold hasRunAt
        constructor
        · rintro ⟨_, h⟩ i hi
          have hi' : i.1 < r := (Finset.mem_filter.mp hi).2
          have := h i.1 hi'
          simpa using this
        · intro h
          refine ⟨by omega, fun i hi => ?_⟩
          have hmemS : (⟨i, by omega⟩ : Fin (2 * M)) ∈ S := by simp [S, hi]
          have hidx : (⟨0 + i, by omega⟩ : Fin (2 * M)) = ⟨i, by omega⟩ := by ext; simp
          rw [hidx]
          exact h ⟨i, by omega⟩ hmemS
      rw [hfeq, card_filter_eq_on S (fun _ => true), hScard]
    -- Every x ∈ Aᶜ has a minimal index j₀ with hasRunAt x r j₀; either j₀ = 0 or x ∈ B_at j₀!
    have hAc_sub : Aᶜ ⊆ B0 ∪ (Finset.Icc 1 (2 * M - r)).biUnion B_at := by
      intro x hx
      have hmem : x ∈ (Finset.range (2 * M + 1)).biUnion Run_at := by
        simpa [A] using hx
      obtain ⟨j, _, hjmem⟩ := Finset.mem_biUnion.mp hmem
      have hjrun : hasRunAt x r j := (Finset.mem_filter.mp hjmem).2
      let P : ℕ → Prop := fun k => hasRunAt x r k
      have hex : ∃ k, P k := ⟨j, hjrun⟩
      set j₀ : ℕ := Nat.find hex
      have hj₀ : hasRunAt x r j₀ := Nat.find_spec hex
      rw [Finset.mem_union]
      rcases eq_or_ne j₀ 0 with hj0 | hjne
      · left; simp only [B0, Finset.mem_filter, Finset.mem_univ, true_and]; rwa [← hj0]
      · right
        rw [Finset.mem_biUnion]
        refine ⟨j₀, Finset.mem_Icc.mpr ⟨by omega, by have := hj₀.1; omega⟩, ?_⟩
        have hj0lt : j₀ - 1 < 2 * M := by have := hj₀.1; omega
        simp only [B_at, Finset.mem_filter, Finset.mem_univ, true_and, hj0lt, ↓reduceDIte]
        refine ⟨?_, hj₀⟩
        -- If x (j₀ - 1) were true, then hasRunAt x r (j₀ - 1), contradicting minimality of j₀!
        by_contra hnt
        have htr : x ⟨j₀ - 1, hj0lt⟩ = true := by
          cases h : x ⟨j₀ - 1, hj0lt⟩ <;> simp_all
        have hprev : hasRunAt x r (j₀ - 1) := by
          refine ⟨by have := hj₀.1; omega, fun i hi => ?_⟩
          rcases eq_or_ne i 0 with rfl | hi0
          · simpa using htr
          · have h := hj₀.2 (i - 1) (by omega)
            have hidx : (⟨j₀ + (i - 1), by have := hj₀.1; omega⟩ : Fin (2 * M)) =
                ⟨j₀ - 1 + i, by have := hj₀.1; omega⟩ := by ext; simp; omega
            rwa [← hidx]
        exact Nat.find_min hex (show j₀ - 1 < j₀ by omega) hprev
    have hAc_le : Aᶜ.card ≤ 2 * M * 2 ^ (2 * M - (r + 1)) := by
      have h1 := Finset.card_le_card hAc_sub
      have h2 := Finset.card_union_le B0 ((Finset.Icc 1 (2 * M - r)).biUnion B_at)
      have h3 := Finset.card_biUnion_le (s := Finset.Icc 1 (2 * M - r)) (t := B_at)
      have hsum : ∑ j ∈ Finset.Icc 1 (2 * M - r), (B_at j).card =
          (2 * M - r) * 2 ^ (2 * M - (r + 1)) := by
        have hcongr : ∑ j ∈ Finset.Icc 1 (2 * M - r), (B_at j).card =
            ∑ _j ∈ Finset.Icc 1 (2 * M - r), 2 ^ (2 * M - (r + 1)) :=
          Finset.sum_congr rfl fun j hj => by
            rcases Finset.mem_Icc.mp hj with ⟨h1, h2⟩
            exact hcard_Bat j h1 (by omega)
        rw [hcongr, Finset.sum_const, Nat.card_Icc, smul_eq_mul]
        have hcard : 2 * M - r + 1 - 1 = 2 * M - r := by omega
        rw [hcard]
      have hB0_rew : 2 ^ (2 * M - r) = 2 * 2 ^ (2 * M - (r + 1)) := by
        have hsub : 2 * M - r = (2 * M - (r + 1)) + 1 := by omega
        rw [hsub, pow_succ']
      calc Aᶜ.card ≤ B0.card + ∑ j ∈ Finset.Icc 1 (2 * M - r), (B_at j).card := by omega
        _ = 2 * 2 ^ (2 * M - (r + 1)) + (2 * M - r) * 2 ^ (2 * M - (r + 1)) := by
            rw [hcard_B0, hB0_rew, hsum]
        _ = (2 + (2 * M - r)) * 2 ^ (2 * M - (r + 1)) := by ring
        _ ≤ (2 * M) * 2 ^ (2 * M - (r + 1)) := Nat.mul_le_mul_right _ (by omega)
    have hAc_half : 2 * Aᶜ.card ≤ Fintype.card Ω := by
      have hcard_Ω : Fintype.card Ω = 2 ^ (2 * M) := by
        dsimp only [Ω]; rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      rw [hcard_Ω]
      have hsplit : 2 ^ (2 * M) = 2 ^ (r + 1) * 2 ^ (2 * M - (r + 1)) := by
        rw [← pow_add]; congr 1; omega
      rw [hsplit]
      have h4M : 4 * M ≤ 2 ^ (r + 1) := by rw [pow_succ']; omega
      calc 2 * Aᶜ.card ≤ 2 * (2 * M * 2 ^ (2 * M - (r + 1))) := Nat.mul_le_mul_left 2 hAc_le
        _ = (4 * M) * 2 ^ (2 * M - (r + 1)) := by ring
        _ ≤ 2 ^ (r + 1) * 2 ^ (2 * M - (r + 1)) := Nat.mul_le_mul_right _ h4M
    have hA_compl : A.card + Aᶜ.card = Fintype.card Ω := Finset.card_add_card_compl A
    have h2A : Fintype.card Ω ≤ 2 * A.card := by omega
    rw [le_div_iff₀ hN_pos]
    have h2A' : N ≤ 2 * (A.card : ℝ) := by dsimp only [N]; exact_mod_cast h2A
    linarith
  -- 2. Second-moment (Paley–Zygmund) lower bound on |B|: |B| / N ≥ 1 / 17!
  have hB_card : (1 / 17 : ℝ) ≤ (B.card : ℝ) / N := by
    let Nmid : Ω → ℝ := fun x => ∑ j ∈ Imid, if x ∈ B_at j then (1 : ℝ) else 0
    have hImid_sub : ∀ j ∈ Imid, 1 ≤ j ∧ j + r ≤ 2 * M := by
      intro j hj; rcases Finset.mem_Icc.mp hj with ⟨h1, h2⟩; omega
    have hEN : ∑ x : Ω, Nmid x = (Imid.card : ℝ) * (2 : ℝ) ^ (2 * M - (r + 1)) := by
      dsimp only [Nmid]
      rw [Finset.sum_comm]
      have hcongr : ∑ j ∈ Imid, ∑ x : Ω, (if x ∈ B_at j then (1 : ℝ) else 0) =
          ∑ _j ∈ Imid, (2 : ℝ) ^ (2 * M - (r + 1)) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.sum_boole]
        have hc := hcard_Bat j (hImid_sub j hj).1 (hImid_sub j hj).2
        have : (Finset.univ.filter fun x : Ω => x ∈ B_at j) = B_at j := by ext x; simp
        rw [this, hc]; norm_cast
      rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    -- Pairwise intersections: empty for 0 < |i - j| ≤ r, exact 2^(2M - 2(r+1)) for |i - j| > r!
    have hpair_le : ∀ i ∈ Imid, ∀ j ∈ Imid, i ≠ j →
        ((B_at i ∩ B_at j).card : ℝ) ≤ (2 : ℝ) ^ (2 * M) / ((2 : ℝ) ^ (r + 1)) ^ 2 := by
      intro i hi j hj hij
      by_cases hover : (i < j ∧ j ≤ i + r) ∨ (j < i ∧ i ≤ j + r)
      · have hempty : B_at i ∩ B_at j = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro x hx
          rcases Finset.mem_inter.mp hx with ⟨hxi, hxj⟩
          have hi' := (Finset.mem_filter.mp hxi).2
          have hj' := (Finset.mem_filter.mp hxj).2
          have hilt : i - 1 < 2 * M := by have := (hImid_sub i hi).2; omega
          have hjlt : j - 1 < 2 * M := by have := (hImid_sub j hj).2; omega
          have hfi : x ⟨i - 1, hilt⟩ = false := by simpa [hilt] using hi'.1
          have hfj : x ⟨j - 1, hjlt⟩ = false := by simpa [hjlt] using hj'.1
          rcases hover with ⟨hlt, hle⟩ | ⟨hlt, hle⟩
          · have ht := hi'.2.2 (j - 1 - i) (by omega)
            have hidx : (⟨i + (j - 1 - i), by have := hi'.2.1; omega⟩ : Fin (2 * M)) =
                ⟨j - 1, hjlt⟩ := by ext; simp; omega
            rw [hidx, hfj] at ht; cases ht
          · have ht := hj'.2.2 (i - 1 - j) (by omega)
            have hidx : (⟨j + (i - 1 - j), by have := hj'.2.1; omega⟩ : Fin (2 * M)) =
                ⟨i - 1, hilt⟩ := by ext; simp; omega
            rw [hidx, hfi] at ht; cases ht
        rw [hempty, Finset.card_empty, Nat.cast_zero]; positivity
      · -- Disjoint coordinate blocks! Each of size r + 1, total 2(r + 1) ≤ 2M!
        have hsep : i + r < j ∨ j + r < i := by omega
        let Si : Finset (Fin (2 * M)) := Finset.univ.filter fun k => i - 1 ≤ k.1 ∧ k.1 < i + r
        let Sj : Finset (Fin (2 * M)) := Finset.univ.filter fun k => j - 1 ≤ k.1 ∧ k.1 < j + r
        have hdisjS : Disjoint Si Sj := by
          rw [Finset.disjoint_left]
          intro k hki hkj
          simp only [Si, Sj, Finset.mem_filter, Finset.mem_univ, true_and] at hki hkj
          rcases hsep with h | h <;> omega
        have hSi_c : Si.card = r + 1 := by
          have hb : Si.card = (Finset.Ico (i - 1) (i + r)).card := by
            refine Finset.card_bij (fun k _ => k.1)
              (fun k hk => Finset.mem_Ico.mpr (Finset.mem_filter.mp hk).2)
              (fun _ _ _ _ h => Fin.ext h)
              (fun k hk => by
                rcases Finset.mem_Ico.mp hk with ⟨hk1, hk2⟩
                refine ⟨⟨k, by have := (hImid_sub i hi).2; omega⟩, ?_, rfl⟩
                simp only [Si, Finset.mem_filter, Finset.mem_univ, true_and]
                exact ⟨hk1, hk2⟩)
          rw [hb, Nat.card_Ico]; have := (hImid_sub i hi).1; omega
        have hSj_c : Sj.card = r + 1 := by
          have hb : Sj.card = (Finset.Ico (j - 1) (j + r)).card := by
            refine Finset.card_bij (fun k _ => k.1)
              (fun k hk => Finset.mem_Ico.mpr (Finset.mem_filter.mp hk).2)
              (fun _ _ _ _ h => Fin.ext h)
              (fun k hk => by
                rcases Finset.mem_Ico.mp hk with ⟨hk1, hk2⟩
                refine ⟨⟨k, by have := (hImid_sub j hj).2; omega⟩, ?_, rfl⟩
                simp only [Sj, Finset.mem_filter, Finset.mem_univ, true_and]
                exact ⟨hk1, hk2⟩)
          rw [hb, Nat.card_Ico]; have := (hImid_sub j hj).1; omega
        let val : Fin (2 * M) → Bool := fun k =>
          if k.1 = i - 1 ∨ k.1 = j - 1 then false else true
        have hsub_inter : B_at i ∩ B_at j ⊆
            Finset.univ.filter (fun x : Ω => ∀ k ∈ Si ∪ Sj, x k = val k) := by
          intro x hx
          rcases Finset.mem_inter.mp hx with ⟨hxi, hxj⟩
          have hi' := (Finset.mem_filter.mp hxi).2
          have hj' := (Finset.mem_filter.mp hxj).2
          have hilt : i - 1 < 2 * M := by have := (hImid_sub i hi).2; omega
          have hjlt : j - 1 < 2 * M := by have := (hImid_sub j hj).2; omega
          have hfi : x ⟨i - 1, hilt⟩ = false := by simpa [hilt] using hi'.1
          have hfj : x ⟨j - 1, hjlt⟩ = false := by simpa [hjlt] using hj'.1
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          intro k hk
          dsimp only [val]
          rcases Finset.mem_union.mp hk with hki | hkj
          · simp only [Si, Finset.mem_filter, Finset.mem_univ, true_and] at hki
            have hne_j : k.1 ≠ j - 1 := by rcases hsep with h | h <;> omega
            by_cases hki0 : k.1 = i - 1
            · simp only [hki0, true_or, ↓reduceIte]
              have : k = ⟨i - 1, hilt⟩ := Fin.ext hki0
              rw [this, hfi]
            · simp only [hki0, hne_j, or_self, ↓reduceIte]
              have h := hi'.2.2 (k.1 - i) (by omega)
              have : (⟨i + (k.1 - i), by have := hi'.2.1; omega⟩ : Fin (2 * M)) = k := by ext; simp; omega
              rwa [← this]
          · simp only [Sj, Finset.mem_filter, Finset.mem_univ, true_and] at hkj
            have hne_i : k.1 ≠ i - 1 := by rcases hsep with h | h <;> omega
            by_cases hkj0 : k.1 = j - 1
            · simp only [hkj0, or_true, ↓reduceIte]
              have : k = ⟨j - 1, hjlt⟩ := Fin.ext hkj0
              rw [this, hfj]
            · simp only [hne_i, hkj0, or_self, ↓reduceIte]
              have h := hj'.2.2 (k.1 - j) (by omega)
              have : (⟨j + (k.1 - j), by have := hj'.2.1; omega⟩ : Fin (2 * M)) = k := by ext; simp; omega
              rwa [← this]
        have hc_le := Finset.card_le_card hsub_inter
        rw [card_filter_eq_on (Si ∪ Sj) val, Finset.card_union_of_disjoint hdisjS, hSi_c, hSj_c] at hc_le
        have hcast : ((B_at i ∩ B_at j).card : ℝ) ≤ (2 : ℝ) ^ (2 * M - (r + 1 + (r + 1))) := by
          exact_mod_cast hc_le
        have hpow_eq : (2 : ℝ) ^ (2 * M - (r + 1 + (r + 1))) = (2 : ℝ) ^ (2 * M) / ((2 : ℝ) ^ (r + 1)) ^ 2 := by
          have hle2 : r + 1 + (r + 1) ≤ 2 * M := by omega
          rw [eq_div_iff (by positivity)]
          calc (2 : ℝ) ^ (2 * M - (r + 1 + (r + 1))) * ((2 : ℝ) ^ (r + 1)) ^ 2
              = (2 : ℝ) ^ (2 * M - (r + 1 + (r + 1))) * (2 : ℝ) ^ (r + 1 + (r + 1)) := by
                congr 1; rw [sq, ← pow_add]
            _ = (2 : ℝ) ^ (2 * M) := by rw [← pow_add]; congr 1; omega
        linarith
    -- Second moment bound: ∑ x, (Nmid x)² ≤ ∑ x, Nmid x + (∑ x, Nmid x)² / N
    have hEN2 : ∑ x : Ω, (Nmid x) ^ 2 ≤
        (∑ x : Ω, Nmid x) + (∑ x : Ω, Nmid x) ^ 2 / N := by
      have hexp : ∑ x : Ω, (Nmid x) ^ 2 =
          ∑ i ∈ Imid, ∑ j ∈ Imid, ((B_at i ∩ B_at j).card : ℝ) := by
        have hpt : ∀ x : Ω, (Nmid x) ^ 2 =
            ∑ i ∈ Imid, ∑ j ∈ Imid, if x ∈ B_at i ∩ B_at j then (1 : ℝ) else 0 := by
          intro x
          dsimp only [Nmid]
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hi : x ∈ B_at i <;> by_cases hj : x ∈ B_at j <;> simp [hi, hj]
        simp_rw [hpt]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_boole]
        congr 1; congr 1; ext x; simp
      rw [hexp]
      have hsplit : ∑ i ∈ Imid, ∑ j ∈ Imid, ((B_at i ∩ B_at j).card : ℝ) =
          (∑ i ∈ Imid, ((B_at i).card : ℝ)) +
          ∑ i ∈ Imid, ∑ j ∈ Imid, (if i = j then (0 : ℝ) else ((B_at i ∩ B_at j).card : ℝ)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [← Finset.sum_erase_add _ _ hi]
        have h0 : ∑ j ∈ Imid, (if i = j then (0 : ℝ) else ((B_at i ∩ B_at j).card : ℝ)) =
            ∑ j ∈ Imid.erase i, ((B_at i ∩ B_at j).card : ℝ) := by
          rw [← Finset.sum_erase_add _ _ hi]
          simp only [↓reduceIte, add_zero]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hne : i ≠ j := (Finset.ne_of_mem_erase hj).symm
          simp [hne]
        rw [h0, Finset.inter_self]; ring
      rw [hsplit]
      have hdiag : ∑ i ∈ Imid, ((B_at i).card : ℝ) = ∑ x : Ω, Nmid x := by
        rw [hEN]
        have hcongr : ∑ i ∈ Imid, ((B_at i).card : ℝ) =
            ∑ _i ∈ Imid, (2 : ℝ) ^ (2 * M - (r + 1)) :=
          Finset.sum_congr rfl fun i hi => by
            rw [hcard_Bat i (hImid_sub i hi).1 (hImid_sub i hi).2]; norm_cast
        rw [hcongr, Finset.sum_const, nsmul_eq_mul]
      have hoff : ∑ i ∈ Imid, ∑ j ∈ Imid,
            (if i = j then (0 : ℝ) else ((B_at i ∩ B_at j).card : ℝ)) ≤
          (∑ x : Ω, Nmid x) ^ 2 / N := by
        calc ∑ i ∈ Imid, ∑ j ∈ Imid,
                (if i = j then (0 : ℝ) else ((B_at i ∩ B_at j).card : ℝ))
            ≤ ∑ _i ∈ Imid, ∑ _j ∈ Imid, (2 : ℝ) ^ (2 * M) / ((2 : ℝ) ^ (r + 1)) ^ 2 := by
              refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_
              split_ifs with hij
              · positivity
              · exact hpair_le i hi j hj hij
          _ = ((Imid.card : ℝ) * (2 : ℝ) ^ (2 * M - (r + 1))) ^ 2 / N := by
              simp only [Finset.sum_const, nsmul_eq_mul, hN_eq]
              have hpow : (2 : ℝ) ^ (2 * M - (r + 1)) * (2 : ℝ) ^ (r + 1) = (2 : ℝ) ^ (2 * M) := by
                rw [← pow_add]; congr 1; omega
              have hne : (2 : ℝ) ^ (r + 1) ≠ 0 := by positivity
              have hne2 : (2 : ℝ) ^ (2 * M) ≠ 0 := by positivity
              have hdiv : (2 : ℝ) ^ (2 * M - (r + 1)) = (2 : ℝ) ^ (2 * M) / (2 : ℝ) ^ (r + 1) :=
                eq_div_of_mul_eq hne hpow
              rw [hdiv]; field_simp [hne, hne2]
          _ = (∑ x : Ω, Nmid x) ^ 2 / N := by rw [hEN]
      linarith
    -- Paley–Zygmund via Cauchy–Schwarz on B (since Nmid x = 0 outside B!)
    have hsupp : ∀ x : Ω, x ∉ B → Nmid x = 0 := by
      intro x hx
      dsimp only [Nmid]
      refine Finset.sum_eq_zero fun j hj => ?_
      have hnot : x ∉ B_at j := fun hmem => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, ⟨j, hj, hmem⟩⟩)
      simp [hnot]
    have hcs_B : (∑ x : Ω, Nmid x) ^ 2 ≤ (B.card : ℝ) * ∑ x : Ω, (Nmid x) ^ 2 := by
      have hsum_B : ∑ x : Ω, Nmid x = ∑ x ∈ B, Nmid x := by
        rw [← Finset.sum_subset (Finset.subset_univ B)]
        intro x _ hx; exact hsupp x hx
      have hsq_B : ∑ x ∈ B, (Nmid x) ^ 2 ≤ ∑ x : Ω, (Nmid x) ^ 2 :=
        Finset.sum_le_univ_sum_of_nonneg fun x => sq_nonneg _
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq B (fun _ => (1 : ℝ)) Nmid
      simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
      rw [hsum_B]
      exact hcs.trans (mul_le_mul_of_nonneg_left hsq_B (Nat.cast_nonneg _))
    -- Compute λ = (∑ x, Nmid x) / N ≥ 1 / 16
    set lam : ℝ := (∑ x : Ω, Nmid x) / N
    have hlam_ge : (1 / 16 : ℝ) ≤ lam := by
      dsimp only [lam]
      rw [hEN, hN_eq]
      have hImid_c : M / 2 ≤ Imid.card := by
        dsimp only [Imid]; rw [Nat.card_Icc]; omega
      have hpow : (2 : ℝ) ^ (2 * M - (r + 1)) / (2 : ℝ) ^ (2 * M) = 1 / (2 : ℝ) ^ (r + 1) := by
        have h1 : (2 : ℝ) ^ (2 * M) = (2 : ℝ) ^ (2 * M - (r + 1)) * (2 : ℝ) ^ (r + 1) := by
          rw [← pow_add]; congr 1; omega
        rw [h1]; field_simp
      have hrew : (Imid.card : ℝ) * (2 : ℝ) ^ (2 * M - (r + 1)) / (2 : ℝ) ^ (2 * M) =
          (Imid.card : ℝ) / (2 : ℝ) ^ (r + 1) := by
        rw [mul_div_assoc, hpow]; ring
      rw [hrew, le_div_iff₀ (by positivity)]
      have h2rp1 : (2 : ℝ) ^ (r + 1) ≤ 8 * (M : ℝ) := by
        have : 2 ^ (r + 1) ≤ 8 * M := by rw [pow_succ']; omega
        exact_mod_cast this
      have hMhalf : (M : ℝ) / 2 ≤ (Imid.card : ℝ) := by
        have h1 : M - 1 ≤ 2 * Imid.card := by omega
        -- Actually M / 2 + 1? Wait: if M is odd, M / 2 = (M - 1) / 2; check Imid.card directly!
        -- Imid = Icc (M/2) (3M/2 - r). Card = (3M/2 - r) - M/2 + 1 ≥ M - r ≥ M/2!
        have h2 : M ≤ 2 * Imid.card := by dsimp only [Imid]; rw [Nat.card_Icc]; omega
        have h2' : (M : ℝ) ≤ 2 * (Imid.card : ℝ) := by exact_mod_cast h2
        linarith
      linarith
    have hlam_pos : 0 < lam := by linarith
    have hpz : lam ^ 2 ≤ ((B.card : ℝ) / N) * (lam + lam ^ 2) := by
      have h1 : (∑ x : Ω, Nmid x) ^ 2 / N ^ 2 ≤
          ((B.card : ℝ) / N) * ((∑ x : Ω, Nmid x) / N + (∑ x : Ω, Nmid x) ^ 2 / N ^ 2) := by
        have hstep := hcs_B.trans (mul_le_mul_of_nonneg_left hEN2 (Nat.cast_nonneg _))
        have hdiv := div_le_div_of_nonneg_right hstep (sq_nonneg N)
        have hl : (B.card : ℝ) * ((∑ x : Ω, Nmid x) + (∑ x : Ω, Nmid x) ^ 2 / N) / N ^ 2 =
            ((B.card : ℝ) / N) * ((∑ x : Ω, Nmid x) / N + (∑ x : Ω, Nmid x) ^ 2 / N ^ 2) := by
          field_simp [hN_pos.ne']
        rwa [hl] at hdiv
      dsimp only [lam]
      simpa [div_pow] using h1
    have hB_ge_lam : lam / (1 + lam) ≤ (B.card : ℝ) / N := by
      rw [div_le_iff₀ (by linarith)]
      have h1 : lam * ((B.card : ℝ) / N * (1 + lam)) = ((B.card : ℝ) / N) * (lam + lam ^ 2) := by ring
      nlinarith
    have h17 : (1 / 17 : ℝ) ≤ lam / (1 + lam) := by
      rw [le_div_iff₀ (by linarith)]; linarith
    linarith
  -- 3. Combine A and B via two_event_var_ge!
  have hAB_pos : 0 < (A.card : ℝ) + (B.card : ℝ) := by
    have hA_p : 0 < (A.card : ℝ) := by
      have : (1 / 2 : ℝ) * N ≤ (A.card : ℝ) := (le_div_iff₀ hN_pos).mp hA_card
      linarith
    linarith [Nat.cast_nonneg (α := ℝ) B.card]
  have hvar := two_event_var_ge (runDist M r) A B (a := (M : ℝ) / 2) (b := (3 / 4 : ℝ) * (M : ℝ))
    (by linarith [Nat.cast_nonneg (α := ℝ) M]) hval_A hval_B hdisj hAB_pos
  set pA : ℝ := (A.card : ℝ) / N
  set pB : ℝ := (B.card : ℝ) / N
  have hpA_pos : 0 < pA := by linarith
  have hpB_pos : 0 < pB := by linarith
  -- Monotonicity of harmonic mean: 1 / (1/pA + 1/pB) ≥ 1 / (2 + 17) = 1 / 19!
  have hharm : (1 / 19 : ℝ) ≤ pA * pB / (pA + pB) := by
    rw [le_div_iff₀ (by linarith)]
    have h1 : 2 * pA ≥ 1 := by linarith
    have h2 : 17 * pB ≥ 1 := by linarith
    nlinarith
  have hdiff : ((3 / 4 : ℝ) * (M : ℝ) - (M : ℝ) / 2) ^ 2 = (M : ℝ) ^ 2 / 16 := by ring
  have hfinal : (M : ℝ) ^ 2 / 304 ≤ (pA * pB / (pA + pB)) * ((3 / 4 : ℝ) * (M : ℝ) - (M : ℝ) / 2) ^ 2 := by
    rw [hdiff]
    have hnn : 0 ≤ (M : ℝ) ^ 2 / 16 := by positivity
    nlinarith
  exact hfinal.trans hvar

end ShiftLipschitzBarrier

end ExpanderCutoff
