module

public import MassGap.Final
public import MassGap.PlaquetteDecay.MassGapScaling

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped Topology
open Filter MeasureTheory Set
open Gromov.Quantum YMMassGap.ContinuumTarget

namespace YMMassGap.PlaquetteDecay

theorem final_mass_gap_of_total_discrete_rate
    {g : Gauge} {R : Reference g} (Q : Theory R)
    {P : Set Q.H} (hd : Dense (Submodule.span ℂ P : Set Q.H))
    {δ : ℝ} (hδ : 0 < δ)
    (hprobe : ∀ x ∈ P, ∃ (a r C : ℝ), 0 < a ∧ 0 < r ∧ r < 1 ∧ 0 ≤ C ∧
      δ ≤ -Real.log r / a ∧
      ∀ k : ℕ, (inner ℂ (Q.sector.center x) (Q.sector.T ((k : ℝ) * a) (Q.sector.center x))).re ≤
        C * r ^ k) :
    ∃ m : ℝ, YMMassGap.Final.AtMass Q m ∧ δ ≤ m := by
  have hgap : Q.sector.HasGap δ := by
    refine (Q.sector.gap_iff_total hd).mpr ⟨hδ, fun x hx => ?_⟩
    obtain ⟨a, r, C, ha, hr0, _hr1, hC0, hrate, hbd⟩ := hprobe x hx
    refine ⟨C, fun R₀ => ?_⟩
    obtain ⟨k, hk⟩ := exists_nat_ge (max (R₀ / a) 0)
    refine ⟨(k : ℝ) * a, ?_, ?_⟩
    · have hk1 : R₀ / a ≤ (k : ℝ) := (le_max_left _ _).trans hk
      exact (div_le_iff₀ ha).mp hk1
    · have hpow : r ^ k ≤ Real.exp (-δ * ((k : ℝ) * a)) := by
        have hr_eq : r ^ k = Real.exp ((k : ℝ) * Real.log r) := by
          rw [Real.exp_natCast_mul, Real.exp_log hr0]
        rw [hr_eq]
        refine Real.exp_le_exp.mpr ?_
        have hmul : δ * a ≤ -Real.log r := (le_div_iff₀ ha).mp hrate
        have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        nlinarith
      calc (inner ℂ (Q.sector.center x) (Q.sector.T ((k : ℝ) * a) (Q.sector.center x))).re
          ≤ C * r ^ k := hbd k
        _ ≤ C * Real.exp (-δ * ((k : ℝ) * a)) := mul_le_mul_of_nonneg_left hpow hC0
        _ = Real.exp (-δ * ((k : ℝ) * a)) * C := mul_comm _ _
  exact YMMassGap.Final.lower_bound Q (Q.sector.gap_iff_open.mp hgap)

theorem final_mass_gap_of_total_lattice_propagated_susceptibility
    {g : Gauge} {R : Reference g} (Q : Theory R)
    {P : Set Q.H} (hd : Dense (Submodule.span ℂ P : Set Q.H))
    {δ : ℝ} (hδ : 0 < δ)
    (hlattice : ∀ x ∈ P, ∃ A : ℝ, 0 ≤ A ∧ ∀ R₀ : ℝ, ∃ t : ℝ, max R₀ 0 ≤ t ∧
      ∃ (H_lat : ℕ → Type)
        (_ : ∀ n, NormedAddCommGroup (H_lat n))
        (_ : ∀ n, InnerProductSpace ℝ (H_lat n))
        (T_lat : ∀ n, H_lat n →L[ℝ] H_lat n)
        (Ω_lat : ∀ n, H_lat n)
        (ψ_lat : ∀ n, H_lat n)
        (a_lat C_lat : ℕ → ℝ) (b_lat N_lat k_lat : ℕ → ℕ),
        (∀ n, Transfer.Block (T_lat n) (Ω_lat n)) ∧
        (∀ n, ‖ψ_lat n‖ ^ 2 ≤ A) ∧
        (∀ n, 0 < a_lat n) ∧
        (∀ n, 0 < b_lat n) ∧
        (∀ n, 0 < N_lat n) ∧
        (∀ n, 0 < C_lat n) ∧
        (∀ n, C_lat n < 2 * (N_lat n : ℝ)) ∧
        (∀ n, ∃ᶠ w : ℕ in atTop,
          ∑ j ∈ Finset.range (2 * (b_lat n * N_lat n) + 1),
            inner ℝ ((T_lat n)^[w] (ψ_lat n)) ((T_lat n)^[j] ((T_lat n)^[w] (ψ_lat n))) ≤
            C_lat n * (b_lat n : ℝ) * ‖(T_lat n)^[w] (ψ_lat n)‖ ^ 2) ∧
        (∀ n, δ ≤ -Real.log ((C_lat n / (2 * (N_lat n : ℝ))) ^
            (1 / ((2 * (b_lat n * N_lat n) : ℕ) : ℝ))) / a_lat n) ∧
        Tendsto (fun n : ℕ => (k_lat n : ℝ) * a_lat n) atTop (𝓝 t) ∧
        Tendsto (fun n : ℕ => inner ℝ (ψ_lat n) ((T_lat n)^[k_lat n] (ψ_lat n))) atTop
          (𝓝 ((inner ℂ (Q.sector.center x) (Q.sector.T t (Q.sector.center x))).re))) :
    ∃ m : ℝ, YMMassGap.Final.AtMass Q m ∧ δ ≤ m := by
  have hgap : Q.sector.HasGap δ := by
    refine (Q.sector.gap_iff_total hd).mpr ⟨hδ, fun x hx => ?_⟩
    obtain ⟨A, hA0, hR⟩ := hlattice x hx
    refine ⟨A, fun R₀ => ?_⟩
    obtain ⟨t, ht, H_lat, _, _, T_lat, Ω_lat, ψ_lat, a_lat, C_lat, b_lat, N_lat, k_lat,
      hB, hnorm, ha, hb, hN, hCpos, hClt, hprop, hrate, htime, hcorr⟩ := hR R₀
    refine ⟨t, (le_max_left _ _).trans ht, ?_⟩
    have hupper : ∀ n : ℕ, inner ℝ (ψ_lat n) ((T_lat n)^[k_lat n] (ψ_lat n)) ≤
        Real.exp (-δ * ((k_lat n : ℝ) * a_lat n)) * A := fun n => by
      obtain ⟨ν, hν_fin, _, hν_mom⟩ := exists_spectralMeasure (hB n) (ψ_lat n)
      have hr_le : rEdge ν ≤ (C_lat n / (2 * (N_lat n : ℝ))) ^
          (1 / ((2 * (b_lat n * N_lat n) : ℕ) : ℝ)) :=
        (rEdge_le_of_propagated_finite_block (hB n) (hb n) (hN n) (hCpos n).le (hClt n)
          (hprop n) hν_mom).1
      set r_n : ℝ := (C_lat n / (2 * (N_lat n : ℝ))) ^ (1 / ((2 * (b_lat n * N_lat n) : ℕ) : ℝ))
      have hr_pos : 0 < r_n :=
        Real.rpow_pos_of_pos (div_pos (hCpos n) (by have := hN n; positivity)) _
      have hmom0 : moment ν 0 = ‖ψ_lat n‖ ^ 2 := by
        rw [hν_mom 0, Function.iterate_zero_apply, real_inner_self_eq_norm_sq]
      have hmom_le : moment ν (k_lat n) ≤ (rEdge ν) ^ (k_lat n) * ‖ψ_lat n‖ ^ 2 := by
        rw [← hmom0]; exact moment_le_rEdge_pow (k_lat n)
      have hpow_le : (rEdge ν) ^ (k_lat n) ≤ Real.exp (-δ * ((k_lat n : ℝ) * a_lat n)) := by
        have h1 : (rEdge ν) ^ (k_lat n) ≤ r_n ^ (k_lat n) :=
          pow_le_pow_left₀ (rEdge_nonneg ν) hr_le _
        have h2 : r_n ^ (k_lat n) = Real.exp ((k_lat n : ℝ) * Real.log r_n) := by
          rw [Real.exp_natCast_mul, Real.exp_log hr_pos]
        refine h1.trans ?_
        rw [h2]
        refine Real.exp_le_exp.mpr ?_
        have hmul : δ * a_lat n ≤ -Real.log r_n := (le_div_iff₀ (ha n)).mp (hrate n)
        have hk_nn : (0 : ℝ) ≤ (k_lat n : ℝ) := Nat.cast_nonneg _
        nlinarith
      rw [← hν_mom (k_lat n)]
      calc moment ν (k_lat n)
          ≤ (rEdge ν) ^ (k_lat n) * ‖ψ_lat n‖ ^ 2 := hmom_le
        _ ≤ Real.exp (-δ * ((k_lat n : ℝ) * a_lat n)) * A :=
          mul_le_mul hpow_le (hnorm n) (sq_nonneg _) (Real.exp_pos _).le
    have hrhs : Tendsto (fun n : ℕ => Real.exp (-δ * ((k_lat n : ℝ) * a_lat n)) * A)
        atTop (𝓝 (Real.exp (-δ * t) * A)) :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul continuous_const).tendsto t
        |>.comp htime
    exact le_of_tendsto_of_tendsto hcorr hrhs (Eventually.of_forall hupper)
  exact YMMassGap.Final.lower_bound Q (Q.sector.gap_iff_open.mp hgap)

end YMMassGap.PlaquetteDecay
end
