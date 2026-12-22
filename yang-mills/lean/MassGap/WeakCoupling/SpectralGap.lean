module

public import MassGap.WeakCoupling.RareCurvature
public import MassGap.WeakCoupling.PoissonDensity

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

open scoped BigOperators
open Set Filter Topology Real Finset MeasureTheory
open YMMassGap YMMassGap.ScaleAnomaly

namespace YMMassGap.WeakCoupling

variable {L T : ℕ} [NeZero L] [NeZero T]

lemma action_smooth (A : SmoothAction L T) : Smooth 4 A.S :=
  ⟨A.D1, A.h1, fun i => ⟨fun j => A.D2 j i, fun j => A.h2 j i, fun j =>
    ⟨fun k => A.D3 k j i, fun k => A.h3 k j i, fun k =>
      ⟨fun l => A.D4 l k j i, fun l => A.h4 l k j i, fun l => (A.h4 l k j i).2.1⟩⟩⟩⟩

lemma action_of_smooth {S : Config4 L T → ℝ} (hS : Smooth 4 S) : ∃ A : SmoothAction L T, A.S = S := by
  obtain ⟨D1, h1, s1⟩ := hS
  choose D2 h2 s2 using s1
  choose D3 h3 s3 using s2
  choose D4 h4 _ using s3
  exact ⟨⟨S, D1, fun i j => D2 j i, fun i j k => D3 k j i, fun i j k l => D4 l k j i, h1,
    fun i j => h2 j i, fun i j k => h3 k j i, fun i j k l => h4 l k j i,
    bracket_of_deriv h1 fun i j => h2 j i⟩, rfl⟩

lemma potential_of_smooth(A : SmoothAction L T) {u : Config4 L T → ℝ}
    {D1 : Direction L T → Config4 L T → ℝ} {D2 : Direction L T → Direction L T → Config4 L T → ℝ}
    (hu : Smooth 3 u) (h1 : ∀ i, HasLinkLeftDeriv i.1 i.2 u (D1 i))
    (h2 : ∀ i j, HasLinkLeftDeriv i.1 i.2 (D1 j) (D2 i j)) :
    ∃ P : Potential A (fun U => ∑ e, ∑ a, (-D2 (e, a) (e, a) U + A.D1 (e, a) U * D1 (e, a) U)) 0,
      P.D1 = D1 ∧ P.D2 = D2 := by
  obtain ⟨E1, E2, E3, e1, e2, e3, b1, b2⟩ := smooth_data hu
  obtain rfl : D1 = E1 := funext fun i => link_unique (h1 i) (e1 i)
  obtain rfl : D2 = E2 := funext fun i => funext fun j => link_unique (h2 i j) (e2 i j)
  exact ⟨⟨u, D1, D2, E3, h1, h2, e3, b1, fun i j k U => b2 k i j U, fun U => (sub_zero _).symm⟩,
    rfl, rfl⟩

theorem gap_of_potential_energy (A : SmoothAction L T) {κ : ℝ} (hκ : 0 < κ)
    (energy : ∀ (G : Config4 L T → ℝ) (P : Potential A G 0),
      κ * ∫ U, (∑ e, ∑ a, P.D1 (e, a) U ^ 2) * Real.exp (-A.S U) ∂configHaar4 L T ≤
        ∫ U, (∑ e, ∑ a, (-P.D2 (e, a) (e, a) U + A.D1 (e, a) U * P.D1 (e, a) U)) ^ 2 *
          Real.exp (-A.S U) ∂configHaar4 L T)
    {F : Config4 L T → ℝ} {XF : Link4 L T → Fin 3 → Config4 L T → ℝ}
    (hF : ∀ e a, HasLinkLeftDeriv e a F (XF e a)) :
    ∫ U, (F U - (∫ V, F V * Real.exp (-A.S V) ∂configHaar4 L T) /
        ∫ V, Real.exp (-A.S V) ∂configHaar4 L T) ^ 2 * Real.exp (-A.S U) ∂configHaar4 L T ≤
      (1 / κ) * ∫ U, (∑ e, ∑ a, XF e a U ^ 2) * Real.exp (-A.S U) ∂configHaar4 L T := by
  refine gap_of_smooth_energy (smooth_lower (action_smooth A)) A.h1 hκ (fun u D1 D2 hu h1 h2 => ?_) hF
  obtain ⟨P, p1, p2⟩ := potential_of_smooth A hu h1 h2
  have h := energy _ P
  rw [p1, p2] at h
  have e1 : ∀ U, ∑ i, D1 i U ^ 2 = ∑ e, ∑ a, D1 (e, a) U ^ 2 := fun U =>
    Fintype.sum_prod_type (f := fun i : Direction L T => D1 i U ^ 2)
  have e2 : ∀ U, ∑ i, (-D2 i i U + A.D1 i U * D1 i U) =
      ∑ e, ∑ a, (-D2 (e, a) (e, a) U + A.D1 (e, a) U * D1 (e, a) U) := fun U =>
    Fintype.sum_prod_type (f := fun i : Direction L T => -D2 i i U + A.D1 i U * D1 i U)
  simp_rw [e1, e2]
  exact h

theorem rare_curvature_mean_gap (A : SmoothAction L T) (c : ℝ) {F : Config4 L T → ℝ}
    {XF : Link4 L T → Fin 3 → Config4 L T → ℝ} (hF : ∀ e a, HasLinkLeftDeriv e a F (XF e a))
    {ρ σ δ : ℝ} (h1 : δ < 1) (hσ : σ < ρ)
    {N : Direction L T → Config4 L T → ℝ} (cN : ∀ j, Continuous (N j))
    (curved : ∀ U v, ρ * ∑ i, v i ^ 2 - ∑ j, N j U * v j ^ 2 ≤ keptCurvature A c δ U v)
    (control : ∀ (j : Direction L T) (f : Config4 L T → ℝ) (Df : Direction L T → Config4 L T → ℝ),
      (∀ i, HasLinkLeftDeriv i.1 i.2 f (Df i)) →
      ∫ U, N j U * f U ^ 2 * Real.exp (-A.S U) ∂configHaar4 L T ≤
        δ * ∫ U, (∑ i, Df i U ^ 2) * Real.exp (-A.S U) ∂configHaar4 L T +
          σ * ∫ U, f U ^ 2 * Real.exp (-A.S U) ∂configHaar4 L T) :
    ∫ U, (F U - (∫ V, F V * Real.exp (-A.S V) ∂configHaar4 L T) /
        ∫ V, Real.exp (-A.S V) ∂configHaar4 L T) ^ 2 * Real.exp (-A.S U) ∂configHaar4 L T ≤
      (1 / (ρ - σ)) * ∫ U, (∑ e, ∑ a, XF e a U ^ 2) * Real.exp (-A.S U) ∂configHaar4 L T :=
  gap_of_potential_energy A (sub_pos.mpr hσ)
    (fun _ P => rare_curvature_energy A c h1 P cN curved control) hF

theorem explicit_mean_gap (A : SmoothAction L T) (c : ℝ) {F : Config4 L T → ℝ}
    {XF : Link4 L T → Fin 3 → Config4 L T → ℝ} (hF : ∀ e a, HasLinkLeftDeriv e a F (XF e a))
    {ρ : ℝ} (hρ : 0 < ρ) (curved : ∀ U v, ρ * ∑ i, v i ^ 2 ≤ A.curvature c U v) :
    ∫ U, (F U - (∫ V, F V * Real.exp (-A.S V) ∂configHaar4 L T) /
        ∫ V, Real.exp (-A.S V) ∂configHaar4 L T) ^ 2 * Real.exp (-A.S U) ∂configHaar4 L T ≤
      (1 / ρ) * ∫ U, (∑ e, ∑ a, XF e a U ^ 2) * Real.exp (-A.S U) ∂configHaar4 L T := by
  have h := rare_curvature_mean_gap A c hF (δ := 0) zero_lt_one hρ (N := fun _ _ => 0)
    (fun _ => continuous_const) (fun U v => by
      have q := curved U v
      unfold keptCurvature
      simpa using q) (fun j f Df _ => by simp)
  rwa [sub_zero] at h

end YMMassGap.WeakCoupling
