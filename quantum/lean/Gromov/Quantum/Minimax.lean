module

public import Gromov.Quantum.Recovery
public import Mathlib.Analysis.Normed.Module.HahnBanach

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Gromov.Quantum.Minimax
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder
open LinearMap

variable {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

section Exact
variable [AddCommGroup Y] [Module ℝ Y] (A : V →ₗ[ℝ] Y) (E : V →L[ℝ] ℝ)

def radius : ℝ := ‖E.comp A.ker.subtypeL‖

theorem lower (d : Y → ℝ) (M : ℝ)
    (h : ∀ x : V, ‖x‖ ≤ 1 → |E x - d (A x)| ≤ M) :
    radius A E ≤ M := by
  have hm := (abs_nonneg _).trans (h 0 (by simp))
  apply ContinuousLinearMap.opNorm_le_of_unit_norm hm
  intro x hx
  have he : A x.val = 0 := x.property
  have hp := h x.val hx.le
  have hn := h (-x.val) (by rw [norm_neg]; exact hx.le)
  rw [he, abs_le] at hp
  rw [map_neg, map_neg, he, neg_zero, abs_le] at hn
  change ‖E x.val‖ ≤ M
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith

theorem optimal :
    ∃ B : Y →ₗ[ℝ] ℝ, ∀ x : V, ‖x‖ ≤ 1 → |E x - B (A x)| ≤ radius A E := by
  obtain ⟨g, hg, hn⟩ := exists_extension_norm_eq A.ker (E.comp A.ker.subtypeL)
  have hk : A.ker ≤ ker (E.toLinearMap - g.toLinearMap) := by
    intro x hx
    apply mem_ker.mpr
    exact sub_eq_zero.mpr (hg ⟨x, hx⟩).symm
  obtain ⟨B, hb⟩ := (factor A _).mp hk
  refine ⟨B, fun x hx => ?_⟩
  have he : B (A x) = E x - g x := LinearMap.congr_fun hb x
  rw [he, sub_sub_cancel, ← Real.norm_eq_abs]
  exact (g.le_of_opNorm_le_of_le hn.le hx).trans (mul_one _).le

theorem minimax (M : ℝ) :
    (∃ d : Y → ℝ, ∀ x : V, ‖x‖ ≤ 1 → |E x - d (A x)| ≤ M) ↔ radius A E ≤ M := by
  constructor
  · rintro ⟨d, hd⟩
    exact lower A E d M hd
  intro hm
  obtain ⟨B, hb⟩ := optimal A E
  exact ⟨B, fun x hx => (hb x hx).trans hm⟩

end Exact

variable [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable (A : V →ₗ[ℝ] Y) (E : V →L[ℝ] ℝ) (r ε : ℝ)

def noisyMap : V × Y →ₗ[ℝ] Y :=
  A.comp (r • LinearMap.fst ℝ V Y) + ε • LinearMap.snd ℝ V Y

def noisyTarget (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y] : V × Y →L[ℝ] ℝ :=
  E.comp (r • ContinuousLinearMap.fst ℝ V Y)

def noisyRadius : ℝ := radius (noisyMap A r ε) (noisyTarget E r Y)

private theorem scale_ball {s : ℝ} (hs : 0 ≤ s) {x : V} (hx : ‖x‖ ≤ 1) : ‖s • x‖ ≤ s := by
  rw [norm_smul, Real.norm_of_nonneg hs]
  exact mul_le_of_le_one_right hs hx

private theorem unscale_ball {s : ℝ} (hs : 0 ≤ s) {x : V} (hx : ‖x‖ ≤ s) :
    ∃ z : V, ‖z‖ ≤ 1 ∧ s • z = x := by
  rcases hs.eq_or_lt with he | hp
  · subst s
    exact ⟨0, by simp, by simp [norm_le_zero_iff.mp hx]⟩
  refine ⟨s⁻¹ • x, ?_, smul_inv_smul₀ hp.ne' _⟩
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  exact (inv_mul_le_iff₀ hp).mpr (by simpa using hx)

theorem noisy_minimax (hr : 0 ≤ r) (hε : 0 ≤ ε) :
    (∃ B : Y →ₗ[ℝ] ℝ, ∀ x : V, ‖x‖ ≤ r → ∀ w : Y, ‖w‖ ≤ ε →
      |E x - B (A x + w)| ≤ noisyRadius A E r ε) ∧
    ∀ (d : Y → ℝ) (M : ℝ),
      (∀ x : V, ‖x‖ ≤ r → ∀ w : Y, ‖w‖ ≤ ε → |E x - d (A x + w)| ≤ M) →
      noisyRadius A E r ε ≤ M := by
  constructor
  · obtain ⟨B, hb⟩ := optimal (noisyMap A r ε) (noisyTarget E r Y)
    refine ⟨B, fun x hx w hw => ?_⟩
    obtain ⟨z, hz, rfl⟩ := unscale_ball hr hx
    obtain ⟨u, hu, rfl⟩ := unscale_ball hε hw
    exact hb (z, u) (max_le hz hu)
  intro d M hd
  apply lower (noisyMap A r ε) (noisyTarget E r Y) d
  intro z hz
  rw [Prod.norm_def, max_le_iff] at hz
  exact hd _ (scale_ball hr hz.1) _ (scale_ball hε hz.2)

theorem noisyRadius_le_iff (hr : 0 ≤ r) (hε : 0 ≤ ε) (M : ℝ) :
    noisyRadius A E r ε ≤ M ↔
      ∀ x : V, ‖x‖ ≤ r → ‖A x‖ ≤ ε → |E x| ≤ M := by
  constructor
  · intro hm x hx ha
    obtain ⟨B, hb⟩ := (noisy_minimax A E r ε hr hε).1
    have h := hb x hx (-(A x)) (by rwa [norm_neg])
    rw [add_neg_cancel, map_zero, sub_zero] at h
    exact h.trans hm
  intro h
  have hm := (abs_nonneg _).trans (h 0 (by simpa using hr) (by simpa using hε))
  apply ContinuousLinearMap.opNorm_le_of_unit_norm hm
  intro z hz
  have hnorm : ‖z.val.1‖ ≤ 1 ∧ ‖z.val.2‖ ≤ 1 := max_le_iff.mp hz.le
  have he : A (r • z.val.1) + ε • z.val.2 = 0 := z.property
  change ‖E (r • z.val.1)‖ ≤ M
  rw [Real.norm_eq_abs]
  apply h _ (scale_ball hr hnorm.1)
  rw [eq_neg_of_add_eq_zero_left he, norm_neg]
  exact scale_ball hε hnorm.2

section Quantum
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ρ : Mat ι}

theorem state_minimax (hρ : State ρ) (hr : 0 ≤ r) (hε : 0 ≤ ε)
    (hmargin : algebraMap ℝ (Mat ι) r ≤ ρ)
    (L : Variation ι →ₗ[ℝ] Y) (H : Mat ι) :
    let R := noisyRadius (V := ↥(Variation ι)) (Y := Y) L
      (LinearMap.toContinuousLinearMap (E := ↥(Variation ι)) (readout H)) r ε
    (∃ B : Y →ₗ[ℝ] ℝ, ∀ x : Variation ι, ‖x‖ ≤ r →
      State (ρ + matrix ι x) ∧ ∀ w : Y, ‖w‖ ≤ ε →
        |(H * (ρ + matrix ι x)).trace.re - ((H * ρ).trace.re + B (L x + w))| ≤ R) ∧
    ∀ (d : Y → ℝ) (M : ℝ),
      (∀ x : Variation ι, ‖x‖ ≤ r → State (ρ + matrix ι x) →
        ∀ w : Y, ‖w‖ ≤ ε → |(H * (ρ + matrix ι x)).trace.re - d (L x + w)| ≤ M) →
      R ≤ M := by
  obtain ⟨⟨B, hb⟩, hlo⟩ := noisy_minimax (V := ↥(Variation ι)) (Y := Y) L
    (LinearMap.toContinuousLinearMap (E := ↥(Variation ι)) (readout H)) r ε hr hε
  constructor
  · refine ⟨B, fun x hx => ⟨state_ball hρ hmargin hx, fun w hw => ?_⟩⟩
    rw [expectation, add_sub_add_left_eq_sub]
    exact hb x hx w hw
  intro d M hd
  apply hlo (fun y => d y - (H * ρ).trace.re)
  intro x hx w hw
  have e := hd x hx (state_ball hρ hmargin hx) w hw
  rw [expectation] at e
  change |readout H x - (d (L x + w) - (H * ρ).trace.re)| ≤ M
  rw [sub_sub_eq_add_sub, add_comm]
  exact e

end Quantum

end Gromov.Quantum.Minimax
