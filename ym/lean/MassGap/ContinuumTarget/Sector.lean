module

public import MassGap.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology
open Gromov.Physics

namespace YMMassGap.ContinuumTarget

abbrev X := Vec 4
abbrev Index := Fin 4

def sign (i : Index) : ℝ := if i = 0 then 1 else -1

def mink (p a : X) : ℝ := ∑ i, sign i * p i * a i

def Forward (p : X) : Prop := 0 ≤ p 0 ∧ 0 ≤ mink p p

structure Sector (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] where
  Ω : H
  unit : ‖Ω‖ = 1
  U : X → (H ≃ₗᵢ[ℂ] H)
  u_zero : ∀ x, U 0 x = x
  u_add : ∀ a b x, U (a + b) x = U a (U b x)
  u_cont : ∀ x, Continuous (fun a => U a x)
  u_vac : ∀ a, U a Ω = Ω
  law : H → Measure X
  finite : ∀ x, IsFiniteMeasure (law x)
  cone : ∀ x, ∀ᵐ p ∂law x, Forward p
  atom : ∀ x, (law x).real {p | p 0 = 0} = ‖inner ℂ Ω x‖ ^ 2
  fourier : ∀ x a, inner ℂ x (U a x) =
    ∫ p, Complex.exp (Complex.I * (mink p a : ℂ)) ∂law x
  T : ℝ → H →L[ℂ] H
  t_zero : T 0 = ContinuousLinearMap.id ℂ H
  t_add : ∀ {s t : ℝ}, 0 ≤ s → 0 ≤ t → T (s + t) = (T s).comp (T t)
  t_cont : ∀ x, ContinuousOn (fun t => T t x) (Ici 0)
  t_vac : ∀ {t : ℝ}, 0 ≤ t → T t Ω = Ω
  t_symm : ∀ {t : ℝ}, 0 ≤ t → ∀ x y, inner ℂ (T t x) y = inner ℂ x (T t y)
  laplace : ∀ x {t : ℝ}, 0 ≤ t → (inner ℂ x (T t x)).re =
    ∫ p, Real.exp (-p 0 * t) ∂law x

namespace Sector
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (S : Sector H) {Δ : ℝ} {x : H}

def HasGap (Δ : ℝ) : Prop :=
  0 < Δ ∧ ∀ x, inner ℂ S.Ω x = 0 → ∀ᵐ p ∂S.law x, Δ ≤ p 0

def Decay (Δ : ℝ) : Prop :=
  0 < Δ ∧ ∀ t : ℝ, 0 ≤ t → ∀ x, inner ℂ S.Ω x = 0 →
    (inner ℂ x (S.T t x)).re ≤ Real.exp (-Δ * t) * ‖x‖^2

def Sparse (x : H) (Δ : ℝ) : Prop :=
  ∃ C : ℝ, ∀ R : ℝ, ∃ t : ℝ, R ≤ t ∧
    (inner ℂ x (S.T t x)).re ≤ Real.exp (-Δ * t) * C

theorem mass (x : H) : (S.law x).real univ = ‖x‖^2 := by
  have he := S.laplace x (le_refl (0:ℝ))
  have hs : (inner ℂ x x).re = ‖x‖^2 := inner_self_eq_norm_sq (𝕜 := ℂ) x
  simpa only [S.t_zero, ContinuousLinearMap.id_apply, hs, mul_zero, Real.exp_zero,
    integral_const, smul_eq_mul, mul_one] using he.symm

theorem no_extra_zero (hx : inner ℂ S.Ω x = 0) : ∀ᵐ p ∂S.law x, 0 < p 0 := by
  have := S.finite x
  have ha : (S.law x).real {p | p 0 = 0} = 0 := by simp [S.atom, hx]
  have hb : ∀ᵐ p ∂S.law x, p 0 ≠ 0 := by
    simpa [ae_iff] using ((measureReal_eq_zero_iff (by finiteness)).mp ha)
  filter_upwards [S.cone x, hb] with p hp hn using hp.1.lt_of_ne (Ne.symm hn)

theorem integrable (x : H) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun p : X => Real.exp (-p 0 * t)) (S.law x) := by
  have := S.finite x
  refine (integrable_const (1:ℝ)).mono' (show Continuous (fun p : X => Real.exp (-p 0 * t)) by fun_prop).aestronglyMeasurable ?_
  filter_upwards [S.cone x] with p hp
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hp.1) ht

theorem decay_of_support (h : ∀ᵐ p ∂S.law x, Δ ≤ p 0) {t : ℝ} (ht : 0 ≤ t) :
    (inner ℂ x (S.T t x)).re ≤ Real.exp (-Δ * t) * ‖x‖^2 := by
  have := S.finite x
  rw [S.laplace x ht]
  calc
    _ ≤ ∫ _p, Real.exp (-Δ*t) ∂S.law x := by
      refine integral_mono_ae (S.integrable x ht) (integrable_const _) ?_
      filter_upwards [h] with p hp
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hp) ht)
    _ = _ := by rw [integral_const, S.mass x, smul_eq_mul, mul_comm]

theorem support_of_sparse (h : S.Sparse x Δ) : ∀ᵐ p ∂S.law x, Δ ≤ p 0 := by
  have := S.finite x
  let f : X → ℝ := fun p => max (Δ - p 0) 0
  have hn : 0 ≤ᵐ[S.law x] f := Eventually.of_forall fun _ => le_max_right _ _
  have hi : Integrable f (S.law x) := by
    refine (integrable_const (max Δ 0)).mono' (show Continuous f by unfold f; fun_prop).aestronglyMeasurable ?_
    filter_upwards [S.cone x] with p hp
    rw [Real.norm_of_nonneg (show 0 ≤ f p from le_max_right _ _)]
    exact max_le_max (sub_le_self _ hp.1) le_rfl
  have hz : (∫ p, f p ∂S.law x) = 0 := by
    by_contra he
    have hp := lt_of_le_of_ne (integral_nonneg_of_ae hn) (Ne.symm he)
    obtain ⟨C,hC⟩ := h
    obtain ⟨t,ht,hu⟩ := hC (max 0 (C / (∫ p, f p ∂S.law x) + 1))
    have ht₀ := (le_max_left _ _).trans ht
    have hl := (div_lt_iff₀ hp).mp ((lt_add_one _).trans_le ((le_max_right _ _).trans ht))
    rw [S.laplace x ht₀] at hu
    apply hl.not_ge
    calc
      _ = ∫ p, t * f p ∂S.law x := (integral_const_mul t f).symm
      _ ≤ ∫ p, Real.exp (Δ*t) * Real.exp (-p 0 * t) ∂S.law x := by
        refine integral_mono_ae (hi.const_mul _) ((S.integrable x ht₀).const_mul _) ?_
        apply Eventually.of_forall
        intro p
        dsimp only
        rw [← Real.exp_add, show Δ*t + -p 0*t = t * (Δ - p 0) by ring]
        dsimp only [f]
        rw [mul_max_of_nonneg _ _ ht₀, mul_zero]
        exact max_le ((lt_add_one _).le.trans (Real.add_one_le_exp _)) (Real.exp_pos _).le
      _ ≤ Real.exp (Δ*t) * (Real.exp (-Δ*t) * C) := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left hu (Real.exp_pos _).le
      _ = C := by rw [← mul_assoc, ← Real.exp_add]; simp
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hn hi).mp hz] with p hp
  exact sub_nonpos.mp ((le_max_left (Δ - p 0) 0).trans (show f p = 0 from hp).le)

theorem gap_iff_decay : S.HasGap Δ ↔ S.Decay Δ := by
  refine ⟨fun h => ⟨h.1,fun _ ht x hx => S.decay_of_support (h.2 x hx) ht⟩,
    fun h => ⟨h.1,fun x hx => S.support_of_sparse ?_⟩⟩
  exact ⟨‖x‖^2,fun R => ⟨max 0 R,le_max_right _ _,h.2 _ (le_max_left _ _) x hx⟩⟩

end Sector
end YMMassGap.ContinuumTarget
