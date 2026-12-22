module

public import Gromov.Quantum.Interactions.Decay
public import Gromov.Quantum.Interactions.Mirror
public import Gromov.Quantum.Interactions.Static
public import Gromov.Quantum.Interactions.Strip
public import Gromov.Quantum.Interactions.StripMoments
public import Gromov.Physics.Einstein.SharpCost.Nonlinear
public import Mathlib.Analysis.InnerProductSpace.Calculus

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
open scoped RealInnerProductSpace
open Finset
namespace Gromov.Quantum.Interactions

section Response

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {L : H →ₗ[ℝ] H} {Ω v w : H}

theorem weak_equation {ψ : ℝ → H} {E : ℝ → ℝ} {a : ℝ} (V : H →L[ℝ] H)
    (hψ : HasDerivAt ψ v 0) (hE : HasDerivAt E a 0) (h₀ : E 0 = 0)
    (eq : ∀ x t, ⟪L x, ψ t⟫ - t * ⟪V x, ψ t⟫ = E t * ⟪x, ψ t⟫) (x : H) :
    ⟪L x, v⟫ = ⟪V x, ψ 0⟫ + a * ⟪x, ψ 0⟫ := by
  have der (y : H) := (hasDerivAt_const (0 : ℝ) y).inner ℝ hψ
  have hl := (der (L x)).sub ((hasDerivAt_id' (0 : ℝ)).mul (der (V x)))
  have hr := hE.mul (der x)
  have he := hl.unique (hr.congr_of_eventuallyEq (Filter.Eventually.of_forall (eq x)))
  simp only [inner_zero_left, add_zero, one_mul, h₀, zero_mul] at he
  linarith

theorem tangent {V : H →L[ℝ] H} {a : ℝ} (hs : ∀ x y, ⟪L x,y⟫ = ⟪x,L y⟫)
    (hv : ∀ x y, ⟪V x,y⟫ = ⟪x,V y⟫) (hu : ‖Ω‖ = 1) (hL : L Ω = 0)
    (he : ∀ x, ⟪L x,v⟫ = ⟪V x,Ω⟫ + a * ⟪x,Ω⟫) :
    a = -⟪V Ω,Ω⟫ ∧ L v = Transfer.center Ω (V Ω) := by
  have ha := he Ω
  rw [hL, inner_zero_left, real_inner_self_eq_norm_sq, hu, one_pow, mul_one] at ha
  have ha' : a = -⟪V Ω,Ω⟫ := by linarith
  refine ⟨ha', ?_⟩
  apply ext_inner_left ℝ
  intro x
  rw [← hs, he, hv, Transfer.center_apply, inner_sub_right, real_inner_smul_right,
    ha', hv Ω Ω]
  ring

theorem reading {ψ : ℝ → H} (A : H →L[ℝ] H) (hs : ∀ x y, ⟪A x,y⟫ = ⟪x,A y⟫)
    (hψ : HasDerivAt ψ v 0) :
    HasDerivAt (fun t => ⟪A (ψ t), ψ t⟫) (2 * ⟪A (ψ 0),v⟫) 0 := by
  have h := (A.hasFDerivAt.comp_hasDerivAt 0 hψ).inner ℝ hψ
  simpa only [Function.comp_apply, hs v (ψ 0), real_inner_comm v (A (ψ 0)),
    two_mul] using h

theorem reciprocal {F G : H} (hs : ∀ x y, ⟪L x,y⟫ = ⟪x,L y⟫)
    (hf : L v = F) (hg : L w = G) :
    2 * ⟪F,w⟫ = 2 * ⟪G,v⟫ := by
  rw [← hf, ← hg, hs, real_inner_comm v (L w)]

theorem least_cost {F : H} (hs : ∀ x y, ⟪L x,y⟫ = ⟪x,L y⟫)
    (hp : ∀ x, 0 ≤ ⟪x,L x⟫) (hf : L v = F) (same : ⟪F,w⟫ = ⟪F,v⟫) :
    ⟪w,L w⟫ = ⟪v,L v⟫ + ⟪w-v,L (w-v)⟫ ∧ ⟪v,L v⟫ ≤ ⟪w,L w⟫ := by
  have he : ⟪w,L w⟫ = ⟪v,L v⟫ + ⟪w-v,L (w-v)⟫ := by
    rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, ← hs v w,
        real_inner_comm (L v) w, hf, same, real_inner_comm v F]
    ring
  exact ⟨he, by linarith only [he, hp (w-v)]⟩

theorem gap_test {F : H} {m : ℝ} (hv : ⟪v,Ω⟫ = 0) (hf : L v = F)
    (gap : ∀ x, ⟪x,Ω⟫ = 0 → m * ‖x‖^2 ≤ ⟪x,L x⟫) :
    2 * m * ‖v‖^2 ≤ 2 * ⟪F,v⟫ := by
  rw [← hf, real_inner_comm v (L v), mul_assoc]
  exact mul_le_mul_of_nonneg_left (gap v hv) (by norm_num)

theorem strict_lowering {f : H} {μ e δ : ℝ}
    (hs : ∀ x y, ⟪L x,y⟫ = ⟪x,L y⟫)
    (floorBound : ∀ x, e * ‖x‖^2 ≤ ⟪x,L x⟫)
    (hu : ‖f‖ = 1) (ho : ⟪f,w⟫ = 0) (hw : w ≠ 0)
    (res : L f = μ • f + w) (cost : ⟪w,L w⟫ = (μ + δ) * ‖w‖^2) :
    e < μ ∧ ‖w‖^2 ≤ (μ-e)*(δ + μ-e) := by
  have hc := YMMassGap.psdBilin_cauchy_schwarz
    (fun x y : H => ⟪L x,y⟫ - e * ⟪x,y⟫)
    (fun x y z => by rw [map_add, inner_add_left, inner_add_left]; ring)
    (fun c x y => by rw [map_smul, real_inner_smul_left, real_inner_smul_left]; ring)
    (fun x y => by rw [hs, real_inner_comm x (L y), real_inner_comm x y])
    (fun x => by rw [hs, real_inner_self_eq_norm_sq]; exact sub_nonneg.mpr (floorBound x)) f w
  have ht := floorBound f
  rw [hu, res, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu, ho] at ht
  rw [res, inner_add_left, real_inner_smul_left, ho, inner_add_left,
    real_inner_smul_left, real_inner_comm f w, ho, hs w w, cost,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hu] at hc
  have hp := sq_pos_of_pos (norm_pos_iff.mpr hw)
  have hb : ‖w‖^2 ≤ (μ-e)*(δ + μ-e) := by
    apply le_of_mul_le_mul_right _ hp
    linarith only [hc]
  refine ⟨lt_of_le_of_ne (by linarith only [ht]) ?_, hb⟩
  intro he
  rw [he, sub_self, zero_mul] at hb
  exact hp.not_ge hb

end Response

section Prescription

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {ρ : ℝ} {r : X → X}

def SmallRemainder (r : X → X) (ρ : ℝ) : Prop :=
  ∀ x y, ‖x‖ ≤ ρ → ‖y‖ ≤ ρ →
    ‖(x - (6:ℝ) • r x) - (y - (6:ℝ) • r y)‖ ≤ ‖x-y‖/2

theorem inverse_cost (h : SmallRemainder r ρ) {x y : X}
    (hx : ‖x‖ ≤ ρ) (hy : ‖y‖ ≤ ρ) : ‖x-y‖ ≤ 12 * ‖r x - r y‖ := by
  have ht := h x y hx hy
  rw [sub_sub_sub_comm, ← smul_sub] at ht
  have hh := norm_sub_norm_le (x-y) ((6:ℝ) • (r x-r y))
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 6)] at hh
  linarith

theorem prescribe [CompleteSpace X] (hρ : 0 ≤ ρ) (h₀ : r 0 = 0)
    (h : SmallRemainder r ρ) {y : X} (hy : ‖y‖ ≤ ρ/12) :
    ∃! x, ‖x‖ ≤ ρ ∧ r x = y := by
  let F : X → X := fun x => x - (6:ℝ) • r x + (6:ℝ) • y
  have hc : ‖F 0‖ ≤ ρ/2 := by
    simp only [F, h₀, smul_zero, sub_zero, zero_add, norm_smul,
      Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 6)]
    linarith
  have hl (x z : X) (hx : ‖x‖ ≤ ρ) (hz : ‖z‖ ≤ ρ) :
      ‖F x - F z‖ ≤ ‖x-z‖ / 2 := by
    simp only [F, add_sub_add_right_eq_sub]
    exact h x z hx hz
  obtain ⟨x, he, hx, _⟩ := Gromov.Physics.Einstein.SharpCost.half_fixed F hρ hc hl
  have hr : r x = y := by
    have hh : (6:ℝ) • (r x - y) = 0 := by
      rw [smul_sub]
      unfold F at he
      linear_combination (norm := abel) -he
    exact sub_eq_zero.mp ((smul_eq_zero.mp hh).resolve_left (by norm_num))
  refine ⟨x, ⟨hx,hr⟩, ?_⟩
  rintro z ⟨hz,hz'⟩
  have hb := inverse_cost h hz hx
  rw [hr, hz', sub_self, norm_zero, mul_zero] at hb
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hb)

end Prescription

end Gromov.Quantum.Interactions
