module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace YMMassGap.Bending

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

structure Jet (V : Type*) [AddCommGroup V] [Module ℝ V] where
  T00 : V
  T01 : V
  T11 : V
  d₀ : V →ₗ[ℝ] V
  d₁ : V →ₗ[ℝ] V

namespace Jet

def spatial (J : Jet V) (u : ℝ) : V :=
  J.T11 + (2*u) • J.T01 + u^2 • J.T00

def temporal (J : Jet V) (u : ℝ) : V :=
  J.T00 + (2*u) • J.T01 + u^2 • J.T11

def response (J : Jet V) (u : ℝ) : V :=
  J.d₁ (J.spatial u) + u • J.d₀ (J.spatial u)

theorem four (J : Jet V) (r : ℝ) :
    J.response r - (2:ℝ) • J.response (r/2) + (2:ℝ) • J.response (-r/2) -
    J.response (-r) = (3*r^3/2) • J.d₀ J.T00 := by
  simp only [response, spatial, map_add, map_smul]
  module

theorem three (J : Jet V) (r : ℝ) :
    J.temporal r - (2:ℝ) • J.temporal 0 + J.temporal (-r) =
    (2*r^2) • J.T11 := by
  unfold temporal
  module

theorem recover_energy (J : Jet V) {r : ℝ} (hr : 0 < r) :
    J.d₀ J.T00 = (2/(3*r^3)) •
      (J.response r - (2:ℝ) • J.response (r/2) + (2:ℝ) • J.response (-r/2) - J.response (-r)) := by
  rw [four, smul_smul, show 2/(3*r^3)*(3*r^3/2) = 1 by field_simp, one_smul]

theorem recover_normal (J : Jet V) {r : ℝ} (hr : 0 < r) :
    J.T11 = (1/(2*r^2)) • (J.temporal r - (2:ℝ) • J.temporal 0 + J.temporal (-r)) := by
  rw [three, smul_smul, show 1/(2*r^2)*(2*r^2) = 1 by field_simp, one_smul]

theorem quiet_energy (J : Jet V) {L : Submodule ℝ V} {r : ℝ} (hr : 0 < r)
    (h : ∀ u : ℝ, |u| ≤ r → J.response u ∈ L) : J.d₀ J.T00 ∈ L := by
  rw [J.recover_energy hr]
  exact L.smul_mem _ (L.sub_mem (L.add_mem (L.sub_mem (h r (abs_le.mpr (by constructor <;> linarith)))
    (L.smul_mem _ (h _ (abs_le.mpr (by constructor <;> linarith)))))
    (L.smul_mem _ (h _ (abs_le.mpr (by constructor <;> linarith)))))
    (h _ (abs_le.mpr (by constructor <;> linarith))))

theorem quiet_normal (J : Jet V) {L : Submodule ℝ V} {r : ℝ} (hr : 0 < r)
    (h : ∀ u : ℝ, |u| ≤ r → J.temporal u ∈ L) : J.T11 ∈ L := by
  rw [J.recover_normal hr]
  exact L.smul_mem _ (L.add_mem (L.sub_mem (h _ (abs_le.mpr (by constructor <;> linarith)))
    (L.smul_mem _ (h _ (abs_le.mpr (by constructor <;> linarith)))))
    (h _ (abs_le.mpr (by constructor <;> linarith))))

end Jet

structure BandLaw (J : Jet V) (L : ℝ → Submodule ℝ V) : Prop where
  time : ∀ b : ℝ, 0 < b → J.d₀ J.T00 ∈ L b → J.T00 ∈ L b
  space : ∀ b : ℝ, 0 < b → J.T11 ∈ L b → J.response 0 ∈ L b
  spaceBoost : ∀ B b : ℝ, 0 < b → b < B → J.response 0 ∈ L B →
    ∃ r : ℝ, 0 < r ∧ ∀ u : ℝ, |u| ≤ r → J.response u ∈ L b
  timeBoost : ∀ B b : ℝ, 0 < b → b < B → J.T00 ∈ L B →
    ∃ r : ℝ, 0 < r ∧ ∀ u : ℝ, |u| ≤ r → J.temporal u ∈ L b

def Quiet (L : ℝ → Submodule ℝ V) (v : V) (g : ℝ) : Prop :=
  ∀ b : ℝ, 0 < b → b < g → v ∈ L b

theorem normal_iff_energy {J : Jet V} {L : ℝ → Submodule ℝ V} (h : BandLaw J L) (g : ℝ) :
    Quiet L (J.response 0) g ↔ Quiet L J.T00 g := by
  constructor
  · intro hn b hb hg
    obtain ⟨B,h₁,h₂⟩ := exists_between hg
    obtain ⟨r,hr,hq⟩ := h.spaceBoost B b hb h₁ (hn B (hb.trans h₁) h₂)
    exact h.time b hb (J.quiet_energy hr hq)
  · intro he b hb hg
    obtain ⟨B,h₁,h₂⟩ := exists_between hg
    obtain ⟨r,hr,hq⟩ := h.timeBoost B b hb h₁ (he B (hb.trans h₁) h₂)
    exact h.space b hb (J.quiet_normal hr hq)

theorem cone_window {b B : ℝ} (hb : 0 < b) (hB : b < B) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ u E p : ℝ, |u| ≤ r → 0 < E → E ≤ b → |p| ≤ E →
    0 < E+u*p ∧ (E+u*p)^2 < (1-u^2)*B^2 := by
  have Bp := hb.trans hB
  let r := (B-b)/(B+b)
  have rp : 0 < r := div_pos (by linarith) (by linarith)
  have ru : r < 1 := (div_lt_one (by linarith : 0 < B+b)).mpr (by linarith)
  refine ⟨r,rp,ru,?_⟩
  intro u E p hu hE hEb hp
  have h₀ : |u*p| ≤ r*E := by rw [abs_mul]; exact mul_le_mul hu hp (abs_nonneg _) rp.le
  have hr : r*(B+b) = B-b := div_mul_cancel₀ _ (by linarith)
  have hd : E+u*p ≤ (1-r)*B := by
    nlinarith only [hr, (abs_le.mp h₀).2, hEb, mul_le_mul_of_nonneg_left hEb rp.le]
  have hl : 0 < E+u*p := by
    nlinarith only [(abs_le.mp h₀).1, mul_lt_mul_of_pos_right ru hE]
  have hu' : u^2 ≤ r^2 := by simpa using pow_le_pow_left₀ (abs_nonneg u) hu 2
  refine ⟨hl, (pow_le_pow_left₀ hl.le hd 2).trans_lt ?_⟩
  rw [mul_pow]
  exact mul_lt_mul_of_pos_right (by nlinarith) (sq_pos_of_pos Bp)

def fourWeight (r : ℝ) (g : ℝ → ℝ) : ℝ :=
  (2/(3*r^3))*(g r - 2*g (r/2) + 2*g (-r/2) - g (-r))

theorem error_bound {r ε : ℝ} (hr : 0 < r) (g : ℝ → ℝ)
    (h : ∀ u : ℝ, |u| ≤ r → |g u| ≤ ε) : |fourWeight r g| ≤ (4/r^3)*ε := by
  have ha (u : ℝ) (hu : |u| ≤ r) := abs_le.mp (h u hu)
  have hb := ha r (by rw [abs_of_pos hr])
  have hc := ha (r/2) (abs_le.mpr (by constructor <;> linarith))
  have hd := ha (-r/2) (abs_le.mpr (by constructor <;> linarith))
  have he := ha (-r) (by rw [abs_neg,abs_of_pos hr])
  rw [fourWeight, abs_mul, abs_of_pos (by positivity : 0 < 2/(3*r^3))]
  calc
    _ ≤ 2/(3*r^3)*(6*ε) := mul_le_mul_of_nonneg_left
      (abs_le.mpr (by constructor <;> linarith)) (by positivity)
    _ = _ := by ring

theorem error_sharp {r : ℝ} (hr : 0 < r) :
    ∃ g : ℝ → ℝ, (∀ u : ℝ, |u| ≤ r → |g u| ≤ 1) ∧ fourWeight r g = 4/r^3 := by
  refine ⟨fun u => 4*(u/r)^3-3*(u/r), ?_, ?_⟩
  · intro u hu
    have hu' : |u/r| ≤ 1 := by rw [abs_div,abs_of_pos hr]; exact (div_le_one hr).mpr hu
    have hp : (u/r)^2 ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hu' 2
    have h := mul_nonneg (sub_nonneg.mpr hp) (sq_nonneg (4*(u/r)^2-1))
    have hq : (4*(u/r)^3-3*(u/r))^2 ≤ 1 := by linarith only [h]
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (4*(u/r)^3-3*(u/r)+1), sq_nonneg (4*(u/r)^3-3*(u/r)-1)]
  · unfold fourWeight
    field_simp
    ring

end YMMassGap.Bending
