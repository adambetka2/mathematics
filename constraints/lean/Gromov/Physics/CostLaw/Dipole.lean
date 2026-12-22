module

public import Gromov.Physics.CostLaw.Uniform

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.CostLaw
open Finset MeasureTheory
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace
open Einstein.Augmented Gromov.Targets Gromov.Nash
open scoped Matrix Topology
open Einstein.SharpCost Shrinking Projected.Measurements Frames
open Projected Projected.Bridge Projected.Transfer Projected.Channels

open Sensors Moments

def dipole (φ : Bump) : Y :=
  loadH (pderivCcInfB 1 φ) + (2:ℝ) • loadH (pderivCcInfB 2 φ)

theorem dipole_table (φ : Bump) (hφ : (∫ x, φ.1 x) = 1) :
    Observable.Eight (table (dipole φ)) ∧ table (dipole φ) 0 2 = -1 := by
  have he (j : Fin 3) (i : Basis) : integrate (pderivCcInfB j φ) i =
      -((exponents i j : ℝ) * integrate φ (prev j i)) := by
    change avg _ (mon i) = _
    rw [avg_parts _ (mon_smooth i),mon_derivative,avg_mul]
    rfl
  have h0 : integrate φ 0 = 1 := by
    simpa [integrate,Sensors.avg,mon,exponents] using hφ
  norm_num [Observable.Eight,dipole,h_load,he,exponents,prev,h0]

theorem dipole_sharp (φ : Bump) (hφ : (∫ x, φ.1 x) = 1) :
    (∀ t : ℝ, |t| ≤ 1 → ∃ D δ : ℝ, 0 < D ∧ 0 < δ ∧
      ∀ r : ℝ, 0 < r → r ≤ δ → ∃ x, L t r x = dipole φ ∧ r^2 * ‖x‖ ≤ D) ∧
    Order (dipole φ) 5 ∧ ¬Order (dipole φ) 4 ∧
    (∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧ ∀ r : ℝ, 0 < r → r ≤ δ →
      ∀ x, L (Real.sqrt r) r x = dipole φ → c ≤ (Real.sqrt r)^5 * ‖x‖) := by
  obtain ⟨ε,C,he,hc,hh⟩ := Defect.tests
  obtain ⟨h₁,h₂⟩ := dipole_table φ hφ
  obtain ⟨hfixed,hub,δ,hδ,hlb⟩ := hh.dipole hc he (matches_all ε) (dipole φ) h₁ h₂
  refine ⟨?_,(order_iff _ _).mpr hub,?_,?_⟩
  · intro t ht
    obtain ⟨D,hd,η,hη,h⟩ := hfixed t ht
    refine ⟨D,η^2,hd,pow_pos hη 2,fun r hr hr' => ?_⟩
    have hr4 : (Real.sqrt r)^4 = r^2 := by rw [show 4 = 2*2 by decide,pow_mul,Real.sq_sqrt hr.le]
    simpa only [Real.sq_sqrt hr.le,hr4] using h _ (Real.sqrt_pos.mpr hr)
      (Real.sqrt_le_iff.mpr ⟨hη.le,hr'⟩)
  · intro h
    have hz := ((ten _).mp h).2.2.1
    linarith
  · have hc' : 0 < C := by linarith
    refine ⟨(1/12)/(2*C),δ^2,by positivity,by positivity,fun r hr hr' x hx => ?_⟩
    rw [div_le_iff₀' (by positivity : 0 < 2*C)]
    exact hlb _ (Real.sqrt_pos.mpr hr) (Real.sqrt_le_iff.mpr ⟨hδ.le,hr'⟩)
      x (by rwa [Real.sq_sqrt hr.le])

end Gromov.Physics.CostLaw
