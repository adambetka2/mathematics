module

public import Gromov.Physics.Moments.Monomials

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Moments
open Finset MeasureTheory
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace
open Einstein.Augmented Gromov.Targets Gromov.Nash
open scoped Matrix Topology
open Einstein.SharpCost Shrinking Projected.Measurements Sensors

abbrev Row := Basis → ℝ

def integrate : Bump →ₗ[ℝ] Row where
  toFun φ i := avg φ (mon i)
  map_add' φ ψ := by
    funext i
    change (∫ x, mon i x * (φ.1 x + ψ.1 x)) = _
    simp only [mul_add, integral_add (avg_int φ (mon_smooth i).continuous)
      (avg_int ψ (mon_smooth i).continuous)]
    rfl
  map_smul' c φ := by
    funext i
    change (∫ x, mon i x * (c * φ.1 x)) = c * _
    simp only [mul_left_comm _ c,integral_const_mul]
    rfl

theorem fundamental (f : Scalar) (hc : Continuous f)
    (h : ∀ φ : Bump, avg φ f = 0) : ∀ x ∈ unitBall, f x = 0 := by
  have ha : ∀ᵐ x ∂volume, x ∈ unitBall → f x = 0 := by
    apply unitBall_isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hc.locallyIntegrable.locallyIntegrableOn unitBall)
    intro g hg hcs ht
    simpa [Sensors.avg,smul_eq_mul,mul_comm] using h ⟨g,hg,hcs,ht⟩
  have he : f =ᵐ[volume.restrict unitBall] (fun _ => 0) :=
    (ae_restrict_iff' unitBall_measurableSet).mpr ha
  exact Measure.eqOn_open_of_ae_eq he unitBall_isOpen hc.continuousOn continuousOn_const

lemma expand_linear (ℓ : Row →ₗ[ℝ] ℝ) (v : Row) :
    ℓ v = ∑ i, ℓ (Pi.single i 1) * v i := by
  have he : ℓ v = ℓ (∑ i, v i • (Pi.single i 1 : Row)) := by
    congr 1
    funext j
    simp [Pi.single_apply]
  rw [he,map_sum]
  exact sum_congr rfl fun i _ => by rw [map_smul,smul_eq_mul,mul_comm]

lemma no_annihilator (ℓ : Row →ₗ[ℝ] ℝ) (h : ∀ φ, ℓ (integrate φ) = 0) :
    ∀ z, ℓ z = 0 := by
  let c (i : Basis) := ℓ (Pi.single i 1)
  have hc (i) : Continuous (fun x => c i * mon i x) :=
    continuous_const.mul (mon_smooth i).continuous
  have he : ∀ x ∈ unitBall, ∑ i, c i * mon i x = 0 := by
    apply fundamental _ (continuous_finsetSum _ (fun i _ => hc i))
    intro φ
    rw [avg_sum _ hc,← h φ,expand_linear]
    exact sum_congr rfl fun i _ => avg_mul _ _ _
  have hn := independent c he
  intro z
  rw [expand_linear]
  exact sum_eq_zero fun i _ => mul_eq_zero_of_left (hn i) _

theorem onto : Function.Surjective integrate := by
  intro v
  change v ∈ integrate.range
  by_contra hn
  have h : integrate.range.mkQ v ≠ 0 :=
    (Submodule.Quotient.mk_eq_zero _).not.mpr hn
  obtain ⟨ℓ,hℓ⟩ := Module.Projective.exists_dual_ne_zero ℝ h
  exact hℓ (no_annihilator (ℓ.comp integrate.range.mkQ)
    (fun φ => by
      change ℓ (integrate.range.mkQ (integrate φ)) = 0
      have hh : integrate.range.mkQ (integrate φ) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).mpr ⟨φ,rfl⟩
      rw [hh,map_zero]) v)

def Centred (φ : Bump) := ∀ j, avg φ (mon j) = mon j 0

theorem centred : ∃ φ : Bump, Centred φ := by
  obtain ⟨φ,h⟩ := onto (fun i => mon i 0)
  exact ⟨φ, fun j => congrFun h j⟩

end Gromov.Physics.Moments
