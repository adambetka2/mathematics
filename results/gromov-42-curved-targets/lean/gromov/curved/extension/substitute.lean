module

public import gromov.curved.extension.transpose
public import Mathlib.RingTheory.MvPowerSeries.Inverse

@[expose] public section

/-! Compose a target Taylor series with an arbitrary map jet by Taylor
expansion along the extended source derivations. This avoids any
convergence assumption on either table. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Extension
open Gromov.Jets Ambient MvPolynomial

variable {n q : ℕ} {S : Type} [CommRing S]

theorem series_commute (i j : Fin n) (f : Series n ℝ) :
    MvPowerSeries.pderiv i (MvPowerSeries.pderiv j f) =
    MvPowerSeries.pderiv j (MvPowerSeries.pderiv i f) := by
  by_cases h : i = j
  · rw [h]
  ext a
  rw [MvPowerSeries.coeff_pderiv,MvPowerSeries.coeff_pderiv,
    MvPowerSeries.coeff_pderiv,MvPowerSeries.coeff_pderiv]
  simp [h, Ne.symm h,add_right_comm,mul_right_comm]

variable (a : Table q ℝ)

theorem source_commute (i j : Fin n) (f : Maps n q (Series q ℝ)) :
    source (formal a) i (source (formal a) j f) =
    source (formal a) j (source (formal a) i f) := by
  have hx (t : Universal.Index n q) : source (formal a) i (source (formal a) j (X t)) =
      source (formal a) j (source (formal a) i (X t)) := by
    obtain ⟨r,b⟩ := t
    rw [source_X,source_X,source_X,source_X,add_right_comm]
  induction f using MvPolynomial.induction_on with
  | C s =>
    have hd (r l : Fin q) : (formal a).D r ((formal a).D l s) =
        (formal a).D l ((formal a).D r s) := series_commute _ _ _
    simp only [source_C,map_sum,Derivation.leibniz,source_X,smul_eq_mul,Finset.sum_add_distrib,
      Finset.mul_sum]
    congr 1
    · simp [add_comm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro r _
    apply Finset.sum_congr rfl
    intro l _
    rw [hd]
    ring
  | add f g hf hg => simp only [map_add,hf,hg]
  | mul_X f t hf =>
    simp only [Derivation.leibniz,smul_eq_mul,map_add,hf,hx]
    ring

theorem total_commutes (n : ℕ) : Commutes (extend (formal a) n).D :=
  fun i j f => source_commute a i j f

abbrev MapTable (n q : ℕ) := Universal.Index n q → ℝ
variable (v : MapTable n q)

def atCenter : Maps n q (Series q ℝ) →+* ℝ :=
  eval₂Hom MvPowerSeries.constantCoeff v

def substitute : Maps n q (Series q ℝ) →+* Series n ℝ :=
  Slice.taylor (total_commutes a n) (atCenter v)

theorem constant_substitute (f : Maps n q (Series q ℝ)) :
    MvPowerSeries.constantCoeff (substitute a v f) = atCenter v f :=
  Slice.taylor_const _ _ _

theorem derivative_substitute (i : Fin n) (f : Maps n q (Series q ℝ)) :
    MvPowerSeries.pderiv i (substitute a v f) = substitute a v (source (formal a) i f) :=
  Slice.taylor_shift (total_commutes a n) _ _ _

theorem derivative_variable (i : Fin n) (r : Fin q) (b : MI n) :
    MvPowerSeries.pderiv i (substitute a v (X (r,b))) = substitute a v (X (r,b+unitMI i)) := by
  rw [derivative_substitute,source_X]

theorem derivative_target (i : Fin n) (s : Series q ℝ) :
    MvPowerSeries.pderiv i (substitute a v (C s)) =
      ∑ r : Fin q, substitute a v (C (MvPowerSeries.pderiv r s)) *
        substitute a v (X (r,unitMI i)) := by
  rw [derivative_substitute,source_C,map_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [map_mul]
  rfl

theorem substitute_constant (s : ℝ) :
    substitute a v (algebraMap ℝ (Maps n q (Series q ℝ)) s) = algebraMap ℝ (Series n ℝ) s := by
  apply MvPowerSeries.pderiv.ext
  · intro i
    rw [derivative_substitute,Derivation.map_algebraMap,Derivation.map_algebraMap,map_zero]
  · rw [constant_substitute]
    change atCenter v (C (MvPowerSeries.C s)) =
      MvPowerSeries.constantCoeff (MvPowerSeries.C s)
    simp [atCenter]

end Gromov.Curved.Conormal.Extension
