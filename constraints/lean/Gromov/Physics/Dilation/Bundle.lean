module

public import Gromov.Physics.Dilation.Geometry

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Dilation
open Finset MeasureTheory
open Gromov.Physics Einstein
open scoped ContDiff RealInnerProductSpace
open Gromov.Targets Gromov.Nash
open scoped Matrix Topology
open Gromov.Lifting ScalarCurvature

abbrev Pair (n : ℕ) := SMat n × SMat n
abbrev Bundle (n k : ℕ) := Tower n k (Pair n)
abbrev Data (n : ℕ) := Bundle n 2

variable {n k : ℕ}

def entry (n : ℕ) (r : ℝ) (i : ℕ) : Pair n →L[ℝ] Pair n :=
  (r^i • ContinuousLinearMap.fst ℝ _ _).prod
    ((if i < 2 then r^(i+1) else 0) • ContinuousLinearMap.snd ℝ _ _)

def stretch (r : ℝ) (k : ℕ) : Bundle n k →L[ℝ] Bundle n k :=
  ContinuousLinearMap.pi fun i =>
    (ContinuousLinearMap.compContinuousMultilinearMapL ℝ
      (fun _ : Fin i.val => R n) _ _ (entry n r i.val)).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun i : Fin (k+1) => Layer n (Pair n) i.val) i)

variable (r : ℝ)

theorem stretch_apply (z : Bundle n k) (i : Fin (k+1)) (v : Fin i.val → R n) :
    stretch r k z i v =
      (r^i.val • (z i v).1, (if i.val < 2 then r^(i.val+1) else 0) • (z i v).2) := rfl

theorem fst (z : Bundle n k) :
    fstJet k (stretch r k z) = spatial r k (fstJet k z) := by
  funext i
  ext v a b
  rfl

theorem shift (z : Data n) :
    truncateTower (Nat.le_succ 1) (stretch r 2 z) =
      stretch r 1 (truncateTower (Nat.le_succ 1) z) := rfl

theorem val_k (z : Bundle n k) :
    jetVal0 k (sndJet k (stretch r k z)) = r • jetVal0 k (sndJet k z) := by
  change r^1 • jetVal0 k (sndJet k z) = _
  rw [pow_one]

theorem val_g (z : Bundle n k) :
    jetVal0 k (fstJet k (stretch r k z)) = jetVal0 k (fstJet k z) := by
  rw [fst,spatial_zero]

theorem val_dk (z : Bundle n 1) (l : Fin n) :
    jetVal1 1 le_rfl l (sndJet 1 (stretch r 1 z)) = r^2 • jetVal1 1 le_rfl l (sndJet 1 z) := rfl

theorem stretch_dom (z : Bundle n k) :
    stretch r k z ∈ einsteinMetricJetDomain n k ↔ z ∈ einsteinMetricJetDomain n k := by
  change fstJet k (stretch r k z) ∈ metricJetDomain n k ↔ fstJet k z ∈ metricJetDomain n k
  rw [fst,domain]

theorem mult (u : ℝ) (z : Bundle n k) :
    stretch r k (stretch u k z) = stretch (r*u) k z := by
  funext i
  apply ContinuousMultilinearMap.ext
  intro v
  simp only [stretch_apply,mul_pow,smul_smul]
  split <;> simp

end Gromov.Physics.Dilation
