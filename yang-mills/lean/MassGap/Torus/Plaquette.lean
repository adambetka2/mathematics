module

public import MassGap.Torus.SU2
public import MassGap.Torus.Spectrum
public import MassGap.ThermalBridge

@[expose] public section
noncomputable section
set_option autoImplicit false
open YMMassGap MeasureTheory Set Real Topology Filter
open Gromov.Quantum.Thermal YMMassGap.RigidityStep

namespace YMMassGap.Torus

theorem succ_rotate {m : ℕ} [NeZero m] (i : Fin m) : finSuccMod i = finRotate m i := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne m)
  apply Fin.ext
  rw [coe_finRotate]
  unfold finSuccMod
  split
  · next h => simp [h]
  · next h =>
    have : (i : ℕ) < k := lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) fun e => h (Fin.ext e)
    exact Nat.mod_eq_of_lt (by omega)

theorem step_shift {L T : ℕ} [NeZero L] [NeZero T] (p : Site4 L T) (i : Fin 4) :
    stepSite4 p i = shift L L L T i p := by
  fin_cases i <;> simp [stepSite4,shift,succ_rotate]

theorem hol_plaquette {L T : ℕ} [NeZero L] [NeZero T] (U : Config4 L T) (p : Site4 L T)
    (i j : Fin 4) : hol (shift L L L T) U p i j = plaquetteHol4 U p i j := by
  unfold hol plaquetteHol4
  rw [step_shift, step_shift]

theorem energy_wilson {L T : ℕ} [NeZero L] [NeZero T] (b : ℝ) (U : Config4 L T) :
    energy (su2 b) (shift L L L T) U =
      6 * b * Fintype.card (Site4 L T) - wilsonAction4 b U := by
  have site (p : Site4 L T) :
      (∑ i, ∑ j, (su2 b).E (hol (shift L L L T) U p i j)) =
        2 * (6*b - b * ∑ q ∈ plaqPairs4, SU2.normTrace (plaquetteHol4 U p q.1 q.2)) := by
    have sym (i j : Fin 4) : SU2.normTrace (plaquetteHol4 U p j i) =
        SU2.normTrace (plaquetteHol4 U p i j) := by
      rw [← hol_plaquette, ← hol_plaquette, ← hol_inv, SU2.normTrace_inv]
    have diag (i : Fin 4) : SU2.normTrace (plaquetteHol4 U p i i) = 1 := by
      rw [← hol_plaquette, hol_one, SU2.normTrace_one]
    have pairs : plaqPairs4 = {((0:Fin 4),(1:Fin 4)),(0,2),(0,3),(1,2),(1,3),(2,3)} := by
      decide
    change (∑ i, ∑ j, b * (1 - SU2.normTrace (hol (shift L L L T) U p i j))) = _
    simp only [hol_plaquette, pairs]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [Fin.sum_univ_four, diag]
    rw [sym 0 1, sym 0 2, sym 0 3, sym 1 2, sym 1 3, sym 2 3]
    ring
  have l : (∑ p, ∑ i, (su2 b).link (U (p,i))) = 0 :=
    Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => rfl
  unfold energy wilsonAction4
  rw [l, add_zero]
  simp only [site]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Finset.mul_sum]
  ring

theorem torus_wilson {m : ℕ} [NeZero m] (b : ℝ) :
    log (torus (su2 b) su2Haar m m m m) = log (wilsonPartition4 m m b) - 6*b*(m:ℝ)^4 := by
  have card : (Fintype.card (Site4 m m) : ℝ) = (m:ℝ)^4 := by
    simp only [Site4,Fintype.card_prod,Fintype.card_fin]
    push_cast
    ring
  have e : torus (su2 b) su2Haar m m m m = exp (-(6*b*(m:ℝ)^4)) * wilsonPartition4 m m b := by
    unfold torus part wilsonPartition4
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    dsimp only
    rw [energy_wilson, card, wilsonWeight4, ← exp_add]
    congr 1
    ring
  rw [e, log_mul (exp_pos _).ne' (wilsonPartition4_pos m m b).ne', log_exp]
  ring

theorem table_matches (b : ℝ) :
    ThermalBridge.Wilson.Matches (table (su2 b) su2Haar) 2 b := by
  refine ⟨by decide,-(96*b),fun t ht => ?_⟩
  have : NeZero (2*t) := ⟨by omega⟩
  unfold ThermalBridge.cube table ThermalBridge.Wilson.free
  rw [torus_wilson, dite_eq_left this]
  push_cast
  ring

theorem gap_of_plaquettes {b : ℝ} {t n : ℕ} (ht : 3 ≤ t) (hn : 3*t ≤ n)
    (small : ((2*t:ℕ):ℝ)^4 * (∫ x in (0:ℝ)..b,
      ThermalBridge.Wilson.mean (2*t) x - ThermalBridge.Wilson.mean (3*(2*t)) x) ≤ 1/324000) :
    ∃ w L, Level (links su2Haar (Cube (2*n) (2*n) (2*n) × Fin 3))
        (slab (su2 b) su2Haar (shift₃ (2*n) (2*n) (2*n)) (2*t)) w L ∧
      ∀ u, Continuous u → Gromov.Quantum.ThermalScale.dot (links su2Haar _) w u = 0 →
        Growth (signal (links su2Haar _)
          (slab (su2 b) su2Haar (shift₃ (2*n) (2*n) (2*n)) (2*t)) L u) gain := by
  obtain ⟨H⟩ := exists_tori (ν := su2Haar) (su2 b)
  have p := (ThermalBridge.Wilson.response_test (table_matches b) ht).mpr small
  exact one_box (su2 b) ht hn (ThermalBridge.test H ht p)

end YMMassGap.Torus
