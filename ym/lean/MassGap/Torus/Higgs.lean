module

public import MassGap.Torus.Zeros
public import Mathlib.MeasureTheory.Integral.PeakFunction

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Real Topology Filter
open Gromov.Quantum.ThermalScale YMMassGap.RigidityStep

namespace YMMassGap.Torus

variable {G : Type} [Group G] [TopologicalSpace G]

structure Mass (G : Type) [Group G] [TopologicalSpace G] where
  V : G → ℝ
  cont : Continuous V
  inv : ∀ a, V a⁻¹ = V a
  one : V 1 = 0
  pos : ∀ a, a ≠ 1 → 0 < V a

def Mass.action (H : Mass G) : Action G where
  E _ := 0
  cont := continuous_const
  cyc _ _ := rfl
  inv _ := rfl
  one := rfl
  link := H.V
  link_cont := H.cont
  link_inv := H.inv

theorem Mass.nonneg (H : Mass G) (a : G) : 0 ≤ H.V a := by
  by_cases h : a = 1
  · rw [h, H.one]
  · exact (H.pos a h).le

theorem Mass.energy (H : Mass G) {W ι : Type} [Fintype W] [Fintype ι] (u : ι → W → W)
    (U : W × ι → G) : energy H.action u U = ∑ l, H.V (U l) := by
  unfold Torus.energy Mass.action
  rw [Fintype.sum_prod_type]
  simp

variable [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {ν : Measure G} [IsProbabilityMeasure ν] [ν.IsOpenPosMeasure]
  (A : Action G) (H : Mass G)

def weigh (ν : Measure G) (H : Mass G) (n : ℕ) : ℝ := ∫ g, exp (-H.V g)^n ∂ν

omit [IsTopologicalGroup G] [T2Space G] [SecondCountableTopology G] in
theorem weigh_pos (n : ℕ) : 0 < weigh ν H n :=
  cp_pos (a := 1) (H.cont.neg.rexp.pow n) (fun _ => by positivity) (by positivity)

theorem concentrate (a b c t : ℕ) :
    Tendsto (fun n : ℕ => log (torus (A.along H.action n) ν a b c t) -
      Fintype.card (Sites a b c t × Fin 4) * log (weigh ν H n)) atTop
      (𝓝 (-(Fintype.card (Sites a b c t × Fin 4) * A.link 1))) := by
  let I := Sites a b c t × Fin 4
  let c₀ (U : I → G) : ℝ := ∏ l, exp (-H.V (U l))
  let g (U : I → G) : ℝ := exp (-(energy A (shift a b c t) U))
  have cc : Continuous c₀ := continuous_finsetProd _ fun l _ =>
    (H.cont.comp (continuous_apply l)).neg.rexp
  have cg : Continuous g := (energy_cont A _).neg.rexp
  have top : c₀ 1 = 1 := by simp [c₀,H.one]
  have less (U : I → G) (hU : U ≠ 1) : c₀ U < c₀ 1 := by
    rw [top]
    obtain ⟨l,hl⟩ := Function.ne_iff.mp hU
    have e : c₀ U = exp (-∑ l, H.V (U l)) := by
      unfold c₀
      rw [← Real.exp_sum, Finset.sum_neg_distrib]
    rw [e, Real.exp_lt_one_iff, neg_lt_zero]
    exact Finset.sum_pos' (fun l _ => H.nonneg _) ⟨l,Finset.mem_univ _,H.pos _ hl⟩
  have peak := tendsto_setIntegral_pow_smul_of_unique_maximum_of_isCompact_of_continuousOn
    (μ := links ν I) (x₀ := (1 : I → G)) isCompact_univ cc.continuousOn (fun U _ h => less U h)
    (fun U _ => Finset.prod_nonneg fun _ _ => (exp_pos _).le) (by rw [top]; exact one_pos)
    (by simp) cg.continuousOn
  simp only [Measure.restrict_univ, smul_eq_mul] at peak
  have free (n : ℕ) : (∫ U, c₀ U ^ n ∂links ν I) = weigh ν H n ^ Fintype.card I := by
    unfold weigh
    rw [← integral_fintype_prod_eq_pow (ι := I) (fun g => exp (-H.V g)^n)]
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    exact (Finset.prod_pow _ _ _).symm
  have full (n : ℕ) : (∫ U, c₀ U ^ n * g U ∂links ν I) = torus (A.along H.action n) ν a b c t := by
    unfold torus part
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    dsimp only
    rw [energy_along, H.energy]
    unfold c₀ g
    rw [← Real.exp_sum, ← Real.exp_natCast_mul, ← exp_add]
    congr 1
    rw [Finset.sum_neg_distrib]
    ring
  have at_one : g 1 = exp (-(Fintype.card I * A.link 1)) := by
    unfold g
    congr 2
    unfold energy
    have h (p : Sites a b c t) (i j : Fin 4) : hol (shift a b c t) (1 : I → G) p i j = 1 := by
      simp [hol]
    have cI : (Fintype.card I : ℝ) = Fintype.card (Sites a b c t) * Fintype.card (Fin 4) := by
      exact_mod_cast Fintype.card_prod (Sites a b c t) (Fin 4)
    simp only [h, A.one, Finset.sum_const_zero, zero_div, zero_add, Pi.one_apply,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [cI]
    ring
  have lg := peak.log (by rw [at_one]; exact (exp_pos _).ne')
  rw [at_one, log_exp] at lg
  refine lg.congr fun n => ?_
  have w := weigh_pos (ν := ν) H n
  rw [free, full, log_mul (inv_pos.mpr (pow_pos w _)).ne' (torus_pos _ _ _ _ _).ne', log_inv,
    log_pow]
  ring

theorem higgs_number (t : ℕ) :
    Tendsto (fun n : ℕ => ThermalBridge.defect (table (A.along H.action n) ν) t) atTop (𝓝 0) := by
  have h₁ := concentrate (ν := ν) A H (2*(3*t)) (2*(3*t)) (2*(3*t)) (2*t)
  have h₂ := concentrate (ν := ν) A H (2*(3*t)) (2*(3*t)) (2*(3*t)) (2*(2*t))
  have c : (Fintype.card (Sites (2*(3*t)) (2*(3*t)) (2*(3*t)) (2*(2*t)) × Fin 4) : ℝ) =
      2 * Fintype.card (Sites (2*(3*t)) (2*(3*t)) (2*(3*t)) (2*t) × Fin 4) := by
    simp only [Sites, Fintype.card_prod, Fintype.card_fin]
    push_cast
    ring
  have l := (h₁.const_mul 2).sub h₂
  rw [c] at l
  refine (l.congr fun n => ?_).trans_eq ?_
  · unfold ThermalBridge.defect table
    ring
  · congr 1
    ring

theorem higgs_passes : ∀ᶠ n : ℕ in atTop, Test (table (A.along H.action n) ν) 3 :=
  (higgs_number A H 3).eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/1000))

variable [ν.IsInvInvariant]

theorem higgs_bridge {r : ℝ} (hr : 0 < r) :
    ∃ κ : ℕ, Test (table (A.along H.action κ) ν) 3 ∧ ∃ k₀ : ℕ, ∀ k ≥ k₀,
      ZeroFree A H.action ν κ r (rung k) → ZeroFree A H.action ν κ r (rung (k+1)) →
      ∀ n : ℕ, 3*rung k ≤ n →
        ∃ w L, Level (links ν (Cube (2*n) (2*n) (2*n) × Fin 3))
            (slab A ν (shift₃ (2*n) (2*n) (2*n)) (2*rung k)) w L ∧
          ∀ u, Continuous u → dot (links ν _) w u = 0 →
            Growth (signal (links ν _)
              (slab A ν (shift₃ (2*n) (2*n) (2*n)) (2*rung k)) L u) gain := by
  obtain ⟨κ,pass⟩ := (higgs_passes (ν := ν) A H).exists
  have κ0 : (0:ℝ) ≤ κ := Nat.cast_nonneg _
  obtain ⟨k₀,h⟩ := no_transition (ν := ν) A H.action ⟨κ0,le_rfl⟩ le_rfl pass hr
  refine ⟨κ,pass,k₀,fun k hk free free' n hn => ?_⟩
  have e : table (A.along H.action 0) ν = table A ν := by
    funext a b c t
    unfold table torus part
    simp only [energy_along, zero_mul, add_zero]
  have g := h k hk free free' 0 ⟨le_rfl,κ0⟩
  rw [e] at g
  exact one_box A (rung_ge k) hn g

end YMMassGap.Torus
