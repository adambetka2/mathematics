module

public import ym_mass_gap.frontier_verified.item1_su2_beckmann_w1
public import ym_mass_gap.quantum_rigidity.sharp_4d_su2_decay_and_oneill
public import ym_mass_gap.quantum_rigidity.literal_4d_ds_box_axial_master
public import ym_mass_gap.scale_anomaly.s3_reflection_metric_lift

/-!
# Item 1 (Part B): Literal 4D `SU(2)` Wilson Haar-Measure Strong-Coupling Lifts
# (`2/9` Isotropic, `2 / (5 + √10)` Periodic Temporal-Axial, `2/7` Temporal Gauge)

Instantiates the first-principles all-angle `S³ = SU(2)` Beckmann chordal `W₁ ≤ 1/4`
contraction theorem `su2_boltzmann_chordal_w1_quarter` (`item1_su2_beckmann_w1.lean`) directly
onto the **literal 4D `SU(2)` Wilson Haar measures** (`wilsonCov4`, `wilsonExpect4`,
`openTimeWilsonCov4`), lifting all three single-link strong-coupling regimes strictly past
the `1 / (2 √3)` Otto–Reznikoff / Barta–Darboux ceiling:

1. **Isotropic 4D `SU(2)` (`0 < β < 2 / 9 ≈ 0.22222`, `16×` wider than `1/72`, `2×` 4D `U(1)`)**:
   - `wilson4D_strong_coupling_decay_two_ninths`: literal `wilsonCov4 L T β F G` exponential
     clustering with rate `-log ((9/2) * β) > 0` for ALL `L, T ≥ 2`.
   - `wilson4D_polyakov_confinement_two_ninths`: literal `wilsonExpect4 L T β (P x * P y)`
     exponential confinement for ALL `L, T ≥ 2`.
2. **Periodic Temporal-Axial 4D `SU(2)` (`0 < β < 2 / (5 + √10) ≈ 0.24503`, `17.64×` `1/72`)**:
   - `wilson4D_temporal_axial_beckmann_decay`: literal periodic `wilsonCov4 L T β F G`
     exponential clustering for ALL gauge-invariant `F, G`, ALL `L, T ≥ 2`, with rate
     `-log (((5 + √10) / 2) * β) > 0`.
   - `wilson4D_polyakov_confinement_axial_beckmann`: literal `wilsonExpect4 L T β (P x * P y)`
     confinement with `O(1)` prefactor `4 * (-2 + √10)` independent of BOTH `L` and `T`!
3. **Open-Time Temporal-Gauge 4D `SU(2)` (`0 < β < 2 / 7 ≈ 0.28571`, `20.57×` `1/72`)**:
   - `openTime_wilson4D_temporal_gauge_decay_two_sevenths`: literal `openTimeWilsonCov4 L T β F G`
     exponential clustering for ALL gauge-invariant `F, G`, ALL `L, T ≥ 2`, with rate
     `-log ((7/2) * β) > 0`.
4. **Concave Cubic Reflection-Coupling Lift & Strict Hierarchy (`item1_complete_frontier_summary`)**:
   Combines all three literal Beckmann lifts with `s3_cubic_metric_beats_one_eighth`
   (`2/15` zero-gauge, `4/25` temporal) and certifies the strict threshold progression and
   exact `2×` Gate-1 `SU(2)` vs `U(1)` separation.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

open scoped BigOperators Topology
open Set Real Filter Topology Metric MeasureTheory
open YMMassGap YMMassGap.MasterAssembly.SU2SchwingerDyson
open YMMassGap.QuantumRigidity.DobrushinParamagneticShift
open YMMassGap.QuantumRigidity.Concrete4DWeakLattice
open YMMassGap.QuantumRigidity.GTGCrossoverSimplification
open YMMassGap.QuantumRigidity.Sharp4DSU2DecayAndOneill
open YMMassGap.QuantumRigidity.Literal4DDSBoxAxialMaster
open YMMassGap.ScaleAnomaly

namespace YMMassGap.FrontierVerified

/-! ## Shared Helpers -/

section Helpers

private lemma continuous_su2_coord_lift (k : Fin 4) : Continuous (fun u : SU2 => u.1 k) :=
  (continuous_apply k).comp continuous_subtypeVal

private lemma continuous_qdot_su2_lift (V : Fin 4 → ℝ) : Continuous (fun u : SU2 => qdot u.1 V) := by
  unfold qdot
  have h0 : Continuous (fun u : SU2 => u.1 0 * V 0) := (continuous_su2_coord_lift 0).mul continuous_const
  have h1 : Continuous (fun u : SU2 => u.1 1 * V 1) := (continuous_su2_coord_lift 1).mul continuous_const
  have h2 : Continuous (fun u : SU2 => u.1 2 * V 2) := (continuous_su2_coord_lift 2).mul continuous_const
  have h3 : Continuous (fun u : SU2 => u.1 3 * V 3) := (continuous_su2_coord_lift 3).mul continuous_const
  exact ((h0.add h1).add h2).add h3

private lemma su2Z_pos_lift (V : Fin 4 → ℝ) : 0 < su2Z V := by
  unfold su2Z
  have hcont : Continuous (fun u : SU2 => Real.exp (qdot u.1 V)) := (continuous_qdot_su2_lift V).rexp
  obtain ⟨u0, _, hu0⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hcont.continuousOn
  have hle : Real.exp (qdot u0.1 V) ≤ ∫ u : SU2, Real.exp (qdot u.1 V) ∂su2Haar := by
    calc Real.exp (qdot u0.1 V) = ∫ _u : SU2, Real.exp (qdot u0.1 V) ∂su2Haar := by
          simp [MeasureTheory.integral_const]
      _ ≤ ∫ u : SU2, Real.exp (qdot u.1 V) ∂su2Haar :=
        integral_mono (integrable_const _)
          (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          fun u => hu0 (Set.mem_univ u)
  exact lt_of_lt_of_le (Real.exp_pos _) hle

private lemma su2ChordDist_le_two_lift (p q : SU2) : su2ChordDist p q ≤ 2 := by
  unfold su2ChordDist su2ChordSq
  rw [Real.sqrt_le_iff]; refine ⟨by norm_num, ?_⟩
  have hcs := qdot_sq_le p.1 q.1; rw [qnormSq_su2, qnormSq_su2, mul_one] at hcs
  have hge : -1 ≤ qdot p.1 q.1 := by nlinarith
  have hexp : qnormSq (p.1 - q.1) = qnormSq p.1 + qnormSq q.1 - 2 * qdot p.1 q.1 := by
    unfold qnormSq qdot; simp only [Pi.sub_apply]; ring
  rw [hexp, qnormSq_su2, qnormSq_su2]; linarith

private lemma continuous_singleLinkCond_lift {E : Type*} [Fintype E] [DecidableEq E]
    {S F : (E → SU2) → ℝ} (hS : Continuous S) (hF : Continuous F) (e : E) :
    Continuous (singleLinkCond S e F) := by
  have hupd : Continuous (fun p : (E → SU2) × SU2 => Function.update p.1 e p.2) :=
    continuous_pi fun x => by
      by_cases hx : x = e
      · subst hx; simpa using continuous_snd
      · convert (continuous_apply x).comp continuous_fst using 1; ext p; simp [Function.update, hx]
  have hS_upd : Continuous (fun p : (E → SU2) × SU2 => Real.exp (S (Function.update p.1 e p.2))) :=
    (hS.comp hupd).rexp
  have hF_upd : Continuous (fun p : (E → SU2) × SU2 =>
      F (Function.update p.1 e p.2) * Real.exp (S (Function.update p.1 e p.2))) :=
    (hF.comp hupd).mul hS_upd
  have hnum_cont : Continuous (fun U : E → SU2 =>
      ∫ u : SU2, F (Function.update U e u) * Real.exp (S (Function.update U e u)) ∂su2Haar) := by
    obtain ⟨p0, _, hp0⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hF_upd.norm.continuousOn
    exact continuous_of_dominated
      (fun U => (hF_upd.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (fun U => Eventually.of_forall fun u => hp0 (Set.mem_univ (U, u)))
      (integrable_const _)
      (Eventually.of_forall fun u => hF_upd.comp (continuous_id.prodMk continuous_const))
  have hden_cont : Continuous (singleLinkZ S e) := by
    unfold singleLinkZ
    obtain ⟨p0, _, hp0⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hS_upd.norm.continuousOn
    exact continuous_of_dominated
      (fun U => (hS_upd.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (fun U => Eventually.of_forall fun u => hp0 (Set.mem_univ (U, u)))
      (integrable_const _)
      (Eventually.of_forall fun u => hS_upd.comp (continuous_id.prodMk continuous_const))
  have hS_bd : ∃ B : ℝ, ∀ U, |S U| ≤ B := by
    obtain ⟨U0, _, hU0⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hS.abs.continuousOn
    exact ⟨|S U0|, fun U => hU0 (Set.mem_univ U)⟩
  unfold singleLinkCond
  exact (hden_cont.inv₀ fun U => (singleLinkZ_pos hS.measurable hS_bd e U).ne').mul hnum_cont

private lemma continuous_polyakovLoop4_lift {L T : ℕ} [NeZero L] [NeZero T]
    (z : Fin L × Fin L × Fin L) :
    Continuous (fun U : Config4 L T => polyakovLoop4 U z) := by
  have hfold_cont : ∀ (l : List (Fin T)) (g : Fin T → Config4 L T → SU2)
      (init : Config4 L T → SU2), Continuous init → (∀ a, Continuous (g a)) →
      Continuous (fun U => l.foldl (fun acc a => acc * g a U) (init U)) := by
    intro l; induction l with
    | nil => intro _ init hinit _; exact hinit
    | cons a tl ih => intro g init hinit hg; exact ih g (fun U => init U * g a U) (hinit.mul (hg a)) hg
  unfold polyakovLoop4 polyakovHol4
  exact SU2.continuous_normTrace.comp (hfold_cont (List.finRange T)
    (fun t U => U ((z.1, z.2.1, z.2.2, t), 3)) (fun _ => 1) continuous_const fun _ => continuous_apply _)

private lemma su2ChordDist_mul_left_lift (a p q : SU2) : su2ChordDist (a * p) (a * q) = su2ChordDist p q := by
  unfold su2ChordDist su2ChordSq
  congr 1
  have ha := a.2
  change qnormSq (SU2.qmul a.1 p.1 - SU2.qmul a.1 q.1) = qnormSq (p.1 - q.1)
  unfold qnormSq qdot SU2.qmul; simp only [Pi.sub_apply]
  have h1 : (a.1 0 * p.1 0 - a.1 1 * p.1 1 - a.1 2 * p.1 2 - a.1 3 * p.1 3 -
        (a.1 0 * q.1 0 - a.1 1 * q.1 1 - a.1 2 * q.1 2 - a.1 3 * q.1 3)) ^ 2 +
      (a.1 0 * p.1 1 + a.1 1 * p.1 0 + a.1 2 * p.1 3 - a.1 3 * p.1 2 -
        (a.1 0 * q.1 1 + a.1 1 * q.1 0 + a.1 2 * q.1 3 - a.1 3 * q.1 2)) ^ 2 +
      (a.1 0 * p.1 2 - a.1 1 * p.1 3 + a.1 2 * p.1 0 + a.1 3 * p.1 1 -
        (a.1 0 * q.1 2 - a.1 1 * q.1 3 + a.1 2 * q.1 0 + a.1 3 * q.1 1)) ^ 2 +
      (a.1 0 * p.1 3 + a.1 1 * p.1 2 - a.1 2 * p.1 1 + a.1 3 * p.1 0 -
        (a.1 0 * q.1 3 + a.1 1 * q.1 2 - a.1 2 * q.1 1 + a.1 3 * q.1 0)) ^ 2 =
      (a.1 0 ^ 2 + a.1 1 ^ 2 + a.1 2 ^ 2 + a.1 3 ^ 2) *
        ((p.1 0 - q.1 0) ^ 2 + (p.1 1 - q.1 1) ^ 2 + (p.1 2 - q.1 2) ^ 2 + (p.1 3 - q.1 3) ^ 2) := by ring
  linear_combination h1 + ((p.1 0 - q.1 0) ^ 2 + (p.1 1 - q.1 1) ^ 2 + (p.1 2 - q.1 2) ^ 2 + (p.1 3 - q.1 3) ^ 2) * ha

private lemma su2ChordDist_mul_right_lift (p q a : SU2) : su2ChordDist (p * a) (q * a) = su2ChordDist p q := by
  unfold su2ChordDist su2ChordSq
  congr 1
  have ha := a.2
  change qnormSq (SU2.qmul p.1 a.1 - SU2.qmul q.1 a.1) = qnormSq (p.1 - q.1)
  unfold qnormSq qdot SU2.qmul; simp only [Pi.sub_apply]
  have h1 : (p.1 0 * a.1 0 - p.1 1 * a.1 1 - p.1 2 * a.1 2 - p.1 3 * a.1 3 -
        (q.1 0 * a.1 0 - q.1 1 * a.1 1 - q.1 2 * a.1 2 - q.1 3 * a.1 3)) ^ 2 +
      (p.1 0 * a.1 1 + p.1 1 * a.1 0 + p.1 2 * a.1 3 - p.1 3 * a.1 2 -
        (q.1 0 * a.1 1 + q.1 1 * a.1 0 + q.1 2 * a.1 3 - q.1 3 * a.1 2)) ^ 2 +
      (p.1 0 * a.1 2 - p.1 1 * a.1 3 + p.1 2 * a.1 0 + p.1 3 * a.1 1 -
        (q.1 0 * a.1 2 - q.1 1 * a.1 3 + q.1 2 * a.1 0 + q.1 3 * a.1 1)) ^ 2 +
      (p.1 0 * a.1 3 + p.1 1 * a.1 2 - p.1 2 * a.1 1 + p.1 3 * a.1 0 -
        (q.1 0 * a.1 3 + q.1 1 * a.1 2 - q.1 2 * a.1 1 + q.1 3 * a.1 0)) ^ 2 =
      (a.1 0 ^ 2 + a.1 1 ^ 2 + a.1 2 ^ 2 + a.1 3 ^ 2) *
        ((p.1 0 - q.1 0) ^ 2 + (p.1 1 - q.1 1) ^ 2 + (p.1 2 - q.1 2) ^ 2 + (p.1 3 - q.1 3) ^ 2) := by ring
  linear_combination h1 + ((p.1 0 - q.1 0) ^ 2 + (p.1 1 - q.1 1) ^ 2 + (p.1 2 - q.1 2) ^ 2 + (p.1 3 - q.1 3) ^ 2) * ha

private lemma polyakovLoop4_gauge_inv_lift {L T : ℕ} [NeZero L] [NeZero T]
    (g : Site4 L T → SU2) (U : Config4 L T) (x : Fin L × Fin L × Fin L) :
    polyakovLoop4 (gaugeTransform4 g U) x = polyakovLoop4 U x := by
  have hT_pos : 0 < T := Nat.pos_of_ne_zero (NeZero.ne T)
  have hfold_succ : ∀ (f : ℕ → SU2 → SU2) (a : SU2) (k : ℕ),
      (List.finRange (k + 1)).foldl (fun acc (s : Fin (k + 1)) => f s.val acc) a =
      f k ((List.finRange k).foldl (fun acc (s : Fin k) => f s.val acc) a) := by
    intro f a k
    rw [List.finRange_succ_last, List.foldl_append, List.foldl_cons, List.foldl_nil,
      List.foldl_map]
    rfl
  have hstep3 : ∀ (k : ℕ) (hk : k ≤ T),
      ((List.finRange k).foldl
        (fun acc (s : Fin k) => acc * gaugeTransform4 g U ((x.1, x.2.1, x.2.2, ⟨s.val, lt_of_lt_of_le s.isLt hk⟩), 3)) 1) =
      g (x.1, x.2.1, x.2.2, ⟨0, hT_pos⟩) *
      ((List.finRange k).foldl
        (fun acc (s : Fin k) => acc * U ((x.1, x.2.1, x.2.2, ⟨s.val, lt_of_lt_of_le s.isLt hk⟩), 3)) 1) *
      (g (x.1, x.2.1, x.2.2, ⟨k % T, Nat.mod_lt k hT_pos⟩))⁻¹ := by
    intro k; induction k with
    | zero => intro _; simp [Nat.zero_mod]
    | succ k ih =>
      intro hk
      have hk_lt : k < T := Nat.lt_of_succ_le hk
      have hL := hfold_succ (fun (s : ℕ) (acc : SU2) =>
        acc * if h : s < T then gaugeTransform4 g U ((x.1, x.2.1, x.2.2, ⟨s, h⟩), 3) else 1) 1 k
      have hR := hfold_succ (fun (s : ℕ) (acc : SU2) =>
        acc * if h : s < T then U ((x.1, x.2.1, x.2.2, ⟨s, h⟩), 3) else 1) 1 k
      have hconvL : ∀ (n : ℕ) (hn : n ≤ T),
          (List.finRange n).foldl (fun acc (s : Fin n) =>
            acc * gaugeTransform4 g U ((x.1, x.2.1, x.2.2, ⟨s.val, lt_of_lt_of_le s.isLt hn⟩), 3)) 1 =
          (List.finRange n).foldl (fun acc (s : Fin n) =>
            acc * if h : s.val < T then gaugeTransform4 g U ((x.1, x.2.1, x.2.2, ⟨s.val, h⟩), 3) else 1) 1 := by
        intro n hn; congr 1; funext acc s; simp [lt_of_lt_of_le s.isLt hn]
      have hconvR : ∀ (n : ℕ) (hn : n ≤ T),
          (List.finRange n).foldl (fun acc (s : Fin n) =>
            acc * U ((x.1, x.2.1, x.2.2, ⟨s.val, lt_of_lt_of_le s.isLt hn⟩), 3)) 1 =
          (List.finRange n).foldl (fun acc (s : Fin n) =>
            acc * if h : s.val < T then U ((x.1, x.2.1, x.2.2, ⟨s.val, h⟩), 3) else 1) 1 := by
        intro n hn; congr 1; funext acc s; simp [lt_of_lt_of_le s.isLt hn]
      rw [hconvL (k + 1) hk, hL, ← hconvL k hk_lt.le, ih hk_lt.le,
          hconvR (k + 1) hk, hR, ← hconvR k hk_lt.le]
      simp only [hk_lt, ↓reduceDIte]
      have hmodk : (⟨k % T, Nat.mod_lt k hT_pos⟩ : Fin T) = ⟨k, hk_lt⟩ := Fin.ext (Nat.mod_eq_of_lt hk_lt)
      have hstep_eq : stepSite4 (L := L) (T := T) (x.1, x.2.1, x.2.2, ⟨k, hk_lt⟩) 3 =
          (x.1, x.2.1, x.2.2, ⟨(k + 1) % T, Nat.mod_lt (k + 1) hT_pos⟩) := rfl
      rw [hmodk]; unfold gaugeTransform4; rw [hstep_eq]; group
  unfold polyakovLoop4 polyakovHol4
  have hT := hstep3 T le_rfl
  have hmodT : (⟨T % T, Nat.mod_lt T hT_pos⟩ : Fin T) = ⟨0, hT_pos⟩ := Fin.ext (Nat.mod_self T)
  rw [hmodT] at hT
  have heq : (List.finRange T).foldl (fun acc (t : Fin T) => acc * gaugeTransform4 g U ((x.1, x.2.1, x.2.2, t), 3)) 1 =
      g (x.1, x.2.1, x.2.2, ⟨0, hT_pos⟩) *
      ((List.finRange T).foldl (fun acc (t : Fin T) => acc * U ((x.1, x.2.1, x.2.2, t), 3)) 1) *
      (g (x.1, x.2.1, x.2.2, ⟨0, hT_pos⟩))⁻¹ := by
    simpa using hT
  rw [heq, SU2.normTrace_conj]

end Helpers

/-! ## Section 1: Literal Isotropic 4D `SU(2)` Exponential Decay & Polyakov Confinement (`0 < β < 2/9`) -/

section IsotropicTwoNinths

/-- Sharp Beckmann chordal-`W₁` 4D Dobrushin matrix `(1 / 4) * β * stapleMult4 e e'`,
with row sum `≤ (9 / 2) * β` (`< 1` for ALL `0 < β < 2 / 9 ≈ 0.22222`, `16×` `1/72`!). -/
def wilson4DBeckmannMatrix {L T : ℕ} [NeZero L] [NeZero T]
    (β : ℝ) (e e' : Link4 L T) : ℝ :=
  ((1 / 4 : ℝ) * β) * (stapleMult4 e e' : ℝ)

private lemma isChordalLinkLip_singleLinkCond_beckmann {L T : ℕ} [NeZero L] [NeZero T]
    (hL : 2 ≤ L) (hT : 2 ≤ T) {β : ℝ} (hβ : 0 ≤ β)
    {F : Config4 L T → ℝ} (hF_cont : Continuous F)
    {v : Link4 L T → ℝ} (hF_lip : IsChordalLinkLip F v) (e : Link4 L T) :
    IsChordalLinkLip (singleLinkCond (wilsonAction4 β) e F)
      (dobrushinUpdate (wilson4DBeckmannMatrix β) e v) := by
  refine ⟨fun e' => ?_, fun U V e' hUV => ?_⟩
  · unfold dobrushinUpdate wilson4DBeckmannMatrix
    split_ifs
    · exact le_rfl
    · exact add_nonneg (hF_lip.1 e') (mul_nonneg (by positivity) (hF_lip.1 e))
  · unfold dobrushinUpdate
    by_cases he' : e' = e
    · simp only [he', ↓reduceIte, zero_mul]
      have hupd : ∀ u : SU2, Function.update U e u = Function.update V e u := fun u => by
        funext x; by_cases hx : x = e
        · subst hx; simp
        · simp [Function.update, hx, hUV x (he' ▸ hx)]
      unfold singleLinkCond singleLinkZ; simp_rw [hupd]; simp
    · simp only [he', ↓reduceIte]
      rw [singleLinkCond_wilsonAction4_eq_su2Expect hL hT β e F U,
          singleLinkCond_wilsonAction4_eq_su2Expect hL hT β e F V]
      set VU : Fin 4 → ℝ := fun k => β * stapleSum4 U e k
      set VV : Fin 4 → ℝ := fun k => β * stapleSum4 V e k
      set fU : SU2 → ℝ := fun u => F (Function.update U e u)
      set fV : SU2 → ℝ := fun u => F (Function.update V e u)
      have hfU_cont : Continuous fU := hF_cont.comp (continuous_pi fun x => by
        by_cases hx : x = e
        · subst hx; convert continuous_id using 1; ext u; simp
        · simpa [Function.update, hx] using continuous_const)
      have hfV_cont : Continuous fV := hF_cont.comp (continuous_pi fun x => by
        by_cases hx : x = e
        · subst hx; convert continuous_id using 1; ext u; simp
        · simpa [Function.update, hx] using continuous_const)
      have hZpos : 0 < su2Z VU := su2Z_pos_lift VU
      have hterm1 : |su2Expect VU fU - su2Expect VU fV| ≤ v e' * su2ChordDist (U e') (V e') := by
        unfold su2Expect
        have hiU : Integrable (fun u : SU2 => fU u * Real.exp (qdot u.1 VU)) su2Haar :=
          (hfU_cont.mul (continuous_qdot_su2_lift VU).rexp).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        have hiV : Integrable (fun u : SU2 => fV u * Real.exp (qdot u.1 VU)) su2Haar :=
          (hfV_cont.mul (continuous_qdot_su2_lift VU).rexp).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        rw [← sub_div, abs_div, abs_of_pos hZpos, div_le_iff₀ hZpos,
          ← integral_sub hiU hiV,
          show (fun u : SU2 => fU u * Real.exp (qdot u.1 VU) - fV u * Real.exp (qdot u.1 VU)) =
            fun u => (fU u - fV u) * Real.exp (qdot u.1 VU) by funext u; ring]
        calc |∫ u : SU2, (fU u - fV u) * Real.exp (qdot u.1 VU) ∂su2Haar|
            ≤ ∫ u : SU2, |(fU u - fV u) * Real.exp (qdot u.1 VU)| ∂su2Haar := abs_integral_le_integral_abs
          _ ≤ ∫ u : SU2, (v e' * su2ChordDist (U e') (V e')) * Real.exp (qdot u.1 VU) ∂su2Haar :=
              integral_mono
                (((hfU_cont.sub hfV_cont).mul (continuous_qdot_su2_lift VU).rexp).abs.integrable_of_hasCompactSupport
                  (HasCompactSupport.of_compactSpace _))
                ((continuous_const.mul (continuous_qdot_su2_lift VU).rexp).integrable_of_hasCompactSupport
                  (HasCompactSupport.of_compactSpace _))
                fun u => by
                  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
                  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
                  have := hF_lip.2 (Function.update U e u) (Function.update V e u) e' fun x hx => by
                    by_cases hxe : x = e
                    · subst hxe; simp
                    · simp [Function.update, hxe, hUV x hx]
                  simpa [Function.update, he'] using this
          _ = v e' * su2ChordDist (U e') (V e') * su2Z VU := by
              unfold su2Z; rw [MeasureTheory.integral_const_mul]
      have hfV_lip : ∀ u w : SU2, |fV u - fV w| ≤ v e * su2ChordDist u w := fun u w => by
        have := hF_lip.2 (Function.update V e u) (Function.update V e w) e fun x hx => by simp [Function.update, hx]
        simpa [Function.update] using this
      have hw1 := su2_boltzmann_chordal_w1_quarter_scaled VV VU (hF_lip.1 e) hfV_lip
      have hVdiff : Real.sqrt (qnormSq (VU - VV)) ≤ β * (stapleMult4 e e' : ℝ) * su2ChordDist (U e') (V e') := by
        have hsq : qnormSq (VU - VV) = β ^ 2 * qnormSq (stapleSum4 U e - stapleSum4 V e) := by
          unfold VU VV qnormSq qdot; simp only [Pi.sub_apply]; ring
        rw [hsq, Real.sqrt_mul (sq_nonneg β), Real.sqrt_sq hβ]
        have hst := ((stapleSum4_diff_norm_le hL hT e).2.2 e' he' U V hUV).1
        linarith [mul_le_mul_of_nonneg_left hst hβ]
      have hterm2 : |su2Expect VU fV - su2Expect VV fV| ≤
          wilson4DBeckmannMatrix β e e' * v e * su2ChordDist (U e') (V e') := by
        calc |su2Expect VU fV - su2Expect VV fV|
            ≤ (1 / 4 : ℝ) * v e * Real.sqrt (qnormSq (VU - VV)) := hw1
          _ ≤ (1 / 4 : ℝ) * v e * (β * (stapleMult4 e e' : ℝ) * su2ChordDist (U e') (V e')) :=
              mul_le_mul_of_nonneg_left hVdiff (mul_nonneg (by positivity) (hF_lip.1 e))
          _ = wilson4DBeckmannMatrix β e e' * v e * su2ChordDist (U e') (V e') := by
              unfold wilson4DBeckmannMatrix; ring
      calc |su2Expect VU fU - su2Expect VV fV|
          = |(su2Expect VU fU - su2Expect VU fV) + (su2Expect VU fV - su2Expect VV fV)| := by ring_nf
        _ ≤ |su2Expect VU fU - su2Expect VU fV| + |su2Expect VU fV - su2Expect VV fV| := abs_add_le _ _
        _ ≤ (v e' + wilson4DBeckmannMatrix β e e' * v e) * su2ChordDist (U e') (V e') := by linarith

/-- **Unconditional `16×` Isotropic Strong-Coupling Decay on Literal 4D `SU(2)` (`0 < β < 2 / 9`):**
For ALL `L, T ≥ 2` (even OR odd), ALL `0 < β < 2 / 9 ≈ 0.22222`, ALL chordal link-Lipschitz
continuous `F` supported on `A`, and ALL continuous `G` supported on `B` with oscillation `≤ oscG`:
```
  |wilsonCov4 L T β F G| ≤ 2 * (∑ e ∈ A, v e) * oscG *
    exp (-(-log ((9 / 2) * β)) * linkFinsetDist4 A B).
``` -/
theorem wilson4D_strong_coupling_decay_two_ninths (L T : ℕ) [NeZero L] [NeZero T]
    (hL : 2 ≤ L) (hT : 2 ≤ T)
    {β : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < 2 / 9)
    (A B : Finset (Link4 L T)) (hA : A.Nonempty) (hB : B.Nonempty)
    {F G : Config4 L T → ℝ}
    (hF_cont : Continuous F)
    {v : Link4 L T → ℝ} (hF_lip : IsChordalLinkLip F v) (hv_supp : ∀ e, e ∉ A → v e = 0)
    (hG_cont : Continuous G)
    (hG_dep : ∀ U V, (∀ e ∈ B, U e = V e) → G U = G V)
    {oscG : ℝ} (hoscG : ∀ U V, |G U - G V| ≤ oscG) :
    |wilsonCov4 L T β F G| ≤
      2 * (∑ e ∈ A, v e) * oscG *
        Real.exp (-(-Real.log ((9 / 2 : ℝ) * β)) * (linkFinsetDist4 A B hA hB : ℝ)) := by
  rw [wilsonCov4_eq_gibbsCov]
  set S : Config4 L T → ℝ := wilsonAction4 β
  have hS_cont : Continuous S := continuous_wilsonAction4 β
  have hS_meas : Measurable S := hS_cont.measurable
  have hS_bd : ∃ B0 : ℝ, ∀ U : Config4 L T, |S U| ≤ B0 := by
    obtain ⟨U0, _, hU0⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hS_cont.abs.continuousOn
    exact ⟨|S U0|, fun U => hU0 (Set.mem_univ U)⟩
  obtain ⟨MF, hMF⟩ : ∃ MF : ℝ, ∀ U : Config4 L T, |F U| ≤ MF := by
    obtain ⟨U0, _, hU0⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hF_cont.abs.continuousOn
    exact ⟨|F U0|, fun U => hU0 (Set.mem_univ U)⟩
  have hG_bd : ∃ MG : ℝ, ∀ U : Config4 L T, |G U| ≤ MG := by
    obtain ⟨U0, _, hU0⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hG_cont.abs.continuousOn
    exact ⟨|G U0|, fun U => hU0 (Set.mem_univ U)⟩
  let C : Link4 L T → Link4 L T → ℝ := wilson4DBeckmannMatrix β
  let α : ℝ := (9 / 2 : ℝ) * β
  have hα_pos : 0 < α := by dsimp only [α]; positivity
  have hα_lt : α < 1 := by dsimp only [α]; linarith
  have hC_nn : ∀ e e', 0 ≤ C e e' := fun e e' => by unfold C wilson4DBeckmannMatrix; positivity
  have hC_diag : ∀ e, C e e = 0 := fun e => by unfold C wilson4DBeckmannMatrix stapleMult4; simp
  have hC_sum : ∀ e, ∑ e' : Link4 L T, C e e' ≤ α := fun e => by
    unfold C wilson4DBeckmannMatrix
    rw [← Finset.mul_sum]
    have h18 := (stapleSum4_diff_norm_le hL hT e).1
    have hmul := mul_le_mul_of_nonneg_left h18 (by positivity : 0 ≤ (1 / 4 : ℝ) * β)
    dsimp only [α]; linarith
  let d : Link4 L T → ℝ := fun e => (linkSetDist4 A hA e : ℝ)
  have hd_lip : ∀ e e', C e e' ≠ 0 → d e' ≤ d e + 1 := fun e e' hne => by
    have hm_ne : stapleMult4 e e' ≠ 0 := by intro h0; apply hne; unfold C wilson4DBeckmannMatrix; simp [h0]
    dsimp only [d]
    exact_mod_cast linkSetDist4_lip A hA ((stapleSum4_diff_norm_le hL hT e).2.1 e' hm_ne)
  let lam : ℝ := -Real.log α
  have hlam_pos : 0 < lam := neg_pos.mpr (Real.log_neg hα_pos hα_lt)
  let rest : Finset (Link4 L T) := Finset.univ \ B
  let q : ℝ := 1 - (1 - α) / (max rest.card 1 : ℝ)
  have hq_nn : 0 ≤ q := by
    dsimp only [q]
    have h1 : (1 : ℝ) ≤ (max rest.card 1 : ℝ) := by exact_mod_cast le_max_right rest.card 1
    linarith [div_le_self (by linarith : 0 ≤ 1 - α) h1]
  have hq_lt : q < 1 := by
    dsimp only [q]
    have hpos : 0 < (max rest.card 1 : ℝ) := by
      exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right rest.card 1)
    linarith [div_pos (by linarith : 0 < 1 - α) hpos]
  have hsweep : ∀ n : ℕ, ∃ (Fn : Config4 L T → ℝ) (vn : Link4 L T → ℝ),
      Continuous Fn ∧ (∀ U, |Fn U| ≤ MF) ∧ IsChordalLinkLip Fn vn ∧
      (∑ e : Link4 L T, Real.exp (lam * d e) * vn e ≤ ∑ e : Link4 L T, Real.exp (lam * d e) * v e) ∧
      (∑ e ∈ rest, vn e ≤ q ^ n * ∑ e ∈ rest, v e) ∧ gibbsCov S F G = gibbsCov S Fn G := by
    intro n; induction n with
    | zero => exact ⟨F, v, hF_cont, hMF, hF_lip, le_rfl, by simp, rfl⟩
    | succ n ih =>
      rcases ih with ⟨Fn, vn, hFn_cont, hFn_bd, hFn_lip, hlyap, hrem, hcov⟩
      by_cases hne : rest.Nonempty
      · obtain ⟨eStar, heStar_mem, heStar_max⟩ := Finset.exists_max_image rest vn hne
        have heStar_notB : eStar ∉ B := (Finset.mem_sdiff.mp heStar_mem).2
        let Fn1 := singleLinkCond S eStar Fn
        let vn1 := dobrushinUpdate C eStar vn
        refine ⟨Fn1, vn1, continuous_singleLinkCond_lift hS_cont hFn_cont eStar,
          fun U => abs_singleLinkCond_le hS_meas hS_bd hFn_cont.measurable hFn_bd eStar U,
          isChordalLinkLip_singleLinkCond_beckmann hL hT hβ_pos.le hFn_cont hFn_lip eStar,
          (dobrushin_lyapunov_le hα_pos hα_lt (hFn_lip.1 eStar) (hC_nn eStar) (hC_diag eStar)
            (hC_sum eStar) (hd_lip eStar)).trans hlyap, ?_, ?_⟩
        · have hstep_sum : ∑ e' ∈ rest, vn1 e' ≤ (∑ e' ∈ rest, vn e') - (1 - α) * vn eStar := by
            have hsub : ∑ e' ∈ rest, vn1 e' - ∑ e' ∈ rest, vn e' =
                vn eStar * (∑ e' ∈ rest, C eStar e') - vn eStar := by
              rw [← Finset.sum_sub_distrib]
              have hterm : ∀ e' ∈ rest, vn1 e' - vn e' =
                  (if e' = eStar then -vn eStar else C eStar e' * vn eStar) := fun e' _ => by
                by_cases h : e' = eStar <;> simp [vn1, dobrushinUpdate, h]
              rw [Finset.sum_congr rfl hterm, ← Finset.add_sum_erase _ _ heStar_mem]
              simp only [↓reduceIte]
              have hC_rest : ∑ e' ∈ rest.erase eStar, (if e' = eStar then -vn eStar else C eStar e' * vn eStar) =
                  vn eStar * ∑ e' ∈ rest, C eStar e' := by
                have h1 : ∑ e' ∈ rest.erase eStar, (if e' = eStar then -vn eStar else C eStar e' * vn eStar) =
                    ∑ e' ∈ rest.erase eStar, C eStar e' * vn eStar :=
                  Finset.sum_congr rfl fun e' he' => by simp [(Finset.mem_erase.mp he').1]
                rw [h1, Finset.mul_sum, ← Finset.add_sum_erase _ _ heStar_mem, hC_diag eStar, mul_zero, zero_add]
                exact Finset.sum_congr rfl fun e' _ => by ring
              rw [hC_rest]; ring
            have hle_sum : ∑ e' ∈ rest, C eStar e' ≤ α :=
              (Finset.sum_le_univ_sum_of_nonneg (hC_nn eStar)).trans (hC_sum eStar)
            linarith [mul_le_mul_of_nonneg_left hle_sum (hFn_lip.1 eStar)]
          have hcard_pos : (0 : ℝ) < (max rest.card 1 : ℝ) := by
            exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right rest.card 1)
          have havg : ∑ e' ∈ rest, vn e' ≤ (max rest.card 1 : ℝ) * vn eStar := by
            calc ∑ e' ∈ rest, vn e' ≤ ∑ _e' ∈ rest, vn eStar := Finset.sum_le_sum heStar_max
              _ = (rest.card : ℝ) * vn eStar := by rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ (max rest.card 1 : ℝ) * vn eStar :=
                  mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_left rest.card 1) (hFn_lip.1 eStar)
          have hge_vn : (∑ e' ∈ rest, vn e') / (max rest.card 1 : ℝ) ≤ vn eStar :=
            (div_le_iff₀ hcard_pos).mpr (by linarith)
          have hq_step : ∑ e' ∈ rest, vn1 e' ≤ q * ∑ e' ∈ rest, vn e' := by
            have := mul_le_mul_of_nonneg_left hge_vn (by linarith : 0 ≤ 1 - α)
            dsimp only [q]
            have hrew : (1 - (1 - α) / (max rest.card 1 : ℝ)) * ∑ e' ∈ rest, vn e' =
                (∑ e' ∈ rest, vn e') - (1 - α) * ((∑ e' ∈ rest, vn e') / (max rest.card 1 : ℝ)) := by ring
            linarith
          calc ∑ e' ∈ rest, vn1 e' ≤ q * ∑ e' ∈ rest, vn e' := hq_step
            _ ≤ q * (q ^ n * ∑ e' ∈ rest, v e') := mul_le_mul_of_nonneg_left hrem hq_nn
            _ = q ^ (n + 1) * ∑ e' ∈ rest, v e' := by rw [pow_succ']; ring
        · rw [hcov]; symm
          exact gibbsCov_singleLinkCond hS_meas hS_bd hFn_cont.measurable ⟨MF, hFn_bd⟩
            hG_cont.measurable hG_bd eStar fun U u => hG_dep _ _ fun e he => by
              have hne' : e ≠ eStar := fun h => heStar_notB (h ▸ he)
              simp [Function.update, hne']
      · have hempty : rest = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
        exact ⟨Fn, vn, hFn_cont, hFn_bd, hFn_lip, hlyap, by simp [hempty], hcov⟩
  let D : ℝ := (linkFinsetDist4 A B hA hB : ℝ)
  have hD : ∀ e ∈ B, D ≤ d e := fun e he => by
    dsimp only [D, d]; exact_mod_cast Finset.inf'_le (fun b => linkSetDist4 A hA b) he
  have hstep_n : ∀ n : ℕ, |gibbsCov S F G| ≤
      2 * ((∑ e : Link4 L T, Real.exp (lam * d e) * v e) * Real.exp (-lam * D) +
        q ^ n * ∑ e ∈ rest, v e) * oscG := by
    intro n
    obtain ⟨Fn, vn, hFn_cont, hFn_bd, hFn_lip, hlyap, hrem, hcov⟩ := hsweep n
    let U0 : Config4 L T := fun _ => 1
    rw [hcov, gibbsCov_eq_expect_centered hS_meas hS_bd hFn_cont.measurable ⟨MF, hFn_bd⟩
      hG_cont.measurable hG_bd (Fn U0)]
    have hB_le : ∑ e ∈ B, vn e ≤ (∑ e : Link4 L T, Real.exp (lam * d e) * v e) * Real.exp (-lam * D) := by
      have hmul : Real.exp (lam * D) * ∑ e ∈ B, vn e ≤ ∑ e : Link4 L T, Real.exp (lam * d e) * v e := by
        rw [Finset.mul_sum]
        calc ∑ e ∈ B, Real.exp (lam * D) * vn e
            ≤ ∑ e ∈ B, Real.exp (lam * d e) * vn e := Finset.sum_le_sum fun e he =>
              mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hD e he) hlam_pos.le))
                (hFn_lip.1 e)
          _ ≤ ∑ e : Link4 L T, Real.exp (lam * d e) * vn e :=
              Finset.sum_le_univ_sum_of_nonneg fun e => mul_nonneg (Real.exp_pos _).le (hFn_lip.1 e)
          _ ≤ ∑ e : Link4 L T, Real.exp (lam * d e) * v e := hlyap
      calc ∑ e ∈ B, vn e = Real.exp (-lam * D) * (Real.exp (lam * D) * ∑ e ∈ B, vn e) := by
            rw [← mul_assoc, ← Real.exp_add, show -lam * D + lam * D = 0 by ring, Real.exp_zero, one_mul]
        _ ≤ Real.exp (-lam * D) * ∑ e : Link4 L T, Real.exp (lam * d e) * v e :=
            mul_le_mul_of_nonneg_left hmul (Real.exp_pos _).le
        _ = (∑ e : Link4 L T, Real.exp (lam * d e) * v e) * Real.exp (-lam * D) := mul_comm _ _
    have hsum_split : ∑ e : Link4 L T, vn e = (∑ e ∈ B, vn e) + ∑ e ∈ rest, vn e := by
      dsimp only [rest]
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ B)]
    have habs_le : ∀ U : Config4 L T, |Fn U - Fn U0| ≤ 2 * ∑ e : Link4 L T, vn e := fun U => by
      have hlip : IsLinkLip Fn (fun e => 2 * vn e) := ⟨fun e => mul_nonneg (by norm_num) (hFn_lip.1 e),
        fun U' V' e hUV => (hFn_lip.2 U' V' e hUV).trans (by
          nlinarith [su2ChordDist_le_two_lift (U' e) (V' e), hFn_lip.1 e])⟩
      calc |Fn U - Fn U0| ≤ ∑ e : Link4 L T, 2 * vn e := hlip.abs_sub_le U U0
        _ = 2 * ∑ e : Link4 L T, vn e := (Finset.mul_sum _ _ _).symm
    exact abs_gibbsExpect_le hS_meas hS_bd
      ((hFn_cont.measurable.sub measurable_const).mul (hG_cont.measurable.sub measurable_const)) fun U => by
        dsimp only [Pi.mul_apply, Pi.sub_apply]; rw [abs_mul]
        refine mul_le_mul ?_ (gibbsExpect_sub_le_of_osc hS_meas hS_bd hG_cont.measurable hG_bd hoscG U)
          (abs_nonneg _) ?_
        · calc |Fn U - Fn U0| ≤ 2 * ∑ e : Link4 L T, vn e := habs_le U
            _ = 2 * ((∑ e ∈ B, vn e) + ∑ e ∈ rest, vn e) := by rw [hsum_split]
            _ ≤ 2 * ((∑ e : Link4 L T, Real.exp (lam * d e) * v e) * Real.exp (-lam * D) +
                q ^ n * ∑ e ∈ rest, v e) := mul_le_mul_of_nonneg_left (add_le_add hB_le hrem) (by norm_num)
        · exact mul_nonneg (by norm_num) (add_nonneg
            (mul_nonneg (Finset.sum_nonneg fun e _ => mul_nonneg (Real.exp_pos _).le (hF_lip.1 e)) (Real.exp_pos _).le)
            (mul_nonneg (pow_nonneg hq_nn n) (Finset.sum_nonneg fun e _ => hF_lip.1 e)))
  have hlim : Tendsto
      (fun n : ℕ => 2 * ((∑ e : Link4 L T, Real.exp (lam * d e) * v e) * Real.exp (-lam * D) +
        q ^ n * ∑ e ∈ rest, v e) * oscG)
      atTop (nhds (2 * ((∑ e : Link4 L T, Real.exp (lam * d e) * v e) * Real.exp (-lam * D) +
        0 * ∑ e ∈ rest, v e) * oscG)) :=
    ((((tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hq_lt).mul_const _).const_add _).const_mul 2).mul_const _
  have hle := ge_of_tendsto' hlim hstep_n
  simp only [zero_mul, add_zero] at hle
  have hsumA : ∑ e : Link4 L T, Real.exp (lam * d e) * v e = ∑ e ∈ A, v e := by
    rw [← Finset.sum_subset (Finset.subset_univ A)]
    · refine Finset.sum_congr rfl fun e he => by
        dsimp only [d]; rw [linkSetDist4_eq_zero_of_mem hA he, Nat.cast_zero, mul_zero, Real.exp_zero, one_mul]
    · intro e _ he; rw [hv_supp e he, mul_zero]
  rw [hsumA] at hle; dsimp only [lam, α, D] at hle; linarith

/-- **Unconditional `16×` Literal 4D `SU(2)` Polyakov-Loop Confinement (`0 < β < 2 / 9`):**
For ALL `L, T ≥ 2`, ALL `0 < β < 2 / 9`, and ALL spatial sites `x, y`:
`|E_{L,T,β}[P(x) P(y)]| ≤ 4 T * exp (-(-log ((9/2) * β)) * spatialDist3 x y)`. -/
theorem wilson4D_polyakov_confinement_two_ninths (L T : ℕ) [NeZero L] [NeZero T]
    (hL : 2 ≤ L) (hT : 2 ≤ T)
    {β : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < 2 / 9)
    (x y : Fin L × Fin L × Fin L) :
    |wilsonExpect4 L T β (fun U => polyakovLoop4 U x * polyakovLoop4 U y)| ≤
      4 * (T : ℝ) * Real.exp (-(-Real.log ((9 / 2 : ℝ) * β)) * (spatialDist3 x y : ℝ)) := by
  let A : Finset (Link4 L T) := Finset.univ.image fun t : Fin T => ((x.1, x.2.1, x.2.2, t), (3 : Fin 4))
  let B : Finset (Link4 L T) := Finset.univ.image fun t : Fin T => ((y.1, y.2.1, y.2.2, t), (3 : Fin 4))
  have hA : A.Nonempty := ⟨((x.1, x.2.1, x.2.2, 0), 3), Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩⟩
  have hB : B.Nonempty := ⟨((y.1, y.2.1, y.2.2, 0), 3), Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩⟩
  have hcov_eq : wilsonExpect4 L T β (fun U => polyakovLoop4 U x * polyakovLoop4 U y) =
      wilsonCov4 L T β (fun U => polyakovLoop4 U x) (fun U => polyakovLoop4 U y) := by
    unfold wilsonCov4; rw [wilson4D_polyakov_zero L T β x, zero_mul, sub_zero]
  rw [hcov_eq]
  have hfold_chord : ∀ (l : List (Fin T)) (hl : l.Nodup) (t₀ : Fin T)
      (a b : SU2) (g₁ g₂ : Fin T → SU2), (∀ t, t ≠ t₀ → g₁ t = g₂ t) →
      su2ChordDist (l.foldl (fun acc t => acc * g₁ t) a) (l.foldl (fun acc t => acc * g₂ t) b) ≤
        (if t₀ ∈ l then su2ChordDist (g₁ t₀) (g₂ t₀) else 0) + su2ChordDist a b := by
    intro l; induction l with
    | nil => intro _ _ a b _ _ _; simp
    | cons hd tl ih =>
      intro hl t₀ a b g₁ g₂ hneq
      rw [List.nodup_cons] at hl; simp only [List.foldl_cons, List.mem_cons]
      by_cases hhd : hd = t₀
      · subst hhd
        have htl_eq : ∀ t ∈ tl, g₁ t = g₂ t := fun t ht => hneq t (fun h => hl.1 (h ▸ ht))
        have hfold_eq : ∀ (l' : List (Fin T)), (∀ t ∈ l', g₁ t = g₂ t) → ∀ (p q : SU2),
            su2ChordDist (l'.foldl (fun acc t => acc * g₁ t) p) (l'.foldl (fun acc t => acc * g₂ t) q) =
            su2ChordDist p q := by
          intro l'; induction l' with
          | nil => intro _ p q; rfl
          | cons t' tl' iht =>
            intro htl' p q; simp only [List.foldl_cons]
            rw [htl' t' (by simp), iht (fun t ht => htl' t (by simp [ht])), su2ChordDist_mul_right_lift]
        rw [hfold_eq tl htl_eq]; simp only [true_or, ↓reduceIte]
        have htri : ∀ p q r : SU2, su2ChordDist p r ≤ su2ChordDist p q + su2ChordDist q r := fun p q r => by
          unfold su2ChordDist su2ChordSq
          have hsub : p.1 - r.1 = (p.1 - q.1) + (q.1 - r.1) := by funext k; simp
          rw [hsub]
          have ha := qnormSq_nonneg (p.1 - q.1); have hb := qnormSq_nonneg (q.1 - r.1)
          have hcs := qdot_sq_le (p.1 - q.1) (q.1 - r.1)
          have hdot : qdot (p.1 - q.1) (q.1 - r.1) ≤ Real.sqrt (qnormSq (p.1 - q.1)) * Real.sqrt (qnormSq (q.1 - r.1)) := by
            have hsq : (qdot (p.1 - q.1) (q.1 - r.1)) ^ 2 ≤ (Real.sqrt (qnormSq (p.1 - q.1)) * Real.sqrt (qnormSq (q.1 - r.1))) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt ha, Real.sq_sqrt hb]; exact hcs
            have habs := sq_le_sq.mp hsq
            rw [abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))] at habs
            exact (le_abs_self _).trans habs
          have hexp : qnormSq ((p.1 - q.1) + (q.1 - r.1)) = qnormSq (p.1 - q.1) + qnormSq (q.1 - r.1) + 2 * qdot (p.1 - q.1) (q.1 - r.1) := by
            unfold qnormSq qdot; simp only [Pi.add_apply]; ring
          rw [Real.sqrt_le_iff]; refine ⟨by positivity, ?_⟩
          rw [hexp, add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]; linarith
        calc su2ChordDist (a * g₁ hd) (b * g₂ hd)
            ≤ su2ChordDist (a * g₁ hd) (a * g₂ hd) + su2ChordDist (a * g₂ hd) (b * g₂ hd) := htri _ _ _
          _ = su2ChordDist (g₁ hd) (g₂ hd) + su2ChordDist a b := by
              rw [su2ChordDist_mul_left_lift, su2ChordDist_mul_right_lift]
      · simp only [Ne.symm hhd, false_or, hneq hd hhd]
        simpa [su2ChordDist_mul_right_lift] using ih hl.2 t₀ (a * g₂ hd) (b * g₂ hd) g₁ g₂ hneq
  let v : Link4 L T → ℝ := fun e => if e ∈ A then 1 else 0
  have hF_lip : IsChordalLinkLip (fun U : Config4 L T => polyakovLoop4 U x) v := by
    refine ⟨fun e => by dsimp only [v]; split_ifs <;> norm_num, fun U V e hUV => ?_⟩
    dsimp only [v]
    by_cases he : e ∈ A
    · simp only [he, ↓reduceIte, one_mul]
      obtain ⟨t₀, _, rfl⟩ := Finset.mem_image.mp he
      have htr_le : ∀ p q : SU2, |SU2.normTrace p - SU2.normTrace q| ≤ su2ChordDist p q := fun p q => by
        unfold SU2.normTrace su2ChordDist su2ChordSq
        rw [Real.le_sqrt (abs_nonneg _) (qnormSq_nonneg _), sq_abs]
        unfold qnormSq qdot; simp only [Pi.sub_apply]
        nlinarith [sq_nonneg (p.1 1 - q.1 1), sq_nonneg (p.1 2 - q.1 2), sq_nonneg (p.1 3 - q.1 3)]
      refine (htr_le _ _).trans ?_
      unfold polyakovHol4
      have h1 := hfold_chord (List.finRange T) (List.nodup_finRange T) t₀ 1 1
        (fun t => U ((x.1, x.2.1, x.2.2, t), 3)) (fun t => V ((x.1, x.2.1, x.2.2, t), 3))
        fun t ht => hUV _ (fun h => ht (by injection h with hs; injection hs with _ hs2; injection hs2 with _ hs3; exact (Prod.mk.inj hs3).2))
      have h0 : su2ChordDist (1 : SU2) 1 = 0 := by unfold su2ChordDist su2ChordSq qnormSq qdot; simp
      simpa [List.mem_finRange t₀, h0] using h1
    · simp only [he, ↓reduceIte, zero_mul]
      have heq : polyakovLoop4 U x = polyakovLoop4 V x :=
        polyakovLoop4_dep x fun t => hUV _ fun h => he (h ▸ Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩)
      simp [heq]
  have hoscG : ∀ U V : Config4 L T, |polyakovLoop4 U y - polyakovLoop4 V y| ≤ 2 := fun U V => by
    unfold polyakovLoop4
    linarith [abs_sub (SU2.normTrace (polyakovHol4 U y)) (SU2.normTrace (polyakovHol4 V y)),
      SU2.abs_normTrace_le_one (polyakovHol4 U y), SU2.abs_normTrace_le_one (polyakovHol4 V y)]
  have hdec := wilson4D_strong_coupling_decay_two_ninths L T hL hT hβ_pos hβ_lt A B hA hB
    (continuous_polyakovLoop4_lift x) hF_lip (fun e he => by dsimp only [v]; simp [he])
    (continuous_polyakovLoop4_lift y)
    (fun U V h => polyakovLoop4_dep y fun t => h _ (Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩)) hoscG
  have hsumA : ∑ e ∈ A, v e ≤ (T : ℝ) := by
    have h1 : ∑ e ∈ A, v e = ∑ _e ∈ A, (1 : ℝ) := Finset.sum_congr rfl fun e he => by simp [v, he]
    calc ∑ e ∈ A, v e = (A.card : ℝ) := by rw [h1]; simp
      _ ≤ (T : ℝ) := by exact_mod_cast (Finset.card_image_le.trans (by simp))
  have hdist : spatialDist3 x y ≤ linkFinsetDist4 A B hA hB := by
    unfold linkFinsetDist4
    refine Finset.le_inf' hB _ fun b hb => ?_
    obtain ⟨t₂, _, rfl⟩ := Finset.mem_image.mp hb
    unfold linkSetDist4
    refine Finset.le_inf' hA _ fun a ha => ?_
    obtain ⟨t₁, _, rfl⟩ := Finset.mem_image.mp ha
    simp only [linkDist4, siteDist4, spatialDist3, max_le_iff]
    exact ⟨le_trans (le_max_left _ _) (le_max_left _ _), le_trans (le_max_right _ _) (le_max_left _ _),
      le_trans (le_max_left _ _) (le_max_right _ _)⟩
  have hlam : 0 < -Real.log ((9 / 2 : ℝ) * β) := neg_pos.mpr (Real.log_neg (by positivity) (by linarith))
  calc |wilsonCov4 L T β (fun U => polyakovLoop4 U x) (fun U => polyakovLoop4 U y)|
      ≤ 2 * (∑ e ∈ A, v e) * 2 * Real.exp (-(-Real.log ((9 / 2 : ℝ) * β)) * (linkFinsetDist4 A B hA hB : ℝ)) := hdec
    _ ≤ 4 * (T : ℝ) * Real.exp (-(-Real.log ((9 / 2 : ℝ) * β)) * (spatialDist3 x y : ℝ)) := by
        refine mul_le_mul (by linarith) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by positivity)
        have hdist_r : (spatialDist3 x y : ℝ) ≤ (linkFinsetDist4 A B hA hB : ℝ) := by exact_mod_cast hdist
        nlinarith

end IsotropicTwoNinths

/-! ## Section 2: Literal Periodic Temporal-Axial 4D `SU(2)` Decay & `O(1)` Polyakov Confinement (`0 < β < 2 / (5 + √10)`) -/

section PeriodicTemporalAxialBeckmann

private lemma axialPFWeight_pos_lift {L T : ℕ} [NeZero L] [NeZero T] (e : Link4 L T) :
    0 < axialPFWeight e := by
  unfold axialPFWeight
  split_ifs
  · have h3 : (3 : ℝ) < Real.sqrt 10 := by
      have hsq : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
      nlinarith [Real.sqrt_nonneg 10]
    linarith
  · norm_num

private lemma one_le_axialPFWeight_lift {L T : ℕ} [NeZero L] [NeZero T] (e : Link4 L T) :
    1 ≤ axialPFWeight e := by
  unfold axialPFWeight
  split_ifs
  · have h3 : (3 : ℝ) < Real.sqrt 10 := by
      have hsq : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
      nlinarith [Real.sqrt_nonneg 10]
    linarith
  · norm_num

private lemma dobrushin_weighted_lyapunov_lift {E : Type*} [Fintype E] [DecidableEq E]
    {C : E → E → ℝ} {w d v : E → ℝ} {α : ℝ} (hα_pos : 0 < α) (hα_lt : α < 1)
    {e₀ : E} (hv0 : 0 ≤ v e₀) (hw_nn : ∀ e, 0 ≤ w e) (hC_nn : ∀ e', 0 ≤ C e₀ e')
    (hC_diag : C e₀ e₀ = 0)
    (hC_wsum : ∑ e' : E, C e₀ e' * w e' ≤ α * w e₀)
    (hd_lip : ∀ e', C e₀ e' ≠ 0 → d e' ≤ d e₀ + 1) :
    let lam := -Real.log α
    ∑ e' : E, Real.exp (lam * d e') * w e' * dobrushinUpdate C e₀ v e' ≤
      ∑ e' : E, Real.exp (lam * d e') * w e' * v e' := by
  intro lam
  have hlam_pos : 0 < lam := neg_pos.mpr (Real.log_neg hα_pos hα_lt)
  have hdiff : (∑ e' : E, Real.exp (lam * d e') * w e' * dobrushinUpdate C e₀ v e') -
      (∑ e' : E, Real.exp (lam * d e') * w e' * v e') =
      v e₀ * ((∑ e' : E, Real.exp (lam * d e') * w e' * C e₀ e') -
        Real.exp (lam * d e₀) * w e₀) := by
    rw [← Finset.sum_sub_distrib]
    have hpt : ∀ e' : E,
        Real.exp (lam * d e') * w e' * dobrushinUpdate C e₀ v e' -
          Real.exp (lam * d e') * w e' * v e' =
        if e' = e₀ then -(Real.exp (lam * d e₀) * w e₀ * v e₀)
        else Real.exp (lam * d e') * w e' * (C e₀ e' * v e₀) := fun e' => by
      by_cases h : e' = e₀
      · subst h; simp [dobrushinUpdate]
      · simp [dobrushinUpdate, h]; ring
    rw [Finset.sum_congr rfl fun e' _ => hpt e', ← Finset.add_sum_erase _ _ (Finset.mem_univ e₀)]
    simp only [↓reduceIte]
    have h1 : ∑ e' ∈ Finset.univ.erase e₀,
        (if e' = e₀ then -(Real.exp (lam * d e₀) * w e₀ * v e₀)
         else Real.exp (lam * d e') * w e' * (C e₀ e' * v e₀)) =
        v e₀ * ∑ e' : E, Real.exp (lam * d e') * w e' * C e₀ e' := by
      rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ e₀), hC_diag, mul_zero, mul_zero, zero_add]
      refine Finset.sum_congr rfl fun e' he' => by simp [(Finset.mem_erase.mp he').1]; ring
    rw [h1]; ring
  have hbound : ∑ e' : E, Real.exp (lam * d e') * w e' * C e₀ e' ≤ Real.exp (lam * d e₀) * w e₀ := by
    calc ∑ e' : E, Real.exp (lam * d e') * w e' * C e₀ e'
        ≤ ∑ e' : E, Real.exp (lam * (d e₀ + 1)) * (C e₀ e' * w e') := by
          refine Finset.sum_le_sum fun e' _ => ?_
          by_cases h0 : C e₀ e' = 0
          · simp [h0]
          · have h1 := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hd_lip e' h0) hlam_pos.le)
            have h2 := mul_le_mul_of_nonneg_right h1 (mul_nonneg (hC_nn e') (hw_nn e'))
            linarith
      _ = Real.exp (lam * (d e₀ + 1)) * ∑ e' : E, C e₀ e' * w e' := (Finset.mul_sum _ _ _).symm
      _ ≤ Real.exp (lam * (d e₀ + 1)) * (α * w e₀) := mul_le_mul_of_nonneg_left hC_wsum (Real.exp_pos _).le
      _ = Real.exp (lam * d e₀) * (Real.exp lam * α) * w e₀ := by
          rw [mul_add, mul_one, Real.exp_add]; ring
      _ = Real.exp (lam * d e₀) * w e₀ := by
          have hexp : Real.exp lam * α = 1 := by
            dsimp only [lam]; rw [Real.exp_neg, Real.exp_log hα_pos]; exact inv_mul_cancel₀ hα_pos.ne'
          rw [hexp, mul_one]
  nlinarith [mul_nonpos_of_nonneg_of_nonpos hv0 (sub_nonpos.mpr hbound)]

private lemma isChordalLinkLip_singleLinkCond_axial_beckmann {L T : ℕ} [NeZero L] [NeZero T]
    (hL : 2 ≤ L) (hT : 2 ≤ T) {β : ℝ} (hβ : 0 ≤ β)
    {F : Config4 L T → ℝ} {v : Link4 L T → ℝ}
    (hF_cont : Continuous F) (hF_lip : IsChordalLinkLip F v)
    (hF_free : ∀ U : Config4 L T, F (fixTemporalAxial4 U) = F U)
    (hv_free : ∀ e, isTemporalAxialLink e → v e = 0)
    (e₀ : Link4 L T) (he₀ : ¬isTemporalAxialLink e₀) :
    IsChordalLinkLip (singleLinkCond (fun U => wilsonAction4 β (fixTemporalAxial4 U)) e₀ F)
      (dobrushinUpdate (wilson4DAxialMatrixOf (1 / 4 : ℝ) β) e₀ v) ∧
    (∀ U : Config4 L T,
      singleLinkCond (fun W => wilsonAction4 β (fixTemporalAxial4 W)) e₀ F (fixTemporalAxial4 U) =
      singleLinkCond (fun W => wilsonAction4 β (fixTemporalAxial4 W)) e₀ F U) ∧
    (∀ e, isTemporalAxialLink e → dobrushinUpdate (wilson4DAxialMatrixOf (1 / 4 : ℝ) β) e₀ v e = 0) := by
  have hupd_fix : ∀ (U : Config4 L T) (u : SU2),
      fixTemporalAxial4 (Function.update U e₀ u) = Function.update (fixTemporalAxial4 U) e₀ u := fun U u => by
    funext l; by_cases hl : l = e₀
    · subst hl; simp [fixTemporalAxial4, he₀]
    · simp [fixTemporalAxial4, Function.update, hl]
  have hcond_eq : ∀ U : Config4 L T,
      singleLinkCond (fun W => wilsonAction4 β (fixTemporalAxial4 W)) e₀ F U =
      su2Expect (fun k => β * stapleSum4 (fixTemporalAxial4 U) e₀ k)
        (fun u => F (Function.update (fixTemporalAxial4 U) e₀ u)) := fun U => by
    have h1 := singleLinkCond_wilsonAction4_eq_su2Expect hL hT β e₀ F (fixTemporalAxial4 U)
    rw [← h1]
    unfold singleLinkCond singleLinkZ
    have hptF : ∀ u : SU2, F (Function.update U e₀ u) = F (Function.update (fixTemporalAxial4 U) e₀ u) := fun u => by
      rw [← hF_free (Function.update U e₀ u), hupd_fix]
    simp_rw [hupd_fix, hptF]
  have hfree_out : ∀ U : Config4 L T,
      singleLinkCond (fun W => wilsonAction4 β (fixTemporalAxial4 W)) e₀ F (fixTemporalAxial4 U) =
      singleLinkCond (fun W => wilsonAction4 β (fixTemporalAxial4 W)) e₀ F U := fun U => by
    rw [hcond_eq, hcond_eq]
    have hidem : fixTemporalAxial4 (fixTemporalAxial4 U) = fixTemporalAxial4 U := by
      funext l; unfold fixTemporalAxial4; split_ifs <;> rfl
    rw [hidem]
  have hv_free_out : ∀ e, isTemporalAxialLink e →
      dobrushinUpdate (wilson4DAxialMatrixOf (1 / 4 : ℝ) β) e₀ v e = 0 := fun e he => by
    unfold dobrushinUpdate wilson4DAxialMatrixOf axialFreeStapleMult4
    by_cases h : e = e₀
    · simp [h]
    · simp [h, he, hv_free e he]
  refine ⟨⟨fun e => by
    unfold dobrushinUpdate wilson4DAxialMatrixOf
    split_ifs
    · exact le_rfl
    · exact add_nonneg (hF_lip.1 e) (mul_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg _)) (hF_lip.1 e₀)),
    fun U V e hUV => ?_⟩, hfree_out, hv_free_out⟩
  by_cases hax : isTemporalAxialLink e
  · have hfix_eq : fixTemporalAxial4 U = fixTemporalAxial4 V := by
      funext l; unfold fixTemporalAxial4; split_ifs with hl
      · rfl
      · exact hUV l (fun h => hl (h ▸ hax))
    rw [hcond_eq U, hcond_eq V, hfix_eq, sub_self, abs_zero, hv_free_out e hax, zero_mul]
  · by_cases he : e = e₀
    · subst he
      have hfix_upd : ∀ u : SU2,
          Function.update (fixTemporalAxial4 U) e u = Function.update (fixTemporalAxial4 V) e u := fun u => by
        funext l; by_cases hl : l = e
        · subst hl; simp
        · simp [Function.update, hl, fixTemporalAxial4, hUV l hl]
      have hEq : singleLinkCond (fun W => wilsonAction4 β (fixTemporalAxial4 W)) e F U =
          singleLinkCond (fun W => wilsonAction4 β (fixTemporalAxial4 W)) e F V := by
        unfold singleLinkCond singleLinkZ
        have h1 : ∀ u : SU2, fixTemporalAxial4 (Function.update U e u) =
            fixTemporalAxial4 (Function.update V e u) := fun u => by
          rw [hupd_fix, hupd_fix, hfix_upd]
        have h2 : ∀ u : SU2, F (Function.update U e u) = F (Function.update V e u) := fun u => by
          rw [← hF_free (Function.update U e u), ← hF_free (Function.update V e u), h1]
        simp_rw [h1, h2]
      rw [hEq, sub_self, abs_zero]; unfold dobrushinUpdate; simp
    · rw [hcond_eq U, hcond_eq V]
      set Uf := fixTemporalAxial4 U; set Vf := fixTemporalAxial4 V
      have hUVf : ∀ l, l ≠ e → Uf l = Vf l := fun l hl => by
        dsimp only [Uf, Vf, fixTemporalAxial4]; split_ifs <;> [rfl; exact hUV l hl]
      have hUe : Uf e = U e := by dsimp only [Uf, fixTemporalAxial4]; simp [hax]
      have hVe : Vf e = V e := by dsimp only [Vf, fixTemporalAxial4]; simp [hax]
      set VU : Fin 4 → ℝ := fun k => β * stapleSum4 Uf e₀ k
      set VV : Fin 4 → ℝ := fun k => β * stapleSum4 Vf e₀ k
      set fU : SU2 → ℝ := fun u => F (Function.update Uf e₀ u)
      set fV : SU2 → ℝ := fun u => F (Function.update Vf e₀ u)
      have hupd_c : ∀ W : Config4 L T, Continuous (fun u : SU2 => Function.update W e₀ u) := fun W =>
        continuous_pi fun x => by
          by_cases hx : x = e₀
          · subst hx; convert continuous_id using 1; ext u; simp
          · simpa [Function.update, hx] using continuous_const
      have htri : |su2Expect VU fU - su2Expect VV fV| ≤
          |su2Expect VU fU - su2Expect VU fV| + |su2Expect VU fV - su2Expect VV fV| := by
        simpa using abs_sub_le (su2Expect VU fU) (su2Expect VU fV) (su2Expect VV fV)
      have hterm1 : |su2Expect VU fU - su2Expect VU fV| ≤ v e * su2ChordDist (U e) (V e) := by
        unfold su2Expect; rw [← sub_div, abs_div, abs_of_pos (su2Z_pos_lift VU)]
        have hiU : Integrable (fun u : SU2 => fU u * Real.exp (qdot u.1 VU)) su2Haar :=
          ((hF_cont.comp (hupd_c Uf)).mul (continuous_qdot_su2_lift VU).rexp).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        have hiV : Integrable (fun u : SU2 => fV u * Real.exp (qdot u.1 VU)) su2Haar :=
          ((hF_cont.comp (hupd_c Vf)).mul (continuous_qdot_su2_lift VU).rexp).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        rw [← integral_sub hiU hiV]
        have hbd : |∫ u : SU2, (fU u * Real.exp (qdot u.1 VU) - fV u * Real.exp (qdot u.1 VU)) ∂su2Haar| ≤
            (v e * su2ChordDist (U e) (V e)) * su2Z VU := by
          calc |∫ u : SU2, (fU u * Real.exp (qdot u.1 VU) - fV u * Real.exp (qdot u.1 VU)) ∂su2Haar|
              ≤ ∫ u : SU2, |fU u * Real.exp (qdot u.1 VU) - fV u * Real.exp (qdot u.1 VU)| ∂su2Haar :=
                abs_integral_le_integral_abs
            _ ≤ ∫ u : SU2, (v e * su2ChordDist (U e) (V e)) * Real.exp (qdot u.1 VU) ∂su2Haar := by
                refine integral_mono (hiU.sub hiV).abs
                  ((continuous_const.mul (continuous_qdot_su2_lift VU).rexp).integrable_of_hasCompactSupport
                    (HasCompactSupport.of_compactSpace _)) fun u => ?_
                rw [← sub_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
                refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
                have hdiff : ∀ l, l ≠ e → Function.update Uf e₀ u l = Function.update Vf e₀ u l := fun l hl => by
                  by_cases hl0 : l = e₀
                  · subst hl0; simp
                  · simp [Function.update, hl0, hUVf l hl]
                have h1 := hF_lip.2 (Function.update Uf e₀ u) (Function.update Vf e₀ u) e hdiff
                simp only [Function.update, he, ↓reduceDIte, hUe, hVe] at h1
                exact h1
            _ = (v e * su2ChordDist (U e) (V e)) * su2Z VU := by
                unfold su2Z; rw [MeasureTheory.integral_const_mul]
        exact (div_le_iff₀ (su2Z_pos_lift VU)).mpr hbd
      have hterm2 : |su2Expect VU fV - su2Expect VV fV| ≤
          wilson4DAxialMatrixOf (1 / 4 : ℝ) β e₀ e * v e₀ * su2ChordDist (U e) (V e) := by
        have hfV_lip : ∀ u w : SU2, |fV u - fV w| ≤ v e₀ * su2ChordDist u w := fun u w => by
          have h1 := hF_lip.2 (Function.update Vf e₀ u) (Function.update Vf e₀ w) e₀ fun l hl => by
            simp [Function.update, hl]
          simpa only [fV, Function.update_self] using h1
        have hlip := su2_boltzmann_chordal_w1_quarter_scaled VV VU (hF_lip.1 e₀) hfV_lip
        have hnorm : Real.sqrt (qnormSq (VU - VV)) ≤
            β * (axialFreeStapleMult4 e₀ e : ℝ) * su2ChordDist (U e) (V e) := by
          have hscale : qnormSq (VU - VV) = β ^ 2 * qnormSq (stapleSum4 Uf e₀ - stapleSum4 Vf e₀) := by
            unfold qnormSq qdot VU VV; simp only [Pi.sub_apply]; ring
          rw [hscale, Real.sqrt_mul (sq_nonneg β), Real.sqrt_sq hβ]
          have hst := ((stapleSum4_diff_norm_le hL hT e₀).2.2 e he Uf Vf hUVf).1
          rw [hUe, hVe] at hst
          have hmult : axialFreeStapleMult4 e₀ e = stapleMult4 e₀ e := by
            unfold axialFreeStapleMult4; simp [he₀, hax]
          rw [hmult]; nlinarith [mul_le_mul_of_nonneg_left hst hβ]
        calc |su2Expect VU fV - su2Expect VV fV|
            ≤ (1 / 4 : ℝ) * v e₀ * Real.sqrt (qnormSq (VU - VV)) := hlip
          _ ≤ (1 / 4 : ℝ) * v e₀ * (β * (axialFreeStapleMult4 e₀ e : ℝ) * su2ChordDist (U e) (V e)) :=
              mul_le_mul_of_nonneg_left hnorm (mul_nonneg (by positivity) (hF_lip.1 e₀))
          _ = wilson4DAxialMatrixOf (1 / 4 : ℝ) β e₀ e * v e₀ * su2ChordDist (U e) (V e) := by
              unfold wilson4DAxialMatrixOf; ring
      have hupd_eq : dobrushinUpdate (wilson4DAxialMatrixOf (1 / 4 : ℝ) β) e₀ v e =
          v e + wilson4DAxialMatrixOf (1 / 4 : ℝ) β e₀ e * v e₀ := by
        unfold dobrushinUpdate; simp [he]
      rw [hupd_eq, add_mul]; linarith

/-- **Unconditional `17.64×` Literal Periodic Temporal-Axial 4D `SU(2)` Exponential Decay
(`0 < β < 2 / (5 + √10) ≈ 0.24503`):**
Combines `su2_boltzmann_chordal_w1_quarter` (`cW1 = 1/4`) with periodic temporal-axial
Perron–Frobenius gauge fixing (`10 + 2 √10`), pushing unconditional literal periodic 4D
`wilsonCov4` decay strictly past BOTH `2 / 9 ≈ 0.22222` AND `√3 / (5 + √10) ≈ 0.21220`! -/
theorem wilson4D_temporal_axial_beckmann_decay (L T : ℕ) [NeZero L] [NeZero T]
    (hL : 2 ≤ L) (hT : 2 ≤ T)
    {β : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < 2 / (5 + Real.sqrt 10))
    (A B : Finset (Link4 L T)) (hA : A.Nonempty) (hB : B.Nonempty)
    {F G : Config4 L T → ℝ} {v : Link4 L T → ℝ} {oscG : ℝ}
    (hF_cont : Continuous F) (hG_cont : Continuous G)
    (hF_inv : ∀ (g : Site4 L T → SU2) (U : Config4 L T), F (gaugeTransform4 g U) = F U)
    (hG_inv : ∀ (g : Site4 L T → SU2) (U : Config4 L T), G (gaugeTransform4 g U) = G U)
    (hF_lip : IsChordalLinkLip (fun U => F (fixTemporalAxial4 U)) v)
    (hv_supp : ∀ e, e ∉ A → v e = 0)
    (hv_free : ∀ e, isTemporalAxialLink e → v e = 0)
    (hG_dep : ∀ U V : Config4 L T, (∀ e ∈ B, U e = V e) → G (fixTemporalAxial4 U) = G (fixTemporalAxial4 V))
    (hoscG : ∀ U V : Config4 L T, |G (fixTemporalAxial4 U) - G (fixTemporalAxial4 V)| ≤ oscG) :
    |wilsonCov4 L T β F G| ≤
      (2 * ∑ e ∈ A, axialPFWeight e * v e) * oscG *
        Real.exp (-(-Real.log (((5 + Real.sqrt 10) / 2) * β)) *
          (linkFinsetDist4 A B hA hB : ℝ)) := by
  rw [wilsonCov4_temporal_axial_reduction L T β hF_cont hG_cont hF_inv hG_inv]
  have hfix_cont : Continuous (fixTemporalAxial4 (L := L) (T := T)) :=
    continuous_pi fun e => by
      unfold fixTemporalAxial4; split_ifs <;> [exact continuous_const; exact continuous_apply e]
  set S : Config4 L T → ℝ := fun U => wilsonAction4 β (fixTemporalAxial4 U)
  set F0 : Config4 L T → ℝ := fun U => F (fixTemporalAxial4 U)
  set G0 : Config4 L T → ℝ := fun U => G (fixTemporalAxial4 U)
  have hS_cont : Continuous S := (continuous_wilsonAction4 β).comp hfix_cont
  have hF0_cont : Continuous F0 := hF_cont.comp hfix_cont
  have hG0_cont : Continuous G0 := hG_cont.comp hfix_cont
  have hS_meas : Measurable S := hS_cont.measurable
  have hS_bd : ∃ B0 : ℝ, ∀ U : Config4 L T, |S U| ≤ B0 := by
    obtain ⟨U0, _, hU0⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hS_cont.abs.continuousOn
    exact ⟨|S U0|, fun U => hU0 (Set.mem_univ U)⟩
  obtain ⟨MF, hMF⟩ : ∃ MF : ℝ, ∀ U : Config4 L T, |F0 U| ≤ MF := by
    obtain ⟨U0, _, hU0⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hF0_cont.abs.continuousOn
    exact ⟨|F0 U0|, fun U => hU0 (Set.mem_univ U)⟩
  obtain ⟨MG, hMG⟩ : ∃ MG : ℝ, ∀ U : Config4 L T, |G0 U| ≤ MG := by
    obtain ⟨U0, _, hU0⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hG0_cont.abs.continuousOn
    exact ⟨|G0 U0|, fun U => hU0 (Set.mem_univ U)⟩
  let C : Link4 L T → Link4 L T → ℝ := wilson4DAxialMatrixOf (1 / 4 : ℝ) β
  let α : ℝ := ((5 + Real.sqrt 10) / 2) * β
  have h5s10 : (0 : ℝ) < 5 + Real.sqrt 10 := by positivity
  have hα_pos : 0 < α := by dsimp only [α]; positivity
  have hα_lt : α < 1 := by
    dsimp only [α]
    have hmul := mul_lt_mul_of_pos_left hβ_lt (show (0 : ℝ) < (5 + Real.sqrt 10) / 2 by positivity)
    have hcancel : (5 + Real.sqrt 10) / 2 * (2 / (5 + Real.sqrt 10)) = 1 := by field_simp [h5s10.ne']
    linarith
  have hC_nn : ∀ e e', 0 ≤ C e e' := fun e e' => by unfold C wilson4DAxialMatrixOf; positivity
  have hC_diag : ∀ e, C e e = 0 := fun e => by unfold C wilson4DAxialMatrixOf axialFreeStapleMult4 stapleMult4; simp
  have hC_wsum : ∀ e, ∑ e' : Link4 L T, C e e' * axialPFWeight e' ≤ α * axialPFWeight e := fun e => by
    unfold C wilson4DAxialMatrixOf
    have hpull : ∑ e' : Link4 L T, ((1 / 4 : ℝ) * β * (axialFreeStapleMult4 e e' : ℝ)) * axialPFWeight e' =
        ((1 / 4 : ℝ) * β) * ∑ e' : Link4 L T, (axialFreeStapleMult4 e e' : ℝ) * axialPFWeight e' := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e' _ => by ring
    rw [hpull]
    have hpf := axialFreeStapleMult4_pf_row_sum hL hT e
    have hmul := mul_le_mul_of_nonneg_left hpf (by positivity : 0 ≤ (1 / 4 : ℝ) * β)
    dsimp only [α]; linarith
  let d : Link4 L T → ℝ := fun e => (linkSetDist4 A hA e : ℝ)
  have hd_lip : ∀ e e', C e e' ≠ 0 → d e' ≤ d e + 1 := fun e e' hne => by
    have hm_ne : stapleMult4 e e' ≠ 0 := by
      intro h0; apply hne; unfold C wilson4DAxialMatrixOf axialFreeStapleMult4; simp [h0]
    dsimp only [d]
    exact_mod_cast linkSetDist4_lip A hA ((stapleSum4_diff_norm_le hL hT e).2.1 e' hm_ne)
  let lam : ℝ := -Real.log α
  have hlam_pos : 0 < lam := neg_pos.mpr (Real.log_neg hα_pos hα_lt)
  let restFree : Finset (Link4 L T) := (Finset.univ \ B).filter (fun e => ¬isTemporalAxialLink e)
  let q : ℝ := 1 - (1 - α) / (max restFree.card 1 : ℝ)
  have hq_nn : 0 ≤ q := by
    dsimp only [q]
    have h1 : (1 : ℝ) ≤ (max restFree.card 1 : ℝ) := by exact_mod_cast le_max_right restFree.card 1
    linarith [div_le_self (by linarith : 0 ≤ 1 - α) h1]
  have hq_lt : q < 1 := by
    dsimp only [q]
    have hpos : 0 < (max restFree.card 1 : ℝ) := by
      exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right restFree.card 1)
    linarith [div_pos (by linarith : 0 < 1 - α) hpos]
  have hF0_free : ∀ U : Config4 L T, F0 (fixTemporalAxial4 U) = F0 U := fun U => by
    dsimp only [F0]; congr 1; funext e; unfold fixTemporalAxial4; split_ifs <;> rfl
  have hsweep : ∀ n : ℕ, ∃ (Fn : Config4 L T → ℝ) (vn : Link4 L T → ℝ),
      Continuous Fn ∧ (∀ U, |Fn U| ≤ MF) ∧ IsChordalLinkLip Fn vn ∧
      (∀ U, Fn (fixTemporalAxial4 U) = Fn U) ∧
      (∀ e, isTemporalAxialLink e → vn e = 0) ∧
      (∑ e : Link4 L T, Real.exp (lam * d e) * axialPFWeight e * vn e ≤
        ∑ e : Link4 L T, Real.exp (lam * d e) * axialPFWeight e * v e) ∧
      (∑ e ∈ restFree, axialPFWeight e * vn e ≤ q ^ n * ∑ e ∈ restFree, axialPFWeight e * v e) ∧
      gibbsCov S F0 G0 = gibbsCov S Fn G0 := by
    intro n; induction n with
    | zero => exact ⟨F0, v, hF0_cont, hMF, hF_lip, hF0_free, hv_free, le_rfl, by simp, rfl⟩
    | succ n ih =>
      rcases ih with ⟨Fn, vn, hFn_cont, hFn_bd, hFn_lip, hFn_free, hvn_free, hlyap, hrem, hcov⟩
      by_cases hne : restFree.Nonempty
      · obtain ⟨eStar, heStar_mem, heStar_max⟩ :=
          Finset.exists_max_image restFree (fun e => axialPFWeight e * vn e) hne
        have heStar_notB : eStar ∉ B := (Finset.mem_sdiff.mp (Finset.mem_filter.mp heStar_mem).1).2
        have heStar_free : ¬isTemporalAxialLink eStar := (Finset.mem_filter.mp heStar_mem).2
        let Fn1 := singleLinkCond S eStar Fn
        let vn1 := dobrushinUpdate C eStar vn
        have hstep := isChordalLinkLip_singleLinkCond_axial_beckmann hL hT hβ_pos.le
          hFn_cont hFn_lip hFn_free hvn_free eStar heStar_free
        refine ⟨Fn1, vn1, continuous_singleLinkCond_lift hS_cont hFn_cont eStar,
          fun U => abs_singleLinkCond_le hS_meas hS_bd hFn_cont.measurable hFn_bd eStar U,
          hstep.1, hstep.2.1, hstep.2.2,
          (dobrushin_weighted_lyapunov_lift hα_pos hα_lt (hFn_lip.1 eStar)
            (fun e => (axialPFWeight_pos_lift e).le) (hC_nn eStar) (hC_diag eStar)
            (hC_wsum eStar) (hd_lip eStar)).trans hlyap, ?_, ?_⟩
        · have hstep_sum : ∑ e' ∈ restFree, axialPFWeight e' * vn1 e' ≤
              (∑ e' ∈ restFree, axialPFWeight e' * vn e') - (1 - α) * (axialPFWeight eStar * vn eStar) := by
            have hsub : ∑ e' ∈ restFree, axialPFWeight e' * vn1 e' -
                ∑ e' ∈ restFree, axialPFWeight e' * vn e' =
                vn eStar * (∑ e' ∈ restFree, C eStar e' * axialPFWeight e') - axialPFWeight eStar * vn eStar := by
              rw [← Finset.sum_sub_distrib]
              have hterm : ∀ e' ∈ restFree, axialPFWeight e' * vn1 e' - axialPFWeight e' * vn e' =
                  (if e' = eStar then -(axialPFWeight eStar * vn eStar)
                   else (C eStar e' * axialPFWeight e') * vn eStar) := fun e' _ => by
                by_cases h : e' = eStar
                · subst h; simp [vn1, dobrushinUpdate]
                · simp [vn1, dobrushinUpdate, h]; ring
              rw [Finset.sum_congr rfl hterm, ← Finset.add_sum_erase _ _ heStar_mem]
              simp only [↓reduceIte]
              have h1 : ∑ e' ∈ restFree.erase eStar,
                  (if e' = eStar then -(axialPFWeight eStar * vn eStar)
                   else (C eStar e' * axialPFWeight e') * vn eStar) =
                  vn eStar * ∑ e' ∈ restFree, C eStar e' * axialPFWeight e' := by
                rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ heStar_mem, hC_diag eStar, zero_mul, mul_zero, zero_add]
                refine Finset.sum_congr rfl fun e' he' => by simp [(Finset.mem_erase.mp he').1]; ring
              rw [h1]; ring
            have hle_sum : ∑ e' ∈ restFree, C eStar e' * axialPFWeight e' ≤ α * axialPFWeight eStar :=
              (Finset.sum_le_univ_sum_of_nonneg fun e' => mul_nonneg (hC_nn eStar e') (axialPFWeight_pos_lift e').le).trans
                (hC_wsum eStar)
            have := mul_le_mul_of_nonneg_left hle_sum (hFn_lip.1 eStar)
            linarith
          have hcard_pos : (0 : ℝ) < (max restFree.card 1 : ℝ) := by
            exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right restFree.card 1)
          have havg : ∑ e' ∈ restFree, axialPFWeight e' * vn e' ≤
              (max restFree.card 1 : ℝ) * (axialPFWeight eStar * vn eStar) := by
            calc ∑ e' ∈ restFree, axialPFWeight e' * vn e'
                ≤ ∑ _e' ∈ restFree, axialPFWeight eStar * vn eStar := Finset.sum_le_sum heStar_max
              _ = (restFree.card : ℝ) * (axialPFWeight eStar * vn eStar) := by rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ (max restFree.card 1 : ℝ) * (axialPFWeight eStar * vn eStar) :=
                  mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_left restFree.card 1)
                    (mul_nonneg (axialPFWeight_pos_lift eStar).le (hFn_lip.1 eStar))
          have hge_vn : (∑ e' ∈ restFree, axialPFWeight e' * vn e') / (max restFree.card 1 : ℝ) ≤
              axialPFWeight eStar * vn eStar := (div_le_iff₀ hcard_pos).mpr (by linarith)
          have hq_step : ∑ e' ∈ restFree, axialPFWeight e' * vn1 e' ≤
              q * ∑ e' ∈ restFree, axialPFWeight e' * vn e' := by
            have := mul_le_mul_of_nonneg_left hge_vn (by linarith : 0 ≤ 1 - α)
            dsimp only [q]
            have hrew : (1 - (1 - α) / (max restFree.card 1 : ℝ)) * ∑ e' ∈ restFree, axialPFWeight e' * vn e' =
                (∑ e' ∈ restFree, axialPFWeight e' * vn e') -
                (1 - α) * ((∑ e' ∈ restFree, axialPFWeight e' * vn e') / (max restFree.card 1 : ℝ)) := by ring
            linarith
          calc ∑ e' ∈ restFree, axialPFWeight e' * vn1 e'
              ≤ q * ∑ e' ∈ restFree, axialPFWeight e' * vn e' := hq_step
            _ ≤ q * (q ^ n * ∑ e' ∈ restFree, axialPFWeight e' * v e') := mul_le_mul_of_nonneg_left hrem hq_nn
            _ = q ^ (n + 1) * ∑ e' ∈ restFree, axialPFWeight e' * v e' := by rw [pow_succ']; ring
        · rw [hcov]; symm
          exact gibbsCov_singleLinkCond hS_meas hS_bd hFn_cont.measurable ⟨MF, hFn_bd⟩
            hG0_cont.measurable ⟨MG, hMG⟩ eStar fun U u => hG_dep _ _ fun e he => by
              have hne' : e ≠ eStar := fun h => heStar_notB (h ▸ he)
              simp [Function.update, hne']
      · exact ⟨Fn, vn, hFn_cont, hFn_bd, hFn_lip, hFn_free, hvn_free, hlyap,
          by simp [Finset.not_nonempty_iff_eq_empty.mp hne], hcov⟩
  let D : ℝ := (linkFinsetDist4 A B hA hB : ℝ)
  have hD : ∀ e ∈ B, D ≤ d e := fun e he => by
    dsimp only [D, d]; exact_mod_cast Finset.inf'_le (fun b => linkSetDist4 A hA b) he
  have hstep_n : ∀ n : ℕ, |gibbsCov S F0 G0| ≤
      (2 * ((∑ e : Link4 L T, Real.exp (lam * d e) * axialPFWeight e * v e) * Real.exp (-lam * D) +
        q ^ n * ∑ e ∈ restFree, axialPFWeight e * v e)) * oscG := by
    intro n
    obtain ⟨Fn, vn, hFn_cont, hFn_bd, hFn_lip, _, hvn_free, hlyap, hrem, hcov⟩ := hsweep n
    let U0 : Config4 L T := fun _ => 1
    rw [hcov, gibbsCov_eq_expect_centered hS_meas hS_bd hFn_cont.measurable ⟨MF, hFn_bd⟩
      hG0_cont.measurable ⟨MG, hMG⟩ (Fn U0)]
    have hB_le : ∑ e ∈ B, axialPFWeight e * vn e ≤
        (∑ e : Link4 L T, Real.exp (lam * d e) * axialPFWeight e * v e) * Real.exp (-lam * D) := by
      have hmul : Real.exp (lam * D) * ∑ e ∈ B, axialPFWeight e * vn e ≤
          ∑ e : Link4 L T, Real.exp (lam * d e) * axialPFWeight e * v e := by
        rw [Finset.mul_sum]
        calc ∑ e ∈ B, Real.exp (lam * D) * (axialPFWeight e * vn e)
            ≤ ∑ e ∈ B, Real.exp (lam * d e) * axialPFWeight e * vn e := Finset.sum_le_sum fun e he => by
              rw [mul_assoc]
              exact mul_le_mul_of_nonneg_right
                (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hD e he) hlam_pos.le))
                (mul_nonneg (axialPFWeight_pos_lift e).le (hFn_lip.1 e))
          _ ≤ ∑ e : Link4 L T, Real.exp (lam * d e) * axialPFWeight e * vn e :=
              Finset.sum_le_univ_sum_of_nonneg fun e =>
                mul_nonneg (mul_nonneg (Real.exp_pos _).le (axialPFWeight_pos_lift e).le) (hFn_lip.1 e)
          _ ≤ ∑ e : Link4 L T, Real.exp (lam * d e) * axialPFWeight e * v e := hlyap
      calc ∑ e ∈ B, axialPFWeight e * vn e
          = Real.exp (-lam * D) * (Real.exp (lam * D) * ∑ e ∈ B, axialPFWeight e * vn e) := by
            rw [← mul_assoc, ← Real.exp_add, show -lam * D + lam * D = 0 by ring, Real.exp_zero, one_mul]
        _ ≤ Real.exp (-lam * D) * ∑ e : Link4 L T, Real.exp (lam * d e) * axialPFWeight e * v e :=
            mul_le_mul_of_nonneg_left hmul (Real.exp_pos _).le
        _ = (∑ e : Link4 L T, Real.exp (lam * d e) * axialPFWeight e * v e) * Real.exp (-lam * D) := mul_comm _ _
    have hsum_vn_le : ∑ e : Link4 L T, vn e ≤
        (∑ e ∈ B, axialPFWeight e * vn e) + ∑ e ∈ restFree, axialPFWeight e * vn e := by
      calc ∑ e : Link4 L T, vn e
          ≤ ∑ e : Link4 L T, axialPFWeight e * vn e := Finset.sum_le_sum fun e _ => by
            nlinarith [one_le_axialPFWeight_lift e, hFn_lip.1 e]
        _ = (∑ e ∈ B, axialPFWeight e * vn e) + ∑ e ∈ Finset.univ \ B, axialPFWeight e * vn e := by
            rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ B)]
        _ = (∑ e ∈ B, axialPFWeight e * vn e) + ∑ e ∈ restFree, axialPFWeight e * vn e := by
            congr 1; symm
            refine Finset.sum_subset (Finset.filter_subset _ _) fun e he hnot => ?_
            have hax : isTemporalAxialLink e := by
              by_contra hnf; exact hnot (Finset.mem_filter.mpr ⟨he, hnf⟩)
            rw [hvn_free e hax, mul_zero]
    have hFn_abs : ∀ U : Config4 L T, |Fn U - Fn U0| ≤ 2 * ∑ e : Link4 L T, vn e := fun U => by
      have hlip2 : IsLinkLip Fn (fun e => 2 * vn e) :=
        ⟨fun e => mul_nonneg (by norm_num) (hFn_lip.1 e), fun U' V' e hUV =>
          (hFn_lip.2 U' V' e hUV).trans (by
            have := mul_le_mul_of_nonneg_left (su2ChordDist_le_two_lift (U' e) (V' e)) (hFn_lip.1 e); linarith)⟩
      calc |Fn U - Fn U0| ≤ ∑ e : Link4 L T, 2 * vn e := hlip2.abs_sub_le U U0
        _ = 2 * ∑ e : Link4 L T, vn e := (Finset.mul_sum _ _ _).symm
    exact abs_gibbsExpect_le hS_meas hS_bd
      ((hFn_cont.measurable.sub measurable_const).mul (hG0_cont.measurable.sub measurable_const)) fun U => by
        dsimp only [Pi.mul_apply, Pi.sub_apply]; rw [abs_mul]
        refine mul_le_mul ?_ (gibbsExpect_sub_le_of_osc hS_meas hS_bd hG0_cont.measurable ⟨MG, hMG⟩ hoscG U)
          (abs_nonneg _) ?_
        · calc |Fn U - Fn U0| ≤ 2 * ∑ e : Link4 L T, vn e := hFn_abs U
            _ ≤ 2 * ((∑ e ∈ B, axialPFWeight e * vn e) + ∑ e ∈ restFree, axialPFWeight e * vn e) :=
                mul_le_mul_of_nonneg_left hsum_vn_le (by norm_num)
            _ ≤ 2 * ((∑ e : Link4 L T, Real.exp (lam * d e) * axialPFWeight e * v e) * Real.exp (-lam * D) +
                q ^ n * ∑ e ∈ restFree, axialPFWeight e * v e) :=
                mul_le_mul_of_nonneg_left (add_le_add hB_le hrem) (by norm_num)
        · exact mul_nonneg (by norm_num) (add_nonneg
            (mul_nonneg (Finset.sum_nonneg fun e _ =>
              mul_nonneg (mul_nonneg (Real.exp_pos _).le (axialPFWeight_pos_lift e).le) (hF_lip.1 e))
              (Real.exp_pos _).le)
            (mul_nonneg (pow_nonneg hq_nn n)
              (Finset.sum_nonneg fun e _ => mul_nonneg (axialPFWeight_pos_lift e).le (hF_lip.1 e))))
  have hlim : Tendsto
      (fun n : ℕ => (2 * ((∑ e : Link4 L T, Real.exp (lam * d e) * axialPFWeight e * v e) * Real.exp (-lam * D) +
        q ^ n * ∑ e ∈ restFree, axialPFWeight e * v e)) * oscG)
      atTop
      (nhds ((2 * ((∑ e : Link4 L T, Real.exp (lam * d e) * axialPFWeight e * v e) * Real.exp (-lam * D) +
        0 * ∑ e ∈ restFree, axialPFWeight e * v e)) * oscG)) :=
    ((((tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hq_lt).mul_const _).const_add _).const_mul _).mul_const _
  have hle := ge_of_tendsto' hlim hstep_n
  simp only [zero_mul, add_zero] at hle
  have hsumA : ∑ e : Link4 L T, Real.exp (lam * d e) * axialPFWeight e * v e =
      ∑ e ∈ A, axialPFWeight e * v e := by
    rw [← Finset.sum_subset (Finset.subset_univ A)]
    · refine Finset.sum_congr rfl fun e he => by
        dsimp only [d]; rw [linkSetDist4_eq_zero_of_mem hA he, Nat.cast_zero, mul_zero, Real.exp_zero, one_mul]
    · intro e _ he; rw [hv_supp e he, mul_zero]
  rw [hsumA] at hle; dsimp only [lam, α, D] at hle; linarith

/-- **Unconditional `17.64×` Literal 4D `SU(2)` Polyakov Confinement (`0 < β < 2 / (5 + √10) ≈ 0.24503`)
with `O(1)` Prefactor `4 * (-2 + √10)` COMPLETELY INDEPENDENT of BOTH `L` and `T`!** -/
theorem wilson4D_polyakov_confinement_axial_beckmann (L T : ℕ) [NeZero L] [NeZero T]
    (hL : 2 ≤ L) (hT : 2 ≤ T)
    {β : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < 2 / (5 + Real.sqrt 10))
    (x y : Fin L × Fin L × Fin L) :
    |wilsonExpect4 L T β (fun U => polyakovLoop4 U x * polyakovLoop4 U y)| ≤
      4 * (-2 + Real.sqrt 10) *
        Real.exp (-(-Real.log (((5 + Real.sqrt 10) / 2) * β)) *
          (spatialDist3 x y : ℝ)) := by
  let tLast : Fin T := ⟨T - 1, Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne T)) Nat.zero_lt_one⟩
  let eX : Link4 L T := ((x.1, x.2.1, x.2.2, tLast), 3)
  let eY : Link4 L T := ((y.1, y.2.1, y.2.2, tLast), 3)
  let A : Finset (Link4 L T) := {eX}
  let B : Finset (Link4 L T) := {eY}
  have hA : A.Nonempty := Finset.singleton_nonempty eX
  have hB : B.Nonempty := Finset.singleton_nonempty eY
  have hcov_eq : wilsonExpect4 L T β (fun U => polyakovLoop4 U x * polyakovLoop4 U y) =
      wilsonCov4 L T β (fun U => polyakovLoop4 U x) (fun U => polyakovLoop4 U y) := by
    unfold wilsonCov4; rw [wilson4D_polyakov_zero L T β x, zero_mul, sub_zero]
  rw [hcov_eq]
  have hP_ax : ∀ (U : Config4 L T) (z : Fin L × Fin L × Fin L),
      polyakovLoop4 (fixTemporalAxial4 U) z = (U ((z.1, z.2.1, z.2.2, tLast), 3)).1 0 := fun U z => by
    unfold polyakovLoop4; rw [polyakovHol4_fixTemporalAxial4 U z]; rfl
  let v : Link4 L T → ℝ := fun e => if e = eX then 1 else 0
  have hF_lip : IsChordalLinkLip (fun U : Config4 L T => polyakovLoop4 (fixTemporalAxial4 U) x) v := by
    refine ⟨fun e => by dsimp only [v]; split_ifs <;> norm_num, fun U V e hUV => ?_⟩
    dsimp only
    rw [hP_ax U x, hP_ax V x]
    dsimp only [v]
    by_cases he : e = eX
    · subst he; simp only [↓reduceIte, one_mul]
      change |(U eX).1 0 - (V eX).1 0| ≤ su2ChordDist (U eX) (V eX)
      unfold su2ChordDist su2ChordSq
      rw [Real.le_sqrt (abs_nonneg _) (qnormSq_nonneg _), sq_abs]
      unfold qnormSq qdot; simp only [Pi.sub_apply]
      nlinarith [sq_nonneg ((U eX).1 1 - (V eX).1 1), sq_nonneg ((U eX).1 2 - (V eX).1 2),
                 sq_nonneg ((U eX).1 3 - (V eX).1 3)]
    · simp only [he, ↓reduceIte, zero_mul]
      have : U eX = V eX := hUV eX (Ne.symm he)
      change |(U eX).1 0 - (V eX).1 0| ≤ 0
      rw [this, sub_self, abs_zero]
  have hnot_axX : ¬isTemporalAxialLink eX := by unfold isTemporalAxialLink eX tLast; simp
  have hoscG : ∀ U V : Config4 L T,
      |polyakovLoop4 (fixTemporalAxial4 U) y - polyakovLoop4 (fixTemporalAxial4 V) y| ≤ 2 := fun U V => by
    have h1 := SU2.abs_normTrace_le_one (polyakovHol4 (fixTemporalAxial4 U) y)
    have h2 := SU2.abs_normTrace_le_one (polyakovHol4 (fixTemporalAxial4 V) y)
    unfold polyakovLoop4
    calc |SU2.normTrace (polyakovHol4 (fixTemporalAxial4 U) y) -
          SU2.normTrace (polyakovHol4 (fixTemporalAxial4 V) y)|
        ≤ |SU2.normTrace (polyakovHol4 (fixTemporalAxial4 U) y)| +
          |SU2.normTrace (polyakovHol4 (fixTemporalAxial4 V) y)| := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add h1 h2
      _ = 2 := by norm_num
  have hdec := wilson4D_temporal_axial_beckmann_decay L T hL hT hβ_pos hβ_lt A B hA hB
    (continuous_polyakovLoop4_lift x) (continuous_polyakovLoop4_lift y)
    (fun g U => polyakovLoop4_gauge_inv_lift g U x)
    (fun g U => polyakovLoop4_gauge_inv_lift g U y)
    hF_lip
    (fun e he => by dsimp only [v, A] at he ⊢; simp [Finset.mem_singleton.not.mp he])
    (fun e he => by
      dsimp only [v]; split_ifs with h
      · exact absurd (h ▸ he) hnot_axX
      · rfl)
    (fun U V h => by rw [hP_ax U y, hP_ax V y]; exact congrArg (fun q : SU2 => q.1 0) (h eY (Finset.mem_singleton_self eY)))
    hoscG
  have hsumA : ∑ e ∈ A, axialPFWeight e * v e = -2 + Real.sqrt 10 := by
    simp [A, v, axialPFWeight, eX]
  have hdist : linkFinsetDist4 A B hA hB = spatialDist3 x y := by
    simp [A, B, linkFinsetDist4, linkSetDist4, linkDist4, siteDist4, spatialDist3, eX, eY, torusDist_self]
  rw [hsumA, hdist] at hdec
  linarith

end PeriodicTemporalAxialBeckmann

/-! ## Section 3: Literal Open-Time Temporal-Gauge 4D `SU(2)` Decay (`0 < β < 2 / 7`) -/

section OpenTimeTemporalGaugeTwoSevenths

/-- Exact open-time temporal-gauge Beckmann Dobrushin matrix `((1/4) * β) * axialStapleMult e e'`,
with row sum `≤ (7 / 2) * β < 1` for ALL `0 < β < 2 / 7 ≈ 0.28571` (`20.57×` `1/72`!). -/
def axialBeckmannMatrix {L T : ℕ} [NeZero L] (β : ℝ) (e e' : SpatialLink4 L T) : ℝ :=
  ((1 / 4 : ℝ) * β) * (axialStapleMult e e' : ℝ)

private lemma isAxialChordalLip_singleLinkCond_beckmann {L T : ℕ} [NeZero L]
    (hL : 2 ≤ L) {β : ℝ} (hβ : 0 ≤ β)
    {F : AxialConfig4 L T → ℝ} (hF_cont : Continuous F)
    {v : SpatialLink4 L T → ℝ} (hF_lip : IsAxialChordalLip F v) (e : SpatialLink4 L T) :
    IsAxialChordalLip (singleLinkCond (axialWilsonAction4 β) e F)
      (dobrushinUpdate (axialBeckmannMatrix β) e v) := by
  refine ⟨fun e' => ?_, fun U V e' hUV => ?_⟩
  · unfold dobrushinUpdate axialBeckmannMatrix
    split_ifs
    · exact le_rfl
    · exact add_nonneg (hF_lip.1 e') (mul_nonneg (by positivity) (hF_lip.1 e))
  · unfold dobrushinUpdate
    by_cases he' : e' = e
    · simp only [he', ↓reduceIte, zero_mul]
      have hupd : ∀ u : SU2, Function.update U e u = Function.update V e u := fun u => by
        funext x; by_cases hx : x = e
        · subst hx; simp
        · simp [Function.update, hx, hUV x (he' ▸ hx)]
      unfold singleLinkCond singleLinkZ; simp_rw [hupd]; simp
    · simp only [he', ↓reduceIte]
      rw [singleLinkCond_axialWilsonAction4_eq_su2Expect hL β e F U,
          singleLinkCond_axialWilsonAction4_eq_su2Expect hL β e F V]
      set VU : Fin 4 → ℝ := fun k => β * axialStapleSum U e k
      set VV : Fin 4 → ℝ := fun k => β * axialStapleSum V e k
      set fU : SU2 → ℝ := fun u => F (Function.update U e u)
      set fV : SU2 → ℝ := fun u => F (Function.update V e u)
      have hfU_c : Continuous fU := hF_cont.comp (continuous_pi fun x => by
        by_cases hx : x = e
        · subst hx; convert continuous_id using 1; ext u; simp
        · simpa [Function.update, hx] using continuous_const)
      have hfV_c : Continuous fV := hF_cont.comp (continuous_pi fun x => by
        by_cases hx : x = e
        · subst hx; convert continuous_id using 1; ext u; simp
        · simpa [Function.update, hx] using continuous_const)
      have hZpos : 0 < su2Z VU := su2Z_pos_lift VU
      have hterm1 : |su2Expect VU fU - su2Expect VU fV| ≤
          v e' * su2ChordDist (U e') (V e') := by
        unfold su2Expect
        rw [← sub_div, abs_div, abs_of_pos hZpos, div_le_iff₀ hZpos]
        have hiU : Integrable (fun u : SU2 => fU u * Real.exp (qdot u.1 VU)) su2Haar :=
          (hfU_c.mul (continuous_qdot_su2_lift VU).rexp).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        have hiV : Integrable (fun u : SU2 => fV u * Real.exp (qdot u.1 VU)) su2Haar :=
          (hfV_c.mul (continuous_qdot_su2_lift VU).rexp).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        rw [← integral_sub hiU hiV]
        have hpt : (fun u : SU2 => fU u * Real.exp (qdot u.1 VU) - fV u * Real.exp (qdot u.1 VU)) =
            fun u => (fU u - fV u) * Real.exp (qdot u.1 VU) := by funext u; ring
        rw [hpt]
        have hi_sub : Integrable (fun u : SU2 => (fU u - fV u) * Real.exp (qdot u.1 VU)) su2Haar := by
          rw [← hpt]; exact hiU.sub hiV
        have hi_c : Integrable (fun u : SU2 =>
            (v e' * su2ChordDist (U e') (V e')) * Real.exp (qdot u.1 VU)) su2Haar :=
          (continuous_const.mul (continuous_qdot_su2_lift VU).rexp).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        calc |∫ u : SU2, (fU u - fV u) * Real.exp (qdot u.1 VU) ∂su2Haar|
            ≤ ∫ u : SU2, |(fU u - fV u) * Real.exp (qdot u.1 VU)| ∂su2Haar := abs_integral_le_integral_abs
          _ ≤ ∫ u : SU2, (v e' * su2ChordDist (U e') (V e')) *
                Real.exp (qdot u.1 VU) ∂su2Haar :=
              integral_mono hi_sub.abs hi_c fun u => by
                dsimp only; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
                refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
                have hdiff := hF_lip.2 (Function.update U e u) (Function.update V e u) e' fun l hl => by
                  by_cases hle : l = e
                  · subst hle; simp
                  · simp [Function.update, hle, hUV l hl]
                simpa [fU, fV, Function.update, he'] using hdiff
          _ = (v e' * su2ChordDist (U e') (V e')) * su2Z VU := by
              unfold su2Z; rw [MeasureTheory.integral_const_mul]
      have hfV_lip : ∀ u w : SU2, |fV u - fV w| ≤ v e * su2ChordDist u w :=
        fun u w => by
          have h := hF_lip.2 (Function.update V e u) (Function.update V e w) e fun l hl => by
            simp [Function.update, hl]
          simpa [fV] using h
      have hterm2_raw := su2_boltzmann_chordal_w1_quarter_scaled VV VU (hF_lip.1 e) hfV_lip
      have hVdiff : Real.sqrt (qnormSq (VU - VV)) ≤
          β * (axialStapleMult e e' : ℝ) * su2ChordDist (U e') (V e') := by
        have hsc : qnormSq (VU - VV) = β ^ 2 * qnormSq (axialStapleSum U e - axialStapleSum V e) := by
          unfold qnormSq qdot VU VV; simp only [Pi.sub_apply]; ring
        rw [hsc, Real.sqrt_mul (sq_nonneg β), Real.sqrt_sq hβ]
        calc β * Real.sqrt (qnormSq (axialStapleSum U e - axialStapleSum V e))
            ≤ β * ((axialStapleMult e e' : ℝ) * su2ChordDist (U e') (V e')) :=
              mul_le_mul_of_nonneg_left (axialStapleSum_diff_le U V e e' hUV) hβ
          _ = β * (axialStapleMult e e' : ℝ) * su2ChordDist (U e') (V e') := by ring
      have hterm2 : |su2Expect VU fV - su2Expect VV fV| ≤
          axialBeckmannMatrix β e e' * v e * su2ChordDist (U e') (V e') := by
        calc |su2Expect VU fV - su2Expect VV fV|
            ≤ (1 / 4 : ℝ) * v e * Real.sqrt (qnormSq (VU - VV)) := hterm2_raw
          _ ≤ (1 / 4 : ℝ) * v e *
                (β * (axialStapleMult e e' : ℝ) * su2ChordDist (U e') (V e')) :=
              mul_le_mul_of_nonneg_left hVdiff (mul_nonneg (by positivity) (hF_lip.1 e))
          _ = axialBeckmannMatrix β e e' * v e * su2ChordDist (U e') (V e') := by
              unfold axialBeckmannMatrix; ring
      have htri : |su2Expect VU fU - su2Expect VV fV| ≤
          |su2Expect VU fU - su2Expect VU fV| + |su2Expect VU fV - su2Expect VV fV| := by
        have h1 := abs_add_le (su2Expect VU fU - su2Expect VU fV) (su2Expect VU fV - su2Expect VV fV)
        simpa [sub_add_sub_cancel] using h1
      linarith

/-- **Unconditional `20.57×` Literal 4D Temporal-Gauge Strong-Coupling Decay (`0 < β < 2 / 7 ≈ 0.28571`):**
For ALL `L ≥ 2`, `T ≥ 2`, ALL `0 < β < 2 / 7`, and ALL gauge-invariant continuous observables
`F, G : OpenTimeConfig4 L T → ℝ` whose temporal-axial restrictions satisfy `IsAxialChordalLip F_ax v`
supported on `A`, `G_ax` supported on `B`, and oscillation `≤ oscG`:
```
  |openTimeWilsonCov4 L T β F G| ≤
    2 * (∑ e ∈ A, v e) * oscG *
      exp (-(-log ((7 / 2) * β)) * axialLinkFinsetDist A B).
``` -/
theorem openTime_wilson4D_temporal_gauge_decay_two_sevenths (L T : ℕ) [NeZero L] [NeZero T]
    (hL : 2 ≤ L) {β : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < 2 / 7)
    (A B : Finset (SpatialLink4 L T)) (hA : A.Nonempty) (hB : B.Nonempty)
    {F G : OpenTimeConfig4 L T → ℝ}
    (hF_cont : Continuous F) (hG_cont : Continuous G)
    (hF_gi : ∀ g U, F (openTimeGaugeTransform g U) = F U)
    (hG_gi : ∀ g U, G (openTimeGaugeTransform g U) = G U)
    {v : SpatialLink4 L T → ℝ}
    (hF_lip : IsAxialChordalLip (fun Us => F (Us, fun _ => 1)) v)
    (hv_supp : ∀ e, e ∉ A → v e = 0)
    (hG_dep : ∀ Us Vs, (∀ e ∈ B, Us e = Vs e) → G (Us, fun _ => 1) = G (Vs, fun _ => 1))
    {oscG : ℝ} (hoscG : ∀ Us Vs, |G (Us, fun _ => 1) - G (Vs, fun _ => 1)| ≤ oscG) :
    |openTimeWilsonCov4 L T β F G| ≤
      2 * (∑ e ∈ A, v e) * oscG *
        Real.exp (-(-Real.log ((7 / 2 : ℝ) * β)) * (axialLinkFinsetDist A B hA hB : ℝ)) := by
  have heq_cov := (openTime_temporal_axial_gauge_exact_equivalence L T β hF_cont hG_cont hF_gi hG_gi).2.2
  rw [heq_cov]
  let Fax : AxialConfig4 L T → ℝ := fun Us => F (Us, fun _ => 1)
  let Gax : AxialConfig4 L T → ℝ := fun Us => G (Us, fun _ => 1)
  have hFax_c : Continuous Fax := hF_cont.comp (continuous_id.prodMk continuous_const)
  have hGax_c : Continuous Gax := hG_cont.comp (continuous_id.prodMk continuous_const)
  let S : AxialConfig4 L T → ℝ := axialWilsonAction4 β
  have hS_c : Continuous S := continuous_axialWilsonAction4 β
  obtain ⟨MS, hMS⟩ := isCompact_univ.exists_bound_of_continuousOn hS_c.continuousOn
  have hS_bd : ∃ M : ℝ, ∀ U, |S U| ≤ M := ⟨MS, fun U => by simpa [Real.norm_eq_abs] using hMS U (Set.mem_univ U)⟩
  obtain ⟨MF, hMF⟩ := isCompact_univ.exists_bound_of_continuousOn hFax_c.continuousOn
  have hMF_bd : ∀ U, |Fax U| ≤ MF := fun U => by simpa [Real.norm_eq_abs] using hMF U (Set.mem_univ U)
  obtain ⟨MG, hMG⟩ := isCompact_univ.exists_bound_of_continuousOn hGax_c.continuousOn
  have hG_bd : ∃ M : ℝ, ∀ U, |Gax U| ≤ M := ⟨MG, fun U => by simpa [Real.norm_eq_abs] using hMG U (Set.mem_univ U)⟩
  let α : ℝ := (7 / 2 : ℝ) * β
  have hα_pos : 0 < α := by positivity
  have hα_lt : α < 1 := by dsimp only [α]; linarith
  let lam : ℝ := -Real.log α
  have hlam_pos : 0 < lam := neg_pos.mpr (Real.log_neg hα_pos hα_lt)
  have hα_exp : α * Real.exp lam = 1 := by
    dsimp only [lam]; rw [Real.exp_neg, Real.exp_log hα_pos, mul_inv_cancel₀ hα_pos.ne']
  have hrow_sum : ∀ e : SpatialLink4 L T, ∑ e' : SpatialLink4 L T, axialBeckmannMatrix β e e' ≤ α := fun e => by
    unfold axialBeckmannMatrix
    rw [← Finset.mul_sum]
    have h14 : (∑ e' : SpatialLink4 L T, (axialStapleMult e e' : ℝ)) ≤ 14 := by
      exact_mod_cast axialStapleMult_sum_le_14 e
    calc ((1 / 4 : ℝ) * β) * ∑ e' : SpatialLink4 L T, (axialStapleMult e e' : ℝ)
        ≤ ((1 / 4 : ℝ) * β) * 14 := mul_le_mul_of_nonneg_left h14 (by positivity)
      _ = α := by dsimp only [α]; ring
  let d : SpatialLink4 L T → ℝ := fun e => (axialLinkSetDist A hA e : ℝ)
  have hd_lip : ∀ e e' : SpatialLink4 L T, axialStapleMult e e' ≠ 0 → d e' ≤ d e + 1 := fun e e' h => by
    obtain ⟨a, ha, ha_eq⟩ := Finset.exists_mem_eq_inf' hA (fun a => axialLinkDist a e)
    have h1 : axialLinkSetDist A hA e' ≤ axialLinkDist a e' := Finset.inf'_le _ ha
    have h2 : axialLinkDist a e' ≤ axialLinkDist a e + axialLinkDist e e' := axialLinkDist_triangle a e e'
    have h3 : axialLinkDist e e' ≤ 1 := axialLinkDist_le_one_of_mult_ne_zero h
    have h4 : axialLinkSetDist A hA e = axialLinkDist a e := ha_eq
    have hnat : axialLinkSetDist A hA e' ≤ axialLinkSetDist A hA e + 1 := by omega
    dsimp only [d]; exact_mod_cast hnat
  let rest : Finset (SpatialLink4 L T) := Finset.univ \ B
  let q : ℝ := 1 - (1 - α) / (max rest.card 1 : ℝ)
  have hmax_pos : (0 : ℝ) < (max rest.card 1 : ℝ) := by positivity
  have hq_nn : 0 ≤ q := by
    dsimp only [q]
    have h1 : (1 - α) / (max rest.card 1 : ℝ) ≤ 1 := by
      rw [div_le_one hmax_pos]
      have hge1 : (1 : ℝ) ≤ (max rest.card 1 : ℝ) := by exact_mod_cast le_max_right rest.card 1
      linarith
    linarith
  have hq_lt : q < 1 := by
    dsimp only [q]; have : 0 < (1 - α) / (max rest.card 1 : ℝ) := div_pos (by linarith) hmax_pos; linarith
  have hsweep : ∀ n : ℕ, ∃ (Fn : AxialConfig4 L T → ℝ) (vn : SpatialLink4 L T → ℝ),
      Continuous Fn ∧ (∀ U, |Fn U| ≤ MF) ∧ IsAxialChordalLip Fn vn ∧
      (∑ e : SpatialLink4 L T, Real.exp (lam * d e) * vn e ≤
        ∑ e : SpatialLink4 L T, Real.exp (lam * d e) * v e) ∧
      (∑ e ∈ rest, vn e ≤ q ^ n * ∑ e ∈ rest, v e) ∧
      gibbsCov S Fn Gax = gibbsCov S Fax Gax := by
    intro n; induction n with
    | zero => exact ⟨Fax, v, hFax_c, hMF_bd, hF_lip, le_rfl, by simp, rfl⟩
    | succ n ih =>
      obtain ⟨Fn, vn, hFn_c, hFn_bd, hFn_lip, hlyap, hrem, hcov⟩ := ih
      by_cases hne : rest.Nonempty
      · obtain ⟨eStar, heStar_mem, heStar_max⟩ := Finset.exists_max_image rest vn hne
        have heStar_notB : eStar ∉ B := (Finset.mem_sdiff.mp heStar_mem).2
        let Fn1 := singleLinkCond S eStar Fn
        let vn1 := dobrushinUpdate (axialBeckmannMatrix β) eStar vn
        refine ⟨Fn1, vn1, continuous_singleLinkCond_lift hS_c hFn_c eStar,
          fun U => abs_singleLinkCond_le hS_c.measurable hS_bd hFn_c.measurable hFn_bd eStar U,
          isAxialChordalLip_singleLinkCond_beckmann hL hβ_pos.le hFn_c hFn_lip eStar, ?_, ?_, ?_⟩
        · have hstep : ∑ e' : SpatialLink4 L T, Real.exp (lam * d e') * vn1 e' ≤
              ∑ e' : SpatialLink4 L T, Real.exp (lam * d e') * vn e' := by
            have hsplit : ∀ g : SpatialLink4 L T → ℝ,
                ∑ e' : SpatialLink4 L T, g e' = g eStar + ∑ e' ∈ Finset.univ.erase eStar, g e' :=
              fun g => (Finset.add_sum_erase _ g (Finset.mem_univ eStar)).symm
            rw [hsplit (fun e' => Real.exp (lam * d e') * vn1 e'),
                hsplit (fun e' => Real.exp (lam * d e') * vn e')]
            have h0 : vn1 eStar = 0 := by simp [vn1, dobrushinUpdate]
            rw [h0, mul_zero, zero_add]
            have herase : ∑ e' ∈ Finset.univ.erase eStar, Real.exp (lam * d e') * vn1 e' =
                (∑ e' ∈ Finset.univ.erase eStar, Real.exp (lam * d e') * vn e') +
                vn eStar * ∑ e' ∈ Finset.univ.erase eStar,
                  Real.exp (lam * d e') * axialBeckmannMatrix β eStar e' := by
              have hpt : ∀ e' ∈ Finset.univ.erase eStar,
                  Real.exp (lam * d e') * vn1 e' =
                  Real.exp (lam * d e') * vn e' +
                  vn eStar * (Real.exp (lam * d e') * axialBeckmannMatrix β eStar e') := fun e' he' => by
                have hne' : e' ≠ eStar := Finset.ne_of_mem_erase he'
                simp only [vn1, dobrushinUpdate, hne', ↓reduceIte]; ring
              rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
            rw [herase]
            have hrow_exp : ∑ e' ∈ Finset.univ.erase eStar,
                Real.exp (lam * d e') * axialBeckmannMatrix β eStar e' ≤
                Real.exp (lam * d eStar) := by
              calc ∑ e' ∈ Finset.univ.erase eStar,
                    Real.exp (lam * d e') * axialBeckmannMatrix β eStar e'
                  ≤ ∑ e' ∈ Finset.univ.erase eStar,
                      (Real.exp (lam * d eStar) * Real.exp lam) *
                        axialBeckmannMatrix β eStar e' := by
                    refine Finset.sum_le_sum fun e' _ => ?_
                    by_cases hm : axialStapleMult eStar e' = 0
                    · simp [axialBeckmannMatrix, hm]
                    · have hdl := hd_lip eStar e' hm
                      have hnn : 0 ≤ axialBeckmannMatrix β eStar e' := by
                        unfold axialBeckmannMatrix; positivity
                      refine mul_le_mul_of_nonneg_right ?_ hnn
                      rw [← Real.exp_add]
                      exact Real.exp_le_exp.mpr (by nlinarith)
                _ = (Real.exp (lam * d eStar) * Real.exp lam) *
                      ∑ e' ∈ Finset.univ.erase eStar, axialBeckmannMatrix β eStar e' :=
                    (Finset.mul_sum ..).symm
                _ ≤ (Real.exp (lam * d eStar) * Real.exp lam) *
                      ∑ e' : SpatialLink4 L T, axialBeckmannMatrix β eStar e' :=
                    mul_le_mul_of_nonneg_left
                      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ => by
                        unfold axialBeckmannMatrix; positivity)
                      (by positivity)
                _ ≤ (Real.exp (lam * d eStar) * Real.exp lam) * α :=
                    mul_le_mul_of_nonneg_left (hrow_sum eStar) (by positivity)
                _ = Real.exp (lam * d eStar) * (α * Real.exp lam) := by ring
                _ = Real.exp (lam * d eStar) := by rw [hα_exp, mul_one]
            have hterm := mul_le_mul_of_nonneg_left hrow_exp (hFn_lip.1 eStar)
            linarith
          exact hstep.trans hlyap
        · have hsum_rest : ∑ e' ∈ rest, vn1 e' ≤ (∑ e' ∈ rest, vn e') - (1 - α) * vn eStar := by
            have hsplit : ∀ g : SpatialLink4 L T → ℝ,
                ∑ e' ∈ rest, g e' = g eStar + ∑ e' ∈ rest.erase eStar, g e' :=
              fun g => (Finset.add_sum_erase rest g heStar_mem).symm
            rw [hsplit vn1, hsplit vn]
            have h0 : vn1 eStar = 0 := by simp [vn1, dobrushinUpdate]
            rw [h0, zero_add]
            have herase : ∑ e' ∈ rest.erase eStar, vn1 e' =
                (∑ e' ∈ rest.erase eStar, vn e') +
                vn eStar * ∑ e' ∈ rest.erase eStar, axialBeckmannMatrix β eStar e' := by
              have hpt : ∀ e' ∈ rest.erase eStar,
                  vn1 e' = vn e' + vn eStar * axialBeckmannMatrix β eStar e' := fun e' he' => by
                have hne' : e' ≠ eStar := Finset.ne_of_mem_erase he'
                simp only [vn1, dobrushinUpdate, hne', ↓reduceIte]; ring
              rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
            rw [herase]
            have hsub : ∑ e' ∈ rest.erase eStar, axialBeckmannMatrix β eStar e' ≤ α :=
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by
                unfold axialBeckmannMatrix; positivity).trans (hrow_sum eStar)
            have hterm := mul_le_mul_of_nonneg_left hsub (hFn_lip.1 eStar)
            linarith
          have hge_vn : (∑ e' ∈ rest, vn e') / (max rest.card 1 : ℝ) ≤ vn eStar := by
            rw [div_le_iff₀ hmax_pos]
            calc ∑ e' ∈ rest, vn e'
                ≤ ∑ _e' ∈ rest, vn eStar := Finset.sum_le_sum fun e' he' => heStar_max e' he'
              _ = (rest.card : ℝ) * vn eStar := by rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ (max rest.card 1 : ℝ) * vn eStar := by
                  have hle : (rest.card : ℝ) ≤ (max rest.card 1 : ℝ) := by exact_mod_cast le_max_left rest.card 1
                  exact mul_le_mul_of_nonneg_right hle (hFn_lip.1 eStar)
              _ = vn eStar * (max rest.card 1 : ℝ) := mul_comm _ _
          have hq_step : ∑ e' ∈ rest, vn1 e' ≤ q * ∑ e' ∈ rest, vn e' := by
            have := mul_le_mul_of_nonneg_left hge_vn (by linarith : 0 ≤ 1 - α)
            dsimp only [q]
            have hrew : (1 - (1 - α) / (max rest.card 1 : ℝ)) * ∑ e' ∈ rest, vn e' =
                (∑ e' ∈ rest, vn e') - (1 - α) * ((∑ e' ∈ rest, vn e') / (max rest.card 1 : ℝ)) := by ring
            linarith
          calc ∑ e' ∈ rest, vn1 e' ≤ q * ∑ e' ∈ rest, vn e' := hq_step
            _ ≤ q * (q ^ n * ∑ e' ∈ rest, v e') := mul_le_mul_of_nonneg_left hrem hq_nn
            _ = q ^ (n + 1) * ∑ e' ∈ rest, v e' := by rw [pow_succ']; ring
        · rw [← hcov]
          exact gibbsCov_singleLinkCond hS_c.measurable hS_bd hFn_c.measurable ⟨MF, hFn_bd⟩
            hGax_c.measurable hG_bd eStar fun U u => hG_dep _ _ fun e he => by
              have hne' : e ≠ eStar := fun h => heStar_notB (h ▸ he)
              simp [Function.update, hne']
      · have hempty : rest = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
        exact ⟨Fn, vn, hFn_c, hFn_bd, hFn_lip, hlyap, by simp [hempty], hcov⟩
  have hax_sub_le : ∀ {H : AxialConfig4 L T → ℝ} {w : SpatialLink4 L T → ℝ},
      IsAxialChordalLip H w → ∀ U V, |H U - H V| ≤ 2 * ∑ e : SpatialLink4 L T, w e := by
    intro H w hH U V
    have hlip : IsLinkLip H (fun e => 2 * w e) := by
      refine ⟨fun e => mul_nonneg (by norm_num) (hH.1 e), fun U' V' e hUV => ?_⟩
      calc |H U' - H V'| ≤ w e * su2ChordDist (U' e) (V' e) := hH.2 U' V' e hUV
        _ ≤ w e * 2 := mul_le_mul_of_nonneg_left (su2ChordDist_le_two_lift (U' e) (V' e)) (hH.1 e)
        _ = 2 * w e := mul_comm _ _
    have h := hlip.abs_sub_le_finset Finset.univ U V (fun e he => absurd (Finset.mem_univ e) he)
    simpa [Finset.mul_sum] using h
  let D : ℝ := (axialLinkFinsetDist A B hA hB : ℝ)
  have hD : ∀ e ∈ B, D ≤ d e := fun e he => by
    dsimp only [D, d]; exact_mod_cast Finset.inf'_le (fun b => axialLinkSetDist A hA b) he
  have hstep_n : ∀ n : ℕ, |axialWilsonCov4 L T β Fax Gax| ≤
      2 * ((∑ e : SpatialLink4 L T, Real.exp (lam * d e) * v e) * Real.exp (-lam * D) +
        q ^ n * ∑ e ∈ rest, v e) * oscG := by
    intro n
    obtain ⟨Fn, vn, hFn_c, hFn_bd, hFn_lip, hlyap, hrem, hcov⟩ := hsweep n
    let U0 : AxialConfig4 L T := fun _ => 1
    change |gibbsCov S Fax Gax| ≤ _
    rw [← hcov, gibbsCov_eq_expect_centered hS_c.measurable hS_bd hFn_c.measurable ⟨MF, hFn_bd⟩
      hGax_c.measurable hG_bd (Fn U0)]
    have hB_le : ∑ e ∈ B, vn e ≤
        (∑ e : SpatialLink4 L T, Real.exp (lam * d e) * v e) * Real.exp (-lam * D) := by
      have hmul : Real.exp (lam * D) * ∑ e ∈ B, vn e ≤
          ∑ e : SpatialLink4 L T, Real.exp (lam * d e) * v e := by
        rw [Finset.mul_sum]
        calc ∑ e ∈ B, Real.exp (lam * D) * vn e
            ≤ ∑ e ∈ B, Real.exp (lam * d e) * vn e := Finset.sum_le_sum fun e he =>
              mul_le_mul_of_nonneg_right
                (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hD e he) hlam_pos.le))
                (hFn_lip.1 e)
          _ ≤ ∑ e : SpatialLink4 L T, Real.exp (lam * d e) * vn e :=
              Finset.sum_le_univ_sum_of_nonneg fun e => mul_nonneg (Real.exp_pos _).le (hFn_lip.1 e)
          _ ≤ ∑ e : SpatialLink4 L T, Real.exp (lam * d e) * v e := hlyap
      calc ∑ e ∈ B, vn e = Real.exp (-lam * D) * (Real.exp (lam * D) * ∑ e ∈ B, vn e) := by
            rw [← mul_assoc, ← Real.exp_add, show -lam * D + lam * D = 0 by ring, Real.exp_zero, one_mul]
        _ ≤ Real.exp (-lam * D) * ∑ e : SpatialLink4 L T, Real.exp (lam * d e) * v e :=
            mul_le_mul_of_nonneg_left hmul (Real.exp_pos _).le
        _ = (∑ e : SpatialLink4 L T, Real.exp (lam * d e) * v e) * Real.exp (-lam * D) := mul_comm _ _
    have hsum_split : ∑ e : SpatialLink4 L T, vn e = (∑ e ∈ B, vn e) + ∑ e ∈ rest, vn e := by
      dsimp only [rest]
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ B)]
    exact abs_gibbsExpect_le hS_c.measurable hS_bd
      ((hFn_c.measurable.sub measurable_const).mul (hGax_c.measurable.sub measurable_const)) fun U => by
        dsimp only [Pi.mul_apply, Pi.sub_apply]
        rw [abs_mul]
        refine mul_le_mul ?_ (gibbsExpect_sub_le_of_osc hS_c.measurable hS_bd hGax_c.measurable hG_bd hoscG U)
          (abs_nonneg _) ?_
        · calc |Fn U - Fn U0| ≤ 2 * ∑ e : SpatialLink4 L T, vn e := hax_sub_le hFn_lip U U0
            _ = 2 * ((∑ e ∈ B, vn e) + ∑ e ∈ rest, vn e) := by rw [hsum_split]
            _ ≤ 2 * ((∑ e : SpatialLink4 L T, Real.exp (lam * d e) * v e) * Real.exp (-lam * D) +
                q ^ n * ∑ e ∈ rest, v e) :=
              mul_le_mul_of_nonneg_left (add_le_add hB_le hrem) (by norm_num)
        · exact mul_nonneg (by norm_num) (add_nonneg
            (mul_nonneg (Finset.sum_nonneg fun e _ => mul_nonneg (Real.exp_pos _).le (hF_lip.1 e))
              (Real.exp_pos _).le)
            (mul_nonneg (pow_nonneg hq_nn n) (Finset.sum_nonneg fun e _ => hF_lip.1 e)))
  have hlim : Tendsto
      (fun n : ℕ => 2 * ((∑ e : SpatialLink4 L T, Real.exp (lam * d e) * v e) * Real.exp (-lam * D) +
        q ^ n * ∑ e ∈ rest, v e) * oscG)
      atTop
      (nhds (2 * ((∑ e : SpatialLink4 L T, Real.exp (lam * d e) * v e) * Real.exp (-lam * D) +
        0 * ∑ e ∈ rest, v e) * oscG)) :=
    ((((tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hq_lt).mul_const _).const_add _).const_mul 2).mul_const _
  have hle := ge_of_tendsto' hlim hstep_n
  simp only [zero_mul, add_zero] at hle
  have hsumA : ∑ e : SpatialLink4 L T, Real.exp (lam * d e) * v e = ∑ e ∈ A, v e := by
    rw [← Finset.sum_subset (Finset.subset_univ A)]
    · refine Finset.sum_congr rfl fun e he => by
        have h0 : axialLinkSetDist A hA e = 0 := by
          have hle0 : axialLinkSetDist A hA e ≤ axialLinkDist e e := Finset.inf'_le _ he
          rw [axialLinkDist_self] at hle0; omega
        dsimp only [d]; rw [h0, Nat.cast_zero, mul_zero, Real.exp_zero, one_mul]
    · intro e _ he; rw [hv_supp e he, mul_zero]
  rw [hsumA] at hle
  dsimp only [lam, α, D] at hle
  linarith

end OpenTimeTemporalGaugeTwoSevenths

/-! ## Section 4: Item 1 Complete Frontier Hierarchy & Concave Cubic Reflection Lift Summary -/

section Item1Summary

/-- **Item 1 Master Frontier Summary (`item1_complete_frontier_summary`)**:
Unifies:
1. Exact strict threshold hierarchy on 4D `SU(2)`:
   `1/72 < 1/8 < 2/15 < 3/20 < 4/25 < √3/9 < √3/(5+√10) < 2/9 < 2/(5+√10) < √3/7 < 2/7`,
   and the block-Dobrushin records `2/9 < 51/200 < 7/25 < 2/7 < 59/200 < 17/50 < 37/100`;
2. Exact `2×` Gate-1 `SU(2)` vs `U(1)` single-link chordal separation (`2/9 = 2 * (1/9)` isotropic,
   `2/7 = 2 * (1/7)` temporal gauge);
3. The concave cubic reflection-coupling lift `s3_cubic_metric_beats_one_eighth`
   (`2/15 > 1/8` zero-gauge, `4/25 > 3/20` temporal, while flat `S¹ = U(1)` has positive drift `+11/5 > 0`). -/
theorem item1_complete_frontier_summary :
    ((1 / 72 : ℝ) < 1 / 8 ∧ (1 / 8 : ℝ) < 2 / 15 ∧ (2 / 15 : ℝ) < 3 / 20 ∧
     (3 / 20 : ℝ) < 4 / 25 ∧ (4 / 25 : ℝ) < Real.sqrt 3 / 9 ∧
     Real.sqrt 3 / 9 < Real.sqrt 3 / (5 + Real.sqrt 10) ∧
     Real.sqrt 3 / (5 + Real.sqrt 10) < 2 / 9 ∧
     (2 / 9 : ℝ) < 2 / (5 + Real.sqrt 10) ∧
     2 / (5 + Real.sqrt 10) < Real.sqrt 3 / 7 ∧
     Real.sqrt 3 / 7 < 2 / 7) ∧
    ((2 / 9 : ℝ) < 51 / 200 ∧ (51 / 200 : ℝ) < 7 / 25 ∧ (7 / 25 : ℝ) < 2 / 7 ∧
     (2 / 7 : ℝ) < 59 / 200 ∧ (59 / 200 : ℝ) < 17 / 50 ∧ (17 / 50 : ℝ) < 37 / 100) ∧
    ((2 / 9 : ℝ) = 2 * (1 / 9) ∧ (2 / 7 : ℝ) = 2 * (1 / 7)) ∧
    (∀ β ρ : ℝ, 0 ≤ β → β ≤ 2 / 15 → 0 ≤ ρ → ρ ≤ 2 →
      (4 - ρ ^ 2) * s3CubicMetricDeriv2 ρ - 3 * ρ * s3CubicMetricDeriv ρ +
        6 * β * ρ * Real.sqrt (1 - ρ ^ 2 / 4) * s3CubicMetricDeriv ρ + 18 * β * ρ ≤
        -(3 / 3640 : ℝ) * s3CubicMetric ρ) ∧
    (∀ β ρ : ℝ, 0 ≤ β → β ≤ 4 / 25 → 0 ≤ ρ → ρ ≤ 2 →
      (4 - ρ ^ 2) * s3CubicMetricDeriv2 ρ - 3 * ρ * s3CubicMetricDeriv ρ +
        5 * β * ρ * Real.sqrt (1 - ρ ^ 2 / 4) * s3CubicMetricDeriv ρ + 15 * β * ρ ≤
        -(3 / 3640 : ℝ) * s3CubicMetric ρ) := by
  have hs3_lo : (173 / 100 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs3_hi : Real.sqrt 3 < 174 / 100 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs10_lo : (316 / 100 : ℝ) < Real.sqrt 10 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs10_hi : Real.sqrt 10 < 317 / 100 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h5s10 : (0 : ℝ) < 5 + Real.sqrt 10 := by linarith
  refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num⟩,
    s3_cubic_metric_beats_one_eighth.2.1,
    s3_cubic_metric_beats_one_eighth.2.2.1⟩
  · linarith
  · rw [div_lt_div_iff₀ (by norm_num) h5s10]; nlinarith
  · rw [div_lt_div_iff₀ h5s10 (by norm_num)]; nlinarith
  · rw [div_lt_div_iff₀ (by norm_num) h5s10]; nlinarith
  · rw [div_lt_div_iff₀ h5s10 (by norm_num)]; nlinarith
  · linarith

end Item1Summary

end YMMassGap.FrontierVerified
