module

public import ym_mass_gap.opposite.moments

/-! Connect the opposite-slice argument to the stripped Wightman spectral
core. Only positive-time finite differences have to agree. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open MeasureTheory Real Set Filter Topology
open Gromov.Quantum.Thermal
open YMMassGap.QuantumRigidity.StrippedContinuumCore
open YMMassGap.QuantumRigidity.ContinuumSpectrumBridge

namespace YMMassGap.Opposite.Moments
open Torus

/-- A bound on the excited trace at one size. The matching conditions
supply Tori witnesses on the same tables at the tested cutoffs. -/
def Ready (Z : RigidityStep.Table) (t : ℕ) :=
  ∀ H : Tori Z, ThermalBridge.excess H t ≤ 1/480

def wilson (b : ℕ → ℕ → ℝ) (p k : ℕ) := table (su2 (b p k)) su2Haar

theorem ready_angles {t : ℕ} {b : ℝ} (ht : 2000 ≤ t) (pass : PassAngles b t) :
    Ready (table (su2 b) su2Haar) t := by
  let instT : NeZero (2*t) := ⟨by omega⟩
  let instL : NeZero (side t) := ⟨by unfold side;omega⟩
  obtain ⟨h,I,inst,M,c,tree,small⟩ := pass
  have l := Reveal.loss_bound b h M tree.tree
  exact fun H => small_excess H (by omega) (by linarith only [l,small])

theorem ready_recurrent {A : ℕ} {D : ℕ → ℕ} {b : ℕ → ℕ → ℝ}
    (cal : Recurrent (fun p k => 2000 ≤ A*D k ∧ PassAngles (b p k) (A*D k))) :
    Recurrent (fun p k => 2000 ≤ A*D k ∧ Ready (wilson b p k) (A*D k)) := by
  intro p₀
  obtain ⟨p,hp,w⟩ := cal p₀
  refine ⟨p,hp,fun k₀ => ?_⟩
  obtain ⟨k,hk,h,paid⟩ := w k₀
  exact ⟨k,hk,h,ready_angles h paid⟩

theorem rates {t : ℕ} {Z : RigidityStep.Table} (ht : 2000 ≤ t)
    (pass : Ready Z t) (H : Tori Z) :
    ∃ w : ℝ, 0 < w ∧ w ≤ 1 ∧ w^t = 1/5 ∧
      ∀ n : ℕ, 3*t ≤ n → (∀ i, H.r n n n i ≤ w) ∧
        exp (H.thermal n n n n) - 1 ≤ (1/96)*w^n := by
  let w := exp (log (1/5) / (t:ℝ))
  have hp : 0 < w := exp_pos _
  have hu : w ≤ 1 := exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
    (log_nonpos (by norm_num) (by norm_num)) (by positivity))
  have hw : w^t = 1/5 := by
    have ht₀ : (t:ℝ) ≠ 0 := by exact_mod_cast (show t ≠ 0 by omega)
    rw [show w = _ from rfl,←exp_natCast_mul,mul_div_cancel₀ _ ht₀,exp_log (by norm_num)]
  have he : ThermalBridge.excess H t ≤ (1/96)*w^t := by
    rw [hw]
    exact (pass H).trans (by norm_num)
  exact ⟨w,hp,hu,hw,fun _ hn => Bending.ThermalSteps.all_larger H ht hn hp.le hu he⟩

/-- A common spectral expansion for three time samples. The constant
term, the positive weights and even the number of terms may change with
the word, the mesh, the tolerance, and the starting time. -/
def Samples (μ : Measure ℝ) (τ : ℝ) (j : ℕ) (ε : ℝ) (x : ℕ → ℝ) :=
  ∃ (s : Finset ℕ) (a : ℕ → ℝ) (c : ℝ), (∀ i ∈ s, 0 ≤ a i) ∧
    ∀ k ∈ Icc (j+1) (j+3), |sample μ τ k - (c + ∑ i ∈ s, a i*(x i)^k)| ≤ ε

lemma discrete {μ : Measure ℝ} {τ ε : ℝ} {j : ℕ} {x : ℕ → ℝ}
    (h : Samples μ τ j ε x) (bounds : ∀ i, x i ∈ Icc (0:ℝ) (1/5)) :
    drop μ τ (j+2) ≤ 1/5*drop μ τ (j+1) + 12/5*ε := by
  obtain ⟨s,a,c,nn,m⟩ := h
  have l (i) (hi : i ∈ s) :
      a i*x i^(j+2) - a i*x i^(j+3) ≤ 1/5*(a i*x i^(j+1)-a i*x i^(j+2)) := by
    obtain ⟨lo,up⟩ := bounds i
    have e := mul_nonneg (mul_nonneg (nn i hi) (pow_nonneg lo (j+1)))
      (mul_nonneg (sub_nonneg.mpr up) (show 0 ≤ 1-x i by linarith))
    rw [pow_succ _ (j+2),pow_succ _ (j+1)]
    linarith only [e]
  have z := Finset.sum_le_sum l
  rw [← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_sub_distrib] at z
  have u := (abs_le.mp (m (j+1) (by constructor <;> omega))).1
  have v := (abs_le.mp (m (j+2) (by constructor <;> omega))).2
  have w := (abs_le.mp (m (j+3) (by constructor <;> omega))).1
  unfold drop
  linarith only [u,v,w,z]

/-- Compatibility at a fixed physical multiple A. An assertion of
convergence alone must identify the same table and positive spectral
weights. No numerical upper bound on the ratios is required here. -/
def Matches (S : StrippedSpectralCore) (A : ℕ) (D : ℕ → ℕ) (b : ℕ → ℕ → RigidityStep.Table) :=
  ∀ u ∈ S.cyclicSet, ∀ j : ℕ, ∀ ε : ℝ, 0 < ε →
    ∀ᶠ p : ℕ in atTop, ∀ᶠ k : ℕ in atTop,
      2000 ≤ A*D k → Ready (b p k) (A*D k) →
      ∃ (n : ℕ) (H : Tori (b p k)), 3*(A*D k) ≤ n ∧
        Samples (S.diagMeasure u) (2*(A:ℝ)) j ε (fun i => (H.r n n n i)^(A*D k))

theorem ratios {t n : ℕ} {b : RigidityStep.Table} (ht : 2000 ≤ t) (hn : 3*t ≤ n)
    (pass : Ready b t) (H : Tori b) (i : ℕ) :
    (H.r n n n i)^t ∈ Icc (0:ℝ) (1/5) := by
  obtain ⟨w,_,_,eq,u⟩ := rates ht pass H
  have a := (H.ratios n n n (by omega) (by omega) (by omega) i).1
  exact ⟨pow_nonneg a _,(pow_le_pow_left₀ a ((u n hn).1 i) t).trans_eq eq⟩

theorem transfer {S : StrippedSpectralCore} {A : ℕ} {D : ℕ → ℕ} {b : ℕ → ℕ → RigidityStep.Table}
    (a : 0 < A) (cal : Recurrent (fun p k => 2000 ≤ A*D k ∧ Ready (b p k) (A*D k)))
    (link : Matches S A D b) :
    S.proj (Ioo 0 (log 5 / (2*(A:ℝ)))) = 0 := by
  refine spectral_proj_zero_of_cyclic_null S measurableSet_Ioo ?_
  intro u hu
  let fin := S.diag_finite u
  have cut : exp (-(2*(A:ℝ)) * (log 5 / (2*(A:ℝ)))) = 1/5 := by
    rw [neg_mul,mul_div_cancel₀ _ (by positivity),exp_neg,exp_log (by norm_num),one_div]
  refine exclusion (S.diag_nonneg u) (by positivity) cut ?_
  intro j
  by_contra! h
  let ε := (drop (S.diagMeasure u) (2*A) (j+2)-1/5*drop (S.diagMeasure u) (2*A) (j+1))/3
  have ep : 0 < ε := div_pos (sub_pos.mpr h) (by norm_num)
  obtain ⟨p₀,g⟩ := eventually_atTop.1 (link u hu j ε ep)
  obtain ⟨p,hp,w⟩ := cal p₀
  obtain ⟨k₀,z⟩ := eventually_atTop.1 (g p hp)
  obtain ⟨k,hk,sz,test⟩ := w k₀
  obtain ⟨n,H,hn,approx⟩ := z k hk sz test
  have f := discrete approx (ratios sz hn test H)
  unfold ε at f
  linarith only [f,h]

theorem sharp (C : StrippedContinuum) {A : ℕ} {D : ℕ → ℕ} {b : ℕ → ℕ → RigidityStep.Table}
    (a : 0 < A) (cal : Recurrent (fun p k => 2000 ≤ A*D k ∧ Ready (b p k) (A*D k)))
    (link : Matches C.spec A D b) :
    ∃! m : ℝ, 0 < m ∧ log 5 / (2*(A:ℝ)) ≤ m ∧
      IsLUB {d : ℝ | 0 < d ∧ C.spec.proj (Ioo 0 d) = 0} m ∧ C.spec.proj (Ioo 0 m) = 0 := by
  have h := Real.log_pos (by norm_num : (1:ℝ) < 5)
  exact sharp_finite_mass_of_stripped_gap C (by positivity) (transfer a cal link)

end YMMassGap.Opposite.Moments
