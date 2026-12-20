module

public import ym_mass_gap.opposite.transfer

/-! Remove the periodic boundary before testing consecutive moments.
The two-copy majorant may depend on the cyclic vector and the three times,
but must be uniform in the period, cutoff and accuracy. -/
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

/-- A periodic diagonal trace, with ground entry y. B bounds the
diagonal part of the reflected four-copy moment. -/
def Periodic (r : ℕ → ℝ) (n : ℕ) (y z ε B : ℝ) :=
  ∃ (l : ℕ) (h : ℕ → ℂ), 2*l ≤ n ∧
    Summable (fun i => (r i)^(n-2*l)*‖h i‖^2) ∧
    let Z := 1 + ∑' i, (r i)^n
    let F := ((y:ℂ) + ∑' i, (((r i)^(n-l) : ℝ) : ℂ)*h i) / (Z:ℂ)
    ‖(z:ℂ)-F‖ ≤ ε ∧ (‖(y:ℂ)‖^2 + ∑' i, (r i)^(n-2*l)*‖h i‖^2)/Z ≤ B

theorem remove {r : ℕ → ℝ} {n : ℕ} {y z ε B : ℝ}
    (h : Periodic r n y z ε B) (nn : ∀ i, 0 ≤ r i)
    (s : Summable (fun i => (r i)^n)) (e : 0 ≤ ε)
    (reserve : (∑' i, (r i)^n)*B ≤ ε^2) : |z-y| ≤ 2*ε := by
  obtain ⟨l,a,hl,ha,w⟩ := h
  let Z := 1 + ∑' i, (r i)^n
  let F := ((y:ℂ) + ∑' i, (((r i)^(n-l) : ℝ) : ℂ)*a i) / (Z:ℂ)
  have bd : ‖F-y‖^2 ≤ ε^2 :=
    (periodic_trace_ground_state_bound (y:ℂ) nn hl s ha).2.trans
      ((mul_le_mul_of_nonneg_left w.2 (tsum_nonneg fun i => pow_nonneg (nn i) n)).trans reserve)
  have k := (sq_le_sq₀ (norm_nonneg _) e).mp bd
  have t := (dist_triangle (z:ℂ) F (y:ℂ))
  simp only [dist_eq_norm] at t
  have t := t.trans (add_le_add w.1 k)
  rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at t
  linarith

/-- A common padded word creates a constant component c and nonnegative
excited weights a. Only the periodic traces are compared to continuum data. -/
def Triple (μ : Measure ℝ) (τ : ℝ) (j : ℕ) (ε B : ℝ) (t n : ℕ) (r : ℕ → ℝ) :=
  ∃ (a : ℕ → ℝ) (c : ℝ), (∀ i, 0 ≤ a i) ∧ ∀ k ∈ Icc (j+1) (j+3),
    ∃ y : ℝ, HasSum (fun i => a i*((r i)^t)^k) (y-c) ∧
      Periodic r n y (sample μ τ k) ε B

theorem extract {μ : Measure ℝ} {τ ε B : ℝ} {j t n : ℕ} {r : ℕ → ℝ}
    (h : Triple μ τ j ε B t n r) (nn : ∀ i, 0 ≤ r i)
    (s : Summable (fun i => (r i)^n)) (e : 0 < ε)
    (reserve : (∑' i, (r i)^n)*B ≤ ε^2) :
    Samples μ τ j (3*ε) (fun i => (r i)^t) := by
  obtain ⟨a,c,ha,w⟩ := h
  have u (k : ℕ) (hk : k ∈ Finset.Icc (j+1) (j+3)) :
      ∀ᶠ S : Finset ℕ in atTop,
        |sample μ τ k-(c+∑ i ∈ S, a i*((r i)^t)^k)| ≤ 3*ε := by
    obtain ⟨y,hy,p⟩ := w k (Finset.mem_Icc.mp hk)
    have z := remove p nn s e.le reserve
    have d := Metric.eventually_nhds_iff_ball.mpr
      (show ∃ r : ℝ, 0 < r ∧ Metric.ball (y-c) r ⊆ Metric.ball (y-c) ε from
        ⟨ε,e,Subset.rfl⟩)
    filter_upwards [hy.eventually d] with S hS
    rw [Metric.mem_ball,Real.dist_eq] at hS
    exact abs_le.mpr ⟨by linarith [(abs_le.mp z).1,(abs_lt.mp hS).2],
      by linarith [(abs_le.mp z).2,(abs_lt.mp hS).1]⟩
  obtain ⟨S,hS⟩ := ((Finset.eventually_all _).mpr u).exists
  exact ⟨S,a,c,fun i _ => ha i,fun k hk => hS k (Finset.mem_Icc.mpr hk)⟩


theorem tail {t n m : ℕ} {b : RigidityStep.Table} (ht : 2000 ≤ t) (hn : 3*t ≤ n)
    (hmn : t*m ≤ n) (pass : Ready b t) (H : Tori b) :
    (∑' i, (H.r n n n i)^n) ≤ (1/5:ℝ)^m := by
  obtain ⟨w,hw,hu,eq,u⟩ := rates ht pass H
  have h3 : 3 ≤ n := by omega
  rw [(H.trace n n n n h3 h3 h3 h3).tsum_eq]
  apply ((u n hn).2).trans
  apply (mul_le_of_le_one_left (pow_nonneg hw.le n) (by norm_num : (1:ℝ)/96 ≤ 1)).trans
  rw [← eq,← pow_mul]
  exact pow_le_pow_of_le_one hw.le hu hmn

def PeriodicMatch (S : StrippedSpectralCore) (A : ℕ) (D : ℕ → ℕ) (b : ℕ → ℕ → RigidityStep.Table) :=
  ∀ u ∈ S.cyclicSet, ∀ j : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ ε : ℝ, 0 < ε → ∀ m : ℕ,
    ∀ᶠ p : ℕ in atTop, ∀ᶠ k : ℕ in atTop,
      ∃ (n : ℕ) (H : Tori (b p k)), 3*(A*D k) ≤ n ∧
        A*D k*m ≤ n ∧ Triple (S.diagMeasure u) (2*(A:ℝ)) j ε B (A*D k) n (H.r n n n)

theorem PeriodicMatch.matches {S : StrippedSpectralCore} {A : ℕ} {D : ℕ → ℕ}
    {b : ℕ → ℕ → RigidityStep.Table} (link : PeriodicMatch S A D b) : Matches S A D b := by
  intro u hu j ε ep
  obtain ⟨B,hB,data⟩ := link u hu j
  have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/5) (by norm_num)).mul_const B
  rw [zero_mul] at lim
  obtain ⟨m,hm⟩ := (lim.eventually (gt_mem_nhds (show (0:ℝ) < (ε/3)^2 by positivity))).exists
  filter_upwards [data (ε/3) (by positivity) m] with p hp
  filter_upwards [hp] with k hk
  intro sz test
  obtain ⟨n,H,hn,hmn,trip⟩ := hk
  refine ⟨n,H,hn,?_⟩
  have h3 : 3 ≤ n := by omega
  have reserve := (mul_le_mul_of_nonneg_right (tail sz hn hmn test H) hB).trans hm.le
  have z := extract trip (fun i => (H.ratios n n n h3 h3 h3 i).1)
    (H.trace n n n n h3 h3 h3 h3).summable (by positivity) reserve
  rwa [show 3*(ε/3) = ε by ring] at z

theorem periodic_transfer {S : StrippedSpectralCore} {A : ℕ} {D : ℕ → ℕ} {b : ℕ → ℕ → RigidityStep.Table}
    (a : 0 < A) (cal : Recurrent (fun p k => 2000 ≤ A*D k ∧ Ready (b p k) (A*D k)))
    (link : PeriodicMatch S A D b) :
    S.proj (Ioo 0 (log 5 / (2*(A:ℝ)))) = 0 :=
  transfer a cal link.matches

theorem periodic_sharp (C : StrippedContinuum) {A : ℕ} {D : ℕ → ℕ} {b : ℕ → ℕ → RigidityStep.Table}
    (a : 0 < A) (cal : Recurrent (fun p k => 2000 ≤ A*D k ∧ Ready (b p k) (A*D k)))
    (link : PeriodicMatch C.spec A D b) :
    ∃! m : ℝ, 0 < m ∧ log 5 / (2*(A:ℝ)) ≤ m ∧
      IsLUB {d : ℝ | 0 < d ∧ C.spec.proj (Ioo 0 d) = 0} m ∧ C.spec.proj (Ioo 0 m) = 0 :=
  sharp C a cal link.matches

end YMMassGap.Opposite.Moments
