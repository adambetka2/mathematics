module

public import ym_mass_gap.opposite.periodic

/-! Selection from unselected periodic one- and two-word readings.
Index trains by the physical translations 2w + 2Aj, with fixed padding w. -/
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

def Reading (r : ℕ → ℝ) (n : ℕ) (y z : ℂ) (ε B : ℝ) :=
  ∃ (l : ℕ) (h : ℕ → ℂ), 2*l ≤ n ∧
    Summable (fun i => (r i)^(n-2*l)*‖h i‖^2) ∧
    let Z := 1 + ∑' i, (r i)^n
    let F := (y + ∑' i, (((r i)^(n-l) : ℝ) : ℂ)*h i) / (Z:ℂ)
    ‖z-F‖ ≤ ε ∧ (‖y‖^2 + ∑' i, (r i)^(n-2*l)*‖h i‖^2)/Z ≤ B

theorem Reading.remove {r : ℕ → ℝ} {n : ℕ} {y z : ℂ} {ε B : ℝ}
    (h : Reading r n y z ε B) (nn : ∀ i, 0 ≤ r i)
    (s : Summable (fun i => (r i)^n)) (e : 0 ≤ ε)
    (reserve : (∑' i, (r i)^n)*B ≤ ε^2) : ‖z-y‖ ≤ 2*ε := by
  obtain ⟨l,a,hl,ha,w⟩ := h
  let Z := 1 + ∑' i, (r i)^n
  let F := (y + ∑' i, (((r i)^(n-l) : ℝ) : ℂ)*a i) / (Z:ℂ)
  have bd : ‖F-y‖^2 ≤ ε^2 :=
    (periodic_trace_ground_state_bound y nn hl s ha).2.trans
      ((mul_le_mul_of_nonneg_left w.2 (tsum_nonneg fun i => pow_nonneg (nn i) n)).trans reserve)
  have k := (sq_le_sq₀ (norm_nonneg _) e).mp bd
  have t := dist_triangle z F y
  simp only [dist_eq_norm] at t
  exact t.trans ((add_le_add w.1 k).trans_eq (two_mul ε).symm)

/-- The total excited weight bound M can be supplied by the padded
zero-separation norm. The diagonal second moments B may grow with j. -/
def TrainMatch (C : StrippedContinuum) (A : ℕ) (D : ℕ → ℕ) (b : ℕ → ℕ → RigidityStep.Table) :=
  ∀ w : C.Word, ∃ M : ℝ, 0 ≤ M ∧ ∀ j : ℕ,
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ε : ℝ, 0 < ε → ∀ m : ℕ,
    ∀ᶠ p : ℕ in atTop, ∀ᶠ k : ℕ in atTop,
      ∃ (n : ℕ) (H : Tori (b p k)), 3*(A*D k) ≤ n ∧
        A*D k*m ≤ n ∧ ∃ (y : ℂ) (u : ℕ → ℝ), (∀ i, 0 ≤ u i) ∧ Summable u ∧
        (∑' i, u i) ≤ M ∧ Reading (H.r n n n) n y (C.unselected w) ε B ∧
        Reading (H.r n n n) n
          (star y*y + ((∑' i, u i*((H.r n n n i)^(A*D k))^j : ℝ) : ℂ))
          (C.trainCorr w j) ε B

lemma train_estimate {C : StrippedContinuum} {A : ℕ} {D : ℕ → ℕ} {b : ℕ → ℕ → RigidityStep.Table}
    (cal : Recurrent (fun p k => 2000 ≤ A*D k ∧ Ready (b p k) (A*D k)))
    (link : TrainMatch C A D b) (w : C.Word) :
    ∃ M : ℝ, ∀ j : ℕ, ∀ ε : ℝ, 0 < ε → ∃ y : ℂ, ‖C.unselected w-y‖ ≤ 2*ε ∧
      ‖C.trainCorr w j-star y*y‖ ≤ 2*ε + M*(1/5)^j := by
  obtain ⟨M,_,u⟩ := link w
  refine ⟨M,fun j ε ep => ?_⟩
  obtain ⟨B,hB,data⟩ := u j
  have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/5) (by norm_num)).mul_const B
  rw [zero_mul] at lim
  obtain ⟨m,hm⟩ := (lim.eventually (gt_mem_nhds (show (0:ℝ) < ε^2 by positivity))).exists
  obtain ⟨p₀,g⟩ := eventually_atTop.1 (data ε ep m)
  obtain ⟨p,hp,v⟩ := cal p₀
  obtain ⟨k₀,z⟩ := eventually_atTop.1 (g p hp)
  obtain ⟨k,hk,sz,test⟩ := v k₀
  obtain ⟨n,H,hn,hmn,y,d,nd,sd,bd,one,two⟩ := z k hk
  have h3 : 3 ≤ n := by omega
  have reserve := (mul_le_mul_of_nonneg_right (tail sz hn hmn test H) hB).trans hm.le
  have nn := fun i => (H.ratios n n n h3 h3 h3 i).1
  have summ := (H.trace n n n n h3 h3 h3 h3).summable
  refine ⟨y,one.remove nn summ ep.le reserve,?_⟩
  let f := fun i => d i*((H.r n n n i)^(A*D k))^j
  have pos (i) : 0 ≤ f i := mul_nonneg (nd i) (pow_nonneg (pow_nonneg (nn i) _) _)
  have ub (i) : f i ≤ d i*(1/5)^j := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (ratios sz hn test H i).1 (ratios sz hn test H i).2 _) (nd i)
  have sf := Summable.of_nonneg_of_le pos ub (sd.mul_right _)
  have bound := sf.tsum_le_tsum ub (sd.mul_right _)
  rw [tsum_mul_right] at bound
  have e : ‖((∑' i, f i : ℝ) : ℂ)‖ ≤ M*(1/5)^j := by
    rw [Complex.norm_real,Real.norm_of_nonneg (tsum_nonneg pos)]
    exact bound.trans (mul_le_mul_of_nonneg_right bd (by positivity))
  have t := dist_triangle (C.trainCorr w j) (star y*y + ((∑' i, f i : ℝ) : ℂ)) (star y*y)
  simp only [dist_eq_norm,add_sub_cancel_left] at t
  exact t.trans (add_le_add (two.remove nn summ ep.le reserve) e)


theorem selection {C : StrippedContinuum} {A : ℕ} {D : ℕ → ℕ} {b : ℕ → ℕ → RigidityStep.Table}
    (cal : Recurrent (fun p k => 2000 ≤ A*D k ∧ Ready (b p k) (A*D k)))
    (link : TrainMatch C A D b) :
    (∀ (χ : C.Character) (w : C.Word), C.sig χ w = C.unselected w) ∧
      Subsingleton C.Character := by
  apply unique_vacuum_phase_of_clustering
  intro w
  obtain ⟨M,step⟩ := train_estimate cal link w
  let e (j : ℕ) := (1/5:ℝ)^j
  have he : Tendsto e atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  choose y a b using fun j => step j (e j) (by unfold e;positivity)
  have he' : Tendsto (fun j => 2*e j) atTop (𝓝 0) := by simpa using he.const_mul 2
  have hy : Tendsto y atTop (𝓝 (C.unselected w)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun j => norm_nonneg _) (fun j => by rw [norm_sub_rev];exact a j) he'
  have hz : Tendsto (fun j => C.trainCorr w j-star (y j)*y j) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun j => norm_nonneg _) b (by simpa [e] using he'.add (he.const_mul M))
  simpa using hz.add (hy.star.mul hy)

theorem combined (C : StrippedContinuum) {A : ℕ} {D : ℕ → ℕ} {b : ℕ → ℕ → RigidityStep.Table}
    (a : 0 < A) (cal : Recurrent (fun p k => 2000 ≤ A*D k ∧ Ready (b p k) (A*D k)))
    (train : TrainMatch C A D b) (link : Subsingleton C.Character → PeriodicMatch C.spec A D b) :
    Subsingleton C.Character ∧ C.spec.proj (Ioo 0 (log 5 / (2*(A:ℝ)))) = 0 ∧
      ∃! m : ℝ, 0 < m ∧ log 5 / (2*(A:ℝ)) ≤ m ∧
        IsLUB {d : ℝ | 0 < d ∧ C.spec.proj (Ioo 0 d) = 0} m ∧ C.spec.proj (Ioo 0 m) = 0 := by
  have h := (selection cal train).2
  exact ⟨h,periodic_transfer a cal (link h),periodic_sharp C a cal (link h)⟩

end YMMassGap.Opposite.Moments
