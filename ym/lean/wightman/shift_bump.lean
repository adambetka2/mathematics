import ShiftProfiles

/-!
# Shrinking tensor tests on the exact joint configuration space

Use the Euclidean volume on the nested PiLp type in the interface.
Flattening the two finite index sets is an isometry. The measure
calculation makes all normalizations independent of the word length.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open YangMills YangMills.Wilson YangMills.Reconstruction MeasureTheory Filter Set Complex Metric
open scoped Topology ComplexConjugate

namespace YMMassGap.Shift.OpenAI.TubeWave

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}
    {χ : T.Character} {H : HilbertSpace} {A : WightmanTheory H T.labels}
    {n : ℕ} (P : PhaseSource T χ H A) (v : Fin n → T.labels.carrier)

theorem volume_curry (n : ℕ) :
    MeasurePreserving (MeasurableEquiv.piCurry
      (fun (_ : Fin n) (_ : Axis) => ℝ)).symm := by
  let e := (MeasurableEquiv.piCurry (fun (_ : Fin n) (_ : Axis) => ℝ)).symm
  refine ⟨e.measurable,(Measure.pi_eq (μ:=fun _ => volume) fun s hs => ?_).symm⟩
  have eq : e ⁻¹' (univ.pi s) =
      univ.pi (fun i => univ.pi fun j => s ⟨i,j⟩) := by
    ext x
    simp only [mem_preimage,Set.mem_pi,mem_univ,true_implies]
    exact ⟨fun h i j => h ⟨i,j⟩,fun h ⟨i,j⟩ => h i j⟩
  rw [e.map_apply,eq,volume_pi_pi,Fintype.prod_sigma]
  simp only [volume_pi_pi]

theorem points_vol (n : ℕ) :
    MeasurePreserving (@WithLp.toLp 2 (Fin n → Spacetime)) := by
  have l := volume_preserving_pi (fun _ : Fin n => PiLp.volume_preserving_ofLp Axis)
  have f := (LinearIsometryEquiv.piLpCurry ℝ 2
    (fun (_ : Fin n) (_ : Axis) => ℝ)).measurePreserving
  have v := f.comp ((PiLp.volume_preserving_toLp _).comp ((volume_curry n).comp l))
  exact v

def bump (x : Spacetime) (r : ℝ) : ContDiffBump x :=
  if h : 0 < r then ⟨r/2,r,by positivity,by linarith⟩ else ⟨1,2,by norm_num,by norm_num⟩

def atom (x : Spacetime) (r : ℝ) : TestFunction :=
  (((bump x r).hasCompactSupport_normed (μ:=volume)).comp_left
    (show ofRealCLM 0 = 0 from map_zero _)).toSchwartzMap
    (ofRealCLM.contDiff.comp (bump x r).contDiff_normed)

theorem atom_eq (x : Spacetime) (r : ℝ) (u : Spacetime) :
    atom x r u = ((bump x r).normed volume u:ℂ) := rfl

theorem atom_adj (x : Spacetime) (r : ℝ) :
    conjugateTest (atom x r) = atom x r := by
  ext u
  change conj (atom x r u) = _
  rw [atom_eq,conj_ofReal]

def density (x : Points n) (r : ℝ) (u : Points n) :=
  ∏ i, (bump (x i) r).normed volume (u i)

theorem density_nonneg (x : Points n) (r : ℝ) (u : Points n) : 0 ≤ density x r u :=
  Finset.prod_nonneg (fun _ _ => ContDiffBump.nonneg_normed ..)

theorem density_integral (x : Points n) (r : ℝ) :
    ∫ u, density x r u = 1 := by
  have em : MeasurableEmbedding (@WithLp.toLp 2 (Fin n → Spacetime)) :=
    (PiLp.homeomorph 2 (fun _ : Fin n => Spacetime)).symm.measurableEmbedding
  rw [← (points_vol n).integral_comp em]
  change (∫ u : Fin n → Spacetime, ∏ i, (bump (x i) r).normed volume (u i)
    ∂Measure.pi (fun _ => volume)) = 1
  rw [integral_fintype_prod_eq_prod (fun i => (bump (x i) r).normed volume)]
  simp [ContDiffBump.integral_normed]

theorem density_tensor (x : Points n) (r : ℝ) (u : Points n) :
    Hierarchy.tensorTest (fun i => atom (x i) r) u = ↑(density x r u) := by
  simp [Hierarchy.tensorTest,density,atom_eq,ofReal_prod]

theorem density_small (x : Points n) {r : ℝ} (hr : 0 < r) (u : Points n)
    (hu : density x r u ≠ 0) : dist u.ofLp x.ofLp < r := by
  rw [dist_pi_lt_iff hr]
  intro i
  have hn := (Finset.prod_ne_zero_iff.mp hu) i (Finset.mem_univ _)
  have h : u i ∈ Function.support ((bump (x i) r).normed volume) := hn
  rw [ContDiffBump.support_normed_eq,mem_ball] at h
  simpa only [bump,dite_eq_left hr] using h

theorem density_tendsto (x : Points n) {F : Points n → ℂ}
    (hc : Continuous F)
    (int : ∀ r, Integrable (fun u => F u * (density x r u:ℂ))) :
    Tendsto (fun r => ∫ u, F u * (density x r u:ℂ)) (𝓝[>] 0) (𝓝 (F x)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have e := (hc.comp (PiLp.homeomorph 2 (fun _ : Fin n => Spacetime)).symm.continuous)
  obtain ⟨δ,hd,hδ⟩ := Metric.continuousAt_iff.mp (e.continuousAt (x:=x.ofLp)) (ε/2) (by positivity)
  filter_upwards [Ioc_mem_nhdsGT hd] with r hr
  have id : Integrable (density x r) :=
    by
      by_contra heq
      exact one_ne_zero ((density_integral x r).symm.trans (integral_undef heq))
  have c := id.ofReal.const_mul (F x)
  have h : (∫ u, F x * (density x r u:ℂ)) = F x := by
    rw [integral_const_mul,integral_complex_ofReal,density_integral,ofReal_one,mul_one]
  rw [dist_eq_norm]
  conv_lhs => rhs; rw [← h]
  erw [← integral_sub (int r) c]
  apply lt_of_le_of_lt (norm_integral_le_of_norm_le
    (id.const_mul (ε/2)) (Eventually.of_forall fun u => ?_)) ?_
  · rw [integral_const_mul,density_integral]
    linarith
  · erw [← sub_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (density_nonneg ..)]
    by_cases hz : density x r u = 0
    · simp [hz]
    have b : dist (F u) (F x) < ε/2 := hδ ((density_small x hr.1 u hz).trans_le hr.2)
    rw [dist_eq_norm] at b
    exact mul_le_mul_of_nonneg_right b.le (density_nonneg ..)

def pointTest (x : Points n) (r : ℝ) : JointTest n :=
  (P.tensor n v (fun i => atom (x i) r)).choose

theorem pointTest_eq (x : Points n) (r : ℝ) (u : Points n) :
    pointTest P v x r u = Hierarchy.tensorTest (fun i => atom (x i) r) u :=
  (P.tensor n v _).choose_spec.1 u

theorem point_limit (x : Points n) {h : Fin n → ℝ} (hh : StrictMono h) :
    Tendsto (fun r => insideValue P v h (pointTest P v x r)) (𝓝[>] 0)
      (𝓝 (center P v h x)) := by
  have e (r : ℝ) (u : Points n) : pointTest P v x r u = ↑(density x r u) :=
    (pointTest_eq P v x r u).trans (density_tensor x r u)
  simp only [insideValue,e]
  apply density_tendsto x (center_cont P v hh)
  intro r
  simp only [← e]
  exact P.integrable n v h hh 1 zero_lt_one _

end YMMassGap.Shift.OpenAI.TubeWave

#print axioms YMMassGap.Shift.OpenAI.TubeWave.point_limit
