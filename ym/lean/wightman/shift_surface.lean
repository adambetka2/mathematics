import ShiftWave

/-!
# Translating the joint tempered boundary

The right-half-plane variable has imaginary boundary i t. This moves
the second subword by real time -t. Translation of a joint Schwartz
test by the opposite amount gives the input for the surface functional.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open YangMills YangMills.Wilson YangMills.Reconstruction MeasureTheory Filter Set Complex
open scoped Topology

namespace YMMassGap.Shift.OpenAI.TubeWave

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}
    {χ : T.Character} {H : HilbertSpace} {A : WightmanTheory H T.labels}
    {n : ℕ} {γ : ℝ} (P : PhaseSource T χ H A) (v : Fin n → T.labels.carrier)
    (e : Fin n → ℝ)

def displacement (t u : ℝ) := clock (-t) + space u

def change (t u : ℝ) := carry e (displacement t u)

theorem change_eq (t u : ℝ) :
    change e t u = delay e (-t) + carry e (space u) := by
  apply PiLp.ext
  intro i
  exact smul_add (e i) (clock (-t)) (space u)

def line (r : ℝ) (x : Points n) :=
  basic P v (Hierarchy.complexShift r Wave.levels x) x

theorem on_line (r t u : ℝ) (x : Points n) :
    line P v r (x+change e t u) =
      basic P v (Wave.times (q x) e r (t*I)) (jump e x u) := by
  have ha : x + change e t u = jump e x u + delay e (-t) := by
    rw [change_eq,jump]
    abel
  have ht : Hierarchy.complexShift r Wave.levels (jump e x u + delay e (-t)) =
      Wave.times (q x) e r (t*I) := by
    funext i
    change (↑(q (jump e x u + delay e (-t)) i):ℂ) + _ = _
    rw [q_add]
    unfold jump
    rw [q_side]
    simp only [Wave.times,ofReal_add,ofReal_mul,ofReal_neg]
    linear_combination -(t:ℂ)*↑(e i)*Complex.I_mul_I
  unfold line basic
  rw [ha,ht,space_delay]

theorem on_zero (r t : ℝ) (x : Points n) :
    line P v r (x+change e t 0) = basic P v (Wave.times (q x) e r (t*I)) x := by
  have eq : space 0 = 0 := by ext i; simp [space]
  rw [on_line]
  have z : carry e 0 = 0 := by ext i; simp [carry]
  rw [jump,eq,z,add_zero]

def sample (f : JointTest n) (t u r : ℝ) :=
  ∫ x, line P v r (x + change e t u) * f x

def reading (f : JointTest n) (t u : ℝ) :=
  P.surface n v (SchwartzMap.compSubConstCLM ℂ (change e t u) f)

theorem sample_eq (f : JointTest n) (t u r : ℝ) :
    sample P v e f t u r =
      ∫ x, line P v r x * (SchwartzMap.compSubConstCLM ℂ (change e t u) f) x := by
  conv_rhs => rw [← integral_add_right_eq_self (μ:=volume) _ (change e t u)]
  simp [sample]

theorem sample_int (f : JointTest n) (t u : ℝ) {r : ℝ} (hr : 0 < r) :
    Integrable (fun x => line P v r (x+change e t u) * f x) := by
  let a := change e t u
  let h := SchwartzMap.compSubConstCLM ℂ a f
  have int : Integrable (fun x => line P v r x * h x) :=
    P.integrable n v Wave.levels Wave.levels_strict r hr h
  simpa [h,a] using int.comp_add_right a

theorem sample_limit (f : JointTest n) (t u : ℝ) :
    Tendsto (sample P v e f t u) (𝓝[>] 0) (𝓝 (reading P v e f t u)) := by
  simp_rw [funext (sample_eq P v e f t u)]
  exact P.boundary n v Wave.levels Wave.levels_strict _

def second (p : ℝ → ℂ) := p 0 + p 0 - p 1 - p (-1)

theorem joint_limit (f : JointTest n) (t : ℝ) :
    Tendsto (fun r : ℝ => ∫ x, fn P v e r (t*I) x * f x)
      (𝓝[>] 0) (𝓝 (second (reading P v e f t))) := by
  have d := sample_limit P v e f t
  apply ((((d 0).add (d 0)).sub (d 1)).sub (d (-1))).congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  have int u := sample_int P v e f t u (r:=r) hr
  unfold sample
  erw [← integral_add (int 0) (int 0),
    ← integral_sub ((int 0).add (int 0)) (int 1),
    ← integral_sub (((int 0).add (int 0)).sub (int 1)) (int (-1))]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only [Pi.add_apply,Pi.sub_apply]
  rw [on_zero,on_line,on_line]
  simp only [fn,spread,contrast,sub_mul,add_mul]

theorem exclusion_of_pure (hγ : 0 ≤ γ) (he : Monotone e)
    (hp : ∀ x, Wave.Pure (spread P v e x) e γ) (f : JointTest n)
    {ρ : Measure ℝ} [IsFiniteMeasure ρ] (pos : ∀ᵐ u ∂ρ, 0 ≤ u)
    (id : ∀ t : ℝ, second (reading P v e f t) = Wave.transform ρ (t*I)) :
    ρ (Iio γ) = 0 := by
  obtain ⟨S,hs⟩ := slices_of_pure P v e hγ he hp
  apply S.exclusion volume hγ f pos
  · intro x g
    refine ⟨second (reading P v e g x),?_⟩
    simp only [Wave.Slices.read,hs]
    exact joint_limit P v e g x
  · intro x
    simp only [Wave.Slices.read,hs,← id]
    exact joint_limit P v e f x

theorem exclusion (recn : T.Reconstructed) (hγ : 0 ≤ γ) (eu : Euclidean T χ γ)
    (he : Monotone e) (eb : ∀ i, e i = 0 ∨ e i = 1) (f : JointTest n)
    {ρ : Measure ℝ} [IsFiniteMeasure ρ] (pos : ∀ᵐ u ∂ρ, 0 ≤ u)
    (id : ∀ t : ℝ, second (reading P v e f t) = Wave.transform ρ (t*I)) :
    ρ (Iio γ) = 0 :=
  exclusion_of_pure P v e hγ he (pure_of_euclidean P v e recn eu he eb) f pos id

end YMMassGap.Shift.OpenAI.TubeWave
