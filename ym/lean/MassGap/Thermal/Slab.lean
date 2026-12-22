module

public import MassGap.Thermal.Periods
public import MassGap.RigidityStep

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open MeasureTheory Set Real Topology Filter
open Gromov.Quantum.ThermalScale

namespace YMMassGap.RigidityStep

variable {X : Type} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {K : X → X → ℝ} {w u : X → ℝ} {l : ℝ}
    [SecondCountableTopology X] [μ.IsOpenPosMeasure] [Nonempty X]

namespace Level
variable (d : Level μ K w l)
include d

omit [μ.IsOpenPosMeasure] [Nonempty X] in
theorem invariant_mix (hu : Continuous u) (ho : dot μ w u = 0) (a : ℝ) :
    ∀ j, signal μ K l (mix w u a) j = signal μ K l u j + a^2 * dot μ w w := by
  have inv (j : ℕ) : Continuous (evolve μ K l u j) ∧ dot μ w (evolve μ K l u j) = 0 ∧
      evolve μ K l (mix w u a) j = mix w (evolve μ K l u j) a := by
    induction j with
    | zero => exact ⟨hu,ho,rfl⟩
    | succ k ih =>
      rw [evolve,evolve,ih.2.2]
      refine ⟨continuous_const.smul (act_cont d.cont ih.1),?_,?_⟩
      · rw [homogeneous,d.center ih.1 ih.2.1,mul_zero]
      · funext x
        change l⁻¹ * dot μ (K x) (mix w _ a) = l⁻¹ * act μ K _ x + a*w x
        rw [dot_mix d.state.cont ih.1 (row_cont d.cont x)]
        change l⁻¹ * (act μ K _ x + a * act μ K w x) = _
        rw [d.eig,Pi.smul_apply,smul_eq_mul]
        have := d.lp
        field_simp
  intro j
  obtain ⟨hj,oj,e⟩ := inv j
  rw [signal,e,norm_mix d.state.cont hj oj]
  rfl

omit [μ.IsOpenPosMeasure] [Nonempty X] in
theorem compare_centered (hu : Continuous u) (h : Growth (signal μ K l u) gain) :
    signal μ K l u 1 - signal μ K l u 2 ≤
      (98/125)^2 * (signal μ K l u 0 - signal μ K l u 1) := by
  let v := evolve μ K l u 1
  let z := evolve μ K l u 2
  have cv : Continuous v := continuous_const.smul (act_cont d.cont hu)
  have cz : Continuous z := continuous_const.smul (act_cont d.cont cv)
  have cross : dot μ u z = dot μ v v := by
    change dot μ u (l⁻¹ • act μ K v) = dot μ (l⁻¹ • act μ K u) v
    rw [homogeneous, adjoint d.cont d.sym hu cv,swap (l⁻¹ • act μ K u) v,
      homogeneous,swap v (act μ K u)]
  have he := dot_nn μ (mix u z (-((98/125)^2)))
  rw [dot_mix hu cz (mix_cont hu cz _),swap _ z,swap (mix u z _) u,
    dot_mix hu cz cz,dot_mix hu cz hu,swap z u,cross] at he
  have hg := h 0 1
  rw [pow_one] at hg
  change gain^2 * dot μ v v ≤ dot μ u u at hg
  unfold gain at hg
  change dot μ v v - dot μ z z ≤ (98/125)^2 * (dot μ u u - dot μ v v)
  linarith only [hg,he]

theorem compare_uncentered (hu : Continuous u)
    (h : ∀ v, Continuous v → dot μ w v = 0 → Growth (signal μ K l v) gain) :
    signal μ K l u 1 - signal μ K l u 2 ≤
      (98/125)^2 * (signal μ K l u 0 - signal μ K l u 1) := by
  let a := dot μ u w / dot μ w w
  let z := mix w u (-a)
  have ca : a * dot μ w w = dot μ u w := div_mul_cancel₀ _ d.wp.ne'
  have cz : Continuous z := mix_cont d.state.cont hu _
  have oz : dot μ w z = 0 := by
    rw [show z = mix w u (-a) from rfl, dot_mix d.state.cont hu d.state.cont,swap w u]
    linarith only [ca]
  have ez : mix w z a = u := by ext x; simp [z,mix]
  have hw := d.invariant_mix cz oz a
  rw [ez] at hw
  rw [hw 1, hw 2, hw 0,add_sub_add_right_eq_sub,add_sub_add_right_eq_sub]
  exact d.compare_centered cz (h z cz oz)

end Level

section
omit [μ.IsOpenPosMeasure] [Nonempty X] [SecondCountableTopology X]

theorem rows_cont {B : X → X → ℝ} (hc : Continuous (fun p : X × X => K p.1 p.2))
    (hB : Continuous (fun p : X × X => B p.1 p.2)) (j : ℕ) :
    Continuous (fun x => signal μ K l (B x) j) := by
  have he (m : ℕ) : Continuous (fun p : X × X => evolve μ K l (B p.1) m p.2) := by
    induction m with
    | zero => exact hB
    | succ m ih =>
      have hh : Continuous (fun p : (X × X) × X => K p.1.2 p.2 * evolve μ K l (B p.1.1) m p.2) :=
        (hc.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)).mul
          (ih.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
      change Continuous (fun p : X × X => l⁻¹ *
        ∫ z, K p.2 z * evolve μ K l (B p.1) m z ∂μ)
      exact continuous_const.mul (cp hh)
  exact cp ((he j).mul (he j))

end

attribute [local instance] haar_open
namespace Cutoff
variable (C : Cutoff)

theorem row (u : C.State) (hu : Continuous u) :
    C.response u 1 - C.response u 2 ≤
      (98/125)^2 * (C.response u 0 - C.response u 1) := by
  have h := Classical.choose_spec (Classical.choose_spec (C.data.all_volumes C.hr C.hn C.test))
  exact h.1.compare_uncentered hu h.2

abbrev Kernel := Space (2*C.n) → C.State
def regular (B : C.Kernel) := Continuous (fun p : Space (2*C.n) × Space (2*C.n) => B p.1 p.2)
def square (B : C.Kernel) (j : ℕ) := ∫ x, C.response (B x) j ∂outside (2*C.n)

theorem squares (B : C.Kernel) (hc : C.regular B) :
    C.square B 1 - C.square B 2 ≤
      (98/125)^2 * (C.square B 0 - C.square B 1) := by
  have h := Classical.choose_spec (Classical.choose_spec (C.data.all_volumes C.hr C.hn C.test))
  have hi (j : ℕ) : Integrable (fun x => C.response (B x) j) (outside (2*C.n)) :=
    ci (rows_cont h.1.cont hc j)
  unfold square
  rw [← integral_sub (hi 1) (hi 2),← integral_sub (hi 0) (hi 1),← integral_const_mul]
  exact integral_mono ((hi 1).sub (hi 2)) (((hi 0).sub (hi 1)).const_mul _)
    fun x => C.row _ (row_cont hc x)

structure Probe where
  re : C.Kernel
  im : C.Kernel
  rc : C.regular re
  ic : C.regular im

namespace Probe
variable {C} (B : C.Probe)

def read (j : ℕ) := C.square B.re j + C.square B.im j
def diff (j : ℕ) := B.read j - B.read (j+1)

theorem compare : B.diff 1 ≤ (98/125)^2 * B.diff 0 := by
  unfold diff read
  norm_num
  linarith only [C.squares _ B.rc, C.squares _ B.ic]

end Probe
end Cutoff

open ContinuumTarget

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] (S : Sector H) (C : ℕ → Cutoff) (s τ : ℝ)

def DifferenceMatch (x : H) (B : ∀ i, (C i).Probe) : Prop :=
  Tendsto (fun i => (B i).diff 0) atTop (𝓝 (Periods.loss S x (2*τ) s)) ∧
  Tendsto (fun i => (B i).diff 1) atTop (𝓝 (Periods.loss S x (2*τ) (s+2*τ)))

theorem of_differences {P : Set H} (hd : Dense P) (hs : 0 ≤ s) (ht : 0 < τ)
    (test : ∀ x ∈ P, ∃ B, DifferenceMatch S C s τ x B) :
    S.OpenGap (log (125/98) / τ) := by
  apply (Periods.fixed_iff S hd hs (show 0 < 2*τ by positivity)
    (div_pos (log_pos (by norm_num : (1:ℝ) < 125/98)) ht)).mpr
  intro x hx
  obtain ⟨B,h₀,h₁⟩ := test x hx
  rw [show -(log (125/98)/τ) * (2*τ) = -log (125/98) + -log (125/98) by
    field_simp; ring,exp_add,exp_neg,exp_log (by norm_num),
    show (125/98 : ℝ)⁻¹ * (125/98)⁻¹ = (98/125)^2 by norm_num]
  exact le_of_tendsto_of_tendsto h₁ (h₀.const_mul _) (Eventually.of_forall fun i => (B i).compare)

structure ThreeTimes (P : Set H) (B : ∀ i, H → (C i).Probe) : Prop where
  start : 0 < s
  time : 0 < τ
  mesh : Tendsto (fun i => (C i).a) atTop (𝓝 0)
  large : Tendsto (fun i => (C i).a * (2*(C i).n)) atTop atTop
  step : Tendsto (fun i => (C i).a * period (C i).r) atTop (𝓝 τ)
  matchings : ∀ x ∈ P, DifferenceMatch S C s τ x (fun i => B i x)

end YMMassGap.RigidityStep
