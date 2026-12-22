module

public import MassGap.RigidityStep.Wilson
public import MassGap.RigidityStep.WilsonData
public import MassGap.ContinuumTarget

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Real Topology Filter
open Gromov.Quantum.ThermalScale

namespace YMMassGap.RigidityStep
open ContinuumTarget

structure Cutoff where
  r : ℕ
  n : ℕ
  [nz : NeZero n]
  b : ℝ
  a : ℝ
  ha : 0 < a
  hb : 0 < b
  hr : 2 ≤ r
  hn : 3*(r+1) ≤ n
  table : Table
  data : WilsonData b table
  test : defect r b ≤ 1/1000

attribute [instance] Cutoff.nz

namespace Cutoff
variable (R : Cutoff)
def vac := Classical.choose (R.data.all_volumes R.hr R.hn R.test)
def rate := Classical.choose (Classical.choose_spec (R.data.all_volumes R.hr R.hn R.test))
abbrev State := Space (2*R.n) → ℝ
def measures (u : R.State) := Continuous u ∧ dot (outside (2*R.n)) R.vac u = 0
def response (u : R.State) := signal (outside (2*R.n)) (wilson (2*R.n) R.r R.b) R.rate u

theorem growth (u : R.State) (hu : R.measures u) : Growth (R.response u) gain :=
  (Classical.choose_spec (Classical.choose_spec
    (R.data.all_volumes R.hr R.hn R.test))).2 u hu.1 hu.2

def ofDefect (r n : ℕ) [NeZero n] (b a : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hr : 2 ≤ r) (hn : 3 * (r + 1) ≤ n) (test : defect r b ≤ 1 / 1000) : Cutoff where
  r := r
  n := n
  b := b
  a := a
  ha := ha
  hb := hb
  hr := hr
  hn := hn
  table := wilsonTable b
  data := wilsonData b
  test := test
end Cutoff

variable {g : ContinuumTarget.Gauge} {R : Reference g} (Q : Theory R)
    (C : ℕ → Cutoff) (τ : ℝ)

def Matched (x : Q.H) : Prop :=
  ∃ u v : ∀ i, (C i).State, (∀ i, (C i).measures (u i) ∧ (C i).measures (v i)) ∧
    ∀ k : ℕ, Tendsto (fun i => (C i).response (u i) (1+k) + (C i).response (v i) (1+k))
      atTop (𝓝 (inner ℂ x (Q.sector.T (2*τ*(1+k)) x)).re)

theorem sparse (hτ : 0 < τ) (x : Q.H) (h : Matched Q C τ x) :
    Q.sector.Sparse x (log gain / τ) := by
  obtain ⟨u,v,hv,L⟩ := h
  let G := fun k : ℕ => (inner ℂ x (Q.sector.T (2*τ*(1+k)) x)).re
  refine ⟨gain^2 * G 0,fun r => ?_⟩
  obtain ⟨k,hk⟩ := exists_nat_gt (r/(2*τ))
  rw [div_lt_iff₀ (by positivity)] at hk
  refine ⟨2*τ*(1+k),by nlinarith only [hk,hτ],?_⟩
  have b : (gain^k)^2 * G k ≤ G 0 := by
    refine le_of_tendsto_of_tendsto ((L k).const_mul _) (L 0) (Eventually.of_forall fun i => ?_)
    dsimp only
    rw [mul_add]
    exact add_le_add ((C i).growth _ (hv i).1 1 k) ((C i).growth _ (hv i).2 1 k)
  have gp : 0 < gain := by unfold gain; norm_num
  have twice (z : ℝ) : exp (2*z) = exp z ^ 2 := by rw [two_mul,exp_add,sq]
  have e : exp (-(log gain / τ) * (2*τ*(1+k))) = ((gain^k)^2 * gain^2)⁻¹ := by
    rw [show -(log gain / τ) * (2*τ*(1+k)) = -(2*((k:ℝ)*log gain) + 2*log gain) by
      field_simp; ring,exp_neg, exp_add,twice,Real.exp_natCast_mul,
      twice,exp_log gp]
  rw [e, ← div_eq_inv_mul,le_div_iff₀ (by positivity)]
  change G k * _ ≤ _
  linarith only [mul_le_mul_of_nonneg_right b (sq_nonneg gain)]

structure Scaling : Prop where
  time : 0 < τ
  mesh : Tendsto (fun i => (C i).a) atTop (𝓝 0)
  large : Tendsto (fun i => (C i).a * (2*(C i).n)) atTop atTop
  step : Tendsto (fun i => (C i).a * period (C i).r) atTop (𝓝 τ)
  words : ∀ n B f, Matched Q C τ
    (Q.sector.center (word Q.fields.Φ n B f Q.fields.vacuum : Q.H))

theorem continuum (h : Scaling Q C τ) : Q.sector.HasGap (log gain / τ) := by
  apply Q.fields.gap_iff_words.mpr
  exact ⟨div_pos (log_pos (by unfold gain; norm_num)) h.time,
    fun n B f => sparse Q C τ h.time _ (h.words n B f)⟩

theorem target (h : Scaling Q C τ) : YangMills4D R :=
  Q.of_gap (continuum Q C τ h)

end YMMassGap.RigidityStep
