module

public import MassGap.RigidityStep.Vacuum
public import Gromov.Quantum.ThermalScale.Retention

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
open MeasureTheory Set Real Topology Filter
open Gromov.Quantum.ThermalScale

namespace YMMassGap.RigidityStep

variable {X : Type} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {H K : X → X → ℝ} {w u v : X → ℝ} {l : ℝ}

def block (μ : Measure X) (H : X → X → ℝ) (x y : X) :=
  ∫ z, H z x * H z y ∂μ

theorem block_cont (hc : Continuous (fun p : X × X => H p.1 p.2)) :
    Continuous (fun p : X × X => block μ H p.1 p.2) :=
  cp ((hc.comp (continuous_snd.prodMk continuous_fst.fst)).mul
    (hc.comp (continuous_snd.prodMk continuous_fst.snd)))

theorem block_pos [Nonempty X] [μ.IsOpenPosMeasure]
    (hc : Continuous (fun p : X × X => H p.1 p.2)) (hp : ∀ x y, 0 < H x y) (x y : X) :
    0 < block μ H x y := by
  have c (z : X) : Continuous (fun t => H t z) :=
    hc.comp (continuous_id.prodMk continuous_const)
  exact cp_pos (a := x) ((c x).mul (c y)) (fun t => (mul_pos (hp t x) (hp t y)).le)
    (mul_pos (hp x x) (hp x y))

variable [SecondCountableTopology X]

theorem factor (hc : Continuous (fun p : X × X => H p.1 p.2)) (hv : Continuous v) (x : X) :
    act μ (block μ H) v x = ∫ z, H z x * act μ H v z ∂μ := by
  have h : Continuous (fun p : X × X => H p.2 x * H p.2 p.1 * v p.1) :=
    ((hc.comp (continuous_snd.prodMk continuous_const)).mul
      (hc.comp (continuous_snd.prodMk continuous_fst))).mul (hv.comp continuous_fst)
  unfold act block
  simp_rw [← integral_mul_const]
  rw [integral_integral_swap (f := fun y z => H z x * H z y * v y) (ci h)]
  simp_rw [mul_assoc, integral_const_mul]

theorem energy (hc : Continuous (fun p : X × X => H p.1 p.2))
    (hu : Continuous u) (hv : Continuous v) :
    dot μ u (act μ (block μ H) v) = dot μ (act μ H u) (act μ H v) := by
  have h : Continuous (fun p : X × X => u p.1 * (H p.2 p.1 * act μ H v p.2)) :=
    (hu.comp continuous_fst).mul ((hc.comp (continuous_snd.prodMk continuous_fst)).mul
      ((act_cont hc hv).comp continuous_snd))
  unfold dot
  simp_rw [factor hc hv, ← integral_const_mul]
  rw [integral_integral_swap (f := fun x z => u x * (H z x * act μ H v z)) (ci h)]
  simp_rw [← mul_assoc, integral_mul_const, mul_comm (u _) (H _ _)]
  rfl

theorem quadratic (hc : Continuous (fun p : X × X => H p.1 p.2)) (hu : Continuous u) :
    dot μ u (act μ (block μ H) u) = weight μ H u := by
  rw [energy hc hu hu]
  simp only [dot,weight,act,sq]

theorem symmetric (hc : Continuous (fun p : X × X => H p.1 p.2))
    (hu : Continuous u) (hv : Continuous v) :
    dot μ u (act μ (block μ H) v) = dot μ v (act μ (block μ H) u) := by
  rw [energy hc hu hv, energy hc hv hu, swap]

omit [SecondCountableTopology X] in
theorem comparison (hc : Continuous (fun p : X × X => K p.1 p.2)) (hp : ∀ x y, 0 < K x y)
    (hw : Density μ w) (hu : Continuous u) :
    let g := fun x => u x ^ 2 / w x
    2 * dot μ u (act μ K u) ≤ dot μ g (act μ K w) + dot μ w (act μ K g) := by
  intro g
  have hg : Continuous g := (hu.pow 2).div hw.cont (fun z => (hw.pos z).ne')
  have hpw (x y) : 2 * (u x * u y) ≤ g x * w y + w x * g y := by
    have hx := hw.pos x
    have hy := hw.pos y
    unfold g
    field_simp
    nlinarith only [sq_nonneg (u x*w y - u y*w x)]
  unfold dot
  erw [← integral_const_mul, ← integral_add (ci (hg.mul (act_cont hc hw.cont)))
    (ci (hw.cont.mul (act_cont hc hg)))]
  apply integral_mono (ci (continuous_const.mul (hu.mul (act_cont hc hu))))
    (ci ((hg.mul (act_cont hc hw.cont)).add (hw.cont.mul (act_cont hc hg))))
  intro x
  change 2 * (u x * act μ K u x) ≤ g x * act μ K w x + w x * act μ K g x
  have c := row_cont hc x
  unfold act
  simp_rw [← integral_const_mul]
  erw [← integral_add (ci (continuous_const.mul (c.mul hw.cont)))
    (ci (continuous_const.mul (c.mul hg)))]
  apply integral_mono (ci (continuous_const.mul (continuous_const.mul (c.mul hu))))
    (ci ((continuous_const.mul (c.mul hw.cont)).add (continuous_const.mul (c.mul hg))))
  intro y
  change 2 * (u x * (K x y * u y)) ≤ g x * (K x y * w y) + w x * (K x y * g y)
  linarith only [mul_le_mul_of_nonneg_left (hpw x y) (hp x y).le]

theorem maximal [Nonempty X] [μ.IsOpenPosMeasure]
    (hc : Continuous (fun p : X × X => H p.1 p.2)) (hp : ∀ x y, 0 < H x y)
    (hw : Density μ w) (e : act μ (block μ H) w = l • w) (hu : Continuous u) :
    weight μ H u ≤ l * dot μ u u := by
  let g := fun x => u x ^ 2 / w x
  have hg : Continuous g := (hu.pow 2).div hw.cont (fun z => (hw.pos z).ne')
  have hi := comparison (block_cont (μ := μ) hc) (block_pos (μ := μ) hc hp) hw hu
  change 2 * dot μ u (act μ (block μ H) u) ≤ dot μ g (act μ (block μ H) w) + dot μ w (act μ (block μ H) g) at hi
  have he : dot μ g w = dot μ u u := by
    apply integral_congr_ae
    refine Eventually.of_forall fun x => ?_
    exact (div_mul_cancel₀ _ (hw.pos x).ne').trans (sq _)
  rw [symmetric hc hw.cont hg, e, homogeneous, he, quadratic hc hu] at hi
  linarith only [hi]

end YMMassGap.RigidityStep
