module

public import MassGap.ContinuumTarget.Foundations
public import MassGap.Torus.Gauge
public import MassGap.Torus.Ladder
public import MassGap.Final.Boxes

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open MeasureTheory Set Real Topology Filter Metric
open scoped Matrix.Norms.L2Operator
open Gromov.Quantum.ThermalScale YMMassGap.RigidityStep YMMassGap.Torus
open YMMassGap.ContinuumTarget

namespace YMMassGap.MasterAssembly.SU2Faithful

attribute [local instance] ContinuumTarget.Gauge.group ContinuumTarget.Gauge.top
  ContinuumTarget.Gauge.hausdorff ContinuumTarget.Gauge.compact ContinuumTarget.Gauge.connected
  ContinuumTarget.Gauge.charts ContinuumTarget.Gauge.lie Torus.gauge_second Torus.gauge_group
  Final.borelGauge Final.borelSpace

def su2Fund : Torus.Action su2Gauge.G where
  E q := 1 - (q : SU2Quat).val.1.re
  cont := by
    have hre : Continuous (fun w : Quaternion ℝ => w.re) := by
      have hlin : (fun w : Quaternion ℝ => w.re) = fun w => inner ℝ (1 : Quaternion ℝ) w := by
        funext w
        simp [Quaternion.inner_def]
      rw [hlin]
      exact continuous_const.inner continuous_id
    exact continuous_const.sub (hre.comp (continuous_subtypeVal.comp SU2Quat.toSphere.continuous))
  cyc a b := by
    let a' : SU2Quat := a
    let b' : SU2Quat := b
    change 1 - (a'.val.1 * b'.val.1).re = 1 - (b'.val.1 * a'.val.1).re
    simp
    ring
  inv a := by
    let a' : SU2Quat := a
    change 1 - (star a'.val.1).re = 1 - a'.val.1.re
    simp
  one := by
    change 1 - (1 : Quaternion ℝ).re = 0
    simp

theorem su2Quat_normSq (q : su2Gauge.G) :
    let q' : SU2Quat := q
    q'.val.1.re ^ 2 + q'.val.1.imI ^ 2 + q'.val.1.imJ ^ 2 + q'.val.1.imK ^ 2 = 1 := by
  let q' : SU2Quat := q
  have hsq : Quaternion.normSq q'.val.1 = 1 := by
    rw [Quaternion.normSq_eq_norm_mul_self, SU2Quat.norm_val q', mul_one]
  rw [Quaternion.normSq_def'] at hsq
  linarith

theorem adj_su2Gauge_trace (q : su2Gauge.G) :
    (Torus.Lie.adj su2Gauge q).trace = 4 * (q : SU2Quat).val.1.re ^ 2 - 1 := by
  have hnsq := su2Quat_normSq q
  dsimp only at hnsq
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, Torus.Lie.adj_apply]
  change ∑ i : Fin 3, SU2Quat.ad q (Pi.single i 1) i = _
  rw [Fin.sum_univ_three]
  simp [SU2Quat.ad, SU2Quat.unimagCLM, SU2Quat.imagCLM]
  linear_combination -hnsq

theorem su2Fund_below (q : su2Gauge.G) :
    (1 / 16 : ℝ) * (Torus.Lie.size su2Gauge q) ^ 2 ≤ su2Fund.E q := by
  let q' : SU2Quat := q
  have hnsq := su2Quat_normSq q
  dsimp only at hnsq
  have hre_sq : q'.val.1.re ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg q'.val.1.imI, sq_nonneg q'.val.1.imJ, sq_nonneg q'.val.1.imK]
  have hre_le : q'.val.1.re ≤ 1 := by nlinarith
  have hre_ge : -1 ≤ q'.val.1.re := by nlinarith
  have hf := Matrix.l2_opNorm_le_frobenius_norm (Torus.Lie.adj su2Gauge q - 1)
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow] at hf
  have hn : Torus.Lie.size su2Gauge q ≤
      Real.sqrt (∑ i, ∑ j, (Torus.Lie.adj su2Gauge q - 1) i j ^ 2) := by
    refine hf.trans_eq (congrArg _ ?_)
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  have hq := pow_le_pow_left₀ (norm_nonneg (Torus.Lie.adj su2Gauge q - 1)) hn 2
  have hnn : 0 ≤ ∑ i, ∑ j, (Torus.Lie.adj su2Gauge q - 1) i j ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [Real.sq_sqrt hnn, Torus.Lie.trace_sq su2Gauge q, adj_su2Gauge_trace q] at hq
  change (Torus.Lie.size su2Gauge q) ^ 2 ≤ 2 * ((3 : ℕ) - (4 * q'.val.1.re ^ 2 - 1)) at hq
  change (1 / 16 : ℝ) * (Torus.Lie.size su2Gauge q) ^ 2 ≤ 1 - q'.val.1.re
  push_cast at hq
  nlinarith

theorem norm_imagCLM_le (v : Gromov.Physics.Vec su2Gauge.d) :
    ‖SU2Quat.imagCLM v‖ ≤ ‖v‖ := by
  let v' : Gromov.Physics.Vec 3 := v
  have hcoord : ∀ i : Fin 3, |v' i| ≤ ‖v'‖ := fun i => norm_le_pi_norm v' i
  have hsq : ∀ i : Fin 3, (v' i) ^ 2 ≤ ‖v'‖ ^ 2 := fun i => by
    rw [← sq_abs (v' i)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hcoord i) 2
  have hnsq : Quaternion.normSq (SU2Quat.imagCLM v') =
      (v' 0) ^ 2 / 4 + (v' 1) ^ 2 / 4 + (v' 2) ^ 2 / 4 := by
    rw [Quaternion.normSq_def']
    simp [SU2Quat.imagCLM]
    ring
  have hle_sq : ‖SU2Quat.imagCLM v'‖ ^ 2 ≤ ‖v'‖ ^ 2 := by
    have hmul : ‖SU2Quat.imagCLM v'‖ ^ 2 = Quaternion.normSq (SU2Quat.imagCLM v') := by
      rw [sq, Quaternion.normSq_eq_norm_mul_self]
    rw [hmul, hnsq]
    nlinarith [hsq 0, hsq 1, hsq 2, sq_nonneg ‖v'‖]
  change ‖SU2Quat.imagCLM v'‖ ≤ ‖v'‖
  nlinarith [norm_nonneg (SU2Quat.imagCLM v'), norm_nonneg v']

theorem su2Fund_eq_half_norm_sub_one_sq (q : su2Gauge.G) :
    su2Fund.E q = (1 / 2 : ℝ) * ‖(q : SU2Quat).val.1 - 1‖ ^ 2 := by
  let q' : SU2Quat := q
  have hnsq := su2Quat_normSq q
  dsimp only at hnsq
  have hsq : ‖q'.val.1 - 1‖ ^ 2 = Quaternion.normSq (q'.val.1 - 1) := by
    rw [sq, Quaternion.normSq_eq_norm_mul_self]
  change 1 - q'.val.1.re = (1 / 2 : ℝ) * ‖q'.val.1 - 1‖ ^ 2
  rw [hsq, Quaternion.normSq_def']
  simp
  linarith

theorem su2Fund_above (v : Gromov.Physics.Vec su2Gauge.d) :
    su2Fund.E (su2Gauge.Exp v) ≤ (1 / 2 : ℝ) * ‖v‖ ^ 2 := by
  rw [su2Fund_eq_half_norm_sub_one_sq (su2Gauge.Exp v)]
  let v' : Gromov.Physics.Vec 3 := v
  let x : Quaternion ℝ := SU2Quat.imagCLM v'
  let f : ℝ → Quaternion ℝ := fun t => NormedSpace.exp (t • x)
  have hderiv : ∀ t : ℝ, HasDerivAt f (f t * x) t := fun t => by
    simpa [f] using hasDerivAt_exp_smul_const x t
  have hnorm_ft : ∀ t : ℝ, ‖f t‖ = 1 := fun t => by
    have heq : t • x = SU2Quat.imagCLM (t • v') := by
      simp [x, map_smul]
    have hq := SU2Quat.norm_val (SU2Quat.exp (t • v'))
    simpa [f, heq, SU2Quat.exp_val] using hq
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := f) (f' := fun t => f t * x) (s := Icc (0 : ℝ) 1) (C := ‖x‖)
    (fun t _ => (hderiv t).hasDerivWithinAt)
    (fun t _ => by
      rw [norm_mul, hnorm_ft t, one_mul])
    (convex_Icc 0 1) (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  have hf1 : f 1 = ((su2Gauge.Exp v : su2Gauge.G) : SU2Quat).val.1 := by
    change NormedSpace.exp ((1 : ℝ) • SU2Quat.imagCLM v') = (SU2Quat.exp v').val.1
    rw [one_smul, SU2Quat.exp_val]
  have hf0 : f 0 = 1 := by
    simp [f, NormedSpace.exp_zero]
  rw [hf1, hf0, sub_zero, Real.norm_of_nonneg zero_le_one, mul_one] at hmvt
  have hle : ‖((su2Gauge.Exp v : su2Gauge.G) : SU2Quat).val.1 - 1‖ ≤ ‖v‖ :=
    hmvt.trans (norm_imagCLM_le v)
  have hsq : ‖((su2Gauge.Exp v : su2Gauge.G) : SU2Quat).val.1 - 1‖ ^ 2 ≤ ‖v‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hle 2
  linarith

theorem su2Fund_sized : Nonempty (Torus.Sized su2Fund (Torus.haar su2Gauge.G)) :=
  Torus.Lie.sized su2Fund (fun _ => rfl) (α := 1 / 16) (β := 1 / 2) (b := 1)
    (by norm_num) su2Fund_below (by norm_num) one_pos (fun v _ => su2Fund_above v)

def su2Mixed (c : ℝ) : Torus.Action su2Gauge.G :=
  su2Fund.along (Torus.Lie.adjoint su2Gauge) c

theorem su2Mixed_sized {c : ℝ} (hc : 0 ≤ c) :
    Nonempty (Torus.Sized (su2Mixed c) (Torus.haar su2Gauge.G)) := by
  have hbelow : ∀ q : su2Gauge.G, (1 / 16 : ℝ) * (Torus.Lie.size su2Gauge q) ^ 2 ≤ (su2Mixed c).E q := by
    intro q
    let q' : SU2Quat := q
    change (1 / 16 : ℝ) * (Torus.Lie.size su2Gauge q) ^ 2 ≤
      su2Fund.E q + c * (Torus.Lie.adjoint su2Gauge).E q
    have hnsq := su2Quat_normSq q
    dsimp only at hnsq
    have hre_sq : q'.val.1.re ^ 2 ≤ 1 := by
      nlinarith [sq_nonneg q'.val.1.imI, sq_nonneg q'.val.1.imJ, sq_nonneg q'.val.1.imK]
    have hadj_nn : 0 ≤ (Torus.Lie.adjoint su2Gauge).E q := by
      change 0 ≤ (3 : ℕ) - (Torus.Lie.adj su2Gauge q).trace
      rw [adj_su2Gauge_trace q]
      push_cast
      nlinarith
    have hf := su2Fund_below q
    nlinarith
  have habove : ∀ v : Gromov.Physics.Vec su2Gauge.d,
      ‖v‖ < 1 → (su2Mixed c).E (su2Gauge.Exp v) ≤ (1 / 2 + 4 * c) * ‖v‖ ^ 2 := by
    intro v _
    let q : su2Gauge.G := su2Gauge.Exp v
    let q' : SU2Quat := q
    change su2Fund.E q + c * (Torus.Lie.adjoint su2Gauge).E q ≤ _
    have hre_eq : (Torus.Lie.adjoint su2Gauge).E q = 4 * (1 - q'.val.1.re ^ 2) := by
      change (3 : ℕ) - (Torus.Lie.adj su2Gauge q).trace = _
      rw [adj_su2Gauge_trace q]
      push_cast
      ring
    have hnsq := su2Quat_normSq q
    dsimp only at hnsq
    have hre_sq : q'.val.1.re ^ 2 ≤ 1 := by
      nlinarith [sq_nonneg q'.val.1.imI, sq_nonneg q'.val.1.imJ, sq_nonneg q'.val.1.imK]
    have hre_ge : -1 ≤ q'.val.1.re := by nlinarith
    have hre_le : q'.val.1.re ≤ 1 := by nlinarith
    have hadj_le : (Torus.Lie.adjoint su2Gauge).E q ≤ 8 * su2Fund.E q := by
      rw [hre_eq]
      change 4 * (1 - q'.val.1.re ^ 2) ≤ 8 * (1 - q'.val.1.re)
      nlinarith
    have hf := su2Fund_above v
    nlinarith
  exact Torus.Lie.sized (su2Mixed c) (fun _ => by change 0 + c * 0 = 0; ring)
    (α := 1 / 16) (β := 1 / 2 + 4 * c) (b := 1)
    (by norm_num) hbelow (by positivity) one_pos habove

def su2ToQuat (g : SU2) : su2Gauge.G :=
  (⟨⟨⟨g.1 0, g.1 1, g.1 2, g.1 3⟩, by
    rw [Metric.mem_sphere, dist_zero_right]
    have hnsq : Quaternion.normSq (⟨g.1 0, g.1 1, g.1 2, g.1 3⟩ : Quaternion ℝ) = 1 := by
      rw [Quaternion.normSq_def']
      have hg := g.2
      simp only []
      linarith
    have hmul : ‖(⟨g.1 0, g.1 1, g.1 2, g.1 3⟩ : Quaternion ℝ)‖ *
        ‖(⟨g.1 0, g.1 1, g.1 2, g.1 3⟩ : Quaternion ℝ)‖ = 1 := by
      rw [← Quaternion.normSq_eq_norm_mul_self, hnsq]
    nlinarith [norm_nonneg (⟨g.1 0, g.1 1, g.1 2, g.1 3⟩ : Quaternion ℝ)]⟩⟩ : SU2Quat)

def quatToSu2 (q : su2Gauge.G) : SU2 :=
  ⟨fun i => match i with
    | 0 => (q : SU2Quat).val.1.re
    | 1 => (q : SU2Quat).val.1.imI
    | 2 => (q : SU2Quat).val.1.imJ
    | 3 => (q : SU2Quat).val.1.imK, su2Quat_normSq q⟩

theorem quatToSu2_su2ToQuat (g : SU2) : quatToSu2 (su2ToQuat g) = g := by
  apply Subtype.ext; funext i
  fin_cases i <;> rfl

theorem su2ToQuat_quatToSu2 (q : su2Gauge.G) : su2ToQuat (quatToSu2 q) = q := by
  apply SU2Quat.ext
  ext <;> rfl

theorem su2ToQuat_mul (a b : SU2) : su2ToQuat (a * b) = su2ToQuat a * su2ToQuat b := by
  have hmul : ∀ i : Fin 4, (a * b).1 i = SU2.qmul a.1 b.1 i := fun _ => rfl
  let pa : SU2Quat := su2ToQuat a
  let pb : SU2Quat := su2ToQuat b
  let pab : SU2Quat := su2ToQuat (a * b)
  change pab = pa * pb
  apply SU2Quat.ext
  rw [SU2Quat.mul_val]
  ext <;> simp [pab, pa, pb, su2ToQuat, hmul, SU2.qmul] <;> ring

theorem su2ToQuat_one : su2ToQuat 1 = 1 := by
  have h1 : ∀ i : Fin 4, (1 : SU2).1 i = SU2.qone i := fun _ => rfl
  let p1 : SU2Quat := su2ToQuat 1
  change p1 = (1 : SU2Quat)
  apply SU2Quat.ext
  rw [SU2Quat.one_val]
  ext <;> simp [p1, su2ToQuat, h1, SU2.qone]

theorem su2ToQuat_inv (a : SU2) : su2ToQuat a⁻¹ = (su2ToQuat a)⁻¹ := by
  have hinv : ∀ i : Fin 4, a⁻¹.1 i = SU2.qconj a.1 i := fun _ => rfl
  let pa : SU2Quat := su2ToQuat a
  let pinv : SU2Quat := su2ToQuat a⁻¹
  change pinv = pa⁻¹
  apply SU2Quat.ext
  rw [SU2Quat.inv_val]
  ext <;> simp [pinv, pa, su2ToQuat, hinv, SU2.qconj]

theorem continuous_su2ToQuat : Continuous su2ToQuat := by
  have hmk : Continuous (fun g : SU2 => (⟨g.1 0, g.1 1, g.1 2, g.1 3⟩ : Quaternion ℝ)) := by
    have hcomp : (fun g : SU2 => (⟨g.1 0, g.1 1, g.1 2, g.1 3⟩ : Quaternion ℝ)) =
        fun g => (g.1 0 : ℝ) • (1 : Quaternion ℝ) +
          (g.1 1 : ℝ) • ⟨0, 1, 0, 0⟩ +
          (g.1 2 : ℝ) • ⟨0, 0, 1, 0⟩ +
          (g.1 3 : ℝ) • ⟨0, 0, 0, 1⟩ := by
      funext g; ext <;> simp
    rw [hcomp]
    exact ((((continuous_su2_coord 0).smul continuous_const).add
      ((continuous_su2_coord 1).smul continuous_const)).add
      ((continuous_su2_coord 2).smul continuous_const)).add
      ((continuous_su2_coord 3).smul continuous_const)
  exact SU2Quat.toSphere.symm.continuous.comp (hmk.subtype_mk _)

theorem continuous_quatToSu2 : Continuous quatToSu2 := by
  have hcoord : ∀ (e : Quaternion ℝ), Continuous (fun q : su2Gauge.G => inner ℝ e (q : SU2Quat).val.1) :=
    fun e => continuous_const.inner (continuous_subtypeVal.comp SU2Quat.toSphere.continuous)
  refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
  fin_cases i
  · convert hcoord 1 using 1
    funext q; simp [Quaternion.inner_def]
  · convert hcoord ⟨0, 1, 0, 0⟩ using 1
    funext q; simp [Quaternion.inner_def]
  · convert hcoord ⟨0, 0, 1, 0⟩ using 1
    funext q; simp [Quaternion.inner_def]
  · convert hcoord ⟨0, 0, 0, 1⟩ using 1
    funext q; simp [Quaternion.inner_def]

def su2HomeomorphQuat : SU2 ≃ₜ su2Gauge.G where
  toFun := su2ToQuat
  invFun := quatToSu2
  left_inv := quatToSu2_su2ToQuat
  right_inv := su2ToQuat_quatToSu2
  continuous_toFun := continuous_su2ToQuat
  continuous_invFun := continuous_quatToSu2

theorem measurePreserving_su2ToQuat :
    MeasurePreserving su2ToQuat su2Haar (Torus.haar su2Gauge.G) := by
  have hm : Measurable su2ToQuat := continuous_su2ToQuat.measurable
  refine ⟨hm, ?_⟩
  let ν' : Measure su2Gauge.G := Measure.map su2ToQuat su2Haar
  have hprob : IsProbabilityMeasure ν' :=
    ⟨by rw [Measure.map_apply hm MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hleft : Measure.IsMulLeftInvariant ν' := by
    constructor
    intro a
    dsimp only [ν']
    rw [Measure.map_map (measurable_const_mul a) hm]
    have hcomp : (fun x : su2Gauge.G => a * x) ∘ su2ToQuat =
        su2ToQuat ∘ (fun g : SU2 => quatToSu2 a * g) := by
      funext g
      simp only [Function.comp_apply]
      rw [su2ToQuat_mul, su2ToQuat_quatToSu2]
    rw [hcomp, ← Measure.map_map hm (measurable_const_mul (quatToSu2 a)),
      map_mul_left_eq_self su2Haar (quatToSu2 a)]
  exact (Torus.haar_unique su2Gauge.G ν').symm

theorem su2Fund_comp_su2ToQuat (g : SU2) :
    su2Fund.E (su2ToQuat g) = (Torus.su2 1).E g := by
  change 1 - g.1 0 = 1 * (1 - SU2.normTrace g)
  unfold SU2.normTrace
  ring

def sizedComap {G G' : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G'] [CompactSpace G']
    [SecondCountableTopology G'] [MeasurableSpace G'] [BorelSpace G']
    {ν : Measure G} {ν' : Measure G'} {A : Torus.Action G} {A' : Torus.Action G'}
    (H : Torus.Sized A' ν') (φ : G ≃ₜ G')
    (hmul : ∀ a b, φ (a * b) = φ a * φ b)
    (hone : φ 1 = 1)
    (hinv : ∀ a, φ a⁻¹ = (φ a)⁻¹)
    (hmp : MeasurePreserving φ ν ν')
    (hE : ∀ g, A.E g = A'.E (φ g))
    (hlink : ∀ g, A.link g = 0) :
    Torus.Sized A ν where
  plain := hlink
  δ := fun g => H.δ (φ g)
  cont := H.cont.comp φ.continuous
  nonneg := fun g => H.nonneg (φ g)
  mul := fun g h => by rw [hmul]; exact H.mul (φ g) (φ h)
  inv := fun g => by rw [hinv]; exact H.inv (φ g)
  conj := fun g h => by rw [hmul, hmul, hinv]; exact H.conj (φ g) (φ h)
  one := by rw [hone]; exact H.one
  N := fun r => φ ⁻¹' (H.N r)
  closed := fun r => (H.closed r).preimage φ.continuous
  mem := fun r hr => by show φ 1 ∈ H.N r; rw [hone]; exact H.mem r hr
  near := fun r g hg => H.near r (φ g) hg
  d := H.d
  hd := H.hd
  c := H.c
  hc := H.hc
  C := H.C
  hC := H.hC
  r₀ := H.r₀
  h₀ := H.h₀
  h₁ := H.h₁
  lower := fun r hr0 hr1 => by
    have hmeas : MeasurableSet (H.N r) := (H.closed r).measurableSet
    have heq : ν.real (φ ⁻¹' H.N r) = ν'.real (H.N r) := by
      simp only [Measure.real, hmp.measure_preimage hmeas.nullMeasurableSet]
    rw [heq]
    exact H.lower r hr0 hr1
  upper := fun r hr => by
    have hset : {x : G | H.δ (φ x) ≤ r} = φ ⁻¹' {y : G' | H.δ y ≤ r} := rfl
    have hmeas : MeasurableSet {y : G' | H.δ y ≤ r} :=
      (isClosed_le H.cont continuous_const).measurableSet
    have heq : ν.real {x : G | H.δ (φ x) ≤ r} = ν'.real {y : G' | H.δ y ≤ r} := by
      rw [hset]
      simp only [Measure.real, hmp.measure_preimage hmeas.nullMeasurableSet]
    rw [heq]
    exact H.upper r hr
  α := H.α
  hα := H.hα
  below := fun g => by rw [hE]; exact H.below (φ g)
  β := H.β
  hβ := H.hβ
  square := fun ρ hρ0 hρ1 a ha b hb v₁ hv₁ v₂ hv₂ v₃ hv₃ v₄ hv₄ => by
    rw [hE]
    have ha' : φ a ∈ insert 1 (H.N ρ) := by
      rcases ha with rfl | ha
      · rw [hone]; exact Or.inl rfl
      · exact Or.inr ha
    have hb' : φ b ∈ insert 1 (H.N ρ) := by
      rcases hb with rfl | hb
      · rw [hone]; exact Or.inl rfl
      · exact Or.inr hb
    have hword : φ (a * v₁ * (b * v₂) * (a * v₃)⁻¹ * (b * v₄)⁻¹) =
        φ a * φ v₁ * (φ b * φ v₂) * (φ a * φ v₃)⁻¹ * (φ b * φ v₄)⁻¹ := by
      simp only [hmul, hinv]
    rw [hword]
    exact H.square ρ hρ0 hρ1 (φ a) ha' (φ b) hb' (φ v₁) hv₁ (φ v₂) hv₂ (φ v₃) hv₃ (φ v₄) hv₄

theorem su2_sized : Nonempty (Torus.Sized (Torus.su2 1) su2Haar) := by
  obtain ⟨H⟩ := su2Fund_sized
  exact ⟨sizedComap H su2HomeomorphQuat su2ToQuat_mul su2ToQuat_one su2ToQuat_inv
    measurePreserving_su2ToQuat (fun g => (su2Fund_comp_su2ToQuat g).symm) (fun _ => rfl)⟩

theorem su2_calibration : Nonempty (Torus.Calibration (Torus.su2 1) su2Haar) := by
  obtain ⟨H⟩ := su2_sized
  exact H.calibration

theorem measurePreserving_pi_su2ToQuat {I : Type} [Fintype I] :
    MeasurePreserving (fun (U : I → SU2) (l : I) => su2ToQuat (U l))
      (Torus.links su2Haar I) (Torus.links (Torus.haar su2Gauge.G) I) := by
  have hmeas : Measurable (fun (U : I → SU2) (l : I) => su2ToQuat (U l)) :=
    measurable_pi_iff.mpr fun l => continuous_su2ToQuat.measurable.comp (measurable_pi_apply l)
  refine ⟨hmeas, ?_⟩
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  have hpre : (fun (U : I → SU2) (l : I) => su2ToQuat (U l)) ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun l => su2ToQuat ⁻¹' s l) := by
    ext U; simp [Set.mem_pi]
  rw [hpre, Torus.links, Measure.pi_pi]
  refine Finset.prod_congr rfl fun l _ => ?_
  exact measurePreserving_su2ToQuat.measure_preimage (hs l).nullMeasurableSet

theorem su2Fund_torus_eq (b : ℝ) (a c d t : ℕ) :
    Torus.torus (su2Fund.at b) (Torus.haar su2Gauge.G) a c d t =
      Torus.torus ((Torus.su2 1).at b) su2Haar a c d t := by
  unfold Torus.torus Torus.part
  have hmp := measurePreserving_pi_su2ToQuat (I := Torus.Sites a c d t × Fin 4)
  have hcont : Continuous (fun U : Torus.Sites a c d t × Fin 4 → su2Gauge.G =>
      Real.exp (-(Torus.energy (su2Fund.at b) (Torus.shift a c d t) U))) :=
    (Torus.energy_cont (su2Fund.at b) _).neg.rexp
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hcont.aestronglyMeasurable]
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  dsimp only
  congr 2
  unfold Torus.energy
  have hlink1 : (∑ p, ∑ i, (su2Fund.at b).link (su2ToQuat (U (p, i)))) = 0 :=
    Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by change 0 + b * 0 = 0; ring
  have hlink2 : (∑ p, ∑ i, ((Torus.su2 1).at b).link (U (p, i))) = 0 :=
    Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by change 0 + b * 0 = 0; ring
  rw [hlink1, hlink2, add_zero, add_zero]
  congr 1
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => ?_
  have hhol : Torus.hol (Torus.shift a c d t) (fun l => su2ToQuat (U l)) p i j =
      su2ToQuat (Torus.hol (Torus.shift a c d t) U p i j) := by
    unfold Torus.hol
    simp only [su2ToQuat_mul, su2ToQuat_inv]
  rw [hhol]
  change 0 + b * su2Fund.E (su2ToQuat _) = 0 + b * (Torus.su2 1).E _
  rw [su2Fund_comp_su2ToQuat]

theorem su2Fund_table_eq (b : ℝ) :
    Torus.table (su2Fund.at b) (Torus.haar su2Gauge.G) = Torus.table ((Torus.su2 1).at b) su2Haar := by
  funext a c d t
  unfold Torus.table
  rw [su2Fund_torus_eq]

theorem su2Fund_reading_eq_wilson (k : ℕ) (b : ℝ) :
    Torus.reading su2Fund (Torus.haar su2Gauge.G) k b =
      ThermalBridge.Wilson.P (2 * Torus.rung k) b := by
  have heq : Torus.reading su2Fund (Torus.haar su2Gauge.G) k b =
      Torus.reading (Torus.su2 1) su2Haar k b := by
    unfold Torus.reading
    rw [su2Fund_table_eq]
  exact heq.trans (Torus.su2_reading k b)

private theorem su2_rung_passes_of_corridor {B : ℝ} {ρ : ℕ → ℝ}
    (hρ : ∀ k, 0 < ρ k) (hdiv : ¬ Summable fun k => 1 / ρ k)
    (hcor : ∀ k (z : ℝ), z ∈ Icc 0 B →
      1 / 2000 ≤ ThermalBridge.Wilson.P (2 * Torus.rung k) z →
      ThermalBridge.Wilson.P (2 * Torus.rung k) z ≤ 3 / 2000 →
      ThermalBridge.Wilson.response (2 * Torus.rung k) z ≤ ρ k)
    {b : ℝ} (hb : b ∈ Icc 0 B) :
    ∃ k, Torus.reading su2Fund (Torus.haar su2Gauge.G) k b ≤ 3 / 2000 := by

  have hnext : ∀ k (x : ℝ), Torus.reading su2Fund (Torus.haar su2Gauge.G) k x ≤ 3 / 2000 →
      Torus.reading su2Fund (Torus.haar su2Gauge.G) (k + 1) x ≤ 1 / 2000 :=
    fun k x hx => Torus.reading_next su2Fund hx
  have hlow : ∀ k, Torus.reading su2Fund (Torus.haar su2Gauge.G) k 0 ≤ 1 / 2000 := fun k => by
    rw [su2Fund_reading_eq_wilson, ThermalBridge.Wilson.zero]
    norm_num
  have hcont : ∀ k, Continuous (Torus.reading su2Fund (Torus.haar su2Gauge.G) k) := fun k => by
    have heq : Torus.reading su2Fund (Torus.haar su2Gauge.G) k =
        ThermalBridge.Wilson.P (2 * Torus.rung k) :=
      funext (su2Fund_reading_eq_wilson k)
    rw [heq]
    exact continuous_iff_continuousAt.mpr fun x => (ThermalBridge.Wilson.P_deriv _ x).continuousAt

  have hfirst_cross : ∀ k (x : ℝ), 0 ≤ x →
      3 / 2000 ≤ Torus.reading su2Fund (Torus.haar su2Gauge.G) k x →
      ∃ c ∈ Icc 0 x, Torus.reading su2Fund (Torus.haar su2Gauge.G) k c = 3 / 2000 ∧
        ∀ t ∈ Icc 0 c, Torus.reading su2Fund (Torus.haar su2Gauge.G) k t ≤ 3 / 2000 := by
    intro k x hx hbig
    let S := {t ∈ Icc 0 x | 3 / 2000 ≤ Torus.reading su2Fund (Torus.haar su2Gauge.G) k t}
    have hS_ne : S.Nonempty := ⟨x, ⟨hx, le_rfl⟩, hbig⟩
    have hS_bdd : BddBelow S := ⟨0, fun t ht => ht.1.1⟩
    have hS_cl : IsClosed S := isClosed_Icc.inter (isClosed_le continuous_const (hcont k))
    let c := sInf S
    have hc_mem : c ∈ S := hS_cl.csInf_mem hS_ne hS_bdd
    have hlt_c : ∀ t ∈ Icc 0 c, t < c →
        Torus.reading su2Fund (Torus.haar su2Gauge.G) k t < 3 / 2000 := by
      intro t ht htc
      by_contra! hge
      have htS : t ∈ S := ⟨⟨ht.1, ht.2.trans hc_mem.1.2⟩, hge⟩
      linarith [csInf_le hS_bdd htS]
    have hc_eq : Torus.reading su2Fund (Torus.haar su2Gauge.G) k c = 3 / 2000 := by
      refine le_antisymm ?_ hc_mem.2
      by_cases hc0 : c = 0
      · rw [hc0]; exact (hlow k).trans (by norm_num)
      · have hc_pos : 0 < c := lt_of_le_of_ne hc_mem.1.1 (Ne.symm hc0)
        have hseq : Tendsto (fun n : ℕ => c - c / (n + 2 : ℝ)) atTop (𝓝 c) := by
          have h0 : Tendsto (fun n : ℕ => c / ((n : ℝ) + 2)) atTop (𝓝 0) := by
            convert (tendsto_const_div_atTop_nhds_zero_nat c).comp (tendsto_add_atTop_nat 2) using 1
            funext n; simp [Nat.cast_add]
          simpa using tendsto_const_nhds.sub h0
        have hval : Tendsto (fun n : ℕ => Torus.reading su2Fund (Torus.haar su2Gauge.G) k
            (c - c / (n + 2 : ℝ))) atTop (𝓝 (Torus.reading su2Fund (Torus.haar su2Gauge.G) k c)) :=
          (hcont k).continuousAt.tendsto.comp hseq
        refine le_of_tendsto hval (Eventually.of_forall fun n => ?_)
        have hn2 : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        have hdiv_pos : 0 < c / ((n : ℝ) + 2) := div_pos hc_pos (by linarith)
        have hdiv_le : c / ((n : ℝ) + 2) ≤ c := by
          rw [div_le_iff₀ (by linarith)]
          nlinarith
        exact (hlt_c _ ⟨by linarith, by linarith⟩ (by linarith)).le
    refine ⟨c, hc_mem.1, hc_eq, fun t ht => ?_⟩
    rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · exact hc_eq.le
    · exact (hlt_c t ht hlt).le

  have hstep : ∀ k (x y : ℝ), 0 ≤ x → x ≤ y → y ≤ B →
      Torus.reading su2Fund (Torus.haar su2Gauge.G) k x ≤ 1 / 2000 →
      Torus.reading su2Fund (Torus.haar su2Gauge.G) k y = 3 / 2000 →
      1 / (1000 * ρ k) ≤ y - x := by
    intro k x y hx hxy hy hlo hhi
    let U := {t ∈ Icc x y | Torus.reading su2Fund (Torus.haar su2Gauge.G) k t ≤ 1 / 2000}
    have hU_ne : U.Nonempty := ⟨x, ⟨le_rfl, hxy⟩, hlo⟩
    have hU_bdd : BddAbove U := ⟨y, fun t ht => ht.1.2⟩
    have hU_cl : IsClosed U := isClosed_Icc.inter (isClosed_le (hcont k) continuous_const)
    let a := sSup U
    have ha_mem : a ∈ U := hU_cl.csSup_mem hU_ne hU_bdd
    have ha_lt_y : a < y := by
      refine lt_of_le_of_ne ha_mem.1.2 fun h => ?_
      have h1 := ha_mem.2
      rw [h, hhi] at h1
      norm_num at h1
    have hmid_lo : ∀ t ∈ Icc a y, a < t →
        1 / 2000 ≤ Torus.reading su2Fund (Torus.haar su2Gauge.G) k t := by
      intro t ht hat
      by_contra! hlt
      have htU : t ∈ U := ⟨⟨ha_mem.1.1.trans ht.1, ht.2⟩, hlt.le⟩
      linarith [le_csSup hU_bdd htU]
    have ha_eq : Torus.reading su2Fund (Torus.haar su2Gauge.G) k a = 1 / 2000 := by
      refine le_antisymm ha_mem.2 ?_
      have hseq : Tendsto (fun n : ℕ => a + (y - a) / (n + 2 : ℝ)) atTop (𝓝 a) := by
        have h0 : Tendsto (fun n : ℕ => (y - a) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
          convert (tendsto_const_div_atTop_nhds_zero_nat (y - a)).comp (tendsto_add_atTop_nat 2) using 1
          funext n; simp [Nat.cast_add]
        simpa using tendsto_const_nhds.add h0
      have hval : Tendsto (fun n : ℕ => Torus.reading su2Fund (Torus.haar su2Gauge.G) k
          (a + (y - a) / (n + 2 : ℝ))) atTop (𝓝 (Torus.reading su2Fund (Torus.haar su2Gauge.G) k a)) :=
        (hcont k).continuousAt.tendsto.comp hseq
      refine ge_of_tendsto hval (Eventually.of_forall fun n => ?_)
      have hpos : 0 < (y - a) / ((n : ℝ) + 2) := div_pos (sub_pos.mpr ha_lt_y) (by positivity)
      have hle : (y - a) / ((n : ℝ) + 2) ≤ y - a := by
        rw [div_le_iff₀ (by positivity)]
        have hn2 : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        nlinarith [sub_pos.mpr ha_lt_y]
      exact hmid_lo _ ⟨by linarith, by linarith⟩ (by linarith)

    let V := {t ∈ Icc a y | 3 / 2000 ≤ Torus.reading su2Fund (Torus.haar su2Gauge.G) k t}
    have hV_ne : V.Nonempty := ⟨y, ⟨ha_lt_y.le, le_rfl⟩, hhi.ge⟩
    have hV_bdd : BddBelow V := ⟨a, fun t ht => ht.1.1⟩
    have hV_cl : IsClosed V := isClosed_Icc.inter (isClosed_le continuous_const (hcont k))
    let d := sInf V
    have hd_mem : d ∈ V := hV_cl.csInf_mem hV_ne hV_bdd
    have ha_lt_d : a < d := by
      refine lt_of_le_of_ne hd_mem.1.1 fun h => ?_
      have h1 := hd_mem.2
      rw [← h, ha_eq] at h1
      norm_num at h1
    have hmid_hi : ∀ t ∈ Icc a d, t < d →
        Torus.reading su2Fund (Torus.haar su2Gauge.G) k t ≤ 3 / 2000 := by
      intro t ht htd
      by_contra! hgt
      have htV : t ∈ V := ⟨⟨ht.1, ht.2.trans hd_mem.1.2⟩, hgt.le⟩
      linarith [csInf_le hV_bdd htV]
    have hd_eq : Torus.reading su2Fund (Torus.haar su2Gauge.G) k d = 3 / 2000 := by
      refine le_antisymm ?_ hd_mem.2
      have hseq : Tendsto (fun n : ℕ => d - (d - a) / (n + 2 : ℝ)) atTop (𝓝 d) := by
        have h0 : Tendsto (fun n : ℕ => (d - a) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
          convert (tendsto_const_div_atTop_nhds_zero_nat (d - a)).comp (tendsto_add_atTop_nat 2) using 1
          funext n; simp [Nat.cast_add]
        simpa using tendsto_const_nhds.sub h0
      have hval : Tendsto (fun n : ℕ => Torus.reading su2Fund (Torus.haar su2Gauge.G) k
          (d - (d - a) / (n + 2 : ℝ))) atTop (𝓝 (Torus.reading su2Fund (Torus.haar su2Gauge.G) k d)) :=
        (hcont k).continuousAt.tendsto.comp hseq
      refine le_of_tendsto hval (Eventually.of_forall fun n => ?_)
      have hpos : 0 < (d - a) / ((n : ℝ) + 2) := div_pos (sub_pos.mpr ha_lt_d) (by positivity)
      have hle : (d - a) / ((n : ℝ) + 2) ≤ d - a := by
        rw [div_le_iff₀ (by positivity)]
        have hn2 : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        nlinarith [sub_pos.mpr ha_lt_d]
      exact hmid_hi _ ⟨by linarith, by linarith⟩ (by linarith)

    have hmvt : Torus.reading su2Fund (Torus.haar su2Gauge.G) k d -
        Torus.reading su2Fund (Torus.haar su2Gauge.G) k a ≤ ρ k * (d - a) := by
      rw [su2Fund_reading_eq_wilson, su2Fund_reading_eq_wilson]
      refine Convex.image_sub_le_mul_sub_of_deriv_le (convex_Icc a d)
        (fun z _ => (ThermalBridge.Wilson.P_deriv _ z).continuousAt.continuousWithinAt)
        (fun z _ => (ThermalBridge.Wilson.P_deriv _ z).differentiableAt.differentiableWithinAt)
        (fun z hz => ?_) a (left_mem_Icc.mpr ha_lt_d.le) d (right_mem_Icc.mpr ha_lt_d.le) ha_lt_d.le
      rw [interior_Icc] at hz
      rw [(ThermalBridge.Wilson.P_deriv _ z).deriv]
      refine hcor k z ⟨hx.trans (ha_mem.1.1.trans hz.1.le), (hz.2.le.trans hd_mem.1.2).trans hy⟩ ?_ ?_
      · rw [← su2Fund_reading_eq_wilson]
        exact hmid_lo z ⟨hz.1.le, hz.2.le.trans hd_mem.1.2⟩ hz.1
      · rw [← su2Fund_reading_eq_wilson]
        exact hmid_hi z ⟨hz.1.le, hz.2.le⟩ hz.2
    rw [hd_eq, ha_eq] at hmvt
    have h1000 : (1 : ℝ) / 1000 ≤ ρ k * (d - a) := by linarith
    have hdiv_le : 1 / (1000 * ρ k) ≤ d - a := by
      rw [div_le_iff₀ (by positivity [hρ k])]
      linarith
    linarith [ha_mem.1.1, hd_mem.1.2]

  by_contra hno
  push Not at hno
  have hgt : ∀ k, 3 / 2000 < Torus.reading su2Fund (Torus.haar su2Gauge.G) k b := hno
  choose c hc_mem hc_eq hc_low using fun k => hfirst_cross k b hb.1 (hgt k).le
  have hc_le : ∀ k, c k ≤ c (k + 1) := by
    intro k
    by_contra! hlt
    have h1 := hnext k (c (k + 1)) (hc_low k (c (k + 1)) ⟨(hc_mem (k + 1)).1, hlt.le⟩)
    rw [hc_eq (k + 1)] at h1
    norm_num at h1
  have hgap : ∀ k, 1 / (1000 * ρ (k + 1)) ≤ c (k + 1) - c k := fun k =>
    hstep (k + 1) (c k) (c (k + 1)) (hc_mem k).1 (hc_le k) ((hc_mem (k + 1)).2.trans hb.2)
      (hnext k (c k) (hc_eq k).le) (hc_eq (k + 1))
  have hpart : ∀ N : ℕ, ∑ k ∈ Finset.range N, 1 / ρ (k + 1) ≤ 1000 * b := by
    intro N
    have hsum : ∑ k ∈ Finset.range N, 1 / (1000 * ρ (k + 1)) ≤ c N - c 0 := by
      induction N with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ]
        linarith [hgap n]
    have hscale : ∑ k ∈ Finset.range N, 1 / (1000 * ρ (k + 1)) =
        (1 / 1000 : ℝ) * ∑ k ∈ Finset.range N, 1 / ρ (k + 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hscale] at hsum
    have hcb : c N - c 0 ≤ b := by linarith [(hc_mem N).2, (hc_mem 0).1]
    linarith
  apply hdiv
  rw [← summable_nat_add_iff 1]
  exact summable_of_sum_range_le (fun k => (one_div_pos.mpr (hρ (k + 1))).le) hpart

theorem su2Fund_reached_of_lukewarm {C_cor : ℝ → ℝ} (hC : ∀ B, 0 < C_cor B)
    (hcor : ∀ B k (z : ℝ), z ∈ Icc 0 B →
      1 / 2000 ≤ ThermalBridge.Wilson.P (2 * Torus.rung k) z →
      ThermalBridge.Wilson.P (2 * Torus.rung k) z ≤ 3 / 2000 →
      ThermalBridge.Wilson.response (2 * Torus.rung k) z ≤ C_cor B * (k + 1)) :
    ∃ C : Torus.Calibration su2Fund (Torus.haar su2Gauge.G),
      Tendsto C.b atTop atTop ∧
      (∀ c, 0 ≤ c → ∃ k, Torus.reading su2Fund (Torus.haar su2Gauge.G) k c ≤ 3 / 2000) ∧
      ∀ {R : Reference su2Gauge} (Q : Theory R) {ℓ : ℝ} (hℓ : 0 < ℓ) (n : ℕ → ℕ)
        (hn : ∀ k, 3 * Torus.rung k ≤ n k) {s τ : ℝ},
        Torus.Match Q.sector (Final.tests Q) (C.cutoff hℓ n hn) s τ →
        ∃ m : ℝ, Final.AtMass Q m ∧ Real.log (125 / 98) / τ ≤ m := by
  obtain ⟨H⟩ := su2Fund_sized
  obtain ⟨C⟩ := H.calibration
  have hevery : ∀ c, 0 ≤ c → ∃ k, Torus.reading su2Fund (Torus.haar su2Gauge.G) k c ≤ 3 / 2000 := by
    intro c hc
    refine su2_rung_passes_of_corridor (B := c) (ρ := fun k => C_cor c * (k + 1))
      (fun k => mul_pos (hC c) (by positivity)) ?_ (hcor c) ⟨hc, le_rfl⟩
    intro hs
    have hg := hs.mul_left (C_cor c)
    have he : (fun k : ℕ => C_cor c * (1 / (C_cor c * ((k : ℝ) + 1)))) =
        fun k : ℕ => 1 / ((k : ℝ) + 1) := by
      funext k
      have hcx : C_cor c ≠ 0 := (hC c).ne'
      field_simp [hcx]
    rw [he] at hg
    exact Real.not_summable_one_div_natCast
      ((summable_nat_add_iff 1).mp (by exact_mod_cast hg))
  have hall : ∀ x, 0 ≤ x → x ∈ Torus.Passes su2Fund (Torus.haar su2Gauge.G) := by
    intro x hx
    obtain ⟨k, hk⟩ := hevery x hx
    exact ⟨Torus.rung k, Torus.rung_ge k, Torus.reading_test su2Fund hk⟩
  have hdiv : Tendsto C.b atTop atTop := C.limit.mpr hall
  exact ⟨C, hdiv, hevery, fun Q _ _ _ _ _ _ M => Final.from_boxes Q M⟩

end YMMassGap.MasterAssembly.SU2Faithful
