module

public import Gromov.Physics.Transition.ScaleOp

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Transition
open Finset MeasureTheory
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace
open Einstein.Augmented Gromov.Targets Gromov.Nash
open scoped Matrix Topology

open Scaling

def point (w : Q) : Vec 3 := w.1.2 • w.2

structure Joint {ι κ : Type} (P : ℝ → DiffOp3 3 ι κ) (w : Q) : Prop where
  c0 : ∀ a e, ContDiffAt ℝ ∞ (fun z : Q => (P z.1.1).c0 (point z) a e) w
  c1 : ∀ i a e, ContDiffAt ℝ ∞ (fun z : Q => (P z.1.1).c1 i (point z) a e) w
  c2 : ∀ i j a e, ContDiffAt ℝ ∞ (fun z : Q => (P z.1.1).c2 i j (point z) a e) w
  c3 : ∀ i j k a e, ContDiffAt ℝ ∞ (fun z : Q => (P z.1.1).c3 i j k (point z) a e) w

variable {ι κ μ : Type} {w : Q} {δ : ℝ}

theorem Joint.add {P R : ℝ → DiffOp3 3 ι κ} (h : Joint P w) (g : Joint R w) :
    Joint (fun t => (P t).add (R t)) w :=
  ⟨fun a e => (h.c0 a e).add (g.c0 a e),fun i a e => (h.c1 i a e).add (g.c1 i a e),
   fun i j a e => (h.c2 i j a e).add (g.c2 i j a e),
   fun i j k a e => (h.c3 i j k a e).add (g.c3 i j k a e)⟩

def Varies (M : ℝ → Vec 3 → Matrix μ κ ℝ) (w : Q) : Prop :=
  ∀ a b, ContDiffAt ℝ ∞ (fun z : Q => M z.1.1 (point z) a b) w

theorem Joint.left [Fintype κ] {P : ℝ → DiffOp3 3 ι κ} (h : Joint P w)
    (M : ℝ → Vec 3 → Matrix μ κ ℝ) (hm : Varies M w) :
    Joint (fun t => DiffOp3.leftMul (M t) (P t)) w := by
  constructor
  · intro a e
    simp only [DiffOp3.leftMul,Matrix.mul_apply]
    exact ContDiffAt.sum fun c _ => (hm a c).mul (h.c0 c e)
  · intro i a e
    simp only [DiffOp3.leftMul,Matrix.mul_apply]
    exact ContDiffAt.sum fun c _ => (hm a c).mul (h.c1 i c e)
  · intro i j a e
    simp only [DiffOp3.leftMul,Matrix.mul_apply]
    exact ContDiffAt.sum fun c _ => (hm a c).mul (h.c2 i j c e)
  · intro i j k a e
    simp only [DiffOp3.leftMul,Matrix.mul_apply]
    exact ContDiffAt.sum fun c _ => (hm a c).mul (h.c3 i j k c e)

def jets (k : ℕ) (w : Q) := jet k (fun y => (vacMetric3 y,vacK3 w.1.1 y)) (point w)

lemma jets_smooth (k : ℕ) (hw : point w ∈ vacPatch3) :
    ContDiffAt ℝ ∞ (jets k) w := by
  let U := (fun z : ℝ × Vec 3 => z.2) ⁻¹' vacPatch3
  have hu : IsOpen U := vacPatch3_isOpen.preimage continuous_snd
  let f (z : Q) := (z.1.1,point z)
  have he : f w ∈ U := hw
  exact (spatial_smooth k hu ambient_smooth he).comp (f := f) w (by unfold f point; fun_prop)

lemma jet_smooth {k : ℕ} (hw : point w ∈ vacPatch3)
    {f : Tower 3 k (SMat 3 × SMat 3) → ℝ} (hf : ContDiffOn ℝ ∞ f (einsteinMetricJetDomain 3 k))
    {g : Q → ℝ} (he : ∀ z, point z ∈ vacPatch3 → f (jets k z) = g z) :
    ContDiffAt ℝ ∞ g w := by
  have hm : jets k w ∈ einsteinMetricJetDomain 3 k :=
    jet_mem_einsteinMetricJetDomain k (vacMetric3_isMetric.atPt _) (vacK3_contDiffAt_patch _ hw)
  have hc := (hf.contDiffAt ((isOpen_einsteinMetricJetDomain 3 k).mem_nhds hm)).comp
    (f := jets k) w (jets_smooth k hw)
  apply hc.congr_of_eventuallyEq
  have hh : Continuous point := by unfold point; fun_prop
  filter_upwards [hh.continuousAt.eventually (vacPatch3_isOpen.mem_nhds hw)] with z hz
  exact (he z hz).symm

lemma varies_minor (hw : point w ∈ vacPatch3) (rows : Scaling.Rows) :
    Varies (fun t => augMinor3 vacMetric3 (vacK3 t) rows) w :=
  fun i j => jet_smooth hw (augMinorJet4_contDiffOn rows i j)
    (fun z hz => congrFun (congrFun (augMinorJet4_jet rows
      (vacMetric3_isMetric.atPt _) (reg_K z.1.1 hz)) i) j)

lemma joint_sources (hw : point w ∈ vacPatch3) (rows : Scaling.Rows) :
    Joint (fun t => augMinorOp vacMetric3 (vacK3 t) rows) w := by
  have hs := augStackOpJet3_smoothOn
  have h (z : Q) (hz : point z ∈ vacPatch3) := augStackOpJet3_eval
    (vacMetric3_isMetric.atPt _) (reg_K z.1.1 hz)
  constructor
  · exact fun a e => jet_smooth hw (hs.1 (rows a) e)
      (fun z hz => congrFun (congrFun (h z hz).1 (rows a)) e)
  · exact fun i a e => jet_smooth hw (hs.2.1 i (rows a) e)
      (fun z hz => congrFun (congrFun ((h z hz).2.1 i) (rows a)) e)
  · exact fun i j a e => jet_smooth hw (hs.2.2.1 i j (rows a) e)
      (fun z hz => congrFun (congrFun ((h z hz).2.2.1 i j) (rows a)) e)
  · exact fun i j k a e => jet_smooth hw (hs.2.2.2 i j k (rows a) e)
      (fun z hz => congrFun (congrFun ((h z hz).2.2.2 i j k) (rows a)) e)

private def invWeight {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ := H.det⁻¹ • H.adjugate

private lemma inverse_smooth {n : ℕ}
    (M : ℝ → Vec 3 → Matrix (Fin n) (Fin n) ℝ)
    (h : Varies M w) (hd : (M w.1.1 (point w)).det ≠ 0) :
    Varies (fun t x => invWeight (M t x)) w := by
  let f (z : Q) : SMat n := fun i j => M z.1.1 (point z) i j
  have hf : ContDiffAt ℝ ∞ f w := contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j => h i j
  have hx := contDiff_matrix_det.contDiffAt.comp w hf
  have ha := contDiff_matrix_adjugate.contDiffAt.comp w hf
  intro i j
  exact (hx.inv hd).mul (contDiffAt_pi.mp (contDiffAt_pi.mp ha i) j)

theorem varies_decoder (w : Q) : Varies (fun t _ => D t) w := fun a c =>
  (D_smooth a c).contDiffAt.comp (f := fun z : Q => z.1.1) w (by fun_prop)

theorem varies_delta (hw : point w ∈ vacPatch3) : Varies delta w := by
  let f (z : Q) : Q := ((z.1.1,0),z.2)
  have he (z : Q) : point (f z) = 0 := by simp [point,f]
  have h : point (f w) ∈ vacPatch3 := by simp [he,vacPatch3]
  have hu : Varies A w := varies_minor hw sensors
  have hv : Varies A (f w) := varies_minor h sensors
  have hm (i j : Fin 10) : ContDiffAt ℝ ∞ (fun z : Q => A z.1.1 0 i j) w := by
    have hc := (hv i j).comp (f := f) w (by unfold f; fun_prop)
    simp only [Function.comp_def,he] at hc
    exact hc
  intro a c
  simp only [delta,Matrix.mul_apply,Matrix.sub_apply]
  exact ContDiffAt.sum fun j _ => (varies_decoder w a j).mul ((hm j c).sub (hu j c))

theorem joint_recover (h : Healthy δ) (hw : w ∈ region δ) : Joint recover w := by
  have hm := varies_minor (w := w) (h.chart hw) vacRows
  have hi := inverse_smooth _ hm (h.aug w hw).2.2.2
  exact (joint_sources (w := w) (h.chart hw) vacRows).left _ hi

theorem joint_combined (h : Healthy δ) (hw : w ∈ region δ) : Joint combined w :=
  ((joint_sources (w := w) (h.chart hw) sensors).left _ (varies_decoder w)).add
    ((joint_recover h hw).left _ (varies_delta (w := w) (h.chart hw)))

end Gromov.Physics.Transition
