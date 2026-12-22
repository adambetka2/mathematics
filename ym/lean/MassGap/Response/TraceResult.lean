module

public import MassGap.Response.Ward

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Real Filter Topology YMMassGap.Bending Gromov.Quantum.Transfer
open scoped RealInnerProductSpace
namespace YMMassGap.Response

variable (S : Spectrum) {t b h : ℝ}

def scan (h t : ℝ) := difference S t (2*h*t)/(t^6*S.D t)

def traceSignal (X : ℝ → ℝ) (h t : ℝ) :=
  (5/3)*h^2*X (Square.r t (4*h*t))/(t^2*S.D t)

theorem weighted_limit (hb : 0 ≤ b) :
    Tendsto (fun t => weighted S t (b*t)/(t^6*S.D t)) atTop (𝓝 (exp (-(b/2)*S.edge))) := by
  have hz : Tendsto (fun t : ℝ => b/t) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have he := ((hz.const_add 1).pow 3).mul (Square.width S hb)
  rw [add_zero,one_pow,one_mul] at he
  refine he.congr' ?_
  filter_upwards [eventually_gt_atTop S.cut] with t ht
  have hp := S.cut_nonneg.trans_lt ht
  have hd := S.pos ht
  have hr : Square.r t (b*t)^6 = (t^2+b*t)^3 := by
    rw [show (6:ℕ) = 2*3 by decide,pow_mul,Square.r,sq_sqrt (by positivity)]
  unfold weighted
  rw [hr]
  field_simp

theorem scan_limit (hh : 0 < h) :
    Tendsto (scan S h) atTop (𝓝 ((1-exp (-h*S.edge))^2)) := by
  have he := ((tendsto_const_nhds (x:=(1:ℝ))).sub
    ((weighted_limit S (show 0 ≤ 2*h by positivity)).const_mul 2)).add
    (weighted_limit S (show 0 ≤ 4*h by positivity))
  rw [show 1-2*exp (-(2*h/2)*S.edge)+exp (-(4*h/2)*S.edge) =
      (1-exp (-h*S.edge))^2 by
    rw [show -(2*h/2)*S.edge = -h*S.edge by ring,
      show -(4*h/2)*S.edge = -h*S.edge + -h*S.edge by ring,exp_add]
    ring] at he
  refine he.congr' ?_
  filter_upwards [eventually_gt_atTop S.cut] with t ht
  have hp := S.cut_nonneg.trans_lt ht
  have hd := S.pos ht
  have h₀ : weighted S t 0 = t^6*S.D t := by simp [weighted,Square.r,sqrt_sq hp.le]
  rw [scan,difference,h₀,show 2*(2*h*t)=4*h*t by ring]
  field_simp

theorem quantum_calibration {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T Q : H →L[ℝ] H} {Ω : H} (B : Block T Ω)
    (hq : ∀ x, Q x + T (T (Q x)) = x - T (T x)) (hh : 0 < h) (x : ℝ → H)
    (hy : ∀ᶠ t in atTop, ‖x t‖ = 1 ∧
      ⟪x t,T (T (x t))⟫ = Feedback.corr S (2*h) t ∧
      ‖T (T (x t))‖^2 = Feedback.corr S (4*h) t) :
    Tendsto (fun t => ⟪x t,Q (x t)⟫ - fraction (1-√(scan S h t))) atTop (𝓝 0) := by
  have hs := (scan_limit S hh).sqrt
  have hp : exp (-h*S.edge) ≤ 1 :=
    exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) S.nonneg)
  rw [sqrt_sq (sub_nonneg.mpr hp)] at hs
  have ht := hs.const_sub 1
  rw [sub_sub_cancel] at ht
  have hv : Continuous fraction := by unfold fraction; fun_prop (disch:=intro x; positivity)
  have he := (readout B hq S hh x hy).sub (hv.continuousAt.tendsto.comp ht)
  simpa only [sub_self,Function.comp_def] using he

variable {S} {X : ℝ → ℝ} (W : Stress S X)
include W

theorem dominates (ht : S.cut < t) (hh : 0 < h) :
    traceSignal S X h t ≤ scan S h t := by
  have hp := S.cut_nonneg.trans_lt ht
  have hd := S.pos ht
  have he := trace_bound W ht (show 0 < 2*h*t by positivity)
  rw [show 2*(2*h*t)=4*h*t by ring] at he
  rw [scan,traceSignal]
  apply le_trans _ (div_le_div_of_nonneg_right he (by positivity : 0 ≤ t^6*S.D t))
  exact le_of_eq (by field_simp; ring)

theorem trace_collapse (hh : 0 < h) (hz : S.edge = 0) :
    Tendsto (traceSignal S X h) atTop (𝓝 0) := by
  have he := scan_limit S hh
  simp only [hz,mul_zero,exp_zero,sub_self,zero_pow (by decide : 2 ≠ 0)] at he
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he ?_
    ((eventually_gt_atTop S.cut).mono fun _ ht => dominates W ht hh)
  filter_upwards [eventually_gt_atTop S.cut] with t ht
  have hp := S.cut_nonneg.trans_lt ht
  have hd := S.pos ht
  have hx := W.pos _ (ht.trans_le (Square.near (u:=4*h*t) (by positivity)))
  unfold traceSignal
  positivity

theorem detector_from_trace {p : ℝ} (hh : 0 < h) (hp : 0 < p) (_hu : p < 1)
    (he : ∃ᶠ t in atTop, p ≤ traceSignal S X h t) :
    0 < -log (1-√p)/h ∧ -log (1-√p)/h ≤ S.edge := by
  have hl := ge_of_tendsto_of_frequently (scan_limit S hh)
    ((he.and_eventually (eventually_gt_atTop S.cut)).mono
      fun _ hh' => hh'.1.trans (dominates W hh'.2 hh))
  have hr : 0 ≤ 1-exp (-h*S.edge) := sub_nonneg.mpr
    (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) S.nonneg))
  have ht := sqrt_le_sqrt hl
  rw [sqrt_sq hr] at ht
  have hx : 0 < 1-√p := by linarith [exp_pos (-h*S.edge)]
  have hn := log_neg hx (by linarith [sqrt_pos.mpr hp])
  refine ⟨div_pos (by linarith) hh,?_⟩
  have hlog := log_le_log (exp_pos (-h*S.edge)) (show exp (-h*S.edge) ≤ 1-√p by linarith)
  rw [log_exp] at hlog
  rw [div_le_iff₀ hh]
  linarith only [hlog]

theorem anomaly_sector {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [Nontrivial V] {m g β p : ℝ} (G : ℝ → ℝ) (_hg : 0 < g)
    (ha : ∀ t, S.cut < t → X t = (-β/(2*g^3))^2*G t)
    (hh : 0 < h) (hp : 0 < p) (hu : p < 1)
    (hs : ∃ᶠ t in atTop, p ≤ traceSignal S (fun u => (-β/(2*g^3))^2*G u) h t)
    (packets : Descent.Completion.HasPackets V m S.edge) :
    0 < -log (1-√p)/(2*h) ∧ -log (1-√p)/(2*h) ≤ m := by
  have ht : ∃ᶠ t in atTop, p ≤ traceSignal S X h t := by
    refine (hs.and_eventually (eventually_gt_atTop S.cut)).mono ?_
    intro t hts
    have hu' := S.cut_nonneg.trans_lt hts.2
    rw [traceSignal,ha _ (hts.2.trans_le (Square.near (by positivity)))]
    exact hts.1
  obtain ⟨hl,hd⟩ := detector_from_trace W hh hp hu ht
  rw [div_le_iff₀ hh] at hd
  rw [lt_div_iff₀ hh] at hl
  rw [lt_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  constructor <;> linarith only [hl,hd,mul_le_mul_of_nonneg_right
    (Descent.Completion.threshold packets) hh.le]

end YMMassGap.Response
