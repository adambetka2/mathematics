import ShiftTensor
import ym_mass_gap.shift.double

/-!
# Continuing a smeared reflected pair

Allow any two nondecreasing profiles whose sum is strictly increasing.
A third, equally spaced profile regularizes the approach to the common
boundary. All facts about the wave are taken from the published source.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open YangMills YangMills.Wilson YangMills.Reconstruction MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate

namespace YMMassGap.Shift.OpenAI.TubeWave

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}
    {χ : T.Character} {H : HilbertSpace} {A : WightmanTheory H T.labels}
    {n : ℕ} (P : PhaseSource T χ H A) (v : Fin n → T.labels.carrier)
    (a b : Fin n → ℝ)

def profiles (r w z : ℂ) (x : Points n) (i : Fin n) : ℂ :=
  q x i + (r * Wave.levels i + w * a i + z * b i) * I

theorem profiles_im (r w z : ℂ) (x : Points n) (i : Fin n) :
    (profiles a b r w z x i).im =
    r.re * Wave.levels i + w.re * a i + z.re * b i := by simp [profiles]

theorem profiles_swap (r w z : ℂ) (x : Points n) :
    profiles a b r w z x = profiles b a r z w x := by
  funext i
  simp only [profiles,add_right_comm (r * _)]

variable {a b}

theorem profiles_spaced (ha : Monotone a) (hb : Monotone b) {r w z : ℂ}
    (hr : r ∈ Wave.half) (hw : w ∈ Wave.closed) (hz : z ∈ Wave.closed) (x : Points n)
    (i j) (h : i < j) :
    min 1 r.re ≤ (profiles a b r w z x j).im - (profiles a b r w z x i).im := by
  rw [profiles_im,profiles_im]
  have m : Wave.levels i + 1 ≤ Wave.levels j := by unfold Wave.levels; exact_mod_cast h
  linarith only [mul_le_mul_of_nonneg_left m (show 0 < r.re from hr).le,
    mul_le_mul_of_nonneg_left (ha h.le) (show 0 ≤ w.re from hw),
    mul_le_mul_of_nonneg_left (hb h.le) (show 0 ≤ z.re from hz),min_le_right 1 r.re]

theorem profiles_mem (ha : Monotone a) (hb : Monotone b) {r w z : ℂ}
    (hr : r ∈ Wave.half) (hw : w ∈ Wave.closed) (hz : z ∈ Wave.closed) (x : Points n) :
    profiles a b r w z x ∈ Wave.ordered n :=
  fun i j h => sub_pos.mp (lt_of_lt_of_le (lt_min zero_lt_one hr)
    (profiles_spaced ha hb hr hw hz x i j h))

def sheet (a b : Fin n → ℝ) (r w z : ℂ) (x : Points n) := basic P v (profiles a b r w z x) x

theorem sheet_cont {r w z : ℂ} (h : ∀ x, profiles a b r w z x ∈ Wave.ordered n) :
    Continuous (sheet P v a b r w z) := by
  have cc : Continuous (profiles a b r w z) := by
    refine continuous_pi fun i => ?_
    exact (continuous_ofReal.comp ((continuous_apply i).comp q_cont)).add continuous_const
  exact (P.continuous n v).comp_continuous (cc.prodMk spatial_cont) (fun x => ⟨h x,mem_univ _⟩)

theorem sheet_slide (a b : Fin n → ℝ) (r t : ℝ) (w z : ℂ) (x : Points n) :
    sheet P v a b (r+t*I) w z x = sheet P v a b r w z (x-t • delay Wave.levels 1) := by
  have hh : -(t • delay (Wave.levels (n:=n)) 1) = delay Wave.levels (-t) := by
    ext i j
    simp [carry,delay,clock]
    split <;> ring
  rw [sub_eq_add_neg,hh]
  have ht : profiles a b r w z (x+delay Wave.levels (-t)) = profiles a b (r+t*I) w z x := by
    funext i
    simp only [profiles,q_add,ofReal_add,ofReal_mul,ofReal_neg]
    linear_combination -(t:ℂ) * ↑(Wave.levels i) * Complex.I_mul_I
  unfold sheet basic
  rw [ht,space_delay]

theorem side (ha : Monotone a) (hb : Monotone b) {K : ℝ} {m : ℕ} (hk : 0 ≤ K)
    (growth : ∀ x, Wave.Growth (fun y => basic P v y x) m K)
    (w : ℂ) (hw : w ∈ Wave.closed) :
    Wave.Side (fun r z => sheet P v a b r w z) (delay Wave.levels 1) m K := by
  have d (z) (hz : z ∈ Wave.closed) (x : Points n) :
      DifferentiableOn ℂ (fun r => sheet P v a b r w z x) Wave.half :=
    (P.holomorphic n v _).comp
      (show DifferentiableOn ℂ (fun r => profiles a b r w z x) Wave.half by
        unfold profiles
        fun_prop)
      (fun r hr => profiles_mem ha hb hr hw hz x)
  have size (r) (hr : r ∈ Wave.half) (z) (hz : z ∈ Wave.closed) (x) :
      ‖sheet P v a b r w z x‖ ≤ K * (min 1 (r:ℂ).re)⁻¹ ^ m :=
    growth x _ _ ⟨lt_min zero_lt_one hr,min_le_left _ _⟩ (profiles_spaced ha hb hr hw hz x)
  have rate (r : ℝ) (hr : 0 < r) (x) : Wave.Fast 0 (fun z => sheet P v a b r w z x) := by
    have hr' : (r:ℂ) ∈ Wave.half := hr
    apply Wave.Fast.of_bound _ (fun z hz => size r hr' z hz x)
    have diff : DifferentiableOn ℂ (fun z => sheet P v a b r w z x) Wave.closed :=
      (P.holomorphic n v _).comp
        (show DifferentiableOn ℂ (fun z => profiles a b r w z x) Wave.closed by
          unfold profiles
          fun_prop)
        (fun z hz => profiles_mem ha hb hr' hw hz x)
    exact ⟨diff.mono Wave.sub_closed,by rw [Wave.close_half]; exact diff.continuousOn⟩
  exact ⟨⟨fun r z => sheet P v a b r w z,delay Wave.levels 1,m,K,hk,
    fun _ hr _ hz => sheet_cont P v (profiles_mem ha hb hr hw hz),d,size,rate,
    fun r _ z _ t x => sheet_slide P v a b r t w z x⟩,rfl,rfl,rfl,rfl⟩

def offset (a b : Fin n → ℝ) (s t : ℝ) := delay a s + delay b (-t)

theorem on_edge (a b : Fin n → ℝ) (r s t : ℝ) (x : Points n) :
    sheet P v a b r (conj (Wave.axis s)) (Wave.axis t) x =
      line P v r (x+offset a b s t) := by
  have h : profiles a b r (conj (Wave.axis s)) (Wave.axis t) x =
      Hierarchy.complexShift r Wave.levels (x+offset a b s t) := by
    funext i
    change _ = (↑(q (x+offset a b s t) i):ℂ) + _
    rw [offset,← add_assoc,q_add,q_add]
    simp only [profiles,Wave.axis,map_mul,conj_ofReal,conj_I,ofReal_add,ofReal_mul,ofReal_neg]
    linear_combination ((t:ℂ)*↑(b i)-(s:ℂ)*↑(a i))*Complex.I_mul_I
  unfold sheet line basic
  rw [h,offset,← add_assoc,space_delay,space_delay]

def edgeValue (a b : Fin n → ℝ) (f : JointTest n) (s t : ℝ) :=
  P.surface n v (SchwartzMap.compSubConstCLM ℂ (offset a b s t) f)

theorem edge_limit (a b : Fin n → ℝ) (s t : ℝ) (f : JointTest n) :
    Tendsto (fun r => Wave.pairIntegral (sheet P v a b) volume f r
        (conj (Wave.axis s)) (Wave.axis t)) (𝓝[>] 0) (𝓝 (edgeValue P v a b f s t)) := by
  apply (P.boundary n v Wave.levels Wave.levels_strict
    (SchwartzMap.compSubConstCLM ℂ (offset a b s t) f)).congr'
  filter_upwards with r
  conv_lhs => rw [← integral_add_right_eq_self (μ:=volume) _ (offset a b s t)]
  simp [Wave.pairIntegral,on_edge,line,basic]


theorem gap {h : Fin n → ℝ} (hh : StrictMono h) :
    ∃ c ∈ Ioc (0:ℝ) 1, ∀ i j, i < j → c ≤ h j - h i := by
  have t : ∀ᶠ c : ℝ in 𝓝[>] 0, ∀ i j, i < j → c ≤ h j - h i := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases v : i < j
    · filter_upwards [Ioc_mem_nhdsGT (sub_pos.mpr (hh v))] with c hc
      exact fun _ => hc.2
    exact Eventually.of_forall fun _ w => (v w).elim
  exact ((eventually_mem_set.mpr (Ioc_mem_nhdsGT zero_lt_one)).and t).exists

theorem interior_spacing {c r : ℝ} (bound : ∀ i j, i < j → c ≤ (a+b) j - (a+b) i)
    (hr : 0 ≤ r) (x : Points n) (i j) (h : i < j) :
    c ≤ (profiles a b r 1 1 x j).im - (profiles a b r 1 1 x i).im := by
  have e := bound i j h
  simp only [Pi.add_apply,profiles_im,one_re,one_mul,ofReal_re] at e ⊢
  linarith only [e,mul_le_mul_of_nonneg_left (Wave.levels_strict h).le hr]

def center (h : Fin n → ℝ) (x : Points n) :=
  basic P v (Hierarchy.complexShift 1 h x) x

theorem at_center (a b : Fin n → ℝ) (x : Points n) :
    sheet P v a b 0 1 1 x = center P v (a+b) x := by
  unfold sheet center
  have h : profiles a b 0 1 1 x = Hierarchy.complexShift 1 (a+b) x := by
    funext i
    simp [q,profiles,Hierarchy.complexShift]
  rw [h]

theorem center_cont {h : Fin n → ℝ} (hh : StrictMono h) :
    Continuous (center P v h) := by
  have m (x : Points n) : profiles 0 h 0 1 1 x ∈ Wave.ordered n := by
    intro i j ij
    simpa [profiles_im] using hh ij
  have con := sheet_cont P v m
  rw [funext (at_center P v 0 h),zero_add] at con
  exact con

def insideValue (h : Fin n → ℝ) (f : JointTest n) :=
  ∫ x, center P v h x * f x

theorem inside_limit (hh : StrictMono (a+b)) (f : JointTest n) :
    Tendsto (fun r => Wave.pairIntegral (sheet P v a b) volume f r 1 1)
      (𝓝[>] 0) (𝓝 (insideValue P v (a+b) f)) := by
  obtain ⟨c,hc,gap₀⟩ := gap hh
  obtain ⟨m,K,_,growth⟩ := basic_bound P v
  have e (r : ℝ) (hr : 0 ≤ r) (x) : profiles a b r 1 1 x ∈ Wave.ordered n :=
    fun i j h => sub_pos.mp (lt_of_lt_of_le hc.1 (interior_spacing gap₀ hr x i j h))
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x => K*c⁻¹^m * ‖f x‖) ?_ ?_ (f.integrable.norm.const_mul _) ?_
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact ((sheet_cont P v (e _ (le_of_lt hr))).mul f.continuous).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with r hr
    refine Eventually.of_forall fun x => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (growth x _ c hc (interior_spacing gap₀ (le_of_lt hr) x))
      (norm_nonneg _)
  · refine Eventually.of_forall fun x => ?_
    have cont : Continuous (fun r : ℝ => (profiles a b r 1 1 x,Hierarchy.spatialPoints x)) := by
      unfold profiles
      fun_prop
    have d := cont.continuousWithinAt (x:=0) (s:=Ici 0)
    have l := (P.continuous n v (x:=(profiles a b ((0:ℝ):ℂ) 1 1 x,Hierarchy.spatialPoints x))
      ⟨e 0 le_rfl x,mem_univ _⟩).tendsto.comp
      (d.tendsto_nhdsWithin (t:=Hierarchy.orderedTube n ×ˢ univ)
        (fun r hr => ⟨e r hr x,mem_univ _⟩))
    rw [← at_center P v a b x]
    simp only [ofReal_zero] at l
    exact (l.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)).mul_const _

theorem profile_lift (ha : Monotone a) (hb : Monotone b) (hh : StrictMono (a+b))
    (f : JointTest n) :
    Wave.Lift (edgeValue P v a b f) (insideValue P v (a+b) f) := by
  obtain ⟨m,K,hk,growth⟩ := basic_bound P v
  refine Wave.pair_lift (sheet P v a b) volume ?_ (side P v ha hb hk growth)
    (edgeValue P v a b) (insideValue P v (a+b)) (edge_limit P v a b) (inside_limit P v hh) f
  intro z hz
  have e : (fun r w => sheet P v a b r w z) = (fun r w => sheet P v b a r z w) := by
    funext r w x
    unfold sheet
    rw [profiles_swap]
  rw [e]
  exact side P v hb ha hk growth z hz

end YMMassGap.Shift.OpenAI.TubeWave

#print axioms YMMassGap.Shift.OpenAI.TubeWave.profile_lift
