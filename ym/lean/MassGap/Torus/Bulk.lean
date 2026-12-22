module

public import MassGap.Torus.Couplings

@[expose] public section
noncomputable section
set_option autoImplicit false
open Real Set Filter Topology
open Gromov.Quantum.Thermal

namespace YMMassGap.ThermalBridge

variable {Z : Table} (H : Tori Z) {t n : ℕ}

theorem widen {s a b c : ℕ} (hs : 3 ≤ s) (hn : 3*s ≤ n) (ha : n ≤ a) (hb : n ≤ b) (hc : n ≤ c) :
    8 * (n:ℝ)^3 * H.thermal a b c s ≤ 27 * ((a:ℝ)*b*c) * H.thermal n n n s := by
  have hn3 : 3 ≤ n := by omega
  have pos (a b c : ℕ) (ha : 3 ≤ a) (hb : 3 ≤ b) (hc : 3 ≤ c) : 0 ≤ H.thermal a b c s :=
    (H.box.first b c hb hc).pos a s ha hs
  have sn : (3:ℝ)*s ≤ n := by exact_mod_cast hn
  have e₁ := (H.box.first b c (by omega) (by omega)).grow hs (p := n) (a := a) (by omega) ha
  have e₂ := (H.box.second n c hn3 (by omega)).grow hs (p := n) (a := b) (by omega) hb
  have e₃ := (H.box.third n n hn3 hn3).grow hs (p := n) (a := c) (by omega) hc
  have step {x y z : ℝ} (hx : 0 ≤ x) (h : ((n:ℝ)-s)*x ≤ z*y) : 2*(n:ℝ)*x ≤ 3*z*y := by
    have := mul_le_mul_of_nonneg_right (show 2*(n:ℝ) ≤ 3*((n:ℝ)-s) by linarith only [sn]) hx
    linarith only [this,h]
  have s₁ := step (pos a b c (by omega) (by omega) (by omega)) e₁
  have s₂ := step (pos n b c hn3 (by omega) (by omega)) e₂
  have s₃ := step (pos n n c hn3 hn3 (by omega)) e₃
  have n0 : (0:ℝ) ≤ n := Nat.cast_nonneg _
  calc
    _ = (2*(n:ℝ))^2 * (2*(n:ℝ)*H.thermal a b c s) := by ring
    _ ≤ (2*(n:ℝ))^2 * (3*a*H.thermal n b c s) := mul_le_mul_of_nonneg_left s₁ (by positivity)
    _ = (2*(n:ℝ))*(3*a) * (2*(n:ℝ)*H.thermal n b c s) := by ring
    _ ≤ (2*(n:ℝ))*(3*a) * (3*b*H.thermal n n c s) := mul_le_mul_of_nonneg_left s₂ (by positivity)
    _ = (3*a)*(3*b) * (2*(n:ℝ)*H.thermal n n c s) := by ring
    _ ≤ (3*a)*(3*b) * (3*c*H.thermal n n n s) := mul_le_mul_of_nonneg_left s₃ (by positivity)
    _ = _ := by ring

def fade (t n : ℕ) : ℝ := exp (-(log (125/98)) * n / (6*t))

theorem fade_pos : 0 < fade t n := exp_pos _

theorem excited (ht : 3 ≤ t) (pass : defect Z t ≤ 1/1000) (hn : 3*t ≤ n)
    {a b c d : ℕ} (ha : n ≤ a) (hb : n ≤ b) (hc : n ≤ c) (hd : n ≤ d) :
    0 ≤ H.thermal a b c d ∧
    8 * (n:ℝ)^3 * H.thermal a b c d ≤ 27 * ((a:ℝ)*b*c) * fade t n := by
  have seed := (partition H ht).1.trans pass
  obtain ⟨j,h₁,h₂,h₃⟩ := H.box.thermal_tail ht seed hn
  have hs : 3 ≤ 2^j*t := ht.trans (Nat.le_mul_of_pos_left _ (by positivity))
  have hn3 : 3 ≤ n := by omega
  have slice := H.box.first b c (by omega) (by omega)
  refine ⟨slice.pos a d (by omega) (by omega),?_⟩
  have small : H.thermal n n n (2^j*t) ≤ fade t n := by
    have up := add_one_le_exp (H.thermal n n n (2^j*t))
    have base : 784 * Gromov.Quantum.Thermal.seed H.thermal t ≤ exp (-log (125/98)) := by
      rw [exp_neg, exp_log (by norm_num)]
      linarith only [seed]
    have pw := pow_le_pow_left₀ (mul_nonneg (by norm_num) (H.box.nonneg ht)) base (2^j : ℕ)
    have last : exp (-log (125/98)) ^ (2^j : ℕ) ≤ fade t n := by
      have t0 : (0:ℝ) < t := by exact_mod_cast (show 0 < t by omega)
      unfold fade
      rw [← exp_natCast_mul, exp_le_exp, le_div_iff₀ (by positivity)]
      have he : (n : ℝ) ≤ 6 * ((↑(2^j : ℕ) : ℝ) * t) := by exact_mod_cast h₂.le
      linarith only [mul_le_mul_of_nonneg_left he (log_nonneg (by norm_num : (1 : ℝ) ≤ 125/98))]
    linarith only [up,h₃,pw,last]
  have w := widen H hs h₁ ha hb hc
  have m := mul_le_mul_of_nonneg_left
    (slice.anti a (2^j*t) d (by omega) hs (by omega)) (by positivity : (0:ℝ) ≤ 8*(n:ℝ)^3)
  have v := mul_le_mul_of_nonneg_left small (by positivity : (0:ℝ) ≤ 27*((a:ℝ)*b*c))
  linarith only [w,m,v]

def density (Z : Table) (a b c d : ℕ) : ℝ := Z a b c d / ((a:ℝ)*b*c*d)

include H in

theorem density_step (ht : 3 ≤ t) (pass : defect Z t ≤ 1/1000) (hn : 3*t ≤ n)
    {a b c d e : ℕ} (ha : n ≤ a) (hb : n ≤ b) (hc : n ≤ c) (hd : n ≤ d) (he : n ≤ e) :
    |density Z a b c d - density Z a b c e| ≤ 27/8 * fade t n / (n:ℝ)^4 := by
  have n0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have ca : (n:ℝ) ≤ a := by exact_mod_cast ha
  have cb : (n:ℝ) ≤ b := by exact_mod_cast hb
  have cc : (n:ℝ) ≤ c := by exact_mod_cast hc
  have a0 := n0.trans_le ca
  have b0 := n0.trans_le cb
  have c0 := n0.trans_le cc
  have one (d : ℕ) (hd : n ≤ d) :
      density Z a b c d = H.c a b c / ((a:ℝ)*b*c) + H.thermal a b c d / ((a:ℝ)*b*c*d) ∧
      0 ≤ H.thermal a b c d / ((a:ℝ)*b*c*d) ∧
      H.thermal a b c d / ((a:ℝ)*b*c*d) ≤ 27/8 * fade t n / (n:ℝ)^4 := by
    have cd : (n:ℝ) ≤ d := by exact_mod_cast hd
    have d0 := n0.trans_le cd
    obtain ⟨p,q⟩ := excited H ht pass hn ha hb hc hd
    refine ⟨?_,by positivity,?_⟩
    · unfold density Tori.thermal
      field_simp
      ring
    · have f0 := fade_pos (t := t) (n := n)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h := mul_le_mul_of_nonneg_left cd
        (show 0 ≤ 27/8 * ((a:ℝ)*b*c) * fade t n by positivity)
      have g := mul_le_mul_of_nonneg_right q n0.le
      linarith only [h,g]
  obtain ⟨e₁,p₁,q₁⟩ := one d hd
  obtain ⟨e₂,p₂,q₂⟩ := one e he
  rw [e₁, e₂, abs_le]
  constructor <;> linarith only [p₁,q₁,p₂,q₂]

include H in

theorem density_close (ht : 3 ≤ t) (pass : defect Z t ≤ 1/1000) (hn : 3*t ≤ n)
    {a b c d a' b' c' d' : ℕ} (ha : n ≤ a) (hb : n ≤ b) (hc : n ≤ c) (hd : n ≤ d)
    (ha' : n ≤ a') (hb' : n ≤ b') (hc' : n ≤ c') (hd' : n ≤ d') :
    |density Z a b c d - density Z a' b' c' d'| ≤ 27/2 * fade t n / (n:ℝ)^4 := by
  have ax (a b c d : ℕ) (ha : n ≤ a) (hb : n ≤ b) (hc : n ≤ c) (hd : n ≤ d) :
      density Z a b c d = density Z d b c a ∧ density Z a b c d = density Z a d c b ∧
        density Z a b c d = density Z a b d c := by
    obtain ⟨x,y,z⟩ := H.axes a b c d (by omega) (by omega) (by omega) (by omega)
    unfold density
    rw [← x, ← y, ← z]
    refine ⟨?_,?_,?_⟩ <;> congr 1 <;> ring
  have s₁ := density_step H ht pass hn ha hb hc hd hd'
  have s₂ := density_step H ht pass hn ha hb hd' hc hc'
  have s₃ := density_step H ht pass hn ha hd' hc' hb hb'
  have s₄ := density_step H ht pass hn hd' hb' hc' ha ha'
  rw [← (ax a b c d' ha hb hc hd').2.2, ← (ax a b c' d' ha hb hc' hd').2.2] at s₂
  rw [← (ax a b c' d' ha hb hc' hd').2.1, ← (ax a b' c' d' ha hb' hc' hd').2.1] at s₃
  rw [← (ax a b' c' d' ha hb' hc' hd').1, ← (ax a' b' c' d' ha' hb' hc' hd').1] at s₄
  rw [show 27/2 * fade t n / (n:ℝ)^4 = 4 * (27/8 * fade t n / (n:ℝ)^4) by ring]
  generalize 27/8 * fade t n / (n:ℝ)^4 = ε at *
  rw [abs_le] at *
  constructor
  · linarith only [s₁.1,s₂.1,s₃.1,s₄.1]
  · linarith only [s₁.2,s₂.2,s₃.2,s₄.2]

theorem fade_limit (ht : 3 ≤ t) : Tendsto (fade t) atTop (𝓝 0) := by
  have t0 : (0:ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  have k : 0 < log (125/98) / (6*(t:ℝ)) := div_pos (log_pos (by norm_num)) (by positivity)
  have h := tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop k)
  refine h.congr fun n => ?_
  unfold fade
  simp only [Function.comp_apply]
  congr 1
  ring

include H in

theorem bulk (ht : 3 ≤ t) (pass : defect Z t ≤ 1/1000) :
    ∃ f : ℝ, ∀ n : ℕ, 3*t ≤ n → ∀ a b c d : ℕ, n ≤ a → n ≤ b → n ≤ c → n ≤ d →
      |Z a b c d - f * ((a:ℝ)*b*c*d)| ≤ 27/2 * ((a:ℝ)*b*c*d / (n:ℝ)^4) * fade t n := by
  let e (n : ℕ) := density Z n n n n
  have close (n m : ℕ) (hn : 3*t ≤ n) (hm : n ≤ m) : |e n - e m| ≤ 27/2 * fade t n / (n:ℝ)^4 :=
    density_close H ht pass hn le_rfl le_rfl le_rfl le_rfl hm hm hm hm
  have loose (n m : ℕ) (hn : 3*t ≤ n) (hm : n ≤ m) : |e n - e m| ≤ 27/2 * fade t n := by
    refine (close n m hn hm).trans (div_le_self (by have := fade_pos (t := t) (n := n); positivity)
      (one_le_pow₀ ?_))
    exact_mod_cast (show 1 ≤ n by omega)
  have zero : Tendsto (fun n => 27/2 * fade t n) atTop (𝓝 0) := by
    simpa using (fade_limit ht).const_mul (27/2 : ℝ)
  have cauchy : CauchySeq e := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨N,hN,hs⟩ := ((zero.eventually (gt_mem_nhds hε)).and
      (eventually_ge_atTop (3*t))).exists
    refine ⟨N,fun m hm => ?_⟩
    rw [dist_comm, Real.dist_eq]
    exact (loose N m hs hm).trans_lt hN
  obtain ⟨f,hf⟩ := cauchySeq_tendsto_of_complete cauchy
  refine ⟨f,fun n hn a b c d ha hb hc hd => ?_⟩
  have n0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have a0 : (0:ℝ) < a := n0.trans_le (by exact_mod_cast ha)
  have b0 : (0:ℝ) < b := n0.trans_le (by exact_mod_cast hb)
  have c0 : (0:ℝ) < c := n0.trans_le (by exact_mod_cast hc)
  have d0 : (0:ℝ) < d := n0.trans_le (by exact_mod_cast hd)
  have lim : |density Z a b c d - f| ≤ 27/2 * fade t n / (n:ℝ)^4 := by
    refine le_of_tendsto ((hf.const_sub (density Z a b c d)).abs) ?_
    filter_upwards [eventually_ge_atTop n] with m hm
    exact density_close H ht pass hn ha hb hc hd hm hm hm hm
  have id : Z a b c d - f * ((a:ℝ)*b*c*d) = (density Z a b c d - f) * ((a:ℝ)*b*c*d) := by
    unfold density
    field_simp
  rw [id, abs_mul, abs_of_pos (show 0 < (a:ℝ)*b*c*d by positivity)]
  refine (mul_le_mul_of_nonneg_right lim (by positivity)).trans_eq ?_
  ring

include H in

theorem test_of_bulk (ht : 3 ≤ t) (f : ℝ) (h₁ : Z t t t t - f * (t:ℝ)^4 ≤ 1/100000)
    (h₂ : -(6/10000) ≤ Z (3*t) (3*t) (3*t) (3*t) - f * ((3*t : ℕ):ℝ)^4) :
    defect Z t ≤ 1/1000 := by
  apply test H ht
  unfold pressure cube
  push_cast at h₂
  linarith only [h₁,h₂]

include H in

theorem passes_iff_bulk :
    (∃ t : ℕ, 3 ≤ t ∧ defect Z t ≤ 1/1000) ↔
      ∃ f : ℝ, Tendsto (fun n : ℕ => Z n n n n - f * (n:ℝ)^4) atTop (𝓝 0) := by
  constructor
  · rintro ⟨t,ht,pass⟩
    obtain ⟨f,hf⟩ := bulk H ht pass
    refine ⟨f,squeeze_zero_norm' ?_ (by
      simpa using (fade_limit ht).const_mul (27/2 : ℝ))⟩
    filter_upwards [eventually_ge_atTop (3*t)] with n hn
    have h := hf n hn n n n n le_rfl le_rfl le_rfl le_rfl
    have n0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    rw [Real.norm_eq_abs]
    refine (le_of_eq ?_).trans (h.trans_eq ?_)
    · congr 2
      ring
    · field_simp
  · rintro ⟨f,hf⟩
    have tri : Tendsto (fun t : ℕ => 3*t) atTop atTop :=
      tendsto_id.const_mul_atTop' (by norm_num)
    obtain ⟨t,⟨h₁,h₂⟩,ht⟩ := (((hf.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/100000))).and
      ((hf.comp tri).eventually (le_mem_nhds (by norm_num : -(6/10000) < (0:ℝ))))).and
      (eventually_ge_atTop 3)).exists
    exact ⟨t,ht,test_of_bulk H ht f h₁ h₂⟩

include H in

theorem flexible (no : ¬ ∃ t : ℕ, 3 ≤ t ∧ defect Z t ≤ 1/1000) {t : ℕ} (ht : 3 ≤ t) (f : ℝ) :
    1/100000 < Z t t t t - f * (t:ℝ)^4 ∨
      Z (3*t) (3*t) (3*t) (3*t) - f * ((3*t : ℕ):ℝ)^4 < -(6/10000) := by
  by_contra! h
  exact no ⟨t,ht,test_of_bulk H ht f h.1 h.2⟩

include H in

theorem passes_of_gap {q M : ℝ} (hq : q < 1)
    (h : ∃ᶠ n : ℕ in atTop, (∀ i, H.r (6*n) (6*n) (6*n) i ≤ q) ∧ defect Z n ≤ M) :
    ∃ t : ℕ, 3 ≤ t ∧ defect Z t ≤ 1/1000 := by
  have q₀ : 0 ≤ max q 0 := le_max_right _ _
  have q₁ : max q 0 < 1 := max_lt hq one_pos
  have small : Tendsto (fun n : ℕ => (max q 0)^n * exp (27*M)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one q₀ q₁).mul_const (exp (27*M))
  obtain ⟨n,⟨⟨gap,num⟩,ht⟩,hn⟩ := ((h.and_eventually (eventually_ge_atTop 3)).and_eventually
    (small.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2000)))).exists
  refine ⟨2*n,by omega,?_⟩
  have six : 3 ≤ 6*n := by omega
  have w : H.thermal (6*n) (6*n) (6*n) n ≤ 27*M :=
    (H.box.window ht (by omega) le_rfl).trans
      (mul_le_mul_of_nonneg_left ((partition H ht).1.trans num) (by norm_num))
  have s := H.trace (6*n) (6*n) (6*n) n six six six ht
  have d := H.trace (6*n) (6*n) (6*n) (2*n) six six six (by omega)
  have le : exp (H.thermal (6*n) (6*n) (6*n) (2*n)) - 1 ≤
      (max q 0)^n * (exp (H.thermal (6*n) (6*n) (6*n) n) - 1) := by
    refine hasSum_le (fun i => ?_) d (s.mul_left _)
    have r := H.ratios (6*n) (6*n) (6*n) six six six i
    rw [two_mul, pow_add]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ r.1 ((gap i).trans (le_max_left _ _)) n) (pow_nonneg r.1 n)
  have up : (max q 0)^n * (exp (H.thermal (6*n) (6*n) (6*n) n) - 1) ≤
      (max q 0)^n * exp (27*M) :=
    mul_le_mul_of_nonneg_left (by linarith only [exp_le_exp.mpr w]) (pow_nonneg q₀ n)
  have p := (partition H (t := 2*n) (by omega)).2
  have e : Gromov.Quantum.Thermal.seed H.thermal (2*n) =
      H.thermal (6*n) (6*n) (6*n) (2*n) := by
    unfold Gromov.Quantum.Thermal.seed
    rw [show 3*(2*n) = 6*n by ring]
  rw [e] at p
  linarith only [p,up,le,hn,add_one_le_exp (H.thermal (6*n) (6*n) (6*n) (2*n))]

end YMMassGap.ThermalBridge

namespace YMMassGap.Torus

open MeasureTheory Gromov.Quantum.ThermalScale YMMassGap.RigidityStep

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {ν : Measure G} [IsProbabilityMeasure ν] [ν.IsInvInvariant] [ν.IsOpenPosMeasure]

def remainder (A : Action G) (ν : Measure G) (f : ℝ) (n : ℕ) : ℝ :=
  log (torus A ν (2*n) (2*n) (2*n) (2*n)) - f * (n:ℝ)^4

theorem rigid_iff (A : Action G) :
    Rigid A ν ↔ ∃ f : ℝ, Tendsto (remainder A ν f) atTop (𝓝 0) :=
  ThermalBridge.passes_iff_bulk (exists_tori A).some

theorem remainder_bound (A : Action G) {t : ℕ} (ht : 3 ≤ t) (pass : Test (table A ν) t) {f : ℝ}
    (h : Tendsto (remainder A ν f) atTop (𝓝 0)) {n : ℕ} (hn : 3*t ≤ n) :
    |remainder A ν f n| ≤ 27/2 * ThermalBridge.fade t n := by
  obtain ⟨e,he⟩ := ThermalBridge.bulk (exists_tori (ν := ν) A).some ht pass
  have bound (n : ℕ) (hn : 3*t ≤ n) : |remainder A ν e n| ≤ 27/2 * ThermalBridge.fade t n := by
    have b := he n hn n n n n le_rfl le_rfl le_rfl le_rfl
    have n0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    refine (le_of_eq ?_).trans (b.trans_eq ?_)
    · unfold remainder table
      congr 2
      ring
    · field_simp

  have same : e = f := by
    have l : Tendsto (fun n : ℕ => remainder A ν f n - remainder A ν e n) atTop (𝓝 (0-0)) := by
      refine h.sub (squeeze_zero_norm' ?_ (by
        simpa using (ThermalBridge.fade_limit ht).const_mul (27/2 : ℝ)))
      filter_upwards [eventually_ge_atTop (3*t)] with n hn
      exact bound n hn
    by_contra ne
    have pos : 0 < |e-f| := abs_pos.mpr (sub_ne_zero.mpr ne)
    obtain ⟨n,hn,h1⟩ := ((l.abs.eventually (gt_mem_nhds
      (by simpa using pos : |(0:ℝ)-0| < |e-f|))).and (eventually_ge_atTop 1)).exists
    have id : remainder A ν f n - remainder A ν e n = (e-f) * (n:ℝ)^4 := by
      unfold remainder
      ring
    rw [id, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (n:ℝ)^4)] at hn
    have one : (1:ℝ) ≤ (n:ℝ)^4 := one_le_pow₀ (by exact_mod_cast h1)
    linarith only [hn, mul_le_mul_of_nonneg_left one pos.le]
  exact same ▸ bound n hn

theorem remainder_fast (A : Action G) {f : ℝ} (h : Tendsto (remainder A ν f) atTop (𝓝 0)) :
    ∃ t : ℕ, 3 ≤ t ∧ ∀ n : ℕ, 3*t ≤ n →
      |remainder A ν f n| ≤ 27/2 * ThermalBridge.fade t n := by
  obtain ⟨t,ht,pass⟩ := (rigid_iff A).mpr ⟨f,h⟩
  exact ⟨t,ht,fun _ hn => remainder_bound A ht pass h hn⟩

theorem test_of_remainder (A : Action G) {t : ℕ} (ht : 3 ≤ t) (f : ℝ)
    (h₁ : remainder A ν f t ≤ 1/100000) (h₂ : -(6/10000) ≤ remainder A ν f (3*t)) :
    Test (table A ν) t :=
  ThermalBridge.test_of_bulk (exists_tori A).some ht f h₁ h₂

end YMMassGap.Torus
