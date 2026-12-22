module

public import MassGap.Torus.Gauge

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Real Topology Filter
open Gromov.Quantum.ThermalScale YMMassGap.RigidityStep YMMassGap.Torus

namespace YMMassGap.StripResponse

theorem not_summable_linear {C : ℝ} (hC : 0 < C) :
    ¬ Summable fun k : ℕ => 1/(C*((k:ℝ)+1)) := by
  intro h
  have g := h.mul_left C
  have e : (fun k : ℕ => C * (1/(C*((k:ℝ)+1)))) = fun k : ℕ => 1/((k:ℝ)+1) := by
    funext k
    field_simp
  rw [e] at g
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).mp (by exact_mod_cast g))

structure Readings where
  r : ℕ → ℝ → ℝ
  cont : ∀ k, Continuous (r k)
  low : ∀ k, r k 0 < 3/2000
  next : ∀ k b, r k b ≤ 3/2000 → r (k+1) b ≤ 1/2000

namespace Readings
variable (T : Readings)

def Passes (b : ℝ) : Prop := ∃ k, T.r k b ≤ 3/2000

def Soft (c : ℝ) : Prop := ∀ k, 3/2000 < T.r k c

theorem soft_iff (c : ℝ) : T.Soft c ↔ ¬ T.Passes c := by
  unfold Soft Passes
  push Not
  rfl

def Corridor (B : ℝ) (ρ : ℕ → ℝ) : Prop :=
  ∀ k x y, 0 ≤ x → x ≤ y → y ≤ B →
    (∀ z ∈ Icc x y, 1/2000 ≤ T.r k z ∧ T.r k z ≤ 3/2000) →
      T.r k y - T.r k x ≤ ρ k * (y-x)

theorem crossing_after {k : ℕ} {a c : ℝ} (hac : a ≤ c) (ha : T.r k a < 3/2000)
    (hc : 3/2000 ≤ T.r k c) :
    ∃ b, a < b ∧ b ≤ c ∧ T.r k b = 3/2000 ∧ ∀ x, a ≤ x → x ≤ b → T.r k x ≤ 3/2000 := by
  let S : Set ℝ := Icc a c ∩ {x | 3/2000 ≤ T.r k x}
  have cl : IsClosed S := isClosed_Icc.inter (isClosed_le continuous_const (T.cont k))
  have bd : BddBelow S := ⟨a,fun x hx => hx.1.1⟩
  have mem : sInf S ∈ S := cl.csInf_mem ⟨c,⟨hac,le_rfl⟩,hc⟩ bd
  have under (x : ℝ) (h₀ : a ≤ x) (h₁ : x < sInf S) : T.r k x < 3/2000 := by
    by_contra! g
    exact (notMem_of_lt_csInf h₁ bd) ⟨⟨h₀,h₁.le.trans mem.1.2⟩,g⟩
  have pos : a < sInf S := by
    refine lt_of_le_of_ne mem.1.1 fun e => ?_
    have m : 3/2000 ≤ T.r k (sInf S) := mem.2
    rw [← e] at m
    exact absurd ha (not_lt.mpr m)
  have eq : T.r k (sInf S) = 3/2000 := by
    refine le_antisymm ?_ mem.2
    have left : Tendsto (T.r k) (𝓝[<] (sInf S)) (𝓝 (T.r k (sInf S))) :=
      (T.cont k).continuousAt.continuousWithinAt
    refine le_of_tendsto left ?_
    filter_upwards [Ioo_mem_nhdsLT pos] with x hx
    exact (under x hx.1.le hx.2).le
  refine ⟨sInf S,pos,mem.1.2,eq,fun x h₀ h₁ => ?_⟩
  rcases h₁.lt_or_eq with l|e
  · exact (under x h₀ l).le
  · rw [e, eq]

theorem first_crossing {k : ℕ} {c : ℝ} (hc : 0 ≤ c) (h : 3/2000 ≤ T.r k c) :
    ∃ b, 0 < b ∧ b ≤ c ∧ T.r k b = 3/2000 ∧ ∀ x, 0 ≤ x → x ≤ b → T.r k x ≤ 3/2000 :=
  T.crossing_after hc (T.low k) h

theorem last_cold {k : ℕ} {a b : ℝ} (hab : a ≤ b) (ha : T.r k a ≤ 1/2000)
    (hb : T.r k b = 3/2000) :
    ∃ x, a ≤ x ∧ x ≤ b ∧ T.r k x = 1/2000 ∧ ∀ z, x ≤ z → z ≤ b → 1/2000 ≤ T.r k z := by
  let S : Set ℝ := Icc a b ∩ {x | T.r k x ≤ 1/2000}
  have cl : IsClosed S := isClosed_Icc.inter (isClosed_le (T.cont k) continuous_const)
  have bd : BddAbove S := ⟨b,fun x hx => hx.1.2⟩
  have mem : sSup S ∈ S := cl.csSup_mem ⟨a,⟨le_rfl,hab⟩,ha⟩ bd
  have above (z : ℝ) (h₁ : sSup S < z) (h₂ : z ≤ b) : 1/2000 < T.r k z := by
    by_contra! g
    exact (notMem_of_csSup_lt h₁ bd) ⟨⟨mem.1.1.trans h₁.le,h₂⟩,g⟩
  have lt : sSup S < b := by
    refine lt_of_le_of_ne mem.1.2 fun e => ?_
    have m : T.r k (sSup S) ≤ 1/2000 := mem.2
    rw [e, hb] at m
    norm_num at m
  have eq : T.r k (sSup S) = 1/2000 := by
    refine le_antisymm mem.2 ?_
    have right : Tendsto (T.r k) (𝓝[>] (sSup S)) (𝓝 (T.r k (sSup S))) :=
      (T.cont k).continuousAt.continuousWithinAt
    refine ge_of_tendsto right ?_
    filter_upwards [Ioo_mem_nhdsGT lt] with z hz
    exact (above z hz.1 hz.2.le).le
  refine ⟨sSup S,mem.1.1,mem.1.2,eq,fun z h₁ h₂ => ?_⟩
  rcases h₁.lt_or_eq with l|e
  · exact (above z l h₂).le
  · rw [← e, eq]

theorem cost {B : ℝ} {ρ : ℕ → ℝ} (pos : ∀ k, 0 < ρ k) (resp : T.Corridor B ρ) (m : ℕ) :
    ∀ c, 0 ≤ c → c ≤ B → 3/2000 ≤ T.r m c →
      ∑ k ∈ Finset.range m, 1/ρ (k+1) ≤ 1000 * c := by
  induction m with
  | zero =>
    intro c hc _ _
    simpa using hc
  | succ m ih =>
    intro c hc hB h
    obtain ⟨b,b₀,bc,eq,under⟩ := T.first_crossing hc h
    have prev : 3/2000 ≤ T.r m b := by
      by_contra! g
      have n := T.next m b g.le
      rw [eq] at n
      norm_num at n
    obtain ⟨a,a₀,ab,eq',_⟩ := T.first_crossing b₀.le prev
    have start := ih a a₀.le (ab.trans (bc.trans hB)) eq'.ge
    obtain ⟨x,ax,xb,ex,up⟩ := T.last_cold ab (T.next m a eq'.le) eq
    have r := resp (m+1) x b (a₀.le.trans ax) xb (bc.trans hB)
      fun z hz => ⟨up z hz.1 hz.2,under z (a₀.le.trans (ax.trans hz.1)) hz.2⟩
    rw [eq, ex] at r
    have wide : ρ (m+1) * (b-x) ≤ ρ (m+1) * (b-a) :=
      mul_le_mul_of_nonneg_left (by linarith only [ax]) (pos _).le
    have step : 1/ρ (m+1) ≤ 1000 * (b-a) := by
      rw [div_le_iff₀ (pos _)]
      linarith only [r,wide]
    rw [Finset.sum_range_succ]
    linarith only [start,step,bc]

theorem no_soft {B : ℝ} {ρ : ℕ → ℝ} (pos : ∀ k, 0 < ρ k) (div : ¬ Summable fun k => 1/ρ k)
    (resp : T.Corridor B ρ) {b : ℝ} (hb : b ∈ Icc 0 B) : T.Passes b := by
  by_contra no
  apply div
  rw [← summable_nat_add_iff 1]
  refine summable_of_sum_range_le (fun k => (one_div_pos.mpr (pos _)).le)
    fun m => T.cost pos resp m b hb.1 hb.2 ?_
  by_contra! h
  exact no ⟨m,h.le⟩

theorem no_soft_log {B C : ℝ} (hC : 0 < C) (resp : T.Corridor B fun k => C*(k+1))
    {b : ℝ} (hb : b ∈ Icc 0 B) : T.Passes b :=
  T.no_soft (fun k => by positivity) (not_summable_linear hC) resp hb

theorem length_bound {B C : ℝ} (hC : 0 < C) (resp : T.Corridor B fun _ => C)
    {b : ℝ} (hb : b ∈ Icc 0 B) {m : ℕ} (hm : 1000 * b * C < m) : T.r m b ≤ 3/2000 := by
  by_contra! h
  have s := T.cost (fun _ => hC) resp m b hb.1 hb.2 h.le
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one_div, div_le_iff₀ hC] at s
  linarith only [s,hm]

def Absorbs (B : ℝ) (Δ : ℕ → ℝ) : Prop :=
  ∀ k b δ, 0 ≤ b → 0 ≤ δ → δ ≤ Δ k → b + δ ≤ B → T.r k b ≤ 3/2000 →
    T.r (k+1) (b+δ) ≤ 3/2000

theorem absorbed {B : ℝ} {Δ : ℕ → ℝ} (nonneg : ∀ k, 0 ≤ Δ k) (h : T.Absorbs B Δ) (k : ℕ) :
    ∀ x, 0 ≤ x → x ≤ B → x ≤ ∑ j ∈ Finset.range k, Δ j → T.r k x ≤ 3/2000 := by
  induction k with
  | zero =>
    intro x h₀ _ h₁
    rw [Finset.sum_range_zero] at h₁
    rw [le_antisymm h₁ h₀]
    exact (T.low 0).le
  | succ k ih =>
    intro x h₀ hB h₁
    rw [Finset.sum_range_succ] at h₁
    by_cases c : x ≤ ∑ j ∈ Finset.range k, Δ j
    · exact (T.next k x (ih x h₀ hB c)).trans (by norm_num)
    · have c' : ∑ j ∈ Finset.range k, Δ j < x := not_le.mp c
      have s₀ : 0 ≤ ∑ j ∈ Finset.range k, Δ j := Finset.sum_nonneg fun j _ => nonneg j
      have base := ih _ s₀ (c'.le.trans hB) le_rfl
      have step := h k _ (x - ∑ j ∈ Finset.range k, Δ j) s₀ (by linarith only [c'])
        (by linarith only [h₁]) (by linarith only [hB]) base
      rwa [add_sub_cancel] at step

theorem absorbs_pass {B : ℝ} {Δ : ℕ → ℝ} (nonneg : ∀ k, 0 ≤ Δ k) (div : ¬ Summable Δ)
    (h : T.Absorbs B Δ) {b : ℝ} (hb : b ∈ Icc 0 B) : T.Passes b := by
  have lim := (not_summable_iff_tendsto_nat_atTop_of_nonneg nonneg).mp div
  obtain ⟨k,hk⟩ := (lim.eventually_ge_atTop b).exists
  exact ⟨k,T.absorbed nonneg h k b hb.1 hb.2 hk⟩

theorem Corridor.absorbs {B : ℝ} {ρ : ℕ → ℝ} (pos : ∀ k, 0 < ρ k) (resp : T.Corridor B ρ) :
    T.Absorbs B fun k => 1/(1000 * ρ (k+1)) := by
  intro k b δ hb hδ small hB pass
  have small : δ ≤ 1/(1000 * ρ (k+1)) := small
  have p := pos (k+1)
  rw [le_div_iff₀ (by positivity)] at small
  by_contra! over
  have cold := T.next k b pass
  obtain ⟨y,lt,yc,ey,under⟩ := T.crossing_after (k := k+1) (a := b) (c := b+δ)
    (by linarith only [hδ]) (cold.trans_lt (by norm_num)) over.le
  obtain ⟨x,bx,xy,ex,up⟩ := T.last_cold lt.le cold ey
  have r := resp (k+1) x y (hb.trans bx) xy (yc.trans hB)
    fun z hz => ⟨up z hz.1 hz.2,under z (bx.trans hz.1) hz.2⟩
  rw [ey, ex] at r
  have h₁ : ρ (k+1) * (y-x) ≤ ρ (k+1) * (y-b) :=
    mul_le_mul_of_nonneg_left (by linarith only [bx]) p.le
  have h₃ : ρ (k+1) * δ ≤ ρ (k+1) * (y-b) := by linarith only [r,h₁,small]
  have far := le_of_mul_le_mul_left h₃ p
  have yb : y = b + δ := by linarith only [far,yc]
  rw [yb] at ey
  exact absurd ey over.ne'

end Readings

def crossing (ρ : ℕ → ℝ) (k : ℕ) : ℝ := 3/2000 * ∑ j ∈ Finset.range k, 1/ρ j

theorem crossing_succ (ρ : ℕ → ℝ) (k : ℕ) :
    crossing ρ (k+1) = crossing ρ k + 3/2000 * (1/ρ k) := by
  unfold crossing
  rw [Finset.sum_range_succ]
  ring

theorem crossing_nonneg {ρ : ℕ → ℝ} (pos : ∀ k, 0 < ρ k) (k : ℕ) : 0 ≤ crossing ρ k :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ => (one_div_pos.mpr (pos j)).le)

def ramp (ρ : ℕ → ℝ) (pos : ∀ k, 0 < ρ k) : Readings where
  r k b := ρ k * max 0 (b - crossing ρ k)
  cont k := continuous_const.mul (continuous_const.max (continuous_id.sub continuous_const))
  low k := by
    have h : max 0 (0 - crossing ρ k) = 0 :=
      max_eq_left (by linarith only [crossing_nonneg pos k])
    rw [h, mul_zero]
    norm_num
  next k b h := by
    have hb : b ≤ crossing ρ (k+1) := by
      rw [crossing_succ]
      have m : ρ k * (b - crossing ρ k) ≤ 3/2000 :=
        (mul_le_mul_of_nonneg_left (le_max_right _ _) (pos k).le).trans h
      have e : 3/2000 * (1/ρ k) = 3/2000 / ρ k := by ring
      rw [e, ← sub_le_iff_le_add', le_div_iff₀ (pos k)]
      linarith only [m]
    have z : max 0 (b - crossing ρ (k+1)) = 0 := max_eq_left (by linarith only [hb])
    rw [z, mul_zero]
    norm_num

theorem ramp_response (ρ : ℕ → ℝ) (pos : ∀ k, 0 < ρ k) (k : ℕ) {x y : ℝ} (h : x ≤ y) :
    (ramp ρ pos).r k y - (ramp ρ pos).r k x ≤ ρ k * (y-x) := by
  change ρ k * max 0 (y - crossing ρ k) - ρ k * max 0 (x - crossing ρ k) ≤ ρ k * (y-x)
  rw [← mul_sub]
  refine mul_le_mul_of_nonneg_left ?_ (pos k).le
  have a : max 0 (y - crossing ρ k) ≤ max 0 (x - crossing ρ k) + (y-x) := by
    refine max_le ?_ ?_
    · linarith only [le_max_left 0 (x - crossing ρ k),h]
    · linarith only [le_max_right 0 (x - crossing ρ k)]
  linarith only [a]

theorem sharp (ρ : ℕ → ℝ) (pos : ∀ k, 0 < ρ k) (sum : Summable fun k => 1/ρ k) :
    ∃ c : ℝ, 0 < c ∧ (ramp ρ pos).Soft c ∧
      (∀ B, (ramp ρ pos).Corridor B ρ) ∧ ∀ b, 0 ≤ b → b < c → (ramp ρ pos).Passes b := by
  have term (k : ℕ) : 0 < 1/ρ k := one_div_pos.mpr (pos k)
  have tail (k : ℕ) : crossing ρ (k+1) < 3/2000 * ∑' j, 1/ρ j := by
    unfold crossing
    refine mul_lt_mul_of_pos_left ?_ (by norm_num)
    have s := sum.sum_add_tsum_nat_add (k+1)
    have t : 0 < ∑' j, 1/ρ (j+(k+1)) :=
      ((summable_nat_add_iff (k+1)).mpr sum).tsum_pos (fun j => (term _).le) 0 (term _)
    linarith only [s,t]
  refine ⟨3/2000 * ∑' j, 1/ρ j,?_,fun k => ?_,
    fun B k x y _ h _ _ => ramp_response ρ pos k h,fun b b₀ hb => ?_⟩
  · exact mul_pos (by norm_num) (sum.tsum_pos (fun j => (term j).le) 0 (term 0))
  · change 3/2000 < ρ k * max 0 (3/2000 * ∑' j, 1/ρ j - crossing ρ k)
    have t := tail k
    rw [crossing_succ] at t
    have g : 3/2000 * (1/ρ k) < 3/2000 * ∑' j, 1/ρ j - crossing ρ k := by linarith only [t]
    calc
      (3/2000:ℝ) = ρ k * (3/2000 * (1/ρ k)) := by
        have := (pos k).ne'
        field_simp
      _ < ρ k * (3/2000 * ∑' j, 1/ρ j - crossing ρ k) := mul_lt_mul_of_pos_left g (pos k)
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) (pos k).le
  · have lim : Tendsto (crossing ρ) atTop (𝓝 (3/2000 * ∑' j, 1/ρ j)) :=
      sum.hasSum.tendsto_sum_nat.const_mul _
    obtain ⟨k,hk⟩ := (lim.eventually (lt_mem_nhds hb)).exists
    refine ⟨k,?_⟩
    change ρ k * max 0 (b - crossing ρ k) ≤ 3/2000
    have z : max 0 (b - crossing ρ k) = 0 := max_eq_left (by linarith only [hk])
    rw [z, mul_zero]
    norm_num

section Gauge
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

def ofAction (A : Action G) (ν : Measure G) [IsProbabilityMeasure ν] [ν.IsInvInvariant]
    [ν.IsOpenPosMeasure] : Readings where
  r := reading A ν
  cont := reading_cont A
  low k := by
    rw [reading_zero]
    norm_num
  next _ _ h := reading_next A h

variable {ν : Measure G} [IsProbabilityMeasure ν] [ν.IsInvInvariant] [ν.IsOpenPosMeasure]
  (A : Action G)

theorem corridor_of_response {B : ℝ} {ρ : ℕ → ℝ} (h : Torus.Response A ν B ρ) :
    (ofAction A ν).Corridor B ρ :=
  fun k x y hx hxy hy hz => h k x y hx hxy hy fun z m => (hz z m).2

theorem passes_gauge {b : ℝ} (h : (ofAction A ν).Passes b) : b ∈ Torus.Passes A ν := by
  obtain ⟨k,hk⟩ := h
  exact ⟨rung k,rung_ge k,reading_test A hk⟩

theorem gauge_no_soft {B : ℝ} {ρ : ℕ → ℝ} (pos : ∀ k, 0 < ρ k)
    (div : ¬ Summable fun k => 1/ρ k) (resp : (ofAction A ν).Corridor B ρ) {b : ℝ}
    (hb : b ∈ Icc 0 B) : b ∈ Torus.Passes A ν :=
  passes_gauge A ((ofAction A ν).no_soft pos div resp hb)

theorem every_coupling {ρ : ℝ → ℕ → ℝ} (pos : ∀ B k, 0 < ρ B k)
    (div : ∀ B, ¬ Summable fun k => 1/ρ B k) (resp : ∀ B, (ofAction A ν).Corridor B (ρ B)) :
    ∀ c, 0 ≤ c → ∃ k, reading A ν k c ≤ 3/2000 :=
  fun c hc => (ofAction A ν).no_soft (pos c) (div c) (resp c) ⟨hc,le_rfl⟩

theorem calibration_diverges [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant] {A : Action G}
    (C : Calibration A ν) {ρ : ℝ → ℕ → ℝ} (pos : ∀ B k, 0 < ρ B k)
    (div : ∀ B, ¬ Summable fun k => 1/ρ B k) (resp : ∀ B, (ofAction A ν).Corridor B (ρ B)) :
    Tendsto C.b atTop atTop :=
  C.limit.mpr fun x hx => gauge_no_soft A (pos x) (div x) (resp x) ⟨hx,le_rfl⟩

theorem calibration_of_passes [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant] {A : Action G}
    (C : Calibration A ν) (all : ∀ c, 0 ≤ c → (ofAction A ν).Passes c) :
    Tendsto C.b atTop atTop :=
  C.limit.mpr fun x hx => passes_gauge A (all x hx)

theorem gauge_absorbs {B : ℝ} {Δ : ℕ → ℝ} (nonneg : ∀ k, 0 ≤ Δ k) (div : ¬ Summable Δ)
    (h : (ofAction A ν).Absorbs B Δ) {b : ℝ} (hb : b ∈ Icc 0 B) : b ∈ Torus.Passes A ν :=
  passes_gauge A ((ofAction A ν).absorbs_pass nonneg div h hb)

end Gauge
end YMMassGap.StripResponse
