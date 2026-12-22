module

public import MassGap.StripResponse.Energy
public import MassGap.Torus.Continuation

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Real Topology Filter Metric
open Gromov.Quantum.ThermalScale YMMassGap.RigidityStep YMMassGap.Torus

namespace YMMassGap.StripResponse

namespace Readings
variable (T : Readings)

theorem later {k : ℕ} {b : ℝ} (h : T.r k b ≤ 3/2000) (j : ℕ) : T.r (k+1+j) b ≤ 1/2000 := by
  induction j with
  | zero => exact T.next k b h
  | succ j ih => exact T.next _ b (ih.trans (by norm_num))

def below (k : ℕ) : Set ℝ := {b | T.r k b < 3/2000}

theorem below_open (k : ℕ) : IsOpen (T.below k) := isOpen_lt (T.cont k) continuous_const

theorem below_mono : Monotone T.below := by
  refine monotone_nat_of_le_succ fun k b hb => ?_
  have h : T.r k b < 3/2000 := hb
  exact (T.next k b h.le).trans_lt (by norm_num)

theorem passes_eq : {b | T.Passes b} = ⋃ k, T.below k := by
  ext b
  rw [mem_iUnion]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨k+1,(T.next k b hk).trans_lt (by norm_num)⟩
  · rintro ⟨k,hk⟩
    have h : T.r k b < 3/2000 := hk
    exact ⟨k,h.le⟩

theorem passes_open : IsOpen {b | T.Passes b} := by
  rw [passes_eq]
  exact isOpen_iUnion T.below_open

theorem soft_closed : IsClosed {b | T.Soft b} := by
  have e : {b | T.Soft b} = {b | T.Passes b}ᶜ := by
    ext b
    exact T.soft_iff b
  rw [e]
  exact T.passes_open.isClosed_compl

theorem uniform {B : ℝ} (all : ∀ b ∈ Icc 0 B, T.Passes b) :
    ∃ K, ∀ k, K ≤ k → ∀ b ∈ Icc 0 B, T.r k b ≤ 1/2000 := by
  have cover : Icc 0 B ⊆ ⋃ k, T.below k := by
    rw [← passes_eq]
    exact all
  obtain ⟨K,hK⟩ := isCompact_Icc.elim_directed_cover T.below T.below_open cover
    (directed_of_isDirected_le T.below_mono)
  refine ⟨K+1,fun k hk b hb => ?_⟩
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk
  have h : T.r K b < 3/2000 := hK hb
  exact T.later h.le j

theorem corridor_of_passes {B : ℝ}
    (lip : ∀ k, ∃ C : ℝ, ∀ x y, 0 ≤ x → x ≤ y → y ≤ B → T.r k y - T.r k x ≤ C * (y-x))
    (all : ∀ b ∈ Icc 0 B, T.Passes b) :
    ∃ ρ : ℕ → ℝ, (∀ k, 0 < ρ k) ∧ (¬ Summable fun k => 1/ρ k) ∧ T.Corridor B ρ := by
  obtain ⟨K,cold⟩ := T.uniform all
  choose C hC using lip
  let ρ (k : ℕ) : ℝ := if k < K then |C k| + 1 else 1
  have late (k : ℕ) (hk : K ≤ k) : ρ k = 1 := ite_eq_right (not_lt.mpr hk)
  refine ⟨ρ,fun k => ?_,fun s => ?_,fun k x y hx hxy hy mid => ?_⟩
  · by_cases h : k < K
    · have e : ρ k = |C k| + 1 := ite_eq_left h
      rw [e]
      positivity
    · rw [late k (not_lt.mp h)]
      exact one_pos
  · have ev : (fun _ : ℕ => (1:ℝ)) =ᶠ[atTop] fun k => 1/ρ k := by
      filter_upwards [eventually_ge_atTop K] with k hk
      rw [late k hk, div_one]
    exact one_ne_zero (tendsto_nhds_unique (tendsto_const_nhds.congr' ev) s.tendsto_atTop_zero)
  · by_cases h : k < K
    · have e : ρ k = |C k| + 1 := ite_eq_left h
      have a := hC k x y hx hxy hy
      have b : C k * (y-x) ≤ (|C k| + 1) * (y-x) :=
        mul_le_mul_of_nonneg_right (by linarith only [le_abs_self (C k)]) (sub_nonneg.mpr hxy)
      rw [e]
      linarith only [a,b]
    · have c := cold k (not_lt.mp h) y ⟨hx.trans hxy,hy⟩
      have w := (mid x ⟨le_rfl,hxy⟩).1
      rw [late k (not_lt.mp h)]
      linarith only [c,w,hxy]

theorem corridor_iff {B : ℝ}
    (lip : ∀ k, ∃ C : ℝ, ∀ x y, 0 ≤ x → x ≤ y → y ≤ B → T.r k y - T.r k x ≤ C * (y-x)) :
    (∀ b ∈ Icc 0 B, T.Passes b) ↔
      ∃ ρ : ℕ → ℝ, (∀ k, 0 < ρ k) ∧ (¬ Summable fun k => 1/ρ k) ∧ T.Corridor B ρ := by
  refine ⟨T.corridor_of_passes lip,?_⟩
  rintro ⟨ρ,pos,div,resp⟩ b hb
  exact T.no_soft pos div resp hb

theorem absorbs_of_passes {B : ℝ} (all : ∀ b ∈ Icc 0 B, T.Passes b) :
    ∃ Δ : ℕ → ℝ, (∀ k, 0 ≤ Δ k) ∧ (¬ Summable Δ) ∧ T.Absorbs B Δ := by
  obtain ⟨K,cold⟩ := T.uniform all
  let Δ (k : ℕ) : ℝ := if k < K then 0 else 1
  have late (k : ℕ) (hk : K ≤ k) : Δ k = 1 := ite_eq_right (not_lt.mpr hk)
  refine ⟨Δ,fun k => ?_,fun s => ?_,fun k b δ hb hδ small hB pass => ?_⟩
  · by_cases h : k < K
    · have e : Δ k = 0 := ite_eq_left h
      rw [e]
    · rw [late k (not_lt.mp h)]
      exact zero_le_one
  · have ev : (fun _ : ℕ => (1:ℝ)) =ᶠ[atTop] Δ := by
      filter_upwards [eventually_ge_atTop K] with k hk
      rw [late k hk]
    exact one_ne_zero (tendsto_nhds_unique (tendsto_const_nhds.congr' ev) s.tendsto_atTop_zero)
  · by_cases h : k < K
    · have e : Δ k = 0 := ite_eq_left h
      rw [e] at small
      rw [le_antisymm small hδ, add_zero]
      exact (T.next k b pass).trans (by norm_num)
    · exact (cold (k+1) ((not_lt.mp h).trans k.le_succ) (b+δ)
        ⟨by linarith only [hb,hδ],hB⟩).trans (by norm_num)

theorem absorbs_iff {B : ℝ} : (∀ b ∈ Icc 0 B, T.Passes b) ↔
    ∃ Δ : ℕ → ℝ, (∀ k, 0 ≤ Δ k) ∧ (¬ Summable Δ) ∧ T.Absorbs B Δ := by
  refine ⟨T.absorbs_of_passes,?_⟩
  rintro ⟨Δ,nonneg,div,h⟩ b hb
  exact T.absorbs_pass nonneg div h hb

theorem critical {c : ℝ} (hc : 0 ≤ c) (soft : T.Soft c) :
    ∃ β, 0 < β ∧ β ≤ c ∧ T.Soft β ∧ ∀ b, 0 ≤ b → b < β → T.Passes b := by
  let S : Set ℝ := Ici 0 ∩ {b | T.Soft b}
  have cl : IsClosed S := isClosed_Ici.inter T.soft_closed
  have bd : BddBelow S := ⟨0,fun x hx => hx.1⟩
  have mem : sInf S ∈ S := cl.csInf_mem ⟨c,hc,soft⟩ bd
  have s : T.Soft (sInf S) := mem.2
  refine ⟨sInf S,lt_of_le_of_ne mem.1 fun e => ?_,csInf_le bd ⟨hc,soft⟩,s,fun b b₀ hb => ?_⟩
  · rw [← e] at s
    exact absurd (T.low 0) (not_lt.mpr (s 0).le)
  · by_contra no
    exact notMem_of_lt_csInf hb bd ⟨b₀,(T.soft_iff b).mpr no⟩

theorem crossings {c : ℝ} (hc : 0 ≤ c) (soft : T.Soft c) :
    ∃ x y : ℕ → ℝ, (∀ k, 0 < x k ∧ x k < y k ∧ y k ≤ x (k+1) ∧ y k ≤ c) ∧
      (∀ k, T.r (k+1) (x k) = 1/2000 ∧ T.r (k+1) (y k) = 3/2000) ∧
      (∀ k, ∀ z ∈ Icc (x k) (y k), 1/2000 ≤ T.r (k+1) z ∧ T.r (k+1) z ≤ 3/2000) ∧
      ∀ m, ∑ k ∈ Finset.range m, (y k - x k) ≤ c := by
  choose b pos le eq low using fun k => T.first_crossing hc (soft k).le
  have step (k : ℕ) : b k ≤ b (k+1) := by
    by_contra! h
    have n := T.next k _ (low k _ (pos (k+1)).le h.le)
    rw [eq (k+1)] at n
    norm_num at n
  choose x lo hi ex up using fun k =>
    T.last_cold (step k) (T.next k _ (eq k).le) (eq (k+1))
  refine ⟨x,fun k => b (k+1),fun k => ⟨(pos k).trans_le (lo k),?_,lo (k+1),le (k+1)⟩,
    fun k => ⟨ex k,eq (k+1)⟩,
    fun k z hz => ⟨up k z hz.1 hz.2,low (k+1) z ((pos k).le.trans ((lo k).trans hz.1)) hz.2⟩,
    fun m => ?_⟩
  · refine lt_of_le_of_ne (hi k) fun e => ?_
    have h := ex k
    rw [e, eq (k+1)] at h
    norm_num at h
  · have t : ∑ k ∈ Finset.range m, (b (k+1) - x k) ≤ ∑ k ∈ Finset.range m, (b (k+1) - b k) :=
      Finset.sum_le_sum fun k _ => by linarith only [lo k]
    rw [Finset.sum_range_sub] at t
    linarith only [t,le m,pos 0]

end Readings

section Gauge
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {ν : Measure G} [IsProbabilityMeasure ν] [ν.IsInvInvariant] [ν.IsOpenPosMeasure]
  (A : Action G)

theorem passes_iff (b : ℝ) : b ∈ Torus.Passes A ν ↔ (ofAction A ν).Passes b := by
  refine ⟨?_,passes_gauge A⟩
  rintro ⟨t,ht,test⟩
  have thin := ((ThermalBridge.fade_limit ht).comp rung_nat).const_mul 1094
  rw [mul_zero] at thin
  obtain ⟨k,h₁,h₂⟩ := ((thin.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 3/2000))).and
    (rung_nat.eventually_ge_atTop (3*t))).exists
  exact ⟨k,((ThermalBridge.pressure_fade (exists_tori (ν := ν) (A.at b)).some ht test h₂).2).trans
    h₁⟩

omit [T2Space G] [ν.IsInvInvariant] [ν.IsOpenPosMeasure] in

theorem reading_lipschitz {M : ℝ} (hM : A.Bound M) (k : ℕ) (x y : ℝ) :
    |reading A ν k x - reading A ν k y| ≤ 2 * load M (rung (k+1)) * |x-y| := by
  have next : rung (k+1) = 3*rung k := by unfold rung; ring
  have s := torus_lipschitz (ν := ν) (Action.none G) A hM x y
    (2*rung k) (2*rung k) (2*rung k) (2*rung k)
  have l := torus_lipschitz (ν := ν) (Action.none G) A hM x y
    (2*(3*rung k)) (2*(3*rung k)) (2*(3*rung k)) (2*(3*rung k))
  have v₁ : ((2*rung k*(2*rung k)*(2*rung k)*(2*rung k) : ℕ) : ℝ) = 16 * (rung k:ℝ)^4 := by
    push_cast
    ring
  have v₂ : ((2*(3*rung k)*(2*(3*rung k))*(2*(3*rung k))*(2*(3*rung k)) : ℕ) : ℝ) =
      1296 * (rung k:ℝ)^4 := by
    push_cast
    ring
  have L : load M (rung (k+1)) = 12 * M * (1296 * (rung k:ℝ)^4) := by
    unfold load
    rw [next]
    push_cast
    ring
  rw [v₁] at s
  rw [v₂] at l
  have e : reading A ν k x - reading A ν k y =
      81 * (log (torus ((Action.none G).along A x) ν (2*rung k) (2*rung k) (2*rung k) (2*rung k)) -
        log (torus ((Action.none G).along A y) ν (2*rung k) (2*rung k) (2*rung k) (2*rung k))) -
      (log (torus ((Action.none G).along A x) ν (2*(3*rung k)) (2*(3*rung k)) (2*(3*rung k))
          (2*(3*rung k))) -
        log (torus ((Action.none G).along A y) ν (2*(3*rung k)) (2*(3*rung k)) (2*(3*rung k))
          (2*(3*rung k)))) := by
    unfold Torus.reading ThermalBridge.pressure ThermalBridge.cube table Action.at
    ring
  rw [e, L]
  obtain ⟨s₁,s₂⟩ := abs_le.mp s
  obtain ⟨l₁,l₂⟩ := abs_le.mp l
  rw [abs_le]
  constructor
  · linarith only [s₁,s₂,l₁,l₂]
  · linarith only [s₁,s₂,l₁,l₂]

theorem gauge_corridor_iff {B : ℝ} : (∀ b ∈ Icc 0 B, b ∈ Torus.Passes A ν) ↔
    ∃ ρ : ℕ → ℝ, (∀ k, 0 < ρ k) ∧ (¬ Summable fun k => 1/ρ k) ∧
      (ofAction A ν).Corridor B ρ := by
  obtain ⟨M,_,hM⟩ := A.bounded
  have lip (k : ℕ) : ∃ C : ℝ, ∀ x y, 0 ≤ x → x ≤ y → y ≤ B →
      (ofAction A ν).r k y - (ofAction A ν).r k x ≤ C * (y-x) := by
    refine ⟨2 * load M (rung (k+1)),fun x y _ hxy _ => ?_⟩
    have h := reading_lipschitz (ν := ν) A hM k y x
    rw [abs_of_nonneg (sub_nonneg.mpr hxy)] at h
    exact (le_abs_self _).trans h
  rw [← (ofAction A ν).corridor_iff lip]
  exact forall₂_congr fun b _ => passes_iff A b

theorem gauge_absorbs_iff {B : ℝ} : (∀ b ∈ Icc 0 B, b ∈ Torus.Passes A ν) ↔
    ∃ Δ : ℕ → ℝ, (∀ k, 0 ≤ Δ k) ∧ (¬ Summable Δ) ∧ (ofAction A ν).Absorbs B Δ := by
  rw [← (ofAction A ν).absorbs_iff]
  exact forall₂_congr fun b _ => passes_iff A b

theorem gauge_energy_iff {B : ℝ} : (∀ b ∈ Icc 0 B, b ∈ Torus.Passes A ν) ↔
    ∃ ρ : ℕ → ℝ, (∀ k, 0 < ρ k) ∧ (¬ Summable fun k => 1/ρ k) ∧
      ∀ k (z : ℝ), 0 ≤ z → z ≤ B → 1/2000 < reading A ν k z → reading A ν k z ≤ 3/2000 →
        meanEnergy A ν (rung (k+1)) z - 81 * meanEnergy A ν (rung k) z ≤ ρ k := by
  constructor
  · intro all
    obtain ⟨M,M1,hM⟩ := A.bounded
    have M0 : 0 ≤ M := zero_le_one.trans M1
    obtain ⟨K,cold⟩ := (ofAction A ν).uniform fun b hb => (passes_iff A b).mp (all b hb)
    let ρ (k : ℕ) : ℝ := if k < K then 2 * load M (rung (k+1)) + 1 else 1
    have late (k : ℕ) (hk : K ≤ k) : ρ k = 1 := ite_eq_right (not_lt.mpr hk)
    have load0 (n : ℕ) : 0 ≤ load M n := by
      unfold load
      positivity
    refine ⟨ρ,fun k => ?_,fun s => ?_,fun k z hz hB lo hi => ?_⟩
    · by_cases h : k < K
      · have e : ρ k = 2 * load M (rung (k+1)) + 1 := ite_eq_left h
        rw [e]
        linarith only [load0 (rung (k+1))]
      · rw [late k (not_lt.mp h)]
        exact one_pos
    · have ev : (fun _ : ℕ => (1:ℝ)) =ᶠ[atTop] fun k => 1/ρ k := by
        filter_upwards [eventually_ge_atTop K] with k hk
        rw [late k hk, div_one]
      exact one_ne_zero
        (tendsto_nhds_unique (tendsto_const_nhds.congr' ev) s.tendsto_atTop_zero)
    · by_cases h : k < K
      · have e : ρ k = 2 * load M (rung (k+1)) + 1 := ite_eq_left h
        have next : rung (k+1) = 3*rung k := by unfold rung; ring
        have L' : load M (rung (k+1)) = 81 * load M (rung k) := by
          unfold load
          rw [next]
          push_cast
          ring
        have a₁ := abs_le.mp (meanEnergy_abs (ν := ν) A hM (rung (k+1)) z)
        have a₂ := abs_le.mp (meanEnergy_abs (ν := ν) A hM (rung k) z)
        rw [e]
        linarith only [a₁.2,a₂.1,L']
      · have c : reading A ν k z ≤ 1/2000 := cold k (not_lt.mp h) z ⟨hz,hB⟩
        exact absurd lo (not_lt.mpr c)
  · rintro ⟨ρ,pos,div,marginal⟩ b hb
    exact energy_no_soft A pos div marginal hb

theorem soft_response {c : ℝ} (hc : 0 ≤ c) (soft : ∀ k, 3/2000 < reading A ν k c) :
    ∃ z : ℕ → ℝ, (∀ k, 0 < z k ∧ z k < z (k+1) ∧ z k < c) ∧
      (∀ k, 1/2000 ≤ reading A ν (k+1) (z k) ∧ reading A ν (k+1) (z k) ≤ 3/2000) ∧
      (∀ k, 0 < meanEnergy A ν (rung (k+2)) (z k) - 81 * meanEnergy A ν (rung (k+1)) (z k)) ∧
      ∀ m, ∑ k ∈ Finset.range m,
        1/(meanEnergy A ν (rung (k+2)) (z k) - 81 * meanEnergy A ν (rung (k+1)) (z k)) ≤
          1000 * c := by
  obtain ⟨x,y,ord,val,mid,len⟩ := (ofAction A ν).crossings hc soft
  have mvt (k : ℕ) : ∃ z ∈ Ioo (x k) (y k),
      meanEnergy A ν (rung (k+2)) z - 81 * meanEnergy A ν (rung (k+1)) z =
        (reading A ν (k+1) (y k) - reading A ν (k+1) (x k)) / (y k - x k) :=
    exists_hasDerivAt_eq_slope (reading A ν (k+1))
      (fun z => meanEnergy A ν (rung (k+2)) z - 81 * meanEnergy A ν (rung (k+1)) z)
      (ord k).2.1 (reading_cont A (k+1)).continuousOn fun z _ => reading_deriv A (k+1) z
  choose z hz slope using mvt
  have value (k : ℕ) :
      meanEnergy A ν (rung (k+2)) (z k) - 81 * meanEnergy A ν (rung (k+1)) (z k) =
        1/1000 / (y k - x k) := by
    have v : reading A ν (k+1) (x k) = 1/2000 ∧ reading A ν (k+1) (y k) = 3/2000 := val k
    rw [slope k, v.1, v.2]
    norm_num
  refine ⟨z,fun k => ⟨(ord k).1.trans (hz k).1,
      ((hz k).2.trans_le (ord k).2.2.1).trans (hz (k+1)).1,(hz k).2.trans_le (ord k).2.2.2⟩,
    fun k => mid k (z k) ⟨(hz k).1.le,(hz k).2.le⟩,fun k => ?_,fun m => ?_⟩
  · rw [value]
    exact div_pos (by norm_num) (sub_pos.mpr (ord k).2.1)
  · have e (k : ℕ) :
        1/(meanEnergy A ν (rung (k+2)) (z k) - 81 * meanEnergy A ν (rung (k+1)) (z k)) =
          1000 * (y k - x k) := by
      rw [value, one_div_div]
      ring
    simp only [e]
    rw [← Finset.mul_sum]
    linarith only [len m]

end Gauge
end YMMassGap.StripResponse
