module

public import MassGap.Torus.Bulk
public import MassGap.Torus.Plaquette
public import Mathlib.Analysis.PSeries

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Real Topology Filter
open Gromov.Quantum.ThermalScale YMMassGap.RigidityStep

namespace YMMassGap.Torus

def rung (k : ℕ) : ℕ := 3*3^k

theorem rung_ge (k : ℕ) : 3 ≤ rung k := Nat.le_mul_of_pos_right _ (by positivity)

section Ladder
variable {G : Type} [Group G] [TopologicalSpace G]

def reading [MeasurableSpace G] (A : Action G) (ν : Measure G) (k : ℕ) (b : ℝ) : ℝ :=
  ThermalBridge.pressure (table (A.at b) ν) (rung k)

variable [MeasurableSpace G] {ν : Measure G} [IsProbabilityMeasure ν] (A : Action G)

theorem reading_zero (k : ℕ) : reading A ν k 0 = 0 := by
  have z (a b c t : ℕ) : table (A.at 0) ν a b c t = 0 := by
    unfold table torus part
    simp [energy_at]
  unfold reading ThermalBridge.pressure ThermalBridge.cube
  simp [z]

variable [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [BorelSpace G]

theorem reading_cont (k : ℕ) : Continuous (reading A ν k) := by
  obtain ⟨M,_,hM⟩ := A.bounded
  have side (a b c t : ℕ) : Continuous fun b' => log (torus (A.at b') ν a b c t) := by
    refine continuous_iff_continuousAt.mpr fun b' => ?_
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    have lim : Tendsto (fun x : ℝ => |x-b'| * (12 * M * (a*b*c*t : ℕ))) (𝓝 b') (𝓝 0) := by
      have h : Continuous (fun x : ℝ => |x-b'| * (12 * M * (a*b*c*t : ℕ))) := by fun_prop
      simpa using h.tendsto b'
    exact squeeze_zero (fun _ => norm_nonneg _)
      (fun x => torus_lipschitz (ν := ν) _ A hM x b' a b c t) lim
  exact (continuous_const.mul (side _ _ _ _)).sub (side _ _ _ _)

variable [T2Space G] [ν.IsInvInvariant] [ν.IsOpenPosMeasure]

theorem reading_next {k : ℕ} {b : ℝ} (h : reading A ν k b ≤ 3/2000) :
    reading A ν (k+1) b ≤ 1/2000 := by
  have i := ThermalBridge.reserve (exists_tori (ν := ν) (A.at b)).some (rung_ge k) h
  rwa [show 3*rung k = rung (k+1) by unfold rung; ring] at i

theorem reading_test {k : ℕ} {b : ℝ} (h : reading A ν k b ≤ 3/2000) :
    Test (table (A.at b) ν) (rung k) :=
  ThermalBridge.test (exists_tori (ν := ν) (A.at b)).some (rung_ge k) h

omit [T2Space G] [ν.IsInvInvariant] [ν.IsOpenPosMeasure] in

theorem first_crossing {k : ℕ} {c : ℝ} (hc : 0 ≤ c) (h : 3/2000 ≤ reading A ν k c) :
    ∃ b, 0 < b ∧ b ≤ c ∧ reading A ν k b = 3/2000 ∧
      ∀ x, 0 ≤ x → x ≤ b → reading A ν k x ≤ 3/2000 := by
  let S : Set ℝ := Ici 0 ∩ {x | 3/2000 ≤ reading A ν k x}
  have cl : IsClosed S :=
    isClosed_Ici.inter (isClosed_le continuous_const (reading_cont A k))
  have bd : BddBelow S := ⟨0,fun x hx => hx.1⟩
  have mem : sInf S ∈ S := cl.csInf_mem ⟨c,hc,h⟩ bd
  have low (x : ℝ) (h₀ : 0 ≤ x) (h₁ : x < sInf S) : reading A ν k x < 3/2000 := by
    by_contra! g
    exact (notMem_of_lt_csInf h₁ bd) ⟨h₀,g⟩
  have pos : 0 < sInf S := by
    refine lt_of_le_of_ne mem.1 fun e => ?_
    have m : 3/2000 ≤ reading A ν k (sInf S) := mem.2
    rw [← e, reading_zero] at m
    norm_num at m
  have eq : reading A ν k (sInf S) = 3/2000 := by
    refine le_antisymm ?_ mem.2
    have left : Tendsto (reading A ν k) (𝓝[<] (sInf S)) (𝓝 (reading A ν k (sInf S))) :=
      (reading_cont A k).continuousAt.continuousWithinAt
    refine le_of_tendsto left ?_
    filter_upwards [Ioo_mem_nhdsLT pos] with x hx
    exact (low x hx.1.le hx.2).le
  refine ⟨sInf S,pos,csInf_le bd ⟨hc,h⟩,eq,fun x h₀ h₁ => ?_⟩
  rcases h₁.lt_or_eq with l|e
  · exact (low x h₀ l).le
  · rw [e, eq]

theorem ladder {c : ℝ} (hc : 0 ≤ c) (soft : ∀ k, 3/2000 < reading A ν k c) :
    ∃ b : ℕ → ℝ, 0 < b 0 ∧ (∀ k, b k < b (k+1)) ∧ (∀ k, b k < c) ∧
      (∀ k, reading A ν k (b k) = 3/2000) ∧
      ∀ k, Test (table (A.at (b k)) ν) (rung k) := by
  choose b pos le eq low using fun k => first_crossing A hc (soft k).le
  have lt (k : ℕ) : b k < c := lt_of_le_of_ne (le k) fun e => by
    have h := soft k
    rw [← e, eq k] at h
    exact lt_irrefl _ h
  refine ⟨b,pos 0,fun k => ?_,lt,eq,fun k => reading_test A (eq k).le⟩
  by_contra! h
  have n := reading_next A (low k _ (pos (k+1)).le h)
  rw [eq (k+1)] at n
  norm_num at n

def Response (A : Action G) (ν : Measure G) (B : ℝ) (ρ : ℕ → ℝ) : Prop :=
  ∀ k x y, 0 ≤ x → x ≤ y → y ≤ B → (∀ z ∈ Icc x y, reading A ν k z ≤ 3/2000) →
    reading A ν k y - reading A ν k x ≤ ρ k * (y-x)

theorem ladder_cost {B : ℝ} {ρ : ℕ → ℝ} (pos : ∀ k, 0 < ρ k) (resp : Response A ν B ρ) (m : ℕ) :
    ∀ c, 0 ≤ c → c ≤ B → 3/2000 ≤ reading A ν m c →
      ∑ k ∈ Finset.range m, 1/ρ (k+1) ≤ 1000 * c := by
  induction m with
  | zero =>
    intro c hc _ _
    simpa using hc
  | succ m ih =>
    intro c hc hB h
    obtain ⟨b,b₀,bc,eq,low⟩ := first_crossing A hc h
    have prev : 3/2000 ≤ reading A ν m b := by
      by_contra! g
      have n := reading_next A g.le
      rw [eq] at n
      norm_num at n
    obtain ⟨a,a₀,ab,eq',_⟩ := first_crossing A b₀.le prev
    have start := ih a a₀.le (ab.trans (bc.trans hB)) eq'.ge
    have small := reading_next A eq'.le
    have r := resp (m+1) a b a₀.le ab (bc.trans hB) fun z hz => low z (a₀.le.trans hz.1) hz.2
    rw [eq] at r
    have step : 1/ρ (m+1) ≤ 1000 * (b-a) := by
      rw [div_le_iff₀ (pos _)]
      linarith only [r,small]
    rw [Finset.sum_range_succ]
    linarith only [start,step,bc]

theorem no_soft {B : ℝ} {ρ : ℕ → ℝ} (pos : ∀ k, 0 < ρ k) (div : ¬ Summable fun k => 1/ρ k)
    (resp : Response A ν B ρ) {b : ℝ} (hb : b ∈ Icc 0 B) : b ∈ Passes A ν := by
  by_contra no
  apply div
  rw [← summable_nat_add_iff 1]
  refine summable_of_sum_range_le (fun k => (one_div_pos.mpr (pos _)).le)
    fun m => ladder_cost A pos resp m b hb.1 hb.2 ?_
  by_contra! h
  exact no ⟨rung m,rung_ge m,reading_test A h.le⟩

theorem no_soft_log {B C : ℝ} (hC : 0 < C) (resp : Response A ν B fun k => C*(k+1))
    {b : ℝ} (hb : b ∈ Icc 0 B) : b ∈ Passes A ν := by
  refine no_soft A (fun k => by positivity) ?_ resp hb
  intro h
  have g := h.mul_left C
  have e : (fun k : ℕ => C * (1/(C*((k:ℝ)+1)))) = fun k : ℕ => 1/((k:ℝ)+1) := by
    funext k
    field_simp
  rw [e] at g
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).mp (by exact_mod_cast g))

theorem length_bound {B C : ℝ} (hC : 0 < C) (resp : Response A ν B fun _ => C)
    {b : ℝ} (hb : b ∈ Icc 0 B) {m : ℕ} (hm : 1000 * b * C < m) :
    Test (table (A.at b) ν) (rung m) := by
  refine reading_test A ?_
  by_contra! h
  have s := ladder_cost A (fun _ => hC) resp m b hb.1 hb.2 h.le
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one_div, div_le_iff₀ hC] at s
  linarith only [s,hm]

end Ladder

open ThermalBridge.Wilson in
theorem su2_reading (k : ℕ) (b : ℝ) : reading (su2 1) su2Haar k b = P (2*rung k) b := by
  have e : table ((su2 1).at b) su2Haar = table (su2 b) su2Haar := by
    funext x y z t
    unfold table torus part
    congr 2
    funext U
    rw [energy_at]
    congr 2
    unfold energy
    have l (c : ℝ) : (∑ p, ∑ i, (su2 c).link (U (p,i))) = 0 :=
      Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => rfl
    rw [l, l, add_zero, add_zero, mul_div_assoc', Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    change b * (1 * _) = b * _
    rw [one_mul]
  unfold reading
  rw [e]
  exact matches_pressure (table_matches b) (rung_ge k)

open ThermalBridge.Wilson in

theorem su2_no_soft {B C : ℝ} (hC : 0 < C)
    (marginal : ∀ k : ℕ, ∀ z ∈ Icc 0 B, P (2*rung k) z ≤ 3/2000 →
      response (2*rung k) z ≤ C*(k+1)) {b : ℝ} (hb : b ∈ Icc 0 B) :
    ∃ t : ℕ, 3 ≤ t ∧ ∀ n : ℕ, 3*t ≤ n →
      ∃ w L, Level (links su2Haar (Cube (2*n) (2*n) (2*n) × Fin 3))
        (slab ((su2 1).at b) su2Haar (shift₃ (2*n) (2*n) (2*n)) (2*t)) w L ∧
        ∀ u, Continuous u → Gromov.Quantum.ThermalScale.dot (links su2Haar _) w u = 0 →
          Growth (signal (links su2Haar _)
            (slab ((su2 1).at b) su2Haar (shift₃ (2*n) (2*n) (2*n)) (2*t)) L u) gain := by
  refine Rigid.gap (no_soft_log (su2 1) hC ?_ hb)
  intro k x y hx hxy hy low
  rw [su2_reading, su2_reading]
  refine Convex.image_sub_le_mul_sub_of_deriv_le (convex_Icc x y)
    (fun z _ => (P_deriv _ z).continuousAt.continuousWithinAt)
    (fun z _ => (P_deriv _ z).differentiableAt.differentiableWithinAt) (fun z hz => ?_)
    x (left_mem_Icc.mpr hxy) y (right_mem_Icc.mpr hxy) hxy
  rw [interior_Icc] at hz
  rw [(P_deriv _ z).deriv]
  have l := low z (Ioo_subset_Icc_self hz)
  rw [su2_reading] at l
  exact marginal k z ⟨hx.trans hz.1.le,hz.2.le.trans hy⟩ l

end YMMassGap.Torus
