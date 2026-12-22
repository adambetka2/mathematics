module

public import MassGap.WeakCoupling.WindowCut

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

open scoped BigOperators
open Set Filter Topology Real Finset MeasureTheory
open YMMassGap YMMassGap.ScaleAnomaly YMMassGap.ScaleAnomaly.CoarseFlux

namespace YMMassGap.WeakCoupling

section Circle

def sineLevel (n : ℕ) (m r : ℤ) : ℝ := Real.sin (π * (4 * (m + 1) - r) / (4 * n))

def sineProfile (n : ℕ) (m r : ℤ) : ℝ := if m < n then √(2 / n) * sineLevel n m r else 0

def sineEdge (n N : ℕ) (a q : ℤ) : ℝ := sineProfile n ((a - q / 4) % N) (q % 4)

lemma sineLevel_nonneg {n : ℕ} (hn : 2 ≤ n) {m r : ℤ} (m0 : 0 ≤ m) (mn : m < n) (r0 : 0 ≤ r)
    (r4 : r ≤ 4) : 0 ≤ sineLevel n m r := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have a : (0 : ℝ) ≤ 4 * (m + 1) - r := by exact_mod_cast (by omega : 0 ≤ 4 * (m + 1) - r)
  have b : 4 * ((m : ℝ) + 1) - r ≤ 4 * n := by exact_mod_cast (by omega : 4 * (m + 1) - r ≤ 4 * n)
  refine Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) ?_
  rw [div_le_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left b Real.pi_pos.le

lemma sineProfile_nonneg {n : ℕ} (hn : 2 ≤ n) {m r : ℤ} (m0 : 0 ≤ m) (r0 : 0 ≤ r) (r4 : r ≤ 4) :
    0 ≤ sineProfile n m r := by
  unfold sineProfile
  split_ifs with h
  · exact mul_nonneg (Real.sqrt_nonneg _) (sineLevel_nonneg hn m0 h r0 r4)
  · exact le_rfl

lemma sineEdge_nonneg {n N : ℕ} (hn : 2 ≤ n) (hN : n ≤ N) (a q : ℤ) : 0 ≤ sineEdge n N a q :=
  sineProfile_nonneg hn (Int.emod_nonneg _ (by omega)) (by omega) (by omega)

lemma sineEdge_period (n N : ℕ) (a q k : ℤ) : sineEdge n N a (q + 4 * (N * k)) = sineEdge n N a q := by
  unfold sineEdge
  have e1 : (q + 4 * (N * k)) / 4 = q / 4 + N * k := by omega
  have e2 : (q + 4 * (N * k)) % 4 = q % 4 := by omega
  rw [e1, e2, ← sub_sub, Int.sub_mul_emod_self_left]

lemma sum_circle {N : ℕ} (hN : 0 < N) (b : ℤ) (F : ℤ → ℝ) :
    ∑ k ∈ Finset.range N, F (((k : ℤ) - b) % N) = ∑ m ∈ Finset.range N, F m := by
  have pos : (0 : ℤ) < N := by exact_mod_cast hN
  have back : ∀ z : ℤ, (((z % N).toNat : ℕ) : ℤ) = z % N := fun z =>
    Int.toNat_of_nonneg (Int.emod_nonneg _ pos.ne')
  have low : ∀ z : ℤ, (z % N).toNat < N := fun z => by
    have h := Int.emod_lt_of_pos z pos
    have k := back z
    omega
  refine Finset.sum_nbij' (fun k => (((k : ℤ) - b) % N).toNat) (fun m => (((m : ℤ) + b) % N).toNat)
    (fun k _ => Finset.mem_range.mpr (low _)) (fun m _ => Finset.mem_range.mpr (low _))
    (fun k hk => ?_) (fun m hm => ?_) fun k _ => by rw [back]
  · have small : (k : ℤ) % N = k := Int.emod_eq_of_lt (by omega)
      (by exact_mod_cast Finset.mem_range.mp hk)
    have e : ((k - b) % N + b) % N = (k : ℤ) := by
      rw [Int.emod_add_emod, sub_add_cancel, small]
    rw [back, e]
    rfl
  · have small : (m : ℤ) % N = m := Int.emod_eq_of_lt (by omega)
      (by exact_mod_cast Finset.mem_range.mp hm)
    have e : ((m + b) % N - b) % N = (m : ℤ) := by
      rw [Int.emod_sub_emod, add_sub_cancel_right, small]
    rw [back, e]
    rfl

lemma sum_cos_circle {n : ℕ} (hn : 2 ≤ n) (α : ℝ) :
    ∑ m ∈ Finset.range n, Real.cos (α + 2 * π * m / n) = 0 := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have n2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have pos : 0 < Real.sin (π / n) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by
    rw [div_lt_iff₀ n0]
    nlinarith [Real.pi_pos])
  have tele := Finset.sum_range_sub (fun m : ℕ => Real.sin (α + π * (2 * m - 1) / n)) n
  have each : ∀ m : ℕ, Real.sin (α + π * (2 * ((m + 1 : ℕ) : ℝ) - 1) / n) -
      Real.sin (α + π * (2 * (m : ℝ) - 1) / n) =
      2 * Real.sin (π / n) * Real.cos (α + 2 * π * m / n) := fun m => by
    have e1 : α + π * (2 * ((m + 1 : ℕ) : ℝ) - 1) / n = (α + 2 * π * m / n) + π / n := by
      push_cast; field_simp; ring
    have e2 : α + π * (2 * (m : ℝ) - 1) / n = (α + 2 * π * m / n) - π / n := by field_simp; ring
    rw [e1, e2, Real.sin_add, Real.sin_sub]
    ring
  simp_rw [each] at tele
  rw [← Finset.mul_sum] at tele
  have ends : Real.sin (α + π * (2 * (n : ℝ) - 1) / n) =
      Real.sin (α + π * (2 * ((0 : ℕ) : ℝ) - 1) / n) := by
    have e : α + π * (2 * (n : ℝ) - 1) / n = (α + π * (2 * ((0 : ℕ) : ℝ) - 1) / n) + 2 * π := by
      push_cast; field_simp; ring
    rw [e, Real.sin_add_two_pi]
  rw [ends, sub_self] at tele
  exact (mul_eq_zero.mp tele).resolve_left (by positivity)

lemma sum_sineLevel {n : ℕ} (hn : 2 ≤ n) (r r' : ℤ) :
    ∑ m ∈ Finset.range n, 2 / (n : ℝ) * (sineLevel n m r * sineLevel n m r') =
      Real.cos (π * (r - r') / (4 * n)) := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have each : ∀ m : ℕ, 2 / (n : ℝ) * (sineLevel n m r * sineLevel n m r') =
      1 / n * Real.cos (π * (r - r') / (4 * n)) -
        1 / n * Real.cos (π * (8 - r - r') / (4 * n) + 2 * π * m / n) := fun m => by
    unfold sineLevel
    have e1 : π * (r - r') / (4 * n) = π * (4 * (((m : ℕ) : ℤ) + 1) - r') / (4 * n) -
        π * (4 * (((m : ℕ) : ℤ) + 1) - r) / (4 * n) := by push_cast; ring
    have e2 : π * (8 - r - r') / (4 * n) + 2 * π * m / n =
        π * (4 * (((m : ℕ) : ℤ) + 1) - r') / (4 * n) + π * (4 * (((m : ℕ) : ℤ) + 1) - r) / (4 * n) := by
      push_cast; field_simp; ring
    rw [e1, e2, Real.cos_sub, Real.cos_add]
    ring
  have gone : ∑ m ∈ Finset.range n, 1 / (n : ℝ) *
      Real.cos (π * (8 - r - r') / (4 * n) + 2 * π * m / n) = 0 := by
    rw [← Finset.mul_sum, sum_cos_circle hn, mul_zero]
  simp_rw [each]
  rw [Finset.sum_sub_distrib, gone, sub_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp

lemma sum_below {n N : ℕ} (hN : n ≤ N) (F : ℕ → ℝ) :
    ∑ m ∈ Finset.range N, (if (m : ℤ) < n then F m else 0) = ∑ m ∈ Finset.range n, F m := by
  rw [← Finset.sum_filter]
  refine Finset.sum_congr (Finset.ext fun m => ?_) fun _ _ => rfl
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

lemma profile_pair (n : ℕ) {m m' r r' : ℤ} (h : m < n) (h' : m' < n) :
    sineProfile n m r * sineProfile n m' r' = 2 / (n : ℝ) * (sineLevel n m r * sineLevel n m' r') := by
  unfold sineProfile
  rw [ite_eq_left h, ite_eq_left h', mul_mul_mul_comm, Real.mul_self_sqrt (by positivity)]

lemma edge_same {n N : ℕ} (hn : 2 ≤ n) (hN : n ≤ N) {q q' : ℤ} (h : q' / 4 = q / 4) :
    ∑ k ∈ Finset.range N, sineEdge n N k q * sineEdge n N k q' =
      Real.cos (π * (q - q') / (4 * n)) := by
  unfold sineEdge
  rw [h, sum_circle (by omega) (q / 4) fun m => sineProfile n m (q % 4) * sineProfile n m (q' % 4)]
  have each : ∀ m : ℕ, sineProfile n m (q % 4) * sineProfile n m (q' % 4) =
      if (m : ℤ) < n then 2 / (n : ℝ) * (sineLevel n m (q % 4) * sineLevel n m (q' % 4)) else 0 := by
    intro m
    split_ifs with low
    · exact profile_pair n low low
    · unfold sineProfile
      rw [ite_eq_right low, zero_mul]
  simp_rw [each]
  rw [sum_below hN fun m => 2 / (n : ℝ) * (sineLevel n m (q % 4) * sineLevel n m (q' % 4)),
    sum_sineLevel hn]
  have e : ((q % 4 : ℤ) : ℝ) - (q' % 4 : ℤ) = q - q' := by
    exact_mod_cast (by omega : q % 4 - q' % 4 = q - q')
  rw [e]

lemma edge_next {n N : ℕ} (hn : 2 ≤ n) (hN : n ≤ N) {q q' : ℤ} (h : q' / 4 = q / 4 + 1) :
    Real.cos (π * (q - q') / (4 * n)) ≤ ∑ k ∈ Finset.range N, sineEdge n N k q * sineEdge n N k q' := by
  have pos : (0 : ℤ) < N := by omega
  unfold sineEdge
  have moved : ∀ k : ℕ, ((k : ℤ) - q' / 4) % N = (((k : ℤ) - q / 4) % N - 1) % N := fun k => by
    rw [Int.emod_sub_emod, h, sub_sub]
  simp_rw [moved]
  rw [sum_circle (by omega) (q / 4) fun m =>
    sineProfile n m (q % 4) * sineProfile n ((m - 1) % N) (q' % 4)]
  have level : ∀ m : ℤ, sineLevel n (m - 1) (q' % 4) = sineLevel n m (q' % 4 + 4) := fun m => by
    unfold sineLevel
    push_cast
    ring_nf
  have e : ((q % 4 : ℤ) : ℝ) - ((q' % 4 + 4 : ℤ) : ℝ) = q - q' := by
    exact_mod_cast (by omega : q % 4 - (q' % 4 + 4) = q - q')
  rw [← e, ← sum_sineLevel hn, ← sum_below hN]
  refine Finset.sum_le_sum fun m hm => ?_
  have whole : 0 ≤ sineProfile n m (q % 4) * sineProfile n (((m : ℤ) - 1) % N) (q' % 4) :=
    mul_nonneg (sineProfile_nonneg hn (by omega) (by omega) (by omega))
      (sineProfile_nonneg hn (Int.emod_nonneg _ pos.ne') (by omega) (by omega))
  split_ifs with low
  · rcases Nat.eq_zero_or_pos m with z | p
    · subst z
      refine le_trans ?_ whole
      have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have first := sineLevel_nonneg hn (m := ((0 : ℕ) : ℤ)) (r := q % 4) (by omega) low (by omega)
        (by omega)
      have last : sineLevel n ((0 : ℕ) : ℤ) (q' % 4 + 4) ≤ 0 := by
        have r0 : (0 : ℝ) ≤ ((q' % 4 : ℤ) : ℝ) := by exact_mod_cast (by omega : 0 ≤ q' % 4)
        have r4 : ((q' % 4 : ℤ) : ℝ) ≤ 4 * n := by exact_mod_cast (by omega : q' % 4 ≤ 4 * n)
        have flip : sineLevel n ((0 : ℕ) : ℤ) (q' % 4 + 4) =
            -Real.sin (π * ((q' % 4 : ℤ) : ℝ) / (4 * n)) := by
          unfold sineLevel
          rw [← Real.sin_neg]
          push_cast
          ring_nf
        rw [flip, neg_nonpos]
        refine Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) ?_
        rw [div_le_iff₀ (by positivity)]
        exact mul_le_mul_of_nonneg_left r4 Real.pi_pos.le
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (mul_nonpos_of_nonneg_of_nonpos first last)
    · have small : ((m : ℤ) - 1) % N = m - 1 := Int.emod_eq_of_lt (by omega) (by omega)
      rw [small, profile_pair n low (by omega), level]
  · exact whole

theorem edge_overlap {n N : ℕ} (hn : 2 ≤ n) (hN : n ≤ N) {q q' : ℤ} (h : |q - q'| ≤ 4) :
    Real.cos (π * (q - q') / (4 * n)) ≤ ∑ k ∈ Finset.range N, sineEdge n N k q * sineEdge n N k q' := by
  have b := abs_le.mp h
  rcases (by omega : q' / 4 = q / 4 ∨ q' / 4 = q / 4 + 1 ∨ q / 4 = q' / 4 + 1) with e | e | e
  · exact (edge_same hn hN e).ge
  · exact edge_next hn hN e
  · have k := edge_next hn hN e
    simp_rw [mul_comm (sineEdge n N _ q')] at k
    have flip : π * ((q : ℝ) - q') / (4 * n) = -(π * ((q' : ℝ) - q) / (4 * n)) := by ring
    rwa [flip, Real.cos_neg]

lemma edge_one {n N : ℕ} (hn : 2 ≤ n) (hN : n ≤ N) (q : ℤ) :
    ∑ k ∈ Finset.range N, sineEdge n N k q * sineEdge n N k q = 1 := by
  rw [edge_same hn hN rfl]
  simp

lemma edge_overlap_le {n N : ℕ} (hn : 2 ≤ n) (hN : n ≤ N) (q q' : ℤ) :
    ∑ k ∈ Finset.range N, sineEdge n N k q * sineEdge n N k q' ≤ 1 := by
  have h1 := edge_one hn hN q
  have h2 := edge_one hn hN q'
  have h3 : ∑ k ∈ Finset.range N, sineEdge n N k q * sineEdge n N k q' ≤
      ∑ k ∈ Finset.range N, (1 / 2 * (sineEdge n N k q * sineEdge n N k q) +
        1 / 2 * (sineEdge n N k q' * sineEdge n N k q')) :=
    Finset.sum_le_sum fun k _ => by nlinarith [sq_nonneg (sineEdge n N k q - sineEdge n N k q')]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h1, h2] at h3
  linarith

lemma edge_gap {n N : ℕ} (hn : 2 ≤ n) (hN : n ≤ N) {q q' : ℤ} (h : |q - q'| ≤ 4) :
    1 - ∑ k ∈ Finset.range N, sineEdge n N k q * sineEdge n N k q' ≤
      π ^ 2 / (32 * (n : ℝ) ^ 2) * ((q - q' : ℤ) : ℝ) ^ 2 := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have a := edge_overlap hn hN h
  have b := Real.one_sub_sq_div_two_le_cos (x := π * (q - q') / (4 * n))
  have e : (π * ((q : ℝ) - q') / (4 * n)) ^ 2 / 2 =
      π ^ 2 / (32 * (n : ℝ) ^ 2) * ((q - q' : ℤ) : ℝ) ^ 2 := by
    push_cast; field_simp; ring
  linarith

end Circle

variable {L T : ℕ} [NeZero L] [NeZero T]

def siteSpot (x : Site4 L T) : Fin 4 → ℤ := ![x.1.val, x.2.1.val, x.2.2.1.val, x.2.2.2.val]

def coarseSide (L T : ℕ) : Fin 4 → ℕ := ![L, L, L, T]

def linkSpot (X : Fin 4 → ℤ) (μ ν : Fin 4) : ℤ :=
  if ν = μ then (if ∀ κ, κ ≠ μ → X κ % 2 = 0 then 4 * (X μ / 2) + 2 else 2 * X μ + 1) else 2 * X ν

def sineWindow (n : ℕ) (a : Site4 L T) (e : Link4 (2 * L) (2 * T)) : ℝ :=
  ∏ ν, sineEdge n (coarseSide L T ν) (siteSpot a ν) (linkSpot (siteSpot e.1) e.2 ν)

lemma linkSpot_double (X K : Fin 4 → ℤ) (μ ν : Fin 4) :
    linkSpot (fun κ => X κ + 2 * K κ) μ ν = linkSpot X μ ν + 4 * K ν := by
  unfold linkSpot
  have parity : (∀ κ, κ ≠ μ → (X κ + 2 * K κ) % 2 = 0) ↔ ∀ κ, κ ≠ μ → X κ % 2 = 0 :=
    forall_congr' fun κ => imp_congr_right fun _ => by omega
  simp only [parity]
  split_ifs with h1 h2
  · subst h1; omega
  · subst h1; omega
  · omega

lemma linkSpot_near (X : Fin 4 → ℤ) (μ ν : Fin 4) :
    2 * X ν ≤ linkSpot X μ ν ∧ linkSpot X μ ν ≤ 2 * X ν + 2 := by
  unfold linkSpot
  split_ifs with h1 h2
  · subst h1; omega
  · subst h1; omega
  · omega

def IsLift (X : Fin 4 → ℤ) (x : Site4 (2 * L) (2 * T)) : Prop :=
  ∀ ν, ∃ k : ℤ, X ν = siteSpot x ν + 2 * (coarseSide L T ν * k)

lemma lift_self (x : Site4 (2 * L) (2 * T)) : IsLift (siteSpot x) x :=
  fun ν => ⟨0, by simp⟩

def nudge (μ : Fin 4) (d : ℤ) (X : Fin 4 → ℤ) : Fin 4 → ℤ := fun ν => X ν + if ν = μ then d else 0

lemma spot_succ {N : ℕ} [NeZero N] (a : Fin (2 * N)) :
    ∃ k : ℤ, ((finSuccMod a).val : ℤ) = a.val + 1 + 2 * (N * k) := by
  refine ⟨-(((a.val + 1) / (2 * N) : ℕ) : ℤ), ?_⟩
  change (((a.val + 1) % (2 * N) : ℕ) : ℤ) = _
  have h := Nat.div_add_mod (a.val + 1) (2 * N)
  have k : ((2 * N * ((a.val + 1) / (2 * N)) + (a.val + 1) % (2 * N) : ℕ) : ℤ) = ((a.val + 1 : ℕ) : ℤ) := by
    exact_mod_cast h
  push_cast at k ⊢
  linarith

lemma spot_step (x : Site4 (2 * L) (2 * T)) (μ ν : Fin 4) :
    ∃ k : ℤ, siteSpot (stepSite4 x μ) ν = nudge μ 1 (siteSpot x) ν + 2 * (coarseSide L T ν * k) := by
  obtain ⟨x0, x1, x2, x3⟩ := x
  fin_cases μ <;> fin_cases ν <;>
    simp only [siteSpot, stepSite4, coarseSide, nudge] <;>
    first
    | (simp; done)
    | simpa using spot_succ _

lemma lift_step {X : Fin 4 → ℤ} {x : Site4 (2 * L) (2 * T)} (h : IsLift X x) (μ : Fin 4) :
    IsLift (nudge μ 1 X) (stepSite4 x μ) := by
  intro ν
  obtain ⟨k, hk⟩ := h ν
  obtain ⟨l, hl⟩ := spot_step x μ ν
  refine ⟨k - l, ?_⟩
  unfold nudge at hl ⊢
  rw [hl, hk]
  ring

lemma lift_back {X : Fin 4 → ℤ} {x : Site4 (2 * L) (2 * T)} (h : IsLift X x) (μ : Fin 4) :
    IsLift (nudge μ (-1) X) (backSite4 x μ) := by
  intro ν
  obtain ⟨k, hk⟩ := h ν
  obtain ⟨l, hl⟩ := spot_step (backSite4 x μ) μ ν
  rw [stepSite4_backSite4] at hl
  refine ⟨k + l, ?_⟩
  unfold nudge at hl ⊢
  rw [hk, hl]
  split_ifs <;> ring

lemma lift_even {X : Fin 4 → ℤ} {x : Site4 (2 * L) (2 * T)} (h : IsLift X x) :
    (∀ ν, X ν % 2 = 0) ↔ x ∈ corners L T := by
  have even : (∀ ν, X ν % 2 = 0) ↔ ∀ ν, siteSpot x ν % 2 = 0 := forall_congr' fun ν => by
    obtain ⟨k, hk⟩ := h ν
    omega
  rw [even]
  unfold corners
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · intro e
    obtain ⟨x0, x1, x2, x3⟩ := x
    have e0 : (x0.val : ℤ) % 2 = 0 := e 0
    have e1 : (x1.val : ℤ) % 2 = 0 := e 1
    have e2 : (x2.val : ℤ) % 2 = 0 := e 2
    have e3 : (x3.val : ℤ) % 2 = 0 := e 3
    refine ⟨(⟨x0.val / 2, by omega⟩, ⟨x1.val / 2, by omega⟩, ⟨x2.val / 2, by omega⟩,
      ⟨x3.val / 2, by omega⟩), ?_⟩
    unfold liftCorner4
    refine Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Fin.ext ?_))) <;>
      dsimp only <;> omega
  · rintro ⟨y, rfl⟩ ν
    fin_cases ν <;> simp [siteSpot, liftCorner4]

lemma window_lift (n : ℕ) (a : Site4 L T) {X : Fin 4 → ℤ} {x : Site4 (2 * L) (2 * T)}
    (h : IsLift X x) (μ : Fin 4) : sineWindow n a (x, μ) =
      ∏ ν, sineEdge n (coarseSide L T ν) (siteSpot a ν) (linkSpot X μ ν) := by
  choose k hk using h
  have e : X = fun ν => siteSpot x ν + 2 * (coarseSide L T ν * k ν) := funext hk
  unfold sineWindow
  refine Finset.prod_congr rfl fun ν _ => ?_
  rw [e, linkSpot_double (siteSpot x) (fun ν => coarseSide L T ν * k ν), sineEdge_period]

lemma sum_site_prod (G : Fin 4 → ℤ → ℝ) : ∑ a : Site4 L T, ∏ ν, G ν (siteSpot a ν) =
    ∏ ν, ∑ k ∈ Finset.range (coarseSide L T ν), G ν k := by
  rw [Fin.prod_univ_four]
  change _ = (∑ k ∈ Finset.range L, G 0 k) * (∑ k ∈ Finset.range L, G 1 k) *
    (∑ k ∈ Finset.range L, G 2 k) * ∑ k ∈ Finset.range T, G 3 k
  rw [Finset.sum_range, Finset.sum_range, Finset.sum_range, Finset.sum_range, mul_assoc, mul_assoc,
    Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a0 _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a1 _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a2 _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a3 _ => ?_
  rw [Fin.prod_univ_four]
  change G 0 a0.val * G 1 a1.val * G 2 a2.val * G 3 a3.val = _
  ring

theorem sineWindow_overlap (n : ℕ) {X X' : Fin 4 → ℤ} {x x' : Site4 (2 * L) (2 * T)}
    (h : IsLift X x) (h' : IsLift X' x') (μ μ' : Fin 4) :
    windowOverlap (sineWindow (L := L) (T := T) n) (x, μ) (x', μ') =
      ∏ ν, ∑ k ∈ Finset.range (coarseSide L T ν), sineEdge n (coarseSide L T ν) k (linkSpot X μ ν) *
        sineEdge n (coarseSide L T ν) k (linkSpot X' μ' ν) := by
  unfold windowOverlap
  simp_rw [window_lift n _ h μ, window_lift n _ h' μ', ← Finset.prod_mul_distrib]
  exact sum_site_prod fun ν k => sineEdge n (coarseSide L T ν) k (linkSpot X μ ν) *
    sineEdge n (coarseSide L T ν) k (linkSpot X' μ' ν)

lemma side_large {n : ℕ} (hL : n ≤ L) (hT : n ≤ T) (ν : Fin 4) : n ≤ coarseSide L T ν := by
  fin_cases ν
  exacts [hL, hL, hL, hT]

theorem sineWindow_one {n : ℕ} (hn : 2 ≤ n) (hL : n ≤ L) (hT : n ≤ T)
    (e : Link4 (2 * L) (2 * T)) : ∑ a : Site4 L T, sineWindow n a e ^ 2 = 1 := by
  have h := sineWindow_overlap (L := L) (T := T) n (lift_self e.1) (lift_self e.1) e.2 e.2
  simp_rw [edge_one hn (side_large hL hT _), Finset.prod_const_one] at h
  rw [← h]
  exact Finset.sum_congr rfl fun a _ => sq _

theorem sineWindow_paired (n : ℕ) (a : Site4 L T) (c : Link4 L T) :
    sineWindow n a (liftCorner4 c.1, c.2) = sineWindow n a (far c) := by
  have h := lift_self (L := L) (T := T) (liftCorner4 c.1)
  have even := (lift_even h).mpr (Finset.mem_image_of_mem _ (Finset.mem_univ c.1))
  unfold far
  rw [window_lift n a h c.2, window_lift n a (lift_step h c.2) c.2]
  refine Finset.prod_congr rfl fun ν _ => congrArg _ ?_
  have even' : ∀ κ, κ ≠ c.2 → nudge c.2 1 (siteSpot (liftCorner4 c.1)) κ % 2 = 0 := fun κ ne => by
    unfold nudge
    rw [ite_eq_right ne, add_zero]
    exact even κ
  have same : nudge c.2 1 (siteSpot (liftCorner4 c.1)) c.2 = siteSpot (liftCorner4 c.1) c.2 + 1 := by
    simp [nudge]
  unfold linkSpot
  rw [ite_eq_left (fun κ _ => even κ), ite_eq_left even', same]
  have p := even c.2
  split_ifs with k
  · omega
  · unfold nudge
    rw [ite_eq_right k, add_zero]

def spotGap (X : Fin 4 → ℤ) (μ : Fin 4) (X' : Fin 4 → ℤ) (μ' : Fin 4) : ℤ :=
  ∑ ν, (linkSpot X μ ν - linkSpot X' μ' ν) ^ 2

lemma prod_gap {ρ : Fin 4 → ℝ} (r0 : ∀ ν, 0 ≤ ρ ν) (r1 : ∀ ν, ρ ν ≤ 1) :
    1 - ∏ ν, ρ ν ≤ ∑ ν, (1 - ρ ν) := by
  rw [Fin.prod_univ_four, Fin.sum_univ_four]
  have two : ∀ {x y : ℝ}, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      1 - x * y ≤ (1 - x) + (1 - y) ∧ 0 ≤ x * y ∧ x * y ≤ 1 := fun x0 x1 y0 y1 =>
    ⟨by nlinarith, mul_nonneg x0 y0, by nlinarith⟩
  obtain ⟨a1, a2, a3⟩ := two (r0 0) (r1 0) (r0 1) (r1 1)
  obtain ⟨b1, b2, b3⟩ := two a2 a3 (r0 2) (r1 2)
  obtain ⟨c1, _, _⟩ := two b2 b3 (r0 3) (r1 3)
  linarith

theorem sineWindow_gap {n : ℕ} (hn : 2 ≤ n) (hL : n ≤ L) (hT : n ≤ T) {X X' : Fin 4 → ℤ}
    {x x' : Site4 (2 * L) (2 * T)} (h : IsLift X x) (h' : IsLift X' x')
    (close : ∀ ν, |X ν - X' ν| ≤ 1) (μ μ' : Fin 4) :
    1 - windowOverlap (sineWindow (L := L) (T := T) n) (x, μ) (x', μ') ≤
      π ^ 2 / (32 * (n : ℝ) ^ 2) * spotGap X μ X' μ' := by
  rw [sineWindow_overlap n h h' μ μ']
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Fin 4 → ℝ, ∀ ν, ρ ν = ∑ k ∈ Finset.range (coarseSide L T ν),
    sineEdge n (coarseSide L T ν) k (linkSpot X μ ν) *
      sineEdge n (coarseSide L T ν) k (linkSpot X' μ' ν) := ⟨_, fun _ => rfl⟩
  have r0 : ∀ ν, 0 ≤ ρ ν := fun ν => by
    rw [hρ]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (sineEdge_nonneg hn (side_large hL hT ν) _ _)
      (sineEdge_nonneg hn (side_large hL hT ν) _ _)
  have r1 : ∀ ν, ρ ν ≤ 1 := fun ν => by
    rw [hρ]
    exact edge_overlap_le hn (side_large hL hT ν) _ _
  simp_rw [← hρ]
  refine (prod_gap r0 r1).trans ?_
  unfold spotGap
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun ν _ => ?_
  have near : |linkSpot X μ ν - linkSpot X' μ' ν| ≤ 4 := by
    have a := linkSpot_near X μ ν
    have b := linkSpot_near X' μ' ν
    have c := abs_le.mp (close ν)
    rw [abs_le]
    constructor <;> omega
  have g := edge_gap hn (side_large hL hT ν) near
  rw [← hρ] at g
  push_cast at g
  exact g

end YMMassGap.WeakCoupling
