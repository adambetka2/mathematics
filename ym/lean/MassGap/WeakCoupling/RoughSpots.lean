module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Finset

namespace YMMassGap.WeakCoupling.RoughSpots

variable {Ω V : Type*}

def factor (B : V → Set Ω) (θ K : ℝ) (v : V) (ω : Ω) : ℝ :=
  θ + K * (B v).indicator (fun _ => 1) ω

lemma prod_indicator_eq (B : V → Set Ω) (t : Finset V) (ω : Ω) :
    ∏ v ∈ t, (B v).indicator (fun _ => (1 : ℝ)) ω = (⋂ v ∈ t, B v).indicator (fun _ => 1) ω := by
  classical
  by_cases h : ω ∈ ⋂ v ∈ t, B v
  · rw [Set.indicator_of_mem h]
    exact Finset.prod_eq_one fun v hv => Set.indicator_of_mem (Set.mem_iInter₂.mp h v hv) _
  · rw [Set.indicator_of_notMem h]
    simp only [Set.mem_iInter, not_forall] at h
    obtain ⟨v, hv, hω⟩ := h
    exact Finset.prod_eq_zero hv (Set.indicator_of_notMem hω _)

lemma factor_nonneg {B : V → Set Ω} {θ K : ℝ} (hθ : 0 ≤ θ) (hK : 0 ≤ K) (v : V) (ω : Ω) :
    0 ≤ factor B θ K v ω :=
  add_nonneg hθ (mul_nonneg hK (Set.indicator_nonneg (fun _ _ => zero_le_one) _))

lemma factor_le {B : V → Set Ω} {θ K : ℝ} (hK : 0 ≤ K) (v : V) (ω : Ω) :
    factor B θ K v ω ≤ θ + K := by
  have h : (B v).indicator (fun _ => (1 : ℝ)) ω ≤ 1 := Set.indicator_le_self' (fun _ _ => zero_le_one) ω
  unfold factor; nlinarith

variable [MeasurableSpace Ω]

lemma integrable_prod {μ : Measure Ω} [IsFiniteMeasure μ] {B : V → Set Ω}
    (hB : ∀ v, MeasurableSet (B v)) {θ K : ℝ} (hθ : 0 ≤ θ) (hK : 0 ≤ K) (s : Finset V) :
    Integrable (fun ω => ∏ v ∈ s, factor B θ K v ω) μ := by
  refine Integrable.of_bound (C := (θ + K) ^ s.card) ?_ (Filter.Eventually.of_forall fun ω => ?_)
  · refine (Finset.measurable_fun_prod s fun v _ => ?_).aestronglyMeasurable
    exact measurable_const.add (measurable_const.mul (measurable_const.indicator (hB v)))
  · rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun v _ => factor_nonneg hθ hK v ω),
      ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun v _ => factor_nonneg hθ hK v ω) fun v _ => factor_le hK v ω

theorem mean_prod_le {μ : Measure Ω} [IsProbabilityMeasure μ] {B : V → Set Ω}
    (hB : ∀ v, MeasurableSet (B v)) {θ K ε : ℝ} (hθ : 0 ≤ θ) (hK : 0 ≤ K)
    (rare : ∀ A : Finset V, μ.real (⋂ v ∈ A, B v) ≤ ε ^ A.card) (s : Finset V) :
    ∫ ω, ∏ v ∈ s, factor B θ K v ω ∂μ ≤ (θ + K * ε) ^ s.card := by
  classical
  have expand : ∀ ω, ∏ v ∈ s, factor B θ K v ω =
      ∑ t ∈ s.powerset, K ^ t.card * θ ^ (s \ t).card *
        (⋂ v ∈ t, B v).indicator (fun _ => (1 : ℝ)) ω := by
    intro ω
    simp only [factor]
    rw [Finset.prod_congr rfl fun v _ => add_comm θ _, Finset.prod_add]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const, prod_indicator_eq]
    ring
  have meas : ∀ t : Finset V, MeasurableSet (⋂ v ∈ t, B v) := fun t =>
    Finset.measurableSet_biInter t fun v _ => hB v
  simp_rw [expand]
  rw [integral_finsetSum _ fun t _ => ((integrable_const (1 : ℝ)).indicator (meas t)).const_mul _]
  have total : (θ + K * ε) ^ s.card =
      ∑ t ∈ s.powerset, K ^ t.card * θ ^ (s \ t).card * ε ^ t.card := by
    rw [← Finset.prod_const, Finset.prod_congr rfl fun v _ => add_comm θ _, Finset.prod_add]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.prod_const, Finset.prod_const, mul_pow]
    ring
  rw [total]
  refine Finset.sum_le_sum fun t _ => ?_
  rw [integral_const_mul, integral_indicator (meas t)]
  simp only [integral_const, smul_eq_mul, mul_one]
  rw [measureReal_restrict_apply MeasurableSet.univ, Set.univ_inter]
  exact mul_le_mul_of_nonneg_left (rare t) (by positivity)

variable [DecidableEq V]

def chains (near : V → Finset V) : ℕ → V → Finset (List V)
  | 0, _ => {[]}
  | n + 1, x => (near x).biUnion fun z => (chains near n z).image (List.cons z)

lemma card_chains_le {near : V → Finset V} {D : ℕ} (hD : ∀ v, (near v).card ≤ D) (n : ℕ) (x : V) :
    (chains near n x).card ≤ D ^ n := by
  induction n generalizing x with
  | zero => simp [chains]
  | succ n ih =>
    refine Finset.card_biUnion_le.trans ?_
    refine (Finset.sum_le_sum fun z _ => Finset.card_image_le.trans (ih z)).trans ?_
    rw [Finset.sum_const, smul_eq_mul, pow_succ, mul_comm]
    exact Nat.mul_le_mul_left _ (hD x)

lemma length_of_mem_chains {near : V → Finset V} {n : ℕ} {x : V} {l : List V}
    (h : l ∈ chains near n x) : l.length = n := by
  induction n generalizing x l with
  | zero => simp_all [chains]
  | succ n ih =>
    obtain ⟨z, _, hz⟩ := Finset.mem_biUnion.mp h
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hz
    simp [ih hm]

def paths (near : V → Finset V) (n : ℕ) (x y : V) : Finset (List V) :=
  (chains near n x).filter fun l => (x :: l).Nodup ∧ (x :: l).getLast (List.cons_ne_nil x l) = y

def pathSum (near : V → Finset V) (B : V → Set Ω) (θ K : ℝ) (N : ℕ) (x y : V) (ω : Ω) : ℝ :=
  ∑ n ∈ range N, ∑ l ∈ paths near n x y, ∏ v ∈ l.toFinset, factor B θ K v ω

theorem mean_pathSum_le {μ : Measure Ω} [IsProbabilityMeasure μ] {near : V → Finset V} {B : V → Set Ω}
    (hB : ∀ v, MeasurableSet (B v)) {θ K ε : ℝ} (hθ : 0 ≤ θ) (hK : 0 ≤ K) (hε : 0 ≤ ε)
    (rare : ∀ A : Finset V, μ.real (⋂ v ∈ A, B v) ≤ ε ^ A.card)
    {D : ℕ} (hD : ∀ v, (near v).card ≤ D) (small : D * (θ + K * ε) < 1)
    {x y : V} {d : ℕ} (far : ∀ n < d, paths near n x y = ∅) (N : ℕ) :
    ∫ ω, pathSum near B θ K N x y ω ∂μ ≤ (D * (θ + K * ε)) ^ d / (1 - D * (θ + K * ε)) := by
  classical
  set q : ℝ := D * (θ + K * ε)
  have hq : 0 ≤ q := by positivity
  have level : ∀ n, ∫ ω, ∑ l ∈ paths near n x y, ∏ v ∈ l.toFinset, factor B θ K v ω ∂μ ≤
      if d ≤ n then q ^ n else 0 := by
    intro n
    rw [integral_finsetSum _ fun l _ => integrable_prod hB hθ hK _]
    split_ifs with hn
    · refine (Finset.sum_le_sum (g := fun _ => (θ + K * ε) ^ n) fun l hl => ?_).trans ?_
      · obtain ⟨hmem, hnodup, _⟩ := Finset.mem_filter.mp hl
        have hcard : l.toFinset.card = n := by
          rw [List.toFinset_card_of_nodup (List.nodup_cons.mp hnodup).2, length_of_mem_chains hmem]
        simpa [hcard] using mean_prod_le hB hθ hK rare l.toFinset
      · rw [Finset.sum_const, nsmul_eq_mul, mul_pow]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact_mod_cast (Finset.card_filter_le _ _).trans (card_chains_le hD n x)
    · rw [far n (not_le.mp hn)]; simp
  unfold pathSum
  rw [integral_finsetSum _ fun n _ => integrable_finsetSum _ fun l _ => integrable_prod hB hθ hK _]
  refine (Finset.sum_le_sum fun n _ => level n).trans ?_
  have nonneg : ∀ n, 0 ≤ if d ≤ n then q ^ n else 0 := fun n => by split_ifs <;> positivity
  have summable : Summable fun n => if d ≤ n then q ^ n else 0 :=
    Summable.of_nonneg_of_le nonneg (fun n => by split_ifs <;> [exact le_rfl; positivity])
      (summable_geometric_of_lt_one hq small)
  refine (summable.sum_le_tsum _ fun n _ => nonneg n).trans ?_
  rw [← summable.sum_add_tsum_nat_add d,
    Finset.sum_eq_zero fun n hn => ite_eq_right (not_le.mpr (Finset.mem_range.mp hn)), zero_add]
  simp only [le_add_iff_nonneg_left, zero_le, ite_true, pow_add]
  rw [tsum_mul_right, tsum_geometric_of_lt_one hq small, div_eq_inv_mul]

theorem mean_influence_le {μ : Measure Ω} [IsProbabilityMeasure μ] {near : V → Finset V} {B : V → Set Ω}
    (hB : ∀ v, MeasurableSet (B v)) {θ K ε : ℝ} (hθ : 0 ≤ θ) (hK : 0 ≤ K) (hε : 0 ≤ ε)
    (rare : ∀ A : Finset V, μ.real (⋂ v ∈ A, B v) ≤ ε ^ A.card)
    {D : ℕ} (hD : ∀ v, (near v).card ≤ D) (small : D * (θ + K * ε) < 1)
    {x y : V} {d : ℕ} (far : ∀ n < d, paths near n x y = ∅) {N : ℕ} {a : Ω → ℝ} (ha : Integrable a μ)
    (influence : ∀ ω, a ω ≤ pathSum near B θ K N x y ω) :
    ∫ ω, a ω ∂μ ≤ (D * (θ + K * ε)) ^ d / (1 - D * (θ + K * ε)) :=
  (integral_mono ha (integrable_finsetSum _ fun _ _ => integrable_finsetSum _ fun _ _ =>
    integrable_prod hB hθ hK _) influence).trans (mean_pathSum_le hB hθ hK hε rare hD small far N)

def walks (near : V → Finset V) (y : V) : ℕ → Finset V → V → Finset (List V)
  | 0, _, x => if x = y then {[]} else ∅
  | n + 1, S, x => if x = y then ∅ else
      ((near x).filter (· ∈ S)).biUnion fun z => (walks near y n (S.erase z) z).image (List.cons z)

omit [MeasurableSpace Ω] in
lemma walks_subset_paths {near : V → Finset V} {y : V} (n : ℕ) (S : Finset V) (x : V) (hx : x ∉ S) :
    ∀ l ∈ walks near y n S x, l ∈ paths near n x y ∧ ∀ v ∈ l, v ∈ S := by
  induction n generalizing S x with
  | zero =>
    intro l hl
    by_cases h : x = y
    · subst h
      simp only [walks, ite_true, mem_singleton] at hl
      subst hl
      simp [paths, chains]
    · simp [walks, h] at hl
  | succ n ih =>
    intro l hl
    by_cases h : x = y
    · simp [walks, h] at hl
    simp only [walks, h, ite_false, mem_biUnion, mem_filter, mem_image] at hl
    obtain ⟨z, ⟨hz, hzS⟩, m, hm, rfl⟩ := hl
    obtain ⟨hp, hv⟩ := ih (S.erase z) z (Finset.notMem_erase z S) m hm
    obtain ⟨hmem, hnd, hlast⟩ := Finset.mem_filter.mp hp
    have inS : ∀ v ∈ z :: m, v ∈ S := by
      intro v hv'
      rcases List.mem_cons.mp hv' with rfl | hv'
      · exact hzS
      · exact Finset.mem_of_mem_erase (hv v hv')
    refine ⟨Finset.mem_filter.mpr ⟨?_, ?_, ?_⟩, inS⟩
    · exact Finset.mem_biUnion.mpr ⟨z, hz, Finset.mem_image_of_mem _ hmem⟩
    · exact List.nodup_cons.mpr ⟨fun hxm => hx (inS x hxm), hnd⟩
    · rw [List.getLast_cons (List.cons_ne_nil z m)]; exact hlast

theorem influence_le_walks {near : V → Finset V} {y : V} {w : V → ℝ} (hw : ∀ v, 0 ≤ w v)
    {I : Finset V → V → ℝ} (top : ∀ S, I S y ≤ 1)
    (step : ∀ S x, x ∉ S → x ≠ y → I S x ≤ ∑ z ∈ (near x).filter (· ∈ S), w z * I (S.erase z) z) :
    ∀ (k : ℕ) (S : Finset V) (x : V), x ∉ S → S.card < k →
      I S x ≤ ∑ n ∈ range k, ∑ l ∈ walks near y n S x, ∏ v ∈ l.toFinset, w v := by
  intro k
  induction k with
  | zero => intro S x _ h; exact absurd h (Nat.not_lt_zero _)
  | succ k ih =>
    intro S x hx hS
    rw [Finset.sum_range_succ']
    have pos : ∀ n, 0 ≤ ∑ l ∈ walks near y n S x, ∏ v ∈ l.toFinset, w v := fun n =>
      Finset.sum_nonneg fun l _ => Finset.prod_nonneg fun v _ => hw v
    by_cases h : x = y
    · subst h
      have : ∑ l ∈ walks near x 0 S x, ∏ v ∈ l.toFinset, w v = 1 := by simp [walks]
      rw [this]
      linarith [top S, Finset.sum_nonneg fun n (_ : n ∈ range k) => pos (n + 1)]
    have zero : ∑ l ∈ walks near y 0 S x, ∏ v ∈ l.toFinset, w v = 0 := by simp [walks, h]
    rw [zero, add_zero]
    refine (step S x hx h).trans ?_
    have each : ∀ z ∈ (near x).filter (· ∈ S), w z * I (S.erase z) z ≤
        ∑ n ∈ range k, ∑ l ∈ (walks near y n (S.erase z) z).image (List.cons z), ∏ v ∈ l.toFinset, w v := by
      intro z hz
      have hzS : z ∈ S := (Finset.mem_filter.mp hz).2
      have hcard : (S.erase z).card < k := by
        have := Finset.card_erase_lt_of_mem hzS; omega
      refine (mul_le_mul_of_nonneg_left (ih (S.erase z) z (Finset.notMem_erase z S) hcard) (hw z)).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun n _ => ?_
      rw [Finset.mul_sum, Finset.sum_image fun a _ b _ hab => (List.cons.inj hab).2]
      refine Finset.sum_le_sum fun l hl => ?_
      have hzl : z ∉ l.toFinset := fun hmem => by
        have := (walks_subset_paths n (S.erase z) z (Finset.notMem_erase z S) l hl).2 z (List.mem_toFinset.mp hmem)
        exact Finset.notMem_erase z S this
      rw [List.toFinset_cons, Finset.prod_insert hzl]
    refine (Finset.sum_le_sum each).trans ?_
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun n _ => ?_
    simp only [walks, h, ite_false]
    refine (Finset.sum_biUnion ?_).symm.le
    intro a _ b _ hab
    refine Finset.disjoint_left.mpr fun l h1 h2 => hab ?_
    obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨m', _, e⟩ := Finset.mem_image.mp h2
    exact (List.cons.inj e).1.symm

theorem mean_decay {μ : Measure Ω} [IsProbabilityMeasure μ] {near : V → Finset V} {B : V → Set Ω}
    (hB : ∀ v, MeasurableSet (B v)) {θ K ε : ℝ} (hθ : 0 ≤ θ) (hK : 0 ≤ K) (hε : 0 ≤ ε)
    (rare : ∀ A : Finset V, μ.real (⋂ v ∈ A, B v) ≤ ε ^ A.card)
    {D : ℕ} (hD : ∀ v, (near v).card ≤ D) (small : D * (θ + K * ε) < 1)
    {x y : V} {d : ℕ} (far : ∀ n < d, paths near n x y = ∅)
    {I : Ω → Finset V → V → ℝ} (top : ∀ ω S, I ω S y ≤ 1)
    (step : ∀ ω S v, v ∉ S → v ≠ y →
      I ω S v ≤ ∑ z ∈ (near v).filter (· ∈ S), factor B θ K z ω * I ω (S.erase z) z)
    {S : Finset V} (hx : x ∉ S) (hI : Integrable (fun ω => I ω S x) μ) :
    ∫ ω, I ω S x ∂μ ≤ (D * (θ + K * ε)) ^ d / (1 - D * (θ + K * ε)) := by
  refine mean_influence_le hB hθ hK hε rare hD small far (N := S.card + 1) hI fun ω => ?_
  refine (influence_le_walks (fun v => factor_nonneg hθ hK v ω) (top ω) (step ω) (S.card + 1) S x hx
    (Nat.lt_succ_self _)).trans ?_
  refine Finset.sum_le_sum fun n _ => ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg (fun l hl => (walks_subset_paths n S x hx l hl).1)
    fun l _ _ => Finset.prod_nonneg fun v _ => factor_nonneg hθ hK v ω

theorem faces_threshold {θ K ε : ℝ} (h : θ + K * ε < 1 / 8) : ((8 : ℕ) : ℝ) * (θ + K * ε) < 1 := by
  push_cast; linarith

theorem plaquette_threshold {θ K ε : ℝ} (h : θ + K * ε < 1 / 32) : ((32 : ℕ) : ℝ) * (θ + K * ε) < 1 := by
  push_cast; linarith

theorem corners_threshold {θ K ε : ℝ} (h : θ + K * ε < 1 / 80) : ((80 : ℕ) : ℝ) * (θ + K * ε) < 1 := by
  push_cast; linarith

end YMMassGap.WeakCoupling.RoughSpots
