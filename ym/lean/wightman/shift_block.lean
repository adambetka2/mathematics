import ShiftStress

/-!
# Detecting the stress response in a spatial block

Bessel's inequality for finitely many disjoint translates turns a single
squared overlap into spatial translation loss. The boost estimate and the
construction of a Wilson trial are explicit inputs to the edge theorem.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open YangMills YangMills.Wilson YangMills.Reconstruction Filter Finset
open scoped Topology InnerProductSpace

namespace YMMassGap.Shift.OpenAI.Ward
open TubeWave

section Detection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : ℕ} {a : ℝ} {x y : E} {z : ℕ → E}

private theorem block_budget (orth : Orthonormal ℝ (fun i : Fin (K+1) => z i))
    (v : E) {m : ℕ} (hm : m ≤ K+1) :
    ∑ i ∈ range m, ⟪z i,v⟫_ℝ ^ 2 ≤ ‖v‖ ^ 2 := by
  have b := orth.sum_inner_products_le (s:=univ) v
  simp only [Real.norm_eq_abs, sq_abs] at b
  refine le_trans (b := ∑ i ∈ range (K+1), ⟪z i,v⟫_ℝ ^ 2) ?_ ?_
  · exact sum_le_sum_of_subset_of_nonneg (range_mono hm) (fun _ _ _ => sq_nonneg _)
  · rw [← Fin.sum_univ_eq_sum_range (fun i => ⟪z i,v⟫_ℝ ^ 2)]
    exact b

/-- A trial explaining a fraction a + 1/K of the squared norm forces
a relative translation loss of at least a². Only K+1 translates are used. -/
theorem block_loss (hk : 0 < K) (ha : 0 < a) (same : ‖y‖ = ‖x‖)
    (orth : Orthonormal ℝ (fun i : Fin (K+1) => z i))
    (move : ∀ i < K, ⟪z i,y⟫_ℝ = ⟪z (i+1),x⟫_ℝ)
    (hit : (a + 1 / K) * ‖x‖ ^ 2 ≤ ⟪z 0,x⟫_ℝ ^ 2) :
    a ^ 2 * ‖x‖ ^ 2 ≤ ‖x-y‖ ^ 2 := by
  let c (i : ℕ) := ⟪z i,x⟫_ℝ ^ 2
  have kpos : (0:ℝ) < K := by exact_mod_cast hk
  have avg : ∑ i ∈ range K, c (i+1) ≤ ∑ _i ∈ range K, (1 / (K:ℝ)) * ‖x‖ ^ 2 := by
    have b : ∑ i ∈ range (K+1), c i ≤ ‖x‖ ^ 2 := block_budget orth x le_rfl
    rw [sum_range_succ'] at b
    rw [sum_const,card_range,nsmul_eq_mul,← mul_assoc,mul_one_div,div_self kpos.ne',one_mul]
    linarith only [b,show 0 ≤ c 0 from sq_nonneg _]
  obtain ⟨j,hj,hc⟩ := exists_le_of_sum_le (nonempty_range_iff.mpr hk.ne') avg
  have h : j+1 ≤ K := mem_range.mp hj
  have d : a * ‖x‖ ^ 2 ≤ c 0 - c (j+1) := by
    change _ ≤ c 0 at hit
    linarith only [hc,hit]
  let u := a • (x+y) + (2:ℝ) • (x-y)
  have low : 8*a*(c 0-c (j+1)) ≤ ‖u‖^2 := by
    rw [← sum_range_sub' c (j+1),mul_sum]
    refine le_trans (sum_le_sum ?_) (block_budget orth u (h.trans (Nat.le_succ K)))
    intro i hi
    have r := move i (lt_of_lt_of_le (mem_range.mp hi) h)
    simp only [u,c,inner_add_right,real_inner_smul_right,inner_sub_right,r]
    nlinarith only [sq_nonneg (a * (⟪z i,x⟫_ℝ + ⟪z (i+1),x⟫_ℝ) -
      2 * (⟪z i,x⟫_ℝ - ⟪z (i+1),x⟫_ℝ))]
  have ortho : ⟪x+y,x-y⟫_ℝ = 0 := by
    rw [inner_sub_right,inner_add_left,inner_add_left,real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq,real_inner_comm x y,same]
    ring
  have high : ‖u‖ ^ 2 ≤ 4 * a^2 * ‖x‖^2 + 4 * ‖x-y‖^2 := by
    unfold u
    rw [norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,ortho,
      norm_smul,norm_smul,mul_pow,mul_pow,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs]
    have hxy := norm_add_le x y
    rw [same] at hxy
    nlinarith only [mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hxy 2) (sq_nonneg a)]
  linarith only [low,high,mul_le_mul_of_nonneg_left d ha.le]

end Detection

/-- The intended x is the prediction of the stress difference on the
two pins. The vector y is its backward spatial translate. No identification
with a particular Wilson probability space is implicit in this structure. -/
structure BlockTrial (K : ℕ) (a B L : ℝ) where
  E : Type
  [normed : NormedAddCommGroup E]
  [hilbert : InnerProductSpace ℝ E]
  x : E
  y : E
  z : ℕ → E
  size : ‖x‖^2 = B
  same : ‖y‖ = ‖x‖
  loss : ‖x-y‖^2 = L
  orth : Orthonormal ℝ (fun i : Fin (K+1) => z i)
  move : ∀ i < K, ⟪z i,y⟫_ℝ = ⟪z (i+1),x⟫_ℝ
  hit : (a + 1 / K) * ‖x‖ ^ 2 ≤ ⟪z 0,x⟫_ℝ ^ 2

theorem BlockTrial.bound {K : ℕ} {a B L : ℝ} (t : BlockTrial K a B L)
    (hk : 0 < K) (ha : 0 < a) : a^2 * B ≤ L := by
  let _ := t.normed
  let _ := t.hilbert
  have h := block_loss hk ha t.same t.orth t.move t.hit
  rwa [t.size,t.loss] at h

/-- Only the upper bound for the spatial loss has to pass to the limit.
Any cofinal set of successful boxes at each successful separation suffices. -/
theorem block_ratio {K : ℕ} {a b d e l : ℝ} {B L : ℕ × ℕ → ℝ}
    (hk : 0 < K) (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (he : 0 < e)
    (size : Tendsto B iterated (𝓝 d)) (loss : Tendsto L iterated (𝓝 l))
    (boost : l ≤ 3*b^2*d*Real.log (e/d))
    (hit : ∃ᶠ i in iterated, Nonempty (BlockTrial K a (B i) (L i))) :
    Real.exp (a^2 / (3*b^2)) * d ≤ e := by
  have s : a^2 * d ≤ l := le_of_tendsto_of_tendsto_of_frequently
    (size.const_mul _) loss (hit.mono fun _ t => t.some.bound hk ha)
  have r : a^2 / (3*b^2) ≤ Real.log (e/d) := by
    apply (div_le_iff₀ (by positivity : 0 < 3*b^2)).mpr
    apply le_of_mul_le_mul_right _ hd
    linarith only [s,boost]
  exact (le_div_iff₀ hd).mp ((Real.exp_le_exp.mpr r).trans_eq (Real.exp_log (div_pos he hd)))

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}
    {B : Maxwell.Reference g} {D : WilsonData B C} {p : ℕ → ℕ}
    {F : PeriodPointTable C}

/-- The analytic boost comparison is a separate premise, proved on paper.
The time at index n in this test is n+3, so the resulting drop starts at n. -/
theorem block_edge (hp : StrictMono p) (fixed : FixedPointReturns C F)
    (lim : ContinuumLimit D F p T)
    (v : Fin 1 → C.Token) (hv : (originPin (T:=T) (label T)).lifts v)
    {K : ℕ} {a b : ℝ} (hk : 0 < K) (ha : 0 < a) (hb : 0 < b)
    (L : ℕ → ℕ × ℕ → ℝ) (l : ℕ → ℝ)
    (limit : ∀ n, Tendsto (L n) iterated (𝓝 (l n)))
    (boost : let d := measured (label T) lim.reconstruction
             ∀ n, l n ≤ 3*b^2*d (n+1)*Real.log (d n / d (n+1)))
    (hit : ∃ᶠ n in atTop, ∃ᶠ i in iterated,
      Nonempty (BlockTrial K a ((stressPair T D hp v (n+1)).finite i) (L n i))) :
    Edge T (a^2 / (6*b^2)) := by
  obtain ⟨ph⟩ := lim.vacuumSectors
  have positive := stress_pos lim.reconstruction lim.trace ph
  rw [show a^2 / (6*b^2) = a^2 / (3*b^2) / 2 by ring]
  apply stress_edge lim.reconstruction lim.trace ph (by positivity)
  exact hit.mono fun n hn => block_ratio hk ha hb (positive (n+1)) (positive n)
    (stress_limit hp fixed lim v hv (n+1)) (limit n) (boost n) hn

end YMMassGap.Shift.OpenAI.Ward

#print axioms YMMassGap.Shift.OpenAI.Ward.block_loss
#print axioms YMMassGap.Shift.OpenAI.Ward.BlockTrial.bound
#print axioms YMMassGap.Shift.OpenAI.Ward.block_ratio
#print axioms YMMassGap.Shift.OpenAI.Ward.block_edge
