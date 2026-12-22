module

public import MassGap.Bending.Bridge

@[expose] public section
noncomputable section
set_option autoImplicit false

open Filter Topology
open scoped RealInnerProductSpace
namespace YMMassGap.Bending.Current.Diagnostic

theorem block_iff_scalar {A B L ρ K : ℝ} (hb : 0 ≤ B) (h : B < A)
    (hl : 0 < L) (hr : 0 ≤ ρ) :
    Block A B L ρ K ↔ ρ^2 * L * B^2 ≤ K * A * (A-B) := by
  refine ⟨fun d => pass d hr, ?_⟩
  intro hi
  have ha := hb.trans_lt h
  have hd := sub_pos.mpr h
  let G := Real.sqrt (A-B)
  have hg : 0 < G := Real.sqrt_pos.2 hd
  have hsq : G^2 = A-B := Real.sq_sqrt hd.le
  let C := fun i : ℕ => if i = 0 then A else if i = 1 then B else A
  refine ⟨fun _ => C, fun _ => 1, fun _ => L, ?_, ?_, ?_, ?_⟩
  · simp
  · exact tendsto_const_nhds
  · exact tendsto_const_nhds
  apply Eventually.of_forall
  intro u
  dsimp only
  refine ⟨?_, by decide, hl, ℝ, inferInstance, inferInstance,
    fun _ => G, ρ*B/G, ?_, ?_, ?_⟩
  · constructor
    · intro i _
      dsimp only [C]
      split_ifs <;> first | exact ha.le | exact hb
    · intro i him
      have : i = 0 := by omega
      subst i
      change B^2 ≤ A*A
      rw [← sq]
      exact pow_le_pow_left₀ hb h.le 2
  · intro i hi' j hj'
    have : i = 0 := by omega
    have : j = 0 := by omega
    subst i
    subst j
    change ⟪G,G⟫ = A-B
    simpa [Real.norm_eq_abs] using (real_inner_self_eq_norm_sq G).trans
      (show ‖G‖^2 = A-B by simpa [Real.norm_eq_abs] using hsq)
  · change L * ‖ρ * B / G‖^2 ≤ K * A
    rw [Real.norm_eq_abs,sq_abs,div_pow,hsq,← mul_div_assoc,div_le_iff₀ hd]
    linarith only [hi]
  · change ρ * (↑(1:ℕ) : ℝ) * B ≤ ∑ _i ∈ Finset.range 1, ⟪ρ * B / G, G⟫
    simp [mul_comm G, div_mul_cancel₀ _ hg.ne']

open Real Set

theorem of_edge_bound {S : Spectrum} {ρ K t L : ℝ} (hr : 0 < ρ) (hk : 0 < K)
    (he : ρ^2 ≤ K*S.edge) (ht : S.cut < t) (hl : 0 < L) :
    Block (S.D t) (S.D (t+L)) L ρ K := by
  have hp : 0 < S.edge := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) he) hk.le
  have hb := S.pos (show S.cut < t+L by linarith)
  have hc := S.shifted_upper ht (le_add_of_nonneg_right hl.le)
  rw [show (t-(t+L))*S.edge = -(L*S.edge) by ring, exp_neg, ← div_eq_mul_inv,
    le_div_iff₀ (exp_pos _)] at hc
  have hdiff : L*S.edge*S.D (t+L) ≤ S.D t - S.D (t+L) := by
    linarith only [hc, mul_le_mul_of_nonneg_left (Real.add_one_le_exp (L*S.edge)) hb.le]
  have hlt : S.D (t+L) < S.D t := sub_pos.mp (lt_of_lt_of_le (by positivity) hdiff)
  apply (block_iff_scalar hb.le hlt hl hr.le).mpr
  calc
    _ ≤ K*S.edge * L * S.D (t+L)^2 := by gcongr
    _ = K*S.D (t+L) * (L*S.edge*S.D (t+L)) := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hlt.le hk.le) hdiff
      (by positivity) (mul_nonneg hk.le (S.pos ht).le)

theorem short_blocks_iff_edge (S : Spectrum) {ρ K : ℝ} (hr : 0 < ρ) (hk : 0 < K) :
    (∃ᶠ L in 𝓝[>] (0:ℝ), ∃ᶠ t in atTop, Block (S.D t) (S.D (t+L)) L ρ K) ↔
      ρ^2 ≤ K*S.edge := by
  constructor
  · intro h
    have hu := sharp (S:=S) (m:=S.edge/2) (by linarith [S.nonneg])
      (Ward.converse (by linarith)) hr.le hk h
    rw [div_le_iff₀ (by positivity)] at hu
    linarith only [hu]
  · intro he
    apply Eventually.frequently
    filter_upwards [eventually_mem_nhdsWithin] with L hL
    apply Eventually.frequently
    filter_upwards [eventually_gt_atTop S.cut] with t ht
    exact of_edge_bound hr hk he ht hL

end YMMassGap.Bending.Current.Diagnostic
