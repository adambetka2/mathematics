module

public import Gromov.Quantum.EvenSum
public import Gromov.Quantum.WilsonLocal

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
namespace Gromov.Quantum.Transfer

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K]
  {T : H →L[ℝ] H} {Ω j : H} {W : ℕ → K} {c : ℕ → ℝ}

structure OddTrace (W : ℕ → K) (c : ℕ → ℝ) : Prop where
  stationary : ∀ n, ‖W n‖ = ‖W 0‖
  off : ∀ i k, i < k → ⟪W i,W k⟫ = -c (k-i-1)

theorem OddTrace.cross (h : OddTrace W c) (n : ℕ) :
    ⟪∑ i ∈ range n, W i,W n⟫ = -∑ i ∈ range n, c i := by
  simp only [sum_inner]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ' (fun i => ⟪W i,W (n+1)⟫), sum_range_succ, h.off 0 _ (by omega),
      Nat.sub_zero, Nat.add_sub_cancel]
    have hs : ∑ i ∈ range n, ⟪W (i+1),W (n+1)⟫ = ∑ i ∈ range n, ⟪W i,W n⟫ := by
      refine sum_congr rfl fun i hi => ?_
      have hl := mem_range.mp hi
      rw [h.off _ _ (by omega), h.off _ _ hl, Nat.succ_sub_succ_eq_sub]
    rw [hs, ih]
    ring

theorem OddTrace.tail (h : OddTrace W c) (hc : ∀ i, 0 ≤ c i) (n : ℕ) :
    2 * ∑ i ∈ range n, c i ≤ ‖W 0‖^2 := by
  let d := 2 * ∑ i ∈ range n, c i - ‖W 0‖^2
  let v (k : ℕ) := ‖∑ i ∈ range k, W i‖^2
  have step (k : ℕ) (hk : n ≤ k) : v (k+1) ≤ v k - d := by
    have hm : ∑ i ∈ range n, c i ≤
        ∑ i ∈ range k, c i :=
      sum_le_sum_of_subset_of_nonneg (range_mono hk)
        (fun i _ _ => hc i)
    unfold v d
    rw [sum_range_succ, norm_add_sq_real, h.cross, h.stationary k]
    linarith only [hm]
  have estimate (r : ℕ) : v (n+r) ≤ v n - r*d := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [← Nat.add_assoc, Nat.cast_succ]
      linarith only [step (n+r) (by omega),ih]
  by_contra! hbad
  have hd : 0 < d := sub_pos.mpr hbad
  obtain ⟨r, hr⟩ := exists_nat_gt (v n / d)
  have hv : 0 ≤ v (n+r) := sq_nonneg _
  linarith only [hv, estimate r, (div_lt_iff₀ hd).mp hr]

theorem Block.odd (B : Block T Ω)
    (h : OddTrace W (fun k => ⟪j,T^[2*k] j⟫)) :
    Current T j (‖W 0‖^2/2) := by
  apply B.current_of_even_sum
  intro n
  linarith only [h.tail (fun i => Susceptibility.nonneg B j _) n]

theorem Block.divergence (B : Block T Ω)
    (h : OddTrace W (fun k => ⟪j,T^[2*(k+1)] j⟫)) :
    Current T j (‖j‖^2 + ‖W 0‖^2/2) := by
  apply B.current_of_even_sum
  intro n
  cases n with
  | zero =>
    rw [sum_range_zero]
    positivity
  | succ n =>
    rw [sum_range_succ', mul_zero, Function.iterate_zero_apply, real_inner_self_eq_norm_sq]
    linarith only [h.tail (fun i => Susceptibility.nonneg B j _) n]

theorem Block.odd_test (B : Block T Ω) {f : H} {q : ℝ}
    (h : OddTrace W (fun k => ⟪j,T^[2*k] j⟫)) (hw : 0 < ‖W 0‖)
    (pair : (1-q)*‖f‖^2 * ‖W 0‖^2 ≤ 2 * ⟪j,f⟫^2) :
    ‖T f‖^2 ≤ q * ‖f‖^2 := by
  apply le_of_mul_le_mul_right _ (pow_pos hw 2)
  linarith only [B.odd h f, pair]

open Filter Topology YMMassGap

theorem continuous_of_odd (S : ContinuousOSSystem) (A : ℕ → DiscreteOSSystem)
    (P : ℕ → Type*) [∀ i, NormedAddCommGroup (P i)] [∀ i, InnerProductSpace ℝ (P i)]
    {m τ : ℝ} (hm : 0 < m) (ht : 0 < τ)
    (test : ∀ F : S.Obs,
      let x := center (osContVac S) (osContEmbed S F)
      ∃ (v : ∀ k, OSHilbert (A k)) (r : ℕ → ℕ),
      Tendsto (fun k => ‖v k‖^2) atTop (𝓝 (‖x‖^2)) ∧
      Tendsto (fun k => ‖((osTransfer (A k))^(r k)) (v k)‖^2) atTop
        (𝓝 ⟪x,osContSemigroup S τ x⟫) ∧
      ∃ᶠ k in atTop, v k = 0 ∨ ∃ (y : OSHilbert (A k)) (U : ℕ → P k),
        OddTrace U (fun n => ⟪y,((osTransfer (A k))^(r k))^[2*n] y⟫) ∧
        0 < ‖U 0‖ ∧
        (1 - Real.exp (-m*τ)) * ‖v k‖^2 * ‖U 0‖^2 ≤ 2 * ⟪y,v k⟫^2) :
    HasContinuousGap (osContSemigroup S) (osContVac S) m := by
  let q := Real.exp (-m*τ)
  let L := center (osContVac S)
  let R := osContSemigroup S τ
  have hall (z : OSContHilbert S) : ⟪L z,R (L z)⟫ ≤ q * ‖L z‖^2 := by
    refine UniformSpace.Completion.induction_on z
      (isClosed_le (L.continuous.inner (𝕜 := ℝ) (R.continuous.comp L.continuous))
        (continuous_const.mul (L.continuous.norm.pow 2))) ?_
    intro u
    obtain ⟨F,rfl⟩ := osContQuot_surjective S u
    change ⟪L (osContEmbed S F),R (L (osContEmbed S F))⟫ ≤ q * ‖L (osContEmbed S F)‖^2
    obtain ⟨v,r,hv,hr,hgood⟩ := test F
    by_contra! hbad
    have hh := (tendsto_const_nhds.mul hv).eventually_lt hr hbad
    apply hgood
    filter_upwards [hh] with k hk
    rintro (hz | ⟨y,U,hU,hu,hp⟩)
    · simp [hz] at hk
    · exact hk.not_ge ((WilsonLocal.time_block (A k) (r k)).odd_test hU hu hp)
  rw [continuous_iff_block S hm ht]
  intro x hx
  have hh := hall x
  rw [show L x = x from center_eq hx] at hh
  rw [inner_sub_right, real_inner_self_eq_norm_sq]
  linarith only [hh]

end Gromov.Quantum.Transfer
