module

public import MassGap.Lattice.Wilson4D

@[expose] public section

set_option autoImplicit false
noncomputable section

open Filter Topology
open scoped RealInnerProductSpace
namespace YMMassGap.Survival

structure Scaling (S : ContinuousOSSystem) (D : ℕ → DiscreteOSSystem) (a : ℕ → ℝ) where
  embed : ∀ k, S.Obs → (D k).Obs
  vacuum : ∀ k, embed k S.vac = (D k).vac
  pos : ∀ k, 0 < a k
  zero : Tendsto a atTop (𝓝 0)
  corr : ∀ F G : S.Obs, ∀ {t : ℝ}, 0 ≤ t →
    Tendsto (fun k => (D k).osForm (embed k F)
      ((D k).shift^[Nat.floor (t / a k)] (embed k G))) atTop (𝓝 (S.osForm F (S.shift t G)))

variable {S : ContinuousOSSystem} {D : ℕ → DiscreteOSSystem} {a m : ℕ → ℝ}

theorem of_frequent (h : Scaling S D a)
    (gap : ∀ k, HasTransferGap (osTransfer (D k)) (osVac (D k)) (m k))
    {δ : ℝ} (hd : 0 < δ) (hf : ∃ᶠ k in atTop, δ * a k ≤ m k) :
    HasContinuousGap (osContSemigroup S) (osContVac S) δ := by
  choose φ hφ hf' using frequently_atTop.mp hf
  have ht : Tendsto φ atTop atTop := tendsto_atTop_mono hφ tendsto_id
  exact os_scaling_limit_preserves_transfer_gap S (fun k => D (φ k))
    (fun k => h.embed (φ k)) (fun k => h.vacuum (φ k))
    (a ∘ φ) (fun k => h.pos (φ k)) (h.zero.comp ht) (m ∘ φ) δ hd hf'
    (fun k => gap (φ k)) (fun F G _ ht' => (h.corr F G ht').comp ht)

theorem rate_test (h : Scaling S D a)
    (gap : ∀ k, HasTransferGap (osTransfer (D k)) (osVac (D k)) (m k))
    {v : OSContHilbert S} (hv : ⟪v, osContVac S⟫ = 0)
    {t δ : ℝ} (ht : 0 < t) (hd : 0 < δ)
    (hc : Real.exp (-δ * t) * ‖v‖^2 < ⟪v, osContSemigroup S t v⟫) :
    ∀ᶠ k in atTop, m k < δ * a k := by
  by_contra hn
  have hf := (not_eventually.mp hn).mono (fun _ hx => le_of_not_gt hx)
  obtain ⟨_, _, _, _, _, _, _, _, hδ⟩ := of_frequent h gap hd hf
  exact hc.not_ge (hδ ht.le v hv)

def Survives (S : ContinuousOSSystem) : Prop :=
  ∃ (v : OSContHilbert S) (t : ℝ), ⟪v, osContVac S⟫ = 0 ∧ 0 < t ∧
    0 < ⟪v, osContSemigroup S t v⟫

theorem of_continuity {v : OSContHilbert S} (hv : ⟪v, osContVac S⟫ = 0) (hn : v ≠ 0)
    (hc : ContinuousWithinAt (fun t => osContSemigroup S t v) (Set.Ici 0) 0) :
    Survives S := by
  have h : Tendsto (fun t => ⟪v, osContSemigroup S t v⟫) (𝓝[>] 0) (𝓝 (‖v‖^2)) := by
    have hc' := (hc.mono Set.Ioi_subset_Ici_self).tendsto
    have he := (tendsto_const_nhds (x := v)).inner (𝕜 := ℝ) hc'
    rw [osContSemigroup_zero, ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq] at he
    exact he
  have he := h.eventually_const_lt (sq_pos_of_pos (norm_pos_iff.mpr hn))
  obtain ⟨t, ht, hpos⟩ := (eventually_mem_nhdsWithin.and he).exists
  exact ⟨v,t,hv,ht,hpos⟩

theorem bounded_rate (h : Scaling S D a)
    (gap : ∀ k, HasTransferGap (osTransfer (D k)) (osVac (D k)) (m k))
    (hs : Survives S) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ k in atTop, m k < C * a k := by
  obtain ⟨v,t,hv,ht,hpos⟩ := hs
  have hn : v ≠ 0 := by intro e; simp [e] at hpos
  have hnorm := sq_pos_of_pos (norm_pos_iff.mpr hn)
  let b := ⟪v, osContSemigroup S t v⟫ / ‖v‖^2
  have hb : 0 < b := div_pos hpos hnorm
  let C := (|Real.log b| + 1) / t
  have hc : 0 < C := by unfold C; positivity
  refine ⟨C,hc,rate_test h gap hv ht hc ((lt_div_iff₀ hnorm).mp ?_)⟩
  change Real.exp (-C*t) < b
  conv_rhs => rw [← Real.exp_log hb]
  apply Real.exp_lt_exp.mpr
  rw [neg_mul, show C*t = |Real.log b| + 1 from div_mul_cancel₀ _ ht.ne']
  linarith [neg_le_abs (Real.log b)]

variable {β : ℕ → ℝ}

theorem wilson_edge (hb : ∀ k, 0 < β k ∧ β k < 1 / 72)
    (h : Scaling S (fun k => wilson4DInfiniteOS (β k) (hb k)) a) (hs : Survives S) :
    (∃ C : ℝ, 0 < C ∧ ∀ᶠ k in atTop, 1 - 72 * β k < C * a k) ∧
      Tendsto β atTop (𝓝 (1 / 72)) := by
  obtain ⟨C,hC,hbnd⟩ := bounded_rate (m := fun k => -Real.log (72 * β k)) h
    (fun k => (wilson4D_transfer_gap_below_one_seventy_second (hb k)).1) hs
  have he : ∀ᶠ k in atTop, 1 - 72 * β k < C * a k := by
    filter_upwards [hbnd] with k hk
    have hp : 0 < 72 * β k := mul_pos (by norm_num) (hb k).1
    have hl := Real.log_le_sub_one_of_pos hp
    linarith
  refine ⟨⟨C,hC,he⟩, ?_⟩
  have ht : Tendsto (fun k => (1 - C * a k) / 72) atTop (𝓝 (1 / 72 : ℝ)) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub (h.zero.const_mul C)).div_const (72:ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ht tendsto_const_nhds ?_
    (.of_forall fun k => (hb k).2.le)
  filter_upwards [he] with k hk
  linarith

theorem no_survival_below (hb : ∀ k, 0 < β k ∧ β k < 1 / 72)
    (h : Scaling S (fun k => wilson4DInfiniteOS (β k) (hb k)) a)
    {b : ℝ} (hsmall : b < 1 / 72) (hu : ∀ᶠ k in atTop, β k ≤ b) :
    ¬ Survives S := by
  intro hs
  have he := (wilson_edge hb h hs).2.eventually_const_lt hsmall
  obtain ⟨_, hlt, hle⟩ := (he.and hu).exists
  exact hlt.not_ge hle

end YMMassGap.Survival
end
