module

public import MassGap.Lattice.MassGapTransfer

@[expose] public section

set_option autoImplicit false
noncomputable section

open Filter Topology
open scoped RealInnerProductSpace
namespace YMMassGap.Sampling

variable (S : ContinuousOSSystem)

def diag (F : S.Obs) (s : ℝ) : ℝ := S.osForm F (S.shift s F)

theorem drop_nonneg (F : S.Obs) {s h : ℝ} (hs : 0 ≤ s) (hh : 0 ≤ h) :
    0 ≤ diag S F s - diag S F (s+h) := by
  have ha : 0 ≤ s/2 := by positivity
  have h' := S.shift_le hh (S.shift (s/2) F)
  rw [S.shift_symm ha, S.shift_symm ha, ← S.shift_add ha hh,
    ← S.shift_add (add_nonneg ha hh) ha, ← S.shift_add ha ha,
    show s/2 + h + s/2 = s+h by ring, add_halves] at h'
  exact sub_nonneg.mpr h'

theorem drop_mono (F : S.Obs) {s h : ℝ} (hs : 0 ≤ s) (hh : 0 ≤ h) :
    diag S F (s+h) - diag S F (s+h+h) ≤ diag S F s - diag S F (s+h) := by
  have h' := S.shift_nonneg hs (F - S.shift h F)
  rw [map_sub,
    psdBilin_sub_left S.osForm S.osForm_add_left S.osForm_smul_left,
    psdBilin_sub_right S.osForm S.osForm_add_left S.osForm_smul_left S.osForm_symm,
    psdBilin_sub_right S.osForm S.osForm_add_left S.osForm_smul_left S.osForm_symm,
    S.shift_symm hh, S.shift_symm hh, ← S.shift_add hs hh,
    ← S.shift_add hh hs, ← S.shift_add hh (add_nonneg hs hh),
    add_comm h s, show h+(s+h) = s+h+h by ring] at h'
  exact sub_nonneg.mp h'

lemma many_drops (F : S.Obs) {s h : ℝ} (hh : 0 ≤ h) (m : ℕ) (hm : m*h ≤ s) :
    ((m:ℝ)+1) * (diag S F s - diag S F (s+h)) ≤ diag S F (s-m*h) - diag S F (s+h) := by
  induction m generalizing s with
  | zero => simp
  | succ m ih =>
    push_cast at hm ⊢
    have hc : (m:ℝ)*h ≤ s-h := by linarith
    have hb : 0 ≤ s-h := (mul_nonneg (Nat.cast_nonneg _) hh).trans hc
    have hd := drop_mono S F hb hh
    have ha := ih hc
    rw [sub_add_cancel] at hd ha
    rw [show s-((m:ℝ)+1)*h = (s-h)-m*h by ring]
    linarith only [ha, mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ (m:ℝ)+1)]

theorem time_bound (F : S.Obs) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    t * |diag S F s - diag S F t| ≤ 2 * (t-s) * S.osForm F F := by
  rcases hst.eq_or_lt with he|hl
  · rw [he]; simp
  let h := t-s
  have hh : 0 < h := sub_pos.mpr hl
  have eq : s+h = t := by unfold h; ring
  have hd := drop_nonneg S F hs hh.le
  rw [eq] at hd
  rw [abs_of_nonneg hd]
  let m := ⌊s / h⌋₊
  have hm : (m:ℝ)*h ≤ s := (le_div_iff₀ hh).mp (Nat.floor_le (div_nonneg hs hh.le))
  have hs' : s ≤ ((m:ℝ)+1)*h := ((div_lt_iff₀ hh).mp (Nat.lt_floor_add_one (s / h))).le
  have hu := many_drops S F hh.le m hm
  rw [eq] at hu
  have he : ((m:ℝ)+1)*(diag S F s - diag S F t) ≤ S.osForm F F :=
    hu.trans ((sub_le_self _ (S.shift_nonneg (hs.trans hst) F)).trans
      (S.shift_le (sub_nonneg.mpr hm) F))
  have ht : t ≤ 2*h*((m:ℝ)+1) := by
    have hm' : 0 ≤ (m:ℝ)*h := by positivity
    linarith
  calc
    _ ≤ 2*h*((m:ℝ)+1) * (diag S F s - diag S F t) :=
      mul_le_mul_of_nonneg_right ht hd
    _ ≤ _ := by rw [mul_assoc (2*h)]; exact mul_le_mul_of_nonneg_left he (by positivity)

def sampled (a : ℝ) (ha : 0 < a) : DiscreteOSSystem where
  Obs := S.Obs
  vac := S.vac
  osForm := S.osForm
  osForm_add_left := S.osForm_add_left
  osForm_smul_left := S.osForm_smul_left
  osForm_symm := S.osForm_symm
  osForm_nonneg := S.osForm_nonneg
  osForm_vac := S.osForm_vac
  shift := S.shift a
  shift_vac := S.shift_vac ha.le
  shift_symm := S.shift_symm ha.le
  shift_nonneg := S.shift_nonneg ha.le
  shift_le := S.shift_le ha.le

lemma iter (F : S.Obs) {a : ℝ} (ha : 0 < a) (n : ℕ) :
    (S.shift a)^[n] F = S.shift (n*a) F := by
  induction n with
  | zero => simp [S.shift_zero]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Nat.cast_succ, add_mul, one_mul, add_comm,
      S.shift_add ha.le (by positivity)]

def rounded (t a : ℝ) : ℝ := ⌊t / a⌋₊ * a

lemma round_time {t a : ℝ} (ht : 0 ≤ t) (ha : 0 < a) :
    0 ≤ rounded t a ∧ rounded t a ≤ t ∧ t - rounded t a ≤ a := by
  unfold rounded
  refine ⟨by positivity, (le_div_iff₀ ha).mp (Nat.floor_le (by positivity)), ?_⟩
  have hh := (div_lt_iff₀ ha).mp (Nat.lt_floor_add_one (t/a))
  linarith

variable {a : ℕ → ℝ} (ha : ∀ k, 0 < a k) (hz : Tendsto a atTop (𝓝 0))
include ha hz

theorem diag_limit (F : S.Obs) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun k => diag S F (rounded t (a k))) atTop (𝓝 (diag S F t)) := by
  rcases ht.eq_or_lt with he|ht'
  · subst t
    simp [rounded]
  have ulim : Tendsto (fun k => 2 * a k * S.osForm F F / t) atTop (𝓝 0) := by
    simpa using (((hz.const_mul 2).mul_const (S.osForm F F)).div_const t)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero (fun k => norm_nonneg _) _ ulim
  intro k
  rcases round_time ht (ha k) with ⟨hp,hle,he⟩
  rw [Real.norm_eq_abs, le_div_iff₀ ht', mul_comm _ t]
  exact (time_bound S F hp hle).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left he (by norm_num)) (S.osForm_nonneg F))

theorem correlation_limit (F G : S.Obs) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun k => S.osForm F ((S.shift (a k))^[⌊t / a k⌋₊] G)) atTop
      (𝓝 (S.osForm F (S.shift t G))) := by
  have pol (s : ℝ) (hs : 0 ≤ s) :
      S.osForm F (S.shift s G) = (diag S (F+G) s - diag S F s - diag S G s) / 2 := by
    unfold diag
    rw [map_add, S.osForm_add_left,
      psdBilin_add_right S.osForm S.osForm_add_left S.osForm_symm,
      psdBilin_add_right S.osForm S.osForm_add_left S.osForm_symm,
      S.osForm_symm G (S.shift s F), S.shift_symm hs]
    ring
  rw [pol t ht]
  apply Tendsto.congr' _ ((((diag_limit S ha hz (F+G) ht).sub (diag_limit S ha hz F ht)).sub
    (diag_limit S ha hz G ht)).div_const 2)
  filter_upwards with k
  rw [iter S G (ha k)]
  exact (pol _ (round_time ht (ha k)).1).symm

def of_gap {β₀ μ₀ g₀ c : ℝ} (hb : 0 < β₀) (hm : 0 < μ₀) (hg : 0 < g₀) (hc : 0 < c)
    (gap : HasContinuousGap (osContSemigroup S) (osContVac S) (c * lambdaYM β₀ μ₀ g₀)) :
    UniformRGCrossover4D S β₀ μ₀ g₀ c where
  hβ₀ := hb
  hμ₀ := hm
  hg₀ := hg
  hc := hc
  lattice k := sampled S (a k) (ha k)
  embed _ := id
  embed_vac _ := rfl
  spacing := a
  spacing_pos := ha
  spacing_tendsto_zero := hz
  lattice_gap k := by
    refine ⟨(c * lambdaYM β₀ μ₀ g₀) * a k, le_rfl, ?_⟩
    change ∀ F : S.Obs, S.osForm F S.vac = 0 →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, S.osForm F ((S.shift (a k))^[n] F) ≤
        C * Real.exp (-(c * lambdaYM β₀ μ₀ g₀ * a k) * (n:ℝ))
    intro F hF
    refine ⟨S.osForm F F, S.osForm_nonneg F, fun n => ?_⟩
    have hu := gap.2.2.2.2.2.2.2.2 (show 0 ≤ (n:ℝ)*a k from
      mul_nonneg (Nat.cast_nonneg _) (ha k).le) (osContEmbed S F)
      (by rw [osContVac, osContEmbed_inner]; exact hF)
    rw [osContSemigroup_embed S (mul_nonneg (Nat.cast_nonneg _) (ha k).le),
      osContEmbed_inner, osContEmbed_norm_sq] at hu
    rw [iter S F (ha k), mul_comm (S.osForm F F), show -(c * lambdaYM β₀ μ₀ g₀ * a k) * (n:ℝ) =
      -(c * lambdaYM β₀ μ₀ g₀) * ((n:ℝ)*a k) by ring]
    exact hu
  scaling_limit F G _ ht := correlation_limit S ha hz F G ht

omit ha hz in

theorem crossover_iff {β₀ μ₀ g₀ c : ℝ} (hb : 0 < β₀) (hm : 0 < μ₀) (hg : 0 < g₀) (hc : 0 < c) :
    Nonempty (UniformRGCrossover4D S β₀ μ₀ g₀ c) ↔
      HasContinuousGap (osContSemigroup S) (osContVac S) (c * lambdaYM β₀ μ₀ g₀) := by
  constructor
  · rintro ⟨h⟩
    exact (ym4d_continuum_mass_gap_of_rg_crossover h).1
  · intro h
    exact ⟨of_gap S (a := fun k => 1/((k:ℝ)+1)) (fun k => by positivity)
      tendsto_one_div_add_atTop_nhds_zero_nat hb hm hg hc h⟩

def projection : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) where
  toFun x := (x.1, 0)
  map_add' x y := by simp
  map_smul' c x := by simp

abbrev abrupt : ContinuousOSSystem where
  Obs := ℝ × ℝ
  vac := (1,0)
  osForm x y := x.1*y.1+x.2*y.2
  osForm_add_left x y z := by simp; ring
  osForm_smul_left c x y := by simp; ring
  osForm_symm x y := by ring
  osForm_nonneg x := add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  osForm_vac := by norm_num
  shift t := if t = 0 then LinearMap.id else projection
  shift_zero := by simp
  shift_add := by
    intro s t hs ht F
    rcases hs.eq_or_lt with he|hl
    · subst s; simp
    rcases ht.eq_or_lt with he|hl'
    · subst t; simp
    simp [hl.ne', hl'.ne', (add_pos hl hl').ne', projection]
  shift_vac := by intro t _; split <;> rfl
  shift_symm := by intro t _ F G; split <;> simp [projection]
  shift_nonneg := by
    intro t _ F
    split
    · exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
    · simpa [projection] using (mul_self_nonneg F.1)
  shift_le := by
    intro t _ F
    split
    · exact le_rfl
    · simpa [projection] using (mul_self_nonneg F.2)

omit ha hz in
theorem abrupt_gap {Δ : ℝ} (hd : 0 < Δ) :
    HasContinuousGap (osContSemigroup abrupt) (osContVac abrupt) Δ := by
  apply (os_continuous_mass_gap_iff_exp_decay abrupt Δ).mpr
  refine ⟨hd, ?_⟩
  change ∀ F G : ℝ × ℝ, ∀ {t : ℝ}, 0 ≤ t → _
  intro F G t _
  by_cases ht : t = 0
  · subst t
    simp [OSContConnected, osContCenter, abrupt, ← sq, Real.sqrt_sq_eq_abs, abs_mul]
  · have hh : OSContConnected abrupt F G t = 0 := by
      simp [OSContConnected, abrupt, ht, projection]
    rw [hh, abs_zero]
    positivity

omit ha hz in
theorem abrupt_crossover {β₀ μ₀ g₀ c : ℝ} (hb : 0 < β₀) (hm : 0 < μ₀) (hg : 0 < g₀)
    (hc : 0 < c) : Nonempty (UniformRGCrossover4D abrupt β₀ μ₀ g₀ c) :=
  (crossover_iff abrupt hb hm hg hc).mpr (abrupt_gap (mul_pos hc (lambdaYM_pos hm)))

omit ha hz in
theorem abrupt_excitation :
    ∃ v, inner ℝ v (osContVac abrupt) = 0 ∧ ‖v‖ = 1 ∧
      (∀ t : ℝ, 0 < t → osContSemigroup abrupt t v = 0) ∧
      ¬ ContinuousWithinAt (fun t => osContSemigroup abrupt t v) (Set.Ici 0) 0 := by
  let v := osContEmbed abrupt ((0,1) : ℝ × ℝ)
  have he (t : ℝ) (ht : 0 < t) : osContSemigroup abrupt t v = 0 := by
    unfold v
    rw [osContSemigroup_embed abrupt ht.le,
      show abrupt.shift t ((0,1) : ℝ × ℝ) = 0 from by simp [abrupt, ht.ne', projection],
      map_zero]
  have hv : ‖v‖ = 1 := by unfold v; rw [osContEmbed_norm]; norm_num [abrupt]
  refine ⟨v, ?_, hv, he, ?_⟩
  · unfold v osContVac
    rw [osContEmbed_inner]
    norm_num [abrupt]
  · intro hc
    have hu := (hc.mono Set.Ioi_subset_Ici_self).tendsto
    have ht : Tendsto (fun t : ℝ => osContSemigroup abrupt t v) (𝓝[>] 0) (𝓝 0) :=
      tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun _ h => (he _ h).symm)
    have hz' := tendsto_nhds_unique hu ht
    rw [osContSemigroup_zero, ContinuousLinearMap.id_apply] at hz'
    rw [hz'] at hv
    simp at hv

end YMMassGap.Sampling
