module

public import MassGap.WeakCoupling.PatchedEscape
public import MassGap.WeakCoupling.PolynomialFields

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

open scoped BigOperators
open Set Filter Topology Real Finset MeasureTheory
open YMMassGap YMMassGap.ScaleAnomaly

namespace YMMassGap.WeakCoupling

variable {L T : ℕ} [NeZero L] [NeZero T]

def SmoothAction.scale (A : SmoothAction L T) (b : ℝ) : SmoothAction L T where
  S := fun U => b * A.S U
  D1 := fun i U => b * A.D1 i U
  D2 := fun i j U => b * A.D2 i j U
  D3 := fun i j k U => b * A.D3 i j k U
  D4 := fun i j k l U => b * A.D4 i j k l U
  h1 := fun i => link_scale b (A.h1 i)
  h2 := fun i j => link_scale b (A.h2 i j)
  h3 := fun i j k => link_scale b (A.h3 i j k)
  h4 := fun i j k l => link_scale b (A.h4 i j k l)
  comm := fun i j U => by
    rw [← mul_sub, A.comm i j U]
    split_ifs
    · rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ => by ring
    · ring

lemma link_sum {ι : Type*} (s : Finset ι) {e : Link4 L T} {a : Fin 3} {f f' : ι → Config4 L T → ℝ}
    (h : ∀ x, HasLinkLeftDeriv e a (f x) (f' x)) :
    HasLinkLeftDeriv e a (fun U => ∑ x ∈ s, f x U) fun U => ∑ x ∈ s, f' x U :=
  ⟨continuous_finsetSum _ fun x _ => (h x).1, continuous_finsetSum _ fun x _ => (h x).2.1,
    fun U t => HasDerivAt.fun_sum fun x _ => (h x).2.2 U t⟩

lemma link_chain {e : Link4 L T} {a : Fin 3} {f f' : Config4 L T → ℝ} {g g' : ℝ → ℝ}
    (hf : HasLinkLeftDeriv e a f f') (hg : ∀ U, HasDerivAt g (g' (f U)) (f U))
    (cg : Continuous fun U => g' (f U)) :
    HasLinkLeftDeriv e a (fun U => g (f U)) fun U => g' (f U) * f' U :=
  ⟨continuous_iff_continuousAt.mpr fun U =>
      ContinuousAt.comp (f := f) (g := g) (hg U).continuousAt hf.1.continuousAt,
    cg.mul hf.2.1, fun U t => (hg _).comp t (hf.2.2 U t)⟩

lemma positive_square_deriv (x : ℝ) :
    HasDerivAt (fun y : ℝ => max y 0 ^ 2) (2 * max x 0) x := by
  rcases lt_trichotomy x 0 with h | h | h
  · rw [max_eq_right h.le, mul_zero]
    refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds h] with y hy
    rw [max_eq_right (le_of_lt hy)]
    norm_num
  · subst h
    rw [max_self, mul_zero, hasDerivAt_iff_isLittleO_nhds_zero]
    simp only [zero_add, max_self, smul_eq_mul, mul_zero, sub_zero]
    norm_num
    have small : (fun y : ℝ => y ^ 2) =o[𝓝 0] fun y : ℝ => y := by
      simpa using (Asymptotics.isLittleO_pow_pow (𝕜 := ℝ) (m := 1) (n := 2) (by norm_num))
    refine Asymptotics.IsBigO.trans_isLittleO (Asymptotics.isBigO_of_le _ fun y => ?_) small
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _)]
    rcases le_total y 0 with hy | hy
    · rw [max_eq_right hy]; nlinarith [sq_nonneg y]
    · rw [max_eq_left hy]
  · rw [max_eq_left h.le]
    have d : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
    refine d.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds h] with y hy
    rw [max_eq_left (le_of_lt hy)]

def separation (U₀ U : Config4 L T) : ℝ :=
  ∑ p : Link4 L T × Fin 4, (coordinate p.1 p.2 U + -coordinate p.1 p.2 U₀) *
    (coordinate p.1 p.2 U + -coordinate p.1 p.2 U₀)

lemma separation_deriv (U₀ : Config4 L T) (i : Direction L T) :
    ∃ D, HasLinkLeftDeriv i.1 i.2 (separation U₀) D := by
  choose q _ hq using fun p : Link4 L T × Fin 4 => coordinate_deriv i.1 i.2 p.1 p.2
  exact ⟨_, link_sum Finset.univ fun p : Link4 L T × Fin 4 =>
    link_mul (link_add (hq p) (link_const (-coordinate p.1 p.2 U₀)))
      (link_add (hq p) (link_const (-coordinate p.1 p.2 U₀)))⟩

lemma separation_self (U₀ : Config4 L T) : separation U₀ U₀ = 0 := by
  unfold separation
  exact Finset.sum_eq_zero fun p _ => by ring

lemma separation_pos {U₀ U : Config4 L T} (h : U ≠ U₀) : 0 < separation U₀ U := by
  obtain ⟨e, he⟩ := Function.ne_iff.mp h
  obtain ⟨k, hk⟩ : ∃ k, (U e).1 k ≠ (U₀ e).1 k := by
    by_contra hc
    push Not at hc
    exact he (Subtype.ext (funext hc))
  have hne : coordinate e k U + -coordinate e k U₀ ≠ 0 := fun z => hk (by
    have z' : (U e).1 k + -(U₀ e).1 k = 0 := z
    linarith)
  refine Finset.sum_pos' (fun p _ => mul_self_nonneg _) ⟨(e, k), Finset.mem_univ _, ?_⟩
  exact mul_self_pos.mpr hne

lemma exists_bump {V : Set (Config4 L T)} (hV : IsOpen V) {U₀ : Config4 L T} (mem : U₀ ∈ V) :
    ∃ φ : Config4 L T → ℝ, (∀ i : Direction L T, ∃ D, HasLinkLeftDeriv i.1 i.2 φ D) ∧ φ U₀ ≠ 0 ∧
      ∀ U, U ∉ V → φ U = 0 := by
  have cs : Continuous (separation U₀) := (separation_deriv U₀ (default, 0)).choose_spec.1
  obtain ⟨r, hr, far⟩ : ∃ r, 0 < r ∧ ∀ U, U ∉ V → r ≤ separation U₀ U := by
    rcases (Vᶜ).eq_empty_or_nonempty with e | ne
    · exact ⟨1, one_pos, fun U hU => absurd (show U ∈ Vᶜ from hU) (by rw [e]; simp)⟩
    · obtain ⟨W, hW, least⟩ := hV.isClosed_compl.isCompact.exists_isMinOn ne cs.continuousOn
      exact ⟨separation U₀ W, separation_pos fun h => hW (h ▸ mem), fun U hU => least hU⟩
  refine ⟨fun U => max (r + -1 * separation U₀ U) 0 ^ 2, fun i => ?_, ?_, fun U hU => ?_⟩
  · obtain ⟨D, hD⟩ := separation_deriv U₀ i
    have inner := link_add (link_const (e := i.1) (a := i.2) r) (link_scale (-1) hD)
    exact ⟨_, link_chain (g := fun y => max y 0 ^ 2) (g' := fun y => 2 * max y 0) inner
      (fun U => positive_square_deriv _) (continuous_const.mul (inner.1.max continuous_const))⟩
  · dsimp only
    rw [separation_self, mul_zero, add_zero, max_eq_left hr.le]
    exact (pow_pos hr 2).ne'
  · dsimp only
    rw [max_eq_right (by linarith [far U hU])]
    norm_num

lemma root_inverse_deriv {x : ℝ} (h : 0 < x) :
    HasDerivAt (fun y : ℝ => (√y)⁻¹) (-(1 / (2 * √x)) / √x ^ 2) x :=
  (Real.hasDerivAt_sqrt h.ne').inv (Real.sqrt_pos.mpr h).ne'

theorem exists_square_partition (V : Config4 L T → Set (Config4 L T)) (hV : ∀ U, IsOpen (V U))
    (mem : ∀ U, U ∈ V U) :
    ∃ (t : Finset (Config4 L T)) (χ : t → Config4 L T → ℝ)
      (Dχ : t → Direction L T → Config4 L T → ℝ),
      (∀ a i, HasLinkLeftDeriv i.1 i.2 (χ a) (Dχ a i)) ∧ (∀ U, ∑ a, χ a U ^ 2 = 1) ∧
        ∀ a U, U ∉ V a.1 → χ a U = 0 := by
  choose φ hd at0 out using fun U => exists_bump (hV U) (mem U)
  choose D hD using hd
  have cφ : ∀ U, Continuous (φ U) := fun U => (hD U (default, 0)).1
  obtain ⟨t, cover⟩ := isCompact_univ.elim_finite_subcover (fun U => {W | φ U W ≠ 0})
    (fun U => isOpen_ne_fun (cφ U) continuous_const) fun U _ => Set.mem_iUnion.mpr ⟨U, at0 U⟩
  have pos : ∀ U, 0 < ∑ a : t, φ a.1 U * φ a.1 U := by
    intro U
    obtain ⟨a, ha, hU⟩ := Set.mem_iUnion₂.mp (cover (Set.mem_univ U))
    exact Finset.sum_pos' (fun _ _ => mul_self_nonneg _)
      ⟨⟨a, ha⟩, Finset.mem_univ _, mul_self_pos.mpr hU⟩
  have total : ∀ i : Direction L T, HasLinkLeftDeriv i.1 i.2
      (fun U => ∑ a : t, φ a.1 U * φ a.1 U) _ := fun i =>
    link_sum Finset.univ fun a : t => link_mul (hD a.1 i) (hD a.1 i)
  have ct : Continuous fun U => ∑ a : t, φ a.1 U * φ a.1 U := (total (default, 0)).1
  have cr : Continuous fun U => √(∑ a : t, φ a.1 U * φ a.1 U) := Real.continuous_sqrt.comp ct
  have nz : ∀ U, √(∑ a : t, φ a.1 U * φ a.1 U) ≠ 0 := fun U => (Real.sqrt_pos.mpr (pos U)).ne'
  have root : ∀ i : Direction L T, HasLinkLeftDeriv i.1 i.2
      (fun U => (√(∑ a : t, φ a.1 U * φ a.1 U))⁻¹) _ := fun i =>
    link_chain (g := fun y => (√y)⁻¹) (g' := fun y => -(1 / (2 * √y)) / √y ^ 2) (total i)
      (fun U => root_inverse_deriv (pos U))
      ((continuous_const.div (continuous_const.mul cr) fun U =>
        mul_ne_zero two_ne_zero (nz U)).neg.div (cr.pow 2) fun U => pow_ne_zero 2 (nz U))
  refine ⟨t, fun a U => φ a.1 U * (√(∑ a : t, φ a.1 U * φ a.1 U))⁻¹, _,
    fun a i => link_mul (hD a.1 i) (root i), fun U => ?_, fun a U hU => ?_⟩
  · have e : ∀ a : t, (φ a.1 U * (√(∑ a : t, φ a.1 U * φ a.1 U))⁻¹) ^ 2 =
        φ a.1 U * φ a.1 U * (∑ a : t, φ a.1 U * φ a.1 U)⁻¹ := fun a => by
      rw [mul_pow, inv_pow, Real.sq_sqrt (pos U).le, sq]
    simp_rw [e]
    rw [← Finset.sum_mul]
    exact mul_inv_cancel₀ (pos U).ne'
  · dsimp only
    rw [out a.1 U hU, zero_mul]

lemma form_bound {w : Direction L T → ℝ} (hw : ∀ j, 0 ≤ w j) (Δ : Direction L T → Direction L T → ℝ)
    (support : ∀ j k, w j = 0 ∨ w k = 0 → Δ j k = 0) (v : Direction L T → ℝ) :
    |∑ j, ∑ k, Δ j k * v j * v k| ≤
      (∑ j, (w j)⁻¹) * (∑ j, ∑ k, |Δ j k|) * ∑ j, w j * v j ^ 2 := by
  have h0 : ∀ j, 0 ≤ w j * v j ^ 2 := fun j => mul_nonneg (hw j) (sq_nonneg _)
  have coord : ∀ j, w j ≠ 0 → v j ^ 2 ≤ (∑ j, (w j)⁻¹) * ∑ j, w j * v j ^ 2 := by
    intro j hj
    calc v j ^ 2 = (w j)⁻¹ * (w j * v j ^ 2) := by rw [← mul_assoc, inv_mul_cancel₀ hj, one_mul]
      _ ≤ _ := mul_le_mul
        (Finset.single_le_sum (f := fun j => (w j)⁻¹) (fun k _ => inv_nonneg.mpr (hw k))
          (Finset.mem_univ j))
        (Finset.single_le_sum (f := fun j => w j * v j ^ 2) (fun k _ => h0 k) (Finset.mem_univ j))
        (h0 j) (Finset.sum_nonneg fun k _ => inv_nonneg.mpr (hw k))
  have each : ∀ j k, |Δ j k * v j * v k| ≤
      |Δ j k| * ((∑ j, (w j)⁻¹) * ∑ j, w j * v j ^ 2) := by
    intro j k
    by_cases h : w j = 0 ∨ w k = 0
    · rw [support j k h]; simp
    · push Not at h
      rw [mul_assoc, abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rw [abs_le]
      constructor <;> nlinarith [coord j h.1, coord k h.2, sq_nonneg (v j - v k), sq_nonneg (v j + v k)]
  calc _ ≤ ∑ j, ∑ k, |Δ j k * v j * v k| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun j _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ j, ∑ k, |Δ j k| * ((∑ j, (w j)⁻¹) * ∑ j, w j * v j ^ 2) :=
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => each j k
    _ = _ := by simp_rw [← Finset.sum_mul]; ring

def forceGain (A : SmoothAction L T) (N : Finset (Direction L T))
    (P : Direction L T → Direction L T → ℝ) (U : Config4 L T) : ℝ :=
  ∑ i ∈ N, A.D1 i U * ∑ k ∈ N, P i k * A.D1 k U - ∑ i ∈ N, (∑ k ∈ N, P i k * A.D1 k U) ^ 2

def bendGain (A : SmoothAction L T) (N : Finset (Direction L T))
    (P : Direction L T → Direction L T → ℝ) (U : Config4 L T) : ℝ :=
  -∑ i ∈ N, ∑ k ∈ N, P i k * A.D2 i k U

lemma continuous_bendGain (A : SmoothAction L T) (N : Finset (Direction L T))
    (P : Direction L T → Direction L T → ℝ) : Continuous (bendGain A N P) :=
  (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun k _ =>
    continuous_const.mul (A.h2 i k).2.1).neg

lemma continuous_forceGain (A : SmoothAction L T) (N : Finset (Direction L T))
    (P : Direction L T → Direction L T → ℝ) : Continuous (forceGain A N P) :=
  (continuous_finsetSum _ fun i _ => (A.h1 i).2.1.mul (continuous_finsetSum _ fun k _ =>
    continuous_const.mul (A.h1 k).2.1)).sub
    (continuous_finsetSum _ fun _ _ => (continuous_finsetSum _ fun k _ =>
      continuous_const.mul (A.h1 k).2.1).pow 2)

lemma projector_forceGain (A : SmoothAction L T) {N : Finset (Direction L T)}
    {P : Direction L T → Direction L T → ℝ} (symm : ∀ i ∈ N, ∀ k ∈ N, P i k = P k i)
    (idem : ∀ i ∈ N, ∀ k ∈ N, ∑ l ∈ N, P i l * P l k = P i k) (U : Config4 L T) :
    forceGain A N P U = 0 := by
  unfold forceGain
  rw [sub_eq_zero]
  have left : ∑ i ∈ N, A.D1 i U * ∑ k ∈ N, P i k * A.D1 k U =
      ∑ i ∈ N, ∑ k ∈ N, (∑ l ∈ N, P i l * P l k) * (A.D1 i U * A.D1 k U) :=
    Finset.sum_congr rfl fun i hi => by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k hk => by rw [idem i hi k hk]; ring
  have right : ∑ l ∈ N, (∑ k ∈ N, P l k * A.D1 k U) ^ 2 =
      ∑ l ∈ N, ∑ i ∈ N, ∑ k ∈ N, P i l * P l k * (A.D1 i U * A.D1 k U) :=
    Finset.sum_congr rfl fun l hl => by
      rw [sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun k _ => by
        rw [symm i hi l hl]; ring
  rw [left, right]
  refine Eq.symm ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => (Finset.sum_mul _ _ _).symm

lemma half_forceGain (A : SmoothAction L T) (N : Finset (Direction L T)) (U : Config4 L T) :
    forceGain A N (fun i k => if i = k then 1 / 2 else 0) U = (∑ i ∈ N, A.D1 i U ^ 2) / 4 := by
  unfold forceGain
  have e : ∀ i ∈ N, ∑ k ∈ N, (if i = k then 1 / 2 else 0) * A.D1 k U = A.D1 i U / 2 := by
    intro i hi
    simp_rw [ite_mul, zero_mul]
    rw [Finset.sum_ite_eq, ite_eq_left hi]
    ring
  rw [← Finset.sum_sub_distrib, Finset.sum_div]
  exact Finset.sum_congr rfl fun i hi => by rw [e i hi]; ring

lemma scaled_gain (A : SmoothAction L T) (N : Finset (Direction L T))
    (P : Direction L T → Direction L T → ℝ) (b : ℝ) (U : Config4 L T) :
    ∑ i ∈ N, (-∑ k ∈ N, P i k * (A.scale b).D2 i k U -
      (A.scale b).D1 i U * steer (A.scale b) N P i U - steer (A.scale b) N P i U ^ 2) =
      b ^ 2 * forceGain A N P U + b * bendGain A N P U := by
  rw [steer_gain]
  unfold forceGain bendGain SmoothAction.scale
  dsimp only
  have inner : ∀ i, ∑ k ∈ N, P i k * (b * A.D1 k U) = b * ∑ k ∈ N, P i k * A.D1 k U := fun i => by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
  have e1 : ∑ i ∈ N, b * A.D1 i U * (b * ∑ k ∈ N, P i k * A.D1 k U) =
      b ^ 2 * ∑ i ∈ N, A.D1 i U * ∑ k ∈ N, P i k * A.D1 k U := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  have e2 : ∑ i ∈ N, (b * ∑ k ∈ N, P i k * A.D1 k U) ^ 2 =
      b ^ 2 * ∑ i ∈ N, (∑ k ∈ N, P i k * A.D1 k U) ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  have e3 : ∑ i ∈ N, ∑ k ∈ N, P i k * (b * A.D2 i k U) =
      b * ∑ i ∈ N, ∑ k ∈ N, P i k * A.D2 i k U := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  simp_rw [inner]
  rw [e1, e2, e3]
  ring

theorem exists_local_bound (A : SmoothAction L T) (N : Finset (Direction L T))
    {H : Direction L T → Direction L T → Config4 L T → ℝ} (cH : ∀ j k, Continuous (H j k))
    {w : Direction L T → ℝ} (hw : ∀ j, 0 ≤ w j)
    (support : ∀ j k U, w j = 0 ∨ w k = 0 → H j k U = 0) {δ c₀ M : ℝ} (hδ : 0 < δ) (hc : 0 < c₀)
    (lower : ∀ (U : Config4 L T) (v : Direction L T → ℝ),
      -M * ∑ j, w j * v j ^ 2 ≤ ∑ j, ∑ k, H j k U * v j * v k)
    (rest : ∀ U : Config4 L T, (∀ i ∈ N, A.D1 i U = 0) →
      ∃ P : Direction L T → Direction L T → ℝ, (∀ i ∈ N, ∀ k ∈ N, P i k = P k i) ∧
        (∀ i ∈ N, ∀ k ∈ N, ∑ l ∈ N, P i l * P l k = P i k) ∧
        ∀ v : Direction L T → ℝ, c₀ * ∑ j, w j * v j ^ 2 ≤ ∑ j, ∑ k, H j k U * v j * v k +
          δ * (∑ j, w j * v j ^ 2) * -∑ i ∈ N, ∑ k ∈ N, P i k * A.D2 i k U)
    (U₀ : Config4 L T) :
    ∃ (P : Direction L T → Direction L T → ℝ) (V : Set (Config4 L T)) (b₁ : ℝ), IsOpen V ∧ U₀ ∈ V ∧
      ∀ b, b₁ ≤ b → ∀ U ∈ V, ∀ v : Direction L T → ℝ,
        3 / 4 * (b * c₀) * ∑ j, w j * v j ^ 2 ≤
          δ * (∑ j, w j * v j ^ 2) * (b ^ 2 * forceGain A N P U + b * bendGain A N P U) +
            b * ∑ j, ∑ k, H j k U * v j * v k := by
  have hW : ∀ v : Direction L T → ℝ, 0 ≤ ∑ j, w j * v j ^ 2 := fun v =>
    Finset.sum_nonneg fun j _ => mul_nonneg (hw j) (sq_nonneg _)
  by_cases still : ∀ i ∈ N, A.D1 i U₀ = 0
  · obtain ⟨P, symm, idem, good⟩ := rest U₀ still
    have ch : Continuous fun U => δ * (bendGain A N P U - bendGain A N P U₀) -
        (∑ j, (w j)⁻¹) * ∑ j, ∑ k, |H j k U - H j k U₀| :=
      (continuous_const.mul ((continuous_bendGain A N P).sub continuous_const)).sub
        (continuous_const.mul (continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun k _ =>
          ((cH j k).sub continuous_const).abs))
    refine ⟨P, {U | -(c₀ / 4) < δ * (bendGain A N P U - bendGain A N P U₀) -
        (∑ j, (w j)⁻¹) * ∑ j, ∑ k, |H j k U - H j k U₀|}, 0, isOpen_lt continuous_const ch, ?_,
      fun b hb U hU v => ?_⟩
    · simp only [Set.mem_ofPred_eq, sub_self, mul_zero, abs_zero, Finset.sum_const_zero]
      linarith
    · have hU' : -(c₀ / 4) < δ * (bendGain A N P U - bendGain A N P U₀) -
        (∑ j, (w j)⁻¹) * ∑ j, ∑ k, |H j k U - H j k U₀| := hU
      have near := (abs_le.mp (form_bound hw (fun j k => H j k U - H j k U₀)
        (fun j k h => by rw [support j k U h, support j k U₀ h, sub_zero]) v)).1
      have split : ∑ j, ∑ k, (H j k U - H j k U₀) * v j * v k =
          ∑ j, ∑ k, H j k U * v j * v k - ∑ j, ∑ k, H j k U₀ * v j * v k := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ => by ring
      rw [split] at near
      have g0 : c₀ * ∑ j, w j * v j ^ 2 ≤ ∑ j, ∑ k, H j k U₀ * v j * v k +
          δ * (∑ j, w j * v j ^ 2) * bendGain A N P U₀ := good v
      have step := mul_le_mul_of_nonneg_right hU'.le (hW v)
      have base : 3 / 4 * c₀ * ∑ j, w j * v j ^ 2 ≤
          δ * (∑ j, w j * v j ^ 2) * bendGain A N P U + ∑ j, ∑ k, H j k U * v j * v k := by
        linarith
      have := mul_le_mul_of_nonneg_left base hb
      rw [projector_forceGain A symm idem U]
      linarith
  · push Not at still
    obtain ⟨i₀, hi₀, moving⟩ := still
    set P : Direction L T → Direction L T → ℝ := fun i k => if i = k then 1 / 2 else 0 with hP
    set m := forceGain A N P U₀ with hm
    have mpos : 0 < m := by
      rw [hm, hP, half_forceGain]
      have : 0 < ∑ i ∈ N, A.D1 i U₀ ^ 2 :=
        Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨i₀, hi₀, by positivity⟩
      linarith
    refine ⟨P, {U | m / 2 < forceGain A N P U} ∩ {U | bendGain A N P U₀ - 1 < bendGain A N P U},
      max 0 ((3 / 4 * c₀ + M - δ * (bendGain A N P U₀ - 1)) / (δ * (m / 2))),
      (isOpen_lt continuous_const (continuous_forceGain A N P)).inter
        (isOpen_lt continuous_const (continuous_bendGain A N P)), ⟨?_, ?_⟩, fun b hb U hU v => ?_⟩
    · show m / 2 < m
      linarith
    · show bendGain A N P U₀ - 1 < bendGain A N P U₀
      linarith
    · have b0 : 0 ≤ b := (le_max_left _ _).trans hb
      have large := (div_le_iff₀ (mul_pos hδ (half_pos mpos))).mp ((le_max_right _ _).trans hb)
      have h1 : m / 2 < forceGain A N P U := hU.1
      have h2 : bendGain A N P U₀ - 1 < bendGain A N P U := hU.2
      have s1 : b * (δ * (m / 2)) ≤ b * (δ * forceGain A N P U) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1.le hδ.le) b0
      have s2 : δ * (bendGain A N P U₀ - 1) ≤ δ * bendGain A N P U :=
        mul_le_mul_of_nonneg_left h2.le hδ.le
      have s3 : 3 / 4 * c₀ + M ≤ b * (δ * forceGain A N P U) + δ * bendGain A N P U := by linarith
      have s4 := mul_le_mul_of_nonneg_right s3 (hW v)
      have base : 3 / 4 * c₀ * ∑ j, w j * v j ^ 2 ≤
          δ * (∑ j, w j * v j ^ 2) * (b * forceGain A N P U + bendGain A N P U) +
            ∑ j, ∑ k, H j k U * v j * v k := by linarith [lower U v]
      have := mul_le_mul_of_nonneg_left base b0
      linarith

theorem box_of_resting_points (A : SmoothAction L T) (N : Finset (Direction L T))
    {H : Direction L T → Direction L T → Config4 L T → ℝ} (cH : ∀ j k, Continuous (H j k))
    {w : Direction L T → ℝ} (hw : ∀ j, 0 ≤ w j)
    (support : ∀ j k U, w j = 0 ∨ w k = 0 → H j k U = 0) {δ c₀ M : ℝ} (hδ : 0 < δ) (hc : 0 < c₀)
    (lower : ∀ (U : Config4 L T) (v : Direction L T → ℝ),
      -M * ∑ j, w j * v j ^ 2 ≤ ∑ j, ∑ k, H j k U * v j * v k)
    (rest : ∀ U : Config4 L T, (∀ i ∈ N, A.D1 i U = 0) →
      ∃ P : Direction L T → Direction L T → ℝ, (∀ i ∈ N, ∀ k ∈ N, P i k = P k i) ∧
        (∀ i ∈ N, ∀ k ∈ N, ∑ l ∈ N, P i l * P l k = P i k) ∧
        ∀ v : Direction L T → ℝ, c₀ * ∑ j, w j * v j ^ 2 ≤ ∑ j, ∑ k, H j k U * v j * v k +
          δ * (∑ j, w j * v j ^ 2) * -∑ i ∈ N, ∑ k ∈ N, P i k * A.D2 i k U) :
    ∃ b₀ : ℝ, ∀ b, b₀ ≤ b → ∀ (f : Direction L T → Config4 L T → ℝ)
      (Df : Direction L T → Direction L T → Config4 L T → ℝ),
      (∀ i j, HasLinkLeftDeriv i.1 i.2 (f j) (Df i j)) →
      b * c₀ / 2 * ∫ U, (∑ j, w j * f j U ^ 2) * Real.exp (-(A.scale b).S U) ∂configHaar4 L T ≤
        ∫ U, (δ * ∑ j, w j * ∑ i ∈ N, Df i j U ^ 2 + ∑ j, ∑ k, b * H j k U * f j U * f k U) *
          Real.exp (-(A.scale b).S U) ∂configHaar4 L T := by
  choose P V b₁ hV mem near using exists_local_bound A N cH hw support hδ hc lower rest
  obtain ⟨t, χ, Dχ, hχ, one, out⟩ := exists_square_partition V hV mem
  have cE : Continuous fun U => ∑ i ∈ N, ∑ a, Dχ a i U ^ 2 :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun a _ => (hχ a i).2.1.pow 2
  obtain ⟨C, hC⟩ : ∃ C, ∀ U, ∑ i ∈ N, ∑ a, Dχ a i U ^ 2 ≤ C := by
    obtain ⟨W, _, top⟩ := isCompact_univ.exists_isMaxOn (Set.univ_nonempty (α := Config4 L T))
      cE.continuousOn
    exact ⟨_, fun U => top (Set.mem_univ U)⟩
  refine ⟨max (4 * (δ * C) / c₀) (∑ a : t, |b₁ a.1|), fun b hb f Df hf => ?_⟩
  have large : 4 * (δ * C) ≤ b * c₀ := (div_le_iff₀ hc).mp ((le_max_left _ _).trans hb)
  have each : ∀ a : t, b₁ a.1 ≤ b := fun a =>
    (le_abs_self _).trans ((Finset.single_le_sum (f := fun a : t => |b₁ a.1|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ a)).trans ((le_max_right _ _).trans hb))
  set gain := patchedGain (A.scale b) N χ Dχ (fun a i => steer (A.scale b) N (P a.1) i)
    fun a i U => -∑ k ∈ N, P a.1 i k * (A.scale b).D2 i k U with hgain
  have shape : ∀ U, gain U = ∑ a : t, χ a U ^ 2 *
      (b ^ 2 * forceGain A N (P a.1) U + b * bendGain A N (P a.1) U) -
        ∑ i ∈ N, ∑ a, Dχ a i U ^ 2 := by
    intro U
    rw [hgain]
    unfold patchedGain
    simp_rw [Finset.sum_sub_distrib]
    rw [Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.mul_sum, scaled_gain]
  have cgain : Continuous gain := by
    rw [show gain = _ from funext shape]
    exact (continuous_finsetSum _ fun a _ => ((hχ a (default, 0)).1.pow 2).mul
      ((continuous_const.mul (continuous_forceGain A N _)).add
        (continuous_const.mul (continuous_bendGain A N _)))).sub cE
  have point : ∀ (U : Config4 L T) (v : Direction L T → ℝ), b * c₀ / 2 * ∑ j, w j * v j ^ 2 ≤
      δ * (∑ j, w j * v j ^ 2) * gain U + b * ∑ j, ∑ k, H j k U * v j * v k := by
    intro U v
    have hW : 0 ≤ ∑ j, w j * v j ^ 2 :=
      Finset.sum_nonneg fun j _ => mul_nonneg (hw j) (sq_nonneg _)
    have piece : ∀ a : t, χ a U ^ 2 * (3 / 4 * (b * c₀) * ∑ j, w j * v j ^ 2) ≤
        χ a U ^ 2 * (δ * (∑ j, w j * v j ^ 2) *
          (b ^ 2 * forceGain A N (P a.1) U + b * bendGain A N (P a.1) U) +
            b * ∑ j, ∑ k, H j k U * v j * v k) := by
      intro a
      by_cases h : U ∈ V a.1
      · exact mul_le_mul_of_nonneg_left (near a.1 b (each a) U h v) (sq_nonneg _)
      · rw [out a U h]; simp
    have total := Finset.sum_le_sum fun a (_ : a ∈ (Finset.univ : Finset t)) => piece a
    rw [← Finset.sum_mul, one U, one_mul] at total
    simp_rw [mul_add (χ _ U ^ 2) (δ * _ * _) _] at total
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, one U, one_mul] at total
    have factor : ∑ a : t, χ a U ^ 2 * (δ * (∑ j, w j * v j ^ 2) *
        (b ^ 2 * forceGain A N (P a.1) U + b * bendGain A N (P a.1) U)) =
        δ * (∑ j, w j * v j ^ 2) * ∑ a : t, χ a U ^ 2 *
          (b ^ 2 * forceGain A N (P a.1) U + b * bendGain A N (P a.1) U) :=
      Eq.trans (Finset.sum_congr rfl fun a _ => by ring) (Finset.mul_sum _ _ _).symm
    rw [factor] at total
    have cost := mul_le_mul_of_nonneg_left (hC U) (mul_nonneg hδ.le hW)
    have room := mul_le_mul_of_nonneg_right large hW
    rw [shape U, mul_sub]
    linarith
  have cw : Continuous fun U => Real.exp (-(A.scale b).S U) :=
    Real.continuous_exp.comp ((A.scale b).h1 (default, 0)).1.neg
  have cf : ∀ j, Continuous (f j) := fun j => (hf (default, 0) j).1
  have cD : ∀ i j, Continuous (Df i j) := fun i j => (hf i j).2.1
  have escape : ∀ j, δ * w j * ∫ U, gain U * f j U ^ 2 * Real.exp (-(A.scale b).S U)
      ∂configHaar4 L T ≤ δ * w j * ∫ U, (∑ i ∈ N, Df i j U ^ 2) * Real.exp (-(A.scale b).S U)
        ∂configHaar4 L T := fun j =>
    mul_le_mul_of_nonneg_left (patched_escape (A.scale b) N hχ one
      (fun a i => steer_deriv (A.scale b) N (P a.1) i i) fun i => hf i j) (mul_nonneg hδ.le (hw j))
  have total := Finset.sum_le_sum fun j (_ : j ∈ (Finset.univ : Finset (Direction L T))) => escape j
  simp_rw [← integral_const_mul] at total
  have c1 : ∀ j, Continuous fun U => δ * w j * (gain U * f j U ^ 2 *
      Real.exp (-(A.scale b).S U)) := fun j =>
    continuous_const.mul ((cgain.mul ((cf j).pow 2)).mul cw)
  have c2 : ∀ j, Continuous fun U => δ * w j * ((∑ i ∈ N, Df i j U ^ 2) *
      Real.exp (-(A.scale b).S U)) := fun j =>
    continuous_const.mul ((continuous_finsetSum _ fun i _ => (cD i j).pow 2).mul cw)
  have c3 : Continuous fun U => (∑ j, ∑ k, b * H j k U * f j U * f k U) *
      Real.exp (-(A.scale b).S U) :=
    (continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun k _ =>
      ((continuous_const.mul (cH j k)).mul (cf j)).mul (cf k)).mul cw
  have c4 : Continuous fun U => b * c₀ / 2 * ((∑ j, w j * f j U ^ 2) *
      Real.exp (-(A.scale b).S U)) :=
    continuous_const.mul ((continuous_finsetSum _ fun j _ =>
      continuous_const.mul ((cf j).pow 2)).mul cw)
  rw [← integral_sum_continuous _ c1, ← integral_sum_continuous _ c2] at total
  have s1 : Continuous fun U => ∑ j, δ * w j * (gain U * f j U ^ 2 *
    Real.exp (-(A.scale b).S U)) := continuous_finsetSum _ fun j _ => c1 j
  have s2 : Continuous fun U => ∑ j, δ * w j * ((∑ i ∈ N, Df i j U ^ 2) *
    Real.exp (-(A.scale b).S U)) := continuous_finsetSum _ fun j _ => c2 j
  have right : ∫ U, (δ * ∑ j, w j * ∑ i ∈ N, Df i j U ^ 2 +
      ∑ j, ∑ k, b * H j k U * f j U * f k U) * Real.exp (-(A.scale b).S U) ∂configHaar4 L T =
      ∫ U, ∑ j, δ * w j * ((∑ i ∈ N, Df i j U ^ 2) * Real.exp (-(A.scale b).S U)) ∂configHaar4 L T +
      ∫ U, (∑ j, ∑ k, b * H j k U * f j U * f k U) * Real.exp (-(A.scale b).S U)
        ∂configHaar4 L T := by
    rw [← integral_add (integrable_of_continuous s2) (integrable_of_continuous c3)]
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    dsimp only
    rw [add_mul, Finset.mul_sum, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  have left : ∫ U, b * c₀ / 2 * ((∑ j, w j * f j U ^ 2) * Real.exp (-(A.scale b).S U))
      ∂configHaar4 L T ≤
      ∫ U, ∑ j, δ * w j * (gain U * f j U ^ 2 * Real.exp (-(A.scale b).S U)) ∂configHaar4 L T +
      ∫ U, (∑ j, ∑ k, b * H j k U * f j U * f k U) * Real.exp (-(A.scale b).S U)
        ∂configHaar4 L T := by
    rw [← integral_add (integrable_of_continuous s1) (integrable_of_continuous c3)]
    refine integral_mono (integrable_of_continuous c4) (integrable_of_continuous (s1.add c3))
      fun U => ?_
    have p := mul_le_mul_of_nonneg_right (point U fun j => f j U)
      (Real.exp_pos (-(A.scale b).S U)).le
    have e1 : ∑ j, δ * w j * (gain U * f j U ^ 2 * Real.exp (-(A.scale b).S U)) =
        δ * (∑ j, w j * f j U ^ 2) * gain U * Real.exp (-(A.scale b).S U) := by
      rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    have e2 : ∑ j, ∑ k, b * H j k U * f j U * f k U = b * ∑ j, ∑ k, H j k U * f j U * f k U := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    dsimp only at p ⊢
    rw [e1, e2]
    linarith
  rw [← integral_const_mul, right]
  linarith

end YMMassGap.WeakCoupling
