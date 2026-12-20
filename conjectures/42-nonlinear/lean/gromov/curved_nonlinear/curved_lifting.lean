module

public import gromov.curved_nonlinear.curved_open
public import gromov.lifting.local_result
public import gromov.curved.atlas_sum
public import Mathlib.Topology.UrysohnsLemma

@[expose] public section

/-! Curved-target parametric short homotopy lifting (`CurvedLifts`).

For an arbitrary-signature smooth ambient 2-tensor `h` on a target manifold `N^q`,
we lift parametric short homotopies over any compact Hausdorff parameter space `P`:
1. Parametric curved Nash-Moser inversion (`CurvedBatch`, `curved_local_inverse`) on
   coordinate patches using `CurvedMachine` and `SharpClock`.
2. Chart-pair local class `LocalClass C D k Ω` (strong Whitney open, globally inverting
   via glued `chartMachine` operators, and stable under compactly supported parametric
   deformations).
3. Product-box chart-local blending on `P × M` coupled with finite-box weighted target
   repair `g_target = Φ_h(Z) + α(p) β(y) (g - Φ_h(Z))` using `curved_local_inverse`
   and `curved_stationary`.
4. Main results:
   - `curved_open_and_lifts_of_generic_inverts`: any `Generic ∧ Inverts` class `U₀`
     enlarges to `U ⊇ U₀` satisfying `Generic`, `Inverts`, `CurvedLocallyOpen`, and
     `CurvedLifts`.
   - `curved_lifts_compact`: for compact `M`, `CurvedLifts` holds for `U₀` directly. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets Gromov.Nash Gromov.Lifting

namespace Gromov.CurvedNonlinear

variable {n q k m d j i : ℕ}
variable {P Q : Type} [TopologicalSpace P] [TopologicalSpace Q]
variable {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (R n) M] [ChartedSpace (R q) N]

open Metric
open Gromov.Curved (value value_jet)

/-! ### 1. Parametric smoothness (`Family` and `CurvedMaps`) utilities -/

lemma family_comp_smooth {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : P → R n → E} {u : E → F} {p : P} {x : R n}
    (hf : Family f p x) (hu : Reg u (f p x)) :
    Family (fun a => u ∘ f a) p x := by
  have hc : ContinuousAt (Function.uncurry f) (p, x) := hf.value
  have h := hf.reg.and (hc.eventually hu)
  constructor
  · exact h.mono fun z hz => hz.2.comp z.2 hz.1
  intro j
  clear h
  induction j using Nat.strong_induction_on generalizing F u with
  | ind j ih =>
    cases j with
    | zero => exact JointAt.zero.mpr (hu.atPt.continuousAt.tendsto.comp hc.tendsto)
    | succ j =>
      apply JointAt.succ.mpr
      have h := hf.reg.and (hc.eventually hu)
      have hu' : Reg (fderiv ℝ u) (f p x) := hu.mono fun _ hw => hw.fderiv_right (by simp)
      have H₁ : ToOrder j (fun a => fderiv ℝ u ∘ f a) p x :=
        ⟨h.mono fun z hz => (hz.2.fderiv_right (by simp)).comp z.2 hz.1,
          fun i hi => @ih i (Nat.lt_succ_of_le hi) (E →L[ℝ] F) _ _ (fderiv ℝ u) hu'⟩
      refine (H₁.bilin (hf.deriv.toOrder j)
        (ContinuousLinearMap.compL ℝ _ _ _)).congr ?_
      filter_upwards [eventually_eventually_nhds.mpr h] with z hz
      have hv := (continuousAt_const (y := z.1) |>.prodMk_nhds (continuousAt_id (x := z.2)))
      filter_upwards [hv.eventually hz] with w hw
      exact (fderiv_comp w (hw.2.differentiableAt (by simp))
        (hw.1.differentiableAt (by simp))).symm

lemma family_curved_induced {h : R q → Mat q} {X : P → R n → R q} {p : P} {x : R n}
    (hX : Family X p x) (hh : Reg h (X p x)) :
    Family (fun a => Curved.induced h (X a)) p x := by
  have h1 := (family_comp_smooth hX hh).bilin hX.deriv (curvedTri n q)
  have h2 := h1.bilin hX.deriv (ContinuousLinearMap.id ℝ ((R n →L[ℝ] R q) →L[ℝ] Mat n))
  exact h2.congr (Eventually.of_forall fun _ _ => rfl)

lemma family_param_const {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α : P → F} {p : P} {x : R n} (hα : ContinuousAt α p) :
    Family (fun a (_ : R n) => α a) p x := by
  refine ⟨Eventually.of_forall fun _ => contDiffAt_const, fun j => ?_⟩
  cases j with
  | zero => exact JointAt.zero.mpr (hα.comp continuousAt_fst)
  | succ j =>
    have heq : (fun z : P × R n => iteratedFDeriv ℝ (j + 1) (fun _ : R n => α z.1) z.2) =
        fun _ => 0 := by
      funext z
      exact congrFun (iteratedFDeriv_const_of_ne (𝕜 := ℝ) (E := R n) (Nat.succ_ne_zero j) (α z.1)) z.2
    rw [JointAt, heq]
    exact continuousAt_const

lemma family_smul_param {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α : P → ℝ} {f : P → R n → F} {p : P} {x : R n}
    (hα : ContinuousAt α p) (hf : Family f p x) :
    Family (fun a y => α a • f a y) p x :=
  (family_param_const hα).bilin hf (ContinuousLinearMap.lsmul ℝ ℝ)

lemma family_congr_nhds {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : P → R n → F} {p : P} {x : R n}
    (hf : Family f p x) (he : ∀ᶠ z : P × R n in 𝓝 (p, x), f z.1 =ᶠ[𝓝 z.2] g z.1) :
    Family g p x :=
  ⟨(hf.reg.and he).mono fun _ hz => hz.1.congr_of_eventuallyEq hz.2.symm,
    fun j => (hf.joint j).congr he⟩

lemma CurvedMaps.mono {U V : Set M} {X : P → M → N}
    (hX : CurvedMaps n q U X) (hVU : V ⊆ U) : CurvedMaps n q V X :=
  ⟨hX.1.mono (prod_mono Subset.rfl hVU), fun c d p x hx hy hd => hX.2 c d p x hx (hVU hy) hd⟩

lemma CurvedMaps.reparam {U : Set M} {X : P → M → N} {r : Q → P}
    (hX : CurvedMaps n q U X) (hr : Continuous r) : CurvedMaps n q U (X ∘ r) := by
  refine ⟨?_, fun c d p x hx hy hd => (hX.2 c d (r p) x hx hy hd).reparam hr.continuousAt rfl⟩
  have hm : Continuous (fun z : Q × M => (r z.1, z.2)) :=
    (hr.comp continuous_fst).prodMk continuous_snd
  exact hX.1.comp hm.continuousOn fun z hz => ⟨trivial, hz.2⟩

lemma CurvedMaps.smooth {X : P → M → N} (hX : CurvedMaps n q Set.univ X) (p : P) :
    Curved.Smooth n q (X p) := by
  refine ⟨?_, fun c d x hx => ?_⟩
  · have hc : Continuous (fun y : M => (p, y)) := continuous_const.prodMk continuous_id
    exact continuousOn_univ.mp (hX.1.comp hc.continuousOn fun _ _ => ⟨trivial, trivial⟩)
  · exact (hX.2 c d p x hx.1 trivial hx.2).atPt.contDiffWithinAt

lemma CurvedMaps.cont_uncurry {X : P → M → N} (hX : CurvedMaps n q Set.univ X) :
    Continuous (fun z : P × M => X z.1 z.2) := by
  rw [← continuousOn_univ]
  simpa [univ_prod_univ] using hX.1

lemma CurvedMaps.cont_open {U : Set M} {X : P → M → N}
    (hU : IsOpen U) (hX : CurvedMaps n q U X) {p : P} {y : M} (hy : y ∈ U) :
    ContinuousAt (fun z : P × M => X z.1 z.2) (p, y) :=
  hX.1.continuousAt ((isOpen_univ.prod hU).mem_nhds ⟨trivial, hy⟩)

/-! ### 2. Parametric curved Nash-Moser (`CurvedBatch` and `curved_local_inverse`) -/

structure CurvedBatch {h : R q → Mat q} {S : CurvedMachine n h k} (Z : CurvedSetup S m)
    (c : SharpClock k m) (X : P → R n → R q) (g : P → R n → Mat n) : Prop where
  run : ∀ a, CurvedRun Z c (X a) (g a)
  base : On Z.outer X
  target : On Z.outer g

namespace CurvedBatch

variable {h : R q → Mat q} {S : CurvedMachine n h k} {Z : CurvedSetup S m} {c : SharpClock k m}
  {X : P → R n → R q} {g : P → R n → Mat n}

lemma bounds [CompactSpace P] (H₀ : CurvedBatch Z c X g) (j : ℕ) :
    ∃ B, 1 ≤ B ∧ ∀ a, DataBound Z.outer (X a) (g a) j B :=
  uniform_bounds Z.compact.cthickening H₀.base H₀.target j

theorem rapid [CompactSpace P] (H₀ : CurvedBatch Z c X g) (hd : sharpPower k m ≤ d) :
    ∀ᶠ i in atTop, ∀ a, CurvedError h c (X a) (g a) (curvedPath S c (X a) (g a) i) k i d := by
  induction d, hd using Nat.le_induction with
  | base => exact Eventually.of_forall fun i a => (H₀.run a).error i
  | succ d hd ih =>
    obtain ⟨B, hB, hdata⟩ := H₀.bounds (sharpNeeded k m d)
    obtain ⟨C, H⟩ := Z.improvement hd hB
    obtain ⟨N, hN⟩ := eventually_atTop.1
      ((ih.and (eventually_ge_atTop (sharpDepth k m d))).and (c.improve C d))
    filter_upwards [eventually_ge_atTop (N + 1)] with i hi'
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
    obtain ⟨⟨hi, hp⟩, hc⟩ := hN i (by omega)
    intro a
    have R₀ := H₀.run a
    exact (H R₀.toCurvedInput (hdata a) (R₀.valid i) (R₀.valid (i + 1))
      (hp.trans (Nat.le_add_left _ _)) (hi a)).mono le_rfl hc

theorem majorant [CompactSpace P] (H₀ : CurvedBatch Z c X g) (j : ℕ) :
    ∃ v : ℕ → ℝ, Summable v ∧ ∀ i a, Bound j (curvedIncrement S c (X a) (g a) i) (v i) := by
  let d := sharpPower k m + (j + 2)
  let A := (Ksmooth n q j).cost
  let b := fun i => A * c.t i ^ j * (2 : ℝ) ^ sharpPasses k m i * (Z.D / c.t i ^ sharpPower k m)
  let w := fun i => A * Z.D * (decay i / c.t 0)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (H₀.rapid (d := d) (Nat.le_add_right _ _))
  refine ⟨fun i => if N ≤ i then w i else b i, ?_, ?_⟩
  · have hs : Summable w := (summable_decay.div_const _).mul_left _
    refine hs.congr_atTop ?_
    filter_upwards [eventually_ge_atTop N] with i hi
    simp [hi]
  · intro i a
    have R₀ := H₀.run a
    dsimp only
    split
    · rename_i hi
      have hA := zero_le_one.trans (Ksmooth n q j).pos
      have hp := c.pos i
      have hD := Z.nonneg
      refine (R₀.term j i (hN i hi a)).mono ?_
      apply le_trans _ (show A * Z.D * (1 / c.t i) ≤ w i from
        mul_le_mul_of_nonneg_left (c.tail i) (mul_nonneg hA hD))
      rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ (by positivity) hp]
      calc
        _ ≤ A * c.t i ^ j * c.t i * Z.D * c.t i := by
          unfold A
          gcongr
          exact c.cost i
        _ = A * Z.D * 1 * c.t i ^ (j + 2) := by rw [pow_add]; ring
        _ ≤ _ := by
          have ht := c.one i
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht (by unfold d; omega))
            (by unfold A; positivity)
    · exact R₀.term j i (R₀.error i)

lemma next (H : CurvedBatch Z c X g) {v : P → R n → R q}
    (hv : ∀ a x, Family v a x) (hi : ∀ a, CurvedStage Z c i (v a)) (p : P) (x : R n) :
    Family (fun a => c.update i (S.correction (X a + v a) (g a))) p x := by
  apply smooth_family (K := zone Z.K Z.δ i) Z.compact.cthickening
    (fun a => (H.run a).toCurvedInput.smooth (hi a))
    (fun a => (H.run a).toCurvedInput.vanish (hi a))
    _ (c.pos i)
  intro a y hy
  have hw := Z.sub i hy
  have hx := (H.base a y hw).add (hv a y)
  have hd := Z.P.inside ((H.run a).guard y hw (v a) (hi a).smooth.contDiffAt ((hi a).small y))
  have hh := S.metric_reg (S.val_in_target hd)
  have he := (H.target a y hw).sub (family_curved_induced hx hh)
  have hpair : ContinuousAt (fun z : P × R n => (z.2, jet k (X z.1 + v z.1) z.2)) (a, y) :=
    continuousAt_snd.prodMk (hx.jets k)
  exact ((S.coeff_reg hd).atPt.continuousAt.comp
    (f := fun z : P × R n => (z.2, jet k (X z.1 + v z.1) z.2)) hpair).clm_apply (he.jets k)

lemma stages (H : CurvedBatch Z c X g) (i : ℕ) (p : P) (x : R n) :
    Family (fun a => curvedPath S c (X a) (g a) i) p x := by
  induction i generalizing p x with
  | zero =>
    exact Family.const (v := (0 : R n → R q)) (Reg.of_global contDiff_const)
  | succ i ih =>
    exact (ih p x).add (H.next ih (fun a => (H.run a).valid i) p x)

lemma term (H : CurvedBatch Z c X g) (i : ℕ) (p : P) (x : R n) :
    Family (fun a => curvedIncrement S c (X a) (g a) i) p x :=
  H.next (H.stages i) (fun a => (H.run a).valid i) p x

theorem limit [CompactSpace P] (H : CurvedBatch Z c X g) (p : P) (x : R n) :
    Family (fun a => curvedSolution S c (X a) (g a)) p x := by
  refine ⟨Eventually.of_forall fun z => (H.run z.1).limit_smooth.contDiffAt, fun j => ?_⟩
  choose v hv h using H.majorant
  have hc : Continuous (fun z : P × R n =>
      ∑' i, iteratedFDeriv ℝ j (curvedIncrement S c (X z.1) (g z.1) i) z.2) :=
    continuous_tsum (fun i => continuous_iff_continuousAt.mpr fun z =>
      (H.term i z.1 z.2).joint j) (hv j) (fun i z => h j i z.1 z.2)
  apply ContinuousAt.congr hc.continuousAt
  filter_upwards with z
  exact (iteratedFDeriv_tsum_apply (N := ⊤) ((H.run z.1).smooth)
    (fun a _ => hv a) (fun a i y _ => h a i z.1 y) (by simp) (x := z.2) (k := j)).symm

end CurvedBatch

lemma curved_uniform_guard [CompactSpace P] {h : R q → Mat q} (S : CurvedMachine n h k)
    {L : Set (R n)} {X : Time × P → R n → R q} (hL : IsCompact L) (hx : On L X)
    (hi : ∀ a, ∀ x ∈ L, (x, jet k (X (0, a)) x) ∈ S.domain) :
    ∃ (W : S.Region) (δ : ℝ), 0 < δ ∧
      ∀ᶠ t in 𝓝 (0 : Time), ∀ p, ∀ x ∈ L, ∀ v : R n → R q, ContDiffAt ℝ ∞ v x →
        Control k v x δ → (x, jet k (X (t, p) + v) x) ∈ W.carrier := by
  let : ProperSpace (Inputs n q k) := FiniteDimensional.proper ℝ _
  let f := fun z : P × R n => (z.2, jet k (X (0, z.1)) z.2)
  have hc : IsCompact (f '' (univ ×ˢ L)) := by
    refine (isCompact_univ.prod hL).image_of_continuousOn fun z hz => ?_
    have hu : Continuous (fun w : P × R n => (((0 : Time), w.1), w.2)) :=
      (continuous_const.prodMk continuous_fst).prodMk continuous_snd
    have h2 : ContinuousAt (fun w : P × R n => jet k (X (0, w.1)) w.2) z :=
      ((hx (0, z.1) z.2 hz.2).jets k).tendsto.comp hu.continuousAt.tendsto
    exact (continuousAt_snd.prodMk h2).continuousWithinAt
  obtain ⟨η, hη, hh⟩ := hc.exists_cthickening_subset_open S.isOpen
    (image_subset_iff.mpr fun z hz => hi _ _ hz.2)
  have he : ∀ᶠ t in 𝓝 (0 : Time), ∀ p, ∀ x ∈ L,
      dist (jet k (X (t, p)) x) (jet k (X (0, p)) x) < η / 2 := by
    refine over_set (B := fun z => dist (jet k (X z.1) z.2) (jet k (X (0, z.1.2)) z.2) < η / 2) hL ?_
    intro p x hy
    have hu : Continuous (fun w : (Time × P) × R n => (((0 : Time), w.1.2), w.2)) :=
      (continuous_const.prodMk continuous_fst.snd).prodMk continuous_snd
    have h1 := (hx (0, p) x hy).jets k
    have hv : ContinuousAt (fun w : (Time × P) × R n => jet k (X (0, w.1.2)) w.2) ((0, p), x) :=
      h1.tendsto.comp (hu.continuousAt (x := ((0, p), x))).tendsto
    exact (h1.dist hv).eventually (gt_mem_nhds (by simp; positivity))
  refine ⟨⟨_, hc.cthickening, hh⟩, η / 2, by positivity, ?_⟩
  filter_upwards [he] with t ht
  intro p x hy v hv hb
  apply closedBall_subset_cthickening
    (mem_image_of_mem f (show (p, x) ∈ univ ×ˢ L from ⟨trivial, hy⟩)) η
  rw [mem_closedBall, Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_eq_norm_sub,
    jet_add (hx _ _ hy).atPt hv, add_sub_right_comm]
  exact (norm_add_le _ _).trans ((add_le_add (show ‖jet k (X (t, p)) x - jet k (X (0, p)) x‖ ≤ η / 2 by
    rw [← dist_eq_norm_sub]; exact (ht p x hy).le) (control_iff.mp hb)).trans (by linarith))

lemma curved_uniform_error [CompactSpace P] {h : R q → Mat q} (S : CurvedMachine n h k)
    {K L : Set (R n)} {X : Time × P → R n → R q} {g : Time × P → R n → Mat n}
    (hK : IsCompact K) (hKL : K ⊆ L) (hx : On L X) (hg : On L g)
    (htarg : ∀ p, ∀ x ∈ K, X (0, p) x ∈ S.target)
    (ho : ∀ a, ∀ x ∉ K, g a x = Curved.induced h (X a) x)
    (he : ∀ p, g (0, p) = Curved.induced h (X (0, p)))
    (j : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 (0 : Time), ∀ p, Small j (g (t, p) - Curved.induced h (X (t, p))) ε := by
  let e := fun a => g a - Curved.induced h (X a)
  have H : ∀ᶠ t in 𝓝 (0 : Time), ∀ p, ∀ x ∈ K, ‖jet j (e (t, p)) x‖ < ε := by
    refine over_set (B := fun z => ‖jet j (e z.1) z.2‖ < ε) hK ?_
    intro p x hy
    have hh := S.metric_reg (htarg p x hy)
    have hu := ((hg (0, p) x (hKL hy)).sub (family_curved_induced (hx _ _ (hKL hy)) hh)).jets j
    exact hu.norm.eventually (gt_mem_nhds (by
      change ‖jet j (g (0, p) - Curved.induced h (X (0, p))) x‖ < ε
      rw [he, sub_self, jet_zero (EventuallyEq.refl _ _), norm_zero]
      exact hε))
  filter_upwards [H] with t ht
  intro p x
  apply control_iff.mpr
  by_cases hy : x ∈ K
  · exact (ht p x hy).le
  have h1 : Off K (e (t, p)) := fun y h => sub_eq_zero.mpr (ho _ y h)
  change ‖jet j (e (t, p)) x‖ ≤ ε
  rw [jet_zero (h1.near hK.isClosed hy), norm_zero]
  exact hε.le

/-- Parametric curved-target Nash-Moser local inverse with arbitrary target `C^{k+1}`
bound `η_u > 0` on the correction `u`. -/
theorem curved_local_inverse [CompactSpace P] {h : R q → Mat q} (S : CurvedMachine n h k)
    {K L : Set (R n)} {X : Time × P → R n → R q} {g : Time × P → R n → Mat n}
    (hK : IsCompact K) (hL : IsCompact L) (hKL : K ⊆ interior L)
    (hx : On L X) (hg : On L g)
    (hi : ∀ p, ∀ x ∈ L, (x, jet k (X (0, p)) x) ∈ S.domain)
    (hs : ∀ a, ∀ x ∈ L, ∀ᶠ y in 𝓝 x, ∀ i l, g a y i l = g a y l i)
    (ho : ∀ a, ∀ x ∉ K, g a x = Curved.induced h (X a) x)
    (he : ∀ p, g (0, p) = Curved.induced h (X (0, p)))
    {η_u : ℝ} (hη_u : 0 < η_u) :
    ∃ (r : Clip) (u : Time × P → R n → R q),
      (∀ a x, Family u a x) ∧
      (∀ a, Off L (u a)) ∧
      (∀ a, Small (k + 1) (u a) η_u) ∧
      (∀ a, Curved.induced h (X (r.re a) + u a) = g (r.re a)) ∧
      (∀ a, g (r.re a) = Curved.induced h (X (r.re a)) → u a = 0) := by
  obtain ⟨W, η, hη, hW⟩ := curved_uniform_guard S hL hx hi
  obtain ⟨d_sep, hd_sep, hL'⟩ := hK.exists_cthickening_subset_open isOpen_interior hKL
  obtain ⟨D, hD⟩ := W.compact.exists_bound_of_continuousOn
    (S.regular.continuousOn.mono W.inside)
  obtain ⟨C_cf, hC_cf1, hC_cf⟩ := Nash.compact_control W.compact
    (fun z hz => (S.coeff_reg (W.inside hz)).atPt) (k + 1 + sharpStart k (k + 1))
  obtain ⟨M_h, hM_h1, hM_h⟩ := Nash.compact_control W.targetCompact
    (fun y hy => (S.metric_reg (W.targetInside hy)).atPt)
    (max (k + 2) (2 * k + 1 + sharpStart k (k + 1)))
  obtain ⟨B, hB, hdata⟩ := uniform_bounds hL hx hg (sharpOrder k (k + 1))
  obtain ⟨R_x, hRx⟩ := hL.exists_bound_of_continuousOn continuousOn_id
  let δ := min (min (d_sep / 2) η) η_u
  have hδ_pos : 0 < δ := by unfold δ; positivity
  have hw_sub : cthickening (δ * 2) K ⊆ L := by
    have h1 : δ * 2 ≤ d_sep := by
      have : δ ≤ d_sep / 2 := (min_le_left _ _).trans (min_le_left _ _)
      linarith
    exact (cthickening_mono h1 K).trans (hL'.trans interior_subset)
  let Z : CurvedSetup S (k + 1) :=
    { hm := le_rfl
      K := K
      compact := hK
      δ := δ
      pos := hδ_pos
      P := W
      D := max 0 D
      nonneg := le_max_left _ _
      coeff := fun z hz => (hD z hz).trans (le_max_right _ _)
      C_coeff := C_cf
      C_coeff_pos := hC_cf1
      coeff_high := hC_cf
      M_h := M_h
      M_h_pos := hM_h1
      metric_bound := hM_h
      B := B
      large := hB
      R_x := max 1 R_x
      R_x_large := le_max_left _ _
      outer_bound := fun x hx' => (hRx x (hw_sub hx')).trans (le_max_right _ _) }
  obtain ⟨c, _, Hrun⟩ := Z.run_quantitative
  have htarg : ∀ p, ∀ x ∈ K, X (0, p) x ∈ S.target :=
    fun p x hxK => S.val_in_target (hi p x (hKL.trans interior_subset hxK))
  have ha := curved_uniform_error S hK (hKL.trans interior_subset) hx hg htarg ho he k
    (one_div_pos.mpr (pow_pos (c.pos 0) (sharpPower k (k + 1))))
  obtain ⟨r, hr⟩ := clip (hW.and ha)
  have hu : CurvedBatch Z c (X ∘ r.re) (g ∘ r.re) := by
    refine ⟨?_,
      fun a x h' => (hx (r.re a) x (hw_sub h')).reparam r.continuous.continuousAt rfl,
      fun a x h' => (hg (r.re a) x (hw_sub h')).reparam r.continuous.continuousAt rfl⟩
    rintro ⟨t, p⟩
    refine Hrun ⟨fun x hy => (hx _ x (hw_sub hy)).spatial,
      fun x hy => (hg _ x (hw_sub hy)).spatial,
      fun x hy => hs _ x (hw_sub hy), ho _, fun x hy => hdata _ x (hw_sub hy), ?_⟩ ((hr t).2 p)
    exact fun x hy v hv hb => (hr t).1 p x (hw_sub hy) v hv
      (hb.mono (Nat.le_succ _) ((min_le_left _ _).trans (min_le_right _ _)))
  refine ⟨r, fun a => curvedSolution S c (X (r.re a)) (g (r.re a)), hu.limit,
    fun a x hy => (hu.run a).off_outer x (fun h1 => hy (hw_sub h1)),
    fun a => ((hu.run a).small).mono le_rfl (min_le_right _ _),
    fun a => (hu.run a).exact, ?_⟩
  intro a he'
  dsimp only
  rw [he']
  exact curved_stationary S c _

/-! ### 3. Local jet-test class `LocalClass C D k Ω`: openness, inversion, stability -/

/-- Chart-pair local class: smooth maps whose `k`-jets on `C.K i ∩ f ⁻¹' D.K j` lie in
the open set `Ω (C.chart i) (D.chart j) ⊆ Inputs n q k`. -/
def LocalClass (C : Cover n M) (D : Cover q N) (k : ℕ)
    (Ω : Chart n M → Chart q N → Set (Inputs n q k)) : Set (M → N) :=
  { f | Curved.Smooth n q f ∧
    ∀ i j, ∀ y ∈ C.K i, f y ∈ D.K j →
      Curved.Atlas.input k f (C.chart i) (D.chart j) ((C.chart i).val y) ∈
        Ω (C.chart i) (D.chart j) }

lemma preserve_input
    {f : M → N} (hf : Curved.Smooth n q f) {c : Chart n M} {d : Chart q N} {K : Set M}
    (hK : IsCompact K) (hc : K ⊆ c.val.source) (hd : MapsTo f K d.val.source)
    {A : Set (Inputs n q k)} (hA : IsOpen A)
    (he : ∀ x ∈ K, Curved.Atlas.input k f c d (c.val x) ∈ A) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ g : M → N,
      (∀ x ∈ K, ‖Curved.Atlas.atPoint k f c d x - Curved.Atlas.atPoint k g c d x‖ < ε) →
      ∀ x ∈ K, Curved.Atlas.input k g c d (c.val x) ∈ A := by
  let inp := fun x : M => Curved.Atlas.input k f c d (c.val x)
  have hh : ContinuousOn inp K := fun x hx =>
    ((c.val.continuousAt (hc hx)).prodMk (Curved.Atlas.at_cont hf (hc hx) (hd hx))).continuousWithinAt
  have hs : inp '' K ⊆ A := by rintro _ ⟨x, hx, rfl⟩; exact he x hx
  obtain ⟨ε, hε, hu⟩ := (hK.image_of_continuousOn hh).exists_thickening_subset_open hA hs
  refine ⟨ε, hε, fun g hg x hx => hu (mem_thickening_iff.mpr ⟨inp x, ⟨x, hx, rfl⟩, ?_⟩)⟩
  change dist (c.val x, Curved.Atlas.atPoint k g c d x) (c.val x, Curved.Atlas.atPoint k f c d x) < ε
  rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_comm, dist_eq_norm_sub]
  exact hg x hx

/-- `LocalClass C D k Ω` is open in the strong Whitney topology whenever every `Ω c d` is open. -/
theorem localClass_open
    [Nonempty M] [T2Space M] [SecondCountableTopology M] [T2Space N]
    {C : Cover n M} {D : Cover q N} {Ω : Chart n M → Chart q N → Set (Inputs n q k)}
    (hΩ : ∀ c d, IsOpen (Ω c d)) {f : M → N} (hf : f ∈ LocalClass C D k Ω) :
    ∃ w : Curved.Window n q f, ∀ g, Curved.Smooth n q g → Curved.Close w g →
      g ∈ LocalClass C D k Ω := by
  obtain ⟨P, _⟩ := Curved.Atlas.plan C D (O := fun _ => (Set.univ : Set (Tower n k (R q))))
    (fun _ => isOpen_univ) hf.1
  have htol (i : ℕ) : ∃ ε : ℝ, 0 < ε ∧ ∀ g : M → N,
      (∀ x ∈ P.L i, g x ∈ (P.right i).val.source ∧
        ‖Curved.Atlas.atPoint k f (P.left i) (P.right i) x -
          Curved.Atlas.atPoint k g (P.left i) (P.right i) x‖ < ε) →
      MapsTo g (P.L i) (P.V i) ∧
        ∀ x ∈ P.K i, x ∈ C.K (P.src i) → g x ∈ D.K (P.dst i) →
          Curved.Atlas.input k g (P.left i) (P.right i) ((P.left i).val x) ∈
            Ω (P.left i) (P.right i) := by
    let c := P.left i
    let d := P.right i
    have hc : P.L i ⊆ c.val.source := P.source i
    have hd : MapsTo f (P.L i) d.val.source := P.maps P.safe_start i
    let A₁ : Set (Tower n k (R q)) :=
      value n k (R q) ⁻¹' (d.val.target ∩ d.val.symm ⁻¹' P.V i)
    have hA₁ : IsOpen A₁ :=
      (d.val.symm.isOpen_inter_preimage (P.opened i)).preimage (value n k (R q)).continuous
    have he₁ (x : M) (hx : x ∈ P.L i) : Curved.Atlas.atPoint k f c d x ∈ A₁ := by
      change value n k (R q) (Curved.Atlas.atPoint k f c d x) ∈ d.val.target ∩ d.val.symm ⁻¹' P.V i
      rw [Curved.Atlas.value_at (hc hx)]
      exact ⟨d.val.map_source (hd hx), show d.val.symm (d.val (f x)) ∈ P.V i by
        rw [d.val.left_inv (hd hx)]; exact P.fits i hx⟩
    obtain ⟨δ₁, hδ₁, ht₁⟩ := Curved.Atlas.preserve_test hf.1 (P.large i) hc hd hA₁ he₁
    let K' := P.K i ∩ C.K (P.src i)
    have hK' : IsCompact K' := (P.compact i).inter_right (C.compact _).isClosed
    have hK'c : K' ⊆ c.val.source := (inter_subset_left.trans (P.small i)).trans hc
    have hK'd : MapsTo f K' d.val.source := hd.mono_left (inter_subset_left.trans (P.small i))
    let A₂ : Set (Inputs n q k) :=
      {z | value n k (R q) z.2 ∈ d.val.target ∧
        (d.val.symm (value n k (R q) z.2) ∈ D.K (P.dst i) → z ∈ Ω c d)}
    have hA₂ : IsOpen A₂ := by
      have h1 : IsOpen {z : Inputs n q k | value n k (R q) z.2 ∈ d.val.target ∧
          d.val.symm (value n k (R q) z.2) ∈ (D.K (P.dst i))ᶜ} :=
        (d.val.symm.isOpen_inter_preimage (D.compact _).isClosed.isOpen_compl).preimage
          ((value n k (R q)).continuous.comp continuous_snd)
      have h2 : IsOpen ({z : Inputs n q k | value n k (R q) z.2 ∈ d.val.target} ∩ Ω c d) :=
        (d.val.open_target.preimage ((value n k (R q)).continuous.comp continuous_snd)).inter (hΩ c d)
      convert h1.union h2 using 1
      ext z
      by_cases hz : value n k (R q) z.2 ∈ d.val.target
      · by_cases hdk : d.val.symm (value n k (R q) z.2) ∈ D.K (P.dst i) <;>
          simp [A₂, hz, hdk]
      · simp [A₂, hz]
    have he₂ (x : M) (hx : x ∈ K') : Curved.Atlas.input k f c d (c.val x) ∈ A₂ := by
      refine ⟨?_, fun hdk => ?_⟩
      · dsimp only [Curved.Atlas.input]
        rw [value_jet]
        change d.val (f (c.val.symm (c.val x))) ∈ d.val.target
        rw [c.val.left_inv (hK'c hx)]
        exact d.val.map_source (hK'd hx)
      · dsimp only [Curved.Atlas.input] at hdk
        rw [value_jet] at hdk
        have hfx : f x ∈ D.K (P.dst i) := by
          have : d.val.symm (d.val (f (c.val.symm (c.val x)))) ∈ D.K (P.dst i) := hdk
          rwa [c.val.left_inv (hK'c hx), d.val.left_inv (hK'd hx)] at this
        exact hf.2 (P.src i) (P.dst i) x hx.2 hfx
    obtain ⟨δ₂, hδ₂, ht₂⟩ := preserve_input hf.1 hK' hK'c hK'd hA₂ he₂
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun g hg => ⟨?_, ?_⟩⟩
    · intro x hx
      have hu := ht₁ g (fun z hz => (lt_min_iff.mp (hg z hz).2).1) x hx
      have hv : d.val.symm (value n k (R q) (Curved.Atlas.atPoint k g c d x)) ∈ P.V i := hu.2
      rwa [Curved.Atlas.value_at (hc hx), d.val.left_inv (hg x hx).1] at hv
    · intro x hx hxc hgd
      have hu := ht₂ g (fun z hz => (lt_min_iff.mp (hg z (P.small i hz.1)).2).2) x ⟨hx, hxc⟩
      apply hu.2
      dsimp only [Curved.Atlas.input]
      rw [value_jet]
      change d.val.symm (d.val (g (c.val.symm (c.val x)))) ∈ D.K (P.dst i)
      rwa [c.val.left_inv (hK'c ⟨hx, hxc⟩), d.val.left_inv (hg x (P.small i hx)).1]
  choose ε hε he using htol
  let w : Curved.Window n q f :=
    ⟨k, P.left, P.right, P.L, P.large, P.localFinite, P.source, P.maps P.safe_start, ε, hε⟩
  refine ⟨w, fun g hg hc => ⟨hg, fun a b y ha hb => ?_⟩⟩
  have hsafe : ∀ i, MapsTo g (P.L i) (P.V i) := fun i => (he i g (hc i)).1
  obtain ⟨r, hsrc, hdst, hrK⟩ := P.enough g hsafe a b y ha hb
  subst hsrc; subst hdst
  exact (he r g (hc r)).2 y hrK ha hb

/-- Gluing chart-pair `CurvedMachine` operators over `(C, D)` yields `Curved.Inverts n h`
on `LocalClass C D k (fun c d => (S c d).domain)`. -/
theorem localClass_inverts
    [IsManifold 𝓘(ℝ, R n) ∞ M] [IsManifold 𝓘(ℝ, R q) ∞ N]
    {C : Cover n M} {D : Cover q N} {ρ : Partition n M} {σ : Partition q N}
    {h : Tensors q N} (hh : SmoothTensor h)
    (hρ : Inside ρ C) (hσ : Inside σ D)
    (S : ∀ (_ : Chart n M) (d : Chart q N), CurvedMachine n (h d) k) :
    Curved.Inverts n h (LocalClass C D k (fun c d => (S c d).domain)) := by
  let U := LocalClass C D k (fun c d => (S c d).domain)
  let localField (i j : ℕ) (f : M → N) (t : Tensors n M) (u : R n) : R q :=
    (S (C.chart i) (D.chart j)).coeff
      (Curved.Atlas.input k f (C.chart i) (D.chart j) u)
      (jet k (Curved.Atlas.datum ρ σ i j (C.chart i) f t) u)
  let sectionTerm (i j : ℕ) (f : M → N) (t : Tensors n M) (d : Chart q N) (x : M) : R q :=
    fderiv ℝ (changeCoord (D.chart j) d) ((D.chart j).val (f x))
      (localField i j f t ((C.chart i).val x))
  let valid (i j : ℕ) (c : Chart n M) (d : Chart q N) : Set (Inputs n q k) :=
    {z | z.1 ∈ overlap c (C.chart i) ∧ Curved.Atlas.pos z ∈ overlap d (D.chart j) ∧
      (changeCoord c (C.chart i) z.1, Curved.Atlas.rebase c (C.chart i) d (D.chart j) z) ∈
        (S (C.chart i) (D.chart j)).domain}
  let region (c : Chart n M) (d : Chart q N) : Set (Inputs n q k) :=
    {z | z.1 ∈ c.val.target ∧ Curved.Atlas.pos z ∈ d.val.target ∧
      ∀ i ∈ ρ.fintsupport (c.val.symm z.1),
        ∀ j ∈ σ.fintsupport (d.val.symm (Curved.Atlas.pos z)), z ∈ valid i j c d}
  let part (i j : ℕ) (c : Chart n M) (d : Chart q N) : Rule n q k k := fun z =>
    (fderiv ℝ (changeCoord (D.chart j) d) (changeCoord d (D.chart j) (Curved.Atlas.pos z))).comp
      (((S (C.chart i) (D.chart j)).coeff
          (changeCoord c (C.chart i) z.1, Curved.Atlas.rebase c (C.chart i) d (D.chart j) z)).comp
        (Curved.Atlas.data ρ σ i j c (C.chart i) d z))
  let rule (c : Chart n M) (d : Chart q N) : Rule n q k k := fun z =>
    ∑ i ∈ ρ.fintsupport (c.val.symm z.1),
      ∑ j ∈ σ.fintsupport (d.val.symm (Curved.Atlas.pos z)), part i j c d z
  let assemble (f : M → N) (t : Tensors n M) (d : Chart q N) (x : M) : R q :=
    ∑ i ∈ ρ.fintsupport x, ∑ j ∈ σ.fintsupport (f x), sectionTerm i j f t d x
  have hvalid_open (i j : ℕ) (c : Chart n M) (d : Chart q N) : IsOpen (valid i j c d) := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    have hpair_cont : ContinuousAt
        (fun w : Inputs n q k =>
          (changeCoord c (C.chart i) w.1, Curved.Atlas.rebase c (C.chart i) d (D.chart j) w)) z :=
      ((change_smooth hz.1).continuousAt.comp continuousAt_fst).prodMk
        (Curved.Atlas.rebase_smooth hz.1 hz.2.1).continuousAt
    exact inter_mem (continuous_fst.continuousAt.preimage_mem_nhds ((overlap_open _ _).mem_nhds hz.1))
      (inter_mem (Curved.Atlas.pos_smooth.continuous.continuousAt.preimage_mem_nhds
          ((overlap_open _ _).mem_nhds hz.2.1))
        (hpair_cont.preimage_mem_nhds ((S (C.chart i) (D.chart j)).isOpen.mem_nhds hz.2.2)))
  have hpart_off {i j : ℕ} {c : Chart n M} {d : Chart q N} {z : Inputs n q k}
      (hv : z ∈ valid i j c d)
      (hz : i ∉ ρ.fintsupport (c.val.symm z.1) ∨
        j ∉ σ.fintsupport (d.val.symm (Curved.Atlas.pos z))) : part i j c d z = 0 := by
    simp only [part, Curved.Atlas.data_zero hv.1 hv.2.1.1 hz, ContinuousLinearMap.comp_zero]
  have hpart_smooth {i j : ℕ} {c : Chart n M} {d : Chart q N} {z : Inputs n q k}
      (hv : z ∈ valid i j c d) : ContDiffAt ℝ ∞ (part i j c d) z := by
    have he := (change_smooth hv.2.1).comp (f := Curved.Atlas.pos) z
      Curved.Atlas.pos_smooth.contDiffAt
    have hd := ((change_smooth (switched hv.2.1)).fderiv_right (m := ∞) (by simp)).comp
      (f := changeCoord d (D.chart j) ∘ Curved.Atlas.pos) z he
    have hpair : ContDiffAt ℝ ∞
        (fun w : Inputs n q k =>
          (changeCoord c (C.chart i) w.1, Curved.Atlas.rebase c (C.chart i) d (D.chart j) w)) z :=
      ((change_smooth hv.1).comp (f := Prod.fst) z contDiffAt_fst).prodMk
        (Curved.Atlas.rebase_smooth hv.1 hv.2.1)
    have hb := ((S (C.chart i) (D.chart j)).coeff_reg hv.2.2).atPt.comp
      (f := fun w : Inputs n q k =>
        (changeCoord c (C.chart i) w.1, Curved.Atlas.rebase c (C.chart i) d (D.chart j) w)) z hpair
    exact hd.clm_comp (hb.clm_comp (Curved.Atlas.data_smooth ρ σ i j hv.1 hv.2.1.1))
  have hpart_eq {i j : ℕ} {c : Chart n M} {d : Chart q N} {f : M → N} {t : Tensors n M} {u : R n}
      (hf : Curved.Smooth n q f) (ht : SmoothTensor t) (hu : u ∈ Curved.domain f c d)
      (hi : c.val.symm u ∈ (C.chart i).val.source) (hj : f (c.val.symm u) ∈ (D.chart j).val.source) :
      part i j c d (Curved.Atlas.input k f c d u) (jet k (t c) u) =
        sectionTerm i j f t d (c.val.symm u) := by
    have hs : u ∈ overlap c (C.chart i) := ⟨hu.1, hi⟩
    have he : changeCoord d (D.chart j) (Curved.Atlas.pos (Curved.Atlas.input k f c d u)) =
        (D.chart j).val (f (c.val.symm u)) := congrArg (D.chart j).val (Curved.Atlas.base_eq hu)
    simp only [part, ContinuousLinearMap.comp_apply, Curved.Atlas.rebase_eq (k := k) hf hu hs hj,
      Curved.Atlas.data_eq ρ σ i j hf ht hu hs, he]
    rfl
  have hregion_near {c : Chart n M} {d : Chart q N} {z : Inputs n q k} (hz : z ∈ region c d) :
      ∀ᶠ w in 𝓝 z, w ∈ region c d ∧
        (∀ i ∈ ρ.fintsupport (c.val.symm z.1),
          ∀ j ∈ σ.fintsupport (d.val.symm (Curved.Atlas.pos z)), w ∈ valid i j c d) ∧
        rule c d w = ∑ i ∈ ρ.fintsupport (c.val.symm z.1),
          ∑ j ∈ σ.fintsupport (d.val.symm (Curved.Atlas.pos z)), part i j c d w := by
    let I := fun w : Inputs n q k => ρ.fintsupport (c.val.symm w.1)
    let J := fun w : Inputs n q k => σ.fintsupport (d.val.symm (Curved.Atlas.pos w))
    have hs : ∀ᶠ w in 𝓝 z, I w ⊆ I z :=
      ((c.val.symm.continuousAt hz.1).comp (f := Prod.fst) continuousAt_fst).eventually
        (ρ.eventually_fintsupport_subset _)
    have ht : ∀ᶠ w in 𝓝 z, J w ⊆ J z :=
      ((d.val.symm.continuousAt hz.2.1).comp (f := Curved.Atlas.pos)
        Curved.Atlas.pos_smooth.continuous.continuousAt).eventually
        (σ.eventually_fintsupport_subset _)
    have he : ∀ᶠ w in 𝓝 z, ∀ i ∈ I z, ∀ j ∈ J z, w ∈ valid i j c d :=
      (Finset.eventually_all _).mpr fun i hi => (Finset.eventually_all _).mpr fun j hj =>
        (hvalid_open i j c d).eventually_mem (hz.2.2 i hi j hj)
    filter_upwards [hs, ht, he, continuousAt_fst.preimage_mem_nhds (c.val.open_target.mem_nhds hz.1),
      Curved.Atlas.pos_smooth.continuous.continuousAt.preimage_mem_nhds
        (d.val.open_target.mem_nhds hz.2.1)] with w hw hv hh hc hd
    refine ⟨⟨hc, hd, fun i hi j hj => hh i (hw hi) j (hv hj)⟩, hh, ?_⟩
    calc
      rule c d w = ∑ i ∈ I w, ∑ j ∈ J z, part i j c d w := Finset.sum_congr rfl fun i hi =>
        Finset.sum_subset hv fun j hj hn => hpart_off (hh i (hw hi) j hj) (Or.inr hn)
      _ = _ := Finset.sum_subset hw fun i hi hn => Finset.sum_eq_zero fun j hj =>
        hpart_off (hh i hi j hj) (Or.inl hn)
  have hsmooth_rule (c : Chart n M) (d : Chart q N) :
      IsOpen (region c d) ∧ ContDiffOn ℝ ∞ (rule c d) (region c d) := by
    refine ⟨isOpen_iff_mem_nhds.mpr fun _ hz => (hregion_near hz).mono fun _ h => h.1, ?_⟩
    intro z hz
    have he := (hregion_near hz).mono fun _ hw => hw.2.2
    exact ((ContDiffAt.sum fun i hi => ContDiffAt.sum fun j hj =>
      hpart_smooth (hz.2.2 i hi j hj)).congr_of_eventuallyEq he).contDiffWithinAt
  have hregion_mem {f : M → N} (hf : f ∈ U) {c : Chart n M} {d : Chart q N} {u : R n}
      (hu : u ∈ Curved.domain f c d) : Curved.Atlas.input k f c d u ∈ region c d := by
    refine ⟨hu.1, by rw [Curved.Atlas.pos_input]; exact d.val.map_source hu.2, ?_⟩
    intro i hi j hj
    rw [Curved.Atlas.base_eq hu] at hj
    have hs := hρ.overlap hu.1 hi
    refine ⟨hs, by rw [Curved.Atlas.pos_input]; exact Curved.Atlas.to_target hu (hσ.source hj), ?_⟩
    rw [Curved.Atlas.rebase_eq (k := k) hf.1 hu hs (hσ.source hj)]
    exact hf.2 i j _ (interior_subset (hρ.mem hi)) (interior_subset (hσ.mem hj))
  have hassemble_eq {f : M → N} (hf : f ∈ U) {t : Tensors n M} (ht : SmoothTensor t)
      {c : Chart n M} {d : Chart q N} {u : R n} (hu : u ∈ Curved.domain f c d) :
      assemble f t d (c.val.symm u) = rule c d (Curved.Atlas.input k f c d u) (jet k (t c) u) := by
    simp only [rule, Curved.Atlas.base_eq hu, assemble, Curved.Atlas.apply_sum]
    exact Finset.sum_congr rfl fun _ hi => Finset.sum_congr rfl fun _ hj =>
      (hpart_eq hf.1 ht hu (hρ.source hi) (hσ.source hj)).symm
  have hassemble_germ {f : M → N} (hf : f ∈ U) {t : Tensors n M} (ht : SmoothTensor t)
      {c : Chart n M} {d : Chart q N} {u : R n} (hu : u ∈ Curved.domain f c d) :
      assemble f t d ∘ c.val.symm =ᶠ[𝓝 u]
        fun w => ∑ i ∈ ρ.fintsupport (c.val.symm u), ∑ j ∈ σ.fintsupport (f (c.val.symm u)),
          sectionTerm i j f t d (c.val.symm w) := by
    have hc : ContinuousAt (Curved.Atlas.input k f c d) u :=
      continuousAt_id.prodMk (jet_smooth (Curved.Atlas.reg hf.1 hu).atPt k).continuousAt
    have he := hc.eventually (hregion_near (hregion_mem hf hu))
    filter_upwards [(Curved.Atlas.dom_open hf.1 c d).eventually_mem hu, he] with w hw hy
    have hn := hy.2.1
    have hm := hy.2.2
    rw [Curved.Atlas.base_eq hu] at hn hm
    rw [Function.comp_apply, hassemble_eq hf ht hw, hm]
    simp only [Curved.Atlas.apply_sum]
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
    have hv := hn i hi j hj
    have hs : d.val.symm (Curved.Atlas.pos (Curved.Atlas.input k f c d w)) ∈ (D.chart j).val.source :=
      hv.2.1.2
    rw [Curved.Atlas.base_eq hw] at hs
    exact hpart_eq hf.1 ht hw hv.1.2 hs
  have hlocal_sol {f : M → N} (hf : f ∈ U) {t : Tensors n M} (ht : SmoothTensor t)
      {i j : ℕ} {x : M} (hi : x ∈ interior (C.K i)) (hj : f x ∈ interior (D.K j)) :
      let a := C.chart i
      let e := D.chart j
      let X := Curved.inCharts f a e
      let V := localField i j f t
      let w := a.val x
      ContDiffAt ℝ ∞ V w ∧ Curved.change (h e) X V w = (ρ i x * σ j (f x)) • t a w := by
    let a := C.chart i
    let e := D.chart j
    let X := Curved.inCharts f a e
    let g := Curved.Atlas.datum ρ σ i j a f t
    let w := a.val x
    have hdom : w ∈ Curved.domain f a e :=
      Curved.Atlas.at_dom (C.small_inside i (interior_subset hi))
        (D.small_inside j (interior_subset hj))
    have hXreg : Reg X w := Curved.Atlas.reg hf.1 hdom
    have hdom_S : (w, jet k X w) ∈ (S a e).domain :=
      hf.2 i j x (interior_subset hi) (interior_subset hj)
    have hg_reg : Reg g w := by
      filter_upwards [(Curved.Atlas.dom_open hf.1 a e).eventually_mem hdom] with y hy
      exact Curved.Atlas.datum_smooth ρ σ i j hf.1 ht hy
    have hg_sym : ∀ᶠ y in 𝓝 w, ∀ l r', g y l r' = g y r' l := by
      filter_upwards [(Curved.Atlas.dom_open hf.1 a e).eventually_mem hdom] with y hy
      intro l r'
      simp only [g, Curved.Atlas.datum, Pi.smul_apply, ht.2.1 a y hy.1 l r']
    have hv : ContDiffAt ℝ ∞ (localField i j f t) w := by
      have hpair : ContDiffAt ℝ ∞ (fun y => (y, jet k X y)) w :=
        contDiffAt_id.prodMk (jet_smooth hXreg.atPt k)
      exact (((S a e).coeff_reg hdom_S).atPt.comp (f := fun y => (y, jet k X y)) w hpair).clm_apply
        (jet_smooth hg_reg.atPt k)
    refine ⟨hv, ?_⟩
    have hsol := (S a e).solves hXreg hdom_S hg_reg hg_sym
    have hgw : g w = (ρ i x * σ j (f x)) • t a w := by
      simp only [g, Curved.Atlas.datum, w, a.val.left_inv (C.small_inside i (interior_subset hi))]
    exact hsol.trans hgw
  have hterm_spec {f : M → N} (hf : f ∈ U) {t : Tensors n M} (ht : SmoothTensor t)
      {c : Chart n M} {d : Chart q N} {u : R n} (hu : u ∈ Curved.domain f c d)
      {i j : ℕ} (hi : i ∈ ρ.fintsupport (c.val.symm u))
      (hj : j ∈ σ.fintsupport (f (c.val.symm u))) :
      let V := sectionTerm i j f t d ∘ c.val.symm
      ContDiffAt ℝ ∞ V u ∧ Curved.change (h d) (Curved.inCharts f c d) V u =
        (ρ i (c.val.symm u) * σ j (f (c.val.symm u))) • t c u := by
    let a := C.chart i
    let e := D.chart j
    let X := Curved.inCharts f a e
    let Y := localField i j f t
    let τ := changeCoord c a
    let φ := changeCoord e d
    let w := τ u
    let V := Curved.Atlas.push φ X Y
    let p := c.val.symm u
    have ha : u ∈ overlap c a := hρ.overlap hu.1 hi
    have he : w ∈ Curved.domain f a e := Curved.Atlas.at_dom (hρ.source hi) (hσ.source hj)
    have he' : w ∈ Curved.domain f a d := Curved.Atlas.at_dom (hρ.source hi) hu.2
    have hd : X w ∈ overlap e d := Curved.Atlas.to_target he he'.2
    have hx : ContDiffAt ℝ ∞ X w := (Curved.Atlas.reg hf.1 he).atPt
    obtain ⟨hy, hs⟩ := hlocal_sol hf ht (hρ.mem hi) (hσ.mem hj)
    have hv : ContDiffAt ℝ ∞ V w :=
      (((change_smooth hd).fderiv_right (m := ∞) (by simp)).comp (f := X) w hx).clm_apply hy
    have hτ : ContDiffAt ℝ ∞ τ u := change_smooth ha
    have hm : Curved.inCharts f c d =ᶠ[𝓝 u] (φ ∘ X) ∘ τ := by
      have hu' : u ∈ Curved.domain f c e := ⟨hu.1, hσ.source hj⟩
      filter_upwards [(overlap_open c a).eventually_mem ha,
        (Curved.Atlas.dom_open hf.1 c e).eventually_mem hu'] with z hz hz'
      change d.val (f (c.val.symm z)) =
        d.val (e.val.symm (e.val (f (a.val.symm (a.val (c.val.symm z))))))
      rw [a.val.left_inv hz.2, e.val.left_inv hz'.2]
    have hw : sectionTerm i j f t d ∘ c.val.symm =ᶠ[𝓝 u] V ∘ τ := by
      filter_upwards [(overlap_open c a).eventually_mem ha] with z hz
      change fderiv ℝ φ (e.val (f (c.val.symm z))) (Y (τ z)) =
        fderiv ℝ φ (e.val (f (a.val.symm (a.val (c.val.symm z))))) (Y (τ z))
      rw [a.val.left_inv hz.2]
    have heq : Curved.change (h d) (φ ∘ X) V w = (ρ i p * σ j (f p)) • t a w :=
      (Curved.Atlas.target hh hd (hx.differentiableAt (by simp)) (hy.differentiableAt (by simp))).trans hs
    refine ⟨(hv.comp (f := τ) u hτ).congr_of_eventuallyEq hw, ?_⟩
    rw [Curved.Atlas.germ hm hw]
    funext l r'
    rw [Curved.Atlas.source (hτ.differentiableAt (by simp))
      (((change_smooth hd).comp (f := X) w hx).differentiableAt (by simp))
      (hv.differentiableAt (by simp))]
    change (∑ s, ∑ m', J c a u l s * J c a u r' m' * Curved.change (h d) (φ ∘ X) V w s m') =
      (ρ i p * σ j (f p)) * t c u l r'
    rw [heq, ht.2.2 c a u ha.1 ha.2]
    simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  have hsol {f : M → N} (hf : f ∈ U) {t : Tensors n M} (ht : SmoothTensor t)
      {c : Chart n M} {d : Chart q N} {u : R n} (hu : u ∈ Curved.domain f c d) :
      let V := assemble f t d ∘ c.val.symm
      ContDiffAt ℝ ∞ V u ∧ Curved.change (h d) (Curved.inCharts f c d) V u = t c u := by
    let p := c.val.symm u
    let I := ρ.fintsupport p
    let J := σ.fintsupport (f p)
    let Z := fun i j => sectionTerm i j f t d ∘ c.val.symm
    let Y := fun i w => ∑ j ∈ J, Z i j w
    have he := hassemble_germ hf ht hu
    have hz : ∀ i ∈ I, ∀ j ∈ J, ContDiffAt ℝ ∞ (Z i j) u :=
      fun _ hi _ hj => (hterm_spec hf ht hu hi hj).1
    have hy : ∀ i ∈ I, ContDiffAt ℝ ∞ (Y i) u := fun _ hi => ContDiffAt.sum (hz _ hi)
    have hc : ContDiffAt ℝ ∞ (fun w => ∑ i ∈ I, Y i w) u := ContDiffAt.sum hy
    refine ⟨hc.congr_of_eventuallyEq he, ?_⟩
    let L := fun V => Curved.change (h d) (Curved.inCharts f c d) V u
    have h1 : ∑ i ∈ I, ρ i p = 1 :=
      ρ.sum_finsupport' _ (mem_univ _) (ρ.finsupport_subset_fintsupport _)
    have h2 : ∑ j ∈ J, σ j (f p) = 1 :=
      σ.sum_finsupport' _ (mem_univ _) (σ.finsupport_subset_fintsupport _)
    calc
      _ = L (fun w => ∑ i ∈ I, Y i w) := Curved.Atlas.germ .rfl he
      _ = ∑ i ∈ I, L (Y i) := Curved.Atlas.finite I Y hy
      _ = ∑ i ∈ I, ρ i p • t c u := by
        refine Finset.sum_congr rfl fun i hi => ?_
        calc
          _ = ∑ j ∈ J, L (Z i j) := Curved.Atlas.finite J _ (hz i hi)
          _ = ∑ j ∈ J, (ρ i p * σ j (f p)) • t c u := Finset.sum_congr rfl fun j hj =>
            (hterm_spec hf ht hu hi hj).2
          _ = _ := by rw [← Finset.sum_smul, ← Finset.mul_sum, h2, mul_one]
      _ = _ := by rw [← Finset.sum_smul, h1, one_smul]
  refine ⟨k, k, region, rule, hsmooth_rule, fun _ hf _ _ _ hu => hregion_mem hf hu, ?_⟩
  intro f hf t ht
  refine ⟨assemble f t, ⟨?_, ?_⟩, fun _ _ _ hu =>
    ⟨(hsol hf ht hu).2, hassemble_eq hf ht hu⟩⟩
  · exact fun _ _ _ hu => (hsol hf ht hu).1.contDiffWithinAt
  · intro d e x hd he
    simp only [assemble, map_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj =>
      Curved.Atlas.cocycle (hσ.source hj) hd he _

/-- Parametric stability of `LocalClass C D k Ω` under compactly supported deformations. -/
lemma localClass_stable [CompactSpace P] [T2Space M] [T2Space N]
    {C : Cover n M} {D : Cover q N} {Ω : Chart n M → Chart q N → Set (Inputs n q k)}
    (hΩ : ∀ c d, IsOpen (Ω c d))
    {X : P → M → N} {Y : Time × P → M → N} {D_M : Set M}
    (hX : ∀ p, X p ∈ LocalClass C D k Ω) (hY : CurvedMaps n q Set.univ Y)
    (h0 : ∀ p, Y (0, p) = X p) (hD : IsCompact D_M)
    (ho : ∀ a, EqOn (Y a) (X a.2) D_Mᶜ) :
    ∀ᶠ t in 𝓝 (0 : Time), ∀ p, Y (t, p) ∈ LocalClass C D k Ω := by
  -- Only finitely many `C.K i` meet `D_M`
  have hI_fin : {i | (C.K i ∩ D_M).Nonempty}.Finite :=
    C.small_finite.finite_nonempty_inter_compact hD
  -- Compact image `K_N = Y (0, ·) '' (univ × D_M)` has an open neighborhood `O_N`
  -- meeting only finitely many `D.K j`
  let K_N : Set N := (fun z : P × M => Y (0, z.1) z.2) '' (univ ×ˢ D_M)
  have hKN : IsCompact K_N :=
    (isCompact_univ.prod hD).image_of_continuousOn
      ((hY.cont_uncurry.comp ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)).continuousOn)
  have hloc (z : N) : ∃ W ∈ 𝓝 z, IsOpen W ∧ {j | (D.K j ∩ W).Nonempty}.Finite := by
    obtain ⟨W, hW, hfin⟩ := D.small_finite z
    obtain ⟨O, hOW, hOopen, hzO⟩ := mem_nhds_iff.mp hW
    exact ⟨O, hOopen.mem_nhds hzO, hOopen, hfin.subset fun j ⟨y, hyK, hyO⟩ => ⟨y, hyK, hOW hyO⟩⟩
  choose W hWmem hWopen hWfin using hloc
  obtain ⟨s, hs⟩ := hKN.elim_nhds_subcover W (fun z _ => hWmem z)
  let O_N : Set N := ⋃ z ∈ s, W z
  have hON_open : IsOpen O_N := isOpen_biUnion fun z _ => hWopen z
  have hJ_fin : {j | (D.K j ∩ O_N).Nonempty}.Finite := by
    refine (s.finite_toSet.biUnion fun z _ => hWfin z).subset ?_
    rintro j ⟨y, hyK, hyO⟩
    simp only [O_N, mem_iUnion] at hyO
    obtain ⟨z, hz, hyW⟩ := hyO
    exact mem_iUnion₂.mpr ⟨z, hz, y, hyK, hyW⟩
  -- For `t` near `0`, `Y (t, p) y ∈ O_N` for all `(p, y) ∈ univ × D_M`
  have hON_ev : ∀ᶠ t in 𝓝 (0 : Time), ∀ p, ∀ y ∈ D_M, Y (t, p) y ∈ O_N := by
    refine over_set (B := fun z => Y z.1 z.2 ∈ O_N) hD fun p y hy => ?_
    have hcont : ContinuousAt (fun z : (Time × P) × M => Y z.1 z.2) ((0, p), y) :=
      hY.cont_uncurry.continuousAt
    exact hcont.eventually (hON_open.eventually_mem
      (hs.2 (mem_image_of_mem (f := fun z : P × M => Y (0, z.1) z.2)
        (show (p, y) ∈ univ ×ˢ D_M from ⟨trivial, hy⟩))))
  -- For each pair `(i, j) ∈ I_fin × J_fin`, check openness on `univ × (C.K i ∩ D_M)`
  have hpair_ev (i : ℕ) (j : ℕ) :
      ∀ᶠ t in 𝓝 (0 : Time), ∀ p, ∀ y ∈ C.K i ∩ D_M,
        Y (t, p) y ∈ D.K j →
          Curved.Atlas.input k (Y (t, p)) (C.chart i) (D.chart j) ((C.chart i).val y) ∈
            Ω (C.chart i) (D.chart j) := by
    have hKiD : IsCompact (C.K i ∩ D_M) := (C.compact i).inter_right hD.isClosed
    refine over_set (B := fun z => Y z.1 z.2 ∈ D.K j →
        Curved.Atlas.input k (Y z.1) (C.chart i) (D.chart j) ((C.chart i).val z.2) ∈
          Ω (C.chart i) (D.chart j)) hKiD ?_
    intro p y hy
    by_cases hdy : Y (0, p) y ∈ D.K j
    · have hyc : y ∈ (C.chart i).val.source := C.small_inside i hy.1
      have hyd : Y (0, p) y ∈ (D.chart j).val.source := D.small_inside j hdy
      have hfam := hY.2 (C.chart i) (D.chart j) (0, p) ((C.chart i).val y)
        ((C.chart i).val.map_source hyc) trivial (by rwa [(C.chart i).val.left_inv hyc])
      have hinp_c : ContinuousAt
          (fun z : (Time × P) × M =>
            Curved.Atlas.input k (Y z.1) (C.chart i) (D.chart j) ((C.chart i).val z.2))
          ((0, p), y) := by
        have h1 : ContinuousAt (fun z : (Time × P) × M => (C.chart i).val z.2) ((0, p), y) :=
          ((C.chart i).val.continuousAt hyc).comp continuousAt_snd
        have h2 : ContinuousAt
            (fun z : (Time × P) × M =>
              jet k (Curved.inCharts (Y z.1) (C.chart i) (D.chart j)) ((C.chart i).val z.2))
            ((0, p), y) :=
          (hfam.jets k).tendsto.comp (continuousAt_fst.prodMk h1).tendsto
        exact h1.prodMk h2
      have hmem0 : Curved.Atlas.input k (Y (0, p)) (C.chart i) (D.chart j) ((C.chart i).val y) ∈
          Ω (C.chart i) (D.chart j) := by
        rw [h0 p] at hdy ⊢
        exact (hX p).2 i j y hy.1 hdy
      exact (hinp_c.eventually ((hΩ _ _).eventually_mem hmem0)).mono fun _ h _ => h
    · have hcont : ContinuousAt (fun z : (Time × P) × M => Y z.1 z.2) ((0, p), y) :=
        hY.cont_uncurry.continuousAt
      exact (hcont.eventually ((D.compact j).isClosed.isOpen_compl.eventually_mem hdy)).mono
        fun _ h h' => (h h').elim
  have hall_ev : ∀ᶠ t in 𝓝 (0 : Time), ∀ i ∈ hI_fin.toFinset, ∀ j ∈ hJ_fin.toFinset,
      ∀ p, ∀ y ∈ C.K i ∩ D_M, Y (t, p) y ∈ D.K j →
        Curved.Atlas.input k (Y (t, p)) (C.chart i) (D.chart j) ((C.chart i).val y) ∈
          Ω (C.chart i) (D.chart j) :=
    (Finset.eventually_all _).mpr fun i _ => (Finset.eventually_all _).mpr fun j _ => hpair_ev i j
  filter_upwards [hON_ev, hall_ev] with t htON htall
  intro p
  refine ⟨hY.smooth (t, p), fun i j y hyi hyj => ?_⟩
  by_cases hyD : y ∈ D_M
  · have hi_mem : i ∈ hI_fin.toFinset := hI_fin.mem_toFinset.mpr ⟨y, hyi, hyD⟩
    have hj_mem : j ∈ hJ_fin.toFinset := hJ_fin.mem_toFinset.mpr ⟨Y (t, p) y, hyj, htON p y hyD⟩
    exact htall i hi_mem j hj_mem p y ⟨hyi, hyD⟩ hyj
  · have heq : Y (t, p) =ᶠ[𝓝 y] X p :=
      (ho (t, p)).eventuallyEq_of_mem (hD.isClosed.isOpen_compl.eventually_mem hyD)
    have hxy : Y (t, p) y = X p y := heq.eq_of_nhds
    have hyc : y ∈ (C.chart i).val.source := C.small_inside i hyi
    have htend : Tendsto (C.chart i).val.symm (𝓝 ((C.chart i).val y)) (𝓝 y) := by
      have := ((C.chart i).val.symm.continuousAt ((C.chart i).val.map_source hyc)).tendsto
      rwa [(C.chart i).val.left_inv hyc] at this
    have hic : Curved.inCharts (Y (t, p)) (C.chart i) (D.chart j) =ᶠ[𝓝 ((C.chart i).val y)]
        Curved.inCharts (X p) (C.chart i) (D.chart j) :=
      (heq.comp_tendsto htend).mono fun _ hw => congrArg (D.chart j).val hw
    have hj_eq : Curved.Atlas.input k (Y (t, p)) (C.chart i) (D.chart j) ((C.chart i).val y) =
        Curved.Atlas.input k (X p) (C.chart i) (D.chart j) ((C.chart i).val y) :=
      Prod.ext rfl (Curved.Atlas.jet_eq hic)
    rw [hj_eq]
    exact (hX p).2 i j y hyi (hxy ▸ hyj)

/-- Parametric stability of ANY strong Whitney open set `U` when `M` is compact. -/
lemma compact_open_stable [CompactSpace P] [CompactSpace M] [T2Space M]
    {U : Set (M → N)}
    (hopen : ∀ f ∈ U, ∃ w : Curved.Window n q f, ∀ g, Curved.Smooth n q g → Curved.Close w g → g ∈ U)
    {X : P → M → N} {Y : Time × P → M → N}
    (hX : ∀ p, X p ∈ U) (hY : CurvedMaps n q Set.univ Y) (h0 : ∀ p, Y (0, p) = X p) :
    ∀ᶠ t in 𝓝 (0 : Time), ∀ p, Y (t, p) ∈ U := by
  refine over (B := fun z => Y z ∈ U) fun p => ?_
  obtain ⟨w, hw⟩ := hopen (X p) (hX p)
  have hfin : {i | (w.K i ∩ Set.univ).Nonempty}.Finite :=
    w.localFinite.finite_nonempty_inter_compact isCompact_univ
  have hev_i (i : ℕ) : ∀ᶠ z in 𝓝 ((0 : Time), p), ∀ y ∈ w.K i,
      Y z y ∈ (w.dst i).val.source ∧
      ‖Curved.Atlas.atPoint w.order (X p) (w.src i) (w.dst i) y -
        Curved.Atlas.atPoint w.order (Y z) (w.src i) (w.dst i) y‖ < w.eps i := by
    refine tube (U := fun z : (Time × P) × M => Y z.1 z.2 ∈ (w.dst i).val.source ∧
        ‖Curved.Atlas.atPoint w.order (X p) (w.src i) (w.dst i) z.2 -
          Curved.Atlas.atPoint w.order (Y z.1) (w.src i) (w.dst i) z.2‖ < w.eps i)
      (w.compact i) fun y hy => ?_
    have hc : y ∈ (w.src i).val.source := w.source i hy
    have hd : X p y ∈ (w.dst i).val.source := w.target i hy
    have hcontY : ContinuousAt (fun z : (Time × P) × M => Y z.1 z.2) ((0, p), y) :=
      hY.cont_uncurry.continuousAt
    have h1 : ∀ᶠ z : (Time × P) × M in 𝓝 ((0, p), y), Y z.1 z.2 ∈ (w.dst i).val.source :=
      hcontY.eventually ((w.dst i).val.open_source.eventually_mem
        (by change Y (0, p) y ∈ (w.dst i).val.source; rwa [h0 p]))
    have hfam := hY.2 (w.src i) (w.dst i) (0, p) ((w.src i).val y)
      ((w.src i).val.map_source hc) trivial (by rw [(w.src i).val.left_inv hc, h0 p]; exact hd)
    have hjetY : ContinuousAt (fun z : (Time × P) × M =>
        Curved.Atlas.atPoint w.order (Y z.1) (w.src i) (w.dst i) z.2) ((0, p), y) := by
      have hg : ContinuousAt (fun z : (Time × P) × M => (z.1, (w.src i).val z.2)) ((0, p), y) :=
        continuousAt_fst.prodMk (((w.src i).val.continuousAt hc).comp continuousAt_snd)
      exact (hfam.jets w.order).tendsto.comp hg.tendsto
    have hjetX : ContinuousAt (fun z : (Time × P) × M =>
        Curved.Atlas.atPoint w.order (X p) (w.src i) (w.dst i) z.2) ((0, p), y) :=
      (Curved.Atlas.at_cont (h0 p ▸ hY.smooth (0, p)) hc hd).tendsto.comp continuousAt_snd.tendsto
    have h2 : ∀ᶠ z : (Time × P) × M in 𝓝 ((0, p), y),
        ‖Curved.Atlas.atPoint w.order (X p) (w.src i) (w.dst i) z.2 -
          Curved.Atlas.atPoint w.order (Y z.1) (w.src i) (w.dst i) z.2‖ < w.eps i := by
      refine (hjetX.sub hjetY).norm.eventually (gt_mem_nhds ?_)
      simp [h0 p, w.pos i]
    exact h1.and h2
  have hall : ∀ᶠ z in 𝓝 ((0 : Time), p), ∀ i ∈ hfin.toFinset, ∀ y ∈ w.K i,
      Y z y ∈ (w.dst i).val.source ∧
      ‖Curved.Atlas.atPoint w.order (X p) (w.src i) (w.dst i) y -
        Curved.Atlas.atPoint w.order (Y z) (w.src i) (w.dst i) y‖ < w.eps i :=
    (Finset.eventually_all _).mpr fun i _ => hev_i i
  filter_upwards [hall] with z hz
  refine hw (Y z) (hY.smooth z) fun i y hy => ?_
  exact hz i (hfin.mem_toFinset.mpr ⟨y, hy, trivial⟩) y hy

/-! ### 4. Curved-target blending, single-box weighted repair, and finite induction -/

/-- Pullback equality across a chart overlap: if `Y` and `Z` are smooth and their pullbacks
agree in chart `c` at `changeCoord c' c x`, they agree in chart `c'` at `x`. -/
lemma pullback_eq_of_overlap
    [IsManifold 𝓘(ℝ, R n) ∞ M] [IsManifold 𝓘(ℝ, R q) ∞ N]
    {h : Tensors q N} {f₁ f₂ : M → N} {c' c : Chart n M} {x : R n}
    (hh : SmoothTensor h) (hf₁ : Curved.Smooth n q f₁) (hf₂ : Curved.Smooth n q f₂)
    (hov : x ∈ overlap c' c)
    (heq : pullback h f₁ c (changeCoord c' c x) = pullback h f₂ c (changeCoord c' c x)) :
    pullback h f₁ c' x = pullback h f₂ c' x := by
  have h1 := (pullback_smooth hh hf₁).2.2 c' c x hov.1 hov.2
  have h2 := (pullback_smooth hh hf₂).2.2 c' c x hov.1 hov.2
  funext i l
  rw [h1 i l, h2 i l]
  change ∑ r, ∑ s, J c' c x i r * J c' c x l s * pullback h f₁ c (changeCoord c' c x) r s =
    ∑ r, ∑ s, J c' c x i r * J c' c x l s * pullback h f₂ c (changeCoord c' c x) r s
  rw [heq]

/-- Same pullback equality for an arbitrary `SmoothTensor g`: if `pullback h f = g` in
chart `c` at `changeCoord c' c x`, then `pullback h f = g` in chart `c'` at `x`. -/
lemma pullback_eq_tensor_of_overlap
    [IsManifold 𝓘(ℝ, R n) ∞ M] [IsManifold 𝓘(ℝ, R q) ∞ N]
    {h : Tensors q N} {g : Tensors n M} {f : M → N} {c' c : Chart n M} {x : R n}
    (hh : SmoothTensor h) (hg : SmoothTensor g) (hf : Curved.Smooth n q f)
    (hov : x ∈ overlap c' c)
    (heq : pullback h f c (changeCoord c' c x) = g c (changeCoord c' c x)) :
    pullback h f c' x = g c' x := by
  have h1 := (pullback_smooth hh hf).2.2 c' c x hov.1 hov.2
  have h2 := hg.2.2 c' c x hov.1 hov.2
  funext i l
  rw [h1 i l, h2 i l]
  change ∑ r, ∑ s, J c' c x i r * J c' c x l s * pullback h f c (changeCoord c' c x) r s =
    ∑ r, ∑ s, J c' c x i r * J c' c x l s * g c (changeCoord c' c x) r s
  rw [heq]

/-- Inductive invariant for curved parametric lifting over compact `A ⊆ P × M`. -/
def CurvedCarried (h : Tensors q N) (V : Set M) (g : Tensors n M)
    (X : P → M → N) (H : Time × P → M → N) (A : Set (P × M)) : Prop :=
  ∃ (Y : Time × P → M → N) (W : Set (P × M)) (D_M : Set M) (s : Clip),
    IsOpen W ∧ A ⊆ W ∧ W ⊆ Set.univ ×ˢ V ∧ IsCompact D_M ∧ D_M ⊆ V ∧
    CurvedMaps n q Set.univ Y ∧
    (∀ a, CurvedSolves h Set.univ g (Y a)) ∧
    (∀ p, Y (0, p) = X p) ∧
    (∀ a, EqOn (Y a) (X a.2) D_Mᶜ) ∧
    (∀ a y, (a.2, y) ∈ W → Y a y = H (s.re a) y) ∧
    (∀ p, (∀ t, EqOn (H (t, p)) (X p) V) → ∀ t, Y (t, p) = X p)

open Classical in
/-- Compactly supported chart-local deformation on a single chart pair `(c, d)`,
parameterized by `E_P ⊆ P` (compact) and `L_M ⊆ c.source` (compact), with `u (t, p) = 0`
outside `Q'_P ⊆ interior E_P` and `Off (c '' L_M) (u (t, p))`. -/
def paramCurvedPlace (c : Chart n M) (d : Chart q N) (E_P : Set P)
    (Z : Time × P → M → N) (u : Time × P → R n → R q) (a : Time × P) (y : M) : N :=
  if a.2 ∈ E_P then curvedPlace c d (Z a) (u a) y else Z a y

/-- Single-box weighted repair inside a fixed source-target chart pair `(c, d)`:
given `Z` already solving `pullback h Z = g` on an open set `U_ex ⊆ P × M` and mapping
`E_P ×ˢ L_M` into `d.source` with `Z (0, p) = X p` inside `S.domain`, repairs the defect
on `interior Q_P ×ˢ interior K_M` without changing `Z` outside `Q'_P ×ˢ L_M` and without
breaking exactness anywhere in `U_ex`. -/
theorem curved_single_box_repair
    [CompactSpace P] [T2Space P]
    [T2Space M] [SecondCountableTopology M] [IsManifold 𝓘(ℝ, R n) ∞ M]
    [T2Space N] [IsManifold 𝓘(ℝ, R q) ∞ N]
    {h : Tensors q N} (hh : SmoothTensor h)
    {c : Chart n M} {d : Chart q N} (S : CurvedMachine n (h d) k)
    {g : Tensors n M} (hg : SmoothTensor g)
    {X : P → M → N} {Z : Time × P → M → N} {U_ex : Set (P × M)}
    {E_P Q_P Q'_P : Set P} {K_M K'_M L_M : Set M}
    (hEP : IsCompact E_P) (hQP : IsCompact Q_P) (hQ'P : IsCompact Q'_P)
    (hQ_sub : Q_P ⊆ interior Q'_P) (hQ'_sub : Q'_P ⊆ interior E_P)
    (hKM : IsCompact K_M) (hK'M : IsCompact K'_M) (hLM : IsCompact L_M)
    (hK_sub : K_M ⊆ interior K'_M) (hK'_sub : K'_M ⊆ interior L_M)
    (hLc : L_M ⊆ c.val.source)
    (hXd : ∀ p ∈ E_P, ∀ y ∈ L_M, X p y ∈ d.val.source)
    (hXfit : ∀ p ∈ E_P, ∀ y ∈ L_M,
      (c.val y, jet k (Curved.inCharts (X p) c d) (c.val y)) ∈ S.domain)
    (hXsol : ∀ p, CurvedSolves h Set.univ g (X p))
    (hZ : CurvedMaps n q Set.univ Z)
    (hZ0 : ∀ p, Z (0, p) = X p)
    (_hU_open : IsOpen U_ex)
    (hZex : ∀ a y, (a.2, y) ∈ U_ex →
      ∀ c' : Chart n M, ∀ x ∈ c'.val.target, c'.val.symm x = y → pullback h (Z a) c' x = g c' x) :
    ∃ (r : Clip) (Z' : Time × P → M → N),
      CurvedMaps n q Set.univ Z' ∧
      (∀ p, Z' (0, p) = X p) ∧
      (∀ a y, (a.2, y) ∉ Q'_P ×ˢ L_M → Z' a y = Z (r.re a) y) ∧
      (∀ a, Z (r.re a) = X a.2 → Z' a = X a.2) ∧
      (∀ a y, (a.2, y) ∈ U_ex ∪ (interior Q_P ×ˢ interior K_M) →
        ∀ c' : Chart n M, ∀ x ∈ c'.val.target, c'.val.symm x = y →
          pullback h (Z' a) c' x = g c' x) := by
  classical
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (R n) M
  -- Step 1: Urysohn bump `α : P → ℝ` with `α = 1` on `Q_P`, `α = 0` outside `interior Q'_P`
  obtain ⟨α_fun, hα_one, hα_zero, _⟩ :=
    exists_continuous_zero_one_of_isClosed hQP.isClosed isOpen_interior.isClosed_compl
      (Set.disjoint_compl_right_iff_subset.mpr hQ_sub)
  -- Swap `0` and `1`: `α = 1 - α_fun` has `α = 1` on `Q_P` and `α = 0` on `(interior Q'_P)ᶜ`
  let α : P → ℝ := fun p => 1 - α_fun p
  have hα_cont : Continuous α := continuous_const.sub α_fun.continuous
  have hα_1 : ∀ p ∈ Q_P, α p = 1 := fun p hp => by simp [α, hα_one hp]
  have hα_0 : ∀ p, p ∉ interior Q'_P → α p = 0 := fun p hp => by simp [α, hα_zero hp]
  -- Step 2: Smooth bump `β : M → ℝ` with `β = 1` on a nhds of `K_M`, `β = 0` outside `K'_M`
  obtain ⟨β, hβ_one, hβ_zero, _⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    𝓘(ℝ, R n) (n := ⊤) hKM.isClosed hK_sub
  have hβ_1 : ∀ y ∈ K_M, β y = 1 := fun y hy =>
    mem_of_mem_nhds (mem_nhdsSet_iff_forall.mp hβ_one y hy)
  -- Step 3: Compact target margin inside `d.target ∩ S.target` around `inCharts (X p) c d (c y)`
  let E_sub := {p : P // p ∈ E_P}
  have : CompactSpace E_sub := isCompact_iff_compactSpace.mp hEP
  let L_c : Set (R n) := c.val '' L_M
  let K'_c : Set (R n) := c.val '' K'_M
  have hLc_comp : IsCompact L_c := hLM.image_of_continuousOn (c.val.continuousOn.mono hLc)
  have hK'c_comp : IsCompact K'_c :=
    hK'M.image_of_continuousOn (c.val.continuousOn.mono ((hK'_sub.trans interior_subset).trans hLc))
  have hK'L_c : K'_c ⊆ interior L_c :=
    (image_mono hK'_sub).trans (interior_maximal (image_mono interior_subset)
      (c.val.isOpen_image_of_subset_source isOpen_interior (interior_subset.trans hLc)))
  -- First clip `r₀` so `Z (r₀.re (t, p)) y ∈ d.source` and close to `X p y` for all `(p, y) ∈ E_P × L_M`
  let img_X : Set (R q) := (fun z : E_sub × M => d.val (X z.1.1 z.2)) '' (univ ×ˢ L_M)
  have himg_cont : ContinuousOn (fun z : E_sub × M => d.val (X z.1.1 z.2)) (univ ×ˢ L_M) := by
    intro z hz
    have hXcont : ContinuousAt (fun w : E_sub × M => X w.1.1 w.2) z :=
      (hZ.cont_uncurry.comp
        ((continuous_const (y := (0 : Time)).prodMk continuous_subtypeVal).comp continuous_fst |>.prodMk
          continuous_snd)).continuousAt.congr (Eventually.of_forall fun w => congrFun (hZ0 w.1.1) w.2)
    exact ContinuousAt.continuousWithinAt
      ((d.val.continuousAt (hXd z.1.1 z.1.2 z.2 hz.2)).tendsto.comp hXcont.tendsto)
  have himg_comp : IsCompact img_X := (isCompact_univ.prod hLM).image_of_continuousOn himg_cont
  have himg_sub : img_X ⊆ d.val.target ∩ S.target := by
    rintro _ ⟨⟨p, y⟩, ⟨_, hy⟩, rfl⟩
    refine ⟨d.val.map_source (hXd p.1 p.2 y hy), ?_⟩
    have hv := S.val_in_target (hXfit p.1 p.2 y hy)
    change d.val (X p.1 (c.val.symm (c.val y))) ∈ S.target at hv
    rwa [c.val.left_inv (hLc hy)] at hv
  obtain ⟨η_t, hη_t, hth_t⟩ :=
    himg_comp.exists_thickening_subset_open (d.val.open_target.inter S.targetOpen) himg_sub
  have hev_d : ∀ᶠ t in 𝓝 (0 : Time), ∀ p : E_sub, ∀ y ∈ L_M,
      Z (t, p.1) y ∈ d.val.source ∧ ‖d.val (Z (t, p.1) y) - d.val (X p.1 y)‖ < η_t / 3 := by
    refine over_set (P := E_sub) (B := fun z => Z (z.1.1, z.1.2.1) z.2 ∈ d.val.source ∧
        ‖d.val (Z (z.1.1, z.1.2.1) z.2) - d.val (X z.1.2.1 z.2)‖ < η_t / 3) hLM fun p y hy => ?_
    have hcontZ : ContinuousAt (fun z : (Time × E_sub) × M => Z (z.1.1, z.1.2.1) z.2) ((0, p), y) :=
      (hZ.cont_uncurry.comp
        (((continuous_fst.comp continuous_fst).prodMk
          (continuous_subtypeVal.comp (continuous_snd.comp continuous_fst))).prodMk
          continuous_snd)).continuousAt
    have hcontX : ContinuousAt (fun z : (Time × E_sub) × M => X z.1.2.1 z.2) ((0, p), y) :=
      (hZ.cont_uncurry.comp
        ((continuous_const (y := (0 : Time)).prodMk
          (continuous_subtypeVal.comp (continuous_snd.comp continuous_fst))).prodMk
          continuous_snd)).continuousAt.congr (Eventually.of_forall fun z => congrFun (hZ0 z.1.2.1) z.2)
    have hZd0 : Z (0, p.1) y ∈ d.val.source := by rw [hZ0]; exact hXd p.1 p.2 y hy
    have h1 : ∀ᶠ z : (Time × E_sub) × M in 𝓝 ((0, p), y), Z (z.1.1, z.1.2.1) z.2 ∈ d.val.source :=
      hcontZ.eventually (d.val.open_source.eventually_mem hZd0)
    have h2a : ContinuousAt (fun z : (Time × E_sub) × M => d.val (Z (z.1.1, z.1.2.1) z.2)) ((0, p), y) :=
      (d.val.continuousAt hZd0).tendsto.comp hcontZ.tendsto
    have h2b : ContinuousAt (fun z : (Time × E_sub) × M => d.val (X z.1.2.1 z.2)) ((0, p), y) :=
      (d.val.continuousAt (hXd p.1 p.2 y hy)).tendsto.comp hcontX.tendsto
    have h3 : ∀ᶠ z : (Time × E_sub) × M in 𝓝 ((0, p), y),
        ‖d.val (Z (z.1.1, z.1.2.1) z.2) - d.val (X z.1.2.1 z.2)‖ < η_t / 3 := by
      refine (h2a.sub h2b).norm.eventually (gt_mem_nhds ?_)
      simp [hZ0 p.1, show (0 : ℝ) < η_t / 3 by positivity]
    exact h1.and h3
  obtain ⟨r₀, hr₀⟩ := clip hev_d
  -- Step 4: Set up `curved_local_inverse S` on `Time × E_sub` with `K'_c ⊆ interior L_c`
  let Z_c : Time × E_sub → R n → R q :=
    fun a => Curved.inCharts (Z (r₀.re (a.1, a.2.1))) c d
  let g_t : Time × E_sub → R n → Mat n := fun a x =>
    if x ∈ c.val.target then
      Curved.induced (h d) (Z_c a) x +
        (α a.2.1 * β (c.val.symm x)) • (g c x - Curved.induced (h d) (Z_c a) x)
    else Curved.induced (h d) (Z_c a) x
  have hZc_in_Starg : ∀ (t : Time) (p : E_sub), ∀ y ∈ L_M, Z_c (t, p) (c.val y) ∈ S.target := by
    intro t p y hy
    have hdom := hr₀ t p y hy
    have hzc : Z_c (t, p) (c.val y) = d.val (Z (r₀.re (t, p.1)) y) := by
      change d.val (Z (r₀.re (t, p.1)) (c.val.symm (c.val y))) = _
      rw [c.val.left_inv (hLc hy)]
    rw [hzc]
    refine (hth_t (mem_thickening_iff.mpr ⟨d.val (X p.1 y), ⟨(p, y), ⟨trivial, hy⟩, rfl⟩, ?_⟩)).2
    rw [dist_eq_norm_sub]
    have : ‖d.val (Z (r₀.re (t, p.1)) y) - d.val (X p.1 y)‖ < η_t / 3 := hdom.2
    linarith
  have hZc_on : On L_c Z_c := by
    rintro ⟨t, p⟩ _ ⟨y, hy, rfl⟩
    have hdom := hr₀ t p y hy
    have hfam := hZ.2 c d (r₀.re (t, p.1)) (c.val y) (c.val.map_source (hLc hy)) trivial
      (by rw [c.val.left_inv (hLc hy)]; exact hdom.1)
    exact hfam.reparam (u := fun a : Time × E_sub => r₀.re (a.1, a.2.1))
      (r₀.continuous.comp (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))).continuousAt
      rfl
  have hgt_on : On L_c g_t := by
    rintro ⟨t, p⟩ _ ⟨y, hy, rfl⟩
    have hxc : c.val y ∈ c.val.target := c.val.map_source (hLc hy)
    have hh_reg : Reg (h d) (Z_c (t, p) (c.val y)) := S.metric_reg (hZc_in_Starg t p y hy)
    have hind_fam : Family (fun a => Curved.induced (h d) (Z_c a)) (t, p) (c.val y) :=
      family_curved_induced (hZc_on (t, p) _ ⟨y, hy, rfl⟩) hh_reg
    have hg_reg : Reg (g c) (c.val y) :=
      (c.val.open_target.eventually_mem hxc).mono fun z hz =>
        (hg.1 c).contDiffAt (c.val.open_target.mem_nhds hz)
    have hβ_reg : Reg (fun x => β (c.val.symm x)) (c.val y) :=
      (c.val.open_target.eventually_mem hxc).mono fun z hz =>
        scalar_of_smooth β.contMDiff c ⟨z, hz⟩
    have hα_at : ContinuousAt (fun a : Time × E_sub => α a.2.1) (t, p) :=
      hα_cont.continuousAt.comp (continuous_subtypeVal.comp continuous_snd).continuousAt
    have hdiff := (Family.const hg_reg).sub hind_fam
    have hprod := family_smul_param hα_at
      ((Family.const hβ_reg).bilin hdiff (ContinuousLinearMap.lsmul ℝ ℝ))
    have hsum := hind_fam.add hprod
    refine hsum.congr ?_
    filter_upwards [c.val.open_target.eventually_mem hxc] with z hz
    intro a
    change Curved.induced (h d) (Z_c a) z +
        α a.2.1 • (β (c.val.symm z) • (g c z - Curved.induced (h d) (Z_c a) z)) = g_t a z
    rw [show g_t a z = _ from ite_eq_left hz, mul_smul]
  have hfit_c : ∀ p : E_sub, ∀ x ∈ L_c, (x, jet k (Z_c (0, p)) x) ∈ S.domain := by
    rintro p _ ⟨y, hy, rfl⟩
    have h0' : Z_c (0, p) = Curved.inCharts (X p.1) c d := by
      simp [Z_c, r₀.start, hZ0]
    rw [h0']
    exact hXfit p.1 p.2 y hy
  have hsym_c : ∀ a : Time × E_sub, ∀ x ∈ L_c, ∀ᶠ z in 𝓝 x, ∀ i l, g_t a z i l = g_t a z l i := by
    rintro ⟨t, p⟩ _ ⟨y, hy, rfl⟩
    have hxc : c.val y ∈ c.val.target := c.val.map_source (hLc hy)
    have hdom_c : c.val y ∈ Curved.domain (Z (r₀.re (t, p.1))) c d :=
      ⟨hxc, by rw [mem_preimage, c.val.left_inv (hLc hy)]; exact (hr₀ t p y hy).1⟩
    have hZc_cont : ContinuousAt (Z_c (t, p)) (c.val y) :=
      (hZc_on (t, p) _ ⟨y, hy, rfl⟩).atPt.continuousAt
    filter_upwards [(Curved.Atlas.dom_open (hZ.smooth _) c d).eventually_mem hdom_c,
      hZc_cont.eventually (S.targetOpen.eventually_mem (hZc_in_Starg t p y hy))] with z hz hzS
    intro i l
    rw [show g_t (t, p) z = _ from ite_eq_left hz.1]
    have hsym_h := S.metricSymm _ hzS
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
      induced_symm hsym_h i l, hg.2.1 c z hz.1 i l]
  have hoff_c : ∀ a : Time × E_sub, ∀ x ∉ K'_c, g_t a x = Curved.induced (h d) (Z_c a) x := by
    intro a x hx
    unfold g_t
    split
    · rename_i hxc
      have hnot : c.val.symm x ∉ K'_M := fun hmem =>
        hx ⟨c.val.symm x, hmem, c.val.right_inv hxc⟩
      simp [hβ_zero _ hnot]
    · rfl
  have he_c : ∀ p : E_sub, g_t (0, p) = Curved.induced (h d) (Z_c (0, p)) := by
    intro p
    funext x
    unfold g_t
    split
    · rename_i hxc
      have h0' : Z_c (0, p) = Curved.inCharts (X p.1) c d := by
        simp [Z_c, r₀.start, hZ0]
      by_cases hxK : x ∈ K'_c
      · obtain ⟨y, hyK', rfl⟩ := hxK
        have hyL : y ∈ L_M := interior_subset (hK'_sub hyK')
        have hdomX : c.val y ∈ Curved.domain (X p.1) c d :=
          Curved.Atlas.at_dom (hLc hyL) (hXd p.1 p.2 y hyL)
        have hpb := pullback_eq_inCharts hh (hZ0 p.1 ▸ hZ.smooth (0, p.1)) c d hdomX
        have hsolX := hXsol p.1 c (c.val y) hxc trivial
        rw [h0', ← hpb, hsolX, sub_self, smul_zero, add_zero]
      · have hnot : c.val.symm x ∉ K'_M := fun hmem =>
          hxK ⟨c.val.symm x, hmem, c.val.right_inv hxc⟩
        simp [hβ_zero _ hnot]
    · rfl
  obtain ⟨r₁, u_sub, hu_fam, hu_off, hu_small, hu_eq, hu_stat⟩ :=
    curved_local_inverse S hK'c_comp hLc_comp hK'L_c hZc_on hgt_on hfit_c hsym_c hoff_c he_c
      (show (0 : ℝ) < η_t / 3 by positivity)
  -- Extend `u_sub` from `E_sub` to all `P` by `0` outside `E_P`
  let r : Clip := r₀.thenDo r₁
  let u_ext : Time × P → R n → R q := fun a =>
    if hp : a.2 ∈ E_P then u_sub (a.1, ⟨a.2, hp⟩) else 0
  have hu_zero_out : ∀ a : Time × P, a.2 ∉ interior Q'_P → u_ext a = 0 := by
    intro a ha
    unfold u_ext
    split
    · rename_i hp
      apply hu_stat (a.1, ⟨a.2, hp⟩)
      funext x
      unfold g_t
      split
      · simp [Clip.re, hα_0 a.2 ha]
      · rfl
    · rfl
  have hu_ext_off : ∀ a : Time × P, Off L_c (u_ext a) := by
    intro a
    unfold u_ext
    split
    · exact hu_off _
    · exact fun _ _ => rfl
  have hu_ext_fam : ∀ a : Time × P, ∀ x : R n, Family u_ext a x := by
    intro a x
    by_cases hp : a.2 ∈ interior E_P
    · have hmem : a.2 ∈ E_P := interior_subset hp
      let ι : Time × P → Time × E_sub := fun b =>
        if h : b.2 ∈ E_P then (b.1, ⟨b.2, h⟩) else (a.1, ⟨a.2, hmem⟩)
      have hopen : IsOpen (univ ×ˢ interior E_P : Set (Time × P)) := isOpen_univ.prod isOpen_interior
      have hι_cont : ContinuousAt ι a := by
        have hc2 : ContinuousAt (fun b : Time × P => (ι b).2) a := by
          rw [Topology.IsInducing.subtypeVal.continuousAt_iff]
          refine continuousAt_snd.congr ?_
          filter_upwards [hopen.eventually_mem ⟨trivial, hp⟩] with b hb
          simp [ι, interior_subset hb.2]
        have hc1 : ContinuousAt (fun b : Time × P => (ι b).1) a := by
          refine continuousAt_fst.congr ?_
          filter_upwards [hopen.eventually_mem ⟨trivial, hp⟩] with b hb
          simp [ι, interior_subset hb.2]
        exact hc1.prodMk hc2
      have hfam_sub : Family (fun b => u_sub (ι b)) a x :=
        (hu_fam (ι a) x).reparam hι_cont rfl
      refine family_congr_nhds hfam_sub ?_
      filter_upwards [(hopen.prod isOpen_univ).eventually_mem ⟨⟨trivial, hp⟩, trivial⟩] with z hz
      have hzE : z.1.2 ∈ E_P := interior_subset hz.1.2
      exact EventuallyEq.of_eq (by simp [u_ext, ι, hzE])
    · have hnotQ : a.2 ∉ Q'_P := fun hq => hp (hQ'_sub hq)
      have hopen : IsOpen (univ ×ˢ Q'_Pᶜ : Set (Time × P)) :=
        isOpen_univ.prod hQ'P.isClosed.isOpen_compl
      refine family_congr_nhds (Family.const (v := (0 : R n → R q)) (Reg.of_global contDiff_const)) ?_
      filter_upwards [(hopen.prod isOpen_univ).eventually_mem ⟨⟨trivial, hnotQ⟩, trivial⟩] with z hz
      have hnot_int : z.1.2 ∉ interior Q'_P := fun h => hz.1.2 (interior_subset h)
      exact EventuallyEq.of_eq (hu_zero_out z.1 hnot_int).symm
  have htarg_in : ∀ a : Time × P, a.2 ∈ E_P → ∀ y ∈ L_M,
      Curved.inCharts (Z (r.re a)) c d (c.val y) + u_ext a (c.val y) ∈ d.val.target := by
    intro a hp y hy
    have hdom := hr₀ (r₁.time a.1) ⟨a.2, hp⟩ y hy
    have hu_bd : ‖u_ext a (c.val y)‖ ≤ η_t / 3 := by
      simp only [u_ext, hp, ↓reduceDIte]
      exact (hu_small (a.1, ⟨a.2, hp⟩) (c.val y)).val
    refine (hth_t ?_).1
    rw [mem_thickening_iff]
    refine ⟨d.val (X a.2 y), ⟨(⟨a.2, hp⟩, y), ⟨trivial, hy⟩, rfl⟩, ?_⟩
    rw [dist_eq_norm_sub]
    have hzc : Curved.inCharts (Z (r.re a)) c d (c.val y) = d.val (Z (r.re a) y) := by
      change d.val (Z (r.re a) (c.val.symm (c.val y))) = _
      rw [c.val.left_inv (hLc hy)]
    rw [hzc]
    have hsplit : d.val (Z (r.re a) y) + u_ext a (c.val y) - d.val (X a.2 y) =
        (d.val (Z (r.re a) y) - d.val (X a.2 y)) + u_ext a (c.val y) := by abel
    rw [hsplit]
    have h1 : ‖d.val (Z (r.re a) y) - d.val (X a.2 y)‖ < η_t / 3 := by
      simpa [r, Clip.thenDo, Clip.re] using hdom.2
    calc
      ‖(d.val (Z (r.re a) y) - d.val (X a.2 y)) + u_ext a (c.val y)‖
        ≤ ‖d.val (Z (r.re a) y) - d.val (X a.2 y)‖ + ‖u_ext a (c.val y)‖ := norm_add_le _ _
      _ < η_t / 3 + η_t / 3 := add_lt_add_of_lt_of_le h1 hu_bd
      _ < η_t := by linarith
  -- Define `Z'` via `paramCurvedPlace`
  let Z' : Time × P → M → N := paramCurvedPlace c d E_P (Z ∘ r.re) u_ext
  have hZ'_out : ∀ a y, (a.2, y) ∉ Q'_P ×ˢ L_M → Z' a y = Z (r.re a) y := by
    intro a y hnot
    unfold Z' paramCurvedPlace
    split
    · rename_i hp
      by_cases hy : y ∈ L_M
      · have hnotQ : a.2 ∉ interior Q'_P := fun h => hnot ⟨interior_subset h, hy⟩
        have hu0 : u_ext a = 0 := hu_zero_out a hnotQ
        unfold curvedPlace
        split
        · rename_i hcd
          have hcd2 : Z (r.re a) y ∈ d.val.source := hcd.2
          simp [hu0, d.val.left_inv hcd2]
        · rfl
      · have hy_c : c.val y ∉ L_c → u_ext a (c.val y) = 0 := hu_ext_off a (c.val y)
        unfold curvedPlace
        split
        · rename_i hcd
          have hnot_img : c.val y ∉ L_c := by
            rintro ⟨z, hzL, hzeq⟩
            exact hy (c.val.injOn (hLc hzL) hcd.1 hzeq ▸ hzL)
          have hcd2 : Z (r.re a) y ∈ d.val.source := hcd.2
          simp [hy_c hnot_img, d.val.left_inv hcd2]
        · rfl
    · rfl
  have hZ'_eq_place : ∀ a : Time × P, a.2 ∈ E_P → ∀ y ∈ L_M,
      Z' a y = d.val.symm (d.val (Z (r.re a) y) + u_ext a (c.val y)) := by
    intro a hp y hy
    have hdom := hr₀ (r₁.time a.1) ⟨a.2, hp⟩ y hy
    have hcd : y ∈ c.val.source ∧ Z (r.re a) y ∈ d.val.source :=
      ⟨hLc hy, by simpa [r, Clip.thenDo, Clip.re] using hdom.1⟩
    simp [Z', paramCurvedPlace, hp, curvedPlace, hcd]
  have hZ'_maps : CurvedMaps n q Set.univ Z' := by
    have hZr : CurvedMaps n q Set.univ (Z ∘ r.re) := hZ.reparam r.continuous
    have hQL_closed : IsClosed (Q'_P ×ˢ L_M) := hQ'P.isClosed.prod hLM.isClosed
    refine ⟨?_, ?_⟩
    · rw [univ_prod_univ, continuousOn_univ, continuous_iff_continuousAt]
      rintro ⟨a, y₀⟩
      by_cases hmem : (a.2, y₀) ∈ Q'_P ×ˢ L_M
      · have hpE : a.2 ∈ interior E_P := hQ'_sub hmem.1
        have hp : a.2 ∈ E_P := interior_subset hpE
        have hyc : y₀ ∈ c.val.source := hLc hmem.2
        have hzd : Z (r.re a) y₀ ∈ d.val.source := by
          simpa [r, Clip.thenDo, Clip.re] using (hr₀ (r₁.time a.1) ⟨a.2, hp⟩ y₀ hmem.2).1
        have hopen_E : IsOpen ((univ ×ˢ interior E_P : Set (Time × P)) ×ˢ c.val.source) :=
          (isOpen_univ.prod isOpen_interior).prod c.val.open_source
        have hopen_d : ∀ᶠ z : (Time × P) × M in 𝓝 (a, y₀), Z (r.re z.1) z.2 ∈ d.val.source :=
          hZr.cont_uncurry.continuousAt.eventually (d.val.open_source.eventually_mem hzd)
        have hev : (fun z : (Time × P) × M => Z' z.1 z.2) =ᶠ[𝓝 (a, y₀)]
            fun z => d.val.symm (d.val (Z (r.re z.1) z.2) + u_ext z.1 (c.val z.2)) := by
          filter_upwards [hopen_E.eventually_mem ⟨⟨trivial, hpE⟩, hyc⟩, hopen_d] with z hz1 hz2
          simp [Z', paramCurvedPlace, interior_subset hz1.1.2, curvedPlace, hz1.2, hz2]
        have harg_c : ContinuousAt (fun z : (Time × P) × M =>
            d.val (Z (r.re z.1) z.2) + u_ext z.1 (c.val z.2)) (a, y₀) := by
          have h1 : ContinuousAt (fun z : (Time × P) × M => d.val (Z (r.re z.1) z.2)) (a, y₀) :=
            (d.val.continuousAt hzd).tendsto.comp
              (hZr.cont_uncurry.continuousAt (x := (a, y₀))).tendsto
          have hg2 : ContinuousAt (fun z : (Time × P) × M => (z.1, c.val z.2)) (a, y₀) :=
            continuousAt_fst.prodMk ((c.val.continuousAt hyc).comp continuousAt_snd)
          have h2 : ContinuousAt (fun z : (Time × P) × M => u_ext z.1 (c.val z.2)) (a, y₀) :=
            (hu_ext_fam a (c.val y₀)).value.tendsto.comp hg2.tendsto
          exact h1.add h2
        have hval_t : d.val (Z (r.re a) y₀) + u_ext a (c.val y₀) ∈ d.val.target := by
          have := htarg_in a hp y₀ hmem.2
          simpa [Curved.inCharts, c.val.left_inv hyc] using this
        have hcs : ContinuousAt (fun z : (Time × P) × M =>
            d.val.symm (d.val (Z (r.re z.1) z.2) + u_ext z.1 (c.val z.2))) (a, y₀) :=
          (d.val.symm.continuousAt hval_t).tendsto.comp harg_c.tendsto
        exact hcs.congr hev.symm
      · have hopen_out : IsOpen {z : (Time × P) × M | (z.1.2, z.2) ∉ Q'_P ×ˢ L_M} :=
          hQL_closed.isOpen_compl.preimage
            ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
        have hev : (fun z : (Time × P) × M => Z' z.1 z.2) =ᶠ[𝓝 (a, y₀)]
            fun z => Z (r.re z.1) z.2 := by
          filter_upwards [hopen_out.eventually_mem hmem] with z hz
          exact hZ'_out z.1 z.2 hz
        exact hZr.cont_uncurry.continuousAt.congr hev.symm
    · intro a' e' a x₀ hx₀ _ he₀
      let y₀ := a'.val.symm x₀
      by_cases hmem : (a.2, y₀) ∈ Q'_P ×ˢ L_M
      · have hpE : a.2 ∈ interior E_P := hQ'_sub hmem.1
        have hp : a.2 ∈ E_P := interior_subset hpE
        have hyc : y₀ ∈ c.val.source := hLc hmem.2
        have hov : x₀ ∈ overlap a' c := ⟨hx₀, hyc⟩
        have hzd : Z (r.re a) y₀ ∈ d.val.source := by
          simpa [r, Clip.thenDo, Clip.re] using (hr₀ (r₁.time a.1) ⟨a.2, hp⟩ y₀ hmem.2).1
        have hch_reg : Reg (changeCoord a' c) x₀ :=
          ((overlap_open a' c).eventually_mem hov).mono fun _ hz => change_smooth hz
        have hZ_fam : Family (fun b => Curved.inCharts (Z (r.re b)) c d) a (changeCoord a' c x₀) :=
          hZr.2 c d a (changeCoord a' c x₀) (c.val.map_source hyc) trivial
            (by change Z (r.re a) (c.val.symm (c.val y₀)) ∈ d.val.source
                rw [c.val.left_inv hyc]; exact hzd)
        have hsum_fam : Family (fun b => (Curved.inCharts (Z (r.re b)) c d + u_ext b) ∘ changeCoord a' c)
            a x₀ := (hZ_fam.add (hu_ext_fam a (changeCoord a' c x₀))).pull hch_reg rfl
        have hde_ov : (Curved.inCharts (Z (r.re a)) c d + u_ext a) (changeCoord a' c x₀) ∈
            overlap d e' := by
          refine ⟨htarg_in a hp y₀ hmem.2, ?_⟩
          change d.val.symm (Curved.inCharts (Z (r.re a)) c d (c.val y₀) + u_ext a (c.val y₀)) ∈
            e'.val.source
          have hpl : Z' a y₀ = d.val.symm (Curved.inCharts (Z (r.re a)) c d (c.val y₀) +
              u_ext a (c.val y₀)) := by
            rw [hZ'_eq_place a hp y₀ hmem.2]
            simp [Curved.inCharts, c.val.left_inv hyc]
          rw [← hpl]
          exact he₀
        have hde_reg : Reg (changeCoord d e')
            ((Curved.inCharts (Z (r.re a)) c d + u_ext a) (changeCoord a' c x₀)) :=
          ((overlap_open d e').eventually_mem hde_ov).mono fun _ hz => change_smooth hz
        have hcomp_fam := family_comp_smooth hsum_fam hde_reg
        refine family_congr_nhds hcomp_fam ?_
        have hopen_E : IsOpen (univ ×ˢ interior E_P : Set (Time × P)) :=
          isOpen_univ.prod isOpen_interior
        have hcont_symm : ContinuousAt (fun z : (Time × P) × R n => (z.1, a'.val.symm z.2)) (a, x₀) :=
          continuousAt_fst.prodMk ((a'.val.symm.continuousAt hx₀).comp continuousAt_snd)
        have hZ_in_d : ∀ᶠ z : (Time × P) × R n in 𝓝 (a, x₀),
            Z (r.re z.1) (a'.val.symm z.2) ∈ d.val.source :=
          (hZr.cont_uncurry.continuousAt.comp hcont_symm).eventually (d.val.open_source.eventually_mem hzd)
        have hnbhd : ∀ᶠ z : (Time × P) × R n in 𝓝 (a, x₀),
            z.1.2 ∈ interior E_P ∧ z.2 ∈ overlap a' c ∧ Z (r.re z.1) (a'.val.symm z.2) ∈ d.val.source :=
          ((hopen_E.prod (overlap_open a' c)).eventually_mem ⟨⟨trivial, hpE⟩, hov⟩).and hZ_in_d
            |>.mono fun _ h => ⟨h.1.1.2, h.1.2, h.2⟩
        filter_upwards [eventually_eventually_nhds.mpr hnbhd] with z hz
        have hv := (continuousAt_const (y := z.1) |>.prodMk_nhds (continuousAt_id (x := z.2)))
        filter_upwards [hv.eventually hz] with w hw
        dsimp only [id_eq] at hw
        have hwc : a'.val.symm w ∈ c.val.source := hw.2.1.2
        change e'.val (d.val.symm (d.val (Z (r.re z.1) (c.val.symm (c.val (a'.val.symm w)))) +
            u_ext z.1 (c.val (a'.val.symm w)))) = e'.val (Z' z.1 (a'.val.symm w))
        rw [c.val.left_inv hwc]
        simp [Z', paramCurvedPlace, interior_subset hw.1, curvedPlace, hwc, hw.2.2]
      · have hopen_out : IsOpen {z : (Time × P) × R n |
            z.2 ∈ a'.val.target ∧ (z.1.2, a'.val.symm z.2) ∉ Q'_P ×ˢ L_M} := by
          have h1 : IsOpen {z : (Time × P) × R n | z.2 ∈ a'.val.target} :=
            a'.val.open_target.preimage continuous_snd
          have h2 : ContinuousOn (fun z : (Time × P) × R n => (z.1.2, a'.val.symm z.2))
              {z | z.2 ∈ a'.val.target} :=
            (continuous_snd.comp continuous_fst).continuousOn.prodMk
              (a'.val.symm.continuousOn.comp continuous_snd.continuousOn fun _ hz => hz)
          exact h2.isOpen_inter_preimage h1 hQL_closed.isOpen_compl
        have heZ : Z (r.re a) y₀ ∈ e'.val.source := by
          have := hZ'_out a y₀ hmem
          rwa [← this]
        have hbase_fam := hZr.2 a' e' a x₀ hx₀ trivial heZ
        refine family_congr_nhds hbase_fam ?_
        filter_upwards [eventually_eventually_nhds.mpr (hopen_out.eventually_mem ⟨hx₀, hmem⟩)] with z hz
        have hv := (continuousAt_const (y := z.1) |>.prodMk_nhds (continuousAt_id (x := z.2)))
        filter_upwards [hv.eventually hz] with w hw
        exact congrArg e'.val (hZ'_out z.1 (a'.val.symm w) hw.2).symm
  have hZ'_stat : ∀ a : Time × P, Z (r.re a) = X a.2 → Z' a = X a.2 := by
    intro a hZX
    have hu0 : u_ext a = 0 := by
      unfold u_ext
      split
      · rename_i hp
        apply hu_stat (a.1, ⟨a.2, hp⟩)
        funext x
        unfold g_t
        split
        · rename_i hxc
          have hZc_eq : Z_c (r₁.re (a.1, ⟨a.2, hp⟩)) = Curved.inCharts (X a.2) c d := by
            simp only [Z_c, Clip.re]
            change Curved.inCharts (Z (r.re a)) c d = _
            rw [hZX]
          by_cases hxK : x ∈ K'_c
          · obtain ⟨y, hyK', rfl⟩ := hxK
            have hyL : y ∈ L_M := interior_subset (hK'_sub hyK')
            have hdomX : c.val y ∈ Curved.domain (X a.2) c d :=
              Curved.Atlas.at_dom (hLc hyL) (hXd a.2 hp y hyL)
            have hpb := pullback_eq_inCharts hh (hZ0 a.2 ▸ hZ.smooth (0, a.2)) c d hdomX
            have hsolX := hXsol a.2 c (c.val y) hxc trivial
            rw [hZc_eq, ← hpb, hsolX, sub_self, smul_zero, add_zero]
          · have hnot : c.val.symm x ∉ K'_M := fun hmem =>
              hxK ⟨c.val.symm x, hmem, c.val.right_inv hxc⟩
            simp [hβ_zero _ hnot]
        · rfl
      · rfl
    funext y
    unfold Z' paramCurvedPlace
    split
    · unfold curvedPlace
      split
      · rename_i hcd
        have hcd2 : Z (r.re a) y ∈ d.val.source := hcd.2
        simp only [hu0, Pi.zero_apply, add_zero, Function.comp_apply, d.val.left_inv hcd2]
        exact congrFun hZX y
      · simp [hZX]
    · simp [hZX]
  have hZ'_0 : ∀ p, Z' (0, p) = X p := fun p =>
    hZ'_stat (0, p) (by rw [r.start, hZ0 p])
  refine ⟨r, Z', hZ'_maps, hZ'_0, hZ'_out, hZ'_stat, ?_⟩
  intro a y hy c' x hx hcx
  by_cases hmem : (a.2, y) ∈ Q'_P ×ˢ L_M
  · have hp : a.2 ∈ E_P := interior_subset (hQ'_sub hmem.1)
    have hyc : y ∈ c.val.source := hLc hmem.2
    have hov : x ∈ overlap c' c := ⟨hx, by rwa [mem_preimage, hcx]⟩
    refine pullback_eq_tensor_of_overlap hh hg (hZ'_maps.smooth a) hov ?_
    have hch_eq : changeCoord c' c x = c.val y := by simp [changeCoord, hcx]
    rw [hch_eq]
    have hdomZ : c.val y ∈ Curved.domain (Z (r.re a)) c d :=
      Curved.Atlas.at_dom hyc (by simpa [r, Clip.thenDo, Clip.re] using
        (hr₀ (r₁.time a.1) ⟨a.2, hp⟩ y hmem.2).1)
    have hdomZ' : c.val y ∈ Curved.domain (Z' a) c d := by
      refine ⟨c.val.map_source hyc, ?_⟩
      change Z' a (c.val.symm (c.val y)) ∈ d.val.source
      rw [c.val.left_inv hyc, hZ'_eq_place a hp y hmem.2]
      exact d.val.map_target (by
        have := htarg_in a hp y hmem.2
        simpa [Curved.inCharts, c.val.left_inv hyc] using this)
    have hpl_germ : Curved.inCharts (Z' a) c d =ᶠ[𝓝 (c.val y)]
        Curved.inCharts (Z (r.re a)) c d + u_ext a := by
      have h1 := curvedPlace_inCharts_germ (hZ.smooth (r.re a))
        (contDiff_iff_contDiffAt.mpr fun w => (hu_ext_fam a w).atPt) hdomZ (htarg_in a hp y hmem.2)
      -- Simply note `Z' a = curvedPlace c d (Z (r.re a)) (u_ext a)` since `a.2 ∈ E_P`
      have hZ'_eq_fn : Z' a = curvedPlace c d (Z (r.re a)) (u_ext a) := by
        funext z; simp [Z', paramCurvedPlace, hp]
      rw [hZ'_eq_fn]
      exact h1
    rw [pullback_eq_inCharts hh (hZ'_maps.smooth a) c d hdomZ']
    have hind_eq : Curved.induced (h d) (Curved.inCharts (Z' a) c d) (c.val y) =
        Curved.induced (h d) (Curved.inCharts (Z (r.re a)) c d + u_ext a) (c.val y) := by
      have hval' := hpl_germ.eq_of_nhds
      funext a1 b1
      simp only [Curved.induced, hval', hpl_germ.fderiv_eq]
    rw [hind_eq]
    have hsol_eq : Curved.induced (h d) (Curved.inCharts (Z (r.re a)) c d + u_ext a) (c.val y) =
        g_t (r₁.re (a.1, ⟨a.2, hp⟩)) (c.val y) := by
      have h2 := congrFun (hu_eq (a.1, ⟨a.2, hp⟩)) (c.val y)
      simpa [u_ext, hp, Z_c, r, Clip.thenDo, Clip.re] using h2
    rw [hsol_eq]
    rw [show g_t (r₁.re (a.1, ⟨a.2, hp⟩)) (c.val y) = _ from ite_eq_left (c.val.map_source hyc)]
    rw [c.val.left_inv hyc]
    rcases hy with hyU | hyQ
    · have hZ_ex := hZex (r.re a) y hyU c (c.val y) (c.val.map_source hyc) (c.val.left_inv hyc)
      rw [pullback_eq_inCharts hh (hZ.smooth (r.re a)) c d hdomZ] at hZ_ex
      have hZc_eq : Curved.induced (h d) (Z_c (r₁.re (a.1, ⟨a.2, hp⟩))) (c.val y) = g c (c.val y) := by
        simpa [Z_c, r, Clip.thenDo, Clip.re] using hZ_ex
      rw [hZc_eq, sub_self, smul_zero, add_zero]
    · have hα1 : α a.2 = 1 := hα_1 a.2 (interior_subset hyQ.1)
      have hβ1 : β y = 1 := hβ_1 y (interior_subset hyQ.2)
      simp [Clip.re, hα1, hβ1]
  · have hyU : (a.2, y) ∈ U_ex := hy.resolve_right fun hQ =>
      hmem ⟨interior_subset (hQ_sub (interior_subset hQ.1)),
        interior_subset (hK'_sub (interior_subset (hK_sub (interior_subset hQ.2))))⟩
    have hQL_closed : IsClosed (Q'_P ×ˢ L_M) := hQ'P.isClosed.prod hLM.isClosed
    have hgerm : Z' a =ᶠ[𝓝 y] Z (r.re a) := by
      have hopen : IsOpen {z : M | (a.2, z) ∉ Q'_P ×ˢ L_M} :=
        hQL_closed.isOpen_compl.preimage (continuous_const.prodMk continuous_id)
      filter_upwards [hopen.eventually_mem hmem] with z hz
      exact hZ'_out a z hz
    rw [← hcx] at hgerm
    rw [pullback_congr_germ hh (hZ'_maps.smooth a) (hZ.smooth (r.re a)) hx hgerm]
    exact hZex (r.re a) y hyU c' x hx hcx

/-- Extend `CurvedCarried` over one compact product box `K_P ×ˢ K_M` lying inside a single
source-target chart pair `(c, d)` with `CurvedMachine n (h d) k`. -/
theorem curved_box_step
    [CompactSpace P] [T2Space P]
    [T2Space M] [SecondCountableTopology M] [IsManifold 𝓘(ℝ, R n) ∞ M]
    [T2Space N] [IsManifold 𝓘(ℝ, R q) ∞ N]
    {h : Tensors q N} (hh : SmoothTensor h)
    {V : Set M} (hV : IsOpen V)
    {g : Tensors n M} (hg : SmoothTensor g)
    {X : P → M → N} {H : Time × P → M → N}
    (hX : CurvedMaps n q Set.univ X)
    (hXsol : ∀ p, CurvedSolves h Set.univ g (X p))
    (hH : CurvedMaps n q V H)
    (hHsol : ∀ a, CurvedSolves h V g (H a))
    (hH0 : ∀ p, EqOn (H (0, p)) (X p) V)
    {A : Set (P × M)} (hA : IsCompact A) (prev : CurvedCarried h V g X H A)
    {c : Chart n M} {d : Chart q N} (S : CurvedMachine n (h d) k)
    {K_P E'_P E_P : Set P} {K_M F'_M F_M : Set M}
    (hKP : IsCompact K_P) (hE'P : IsCompact E'_P) (hEP : IsCompact E_P)
    (hKE' : K_P ⊆ interior E'_P) (hE'E : E'_P ⊆ interior E_P)
    (hKM : IsCompact K_M) (_hF'M : IsCompact F'_M) (hFM : IsCompact F_M)
    (hKF' : K_M ⊆ interior F'_M) (hF'F : F'_M ⊆ interior F_M)
    (hFV : F_M ⊆ V) (hFc : F_M ⊆ c.val.source)
    (hXd : ∀ p ∈ E_P, ∀ y ∈ F_M, X p y ∈ d.val.source)
    (hXfit : ∀ p ∈ E_P, ∀ y ∈ F_M,
      (c.val y, jet k (Curved.inCharts (X p) c d) (c.val y)) ∈ S.domain) :
    CurvedCarried h V g X H (A ∪ (K_P ×ˢ K_M)) := by
  classical
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (R n) M
  obtain ⟨Y, W, D_M, s, hW, hAW, hWV, hDM, hDMV, hY, hYsol, hY0, hYout, hYhold, hYstat⟩ := prev
  -- Step 1: Bump `ψ : P → ℝ` (`1` on `O_P ⊇ K_P`, `0` outside `interior E'_P`) and
  -- smooth bump `χ : M → ℝ` (`1` on `O_M ⊇ K_M`, `0` outside `F''_M ⊆ interior F'_M`)
  obtain ⟨K'_P, hK'P, hKK'P, hK'E'⟩ := exists_compact_between hKP isOpen_interior hKE'
  obtain ⟨ψ_map, hψ_0, hψ_1, hψ_Icc⟩ :=
    exists_continuous_zero_one_of_isClosed isOpen_interior.isClosed_compl hK'P.isClosed
      (Set.disjoint_compl_left_iff_subset.mpr hK'E')
  let O_P : Set P := interior K'_P
  have hOP_open : IsOpen O_P := isOpen_interior
  have hKOP : K_P ⊆ O_P := hKK'P
  obtain ⟨F''_M, hF''M, hKF'', hF''F'⟩ := exists_compact_between hKM isOpen_interior hKF'
  obtain ⟨χ, hχ_one, hχ_zero, hχ_Icc⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    𝓘(ℝ, R n) (n := ⊤) hKM.isClosed hKF''
  let O_M : Set M := V ∩ interior {y | χ y = 1}
  have hOM_open : IsOpen O_M := hV.inter isOpen_interior
  have hKOM : K_M ⊆ O_M :=
    subset_inter (((hKF'.trans interior_subset).trans (hF'F.trans interior_subset)).trans hFV)
      (subset_interior_iff_mem_nhdsSet.mpr hχ_one)
  -- Step 2: Clip `r_b` so `Y (r_b.re ·)` and `H (s.re (r_b.re ·))` stay in `d.source` and close to `X` on `E_P × F_M`
  let E_sub := {p : P // p ∈ E_P}
  have : CompactSpace E_sub := isCompact_iff_compactSpace.mp hEP
  let img_X : Set (R q) := (fun z : E_sub × M => d.val (X z.1.1 z.2)) '' (univ ×ˢ F_M)
  have himg_cont : ContinuousOn (fun z : E_sub × M => d.val (X z.1.1 z.2)) (univ ×ˢ F_M) := by
    intro z hz
    have hXc : ContinuousAt (fun w : E_sub × M => X w.1.1 w.2) z :=
      (hX.cont_uncurry.comp ((continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd)).continuousAt
    exact ContinuousAt.continuousWithinAt
      ((d.val.continuousAt (hXd z.1.1 z.1.2 z.2 hz.2)).tendsto.comp hXc.tendsto)
  have himg_comp : IsCompact img_X := (isCompact_univ.prod hFM).image_of_continuousOn himg_cont
  have himg_sub : img_X ⊆ d.val.target := by
    rintro _ ⟨⟨p, y⟩, ⟨_, hy⟩, rfl⟩
    exact d.val.map_source (hXd p.1 p.2 y hy)
  obtain ⟨η_b, hη_b, hth_b⟩ := himg_comp.exists_thickening_subset_open d.val.open_target himg_sub
  let Hs : Time × P → M → N := H ∘ s.re
  have hHs : CurvedMaps n q V Hs := hH.reparam s.continuous
  have hev_b : ∀ᶠ t in 𝓝 (0 : Time), ∀ p : E_sub, ∀ y ∈ F_M,
      Y (t, p.1) y ∈ d.val.source ∧ Hs (t, p.1) y ∈ d.val.source ∧
      ‖d.val (Y (t, p.1) y) - d.val (X p.1 y)‖ < η_b / 2 ∧
      ‖d.val (Hs (t, p.1) y) - d.val (X p.1 y)‖ < η_b / 2 := by
    refine over_set (P := E_sub) (B := fun z =>
        Y (z.1.1, z.1.2.1) z.2 ∈ d.val.source ∧ Hs (z.1.1, z.1.2.1) z.2 ∈ d.val.source ∧
        ‖d.val (Y (z.1.1, z.1.2.1) z.2) - d.val (X z.1.2.1 z.2)‖ < η_b / 2 ∧
        ‖d.val (Hs (z.1.1, z.1.2.1) z.2) - d.val (X z.1.2.1 z.2)‖ < η_b / 2) hFM fun p y hy => ?_
    have hproj : Continuous (fun z : (Time × E_sub) × M => ((z.1.1, z.1.2.1), z.2)) :=
      ((continuous_fst.comp continuous_fst).prodMk
        (continuous_subtypeVal.comp (continuous_snd.comp continuous_fst))).prodMk continuous_snd
    have hcontY : ContinuousAt (fun z : (Time × E_sub) × M => Y (z.1.1, z.1.2.1) z.2) ((0, p), y) :=
      (hY.cont_uncurry.comp hproj).continuousAt
    have hcontHs : ContinuousAt (fun z : (Time × E_sub) × M => Hs (z.1.1, z.1.2.1) z.2) ((0, p), y) :=
      (hHs.cont_open (p := (0, p.1)) hV (hFV hy)).tendsto.comp
        (hproj.continuousAt (x := ((0, p), y))).tendsto
    have hcontX : ContinuousAt (fun z : (Time × E_sub) × M => X z.1.2.1 z.2) ((0, p), y) :=
      (hX.cont_uncurry.comp
        ((continuous_subtypeVal.comp (continuous_snd.comp continuous_fst)).prodMk continuous_snd)).continuousAt
    have hHs0 : Hs (0, p.1) y = X p.1 y := by simp [Hs, s.start, hH0 p.1 (hFV hy)]
    have hYd0 : Y (0, p.1) y ∈ d.val.source := by rw [hY0]; exact hXd p.1 p.2 y hy
    have hHsd0 : Hs (0, p.1) y ∈ d.val.source := by rw [hHs0]; exact hXd p.1 p.2 y hy
    have h1 := hcontY.eventually (d.val.open_source.eventually_mem hYd0)
    have h2 := hcontHs.eventually (d.val.open_source.eventually_mem hHsd0)
    have h3 : ∀ᶠ z : (Time × E_sub) × M in 𝓝 ((0, p), y),
        ‖d.val (Y (z.1.1, z.1.2.1) z.2) - d.val (X z.1.2.1 z.2)‖ < η_b / 2 := by
      have hc1 : ContinuousAt (fun z : (Time × E_sub) × M => d.val (Y (z.1.1, z.1.2.1) z.2)) ((0, p), y) :=
        (d.val.continuousAt hYd0).tendsto.comp hcontY.tendsto
      have hc2 : ContinuousAt (fun z : (Time × E_sub) × M => d.val (X z.1.2.1 z.2)) ((0, p), y) :=
        (d.val.continuousAt (hXd p.1 p.2 y hy)).tendsto.comp hcontX.tendsto
      exact (hc1.sub hc2).norm.eventually (gt_mem_nhds (by simp [hY0 p.1, show (0 : ℝ) < η_b / 2 by positivity]))
    have h4 : ∀ᶠ z : (Time × E_sub) × M in 𝓝 ((0, p), y),
        ‖d.val (Hs (z.1.1, z.1.2.1) z.2) - d.val (X z.1.2.1 z.2)‖ < η_b / 2 := by
      have hc1 : ContinuousAt (fun z : (Time × E_sub) × M => d.val (Hs (z.1.1, z.1.2.1) z.2)) ((0, p), y) :=
        (d.val.continuousAt hHsd0).tendsto.comp hcontHs.tendsto
      have hc2 : ContinuousAt (fun z : (Time × E_sub) × M => d.val (X z.1.2.1 z.2)) ((0, p), y) :=
        (d.val.continuousAt (hXd p.1 p.2 y hy)).tendsto.comp hcontX.tendsto
      exact (hc1.sub hc2).norm.eventually (gt_mem_nhds (by simp [hHs0, show (0 : ℝ) < η_b / 2 by positivity]))
    exact h1.and (h2.and (h3.and h4))
  obtain ⟨r_b, hr_b⟩ := clip hev_b
  -- Step 3: Define chart-local blended map `Z₀`
  let Y' : Time × P → M → N := Y ∘ r_b.re
  let H' : Time × P → M → N := Hs ∘ r_b.re
  let blendVal (a : Time × P) (y : M) : R q :=
    d.val (Y' a y) + (ψ_map a.2 * χ y) • (d.val (H' a y) - d.val (Y' a y))
  let Z₀ : Time × P → M → N := fun a y =>
    if a.2 ∈ E_P ∧ y ∈ F_M then d.val.symm (blendVal a y) else Y' a y
  have hblend_targ : ∀ a : Time × P, a.2 ∈ E_P → ∀ y ∈ F_M, blendVal a y ∈ d.val.target := by
    intro a hp y hy
    have hb := hr_b a.1 ⟨a.2, hp⟩ y hy
    have hlam0 : 0 ≤ ψ_map a.2 * χ y := mul_nonneg (hψ_Icc a.2).1 (hχ_Icc y).1
    have hlam1 : ψ_map a.2 * χ y ≤ 1 := by
      nlinarith [(hψ_Icc a.2).1, (hψ_Icc a.2).2, (hχ_Icc y).1, (hχ_Icc y).2]
    apply hth_b
    rw [mem_thickening_iff]
    refine ⟨d.val (X a.2 y), ⟨(⟨a.2, hp⟩, y), ⟨trivial, hy⟩, rfl⟩, ?_⟩
    rw [dist_eq_norm_sub]
    have hconv : blendVal a y - d.val (X a.2 y) =
        (1 - ψ_map a.2 * χ y) • (d.val (Y' a y) - d.val (X a.2 y)) +
        (ψ_map a.2 * χ y) • (d.val (H' a y) - d.val (X a.2 y)) := by
      unfold blendVal; module
    rw [hconv]
    calc
      ‖(1 - ψ_map a.2 * χ y) • (d.val (Y' a y) - d.val (X a.2 y)) +
          (ψ_map a.2 * χ y) • (d.val (H' a y) - d.val (X a.2 y))‖
        ≤ ‖(1 - ψ_map a.2 * χ y) • (d.val (Y' a y) - d.val (X a.2 y))‖ +
          ‖(ψ_map a.2 * χ y) • (d.val (H' a y) - d.val (X a.2 y))‖ := norm_add_le _ _
      _ = (1 - ψ_map a.2 * χ y) * ‖d.val (Y' a y) - d.val (X a.2 y)‖ +
          (ψ_map a.2 * χ y) * ‖d.val (H' a y) - d.val (X a.2 y)‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hlam0]
      _ ≤ (1 - ψ_map a.2 * χ y) * (η_b / 2) + (ψ_map a.2 * χ y) * (η_b / 2) := by
        gcongr
        · exact hb.2.2.1.le
        · exact hb.2.2.2.le
      _ < η_b := by linarith
  have hZ₀_out : ∀ a y, (a.2, y) ∉ E'_P ×ˢ F''_M → Z₀ a y = Y' a y := by
    intro a y hnot
    unfold Z₀
    split
    · rename_i hEF
      have hmul0 : ψ_map a.2 * χ y = 0 := by
        by_cases hp' : a.2 ∈ E'_P
        · have hy' : y ∉ F''_M := fun hy => hnot ⟨hp', hy⟩
          simp [hχ_zero y hy']
        · have hp'' : a.2 ∉ interior E'_P := fun h => hp' (interior_subset h)
          simp [hψ_0 hp'']
      have hYd : Y' a y ∈ d.val.source := (hr_b a.1 ⟨a.2, hEF.1⟩ y hEF.2).1
      simp [blendVal, hmul0, d.val.left_inv hYd]
    · rfl
  have hZ₀_agree : ∀ a y, (a.2, y) ∈ W ∪ (O_P ×ˢ O_M) → Z₀ a y = H' a y := by
    intro a y hWO
    rcases hWO with hWmem | hOmem
    · have hYH : Y' a y = H' a y := hYhold (r_b.re a) y hWmem
      unfold Z₀
      split
      · rename_i hEF
        have hHd : H' a y ∈ d.val.source := (hr_b a.1 ⟨a.2, hEF.1⟩ y hEF.2).2.1
        simp [blendVal, hYH, d.val.left_inv hHd]
      · exact hYH
    · have hpE : a.2 ∈ E_P := interior_subset (hE'E (interior_subset (hK'E' (interior_subset hOmem.1))))
      have hyF : y ∈ F_M := by
        have hχ1 : χ y = 1 := interior_subset hOmem.2.2
        by_contra hnotF
        have hnotF'' : y ∉ F''_M := fun h =>
          hnotF (interior_subset (hF'F (interior_subset (hF''F' h))))
        have := hχ_zero y hnotF''
        linarith
      have hψ1 : ψ_map a.2 = 1 := hψ_1 (interior_subset hOmem.1)
      have hχ1 : χ y = 1 := interior_subset hOmem.2.2
      have hHd : H' a y ∈ d.val.source := (hr_b a.1 ⟨a.2, hpE⟩ y hyF).2.1
      simp [Z₀, hpE, hyF, blendVal, hψ1, hχ1, d.val.left_inv hHd]
  have hZ₀_maps : CurvedMaps n q Set.univ Z₀ := by
    have hY'm : CurvedMaps n q Set.univ Y' := hY.reparam r_b.continuous
    have hH'm : CurvedMaps n q V H' := hHs.reparam r_b.continuous
    have hEF_closed : IsClosed (E'_P ×ˢ F''_M) := hE'P.isClosed.prod hF''M.isClosed
    refine ⟨?_, ?_⟩
    · rw [univ_prod_univ, continuousOn_univ, continuous_iff_continuousAt]
      rintro ⟨a, y₀⟩
      by_cases hmem : (a.2, y₀) ∈ E'_P ×ˢ F''_M
      · have hpE : a.2 ∈ interior E_P := hE'E hmem.1
        have hyF : y₀ ∈ interior F_M := hF'F (interior_subset (hF''F' hmem.2))
        have hopen_EF : IsOpen ((univ ×ˢ interior E_P : Set (Time × P)) ×ˢ interior F_M) :=
          (isOpen_univ.prod isOpen_interior).prod isOpen_interior
        have hev : (fun z : (Time × P) × M => Z₀ z.1 z.2) =ᶠ[𝓝 (a, y₀)]
            fun z => d.val.symm (blendVal z.1 z.2) := by
          filter_upwards [hopen_EF.eventually_mem ⟨⟨trivial, hpE⟩, hyF⟩] with z hz
          simp [Z₀, interior_subset hz.1.2, interior_subset hz.2]
        have hb := hr_b a.1 ⟨a.2, interior_subset hpE⟩ y₀ (interior_subset hyF)
        have hcY : ContinuousAt (fun z : (Time × P) × M => d.val (Y' z.1 z.2)) (a, y₀) :=
          (d.val.continuousAt hb.1).tendsto.comp (hY'm.cont_uncurry.continuousAt (x := (a, y₀))).tendsto
        have hcH : ContinuousAt (fun z : (Time × P) × M => d.val (H' z.1 z.2)) (a, y₀) :=
          (d.val.continuousAt hb.2.1).tendsto.comp
            (hH'm.cont_open (p := a) hV (hFV (interior_subset hyF))).tendsto
        have hcψ : ContinuousAt (fun z : (Time × P) × M => ψ_map z.1.2) (a, y₀) :=
          ψ_map.continuous.continuousAt.comp (continuous_snd.comp continuous_fst).continuousAt
        have hcχ : ContinuousAt (fun z : (Time × P) × M => χ z.2) (a, y₀) :=
          χ.contMDiff.continuous.continuousAt.comp continuousAt_snd
        have hcbl : ContinuousAt (fun z : (Time × P) × M => blendVal z.1 z.2) (a, y₀) :=
          hcY.add ((hcψ.mul hcχ).smul (hcH.sub hcY))
        have hcsymm : ContinuousAt (fun z : (Time × P) × M => d.val.symm (blendVal z.1 z.2)) (a, y₀) :=
          (d.val.symm.continuousAt
            (hblend_targ a (interior_subset hpE) y₀ (interior_subset hyF))).tendsto.comp hcbl.tendsto
        exact hcsymm.congr hev.symm
      · have hopen_out : IsOpen {z : (Time × P) × M | (z.1.2, z.2) ∉ E'_P ×ˢ F''_M} :=
          hEF_closed.isOpen_compl.preimage
            ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
        have hev : (fun z : (Time × P) × M => Z₀ z.1 z.2) =ᶠ[𝓝 (a, y₀)]
            fun z => Y' z.1 z.2 := by
          filter_upwards [hopen_out.eventually_mem hmem] with z hz
          exact hZ₀_out z.1 z.2 hz
        exact hY'm.cont_uncurry.continuousAt.congr hev.symm
    · intro a' e' a x₀ hx₀ _ he₀
      let y₀ := a'.val.symm x₀
      by_cases hmem : (a.2, y₀) ∈ E'_P ×ˢ F''_M
      · have hpE : a.2 ∈ interior E_P := hE'E hmem.1
        have hyF : y₀ ∈ interior F_M := hF'F (interior_subset (hF''F' hmem.2))
        have hb := hr_b a.1 ⟨a.2, interior_subset hpE⟩ y₀ (interior_subset hyF)
        have hY_fam : Family (fun b => Curved.inCharts (Y' b) a' d) a x₀ :=
          hY'm.2 a' d a x₀ hx₀ trivial hb.1
        have hH_fam : Family (fun b => Curved.inCharts (H' b) a' d) a x₀ :=
          hH'm.2 a' d a x₀ hx₀ (hFV (interior_subset hyF)) hb.2.1
        have hχ_reg : Reg (fun x => χ (a'.val.symm x)) x₀ :=
          (a'.val.open_target.eventually_mem hx₀).mono fun z hz =>
            scalar_of_smooth χ.contMDiff a' ⟨z, hz⟩
        have hψ_at : ContinuousAt (fun b : Time × P => ψ_map b.2) a :=
          ψ_map.continuous.continuousAt.comp continuousAt_snd
        have hbl_fam : Family (fun b x => Curved.inCharts (Y' b) a' d x +
            ψ_map b.2 • (χ (a'.val.symm x) • (Curved.inCharts (H' b) a' d x -
              Curved.inCharts (Y' b) a' d x))) a x₀ :=
          hY_fam.add (family_smul_param hψ_at
            ((Family.const hχ_reg).bilin (hH_fam.sub hY_fam) (ContinuousLinearMap.lsmul ℝ ℝ)))
        have hde_ov : blendVal a y₀ ∈ overlap d e' := by
          refine ⟨hblend_targ a (interior_subset hpE) y₀ (interior_subset hyF), ?_⟩
          have hz0 : Z₀ a y₀ = d.val.symm (blendVal a y₀) := by
            simp [Z₀, interior_subset hpE, interior_subset hyF]
          change d.val.symm (blendVal a y₀) ∈ e'.val.source
          rw [← hz0]; exact he₀
        have hde_reg : Reg (changeCoord d e')
            (Curved.inCharts (Y' a) a' d x₀ +
              ψ_map a.2 • (χ (a'.val.symm x₀) • (Curved.inCharts (H' a) a' d x₀ -
                Curved.inCharts (Y' a) a' d x₀))) := by
          have heq : Curved.inCharts (Y' a) a' d x₀ +
              ψ_map a.2 • (χ (a'.val.symm x₀) • (Curved.inCharts (H' a) a' d x₀ -
                Curved.inCharts (Y' a) a' d x₀)) = blendVal a y₀ := by
            simp [blendVal, Curved.inCharts, y₀, mul_smul]
          rw [heq]
          exact ((overlap_open d e').eventually_mem hde_ov).mono fun _ hz => change_smooth hz
        have hcomp := family_comp_smooth hbl_fam hde_reg
        refine family_congr_nhds hcomp ?_
        have hopen_EF : IsOpen {z : (Time × P) × R n |
            z.1.2 ∈ interior E_P ∧ z.2 ∈ a'.val.target ∧ a'.val.symm z.2 ∈ interior F_M} := by
          have h1 : IsOpen ((univ ×ˢ interior E_P : Set (Time × P)) ×ˢ
              (a'.val.target ∩ a'.val.symm ⁻¹' interior F_M)) :=
            (isOpen_univ.prod isOpen_interior).prod (a'.val.symm.isOpen_inter_preimage isOpen_interior)
          convert h1 using 1; ext z; simp
        filter_upwards [eventually_eventually_nhds.mpr
          (hopen_EF.eventually_mem ⟨hpE, hx₀, hyF⟩)] with z hz
        have hv := (continuousAt_const (y := z.1) |>.prodMk_nhds (continuousAt_id (x := z.2)))
        filter_upwards [hv.eventually hz] with w hw
        dsimp only [id_eq] at hw
        change e'.val (d.val.symm (Curved.inCharts (Y' z.1) a' d w +
            ψ_map z.1.2 • (χ (a'.val.symm w) • (Curved.inCharts (H' z.1) a' d w -
              Curved.inCharts (Y' z.1) a' d w)))) = e'.val (Z₀ z.1 (a'.val.symm w))
        simp [Z₀, interior_subset hw.1, interior_subset hw.2.2, blendVal, Curved.inCharts, mul_smul]
      · have hopen_out : IsOpen {z : (Time × P) × R n |
            z.2 ∈ a'.val.target ∧ (z.1.2, a'.val.symm z.2) ∉ E'_P ×ˢ F''_M} := by
          have h1 : IsOpen {z : (Time × P) × R n | z.2 ∈ a'.val.target} :=
            a'.val.open_target.preimage continuous_snd
          have h2 : ContinuousOn (fun z : (Time × P) × R n => (z.1.2, a'.val.symm z.2))
              {z | z.2 ∈ a'.val.target} :=
            (continuous_snd.comp continuous_fst).continuousOn.prodMk
              (a'.val.symm.continuousOn.comp continuous_snd.continuousOn fun _ hz => hz)
          exact h2.isOpen_inter_preimage h1 hEF_closed.isOpen_compl
        have heY : Y' a y₀ ∈ e'.val.source := by
          have := hZ₀_out a y₀ hmem
          rwa [← this]
        refine family_congr_nhds (hY'm.2 a' e' a x₀ hx₀ trivial heY) ?_
        filter_upwards [eventually_eventually_nhds.mpr (hopen_out.eventually_mem ⟨hx₀, hmem⟩)] with z hz
        have hv := (continuousAt_const (y := z.1) |>.prodMk_nhds (continuousAt_id (x := z.2)))
        filter_upwards [hv.eventually hz] with w hw
        exact congrArg e'.val (hZ₀_out z.1 (a'.val.symm w) hw.2).symm
  have hZ₀_0 : ∀ p, Z₀ (0, p) = X p := by
    intro p
    funext y
    unfold Z₀
    split
    · rename_i hEF
      have hY0' : Y' (0, p) y = X p y := by simp [Y', r_b.start, hY0]
      have hH0' : H' (0, p) y = X p y := by simp [H', Hs, r_b.start, s.start, hH0 p (hFV hEF.2)]
      simp [blendVal, hY0', hH0', d.val.left_inv (hXd p hEF.1 y hEF.2)]
    · simp [Y', r_b.start, hY0]
  have hZ₀_stat : ∀ p, (∀ t, EqOn (H (t, p)) (X p) V) → ∀ t, Z₀ (t, p) = X p := by
    intro p hHp t
    have hYt : Y' (t, p) = X p := hYstat p hHp (r_b.time t)
    funext y
    unfold Z₀
    split
    · rename_i hEF
      have hHt : H' (t, p) y = X p y := hHp (s.time (r_b.time t)) (hFV hEF.2)
      simp [blendVal, hYt, hHt, d.val.left_inv (hXd p hEF.1 y hEF.2)]
    · simp [hYt]
  -- Initial exactness open set `U₀ = (W ∪ (O_P × O_M)) ∪ (E'_P × F''_M)ᶜ`
  let U₀ : Set (P × M) := (W ∪ (O_P ×ˢ O_M)) ∪ (E'_P ×ˢ F''_M)ᶜ
  have hU₀_open : IsOpen U₀ :=
    (hW.union (hOP_open.prod hOM_open)).union (hE'P.isClosed.prod hF''M.isClosed).isOpen_compl
  have hZ₀_ex : ∀ a y, (a.2, y) ∈ U₀ →
      ∀ c' : Chart n M, ∀ x ∈ c'.val.target, c'.val.symm x = y →
        pullback h (Z₀ a) c' x = g c' x := by
    intro a y hy c' x hx hcx
    rcases hy with hyWO | hyOut
    · have hopen_y : IsOpen {z : M | (a.2, z) ∈ W ∪ (O_P ×ˢ O_M)} :=
        (hW.union (hOP_open.prod hOM_open)).preimage (continuous_const.prodMk continuous_id)
      have hgerm : Z₀ a =ᶠ[𝓝 y] H' a := by
        filter_upwards [hopen_y.eventually_mem hyWO] with z hz
        exact hZ₀_agree a z hz
      have hyV : y ∈ V := by
        rcases hyWO with h1 | h2
        · exact (hWV h1).2
        · exact h2.2.1
      subst hcx
      let e : Chart q N := ⟨chartAt (R q) (Z₀ a (c'.val.symm x)), chart_mem_atlas _ _⟩
      let eH : Chart q N := ⟨chartAt (R q) (H' a (c'.val.symm x)), chart_mem_atlas _ _⟩
      have he_eq : e = eH := Subtype.ext
        (show chartAt (R q) (Z₀ a (c'.val.symm x)) = chartAt (R q) (H' a (c'.val.symm x)) by
          rw [hZ₀_agree a _ hyWO])
      have hpb_Z : pullback h (Z₀ a) c' x = Curved.induced (h e) (Curved.inCharts (Z₀ a) c' e) x := rfl
      have hpb_H : pullback h (H' a) c' x = Curved.induced (h e) (Curved.inCharts (H' a) c' e) x := by
        change Curved.induced (h eH) (Curved.inCharts (H' a) c' eH) x = _
        rw [he_eq]
      have htend : Tendsto c'.val.symm (𝓝 x) (𝓝 (c'.val.symm x)) :=
        (c'.val.symm.continuousAt hx).tendsto
      have hic : Curved.inCharts (Z₀ a) c' e =ᶠ[𝓝 x] Curved.inCharts (H' a) c' e :=
        (hgerm.comp_tendsto htend).mono fun _ hw => congrArg e.val hw
      have hind_eq : Curved.induced (h e) (Curved.inCharts (Z₀ a) c' e) x =
          Curved.induced (h e) (Curved.inCharts (H' a) c' e) x := by
        have hval := hic.eq_of_nhds
        funext a1 b1
        simp only [Curved.induced, hval, hic.fderiv_eq]
      rw [hpb_Z, hind_eq, ← hpb_H]
      exact hHsol _ c' x hx hyV
    · have hopen_y : IsOpen {z : M | (a.2, z) ∉ E'_P ×ˢ F''_M} :=
        (hE'P.isClosed.prod hF''M.isClosed).isOpen_compl.preimage (continuous_const.prodMk continuous_id)
      have hgerm : Z₀ a =ᶠ[𝓝 y] Y' a := by
        filter_upwards [hopen_y.eventually_mem hyOut] with z hz
        exact hZ₀_out a z hz
      rw [← hcx] at hgerm
      rw [pullback_congr_germ hh (hZ₀_maps.smooth a) (hY.smooth (r_b.re a)) hx hgerm]
      exact hYsol (r_b.re a) c' x hx trivial
  -- Step 4: Cover the compact defect `E_def = (E'_P × F''_M) \ (W ∪ (O_P × O_M))` by finitely many repair boxes
  let E_def : Set (P × M) := (E'_P ×ˢ F''_M) \ (W ∪ (O_P ×ˢ O_M))
  have hEdef_comp : IsCompact E_def :=
    (hE'P.prod hF''M).diff (hW.union (hOP_open.prod hOM_open))
  let SafeOpen : Set (P × M) := (interior E_P ×ˢ interior F_M) \ (A ∪ (K_P ×ˢ K_M))
  have hSafe_open : IsOpen SafeOpen :=
    (isOpen_interior.prod isOpen_interior).sdiff (hA.union (hKP.prod hKM)).isClosed
  have hEdef_sub : E_def ⊆ SafeOpen := by
    rintro ⟨p, y⟩ ⟨⟨hp', hy''⟩, hnotWO⟩
    refine ⟨⟨hE'E hp', hF'F (interior_subset (hF''F' hy''))⟩, ?_⟩
    rintro (hAmem | hBmem)
    · exact hnotWO (Or.inl (hAW hAmem))
    · exact hnotWO (Or.inr ⟨hKOP hBmem.1, hKOM hBmem.2⟩)
  -- For each `(p₀, y₀) ∈ E_def`, build a nested repair box inside `SafeOpen`
  let BoxData := {b : (Set P × Set P) × (Set M × Set M × Set M) //
    IsCompact b.1.1 ∧ IsCompact b.1.2 ∧ b.1.1 ⊆ interior b.1.2 ∧ b.1.2 ⊆ interior E_P ∧
    IsCompact b.2.1 ∧ IsCompact b.2.2.1 ∧ IsCompact b.2.2.2 ∧
    b.2.1 ⊆ interior b.2.2.1 ∧ b.2.2.1 ⊆ interior b.2.2.2 ∧ b.2.2.2 ⊆ interior F_M ∧
    Disjoint (b.1.2 ×ˢ b.2.2.2) (A ∪ (K_P ×ˢ K_M))}
  have hbox_at (z : P × M) (hz : z ∈ E_def) :
      ∃ b : BoxData, z ∈ interior b.1.1.1 ×ˢ interior b.1.2.1 := by
    have hzS : z ∈ SafeOpen := hEdef_sub hz
    obtain ⟨U_p, U_y, hUp, hUy, hzp, hzy, hUsub⟩ := isOpen_prod_iff.mp hSafe_open z.1 z.2 hzS
    have hUpE : U_p ⊆ interior E_P := fun p hp =>
      (hUsub (show (p, z.2) ∈ U_p ×ˢ U_y from ⟨hp, hzy⟩)).1.1
    have hUyF : U_y ⊆ interior F_M := fun y hy =>
      (hUsub (show (z.1, y) ∈ U_p ×ˢ U_y from ⟨hzp, hy⟩)).1.2
    obtain ⟨Q_p, hQp, hzQp, hQpU⟩ := exists_compact_subset hUp hzp
    obtain ⟨Q'_p, hQ'p, hQpQ'p, hQ'pU⟩ := exists_compact_between hQp hUp hQpU
    obtain ⟨K_y, hKy, hzKy, hKyU⟩ := exists_compact_subset hUy hzy
    obtain ⟨K'_y, hK'y, hKyK'y, hK'yU⟩ := exists_compact_between hKy hUy hKyU
    obtain ⟨L_y, hLy, hK'yLy, hLyU⟩ := exists_compact_between hK'y hUy hK'yU
    have hdisj : Disjoint (Q'_p ×ˢ L_y) (A ∪ (K_P ×ˢ K_M)) := by
      rw [Set.disjoint_left]
      rintro w ⟨hw1, hw2⟩ hwAB
      exact (hUsub ⟨hQ'pU hw1, hLyU hw2⟩).2 hwAB
    exact ⟨⟨((Q_p, Q'_p), (K_y, K'_y, L_y)),
      hQp, hQ'p, hQpQ'p, hQ'pU.trans hUpE,
      hKy, hK'y, hLy, hKyK'y, hK'yLy, hLyU.trans hUyF, hdisj⟩, ⟨hzQp, hzKy⟩⟩
  have hcov : E_def ⊆ ⋃ (b : BoxData), interior b.1.1.1 ×ˢ interior b.1.2.1 := by
    intro z hz
    obtain ⟨b, hb⟩ := hbox_at z hz
    exact mem_iUnion.mpr ⟨b, hb⟩
  obtain ⟨finB, hfinB⟩ := hEdef_comp.elim_finite_subcover
    (fun b : BoxData => interior b.1.1.1 ×ˢ interior b.1.2.1)
    (fun _ => isOpen_interior.prod isOpen_interior) hcov
  -- Step 5: Induct over `finB.toList`, repairing one box at a time
  let listB : List BoxData := finB.toList
  have hlist_cov : E_def ⊆ ⋃ b ∈ listB, interior b.1.1.1 ×ˢ interior b.1.2.1 := by
    intro z hz
    obtain ⟨b, hb, hzb⟩ := mem_iUnion₂.mp (hfinB hz)
    exact mem_iUnion₂.mpr ⟨b, Finset.mem_toList.mpr hb, hzb⟩
  have hind : ∀ (L : List BoxData),
      ∃ (rL : Clip) (ZL : Time × P → M → N),
        CurvedMaps n q Set.univ ZL ∧
        (∀ p, ZL (0, p) = X p) ∧
        (∀ a y, (a.2, y) ∉ ⋃ b ∈ L, b.1.1.2 ×ˢ b.1.2.2.2 → ZL a y = Z₀ (rL.re a) y) ∧
        (∀ p, (∀ t, EqOn (H (t, p)) (X p) V) → ∀ t, ZL (t, p) = X p) ∧
        (∀ a y, (a.2, y) ∈ U₀ ∪ ⋃ b ∈ L, interior b.1.1.1 ×ˢ interior b.1.2.1 →
          ∀ c' : Chart n M, ∀ x ∈ c'.val.target, c'.val.symm x = y →
            pullback h (ZL a) c' x = g c' x) := by
    intro L
    induction L with
    | nil =>
      refine ⟨⟨id, continuous_id, Eventually.of_forall fun _ => rfl⟩, Z₀, hZ₀_maps, hZ₀_0,
        fun _ _ _ => rfl, hZ₀_stat, fun a y hy => ?_⟩
      simpa using hZ₀_ex a y (by simpa using hy)
    | cons b bs ih =>
      obtain ⟨r_bs, Z_bs, hZbs_m, hZbs_0, hZbs_out, hZbs_stat, hZbs_ex⟩ := ih
      let U_bs : Set (P × M) := U₀ ∪ ⋃ b' ∈ bs, interior b'.1.1.1 ×ˢ interior b'.1.2.1
      have hUbs_open : IsOpen U_bs := hU₀_open.union
        (isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_interior.prod isOpen_interior)
      have hbp := b.2
      have hLyF : b.1.2.2.2 ⊆ F_M := hbp.2.2.2.2.2.2.2.2.2.1.trans interior_subset
      obtain ⟨r_step, Z_next, hZn_m, hZn_0, hZn_out, hZn_stat, hZn_ex⟩ :=
        curved_single_box_repair hh S hg hEP hbp.1 hbp.2.1 hbp.2.2.1 hbp.2.2.2.1
          hbp.2.2.2.2.1 hbp.2.2.2.2.2.1 hbp.2.2.2.2.2.2.1 hbp.2.2.2.2.2.2.2.1
          hbp.2.2.2.2.2.2.2.2.1 (hLyF.trans hFc)
          (fun p hp y hy => hXd p hp y (hLyF hy))
          (fun p hp y hy => hXfit p hp y (hLyF hy))
          hXsol hZbs_m hZbs_0 hUbs_open hZbs_ex
      refine ⟨r_bs.thenDo r_step, Z_next, hZn_m, hZn_0, ?_, ?_, ?_⟩
      · intro a y hnot
        have hnot_b : (a.2, y) ∉ b.1.1.2 ×ˢ b.1.2.2.2 := fun h =>
          hnot (mem_iUnion₂.mpr ⟨b, List.mem_cons_self .., h⟩)
        have hnot_bs : (a.2, y) ∉ ⋃ b' ∈ bs, b'.1.1.2 ×ˢ b'.1.2.2.2 := fun h => by
          obtain ⟨b', hb', hmem⟩ := mem_iUnion₂.mp h
          exact hnot (mem_iUnion₂.mpr ⟨b', List.mem_cons_of_mem _ hb', hmem⟩)
        exact (hZn_out a y hnot_b).trans (hZbs_out (r_step.re a) y hnot_bs)
      · intro p hHp t
        exact hZn_stat (t, p) (hZbs_stat p hHp (r_step.time t))
      · intro a y hy c' x hx hcx
        apply hZn_ex a y _ c' x hx hcx
        rcases hy with hyU₀ | hyU
        · exact Or.inl (Or.inl hyU₀)
        · obtain ⟨b', hb', hzb'⟩ := mem_iUnion₂.mp hyU
          rcases List.mem_cons.mp hb' with rfl | hb's
          · exact Or.inr hzb'
          · exact Or.inl (Or.inr (mem_iUnion₂.mpr ⟨b', hb's, hzb'⟩))
  obtain ⟨rL, ZL, hZL_m, hZL_0, hZL_out, hZL_stat, hZL_ex⟩ := hind listB
  -- Step 6: Package `CurvedCarried h V g X H (A ∪ (K_P ×ˢ K_M))`
  let BadBox : Set (P × M) := ⋃ b ∈ listB, b.1.1.2 ×ˢ b.1.2.2.2
  have hBad_closed : IsClosed BadBox :=
    isClosed_biUnion_finset (s := finB) (f := fun b => b.1.1.2 ×ˢ b.1.2.2.2)
      (fun b _ => b.2.2.1.isClosed.prod b.2.2.2.2.2.2.2.1.isClosed)
    |> fun h => by
      convert h using 1
      ext z; simp [BadBox, listB]
  let W_new : Set (P × M) := (W ∪ (O_P ×ˢ O_M)) \ BadBox
  let D_new : Set M := D_M ∪ F''_M ∪ ⋃ b ∈ finB, b.1.2.2.2
  have hDnew_comp : IsCompact D_new :=
    (hDM.union hF''M).union (finB.isCompact_biUnion fun b _ => b.2.2.2.2.2.2.2.1)
  have hDnew_V : D_new ⊆ V :=
    union_subset (union_subset hDMV
      (((hF''F'.trans interior_subset).trans (hF'F.trans interior_subset)).trans hFV))
      (iUnion₂_subset fun b _ => (b.2.2.2.2.2.2.2.2.2.2.1.trans interior_subset).trans hFV)
  refine ⟨ZL, W_new, D_new, (s.thenDo r_b).thenDo rL,
    (hW.union (hOP_open.prod hOM_open)).sdiff hBad_closed, ?_, ?_, hDnew_comp, hDnew_V,
    hZL_m, ?_, hZL_0, ?_, ?_, hZL_stat⟩
  · rintro z hz
    refine ⟨?_, ?_⟩
    · rcases hz with hAz | hBz
      · exact Or.inl (hAW hAz)
      · exact Or.inr ⟨hKOP hBz.1, hKOM hBz.2⟩
    · intro hbad
      obtain ⟨b, _, hzb⟩ := mem_iUnion₂.mp hbad
      exact Set.disjoint_left.mp b.2.2.2.2.2.2.2.2.2.2.2 hzb hz
  · rintro z ⟨hzWO, _⟩
    rcases hzWO with h1 | h2
    · exact hWV h1
    · exact ⟨trivial, h2.2.1⟩
  · intro a c' x hx _
    have hcov_all : (a.2, c'.val.symm x) ∈
        U₀ ∪ ⋃ b ∈ listB, interior b.1.1.1 ×ˢ interior b.1.2.1 := by
      by_cases h1 : (a.2, c'.val.symm x) ∈ U₀
      · exact Or.inl h1
      · refine Or.inr (hlist_cov ⟨?_, fun hWO => h1 (Or.inl hWO)⟩)
        by_contra hnotEF
        exact h1 (Or.inr hnotEF)
    exact hZL_ex a (c'.val.symm x) hcov_all c' x hx rfl
  · intro a y hy
    have hyDM : y ∉ D_M := fun h => hy (Or.inl (Or.inl h))
    have hyF'' : y ∉ F''_M := fun h => hy (Or.inl (Or.inr h))
    have hyBad : (a.2, y) ∉ BadBox := fun h => by
      obtain ⟨b, hb, hzb⟩ := mem_iUnion₂.mp h
      exact hy (Or.inr (mem_iUnion₂.mpr ⟨b, Finset.mem_toList.mp hb, hzb.2⟩))
    exact (hZL_out a y hyBad).trans
      ((hZ₀_out (rL.re a) y (fun h => hyF'' h.2)).trans (hYout (r_b.re (rL.re a)) hyDM))
  · intro a y hy
    exact (hZL_out a y hy.2).trans (hZ₀_agree (rL.re a) y hy.1)

/-- Finite product-box induction establishing `CurvedCarried h V g X H (Set.univ ×ˢ K)`. -/
theorem curved_carried_all
    [CompactSpace P] [T2Space P]
    [T2Space M] [SecondCountableTopology M] [IsManifold 𝓘(ℝ, R n) ∞ M]
    [T2Space N] [IsManifold 𝓘(ℝ, R q) ∞ N]
    {C : Cover n M} {D : Cover q N}
    {h : Tensors q N} (hh : SmoothTensor h)
    (S : ∀ (_ : Chart n M) (d : Chart q N), CurvedMachine n (h d) k)
    {V K : Set M} (hV : IsOpen V) (hK : IsCompact K) (hKV : K ⊆ V)
    {g : Tensors n M} (hg : SmoothTensor g)
    {X : P → M → N} {H : Time × P → M → N}
    (hX : CurvedMaps n q Set.univ X)
    (hXloc : ∀ p, X p ∈ LocalClass C D k (fun c d => (S c d).domain))
    (hXsol : ∀ p, CurvedSolves h Set.univ g (X p))
    (hH : CurvedMaps n q V H)
    (hHsol : ∀ a, CurvedSolves h V g (H a))
    (hH0 : ∀ p, EqOn (H (0, p)) (X p) V) :
    CurvedCarried h V g X H (Set.univ ×ˢ K) := by
  classical
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (R n) M
  let CoverBox := {b : (ℕ × ℕ) × (Set P × Set P × Set P) × (Set M × Set M × Set M) //
    IsCompact b.2.1.1 ∧ IsCompact b.2.1.2.1 ∧ IsCompact b.2.1.2.2 ∧
    b.2.1.1 ⊆ interior b.2.1.2.1 ∧ b.2.1.2.1 ⊆ interior b.2.1.2.2 ∧
    IsCompact b.2.2.1 ∧ IsCompact b.2.2.2.1 ∧ IsCompact b.2.2.2.2 ∧
    b.2.2.1 ⊆ interior b.2.2.2.1 ∧ b.2.2.2.1 ⊆ interior b.2.2.2.2 ∧
    b.2.2.2.2 ⊆ V ∧ b.2.2.2.2 ⊆ C.K b.1.1 ∧
    ∀ p ∈ b.2.1.2.2, ∀ y ∈ b.2.2.2.2, X p y ∈ D.K b.1.2}
  have hbox_pt (z : P × M) (hz : z ∈ Set.univ ×ˢ K) :
      ∃ b : CoverBox, z ∈ interior b.1.2.1.1 ×ˢ interior b.1.2.2.1 := by
    obtain ⟨i, hi⟩ := C.covers z.2
    obtain ⟨j, hj⟩ := D.covers (X z.1 z.2)
    let U_open : Set (P × M) := (Set.univ ×ˢ (V ∩ interior (C.K i))) ∩
      (fun w : P × M => X w.1 w.2) ⁻¹' interior (D.K j)
    have hUopen : IsOpen U_open :=
      (isOpen_univ.prod (hV.inter isOpen_interior)).inter
        (hX.cont_uncurry.isOpen_preimage _ isOpen_interior)
    have hzU : z ∈ U_open := ⟨⟨trivial, hKV hz.2, hi⟩, hj⟩
    obtain ⟨U_p, U_y, hUp, hUy, hzp, hzy, hUsub⟩ := isOpen_prod_iff.mp hUopen z.1 z.2 hzU
    obtain ⟨K_p, hKp, hzKp, hKpU⟩ := exists_compact_subset hUp hzp
    obtain ⟨E'_p, hE'p, hKpE'p, hE'pU⟩ := exists_compact_between hKp hUp hKpU
    obtain ⟨E_p, hEp, hE'pEp, hEpU⟩ := exists_compact_between hE'p hUp hE'pU
    obtain ⟨K_y, hKy, hzKy, hKyU⟩ := exists_compact_subset hUy hzy
    obtain ⟨F'_y, hF'y, hKyF'y, hF'yU⟩ := exists_compact_between hKy hUy hKyU
    obtain ⟨F_y, hFy, hF'yFy, hFyU⟩ := exists_compact_between hF'y hUy hF'yU
    have hVsub : F_y ⊆ V := fun y hy =>
      (hUsub (show (z.1, y) ∈ U_p ×ˢ U_y from ⟨hzp, hFyU hy⟩)).1.2.1
    have hCsub : F_y ⊆ C.K i := fun y hy =>
      interior_subset (hUsub (show (z.1, y) ∈ U_p ×ˢ U_y from ⟨hzp, hFyU hy⟩)).1.2.2
    have hDsub : ∀ p ∈ E_p, ∀ y ∈ F_y, X p y ∈ D.K j :=
      fun p hp y hy => interior_subset (hUsub (show (p, y) ∈ U_p ×ˢ U_y from ⟨hEpU hp, hFyU hy⟩)).2
    exact ⟨⟨((i, j), (K_p, E'_p, E_p), (K_y, F'_y, F_y)),
      hKp, hE'p, hEp, hKpE'p, hE'pEp,
      hKy, hF'y, hFy, hKyF'y, hF'yFy,
      hVsub, hCsub, hDsub⟩, ⟨hzKp, hzKy⟩⟩
  have hcov : Set.univ ×ˢ K ⊆ ⋃ b : CoverBox, interior b.1.2.1.1 ×ˢ interior b.1.2.2.1 := by
    intro z hz
    obtain ⟨b, hb⟩ := hbox_pt z hz
    exact mem_iUnion.mpr ⟨b, hb⟩
  obtain ⟨finB, hfinB⟩ := (isCompact_univ.prod hK).elim_finite_subcover
    (fun b : CoverBox => interior b.1.2.1.1 ×ˢ interior b.1.2.2.1)
    (fun _ => isOpen_interior.prod isOpen_interior) hcov
  have hbase : CurvedCarried h V g X H ∅ := by
    refine ⟨X ∘ Prod.snd, ∅, ∅, ⟨id, continuous_id, Eventually.of_forall fun _ => rfl⟩,
      isOpen_empty, Subset.rfl, empty_subset _, isCompact_empty, empty_subset _,
      hX.reparam continuous_snd, fun a => hXsol a.2, fun _ => rfl,
      fun _ _ _ => rfl, fun _ _ h => h.elim, fun _ _ _ => rfl⟩
  have hind : ∀ (L : List CoverBox),
      IsCompact (⋃ b ∈ L, b.1.2.1.1 ×ˢ b.1.2.2.1) ∧
      CurvedCarried h V g X H (⋃ b ∈ L, b.1.2.1.1 ×ˢ b.1.2.2.1) := by
    intro L
    induction L with
    | nil => exact ⟨by simp, by simpa using hbase⟩
    | cons b bs ih =>
      have hbp := b.2
      have hstep := curved_box_step hh hV hg hX hXsol hH hHsol hH0 ih.1 ih.2
        (S (C.chart b.1.1.1) (D.chart b.1.1.2))
        hbp.1 hbp.2.1 hbp.2.2.1 hbp.2.2.2.1 hbp.2.2.2.2.1
        hbp.2.2.2.2.2.1 hbp.2.2.2.2.2.2.1 hbp.2.2.2.2.2.2.2.1
        hbp.2.2.2.2.2.2.2.2.1 hbp.2.2.2.2.2.2.2.2.2.1
        hbp.2.2.2.2.2.2.2.2.2.2.1
        (hbp.2.2.2.2.2.2.2.2.2.2.2.1.trans (C.small_inside b.1.1.1))
        (fun p hp y hy => D.small_inside b.1.1.2 (hbp.2.2.2.2.2.2.2.2.2.2.2.2 p hp y hy))
        (fun p hp y hy => (hXloc p).2 b.1.1.1 b.1.1.2 y
          (hbp.2.2.2.2.2.2.2.2.2.2.2.1 hy) (hbp.2.2.2.2.2.2.2.2.2.2.2.2 p hp y hy))
      have hunion : (⋃ b' ∈ bs, b'.1.2.1.1 ×ˢ b'.1.2.2.1) ∪ (b.1.2.1.1 ×ˢ b.1.2.2.1) =
          ⋃ b' ∈ (b :: bs), b'.1.2.1.1 ×ˢ b'.1.2.2.1 := by
        ext z; simp [or_comm]
      rw [hunion] at hstep
      refine ⟨?_, hstep⟩
      rw [← hunion]
      exact ih.1.union (hbp.1.prod hbp.2.2.2.2.2.1)
  obtain ⟨_, Y, W, D_M, s, hW, hAW, rest⟩ := hind finB.toList
  refine ⟨Y, W, D_M, s, hW, ?_, rest⟩
  intro z hz
  obtain ⟨b, hb, hzb⟩ := mem_iUnion₂.mp (hfinB hz)
  exact hAW (mem_iUnion₂.mpr ⟨b, Finset.mem_toList.mpr hb, interior_subset hzb.1, interior_subset hzb.2⟩)

/-! ### 5. Main Curved-Target Parametric Lifting Theorems -/

/-- `CurvedLifts n q h` holds for `LocalClass C D k (fun c d => (S c d).domain)`. -/
theorem curved_lifts_localClass
    [T2Space M] [SecondCountableTopology M] [IsManifold 𝓘(ℝ, R n) ∞ M]
    [T2Space N] [IsManifold 𝓘(ℝ, R q) ∞ N]
    {C : Cover n M} {D : Cover q N}
    {h : Tensors q N} (hh : SmoothTensor h)
    (S : ∀ (_ : Chart n M) (d : Chart q N), CurvedMachine n (h d) k) :
    CurvedLifts n q h (LocalClass C D k (fun c d => (S c d).domain)) := by
  intro P _ _ _ V K hV hK hKV g X H hX hXU hH hHsol hH0
  by_cases hP : IsEmpty P
  · refine ⟨X ∘ Prod.snd, V, ∅, 1, hV, hKV, Subset.rfl, isCompact_empty, empty_subset _,
      zero_lt_one, hX.reparam continuous_snd, fun a => (hP.false a.2).elim,
      fun p => (hP.false p).elim, fun a => (hP.false a.2).elim,
      fun _ _ p => (hP.false p).elim, fun p => (hP.false p).elim⟩
  have : Nonempty P := not_isEmpty_iff.mp hP
  obtain ⟨p₀⟩ := ‹Nonempty P›
  -- Recover `SmoothTensor g` from `CurvedSolves h Set.univ g (X p₀)`
  have hg : SmoothTensor g := by
    have hpb_eq : ∀ c : Chart n M, ∀ x ∈ c.val.target, pullback h (X p₀) c x = g c x :=
      fun c x hx => (hXU p₀).2 c x hx trivial
    have hsm := pullback_smooth hh (hX.smooth p₀)
    refine ⟨fun c => (hsm.1 c).congr fun x hx => (hpb_eq c x hx).symm,
      fun c x hx i l => by rw [← hpb_eq c x hx]; exact hsm.2.1 c x hx i l,
      fun c a x hxc hxa i l => ?_⟩
    rw [← hpb_eq c x hxc, hsm.2.2 c a x hxc hxa i l]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    rw [hpb_eq a _ (a.val.map_source hxa)]
  obtain ⟨Y, W, D_M, s, hW, hKW, hWV, hDM, hDMV, hY, hYsol, hY0, hYout, hYhold, hYstat⟩ :=
    curved_carried_all hh S hV hK hKV hg hX (fun p => (hXU p).1) (fun p => (hXU p).2) hH hHsol hH0
  -- Extract a spatial open neighborhood `W_M` of `K` via `generalized_tube_lemma`
  obtain ⟨U_P, W_M, _, hWM_open, hU_sub, hKWM, hprod_sub⟩ :=
    generalized_tube_lemma isCompact_univ hK hW hKW
  have hWM_V : W_M ⊆ V := fun y hy =>
    (hWV (hprod_sub (show (p₀, y) ∈ U_P ×ˢ W_M from ⟨hU_sub trivial, hy⟩))).2
  -- Clip `Y` so `Y (r.re a) ∈ LocalClass` for all `a`
  obtain ⟨r, hr⟩ := clip (localClass_stable (fun c d => (S c d).isOpen)
    (fun p => (hXU p).1) hY hY0 hDM hYout)
  obtain ⟨ε, hε, ht⟩ := interval (r.fixed.and s.fixed)
  refine ⟨Y ∘ r.re, W_M, D_M, ε, hWM_open, hKWM, hWM_V, hDM, hDMV, hε,
    hY.reparam r.continuous, fun a => ⟨hr a.1 a.2, hYsol _⟩,
    fun p => by rw [Function.comp_apply, r.start, hY0],
    fun a => hYout _, ?_, fun p h t => hYstat p h (r.time t)⟩
  intro t htε p y hyW
  have hsr : s.re (r.re (t, p)) = (t, p) := by simp [Clip.re, (ht t htε).2, (ht t htε).1]
  have heq := hYhold (r.re (t, p)) y (hprod_sub (show (p, y) ∈ U_P ×ˢ W_M from ⟨hU_sub trivial, hyW⟩))
  rwa [hsr] at heq

/-- Main combined theorem: ANY `Generic ∧ Inverts` class `U₀` for an arbitrary-signature
smooth ambient 2-tensor `h` enlarges to `U ⊇ U₀` satisfying `Curved.Generic`,
`Curved.Inverts`, `CurvedLocallyOpen`, AND `CurvedLifts`. -/
theorem curved_open_and_lifts_of_generic_inverts
    [Nonempty M] [T2Space M] [SecondCountableTopology M] [IsManifold 𝓘(ℝ, R n) ∞ M]
    [Nonempty N] [T2Space N] [SecondCountableTopology N] [IsManifold 𝓘(ℝ, R q) ∞ N]
    {h : Tensors q N} {U₀ : Set (M → N)}
    (hh : SmoothTensor h) (hG : Curved.Generic n q U₀) (hI : Curved.Inverts n h U₀) :
    ∃ U : Set (M → N), U₀ ⊆ U ∧
      Curved.Generic n q U ∧ Curved.Inverts n h U ∧
      CurvedLocallyOpen n q h U ∧ CurvedLifts n q h U := by
  obtain ⟨a, b, Ω, r, hreg, hdom, hinv⟩ := hI
  obtain ⟨C⟩ := Cover.exists_cover n M
  obtain ⟨D⟩ := Cover.exists_cover q N
  obtain ⟨ρ, hρ⟩ := C.split
  obtain ⟨σ, hσ⟩ := D.split
  let S (c : Chart n M) (d : Chart q N) : CurvedMachine n (h d) (max a b) :=
    chartMachine hh hG hreg hinv c d
  let U : Set (M → N) := LocalClass C D (max a b) (fun c d => (S c d).domain)
  have hsub : U₀ ⊆ U := by
    intro f hf
    refine ⟨hG.1 f hf, fun i j y hyi hyj => ?_⟩
    have hdom_ij := Curved.Atlas.at_dom (C.small_inside i hyi) (D.small_inside j hyj)
    refine ⟨hdom_ij.1, ?_, ?_⟩
    · dsimp only [Curved.Atlas.input]
      rw [value_jet]
      exact d_val_map_source_aux (C := C) (D := D) hyi hyj
    · have htr : truncateTower (le_max_left a b)
          (jet (max a b) (Curved.inCharts f (C.chart i) (D.chart j)) ((C.chart i).val y)) =
          jet a (Curved.inCharts f (C.chart i) (D.chart j)) ((C.chart i).val y) := by
        funext l; rfl
      dsimp only [Curved.Atlas.input]
      rw [htr]
      exact hdom f hf (C.chart i) (D.chart j) ((C.chart i).val y) hdom_ij
  have hU_gen : Curved.Generic n q U :=
    ⟨fun _ hf => hf.1, fun _ hf => localClass_open (fun c d => (S c d).isOpen) hf,
      fun f hf w => by
        obtain ⟨g, hg, hc⟩ := hG.2.2 f hf w
        exact ⟨g, hsub hg, hc⟩⟩
  have hU_inv : Curved.Inverts n h U := localClass_inverts hh hρ hσ S
  exact ⟨U, hsub, hU_gen, hU_inv,
    curved_locally_open hh hU_gen hU_inv,
    curved_lifts_localClass hh S⟩
where
  d_val_map_source_aux {C : Cover n M} {D : Cover q N} {f : M → N} {i j : ℕ} {y : M}
      (hyi : y ∈ C.K i) (hyj : f y ∈ D.K j) :
      Curved.inCharts f (C.chart i) (D.chart j) ((C.chart i).val y) ∈ (D.chart j).val.target := by
    change (D.chart j).val (f ((C.chart i).val.symm ((C.chart i).val y))) ∈ (D.chart j).val.target
    rw [(C.chart i).val.left_inv (C.small_inside i hyi)]
    exact (D.chart j).val.map_source (D.small_inside j hyj)

/-- For compact source manifold `M`, `CurvedLifts n q h U₀` holds for the original
`Generic ∧ Inverts` class `U₀` directly (no enlargement required). -/
theorem curved_lifts_compact
    [Nonempty M] [CompactSpace M] [T2Space M] [SecondCountableTopology M] [IsManifold 𝓘(ℝ, R n) ∞ M]
    [Nonempty N] [T2Space N] [SecondCountableTopology N] [IsManifold 𝓘(ℝ, R q) ∞ N]
    {h : Tensors q N} {U₀ : Set (M → N)}
    (hh : SmoothTensor h) (hG : Curved.Generic n q U₀) (hI : Curved.Inverts n h U₀) :
    CurvedLifts n q h U₀ := by
  obtain ⟨a, b, Ω, r, hreg, hdom, hinv⟩ := hI
  obtain ⟨C⟩ := Cover.exists_cover n M
  obtain ⟨D⟩ := Cover.exists_cover q N
  let S (c : Chart n M) (d : Chart q N) : CurvedMachine n (h d) (max a b) :=
    chartMachine hh hG hreg hinv c d
  have hsub : U₀ ⊆ LocalClass C D (max a b) (fun c d => (S c d).domain) := by
    intro f hf
    refine ⟨hG.1 f hf, fun i j y hyi hyj => ?_⟩
    have hdom_ij := Curved.Atlas.at_dom (C.small_inside i hyi) (D.small_inside j hyj)
    refine ⟨hdom_ij.1, ?_, ?_⟩
    · dsimp only [Curved.Atlas.input]
      rw [value_jet]
      change (D.chart j).val (f ((C.chart i).val.symm ((C.chart i).val y))) ∈ (D.chart j).val.target
      rw [(C.chart i).val.left_inv (C.small_inside i hyi)]
      exact (D.chart j).val.map_source (D.small_inside j hyj)
    · have htr : truncateTower (le_max_left a b)
          (jet (max a b) (Curved.inCharts f (C.chart i) (D.chart j)) ((C.chart i).val y)) =
          jet a (Curved.inCharts f (C.chart i) (D.chart j)) ((C.chart i).val y) := by
        funext l; rfl
      dsimp only [Curved.Atlas.input]
      rw [htr]
      exact hdom f hf (C.chart i) (D.chart j) ((C.chart i).val y) hdom_ij
  intro P _ _ _ V K hV hK hKV g X H hX hXU hH hHsol hH0
  by_cases hP : IsEmpty P
  · refine ⟨X ∘ Prod.snd, V, ∅, 1, hV, hKV, Subset.rfl, isCompact_empty, empty_subset _,
      zero_lt_one, hX.reparam continuous_snd, fun a => (hP.false a.2).elim,
      fun p => (hP.false p).elim, fun a => (hP.false a.2).elim,
      fun _ _ p => (hP.false p).elim, fun p => (hP.false p).elim⟩
  have : Nonempty P := not_isEmpty_iff.mp hP
  obtain ⟨p₀⟩ := ‹Nonempty P›
  have hg : SmoothTensor g := by
    have hpb_eq : ∀ c : Chart n M, ∀ x ∈ c.val.target, pullback h (X p₀) c x = g c x :=
      fun c x hx => (hXU p₀).2 c x hx trivial
    have hsm := pullback_smooth hh (hX.smooth p₀)
    refine ⟨fun c => (hsm.1 c).congr fun x hx => (hpb_eq c x hx).symm,
      fun c x hx i l => by rw [← hpb_eq c x hx]; exact hsm.2.1 c x hx i l,
      fun c a' x hxc hxa i l => ?_⟩
    rw [← hpb_eq c x hxc, hsm.2.2 c a' x hxc hxa i l]
    refine Finset.sum_congr rfl fun r' _ => Finset.sum_congr rfl fun s' _ => ?_
    rw [hpb_eq a' _ (a'.val.map_source hxa)]
  obtain ⟨Y, W, D_M, s, hW, hKW, hWV, hDM, hDMV, hY, hYsol, hY0, hYout, hYhold, hYstat⟩ :=
    curved_carried_all hh S hV hK hKV hg hX (fun p => hsub (hXU p).1) (fun p => (hXU p).2) hH hHsol hH0
  obtain ⟨U_P, W_M, _, hWM_open, hU_sub, hKWM, hprod_sub⟩ :=
    generalized_tube_lemma isCompact_univ hK hW hKW
  have hWM_V : W_M ⊆ V := fun y hy =>
    (hWV (hprod_sub (show (p₀, y) ∈ U_P ×ˢ W_M from ⟨hU_sub trivial, hy⟩))).2
  obtain ⟨r, hr⟩ := clip (compact_open_stable hG.2.1 (fun p => (hXU p).1) hY hY0)
  obtain ⟨ε, hε, ht⟩ := interval (r.fixed.and s.fixed)
  refine ⟨Y ∘ r.re, W_M, D_M, ε, hWM_open, hKWM, hWM_V, hDM, hDMV, hε,
    hY.reparam r.continuous, fun a => ⟨hr a.1 a.2, hYsol _⟩,
    fun p => by rw [Function.comp_apply, r.start, hY0],
    fun a => hYout _, ?_, fun p h t => hYstat p h (r.time t)⟩
  intro t htε p y hyW
  have hsr : s.re (r.re (t, p)) = (t, p) := by simp [Clip.re, (ht t htε).2, (ht t htε).1]
  have heq := hYhold (r.re (t, p)) y (hprod_sub (show (p, y) ∈ U_P ×ˢ W_M from ⟨hU_sub trivial, hyW⟩))
  rwa [hsr] at heq

end Gromov.CurvedNonlinear
end
