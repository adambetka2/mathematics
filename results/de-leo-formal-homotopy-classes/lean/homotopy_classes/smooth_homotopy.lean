module
public import homotopy_classes.proof
public import homotopy_classes.compact
public import homotopy_classes.deform
public import homotopy_classes.calculus
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.Analysis.Complex.Circle

@[expose] public section
noncomputable section
namespace Wave3.Classes
open Wave3.FreeTori Matrix Real Filter Topology
open scoped ContDiff

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- A smooth (`C^∞`) homotopy through invertible `2π`-periodic matrices on `ℝ × Space I`,
matching the exact endpoints `A` at `t = 0` and `B` at `t = 1`. -/
def SmoothDeforms (A B : Space I → Mat J) : Prop :=
  ∃ h : ℝ × Space I → Mat J,
    (∀ a b, ContDiff ℝ ∞ (fun p : ℝ × Space I => h p a b)) ∧
    (∀ t x, (h (t, x)).det ≠ 0) ∧
    (∀ t i x, h (t, x + (2 * π) • e i) = h (t, x)) ∧
    (∀ x, h (0, x) = A x) ∧
    (∀ x, h (1, x) = B x)

/-- Realization of every smooth formal frame by a free map up to smooth homotopy. -/
def SmoothRealizesAll (σ : J → Slot I) : Prop :=
  ∀ A : Space I → Mat J, Formal A →
    ∃ F : J → Space I → ℝ, Free F ∧ SmoothDeforms A (frame σ F)

/-- De Leo's surjectivity on formal homotopy classes upgraded to smooth (`C^∞`) homotopies. -/
def SmoothDeLeo : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    let q := n * (n + 3) / 2
    (∃ σ : Fin q → Slot (Fin n), Covers σ) ∧
    ∀ σ : Fin q → Slot (Fin n), Covers σ → SmoothRealizesAll σ

/-! ### 1. Smooth periodic approximation via Stone–Weierstrass on the torus `I → Circle` -/

private def wrap (x : Space I) : I → Circle :=
  fun i => Circle.exp (x i)

omit [Fintype I] [DecidableEq I] in
private lemma wrap_continuous : Continuous (wrap (I := I)) :=
  continuous_pi fun i => Circle.exp.continuous.comp (continuous_apply i)

omit [Fintype I] in
private lemma wrap_period (i : I) (x : Space I) :
    wrap (x + (2 * π) • e i) = wrap x := by
  funext j
  apply Subtype.ext
  by_cases hji : j = i
  · subst hji
    simp only [wrap, Pi.add_apply, Pi.smul_apply, e, Pi.single_eq_same, smul_eq_mul, mul_one,
      Circle.coe_exp, Complex.ofReal_add, add_mul, Complex.exp_add,
      show ((2 * π : ℝ) : ℂ) * Complex.I = 2 * Real.pi * Complex.I by push_cast; ring,
      Complex.exp_two_pi_mul_I, mul_one]
  · simp [wrap, e, hji]

private lemma circle_exists_angle (z : Circle) :
    ∃ θ ∈ Set.Icc (0 : ℝ) (2 * π), Circle.exp θ = z := by
  let a := Complex.arg (z : ℂ)
  by_cases ha : 0 ≤ a
  · refine ⟨a, ⟨ha, (Complex.arg_le_pi _).trans (by linarith [Real.pi_pos])⟩, ?_⟩
    apply Subtype.ext
    rw [Circle.coe_exp]
    have h := Complex.norm_mul_exp_arg_mul_I (z : ℂ)
    rw [Circle.norm_coe, Complex.ofReal_one, one_mul] at h
    exact h
  · push Not at ha
    refine ⟨a + 2 * π, ⟨by linarith [Complex.neg_pi_lt_arg (z : ℂ)], by linarith⟩, ?_⟩
    apply Subtype.ext
    rw [Circle.coe_exp, Complex.ofReal_add, add_mul, Complex.exp_add,
      show ((2 * π : ℝ) : ℂ) * Complex.I = 2 * Real.pi * Complex.I by push_cast; ring,
      Complex.exp_two_pi_mul_I, mul_one]
    have h := Complex.norm_mul_exp_arg_mul_I (z : ℂ)
    rw [Circle.norm_coe, Complex.ofReal_one, one_mul] at h
    exact h

omit [Fintype I] [DecidableEq I] in
private lemma wrap_surjective_Icc (w : I → Circle) :
    ∃ x ∈ Set.Icc (0 : Space I) (fun _ => 2 * π), wrap x = w := by
  choose θ hθ using fun i => circle_exists_angle (w i)
  refine ⟨θ, ⟨fun i => (hθ i).1.1, fun i => (hθ i).1.2⟩, funext fun i => (hθ i).2⟩

omit [Fintype I] in
private lemma periodic_shift_int {f : Space I → ℝ}
    (hp : ∀ i x, f (x + (2 * π) • e i) = f x) (i : I) (k : ℤ) (x : Space I) :
    f (x + (k * (2 * π)) • e i) = f x := by
  have hper : Function.Periodic (fun t : ℝ => f (x + t • e i)) (2 * π) := by
    intro t
    have : x + (t + 2 * π) • e i = (x + t • e i) + (2 * π) • e i := by
      rw [add_smul, add_assoc]
    dsimp only
    rw [this, hp i]
  have hk := hper.int_mul k 0
  simpa using hk

private lemma periodic_eq_of_wrap_eq {f : Space I → ℝ}
    (hp : ∀ i x, f (x + (2 * π) • e i) = f x) {x y : Space I} (hxy : wrap x = wrap y) :
    f x = f y := by
  have hk : ∀ i : I, ∃ k : ℤ, x i = y i + k * (2 * π) := by
    intro i
    have hi : Complex.exp ((x i : ℂ) * Complex.I) = Complex.exp ((y i : ℂ) * Complex.I) := by
      have := congrArg (fun z : Circle => (z : ℂ)) (congrFun hxy i)
      simpa only [wrap, Circle.coe_exp] using this
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hi
    refine ⟨k, ?_⟩
    have him := congrArg Complex.im hk
    simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im,
      Complex.re_ofNat, Complex.im_ofNat, mul_one, mul_zero, zero_mul, add_zero, sub_zero] at him
    linarith
  choose k hk using hk
  have hsum : ∀ s : Finset I, ∀ z : Space I,
      f (z + ∑ i ∈ s, ((k i : ℝ) * (2 * π)) • e i) = f z := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro z; simp
    | @insert i s hi ih =>
      intro z
      rw [Finset.sum_insert hi, ← add_assoc, add_right_comm, periodic_shift_int hp i (k i), ih]
  have hx : x = y + ∑ i : I, ((k i : ℝ) * (2 * π)) • e i := by
    funext j
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, e, smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · simp [hk j]
    · intro i _ hij; simp [hij]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  rw [hx, hsum Finset.univ y]

/-- Uniform approximation of any continuous `2π`-periodic function on `Space I`
by a smooth (`C^∞`) `2π`-periodic trigonometric polynomial via Stone–Weierstrass. -/
theorem smooth_approx_periodic {f : Space I → ℝ} (hc : Continuous f)
    (hp : ∀ i x, f (x + (2 * π) • e i) = f x) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : Space I → ℝ, Periodic g ∧ ∀ x, |g x - f x| < ε := by
  let K : Set (Space I) := Set.Icc 0 (fun _ => 2 * π)
  have hK_compact : IsCompact K := isCompact_Icc
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK_compact
  let wrapK : K → (I → Circle) := fun x => wrap x.val
  have hwrapK_cont : Continuous wrapK := wrap_continuous.comp continuous_subtypeVal
  have hwrapK_surj : Function.Surjective wrapK := fun w => by
    obtain ⟨x, hx, hxw⟩ := wrap_surjective_Icc w
    exact ⟨⟨x, hx⟩, hxw⟩
  have hquot : Topology.IsQuotientMap wrapK :=
    hwrapK_cont.isClosedMap.isQuotientMap hwrapK_cont hwrapK_surj
  let fbar : (I → Circle) → ℝ := fun w => f (Classical.choose (wrap_surjective_Icc w))
  have hfbar_comp : ∀ x : Space I, fbar (wrap x) = f x := fun x =>
    periodic_eq_of_wrap_eq hp (Classical.choose_spec (wrap_surjective_Icc (wrap x))).2
  have hfbar_cont : Continuous fbar := by
    rw [hquot.continuous_iff]
    have heq : fbar ∘ wrapK = fun x : K => f x.val := funext fun x => hfbar_comp x.val
    rw [heq]
    exact hc.comp continuous_subtypeVal
  let reMap : I → C(I → Circle, ℝ) := fun i =>
    ⟨fun w => ((w i : Circle) : ℂ).re,
      Complex.continuous_re.comp (continuous_subtypeVal.comp (continuous_apply i))⟩
  let imMap : I → C(I → Circle, ℝ) := fun i =>
    ⟨fun w => ((w i : Circle) : ℂ).im,
      Complex.continuous_im.comp (continuous_subtypeVal.comp (continuous_apply i))⟩
  let S : Set C(I → Circle, ℝ) := Set.range reMap ∪ Set.range imMap
  let 𝒜 : Subalgebra ℝ C(I → Circle, ℝ) := Algebra.adjoin ℝ S
  have hsep : 𝒜.SeparatesPoints := by
    intro w₁ w₂ hne
    have hex : ∃ i : I, w₁ i ≠ w₂ i := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    obtain ⟨i, hi⟩ := hex
    have hci : ((w₁ i : Circle) : ℂ) ≠ ((w₂ i : Circle) : ℂ) :=
      fun h => hi (Subtype.ext h)
    by_cases hre : ((w₁ i : Circle) : ℂ).re ≠ ((w₂ i : Circle) : ℂ).re
    · exact ⟨reMap i, ⟨reMap i, Algebra.subset_adjoin (Or.inl ⟨i, rfl⟩), rfl⟩, hre⟩
    · push Not at hre
      have him : ((w₁ i : Circle) : ℂ).im ≠ ((w₂ i : Circle) : ℂ).im :=
        fun him => hci (Complex.ext hre him)
      exact ⟨imMap i, ⟨imMap i, Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩), rfl⟩, him⟩
  obtain ⟨⟨u, hu⟩, hdist⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints 𝒜 hsep fbar hfbar_cont
      ε hε
  have hu_smooth : ∀ v ∈ 𝒜, ContDiff ℝ ∞ (fun x : Space I => v (wrap x)) := by
    intro v hv
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hv
    · rintro g (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · have hre : (fun x : Space I => reMap i (wrap x)) = fun x => Real.cos (x i) := by
          funext x
          simp [reMap, wrap, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
        rw [hre]
        exact Real.contDiff_cos.comp (contDiff_apply ℝ (fun _ : I => ℝ) i)
      · have him : (fun x : Space I => imMap i (wrap x)) = fun x => Real.sin (x i) := by
          funext x
          simp [imMap, wrap, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
        rw [him]
        exact Real.contDiff_sin.comp (contDiff_apply ℝ (fun _ : I => ℝ) i)
    · intro r
      exact contDiff_const
    · intro a b _ _ ha hb
      exact ha.add hb
    · intro a b _ _ ha hb
      exact ha.mul hb
  refine ⟨fun x => u (wrap x), ⟨hu_smooth u hu, fun i x => by rw [wrap_period]⟩, fun x => ?_⟩
  have h := hdist (wrap x)
  rw [hfbar_comp x, Real.norm_eq_abs] at h
  exact h

/-! ### 2. Invertibility tube and uniform continuity on the compact period cube -/

private lemma periodic_reduce {Y : Type} {f : Space I → Y}
    (hf : ∀ i x, f (x + (2 * π) • e i) = f x) (x : Space I) :
    ∃ y ∈ Set.Icc (0 : Space I) (fun _ => 2 * π), f x = f y := by
  obtain ⟨y, hy, hmem⟩ := reduce hf Finset.univ x
  exact ⟨y, ⟨fun i => (hmem i (Finset.mem_univ i)).1, fun i => (hmem i (Finset.mem_univ i)).2⟩, hy⟩

private def flatMat (M : Mat J) : J × J → ℝ := fun p => M p.1 p.2
private def unflatMat (v : J × J → ℝ) : Mat J := Matrix.of fun a b => v (a, b)

omit [Fintype J] [DecidableEq J] in
private lemma unflat_flat (M : Mat J) : unflatMat (flatMat M) = M := by
  ext a b; rfl

omit [Fintype J] [DecidableEq J] in
private lemma flat_continuous : Continuous (flatMat (J := J)) :=
  continuous_pi fun p => (continuous_apply p.2).comp (continuous_apply p.1)

omit [Fintype J] [DecidableEq J] in
private lemma unflat_continuous : Continuous (unflatMat (J := J)) :=
  continuous_matrix fun a b => continuous_apply (a, b)

private lemma exists_det_margin {h : Time → Space I → Mat J}
    (hc : Continuous (Function.uncurry h)) (hd : ∀ t x, (h t x).det ≠ 0)
    (hp : ∀ t i x, h t (x + (2 * π) • e i) = h t x) :
    ∃ δ > 0, ∀ (t : Time) (x : Space I) (M : Mat J),
      (∀ a b, |M a b - h t x a b| < δ) → M.det ≠ 0 := by
  let K : Set (Space I) := Set.Icc 0 (fun _ => 2 * π)
  have : CompactSpace K := isCompact_iff_compactSpace.mp isCompact_Icc
  let Φ : Time × K → (J × J → ℝ) := fun p => flatMat (h p.1 p.2.1)
  have hΦ : Continuous Φ :=
    flat_continuous.comp (hc.comp (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)))
  let U : Set (J × J → ℝ) := {v | (unflatMat v).det ≠ 0}
  have hU : IsOpen U := isOpen_ne.preimage unflat_continuous.matrix_det
  have hsub : Set.range Φ ⊆ U := by
    rintro _ ⟨p, rfl⟩
    change (unflatMat (flatMat (h p.1 p.2.1))).det ≠ 0
    rw [unflat_flat]
    exact hd p.1 p.2.1
  have hC : IsCompact (Set.range Φ) := isCompact_range hΦ
  obtain ⟨δ, hδ, hthick⟩ := hC.exists_thickening_subset_open hU hsub
  refine ⟨δ, hδ, fun t x M hM => ?_⟩
  obtain ⟨y, hy, hxy⟩ := periodic_reduce (hp t) x
  have hdist : dist (flatMat M) (Φ (t, ⟨y, hy⟩)) < δ := by
    rw [dist_pi_lt_iff hδ]
    intro p
    rw [Real.dist_eq]
    change |M p.1 p.2 - h t y p.1 p.2| < δ
    rw [← hxy]
    exact hM p.1 p.2
  have hmem : flatMat M ∈ Metric.thickening δ (Set.range Φ) :=
    Metric.mem_thickening_iff.mpr ⟨Φ (t, ⟨y, hy⟩), Set.mem_range_self _, hdist⟩
  have hdet := hthick hmem
  change (unflatMat (flatMat M)).det ≠ 0 at hdet
  rwa [unflat_flat] at hdet

omit [DecidableEq J] in
private lemma exists_time_step {h : Time → Space I → Mat J}
    (hc : Continuous (Function.uncurry h))
    (hp : ∀ t i x, h t (x + (2 * π) • e i) = h t x)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ (t₁ t₂ : Time) (x : Space I),
      |t₁.val - t₂.val| < η → ∀ a b, |h t₁ x a b - h t₂ x a b| < ε := by
  let K : Set (Space I) := Set.Icc 0 (fun _ => 2 * π)
  have : CompactSpace K := isCompact_iff_compactSpace.mp isCompact_Icc
  let Φ : Time × K → (J × J → ℝ) := fun p => flatMat (h p.1 p.2.1)
  have hΦ : Continuous Φ :=
    flat_continuous.comp (hc.comp (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)))
  have huc : UniformContinuous Φ := CompactSpace.uniformContinuous_of_continuous hΦ
  rw [Metric.uniformContinuous_iff] at huc
  obtain ⟨η, hη, hstep⟩ := huc ε hε
  refine ⟨η, hη, fun t₁ t₂ x ht a b => ?_⟩
  let g : Space I → Mat J × Mat J := fun z => (h t₁ z, h t₂ z)
  obtain ⟨y, hy, hxy⟩ := periodic_reduce (f := g)
    (fun i z => Prod.ext (hp t₁ i z) (hp t₂ i z)) x
  have h1 : h t₁ x = h t₁ y := congrArg Prod.fst hxy
  have h2 : h t₂ x = h t₂ y := congrArg Prod.snd hxy
  have hdp : dist ((t₁, ⟨y, hy⟩) : Time × K) (t₂, ⟨y, hy⟩) < η := by
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
    simpa [Subtype.dist_eq, Real.dist_eq] using ht
  have hres := hstep hdp
  rw [dist_pi_lt_iff hε] at hres
  have hab := hres (a, b)
  rw [Real.dist_eq] at hab
  simpa [Φ, flatMat, h1, h2] using hab

/-! ### 3. Telescoping smooth gluing of piecewise linear interpolations -/

private lemma telescoping_sum_at {N : ℕ} (hN : 0 < N) {V : Type*} [AddCommGroup V] [Module ℝ V]
    (S : Fin (N + 1) → V) (φ : ℝ → ℝ)
    (h0 : ∀ u ≤ 0, φ u = 0) (h1 : ∀ u ≥ 1, φ u = 1) (t : ℝ) :
    let H := S 0 + ∑ k : Fin N, φ (N * t - k.val) • (S k.succ - S k.castSucc)
    (t ≤ 0 → H = S 0) ∧
    (1 ≤ t → H = S (Fin.last N)) ∧
    ∀ m : Fin N, (m.val : ℝ) ≤ N * t → N * t ≤ (m.val : ℝ) + 1 →
      H = (1 - φ (N * t - m.val)) • S m.castSucc + φ (N * t - m.val) • S m.succ := by
  dsimp only
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have htelesc : ∀ (r : ℕ) (hr : r ≤ N),
      S 0 + ∑ k : Fin N with k.val < r, (S k.succ - S k.castSucc) = S ⟨r, Nat.lt_succ_of_le hr⟩ := by
    intro r
    induction r with
    | zero =>
      intro _
      simp
    | succ r ih =>
      intro hr
      have hr' : r < N := Nat.lt_of_succ_le hr
      have hset : (Finset.univ.filter fun k : Fin N => k.val < r + 1) =
          insert ⟨r, hr'⟩ (Finset.univ.filter fun k : Fin N => k.val < r) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]
        omega
      have hnotmem : (⟨r, hr'⟩ : Fin N) ∉ Finset.univ.filter (fun k : Fin N => k.val < r) := by
        simp
      rw [hset, Finset.sum_insert hnotmem, add_left_comm, ih (Nat.le_of_lt hr')]
      have hcast : (⟨r, hr'⟩ : Fin N).castSucc = ⟨r, Nat.lt_succ_of_le (Nat.le_of_lt hr')⟩ := rfl
      have hsucc : (⟨r, hr'⟩ : Fin N).succ = ⟨r + 1, Nat.lt_succ_of_le hr⟩ := rfl
      rw [hcast, hsucc]
      abel
  refine ⟨?_, ?_, ?_⟩
  · intro ht
    have hzero : ∀ k : Fin N, φ (N * t - k.val) = 0 := fun k => by
      apply h0
      have hk : (0 : ℝ) ≤ k.val := Nat.cast_nonneg _
      nlinarith
    simp [hzero]
  · intro ht
    have hone : ∀ k : Fin N, φ (N * t - k.val) = 1 := fun k => by
      apply h1
      have hk : (k.val : ℝ) + 1 ≤ N := by exact_mod_cast k.isLt
      nlinarith
    have hsum : ∑ k : Fin N, φ (N * t - k.val) • (S k.succ - S k.castSucc) =
        ∑ k : Fin N with k.val < N, (S k.succ - S k.castSucc) := by
      rw [show (Finset.univ.filter fun k : Fin N => k.val < N) = Finset.univ from
        Finset.filter_true_of_mem fun k _ => k.isLt]
      refine Finset.sum_congr rfl fun k _ => by rw [hone k, one_smul]
    rw [hsum]
    simpa [Fin.last] using htelesc N le_rfl
  · intro m hml hmu
    let f : Fin N → V := fun k => φ (N * t - k.val) • (S k.succ - S k.castSucc)
    have hsplit : ∑ k : Fin N, f k =
        (∑ k : Fin N with k.val < m.val, f k) +
        f m +
        (∑ k : Fin N with m.val < k.val, f k) := by
      have h1_part : ∑ k : Fin N, f k =
          (∑ k : Fin N with k.val ≤ m.val, f k) + (∑ k : Fin N with m.val < k.val, f k) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin N => k.val ≤ m.val)]
        congr 1
        refine Finset.sum_congr (by ext k; simp [not_le]) fun _ _ => rfl
      have h2_part : (Finset.univ.filter fun k : Fin N => k.val ≤ m.val) =
          insert m (Finset.univ.filter fun k : Fin N => k.val < m.val) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      have hnm : m ∉ Finset.univ.filter (fun k : Fin N => k.val < m.val) := by simp
      rw [h1_part, h2_part, Finset.sum_insert hnm]
      abel
    have hlt : ∑ k : Fin N with k.val < m.val, f k =
        ∑ k : Fin N with k.val < m.val, (S k.succ - S k.castSucc) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkm : (k.val : ℝ) + 1 ≤ m.val := by
        exact_mod_cast (Finset.mem_filter.mp hk).2
      have hφ1 : φ (N * t - k.val) = 1 := h1 _ (by linarith)
      simp [f, hφ1]
    have hgt : ∑ k : Fin N with m.val < k.val, f k = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      have hmk : (m.val : ℝ) + 1 ≤ k.val := by
        exact_mod_cast (Finset.mem_filter.mp hk).2
      have hφ0 : φ (N * t - k.val) = 0 := h0 _ (by linarith)
      simp [f, hφ0]
    rw [hsplit, hlt, hgt, add_zero, ← add_assoc, htelesc m.val m.isLt.le]
    have hcast : (⟨m.val, Nat.lt_succ_of_le m.isLt.le⟩ : Fin (N + 1)) = m.castSucc := rfl
    rw [hcast]
    simp only [f, sub_smul, one_smul, smul_sub]
    abel

/-! ### 4. Upgrading continuous homotopies to smooth (`C^∞`) homotopies -/

/-- Every continuous periodic invertible homotopy between smooth formal frames
upgrades to a `C^∞` periodic invertible homotopy with the exact same endpoints. -/
theorem smooth_of_deforms {A B : Space I → Mat J} (hA : Formal A) (hB : Formal B)
    (hAB : Deforms A B) : SmoothDeforms A B := by
  obtain ⟨h, hc, hd, hp, h0, h1⟩ := hAB
  obtain ⟨δ, hδ, hmargin⟩ := exists_det_margin hc hd hp
  obtain ⟨η, hη, hstep⟩ := exists_time_step hc hp (half_pos hδ)
  let N : ℕ := Nat.floor (1 / η) + 1
  have hNpos : 0 < N := Nat.succ_pos _
  have hN_real : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
  have hstepN : (1 : ℝ) / N < η := by
    have hlt : 1 / η < (N : ℝ) := by
      dsimp only [N]
      push_cast
      exact Nat.lt_floor_add_one (1 / η)
    rw [div_lt_iff₀ hN_real]
    rw [div_lt_iff₀ hη] at hlt
    linarith
  let tk : Fin (N + 1) → Time := fun k =>
    ⟨(k.val : ℝ) / N, div_nonneg (Nat.cast_nonneg _) hN_real.le,
      (div_le_one hN_real).mpr (by exact_mod_cast Nat.le_of_lt_succ k.isLt)⟩
  have htk0 : tk 0 = 0 := by ext; simp [tk]
  have htkN : tk (Fin.last N) = 1 := by ext; simp [tk, hN_real.ne']
  have hslice_approx : ∀ k : Fin (N + 1),
      ∃ M : Space I → Mat J,
        (∀ a b, Periodic (fun x => M x a b)) ∧
        (∀ x a b, |M x a b - h (tk k) x a b| < δ / 2) ∧
        (k = 0 → M = A) ∧
        (k = Fin.last N → M = B) := by
    intro k
    by_cases hk0 : k = 0
    · subst hk0
      refine ⟨A, hA.1, fun x a b => ?_, fun _ => rfl, fun hlast => ?_⟩
      · rw [htk0, h0, sub_self, abs_zero]
        exact half_pos hδ
      · exfalso
        have : (0 : ℕ) = N := congrArg Fin.val hlast
        omega
    · by_cases hkN : k = Fin.last N
      · subst hkN
        refine ⟨B, hB.1, fun x a b => ?_, fun h0' => (hk0 h0').elim, fun _ => rfl⟩
        rw [htkN, h1, sub_self, abs_zero]
        exact half_pos hδ
      · have hex : ∀ a b : J, ∃ g : Space I → ℝ,
            Periodic g ∧ ∀ x, |g x - h (tk k) x a b| < δ / 2 := fun a b => by
          have hcont_ab : Continuous (fun x : Space I => h (tk k) x a b) :=
            ((continuous_apply (a, b)).comp flat_continuous).comp
              (hc.comp (continuous_const.prodMk continuous_id))
          have hper_ab : ∀ i x, h (tk k) (x + (2 * π) • e i) a b = h (tk k) x a b :=
            fun i x => by rw [hp (tk k) i x]
          exact smooth_approx_periodic hcont_ab hper_ab (half_pos hδ)
        choose g hg_per hg_close using hex
        refine ⟨fun x => Matrix.of fun a b => g a b x,
          fun a b => hg_per a b,
          fun x a b => hg_close a b x,
          fun h0' => (hk0 h0').elim,
          fun hN' => (hkN hN').elim⟩
  choose S hS_per hS_close hS0 hSN using hslice_approx
  let H : ℝ × Space I → Mat J := fun p =>
    S 0 p.2 + ∑ k : Fin N, Real.smoothTransition ((N : ℝ) * p.1 - k.val) •
      (S k.succ p.2 - S k.castSucc p.2)
  refine ⟨H, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b
    have hformula : (fun p : ℝ × Space I => H p a b) = fun p =>
        S 0 p.2 a b + ∑ k : Fin N,
          Real.smoothTransition ((N : ℝ) * p.1 - k.val) *
            (S k.succ p.2 a b - S k.castSucc p.2 a b) := by
      funext p
      simp [H, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.sub_apply]
    rw [hformula]
    refine ((hS_per 0 a b).smooth.comp contDiff_snd).add (ContDiff.sum fun k _ => ?_)
    have harg : ContDiff ℝ ∞ (fun p : ℝ × Space I => (N : ℝ) * p.1 - (k.val : ℝ)) :=
      (contDiff_const.mul contDiff_fst).sub contDiff_const
    exact (Real.smoothTransition.contDiff.comp harg).mul
      (((hS_per k.succ a b).smooth.comp contDiff_snd).sub
        ((hS_per k.castSucc a b).smooth.comp contDiff_snd))
  · intro t x
    have htel := telescoping_sum_at hNpos (fun k => S k x) Real.smoothTransition
      (fun u hu => Real.smoothTransition.zero_of_nonpos hu)
      (fun u hu => Real.smoothTransition.one_of_one_le hu) t
    by_cases ht0 : t ≤ 0
    · change (S 0 x + ∑ k : Fin N, Real.smoothTransition ((N : ℝ) * t - k.val) •
        (S k.succ x - S k.castSucc x)).det ≠ 0
      rw [htel.1 ht0, hS0 0 rfl]
      exact hA.2 x
    · push Not at ht0
      by_cases ht1 : 1 ≤ t
      · change (S 0 x + ∑ k : Fin N, Real.smoothTransition ((N : ℝ) * t - k.val) •
          (S k.succ x - S k.castSucc x)).det ≠ 0
        rw [htel.2.1 ht1, hSN (Fin.last N) rfl]
        exact hB.2 x
      · push Not at ht1
        let mNat : ℕ := Nat.floor ((N : ℝ) * t)
        have hm_lt : mNat < N := by
          have : (mNat : ℝ) < N :=
            (Nat.floor_le (mul_nonneg hN_real.le ht0.le)).trans_lt
              (by nlinarith)
          exact_mod_cast this
        let m : Fin N := ⟨mNat, hm_lt⟩
        have hml : (m.val : ℝ) ≤ (N : ℝ) * t :=
          Nat.floor_le (mul_nonneg hN_real.le ht0.le)
        have hmu : (N : ℝ) * t ≤ (m.val : ℝ) + 1 :=
          (Nat.lt_floor_add_one ((N : ℝ) * t)).le
        have hEq := htel.2.2 m hml hmu
        change (S 0 x + ∑ k : Fin N, Real.smoothTransition ((N : ℝ) * t - k.val) •
          (S k.succ x - S k.castSucc x)).det ≠ 0
        rw [hEq]
        apply hmargin (tk m.castSucc) x
        intro a b
        let s := Real.smoothTransition ((N : ℝ) * t - m.val)
        have hs0 : 0 ≤ s := Real.smoothTransition.nonneg _
        have hs1 : s ≤ 1 := Real.smoothTransition.le_one _
        have htdiff : |(tk m.succ).val - (tk m.castSucc).val| < η := by
          have heq : (tk m.succ).val - (tk m.castSucc).val = 1 / (N : ℝ) := by
            simp only [tk, Fin.val_succ, Fin.val_castSucc]
            push_cast
            field_simp [hN_real.ne']
            ring
          rw [heq, abs_of_pos (div_pos one_pos hN_real)]
          exact hstepN
        have hstep_ab : |h (tk m.succ) x a b - h (tk m.castSucc) x a b| < δ / 2 :=
          hstep (tk m.succ) (tk m.castSucc) x htdiff a b
        have hclose_m : |S m.castSucc x a b - h (tk m.castSucc) x a b| < δ / 2 :=
          hS_close m.castSucc x a b
        have hclose_m1 : |S m.succ x a b - h (tk m.castSucc) x a b| < δ := by
          have htri := abs_sub_le (S m.succ x a b) (h (tk m.succ) x a b) (h (tk m.castSucc) x a b)
          have h1' := hS_close m.succ x a b
          linarith
        have hcomb : ((1 - s) • S m.castSucc x + s • S m.succ x) a b - h (tk m.castSucc) x a b =
            (1 - s) * (S m.castSucc x a b - h (tk m.castSucc) x a b) +
            s * (S m.succ x a b - h (tk m.castSucc) x a b) := by
          simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
          ring
        rw [hcomb]
        have hle : |(1 - s) * (S m.castSucc x a b - h (tk m.castSucc) x a b) +
            s * (S m.succ x a b - h (tk m.castSucc) x a b)| ≤
            (1 - s) * |S m.castSucc x a b - h (tk m.castSucc) x a b| +
            s * |S m.succ x a b - h (tk m.castSucc) x a b| := by
          calc _ ≤ |(1 - s) * (S m.castSucc x a b - h (tk m.castSucc) x a b)| +
                |s * (S m.succ x a b - h (tk m.castSucc) x a b)| := abs_add_le _ _
            _ = (1 - s) * |S m.castSucc x a b - h (tk m.castSucc) x a b| +
                s * |S m.succ x a b - h (tk m.castSucc) x a b| := by
              rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg hs0]
        have hlt1 : (1 - s) * |S m.castSucc x a b - h (tk m.castSucc) x a b| +
            s * |S m.succ x a b - h (tk m.castSucc) x a b| < (1 - s) * δ + s * δ := by
          by_cases hs_zero : s = 0
          · rw [hs_zero]
            linarith
          · have hs_pos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs_zero)
            have hterm1 : (1 - s) * |S m.castSucc x a b - h (tk m.castSucc) x a b| ≤ (1 - s) * δ :=
              mul_le_mul_of_nonneg_left (by linarith) (by linarith)
            have hterm2 : s * |S m.succ x a b - h (tk m.castSucc) x a b| < s * δ :=
              mul_lt_mul_of_pos_left hclose_m1 hs_pos
            linarith
        linarith
  · intro t i x
    have hperS : ∀ k : Fin (N + 1), S k (x + (2 * π) • e i) = S k x := fun k => by
      ext a b
      exact (hS_per k a b).period i x
    simp only [H, hperS]
  · intro x
    have htel := telescoping_sum_at hNpos (fun k => S k x) Real.smoothTransition
      (fun u hu => Real.smoothTransition.zero_of_nonpos hu)
      (fun u hu => Real.smoothTransition.one_of_one_le hu) 0
    change S 0 x + ∑ k : Fin N, Real.smoothTransition ((N : ℝ) * 0 - k.val) •
      (S k.succ x - S k.castSucc x) = A x
    rw [htel.1 le_rfl, hS0 0 rfl]
  · intro x
    have htel := telescoping_sum_at hNpos (fun k => S k x) Real.smoothTransition
      (fun u hu => Real.smoothTransition.zero_of_nonpos hu)
      (fun u hu => Real.smoothTransition.one_of_one_le hu) 1
    change S 0 x + ∑ k : Fin N, Real.smoothTransition ((N : ℝ) * 1 - k.val) •
      (S k.succ x - S k.castSucc x) = B x
    rw [htel.2.1 le_rfl, hSN (Fin.last N) rfl]

/-- Restricting a smooth homotopy on `ℝ × Space I` to `Time = [0, 1]` recovers `Deforms`. -/
theorem deforms_of_smooth {A B : Space I → Mat J} (h : SmoothDeforms A B) : Deforms A B := by
  obtain ⟨H, hsmooth, hdet, hper, h0, h1⟩ := h
  refine ⟨fun t x => H (t.val, x), ?_, fun t x => hdet t.val x, fun t i x => hper t.val i x,
    funext h0, funext h1⟩
  have hH_cont : Continuous H :=
    continuous_matrix fun a b => (hsmooth a b).continuous
  exact hH_cont.comp ((continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd)

/-- The jet frame of a smooth free map with nonvanishing determinant is a smooth formal frame. -/
theorem formal_frame {σ : J → Slot I} {F : J → Space I → ℝ}
    (hF : Free F) (hd : ∀ x, (frame σ F x).det ≠ 0) : Formal (frame σ F) := by
  refine ⟨fun r k => ?_, hd⟩
  have hr : Periodic (F r) := hF.regular r
  cases hσ : σ k with
  | inl i =>
    simpa only [frame, Matrix.of_apply, entry, hσ] using hr.first i
  | inr p =>
    simpa only [frame, Matrix.of_apply, entry, hσ, H] using (hr.first p.2).first p.1

/-- Every formal homotopy class in the critical dimension contains a free map, connected
to it by a `C^∞` periodic invertible homotopy. -/
theorem smooth_all_orders (hI : 2 ≤ Fintype.card I)
    (hJ : Fintype.card J = Fintype.card I * (Fintype.card I + 3) / 2)
    {σ : J → Slot I} (hs : Covers σ) : SmoothRealizesAll σ := by
  intro A hA
  obtain ⟨F, hF, hdef⟩ := all_orders hI hJ hs A hA
  exact ⟨F, hF, smooth_of_deforms hA (formal_frame hF hdef.end_det) hdef⟩

/-- Smooth-homotopy version of De Leo's surjectivity theorem for every `n ≥ 2`. -/
theorem smooth_deLeo : SmoothDeLeo := by
  intro n hn
  exact ⟨(deLeo n hn).1, fun _ hs => smooth_all_orders (by simpa) (by simp) hs⟩

end Wave3.Classes
