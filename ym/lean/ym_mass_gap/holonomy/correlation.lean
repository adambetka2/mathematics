module

public import ym_mass_gap.holonomy.tail
public import Mathlib.Algebra.QuadraticDiscriminant

/-! A variance-normalized obstruction. A signal confined to an exceptionally
smooth slice cannot correlate well with even the entire exterior. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
open Real YMMassGap.SU2 Finset MeasureTheory Filter Topology
namespace YMMassGap.Holonomy

variable {L T : ℕ} [NeZero L] [NeZero T]
variable {F G : Config4 L T → ℝ} (b : ℝ)

/-- Bounds need not be uniform in the volume or lattice spacing. -/
def Observable (F : Config4 L T → ℝ) : Prop :=
  Measurable F ∧ ∃ M : ℝ, ∀ U, |F U| ≤ M

omit [NeZero L] [NeZero T] in
lemma Observable.const (c : ℝ) : Observable (L:=L) (T:=T) (fun _ => c) :=
  ⟨measurable_const, |c|, fun _ => le_rfl⟩

omit [NeZero L] [NeZero T] in
lemma Observable.mul (hf : Observable F) (hg : Observable G) :
    Observable (fun U => F U * G U) := by
  obtain ⟨a,ha⟩ := hf.2
  obtain ⟨c,hc⟩ := hg.2
  refine ⟨hf.1.mul hg.1,a*c,fun U => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (ha U) (hc U) (abs_nonneg _) ((abs_nonneg _).trans (ha U))

omit [NeZero L] [NeZero T] in
lemma Observable.sub (hf : Observable F) (hg : Observable G) :
    Observable (fun U => F U - G U) := by
  obtain ⟨a,ha⟩ := hf.2
  obtain ⟨c,hc⟩ := hg.2
  exact ⟨hf.1.sub hg.1,a+c,fun U =>
    (abs_sub _ _).trans (add_le_add (ha U) (hc U))⟩

lemma Observable.int (hf : Observable F) :
    Integrable (fun U => F U * wilsonWeight4 b U) (configHaar4 L T) :=
  integrable_mul_gibbsWeight (continuous_wilsonAction4 b).measurable
    ⟨_,wilsonAction4_abs_le b⟩ hf.1 hf.2

lemma expect_sub (hf : Observable F) (hg : Observable G) :
    wilsonExpect4 L T b (fun U => F U - G U) = wilsonExpect4 L T b F - wilsonExpect4 L T b G :=
  gibbsExpect_sub (continuous_wilsonAction4 b).measurable ⟨_,wilsonAction4_abs_le b⟩
    hf.1 hf.2 hg.1 hg.2

lemma expect_mul (a : ℝ) (F : Config4 L T → ℝ) :
    wilsonExpect4 L T b (fun U => a * F U) = a * wilsonExpect4 L T b F :=
  gibbsExpect_const_mul a

lemma expect_const (a : ℝ) :
    wilsonExpect4 L T b (fun _ => a) = a :=
  gibbsExpect_const (continuous_wilsonAction4 b).measurable ⟨_,wilsonAction4_abs_le b⟩ a

lemma shifted (hf : Observable F) (hg : Observable G) (a c : ℝ) :
    wilsonExpect4 L T b (fun U => F U * (a*(G U - wilsonExpect4 L T b G) - c)) =
      a * wilsonCov4 L T b F G - c * wilsonExpect4 L T b F := by
  let m := wilsonExpect4 L T b G
  have eg := hg.sub (Observable.const m)
  have ec : wilsonCov4 L T b F G = wilsonExpect4 L T b (fun U => F U * (G U - m)) := by
    have e := gibbsCov_eq_expect_centered (continuous_wilsonAction4 b).measurable
      ⟨_,wilsonAction4_abs_le b⟩ hf.1 hf.2 hg.1 hg.2 0
    simp only [sub_zero] at e
    exact e
  have e : (fun U => F U * (a*(G U - m) - c)) =
      (fun U => a*(F U*(G U - m)) - c*F U) := by funext U; ring
  change wilsonExpect4 L T b (fun U => F U * (a*(G U - m) - c)) = _
  rw [e,expect_sub b ((Observable.const a).mul (hf.mul eg)) ((Observable.const c).mul hf),
    expect_mul,expect_mul,ec]

lemma second (hg : Observable G) (a c : ℝ) :
    wilsonExpect4 L T b (fun U => (a*(G U-wilsonExpect4 L T b G)-c)*(a*(G U-wilsonExpect4 L T b G)-c)) =
      a^2 * wilsonCov4 L T b G G + c^2 := by
  let m := wilsonExpect4 L T b G
  let Z := fun U => G U - m
  have hz : Observable Z := hg.sub (.const _)
  have z : wilsonExpect4 L T b Z = 0 := by
    unfold Z; rw [expect_sub b hg (.const _),expect_const]; exact sub_self _
  have v : wilsonExpect4 L T b (fun U => Z U * Z U) = wilsonCov4 L T b G G :=
    (gibbsCov_eq_expect_centered (continuous_wilsonAction4 b).measurable
      ⟨_,wilsonAction4_abs_le b⟩ hg.1 hg.2 hg.1 hg.2 m).symm
  have e : (fun U => (a*Z U-c)*(a*Z U-c)) =
      (fun U => a^2 * (Z U*Z U) - (2*a*c*Z U - c^2)) := by funext U; ring
  change wilsonExpect4 L T b (fun U => (a*Z U-c)*(a*Z U-c)) = _
  rw [e,expect_sub b ((Observable.const _).mul (hz.mul hz))
    (((Observable.const _).mul hz).sub (.const _)),
    expect_sub b ((Observable.const _).mul hz) (.const _),
    expect_mul,expect_mul,expect_const,z,v]
  ring


variable {b : ℝ} {y : SU2} {s : Finset (Site4 L T)} {δ k p : ℝ}

theorem Menu.quadratic {B : Finset Frame} (m : Menu δ B)
    (hL : 3 ≤ L) (hT : 2 ≤ T) (hb : 0 ≤ b)
    (bound : exp (k - (s.card:ℝ) * exp (-(8*b))/(42*B.card)) ≤ p)
    (hf : Observable F) (hg : Observable G)
    (supp : ∀ U, k < hits y δ s U → F U = 0) (out : Exterior s G) :
    2 * wilsonExpect4 L T b (fun U => F U * G U) - wilsonExpect4 L T b (fun U => F U*F U)
      ≤ p * wilsonExpect4 L T b (fun U => G U*G U) := by
  have ht : Test b (fun U => G U * G U) :=
    ⟨fun _ => mul_self_nonneg _, (hg.mul hg).int b⟩
  have he : Exterior s (fun U => G U * G U) := fun x hx r U => by simp only [out x hx r U]
  have hw : 0 ≤ wilsonExpect4 L T b (fun U => G U * G U) :=
    mul_nonneg (inv_nonneg.mpr (wilsonPartition4_pos L T b).le)
      (integral_nonneg (fun U => mul_nonneg (mul_self_nonneg _) (exp_pos _).le))
  apply le_trans _ ((m.exterior y s hL hT hb k ht he).trans (mul_le_mul_of_nonneg_right bound hw))
  have h := ((Observable.const 2).mul (hf.mul hg)).sub (hf.mul hf)
  rw [← expect_mul,← expect_sub b ((Observable.const _).mul (hf.mul hg)) (hf.mul hf)]
  unfold wilsonExpect4
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (wilsonPartition4_pos L T b).le)
  refine integral_mono (h.int b) ?_ (fun U => ?_)
  · have hm := measurableSet_le (hits_meas y δ s) (measurable_const (a:=k))
    convert ht.2.indicator hm using 1
    funext U; simp [Set.indicator,ite_mul]
  · apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
    dsimp only
    split
    · nlinarith [sq_nonneg (F U - G U)]
    · rename_i hU
      rw [supp U (lt_of_not_ge hU)]
      ring_nf
      exact le_rfl

/-- This inequality applies even to signals with vanishing variance. -/
theorem Menu.correlation {B : Finset Frame} (m : Menu δ B)
    (hL : 3 ≤ L) (hT : 2 ≤ T) (hb : 0 ≤ b)
    (bound : exp (k - (s.card:ℝ) * exp (-(8*b))/(42*B.card)) ≤ p) (hp : p ≤ 1)
    (hf : Observable F) (hg : Observable G)
    (supp : ∀ U, k < hits y δ s U → F U = 0) (out : Exterior s G) :
    wilsonCov4 L T b F G ^ 2 ≤ p * wilsonCov4 L T b F F * wilsonCov4 L T b G G := by
  let c := wilsonExpect4 L T b F
  let z := wilsonExpect4 L T b G
  have quad (a : ℝ) :
      p * wilsonCov4 L T b G G * (a*a) +
        (-2 * wilsonCov4 L T b F G) * a + wilsonCov4 L T b F F ≥ 0 := by
    have ext : Exterior s (fun U => a * (G U - z) - (-c)) :=
      fun x hx r U => by simp only [out x hx r U]
    have h := m.quadratic hL hT hb bound hf
      (((Observable.const a).mul (hg.sub (.const z))).sub (.const (-c))) supp ext
    unfold z at h
    rw [shifted b hf hg,second b hg] at h
    have v : wilsonCov4 L T b F F = wilsonExpect4 L T b (fun U => F U * F U) - c*c := rfl
    have e : wilsonExpect4 L T b F = c := rfl
    rw [e] at h
    linarith only [h,v,mul_nonneg (sub_nonneg.mpr hp) (sq_nonneg c)]
  have hd := discrim_le_zero quad
  unfold discrim at hd
  linarith only [hd]

def OffTime (t : Fin T) (G : Config4 L T → ℝ) : Prop :=
  ∀ U V : Config4 L T, (∀ e : Link4 L T, e.1.2.2.2 ≠ t → U e = V e) → G U = G V

theorem OffTime.exterior {t : Fin T} (h : OffTime t G) : Exterior (slice L t) G := by
  intro x hx r U
  have xt : x.2.2.2 = t := by
    exact mem_singleton.mp (mem_product.mp (mem_product.mp (mem_product.mp hx).2).2).2
  apply h
  intro e he
  have out : e ∉ boundary x := by
    intro hm
    simp only [boundary,plaqLinks4,mem_insert,mem_singleton] at hm
    rcases hm with rfl|rfl|rfl|rfl <;> exact he xt
  rw [Pi.mul_apply, paint_outside r out,one_mul]

/-- At fixed precision, every bounded measurable signal supported on a
    slice with too few hits has vanishing maximal squared correlation with
    any bounded measurable function of all other time slices together.
    The bounds on the functions can depend arbitrarily on the cutoff. -/
theorem exclusion {D : ℕ → ℕ} (mono : StrictMono D) {β : ℕ → ℝ}
    (run : Tendsto (fun n => β n / log (D n:ℝ)) atTop (𝓝 slope))
    {c : ℝ} (hd : 0 < δ) (gap : 8*slope+c < 3) :
    ∀ᶠ n in atTop, ∀ {L T : ℕ} [NeZero L] [NeZero T], D n ≤ L → 2 ≤ T →
      ∀ (t : Fin T) (y : SU2) (F G : Config4 L T → ℝ), Observable F → Observable G →
      (∀ U, exp (c*log (D n:ℝ)) < hits y δ (slice L t) U → F U = 0) →
      OffTime t G →
      wilsonCov4 L T (β n) F G ^ 2 ≤ exp (-exp (c*log (D n:ℝ))) *
        wilsonCov4 L T (β n) F F * wilsonCov4 L T (β n) G G := by
  obtain ⟨B,m⟩ := menu hd
  filter_upwards [mono.tendsto_atTop.eventually (eventually_ge_atTop 3),
    m.enough mono run gap] with n hn h
  intro L T _ _ hL hT t y F G hf hg supp ext
  have pd : 0 < (D n:ℝ) := by exact_mod_cast (show 0 < D n by omega)
  have size : exp (3*log (D n:ℝ)) ≤ ((slice L t).card:ℝ) := by
    rw [slice_card,← Nat.cast_ofNat (n:=3),exp_natCast_mul,exp_log pd]
    exact_mod_cast Nat.pow_le_pow_left hL 3
  exact m.correlation (hn.trans hL) hT h.1 (h.2 _ size)
    (exp_le_one_iff.mpr (neg_nonpos.mpr (exp_pos _).le)) hf hg supp ext.exterior

end YMMassGap.Holonomy
