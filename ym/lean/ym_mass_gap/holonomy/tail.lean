module

public import ym_mass_gap.holonomy.count
public import ym_mass_gap.holonomy.running

/-! The volume in a single spatial slice beats the action cost at the
fundamental SU(2) running slope, however narrow the fixed target interval. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
open Real YMMassGap.SU2 Finset MeasureTheory Filter Topology
namespace YMMassGap.Holonomy

variable {L T : ℕ} [NeZero L] [NeZero T]
variable (y : SU2) (ε : ℝ) (s : Finset (Site4 L T)) (β : ℝ)

theorem Menu.laplace {δ : ℝ} {B : Finset Frame} (m : Menu δ B)
    (hL : 3 ≤ L) (hT : 2 ≤ T) {b : ℝ} (hb : 0 ≤ b)
    {F : Config4 L T → ℝ} (hf : Test b F) (ext : Exterior s F) :
    average y δ s b F ≤ exp (-((s.card:ℝ) * exp (-(8*b))/(42*B.card))) * wilsonExpect4 L T b F := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h|⟨x,hx⟩
    · simp [h,average,penalty,hits]
    have sub : remove x s ⊂ s :=
      ⟨filter_subset _ _,fun h => (show x ∉ remove x s by simp [remove,patch]) (h hx)⟩
    have cp := m.card_pos
    have hc : (s.card:ℝ) ≤ (remove x s).card + (21:ℝ) := by exact_mod_cast remove_size x s
    apply (m.step y s hL hT hb hx hf ext).trans
    have h : 1 - exp (-(8*b))/(2*B.card) ≤ exp (-(exp (-(8*b))/(2*B.card))) := by
      linarith only [add_one_le_exp (-(exp (-(8*b))/(2*B.card)))]
    have e : Exterior (remove x s) F := fun z hz => ext z (sub.1 hz)
    refine (mul_le_mul h (ih _ sub e) (average_nn _ _ _ hf) (exp_pos _).le).trans ?_
    rw [← mul_assoc,← exp_add]
    have w : 0 ≤ wilsonExpect4 L T b F :=
      mul_nonneg (inv_nonneg.mpr (wilsonPartition4_pos L T b).le)
        (integral_nonneg (fun U => mul_nonneg (hf.1 U) (exp_pos _).le))
    apply mul_le_mul_of_nonneg_right _ w
    rw [exp_le_exp]
    field_simp
    linarith only [mul_le_mul_of_nonneg_right hc (exp_pos (-(8*b))).le,hc]

def few (k : ℝ) : ℝ :=
  wilsonExpect4 L T β (fun U => if hits y ε s U ≤ k then 1 else 0)

theorem few_nn (k : ℝ) : 0 ≤ few y ε s β k := by
  refine mul_nonneg (inv_nonneg.mpr (wilsonPartition4_pos L T β).le)
    (integral_nonneg (fun _ => mul_nonneg ?_ (exp_pos _).le))
  dsimp only
  split <;> norm_num

theorem Menu.exterior {δ : ℝ} {B : Finset Frame} (m : Menu δ B)
    (hL : 3 ≤ L) (hT : 2 ≤ T) {b : ℝ} (hb : 0 ≤ b) (k : ℝ)
    {F : Config4 L T → ℝ} (hf : Test b F) (ext : Exterior s F) :
    wilsonExpect4 L T b (fun U => if hits y δ s U ≤ k then F U else 0) ≤
      exp (k - (s.card:ℝ) * exp (-(8*b))/(42*B.card)) * wilsonExpect4 L T b F := by
  rw [sub_eq_add_neg, exp_add,mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (m.laplace y s hL hT hb hf ext) (exp_pos k).le)
  unfold average wilsonExpect4
  rw [mul_left_comm (exp k)]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (wilsonPartition4_pos L T b).le)
  rw [← integral_const_mul]
  have hi := (hf.int y δ s).const_mul (exp k)
  have hm := measurableSet_le (hits_meas y δ s) (measurable_const (a:=k))
  simp only [mul_assoc]
  refine integral_mono ?_ hi ?_
  · convert hf.2.indicator hm using 1
    funext U; simp [Set.indicator,ite_mul]
  intro U
  dsimp only [tilted,penalty]
  rw [← mul_assoc,← mul_assoc,mul_right_comm (exp k),← exp_add]
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  split
  · exact le_mul_of_one_le_left (hf.1 U) (one_le_exp_iff.mpr (by linarith))
  · exact mul_nonneg (exp_pos _).le (hf.1 U)

theorem Menu.few_le {δ : ℝ} {B : Finset Frame} (m : Menu δ B)
    (hL : 3 ≤ L) (hT : 2 ≤ T) {b : ℝ} (hb : 0 ≤ b) (k : ℝ) :
    few y δ s b k ≤ exp (k - (s.card:ℝ) * exp (-(8*b))/(42*B.card)) := by
  have one : wilsonExpect4 L T b (fun _ => 1) = 1 := by
    simp only [wilsonExpect4,one_mul]
    exact inv_mul_cancel₀ (wilsonPartition4_pos L T b).ne'
  simpa only [one,mul_one,few] using m.exterior y s hL hT hb k (one_test b) (fun _ _ _ _ => rfl)

def slice (L : ℕ) {T : ℕ} (t : Fin T) : Finset (Site4 L T) :=
  Finset.univ ×ˢ (Finset.univ ×ˢ (Finset.univ ×ˢ {t}))

omit [NeZero L] [NeZero T] in
theorem slice_card (t : Fin T) : (slice L t).card = L^3 := by
  simp [slice]; ring


/-- The estimate is uniform over all qualifying sets and targets for the same
    fixed interval radius. The lattice sides need not be equal. -/
theorem Menu.enough {δ : ℝ} {B : Finset Frame} (m : Menu δ B) {D : ℕ → ℕ} (mono : StrictMono D) {b : ℕ → ℝ}
    (run : Tendsto (fun n => b n / log (D n:ℝ)) atTop (𝓝 slope))
    {p c : ℝ} (hp : 8*slope+c < p) :
    ∀ᶠ n in atTop, 0 ≤ b n ∧ ∀ z : ℝ, exp (p*log (D n:ℝ)) ≤ z →
      exp (exp (c*log (D n:ℝ)) - z * exp (-(8*b n))/(42*B.card)) ≤
        exp (-exp (c*log (D n:ℝ))) := by
  have pos := m.card_pos
  let r := (p-c-8*slope)/2
  have pr : 0 < r := by unfold r; linarith
  have less : slope < (p-c-r)/8 := by unfold r; linarith
  have ps : 0 < slope := lt_trans (by norm_num) slope_bounds.1
  have den : Tendsto (fun n => (D n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp mono.tendsto_atTop
  have growth : Tendsto (fun n => exp (r*log (D n:ℝ))) atTop atTop :=
    tendsto_exp_atTop.comp ((tendsto_log_atTop.comp den).const_mul_atTop pr)
  filter_upwards [den.eventually (eventually_gt_atTop 1),run.eventually (lt_mem_nhds ps),
    run.eventually (gt_mem_nhds less),growth.eventually (eventually_ge_atTop (84*(B.card:ℝ)))]
    with n hn lo hi gr
  have hl := log_pos hn
  have hb : 0 ≤ b n := le_of_lt (by simpa using (lt_div_iff₀ hl).mp lo)
  have he : b n < (p-c-r)/8 * log (D n:ℝ) := (div_lt_iff₀ hl).mp hi
  refine ⟨hb,fun z hs => ?_⟩
  rw [exp_le_exp]
  have main : 2*exp (c*log (D n:ℝ)) ≤ z * exp (-(8*b n))/(42*B.card) := by
    rw [le_div_iff₀ (by positivity)]
    calc
      _ = 84 * B.card * exp (c*log (D n:ℝ)) := by ring
      _ ≤ exp (r*log (D n:ℝ))*exp (c*log (D n:ℝ)) :=
        mul_le_mul_of_nonneg_right gr (exp_pos _).le
      _ ≤ exp (p*log (D n:ℝ)) * exp (-(8*b n)) := by
        rw [← exp_add,← exp_add,exp_le_exp]; linarith only [he]
      _ ≤ _ := mul_le_mul_of_nonneg_right hs (exp_pos _).le
  linarith only [main]

/-- The estimate is uniform over all qualifying sets and targets for the same
    fixed interval radius. The lattice sides need not be equal. -/
theorem abundant {D : ℕ → ℕ} (mono : StrictMono D) {b : ℕ → ℝ}
    (run : Tendsto (fun n => b n / log (D n:ℝ)) atTop (𝓝 slope))
    {δ p c : ℝ} (hd : 0 < δ) (hp : 8*slope+c < p) :
    ∀ᶠ n in atTop, ∀ {L T : ℕ} [NeZero L] [NeZero T], 3 ≤ L → 2 ≤ T →
      ∀ (s : Finset (Site4 L T)), exp (p*log (D n:ℝ)) ≤ s.card → ∀ y : SU2,
      few y δ s (b n) (exp (c*log (D n:ℝ))) ≤ exp (-exp (c*log (D n:ℝ))) := by
  obtain ⟨B,m⟩ := menu hd
  filter_upwards [m.enough mono run hp] with n hn
  intro L T _ _ hL hT s hs y
  exact (m.few_le y s hL hT hn.1 _).trans (hn.2 _ hs)

theorem slice_limit {D L T : ℕ → ℕ} [∀ n, NeZero (L n)] [∀ n, NeZero (T n)]
    (mono : StrictMono D) {b : ℕ → ℝ}
    (run : Tendsto (fun n => b n / log (D n:ℝ)) atTop (𝓝 slope))
    (space : ∀ᶠ n in atTop, D n ≤ L n) (time : ∀ᶠ n in atTop, 2 ≤ T n)
    (t : ∀ n, Fin (T n)) (target : ℕ → SU2)
    {δ c : ℝ} (hd : 0 < δ) (hc : 0 < c) (gap : 8*slope+c < 3) :
    Tendsto (fun n => few (target n) δ (slice (L n) (t n)) (b n) (exp (c*log (D n:ℝ))))
      atTop (𝓝 0) := by
  have den : Tendsto (fun n => (D n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp mono.tendsto_atTop
  have growth : Tendsto (fun n => exp (c*log (D n:ℝ))) atTop atTop :=
    tendsto_exp_atTop.comp ((tendsto_log_atTop.comp den).const_mul_atTop hc)
  refine squeeze_zero' (Eventually.of_forall (fun n => few_nn _ _ _ _ _)) ?_
    (tendsto_exp_neg_atTop_nhds_zero.comp growth)
  filter_upwards [mono.tendsto_atTop.eventually (eventually_ge_atTop 3),space,time,
    abundant mono run hd gap] with n hn hs ht ha
  apply ha (hn.trans hs) ht
  have pd : 0 < (D n:ℝ) := by exact_mod_cast (show 0 < D n by omega)
  rw [slice_card,← Nat.cast_ofNat (n:=3),exp_natCast_mul,exp_log pd]
  exact_mod_cast Nat.pow_le_pow_left hs 3

theorem admissible_exponent : ∃ c : ℝ, 0 < c ∧ 8*slope+c < 3 :=
  ⟨(3-8*slope)/2,by linarith [slope_bounds.2],by linarith [slope_bounds.2]⟩

end YMMassGap.Holonomy
