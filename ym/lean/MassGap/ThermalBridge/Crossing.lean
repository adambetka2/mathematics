module

public import MassGap.ThermalBridge.Wilson
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open Real Set Gromov.Quantum.Thermal
namespace YMMassGap.ThermalBridge.Wilson

def low : ℝ := 27/50000
def high : ℝ := 3/2000

def score (p : ℝ) := -log (-log (400*p))

theorem width : score high - score low = log 3 := by
  have hp : 0 < -log (3/5) := neg_pos.mpr (log_neg (by norm_num) (by norm_num))
  unfold score high low
  rw [show (400:ℝ)*(3/2000) = 3/5 by norm_num,
    show (400:ℝ)*(27/50000) = (3/5)^3 by norm_num,
    log_pow, ← mul_neg, log_mul (by norm_num) hp.ne']
  norm_num

def Bound (n : ℕ) (b : ℝ) (v : ℝ → ℝ) :=
  ∀ x ∈ Ioo (0:ℝ) b, P n x ∈ Ioo low high →
    response n x ≤ v x * (P n x * (-log (400 * P n x)))

theorem score_deriv {n : ℕ} {x : ℝ} (h : P n x ∈ Icc low high) :
    HasDerivAt (fun z => score (P n z))
      (response n x / (P n x * (-log (400*P n x)))) x := by
  have hp : 0 < P n x := lt_of_lt_of_le (by unfold low;norm_num) h.1
  have hl : log (400*P n x) < 0 :=
    log_neg (by positivity) (by linarith only [show P n x ≤ 3/2000 from h.2])
  have hd := (((((P_deriv n x).const_mul 400).log (by positivity)).neg).log
    (neg_pos.mpr hl).ne').neg
  convert hd using 1
  · rfl
  · simp only [Pi.neg_apply]
    field_simp

theorem passage {low high a b : ℝ} (h : low < high)
     {f : ℝ → ℝ} (hf : Continuous f) (hab : a ≤ b)
    (ha : f a < low) (hb : high ≤ f b) :
    ∃ l r, a < l ∧ l < r ∧ r ≤ b ∧ f l = low ∧ f r = high ∧
      ∀ x ∈ Ioo l r, f x ∈ Ioo low high := by
  have s : IsCompact (Icc a b ∩ f ⁻¹' {high}) :=
    isCompact_Icc.inter_right (isClosed_singleton.preimage hf)
  obtain ⟨z,hz,hfz⟩ := intermediate_value_Icc hab hf.continuousOn ⟨(ha.trans h).le,hb⟩
  obtain ⟨r,⟨⟨har,hrb⟩,hr⟩,hrmin⟩ := s.exists_isLeast ⟨z,hz,hfz⟩
  change f r = high at hr
  have v : IsCompact (Icc a r ∩ f ⁻¹' {low}) :=
    isCompact_Icc.inter_right (isClosed_singleton.preimage hf)
  obtain ⟨y,hy,hfy⟩ := intermediate_value_Icc har hf.continuousOn ⟨ha.le,h.le.trans_eq hr.symm⟩
  obtain ⟨l,⟨⟨hal,hlr⟩,hl⟩,hlmax⟩ := v.exists_isGreatest ⟨y,hy,hfy⟩
  change f l = low at hl
  have al : a < l := hal.lt_of_ne (by rintro rfl; linarith)
  have lr : l < r := hlr.lt_of_ne (by rintro rfl; linarith)
  refine ⟨l,r,al,lr,hrb,hl,hr,?_⟩
  rintro x ⟨hlx,hxr⟩
  constructor
  · by_contra! hxl
    obtain ⟨u,⟨hxu,hur⟩,hu⟩ := intermediate_value_Icc hxr.le hf.continuousOn
      ⟨hxl,h.le.trans_eq hr.symm⟩
    exact (hlx.trans_le hxu).not_ge (hlmax (show u ∈ Icc a r ∩ f ⁻¹' {low} from
      ⟨⟨hal.trans (hlx.le.trans hxu),hur⟩,hu⟩))
  · by_contra! hxh
    obtain ⟨u,⟨hau,hux⟩,hu⟩ := intermediate_value_Icc (hal.trans hlx.le) hf.continuousOn
      ⟨(ha.trans h).le,hxh⟩
    exact (hux.trans_lt hxr).not_ge (hrmin (show u ∈ Icc a b ∩ f ⁻¹' {high} from
      ⟨⟨hau,hux.trans (hxr.le.trans hrb)⟩,hu⟩))

variable {Φ v : ℝ → ℝ} {a b d : ℝ} {n : ℕ}

theorem gain_of_deriv {lo hi : ℝ} (h : lo < hi) {F G : ℝ → ℝ}
    (hd : ∀ x, HasDerivAt Φ (v x) x) (hm : MonotoneOn Φ (Icc 0 b))
    (hf : ∀ x, P n x ∈ Icc lo hi → HasDerivAt (fun z => F (P n z)) (G x) x)
    (hv : ∀ x ∈ Ioo (0:ℝ) b, P n x ∈ Ioo lo hi → G x ≤ v x)
    (ha : 0 ≤ a) (had : a ≤ d) (hb : d ≤ b)
    (pa : P n a < lo) (pd : hi ≤ P n d) :
    F hi - F lo ≤ Φ d - Φ a := by
  obtain ⟨l,r,hal,hlr,hrd,hl,hr,hw⟩ :=
    passage h (continuous_iff_continuousAt.mpr fun x => (P_deriv n x).continuousAt) had pa pd
  let f (z : ℝ) := Φ z - F (P n z)
  let g (z : ℝ) := v z - G z
  have deriv (x : ℝ) (hx : x ∈ Icc l r) : HasDerivAt f (g x) x := by
    refine (hd x).sub (hf x ?_)
    rcases hx.1.eq_or_lt with he|he
    · rw [←he,hl]; exact ⟨le_rfl,h.le⟩
    rcases hx.2.eq_or_lt with h'|h'
    · rw [h',hr]; exact ⟨h.le,le_rfl⟩
    exact Ioo_subset_Icc_self (hw x ⟨he,h'⟩)
  obtain ⟨x,hx,hg⟩ := exists_hasDerivAt_eq_slope f g hlr
    (fun z hz => (deriv z hz).continuousAt.continuousWithinAt)
    (fun z hz => deriv z (Ioo_subset_Icc_self hz))
  have hg₀ : 0 ≤ g x := sub_nonneg.mpr
    (hv x ⟨ha.trans_lt (hal.trans hx.1),hx.2.trans_le (hrd.trans hb)⟩ (hw x hx))
  rw [hg] at hg₀
  have hu := (le_div_iff₀ (sub_pos.mpr hlr)).mp hg₀
  rw [zero_mul] at hu
  unfold f at hu
  rw [hl,hr] at hu
  have ma := hm (show a ∈ Icc (0:ℝ) b from ⟨ha,had.trans hb⟩)
    ⟨ha.trans hal.le,hlr.le.trans (hrd.trans hb)⟩ hal.le
  have md := hm (show r ∈ Icc (0:ℝ) b from ⟨ha.trans (hal.le.trans hlr.le),hrd.trans hb⟩)
    ⟨ha.trans had,hb⟩ hrd
  linarith only [hu,ma,md]

theorem gain (hd : ∀ x, HasDerivAt Φ (v x) x) (hm : MonotoneOn Φ (Icc 0 b))
    (hv : Bound n b v) (ha : 0 ≤ a) (had : a ≤ d) (hb : d ≤ b)
    (pa : P n a < low) (pd : high ≤ P n d) :
    log 3 ≤ Φ d - Φ a := by
  rw [← width]
  refine gain_of_deriv (by unfold low high;norm_num) hd hm (fun _ => score_deriv)
    ?_ ha had hb pa pd
  intro x hx hw
  have pos : 0 < P n x := lt_trans (by unfold low;norm_num) hw.1
  have neg : log (400*P n x) < 0 := log_neg (by positivity)
    (by linarith only [show P n x < 3/2000 from hw.2])
  exact (div_le_iff₀ (mul_pos pos (neg_pos.mpr neg))).mpr (hv x hx hw)

def Law (k : ℕ) (u : ℝ) :=
  ∃ Z : Table, Nonempty (Tori Z) ∧ Matches Z k u

theorem drop {k t : ℕ} (ht : 3 ≤ t) (h : Law k a) (hp : P (k*t) a ≤ high) :
    P (k*(3*t)) a ≤ 1/2000 := by
  obtain ⟨Z,⟨H⟩,hZ⟩ := h
  rw [←matches_pressure hZ (show 3 ≤ 3*t by omega)]
  apply reserve H ht
  rw [matches_pressure hZ ht]
  exact hp

theorem crossing {k t j : ℕ} (ht : 3 ≤ t)
    (hd : ∀ x, HasDerivAt Φ (v x) x) (hm : MonotoneOn Φ (Icc 0 b))
    (law : ∀ u ∈ Ioo (0:ℝ) b, Law k u)
    (hv : ∀ i ≤ j, Bound (k*(3^i*t)) b v)
    (h₀ : 0 ≤ d) (hb : d ≤ b) (bad : high ≤ P (k*(3^j*t)) d) :
    (j+1:ℝ) * log 3 ≤ Φ d - Φ 0 := by
  induction j generalizing d with
  | zero =>
    have hp := gain hd hm (hv 0 le_rfl) le_rfl h₀ hb (by rw [zero];unfold low;norm_num) bad
    simpa using hp
  | succ j ih =>
    let m := k*(3^(j+1)*t)
    have h₁ : 0 < d := h₀.lt_of_ne (by rintro rfl;rw [zero] at bad;unfold high at bad;norm_num at bad)
    obtain ⟨u,⟨hu₀,hud⟩,hu⟩ := intermediate_value_Ioo h₁.le
      (show ContinuousOn (P m) (Icc 0 d) from fun z _ =>
        (P_deriv m z).continuousAt.continuousWithinAt)
      (show (13:ℝ)/25000 ∈ Ioo (P m 0) (P m d) from
        ⟨by rw [zero];norm_num,lt_of_lt_of_le (by unfold high; norm_num) bad⟩)
    have prev : high ≤ P (k*(3^j*t)) u := by
      by_contra! hprev
      have ht' : 3 ≤ 3^j*t := ht.trans (Nat.le_mul_of_pos_left _ (by positivity))
      have h := drop ht' (law u ⟨hu₀,hud.trans_le hb⟩) hprev.le
      unfold m at hu
      rw [pow_succ',mul_assoc] at hu
      linarith only [hu,h]
    have first := ih (fun i hi => hv i (by omega)) hu₀.le (hud.le.trans hb) prev
    have last := gain hd hm (hv _ le_rfl) hu₀.le hud.le hb (by
      change P m u < low
      rw [hu];unfold low;norm_num) bad
    push_cast
    linarith only [first,last]

theorem safe {k t j : ℕ} (ht : 3 ≤ t) (hb : 0 ≤ b)
    (hd : ∀ x, HasDerivAt Φ (v x) x) (hm : MonotoneOn Φ (Icc 0 b))
    (law : ∀ u ∈ Ioo (0:ℝ) b, Law k u)
    (hv : ∀ i ≤ j, Bound (k*(3^i*t)) b v)
    (budget : Φ b - Φ 0 < (j+1:ℝ) * log 3) :
    P (k*(3^j*t)) b < high :=
  lt_of_not_ge fun bad => budget.not_ge (crossing ht hd hm law hv hb le_rfl bad)

end YMMassGap.ThermalBridge.Wilson
