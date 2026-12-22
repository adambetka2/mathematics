module

public import Gromov.Quantum.ThermalScale.Retention
public import Gromov.Quantum.ThermalScale.Multiplicity
public import Gromov.Quantum.ThermalScale.EightTwists
public import Gromov.Quantum.Thermal
public import Gromov.Quantum.ThermalSharp

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open YMMassGap MeasureTheory Filter Topology Set
namespace Gromov.Quantum.ThermalScale

open Real

def period (r : ℕ) := 2*(r+1)
def side (r : ℕ) := 3 * period r

instance side_nonzero (r : ℕ) : NeZero (side r) :=
  ⟨by unfold side period; omega⟩

def defect (r : ℕ) (b : ℝ) :=
  2*log (Z (side r) r b) - log (Z₂ (side r) r b)

def reading (r : ℕ) (b : ℝ) (f : Space (side r) → ℝ) :=
  weight (outside (side r)) (half (inside (side r) r) (action r) b) f

def pairing (r : ℕ) (f g : Space (side r) → ℝ) :=
  dot (outside (side r)) f g

attribute [local instance] haar_open

theorem wilson_scale (r : ℕ) :
    ∃ b > 0, defect r b = 1/1000 ∧
      ∃ f : Space (side r) → ℝ, Continuous f ∧ 0 < pairing r f f ∧
        exp (-(1/1000)) * Z (side r) r b * pairing r f f ≤ reading r b f ∧
        ∀ g : Space (side r) → ℝ, Continuous g → pairing r g g = 1 → pairing r f g = 0 →
          reading r b g ≤ (1 - exp (-(1/1000))) * Z (side r) r b := by
  obtain ⟨b,hb,hq⟩ := wilson_tune (side r) r (q := exp (-(1/1000)))
    (by linarith [add_one_le_exp (-(1/1000))]) (exp_lt_one_iff.mpr (by norm_num))
  refine ⟨b,hb,?_,band (action_cont r) hq⟩
  have hz := partition_pos (side r) r b
  rw [defect,hq,log_mul (exp_pos _).ne' (pow_pos hz _).ne',log_exp,log_pow]
  push_cast
  ring

theorem choose_scale : ∃ β : ℕ → ℝ, ∀ r, 0 < β r ∧ defect r (β r) = 1/1000 := by
  have h (r : ℕ) : ∃ b > 0, defect r b = 1/1000 := by
    obtain ⟨b,hb,he,_⟩ := wilson_scale r
    exact ⟨b,hb,he⟩
  exact Classical.axiomOfChoice h

def Matches (A : ℕ → ℕ → ℕ → ℕ → ℝ) (r : ℕ) (b : ℝ) : Prop :=
  ∃ c : ℝ,
    A (side r) (side r) (side r) (period r) = log (Z (side r) r b) + c ∧
    A (side r) (side r) (side r) (2*period r) = log (Z₂ (side r) r b) + 2*c

theorem all_larger {r : ℕ} (hr : 1 ≤ r) {b : ℝ} (tuned : defect r b = 1/1000)
    {A : ℕ → ℕ → ℕ → ℕ → ℝ} (H : Thermal.Tori A) (matchZ : Matches A r b)
    {n : ℕ} (hn : side r ≤ n) :
    (∀ i, H.r n n n i ^ period r ≤ 98/125) ∧
    exp (H.thermal n n n n) - 1 ≤ exp (-(log (125/98)) * n / (6 * period r)) := by
  obtain ⟨c,hs,hl⟩ := matchZ
  apply H.criterion (t := period r) (by unfold period; omega) hn
  unfold side at hs hl
  rw [hs,hl]
  unfold defect side at tuned
  linarith

theorem physical_floor {r : ℕ} (hr : 1 ≤ r) {b : ℝ} (tuned : defect r b = 1/1000)
    {A : ℕ → ℕ → ℕ → ℕ → ℝ} (H : Thermal.Tori A) (matchZ : Matches A r b)
    {n : ℕ} (hn : side r ≤ n) (i : ℕ) {τ m : ℝ} (hτ : 0 < τ)
    (rate : H.r n n n i ^ period r = exp (-τ*m)) :
    log (125/98) / τ ≤ m := by
  have h := (all_larger hr tuned H matchZ hn).1 i
  rw [rate] at h
  have he : exp (-τ*m) ≤ exp (-log (125/98)) := by
    rw [exp_neg, exp_log (by norm_num)]
    linarith
  rw [div_le_iff₀ hτ]
  linarith only [exp_le_exp.mp he]

theorem excited_weight {r : ℕ} (hr : 1 ≤ r) {b : ℝ} (tuned : defect r b = 1/1000)
    {A : ℕ → ℕ → ℕ → ℕ → ℝ} (H : Thermal.Tori A) (matchZ : Matches A r b) :
    1/2000 ≤ exp (H.thermal (side r) (side r) (side r) (period r)) - 1 := by
  have ht : 3 ≤ period r := by unfold period; omega
  have h := (H.box.partition ht (A (side r) (side r) (side r)) (H.c (side r) (side r) (side r))
    (fun s _ => by simp [Thermal.Tori.thermal,side])).2
  obtain ⟨c,hs,hl⟩ := matchZ
  rw [hs,hl] at h
  unfold defect at tuned
  change _ ≤ 2 * H.thermal (side r) (side r) (side r) (period r) at h
  linarith only [h, tuned, add_one_le_exp (H.thermal (side r) (side r) (side r) (period r))]

theorem one_survives {r : ℕ} (hr : 2 ≤ r) {b : ℝ} (tuned : defect r b = 1/1000)
    {A : ℕ → ℕ → ℕ → ℕ → ℝ} (H : Thermal.Tori A) (matchZ : Matches A r b)
    {M : ℝ} (hm : 0 < M)
    (halfBound : exp (H.thermal (side r) (side r) (side r) (r+1)) - 1 ≤ M) :
    ∃ i, 1/(4000*M) < H.r (side r) (side r) (side r) i ^ (r+1) := by
  have hs : 3 ≤ side r := by unfold side period; omega
  have h₁ := H.trace (side r) (side r) (side r) (r+1) hs hs hs (by omega)
  have h₂ := H.trace (side r) (side r) (side r) (period r) hs hs hs (by unfold period; omega)
  by_contra! h
  have upper := hasSum_le (fun i => show H.r (side r) (side r) (side r) i ^ period r ≤
      1/(4000*M) * H.r (side r) (side r) (side r) i ^ (r+1) from by
    rw [period,two_mul,pow_add]
    exact mul_le_mul_of_nonneg_right (h i) (pow_nonneg (H.ratios _ _ _ hs hs hs i).1 _))
    h₂ (h₁.mul_left (1/(4000*M)))
  have cmp := (excited_weight (by omega) tuned H matchZ).trans
    (upper.trans (mul_le_mul_of_nonneg_left halfBound (by positivity)))
  field_simp at cmp
  linarith

def later (A : ℕ → ℕ → ℕ → ℕ → ℝ) (r : ℕ) :=
  2 * A (side r) (side r) (side r) (2*period r) -
    A (side r) (side r) (side r) (2*(2*period r))

theorem later_cmp {r : ℕ} (hr : 1 ≤ r)
    {A : ℕ → ℕ → ℕ → ℕ → ℝ} (H : Thermal.Tori A) :
    let x := H.thermal (side r) (side r) (side r) (2*period r)
    x ≤ later A r ∧ later A r ≤ 2*x := by
  have hn : 3 ≤ side r := by unfold side period; omega
  have ht : 3 ≤ 2*period r := by unfold period; omega
  have ha := H.box.first (side r) (side r) hn hn
  have l := ha.pos (side r) (2*(2*period r)) hn (by omega)
  have u := ha.anti (side r) (2*period r) (2*(2*period r)) hn ht (by omega)
  dsimp only [Thermal.Tori.thermal,later] at *
  push_cast at *
  constructor <;> linarith only [l,u]

theorem later_lower {r : ℕ} (hr : 1 ≤ r)
    {R : ℕ → ℕ → ℕ → ℕ → ℝ} (H : Thermal.Tori R) (i : ℕ) :
    log (1+(H.r (side r) (side r) (side r) i ^ period r)^2) ≤ later R r := by
  have hn : 3 ≤ side r := by unfold side period; omega
  have h := H.term hn (show 3 ≤ 2*period r by unfold period; omega) i
  rw [Nat.mul_comm 2, pow_mul, Nat.mul_comm (period r)] at h
  have c := (later_cmp hr H).1
  apply le_trans _ c
  rw [Real.log_le_iff_le_exp (by positivity)]
  linarith only [h]

theorem total_bound {r : ℕ} (hr : 1 ≤ r) {b : ℝ} (tuned : defect r b = 1/1000)
    {A : ℕ → ℕ → ℕ → ℕ → ℝ} (H : Thermal.Tori A) (matchZ : Matches A r b) :
    exp (H.thermal (side r) (side r) (side r) (period r)) - 1 ≤ 1/999 := by
  have ht : 3 ≤ period r := by unfold period; omega
  have h := (H.box.partition ht (A (side r) (side r) (side r)) (H.c (side r) (side r) (side r))
    (fun s _ => by simp [Thermal.Tori.thermal,side])).1
  obtain ⟨c,hs,hl⟩ := matchZ
  rw [hs,hl] at h
  unfold defect at tuned
  let x := H.thermal (side r) (side r) (side r) (period r)
  have hx : x ≤ 1/1000 := h.trans (by linarith only [tuned])
  have he := add_one_le_exp (-x)
  rw [exp_neg] at he
  have hh := mul_le_mul_of_nonneg_right he (exp_pos x).le
  rw [inv_mul_cancel₀ (exp_pos x).ne'] at hh
  change exp x - 1 ≤ _
  linarith only [hh, mul_le_mul_of_nonneg_right hx (exp_pos x).le]

theorem later_witness {r : ℕ} (hr : 1 ≤ r) {b : ℝ} (tuned : defect r b = 1/1000)
    {A : ℕ → ℕ → ℕ → ℕ → ℝ} (H : Thermal.Tori A) (matchZ : Matches A r b)
    {δ : ℝ} (hd : 0 < δ) (meas : δ ≤ later A r) :
    ∃ i, 499*δ < H.r (side r) (side r) (side r) i ^ period r := by
  have hn : 3 ≤ side r := by unfold side period; omega
  have ht : 3 ≤ period r := by unfold period; omega
  have h₁ := H.trace (side r) (side r) (side r) (period r) hn hn hn ht
  have h₂ := H.trace (side r) (side r) (side r) (2*period r) hn hn hn (by omega)
  by_contra! h
  have hi := hasSum_le (fun i => show H.r (side r) (side r) (side r) i ^ (2*period r) ≤
      499*δ * H.r (side r) (side r) (side r) i ^ period r from by
    rw [two_mul,pow_add]
    exact mul_le_mul_of_nonneg_right (h i) (pow_nonneg (H.ratios _ _ _ hn hn hn i).1 _))
    h₂ (h₁.mul_left (499*δ))
  have bound := hi.trans (mul_le_mul_of_nonneg_left (total_bound hr tuned H matchZ) (by positivity))
  have ht₂ := meas.trans (later_cmp hr H).2
  change exp (H.thermal (side r) (side r) (side r) (2*period r)) - 1 ≤ _ at bound
  linarith only [ht₂,hd,bound,add_one_le_exp (H.thermal (side r) (side r) (side r) (2*period r))]

def blockCost (r : ℕ) (b l : ℝ) (u : Space (side r) → ℝ) :=
  cost (outside (side r)) (half (inside (side r) r) (action r) b) l u

theorem wilson_retention (r : ℕ) :
    ∃ b > 0, defect r b = 1/1000 ∧
      ∃ f : Space (side r) → ℝ, Continuous f ∧ 0 < pairing r f f ∧
      ∀ l : ℝ, exp (-(1/1000))*Z (side r) r b ≤ l →
      ∀ u v : Space (side r) → ℝ, Continuous u → Continuous v →
      pairing r f u = 0 → pairing r f v = 0 → pairing r u v = 0 →
      (1-(1/1997)^2) * blockCost r b l u ≤ blockCost r b l (fun z => u z + v z) := by
  obtain ⟨b,hb,hd,f,cf,pf,_,upper⟩ := wilson_scale r
  refine ⟨b,hb,hd,f,cf,pf,fun l hl u v cu cv ou ov uv => ?_⟩
  have hh := action_cont (n := side r) r
  have hq : (999:ℝ)/1000 ≤ exp (-(1/1000)) := by
    linarith [add_one_le_exp (-(1/1000))]
  have rate (g) (cg : Continuous g) (ng : pairing r g g = 1) (og : pairing r f g = 0) :
      999*reading r b g ≤ l := by
    linarith only [upper g cg ng og, hl, mul_le_mul_of_nonneg_right hq
      (partition_pos (side r) r b).le]
  apply retention (B := 999) (hh.half_cont continuous_const continuous_fst continuous_snd)
    cu cv uv (by norm_num) (by norm_num)
  refine rescale f rate _ (mix_cont cu cv _) ?_
  unfold pairing at ou ov
  rw [dot_mix cu cv cf, ou,ov]
  ring

theorem all_larger_sharp {r : ℕ} (hr : 1 ≤ r) {b : ℝ} (tuned : defect r b = 1/1000)
    {A : ℕ → ℕ → ℕ → ℕ → ℝ} (H : Thermal.Tori A) (matchZ : Matches A r b)
    {n : ℕ} (hn : side r ≤ n) :
    (∀ i, H.r n n n i ^ period r ≤ 32/125) ∧
    exp (H.thermal n n n n) - 1 ≤ exp (-(log (125/32)) * n / (6 * period r)) := by
  obtain ⟨c, hs, hl⟩ := matchZ
  apply H.criterion_sharp (t := period r) (by unfold period; omega) hn
  unfold side at hs hl
  rw [hs, hl]
  unfold defect side at tuned
  linarith

theorem physical_floor_sharp {r : ℕ} (hr : 1 ≤ r) {b : ℝ} (tuned : defect r b = 1/1000)
    {A : ℕ → ℕ → ℕ → ℕ → ℝ} (H : Thermal.Tori A) (matchZ : Matches A r b)
    {n : ℕ} (hn : side r ≤ n) (i : ℕ) {τ m : ℝ} (hτ : 0 < τ)
    (rate : H.r n n n i ^ period r = exp (-τ * m)) :
    log (125/32) / τ ≤ m := by
  have h := (all_larger_sharp hr tuned H matchZ hn).1 i
  rw [rate] at h
  have he : exp (-τ * m) ≤ exp (-log (125/32)) := by
    rw [exp_neg, exp_log (by norm_num)]
    linarith
  rw [div_le_iff₀ hτ]
  linarith only [exp_le_exp.mp he]

theorem wilson_scale_wide (r : ℕ) :
    ∃ b > 0, defect r b = 1/300 := by
  obtain ⟨b, hb, hq⟩ := wilson_tune_sharp (side r) r (q := exp (-(1/300)))
    (by linarith [add_one_le_exp (-(1/300))]) (exp_lt_one_iff.mpr (by norm_num))
  refine ⟨b, hb, ?_⟩
  have hz := partition_pos (side r) r b
  rw [defect, hq, log_mul (exp_pos _).ne' (pow_pos hz _).ne', log_exp, log_pow]
  push_cast
  ring

theorem all_larger_wide {r : ℕ} (hr : 1 ≤ r) {b : ℝ} (tuned : defect r b = 1/300)
    {A : ℕ → ℕ → ℕ → ℕ → ℝ} (H : Thermal.Tori A) (matchZ : Matches A r b)
    {n : ℕ} (hn : side r ≤ n) :
    (∀ i, H.r n n n i ^ period r ≤ 289/300) ∧
    exp (H.thermal n n n n) - 1 ≤ exp (-(log (300/289)) * n / (6 * period r)) := by
  obtain ⟨c, hs, hl⟩ := matchZ
  apply H.criterion_wide (t := period r) (by unfold period; omega) hn
  unfold side at hs hl
  rw [hs, hl]
  unfold defect side at tuned
  linarith

end Gromov.Quantum.ThermalScale
