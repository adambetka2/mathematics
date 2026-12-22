module

public import MassGap.Bending.Difference

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Real Filter Topology
namespace YMMassGap.Bending.Return

open Difference
variable {S : Spectrum} {h p t B m : ℝ} {k : ℕ}

def time (t : ℝ) (i : ℕ) := (2:ℝ)^i*t

theorem next (t : ℝ) (i : ℕ) : time t (i+1) = 2*time t i := by
  rw [time,time,pow_succ',mul_assoc]

theorem grow (ht : 0 < t) : Tendsto (time t) atTop atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num)).atTop_mul_const ht

theorem early (ht : 0 ≤ t) (i : ℕ) : t ≤ time t i :=
  le_mul_of_one_le_left ht (one_le_pow₀ (by norm_num))

def Survives (F : ℝ → ℝ) (k : ℕ) (p t : ℝ) :=
  ∀ i : ℕ, let s := time t i
           p * F (2*s) ≤ s^k * F s ^ 2

def scaled (F : ℝ → ℝ) (k : ℕ) (B t : ℝ) := (2*t)^k * exp (t*B) * F t

theorem square {F : ℝ → ℝ} (ht : 0 < t) (hs : p * F (2*t) ≤ t^k * F t ^ 2) :
    p * scaled F k B (2*t) ≤ scaled F k B t ^ 2 := by
  have hh := mul_le_mul_of_nonneg_left hs (show 0 ≤ (2*(2*t))^k * exp (2*t*B) by positivity)
  unfold scaled
  rw [show 2*t*B = t*B+t*B by ring,exp_add,mul_pow, mul_pow] at hh
  rw [show 2*t*B = t*B+t*B by ring,exp_add,mul_pow, mul_pow]
  linarith only [hh]

theorem propagate {F : ℝ → ℝ} (ht : 0 < t) (hp : 0 < p) (hr : Survives F k p t)
    (hf : ∀ s, t ≤ s → 0 ≤ F s) (h₀ : scaled F k B t ≤ p) :
    ∀ i, scaled F k B (time t i) ≤ p := by
  intro i
  induction i with
  | zero => simpa [time] using h₀
  | succ i ih =>
    rw [next]
    have hs := ht.trans_le (early ht.le i)
    have h₁ := hf _ (early ht.le i)
    exact le_of_mul_le_mul_left ((square hs (B:=B) (hr i)).trans
      ((pow_le_pow_left₀ (show 0 ≤ scaled F k B (time t i) by unfold scaled;positivity)
        ih 2).trans_eq (sq p))) hp

theorem bound (hx : S.Excited) (hh : 0 < h) (hk : k ≠ 0) (ht : S.cut < t)
    (hp : 0 < p) (hr : Survives (D S h k) k p t) (hb : S.edge < B) :
    p < scaled (D S h k) k B t := by
  by_contra! hle
  have hn := S.cut_nonneg.trans_lt ht
  have hi := propagate hn hp hr (fun s hs => (pos S k hx hh (ht.trans_le hs)).le) hle
  obtain ⟨c,hc,h⟩ := Difference.floor S k hx hh hb
  have h₀ := grow hn
  have h₁ := ((tendsto_pow_atTop hk).comp
    (h₀.const_mul_atTop (show (0:ℝ) < 2 by norm_num))).atTop_mul_const hc
  obtain ⟨i,hs,hlarge⟩ := ((h₀.eventually (eventually_ge_atTop (S.cut+1))).and
    (h₁.eventually (eventually_gt_atTop p))).exists
  have hu := hn.trans_le (early hn.le i)
  apply (not_lt.mpr (hi i))
  refine lt_of_lt_of_le hlarge ?_
  have hw := mul_le_mul_of_nonneg_left (h _ hs)
    (show 0 ≤ (2*time t i)^k * exp (time t i*B) by positivity)
  rw [neg_mul,exp_neg] at hw
  change (2*time t i)^k * c ≤ _
  refine le_trans (le_of_eq ?_) hw
  field_simp

theorem lower (hx : S.Excited) (hh : 0 < h) (hk : k ≠ 0) (ht : S.cut < t)
    (hp : 0 < p) (hr : Survives (D S h k) k p t) :
    p ≤ scaled (D S h k) k S.edge t := by
  have hc : Continuous (fun x => scaled (D S h k) k x t) := by unfold scaled;fun_prop
  refine ge_of_tendsto (hc.continuousWithinAt (x:=S.edge) (s:=Ioi S.edge)).tendsto ?_
  filter_upwards [eventually_mem_nhdsWithin] with x hx' using (bound hx hh hk ht hp hr hx').le

theorem quantitative (hm : 0 ≤ m) (hw : Ward.Packets m S.edge)
    (hx : S.Excited) (hh : 0 < h) (hk : k ≠ 0) (ht : S.cut < t)
    (hp : 0 < p) (hr : Survives (D S h k) k p t) :
    log (p/((2*t)^k * D S h k t))/(2*t) ≤ m := by
  have hn := S.cut_nonneg.trans_lt ht
  have hd := pos S k hx hh ht
  rw [div_le_iff₀ (by positivity)]
  refine le_trans ?_ (show t*S.edge ≤ m*(2*t) by
    linarith only [mul_le_mul_of_nonneg_left (Ward.threshold hm hw) hn.le])
  rw [log_le_iff_le_exp (by positivity),div_le_iff₀ (by positivity)]
  exact (lower hx hh hk ht hp hr).trans_eq (by unfold scaled;ring)

theorem tail {F : ℝ → ℝ} (h : Survives F k p t) (j : ℕ) :
    Survives F k p (time t j) := by
  intro i
  rw [show time (time t j) i = time t (i+j) by unfold time;rw [pow_add,mul_assoc]]
  exact h (i+j)

theorem characterize (hx : S.Excited) (hh : 0 < h) (hk : k ≠ 0) (ht : S.cut < t) :
    (∃ p : ℝ, 0 < p ∧ Survives (D S h k) k p t) ↔
    (∃ c : ℝ, 0 < c ∧ ∀ i, let s := time t i
             c ≤ s^k * exp (s*S.edge) * D S h k s) := by
  have hn := (S.cut_nonneg.trans_lt ht).le
  constructor
  · rintro ⟨p,hp,hr⟩
    refine ⟨p/2^k,by positivity,fun i => ?_⟩
    have hu := lower hx hh hk (ht.trans_le (early hn i)) hp (tail hr i)
    unfold scaled at hu
    rw [mul_pow] at hu
    dsimp only
    rw [div_le_iff₀ (by positivity)]
    linarith only [hu]
  · rintro ⟨c,hc,he⟩
    refine ⟨c,hc,fun i => ?_⟩
    have hs := ht.trans_le (early hn i)
    have hl := S.cut_nonneg.trans_lt hs
    have h₀ := mul_le_mul (he i) (shifted S k hx hh hs)
      (pos S k hx hh (t:=2*time t i) (by linarith)).le (hc.le.trans (he i))
    refine le_trans h₀ ?_
    rw [neg_mul,exp_neg]
    apply le_of_eq
    field_simp

theorem edge_pos (hx : S.Excited) (hh : 0 < h) (hk : k ≠ 0) (ht : S.cut < t)
    (hp : 0 < p) (hr : Survives (D S h k) k p t) : 0 < S.edge := by
  by_contra! h
  have he := le_antisymm h S.nonneg
  obtain ⟨c,hc,hl⟩ := (characterize hx hh hk ht).mp ⟨p,hp,hr⟩
  have hz := (fades S k hx hh).comp (grow (S.cut_nonneg.trans_lt ht))
  refine hc.not_ge (ge_of_tendsto hz (Eventually.of_forall fun i => ?_))
  simpa only [he,mul_zero,exp_zero,mul_one,Function.comp_apply] using! hl i

theorem mass (hm : 0 ≤ m) (hw : Ward.Packets m S.edge)
    (hx : S.Excited) (hh : 0 < h) (hk : k ≠ 0) (ht : S.cut < t)
    (hp : 0 < p) (hr : Survives (D S h k) k p t) : 0 < m := by
  linarith only [edge_pos hx hh hk ht hp hr,Ward.threshold hm hw]

theorem obstruction (hx : S.Excited) (hh : 0 < h) (hk : k ≠ 0) (ht : S.cut < t)
    (hp : 0 < p) (he : S.edge = 0) :
    ∃ᶠ i in atTop, let s := time t i
      s^k * D S h k s ^ 2 < p * D S h k (2*s) := by
  by_contra hh'
  obtain ⟨j,hj⟩ := eventually_atTop.1 (not_frequently.1 hh')
  apply he.not_gt
  refine edge_pos hx hh hk (ht.trans_le (early (S.cut_nonneg.trans ht.le) j)) hp ?_
  intro i
  rw [show time (time t j) i = time t (i+j) by unfold time;rw [pow_add,mul_assoc]]
  exact le_of_not_gt (hj (i+j) (by omega))

end YMMassGap.Bending.Return
