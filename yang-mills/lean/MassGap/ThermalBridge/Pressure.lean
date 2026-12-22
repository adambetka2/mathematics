module

public import MassGap.ThermalBridge.Defect

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
open Real Gromov.Quantum.Thermal
namespace YMMassGap.ThermalBridge

def cube (Z : Table) (t : ℕ) := Z t t t t

def pressure (Z : Table) (t : ℕ) := 81 * cube Z t - cube Z (3*t)

def stretch (Z : Table) (a b c t : ℕ) := 3 * Z a b c t - Z a b c (3*t)

variable {Z : Table} (H : Tori Z) {t a b c : ℕ}

theorem stretch_eq (a b c t : ℕ) :
    stretch Z a b c t = 3 * H.thermal a b c t - H.thermal a b c (3*t) := by
  unfold stretch Tori.thermal
  push_cast
  ring

theorem stretch_bounds (ha : 3 ≤ a) (hb : 3 ≤ b) (hc : 3 ≤ c) (ht : 3 ≤ t) :
    2 * H.thermal a b c t ≤ stretch Z a b c t ∧
    stretch Z a b c t ≤ 3 * H.thermal a b c t := by
  rw [stretch_eq H]
  have s := H.box.first b c hb hc
  constructor
  · linarith only [s.anti a t (3*t) ha ht (by omega)]
  · linarith only [s.pos a (3*t) ha (by omega)]

include H in
theorem telescope (ht : 3 ≤ t) :
    pressure Z t = 27 * stretch Z t t t t +
      9 * stretch Z (3*t) t t t + 3 * stretch Z (3*t) (3*t) t t +
      stretch Z (3*t) (3*t) (3*t) t := by
  have hn : 3 ≤ 3*t := by omega
  unfold pressure cube stretch
  rw [(H.axes t t t (3*t) ht ht ht hn).1,
    (H.axes (3*t) t t (3*t) hn ht ht hn).2.1,
    (H.axes (3*t) (3*t) t (3*t) hn hn ht hn).2.2]
  ring

include H in
theorem pressure_controls (ht : 3 ≤ t) :
    3 * defect Z t ≤ 2 * pressure Z t := by
  have hn : 3 ≤ 3*t := by omega
  have pos (i j k : ℕ) (hi : 3 ≤ i) (hj : 3 ≤ j) (hk : 3 ≤ k) :
      0 ≤ stretch Z i j k t :=
    (mul_nonneg (by norm_num) ((H.box.first j k hj hk).pos i t hi ht)).trans
      (stretch_bounds H hi hj hk ht).1
  have s := H.box.first (3*t) (3*t) hn hn
  have hm := s.anti (3*t) (2*t) (3*t) hn (by omega) (by omega)
  have hp := s.pos (3*t) (2*t) hn (by omega)
  rw [telescope H ht,stretch_eq H (3*t) (3*t) (3*t)]
  unfold defect
  simp only [Tori.thermal,Nat.cast_mul,Nat.cast_ofNat] at hm hp ⊢
  linarith only [hm,hp,pos t t t ht ht ht,pos (3*t) t t hn ht ht,pos (3*t) (3*t) t hn hn ht]

include H in
theorem symmetric_standard (ht : 2000 ≤ t) (small : pressure Z t ≤ 3/100) :
    defect Z (148*t) ≤ 1/1000 :=
  standard H ht (by linarith only [small,pressure_controls H (t:=t) (by omega)])

theorem cool (ha : 3 ≤ a) (hb : 3 ≤ b) (hc : 3 ≤ c) (ht : 3 ≤ t)
    {u : ℝ} (hu : 0 ≤ u) (hs : H.thermal a b c t ≤ u/(1+u)) :
    H.thermal a b c (3*t) ≤ u^3 := by
  have he : exp (H.thermal a b c t) - 1 ≤ u := by
    have e := add_one_le_exp (-(H.thermal a b c t))
    rw [exp_neg] at e
    have h := mul_le_mul_of_nonneg_right e (exp_pos (H.thermal a b c t)).le
    rw [inv_mul_cancel₀ (exp_pos _).ne'] at h
    have hs' := (le_div_iff₀ (by positivity : 0 < 1+u)).mp hs
    linarith only [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 1+u),
      mul_le_mul_of_nonneg_right hs' (exp_pos (H.thermal a b c t)).le]
  have s := H.trace a b c t ha hb hc ht
  have pos (i : ℕ) := pow_nonneg (H.ratios a b c ha hb hc i).1 t
  have term (i : ℕ) : H.r a b c i ^ t ≤ u :=
    ((s.summable.le_tsum i (fun j _ => pos j)).trans_eq s.tsum_eq).trans he
  have h : exp (H.thermal a b c (3*t)) - 1 ≤ u^2 * (exp (H.thermal a b c t)-1) := by
    refine hasSum_le ?_ (H.trace a b c (3*t) ha hb hc (by omega)) (s.mul_left _)
    intro i
    rw [mul_comm 3, pow_mul,pow_succ]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (pos i) (term i) 2) (pos i)
  linarith only [h,add_one_le_exp (H.thermal a b c (3*t)),mul_le_mul_of_nonneg_left he (sq_nonneg u)]

private theorem grow {X : ℕ → ℕ → ℝ} (h : Slice X) (ht : 3 ≤ t) :
    X (3*(3*t)) t ≤ 9/2 * X (3*t) t := by
  have he := h.grow (p:=3*t) (a:=3*(3*t)) ht (by omega) (by omega)
  push_cast at he
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < t by exact_mod_cast (show 0 < t by omega))
  linarith only [he]

theorem symmetric_of_seed (ht : 3 ≤ t) (small : seed H.thermal t ≤ 1/1900) :
    pressure Z (3*t) ≤ 1/2000 := by
  have hn : 3 ≤ 3*t := by omega
  have hm : 3 ≤ 3*(3*t) := by omega
  have e₁ := grow (H.box.first _ _ hn hn) ht
  have e₂ := grow (H.box.second _ _ hm hn) ht
  have e₃ := grow (H.box.third _ _ hm hm) ht
  unfold seed at small
  have a₀ := cool H hn hn hn ht (u:=1/1800) (by norm_num) (by linarith only [small])
  have a₁ := cool H hm hn hn ht (u:=1/400) (by norm_num) (by linarith only [small,e₁])
  have a₂ := cool H hm hm hn ht (u:=1/90) (by norm_num) (by linarith only [small,e₁,e₂])
  have a₃ := cool H hm hm hm ht (u:=1/19) (by norm_num) (by linarith only [small,e₁,e₂,e₃])
  rw [telescope H hn]
  linarith only [a₀,a₁,a₂,a₃,(stretch_bounds H hn hn hn hn).2,(stretch_bounds H hm hn hn hn).2,
    (stretch_bounds H hm hm hn hn).2,(stretch_bounds H hm hm hm hn).2]

include H in
theorem symmetric_of_standard (ht : 3 ≤ t) (small : defect Z t ≤ 1/1000) :
    pressure Z (3*t) ≤ 1/2000 := by
  have hb : exp (defect Z t) - 1 ≤ 1/990 := by
    refine sub_le_iff_le_add.mpr ((exp_monotone small).trans ?_)
    refine (exp_bound' (x := 1/1000) (by norm_num) (by norm_num) (n:=3) (by norm_num)).trans ?_
    norm_num [Finset.sum_range_succ,Nat.factorial]
  have ha : 0 ≤ excess H t :=
    sub_nonneg.mpr (one_le_exp_iff.mpr (H.box.nonneg ht))
  have hs : excess H t ≤ 1/990 :=
    (sub_le_sub (exp_monotone (partition H ht).1) (le_refl 1)).trans hb
  have hc := (purity H ht).trans (mul_le_mul_of_nonneg_right hb (by positivity))
  apply symmetric_of_seed H ht
  have hx : seed H.thermal t ≤ excess H t := by
    unfold excess
    linarith only [add_one_le_exp (seed H.thermal t)]
  linarith only [hx,hc,pow_le_pow_left₀ ha hs 2]

include H in
theorem test (ht : 3 ≤ t) (small : pressure Z t ≤ 3/2000) :
    defect Z t ≤ 1/1000 := by
  linarith only [pressure_controls H ht,small]

include H in

theorem reserve (ht : 3 ≤ t) (small : pressure Z t ≤ 3/2000) :
    pressure Z (3*t) ≤ 1/2000 :=
  symmetric_of_standard H ht (test H ht small)

end YMMassGap.ThermalBridge
