module

public import Gromov.Quantum.Thermal
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section
noncomputable section
set_option autoImplicit false
open Real Filter Topology Gromov.Quantum.Thermal
namespace YMMassGap.Bending.ThermalSteps

structure Axis (X : ℕ → ℕ → ℝ) (c : ℕ → ℝ) (r : ℕ → ℕ → ℝ) : Prop where
  basic : Slice X
  exchange : ∀ s t, 3 ≤ s → 3 ≤ t → X s t + t*c s = X t s + s*c t
  nonneg : ∀ s, 3 ≤ s → ∀ i, 0 ≤ r s i
  sum : ∀ s t, 3 ≤ s → 3 ≤ t → HasSum (fun i => (r s i)^t) (exp (X s t)-1)

namespace Axis
variable {X : ℕ → ℕ → ℝ} {c : ℕ → ℝ} {r : ℕ → ℕ → ℝ}
    (h : Axis X c r)
include h

theorem tilted {s t p a : ℕ} (hs : 3 ≤ s) (ht : 3 ≤ t)
    (hp : t ≤ p) (ha : p ≤ a) (u : ℝ) :
    exp (X s p + p*u) ≤ exp (X s t + t*u) + exp (X s a + a*u) := by
  have term (v : ℝ) (hv : 0 ≤ v) : v^p ≤ v^t + v^a := by
    rcases le_total v 1 with hv'|hv'
    · exact (pow_le_pow_of_le_one hv hv' hp).trans (le_add_of_nonneg_right (pow_nonneg hv _))
    · exact (pow_le_pow_right₀ hv' ha).trans (le_add_of_nonneg_left (pow_nonneg hv _))
  have he (k : ℕ) (hk : 3 ≤ k) :
      HasSum (fun i => (r s i * exp u)^k) (exp (X s k + k*u) - (exp u)^k) := by
    simpa only [mul_pow,exp_add,exp_natCast_mul,sub_mul,one_mul] using
      (h.sum s k hs hk).mul_right ((exp u)^k)
  have he' := hasSum_le (fun i => term (r s i * exp u)
    (mul_nonneg (h.nonneg s hs i) (exp_pos u).le))
    (he p (ht.trans hp)) ((he t ht).add (he a (ht.trans (hp.trans ha))))
  linarith only [he',term _ (exp_pos u).le]

theorem chord {t p a : ℕ} (ht : 3 ≤ t) (hp : t < p) (ha : p ≤ a) :
    (a-(p:ℝ))*c t + (p-(t:ℝ))*c a ≥ (a-(t:ℝ))*c p := by
  have hp3 : 3 ≤ p := by omega
  have ha3 : 3 ≤ a := by omega
  have hd : 0 < (a:ℝ)-t := sub_pos.mpr (by exact_mod_cast (show t < a by omega))
  let b := (c a-c t)/((a:ℝ)-t)
  have eq : c a-a*b = c t-t*b := by
    have q : ((a:ℝ)-t)*b = c a-c t := mul_div_cancel₀ _ hd.ne'
    linarith only [q]
  let M := log (exp (X t 3) + exp (X a 3))
  have lim : Tendsto (fun s : ℕ => M / (s : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hle : c p-p*b-(c t-t*b) ≤ 0 := by
    refine le_of_tendsto_of_tendsto tendsto_const_nhds lim ?_
    filter_upwards [eventually_ge_atTop 3] with s hs
    have hs0 : 0 < (s:ℝ) := by exact_mod_cast (show 0 < s by omega)
    have id (k : ℕ) (hk : 3 ≤ k) :
        X s k + k*(c s-s*b) = X k s + s*(c k-k*b) := by
      linarith only [h.exchange s k hs hk]
    have htilt := h.tilted hs ht hp.le ha (c s-s*b)
    rw [id p hp3,id t ht,id a ha3,eq,exp_add,exp_add (X t s),exp_add (X a s),
      ← add_mul] at htilt
    have he : exp (X p s + s*(c p-p*b) - s*(c t-t*b)) ≤ exp M := by
      rw [exp_sub,div_le_iff₀ (exp_pos _),exp_add]
      refine htilt.trans (mul_le_mul_of_nonneg_right ?_ (exp_pos _).le)
      rw [show M = _ from rfl,exp_log (by positivity)]
      exact add_le_add (exp_monotone (h.basic.anti t 3 s ht le_rfl hs))
        (exp_monotone (h.basic.anti a 3 s ha3 le_rfl hs))
    rw [le_div_iff₀ hs0]
    linarith only [exp_le_exp.mp he,h.basic.pos p s hp3 hs]
  have hid : ((a:ℝ)-t)*b = c a - c t := mul_div_cancel₀ _ hd.ne'
  linarith only [mul_nonpos_of_nonneg_of_nonpos hd.le hle,
    congrArg (fun z => ((p:ℝ)-t)*z) hid]

theorem grow {t p a : ℕ} (ht : 3 ≤ t) (hp : t < p) (ha : p ≤ a) :
    ((p:ℝ)-t)*X a t ≤ ((a:ℝ)-t)*X p t := by
  have hp3 : 3 ≤ p := by omega
  have ha3 : 3 ≤ a := by omega
  have hpt : 0 ≤ (p:ℝ)-t := sub_nonneg.mpr (by exact_mod_cast hp.le)
  have hap : 0 ≤ (a:ℝ)-p := sub_nonneg.mpr (by exact_mod_cast ha)
  linarith only [mul_le_mul_of_nonneg_left (h.chord ht hp ha) (Nat.cast_nonneg (α := ℝ) t),
    mul_le_mul_of_nonneg_left (h.basic.anti t p a ht hp3 ha) hpt,
    mul_nonneg hap (h.basic.pos t p ht hp3),
    congrArg (fun z => ((p:ℝ)-t)*z) (h.exchange a t ha3 ht),
    congrArg (fun z => ((a:ℝ)-t)*z) (h.exchange p t hp3 ht)]

end Axis

theorem Axis.extend {X : ℕ → ℕ → ℝ} {c : ℕ → ℝ} {r : ℕ → ℕ → ℝ}
    (h : Axis X c r) {m n : ℕ} (hm : 3 ≤ m) (lo : 3*m ≤ n) (hi : n ≤ 3*(m+1)) :
    X n m ≤ (1 + 3/(2*(m:ℝ))) * X (3*m) m := by
  have hm0 : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have he := h.grow hm (by omega : m < 3*m) lo
  have hu : (n:ℝ) ≤ 3*((m:ℝ)+1) := by exact_mod_cast hi
  have hp := h.basic.pos (3*m) m (by omega) hm
  push_cast at he
  field_simp
  linarith only [he,mul_le_mul_of_nonneg_right hu hp]

theorem cube_factor {x : ℝ} (hx : 2000 ≤ x) :
    (1+3/(2*x))^3 ≤ 1 + (451/100)/(x+1) := by
  have h : 0 < x := by linarith
  field_simp
  linarith only [hx,mul_le_mul_of_nonneg_right hx h.le,
    mul_le_mul_of_nonneg_right hx (sq_nonneg x)]

section
variable {Z : ℕ → ℕ → ℕ → ℕ → ℝ} (H : Tori Z)

theorem extend_cube {m n : ℕ} (hm : 2000 ≤ m) (lo : 3*m ≤ n) (hi : n ≤ 3*(m+1)) :
    H.thermal n n n m ≤ (1 + (451/100)/((m:ℝ)+1)) * seed H.thermal m := by
  have hm3 : 3 ≤ m := by omega
  have hn3 : 3 ≤ n := by omega
  have ht3 : 3 ≤ 3*m := by omega
  have fst : Axis (fun a t => H.thermal a n n t) (fun a => H.c a n n) (fun a => H.r a n n) :=
    ⟨H.box.first n n hn3 hn3,fun a t ha ht => by
      simpa only [Tori.thermal,sub_add_cancel] using (H.axes a n n t ha hn3 hn3 ht).1,
      fun a ha i => (H.ratios a n n ha hn3 hn3 i).1,fun a t ha ht => H.trace a n n t ha hn3 hn3 ht⟩
  have snd : Axis (fun b t => H.thermal (3*m) b n t) (fun b => H.c (3*m) b n)
      (fun b => H.r (3*m) b n) :=
    ⟨H.box.second (3*m) n ht3 hn3,fun b t hb ht => by
      simpa only [Tori.thermal,sub_add_cancel] using (H.axes (3*m) b n t ht3 hb hn3 ht).2.1,
      fun b hb i => (H.ratios (3*m) b n ht3 hb hn3 i).1,
      fun b t hb ht => H.trace (3*m) b n t ht3 hb hn3 ht⟩
  have thd : Axis (H.thermal (3*m) (3*m)) (H.c (3*m) (3*m)) (H.r (3*m) (3*m)) :=
    ⟨H.box.third (3*m) (3*m) ht3 ht3,fun d t hd ht => by
      simpa only [Tori.thermal,sub_add_cancel] using (H.axes (3*m) (3*m) d t ht3 ht3 hd ht).2.2,
      fun d hd i => (H.ratios (3*m) (3*m) d ht3 ht3 hd i).1,
      fun d t hd ht => H.trace (3*m) (3*m) d t ht3 ht3 hd ht⟩
  let f := 1 + 3/(2*(m:ℝ))
  have hf : 0 ≤ f := by unfold f; positivity
  refine (fst.extend hm3 lo hi).trans ((mul_le_mul_of_nonneg_left
    ((snd.extend hm3 lo hi).trans (mul_le_mul_of_nonneg_left (thd.extend hm3 lo hi) hf)) hf).trans ?_)
  rw [← mul_assoc,← mul_assoc,← sq,← pow_succ]
  exact mul_le_mul_of_nonneg_right (cube_factor (by exact_mod_cast hm)) (H.box.nonneg hm3)

end

theorem exp_constant : exp (456/100) ≤ 96 := by
  have h : exp (56/100) ≤ 1752/1000 := by
    refine (exp_bound' (x := 56/100) (by norm_num) (by norm_num) (n:=6) (by norm_num)).trans ?_
    norm_num [Finset.sum_range_succ,Nat.factorial]
  have h₁ : exp 1 ≤ 2719/1000 := by linarith only [exp_one_lt_d9]
  rw [show (456:ℝ)/100 = (4:ℕ)*(1:ℝ) + 56/100 by norm_num,exp_add,exp_natCast_mul]
  exact (mul_le_mul (pow_le_pow_left₀ (exp_pos _).le h₁ 4) h (exp_pos _).le
    (by norm_num)).trans (by norm_num)

theorem linearize {x z u : ℝ} (hx : 0 ≤ x) (hu : 2000 ≤ u)
    (hz : z ≤ (1+(451/100)/(u+1))*x) (small : exp x - 1 ≤ 1/96) :
    exp z - 1 ≤ (exp x - 1) * exp ((456/100)/(u+1)) := by
  have hy : x ≤ exp x - 1 := by linarith only [add_one_le_exp x]
  have hp : 0 < u+1 := by linarith
  have hδ : (451/100)/(u+1) ≤ 1/400 := by rw [div_le_iff₀ hp]; linarith
  have hz' : z ≤ 401/400*(1/96) :=
    hz.trans (mul_le_mul (by linarith) (hy.trans small) hx (by norm_num))
  have hz'' : exp z ≤ 93/92 := by
    refine (exp_monotone hz').trans ?_
    exact (exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
  have hl : exp z - exp x ≤ (z-x)*exp z := by
    have hh := mul_le_mul_of_nonneg_right (add_one_le_exp (x-z)) (exp_pos z).le
    rw [← exp_add,sub_add_cancel] at hh
    linarith only [hh]
  have hj : z-x ≤ (451/100)/(u+1) * (exp x - 1) := by
    linarith only [hz,mul_le_mul_of_nonneg_left hy
      (show 0 ≤ (451/100)/(u+1) by positivity)]
  have he := hl.trans (mul_le_mul hj hz'' (exp_pos z).le
    (mul_nonneg (by positivity) (hx.trans hy)))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp ((456/100)/(u+1))) (hx.trans hy))
  field_simp at he ⊢
  linarith only [he,hx,hy]

variable {Z : ℕ → ℕ → ℕ → ℕ → ℝ} (H : Tori Z)

theorem pay {m n : ℕ} (hm : 2000 ≤ m) (lo : 3*m ≤ n) (hi : n ≤ 3*(m+1))
    {w : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 1)
    (budget : exp (seed H.thermal m) - 1 ≤ (1/96)*w^m) :
    (∀ i, H.r n n n i ≤ w * exp (-((456/100)/((m:ℝ)+1)))) ∧
    exp (H.thermal n n n (m+1)) - 1 ≤ (1/96)*w^(m+1) := by
  have hm3 : 3 ≤ m := by omega
  have hn3 : 3 ≤ n := by omega
  have hm0 : m ≠ 0 := by omega
  let d := (456/100)/((m:ℝ)+1)
  have he : exp (H.thermal n n n m) - 1 ≤ (1/96)*w^m*exp d :=
    (linearize (H.box.nonneg hm3) (by exact_mod_cast hm : 2000 ≤ (m:ℝ))
      (extend_cube H hm lo hi) (budget.trans (mul_le_of_le_one_right (by norm_num)
        (pow_le_one₀ hw hw')))).trans (mul_le_mul_of_nonneg_right budget (exp_pos _).le)
  have hc : (1:ℝ)/96 ≤ exp (-(456/100)) := by
    rw [exp_neg,le_inv_comm₀ (by norm_num) (exp_pos _)]
    linarith only [exp_constant]
  have hr (i : ℕ) : H.r n n n i ≤ w * exp (-d) := by
    apply (pow_le_pow_iff_left₀ (H.ratios n n n hn3 hn3 hn3 i).1
      (mul_nonneg hw (exp_pos _).le) hm0).mp
    refine ((H.term hn3 hm3 i).trans he).trans ?_
    have id : (m:ℝ)*(-d) = -(456/100)+d := by
      have hh : ((m:ℝ)+1)*d = 456/100 := mul_div_cancel₀ _ (by positivity)
      linarith only [hh]
    rw [mul_pow,← exp_natCast_mul,id,exp_add,mul_comm (1/96:ℝ) (w^m),mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc (exp_pos _).le)
      (pow_nonneg hw _)
  refine ⟨hr,?_⟩
  have hs : exp (H.thermal n n n (m+1)) - 1 ≤
      (exp (H.thermal n n n m) - 1) * (w * exp (-d)) := by
    refine hasSum_le ?_ (H.trace n n n (m+1) hn3 hn3 hn3 (by omega))
      ((H.trace n n n m hn3 hn3 hn3 hm3).mul_right _)
    intro i
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_left (hr i) (pow_nonneg (H.ratios n n n hn3 hn3 hn3 i).1 _)
  refine hs.trans ((mul_le_mul_of_nonneg_right he (mul_nonneg hw (exp_pos _).le)).trans ?_)
  rw [pow_succ,exp_neg]
  field_simp
  exact le_rfl

theorem propagate {t m : ℕ} (ht : 2000 ≤ t) (hm : t ≤ m)
    {w : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 1)
    (budget : exp (seed H.thermal t) - 1 ≤ (1/96)*w^t) :
    exp (seed H.thermal m) - 1 ≤ (1/96)*w^m := by
  induction m, hm using Nat.le_induction with
  | base => exact budget
  | succ k hk ih => exact (pay H (ht.trans hk) (n:=3*(k+1)) (by omega) le_rfl hw hw' ih).2

theorem all_larger {t n : ℕ} (ht : 2000 ≤ t) (hn : 3*t ≤ n)
    {w : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 1)
    (budget : exp (seed H.thermal t) - 1 ≤ (1/96)*w^t) :
    (∀ i, H.r n n n i ≤ w) ∧ exp (H.thermal n n n n) - 1 ≤ (1/96)*w^n := by
  let m := n / 3
  have hm : t ≤ m := by unfold m; omega
  have ha := pay H (ht.trans hm) (n:=n) (by unfold m; omega) (by unfold m; omega)
    hw hw' (propagate H ht hm hw hw' budget)
  have hr (i : ℕ) : H.r n n n i ≤ w :=
    (ha.1 i).trans (mul_le_of_le_one_right hw (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))))
  have hn3 : 3 ≤ n := by omega
  have hm' : m+1 ≤ n := by unfold m; omega
  refine ⟨hr, ?_⟩
  have hb : exp (H.thermal n n n n) - 1 ≤
      (exp (H.thermal n n n (m+1)) - 1) * w^(n-(m+1)) := by
    refine hasSum_le ?_ (H.trace n n n n hn3 hn3 hn3 hn3)
      ((H.trace n n n (m+1) hn3 hn3 hn3 (by omega)).mul_right _)
    intro i
    have hp := (H.ratios n n n hn3 hn3 hn3 i).1
    calc
      _ = (H.r n n n i)^(m+1) * (H.r n n n i)^(n-(m+1)) := by
        rw [← pow_add,Nat.add_sub_of_le hm']
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp (hr i) _) (pow_nonneg hp _)
  refine hb.trans ((mul_le_mul_of_nonneg_right ha.2 (pow_nonneg hw _)).trans ?_)
  rw [mul_assoc,← pow_add,Nat.add_sub_of_le hm']

end YMMassGap.Bending.ThermalSteps
