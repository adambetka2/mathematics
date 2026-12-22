module

public import Gromov.Quantum.Thermal

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Gromov.Quantum.FluxPair
open Real Thermal

abbrev Boxes := ℕ → ℕ → ℕ → ℕ → ℝ

def X (N R : Boxes) (a b d t : ℕ) : ℝ := log (N a b d t ^ 2 + R a b d t)

def cost (N R : Boxes) (t : ℕ) : ℝ :=
  2 * (2 * log (seed N t) - log (N (3*t) (3*t) (3*t) (2*t))) +
    seed R t / seed N t ^ 2

structure Law (N R : Boxes) (c : ℕ → ℕ → ℕ → ℝ) : Prop where
  pos : ∀ a b d t, 3 ≤ a → 3 ≤ b → 3 ≤ d → 3 ≤ t → 1 ≤ N a b d t ∧ 0 ≤ R a b d t
  anti : ∀ a b d t s, 3 ≤ a → 3 ≤ b → 3 ≤ d → 3 ≤ t → t ≤ s →
    N a b d s ≤ N a b d t ∧ R a b d s ≤ R a b d t
  square : ∀ n t, 3 ≤ n → 3 ≤ t →
    N n n n (2*t) - 1 ≤ (N n n n t - 1)^2 ∧ R n n n (2*t) ≤ R n n n t ^ 2
  axes : ∀ a b d t, 3 ≤ a → 3 ≤ b → 3 ≤ d → 3 ≤ t →
    let Z := fun i j k l => X N R i j k l + (l:ℝ) * (2 * c i j k)
    Z a b d t = Z t b d a ∧ Z a b d t = Z a t d b ∧ Z a b d t = Z a b t d

theorem overlap_square {ι : Type*} [Fintype ι] (dual : ι → ι) {u v : ι → ℝ}
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) (hd : ∀ i, v i ≤ u i ^ 2) :
    ∑ i, v i * v (dual i) ≤ (∑ i, u i * u (dual i))^2 := by
  rw [sq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have h := Finset.single_le_sum (f := fun j => u j * u (dual j))
    (fun j _ => mul_nonneg (hu j) (hu _)) (Finset.mem_univ i)
  apply le_trans _ (mul_le_mul_of_nonneg_left h (mul_nonneg (hu i) (hu _)))
  rw [← sq, mul_pow]
  exact mul_le_mul (hd i) (hd _) (hv _) (sq_nonneg _)

theorem double_neutral {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hd : y - 1 ≤ (x - 1)^2) :
    y^2 - 1 ≤ (x^2 - 1)^2 := by
  have h := pow_le_pow_left₀ (by linarith : 0 ≤ y) (show y ≤ 1 + (x-1)^2 by linarith) 2
  linarith only [h, mul_nonneg (by linarith : 0 ≤ 4*x-2) (sq_nonneg (x-1))]

namespace Law
variable {N R : Boxes} {c : ℕ → ℕ → ℕ → ℝ} (h : Law N R c)
include h

theorem total_ge {a b d t : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b) (hd : 3 ≤ d) (ht : 3 ≤ t) :
    1 ≤ N a b d t ^ 2 + R a b d t :=
  le_add_of_le_of_nonneg (one_le_pow₀ (h.pos a b d t ha hb hd ht).1)
    (h.pos a b d t ha hb hd ht).2

theorem exp_X {a b d t : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b) (hd : 3 ≤ d) (ht : 3 ≤ t) :
    exp (X N R a b d t) = N a b d t ^ 2 + R a b d t :=
  exp_log (zero_lt_one.trans_le (h.total_ge ha hb hd ht))

theorem anti_X {a b d t s : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b) (hd : 3 ≤ d) (ht : 3 ≤ t)
    (hs : t ≤ s) : X N R a b d s ≤ X N R a b d t := by
  obtain ⟨hn, hw⟩ := h.anti a b d t s ha hb hd ht hs
  have hp := (h.pos a b d s ha hb hd (ht.trans hs)).1
  apply log_le_log (zero_lt_one.trans_le (h.total_ge ha hb hd (ht.trans hs)))
  exact add_le_add (pow_le_pow_left₀ (zero_le_one.trans hp) hn 2) hw

theorem square_X {n t : ℕ} (hn : 3 ≤ n) (ht : 3 ≤ t) :
    exp (X N R n n n (2*t)) - 1 ≤ (exp (X N R n n n t) - 1)^2 := by
  have ht' : 3 ≤ 2*t := by omega
  rw [h.exp_X hn hn hn ht', h.exp_X hn hn hn ht]
  obtain ⟨ha, hp⟩ := h.pos n n n t hn hn hn ht
  have hb := (h.pos n n n (2*t) hn hn hn ht').1
  obtain ⟨hc, hd⟩ := h.square n t hn ht
  have hv := mul_nonneg (sub_nonneg.mpr (one_le_pow₀ (n := 2) ha)) hp
  linarith only [double_neutral ha hb hc, hd, hv]

theorem box : Thermal.Box (X N R) := by
  have hp (a b d t : ℕ) (ha : 3 ≤ a) (hb : 3 ≤ b) (hd : 3 ≤ d) (ht : 3 ≤ t) :
      0 ≤ X N R a b d t := log_nonneg (h.total_ge ha hb hd ht)
  refine ⟨?_, ?_, ?_, fun _ _ hn ht => h.square_X hn ht⟩
  · intro b d hb hd
    exact ⟨fun a t ha => hp a b d t ha hb hd, fun _ _ _ ha => h.anti_X ha hb hd,
      fun a => 2 * c a b d, fun a t ha ht => (h.axes a b d t ha hb hd ht).1⟩
  · intro a d ha hd
    exact ⟨fun b t hb => hp a b d t ha hb hd, fun _ _ _ hb => h.anti_X ha hb hd,
      fun b => 2 * c a b d, fun b t hb ht => (h.axes a b d t ha hb hd ht).2.1⟩
  intro a b ha hb
  exact ⟨fun d t hd => hp a b d t ha hb hd, fun _ _ _ hd => h.anti_X ha hb hd,
    fun d => 2 * c a b d, fun d t hd ht => (h.axes a b d t ha hb hd ht).2.2⟩

theorem seed_le {t : ℕ} (ht : 3 ≤ t) : seed (X N R) t ≤ cost N R t := by
  have ha : 3 ≤ 3*t := by omega
  have hp : 0 < seed N t := zero_lt_one.trans_le (h.pos _ _ _ _ ha ha ha ht).1
  have hq : 0 < N (3*t) (3*t) (3*t) (2*t) :=
    zero_lt_one.trans_le (h.pos _ _ _ _ ha ha ha (by omega)).1
  have hm : log (N (3*t) (3*t) (3*t) (2*t)) ≤ log (seed N t) :=
    log_le_log hq (h.anti _ _ _ _ _ ha ha ha ht (by omega)).1
  have hr : 0 ≤ seed R t := (h.pos _ _ _ _ ha ha ha ht).2
  have hl := log_le_sub_one_of_pos
    (show 0 < 1 + seed R t / seed N t ^ 2 by positivity)
  have he : seed (X N R) t = 2 * log (seed N t) + log (1 + seed R t / seed N t ^ 2) := by
    change log (seed N t ^ 2 + seed R t) = _
    rw [show seed N t ^ 2 + seed R t = seed N t ^ 2 * (1 + seed R t / seed N t ^ 2) by
      rw [mul_add, mul_one, mul_div_cancel₀ _ (pow_pos hp _).ne'],
      log_mul (pow_pos hp _).ne' (by positivity), log_pow]
    norm_num
  unfold cost
  linarith only [hm, hl, he]

theorem symmetric {t n : ℕ} (ht : 3 ≤ t) (hn : 3*t ≤ n) (hs : cost N R t ≤ 1/1000) :
    2 * (N n n n n - 1) + R n n n n ≤ exp (-(log (125/98)) * n / (6 * t)) := by
  have hn3 : 3 ≤ n := by omega
  have hu := h.box.symmetric ht ((h.seed_le ht).trans hs) hn
  rw [h.exp_X hn3 hn3 hn3 hn3] at hu
  linarith only [hu, sq_nonneg (N n n n n - 1)]

theorem physical {t n : ℕ} (ht : 3 ≤ t) (hn : 3*t ≤ n) (hs : cost N R t ≤ 1/1000)
    {a τ E : ℝ} (ha : 0 < a) (htime : t * a ≤ τ) (hE : 0 ≤ E)
    (htrace : ∀ s : ℕ, 3 ≤ s → exp (-a * E)^s ≤ N n n n s - 1 + R n n n s) :
    log (125/98) / τ ≤ E := by
  have hn3 : 3 ≤ n := by omega
  apply h.box.physical ht ((h.seed_le ht).trans hs) hn ha htime hE
  intro s hₛ
  rw [h.exp_X hn3 hn3 hn3 hₛ]
  have hp := (h.pos n n n s hn3 hn3 hn3 hₛ).1
  linarith only [htrace s hₛ, hp, sq_nonneg (N n n n s - 1)]

theorem rectangle {t a b d s : ℕ} (ht : 3 ≤ t) (hs : cost N R t ≤ 1/1000)
    (ha : 3*t ≤ a) (hb : 3*t ≤ b) (hd : 3*t ≤ d)
    (ha' : a ≤ 6*t) (hb' : b ≤ 6*t) (hd' : d ≤ 6*t) (hu : t ≤ s) :
    N a b d s ≤ 2 := by
  have ha3 : 3 ≤ a := by omega
  have hb3 : 3 ≤ b := by omega
  have hd3 : 3 ≤ d := by omega
  have ht3 : 3 ≤ 3*t := by omega
  have hu3 := ht.trans hu
  have h₁ := (h.box.first b d hb3 hd3).triple ht ha ha'
  have h₂ := (h.box.second (3*t) d ht3 hd3).triple ht hb hb'
  have h₃ := (h.box.third (3*t) (3*t) ht3 ht3).triple ht hd hd'
  have hv := (h.seed_le ht).trans hs
  unfold seed at hv
  have hl : X N R a b d s ≤ 1/2 := by
    linarith only [h₁, h₂, h₃, hv, h.anti_X ha3 hb3 hd3 ht hu]
  have he := add_one_le_exp (-(X N R a b d s))
  rw [exp_neg] at he
  have hz := mul_le_mul_of_nonneg_right he (exp_pos (X N R a b d s)).le
  rw [inv_mul_cancel₀ (exp_pos _).ne'] at hz
  have he' : exp (X N R a b d s) ≤ 2 := by
    linarith only [hz, mul_le_mul_of_nonneg_right hl (exp_pos (X N R a b d s)).le]
  rw [h.exp_X ha3 hb3 hd3 hu3] at he'
  linarith only [he', (h.pos _ _ _ _ ha3 hb3 hd3 hu3).2, sq_nonneg (N a b d s - 1)]

end Law

theorem phase {a b c m ε : ℝ} (ha : 0 ≤ a) (hm₀ : 0 ≤ m)
    (h₂ : 1 - a - b + c ≤ 1 + a - b - c)
    (h₃ : 1 - 3*a + 3*b - c ≤ 1 - a - b + c)
    (hm : 1 + a - b - c ≤ 8*m) (hs : 6*a*m ≤ ε) :
    (1 + 3*a + 3*b + c - (1 + a - b - c) ≤ 64*ε/3 ∧ a ≤ 8*ε/3 ∧
      b ≤ 8*ε/3 ∧ c ≤ 8*ε/3) ∨ (1 + a - b - c ≤ 8*ε/3) := by
  by_cases h : a ≤ 1/2
  · have hm' : 1/2 ≤ 8*m := by linarith only [h₂, h₃, h, hm]
    have hl := mul_le_mul_of_nonneg_left hm' ha
    left
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith only [h₂, h₃, hs, hl]
  right
  linarith only [mul_le_mul_of_nonneg_right (le_of_not_ge h) hm₀, hm, hs]

theorem no_switch {p₀ p₁ p₂ p₃ p₄ : ℝ} (h₀ : p₀ ≤ 64/3 * (2:ℝ)^(-22:ℤ))
    (h₁ : p₁ ≤ 16*p₀) (h₂ : p₂ ≤ 16*p₁)
    (h₃ : (1-p₂)^2 ≤ 16*(1-p₃)) (h₄ : (1-p₃)^2 ≤ 16*(1-p₄)) :
    64/3 * (2:ℝ)^(-22:ℤ) < 1-p₄ := by
  norm_num at h₀ ⊢
  have ha : 1/2 ≤ 1-p₂ := by linarith
  have hb : 1/64 ≤ 1-p₃ := by
    linarith only [h₃, pow_le_pow_left₀ (by norm_num) ha 2]
  linarith only [h₄, pow_le_pow_left₀ (by norm_num) hb 2]

theorem obstruction {a b c m ρ : ℝ}
    (hu : 1 + a - b - c ≤ 8*m)
    (ha : 0 ≤ a) (hb : b ≤ ρ) (hc : c ≤ ρ) (hm : m ≤ ρ) : 1/10 ≤ ρ := by
  linarith

end Gromov.Quantum.FluxPair

namespace Gromov.Quantum.FluxPair

variable {α : Type*} [Fintype α]

def sector (w : α → α → ℝ) (Z : α × α → ℝ) (m e : α) : ℝ :=
  ∑ k, w k e * Z (m,k)

def paired (w : α → α → ℝ) (Z : α × α → ℝ) : ℝ :=
  ∑ m, ∑ e, sector w Z m e * sector w Z e m

def coupling (w : α → α → ℝ) (B C : α × α) : ℝ := w B.2 C.1 * w C.2 B.1

theorem transform (w : α → α → ℝ) (Z : α × α → ℝ) :
    paired w Z = ∑ B, ∑ C, coupling w B C * Z B * Z C := by
  simp only [paired, sector, Fintype.sum_prod_type, Finset.sum_mul]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun e _ =>
    Finset.sum_congr rfl fun l _ => ?_
  unfold coupling
  ring

theorem exchange (w : α → α → ℝ) (Z Z' : α × α → ℝ) (σ : α × α ≃ α × α)
    (hp : ∀ B C, coupling w (σ B) (σ C) = coupling w B C)
    (hz : ∀ B, Z' (σ B) = Z B) : paired w Z' = paired w Z := by
  rw [transform, transform, ← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [← Equiv.sum_comp σ]
  exact Finset.sum_congr rfl fun C _ => by rw [hp, hz, hz]

end Gromov.Quantum.FluxPair

namespace Gromov.Quantum.FluxPair.Binary

abbrev Bits := Bool × Bool × Bool
abbrev Twist := Bits × Bits

def sign (x y : Bool) : ℝ := if x ∧ y then -1 else 1

theorem flip (x y : Bool) : sign x y = sign y x := by
  cases x <;> cases y <;> rfl

def w (x y : Bits) : ℝ := sign x.1 y.1 * sign x.2.1 y.2.1 * sign x.2.2 y.2.2 / 8

def swap (B : Twist) : Twist :=
  ((B.1.1, B.2.2.2, B.2.2.1), (B.2.1, B.1.2.2, B.1.2.1))

def axis : Twist ≃ Twist := ⟨swap, swap, fun _ => rfl, fun _ => rfl⟩

theorem opposite (B C : Twist) : coupling w (axis B) (axis C) = coupling w B C := by
  change coupling w (swap B) (swap C) = _
  simp only [coupling, w, swap]
  rw [flip B.1.2.2, flip B.1.2.1, flip C.1.2.2, flip C.1.2.1]
  ring

theorem paired_exchange (Z Z' : Twist → ℝ) (hz : ∀ B, Z' (swap B) = Z B) :
    paired w Z' = paired w Z := exchange w Z Z' axis opposite hz

end Gromov.Quantum.FluxPair.Binary

namespace Gromov.Quantum.FluxPair
open Real Thermal

theorem samples {N R : Boxes} {c : ℕ → ℕ → ℕ → ℝ} (h : Law N R c)
    {t n : ℕ} (ht : 3 ≤ t) (hn : 3*t ≤ n) (hs : cost N R t ≤ 1/1000) :
    ∃ s : ℕ, 3 ≤ s ∧ 3*s ≤ n ∧ n < 6*s ∧
      N n n n s ^ 2 + R n n n s - 1 ≤ exp (-(log (125/98)) * n / (6 * t)) := by
  have hx := (h.seed_le ht).trans hs
  obtain ⟨j, h₁, h₂, hj⟩ := h.box.thermal_tail ht hx hn
  have hl : 3 ≤ 2^j*t := ht.trans (Nat.le_mul_of_pos_left _ (by positivity))
  have hn3 : 3 ≤ n := by omega
  rw [h.exp_X hn3 hn3 hn3 hl] at hj
  refine ⟨2^j*t, hl, h₁, h₂, hj.trans ?_⟩
  have hh : 784 * seed (X N R) t ≤ exp (-log (125/98)) := by
    rw [exp_neg, exp_log (by norm_num)]
    linarith only [hx]
  refine (pow_le_pow_left₀ (mul_nonneg (by norm_num) (h.box.nonneg ht)) hh _).trans ?_
  rw [← exp_natCast_mul, exp_le_exp, le_div_iff₀ (show 0 < 6 * (t : ℝ) by
    have : 0 < t := by omega
    positivity)]
  have he : (n : ℝ) ≤ 6 * ((↑(2^j : ℕ) : ℝ) * t) := by exact_mod_cast h₂.le
  linarith only [mul_le_mul_of_nonneg_left he (log_nonneg (by norm_num : (1 : ℝ) ≤ 125/98))]

theorem loss {x : ℝ} (h₀ : 0 ≤ x) (hx : x ≤ 1) (k : ℕ) : 1 - x^k ≤ k * (1-x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ]
    have hp := pow_le_one₀ h₀ hx (n := k)
    linarith only [ih, mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hp)]

theorem isolate {r z y B : ℝ} {n s : ℕ} (hr : 0 ≤ r) (hu : r ≤ 1)
    (hn : 2*s ≤ n) (hb : 0 ≤ B) (hz : 1 - B ≤ z) (hy : y ≤ 1 + B)
    (hf : z ≤ r^(n-s) * y) :
    1 - r^n ≤ 4*B ∧ y - r^s ≤ 3*B := by
  have hu' := pow_le_one₀ hr hu (n := n-s)
  have he := mul_le_mul_of_nonneg_left hy (pow_nonneg hr (n-s))
  have hl : 1 - r^(n-s) ≤ 2*B := by
    linarith only [hz, hf, he, mul_le_mul_of_nonneg_right hu' hb]
  have h := pow_le_pow_of_le_one hr hu (show n ≤ (n-s)*2 by omega)
  rw [pow_mul] at h
  have hp := loss (pow_nonneg hr (n-s)) hu' 2
  norm_num at hp
  constructor
  · linarith only [hp, h, hl]
  linarith only [hy, hl, pow_le_pow_of_le_one hr hu (show s ≤ n-s by omega)]

theorem opposite_small {x y δ : ℝ} (hy : 0 ≤ y) (hx : 1/2 ≤ x) (h : x*y ≤ δ) :
    y ≤ 2*δ := by
  linarith only [h, mul_le_mul_of_nonneg_right hx hy]

theorem remainder_energy {n : ℕ} {a E L : ℝ} (hn : 0 < (n : ℝ)) (ha : 0 < a)
    (hl : log 24 ≤ L/2) (he : exp (-a*E)^n ≤ 24 * exp (-L)) :
    L / (2 * n * a) ≤ E := by
  rw [← exp_natCast_mul] at he
  have h : exp ((n : ℝ)*(-a*E)) ≤ exp (log 24 + -L) := by
    rw [exp_add, exp_log (by norm_num)]
    exact he
  rw [div_le_iff₀ (by positivity)]
  linarith only [hl, exp_le_exp.mp h]

end Gromov.Quantum.FluxPair
