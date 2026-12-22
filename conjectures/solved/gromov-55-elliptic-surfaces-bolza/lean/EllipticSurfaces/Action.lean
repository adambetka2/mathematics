module
public import EllipticSurfaces.Lattice
public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Algebra.Group.Subgroup.Lattice
@[expose] public section
noncomputable section
namespace Wave3.Elliptic
open scoped ComplexConjugate Topology
open Cyclotomic Set

lemma at_re_im (x : Cyclotomic) :
    x.at_ rho = ⟨x.a + (x.b - x.d) * (√2 / 2), x.c + (x.b + x.d) * (√2 / 2)⟩ := by
  have h : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext
  · simp [at_, rho_value, pow_succ, Complex.mul_re, Complex.mul_im]
    linear_combination (-(x.d : ℝ) * √2 / 4) * h
  · simp [at_, rho_value, pow_succ, Complex.mul_re, Complex.mul_im]
    linear_combination ((x.c : ℝ) / 2 + (x.d : ℝ) * √2 / 4) * h

lemma at_three (x : Cyclotomic) : x.at_ (rho ^ 3) = (⟨x.a, x.d, -x.c, x.b⟩ : Cyclotomic).at_ rho := by
  simp only [at_]
  push_cast
  linear_combination ((x.c : ℂ) * rho ^ 2 + (x.d : ℂ) * (rho ^ 5 - rho)) * rho_four

lemma at_three_re_im (x : Cyclotomic) :
    x.at_ (rho ^ 3) = ⟨x.a - (x.b - x.d) * (√2 / 2), -x.c + (x.b + x.d) * (√2 / 2)⟩ := by
  rw [at_three, at_re_im]
  apply Complex.ext <;> simp <;> ring

lemma root_two_bounds : 1.4 < √2 ∧ √2 < 1.5 :=
  ⟨Real.lt_sqrt_of_sq_lt (by norm_num), (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)⟩

lemma coordinates_le {x : Cyclotomic} {r : ℝ} (h1 : ‖x.at_ rho‖ ≤ r) (h2 : ‖x.at_ (rho ^ 3)‖ ≤ r) :
    |(x.a : ℝ)| ≤ 2 * r ∧ |(x.b : ℝ)| ≤ 2 * r ∧ |(x.c : ℝ)| ≤ 2 * r ∧ |(x.d : ℝ)| ≤ 2 * r := by
  have a1 := (Complex.abs_re_le_norm _).trans h1
  have a2 := (Complex.abs_im_le_norm _).trans h1
  have b1 := (Complex.abs_re_le_norm _).trans h2
  have b2 := (Complex.abs_im_le_norm _).trans h2
  rw [at_re_im] at a1 a2
  rw [at_three_re_im] at b1 b2
  simp only [abs_le] at a1 a2 b1 b2 ⊢
  obtain ⟨l, _⟩ := root_two_bounds
  have hr : 0 ≤ r := (norm_nonneg _).trans h1
  have hm : ∀ t : ℝ, |t * √2| ≤ 2 * r → |t| ≤ 2 * r := by
    intro t ht
    rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < √2)] at ht
    nlinarith [abs_nonneg t]
  have hb := hm (x.b : ℝ) (abs_le.mpr ⟨by linarith, by linarith⟩)
  have hd := hm (x.d : ℝ) (abs_le.mpr ⟨by linarith, by linarith⟩)
  rw [abs_le] at hb hd
  exact ⟨⟨by linarith, by linarith⟩, hb, ⟨by linarith, by linarith⟩, hd⟩

lemma bounded_finite (r : ℝ) :
    {x : Cyclotomic | ‖x.at_ rho‖ ≤ r ∧ ‖x.at_ (rho ^ 3)‖ ≤ r}.Finite := by
  let N : ℤ := ⌈2 * r⌉
  let f : ℤ × ℤ × ℤ × ℤ → Cyclotomic := fun p => ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩
  have hf : ((Icc (-N) N ×ˢ Icc (-N) N ×ˢ Icc (-N) N ×ˢ Icc (-N) N : Set (ℤ × ℤ × ℤ × ℤ))).Finite :=
    (finite_Icc _ _).prod ((finite_Icc _ _).prod ((finite_Icc _ _).prod (finite_Icc _ _)))
  refine (hf.image f).subset ?_
  rintro x ⟨h1, h2⟩
  obtain ⟨ha, hb, hc, hd⟩ := coordinates_le h1 h2
  have hi {n : ℤ} (h : |(n : ℝ)| ≤ 2 * r) : n ∈ Icc (-N) N := by
    have hN : 2 * r ≤ N := Int.le_ceil _
    rw [abs_le] at h
    constructor
    · exact_mod_cast (by push_cast; linarith : ((-N : ℤ) : ℝ) ≤ n)
    · exact_mod_cast (by linarith : (n : ℝ) ≤ N)
  exact ⟨(x.a, x.b, x.c, x.d), ⟨hi ha, hi hb, hi hc, hi hd⟩, rfl⟩

def head (A : Cyclotomic) : ℂ := A.at_ rho
def tail (B : Cyclotomic) : ℂ := (√scale : ℝ) * B.at_ rho

lemma tail_square (B B' : Cyclotomic) :
    tail B * conj (tail B') = scale * (B.at_ rho * conj (B'.at_ rho)) := by
  have h : ((√scale : ℝ) : ℂ) * ((√scale : ℝ) : ℂ) = scale := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt scale_pos.le]
  simp only [tail, map_mul, Complex.conj_ofReal]
  linear_combination (B.at_ rho * conj (B'.at_ rho)) * h

lemma Entry.det {A B : Cyclotomic} (h : Entry A B) :
    head A * conj (head A) - tail B * conj (tail B) = 1 := by
  rw [tail_square]
  exact h.first

lemma Entry.norms {A B : Cyclotomic} (h : Entry A B) : ‖head A‖ ^ 2 = 1 + ‖tail B‖ ^ 2 := by
  have e := h.det
  rw [Complex.mul_conj', Complex.mul_conj'] at e
  have : ‖head A‖ ^ 2 - ‖tail B‖ ^ 2 = 1 := by exact_mod_cast e
  linarith

lemma Entry.conjugate {A B : Cyclotomic} (h : Entry A B) :
    ‖A.at_ (rho ^ 3)‖ ≤ 1 ∧ ‖B.at_ (rho ^ 3)‖ ≤ 2 := by
  have e := h.second
  rw [Complex.mul_conj', Complex.mul_conj'] at e
  have e' : ‖A.at_ (rho ^ 3)‖ ^ 2 - (2 - 2 * √2) * ‖B.at_ (rho ^ 3)‖ ^ 2 = 1 := by exact_mod_cast e
  obtain ⟨l, _⟩ := root_two_bounds
  have p1 := norm_nonneg (A.at_ (rho ^ 3))
  have p2 := norm_nonneg (B.at_ (rho ^ 3))
  constructor
  · nlinarith [sq_nonneg ‖B.at_ (rho ^ 3)‖]
  · nlinarith [sq_nonneg ‖A.at_ (rho ^ 3)‖]

theorem entry_finite (r : ℝ) : {p : Cyclotomic × Cyclotomic | Entry p.1 p.2 ∧ ‖head p.1‖ ≤ r}.Finite := by
  let t := max r 2
  refine ((bounded_finite t).prod (bounded_finite t)).subset ?_
  rintro ⟨A, B⟩ ⟨h, hr⟩
  obtain ⟨c1, c2⟩ := h.conjugate
  have ht2 : (2 : ℝ) ≤ t := le_max_right _ _
  have hrt : r ≤ t := le_max_left _ _
  refine ⟨⟨hr.trans hrt, c1.trans (by linarith)⟩, ⟨?_, c2.trans ht2⟩⟩
  have hn := h.norms
  have hs : ‖tail B‖ ^ 2 = scale * ‖B.at_ rho‖ ^ 2 := by
    rw [tail, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      mul_pow, Real.sq_sqrt scale_pos.le]
  rw [hs] at hn
  have hsc : 1 ≤ scale := by unfold scale; linarith [root_two_bounds.1]
  have hh := hr.trans hrt
  change ‖head A‖ ≤ r at hr
  have h0 := norm_nonneg (head A)
  have h1 := norm_nonneg (B.at_ rho)
  change ‖B.at_ rho‖ ≤ t
  nlinarith [sq_nonneg ‖B.at_ rho‖]

lemma denominator_gap {A B : Cyclotomic} (h : Entry A B) {w : ℂ} {r : ℝ}
    (hw : ‖w‖ ≤ r) : ‖head A‖ * (1 - r) ≤ ‖conj (tail B) * w + conj (head A)‖ := by
  have h1 : ‖conj (head A)‖ - ‖conj (tail B) * w‖ ≤ ‖conj (tail B) * w + conj (head A)‖ := by
    have := norm_sub_norm_le (conj (head A)) (-(conj (tail B) * w))
    rwa [norm_neg, sub_neg_eq_add, add_comm (conj (head A))] at this
  rw [norm_mul, Complex.norm_conj, Complex.norm_conj] at h1
  have hn := h.norms
  have a := norm_nonneg (head A)
  have b := norm_nonneg (tail B)
  have hab : ‖tail B‖ ≤ ‖head A‖ := by nlinarith
  have hw0 := norm_nonneg w
  have : ‖tail B‖ * ‖w‖ ≤ ‖head A‖ * r := mul_le_mul hab hw hw0 a
  linarith

lemma head_pos {A B : Cyclotomic} (h : Entry A B) : 1 ≤ ‖head A‖ := by
  have := h.norms
  nlinarith [sq_nonneg ‖tail B‖, norm_nonneg (head A)]

lemma denominator_ne {A B : Cyclotomic} (h : Entry A B) {w : ℂ} (hw : ‖w‖ < 1) :
    conj (tail B) * w + conj (head A) ≠ 0 := by
  have := denominator_gap h (w := w) le_rfl
  intro e
  rw [e, norm_zero] at this
  nlinarith [head_pos h]

lemma moebius_norm {A B : Cyclotomic} (h : Entry A B) (w : ℂ) :
    ‖conj (tail B) * w + conj (head A)‖ ^ 2 - ‖head A * w + tail B‖ ^ 2 = 1 - ‖w‖ ^ 2 := by
  have e := h.det
  have : ((‖conj (tail B) * w + conj (head A)‖ ^ 2 - ‖head A * w + tail B‖ ^ 2 : ℝ) : ℂ) =
      ((1 - ‖w‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    rw [← Complex.mul_conj', ← Complex.mul_conj', ← Complex.mul_conj']
    simp only [map_add, map_mul, Complex.conj_conj]
    linear_combination (1 - w * conj w) * e
  exact_mod_cast this

theorem fixed_trivial {A B : Cyclotomic} (h : Entry A B) {w : ℂ} (hw : ‖w‖ < 1)
    (hf : w * (conj (tail B) * w + conj (head A)) = head A * w + tail B) :
    tail B = 0 ∧ conj (head A) = head A := by
  set μ := conj (tail B) * w + conj (head A) with hμ
  have hd := h.det
  have hn := moebius_norm h w
  rw [← hf, ← hμ, norm_mul, mul_pow] at hn
  have hw2 : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  have hm : ‖μ‖ ^ 2 = 1 := by
    have : (‖μ‖ ^ 2 - 1) * (1 - ‖w‖ ^ 2) = 0 := by linarith
    rcases mul_eq_zero.mp this with h' | h'
    · linarith
    · linarith
  have hmm : μ * conj μ = 1 := by rw [Complex.mul_conj', ← Complex.ofReal_pow, hm]; simp
  have hq : μ ^ 2 - (head A + conj (head A)) * μ + 1 = 0 := by
    have e1 : conj (tail B) * w = μ - conj (head A) := by rw [hμ]; ring
    have e2 : tail B = w * (μ - head A) := by linear_combination -hf
    have e3 : tail B * conj (tail B) = (μ - head A) * (μ - conj (head A)) := by
      calc tail B * conj (tail B) = (w * (μ - head A)) * conj (tail B) := by rw [← e2]
        _ = (conj (tail B) * w) * (μ - head A) := by ring
        _ = _ := by rw [e1]; ring
    linear_combination -e3 - hd
  have ht : μ + conj μ = head A + conj (head A) := by
    linear_combination conj μ * hq - (μ - (head A + conj (head A))) * hmm
  have hre : μ.re = (head A).re := by
    have := congrArg Complex.re ht
    simp only [Complex.add_re, Complex.conj_re] at this
    linarith
  have hre1 : |(head A).re| ≤ 1 := by
    rw [← hre]
    have := Complex.abs_re_le_norm μ
    have h1 : ‖μ‖ = 1 := by
      have := norm_nonneg μ
      nlinarith
    rwa [h1] at this
  have hre2 : |(A.at_ (rho ^ 3)).re| ≤ 1 := (Complex.abs_re_le_norm _).trans h.conjugate.1
  have hA : (head A).re = A.a + (A.b - A.d) * (√2 / 2) := by rw [head, at_re_im]
  have hA' : (A.at_ (rho ^ 3)).re = A.a - (A.b - A.d) * (√2 / 2) := by rw [at_three_re_im]
  rw [hA] at hre1
  rw [hA'] at hre2
  rw [abs_le] at hre1 hre2
  have ha1 : (A.a : ℝ) ≤ 1 := by linarith
  have ha2 : (-1 : ℝ) ≤ A.a := by linarith
  have ha1' : A.a ≤ 1 := by exact_mod_cast ha1
  have ha2' : -1 ≤ A.a := by exact_mod_cast ha2
  obtain ⟨k, hk⟩ := h.odd
  have hcase : A.a = 1 ∨ A.a = -1 := by omega
  have hsq : (A.a : ℝ) ^ 2 = 1 := by rcases hcase with e | e <;> rw [e] <;> norm_num
  have hoff : ((A.b : ℝ) - A.d) * (√2 / 2) = 0 := by
    rcases hcase with e | e <;> rw [e] at hre1 hre2 <;> push_cast at hre1 hre2 <;> linarith
  have hr2 : (head A).re ^ 2 = 1 := by rw [hA, hoff, add_zero, hsq]
  have hmi : μ.im = 0 := by
    have e := Complex.sq_norm μ
    rw [hm, Complex.normSq_apply, hre] at e
    nlinarith
  have hb1 : conj (tail B) * w = μ - conj (head A) := by rw [hμ]; ring
  have hbw : conj (tail B) * w = ⟨0, (head A).im⟩ := by
    rw [hb1]
    apply Complex.ext
    · rw [Complex.sub_re, Complex.conj_re, hre, sub_self]
    · rw [Complex.sub_im, Complex.conj_im, hmi, zero_sub, neg_neg]
  have hnorm : ‖tail B‖ ^ 2 * ‖w‖ ^ 2 = (head A).im ^ 2 := by
    have := congrArg (fun z : ℂ => ‖z‖ ^ 2) hbw
    simp only [norm_mul, Complex.norm_conj, mul_pow] at this
    rw [this, Complex.sq_norm, Complex.normSq_apply]
    ring
  have hN := h.norms
  rw [Complex.sq_norm, Complex.normSq_apply] at hN
  have ht0 : ‖tail B‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖tail B‖]
  have hi : (head A).im ^ 2 = 0 := by rw [← hnorm, ht0, zero_mul]
  refine ⟨norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp ht0), ?_⟩
  apply Complex.ext
  · exact Complex.conj_re _
  · rw [Complex.conj_im, pow_eq_zero_iff two_ne_zero |>.mp hi, neg_zero]

lemma toDiskOpen_continuous : Continuous toDiskOpen := by
  apply Continuous.subtype_mk
  unfold coords
  fun_prop

lemma ofDiskOpen_continuous : Continuous ofDiskOpen := by
  apply Continuous.subtype_mk
  have he : (fun u : diskOpen => point u.1) = fun u : diskOpen => (u.1.1 : ℂ) + u.1.2 * Complex.I := by
    funext u
    apply Complex.ext <;> simp [point]
  rw [he]
  fun_prop

def turn (i : Fin 4) : diskOpen ≃ₜ diskOpen where
  toFun u := toDiskOpen (bolzaGen i (ofDiskOpen u))
  invFun u := toDiskOpen (bolzaGenInv i (ofDiskOpen u))
  left_inv u := by simp [bolzaGen_inv_left]
  right_inv u := by simp [bolzaGen_inv_right]
  continuous_toFun :=
    toDiskOpen_continuous.comp ((bolzaGen i).continuous.comp ofDiskOpen_continuous)
  continuous_invFun :=
    toDiskOpen_continuous.comp ((bolzaGenInv i).continuous.comp ofDiskOpen_continuous)

def Deck : Subgroup (diskOpen ≃ₜ diskOpen) := Subgroup.closure (Set.range turn)

structure Represents (g : diskOpen ≃ₜ diskOpen) (A B : Cyclotomic) : Prop where
  entry : Entry A B
  law : ∀ u : diskOpen, point (g u).1 * (conj (tail B) * point u.1 + conj (head A)) =
    head A * point u.1 + tail B

lemma tail_prod (A B A' B' : Cyclotomic) :
    tail (prodSecond A B A' B') = head A * tail B' + tail B * conj (head A') := by
  simp only [tail, head, prodSecond_at rho_four rho_unit]
  ring

lemma head_prod (A B A' B' : Cyclotomic) :
    head (prodFirst A B A' B') = head A * head A' + tail B * conj (tail B') := by
  rw [tail_square]
  simp only [head, prodFirst_at rho_four rho_unit, unit_first]

lemma Represents.mul {g g' : diskOpen ≃ₜ diskOpen} {A B A' B' : Cyclotomic}
    (h : Represents g A B) (h' : Represents g' A' B') :
    Represents (g * g') (prodFirst A B A' B') (prodSecond A B A' B') := by
  refine ⟨h.entry.mul h'.entry, fun u => ?_⟩
  rw [head_prod, tail_prod]
  have e1 := h.law (g' u)
  have e2 := h'.law u
  have hne := denominator_ne h'.entry u.2
  change point (g (g' u)).1 * _ = _
  simp only [map_add, map_mul, Complex.conj_conj]
  linear_combination (conj (tail B') * point u.1 + conj (head A')) * e1 +
    (head A - point (g (g' u)).1 * conj (tail B)) * e2

lemma Represents.inv {g : diskOpen ≃ₜ diskOpen} {A B : Cyclotomic} (h : Represents g A B) :
    Represents g⁻¹ (Cyclotomic.star A) (neg B) := by
  refine ⟨h.entry.inverse, fun u => ?_⟩
  have e := h.law (g⁻¹ u)
  have hg : g (g⁻¹ u) = u := g.apply_symm_apply u
  rw [hg] at e
  have h1 : head (Cyclotomic.star A) = conj (head A) := at_star rho_four rho_unit A
  have h2 : tail (neg B) = -tail B := by simp only [tail, at_neg]; ring
  rw [h1, h2, map_neg, Complex.conj_conj]
  linear_combination -e

lemma represents_one : Represents 1 ⟨1, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ := by
  refine ⟨Entry.identity, fun u => ?_⟩
  change point u.1 * _ = _
  simp [head, tail, at_]

def silver : Cyclotomic := ⟨1, 1, 0, -1⟩

def spoke : Fin 4 → Cyclotomic := ![⟨-1, 0, 0, 0⟩, ⟨0, -1, 0, 0⟩, ⟨0, 0, -1, 0⟩, ⟨0, 0, 0, -1⟩]

lemma spoke_at (z : ℂ) (i : Fin 4) : (spoke i).at_ z = -z ^ i.val := by
  fin_cases i <;> simp [spoke, at_]

lemma silver_first : silver.at_ rho = ((1 + √2 : ℝ) : ℂ) := by
  have h : 2 * silver.at_ rho = unit.at_ rho := by simp only [silver, unit, at_]; push_cast; ring
  rw [unit_first] at h
  unfold scale at h
  push_cast at h ⊢
  linear_combination h / 2

lemma silver_second : silver.at_ (rho ^ 3) = ((1 - √2 : ℝ) : ℂ) := by
  have h : 2 * silver.at_ (rho ^ 3) = unit.at_ (rho ^ 3) := by
    simp only [silver, unit, at_]; push_cast; ring
  rw [unit_second] at h
  push_cast at h ⊢
  linear_combination h / 2

lemma power_unit {z : ℂ} (hz : ‖z‖ = 1) (k : ℕ) : -z ^ k * conj (-z ^ k) = 1 := by
  rw [Complex.mul_conj', norm_neg, norm_pow, hz, one_pow]
  norm_num

lemma entry_generator (i : Fin 4) : Entry silver (spoke i) := by
  have h : (√2 : ℂ) * √2 = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  refine ⟨?_, ?_, ⟨0, rfl⟩, ⟨0, rfl⟩, ⟨1, rfl⟩⟩
  · rw [silver_first, spoke_at, power_unit rho_unit, Complex.conj_ofReal]
    unfold scale
    push_cast
    linear_combination h
  · rw [silver_second, spoke_at, power_unit rho_three_unit, Complex.conj_ofReal]
    push_cast
    linear_combination h

lemma shift_value : (1 + √2) * shift bolzaRadius = √scale := by
  have h : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hb := shift_bounds bolzaRadius_pos bolzaRadius_lt_one
  refine (Real.sqrt_eq_iff_mul_self_eq_of_pos (mul_pos (by positivity) hb.1)).mpr ?_ |>.symm
  have ht : bolzaRadius ^ 2 = √2 / 2 := by
    unfold bolzaRadius
    rw [Real.sq_sqrt (Real.sqrt_nonneg _), Real.sqrt_div (by norm_num), Real.sqrt_one,
      div_eq_div_iff (by positivity) (by norm_num)]
    linarith
  have hc : Real.cos (Real.pi / 8) ^ 2 = (2 + √2) / 4 := by
    rw [Real.cos_pi_div_eight, div_pow, Real.sq_sqrt (by positivity)]
    norm_num
  have hs : shift bolzaRadius = 2 * (bolzaRadius * Real.cos (Real.pi / 8)) / (1 + bolzaRadius ^ 2) := by
    unfold shift
    rw [Complex.normSq_eq_norm_sq, corner_norm bolzaRadius_pos]
    have : (corner bolzaRadius).re = bolzaRadius * Real.cos (Real.pi / 8) := by
      rw [corner, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.exp_ofReal_mul_I_re]
    rw [this]
  have hsq : shift bolzaRadius ^ 2 * (1 + √2 / 2) ^ 2 = 4 * (√2 / 2 * ((2 + √2) / 4)) := by
    rw [hs, div_pow, ← hc, ← ht]
    field_simp
    ring
  have hp : 0 < (1 + √2 / 2) ^ 2 := by positivity
  have key : ((1 + √2) * shift bolzaRadius) ^ 2 = scale := by
    apply mul_right_cancel₀ hp.ne'
    calc ((1 + √2) * shift bolzaRadius) ^ 2 * (1 + √2 / 2) ^ 2 =
        (1 + √2) ^ 2 * (shift bolzaRadius ^ 2 * (1 + √2 / 2) ^ 2) := by ring
      _ = _ := by
        rw [hsq]
        unfold scale
        linear_combination (√2 ^ 2 / 2 + √2 * (3 / 2) + 1) * h
  rw [← sq]
  exact key

lemma represents_generator (i : Fin 4) : Represents (turn i) silver (spoke i) := by
  refine ⟨entry_generator i, fun u => ?_⟩
  have hb := shift_bounds bolzaRadius_pos bolzaRadius_lt_one
  have hd := diskMap_ne hb.1 hb.2 (axis i) (inside (ofDiskOpen u))
  have hv : point (turn i u).1 = diskMap (shift bolzaRadius) (rho ^ i.val) (point u.1) := rfl
  have hs : ((√scale : ℝ) : ℂ) = (1 + √2) * shift bolzaRadius := by
    rw [← shift_value]
    push_cast
    ring
  rw [hv, head, tail, silver_first, spoke_at, hs]
  simp only [map_mul, map_neg, Complex.conj_ofReal, map_add, map_one]
  have hd' : 1 - (shift bolzaRadius : ℂ) * conj (rho ^ i.val) * point u.1 ≠ 0 := hd
  unfold diskMap
  rw [div_mul_eq_mul_div, div_eq_iff hd']
  push_cast
  ring

theorem represented (g : Deck) : ∃ A B, Represents g.val A B := by
  obtain ⟨g, hg⟩ := g
  change ∃ A B, Represents g A B
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact ⟨_, _, represents_generator i⟩
  | one => exact ⟨_, _, represents_one⟩
  | mul x y _ _ hx hy =>
    obtain ⟨A, B, h⟩ := hx
    obtain ⟨A', B', h'⟩ := hy
    exact ⟨_, _, h.mul h'⟩
  | inv x _ hx =>
    obtain ⟨A, B, h⟩ := hx
    exact ⟨_, _, h.inv⟩

lemma point_injective : Function.Injective point := fun x y h => by
  have := congrArg coords h
  simpa using this

lemma Represents.unique {g g' : diskOpen ≃ₜ diskOpen} {A B : Cyclotomic}
    (h : Represents g A B) (h' : Represents g' A B) : g = g' := by
  ext1 u
  apply Subtype.ext
  apply point_injective
  exact mul_right_cancel₀ (denominator_ne h.entry u.2) ((h.law u).trans (h'.law u).symm)

theorem deck_free (g : Deck) (u : diskOpen) (h : g • u = u) : g = 1 := by
  obtain ⟨A, B, hg⟩ := represented g
  have hu : g.val u = u := h
  have e := hg.law u
  rw [hu] at e
  obtain ⟨hB, hA⟩ := fixed_trivial hg.entry u.2 e
  apply Subtype.ext
  ext1 v
  apply Subtype.ext
  apply point_injective
  have ev := hg.law v
  have hne := denominator_ne hg.entry v.2
  rw [hB, map_zero, zero_mul, zero_add, hA, add_zero, mul_comm] at ev
  rw [hB, map_zero, zero_mul, zero_add, hA] at hne
  exact mul_left_cancel₀ hne ev

lemma compact_radius {K : Set diskOpen} (hK : IsCompact K) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ u ∈ K, ‖point u.1‖ ≤ r := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, le_rfl, one_pos, by simp⟩
  have hc : Continuous fun u : diskOpen => ‖point u.1‖ :=
    continuous_norm.comp (continuous_subtypeVal.comp ofDiskOpen_continuous)
  obtain ⟨u, hu, hm⟩ := hK.exists_isMaxOn hne hc.continuousOn
  exact ⟨‖point u.1‖, norm_nonneg _, u.2, fun v hv => hm hv⟩

theorem head_bound {g : diskOpen ≃ₜ diskOpen} {A B : Cyclotomic} (h : Represents g A B)
    {u : diskOpen} {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) (hu : ‖point u.1‖ ≤ r)
    (hv : ‖point (g u).1‖ ≤ r) : ‖head A‖ ≤ 1 / ((1 - r) * (1 - r ^ 2)) := by
  set μ := conj (tail B) * point u.1 + conj (head A) with hμ
  have hn := moebius_norm h.entry (point u.1)
  rw [← h.law u, ← hμ, norm_mul, mul_pow] at hn
  have hg := denominator_gap h.entry hu
  rw [← hμ] at hg
  have h1 : 0 < 1 - r := by linarith
  have h2 : 0 < 1 - r ^ 2 := by nlinarith
  have hv2 : ‖point (g u).1‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hv 2
  have hm : ‖μ‖ ^ 2 * (1 - r ^ 2) ≤ 1 := by
    nlinarith [sq_nonneg ‖μ‖, sq_nonneg ‖point u.1‖]
  have hm' : ‖μ‖ * (1 - r ^ 2) ≤ 1 := by
    have h3 : 1 - r ^ 2 ≤ 1 := by nlinarith
    nlinarith [norm_nonneg μ, sq_nonneg (‖μ‖ * (1 - r ^ 2) - 1),
      mul_nonneg (norm_nonneg μ) h2.le]
  rw [le_div_iff₀ (mul_pos h1 h2)]
  calc ‖head A‖ * ((1 - r) * (1 - r ^ 2)) = ‖head A‖ * (1 - r) * (1 - r ^ 2) := by ring
    _ ≤ ‖μ‖ * (1 - r ^ 2) := mul_le_mul_of_nonneg_right hg h2.le
    _ ≤ 1 := hm'

instance deckDiscontinuous : ProperlyDiscontinuousSMul Deck diskOpen where
  finite_disjoint_inter_image := by
    intro K L hK hL
    obtain ⟨r, hr0, hr, hb⟩ := compact_radius (hK.union hL)
    choose A B hR using represented
    let f : Deck → Cyclotomic × Cyclotomic := fun g => (A g, B g)
    have hf : Function.Injective f := by
      intro g g' he
      have h1 : A g = A g' := congrArg Prod.fst he
      have h2 : B g = B g' := congrArg Prod.snd he
      apply Subtype.ext
      have := hR g'
      rw [← h1, ← h2] at this
      exact (hR g).unique this
    refine ((entry_finite (1 / ((1 - r) * (1 - r ^ 2)))).preimage hf.injOn).subset ?_
    rintro g ⟨_, ⟨u, hu, rfl⟩, hL'⟩
    exact ⟨(hR g).entry, head_bound (hR g) hr0 hr (hb u (Or.inl hu)) (hb _ (Or.inr hL'))⟩

instance deckCancel : IsCancelSMul Deck diskOpen where
  left_cancel' g _ _ h := MulAction.injective g h
  right_cancel' g g' u h := by
    have : (g'⁻¹ * g) • u = u := by rw [mul_smul, h, inv_smul_smul]
    exact (inv_mul_eq_one.mp (deck_free _ u this)).symm

end Wave3.Elliptic
