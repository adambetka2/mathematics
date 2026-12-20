module

public import ym_mass_gap.shift.halfplane
public import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# Positivity from the distinguished boundary

Use separate bounded analytic extensions of a two-variable reading.
To move a finite quadratic sum from the interior to the boundary,
minimize the off-diagonal part one variable at a time. There are only
N diagonal terms against N² terms in the sum.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
open Complex Set Filter
open scoped Topology ComplexConjugate

namespace YMMassGap.Shift.Wave

def axis (t : ℝ) : ℂ := t*I

theorem axis_mem (t : ℝ) : axis t ∈ closed := by simp [closed,axis]
theorem one_mem : (1:ℂ) ∈ closed := by simp [closed]
theorem conj_mem {z : ℂ} (h : z ∈ closed) : conj z ∈ closed := h

theorem Fast.of_bound {f : ℂ → ℂ} {M : ℝ} (hd : DiffContOnCl ℂ f half)
    (b : ∀ z ∈ closed, ‖f z‖ ≤ M) : Fast 0 f := ⟨hd,M,by simpa using b⟩

theorem Fast.conj {f : ℂ → ℂ} (h : Fast 0 f) :
    Fast 0 (fun z => starRingEnd ℂ (f (starRingEnd ℂ z))) := by
  obtain ⟨d,M,b⟩ := h
  have o : IsOpen half := isOpen_lt continuous_const continuous_re
  refine ⟨⟨fun z hz => ?_,?_⟩,M,fun z hz => ?_⟩
  · have e := (d.differentiableOn (starRingEnd ℂ z) (show starRingEnd ℂ z ∈ half from hz)
      ).differentiableAt (o.mem_nhds (show starRingEnd ℂ z ∈ half from hz))
    exact (differentiableAt_conj_conj_iff.mpr e).differentiableWithinAt
  · have u := d.continuousOn
    rw [close_half] at u ⊢
    exact continuous_conj.comp_continuousOn
      (u.comp continuous_conj.continuousOn (fun _ hz => conj_mem hz))
  · simpa using b _ (conj_mem hz)

def Harm (a : ℂ → ℝ) := ∃ f, Fast 0 f ∧ ∀ z, a z = (f z).re

variable {a b : ℂ → ℝ}

theorem Harm.add (ha : Harm a) (hb : Harm b) : Harm (fun z => a z + b z) := by
  obtain ⟨f,hf,ea⟩ := ha
  obtain ⟨g,hg,eb⟩ := hb
  exact ⟨_,hf.add hg,fun z => by simp [ea,eb]⟩

theorem Harm.mul (r : ℝ) (ha : Harm a) : Harm (fun z => r * a z) := by
  obtain ⟨f,hf,ea⟩ := ha
  exact ⟨_,hf.smul (r:ℂ),fun z => by simp [ea]⟩

theorem Harm.list {α : Type*} (L : List α) {v : α → ℂ → ℝ} (h : ∀ x, Harm (v x)) :
    Harm (fun z => (L.map fun x => v x z).sum) := by
  induction L with
  | nil => exact ⟨_,Fast.zero 0,by simp⟩
  | cons x L ih => exact (h x).add ih

theorem Harm.low (ha : Harm a) : ∃ t, a (axis t) ≤ a 1 + 1 := by
  obtain ⟨f,⟨d,M,b⟩,e⟩ := ha
  have df : DiffContOnCl ℂ (fun z => exp (-f z)) half :=
    differentiable_exp.diffContOnCl.comp d.neg (mapsTo_univ _ _)
  have ex (z : ℂ) : ‖exp (-f z)‖ = Real.exp (-(a z)) := by rw [e,norm_exp,neg_re]
  have bd (z : ℂ) (hz : z ∈ closed) : ‖exp (-f z)‖ ≤ Real.exp M := by
    rw [ex,Real.exp_le_exp,e]
    exact ((neg_le_abs _).trans (abs_re_le_norm _)).trans (by simpa using b _ hz)
  by_contra! h
  have bo (t : ℝ) : ‖exp (-f (t*I))‖ ≤ Real.exp (-(a 1+1)) := by
    rw [ex, Real.exp_le_exp]
    exact neg_le_neg (h t).le
  have u := (Fast.of_bound df bd).strong le_rfl bo 1 one_mem
  simp only [zero_mul,Real.exp_zero,one_mul,ex,Real.exp_le_exp] at u
  linarith

def total {α : Type*} (B : α → α → ℝ) (L : List α) :=
  (L.map fun x => (L.map fun y => B x y).sum).sum

theorem total_cons {α : Type*} (B : α → α → ℝ) (x : α) (L : List α) :
    total B (x::L) = B x x + (L.map fun y => B x y + B y x).sum + total B L := by
  simp only [total,List.map_cons,List.sum_cons,List.sum_map_add]
  ring

variable (A : ℂ → ℂ → ℝ)

def cross (L : List ℝ) (z : ℂ) :=
  (L.map fun x => A (axis x) z + A z (axis x)).sum

def score (L : List ℝ) (n : ℕ) :=
  total (fun x y => A (axis x) (axis y)) L + n * cross A L 1 + (n:ℝ)^2 * A 1 1

theorem replace_one (h : ∀ w ∈ closed, Harm (fun z => A w z + A z w))
    {M : ℝ} (diag : ∀ t, A (axis t) (axis t) ≤ M) (L : List ℝ) (n : ℕ) :
    ∃ t, score A (t::L) n ≤ score A L (n+1) + (M+1-A 1 1) := by
  have s : Harm (cross A L) := Harm.list L (v:=fun x z => A (axis x) z + A z (axis x))
    (fun x => h _ (axis_mem x))
  obtain ⟨t,ht⟩ := (s.add ((h _ one_mem).mul n)).low
  refine ⟨t,?_⟩
  simp only [score,total_cons,cross,List.map_cons,List.sum_cons,Nat.cast_succ] at ht ⊢
  simp only [List.sum_map_add] at ht ⊢
  linarith only [ht,diag t]

theorem minimum (h : ∀ w ∈ closed, Harm (fun z => A w z + A z w))
    {M : ℝ} (diag : ∀ t, A (axis t) (axis t) ≤ M)
    (pos : ∀ L, 0 ≤ total (fun x y => A (axis x) (axis y)) L) : 0 ≤ A 1 1 := by
  let c := M+1-A 1 1
  have b (n : ℕ) (L : List ℝ) : 0 ≤ score A L n + n*c := by
    induction n generalizing L with
    | zero => simpa [score] using pos L
    | succ n ih =>
      obtain ⟨t,ht⟩ := replace_one A h diag L n
      change score A (t::L) n ≤ score A L (n+1) + c at ht
      rw [Nat.cast_succ]
      linarith only [ih (t::L),ht]
  by_contra! bad
  obtain ⟨n,hn⟩ := exists_nat_gt (max 0 (c / -A 1 1))
  have p := lt_of_le_of_lt (le_max_left _ _) hn
  have u := (div_lt_iff₀ (neg_pos.mpr bad)).mp (lt_of_le_of_lt (le_max_right _ _) hn)
  have a := b n []
  simp only [score,total,cross,List.map_nil,List.sum_nil,mul_zero,zero_add] at a
  linarith only [a,mul_lt_mul_of_pos_left u p]


theorem total_le {α : Type*} {B C : α → α → ℝ} (h : ∀ x y, B x y ≤ C x y)
    (L : List α) : total B L ≤ total C L :=
  List.sum_le_sum fun x _ => List.sum_le_sum fun y _ => h x y

theorem Harm.const (r : ℝ) : Harm (fun _ => r) :=
  ⟨fun _ => r,Fast.of_bound (differentiable_const _).diffContOnCl
    (M:=‖(r:ℂ)‖) (fun _ _ => le_rfl),by simp⟩

abbrev Plane := ℂ → ℂ → ℂ
abbrev Edge := ℝ → ℝ → ℂ

structure Twin (K : Plane) : Prop where
  left : ∀ z ∈ closed, Fast 0 (fun w => K w z)
  right : ∀ w ∈ closed, Fast 0 (K w)
  bound : ∃ M : ℝ, ∀ w ∈ closed, ∀ z ∈ closed, ‖K w z‖ ≤ M

variable {K L : Plane} {B D : Edge} {v u : ℂ} {ε : ℝ}

theorem Twin.add (k : Twin K) (l : Twin L) : Twin (K+L) := by
  obtain ⟨M,b⟩ := k.bound
  obtain ⟨N,c⟩ := l.bound
  exact ⟨fun z hz => (k.left z hz).add (l.left z hz),
    fun w hw => (k.right w hw).add (l.right w hw), M+N,
    fun w hw z hz => (norm_add_le _ _).trans (add_le_add (b w hw z hz) (c w hw z hz))⟩

theorem Twin.mul (k : Twin K) (a : ℂ) : Twin (a • K) := by
  obtain ⟨M,b⟩ := k.bound
  refine ⟨fun z hz => (k.left z hz).smul a,fun w hw => (k.right w hw).smul a, ‖a‖*M,
    fun w hw z hz => ?_⟩
  simpa only [Pi.smul_apply,norm_smul] using mul_le_mul_of_nonneg_left (b w hw z hz) (norm_nonneg a)

def swap (K : Plane) : Plane := fun w z => conj (K (conj z) (conj w))

theorem Twin.swap (k : Twin K) : Twin (Wave.swap K) := by
  obtain ⟨M,b⟩ := k.bound
  refine ⟨fun z hz => (k.right _ (conj_mem hz)).conj,
    fun w hw => (k.left _ (conj_mem hw)).conj, M,fun w hw z hz => ?_⟩
  simpa [Wave.swap] using b _ (conj_mem hz) _ (conj_mem hw)

def Near (K : Plane) (B : Edge) (ε : ℝ) :=
  ∀ x y, ‖K (conj (axis x)) (axis y) - B x y‖ ≤ ε

/-- Only boundary values and one interior value are used. -/
def Lift (B : Edge) (v : ℂ) :=
  ∀ ε : ℝ, 0 < ε → ∃ K, Twin K ∧ Near K B ε ∧ ‖K 1 1 - v‖ ≤ ε

theorem Lift.add (p : Lift B v) (q : Lift D u) :
    Lift (fun x y => B x y + D x y) (v+u) := by
  intro ε he
  obtain ⟨K,k,b,b'⟩ := p (ε/2) (by positivity)
  obtain ⟨L,l,d,d'⟩ := q (ε/2) (by positivity)
  refine ⟨K+L,k.add l,fun x y => ?_,?_⟩
  · simp only [Pi.add_apply,add_sub_add_comm]
    exact (norm_add_le _ _).trans ((add_le_add (b x y) (d x y)).trans (by linarith))
  · simp only [Pi.add_apply,add_sub_add_comm]
    exact (norm_add_le _ _).trans ((add_le_add b' d').trans (by linarith))

theorem Lift.mul (p : Lift B v) (a : ℂ) :
    Lift (fun x y => a * B x y) (a*v) := by
  intro ε he
  have t : 0 < ‖a‖+1 := by positivity
  obtain ⟨K,k,b,c⟩ := p (ε/(‖a‖+1)) (by positivity)
  have f {x y : ℂ} (h : ‖x-y‖ ≤ ε/(‖a‖+1)) : ‖a*x-a*y‖ ≤ ε := by
    rw [← mul_sub,norm_mul]
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (norm_nonneg _)).trans ((le_div_iff₀' t).mp h)
  exact ⟨_,k.mul a,fun x y => f (b x y),f c⟩

theorem Lift.sub (p : Lift B v) (q : Lift D u) :
    Lift (fun x y => B x y - D x y) (v-u) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using p.add (q.mul (-1))

theorem Lift.star (p : Lift B v) :
    Lift (fun x y => conj (B y x)) (conj v) := by
  intro ε he
  obtain ⟨K,k,b,c⟩ := p ε he
  refine ⟨_,k.swap,fun x y => ?_,?_⟩
  · rw [Wave.swap,conj_conj,← map_sub,norm_conj]
    exact b y x
  · simpa only [Wave.swap,map_one,← map_sub,norm_conj] using c

theorem Twin.strong (k : Twin K) (h : ∀ x y, ‖K (conj (axis x)) (axis y)‖ ≤ ε) :
    ‖K 1 1‖ ≤ ε := by
  have hv (x) : ‖K (conj (axis x)) 1‖ ≤ ε := by
    simpa using (k.right _ (conj_mem (axis_mem x))).strong le_rfl (h x) 1 one_mem
  simpa using (k.left 1 one_mem).conj.strong le_rfl (fun x => by
    simpa only [norm_conj,axis] using hv x) 1 one_mem

theorem Lift.vanish (p : Lift B v) (h : ∀ x y, B x y = 0) : v = 0 := by
  apply norm_le_zero_iff.mp
  apply le_of_forall_pos_le_add
  intro ε he
  obtain ⟨K,k,b,c⟩ := p (ε/2) (by positivity)
  have a := k.strong (ε:=ε/2) (fun x y => by simpa [h] using b x y)
  linarith only [a,c,norm_le_norm_add_norm_sub (K 1 1) v,
    norm_le_norm_add_norm_sub' v (K 1 1),norm_sub_rev (K 1 1) v]

theorem Lift.unique (p : Lift B v) (q : Lift D u) (h : ∀ x y, B x y = D x y) : v = u :=
  sub_eq_zero.mp ((p.sub q).vanish (fun x y => sub_eq_zero.mpr (h x y)))

theorem Twin.positive (k : Twin K) (b : Near K B ε)
    (pos : ∀ L, 0 ≤ total (fun x y => (B x y).re) L) : 0 ≤ (K 1 1).re + ε := by
  let R : ℂ → ℂ → ℝ := fun w z => (K (conj w) z).re + ε
  obtain ⟨M,d⟩ := k.bound
  have hh (w) (hw : w ∈ closed) : Harm (fun z => R w z + R z w) := by
    have a : Harm (fun z => (K (conj w) z).re) := ⟨_,k.right _ (conj_mem hw),fun _ => rfl⟩
    have c : Harm (fun z => (K (conj z) w).re) :=
      ⟨_,(k.left _ hw).conj,fun _ => (conj_re _).symm⟩
    exact (a.add (Harm.const _)).add (c.add (Harm.const _))
  have dg (t) : R (axis t) (axis t) ≤ M+ε :=
    add_le_add ((re_le_norm _).trans (d _ (conj_mem (axis_mem t)) _ (axis_mem t))) le_rfl
  have compare (x y) : (B x y).re ≤ R (axis x) (axis y) := by
    have a := (neg_le_abs _).trans ((abs_re_le_norm _).trans (b x y))
    rw [sub_re] at a
    unfold R
    linarith
  simpa [R] using minimum R hh dg (fun L => (pos L).trans (total_le compare L))

theorem Lift.positive (p : Lift B v)
    (pos : ∀ L, 0 ≤ total (fun x y => (B x y).re) L) : 0 ≤ v.re := by
  apply le_of_forall_pos_le_add
  intro ε he
  obtain ⟨K,k,b,c⟩ := p (ε/2) (by positivity)
  have a := (re_le_norm _).trans c
  rw [sub_re] at a
  linarith only [k.positive b pos,a]

end YMMassGap.Shift.Wave
