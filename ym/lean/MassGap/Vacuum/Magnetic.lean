module

public import MassGap.Vacuum.Spacing
public import Mathlib.Tactic.LinearCombination

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
open Set Filter Topology
open YMMassGap.ContinuumTarget YMMassGap.Bending YMMassGap.Response

namespace YMMassGap.Vacuum.Magnetic

variable {ι A : Type} [Fintype ι] [CommRing A] [Algebra ℝ A]

def lap (X : ι → A →ₗ[ℝ] A) (f : A) := ∑ i, X i (X i f)
def grad (X : ι → A →ₗ[ℝ] A) (f g : A) := ∑ i, X i f * X i g

structure Core (ι A : Type) [Fintype ι] [CommRing A] [Algebra ℝ A] where
  X : ι → A →ₗ[ℝ] A
  avg : A →ₗ[ℝ] ℝ
  ℓ : A
  V : A
  E₀ : ℝ
  one : avg 1 = 1
  pos : ∀ f, 0 ≤ avg (f*f)
  product : ∀ i f g, X i (f*g) = X i f * g + f * X i g
  killing : ∀ i f, X i (lap X f) = lap X (X i f)
  parts : ∀ i f, avg (X i f) = -2 * avg (X i ℓ * f)
  ground : lap X ℓ + grad X ℓ ℓ = V - E₀ • (1:A)

namespace Core
variable (C : Core ι A)

def H (f : A) := -lap C.X f - (grad C.X C.ℓ f + grad C.X C.ℓ f)
def force (i : ι) := -C.X i C.V
def score (i : ι) := C.X i C.ℓ

theorem lap_product (f g : A) :
    lap C.X (f*g) = lap C.X f * g + f * lap C.X g +
      (grad C.X f g + grad C.X f g) := by
  unfold lap grad
  rw [Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [C.product,map_add,C.product,C.product]
  ring

theorem grad_comm (f g : A) : grad C.X f g = grad C.X g f :=
  Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem twice_grad (i : ι) (f g : A) :
    C.X i (grad C.X f g) + C.X i (grad C.X f g) =
      grad C.X (C.X i f) g + grad C.X (C.X i f) g +
      (grad C.X f (C.X i g) + grad C.X f (C.X i g)) := by
  have he := C.killing i (f*g)
  rw [C.lap_product,map_add,map_add,map_add,C.product,C.product,C.killing,C.killing,
      C.product] at he
  have add (a b : A) : lap C.X (a+b) = lap C.X a + lap C.X b := by
    simp [lap, map_add,Finset.sum_add_distrib]
  rw [add,C.lap_product,C.lap_product] at he
  linear_combination he

theorem commutator (i : ι) (f : A) :
    C.X i (C.H f) = C.H (C.X i f) -
      (grad C.X (C.score i) f + grad C.X (C.score i) f) := by
  unfold H score
  rw [map_sub,map_neg,map_add,C.killing,C.twice_grad]
  ring

theorem source (i : ι) : C.H (C.score i) = C.force i := by
  have h₀ : C.X i 1 = 0 := by
    have h := C.product i 1 1
    simp at h
    exact h
  have h := congrArg (C.X i) C.ground
  rw [map_add,C.killing,map_sub,map_smul,h₀,smul_zero,sub_zero] at h
  have h' := C.twice_grad i C.ℓ C.ℓ
  rw [C.grad_comm (C.X i C.ℓ) C.ℓ] at h'
  have two : ∀ a b : A, a+a = b+b → a = b := by
    intro a b hab
    have hk := congrArg (fun z : A => (1/2:ℝ) • z) hab
    rw [← two_smul ℝ a,← two_smul ℝ b,smul_smul,smul_smul,
      show (1/2:ℝ)*2 = 1 by norm_num,one_smul,one_smul] at hk
    exact hk
  unfold H force score
  rw [two _ _ h'] at h
  linear_combination -h

theorem green (f g : A) :
    C.avg (grad C.X f g) = C.avg (C.H f * g) := by
  unfold H lap grad
  simp only [sub_mul,add_mul,neg_mul,Finset.sum_mul,map_neg,map_sub,map_add,map_sum]
  rw [← Finset.sum_neg_distrib,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := C.parts i (C.X i f * g)
  rw [C.product,map_add,← mul_assoc] at h
  linarith only [h]

theorem contact (i : ι) :
    C.avg (grad C.X (C.score i) (C.score i)) = -C.avg (C.X i (C.force i))/2 := by
  rw [C.green,C.source,mul_comm (C.force i),C.parts,score]
  ring

def raw (f : A) (i : ι) := C.avg (grad C.X (C.X i f) (C.X i f))

def mixed (f : A) (i : ι) := C.avg (C.X i f * grad C.X (C.score i) f)

theorem bochner (f : A) :
    C.avg (C.H f * C.H f) = ∑ i, (C.raw f i - 2*C.mixed f i) := by
  rw [← C.green,C.grad_comm]
  unfold grad
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold raw mixed
  rw [C.commutator,sub_mul,add_mul,map_sub,map_add,C.green,
    mul_comm (grad C.X (C.score i) f)]
  ring

def contactCost (i : ι) := -C.avg (C.X i (C.force i))/2

def square (f : A) (i : ι) (u : A) :=
  ∑ j, C.avg ((C.X i f * C.X j f + C.X j u) * (C.X i f * C.X j f + C.X j u))

def reading (f : A) (i : ι) (a : ℝ) (u : A) :=
  C.raw f i + 2*C.avg (C.force i * u) - a*C.contactCost i - C.square f i u / a

def error (f : A) (i : ι) (a : ℝ) (u : A) :=
  ∑ j, let v := a • C.X j (C.score i) - (C.X i f * C.X j f + C.X j u)
       C.avg (v*v)

private theorem expand (a : ℝ) (x y : A) :
    C.avg ((a • x - y)*(a • x - y)) =
    a^2 * C.avg (x*x) + C.avg (y*y) - 2*a*C.avg (x*y) := by
  rw [sub_mul,mul_sub,mul_sub,smul_mul_assoc,mul_smul_comm,smul_smul,
    smul_mul_assoc,mul_smul_comm,mul_comm y x,map_sub,map_sub,map_sub,map_smul,map_smul]
  simp only [smul_eq_mul]
  ring

theorem error_identity (f : A) (i : ι) (a : ℝ) (u : A) :
    C.error f i a u = a^2*C.contactCost i + C.square f i u -
      2*a*(C.mixed f i + C.avg (C.force i * u)) := by
  have force := C.green (C.score i) u
  rw [C.source] at force
  unfold contactCost
  rw [← C.contact i,← force]
  unfold error square mixed grad
  rw [Finset.mul_sum,map_sum,map_sum,map_sum,Finset.mul_sum,← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp only
  rw [C.expand,mul_add (C.X j (C.score i)),map_add,
    show C.X j (C.score i) * (C.X i f * C.X j f) =
      C.X i f * (C.X j (C.score i) * C.X j f) by ring]

theorem exact_reading (f : A) (i : ι) {a : ℝ} (ha : 0 < a) (u : A) :
    C.raw f i - 2*C.mixed f i = C.reading f i a u + C.error f i a u / a := by
  rw [C.error_identity,reading]
  field_simp
  ring

theorem reading_le (f : A) (i : ι) {a : ℝ} (ha : 0 < a) (u : A) :
    C.reading f i a u ≤ C.raw f i - 2*C.mixed f i := by
  rw [C.exact_reading f i ha u]
  exact le_add_of_nonneg_right (div_nonneg (Finset.sum_nonneg fun _ _ => C.pos _) ha.le)

theorem measured (f : A) (a : ι → ℝ) (ha : ∀ i, 0 < a i) (u : ι → A) :
    ∑ i, C.reading f i (a i) (u i) ≤ C.avg (C.H f * C.H f) := by
  rw [C.bochner]
  exact Finset.sum_le_sum fun i _ => C.reading_le f i (ha i) (u i)

theorem wilson_contact {P : Type} [Fintype P] (i : ι) (b : ℝ) (W : P → A)
    (link : C.force i = b • (∑ p, C.X i (W p)))
    (eigen : ∀ p, C.X i (C.X i (W p)) = (-1/4:ℝ) • W p) :
    C.contactCost i = b/8 * ∑ p, C.avg (W p) := by
  simp only [contactCost,link,map_smul,map_sum,eigen,smul_eq_mul,← Finset.mul_sum]
  ring

def power (i : ι) := C.avg (C.force i * C.force i)
def stiffness (i : ι) := C.avg (grad C.X (C.force i) (C.force i))
def coupling (f : A) (i : ι) := C.avg (C.X i f * grad C.X (C.force i) f)
def quartic (f : A) (i : ι) := C.avg (C.X i f * (C.X i f * grad C.X f f))

theorem square_force (f : A) (i : ι) (r : ℝ) :
    C.square f i (r • C.force i) = C.quartic f i +
      2*r*C.coupling f i + r^2*C.stiffness i := by
  unfold square quartic coupling stiffness grad
  simp only [Finset.mul_sum,map_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul]
  have aux (x y z : A) :
      C.avg ((x*y+r • z)*(x*y+r • z)) =
        C.avg (x*(x*(y*y))) + 2*r*C.avg (x*(z*y)) + r^2*C.avg (z*z) := by
    have h := C.expand r z (-(x*y))
    rw [sub_neg_eq_add,neg_mul_neg,mul_neg,map_neg,add_comm (r • z),
      show x*y*(x*y) = x*(x*(y*y)) by ring, show z*(x*y) = x*(z*y) by ring] at h
    linarith only [h]
  exact aux _ _ _

def bound (f : A) (i : ι) (a : ℝ) :=
  C.raw f i - a*C.contactCost i - C.quartic f i/a +
    (a*C.power i-C.coupling f i)^2 / (a*C.stiffness i)

theorem force_square (f : A) (i : ι) {a : ℝ} (ha : 0 < a) (r : ℝ)
    (hd : 0 < C.stiffness i) :
    C.bound f i a - C.reading f i a (r • C.force i) =
    (a*C.power i-C.coupling f i-r*C.stiffness i)^2 / (a*C.stiffness i) := by
  rw [bound,reading,C.square_force,mul_smul_comm,map_smul,smul_eq_mul,power]
  field_simp
  ring

theorem force_bound (f : A) (i : ι) {a : ℝ} (ha : 0 < a) (hd : 0 < C.stiffness i) :
    C.bound f i a ≤ C.raw f i - 2*C.mixed f i := by
  let r := (a*C.power i-C.coupling f i)/C.stiffness i
  have he := C.force_square f i ha r hd
  rw [show r*C.stiffness i = a*C.power i-C.coupling f i from div_mul_cancel₀ _ hd.ne',
    sub_self,zero_pow (by decide : 2 ≠ 0),zero_div] at he
  rw [sub_eq_zero.mp he]
  exact C.reading_le f i ha _

def defect (i : ι) := C.stiffness i*C.contactCost i - C.power i^2
def spread (f : A) (i : ι) := C.stiffness i*C.quartic f i - C.coupling f i^2

theorem spread_nonneg (f : A) (i : ι) (hd : 0 < C.stiffness i) : 0 ≤ C.spread f i := by
  let r := -C.coupling f i / C.stiffness i
  have he : 0 ≤ C.square f i (r • C.force i) := Finset.sum_nonneg fun _ _ => C.pos _
  rw [C.square_force] at he
  have eq : C.quartic f i + 2*r*C.coupling f i + r^2*C.stiffness i =
      C.spread f i / C.stiffness i := by
    unfold r spread
    field_simp
    ring
  rw [eq] at he
  simpa only [div_mul_cancel₀ _ hd.ne'] using mul_nonneg he hd.le

theorem defect_nonneg (i : ι) (hd : 0 < C.stiffness i) : 0 ≤ C.defect i := by
  let r := C.power i / C.stiffness i
  have he : 0 ≤ ∑ j, C.avg ((r • C.X j (C.force i) - C.X j (C.score i)) *
      (r • C.X j (C.force i) - C.X j (C.score i))) := Finset.sum_nonneg fun _ _ => C.pos _
  simp only [C.expand,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    ← map_sum] at he
  have hi : C.avg (grad C.X (C.force i) (C.score i)) = C.power i := by
    rw [C.grad_comm,C.green,C.source,power]
  change 0 ≤ r^2*C.stiffness i + C.avg (grad C.X (C.score i) (C.score i)) -
    2*r*C.avg (grad C.X (C.force i) (C.score i)) at he
  rw [hi,show C.avg (grad C.X (C.score i) (C.score i)) = C.contactCost i from C.contact i] at he
  have eq : r^2*C.stiffness i + C.contactCost i - 2*r*C.power i =
      C.defect i / C.stiffness i := by
    unfold defect r
    field_simp
    ring
  rw [eq] at he
  simpa only [div_mul_cancel₀ _ hd.ne'] using mul_nonneg he hd.le

private theorem optimize {X Z Y : ℝ} (hz : 0 ≤ Z) (hy : 0 ≤ Y)
    (bound : ∀ a : ℝ, 0 < a → 2*a*X ≤ a^2*Z + Y) :
    X ≤ Real.sqrt (Z*Y) := by
  by_cases hx : 0 < X
  · rcases hz.eq_or_lt with h|h
    · have he := bound ((Y+1)/X) (by positivity)
      rw [← h,mul_zero,zero_add,mul_assoc,div_mul_cancel₀ _ hx.ne'] at he
      linarith
    · have he := bound (X/Z) (by positivity)
      field_simp at he
      apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
      rw [Real.sq_sqrt (mul_nonneg hz hy)]
      linarith only [he]
  · exact (le_of_not_gt hx).trans (Real.sqrt_nonneg _)

def upper (f : A) (i : ι) :=
  (C.power i * C.coupling f i + Real.sqrt (C.defect i * C.spread f i)) / C.stiffness i

theorem mixed_le (f : A) (i : ι) (hd : 0 < C.stiffness i) :
    C.mixed f i ≤ C.upper f i := by
  have h : C.stiffness i*C.mixed f i - C.power i*C.coupling f i ≤
      Real.sqrt (C.defect i * C.spread f i) := by
    apply optimize (C.defect_nonneg i hd) (C.spread_nonneg f i hd)
    intro a ha
    have hu := C.force_bound f i ha hd
    unfold bound at hu
    field_simp at hu
    unfold defect spread
    linarith only [hu]
  rw [upper,le_div_iff₀ hd]
  linarith only [h]

def floor (f : A) := ∑ i, (C.raw f i - 2*C.upper f i)

theorem certified (f : A) (hd : ∀ i, 0 < C.stiffness i) :
    C.floor f ≤ C.avg (C.H f * C.H f) := by
  rw [C.bochner]
  exact Finset.sum_le_sum fun i _ => by linarith only [C.mixed_le f i (hd i)]

end Core

structure Run (C : Core ι A) (S : Spectrum) (κ : ℝ) where
  state : ℝ → A
  pos : 0 < κ
  overlap : ∀ t u : ℝ, S.cut < t → S.cut < u →
    C.avg (state t * state u) = S.D (t+u)
  heat : ∀ (g : A) (t : ℝ), S.cut < t →
    HasDerivAt (fun s => C.avg (state s * g)) (-κ * C.avg (C.H (state t) * g)) t

namespace Run
variable {C : Core ι A} {S : Spectrum} {κ : ℝ} (P : Run C S κ)

theorem first {t u : ℝ} (ht : S.cut < t) (hu : S.cut < u) :
    S.N (t+u) = κ * C.avg (C.H (P.state t) * P.state u) := by
  have ha := (S.deriv (show S.cut < t+u by linarith [S.cut_nonneg])).comp t
    ((hasDerivAt_id' t).add_const u)
  have he : HasDerivAt (fun s => C.avg (P.state s * P.state u)) (-S.N (t+u)) t := by
    refine HasDerivAt.congr_of_eventuallyEq ?_
      ((lt_mem_nhds ht).mono fun s hs => P.overlap s u hs hu)
    simpa only [Function.comp_def,mul_one] using! ha
  linarith only [he.unique (P.heat (P.state u) t ht)]

theorem second_moment {t u : ℝ} (ht : S.cut < t) (hu : S.cut < u) :
    second S (t+u) = κ^2 * C.avg (C.H (P.state t) * C.H (P.state u)) := by
  have ha := (second_deriv S (show S.cut < t+u by linarith [S.cut_nonneg])).2.comp t
    ((hasDerivAt_id' t).add_const u)
  have he : HasDerivAt (fun s => κ * C.avg (P.state s * C.H (P.state u)))
      (-second S (t+u)) t := by
    have hc : (fun s => κ * C.avg (P.state s * C.H (P.state u))) =ᶠ[𝓝 t]
        (fun s => S.N (s+u)) := by
      filter_upwards [lt_mem_nhds ht] with s hs
      rw [mul_comm (P.state s),add_comm s u,P.first hu hs]
    refine HasDerivAt.congr_of_eventuallyEq ?_ hc
    simpa only [Function.comp_def,mul_one] using! ha
  linarith only [he.unique ((P.heat (C.H (P.state u)) t ht).const_mul κ)]

end Run

end YMMassGap.Vacuum.Magnetic
