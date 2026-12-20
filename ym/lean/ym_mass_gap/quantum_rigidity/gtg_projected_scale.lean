module

public import gromov.physics.yang_mills.defs
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-!
# The projected commutator and a dyadic comparison

* `colorFactor` derives the color contraction from a metric Lie algebra
  and a scalar Casimir matrix. `mixed_covariance` and `mixed_fraction`
  use the four explicit centered Gaussian pairings.
* `projected_pair` and `projected_lower` bound the error from integrating
  out independent random choices on a pair of disjoint regions.
* `dyadic_comparison` gives the doubling step from a lower estimate on
  measurements up to one fixed radius. `gtg_instance` gives the numerical
  part of the GTG hypothesis at one probe and cutoff if the energy bound
  at the first measured crossing is supplied.

The derivation of the short-distance estimates from the selected history
is on paper in `ym/notes/wightman/gtg-smoothed-history.md`. A uniform
lower bound on the late filtered energy remains open.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open Gromov.Physics Gromov.Physics.YangMills Real
open scoped InnerProductSpace
namespace YMMassGap.QuantumRigidity.GTGProjected

/-! ## The two-slot structure tensor -/

section

variable {d : ℕ} (L : MetricLieAlg d)

/-- Pairing of two structure tensors in the orthonormal frame. -/
def R (i j k l : Fin d) : ℝ :=
  euclInner (L.bracket (eVec i) (eVec j)) (L.bracket (eVec k) (eVec l))

/-- Symmetrization in the coordinates of the second color. -/
def S (i j k l : Fin d) : ℝ := (R L i j k l + R L i l k j)/2

lemma pairExchange (i j k l : Fin d) : R L i j k l = R L k l i j :=
  euclInner_comm _ _

lemma symmFirst (i j k l : Fin d) : S L i j k l = S L k j i l := by
  unfold S
  rw [pairExchange L i j k l,pairExchange L i l k j,add_comm]

lemma symmSecond (i j k l : Fin d) : S L i j k l = S L i l k j := by
  unfold S
  rw [add_comm]

lemma jacobiExchange (i j k l : Fin d) :
    R L i j k l - R L i l k j = R L i k j l := by
  rw [pairExchange L i l k j,pairExchange L i k j l]
  unfold R
  let X := eVec i
  let Y := eVec j
  let Z := eVec k
  let W := eVec l
  have ha := L.ad_invariant X Y (L.bracket Z W)
  have hb := L.ad_invariant Z Y (L.bracket X W)
  have hc := L.ad_invariant W Y (L.bracket X Z)
  rw [L.bracket_antisymm W Y,euclInner_neg_left] at hc
  rw [L.bracket_leibniz X Z W,L.bracket_antisymm (L.bracket X Z) W,
    euclInner_add_right,euclInner_neg_right] at ha
  change euclInner (L.bracket X Y) (L.bracket Z W) -
    euclInner (L.bracket Z Y) (L.bracket X W) =
    euclInner (L.bracket Y W) (L.bracket X Z)
  linarith only [ha,hb,hc]

def sumFour (f : Fin d → Fin d → Fin d → Fin d → ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ k, ∑ l, f i j k l

lemma swapFour (f : Fin d → Fin d → Fin d → Fin d → ℝ)
    (e : Equiv.Perm (Fin d × Fin d × Fin d × Fin d)) :
    sumFour f = ∑ x, f (e x).1 (e x).2.1 (e x).2.2.1 (e x).2.2.2 := by
  let g (x : Fin d × Fin d × Fin d × Fin d) := f x.1 x.2.1 x.2.2.1 x.2.2.2
  exact (show sumFour f = ∑ x, g x by simp only [Fintype.sum_prod_type,g,sumFour]).trans
    (Equiv.sum_comp e g).symm

theorem symmNorm :
    sumFour (fun i j k l => (S L i j k l)^2) =
      3/4 * sumFour (fun i j k l => (R L i j k l)^2) := by
  let f (i j k l : Fin d) := (R L i j k l)^2
  let e : Equiv.Perm (Fin d × Fin d × Fin d × Fin d) :=
    ⟨fun x => (x.1,x.2.2.2,x.2.2.1,x.2.1),fun x => (x.1,x.2.2.2,x.2.2.1,x.2.1),
      fun _ => rfl,fun _ => rfl⟩
  let a : Equiv.Perm (Fin d × Fin d × Fin d × Fin d) :=
    ⟨fun x => (x.1,x.2.2.1,x.2.1,x.2.2.2),fun x => (x.1,x.2.2.1,x.2.1,x.2.2.2),
      fun _ => rfl,fun _ => rfl⟩
  have hs : sumFour f = sumFour (fun i j k l => f i l k j) := by
    have hh := swapFour f e
    simp only [Fintype.sum_prod_type] at hh
    exact hh
  have ht : sumFour f = sumFour (fun i j k l => f i k j l) := by
    have hh := swapFour f a
    simp only [Fintype.sum_prod_type] at hh
    exact hh
  have h (i j k l : Fin d) :
      4 * (S L i j k l)^2 = 2 * f i j k l + 2 * f i l k j - f i k j l := by
    unfold f S
    rw [← jacobiExchange L i j k l]
    ring
  have htotal : 4 * sumFour (fun i j k l => (S L i j k l)^2) =
      2 * sumFour f + 2 * sumFour (fun i j k l => f i l k j) -
        sumFour (fun i j k l => f i k j l) := by
    simp only [sumFour, Finset.mul_sum,h,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  rw [← hs,← ht] at htotal
  change _ = 3/4 * sumFour f
  linarith only [htotal]

/-- Each column pair of the structure tensor has scalar Gram matrix. -/
def Casimir (c : ℝ) := ∀ u v : Fin d,
  ∑ i, ∑ j, (L.bracket (eVec i) (eVec j)) u * (L.bracket (eVec i) (eVec j)) v =
    if u = v then c else 0

lemma rawNorm {c : ℝ} (hc : Casimir L c) :
    sumFour (fun i j k l => (R L i j k l)^2) = d * c^2 := by
  let A (x : Fin d × Fin d) : Vec d := L.bracket (eVec x.1) (eVec x.2)
  have gram (u v : Fin d) : ∑ x, A x u * A x v = if u = v then c else 0 := by
    simp only [Fintype.sum_prod_type,A]
    exact hc u v
  let F (xy : (Fin d × Fin d) × Fin d × Fin d) (uv : Fin d × Fin d) :=
    A xy.1 uv.1 * A xy.2 uv.1 * (A xy.1 uv.2 * A xy.2 uv.2)
  have hf (u v : Fin d) : ∑ xy, F xy (u,v) = if u = v then c^2 else 0 := by
    rw [Fintype.sum_prod_type]
    have h (x y) : F (x,y) (u,v) = A x u * A x v * (A y u * A y v) := by unfold F; ring
    simp_rw [h,← Finset.mul_sum,← Finset.sum_mul,gram]
    split <;> ring
  calc
    _ = ∑ xy, ∑ uv, F xy uv := by
      simp only [sumFour, Fintype.sum_prod_type, F, R, euclInner, sq, Finset.sum_mul_sum,A]
    _ = ∑ uv, ∑ xy, F xy uv := Finset.sum_comm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp [hf]

/-- The two centered quadratic slots contribute the factor 3/4 after
Jacobi cancellation in the mixed Gaussian covariance. -/
theorem colorFactor {c : ℝ} (hc : Casimir L c) :
    sumFour (fun i j k l => (S L i j k l)^2) = 3/4 * d * c^2 := by
  rw [symmNorm,rawNorm L hc]
  ring

end

/-! ## Pairings of centered quadratic monomials -/

section

variable {d : ℕ} (L : MetricLieAlg d)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Indices are in the order pᵢ qⱼ pₖ qₗ. -/
abbrev Legs (n : ℕ) := Fin n × Fin n × Fin n × Fin n

def flipP (x : Legs d) : Legs d := (x.2.2.1, x.2.1, x.1, x.2.2.2)
def flipQ (x : Legs d) : Legs d := (x.1, x.2.2.2, x.2.2.1, x.2.1)
def coefficient (x : Legs d) := S L x.1 x.2.1 x.2.2.1 x.2.2.2

@[simp] lemma coefficient_p (x : Legs d) : coefficient L (flipP x) = coefficient L x :=
  symmFirst L _ _ _ _
@[simp] lemma coefficient_q (x : Legs d) : coefficient L (flipQ x) = coefficient L x :=
  symmSecond L _ _ _ _

/-- The basis vectors are products of centered quadratic monomials, one
in each input color. Each slot has two pairings between the two windows. -/
def Pairings (W W' : Legs d → E) (k : ℝ) : Prop :=
  ∀ x y, ⟪W x, W' y⟫_ℝ = k^4 * ((if y = x then 1 else 0) +
    (if y = flipP x then 1 else 0) + (if y = flipQ x then 1 else 0) +
    (if y = flipP (flipQ x) then 1 else 0))

def mixed (W : Legs d → E) : E := ∑ x, (coefficient L x / 2) • W x

lemma singlePair {W W' : Legs d → E} {k : ℝ} (h : Pairings W W' k) (x : Legs d) :
    ⟪W x, mixed L W'⟫_ℝ = 2 * k^4 * coefficient L x := by
  simp only [mixed,inner_sum,real_inner_smul_right,h _ _,mul_add,Finset.sum_add_distrib,
    mul_ite,mul_zero,mul_one,Finset.sum_ite_eq',Finset.mem_univ,ite_true,
    coefficient_p,coefficient_q]
  ring

theorem mixed_covariance {W W' : Legs d → E} {k c : ℝ} (hc : Casimir L c)
    (h : Pairings W W' k) :
    ⟪mixed L W, mixed L W'⟫_ℝ = 3/4 * d * c^2 * k^4 := by
  have hs : ∑ x : Legs d, (coefficient L x)^2 = 3/4 * d * c^2 := by
    simpa only [Legs,Fintype.sum_prod_type,coefficient,sumFour] using colorFactor L hc
  rw [← hs,Finset.sum_mul]
  rw [mixed,sum_inner]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [real_inner_smul_left,singlePair L h]
  ring

theorem mixed_fraction {W W' U U' : Legs d → E} {k c v r : ℝ} (hc : Casimir L c)
    (h : Pairings W W' k) (h0 : Pairings U U' v) (hk : k = r * v) :
    ⟪mixed L W, mixed L W'⟫_ℝ = r^4 * ⟪mixed L U, mixed L U'⟫_ℝ := by
  rw [mixed_covariance L hc h,mixed_covariance L hc h0,hk]
  ring

end

/-! ## Projecting to the original Wilson configuration -/

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : Submodule ℝ E) [K.HasOrthogonalProjection]

/-- At fixed bare field, disjoint noise cones give orthogonal residuals.
Projecting both readings therefore preserves their entire pairing. -/
theorem projected_pair (x y : E) (h : ⟪Kᗮ.starProjection x, Kᗮ.starProjection y⟫_ℝ = 0) :
    ⟪K.starProjection x, K.starProjection y⟫_ℝ = ⟪x, y⟫_ℝ := by
  have hp := Submodule.norm_sq_eq_add_norm_sq_starProjection (x-y) K
  rw [map_sub,map_sub,norm_sub_sq_real,norm_sub_sq_real (K.starProjection x),
    norm_sub_sq_real (Kᗮ.starProjection x),h] at hp
  linarith only [hp,Submodule.norm_sq_eq_add_norm_sq_starProjection x K,
    Submodule.norm_sq_eq_add_norm_sq_starProjection y K]

/-- Equality of two nearby reflected copies up to an error controls the
total unobserved variance of both copies, irrespective of history depth. -/
theorem projected_error (x y : E) (h : ⟪Kᗮ.starProjection x, Kᗮ.starProjection y⟫_ℝ = 0) :
    ‖x - y‖^2 = ‖K.starProjection x - K.starProjection y‖^2 +
      ‖Kᗮ.starProjection x‖^2 + ‖Kᗮ.starProjection y‖^2 := by
  rw [Submodule.norm_sq_eq_add_norm_sq_starProjection (x-y) K, map_sub, map_sub,
    norm_sub_sq_real (Kᗮ.starProjection x), h]
  ring

theorem projected_lower (x y : E) {v err : ℝ} (hv : v ≤ ‖x‖^2)
    (he : ‖x-y‖^2 ≤ err) (h : ⟪Kᗮ.starProjection x, Kᗮ.starProjection y⟫_ℝ = 0) :
    ‖Kᗮ.starProjection x‖^2 ≤ err ∧ v - err ≤ ‖K.starProjection x‖^2 := by
  rw [projected_error K x y h] at he
  have hres : ‖Kᗮ.starProjection x‖^2 ≤ err := by
    linarith only [he,sq_nonneg ‖K.starProjection x-K.starProjection y‖,
      sq_nonneg ‖Kᗮ.starProjection y‖]
  exact ⟨hres, by linarith only [hv,hres,
    Submodule.norm_sq_eq_add_norm_sq_starProjection x K]⟩

end

/-! ## A lower comparison through a physical radius -/

section

/-- s is the logarithm of the inverse spacing. -/
def radius (s : ℝ) (k : ℕ) := (2 : ℝ)^k * exp (-s)
def depth (s : ℝ) (k : ℕ) := s - k * log 2
def crossing (s t : ℝ) : ℕ := ⌈(s - t) / log 2⌉₊
def floorAt (c u : ℝ) := c / (1 + u)^2
def comparison (c s t : ℝ) (k : ℕ) :=
  floorAt c (depth s (min k (crossing s t)))

lemma depth_radius (s : ℝ) (k : ℕ) : exp (-depth s k) = radius s k := by
  rw [depth,radius,neg_sub,sub_eq_add_neg,exp_add,
    exp_natCast_mul,exp_log (by norm_num : (0:ℝ)<2)]

lemma depth_anti (s : ℝ) : Antitone (depth s) := by
  intro i j h
  exact sub_le_sub_left (mul_le_mul_of_nonneg_right (by exact_mod_cast h : (i:ℝ) ≤ j)
    (log_pos (by norm_num : (1:ℝ)<2)).le) _

lemma depth_iff (s t : ℝ) (k : ℕ) : depth s k ≤ t ↔ crossing s t ≤ k := by
  unfold crossing depth
  rw [Nat.ceil_le,div_le_iff₀ (log_pos (by norm_num : (1:ℝ)<2))]
  constructor <;> intro h <;> linarith

lemma first_depth {s t : ℝ} (hs : t ≤ s) :
    t - log 2 < depth s (crossing s t) ∧ depth s (crossing s t) ≤ t := by
  refine ⟨?_,(depth_iff _ _ _).mpr le_rfl⟩
  have hp := log_pos (by norm_num : (1:ℝ)<2)
  have hc := Nat.ceil_lt_add_one (div_nonneg (sub_nonneg.mpr hs) hp.le)
  have hm := mul_lt_mul_of_pos_right hc hp
  rw [add_mul,div_mul_cancel₀ _ hp.ne'] at hm
  unfold depth crossing
  linarith

theorem crossing_window {s t : ℝ} (hs : t ≤ s) :
    exp (-t) ≤ radius s (crossing s t) ∧ radius s (crossing s t) < 2 * exp (-t) := by
  have hh := first_depth hs
  rw [← depth_radius,← exp_log (by norm_num : (0:ℝ)<2),← exp_add]
  constructor
  · exact exp_le_exp.mpr (neg_le_neg hh.2)
  · apply exp_lt_exp.mpr
    linarith only [hh.1]

lemma safe_depth {s t : ℝ} (ht : log 2 ≤ t) (hs : t ≤ s) (k : ℕ) :
    0 < depth s (min k (crossing s t)) :=
  lt_of_lt_of_le ((sub_nonneg.mpr ht).trans_lt (first_depth hs).1)
    (depth_anti s (min_le_right k (crossing s t)))

lemma inverse_floor {c u : ℝ} (hc : 0 < c) (hu : 0 ≤ u) :
    1 / √(floorAt c u) = (1+u)/√c := by
  have h : 0 < 1+u := by positivity
  rw [floorAt, sqrt_div hc.le, sqrt_sq h.le]
  field_simp

lemma floor_antitone {c u v : ℝ} (hc : 0 < c) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    floorAt c v ≤ floorAt c u ↔ u ≤ v := by
  rw [floorAt,floorAt,div_le_div_iff₀ (by positivity) (by positivity),
    mul_le_mul_iff_right₀ hc]
  constructor
  · intro h
    by_contra! h'
    nlinarith only [h,hu,hv,h',mul_pos (sub_pos.mpr h') (show 0<2+u+v by positivity)]
  · intro h
    exact pow_le_pow_left₀ (by positivity) (by linarith) 2

lemma first_iff {c s t : ℝ} (hc : 0 < c) (ht : log 2 ≤ t) (hs : t ≤ s) (k : ℕ) :
    floorAt c t ≤ comparison c s t k ↔ crossing s t ≤ k := by
  have ht0 := (log_pos (by norm_num : (1:ℝ)<2)).le.trans ht
  rw [comparison,floor_antitone hc (safe_depth ht hs k).le ht0,depth_iff]
  simp

/-- The measurements need a lower bound through the crossing window. No monotonicity of the raw measurements is required. -/
theorem dyadic_comparison {c s t cN : ℝ} (hc : 0 < c) (ht : log 2 ≤ t) (hs : t ≤ s)
    (hn : 0 < cN) (A : ℕ → ℝ)
    (hA : ∀ k, radius s k ≤ 2 * exp (-t) → floorAt c (depth s k) ≤ A k) :
    let C := comparison c s t
    let Cstar := floorAt c t
    let β := s / cN
    let α := cN / √c
    let B := 1 / √c
    (∀ k, 0 < C k) ∧
    1 / √(C 0) = α*β+B ∧
    (∀ k, C k < Cstar → 1 / √(C (k+1)) = 1 / √(C k) - (α * log 2) / cN) ∧
    (∀ k, Cstar ≤ C k ↔ crossing s t ≤ k) ∧
    (∀ k, k ≤ crossing s t → C k ≤ A k) ∧
    Cstar ≤ A (crossing s t) := by
  intro C Cstar β α B
  have ht0 := (log_pos (by norm_num : (1:ℝ)<2)).le.trans ht
  have ha (k : ℕ) (hk : k ≤ crossing s t) : C k ≤ A k := by
    have hh : radius s k ≤ radius s (crossing s t) := by
      rw [← depth_radius,← depth_radius]
      exact exp_le_exp.mpr (neg_le_neg (depth_anti s hk))
    unfold C comparison
    rw [min_eq_left hk]
    exact hA k (hh.trans (crossing_window hs).2.le)
  have hi := first_iff hc ht hs
  refine ⟨?_,?_,?_,hi,ha,((hi _).mpr le_rfl).trans (ha _ le_rfl)⟩
  · intro k
    have hu := safe_depth ht hs k
    unfold C comparison floorAt
    positivity
  · simp only [C,comparison,zero_min,depth,Nat.cast_zero,zero_mul,sub_zero]
    rw [inverse_floor hc (ht0.trans hs)]
    unfold α β B
    field_simp
    ring
  · intro k hk
    have hlt : k < crossing s t := lt_of_not_ge <| fun he => hk.not_ge ((hi k).mpr he)
    unfold C comparison
    rw [inverse_floor hc (safe_depth ht hs (k+1)).le,
      inverse_floor hc (safe_depth ht hs k).le,
      min_eq_left (show k+1 ≤ crossing s t from hlt),min_eq_left hlt.le]
    unfold depth α
    push_cast
    field_simp
    ring

end

/-! ## The remaining numerical condition at the first crossing -/

section

/-- Conversion at the first measured crossing. The last premise is the
energy inequality for the filtered detector, independent of the lower
estimate on the mixed reading. This gives the entire numerical clause of
the GTG bridge at one detector, time and cutoff. -/
theorem gtg_instance {c s t cN μ κ mass V bend cA : ℝ} (hc : 0 < c)
    (ht : log 2 ≤ t) (hs : t ≤ s) (hn : 0 < cN) (hμ : 0 < μ)
    (hκ : 0 < κ) (hm : 0 < mass) (A : ℕ → ℝ)
    (hA : ∀ k, radius s k ≤ 2 * exp (-t) → floorAt c (depth s k) ≤ A k)
    (henergy : floorAt c t ≤ A (crossing s t) →
      μ / radius s (crossing s t) ≤ (bend + cA / 4 * κ * mass + V) / mass) :
    let α := cN / √c
    let B := 1 / √c
    let Cstar := floorAt c t
    μ / (2 * exp (-t)) ≤ (bend + cA / 4 * κ * mass + V) / mass ∧
    ∃ β : ℝ, 0 ≤ β ∧
    ∃ C : ℕ → ℝ, (∀ k, 0 < C k) ∧
      1 / √(C 0) ≤ α * β + B ∧
      (∀ k, C k < Cstar → 1 / √(C (k+1)) ≤ 1 / √(C k) - (α * log 2) / cN) ∧
      (∀ k, Cstar ≤ C k →
         -V / (κ * mass) ≤ cA / 4 + bend / (κ * mass) -
            (μ / ((2:ℝ)^k * exp (-cN * β))) / κ) := by
  intro α B Cstar
  obtain ⟨hp,h0,hd,hwhen,_,ha⟩ := dyadic_comparison hc ht hs hn A hA
  have he := henergy ha
  have hpos : 0 < radius s (crossing s t) := by unfold radius; positivity
  have hs0 := ((log_pos (by norm_num : (1:ℝ)<2)).le.trans ht).trans hs
  refine ⟨(div_le_div_of_nonneg_left hμ.le hpos (crossing_window hs).2.le).trans he,
    s/cN,div_nonneg hs0 hn.le,comparison c s t,hp,h0.le,
    fun k hk => (hd k hk).le,?_⟩
  intro k hk
  have hr : radius s (crossing s t) ≤ radius s k := by
    rw [← depth_radius,← depth_radius]
    exact exp_le_exp.mpr (neg_le_neg (depth_anti s ((hwhen k).mp hk)))
  have hb : -cN * (s / cN) = -s := by field_simp
  rw [hb]
  have hi := (div_le_div_of_nonneg_left hμ.le hpos hr).trans he
  let e := μ / radius s k
  change -V / (κ * mass) ≤ cA / 4 + bend / (κ * mass) - e / κ
  have hs' : e * mass ≤ bend + cA / 4 * κ * mass + V := (le_div_iff₀ hm).mp hi
  field_simp
  linarith only [hs']

end

end YMMassGap.QuantumRigidity.GTGProjected
