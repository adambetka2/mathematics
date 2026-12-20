module

public import ym_mass_gap.lattice.wilson4_d
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Algebra.Order.Ring.GeomSum
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-!
# Signed changes of a Wilson insertion under temporal plaquette rotations

* `kick_mark` is the group identity. `wilson_kick` uses the repository's
  periodic lattice conventions.
* `gram` and `one_link` compare microscopic differences with separated readings.
  `mix` is the finite positive mixture estimate. `from_blocks` permits ordered limits.
* `shell_signed` takes two radial integration by parts identities as inputs.
  `variance` checks the proper time variance identity given the representation.
* `moment_limit` proves concentration at an infimum without assuming an atom.
  `limit_reading` and `recurring_lower` give the numerical edge implications.

The passage from the actual stress lift to the spectral measure and the
derivation of the shell identities are discussed in
`ym/notes/wightman/gtg-temporal-plaquettes.md`. No lower bound uniform at
arbitrarily late separation is assumed to follow from these calculations.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace YMMassGap.QuantumRigidity.GTGTime

/-! ## Time translation as a gauge transformation and a rotation -/

section


section Local
variable {G X I B : Type*} [Group G]
    (step : X → I → X) (t : I) (U : X × I → G)

def next : X × I → G := fun e => U (step e.1 t,e.2)
def square (x : X) (i : I) : G :=
  U (x,t) * U (step x t,i) * (U (step x i,t))⁻¹ * (U (x,i))⁻¹
def kick : X × I → G := fun e => square step t U e.1 e.2 * U e

/-- An elementary time shift equals simultaneous rotation by the temporal
plaquettes, followed by a gauge change. All factors use the initial field. -/
theorem kick_eq :
    kick step t U = fun e => U (e.1,t) * next step t U e * (U (step e.1 e.2,t))⁻¹ := by
  funext e
  simp [kick,square,next]

theorem kick_time (x : X) : kick step t U (x,t) = U (x,t) := by
  rw [kick_eq]
  simp [next]

theorem kick_mark (O : (X × I → G) → B)
    (hinv : ∀ (g : X → G) (V : X × I → G),
      O (fun e => g e.1 * V e * (g (step e.1 e.2))⁻¹) = O V) :
    O (kick step t U) = O (next step t U) := by
  rw [kick_eq]
  exact hinv (fun x => U (x,t)) _

end Local

section Wilson
variable {L T : ℕ} [NeZero L] [NeZero T]
    {B : Type*} (U : Config4 L T)

theorem wilson_kick (O : Config4 L T → B)
    (hinv : ∀ (g : Site4 L T → SU2) V, O (gaugeTransform4 g V) = O V) :
    O (fun e => plaquetteHol4 U e.1 3 e.2 * U e) =
      O (fun e => U (stepSite4 e.1 3, e.2)) :=
  kick_mark stepSite4 (3 : Fin 4) U O hinv

end Wilson

end

/-! ## Comparison at one transfer ratio -/

section
open Finset

lemma unit_loss {u : ℝ} (hu : 0 ≤ u) (k : ℕ) :
    1-u^k ≤ k * (1-u) := by
  have h := one_add_mul_le_pow (by linarith : -2 ≤ u-1) k
  rw [add_sub_cancel] at h
  linarith

lemma reciprocal_loss {r a : ℝ} (hr : 0 < r)
    (lo : min 1 r ≤ a) (hi : a ≤ max 1 r) (k : ℕ) :
    |(a⁻¹)^k - 1| ≤ k * |1-r| * (1+(r⁻¹)^k) := by
  rcases le_total r 1 with h|h
  · rw [min_eq_right h] at lo
    rw [max_eq_left h] at hi
    have ha := hr.trans_le lo
    have u := one_le_pow₀ (one_le_inv₀ ha |>.mpr hi) (n:=k)
    rw [abs_of_nonneg (sub_nonneg.mpr u),abs_of_nonneg (sub_nonneg.mpr h)]
    have he : (r⁻¹)^k * (1-r^k) = (r⁻¹)^k-1 := by
      rw [mul_sub,mul_one,← mul_pow,inv_mul_cancel₀ hr.ne',one_pow]
    calc
      _ ≤ (r⁻¹)^k-1 :=
        sub_le_sub_right (pow_le_pow_left₀ (by positivity) (inv_anti₀ hr lo) _) _
      _ = _ := he.symm
      _ ≤ (r⁻¹)^k * (k * (1-r)) :=
        mul_le_mul_of_nonneg_left (unit_loss hr.le k) (by positivity)
      _ ≤ _ := by linarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) (sub_nonneg.mpr h)]
  · rw [min_eq_left h] at lo
    rw [max_eq_right h] at hi
    have ha := lt_of_lt_of_le zero_lt_one lo
    have u := pow_le_one₀ (inv_nonneg.mpr ha.le) (inv_le_one_of_one_le₀ lo) (n:=k)
    rw [abs_of_nonpos (sub_nonpos.mpr u),neg_sub,abs_of_nonpos (sub_nonpos.mpr h),neg_sub]
    have hv : 1 - r⁻¹ ≤ r - 1 := by
      field_simp
      linarith only [sq_nonneg (r-1)]
    calc
      _ ≤ 1 - (r⁻¹)^k := sub_le_sub_left (pow_le_pow_left₀ (by positivity)
        (inv_anti₀ ha hi) _) _
      _ ≤ k * (1-r⁻¹) := unit_loss (by positivity) k
      _ ≤ k * (r-1) := mul_le_mul_of_nonneg_left hv (by positivity)
      _ ≤ _ := le_mul_of_one_le_right (mul_nonneg (by positivity) (sub_nonneg.mpr h))
        (le_add_of_nonneg_right (by positivity))

def ratioMean (q : ℝ) (s : ℕ) := (∑ i ∈ range s, q^i) / s

lemma ratio_bounds {q : ℝ} (hq : 0 < q) {s : ℕ} (hs : 0 < s) :
    min 1 (q^s) ≤ ratioMean q s ∧ ratioMean q s ≤ max 1 (q^s) := by
  have hp : 0 < (s:ℝ) := by positivity
  have h (i : ℕ) (hi : i ∈ range s) :
      min 1 (q^s) ≤ q^i ∧ q^i ≤ max 1 (q^s) := by
    rcases le_total q 1 with h|h
    · exact ⟨min_le_of_right_le (pow_le_pow_of_le_one hq.le h (mem_range.mp hi).le),
        le_max_of_le_left (pow_le_one₀ hq.le h)⟩
    · exact ⟨min_le_of_left_le (one_le_pow₀ h),
        le_max_of_le_right (pow_le_pow_right₀ h (mem_range.mp hi).le)⟩
  rw [ratioMean,le_div_iff₀ hp,div_le_iff₀ hp]
  constructor
  · simpa [mul_comm] using sum_le_sum (s:=range s) (fun i hi => (h i hi).1)
  · simpa [mul_comm] using sum_le_sum (s:=range s) (fun i hi => (h i hi).2)

/-- A mode can grow or decrease on the finite torus. This estimate compares
the kth one-link difference with an s-link difference using positive even
moments and readings on either side of the insertion. -/
theorem one_link {q H : ℝ} (hq : 0 < q) (hH : 0 < H) {s : ℕ} (hs : 0 < s) (k : ℕ) :
    let a := H / s * (1-q^s)
    |(H * (1-q))^k - a^k| ≤
      (s / H) * k * (1+(q^s)⁻¹^k) * (1+a^(2*(k+1))) := by
  intro a
  obtain ⟨hl,hu⟩ := ratio_bounds hq hs
  have hp : 0 < ratioMean q s := lt_of_lt_of_le (by positivity) hl
  have hr := reciprocal_loss (pow_pos hq s) hl hu k
  have hu' : H * (1-q) = (ratioMean q s)⁻¹ * a := by
    apply mul_left_cancel₀ hp.ne'
    rw [mul_inv_cancel_left₀ hp.ne']
    dsimp [ratioMean,a]
    rw [← geom_sum_mul_neg]
    ring
  have ha : |1-q^s| = s / H * |a| := by
    dsimp [a]
    rw [abs_mul,abs_of_pos (by positivity : 0 < H/s)]
    field_simp
  have hm : |a|^(k+1) ≤ 1 + a^(2*(k+1)) := by
    have hc : a^(2*(k+1)) = (|a|^(k+1))^2 := by
      rw [mul_comm 2,pow_mul,← abs_pow,sq_abs]
    rw [hc]
    nlinarith only [sq_nonneg (|a|^(k+1)-1), sq_nonneg (|a|^(k+1))]
  rw [hu',mul_pow,← sub_one_mul,abs_mul,abs_pow]
  apply (mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ |a|^k)).trans
  rw [ha]
  calc
    _ = (s / H) * k * (1+(q^s)⁻¹^k) * |a|^(k+1) := by rw [pow_succ]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hm (by positivity)

end

/-! ## The pinned Gram matrix and positive mixtures -/

section
open scoped InnerProductSpace Topology
open Finset Filter

section Gram
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def velocity (H : ℝ) (x y : E) := H • (x-y)
def second (H : ℝ) (x y z : E) := H • (velocity H x y - velocity H y z)

/-- The three quantities use a single original pin pair. -/
theorem gram (H : ℝ) (x y z : E) (p : ℕ → ℝ)
    (h₀ : ⟪x,x⟫_ℝ = p 0) (h₁ : ⟪x,y⟫_ℝ = p 1) (h₂ : ⟪x,z⟫_ℝ = p 2)
    (h₂' : ⟪y,y⟫_ℝ = p 2) (h₃ : ⟪y,z⟫_ℝ = p 3) :
    ⟪x,velocity H x y⟫_ℝ = H * (p 0-p 1) ∧
    ‖velocity H x y‖^2 = H^2 * (p 0-2*p 1+p 2) ∧
    ⟪velocity H x y,second H x y z⟫_ℝ =
      H^3 * (p 0-3*p 1+3*p 2-p 3) := by
  have h₁' : ⟪y,x⟫_ℝ = p 1 := (real_inner_comm _ _).trans h₁
  rw [← real_inner_self_eq_norm_sq]
  simp only [second,velocity,real_inner_smul_left,real_inner_smul_right,
    inner_sub_left,inner_sub_right,h₀,h₁,h₁',h₂,h₂',h₃]
  exact ⟨True.intro,by ring,by ring⟩
end Gram

/-- Finite positive mixtures, including modes growing with displacement. -/
theorem mix {I : Type*} (S : Finset I) (w q : I → ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i) (hq : ∀ i ∈ S, 0 < q i)
    {H : ℝ} (hH : 0 < H) {s : ℕ} (hs : 0 < s) (k : ℕ) :
    let a := fun i => H / s * (1-(q i)^s)
    |(∑ i ∈ S, w i * (H * (1-q i))^k) - (∑ i ∈ S, w i * (a i)^k)| ≤
      (s / H) * k * ∑ i ∈ S, w i * (1+((q i)^s)⁻¹^k) * (1+(a i)^(2*(k+1))) := by
  intro a
  rw [← sum_sub_distrib,mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum (fun i hi => ?_)
  rw [← mul_sub,abs_mul,abs_of_nonneg (hw i hi)]
  apply (mul_le_mul_of_nonneg_left (one_link (hq i hi) hH hs k) (hw i hi)).trans_eq
  dsimp only [a]
  ring

/-- The box filter can be a nested limit. The second index gives the
macroscopic comparison lengths, tending to zero only after that limit. -/
theorem from_blocks {I J : Type*} {f : Filter I} {g : Filter J} [g.NeBot]
    {x : I → ℝ} {a e : J → I → ℝ} {A B : J → ℝ} {L : ℝ}
    (h : ∀ᶠ j in g, ∀ᶠ i in f, |x i - a j i| ≤ e j i)
    (ha : ∀ᶠ j in g, Tendsto (a j) f (𝓝 (A j)))
    (he : ∀ᶠ j in g, Tendsto (e j) f (𝓝 (B j)))
    (hu : Tendsto A g (𝓝 L)) (hv : Tendsto B g (𝓝 0)) :
    Tendsto x f (𝓝 L) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hp
  have h₁ := Metric.tendsto_nhds.mp hu (ε/3) (by positivity)
  have h₂ := hv.eventually (gt_mem_nhds (show (0:ℝ) < ε/3 by positivity))
  obtain ⟨j,hj,haj,hej,huj,hvj⟩ := (h.and (ha.and (he.and (h₁.and h₂)))).exists
  have h₃ := Metric.tendsto_nhds.mp haj (ε/3) (by positivity)
  have h₄ := hej.eventually (gt_mem_nhds (show B j < ε/3 from hvj))
  filter_upwards [hj,h₃,h₄] with i hi hi' hi''
  rw [← Real.dist_eq] at hi
  linarith only [hi,hi',hi'',huj,dist_triangle (x i) (a j i) L,dist_triangle (a j i) (A j) L]

end

/-! ## A signed combination with nonnegative shell weight -/

section
open Real MeasureTheory

/-- After two integrations by parts in energy the signed combination
is pointwise a fourth power of the invariant mass. -/
theorem shell_weight {E r m : ℝ} (h : E^2 = r^2 + m^2) :
    (6*E*r^5 + 35*E^3*r^3 + 15*E^5*r) -
    13*(2*E*r^5 + 5*E^3*r^3) + 35*E*r^5 = 15*m^4*E*r := by
  calc
    _ = 15*(E^2-r^2)^2*E*r := by ring
    _ = _ := by rw [h]; ring

/-- The factor 7 is the radial contribution to the second time moment. -/
theorem radial_part {t p l u v m : ℝ} (ht : 0 < t)
    (hu : t * (u-m^2*p) = 7*l) (hv : t * (v-m^2*l) = (u-m^2*p) + 7*u) :
    u - 7/t*l = m^2*p ∧
    v - 7/t*u - 7/t^2*l = m^2*l ∧
    t^2*v - 13*t*u + 35*l = t^2*m^2*l - 6*t*(u - 7/t*l) := by
  have hh := congrArg (fun x : ℝ => t*x) hv
  constructor
  · field_simp
    linarith only [hu]
  constructor
  · field_simp
    linarith only [hu,hh]
  · field_simp
    linarith only [hu,hh]

def signed (t l u v : ℝ) : ℝ := t^2*v - 13*t*u + 35*l

def firstWeight (E r : ℝ) := 2*E*r^5 + 5*E^3*r^3
def secondWeight (E r : ℝ) := 6*E*r^5 + 35*E^3*r^3 + 15*E^5*r

/-- The measure is the positive radial law in dE, including exp(-tE).
The last two equalities are the integration by parts inputs. -/
theorem shell_signed {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (E r : X → ℝ) {m t l u v : ℝ} (hm : ∀ x, (E x)^2 = (r x)^2+m^2)
    (ia : Integrable (fun x => firstWeight (E x) (r x)) μ)
    (ib : Integrable (fun x => secondWeight (E x) (r x)) μ)
    (ic : Integrable (fun x => E x*(r x)^5) μ)
    (hl : l = ∫ x, E x*(r x)^5 ∂μ)
    (hu : t*u = ∫ x, firstWeight (E x) (r x) ∂μ)
    (hv : t^2*v = ∫ x, secondWeight (E x) (r x) ∂μ) :
    signed t l u v = 15*m^4 * ∫ x, E x*r x ∂μ := by
  have hi : Integrable (fun x => secondWeight (E x) (r x) - 13 * firstWeight (E x) (r x)) μ :=
    ib.sub (ia.const_mul 13)
  rw [signed,mul_assoc 13,hl,hu,hv,← integral_const_mul,← integral_const_mul,
    ← integral_const_mul, ← integral_sub ib (ia.const_mul 13),
    ← integral_add hi (ic.const_mul 35)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [← mul_assoc (15*m^4),← mul_assoc (35:ℝ)]
  exact shell_weight (hm x)

theorem euler {L U V : ℝ → ℝ} {t : ℝ}
    (hL : HasDerivAt L (-U t) t) (hU : HasDerivAt U (-V t) t) :
    HasDerivAt (fun x => x^7 * L x) (7*t^6*L t - t^7*U t) t ∧
    HasDerivAt (fun x => 7*x^6*L x - x^7*U x)
      (t^5*signed t (L t) (U t) (V t) + (7*t^5*L t - t^6*U t)) t := by
  constructor
  · convert ((hasDerivAt_id' t).pow 7).mul hL using 1
    norm_num
    ring
  · have hh := ((((hasDerivAt_id' t).pow 6).const_mul 7).mul hL).sub
      (((hasDerivAt_id' t).pow 7).mul hU)
    rw [show t^5*signed t (L t) (U t) (V t) + (7*t^5*L t - t^6*U t) =
       (7 * (↑(6 : ℕ) * t^(6-1) * 1) * L t + 7*t^6*(-U t)) -
       (↑(7 : ℕ) * t^(7-1) * 1 * U t + t^7*(-V t)) by
         norm_num [signed]; ring]
    exact hh

end

/-! ## The ratio and its edge -/

section
open Real MeasureTheory Filter
open scoped Topology

def reading (t l u v : ℝ) := signed t l u v / (t^2 * l)

theorem split_reading {t l : ℝ} (ht : 0 < t) (hl : 0 < l) (u v : ℝ) :
    reading t l u v = v/l - 13 * t⁻¹ * (u/l) + 35 * t⁻¹^2 := by
  unfold reading signed
  field_simp

/-- Jensen on the proper time representation. The measure includes the
factor exp(-t² x) and is normalized. -/
theorem variance {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {x : X → ℝ} (hx : Integrable x μ)
    (hx₂ : Integrable (fun i => (x i)^2) μ) (t : ℝ) :
    4*t^2 * (∫ i, (x i)^2 ∂μ) - (2*t * (∫ i, x i ∂μ))^2 =
    4*t^2 * ∫ i, (x i - ∫ j, x j ∂μ)^2 ∂μ := by
  let a := ∫ j, x j ∂μ
  have h : ∀ i, (x i-a)^2 = (x i)^2 - (2*a)*x i + a^2 := fun _ => by ring
  have hi : Integrable (fun i => (x i)^2 - 2*a*x i) μ := hx₂.sub (hx.const_mul _)
  change 4*t^2 * (∫ i, (x i)^2 ∂μ) - (2*t * a)^2 =
    4*t^2 * ∫ i, (x i - a)^2 ∂μ
  simp_rw [h]
  rw [integral_add hi (integrable_const _),integral_sub hx₂ (hx.const_mul _),
    integral_const_mul,integral_const]
  simp [a]
  ring

/-- Transfer to the lower spectral edge once the first two moments
of the tilted positive measure converge. -/
theorem limit_reading {I : Type*} {f : Filter I} {t l u v : I → ℝ} {g : ℝ}
    (ht : Tendsto t f atTop) (hl : ∀ᶠ i in f, 0 < l i)
    (h₁ : Tendsto (fun i => u i / l i) f (𝓝 g))
    (h₂ : Tendsto (fun i => v i / l i) f (𝓝 (g^2))) :
    Tendsto (fun i => reading (t i) (l i) (u i) (v i)) f (𝓝 (g^2)) := by
  have hi := ht.inv_tendsto_atTop
  have hh := (h₂.sub (((tendsto_const_nhds (x:=(13:ℝ))).mul hi).mul h₁)).add
    ((tendsto_const_nhds (x:=(35:ℝ))).mul (hi.pow 2))
  simp only [mul_zero,zero_mul,sub_zero,zero_pow (by decide : 2 ≠ 0),add_zero] at hh
  refine hh.congr' ?_
  filter_upwards [ht.eventually (eventually_gt_atTop 0),hl] with i ti li
  exact (split_reading ti li (u i) (v i)).symm

/-- A recurring lower bound survives the ordered limits. -/
theorem recurring_lower {I : Type*} {f : Filter I} {q : I → ℝ} {g a : ℝ}
    (h : Tendsto q f (𝓝 (g^2))) (hg : 0 ≤ g)
    (ha : ∃ᶠ i in f, a ≤ q i) : √a ≤ g := by
  apply (sqrt_le_iff).mpr
  refine ⟨hg,le_of_not_gt (fun hl => ?_)⟩
  exact ha (h.eventually (gt_mem_nhds hl) |>.mono (fun i hi => not_le.mpr hi))

end

/-! ## Exponentially tilted spectral moments -/

section
open Real MeasureTheory Filter Set
open scoped Topology

section Tilt
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {E : X → ℝ} {g : ℝ}

def moment (μ : Measure X) (E : X → ℝ) (k : ℕ) (s : ℝ) :=
  ∫ x, (E x)^k * exp (-s * E x) ∂μ

def mass (μ : Measure X) (E : X → ℝ) (s : ℝ) := ∫ x, exp (-s * E x) ∂μ

omit [MeasurableSpace X] in
lemma weight_le_one (he : ∀ x, 0 ≤ E x) {s : ℝ} (hs : 0 ≤ s) (x : X) :
    exp (-s * E x) ≤ 1 :=
  exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) (he x))

lemma weight_int (hme : Measurable E) (he : ∀ x, 0 ≤ E x) {s : ℝ} (hs : 0 ≤ s) :
    Integrable (fun x => exp (-s * E x)) μ := by
  refine (integrable_const (1:ℝ)).mono' (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (exp_pos _).le]
  exact weight_le_one he hs x

omit [IsFiniteMeasure μ] in
lemma moment_int (hme : Measurable E) (he : ∀ x, 0 ≤ E x) {s : ℝ} (hs : 0 ≤ s)
    (k : ℕ) (hi : Integrable (fun x => (E x)^k) μ) :
    Integrable (fun x => (E x)^k * exp (-s * E x)) μ := by
  refine hi.mono' (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
  have hp := pow_nonneg (he x) k
  rw [Real.norm_of_nonneg (mul_nonneg hp (exp_pos _).le)]
  exact mul_le_of_le_one_right hp (weight_le_one he hs x)

lemma near_mass (hme : Measurable E) (he : ∀ x, 0 ≤ E x) {s : ℝ} (hs : 0 ≤ s) (b : ℝ) :
    μ.real {x | E x < b} * exp (-s*b) ≤ mass μ E s := by
  have hm : MeasurableSet {x | E x < b} := measurableSet_lt hme measurable_const
  have hi := weight_int (μ:=μ) hme he hs
  rw [mass,← smul_eq_mul,← setIntegral_const]
  refine le_trans ?_ (setIntegral_le_integral (s:={x | E x < b}) hi (Filter.Eventually.of_forall fun x => (exp_pos _).le))
  apply setIntegral_mono_on (integrable_const _).integrableOn hi.integrableOn hm
  intro x hx
  exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left (show E x < b from hx).le (neg_nonpos.mpr hs))

lemma moment_bound (hme : Measurable E) (h : ∀ x, g ≤ E x) (hg : 0 ≤ g)
    {s : ℝ} (hs : 0 ≤ s) (k : ℕ) (hi : Integrable (fun x => (E x)^k) μ)
    {b : ℝ} (hb : g < b) :
    g^k * mass μ E s ≤ moment μ E k s ∧
    moment μ E k s ≤ b^k * mass μ E s + (∫ x, (E x)^k ∂μ) * exp (-s*b) := by
  have he (x : X) := hg.trans (h x)
  have hw := weight_int (μ:=μ) hme he hs
  have hx := moment_int hme he hs k hi
  unfold mass moment
  rw [← integral_const_mul,← integral_const_mul,← integral_mul_const,
    ← integral_add (hw.const_mul _) (hi.mul_const _)]
  constructor
  · exact integral_mono (hw.const_mul _) hx (fun x =>
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hg (h x) _) (exp_pos _).le)
  refine integral_mono hx ((hw.const_mul _).add (hi.mul_const _)) (fun x => ?_)
  dsimp only
  rcases le_total (E x) b with h'|h'
  · exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (he x) h' k) (exp_pos _).le)
      (mul_nonneg (pow_nonneg (he x) k) (exp_pos _).le)
  · exact le_add_of_nonneg_of_le (mul_nonneg (pow_nonneg (hg.trans hb.le) k)
      (exp_pos _).le) (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left h' (neg_nonpos.mpr hs))) (pow_nonneg (he x) k))

end Tilt

end

/-! ## No atom is required -/

section
open Real MeasureTheory Filter Set
open scoped Topology

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {E : X → ℝ} {g : ℝ}

/-- The minimum can be an infimum without an atom. The finite reference
measure includes any fixed positive amount of time damping. -/
theorem moment_limit (hme : Measurable E) (h : ∀ x, g ≤ E x) (hg : 0 ≤ g)
    (edge : ∀ b > g, 0 < μ.real {x | E x < b})
    (k : ℕ) (hi : Integrable (fun x => (E x)^k) μ) :
    Tendsto (fun s => moment μ E k s / mass μ E s) atTop (𝓝 (g^k)) := by
  have he (x : X) := hg.trans (h x)
  have hmass {s : ℝ} (hs : 0 ≤ s) : 0 < mass μ E s :=
    lt_of_lt_of_le (mul_pos (edge _ (lt_add_one g)) (exp_pos _)) (near_mass hme he hs _)
  apply tendsto_order.mpr
  constructor
  · intro l hl
    filter_upwards [eventually_ge_atTop (0:ℝ)] with s hs
    exact hl.trans_le ((le_div_iff₀ (hmass hs)).mpr
      (moment_bound hme h hg hs k hi (lt_add_one g)).1)
  intro z hz
  have hc : Tendsto (fun b : ℝ => b^k) (𝓝[>] g) (𝓝 (g^k)) :=
    (continuousAt_id.pow k).continuousWithinAt
  have hr : ∀ᶠ b in 𝓝[>] g, g < b := self_mem_nhdsWithin
  obtain ⟨b,hb,hb'⟩ := (hr.and (hc.eventually (gt_mem_nhds hz))).exists
  change g < b at hb
  obtain ⟨a,ha,hab⟩ := exists_between hb
  let p := μ.real {x | E x < a}
  have hp : 0 < p := edge a ha
  let M := ∫ x, (E x)^k ∂μ
  have hM : 0 ≤ M := integral_nonneg (fun x => pow_nonneg (he x) k)
  have ht : Tendsto (fun s => exp (-(s*(b-a)))) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (tendsto_id.atTop_mul_const (sub_pos.mpr hab)))
  have ht' : Tendsto (fun s => b^k + M/p * exp (-(s*(b-a)))) atTop (𝓝 (b^k)) := by
    simpa using (tendsto_const_nhds (x:=b^k)).add ((tendsto_const_nhds (x:=M/p)).mul ht)
  filter_upwards [eventually_ge_atTop (0:ℝ),ht'.eventually (gt_mem_nhds hb')] with s hs hx
  refine lt_of_le_of_lt ?_ hx
  rw [div_le_iff₀ (hmass hs),add_mul]
  apply (moment_bound hme h hg hs k hi hb).2.trans
  apply add_le_add_right
  have hn : p * exp (-s*a) ≤ mass μ E s := near_mass hme he hs a
  apply le_trans _ (mul_le_mul_of_nonneg_left hn (show 0 ≤ M/p*exp (-(s*(b-a))) by positivity))
  apply le_of_eq
  change M * _ = _
  rw [show -s*b = -(s*(b-a)) + -s*a by ring,exp_add]
  field_simp

end

end YMMassGap.QuantumRigidity.GTGTime
