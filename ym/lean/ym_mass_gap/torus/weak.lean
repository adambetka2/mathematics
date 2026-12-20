module

public import ym_mass_gap.torus.flat
public import ym_mass_gap.torus.ladder

/-!
# Every fixed box fails at weak coupling

The vacuum energy of a spatial volume is bounded by the integral of one
plaquette weight per spatial link. The partition function is bounded below by
the volume of nearly flat fields. As the coupling grows, the two bounds differ
by a power of the coupling, because the gauge fields on a torus have flat
directions in which the curvature is quadratic. So the thermal excess of any
fixed box grows without bound and the two-box comparison must fail.

Hence for every compact simple group each block length has a coupling at
which the pressure is exactly at the threshold. These couplings increase with
the length. They tend to infinity if and only if every coupling has a gap.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open MeasureTheory Set Real Topology Filter
open Gromov.Quantum.ThermalScale YMMassGap.RigidityStep

namespace YMMassGap.Torus

/-! ## The vacuum energy -/

section Chain
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {K : X → X → ℝ}

theorem iter_le (hc : Continuous (fun p : X × X => K p.1 p.2)) (pos : ∀ x y, 0 ≤ K x y)
    {J S : ℝ} (hS : ∀ x y, K x y ≤ S) (S0 : 0 ≤ S) (hJ : ∀ x, ∫ y, K x y ∂μ ≤ J) (n : ℕ) (x y : X) :
    iter μ K n x y ≤ J^n * S := by
  have J0 : 0 ≤ J := (integral_nonneg fun y => pos x y).trans (hJ x)
  induction n generalizing x with
  | zero => simpa [iter] using hS x y
  | succ n ih =>
    have c : Continuous fun z => K x z := hc.comp (continuous_const.prodMk continuous_id)
    have ci₁ : Continuous fun z => K x z * iter μ K n z y :=
      c.mul ((iter_cont (μ := μ) hc n).comp (continuous_id.prodMk continuous_const))
    calc
      _ ≤ ∫ z, K x z * (J^n*S) ∂μ := integral_mono (ci ci₁) ((ci c).mul_const _) fun z =>
        mul_le_mul_of_nonneg_left (ih z) (pos x z)
      _ ≤ J * (J^n*S) := by
        rw [integral_mul_const]
        exact mul_le_mul_of_nonneg_right (hJ x) (by positivity)
      _ = _ := by ring

theorem circle_le (hc : Continuous (fun p : X × X => K p.1 p.2)) (pos : ∀ x y, 0 ≤ K x y)
    {J S : ℝ} (hS : ∀ x y, K x y ≤ S) (S0 : 0 ≤ S) (hJ : ∀ x, ∫ y, K x y ∂μ ≤ J) (n : ℕ) :
    circle μ K (n+1) ≤ J^n * S := by
  rw [circle_eq hc]
  refine (integral_mono (ci ((iter_cont hc n).comp (continuous_id.prodMk continuous_id)))
    (integrable_const (J^n*S)) fun x => iter_le hc pos hS S0 hJ n x x).trans_eq ?_
  simp

omit [CompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [OpensMeasurableSpace X] in
theorem row_cont (hc : Continuous (fun p : X × X => K p.1 p.2)) (x : X) : Continuous (K x) :=
  hc.comp (continuous_const.prodMk continuous_id)

end Chain

/-- A level below a linear bound has at most its slope. -/
theorem level_le {A : ℕ → ℝ} {r a c : ℝ} (h : Line A r) (up : ∀ t : ℕ, 3 ≤ t → A t ≤ t*a + c) :
    r ≤ a := by
  by_contra! lt
  obtain ⟨n,hn⟩ := exists_nat_gt (c/(r-a))
  rw [div_lt_iff₀ (sub_pos.mpr lt)] at hn
  have p := h.pos (n+3) (by omega)
  have q := up (n+3) (by omega)
  push_cast at p q
  linarith only [p,q,hn,lt]

/-! ## One plaquette weight per spatial link -/

section Vacuum
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {ν : Measure G}
  [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant] [ν.IsInvInvariant]
  (A : Action G)

/-- The integral of the weight of one plaquette. -/
def weight (A : Action G) (ν : Measure G) : ℝ := ∫ g, exp (-A.E g) ∂ν

theorem weight_pos [ν.IsOpenPosMeasure] : 0 < weight A ν :=
  cp_pos (a := 1) (f := fun g => exp (-A.E g)) A.cont.neg.rexp (fun _ => (exp_pos _).le) (exp_pos _)

theorem weight_shift (a b : G) : ∫ y, exp (-A.E (a * y⁻¹ * b)) ∂ν = weight A ν := by
  have m : MeasurePreserving (fun y : G => a * y⁻¹ * b) ν ν :=
    ((measurePreserving_mul_right ν b).comp (measurePreserving_mul_left ν a)).comp
      (Measure.measurePreserving_inv ν)
  have c : Continuous fun g => exp (-A.E g) := A.cont.neg.rexp
  unfold weight
  conv_rhs => rw [← m.map_eq, integral_map m.measurable.aemeasurable c.aestronglyMeasurable]

variable {V : Type} [Fintype V] (s : Fin 3 → V → V)

theorem energy_nonneg (pos : ∀ g, 0 ≤ A.E g) (plain : ∀ g, A.link g = 0) {W ι : Type} [Fintype W]
    [Fintype ι] (u : ι → W → W) (U : W × ι → G) : 0 ≤ energy A u U := by
  unfold energy
  simp only [plain, Finset.sum_const_zero, add_zero]
  exact div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => pos _) two_pos.le

/-- The plaquettes between two slices only. -/
def loose (x y : Slice G V) (g : Verticals G V) : ℝ :=
  ∏ l : V × Fin 3, exp (-A.E (x l * g (s l.2 l.1) * (y l)⁻¹ * (g l.1)⁻¹))

theorem loose_cont (x : Slice G V) :
    Continuous fun p : Slice G V × Verticals G V => loose A s x p.1 p.2 := by
  have := A.cont
  unfold loose
  fun_prop

theorem loose_ge (pos : ∀ g, 0 ≤ A.E g) (plain : ∀ g, A.link g = 0) (x y : Slice G V)
    (g : Verticals G V) : exp (-(stepEnergy A s x y g)) ≤ loose A s x y g := by
  have a := energy_nonneg A pos plain s x
  have b := energy_nonneg A pos plain s y
  have c : vertical A s x y g =
      ∑ l : V × Fin 3, A.E (x l * g (s l.2 l.1) * (y l)⁻¹ * (g l.1)⁻¹) := by
    unfold vertical
    rw [Fintype.sum_prod_type]
    simp only [plain, add_zero]
  unfold loose
  rw [← exp_sum, Finset.sum_neg_distrib, ← c]
  refine exp_le_exp.mpr ?_
  unfold stepEnergy
  linarith only [a,b]

theorem loose_int (x : Slice G V) (g : Verticals G V) :
    ∫ y, loose A s x y g ∂links ν (V × Fin 3) = weight A ν ^ (3 * Fintype.card V) := by
  have e := integral_fintype_prod_eq_prod (μ := fun _ : V × Fin 3 => ν)
    (fun l y => exp (-A.E (x l * g (s l.2 l.1) * y⁻¹ * (g l.1)⁻¹)))
  refine e.trans ?_
  simp_rw [weight_shift]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, mul_comm]

/-- Without the plaquettes inside the slices the others are independent. -/
theorem kern_mass (pos : ∀ g, 0 ≤ A.E g) (plain : ∀ g, A.link g = 0) (x : Slice G V) :
    ∫ y, kern A s ν x y ∂links ν (V × Fin 3) ≤ weight A ν ^ (3 * Fintype.card V) := by
  have fc := loose_cont A s x
  have h₁ (y : Slice G V) : kern A s ν x y ≤ ∫ g, loose A s x y g ∂links ν V := by
    have c₁ : Continuous fun g : Verticals G V => exp (-(stepEnergy A s x y g)) :=
      (step_cont (x := fun _ : Verticals G V => x) (y := fun _ => y) (g := fun g => g) A s
        continuous_const continuous_const continuous_id).neg.rexp
    have c₂ : Continuous fun g : Verticals G V => loose A s x y g :=
      fc.comp (continuous_const.prodMk continuous_id)
    unfold kern
    exact integral_mono (ci c₁) (ci c₂) fun g => loose_ge A s pos plain x y g
  have k₁ : Continuous (kern A s ν x) := row_cont (kern_cont A s) x
  have k₂ : Continuous fun y : Slice G V => ∫ g, loose A s x y g ∂links ν V := cp fc
  have swap : ∫ y, ∫ g, loose A s x y g ∂links ν V ∂links ν (V × Fin 3) =
      ∫ g, ∫ y, loose A s x y g ∂links ν (V × Fin 3) ∂links ν V :=
    integral_integral_swap (f := loose A s x) (ci fc)
  have last : ∫ g, ∫ y, loose A s x y g ∂links ν (V × Fin 3) ∂links ν V =
      weight A ν ^ (3 * Fintype.card V) := by
    rw [integral_congr_ae (Eventually.of_forall fun g => loose_int A s x g), integral_const,
      probReal_univ, one_smul]
  have first : ∫ y, kern A s ν x y ∂links ν (V × Fin 3) ≤
      ∫ y, ∫ g, loose A s x y g ∂links ν V ∂links ν (V × Fin 3) := integral_mono (ci k₁) (ci k₂) h₁
  exact first.trans (swap.trans last).le

/-- Cutting a single temporal seam leaves three independent plaquette
integrals per spatial site and remaining step. -/
theorem cut_le [ν.IsOpenPosMeasure] (pos : ∀ g, 0 ≤ A.E g) (plain : ∀ g, A.link g = 0)
    (a b c t : ℕ) (ht : 0 < t) :
    table A ν a b c t ≤ (2*(t:ℝ)-1) * (3 * (2*a*(2*b)*(2*c) : ℕ) * log (weight A ν)) := by
  let J := weight A ν ^ (3 * Fintype.card (Cube (2*a) (2*b) (2*c)))
  have card : Fintype.card (Cube (2*a) (2*b) (2*c)) = 2*a*(2*b)*(2*c) := by
    simp [Cube, mul_assoc]
  have l : log J = 3 * (2*a*(2*b)*(2*c) : ℕ) * log (weight A ν) := by
    unfold J
    rw [log_pow, card]
    push_cast
    ring
  have e : torus A ν (2*a) (2*b) (2*c) (2*t) ≤ J^(2*t-1) * 1 := by
    rw [torus_cyl, part_circle, show 2*t = (2*t-1)+1 by omega]
    refine circle_le (kern_cont A _) (fun x y => (kern_pos A _ x y).le) (fun x y => ?_)
      zero_le_one (fun x => kern_mass A _ pos plain x) (2*t-1)
    have sc : Continuous fun g : Verticals G (Cube (2*a) (2*b) (2*c)) =>
        exp (-(stepEnergy A (shift₃ (2*a) (2*b) (2*c)) x y g)) :=
      (step_cont A _ continuous_const continuous_const continuous_id).neg.rexp
    refine (integral_mono (ci sc) (integrable_const (1:ℝ)) fun g => ?_).trans_eq (by simp)
    refine exp_le_one_iff.mpr ?_
    have p := energy_nonneg A pos plain (shift₃ (2*a) (2*b) (2*c)) x
    have q := energy_nonneg A pos plain (shift₃ (2*a) (2*b) (2*c)) y
    have v : 0 ≤ vertical A (shift₃ (2*a) (2*b) (2*c)) x y g := by
      unfold vertical
      simp only [plain, add_zero]
      exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => pos _
    unfold stepEnergy
    linarith only [p,q,v]
  rw [mul_one] at e
  have := log_le_log (torus_pos A (2*a) (2*b) (2*c) (2*t)) e
  rw [log_pow, Nat.cast_sub (by omega)] at this
  rw [l] at this
  push_cast at this ⊢
  exact this

/-- The vacuum level of a spatial grid with V sites is at most that of 3V
independent plaquettes per link of time. -/
theorem vacuum_le [ν.IsOpenPosMeasure] (pos : ∀ g, 0 ≤ A.E g) (plain : ∀ g, A.link g = 0)
    (a b c : ℕ) {r : ℝ} (h : Line (table A ν a b c) r) :
    r ≤ 2 * (3 * (2*a*(2*b)*(2*c) : ℕ) * log (weight A ν)) := by
  refine level_le h (c := -(3 * (2*a*(2*b)*(2*c) : ℕ) * log (weight A ν))) fun t ht => ?_
  linarith only [cut_le A (ν := ν) pos plain a b c t (by omega)]

end Vacuum

/-! ## Comparison of the two bounds -/

section Growth
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

/-- A group of dimension d in terms of the size δ of its elements. The plaquette
energy is of the order of the squared size, the sets N r lie in the balls of
radius r and have comparable volume, and a plaquette with two seam links in
N ρ and errors in N ρ² has an energy of order ρ⁴. -/
structure Sized (A : Action G) (ν : Measure G) where
  plain : ∀ g, A.link g = 0
  δ : G → ℝ
  cont : Continuous δ
  nonneg : ∀ g, 0 ≤ δ g
  mul : ∀ g h, δ (g*h) ≤ δ g + δ h
  inv : ∀ g, δ g⁻¹ = δ g
  conj : ∀ g h, δ (h*g*h⁻¹) = δ g
  one : δ 1 = 0
  N : ℝ → Set G
  closed : ∀ r, IsClosed (N r)
  mem : ∀ r, 0 ≤ r → 1 ∈ N r
  near : ∀ r, ∀ g ∈ N r, δ g ≤ r
  d : ℕ
  hd : 0 < d
  c : ℝ
  hc : 0 < c
  C : ℝ
  hC : 0 < C
  r₀ : ℝ
  h₀ : 0 < r₀
  h₁ : r₀ ≤ 1
  lower : ∀ r, 0 < r → r ≤ r₀ → c*r^d ≤ ν.real (N r)
  upper : ∀ r, 0 < r → ν.real {x | δ x ≤ r} ≤ C*r^d
  α : ℝ
  hα : 0 < α
  below : ∀ g, α * δ g^2 ≤ A.E g
  β : ℝ
  hβ : 0 ≤ β
  square : ∀ ρ, 0 < ρ → ρ ≤ r₀ → ∀ a ∈ insert 1 (N ρ), ∀ b ∈ insert 1 (N ρ), ∀ v₁ ∈ N (ρ^2),
    ∀ v₂ ∈ N (ρ^2), ∀ v₃ ∈ N (ρ^2), ∀ v₄ ∈ N (ρ^2),
      A.E (a*v₁ * (b*v₂) * (a*v₃)⁻¹ * (b*v₄)⁻¹) ≤ β*ρ^4

variable {ν : Measure G} [IsProbabilityMeasure ν] {A : Action G}

/-- The weight of one plaquette at coupling r⁻² has the volume of a ball of radius r. -/
theorem Sized.weight_le (H : Sized A ν) : ∃ K > 0, ∀ r > 0,
    ∫ g, exp (-(H.α * (H.δ g / r)^2)) ∂ν ≤ K * r^H.d := by
  let T := ∑' n : ℕ, (n:ℝ)^H.d * exp (-H.α*n)
  have sum := Real.summable_pow_mul_exp_neg_nat_mul H.d H.hα
  have term (n : ℕ) : 0 ≤ (n:ℝ)^H.d * exp (-H.α*n) := by positivity
  have T0 : 0 < T := by
    refine sum.tsum_pos term 1 ?_
    rw [Nat.cast_one, one_pow, one_mul]
    exact exp_pos _
  refine ⟨exp H.α * H.C * T,by have := H.hC; positivity,fun r hr => ?_⟩
  obtain ⟨D,hD⟩ := (isCompact_range H.cont).bddAbove
  obtain ⟨n,hn⟩ := exists_nat_gt (D/r)
  rw [div_lt_iff₀ hr] at hn
  let B (k : ℕ) : Set G := {x | H.δ x ≤ (k+1)*r}
  have hB (k : ℕ) : MeasurableSet (B k) := (isClosed_le H.cont continuous_const).measurableSet
  let f (k : ℕ) (g : G) : ℝ := (B k).indicator (fun _ => exp H.α * exp (-H.α*((k+1 : ℕ):ℝ))) g
  have fi (k : ℕ) : Integrable (f k) ν := (integrable_const _).indicator (hB k)
  have f0 (k : ℕ) (g : G) : 0 ≤ f k g := indicator_nonneg (fun _ _ => by positivity) g
  have point (g : G) : exp (-(H.α * (H.δ g / r)^2)) ≤ ∑ k ∈ Finset.range n, f k g := by
    have q0 : 0 ≤ H.δ g / r := div_nonneg (H.nonneg g) hr.le
    let k := ⌊H.δ g / r⌋₊
    have lo : (k:ℝ) ≤ H.δ g / r := Nat.floor_le q0
    have hi : H.δ g / r < k+1 := Nat.lt_floor_add_one _
    have kn : k < n := by
      have : H.δ g ≤ D := hD ⟨g,rfl⟩
      rw [← Nat.cast_lt (α := ℝ)]
      refine lo.trans_lt ((div_lt_iff₀ hr).mpr ?_)
      linarith only [this,hn]
    refine le_trans ?_ (Finset.single_le_sum (fun k _ => f0 k g) (Finset.mem_range.mpr kn))
    have mem : g ∈ B k := ((div_lt_iff₀ hr).mp hi).le
    change _ ≤ (B k).indicator _ g
    rw [indicator_of_mem mem, ← exp_add]
    refine exp_le_exp.mpr ?_
    have sq : (k:ℝ) ≤ (H.δ g / r)^2 := by
      have a : (k:ℝ)^2 ≤ (H.δ g / r)^2 := pow_le_pow_left₀ (Nat.cast_nonneg k) lo 2
      have b : (k:ℝ) ≤ (k:ℝ)^2 := by exact_mod_cast Nat.le_self_pow two_ne_zero k
      exact b.trans a
    have := mul_le_mul_of_nonneg_left sq H.hα.le
    push_cast
    linarith only [this]
  have c₀ : Continuous fun g => exp (-(H.α * (H.δ g / r)^2)) := by
    have := H.cont
    fun_prop
  calc
    _ ≤ ∫ g, ∑ k ∈ Finset.range n, f k g ∂ν :=
      integral_mono (ci c₀) (integrable_finsetSum _ fun k _ => fi k) point
    _ = ∑ k ∈ Finset.range n, ν.real (B k) * (exp H.α * exp (-H.α*((k+1 : ℕ):ℝ))) := by
      rw [integral_finsetSum _ fun k _ => fi k]
      refine Finset.sum_congr rfl fun k _ => ?_
      unfold f
      rw [integral_indicator_const _ (hB k), smul_eq_mul]
    _ ≤ ∑ k ∈ Finset.range n, (exp H.α * H.C * r^H.d) *
        (((k+1 : ℕ):ℝ)^H.d * exp (-H.α*((k+1 : ℕ):ℝ))) := by
      refine Finset.sum_le_sum fun k _ => ?_
      have u := H.upper ((k+1)*r) (by positivity)
      refine (mul_le_mul_of_nonneg_right u (by positivity)).trans_eq ?_
      rw [mul_pow]
      push_cast
      ring
    _ ≤ (exp H.α * H.C * r^H.d) * T := by
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by have := H.hC; positivity)
      have shift := Finset.sum_range_succ' (fun n : ℕ => (n:ℝ)^H.d * exp (-H.α*n)) n
      have all := sum.sum_le_tsum (Finset.range (n+1)) fun k _ => term k
      have z := term 0
      linarith only [shift,all,z]
    _ = _ := by ring

variable [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant] [ν.IsInvInvariant] [ν.IsOpenPosMeasure]

/-- Four-volume in individual lattice sites. The table uses half lengths. -/
def sites4 (a b c t : ℕ) : ℝ := ↑(2*a*(2*b*(2*c*(2*t))) : ℕ)

/-- The entropy loss in both bounds is at most a constant per site.
The four independent seam anchors give a surplus of half a group dimension
times the log coupling above the common bulk term. -/
theorem Sized.flat_bounds (H : Sized A ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a b c t : ℕ}, 0 < a → 0 < b → 0 < c → 0 < t →
      ∀ ρ, 0 < ρ → ρ ≤ H.r₀ → ∀ r, Line (table (A.at (ρ^4)⁻¹) ν a b c) r →
      let V := sites4 a b c t
      let z := H.d * log ρ
      (6*V*z - 2*z - C*V ≤ table (A.at (ρ^4)⁻¹) ν a b c t) ∧
      (t*r ≤ 6*V*z + C*V) ∧
      (2*t*table (A.at (ρ^4)⁻¹) ν a b c t ≤ (2*(t:ℝ)-1)*(6*V*z+C*V)) := by
  obtain ⟨K,K0,hK⟩ := H.weight_le
  let C := 4*|log H.c| + 8*H.β + |log H.C| + 3*|log K| + 1
  have hb₀ := H.hβ
  refine ⟨C, by unfold C; positivity, ?_⟩
  intro a b c t ha hb hc ht ρ ρ0 hρ r line
  let n : ℕ := 2*a*(2*b*(2*c*(2*t)))
  have n0 : 0 < n := by positivity
  have hc₀ := H.hc
  have C0 := H.hC
  let x := ρ^H.d
  have x0 : 0 < x := pow_pos ρ0 _
  have lx : log x = H.d*log ρ := log_pow _ _
  have lx₂ : log (x^2) = 2*log x := by
    rw [log_pow]
    push_cast
    rfl
  have small : ρ^2 ≤ H.r₀ := by
    have := mul_le_mul hρ (hρ.trans H.h₁) ρ0.le H.h₀.le
    rw [mul_one] at this
    rwa [sq]
  have i0 : 0 < (ρ^4)⁻¹ := by positivity
  let B := A.at (ρ^4)⁻¹
  have BE (g : G) : B.E g = (ρ^4)⁻¹ * A.E g := zero_add _
  have E0 (g : G) : 0 ≤ A.E g := (mul_nonneg H.hα.le (sq_nonneg _)).trans (H.below g)
  have B0 (g : G) : 0 ≤ B.E g := by
    rw [BE]
    exact mul_nonneg i0.le (E0 g)
  have Bl (g : G) : B.link g = 0 := by
    change 0 + (ρ^4)⁻¹ * A.link g = 0
    rw [H.plain, mul_zero, add_zero]
  -- lower bound for the partition function
  have card : Fintype.card (Sites (2*a) (2*b) (2*c) (2*t)) = n := by simp [Sites, n]
  let F := torusFrame (a := 2*a) (b := 2*b) (c := 2*c) (t := 2*t) (by omega) (by omega)
    (by omega) (by omega)
  have low := F.part_ge_of_few (ν := ν) B Bl (H.closed ρ) (H.closed (ρ^2))
    (H.mem _ (by positivity)) (F.tree_few (H.closed _)) H.hβ
    (fun p hp q hq v₁ h₁ v₂ h₂ v₃ h₃ v₄ h₄ => by
        rw [BE]
        have := mul_le_mul_of_nonneg_left (H.square ρ ρ0 hρ p hp q hq v₁ h₁ v₂ h₂ v₃ h₃ v₄ h₄) i0.le
        refine this.trans_eq ?_
        field_simp)
  rw [Fintype.card_prod, card, Fintype.card_fin] at low
  have P : H.c*x ≤ ν.real (H.N ρ) := H.lower ρ ρ0 hρ
  have Q : H.c*x^2 ≤ ν.real (H.N (ρ^2)) := by
    have := H.lower (ρ^2) (by positivity) small
    rwa [← pow_mul, mul_comm 2, pow_mul] at this
  have U : ν.real (H.N (ρ^2)) ≤ H.C*x^2 := by
    have inc : H.N (ρ^2) ⊆ {y | H.δ y ≤ ρ^2} := fun y hy => H.near _ y hy
    refine (measureReal_mono inc).trans ?_
    have h := H.upper (ρ^2) (by positivity)
    rwa [← pow_mul, mul_comm 2, pow_mul] at h
  have Z0 := torus_pos (ν := ν) B (2*a) (2*b) (2*c) (2*t)
  have low : (H.c*x)^4 * (H.c*x^2)^(n*4-4) * exp (-(n*4^2*H.β/2)) ≤
      (H.C*x^2)^(n-1) * torus B ν (2*a) (2*b) (2*c) (2*t) := by
    refine le_trans ?_ (low.trans ?_)
    · refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
      exact mul_le_mul (pow_le_pow_left₀ (by positivity) P _)
        (pow_le_pow_left₀ (by positivity) Q _) (by positivity) (by positivity)
    · refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ measureReal_nonneg ?_ _) Z0.le
      exact_mod_cast U
  have logs := log_le_log (by positivity) low
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity), log_exp,
    log_mul (by positivity) Z0.ne', log_pow, log_pow, log_pow, log_mul hc₀.ne' x0.ne',
    log_mul hc₀.ne' (by positivity), log_mul C0.ne' (by positivity), lx₂,
    Nat.cast_sub (by omega), Nat.cast_sub (by omega)] at logs
  -- upper bound for the vacuum level
  have w0 := weight_pos B (ν := ν)
  have up : weight B ν ≤ K*x^2 := by
    have k := hK (ρ^2) (by positivity)
    rw [← pow_mul, mul_comm 2, pow_mul] at k
    refine le_trans (integral_mono (ci B.cont.neg.rexp) (ci ?_) fun g => ?_) k
    · have := H.cont
      fun_prop
    · refine exp_le_exp.mpr (neg_le_neg ?_)
      rw [BE, div_pow, ← pow_mul]
      have := mul_le_mul_of_nonneg_left (H.below g) i0.le
      refine (le_of_eq ?_).trans this
      field_simp
  have lw : log (weight B ν) ≤ log K + 2*log x := by
    refine (log_le_log w0 up).trans_eq ?_
    rw [log_mul K0.ne' (by positivity), lx₂]
  have v := vacuum_le B (ν := ν) B0 Bl a b c line
  have t0 : (0:ℝ) < t := by exact_mod_cast ht
  have v := mul_le_mul_of_nonneg_left v t0.le
  have nr : (n:ℝ) = 2*t*(2*a*(2*b)*(2*c) : ℕ) := by
    unfold n
    push_cast
    ring
  have v : t*r ≤ 3*n*(log K + 2*log x) := by
    refine v.trans ?_
    have := mul_le_mul_of_nonneg_left lw (by positivity : (0:ℝ) ≤ 3*n)
    refine (le_of_eq ?_).trans this
    rw [nr]
    ring
  change 6*(n:ℝ)*(H.d*log ρ) - 2*(H.d*log ρ) - C*n ≤
    log (torus B ν (2*a) (2*b) (2*c) (2*t)) ∧ t*r ≤ 6*(n:ℝ)*(H.d*log ρ) + C*n ∧
    2*t*table B ν a b c t ≤ (2*(t:ℝ)-1)*(6*n*(H.d*log ρ)+C*n)
  rw [← lx]
  push_cast at logs
  have nn : (1:ℝ) ≤ n := by exact_mod_cast n0
  have left : -(C*n) ≤ 4*n*log H.c - 8*n*H.β - (n-1)*log H.C := by
    unfold C
    linarith only [mul_le_mul_of_nonneg_left (neg_abs_le (log H.c)) (by positivity : 0 ≤ (n:ℝ)),
      mul_le_mul_of_nonneg_left (le_abs_self (log H.C)) (sub_nonneg.mpr nn),
      abs_nonneg (log H.C), mul_nonneg (abs_nonneg (log K)) (by positivity : 0 ≤ (n:ℝ)), nn]
  have right : 3*log K ≤ C := by
    unfold C
    linarith only [le_abs_self (log K),abs_nonneg (log H.c),abs_nonneg (log H.C),hb₀]
  have main : 3*(n:ℝ)*(log K + 2*log x) ≤ 6*n*log x + C*n := by
    linarith only [mul_le_mul_of_nonneg_right right (by positivity : 0 ≤ (n:ℝ))]
  refine ⟨by linarith only [logs,left],v.trans main,?_⟩
  have t1 : (1:ℝ) ≤ t := by exact_mod_cast ht
  have gap : 0 ≤ 2*(t:ℝ)-1 := by linarith
  refine (mul_le_mul_of_nonneg_left (cut_le B (ν := ν) B0 Bl a b c t ht)
    (by positivity : (0:ℝ) ≤ 2*t)).trans ?_
  have hi := (mul_le_mul_of_nonneg_left lw (by positivity : (0:ℝ) ≤ 3*n)).trans main
  refine (le_of_eq ?_).trans (mul_le_mul_of_nonneg_left hi gap)
  rw [nr]
  ring

/-- The two bounds at coupling ρ⁻⁴, with a constant independent of ρ. -/
theorem Sized.excess_at (H : Sized A ν) {a b c t : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (ht : 0 < t) : ∃ κ : ℝ, ∀ ρ, 0 < ρ → ρ ≤ H.r₀ → ∀ r,
      Line (table (A.at (ρ^4)⁻¹) ν a b c) r →
        κ - 2*(H.d*log ρ) ≤ table (A.at (ρ^4)⁻¹) ν a b c t - t*r := by
  obtain ⟨C,_,h⟩ := H.flat_bounds
  refine ⟨-2*C*sites4 a b c t, fun ρ hp hs r line => ?_⟩
  obtain ⟨lo,hi,_⟩ := h ha hb hc ht ρ hp hs r line
  linarith only [lo,hi]

/-- **The thermal excess grows like the logarithm of the coupling.** Here d is
the dimension of the group. The box is fixed. -/
theorem Sized.excess (H : Sized A ν) {a b c t : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (ht : 0 < t) : ∃ κ x₀ : ℝ, 0 < x₀ ∧ ∀ x ≥ x₀, ∀ r, Line (table (A.at x) ν a b c) r →
      κ + H.d/2*log x ≤ table (A.at x) ν a b c t - t*r := by
  obtain ⟨κ,h⟩ := H.excess_at ha hb hc ht
  refine ⟨κ,(H.r₀^4)⁻¹,by have := H.h₀; positivity,fun x hx r line => ?_⟩
  have x0 : 0 < x := lt_of_lt_of_le (by have := H.h₀; positivity) hx
  let ρ := exp (-(log x/4))
  have e : (ρ^4)⁻¹ = x := by
    unfold ρ
    rw [← exp_natCast_mul, ← exp_neg]
    push_cast
    rw [show -(4*-(log x/4)) = log x by ring, exp_log x0]
  have small : ρ ≤ H.r₀ := by
    have p := inv_anti₀ (by have := H.h₀; positivity) hx
    rw [inv_inv, ← e, inv_inv] at p
    exact (pow_le_pow_iff_left₀ (exp_pos _).le H.h₀.le four_ne_zero).mp p
  have g := h ρ (exp_pos _) small r (by rwa [e])
  rw [e, show log ρ = -(log x/4) from log_exp _] at g
  linarith only [g]

/-- The excess beats any constant. -/
theorem Sized.beats (H : Sized A ν) {a b c t : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (ht : 0 < t) (M : ℝ) : ∃ x₀ : ℝ, 0 < x₀ ∧ ∀ x ≥ x₀, ∀ r, Line (table (A.at x) ν a b c) r →
      M ≤ table (A.at x) ν a b c t - t*r := by
  obtain ⟨κ,x₀,p,h⟩ := H.excess ha hb hc ht
  have d0 : (0:ℝ) < H.d := by exact_mod_cast H.hd
  refine ⟨max x₀ (exp (2*(M-κ)/H.d)),lt_max_of_lt_left p,fun x hx r line => ?_⟩
  refine le_trans ?_ (h x ((le_max_left _ _).trans hx) r line)
  have l := log_le_log (exp_pos _) ((le_max_right _ _).trans hx)
  rw [log_exp, div_le_iff₀ d0] at l
  linarith only [l]

/-- Tripling a cube costs at least twice the thermal excess. -/
theorem pressure_ge {Z : Table} (h : Rectangles Z) {n : ℕ} (hn : 3 ≤ n) {r : ℝ}
    (line : Line (Z (3*n) (3*n) (3*n)) r) :
    2 * (Z (3*n) (3*n) (3*n) n - n*r) ≤ ThermalBridge.pressure Z n := by
  have big : 3 ≤ 3*n := by omega
  have level (a b c : ℕ) (ha : 3 ≤ a) (hb : 3 ≤ b) (hc : 3 ≤ c) : ∃ r, Line (Z a b c) r := by
    obtain ⟨k,_,hk⟩ := h.box
    exact ⟨_,hk a b c ha hb hc⟩
  have triple {a b c : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b) (hc : 3 ≤ c) : Z a b c (3*n) ≤ 3 * Z a b c n := by
    obtain ⟨r,l⟩ := level a b c ha hb hc
    have p := l.pos n hn
    have q := l.anti n (3*n) hn (by omega)
    push_cast at q
    linarith only [p,q]
  have last := line.anti n (3*n) hn (by omega)
  have one := triple hn big big
  have two := triple hn hn big
  have three := triple hn hn hn
  have e₁ := h.x (3*n) (3*n) (3*n) n big big big hn
  have e₂ := h.y n (3*n) (3*n) n hn big big hn
  have e₃ := h.z n n (3*n) n hn hn big hn
  unfold ThermalBridge.pressure ThermalBridge.cube
  push_cast at last
  linarith only [last,one,two,three,e₁,e₂,e₃]

variable [T2Space G]

/-- The pressure on every rung beats any constant at weak coupling. -/
theorem Sized.reading (H : Sized A ν) (k : ℕ) (M : ℝ) :
    ∃ x₀ : ℝ, 0 < x₀ ∧ ∀ x ≥ x₀, M ≤ reading A ν k x := by
  have hk := rung_ge k
  obtain ⟨x₀,p,h⟩ := H.beats (a := 3*rung k) (b := 3*rung k) (c := 3*rung k) (t := rung k)
    (by omega) (by omega) (by omega) (by omega) (M/2)
  refine ⟨x₀,p,fun x hx => ?_⟩
  obtain ⟨_,_,hl⟩ := (rectangles (ν := ν) (A.at x)).box
  have l := hl (3*rung k) (3*rung k) (3*rung k) (by omega) (by omega) (by omega)
  have := pressure_ge (rectangles (ν := ν) (A.at x)) hk l
  unfold Torus.reading
  linarith only [this,h x hx _ l]

/-- **Every fixed box fails at weak coupling.** The length of a box which passes
tends to infinity with the coupling, so the mesh can tend to zero. -/
theorem Sized.fails (H : Sized A ν) {t : ℕ} (ht : 3 ≤ t) :
    ∃ x₀ : ℝ, 0 < x₀ ∧ ∀ x ≥ x₀, ¬ Test (table (A.at x) ν) t := by
  obtain ⟨x₀,p,h⟩ := H.beats (a := 3*t) (b := 3*t) (c := 3*t) (t := t)
    (by omega) (by omega) (by omega) (by omega) 1
  refine ⟨x₀,p,fun x hx test => ?_⟩
  obtain ⟨k,_,hl⟩ := (rectangles (ν := ν) (A.at x)).box
  have l := hl (3*t) (3*t) (3*t) (by omega) (by omega) (by omega)
  have q := l.anti t (2*t) ht (by omega)
  have b := h x hx _ l
  unfold Test at test
  push_cast at q
  linarith only [test,q,b]

/-- **The complete ladder.** Every rung k has a first coupling b k at which the
pressure is exactly at the threshold. Up to b k the box of length 3^(k+1)
passes. The couplings increase strictly. They tend to infinity if and only if
every coupling has a gap. -/
theorem Sized.ladder (H : Sized A ν) : ∃ b : ℕ → ℝ, 0 < b 0 ∧ StrictMono b ∧
    (∀ k, Torus.reading A ν k (b k) = 3/2000) ∧
    (∀ k x, 0 ≤ x → x ≤ b k → Test (table (A.at x) ν) (rung k)) ∧
    (Tendsto b atTop atTop ↔ ∀ x, 0 ≤ x → x ∈ Passes A ν) := by
  choose x₀ p₀ big using fun k => H.reading k (3/2000)
  choose b pos le eq low using fun k => first_crossing A (p₀ k).le (big k (x₀ k) le_rfl)
  have mono : StrictMono b := by
    refine strictMono_nat_of_lt_succ fun k => ?_
    by_contra! h
    have n := reading_next A (low k _ (pos (k+1)).le h)
    rw [eq (k+1)] at n
    norm_num at n
  have pass (k : ℕ) (x : ℝ) (h₀ : 0 ≤ x) (h₁ : x ≤ b k) : Test (table (A.at x) ν) (rung k) :=
    reading_test A (low k x h₀ h₁)
  refine ⟨b,pos 0,mono,eq,pass,fun lim x hx => ?_,fun all => ?_⟩
  · obtain ⟨k,hk⟩ := (lim.eventually_ge_atTop x).exists
    exact ⟨rung k,rung_ge k,pass k x hx hk⟩
  · -- a finite limit would be a coupling near which one box passes for all
    by_contra no
    have bdd : BddAbove (range b) := by
      by_contra h
      exact no (tendsto_atTop_atTop_of_monotone mono.monotone fun y => by
        obtain ⟨_,⟨k,rfl⟩,hk⟩ := not_bddAbove_iff.mp h y
        exact ⟨k,hk.le⟩)
    let β := ⨆ k, b k
    have lim : Tendsto b atTop (𝓝 β) := tendsto_atTop_ciSup mono.monotone bdd
    have β0 : 0 ≤ β := (pos 0).le.trans (le_ciSup bdd 0)
    obtain ⟨t,ht,test⟩ := all β β0
    obtain ⟨M,M1,hM⟩ := A.bounded
    have M0 : 0 < M := one_pos.trans_le M1
    have t0 : (0:ℝ) < t := by exact_mod_cast (show 0 < t by omega)
    have near : ∀ᶠ k in atTop, |b k-β| * (M * (t:ℝ)^4) ≤ 1/10^12 := by
      have := ((lim.sub_const β).abs.mul_const (M*(t:ℝ)^4))
      rw [sub_self, abs_zero, zero_mul] at this
      exact this.eventually (ge_mem_nhds (by norm_num))
    have size : Tendsto rung atTop atTop := by
      refine tendsto_atTop_mono (fun k => ?_) tendsto_id
      exact (Nat.lt_pow_self (by norm_num : 1 < 3)).le.trans
        (Nat.le_mul_of_pos_left _ (by norm_num))
    have thin := ((ThermalBridge.fade_limit (show 3 ≤ 4*t by omega)).comp size).const_mul 1094
    rw [mul_zero] at thin
    obtain ⟨k,⟨h₁,h₂⟩,h₃⟩ := ((near.and (thin.eventually
      (gt_mem_nhds (by norm_num : (0:ℝ) < 3/2000)))).and
        (size.eventually_ge_atTop (3*(4*t)))).exists
    have good := persists (ν := ν) (Action.none G) A hM ht test h₁
    have f := (ThermalBridge.pressure_fade (exists_tori (ν := ν) (A.at (b k))).some
      (show 3 ≤ 4*t by omega) good h₃).2
    have e := eq k
    unfold Torus.reading at e
    rw [e] at f
    exact absurd (f.trans_lt h₂) (lt_irrefl _)

end Growth
end YMMassGap.Torus
