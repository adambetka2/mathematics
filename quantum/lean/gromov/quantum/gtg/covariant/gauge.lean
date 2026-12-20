module

public import gromov.quantum.gtg.evolution.balance
public import gromov.physics.yang_mills.defs
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Real Filter
namespace Gromov.Quantum.GTG.Covariant

open Evolution Gromov.Physics Gromov.Physics.YangMills

variable {n d : ℕ} (L : MetricLieAlg d)

/-- A connection with constant coefficients has only the commutator curvature. -/
theorem const_curvature (A : Fin n → Vec d) (x : Vec n) (i j : Fin n) :
    ymCurvature L (fun _ => A) x i j = L.bracket (A i) (A j) := by
  simp [ymCurvature, pderiv]

/-- One quarter of the sum over ordered pairs is one half over planes. -/
def magnetic (A : Fin n → Vec d) : ℝ :=
  (∑ i, ∑ j, euclInner (L.bracket (A i) (A j)) (L.bracket (A i) (A j)))/4

def size (A : Fin n → Vec d) : ℝ := (∑ i, euclInner (A i) (A i))/2

/-- Covariant divergence of the curvature at constant coefficients. -/
def force (A : Fin n → Vec d) (i : Fin n) : Vec d :=
  ∑ j, L.bracket (A j) (L.bracket (A j) (A i))

/-- Yang-Mills gradient flow reduced to spatially constant potentials. -/
def Relax (A : ℝ → Fin n → Vec d) (t : ℝ) : Prop :=
  ∀ i, HasDerivAt (fun s => A s i) (force L (A t) i) t

theorem inner_deriv {u v : ℝ → Vec d} {p q : Vec d} {t : ℝ} (hu : HasDerivAt u p t)
    (hv : HasDerivAt v q t) :
    HasDerivAt (fun s => euclInner (u s) (v s)) (euclInner p (v t)+euclInner (u t) q) t := by
  unfold euclInner
  rw [← sum_add_distrib]
  exact HasDerivAt.fun_sum fun a _ => (hasDerivAt_pi.mp hu a).mul (hasDerivAt_pi.mp hv a)

theorem bracket_deriv {u v : ℝ → Vec d} {p q : Vec d} {t : ℝ} (hu : HasDerivAt u p t)
    (hv : HasDerivAt v q t) :
    HasDerivAt (fun s => L.bracket (u s) (v s)) (L.bracket (u t) q+L.bracket p (v t)) t := by
  have h := L.bracketCLM.hasDerivAt_of_bilinear (fun _ => hu) (fun _ => hv)
  simpa only [MetricLieAlg.bracketCLM_apply] using h

theorem inner_comm (u v : Vec d) : euclInner u v = euclInner v u := by
  unfold euclInner
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem inner_sum (u : Vec d) (f : Fin n → Vec d) :
    euclInner u (∑ j, f j) = ∑ j, euclInner u (f j) := by
  unfold euclInner
  simp only [Finset.sum_apply, mul_sum]
  exact sum_comm

theorem inner_self_nonneg (u : Vec d) : 0 ≤ euclInner u u :=
  sum_nonneg fun _ _ => mul_self_nonneg _

theorem magnetic_nonneg (A : Fin n → Vec d) : 0 ≤ magnetic L A :=
  div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => inner_self_nonneg _) (by norm_num)

theorem size_nonneg (A : Fin n → Vec d) : 0 ≤ size A :=
  div_nonneg (sum_nonneg fun _ _ => inner_self_nonneg _) (by norm_num)

/-- The potential loses norm at four times its curvature energy. -/
theorem Relax.size {A : ℝ → Fin n → Vec d} {t : ℝ} (h : Relax L A t) :
    Flow (fun s => size (A s)) (fun s => 4*magnetic L (A s)) 0 t := by
  unfold Flow
  have H : HasDerivAt (fun s => Covariant.size (A s)) ((∑ i, (euclInner (force L (A t) i) (A t i)+
      euclInner (A t i) (force L (A t) i)))/2) t :=
    (HasDerivAt.fun_sum (u := univ) fun i _ => inner_deriv (h i) (h i)).div_const 2
  convert H using 1
  have e (i : Fin n) : euclInner (force L (A t) i) (A t i)+euclInner (A t i) (force L (A t) i) =
      -(2*∑ j, euclInner (L.bracket (A t i) (A t j)) (L.bracket (A t i) (A t j))) := by
    rw [inner_comm (force L (A t) i), ← two_mul, force, inner_sum, ← mul_neg, ← sum_neg_distrib]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    have k := L.ad_invariant (A t j) (A t i) (L.bracket (A t j) (A t i))
    have s : euclInner (L.bracket (A t i) (A t j)) (L.bracket (A t i) (A t j)) =
        euclInner (L.bracket (A t j) (A t i)) (L.bracket (A t j) (A t i)) := by
      rw [L.bracket_antisymm (A t i) (A t j)]
      simp [euclInner]
    rw [s]
    linarith only [k]
  change 0*Covariant.size (A t)-4*Covariant.magnetic L (A t) = _
  rw [sum_congr rfl fun i _ => e i, sum_neg_distrib, ← mul_sum, Covariant.magnetic]
  ring

/-- Curvature energy dissipates through the squared covariant force. -/
theorem Relax.magnetic {A : ℝ → Fin n → Vec d} {t : ℝ} (h : Relax L A t) :
    Flow (fun s => magnetic L (A s)) (fun s => ∑ i, euclInner (force L (A s) i) (force L (A s) i))
      0 t := by
  unfold Flow
  have H : HasDerivAt (fun s => Covariant.magnetic L (A s)) _ t :=
    (HasDerivAt.fun_sum (u := univ) fun i _ => HasDerivAt.fun_sum (u := univ) fun j _ =>
      inner_deriv (bracket_deriv L (h i) (h j)) (bracket_deriv L (h i) (h j))).div_const 4
  convert H using 1
  let F := force L (A t)
  let a := A t
  have key (i j : Fin n) :
      euclInner (L.bracket (a i) (F j)+L.bracket (F i) (a j)) (L.bracket (a i) (a j)) =
        -euclInner (F j) (L.bracket (a i) (L.bracket (a i) (a j)))
        -euclInner (F i) (L.bracket (a j) (L.bracket (a j) (a i))) := by
    have k1 := L.ad_invariant (a i) (F j) (L.bracket (a i) (a j))
    have k2 := L.ad_invariant (a j) (F i) (L.bracket (a j) (a i))
    have s : euclInner (L.bracket (F i) (a j)) (L.bracket (a i) (a j)) =
        euclInner (L.bracket (a j) (F i)) (L.bracket (a j) (a i)) := by
      rw [L.bracket_antisymm (F i) (a j), L.bracket_antisymm (a i) (a j)]
      simp [euclInner]
    have add : euclInner (L.bracket (a i) (F j)+L.bracket (F i) (a j)) (L.bracket (a i) (a j)) =
        euclInner (L.bracket (a i) (F j)) (L.bracket (a i) (a j))+
        euclInner (L.bracket (F i) (a j)) (L.bracket (a i) (a j)) := by
      simp [euclInner, add_mul, sum_add_distrib]
    rw [add, s]
    linarith only [k1,k2]
  have tot (i : Fin n) : ∑ j, euclInner (F i) (L.bracket (a j) (L.bracket (a j) (a i))) =
      euclInner (F i) (F i) := (inner_sum (F i) _).symm
  have e : ∑ i, ∑ j, (euclInner (L.bracket (a i) (F j)+L.bracket (F i) (a j))
      (L.bracket (a i) (a j))+euclInner (L.bracket (a i) (a j))
      (L.bracket (a i) (F j)+L.bracket (F i) (a j))) = -(4*∑ i, euclInner (F i) (F i)) := by
    simp only [inner_comm (L.bracket (a _) (a _)) (_+_), ← two_mul, key, mul_sub, sum_sub_distrib,
      ← mul_sum, mul_neg, sum_neg_distrib, tot]
    rw [sum_comm]
    simp only [tot]
    ring
  change _ = (∑ i, ∑ j, (euclInner (L.bracket (a i) (F j)+L.bracket (F i) (a j))
      (L.bracket (a i) (a j))+euclInner (L.bracket (a i) (a j))
      (L.bracket (a i) (F j)+L.bracket (F i) (a j))))/4
  rw [e]
  change 0*_-∑ i, euclInner (F i) (F i) = _
  ring

/-- Every datum and every compact gauge algebra: curvature energy falls at
least as fast as one over time. -/
theorem Relax.algebraic {A : ℝ → Fin n → Vec d} {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ s ∈ Set.Icc 0 t, Relax L A s) :
    Covariant.size (A t)+4*t*Covariant.magnetic L (A t) ≤ Covariant.size (A 0) := by
  let g := fun s => Covariant.size (A s)+4*s*Covariant.magnetic L (A s)
  have hd (s : ℝ) (hs : s ∈ Set.Icc 0 t) : HasDerivAt g
      (-(4*s*∑ i, euclInner (force L (A s) i) (force L (A s) i))) s := by
    have h1 := (h s hs).size
    have h2 := (h s hs).magnetic
    unfold Flow at h1 h2
    convert h1.add (((hasDerivAt_id' s).const_mul 4).mul h2) using 1
    ring
  have an : AntitoneOn g (Set.Icc 0 t) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t)
      (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hd s (interior_subset hs)).hasDerivWithinAt)
      (fun s hs => neg_nonpos.mpr (mul_nonneg
        (mul_nonneg (by norm_num) (interior_subset hs).1)
        (sum_nonneg fun _ _ => inner_self_nonneg _)))
  have k := an (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht) ht
  simpa [g] using k

/-- Commuting potentials are stationary at any size. Their norm never relaxes. -/
theorem flat_static (A : Fin n → Vec d) (h : ∀ i j, L.bracket (A i) (A j) = 0) (t : ℝ) :
    Relax L (fun _ => A) t ∧ magnetic L A = 0 := by
  constructor
  · intro i
    have : force L A i = 0 := by simp [force, h, L.bracket_zero_right]
    rw [this]
    exact hasDerivAt_const _ _
  · simp [magnetic, h, euclInner]

/-- Isotropic trajectory with mutually noncommuting components. -/
def round (t : ℝ) (i : Fin 3) : Vec 3 := (√(1+4*t))⁻¹ • eVec i

theorem round_force (u : ℝ) (i : Fin 3) :
    force su2 (fun i => u • eVec i) i = (-2*u^3) • eVec i := by
  funext a
  fin_cases i <;> fin_cases a <;>
    simp [force, su2, su2Bracket, eVec, Fin.sum_univ_three] <;> ring

theorem round_energy (u : ℝ) : magnetic su2 (fun i : Fin 3 => u • eVec i) = 3/2*u^4 := by
  simp [magnetic, su2, su2Bracket, eVec, euclInner, Fin.sum_univ_three]
  ring

theorem round_relax {t : ℝ} (ht : 0 ≤ t) : Relax su2 round t := by
  intro i
  have p : 0 < 1+4*t := by linarith
  have q : √(1+4*t) ≠ 0 := (sqrt_pos.mpr p).ne'
  have h : HasDerivAt (fun s => (√(1+4*s))⁻¹) (-2*(√(1+4*t))⁻¹^3) t := by
    have h1 : HasDerivAt (fun s : ℝ => 1+4*s) 4 t := by
      simpa using ((hasDerivAt_id' t).const_mul 4).const_add 1
    convert (h1.sqrt p.ne').inv q using 1
    field_simp
    norm_num
  change HasDerivAt _ (force su2 (fun i => (√(1+4*t))⁻¹ • eVec i) i) t
  rw [round_force]
  exact h.smul_const (eVec i)

theorem round_value {t : ℝ} (ht : 0 ≤ t) : magnetic su2 (round t) = 3/2/(1+4*t)^2 := by
  have p : 0 ≤ 1+4*t := by linarith
  change magnetic su2 (fun i => (√(1+4*t))⁻¹ • eVec i) = _
  rw [round_energy, inv_pow, show 4 = 2*2 from rfl, pow_mul, sq_sqrt p]
  rfl

/-- The classical nonabelian flow has no uniform exponential rate, even on a
trajectory that avoids every commuting direction. A gap must come from the
quantum dynamics. -/
theorem no_classical_rate (C : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    ∃ t ≥ 0, C*exp (-γ*t)*magnetic su2 (round 0) < magnetic su2 (round t) := by
  have o := (isLittleO_pow_exp_pos_mul_atTop (k := 2) hγ).def
    (show 0 < 1/(25*(|C|+1)) by positivity)
  obtain ⟨t,ht,h1⟩ := (o.and (eventually_ge_atTop 1)).exists
  refine ⟨t,by linarith,?_⟩
  have e := exp_pos (γ*t)
  rw [norm_pow, Real.norm_of_nonneg (by linarith : 0 ≤ t), Real.norm_of_nonneg e.le,
    one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)] at ht
  rw [round_value le_rfl, round_value (by linarith : 0 ≤ t), neg_mul, exp_neg,
    lt_div_iff₀ (by positivity)]
  have b : (1+4*t)^2 ≤ 25*t^2 := by nlinarith only [h1]
  have k : C*(1+4*t)^2 < exp (γ*t) := by
    have c1 : C*(1+4*t)^2 ≤ |C| * (25*t^2) :=
      (mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg _)).trans
        (mul_le_mul_of_nonneg_left b (abs_nonneg C))
    have : 0 < t^2 := by positivity
    linarith only [c1,ht,this]
  have k2 : C*(exp (γ*t))⁻¹*(1+4*t)^2 < 1 := by
    rw [mul_right_comm, ← div_eq_mul_inv, div_lt_one e]
    exact k
  rw [mul_zero, add_zero, one_pow, div_one]
  linarith only [k2]

end Gromov.Quantum.GTG.Covariant
