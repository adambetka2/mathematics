module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Gromov.Quantum.Softening
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
open scoped RealInnerProductSpace ComplexOrder
namespace Gromov.Quantum.ResponseComparison

variable {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]

theorem representative [CompleteSpace Q] (b : Q →L[ℝ] ℝ) :
    ∃! g : Q, ∀ v, ⟪g,v⟫ = b v := by
  let R := InnerProductSpace.toDual ℝ Q
  refine ⟨R.symm b, ?_, ?_⟩
  · intro v
    change (R (R.symm b)) v = b v
    rw [R.apply_symm_apply]
  · intro y hy
    apply R.injective
    rw [R.apply_symm_apply]
    ext v
    exact hy v

theorem form_criterion [CompleteSpace Q] {P : Type*} (d : P → ℝ)
    (b : P → Q →L[ℝ] ℝ) :
    (∀ u v, 0 ≤ d u + 2 * b u v + ‖v‖^2) ↔
      (∀ u, ‖b u‖^2 ≤ d u) := by
  have square (u : P) (v : Q) :
      d u + 2 * b u v + ‖v‖^2 =
        d u - ‖b u‖^2 + ‖(InnerProductSpace.toDual ℝ Q).symm (b u) + v‖^2 := by
    rw [norm_add_sq_real, ← InnerProductSpace.toDual_apply_apply,
      LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.norm_map]
    ring
  constructor
  · intro h u
    have hu := h u (-((InnerProductSpace.toDual ℝ Q).symm (b u)))
    rw [square, add_neg_cancel, norm_zero] at hu
    linarith
  · intro h u v
    rw [square]
    exact add_nonneg (sub_nonneg.mpr (h u)) (sq_nonneg _)

theorem square_identity (A : Q →L[ℝ] Q) (sym : ∀ x y, ⟪A x,y⟫ = ⟪x,A y⟫)
    (b g : Q) (sol : A g = b) (d : ℝ) (v : Q) :
    d + 2 * ⟪b,v⟫ + ⟪A v,v⟫ = d - ⟪b,g⟫ + ⟪A (v+g),v+g⟫ := by
  rw [map_add, inner_add_left, inner_add_right, inner_add_right,
    sym v g, sol, real_inner_comm b v]
  ring

theorem block_criterion {P : Type*} [NormedAddCommGroup P] (D : P → ℝ) (V : P → Q)
    (K : Q →L[ℝ] Q) (z : ℝ) (g : P → Q)
    (sym : ∀ x y, ⟪K x,y⟫ = ⟪x,K y⟫)
    (floorK : ∀ y, z * ‖y‖^2 ≤ ⟪K y,y⟫)
    (sol : ∀ u, K (g u) - z • g u = V u) :
    (∀ u v, z * (‖u‖^2 + ‖v‖^2) ≤ D u + 2 * ⟪V u,v⟫ + ⟪K v,v⟫) ↔
      (∀ u, z * ‖u‖^2 + ⟪V u,g u⟫ ≤ D u) := by
  let A := K - z • ContinuousLinearMap.id ℝ Q
  have sa (x y : Q) : ⟪A x,y⟫ = ⟪x,A y⟫ := by
    simp [A, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, sym]
  have aa (v : Q) : ⟪A v,v⟫ = ⟪K v,v⟫ - z * ‖v‖^2 := by
    simp [A, inner_sub_left, real_inner_smul_left]
  have id (u : P) (v : Q) := square_identity A sa (V u) (g u) (sol u) (D u) v
  constructor
  · intro h u
    have hi := id u (-(g u))
    rw [neg_add_cancel, inner_zero_right, aa] at hi
    linarith only [hi, h u (-(g u))]
  · intro h u v
    have hi := id u v
    rw [aa, aa] at hi
    linarith only [hi, h u, floorK (v+g u)]

theorem smaller_root {a k t : ℝ} (ha : 0 < a) (hk : 0 < k)
    (ht : 0 ≤ t) (hsmall : t < a*k) :
    let m := (a+k - Real.sqrt ((a-k)^2 + 4*t))/2
    0 < m ∧ m ≤ a ∧ m ≤ k ∧ (a-m)*(k-m) = t := by
  have hs := Real.sq_sqrt (show 0 ≤ (a-k)^2 + 4*t by positivity)
  have hn := Real.sqrt_nonneg ((a-k)^2 + 4*t)
  have up : Real.sqrt ((a-k)^2 + 4*t) < a + k := by
    by_contra! h
    nlinarith only [hs, hsmall, mul_nonneg (sub_nonneg.mpr h) (show
      0 ≤ Real.sqrt ((a-k)^2 + 4*t) + (a+k) by positivity)]
  have low : |a-k| ≤ Real.sqrt ((a-k)^2 + 4*t) := by
    rw [← abs_of_nonneg hn, ← sq_le_sq]
    linarith
  obtain ⟨hl, hr⟩ := abs_le.mp low
  dsimp
  refine ⟨by linarith, by linarith, by linarith, ?_⟩
  nlinarith only [hs]

theorem relative_estimate {a k α β d e x y b m : ℝ} (ha : 0 < a)
    (hβ : 0 ≤ β) (hm : 0 < m) (hma : m ≤ a) (hmk : m ≤ k)
    (hr : (a-m)*(k-m) = α*a+β)
    (hd : a*x^2 ≤ d) (he : k*y^2 ≤ e) (hb : b^2 ≤ (α*d+β*x^2)*y^2) :
    m*(x^2+y^2) ≤ d+2*b+e := by
  have hk := sub_nonneg.mpr hmk
  have r : 0 ≤ k-m-α := by
    apply nonneg_of_mul_nonneg_right _ ha
    nlinarith only [hr, hβ, mul_nonneg hm.le hk]
  have hs : α*d + β*x^2 ≤ (k-m)*(d-m*x^2) := by
    nlinarith only [mul_nonneg r (sub_nonneg.mpr hd), congrArg (· * x^2) hr]
  let p := d-m*x^2
  let q := (k-m)*y^2
  have hp : 0 ≤ p := sub_nonneg.mpr ((mul_le_mul_of_nonneg_right hma (sq_nonneg _)).trans hd)
  have hq : 0 ≤ q := mul_nonneg hk (sq_nonneg _)
  have h : b^2 ≤ p*q := by
    refine hb.trans ((mul_le_mul_of_nonneg_right hs (sq_nonneg _)).trans (le_of_eq ?_))
    dsimp [p,q]
    ring
  have hsum : 0 ≤ p+q+2*b := by
    by_contra! neg
    have pos : 0 < p+q-2*b := by linarith
    nlinarith only [h, sq_nonneg (p-q), mul_neg_of_neg_of_pos neg pos]
  dsimp [p,q] at hsum
  linarith only [hsum, he]

theorem relative_bound {P : Type*} [NormedAddCommGroup P] (D : P → ℝ)
    (E : Q → ℝ) (V : P → Q) {a k α β : ℝ} (ha : 0 < a) (hk : 0 < k)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (small : α*a+β < a*k)
    (hd : ∀ u, a*‖u‖^2 ≤ D u) (he : ∀ v, k*‖v‖^2 ≤ E v)
    (hv : ∀ u, ‖V u‖^2 ≤ α*D u+β*‖u‖^2) :
    let m := (a+k - Real.sqrt ((a-k)^2 + 4*(α*a+β)))/2
    0 < m ∧ ∀ u v, m*(‖u‖^2+‖v‖^2) ≤ D u + 2*⟪V u,v⟫ + E v := by
  obtain ⟨hm,hma,hmk,hr⟩ := smaller_root ha hk (by positivity) small
  refine ⟨hm, fun u v => relative_estimate ha hβ hm hma hmk hr (hd u) (he v) ?_⟩
  have cs : ⟪V u,v⟫^2 ≤ (‖V u‖*‖v‖)^2 :=
    sq_le_sq.mpr ((abs_real_inner_le_norm _ _).trans (le_abs_self _))
  rw [mul_pow] at cs
  exact cs.trans (mul_le_mul_of_nonneg_right (hv u) (sq_nonneg _))

theorem finite_change (A₀ A₁ : Q →L[ℝ] Q) (b₀ b₁ g₀ g₁ : Q)
    (sym : ∀ x y, ⟪A₀ x,y⟫ = ⟪x,A₀ y⟫)
    (sol₀ : A₀ g₀ = b₀) (sol₁ : A₁ g₁ = b₁) :
    ⟪b₁,g₁⟫ - ⟪b₀,g₀⟫ =
      2 * ⟪b₁-b₀,g₁⟫ - ⟪(A₁-A₀) g₁,g₁⟫ - ⟪A₀ (g₁-g₀),g₁-g₀⟫ := by
  rw [show (A₁-A₀) g₁ = A₁ g₁ - A₀ g₁ from rfl, inner_sub_left, inner_sub_left, map_sub,
    inner_sub_left, inner_sub_right, inner_sub_right, sym g₁ g₀, sol₀, sol₁, real_inner_comm b₀ g₁]
  ring

theorem response_bound (b g : Q) {c k : ℝ} (hc : 0 < c) (rise : c*‖g‖^2 ≤ k) :
    2*⟪b,g⟫ - k ≤ ‖b‖^2/c := by
  have cs := (le_abs_self _).trans (abs_real_inner_le_norm b g)
  rw [le_div_iff₀ hc]
  nlinarith only [sq_nonneg (‖b‖ - c*‖g‖), mul_le_mul_of_nonneg_right rise hc.le,
    mul_le_mul_of_nonneg_right cs hc.le]

theorem finite_bound (A₀ A₁ : Q →L[ℝ] Q) (b₀ b₁ g₀ g₁ : Q)
    (sym : ∀ x y, ⟪A₀ x,y⟫ = ⟪x,A₀ y⟫)
    (sol₀ : A₀ g₀ = b₀) (sol₁ : A₁ g₁ = b₁)
    (pos : ∀ y, 0 ≤ ⟪A₀ y,y⟫)
    {c : ℝ} (hc : 0 < c) (rise : c*‖g₁‖^2 ≤ ⟪(A₁-A₀) g₁,g₁⟫) :
    ⟪b₁,g₁⟫ - ⟪b₀,g₀⟫ ≤ ‖b₁-b₀‖^2/c := by
  rw [finite_change A₀ A₁ b₀ b₁ g₀ g₁ sym sol₀ sol₁]
  exact (sub_le_self _ (pos _)).trans (response_bound _ _ hc rise)

theorem response_deriv (A : ℝ → Q →L[ℝ] Q) (b g : ℝ → Q)
    {t : ℝ} {a : Q →L[ℝ] Q} {u w : Q}
    (hA : HasDerivAt A a t) (hb : HasDerivAt b u t) (hg : HasDerivAt g w t)
    (sym : ∀ x y, ⟪A t x,y⟫ = ⟪x,A t y⟫)
    (sol : ∀ᶠ s in nhds t, A s (g s) = b s) :
    HasDerivAt (fun s => ⟪b s,g s⟫) (2*⟪u,g t⟫ - ⟪a (g t),g t⟫) t := by
  have h : HasDerivAt b (a (g t) + A t w) t :=
    (hA.clm_apply hg).congr_of_eventuallyEq (Filter.EventuallyEq.symm sol)
  have st : A t (g t) = b t := sol.self_of_nhds
  apply (hb.inner ℝ hg).congr_deriv
  rw [hb.unique h, inner_add_left, sym w (g t), st, real_inner_comm (b t) w]
  ring

theorem spectral_deriv (A : ℝ → Q →L[ℝ] Q) (b : Q) (g : ℝ → Q)
    {z : ℝ} {w : Q} (hA : HasDerivAt A (-(ContinuousLinearMap.id ℝ Q)) z)
    (hg : HasDerivAt g w z) (sym : ∀ x y, ⟪A z x,y⟫ = ⟪x,A z y⟫)
    (sol : ∀ᶠ s in nhds z, A s (g s) = b) :
    HasDerivAt (fun s => ⟪b,g s⟫) (‖g z‖^2) z := by
  have h := response_deriv A (fun _ => b) g hA (hasDerivAt_const z b) hg sym sol
  simpa using h

theorem step_bound (b₀ b₁ g : Q) {k₀ k₁ d₀ d₁ m₀ m₁ c u : ℝ}
    (hc : 0 < c) (hu : 0 ≤ u) (direct : d₀-d₁ ≤ u)
    (rise : c*‖g‖^2 ≤ k₁-k₀)
    (old : m₀*(1+‖g‖^2) ≤ d₀ - 2*⟪b₀,g⟫ + k₀)
    (active : m₁*(1+‖g‖^2) = d₁ - 2*⟪b₁,g⟫ + k₁) :
    max (m₀-m₁) 0 ≤ (u+‖b₁-b₀‖^2/c)/(1+‖g‖^2) := by
  have hb := response_bound (b₁-b₀) g hc rise
  rw [inner_sub_left] at hb
  apply max_le _ (by positivity)
  rw [le_div_iff₀ (by positivity : 0 < 1+‖g‖^2)]
  linarith only [old, active, direct, hb]

theorem level_deriv (d m : ℝ → ℝ) (b : ℝ → Q) (K : ℝ → Q →L[ℝ] Q) (g : Q)
    {t r s : ℝ} {a : Q →L[ℝ] Q} {u : Q}
    (hd : HasDerivAt d r t) (hm : HasDerivAt m s t)
    (hb : HasDerivAt b u t) (hK : HasDerivAt K a t)
    (test : ∀ᶠ l in nhds t, m l*(1+‖g‖^2) ≤ d l - 2*⟪b l,g⟫ + ⟪K l g,g⟫)
    (active : m t*(1+‖g‖^2) = d t - 2*⟪b t,g⟫ + ⟪K t g,g⟫) :
    s*(1+‖g‖^2) = r - 2*⟪u,g⟫ + ⟪a g,g⟫ := by
  let f := fun l => d l - 2*⟪b l,g⟫ + ⟪K l g,g⟫ - m l*(1+‖g‖^2)
  have contact : f t = 0 := sub_eq_zero.mpr active.symm
  have minimum : IsLocalMin f t := by
    apply Filter.Eventually.mono test
    intro l hl
    change f t ≤ f l
    rw [contact]
    exact sub_nonneg.mpr hl
  have hg := hasDerivAt_const t g
  have hf : HasDerivAt f (r - 2*⟪u,g⟫ + ⟪a g,g⟫ - s*(1+‖g‖^2)) t := by
    simpa [f] using! (((hd.sub ((hb.inner ℝ hg).const_mul 2)).add
      ((hK.clm_apply hg).inner ℝ hg)).sub (hm.mul_const (1+‖g‖^2)))
  exact (sub_eq_zero.mp (minimum.hasDerivAt_eq_zero hf)).symm

theorem trace_deficit_bound (g u : Q) {c w k L m T r s : ℝ}
    (hL : 0 < L) (hm : 0 < m) (hc : 0 < c) (hw : 0 ≤ w)
    (direct : -w ≤ r) (rise : c*‖g‖^2 ≤ k)
    (level : s*(1+‖g‖^2) = r - 2*⟪u,g⟫ + k) (ward : T = m + L*s) :
    max (1-T/m) 0 / L ≤ (w+‖u‖^2/c)/(m*(1+‖g‖^2)) := by
  have hb := response_bound u g hc rise
  have rate : -s*(1+‖g‖^2) ≤ w+‖u‖^2/c := by linarith only [level, direct, hb]
  rw [div_le_iff₀ hL]
  apply max_le _ (by positivity)
  have id : 1-T/m = -s*L/m := by
    rw [ward]
    field_simp
    ring
  rw [id, div_mul_eq_mul_div, div_le_div_iff₀ hm (by positivity)]
  have fac : 0 < m*L := by positivity
  linarith only [mul_le_mul_of_nonneg_right rate fac.le]

theorem moving_split (t z : ℝ) :
    let d := 1 + 2*t^2/(1+t^2)
    let k := 1 + 2/(1+t^2)
    let b := 2*t/(1+t^2)
    (d-z)*(k-z)-b^2 = (1-z)*(3-z) ∧
      0 < k-1 ∧ b^2/(k-1) = 2*t^2/(1+t^2) ∧ d-1-b^2/(k-1) = 0 := by
  dsimp
  have hp : 0 < 1 + t^2 := by positivity
  have eq : 1 + 2/(1+t^2) - 1 = 2/(1+t^2) := by ring
  rw [eq]
  refine ⟨?_, by positivity, ?_, ?_⟩ <;> field_simp <;> ring

theorem inverse_of_floor [CompleteSpace Q] (K : Q →L[ℝ] Q) {z k : ℝ} (hz : z < k)
    (floorK : ∀ y, k * ‖y‖^2 ≤ ⟪K y,y⟫) :
    ∃ G : Q ≃L[ℝ] Q, ∀ b, K (G b) - z • G b = b := by
  let A := K - z • ContinuousLinearMap.id ℝ Q
  let B : Q →L[ℝ] Q →L[ℝ] ℝ := (innerSL ℝ).comp A
  have hc : IsCoercive B := by
    refine ⟨k-z, sub_pos.mpr hz, fun y => ?_⟩
    change (k-z)*‖y‖*‖y‖ ≤ ⟪K y-z • y,y⟫
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    linarith only [floorK y]
  refine ⟨hc.continuousLinearEquivOfBilin.symm, fun b => ?_⟩
  let G := hc.continuousLinearEquivOfBilin
  change A (G.symm b) = b
  have eq : A (G.symm b) = G (G.symm b) :=
    hc.unique_continuousLinearEquivOfBilin (fun _ => rfl)
  exact eq.trans (G.apply_symm_apply b)

theorem reduction [CompleteSpace Q] {P : Type*} [NormedAddCommGroup P]
    (D : P → ℝ) (V : P → Q) (K : Q →L[ℝ] Q) {z k : ℝ} (hz : z < k)
    (sym : ∀ x y, ⟪K x,y⟫ = ⟪x,K y⟫) (floorK : ∀ y, k * ‖y‖^2 ≤ ⟪K y,y⟫) :
    ∃ G : Q ≃L[ℝ] Q, (∀ b, K (G b) - z • G b = b) ∧
      ((∀ u v, z*(‖u‖^2 + ‖v‖^2) ≤ D u + 2*⟪V u,v⟫ + ⟪K v,v⟫) ↔
       (∀ u, z*‖u‖^2 + ⟪V u,G (V u)⟫ ≤ D u)) := by
  obtain ⟨G,sol⟩ := inverse_of_floor K hz floorK
  exact ⟨G,sol, block_criterion D V K z (fun u => G (V u)) sym
    (fun y => (mul_le_mul_of_nonneg_right hz.le (sq_nonneg _)).trans (floorK y))
    (fun u => sol (V u))⟩

def cost (w c B : ℝ) : ℝ :=
  (w-c + Real.sqrt ((w+c)^2 + 4*B^2))/2

theorem cost_bound (w c B t : ℝ) :
    w ≤ cost w c B ∧ w + 2*B*t - c*t^2 ≤ cost w c B * (1+t^2) := by
  let R := cost w c B
  have hs := Real.sq_sqrt (show 0 ≤ (w+c)^2 + 4*B^2 by positivity)
  have low : |w+c| ≤ Real.sqrt ((w+c)^2 + 4*B^2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (by positivity))
  obtain ⟨hl,hr⟩ := abs_le.mp low
  have hp : 0 ≤ R-w := by unfold R cost; linarith
  have hq : 0 ≤ R+c := by unfold R cost; linarith
  have he : (R-w)*(R+c) = B^2 := by unfold R cost; nlinarith only [hs]
  refine ⟨sub_nonneg.mp hp, ?_⟩
  have ineq : 2*B*t ≤ (R-w)+(R+c)*t^2 := by
    by_contra! h
    have pos : 0 < 2*B*t + ((R-w)+(R+c)*t^2) := by
      linarith only [h, hp, mul_nonneg hq (sq_nonneg t)]
    nlinarith only [mul_pos (sub_pos.mpr h) pos, sq_nonneg ((R-w)-(R+c)*t^2),
      congrArg (· * t^2) he]
  change _ ≤ R*(1+t^2)
  linarith only [ineq]

theorem signed_step (b₀ b₁ g : Q) {k₀ k₁ d₀ d₁ m₀ m₁ c w B : ℝ}
    (direct : d₀-d₁ ≤ w) (change : ‖b₁-b₀‖ ≤ B)
    (high : c*‖g‖^2 ≤ k₁-k₀)
    (old : m₀*(1+‖g‖^2) ≤ d₀ - 2*⟪b₀,g⟫ + k₀)
    (active : m₁*(1+‖g‖^2) = d₁ - 2*⟪b₁,g⟫ + k₁) :
    m₀ - m₁ ≤ cost w c B := by
  have cs := (le_abs_self _).trans ((abs_real_inner_le_norm (b₁-b₀) g).trans
    (mul_le_mul_of_nonneg_right change (norm_nonneg _)))
  rw [inner_sub_left] at cs
  apply (mul_le_mul_iff_left₀ (show 0 < 1+‖g‖^2 by positivity)).mp
  linarith only [direct, high, old, active, cs, (cost_bound w c B ‖g‖).2]

open Finset in

theorem box_budget {H : ℕ → Type*} [∀ i, NormedAddCommGroup (H i)]
    [∀ i, InnerProductSpace ℝ (H i)] (b₀ b₁ g : ∀ i, H i)
    (d₀ d₁ k₀ k₁ m w c B : ℕ → ℝ) {E D : ℝ} (init : E ≤ m 0)
    (direct : ∀ i, d₀ i - d₁ i ≤ w i) (change : ∀ i, ‖b₁ i - b₀ i‖ ≤ B i)
    (high : ∀ i, c i * ‖g i‖^2 ≤ k₁ i - k₀ i)
    (old : ∀ i, m i*(1+‖g i‖^2) ≤ d₀ i - 2*⟪b₀ i,g i⟫ + k₀ i)
    (active : ∀ i, m (i+1)*(1+‖g i‖^2) = d₁ i - 2*⟪b₁ i,g i⟫ + k₁ i)
    (budget : ∀ n, ∑ i ∈ range n, max (cost (w i) (c i) (B i)) 0 ≤ D)
    (margin : D < E) (n : ℕ) :
    E-D ≤ m n ∧ ∑ i ∈ range n, max (Real.log (m i) - Real.log (m (i+1))) 0 ≤
      Real.log (E/(E-D)) := by
  let f i := max (cost (w i) (c i) (B i)) 0
  let r n := E - ∑ i ∈ range n, f i
  have r₀ : r 0 = E := by simp [r]
  have compared (i) : E-D ≤ r i := sub_le_sub_left (budget i) E
  have pos (i) := (sub_pos.mpr margin).trans_le (compared i)
  have step (i) : r i - r (i+1) = f i := by
    unfold r
    rw [sum_range_succ]
    ring
  have dec (i) : r (i+1) ≤ r i := sub_nonneg.mp ((step i).symm ▸
    (le_max_right (cost (w i) (c i) (B i)) 0 : 0 ≤ f i))
  have hs (i) : m i - m (i+1) ≤ r i - r (i+1) := by
    rw [step]
    exact (signed_step _ _ _ (direct i) (change i) (high i) (old i)
      (active i)).trans (le_max_left _ _)
  have res := Softening.reserve m r (r₀.symm ▸ init) pos dec hs n
  refine ⟨(compared n).trans res.1, res.2.trans ?_⟩
  have hE : 0 < E := r₀ ▸ pos 0
  rw [r₀, Real.log_div hE.ne' (sub_pos.mpr margin).ne']
  exact sub_le_sub_left (Real.log_le_log (sub_pos.mpr margin) (compared n)) E.log

theorem rising_cost {w c : ℝ} (hw : 0 ≤ w) (hc : 0 < c) (B : ℝ) :
    cost w c B ≤ w + B^2/c := by
  have hs := Real.sq_sqrt (show 0 ≤ (w+c)^2 + 4*B^2 by positivity)
  have he : (cost w c B-w)*(cost w c B+c) = B^2 := by
    unfold cost
    nlinarith only [hs]
  have low := (cost_bound w c B 0).1
  have h : cost w c B-w ≤ B^2/c := by
    rw [le_div_iff₀ hc]
    nlinarith only [he, mul_nonneg (sub_nonneg.mpr low) (hw.trans low)]
  linarith

theorem neutral_cost (B : ℝ) : cost 0 0 B = |B| := by
  unfold cost
  rw [show (0+0:ℝ)^2 + 4*B^2 = (2*B)^2 by ring, Real.sqrt_sq_eq_abs,
    abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  ring

theorem complex_matrix {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (D : Matrix ι ι ℂ) (V : Matrix κ ι ℂ) (K : Matrix κ κ ℂ)
    [Invertible K] (hK : K.PosDef) :
    (Matrix.fromBlocks D V.conjTranspose V K).PosSemidef ↔
      (D - V.conjTranspose * K⁻¹ * V).PosSemidef := by
  simpa using Matrix.PosDef.fromBlocks₂₂ D V.conjTranspose hK

theorem half_splitting {d k h x y : ℝ} (order : x ≤ y)
    (poly : ∀ z : ℝ, (d-z)*(k-z)-h^2 = (x-z)*(y-z)) :
    |h| ≤ (y-x)/2 ∧ (|h| = (y-x)/2 ↔ d = k) := by
  have tr : d+k = x+y := by linarith only [poly 0, poly 1]
  have disc : (y-x)^2 = (d-k)^2 + 4*h^2 := by
    nlinarith only [poly 0, congrArg (· ^ 2) tr]
  have pos : 0 ≤ (y-x)/2 := by linarith
  have bound : |h| ≤ (y-x)/2 := by
    rw [← abs_of_nonneg pos, ← sq_le_sq]
    nlinarith only [disc, sq_nonneg (d-k)]
  refine ⟨bound, ?_, ?_⟩
  · intro eq
    have hh := congrArg (· ^ 2) eq
    rw [sq_abs] at hh
    nlinarith only [hh, disc]
  · intro eq
    by_contra hne
    have lt := lt_of_le_of_ne bound hne
    rw [eq] at disc
    nlinarith only [disc, sq_abs h,
      mul_pos (sub_pos.mpr lt) (by linarith [abs_nonneg h] : 0 < (y-x)/2 + |h|)]

theorem indistinguishable (x y z : ℝ) :
    (x-z)*(y-z)-(0:ℝ)^2 = (x-z)*(y-z) ∧
    ((x+y)/2-z)^2-((y-x)/2)^2 = (x-z)*(y-z) := by
  constructor <;> ring

end Gromov.Quantum.ResponseComparison
