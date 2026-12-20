module

public import gromov.quantum.gtg.evolution.continuum
public import gromov.quantum.gtg.covariant.gauge

@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Real
namespace Gromov.Quantum.GTG.Covariant

open Evolution Gromov.Physics Gromov.Physics.YangMills

variable {d : ℕ}

/-- A color field in the adjoint representation over time and one space dimension. -/
abbrev Color (d : ℕ) := ℝ → ℝ → Vec d

def dens (u : Color d) : Field := fun s x => euclInner (u s x) (u s x)

/-- The covariant derivative w of u and the covariant derivative z of w for a
potential a that may vary in time and space. The last condition holds for
periodic fields and for fields glued by a rotation of color space. -/
structure Matter (L : MetricLieAlg d) (a u v w z : Color d) : Prop where
  cu : Continuous (fun p : ℝ × ℝ => u p.1 p.2)
  cv : Continuous (fun p : ℝ × ℝ => v p.1 p.2)
  cw : Continuous (fun p : ℝ × ℝ => w p.1 p.2)
  time : ∀ s x, HasDerivAt (fun r => u r x) (v s x) s
  space : ∀ s x, HasDerivAt (u s) (w s x-L.bracket (a s x) (u s x)) x
  second : ∀ s x, HasDerivAt (w s) (z s x-L.bracket (a s x) (w s x)) x
  glue : ∀ s, euclInner (u s 1) (w s 1) = euclInner (u s 0) (w s 0)

theorem inner_cont {X : Type*} [TopologicalSpace X] {u v : X → Vec d} (hu : Continuous u)
    (hv : Continuous v) : Continuous (fun x => euclInner (u x) (v x)) := by
  unfold euclInner
  fun_prop

theorem inner_add (u v w : Vec d) : euclInner u (v+w) = euclInner u v+euclInner u w := by
  simp [euclInner, mul_add, sum_add_distrib]

theorem inner_sub (u v w : Vec d) : euclInner u (v-w) = euclInner u v-euclInner u w := by
  simp [euclInner, mul_sub, sum_sub_distrib]

theorem inner_smul (c : ℝ) (u v : Vec d) : euclInner u (c • v) = c*euclInner u v := by
  simp only [euclInner, Pi.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

variable {L : MetricLieAlg d} {a u v w z : Color d} {ν ρ κ t : ℝ}

def colorLoss (ν κ : ℝ) (u w : Color d) : Field := fun s x => 2*ν*dens w s x+2*κ*dens u s x^2

/-- Energy balance for a covariant reaction-diffusion equation. Neither the
potential a nor the time component q appears in it. -/
theorem Matter.balance (h : Matter L a u v w z) (q : ℝ → Vec d)
    (eq : ∀ x, v t x+L.bracket (q x) (u t x) =
      ν • z t x+ρ • u t x-(κ*dens u t x) • u t x) :
    Flow (total (dens u)) (total (colorLoss ν κ u w)) (2*ρ) t := by
  have su : Continuous (u t) := h.cu.comp (continuous_const.prodMk continuous_id)
  have sw : Continuous (w t) := h.cw.comp (continuous_const.prodMk continuous_id)
  apply integrate (b := fun s x => 2*euclInner (u s x) (v s x))
    (fun x => 2*ν*euclInner (u t x) (w t x))
  · exact inner_cont h.cu h.cu
  · exact (continuous_const.mul (inner_cont sw sw)).add
      (continuous_const.mul ((inner_cont su su).pow 2))
  · exact continuous_const.mul (inner_cont h.cu h.cv)
  · intro s x
    have k := inner_deriv (h.time s x) (h.time s x)
    rw [inner_comm (v s x), ← two_mul] at k
    exact k
  · intro x
    have k := (inner_deriv (h.space t x) (h.second t x)).const_mul (2*ν)
    convert k using 1
    have e := congrArg (euclInner (u t x)) (eq x)
    rw [inner_add, inner_sub, inner_add, inner_smul, inner_smul, inner_smul] at e
    have r0 := L.ad_invariant (q x) (u t x) (u t x)
    rw [inner_comm (L.bracket (q x) (u t x))] at r0
    have r1 := L.ad_invariant (a t x) (u t x) (w t x)
    rw [inner_comm (w t x-L.bracket (a t x) (u t x)), inner_sub, inner_sub,
      inner_comm (w t x) (L.bracket (a t x) (u t x))]
    simp only [colorLoss, dens] at e ⊢
    linear_combination 2*e-r0+2*ν*r1
  · rw [h.glue t]

/-- A quantitative rate needs coverage of the color field by its covariant gradient. -/
theorem Matter.decay (h : Matter L a u v w z) (q : Color d) {k r s : ℝ} (hrs : r ≤ s)
    (eq : ∀ t ∈ Set.Icc r s, ∀ x, v t x+L.bracket (q t x) (u t x) =
      ν • z t x+ρ • u t x-(κ*dens u t x) • u t x)
    (cover : ∀ t ∈ Set.Icc r s, k*total (dens u) t ≤ total (colorLoss ν κ u w) t) :
    total (dens u) s ≤ exp ((2*ρ-k)*(s-r))*total (dens u) r := by
  obtain ⟨l,hl,e⟩ := Flow.window hrs (fun t ht => h.balance (q t) (eq t ht)) cover
  unfold Step at e
  linarith only [hl,e]

theorem Matter.bound (h : Matter L a u v w z) (q : Color d) (hν : 0 ≤ ν) (hκ : 0 ≤ κ)
    {r s : ℝ} (hrs : r ≤ s)
    (eq : ∀ t ∈ Set.Icc r s, ∀ x, v t x+L.bracket (q t x) (u t x) =
      ν • z t x+ρ • u t x-(κ*dens u t x) • u t x) :
    total (dens u) s ≤ exp (2*ρ*(s-r))*total (dens u) r := by
  have k := h.decay q (k := 0) hrs eq fun t _ => by
    rw [zero_mul]
    exact total_nonneg fun x => add_nonneg
      (mul_nonneg (mul_nonneg zero_le_two hν) (inner_self_nonneg _))
      (mul_nonneg (mul_nonneg zero_le_two hκ) (sq_nonneg _))
  rwa [sub_zero] at k

/-- A color field parallel to a constant potential solves the massless equation
and keeps its energy. A nonzero potential alone therefore gives no rate. -/
theorem aligned (L : MetricLieAlg d) (c : Vec d) (ν : ℝ) :
    Matter L (fun _ _ => c) (fun _ _ => c) (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) ∧
    (∀ _x : ℝ, (0 : Vec d)+L.bracket 0 c = ν • (0 : Vec d)+(0:ℝ) • c-((0:ℝ)*euclInner c c) • c) ∧
    ∀ t, total (dens (fun _ _ => c)) t = euclInner c c := by
  refine ⟨⟨continuous_const,continuous_const,continuous_const,fun _ _ => hasDerivAt_const _ _,
    fun _ x => ?_,fun _ x => ?_,fun _ => rfl⟩,fun _ => ?_,fun t => ?_⟩
  · simpa [L.bracket_self] using hasDerivAt_const x c
  · simpa [L.bracket_zero_right] using hasDerivAt_const x (0 : Vec d)
  · simp [L.bracket_zero_left]
  · simp [total, dens]

/-- Three mutually noncommuting directions detect every color equally. This
is the coverage that a single direction lacks. -/
theorem round_cover (r : ℝ) (c : Vec 3) :
    ∑ i : Fin 3, euclInner (su2.bracket (r • eVec i) c) (su2.bracket (r • eVec i) c) =
      2*r^2*euclInner c c := by
  simp [su2, su2Bracket, eVec, euclInner, Fin.sum_univ_three]
  ring

end Gromov.Quantum.GTG.Covariant
