module

public import ym_mass_gap.opposite.coupling

/-! Reveal the near observation one coordinate at a time. A split costs
the Hellinger distance between its two conditional laws times the geometric
mean of the two parent masses. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open MeasureTheory Real
open Gromov.Quantum.ThermalScale YMMassGap.RigidityStep

namespace YMMassGap.Opposite.Reveal
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

structure Law (I : Type) [Fintype I] where
  mass : I → ℝ
  nn : ∀ i, 0 ≤ mass i
  unit : ∑ i, mass i = 1

lemma chain (P Q : I → ℝ) (p q : I → Law J) (e : I × J ≃ K) (U V : K → ℝ)
    (a : ∀ i, 0 ≤ P i) (b : ∀ i, 0 ≤ Q i)
    (u : ∀ i j, U (e (i,j)) = P i * (p i).mass j)
    (v : ∀ i j, V (e (i,j)) = Q i * (q i).mass j) :
    dist U V = dist P Q +
      ∑ i, √(P i)*√(Q i)*dist (p i).mass (q i).mass := by
  unfold dist
  rw [← e.sum_comp,Fintype.sum_prod_type,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp_rw [u,v,Real.sqrt_mul (a i),Real.sqrt_mul (b i)]
  have eq (j : J) :
      (√(P i)*√((p i).mass j)-√(Q i)*√((q i).mass j))^2 =
      (P i-√(P i)*√(Q i))*(p i).mass j + (Q i-√(P i)*√(Q i))*(q i).mass j +
        √(P i)*√(Q i)*(√((p i).mass j)-√((q i).mass j))^2 := by
    rw [sub_sq,sub_sq,mul_pow,mul_pow,Real.sq_sqrt (a i),Real.sq_sqrt (b i),
      Real.sq_sqrt ((p i).nn j),Real.sq_sqrt ((q i).nn j)]
    ring
  simp_rw [eq,Finset.sum_add_distrib,← Finset.mul_sum,(p i).unit,(q i).unit]
  rw [sub_sq,Real.sq_sqrt (a i),Real.sq_sqrt (b i)]
  ring

/-- A common probability space for two external fields. The law of the pair
may be singular, and may differ at every prefix and every separator. -/
structure Plan (J : Type) [Fintype J] where
  Ω : Type
  [top : TopologicalSpace Ω]
  [compact : CompactSpace Ω]
  [meas : MeasurableSpace Ω]
  [opens : OpensMeasurableSpace Ω]
  ρ : Measure Ω
  [prob : IsProbabilityMeasure ρ]
  M : Observation SU2 J
  V : Ω → Field.Vec
  W : Ω → Field.Vec
  left : Continuous V
  right : Continuous W

attribute [instance] Plan.top Plan.compact Plan.meas Plan.opens Plan.prob

namespace Plan
variable (p : Plan J)

def prior : Law J :=
  ⟨Field.avg p.ρ p.M p.W,Field.avg_nn p.ρ p.M p.W,Field.avg_unit p.M p.right⟩

def posterior : Law J :=
  ⟨Field.avg p.ρ p.M p.V,Field.avg_nn p.ρ p.M p.V,Field.avg_unit p.M p.left⟩

def expense := ∫ u, Field.price (p.V u) (p.W u) ∂p.ρ

lemma control : dist p.posterior.mass p.prior.mass ≤ p.expense :=
  Field.coupling p.M p.left p.right

end Plan

/-- A finite sequence of readings leading to two unnormalized outcome laws.
The root masses agree. Tensor outcomes can be reindexed arbitrarily. -/
inductive Tree : (I : Type) → [Fintype I] → (I → ℝ) → (I → ℝ) → ℝ → Prop where
  | start {I : Type} [Fintype I] (P : I → ℝ) : Tree I P P 0
  | split {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
      {P Q : I → ℝ} {U V : K → ℝ} {r : ℝ} (prev : Tree I P Q r)
      (a : ∀ i, 0 ≤ P i) (b : ∀ i, 0 ≤ Q i)
      (e : I × J ≃ K) (p q : I → Law J) (d : I → ℝ)
      (cost : ∀ i, dist (p i).mass (q i).mass ≤ d i)
      (u : ∀ i j, U (e (i,j)) = P i * (p i).mass j)
      (v : ∀ i j, V (e (i,j)) = Q i * (q i).mass j) :
      Tree K U V (r + ∑ i, √(P i)*√(Q i)*d i)
  | next {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
      {P Q : I → ℝ} {U V : K → ℝ} {r : ℝ} (prev : Tree I P Q r)
      (a : ∀ i, 0 ≤ P i) (b : ∀ i, 0 ≤ Q i)
      (e : I × J ≃ K) (p : I → Plan J)
      (u : ∀ i j, U (e (i,j)) = P i * (p i).posterior.mass j)
      (v : ∀ i j, V (e (i,j)) = Q i * (p i).prior.mass j) :
      Tree K U V (r + ∑ i, √(P i)*√(Q i)*(p i).expense)

lemma Tree.bound {P Q : I → ℝ} {r : ℝ} (t : Tree I P Q r) : dist P Q ≤ r := by
  induction t with
  | start => simp [dist]
  | split prev a b e p q d cost u v ih =>
    rw [chain _ _ p q e _ _ a b u v]
    exact add_le_add ih (Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (cost i) (by positivity))
  | next prev a b e p u v ih =>
    rw [chain _ _ (fun i => (p i).posterior) (fun i => (p i).prior) e _ _ a b u v]
    exact add_le_add ih (Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (p i).control (by positivity))

variable {X : Type} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    [SecondCountableTopology X] {L : X → X → ℝ}

/-- Only an integrable majorant of the expenses is needed. Couplings
at different separator values may be selected independently. -/
theorem tree_cost (M : Observation X I)
    (h : Continuous (fun p : X × X => L p.1 p.2)) (l : ∀ x y, 0 ≤ L x y)
    (hp : 0 < hs μ (block μ L)) (r : X × X → ℝ) (hr : Integrable r (μ.prod μ))
    (tree : ∀ᵐ z ∂μ.prod μ, ∃ t, Tree I (actual μ L M z) (base μ L M z) t ∧
      amplitude μ L z * t ≤ r z) :
    cost μ L M ≤ 4 * ∫ z, r z ∂μ.prod μ := by
  apply (cost_info M h l hp).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have hc : Continuous (amplitude μ L) := bridge_cont h continuous_const
  refine integral_mono_ae (ci (show Continuous (fun z => amplitude μ L z *
    dist (actual μ L M z) (base μ L M z)) from hc.mul (dist_cont M h))) hr ?_
  filter_upwards [tree] with z hz
  obtain ⟨t,tb,b⟩ := hz
  exact (mul_le_mul_of_nonneg_left tb.bound (bridge_nn l (fun _ => zero_le_one) z)).trans b

open Torus
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {ν : Measure G} [IsProbabilityMeasure ν] [ν.IsInvInvariant] [ν.IsOpenPosMeasure]
  {A : Action G} {h : ℕ}

theorem resolve_tree (hh : 0 < h) (M : Fine A (2*h) I)
    (r : Slice G (space (2*h)) × Slice G (space (2*h)) → ℝ)
    (hr : Integrable r ((links ν _).prod (links ν _)))
    (tree : let μ := links ν (space (2*h) × Fin 3)
            let L := slab A ν (shiftAt (2*h)) h
            ∀ᵐ z ∂μ.prod μ, ∃ t, Tree I (actual μ L M.obs z) (base μ L M.obs z) t ∧
              amplitude μ L z * t ≤ r z)
    (small : (∫ z, r z ∂(links ν _).prod (links ν _)) ≤ 1/16384) :
    Resolved A ν (2*h) := by
  apply resolve_cost hh M
  have gl := slab_gluing (ν := ν) A (shiftAt (2*h))
  obtain ⟨_,l,hl,d⟩ := gl.levels
  have hp := (pow_pos (pow_pos hl (2*h)) 2).trans_le (d (2*h) (by omega)).lower
  rw [gl.double hh] at hp
  have nn : ∀ x y, 0 ≤ slab A ν (shiftAt (2*h)) h x y :=
    fun x y => (gl.pos h hh x y).le
  apply (tree_cost M.obs (gl.cont h hh) nn hp r hr tree).trans
  linarith only [small]

end YMMassGap.Opposite.Reveal
