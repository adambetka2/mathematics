module

public import ym_mass_gap.opposite.dual

/-! A comparison of finite predictions allowing a change in both
the weights and the directions. No uniform lower density is needed. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open MeasureTheory Real Set
open Gromov.Quantum.ThermalScale YMMassGap.RigidityStep

namespace YMMassGap.Opposite.Mixed
open Reveal YMMassGap.Opposite.Field

variable {J S : Type} [Fintype J] [Fintype S]

/-- Every atom has combined mass two. This avoids singular normalizations
when only one side puts mass at a direction. -/
def fractions := {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1^2+p.2^2 = 2}

instance : CompactSpace fractions := by
  apply isCompact_iff_compactSpace.mp
  apply (isCompact_Icc (a := ((0,0) : ℝ × ℝ)) (b := (2,2))).of_isClosed_subset
  · exact (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_const continuous_snd).inter
        (isClosed_eq ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const))
  rintro ⟨x,y⟩ ⟨hx,hy,h⟩
  change x^2 + y^2 = 2 at h
  exact ⟨⟨hx,hy⟩,show x ≤ 2 ∧ y ≤ 2 from
    ⟨by nlinarith [sq_nonneg y],by nlinarith [sq_nonneg x]⟩⟩

abbrev Atom := fractions × SU2 × SU2

def overlap (R : ℝ) (a b : SU2) := max 0 (1-R/8*displacement (a,b))
def cost (R : ℝ) (p : Atom) :=
  2-2*p.1.val.1*p.1.val.2*overlap R p.2.1 p.2.2

def shellLaw (M : Observation SU2 J) (R : ℝ) (a : SU2) : Law J where
  mass := reading M (axis R a)
  nn := M.nn_mix _ _
  unit := (M.sum_mix _ (ca _) (ca _)).trans (norm _)

abbrev Pair (J : Type) := (J → ℝ) × (J → ℝ)

def image (M : Observation SU2 J) (R : ℝ) (p : Atom) : Pair J :=
  (p.1.val.1^2 • (shellLaw M R p.2.1).mass,p.1.val.2^2 • (shellLaw M R p.2.2).mass)

lemma affinity (M : Observation SU2 J) {R : ℝ} (hr : 0 ≤ R) (a b : SU2) :
    overlap R a b ≤
      ∑ i, √((shellLaw M R a).mass i)*√((shellLaw M R b).mass i) := by
  refine max_le (Finset.sum_nonneg fun _ _ => by positivity) ?_
  have h : Reveal.dist (shellLaw M R a).mass (shellLaw M R b).mass ≤
      R/4*displacement (a,b) := angular M hr a b
  rw [sum_dist (shellLaw M R a).nn (shellLaw M R b).nn,
    (shellLaw M R a).unit,(shellLaw M R b).unit] at h
  linarith

lemma one_atom (M : Observation SU2 J) {R : ℝ} (hr : 0 ≤ R) (p : Atom) :
    Reveal.dist (image M R p).1 (image M R p).2 ≤ cost R p := by
  obtain ⟨⟨⟨x,y⟩,hx,hy,h⟩,a,b⟩ := p
  let u := shellLaw M R a
  let v := shellLaw M R b
  change 0 ≤ x at hx
  change 0 ≤ y at hy
  change x^2+y^2 = 2 at h
  change Reveal.dist (fun i => x^2 * u.mass i) (fun i => y^2 * v.mass i) ≤ 2-2*x*y*overlap R a b
  rw [sum_dist (fun i => mul_nonneg (sq_nonneg x) (u.nn i))
    (fun i => mul_nonneg (sq_nonneg y) (v.nn i))]
  simp only [← Finset.mul_sum,u.unit,v.unit,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hx,Real.sqrt_sq hy,mul_one,h]
  have z (i : J) : x*√(u.mass i)*(y*√(v.mass i)) =
      x*y*(√(u.mass i)*√(v.mass i)) := by ring
  simp_rw [z,← Finset.mul_sum]
  have l : overlap R a b ≤ ∑ i, √(u.mass i)*√(v.mass i) := affinity M hr a b
  linarith only [mul_le_mul_of_nonneg_left l (mul_nonneg hx hy)]

lemma average (M : Observation SU2 J) {R : ℝ} (hr : 0 ≤ R)
    (w : S → ℝ) (nn : ∀ i, 0 ≤ w i) (x : S → Atom) :
    let E := ∑ i, w i • image M R (x i)
    Reveal.dist E.1 E.2 ≤ ∑ i, w i*cost R (x i) := by
  let u := fun j i => (image M R (x i)).1 j
  let v := fun j i => (image M R (x i)).2 j
  have a (j i) : 0 ≤ u j i := mul_nonneg (sq_nonneg _) ((shellLaw _ _ _).nn j)
  have b (j i) : 0 ≤ v j i := mul_nonneg (sq_nonneg _) ((shellLaw _ _ _).nn j)
  simp only [Reveal.dist,Prod.fst_sum,Prod.snd_sum,Prod.smul_fst,Prod.smul_snd,
    Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  apply (Finset.sum_le_sum (s:=Finset.univ) fun j _ => convex_sqrt w nn (a j) (b j)).trans
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro i _
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (one_atom M hr (x i)) (nn _)

end YMMassGap.Opposite.Mixed
