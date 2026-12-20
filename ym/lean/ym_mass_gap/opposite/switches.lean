module

public import ym_mass_gap.opposite.coarse

/-! Quadratic accumulation of errors under commuting coordinate exchanges.
The exchange symmetry is needed only for the reference measure. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open MeasureTheory Real
open Gromov.Quantum.ThermalScale YMMassGap.RigidityStep

namespace YMMassGap.Opposite
open scoped Classical
variable {X J : Type} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X] [Fintype J]

structure Switches (μ : Measure X) (J : Type) [Fintype J] where
  turn : Finset J → X × X → X × X
  cont : ∀ s, Continuous (turn s)
  inv : ∀ s (f : X × X → ℝ), Continuous f →
    (∫ p, f (turn s p) ∂μ.prod μ) = ∫ p, f p ∂μ.prod μ
  empty : ∀ p, turn ∅ p = p
  full : ∀ p, turn Finset.univ p = p.swap
  add : ∀ i s, i ∉ s → ∀ p, turn (insert i s) p = turn {i} (turn s p)
  cancel : ∀ i s, i ∉ s → ∀ p, turn (insert i s) (turn {i} p) = turn s p

namespace Switches
variable {μ : Measure X} [IsProbabilityMeasure μ] (S : Switches μ J)
  {F : X × X → ℝ}

def cost (F : X × X → ℝ) (s : Finset J) :=
  ∫ p, (F p - F (S.turn s p))^2 ∂μ.prod μ

theorem subadditive (c : Continuous F) (s : Finset J) {i : J} (hi : i ∉ s) :
    S.cost F (insert i s) ≤ S.cost F {i} + S.cost F s := by
  let d (s : Finset J) := fun p => (F p - F (S.turn s p))^2
  have cd (s) : Continuous (d s) := (c.sub (c.comp (S.cont s))).pow 2
  let D := fun p => d (insert i s) p + d (insert i s) (S.turn {i} p)
  let E := fun p => d {i} p + d {i} (S.turn s p)
  let B := fun p => d s p + d s (S.turn {i} p)
  have cD : Continuous D := (cd _).add ((cd _).comp (S.cont _))
  have cE : Continuous E := (cd _).add ((cd _).comp (S.cont _))
  have cB : Continuous B := (cd _).add ((cd _).comp (S.cont _))
  have h : (∫ p, D p ∂μ.prod μ) ≤ ∫ p, E p + B p ∂μ.prod μ := by
    apply integral_mono (ci cD) (ci (cE.add cB))
    intro p
    have eq : S.turn s (S.turn {i} p) = S.turn (insert i s) p := by
      have hh := S.cancel i s hi (S.turn {i} p)
      have a := S.cancel i ∅ (Finset.notMem_empty _) p
      change S.turn {i} (S.turn {i} p) = S.turn ∅ p at a
      rw [S.empty] at a
      rwa [a,eq_comm] at hh
    dsimp only [D,E,B,d,Pi.add_apply]
    rw [eq,S.cancel i s hi,S.add i s hi]
    linarith only [sq_nonneg (F p - F (S.turn {i} p) - F (S.turn s p) +
      F (S.turn {i} (S.turn s p)))]
  rw [integral_add (ci cE) (ci cB)] at h
  unfold D E B at h
  erw [integral_add (ci (cd (insert i s))) (ci ((cd _).comp (S.cont _))),
    integral_add (ci (cd _)) (ci ((cd _).comp (S.cont _))),
    integral_add (ci (cd _)) (ci ((cd _).comp (S.cont _))),
    S.inv _ _ (cd _), S.inv _ _ (cd _), S.inv _ _ (cd _)] at h
  change _ ≤ (∫ p, d {i} p ∂μ.prod μ) + ∫ p, d s p ∂μ.prod μ
  unfold cost
  dsimp only [d] at h ⊢
  linarith only [h]

theorem telescope (c : Continuous F) (s : Finset J) :
    S.cost F s ≤ ∑ i ∈ s, S.cost F {i} := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [cost,S.empty]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (S.subadditive c s hi).trans (add_le_add le_rfl ih)

theorem from_local (c : Continuous F) (e : J → ℝ)
    (h : ∀ i p, (F p - F (S.turn {i} p))^2 ≤ e i ^ 2 * (F p * F p)) :
    S.cost F Finset.univ ≤ (∑ i, e i ^ 2) * dot (μ.prod μ) F F := by
  apply (S.telescope c _).trans
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  unfold cost dot
  rw [← integral_const_mul]
  exact integral_mono (ci ((c.sub (c.comp (S.cont _))).pow 2))
    (ci ((c.mul c).const_mul _)) (h i)

variable {u v : X → ℝ}

def pair (u v : X → ℝ) (p : X × X) := u p.1 * v p.2

omit [TopologicalSpace X] [CompactSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X] in
theorem pair_dot (μ : Measure X) [IsProbabilityMeasure μ] (a b c d : X → ℝ) :
    dot (μ.prod μ) (pair a b) (pair c d) = dot μ a c * dot μ b d := by
  unfold dot
  rw [← integral_prod_mul]
  apply integral_congr_ae
  filter_upwards with p
  unfold pair
  ring

theorem full_cost (cu : Continuous u) (cv : Continuous v) :
    S.cost (pair u v) Finset.univ =
      2 * (dot μ u u * dot μ v v - (dot μ u v)^2) := by
  have a : Continuous (pair u v) := (cu.comp continuous_fst).mul (cv.comp continuous_snd)
  have b : Continuous (pair v u) := (cv.comp continuous_fst).mul (cu.comp continuous_snd)
  have eq (p : X × X) : pair u v (S.turn Finset.univ p) = pair v u p := by
    rw [S.full]; exact mul_comm _ _
  unfold cost
  simp_rw [eq,sub_sq,sq,mul_assoc]
  erw [integral_add ((ci (a.mul a)).sub ((ci (a.mul b)).const_mul 2)) (ci (b.mul b)),
    integral_sub (ci (a.mul a)) ((ci (a.mul b)).const_mul 2),integral_const_mul]
  change dot (μ.prod μ) (pair u v) (pair u v) - 2*dot (μ.prod μ) (pair u v) (pair v u)
    + dot (μ.prod μ) (pair v u) (pair v u) = _
  rw [pair_dot,pair_dot,pair_dot,swap v u]
  ring

def Local (u v : X → ℝ) (e : J → ℝ) :=
  ∀ i p, (pair u v p - pair u v (S.turn {i} p))^2 ≤ e i ^ 2 * (pair u v p * pair u v p)

theorem angle (cu : Continuous u) (cv : Continuous v)
    (pos : 0 ≤ dot μ u v) {e : J → ℝ} (h : S.Local u v e) :
    √(dot μ u u) * √(dot μ v v) - dot μ u v ≤
      ((∑ i, e i ^ 2)/2) * (√(dot μ u u) * √(dot μ v v)) := by
  have a : Continuous (pair u v) := (cu.comp continuous_fst).mul (cv.comp continuous_snd)
  have l := S.from_local a e h
  rw [S.full_cost cu cv,pair_dot] at l
  let r := √(dot μ u u) * √(dot μ v v)
  have eq : r^2 = dot μ u u * dot μ v v := by
    rw [show r = _ from rfl, mul_pow,Real.sq_sqrt (dot_nn _ _),Real.sq_sqrt (dot_nn _ _)]
  have nn : 0 ≤ r := mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _)
  change r - _ ≤ _ * r
  rcases nn.eq_or_lt with hz | hp
  · rw [← hz]; linarith
  by_cases b : r ≤ dot μ u v
  · exact (sub_nonpos.mpr b).trans (mul_nonneg (by positivity) nn)
  rw [← eq] at l
  apply le_of_mul_le_mul_right _ hp
  linarith only [l,mul_nonneg pos (sub_nonneg.mpr (le_of_not_ge b))]

end Switches
variable {I : Type} [Fintype I] {μ : Measure X} [IsProbabilityMeasure μ]
  {f g : X → ℝ} (M : Observation X I)

def masked (i : I) (f : X → ℝ) (x : X) := √(M.mask i x)*f x

omit [CompactSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X]
    [IsProbabilityMeasure μ] in
theorem masked_dot (i : I) (f g : X → ℝ) :
    dot μ (masked M i f) (masked M i g) = M.mix μ f g i := by
  unfold dot masked Observation.mix
  apply integral_congr_ae
  filter_upwards with x
  rw [mul_mul_mul_comm,← sq,Real.sq_sqrt (M.nn i x)]

theorem coordinate_bound (S : Switches μ J)
    (cf : Continuous f) (cg : Continuous g) (hf : dot μ f f = 1) (hg : dot μ g g = 1)
    (pos : ∀ x, 0 ≤ f x * g x) {e : J → ℝ}
    (loc : ∀ i, S.Local (masked M i f) (masked M i g) e) :
    1 - dot μ f g ≤ M.visible μ f g + (∑ j, e j ^ 2)/2 := by
  rw [M.split cf cg]
  apply add_le_add le_rfl
  have b : 0 ≤ M.visible μ f g := by
    have l := visible_eq M cf cg hf hg
    linarith only [l,Finset.sum_nonneg (s := Finset.univ) (fun i _ =>
      sq_nonneg (√(M.mix μ f f i) - √(M.mix μ g g i)))]
  have l : ∑ i, √(M.mix μ f f i) * √(M.mix μ g g i) ≤ 1 := sub_nonneg.mp b
  apply le_trans _ (mul_le_of_le_one_right (by positivity : 0 ≤ (∑ j, e j ^ 2)/2) l)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have p : 0 ≤ dot μ (masked M i f) (masked M i g) := by
    rw [masked_dot]
    exact integral_nonneg fun x => mul_nonneg (M.nn i x) (pos x)
  have a := S.angle (u := masked M i f) (v := masked M i g) (((M.cont i).sqrt).mul cf) (((M.cont i).sqrt).mul cg) p (loc i)
  simpa only [masked_dot,Observation.hidden] using a

end YMMassGap.Opposite
