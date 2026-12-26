module

public import WeightedPullbacks.OpenFrame

@[expose] public section
noncomputable section
set_option autoImplicit false

open Finset Filter Topology

namespace Wave3.Pullbacks.Frame

open Gromov Gromov.Jets Gromov.Jets.RealChart HigherOrderPDE HigherOrderPDE.Waring Module LinearMap
open scoped ContDiff
variable {n a d k : ℕ}
open Wave3.JetDimension (Input pad cutJet agrees product_agrees)

def dilate (r : ℝ) (x : Scalar n ℝ) : Scalar n ℝ := fun b => r ^ deg b * x b

lemma delta_dilate (r : ℝ) (x : Scalar n ℝ) (i : Fin n) :
    delta i (dilate r x) = r • dilate r (delta i x) := by
  ext
  simp only [delta,dilate,deg_step,pow_succ,Pi.smul_apply,smul_eq_mul]
  ring

lemma dilate_times (r : ℝ) (x y : Scalar n ℝ) :
    times (dilate r x) (dilate r y) = dilate r (times x y) := by
  funext b
  induction b using mi_induction generalizing x y with
  | base => simp [dilate,deg]
  | step b i ih =>
    rw [times_next,delta_dilate,delta_dilate,times_scale_left,times_scale,ih,ih]
    simp only [dilate,deg_step,pow_succ,times_next]
    ring

def SolvedAt (c : Assignment a d) (g : MetricJet n) :=
  ∃ (w : Maps n a) (z : Maps n d), (∀ i, 0 < w i 0) ∧ rows c (squaredJet w) z = g

lemma unscale {c : Assignment a d} {g : MetricJet n} {r : ℝ} (hr : r ≠ 0)
    (h : SolvedAt c (fun t => dilate r (g t))) : SolvedAt c g := by
  obtain ⟨w,z,hw,hg⟩ := h
  let W : Maps n a := fun i => dilate r⁻¹ (w i)
  let Z : Maps n d := fun j => r • dilate r⁻¹ (z j)
  have hz (i : Fin n) (j : Fin d) : delta i (Z j) = dilate r⁻¹ (delta i (z j)) := by
    change r • delta i (dilate r⁻¹ (z j)) = _
    rw [delta_dilate,smul_inv_smul₀ hr]
  have hw' (o : Option (Fin a)) (x : Scalar n ℝ) :
      term (squaredJet W) o (dilate r⁻¹ x) = dilate r⁻¹ (term (squaredJet w) o x) := by
    cases o with
    | none => rfl
    | some i => simp only [term,squaredJet,W,dilate_times]
  refine ⟨W,Z,fun i => by simpa [W,dilate,deg] using hw i,?_⟩
  funext t b
  suffices hh : rows c (squaredJet W) Z t b = dilate r⁻¹ (rows c (squaredJet w) z t) b by
    rw [hh,hg]
    simp [dilate,hr]
  unfold rows
  simp only [hz,dilate_times,hw']
  simp [dilate,Finset.mul_sum]

def shadow (g : MetricJet n) (y : Data n 3) (r : ℝ) : Data n 3 :=
  fun i => if deg (coord i.2) ≤ 2 then dilate r (g i.1) (coord i.2) else y i

lemma shadow_continuous (g : MetricJet n) (y : Data n 3) :
    Continuous (shadow g y) := by
  apply continuous_pi
  rintro ⟨t,b⟩
  simp only [shadow,dilate]
  split_ifs <;> fun_prop

lemma shadow_zero {g : MetricJet n} {y : Data n 3}
    (hy : ∀ t (b : Box n 3), deg (coord b) ≤ 2 →
      y (t,b) = if coord b = 0 then g t 0 else 0) : shadow g y 0 = y := by
  funext ⟨t,b⟩
  simp only [shadow]
  split_ifs with h
  · rw [hy t b h]
    by_cases he : coord b = 0
    · simp [he,dilate,deg]
    · have hp : deg (coord b) ≠ 0 := by
        intro h0
        apply he
        funext i
        have hi : coord b i ≤ deg (coord b) :=
          Finset.single_le_sum (f := coord b) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
        change coord b i = 0
        omega
      simp [dilate,he,hp]
  · rfl

lemma low_fit {c : Assignment a d} {g : MetricJet n} {u : Pair n a d 3} {y : Data n 3}
    {r : ℝ} (he : output c n 3 u = shadow g y r) :
    Fit c (pad u.1) (pad u.2) (fun t => dilate r (g t)) 3 := by
  intro t b hb
  have hh (i : Fin n) : b i < 3 := lt_of_le_of_lt
    (Finset.single_le_sum (f := b) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)) hb
  let a' : Box n 3 := fun i => ⟨b i,hh i⟩
  exact (congrFun he (t,a')).trans (ite_eq_left_iff.mpr fun h => (h (Nat.le_of_lt_succ hb)).elim)

theorem constant_class (l : Fin n) (c : Assignment a d) (hc : Used c)
    (h : symDim n 2 ≤ a+d) :
    ∃ U : Columns n d, Function.Surjective (project U) ∧
      ∀ g : MetricJet n, (∀ t, g t 0 = baseMetric U t) → SolvedAt c g := by
  obtain ⟨z,hz,hf⟩ := flat_rich l c hc h
  refine ⟨gradient z,hz.onto,fun g hg => ?_⟩
  let y := output c n 3 (seed z a 3)
  have h0 : shadow g y 0 = y := by
    apply shadow_zero
    intro t b hb
    simp only [y,seed,output_eq,observe,hf t _ hb,hg]
  have ht : Tendsto (shadow g y) (𝓝[≠] (0 : ℝ)) (𝓝 y) := by
    have hh := (shadow_continuous g y).continuousAt (x := 0)
    have hl : Tendsto (shadow g y) (𝓝[≠] (0 : ℝ)) (𝓝 (shadow g y 0)) := hh.continuousWithinAt
    rwa [h0] at hl
  obtain ⟨r,⟨u,hu,he⟩,hr⟩ :=
    ((ht.eventually (neighborhood hz (by decide : 0 < 3))).and (show ∀ᶠ r in 𝓝[≠] (0 : ℝ), r ≠ 0 from
      self_mem_nhdsWithin)).exists
  exact unscale hr (formal_limit hu (low_fit he))

end Wave3.Pullbacks.Frame
end
