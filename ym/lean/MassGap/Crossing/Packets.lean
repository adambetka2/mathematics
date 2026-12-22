module

public import MassGap.Crossing.Peak

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Real Filter Topology MeasureTheory
open scoped RealInnerProductSpace
namespace YMMassGap.Crossing

variable {X E : Type*} [TopologicalSpace X] [CompactSpace X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def rotC (a b : E) (r t : ℝ) := cos t • a - (r*sin t) • b
def rotS (a b : E) (r t : ℝ) := sin t • a + (r*cos t) • b

theorem rotation (a b : E) (r t : ℝ) :
    ‖rotC a b r t‖^2 + ‖rotS a b r t‖^2 = ‖a‖^2 + r^2*‖b‖^2 := by
  simp only [rotC,rotS,norm_sub_sq_real,norm_add_sq_real,real_inner_smul_left,
    real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  linarith only [congrArg (fun z : ℝ => z*(‖a‖^2+r^2*‖b‖^2)) (sin_sq_add_cos_sq t)]

def margin (R : E →L[ℝ] E) (ε : ℝ) (a : E) (v : ℝ) :=
  ε^2*‖a‖^2-‖R a‖^2-v^2

theorem pair (R : E →L[ℝ] E) (a b : E) (ε η k t : ℝ) :
    margin R ε (rotC a b (k*η) t) (η*cos t) +
    margin R ε (rotS a b (k*η) t) (η*sin t) =
    margin R ε a η + k^2*(η^2*margin R ε b 0) := by
  have hc : R (rotC a b (k*η) t) = rotC (R a) (R b) (k*η) t := by simp [rotC]
  have hs : R (rotS a b (k*η) t) = rotS (R a) (R b) (k*η) t := by simp [rotS]
  unfold margin
  rw [hc,hs]
  linarith only [rotation (R a) (R b) (k*η) t,
    congrArg (fun z : ℝ => ε^2*z) (rotation a b (k*η) t),
    congrArg (fun z : ℝ => η^2*z) (sin_sq_add_cos_sq t)]

variable [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X)
  [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
  {l η : X → ℝ} {a d : X → E} {T R : X → E →L[ℝ] E} {ε s : ℝ}

omit [MeasurableSpace X] [OpensMeasurableSpace X] in
theorem room (J : Jet l d T) (y : X) {w : ℝ} (osc : ∀ x, |l x-l y| ≤ w)
    (budget : |s| * w < ‖d y‖^2) (he : 0 < ε) :
    ∃ x, 0 < margin (T x - s • ContinuousLinearMap.id ℝ E) ε (d x) 0 := by
  obtain ⟨x,hx,ht,_⟩ := peak J y osc budget
  refine ⟨x,?_⟩
  simpa [margin,ht] using mul_pos (pow_pos he 2) hx

theorem mass (hr : Continuous R) (hd : Continuous d) (hη : Continuous η)
    (h : ∀ x, η x ≠ 0 → 0 < margin (R x) ε (d x) 0)
    (h₀ : ∃ x, η x ≠ 0) :
    0 < ∫ x, η x^2 * margin (R x) ε (d x) 0 ∂μ := by
  have hc : Continuous (fun x => η x^2 * margin (R x) ε (d x) 0) := by
    unfold margin
    fun_prop
  obtain ⟨x,hx⟩ := h₀
  apply integral_pos_of_integrable_nonneg_ne_zero (x:=x) hc
    (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  · intro y
    by_cases hy : η y = 0
    · simp [hy]
    · exact (mul_pos (sq_pos_of_ne_zero hy) (h y hy)).le
  · exact (mul_pos (sq_pos_of_ne_zero hx) (h x hx)).ne'

theorem packet (hr : Continuous R) (hl : Continuous l) (hd : Continuous d)
    (ha : Continuous a) (hη : Continuous η)
    (h : ∀ x, η x ≠ 0 → 0 < margin (R x) ε (d x) 0)
    (h₀ : ∃ x, η x ≠ 0) :
    ∃ k : ℝ, 0 < k ∧
      ((0 < ∫ x, margin (R x) ε (rotC (a x) (d x) (k*η x) (k*l x)) (η x*cos (k*l x)) ∂μ) ∨
       (0 < ∫ x, margin (R x) ε (rotS (a x) (d x) (k*η x) (k*l x)) (η x*sin (k*l x)) ∂μ)) := by
  let A := ∫ x, margin (R x) ε (a x) (η x) ∂μ
  let C := ∫ x, η x^2 * margin (R x) ε (d x) 0 ∂μ
  have hc : 0 < C := mass μ hr hd hη h h₀
  let k := 1+|A|/C
  have hk : 1 ≤ k := le_add_of_nonneg_right (by positivity)
  have hh : 0 < A+k^2*C := by
    have hu : k*C = C+|A| := by unfold k; field_simp
    linarith only [hu,hc,neg_le_abs A,mul_le_mul_of_nonneg_right
      (show k ≤ k^2 by nlinarith) hc.le]
  let f (x : X) := margin (R x) ε (rotC (a x) (d x) (k*η x) (k*l x)) (η x*cos (k*l x))
  let g (x : X) := margin (R x) ε (rotS (a x) (d x) (k*η x) (k*l x)) (η x*sin (k*l x))
  have hf : Continuous f := by unfold f margin rotC; fun_prop
  have hg : Continuous g := by unfold g margin rotS; fun_prop
  have h₁ : Continuous (fun x => margin (R x) ε (a x) (η x)) := by unfold margin; fun_prop
  have h₂ : Continuous (fun x => η x^2*margin (R x) ε (d x) 0) := by unfold margin; fun_prop
  have he : (∫ x, f x ∂μ) + (∫ x, g x ∂μ) = A+k^2*C := by
    rw [← integral_add (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    simp only [f,g,pair]
    rw [integral_add (h₁.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      ((h₂.integrable_of_hasCompactSupport (μ:=μ) (HasCompactSupport.of_compactSpace _)).const_mul _),
      integral_const_mul]
  refine ⟨k,by linarith only [hk],?_⟩
  change 0 < (∫ x, f x ∂μ) ∨ 0 < (∫ x, g x ∂μ)
  by_cases hp : 0 < ∫ x, f x ∂μ
  · exact Or.inl hp
  · exact Or.inr (by linarith only [hh,he,hp])

end YMMassGap.Crossing
