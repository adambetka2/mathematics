module

public import MassGap.Response.Dynamics
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Real Filter
namespace YMMassGap.Response

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

structure Profile (l g q : X → ℝ) : Prop where
  smooth_l : Continuous l
  smooth_g : Continuous g
  smooth_q : Continuous q
  live : ∃ x, 0 < g x
  tangent : ∀ x, ∃ c : ℝ → X, c 0 = x ∧
    HasDerivAt (fun t => l (c t)) (g x) 0 ∧ HasDerivAt (fun t => g (c t)) (2*q x) 0

variable {l g q : X → ℝ}

theorem tilt_maximum (P : Profile l g q) (s : ℝ) :
    ∃ x, 0 < g x ∧ 2*q x = s*(g x)^2 := by
  let W (x : X) := g x * exp (-s*l x)
  obtain ⟨y,hy⟩ := P.live
  obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMaxOn (show (univ : Set X).Nonempty from
    ⟨y,mem_univ _⟩) (f:=W) (P.smooth_g.mul
      (Real.continuous_exp.comp (continuous_const.mul P.smooth_l))).continuousOn
  have hp : 0 < W x := lt_of_lt_of_le (mul_pos hy (exp_pos _)) (hx (mem_univ y))
  have hg := pos_of_mul_pos_left hp (exp_pos _).le
  obtain ⟨c,hc,hl,hd⟩ := P.tangent x
  have hm : IsLocalMax (fun t => W (c t)) 0 := by
    refine Eventually.of_forall fun t => ?_
    change W (c t) ≤ W (c 0)
    rw [hc]
    exact hx (mem_univ _)
  have he := hm.hasDerivAt_eq_zero (hd.mul (hl.const_mul (-s)).exp)
  rw [hc] at he
  refine ⟨x,hg,?_⟩
  apply mul_right_cancel₀ (exp_pos (-s*l x)).ne'
  linarith only [he]

theorem opposite_signs (P : Profile l g q) :
    (∃ x, q x < 0) ∧ (∃ x, 0 < q x) := by
  obtain ⟨x,hx,he⟩ := tilt_maximum P (-1)
  obtain ⟨y,hy,hf⟩ := tilt_maximum P 1
  exact ⟨⟨x,by nlinarith⟩,⟨y,by nlinarith⟩⟩

def cosine (a b q η k l : ℝ) :=
  a*cos (k*l)^2-2*b*cos (k*l)*(k*η*sin (k*l))+q*(k*η*sin (k*l))^2

def sine (a b q η k l : ℝ) :=
  a*sin (k*l)^2+2*b*sin (k*l)*(k*η*cos (k*l))+q*(k*η*cos (k*l))^2

theorem phase_pair (a b q η k l : ℝ) :
    cosine a b q η k l + sine a b q η k l = a + k^2*(q*η^2) := by
  unfold cosine sine
  linarith only [congrArg (fun z : ℝ => (a+k^2*(q*η^2))*z) (sin_sq_add_cos_sq (k*l))]

variable [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X)
  [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]

def cutoff (w : ℝ) := (max 0 w)^4

theorem phase_signal {w : X → ℝ} (hc : Continuous w) (hp : ∃ x, 0 < w x) :
    0 < ∫ x, w x * cutoff (w x)^2 ∂μ := by
  obtain ⟨y,hy⟩ := hp
  have ht : Continuous (fun x => w x * cutoff (w x)^2) :=
    hc.mul (((continuous_const.max hc).pow 4).pow 2)
  apply integral_pos_of_integrable_nonneg_ne_zero (x:=y) ht
    (ht.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  · intro x
    change 0 ≤ w x * cutoff (w x)^2
    rcases le_total (w x) 0 with h|h
    · simp [cutoff,max_eq_left h]
    · exact mul_nonneg h (sq_nonneg _)
  · simp only [cutoff,max_eq_right hy.le]
    positivity

theorem signed_reading (P : Profile l g q) (s : ℝ) (hs : s ≠ 0)
    (a b : X → ℝ) (ha : Continuous a) (hb : Continuous b) :
    (∃ k : ℝ, 0 < k ∧
      (0 < ∫ x, cosine (a x) (b x) (s*q x) (cutoff (s*q x)) k (l x) ∂μ)) ∨
    ∃ k : ℝ, 0 < k ∧
      (0 < ∫ x, sine (a x) (b x) (s*q x) (cutoff (s*q x)) k (l x) ∂μ) := by
  let w (x : X) := s*q x
  let A := ∫ x, a x ∂μ
  let C := ∫ x, w x * cutoff (w x)^2 ∂μ
  have hw : Continuous w := continuous_const.mul P.smooth_q
  have hc : 0 < C := by
    obtain ⟨x,hx,he⟩ := tilt_maximum P s
    apply phase_signal μ hw
    refine ⟨x,?_⟩
    unfold w
    linarith only [congrArg (fun z => s*z) he,mul_pos (sq_pos_of_ne_zero hs) (pow_pos hx 2)]
  let k := 1+|A|/C
  have hk : 1 ≤ k := le_add_of_nonneg_right (by positivity)
  have hh : 0 < A+k^2*C := by
    have hu : k*C = C+|A| := by unfold k; field_simp
    linarith only [hu,hc,neg_le_abs A,mul_le_mul_of_nonneg_right
      (show k ≤ k^2 by nlinarith) hc.le]
  let f (x : X) := cosine (a x) (b x) (w x) (cutoff (w x)) k (l x)
  let r (x : X) := sine (a x) (b x) (w x) (cutoff (w x)) k (l x)
  have ht := P.smooth_l
  have hf : Continuous f := by unfold f cosine cutoff; fun_prop
  have hr : Continuous r := by unfold r sine cutoff; fun_prop
  have hw' : Continuous (fun x => w x*cutoff (w x)^2) :=
    hw.mul (((continuous_const.max hw).pow 4).pow 2)
  have he : (∫ x, f x ∂μ) + (∫ x, r x ∂μ) = A+k^2*C := by
    rw [← integral_add (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (hr.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    simp only [f,r,phase_pair]
    rw [integral_add (ha.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      ((hw'.integrable_of_hasCompactSupport (μ:=μ) (HasCompactSupport.of_compactSpace _)).const_mul _),
      integral_const_mul]
  have hk' : 0 < k := by linarith
  by_cases h : 0 < ∫ x, f x ∂μ
  · exact Or.inl ⟨k,hk',h⟩
  · have h' : 0 < ∫ x, r x ∂μ := by linarith only [hh,he,h]
    exact Or.inr ⟨k,hk',h'⟩

end YMMassGap.Response
