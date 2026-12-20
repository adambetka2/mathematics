module
public import wave3.null_dust.expansion
@[expose] public section
noncomputable section
namespace Wave3.Dust
open scoped ContDiff
variable {A : Coeff} {m : Mode} {a b : Field} {l : ℝ} {J : Type} [Fintype J]

def first (A : Coeff) (m : Mode) : Field := -m.source / energy A m.phase

def second (A : Coeff) (m : Mode) : Field :=
  -transport A m.phase (first A m) / energy A m.phase

def bound (A : Coeff) (m : Mode) (x : X) :=
  |lap A (first A m) x + transport A m.phase (second A m) x| + |lap A (second A m) x|

lemma smoothFirst (h : ∀ s, Smooth (A s)) (hm : Regular A m) : Smooth (first A m) :=
  hm.2.1.neg.div (smoothEnergy h hm.1) hm.2.2

lemma smoothSecond (h : ∀ s, Smooth (A s)) (hm : Regular A m) : Smooth (second A m) :=
  (smoothTransport h hm.1 (smoothFirst h hm)).neg.div (smoothEnergy h hm.1) hm.2.2

lemma continuousBound (h : ∀ s, Smooth (A s)) (hm : Regular A m) :
    Continuous (bound A m) :=
  ((smoothLap h (smoothFirst h hm)).continuous.add
    (smoothTransport h hm.1 (smoothSecond h hm)).continuous).abs.add
      (smoothLap h (smoothSecond h hm)).continuous.abs

theorem leading (hm : Regular A m) (x : X) :
    -energy A m.phase x * first A m x = m.source x := by
  simp only [first,Pi.div_apply,Pi.neg_apply]
  field_simp [hm.2.2 x]

theorem subleading (hm : Regular A m) (x : X) :
    transport A m.phase (first A m) x + energy A m.phase x * second A m x = 0 := by
  simp only [second,Pi.div_apply,Pi.neg_apply]
  field_simp [hm.2.2 x]
  ring

lemma one_bound (h : ∀ s, Smooth (A s)) (hm : Regular A m) (hl : 0 < l) (hl' : l ≤ 1) (x : X) :
    |lap A (correction m (first A m) (second A m) l) x - forcing m l x| ≤
      l^2 * bound A m x := by
  rw [expansion A hm.1 (smoothFirst h hm) (smoothSecond h hm) hl,leading hm,subleading hm,
    mul_zero,zero_mul,sub_zero,show forcing m l x = m.source x * C m l x by rfl,
    add_sub_cancel_left,abs_mul,abs_of_nonneg (sq_nonneg l)]
  refine mul_le_mul_of_nonneg_left ((abs_add_le ..).trans (add_le_add ?_ ?_)) (sq_nonneg _)
  · rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  · rw [abs_mul,abs_mul,abs_of_pos hl]
    exact (mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)).trans
      (mul_le_of_le_one_left (abs_nonneg _) hl')

theorem repair : OscillatoryRepair := by
  intro A h J _ m hm
  refine ⟨fun j => first A (m j),fun j => second A (m j),fun x => ∑ j, bound A (m j) x,
    fun j => ⟨smoothFirst h (hm j),smoothSecond h (hm j)⟩,
    continuous_finsetSum _ (fun j _ => continuousBound h (hm j)),?_⟩
  intro l hl hl' x
  let F (j : J) := correction (m j) (first A (m j)) (second A (m j)) l
  have hF (j) : Smooth (F j) :=
    smoothCorrection (hm j).1 (smoothFirst h (hm j)) (smoothSecond h (hm j)) l
  change |lap A (fun y => ∑ j, F j y) x - _| ≤ _
  rw [lap_sum hF,← Finset.sum_sub_distrib,Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun j _ => one_bound h (hm j) hl hl' x)

end Wave3.Dust
