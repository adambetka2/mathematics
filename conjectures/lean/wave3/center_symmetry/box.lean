module
public import wave3.center_symmetry.statement
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
@[expose] public section
noncomputable section
namespace Wave3.Center
open YMMassGap MeasureTheory Filter Topology Set

namespace Box

abbrev Inside (N R : ℕ) := {l : LinkZ4 // active 0 N R l}
abbrev Sample (N R : ℕ) := Inside N R → SU2

variable {N r R : ℕ}

open Classical in
def fill (U : ConfigZ4) (X : Sample N R) (l : LinkZ4) : SU2 :=
  if h : active 0 N R l then X ⟨l,h⟩ else U l

lemma fill_of (U : ConfigZ4) (X : Sample N R) (l : LinkZ4) (h : active 0 N R l) :
    fill U X l = X ⟨l,h⟩ := dite_eq_left h

lemma fill_off (U : ConfigZ4) (X : Sample N R) (l : LinkZ4) (h : ¬active 0 N R l) :
    fill U X l = U l := dite_eq_right h

lemma nested (h : r ≤ R) {l : LinkZ4} (a : active 0 N r l) : active 0 N R l := by
  refine ⟨a.1,?_,?_⟩
  · have := a.2.1
    unfold spatial at *
    exact ⟨this.1.trans_le (by omega),this.2.1.trans_le (by omega),this.2.2.trans_le (by omega)⟩
  · have := a.2.2
    unfold spatial at *
    exact ⟨this.1.trans_le (by omega),this.2.1.trans_le (by omega),this.2.2.trans_le (by omega)⟩

lemma fill_cont : Continuous (fun p : ConfigZ4 × Sample N R => fill p.1 p.2) := by
  refine continuous_pi fun l => ?_
  by_cases h : active 0 N R l
  · simp only [fill_of _ _ l h]
    exact (continuous_apply _).comp continuous_snd
  · simp only [fill_off _ _ l h]
    exact (continuous_apply _).comp continuous_fst

lemma fill_right (U : ConfigZ4) : Continuous (fill (N := N) (R := R) U) :=
  fill_cont.comp (continuous_const.prodMk continuous_id)

lemma fill_left (X : Sample N R) : Continuous (fun U => fill U X) :=
  fill_cont.comp (continuous_id.prodMk continuous_const)

lemma fill_eq {U V : ConfigZ4} (h : ∀ l, ¬active 0 N R l → U l = V l) (X : Sample N R) :
    fill U X = fill V X := by
  funext l
  by_cases ha : active 0 N R l
  · rw [fill_of _ _ _ ha,fill_of _ _ _ ha]
  · rw [fill_off _ _ _ ha,fill_off _ _ _ ha,h l ha]

variable [Fintype (Inside N R)]

def avg (N R : ℕ) [Fintype (Inside N R)] (f : Obs) (U : ConfigZ4) :=
  ∫ X, f (fill U X) ∂piHaar (Inside N R)

variable {f g : Obs}

lemma avg_cont (hf : Continuous f) : Continuous (avg N R f) := by
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact continuous_of_dominated (F := fun U (X : Sample N R) => f (fill U X))
    (fun U => (hf.comp (fill_right U)).aestronglyMeasurable)
    (fun U => Eventually.of_forall fun X => hC _ (mem_univ _))
    (integrable_const C) (Eventually.of_forall fun X => hf.comp (fill_left X))

lemma avg_pos (hf : Continuous f) (hp : ∀ U, 0 < f U) (U : ConfigZ4) : 0 < avg N R f U := by
  have hi : Integrable (fun X => f (fill U X)) (piHaar (Inside N R)) :=
    (hf.comp (fill_right U)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [avg,integral_pos_iff_support_of_nonneg (fun _ => (hp _).le) hi]
  have he : Function.support (fun X : Sample N R => f (fill U X)) = univ := by
    ext X; simp [(hp (fill U X)).ne']
  rw [he,measure_univ]
  exact zero_lt_one

lemma avg_local (h : Local 0 N f) : Local 0 N (avg N R f) := by
  intro U V he
  unfold avg
  apply integral_congr_ae
  refine Eventually.of_forall fun X => h _ _ fun l hl => ?_
  by_cases ha : active 0 N R l
  · rw [fill_of _ _ _ ha,fill_of _ _ _ ha]
  · rw [fill_off _ _ _ ha,fill_off _ _ _ ha,he l hl]

lemma avg_eq {U V : ConfigZ4} (h : ∀ l, ¬active 0 N R l → U l = V l) :
    avg N R f U = avg N R f V := by
  unfold avg
  simp only [fill_eq h]

lemma avg_factor (h : Exterior 0 N R f) (g : Obs) (U : ConfigZ4) :
    avg N R (fun x => f x * g x) U = f U * avg N R g U := by
  have he (X : Sample N R) := h (fill U X) U (fill_off U X)
  unfold avg
  simp only [he,integral_const_mul]

end Box
end Wave3.Center
