module
public import wave3.center_symmetry.weighted
@[expose] public section
noncomputable section
namespace Wave3.Center
open YMMassGap MeasureTheory Filter Topology Set

namespace Box

variable {N r R : ℕ} [Fintype (Inside N R)] [Fintype (Inside N r)] {f w v : Obs}

lemma eval_tower (h : r ≤ R) (hw : Continuous w) (hp : ∀ U, 0 < w U)
    (hv : Continuous v) (hf : Continuous f) (g : Obs)
    (hg : Exterior 0 N r g) (he : ∀ x, v x = g x * w x) (U : ConfigZ4) :
    eval N R v (eval N r w f) U = eval N R v f U := by
  let G := eval N r w f
  have ha (V : ConfigZ4) : avg N r (fun x => G x * v x) V =
      avg N r (fun x => f x * v x) V := by
    have hg' : Exterior 0 N r G := eval_out
    have hh : (fun x => f x * v x) = fun x => g x * (f x * w x) := by
      funext x; rw [he]; ring
    have he' : v = fun x => g x * w x := funext he
    rw [avg_factor hg',hh,avg_factor hg,he',avg_factor hg]
    unfold G eval
    have hh' := (avg_pos (N := N) (R := r) hw hp V).ne'
    field_simp
  have hc : Continuous G := eval_cont hw hp hf
  change avg N R (fun x => G x * v x) U / avg N R v U =
    avg N R (fun x => f x * v x) U / avg N R v U
  rw [← avg_tower (N := N) (f := fun x => G x * v x) h (hc.mul hv) U,← avg_tower (N := N) (f := fun x => f x * v x) h (hf.mul hv) U,
    funext ha]

abbrev weight (w : Obs) : Obs := fun x => Real.exp (w x)

lemma weight_pos (w : Obs) (x : ConfigZ4) : 0 < weight w x := Real.exp_pos _

lemma weight_local (h : Local 0 N w) : Local 0 N (weight w) :=
  fun U V he => congrArg Real.exp (h U V he)

lemma weighted_tower (h : r ≤ R) (hw : Continuous w) (hv : Continuous v)
    (he : Exterior 0 N r (fun x => v x - w x)) (hf : Continuous f) (U : ConfigZ4) :
    eval N R (weight v) (eval N r (weight w) f) U = eval N R (weight v) f U := by
  apply eval_tower h hw.rexp (weight_pos w) hv.rexp hf (weight (fun x => v x - w x))
  · exact fun A B hh => congrArg Real.exp (he A B hh)
  · intro x
    unfold weight
    rw [← Real.exp_add,sub_add_cancel]

/-- A Feller resampling specification for continuous
finite-slab energies whose increments only depend on exterior links. -/
def gibbsSpec (N : ℕ) [∀ R, Fintype (Inside N R)] (w : ℕ → Obs)
    (hc : ∀ R, Continuous (w R)) (hl : ∀ R, Local 0 N (w R))
    (he : ∀ r R, r ≤ R → Exterior 0 N r (fun x => w R x - w r x)) : Spec N where
  K R := resample N R (weight (w R)) (hc R).rexp (weight_pos _)
  cont R := resample_cont _ _
  fixed R U f hf h := by
    rw [mean_eq _ _ hf,eval_fixed _ _ h]
    · exact (hc R).rexp
    · exact weight_pos _
  tower r R h U f hf := by
    simp_rw [mean_eq _ _ hf]
    rw [mean_eq _ _ (eval_cont (hc r).rexp (weight_pos _) hf)]
    exact weighted_tower h (hc r) (hc R) (he r R h) hf U
  localize R f hf h := by
    simp_rw [mean_eq _ _ hf]
    exact eval_local (weight_local (hl R)) h

end Box
end Wave3.Center
