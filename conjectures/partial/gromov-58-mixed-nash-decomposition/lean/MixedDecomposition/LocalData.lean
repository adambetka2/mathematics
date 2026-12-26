module

public import MixedDecomposition.Formal
public import MixedDecomposition.Minor
public import Gromov.Ordinary

@[expose] public section
noncomputable section
set_option autoImplicit false

open Finset Filter Topology

namespace Wave3.Mixed.Adjoint

open Gromov Gromov.Jets Gromov.Jets.RealChart HigherOrderPDE HigherOrderPDE.Waring Wave3.Pullbacks Module LinearMap
open scoped ContDiff
variable {n a b d k : ℕ}

open Gromov.Universal MvPolynomial

abbrev Whole (n : ℕ) := (Set.univ : Set (Space n))

def basePoint (n : ℕ) : Whole n := ⟨0,Set.mem_univ _⟩

lemma realize_at_origin (D : RingX n d) (Z : Jet n (Fin d) ℝ) :
    ∃ X : Fin d → Whole n → ℝ, (∀ i, Smooth (basePoint n) (X i)) ∧
      (∀ i, X i (basePoint n) = Z i 0) ∧ evaluate (basePoint n) X (basePoint n) D = atJet Z D := by
  let k := D.vars.sup (fun u => deg u.2) + 1
  let p := basePoint n
  choose X hX he using fun r => exists_smooth_taylor_jet isOpen_univ p p k
    (fun α => Z r (coord α))
  refine ⟨X,hX,fun r => ?_,?_⟩
  · rw [← lift_zero (hX r) isOpen_univ p]
    exact he r (fun _ => ⟨0,Nat.succ_pos _⟩)
  · rw [evaluate,aeval_eq_eval,atJet]
    apply eval₂Hom_congr' rfl _ rfl
    intro t ht _
    have hb : deg t.2 < k := Nat.lt_succ_of_le (Finset.le_sup (f := fun u => deg u.2) ht)
    have hc (i : Fin n) : t.2 i < k := lt_of_le_of_lt (Finset.single_le_sum
      (f := t.2) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) hb
    exact he t.1 (fun i => ⟨t.2 i,hc i⟩)

def into {O : Set (Space n)} (x : O) : Whole n := ⟨x.val,Set.mem_univ _⟩

lemma smooth_whole {f : Whole n → ℝ} (hf : Smooth (basePoint n) f) (y : Space n) :
    ContDiffAt ℝ ∞ (fun z => f ⟨z,Set.mem_univ _⟩) y := by
  simpa [retract,Whole] using hf ⟨y,Set.mem_univ _⟩

lemma restrict_smooth {O : Set (Space n)} (hO : IsOpen O) (p : O)
    {f : Whole n → ℝ} (hf : Smooth (basePoint n) f) : Smooth p (fun x => f (into x)) := by
  intro x
  apply (smooth_whole hf x.val).congr_of_eventuallyEq
  filter_upwards [hO.eventually_mem x.property] with y hy
  simp [into,retract,hy]

lemma restrict_iter {O : Set (Space n)} (hO : IsOpen O) (p : O) (f : Whole n → ℝ)
    (L : List (Fin n)) (x : O) :
    iterD p L (fun y => f (into y)) x = iterD (basePoint n) L f (into x) := by
  induction L generalizing x with
  | nil => rfl
  | cons i L ih =>
    have he : (fun y => iterD p L (fun z => f (into z)) (retract p y)) =ᶠ[𝓝 x.val]
        (fun y => iterD (basePoint n) L f (retract (basePoint n) y)) := by
      filter_upwards [hO.eventually_mem x.property] with y hy
      rw [ih]
      simp [into,retract,hy,Whole]
    rw [iterD,iterD,partialD,partialD,he.fderiv_eq]
    rfl

lemma restrict_eval {O : Set (Space n)} (hO : IsOpen O) (p : O)
    (X : Fin d → Whole n → ℝ) (x : O) (D : RingX n d) :
    evaluate p (fun r y => X r (into y)) x D = evaluate (basePoint n) X (into x) D := by
  unfold evaluate
  congr 2
  funext t
  exact restrict_iter hO p (X t.1) _ x

theorem local_data (D : RingX n (a+b)) {Z : Jet n (Fin (a+b)) ℝ}
    (hZ : Positive a b Z) (hD : atJet Z D ≠ 0) :
    ∃ (O : Set (Space n)) (_ : IsOpen O) (p : O) (X : Fin (a+b) → O → ℝ),
      (∀ i, Smooth p (X i)) ∧ (∀ i : Fin a, ∀ x, 0 < X (Fin.castAdd b i) x) ∧
      ∀ x, evaluate p X x D ≠ 0 := by
  obtain ⟨X,hX,hv,he⟩ := realize_at_origin D Z
  let O := {y : Space n | evaluate (basePoint n) X ⟨y,Set.mem_univ _⟩ D ≠ 0 ∧
    ∀ i : Fin a, 0 < X (Fin.castAdd b i) ⟨y,Set.mem_univ _⟩}
  have hO : IsOpen O := by
    have hc : Continuous (fun y : Space n =>
        evaluate (basePoint n) X ⟨y,Set.mem_univ _⟩ D) := by
      simp_rw [← model_eval isOpen_univ X hX]
      exact continuous_iff_continuousAt.mpr fun y =>
        (smooth_whole ((model isOpen_univ X hX).ev D).property y).continuousAt
    have hp (i : Fin a) : Continuous (fun y : Space n =>
        X (Fin.castAdd b i) ⟨y,Set.mem_univ _⟩) :=
      continuous_iff_continuousAt.mpr fun y => (smooth_whole (hX _) y).continuousAt
    unfold O
    simp only [Set.ofPred_and,Set.ofPred_forall]
    exact (isOpen_ne_fun hc continuous_const).inter
      (isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (hp i))
  have h0 : 0 ∈ O :=
    ⟨he.trans_ne hD,fun i => (hv (Fin.castAdd b i)).symm ▸ hZ i⟩
  let p : O := ⟨0,h0⟩
  exact ⟨O,hO,p,fun r y => X r (into y),fun i => restrict_smooth hO p (hX i),
    fun i x => x.property.2 i,fun x => (restrict_eval hO p X x D).trans_ne x.property.1⟩

end Wave3.Mixed.Adjoint
end
