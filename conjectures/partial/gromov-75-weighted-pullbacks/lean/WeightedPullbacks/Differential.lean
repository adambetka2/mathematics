module

public import WeightedPullbacks.SquareMap

@[expose] public section
noncomputable section
set_option autoImplicit false

open Finset Filter Topology

namespace Wave3.Pullbacks.Frame

open Gromov Gromov.Jets Gromov.Jets.RealChart HigherOrderPDE HigherOrderPDE.Waring Module LinearMap
open scoped ContDiff
variable {n a d k : ℕ}
open Wave3.JetDimension (Input pad cutJet agrees product_agrees)

def oneJet : Scalar n ℝ := fun b => if b = 0 then 1 else 0

lemma mul_oneJet (x : Scalar n ℝ) (b : MI n) : times oneJet x b = x b := by
  induction b using mi_induction generalizing x with
  | base => simp [oneJet]
  | step b i ih =>
    rw [times_next, ih (delta i x), times_symm, times_local,zero_add]
    · rfl
    intro e _
    have hne : e + unitMI i ≠ 0 := by
      intro he
      have hh := congrFun he i
      simp [unitMI] at hh
    simp [delta,oneJet,hne]

lemma derivative_times (f g : ℝ → Scalar n ℝ) (F G : Scalar n ℝ)
    (hf : ∀ b, HasDerivAt (fun x => f x b) (F b) 0)
    (hg : ∀ b, HasDerivAt (fun x => g x b) (G b) 0) (b : MI n) :
    HasDerivAt (fun x => times (f x) (g x) b)
      (times F (g 0) b + times (f 0) G b) 0 := by
  induction b using mi_induction generalizing f g F G with
  | base => simp only [times_zero]; exact (hf 0).mul (hg 0)
  | step b i ih =>
    simp only [times_next]
    have h₁ := ih (fun x => delta i (f x)) g (delta i F) G (fun b => hf _) hg
    have h₂ := ih f (fun x => delta i (g x)) F (delta i G) hf (fun b => hg _)
    convert h₁.add h₂ using 1
    ring

def ray (x v : Maps n d) (s : ℝ) : Maps n d := x + s • v

lemma ray_zero (x v : Maps n d) : ray x v 0 = x := by ext; simp [ray]

lemma ray_deriv (x v : Maps n d) (r : Fin d) (b : MI n) :
    HasDerivAt (fun t => ray x v t r b) (v r b) 0 := by
  change HasDerivAt (fun t : ℝ => x r b + t * v r b) _ _
  simpa only [one_mul] using (((hasDerivAt_id' (0 : ℝ)).mul_const (v r b)).const_add (x r b))

def initial (n a : ℕ) : Maps n a := fun _ => oneJet

lemma weight_deriv (w : Maps n a) (i : Fin a) (b : MI n) :
    HasDerivAt (fun t => squaredJet (ray (initial n a) ((2 : ℝ)⁻¹ • w) t) i b)
      (w i b) 0 := by
  let v : Maps n a := (2 : ℝ)⁻¹ • w
  let f (t : ℝ) := ray (initial n a) v t i
  have h := derivative_times f f (v i) (v i) (ray_deriv _ _ i) (ray_deriv _ _ i) b
  have hf : f 0 = oneJet := congrFun (ray_zero _ _) i
  rw [hf,times_symm (v i),mul_oneJet] at h
  have he : v i b + v i b = w i b := by
    change (2 : ℝ)⁻¹ * w i b + (2 : ℝ)⁻¹ * w i b = _
    ring
  rw [he] at h
  exact h

lemma gram_deriv (z v : Maps n d) (r : Fin d) (t : SymSlotP n 2) (b : MI n) :
    HasDerivAt (fun s => gram (ray z v s) r t b) (shift z v r t b) 0 := by
  have h := derivative_times (fun s => delta (repT t 0) (ray z v s r))
    (fun s => delta (repT t 1) (ray z v s r)) (delta (repT t 0) (v r))
    (delta (repT t 1) (v r)) (fun b => ray_deriv _ _ r _) (fun b => ray_deriv _ _ r _) b
  rw [ray_zero] at h
  exact h

lemma vary_deriv (c : Assignment a d) (z : Maps n d) (w : Maps n a) (v : Maps n d)
    (t : SymSlotP n 2) (b : MI n) :
    HasDerivAt (fun s => rows c (squaredJet (ray (initial n a) ((2 : ℝ)⁻¹ • w) s))
      (ray z v s) t b) (vary c z w v t b) 0 := by
  unfold rows vary
  apply HasDerivAt.fun_sum
  intro r _
  cases he : c r with
  | none =>
    have hz : times (gram z r t) (edit w none) b = 0 := times_local _ _ b (fun _ _ => rfl)
    rw [hz,zero_add]
    exact gram_deriv z v r t b
  | some i =>
    have h := derivative_times
      (fun s => squaredJet (ray (initial n a) ((2 : ℝ)⁻¹ • w) s) i)
      (fun s => gram (ray z v s) r t) (w i) (shift z v r t) (weight_deriv w i)
      (gram_deriv z v r t) b
    have hi : squaredJet (initial n a) i = oneJet := funext (mul_oneJet _)
    rw [ray_zero,ray_zero,hi,mul_oneJet,times_symm (w i)] at h
    exact h

end Wave3.Pullbacks.Frame
end
