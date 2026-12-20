module
public import wave3.homotopy_classes.spin
public import wave3.homotopy_classes.angles
@[expose] public section
noncomputable section
namespace Wave3.Classes
open Wave3.FreeTori Real Matrix
variable {I J : Type} [DecidableEq I] [Fintype J] [DecidableEq J]


namespace Spin

def path (j k l : J) (t θ : ℝ) :=
  block j k l (q ((1-t)*cos θ + t) ((1-t)*sin θ) (t*(1-t)))

omit [Fintype J] in
lemma cont (j k l : J) : Continuous (Function.uncurry (path j k l)) := by
  refine continuous_pi fun r => continuous_pi fun u => ?_
  by_cases h : r = j
  · simp [Function.uncurry,path,block,q,h]; fun_prop
  by_cases g : r = k
  · subst r; simp [Function.uncurry,path,block,q,h]; fun_prop
  by_cases f : r = l
  · subst r; simp [Function.uncurry,path,block,q,h,g]; fun_prop
  simp [Function.uncurry,path,block,h,g,f]; exact continuous_const

omit [Fintype J] in
lemma start (j k l : J) (θ : ℝ) : path j k l 0 θ = rot j k (2*θ) := by
  have he : cos (2*θ) = cos θ ^ 2 - sin θ ^ 2 := by
    rw [cos_two_mul]
    linarith [sin_sq_add_cos_sq θ]
  ext r u
  by_cases h : r = j
  · simp [path,block,q,rot,givens,h,he,sin_two_mul]; ring
  by_cases g : r = k
  · subst r; simp [path,block,q,rot,givens,h,he,sin_two_mul]; ring_nf; simp
  by_cases f : r = l
  · subst r; simp [path,block,q,rot,givens,h,g,cos_sq_add_sin_sq]
  simp [path,block,rot,givens,h,g,f]

omit [Fintype J] in
lemma stop (j k l : J) (θ : ℝ) : path j k l 1 θ = 1 := by
  ext r u
  by_cases h : r = j
  · subst r; simp [path,block,q]
  by_cases g : r = k
  · subst r; simp [path,block,q,h]
  by_cases f : r = l
  · subst r; simp [path,block,q,h,g]
  simp [path,block,h,g,f]

lemma q_ne (t θ : ℝ) : (q ((1-t)*cos θ+t) ((1-t)*sin θ) (t*(1-t))).det ≠ 0 := by
  rw [det_q]
  by_cases h : t = 0
  · simp [h,cos_sq_add_sin_sq]
  by_cases h' : t = 1
  · simp [h']
  have h₀ : t*(1-t) ≠ 0 := mul_ne_zero h (sub_ne_zero.mpr (Ne.symm h'))
  positivity

end Spin

open Spin

set_option maxHeartbeats 600000 in
theorem rot_even {j k : J} (hcard : 3 ≤ Fintype.card J) (hne : j ≠ k)
    {a : Space I → ℝ} (ha : Continuous a)
    (hp : ∀ i x, ∃ n : ℤ, a (x+(2*π) • e i) = a x + n*(2*π)) :
    Deforms (fun x => rot j k (2*a x)) (fun _ => 1) := by
  obtain ⟨l,hlj,hlk⟩ := third hcard j k
  refine ⟨fun t x => path j k l t (a x),?_,fun t x => det_block hne hlj hlk (q_ne t (a x)),?_,
    funext fun x => start j k l (a x),funext fun x => stop j k l (a x)⟩
  · have hh : Continuous (fun p : Time × Space I => ((p.1:ℝ),a p.2)) := by fun_prop
    exact Continuous.comp (g := Function.uncurry (path j k l)) (f := fun p : Time × Space I => ((p.1:ℝ),a p.2)) (cont j k l) hh
  · intro t i x
    obtain ⟨n,hn⟩ := hp i x
    simp only [hn,path,cos_add_int_mul_two_pi,sin_add_int_mul_two_pi]

theorem givens_even {j k : J} (hcard : 3 ≤ Fintype.card J) (hne : j ≠ k)
    {a : Space I → ℝ} (ha : Continuous a)
    (hp : ∀ i x, ∃ n : ℤ, a (x+(2*π) • e i) = a x + n*(2*π))
    {c s : ℝ → ℝ} (hc : Continuous c) (hs : Continuous s)
    (hpc : Function.Periodic c (2*π)) (hps : Function.Periodic s (2*π))
    (hu : ∀ t, c t ^ 2 + s t ^ 2 = 1) :
    Deforms (fun x => givens j k (c (2*a x)) (s (2*a x))) (fun _ => 1) := by
  obtain ⟨b,hb,hc',hs',ht⟩ := angles hc hs hpc hps hu
  let d (x : Space I) := b (2*a x)/2
  have hd : Continuous d := by unfold d; fun_prop
  have hd' (i : I) (x : Space I) : ∃ n : ℤ, d (x+(2*π) • e i) = d x + n*(2*π) := by
    obtain ⟨n,hn⟩ := hp i x
    obtain ⟨m,hm⟩ := ht n
    refine ⟨m,?_⟩
    unfold d
    rw [hn,show 2*(a x + n*(2*π)) = 2*a x + n*(2*π) + n*(2*π) by ring,hm,hm]
    ring
  have he : (fun x => givens j k (c (2*a x)) (s (2*a x))) = fun x => rot j k (2*d x) := by
    funext x
    rw [rot,show 2*d x = b (2*a x) by unfold d; ring,hc',hs']
  rw [he]
  exact rot_even hcard hne hd hd'
end Wave3.Classes
