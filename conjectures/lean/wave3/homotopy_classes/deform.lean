module
public import wave3.homotopy_classes.statement
public import Mathlib.Topology.Instances.Matrix
@[expose] public section
noncomputable section
namespace Wave3.Classes
open Wave3.FreeTori Matrix
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {A B C E : Space I → Mat J}

omit [Fintype I] in
lemma Deforms.mul (h : Deforms A B) (k : Deforms C E) :
    Deforms (fun x => A x * C x) (fun x => B x * E x) := by
  obtain ⟨f,hf,df,pf,rfl,rfl⟩ := h
  obtain ⟨g,hg,dg,pg,rfl,rfl⟩ := k
  exact ⟨fun t x => f t x * g t x,hf.mul hg,
    fun t x => by rw [det_mul]; exact mul_ne_zero (df t x) (dg t x),
    fun t i x => by simp only [pf,pg],rfl,rfl⟩

omit [Fintype I] in
lemma Deforms.symm (h : Deforms A B) : Deforms B A := by
  obtain ⟨f,hf,df,pf,rfl,rfl⟩ := h
  exact ⟨fun t => f (unitInterval.symm t),
    hf.comp (show Continuous (fun p : Time × Space I => (unitInterval.symm p.1,p.2)) by fun_prop),
    fun _ => df _,fun _ => pf _,by simp,by simp⟩

omit [Fintype I] in
lemma Deforms.end_det (h : Deforms A B) (x : Space I) : (B x).det ≠ 0 := by
  obtain ⟨_,_,hd,_,_,rfl⟩ := h
  exact hd 1 x

omit [Fintype I] in
lemma Deforms.trans (h : Deforms A B) (k : Deforms B C) : Deforms A C := by
  obtain ⟨f,hf,df,pf,h₀,h₁⟩ := h
  obtain ⟨g,hg,dg,pg,k₀,k₁⟩ := k
  let clip : ℝ → Time := Set.projIcc 0 1 zero_le_one
  have hc : Continuous clip := continuous_projIcc
  refine ⟨fun t x => if t.val ≤ 1/2 then f (clip (2*t.val)) x else g (clip (2*t.val-1)) x,
    ?_,?_,?_,?_,?_⟩
  · unfold Function.uncurry
    apply continuous_if_le (by fun_prop) continuous_const
    · exact (hf.comp (show Continuous (fun p : Time × Space I =>
        (clip (2*p.1.val),p.2)) by fun_prop)).continuousOn
    · exact (hg.comp (show Continuous (fun p : Time × Space I =>
        (clip (2*p.1.val-1),p.2)) by fun_prop)).continuousOn
    · intro p hp
      rw [hp,show clip (2*(1/2)) = 1 by ext; norm_num [clip,Set.projIcc],
        show clip (2*(1/2)-1) = 0 by ext; norm_num [clip,Set.projIcc],h₁,k₀]
  · intro t x
    dsimp only
    split <;> first | exact df _ _ | exact dg _ _
  · intro t i x
    dsimp only
    split <;> first | exact pf _ _ _ | exact pg _ _ _
  · funext x; norm_num [clip,h₀]
  · funext x; norm_num [clip,k₁]

lemma Formal.refl (h : Formal A) : Deforms A A := by
  refine ⟨fun _ => A,?_,fun _ => h.2,?_,rfl,rfl⟩
  · apply continuous_matrix
    exact fun i j => (h.1 i j).smooth.continuous.comp continuous_snd
  · intro t i x
    ext a b
    exact (h.1 a b).period i x
end Wave3.Classes
