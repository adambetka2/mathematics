import wave3.partial_freeness.proof
open Wave3.Partial
example {E V W I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : E → V} {F : V → W} {x : E} (X : I → E → E)
    (hf : ContDiffAt ℝ 2 f x) (hF : ContDiffAt ℝ 2 F (f x))
    (hX : ∀ i, DifferentiableAt ℝ (X i) x)
    (hi : LinearIndependent ℝ (fun i => fderiv ℝ f x (X i x)))
    (rows : ∀ (J : Type) (b : Module.Basis J ℝ V), HFree F (fun i _ => b i) (f x)) :
    LinearIndependent ℝ (Sum.elim (fun i => D (F ∘ f) (X i) x) (second (F ∘ f) X x)) :=
  composition_rows X hf hF hX hi rows
#print axioms composition_rows
