import wave3.casimir_scaling.proof
open Wave3.Casimir YMMassGap.Strings MeasureTheory Filter Topology Real

example (F : ConfiningSUNFamily)
    (hi : ∀ N h, Integrable (fun s => exp (-s)) (F.ρScalar N h)) :
    ScalarGlueballCasimirConjecture F ↔
      ∃ c : ℝ, ∀ N h, Tendsto (fun t =>
        (log (∫ s, exp (-t*s) ∂F.ρScalar N h))^2 / (-log |F.W N h t t|) *
        casimirRatio (suNCasimir N h)) atTop (𝓝 c) :=
  criterion F hi

#print axioms Wave3.Casimir.criterion
#print axioms Wave3.Casimir.measured_limit
