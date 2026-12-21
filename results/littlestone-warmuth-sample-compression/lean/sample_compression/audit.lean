import sample_compression.proof

open ProofAtlas.SampleCompression

example {α X : Type*} (eval : α → X → Bool) (cStar : α)
    {β δ : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hδ0 : 0 < δ) (hprod : (1 - β) * δ < 1)
    {P : Finset α} (hc : cStar ∈ P) (xs : List X)
    (hseq : GreedyErrorSequence eval cStar β δ P xs) :
    (xs.length : ℝ) ≤ Real.log (P.card : ℝ) / (-Real.log (1 - (1 - β) * δ)) :=
  unordered_multiset_hedge_log_bound eval cStar hβ0 hβ1 hδ0 hprod hc xs hseq

example {α X : Type*} (eval : α → X → Bool) (cStar : α) (β : ℝ)
    (P : Finset α) (U : Multiset X) (x : X)
    (herr : errMass eval cStar β P U x < (1 / 2 : ℝ) * partFn eval cStar β P U) :
    weightedMajority eval cStar β P U x = eval cStar x :=
  weightedMajority_eq_target eval cStar β P U x herr

example (S : Finset ProdDomain) (hS : 4 ≤ S.card) : ¬ ProdShattered S :=
  product_vc_dim_le_three S hS

example (δ : ℝ) (x : ProdDomain) :
    (∑ c : ProdConcept, if prodEval c x ≠ prodEval none x then prodDist δ c else 0) = δ :=
  product_global_error_eq_delta δ x

example {δ : ℝ} (hδ : δ ≠ 0) (w x : ProdDomain) (hblk : w.1 ≠ x.1) :
    (∑ c : ProdConcept,
        if prodEval c w = true ∧ prodEval c x = true then prodDist δ c else 0) /
      (∑ c : ProdConcept, if prodEval c w = true then prodDist δ c else 0) =
    (1 / 2 : ℝ) :=
  product_cell_conditional_error_jump hδ w x hblk

#print axioms ProofAtlas.SampleCompression.weight_perm_invariant
#print axioms ProofAtlas.SampleCompression.unordered_multiset_hedge_potential
#print axioms ProofAtlas.SampleCompression.unordered_multiset_hedge_log_bound
#print axioms ProofAtlas.SampleCompression.weightedMajority_eq_target
#print axioms ProofAtlas.SampleCompression.product_vc_dim_le_three
#print axioms ProofAtlas.SampleCompression.product_global_error_eq_delta
#print axioms ProofAtlas.SampleCompression.product_cell_conditional_error_jump
