module

public import gromov.curved.prolong

@[expose] public section

/-! No invariant minimal component can retain all high map derivatives as free coordinates. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Adjoint
open Gromov.Jets
open Gromov.Curved.Symbol

variable {n q k : ℕ} {R W : Type} [CommRing R] [Algebra ℚ R]
    [AddCommGroup W] [Module R W]
    {D : Fin n → Derivation ℚ R R} {L : Fin n → W →+ W}
    {S : Submodule R W} {X : Fin q → MI n → R}
    {Z : SymSlot n → MI n → W} {B : ℕ → Subring R}

variable {K : Type} [Field K] [Algebra ℚ K]

/-- At the generic point, derivatives in map variables of order at least two
can be varied independently of all lower coefficients. -/
def Free (p : R →+* K) (X : Fin q → MI n → R) (B : ℕ → Subring R) : Prop :=
  ∀ (r : Fin q) (b : MI n), 2 ≤ deg b → ∃ δ : Derivation ℚ K K,
    (∀ d, d < deg b → ∀ v ∈ B d, δ (p v) = 0) ∧
    (∀ j a, deg a ≤ deg b → δ (p (X j a)) = if (j,a) = (r,b) then 1 else 0)

def top (X : Fin q → MI n → R) (i : Rows n q k) (t : Cols n k) : R :=
  if t = base t.1 then X i.1 (coord i.2 + pairIndex t.1) else 0

omit [Algebra ℚ R] in
lemma decode (i : Rows n q k) :
    ∑ t : Cols n k, top X i t • Z t.1 (coord t.2) = principal X Z i.1 (coord i.2) := by
  classical
  rw [Fintype.sum_prod_type,principal]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_eq_single_of_mem (base (k := k) s).2 (Finset.mem_univ _)]
  · rw [top,ite_eq_left (by rfl)]
    rfl
  · intro j _ hj
    rw [top,ite_eq_right (fun h => hj (congrArg Prod.snd h)),zero_smul]

omit [Algebra ℚ R] in
lemma triangular {p : R →+* K} (h : Free p X B) (b : Rows n q k → Cols n k → R)
    (hb : ∀ i t, b i t ∈ B (order i + 1)) :
    Triangular (fun i t => p (top X i t + b i t)) := by
  intro r s
  obtain ⟨δ,lo,hi⟩ := h r.1 (coord r.2 + pairIndex s) (by rw [deg_add,pair_degree]; omega)
  refine ⟨δ,fun i he t => ?_⟩
  unfold order at he
  dsimp only
  rw [map_add,map_add,lo _ (by rw [deg_add,pair_degree]; unfold order; omega) _ (hb i t),add_zero]
  unfold top
  by_cases ht : t = base t.1
  · rw [ite_eq_left ht,hi _ _ (by rw [deg_add,deg_add,pair_degree,pair_degree]; omega)]
    simp only [index,show (t = base t.1) = True from eq_true ht,true_and]
  · simp [ht]

/-- The order bound applies to the size of the test matrix, not to the
number of derivatives used by the final differential module witness. -/
theorem no_free_invariant_component (hq : slots n < q) (A : AdjointData D L S X Z B)
    (p : R →+* K) (hp : ∀ v, ∃ d a, p d ≠ 0 ∧ p a = p d * v)
    (stable : ∀ i f, f ∈ RingHom.ker p → D i f ∈ RingHom.ker p)
    (h : Free p X B) :
    RingHom.ker p ∉ (multipliers S (atZero Z)).minimalPrimes := by
  classical
  let k := side n
  let v : Cols n k → W := fun t => Z t.1 (coord t.2)
  choose l hl using generated A
  choose w hw he using fun i : Rows n q k => prolong A i.1 (coord i.2)
  choose b hb hb' using fun i => (hw i).collect
  let M := fun (i : Rows n q k) (t : Cols n k) => top X i t + b i t
  have heq (i : Rows n q k) : ∑ t, M i t • v t ∈ S := by
    simp only [M,v,add_smul,Finset.sum_add_distrib,decode,hb']
    exact he i
  exact Descent.exclude A.toSystem p hp stable M v base (fun _ => rfl)
    (fun t => l (coord t.2)) Prod.fst (fun t => hl _ _) heq
    (fun u hu => recover hq (triangular h b hb) u hu)

end Gromov.Curved.Adjoint
end
