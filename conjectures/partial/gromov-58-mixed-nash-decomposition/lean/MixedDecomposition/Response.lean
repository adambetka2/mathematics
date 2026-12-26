module

public import MixedDecomposition.Elimination

@[expose] public section
noncomputable section
set_option autoImplicit false

open Finset Filter Topology

namespace Wave3.Mixed.Adjoint

open Gromov Gromov.Jets Gromov.Jets.RealChart HigherOrderPDE HigherOrderPDE.Waring Wave3.Pullbacks Module LinearMap
open scoped ContDiff
variable {n a b d k : ℕ}

open Gromov.Universal MvPolynomial

variable {V S : Type} [CommRing S] [Algebra ℝ S] (P : Realization n d S)

lemma adj_add (s : SymSlot n) (x y : S) (w : Row n d) :
    P.adj s (x+y) w = P.adj s x w + P.adj s y w := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => rw [map_add,map_add,map_add,hv,hw];abel
  | single t f =>
    simp only [Realization.adj_single,mul_add,map_add]
    split <;> simp

lemma adj_zero (s : SymSlot n) (w : Row n d) : P.adj s 0 w = 0 := by
  have hh := adj_add P s 0 0 w
  rw [zero_add] at hh
  exact left_eq_add.mp hh

variable [Fintype V] (F : V → Row n d)

def response (s : SymSlot n) : (V → S) →+ S where
  toFun Y := ∑ r, P.adj s (Y r) (F r)
  map_zero' := by simp [adj_zero]
  map_add' x y := by simp [adj_add,Finset.sum_add_distrib]

lemma response_single [DecidableEq V] (s : SymSlot n) (r : V) (x : S) :
    response P F s (Pi.single r x) = P.adj s x (F r) := by
  change (∑ j, P.adj s ((Pi.single r x : V → S) j) (F j)) = _
  rw [Finset.sum_eq_single_of_mem r (Finset.mem_univ _)]
  · simp
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj,adj_zero]

variable {O : Set (Space n)} {p : O} (hO : IsOpen O)
    (X : Fin (a+b) → O → ℝ) (hX : ∀ i, Smooth p (X i)) (U : Fin a → Direction n)

lemma implement {w : Row n (a+b)} (hw : w ∈ relations U b k) :
    ∀ G : Operation p, Ordinary hO G →
      ∃ Y : Input p → Vars a (a+b) → Fn p, (∀ r, Ordinary hO (fun h => Y h r)) ∧
        ∀ h s, response (model hO X hX) (equation U b) s (Y h) =
          (model hO X hX).adj s (G h) w := by
  unfold relations at hw
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨⟨r,α⟩,rfl⟩ := hw
    intro G hG
    let L := (word_exists (coord α)).choose
    let H : Operation p := fun h => (model hO X hX).minus L (G h)
    refine ⟨fun h => Pi.single r (H h),fun j => ?_,fun h s => ?_⟩
    · by_cases he : j = r
      · subst j
        simpa only [Pi.single_eq_same,H] using (hG.signed X hX L)
      · simpa only [Pi.single_eq_of_ne he] using (Ordinary.zero (hO := hO) (p := p))
    · rw [response_single,readRow,Realization.adj_word]
  | zero =>
    exact fun _ _ => ⟨fun _ => 0,fun _ => Ordinary.zero,fun _ _ => by simp⟩
  | add v w _ _ hv hw =>
    intro G hG
    obtain ⟨Y,hY,he⟩ := hv G hG
    obtain ⟨Z,hZ,hf⟩ := hw G hG
    exact ⟨fun h => Y h + Z h,fun r => (hY r).add (hZ r),
      fun h s => by rw [map_add,map_add,he,hf]⟩
  | smul f v _ hv =>
    intro G hG
    simp only [Realization.adj_scale]
    exact hv _ (hG.multiply _)

theorem realize {D : RingX n (a+b)} (hD : ∀ t, D • valueRow (a+b) t ∈ relations U b k)
    (h : ∀ x : O, evaluate p X x D ≠ 0) :
    ∃ Y : Input p → Vars a (a+b) → Fn p, (∀ r, Ordinary hO (fun g => Y g r)) ∧
      ∀ g s, response (model hO X hX) (equation U b) s (Y g) = g s := by
  obtain ⟨c,hc⟩ := reciprocal hO X hX D h
  choose Y hY he using fun t =>
    implement hO X hX U (hD t) _ ((Ordinary.input t).multiply c)
  refine ⟨fun g => ∑ t, Y t g,fun r => ?_,fun g s => ?_⟩
  · simp only [Finset.sum_apply]
    exact Ordinary.sum _ _ (fun t => hY t r)
  · simp only [map_sum,he,Realization.adj_value,← mul_assoc,hc,one_mul]
    simp

end Wave3.Mixed.Adjoint
end
