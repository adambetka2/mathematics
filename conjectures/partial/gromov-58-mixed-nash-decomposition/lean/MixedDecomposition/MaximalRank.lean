module

public import MixedDecomposition.Pencil

@[expose] public section
noncomputable section
set_option autoImplicit false

open Finset Filter Topology

namespace Wave3.Mixed.Adjoint

open Gromov Gromov.Jets Gromov.Jets.RealChart HigherOrderPDE HigherOrderPDE.Waring Wave3.Pullbacks Module LinearMap
open scoped ContDiff
variable {n a b d k : ℕ}

variable {l : Fin n} {U : Fin a → Direction n} {m : ℕ}

lemma variations {e : Density n k} (he : valueMap n k e ≠ 0)
    (w : Rows n a (a+b) k)
    (hz : ∀ i α, w (.inl i,α) = 0)
    (hf : ∀ i ∈ inactive U (valueMap n k e), ∀ α, w (.inr (Fin.castAdd b i),α) = 0) :
    ∃ Y : Jet n (Fin (a+b)) ℝ, pencil U b k (0,Y) e = w := by
  have hw (i : Fin a) :
      ∃ v, flow (U i) k v e = fun α => w (.inr (Fin.castAdd b i),α) := by
    by_cases h : i ∈ inactive U (valueMap n k e)
    · exact ⟨0,funext fun α => by simp [hf i h]⟩
    simp only [inactive,Finset.mem_filter,Finset.mem_univ,true_and] at h
    obtain ⟨j,hj⟩ := not_forall.mp h
    exact flow_onto (U i) e j hj _
  choose W hW using hw
  choose Z hZ using fun i : Fin b => reverse_onto e he (fun α => w (.inr (Fin.natAdd a i),α))
  refine ⟨Fin.addCases W Z,?_⟩
  funext ⟨r,α⟩
  rcases r with i|i
  · rw [algebraic,hz,zero_mul]
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp [transport,hW]
    · simp [ordinary,hZ]

lemma kernel_squares (hk : 0 < k) {X : Jet n (Fin (a+b)) ℝ}
    {e : Density n k} (he : pencil U b k (1,X) e = 0) :
    ∀ i, pair (valueMap n k e) (quad (U i)) = 0 := by
  intro i
  have hh := congrFun he (.inl i,fun _ => ⟨0,hk⟩)
  rw [algebraic, one_mul] at hh
  exact hh

def Nonzero (a b : ℕ) (X : Jet n (Fin (a+b)) ℝ) :=
  ∀ i : Fin a, X (Fin.castAdd b i) 0 ≠ 0

lemma kernel_at_rank (h : Position l U) (ha : a ≤ slots n) (hd : slots n < 2*a+b)
    {X : Jet n (Fin (a+b)) ℝ} (hx : Nonzero a b X)
    {f : Fin m → Density n (side n)}
    (hi : LinearIndependent ℝ (pencil U b (side n) (1,X) ∘ f))
    (hm : Pencil.MaxColumns (pencil U b (side n)) m)
    {e : Density n (side n)} (he : pencil U b (side n) (1,X) e = 0) :
    valueMap n (side n) e = 0 := by
  by_contra hn
  have hI := h.recover ha hn (kernel_squares (by unfold side;omega) he)
  let A := pencil U b (side n) (1,X)
  have hs : Function.Surjective A := by
    intro w
    obtain ⟨g,hg,hf⟩ := projected hI (w := fun i => X (Fin.castAdd b i)) hx
      (fun i α => w (.inl i,α)) (fun i α => w (.inr (Fin.castAdd b i),α))
    have hz (i : Fin a) (α : Box n (side n)) : (w-A g) (.inl i,α) = 0 := by
      simp only [A,Pi.sub_apply,algebraic,one_mul,hg,sub_self]
    have hw (i : Fin a) (hi' : i ∈ inactive U (valueMap n (side n) e))
        (α : Box n (side n)) : (w-A g) (.inr (Fin.castAdd b i),α) = 0 := by
      simp only [A,Pi.sub_apply,transport,hf i hi',sub_self]
    obtain ⟨Y,hY⟩ := variations hn (w-A g) hz hw
    obtain ⟨v,hv⟩ := Pencil.tangent hi hm he (0,Y)
    exact ⟨v+g, by rw [map_add,show A v = _ from hv.trans hY,sub_add_cancel]⟩
  exact (not_le_of_gt (dimension hd)) (finrank_le_finrank_of_surjective hs)

end Wave3.Mixed.Adjoint
end
