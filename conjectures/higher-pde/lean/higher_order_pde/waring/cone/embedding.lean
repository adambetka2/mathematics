module

public import higher_order_pde.waring.cone.decode

@[expose] public section

/-! The same smooth left inverse works on the images of every induced map. -/

set_option autoImplicit false
noncomputable section

namespace HigherOrderPDE.Waring.Cone
open Finset Filter Topology
open scoped ContDiff
open Gromov.Targets
open HigherOrderPDE.Waring.Exact.Lower

variable {n p q : ℕ}

open HigherOrderPDE.Waring.Exact

theorem embedding_of_left {F : R n → R q} {G : R q → R n}
    (hF : Continuous F) (hG : ∀ x, G (F x) = x ∧ ContinuousAt G (F x)) :
    Topology.IsEmbedding F := by
  let f : R n → Set.range F := Set.rangeFactorization F
  let g : Set.range F → R n := fun y => G y
  have hf : Continuous f := hF.rangeFactorization
  have hg : Continuous g := by
    apply continuous_iff_continuousAt.mpr
    rintro ⟨_,x,rfl⟩
    have hh : ContinuousAt (fun y : Set.range F => (y : R q)) (⟨F x,x,rfl⟩ : Set.range F) :=
      continuous_subtypeVal.continuousAt
    exact ContinuousAt.comp (x := (⟨F x,x,rfl⟩ : Set.range F)) (g := G) (hG x).2 hh
  have hl : Function.LeftInverse g f := fun x => (hG x).1
  exact IsEmbedding.subtypeVal.comp (hl.isEmbedding hg hf)

theorem immersion_of_left {F : R n → R q} {G : R q → R n}
    (hF : Differentiable ℝ F) (hG : ∀ x, G (F x) = x ∧ DifferentiableAt ℝ G (F x))
    (x : R n) : Function.Injective (fderiv ℝ F x) := by
  have he := fderiv_comp x (hG x).2 (hF x)
  rw [show G ∘ F = id from funext (fun z => (hG z).1),fderiv_id] at he
  have hl : Function.LeftInverse (fderiv ℝ G (F x)) (fderiv ℝ F x) :=
    fun v => DFunLike.congr_fun he.symm v
  exact hl.injective

theorem embeddings (hn : 0 < n) (hp : 2 ≤ p) (ho : Odd p) :
    ∃ (H : Input n p → R (size n p)) (G : R (size n p) → R n)
      (A : R (size n p) → TenP n p), ContDiff ℝ ∞ H ∧ SectionAt p H ∧
      ∀ c : R n → TenP n p, ContDiff ℝ ∞ c → (∀ x, IsSymTen (c x)) →
        ContDiff ℝ ∞ (realize H c) ∧ Topology.IsEmbedding (realize H c) ∧
        (∀ x, Function.Injective (fderiv ℝ (realize H c) x)) ∧ PhiP p (realize H c) = c ∧
        ∀ x, G (realize H c x) = x ∧ A (realize H c x) = c x ∧
          ContDiffAt ℝ ∞ G (realize H c x) ∧ ContDiffAt ℝ ∞ A (realize H c x) := by
  obtain ⟨H,G,A,hH,he,hG⟩ := decode_odd hn hp ho
  refine ⟨H,G,A,hH,he,fun c hc hs => ?_⟩
  have hh (x : R n) := hG (x,c x)
  have hf := realize_reg hH hc
  exact ⟨hf,embedding_of_left (G := G) hf.continuous
    (fun x => ⟨(hh x).1,(hh x).2.2.1.continuousAt⟩),
    immersion_of_left (G := G) (hf.differentiable (by simp))
      (fun x => ⟨(hh x).1,(hh x).2.2.1.differentiableAt (by simp)⟩),
    funext (fun x => he _ x (hc.differentiable (by simp) x) (hs x)),
    fun x => ⟨(hh x).1,(hh x).2.1 (hs x),(hh x).2.2⟩⟩

end HigherOrderPDE.Waring.Cone
