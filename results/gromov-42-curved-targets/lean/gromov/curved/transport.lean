module

public import gromov.curved.source

@[expose] public section

/-! Tensorial transformation of the zeroth-order correction under source chart changes. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Poly
open Gromov.Universal Gromov.Jets

variable {n q k : ℕ}

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets Gromov.Compare

variable {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
    [IsManifold 𝓘(ℝ, R n) ∞ M]
    {b : RingX n q}

lemma expand_left (Γ : Coeff q) (y : R q) (r : Fin q) (u : R n) (A : Fin n → R q) (v : R q) :
    term Γ y (fun i => ∑ a, u a * A a i) v r =
    ∑ a, u a * term Γ y (A a) v r := by
  simp only [term,Finset.mul_sum,Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma expand_right (Γ : Coeff q) (y : R q) (r : Fin q) (u : R n) (A : Fin n → R q) (v : R q) :
    term Γ y v (fun i => ∑ a, u a * A a i) r =
    ∑ a, u a * term Γ y v (A a) r := by
  simp only [term,Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

def gammaPair (Γ : Coeff q) (y u v w : R q) :=
  ∑ r, (term Γ y u v r + term Γ y v u r) * w r

lemma gamma_expand (Γ : Coeff q) (y w : R q) (A : Fin n → R q) (u v : R n) :
    gammaPair Γ y (fun i => ∑ a, u a * A a i) (fun i => ∑ b, v b * A b i) w =
      ∑ a, ∑ b, u a * v b * gammaPair Γ y (A a) (A b) w := by
  unfold gammaPair
  simp only [Finset.mul_sum]
  conv_rhs =>
    arg 2
    ext a
    rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  rw [expand_left Γ y r u,expand_right Γ y r u]
  simp only [expand_left Γ y r v,expand_right Γ y r v,
    Finset.mul_sum,← Finset.sum_add_distrib,Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

def twisted (Γ : Coeff q) (X Y : M → R q) : Tensors n M :=
  fun c x i j => linearized X Y c x i j - gammaPair Γ (localMap X c x)
    (partialMap X c x i) (partialMap X c x j) (localMap Y c x)

variable {c d : Chart n M} {x : R n} {X Y : M → R q}

lemma twisted_change (Γ : Coeff q) (hx : x ∈ overlap c d) (hX : SmoothMap n X)
    (hY : SmoothMap n Y) (i j : Fin n) : twisted Γ X Y c x i j =
      ∑ a, ∑ b, J c d x i a * J c d x j b * twisted Γ X Y d (changeCoord c d x) a b := by
  have he (t : Fin n) : partialMap X c x t =
      fun r => ∑ a, J c d x t a * partialMap X d (changeCoord c d x) a r :=
    funext (partial_change hx hX t)
  have hc (Z : M → R q) : localMap Z c x = localMap Z d (changeCoord c d x) :=
    (map_change hx Z).eq_of_nhds
  unfold twisted
  simp only [mul_sub,Finset.sum_sub_distrib]
  rw [linearized_change hx hX hY,he i,he j,hc X,hc Y,gamma_expand]

lemma twisted_weight (Γ : Coeff q) (hx : x ∈ overlap c d) (hX : SmoothMap n X)
    (hY : SmoothMap n Y) {h : Tensors n M} (hh : SmoothTensor h) {t : ℝ}
    (hlocal : ∀ i j, twisted Γ X Y d (changeCoord c d x) i j = t * h d (changeCoord c d x) i j)
    (i j : Fin n) : twisted Γ X Y c x i j = t * h c x i j := by
  rw [twisted_change Γ hx hX hY,hh.2.2 c d x hx.1 hx.2,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [hlocal]
  exact mul_left_comm _ _ _

end Gromov.Curved.Poly
end
