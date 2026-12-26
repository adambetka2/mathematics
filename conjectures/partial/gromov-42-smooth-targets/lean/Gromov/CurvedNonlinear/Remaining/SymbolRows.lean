module

public import Gromov.CurvedNonlinear.Remaining.PlaneForms
public import Gromov.CurvedNonlinear.Remaining.MinorTransform

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Frontier

open Gram
open Gromov.Curved.Conormal.Mixed (nxt prv)

variable {K L : Type} [Field K] [Field L]

def combine {A : Type} [CommRing A] (x u : Idx → A) := x 0 * u 0 + x 1 * u 1 + x 2 * u 2

def triad {A B : Type} (f : A → A → B) (u v : Idx → A) : Triad B :=
  ⟨fun i => f (u (nxt i)) (u (prv i)), Matrix.of (fun i j => f (u i) (v j)),
    fun i => f (v (nxt i)) (v (prv i))⟩

namespace LocalModel

variable (X : LocalModel K)

structure Rows (u v : Idx → X.A) : Prop where
  left : ∀ i, X.p (u i) = 0
  right : ∀ i, X.p (v i) = 0
  eq : ∀ i, u i • X.x + v i • X.y = 0

variable {X} {u v : Idx → X.A}

lemma combine_zero (h : ∀ i, X.p (u i) = 0) (x : Idx → X.A) :
    X.p (combine x u) = 0 := by simp [combine,h]

lemma Rows.combine_eq (h : X.Rows u v) (x : Idx → X.A) :
    combine x u • X.x + combine x v • X.y = 0 := by
  calc combine x u • X.x + combine x v • X.y =
      x 0 • (u 0 • X.x + v 0 • X.y) + x 1 • (u 1 • X.x + v 1 • X.y) +
        x 2 • (u 2 • X.x + v 2 • X.y) := by unfold combine; module
    _ = 0 := by simp [h.eq]

lemma br_combine (hu : ∀ i, X.p (u i) = 0) (hv : ∀ i, X.p (v i) = 0) (x y : Idx → X.A) :
    X.br (combine x u) (combine y v) =
      bilinear (Matrix.of fun i j => X.br (u i) (v j)) (X.p ∘ x) (X.p ∘ y) := by
  simp only [combine, bilinear, Fin.sum_univ_three, Matrix.of_apply, Function.comp_apply,
    X.br_add_left, X.br_add_right, X.br_mul_left _ (hu _), X.br_mul_right _ (hv _)]
  ring

lemma br_same (hu : ∀ i, X.p (u i) = 0) (x y : Idx → X.A) :
    X.br (combine x u) (combine y u) =
      coord (fun i => X.br (u (nxt i)) (u (prv i))) (cross (X.p ∘ x) (X.p ∘ y)) := by
  rw [br_combine hu hu]
  simp [bilinear, coord, cross, Fin.sum_univ_three, nxt, prv, X.br_self,
    X.br_flip (u 1) (u 0), X.br_flip (u 2) (u 0), X.br_flip (u 2) (u 1)]
  ring

lemma Rows.equivalence [CharZero K] (h : X.Rows u v) (z : Idx → K) :
    quad (triad X.br u v).symm.adjugate z = 0 ↔
      quad (gram (triad X.br u v).axes) z = 0 := by
  obtain ⟨l,r,rfl⟩ := plane z
  choose x hx using fun i => X.onto (l i)
  choose y hy using fun i => X.onto (r i)
  have ex : X.p ∘ x = l := funext hx
  have ey : X.p ∘ y = r := funext hy
  let F : Minor X.A := ⟨combine x u, combine x v, combine y u, combine y v⟩
  let T := triad X.br u v
  have hv : X.Vanishes F :=
    ⟨combine_zero h.left x, combine_zero h.right x, combine_zero h.left y, combine_zero h.right y⟩
  have hr : F.Rows X.x X.y := ⟨h.combine_eq x, h.combine_eq y⟩
  have he : (X.form F).disc = -quad T.symm.adjugate (cross l r) := by
    simp only [form, F, br_combine h.left h.right, ex, ey]
    exact row_disc T l r
  have he' : (X.form F.transpose).disc = quad (gram T.axes) (cross l r) := by
    simp only [form, Minor.transpose, F, X.br_flip (combine x v) (combine y u),
      br_same h.left, br_same h.right, br_combine h.left h.right, ex, ey, ← sub_eq_add_neg]
    exact column_disc T l r
  have hh := hv.discriminants hr
  rwa [he, he', neg_eq_zero] at hh

variable {Y : LocalModel L} {σ : K →+* L} {j : X.A →+* Y.A}

lemma Rows.map (h : X.Rows u v) (g : X.Map Y σ j) : Y.Rows (j ∘ u) (j ∘ v) :=
  ⟨fun i => by simp [g.residue,h.left],fun i => by simp [g.residue,h.right],
    fun i => g.relation _ _ (h.eq i)⟩

lemma Map.triad_eq (g : X.Map Y σ j) (u v : Idx → X.A) :
    triad Y.br (j ∘ u) (j ∘ v) = (triad X.br u v).map σ := by
  have he (a b : X.A) : Y.br (j a) (j b) = σ (X.br a b) := by rw [br, g.bracket, g.residue]; rfl
  simp only [triad, Triad.map, Function.comp_apply, he]
  rfl

theorem Rows.common [CharZero K] (h : X.Rows u v) :
    Common (triad X.br u v).symm.adjugate (gram (triad X.br u v).axes) := by
  intro d
  obtain ⟨L,_,_,σ,Y,j,r,g,hr⟩ := X.adjoin d
  refine ⟨L,inferInstance,inferInstance,σ,r,hr,fun z => ?_⟩
  have ht := (h.map g).equivalence z
  rw [g.triad_eq, Triad.symm_map, Triad.axes_map, gram_map] at ht
  have he : ((triad X.br u v).symm.adjugate.map σ) =
      ((triad X.br u v).symm.map σ).adjugate := σ.map_adjugate _
  rwa [he]

theorem Rows.scalar [CharZero K] (h : X.Rows u v) :
    ∃ c : K, (triad X.br u v).symm * gram (triad X.br u v).axes = c • (1 : Mat K) :=
  h.common.scalar (Triad.symm_symm _)

end LocalModel


namespace Gram.Triad

variable {A : Type} [CommRing A]

def product (T : Triad A) : Mat A := T.symm * gram T.axes

lemma product_map (T : Triad A) (p : A →+* K) :
    (T.map p).product = T.product.map p := by
  rw [product, symm_map, axes_map, gram_map]
  ext i j
  simp [product,Matrix.mul_apply,map_sum]

lemma specialize (T : Triad A) {p : A →+* K} {q : A →+* L}
    (h : RingHom.ker p ≤ RingHom.ker q)
    (he : ∃ c : K, (T.map p).product = c • (1 : Mat K)) :
    ∃ c : L, (T.map q).product = c • (1 : Mat L) := by
  obtain ⟨c, hc⟩ := he
  rw [product_map] at hc ⊢
  have hp (i j : Idx) : p (T.product i j) = c * (if i = j then 1 else 0) := by
    simpa [Matrix.smul_apply, Matrix.one_apply] using congrFun (congrFun hc i) j
  refine ⟨q (T.product 0 0), ?_⟩
  ext i j
  have hz : T.product i j - T.product 0 0 * (1 : Mat A) i j ∈ RingHom.ker p := by
    rw [RingHom.mem_ker, map_sub, map_mul, hp, hp, Matrix.one_apply]
    by_cases hij : i = j <;> simp [hij]
  have hw := h hz
  rw [RingHom.mem_ker, map_sub, sub_eq_zero, map_mul, Matrix.one_apply] at hw
  simpa [Matrix.smul_apply, Matrix.one_apply, apply_ite q] using hw

end Gram.Triad
end Gromov.CurvedNonlinear.Frontier
end
