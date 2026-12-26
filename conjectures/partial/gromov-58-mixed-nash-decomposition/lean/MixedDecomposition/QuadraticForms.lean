module

public import MixedDecomposition.Independent

@[expose] public section
noncomputable section
set_option autoImplicit false

open Finset Filter Topology

namespace Wave3.Mixed.Adjoint

open Gromov Gromov.Jets Gromov.Jets.RealChart HigherOrderPDE HigherOrderPDE.Waring Wave3.Pullbacks Module LinearMap
open scoped ContDiff
variable {n a b d k : ℕ}

abbrev Direction (n : ℕ) := Fin n → ℝ
abbrev Stress (n : ℕ) := SymSlot n → ℝ

def quad {R : Type} [Mul R] (u : Fin n → R) (t : SymSlot n) :=
  u t.out.1 * u t.out.2

def link {R : Type} [AddZeroClass R] (l : Fin n) (u : Fin n → R) (t : SymSlot n) :=
  (if t.out.1 = l then u t.out.2 else 0) + (if t.out.2 = l then u t.out.1 else 0)

def family {R : Type} [Semiring R] (l : Fin n) (U : Fin a → Fin n → R) (J : Finset (Fin a)) :
    Fin a ⊕ ↥J → SymSlot n → R :=
  Sum.elim (fun i => quad (U i)) (fun j => link l (U j.val))

lemma out_two (i j : Fin n) :
    let t := Sym2.mk i j
    (t.out.1 = i ∧ t.out.2 = j) ∨ (t.out.1 = j ∧ t.out.2 = i) :=
  Sym2.eq_iff.mp (Sym2.mk_fst_out_snd_out _)

lemma quad_apply (u : Direction n) (i j : Fin n) :
    quad u (Sym2.mk i j) = u i * u j := by
  rcases out_two i j with ⟨h,h'⟩|⟨h,h'⟩ <;> simp [quad,h,h',mul_comm]

lemma link_apply (l : Fin n) (u : Direction n) (i j : Fin n) :
    link l u (Sym2.mk i j) = (if i = l then u j else 0) + (if j = l then u i else 0) := by
  rcases out_two i j with ⟨h,h'⟩|⟨h,h'⟩ <;> simp [link,h,h',add_comm]

lemma quad_single (i : Fin n) :
    quad (Pi.single i (1 : ℝ)) = Pi.single (Sym2.mk i i) 1 := by
  funext t
  induction t using Sym2.inductionOn with
  | _ x y => simp [quad_apply,Pi.single_apply]; split_ifs <;> simp_all

lemma link_single {l i : Fin n} (hi : i ≠ l) :
    link l (Pi.single i (1 : ℝ)) = Pi.single (Sym2.mk l i) 1 := by
  funext t
  induction t using Sym2.inductionOn with
  | _ x y =>
    simp only [link_apply,Pi.single_apply,Sym2.eq_iff]
    split_ifs <;> simp_all

lemma link_add (u v : Direction n) (l : Fin n) : link l (u+v) = link l u + link l v := by
  funext t
  simp only [link,Pi.add_apply]
  split_ifs <;> ring

lemma link_scale (u : Direction n) (l : Fin n) (x : ℝ) :
    link l (x • u) = x • link l u := by
  funext t
  simp only [link,Pi.smul_apply,smul_eq_mul]
  split_ifs <;> ring

lemma escape (V : Submodule ℝ (Stress n)) (h : finrank ℝ V < slots n) :
    ∃ u : Direction n, quad u ∉ V := by
  by_contra! hmem
  have hall (t : SymSlot n) : (Pi.single t 1 : Stress n) ∈ V := by
    induction t using Sym2.inductionOn with
    | _ i j =>
      by_cases he : j = i
      · subst j
        rw [← quad_single]
        exact hmem _
      rw [← link_single he]
      let u : Direction n := Pi.single i 1
      let v : Direction n := Pi.single j 1
      have hh : link i v = quad (u+v) - quad u - quad v := by
        funext s
        simp only [u,link,quad,Pi.add_apply,Pi.sub_apply,Pi.single_apply]
        split_ifs <;> ring
      rw [hh]
      exact V.sub_mem (V.sub_mem (hmem _) (hmem _)) (hmem _)
  have he : V = ⊤ := by
    refine eq_top_iff.mpr fun x _ => ?_
    have ht : ∑ t, x t • (Pi.single t 1 : Stress n) = x := by
      funext t
      simp [Finset.sum_apply,Pi.single_apply]
    rw [← ht]
    exact V.sum_mem fun t _ => V.smul_mem _ (hall t)
  rw [he,finrank_top,finrank_pi,symSlot_card] at h
  exact lt_irrefl _ h

end Wave3.Mixed.Adjoint
end
