module

public import gromov.rigidity.geometry

@[expose] public section

/-! Apply field derivations to equal Gram matrices. Keep the contraction of the differential with each tangent as a separate variable. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Rigidity
open Gromov.Jets

open Gromov.Theory Matrix
variable {n q : ℕ} {K : Type} [Field K] [CharZero K]
    {F : Frame n K} {x y : Theory.Stream n q K}
    {ξ : Fin n → K}

def Xd (x : Theory.Stream n q K) (r : Fin q) := d (x r 0)

def sumD (c : Fin q → K) (v : Fin q → Form K) : Form K := ∑ r, c r • v r

def tangent (x : Theory.Stream n q K) (i : Fin n) := sumD (U x i) (Xd x)
def delta (x y : Theory.Stream n q K) (i : Fin n) := tangent x i - tangent y i

lemma tangent_deriv (h : Theory.Chain F x) (i j : Fin n) :
    act (F.D i) (tangent x j) = sumD (H x i j) (Xd x) + sumD (U x j) (fun r => d (U x i r)) := by
  simp only [tangent,sumD,Xd,map_sum,act_smul,du h,act_d,dx h,Finset.sum_add_distrib]

lemma tangent_sym (h : Theory.Chain F x) (i j : Fin n) :
    act (F.D i) (tangent x j) + act (F.D j) (tangent x i) =
      (2:K) • sumD (H x i j) (Xd x) + d (G x i j) := by
  rw [tangent_deriv h,tangent_deriv h,symm x j i,two_smul]
  simp only [G,map_sum,d_mul,Finset.sum_add_distrib,sumD]
  abel

lemma first_identity (x y : Theory.Stream n q K) (i : Fin n) :
    sumD (U x i) (Xd x) - sumD (U y i) (Xd y) - delta x y i = 0 := sub_self _

lemma second_identity (hx : Theory.Chain F x) (hy : Theory.Chain F y) (h : Equal x y) (i j : Fin n) :
    (2:K) • (sumD (H x i j) (Xd x) - sumD (H y i j) (Xd y)) -
      (act (F.D i) (delta x y j) + act (F.D j) (delta x y i)) = 0 := by
  simp only [delta,map_sub]
  rw [sub_add_sub_comm,tangent_sym hx,tangent_sym hy,h i j,add_sub_add_right_eq_sub,
    smul_sub,sub_self]

abbrev Col (n q : ℕ) := Fin q ⊕ Fin n
abbrev Inputs (n q : ℕ) := Col n q ⊕ Fin q
abbrev Rows (n : ℕ) := Fin n ⊕ (Fin n × Fin n)

def pairSystem (F : Frame n K) (x y : Theory.Stream n q K) :
    System n (Inputs n q) K (Form K) :=
  F.system (Sum.elim (Sum.elim (Xd x) (delta x y)) (Xd y))
    (Sum.elim (Sum.elim (fun _ => 1) (fun _ => 0)) (fun _ => 1))

def xcol (r : Fin q) : Inputs n q := .inl (.inl r)
def zcol (i : Fin n) : Inputs n q := .inl (.inr i)
def ycol (r : Fin q) : Inputs n q := .inr r

lemma gives_sum {S : Type} [Fintype S] {A : System n S K (Form K)}
    {v : Fin q → Form K} {l : Fin q → (S → K) → K} (c : Fin q → K)
    (h : ∀ r, A.Gives ξ (v r) (l r)) :
    A.Gives ξ (sumD c v) (fun u => ∑ r, c r * l r u) :=
  System.Gives.sum (fun i => (h i).smul (c i))

lemma givesX (F : Frame n K) (x y : Theory.Stream n q K) (ξ : Space n K) (r : Fin q) :
    (pairSystem F x y).Gives ξ (Xd x r) (fun u => u (xcol r)) := by
  have he := (pairSystem F x y).heavy (ξ := ξ) (xcol r) rfl
  simpa only [pairSystem,Frame.system,Frame.jet_zero,xcol,Sum.elim_inl] using he

lemma givesY (F : Frame n K) (x y : Theory.Stream n q K) (ξ : Space n K) (r : Fin q) :
    (pairSystem F x y).Gives ξ (Xd y r) (fun u => u (ycol r)) := by
  have he := (pairSystem F x y).heavy (ξ := ξ) (ycol r) rfl
  simpa only [pairSystem,Frame.system,Frame.jet_zero,ycol,Sum.elim_inr] using he

lemma givesZ (F : Frame n K) (x y : Theory.Stream n q K) (ξ : Space n K) (i j : Fin n) :
    (pairSystem F x y).Gives ξ (act (F.D i) (delta x y j)) (fun u => ξ i * u (zcol j)) := by
  have he := (pairSystem F x y).first (ξ := ξ) i (zcol j) rfl
  simpa only [pairSystem,Frame.system,Frame.jet_unit,zcol,Sum.elim_inr,Sum.elim_inl] using he

end Gromov.Rigidity
end
