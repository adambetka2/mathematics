module

public import gromov.quantum.gtg.wilson

@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Real
namespace Gromov.Quantum.GTG.Wilson

open _root_.Gromov.Quantum.GTG.Covariant Evolution.Slab YMMassGap

variable {L T : ℕ} [NeZero T]

/-- The four-dimensional site over a spatial site at one time. -/
def place (x : Site L) (t : Fin T) : Site4 (L+1) T := (x 0,x 1,x 2,t)

/-- Put one slice at each time and set every temporal link to one. -/
def lift (V : Fin T → Links L) : Config4 (L+1) T := fun e => match e.2 with
  | 0 => V e.1.2.2.2 (![e.1.1,e.1.2.1,e.1.2.2.1],0)
  | 1 => V e.1.2.2.2 (![e.1.1,e.1.2.1,e.1.2.2.1],1)
  | 2 => V e.1.2.2.2 (![e.1.1,e.1.2.1,e.1.2.2.1],2)
  | 3 => 1

/-- Symmetric weight of one time layer. -/
def kernel (β γ : ℝ) (U W : Links L) : ℝ := weight γ U * (temporal cost β U W * weight γ W)

omit [NeZero T] in
theorem eta (x : Site L) : ![x 0,x 1,x 2] = x := by
  funext k
  fin_cases k <;> rfl

theorem succ_eq (a : Fin (L+1)) : finSuccMod a = a+1 := by
  apply Fin.ext
  simp [finSuccMod, Fin.val_add]

omit [NeZero T] in
theorem lift_space (V : Fin T → Links L) (x : Site L) (t : Fin T) (i : Fin 3) :
    lift V (place x t,i.castSucc) = V t (x,i) := by
  fin_cases i <;> exact congrArg (fun y => V t (y,_)) (eta x)

omit [NeZero T] in
theorem lift_time (V : Fin T → Links L) (y : Site4 (L+1) T) : lift V (y,3) = 1 := rfl

theorem step_space (x : Site L) (t : Fin T) (i : Fin 3) :
    stepSite4 (place x t) i.castSucc = place (nextSite x i) t := by
  fin_cases i <;> simp [stepSite4, place, nextSite, succ_eq]

theorem step_time (x : Site L) (t : Fin T) :
    stepSite4 (place x t) 3 = place x (finSuccMod t) := rfl

theorem space_plaq (V : Fin T → Links L) (x : Site L) (t : Fin T) (i j : Fin 3) :
    plaquetteHol4 (lift V) (place x t) i.castSucc j.castSucc = plaq (V t) x i j := by
  simp only [plaquetteHol4, plaq, step_space, lift_space]

theorem time_plaq (V : Fin T → Links L) (x : Site L) (t : Fin T) (i : Fin 3) :
    plaquetteHol4 (lift V) (place x t) i.castSucc 3 =
      V t (x,i) * (V (finSuccMod t) (x,i))⁻¹ := by
  simp only [plaquetteHol4, step_space, step_time, lift_space, lift_time, mul_one, inv_one]

theorem planes (f : Fin 4 × Fin 4 → ℝ) :
    ∑ p ∈ plaqPairs4, f p = f (0,1)+f (0,2)+f (0,3)+f (1,2)+f (1,3)+f (2,3) := by
  simp [plaqPairs4, sum_filter, Fintype.sum_prod_type, Fin.sum_univ_four]
  ring

omit [NeZero T] in
def sites : Fin T × Site L ≃ Site4 (L+1) T where
  toFun p := place p.2 p.1
  invFun y := (y.2.2.2,![y.1,y.2.1,y.2.2.1])
  left_inv p := Prod.ext rfl (eta p.2)
  right_inv _ := rfl

theorem ordered (U : Links L) (x : Site L) :
    ∑ i, ∑ j, cost (plaq U x i j) =
      2*(cost (plaq U x 0 1)+cost (plaq U x 0 2)+cost (plaq U x 1 2)) := by
  have sw (i j : Fin 3) : cost (plaq U x j i) = cost (plaq U x i j) := by
    rw [plaq_swap, cost, SU2.normTrace_inv, cost]
  have di (i : Fin 3) : cost (plaq U x i i) = 0 := by
    rw [plaq_diag, cost, SU2.normTrace_one, sub_self]
  simp only [Fin.sum_univ_three, di, sw 0 1, sw 0 2, sw 1 2]
  ring

theorem succ_sum (f : Fin T → ℝ) : ∑ t, f (finSuccMod t) = ∑ t, f t := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne T)
  have e (t : Fin (n+1)) : finSuccMod t = t+1 := succ_eq t
  simp only [e]
  exact Equiv.sum_comp (Equiv.addRight (1 : Fin (n+1))) f

/-- The Boltzmann weight of the four-dimensional Wilson action on slices in
temporal gauge is a constant times the periodic product of layer kernels. -/
theorem action (β : ℝ) (V : Fin T → Links L) :
    exp (wilsonAction4 β (lift V)) =
      exp (6*β*(L+1)^3*T) * ∏ t, kernel β β (V t) (V (finSuccMod t)) := by
  let A := fun t => ∑ x, ∑ i, ∑ j, cost (plaq (V t) x i j)
  let B := fun t => ∑ l, cost (V t l * (V (finSuccMod t) l)⁻¹)
  have hk (t : Fin T) : kernel β β (V t) (V (finSuccMod t)) =
      exp (-(β/4*A t)-β*B t-β/4*A (finSuccMod t)) := by
    unfold kernel weight temporal
    rw [← exp_add, ← exp_add]
    congr 1
    simp only [A, B]
    ring
  have hs : ∑ t, A (finSuccMod t) = ∑ t, A t := succ_sum A
  have site (t : Fin T) (x : Site L) :
      ∑ p ∈ plaqPairs4, SU2.normTrace (plaquetteHol4 (lift V) (place x t) p.1 p.2) =
        6-(∑ i, ∑ j, cost (plaq (V t) x i j))/2-
          ∑ i, cost (V t (x,i) * (V (finSuccMod t) (x,i))⁻¹) := by
    have s01 := space_plaq V x t 0 1
    have s02 := space_plaq V x t 0 2
    have s12 := space_plaq V x t 1 2
    have t0 := time_plaq V x t 0
    have t1 := time_plaq V x t 1
    have t2 := time_plaq V x t 2
    change plaquetteHol4 (lift V) (place x t) 0 1 = _ at s01
    change plaquetteHol4 (lift V) (place x t) 0 2 = _ at s02
    change plaquetteHol4 (lift V) (place x t) 1 2 = _ at s12
    change plaquetteHol4 (lift V) (place x t) 0 3 = _ at t0
    change plaquetteHol4 (lift V) (place x t) 1 3 = _ at t1
    change plaquetteHol4 (lift V) (place x t) 2 3 = _ at t2
    rw [planes, ordered, Fin.sum_univ_three]
    simp only [s01,s02,s12,t0,t1,t2,cost]
    ring
  have total : wilsonAction4 β (lift V) =
      6*β*(L+1)^3*T+∑ t, (-(β/4*A t)-β*B t-β/4*A (finSuccMod t)) := by
    have e : wilsonAction4 β (lift V) = β*∑ t : Fin T, ∑ x : Site L,
        ∑ p ∈ plaqPairs4, SU2.normTrace (plaquetteHol4 (lift V) (place x t) p.1 p.2) := by
      unfold wilsonAction4
      rw [← (sites (L := L) (T := T)).sum_comp, Fintype.sum_prod_type]
      rfl
    have b (t : Fin T) : B t = ∑ x, ∑ i, cost (V t (x,i) * (V (finSuccMod t) (x,i))⁻¹) :=
      Fintype.sum_prod_type _
    have c : ∑ t : Fin T, ∑ _x : Site L, (6:ℝ) = 6*(L+1)^3*T := by
      simp
      ring
    rw [e]
    simp only [site, sum_sub_distrib, ← sum_div, sum_neg_distrib, ← mul_sum, hs, c]
    simp only [b, A]
    ring
  rw [total, exp_add, exp_sum]
  simp only [hk]

end Gromov.Quantum.GTG.Wilson
