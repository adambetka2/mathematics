module

public import higher_order_pde.waring.bounds.lower
public import higher_order_pde.waring.cone

@[expose] public section

/-! An explicit uniform comparison for the least width of a single
smooth pointwise rule on Euclidean space, with no affinity assumption. -/

set_option autoImplicit false
noncomputable section

namespace HigherOrderPDE.Waring.Bounds
open Finset Module

open Filter Topology
open scoped ContDiff
open Gromov.Targets
open HigherOrderPDE.Waring.Exact HigherOrderPDE.Waring.Exact.Lower

variable {n p q : ℕ} {H : Bundle n p → R q}

def Possible (n p q : ℕ) :=
  ∃ H : Input n p → R q, ContDiff ℝ ∞ H ∧ SectionAt p H

lemma possible_affine (hn : 0 < n) (hp : 2 ≤ p) (ho : Odd p) :
    Possible n p (width n p) := by
  obtain ⟨H,_,hH,_,_,he⟩ := universal_odd hn hp ho
  exact ⟨H,hH,he⟩

lemma possible_nonlinear (hn : 0 < n) (hp : 2 ≤ p) (ho : Odd p) :
    Possible n p (Cone.size n p) :=
  Cone.global_odd hn hp ho

lemma slot_ratio (hn : 0 < n) (hp : 0 < p) :
    (n+p-1) * symDim n (p-1) = p * symDim n p := by
  have hh := Nat.add_one_mul_choose_eq (n+(p-1)-1) (p-1)
  rw [show n+(p-1)-1+1 = n+p-1 by omega,Nat.sub_add_cancel hp,mul_comm _ p] at hh
  exact hh

lemma slot_le (hn : 2 ≤ n) : p+1 ≤ symDim n p := by
  have hh := Nat.choose_le_choose p (show p+1 ≤ n+p-1 by omega)
  rw [Nat.choose_succ_self_right] at hh
  exact hh

def ceilingWidth (n p : ℕ) := min (width n p) (Cone.size n p)

theorem comparison (hn : 2 ≤ n) (hp : 0 < p) {r : ℕ} (hr : r*r ≤ n+p-1) :
    r * ceilingWidth n p ≤ (r+2) * (p * symDim n p) := by
  rcases le_total p r with h|h
  · have hh : r*p ≤ n+p-1 := (Nat.mul_le_mul_left r h).trans hr
    have hh' := Nat.mul_le_mul_right (symDim n (p-1)) hh
    rw [slot_ratio (by omega) hp] at hh'
    apply le_trans (Nat.mul_le_mul_left r (min_le_left _ _))
    unfold width
    calc
      _ = r * (p * symDim n p) + (r*p) * symDim n (p-1) := by ring
      _ ≤ r * (p * symDim n p) + (p * symDim n p) := by omega
      _ ≤ _ := by rw [add_mul,two_mul]; omega
  · apply le_trans (Nat.mul_le_mul_left r (min_le_right _ _))
    have hh := slot_le (p := p) hn
    have hh' : Cone.size n p ≤ p * symDim n p + 2 * symDim n p := by
      unfold Cone.size
      rw [mul_add,add_mul,mul_one,one_mul,mul_comm (symDim n p) p]
      omega
    apply le_trans (Nat.mul_le_mul_left r hh')
    rw [mul_add,add_mul]
    exact Nat.add_le_add_left (by
      calc
        _ = 2 * (r * symDim n p) := by ring
        _ ≤ _ := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ h)) _

theorem least_width (hn : 0 < n) (hp : 2 ≤ p) (ho : Odd p) :
    ∃ q, IsLeast {q | Possible n p q} q ∧
      p * symDim n p + n ≤ q ∧ q ≤ ceilingWidth n p ∧
      (2 ≤ n → ∀ r : ℕ, r*r ≤ n+p-1 → r*q ≤ (r+2)*(p*symDim n p)) := by
  classical
  have hh : ∃ q, Possible n p q := ⟨width n p,possible_affine hn hp ho⟩
  let m := Nat.find hh
  have hm : Possible n p m := Nat.find_spec hh
  have hl : IsLeast {q | Possible n p q} m := ⟨hm,fun _ h => Nat.find_min' hh h⟩
  have hu : m ≤ ceilingWidth n p :=
    le_min (hl.2 (possible_affine hn hp ho)) (hl.2 (possible_nonlinear hn hp ho))
  obtain ⟨H,hH,he⟩ := hm
  exact ⟨m,hl,section_bound hn hp hH he,hu,fun h r hr =>
    (Nat.mul_le_mul_left r hu).trans (comparison h ho.pos hr)⟩

theorem sqrt_width (hn : 2 ≤ n) (hp : 2 ≤ p) (ho : Odd p) :
    ∃ q, IsLeast {q | Possible n p q} q ∧
      p * symDim n p + n ≤ q ∧
      (n+p-1).sqrt * q ≤ ((n+p-1).sqrt+2)*(p*symDim n p) := by
  obtain ⟨q,hq,hl,_,hu⟩ := least_width (by omega : 0 < n) hp ho
  exact ⟨q,hq,hl,hu hn _ (Nat.sqrt_le _)⟩

end HigherOrderPDE.Waring.Bounds
