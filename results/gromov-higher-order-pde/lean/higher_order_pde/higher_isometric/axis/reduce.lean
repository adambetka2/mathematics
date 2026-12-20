module

public import higher_order_pde.higher_isometric.axis.clear_result

@[expose] public section

/-! At the top surviving power a first divergence becomes one contraction,
and a second divergence becomes two contractions. The exact factors are
k+1 and (k+2)(k+1). -/

set_option autoImplicit false
noncomputable section

open scoped BigOperators
open MvPolynomial Gromov Gromov.Jets Gromov.Universal Gromov.TwoJet
open Gromov.Curved.Poly Gromov.Curved.Descent
open HigherOrderPDE HigherOrderPDE.Engine HigherOrderPDE.Waring
open HigherOrderPDE.HigherIsometric

namespace HigherOrderPDE.HigherIsometric.Axis

variable {n q d k : ℕ} {f : RingX n q} {S : Submodule (RingX n q) (W n q)}

lemma cancel_nat {c : ℕ} (hc : 0 < c) {w : W n q}
    (h : (c : RingX n q) • w ∈ S) : w ∈ S := by
  have hh := S.smul_mem (MvPolynomial.C ((c : ℝ)⁻¹)) h
  rw [smul_smul,← map_natCast (MvPolynomial.C : ℝ →+* RingX n q),← map_mul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hc.ne'),map_one,one_smul] at hh
  exact hh

def df (f : RingX n q) := fun i => rationalTotal q i f

lemma reduce4 (hs : differential S) (h : Together S f (k+1)) (t : SymSlotP n 3) :
    ∑ j, quartic (df f) t j • (f^k • unknown n q j) ∈ S := by
  rw [quartic_action]
  apply cancel_nat (Nat.succ_pos k)
  have he : f^(k+1) • div (A4 n q) t +
      (↑(k+1 : ℕ) : RingX n q) •
      (∑ i, ((times t i : RingX n q) * df f i) • (f^k • unknown n q (c4 t i))) ∈ S := by
    rw [div,Finset.smul_sum,Finset.smul_sum,← Finset.sum_add_distrib]
    apply S.sum_mem
    intro i _
    have ht := S.smul_mem (times t i : RingX n q) (at_first hs (h (c4 t i)) i)
    rw [smul_add,smul_comm _ (f^(k+1)),Nat.cast_smul_eq_nsmul,smul_smul,
        mul_left_comm] at ht
    rw [smul_smul (↑(k+1 : ℕ) : RingX n q)]
    exact ht
  exact (S.add_mem_iff_right (div4_lower h t)).mp he

lemma reduce3 (hs : differential S) (h : Together S f (k+1)) (t : SymSlotP n 1) :
    ∑ j, cubic (df f) t j • (f^k • unknown n q j) ∈ S := by
  rw [cubic_action]
  apply cancel_nat (Nat.mul_pos (Nat.succ_pos (k+1)) (Nat.succ_pos k))
  rw [Nat.cast_mul]
  let c := (↑(k+2 : ℕ) * ↑(k+1 : ℕ) : RingX n q)
  have he : f^(k+2) • div (div (A3 n q)) t - c •
      (∑ i, ∑ j, ((twice t i j : RingX n q) * (df f i * df f j)) •
        (f^k • unknown n q (c3 t i j))) ∈ S := by
    rw [div3_sum,Finset.smul_sum,Finset.smul_sum,← Finset.sum_sub_distrib]
    apply S.sum_mem
    intro i _
    rw [Finset.smul_sum,Finset.smul_sum,← Finset.sum_sub_distrib]
    apply S.sum_mem
    intro j _
    have ht := S.smul_mem (twice t i j : RingX n q) (at_second hs (h (c3 t i j)) i j)
    rw [smul_sub,smul_comm _ (f^(k+2)),Nat.cast_smul_eq_nsmul,smul_smul,
        mul_left_comm] at ht
    rw [smul_smul c]
    exact ht
  simpa only [sub_sub_cancel] using S.sub_mem (div3_lower h hs t) he

end HigherOrderPDE.HigherIsometric.Axis
