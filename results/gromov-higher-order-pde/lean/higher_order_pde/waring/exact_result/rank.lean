module

public import higher_order_pde.waring.exact_result.weighted

@[expose] public section

/-! A block Hankel rank obstruction. Pair the two families of powers against
themselves with the signed weights. Below the block antidiagonal each
pairing vanishes. On the antidiagonal the mixed entry is nonzero. -/

set_option autoImplicit false
noncomputable section

namespace HigherOrderPDE.Waring.Exact.Lower
open Finset Filter Topology
open scoped ContDiff
open Gromov.Targets

variable {n p q : ℕ}

def blocks (p : ℕ) (u c : R q) : R p × R p →ₗ[ℝ] R q where
  toFun a i := ∑ j : Fin p, (a.1 j + u i * a.2 j) * c i ^ j.val
  map_add' a b := by
    funext i
    simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    ring
  map_smul' t a := by
    funext i
    simp only [Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
    apply sum_congr rfl
    intro j _
    ring

variable {w u c : R q} {K : ℝ}

theorem blocks_pair {a : R p × R p} (ha : blocks p u c a = 0)
    (w : R q) (j : ℕ) (r s : ℝ) :
    ∑ k : Fin p,
      (r * a.1 k * (∑ i, w i * c i ^ (j+k.val)) +
       (r * a.2 k + s * a.1 k) * (∑ i, w i * u i * c i ^ (j+k.val)) +
       s * a.2 k * (∑ i, w i * u i^2 * c i ^ (j+k.val))) = 0 := by
  calc
    _ = ∑ i, w i * (r + u i * s) * c i ^ j * blocks p u c a i := by
      simp only [blocks,LinearMap.coe_mk,AddHom.coe_mk,mul_sum,← sum_add_distrib]
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro k _
      rw [pow_add]
      ring
    _ = 0 := by simp [ha]

theorem LineIdentity.rank_step (h : LineIdentity p w u c K) {a : R p × R p}
    (ha : blocks p u c a = 0) (k : Fin p)
    (ih : ∀ l : Fin p, k.val < l.val → a.1 l = 0 ∧ a.2 l = 0) :
    a.1 k = 0 ∧ a.2 k = 0 := by
  let j := p-1-k.val
  have hj : j+k.val+1 = p := by unfold j; omega
  have ht (r s : ℝ) :
      (r * a.2 k + s * a.1 k) * (↑p : ℝ)⁻¹ +
       s * a.2 k * (∑ i, w i * u i^2 * c i ^ (j+k.val)) = 0 := by
    have hh := blocks_pair ha w j r s
    rw [sum_eq_single k] at hh
    · simpa only [h.zero _ (show j+k.val < p by omega),h.one _ (show j+k.val < p by omega),
        hj,ite_true,mul_zero,zero_add] using hh
    · intro l _ hl
      rcases lt_or_gt_of_ne (show l.val ≠ k.val from mt Fin.ext hl) with hlt | hgt
      · have hb : j+l.val+1 < p := by omega
        rw [h.zero _ (by omega),h.one _ (by omega),ite_eq_right hb.ne,h.two _ hb]
        ring
      · obtain ⟨hl1,hl2⟩ := ih l hgt
        rw [hl1,hl2]
        ring
    · simp
  have hp : (↑p : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (by omega))
  have h2 : a.2 k = 0 := (mul_eq_zero.mp (show a.2 k * (↑p : ℝ)⁻¹ = 0 by
    simpa using ht 1 0)).resolve_right hp
  have h1 : a.1 k = 0 := (mul_eq_zero.mp (show a.1 k * (↑p : ℝ)⁻¹ = 0 by
    simpa [h2] using ht 0 1)).resolve_right hp
  exact ⟨h1,h2⟩

theorem LineIdentity.rank (h : LineIdentity p w u c K) : Function.Injective (blocks p u c) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro a ha
  have hz (m : ℕ) (hm : m ≤ p) : ∀ l : Fin p, m ≤ l.val → a.1 l = 0 ∧ a.2 l = 0 := by
    induction hm using Nat.decreasingInduction with
    | self => intro l hl; omega
    | of_succ k hk ih =>
      intro l hl
      exact h.rank_step ha l (fun t ht => ih t (by omega))
  exact Prod.ext (funext fun l => (hz 0 (Nat.zero_le p) l (Nat.zero_le _)).1)
    (funext fun l => (hz 0 (Nat.zero_le p) l (Nat.zero_le _)).2)

theorem LineIdentity.bound (h : LineIdentity p w u c K) : 2 * p ≤ q := by
  have hh := LinearMap.finrank_le_finrank_of_injective h.rank
  simpa only [R,Module.finrank_prod,Module.finrank_pi,Fintype.card_fin,two_mul] using hh

end HigherOrderPDE.Waring.Exact.Lower
