module

public import gromov.symbol
public import Mathlib.LinearAlgebra.BilinearMap

@[expose] public section

/-! A triangular proof of surjectivity in the X variables. It works even
when the value of the symmetric density has rank one. -/

set_option autoImplicit false
noncomputable section

open LinearMap
namespace Gromov.Jets

variable {n k q : ℕ}

lemma times_add_left (x y z : Scalar n ℝ) (a : MI n) :
    times (x+y) z a = times x z a + times y z a := by
  rw [times_symm, times_add, times_symm z x, times_symm z y]

lemma times_scale_left (c : ℝ) (x z : Scalar n ℝ) (a : MI n) :
    times (c • x) z a = c * times x z a := by
  rw [times_symm, times_scale, times_symm z x]

def fluxComponent (k : ℕ) (p : SymSlot n) (a : MI n) :
    Scalar n ℝ →ₗ[ℝ] Density n k →ₗ[ℝ] ℝ := by
  refine LinearMap.mk₂ ℝ (fun x e => component x e p a) ?_ ?_ ?_ ?_
  · intro x y e
    have d (i : Fin n) : delta i (x+y) = delta i x + delta i y := rfl
    simp only [component, d, times_add]
    ring
  · intro c x e
    have d (i : Fin n) : delta i (c • x) = c • delta i x := rfl
    simp only [component, d, times_scale, smul_eq_mul]
    ring
  · intro x e f
    simp only [component, extend_add, times_add_left]
    ring
  · intro c x e
    simp only [component, extend_scale, times_scale_left, smul_eq_mul]
    ring

/-- Scalar output F, reversed so the map component is the unknown. -/
def reverse (e : Density n k) : Scalar n ℝ →ₗ[ℝ] (Box n k → ℝ) :=
  LinearMap.pi fun a => ∑ p : SymSlot n, (fluxComponent k p (coord a)).flip e

theorem reverse_eval (e : Density n k) (X : Scalar n ℝ) (a : Box n k) :
    reverse e X a = ∑ p : SymSlot n, component X e p (coord a) := by
  unfold reverse
  rw [LinearMap.pi_apply, LinearMap.sum_apply]
  rfl

theorem lead_pair (e : Density n k) (he : valueMap n k e ≠ 0) :
    ∃ p : SymSlot n, valueMap n k e p ≠ 0 ∧
      ∀ t, valueMap n k e t ≠ 0 → toLex (pairIndex t) ≤ toLex (pairIndex p) := by
  classical
  let F := Finset.univ.filter fun p => valueMap n k e p ≠ 0
  have hn : F.Nonempty := by
    obtain ⟨p,hp⟩ := Function.ne_iff.mp he
    exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩⟩
  obtain ⟨p,hp,hm⟩ := F.exists_max_image (fun p => toLex (pairIndex p)) hn
  exact ⟨p, (Finset.mem_filter.mp hp).2, fun t ht =>
    hm t (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩)⟩

def pulse (p : SymSlot n) (b : Box n k) : Scalar n ℝ :=
  fun c => if c = coord b + pairIndex p then 1 else 0

lemma pulse_top (e : Density n k) (p t : SymSlot n) (a b : Box n k)
    (h : deg (coord a) ≤ deg (coord b)) :
    component (pulse p b) e t (coord a) =
      valueMap n k e t * pulse p b (coord a + pairIndex t) := by
  apply component_top
  intro c hc
  apply ite_eq_right
  intro eq
  rw [eq, deg_add, pair_degree] at hc
  omega

lemma pivot (e : Density n k) (p : SymSlot n) (a : Box n k) :
    reverse e (pulse p a) a = valueMap n k e p := by
  rw [reverse_eval, Finset.sum_eq_single_of_mem p (Finset.mem_univ _)]
  · rw [pulse_top _ _ _ _ _ le_rfl]
    simp [pulse]
  · intro t _ ht
    rw [pulse_top _ _ _ _ _ le_rfl]
    have hn : coord a + pairIndex t ≠ coord a + pairIndex p :=
      fun h => ht (pair_injective (add_left_cancel h))
    simp [pulse, hn]

lemma above_pivot (e : Density n k) (p : SymSlot n)
    (hp : ∀ t, valueMap n k e t ≠ 0 → toLex (pairIndex t) ≤ toLex (pairIndex p))
    (a b : Box n k) (h : deg (coord a) ≤ deg (coord b))
    (h' : deg (coord a) = deg (coord b) → toLex (coord a) < toLex (coord b)) :
    reverse e (pulse p b) a = 0 := by
  rw [reverse_eval]
  apply Finset.sum_eq_zero
  intro t _
  rw [pulse_top _ _ _ _ _ h]
  by_cases ht : valueMap n k e t = 0
  · rw [ht, zero_mul]
  have hn : coord a + pairIndex t ≠ coord b + pairIndex p := by
    intro eq
    have dg := congrArg deg eq
    rw [deg_add, deg_add, pair_degree, pair_degree] at dg
    have hlt := h' (by omega)
    have hne : toLex (coord a + pairIndex t) < toLex (coord b + pairIndex p) := by
      change toLex (coord a) + toLex (pairIndex t) < toLex (coord b) + toLex (pairIndex p)
      exact add_lt_add_of_lt_of_le hlt (hp t ht)
    exact hne.ne (congrArg toLex eq)
  simp [pulse, hn]

def pack (p : SymSlot n) : (Box n k → ℝ) →ₗ[ℝ] Scalar n ℝ :=
  Fintype.linearCombination ℝ (pulse p)

theorem reverse_onto (e : Density n k) (he : valueMap n k e ≠ 0) :
    Function.Surjective (reverse e) := by
  classical
  obtain ⟨p, hn, hp⟩ := lead_pair e he
  suffices Function.Injective ((reverse e).comp (pack (k := k) p)) by
    intro w
    obtain ⟨c,hc⟩ := LinearMap.injective_iff_surjective.mp this w
    exact ⟨pack p c, hc⟩
  apply (injective_iff_map_eq_zero _).mpr
  intro c hc
  by_contra hne
  let F := Finset.univ.filter fun a => c a ≠ 0
  have hF : F.Nonempty := by
    obtain ⟨a, ha⟩ := Function.ne_iff.mp hne
    exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩⟩
  obtain ⟨d,hd,hmin⟩ := F.exists_min_image (fun a => deg (coord a)) hF
  let G := F.filter fun a => deg (coord a) = deg (coord d)
  obtain ⟨a,ha,hle⟩ := G.exists_min_image (fun a => toLex (coord a))
    ⟨d, Finset.mem_filter.mpr ⟨hd, rfl⟩⟩
  obtain ⟨haF, had⟩ := Finset.mem_filter.mp ha
  have h := congrFun hc a
  change reverse e (pack p c) a = 0 at h
  simp only [pack, Fintype.linearCombination_apply, map_sum, map_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
  rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _)] at h
  · rw [pivot] at h
    exact (mul_ne_zero (Finset.mem_filter.mp haF).2 hn) h
  · intro b _ hba
    by_cases hz : c b = 0
    · rw [hz, zero_mul]
    have hb : b ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩
    have bd : deg (coord a) ≤ deg (coord b) := had.trans_le (hmin b hb)
    have bl : deg (coord a) = deg (coord b) → toLex (coord a) < toLex (coord b) := by
      intro eq
      have hbG : b ∈ G := Finset.mem_filter.mpr ⟨hb, eq.symm.trans had⟩
      exact lt_of_le_of_ne (hle b hbG) fun h => hba (coord_injective (toLex.injective h.symm))
    rw [above_pivot e p hp a b bd bl, mul_zero]

end Gromov.Jets
end
