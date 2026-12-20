module

public import higher_order_pde.waring.bounds.orthogonal

@[expose] public section

/-! Each nonzero group separated by its degree k powers has one
more independent full direction than vertical directions. Summing over
groups gives a rank cost without knowing how many groups there are. -/

set_option autoImplicit false
noncomputable section

namespace HigherOrderPDE.Waring.Bounds
open Finset Module

variable {ι X Y : Type} {b : ι → Y → ℝ} {u : ι → X → ℝ} {t : Finset ι} {k : ℕ}

def Essential (u : ι → X → ℝ) (p : ℕ) (t : Finset ι) :=
  ∀ s ⊆ t, s.Nonempty → ∃ x, ∑ i ∈ s, u i x ^ p ≠ 0

lemma Essential.ne (h : Essential u k t) (i : ι) (hi : i ∈ t) (hk : k ≠ 0) : u i ≠ 0 := by
  obtain ⟨x,hx⟩ := h {i} (singleton_subset_iff.mpr hi) (singleton_nonempty i)
  intro he
  simp [he,zero_pow hk] at hx

lemma Essential.of_subset (h : Essential u k t) {s : Finset ι} (hs : s ⊆ t) : Essential u k s :=
  fun a ha => h a (ha.trans hs)

lemma restriction_lt (lift : Y → X) (hb : ∀ i y, b i y = u i (lift y))
    {z : X → ℝ} (hz : z ∈ hull u t) (hz₀ : z ≠ 0) (hn : ∀ y, z (lift y) = 0) :
    rk b t < rk u t := by
  let L := LinearMap.funLeft ℝ ℝ lift
  let T := L.comp (hull u t).subtype
  have he : LinearMap.range T = hull b t := by
    change LinearMap.range (L.comp (hull u t).subtype) = _
    rw [LinearMap.range_comp,Submodule.range_subtype,hull,Submodule.map_span,Set.image_image]
    have hh : (fun i => L (u i)) = b := by funext i y; exact (hb i y).symm
    rw [hh]
    rfl
  have hk : finrank ℝ (LinearMap.ker T) ≠ 0 := by
    intro h
    have hh : (⟨z,hz⟩ : hull u t) ∈ LinearMap.ker T :=
      LinearMap.mem_ker.mpr (funext hn)
    rw [Submodule.finrank_eq_zero.mp h] at hh
    exact hz₀ (congrArg Subtype.val (show (⟨z,hz⟩ : hull u t) = 0 from hh))
  have hd := T.finrank_range_add_finrank_ker
  rw [he] at hd
  unfold rk
  omega

lemma Orth.strict (h : Orth b (powers u k) t)
    (lift : Y → X) (hb : ∀ i y, b i y = u i (lift y))
    (ht : ∃ x, ∑ i ∈ t, u i x ^ (k+1) ≠ 0) :
    rk b t < rk u t := by
  obtain ⟨x,hx⟩ := ht
  let z := ∑ i ∈ t, u i x ^ k • u i
  have hz : z ∈ hull u t := Submodule.sum_mem _ (fun i hi =>
    Submodule.smul_mem _ _ (member u hi))
  apply restriction_lt lift hb hz
  · intro he
    have hh := congrFun he x
    simp only [z,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,← pow_succ,Pi.zero_apply] at hh
    exact hx hh
  · intro y
    have hh := congrFun (h.symm x) y
    simpa only [z,powers,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,hb] using hh

variable [Add X] [SMul ℝ X]

theorem rank_cost (lin : ∀ i (x y : X) (r : ℝ), u i (x + r • y) = u i x + r * u i y)
    (lift : Y → X) (hb : ∀ i y, b i y = u i (lift y)) (hk : 0 < k)
    (he : Essential u (k+1) t) (h : Orth b (powers u k) t) :
    k * rk b t + rk u t ≤ t.card := by
  classical
  induction t using Finset.strongInductionOn with
  | _ t ih =>
    by_cases hn : t.Nonempty
    · by_cases hc : Linked (powers u k) t
      · have h₁ := h.strict lift hb (he t (Subset.refl _) hn)
        have h₂ := power_bound lin hn (fun i hi => he.ne i hi (by omega)) k hk hc
        have h₃ := h.bound
        cases k with
        | zero => omega
        | succ k =>
          have hv := Nat.mul_le_mul_left k (show rk b t + 1 ≤ rk u t from h₁)
          rw [Nat.mul_add,Nat.mul_one] at hv
          rw [Nat.succ_mul] at h₂ ⊢
          omega
      unfold Linked at hc
      push Not at hc
      obtain ⟨s,hs,hn',hm⟩ := hc
      obtain ⟨hl,hr⟩ := h.separate hs.1 hm
      have h₁ := ih s hs (he.of_subset hs.1) hl
      have h₂ := ih _ (sdiff_ssubset hs.1 hn') (he.of_subset sdiff_subset) hr
      have h₃ := rk_subadd u s (t \ s)
      have h₄ := rk_subadd b s (t \ s)
      rw [union_sdiff_of_subset hs.1] at h₃ h₄
      have h₅ := Nat.mul_le_mul_left k h₄
      rw [Nat.mul_add] at h₅
      rw [card_sdiff_of_subset hs.1] at h₂
      have := card_le_card hs.1
      omega
    · rw [not_nonempty_iff_eq_empty.mp hn]
      simp [rk,hull_empty]

theorem rank_of_injection {D : Type} [AddCommGroup D] [Module ℝ D]
    (l : ι → D →ₗ[ℝ] ℝ) (s : Finset ι)
    (h : ∀ x : D, (∀ i ∈ s, l i x = 0) → x = 0) :
    finrank ℝ D ≤ rk (fun i => ⇑(l i)) s := by
  classical
  let u := fun i => ⇑(l i)
  obtain ⟨j,_,he,_,hr⟩ := subset_basis u s
  let T := LinearMap.pi (fun i : j => l i.val)
  have ht : Function.Injective T := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    apply h x
    intro i hi
    have hm := member u hi
    rw [he] at hm
    obtain ⟨a,ha⟩ := hull_sum u hm
    have hz (k : ι) (hk : k ∈ j) : u k x = 0 := congrFun hx ⟨k,hk⟩
    change u i x = 0
    rw [← ha,Finset.sum_apply]
    exact sum_eq_zero fun k hk => by simp [hz k hk]
  have hh := LinearMap.finrank_le_finrank_of_injective ht
  rw [finrank_pi,Fintype.card_coe] at hh
  exact hh.trans_eq hr.symm

end HigherOrderPDE.Waring.Bounds
