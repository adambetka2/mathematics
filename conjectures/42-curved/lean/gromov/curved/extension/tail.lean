module

public import gromov.curved.extension.krull

@[expose] public section

/-! An ideal stable under all but finitely many variable derivatives comes
from the remaining variables. The proof strips a monomial at a time
using the operator `X i * pderiv i`. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Extension
open Gromov.Jets Ambient MvPolynomial

variable {n q : ℕ} {S : Type} [CommRing S]

variable {ι : Type} {A : Finset ι}

theorem euler_coeff (f : MvPolynomial ι S) (i : ι) (m : ι →₀ ℕ) :
    (X i * pderiv i f).coeff m = f.coeff m * (m i : S) := by
  classical
  rw [coeff_X_mul']
  split
  · rename_i h
    have hu : Finsupp.single i 1 ≤ m :=
      Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp h))
    rw [coeff_pderiv,tsub_add_cancel_of_le hu]
    have ht : (m - Finsupp.single i 1 : ι →₀ ℕ) i + 1 = m i := by
      simpa using congrArg (fun a : ι →₀ ℕ => a i) (tsub_add_cancel_of_le hu)
    rw [← Nat.cast_one (R := S),← Nat.cast_add,ht]
  · rename_i h
    simp [Finsupp.notMem_support_iff.mp h]

theorem lower (f : MvPolynomial ι S) (i : ι) (h : pderiv i f ≠ 0) :
    (pderiv i f).totalDegree < f.totalDegree := by
  obtain ⟨b,hb,he⟩ := (pderiv i f).support.exists_mem_eq_sup (support_nonempty.mpr h)
    (fun m => m.sum fun _ e => e)
  have he' : b + Finsupp.single i 1 ∈ f.support := by
    rw [mem_support_iff,coeff_pderiv] at hb
    exact mem_support_iff.mpr (left_ne_zero_of_mul hb)
  have hd := le_totalDegree he'
  rw [Finsupp.sum_add_index' (by simp) (by simp), Finsupp.sum_single_index (by simp)] at hd
  rw [totalDegree,he]
  exact hd

variable [Algebra ℚ S]

theorem erase_term (f : MvPolynomial ι S) (i : ι) (hi : i ∈ f.vars) :
    ∃ c : S, (f - C c * (X i * pderiv i f)).support ⊂ f.support := by
  obtain ⟨m,hm,hm'⟩ := (mem_vars_iff_mem_support i).mp hi
  let c := algebraMap ℚ S (m i : ℚ)⁻¹
  have hc : c * (m i : S) = 1 := by
    have h : (m i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Finsupp.mem_support_iff.mp hm')
    simpa [map_mul,c] using congrArg (algebraMap ℚ S) (inv_mul_cancel₀ h)
  refine ⟨c,fun a ha => ?_,fun h => ?_⟩
  · rw [mem_support_iff,AddMonoidAlgebra.coeff_sub,sub_apply,coeff_C_mul,euler_coeff] at ha
    rw [mem_support_iff]
    intro hz
    exact ha (by simp [hz])
  · have hn := mem_support_iff.mp (h hm)
    rw [AddMonoidAlgebra.coeff_sub,sub_apply,coeff_C_mul,euler_coeff,mul_left_comm c,hc,mul_one,sub_self] at hn
    exact hn rfl

theorem from_finite_variables (Y : Ideal (MvPolynomial ι S))
    (h : ∀ i ∉ A, ∀ f ∈ Y, pderiv i f ∈ Y) :
    Y = Ideal.map (includeVars A) (Ideal.comap (includeVars A) Y) := by
  apply le_antisymm _ (Ideal.map_le_iff_le_comap.mpr le_rfl)
  let Z := Ideal.map (includeVars A) (Ideal.comap (includeVars A) Y)
  suffices hh : ∀ d : ℕ, ∀ f ∈ Y, f.totalDegree < d → f ∈ Z from
    fun f hf => hh _ _ hf (Nat.lt_succ_self _)
  intro d
  induction d with
  | zero => intro f _ hd; omega
  | succ d ih =>
    suffices hsize : ∀ m : ℕ, ∀ f ∈ Y, f.totalDegree < d+1 → f.support.card < m → f ∈ Z from
      fun f hf hd => hsize _ _ hf hd (Nat.lt_succ_self _)
    intro m
    induction m with
    | zero => intro f _ _ hm; omega
    | succ m hm =>
      intro f hf hd hs
      by_cases hl : f.vars ⊆ A
      · obtain ⟨g,rfl⟩ := include_of_support f A hl
        exact Ideal.mem_map_of_mem (includeVars A) (show g ∈ Ideal.comap (includeVars A) Y from hf)
      obtain ⟨i,hi,ha⟩ := Finset.not_subset.mp hl
      have hy := h i ha f hf
      have hz : pderiv i f ∈ Z := by
        by_cases he : pderiv i f = 0
        · rw [he]; exact Z.zero_mem
        exact ih _ hy (by have := lower f i he; omega)
      obtain ⟨c,hc⟩ := erase_term f i hi
      have hsub := hm _ (Y.sub_mem hf (Y.mul_mem_left (C c) (Y.mul_mem_left (X i) hy)))
        (lt_of_le_of_lt (totalDegree_le_of_support_subset hc.1) hd)
        (by have := Finset.card_lt_card hc; omega)
      exact (Z.sub_mem_iff_left (Z.mul_mem_left _ (Z.mul_mem_left _ hz))).mp hsub

theorem fg_of_tail [IsNoetherianRing S] (Y : Ideal (MvPolynomial ι S))
    (h : ∀ i ∉ A, ∀ f ∈ Y, pderiv i f ∈ Y) : Y.FG := by
  have hf : (Ideal.comap (includeVars A) Y).FG := IsNoetherian.noetherian _
  rw [from_finite_variables Y h]
  exact hf.map _

theorem finite_height_of_tail [IsNoetherianRing S] (Y : Ideal (MvPolynomial ι S))
    (hy : Y.IsPrime) (h : ∀ i ∉ A, ∀ f ∈ Y, pderiv i f ∈ Y) : Y.height ≠ ⊤ :=
  finite_height_of_fg Y hy (fg_of_tail Y h)

end Gromov.Curved.Conormal.Extension
