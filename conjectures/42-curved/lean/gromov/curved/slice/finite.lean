module

public import gromov.curved.slice.observer

@[expose] public section

/-! A finite coefficient functional is determined by its values on individual monomials. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Slice
open MvPowerSeries

variable {σ K : Type} [Field K] [CharZero K] [Fintype σ] [DecidableEq σ]

def partSum (E : Finset (Power σ)) (F : Series σ K) : Series σ K :=
  ∑ a : E, coeff a.val F • monomial a.val (1:K)

omit [Fintype σ] [CharZero K] [DecidableEq σ] in
lemma partSum_on (E : Finset (Power σ)) (F : Series σ K) {a} (ha : a ∈ E) :
    coeff a (partSum E F) = coeff a F := by
  rw [partSum,map_sum,Finset.sum_eq_single_of_mem (⟨a,ha⟩ : E) (Finset.mem_univ _)]
  · simp
  intro b _ hb
  have hn : a ≠ b.val := fun h => hb (Subtype.ext h.symm)
  simp [coeff_monomial_ne hn]

def read {E : Finset (Power σ)} (c : E → K) : Probe σ K :=
  ∑ a : E, c a • coeff a.val

omit [Fintype σ] [DecidableEq σ] [CharZero K] in
lemma read_apply {E : Finset (Power σ)} (c : E → K) (F : Series σ K) :
    read c F = ∑ a : E, c a * coeff a.val F := by simp [read,LinearMap.sum_apply]

omit [Fintype σ] [CharZero K] [DecidableEq σ] in
lemma read_one {E : Finset (Power σ)} (c : E → K) (a : E) :
    read c (monomial a.val 1) = c a := by
  rw [read_apply,Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
  · simp
  intro b _ hb
  have hn : b.val ≠ a.val := fun h => hb (Subtype.ext h)
  simp [coeff_monomial_ne hn]

omit [Fintype σ] [CharZero K] [DecidableEq σ] in
lemma Short.write {B : Probe σ K} (h : Short B) :
    ∃ (E : Finset (Power σ)) (c : E → K), read c = B := by
  obtain ⟨E,hE⟩ := h
  refine ⟨E,fun a => B (monomial a.val 1),?_⟩
  apply LinearMap.ext
  intro F
  have he := hE (partSum E F - F) (fun a ha => by rw [map_sub,partSum_on _ _ ha,sub_self])
  rw [map_sub,sub_eq_zero] at he
  rw [read_apply,← he,partSum,map_sum]
  exact Finset.sum_congr rfl fun _ _ => by rw [map_smul,smul_eq_mul,mul_comm]

omit [Fintype σ] [CharZero K] in
lemma read_ideal {E : Finset (Power σ)} {c : E → K} {J : Set (Series σ K)}
    (h : ∀ F ∈ J, ∀ b : Power σ, read c (F * monomial b 1) = 0)
    (F : Series σ K) (hf : F ∈ Ideal.span J) : read c F = 0 := by
  suffices ∀ G, read c (F * G) = 0 from by simpa using this 1
  induction hf using Submodule.span_induction with
  | mem f hf =>
    intro G
    have hz : read c (f * (G - partSum (lower E) G)) = 0 := by
      rw [read_apply]
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [lower_mul E _ _ (fun b hb => by rw [map_sub,partSum_on _ _ hb,sub_self]) _ a.property,
        mul_zero]
    rw [mul_sub,map_sub,sub_eq_zero] at hz
    rw [hz,partSum,Finset.mul_sum,map_sum]
    exact Finset.sum_eq_zero fun a _ => by rw [mul_smul_comm,map_smul,h f hf,smul_zero]
  | zero => intro G; simp
  | add y z _ _ h₁ h₂ => intro G; rw [add_mul,map_add,h₁,h₂,add_zero]
  | smul a z _ ih => intro G; rw [smul_eq_mul,mul_comm a,mul_assoc]; exact ih _

end Gromov.Curved.Conormal.Slice
end
