module

public import gromov.curved.syzygy.principal

@[expose] public section

/-! Above the strict threshold there is always a nonzero polynomial scalar relation of bounded order. It may lose its symbol upon specialization. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Syzygy

open Gromov.Jets Ambient Ambient.Graded Adjoint Descent MvPolynomial
open Gromov.Jets.RealChart
variable {n q : ℕ} {P : Ideal (Pol n q)}
    {t : Universal.Index n q} {a : MI n} {v : Row n q}


open Symbol
variable {k : ℕ}

def address (i : Rows n q k) : Universal.Index n q := (i.1,Jets.coord i.2)

lemma embedded : Function.Injective (address (n := n) (q := q) (k := k)) :=
  by
    intro i j h
    have e₁ := congrArg Prod.fst h
    have e₂ := congrArg Prod.snd h
    exact Prod.ext e₁ (coord_injective e₂)

lemma matrix :
    ∃ B : Rows n q k → Cols n k → Pol n q, ∀ i,
      jetRow (address i) = ∑ t, B i t • units q t.1 (Jets.coord t.2) := by
  choose v hv he using fun i : Rows n q k => expansion (address i)
  choose b _ hb using fun i : Rows n q k => Low.collect (a := i.2) (hv i)
  refine ⟨fun i t => top Ambient.coord i t + b i t,fun i => ?_⟩
  simp only [add_smul,Finset.sum_add_distrib,decode,hb,he]
  rfl

lemma exact_relation {ι κ : Type} [Fintype ι] [Fintype κ]
    (hl : Fintype.card κ < Fintype.card ι)
    (B : ι → κ → Pol n q) :
    ∃ u : ι → Pol n q, u ≠ 0 ∧ ∀ j, ∑ i, u i * B i j = 0 := by
  let K := FractionRing (Pol n q)
  let p := algebraMap (Pol n q) K
  have hp := IsFractionRing.injective (Pol n q) K
  have hh (v : K) : ∃ d a, p d ≠ 0 ∧ p a = p d * v := by
    obtain ⟨a,d,hd,rfl⟩ := IsFractionRing.div_surjective (Pol n q) v
    have hn : p d ≠ 0 := (map_ne_zero_iff p hp).mpr (nonZeroDivisors.ne_zero hd)
    exact ⟨d,a,hn,(mul_div_cancel₀ _ hn).symm⟩
  obtain ⟨c,hc,he⟩ := dependence hl (fun i j => p (B i j))
  obtain ⟨d,hd,u,hu⟩ := Descent.clear p hh c
  rw [RingHom.mem_ker] at hd
  refine ⟨u,fun h => hc ?_,fun j => hp ?_⟩
  · funext i
    exact (mul_eq_zero.mp ((hu i).symm.trans (by simp [h]))).resolve_left hd
  change p _ = p 0
  simp only [map_sum,map_mul,hu,mul_assoc,← Finset.mul_sum,he,mul_zero,map_zero]

theorem boxed (hq : slots n < q) :
    ∃ u : Rows n q (side n) → Pol n q, u ≠ 0 ∧
      ∑ i, u i • jetRow (address i) = 0 := by
  obtain ⟨B,hB⟩ := matrix (n := n) (q := q) (k := side n)
  obtain ⟨u,hu,h⟩ := exact_relation (gap hq) B
  refine ⟨u,hu,?_⟩
  simp only [hB,Finset.smul_sum,← mul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul,h,zero_smul,Finset.sum_const_zero]

theorem exists_relation (hq : slots n < q) :
    ∃ (T : Finset (Universal.Index n q)) (c : Universal.Index n q → Pol n q) (t : Universal.Index n q),
      Relation T c ∧ t ∈ T ∧ c t ≠ 0 ∧ BoundedBy T (deg t.2) ∧
      (∀ j ∈ T, ∀ i, j.2 i < side n) := by
  classical
  obtain ⟨u,hu,h⟩ := boxed hq
  let v := address (n := n) (q := q) (k := side n)
  have hi : Function.Injective v := embedded
  let c := Function.extend v u 0
  have hc (i) : c (v i) = u i := hi.extend_apply _ _ _
  let B := Finset.univ.filter (fun i => u i ≠ 0)
  obtain ⟨i,hi'⟩ := Function.ne_iff.mp hu
  obtain ⟨j,hj,hmax⟩ := B.exists_max_image (fun l => deg (v l).2)
    ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi'⟩⟩
  refine ⟨B.image v,c,v j,?_,Finset.mem_image_of_mem v hj,?_,?_,?_⟩
  · rw [Relation,Finset.sum_image hi.injOn]
    simp_rw [hc]
    rw [Finset.sum_subset (show B ⊆ Finset.univ from Finset.subset_univ _) ?_]
    · exact h
    intro l hl hne
    have hh : u l = 0 := by by_contra hn; exact hne (Finset.mem_filter.mpr ⟨hl,hn⟩)
    rw [hh,zero_smul]
  · rw [hc]
    exact (Finset.mem_filter.mp hj).2
  · intro l hl
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hl
    exact hmax k hk
  intro l hl
  obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hl
  exact fun i => (k.2 i).isLt

end Gromov.Curved.Conormal.Syzygy
end
