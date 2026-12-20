module

public import gromov.curved.torsion.net

@[expose] public section

/-! A sum of two decomposable alternating forms in dimension six has a nonzero kernel. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Torsion

open Quadratic SymbolPair
variable {K : Type} [Field K] [CharZero K] {Ω : Form K}

open LinearMap Module

omit [CharZero K] in
lemma four_rows (f : Fin 4 → I → K) :
    ∃ v : I → K, v ≠ 0 ∧ ∀ i, ∑ j, f i j * v j = 0 := by
  let L : (I → K) →ₗ[K] (Fin 4 → K) := Matrix.mulVecLin f
  have hi : ¬ Function.Injective L := by
    intro hi
    have hh := finrank_le_finrank_of_injective hi
    simp [I] at hh
  rw [injective_iff_map_eq_zero] at hi
  push Not at hi
  obtain ⟨v,hv,hn⟩ := hi
  exact ⟨v,hn,fun i => congrFun hv i⟩

omit [CharZero K] in
lemma wedge_rank {d : K} (hd : d ≠ 0) (a b c e : I → K)
    (h : ∀ i j, d * Ω i j =
      (a i * c j + b i * e j) - (a j * c i + b j * e i)) : Degenerate Ω := by
  obtain ⟨v,hv,hz⟩ := four_rows ![a,b,c,e]
  refine ⟨v,hv,fun i => mul_left_cancel₀ hd ?_⟩
  have ha : ∑ j, a j * v j = 0 := hz 0
  have hb : ∑ j, b j * v j = 0 := hz 1
  have hc : ∑ j, c j * v j = 0 := hz 2
  have he : ∑ j, e j * v j = 0 := hz 3
  calc d * ∑ j, Ω i j * v j
    _ = a i * (∑ j, c j * v j) + b i * (∑ j, e j * v j) -
        (c i * (∑ j, a j * v j) + e i * (∑ j, b j * v j)) := by
      simp only [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [← mul_assoc,h]; ring
    _ = d * 0 := by simp [ha,hb,hc,he]

end Gromov.Curved.Conormal.Torsion
end
