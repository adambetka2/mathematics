module

public import gromov.curved.coupled.line
public import gromov.curved.pencil.limit

@[expose] public section

/-! The coupled test descends through a valuation ring. The two coefficient blocks scale together, independently of the state. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Coupled

open Mixed
variable {K : Type} [Field K] [CharZero K] {v : State K}

open IsLocalRing
open Gromov.Curved.Conormal.Pencil (Red)
variable {B T : Block K} {V : ValuationSubring K}
omit [CharZero K]

lemma scale_step (s t : K) (i : H) :
    step (s • B) (s • T) i (t • v) = (s*t) • step B T i v := by
  funext k
  rcases k with ⟨_|_,j,l⟩ <;>
    simp only [step,transport,Mixed.change,axial,Pi.smul_apply,smul_eq_mul] <;> ring

lemma scale_see (s : K) (h : see v = 0) : see (s • v) = 0 := by
  simp only [see,Pi.smul_apply,smul_eq_mul,← mul_add]
  exact mul_eq_zero_of_right _ h

theorem scale (s t : K) (h : Hidden B T v) : Hidden (s • B) (s • T) (t • v) := by
  obtain ⟨hs,h0,h1,h2,h3⟩ := h
  refine ⟨fun i j => congrArg (t • ·) (hs i j),scale_see t h0,fun i => ?_,
    fun i j => ?_,fun i j k => ?_⟩
  · rw [scale_step]; exact scale_see _ (h1 i)
  · rw [scale_step,scale_step]; exact scale_see _ (h2 i j)
  rw [scale_step,scale_step,scale_step]; exact scale_see _ (h3 i j k)

variable {D U : Block (ResidueField V)} {w : State (ResidueField V)}

lemma step_red (hb : ∀ i j, Red V (B i j) (D i j)) (ht : ∀ i j, Red V (T i j) (U i j))
    (hv : ∀ j, Red V (v j) (w j)) (i : H) (j : At) :
    Red V (step B T i v j) (step D U i w j) := by
  rcases j with ⟨_|_,l,k⟩
  · exact (((((hb _ _).sub (hb _ _)).mul (hv _))).add
      (((ht _ _).mul (hv _)).sub ((ht _ _).mul (hv _)))).add
        (((hb _ _).mul (hv _)).sub ((hb _ _).mul (hv _)))
  exact (((hb _ _).mul (hv _)).sub ((hb _ _).mul (hv _))).add
    (((hb _ _).mul (hv _)).sub ((hb _ _).mul (hv _)))

lemma down_see (hv : ∀ j, Red V (v j) (w j)) (he : see v = 0) : see w = 0 :=
  (((hv _).add (hv _)).add (hv _)).zero he

theorem down (h : Hidden B T v) (hb : ∀ i j, Red V (B i j) (D i j))
    (ht : ∀ i j, Red V (T i j) (U i j)) (hv : ∀ j, Red V (v j) (w j)) :
    Hidden D U w := by
  obtain ⟨hs,h0,h1,h2,h3⟩ := h
  exact ⟨fun i j => sub_eq_zero.mp (((hv (true,i,j)).sub (hv (true,j,i))).zero
      (sub_eq_zero.mpr (hs i j))),down_see hv h0,
    fun i => down_see (step_red hb ht hv i) (h1 i),
    fun i j => down_see (step_red hb ht (step_red hb ht hv j) i) (h2 i j),
    fun i j k => down_see (step_red hb ht (step_red hb ht
      (step_red hb ht hv k) j) i) (h3 i j k)⟩

end Gromov.Curved.Conormal.Coupled
end
