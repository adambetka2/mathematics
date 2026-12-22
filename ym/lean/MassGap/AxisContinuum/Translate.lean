module

public import MassGap.AxisContinuum.Word

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology Gromov.Physics
open YMMassGap.ContinuumTarget

namespace YMMassGap.AxisContinuum

def along (n : ℕ) : Fin n → X := fun _ => -eVec 1

theorem directional {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : SchwartzMap E ℂ) (z v : E) :
    HasDerivAt (fun t : ℝ => f (z + t • v)) (fderiv ℝ f z v) 0 := by
  have he : HasDerivAt (fun t : ℝ => z + t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add z
  simpa only [zero_smul,add_zero,Function.comp_def] using
    f.differentiableAt.hasFDerivAt.comp_hasDerivAt 0 he

theorem tensor_derivative {n : ℕ} (f : Fin n → Test)
    (K : SchwartzMap (Fin n → X) ℂ) (hk : ∀ z, K z = ∏ i, f i (z i))
    (z : Fin n → X) : fderiv ℝ K z (along n) = ∑ i, ∏ j, slot f i j (z j) := by
  have hf (i : Fin n) (_ : i ∈ Finset.univ) :
      HasDerivAt (fun t : ℝ => f i (z i + t • along n i))
        (-(partialTest 1 (f i) (z i))) 0 := by
    have e := directional (f i) (z i) (along n i)
    unfold along at e
    rw [map_neg] at e
    exact e
  have ha := directional K z (along n)
  simp only [hk,Pi.add_apply,Pi.smul_apply] at ha
  rw [ha.unique (HasDerivAt.fun_finsetProd hf)]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Finset.prod_erase_mul _ (fun j => slot f i j (z j)) hi,smul_eq_mul]
  congr 1
  · apply Finset.prod_congr rfl
    intro j hj
    simp [slot,Finset.ne_of_mem_erase hj]
  · simp [slot]

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {g : Gauge} {S : Sector H} (F : Fields g S)

theorem word_derivative (n : ℕ) (B : Fin n → g.Label) (f : Fin n → Test) (v : F.D) :
    HasDerivAt (fun t : ℝ => inner ℂ (v : H) (S.U (space t) (op F n B f F.vacuum)))
      (inner ℂ (v : H) (tangent F n B f F.vacuum : H)) 0 := by
  obtain ⟨W,hW⟩ := F.tempered n B v F.vacuum
  choose K hK e using hW
  let G := ∑ i, K (slot f i)
  have hg (z : Fin n → X) : G z = fderiv ℝ (K f) z (along n) := by
    rw [tensor_derivative f _ (hK f)]
    simp only [G,sum_apply,hK]
  have hw : W G = inner ℂ (v : H) (tangent F n B f F.vacuum : H) := by
    simp only [G,tangent,map_sum,e,LinearMap.sum_apply,Submodule.coe_sum,op_apply,inner_sum]
  have ht (t : ℝ) : W (move (K f) (t • along n)) =
      inner ℂ (v : H) (S.U (space t) (op F n B f F.vacuum)) := by
    rw [translate_word, op_apply,← e]
    apply congrArg W
    ext z
    simp only [move_apply,hK,Pi.add_apply,Pi.smul_apply,along,space,smul_neg]
  simp_rw [← ht,← hw]
  exact distribution_derivative W (K f) G (along n) hg

theorem shift_domain (a : X) (v : F.D) : S.U a v ∈ F.D := by
  simpa only [F.v_id] using F.invariant a Lorentz.id v

theorem shift_pair (a b : X) (v w : H) :
    inner ℂ (S.U (-a) v) (S.U b w) = inner ℂ v (S.U (a+b) w) := by
  have he := (S.U a).inner_map_map (S.U (-a) v) (S.U b w)
  rw [← S.u_add,add_neg_cancel,S.u_zero,← S.u_add] at he
  exact he.symm

theorem translated_derivative (n : ℕ) (B : Fin n → g.Label) (f : Fin n → Test)
    (v : F.D) (t : ℝ) :
    HasDerivAt (fun z : ℝ => inner ℂ (v : H) (S.U (space z) (op F n B f F.vacuum)))
      (inner ℂ (v : H) (S.U (space t) (tangent F n B f F.vacuum))) t := by
  let w : F.D := ⟨_,shift_domain F (-(space t)) v⟩
  have he := word_derivative F n B f w
  rw [hasDerivAt_iff_tendsto_slope_zero] at he ⊢
  have h (u : H) : inner ℂ (w : H) u = inner ℂ (v : H) (S.U (space t) u) := by
    have hh := (S.U (space t)).inner_map_map (w : H) u
    have e : S.U (space t) w = (v : H) := by
      change S.U (space t) (S.U (-(space t)) v) = _
      rw [← S.u_add,add_neg_cancel,S.u_zero]
    rw [e] at hh
    exact hh.symm
  have add (a b : ℝ) : space (a+b) = space a + space b := add_smul _ _ _
  simpa only [zero_add,h,← S.u_add,← add,add_zero] using he

end YMMassGap.AxisContinuum
