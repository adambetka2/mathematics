module
public import wave3.section_topology.statement

@[expose] public section
noncomputable section
namespace Wave3.Sections
open HigherOrderPDE HigherOrderPDE.Waring HigherOrderPDE.Waring.Exact
open Gromov.Targets Wave3.Representations
variable {X I J : Type} [TopologicalSpace X] [LocallyCompactSpace X] {n p : ℕ}
  [Fintype I] [Fintype J] {G : Gluing X n} {σ : X → Slots n p} {reg : Bool}

theorem contract (hp : 0 < p) (B : Solutions G σ J reg) : Contracts I B := by
  let root (x : ℝ) := x ^ ((p:ℝ)⁻¹)
  have he (x : ℝ) (hx : 0 ≤ x) : root x ^ p = x := Real.rpow_inv_natCast_pow hx hp.ne'
  have hc : Continuous root := Real.continuous_rpow_const (by positivity)
  have hz : root 0 = 0 := Real.zero_rpow (by positivity)
  have ho : root 1 = 1 := Real.one_rpow _
  let U := Time × Solutions G σ I reg
  let h (z : U × X) := Sum.elim (root (1-z.1.1.val) • z.1.2.val z.2)
    (root z.1.1.val • B.val z.2)
  have cont : Continuous h := by
    have ct : Continuous (fun z : U × X => z.1.1.val) :=
      continuous_subtypeVal.comp (continuous_fst.comp continuous_fst)
    have ca : Continuous (fun z : U × X => z.1.2.val z.2) :=
      (continuous_subtypeVal.comp (continuous_snd.comp continuous_fst)).eval continuous_snd
    apply continuous_pi
    rintro (i|j)
    · exact (hc.comp (continuous_const.sub ct)).smul ((continuous_apply i).comp ca)
    · exact (hc.comp ct).smul ((continuous_apply j).comp (B.val.continuous.comp continuous_snd))
  let C : C(U, C(X, I ⊕ J → R n)) := ContinuousMap.curry ⟨h,cont⟩
  have good (w : U) : (∀ x, C w x ∈ Fibre (σ x) (I ⊕ J) reg) ∧
      ∀ x y T, G x y T → ∀ i, T (C w x i) = C w y i := by
    rcases w with ⟨⟨t,ht,ht'⟩,A⟩
    constructor
    · intro x
      change Sum.elim (root (1-t) • A.val x) (root t • B.val x) ∈ Fibre (σ x) _ reg
      constructor
      · rw [blocks,scale,scale,he t ht,he _ (sub_nonneg.mpr ht'),(A.property.1 x).1,
          (B.property.1 x).1,← add_smul,sub_add_cancel,one_smul]
      · intro hr
        by_cases h0 : t = 0
        · subst t
          rw [sub_zero, ho, one_smul]
          exact ((A.property.1 x).2 hr).left _
        · have ht0 : root t ≠ 0 := by
            intro h'
            exact h0 ((he t ht).symm.trans (by rw [h',zero_pow hp.ne']))
          exact (((B.property.1 x).2 hr).scaleBy ht0).right _
    · intro x y T hxy i
      cases i <;> simp [C,h,A.property.2 x y T hxy,B.property.2 x y T hxy]
  refine ⟨⟨fun w => ⟨C w,good w⟩, C.continuous.subtype_mk good⟩,?_,?_⟩ <;>
    intro A x <;> simp [C,h,hz,ho]

theorem gromov25_stable (hp : 0 < p) (G : Gluing X n) (σ : X → Slots n p) :
    StableSections G σ := by
  intro I _ reg B
  exact contract hp B
end Wave3.Sections
