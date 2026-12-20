module
public import wave3.representation_topology.regular

@[expose] public section
noncomputable section
namespace Wave3.Representations
open HigherOrderPDE HigherOrderPDE.Waring HigherOrderPDE.Waring.Exact
open Gromov.Targets
variable {n p : ℕ} {I J : Type} [Fintype I] [Fintype J]

theorem join (hp : 0 < p) (σ : Slots n p) (reg : Bool) (B : J → R n)
    (hB : tensor p B = σ) (hr : reg = true → Regular p B) : Stabilizes σ I J reg := by
  let root (x : ℝ) := x ^ ((p:ℝ)⁻¹)
  have he (x : ℝ) (hx : 0 ≤ x) : root x ^ p = x := Real.rpow_inv_natCast_pow hx hp.ne'
  have hc : Continuous root := Real.continuous_rpow_const (by positivity)
  have hz : root 0 = 0 := Real.zero_rpow (by positivity)
  have ho : root 1 = 1 := Real.one_rpow _
  let H (w : Set.Icc (0:ℝ) 1 × ↥(Fibre σ I reg)) :=
    Sum.elim (root (1-w.1.val) • w.2.val) (root w.1.val • B)
  refine ⟨B,H,hB,hr,?_,?_,?_,?_⟩
  · apply continuous_pi
    rintro (i|j)
    · change Continuous (fun w : Set.Icc (0:ℝ) 1 × ↥(Fibre σ I reg) =>
        root (1-w.1.val) • w.2.val i)
      exact (hc.comp (continuous_const.sub (continuous_subtypeVal.comp continuous_fst))).smul
        ((continuous_apply i).comp (continuous_subtypeVal.comp continuous_snd))
    · change Continuous (fun w : Set.Icc (0:ℝ) 1 × ↥(Fibre σ I reg) =>
        root w.1.val • B j)
      fun_prop
  · rintro ⟨⟨t,ht,ht'⟩,A⟩
    change Sum.elim (root (1-t) • A.val) (root t • B) ∈ Fibre σ _ reg
    constructor
    · rw [blocks, scale, scale, he t ht, he _ (sub_nonneg.mpr ht'), A.property.1,
        hB, ← add_smul, sub_add_cancel, one_smul]
    · intro h
      by_cases h0 : t = 0
      · subst t
        rw [sub_zero, ho, one_smul]
        exact (A.property.2 h).left _
      · have ht0 : root t ≠ 0 := by
          intro h'
          exact h0 ((he t ht).symm.trans (by rw [h',zero_pow hp.ne']))
        exact ((hr h).scaleBy ht0).right _
  · intro A
    simp [H,hz,ho]
  · intro A
    simp [H,hz,ho]

theorem gromov15_stable : StableHomotopy := by
  intro n p hn hp σ q
  have hpos : 0 < p := by obtain ⟨k,hk⟩ := hp; omega
  obtain ⟨F⟩ := frame_exists hn p
  obtain ⟨B,hB⟩ := represent F hp σ
  obtain ⟨C,hC⟩ := represent F hp (σ - tensor p F.vector)
  refine ⟨join hpos σ false B hB (by simp),join hpos σ true (Sum.elim F.vector C) ?_ ?_⟩
  · rw [blocks,hC,add_sub_cancel]
  · exact fun _ => (frame_regular F hpos).left C
end Wave3.Representations
