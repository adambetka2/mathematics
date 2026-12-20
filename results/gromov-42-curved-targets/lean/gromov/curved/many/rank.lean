module

public import gromov.curved.many.frame
public import gromov.curved.many.probe

@[expose] public section

/-! All six momentum gradients are independent once at least eight dimensions remain after the extra restrictions. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Many

open Quadratic Ambient Ambient.Adapter Matrix LinearMap Module Gromov.Jets
variable {n q budget loss : ℕ} {K ν : Type} [Field K] [CharZero K] [Fintype ν]
    {p : Pol n q →+* K} {ξ : Fin n → K}
    {M : Matrix ν (SymSlot n) K} {b c : Sym n K} {t : SymSlot n}

open Gromov.Curved.Conormal.Pencil (ShiftPair)

lemma absorb (F : Frame M ξ) (h : Room M ξ b c t loss) {a d : Cut → K}
    (he : Adapter.contract (F.combine a) b + Adapter.contract (F.combine d) c = 0)
    {y z : Sym n K} (hmv : ShiftPair M ξ b c y z) :
    Adapter.contract (F.combine a) y + Adapter.contract (F.combine d) z ∈ F.space b c := by
  obtain ⟨δ,hi,hs,hy',hz'⟩ := hmv
  have hh := F.unchanged h.ne δ hi hs
  have hm := congrArg (fun u => δ ∘ u) he
  rw [show δ ∘ (0 : Vec n K) = 0 by ext; simp,
    show ∀ v w : Vec n K, δ ∘ (v+w) = δ ∘ v + δ ∘ w by intros; ext; simp,
    deriv_vary,deriv_vary,F.rate_comb δ hh,F.rate_comb δ hh] at hm
  have hp := F.drift_mem a hy'
  have hq := F.drift_mem d hz'
  rw [show (fun i => -δ (b i)) = -(δ ∘ b) from rfl,map_sub,map_neg] at hp
  rw [show (fun i => -δ (c i)) = -(δ ∘ c) from rfl,map_sub,map_neg] at hq
  have ht := (F.space b c).sub_mem (F.mem (δ ∘ a) (δ ∘ d)) ((F.space b c).add_mem hp hq)
  convert ht using 1
  conv_lhs => rw [← zero_add (_ + _),← hm]
  abel

theorem rank_if (F : Frame M ξ) (h : Room M ξ b c t loss) (hn : loss + 5 ≤ n)
    (hi : ¬Function.Injective (Fintype.linearCombination K (F.gradients b c))) :
    n ≤ finrank K (F.space b c) + loss + 1 := by
  rw [injective_iff_map_eq_zero] at hi
  push Not at hi
  obtain ⟨x,hx,hx'⟩ := hi
  have he := (F.levels x).symm.trans hx
  have hk : finrank K (LinearMap.ker (Adapter.scalar ξ)) ≤ finrank K (F.space b c) + loss := by
    by_cases ha : x ∘ fstCol ≠ 0
    · obtain ⟨u,hu,hu'⟩ := independent F h hn ha
      let g := (Adapter.contract (F.combine (x ∘ fstCol))).domRestrict (Source ξ)
      have hg : LinearMap.ker (Adapter.scalar ξ) ≤ range g := by
        intro w hw
        exact move_ortho hu hu' hw
      apply (Submodule.finrank_mono hg).trans
      apply h.motion g _ 1 0
      intro y hm
      simpa only [g,one_smul,zero_smul,map_zero,add_zero,LinearMap.domRestrict_apply]
        using absorb F h he hm
    have hd : x ∘ sndCol ≠ 0 := by
      intro hd
      apply hx'
      funext i
      obtain ⟨j,rfl|rfl⟩ := columns i
      · exact congrFun (not_ne_iff.mp ha) j
      exact congrFun hd j
    obtain ⟨u,hu,hu'⟩ := independent F h hn hd
    let g := (Adapter.contract (F.combine (x ∘ sndCol))).domRestrict (Source ξ)
    have hg : LinearMap.ker (Adapter.scalar ξ) ≤ range g := by
      intro w hw
      exact move_ortho hu hu' hw
    apply (Submodule.finrank_mono hg).trans
    apply h.motion g _ 0 1
    intro y hm
    simpa only [g,one_smul,zero_smul,map_zero,zero_add,LinearMap.domRestrict_apply]
      using absorb F h he hm
  have hr := (Adapter.scalar ξ).finrank_range_add_finrank_ker
  have hu := (range (Adapter.scalar ξ)).finrank_le
  rw [finrank_self] at hu
  rw [finrank_pi,Fintype.card_fin] at hr
  omega

theorem independent_six (F : Frame M ξ) (h : Room M ξ b c t loss) (hn : loss + 8 ≤ n) :
    Function.Injective (Fintype.linearCombination K (F.gradients b c)) := by
  by_contra hi
  have hk := rank_if F h (by omega) hi
  let L := Fintype.linearCombination K (F.gradients b c)
  have hc : finrank K (F.space b c) ≤ 6 := by
    change finrank K (range L) ≤ 6
    simpa only [finrank_pi,Fintype.card_fin] using L.finrank_range_le
  omega

end Gromov.Curved.Conormal.Many
end
