module

public import gromov.curved.mixed.frame
public import gromov.curved.mixed.probes

@[expose] public section

/-! With two spare restrictions the momentum gradients still span at least five dimensions. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Mixed

open Quadratic Ambient Ambient.Adapter Matrix LinearMap Module Gromov.Jets
variable {n q : ℕ} {K ν : Type} [Field K] [CharZero K] [Fintype ν]
    {p : Pol n q →+* K} {ξ : Fin n → K}
    {M : Matrix ν (SymSlot n) K} {b c : Sym n K} {t : SymSlot n}

open Gromov.Curved.Conormal.Pencil (ShiftPair)

lemma absorb (F : Frame M ξ) (h : Gap M ξ b c t) {a d : Cut → K}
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

theorem rank (F : Frame M ξ) (h : Gap M ξ b c t) (hn : 8 ≤ n) :
    5 ≤ finrank K (F.space b c) := by
  let L := Fintype.linearCombination K (F.gradients b c)
  change 5 ≤ finrank K (range L)
  by_cases hi : Function.Injective L
  · rw [finrank_range_of_inj hi,finrank_pi,Fintype.card_fin]; decide
  rw [injective_iff_map_eq_zero] at hi
  push Not at hi
  obtain ⟨x,hx,hx'⟩ := hi
  have he := (F.levels x).symm.trans hx
  have hk : Trio (LinearMap.ker (scalar ξ)) (F.space b c) := by
    intro w hw v hv l hl
    by_cases ha : x ∘ fstCol ≠ 0
    · obtain ⟨u,hu,hu'⟩ := independent F h hn ha
      obtain ⟨y,rfl⟩ := move_ortho hu hu' hw
      obtain ⟨z,rfl⟩ := move_ortho hu hu' hv
      obtain ⟨r,rfl⟩ := move_ortho hu hu' hl
      obtain ⟨a,d,e,had,hm⟩ := h.move y.val 0 z.val 0 r.val 0
        y.property (map_zero _) z.property (map_zero _) r.property (map_zero _)
      refine ⟨a,d,e,had,?_⟩
      simpa only [smul_zero,add_zero,map_zero,map_add,map_smul,LinearMap.domRestrict_apply,Frame.combine] using absorb F h he hm
    have hd : x ∘ sndCol ≠ 0 := by
      intro hd
      apply hx'
      funext i
      obtain ⟨j,rfl|rfl⟩ := columns i
      · exact congrFun (not_ne_iff.mp ha) j
      exact congrFun hd j
    obtain ⟨u,hu,hu'⟩ := independent F h hn hd
    obtain ⟨y,rfl⟩ := move_ortho hu hu' hw
    obtain ⟨z,rfl⟩ := move_ortho hu hu' hv
    obtain ⟨r,rfl⟩ := move_ortho hu hu' hl
    obtain ⟨a,d,e,had,hm⟩ := h.move 0 y.val 0 z.val 0 r.val
      (map_zero _) y.property (map_zero _) z.property (map_zero _) r.property
    refine ⟨a,d,e,had,?_⟩
    simpa only [smul_zero,add_zero,map_zero,zero_add,map_add,map_smul,LinearMap.domRestrict_apply,Frame.combine] using absorb F h he hm
  have hr := (scalar ξ).finrank_range_add_finrank_ker
  have hu := (range (scalar ξ)).finrank_le
  rw [finrank_self] at hu
  rw [finrank_pi,Fintype.card_fin] at hr
  have hc : finrank K (LinearMap.ker (scalar ξ)) ≤ finrank K (range L) + 2 := hk.cost
  omega

end Gromov.Curved.Conormal.Mixed
end
