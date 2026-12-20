module

public import gromov.curved.quadratic.frame

@[expose] public section

/-! A dependence among the six momentum gradients makes their span contain the entire hyperplane perpendicular to the covector. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Quadratic


open Ambient Ambient.Adapter Matrix LinearMap Module Gromov.Jets
variable {n q budget : ℕ} {K ν : Type} [Field K] [CharZero K] [Fintype ν]
    {p : Pol n q →+* K} {ξ : Fin n → K}
    {M : Matrix ν (SymSlot n) K} {b c : Sym n K} {t : SymSlot n}

def fstCol : Cut → I := ![0,2,4]
def sndCol : Cut → I := ![1,3,5]

def join {α : Type} (x y : Cut → α) : I → α := ![x 0,y 0,x 1,y 1,x 2,y 2]

@[simp] lemma join_fst {α : Type} (x y : Cut → α) (j : Cut) :
    join x y (fstCol j) = x j := by fin_cases j <;> rfl
@[simp] lemma join_snd {α : Type} (x y : Cut → α) (j : Cut) :
    join x y (sndCol j) = y j := by fin_cases j <;> rfl

lemma columns (i : I) : ∃ j, i = fstCol j ∨ i = sndCol j := by
  revert i; decide

lemma sums {α : Type} [AddCommMonoid α] (f : I → α) :
    ∑ i, f i = (∑ j, f (fstCol j)) + ∑ j, f (sndCol j) := by
  simp [Fin.sum_univ_succ,fstCol,sndCol]
  change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + f 5)))) =
    (f 0 + (f 2 + f 4)) + (f 1 + (f 3 + f 5))
  ac_rfl

namespace Frame
variable (F : Frame M ξ)

def gradients (b c : Sym n K) :=
  join (fun j => vary b (F.u j)) (fun j => vary c (F.u j))

def space (b c : Sym n K) := range (Fintype.linearCombination K (F.gradients b c))

def combine (x : Cut → K) := ∑ i, x i • F.u i

lemma levels (x : I → K) :
    Fintype.linearCombination K (F.gradients b c) x =
      Adapter.contract (F.combine (x ∘ fstCol)) b +
      Adapter.contract (F.combine (x ∘ sndCol)) c := by
  rw [Fintype.linearCombination_apply,sums]
  change _ = vary b _ + vary c _
  simp [gradients,combine]

lemma mem (a d : Cut → K) :
    Adapter.contract (F.combine a) b + Adapter.contract (F.combine d) c ∈ F.space b c := by
  refine ⟨join a d,?_⟩
  rw [F.levels,show join a d ∘ fstCol = a from funext (join_fst a d),
    show join a d ∘ sndCol = d from funext (join_snd a d)]

lemma zero_comb : F.combine 0 = 0 := by simp [combine]

lemma drift_mem (a : Cut → K) {y : Sym n K} (hy : drift b c y) :
    Adapter.contract (F.combine a) y ∈ F.space b c := by
  obtain ⟨r,s,rfl⟩ := hy
  have he (d : K) : F.combine (d • a) = d • F.combine a := by
    simp [combine,Finset.smul_sum,mul_smul]
  have hh := F.mem (b := b) (c := c) (r • a) (s • a)
  change vary b _ + vary c _ ∈ _ at hh
  rw [he,he,map_smul,map_smul] at hh
  rw [map_add,map_smul,map_smul]
  exact hh

lemma rate_comb (δ : Derivation ℚ K K) (hd : ∀ i, δ ∘ F.u i = 0) (a : Cut → K) :
    δ ∘ F.combine a = F.combine (δ ∘ a) := by
  simp [combine,deriv_comb,hd]

lemma absorb (h : Tight M ξ b c t budget) {a d : Cut → K}
    (he : Adapter.contract (F.combine a) b + Adapter.contract (F.combine d) c = 0)
    (y z : Sym n K) (hy : Adapter.contract ξ y = 0) (hz : Adapter.contract ξ z = 0) :
    Adapter.contract (F.combine a) y + Adapter.contract (F.combine d) z ∈ F.space b c := by
  obtain ⟨δ,hi,hs,hy',hz'⟩ := h.move y z hy hz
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

end Frame

theorem Frame.rank (F : Frame M ξ) (h : Tight M ξ b c t budget) (hn : 6 ≤ n) :
    5 ≤ finrank K (F.space b c) := by
  let L := Fintype.linearCombination K (F.gradients b c)
  change 5 ≤ finrank K (range L)
  by_cases hi : Function.Injective L
  · rw [finrank_range_of_inj hi,finrank_pi,Fintype.card_fin]; decide
  rw [injective_iff_map_eq_zero] at hi
  push Not at hi
  obtain ⟨x,hx,hx'⟩ := hi
  have he := (F.levels x).symm.trans hx
  have hk : LinearMap.ker (scalar ξ) ≤ F.space b c := by
    by_cases ha : x ∘ fstCol ≠ 0
    · obtain ⟨u,hu,hu'⟩ := F.independent h hn ha
      intro z hz
      obtain ⟨y,rfl⟩ := move_ortho hu hu' hz
      have hh := F.absorb h he y.val 0 y.property (map_zero _)
      rw [map_zero,add_zero] at hh
      exact hh
    have hd : x ∘ sndCol ≠ 0 := by
      intro hd
      apply hx'
      funext i
      obtain ⟨j,rfl|rfl⟩ := columns i
      · exact congrFun (not_ne_iff.mp ha) j
      exact congrFun hd j
    obtain ⟨u,hu,hu'⟩ := F.independent h hn hd
    intro z hz
    obtain ⟨y,rfl⟩ := move_ortho hu hu' hz
    have hh := F.absorb h he 0 y.val (map_zero _) y.property
    rw [map_zero,zero_add] at hh
    exact hh
  have hr := (scalar ξ).finrank_range_add_finrank_ker
  have hu := (range (scalar ξ)).finrank_le
  rw [finrank_self] at hu
  rw [finrank_pi,Fintype.card_fin] at hr
  exact le_trans (by omega : 5 ≤ finrank K (LinearMap.ker (scalar ξ)))
    (Submodule.finrank_mono hk)

lemma skew_zero (v : I → Vec n K)
    (hr : 5 ≤ finrank K (range (Fintype.linearCombination K v)))
    {H : Form K} (hs : skew H) (hH : ∀ i, ∑ j, H i j • v j = 0) : H = 0 := by
  have hd (i) : H i i = 0 := by
    have hh := hs i i
    exact (mul_eq_zero.mp (show 2 * H i i = 0 by rw [two_mul,← sub_neg_eq_add,← hh,sub_self])).resolve_left two_ne_zero
  funext i j
  change H i j = 0
  by_contra hn
  have hl : H j ≠ 0 := fun he => hn (by rw [hs,he,Pi.zero_apply,neg_zero])
  have hi : ∀ r : K, r • H j ≠ H i := by
    intro r he
    apply hn
    rw [← he,Pi.smul_apply,hd,smul_zero]
  have hu (i) : Fintype.linearCombination K v (H i) = 0 := by
    rw [Fintype.linearCombination_apply,hH]
  have hh := two_loss _ _ _ hl hi (hu i) (hu j)
  rw [finrank_pi,Fintype.card_fin] at hh
  omega

end Gromov.Curved.Conormal.Quadratic
end
