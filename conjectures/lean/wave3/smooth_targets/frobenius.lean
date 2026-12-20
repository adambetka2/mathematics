module
public import wave3.smooth_targets.frobenius_def
@[expose] public section
noncomputable section
namespace Wave3.SmoothTargets
open Gromov Gromov.Jets Gromov.Curved.Conormal Gromov.CurvedNonlinear
open Ambient Quadratic Eleven Ambient.Adapter MvPolynomial Matrix

variable {n q d : ℕ} {K ν : Type} [Field K] [CharZero K] [Fintype ν]
    {p : Pol n q →+* K} {ξ : Fin n → K} {A : Adapter p ν}

omit [CharZero K] in
lemma FrobeniusSymbol.parallel {θ w : Fin n → K} {t : Fin n} (h : FrobeniusSymbol ξ θ w)
    (ht : ξ t = 1) (hw : w t = 0) (hn : θ - θ t • ξ ≠ 0) :
    ∃ a : K, w = a • (θ - θ t • ξ) := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hn
  change θ j - θ t * ξ j ≠ 0 at hj
  refine ⟨w j / (θ j - θ t * ξ j),?_⟩
  funext k
  change w k = w j / (θ j - θ t * ξ j) * (θ k - θ t * ξ k)
  rw [div_mul_eq_mul_div,eq_div_iff hj]
  have e := h t j k
  rw [ht,hw] at e
  linear_combination e

omit [CharZero K] in
lemma FrobeniusSymbol.vanish {θ w g : Fin n → K} {t : Fin n} (h : FrobeniusSymbol ξ θ w)
    (ht : ξ t = 1) (hw : w t = 0) (hg : ξ ⬝ᵥ g = 0) (hp : θ ⬝ᵥ g ≠ 0)
    (hz : w ⬝ᵥ g = 0) : w = 0 := by
  have he : (θ - θ t • ξ) ⬝ᵥ g ≠ 0 := by
    rwa [sub_dotProduct,smul_dotProduct,hg,smul_zero,sub_zero]
  obtain ⟨a,rfl⟩ := h.parallel ht hw (by intro h0; exact he (by rw [h0,zero_dotProduct]))
  rw [smul_dotProduct,smul_eq_mul] at hz
  rw [(mul_eq_zero.mp hz).resolve_right he,zero_smul]

variable (B : Board A ξ d)
def gradient (j : Cut) := vary (B.vec false) (B.F.u j)

lemma grad_orth (j : Cut) : ξ ⬝ᵥ gradient B j = 0 := by
  have he : ξ ⬝ᵥ gradient B j = B.F.u j ⬝ᵥ Adapter.contract ξ (B.vec false) := by
    simp only [gradient,vary,Adapter.contract,LinearMap.coe_mk,AddHom.coe_mk,
      dotProduct,Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    rw [Sym2.eq_swap]
    ring
  rw [he,B.kills,dotProduct_zero]

lemma read_out {D : Derivation ℚ (Pol n q) (Pol n q)} {δ : Derivation ℚ K K}
    (h : ∀ f, δ (p f) = p (D f)) (j : Cut) :
    (δ ∘ ξ) ⬝ᵥ gradient B j = eval₂Hom p ξ (dx D (B.out j false)) := by
  have e := at_field h ξ (B.out j false)
  rw [B.zero_out,map_zero] at e
  simp only [B.momentum,neg_mul,Finset.sum_neg_distrib] at e
  rw [dotProduct_comm]
  exact (sub_eq_zero.mp (show _ - _ = 0 from (sub_eq_add_neg ..).trans e.symm)).symm

lemma high_fixed (l : Fin q) (u : Fin n → Pol n q) (m : ℕ) (j : Cut) :
    dx (vertical l u (m+1)) (B.out j false) = 0 := by
  let V := vertical l u (m+1)
  have he (r : Fin n ⊕ ν) (s : SymSlot n) : dx V (A.bundle r s) = 0 := by
    let f : SymSlot n → Fin n ⊕ ν := fun _ => r
    change dx V (A.bundle.submatrix f _root_.id s s) = 0
    rw [A.sub]
    apply symbol_fixed (A.fc f) (A.fd f) (move_U _ _ _)
    intro k a b
    change Ambient.motion _ _ (m+1) (H k a b) = 0
    simp [move_H]
  have hz (a s : SymSlot n) : dx V (B.Z a s) = 0 := by
    obtain ⟨r,rfl⟩ := B.e.surjective a
    rw [B.entry]
    rcases r with i|i|k
    · exact he _ _
    · exact he _ _
    · rw [Board.pick,Pi.single_apply]
      split
      · rw [← C_1,dx_C,Derivation.map_one_eq_zero,map_zero]
      exact dx_zero _
  have hc (s : SymSlot n) : dx V (B.col false s) = 0 := by
    rw [Board.col,adjugate_apply]
    apply fixed_det
    intro a i
    rw [updateRow_apply]
    split
    · rw [Pi.single_apply]
      split
      · rw [← C_1,dx_C,Derivation.map_one_eq_zero,map_zero]
      exact dx_zero _
    exact hz _ _
  change dx V (B.out j false) = 0
  rw [Board.out,mulVec,dotProduct,← deriv_apply,map_sum]
  simp only [deriv_apply,dx_mul,he,hc,zero_mul,mul_zero,add_zero,Finset.sum_const_zero]


lemma probe (v : Fin n → K) (hv : v ≠ 0) :
    ∃ u : Fin n → Pol n q, Integral u ∧
      quad (B.vec false) (p ∘ u) ≠ 0 ∧ (p ∘ u) ⬝ᵥ v ≠ 0 := by
  by_contra hb
  have he : B.vec false = 0 := by
    refine Quadratic.detect hv fun w => ?_
    choose z hz using w.property
    let u := fun j => (z j : Pol n q)
    have hu : p ∘ u = w.val := by ext j; simp [u,hz]
    by_contra ht
    apply hb
    refine ⟨u,fun j => ⟨z j,rfl⟩,?_⟩
    rw [hu]
    exact ⟨left_ne_zero_of_mul ht,right_ne_zero_of_mul ht⟩
  have hh : B.vec false (B.tag false) ≠ 0 := by
    rw [B.tags,ite_eq_left rfl]
    exact B.determinant
  exact hh (congrFun he _)

lemma read_axis {u : Fin n → Pol n q} {δ : Derivation ℚ K K} {i : Cut}
    (hd : Vertical p (A.index (B.P.axis i)) u 0 δ) (j : Cut) :
    (δ ∘ ξ) ⬝ᵥ gradient B j =
      (if j = i then p A.scale else 0) * quad (B.vec false) (p ∘ u) := by
  rw [read_out B hd]
  exact B.shift_out i u j false

/-- Only one observed direction is needed. Varying row zero detects a nonzero
gradient. For row one the same gradient annihilates the variation at all orders.
Descend on the order with the probe held fixed, ending with a contradiction at
the pure Hessian variation in row one. -/
theorem no_frobenius (h : ResidualPoint5 B)
    (hv : ∀ l u m, ∃ δ, Vertical p l u m δ)
    (ht : ∃ m, Top p ξ m)
    (hs : ∀ l u, Integral u → ∀ m, TopAt p ξ l u (m+1) →
      ∀ δ, Vertical p l u m δ → FrobeniusSymbol ξ (p ∘ u) (δ ∘ ξ)) : False := by
  obtain ⟨t,ht'⟩ := h.normalized
  have hξ : ξ ≠ 0 := fun he => one_ne_zero (ht'.symm.trans (congrFun he t))
  have hg : gradient B 0 ≠ 0 := by
    obtain ⟨u,_,hu,_⟩ := probe B ξ hξ
    obtain ⟨δ,hd⟩ := hv (A.index (B.P.axis 0)) u 0
    intro he
    have e := read_axis B hd 0
    rw [he,dotProduct_zero,if_pos rfl] at e
    exact mul_ne_zero A.unit hu e.symm
  obtain ⟨u,hu,hq,hp⟩ := probe B _ hg
  let l := A.index (B.P.axis 1)
  have step (m : ℕ) (hm : TopAt p ξ l u (m+1)) : TopAt p ξ l u m := by
    intro δ hδ
    have hh : (δ ∘ ξ) ⬝ᵥ gradient B 0 = 0 := by
      cases m with
      | zero => rw [read_axis B (i := 1) hδ,if_neg (by decide : (0 : Cut) ≠ 1),zero_mul]
      | succ m => rw [read_out B hδ,high_fixed,map_zero]
    have hz : (δ ∘ ξ) t = 0 := by simp [ht']
    exact fun i => congrFun ((hs l u hu m hm δ hδ).vanish ht' hz (grad_orth B 0) hp hh) i
  have descend (m : ℕ) (hm : TopAt p ξ l u m) : TopAt p ξ l u 0 := by
    induction m with
    | zero => exact hm
    | succ m ih => exact ih (step m hm)
  obtain ⟨m,hm⟩ := ht
  obtain ⟨δ,hδ⟩ := hv l u 0
  have hz : δ ∘ ξ = 0 := funext (descend m (hm l u hu) δ hδ)
  have e := read_axis B (i := 1) hδ 1
  rw [hz,zero_dotProduct,if_pos rfl] at e
  exact mul_ne_zero A.unit hq e.symm

end Wave3.SmoothTargets
