module

public import gromov.curved.quadratic.pivot
public import gromov.curved.quadratic.cubic

@[expose] public section

/-! Complete the contraction rows and the selected normal rows with two coordinate evaluations. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Quadratic


open Ambient Ambient.Adapter Matrix LinearMap Module Gromov.Jets
variable {n q budget : ℕ} {K ν : Type} [Field K] [CharZero K] [Fintype ν]
    {p : Pol n q →+* K} {ξ : Fin n → K}
    {M : Matrix ν (SymSlot n) K} {b c : Sym n K} {t : SymSlot n}

open MvPolynomial
variable {d : ℕ} {A : Adapter p ν}

abbrev RingS (n q : ℕ) := MvPolynomial (Fin n) (Pol n q)
abbrev addr (n d : ℕ) := Fin n ⊕ Fin d ⊕ Bool

structure Board (A : Adapter p ν) (ξ : Vec n K) (d : ℕ) where
  P : Pivot (imageS A.mat ξ) d
  e : addr n d ≃ SymSlot n
  tag : Bool → SymSlot n
  F : Frame A.mat ξ
  ax : ∀ i, F.ax i = P.axis i
  value : ∀ i z, (∀ j, (A.mat *ᵥ z) (P.row j) = 0) →
    (A.mat *ᵥ z) (P.axis i) = F.u i ⬝ᵥ Adapter.contract ξ z
  detect : ∀ z, A.mat *ᵥ z = 0 → Adapter.contract ξ z = 0 →
    z (tag false) = 0 → z (tag true) = 0 → z = 0

theorem Tight.board (h : Tight A.mat ξ b c t budget) (hn : 6 ≤ budget) :
    ∃ d, Nonempty (Board A ξ d) := by
  let S := imageS A.mat ξ
  let d := finrank K S
  have hc := S.finrank_quotient_add_finrank
  rw [finrank_pi] at hc
  have hu : 2 * finrank K ((ν → K) ⧸ S) = budget := h.sizes.1
  obtain ⟨P⟩ := pivot_exists S (d := d) rfl (by unfold d; omega)
  obtain ⟨F,hF,hv⟩ := P.frame h.ne
  have hr := (restrictedMap A.mat ξ).finrank_range_add_finrank_ker
  rw [h.sizes.2] at hr
  change d + 2 = _ at hr
  have he : Fintype.card (addr n d) = Fintype.card (SymSlot n) := by
    rw [symSlot_card]
    simp only [addr,Fintype.card_sum,Fintype.card_fin,Fintype.card_bool]
    rw [hr,ker_size h.ne]
  obtain ⟨s,hs⟩ := Function.ne_iff.mp h.pair.live
  change c s ≠ 0 at hs
  refine ⟨d,⟨⟨P,Fintype.equivOfCardEq he,(fun j => if j then s else t),F,hF,hv,?_⟩⟩⟩
  intro z hm hz ht hs'
  obtain ⟨x,y,rfl⟩ := h.span z hz hm
  change (x • b + y • c) t = 0 at ht
  change (x • b + y • c) s = 0 at hs'
  rw [Pi.add_apply,Pi.smul_apply,Pi.smul_apply,h.pair.zero,smul_zero,add_zero] at ht
  obtain rfl := (smul_eq_zero.mp ht).resolve_right h.pair.pivot
  rw [zero_smul,zero_add,Pi.smul_apply] at hs'
  obtain rfl := (smul_eq_zero.mp hs').resolve_right hs
  simp

namespace Board
variable (B : Board A ξ d)

def pick : addr n d → SymSlot n → RingS n q
  | .inl j => A.bundle (.inl j)
  | .inr (.inl r) => A.bundle (.inr (B.P.row r))
  | .inr (.inr k) => Pi.single (B.tag k) 1

def Z : Matrix (SymSlot n) (SymSlot n) (RingS n q) :=
  Matrix.of fun i => B.pick (B.e.symm i)

def place (k : Bool) := B.e (.inr (.inr k))

def col (k : Bool) (s : SymSlot n) := B.Z.adjugate s (B.place k)

def out (j : Cut) (k : Bool) := (A.bundle *ᵥ B.col k) (.inr (B.P.axis j))

def six := join (fun j => B.out j false) (fun j => B.out j true)

lemma entry (i : addr n d) (s) : B.Z (B.e i) s = B.pick i s := by
  rw [Z,Matrix.of_apply,B.e.symm_apply_apply]

variable {L : Type} [Field L] (ψ : RingS n q →+* L)

lemma up (z : Sym n L) (i : Fin n) :
    (B.Z.map ψ *ᵥ z) (B.e (.inl i)) = (A.bundle.map ψ *ᵥ z) (.inl i) := by
  simp only [mulVec,dotProduct,Matrix.map_apply,B.entry,pick]

lemma mid (z : Sym n L) (i : Fin d) :
    (B.Z.map ψ *ᵥ z) (B.e (.inr (.inl i))) =
      (A.bundle.map ψ *ᵥ z) (.inr (B.P.row i)) := by
  simp only [mulVec,dotProduct,Matrix.map_apply,B.entry,pick]

lemma down (z : Sym n L) (k : Bool) :
    (B.Z.map ψ *ᵥ z) (B.place k) = z (B.tag k) := by
  simp [mulVec,dotProduct,Matrix.map_apply,place,B.entry,pick,Pi.single_apply,apply_ite ψ,ite_mul]

lemma determinant : eval₂Hom p ξ B.Z.det ≠ 0 := by
  let φ := eval₂Hom p ξ
  rw [RingHom.map_det,← isUnit_iff_ne_zero,← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.mulVec_injective_iff_isUnit]
  change Function.Injective (B.Z.map φ).mulVecLin
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  change B.Z.map φ *ᵥ z = 0 at hz
  have hc : Adapter.contract ξ z = 0 := by
    funext j
    apply (mul_eq_zero.mp _).resolve_left A.unit
    rw [← A.left,Adapter.B,← B.up (eval₂Hom p ξ)]
    rw [show (eval₂Hom p ξ) = φ from rfl,hz]; rfl
  have hm : A.mat *ᵥ z = 0 := by
    apply B.P.detect (A.mat *ᵥ z) ⟨⟨z,hc⟩,rfl⟩
    intro i
    rw [← A.right ξ,Adapter.B,show (eval₂Hom p ξ) = φ from rfl,← B.mid φ,hz]; rfl
  apply B.detect z hm hc
  · rw [← B.down φ z,hz]; rfl
  · rw [← B.down φ z,hz]; rfl

lemma col_eq (k : Bool) (i : SymSlot n) :
    (B.Z *ᵥ B.col k) i = B.Z.det * (if i = B.place k then 1 else 0) := by
  change (B.Z * B.Z.adjugate) i (B.place k) = _
  rw [mul_adjugate,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul]

lemma col_zero (k : Bool) (i : Fin n ⊕ Fin d) :
    (A.bundle *ᵥ B.col k) (Sum.map _root_.id B.P.row i) = 0 := by
  let j : addr n d := Sum.map _root_.id Sum.inl i
  have hj : B.e j ≠ B.place k := fun he => by
    have := B.e.injective he
    cases i <;> simp [j] at this
  have hh := B.col_eq k (B.e j)
  rw [ite_eq_right hj,mul_zero] at hh
  simp only [mulVec,dotProduct,B.entry] at hh
  cases i <;> exact hh

lemma eval_mul (z : Sym n (RingS n q)) (i) :
    ψ ((A.bundle *ᵥ z) i) = (A.bundle.map ψ *ᵥ (ψ ∘ z)) i := by
  simp only [mulVec,dotProduct,map_sum,map_mul,Matrix.map_apply,Function.comp_apply]

def vec (k : Bool) := eval₂Hom p ξ ∘ B.col k

lemma kills (k : Bool) : Adapter.contract ξ (B.vec k) = 0 := by
  funext j
  apply (mul_eq_zero.mp _).resolve_left A.unit
  rw [← A.left]
  change (A.bundle.map (eval₂Hom p ξ) *ᵥ (eval₂Hom p ξ ∘ B.col k)) _ = _
  rw [← eval_mul,show (A.bundle *ᵥ B.col k) (.inl j) = 0 from B.col_zero k (.inl j),map_zero]

lemma normal (k : Bool) : A.mat *ᵥ B.vec k = 0 := by
  apply B.P.detect (A.mat *ᵥ B.vec k) ⟨⟨_,B.kills k⟩,rfl⟩
  intro i
  rw [← A.right ξ]
  change (A.bundle.map (eval₂Hom p ξ) *ᵥ (eval₂Hom p ξ ∘ B.col k)) _ = _
  rw [← eval_mul,show (A.bundle *ᵥ B.col k) (.inr (B.P.row i)) = 0 from
    B.col_zero k (.inr i),map_zero]

lemma tags (k l : Bool) : B.vec k (B.tag l) =
    if l = k then eval₂Hom p ξ B.Z.det else 0 := by
  let φ := eval₂Hom p ξ
  rw [← B.down φ (B.vec k)]
  have he : (B.Z.map φ *ᵥ B.vec k) (B.place l) = φ ((B.Z *ᵥ B.col k) (B.place l)) := by
    simp [mulVec,dotProduct,vec,φ]
  rw [he,B.col_eq]
  by_cases hh : l = k <;> simp [place,φ,hh]

lemma tight (h : Tight A.mat ξ b c t budget) :
    Tight A.mat ξ (B.vec false) (B.vec true) (B.tag false) budget := by
  have hn (k : Bool) : B.vec k (B.tag k) ≠ 0 := by rw [B.tags,ite_eq_left rfl]; exact B.determinant
  exact ⟨⟨B.normal _,B.normal _,B.kills _,hn _,by rw [B.tags]; simp,
    fun he => hn true (congrFun he _),.inl (B.kills _)⟩,B.kills _,h.ne,h.cost,h.fixed⟩

lemma zero_out (j k) : eval₂Hom p ξ (B.out j k) = 0 := by
  rw [out,eval_mul]
  change (A.B ξ *ᵥ B.vec k) _ = _
  rw [A.right,B.normal]; rfl

lemma zero_six (i) : eval₂Hom p ξ (B.six i) = 0 := by
  obtain ⟨j,rfl|rfl⟩ := columns i <;> simp [six,B.zero_out]

end Board

end Gromov.Curved.Conormal.Quadratic
end
