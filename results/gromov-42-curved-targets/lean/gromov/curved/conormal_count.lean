module

public import gromov.curved.conormal_pairs

@[expose] public section

/-! Rank accounting for compatible field derivatives. Two independent kernel vectors can be moved independently by varying the matrix. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal
open MvPolynomial

open Matrix Module
variable {σ ι ν κ R K : Type} [CommRing R] [Field K] [Fintype σ] [DecidableEq σ]


open LinearMap
variable {E Y Z : Type} [AddCommGroup E] [AddCommGroup Y] [AddCommGroup Z]
    [Module K E] [Module K Y] [Module K Z]
    [Module.Finite K E] [Module.Finite K Y] [Module.Finite K Z]

lemma output_bound {d : ℕ} (obs : E →ₗ[K] (Fin d → K)) (g : E →ₗ[K] Y)
    (hg : Function.Surjective g) (L : Submodule K Y)
    (h : ∀ x, obs x = 0 → g x ∈ L) :
    finrank K Y ≤ d + finrank K L := by
  let f := L.mkQ.comp g
  have hs : Function.Surjective f := L.mkQ_surjective.comp hg
  have he : ker obs ≤ ker f := by
    intro x hx
    exact (Submodule.Quotient.mk_eq_zero L).mpr (h x hx)
  have ht := Submodule.finrank_mono he
  have ha := obs.finrank_range_add_finrank_ker
  have hb := f.finrank_range_add_finrank_ker
  rw [range_eq_top.mpr hs,finrank_top] at hb
  have hc := (range obs).finrank_le
  rw [finrank_pi,Fintype.card_fin] at hc
  have hd := L.finrank_quotient_add_finrank
  omega

omit [Module.Finite K Y] in
lemma one_loss (M : E →ₗ[K] Y) (b : E) (hb : b ≠ 0) (h : M b = 0) :
    finrank K (range M) + 1 ≤ finrank K E := by
  have hpos : 0 < finrank K (ker M) := by
    have hh : (⟨b,h⟩ : ker M) ≠ 0 := fun he => hb (congrArg Subtype.val he)
    have : Nontrivial (ker M) := ⟨_,_,hh⟩
    exact finrank_pos
  have := M.finrank_range_add_finrank_ker
  omega

omit [Module.Finite K Y] in
lemma two_loss (M : E →ₗ[K] Y) (b c : E) (hc : c ≠ 0) (hn : ∀ r : K, r • c ≠ b)
    (h : M b = 0) (k : M c = 0) : finrank K (range M) + 2 ≤ finrank K E := by
  let x : ker M := ⟨b,h⟩
  let y : ker M := ⟨c,k⟩
  have hl : LinearIndependent K ![x,y] := by
    rw [linearIndependent_fin2]
    exact ⟨fun he => hc (congrArg Subtype.val he),fun r he => hn r (congrArg Subtype.val he)⟩
  have hh := hl.fintype_card_le_finrank
  rw [Fintype.card_fin] at hh
  have := M.finrank_range_add_finrank_ker
  omega

variable {b c : σ → K} {t : σ}

omit [DecidableEq σ] in
lemma independent_change (hb : b t ≠ 0) (hc : c t = 0) (hn : c ≠ 0) (u v : ν → K) :
    ∃ B : Matrix ν σ K, B *ᵥ b = u ∧ B *ᵥ c = v := by
  classical
  obtain ⟨a,ha⟩ : ∃ a, c a ≠ 0 := by by_contra! h; exact hn (funext h)
  let k := fun i => v i / c a
  let l := fun i => (u i - k i * b a) / b t
  let B : Matrix ν σ K := Matrix.of fun i j =>
    (if j = t then l i else 0) + (if j = a then k i else 0)
  have he (z : σ → K) (i) : (B *ᵥ z) i = l i * z t + k i * z a := by
    simp [B,mulVec,dotProduct,add_mul,ite_mul,Finset.sum_add_distrib]
  exact ⟨B,funext fun i => by rw [he]; simp [l,div_mul_cancel₀ _ hb],
    funext fun i => by rw [he,hc]; simp [k,div_mul_cancel₀ _ ha]⟩

def outputs (b c : σ → K) (S T : Submodule K (ν → K)) :
    Matrix ν σ K →ₗ[K] ((ν → K) ⧸ S) × ((ν → K) ⧸ T) where
  toFun := fun M => (S.mkQ (M *ᵥ b),T.mkQ (M *ᵥ c))
  map_add' := by intros; simp [add_mulVec]
  map_smul' := by intros; simp [smul_mulVec]

omit [DecidableEq σ] in
lemma outputs_onto (hb : b t ≠ 0) (hc : c t = 0) (hn : c ≠ 0)
    (S T : Submodule K (ν → K)) : Function.Surjective (outputs b c S T) := by
  rintro ⟨y,z⟩
  obtain ⟨u,hu⟩ := S.mkQ_surjective y
  obtain ⟨v,hv⟩ := T.mkQ_surjective z
  obtain ⟨B,he,hf⟩ := independent_change hb hc hn u v
  exact ⟨B,by simp only [outputs,coe_mk,AddHom.coe_mk,he,hf,hu,hv]⟩

variable [CharZero K]
def Budget (d : ℕ) (M : Matrix ν σ K) :=
  ∃ obs : Matrix ν σ K →ₗ[K] (Fin d → K), ∀ B, obs B = 0 →
    ∃ δ : Derivation ℚ K K, ∀ i j, δ (M i j) = B i j

omit [DecidableEq σ] in
lemma differentiate {M B : Matrix ν σ K} (δ : Derivation ℚ K K)
    (h : ∀ i j, δ (M i j) = B i j) (z : σ → K) (hz : M *ᵥ z = 0) :
    B *ᵥ z = M *ᵥ (fun i => -δ (z i)) := by
  ext i
  have he := congrArg δ (congrFun hz i)
  simp only [mulVec,dotProduct,map_sum,Derivation.leibniz,smul_eq_mul,h,
    Finset.sum_add_distrib,Pi.zero_apply,map_zero] at he
  simp only [mulVec,dotProduct,mul_neg,Finset.sum_neg_distrib]
  rw [← eq_neg_of_add_eq_zero_right he]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

end Gromov.Curved.Conormal
end
