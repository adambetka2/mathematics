module

public import Gromov.CurvedNonlinear.Eleven.Prescribe5
public import Gromov.CurvedNonlinear.Remaining.GramFreedom

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Frontier

open Gromov.Curved.Conormal
open Quadratic Ambient Ambient.Adapter LinearMap Module Gromov.Jets MvPolynomial
open Many Mixed Coupled
open Pencil (raw reads brackets atSymbol_field samples)
open Gromov.CurvedNonlinear.SymbolPairClass
open Gromov.CurvedNonlinear.Eleven

variable {K : Type} [Field K] [CharZero K]

namespace Gram

abbrev Upper := {x : Quadratic.I × Quadratic.I // x.1 < x.2}

omit [CharZero K] in
lemma upper_extend (x : Upper → K) :
    ∃ G : Form K, skew G ∧ ∀ i : Upper, G i.1.1 i.1.2 = x i := by
  let G : Form K := fun i j => if h : i < j then x ⟨(i,j),h⟩
    else if h : j < i then - x ⟨(j,i),h⟩ else 0
  refine ⟨G, ?_, ?_⟩
  · intro i j
    rcases lt_trichotomy i j with h | rfl | h
    · simp [G, h, h.not_gt]
    · simp [G]
    · simp [G, h, h.not_gt]
  · rintro ⟨⟨i,j⟩,h⟩
    change i < j at h
    simp [G,h]

def variations (Ω : Form K) : Derivation ℚ K K →ₗ[K] (Upper → K) where
  toFun δ i := δ (Ω i.1.1 i.1.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma rank_bound {Ω : Form K} {E : Type} [AddCommGroup E] [Module K E] {n : ℕ}
    (L : E →ₗ[K] (Upper → K)) (hl : Function.Surjective L) (O : E →ₗ[K] (Fin n → K))
    (ho : finrank K (range O) ≤ 4) (h : ∀ v, O v = 0 → L v ∈ range (variations Ω)) :
    11 ≤ finrank K (range (variations Ω)) := by
  obtain ⟨P,hP⟩ := L.exists_rightInverse_of_surjective (range_eq_top.mpr hl)
  have he : ker (O.comp P) ≤ range (variations Ω) := by
    intro x hx
    have hu := h (P x) hx
    rwa [← LinearMap.comp_apply, hP, LinearMap.id_apply] at hu
  have ha := Submodule.finrank_mono he
  have hb := (O.comp P).finrank_range_add_finrank_ker
  have hc := Submodule.finrank_mono (range_comp_le_range P O)
  rw [finrank_pi, show Fintype.card Upper = 15 by decide] at hb
  omega

lemma variation {Ω : Form K} (hr : 11 ≤ finrank K (range (variations Ω))) (c : Fin 10 → K) :
    ∃ δ : Derivation ℚ K K, (∀ i, δ (c i) = 0) ∧ variations Ω δ ≠ 0 := by
  let T : Derivation ℚ K K →ₗ[K] (Fin 10 → K) :=
    { toFun := fun δ i => δ (c i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let L := (variations Ω).rangeRestrict
  obtain ⟨P,hP⟩ := L.exists_rightInverse_of_surjective
    (range_eq_top.mpr (by rintro ⟨_,x,rfl⟩; exact ⟨x,rfl⟩))
  have hi : ¬Function.Injective (T.comp P) := by
    intro hi
    have he := finrank_le_finrank_of_injective hi
    rw [finrank_pi, Fintype.card_fin] at he
    omega
  rw [injective_iff_map_eq_zero] at hi
  push Not at hi
  obtain ⟨x, hx, hn⟩ := hi
  refine ⟨P x, fun i => congrFun hx i, fun he => hn ?_⟩
  rw [← LinearMap.id_apply (R := K) x, ← hP]
  exact Subtype.ext he

lemma variation_fixed {Ω : Form K} (h : skew Ω) (δ : Derivation ℚ K K)
    (hQ : ∀ i j, δ (Qmat Ω i j) = 0) (hS : ∀ i j, δ (Smat Ω i j) = 0) :
    variations Ω δ = 0 := by
  have he := eq_buildForm_of_Qmat_Smat h (A := fun i => Qmat Ω i 0)
    (ax := fun i => Qmat Ω i 1) (C := fun i => Qmat Ω i 2)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) rfl
  have hh : δ ((1:K)/2) = 0 := by
    have hz := congrArg δ (show (2:K) * (1/2) = 1 by field_simp)
    rw [Derivation.leibniz, deriv_two, smul_zero, add_zero, smul_eq_mul, Derivation.map_one_eq_zero] at hz
    exact (mul_eq_zero.mp hz).resolve_left two_ne_zero
  have hf (i j : Idx) (k : Idx) : δ (skewOfFn (fun x => Qmat Ω x k) i j) = 0 := by
    fin_cases i <;> fin_cases j <;> simp [skewOfFn, hQ]
  funext t
  change δ (Ω t.1.1 t.1.2) = 0
  rw [he, buildForm_apply]
  unfold buildFormFn
  split <;> simp only [map_neg, map_sub, hS, hf, Derivation.leibniz, hh, smul_zero, add_zero,
    sub_zero, neg_zero]

end Gram


theorem bracket_wide {n q d : ℕ} {ν : Type} [Fintype ν]
    {p : Pol n q →+* K} {ξ : Fin n → K} {A : Adapter p ν} (B : Board A ξ d)
    (hn : 11 ≤ n) (hq : 0 < q) (h : ResidualPoint5 B) :
    Gram.Wide (Qmat B.omegaForm) (Smat B.omegaForm) := by
  classical
  have hc : n - 1 ≤ 2 * finrank K ((ν → K) ⧸ imageS A.mat ξ) + 4 := by
    have := h.room.sizes.1
    omega
  obtain ⟨O,ho,hs⟩ := h.room.control_budget hq hc h.budget
    (fun f : ↥(samples (brackets B)) => f.val)
  let L : ↥(raw A) →ₗ[K] (Gram.Upper → K) :=
    { toFun := fun v i => reads B v.val i.1.1 i.1.2
      map_add' := by intro x y; funext i; simp
      map_smul' := by intro r x; funext i; simp }
  have hl : Function.Surjective L := by
    intro x
    obtain ⟨G, hg, hx⟩ := Gram.upper_extend x
    obtain ⟨u, hu, he⟩ := steer5 B h.room hn hg
    refine ⟨⟨u,hu⟩, ?_⟩
    funext i
    change reads B u i.1.1 i.1.2 = x i
    rw [he, hx]
  have hr : 11 ≤ finrank K (range (Gram.variations B.omegaForm)) := by
    apply Gram.rank_bound L hl O ho
    intro v hv
    obtain ⟨δ, hi, hδ⟩ := hs v hv
    exact ⟨δ, funext fun i => atSymbol_field (F := brackets B) (v := v.val) δ hi
      (fun f hm => hδ ⟨f,hm⟩) i.1.1 i.1.2⟩
  intro c
  obtain ⟨δ, he, hne⟩ := Gram.variation hr c
  exact ⟨δ, he, fun h₀ => hne (Gram.variation_fixed form_skew δ h₀.1 h₀.2)⟩

end Gromov.CurvedNonlinear.Frontier
end
