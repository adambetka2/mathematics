module

public import MixedDecomposition.GeneralPosition

@[expose] public section
noncomputable section
set_option autoImplicit false

open Finset Filter Topology

namespace Wave3.Mixed.Adjoint

open Gromov Gromov.Jets Gromov.Jets.RealChart HigherOrderPDE HigherOrderPDE.Waring Wave3.Pullbacks Module LinearMap
open scoped ContDiff
variable {n a b d k : ℕ}

def pair (e : Stress n) : Stress n →ₗ[ℝ] ℝ where
  toFun x := x ⬝ᵥ e
  map_add' _ _ := add_dotProduct _ _ _
  map_smul' _ _ := smul_dotProduct _ _ _

def vertical (e : Stress n) (i : Fin n) : Direction n →ₗ[ℝ] ℝ where
  toFun u := pair e (link i u)
  map_add' v w := by rw [link_add,map_add]
  map_smul' c v := by rw [link_scale,map_smul]; rfl

def inactive (U : Fin a → Direction n) (e : Stress n) :=
  Finset.univ.filter fun r => ∀ i, vertical e i (U r) = 0

lemma total {I T : Type} [Fintype I] [Fintype T] {v : I → T → ℝ}
    (h : LinearIndependent ℝ v) (hd : Fintype.card I = Fintype.card T)
    (F : (T → ℝ) →ₗ[ℝ] ℝ) (hz : ∀ i, F (v i) = 0) : ∀ u, F u = 0 := by
  have he : Submodule.span ℝ (Set.range v) = ⊤ := Submodule.eq_top_of_finrank_eq (by
    rw [finrank_span_eq_card h,finrank_pi,hd])
  have hs : Submodule.span ℝ (Set.range v) ≤ F.ker :=
    Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact hz i)
  rw [he] at hs
  exact fun u => hs Submodule.mem_top

lemma pair_zero {e : Stress n} (hp : ∀ u, pair e u = 0) : e = 0 := by
  funext t
  change e t = 0
  have hh : Pi.single t (1 : ℝ) ⬝ᵥ e = 0 := hp _
  rwa [single_dotProduct,one_mul] at hh

lemma vertical_zero {e : Stress n} (h : ∀ i u, vertical e i u = 0) : e = 0 := by
  funext t
  induction t using Sym2.inductionOn with
  | _ i j =>
    have hh : link i (Pi.single j (1 : ℝ)) ⬝ᵥ e = 0 := h i _
    by_cases he : j = i
    · subst j
      have hd : link i (Pi.single i (1 : ℝ)) =
          Pi.single (Sym2.mk i i) 1 + Pi.single (Sym2.mk i i) 1 := by
        funext s
        induction s using Sym2.inductionOn with
        | _ x y => simp [link_apply,Pi.single_apply]; split_ifs <;> simp_all
      rw [hd,add_dotProduct,single_dotProduct,one_mul] at hh
      change e (Sym2.mk i i) = 0
      linarith
    · rwa [link_single he,single_dotProduct,one_mul] at hh

variable {l : Fin n} {U : Fin a → Direction n}

theorem Position.recover (h : Position l U) (ha : a ≤ slots n)
    {e : Stress n} (he : e ≠ 0) (hz : ∀ i, pair e (quad (U i)) = 0) :
    LinearIndependent ℝ (family l U (inactive U e)) := by
  let J := inactive U e
  have hv (r : Fin a) (hr : r ∈ J) := (Finset.mem_filter.mp hr).2
  have hn : J.card < n := by
    by_contra! hle
    obtain ⟨S,hS,hcard⟩ := Finset.exists_subset_card_eq hle
    apply he
    apply vertical_zero
    intro i
    exact total (h.full S hcard) (by simp [hcard]) (vertical e i)
      (fun r => hv r.val (hS r.property) i)
  apply h.mixed J hn
  by_contra! hlt
  obtain ⟨S,hS,hcard⟩ := Finset.exists_subset_card_eq (show slots n - a ≤ J.card by omega)
  have hI := h.mixed S (by omega) (by omega)
  apply he
  apply pair_zero
  apply total hI (by rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_coe,symSlot_card];omega)
  rintro (r|r)
  · exact hz r
  · exact hv r.val (hS r.property) l

end Wave3.Mixed.Adjoint
end
