module

public import WeightedPullbacks.FormalMetrics
public import Mathlib.LinearAlgebra.Matrix.DotProduct

@[expose] public section
noncomputable section
set_option autoImplicit false

open Finset Filter Topology

namespace Wave3.Pullbacks.Frame

open Gromov Gromov.Jets Gromov.Jets.RealChart HigherOrderPDE HigherOrderPDE.Waring Module LinearMap
open scoped ContDiff
variable {n a d k : ℕ}

abbrev Shape (n d : ℕ) := SymSlotP n 2 → Vec d

def traceForm (B : Shape n d) : Vec d →ₗ[ℝ] Form n where
  toFun v t := v ⬝ᵥ B t
  map_add' v w := by ext; simp [add_dotProduct]
  map_smul' s v := by ext; simp [smul_dotProduct]

structure Gauss (Q : Submodule ℝ (Vec d)) (B : Shape n d) : Prop where
  normal : ∀ t, B t ∈ Q
  commute : ∀ i j k l, B (slotOf i j) ⬝ᵥ B (slotOf k l) =
    B (slotOf i k) ⬝ᵥ B (slotOf j l)

lemma square_slot (u : Vec n) (i j : Fin n) : square u (slotOf i j) = u i * u j := by
  rcases indices i j with ⟨h,g⟩|⟨h,g⟩ <;> simp [square,h,g,mul_comm]

def addShape (B : Shape n d) (v : Vec d) (u : Vec n) : Shape n d :=
  fun t => B t + square u t • v

variable {Q : Submodule ℝ (Vec d)} {B : Shape n d} {v : Vec d}

lemma add_gauss (h : Gauss Q B) (hv : v ∈ Q) (h0 : traceForm B v = 0) (u : Vec n) :
    Gauss Q (addShape B v u) := by
  have he (t) : v ⬝ᵥ B t = 0 := congrFun h0 t
  have he' (t) : B t ⬝ᵥ v = 0 := (dotProduct_comm _ _).trans (he t)
  refine ⟨fun t => Q.add_mem (h.normal t) (Q.smul_mem _ hv),?_⟩
  intro i j k l
  simp only [addShape,add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,
    square_slot, he, he', smul_eq_mul,h.commute i j k l]
  ring

lemma trace_add (B : Shape n d) (v : Vec d) (u : Vec n) (w : Vec d) :
    traceForm (addShape B v u) w = traceForm B w + (w ⬝ᵥ v) • square u := by
  ext
  simp [traceForm,addShape,dotProduct_add,dotProduct_smul,mul_comm]

lemma add_range (hv : v ∈ Q) (hne : v ≠ 0) (h0 : traceForm B v = 0) (u : Vec n) :
    Q.map (traceForm (addShape B v u)) =
      Q.map (traceForm B) ⊔ Submodule.span ℝ {square u} := by
  let S := Q.map (traceForm (addShape B v u))
  have hs : square u ∈ S := by
    have hh : traceForm (addShape B v u) v ∈ S := Submodule.mem_map_of_mem hv
    rw [trace_add,h0,zero_add] at hh
    have hm := S.smul_mem (v ⬝ᵥ v)⁻¹ hh
    rwa [inv_smul_smul₀ (mt dotProduct_self_eq_zero.mp hne)] at hm
  refine le_antisymm ?_ (sup_le ?_ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hs)))
  · rintro _ ⟨w, hw, rfl⟩
    rw [trace_add]
    exact Submodule.mem_sup.mpr ⟨_, Submodule.mem_map_of_mem hw, _,
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _)),rfl⟩
  · rintro _ ⟨w,hw,rfl⟩
    have he := S.sub_mem (Submodule.mem_map_of_mem hw :
      traceForm (addShape B v u) w ∈ S) (S.smul_mem (w ⬝ᵥ v) hs)
    rwa [trace_add,add_sub_cancel_right] at he

lemma fresh_normal (h : finrank ℝ (Q.map (traceForm B)) < finrank ℝ Q) :
    ∃ v : Vec d, v ∈ Q ∧ v ≠ 0 ∧ traceForm B v = 0 := by
  let A := (traceForm B).comp Q.subtype
  have he : finrank ℝ A.range < finrank ℝ Q := by
    unfold A
    rw [range_comp,Submodule.range_subtype]
    exact h
  have hn : ¬Function.Injective A := by
    intro hi
    rw [finrank_range_of_inj hi] at he
    exact lt_irrefl _ he
  rw [injective_iff_map_eq_zero] at hn
  push Not at hn
  obtain ⟨v,hv,hn⟩ := hn
  exact ⟨v.val,v.property,fun hh => hn (Subtype.ext hh),hv⟩

lemma shape_rank (P : Submodule ℝ (Form n)) (Q : Submodule ℝ (Vec d))
    (m : ℕ) (hm : m ≤ finrank ℝ Q) :
    ∃ B : Shape n d, Gauss Q B ∧ finrank ℝ (Q.map (traceForm B)) ≤ m ∧
      min (finrank ℝ P + m) (symDim n 2) ≤ finrank ℝ (P ⊔ Q.map (traceForm B) : Submodule ℝ (Form n)) := by
  induction m with
  | zero =>
    have he : traceForm (0 : Shape n d) = 0 := by ext; simp [traceForm]
    refine ⟨0,⟨fun t => Q.zero_mem, fun i j k l => rfl⟩,?_⟩
    rw [he]
    simp
    exact Or.inl (Submodule.finrank_mono le_sup_left)
  | succ m ih =>
    obtain ⟨B,hB,hr,ht⟩ := ih (by omega)
    let T := P ⊔ Q.map (traceForm B)
    by_cases h : symDim n 2 ≤ finrank ℝ T
    · exact ⟨B,hB,hr.trans m.le_succ,(min_le_right _ _).trans h⟩
    obtain ⟨u,hu⟩ := square_outside T (by omega)
    obtain ⟨v,hv,hne,h0⟩ := fresh_normal (B := B) (Q := Q) (lt_of_lt_of_le (Nat.lt_succ_of_le hr) hm)
    have hq : square u ∉ Q.map (traceForm B) := fun he => hu (Submodule.mem_sup_right he)
    refine ⟨_, add_gauss hB hv h0 u, ?_⟩
    rw [add_range hv hne h0 u, ← sup_assoc,
      Submodule.finrank_sup_span_singleton hq,Submodule.finrank_sup_span_singleton hu]
    change ¬ symDim n 2 ≤ finrank ℝ (P ⊔ Q.map (traceForm B) : Submodule ℝ (Form n)) at h
    unfold T at *
    omega


lemma shapes (l : Fin n) (c : Assignment a d) (hc : Used c) (h : symDim n 2 ≤ a+d) :
    ∃ (U : Columns n d) (B : Shape n d),
      Function.Surjective (project U) ∧ Gauss (project U).ker B ∧
      (planes c l U).range ⊔ (project U).ker.map (traceForm B) = ⊤ := by
  obtain ⟨V,_,hv⟩ := weight_rank l hc a le_rfl
  have hd := enough c hc h
  obtain ⟨U,hu,hv'⟩ := perturb c l V hd
  let P := (planes c l U).range
  let Q := (project U).ker
  have h₁ := (project U).finrank_range_add_finrank_ker
  rw [range_eq_top.mpr hu,finrank_top,finrank_pi,finrank_pi,Fintype.card_fin,Fintype.card_fin] at h₁
  obtain ⟨B,hB,_,hr⟩ := shape_rank P Q (finrank ℝ Q) le_rfl
  refine ⟨U,B,hu,hB,?_⟩
  apply Submodule.eq_top_of_finrank_eq
  exact le_antisymm (Submodule.finrank_le _) (le_trans (by
    rw [dim_form]
    change finrank ℝ _ ≤ finrank ℝ P at hv'
    change n + finrank ℝ Q = d at h₁
    omega) hr)

lemma rich_of_shapes {c : Assignment a d} {l : Fin n} {z : Maps n d} {B : Shape n d}
    (hu : Function.Surjective (project (gradient z)))
    (hz : ∀ t r, second z r t = B t r)
    (ht : (planes c l (gradient z)).range ⊔ (project (gradient z)).ker.map (traceForm B) = ⊤) :
    Rich c l z := by
  refine ⟨hu, fun g => ?_⟩
  have hm : g ∈ (planes c l (gradient z)).range ⊔ (project (gradient z)).ker.map (traceForm B) :=
    ht.symm ▸ Submodule.mem_top
  obtain ⟨_,⟨⟨p,w⟩,rfl⟩,_,⟨v,hv,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hm
  let s : ℝ := -1/2
  refine ⟨p,w,s • v, Submodule.smul_mem _ s hv, ?_⟩
  funext t
  change _ = _ + _ + (2 : ℝ) * (∑ r, (s • v) r • second z r) t
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,hz,traceForm,LinearMap.coe_mk,
    AddHom.coe_mk,dotProduct,mul_assoc,← Finset.mul_sum,s]
  ring

end Wave3.Pullbacks.Frame
end
