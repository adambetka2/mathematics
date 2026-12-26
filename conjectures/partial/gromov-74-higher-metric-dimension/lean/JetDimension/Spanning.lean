module

public import JetDimension.Frequencies

@[expose] public section
noncomputable section
set_option autoImplicit false

open Finset Filter Topology

namespace Wave3.JetDimension.Graded

open Gromov Gromov.Jets Gromov.Jets.RealChart HigherOrderPDE HigherOrderPDE.Waring HigherOrderPDE.HigherIsometric Module LinearMap
open scoped ContDiff
variable {n q m d k : ℕ}

variable {T : Type} [Fintype T]

lemma coordinate_sum [DecidableEq T] (f : (T → ℝ) →ₗ[ℝ] ℝ) (x : T → ℝ) :
    f x = ∑ t, x t * f (Pi.single t 1) := by
  have he : ∑ t, x t • (Pi.single t 1 : T → ℝ) = x := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  simpa only [map_sum,map_smul,smul_eq_mul] using (congrArg f he).symm

lemma power_span (A : T → MI n) (hin : Function.Injective A)
    (c : T → ℝ) (hc : ∀ i, c i ≠ 0) (V : Submodule ℝ (T → ℝ))
    (h : ∀ᶠ u in 𝓝 (0 : Vec n), (fun i => wave u (A i) * c i) ∈ V) :
    V = ⊤ := by
  classical
  by_contra hn
  obtain ⟨f,hf,he⟩ := V.exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr hn)
  have hz : ∀ i, c i * f (Pi.single i 1) = 0 := by
    apply local_wave_identity A hin
    filter_upwards [h] with u hu
    have hh := LinearMap.mem_ker.mp (he hu)
    rw [coordinate_sum] at hh
    simpa only [mul_assoc] using hh
  apply hf
  apply LinearMap.ext
  intro x
  rw [coordinate_sum]
  exact Finset.sum_eq_zero fun i _ =>
    mul_eq_zero_of_right _ ((mul_eq_zero.mp (hz i)).resolve_left (hc i))

lemma select {I : Type} (P : I → T → ℝ)
    (h : Submodule.span ℝ (Set.range P) = ⊤) :
    ∃ U : Fin (Fintype.card T) → I, LinearIndependent ℝ (P ∘ U) := by
  classical
  obtain ⟨S,hS,he,hi⟩ := exists_linearIndependent ℝ (Set.range P)
  let B : Module.Basis S ℝ (T → ℝ) := Module.Basis.mk hi (by
    rw [Subtype.range_coe_subtype,Set.ofPred_mem_eq,he,h])
  let _ : Fintype S := FiniteDimensional.fintypeBasisIndex B
  have hc : Fintype.card S = Fintype.card T := (finrank_eq_card_basis B).symm.trans (finrank_pi _)
  let e := (Fintype.equivFinOfCardEq hc).symm
  choose U hU using fun j => hS (e j).property
  refine ⟨U,?_⟩
  rw [show P ∘ U = Subtype.val ∘ e from funext hU]
  exact hi.comp _ e.injective

def carrier (k : ℕ) (u : Vec n) : (T → ℝ) →ₗ[ℝ] Output n k T where
  toFun x p := x p.1 * wave u (coord p.2)
  map_add' x y := by ext; simp [add_mul]
  map_smul' c x := by ext; simp [mul_assoc]

lemma carrier_span (V : Submodule ℝ (Output n k T))
    (h : ∀ᶠ u in 𝓝 (0 : Vec n), ∀ v, carrier k u v ∈ V) :
    V = ⊤ := by
  classical
  have hb (t : T) : ∀ z : Box n k → ℝ,
      (fun p : T × Box n k => (Pi.single t (1 : ℝ) : T → ℝ) p.1 * z p.2) ∈ V := by
    let B : (Box n k → ℝ) →ₗ[ℝ] Output n k T :=
      { toFun := fun z p => (Pi.single t (1 : ℝ) : T → ℝ) p.1 * z p.2
        map_add' := by intros;ext;simp [mul_add]
        map_smul' := by intros;ext;simp [mul_left_comm] }
    have he : V.comap B = ⊤ := by
      apply power_span coord coord_injective (fun _ => 1) (fun _ => one_ne_zero)
      filter_upwards [h] with u hu
      simp only [mul_one]
      exact hu (Pi.single t 1)
    intro z
    exact show z ∈ V.comap B from he.symm ▸ Submodule.mem_top
  apply eq_top_iff.mpr
  intro z _
  have he : ∑ t : T, (fun p : T × Box n k =>
      (Pi.single t (1 : ℝ) : T → ℝ) p.1 * z (t,p.2)) = z := by
    funext ⟨s,b⟩
    simp [Finset.sum_apply,Pi.single_apply]
  rw [← he]
  exact V.sum_mem fun t _ => hb t (fun b => z (t,b))

lemma test_family (V : Submodule ℝ (Output n k T))
    (M : Vec n → Fin (Fintype.card T) → T → ℝ)
    (hm : Continuous M) (hi : LinearIndependent ℝ (M 0))
    (h : ∀ u i, carrier k u (M u i) ∈ V) : V = ⊤ := by
  apply carrier_span
  filter_upwards [(hm.tendsto 0).eventually hi.eventually] with u hu v
  have hs : Submodule.span ℝ (Set.range (M u)) = ⊤ := Submodule.eq_top_of_finrank_eq (by
    rw [finrank_span_eq_card hu,Fintype.card_fin,finrank_pi])
  have he : Submodule.span ℝ (Set.range (M u)) ≤ V.comap (carrier k u) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact h u i
  rw [hs] at he
  exact he Submodule.mem_top

end Wave3.JetDimension.Graded
end
