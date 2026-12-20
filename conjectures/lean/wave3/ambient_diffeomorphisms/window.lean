module
public import wave3.ambient_diffeomorphisms.estimate
@[expose] public section
noncomputable section
namespace Wave3.Ambient
open Gromov.Targets Set Filter Topology
open scoped ContDiff Manifold NNReal
variable {n q : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
variable {X Y : M → R q}

variable {ι : Type} [Fintype ι]
lemma windows [Nonempty M] (c : ι → Chart n M) (K : ι → Set M)
    (ε : ι → ℝ) (hk : ∀ i, IsCompact (K i)) (hi : ∀ i, K i ⊆ (c i).val.source)
    (hp : ∀ i, 0 < ε i) :
    ∃ w : Window n M, ∀ X Y : M → R q, Close w (localMap X) (localMap Y) →
      ∀ i, ∀ x ∈ K i, ‖jet 1 (localMap X (c i)) ((c i).val x) -
        jet 1 (localMap Y (c i)) ((c i).val x)‖ < ε i := by
  classical
  let m := Fintype.card ι
  let r : ι ≃ Fin m := Fintype.equivFin _
  let a := Classical.arbitrary M
  let d : Chart n M := ⟨chartAt (R n) a,chart_mem_atlas _ _⟩
  let w : Window n M := {
    order := 1
    chart := fun j => if h : j < m then c (r.symm ⟨j,h⟩) else d
    K := fun j => if h : j < m then K (r.symm ⟨j,h⟩) else ∅
    compact := fun j => by split; exact hk _; exact isCompact_empty
    inside := fun j => by split; exact hi _; exact empty_subset _
    localFinite := by
      intro x
      refine ⟨univ,univ_mem,(Finset.range m).finite_toSet.subset ?_⟩
      intro j hj
      change ((if h : j < m then K (r.symm ⟨j,h⟩) else ∅) ∩ univ).Nonempty at hj
      by_cases h : j < m
      · exact Finset.mem_range.mpr h
      · simp [h] at hj
    eps := fun j => if h : j < m then ε (r.symm ⟨j,h⟩) else 1
    pos := fun j => by split; exact hp _; exact zero_lt_one }
  refine ⟨w,fun X Y h i x hx => ?_⟩
  have H := h (r i).val x
  simpa [w,(r i).isLt,hx] using H

lemma compact_sum (g : ι → R q → R q) (h : ∀ i, HasCompactSupport (g i)) :
    HasCompactSupport (fun x => ∑ i, g i x) := by
  rw [show (fun x => ∑ i, g i x) = ∑ i, g i by funext x; rw [Finset.sum_apply]]
  suffices ∀ s : Finset ι, HasCompactSupport (∑ i ∈ s, g i) from this _
  intro s
  classical
  induction s using Finset.induction_on with
  | empty => simp [HasCompactSupport]
  | @insert i s hi ih => rw [Finset.sum_insert hi]; exact (h i).add ih

lemma extension [Nonempty M] (hx : SmoothMap n X) (P : ι → Patch n X)
    (φ : ι → R q → ℝ) (hf : ∀ i, ContDiff ℝ ∞ (φ i))
    (hs : ∀ i, tsupport (φ i) ⊆ (P i).V) (ht : ∀ x, ∑ i, φ i (X x) = 1) :
    ∃ w : Window n M, ∀ Y : M → R q, SmoothMap n Y → Close w (localMap X) (localMap Y) →
      ∃ F : R q ≃ₜ R q, ContDiff ℝ ∞ (F : R q → R q) ∧ ContDiff ℝ ∞ (F.symm : R q → R q) ∧
        HasCompactSupport (fun y => F y - y) ∧ F ∘ X = Y := by
  let δ : ℝ := (1/2) / ((Fintype.card ι : ℝ)+1)
  have hd : 0 < δ := by unfold δ; positivity
  choose K ε hk hi hp h using fun i => estimate (P i) (hf i) (hs i) hx hd
  obtain ⟨w,hw⟩ := windows (q := q) (fun i => (P i).c) K ε hk hi hp
  refine ⟨w,fun Y hy he => ?_⟩
  let g := fun i => part (P i) (φ i) Y
  let u := fun y => ∑ i, g i y
  have H (i) := h i Y hy (hw X Y he i)
  have hu : ContDiff ℝ ∞ u := ContDiff.sum fun i _ => (H i).1
  have hb (y) : ‖fderiv ℝ u y‖ ≤ 1/2 := by
    unfold u
    rw [fderiv_fun_sum (fun i _ => (H i).1.differentiable (by simp) y)]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun i _ => (H i).2.2 y)).trans ?_)
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    have e : ((Fintype.card ι : ℝ)+1) * δ = 1/2 := mul_div_cancel₀ _ (by positivity)
    linarith
  obtain ⟨F,hF,h₁,h₂⟩ := shift hu hb
  refine ⟨F,h₁,h₂,?_,?_⟩
  · have eq : (fun y => F y - y) = u := by funext y; simp [hF]
    rw [eq]; exact compact_sum g fun i => (H i).2.1
  funext x
  have eg (i) : g i (X x) = φ i (X x) • (Y x - X x) := by
    by_cases hz : φ i (X x) = 0
    · simp [g,part,hz]
    have hv := hs i (subset_closure (Function.mem_support.mpr hz))
    simp [g,part,localMap,(P i).retract x hv]
  simp only [Function.comp_apply,hF,u,eg,← Finset.sum_smul,ht,one_smul]
  abel
end Wave3.Ambient
