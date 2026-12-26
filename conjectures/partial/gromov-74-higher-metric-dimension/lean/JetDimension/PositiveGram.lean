module

public import JetDimension.NormalJets

@[expose] public section
noncomputable section
set_option autoImplicit false

open Finset Filter Topology

namespace Wave3.JetDimension.Graded

open Gromov Gromov.Jets Gromov.Jets.RealChart HigherOrderPDE HigherOrderPDE.Waring HigherOrderPDE.HigherIsometric Module LinearMap
open scoped ContDiff
variable {n q m d k : ℕ}


variable {T R : Type} [Fintype T] [Fintype R]

lemma spanning_waves (A : T → MI n) (ha : Function.Injective A) :
    ∃ U : Fin (Fintype.card T) → Vec n,
      Submodule.span ℝ (Set.range fun r i => wave (U r) (A i)) = ⊤ := by
  let P (u : Vec n) (i : T) := wave u (A i)
  have he : Submodule.span ℝ (Set.range P) = ⊤ := by
    refine power_span A ha (fun _ => 1) (fun _ => one_ne_zero) _ ?_
    exact Eventually.of_forall fun u => by
      simp only [mul_one]
      exact Submodule.subset_span (Set.mem_range_self (f := P) u)
  obtain ⟨U,hu⟩ := select P he
  exact ⟨U,hu.span_eq_top_of_card_eq_finrank' (by simp)⟩

omit [Fintype R] in
lemma zero_on_span (V : R → T → ℝ) (hv : Submodule.span ℝ (Set.range V) = ⊤)
    (g : T → ℝ) (h : ∀ r, ∑ i, g i * V r i = 0) : ∀ i, g i = 0 := by
  classical
  let f : (T → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun x => ∑ i, g i * x i
      map_add' := by intros; simp [mul_add,Finset.sum_add_distrib]
      map_smul' := by intros; simp [Finset.mul_sum,mul_left_comm] }
  have hk : Submodule.span ℝ (Set.range V) ≤ f.ker :=
    Submodule.span_le.mpr (by rintro _ ⟨r,rfl⟩; exact h r)
  intro i
  have hh : f (Pi.single i 1) = 0 := hk (by rw [hv]; exact Submodule.mem_top)
  simpa [f,Pi.single_apply] using hh

lemma gram_apply (A : T → Ambient q) (g : T → ℝ) :
    inner ℝ (∑ i, g i • A i) (∑ i, g i • A i) =
      ∑ i, ∑ j, g i * g j * inner ℝ (A i) (A j) := by
  rw [sum_inner]
  simp only [inner_sum,real_inner_smul_left,real_inner_smul_right,← mul_assoc]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm (g j)]

lemma gram_add (A B : T → Ambient q) (P : R → T → ℝ) (s : ℝ)
    (h : ∀ i j, inner ℝ (A i) (A j) - inner ℝ (B i) (B j) = s * ∑ r, P r i * P r j)
    (g : T → ℝ) :
    inner ℝ (∑ i, g i • A i) (∑ i, g i • A i) -
      inner ℝ (∑ i, g i • B i) (∑ i, g i • B i) =
      s * ∑ r, (∑ i, g i * P r i)^2 := by
  rw [gram_apply,gram_apply,← Finset.sum_sub_distrib]
  simp only [← Finset.sum_sub_distrib,← mul_sub,h]
  simp only [pow_two,Finset.mul_sum,Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma gram_force (A B : T → Ambient q) (V : R → T → ℝ)
    (hv : Submodule.span ℝ (Set.range V) = ⊤) (c : T → ℝ) {s : ℝ} (hs : 0 < s)
    (h : ∀ i j, inner ℝ (A i) (A j) - inner ℝ (B i) (B j) =
      s * ∑ r, c i * V r i * (c j * V r j)) (g : T → ℝ) (hg : ∑ i, g i • A i = 0) :
    ∀ i, g i * c i = 0 := by
  have he := gram_add A B (fun r i => c i * V r i) s h g
  rw [hg,inner_zero_left,zero_sub] at he
  have hh := le_trans he.symm.le (neg_nonpos.mpr real_inner_self_nonneg)
  have hsum := nonpos_of_mul_nonpos_right hh hs
  have hz := le_antisymm hsum (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hr := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hz
  refine zero_on_span V hv (fun i => g i * c i) ?_
  intro r
  simpa [mul_assoc] using hr r (Finset.mem_univ _)


def active (i : Steps n (d+1)) : ℝ := if deg (key i) = d+1 then 1 else 0

lemma independent_next {z : Jet n (Fin q) ℝ} (h : independent d z)
    (ht : ∀ g : Steps n (d+1) → ℝ, (∑ i, g i • vector z (key i)) = 0 →
      ∀ i, g i * active i = 0) : independent (d+1) z := by
  let e (i : Steps n d) : Steps n (d+1) := ⟨i.1.castSucc,i.2⟩
  have he (i : Steps n d) : key (e i) = key i := rfl
  have hi : Function.Injective e := fun i j heq =>
    key_inj (by rw [← he,heq,he])
  apply Fintype.linearIndependent_iff.mpr
  intro g hg
  have hz (i : Steps n (d+1)) (h' : i ∉ Set.range e) : g i = 0 := by
    have hh : deg (key i) = d+1 := by
      by_contra hne
      obtain ⟨j,hj⟩ := embed_key (j := d) (a := key i) (by simp)
        (by rw [deg_key] at *; omega)
      exact h' ⟨j,key_inj ((he _).trans hj)⟩
    simpa [active,hh] using ht g hg i
  have hl : ∑ i, g (e i) • vector z (key i) = 0 :=
    (Fintype.sum_of_injective e hi _ (fun i => g i • vector z (key i))
      (fun i hi => by rw [hz i hi,zero_smul]) (fun i => rfl)).trans hg
  intro i
  by_cases hh : i ∈ Set.range e
  · obtain ⟨j,rfl⟩ := hh
    exact Fintype.linearIndependent_iff.mp h (g ∘ e) hl j
  · exact hz i hh
end Wave3.JetDimension.Graded
end
