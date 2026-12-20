module

public import wave3.smooth_targets.saturation

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace Wave3.SmoothTargets

open Gromov Gromov.Jets Gromov.Curved.Conormal Gromov.CurvedNonlinear
open Ambient Quadratic Eleven Module

variable {n q d : ℕ} {K ν : Type} [Field K] [CharZero K] [Fintype ν]
    {p : Pol n q →+* K} {ξ : Fin n → K} {A : Adapter p ν}

/-- If one component can still be altered while fixing any finite set of base
samples, correct every lifted partial derivative along that vertical direction.
A second component already has zero derivative by normalization. -/
lemma save_one (hm : mobile (RingHom.ker p)) {j : Fin n} (hj : ξ j = 1)
    (h : ∀ s : Finset (Pol n q), ∃ δ : Derivation ℚ K K,
      (∀ f ∈ s, δ (p f) = 0) ∧ ∃ i, δ (ξ i) ≠ 0) :
    Slice.Freedom p ξ (n-2) := by
  classical
  intro ι E _ _ _ f t ht w
  obtain ⟨δ, hδ, k, hk⟩ := h (Finset.univ.image f)
  have hkj : k ≠ j := by
    rintro rfl
    exact hk (by rw [hj, Derivation.map_one_eq_zero])
  choose v hv using fun i => extend (p := p) (Slice.partialAt (t i).1 (t i).2)
    (fun g hg => hm _ _ (ht i) g hg)
  let u (i : ι) := v i - (v i (ξ k) / δ (ξ k)) • δ
  have huk (i : ι) : u i (ξ k) = 0 := by
    change v i (ξ k) - (v i (ξ k) / δ (ξ k)) * δ (ξ k) = 0
    rw [div_mul_cancel₀ _ hk, sub_self]
  let D (x : E) := ∑ i, w i x • u i
  have hd (x : E) (y : K) : D x y = ∑ i, w i x * u i y := by
    let L : Derivation ℚ K K →ₗ[K] K :=
      { toFun := fun d => d y, map_add' := by intros; rfl, map_smul' := by intros; rfl }
    change L (D x) = _
    unfold D
    rw [map_sum]
    exact Finset.sum_congr rfl fun _ _ => rfl
  let e : Fin (n-2) ≃ {i : Fin n // i ∉ ({k,j} : Finset (Fin n))} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_subtype_compl, Fintype.card_coe]; simp [hkj])
  let obs : E →ₗ[K] (Fin (n-2) → K) :=
    { toFun := fun x i => D x (ξ (e i))
      map_add' := by intros; ext; simp [hd,add_mul,Finset.sum_add_distrib]
      map_smul' := by intros; ext; simp [hd,mul_assoc,Finset.mul_sum] }
  refine ⟨obs,fun x hx => ⟨D x,fun i => ?_,fun l => ?_⟩⟩
  · by_cases hi : i = j
    · rw [hi,hj,Derivation.map_one_eq_zero]
    by_cases hi' : i = k
    · simp [hd, hi', huk]
    obtain ⟨a,ha⟩ := e.surjective ⟨i,by simp [hi, hi']⟩
    have hh : D x (ξ (e a)) = 0 := congrFun hx a
    rw [ha] at hh
    exact hh
  rw [hd]
  apply Finset.sum_congr rfl
  intro i _
  change w i x * (v i (p (f l)) - _ * δ (p (f l))) = _
  rw [hδ _ (Finset.mem_image_of_mem f (Finset.mem_univ l)),mul_zero,sub_zero,hv]
  rfl

variable [IsAlgClosed K]

theorem finite_support (B : Board A ξ d) (hn : 11 ≤ n) (hq : 0 < q)
    (h : ResidualPoint5 B) :
    ∃ s : Finset (Pol n q), ∀ δ : Derivation ℚ K K,
      (∀ f ∈ s, δ (p f) = 0) → ∀ i, δ (ξ i) = 0 := by
  by_contra! hbad
  obtain ⟨j,hj⟩ := h.normalized
  exact no_saving B hn hq ⟨h, save_one h.free hj hbad⟩

theorem rigidity : Rigidity := by
  intro n q d K ν _ _ _ _ p ξ A B hn hq h δ hδ
  obtain ⟨s,hs⟩ := finite_support B hn hq h
  exact hs δ fun f _ => hδ f

end Wave3.SmoothTargets
end
