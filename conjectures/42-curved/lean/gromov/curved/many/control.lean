module

public import gromov.curved.many.sampling

@[expose] public section

/-! All changes fixing the normal matrix face one common family of residual constraints, even when testing all triples at once. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Many

open Quadratic Ambient Ambient.Adapter Matrix LinearMap Module Gromov.Jets
variable {n q budget loss : ℕ} {K ν : Type} [Field K] [CharZero K] [Fintype ν]
    {p : Pol n q →+* K} {ξ : Fin n → K}
    {M : Matrix ν (SymSlot n) K} {b c : Sym n K} {t : SymSlot n}

open MvPolynomial
variable {d : ℕ} {A : Adapter p ν} (B : Board A ξ d)

open Gromov.Curved.Conormal.Pencil (raw)
variable {ι : Type} [Fintype ι]

theorem Room.control_budget (h : Room A.mat ξ b c t loss) (hq : 0 < q)
    {extra : ℕ} (hsize : budget ≤ 2 * finrank K ((ν → K) ⧸ imageS A.mat ξ) + extra)
    (hf : Slice.Freedom p ξ budget) (f : ι → Pol n q) :
    ∃ obs : ↥(raw A) →ₗ[K] (Fin budget → K), finrank K (range obs) ≤ extra ∧
      ∀ u, obs u = 0 → ∃ δ : Derivation ℚ K K,
        (∀ i, δ (ξ i) = 0) ∧ ∀ j, δ (p (f j)) = u.val (f j) := by
  classical
  obtain ⟨i,hi⟩ : ∃ i, ξ i ≠ 0 := by by_contra! hz; exact h.ne (funext hz)
  let g : (ν × SymSlot n) ⊕ ι → Pol n q :=
    Sum.elim (fun z => A.normalEntry z.1 z.2) f
  obtain ⟨s,hs,he⟩ := finite_list A g
  let E := Matrix ν (SymSlot n) K × ↥(raw A)
  let L : E →ₗ[K] Matrix ν (SymSlot n) K := LinearMap.fst _ _ _
  let P : ↥(raw A) →ₗ[K] E := LinearMap.inr _ _ _
  let H : E →ₗ[K] Mix n ν K := L.prod 0
  let G : (ν × SymSlot n) ⊕ ι ⊕ ↥s → Pol n q :=
    Sum.elim (fun z => A.normalEntry z.1 z.2) (Sum.elim f (fun _ => 0))
  let V : (ν × SymSlot n) ⊕ ι ⊕ ↥s → Universal.Index n q :=
    Sum.elim (key A) (Sum.elim (fun _ => (⟨0,hq⟩,unitMI i)) Subtype.val)
  let W : (ν × SymSlot n) ⊕ ι ⊕ ↥s → Dual K E :=
    Sum.elim (fun z => (buttons A z).comp H) (Sum.elim (fun _ => 0)
      (fun v => (LinearMap.proj (X (.inl v.val))).comp
        ((raw A).subtype.comp (LinearMap.snd _ _ _))))
  have hV : ∀ j, (V j).2 ≠ 0 := by
    rintro (z|j|k)
    · exact inc_ne _ _
    · change unitMI i ≠ 0
      intro hu; simpa [unitMI] using congrFun hu i
    · exact hs _ k.property
  obtain ⟨obs,ho⟩ := hf G V hV W
  have hw (e : E) (j) :
      (∑ k, W k e * p (Ambient.diff (V k) (g j))) =
        (∑ z, buttons A z (H e) * p (Ambient.diff (key A z) (g j))) + e.2.val (g j) := by
    rw [Fintype.sum_sum_type,Fintype.sum_sum_type,he]
    simp only [W,V,Sum.elim_inl,Sum.elim_inr,LinearMap.zero_apply,zero_mul,
      Finset.sum_const_zero,zero_add]
    rfl
  have hL : Function.Surjective L := fun B => ⟨(B,0),rfl⟩
  have hm (e : E) (hc : obs e = 0) : ∃ δ : Derivation ℚ K K,
      (∀ i j, δ (A.mat i j) = L e i j) ∧ (∀ i, δ (ξ i) = 0) := by
    obtain ⟨δ,hi',hδ⟩ := ho e hc
    refine ⟨δ,fun z j => ?_,hi'⟩
    exact (hδ (.inl (z,j))).trans ((hw e (.inl (z,j))).trans (by
      simp only [g,Sum.elim_inl,press,e.2.property.1,add_zero]; rfl))
  refine ⟨obs.comp P,?_,fun u hu => ?_⟩
  · apply cost obs ((Compatible A.mat ξ b c).comp L)
    · exact (outputs_onto h.pair.pivot h.pair.zero h.pair.live _ _).comp hL
    · intro z hz
      obtain ⟨δ,hδ,hd⟩ := hm z hz
      exact h.constraint δ hδ hd
    · rw [finrank_prod,← two_mul]
      exact hsize
    rintro _ ⟨x,rfl⟩
    exact map_zero (Compatible A.mat ξ b c)
  obtain ⟨δ,hξ,hδ⟩ := ho (P u) hu
  refine ⟨δ,hξ,fun j => ?_⟩
  exact (hδ (.inr (.inl j))).trans ((hw (P u) (.inr j)).trans (by
    have he : H (P u) = 0 := rfl
    simp only [he,map_zero,zero_mul,Finset.sum_const_zero,zero_add]; rfl))

theorem Room.control (h : Room A.mat ξ b c t loss) (hq : 0 < q)
    (hf : Slice.Freedom p ξ) (f : ι → Pol n q) :
    ∃ obs : ↥(raw A) →ₗ[K] (Fin n → K), finrank K (range obs) ≤ loss ∧
      ∀ u, obs u = 0 → ∃ δ : Derivation ℚ K K,
        (∀ i, δ (ξ i) = 0) ∧ ∀ j, δ (p (f j)) = u.val (f j) :=
  h.control_budget hq h.sizes.1 hf f

end Gromov.Curved.Conormal.Many
end
