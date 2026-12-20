module

public import gromov.curved.pencil.steer

@[expose] public section

/-! Append two candidate cubic motions to the independent Hessian changes. Some nonzero combination descends to the field. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Pencil

open Quadratic Ambient Ambient.Adapter Matrix LinearMap Module Gromov.Jets
variable {n q budget : ℕ} {K ν : Type} [Field K] [CharZero K] [Fintype ν]
    {p : Pol n q →+* K} {ξ : Fin n → K}
    {M : Matrix ν (SymSlot n) K} {b c : Sym n K} {t : SymSlot n}
open MvPolynomial
variable {d : ℕ} {A : Adapter p ν} (B : Board A ξ d)

abbrev Knobs (n : ℕ) (ν K : Type) := Matrix ν (SymSlot n) K × K × K

def headKnob : Knobs n ν K →ₗ[K] Mix n ν K :=
  (LinearMap.fst _ _ _).prod 0

def firstKnob : Dual K (Knobs n ν K) := (LinearMap.fst _ _ _).comp (LinearMap.snd _ _ _)
def lastKnob : Dual K (Knobs n ν K) := (LinearMap.snd _ _ _).comp (LinearMap.snd _ _ _)

variable {u v : Pol n q → K} {ι : Type} [Fintype ι]

theorem lift_pair (hq : 0 < q) (h : Almost A.mat ξ b c t budget) (hf : Slice.Freedom p ξ budget)
    (hu : u ∈ raw A) (hv : v ∈ raw A) (f : ι → Pol n q) :
    ∃ (x y : K) (δ : Derivation ℚ K K), (x ≠ 0 ∨ y ≠ 0) ∧ (∀ i, δ (ξ i) = 0) ∧
      ∀ j, δ (p (f j)) = (x • u + y • v) (f j) := by
  classical
  obtain ⟨i,hi⟩ : ∃ i, ξ i ≠ 0 := by by_contra! hz; exact h.ne (funext hz)
  let g : (ν × SymSlot n) ⊕ ι → Pol n q :=
    Sum.elim (fun z => A.normalEntry z.1 z.2) f
  obtain ⟨τ,_,r,a,hr,ha⟩ := hu.2 g
  obtain ⟨σ,_,s,d,hs,hd⟩ := hv.2 g
  let G : (ν × SymSlot n) ⊕ ι ⊕ τ ⊕ σ → Pol n q :=
    Sum.elim (fun z => A.normalEntry z.1 z.2) (Sum.elim f (fun _ => 0))
  let V : (ν × SymSlot n) ⊕ ι ⊕ τ ⊕ σ → Universal.Index n q :=
    Sum.elim (key A) (Sum.elim (fun _ => (⟨0,hq⟩,unitMI i))
      (Sum.elim r s))
  let W : (ν × SymSlot n) ⊕ ι ⊕ τ ⊕ σ → Dual K (Knobs n ν K) :=
    Sum.elim (fun z => (buttons A z).comp headKnob)
      (Sum.elim (fun _ => 0) (Sum.elim (fun k => a k • firstKnob) (fun k => d k • lastKnob)))
  have hV : ∀ j, (V j).2 ≠ 0 := by
    rintro (z|j|k|l)
    · exact inc_ne _ _
    · change unitMI i ≠ 0
      intro he; simpa [unitMI] using congrFun he i
    · exact hr k
    · exact hs l
  obtain ⟨obs,ho⟩ := hf G V hV W
  have he (e) (j) :
      (∑ k, W k e * p (Ambient.diff (V k) (g j))) =
        (∑ z, buttons A z (headKnob e) * p (Ambient.diff (key A z) (g j))) +
        (e.2.1 * u (g j) + e.2.2 * v (g j)) := by
    rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_sum_type,ha,hd,
      Finset.mul_sum,Finset.mul_sum]
    simp only [W,V,Sum.elim_inl,Sum.elim_inr,LinearMap.zero_apply,zero_mul,
      Finset.sum_const_zero,zero_add,LinearMap.smul_apply,LinearMap.comp_apply,firstKnob,lastKnob,
      LinearMap.fst_apply,LinearMap.snd_apply,smul_eq_mul]
    congr 1
    congr 1 <;> apply Finset.sum_congr rfl <;> intro k _ <;> ring
  let L : Knobs n ν K →ₗ[K] Matrix ν (SymSlot n) K := LinearMap.fst _ _ _
  have hL : Function.Surjective L := fun B => ⟨(B,0),rfl⟩
  have hm (e) (hc : obs e = 0) : ∃ δ : Derivation ℚ K K,
      (∀ i j, δ (A.mat i j) = L e i j) ∧ (∀ i, δ (ξ i) = 0) := by
    obtain ⟨δ,hi',hδ⟩ := ho e hc
    refine ⟨δ,fun z j => ?_,hi'⟩
    exact (hδ (.inl (z,j))).trans ((he e (.inl (z,j))).trans (by
      simp only [g,Sum.elim_inl,press,hu.1,hv.1,mul_zero,add_zero]; rfl))
  obtain ⟨x,y,hxy,hobs⟩ := h.combo obs L hL hm (0,1,0) (map_zero (Compatible A.mat ξ b c))
    (0,0,1) (map_zero (Compatible A.mat ξ b c))
  obtain ⟨δ,hξ,hδ⟩ := ho _ hobs
  refine ⟨x,y,δ,hxy,hξ,fun j => ?_⟩
  exact (hδ (.inr (.inl j))).trans ((he _ (.inr j)).trans (by
    simp [g,buttons,headKnob]))

end Gromov.Curved.Conormal.Pencil
end
