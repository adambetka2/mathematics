module

public import gromov.curved.mixed.gap

@[expose] public section

/-! Lift at least one nonzero combination of three proposed changes to the residue field, keeping the covector fixed. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Mixed

open Quadratic Ambient Ambient.Adapter Matrix LinearMap Module Gromov.Jets
variable {n q : ℕ} {K ν : Type} [Field K] [CharZero K] [Fintype ν]
    {p : Pol n q →+* K} {ξ : Fin n → K}
    {M : Matrix ν (SymSlot n) K} {b c : Sym n K} {t : SymSlot n}

open MvPolynomial
variable {d : ℕ} {A : Adapter p ν} (B : Board A ξ d)
open Gromov.Curved.Conormal.Pencil (raw)

abbrev Changes (n : ℕ) (ν K : Type) := Matrix ν (SymSlot n) K × K × K × K

def headKnob : Changes n ν K →ₗ[K] Mix n ν K :=
  (LinearMap.fst _ _ _).prod 0

def firstKnob : Dual K (Changes n ν K) := (LinearMap.fst _ _ _).comp (LinearMap.snd _ _ _)
def middleKnob : Dual K (Changes n ν K) := (LinearMap.fst _ _ _).comp ((LinearMap.snd _ _ _).comp (LinearMap.snd _ _ _))
def lastKnob : Dual K (Changes n ν K)  := (LinearMap.snd _ _ _).comp ((LinearMap.snd _ _ _).comp (LinearMap.snd _ _ _))

variable {u v w : Pol n q → K} {ι : Type} [Fintype ι]

theorem lift_three (hq : 0 < q) (h : Gap A.mat ξ b c t) (hf : Slice.Freedom p ξ)
    (hu : u ∈ raw A) (hv : v ∈ raw A) (hw : w ∈ raw A) (f : ι → Pol n q) :
    ∃ (x y z : K) (δ : Derivation ℚ K K), (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ (∀ i, δ (ξ i) = 0) ∧
      ∀ j, δ (p (f j)) = (x • u + y • v + z • w) (f j) := by
  classical
  obtain ⟨i,hi⟩ : ∃ i, ξ i ≠ 0 := by by_contra! hz; exact h.ne (funext hz)
  let g : (ν × SymSlot n) ⊕ ι → Pol n q :=
    Sum.elim (fun z => A.normalEntry z.1 z.2) f
  obtain ⟨τ,_,r,a,hr,ha⟩ := hu.2 g
  obtain ⟨σ,_,s,d,hs,hd⟩ := hv.2 g
  obtain ⟨γ,_,t',b',ht,hb⟩ := hw.2 g
  let G : (ν × SymSlot n) ⊕ ι ⊕ τ ⊕ σ ⊕ γ → Pol n q :=
    Sum.elim (fun z => A.normalEntry z.1 z.2) (Sum.elim f (fun _ => 0))
  let V : (ν × SymSlot n) ⊕ ι ⊕ τ ⊕ σ ⊕ γ → Universal.Index n q :=
    Sum.elim (key A) (Sum.elim (fun _ => (⟨0,hq⟩,unitMI i))
      (Sum.elim r (Sum.elim s t')))
  let W : (ν × SymSlot n) ⊕ ι ⊕ τ ⊕ σ ⊕ γ → Dual K (Changes n ν K) :=
    Sum.elim (fun z => (buttons A z).comp headKnob)
      (Sum.elim (fun _ => 0) (Sum.elim (fun k => a k • firstKnob) (Sum.elim (fun k => d k • middleKnob) (fun k => b' k • lastKnob))))
  have hV : ∀ j, (V j).2 ≠ 0 := by
    rintro (z|j|k|l|m)
    · exact inc_ne _ _
    · change unitMI i ≠ 0
      intro he; simpa [unitMI] using congrFun he i
    · exact hr k
    · exact hs l
    · exact ht m
  obtain ⟨obs,ho⟩ := hf G V hV W
  have he (e) (j) :
      (∑ k, W k e * p (Ambient.diff (V k) (g j))) =
        (∑ z, buttons A z (headKnob e) * p (Ambient.diff (key A z) (g j))) +
        (e.2.1 * u (g j) + (e.2.2.1 * v (g j) + e.2.2.2 * w (g j))) := by
    rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_sum_type,ha,hd,hb,
      Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
    simp only [W,V,Sum.elim_inl,Sum.elim_inr,LinearMap.zero_apply,zero_mul,
      Finset.sum_const_zero,zero_add,LinearMap.smul_apply,LinearMap.comp_apply,firstKnob,middleKnob,lastKnob,
      LinearMap.fst_apply,LinearMap.snd_apply,smul_eq_mul]
    congr 1
    congr 1
    · apply Finset.sum_congr rfl; intro k _; ring
    congr 1 <;> apply Finset.sum_congr rfl <;> intro k _ <;> ring
  let L : Changes n ν K →ₗ[K] Matrix ν (SymSlot n) K := LinearMap.fst _ _ _
  have hL : Function.Surjective L := fun B => ⟨(B,0),rfl⟩
  have hm (e) (hc : obs e = 0) : ∃ δ : Derivation ℚ K K,
      (∀ i j, δ (A.mat i j) = L e i j) ∧ (∀ i, δ (ξ i) = 0) := by
    obtain ⟨δ,hi',hδ⟩ := ho e hc
    refine ⟨δ,fun z j => ?_,hi'⟩
    exact (hδ (.inl (z,j))).trans ((he e (.inl (z,j))).trans (by
      simp only [g,Sum.elim_inl,press,hu.1,hv.1,hw.1,mul_zero,add_zero]; rfl))
  obtain ⟨x,y,z,hxy,hobs⟩ := h.combo obs L hL hm (0,1,0,0) (map_zero (Compatible A.mat ξ b c))
    (0,0,1,0) (map_zero (Compatible A.mat ξ b c)) (0,0,0,1) (map_zero (Compatible A.mat ξ b c))
  obtain ⟨δ,hξ,hδ⟩ := ho _ hobs
  refine ⟨x,y,z,δ,hxy,hξ,fun j => ?_⟩
  exact (hδ (.inr (.inl j))).trans ((he _ (.inr j)).trans (by
    simp [g,buttons,headKnob,add_assoc]))

end Gromov.Curved.Conormal.Mixed
end
