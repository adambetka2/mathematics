module

public import gromov.curved.pencil.read

@[expose] public section

/-! Unrestricted coefficient changes coming from positive map jets, preserving the normal matrix. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Pencil

open Quadratic Ambient Ambient.Adapter Matrix LinearMap Module Gromov.Jets
variable {n q : ℕ} {K ν : Type} [Field K] [CharZero K] [Fintype ν]
    {p : Pol n q →+* K} {ξ : Fin n → K}
    {M : Matrix ν (SymSlot n) K} {b c : Sym n K} {t : SymSlot n}
open MvPolynomial
variable {d : ℕ} {A : Adapter p ν} (B : Board A ξ d)

def raw (A : Adapter p ν) : Submodule K (Pol n q → K) where
  carrier := {u | (∀ r j, u (A.normalEntry r j) = 0) ∧
    ∀ {ι : Type} [Fintype ι] (g : ι → Pol n q),
      ∃ (τ : Type) (_ : Fintype τ) (v : τ → Universal.Index n q) (w : τ → K),
        (∀ j, (v j).2 ≠ 0) ∧ ∀ j, u (g j) = ∑ k, w k * p (Ambient.diff (v k) (g j))}
  zero_mem' := by
    refine ⟨fun _ _ => rfl,fun _ => ?_⟩
    exact ⟨Empty,inferInstance,Empty.elim,Empty.elim,(fun i => nomatch i),by simp⟩
  add_mem' := by
    rintro u v ⟨hu,hu'⟩ ⟨hv,hv'⟩
    refine ⟨by simp [hu,hv],fun g => ?_⟩
    obtain ⟨α,_,f,a,ha,he⟩ := hu' g
    obtain ⟨β,_,l,b,hb,hf⟩ := hv' g
    refine ⟨α ⊕ β,inferInstance,Sum.elim f l,Sum.elim a b,?_,fun j => ?_⟩
    · rintro (i|i)
      · exact ha i
      · exact hb i
    rw [Pi.add_apply,he,hf,Fintype.sum_sum_type]
    rfl
  smul_mem' := by
    rintro x u ⟨hu,hu'⟩
    refine ⟨by simp [hu],fun g => ?_⟩
    obtain ⟨α,_,f,a,ha,he⟩ := hu' g
    refine ⟨α,inferInstance,f,x • a,ha,fun j => ?_⟩
    simp [he,mul_assoc,Finset.mul_sum]

lemma raw_vertical (l : Fin q) (u : Fin n → Pol n q) (hn : 7 ≤ n) :
    p ∘ vertical l u 1 ∈ raw A := by
  refine ⟨fun r s => ?_,fun g => ?_⟩
  · simp [A.fixed_entry]
  obtain ⟨s,v,a,hv,ha⟩ := finite_cubic (p := p) g l u ⟨0,by omega⟩
  exact ⟨↥s,inferInstance,v,a,hv,ha⟩

def space := (raw A).map (reads B)

lemma act (i : Cut) (u : Fin n → Pol n q) (hu : Integral u) :
    reads B (p ∘ B.V i u 1) = p A.scale • B.target i (p ∘ u) := by
  funext a b
  have he : Shift (horizontal q) (B.V i u) u := shifts _ hu
  change atSymbol ξ (brackets B a b) _ = _
  rw [atSymbol_push,brackets,leading (k := 0) he (B.still_six i u a) (B.still_six i u b),
    map_sub,map_mul,map_mul,B.speed_eq,B.speed_eq,B.shift_six,B.shift_six,
    Pi.smul_apply,Pi.smul_apply,smul_eq_mul,B.target_apply]
  ring

lemma realize_target (hn : 7 ≤ n) (i : Cut) (w : Dir n K) :
    B.target i w.val ∈ space B := by
  choose z hz using w.property
  let u := fun j => (z j : Pol n q)
  have he : p ∘ u = w.val := by ext j; simp [u,hz]
  have hh : p A.scale • B.target i (p ∘ u) ∈ space B :=
    ⟨_,raw_vertical _ u hn,act B i u (fun j => ⟨z j,rfl⟩)⟩
  rw [he] at hh
  have ht := (space B).smul_mem (p A.scale)⁻¹ hh
  rwa [inv_smul_smul₀ A.unit] at ht

end Gromov.Curved.Conormal.Pencil
end
