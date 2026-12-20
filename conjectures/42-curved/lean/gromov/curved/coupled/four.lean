module

public import gromov.curved.coupled.span
public import gromov.curved.coupled.separate

@[expose] public section

/-! One combination of four simultaneous proposals survives three constraints. The same derivation acts on both levels of brackets. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Coupled

open Quadratic Ambient Ambient.Adapter Matrix LinearMap Module Gromov.Jets
variable {n q : ℕ} {K ν : Type} [Field K] [CharZero K] [Fintype ν]
    {p : Pol n q →+* K} {ξ : Fin n → K}
    {M : Matrix ν (SymSlot n) K} {b c : Sym n K} {t : SymSlot n}

open MvPolynomial
variable {d : ℕ} {A : Adapter p ν} (B : Board A ξ d)

open Many (Room)
open Mixed
open Gromov.Curved.Conormal.Pencil (raw reads brackets atSymbol_field samples)

variable (k : Bool) (r : K)

omit [CharZero K] in
lemma four {E : Type} [AddCommGroup E] [Module K E]
    (O : E →ₗ[K] (Fin n → K)) (ho : finrank K (range O) ≤ 3) (a b c d : E) :
    ∃ x y z w : K, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0 ∨ w ≠ 0) ∧ O (x • a + y • b + z • c + w • d) = 0 := by
  let L : (Fin 4 → K) →ₗ[K] E := Fintype.linearCombination K ![a,b,c,d]
  have hi : ¬ Function.Injective (O.comp L) := by
    intro hi
    have hh := Submodule.finrank_mono (LinearMap.range_comp_le_range L O)
    rw [finrank_range_of_inj hi,finrank_pi,Fintype.card_fin] at hh
    omega
  rw [injective_iff_map_eq_zero] at hi
  push Not at hi
  obtain ⟨u,hu,hu'⟩ := hi
  refine ⟨u 0,u 1,u 2,u 3,?_,?_⟩
  · by_contra! h
    exact hu' (by funext i; fin_cases i <;> simp [h])
  simp only [LinearMap.comp_apply,L,Fintype.linearCombination_apply,Fin.sum_univ_four] at hu
  exact hu

def Four (U : Data K) (T : Block K) (r : K) :=
  ∀ (P Q R S : Data K) (C D : Block K), traceless C → traceless D →
    ∃ (x y z w : K) (δ : Derivation ℚ K K), (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0 ∨ w ≠ 0) ∧
      Evolves U δ (x • P + y • Q + z • R + w • S) ∧
      (δ r = 0 → ∀ i j, δ (T i j) = (x • C + y • D) i j)

theorem lift (hn : 9 ≤ n) (hq : 0 < q) (h : Room A.mat ξ b c t 3)
    (hf : Slice.Freedom p ξ) : Four (info B k) (blockT B k r) r := by
  classical
  intro P Q R S C D hc hd
  have ht : traceless (0 : Block K) := by simp [traceless]
  obtain ⟨a,ha,ha',ha''⟩ := prescribe B k r h hn P hc
  obtain ⟨b,hb,hb',hb''⟩ := prescribe B k r h hn Q hd
  obtain ⟨c,hc,hc',hc''⟩ := prescribe B k r h hn R ht
  obtain ⟨d,hd,hd',hd''⟩ := prescribe B k r h hn S ht
  let L := samples (brackets B) ∪ Finset.univ.biUnion (fun a => samples (nest B a))
  obtain ⟨O,ho,hs⟩ := h.control hq hf (fun f : ↥L => f.val)
  obtain ⟨x,y,z,w,hnz,hm⟩ := four O ho ⟨a,ha⟩ ⟨b,hb⟩ ⟨c,hc⟩ ⟨d,hd⟩
  obtain ⟨δ,hi,hδ⟩ := hs _ hm
  let v := x • a + y • b + z • c + w • d
  have he (i j) : δ (B.omegaForm i j) = reads B v i j :=
    atSymbol_field (F := brackets B) (v := v) δ hi
      (fun f hm => hδ ⟨f,Finset.mem_union_left _ hm⟩) i j
  have hh : Evolves (info B k) δ (readData B k v) := by
    rw [← extract_info]
    exact ⟨fun _ => he _ _,fun _ _ => he _ _,fun _ => he _ _⟩
  have hu : readData B k v = x • P + y • Q + z • R + w • S := by
    simp only [v,map_add,map_smul,ha',hb',hc',hd']
  rw [hu] at hh
  refine ⟨x,y,z,w,δ,hnz,hh,fun hr i j => ?_⟩
  have hv : readT B k r v = x • C + y • D := by
    simp only [v,map_add,map_smul,ha'',hb'',hc'',hd'',smul_zero,add_zero]
  rw [← hv]
  apply rateT B k r δ hr
  intro a
  exact atSymbol_field (F := nest B a) (v := v) δ hi
    (fun f hm => hδ ⟨f,Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨a,Finset.mem_univ _,hm⟩)⟩)

end Gromov.Curved.Conormal.Coupled
end
