module

public import gromov.curved.layer.limit

@[expose] public section

/-! Two transverse spikes and a prescribed tangent change leave enough freedom for an arbitrary traceless nested response. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Layer

open Quadratic Ambient Ambient.Adapter Matrix LinearMap Module Gromov.Jets
variable {n q : ℕ} {K ν : Type} [Field K] [CharZero K] [Fintype ν]
    {p : Pol n q →+* K} {ξ : Fin n → K}
    {M : Matrix ν (SymSlot n) K} {b c : Sym n K} {t : SymSlot n}

open MvPolynomial
variable {d : ℕ} {A : Adapter p ν} (B : Board A ξ d)

open Many (Room)
open Mixed Ambient.Graded SymbolPair
open Gromov.Curved.Conormal.Pencil (raw reads brackets atSymbol_field samples)

variable (k : Bool) (r : K)

variable {J : Ideal (RingS n q)}

open Coupled (traceless prescribe readT rateT)
open Gromov.Curved.Conormal.Torsion (ResidualPoint)

theorem matched (hn : 9 ≤ n) (hq : 0 < q) (h : ResidualPoint B)
    (hz : ∀ i, quadLine (info B k) r i = 0) {i : H} (hi₀ : slope (info B k) r i ≠ 0)
    {W : Data K} (hw : ∀ i, quadLine W r i = 0) {T : Block K} (ht : traceless T) :
    ∃ δ : Derivation ℚ K K, δ r = 0 ∧ Evolves (info B k) δ W ∧
      ∀ i j, δ (blockT B k r i j) = T i j := by
  classical
  have ht' : traceless (0 : Block K) := by simp [traceless]
  obtain ⟨a,ha,ha',ha''⟩ := prescribe B k r h.room hn W ht
  obtain ⟨b,hb,hb',hb''⟩ := prescribe B k r h.room hn (Mixed.spike (nxt i)) ht'
  obtain ⟨c,hc',hc₁,hc₂⟩ := prescribe B k r h.room hn (Mixed.spike (prv i)) ht'
  have hc : n - 1 ≤ 2 * finrank K ((ν → K) ⧸ imageS A.mat ξ) + 2 := by
    have := h.room.sizes.1
    omega
  let L := samples (brackets B) ∪ Finset.univ.biUnion (fun a => samples (nest B a))
  obtain ⟨O,ho,hs⟩ := h.room.control_budget hq hc h.budget (fun f : ↥L => f.val)
  obtain ⟨x,y,z,hnz,hm⟩ := Torsion.three O ho ⟨a,ha⟩ ⟨b,hb⟩ ⟨c,hc'⟩
  obtain ⟨δ,hi,hδ⟩ := hs _ hm
  let v := x • a + y • b + z • c
  have he (i j) : δ (B.omegaForm i j) = reads B v i j :=
    atSymbol_field (F := brackets B) (v := v) δ hi
      (fun f hm => hδ ⟨f,Finset.mem_union_left _ hm⟩) i j
  have hh : Evolves (info B k) δ (readData B k v) := by
    rw [← extract_info]
    exact ⟨fun _ => he _ _,fun _ _ => he _ _,fun _ => he _ _⟩
  have hu : readData B k v = x • W + y • Mixed.spike (nxt i) + z • Mixed.spike (prv i) := by
    simp only [v,map_add,map_smul,ha',hb',hc₁]
  rw [hu] at hh
  obtain ⟨hx,hy,hz',hr⟩ := exhaust hi₀ hz hw hnz hh
  rw [hy,hz',zero_smul,zero_smul,add_zero,add_zero] at hh
  refine ⟨x⁻¹ • δ,by simp [hr],by simpa only [inv_smul_smul₀ hx] using hh.scale x⁻¹,fun i j => ?_⟩
  have hv : readT B k r v = x • T := by
    simp only [v,map_add,map_smul,ha'',hb'',hc₂,smul_zero,add_zero]
  have hu' : T = x⁻¹ • readT B k r v := by rw [hv,inv_smul_smul₀ hx]
  rw [hu',Pi.smul_apply,Pi.smul_apply,_root_.smul_apply]
  congr 1
  apply rateT B k r δ hr
  intro a
  exact atSymbol_field (F := nest B a) (v := v) δ hi
    (fun f hm => hδ ⟨f,Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨a,Finset.mem_univ _,hm⟩)⟩)

end Gromov.Curved.Conormal.Layer
end
