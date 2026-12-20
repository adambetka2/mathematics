module

public import gromov.curved.minor_dense

@[expose] public section

/-! A simultaneous fourth-order rule for all smooth metrics at the refined threshold, including surfaces into five-manifolds. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets

namespace Gromov.Curved.Minor

variable {n q : ℕ}

open Gromov.Jets Gromov.Jets.RealChart Gromov.Universal

open Gromov.Curved.FreeMap

theorem improved_patch {K : Correction q} (hn : 0 < n) (hq : slots n + n + (n-1)/2 ≤ q) (hK : Regular K) :
    Atlas.DenseOnPatches (good (n := n) K) := by
  by_cases hn' : 2 ≤ n
  case neg => exact dense_patch hn (by omega) hK
  intro O hO p F hF
  let I := Poly.indices n q 3
  obtain ⟨B,hB⟩ := Poly.prescribe_family hO p I
  have hr : Rich hO B := by
    intro x f
    obtain ⟨v,hv⟩ := hB x (fun t => f t.2 t.1)
    exact ⟨v,fun a ha r => hv (r,a) (Poly.included.mpr ha)⟩
  have hp : 0 < Module.finrank ℝ (Params ↥I) := by
    rw [Module.finrank_pi]
    exact Fintype.card_pos_iff.mpr ⟨⟨(⟨0,by omega⟩,0),Poly.included.mpr (by simp [deg])⟩⟩
  have hdim : n + 2 * Fintype.card (Tag n) ≤ 2*q+2 := by
    rw [Fintype.card_sum,Fintype.card_fin,symSlot_card]
    omega
  have hb : Fintype.card (Tag n) ≤ q := by
    rw [Fintype.card_sum,Fintype.card_fin,symSlot_card]
    omega
  have hu : 2*n ≤ q := by
    have hh : n ≤ slots n := by
      unfold slots
      have h := Nat.mul_le_mul_left n (show 2 ≤ n+1 by omega)
      omega
    omega
  let V := fun i y r => (B i r).val (retract p y)
  have hv : ∀ i, OnPatch O (V i) :=
    fun i x => contDiffAt_pi.mpr fun r => (show RealChart.Smooth p _ from (B i r).property) x
  let X := fields hO p hF
  refine ⟨↥I,inferInstance,V,hv,?_⟩
  apply (dense_plus hn' hb hdim hu hp (family_smooth hO hK X B) (spatial_reg hO hK X B)
    (first_dirs hr X K) (onto hr hK X) (high hr hK X) (separate hr hK X)).mono
  exact fun _ ha => test_meets hO hK p hF hv (Y := B) (fun _ _ _ => rfl) ha

theorem improved_solver (hn : 0 < n) (hq : slots n + n + (n-1)/2 ≤ q) :
    Atlas.Coordinate n q 4 := by
  intro m hm
  have hk := kappa_smooth hm
  refine ⟨valid (kappa m),formula m,(good_open hk).preimage (down n q).continuous,?_,
    fun _ hz => formula_smooth hm hz,?_⟩
  · intro U ho p X hx
    obtain ⟨ι,hi,Y,hy,hd⟩ := improved_patch hn hq hk U ho p X hx
    exact ⟨ι,hi,Y,hy,hd⟩
  · exact fun ho hx ht hg hs x hy => correct hm ho hx ht hg hs ⟨x,hy⟩

theorem improved_manifold (hn : 0 < n) (hq : slots n + n + (n-1)/2 ≤ q) (M N : Type)
    [Nonempty M] [Nonempty N] [TopologicalSpace M] [TopologicalSpace N]
    [T2Space M] [T2Space N] [SecondCountableTopology M] [SecondCountableTopology N]
    [ChartedSpace (R n) M] [ChartedSpace (R q) N]
    [IsManifold 𝓘(ℝ,R n) ∞ M] [IsManifold 𝓘(ℝ,R q) ∞ N]
    {h : Tensors q N} (hh : PseudoMetric h) :
    ∃ U : Set (M → N), Generic n q U ∧ Inverts n h U :=
  Atlas.local_to_global (improved_solver hn hq) M N hh

theorem surface_five (M N : Type)
    [Nonempty M] [Nonempty N] [TopologicalSpace M] [TopologicalSpace N]
    [T2Space M] [T2Space N] [SecondCountableTopology M] [SecondCountableTopology N]
    [ChartedSpace (R 2) M] [ChartedSpace (R 5) N]
    [IsManifold 𝓘(ℝ,R 2) ∞ M] [IsManifold 𝓘(ℝ,R 5) ∞ N]
    {h : Tensors 5 N} (hh : PseudoMetric h) :
    ∃ U : Set (M → N), Generic 2 5 U ∧ Inverts 2 h U :=
  improved_manifold (by decide : 0 < 2) (by decide : slots 2 + 2 + (2-1)/2 ≤ 5) M N hh

end Gromov.Curved.Minor
end
