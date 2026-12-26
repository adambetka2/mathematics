module

public import Gromov.EqualMetrics.CloseOutputs
public import Gromov.EqualMetrics.ShiftWindow
public import Gromov.EqualMetrics.DiffInvariant

@[expose] public section
noncomputable section
set_option autoImplicit false

open Filter Topology

namespace Gromov.EqualMetrics.Folding

variable {n q k : ℕ}
open Set Gromov.Targets
open scoped Manifold ContDiff
variable {M : Type} [Nonempty M] [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (R n) M] [IsManifold 𝓘(ℝ, R n) ∞ M]


lemma background (hn : 0 < n) : ∃ (d : ℕ) (τ : M → R d), Immersion n τ := by
  obtain ⟨C⟩ := Cover.exists_cover n M
  obtain ⟨_,_,_,_,hl⟩ :=
    diff_invariant_regular_locus n (slots n) 1 hn (Nat.lt_succ_self _)
  have hg := (hl M).1
  obtain ⟨τ,hτ,_⟩ := hg.2.2 (fun _ => 0) (fun _ => contDiffOn_const)
    (C.window 0 (fun _ => 1) (fun _ => zero_lt_one))
  exact ⟨_,τ,hg.1 τ hτ⟩

variable {T : Type} [Fintype T] [DecidableEq T] {ε μ : ℝ} {K : Set M}
  {F : Fin k → M → R q} {h : M → Shift T}

lemma immerse_grid (hn : 0 < n) (hq : 2*n ≤ q) (hT : q < Fintype.card T)
    (hF : ∀ i, Continuous (F i)) (hK : IsCompact K)
    (hh : ContMDiff 𝓘(ℝ,R n) 𝓘(ℝ,Shift T) ∞ h) (hc : IsCompact (range h))
    (hμ : 0 < μ) (e : Fin k → Fin q → T)
    (he : ∀ x ∈ K, ∀ a i, |h x (e a i) - (μ * shrink T q)⁻¹ * F a x i| < 1)
    (hε : μ * (1 + (diameter T + margin T / 2) + shrink T q * 3) < ε) :
    ∃ G : Fin k → M → R q, (∀ a, Immersion n (G a)) ∧
      (∀ a b, EqualMetric (n := n) (G a) (G b)) ∧ ∀ a, ∀ x ∈ K, ‖G a x - F a x‖ < ε := by
  obtain ⟨b,hb,hb'⟩ := shift_exists hh hc
  obtain ⟨W,V,P,Z,hW,hV,hbV,hP,hC,hZ,hw,hv⟩ := radial_window hT (by omega : n ≤ q) hc hb hb'
  choose f ht hf using fun i => grid_fold hP hT.le hC (e i)
  obtain ⟨B,hB,hB',hfit⟩ := pieces ht
  have ha (i : Fin k) : FitsGrid B Z W (f i) := fun w h => hfit i (Z w) (hw w h).1
  obtain ⟨J,t,⟨s⟩⟩ := scheme_exists hB hB' hW hZ
  obtain ⟨d,τ,hτ⟩ := background (M := M) hn
  have hi : ∀ i, ∀ x ∈ K, ‖s.output h τ (b,0) μ (f i) x - F i x‖ < ε := by
    intro i x hx
    have hm := (hv b hbV).2 x
    obtain ⟨hu,_,hd⟩ := hw _ hm
    refine (combined_error hμ (e i) (Z (h x+b)) (F i x) (s.output h τ (b,0) μ (f i) x)
      (f i (Z (h x+b))) ?_ (hf i _ hu) (s.initial_bound τ hm hμ (ha i))).trans_lt hε
    intro j
    have h₁ := hd (e i j)
    have h₂ := (norm_le_pi_norm b (e i j)).trans_lt hb
    have h₃ := he x hx i j
    rw [Pi.add_apply] at h₁
    rw [Real.norm_eq_abs] at h₂
    obtain ⟨_,_⟩ := abs_le.mp h₁
    obtain ⟨_,_⟩ := abs_lt.mp h₂
    obtain ⟨_,_⟩ := abs_lt.mp h₃
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hτ' := (smoothMap_iff_contMDiff.mp hτ.1).continuous
  obtain ⟨O,hO,ho,hr⟩ := s.open_error hh.continuous hτ' hF hK f hi
  obtain ⟨C⟩ := Cover.exists_cover n M
  have hd := s.immersive hq (by omega) hh hτ (fun w h => (hw w h).2.1) hμ C
  obtain ⟨p,hp,hpO,hpV⟩ := hd.exists_mem_open (hO.inter (hV.preimage continuous_fst))
    ⟨(b,0),ho,hbV⟩
  have hi' := (hv p.1 hpV).2
  exact ⟨fun i => s.output h τ p μ (f i),fun i => hp hi' _ (ha i),
    fun i j => s.output_metric hh hτ.1 hi' μ (ha i) (ha j),hr p hpO⟩

end Gromov.EqualMetrics.Folding
end
