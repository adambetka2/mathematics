module

public import MassGap.Vacuum.Detector
public import MassGap.Vacuum.Gauss

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology YMMassGap.ContinuumTarget

namespace YMMassGap.Vacuum

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {S : Sector H}

structure Family (S : Sector H) where
  probes : Set H
  total : Dense (Submodule.span ℂ probes : Set H)
  κ : ℕ → ℝ
  read : ∀ x ∈ probes, ∀ hx : S.center x ≠ 0, Experiment (detector S hx)
  common : ∀ x hx h, (read x hx h).κ = κ

namespace Family
variable (F : Family S) {δ : ℝ}

def Survives (δ : ℝ) : Prop :=
  ∀ x, ∀ hx : x ∈ F.probes, ∀ h : S.center x ≠ 0, (F.read x hx h).Survives δ

theorem gap_iff :
    S.HasGap δ ↔ 0 < δ ∧ F.Survives δ := by
  rw [Vacuum.gap_iff S F.total]
  exact and_congr_right fun _ => forall_congr' fun x => forall_congr' fun hx =>
    forall_congr' fun h => ((F.read x hx h).survives_iff (excited S h)).symm

abbrev Blocks := ∀ x, ∀ hx : x ∈ F.probes, ∀ h : S.center x ≠ 0, Geometry (F.read x hx h)

def GaussTest (G : F.Blocks) (δ : ℝ) : Prop :=
  ∀ x hx h, (G x hx h).Test δ

theorem gauss_gap (G : F.Blocks) (hδ : 0 < δ) (test : F.GaussTest G δ) :
    S.HasGap δ :=
  F.gap_iff.mpr ⟨hδ,fun x hx h => (G x hx h).survives (test x hx h)⟩

theorem compensation (hk : Tendsto F.κ atTop atTop)
    {x : H} (hx : x ∈ F.probes) (h : S.center x ≠ 0) {t : ℝ} (ht : 0 < t) :
    let E := F.read x hx h
    Tendsto (fun n => (E.split.bend n t + E.split.vacuum n t) / F.κ n)
      atTop (𝓝 (-(detector S h).M t / 2)) := by
  dsimp only
  have he := F.common x hx h
  have hκ : Tendsto (F.read x hx h).κ atTop atTop := he.symm ▸ hk
  simpa only [he] using Response.compensation (F.read x hx h).refinement
    (F.read x hx h).split (t:=t) ht hκ

end Family
end YMMassGap.Vacuum
