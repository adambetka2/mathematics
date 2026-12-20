module
public import wave3.periodic_metrics.region
@[expose] public section
noncomputable section
namespace Wave3.PeriodicMetrics
open Gromov.Targets Gromov.Nash HigherOrderPDE HigherOrderPDE.Engine HigherOrderPDE.HigherIsometric
open Set Filter Topology Metric
open scoped ContDiff
variable {n q m d : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma psi_local {X Y : R n → R q} {x : R n} (h : X =ᶠ[𝓝 x] Y) :
    Psi2 X x = Psi2 Y x := by
  have he (j) : d1 j X =ᶠ[𝓝 x] d1 j Y := by
    filter_upwards [eventually_eventually_nhds.mpr h] with y hy
    exact congrArg (fun L : R n →L[ℝ] R q => L (basisVector j))
      (Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) hy)
  have he' (i j) : d2 i j X x = d2 i j Y x := by
    unfold d2
    exact congrArg (fun L : R n →L[ℝ] R q => L (basisVector i)) ((he j).fderiv_eq (𝕜 := ℝ))
  unfold Psi2 metric2 extrinsic4 gram2
  simp only [he',fun i => (he i).eq_of_nhds]

lemma psi_shift (X : R n → R q) (b x : R n) :
    Psi2 (fun y => X (y+b)) x = Psi2 X (x+b) := by
  have e (i) : d1 i (fun y => X (y+b)) = fun y => d1 i X (y+b) := by
    funext y
    simp only [d1,fderiv_comp_add_right]
  have h (i j) : d2 i j (fun y => X (y+b)) x = d2 i j X (x+b) := by
    rw [d2,e]
    change fderiv ℝ (fun y => d1 j X (y+b)) x (basisVector i) = _
    rw [fderiv_comp_add_right (f := d1 j X)]
    rfl
  unfold Psi2 metric2 extrinsic4 gram2
  simp only [e,h]

lemma tile_solution {a : R n} {X u : R n → R q} (hx : Torus X)
    (hu : Off (outer a) u) {e : R n → Target2 n} (he : Off (outer a) e)
    (h : Psi2 (X+u) = Psi2 X + e) : Psi2 (X+tile u) = Psi2 X + tile e := by
  funext x
  obtain ⟨z,hz⟩ := tile_germ a x
  have hh : X + tile u =ᶠ[𝓝 x] fun y => (X+u) (y+shift z) := by
    filter_upwards [hz u hu] with y hy
    simp [hx.2,hy]
  have hp : Psi2 X (x+shift z) = Psi2 X x := by
    rw [← psi_shift,show (fun y => X (y+shift z)) = X from funext (hx.2 · z)]
  rw [psi_local hh,psi_shift,h,Pi.add_apply,hp,Pi.add_apply,(hz e he).eq_of_nhds]

lemma valid_scale {w : Target2 n} (h : ValidTarget2 w) (t : ℝ) : ValidTarget2 (t • w) :=
  ⟨fun i j => congrArg (t * ·) (h.1 i j),fun σ i => congrArg (t * ·) (h.2 σ i)⟩

lemma valid_diff {v w : Target2 n} (hv : ValidTarget2 v) (hw : ValidTarget2 w) :
    ValidTarget2 (v-w) :=
  ⟨fun i j => congrArg₂ (· - ·) (hv.1 i j) (hw.1 i j),
    fun σ i => congrArg₂ (· - ·) (hv.2 σ i) (hw.2 σ i)⟩

lemma local_slice {a : R n} {φ : R n → ℝ} (h : Cut a φ)
    {e : R n → Target2 n} (he : Torus e) (x : R n) :
    ∃ t : ℝ, tile (piece φ e) x = t • e x := by
  obtain ⟨z,hz⟩ := tile_germ a x
  refine ⟨φ (x+shift z),?_⟩
  rw [(hz _ (h.off_outer e)).eq_of_nhds]
  simp [piece,he.2]
end Wave3.PeriodicMetrics
