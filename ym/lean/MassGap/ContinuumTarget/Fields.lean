module

public import MassGap.ContinuumTarget.Probe
public import MassGap.ContinuumTarget.Labels
public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Topology Filter
open scoped ContDiff
open Gromov.Physics Gromov.Physics.YangMills

namespace YMMassGap.ContinuumTarget

abbrev Test := SchwartzMap X ℂ

def partialTest (i : Index) (f : Test) : Test :=
  SchwartzMap.evalCLM ℂ X ℂ (eVec i) (SchwartzMap.fderivCLM ℂ X ℂ f)

def Spacelike (f h : Test) : Prop :=
  ∀ x ∈ tsupport f, ∀ y ∈ tsupport h, mink (x-y) (x-y) < 0

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {g : Gauge} {S : Sector H}

abbrev Operators (g : Gauge) (D : Submodule ℂ H) :=
  g.Label → Test →ₗ[ℂ] D →ₗ[ℂ] D

def word {D : Submodule ℂ H} (Φ : Operators g D) :
    (n : ℕ) → (Fin n → g.Label) → (Fin n → Test) → D → D
  | 0, _, _, x => x
  | n+1, B, f, x => Φ (B 0) (f 0) (word Φ n (fun i => B i.succ) (fun i => f i.succ) x)

def states {D : Submodule ℂ H} (Φ : Operators g D) (Ω : D) : Set H :=
  {x | ∃ n B f, (word Φ n B f Ω : H) = x}

def Tempered {D : Submodule ℂ H} (Φ : Operators g D) : Prop :=
  ∀ (n : ℕ) (B : Fin n → g.Label) (v w : D),
    ∃ W : SchwartzMap (Fin n → X) ℂ →L[ℂ] ℂ, ∀ f : Fin n → Test,
      ∃ F : SchwartzMap (Fin n → X) ℂ, (∀ z, F z = ∏ i, f i (z i)) ∧
        W F = inner ℂ (v : H) (word Φ n B f w : H)

structure Fields (g : Gauge) (S : Sector H) where
  separable : TopologicalSpace.SeparableSpace H
  V : Lorentz → H ≃ₗᵢ[ℂ] H
  v_id : ∀ x, V Lorentz.id x = x
  v_mul : ∀ Λ M x, V (Λ.mul M) x = V Λ (V M x)
  v_cont : ∀ x, Continuous (fun Λ => V Λ x)
  v_vac : ∀ Λ, V Λ S.Ω = S.Ω
  semidirect : ∀ Λ a x, V Λ (S.U a x) = S.U (Λ.L a) (V Λ x)
  D : Submodule ℂ H
  dense : Dense (D : Set H)
  vac : S.Ω ∈ D
  invariant : ∀ a Λ (v : D), S.U a (V Λ v) ∈ D
  Φ : Operators g D
  unit : ∀ f (v : D), Φ g.identity f v = (∫ x, f x) • v
  linear : ∀ (A B C : g.Label) (a b : ℝ),
    (∀ (P : YMField 4 g.d), ContDiff ℝ ∞ P → ∀ x, C.val (g.jet P x) =
      a * A.val (g.jet P x) + b * B.val (g.jet P x)) →
    ∀ f (v : D), Φ C f v = (a : ℂ) • Φ A f v + (b : ℂ) • Φ B f v
  adjoint : ∀ (A : g.Label) (f : Test), ∃ h : Test,
    (∀ x, h x = star (f x)) ∧ ∀ v w : D,
      inner ℂ (v : H) (Φ A f w : H) = inner ℂ (Φ A h v : H) (w : H)
  tempered : Tempered Φ
  covariant : ∀ a Λ (A : g.Label) (f : Test), ∃ (B : g.Label) (h : Test),
    B.dim ≤ A.dim ∧ (∀ J, B.val J = A.val (g.pull Λ J)) ∧
    (∀ x, h (Λ.L x + a) = f x) ∧ ∀ v : D,
      S.U a (V Λ (Φ A f v)) = (Φ B h ⟨_,invariant a Λ v⟩ : H)
  locality : ∀ A B f h, Spacelike f h → ∀ v : D, Φ A f (Φ B h v) = Φ B h (Φ A f v)
  cyclic : Dense (Submodule.span ℂ (states Φ ⟨S.Ω,vac⟩) : Set H)
  excited : ∃ (i j k l : Index) (f : Test),
    S.center (Φ (g.curvaturePair i j k l) f ⟨S.Ω,vac⟩ : H) ≠ 0

structure Cutoff where
  time : SchwartzMap ℝ ℝ
  space : SchwartzMap (Vec 3) ℝ
  compact_time : HasCompactSupport time
  compact_space : HasCompactSupport space
  normalized : ∫ t, time t = 1
  plateau : ∀ z, ‖z‖ ≤ 1 → space z = 1
  test : ℝ → Test
  shape : ∀ R : ℝ, 1 ≤ R → ∀ x,
    test R x = (time (x 0) : ℂ) * (space (fun i => x i.succ / R) : ℂ)

structure Stress (F : Fields g S) where
  B : Index → Index → g.Label
  dimension : ∀ i j, (B i j).dim ≤ 4
  symmetry : ∀ i j, B i j = B j i
  tensor : ∀ (Λ : Lorentz) i j J, (B i j).val (g.pull Λ J) =
    ∑ k : Index, ∑ l : Index, Λ.L (eVec i) k * Λ.L (eVec j) l * (B k l).val J
  conserved : ∀ j (f : Test) (v : F.D),
    (∑ i, (sign i : ℂ) • F.Φ (B i j) (partialTest i f) v) = 0
  cutoffs : Nonempty Cutoff
  ward : ∀ (χ : Cutoff) j A (f : Test), HasCompactSupport f → ∀ v w : F.D,
    Tendsto (fun R => Complex.I * inner ℂ (v : H)
      ((F.Φ (B 0 j) (χ.test R) (F.Φ A f w) - F.Φ A f (F.Φ (B 0 j) (χ.test R) w) : F.D) : H))
      atTop (𝓝 (-inner ℂ (v : H) (F.Φ A (partialTest j f) w : H)))

namespace Fields

def vacuum (F : Fields g S) : F.D := ⟨S.Ω,F.vac⟩

def W (F : Fields g S) (n : ℕ) (B : Fin n → g.Label) (f : Fin n → Test) : ℂ :=
  inner ℂ S.Ω (word F.Φ n B f F.vacuum : H)

theorem finite_edge (F : Fields g S) : BddAbove {m | S.HasGap m} := by
  obtain ⟨_,_,_,_,_,h⟩ := F.excited
  exact S.bounded (S.centered _) h

theorem positive_finite_mass (F : Fields g S) {Δ : ℝ} (h : S.HasGap Δ) :
    ∃ m : ℝ, 0 < m ∧ IsLUB {a | S.HasGap a} m := by
  have hb := F.finite_edge
  exact ⟨_,h.1.trans_le (le_csSup hb h),isLUB_csSup ⟨Δ,h⟩ hb⟩

theorem gap_iff_words (F : Fields g S) {Δ : ℝ} :
    S.HasGap Δ ↔ 0 < Δ ∧ ∀ n B f,
      S.Sparse (S.center (word F.Φ n B f F.vacuum : H)) Δ := by
  rw [S.gap_iff_total F.cyclic]
  exact and_congr_right fun _ => ⟨fun h n B f => h _ ⟨n,B,f,rfl⟩,
    fun h _ ⟨n,B,f,e⟩ => e ▸ h n B f⟩

end Fields
end YMMassGap.ContinuumTarget
