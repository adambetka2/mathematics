module

public import MassGap.Descent.Wedge

@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter
namespace YMMassGap.Descent
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {K : E →L[ℝ] E} {N : ℕ} {B M g m : ℝ}

structure Signed (D : Kernel K) where
  middle : ℕ → ℕ
  F : ∀ n, Fin (D.size n) → Fin (middle n) → ℝ
  J : ∀ n, Fin (middle n) → Fin (middle n) → ℝ
  skew : ∀ n b d, J n b d = -J n d b
  identify : ∀ n a b, D.gram n a b =
    ∑ r, Wedge.insert (F n) (J n) r a * Wedge.insert (F n) (J n) r b

namespace Signed
variable {D : Kernel K} (L : Signed D)

def TestAt (c : ℝ) (n : ℕ) :=
  ∃ h : Fin (D.size n) → ℝ, (∀ a, 0 < h a) ∧
    ∀ a, ∑ b, |Wedge.signed (L.F n) (L.J n) a b| * h b ≤ 2*c*h a

omit [CompleteSpace E] in
theorem rows {c : ℝ} (hc : 0 ≤ c) (h : ∀ᶠ n in atTop, L.TestAt c n) : D.Rows c := by
  simp only [Kernel.Rows,Frames.Rows,Kernel.frames]
  filter_upwards [h] with n hn
  obtain ⟨w,hw,hr⟩ := hn
  refine ⟨w,hw,fun a => ?_⟩
  change ∑ b, |D.gram n a b| * w b ≤ c^2*w a
  simp only [L.identify]
  exact Wedge.rows (L.F n) (L.J n) (L.skew n) w hc hw hr a

end Signed

variable {X V : Type*} [MeasurableSpace X] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [Nontrivial V] (U : Fin 3 → Channel (E →L[ℝ] E) N)
  (Y : ∀ i, Kernel (U i).Y) (Z : ∀ i, Kernel (U i).Z) (L : ∀ i, Signed (Z i))

end YMMassGap.Descent
