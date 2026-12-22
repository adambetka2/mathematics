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

theorem signed_scale (S : Data X) (hb : Budget N B M) (hw : ∀ i, (U i).Translation)
    (hy : ∀ i, (Y i).Rows (M/3)) (hz : ∀ i, ∀ᶠ n in atTop, (L i).TestAt (B/9) n)
    (ho : S.Observed (fun i => (U i).F)) (ht : S.Reads g)
    (hp : Completion.HasPackets V m g) : 1/2 ≤ g ∧ 1/4 ≤ m :=
  fixed_scale U Y Z S hb hw hy
    (fun i => (L i).rows (by linarith [hb.low]) (hz i)) ho ht hp

theorem failure (S : Data X) (hb : Budget N B M) (hw : ∀ i, (U i).Translation)
    (hy : ∀ i, (Y i).Rows (M/3)) (ho : S.Observed (fun i => (U i).F))
    (ht : S.Reads g) (hg : g < 1/2) :
    ∃ i, ∃ᶠ n in atTop, ¬ (L i).TestAt (B/9) n := by
  by_contra h
  have hz : ∀ i, (Z i).Rows (B/9) := by
    intro i
    apply (L i).rows (by linarith [hb.low])
    by_contra he
    apply h
    refine ⟨i,?_⟩
    simpa only [Filter.Frequently,not_not] using he
  exact hg.not_ge (S.detector ho (run_of_rows U Y Z hb hw hy hz) ht)

end YMMassGap.Descent
