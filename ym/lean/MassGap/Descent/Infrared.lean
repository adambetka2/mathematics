module

public import MassGap.Descent.Channel
public import MassGap.Descent.Transfer

@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology
namespace YMMassGap.Descent.Infrared

def weight (k : ℕ) := ((k:ℝ)+20)^5
def small (k : ℕ) := 1/(2^54 * weight k)
def large (k : ℕ) := 2^k * small k

theorem budget (k : ℕ) : Budget (2*k) (small k) (large k) := by
  constructor
  · unfold small weight
    positivity
  · unfold large small weight
    positivity
  · rw [large,mul_pow,← pow_mul,Nat.mul_comm k 2]
  · have hc : 2097152 * (2 * cost (2*k)) = 2^54 * weight k := by
      unfold cost length weight
      push_cast
      ring
    rw [hc,small]
    have hw : 0 < weight k := by unfold weight; positivity
    exact le_of_eq (by field_simp)

variable {A : Type*} [NormedRing A] [StarRing A] [NormedStarGroup A] [NormedSpace ℝ A]
  {X : Type*} [MeasurableSpace X] {g : ℝ} {k : ℕ}

theorem obstruction (U : Fin 3 → Channel A (2*k)) (S : Data X)
    (hw : ∀ i, (U i).Translation) (ho : S.Observed (fun i => (U i).F))
    (ht : S.Reads g) (hg : g < 1/2) :
    ∃ i, 1/(3*2^54) < weight k * ‖(U i).Y‖ / 2^k ∨
      1/(9*2^54) < weight k * ‖(U i).Z‖ := by
  by_contra! h
  have hwgt : 0 < weight k := by unfold weight; positivity
  apply hg.not_ge
  refine S.detector ho (fun i => (U i).run (budget k) ?_ ?_ (hw i)) ht
  · have hi := (h i).1
    unfold large small
    field_simp at hi ⊢
    linarith only [hi]
  · have hi := (h i).2
    unfold small
    field_simp at hi ⊢
    linarith only [hi]

variable (s : ℕ → ℝ) (U : ∀ k, Fin 3 → Channel A (2*k)) (S : ℕ → Data X)
  (hs : ∀ k, 0 < s k) (hw : ∀ k i, (U k i).Translation)
  (ho : ∀ k, (S k).Observed (fun i => (U k i).F)) (ht : ∀ k, (S k).Reads (g/s k))
  (hy : ∀ i, Tendsto (fun k => weight k * ‖(U k i).Y‖ / 2^k) atTop (𝓝 0))
  (hz : ∀ i, Tendsto (fun k => weight k * ‖(U k i).Z‖) atTop (𝓝 0))

include hs hw ho ht hy hz in
theorem positive : 0 < g := by
  have h₁ : ∀ᶠ k in atTop, ∀ i, weight k * ‖(U k i).Y‖ / 2^k < 1/(3*2^54) :=
    eventually_all.mpr fun i => (hy i).eventually (gt_mem_nhds (by norm_num))
  have h₂ : ∀ᶠ k in atTop, ∀ i, weight k * ‖(U k i).Z‖ < 1/(9*2^54) :=
    eventually_all.mpr fun i => (hz i).eventually (gt_mem_nhds (by norm_num))
  obtain ⟨n,h₃,h₄⟩ := (h₁.and h₂).exists
  by_contra! hn
  have he : g / s n < 1/2 := lt_of_le_of_lt (div_nonpos_of_nonpos_of_nonneg hn
    (hs n).le) (by norm_num)
  obtain ⟨i,hi|hi⟩ := obstruction (U n) (S n) (hw n) (ho n) (ht n) he
  · exact hi.not_ge (h₃ i).le
  · exact hi.not_ge (h₄ i).le

include hs hw ho ht hy hz in
theorem both {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [Nontrivial V]
    {m : ℝ} (hp : Completion.HasPackets V m g) : 0 < g ∧ 0 < m := by
  have h := positive s U S hs hw ho ht hy hz
  exact ⟨h,by linarith [Completion.threshold hp]⟩

end YMMassGap.Descent.Infrared
