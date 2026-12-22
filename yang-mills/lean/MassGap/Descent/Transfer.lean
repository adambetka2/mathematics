module

public import MassGap.Descent.Completion
public import MassGap.Descent.Readout

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Real

namespace YMMassGap.Descent
namespace Completion
variable {V : Type*} [NormedAddCommGroup V]

def region (a g : ℝ) (p : V) : Set (ℝ × V) :=
  {z | a - ‖z.2-p‖ < z.1 ∧ z.1 < g}

def hull (a g : ℝ) (p : V) : Set (ℝ × V) :=
  {z | Inside a g p z.1 z.2}

def Completes (C : Set (ℝ × V)) : Prop :=
  ∀ (a g : ℝ) (p : V), a < g → (∃ u l v, Admits a g p u l v) →
    Disjoint C (region a g p) → Disjoint C (interior (hull a g p))

structure Packet (V : Type*) [NormedAddCommGroup V] (a g : ℝ) where
  p : V
  F : Set (ℝ × V)
  G : Set (ℝ × V)
  C : Set (ℝ × V)
  left : ∀ z ∈ F, z.1 ≤ a - ‖z.2-p‖
  right : ∀ z ∈ G, g ≤ z.1
  sub : C ⊆ F ∪ G
  continuation : Completes C
  charge : ((0:ℝ),(0:V)) ∈ C

def HasPackets (V : Type*) [NormedAddCommGroup V] (m g : ℝ) : Prop :=
  ∀ b > m, ∃ a : ℝ, 0 < a ∧ a < b ∧ Nonempty (Packet V a g)

variable [NormedSpace ℝ V] [Nontrivial V] {a g m : ℝ}

theorem hull_open (hag : a < g) (p : V) : IsOpen (hull a g p) := by
  have he : hull a g p =
      {z : ℝ × V | a - radius (g-a) (z.2-p) < z.1} ∩ {z | z.1 < g} :=
    Set.ext fun z => exact hag p z.2 z.1
  rw [he]
  refine (isOpen_lt ?_ continuous_fst).inter (isOpen_lt continuous_fst continuous_const)
  exact continuous_const.sub ((continuous_const.add
    ((continuous_snd.sub continuous_const).norm.pow 2)).sqrt)

variable (P : Packet V a g)
include P

theorem Packet.exclusion (hag : a < g) : Disjoint P.C (hull a g P.p) := by
  rw [← (hull_open hag P.p).interior_eq]
  refine P.continuation a g P.p hag
    ⟨a,g-a,P.p,admissible_iff.mpr ⟨by linarith,by simp,by linarith⟩⟩ ?_
  refine Set.disjoint_left.mpr fun z hz hreg => ?_
  rcases P.sub hz with h|h
  · exact hreg.1.not_ge (P.left z h)
  · exact hreg.2.not_ge (P.right z h)

theorem Packet.invariant (ha : 0 < a) (hag : a < g) :
    (g-a)^2 + ‖P.p‖^2 ≤ a^2 := by
  by_contra! h
  have ht : a < radius (g-a) ((0:V)-P.p) := by
    simpa [radius] using Real.lt_sqrt_of_sq_lt h
  exact Set.disjoint_left.mp (P.exclusion hag) P.charge
    ((exact hag P.p 0 0).2 ⟨sub_neg.mpr ht,ha.trans hag⟩)

theorem Packet.bound (ha : 0 < a) : g ≤ 2*a := by
  by_contra! h
  nlinarith [P.invariant ha (by linarith),sq_nonneg ‖P.p‖]

omit P in
theorem threshold (hp : HasPackets V m g) : g ≤ 2*m := by
  by_contra! h
  obtain ⟨a,ha,hab,⟨Q⟩⟩ := hp (g/2) (by linarith)
  linarith [Q.bound ha]

end Completion

variable {V X A : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [Nontrivial V]
  [MeasurableSpace X] [NormedRing A] [NormedSpace ℝ A]
  {F : Fin 3 → ℕ → ℕ → A} {N : ℕ} {B M g m : ℝ}

theorem Data.gap (S : Data X) (ho : S.Observed F) (hr : ∀ i, Run N B M (F i))
    (ht : S.Reads g) (hp : Completion.HasPackets V m g) :
    1/2 ≤ g ∧ 1/4 ≤ m := by
  have h := S.detector ho hr ht
  exact ⟨h,by linarith [Completion.threshold hp]⟩

end YMMassGap.Descent
