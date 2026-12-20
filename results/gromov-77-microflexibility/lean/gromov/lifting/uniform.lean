module

public import gromov.lifting.family

@[expose] public section

/-! A single summable majorant per derivative order, uniform on a compact parameter space. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets Gromov.Nash

namespace Gromov.Lifting

variable {n q k j : ℕ} {P Q : Type} [TopologicalSpace P] [TopologicalSpace Q]
  {m i d : ℕ} {S : Machine n q k} {c : Clock m}
  {X : P → R n → R q} {g : P → R n → Mat n} {Z : Setup S m}

def On (K : Set (R n)) {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (V : P → R n → F) := ∀ p, ∀ x ∈ K, Family V p x

lemma uniform_bounds [CompactSpace P] {K : Set (R n)} (hK : IsCompact K)
    (hx : On K X) (hg : On K g) (j : ℕ) :
    ∃ B, 1 ≤ B ∧ ∀ a, DataBound K (X a) (g a) j B := by
  have hc := (isCompact_univ (X := P)).prod hK
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn
    (f := fun z => jet j (X z.1) z.2)
    (fun z hz => ((hx _ _ hz.2).jets j).continuousWithinAt)
  obtain ⟨D,hD⟩ := hc.exists_bound_of_continuousOn
    (f := fun z => jet j (g z.1) z.2)
    (fun z hz => ((hg _ _ hz.2).jets j).continuousWithinAt)
  refine ⟨max 1 (max B D),le_max_left _ _,fun p x hy => ⟨control_iff.mpr ?_,control_iff.mpr ?_⟩⟩
  · exact (hB (p,x) ⟨trivial,hy⟩).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (hD (p,x) ⟨trivial,hy⟩).trans ((le_max_right _ _).trans (le_max_right _ _))

structure Batch (Z : Setup S m) (c : Clock m) (X : P → R n → R q)
    (g : P → R n → Mat n) : Prop where
  run : ∀ a, Run Z c (X a) (g a)
  base : On Z.outer X
  target : On Z.outer g

namespace Batch
variable [CompactSpace P]

lemma bounds (H₀ : Batch Z c X g) (j : ℕ) :
    ∃ B, 1 ≤ B ∧ ∀ a, DataBound Z.outer (X a) (g a) j B :=
  uniform_bounds Z.compact.cthickening H₀.base H₀.target j

theorem rapid (H₀ : Batch Z c X g) (hd : power m ≤ d) :
    ∀ᶠ i in atTop, ∀ a, Error c (X a) (g a) (path S c (X a) (g a) i) k i d := by
  induction d,hd using Nat.le_induction with
  | base => exact Eventually.of_forall fun i a => (H₀.run a).error i
  | succ d hd ih =>
    obtain ⟨B,hB,h⟩ := H₀.bounds (needed m d)
    obtain ⟨C,H⟩ := Z.improvement hd hB
    obtain ⟨N,hN⟩ := eventually_atTop.1 ((ih.and (eventually_ge_atTop (depth m d))).and (c.improve C d))
    filter_upwards [eventually_ge_atTop (N+1)] with i hi'
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
    obtain ⟨⟨hi,hp⟩,hc⟩ := hN i (by omega)
    intro a
    have R₀ := H₀.run a
    exact (H R₀.toInput (h a) (R₀.valid i) (R₀.valid (i+1))
      (hp.trans (Nat.le_add_left _ _)) (hi a)).mono le_rfl hc

theorem majorant (H₀ : Batch Z c X g) (j : ℕ) :
    ∃ v : ℕ → ℝ, Summable v ∧ ∀ i a, Bound j (increment S c (X a) (g a) i) (v i) := by
  let d := power m + (j+2)
  let A := (Ksmooth n q j).cost
  let b := fun i => A * c.t i^j * 2^passes m i * (Z.D / c.t i^power m)
  let w := fun i => A * Z.D * (decay i / c.t 0)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (H₀.rapid (d := d) (Nat.le_add_right _ _))
  refine ⟨fun i => if N ≤ i then w i else b i,?_,?_⟩
  · have hs : Summable w := (summable_decay.div_const _).mul_left _
    refine hs.congr_atTop ?_
    filter_upwards [eventually_ge_atTop N] with i hi
    simp [hi]
  · intro i a
    have R₀ := H₀.run a
    dsimp only
    split
    · rename_i hi
      have hA := zero_le_one.trans (Ksmooth n q j).pos
      have hp := c.pos i
      have hD := Z.nonneg
      refine (R₀.term j i (hN i hi a)).mono ?_
      apply le_trans _ (show A * Z.D * (1 / c.t i) ≤ w i from
        mul_le_mul_of_nonneg_left (c.tail i) (mul_nonneg hA hD))
      rw [← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ (by positivity) hp]
      calc
        _ ≤ A * c.t i^j * c.t i * Z.D * c.t i := by
          unfold A
          gcongr
          exact c.cost i
        _ = A * Z.D * 1 * c.t i^(j+2) := by rw [pow_add]; ring
        _ ≤ _ := by
          have ht := c.one i
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht (by unfold d; omega))
            (by unfold A; positivity)
    · exact R₀.term j i (R₀.error i)

end Batch

end Gromov.Lifting
end
