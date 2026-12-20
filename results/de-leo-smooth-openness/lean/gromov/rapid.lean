module

public import gromov.advance

@[expose] public section

/-! Induction at the fixed initial order. Bootstrap along the same sequence for smooth data. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff
open Gromov.Targets Filter Metric Set Topology

namespace Gromov.Nash

variable {n q k j : ℕ} {F G H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
  {f : R n → F} {g : R n → G} {x : R n} {B C t : ℝ}

variable {m i d : ℕ} {S : Machine n q k} {c : Clock m}
  {X u : R n → R q} {g₀ : R n → Mat n} {Z : Setup S m}

def path (S : Machine n q k) (c : Clock m) (X : R n → R q) (g₀ : R n → Mat n) :
    ℕ → R n → R q := Nat.rec 0 (step S c X g₀)

def increment (S : Machine n q k) (c : Clock m) (X : R n → R q) (g₀ : R n → Mat n)
    (i : ℕ) := c.update i (S.correction (X + path S c X g₀ i) g₀)

lemma path_next (S : Machine n q k) (c : Clock m) (X : R n → R q) (g₀ : R n → Mat n)
    (i : ℕ) : path S c X g₀ (i+1) = path S c X g₀ i + increment S c X g₀ i := rfl

structure Run (Z : Setup S m) (c : Clock m) (X : R n → R q) (g₀ : R n → Mat n)
    : Prop extends Input Z X g₀ where
  valid : ∀ i, Stage Z c i (path S c X g₀ i)
  error : ∀ i, Error c X g₀ (path S c X g₀ i) k i (power m)

theorem Setup.run (Z : Setup S m) :
    ∃ c : Clock m, ∀ {X : R n → R q} {g₀ : R n → Mat n}, Input Z X g₀ →
      Small k (g₀ - phi X) (1 / c.t 0 ^ power m) → Run Z c X g₀ := by
  obtain ⟨C,H⟩ := Z.improvement le_rfl Z.large
  obtain ⟨c,hc⟩ := Clock.exists_large m
    (max C (max (2^start m / Z.δ) (ceiling n q m Z.D / Z.δ)))
  obtain ⟨hC,hC'⟩ := max_le_iff.mp hc
  obtain ⟨ht,hl⟩ := max_le_iff.mp hC'
  refine ⟨c,?_⟩
  intro X g₀ I h0
  have good (i : ℕ) : Stage Z c i (path S c X g₀ i) ∧
      Error c X g₀ (path S c X g₀ i) k i (power m) := by
    induction i with
    | zero =>
      have h := history_zero (n := n) (q := q) c Z.D
      change Stage Z c 0 0 ∧ Error c X g₀ 0 k 0 (power m)
      refine ⟨⟨contDiff_const,fun _ _ => rfl,h,h.low Z.nonneg Z.pos hl⟩,?_⟩
      rwa [Error,add_zero]
    | succ i ih =>
      have hn := I.next ih.1 ih.2 ht hl
      have e := H I I.bound ih.1 hn (Nat.le_add_right _ _) ih.2
      exact ⟨hn,e.mono le_rfl (c.reset hC i _)⟩
  exact ⟨I,fun i => (good i).1,fun i => (good i).2⟩

namespace Run

theorem rapid (R₀ : Run Z c X g₀) (hd : power m ≤ d) :
    ∀ᶠ i in atTop, Error c X g₀ (path S c X g₀ i) k i d := by
  induction d,hd using Nat.le_induction with
  | base => exact Eventually.of_forall R₀.error
  | succ d hd ih =>
    obtain ⟨B,hB,h⟩ := R₀.toInput.all_orders (needed m d)
    obtain ⟨C,H⟩ := Z.improvement hd hB
    obtain ⟨N,hN⟩ := eventually_atTop.1 ((ih.and (eventually_ge_atTop (depth m d))).and (c.improve C d))
    filter_upwards [eventually_ge_atTop (N+1)] with i hi'
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
    obtain ⟨⟨hi,hp⟩,hc⟩ := hN i (by omega)
    exact (H R₀.toInput h (R₀.valid i) (R₀.valid (i+1))
      (hp.trans (Nat.le_add_left _ _)) hi).mono le_rfl hc

lemma smooth (R₀ : Run Z c X g₀) (i : ℕ) :
    ContDiff ℝ ∞ (increment S c X g₀ i) :=
  smooth_reg (R₀.toInput.smooth (R₀.valid i)) _ _

lemma term (R₀ : Run Z c X g₀) (j : ℕ) (i : ℕ)
    (he : Error c X g₀ (path S c X g₀ i) k i d) :
    Bound j (increment S c X g₀ i)
      ((Ksmooth n q j).cost * c.t i^j * 2^passes m i * (Z.D / c.t i^d)) :=
  (Ksmooth n q j).bound (R₀.toInput.smooth (R₀.valid i)) (R₀.toInput.compact (R₀.valid i))
    (R₀.toInput.low (R₀.valid i) he) (c.pos i) _ j le_rfl

theorem majorant (R₀ : Run Z c X g₀) (j : ℕ) :
    ∃ v : ℕ → ℝ, Summable v ∧ ∀ i, Bound j (increment S c X g₀ i) (v i) := by
  let d := power m + (j+2)
  let A := (Ksmooth n q j).cost
  let b := fun i => A * c.t i^j * 2^passes m i * (Z.D / c.t i^power m)
  let w := fun i => A * Z.D * (decay i / c.t 0)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (R₀.rapid (d := d) (Nat.le_add_right _ _))
  refine ⟨fun i => if N ≤ i then w i else b i,?_,?_⟩
  · have hs : Summable w := (summable_decay.div_const _).mul_left _
    refine hs.congr_atTop ?_
    filter_upwards [eventually_ge_atTop N] with i hi
    simp [hi]
  · intro i
    dsimp only
    split
    · rename_i hi
      have hA := zero_le_one.trans (Ksmooth n q j).pos
      have hp := c.pos i
      have hD := Z.nonneg
      refine (R₀.term j i (hN i hi)).mono ?_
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

end Run
end Gromov.Nash
end
