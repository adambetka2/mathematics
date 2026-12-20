module

public import gromov.lifting.dependence

@[expose] public section

/-! Uniform three-quarter power estimate at zero residual. Constants may depend on the compact family. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff
open Filter Topology Set Gromov.Targets Gromov.Nash

namespace Gromov.Lifting

variable {n q k j m : ℕ} {S : Machine n q k} {c : Clock m}
  {P : Type} [TopologicalSpace P] [CompactSpace P]
  {Z : Setup S m} {X : P → R n → R q} {g : P → R n → Mat n}

namespace Estimate

lemma interpolate {a C t r : ℝ} {d : ℕ}
    (ha : 0 ≤ a) (hc : 0 ≤ C) (ht : 0 < t) (hr : 0 ≤ r)
    (h₁ : a ≤ C * t^d * r^4) (h₂ : a ≤ C / t^(3*d+4)) :
    a ≤ C * (1/t) * r^3 := by
  apply le_of_pow_le_pow_left₀ (n := 4) (by decide) (by positivity)
  calc
    _ = a^3 * a := pow_succ _ _
    _ ≤ (C * t^d * r^4)^3 * (C / t^(3*d+4)) :=
      mul_le_mul (pow_le_pow_left₀ ha h₁ _) h₂ ha (by positivity)
    _ = _ := by
      rw [pow_add,show 3*d = d*3 by omega,pow_mul t d]
      field_simp

end Estimate

namespace Batch
open Estimate

lemma high_decay (H : Batch Z c X g) (j l : ℕ) :
    ∃ B, 0 ≤ B ∧ ∀ i p, Bound j (increment S c (X p) (g p) i) (B / c.t i^l) := by
  let d := power m + (j+1+l)
  let A := (Ksmooth n q j).cost
  have ha : 0 ≤ A := zero_le_one.trans (Ksmooth n q j).pos
  have hd := Z.nonneg
  obtain ⟨N,hN⟩ := eventually_atTop.1 (H.rapid (d := d) (Nat.le_add_right _ _))
  obtain ⟨v,_,hv⟩ := H.majorant j
  obtain ⟨D,hD⟩ := ((Finset.range N).finite_toSet.image
    (fun i => v i * c.t i ^ l)).bddAbove
  refine ⟨max D (A*Z.D),le_trans (mul_nonneg ha hd) (le_max_right _ _),fun i p => ?_⟩
  have ht := c.pos i
  have ho := c.one i
  by_cases h : N ≤ i
  · refine ((H.run p).term j i (hN i h p)).mono ?_
    change A * c.t i ^ j * 2^passes m i * (Z.D / c.t i^d) ≤ _
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ ≤ A * c.t i ^ j * c.t i * Z.D * c.t i ^ l := by gcongr; exact c.cost i
      _ = A * Z.D * c.t i ^ (j+1+l) := by rw [pow_add _ (j+1) l,pow_succ]; ring
      _ ≤ _ := by
        apply mul_le_mul (le_max_right _ _) (pow_le_pow_right₀ ho (Nat.le_add_left _ _))
          (by positivity) (le_trans (mul_nonneg ha hd) (le_max_right _ _))
  · apply (hv i p).mono
    rw [le_div_iff₀ (by positivity)]
    exact le_trans (hD (Set.mem_image_of_mem _ (show i ∈ (Finset.range N : Set ℕ) from
      Finset.mem_range.mpr (lt_of_not_ge h)))) (le_max_left _ _)

lemma scaled (H : Batch Z c X g) (j : ℕ) :
    ∃ v : ℕ → ℝ, Summable v ∧ (∀ i, 0 ≤ v i) ∧ ∀ p r, 0 ≤ r →
      Small k (g p - phi (X p)) (r^4) → ∀ i, Bound j (increment S c (X p) (g p) i) (v i * r^3) := by
  obtain ⟨d,h⟩ := crude Z c j
  obtain ⟨B,hB,hb⟩ := H.high_decay j (3*d+4)
  let C := max B (loss Z j)
  have hc : 0 ≤ C := hB.trans (le_max_left _ _)
  have ht := c.pos 0
  refine ⟨fun i => C * (decay i / c.t 0),(summable_decay.div_const _).mul_left _,?_,?_⟩
  · exact fun i => mul_nonneg hc (div_nonneg (decay_pos i).le ht.le)
  intro p r hr he i x
  have hp := c.pos i
  refine le_trans (interpolate (d := d) (norm_nonneg _) hc hp hr ?_ ?_)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (c.tail i) hc) (by positivity))
  · exact le_trans (h (H.run p) he i x)
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (by positivity))
  · exact le_trans (hb i p x) (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))

theorem holder (H : Batch Z c X g) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p r, 0 ≤ r → Small k (g p - phi (X p)) (r^4) →
      Bound j (solution S c (X p) (g p)) (C * r^3) := by
  choose v hv h using H.majorant
  obtain ⟨w,hw,hw',hh⟩ := H.scaled j
  refine ⟨∑' i, w i,tsum_nonneg hw',fun p r hr he x => ?_⟩
  unfold solution
  rw [iteratedFDeriv_tsum_apply (N := ⊤) (H.run p).smooth (fun a _ => hv a)
    (fun a i y _ => h a i p y) (by simp),← tsum_mul_right]
  have hs : Summable (fun i => ‖iteratedFDeriv ℝ j (increment S c (X p) (g p) i) x‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => hh p r hr he i x)
      (hw.mul_right (r^3))
  exact (norm_tsum_le_tsum_norm hs).trans
    (hs.tsum_le_tsum (fun i => hh p r hr he i x) (hw.mul_right (r^3)))

end Batch

end Gromov.Lifting
end
