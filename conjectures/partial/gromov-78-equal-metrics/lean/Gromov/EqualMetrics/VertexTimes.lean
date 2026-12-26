module

public import Gromov.EqualMetrics.LocalMotion

@[expose] public section
noncomputable section
set_option autoImplicit false

open Filter Topology

namespace Gromov.EqualMetrics.Folding

variable {n q k : ℕ}
open Set AffineMap
variable {T : Type} [Fintype T] [DecidableEq T]
variable {a c : Node T} {C : Cube T} {x y : A T}


namespace Fine

variable {F : Type} [NormedAddCommGroup F]

lemma stops (v : F) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Finset ℝ, 1 ∈ S ∧ (∀ t ∈ S, t ∈ Ioc (0:ℝ) 1) ∧
      ∀ t ∈ Ioc (0:ℝ) 1, ∃ u, (u = 0 ∨ u ∈ S) ∧ u < t ∧ (t-u)*‖v‖ ≤ ε := by
  classical
  obtain ⟨N,hN⟩ := exists_nat_gt (‖v‖/ε)
  have hn : 0 < (N:ℝ) := lt_of_le_of_lt (by positivity) hN
  have hn' : 0 < N := by exact_mod_cast hn
  let f (i : ℕ) := (i:ℝ)/N
  let S := (Finset.Ioc 0 N).image f
  refine ⟨S,Finset.mem_image.mpr ⟨N,Finset.mem_Ioc.mpr ⟨hn',le_rfl⟩,div_self hn.ne'⟩,?_,?_⟩
  · intro t ht
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨hi,hj⟩ := Finset.mem_Ioc.mp hi
    exact ⟨div_pos (by exact_mod_cast hi) hn,(div_le_one hn).mpr (by exact_mod_cast hj)⟩
  intro t ht
  let i := ⌈t*N⌉₊ - 1
  have ht0 : 0 < t*(N:ℝ) := mul_pos ht.1 hn
  have hp := Nat.ceil_pos.mpr ht0
  have he : (i : ℝ) = (⌈t*N⌉₊:ℝ)-1 := by simp only [i,Nat.cast_sub hp,Nat.cast_one]
  have hl : (i : ℝ) < t*N := by linarith [Nat.ceil_lt_add_one ht0.le]
  have hh : t*N ≤ (i:ℝ)+1 := by linarith [Nat.le_ceil (t*N)]
  have he' : (t-f i)*N ≤ 1 := by rw [sub_mul,show f i * N = (i:ℝ) from div_mul_cancel₀ _ hn.ne']; linarith
  refine ⟨f i,?_,(div_lt_iff₀ hn).mpr hl,?_⟩
  · by_cases hi : i = 0
    · exact .inl (by simp [f,hi])
    have hu : i ≤ N := by
      exact_mod_cast (hl.trans_le (mul_le_of_le_one_left hn.le ht.2)).le
    exact .inr (Finset.mem_image.mpr ⟨i,Finset.mem_Ioc.mpr ⟨by omega,hu⟩,rfl⟩)
  · apply (mul_le_mul_iff_right₀ hn).mp
    have hu := (div_lt_iff₀ hε).mp hN
    nlinarith [mul_le_mul_of_nonneg_right he' (norm_nonneg v)]

omit [Fintype T] in
lemma positive_corner {l : ℝ} (hC : RegularBox C l) (ha : point a ∈ C.carrier) (i : T) : 1 ≤ a i :=
  (hC.up i).trans (Int.cast_le (R := ℝ) |>.mp (ha i).1)

omit [Fintype T] in
lemma width_corner {l : ℝ} (hC : RegularBox C l) (ha : point a ∈ C.carrier) (i : T) :
    width (a i) ≤ l := by
  have hu : C.low i ≤ a i := Int.cast_le (R := ℝ) |>.mp (ha i).1
  have ht : tick (C.low i) ≤ tick (a i) := Real.sqrt_le_sqrt (by exact_mod_cast hu)
  have ht' : tick (C.low i+1) ≤ tick (a i+1) :=
    Real.sqrt_le_sqrt (by exact_mod_cast (show C.low i + 1 ≤ a i+1 by omega))
  have hl := zero_le_one.trans (hC.up i)
  have hp := width_pos (hl.trans hu)
  apply le_trans _ (hC.upper i)
  apply (mul_le_mul_iff_left₀ (show 0 < tick (C.low i+1) + tick (C.low i) from
    add_pos (tick_pos (by omega)) (tick_pos (hC.up i)))).mp
  rw [width_unit hl]
  exact (mul_le_mul_of_nonneg_left (add_le_add ht' ht) hp.le).trans_eq (width_unit (hl.trans hu))

structure Timing (u : Node T → F) where
  times : Node T → Finset ℝ
  last : ∀ a, 1 ∈ times a
  interval : ∀ a t, t ∈ times a → t ∈ Ioc (0:ℝ) 1
  gap : ∀ {l : ℝ} {C : Cube T} {a : Node T}, RegularBox C l → point a ∈ C.carrier →
    ∀ t ∈ Ioc (0:ℝ) 1, ∃ s, (s = 0 ∨ s ∈ times a) ∧ s < t ∧
      (t-s)*‖u a‖ ≤ allowance T*l

def timing (u : Node T → F) (i : T) : Timing u := by
  let ε (a : Node T) := allowance T * width (max 1 (a i))
  have hp (a : Node T) : 0 < ε a := mul_pos (allowance_pos _) (width_pos (by omega))
  choose S hS hs hg using fun a => stops (u a) (hp a)
  refine ⟨S,hS,hs,?_⟩
  intro l C a hC ha t ht
  obtain ⟨s,h,hh,he⟩ := hg a t ht
  refine ⟨s,h,hh,he.trans ?_⟩
  unfold ε
  rw [max_eq_right (positive_corner hC ha i)]
  exact mul_le_mul_of_nonneg_left (width_corner hC ha i) (allowance_pos _).le

end Fine

end Gromov.EqualMetrics.Folding
end
