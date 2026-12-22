module

public import MassGap.Torus.Bulk
public import MassGap.Torus.Plaquette
public import Mathlib.Analysis.PSeries

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Real Topology Filter
open Gromov.Quantum.ThermalScale YMMassGap.RigidityStep

namespace YMMassGap.Torus

def rung (k : ℕ) : ℕ := 3*3^k

theorem rung_ge (k : ℕ) : 3 ≤ rung k := Nat.le_mul_of_pos_right _ (by positivity)

section Ladder
variable {G : Type} [Group G] [TopologicalSpace G]

def reading [MeasurableSpace G] (A : Action G) (ν : Measure G) (k : ℕ) (b : ℝ) : ℝ :=
  ThermalBridge.pressure (table (A.at b) ν) (rung k)

variable [MeasurableSpace G] {ν : Measure G} [IsProbabilityMeasure ν] (A : Action G)

theorem reading_zero (k : ℕ) : reading A ν k 0 = 0 := by
  have z (a b c t : ℕ) : table (A.at 0) ν a b c t = 0 := by
    unfold table torus part
    simp [energy_at]
  unfold reading ThermalBridge.pressure ThermalBridge.cube
  simp [z]

variable [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [BorelSpace G]

theorem reading_cont (k : ℕ) : Continuous (reading A ν k) := by
  obtain ⟨M,_,hM⟩ := A.bounded
  have side (a b c t : ℕ) : Continuous fun b' => log (torus (A.at b') ν a b c t) := by
    refine continuous_iff_continuousAt.mpr fun b' => ?_
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    have lim : Tendsto (fun x : ℝ => |x-b'| * (12 * M * (a*b*c*t : ℕ))) (𝓝 b') (𝓝 0) := by
      have h : Continuous (fun x : ℝ => |x-b'| * (12 * M * (a*b*c*t : ℕ))) := by fun_prop
      simpa using h.tendsto b'
    exact squeeze_zero (fun _ => norm_nonneg _)
      (fun x => torus_lipschitz (ν := ν) _ A hM x b' a b c t) lim
  exact (continuous_const.mul (side _ _ _ _)).sub (side _ _ _ _)

variable [T2Space G] [ν.IsInvInvariant] [ν.IsOpenPosMeasure]

theorem reading_next {k : ℕ} {b : ℝ} (h : reading A ν k b ≤ 3/2000) :
    reading A ν (k+1) b ≤ 1/2000 := by
  have i := ThermalBridge.reserve (exists_tori (ν := ν) (A.at b)).some (rung_ge k) h
  rwa [show 3*rung k = rung (k+1) by unfold rung; ring] at i

theorem reading_test {k : ℕ} {b : ℝ} (h : reading A ν k b ≤ 3/2000) :
    Test (table (A.at b) ν) (rung k) :=
  ThermalBridge.test (exists_tori (ν := ν) (A.at b)).some (rung_ge k) h

omit [T2Space G] [ν.IsInvInvariant] [ν.IsOpenPosMeasure] in

theorem first_crossing {k : ℕ} {c : ℝ} (hc : 0 ≤ c) (h : 3/2000 ≤ reading A ν k c) :
    ∃ b, 0 < b ∧ b ≤ c ∧ reading A ν k b = 3/2000 ∧
      ∀ x, 0 ≤ x → x ≤ b → reading A ν k x ≤ 3/2000 := by
  let S : Set ℝ := Ici 0 ∩ {x | 3/2000 ≤ reading A ν k x}
  have cl : IsClosed S :=
    isClosed_Ici.inter (isClosed_le continuous_const (reading_cont A k))
  have bd : BddBelow S := ⟨0,fun x hx => hx.1⟩
  have mem : sInf S ∈ S := cl.csInf_mem ⟨c,hc,h⟩ bd
  have low (x : ℝ) (h₀ : 0 ≤ x) (h₁ : x < sInf S) : reading A ν k x < 3/2000 := by
    by_contra! g
    exact (notMem_of_lt_csInf h₁ bd) ⟨h₀,g⟩
  have pos : 0 < sInf S := by
    refine lt_of_le_of_ne mem.1 fun e => ?_
    have m : 3/2000 ≤ reading A ν k (sInf S) := mem.2
    rw [← e, reading_zero] at m
    norm_num at m
  have eq : reading A ν k (sInf S) = 3/2000 := by
    refine le_antisymm ?_ mem.2
    have left : Tendsto (reading A ν k) (𝓝[<] (sInf S)) (𝓝 (reading A ν k (sInf S))) :=
      (reading_cont A k).continuousAt.continuousWithinAt
    refine le_of_tendsto left ?_
    filter_upwards [Ioo_mem_nhdsLT pos] with x hx
    exact (low x hx.1.le hx.2).le
  refine ⟨sInf S,pos,csInf_le bd ⟨hc,h⟩,eq,fun x h₀ h₁ => ?_⟩
  rcases h₁.lt_or_eq with l|e
  · exact (low x h₀ l).le
  · rw [e, eq]

theorem ladder {c : ℝ} (hc : 0 ≤ c) (soft : ∀ k, 3/2000 < reading A ν k c) :
    ∃ b : ℕ → ℝ, 0 < b 0 ∧ (∀ k, b k < b (k+1)) ∧ (∀ k, b k < c) ∧
      (∀ k, reading A ν k (b k) = 3/2000) ∧
      ∀ k, Test (table (A.at (b k)) ν) (rung k) := by
  choose b pos le eq low using fun k => first_crossing A hc (soft k).le
  have lt (k : ℕ) : b k < c := lt_of_le_of_ne (le k) fun e => by
    have h := soft k
    rw [← e, eq k] at h
    exact lt_irrefl _ h
  refine ⟨b,pos 0,fun k => ?_,lt,eq,fun k => reading_test A (eq k).le⟩
  by_contra! h
  have n := reading_next A (low k _ (pos (k+1)).le h)
  rw [eq (k+1)] at n
  norm_num at n

end Ladder

open ThermalBridge.Wilson in
theorem su2_reading (k : ℕ) (b : ℝ) : reading (su2 1) su2Haar k b = P (2*rung k) b := by
  have e : table ((su2 1).at b) su2Haar = table (su2 b) su2Haar := by
    funext x y z t
    unfold table torus part
    congr 2
    funext U
    rw [energy_at]
    congr 2
    unfold energy
    have l (c : ℝ) : (∑ p, ∑ i, (su2 c).link (U (p,i))) = 0 :=
      Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => rfl
    rw [l, l, add_zero, add_zero, mul_div_assoc', Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    change b * (1 * _) = b * _
    rw [one_mul]
  unfold reading
  rw [e]
  exact matches_pressure (table_matches b) (rung_ge k)

end YMMassGap.Torus
