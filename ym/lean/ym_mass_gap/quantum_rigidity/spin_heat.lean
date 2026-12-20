module

public import ym_mass_gap.quantum_rigidity.spin_mesh

/-!
# Discrete heat equation in Fourier coordinates, shift-bits.md §5

The spatial displacement is an integer lift. The two detector differences
give the average of the two zero-displacement terms minus the two nearest
neighbors, divided by four.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Real
namespace YMMassGap.SpinHeat
open SpinMesh

def mode (θ x t : ℝ) := cos (x * θ) * exp (-4*t*sin (θ/2)^2)

def heat (N : ℕ) (x t : ℝ) :=
  (∑ j ∈ Finset.range N, mode (angle N j) x t) / (N:ℝ)

theorem symbol (θ : ℝ) : cos θ = 1 - 2*sin (θ/2)^2 := by
  simpa only [show 2*(θ/2) = θ by ring] using Real.cos_two_mul_eq_one_sub (θ/2)

theorem evolution (θ x t : ℝ) :
    HasDerivAt (mode θ x)
      (mode θ (x+1) t + mode θ (x-1) t - 2*mode θ x t) t := by
  have h := ((((hasDerivAt_id' t).const_mul (-4)).mul_const (sin (θ/2)^2)).exp).const_mul
    (cos (x*θ))
  convert h using 1
  · rfl
  unfold mode
  rw [add_mul,sub_mul,one_mul,cos_add,cos_sub,symbol θ]
  ring

theorem heat_equation (N : ℕ) (x t : ℝ) :
    HasDerivAt (heat N x)
      (heat N (x+1) t + heat N (x-1) t - 2*heat N x t) t := by
  have h := (HasDerivAt.fun_sum (u := Finset.range N)
    (fun j _ => evolution (angle N j) x t)).div_const (N:ℝ)
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at h
  unfold heat
  rw [← mul_div_assoc,← add_div,← sub_div]
  exact h

theorem detector (t : ℝ) (N : ℕ) :
    (heat N 0 t - heat N 1 t - heat N (-1) t + heat N 0 t)/4 = SpinMesh.spectrum t N := by
  have h (θ : ℝ) : mode θ 0 t - mode θ 1 t - mode θ (-1) t + mode θ 0 t =
      4 * (sin (θ/2)^2 * exp (-4*t*sin (θ/2)^2)) := by
    simp only [mode, zero_mul, one_mul, neg_mul, cos_neg, cos_zero, symbol θ]
    ring
  unfold heat SpinMesh.spectrum
  rw [← sub_div,← sub_div,← add_div,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  simp_rw [h]
  rw [← Finset.mul_sum]
  ring

theorem periodic {N : ℕ} (he : Even N) (hn : 0 < N) (x t : ℝ) :
    heat N (x+N) t = heat N x t := by
  obtain ⟨k,hk⟩ := he
  unfold heat
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  have e : (x+N)*angle N j = x*angle N j - k*(2*π) + j*(2*π) := by
    rw [add_mul]
    have h : (N:ℝ) = k+k := by exact_mod_cast hk
    have d : (N:ℝ) * angle N j = -(N:ℝ)*π + j*(2*π) := by
      unfold angle
      field_simp
    rw [d]
    linarith [congrArg (fun y : ℝ => y*π) h]
  unfold mode
  rw [e,cos_add_nat_mul_two_pi,cos_sub_nat_mul_two_pi]

theorem initial {N m : ℕ} (hm : m < N) :
    heat N m 0 = if m = 0 then 1 else 0 := by
  have hn := lt_of_le_of_lt (Nat.zero_le m) hm
  by_cases h : m = 0
  · subst m
    simp [heat,mode,div_self (by positivity : (N:ℝ) ≠ 0)]
  have hp := Nat.pos_of_ne_zero h
  let d : ℝ := m*π/N
  have hd : 0 < sin d := by
    apply sin_pos_of_pos_of_lt_pi (by unfold d; positivity)
    unfold d
    rw [div_lt_iff₀ (by positivity),mul_comm π]
    exact mul_lt_mul_of_pos_right (by exact_mod_cast hm) pi_pos
  let g (j : ℕ) := sin (m*angle N j - d)
  have step (i : ℕ) : 2*sin d * cos (m*angle N i) = g (i+1) - g i := by
    have e : m*angle N (i+1) - d = m*angle N i + d := by
      unfold angle d
      push_cast
      ring
    unfold g
    rw [e,sin_add,sin_sub]
    ring
  have last : g N = g 0 := by
    have e : m*angle N N - d = (m*angle N 0 - d) + m*(2*π) := by
      unfold angle
      push_cast
      field_simp
      ring
    unfold g
    rw [e,sin_add_nat_mul_two_pi]
  have z : 2*sin d * (∑ i ∈ Finset.range N, cos (m*angle N i)) = 0 := by
    rw [Finset.mul_sum]
    simp_rw [step]
    rw [Finset.sum_range_sub,last,sub_self]
  simp [heat,mode,h,(mul_eq_zero.mp z).resolve_left (by positivity)]

open Filter
open scoped Topology

theorem detector_limit (t : ℝ) :
    Tendsto (fun n : ℕ => (heat (2*n) 0 t - heat (2*n) 1 t - heat (2*n) (-1) t +
      heat (2*n) 0 t)/4) atTop (𝓝 (SpinControl.rho t)) := by
  simp_rw [detector]
  exact (infinite_ring t).comp (tendsto_atTop_mono (f := id) (fun n => by
    simp only [id_eq]; omega) tendsto_id)

end YMMassGap.SpinHeat
