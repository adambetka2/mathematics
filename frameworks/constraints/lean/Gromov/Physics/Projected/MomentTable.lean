module

public import Gromov.Physics.Projected.Crossover
public import Gromov.Physics.Projected.Channels

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Projected.MomentTable

open Weight Module

structure Tag where
  mode : Fin 10
  radius : Fin 11
  parameter : Fin 4
  deriving DecidableEq

def power (i : Fin 10) : ℕ := if i.val < 6 then 0 else if i.val < 8 then 1 else 2

theorem power_weight (i : Fin 10) (t : ℝ) :
    t ^ power i = Channels.weights t i := by
  fin_cases i <;> simp [power, Channels.weights]

def grade (τ : Tag) : ℕ :=
  max (8 - τ.radius.val)
    (if power τ.mode = 0 then 0
     else if power τ.mode = 1 then 10 - (τ.radius.val + 2 * τ.parameter.val)
     else 10 - (τ.radius.val + τ.parameter.val))

theorem grade_le (τ : Tag) (d : ℕ) (hd : d ≤ 8) :
    grade τ ≤ d ↔
      8-d ≤ τ.radius.val ∧ power τ.mode*(8-d) + power τ.mode*2 ≤
        power τ.mode*τ.radius.val + 2*τ.parameter.val := by
  have hp : power τ.mode = 0 ∨ power τ.mode = 1 ∨ power τ.mode = 2 := by
    unfold power; split_ifs <;> simp
  unfold grade
  rcases hp with h|h|h <;> rw [h] <;> simp <;> omega

variable {n : ℕ}

def coeff (addr : Fin n → Tag) (v : Fin n → ℝ) (i : Fin 10) (u : Fin 11) (k : Fin 4) :=
  ∑ l : Fin n, if addr l = ⟨i,u,k⟩ then v l else 0

def Bounded (addr : Fin n → Tag) (v : Fin n → ℝ) (d : ℕ) : Prop :=
  ∀ i, Uniform (coeff addr v i) (8-d) (power i) 2

theorem coeff_at {addr : Fin n → Tag} (ha : Function.Injective addr)
    (v : Fin n → ℝ) (l : Fin n) :
    coeff addr v (addr l).mode (addr l).radius (addr l).parameter = v l := by
  unfold coeff
  change (∑ j, if addr j = addr l then v j else 0) = v l
  simp [ha.eq_iff]

theorem evaluation (addr : Fin n → Tag) (v : Fin n → ℝ) (s t : ℝ) (i : Fin 10) :
    evaluate (coeff addr v i) s t =
      ∑ l : Fin n, if (addr l).mode = i then
        v l * t^(addr l).parameter.val * s^(addr l).radius.val else 0 := by
  unfold evaluate coeff
  simp_rw [Finset.sum_mul]
  conv_lhs =>
    enter [2, u]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  obtain ⟨b,c,d⟩ := addr l
  by_cases hb : b = i
  · simp [hb, ite_mul, ite_and, Finset.sum_ite_irrel]
  · simp [hb]

theorem bounded_iff {addr : Fin n → Tag} (ha : Function.Injective addr)
    (v : Fin n → ℝ) (d : ℕ) (hd : d ≤ 8) :
    Bounded addr v d ↔ ∀ l, d < grade (addr l) → v l = 0 := by
  constructor
  · intro h l hl
    by_contra hv
    have hh := (uniform_iff.mp (h (addr l).mode)) (addr l).radius (addr l).parameter
      (by rw [coeff_at ha]; exact hv)
    exact (not_le_of_gt hl) ((grade_le _ _ hd).mpr hh)
  · intro h i
    apply uniform_iff.mpr
    intro u k hc
    suffices he : grade ⟨i,u,k⟩ ≤ d from (grade_le _ _ hd).mp he
    by_contra! hbad
    apply hc
    unfold coeff
    apply Finset.sum_eq_zero
    intro l _
    split
    · rename_i he
      exact h l (he.symm ▸ hbad)
    · rfl

theorem measured_codim {X : Type*} [AddCommGroup X] [Module ℝ X]
    (M : X →ₗ[ℝ] (Fin n → ℝ)) (hM : Function.Surjective M)
    (keep : Fin n → Prop) [DecidablePred keep] :
    ∃ S : Submodule ℝ X, (∀ x, x ∈ S ↔ ∀ i, keep i → M x i = 0) ∧
      finrank ℝ (X ⧸ S) = Fintype.card {i // keep i} := by
  let T : X →ₗ[ℝ] ({i // keep i} → ℝ) :=
    { toFun := fun x j => M x j.val
      map_add' := by intro x y; funext j; simp
      map_smul' := by intro c x; funext j; simp }
  have ht : Function.Surjective T := by
    intro a
    obtain ⟨x,hx⟩ := hM (fun i => if h : keep i then a ⟨i,h⟩ else 0)
    refine ⟨x,?_⟩
    funext j
    change M x j.val = _
    simp [hx, j.property]
  refine ⟨T.ker,fun x => ?_,?_⟩
  · rw [LinearMap.mem_ker]
    constructor
    · intro h i hi
      exact congrFun h ⟨i,hi⟩
    · intro h
      funext i
      exact h _ i.property
  · rw [(LinearMap.quotKerEquivOfSurjective T ht).finrank_eq, finrank_pi]

end Gromov.Physics.Projected.MomentTable
