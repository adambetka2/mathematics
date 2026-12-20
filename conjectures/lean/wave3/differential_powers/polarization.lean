module
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace Wave3
open Finset
variable {K X : Type} [Field K]

/-- Linear combinations of powers of admissible functions. -/
def powers (L : Submodule K (X → K)) (p : ℕ) : Submodule K (X → K) :=
  Submodule.span K (Set.range fun f : L => (f.val ^ p : X → K))

variable {L : Submodule K (X → K)} {f g : X → K} {a b : ℕ}

theorem atom (h : f ∈ L) (n : ℕ) : f ^ n ∈ powers L n :=
  Submodule.subset_span (Set.mem_range_self (f := fun u : L => u.val ^ n) ⟨f,h⟩)

theorem linear (h : f ∈ L) : f ∈ powers L 1 := by simpa using atom h 1

/-- Vandermonde interpolation as in the project's real packet, now over
any characteristic-zero field and with an arbitrary selected moment. -/
theorem isolate (K : Type) [Field K] [CharZero K] (a b : ℕ) :
    ∃ c : Fin (a+b+1) → K, ∀ i : Fin (a+b+1),
      ∑ j, c j * (j.val : K) ^ i.val =
      if i.val = a then ((a+b).choose a : K)⁻¹ else 0 := by
  let T : (Fin (a+b+1) → K) →ₗ[K] (Fin (a+b+1) → K) :=
    { toFun := fun c i => ∑ j, c j * (j.val : K) ^ i.val
      map_add' := by intros; funext; simp [add_mul, sum_add_distrib]
      map_smul' := by intros; funext; simp [mul_sum, mul_assoc] }
  have inj : Function.Injective T := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    exact Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero
      (f := fun i : Fin (a+b+1) => (i.val : K))
      (by intro i j h; exact Fin.ext (Nat.cast_injective h)) (congrFun hx)
  obtain ⟨c,hc⟩ := LinearMap.injective_iff_surjective.mp inj
    (fun i => if i.val = a then ((a+b).choose a : K)⁻¹ else 0)
  exact ⟨c,congrFun hc⟩

variable [CharZero K]

theorem mixed (hf : f ∈ L) (hg : g ∈ L) (a b : ℕ) :
    f ^ a * g ^ b ∈ powers L (a+b) := by
  obtain ⟨c,hc⟩ := isolate K a b
  have he : ∑ j, c j • ((j.val : K) • f + g) ^ (a+b) = f ^ a * g ^ b := by
    funext x
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul, Pi.pow_apply, Pi.add_apply, Pi.mul_apply]
    simp only [add_pow _ (g x), mul_sum]
    rw [sum_comm, sum_eq_single a]
    · have h := hc ⟨a,by omega⟩
      simp only [ite_true] at h
      have hn : ((a+b).choose a : K) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
      simp only [mul_pow, Nat.add_sub_cancel_left]
      calc
        _ = (∑ j, c j * (j.val : K) ^ a) *
            (f x ^ a * g x ^ b * ((a+b).choose a : K)) := by
              rw [sum_mul]; apply sum_congr rfl; intros; ring
        _ = _ := by rw [h]; field_simp
    · intro i hi hne
      have h := hc ⟨i,mem_range.mp hi⟩
      simp only [hne, ite_false] at h
      simp only [mul_pow]
      calc
        _ = (∑ j, c j * (j.val : K) ^ i) *
            (f x ^ i * g x ^ (a+b-i) * ((a+b).choose i : K)) := by
              rw [sum_mul]; apply sum_congr rfl; intros; ring
        _ = 0 := by rw [h,zero_mul]
    · simp
  rw [← he]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
    (atom (L.add_mem (L.smul_mem _ hf) hg) _)

theorem combine (hf : f ∈ powers L a) (hg : g ∈ powers L b) :
    f * g ∈ powers L (a+b) := by
  induction hf using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨x,rfl⟩ := hu
    induction hg using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨y,rfl⟩ := hv
      exact mixed x.property y.property a b
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ hi hj => rw [mul_add]; exact Submodule.add_mem _ hi hj
    | smul c _ _ hi => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hi
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add _ _ _ _ hi hj => rw [add_mul]; exact Submodule.add_mem _ hi hj
  | smul c _ _ hi => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hi

omit [CharZero K] in
theorem unpack (hp : ∀ c : K, ∃ d : K, d ^ a = c) (hf : f ∈ powers L a) :
    ∃ (m : ℕ) (u : Fin m → L), ∀ x, ∑ i, (u i).val x ^ a = f x := by
  induction hf using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨v,rfl⟩ := h
    exact ⟨1,fun _ => v,by intro x; simp⟩
  | zero => exact ⟨0,Fin.elim0,by simp⟩
  | add _ _ _ _ h₁ h₂ =>
    obtain ⟨m,u,hu⟩ := h₁
    obtain ⟨n,v,hv⟩ := h₂
    refine ⟨m+n,Fin.append u v,fun x => ?_⟩
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, hu, hv, Pi.add_apply]
  | smul c _ _ hi =>
    obtain ⟨m,u,hu⟩ := hi
    obtain ⟨d,rfl⟩ := hp c
    refine ⟨m,fun i => d • u i,fun x => ?_⟩
    simp only [Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul, mul_pow, ← mul_sum, hu]

end Wave3
