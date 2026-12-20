module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Topology.Algebra.Field
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Disjoint periodic cubes and the volume prefactor in stress-packing.md. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Finset
open scoped Topology
namespace YMMassGap.PackingCubes

abbrev Site (L : ℕ) := Fin 3 → ZMod L
abbrev Cell (l : ℕ) := Fin 3 → Fin l

variable {L l : ℕ}

def base (l : ℕ) (i : Cell (L/l)) : Site L := fun k => ((i k).val*l : ℕ)
def inside (u : Cell l) : Site L := fun k => ((u k).val : ℕ)

theorem location (i : Cell (L/l)) (u : Cell l) (k : Fin 3) :
    ((base l i + inside u : Site L) k).val = (i k).val*l + (u k).val := by
  have a : (i k).val*l + (u k).val < L := by
    calc
      _ < ((i k).val+1)*l := by rw [Nat.add_mul, one_mul]; exact Nat.add_lt_add_left (u k).isLt _
      _ ≤ L/l*l := Nat.mul_le_mul_right _ (i k).isLt
      _ ≤ L := Nat.div_mul_le_self _ _
  simp only [Pi.add_apply, base, inside, ← Nat.cast_add, ZMod.val_natCast, Nat.mod_eq_of_lt a]

theorem disjoint {i j : Cell (L/l)} {u v : Cell l}
    (h : (base l i + inside u : Site L) = base l j + inside v) : i = j := by
  funext k
  apply Fin.ext
  have e := congrArg (fun x : Site L => (x k).val) h
  simp only [location] at e
  have a := (u k).isLt
  have b := (v k).isLt
  rcases lt_trichotomy (i k).val (j k).val with f|f|f
  · have g := Nat.mul_le_mul_right l (show (i k).val + 1 ≤ (j k).val from f)
    rw [add_mul, one_mul] at g
    omega
  · exact f
  · have g := Nat.mul_le_mul_right l (show (j k).val + 1 ≤ (i k).val from f)
    rw [add_mul, one_mul] at g
    omega

def packing (L l : ℕ) [NeZero L] : Finset (Site L) :=
  univ.image (base (L := L) l)

variable [NeZero L]

theorem count (hl : 0 < l) : (packing L l).card = (L/l)^3 := by
  have inj : Function.Injective (base (L := L) l) := by
    intro i j h
    let u : Cell l := fun _ => ⟨0,hl⟩
    exact disjoint (u := u) (v := u) (by rw [h])
  rw [packing, card_image_of_injective _ inj, card_univ]
  simp [Cell]

theorem separated {x y : Site L} (hx : x ∈ packing L l) (hy : y ∈ packing L l)
    (ne : x ≠ y) (u v : Cell l) : x + inside u ≠ y + inside v := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  obtain ⟨j,_,rfl⟩ := mem_image.mp hy
  intro h
  exact ne (congrArg (base l) (disjoint h))

theorem fraction {ι : Type*} {f : Filter ι} (n k : ι → ℕ)
    (pn : ∀ i, 0 < n i) (pk : ∀ i, 0 < k i)
    (small : Tendsto (fun i => (k i:ℝ) / n i) f (𝓝 0)) :
    Tendsto (fun i => ((n i/k i : ℕ):ℝ) * k i / n i) f (𝓝 1) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le
    (show Tendsto (fun i => 1 - (k i:ℝ) / n i) f (𝓝 1) by
      simpa using (tendsto_const_nhds (x := (1:ℝ))).sub small) tendsto_const_nhds
  · intro i
    have d : 0 < (n i:ℝ) := by exact_mod_cast pn i
    have a : (n i:ℝ) ≤ ((n i/k i : ℕ):ℝ)*k i + k i := by
      exact_mod_cast (show n i ≤ n i/k i*k i + k i by
        have j := Nat.mod_add_div (n i) (k i)
        rw [mul_comm (k i)] at j
        have u := Nat.mod_lt (n i) (pk i)
        omega)
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ d, one_mul]
    exact a
  intro i
  have d : 0 < (n i:ℝ) := by exact_mod_cast pn i
  rw [div_le_iff₀ d, one_mul]
  exact_mod_cast Nat.div_mul_le_self (n i) (k i)

theorem volume {ι : Type*} {f : Filter ι} (n k : ι → ℕ) [∀ i, NeZero (n i)]
    (pk : ∀ i, 0 < k i) (w : ι → ℝ)
    (small : Tendsto (fun i => (k i:ℝ) / n i) f (𝓝 0))
    (side : Tendsto (fun i => w i / k i) f (𝓝 1)) :
    Tendsto (fun i => ((packing (n i) (k i)).card:ℝ) / Fintype.card (Site (n i)) *
      (w i)^3) f (𝓝 1) := by
  have t := ((fraction n k (fun i => NeZero.pos _) pk small).mul side).pow 3
  rw [one_mul, one_pow] at t
  refine t.congr' (Filter.Eventually.of_forall fun i => ?_)
  dsimp only
  rw [count (L := n i) (pk i)]
  have e : Fintype.card (Site (n i)) = n i ^ 3 := by simp [Site,ZMod.card]
  rw [e, Nat.cast_pow, Nat.cast_pow]
  have p := pk i
  have q : 0 < n i := NeZero.pos _
  field_simp

end YMMassGap.PackingCubes
