module

public import MassGap.Vacuum.Frame

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace YMMassGap.Vacuum.Magnetic.Core
variable {ι A : Type} [Fintype ι] [CommRing A] [Algebra ℝ A] (C : Core ι A)

def Compatible (w : ι → ℝ) : Prop :=
  ∀ i j, w i ≠ w j → ∀ u, C.X i (C.X j u) = C.X j (C.X i u)

def part (j : ι) (u : A) :=
  -(C.X j (C.X j u) + (C.score j * C.X j u + C.score j * C.X j u))

def kinetic (j : ι) := -(C.X j (C.score j) + C.score j * C.score j)

theorem part_green (j : ι) (u v : A) :
    C.avg (C.part j u * v) = C.avg (C.X j u * C.X j v) := by
  have p := C.parts j (C.X j u * v)
  rw [C.product,map_add,← mul_assoc] at p
  unfold part score
  rw [neg_mul,add_mul,add_mul,map_neg,map_add,map_add]
  linarith only [p]

theorem kinetic_sum : ∑ j, C.kinetic j = C.E₀ • (1:A) - C.V := by
  unfold kinetic score
  rw [Finset.sum_neg_distrib, Finset.sum_add_distrib]
  change -(lap C.X C.ℓ + grad C.X C.ℓ C.ℓ) = _
  rw [C.ground, neg_sub]

theorem part_score (i j : ι) (h : ∀ u, C.X i (C.X j u) = C.X j (C.X i u)) :
    C.part j (C.score i) = C.X i (C.kinetic j) := by
  unfold part kinetic score
  rw [map_neg,map_add,h,C.product,h]
  ring

def current (w : ι → ℝ) (i : ι) :=
  ∑ j, (w i - w j) • C.part j (C.score i)

def energyPart (w : ι → ℝ) := ∑ j, w j • C.kinetic j

theorem current_eq {w : ι → ℝ} (hw : C.Compatible w) (i : ι) :
    C.current w i = w i • C.force i - C.X i (C.energyPart w) := by
  have h : C.current w i = ∑ j, (w i - w j) • C.X i (C.kinetic j) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : w i = w j
    · simp [h]
    · rw [C.part_score i j (hw i j h)]
  have z : C.X i 1 = 0 := by
    have hh := C.product i 1 1
    simp at hh
    exact hh
  rw [h]
  simp only [sub_smul,Finset.sum_sub_distrib,← Finset.smul_sum,← map_sum,
    C.kinetic_sum, map_sub, map_smul,z,smul_zero,zero_sub,energyPart,force]
  simp only [map_sum,map_smul]

theorem current_pair (w : ι → ℝ) (v : ι → A) :
    ∑ i, C.avg (C.current w i * v i) =
      ∑ i, ∑ j, (w i - w j) * C.avg (C.X j (C.score i) * C.X j (v i)) := by
  simp only [current,Finset.sum_mul,smul_mul_assoc,map_sum,map_smul,smul_eq_mul,C.part_green]

theorem current_orthogonal {w : ι → ℝ} (hw : C.Compatible w) (u : A) :
    ∑ i, C.avg (C.current w i * C.X i u) = 0 := by
  rw [C.current_pair w (fun i => C.X i u)]
  let F := fun i j => (w i - w j) * C.avg (C.X j (C.score i) * C.X j (C.X i u))
  have h : ∑ i, ∑ j, F i j = -(∑ i, ∑ j, F i j) := by
    conv_rhs => rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases eq : w i = w j
    · simp [F,eq]
    · unfold F score
      rw [hw i j eq C.ℓ,hw i j eq u]
      ring
  change ∑ i, ∑ j, F i j = 0
  linarith only [h]

def hessSq (i j : ι) := C.avg (C.X j (C.score i) * C.X j (C.score i))

def variation (w : ι → ℝ) := ∑ i, ∑ j, (w i - w j)^2 * C.hessSq i j

theorem variation_eq {w : ι → ℝ} (hw : C.Compatible w) :
    C.variation w = 2 * ∑ i, C.avg (C.current w i * (w i • C.score i)) := by
  rw [C.current_pair w (fun i => w i • C.score i)]
  simp only [map_smul,mul_smul_comm,smul_eq_mul]
  let F := fun i j => (w i - w j) * (w i * C.hessSq i j)
  change C.variation w = 2 * ∑ i, ∑ j, F i j
  rw [two_mul]
  conv_rhs => rhs; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases eq : w i = w j
  · simp [F,eq]
  · unfold F hessSq score
    rw [hw i j eq C.ℓ]
    ring

def mismatch (w : ι → ℝ) (s : ι → A) (u : A) :=
  ∑ i, C.avg ((w i • s i - C.X i u) * (w i • s i - C.X i u))

theorem pythagoras {w : ι → ℝ} (hw : C.Compatible w) (v : A) :
    C.mismatch w C.force v = ∑ i, C.avg (C.current w i * C.current w i) +
      C.avg (grad C.X (C.energyPart w - v) (C.energyPart w - v)) := by
  let z := C.energyPart w - v
  have h := C.current_orthogonal hw z
  have decomp (i : ι) : w i • C.force i - C.X i v = C.current w i + C.X i z := by
    rw [C.current_eq hw,show z = C.energyPart w - v from rfl,map_sub]
    abel
  unfold mismatch grad
  have hh : (∑ i, C.avg (C.current w i * C.X i z)) + ∑ i, C.avg (C.current w i * C.X i z) = 0 := by rw [h,add_zero]
  rw [map_sum,← Finset.sum_add_distrib]
  conv_rhs => rw [← add_zero (∑ i, _), ← hh, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [decomp,add_mul,mul_add,mul_add,mul_comm (C.X i z) (C.current w i)]
  simp only [map_add,z]
  ring

theorem variation_le {w : ι → ℝ} (hw : C.Compatible w) (u v : A)
    (a : ℝ) :
    a * C.variation w ≤ a^2 * C.mismatch w C.score u + C.mismatch w C.force v := by
  have norm : (∑ i, C.avg (C.current w i * C.current w i)) ≤ C.mismatch w C.force v := by
    rw [C.pythagoras hw, grad, map_sum]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => C.pos _)
  have orth := C.current_orthogonal hw u
  rw [C.variation_eq hw]
  refine le_trans ?_ (add_le_add_right norm _)
  rw [← sub_zero (∑ i, C.avg (C.current w i * (w i • C.score i))),← orth,
    ← Finset.sum_sub_distrib,mismatch,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  let x := w i • C.score i - C.X i u
  let y := C.current w i
  have pos := C.pos (a • x - y)
  rw [sub_mul,mul_sub,mul_sub,smul_mul_assoc,mul_smul_comm,smul_smul,smul_mul_assoc,
    mul_smul_comm,mul_comm y x,map_sub,map_sub,map_sub,map_smul,map_smul] at pos
  simp only [smul_eq_mul] at pos
  rw [← map_sub,← mul_sub,mul_comm (C.current w i) (w i • C.score i - C.X i u)]
  change a * (2 * C.avg (x*y)) ≤ a^2 * C.avg (x*x) + C.avg (y*y)
  linarith only [pos]

theorem tails {R : Type} [Fintype R] (w : R → ι → ℝ)
    (hw : ∀ r, C.Compatible (w r)) (u v : R → A)
    (mask : ι → ι → ℝ)
    (sep : ∀ i j, 2 * mask i j ≤ ∑ r, (w r i - w r j)^2)
    {a : ℝ} (ha : 0 ≤ a) :
    2 * a * (∑ i, ∑ j, mask i j * C.hessSq i j) ≤
      a^2 * (∑ r, C.mismatch (w r) C.score (u r)) +
        ∑ r, C.mismatch (w r) C.force (v r) := by
  have lower : 2 * (∑ i, ∑ j, mask i j * C.hessSq i j) ≤ ∑ r, C.variation (w r) := by
    unfold variation
    rw [Finset.sum_comm (γ := R), Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.sum_comm,Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← Finset.sum_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (sep i j) (C.pos _)
  have upper := Finset.sum_le_sum (s:=Finset.univ) fun r _ =>
    C.variation_le (hw r) (u r) (v r) a
  rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum] at upper
  rw [mul_comm 2 a,mul_assoc]
  exact (mul_le_mul_of_nonneg_left lower ha).trans upper

theorem compatible_links {L : Type} [Fintype L] (B : Core (Axis L) A) (f : B.Frame)
    (w : L → ℝ) : B.Compatible (fun i => w i.1) :=
  fun i j h u => sub_eq_zero.mp (f.separate u i j (fun e => h (congrArg w e)))

end YMMassGap.Vacuum.Magnetic.Core
