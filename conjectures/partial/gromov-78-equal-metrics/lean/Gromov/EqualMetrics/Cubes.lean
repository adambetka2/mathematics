module

public import Gromov.EqualMetrics.FoldMove

@[expose] public section
noncomputable section
set_option autoImplicit false

open Filter Topology

namespace Gromov.EqualMetrics.Folding

variable {n q k : ℕ}
open Set AffineMap
variable {T : Type} [Fintype T] [DecidableEq T]


abbrev A (T : Type) := EuclideanSpace ℝ T
abbrev Node (T : Type) := T → ℤ

def point (a : Node T) : A T := WithLp.toLp 2 fun i => (a i : ℝ)

omit [Fintype T] [DecidableEq T] in
@[simp] lemma point_coord (a : Node T) (i : T) : (point a) i = (a i : ℝ) := rfl

structure Cube (T : Type) where
  low : Node T
  axes : Finset T

def Cube.high (C : Cube T) : Node T := fun i => C.low i + if i ∈ C.axes then 1 else 0

def Cube.carrier (C : Cube T) : Set (A T) :=
  {x | ∀ i, (C.low i : ℝ) ≤ x i ∧ x i ≤ (C.high i : ℝ)}

def starBox (a : Node T) : Set (A T) := {x | ∀ i, |x i - (a i : ℝ)| < 1}

variable {a c : Node T} {C : Cube T} {x y : A T}

omit [Fintype T] in
lemma Cube.size (C : Cube T) (i : T) : (C.high i : ℝ) ≤ (C.low i : ℝ) + 1 := by
  by_cases hi : i ∈ C.axes <;> simp [Cube.high,hi]

omit [Fintype T] in
lemma Cube.fixed (hx : x ∈ C.carrier) {i : T} (hi : i ∉ C.axes) :
    x i = (C.low i : ℝ) :=
  le_antisymm (by simpa [Cube.high,hi] using (hx i).2) (hx i).1

omit [Fintype T] in
lemma Cube.compact (C : Cube T) : IsCompact C.carrier := by
  let S := univ.pi (fun i => Icc (C.low i : ℝ) (C.high i : ℝ))
  have hs : IsCompact S := isCompact_univ_pi fun _ => isCompact_Icc
  have he : C.carrier = WithLp.toLp 2 '' S := by
    ext x
    constructor
    · exact fun h => ⟨x.ofLp,fun i _ => h i,rfl⟩
    · rintro ⟨y,hy,rfl⟩ i
      exact hy i (mem_univ _)
  rw [he]
  exact hs.image (PiLp.continuous_toLp _ _)

omit [Fintype T] in
lemma Cube.convex (C : Cube T) : Convex ℝ C.carrier := by
  intro x hx y hy a b ha hb he i
  simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  constructor
  · simpa [← add_mul,he] using add_le_add (mul_le_mul_of_nonneg_left (hx i).1 ha)
      (mul_le_mul_of_nonneg_left (hy i).1 hb)
  · simpa [← add_mul,he] using add_le_add (mul_le_mul_of_nonneg_left (hx i).2 ha)
      (mul_le_mul_of_nonneg_left (hy i).2 hb)

lemma Cube.vertices (C : Cube T) : {a | point a ∈ C.carrier}.Finite := by
  refine (Set.Finite.pi' (fun i => finite_Icc (C.low i) (C.high i))).subset ?_
  intro a ha i
  change point a ∈ C.carrier at ha
  exact ⟨by exact_mod_cast (show (C.low i : ℝ) ≤ (a i : ℝ) from (ha i).1),
    by exact_mod_cast (show (a i : ℝ) ≤ (C.high i : ℝ) from (ha i).2)⟩

omit [Fintype T] [DecidableEq T] in
lemma star_self (a : Node T) : point a ∈ starBox a := by
  intro i
  simp

omit [Fintype T] [DecidableEq T] in
lemma star_only (h : point c ∈ starBox a) : c = a := by
  funext i
  have he : |c i - a i| < 1 := by exact_mod_cast (show |(c i : ℝ) - (a i : ℝ)| < 1 from h i)
  obtain ⟨_,_⟩ := abs_lt.mp he
  omega

omit [Fintype T] in
lemma Cube.vertex (hx : x ∈ C.carrier) (hs : x ∈ starBox a) : point a ∈ C.carrier := by
  intro i
  obtain ⟨l,u⟩ := abs_lt.mp (hs i)
  have hlo : C.low i < a i + 1 := by
    exact_mod_cast (show (C.low i : ℝ) < (a i : ℝ) + 1 by linarith [(hx i).1])
  have hup : a i < C.high i + 1 := by
    exact_mod_cast (show (a i : ℝ) < (C.high i : ℝ) + 1 by linarith [(hx i).2])
  simp only [point_coord,Int.cast_le]
  omega

omit [Fintype T] in
lemma Cube.delta (hx : x ∈ C.carrier) (hy : y ∈ C.carrier) (i : T) :
    |x i - y i| ≤ 1 := by
  have h := C.size i
  exact abs_le.mpr ⟨by linarith [(hx i).1,(hy i).2],by linarith [(hy i).1,(hx i).2]⟩

def diameter (T : Type) [Fintype T] : ℝ := Fintype.card T + 1

lemma diameter_one (T : Type) [Fintype T] : 1 ≤ diameter T := le_add_of_nonneg_left (by positivity)

lemma diameter_pos (T : Type) [Fintype T] : 0 < diameter T := zero_lt_one.trans_le (diameter_one T)

omit [DecidableEq T] in
lemma dist_bound (h : ∀ i, |x i - y i| ≤ 1) : dist x y ≤ diameter T := by
  have hd : dist x y ^ 2 ≤ ∑ _ : T, (1:ℝ) := by
    rw [EuclideanSpace.dist_sq_eq]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Real.dist_eq]
    exact pow_le_one₀ (abs_nonneg _) (h i)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at hd
  unfold diameter
  nlinarith [show 0 ≤ (Fintype.card T : ℝ) by positivity]

lemma Cube.bound (hx : x ∈ C.carrier) (hy : y ∈ C.carrier) :
    dist x y ≤ diameter T := dist_bound (Cube.delta hx hy)


omit [Fintype T] in
lemma Cube.corner (ha : point a ∈ C.carrier) (i : T) : a i = C.low i ∨ a i = C.high i := by
  have h := ha i
  have hh : C.high i ≤ C.low i + 1 := by exact_mod_cast C.size i
  simp only [point_coord,Int.cast_le] at h
  omega

lemma Cube.expand_coord (ha : point a ∈ C.carrier) (hx : x ∈ C.carrier)
    {t : ℝ} (ht : 0 ≤ t) (i : T) (hi : t * |x i - (a i : ℝ)| ≤ 1) :
    (C.low i : ℝ) ≤ lineMap (point a) x t i ∧ lineMap (point a) x t i ≤ (C.high i : ℝ) := by
  have he : lineMap (point a) x t i = t * (x i - (a i : ℝ)) + (a i : ℝ) := by
    simp [lineMap_apply]
  rw [he]
  by_cases hu : i ∈ C.axes
  · have hh : (C.high i : ℝ) = (C.low i : ℝ) + 1 := by simp [Cube.high,hu]
    rcases Cube.corner ha i with h|h
    · have h' : 0 ≤ x i - (a i : ℝ) := by rw [h]; exact sub_nonneg.mpr (hx i).1
      rw [abs_of_nonneg h'] at hi
      have hh' := mul_nonneg ht h'
      rw [h] at hi hh' ⊢
      constructor <;> linarith
    · have h' : x i - (a i : ℝ) ≤ 0 := by rw [h]; exact sub_nonpos.mpr (hx i).2
      rw [abs_of_nonpos h',mul_neg] at hi
      have hh' := mul_nonpos_of_nonneg_of_nonpos ht h'
      rw [h] at hi hh' ⊢
      constructor <;> linarith
  · have hh : x i = (a i : ℝ) := (Cube.fixed hx hu).trans (Cube.fixed ha hu).symm
    rw [hh,sub_self,mul_zero,zero_add]
    exact ha i

lemma Cube.exit (ha : point a ∈ C.carrier) : Exit C.carrier (point a) (starBox a) := by
  intro x hx hne
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ (a i : ℝ) := by
    by_contra! h
    exact hne (by ext j; exact h j)
  let d (j : T) := |x j - (a j : ℝ)|
  obtain ⟨j,_,hj⟩ := Finset.univ.exists_max_image d ⟨i,Finset.mem_univ _⟩
  have hd : 0 < d j := lt_of_lt_of_le (abs_pos.mpr (sub_ne_zero.mpr hi)) (hj _ (Finset.mem_univ i))
  refine ⟨(d j)⁻¹,(one_le_inv₀ hd).mpr (Cube.delta hx ha j),?_,?_⟩
  · intro l
    exact Cube.expand_coord ha hx (inv_pos.mpr hd).le l
      ((mul_le_mul_of_nonneg_left (hj l (Finset.mem_univ _)) (inv_pos.mpr hd).le).trans_eq
        (inv_mul_cancel₀ hd.ne'))
  · intro hs
    have hu := hs j
    simp only [lineMap_apply,vsub_eq_sub,vadd_eq_add,PiLp.add_apply,PiLp.smul_apply,
      PiLp.sub_apply,point_coord,smul_eq_mul,add_sub_cancel_right,abs_mul,abs_of_pos (inv_pos.mpr hd)] at hu
    exact (inv_mul_cancel₀ hd.ne').not_lt hu
end Gromov.EqualMetrics.Folding
end
