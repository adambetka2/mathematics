module

public import Gromov.EqualMetrics.Tiles
public import Mathlib.Analysis.InnerProductSpace.Convex

@[expose] public section
noncomputable section
set_option autoImplicit false

open Filter Topology

namespace Gromov.EqualMetrics.Folding

variable {n q k : ℕ}

open Set AffineMap
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {f : E → F} {K : Set E}
    {a x y z : E} {b : F} {t r : ℝ}

lemma radial_sq (a y z : E) (t r : ℝ) :
    dist (lineMap a y t) (lineMap a z r) ^ 2 =
      (t^2-t*r) * dist a y ^ 2 + (r^2-t*r) * dist a z ^ 2 + t*r * dist y z ^ 2 := by
  have he : lineMap a y t - lineMap a z r = t • (y-a) - r • (z-a) := by
    simp only [lineMap_apply,vsub_eq_sub,vadd_eq_add,add_sub_add_right_eq_sub]
  rw [dist_eq_norm,he,norm_sub_sq_real,real_inner_smul_left,real_inner_smul_right,
    norm_smul,norm_smul,mul_pow,mul_pow,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs,
    dist_comm a y,dist_comm a z,dist_eq_norm,dist_eq_norm,dist_eq_norm,
    show y-z = y-a-(z-a) by abel,norm_sub_sq_real (y-a) (z-a)]
  ring

lemma radial_dist {v w : F} (hy : dist b v = dist a y) (hz : dist b w = dist a z)
    (h : dist v w = dist y z) (t r : ℝ) :
    dist (lineMap b v t) (lineMap b w r) = dist (lineMap a y t) (lineMap a z r) := by
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [radial_sq,radial_sq,hy,hz,h]

lemma radial_in (ht : t ∈ Icc (0:ℝ) 1) (hx : x = lineMap a y t) :
    dist a x = t * dist a y ∧ dist x y = (1-t) * dist a y := by
  rw [hx,dist_left_lineMap,dist_lineMap_right,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg ht.1,abs_of_nonneg (sub_nonneg.mpr ht.2)]
  exact ⟨rfl,rfl⟩

lemma tight {v w : F} (_ht : t ∈ Icc (0:ℝ) 1) (hv : dist b v ≤ t * dist b w)
    (hw : dist v w ≤ (1-t) * dist b w) : v = lineMap b w t := by
  have hh := dist_triangle b v w
  exact eq_lineMap_of_dist_eq_mul_of_dist_eq_mul (by linarith) (by linarith)

structure Ray (f : E → F) (a : E) (b : F) (x y : E) (t : ℝ) : Prop where
  unit : t ∈ Icc 0 1
  point : x = lineMap a y t
  equal : dist b (f y) = dist a y
  short : ∀ r ∈ Icc (0:ℝ) 1, dist (f (lineMap a y r)) (f y) ≤ dist (lineMap a y r) y

omit [InnerProductSpace ℝ F] in
lemma Ray.from_cell (h : Tiled f K) (hk : Convex ℝ K) (ha : a ∈ K) (hy : y ∈ K)
    (he : dist b (f y) = dist a y) (ht : t ∈ Icc (0:ℝ) 1) :
    Ray f a b (lineMap a y t) y t :=
  ⟨ht,rfl,he,fun _ hr => h.short hk (hk.lineMap_mem ha hy hr) hy⟩

lemma Ray.eq_old (h : Ray f a b x y t) (hx : dist b (f x) ≤ dist a x) :
    f x = lineMap b (f y) t := by
  obtain ⟨h₁,h₂⟩ := radial_in h.unit h.point
  refine tight h.unit (by rw [h.equal,← h₁]; exact hx) ?_
  rw [h.equal,← h₂,h.point]
  exact h.short t h.unit


lemma Ray.ordered (h : Ray f a b x y t) (h' : Ray f a b x z r)
    (hx : x ≠ a) (hr : r ≤ t) : lineMap b (f y) t = lineMap b (f z) r := by
  have ht : 0 < t := h.unit.1.lt_of_ne (by rintro he; exact hx (by simpa [← he] using h.point))
  have hl : r/t ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg h'.unit.1 ht.le,(div_le_one ht).mpr hr⟩
  have he : y = lineMap a z (r/t) := by
    have hu := congrArg (fun w => lineMap a w t⁻¹) (h.point.symm.trans h'.point)
    simpa [lineMap_lineMap_right,ht.ne',div_eq_inv_mul] using hu
  have hy : Ray f a b y z (r/t) := ⟨hl,he,h'.equal,h'.short⟩
  rw [hy.eq_old h.equal.le,lineMap_lineMap_right,mul_div_cancel₀ _ ht.ne']

lemma Ray.unique (h : Ray f a b x y t) (h' : Ray f a b x z r) (hx : x ≠ a) :
    lineMap b (f y) t = lineMap b (f z) r := by
  rcases le_total r t with he | he
  · exact h.ordered h' hx he
  · exact (h'.ordered h hx he).symm

lemma Ray.at_base (h : Ray f a b a y t) : lineMap b (f y) t = b := by
  have he := (radial_in h.unit h.point).1
  apply dist_eq_zero.mp
  rw [dist_lineMap_left,Real.norm_eq_abs,abs_of_nonneg h.unit.1,h.equal,← he,dist_self]
end Gromov.EqualMetrics.Folding
end
