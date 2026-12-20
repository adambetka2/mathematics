module
public import wave3.elliptic_surfaces.disk
@[expose] public section
noncomputable section
namespace Wave3.Elliptic
open scoped RealInnerProductSpace
set_option maxHeartbeats 3000000

def minor3 (x y n : V) (i j k : Fin 4) :=
  x i * (y j*n k - y k*n j) - x j * (y i*n k - y k*n i) + x k * (y i*n j - y j*n i)

/-- The last vector in the oriented orthonormal completion of a triple. -/
def cross4 (x y n : V) : V :=
  WithLp.toLp 2 ![-minor3 x y n 1 2 3,minor3 x y n 0 2 3,
    -minor3 x y n 0 1 3,minor3 x y n 0 1 2]

def fourth (X Y N : Plane → V) (z : Plane) := cross4 (X z) (Y z) (N z)

lemma minor3_rotate (x y n : V) (θ : ℝ) (i j k : Fin 4) :
    minor3 (Real.cos θ • x + Real.sin θ • y)
      ((-Real.sin θ) • x + Real.cos θ • y) n i j k = minor3 x y n i j k := by
  calc
    _ = (Real.sin θ ^ 2 + Real.cos θ ^ 2) * minor3 x y n i j k := by
      simp [minor3,-Real.sin_sq_add_cos_sq]
      ring
    _ = _ := by rw [Real.sin_sq_add_cos_sq,one_mul]

lemma cross4_rotate (x y n : V) (θ : ℝ) :
    cross4 (Real.cos θ • x + Real.sin θ • y)
      ((-Real.sin θ) • x + Real.cos θ • y) n = cross4 x y n := by
  simp only [cross4,minor3_rotate]

lemma cross4_perp (x y n : V) :
    ⟪cross4 x y n,x⟫ = 0 ∧ ⟪cross4 x y n,y⟫ = 0 ∧ ⟪cross4 x y n,n⟫ = 0 := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct,cross4,minor3,Fin.sum_univ_succ]
  refine ⟨?_,?_,?_⟩ <;> ring

/-- The sum of squares of the four maximal minors equals the Gram determinant. -/
lemma cross4_gram (x y n : V) :
    ⟪cross4 x y n,cross4 x y n⟫ =
    ⟪x,x⟫ * ⟪y,y⟫ * ⟪n,n⟫ + 2 * ⟪x,y⟫ * ⟪n,x⟫ * ⟪n,y⟫ -
      ⟪x,x⟫ * ⟪n,y⟫^2 - ⟪y,y⟫ * ⟪n,x⟫^2 - ⟪n,n⟫ * ⟪x,y⟫^2 := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct,cross4,minor3,Fin.sum_univ_succ]
  ring

variable {X Y N : Plane → V} {z : Plane}
lemma fourth_diff (hx : DifferentiableAt ℝ X z) (hy : DifferentiableAt ℝ Y z)
    (hn : DifferentiableAt ℝ N z) : DifferentiableAt ℝ (fourth X Y N) z := by
  have x := differentiableAt_euclidean.mp hx
  have y := differentiableAt_euclidean.mp hy
  have n := differentiableAt_euclidean.mp hn
  have h (i j k : Fin 4) :
      DifferentiableAt ℝ (fun w => minor3 (X w) (Y w) (N w) i j k) z := by
    unfold minor3
    fun_prop
  rw [differentiableAt_euclidean]
  intro i
  fin_cases i
  · exact (h 1 2 3).neg
  · exact h 0 2 3
  · exact (h 0 1 3).neg
  · exact h 0 1 2

lemma fourth_ortho (xx : ⟪X z,X z⟫ = 1) (xy : ⟪X z,Y z⟫ = 0) (yy : ⟪Y z,Y z⟫ = 1)
    (nx : ⟪N z,X z⟫ = 0) (ny : ⟪N z,Y z⟫ = 0) (nn : ⟪N z,N z⟫ = 1) :
    Ortho ⟨X,Y,N,fourth X Y N⟩ z := by
  obtain ⟨mx,my,mn⟩ := cross4_perp (X z) (Y z) (N z)
  refine ⟨xy,yy,nx,ny,nn,mx,my,mn,?_⟩
  change ⟪cross4 (X z) (Y z) (N z),cross4 (X z) (Y z) (N z)⟫ = 1
  rw [cross4_gram,xx,xy,yy,nx,ny,nn]
  norm_num
end Wave3.Elliptic
