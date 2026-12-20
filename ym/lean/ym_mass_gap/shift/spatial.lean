module

public import ym_mass_gap.shift.reconstruction
public import ym_mass_gap.shift.hodge
public import Mathlib.Tactic.FieldSimp

/-!
# The spatial and incoming curvature calculations

The branch tests below concern a full square matrix in space and a
single cube equation in space-time. No gap bound is an input.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open scoped InnerProductSpace

namespace YMMassGap.Shift.Reconstruct

variable {G : Type*} [Group G]

/-- On the cube use three initial links u,v,w and three terminal
links a,b,c. The other six run between the first and second steps. -/
theorem braid (u v w a b c x y r s p q : G) :
    let ij := face x y b a
    let ik := face r s c a
    let jk := face p q c b
    let ijk := face u v p r
    let ikj := face u w q x
    let jki := face v w s y
    act c⁻¹ ijk * ik * act a⁻¹ jki = jk * act b⁻¹ ikj * ij := by
  dsimp only [act, face]
  group

/-- Two possible spatial branches at the same temporal face dictate
the same left change on the previous spatial link. -/
theorem previous {x y x' y' : G} (h : y⁻¹ * x = y'⁻¹ * x') :
    y' = (x' * x⁻¹) * y := by
  have q := congrArg (fun z => y' * z * x⁻¹ * y) h
  group at q ⊢
  exact q

/-- The two tests correspond to a flat background and to a gauge
change at the start of the first link of a mixed square. -/
theorem probe {a b : G} (flat : a*b = 1)
    (turn : ∀ k : G, a*k*b*k⁻¹ = 1) : a ∈ Subgroup.center G := by
  apply Subgroup.mem_center_iff.mpr
  intro k
  have e := congrArg (fun z => z * k * a) (turn k)
  have he : b = a⁻¹ := by
    simpa using congrArg (fun z => a⁻¹ * z) flat
  rw [he] at e
  group at e
  exact e.symm

end YMMassGap.Shift.Reconstruct

namespace YMMassGap.Shift.Spatial

section Compact

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- At the constant Fourier character the three-dimensional block
embeds into the four-dimensional block with a zero first component. -/
theorem origin (X Y Z : V →+ V)
    (xy : ∀ v, X (Y v) = Y (X v) + Z v)
    (yz : ∀ v, Y (Z v) = Z (Y v) + X v)
    (zx : ∀ v, Z (X v) = X (Z v) + Y v)
    (hx : ∀ u v, ⟪u, X v⟫_ℝ = -⟪X u, v⟫_ℝ)
    (hy : ∀ u v, ⟪u, Y v⟫_ℝ = -⟪Y u, v⟫_ℝ)
    (hz : ∀ u v, ⟪u, Z v⟫_ℝ = -⟪Z u, v⟫_ℝ)
    (cent : ∀ u, X u = 0 → Y u = 0 → Z u = 0 → u = 0)
    (a b c : V) (ab : X b = Y a) (bc : Y c = Z b) (ca : Z a = X c) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have h : X a + Y b + Z c = 0 := by
    have d := xy c
    have e := yz a
    have f := zx b
    rw [bc, ← ca] at d
    rw [ca, ← ab] at e
    rw [ab] at f
    calc
      _ = (Y (X c) - Z (X b)) + (Z (Y a) - X (Z b)) + (X (Z b) - Y (Z a)) := by
        rw [e, f, d]
        abel
      _ = 0 := by rw [ca, ab]; abel
  have hi := Curl.principal X Y Z xy yz zx hx hy hz cent
  have hh : Curl.spin X Y Z (0, a, b, c) = Curl.spin X Y Z (0, 0, 0, 0) := by
    have ha : -X a - Y b - Z c = 0 := by
      rw [show -X a - Y b - Z c = -(X a + Y b + Z c) by abel, h, neg_zero]
    simp [Curl.spin, ha, ab, bc, ca]
  simpa using hi hh

theorem transverse (X Y Z : V →+ V) (zx : ∀ v, Z (X v) = X (Z v) + Y v)
    (hx : ∀ u v, ⟪u, X v⟫_ℝ = -⟪X u, v⟫_ℝ)
    (cent : ∀ u, X u = 0 → Y u = 0 → Z u = 0 → u = 0)
    (w : V) (hw : Z w = 0) (e : ⟪w, X (X w)⟫_ℝ = 0) : w = 0 := by
  have h : X w = 0 := by
    rw [hx, real_inner_self_eq_norm_sq, neg_eq_zero, sq_eq_zero_iff, norm_eq_zero] at e
    exact e
  exact cent w h (by simpa [hw, h] using (zx w).symm) hw

end Compact

section Modes

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]

def coeff (X Z : V →ₗ[K] V) (r i j : K) (u : V) :=
   (2*j)⁻¹ • (X (X u + r • Z u) + r • Z (X u + r • Z u)) -
   (r/(2*i)) • Z (Z u)

/-- The coefficient of order three after eliminating the first block,
tested on the left and right kernels of the order-two term. -/
theorem ordinary (X Y Z : V →ₗ[K] V) (π : V →ₗ[K] K) (v : V)
    (xy : ∀ w, X (Y w) = Y (X w) + Z w)
    (yz : ∀ w, Y (Z w) = Z (Y w) + X w)
    (zx : ∀ w, Z (X w) = X (Z w) + Y w)
    (pv : ∀ w, π (Z w) = 0) (zv : Z v = 0)
    (i j k : K) (hi : i ≠ 0) (hj : j ≠ 0) (hk : k ≠ 0) (ha : i-1 ≠ 0) :
    let a := i-1
    let U := coeff X Z ((j-1)/a) i j
    let T := coeff Y Z ((k-1)/a) i k
    a⁻¹ * π (U (Y v) - Y (U v) + (X (T v) - T (X v)) -
         a⁻¹ • (X (Z (Y v)) - Y (Z (X v)))) =
        ((j⁻¹+k⁻¹)/a^2) * π (X (X v)) := by
  have xz : Z (X v) = Y v := by rw [zx, zv, map_zero, zero_add]
  have zy : Z (Y v) = -X v := by
    have e := yz v
    rw [zv, map_zero] at e
    exact eq_neg_of_add_eq_zero_left e.symm
  have xv : π (X (Z (Y v))) = -π (X (X v)) := by rw [zy, map_neg, map_neg]
  have yv : π (Y (Y v)) = π (X (X v)) := by
    have h := pv (X (Y v))
    rw [zx, map_add, xv] at h
    exact (neg_add_eq_zero.mp h).symm
  have xxy : π (X (X (Y v))) = π (Y (X (X v))) := by
    rw [xy v, zv, add_zero, xy, map_add, pv, add_zero]
  have xyy : π (X (Y (Y v))) = π (Y (Y (X v))) := by
    rw [xy, xy v, zv, add_zero, map_add, pv, add_zero]
  have xx : π (X v) = 0 := by
    have e := pv (Y v)
    rwa [zy, map_neg, neg_eq_zero] at e
  have yy : π (Y v) = 0 := by rw [← xz, pv]
  dsimp only [coeff]
  simp only [map_sub, map_smul, map_add, map_zero, pv, zv, xz, zy, map_neg, smul_eq_mul,
    xxy, xyy, yv, xx, yy]
  field_simp
  ring

end Modes

namespace Parity

abbrev Three := ℝ × ℝ × ℝ
abbrev Six := Three × Three

def cross (x y : Three) : Three :=
  (x.2.1*y.2.2 - x.2.2*y.2.1, x.2.2*y.1-x.1*y.2.2, x.1*y.2.1-x.2.1*y.1)

def p (x : Three) : Three := (-x.1,-x.2.1,x.2.2)

def M (a b : Three) (v : Six) : Six :=
  (cross (p a) v.1 - cross (p b) v.2, cross (p b) v.1 - cross (p a) v.2)

def W (x y : ℝ) : Six := ((x,x,0),(0,0,y))
def collect (v : Six) := (v.1.1 + v.1.2.1, v.2.2.2)
def J (v : Six) : Six :=
  ((4:ℝ)⁻¹ • cross (1,1,0) v.1, (2:ℝ)⁻¹ • cross (0,0,1) v.2)

def A := M (1,0,0) (0,0,1)
def B := M 0 (1,0,0)

theorem signs (x y : ℝ) :
    collect (A (W x y)) = 0 ∧ collect (B (W x y)) = (-y,-x) ∧
    collect (A (J (A (W x y)))) = (-y/2,-x/2) ∧
    collect (M (1,0,1) 0 (W x y)) = 0 := by
  simp [collect, M, J, A, B, cross, p, W, Prod.ext_iff]
  constructor <;> ring

end Parity
end YMMassGap.Shift.Spatial
