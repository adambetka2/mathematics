module

public import gromov.curved.orbit.shift

@[expose] public section

/-! The nine coordinates of a functional satisfying the three initial row relations. The three scalar operations homogenize all observations to degree five. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Orbit


inductive Slot where
  | k0 | k1 | k2 | k3 | k4 | k5 | k6 | k7 | k8
  deriving DecidableEq, Fintype

def Slot.val : Slot → ℕ
  | .k0 => 0
  | .k1 => 1
  | .k2 => 2
  | .k3 => 3
  | .k4 => 4
  | .k5 => 5
  | .k6 => 6
  | .k7 => 7
  | .k8 => 8

inductive Op where
  | a | b | c | x | y | z

abbrev Nine (R : Type) := Slot → R
variable {R : Type} [CommRing R]

def next (x y z : R) (v : Nine R) : Op → Nine R
  | .a, .k0 => -(x * v .k1) + x * v .k5 + y * v .k2 + y * v .k3 + z * v .k4
  | .a, .k1 => x * v .k1 + y * v .k4 + y * v .k4
  | .a, .k2 => y * v .k5 + y * v .k5 + z * v .k2
  | .a, .k3 => -(x * v .k3) - x * v .k4 + x * v .k8 - y * v .k0 + y * v .k5 - z * v .k3 + z * v .k7
  | .a, .k4 => -(y * v .k1) + y * v .k7 - z * v .k4
  | .a, .k5 => -(x * v .k5) - y * v .k2 + y * v .k8
  | .a, .k6 => -(x * v .k5) - x * v .k6 - x * v .k7 - y * v .k3 - y * v .k7 - z * v .k6
  | .a, .k7 => -(x * v .k7) - y * v .k4 - y * v .k4 - z * v .k7 - z * v .k7
  | .a, .k8 => -(x * v .k8) - x * v .k8 - y * v .k5 - y * v .k5 - z * v .k8
  | .b, .k0 => x * v .k0 - z * v .k2 - z * v .k3 - z * v .k3
  | .b, .k1 => -(x * v .k0) + x * v .k5 - y * v .k3 - z * v .k4
  | .b, .k2 => -(x * v .k2) - y * v .k2 - z * v .k5 - z * v .k5
  | .b, .k3 => x * v .k3 + y * v .k3 - z * v .k5 - z * v .k6
  | .b, .k4 => -(x * v .k3) + x * v .k8 + y * v .k4 - y * v .k6
  | .b, .k5 => -(x * v .k5) - z * v .k8
  | .b, .k6 => x * v .k6 + y * v .k6 + y * v .k6 - z * v .k8
  | .b, .k7 => -(x * v .k5) + y * v .k3 + y * v .k7 - y * v .k8 + z * v .k6
  | .b, .k8 => -(x * v .k8) + y * v .k8
  | .c, .k0 => -(x * v .k3) - x * v .k3 - y * v .k0 + z * v .k1
  | .c, .k1 => -(x * v .k4) - x * v .k4
  | .c, .k2 => x * v .k1 - x * v .k5 + y * v .k1 - y * v .k3 - z * v .k0 + z * v .k4
  | .c, .k3 => x * v .k0 - x * v .k6 + z * v .k4
  | .c, .k4 => x * v .k1 - x * v .k7 + y * v .k4
  | .c, .k5 => x * v .k2 + x * v .k4 + y * v .k4 + y * v .k5 - y * v .k6 - z * v .k3 + z * v .k7
  | .c, .k6 => x * v .k3 + x * v .k3 + y * v .k6 + z * v .k7
  | .c, .k7 => x * v .k4 + x * v .k4 + y * v .k7 + y * v .k7
  | .c, .k8 => x * v .k5 + x * v .k6 + x * v .k7 + y * v .k3 + y * v .k8

  | .x, i => x * v i
  | .y, i => y * v i
  | .z, i => z * v i

def see (x y z : R) (v : Nine R) :=
  x * v .k2 - x * v .k3 + x * v .k8 - y * v .k0 + y * v .k4 + y * v .k5 - y * v .k6 - z * v .k3 + z * v .k7

variable {K : Type} [Field K]
variable {a : Input K} {d b : ℕ} {u : Nine ℤ} {v : Nine K}

def Tracks (a : Input K) (d b : ℕ) (u : Nine ℤ) (v : Nine K) :=
  ∀ i, Code a d b (u i) (v i)

lemma Tracks.step (h : Tracks a d b u v) (j : Op) :
    Tracks a (d+1) (10*b) (next a.radix (a.radix^6) 1 u j) (next a.x a.y a.z v j) := by
  intro i
  cases j
  · cases i <;> simp only [next,one_mul]
    · exact (((((((h .k1).x).neg).add (h .k5).x).add (h .k2).y).add (h .k3).y).add (h .k4).z).weaken (by omega)
    · exact ((((h .k1).x).add (h .k4).y).add (h .k4).y).weaken (by omega)
    · exact ((((h .k5).y).add (h .k5).y).add (h .k2).z).weaken (by omega)
    · exact (((((((((h .k3).x).neg).sub (h .k4).x).add (h .k8).x).sub (h .k0).y).add (h .k5).y).sub (h .k3).z).add (h .k7).z).weaken (by omega)
    · exact (((((h .k1).y).neg).add (h .k7).y).sub (h .k4).z).weaken (by omega)
    · exact (((((h .k5).x).neg).sub (h .k2).y).add (h .k8).y).weaken (by omega)
    · exact ((((((((h .k5).x).neg).sub (h .k6).x).sub (h .k7).x).sub (h .k3).y).sub (h .k7).y).sub (h .k6).z).weaken (by omega)
    · exact (((((((h .k7).x).neg).sub (h .k4).y).sub (h .k4).y).sub (h .k7).z).sub (h .k7).z).weaken (by omega)
    · exact (((((((h .k8).x).neg).sub (h .k8).x).sub (h .k5).y).sub (h .k5).y).sub (h .k8).z).weaken (by omega)
  · cases i <;> simp only [next,one_mul]
    · exact (((((h .k0).x).sub (h .k2).z).sub (h .k3).z).sub (h .k3).z).weaken (by omega)
    · exact ((((((h .k0).x).neg).add (h .k5).x).sub (h .k3).y).sub (h .k4).z).weaken (by omega)
    · exact ((((((h .k2).x).neg).sub (h .k2).y).sub (h .k5).z).sub (h .k5).z).weaken (by omega)
    · exact (((((h .k3).x).add (h .k3).y).sub (h .k5).z).sub (h .k6).z).weaken (by omega)
    · exact ((((((h .k3).x).neg).add (h .k8).x).add (h .k4).y).sub (h .k6).y).weaken (by omega)
    · exact ((((h .k5).x).neg).sub (h .k8).z).weaken (by omega)
    · exact (((((h .k6).x).add (h .k6).y).add (h .k6).y).sub (h .k8).z).weaken (by omega)
    · exact (((((((h .k5).x).neg).add (h .k3).y).add (h .k7).y).sub (h .k8).y).add (h .k6).z).weaken (by omega)
    · exact ((((h .k8).x).neg).add (h .k8).y).weaken (by omega)
  · cases i <;> simp only [next,one_mul]
    · exact ((((((h .k3).x).neg).sub (h .k3).x).sub (h .k0).y).add (h .k1).z).weaken (by omega)
    · exact ((((h .k4).x).neg).sub (h .k4).x).weaken (by omega)
    · exact (((((((h .k1).x).sub (h .k5).x).add (h .k1).y).sub (h .k3).y).sub (h .k0).z).add (h .k4).z).weaken (by omega)
    · exact ((((h .k0).x).sub (h .k6).x).add (h .k4).z).weaken (by omega)
    · exact ((((h .k1).x).sub (h .k7).x).add (h .k4).y).weaken (by omega)
    · exact ((((((((h .k2).x).add (h .k4).x).add (h .k4).y).add (h .k5).y).sub (h .k6).y).sub (h .k3).z).add (h .k7).z).weaken (by omega)
    · exact (((((h .k3).x).add (h .k3).x).add (h .k6).y).add (h .k7).z).weaken (by omega)
    · exact (((((h .k4).x).add (h .k4).x).add (h .k7).y).add (h .k7).y).weaken (by omega)
    · exact ((((((h .k5).x).add (h .k6).x).add (h .k7).x).add (h .k3).y).add (h .k8).y).weaken (by omega)

  · exact (h i).x.weaken (by omega)
  · exact (h i).y.weaken (by omega)
  simpa only [next,one_mul] using ((h i).z.weaken (c := 10*b) (by omega))

lemma Tracks.finish (h : Tracks a d b u v) :
    Code a (d+1) (10*b) (see a.radix (a.radix^6) 1 u) (see a.x a.y a.z v) := by
  simp only [see,one_mul]
  exact ((((((((((h .k2).x).sub (h .k3).x).add (h .k8).x).sub (h .k0).y).add (h .k4).y).add (h .k5).y).sub (h .k6).y).sub (h .k3).z).add (h .k7).z).weaken (by omega)

end Gromov.Curved.Conormal.Orbit
end
