module

public import gromov.curved.orbit.turn

@[expose] public section

/-! A checked identity on signed integers implies an identity of homogeneous polynomials in characteristic zero. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Orbit


abbrev Word := Op × Op × Op × Op

variable {R : Type} [CommRing R]

def probe (x y z : R) (v : Nine R) (w : Word) :=
  see x y z (next x y z (next x y z (next x y z (next x y z v w.2.2.2) w.2.2.1) w.2.1) w.1)

def Silent (x y z : R) (v : Nine R) := ∀ w, probe x y z v w = 0

def combine (x y z : R) (v : Nine R) : List Word → List ℤ → R
  | w :: ws, c :: cs => (c:R) * probe x y z v w + combine x y z v ws cs
  | _, _ => 0

def mass : List ℤ → ℕ
  | [] => 0
  | c :: cs => c.natAbs * 100000 + mass cs

lemma Silent.vanish {x y z : R} {v : Nine R} (h : Silent x y z v) (L : List Word) (C : List ℤ) :
    combine x y z v L C = 0 := by
  induction L generalizing C with
  | nil => simp [combine]
  | cons w ws ih => cases C <;> simp [combine,h w,ih]

variable {K : Type} [Field K]
variable {a : Input K} {u : Nine ℤ} {v : Nine K}

lemma Tracks.test (h : Tracks a 0 1 u v) (w : Word) :
    Code a 5 100000 (probe a.radix (a.radix^6) 1 u w) (probe a.x a.y a.z v w) :=
  ((((h.step w.2.2.2).step w.2.2.1).step w.2.1).step w.1).finish

lemma Tracks.total (h : Tracks a 0 1 u v) (L : List Word) (C : List ℤ) :
    Code a 5 (mass C) (combine a.radix (a.radix^6) 1 u L C) (combine a.x a.y a.z v L C) := by
  induction L generalizing C with
  | nil => exact Code.blank
  | cons w ws ih =>
    cases C with
    | nil => exact Code.blank
    | cons c cs => exact ((h.test w).times c).add (ih cs)

def radix : ℤ := 2^300
def seeds : Nine ℤ := fun i => radix ^ (36*i.val)

def cert (L : List Word) (C : List ℤ) (i : Slot) (xSide : Bool) (t : ℤ) :=
  (t ≠ 0 ∧ mass C + t.natAbs < radix.natAbs) ∧
  combine radix (radix^6) 1 seeds L C =
    t * ((if xSide then radix else radix^6)^5 * seeds i)

instance (L : List Word) (C : List ℤ) (i : Slot) (xSide : Bool) (t : ℤ) :
    Decidable (cert L C i xSide t) := by unfold cert; infer_instance

theorem certificate [CharZero K] (x y z : K) (h : Silent x y z v)
    {L : List Word} {C : List ℤ} {i : Slot} {side : Bool} {t : ℤ}
    (hc : cert L C i side t) : (if side then x else y)^5 * v i = 0 := by
  let a : Input K := ⟨radix,x,y,z,![v .k0,v .k1,v .k2,v .k3,v .k4,v .k5,v .k6,v .k7,v .k8] ∘
    (fun j => (⟨j%9, Nat.mod_lt _ (by decide)⟩ : Fin 9))⟩
  have ha : Tracks a 0 1 seeds v := by
    intro j
    have hu : a.v j.val = v j := by cases j <;> rfl
    rw [← hu]
    exact Code.start a _
  have hz : Code a 5 1 ((if side then radix else radix^6)^5 * seeds i)
      ((if side then x else y)^5 * v i) := by
    cases side
    · simpa only [a,pow_succ,pow_zero,one_mul,mul_assoc, Bool.false_eq_true,ite_false] using
        (ha i).y.y.y.y.y
    simpa only [a,pow_succ,pow_zero,one_mul,mul_assoc,ite_true] using (ha i).x.x.x.x.x
  have he := (ha.total L C).sub (hz.times t)
  change Code a 5 _ (combine radix (radix^6) 1 seeds L C - _) (combine x y z v L C - _) at he
  rw [hc.2,sub_self,h.vanish,mul_one] at he
  have hh := he.zero le_rfl hc.1.2
  rw [zero_sub,neg_eq_zero] at hh
  exact (mul_eq_zero.mp hh).resolve_left (Int.cast_ne_zero.mpr hc.1.1)

end Gromov.Curved.Conormal.Orbit
end
