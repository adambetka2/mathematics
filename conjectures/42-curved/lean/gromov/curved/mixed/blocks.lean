module

public import gromov.curved.mixed.direction

@[expose] public section

/-! Freeze the ratio while taking Poisson brackets. The changing ratio contributes the axial part of the mixed block. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Mixed

open Polynomial
variable {R K L : Type} [CommRing R] [Field K] [Field L]
    {p : R →+* K} {φ : R →+* L} {t : K} {u : L}
    {f g : H → R}
    {P : R → R → R}

def pulse (P : R → R → R) (f g : H → R) (i : H) (x : R) : R[X] :=
  C (P (f i) x) - X * C (P (g i) x)

def crossBlock (P : R → R → R) (f g : H → R) : Block R[X] :=
  fun i j => pulse P f g i (g j)

def residual (P : R → R → R) (f g : H → R) : Block R[X] :=
  fun i j => pulse P f g i (f j) - X * pulse P f g i (g j)

def axis (P : R → R → R) (f g : H → R) : H → R[X] :=
  fun i => residual P f g (nxt i) (prv i)

def triple (P : R → R → R) (f g : H → R) : Block R[X] := fun i k =>
  pulse P f g k (P (f (nxt i)) (f (prv i))) -
    X * pulse P f g k (P (g (nxt i)) (f (prv i))) -
    X * (pulse P f g k (P (f (nxt i)) (g (prv i))) -
    X * pulse P f g k (P (g (nxt i)) (g (prv i))))

def atBlock (p : R →+* K) (t : K) (U : Block R[X]) : Block K :=
  fun i j => eval₂RingHom p t (U i j)

def atAxis (p : R →+* K) (t : K) (v : H → R[X]) : H → K :=
  fun i => eval₂RingHom p t (v i)

def pairing (v w : H → R) := v 0 * w 0 + v 1 * w 1 + v 2 * w 2

lemma residual_skew (hP : ∀ x y, P x y = -P y x) (i j : H) :
    residual P f g i j = -residual P f g j i := by
  simp only [residual,pulse]
  conv_lhs =>
    rw [hP (f i) (f j),hP (g i) (f j),hP (f i) (g j),hP (g i) (g j)]
  simp only [map_neg]
  ring

lemma ratio_identity [CharZero L] {U : Block L} {v w : H → L}
    (hs : ∀ i j, U i j = -U j i)
    (hw : ∃ i, w i ≠ 0)
    (hd : ∀ h i, v h * w i = transport U h i w) :
    v = (fun i => U (nxt i) (prv i)) ∧ pairing (fun i => U (nxt i) (prv i)) w = 0 := by
  let a := fun i => U (nxt i) (prv i)
  have he (h i) : v h * w i = a h * w i - if h = i then pairing a w else 0 := by
    have hz (j) : U j j = 0 := by linear_combination (hs j j) / 2
    rw [hd]
    fin_cases h <;> fin_cases i <;>
      simp [transport,nxt,prv,a,pairing,hz,hs 1 0,hs 0 2,hs 2 1] <;> ring
  obtain ⟨i,hi⟩ := hw
  obtain ⟨j,hj⟩ : ∃ j : H, j ≠ i := exists_ne i
  have hj' : v j = a j := mul_right_cancel₀ hi (by simpa [hj] using he j i)
  have hz : pairing a w = 0 := by
    have H := he j j
    rw [hj',ite_eq_left rfl] at H
    linear_combination H
  refine ⟨funext fun k => mul_right_cancel₀ hi ?_,hz⟩
  simpa only [hz,ite_self,sub_zero] using he k i

end Gromov.Curved.Conormal.Mixed
end
