module

public import gromov.curved.mixed.alternative

@[expose] public section

/-! Coordinates on the skew forms on two columns. The cross block and two alternating blocks have 9 + 3 + 3 independent entries. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Mixed

variable {K : Type} [Field K] [CharZero K]

abbrev Data (K : Type) := (H → K) × Block K × (H → K)

def skewOf (v : H → K) : Block K :=
  ![![0, v 2, -v 1], ![-v 2, 0, v 0], ![v 1, -v 0, 0]]

def arrow (v : H → K) : Block K :=
  ![![0, 0, v 1], ![v 2, 0, 0], ![0, v 0, 0]]

omit [CharZero K] in
lemma skewOf_read (v : H → K) (i : H) : skewOf v (nxt i) (prv i) = v i := by
  fin_cases i <;> rfl

omit [CharZero K] in
lemma skewOf_anti (v : H → K) (i j : H) : skewOf v i j = -skewOf v j i := by
  fin_cases i <;> fin_cases j <;> simp [skewOf]

omit [CharZero K] in
lemma axial_arrow (v : H → K) (i : H) : axial (arrow v) i = v i := by
  fin_cases i <;> simp [axial,arrow,nxt,prv]

omit [CharZero K] in
lemma axial_add (B C : Block K) (i : H) : axial (B+C) i = axial B i + axial C i := by
  simp only [axial,Pi.add_apply]; ring

omit [CharZero K] in
lemma axial_scale (x : K) (B : Block K) (i : H) : axial (x • B) i = x * axial B i := by
  simp only [axial,Pi.smul_apply,smul_eq_mul]; ring

def quadLine (U : Data K) (y : K) (i : H) := U.1 i + y * axial U.2.1 i + y^2 * U.2.2 i

def Evolves (U : Data K) (δ : Derivation ℚ K K) (V : Data K) :=
  (∀ i, δ (U.1 i) = V.1 i) ∧ (∀ i j, δ (U.2.1 i j) = V.2.1 i j) ∧
  ∀ i, δ (U.2.2 i) = V.2.2 i

def Rich (U : Data K) :=
  ∀ P Q R : Data K, ∃ (x y z : K) (δ : Derivation ℚ K K),
    (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ Evolves U δ (x • P + y • Q + z • R)

variable {U V : Data K} {δ : Derivation ℚ K K}

lemma Evolves.ax (h : Evolves U δ V) (i : H) :
    δ (axial U.2.1 i) = axial V.2.1 i := by simp only [axial,map_sub,h.2.1]

lemma Evolves.line (h : Evolves U δ V) (y : K) (i : H) :
    δ (quadLine U y i) =
      quadLine V y i + δ y * (axial U.2.1 i + 2 * y * U.2.2 i) := by
  simp only [quadLine,pow_two,map_add,Derivation.leibniz,smul_eq_mul,h.1,h.ax,h.2.2]
  ring

omit [CharZero K] in
lemma line_add (U V : Data K) (y : K) (i : H) :
    quadLine (U+V) y i = quadLine U y i + quadLine V y i := by
  simp only [quadLine,Prod.fst_add,Prod.snd_add,Pi.add_apply,axial_add]; ring

omit [CharZero K] in
lemma line_scale (x : K) (U : Data K) (y : K) (i : H) :
    quadLine (x • U) y i = x * quadLine U y i := by
  simp only [quadLine,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_eq_mul,axial_scale]; ring

def encode {R : Type} [CommRing R] (P : R → R → R) (p : R →+* K) (f g : H → R) : Data K :=
  (fun i => p (P (f (nxt i)) (f (prv i))),fun i j => p (P (f i) (g j)),
    fun i => p (P (g (nxt i)) (g (prv i))))

variable {R : Type} [CommRing R] {p : R →+* K} {P : R → R → R} {f g : H → R}

omit [CharZero K] in
lemma read_axis (hP : ∀ x y, P x y = -P y x) (t : K) :
    atAxis p t (axis P f g) = quadLine (encode P p f g) t := by
  funext i
  simp only [atAxis,axis,residual,pulse,map_sub,map_mul,send_C,send_X,quadLine,encode,axial]
  rw [hP (g (nxt i)) (f (prv i)),map_neg]
  ring

omit [CharZero K] in
lemma read_cross (t : K) (i j : H) :
    atBlock p t (crossBlock P f g) i j =
      (encode P p f g).2.1 i j - t * p (P (g i) (g j)) := by
  simp only [atBlock,crossBlock,pulse,map_sub,map_mul,send_C,send_X,encode]

lemma test_axis (hP : ∀ x y, P x y = -P y x) (t : K) (a : H → K) :
    test (atBlock p t (crossBlock P f g)) a = test (encode P p f g).2.1 a := by
  have hh (i : H) : p (P (g i) (g i)) = 0 := by
    have hu := congrArg p (hP (g i) (g i))
    rw [map_neg] at hu
    linear_combination hu / 2
  simp only [test,pairing,read_cross,hh]
  rw [hP (g 1) (g 0),hP (g 2) (g 0),hP (g 2) (g 1),map_neg,map_neg,map_neg]
  ring

end Gromov.Curved.Conormal.Mixed
end
