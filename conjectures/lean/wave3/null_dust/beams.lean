module
public import wave3.null_dust.proof
@[expose] public section
noncomputable section
namespace Wave3.Dust
open Wave3.FreeTori
open Wave3.MixedHessian (add_d)
open scoped ContDiff

variable {J : Type} {A : Coeff}

abbrev Pair (J : Type) := {p : J × J // p.1 ≠ p.2}
abbrev Harmonic (J : Type) := J ⊕ J ⊕ (Pair J × Bool)

def phase (u : J → Field) : Harmonic J → Field
  | .inl j => u j
  | .inr (.inl j) => u j + u j
  | .inr (.inr (p,true)) => u p.val.1 + u p.val.2
  | .inr (.inr (p,false)) => u p.val.1 - u p.val.2

def offset : Harmonic J → ℝ
  | .inl _ => -(Real.pi / 2)
  | .inr _ => 0

def load (u : J → Field) (q : Harmonic J → Field) (k : Harmonic J) : Mode :=
  ⟨phase u k,offset k,q k⟩

/-- Position-space nonresonance. Single phases and each sum/difference
must be nonstationary. Doubling a phase needs no extra assumption. -/
structure Separated (A : Coeff) (u : J → Field) : Prop where
  smooth : ∀ j, Smooth (u j)
  single : ∀ j x, energy A (u j) x ≠ 0
  plus : ∀ i j, i ≠ j → ∀ x, energy A (u i + u j) x ≠ 0
  minus : ∀ i j, i ≠ j → ∀ x, energy A (u i - u j) x ≠ 0

lemma double_energy {v : Field} (hv : Smooth v) (A : Coeff) (x : X) :
    energy A (v+v) x = 4 * energy A v x := by
  unfold energy
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  rcases s with i|⟨i,j⟩
  · simp [principal]
  · simp [principal, add_d hv hv]; ring

variable {u : J → Field}

lemma load_regular (hu : Separated A u) {q : Harmonic J → Field} (hq : ∀ k, Smooth (q k))
    (k : Harmonic J) : Regular A (load u q k) := by
  refine ⟨?_,hq k,?_⟩
  · rcases k with i|j|⟨p,_|_⟩
    · exact hu.smooth _
    · exact (hu.smooth j).add (hu.smooth j)
    · exact (hu.smooth _).sub (hu.smooth _)
    · exact (hu.smooth _).add (hu.smooth _)
  · rcases k with i|j|⟨p,_|_⟩
    · exact hu.single _
    · intro x
      change energy A (u j + u j) x ≠ 0
      rw [double_energy (hu.smooth j)]
      exact mul_ne_zero (by norm_num) (hu.single j x)
    · exact hu.minus _ _ p.property
    · exact hu.plus _ _ p.property

lemma single_forcing (u : J → Field) (q : Harmonic J → Field) (i : J) (l : ℝ) (x : X) :
    forcing (load u q (.inl i)) l x = q (.inl i) x * Real.sin (u i x / l) := by
  simp [forcing,angle,load,phase,offset,← sub_eq_add_neg,Real.cos_sub]

/-- Channel zero is the Hamiltonian and the other three are momenta.
The sign and factor are from 8Δφ = H and ΔX = −M at leading order. -/
def normalized (h : Harmonic J → Field) (p : I → Harmonic J → Field) :
    Option I → Harmonic J → Field
  | none => fun k x => h k x / 8
  | some i => fun k x => -p i k x

theorem finite_beams [Fintype J] [DecidableEq J] (hA : ∀ s, Smooth (A s)) (hu : Separated A u)
    {h : Harmonic J → Field} {p : I → Harmonic J → Field}
    (hh : ∀ k, Smooth (h k)) (hp : ∀ i k, Smooth (p i k)) :
    ∀ c, Parametrix A (load u (normalized h p c)) := by
  intro c
  apply repair A hA
  apply load_regular hu
  intro k
  cases c with
  | none => exact (hh k).div_const 8
  | some i => exact (hp i k).neg

/-- The extra B.63 source from the nonoscillating momentum remainder.
In an orthonormal frame P is the seed tensor and Y the vector remainder. -/
def interaction (A : Coeff) (v : Field) (P : I → I → Field) (Y : I → Field) (i : I) : Mode :=
  ⟨v,0,fun x => -energy A v x * ∑ j, P i j x * Y j x⟩

theorem reactive (hA : ∀ s, Smooth (A s)) (hu : Separated A u)
    {P : J → I → I → Field} {Y : I → Field}
    (hp : ∀ k i j, Smooth (P k i j)) (hy : ∀ i, Smooth (Y i)) (k : J) (i : I) :
    Regular A (interaction A (u k) (P k) Y i) ∧
    first A (interaction A (u k) (P k) Y i) = fun x => ∑ j, P k i j x * Y j x := by
  refine ⟨⟨hu.smooth k,(smoothEnergy hA (hu.smooth k)).neg.mul
    (ContDiff.sum fun j _ => (hp k i j).mul (hy j)),hu.single k⟩,?_⟩
  funext x
  simp only [first,interaction,Pi.div_apply,Pi.neg_apply]
  field_simp [hu.single k x]

end Wave3.Dust
