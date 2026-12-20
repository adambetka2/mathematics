module

public import gromov.curved.extension.ring_result

@[expose] public section

/-! The source total derivative sums the shift on the map jets and the
chain rule on the target coefficients. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Extension
open Gromov.Jets Ambient MvPolynomial

variable {n q : ℕ} {S : Type} [CommRing S]

variable [Algebra ℝ S] (G : Coefficients q S)

def shift (i : Fin n) : Derivation ℝ (Maps n q S) (Maps n q S) :=
  (mkDerivation S (fun t : Universal.Index n q => X (t.1,t.2+unitMI i) :
    Universal.Index n q → Maps n q S)).restrictScalars ℝ

theorem shift_X (i : Fin n) (r : Fin q) (a : MI n) :
    shift i (X (r,a) : Maps n q S) = X (r,a+unitMI i) :=
  mkDerivation_X S _ _

theorem shift_C (i : Fin n) (s : S) : shift i (C s : Maps n q S) = 0 := by
  change mkDerivation S _ (C s) = 0
  exact Derivation.map_algebraMap _ _

def source (i : Fin n) : Derivation ℝ (Maps n q S) (Maps n q S) :=
  shift i + ∑ r : Fin q, (X (r,unitMI i) : Maps n q S) • coeffD (G.D r)

theorem source_apply (i : Fin n) (f : Maps n q S) :
    source G i f = shift i f + ∑ r : Fin q, X (r,unitMI i) * coeffD (G.D r) f := by
  let evalF : Derivation ℝ (Maps n q S) (Maps n q S) →+ Maps n q S :=
    { toFun := fun D => D f
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  change evalF (source G i) = _
  rw [source,map_add,map_sum]
  rfl

theorem source_X (i : Fin n) (r : Fin q) (a : MI n) :
    source G i (X (r,a)) = X (r,a+unitMI i) := by
  simp [source_apply,shift_X,coeffD_X]

theorem source_C (i : Fin n) (s : S) :
    source G i (C s) = ∑ r : Fin q, C (G.D r s) * X (r,unitMI i) := by
  simp [source_apply,shift_C,coeffD_C,mul_comm]

theorem chain (i : Fin n) (f : Pol n q) :
    source G i (read G n f) = read G n (total q i f) := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    simp [read,source_C]
  | add a b ha hb => simp only [map_add,ha,hb]
  | mul_X a j ha =>
    have hh : source G i (read G n (X j)) = read G n (total q i (X j)) := by
      rcases j with ⟨r,a⟩|⟨g,b⟩
      · change source G i (read G n (Ambient.coord r a)) = read G n (total q i (Ambient.coord r a))
        rw [read_coord,map_coord,read_coord,source_X]
      · change source G i (read G n (Ambient.gamma n g b)) = read G n (total q i (Ambient.gamma n g b))
        rw [read_gamma,source_C,map_gamma,map_sum]
        simp only [map_mul, read_gamma, U, read_coord,G.step]
    rw [map_mul,Derivation.leibniz,ha,hh,Derivation.leibniz,map_add]
    simp only [smul_eq_mul,map_mul]

def extend [Algebra ℚ S] (n : ℕ) : Horizontal (read G n) :=
  ⟨fun i => (source G i).restrictScalars ℚ,chain G⟩

end Gromov.Curved.Conormal.Extension
