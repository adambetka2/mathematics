module

public import gromov.curved.syzygy.principal

@[expose] public section

/-! Formal adjunction turns the same relation into an infinitesimal motion with one arbitrary scalar input, on any smooth coordinate patch. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Syzygy

open Gromov.Jets Ambient Ambient.Graded Adjoint Descent MvPolynomial
open Gromov.Jets.RealChart
variable {n q : ℕ} {P : Ideal (Pol n q)}
    {t : Universal.Index n q} {a : MI n} {v : Row n q}

variable {T : Finset (Universal.Index n q)} {c : Universal.Index n q → Pol n q} {d : ℕ}

variable {S : Type} [CommRing S] [Algebra ℝ S] (A : Model n q S)

lemma reversed (s : SymSlot n) (h : S) (l : List (Fin n)) (w : Row n q) :
    A.adj s h (word (next q) l w) = A.adj s (A.base.minus l.reverse h) w := by
  induction l generalizing h with
  | nil => rfl
  | cons i l ih =>
    rw [word,A.adj_next,ih,List.reverse_cons]
    have hh (m : List (Fin n)) :
        A.base.minus (m ++ [i]) h = A.base.minus m (-A.base.D i h) := by
      induction m with
      | nil => rfl
      | cons j m hm => rw [List.cons_append,Universal.Realization.minus_cons,hm]; rfl
    rw [hh]

lemma adj_jet (s : SymSlot n) (h : S) (j : Universal.Index n q) :
    A.adj s h (jetRow j) = A.adj s (A.base.signed j.2 h) (row j.1) := by
  rw [jetRow,reversed]
  exact congrArg (fun z => A.adj s z (row j.1)) (A.base.minus_perm (List.reverse_perm _) h)

def motion (T : Finset (Universal.Index n q)) (c : Universal.Index n q → Pol n q)
    (u : S) : Fin q → S :=
  ∑ j ∈ T, Pi.single j.1 (-(A.base.signed j.2 (A.read (c j) * u)))

theorem kernel (hc : Relation T c) (u : S) (a b : Fin n) : A.op a b (motion A T c u) = 0 := by
  rw [motion,map_sum]
  simp_rw [A.basic,← adj_jet,← A.adj_scale]
  rw [← Finset.mul_sum,← map_sum,show ∑ j ∈ T, c j • jetRow j = 0 from hc,map_zero,mul_zero]

open scoped ContDiff
open Gromov.Targets Gromov.Curved.FreeMap
variable {O : Set (R n)} {F : R n → R q} {m : R q → Mat q}
    (hm : Metric m) (ho : IsOpen O) (o : O) (hf : OnPatch O F)

def field (T : Finset (Universal.Index n q)) (c : Universal.Index n q → Pol n q)
    (u : Fn o) (y : R n) : R q :=
  fun r => (motion (instanceModel hm ho o hf) T c u r).val (retract o y)

lemma smooth (T : Finset (Universal.Index n q)) (c : Universal.Index n q → Pol n q)
    (u : Fn o) : OnPatch O (field hm ho o hf T c u) := fun x =>
  contDiffAt_pi.mpr fun r => (motion (instanceModel hm ho o hf) T c u r).property x

theorem bending (hc : Relation T c) (u : Fn o) (x : O) :
    change m F (raised m F (field hm ho o hf T c u)) x.val = 0 := by
  let V := motion (instanceModel hm ho o hf) T c u
  have he (y : O) (r) : field hm ho o hf T c u y.val r = (V r).val y := by
    rw [field,retract_val]
  funext i j
  rw [← op_eq hm ho hf he (smooth hm ho o hf T c u) x i j]
  unfold V
  rw [kernel _ hc]
  rfl

end Gromov.Curved.Conormal.Syzygy
end
