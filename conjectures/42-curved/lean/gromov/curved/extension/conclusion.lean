module

public import gromov.curved.extension.variation

@[expose] public section

/-! A finite right inverse for the formal metric-inducing operator. A fixed
formal metric permits a single rule on the nonvanishing locus of a finite
jet polynomial. All coefficients of the output variation are exact. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Extension
open Gromov.Jets Ambient MvPolynomial

variable {n q : ℕ} {S : Type} [CommRing S]

variable (h : Metric q)

def metricSolve (v : MapTable n q) (b : Maps n q (Germ q))
    (F : Inverse n q (Maps n q (Germ q))) (g : SymSlot n → Germ n) : Fin q → Germ n :=
  let a := asTable (christoffel h)
  raiseField h v (solve (model a v) (substitute a v) F (substitute a v b)⁻¹ g)

/-- Formal Taylor version. The formula can depend on the entire formal metric.
Its action on the right-hand side uses finitely many derivatives. -/
theorem metric_inverse (hn : 0 < n) (hq : slots n < q)
    (hs : symmetric h) (hd : nonsingular h) :
    ∃ (b : Maps n q (Germ q)) (F : Inverse n q (Maps n q (Germ q)))
      (G : Finset (Test n q (Germ q))), Rich b ∧
      (∀ v : MapTable n q, atCenter v b = 0 → ∃ z ∈ G, z.holds (RingHom.ker (atCenter v))) ∧
      ∀ v : MapTable n q, atCenter v b ≠ 0 → ∀ g : SymSlot n → Germ n, ∀ i j,
        variation h v (metricSolve h v b F g) i j = g (Sym2.mk i j) := by
  obtain ⟨b,F,G,hr,ht,he⟩ := formal_inverse (asTable (christoffel h)) hn hq
  exact ⟨b,F,G,hr,ht,fun v hv g i j =>
    (metric_variation h v hs hd _ i j).symm.trans (he v hv g i j)⟩

/-- All formal metrics in the first dimension pair outside the checked
smooth range on the base commit. -/
theorem eleven_formal (h : Metric 67) (hs : symmetric h) (hd : nonsingular h) :
    ∃ (b : Maps 11 67 (Germ 67)) (F : Inverse 11 67 (Maps 11 67 (Germ 67))),
      Rich b ∧ ∀ v : MapTable 11 67, atCenter v b ≠ 0 →
        ∀ g : SymSlot 11 → Germ 11, ∀ i j,
          variation h v (metricSolve h v b F g) i j = g (Sym2.mk i j) := by
  obtain ⟨b,F,_,hr,_,he⟩ := metric_inverse h (by decide : 0 < 11) (by decide) hs hd
  exact ⟨b,F,hr,he⟩

end Gromov.Curved.Conormal.Extension
