module

public import gromov.curved.convergence.limit

@[expose] public section

/-! The ring of real power series that converge absolutely on some
polydisc is Noetherian. Division uses a finite list of initial monomials. -/

set_option autoImplicit false
noncomputable section

open scoped BigOperators
open MvPowerSeries

namespace Gromov.Curved.Convergence

variable {n k t : ℕ} {ι : Type} [Fintype ι] {J : Ideal (Germ n)}
  {g : ι → Germ n} {a : ι → Multi n} {f : Germ n} {m : ℝ} {u : ι → Germ n}

open Filter

theorem Divisors.generates (h : Divisors J g a) : Ideal.span (Set.range g) = J := by
  refine le_antisymm (Ideal.span_le.mpr ?_) ?_
  · rintro x ⟨i,rfl⟩
    exact h.mem i
  · intro f hf
    obtain ⟨k,c,hc⟩ := (show Converges f.val from f.property)
    obtain ⟨l,hkl,ht⟩ := ((eventually_ge_atTop k).and (eventually_all.mpr
      fun i => dominates (h.initial i) (g i).property)).exists
    obtain ⟨v,hv⟩ := divide h hf (hc.mono hkl) ht
    rw [hv]
    exact (Ideal.span (Set.range g)).sum_mem fun i _ =>
      Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self _))

theorem division_basis (J : Ideal (Germ n)) :
    ∃ (B : Finset (Multi n)) (g : ↥B → Germ n), Divisors J g Subtype.val := by
  classical
  let s := {a : Multi n | ∃ f ∈ J, Initial f.val a}
  obtain ⟨B,hB,hmin⟩ := dickson s
  choose g hg hi using fun i : ↥B => (show ∃ f ∈ J, Initial f.val i.val from hB _ i.property)
  refine ⟨B,g,hg,hi,?_⟩
  intro r hr b hb
  obtain ⟨a,ha,hle⟩ := hmin b ⟨r,hr,hb⟩
  exact ⟨⟨a,ha⟩,hle⟩

instance noetherian (n : ℕ) : IsNoetherianRing (Germ n) := by
  refine (isNoetherianRing_iff_ideal_fg _).mpr ?_
  intro I
  obtain ⟨B,g,h⟩ := division_basis I
  exact Submodule.fg_def.mpr ⟨Set.range g,Set.finite_range g,h.generates⟩

end Gromov.Curved.Convergence
