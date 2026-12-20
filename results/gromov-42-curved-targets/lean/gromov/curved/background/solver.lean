module

public import gromov.curved.background.generators

@[expose] public section

/-! One uniform finite order and one simultaneous inverse rule for the entire specified family of chart metrics. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Background

open Gromov.Jets Ambient Ambient.Graded MvPolynomial
variable {n q : ℕ} {K : Type} [Field K] [CharZero K]
    {p : Pol n q →+* K} {P Q J : Ideal (Pol n q)}

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets Gromov.Jets.RealChart Gromov.Curved.FreeMap

variable {C₀ : Metrics q} {m : R q → Mat q} {O : Set (R n)} {F : R n → R q}

theorem prepare (h : FiniteTests J) : ∃ A : Blueprint n q, Solves J A.den A.Y := by
  obtain ⟨B,G,H⟩ := h
  let b := ∑ x ∈ B, (x.val : Pol n q)^2
  have hb : b ∈ ideal J := (ideal J).sum_mem fun x _ => by rw [sq]; exact (ideal J).mul_mem_left _ x.property
  obtain ⟨Y,hy⟩ := inverses hb
  refine ⟨⟨⟨b,Y,G⟩,fun p he => H (RingHom.ker p) (RingHom.ker_isPrime p) ?_⟩,hy⟩
  simp only [b,map_sum,map_pow,Finset.sum_eq_zero_iff_of_nonneg
      (fun _ _ => sq_nonneg _),sq_eq_zero_iff] at he
  exact he

theorem works {A : Blueprint n q} (hs : Solves (laws n C₀) A.den A.Y) (hc : m ∈ C₀)
    (hm : Metric m) : A.Works hm :=
  fun ho x hx => hs (instanceModel hm ho x hx) (laws_le hc hm ho x hx)

lemma twice (hn : 0 < n) (hq : slots n < q) : 2*n ≤ q := by
  by_cases hh : n ≤ 2
  · interval_cases n <;> norm_num [slots] at hq ⊢ <;> omega
  have := Nat.mul_le_mul_left n (show 4 ≤ n+1 from by omega)
  rw [mul_comm n 4] at this
  unfold slots at hq
  omega

theorem uniform (hq : 0 < q) (ht : FiniteTests (laws n C₀)) :
    ∃ k, ∀ m ∈ C₀, Metric m → Nonempty (Atlas.Solver n k m) := by
  obtain ⟨A,hA⟩ := prepare ht
  exact ⟨A.bound,fun _ hc hm => ⟨A.solver hq hm (works hA hc hm)⟩⟩

theorem coordinate (hn : 0 < n) (hq : slots n < q) (ha : FiniteAlgebra C₀) :
    ∃ k, ∀ m ∈ C₀, Metric m → Nonempty (Atlas.Solver n k m) :=
  uniform (by omega) (finite_algebra hn hq (twice hn hq) ha)

theorem rates (hn : 0 < n) (hq : slots n < q) (ha : FiniteRates (laws n C₀)) :
    ∃ k, ∀ m ∈ C₀, Metric m → Nonempty (Atlas.Solver n k m) :=
  uniform (by omega) (finite hn hq (twice hn hq) (stable n C₀) ha)

end Gromov.Curved.Conormal.Background
end
