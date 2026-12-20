module

public import higher_order_pde.higher_isometric.openness
public import higher_order_pde.engine.higher_multiplier

@[expose] public section

/-! Second-order algebraic skip and global Whitney openness via regular covers for Gromov
Items 73–74 (`l = 2` higher isometric immersions `Ψ₂(f) = (g(f), K⁺(f))`):
1. Exact divergence decomposition `F_Psi2 n q r = div2 (nextT q) (flux2Psi2 n q r) + div (nextT q) (flux1Psi2 n q r)`.
2. Second-order principal Hessian symbol extraction (`psi2_second_order_symbol_skip`) via
   `Engine.symb2_power_step`, yielding order-2 algebraic power removal (`psi2_power_skip` /
   `psi2_minor_power_skip`): `A.det ^ a * f ^ m ∈ idealPsi2 → A.det ^ (a + 4 * m) ∈ idealPsi2`.
3. Global strong Whitney openness (`higher_isometric_global_openness_of_cover`): any multiplier
   `b ∈ idealPsi2 n q` carrying a finite regular cover `Curved.Poly.Cover S G b` compiles to a
   global strong Whitney open-dense set `U ⊆ C^∞(ℝ^n, ℝ^q)` on which `Ψ₂` is uniformly compactly
   open on EVERY compact pair `K ⊆ interior L ⊆ ℝ^n`. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff BigOperators
open MvPolynomial Matrix
open Gromov Gromov.Jets Gromov.Universal Gromov.Nash Gromov.Targets
open HigherOrderPDE HigherOrderPDE.Engine
open HigherOrderPDE.Waring (repT)

namespace HigherOrderPDE.HigherIsometric

section SecondOrderSkip

variable {n q : ℕ}

/-- First-order (metric) flux of `F_Psi2 n q r` in direction `i`. -/
def flux1Psi2 (n q : ℕ) (r : Fin q) (i : Fin n) : RowT n q (Slot2 n) :=
  ∑ t2 : SymSlotP n 2,
    ((if i = repT t2 1 then Finsupp.single (.inl t2, 0) (U r (repT t2 0)) else 0) +
     (if i = repT t2 0 then Finsupp.single (.inl t2, 0) (U r (repT t2 1)) else 0))

/-- Second-order Gram flux for a single 4-tuple `J : Fin 4 → Fin n`. -/
def gramFlux (t4 : SymSlotP n 4) (r : Fin q) (J : Fin 4 → Fin n) (i j : Fin n) :
    RowT n q (Slot2 n) :=
  (if i = J 2 ∧ j = J 3 then
      Finsupp.single (.inr t4, 0) (MvPolynomial.X (r, unitMI (J 0) + unitMI (J 1)))
   else 0) +
  (if i = J 0 ∧ j = J 1 then
      Finsupp.single (.inr t4, 0) (MvPolynomial.X (r, unitMI (J 2) + unitMI (J 3)))
   else 0)

/-- Second-order (extrinsic curvature) flux tensor of `F_Psi2 n q r` in directions `(i, j)`. -/
def flux2Psi2 (n q : ℕ) (r : Fin q) (i j : Fin n) : RowT n q (Slot2 n) :=
  (MvPolynomial.C (-(1 / 3 : ℝ)) : RingX n q) •
    ∑ t4 : SymSlotP n 4,
      let I := repT t4
      gramFlux t4 r I i j +
      gramFlux t4 r ![I 0, I 2, I 1, I 3] i j +
      gramFlux t4 r ![I 0, I 3, I 1, I 2] i j

private lemma nextT_const_smul_psi2 (i : Fin n) (c : ℝ) (w : RowT n q (Slot2 n)) :
    nextT q i ((MvPolynomial.C c : RingX n q) • w) = (MvPolynomial.C c : RingX n q) • nextT q i w := by
  rw [nextT_product]
  have hz : rationalTotal q i (MvPolynomial.C c : RingX n q) = 0 := by
    change total q i (MvPolynomial.C c : RingX n q) = 0
    simp
  rw [hz, zero_smul, zero_add]

private lemma div2_single_ite (a b : Fin n) (w : RowT n q (Slot2 n)) :
    div2 (nextT q) (fun i j => if i = a ∧ j = b then w else 0) = nextT q a (nextT q b w) := by
  unfold div2
  rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
  · rw [Finset.sum_eq_single_of_mem b (Finset.mem_univ _)]
    · simp
    · intro j _ hjb; simp [hjb]
  · intro i _ hia
    refine Finset.sum_eq_zero fun j _ => ?_
    simp [hia]

private lemma div2_gramFlux (t4 : SymSlotP n 4) (r : Fin q) (J : Fin 4 → Fin n) :
    div2 (nextT q) (gramFlux t4 r J) = gramRow t4 r J := by
  unfold gramFlux gramRow div2
  simp only [map_add, Finset.sum_add_distrib]
  congr 1
  · exact div2_single_ite (J 2) (J 3) _
  · exact div2_single_ite (J 0) (J 1) _

private lemma div_flux1Psi2 (r : Fin q) :
    Gromov.div (nextT q) (flux1Psi2 n q r) =
      ∑ t2 : SymSlotP n 2,
        (nextT q (repT t2 1) (Finsupp.single (.inl t2, 0) (U r (repT t2 0))) +
         nextT q (repT t2 0) (Finsupp.single (.inl t2, 0) (U r (repT t2 1)))) := by
  unfold Gromov.div flux1Psi2
  simp only [map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t2 _ => ?_
  simp only [map_add, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_eq_single_of_mem (repT t2 1) (Finset.mem_univ _)]
    · simp
    · intro i _ hi; simp [hi]
  · rw [Finset.sum_eq_single_of_mem (repT t2 0) (Finset.mem_univ _)]
    · simp
    · intro i _ hi; simp [hi]

/-- Exact second-order + first-order divergence decomposition of `F_Psi2 n q r`. -/
theorem F_Psi2_eq_div2_add_div (r : Fin q) :
    F_Psi2 n q r =
      div2 (nextT q) (flux2Psi2 n q r) + Gromov.div (nextT q) (flux1Psi2 n q r) := by
  have hdiv2 :
      div2 (nextT q) (flux2Psi2 n q r) =
        (MvPolynomial.C (-(1 / 3 : ℝ)) : RingX n q) •
          ∑ t4 : SymSlotP n 4,
            let I := repT t4
            gramRow t4 r I +
            gramRow t4 r ![I 0, I 2, I 1, I 3] +
            gramRow t4 r ![I 0, I 3, I 1, I 2] := by
    unfold flux2Psi2 div2
    simp only [nextT_const_smul_psi2, ← Finset.smul_sum]
    congr 1
    simp only [map_sum]
    calc ∑ i : Fin n, ∑ j : Fin n, ∑ t4 : SymSlotP n 4,
          nextT q i (nextT q j
            (gramFlux t4 r (repT t4) i j +
             gramFlux t4 r ![repT t4 0, repT t4 2, repT t4 1, repT t4 3] i j +
             gramFlux t4 r ![repT t4 0, repT t4 3, repT t4 1, repT t4 2] i j))
        = ∑ i : Fin n, ∑ t4 : SymSlotP n 4, ∑ j : Fin n,
          nextT q i (nextT q j
            (gramFlux t4 r (repT t4) i j +
             gramFlux t4 r ![repT t4 0, repT t4 2, repT t4 1, repT t4 3] i j +
             gramFlux t4 r ![repT t4 0, repT t4 3, repT t4 1, repT t4 2] i j)) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ t4 : SymSlotP n 4, ∑ i : Fin n, ∑ j : Fin n,
          nextT q i (nextT q j
            (gramFlux t4 r (repT t4) i j +
             gramFlux t4 r ![repT t4 0, repT t4 2, repT t4 1, repT t4 3] i j +
             gramFlux t4 r ![repT t4 0, repT t4 3, repT t4 1, repT t4 2] i j)) :=
          Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun t4 _ => ?_
          simp only [map_add, Finset.sum_add_distrib]
          change div2 (nextT q) (gramFlux t4 r (repT t4)) +
              div2 (nextT q) (gramFlux t4 r ![repT t4 0, repT t4 2, repT t4 1, repT t4 3]) +
              div2 (nextT q) (gramFlux t4 r ![repT t4 0, repT t4 3, repT t4 1, repT t4 2]) = _
          rw [div2_gramFlux, div2_gramFlux, div2_gramFlux]
  rw [hdiv2, div_flux1Psi2, F_Psi2, add_comm]

private lemma single_zero_eq_smul_valueRowT (s : Slot2 n) (g : RingX n q) :
    Finsupp.single (s, (0 : MI n)) g = g • valueRowT q s := by
  rw [valueRowT, Finsupp.smul_single, smul_eq_mul, mul_one]

private lemma flux1Psi2_cleared {c : RingX n q} (hc : c ∈ idealPsi2 n q) (r : Fin q) (i : Fin n) :
    c • flux1Psi2 n q r i ∈ equationsT (F_Psi2 n q) := by
  unfold flux1Psi2
  rw [Finset.smul_sum]
  refine (equationsT (F_Psi2 n q)).sum_mem fun t2 _ => ?_
  rw [smul_add]
  refine (equationsT (F_Psi2 n q)).add_mem ?_ ?_
  · split_ifs
    · rw [single_zero_eq_smul_valueRowT, smul_comm]
      exact (equationsT (F_Psi2 n q)).smul_mem _ (hc (.inl t2))
    · simp
  · split_ifs
    · rw [single_zero_eq_smul_valueRowT, smul_comm]
      exact (equationsT (F_Psi2 n q)).smul_mem _ (hc (.inl t2))
    · simp

private lemma gramFlux_cleared {c : RingX n q} (hc : c ∈ idealPsi2 n q)
    (t4 : SymSlotP n 4) (r : Fin q) (J : Fin 4 → Fin n) (i j : Fin n) :
    c • gramFlux t4 r J i j ∈ equationsT (F_Psi2 n q) := by
  unfold gramFlux
  rw [smul_add]
  refine (equationsT (F_Psi2 n q)).add_mem ?_ ?_
  · split_ifs
    · rw [single_zero_eq_smul_valueRowT, smul_comm]
      exact (equationsT (F_Psi2 n q)).smul_mem _ (hc (.inr t4))
    · simp
  · split_ifs
    · rw [single_zero_eq_smul_valueRowT, smul_comm]
      exact (equationsT (F_Psi2 n q)).smul_mem _ (hc (.inr t4))
    · simp

private lemma flux2Psi2_cleared {c : RingX n q} (hc : c ∈ idealPsi2 n q)
    (r : Fin q) (i j : Fin n) :
    c • flux2Psi2 n q r i j ∈ equationsT (F_Psi2 n q) := by
  unfold flux2Psi2
  rw [smul_comm]
  refine (equationsT (F_Psi2 n q)).smul_mem _ ?_
  rw [Finset.smul_sum]
  refine (equationsT (F_Psi2 n q)).sum_mem fun t4 _ => ?_
  rw [smul_add, smul_add]
  exact (equationsT (F_Psi2 n q)).add_mem
    ((equationsT (F_Psi2 n q)).add_mem (gramFlux_cleared hc t4 r _ i j)
      (gramFlux_cleared hc t4 r _ i j))
    (gramFlux_cleared hc t4 r _ i j)

/-- **Second-Order Principal Hessian Symbol Extraction** for Gromov Items 73–74:
from `b ^ a * f ^ (m + 1) ∈ idealPsi2 n q`, extract the pure second-order Hessian symbol
`(b ^ (a + 3) * f ^ m) • symb2 (rationalTotal q) (flux2Psi2 n q r) f ∈ equationsT (F_Psi2 n q)`
using `Engine.symb2_power_step`. -/
theorem psi2_second_order_symbol_skip (b f : RingX n q) (a m : ℕ)
    (h : b ^ a * f ^ (m + 1) ∈ idealPsi2 n q) (r : Fin q) :
    (b ^ (a + 3) * f ^ m) • symb2 (rationalTotal q) (flux2Psi2 n q r) f ∈
      equationsT (F_Psi2 n q) := by
  refine symb2_power_step (equationsT (F_Psi2 n q)) (rationalTotal q) (nextT q)
    (nextT_product q) (equationsT_closed (F_Psi2 n q)) (flux2Psi2 n q r) (flux1Psi2 n q r)
    ?_ b f a m
    (fun i j => flux2Psi2_cleared h r i j)
    (fun i => flux1Psi2_cleared h r i)
  rw [← F_Psi2_eq_div2_add_div r]
  exact wordT_mem (F_Psi2 n q) r []

/-- Second-order stacked predicate: rows of `A` on `valueRowT q` lie in the span of the
second-order Hessian symbols `symb2 (rationalTotal q) (flux2Psi2 n q r) f` modulo `equationsT`. -/
def Stacked2Psi2 (f : RingX n q) (A : Matrix (Slot2 n) (Slot2 n) (RingX n q)) : Prop :=
  ∀ s : Slot2 n, ∃ d : Fin q → RingX n q,
    Gromov.rows A (valueRowT q) s -
      ∑ r : Fin q, d r • symb2 (rationalTotal q) (flux2Psi2 n q r) f ∈
        equationsT (F_Psi2 n q)

/-- **Second-Order Algebraic Power Skip** for Gromov Items 73–74:
if `A` stacks the second-order Hessian symbols along `f` and `A.det ^ a * f ^ m ∈ idealPsi2 n q`,
then `A.det ^ (a + 4 * m) ∈ idealPsi2 n q` (without localization or division). -/
theorem psi2_power_skip (f : RingX n q) (A : Matrix (Slot2 n) (Slot2 n) (RingX n q))
    (hstack : Stacked2Psi2 f A) (m a : ℕ) (h : A.det ^ a * f ^ m ∈ idealPsi2 n q) :
    A.det ^ (a + 4 * m) ∈ idealPsi2 n q := by
  induction m generalizing a with
  | zero => simpa using h
  | succ r ih =>
    have hstep : Clears (equationsT (F_Psi2 n q)) (Gromov.rows A (valueRowT q))
        (A.det ^ (a + 3) * f ^ r) := by
      intro s
      obtain ⟨d, hs⟩ := hstack s
      have hsum : (A.det ^ (a + 3) * f ^ r) •
          (∑ k : Fin q, d k • symb2 (rationalTotal q) (flux2Psi2 n q k) f) ∈
            equationsT (F_Psi2 n q) := by
        rw [Finset.smul_sum]
        refine (equationsT (F_Psi2 n q)).sum_mem fun k _ => ?_
        rw [smul_comm]
        exact (equationsT (F_Psi2 n q)).smul_mem _ (psi2_second_order_symbol_skip A.det f a r h k)
      have htmp := (equationsT (F_Psi2 n q)).smul_mem (A.det ^ (a + 3) * f ^ r) hs
      rw [smul_sub] at htmp
      exact ((equationsT (F_Psi2 n q)).sub_mem_iff_left hsum).mp htmp
    have hnext : Clears (equationsT (F_Psi2 n q)) (valueRowT q)
        (A.det * (A.det ^ (a + 3) * f ^ r)) :=
      clear_adjugate A (valueRowT q) (equationsT (F_Psi2 n q)) _ hstep
    have hnext' : A.det ^ (a + 4) * f ^ r ∈ idealPsi2 n q := by
      change Clears (equationsT (F_Psi2 n q)) (valueRowT q) (A.det ^ (a + 4) * f ^ r)
      have heq : A.det * (A.det ^ (a + 3) * f ^ r) = A.det ^ (a + 4) * f ^ r := by
        rw [show a + 4 = (a + 3) + 1 by omega, pow_succ']; ring
      rwa [← heq]
    have hexp : a + 4 * (r + 1) = (a + 4) + 4 * r := by omega
    rw [hexp]
    exact ih (a + 4) hnext'

/-- Pure minor-power skip corollary: `f ^ m ∈ idealPsi2 n q` and `Stacked2Psi2 f A` imply
`A.det ^ (4 * m) ∈ idealPsi2 n q`. -/
theorem psi2_minor_power_skip (f : RingX n q) (A : Matrix (Slot2 n) (Slot2 n) (RingX n q))
    (hstack : Stacked2Psi2 f A) (m : ℕ) (hf : f ^ m ∈ idealPsi2 n q) :
    A.det ^ (4 * m) ∈ idealPsi2 n q := by
  have h : A.det ^ 0 * f ^ m ∈ idealPsi2 n q := by rwa [pow_zero, one_mul]
  simpa only [zero_add] using psi2_power_skip f A hstack m 0 h

end SecondOrderSkip

section GlobalOpenness

variable {n q : ℕ}

/-- **Global Strong Whitney Openness from Regular Cover** for Gromov Items 73–74:
any multiplier `b ∈ idealPsi2 n q` with a finite regular codimension-`(n + 1)` cover
`Curved.Poly.Cover S G b` compiles to a global strong Whitney open-dense set `U ⊆ C^∞(ℝ^n, ℝ^q)`
on which `Ψ₂(f) = (g(f), K⁺(f))` is uniformly compactly open on EVERY compact pair `K ⊆ interior L`. -/
theorem higher_isometric_global_openness_of_cover
    {S : Finset (Index n q)} {G : Finset (RingX n q)} {b : RingX n q}
    (hne : S.Nonempty) (hb_mem : b ∈ idealPsi2 n q)
    (hcov : Gromov.Curved.Poly.Cover S G b) :
    ∃ (d : ℕ) (M : GenMachine (psi2Op n q) d) (U : Set (R n → R q)),
      StrongGeneric n q U ∧
      ∀ X ∈ U,
        (∀ x : R n, jet d X x ∈ M.domain) ∧
        ∀ K L : Set (R n), IsCompact K → IsCompact L → K ⊆ interior L →
          UniformCompactOpen (Psi2 (n := n) (q := q)) ValidTarget2 X K L := by
  obtain ⟨d, M, hd_w, hdom⟩ := higher_isometric_machine_of_multiplier hb_mem
  let U : Set (R n → R q) := {X | ContDiff ℝ ∞ X ∧ ∀ x : R n, denom b d (jet d X x) ≠ 0}
  refine ⟨d, M, U, strongGeneric_of_cover hne hcov hd_w, ?_⟩
  intro X ⟨hsm, hclear⟩
  have hdom_all : ∀ x : R n, jet d X x ∈ M.domain := fun x => by
    rw [hdom]; exact hclear x
  refine ⟨hdom_all, fun K L hK hL hKL => ?_⟩
  exact uniformCompactOpen_of_machine M hK hL hKL (fun x _ => Reg.of_global hsm)
    (fun x _ => hdom_all x)

end GlobalOpenness

end HigherOrderPDE.HigherIsometric
end
