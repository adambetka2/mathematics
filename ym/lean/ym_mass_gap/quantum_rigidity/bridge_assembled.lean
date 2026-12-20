module

public import ym_mass_gap.quantum_rigidity.bridge_path
public import ym_mass_gap.quantum_rigidity.bridge_split

/-! The finite shortening theorem in stress-shortening.md (1).
The only estimate on the chosen lengths is the norm of the single
envelope. Path integration supplies all remaining bridge identities. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false
open MeasureTheory Real Finset Gromov.Quantum.ThermalScale
namespace YMMassGap.BridgeAssembled
open Shift Shift.Sheet BridgeProduct BridgePath BridgeTail StressTransfer

variable {X : Type} [TopologicalSpace X] [CompactSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure] [Nonempty X]
    {F : ℕ → X → X → ℝ} (L : Transfer μ F)

def kernel (t : ℕ) (z : X × X) := L.power t z.1 z.2

def cost (m u : ℕ) (δ : ℝ) :=
  ∫ z, BridgeLoss.adverse (kernel L m) (kernel L (m-u)) δ z ∂μ.prod μ

theorem finite {m u : ℕ} (hm : u < m) (δ : ℝ) :
    Integrable (BridgeLoss.adverse (kernel L m) (kernel L (m-u)) δ) (μ.prod μ) := by
  have a : Continuous (kernel L m) := L.glued.cont m (by omega)
  have b : Continuous (kernel L (m-u)) := L.glued.cont _ (by omega)
  have h := (ci (μ := μ.prod μ) (a.pow 2)).indicator
    (measurableSet_lt b.measurable (a.measurable.const_mul (1-δ)))
  refine h.congr ?_
  filter_upwards with z
  simp [Set.indicator, BridgeLoss.adverse]

theorem assembled {n j m u : ℕ} (t : Fin (n+1) → ℕ)
    (ht : ∀ i, u < t i) (total : ∑ i, t i = m) {δ C : ℝ}
    (hd : 0 < δ) (hj : j = ⌈(↑(n+1:ℕ):ℝ)*δ/4⌉₊) (pj : 0 < j)
    (norm : ∀ i, size μ (envelope δ
      (slab L (t i) (by have := ht i; omega))
      (slab L (t i-u) (by have := ht i; omega))) ≤ C^2) :
    cost L m u δ ≤ (4/δ * (n+1).choose j * C^j)^2 := by
  have p (i) : 0 < t i := by have := ht i; omega
  have q (i) : 0 < t i-u := by have := ht i; omega
  have hm : u < m := (ht 0).trans_le ((single_le_sum
    (f := t) (fun _ _ => Nat.zero_le _) (mem_univ 0)).trans_eq total)
  let A := fun i => slab L (t i) (p i)
  let B := fun i => slab L (t i-u) (q i)
  let D := fun i => envelope δ (A i) (B i)
  let W := fun S => chain μ n (BridgePath.select A D S)
  have a (i) (z : X × X) : 0 ≤ A i z := (L.glued.pos _ (p i) _ _).le
  have b (i) (z : X × X) : 0 ≤ B i z := (L.glued.pos _ (q i) _ _).le
  have d (i) (z : X × X) : 0 ≤ D i z :=
    mul_nonneg (by positivity : 0 ≤ 2/δ) (abs_nonneg _)
  apply BridgeTail.tail (kernel L m) (kernel L (m-u)) (fun S z => W S z) hd (finite L hm δ)
  · intro S _
    exact ci ((W S).continuous.pow 2)
  · intro S h
    have e : size μ (W S) ≤ (C^j)^2 :=
      prescribed pj (mem_powersetCard.mp h).2 A D (fun i => ordinary L (p i)) norm
    simpa only [size,scalar,dot,sq] using e
  · intro z
    exact (L.glued.pos m (by omega) _ _).le
  intro z hz
  have r := chain_count (μ := μ) A B D a b d hd.le hj
    (fun i => marked hd (A i) (B i)) z.1 z.2
  have e (i) : chain μ n (BridgePath.single A B i) (z.1,z.2) = kernel L (m-u) z := by
    simpa only [total,kernel] using shorten L t ht i z.1 z.2
  have f : chain μ n A (z.1,z.2) = kernel L m z := by
    simpa only [total,kernel] using BridgePath.compose L n t p z.1 z.2
  simp_rw [e, f, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at r
  have k : 0 < (↑(n+1:ℕ):ℝ) := by positivity
  apply le_of_mul_le_mul_left _ k
  change _ ≤ _ * ∑ S ∈ lists (n+1) j, chain μ n (BridgePath.select A D S) (z.1,z.2)
  linarith only [r, mul_lt_mul_of_pos_left hz k]

theorem split_bound {m k u : ℕ} (hk : 0 < k) (hu : 0 < u) (hb : 4*u ≤ m/k)
    {δ C : ℝ} (hd : 0 < δ)
    (norm : ∀ t, m/k ≤ t → t ≤ m/k+1 → ∀ (p : 0 < t) (q : 0 < t-u),
      size μ (envelope δ (slab L t p) (slab L (t-u) q)) ≤ C^2) :
    cost L m u δ ≤ (4/δ * k.choose ⌈(k:ℝ)*δ/4⌉₊ * C^⌈(k:ℝ)*δ/4⌉₊)^2 := by
  obtain ⟨t,total,h⟩ := BridgeSplit.partition m hk
  cases k with
  | zero => omega
  | succ n =>
    have p (i) : u < t i := by have a := (h i).1; omega
    exact assembled L t p total hd rfl (BridgeSplit.ceil_pos hk hd)
      (fun i => norm _ (h i).1 (h i).2 _ _)

theorem spectral_bound {m k u : ℕ} (hk : 0 < k) (hu : 0 < u) (hb : 4*u ≤ m/k)
    {δ Z : ℝ} (hd : 0 < δ) {ι : Type*} (lam : ι → ℝ)
    (spec : ∀ i, lam i ∈ Set.Icc (0:ℝ) 1) (trace : HasSum (fun i => lam i ^ (m/k)) Z)
    (diff : ∀ t, m/k ≤ t → t ≤ m/k+1 → ∀ (p : 0 < t) (q : 0 < t-u),
      HasSum (fun i => (lam i ^ (t-u) - lam i ^ t)^2)
        (size μ (slab L (t-u) q - slab L t p))) :
    cost L m u δ ≤ (4/δ * k.choose ⌈(k:ℝ)*δ/4⌉₊ *
      (8*u*√Z/(δ*((m/k:ℕ):ℝ)))^⌈(k:ℝ)*δ/4⌉₊)^2 := by
  apply split_bound L hk hu hb hd
  intro t p q a b
  exact spectral lam spec hu hb p hd _ _ trace (diff t p q a b)

end YMMassGap.BridgeAssembled
