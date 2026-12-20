module

public import ym_mass_gap.quantum_rigidity.bridge_assembled
public import ym_mass_gap.quantum_rigidity.bridge_second
public import ym_mass_gap.quantum_rigidity.stress_wilson

/-!
For the shortening u = 2s used in equation (2), a spectral expansion
can be avoided completely. Squared differences are second differences
of the even trace. Contraction makes these second differences decreasing.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option linter.unusedSectionVars false
open MeasureTheory Real Gromov.Quantum.ThermalScale
namespace YMMassGap.BridgeInteger
open Shift Shift.Sheet BridgeProduct BridgeSecond StressTransfer RigidityStep
variable {X : Type} [TopologicalSpace X] [CompactSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure] [Nonempty X]
    {F : ℕ → X → X → ℝ} (L : Transfer μ F)

def H (n : ℕ) := hs μ (L.power n)

theorem product {m n : ℕ} (p : 0 < m) (q : 0 < n) :
    glue μ (slab L m p) (slab L n q) = slab L (m+n) (by omega) := by
  ext ⟨x,y⟩
  exact L.compose p q x y

theorem size_slab {m : ℕ} (p : 0 < m) : size μ (slab L m p) = H L m :=
  size_eq μ _

theorem decrease (i j : ℕ) (p : 1 ≤ i) (h : i ≤ j) : H L j ≤ H L i := by
  rcases h.eq_or_lt with e|e
  · rw [e]
  have r := (ordinary L (show 0 < j-i by omega) (slab L i p)).1
  rwa [product, size_slab, size_slab, Nat.add_sub_of_le e.le] at r

theorem polar (A B : Sheet X) :
    size μ (A-B) = size μ A - 2*scalar μ A B + size μ B := by
  unfold size scalar dot
  erw [← integral_const_mul, ← integral_sub (ci (A.continuous.mul A.continuous))
    ((ci (A.continuous.mul B.continuous)).const_mul _),
    ← integral_add ((ci (A.continuous.mul A.continuous)).sub
      ((ci (A.continuous.mul B.continuous)).const_mul _)) (ci (B.continuous.mul B.continuous))]
  apply integral_congr_ae
  filter_upwards with z
  simp only [sub_apply,Pi.sub_apply,Pi.mul_apply]
  ring

theorem second {v i : ℕ} (p : 0 < i) (q : 0 < v) :
    size μ (slab L i p - slab L (i+2*v) (by omega)) = D (H L) v i := by
  have sym : flip (slab L v q) = slab L v q := by
    ext ⟨x,y⟩
    exact L.glued.sym _ q y x
  have e := right_adjoint μ (slab L i p) (slab L v q) (slab L (i+v) (by omega))
  simp only [sym, product, show i+v+v = i+2*v by omega] at e
  rw [polar, ← e, ← show size μ (slab L (i+v) (by omega)) =
    scalar μ (slab L (i+v) (by omega)) (slab L (i+v) (by omega)) from rfl,
    size_slab,size_slab,size_slab]
  rfl

theorem sub_glue (A B C : Sheet X) : glue μ (A-B) C = glue μ A C - glue μ B C := by
  ext ⟨x,y⟩
  have g (D : Sheet X) : Integrable (fun z => D (x,z) * C (z,y)) μ :=
    ci ((D.continuous.comp (continuous_const.prodMk continuous_id)).mul
      (C.continuous.comp (continuous_id.prodMk continuous_const)))
  simp only [sub_apply,glue_apply,sub_mul,integral_sub (g A) (g B)]

theorem second_decrease {v : ℕ} (hv : 0 < v) (i j : ℕ) (p : 1 ≤ i) (h : i ≤ j) :
    D (H L) v j ≤ D (H L) v i := by
  rcases h.eq_or_lt with e|e
  · rw [e]
  have r := (ordinary L (show 0 < j-i by omega)
    (slab L i p - slab L (i+2*v) (by omega))).1
  simp only [sub_glue, product, show i+2*v+(j-i) = j+2*v by omega,
    Nat.add_sub_of_le e.le] at r
  rwa [second L (show 0 < j by omega) hv, second L p hv] at r

theorem difference {v b t : ℕ} (hv : 0 < v) (hb : 8*v ≤ b) (ht : b ≤ t)
    (p : 0 < t) (q : 0 < t-2*v) :
    size μ (slab L (t-2*v) q - slab L t p) ≤ (4*(2*(v:ℝ))/b)^2 * H L (b/2) := by
  have hn (i : ℕ) (h : 1 ≤ i) : 0 ≤ H L i :=
    (size_nonneg μ (slab L i h)).trans_eq (size_slab L h)
  have dn (i : ℕ) (h : 1 ≤ i) : 0 ≤ D (H L) v i :=
    (size_nonneg μ _).trans_eq (second L h hv)
  have r := BridgeSecond.bound (H L) hv hb ht hn (decrease L) dn (second_decrease L hv)
  rw [← second L q hv] at r
  simpa only [Nat.sub_add_cancel (by omega : 2*v ≤ t)] using r

theorem shortening {m k v : ℕ} (hk : 0 < k) (hv : 0 < v) (hb : 8*v ≤ m/k)
    {δ : ℝ} (hd : 0 < δ) :
    BridgeAssembled.cost L m (2*v) δ ≤ (4/δ * k.choose ⌈(k:ℝ)*δ/4⌉₊ *
      (8*(2*(v:ℝ))*√(H L (m/k/2))/(δ*((m/k:ℕ):ℝ)))^⌈(k:ℝ)*δ/4⌉₊)^2 := by
  apply BridgeAssembled.split_bound L hk (by omega) (by omega) hd
  intro t ht _ p q
  rw [envelope_size]
  apply (mul_le_mul_of_nonneg_left (difference L hv hb ht p q) (sq_nonneg _)).trans_eq
  have a : 0 < m/k := by omega
  have b : 0 ≤ H L (m/k/2) :=
    (size_nonneg μ _).trans_eq (size_slab L (by omega : 0 < m/k/2))
  rw [div_pow (8*(2*(v:ℝ))*√(H L (m/k/2))), mul_pow (8*(2*(v:ℝ))), Real.sq_sqrt b]
  field_simp
  ring

/-- The actual normalized Wilson law. If b = m/k is odd the trace
uses the previous even length. Neither the mark nor the thermal trace
is assumed to obey any uniform estimate here. -/
theorem wilson_tail {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (ν : Measure G) [IsProbabilityMeasure ν] [ν.IsInvInvariant] [ν.IsOpenPosMeasure]
    (A : Torus.Action G) {V : Type} [Fintype V] (d : Fin 3 → V → V)
    {m k s : ℕ} (hk : 0 < k) (hs : 0 < s) (hb : 8*s ≤ m/k)
    {δ : ℝ} (hd : 0 < δ) :
    let W := wilson ν A d
    let r := m/k/2
    let Z := Torus.part A ν (Torus.cyl d (2*r)) / (W.r^r)^2
    BridgeAssembled.cost W m (2*s) δ ≤ (4/δ * k.choose ⌈(k:ℝ)*δ/4⌉₊ *
      (8*(2*(s:ℝ))*√Z/(δ*((m/k:ℕ):ℝ)))^⌈(k:ℝ)*δ/4⌉₊)^2 := by
  have a := shortening (wilson ν A d) hk hs hb hd
  unfold H at a
  rw [StressTransfer.partition ν A d (by omega : 0 < m/k/2)] at a
  exact a

end YMMassGap.BridgeInteger
