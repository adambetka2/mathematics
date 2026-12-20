module

public import ym_mass_gap.torus.box
public import ym_mass_gap.quantum_rigidity.stress_far

/-!
Normalized slab powers for stress-innovation.md §4. A single positive
eigenfunction and eigenvalue serve all marked interval lengths. The
Perron normalization cancels in both conditional densities.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option linter.unusedSectionVars false
open MeasureTheory Real Gromov.Quantum.ThermalScale
namespace YMMassGap.StressTransfer
open RigidityStep StressKernel Torus

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {F : ℕ → X → X → ℝ}

structure Transfer (μ : Measure X) (F : ℕ → X → X → ℝ) where
  glue : Gluing μ F
  ψ : X → ℝ
  r : ℝ
  pos : 0 < r
  level : ∀ t, 0 < t → Level μ (F t) ψ (r^t)

def build [Nonempty X] (g : Gluing μ F) : Transfer μ F :=
  let v := g.levels
  ⟨g,v.choose,v.choose_spec.choose,v.choose_spec.choose_spec.1,v.choose_spec.choose_spec.2⟩

namespace Transfer
variable (L : Transfer μ F)

def power (t : ℕ) (x y : X) := F t x y / L.r^t

theorem glued : Gluing μ L.power := by
  refine ⟨fun t ht => (L.glue.cont t ht).div_const _, fun t ht x y =>
    div_pos (L.glue.pos t ht x y) (pow_pos L.pos t), ?_, ?_⟩
  · intro t ht x y
    rw [power, power, L.glue.sym t ht]
  · intro s t hs ht x
    funext y
    unfold power
    rw [L.glue.join s t hs ht, pow_add]
    unfold act
    simp_rw [div_mul_div_comm, integral_div, mul_comm (L.r^t)]

theorem eigen {s : ℕ} (p : 0 < s) (x : X) :
    (∫ z, L.power s x z * L.ψ z ∂μ) = L.ψ x := by
  have e := congrFun (L.level s p).eig x
  change (∫ z, F s x z * L.ψ z ∂μ) = L.r^s * L.ψ x at e
  simp_rw [power, div_mul_eq_mul_div, integral_div, e]
  exact mul_div_cancel_left₀ _ (pow_pos L.pos _).ne'

theorem compose {s t : ℕ} (p : 0 < s) (q : 0 < t) (x y : X) :
    (∫ z, L.power s x z * L.power t z y ∂μ) = L.power (s+t) x y := by
  rw [L.glued.join s t p q]
  unfold act
  apply integral_congr_ae
  filter_upwards with z
  rw [L.glued.sym t q z y, mul_comm]

def bridge {s T : ℕ} (p : 0 < s) (q : s < T) : Bridge μ where
  A a := L.power s a.1 a.2
  B a := L.power (T-s) a.1 a.2
  C a := L.power T a.1 a.2
  D a := L.power (2*T-s) a.1 a.2
  E x := L.power (2*T) x x
  ψ := L.ψ
  ca := L.glued.cont s p
  cb := L.glued.cont _ (by omega)
  cc := L.glued.cont _ (by omega)
  cd := L.glued.cont _ (by omega)
  ce := (L.glued.cont (2*T) (by omega)).comp (continuous_id.prodMk continuous_id)
  cp := (L.level s p).state.cont
  pa a := L.glued.pos _ p _ _
  pb a := L.glued.pos _ (by omega) _ _
  pc a := L.glued.pos _ (by omega) _ _
  pd a := L.glued.pos _ (by omega) _ _
  pe x := L.glued.pos _ (by omega) _ _
  pp := (L.level s p).state.pos
  sym := L.glued.sym s p
  perron := L.eigen p
  join x y := by
    simpa only [Nat.add_sub_of_le q.le] using L.compose p (by omega : 0 < T-s) x y
  long x z := by
    simp_rw [L.glued.sym (T-s) (by omega) z]
    rw [L.compose (by omega : 0 < T) (by omega : 0 < T-s), show T+(T-s) = 2*T-s by omega]
  close x := by
    have e := L.compose (by omega : 0 < T) (by omega : 0 < T) x x
    simpa only [L.glued.sym T (by omega) x, ← sq, ← two_mul] using e

variable {s T : ℕ} (p : 0 < s) (q : s < T)

theorem full (x y z : X) : (L.bridge p q).full x y z =
    F s x z * F (T-s) z y / F T x y := by
  change L.power s x z * L.power (T-s) z y / L.power T x y = _
  unfold power
  rw [div_mul_div_comm, ← pow_add, Nat.add_sub_of_le q.le, div_div_div_cancel_right₀]
  exact (pow_pos L.pos _).ne'

theorem near (x z : X) : (L.bridge p q).near x z =
    F s x z * F (2*T-s) x z / F (2*T) x x := by
  change L.power s x z * L.power (2*T-s) x z / L.power (2*T) x x = _
  unfold power
  rw [div_mul_div_comm, ← pow_add, Nat.add_sub_of_le (by omega : s ≤ 2*T),
    div_div_div_cancel_right₀]
  exact (pow_pos L.pos _).ne'

theorem trace_eq : (L.bridge p q).Z = hs μ (L.power T) := by
  unfold Bridge.Z hs dot
  simp_rw [← (L.bridge p q).close, sq]
  rfl

theorem short_eq : (L.bridge p q).short = hs μ (L.power (T-s)) := by
  let B := (L.bridge p q).B
  have c : Continuous (fun t => B t ^ 2) := (L.bridge p q).cb.pow 2
  unfold Bridge.short
  rw [integral_prod (fun t => B t ^ 2) (c.integrable_of_hasCompactSupport (.of_compactSpace _))]
  simp only [sq]
  rfl

theorem scale (n : ℕ) : hs μ (L.power n) = hs μ (F n) / (L.r^n)^2 := by
  unfold hs dot power
  simp_rw [div_mul_div_comm, integral_div, sq]

end Transfer

/-- This loss uses only unscaled slab kernels. U x z is the mark averaged
inside the first s links with both interval endpoints fixed. -/
def cost (μ : Measure X) (F : ℕ → X → X → ℝ) (s T : ℕ) (U : X → X → ℂ) :=
  (∫ x, ∫ y, F T x y ^ 2 *
    ‖(∫ z, (F s x z * F (T-s) z y / F T x y) • U x z ∂μ) -
      (∫ z, (F s x z * F (2*T-s) x z / F (2*T) x x) • U x z ∂μ)‖^2 ∂μ ∂μ) /
    hs μ (F T)

namespace Transfer
variable (L : Transfer μ F) {s T : ℕ} (p : 0 < s) (q : s < T)

theorem loss_eq (U : X → X → ℂ) :
    (L.bridge p q).loss U = cost μ F s T U := by
  unfold Bridge.loss Bridge.both Bridge.onePin cost
  simp_rw [L.full p q, L.near p q, L.trace_eq p q, L.scale,
    show ∀ x y, (L.bridge p q).C (x,y) = F T x y / L.r^T from fun _ _ => rfl,
    div_pow, div_mul_eq_mul_div, integral_div]
  exact div_div_div_cancel_right₀ (pow_pos (pow_pos L.pos _) _).ne' _ _

end Transfer
end YMMassGap.StressTransfer
