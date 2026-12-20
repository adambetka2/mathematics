module

public import ym_mass_gap.quantum_rigidity.stress_transfer
public import ym_mass_gap.shift.algebra
public import ym_mass_gap.quantum_rigidity.bridge_tail

/-!
Product estimates in stress-shortening.md §1. A continuous envelope of
the marked factor suffices. The two sides of a marked location may
contain arbitrarily many ordinary contractions.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
open MeasureTheory Real Finset Gromov.Quantum.ThermalScale
namespace YMMassGap.BridgeProduct
open Shift Shift.Sheet RigidityStep StressTransfer
variable {X : Type} [TopologicalSpace X] [CompactSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure] [Nonempty X]

theorem rows (A B : Sheet X) :
    size μ (glue μ A B) = ∫ x, weight μ (entry (flip B)) (entry A x) ∂μ := by
  rw [size_eq]
  unfold hs dot weight
  apply integral_congr_ae
  filter_upwards with x
  apply integral_congr_ae
  filter_upwards with y
  rw [sq, show entry (glue μ A B) x y = dot μ (entry (flip B) y) (entry A x) from
    swap (entry A x) (entry (flip B) y)]

theorem submul (A B : Sheet X) :
    size μ (glue μ A B) ≤ size μ A * size μ B := by
  rw [← flip_size μ B, size_eq, size_eq, size_eq]
  unfold hs
  rw [← integral_mul_const]
  apply integral_mono (ci (hs_cont (glue μ A B).continuous))
    ((ci (hs_cont A.continuous)).mul_const _)
  intro x
  dsimp only
  rw [← integral_const_mul]
  have h := (glue μ A B).continuous.comp
    (continuous_const (y := x) |>.prodMk (continuous_id (X := X)))
  unfold dot
  apply integral_mono (ci (h.mul h)) ((ci (hs_cont (flip B).continuous)).const_mul _)
  intro y
  change dot μ (entry A x) (entry (flip B) y) * dot μ (entry A x) (entry (flip B) y) ≤
    dot μ (entry A x) (entry A x) * dot μ (entry (flip B) y) (entry (flip B) y)
  rw [← sq]
  exact schwarz (μ := μ) (u := entry A x) (v := entry (flip B) y)
    (A.continuous.comp (continuous_const.prodMk continuous_id))
    ((flip B).continuous.comp (continuous_const.prodMk continuous_id))

def Contract (μ : Measure X) [IsProbabilityMeasure μ] (A : Sheet X) : Prop :=
  ∀ B : Sheet X, size μ (glue μ B A) ≤ size μ B ∧ size μ (glue μ A B) ≤ size μ B

theorem contract_mul {A B : Sheet X} (a : Contract μ A) (b : Contract μ B) :
    Contract μ (glue μ A B) := by
  intro D
  rw [← glue_assoc, glue_assoc μ A B D]
  exact ⟨(b _).1.trans (a _).1, (a _).2.trans (b _).2⟩

variable {F : ℕ → X → X → ℝ} (L : Transfer μ F)

def slab (n : ℕ) (h : 0 < n) : Sheet X := ⟨_, L.glued.cont n h⟩

theorem ordinary {n : ℕ} (h : 0 < n) : Contract μ (slab L n h) := by
  let A := slab L n h
  have sym : flip A = A := by
    ext ⟨x,y⟩
    exact L.glued.sym n h y x
  have level : Level μ (entry A) L.ψ 1 :=
    ⟨A.continuous,L.glued.pos n h,L.glued.sym n h,(L.level n h).state,one_pos,
      by rw [one_smul]; exact funext (L.eigen h)⟩
  have right (B : Sheet X) : size μ (glue μ B A) ≤ size μ B := by
    rw [size_eq, size_eq]
    unfold hs
    apply integral_mono (ci (hs_cont (glue μ B A).continuous)) (ci (hs_cont B.continuous))
    intro x
    have e : entry (glue μ B A) x = act μ (entry A) (entry B x) := by
      funext y
      change dot μ (entry B x) (entry (flip A) y) = dot μ (entry A y) (entry B x)
      rw [sym, swap]
    have a := level.upper (u := entry B x) (B.continuous.comp (continuous_const.prodMk continuous_id))
    rw [weight_act, one_pow, one_mul, ← e] at a
    exact a
  intro B
  refine ⟨right B, ?_⟩
  change size μ (glue μ A B) ≤ _
  rw [← flip_size, flip_glue, sym]
  exact (right _).trans_eq (flip_size μ B)

def Bound (μ : Measure X) [IsProbabilityMeasure μ] (C : ℝ) (n : ℕ) (A : Sheet X) :=
  if n = 0 then Contract μ A else size μ A ≤ (C^n)^2

theorem combine {A B : Sheet X} {n m : ℕ} {C : ℝ}
    (a : Bound μ C n A) (b : Bound μ C m B) :
    Bound μ C (n+m) (glue μ A B) := by
  by_cases hn : n = 0
  · subst n
    simp only [Bound, ↓reduceIte, zero_add] at a b ⊢
    split at b <;> rename_i h
    · rw [ite_eq_left h]
      exact contract_mul a b
    rw [ite_eq_right h]
    exact (a B).2.trans b
  by_cases hm : m = 0
  · subst m
    simp only [Bound, hn, ↓reduceIte, add_zero] at a b ⊢
    exact (b A).1.trans a
  simp only [Bound, hn, hm, show n+m ≠ 0 by omega, ↓reduceIte, pow_add, mul_pow] at a b ⊢
  exact (submul A B).trans (mul_le_mul a b (size_nonneg μ B) (sq_nonneg _))

def chain (μ : Measure X) [IsProbabilityMeasure μ] :
    (n : ℕ) → (Fin (n+1) → Sheet X) → Sheet X
  | 0, A => A 0
  | n+1, A => glue μ (A 0) (chain μ n (Fin.tail A))

theorem product (n : ℕ) (A : Fin (n+1) → Sheet X) (c : Fin (n+1) → ℕ) {C : ℝ}
    (h : ∀ i, Bound μ C (c i) (A i)) :
    Bound μ C (∑ i, c i) (chain μ n A) := by
  induction n with
  | zero => simpa [chain] using h 0
  | succ n ih =>
    rw [chain, Fin.sum_univ_succ]
    exact combine (h 0) (ih (Fin.tail A) (fun i => c i.succ) (fun i => h i.succ))

theorem prescribed {n j : ℕ} (hj : 0 < j) {S : Finset (Fin (n+1))} (card : S.card = j)
    (A B : Fin (n+1) → Sheet X) {C : ℝ}
    (a : ∀ i, Contract μ (A i)) (b : ∀ i, size μ (B i) ≤ C^2) :
    size μ (chain μ n (fun i => if i ∈ S then B i else A i)) ≤ (C^j)^2 := by
  have e := product (μ := μ) n (fun i => if i ∈ S then B i else A i)
    (fun i => if i ∈ S then 1 else 0) (C := C) (by
      intro i
      by_cases h : i ∈ S
      · simpa [Bound,h] using b i
      simpa [Bound,h] using a i)
  simpa [Bound,card,hj.ne'] using e

def envelope (δ : ℝ) (A B : Sheet X) : Sheet X :=
  ⟨fun z => 2/δ * |B z - A z|, continuous_const.mul (B.continuous.sub A.continuous).abs⟩

theorem marked {δ : ℝ} (hd : 0 < δ) (A B : Sheet X) (z : X × X)
    (h : B z < (1-δ/2)*A z) : A z ≤ envelope δ A B z := by
  change _ ≤ 2/δ * |B z - A z|
  rw [div_mul_eq_mul_div, le_div_iff₀ hd]
  linarith only [h,neg_le_abs (B z - A z)]

theorem envelope_size (δ : ℝ) (A B : Sheet X) :
    size μ (envelope δ A B) = (2/δ)^2 * size μ (B-A) := by
  unfold size scalar dot
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  change (2/δ * |B z - A z|) * (2/δ * |B z - A z|) = (2/δ)^2 * ((B z-A z)*(B z-A z))
  rw [← sq, mul_pow, sq_abs, sq (B z-A z)]

theorem spectral {ι : Type*} (lam : ι → ℝ)
    (spec : ∀ i, lam i ∈ Set.Icc (0:ℝ) 1) {u b t : ℕ} (hu : 0 < u)
    (hb : 4*u ≤ b) (ht : b ≤ t) {Z δ : ℝ} (hd : 0 < δ)
    (A B : Sheet X) (trace : HasSum (fun i => lam i ^ b) Z)
    (diff : HasSum (fun i => (lam i ^ (t-u) - lam i ^ t)^2) (size μ (B-A))) :
    size μ (envelope δ A B) ≤ (8*u*√Z/(δ*b))^2 := by
  have z : 0 ≤ Z := trace.tsum_eq ▸ tsum_nonneg (fun i => pow_nonneg (spec i).1 b)
  have r := trace.mul_left ((4*(u:ℝ)/b)^2)
  have a : size μ (B-A) ≤ (4*(u:ℝ)/b)^2 * Z := by
    apply hasSum_le _ diff r
    intro i
    have e := BridgeLoss.spectral (spec i).1 (spec i).2 hu hb ht
    have g := pow_le_pow_left₀ (mul_nonneg (pow_nonneg (spec i).1 (t-u))
      (sub_nonneg.mpr (pow_le_one₀ (spec i).1 (spec i).2 (n := u)))) e 2
    rw [mul_pow (4*(u:ℝ)/b), Real.sq_sqrt (pow_nonneg (spec i).1 _), mul_sub, mul_one,
      ← pow_add, Nat.sub_add_cancel (by omega : u ≤ t)] at g
    exact g
  rw [envelope_size]
  apply (mul_le_mul_of_nonneg_left a (sq_nonneg _)).trans_eq
  rw [div_pow (8*(u:ℝ)*√Z), mul_pow (8*(u:ℝ)), Real.sq_sqrt z]
  have pb : 0 < b := by omega
  field_simp
  ring

end YMMassGap.BridgeProduct
