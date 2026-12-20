module

public import ym_mass_gap.quantum_rigidity.bridge_product

/-!
Count shortened pieces before integration. Only continuous path weights
remain on either side of the inequality. No independence of pieces is used.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option linter.unusedSectionVars false
open MeasureTheory Real Finset Gromov.Quantum.ThermalScale
namespace YMMassGap.BridgePath
open Shift Shift.Sheet BridgeProduct BridgeTail

theorem count_paths {k j : ℕ} (a b c : Fin k → ℝ)
    (pa : ∀ i, 0 ≤ a i) (pb : ∀ i, 0 ≤ b i) (pc : ∀ i, 0 ≤ c i)
    {δ : ℝ} (hd : 0 ≤ δ) (hj : j = ⌈k*δ/4⌉₊)
    (cover : ∀ i, b i < (1-δ/2)*a i → a i ≤ c i) :
    (k:ℝ)*(1-3*δ/4)*(∏ i, a i) ≤
      (∑ i, ∏ l, if l = i then b l else a l) +
      k * ∑ S ∈ lists k j, ∏ l, if l ∈ S then c l else a l := by
  let D := univ.filter (fun i => b i < (1-δ/2)*a i)
  have p := prod_nonneg (s := univ) (fun i _ => pa i)
  have mark (S : Finset (Fin k)) :
      hit D S * (∏ i, a i) ≤ ∏ i, if i ∈ S then c i else a i := by
    unfold hit
    split
    · rename_i h
      rw [one_mul]
      apply prod_le_prod₀ (fun i _ => pa i)
      intro i _
      split
      · rename_i hi
        exact cover i (mem_filter.mp (h hi)).2
      exact le_rfl
    rw [zero_mul]
    exact prod_nonneg fun i _ => by split <;> first | exact pc i | exact pa i
  have one (i : Fin k) : (1-δ/2)*(∏ l, a l) ≤
      (∏ l, if l = i then b l else a l) + hit D {i} * (∏ l, a l) := by
    by_cases h : i ∈ D
    · rw [hit, ite_eq_left (singleton_subset_iff.mpr h), one_mul]
      have r : 0 ≤ ∏ l, if l = i then b l else a l :=
        prod_nonneg fun l _ => by split <;> first | exact pb l | exact pa l
      nlinarith
    rw [hit, ite_eq_right (mt singleton_subset_iff.mp h), zero_mul, add_zero]
    have z : (1-δ/2)*a i ≤ b i := not_lt.mp (fun t => h (mem_filter.mpr ⟨mem_univ _,t⟩))
    rw [← mul_prod_erase _ a (mem_univ i), ← mul_assoc,
      ← mul_prod_erase _ (fun l => if l = i then b l else a l) (mem_univ i), ite_eq_left rfl]
    have e : (∏ l ∈ univ.erase i, if l = i then b l else a l) =
        ∏ l ∈ univ.erase i, a l := prod_congr rfl fun l hl => ite_eq_right (mem_erase.mp hl).1
    rw [e]
    exact mul_le_mul_of_nonneg_right z (prod_nonneg fun l _ => pa l)
  have u := sum_le_sum (s := univ) fun i _ => one i
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sum_add_distrib,← sum_mul] at u
  have v := mul_le_mul_of_nonneg_right (BridgeTail.count D hd hj) p
  have w := mul_le_mul_of_nonneg_left (sum_le_sum (s := lists k j) fun S _ => mark S)
    (Nat.cast_nonneg (α := ℝ) k)
  rw [← sum_mul] at w
  linarith only [u,v,w]

variable {X : Type} [TopologicalSpace X] [CompactSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ]

def edge : (n : ℕ) → X → (Fin n → X) → X → Fin (n+1) → X × X
  | 0, x, _, y, _ => (x,y)
  | n+1, x, w, y, i => Fin.cases (x,w 0) (edge n (w 0) (Fin.tail w) y) i

def path (n : ℕ) (A : Fin (n+1) → Sheet X) (x : X) (w : Fin n → X) (y : X) :=
  ∏ i, A i (edge n x w y i)

theorem step (n : ℕ) (A : Fin (n+2) → Sheet X) (x : X) (w : Fin (n+1) → X) (y : X) :
    path (n+1) A x w y = A 0 (x,w 0) * path n (Fin.tail A) (w 0) (Fin.tail w) y := by
  unfold path
  rw [Fin.prod_univ_succ]
  simp only [edge,Fin.cases_zero,Fin.cases_succ]
  rfl

theorem cont (n : ℕ) (A : Fin (n+1) → Sheet X) :
    Continuous (fun p : X × (Fin n → X) × X => path n A p.1 p.2.1 p.2.2) := by
  induction n with
  | zero =>
    simp [path, edge]
    fun_prop
  | succ n ih =>
    simp_rw [step]
    have c : Continuous (fun p : X × (Fin (n+1) → X) × X => p.2.1 0) :=
      (continuous_apply 0).comp continuous_snd.fst
    have d : Continuous (fun p : X × (Fin (n+1) → X) × X => Fin.tail p.2.1) :=
      continuous_pi fun i => (continuous_apply i.succ).comp continuous_snd.fst
    exact ((A 0).continuous.comp (continuous_fst.prodMk c)).mul
      ((ih (Fin.tail A)).comp (c.prodMk (d.prodMk continuous_snd.snd)))

theorem integrate (n : ℕ) (A : Fin (n+1) → Sheet X) (x y : X) :
    (∫ w, path n A x w y ∂(Measure.pi fun _ => μ)) = chain μ n A (x,y) := by
  induction n generalizing x with
  | zero => simp [path,edge,chain]
  | succ n ih =>
    have h : Continuous (fun p : X × (Fin n → X) =>
        A 0 (x,p.1) * path n (Fin.tail A) p.1 p.2 y) :=
      ((A 0).continuous.comp (continuous_const.prodMk continuous_fst)).mul
        ((cont n (Fin.tail A)).comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)))
    simp_rw [step]
    rw [Torus.first_slice (f := fun a w => A 0 (x,a) * path n (Fin.tail A) a w y) h,
      chain, glue_apply]
    simp_rw [integral_const_mul, ih]

def single {k : ℕ} (A B : Fin k → Sheet X) (i l : Fin k) := if l = i then B l else A l
def select {k : ℕ} (A C : Fin k → Sheet X) (S : Finset (Fin k)) (l : Fin k) :=
  if l ∈ S then C l else A l

theorem chain_count {n j : ℕ} (A B C : Fin (n+1) → Sheet X)
    (pa : ∀ i z, 0 ≤ A i z) (pb : ∀ i z, 0 ≤ B i z) (pc : ∀ i z, 0 ≤ C i z)
    {δ : ℝ} (hd : 0 ≤ δ) (hj : j = ⌈(↑(n+1:ℕ):ℝ)*δ/4⌉₊)
    (cover : ∀ i z, B i z < (1-δ/2)*A i z → A i z ≤ C i z) (x y : X) :
    (↑(n+1:ℕ):ℝ)*(1-3*δ/4)*chain μ n A (x,y) ≤
      (∑ i, chain μ n (single A B i) (x,y)) +
      (↑(n+1:ℕ):ℝ) * ∑ S ∈ lists (n+1) j, chain μ n (select A C S) (x,y) := by
  let ν := Measure.pi (fun _ : Fin n => μ)
  have i (D : Fin (n+1) → Sheet X) : Integrable (fun w => path n D x w y) ν :=
    ci ((cont n D).comp (continuous_const.prodMk (continuous_id.prodMk continuous_const)))
  have l := integrable_finsetSum univ (fun k _ => i (single A B k))
  have r := integrable_finsetSum (lists (n+1) j) (fun S _ => i (select A C S))
  simp_rw [← integrate]
  rw [← integral_const_mul, ← integral_finsetSum _ (fun k _ => i (single A B k)),
    ← integral_finsetSum _ (fun S _ => i (select A C S)), ← integral_const_mul,
    ← integral_add l (r.const_mul _)]
  apply integral_mono ((i A).const_mul _) (l.add (r.const_mul _))
  intro w
  have h := count_paths (fun k => A k (edge n x w y k)) (fun k => B k (edge n x w y k))
    (fun k => C k (edge n x w y k)) (fun k => pa k _) (fun k => pb k _)
    (fun k => pc k _) hd hj (fun k => cover k _)
  have e (q : Prop) [Decidable q] (U V : Sheet X) (z : X × X) :
      (if q then U else V) z = if q then U z else V z := by split <;> rfl
  simpa only [Pi.add_apply, path, single, select, e] using h

variable {F : ℕ → X → X → ℝ} (L : StressTransfer.Transfer μ F)

theorem compose (n : ℕ) (t : Fin (n+1) → ℕ) (ht : ∀ i, 0 < t i)
    (x y : X) :
    chain μ n (fun i => slab L (t i) (ht i)) (x,y) = L.power (∑ i, t i) x y := by
  induction n generalizing x with
  | zero =>
    simp [chain]
    rfl
  | succ n ih =>
    rw [chain, glue_apply, Fin.sum_univ_succ]
    have p : 0 < ∑ i : Fin (n+1), t i.succ :=
      sum_pos (fun i _ => ht i.succ) univ_nonempty
    rw [← L.compose (ht 0) p]
    apply integral_congr_ae
    filter_upwards with z
    exact congrArg (L.power (t 0) x z * ·) (ih (fun i => t i.succ) (fun i => ht i.succ) z)

theorem shorten {n u : ℕ} (t : Fin (n+1) → ℕ) (ht : ∀ i, u < t i)
    (j : Fin (n+1)) (x y : X) :
    chain μ n (single (fun i => slab L (t i) (by have := ht i; omega))
      (fun i => slab L (t i-u) (by have := ht i; omega)) j) (x,y) =
      L.power ((∑ i, t i)-u) x y := by
  let v (i : Fin (n+1)) := if i = j then t i-u else t i
  have p (i) : 0 < v i := by unfold v; have := ht i; split <;> omega
  have e : single (fun i => slab L (t i) (by have := ht i; omega))
      (fun i => slab L (t i-u) (by have := ht i; omega)) j =
      fun i => slab L (v i) (p i) := by
    funext i
    by_cases h : i = j <;> simp [single,v,h]
  have s : ∑ i, v i = (∑ i, t i)-u := by
    have d : ∑ i, (v i + if i = j then u else 0) = ∑ i, t i := by
      apply sum_congr rfl
      intro i _
      unfold v
      have := ht i
      split <;> omega
    rw [sum_add_distrib] at d
    simp at d
    omega
  rw [e, compose L n v p, s]

end YMMassGap.BridgePath
