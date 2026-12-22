module

public import MassGap.ContinuumTarget.ShortDistance
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set Real Filter Topology MeasureTheory Finset
open Gromov.Physics Gromov.Physics.YangMills
open YMMassGap.ContinuumTarget
open scoped BigOperators Matrix ContDiff

namespace YMMassGap.ContinuumTarget.Assembly

def polySubmodule (g : Gauge) (d : ℕ) : Submodule ℝ (g.Jet → ℝ) where
  carrier := {p | g.Poly d p}
  zero_mem' := (Gauge.Poly.const (g := g) 0).weaken (Nat.zero_le d)
  add_mem' := fun hp hq => Gauge.Poly.add hp hq
  smul_mem' := fun c p hp => by
    change g.Poly d (c • p)
    have heq : c • p = fun J => c * p J := funext fun J => by simp [Pi.smul_apply]
    rw [heq]
    have hm : g.Poly (0 + d) (fun J => c * p J) := Gauge.Poly.mul (Gauge.Poly.const c) hp
    simpa only [zero_add] using hm

def invSubmodule (g : Gauge) (d : ℕ) : Submodule ℝ (g.Jet → ℝ) where
  carrier := {p | g.Poly d p ∧ ∀ u J, p (g.rotate u J) = p J}
  zero_mem' := ⟨(Gauge.Poly.const (g := g) 0).weaken (Nat.zero_le d), fun _ _ => rfl⟩
  add_mem' := fun hp hq =>
    ⟨Gauge.Poly.add hp.1 hq.1, fun u J => by simp [hp.2 u J, hq.2 u J]⟩
  smul_mem' := fun c p hp =>
    ⟨by
      have heq : c • p = fun J => c * p J := funext fun J => by simp [Pi.smul_apply]
      rw [heq]
      have hm : g.Poly (0 + d) (fun J => c * p J) := Gauge.Poly.mul (Gauge.Poly.const c) hp.1
      simpa only [zero_add] using hm,
     fun u J => by simp [hp.2 u J]⟩

private lemma invSubmodule_le_polySubmodule (g : Gauge) (d : ℕ) :
    invSubmodule g d ≤ polySubmodule g d := by
  intro p hp
  change g.Poly d p ∧ ∀ u J, p (g.rotate u J) = p J at hp
  exact hp.1

def slotFinset (g : Gauge) (n : ℕ) : Finset (g.Jet → ℝ) := by
  classical
  exact Finset.univ.image
    (fun t : (Fin n → Index) × Index × Index × Fin g.d =>
      fun J : g.Jet => J n t.1 t.2.1 t.2.2.1 t.2.2.2)

def monoFinset (g : Gauge) : ℕ → Finset (g.Jet → ℝ)
  | 0 => by classical exact {fun _ => 1}
  | 1 => by classical exact {fun _ => 1}
  | d + 2 => by
      classical
      exact monoFinset g (d + 1) ∪ slotFinset g d ∪
        Finset.univ.biUnion (fun j : Fin (d + 1) =>
          Finset.image₂ (fun p q (J : g.Jet) => p J * q J)
            (monoFinset g (j.val + 1)) (monoFinset g (d + 1 - j.val)))
termination_by d => d
decreasing_by
  all_goals omega

private lemma monoFinset_step (g : Gauge) (d : ℕ) :
    monoFinset g d ⊆ monoFinset g (d + 1) := by
  cases d with
  | zero =>
    intro x hx
    simpa [monoFinset] using hx
  | succ k =>
    intro x hx
    simp only [monoFinset, Finset.mem_union]
    exact Or.inl (Or.inl hx)

private lemma monoFinset_mono (g : Gauge) {n m : ℕ} (hnm : n ≤ m) :
    monoFinset g n ⊆ monoFinset g m := by
  induction hnm with
  | refl => exact Finset.Subset.refl _
  | step _ ih => exact ih.trans (monoFinset_step g _)

private lemma span_mul_mem {g : Gauge} {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {p q : g.Jet → ℝ}
    (hp : p ∈ Submodule.span ℝ (monoFinset g n : Set (g.Jet → ℝ)))
    (hq : q ∈ Submodule.span ℝ (monoFinset g m : Set (g.Jet → ℝ))) :
    (fun J => p J * q J) ∈ Submodule.span ℝ (monoFinset g (n + m) : Set (g.Jet → ℝ)) := by
  have hprod_in : ∀ p₀ ∈ monoFinset g n, ∀ q₀ ∈ monoFinset g m,
      (fun J => p₀ J * q₀ J) ∈ monoFinset g (n + m) := by
    intro p₀ hp₀ q₀ hq₀
    obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' hn
    obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
    have heq : (n' + 1) + (m' + 1) = (n' + m') + 2 := by omega
    rw [heq]
    simp only [monoFinset, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_image₂]
    right
    refine ⟨⟨n', by omega⟩, p₀, hp₀, q₀, ?_, rfl⟩
    have hsub : n' + m' + 1 - n' = m' + 1 := by omega
    rwa [hsub]
  refine Submodule.span_induction (p := fun p _ => (fun J => p J * q J) ∈
      Submodule.span ℝ (monoFinset g (n + m) : Set (g.Jet → ℝ))) ?_ ?_ ?_ ?_ hp
  · intro p₀ hp₀
    refine Submodule.span_induction (p := fun q _ => (fun J => p₀ J * q J) ∈
        Submodule.span ℝ (monoFinset g (n + m) : Set (g.Jet → ℝ))) ?_ ?_ ?_ ?_ hq
    · intro q₀ hq₀
      exact Submodule.subset_span (hprod_in p₀ hp₀ q₀ hq₀)
    · have h0 : (fun J : g.Jet => p₀ J * (0 : g.Jet → ℝ) J) = 0 := funext fun _ => by simp
      rw [h0]
      exact Submodule.zero_mem _
    · intro q₁ q₂ _ _ ih₁ ih₂
      have heq : (fun J => p₀ J * (q₁ + q₂) J) =
          (fun J => p₀ J * q₁ J) + (fun J => p₀ J * q₂ J) := by
        funext J; simp [mul_add]
      rw [heq]; exact Submodule.add_mem _ ih₁ ih₂
    · intro c q₁ _ ih₁
      have heq : (fun J => p₀ J * (c • q₁) J) = c • (fun J => p₀ J * q₁ J) := by
        funext J; simp [mul_left_comm]
      rw [heq]; exact Submodule.smul_mem _ c ih₁
  · have h0 : (fun J : g.Jet => (0 : g.Jet → ℝ) J * q J) = 0 := funext fun _ => by simp
    rw [h0]
    exact Submodule.zero_mem _
  · intro p₁ p₂ _ _ ih₁ ih₂
    have heq : (fun J => (p₁ + p₂) J * q J) =
        (fun J => p₁ J * q J) + (fun J => p₂ J * q J) := by
      funext J; simp [add_mul]
    rw [heq]; exact Submodule.add_mem _ ih₁ ih₂
  · intro c p₁ _ ih₁
    have heq : (fun J => (c • p₁) J * q J) = c • (fun J => p₁ J * q J) := by
      funext J; simp [mul_assoc]
    rw [heq]; exact Submodule.smul_mem _ c ih₁

private lemma span_zero_const {g : Gauge} {p : g.Jet → ℝ}
    (hp : p ∈ Submodule.span ℝ (monoFinset g 0 : Set (g.Jet → ℝ))) :
    ∃ c : ℝ, p = fun _ => c := by
  have h0 : (monoFinset g 0 : Set (g.Jet → ℝ)) = {fun _ => 1} := by
    ext x; simp [monoFinset]
  rw [h0, Submodule.mem_span_singleton] at hp
  obtain ⟨c, hc⟩ := hp
  refine ⟨c, ?_⟩
  funext J
  have hJ := congrFun hc J
  simpa using hJ.symm

private lemma poly_mem_span_monoFinset (g : Gauge) {d : ℕ} {p : g.Jet → ℝ} (hp : g.Poly d p) :
    p ∈ Submodule.span ℝ (monoFinset g d : Set (g.Jet → ℝ)) := by
  induction hp with
  | const c =>
    have h1 : (fun _ : g.Jet => (1 : ℝ)) ∈ monoFinset g 0 := by simp [monoFinset]
    have hsmul := Submodule.smul_mem (Submodule.span ℝ (monoFinset g 0 : Set (g.Jet → ℝ))) c
      (Submodule.subset_span h1)
    convert hsmul using 1
    funext J; simp
  | @slot n a i j b =>
    refine Submodule.subset_span ?_
    simp only [Finset.mem_coe, monoFinset, Finset.mem_union]
    left; right
    simp only [slotFinset, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨(a, i, j, b), rfl⟩
  | add _ _ ihp ihq => exact Submodule.add_mem _ ihp ihq
  | @mul n m p q _ _ ihp ihq =>
    by_cases hn : n = 0
    · subst hn
      obtain ⟨c, rfl⟩ := span_zero_const ihp
      have heq : (fun J => c * q J) = c • q := funext fun J => by simp [Pi.smul_apply]
      rw [zero_add, heq]
      exact Submodule.smul_mem _ c ihq
    · by_cases hm : m = 0
      · subst hm
        obtain ⟨c, rfl⟩ := span_zero_const ihq
        have heq : (fun J => p J * c) = c • p := by funext J; simp [mul_comm]
        rw [heq, add_zero]
        exact Submodule.smul_mem _ c ihp
      · exact span_mul_mem (Nat.pos_of_ne_zero hn) (Nat.pos_of_ne_zero hm) ihp ihq
  | weaken _ hnm ih =>
    exact Submodule.span_mono (Finset.coe_subset.mpr (monoFinset_mono g hnm)) ih

theorem finiteDimensional_invSubmodule (g : Gauge) (d : ℕ) :
    FiniteDimensional ℝ (invSubmodule g d) := by
  have hle : polySubmodule g d ≤ Submodule.span ℝ (monoFinset g d : Set (g.Jet → ℝ)) := by
    intro p hp
    change g.Poly d p at hp
    exact poly_mem_span_monoFinset g hp
  have : FiniteDimensional ℝ (Submodule.span ℝ (monoFinset g d : Set (g.Jet → ℝ))) :=
    FiniteDimensional.span_of_finite ℝ (Finset.finite_toSet (monoFinset g d))
  have : FiniteDimensional ℝ (polySubmodule g d) :=
    Submodule.finiteDimensional_of_le hle
  exact Submodule.finiteDimensional_of_le (invSubmodule_le_polySubmodule g d)

theorem exists_finite_label_span (g : Gauge) :
    ∃ (count : ℕ → ℕ) (output : (d : ℕ) → Fin (count d) → g.Label),
      (∀ d j, (output d j).dim = d) ∧
      (∀ (A : g.Label), ∃ c : (d : ℕ) → Fin (count d) → ℝ,
        ∀ (P : YMField 4 g.d), ContDiff ℝ ∞ P → ∀ x, A.val (g.jet P x) =
          ∑ d ∈ Finset.range (A.dim + 1), ∑ j, c d j * (output d j).val (g.jet P x)) := by
  have : ∀ d, FiniteDimensional ℝ (invSubmodule g d) := finiteDimensional_invSubmodule g
  let basis : ∀ d, Module.Basis (Fin (Module.finrank ℝ (invSubmodule g d))) ℝ (invSubmodule g d) :=
    fun d => Module.finBasis ℝ (invSubmodule g d)
  let count : ℕ → ℕ := fun d => Module.finrank ℝ (invSubmodule g d)
  let output : (d : ℕ) → Fin (count d) → g.Label := fun d j =>
    { dim := d
      val := (basis d j : g.Jet → ℝ)
      poly := (show g.Poly d (basis d j : g.Jet → ℝ) ∧ _ from (basis d j).2).1
      invariant := (show g.Poly d (basis d j : g.Jet → ℝ) ∧ _ from (basis d j).2).2 }
  refine ⟨count, output, fun _ _ => rfl, fun A => ?_⟩
  let aSub : invSubmodule g A.dim := ⟨A.val, A.poly, A.invariant⟩
  let coeffs : Fin (count A.dim) → ℝ := fun j => (basis A.dim).repr aSub j
  let c : (d : ℕ) → Fin (count d) → ℝ := fun d j =>
    if hd : d = A.dim then coeffs (hd ▸ j) else 0
  refine ⟨c, fun P _ x => ?_⟩
  rw [Finset.sum_eq_single A.dim]
  · have hsum : (∑ j : Fin (count A.dim), coeffs j • basis A.dim j) = aSub :=
      (basis A.dim).sum_repr aSub
    have hval := congrFun (congrArg Subtype.val hsum) (g.jet P x)
    simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul] at hval
    change (∑ x_1, coeffs x_1 * (basis A.dim x_1 : g.Jet → ℝ) (g.jet P x)) =
      A.val (g.jet P x) at hval
    rw [← hval]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [c, output]
  · intro d _ hd
    refine Finset.sum_eq_zero fun j _ => ?_
    simp [c, hd]
  · intro hmem
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self A.dim)) hmem

def labelZero (g : Gauge) : g.Label where
  dim := 0
  val := fun _ => 0
  poly := Gauge.Poly.const 0
  invariant := fun _ _ => rfl

def labelAdd {g : Gauge} (A B : g.Label) : g.Label where
  dim := max A.dim B.dim
  val := fun J => A.val J + B.val J
  poly := Gauge.Poly.add (A.poly.weaken (le_max_left _ _)) (B.poly.weaken (le_max_right _ _))
  invariant := fun u J => by simp [A.invariant u J, B.invariant u J]

def labelSmul {g : Gauge} (c : ℝ) (A : g.Label) : g.Label where
  dim := A.dim
  val := fun J => c * A.val J
  poly := by
    have hm := Gauge.Poly.mul (Gauge.Poly.const (g := g) c) A.poly
    simpa only [zero_add] using hm
  invariant := fun u J => by simp [A.invariant u J]

theorem Stress.trace_eq_zero_of_traceless {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {g : Gauge} {S : Sector H} {F : Fields g S}
    (T : Stress F)
    (htraceless : ∀ (P : YMField 4 g.d), ContDiff ℝ ∞ P → ∀ x,
      ∑ i : Index, sign i * (T.B i i).val (g.jet P x) = 0)
    (f : Test) (v : F.D) :
    T.trace f v = 0 := by
  let L01 : g.Label := labelAdd (T.B 0 0) (labelSmul (-1) (T.B 1 1))
  let L23 : g.Label := labelAdd (T.B 2 2) (T.B 3 3)
  let Z : g.Label := labelZero g
  have hZ : F.Φ Z f v = 0 := by
    have h := F.linear Z Z Z 0 0 (fun _ _ _ => by simp [Z, labelZero]) f v
    simpa using h
  have h01 : F.Φ L01 f v = (1 : ℂ) • F.Φ (T.B 0 0) f v + (-1 : ℂ) • F.Φ (T.B 1 1) f v := by
    have h := F.linear (T.B 0 0) (T.B 1 1) L01 1 (-1)
      (fun _ _ _ => by simp [L01, labelAdd, labelSmul]) f v
    simpa using h
  have h23 : F.Φ L23 f v = (1 : ℂ) • F.Φ (T.B 2 2) f v + (1 : ℂ) • F.Φ (T.B 3 3) f v := by
    have h := F.linear (T.B 2 2) (T.B 3 3) L23 1 1
      (fun _ _ _ => by simp [L23, labelAdd]) f v
    simpa using h
  have hcomb : F.Φ Z f v = (1 : ℂ) • F.Φ L01 f v + (-1 : ℂ) • F.Φ L23 f v := by
    have h := F.linear L01 L23 Z 1 (-1) (fun P hP x => by
      have ht := htraceless P hP x
      norm_num [Fin.sum_univ_four, sign] at ht
      simp only [Z, L01, L23, labelZero, labelAdd, labelSmul]
      linarith) f v
    simpa using h
  have htrace_expand : T.trace f v =
      (1 : ℂ) • F.Φ (T.B 0 0) f v + (-1 : ℂ) • F.Φ (T.B 1 1) f v +
      (-1 : ℂ) • F.Φ (T.B 2 2) f v + (-1 : ℂ) • F.Φ (T.B 3 3) f v := by
    simp only [Stress.trace, Fin.sum_univ_four, sign]
    norm_num
  rw [hZ, h01, h23] at hcomb
  rw [htrace_expand]
  have hlin : (1 : ℂ) • ((1 : ℂ) • F.Φ (T.B 0 0) f v + (-1 : ℂ) • F.Φ (T.B 1 1) f v) +
      (-1 : ℂ) • ((1 : ℂ) • F.Φ (T.B 2 2) f v + (1 : ℂ) • F.Φ (T.B 3 3) f v) =
      (1 : ℂ) • F.Φ (T.B 0 0) f v + (-1 : ℂ) • F.Φ (T.B 1 1) f v +
      (-1 : ℂ) • F.Φ (T.B 2 2) f v + (-1 : ℂ) • F.Φ (T.B 3 3) f v := by
    simp only [one_smul, neg_smul, smul_add]
    abel
  rw [← hlin, ← hcomb]

theorem Stress.traceless_impossible {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {g : Gauge} {S : Sector H} {F : Fields g S}
    (T : Stress F)
    (htraceless : ∀ (P : YMField 4 g.d), ContDiff ℝ ∞ P → ∀ x,
      ∑ i : Index, sign i * (T.B i i).val (g.jet P x) = 0) :
    ¬ T.TraceLaw := by
  intro hlaw
  obtain ⟨f, h, hne⟩ := T.nonzero_trace hlaw
  apply hne
  simp [Stress.connected, Stress.trace_eq_zero_of_traceless T htraceless]

def eta (i j : Index) : ℝ :=
  if i = j then sign i else 0

private lemma sign_sq (i : Index) : sign i * sign i = 1 := by
  fin_cases i <;> simp [sign]

private lemma lorentz_row_orth (Λ : Lorentz) (k l : Index) :
    ∑ a : Index, sign a * Λ.L (eVec a) k * Λ.L (eVec a) l = eta k l := by
  let M : Matrix Index Index ℝ := fun r c => Λ.L (eVec c) r
  let η : Matrix Index Index ℝ := Matrix.diagonal sign
  have hη2 : η * η = 1 := by
    ext i j
    simp only [η, Matrix.diagonal_mul_diagonal, Matrix.one_apply, Matrix.diagonal_apply]
    split_ifs with h
    · exact sign_sq i
    · rfl
  have hMtηM : Mᵀ * η * M = η := by
    ext i j
    have hm := Λ.metric (eVec i) (eVec j)
    have hrhs : mink (eVec i) (eVec j) = η i j := by
      simp only [mink, eVec, Pi.single_apply, η, Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij
        rw [ite_eq_left rfl, Finset.sum_eq_single i]
        · simp
        · intro b _ hbi; simp [hbi]
        · intro h; exact absurd (Finset.mem_univ i) h
      · rw [ite_eq_right hij]
        refine Finset.sum_eq_zero fun b _ => ?_
        by_cases hbi : b = i
        · subst hbi; simp [hij]
        · simp [hbi]
    have hlhs : mink (Λ.L (eVec i)) (Λ.L (eVec j)) = (Mᵀ * η * M) i j := by
      rw [Matrix.mul_apply]
      simp only [η, Matrix.mul_diagonal, Matrix.transpose_apply]
      simp only [M, mink]
      refine Finset.sum_congr rfl fun a _ => by ring
    rw [← hlhs, hm, hrhs]
  have hleft_inv : (η * Mᵀ * η) * M = 1 := by
    calc
      (η * Mᵀ * η) * M = η * (Mᵀ * η * M) := by simp [Matrix.mul_assoc]
      _ = η * η := by rw [hMtηM]
      _ = 1 := hη2
  have hright_inv : M * (η * Mᵀ * η) = 1 :=
    mul_eq_one_comm.mp hleft_inv
  have hMηMt : M * η * Mᵀ = η := by
    calc
      M * η * Mᵀ = (M * (η * Mᵀ * η)) * η := by simp [Matrix.mul_assoc, hη2]
      _ = 1 * η := by rw [hright_inv]
      _ = η := Matrix.one_mul η
  have hkl := congrFun (congrFun hMηMt k) l
  rw [Matrix.mul_apply] at hkl
  simp only [η, Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.diagonal_apply] at hkl
  simp only [M] at hkl
  rw [← show eta k l = if k = l then sign k else 0 from rfl] at hkl
  rw [← hkl]
  refine Finset.sum_congr rfl fun a _ => by ring

private lemma lorentz_col_orth (Λ : Lorentz) (i j : Index) :
    ∑ k : Index, sign k * Λ.L (eVec i) k * Λ.L (eVec j) k = eta i j := by
  have hm := Λ.metric (eVec i) (eVec j)
  have hrhs : mink (eVec i) (eVec j) = eta i j := by
    simp only [mink, eVec, Pi.single_apply, eta]
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl, Finset.sum_eq_single i]
      · simp
      · intro b _ hbi; simp [hbi]
      · intro h; exact absurd (Finset.mem_univ i) h
    · rw [ite_eq_right hij]
      refine Finset.sum_eq_zero fun b _ => ?_
      by_cases hbi : b = i
      · subst hbi; simp [hij]
      · simp [hbi]
  simpa [mink] using hm.trans hrhs

def curvatureSq (g : Gauge) : g.Label where
  dim := 4
  val := fun J => ∑ k : Index, ∑ l : Index,
    sign k * sign l * euclInner (J 0 Fin.elim0 k l) (J 0 Fin.elim0 k l)
  poly := by
    refine g.poly_sum Finset.univ (fun k J => ∑ l : Index,
      sign k * sign l * euclInner (J 0 Fin.elim0 k l) (J 0 Fin.elim0 k l)) ?_
    intro k
    refine g.poly_sum Finset.univ (fun l J =>
      sign k * sign l * euclInner (J 0 Fin.elim0 k l) (J 0 Fin.elim0 k l)) ?_
    intro l
    have hp4 : g.Poly 4 (fun J => euclInner (J 0 Fin.elim0 k l) (J 0 Fin.elim0 k l)) :=
      (g.curvaturePair k l k l).poly
    have hm := Gauge.Poly.mul (Gauge.Poly.const (g := g) (sign k * sign l)) hp4
    simpa only [zero_add] using hm
  invariant := fun u J => by
    simp only [Gauge.rotate]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [g.metric]

def belinfantePlusTrace (g : Gauge) (c : ℝ) (i j : Index) : g.Label where
  dim := 4
  val := fun J =>
    -(∑ k : Index, sign k * euclInner (J 0 Fin.elim0 i k) (J 0 Fin.elim0 j k)) +
      (1 / 4 + c) * eta i j * (curvatureSq g).val J
  poly := by
    have h1 : g.Poly 4 (fun J => -(∑ k : Index, sign k *
        euclInner (J 0 Fin.elim0 i k) (J 0 Fin.elim0 j k))) := by
      have hsum := g.poly_sum Finset.univ (fun k J =>
          sign k * euclInner (J 0 Fin.elim0 i k) (J 0 Fin.elim0 j k)) (fun k => by
        have hp4 : g.Poly 4 (fun J => euclInner (J 0 Fin.elim0 i k) (J 0 Fin.elim0 j k)) :=
          (g.curvaturePair i k j k).poly
        have hm := Gauge.Poly.mul (Gauge.Poly.const (g := g) (sign k)) hp4
        simpa only [zero_add] using hm)
      have hneg := Gauge.Poly.mul (Gauge.Poly.const (g := g) (-1)) hsum
      simpa only [zero_add, neg_mul, one_mul] using hneg
    have h2 : g.Poly 4 (fun J => (1 / 4 + c) * eta i j * (curvatureSq g).val J) := by
      have hsq4 : g.Poly 4 (curvatureSq g).val := (curvatureSq g).poly
      have hm := Gauge.Poly.mul (Gauge.Poly.const (g := g) ((1 / 4 + c) * eta i j)) hsq4
      simpa only [zero_add] using hm
    exact Gauge.Poly.add h1 h2
  invariant := fun u J => by
    have hsq := (curvatureSq g).invariant u J
    simp only [Gauge.rotate] at hsq ⊢
    rw [hsq]
    congr 2
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [g.metric]

theorem belinfantePlusTrace_dim (g : Gauge) (c : ℝ) (i j : Index) :
    (belinfantePlusTrace g c i j).dim ≤ 4 := le_rfl

private lemma label_ext {g : Gauge} {A B : g.Label} (hd : A.dim = B.dim) (hv : A.val = B.val) :
    A = B := by
  cases A; cases B; simp only at hd hv; subst hd; subst hv; rfl

theorem belinfantePlusTrace_symm (g : Gauge) (c : ℝ) (i j : Index) :
    belinfantePlusTrace g c i j = belinfantePlusTrace g c j i := by
  refine label_ext rfl ?_
  have heta : eta i j = eta j i := by
    unfold eta; split_ifs with h1 h2 <;> simp_all
  funext J
  simp only [belinfantePlusTrace, heta]
  congr 2
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [euclInner_comm]

private lemma euclInner_sum_left {d : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Vec d) (w : Vec d) :
    euclInner (∑ a ∈ s, f a) w = ∑ a ∈ s, euclInner (f a) w := by
  simp only [euclInner, Finset.sum_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

private lemma euclInner_sum_right {d : ℕ} {ι : Type*} (s : Finset ι) (v : Vec d) (f : ι → Vec d) :
    euclInner v (∑ a ∈ s, f a) = ∑ a ∈ s, euclInner v (f a) := by
  simp only [euclInner, Finset.sum_apply, Finset.mul_sum]
  rw [Finset.sum_comm]

private lemma euclInner_smul_left {d : ℕ} (c : ℝ) (v w : Vec d) :
    euclInner (c • v) w = c * euclInner v w := by
  simp only [euclInner, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => by ring

private lemma euclInner_smul_right {d : ℕ} (c : ℝ) (v w : Vec d) :
    euclInner v (c • w) = c * euclInner v w := by
  simp only [euclInner, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => by ring

private lemma pull_zero (g : Gauge) (Λ : Lorentz) (J : g.Jet) (i j : Index) :
    g.pull Λ J 0 Fin.elim0 i j =
      ∑ k : Index, ∑ l : Index, (Λ.L (eVec i) k * Λ.L (eVec j) l) • J 0 Fin.elim0 k l := by
  simp only [Gauge.pull, Fin.prod_univ_zero, one_mul]
  have huniv : (Finset.univ : Finset (Fin 0 → Index)) = {Fin.elim0} := by
    ext f
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact Subsingleton.elim f Fin.elim0
  rw [huniv, Finset.sum_singleton]

private lemma pull_inner_contract (g : Gauge) (Λ : Lorentz) (J : g.Jet) (i j : Index) :
    ∑ a : Index, sign a * euclInner (g.pull Λ J 0 Fin.elim0 i a) (g.pull Λ J 0 Fin.elim0 j a) =
      ∑ k : Index, ∑ l : Index, Λ.L (eVec i) k * Λ.L (eVec j) l *
        (∑ r : Index, sign r * euclInner (J 0 Fin.elim0 k r) (J 0 Fin.elim0 l r)) := by
  simp_rw [pull_zero, euclInner_sum_left, euclInner_sum_right,
    euclInner_smul_left, euclInner_smul_right, Finset.mul_sum]
  have h1 : (∑ a : Index, ∑ k : Index, ∑ r : Index, ∑ l : Index, ∑ s : Index,
      sign a * (Λ.L (eVec i) k * Λ.L (eVec a) r *
        (Λ.L (eVec j) l * Λ.L (eVec a) s * euclInner (J 0 Fin.elim0 k r) (J 0 Fin.elim0 l s)))) =
      ∑ k : Index, ∑ l : Index, ∑ r : Index, ∑ s : Index,
        Λ.L (eVec i) k * Λ.L (eVec j) l *
          (∑ a : Index, sign a * Λ.L (eVec a) r * Λ.L (eVec a) s) *
          euclInner (J 0 Fin.elim0 k r) (J 0 Fin.elim0 l s) := by
    have hrhs : (∑ k : Index, ∑ l : Index, ∑ r : Index, ∑ s : Index,
          Λ.L (eVec i) k * Λ.L (eVec j) l *
            (∑ a : Index, sign a * Λ.L (eVec a) r * Λ.L (eVec a) s) *
            euclInner (J 0 Fin.elim0 k r) (J 0 Fin.elim0 l s)) =
        ∑ k : Index, ∑ l : Index, ∑ r : Index, ∑ s : Index, ∑ a : Index,
          Λ.L (eVec i) k * Λ.L (eVec j) l * (sign a * Λ.L (eVec a) r * Λ.L (eVec a) s) *
            euclInner (J 0 Fin.elim0 k r) (J 0 Fin.elim0 l s) := by
      simp only [Finset.mul_sum, Finset.sum_mul]
    rw [hrhs]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    refine Finset.sum_congr rfl fun a _ => by ring
  rw [h1]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  refine Finset.sum_congr rfl fun r _ => ?_
  simp_rw [lorentz_row_orth Λ r]
  rw [Finset.sum_eq_single r]
  · simp [eta]; ring
  · intro s _ hsr; simp [eta, Ne.symm hsr]
  · intro h; exact absurd (Finset.mem_univ r) h

theorem curvatureSq_pull (g : Gauge) (Λ : Lorentz) (J : g.Jet) :
    (curvatureSq g).val (g.pull Λ J) = (curvatureSq g).val J := by
  simp only [curvatureSq]
  have h1 : ∀ i : Index, ∑ l : Index, sign i * sign l *
      euclInner (g.pull Λ J 0 Fin.elim0 i l) (g.pull Λ J 0 Fin.elim0 i l) =
      sign i * (∑ l : Index, sign l *
        euclInner (g.pull Λ J 0 Fin.elim0 i l) (g.pull Λ J 0 Fin.elim0 i l)) := fun i => by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => by ring
  simp_rw [h1, pull_inner_contract]
  have hdist : ∀ i : Index,
      sign i * (∑ k : Index, ∑ l : Index, Λ.L (eVec i) k * Λ.L (eVec i) l *
        (∑ r : Index, sign r * euclInner (J 0 Fin.elim0 k r) (J 0 Fin.elim0 l r))) =
      ∑ k : Index, ∑ l : Index, sign i * (Λ.L (eVec i) k * Λ.L (eVec i) l *
        (∑ r : Index, sign r * euclInner (J 0 Fin.elim0 k r) (J 0 Fin.elim0 l r))) := fun i => by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => Finset.mul_sum _ _ _
  simp_rw [hdist]
  rw [Finset.sum_comm]
  have h2 : ∀ k : Index,
      (∑ i : Index, ∑ l : Index, sign i * (Λ.L (eVec i) k * Λ.L (eVec i) l *
        ∑ r : Index, sign r * euclInner (J 0 Fin.elim0 k r) (J 0 Fin.elim0 l r))) =
      ∑ l : Index, (∑ i : Index, sign i * Λ.L (eVec i) k * Λ.L (eVec i) l) *
        (∑ r : Index, sign r * euclInner (J 0 Fin.elim0 k r) (J 0 Fin.elim0 l r)) := fun k => by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => by ring
  simp_rw [h2, lorentz_row_orth Λ]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single k]
  · simp only [eta, ↓reduceIte, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => by ring
  · intro l _ hlk; simp [eta, Ne.symm hlk]
  · intro h; exact absurd (Finset.mem_univ k) h

theorem belinfantePlusTrace_tensor (g : Gauge) (c : ℝ) (Λ : Lorentz) (i j : Index) (J : g.Jet) :
    (belinfantePlusTrace g c i j).val (g.pull Λ J) =
      ∑ k : Index, ∑ l : Index,
        Λ.L (eVec i) k * Λ.L (eVec j) l * (belinfantePlusTrace g c k l).val J := by
  simp only [belinfantePlusTrace, pull_inner_contract, curvatureSq_pull]
  have heta_pull :
      ∑ k : Index, ∑ l : Index, Λ.L (eVec i) k * Λ.L (eVec j) l * eta k l = eta i j := by
    have hinner : ∀ k : Index, ∑ l : Index, Λ.L (eVec i) k * Λ.L (eVec j) l * eta k l =
        sign k * Λ.L (eVec i) k * Λ.L (eVec j) k := fun k => by
      rw [Finset.sum_eq_single k]
      · simp [eta]; ring
      · intro l _ hlk; simp [eta, Ne.symm hlk]
      · intro h; exact absurd (Finset.mem_univ k) h
    simp_rw [hinner]
    exact lorentz_col_orth Λ i j
  have hsplit : (∑ k : Index, ∑ l : Index, Λ.L (eVec i) k * Λ.L (eVec j) l *
      (-(∑ r : Index, sign r * euclInner (J 0 Fin.elim0 k r) (J 0 Fin.elim0 l r)) +
        (1 / 4 + c) * eta k l * (curvatureSq g).val J)) =
      -(∑ k : Index, ∑ l : Index, Λ.L (eVec i) k * Λ.L (eVec j) l *
        (∑ r : Index, sign r * euclInner (J 0 Fin.elim0 k r) (J 0 Fin.elim0 l r))) +
      (1 / 4 + c) * (∑ k : Index, ∑ l : Index, Λ.L (eVec i) k * Λ.L (eVec j) l * eta k l) *
        (curvatureSq g).val J := by
    simp only [mul_add, mul_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      Finset.mul_sum, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  rw [hsplit, heta_pull]

theorem belinfantePlusTrace_trace (g : Gauge) (c : ℝ) (J : g.Jet) :
    ∑ i : Index, sign i * (belinfantePlusTrace g c i i).val J =
      4 * c * (curvatureSq g).val J := by
  simp only [belinfantePlusTrace, eta, ↓reduceIte, mul_add, mul_neg,
    Finset.sum_add_distrib, Finset.sum_neg_distrib]
  have hfirst : (∑ i : Index, sign i * ∑ k : Index, sign k *
      euclInner (J 0 Fin.elim0 i k) (J 0 Fin.elim0 i k)) = (curvatureSq g).val J := by
    simp only [curvatureSq]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  have hsecond : (∑ i : Index, sign i * ((1 / 4 + c) * sign i * (curvatureSq g).val J)) =
      (1 + 4 * c) * (curvatureSq g).val J := by
    have hterm : ∀ i : Index,
        sign i * ((1 / 4 + c) * sign i * (curvatureSq g).val J) =
          (1 / 4 + c) * (curvatureSq g).val J := fun i => by
      have hs := sign_sq i
      calc
        sign i * ((1 / 4 + c) * sign i * (curvatureSq g).val J)
            = (sign i * sign i) * ((1 / 4 + c) * (curvatureSq g).val J) := by ring
        _ = (1 / 4 + c) * (curvatureSq g).val J := by rw [hs, one_mul]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num; ring
  rw [hfirst, hsecond]
  ring

end YMMassGap.ContinuumTarget.Assembly
