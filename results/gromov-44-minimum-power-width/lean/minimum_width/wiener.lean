module
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
@[expose] public section
noncomputable section

/-! Real formal power series with weighted `ℓ¹` (Wiener) norm.
Provides pure algebraic identities (Cauchy product, formal derivative, shift,
rescaling, formal reciprocal, cube root, and matrix inversion) together with
elementary norm bounds and summability proofs via partial-sum induction. -/

namespace Wave3.Width.CK

open Finset BigOperators

abbrev Series := ℕ → ℝ

def sconst (c : ℝ) : Series := fun k => if k = 0 then c else 0
def svar : Series := fun k => if k = 1 then 1 else 0

def smul (f g : Series) : Series :=
  fun k => ∑ i ∈ range (k + 1), f i * g (k - i)

infixl:70 " ⋆ " => smul

def sderiv (f : Series) : Series := fun k => ((k + 1 : ℕ) : ℝ) * f (k + 1)
def sshift (f : Series) : Series := fun k => f (k + 1)
def sscale (δ : ℝ) (f : Series) : Series := fun k => δ ^ k * f k

def sLs (f : Series) : Series :=
  sderiv f - (svar ⋆ svar) ⋆ sderiv f + ((1 / 3 : ℝ) • (svar ⋆ f))

def sP (u : Fin 5 → Series) : Series := ∑ i, (u i ⋆ u i) ⋆ u i
def sT (u v w : Fin 5 → Series) : Series := ∑ i, (u i ⋆ v i) ⋆ w i

/-! ### Pure algebraic identities on `Series` -/

lemma smul_apply (f g : Series) (k : ℕ) :
    (f ⋆ g) k = ∑ i ∈ range (k + 1), f i * g (k - i) := rfl

lemma smul_comm (f g : Series) : f ⋆ g = g ⋆ f := by
  funext k
  simp only [smul_apply]
  rw [← Finset.sum_range_reflect (fun i => f i * g (k - i)) (k + 1)]
  apply Finset.sum_congr rfl
  intro i hi
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  simp only [Nat.add_sub_cancel, Nat.sub_sub_self hik, mul_comm]

lemma smul_assoc (f g h : Series) : (f ⋆ g) ⋆ h = f ⋆ (g ⋆ h) := by
  funext k
  simp only [smul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun p _ => ⟨p.2, p.1 - p.2⟩) ?_ ?_ ?_ ?_
  · rintro ⟨a, b⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢
    omega
  · rintro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ heq
    simp only [Finset.mem_sigma, Finset.mem_range] at hp₁ hp₂
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
    exact Sigma.ext (by dsimp at *; omega) (heq_of_eq (by dsimp at *; omega))
  · rintro ⟨a, b⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp
    refine ⟨⟨a + b, a⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_range]; omega
    · exact Sigma.ext rfl (heq_of_eq (by dsimp; omega))
  · rintro ⟨a, b⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp
    have : k - b - (a - b) = k - a := by omega
    rw [this, mul_assoc]

lemma smul_add (f g h : Series) : f ⋆ (g + h) = f ⋆ g + f ⋆ h := by
  funext k; simp [smul_apply, mul_add, Finset.sum_add_distrib]

lemma add_smul (f g h : Series) : (f + g) ⋆ h = f ⋆ h + g ⋆ h := by
  rw [smul_comm, smul_add, smul_comm h f, smul_comm h g]

lemma smul_neg (f g : Series) : f ⋆ (-g) = -(f ⋆ g) := by
  funext k; simp [smul_apply, Finset.sum_neg_distrib]

lemma neg_smul (f g : Series) : (-f) ⋆ g = -(f ⋆ g) := by
  rw [smul_comm, smul_neg, smul_comm]

lemma smul_sub (f g h : Series) : f ⋆ (g - h) = f ⋆ g - f ⋆ h := by
  rw [sub_eq_add_neg, smul_add, smul_neg, sub_eq_add_neg]

lemma sub_smul (f g h : Series) : (f - g) ⋆ h = f ⋆ h - g ⋆ h := by
  rw [smul_comm, smul_sub, smul_comm h f, smul_comm h g]

lemma smul_zero (f : Series) : f ⋆ (0 : Series) = 0 := by
  funext k; simp [smul_apply]

lemma zero_smul (f : Series) : (0 : Series) ⋆ f = 0 := by
  rw [smul_comm, smul_zero]

lemma smul_const_left (c : ℝ) (f g : Series) : (c • f) ⋆ g = c • (f ⋆ g) := by
  funext k; simp [smul_apply, Finset.mul_sum, mul_assoc]

lemma smul_const_right (c : ℝ) (f g : Series) : f ⋆ (c • g) = c • (f ⋆ g) := by
  rw [smul_comm, smul_const_left, smul_comm]

lemma sconst_smul (c : ℝ) (f : Series) : sconst c ⋆ f = c • f := by
  funext k
  simp only [smul_apply, sconst, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro b _ hb; simp [hb]
  · simp

lemma smul_sconst (f : Series) (c : ℝ) : f ⋆ sconst c = c • f := by
  rw [smul_comm, sconst_smul]

lemma sconst_one_smul (f : Series) : sconst 1 ⋆ f = f := by
  rw [sconst_smul, one_smul]

lemma smul_sconst_one (f : Series) : f ⋆ sconst 1 = f := by
  rw [smul_sconst, one_smul]

lemma sconst_add (a b : ℝ) : sconst (a + b) = sconst a + sconst b := by
  funext k; simp only [sconst, Pi.add_apply]; split_ifs <;> simp

lemma sconst_mul (a b : ℝ) : sconst (a * b) = sconst a ⋆ sconst b := by
  rw [sconst_smul]; funext k; simp only [sconst, Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp

lemma sum_smul {ι : Type*} (s : Finset ι) (f : ι → Series) (g : Series) :
    (∑ i ∈ s, f i) ⋆ g = ∑ i ∈ s, (f i ⋆ g) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero_smul]
  | insert a s ha ih => simp [Finset.sum_insert ha, add_smul, ih]

lemma smul_sum {ι : Type*} (s : Finset ι) (f : Series) (g : ι → Series) :
    f ⋆ (∑ i ∈ s, g i) = ∑ i ∈ s, (f ⋆ g i) := by
  rw [smul_comm, sum_smul]; exact Finset.sum_congr rfl fun i _ => smul_comm _ _

lemma svar_smul_apply (f : Series) (k : ℕ) :
    (svar ⋆ f) k = if k = 0 then 0 else f (k - 1) := by
  simp only [smul_apply, svar]
  cases k with
  | zero => simp
  | succ k =>
    rw [Finset.sum_eq_single 1]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; simp at h

lemma svar_smul_sshift (f : Series) : svar ⋆ sshift f + sconst (f 0) = f := by
  funext k
  cases k with
  | zero => simp [svar_smul_apply, sconst]
  | succ k => simp [svar_smul_apply, sshift, sconst]

lemma sshift_add (f g : Series) : sshift (f + g) = sshift f + sshift g := rfl
lemma sshift_sub (f g : Series) : sshift (f - g) = sshift f - sshift g := rfl
lemma sshift_smul_const (c : ℝ) (f : Series) : sshift (c • f) = c • sshift f := rfl
lemma sshift_sum {ι : Type*} (s : Finset ι) (f : ι → Series) :
    sshift (∑ i ∈ s, f i) = ∑ i ∈ s, sshift (f i) := by
  funext k; simp [sshift]

lemma sshift_sconst (c : ℝ) : sshift (sconst c) = 0 := by
  funext k; simp [sshift, sconst]

lemma sderiv_add (f g : Series) : sderiv (f + g) = sderiv f + sderiv g := by
  funext k; simp [sderiv, mul_add]

lemma sderiv_sub (f g : Series) : sderiv (f - g) = sderiv f - sderiv g := by
  funext k; simp [sderiv, mul_sub]

lemma sderiv_neg (f : Series) : sderiv (-f) = -sderiv f := by
  funext k; simp [sderiv]

lemma sderiv_smul_const (c : ℝ) (f : Series) : sderiv (c • f) = c • sderiv f := by
  funext k; simp [sderiv]; ring

lemma sderiv_sum {ι : Type*} (s : Finset ι) (f : ι → Series) :
    sderiv (∑ i ∈ s, f i) = ∑ i ∈ s, sderiv (f i) := by
  funext k; simp [sderiv, Finset.mul_sum]

lemma sderiv_sconst (c : ℝ) : sderiv (sconst c) = 0 := by
  funext k; simp [sderiv, sconst]

lemma sderiv_svar : sderiv svar = sconst 1 := by
  funext k
  cases k with
  | zero => simp [sderiv, svar, sconst]
  | succ k => simp [sderiv, svar, sconst]

lemma sderiv_smul (f g : Series) :
    sderiv (f ⋆ g) = sderiv f ⋆ g + f ⋆ sderiv g := by
  funext k
  simp only [sderiv, smul_apply, Pi.add_apply, Finset.mul_sum]
  have hsplit :
      ∑ i ∈ range (k + 2), ((k + 1 : ℕ) : ℝ) * (f i * g (k + 1 - i)) =
      ∑ i ∈ range (k + 2), (((i : ℝ) * f i) * g (k + 1 - i) +
        f i * (((k + 1 - i : ℕ) : ℝ) * g (k + 1 - i))) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hik : i ≤ k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hcast : ((k + 1 - i : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) - (i : ℝ) := by
      rw [Nat.cast_sub hik]
    rw [hcast]; ring
  rw [hsplit, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero]
    apply Finset.sum_congr rfl
    intro i _
    have : k + 1 - (i + 1) = k - i := by omega
    rw [this]
  · rw [Finset.sum_range_succ]
    simp only [Nat.sub_self, Nat.cast_zero, zero_mul, mul_zero, add_zero]
    apply Finset.sum_congr rfl
    intro i hi
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hsub : k + 1 - i = (k - i) + 1 := by omega
    rw [hsub]

lemma sscale_add (δ : ℝ) (f g : Series) : sscale δ (f + g) = sscale δ f + sscale δ g := by
  funext k; simp [sscale, mul_add]

lemma sscale_sub (δ : ℝ) (f g : Series) : sscale δ (f - g) = sscale δ f - sscale δ g := by
  funext k; simp [sscale, mul_sub]

lemma sscale_smul_const (δ c : ℝ) (f : Series) : sscale δ (c • f) = c • sscale δ f := by
  funext k; simp [sscale]; ring

lemma sscale_sconst (δ c : ℝ) : sscale δ (sconst c) = sconst c := by
  funext k; unfold sscale sconst; split <;> simp_all

lemma sscale_svar (δ : ℝ) : sscale δ svar = δ • svar := by
  funext k; unfold sscale svar; split <;> simp_all

lemma sscale_mul (δ : ℝ) (f g : Series) : sscale δ (f ⋆ g) = sscale δ f ⋆ sscale δ g := by
  funext k
  simp only [sscale, smul_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hp : δ ^ k = δ ^ i * δ ^ (k - i) := by rw [← pow_add, Nat.add_sub_of_le hik]
  rw [hp]; ring

lemma sscale_sderiv (δ : ℝ) (f : Series) : sderiv (sscale δ f) = δ • sscale δ (sderiv f) := by
  funext k; simp [sderiv, sscale, pow_succ]; ring

lemma sT_sym1 (u v w : Fin 5 → Series) : sT u v w = sT v u w := by
  unfold sT; apply Finset.sum_congr rfl; intro i _; rw [smul_comm (u i) (v i)]

lemma sT_sym2 (u v w : Fin 5 → Series) : sT u v w = sT u w v := by
  unfold sT; apply Finset.sum_congr rfl; intro i _
  rw [smul_assoc, smul_comm (v i) (w i), ← smul_assoc]

lemma sP_eq_sT (u : Fin 5 → Series) : sP u = sT u u u := rfl

lemma sderiv_sT (u v w : Fin 5 → Series) :
    sderiv (sT u v w) =
      sT (fun i => sderiv (u i)) v w + sT u (fun i => sderiv (v i)) w +
      sT u v (fun i => sderiv (w i)) := by
  unfold sT
  rw [sderiv_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [sderiv_smul, sderiv_smul, add_smul]

lemma sderiv_sP (u : Fin 5 → Series) :
    sderiv (sP u) = (3 : ℝ) • sT u u (fun i => sderiv (u i)) := by
  rw [sP_eq_sT, sderiv_sT, sT_sym1 (fun i => sderiv (u i)) u u,
    sT_sym2 u (fun i => sderiv (u i)) u]
  funext k; simp; ring

/-! ### Wiener norm and summability -/

def WMem (r : ℝ) (f : Series) : Prop := Summable (fun k => |f k| * r ^ k)
def wnorm (r : ℝ) (f : Series) : ℝ := ∑' k, |f k| * r ^ k

lemma wnorm_nonneg {r : ℝ} (hr : 0 ≤ r) (f : Series) : 0 ≤ wnorm r f :=
  tsum_nonneg fun k => mul_nonneg (abs_nonneg _) (pow_nonneg hr k)

lemma wmem_mono {r ρ : ℝ} (hr : 0 ≤ r) (hrρ : r ≤ ρ) {f : Series} (hf : WMem ρ f) :
    WMem r f :=
  hf.of_nonneg_of_le (fun k => mul_nonneg (abs_nonneg _) (pow_nonneg hr k))
    (fun k => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hrρ k) (abs_nonneg _))

lemma wnorm_mono {r ρ : ℝ} (hr : 0 ≤ r) (hrρ : r ≤ ρ) {f : Series} (hf : WMem ρ f) :
    wnorm r f ≤ wnorm ρ f :=
  (wmem_mono hr hrρ hf).tsum_le_tsum
    (fun k => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hrρ k) (abs_nonneg _)) hf

lemma abs_term_le_wnorm {r : ℝ} (hr : 0 ≤ r) {f : Series} (hf : WMem r f) (k : ℕ) :
    |f k| * r ^ k ≤ wnorm r f :=
  hf.le_tsum k (fun j _ => mul_nonneg (abs_nonneg _) (pow_nonneg hr j))

lemma abs_eval0_le_wnorm {r : ℝ} (hr : 0 ≤ r) {f : Series} (hf : WMem r f) :
    |f 0| ≤ wnorm r f := by
  simpa using abs_term_le_wnorm hr hf 0

lemma sum_range_le_wnorm {r : ℝ} (hr : 0 ≤ r) {f : Series} (hf : WMem r f) (N : ℕ) :
    ∑ k ∈ range N, |f k| * r ^ k ≤ wnorm r f :=
  hf.sum_le_tsum (range N) fun k _ => mul_nonneg (abs_nonneg _) (pow_nonneg hr k)

lemma wmem_of_sum_range_le {r C : ℝ} (hr : 0 ≤ r) {f : Series}
    (h : ∀ N, ∑ k ∈ range N, |f k| * r ^ k ≤ C) : WMem r f ∧ wnorm r f ≤ C := by
  have hs : WMem r f :=
    summable_of_sum_range_le (fun k => mul_nonneg (abs_nonneg _) (pow_nonneg hr k)) h
  exact ⟨hs, hs.tsum_le_of_sum_range_le h⟩

lemma wmem_zero (r : ℝ) : WMem r 0 := by
  unfold WMem; simp

lemma wnorm_zero (r : ℝ) : wnorm r 0 = 0 := by
  unfold wnorm; simp

lemma wmem_sconst (r c : ℝ) : WMem r (sconst c) := by
  refine summable_of_ne_finset_zero (s := {0}) ?_
  intro k hk
  simp only [Finset.mem_singleton] at hk
  simp [sconst, hk]

lemma wnorm_sconst (r c : ℝ) : wnorm r (sconst c) = |c| := by
  unfold wnorm
  rw [tsum_eq_single 0]
  · simp [sconst]
  · intro k hk; simp [sconst, hk]

lemma wmem_svar (r : ℝ) : WMem r svar := by
  refine summable_of_ne_finset_zero (s := {1}) ?_
  intro k hk
  simp only [Finset.mem_singleton] at hk
  simp [svar, hk]

lemma wnorm_svar (r : ℝ) : wnorm r svar = r := by
  unfold wnorm
  rw [tsum_eq_single 1]
  · simp [svar]
  · intro k hk; simp [svar, hk]

lemma wmem_add {r : ℝ} (hr : 0 ≤ r) {f g : Series} (hf : WMem r f) (hg : WMem r g) :
    WMem r (f + g) := by
  refine (hf.add hg).of_nonneg_of_le
    (fun k => mul_nonneg (abs_nonneg _) (pow_nonneg hr k)) fun k => ?_
  calc |(f + g) k| * r ^ k ≤ (|f k| + |g k|) * r ^ k :=
        mul_le_mul_of_nonneg_right (abs_add_le (f k) (g k)) (pow_nonneg hr k)
    _ = |f k| * r ^ k + |g k| * r ^ k := add_mul _ _ _

lemma wnorm_add {r : ℝ} (hr : 0 ≤ r) {f g : Series} (hf : WMem r f) (hg : WMem r g) :
    wnorm r (f + g) ≤ wnorm r f + wnorm r g := by
  unfold wnorm
  rw [← hf.tsum_add hg]
  refine (wmem_add hr hf hg).tsum_le_tsum (fun k => ?_) (hf.add hg)
  calc |(f + g) k| * r ^ k ≤ (|f k| + |g k|) * r ^ k :=
        mul_le_mul_of_nonneg_right (abs_add_le (f k) (g k)) (pow_nonneg hr k)
    _ = |f k| * r ^ k + |g k| * r ^ k := add_mul _ _ _

lemma wmem_neg {r : ℝ} {f : Series} (hf : WMem r f) : WMem r (-f) := by
  unfold WMem at hf ⊢; simpa using hf

lemma wnorm_neg (r : ℝ) (f : Series) : wnorm r (-f) = wnorm r f := by
  unfold wnorm; simp

lemma wmem_sub {r : ℝ} (hr : 0 ≤ r) {f g : Series} (hf : WMem r f) (hg : WMem r g) :
    WMem r (f - g) := by
  rw [sub_eq_add_neg]; exact wmem_add hr hf (wmem_neg hg)

lemma wnorm_sub {r : ℝ} (hr : 0 ≤ r) {f g : Series} (hf : WMem r f) (hg : WMem r g) :
    wnorm r (f - g) ≤ wnorm r f + wnorm r g := by
  rw [sub_eq_add_neg]; simpa [wnorm_neg] using wnorm_add hr hf (wmem_neg hg)

lemma wmem_smul_const {r : ℝ} (c : ℝ) {f : Series} (hf : WMem r f) : WMem r (c • f) := by
  have := hf.mul_left |c|
  refine this.congr fun k => ?_
  simp [abs_mul, mul_assoc]

lemma wnorm_smul_const (r c : ℝ) (f : Series) : wnorm r (c • f) = |c| * wnorm r f := by
  unfold wnorm
  rw [← tsum_mul_left]
  congr 1; funext k; simp [abs_mul, mul_assoc]

lemma wmem_sum {ι : Type*} {r : ℝ} (hr : 0 ≤ r) (s : Finset ι) (f : ι → Series)
    (hf : ∀ i ∈ s, WMem r (f i)) : WMem r (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using wmem_zero r
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact wmem_add hr (hf a (mem_insert_self a s))
      (ih fun i hi => hf i (mem_insert_of_mem hi))

lemma wnorm_sum {ι : Type*} {r : ℝ} (hr : 0 ≤ r) (s : Finset ι) (f : ι → Series)
    (hf : ∀ i ∈ s, WMem r (f i)) :
    wnorm r (∑ i ∈ s, f i) ≤ ∑ i ∈ s, wnorm r (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [wnorm_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have h1 := hf a (mem_insert_self a s)
    have h2 := wmem_sum hr s f fun i hi => hf i (mem_insert_of_mem hi)
    exact (wnorm_add hr h1 h2).trans
      (by linarith [ih fun i hi => hf i (mem_insert_of_mem hi)])

/-- Partial-sum Cauchy product inequality in the Wiener norm. -/
lemma sum_range_mul_le {r : ℝ} (hr : 0 ≤ r) (f g : Series) (N : ℕ) :
    ∑ k ∈ range N, |(f ⋆ g) k| * r ^ k ≤
      (∑ i ∈ range N, |f i| * r ^ i) * (∑ j ∈ range N, |g j| * r ^ j) := by
  have h1 : ∀ k ∈ range N, |(f ⋆ g) k| * r ^ k ≤
      ∑ i ∈ range (k + 1), (|f i| * r ^ i) * (|g (k - i)| * r ^ (k - i)) := by
    intro k _
    calc |(f ⋆ g) k| * r ^ k
        ≤ (∑ i ∈ range (k + 1), |f i * g (k - i)|) * r ^ k :=
          mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (pow_nonneg hr k)
      _ = ∑ i ∈ range (k + 1), |f i * g (k - i)| * r ^ k := Finset.sum_mul _ _ _
      _ = ∑ i ∈ range (k + 1), (|f i| * r ^ i) * (|g (k - i)| * r ^ (k - i)) := by
          apply Finset.sum_congr rfl
          intro i hi
          have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have hp : r ^ k = r ^ i * r ^ (k - i) := by rw [← pow_add, Nat.add_sub_of_le hik]
          rw [abs_mul, hp]; ring
  calc ∑ k ∈ range N, |(f ⋆ g) k| * r ^ k
      ≤ ∑ k ∈ range N, ∑ i ∈ range (k + 1), (|f i| * r ^ i) * (|g (k - i)| * r ^ (k - i)) :=
        Finset.sum_le_sum h1
    _ ≤ ∑ p ∈ range N ×ˢ range N, (|f p.1| * r ^ p.1) * (|g p.2| * r ^ p.2) := by
        rw [Finset.sum_sigma']
        let φ : (Σ k : ℕ, ℕ) → ℕ × ℕ := fun p => (p.2, p.1 - p.2)
        have hinj : Set.InjOn φ (↑((range N).sigma fun k => range (k + 1))) := by
          rintro ⟨k₁, i₁⟩ h₁ ⟨k₂, i₂⟩ h₂ heq
          simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range] at h₁ h₂
          simp only [φ, Prod.mk.injEq] at heq
          exact Sigma.ext (by dsimp at *; omega) (heq_of_eq (by dsimp at *; omega))
        have himg : ((range N).sigma fun k => range (k + 1)).image φ ⊆ range N ×ˢ range N := by
          intro p hp
          rcases Finset.mem_image.mp hp with ⟨⟨k, i⟩, hki, rfl⟩
          simp only [Finset.mem_sigma, Finset.mem_range] at hki
          simp only [φ, Finset.mem_product, Finset.mem_range]
          omega
        calc ∑ p ∈ (range N).sigma fun k => range (k + 1),
              (|f p.2| * r ^ p.2) * (|g (p.1 - p.2)| * r ^ (p.1 - p.2))
            = ∑ p ∈ ((range N).sigma fun k => range (k + 1)).image φ,
              (|f p.1| * r ^ p.1) * (|g p.2| * r ^ p.2) := by
                rw [Finset.sum_image hinj]
          _ ≤ ∑ p ∈ range N ×ˢ range N, (|f p.1| * r ^ p.1) * (|g p.2| * r ^ p.2) := by
                refine Finset.sum_le_sum_of_subset_of_nonneg himg fun p _ _ => ?_
                exact mul_nonneg (mul_nonneg (abs_nonneg _) (pow_nonneg hr _))
                  (mul_nonneg (abs_nonneg _) (pow_nonneg hr _))
    _ = (∑ i ∈ range N, |f i| * r ^ i) * (∑ j ∈ range N, |g j| * r ^ j) := by
        rw [Finset.sum_product, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by dsimp only; rw [← Finset.mul_sum]

lemma wmem_and_wnorm_mul {r : ℝ} (hr : 0 ≤ r) {f g : Series}
    (hf : WMem r f) (hg : WMem r g) :
    WMem r (f ⋆ g) ∧ wnorm r (f ⋆ g) ≤ wnorm r f * wnorm r g := by
  apply wmem_of_sum_range_le hr
  intro N
  calc ∑ k ∈ range N, |(f ⋆ g) k| * r ^ k
      ≤ (∑ i ∈ range N, |f i| * r ^ i) * (∑ j ∈ range N, |g j| * r ^ j) :=
        sum_range_mul_le hr f g N
    _ ≤ wnorm r f * wnorm r g :=
        mul_le_mul (sum_range_le_wnorm hr hf N) (sum_range_le_wnorm hr hg N)
          (Finset.sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) (pow_nonneg hr j))
          (wnorm_nonneg hr f)

lemma wmem_mul {r : ℝ} (hr : 0 ≤ r) {f g : Series} (hf : WMem r f) (hg : WMem r g) :
    WMem r (f ⋆ g) := (wmem_and_wnorm_mul hr hf hg).1

lemma wnorm_mul {r : ℝ} (hr : 0 ≤ r) {f g : Series} (hf : WMem r f) (hg : WMem r g) :
    wnorm r (f ⋆ g) ≤ wnorm r f * wnorm r g := (wmem_and_wnorm_mul hr hf hg).2

lemma wmem_and_wnorm_sshift {r : ℝ} (hr : 0 < r) {f : Series} (hf : WMem r f) :
    WMem r (sshift f) ∧ wnorm r (sshift f) ≤ (1 / r) * wnorm r f := by
  apply wmem_of_sum_range_le hr.le
  intro N
  have h1 : r * ∑ k ∈ range N, |sshift f k| * r ^ k ≤ wnorm r f := by
    rw [Finset.mul_sum]
    calc ∑ k ∈ range N, r * (|f (k + 1)| * r ^ k)
        = ∑ k ∈ range N, |f (k + 1)| * r ^ (k + 1) := by
          apply Finset.sum_congr rfl; intro k _; rw [pow_succ]; ring
      _ ≤ ∑ k ∈ range (N + 1), |f k| * r ^ k := by
          rw [Finset.sum_range_succ']
          linarith [mul_nonneg (abs_nonneg (f 0)) (pow_nonneg hr.le 0)]
      _ ≤ wnorm r f := sum_range_le_wnorm hr.le hf (N + 1)
  have h2 := (le_div_iff₀' hr).mpr h1
  simpa [one_div, div_eq_inv_mul] using h2

lemma wmem_sshift {r : ℝ} (hr : 0 < r) {f : Series} (hf : WMem r f) : WMem r (sshift f) :=
  (wmem_and_wnorm_sshift hr hf).1

lemma wnorm_sshift {r : ℝ} (hr : 1 ≤ r) {f : Series} (hf : WMem r f) :
    wnorm r (sshift f) ≤ wnorm r f := by
  have hr0 : 0 < r := by linarith
  have h1 := (wmem_and_wnorm_sshift hr0 hf).2
  have h2 : 1 / r ≤ 1 := (div_le_one hr0).mpr hr
  calc wnorm r (sshift f) ≤ (1 / r) * wnorm r f := h1
    _ ≤ 1 * wnorm r f := mul_le_mul_of_nonneg_right h2 (wnorm_nonneg hr0.le f)
    _ = wnorm r f := one_mul _

/-- Elementary bound `m * θ^(m-1) ≤ 1 / (1 - θ)` for `0 ≤ θ < 1` and `m ≥ 1`. -/
lemma nat_mul_pow_le_inv_one_sub {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < 1) (m : ℕ) :
    ((m + 1 : ℕ) : ℝ) * θ ^ m ≤ 1 / (1 - θ) := by
  have hpos : 0 < 1 - θ := sub_pos.mpr h1
  rw [le_div_iff₀ hpos]
  have hgeom : (∑ j ∈ range (m + 1), θ ^ j) * (1 - θ) = 1 - θ ^ (m + 1) := by
    have := geom_sum_mul θ (m + 1)
    linarith
  have hle : ((m + 1 : ℕ) : ℝ) * θ ^ m ≤ ∑ j ∈ range (m + 1), θ ^ j := by
    have : ((m + 1 : ℕ) : ℝ) * θ ^ m = ∑ _j ∈ range (m + 1), θ ^ m := by
      simp [Finset.sum_const, nsmul_eq_mul]
    rw [this]
    refine Finset.sum_le_sum fun j hj => ?_
    exact pow_le_pow_of_le_one h0 h1.le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
  calc ((m + 1 : ℕ) : ℝ) * θ ^ m * (1 - θ)
      ≤ (∑ j ∈ range (m + 1), θ ^ j) * (1 - θ) :=
        mul_le_mul_of_nonneg_right hle hpos.le
    _ = 1 - θ ^ (m + 1) := hgeom
    _ ≤ 1 := by linarith [pow_nonneg h0 (m + 1)]

lemma wmem_and_wnorm_sderiv {r ρ : ℝ} (hr : 0 ≤ r) (hrρ : r < ρ) {f : Series} (hf : WMem ρ f) :
    WMem r (sderiv f) ∧ wnorm r (sderiv f) ≤ (1 / (ρ - r)) * wnorm ρ f := by
  have hρ : 0 < ρ := lt_of_le_of_lt hr hrρ
  have hθ0 : 0 ≤ r / ρ := div_nonneg hr hρ.le
  have hθ1 : r / ρ < 1 := (div_lt_one hρ).mpr hrρ
  apply wmem_of_sum_range_le hr
  intro N
  have hterm : ∀ k ∈ range N,
      |sderiv f k| * r ^ k ≤ (1 / (ρ - r)) * (|f (k + 1)| * ρ ^ (k + 1)) := by
    intro k _
    have hpow : ((k + 1 : ℕ) : ℝ) * (r / ρ) ^ k ≤ 1 / (1 - r / ρ) :=
      nat_mul_pow_le_inv_one_sub hθ0 hθ1 k
    have hdiv : 1 / (1 - r / ρ) = ρ / (ρ - r) := by
      have hne : ρ ≠ 0 := hρ.ne'
      have hne2 : ρ - r ≠ 0 := (sub_pos.mpr hrρ).ne'
      field_simp
    rw [hdiv] at hpow
    have hmul : ((k + 1 : ℕ) : ℝ) * r ^ k ≤ (1 / (ρ - r)) * ρ ^ (k + 1) := by
      have h1 := mul_le_mul_of_nonneg_right hpow (pow_nonneg hρ.le k)
      rw [mul_assoc, div_pow, div_mul_cancel₀ _ (pow_ne_zero k hρ.ne')] at h1
      calc ((k + 1 : ℕ) : ℝ) * r ^ k ≤ ρ / (ρ - r) * ρ ^ k := h1
        _ = (1 / (ρ - r)) * ρ ^ (k + 1) := by rw [pow_succ]; ring
    simp only [sderiv, abs_mul, Nat.abs_cast]
    calc ((k + 1 : ℕ) : ℝ) * |f (k + 1)| * r ^ k
        = |f (k + 1)| * (((k + 1 : ℕ) : ℝ) * r ^ k) := by ring
      _ ≤ |f (k + 1)| * ((1 / (ρ - r)) * ρ ^ (k + 1)) :=
          mul_le_mul_of_nonneg_left hmul (abs_nonneg _)
      _ = (1 / (ρ - r)) * (|f (k + 1)| * ρ ^ (k + 1)) := by ring
  calc ∑ k ∈ range N, |sderiv f k| * r ^ k
      ≤ ∑ k ∈ range N, (1 / (ρ - r)) * (|f (k + 1)| * ρ ^ (k + 1)) := Finset.sum_le_sum hterm
    _ = (1 / (ρ - r)) * ∑ k ∈ range N, |f (k + 1)| * ρ ^ (k + 1) := (Finset.mul_sum _ _ _).symm
    _ ≤ (1 / (ρ - r)) * ∑ k ∈ range (N + 1), |f k| * ρ ^ k := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [Finset.sum_range_succ']
        linarith [mul_nonneg (abs_nonneg (f 0)) (pow_nonneg hρ.le 0)]
    _ ≤ (1 / (ρ - r)) * wnorm ρ f :=
        mul_le_mul_of_nonneg_left (sum_range_le_wnorm hρ.le hf (N + 1)) (by positivity)

lemma wmem_sderiv {r ρ : ℝ} (hr : 0 ≤ r) (hrρ : r < ρ) {f : Series} (hf : WMem ρ f) :
    WMem r (sderiv f) := (wmem_and_wnorm_sderiv hr hrρ hf).1

lemma wnorm_sderiv {r ρ : ℝ} (hr : 0 ≤ r) (hrρ : r < ρ) {f : Series} (hf : WMem ρ f) :
    wnorm r (sderiv f) ≤ (1 / (ρ - r)) * wnorm ρ f := (wmem_and_wnorm_sderiv hr hrρ hf).2

lemma wmem_and_wnorm_sshift_sderiv {r ρ : ℝ} (hr : 1 ≤ r) (hrρ : r < ρ)
    {f : Series} (hf : WMem ρ f) :
    WMem r (sshift (sderiv f)) ∧ wnorm r (sshift (sderiv f)) ≤ (1 / (ρ - r)) * wnorm ρ f := by
  have hd := wmem_and_wnorm_sderiv (by linarith : 0 ≤ r) hrρ hf
  exact ⟨wmem_sshift (by linarith) hd.1, (wnorm_sshift hr hd.1).trans hd.2⟩

/-- Rescaling `sscale δ f` contracts the non-constant tail linearly in `δ`. -/
lemma wmem_and_wnorm_sscale {δ R ρ₀ : ℝ} (hδ : 0 ≤ δ) (hR : 0 ≤ R) (hρ₀ : 0 < ρ₀)
    (hle : δ * R ≤ ρ₀) {f : Series} (hf : WMem ρ₀ f) :
    WMem R (sscale δ f) ∧
      wnorm R (sscale δ f - sconst (f 0)) ≤ (δ * R / ρ₀) * wnorm ρ₀ f := by
  have hs : WMem R (sscale δ f) := by
    have h1 := wmem_mono (mul_nonneg hδ hR) hle hf
    refine h1.congr fun k => ?_
    simp [sscale, abs_mul, abs_pow, abs_of_nonneg hδ, mul_pow]
    ring
  refine ⟨hs, ?_⟩
  have hsub := wmem_sub hR hs (wmem_sconst R (f 0))
  refine hsub.tsum_le_of_sum_range_le fun N => ?_
  have hterm : ∀ k ∈ range N,
      |(sscale δ f - sconst (f 0)) k| * R ^ k ≤
        (δ * R / ρ₀) * (|f k| * ρ₀ ^ k) := by
    intro k _
    cases k with
    | zero =>
      simp only [Pi.sub_apply, sscale, pow_zero, one_mul, sconst, ↓reduceIte, sub_self, abs_zero,
        zero_mul]
      positivity
    | succ k =>
      simp only [Pi.sub_apply, sscale, sconst, Nat.succ_ne_zero, ↓reduceIte, sub_zero, abs_mul,
        abs_pow, abs_of_nonneg hδ]
      have hq0 : 0 ≤ δ * R / ρ₀ := by positivity
      have hq1 : δ * R / ρ₀ ≤ 1 := (div_le_one hρ₀).mpr hle
      have hpow : (δ * R / ρ₀) ^ (k + 1) ≤ δ * R / ρ₀ := by
        rw [pow_succ']
        calc (δ * R / ρ₀) * (δ * R / ρ₀) ^ k ≤ (δ * R / ρ₀) * 1 :=
              mul_le_mul_of_nonneg_left (pow_le_one₀ hq0 hq1) hq0
          _ = δ * R / ρ₀ := mul_one _
      have hmul : δ ^ (k + 1) * R ^ (k + 1) ≤ (δ * R / ρ₀) * ρ₀ ^ (k + 1) := by
        have h1 := mul_le_mul_of_nonneg_right hpow (pow_nonneg hρ₀.le (k + 1))
        rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero (k + 1) hρ₀.ne'), mul_pow] at h1
        exact h1
      calc δ ^ (k + 1) * |f (k + 1)| * R ^ (k + 1)
          = |f (k + 1)| * (δ ^ (k + 1) * R ^ (k + 1)) := by ring
        _ ≤ |f (k + 1)| * ((δ * R / ρ₀) * ρ₀ ^ (k + 1)) :=
            mul_le_mul_of_nonneg_left hmul (abs_nonneg _)
        _ = (δ * R / ρ₀) * (|f (k + 1)| * ρ₀ ^ (k + 1)) := by ring
  calc ∑ k ∈ range N, |(sscale δ f - sconst (f 0)) k| * R ^ k
      ≤ ∑ k ∈ range N, (δ * R / ρ₀) * (|f k| * ρ₀ ^ k) := Finset.sum_le_sum hterm
    _ = (δ * R / ρ₀) * ∑ k ∈ range N, |f k| * ρ₀ ^ k := (Finset.mul_sum _ _ _).symm
    _ ≤ (δ * R / ρ₀) * wnorm ρ₀ f :=
        mul_le_mul_of_nonneg_left (sum_range_le_wnorm hρ₀.le hf N) (by positivity)

lemma wnorm_sscale_le {δ R ρ₀ : ℝ} (hδ : 0 ≤ δ) (hR : 0 ≤ R) (hle : δ * R ≤ ρ₀)
    {f : Series} (hf : WMem ρ₀ f) :
    wnorm R (sscale δ f) ≤ wnorm ρ₀ f := by
  have h1 := wnorm_mono (mul_nonneg hδ hR) hle hf
  have heq : wnorm R (sscale δ f) = wnorm (δ * R) f := by
    unfold wnorm
    congr 1; funext k
    simp [sscale, abs_mul, abs_pow, abs_of_nonneg hδ, mul_pow]; ring
  rw [heq]; exact h1

/-! ### Formal reciprocal `sinv` and cube root `scbrt` in `Series` -/

def sinv (f : Series) : Series
  | 0 => (f 0)⁻¹
  | k + 1 => -(f 0)⁻¹ * ∑ j ∈ range (k + 1), f (j + 1) * sinv f (k - j)

lemma sinv_zero (f : Series) : sinv f 0 = (f 0)⁻¹ := by rw [sinv]

lemma smul_sinv {f : Series} (hf0 : f 0 ≠ 0) : f ⋆ sinv f = sconst 1 := by
  funext k
  cases k with
  | zero => simp [smul_apply, sinv, sconst, mul_inv_cancel₀ hf0]
  | succ k =>
    simp only [smul_apply, sconst, Nat.succ_ne_zero, ↓reduceIte]
    rw [Finset.sum_range_succ']
    simp only [Nat.sub_zero, sinv]
    have hsub : ∀ j ∈ range (k + 1), k + 1 - (j + 1) = k - j := fun j _ => by omega
    rw [Finset.sum_congr rfl fun j hj => by rw [hsub j hj]]
    field_simp [hf0]
    ring

lemma wmem_and_wnorm_sinv {r : ℝ} (hr : 0 ≤ r) {f : Series} (hf0 : f 0 ≠ 0)
    (hf : WMem r f) (htail : wnorm r (f - sconst (f 0)) ≤ |f 0| / 2) :
    WMem r (sinv f) ∧ wnorm r (sinv f) ≤ 2 / |f 0| := by
  have ha0 : 0 < |f 0| := abs_pos.mpr hf0
  have hsub := wmem_sub hr hf (wmem_sconst r (f 0))
  apply wmem_of_sum_range_le hr
  intro N
  induction N with
  | zero => simp; positivity
  | succ N ih =>
    rw [Finset.sum_range_succ']
    simp only [sinv, pow_zero, mul_one, abs_inv]
    have hstep : ∑ k ∈ range N,
        |-(f 0)⁻¹ * ∑ j ∈ range (k + 1), f (j + 1) * sinv f (k - j)| * r ^ (k + 1) ≤
        |f 0|⁻¹ * wnorm r (f - sconst (f 0)) * ∑ l ∈ range N, |sinv f l| * r ^ l := by
      have hterm : ∀ k ∈ range N,
          |-(f 0)⁻¹ * ∑ j ∈ range (k + 1), f (j + 1) * sinv f (k - j)| * r ^ (k + 1) ≤
          |f 0|⁻¹ * ∑ j ∈ range (k + 1),
            (|(f - sconst (f 0)) (j + 1)| * r ^ (j + 1)) * (|sinv f (k - j)| * r ^ (k - j)) := by
        intro k _
        rw [abs_mul, abs_neg, abs_inv, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc |∑ j ∈ range (k + 1), f (j + 1) * sinv f (k - j)| * r ^ (k + 1)
            ≤ (∑ j ∈ range (k + 1), |f (j + 1) * sinv f (k - j)|) * r ^ (k + 1) :=
              mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (pow_nonneg hr _)
          _ = ∑ j ∈ range (k + 1), |f (j + 1) * sinv f (k - j)| * r ^ (k + 1) :=
              Finset.sum_mul _ _ _
          _ = ∑ j ∈ range (k + 1),
                (|(f - sconst (f 0)) (j + 1)| * r ^ (j + 1)) * (|sinv f (k - j)| * r ^ (k - j)) := by
              apply Finset.sum_congr rfl
              intro j hj
              have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
              have hp : r ^ (k + 1) = r ^ (j + 1) * r ^ (k - j) := by
                rw [← pow_add]; congr 1; omega
              simp only [Pi.sub_apply, sconst, Nat.succ_ne_zero, ↓reduceIte, sub_zero, abs_mul, hp]
              ring
      calc ∑ k ∈ range N,
              |-(f 0)⁻¹ * ∑ j ∈ range (k + 1), f (j + 1) * sinv f (k - j)| * r ^ (k + 1)
          ≤ ∑ k ∈ range N, |f 0|⁻¹ * ∑ j ∈ range (k + 1),
              (|(f - sconst (f 0)) (j + 1)| * r ^ (j + 1)) * (|sinv f (k - j)| * r ^ (k - j)) :=
            Finset.sum_le_sum hterm
        _ = |f 0|⁻¹ * ∑ k ∈ range N, ∑ j ∈ range (k + 1),
              (|(f - sconst (f 0)) (j + 1)| * r ^ (j + 1)) * (|sinv f (k - j)| * r ^ (k - j)) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ |f 0|⁻¹ * ((∑ j ∈ range (N + 1), |(f - sconst (f 0)) j| * r ^ j) *
              (∑ l ∈ range N, |sinv f l| * r ^ l)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [Finset.sum_sigma']
            let φ : (Σ k : ℕ, ℕ) → ℕ × ℕ := fun p => (p.2 + 1, p.1 - p.2)
            have hinj : Set.InjOn φ (↑((range N).sigma fun k => range (k + 1))) := by
              rintro ⟨k₁, j₁⟩ h₁ ⟨k₂, j₂⟩ h₂ heq
              simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range] at h₁ h₂
              simp only [φ, Prod.mk.injEq] at heq
              exact Sigma.ext (by dsimp at *; omega) (heq_of_eq (by dsimp at *; omega))
            have himg : ((range N).sigma fun k => range (k + 1)).image φ ⊆
                range (N + 1) ×ˢ range N := by
              intro p hp
              rcases Finset.mem_image.mp hp with ⟨⟨k, j⟩, hkj, rfl⟩
              simp only [Finset.mem_sigma, Finset.mem_range] at hkj
              simp only [φ, Finset.mem_product, Finset.mem_range]
              omega
            calc ∑ p ∈ (range N).sigma fun k => range (k + 1),
                  (|(f - sconst (f 0)) (p.2 + 1)| * r ^ (p.2 + 1)) *
                  (|sinv f (p.1 - p.2)| * r ^ (p.1 - p.2))
                = ∑ p ∈ ((range N).sigma fun k => range (k + 1)).image φ,
                  (|(f - sconst (f 0)) p.1| * r ^ p.1) * (|sinv f p.2| * r ^ p.2) := by
                    rw [Finset.sum_image hinj]
              _ ≤ ∑ p ∈ range (N + 1) ×ˢ range N,
                  (|(f - sconst (f 0)) p.1| * r ^ p.1) * (|sinv f p.2| * r ^ p.2) := by
                    refine Finset.sum_le_sum_of_subset_of_nonneg himg fun p _ _ => ?_
                    positivity
              _ = (∑ j ∈ range (N + 1), |(f - sconst (f 0)) j| * r ^ j) *
                  (∑ l ∈ range N, |sinv f l| * r ^ l) := by
                    rw [Finset.sum_product, Finset.sum_mul]
                    exact Finset.sum_congr rfl fun j _ => by dsimp only; rw [← Finset.mul_sum]
        _ ≤ |f 0|⁻¹ * (wnorm r (f - sconst (f 0)) * ∑ l ∈ range N, |sinv f l| * r ^ l) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (sum_range_le_wnorm hr hsub (N + 1))
              (Finset.sum_nonneg fun l _ => mul_nonneg (abs_nonneg _) (pow_nonneg hr l)))
              (by positivity)
        _ = |f 0|⁻¹ * wnorm r (f - sconst (f 0)) * ∑ l ∈ range N, |sinv f l| * r ^ l := by ring
    have hprod : |f 0|⁻¹ * wnorm r (f - sconst (f 0)) ≤ 1 / 2 := by
      calc |f 0|⁻¹ * wnorm r (f - sconst (f 0)) ≤ |f 0|⁻¹ * (|f 0| / 2) :=
            mul_le_mul_of_nonneg_left htail (by positivity)
        _ = 1 / 2 := by field_simp [ha0.ne']
    have hhalf : |f 0|⁻¹ * wnorm r (f - sconst (f 0)) * ∑ l ∈ range N, |sinv f l| * r ^ l ≤
        (1 / 2) * (2 / |f 0|) :=
      mul_le_mul hprod ih
        (Finset.sum_nonneg fun l _ => mul_nonneg (abs_nonneg _) (pow_nonneg hr l)) (by norm_num)
    have heq2 : |f 0|⁻¹ + (1 / 2 : ℝ) * (2 / |f 0|) = 2 / |f 0| := by field_simp [ha0.ne']; ring
    linarith

/-- Formal series `u` with `u 0 = 0` solving `(1 + u)^3 = 1 + h` (for `h 0 = 0`),
defined by `u (k + 1) = (1/3) * (h (k + 1) - 3 (u^2) (k + 1) - (u^3) (k + 1))`. -/
def scbrtTail (h : Series) : Series
  | 0 => 0
  | k + 1 =>
    (1 / 3 : ℝ) * (h (k + 1)
      - 3 * (∑ i : Fin k, scbrtTail h (i.1 + 1) * scbrtTail h (k - i.1))
      - (∑ i : Fin k, ∑ j : Fin (k - 1 - i.1),
          scbrtTail h (i.1 + 1) * scbrtTail h (j.1 + 1) * scbrtTail h (k - 1 - i.1 - j.1)))
termination_by k => k
decreasing_by
  · have := i.isLt; omega
  · have := i.isLt; omega
  · have := i.isLt; omega
  · have := i.isLt; have := j.isLt; omega
  · have := i.isLt; have := j.isLt; omega

lemma scbrtTail_zero (h : Series) : scbrtTail h 0 = 0 := by rw [scbrtTail]

lemma scbrtTail_succ_eq (h : Series) (k : ℕ) :
    scbrtTail h (k + 1) =
      (1 / 3 : ℝ) * (h (k + 1)
        - 3 * (∑ i ∈ range k, scbrtTail h (i + 1) * scbrtTail h (k - i))
        - (∑ i ∈ range k, ∑ j ∈ range (k - 1 - i),
            scbrtTail h (i + 1) * scbrtTail h (j + 1) * scbrtTail h (k - 1 - i - j))) := by
  rw [scbrtTail]
  have h1 : (∑ i : Fin k, scbrtTail h (i.1 + 1) * scbrtTail h (k - i.1)) =
      ∑ i ∈ range k, scbrtTail h (i + 1) * scbrtTail h (k - i) :=
    Fin.sum_univ_eq_sum_range (fun i => scbrtTail h (i + 1) * scbrtTail h (k - i)) k
  have h2 : (∑ i : Fin k, ∑ j : Fin (k - 1 - i.1),
        scbrtTail h (i.1 + 1) * scbrtTail h (j.1 + 1) * scbrtTail h (k - 1 - i.1 - j.1)) =
      ∑ i ∈ range k, ∑ j ∈ range (k - 1 - i),
        scbrtTail h (i + 1) * scbrtTail h (j + 1) * scbrtTail h (k - 1 - i - j) := by
    have hinner : ∀ i : Fin k,
        (∑ j : Fin (k - 1 - i.1),
          scbrtTail h (i.1 + 1) * scbrtTail h (j.1 + 1) * scbrtTail h (k - 1 - i.1 - j.1)) =
        ∑ j ∈ range (k - 1 - i.1),
          scbrtTail h (i.1 + 1) * scbrtTail h (j + 1) * scbrtTail h (k - 1 - i.1 - j) := fun i =>
      Fin.sum_univ_eq_sum_range
        (fun j => scbrtTail h (i.1 + 1) * scbrtTail h (j + 1) * scbrtTail h (k - 1 - i.1 - j)) _
    simp_rw [hinner]
    exact Fin.sum_univ_eq_sum_range
      (fun i => ∑ j ∈ range (k - 1 - i),
        scbrtTail h (i + 1) * scbrtTail h (j + 1) * scbrtTail h (k - 1 - i - j)) k
  rw [h1, h2]

lemma scbrtTail_sq_succ (h : Series) (k : ℕ) :
    (scbrtTail h ⋆ scbrtTail h) (k + 1) =
      ∑ i ∈ range k, scbrtTail h (i + 1) * scbrtTail h (k - i) := by
  simp only [smul_apply]
  rw [Finset.sum_range_succ', Finset.sum_range_succ]
  simp only [scbrtTail_zero, zero_mul, mul_zero, add_zero, Nat.sub_self]
  apply Finset.sum_congr rfl
  intro i hi
  have hik : i < k := Finset.mem_range.mp hi
  have : k + 1 - (i + 1) = k - i := by omega
  rw [this]

lemma scbrtTail_cube_succ (h : Series) (k : ℕ) :
    ((scbrtTail h ⋆ scbrtTail h) ⋆ scbrtTail h) (k + 1) =
      ∑ i ∈ range k, ∑ j ∈ range (k - 1 - i),
        scbrtTail h (i + 1) * scbrtTail h (j + 1) * scbrtTail h (k - 1 - i - j) := by
  let u := scbrtTail h
  change ((u ⋆ u) ⋆ u) (k + 1) = _
  simp only [smul_apply]
  rw [Finset.sum_range_succ']
  have h0 : (∑ i ∈ range 1, u i * u (0 - i)) * u (k + 1 - 0) = 0 := by
    simp [u, scbrtTail_zero]
  rw [h0, add_zero]
  have h1 : ∑ x ∈ range (k + 1),
      (∑ i ∈ range (x + 2), u i * u (x + 1 - i)) * u (k + 1 - (x + 1)) =
      ∑ x ∈ range k, (∑ i ∈ range x, u (i + 1) * u (x - i)) * u (k - x) := by
    rw [Finset.sum_range_succ]
    simp only [u, Nat.sub_self, scbrtTail_zero, mul_zero, add_zero]
    apply Finset.sum_congr rfl
    intro x hx
    have hxk : x < k := Finset.mem_range.mp hx
    have hsub : k + 1 - (x + 1) = k - x := by omega
    rw [hsub]
    congr 1
    exact scbrtTail_sq_succ h x
  rw [h1]
  simp only [Finset.sum_mul]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun p _ => (⟨p.2, p.1 - p.2 - 1⟩ : Σ _ : ℕ, ℕ)) ?_ ?_ ?_ ?_
  · rintro ⟨x, i⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢
    omega
  · rintro ⟨x₁, i₁⟩ h₁ ⟨x₂, i₂⟩ h₂ heq
    simp only [Finset.mem_sigma, Finset.mem_range] at h₁ h₂
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
    exact Sigma.ext (by dsimp at *; omega) (heq_of_eq (by dsimp at *; omega))
  · rintro ⟨i, j⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp
    refine ⟨⟨i + j + 1, i⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_range]; omega
    · exact Sigma.ext rfl (heq_of_eq (by dsimp; omega))
  · rintro ⟨x, i⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp
    have h1' : x - i - 1 + 1 = x - i := by omega
    have h2' : k - 1 - i - (x - i - 1) = k - x := by omega
    rw [h1', h2']

lemma scbrtTail_cube_eq {h : Series} (hh0 : h 0 = 0) :
    ((sconst 1 + scbrtTail h) ⋆ (sconst 1 + scbrtTail h)) ⋆ (sconst 1 + scbrtTail h) =
      sconst 1 + h := by
  let u := scbrtTail h
  have hexp : ((sconst 1 + u) ⋆ (sconst 1 + u)) ⋆ (sconst 1 + u) =
      sconst 1 + (3 : ℝ) • u + (3 : ℝ) • (u ⋆ u) + ((u ⋆ u) ⋆ u) := by
    simp only [add_smul, smul_add, sconst_one_smul, smul_sconst_one, smul_assoc]
    funext k; simp; ring
  rw [hexp]
  funext k
  cases k with
  | zero =>
    simp [u, scbrtTail_zero, smul_apply, sconst, hh0]
  | succ k =>
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sconst, Nat.succ_ne_zero, ↓reduceIte,
      zero_add]
    have hdef : u (k + 1) =
        (1 / 3 : ℝ) * (h (k + 1) - 3 * (u ⋆ u) (k + 1) - ((u ⋆ u) ⋆ u) (k + 1)) := by
      rw [scbrtTail_sq_succ h k, scbrtTail_cube_succ h k]
      exact scbrtTail_succ_eq h k
    linarith

lemma smul_eq_of_zero_and_eq_lt {u v : Series} {N : ℕ}
    (hu0 : u 0 = 0) (hv0 : v 0 = 0) (heq : ∀ m < N, u m = v m) {k : ℕ} (hk : k ≤ N) :
    (u ⋆ u) k = (v ⋆ v) k := by
  simp only [smul_apply]
  apply Finset.sum_congr rfl
  intro i hi
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  by_cases hi0 : i = 0
  · subst hi0; simp [hu0, hv0]
  · by_cases hik' : i = k
    · subst hik'; simp [hu0, hv0]
    · have h1 : i < N := by omega
      have h2 : k - i < N := by omega
      rw [heq i h1, heq (k - i) h2]

lemma wmem_and_wnorm_scbrtTail {r : ℝ} (hr : 0 ≤ r) {h : Series} (hh0 : h 0 = 0)
    (hh : WMem r h) (hbound : wnorm r h ≤ 1 / 4) :
    WMem r (scbrtTail h) ∧ wnorm r (scbrtTail h) ≤ 1 / 6 := by
  let u := scbrtTail h
  apply wmem_of_sum_range_le hr
  intro N
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ']
    simp only [scbrtTail_zero, abs_zero, zero_mul, add_zero]
    let uN : Series := fun m => if m < N then u m else 0
    have hu0 : u 0 = 0 := scbrtTail_zero h
    have huN_zero : uN 0 = 0 := by simp [uN, hu0]
    have huN_eq : ∀ m < N, u m = uN m := fun m hm => by simp [uN, hm]
    have huN_sum : ∑ m ∈ range N, |uN m| * r ^ m = ∑ m ∈ range N, |u m| * r ^ m := by
      apply Finset.sum_congr rfl
      intro m hm; simp [uN, Finset.mem_range.mp hm]
    have huN_sum_succ : ∑ m ∈ range (N + 1), |uN m| * r ^ m = ∑ m ∈ range N, |u m| * r ^ m := by
      rw [Finset.sum_range_succ]; simp [uN, huN_sum]
    have hrec : ∀ k ∈ range N,
        |u (k + 1)| * r ^ (k + 1) ≤
          (1 / 3 : ℝ) * (|h (k + 1)| * r ^ (k + 1)
            + 3 * (|(uN ⋆ uN) (k + 1)| * r ^ (k + 1))
            + |((uN ⋆ uN) ⋆ uN) (k + 1)| * r ^ (k + 1)) := by
      intro k hk
      have hkN : k < N := Finset.mem_range.mp hk
      have hsq : (u ⋆ u) (k + 1) = (uN ⋆ uN) (k + 1) :=
        smul_eq_of_zero_and_eq_lt hu0 huN_zero huN_eq (by omega)
      have hcu : ((u ⋆ u) ⋆ u) (k + 1) = ((uN ⋆ uN) ⋆ uN) (k + 1) := by
        simp only [smul_apply]
        apply Finset.sum_congr rfl
        intro x hx
        have hxk : x ≤ k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
        by_cases hx0 : x = 0
        · subst hx0; simp [hu0, huN_zero]
        · by_cases hxk' : x = k + 1
          · subst hxk'; simp [hu0, huN_zero]
          · have h1 : (u ⋆ u) x = (uN ⋆ uN) x :=
              smul_eq_of_zero_and_eq_lt hu0 huN_zero huN_eq (by omega)
            have h2 : u (k + 1 - x) = uN (k + 1 - x) := huN_eq _ (by omega)
            simp only [smul_apply] at h1
            rw [h1, h2]
      have hdef : u (k + 1) =
          (1 / 3 : ℝ) * (h (k + 1) - 3 * (uN ⋆ uN) (k + 1) - ((uN ⋆ uN) ⋆ uN) (k + 1)) := by
        rw [← hsq, ← hcu, scbrtTail_sq_succ h k, scbrtTail_cube_succ h k]
        exact scbrtTail_succ_eq h k
      rw [hdef, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      have habs : |h (k + 1) - 3 * (uN ⋆ uN) (k + 1) - ((uN ⋆ uN) ⋆ uN) (k + 1)| ≤
          |h (k + 1)| + 3 * |(uN ⋆ uN) (k + 1)| + |((uN ⋆ uN) ⋆ uN) (k + 1)| := by
        have h1 := abs_sub (h (k + 1) - 3 * (uN ⋆ uN) (k + 1)) (((uN ⋆ uN) ⋆ uN) (k + 1))
        have h2 := abs_sub (h (k + 1)) (3 * (uN ⋆ uN) (k + 1))
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)] at h2
        linarith
      calc _ ≤ (|h (k + 1)| + 3 * |(uN ⋆ uN) (k + 1)| + |((uN ⋆ uN) ⋆ uN) (k + 1)|) * r ^ (k + 1) :=
            mul_le_mul_of_nonneg_right habs (pow_nonneg hr _)
        _ = _ := by ring
    have hS_nonneg : 0 ≤ ∑ m ∈ range N, |u m| * r ^ m :=
      Finset.sum_nonneg fun m _ => mul_nonneg (abs_nonneg _) (pow_nonneg hr m)
    have hsum_h : ∑ k ∈ range N, |h (k + 1)| * r ^ (k + 1) ≤ wnorm r h := by
      calc ∑ k ∈ range N, |h (k + 1)| * r ^ (k + 1)
          = ∑ k ∈ range (N + 1), |h k| * r ^ k := by
            rw [Finset.sum_range_succ']; simp [hh0]
        _ ≤ wnorm r h := sum_range_le_wnorm hr hh (N + 1)
    have hsum_sq : ∑ k ∈ range N, |(uN ⋆ uN) (k + 1)| * r ^ (k + 1) ≤
        (∑ m ∈ range N, |u m| * r ^ m) ^ 2 := by
      calc ∑ k ∈ range N, |(uN ⋆ uN) (k + 1)| * r ^ (k + 1)
          ≤ ∑ k ∈ range (N + 1), |(uN ⋆ uN) k| * r ^ k := by
            rw [Finset.sum_range_succ']; linarith [mul_nonneg (abs_nonneg ((uN ⋆ uN) 0)) (pow_nonneg hr 0)]
        _ ≤ (∑ m ∈ range (N + 1), |uN m| * r ^ m) * (∑ m ∈ range (N + 1), |uN m| * r ^ m) :=
            sum_range_mul_le hr uN uN (N + 1)
        _ = (∑ m ∈ range N, |u m| * r ^ m) ^ 2 := by rw [huN_sum_succ, sq]
    have hsum_cu : ∑ k ∈ range N, |((uN ⋆ uN) ⋆ uN) (k + 1)| * r ^ (k + 1) ≤
        (∑ m ∈ range N, |u m| * r ^ m) ^ 3 := by
      calc ∑ k ∈ range N, |((uN ⋆ uN) ⋆ uN) (k + 1)| * r ^ (k + 1)
          ≤ ∑ k ∈ range (N + 1), |((uN ⋆ uN) ⋆ uN) k| * r ^ k := by
            rw [Finset.sum_range_succ']
            linarith [mul_nonneg (abs_nonneg (((uN ⋆ uN) ⋆ uN) 0)) (pow_nonneg hr 0)]
        _ ≤ (∑ m ∈ range (N + 1), |(uN ⋆ uN) m| * r ^ m) *
            (∑ m ∈ range (N + 1), |uN m| * r ^ m) :=
            sum_range_mul_le hr (uN ⋆ uN) uN (N + 1)
        _ ≤ ((∑ m ∈ range (N + 1), |uN m| * r ^ m) * (∑ m ∈ range (N + 1), |uN m| * r ^ m)) *
            (∑ m ∈ range (N + 1), |uN m| * r ^ m) :=
            mul_le_mul_of_nonneg_right (sum_range_mul_le hr uN uN (N + 1))
              (Finset.sum_nonneg fun m _ => mul_nonneg (abs_nonneg _) (pow_nonneg hr m))
        _ = (∑ m ∈ range N, |u m| * r ^ m) ^ 3 := by rw [huN_sum_succ]; ring
    have hsum := Finset.sum_le_sum hrec
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    have hsq_le : (∑ m ∈ range N, |u m| * r ^ m) ^ 2 ≤ (1 / 6 : ℝ) ^ 2 :=
      pow_le_pow_left₀ hS_nonneg ih 2
    have hcu_le : (∑ m ∈ range N, |u m| * r ^ m) ^ 3 ≤ (1 / 6 : ℝ) ^ 3 :=
      pow_le_pow_left₀ hS_nonneg ih 3
    linarith

/-- Positive real cube root of a `Series` `f` with `f 0 > 0`. -/
def scbrtPos (f : Series) : Series :=
  ((f 0) ^ ((3 : ℝ)⁻¹)) • (sconst 1 + scbrtTail ((f 0)⁻¹ • (f - sconst (f 0))))

lemma scbrtPos_zero (f : Series) :
    scbrtPos f 0 = (f 0) ^ ((3 : ℝ)⁻¹) := by
  simp [scbrtPos, sconst, scbrtTail_zero]

lemma scbrtPos_cube {f : Series} (hf0 : 0 < f 0) :
    (scbrtPos f ⋆ scbrtPos f) ⋆ scbrtPos f = f := by
  let a := (f 0) ^ ((3 : ℝ)⁻¹)
  have ha3 : a ^ 3 = f 0 := Real.rpow_inv_natCast_pow hf0.le (by norm_num)
  let h : Series := (f 0)⁻¹ • (f - sconst (f 0))
  have hh0 : h 0 = 0 := by simp [h, sconst]
  have h1 : ((sconst 1 + scbrtTail h) ⋆ (sconst 1 + scbrtTail h)) ⋆ (sconst 1 + scbrtTail h) =
      sconst 1 + h := scbrtTail_cube_eq hh0
  change ((a • (sconst 1 + scbrtTail h)) ⋆ (a • (sconst 1 + scbrtTail h))) ⋆
      (a • (sconst 1 + scbrtTail h)) = f
  simp only [smul_const_left, smul_const_right, smul_smul]
  rw [h1]
  have ha3' : a * (a * a) = f 0 := by rw [← ha3]; ring
  rw [ha3']
  funext k
  simp only [h, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul, sconst]
  split_ifs <;> field_simp [hf0.ne'] <;> ring

lemma wmem_and_wnorm_scbrtPos {r : ℝ} (hr : 0 ≤ r) {f : Series} (hf0 : 0 < f 0)
    (hf : WMem r f) (htail : wnorm r (f - sconst (f 0)) ≤ f 0 / 4) :
    WMem r (scbrtPos f) ∧ wnorm r (scbrtPos f) ≤ (7 / 6 : ℝ) * (f 0) ^ ((3 : ℝ)⁻¹) := by
  let h : Series := (f 0)⁻¹ • (f - sconst (f 0))
  have hh0 : h 0 = 0 := by simp [h, sconst]
  have hh_mem : WMem r h := wmem_smul_const _ (wmem_sub hr hf (wmem_sconst r (f 0)))
  have hh_norm : wnorm r h ≤ 1 / 4 := by
    rw [wnorm_smul_const, abs_inv, abs_of_pos hf0]
    calc (f 0)⁻¹ * wnorm r (f - sconst (f 0)) ≤ (f 0)⁻¹ * (f 0 / 4) :=
          mul_le_mul_of_nonneg_left htail (by positivity)
      _ = 1 / 4 := by field_simp [hf0.ne']
  obtain ⟨hu_mem, hu_norm⟩ := wmem_and_wnorm_scbrtTail hr hh0 hh_mem hh_norm
  have h1u_mem := wmem_add hr (wmem_sconst r 1) hu_mem
  have h1u_norm : wnorm r (sconst 1 + scbrtTail h) ≤ 7 / 6 := by
    have := wnorm_add hr (wmem_sconst r 1) hu_mem
    rw [wnorm_sconst, abs_one] at this
    linarith
  have ha_pos : 0 ≤ (f 0) ^ ((3 : ℝ)⁻¹) := Real.rpow_nonneg hf0.le _
  refine ⟨wmem_smul_const _ h1u_mem, ?_⟩
  rw [scbrtPos, wnorm_smul_const, abs_of_nonneg ha_pos]
  nlinarith

/-! ### Recursive matrix inversion in `Matrix (Fin d) (Fin d) Series` -/

def smatCoeff {d : ℕ} (M : Matrix (Fin d) (Fin d) Series) (k : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun r c => M r c k

/-- Recursive inverse of a `d × d` matrix of power series `M`, given `M₀⁻¹` at `k = 0`. -/
def smatInv {d : ℕ} (M0inv : Matrix (Fin d) (Fin d) ℝ)
    (M : Matrix (Fin d) (Fin d) Series) : ℕ → Matrix (Fin d) (Fin d) ℝ
  | 0 => M0inv
  | k + 1 =>
    -M0inv * ∑ j ∈ range (k + 1), smatCoeff M (j + 1) * smatInv M0inv M (k - j)

def smatInvSeries {d : ℕ} (M0inv : Matrix (Fin d) (Fin d) ℝ)
    (M : Matrix (Fin d) (Fin d) Series) : Matrix (Fin d) (Fin d) Series :=
  Matrix.of fun r c k => smatInv M0inv M k r c

lemma smatInv_mul_eq_one {d : ℕ} {M0inv : Matrix (Fin d) (Fin d) ℝ}
    {M : Matrix (Fin d) (Fin d) Series}
    (h0 : M0inv * smatCoeff M 0 = 1) (r c : Fin d) :
    ∑ m : Fin d, M r m ⋆ smatInvSeries M0inv M m c =
      sconst (if r = c then (1 : ℝ) else 0) := by
  have h0' : smatCoeff M 0 * M0inv = 1 := mul_eq_one_comm.mp h0
  funext k
  cases k with
  | zero =>
    simp only [Finset.sum_apply, smul_apply, smatInvSeries, Matrix.of_apply, sconst, ↓reduceIte]
    have hinv0 : smatInv M0inv M 0 = M0inv := by rw [smatInv]
    have := congr_fun (congr_fun h0' r) c
    simpa [smatCoeff, Matrix.mul_apply, Matrix.one_apply, hinv0] using this
  | succ k =>
    simp only [Finset.sum_apply, smul_apply, sconst, Nat.succ_ne_zero, ↓reduceIte]
    suffices hmat : ∑ j ∈ range (k + 2),
        smatCoeff M j * smatInv M0inv M (k + 1 - j) = 0 by
      have hent := congr_fun (congr_fun hmat r) c
      simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.zero_apply, smatCoeff,
        Matrix.of_apply] at hent
      rw [Finset.sum_comm]
      simpa [smatInvSeries] using hent
    rw [Finset.sum_range_succ']
    simp only [Nat.sub_zero, smatInv, Matrix.mul_neg, ← Matrix.mul_assoc, h0',
      Matrix.neg_mul, Matrix.one_mul]
    have hsub : ∀ j ∈ range (k + 1), k + 1 - (j + 1) = k - j := fun j _ => by omega
    rw [Finset.sum_congr rfl fun j hj => by rw [hsub j hj]]
    abel

lemma smatInv_left_mul_eq_one {d : ℕ} {M0inv : Matrix (Fin d) (Fin d) ℝ}
    {M : Matrix (Fin d) (Fin d) Series}
    (h0 : M0inv * smatCoeff M 0 = 1) (r c : Fin d) :
    ∑ m : Fin d, smatInvSeries M0inv M r m ⋆ M m c =
      sconst (if r = c then (1 : ℝ) else 0) := by
  let N := smatInvSeries M0inv M
  let D : Matrix (Fin d) (Fin d) Series :=
    Matrix.of fun a b => (∑ m : Fin d, N a m ⋆ M m b) - sconst (if a = b then (1 : ℝ) else 0)
  have hMD : ∀ a b, ∑ m : Fin d, M a m ⋆ D m b = 0 := by
    intro a b
    have h1 : ∑ m : Fin d, M a m ⋆ D m b =
        ∑ m : Fin d, (M a m ⋆ (∑ l : Fin d, N m l ⋆ M l b) -
          M a m ⋆ sconst (if m = b then (1 : ℝ) else 0)) := by
      apply Finset.sum_congr rfl; intro m _; simp only [D, Matrix.of_apply, smul_sub]
    rw [h1, Finset.sum_sub_distrib]
    have hfirst : ∑ m : Fin d, M a m ⋆ (∑ l : Fin d, N m l ⋆ M l b) = M a b := by
      have hdist : ∀ m : Fin d, M a m ⋆ (∑ l : Fin d, N m l ⋆ M l b) =
          ∑ l : Fin d, (M a m ⋆ N m l) ⋆ M l b := by
        intro m
        rw [smul_sum]
        apply Finset.sum_congr rfl; intro l _; rw [smul_assoc]
      simp_rw [hdist]
      rw [Finset.sum_comm]
      have hcol : ∀ l : Fin d, ∑ m : Fin d, (M a m ⋆ N m l) ⋆ M l b =
          sconst (if a = l then (1 : ℝ) else 0) ⋆ M l b := by
        intro l
        rw [← sum_smul, smatInv_mul_eq_one h0 a l]
      simp_rw [hcol]
      rw [Finset.sum_eq_single a]
      · simp [sconst_one_smul]
      · intro l _ hla; simp [Ne.symm hla, sconst_smul]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    have hsecond : ∑ m : Fin d, M a m ⋆ sconst (if m = b then (1 : ℝ) else 0) = M a b := by
      rw [Finset.sum_eq_single b]
      · simp [smul_sconst_one]
      · intro m _ hmb; simp [hmb, smul_sconst]
      · intro hb; exact absurd (Finset.mem_univ b) hb
    rw [hfirst, hsecond, sub_self]
  have hD_zero : ∀ k a b, D a b k = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro a b
      have hmat : smatCoeff M 0 * smatCoeff D k = 0 := by
        ext i j
        have hij := congr_fun (hMD i j) k
        simp only [Finset.sum_apply, smul_apply, Pi.zero_apply] at hij
        simp only [smatCoeff, Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply]
        have hterm : ∀ m : Fin d, ∑ p ∈ range (k + 1), M i m p * D m j (k - p) =
            M i m 0 * D m j k := by
          intro m
          rw [Finset.sum_range_succ']
          simp only [Nat.sub_zero]
          have hrest : ∑ p ∈ range k, M i m (p + 1) * D m j (k - (p + 1)) = 0 := by
            apply Finset.sum_eq_zero; intro p hp
            have hlt : k - (p + 1) < k := by
              have := Finset.mem_range.mp hp; omega
            rw [ih _ hlt, mul_zero]
          rw [hrest, zero_add]
        simp_rw [hterm] at hij
        exact hij
      have hzero : smatCoeff D k = 0 := by
        calc smatCoeff D k = 1 * smatCoeff D k := (Matrix.one_mul _).symm
          _ = (M0inv * smatCoeff M 0) * smatCoeff D k := by rw [h0]
          _ = M0inv * (smatCoeff M 0 * smatCoeff D k) := Matrix.mul_assoc _ _ _
          _ = M0inv * 0 := by rw [hmat]
          _ = 0 := Matrix.mul_zero _
      exact congr_fun (congr_fun hzero a) b
  funext k
  have hk := hD_zero k r c
  simp only [D, Matrix.of_apply, Pi.sub_apply] at hk
  linarith

/-- `ℓ∞` operator norm bound for `smatInvSeries` via partial sums. -/
lemma wmem_and_wnorm_smatInv {d : ℕ} {r L0 : ℝ} (hr : 0 ≤ r) (hL0 : 0 ≤ L0)
    {M0inv : Matrix (Fin d) (Fin d) ℝ} {M : Matrix (Fin d) (Fin d) Series}
    (hM0 : ∀ i, ∑ j, |M0inv i j| ≤ L0)
    (hM : ∀ i j, WMem r (M i j))
    (hΔ : ∀ i, ∑ j, wnorm r (M i j - sconst (M i j 0)) ≤ 1 / (2 * max L0 1)) :
    (∀ i j, WMem r (smatInvSeries M0inv M i j)) ∧
      (∀ i, ∑ j, wnorm r (smatInvSeries M0inv M i j) ≤ 2 * L0) := by
  let L := max L0 1
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_right L0 1)
  have hL0L : L0 ≤ L := le_max_left L0 1
  have hsubM : ∀ a b, WMem r (M a b - sconst (M a b 0)) := fun a b =>
    wmem_sub hr (hM a b) (wmem_sconst r (M a b 0))
  have hS_bound : ∀ N i,
      ∑ k ∈ range N, (∑ j, |smatInv M0inv M k i j|) * r ^ k ≤ 2 * L0 := by
    intro N
    induction N with
    | zero => intro i; simp; linarith
    | succ N ih =>
      intro i
      rw [Finset.sum_range_succ']
      simp only [smatInv, pow_zero, mul_one]
      have h0i : ∑ j, |M0inv i j| ≤ L0 := hM0 i
      have hpt : ∀ k ∈ range N,
          (∑ j, |(-M0inv * ∑ p ∈ range (k + 1),
              smatCoeff M (p + 1) * smatInv M0inv M (k - p)) i j|) * r ^ (k + 1) ≤
          ∑ a, |M0inv i a| * ∑ b, ∑ p ∈ range (k + 1),
            (|(M a b - sconst (M a b 0)) (p + 1)| * r ^ (p + 1)) *
              ((∑ j, |smatInv M0inv M (k - p) b j|) * r ^ (k - p)) := by
        intro k _
        have hj_bound : ∀ j : Fin d,
            |(-M0inv * ∑ p ∈ range (k + 1),
                smatCoeff M (p + 1) * smatInv M0inv M (k - p)) i j| * r ^ (k + 1) ≤
            ∑ a, |M0inv i a| * ∑ b, ∑ p ∈ range (k + 1),
              (|(M a b - sconst (M a b 0)) (p + 1)| * r ^ (p + 1)) *
                (|smatInv M0inv M (k - p) b j| * r ^ (k - p)) := by
          intro j
          have hexp : (-M0inv * ∑ p ∈ range (k + 1),
              smatCoeff M (p + 1) * smatInv M0inv M (k - p)) i j =
              -(∑ a, M0inv i a * ∑ b, ∑ p ∈ range (k + 1),
                  M a b (p + 1) * smatInv M0inv M (k - p) b j) := by
            simp only [Matrix.neg_apply, Matrix.mul_apply, Matrix.sum_apply, smatCoeff,
              Matrix.of_apply, neg_mul, Finset.sum_neg_distrib]
            congr 1
            apply Finset.sum_congr rfl; intro a _
            congr 1
            rw [Finset.sum_comm]
          rw [hexp, abs_neg]
          have habs1 : |∑ a, M0inv i a * ∑ b, ∑ p ∈ range (k + 1),
              M a b (p + 1) * smatInv M0inv M (k - p) b j| ≤
              ∑ a, |M0inv i a| * ∑ b, ∑ p ∈ range (k + 1),
                |M a b (p + 1)| * |smatInv M0inv M (k - p) b j| := by
            calc |∑ a, M0inv i a * ∑ b, ∑ p ∈ range (k + 1),
                    M a b (p + 1) * smatInv M0inv M (k - p) b j|
                ≤ ∑ a, |M0inv i a * ∑ b, ∑ p ∈ range (k + 1),
                    M a b (p + 1) * smatInv M0inv M (k - p) b j| := Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ a, |M0inv i a| * ∑ b, ∑ p ∈ range (k + 1),
                    |M a b (p + 1)| * |smatInv M0inv M (k - p) b j| := by
                  apply Finset.sum_le_sum; intro a _
                  rw [abs_mul]
                  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
                  calc |∑ b, ∑ p ∈ range (k + 1), M a b (p + 1) * smatInv M0inv M (k - p) b j|
                      ≤ ∑ b, |∑ p ∈ range (k + 1), M a b (p + 1) * smatInv M0inv M (k - p) b j| :=
                        Finset.abs_sum_le_sum_abs _ _
                    _ ≤ ∑ b, ∑ p ∈ range (k + 1),
                          |M a b (p + 1) * smatInv M0inv M (k - p) b j| :=
                        Finset.sum_le_sum fun b _ => Finset.abs_sum_le_sum_abs _ _
                    _ = ∑ b, ∑ p ∈ range (k + 1),
                          |M a b (p + 1)| * |smatInv M0inv M (k - p) b j| := by
                        apply Finset.sum_congr rfl; intro b _
                        apply Finset.sum_congr rfl; intro p _; rw [abs_mul]
          calc |∑ a, M0inv i a * ∑ b, ∑ p ∈ range (k + 1),
                  M a b (p + 1) * smatInv M0inv M (k - p) b j| * r ^ (k + 1)
              ≤ (∑ a, |M0inv i a| * ∑ b, ∑ p ∈ range (k + 1),
                  |M a b (p + 1)| * |smatInv M0inv M (k - p) b j|) * r ^ (k + 1) :=
                mul_le_mul_of_nonneg_right habs1 (pow_nonneg hr _)
            _ = ∑ a, |M0inv i a| * ∑ b, ∑ p ∈ range (k + 1),
                  (|(M a b - sconst (M a b 0)) (p + 1)| * r ^ (p + 1)) *
                    (|smatInv M0inv M (k - p) b j| * r ^ (k - p)) := by
                rw [Finset.sum_mul]
                apply Finset.sum_congr rfl; intro a _
                rw [mul_assoc, Finset.sum_mul]
                congr 1
                apply Finset.sum_congr rfl; intro b _
                rw [Finset.sum_mul]
                apply Finset.sum_congr rfl; intro p hp
                have hpk : p ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
                have hpow : r ^ (k + 1) = r ^ (p + 1) * r ^ (k - p) := by
                  rw [← pow_add]; congr 1; omega
                simp only [Pi.sub_apply, sconst, Nat.succ_ne_zero, ↓reduceIte, sub_zero, hpow]
                ring
        rw [Finset.sum_mul]
        calc ∑ j, |(-M0inv * ∑ p ∈ range (k + 1),
                smatCoeff M (p + 1) * smatInv M0inv M (k - p)) i j| * r ^ (k + 1)
            ≤ ∑ j, ∑ a, |M0inv i a| * ∑ b, ∑ p ∈ range (k + 1),
                (|(M a b - sconst (M a b 0)) (p + 1)| * r ^ (p + 1)) *
                  (|smatInv M0inv M (k - p) b j| * r ^ (k - p)) := Finset.sum_le_sum fun j _ => hj_bound j
          _ = ∑ a, |M0inv i a| * ∑ b, ∑ p ∈ range (k + 1),
                (|(M a b - sconst (M a b 0)) (p + 1)| * r ^ (p + 1)) *
                  ((∑ j, |smatInv M0inv M (k - p) b j|) * r ^ (k - p)) := by
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro a _
              rw [← Finset.mul_sum]
              congr 1
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro b _
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro p _
              rw [← Finset.mul_sum, Finset.sum_mul]
      have htail : ∑ k ∈ range N,
          (∑ j, |(-M0inv * ∑ p ∈ range (k + 1),
              smatCoeff M (p + 1) * smatInv M0inv M (k - p)) i j|) * r ^ (k + 1) ≤ L0 := by
        calc ∑ k ∈ range N,
                (∑ j, |(-M0inv * ∑ p ∈ range (k + 1),
                    smatCoeff M (p + 1) * smatInv M0inv M (k - p)) i j|) * r ^ (k + 1)
            ≤ ∑ k ∈ range N, ∑ a, |M0inv i a| * ∑ b, ∑ p ∈ range (k + 1),
                (|(M a b - sconst (M a b 0)) (p + 1)| * r ^ (p + 1)) *
                  ((∑ j, |smatInv M0inv M (k - p) b j|) * r ^ (k - p)) := Finset.sum_le_sum hpt
          _ = ∑ a, |M0inv i a| * ∑ b, ∑ k ∈ range N, ∑ p ∈ range (k + 1),
                (|(M a b - sconst (M a b 0)) (p + 1)| * r ^ (p + 1)) *
                  ((∑ j, |smatInv M0inv M (k - p) b j|) * r ^ (k - p)) := by
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro a _
              rw [← Finset.mul_sum]
              congr 1
              rw [Finset.sum_comm]
          _ ≤ ∑ a, |M0inv i a| * ∑ b,
                wnorm r (M a b - sconst (M a b 0)) * (2 * L0) := by
              apply Finset.sum_le_sum; intro a _
              refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
              apply Finset.sum_le_sum; intro b _
              let φ : (Σ k : ℕ, ℕ) → ℕ × ℕ := fun q => (q.2 + 1, q.1 - q.2)
              have hinj : Set.InjOn φ (↑((range N).sigma fun k => range (k + 1))) := by
                rintro ⟨k₁, p₁⟩ h₁ ⟨k₂, p₂⟩ h₂ heq
                simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range] at h₁ h₂
                simp only [φ, Prod.mk.injEq] at heq
                exact Sigma.ext (by dsimp at *; omega) (heq_of_eq (by dsimp at *; omega))
              have himg : ((range N).sigma fun k => range (k + 1)).image φ ⊆
                  range (N + 1) ×ˢ range N := by
                intro q hq
                rcases Finset.mem_image.mp hq with ⟨⟨k, p⟩, hkp, rfl⟩
                simp only [Finset.mem_sigma, Finset.mem_range] at hkp
                simp only [φ, Finset.mem_product, Finset.mem_range]; omega
              calc ∑ k ∈ range N, ∑ p ∈ range (k + 1),
                      (|(M a b - sconst (M a b 0)) (p + 1)| * r ^ (p + 1)) *
                        ((∑ j, |smatInv M0inv M (k - p) b j|) * r ^ (k - p))
                  = ∑ q ∈ (range N).sigma fun k => range (k + 1),
                      (|(M a b - sconst (M a b 0)) (q.2 + 1)| * r ^ (q.2 + 1)) *
                        ((∑ j, |smatInv M0inv M (q.1 - q.2) b j|) * r ^ (q.1 - q.2)) :=
                    Finset.sum_sigma' _ _ _
                _ = ∑ q ∈ ((range N).sigma fun k => range (k + 1)).image φ,
                      (|(M a b - sconst (M a b 0)) q.1| * r ^ q.1) *
                        ((∑ j, |smatInv M0inv M q.2 b j|) * r ^ q.2) := by
                    rw [Finset.sum_image hinj]
                _ ≤ ∑ q ∈ range (N + 1) ×ˢ range N,
                      (|(M a b - sconst (M a b 0)) q.1| * r ^ q.1) *
                        ((∑ j, |smatInv M0inv M q.2 b j|) * r ^ q.2) := by
                    refine Finset.sum_le_sum_of_subset_of_nonneg himg fun q _ _ => ?_
                    exact mul_nonneg (mul_nonneg (abs_nonneg _) (pow_nonneg hr _))
                      (mul_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (pow_nonneg hr _))
                _ = (∑ m ∈ range (N + 1), |(M a b - sconst (M a b 0)) m| * r ^ m) *
                      (∑ l ∈ range N, (∑ j, |smatInv M0inv M l b j|) * r ^ l) := by
                    rw [Finset.sum_product, Finset.sum_mul]
                    exact Finset.sum_congr rfl fun m _ => by dsimp only; rw [← Finset.mul_sum]
                _ ≤ wnorm r (M a b - sconst (M a b 0)) * (2 * L0) :=
                    mul_le_mul (sum_range_le_wnorm hr (hsubM a b) (N + 1)) (ih b)
                      (Finset.sum_nonneg fun l _ =>
                        mul_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (pow_nonneg hr _))
                      (wnorm_nonneg hr _)
          _ ≤ ∑ a, |M0inv i a| * 1 := by
              apply Finset.sum_le_sum; intro a _
              refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
              rw [← Finset.sum_mul]
              have hΔa : ∑ b, wnorm r (M a b - sconst (M a b 0)) ≤ 1 / (2 * L) := hΔ a
              calc (∑ b, wnorm r (M a b - sconst (M a b 0))) * (2 * L0)
                  ≤ (1 / (2 * L)) * (2 * L0) :=
                    mul_le_mul_of_nonneg_right hΔa (by linarith)
                _ = L0 / L := by field_simp [hL_pos.ne']
                _ ≤ 1 := (div_le_one hL_pos).mpr hL0L
          _ = ∑ a, |M0inv i a| := by simp
          _ ≤ L0 := hM0 i
      linarith
  have hmem : ∀ i j, WMem r (smatInvSeries M0inv M i j) := by
    intro i j
    refine (wmem_of_sum_range_le hr (C := 2 * L0) fun N => ?_).1
    calc ∑ k ∈ range N, |smatInvSeries M0inv M i j k| * r ^ k
        ≤ ∑ k ∈ range N, (∑ j', |smatInv M0inv M k i j'|) * r ^ k := by
          apply Finset.sum_le_sum; intro k _
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hr _)
          exact Finset.single_le_sum (f := fun j' => |smatInv M0inv M k i j'|)
            (fun j' _ => abs_nonneg _) (Finset.mem_univ j)
      _ ≤ 2 * L0 := hS_bound N i
  refine ⟨hmem, fun i => ?_⟩
  have hsum_mem : Summable fun k => (∑ j, |smatInv M0inv M k i j|) * r ^ k := by
    refine summable_of_sum_range_le (c := 2 * L0)
      (fun k => mul_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (pow_nonneg hr _))
      (fun N => hS_bound N i)
  have htsum_eq : ∑ j, wnorm r (smatInvSeries M0inv M i j) =
      ∑' k, (∑ j, |smatInv M0inv M k i j|) * r ^ k := by
    unfold wnorm
    rw [← Summable.tsum_finsetSum fun j _ => hmem i j]
    congr 1; funext k
    rw [Finset.sum_mul]; rfl
  rw [htsum_eq]
  exact hsum_mem.tsum_le_of_sum_range_le fun N => hS_bound N i

end Wave3.Width.CK
