module
public import minimum_width.wiener
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Normed.Algebra.Spectrum
@[expose] public section
noncomputable section

/-! Bivariate formal power series `BiSeries := ℕ → Series` (power series in `x`
with `Series`-valued coefficients in `s`), equipped with:
1. Pure algebraic operations (`bmul`, `bxderiv`, `bsderiv`, `bsshift`, `bsev0`,
   `bLs`, `bP`, `bT`, and recursive `d × d` matrix inversion `bmatInv`).
2. The real Banach-scale bounds `Bound2` and `Bound3` on `r ∈ [r0, R0)` with
   `r0 = 5/4`, `R0 = 3/2`, closing under multiplication, `s`-shift, `s = 0`
   evaluation, `s`-differentiation, matrix inversion, and `x`-integration.
3. Evaluation `beval`, algebraic homomorphisms, `HasFDerivAt`, and
   `ContDiffAt ℝ ∞` on the open rectangle `(-ε, ε) × (-r, r)` via elementary
   real remainder bounds. -/

namespace Wave3.Width.CK

open Finset BigOperators

abbrev BiSeries := ℕ → Series

def bconstS (s : Series) : BiSeries := fun n => if n = 0 then s else 0
def bconst (c : ℝ) : BiSeries := bconstS (sconst c)
def bsvar : BiSeries := bconstS svar

def bmul (f g : BiSeries) : BiSeries :=
  fun n => ∑ i ∈ range (n + 1), f i ⋆ g (n - i)

infixl:70 " ⊛ " => bmul

def bxderiv (f : BiSeries) : BiSeries := fun n => ((n + 1 : ℕ) : ℝ) • f (n + 1)
def bsderiv (f : BiSeries) : BiSeries := fun n => sderiv (f n)
def bsshift (f : BiSeries) : BiSeries := fun n => sshift (f n)
def bsev0 (f : BiSeries) : BiSeries := fun n => sconst (f n 0)
def bLs (f : BiSeries) : BiSeries := fun n => sLs (f n)

def bP (u : Fin 5 → BiSeries) : BiSeries := ∑ i, (u i ⊛ u i) ⊛ u i
def bT (u v w : Fin 5 → BiSeries) : BiSeries := ∑ i, (u i ⊛ v i) ⊛ w i

/-! ### Pure algebraic identities on `BiSeries` -/

lemma bmul_apply (f g : BiSeries) (n : ℕ) :
    (f ⊛ g) n = ∑ i ∈ range (n + 1), f i ⋆ g (n - i) := rfl

lemma bmul_comm (f g : BiSeries) : f ⊛ g = g ⊛ f := by
  funext n
  simp only [bmul_apply]
  rw [← Finset.sum_range_reflect (fun i => f i ⋆ g (n - i)) (n + 1)]
  apply Finset.sum_congr rfl
  intro i hi
  have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  simp only [Nat.add_sub_cancel, Nat.sub_sub_self hin, smul_comm]

lemma bmul_assoc (f g h : BiSeries) : (f ⊛ g) ⊛ h = f ⊛ (g ⊛ h) := by
  funext n
  simp only [bmul_apply, sum_smul, smul_sum]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun p _ => (⟨p.2, p.1 - p.2⟩ : Σ _ : ℕ, ℕ)) ?_ ?_ ?_ ?_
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
    have : n - b - (a - b) = n - a := by omega
    rw [this, smul_assoc]

lemma bmul_add (f g h : BiSeries) : f ⊛ (g + h) = f ⊛ g + f ⊛ h := by
  funext n; simp [bmul_apply, smul_add, Finset.sum_add_distrib]

lemma add_bmul (f g h : BiSeries) : (f + g) ⊛ h = f ⊛ h + g ⊛ h := by
  rw [bmul_comm, bmul_add, bmul_comm h f, bmul_comm h g]

lemma bmul_neg (f g : BiSeries) : f ⊛ (-g) = -(f ⊛ g) := by
  funext n; simp [bmul_apply, smul_neg, Finset.sum_neg_distrib]

lemma neg_bmul (f g : BiSeries) : (-f) ⊛ g = -(f ⊛ g) := by
  rw [bmul_comm, bmul_neg, bmul_comm]

lemma bmul_sub (f g h : BiSeries) : f ⊛ (g - h) = f ⊛ g - f ⊛ h := by
  rw [sub_eq_add_neg, bmul_add, bmul_neg, sub_eq_add_neg]

lemma sub_bmul (f g h : BiSeries) : (f - g) ⊛ h = f ⊛ h - g ⊛ h := by
  rw [bmul_comm, bmul_sub, bmul_comm h f, bmul_comm h g]

lemma bmul_zero (f : BiSeries) : f ⊛ (0 : BiSeries) = 0 := by
  funext n; simp [bmul_apply, smul_zero]

lemma zero_bmul (f : BiSeries) : (0 : BiSeries) ⊛ f = 0 := by
  rw [bmul_comm, bmul_zero]

lemma bmul_const_left (c : ℝ) (f g : BiSeries) : (c • f) ⊛ g = c • (f ⊛ g) := by
  funext n; simp [bmul_apply, smul_const_left, Finset.smul_sum]

lemma bmul_const_right (c : ℝ) (f g : BiSeries) : f ⊛ (c • g) = c • (f ⊛ g) := by
  rw [bmul_comm, bmul_const_left, bmul_comm]

lemma bconstS_bmul (s : Series) (f : BiSeries) : bconstS s ⊛ f = fun n => s ⋆ f n := by
  funext n
  simp only [bmul_apply, bconstS]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro b _ hb; simp [hb, zero_smul]
  · simp

lemma bmul_bconstS (f : BiSeries) (s : Series) : f ⊛ bconstS s = fun n => f n ⋆ s := by
  rw [bmul_comm, bconstS_bmul]; funext n; exact smul_comm _ _

lemma bconst_bmul (c : ℝ) (f : BiSeries) : bconst c ⊛ f = c • f := by
  unfold bconst; rw [bconstS_bmul]; funext n; exact sconst_smul c (f n)

lemma bmul_bconst (f : BiSeries) (c : ℝ) : f ⊛ bconst c = c • f := by
  rw [bmul_comm, bconst_bmul]

lemma bconst_one_bmul (f : BiSeries) : bconst 1 ⊛ f = f := by
  rw [bconst_bmul, one_smul]

lemma bmul_bconst_one (f : BiSeries) : f ⊛ bconst 1 = f := by
  rw [bmul_bconst, one_smul]

lemma bconst_zero : bconst 0 = (0 : BiSeries) := by
  funext n k; unfold bconst bconstS sconst; split_ifs <;> simp

lemma sum_bmul {ι : Type*} (s : Finset ι) (f : ι → BiSeries) (g : BiSeries) :
    (∑ i ∈ s, f i) ⊛ g = ∑ i ∈ s, (f i ⊛ g) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero_bmul]
  | insert a s ha ih => simp [Finset.sum_insert ha, add_bmul, ih]

lemma bmul_sum {ι : Type*} (s : Finset ι) (f : BiSeries) (g : ι → BiSeries) :
    f ⊛ (∑ i ∈ s, g i) = ∑ i ∈ s, (f ⊛ g i) := by
  rw [bmul_comm, sum_bmul]; exact Finset.sum_congr rfl fun i _ => bmul_comm _ _

lemma bsvar_bmul_bsshift (f : BiSeries) : bsvar ⊛ bsshift f + bsev0 f = f := by
  unfold bsvar
  rw [bconstS_bmul]
  funext n
  exact svar_smul_sshift (f n)

lemma bsshift_add (f g : BiSeries) : bsshift (f + g) = bsshift f + bsshift g := rfl
lemma bsshift_sub (f g : BiSeries) : bsshift (f - g) = bsshift f - bsshift g := rfl
lemma bsshift_smul_const (c : ℝ) (f : BiSeries) : bsshift (c • f) = c • bsshift f := rfl
lemma bsshift_sum {ι : Type*} (s : Finset ι) (f : ι → BiSeries) :
    bsshift (∑ i ∈ s, f i) = ∑ i ∈ s, bsshift (f i) := by
  funext n k; simp [bsshift, sshift]

lemma bsev0_add (f g : BiSeries) : bsev0 (f + g) = bsev0 f + bsev0 g := by
  funext n; exact sconst_add (f n 0) (g n 0)

lemma bsev0_sub (f g : BiSeries) : bsev0 (f - g) = bsev0 f - bsev0 g := by
  funext n k; simp only [bsev0, Pi.sub_apply, sconst]; split_ifs <;> simp

lemma bsev0_smul_const (c : ℝ) (f : BiSeries) : bsev0 (c • f) = c • bsev0 f := by
  funext n k; simp only [bsev0, Pi.smul_apply, smul_eq_mul, sconst]; split_ifs <;> simp

lemma bsev0_bmul (f g : BiSeries) : bsev0 (f ⊛ g) = bsev0 f ⊛ bsev0 g := by
  funext n k
  simp only [bsev0, bmul_apply, Finset.sum_apply, smul_apply, sconst]
  split_ifs with hk
  · subst hk; simp
  · symm
    apply Finset.sum_eq_zero; intro x _
    apply Finset.sum_eq_zero; intro y _
    split_ifs <;> first | omega | simp

lemma bsev0_bmul_bsshift (c f : BiSeries) :
    bsshift (bsev0 c ⊛ f) = bsev0 c ⊛ bsshift f := by
  funext n k
  simp only [bsshift, sshift, bmul_apply, bsev0, sconst_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul]

lemma bsev0_sum {ι : Type*} (s : Finset ι) (f : ι → BiSeries) :
    bsev0 (∑ i ∈ s, f i) = ∑ i ∈ s, bsev0 (f i) := by
  funext n k; simp only [bsev0, Finset.sum_apply, sconst]; split_ifs <;> simp

lemma bsev0_bconstS (s : Series) : bsev0 (bconstS s) = bconst (s 0) := by
  funext n k; unfold bsev0 bconst bconstS sconst; split_ifs <;> simp_all

lemma bsev0_bsvar : bsev0 bsvar = 0 := by
  funext n k; simp only [bsev0, bsvar, bconstS, sconst, Pi.zero_apply]; split_ifs <;> simp [svar]

lemma bxderiv_add (f g : BiSeries) : bxderiv (f + g) = bxderiv f + bxderiv g := by
  funext n k; simp [bxderiv]; ring

lemma bxderiv_sub (f g : BiSeries) : bxderiv (f - g) = bxderiv f - bxderiv g := by
  funext n k; simp [bxderiv]; ring

lemma bxderiv_neg (f : BiSeries) : bxderiv (-f) = -bxderiv f := by
  funext n; simp [bxderiv]

lemma bxderiv_smul_const (c : ℝ) (f : BiSeries) : bxderiv (c • f) = c • bxderiv f := by
  funext n k; simp [bxderiv]; ring

lemma bxderiv_sum {ι : Type*} (s : Finset ι) (f : ι → BiSeries) :
    bxderiv (∑ i ∈ s, f i) = ∑ i ∈ s, bxderiv (f i) := by
  funext n; simp [bxderiv, Finset.smul_sum]

lemma bxderiv_bconstS (s : Series) : bxderiv (bconstS s) = 0 := by
  funext n; simp [bxderiv, bconstS]

lemma bxderiv_bconst (c : ℝ) : bxderiv (bconst c) = 0 := bxderiv_bconstS _
lemma bxderiv_bsvar : bxderiv bsvar = 0 := bxderiv_bconstS _

lemma bxderiv_bsderiv (f : BiSeries) : bxderiv (bsderiv f) = bsderiv (bxderiv f) := by
  funext n; simp [bxderiv, bsderiv, sderiv_smul_const]

lemma bxderiv_bsev0 (f : BiSeries) : bxderiv (bsev0 f) = bsev0 (bxderiv f) := by
  funext n k; simp only [bxderiv, bsev0, Pi.smul_apply, smul_eq_mul, sconst]; split_ifs <;> simp

lemma bxderiv_bmul (f g : BiSeries) :
    bxderiv (f ⊛ g) = bxderiv f ⊛ g + f ⊛ bxderiv g := by
  funext n
  simp only [bxderiv, bmul_apply, Pi.add_apply, Finset.smul_sum]
  have hsplit :
      ∑ i ∈ range (n + 2), ((n + 1 : ℕ) : ℝ) • (f i ⋆ g (n + 1 - i)) =
      ∑ i ∈ range (n + 2), (((i : ℝ) • f i) ⋆ g (n + 1 - i) +
        f i ⋆ (((n + 1 - i : ℕ) : ℝ) • g (n + 1 - i))) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hin : i ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hcast : ((n + 1 - i : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) - (i : ℝ) := by
      rw [Nat.cast_sub hin]
    rw [smul_const_left, smul_const_right, hcast]
    funext k; simp; ring
  rw [hsplit, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, _root_.zero_smul, zero_smul, add_zero]
    apply Finset.sum_congr rfl
    intro i _
    have : n + 1 - (i + 1) = n - i := by omega
    rw [this]
  · rw [Finset.sum_range_succ]
    simp only [Nat.sub_self, Nat.cast_zero, _root_.zero_smul, smul_zero, add_zero]
    apply Finset.sum_congr rfl
    intro i hi
    have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hsub : n + 1 - i = (n - i) + 1 := by omega
    rw [hsub]

lemma bsderiv_add (f g : BiSeries) : bsderiv (f + g) = bsderiv f + bsderiv g := by
  funext n; exact sderiv_add (f n) (g n)

lemma bsderiv_sub (f g : BiSeries) : bsderiv (f - g) = bsderiv f - bsderiv g := by
  funext n; exact sderiv_sub (f n) (g n)

lemma bsderiv_neg (f : BiSeries) : bsderiv (-f) = -bsderiv f := by
  funext n; exact sderiv_neg (f n)

lemma bsderiv_smul_const (c : ℝ) (f : BiSeries) : bsderiv (c • f) = c • bsderiv f := by
  funext n; exact sderiv_smul_const c (f n)

lemma bsderiv_sum {ι : Type*} (s : Finset ι) (f : ι → BiSeries) :
    bsderiv (∑ i ∈ s, f i) = ∑ i ∈ s, bsderiv (f i) := by
  funext n; simp [bsderiv, sderiv_sum]

lemma bsderiv_bsev0 (f : BiSeries) : bsderiv (bsev0 f) = 0 := by
  funext n; exact sderiv_sconst (f n 0)

lemma bsderiv_bconst (c : ℝ) : bsderiv (bconst c) = 0 := by
  funext n; simp only [bsderiv, bconst, bconstS]; split_ifs
  · exact sderiv_sconst c
  · funext k; simp [sderiv]

lemma bsderiv_bsvar : bsderiv bsvar = bconst 1 := by
  funext n
  simp only [bsderiv, bsvar, bconst, bconstS]
  split_ifs
  · exact sderiv_svar
  · funext k; simp [sderiv]

lemma bsderiv_bmul (f g : BiSeries) :
    bsderiv (f ⊛ g) = bsderiv f ⊛ g + f ⊛ bsderiv g := by
  funext n
  simp only [bsderiv, bmul_apply, Pi.add_apply, sderiv_sum, sderiv_smul, Finset.sum_add_distrib]

lemma bLs_eq (f : BiSeries) :
    bLs f = bsderiv f - (bsvar ⊛ bsvar) ⊛ bsderiv f + ((1 / 3 : ℝ) • (bsvar ⊛ f)) := by
  unfold bLs bsvar
  rw [bconstS_bmul, bconstS_bmul]
  have heq : (fun m => svar ⋆ bconstS svar m) = bconstS (svar ⋆ svar) := by
    funext m; simp only [bconstS]; split_ifs
    · rfl
    · exact smul_zero svar
  rw [heq, bconstS_bmul]
  funext n
  rfl

lemma bT_sym1 (u v w : Fin 5 → BiSeries) : bT u v w = bT v u w := by
  unfold bT; apply Finset.sum_congr rfl; intro i _; rw [bmul_comm (u i) (v i)]

lemma bT_sym2 (u v w : Fin 5 → BiSeries) : bT u v w = bT u w v := by
  unfold bT; apply Finset.sum_congr rfl; intro i _
  rw [bmul_assoc, bmul_comm (v i) (w i), ← bmul_assoc]

lemma bP_eq_bT (u : Fin 5 → BiSeries) : bP u = bT u u u := rfl

lemma bT_add_right (u v w₁ w₂ : Fin 5 → BiSeries) :
    bT u v (w₁ + w₂) = bT u v w₁ + bT u v w₂ := by
  unfold bT; simp [bmul_add, Finset.sum_add_distrib]

lemma bT_add_mid (u v₁ v₂ w : Fin 5 → BiSeries) :
    bT u (v₁ + v₂) w = bT u v₁ w + bT u v₂ w := by
  rw [bT_sym2, bT_add_right, bT_sym2 u w v₁, bT_sym2 u w v₂]

lemma bT_add_left (u₁ u₂ v w : Fin 5 → BiSeries) :
    bT (u₁ + u₂) v w = bT u₁ v w + bT u₂ v w := by
  rw [bT_sym1, bT_add_mid, bT_sym1 v u₁ w, bT_sym1 v u₂ w]

lemma bT_bmul_right (u v w : Fin 5 → BiSeries) (c : BiSeries) :
    bT u v (fun i => c ⊛ w i) = c ⊛ bT u v w := by
  unfold bT; rw [bmul_sum]
  apply Finset.sum_congr rfl; intro i _; dsimp only
  rw [bmul_comm c (w i), ← bmul_assoc, bmul_comm _ c]

lemma bT_bmul_mid (u v w : Fin 5 → BiSeries) (c : BiSeries) :
    bT u (fun i => c ⊛ v i) w = c ⊛ bT u v w := by
  rw [bT_sym2, bT_bmul_right, bT_sym2]

lemma bT_bmul_left (u v w : Fin 5 → BiSeries) (c : BiSeries) :
    bT (fun i => c ⊛ u i) v w = c ⊛ bT u v w := by
  rw [bT_sym1, bT_bmul_mid, bT_sym1]

lemma bT_smul_right (u v w : Fin 5 → BiSeries) (c : ℝ) :
    bT u v (c • w) = c • bT u v w := by
  unfold bT; simp [bmul_const_right, Finset.smul_sum]

lemma bxderiv_bT (u v w : Fin 5 → BiSeries) :
    bxderiv (bT u v w) =
      bT (fun i => bxderiv (u i)) v w + bT u (fun i => bxderiv (v i)) w +
      bT u v (fun i => bxderiv (w i)) := by
  unfold bT
  rw [bxderiv_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _
  rw [bxderiv_bmul, bxderiv_bmul, add_bmul]

lemma bxderiv_bP (u : Fin 5 → BiSeries) :
    bxderiv (bP u) = (3 : ℝ) • bT u u (fun i => bxderiv (u i)) := by
  rw [bP_eq_bT, bxderiv_bT, bT_sym1 (fun i => bxderiv (u i)) u u,
    bT_sym2 u (fun i => bxderiv (u i)) u]
  funext n k; simp; ring

lemma bsderiv_bT (u v w : Fin 5 → BiSeries) :
    bsderiv (bT u v w) =
      bT (fun i => bsderiv (u i)) v w + bT u (fun i => bsderiv (v i)) w +
      bT u v (fun i => bsderiv (w i)) := by
  unfold bT
  rw [bsderiv_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _
  rw [bsderiv_bmul, bsderiv_bmul, add_bmul]

lemma bsderiv_bP (u : Fin 5 → BiSeries) :
    bsderiv (bP u) = (3 : ℝ) • bT u u (fun i => bsderiv (u i)) := by
  rw [bP_eq_bT, bsderiv_bT, bT_sym1 (fun i => bsderiv (u i)) u u,
    bT_sym2 u (fun i => bsderiv (u i)) u]
  funext n k; simp; ring

/-! ### Truncated equality (`mod x^(N+1)`) helpers for induction on `x`-degree -/

lemma bmul_eq_of_eq_le {f₁ f₂ g₁ g₂ : BiSeries} {N : ℕ}
    (hf : ∀ n ≤ N, f₁ n = f₂ n) (hg : ∀ n ≤ N, g₁ n = g₂ n) :
    ∀ n ≤ N, (f₁ ⊛ g₁) n = (f₂ ⊛ g₂) n := by
  intro n hn
  simp only [bmul_apply]
  apply Finset.sum_congr rfl
  intro i hi
  have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [hf i (by omega), hg (n - i) (by omega)]

lemma bmul_eq_zero_of_left_le {f g : BiSeries} {N : ℕ} (hf : ∀ n ≤ N, f n = 0) :
    ∀ n ≤ N, (f ⊛ g) n = 0 := by
  intro n hn
  have := bmul_eq_of_eq_le (f₁ := f) (f₂ := (0 : BiSeries)) hf (fun m _ => rfl : ∀ m ≤ N, g m = g m) n hn
  simpa [zero_bmul] using this

lemma bmul_eq_zero_of_right_le {f g : BiSeries} {N : ℕ} (hg : ∀ n ≤ N, g n = 0) :
    ∀ n ≤ N, (f ⊛ g) n = 0 := by
  intro n hn
  rw [bmul_comm]
  exact bmul_eq_zero_of_left_le hg n hn

/-! ### Recursive matrix inversion on `BiSeries` -/

def smatMul {d : ℕ} (A B : Matrix (Fin d) (Fin d) Series) : Matrix (Fin d) (Fin d) Series :=
  Matrix.of fun i j => ∑ k : Fin d, A i k ⋆ B k j

def smatOne (d : ℕ) : Matrix (Fin d) (Fin d) Series :=
  Matrix.of fun i j => sconst (if i = j then (1 : ℝ) else 0)

def bmatInv {d : ℕ} (M0inv : Matrix (Fin d) (Fin d) Series)
    (M : Matrix (Fin d) (Fin d) BiSeries) : ℕ → Matrix (Fin d) (Fin d) Series
  | 0 => M0inv
  | n + 1 =>
    Matrix.of fun i j =>
      -(∑ a : Fin d, M0inv i a ⋆
          ∑ p ∈ range (n + 1), ∑ b : Fin d, M a b (p + 1) ⋆ bmatInv M0inv M (n - p) b j)

def bmatInvBi {d : ℕ} (M0inv : Matrix (Fin d) (Fin d) Series)
    (M : Matrix (Fin d) (Fin d) BiSeries) : Matrix (Fin d) (Fin d) BiSeries :=
  Matrix.of fun i j n => bmatInv M0inv M n i j

lemma bmatInv_eq_of_recurrence {d : ℕ} (M0inv : Matrix (Fin d) (Fin d) Series)
    (M N : Matrix (Fin d) (Fin d) BiSeries)
    (h0 : ∀ i j, N i j 0 = M0inv i j)
    (hsucc : ∀ n i j, N i j (n + 1) =
      -(∑ a : Fin d, M0inv i a ⋆
          ∑ p ∈ range (n + 1), ∑ b : Fin d, M a b (p + 1) ⋆ N b j (n - p))) :
    N = bmatInvBi M0inv M := by
  suffices h : ∀ n i j, N i j n = bmatInv M0inv M n i j by
    ext i j n k; exact congr_fun (h n i j) k
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro i j
    cases n with
    | zero => rw [h0 i j]; rw [bmatInv]
    | succ n =>
      rw [hsucc n i j]
      simp only [bmatInv, Matrix.of_apply]
      congr 1
      apply Finset.sum_congr rfl; intro a _
      congr 1
      apply Finset.sum_congr rfl; intro p hp
      have hlt : n - p < n + 1 := by
        have := Finset.mem_range.mp hp; omega
      apply Finset.sum_congr rfl; intro b _
      congr 1
      exact ih (n - p) hlt b j

lemma bmatInv_mul_eq_one {d : ℕ} {M0inv : Matrix (Fin d) (Fin d) Series}
    {M : Matrix (Fin d) (Fin d) BiSeries}
    (h0 : ∀ r c, ∑ m : Fin d, M r m 0 ⋆ M0inv m c = sconst (if r = c then (1 : ℝ) else 0))
    (r c : Fin d) :
    ∑ m : Fin d, M r m ⊛ bmatInvBi M0inv M m c =
      bconst (if r = c then (1 : ℝ) else 0) := by
  funext n
  cases n with
  | zero =>
    simp only [Finset.sum_apply, bmul_apply, bmatInvBi, Matrix.of_apply, bconst, bconstS, ↓reduceIte]
    have h0_inv : bmatInv M0inv M 0 = M0inv := by rw [bmatInv]
    simpa [h0_inv] using h0 r c
  | succ n =>
    simp only [Finset.sum_apply, bmul_apply, bmatInvBi, Matrix.of_apply, bconst, bconstS,
      Nat.succ_ne_zero, ↓reduceIte]
    rw [Finset.sum_comm]
    rw [Finset.sum_range_succ']
    simp only [Nat.sub_zero]
    have hfirst : ∑ m : Fin d, M r m 0 ⋆ bmatInv M0inv M (n + 1) m c =
        -(∑ p ∈ range (n + 1), ∑ b : Fin d, M r b (p + 1) ⋆ bmatInv M0inv M (n - p) b c) := by
      simp only [bmatInv, Matrix.of_apply, smul_neg, Finset.sum_neg_distrib]
      congr 1
      have hdist : ∀ m : Fin d,
          M r m 0 ⋆ (∑ a : Fin d, M0inv m a ⋆
            ∑ p ∈ range (n + 1), ∑ b : Fin d, M a b (p + 1) ⋆ bmatInv M0inv M (n - p) b c) =
          ∑ a : Fin d, (M r m 0 ⋆ M0inv m a) ⋆
            ∑ p ∈ range (n + 1), ∑ b : Fin d, M a b (p + 1) ⋆ bmatInv M0inv M (n - p) b c := by
        intro m
        rw [smul_sum]
        apply Finset.sum_congr rfl; intro a _; rw [smul_assoc]
      simp_rw [hdist]
      rw [Finset.sum_comm]
      have hcol : ∀ a : Fin d,
          ∑ m : Fin d, (M r m 0 ⋆ M0inv m a) ⋆
            (∑ p ∈ range (n + 1), ∑ b : Fin d, M a b (p + 1) ⋆ bmatInv M0inv M (n - p) b c) =
          sconst (if r = a then (1 : ℝ) else 0) ⋆
            (∑ p ∈ range (n + 1), ∑ b : Fin d, M a b (p + 1) ⋆ bmatInv M0inv M (n - p) b c) := by
        intro a; rw [← sum_smul, h0 r a]
      simp_rw [hcol]
      rw [Finset.sum_eq_single r]
      · simp [sconst_one_smul]
      · intro a _ har; simp [Ne.symm har, sconst_smul]
      · intro hr; exact absurd (Finset.mem_univ r) hr
    have hrest : ∑ p ∈ range (n + 1), ∑ m : Fin d, M r m (p + 1) ⋆ bmatInv M0inv M (n + 1 - (p + 1)) m c =
        ∑ p ∈ range (n + 1), ∑ b : Fin d, M r b (p + 1) ⋆ bmatInv M0inv M (n - p) b c := by
      apply Finset.sum_congr rfl; intro p _
      have : n + 1 - (p + 1) = n - p := by omega
      rw [this]
    rw [hfirst, hrest]
    abel

/-! ### Banach-scale bounds `Bound2` and `Bound3` -/

def r0 : ℝ := 5 / 4
def R0 : ℝ := 3 / 2

lemma one_lt_r0 : (1 : ℝ) < r0 := by unfold r0; norm_num
lemma r0_lt_R0 : r0 < R0 := by unfold r0 R0; norm_num
lemma R0_sub_r0 : R0 - r0 = 1 / 4 := by unfold r0 R0; norm_num

def Bound2 (C B : ℝ) (N : ℕ) (f : BiSeries) : Prop :=
  ∀ n ≤ N, ∀ r, r0 ≤ r → r < R0 →
    WMem r (f n) ∧ wnorm r (f n) ≤ C / ((n + 1 : ℕ) : ℝ) ^ 2 * (B / (R0 - r)) ^ n

def Bound3 (A B : ℝ) (N : ℕ) (v : BiSeries) : Prop :=
  v 0 = 0 ∧ ∀ n, 1 ≤ n → n ≤ N → ∀ r, r0 ≤ r → r < R0 →
    WMem r (v n) ∧ wnorm r (v n) ≤ A / ((n + 1 : ℕ) : ℝ) ^ 3 * (B / (R0 - r)) ^ (n - 1)

lemma bound2_mono {C₁ C₂ B : ℝ} {N : ℕ} {f : BiSeries}
    (hC : C₁ ≤ C₂) (hB : 0 ≤ B) (hf : Bound2 C₁ B N f) : Bound2 C₂ B N f := by
  intro n hn r hr1 hr2
  obtain ⟨hm, hb⟩ := hf n hn r hr1 hr2
  refine ⟨hm, hb.trans ?_⟩
  have hpos : 0 < R0 - r := sub_pos.mpr hr2
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hC (by positivity))
    (pow_nonneg (div_nonneg hB hpos.le) n)

lemma bound2_le_N {C B : ℝ} {N₁ N₂ : ℕ} {f : BiSeries}
    (hN : N₁ ≤ N₂) (hf : Bound2 C B N₂ f) : Bound2 C B N₁ f :=
  fun n hn => hf n (hn.trans hN)

lemma bound3_le_N {A B : ℝ} {N₁ N₂ : ℕ} {v : BiSeries}
    (hN : N₁ ≤ N₂) (hv : Bound3 A B N₂ v) : Bound3 A B N₁ v :=
  ⟨hv.1, fun n h1 hn => hv.2 n h1 (hn.trans hN)⟩

lemma bound2_zero {C B : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B) (N : ℕ) : Bound2 C B N 0 := by
  intro n _ r _ hr2
  have hpos : 0 < R0 - r := sub_pos.mpr hr2
  exact ⟨wmem_zero r, by rw [Pi.zero_apply, wnorm_zero]; positivity⟩

lemma bound2_constS {C B : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B) (N : ℕ) {s : Series}
    (hs : WMem R0 s) (hnorm : wnorm R0 s ≤ C) : Bound2 C B N (bconstS s) := by
  intro n _ r hr1 hr2
  have hr0 : 0 ≤ r := by linarith [one_lt_r0]
  have hpos : 0 < R0 - r := sub_pos.mpr hr2
  cases n with
  | zero =>
    simp only [bconstS, ↓reduceIte, zero_add, Nat.cast_one, one_pow, div_one, pow_zero, mul_one]
    exact ⟨wmem_mono hr0 hr2.le hs, (wnorm_mono hr0 hr2.le hs).trans hnorm⟩
  | succ n =>
    simp only [bconstS, Nat.succ_ne_zero, ↓reduceIte]
    exact ⟨wmem_zero r, by rw [wnorm_zero]; positivity⟩

lemma bound2_const {B : ℝ} (hB : 0 ≤ B) (N : ℕ) (c : ℝ) : Bound2 |c| B N (bconst c) :=
  bound2_constS (abs_nonneg c) hB N (wmem_sconst R0 c) (by rw [wnorm_sconst])

lemma bound2_svar {B : ℝ} (hB : 0 ≤ B) (N : ℕ) : Bound2 R0 B N bsvar :=
  bound2_constS (by unfold R0; norm_num) hB N (wmem_svar R0) (by rw [wnorm_svar])

lemma bound2_add {C₁ C₂ B : ℝ} {N : ℕ} {f g : BiSeries}
    (hf : Bound2 C₁ B N f) (hg : Bound2 C₂ B N g) : Bound2 (C₁ + C₂) B N (f + g) := by
  intro n hn r hr1 hr2
  have hr0 : 0 ≤ r := by linarith [one_lt_r0]
  obtain ⟨hm1, hb1⟩ := hf n hn r hr1 hr2
  obtain ⟨hm2, hb2⟩ := hg n hn r hr1 hr2
  refine ⟨wmem_add hr0 hm1 hm2, ?_⟩
  calc wnorm r (f n + g n) ≤ wnorm r (f n) + wnorm r (g n) := wnorm_add hr0 hm1 hm2
    _ ≤ C₁ / ((n + 1 : ℕ) : ℝ) ^ 2 * (B / (R0 - r)) ^ n +
        C₂ / ((n + 1 : ℕ) : ℝ) ^ 2 * (B / (R0 - r)) ^ n := add_le_add hb1 hb2
    _ = (C₁ + C₂) / ((n + 1 : ℕ) : ℝ) ^ 2 * (B / (R0 - r)) ^ n := by ring

lemma bound2_neg {C B : ℝ} {N : ℕ} {f : BiSeries} (hf : Bound2 C B N f) : Bound2 C B N (-f) := by
  intro n hn r hr1 hr2
  obtain ⟨hm, hb⟩ := hf n hn r hr1 hr2
  exact ⟨wmem_neg hm, by rw [Pi.neg_apply, wnorm_neg]; exact hb⟩

lemma bound2_sub {C₁ C₂ B : ℝ} {N : ℕ} {f g : BiSeries}
    (hf : Bound2 C₁ B N f) (hg : Bound2 C₂ B N g) : Bound2 (C₁ + C₂) B N (f - g) := by
  rw [sub_eq_add_neg]; exact bound2_add hf (bound2_neg hg)

lemma bound2_smul {C B : ℝ} {N : ℕ} (c : ℝ) {f : BiSeries} (hf : Bound2 C B N f) :
    Bound2 (|c| * C) B N (c • f) := by
  intro n hn r hr1 hr2
  obtain ⟨hm, hb⟩ := hf n hn r hr1 hr2
  refine ⟨wmem_smul_const c hm, ?_⟩
  rw [Pi.smul_apply, wnorm_smul_const]
  calc |c| * wnorm r (f n)
      ≤ |c| * (C / ((n + 1 : ℕ) : ℝ) ^ 2 * (B / (R0 - r)) ^ n) :=
        mul_le_mul_of_nonneg_left hb (abs_nonneg c)
    _ = (|c| * C) / ((n + 1 : ℕ) : ℝ) ^ 2 * (B / (R0 - r)) ^ n := by ring

lemma bound2_sum {ι : Type*} {B : ℝ} (hB : 0 ≤ B) {N : ℕ} (s : Finset ι)
    (C : ι → ℝ) (f : ι → BiSeries) (hf : ∀ i ∈ s, Bound2 (C i) B N (f i)) :
    Bound2 (∑ i ∈ s, C i) B N (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using bound2_zero le_rfl hB N
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact bound2_add (hf a (mem_insert_self a s))
      (ih fun i hi => hf i (mem_insert_of_mem hi))

lemma bound2_sshift {C B : ℝ} {N : ℕ} {f : BiSeries} (hf : Bound2 C B N f) :
    Bound2 C B N (bsshift f) := by
  intro n hn r hr1 hr2
  obtain ⟨hm, hb⟩ := hf n hn r hr1 hr2
  have h1 : (1 : ℝ) ≤ r := by linarith [one_lt_r0]
  exact ⟨wmem_sshift (by linarith) hm, (wnorm_sshift h1 hm).trans hb⟩

lemma bound2_sev0 {C B : ℝ} {N : ℕ} {f : BiSeries} (hf : Bound2 C B N f) :
    Bound2 C B N (bsev0 f) := by
  intro n hn r hr1 hr2
  have hr0 : 0 ≤ r := by linarith [one_lt_r0]
  obtain ⟨hm, hb⟩ := hf n hn r hr1 hr2
  exact ⟨wmem_sconst r (f n 0), by
    rw [bsev0, wnorm_sconst]
    exact (abs_eval0_le_wnorm hr0 hm).trans hb⟩

/-- Elementary telescoping bound `∑_{j=0}^n 1 / (j+1)^2 ≤ 2`. -/
lemma sum_inv_sq_le_two (n : ℕ) :
    ∑ j ∈ range (n + 1), (1 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ 2 ≤ 2 - 1 / ((n + 1 : ℕ) : ℝ) := by
  induction n with
  | zero => simp; norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h1 : (1 : ℝ) / ((n + 1 + 1 : ℕ) : ℝ) ^ 2 ≤
        1 / ((n + 1 : ℕ) : ℝ) - 1 / ((n + 1 + 1 : ℕ) : ℝ) := by
      have ha : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have hb : (0 : ℝ) < ((n + 1 + 1 : ℕ) : ℝ) := by positivity
      have hdiff : 1 / ((n + 1 : ℕ) : ℝ) - 1 / ((n + 1 + 1 : ℕ) : ℝ) =
          1 / (((n + 1 : ℕ) : ℝ) * ((n + 1 + 1 : ℕ) : ℝ)) := by
        field_simp [ha.ne', hb.ne']
        push_cast; ring
      rw [hdiff]
      refine one_div_le_one_div_of_le (by positivity) ?_
      rw [sq]
      exact mul_le_mul_of_nonneg_right (by push_cast; linarith) hb.le
    linarith

/-- Elementary convolution bound `∑_{i=0}^n 1 / ((i+1)^2 (n-i+1)^2) ≤ 16 / (n+1)^2`. -/
lemma sum_conv_inv_sq_le (n : ℕ) :
    ∑ i ∈ range (n + 1),
      (1 : ℝ) / (((i + 1 : ℕ) : ℝ) ^ 2 * ((n - i + 1 : ℕ) : ℝ) ^ 2) ≤
      16 / ((n + 1 : ℕ) : ℝ) ^ 2 := by
  have hterm : ∀ i ∈ range (n + 1),
      (1 : ℝ) / (((i + 1 : ℕ) : ℝ) ^ 2 * ((n - i + 1 : ℕ) : ℝ) ^ 2) ≤
      (4 / ((n + 1 : ℕ) : ℝ) ^ 2) *
        (1 / ((i + 1 : ℕ) : ℝ) ^ 2 + 1 / ((n - i + 1 : ℕ) : ℝ) ^ 2) := by
    intro i hi
    have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have ha : (0 : ℝ) < ((i + 1 : ℕ) : ℝ) := by positivity
    have hb : (0 : ℝ) < ((n - i + 1 : ℕ) : ℝ) := by positivity
    have hc : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hsum : ((i + 1 : ℕ) : ℝ) + ((n - i + 1 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) + 1 := by
      have : (i + 1) + (n - i + 1) = (n + 1) + 1 := by omega
      exact_mod_cast this
    by_cases hle : ((n + 1 : ℕ) : ℝ) ≤ 2 * ((i + 1 : ℕ) : ℝ)
    · have hsq : ((n + 1 : ℕ) : ℝ) ^ 2 ≤ 4 * ((i + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
      have hdiv : 1 / ((i + 1 : ℕ) : ℝ) ^ 2 ≤ 4 / ((n + 1 : ℕ) : ℝ) ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
      calc (1 : ℝ) / (((i + 1 : ℕ) : ℝ) ^ 2 * ((n - i + 1 : ℕ) : ℝ) ^ 2)
          = (1 / ((i + 1 : ℕ) : ℝ) ^ 2) * (1 / ((n - i + 1 : ℕ) : ℝ) ^ 2) := by ring
        _ ≤ (4 / ((n + 1 : ℕ) : ℝ) ^ 2) * (1 / ((n - i + 1 : ℕ) : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right hdiv (by positivity)
        _ ≤ (4 / ((n + 1 : ℕ) : ℝ) ^ 2) *
              (1 / ((i + 1 : ℕ) : ℝ) ^ 2 + 1 / ((n - i + 1 : ℕ) : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left (by linarith [show (0 : ℝ) ≤ 1 / ((i + 1 : ℕ) : ℝ) ^ 2 by positivity])
              (by positivity)
    · have hle2 : ((n + 1 : ℕ) : ℝ) ≤ 2 * ((n - i + 1 : ℕ) : ℝ) := by linarith
      have hsq : ((n + 1 : ℕ) : ℝ) ^ 2 ≤ 4 * ((n - i + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
      have hdiv : 1 / ((n - i + 1 : ℕ) : ℝ) ^ 2 ≤ 4 / ((n + 1 : ℕ) : ℝ) ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
      calc (1 : ℝ) / (((i + 1 : ℕ) : ℝ) ^ 2 * ((n - i + 1 : ℕ) : ℝ) ^ 2)
          = (1 / ((n - i + 1 : ℕ) : ℝ) ^ 2) * (1 / ((i + 1 : ℕ) : ℝ) ^ 2) := by ring
        _ ≤ (4 / ((n + 1 : ℕ) : ℝ) ^ 2) * (1 / ((i + 1 : ℕ) : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right hdiv (by positivity)
        _ ≤ (4 / ((n + 1 : ℕ) : ℝ) ^ 2) *
              (1 / ((i + 1 : ℕ) : ℝ) ^ 2 + 1 / ((n - i + 1 : ℕ) : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left (by linarith [show (0 : ℝ) ≤ 1 / ((n - i + 1 : ℕ) : ℝ) ^ 2 by positivity])
              (by positivity)
  have h1 := Finset.sum_le_sum hterm
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at h1
  have href : ∑ i ∈ range (n + 1), (1 : ℝ) / ((n - i + 1 : ℕ) : ℝ) ^ 2 =
      ∑ j ∈ range (n + 1), (1 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ 2 := by
    rw [← Finset.sum_range_reflect (fun j => (1 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ 2) (n + 1)]
    apply Finset.sum_congr rfl; intro i _; simp
  rw [href] at h1
  have h2 : ∑ j ∈ range (n + 1), (1 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ 2 ≤ 2 := by
    have := sum_inv_sq_le_two n
    have hpos : (0 : ℝ) ≤ 1 / ((n + 1 : ℕ) : ℝ) := by positivity
    linarith
  calc ∑ i ∈ range (n + 1), (1 : ℝ) / (((i + 1 : ℕ) : ℝ) ^ 2 * ((n - i + 1 : ℕ) : ℝ) ^ 2)
      ≤ (4 / ((n + 1 : ℕ) : ℝ) ^ 2) *
          (∑ j ∈ range (n + 1), (1 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ 2 +
            ∑ j ∈ range (n + 1), (1 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ 2) := h1
    _ ≤ (4 / ((n + 1 : ℕ) : ℝ) ^ 2) * (2 + 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 16 / ((n + 1 : ℕ) : ℝ) ^ 2 := by ring

lemma bound2_mul {C₁ C₂ B : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hB : 0 ≤ B)
    {N : ℕ} {f g : BiSeries} (hf : Bound2 C₁ B N f) (hg : Bound2 C₂ B N g) :
    Bound2 (16 * C₁ * C₂) B N (f ⊛ g) := by
  intro n hn r hr1 hr2
  have hr0 : 0 ≤ r := by linarith [one_lt_r0]
  have hpos : 0 < R0 - r := sub_pos.mpr hr2
  have hmem_term : ∀ i ∈ range (n + 1), WMem r (f i ⋆ g (n - i)) := by
    intro i hi
    have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    exact wmem_mul hr0 (hf i (by omega) r hr1 hr2).1 (hg (n - i) (by omega) r hr1 hr2).1
  refine ⟨wmem_sum hr0 _ _ hmem_term, ?_⟩
  have hterm : ∀ i ∈ range (n + 1),
      wnorm r (f i ⋆ g (n - i)) ≤
        (C₁ * C₂ * (B / (R0 - r)) ^ n) *
          ((1 : ℝ) / (((i + 1 : ℕ) : ℝ) ^ 2 * ((n - i + 1 : ℕ) : ℝ) ^ 2)) := by
    intro i hi
    have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    obtain ⟨hm1, hb1⟩ := hf i (by omega) r hr1 hr2
    obtain ⟨hm2, hb2⟩ := hg (n - i) (by omega) r hr1 hr2
    have hpow : (B / (R0 - r)) ^ i * (B / (R0 - r)) ^ (n - i) = (B / (R0 - r)) ^ n := by
      rw [← pow_add, Nat.add_sub_of_le hin]
    calc wnorm r (f i ⋆ g (n - i))
        ≤ wnorm r (f i) * wnorm r (g (n - i)) := wnorm_mul hr0 hm1 hm2
      _ ≤ (C₁ / ((i + 1 : ℕ) : ℝ) ^ 2 * (B / (R0 - r)) ^ i) *
            (C₂ / ((n - i + 1 : ℕ) : ℝ) ^ 2 * (B / (R0 - r)) ^ (n - i)) :=
          mul_le_mul hb1 hb2 (wnorm_nonneg hr0 _) (by positivity)
      _ = (C₁ * C₂ * ((B / (R0 - r)) ^ i * (B / (R0 - r)) ^ (n - i))) *
            ((1 : ℝ) / (((i + 1 : ℕ) : ℝ) ^ 2 * ((n - i + 1 : ℕ) : ℝ) ^ 2)) := by ring
      _ = (C₁ * C₂ * (B / (R0 - r)) ^ n) *
            ((1 : ℝ) / (((i + 1 : ℕ) : ℝ) ^ 2 * ((n - i + 1 : ℕ) : ℝ) ^ 2)) := by rw [hpow]
  calc wnorm r ((f ⊛ g) n)
      ≤ ∑ i ∈ range (n + 1), wnorm r (f i ⋆ g (n - i)) := wnorm_sum hr0 _ _ hmem_term
    _ ≤ ∑ i ∈ range (n + 1), (C₁ * C₂ * (B / (R0 - r)) ^ n) *
          ((1 : ℝ) / (((i + 1 : ℕ) : ℝ) ^ 2 * ((n - i + 1 : ℕ) : ℝ) ^ 2)) :=
        Finset.sum_le_sum hterm
    _ = (C₁ * C₂ * (B / (R0 - r)) ^ n) *
          ∑ i ∈ range (n + 1), (1 : ℝ) / (((i + 1 : ℕ) : ℝ) ^ 2 * ((n - i + 1 : ℕ) : ℝ) ^ 2) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (C₁ * C₂ * (B / (R0 - r)) ^ n) * (16 / ((n + 1 : ℕ) : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left (sum_conv_inv_sq_le n) (by positivity)
    _ = (16 * C₁ * C₂) / ((n + 1 : ℕ) : ℝ) ^ 2 * (B / (R0 - r)) ^ n := by ring

lemma bound3_to_bound2 {A B : ℝ} (hA : 0 ≤ A) (hB : 0 < B) {N : ℕ} {v : BiSeries}
    (hv : Bound3 A B N v) : Bound2 (A / (4 * B)) B N v := by
  intro n hn r hr1 hr2
  have hpos : 0 < R0 - r := sub_pos.mpr hr2
  cases n with
  | zero =>
    rw [hv.1]
    exact ⟨wmem_zero r, by rw [wnorm_zero]; positivity⟩
  | succ n =>
    obtain ⟨hm, hb⟩ := hv.2 (n + 1) (Nat.succ_le_succ (Nat.zero_le n)) hn r hr1 hr2
    refine ⟨hm, ?_⟩
    have hdiff : R0 - r ≤ 1 / 4 := by linarith [R0_sub_r0]
    have hdiv : (R0 - r) / B ≤ 1 / (4 * B) := by
      rw [div_le_div_iff₀ hB (by positivity)]; nlinarith
    have hpow : (B / (R0 - r)) ^ n = ((R0 - r) / B) * (B / (R0 - r)) ^ (n + 1) := by
      rw [pow_succ]; field_simp [hB.ne', hpos.ne']
    have hle1 : (1 : ℝ) / ((n + 1 + 1 : ℕ) : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]; norm_cast; omega
    simp only [Nat.add_sub_cancel] at hb
    calc wnorm r (v (n + 1))
        ≤ A / ((n + 1 + 1 : ℕ) : ℝ) ^ 3 * (B / (R0 - r)) ^ n := hb
      _ = (A * ((R0 - r) / B) * (1 / ((n + 1 + 1 : ℕ) : ℝ))) /
            ((n + 1 + 1 : ℕ) : ℝ) ^ 2 * (B / (R0 - r)) ^ (n + 1) := by
          rw [hpow]; ring
      _ ≤ (A * (1 / (4 * B)) * 1) /
            ((n + 1 + 1 : ℕ) : ℝ) ^ 2 * (B / (R0 - r)) ^ (n + 1) := by
          refine mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right ?_ (by positivity)) (by positivity)
          exact mul_le_mul (mul_le_mul_of_nonneg_left hdiv hA) hle1 (by positivity) (by positivity)
      _ = (A / (4 * B)) / ((n + 1 + 1 : ℕ) : ℝ) ^ 2 * (B / (R0 - r)) ^ (n + 1) := by ring

lemma one_add_inv_pow_le_three (n : ℕ) (hn : 1 ≤ n) :
    (((n + 1 : ℕ) : ℝ) / (n : ℝ)) ^ (n - 1) ≤ 3 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hbase : ((n + 1 : ℕ) : ℝ) / (n : ℝ) = 1 + 1 / (n : ℝ) := by
    field_simp [hn_pos.ne']; push_cast; ring
  rw [hbase]
  have h1 : 1 + 1 / (n : ℝ) ≤ Real.exp (1 / (n : ℝ)) := by
    linarith [Real.add_one_le_exp (1 / (n : ℝ))]
  have hle_n : (1 + 1 / (n : ℝ)) ^ (n - 1) ≤ (1 + 1 / (n : ℝ)) ^ n :=
    pow_le_pow_right₀ (by linarith [show (0 : ℝ) ≤ 1 / (n : ℝ) by positivity]) (Nat.sub_le n 1)
  have hexp : (1 + 1 / (n : ℝ)) ^ n ≤ Real.exp 1 := by
    calc (1 + 1 / (n : ℝ)) ^ n ≤ (Real.exp (1 / (n : ℝ))) ^ n :=
          pow_le_pow_left₀ (by positivity) h1 n
      _ = Real.exp ((n : ℝ) * (1 / (n : ℝ))) := (Real.exp_natCast_mul n (1 / (n : ℝ))).symm
      _ = Real.exp 1 := by congr 1; field_simp [hn_pos.ne']
  have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  linarith

lemma bound3_sderiv {A B : ℝ} (hA : 0 ≤ A) (hB : 0 < B) {N : ℕ} {v : BiSeries}
    (hv : Bound3 A B N v) : Bound2 (3 * A / B) B N (bsderiv v) := by
  intro n hn r hr1 hr2
  have hr0 : 0 ≤ r := by linarith [one_lt_r0]
  have hpos : 0 < R0 - r := sub_pos.mpr hr2
  cases n with
  | zero =>
    have h0 : bsderiv v 0 = 0 := by
      simp only [bsderiv, hv.1]; funext k; simp [sderiv]
    rw [h0]
    exact ⟨wmem_zero r, by rw [wnorm_zero]; positivity⟩
  | succ n =>
    let m := n + 1
    let ρ : ℝ := r + (R0 - r) / ((m + 1 : ℕ) : ℝ)
    have hm1 : 1 ≤ m := Nat.succ_le_succ (Nat.zero_le n)
    have hrρ : r < ρ := by simp only [ρ]; linarith [show (0 : ℝ) < (R0 - r) / ((m + 1 : ℕ) : ℝ) by positivity]
    have hρR : ρ < R0 := by
      simp only [ρ]
      have h1 : (R0 - r) / ((m + 1 : ℕ) : ℝ) < R0 - r := by
        rw [div_lt_iff₀ (by positivity)]
        have : (1 : ℝ) < ((m + 1 : ℕ) : ℝ) := by norm_cast; omega
        nlinarith
      linarith
    obtain ⟨hm, hb⟩ := hv.2 m hm1 hn ρ (by linarith) hρR
    obtain ⟨hdm, hdb⟩ := wmem_and_wnorm_sderiv hr0 hrρ hm
    refine ⟨hdm, ?_⟩
    have hρr : ρ - r = (R0 - r) / ((m + 1 : ℕ) : ℝ) := by simp [ρ]
    have hRρ : R0 - ρ = (R0 - r) * ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) := by
      simp only [ρ]
      have hne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hne]; push_cast; ring
    have hfrac : B / (R0 - ρ) = (B / (R0 - r)) * (((m + 1 : ℕ) : ℝ) / (m : ℝ)) := by
      rw [hRρ]
      have hm_ne : (m : ℝ) ≠ 0 := by positivity
      have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hpos.ne', hm_ne, hm1_ne]
    have hpow_le : (((m + 1 : ℕ) : ℝ) / (m : ℝ)) ^ n ≤ 3 := by
      simpa [m] using one_add_inv_pow_le_three m hm1
    simp only [m, Nat.add_sub_cancel] at hb ⊢
    calc wnorm r (sderiv (v (n + 1)))
        ≤ (1 / (ρ - r)) * wnorm ρ (v (n + 1)) := hdb
      _ ≤ (1 / ((R0 - r) / ((n + 1 + 1 : ℕ) : ℝ))) *
            (A / ((n + 1 + 1 : ℕ) : ℝ) ^ 3 * (B / (R0 - ρ)) ^ n) := by
          rw [hρr]; exact mul_le_mul_of_nonneg_left hb (by positivity)
      _ = (A / B) / ((n + 1 + 1 : ℕ) : ℝ) ^ 2 * (B / (R0 - r)) ^ (n + 1) *
            (((n + 1 + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ n := by
          rw [hfrac, mul_pow, pow_succ (B / (R0 - r)) n]
          simp only [m]
          have hm1_ne : ((n + 1 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          field_simp [hpos.ne', hB.ne', hm1_ne]
      _ ≤ (A / B) / ((n + 1 + 1 : ℕ) : ℝ) ^ 2 * (B / (R0 - r)) ^ (n + 1) * 3 :=
          mul_le_mul_of_nonneg_left hpow_le (by positivity)
      _ = (3 * A / B) / ((n + 1 + 1 : ℕ) : ℝ) ^ 2 * (B / (R0 - r)) ^ (n + 1) := by ring

lemma bound3_integrate {C B : ℝ} (hC : 0 ≤ C) (hB : 0 < B) {N : ℕ} {v F : BiSeries}
    (hv0 : v 0 = 0)
    (hstep : ∀ n ≤ N, v (n + 1) = (1 / ((n + 1 : ℕ) : ℝ)) • F n)
    (hF : Bound2 C B N F) : Bound3 (8 * C) B (N + 1) v := by
  refine ⟨hv0, fun m hm1 hmN r hr1 hr2 => ?_⟩
  cases m with
  | zero => omega
  | succ n =>
    have hnN : n ≤ N := by omega
    obtain ⟨hm, hb⟩ := hF n hnN r hr1 hr2
    rw [hstep n hnN]
    refine ⟨wmem_smul_const _ hm, ?_⟩
    rw [wnorm_smul_const, abs_of_pos (by positivity : (0 : ℝ) < 1 / ((n + 1 : ℕ) : ℝ))]
    simp only [Nat.add_sub_cancel]
    have hcube : ((n + 1 + 1 : ℕ) : ℝ) ^ 3 ≤ 8 * ((n + 1 : ℕ) : ℝ) ^ 3 := by
      have h2 : ((n + 1 + 1 : ℕ) : ℝ) ≤ 2 * ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
      calc ((n + 1 + 1 : ℕ) : ℝ) ^ 3 ≤ (2 * ((n + 1 : ℕ) : ℝ)) ^ 3 :=
            pow_le_pow_left₀ (by positivity) h2 3
        _ = 8 * ((n + 1 : ℕ) : ℝ) ^ 3 := by ring
    have hdiv : 1 / ((n + 1 : ℕ) : ℝ) ^ 3 ≤ 8 / ((n + 1 + 1 : ℕ) : ℝ) ^ 3 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    have hpos : 0 < R0 - r := sub_pos.mpr hr2
    calc (1 / ((n + 1 : ℕ) : ℝ)) * wnorm r (F n)
        ≤ (1 / ((n + 1 : ℕ) : ℝ)) * (C / ((n + 1 : ℕ) : ℝ) ^ 2 * (B / (R0 - r)) ^ n) :=
          mul_le_mul_of_nonneg_left hb (by positivity)
      _ = C * (1 / ((n + 1 : ℕ) : ℝ) ^ 3) * (B / (R0 - r)) ^ n := by ring
      _ ≤ C * (8 / ((n + 1 + 1 : ℕ) : ℝ) ^ 3) * (B / (R0 - r)) ^ n :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiv hC) (by positivity)
      _ = (8 * C) / ((n + 1 + 1 : ℕ) : ℝ) ^ 3 * (B / (R0 - r)) ^ n := by ring

/-- Matrix inversion preserves `Bound2` with constant `2 * L0` whenever the
perturbation `ΔM` has small entrywise `Bound2 η B N`. -/
lemma bound2_bmatInv {d : ℕ} {L0 η B : ℝ} (hL0 : 0 ≤ L0) (hη : 0 ≤ η) (hB : 0 ≤ B)
    {N : ℕ} {M0inv : Matrix (Fin d) (Fin d) Series} {M : Matrix (Fin d) (Fin d) BiSeries}
    (hM0_mem : ∀ i j, WMem R0 (M0inv i j))
    (hM0_norm : ∀ i, ∑ j, wnorm R0 (M0inv i j) ≤ L0)
    (hΔ : ∀ i j, Bound2 η B N (fun n => if n = 0 then 0 else M i j n))
    (hsmall : 16 * (d : ℝ) * L0 * η ≤ 1 / 2) :
    ∀ i j, Bound2 (2 * L0) B N (bmatInvBi M0inv M i j) := by
  have hrow : ∀ n ≤ N, ∀ r, r0 ≤ r → r < R0 →
      (∀ i j, WMem r (bmatInv M0inv M n i j)) ∧
      (∀ i, ∑ j, wnorm r (bmatInv M0inv M n i j) ≤
        (2 * L0) / ((n + 1 : ℕ) : ℝ) ^ 2 * (B / (R0 - r)) ^ n) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn r hr1 hr2
      have hr0 : 0 ≤ r := by linarith [one_lt_r0]
      have hpos : 0 < R0 - r := sub_pos.mpr hr2
      cases n with
      | zero =>
        simp only [bmatInv, zero_add, Nat.cast_one, one_pow, div_one, pow_zero, mul_one]
        refine ⟨fun i j => wmem_mono hr0 hr2.le (hM0_mem i j), fun i => ?_⟩
        calc ∑ j, wnorm r (M0inv i j)
            ≤ ∑ j, wnorm R0 (M0inv i j) :=
              Finset.sum_le_sum fun j _ => wnorm_mono hr0 hr2.le (hM0_mem i j)
          _ ≤ L0 := hM0_norm i
          _ ≤ 2 * L0 := by linarith
      | succ n =>
        have hprev : ∀ p ∈ range (n + 1),
            (∀ b j, WMem r (bmatInv M0inv M (n - p) b j)) ∧
            (∀ b, ∑ j, wnorm r (bmatInv M0inv M (n - p) b j) ≤
              (2 * L0) / ((n - p + 1 : ℕ) : ℝ) ^ 2 * (B / (R0 - r)) ^ (n - p)) := by
          intro p hp
          have hpn : p ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
          exact ih (n - p) (by omega) (by omega) r hr1 hr2
        have hM_step : ∀ a b, ∀ p ∈ range (n + 1),
            WMem r (M a b (p + 1)) ∧
            wnorm r (M a b (p + 1)) ≤
              η / ((p + 1 + 1 : ℕ) : ℝ) ^ 2 * (B / (R0 - r)) ^ (p + 1) := by
          intro a b p hp
          have hpn : p ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
          simpa using hΔ a b (p + 1) (by omega) r hr1 hr2
        have hmem_ij : ∀ i j, WMem r (bmatInv M0inv M (n + 1) i j) := by
          intro i j
          simp only [bmatInv, Matrix.of_apply]
          apply wmem_neg
          apply wmem_sum hr0; intro a _
          apply wmem_mul hr0 (wmem_mono hr0 hr2.le (hM0_mem i a))
          apply wmem_sum hr0; intro p hp
          apply wmem_sum hr0; intro b _
          exact wmem_mul hr0 (hM_step a b p hp).1 ((hprev p hp).1 b j)
        refine ⟨hmem_ij, fun i => ?_⟩
        have hj_bound : ∀ j : Fin d,
            wnorm r (bmatInv M0inv M (n + 1) i j) ≤
            ∑ a, wnorm r (M0inv i a) *
              ∑ p ∈ range (n + 1), ∑ b,
                wnorm r (M a b (p + 1)) * wnorm r (bmatInv M0inv M (n - p) b j) := by
          intro j
          simp only [bmatInv, Matrix.of_apply, wnorm_neg]
          refine (wnorm_sum hr0 _ _ fun a _ => ?_).trans (Finset.sum_le_sum fun a _ => ?_)
          · apply wmem_mul hr0 (wmem_mono hr0 hr2.le (hM0_mem i a))
            apply wmem_sum hr0; intro p hp
            apply wmem_sum hr0; intro b _
            exact wmem_mul hr0 (hM_step a b p hp).1 ((hprev p hp).1 b j)
          · have hinner_mem : WMem r (∑ p ∈ range (n + 1), ∑ b : Fin d,
                M a b (p + 1) ⋆ bmatInv M0inv M (n - p) b j) := by
              apply wmem_sum hr0; intro p hp
              apply wmem_sum hr0; intro b _
              exact wmem_mul hr0 (hM_step a b p hp).1 ((hprev p hp).1 b j)
            refine (wnorm_mul hr0 (wmem_mono hr0 hr2.le (hM0_mem i a)) hinner_mem).trans ?_
            refine mul_le_mul_of_nonneg_left ?_ (wnorm_nonneg hr0 _)
            refine (wnorm_sum hr0 _ _ fun p hp => ?_).trans (Finset.sum_le_sum fun p hp => ?_)
            · apply wmem_sum hr0; intro b _
              exact wmem_mul hr0 (hM_step a b p hp).1 ((hprev p hp).1 b j)
            · refine (wnorm_sum hr0 _ _ fun b _ =>
                wmem_mul hr0 (hM_step a b p hp).1 ((hprev p hp).1 b j)).trans ?_
              exact Finset.sum_le_sum fun b _ =>
                wnorm_mul hr0 (hM_step a b p hp).1 ((hprev p hp).1 b j)
        have hconv : ∑ p ∈ range (n + 1),
            (1 : ℝ) / (((p + 1 + 1 : ℕ) : ℝ) ^ 2 * ((n - p + 1 : ℕ) : ℝ) ^ 2) ≤
            16 / ((n + 1 + 1 : ℕ) : ℝ) ^ 2 := by
          have h := sum_conv_inv_sq_le (n + 1)
          rw [Finset.sum_range_succ'] at h
          have h0_nn : (0 : ℝ) ≤ 1 / (((0 + 1 : ℕ) : ℝ) ^ 2 * ((n + 1 - 0 + 1 : ℕ) : ℝ) ^ 2) := by
            positivity
          have heq : ∑ p ∈ range (n + 1),
              (1 : ℝ) / (((p + 1 + 1 : ℕ) : ℝ) ^ 2 * ((n + 1 - (p + 1) + 1 : ℕ) : ℝ) ^ 2) =
              ∑ p ∈ range (n + 1),
              (1 : ℝ) / (((p + 1 + 1 : ℕ) : ℝ) ^ 2 * ((n - p + 1 : ℕ) : ℝ) ^ 2) := by
            apply Finset.sum_congr rfl; intro p _
            have hsub : n + 1 - (p + 1) + 1 = n - p + 1 := by omega
            rw [hsub]
          linarith
        calc ∑ j, wnorm r (bmatInv M0inv M (n + 1) i j)
            ≤ ∑ j, ∑ a, wnorm r (M0inv i a) *
                ∑ p ∈ range (n + 1), ∑ b,
                  wnorm r (M a b (p + 1)) * wnorm r (bmatInv M0inv M (n - p) b j) :=
              Finset.sum_le_sum fun j _ => hj_bound j
          _ = ∑ a, wnorm r (M0inv i a) *
                ∑ p ∈ range (n + 1), ∑ b,
                  wnorm r (M a b (p + 1)) * (∑ j, wnorm r (bmatInv M0inv M (n - p) b j)) := by
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro a _
              rw [← Finset.mul_sum]; congr 1
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro p _
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro b _
              rw [← Finset.mul_sum]
          _ ≤ ∑ a, wnorm r (M0inv i a) *
                ∑ p ∈ range (n + 1), ∑ _b : Fin d,
                  (η / ((p + 1 + 1 : ℕ) : ℝ) ^ 2 * (B / (R0 - r)) ^ (p + 1)) *
                  ((2 * L0) / ((n - p + 1 : ℕ) : ℝ) ^ 2 * (B / (R0 - r)) ^ (n - p)) := by
              apply Finset.sum_le_sum; intro a _
              refine mul_le_mul_of_nonneg_left ?_ (wnorm_nonneg hr0 _)
              apply Finset.sum_le_sum; intro p hp
              apply Finset.sum_le_sum; intro b _
              exact mul_le_mul (hM_step a b p hp).2 ((hprev p hp).2 b)
                (Finset.sum_nonneg fun _ _ => wnorm_nonneg hr0 _) (by positivity)
          _ = (∑ a, wnorm r (M0inv i a)) * ((d : ℝ) * η * (2 * L0) * (B / (R0 - r)) ^ (n + 1)) *
                ∑ p ∈ range (n + 1),
                  (1 : ℝ) / (((p + 1 + 1 : ℕ) : ℝ) ^ 2 * ((n - p + 1 : ℕ) : ℝ) ^ 2) := by
              have hinner : ∀ p ∈ range (n + 1),
                  ∑ _b : Fin d,
                    (η / ((p + 1 + 1 : ℕ) : ℝ) ^ 2 * (B / (R0 - r)) ^ (p + 1)) *
                    ((2 * L0) / ((n - p + 1 : ℕ) : ℝ) ^ 2 * (B / (R0 - r)) ^ (n - p)) =
                  ((d : ℝ) * η * (2 * L0) * (B / (R0 - r)) ^ (n + 1)) *
                    ((1 : ℝ) / (((p + 1 + 1 : ℕ) : ℝ) ^ 2 * ((n - p + 1 : ℕ) : ℝ) ^ 2)) := by
                intro p hp
                have hpn : p ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
                have hpow : (B / (R0 - r)) ^ (p + 1) * (B / (R0 - r)) ^ (n - p) =
                    (B / (R0 - r)) ^ (n + 1) := by
                  rw [← pow_add]; congr 1; omega
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                calc (d : ℝ) * ((η / ((p + 1 + 1 : ℕ) : ℝ) ^ 2 * (B / (R0 - r)) ^ (p + 1)) *
                        ((2 * L0) / ((n - p + 1 : ℕ) : ℝ) ^ 2 * (B / (R0 - r)) ^ (n - p)))
                    = ((d : ℝ) * η * (2 * L0) *
                        ((B / (R0 - r)) ^ (p + 1) * (B / (R0 - r)) ^ (n - p))) *
                        ((1 : ℝ) / (((p + 1 + 1 : ℕ) : ℝ) ^ 2 * ((n - p + 1 : ℕ) : ℝ) ^ 2)) := by ring
                  _ = _ := by rw [hpow]
              have hsum_inner : ∑ p ∈ range (n + 1), ∑ _b : Fin d,
                    (η / ((p + 1 + 1 : ℕ) : ℝ) ^ 2 * (B / (R0 - r)) ^ (p + 1)) *
                    ((2 * L0) / ((n - p + 1 : ℕ) : ℝ) ^ 2 * (B / (R0 - r)) ^ (n - p)) =
                  ((d : ℝ) * η * (2 * L0) * (B / (R0 - r)) ^ (n + 1)) *
                    ∑ p ∈ range (n + 1),
                      (1 : ℝ) / (((p + 1 + 1 : ℕ) : ℝ) ^ 2 * ((n - p + 1 : ℕ) : ℝ) ^ 2) := by
                rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
              simp_rw [hsum_inner]
              rw [← Finset.sum_mul]; ring
          _ ≤ L0 * ((d : ℝ) * η * (2 * L0) * (B / (R0 - r)) ^ (n + 1)) *
                (16 / ((n + 1 + 1 : ℕ) : ℝ) ^ 2) := by
              have hM0_r : ∑ a, wnorm r (M0inv i a) ≤ L0 :=
                (Finset.sum_le_sum fun a _ => wnorm_mono hr0 hr2.le (hM0_mem i a)).trans (hM0_norm i)
              have hnn1 : 0 ≤ (d : ℝ) * η * (2 * L0) * (B / (R0 - r)) ^ (n + 1) := by positivity
              exact mul_le_mul (mul_le_mul_of_nonneg_right hM0_r hnn1) hconv
                (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
          _ = ((16 * (d : ℝ) * L0 * η) * (2 * L0)) / ((n + 1 + 1 : ℕ) : ℝ) ^ 2 *
                (B / (R0 - r)) ^ (n + 1) := by ring
          _ ≤ ((1 / 2 : ℝ) * (2 * L0)) / ((n + 1 + 1 : ℕ) : ℝ) ^ 2 *
                (B / (R0 - r)) ^ (n + 1) := by
              refine mul_le_mul_of_nonneg_right
                (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hsmall (by linarith))
                  (by positivity)) (by positivity)
          _ ≤ (2 * L0) / ((n + 1 + 1 : ℕ) : ℝ) ^ 2 * (B / (R0 - r)) ^ (n + 1) := by
              refine mul_le_mul_of_nonneg_right
                (div_le_div_of_nonneg_right (by linarith) (by positivity)) (by positivity)
  intro i j n hn r hr1 hr2
  obtain ⟨hm, hsum⟩ := hrow n hn r hr1 hr2
  have hr0 : 0 ≤ r := by linarith [one_lt_r0]
  refine ⟨hm i j, ?_⟩
  exact (Finset.single_le_sum (f := fun j' => wnorm r (bmatInv M0inv M n i j'))
    (fun j' _ => wnorm_nonneg hr0 _) (Finset.mem_univ j)).trans (hsum i)

/-! ### Geometric convergence, evaluation `beval`, and `ContDiffAt ℝ ∞` -/

def GeoBound (f : BiSeries) (r ε : ℝ) : Prop :=
  0 < r ∧ 0 < ε ∧ ∃ M ≥ 0, ∀ n, WMem r (f n) ∧ wnorm r (f n) * ε ^ n ≤ M

lemma geoBound_of_bound2 {C B : ℝ} (hC : 0 ≤ C) (hB : 0 < B) {f : BiSeries}
    (hf : ∀ N, Bound2 C B N f) :
    GeoBound f ((r0 + R0) / 2) ((R0 - (r0 + R0) / 2) / B) := by
  let r₁ := (r0 + R0) / 2
  let ε₁ := (R0 - r₁) / B
  have hr₁_lo : r0 ≤ r₁ := by unfold r₁ r0 R0; norm_num
  have hr₁_hi : r₁ < R0 := by unfold r₁ r0 R0; norm_num
  have hr₁_pos : 0 < r₁ := by unfold r₁ r0 R0; norm_num
  have hR_pos : 0 < R0 - r₁ := sub_pos.mpr hr₁_hi
  have hε₁_pos : 0 < ε₁ := div_pos hR_pos hB
  refine ⟨hr₁_pos, hε₁_pos, C, hC, fun n => ?_⟩
  obtain ⟨hm, hb⟩ := hf n n le_rfl r₁ hr₁_lo hr₁_hi
  refine ⟨hm, ?_⟩
  have hcancel : (B / (R0 - r₁)) ^ n * ε₁ ^ n = 1 := by
    rw [← mul_pow]
    have : (B / (R0 - r₁)) * ε₁ = 1 := by simp only [ε₁]; field_simp [hB.ne', hR_pos.ne']
    rw [this, one_pow]
  have hle1 : (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]; exact_mod_cast Nat.one_le_pow 2 (n + 1) (Nat.succ_pos n)
  calc wnorm r₁ (f n) * ε₁ ^ n
      ≤ (C / ((n + 1 : ℕ) : ℝ) ^ 2 * (B / (R0 - r₁)) ^ n) * ε₁ ^ n :=
        mul_le_mul_of_nonneg_right hb (pow_nonneg hε₁_pos.le n)
    _ = C * (1 / ((n + 1 : ℕ) : ℝ) ^ 2) * ((B / (R0 - r₁)) ^ n * ε₁ ^ n) := by ring
    _ = C * (1 / ((n + 1 : ℕ) : ℝ) ^ 2) := by rw [hcancel, mul_one]
    _ ≤ C * 1 := mul_le_mul_of_nonneg_left hle1 hC
    _ = C := mul_one C

lemma geoBound_mono {f : BiSeries} {r r' ε ε' : ℝ}
    (hr' : 0 < r') (hr : r' ≤ r) (hε' : 0 < ε') (hε : ε' ≤ ε) (hf : GeoBound f r ε) :
    GeoBound f r' ε' := by
  obtain ⟨_, _, M, hM, h⟩ := hf
  refine ⟨hr', hε', M, hM, fun n => ?_⟩
  obtain ⟨hm, hb⟩ := h n
  refine ⟨wmem_mono hr'.le hr hm, ?_⟩
  calc wnorm r' (f n) * ε' ^ n
      ≤ wnorm r (f n) * ε ^ n :=
        mul_le_mul (wnorm_mono hr'.le hr hm) (pow_le_pow_left₀ hε'.le hε n)
          (pow_nonneg hε'.le n) (wnorm_nonneg (by linarith) _)
    _ ≤ M := hb

lemma geoBound_bxderiv {f : BiSeries} {r ε ε' : ℝ}
    (hε' : 0 < ε') (hε : ε' < ε) (hf : GeoBound f r ε) :
    GeoBound (bxderiv f) r ε' := by
  obtain ⟨hr, hε0, M, hM, h⟩ := hf
  have hθ0 : 0 ≤ ε' / ε := div_nonneg hε'.le hε0.le
  have hθ1 : ε' / ε < 1 := (div_lt_one hε0).mpr hε
  refine ⟨hr, hε', (1 / (ε - ε')) * M, by positivity, fun n => ?_⟩
  obtain ⟨hm, hb⟩ := h (n + 1)
  refine ⟨wmem_smul_const _ hm, ?_⟩
  rw [bxderiv, wnorm_smul_const, Nat.abs_cast]
  have hpow := nat_mul_pow_le_inv_one_sub hθ0 hθ1 n
  have hdiv : 1 / (1 - ε' / ε) = ε / (ε - ε') := by
    have hne : ε - ε' ≠ 0 := (sub_pos.mpr hε).ne'
    field_simp [hε0.ne', hne]
  rw [hdiv] at hpow
  have hmul : ((n + 1 : ℕ) : ℝ) * ε' ^ n ≤ (1 / (ε - ε')) * ε ^ (n + 1) := by
    have h1 := mul_le_mul_of_nonneg_right hpow (pow_nonneg hε0.le n)
    rw [mul_assoc, div_pow, div_mul_cancel₀ _ (pow_ne_zero n hε0.ne')] at h1
    calc ((n + 1 : ℕ) : ℝ) * ε' ^ n ≤ ε / (ε - ε') * ε ^ n := h1
      _ = (1 / (ε - ε')) * ε ^ (n + 1) := by rw [pow_succ]; ring
  calc ((n + 1 : ℕ) : ℝ) * wnorm r (f (n + 1)) * ε' ^ n
      = wnorm r (f (n + 1)) * (((n + 1 : ℕ) : ℝ) * ε' ^ n) := by ring
    _ ≤ wnorm r (f (n + 1)) * ((1 / (ε - ε')) * ε ^ (n + 1)) :=
        mul_le_mul_of_nonneg_left hmul (wnorm_nonneg hr.le _)
    _ = (1 / (ε - ε')) * (wnorm r (f (n + 1)) * ε ^ (n + 1)) := by ring
    _ ≤ (1 / (ε - ε')) * M := mul_le_mul_of_nonneg_left hb (by positivity)

lemma geoBound_bsderiv {f : BiSeries} {r r' ε : ℝ}
    (hr' : 0 < r') (hr : r' < r) (hf : GeoBound f r ε) :
    GeoBound (bsderiv f) r' ε := by
  obtain ⟨_, hε, M, hM, h⟩ := hf
  refine ⟨hr', hε, (1 / (r - r')) * M, by positivity, fun n => ?_⟩
  obtain ⟨hm, hb⟩ := h n
  obtain ⟨hdm, hdb⟩ := wmem_and_wnorm_sderiv hr'.le hr hm
  refine ⟨hdm, ?_⟩
  calc wnorm r' (sderiv (f n)) * ε ^ n
      ≤ ((1 / (r - r')) * wnorm r (f n)) * ε ^ n :=
        mul_le_mul_of_nonneg_right hdb (pow_nonneg hε.le n)
    _ = (1 / (r - r')) * (wnorm r (f n) * ε ^ n) := by ring
    _ ≤ (1 / (r - r')) * M := mul_le_mul_of_nonneg_left hb (by positivity)

def seval (f : Series) (s : ℝ) : ℝ := ∑' k, f k * s ^ k
def beval (f : BiSeries) (z : ℝ × ℝ) : ℝ := ∑' n, seval (f n) z.2 * z.1 ^ n

lemma summable_seval_abs {f : Series} {r s : ℝ} (hf : WMem r f) (hs : |s| ≤ r) :
    Summable fun k => |f k * s ^ k| := by
  refine hf.of_nonneg_of_le (fun k => abs_nonneg _) fun k => ?_
  rw [abs_mul, abs_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg s) hs k) (abs_nonneg _)

lemma summable_seval {f : Series} {r s : ℝ} (hf : WMem r f) (hs : |s| ≤ r) :
    Summable fun k => f k * s ^ k :=
  (summable_seval_abs hf hs).of_abs

lemma abs_tsum_le_tsum_abs {f : ℕ → ℝ} (hf : Summable fun n => |f n|) :
    |∑' n, f n| ≤ ∑' n, |f n| := by
  simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (f := f) (by simp only [Real.norm_eq_abs]; exact hf)

lemma abs_seval_le_wnorm {f : Series} {r s : ℝ} (hf : WMem r f) (hs : |s| ≤ r) :
    |seval f s| ≤ wnorm r f := by
  refine (abs_tsum_le_tsum_abs (summable_seval_abs hf hs)).trans
    ((summable_seval_abs hf hs).tsum_le_tsum (fun k => ?_) hf)
  rw [abs_mul, abs_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg s) hs k) (abs_nonneg _)

lemma seval_add {f g : Series} {r s : ℝ} (hf : WMem r f) (hg : WMem r g) (hs : |s| ≤ r) :
    seval (f + g) s = seval f s + seval g s := by
  unfold seval
  rw [← (summable_seval hf hs).tsum_add (summable_seval hg hs)]
  congr 1; funext k; simp [add_mul]

lemma seval_sub {f g : Series} {r s : ℝ} (hf : WMem r f) (hg : WMem r g) (hs : |s| ≤ r) :
    seval (f - g) s = seval f s - seval g s := by
  unfold seval
  rw [← (summable_seval hf hs).tsum_sub (summable_seval hg hs)]
  congr 1; funext k; simp [sub_mul]

lemma seval_neg (f : Series) (s : ℝ) : seval (-f) s = -seval f s := by
  unfold seval; rw [← tsum_neg]; congr 1; funext k; simp

lemma seval_smul_const (c : ℝ) (f : Series) (s : ℝ) : seval (c • f) s = c * seval f s := by
  unfold seval; rw [← tsum_mul_left]; congr 1; funext k; simp [mul_assoc]

lemma seval_zero (s : ℝ) : seval 0 s = 0 := by unfold seval; simp

lemma seval_sconst (c s : ℝ) : seval (sconst c) s = c := by
  unfold seval
  rw [tsum_eq_single 0]
  · simp [sconst]
  · intro k hk; simp [sconst, hk]

lemma seval_svar (s : ℝ) : seval svar s = s := by
  unfold seval
  rw [tsum_eq_single 1]
  · simp [svar]
  · intro k hk; simp [svar, hk]

lemma seval_sum {ι : Type*} {r s : ℝ} (t : Finset ι) (f : ι → Series)
    (hf : ∀ i ∈ t, WMem r (f i)) (hs : |s| ≤ r) :
    seval (∑ i ∈ t, f i) s = ∑ i ∈ t, seval (f i) s := by
  unfold seval
  rw [← Summable.tsum_finsetSum fun i hi => summable_seval (hf i hi) hs]
  congr 1; funext k; simp [Finset.sum_mul]

lemma seval_smul {f g : Series} {r s : ℝ} (hf : WMem r f) (hg : WMem r g) (hs : |s| ≤ r) :
    seval (f ⋆ g) s = seval f s * seval g s := by
  unfold seval
  rw [tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm
    (by simpa [Real.norm_eq_abs] using summable_seval_abs hf hs)
    (by simpa [Real.norm_eq_abs] using summable_seval_abs hg hs)]
  congr 1; funext k
  simp only [smul_apply, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro i hi
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hpow : s ^ k = s ^ i * s ^ (k - i) := by rw [← pow_add, Nat.add_sub_of_le hik]
  rw [hpow]; ring

lemma summable_wnorm_mul_pow {f : BiSeries} {r ε x : ℝ}
    (hf : GeoBound f r ε) (hx : |x| < ε) :
    Summable fun n => wnorm r (f n) * |x| ^ n := by
  obtain ⟨hr, hε, M, hM, h⟩ := hf
  have hθ0 : 0 ≤ |x| / ε := div_nonneg (abs_nonneg x) hε.le
  have hθ1 : |x| / ε < 1 := (div_lt_one hε).mpr hx
  refine ((summable_geometric_of_lt_one hθ0 hθ1).mul_left M).of_nonneg_of_le
    (fun n => mul_nonneg (wnorm_nonneg hr.le _) (pow_nonneg (abs_nonneg x) n)) fun n => ?_
  calc wnorm r (f n) * |x| ^ n
      = (wnorm r (f n) * ε ^ n) * (|x| / ε) ^ n := by
        rw [div_pow]; field_simp [hε.ne']
    _ ≤ M * (|x| / ε) ^ n := mul_le_mul_of_nonneg_right (h n).2 (pow_nonneg hθ0 n)

lemma summable_beval_abs {f : BiSeries} {r ε : ℝ} {z : ℝ × ℝ}
    (hf : GeoBound f r ε) (hx : |z.1| < ε) (hs : |z.2| ≤ r) :
    Summable fun n => |seval (f n) z.2 * z.1 ^ n| := by
  have ⟨_, _, _, _, h⟩ := hf
  refine (summable_wnorm_mul_pow hf hx).of_nonneg_of_le (fun _ => abs_nonneg _) fun n => ?_
  rw [abs_mul, abs_pow]
  exact mul_le_mul_of_nonneg_right (abs_seval_le_wnorm (h n).1 hs) (pow_nonneg (abs_nonneg _) n)

lemma summable_beval {f : BiSeries} {r ε : ℝ} {z : ℝ × ℝ}
    (hf : GeoBound f r ε) (hx : |z.1| < ε) (hs : |z.2| ≤ r) :
    Summable fun n => seval (f n) z.2 * z.1 ^ n :=
  (summable_beval_abs hf hx hs).of_abs

lemma beval_zero (z : ℝ × ℝ) : beval 0 z = 0 := by
  unfold beval; simp [seval_zero]

lemma beval_bconst (c : ℝ) (z : ℝ × ℝ) : beval (bconst c) z = c := by
  unfold beval
  rw [tsum_eq_single 0]
  · simp [bconst, bconstS, seval_sconst]
  · intro n hn; simp [bconst, bconstS, hn, seval_zero]

lemma beval_bsvar (z : ℝ × ℝ) : beval bsvar z = z.2 := by
  unfold beval
  rw [tsum_eq_single 0]
  · simp [bsvar, bconstS, seval_svar]
  · intro n hn; simp [bsvar, bconstS, hn, seval_zero]

lemma beval_add {f g : BiSeries} {r ε : ℝ} {z : ℝ × ℝ}
    (hf : GeoBound f r ε) (hg : GeoBound g r ε) (hx : |z.1| < ε) (hs : |z.2| ≤ r) :
    beval (f + g) z = beval f z + beval g z := by
  have ⟨_, _, _, _, hf'⟩ := hf
  have ⟨_, _, _, _, hg'⟩ := hg
  unfold beval
  rw [← (summable_beval hf hx hs).tsum_add (summable_beval hg hx hs)]
  congr 1; funext n
  rw [Pi.add_apply, seval_add (hf' n).1 (hg' n).1 hs, add_mul]

lemma beval_sub {f g : BiSeries} {r ε : ℝ} {z : ℝ × ℝ}
    (hf : GeoBound f r ε) (hg : GeoBound g r ε) (hx : |z.1| < ε) (hs : |z.2| ≤ r) :
    beval (f - g) z = beval f z - beval g z := by
  have ⟨_, _, _, _, hf'⟩ := hf
  have ⟨_, _, _, _, hg'⟩ := hg
  unfold beval
  rw [← (summable_beval hf hx hs).tsum_sub (summable_beval hg hx hs)]
  congr 1; funext n
  rw [Pi.sub_apply, seval_sub (hf' n).1 (hg' n).1 hs, sub_mul]

lemma beval_neg (f : BiSeries) (z : ℝ × ℝ) : beval (-f) z = -beval f z := by
  unfold beval; rw [← tsum_neg]; congr 1; funext n; simp [seval_neg]

lemma beval_smul_const (c : ℝ) (f : BiSeries) (z : ℝ × ℝ) :
    beval (c • f) z = c * beval f z := by
  unfold beval; rw [← tsum_mul_left]; congr 1; funext n
  simp [seval_smul_const, mul_assoc]

lemma beval_sum {ι : Type*} {r ε : ℝ} {z : ℝ × ℝ} (t : Finset ι) (f : ι → BiSeries)
    (hf : ∀ i ∈ t, GeoBound (f i) r ε) (hx : |z.1| < ε) (hs : |z.2| ≤ r) :
    beval (∑ i ∈ t, f i) z = ∑ i ∈ t, beval (f i) z := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [beval_zero]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hfa := hf a (mem_insert_self a t)
    have hft : GeoBound (∑ i ∈ t, f i) r ε := by
      have hpos : 0 < r ∧ 0 < ε := ⟨hfa.1, hfa.2.1⟩
      have hM : ∃ M ≥ 0, ∀ n, WMem r ((∑ i ∈ t, f i) n) ∧ wnorm r ((∑ i ∈ t, f i) n) * ε ^ n ≤ M := by
        choose M hM0 hMb using fun i : t => (hf i.1 (mem_insert_of_mem i.2)).2.2
        refine ⟨∑ i : t, M i, Finset.sum_nonneg fun i _ => hM0 i, fun n => ?_⟩
        have hmem : ∀ i ∈ t, WMem r (f i n) := fun i hi =>
          (hMb ⟨i, hi⟩ n).1
        refine ⟨by rw [Finset.sum_apply]; exact wmem_sum hpos.1.le t _ hmem, ?_⟩
        rw [Finset.sum_apply]
        calc wnorm r (∑ i ∈ t, f i n) * ε ^ n
            ≤ (∑ i ∈ t, wnorm r (f i n)) * ε ^ n :=
              mul_le_mul_of_nonneg_right (wnorm_sum hpos.1.le t _ hmem) (pow_nonneg hpos.2.le n)
          _ = ∑ i ∈ t, wnorm r (f i n) * ε ^ n := Finset.sum_mul _ _ _
          _ = ∑ i : t, wnorm r (f i.1 n) * ε ^ n := (Finset.sum_coe_sort t _).symm
          _ ≤ ∑ i : t, M i := Finset.sum_le_sum fun i _ => (hMb i n).2
      exact ⟨hpos.1, hpos.2, hM⟩
    rw [beval_add hfa hft hx hs, ih fun i hi => hf i (mem_insert_of_mem hi)]

lemma beval_bmul {f g : BiSeries} {r ε : ℝ} {z : ℝ × ℝ}
    (hf : GeoBound f r ε) (hg : GeoBound g r ε) (hx : |z.1| < ε) (hs : |z.2| ≤ r) :
    beval (f ⊛ g) z = beval f z * beval g z := by
  have ⟨hr, _, _, _, hf'⟩ := hf
  have ⟨_, _, _, _, hg'⟩ := hg
  unfold beval
  rw [tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm
    (by simpa [Real.norm_eq_abs] using summable_beval_abs hf hx hs)
    (by simpa [Real.norm_eq_abs] using summable_beval_abs hg hx hs)]
  congr 1; funext n
  have hmem : ∀ i ∈ range (n + 1), WMem r (f i ⋆ g (n - i)) := fun i _ =>
    wmem_mul hr.le (hf' i).1 (hg' (n - i)).1
  rw [bmul_apply, seval_sum (range (n + 1)) _ hmem hs, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro i hi
  have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hpow : z.1 ^ n = z.1 ^ i * z.1 ^ (n - i) := by rw [← pow_add, Nat.add_sub_of_le hin]
  rw [seval_smul (hf' i).1 (hg' (n - i)).1 hs, hpow]; ring

lemma geoBound_bmul {f g : BiSeries} {r ε ε' : ℝ}
    (hε' : 0 < ε') (hε : ε' < ε) (hf : GeoBound f r ε) (hg : GeoBound g r ε) :
    GeoBound (f ⊛ g) r ε' := by
  obtain ⟨hr, hε0, M1, hM1, hf'⟩ := hf
  obtain ⟨_, _, M2, hM2, hg'⟩ := hg
  have hθ0 : 0 ≤ ε' / ε := div_nonneg hε'.le hε0.le
  have hθ1 : ε' / ε < 1 := (div_lt_one hε0).mpr hε
  have h1θ : 0 < 1 - ε' / ε := sub_pos.mpr hθ1
  refine ⟨hr, hε', M1 * M2 / (1 - ε' / ε), div_nonneg (mul_nonneg hM1 hM2) h1θ.le, fun n => ?_⟩
  have hmem : ∀ i ∈ range (n + 1), WMem r (f i ⋆ g (n - i)) := fun i _ =>
    wmem_mul hr.le (hf' i).1 (hg' (n - i)).1
  refine ⟨wmem_sum hr.le _ _ hmem, ?_⟩
  have hpow : ((n + 1 : ℕ) : ℝ) * (ε' / ε) ^ n ≤ 1 / (1 - ε' / ε) :=
    nat_mul_pow_le_inv_one_sub hθ0 hθ1 n
  have hsum : wnorm r ((f ⊛ g) n) * ε ^ n ≤ ((n + 1 : ℕ) : ℝ) * (M1 * M2) := by
    calc wnorm r ((f ⊛ g) n) * ε ^ n
        ≤ (∑ i ∈ range (n + 1), wnorm r (f i ⋆ g (n - i))) * ε ^ n :=
          mul_le_mul_of_nonneg_right (wnorm_sum hr.le _ _ hmem) (pow_nonneg hε0.le n)
      _ = ∑ i ∈ range (n + 1), wnorm r (f i ⋆ g (n - i)) * ε ^ n := Finset.sum_mul _ _ _
      _ ≤ ∑ i ∈ range (n + 1), (wnorm r (f i) * ε ^ i) * (wnorm r (g (n - i)) * ε ^ (n - i)) := by
          apply Finset.sum_le_sum; intro i hi
          have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have hp : ε ^ n = ε ^ i * ε ^ (n - i) := by rw [← pow_add, Nat.add_sub_of_le hin]
          calc wnorm r (f i ⋆ g (n - i)) * ε ^ n
              ≤ (wnorm r (f i) * wnorm r (g (n - i))) * (ε ^ i * ε ^ (n - i)) := by
                rw [hp]; exact mul_le_mul_of_nonneg_right
                  (wnorm_mul hr.le (hf' i).1 (hg' (n - i)).1) (by positivity)
            _ = _ := by ring
      _ ≤ ∑ _i ∈ range (n + 1), (M1 * M2) := by
          apply Finset.sum_le_sum; intro i _
          exact mul_le_mul (hf' i).2 (hg' (n - i)).2
            (mul_nonneg (wnorm_nonneg hr.le _) (pow_nonneg hε0.le _)) hM1
      _ = ((n + 1 : ℕ) : ℝ) * (M1 * M2) := by simp [Finset.sum_const, nsmul_eq_mul]
  calc wnorm r ((f ⊛ g) n) * ε' ^ n
      = (wnorm r ((f ⊛ g) n) * ε ^ n) * (ε' / ε) ^ n := by
        rw [div_pow]; field_simp [hε0.ne']
    _ ≤ (((n + 1 : ℕ) : ℝ) * (M1 * M2)) * (ε' / ε) ^ n :=
        mul_le_mul_of_nonneg_right hsum (pow_nonneg hθ0 n)
    _ = (M1 * M2) * (((n + 1 : ℕ) : ℝ) * (ε' / ε) ^ n) := by ring
    _ ≤ (M1 * M2) * (1 / (1 - ε' / ε)) := mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = M1 * M2 / (1 - ε' / ε) := by ring

lemma beval_bT {u v w : Fin 5 → BiSeries} {r ε : ℝ} {z : ℝ × ℝ}
    (hu : ∀ i, GeoBound (u i) r ε) (hv : ∀ i, GeoBound (v i) r ε)
    (hw : ∀ i, GeoBound (w i) r ε) (hx : |z.1| < ε) (hs : |z.2| ≤ r) :
    beval (bT u v w) z = ∑ i, beval (u i) z * beval (v i) z * beval (w i) z := by
  let ε₁ := (|z.1| + ε) / 2
  have hε₁_lo : |z.1| < ε₁ := by simp only [ε₁]; linarith
  have hε₁_hi : ε₁ < ε := by simp only [ε₁]; linarith
  have hε₁_pos : 0 < ε₁ := lt_of_le_of_lt (abs_nonneg _) hε₁_lo
  let ε₂ := (|z.1| + ε₁) / 2
  have hε₂_lo : |z.1| < ε₂ := by simp only [ε₂]; linarith
  have hε₂_hi : ε₂ < ε₁ := by simp only [ε₂]; linarith
  have hε₂_pos : 0 < ε₂ := lt_of_le_of_lt (abs_nonneg _) hε₂_lo
  unfold bT
  rw [beval_sum (Finset.univ) _ (fun i _ =>
    geoBound_bmul hε₂_pos hε₂_hi (geoBound_bmul hε₁_pos hε₁_hi (hu i) (hv i))
      (geoBound_mono (hw i).1 le_rfl hε₁_pos hε₁_hi.le (hw i))) hε₂_lo hs]
  apply Finset.sum_congr rfl; intro i _
  rw [beval_bmul (geoBound_bmul hε₁_pos hε₁_hi (hu i) (hv i))
        (geoBound_mono (hw i).1 le_rfl hε₁_pos hε₁_hi.le (hw i)) hε₁_lo hs,
      beval_bmul (hu i) (hv i) hx hs]

lemma beval_bP {u : Fin 5 → BiSeries} {r ε : ℝ} {z : ℝ × ℝ}
    (hu : ∀ i, GeoBound (u i) r ε) (hx : |z.1| < ε) (hs : |z.2| ≤ r) :
    beval (bP u) z = ∑ i, (beval (u i) z) ^ 3 := by
  rw [bP_eq_bT, beval_bT hu hu hu hx hs]
  apply Finset.sum_congr rfl; intro i _; ring

/-! ### Elementary power-remainder bounds and `HasFDerivAt` / `ContDiffAt ℝ ∞` -/

lemma abs_pow_sub_pow_le (a δ : ℝ) :
    ∀ m : ℕ, |(a + δ) ^ m - a ^ m| ≤ (m : ℝ) * (|a| + |δ|) ^ (m - 1) * |δ|
  | 0 => by simp
  | 1 => by simp
  | m + 2 => by
    have ih := abs_pow_sub_pow_le a δ (m + 1)
    have hR : |a + δ| ≤ |a| + |δ| := abs_add_le a δ
    have haR : |a| ≤ |a| + |δ| := le_add_of_nonneg_right (abs_nonneg δ)
    have hR_nn : 0 ≤ |a| + |δ| := by positivity
    have hid : (a + δ) ^ (m + 2) - a ^ (m + 2) =
        (a + δ) * ((a + δ) ^ (m + 1) - a ^ (m + 1)) + a ^ (m + 1) * δ := by ring
    rw [hid]
    calc |(a + δ) * ((a + δ) ^ (m + 1) - a ^ (m + 1)) + a ^ (m + 1) * δ|
        ≤ |(a + δ) * ((a + δ) ^ (m + 1) - a ^ (m + 1))| + |a ^ (m + 1) * δ| := abs_add_le _ _
      _ = |a + δ| * |(a + δ) ^ (m + 1) - a ^ (m + 1)| + |a| ^ (m + 1) * |δ| := by
          rw [abs_mul, abs_mul, abs_pow]
      _ ≤ (|a| + |δ|) * (((m + 1 : ℕ) : ℝ) * (|a| + |δ|) ^ m * |δ|) +
            (|a| + |δ|) ^ (m + 1) * |δ| := by
          refine add_le_add ?_ (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg a) haR _) (abs_nonneg δ))
          exact mul_le_mul hR (by simpa using ih) (abs_nonneg _) hR_nn
      _ = ((m + 2 : ℕ) : ℝ) * (|a| + |δ|) ^ (m + 1) * |δ| := by
          rw [pow_succ]; push_cast; ring

lemma abs_pow_taylor_rem_le (a δ : ℝ) :
    ∀ m : ℕ, |(a + δ) ^ (m + 2) - a ^ (m + 2) - ((m + 2 : ℕ) : ℝ) * a ^ (m + 1) * δ| ≤
      ((m + 2 : ℕ) : ℝ) ^ 2 * (|a| + |δ|) ^ m * |δ| ^ 2
  | 0 => by
    have hid : (a + δ) ^ 2 - a ^ 2 - ((0 + 2 : ℕ) : ℝ) * a ^ 1 * δ = δ ^ 2 := by push_cast; ring
    rw [hid, abs_pow, pow_zero, mul_one]
    norm_num
    nlinarith [sq_nonneg |δ|]
  | m + 1 => by
    have ih := abs_pow_taylor_rem_le a δ m
    have hR : |a + δ| ≤ |a| + |δ| := abs_add_le a δ
    have haR : |a| ≤ |a| + |δ| := le_add_of_nonneg_right (abs_nonneg δ)
    have hR_nn : 0 ≤ |a| + |δ| := by positivity
    have hid : (a + δ) ^ (m + 3) - a ^ (m + 3) - ((m + 3 : ℕ) : ℝ) * a ^ (m + 2) * δ =
        (a + δ) * ((a + δ) ^ (m + 2) - a ^ (m + 2) - ((m + 2 : ℕ) : ℝ) * a ^ (m + 1) * δ) +
        ((m + 2 : ℕ) : ℝ) * a ^ (m + 1) * δ ^ 2 := by
      push_cast; ring
    rw [hid]
    calc |(a + δ) * ((a + δ) ^ (m + 2) - a ^ (m + 2) - ((m + 2 : ℕ) : ℝ) * a ^ (m + 1) * δ) +
            ((m + 2 : ℕ) : ℝ) * a ^ (m + 1) * δ ^ 2|
        ≤ |(a + δ) * ((a + δ) ^ (m + 2) - a ^ (m + 2) - ((m + 2 : ℕ) : ℝ) * a ^ (m + 1) * δ)| +
            |((m + 2 : ℕ) : ℝ) * a ^ (m + 1) * δ ^ 2| := abs_add_le _ _
      _ = |a + δ| * |(a + δ) ^ (m + 2) - a ^ (m + 2) - ((m + 2 : ℕ) : ℝ) * a ^ (m + 1) * δ| +
            ((m + 2 : ℕ) : ℝ) * |a| ^ (m + 1) * |δ| ^ 2 := by
          rw [abs_mul, abs_mul, abs_mul, Nat.abs_cast, abs_pow, abs_pow]
      _ ≤ (|a| + |δ|) * (((m + 2 : ℕ) : ℝ) ^ 2 * (|a| + |δ|) ^ m * |δ| ^ 2) +
            ((m + 2 : ℕ) : ℝ) * (|a| + |δ|) ^ (m + 1) * |δ| ^ 2 := by
          refine add_le_add ?_ ?_
          · exact mul_le_mul hR ih (abs_nonneg _) hR_nn
          · exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg a) haR _) (by positivity))
              (sq_nonneg _)
      _ = (((m + 2 : ℕ) : ℝ) ^ 2 + ((m + 2 : ℕ) : ℝ)) * (|a| + |δ|) ^ (m + 1) * |δ| ^ 2 := by
          rw [pow_succ]; ring
      _ ≤ ((m + 3 : ℕ) : ℝ) ^ 2 * (|a| + |δ|) ^ (m + 1) * |δ| ^ 2 := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hR_nn _))
            (sq_nonneg _)
          push_cast; nlinarith

lemma sq_nat_mul_pow_le {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < 1) (m : ℕ) :
    ((m + 2 : ℕ) : ℝ) ^ 2 * θ ^ m ≤ 16 / (1 - θ) ^ 2 := by
  have hpos : 0 < 1 - θ := sub_pos.mpr h1
  let u := Real.sqrt θ
  have hu0 : 0 ≤ u := Real.sqrt_nonneg θ
  have hu1 : u < 1 := by rw [Real.sqrt_lt' zero_lt_one]; simpa using h1
  have hu2 : u ^ 2 = θ := Real.sq_sqrt h0
  have h1u : 1 - θ = (1 - u) * (1 + u) := by rw [← hu2]; ring
  have hbound := nat_mul_pow_le_inv_one_sub hu0 hu1 m
  have hsq' : (((m + 1 : ℕ) : ℝ) * u ^ m) ^ 2 ≤ (1 / (1 - u)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hbound 2
  have hpow_u : (u ^ m) ^ 2 = θ ^ m := by rw [← pow_mul, mul_comm m 2, pow_mul, hu2]
  have h1u_le : 1 / (1 - u) ≤ 2 / (1 - θ) := by
    rw [div_le_div_iff₀ (sub_pos.mpr hu1) hpos, h1u]
    nlinarith [hu1]
  have hsq'' : (1 / (1 - u)) ^ 2 ≤ (2 / (1 - θ)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h1u_le 2
  have h2 : ((m + 2 : ℕ) : ℝ) ≤ 2 * ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
  calc ((m + 2 : ℕ) : ℝ) ^ 2 * θ ^ m
      ≤ (2 * ((m + 1 : ℕ) : ℝ)) ^ 2 * θ ^ m :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h2 2) (pow_nonneg h0 m)
    _ = 4 * (((m + 1 : ℕ) : ℝ) * u ^ m) ^ 2 := by rw [mul_pow, mul_pow, hpow_u]; ring
    _ ≤ 4 * (2 / (1 - θ)) ^ 2 := mul_le_mul_of_nonneg_left (hsq'.trans hsq'') (by norm_num)
    _ = 16 / (1 - θ) ^ 2 := by rw [div_pow]; ring

lemma seval_taylor_bound {f : Series} {r r' s k : ℝ}
    (hf : WMem r f) (hr' : 0 < r') (hrr : r' < r) (hs : |s| + |k| ≤ r') :
    |seval f (s + k) - seval f s - k * seval (sderiv f) s| ≤
      (16 / (r - r') ^ 2) * wnorm r f * |k| ^ 2 := by
  have hr : 0 < r := lt_trans hr' hrr
  have hs_le : |s| ≤ r' := by linarith [abs_nonneg k]
  have hsk_le : |s + k| ≤ r' := (abs_add_le s k).trans hs
  have hfd : WMem r' (sderiv f) := wmem_sderiv hr'.le hrr hf
  have h1 := summable_seval (wmem_mono hr'.le hrr.le hf) hsk_le
  have h2 := summable_seval (wmem_mono hr'.le hrr.le hf) hs_le
  have h4 : Summable fun m => f m * (if m = 0 then 0 else ((m : ℝ) * s ^ (m - 1) * k)) := by
    rw [← summable_nat_add_iff 1]
    refine ((summable_seval hfd hs_le).mul_left k).congr fun m => ?_
    simp [sderiv]; ring
  have hshift : ∑' m, k * (sderiv f m * s ^ m) =
      ∑' m, f m * (if m = 0 then 0 else ((m : ℝ) * s ^ (m - 1) * k)) := by
    rw [h4.tsum_eq_zero_add]
    simp only [↓reduceIte, mul_zero, zero_add, Nat.add_sub_cancel, Nat.succ_ne_zero]
    congr 1; funext m; simp [sderiv]; ring
  have hdiff : seval f (s + k) - seval f s - k * seval (sderiv f) s =
      ∑' m, f m * ((s + k) ^ m - s ^ m - if m = 0 then 0 else ((m : ℝ) * s ^ (m - 1) * k)) := by
    unfold seval
    rw [← tsum_mul_left, hshift]
    rw [← h1.tsum_sub h2, ← (h1.sub h2).tsum_sub h4]
    congr 1; funext m; ring
  rw [hdiff]
  have hθ0 : 0 ≤ r' / r := div_nonneg hr'.le hr.le
  have hθ1 : r' / r < 1 := (div_lt_one hr).mpr hrr
  have hterm : ∀ m, |f m * ((s + k) ^ m - s ^ m -
      if m = 0 then 0 else ((m : ℝ) * s ^ (m - 1) * k))| ≤
      ((16 / (r - r') ^ 2) * |k| ^ 2) * (|f m| * r ^ m) := by
    intro m
    cases m with
    | zero => simp; positivity
    | succ m =>
      cases m with
      | zero => simp; positivity
      | succ m =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, abs_mul]
        have hrem := abs_pow_taylor_rem_le s k m
        have hpow_le : (|s| + |k|) ^ m ≤ r' ^ m := pow_le_pow_left₀ (by positivity) hs m
        have hsq := sq_nat_mul_pow_le hθ0 hθ1 m
        have hdiv : 16 / (1 - r' / r) ^ 2 = 16 * r ^ 2 / (r - r') ^ 2 := by
          have hne : r - r' ≠ 0 := (sub_pos.mpr hrr).ne'
          field_simp [hr.ne', hne]
        rw [hdiv] at hsq
        have hmul : ((m + 2 : ℕ) : ℝ) ^ 2 * r' ^ m ≤ (16 / (r - r') ^ 2) * r ^ (m + 2) := by
          have h1' := mul_le_mul_of_nonneg_right hsq (pow_nonneg hr.le m)
          rw [mul_assoc, div_pow, div_mul_cancel₀ _ (pow_ne_zero m hr.ne')] at h1'
          calc ((m + 2 : ℕ) : ℝ) ^ 2 * r' ^ m ≤ 16 * r ^ 2 / (r - r') ^ 2 * r ^ m := h1'
            _ = (16 / (r - r') ^ 2) * r ^ (m + 2) := by rw [pow_add]; ring
        calc |f (m + 2)| * |(s + k) ^ (m + 2) - s ^ (m + 2) - ((m + 2 : ℕ) : ℝ) * s ^ (m + 1) * k|
            ≤ |f (m + 2)| * (((m + 2 : ℕ) : ℝ) ^ 2 * (|s| + |k|) ^ m * |k| ^ 2) :=
              mul_le_mul_of_nonneg_left hrem (abs_nonneg _)
          _ ≤ |f (m + 2)| * (((m + 2 : ℕ) : ℝ) ^ 2 * r' ^ m * |k| ^ 2) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hpow_le (by positivity)) (sq_nonneg _)) (abs_nonneg _)
          _ ≤ |f (m + 2)| * (((16 / (r - r') ^ 2) * r ^ (m + 2)) * |k| ^ 2) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmul (sq_nonneg _)) (abs_nonneg _)
          _ = ((16 / (r - r') ^ 2) * |k| ^ 2) * (|f (m + 2)| * r ^ (m + 2)) := by ring
  have hsum_abs : Summable fun m => |f m * ((s + k) ^ m - s ^ m -
      if m = 0 then 0 else ((m : ℝ) * s ^ (m - 1) * k))| :=
    (hf.mul_left ((16 / (r - r') ^ 2) * |k| ^ 2)).of_nonneg_of_le (fun _ => abs_nonneg _) hterm
  calc |∑' m, f m * ((s + k) ^ m - s ^ m - if m = 0 then 0 else ((m : ℝ) * s ^ (m - 1) * k))|
      ≤ ∑' m, |f m * ((s + k) ^ m - s ^ m - if m = 0 then 0 else ((m : ℝ) * s ^ (m - 1) * k))| :=
        abs_tsum_le_tsum_abs hsum_abs
    _ ≤ ∑' m, ((16 / (r - r') ^ 2) * |k| ^ 2) * (|f m| * r ^ m) :=
        hsum_abs.tsum_le_tsum hterm (hf.mul_left _)
    _ = (16 / (r - r') ^ 2) * wnorm r f * |k| ^ 2 := by
        rw [tsum_mul_left]; unfold wnorm; ring

lemma hasFDerivAt_beval {f : BiSeries} {r ε : ℝ} (hf : GeoBound f r ε)
    {z : ℝ × ℝ} (hx : |z.1| < ε) (hs : |z.2| < r) :
    HasFDerivAt (beval f)
      ((beval (bxderiv f) z) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (beval (bsderiv f) z) • ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
  have ⟨hr, hε, M, hM, hf'⟩ := hf
  -- Pick intermediate radii |z.2| < r' < r and |z.1| < ε' < ε'' < ε
  let r' := (|z.2| + r) / 2
  let ε' := (|z.1| + ε) / 2
  let ε'' := (ε' + ε) / 2
  have hr'_lo : |z.2| < r' := by simp only [r']; linarith
  have hr'_hi : r' < r := by simp only [r']; linarith
  have hr'_pos : 0 < r' := lt_of_le_of_lt (abs_nonneg _) hr'_lo
  have hε'_lo : |z.1| < ε' := by simp only [ε']; linarith
  have hε'_hi : ε' < ε := by simp only [ε']; linarith
  have hε'_pos : 0 < ε' := lt_of_le_of_lt (abs_nonneg _) hε'_lo
  have hε''_lo : ε' < ε'' := by simp only [ε'']; linarith
  have hε''_hi : ε'' < ε := by simp only [ε'']; linarith
  have hε''_pos : 0 < ε'' := lt_trans hε'_pos hε''_lo
  let δ := min (ε' - |z.1|) (r' - |z.2|)
  have hδ : 0 < δ := lt_min (sub_pos.mpr hε'_lo) (sub_pos.mpr hr'_lo)
  let θ := ε'' / ε
  have hθ0 : 0 ≤ θ := div_nonneg hε''_pos.le hε.le
  have hθ1 : θ < 1 := (div_lt_one hε).mpr hε''_hi
  let K : ℝ := 16 / (r - r') ^ 2 + (1 / (r - r')) * (1 / (ε'' - ε')) + 16 / (ε'' - ε') ^ 2
  have hK_nn : 0 ≤ K := by
    have h1 : 0 < r - r' := sub_pos.mpr hr'_hi
    have h2 : 0 < ε'' - ε' := sub_pos.mpr hε''_lo
    positivity
  let C : ℝ := K * (M / (1 - θ))
  have hC_nn : 0 ≤ C := by
    have h3 : 0 < 1 - θ := sub_pos.mpr hθ1
    positivity
  have hgeom : ∑' n : ℕ, M * θ ^ n = M / (1 - θ) := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one hθ0 hθ1]; ring
  have hsum_geom : Summable fun n : ℕ => M * θ ^ n :=
    (summable_geometric_of_lt_one hθ0 hθ1).mul_left M
  have hquad : ∀ w : ℝ × ℝ, ‖w - z‖ < δ →
      |beval f w - beval f z -
        (beval (bxderiv f) z * (w.1 - z.1) + beval (bsderiv f) z * (w.2 - z.2))| ≤
        C * ‖w - z‖ ^ 2 := by
    intro w hw
    let h := w.1 - z.1
    let k := w.2 - z.2
    have hh_le : |h| ≤ ‖w - z‖ := by
      simpa [h, Real.norm_eq_abs] using norm_fst_le (w - z)
    have hk_le : |k| ≤ ‖w - z‖ := by
      simpa [k, Real.norm_eq_abs] using norm_snd_le (w - z)
    have hx_hk : |z.1| + |h| ≤ ε' := by
      have : δ ≤ ε' - |z.1| := min_le_left _ _
      linarith
    have hs_hk : |z.2| + |k| ≤ r' := by
      have : δ ≤ r' - |z.2| := min_le_right _ _
      linarith
    have hw1 : |w.1| ≤ ε' := by
      have : w.1 = z.1 + h := by simp [h]
      rw [this]; exact (abs_add_le z.1 h).trans hx_hk
    have hw2 : |w.2| ≤ r' := by
      have : w.2 = z.2 + k := by simp [k]
      rw [this]; exact (abs_add_le z.2 k).trans hs_hk
    have hfx := geoBound_bxderiv hε'_pos hε'_hi hf
    have hfs := geoBound_bsderiv hr'_pos hr'_hi hf
    have hsum1 := summable_beval hf (lt_of_le_of_lt hw1 hε'_hi) (hw2.trans hr'_hi.le)
    have hsum2 := summable_beval hf hx hs.le
    have hsum3 : Summable fun n => h * (seval (bxderiv f n) z.2 * z.1 ^ n) :=
      (summable_beval hfx hε'_lo hs.le).mul_left h
    have hsum4 : Summable fun n => k * (seval (bsderiv f n) z.2 * z.1 ^ n) :=
      (summable_beval hfs hx hr'_lo.le).mul_left k
    have hsum3' : Summable fun n =>
        seval (f n) z.2 * (if n = 0 then 0 else ((n : ℝ) * z.1 ^ (n - 1) * h)) := by
      rw [← summable_nat_add_iff 1]
      refine hsum3.congr fun n => ?_
      simp [bxderiv, seval_smul_const]; ring
    have hbx_shift : beval (bxderiv f) z * h =
        ∑' n, seval (f n) z.2 * (if n = 0 then 0 else ((n : ℝ) * z.1 ^ (n - 1) * h)) := by
      unfold beval
      rw [mul_comm, ← tsum_mul_left, hsum3'.tsum_eq_zero_add]
      simp only [↓reduceIte, mul_zero, zero_add, Nat.add_sub_cancel, Nat.succ_ne_zero]
      congr 1; funext n; simp [bxderiv, seval_smul_const]; ring
    have hrem_eq : beval f w - beval f z -
        (beval (bxderiv f) z * h + beval (bsderiv f) z * k) =
        ∑' n, ((seval (f n) (z.2 + k) - seval (f n) z.2 - k * seval (sderiv (f n)) z.2) * (z.1 + h) ^ n
          + (k * seval (sderiv (f n)) z.2) * ((z.1 + h) ^ n - z.1 ^ n)
          + seval (f n) z.2 * ((z.1 + h) ^ n - z.1 ^ n -
              if n = 0 then 0 else ((n : ℝ) * z.1 ^ (n - 1) * h))) := by
      have hw_eq1 : w.1 = z.1 + h := by simp [h]
      have hw_eq2 : w.2 = z.2 + k := by simp [k]
      have hsplit : beval f w - beval f z - (beval (bxderiv f) z * h + beval (bsderiv f) z * k) =
          (beval f w - beval f z) - beval (bxderiv f) z * h - beval (bsderiv f) z * k := by ring
      rw [hsplit, hbx_shift]
      unfold beval
      rw [mul_comm (∑' n, _) k, ← tsum_mul_left]
      rw [← hsum1.tsum_sub hsum2, ← (hsum1.sub hsum2).tsum_sub hsum3',
          ← ((hsum1.sub hsum2).sub hsum3').tsum_sub hsum4]
      congr 1; funext n
      simp only [bsderiv, hw_eq1, hw_eq2]; ring
    rw [hrem_eq]
    have hη0 : 0 ≤ ε' / ε'' := div_nonneg hε'_pos.le hε''_pos.le
    have hη1 : ε' / ε'' < 1 := (div_lt_one hε''_pos).mpr hε''_lo
    have hterm_bound : ∀ n,
        |(seval (f n) (z.2 + k) - seval (f n) z.2 - k * seval (sderiv (f n)) z.2) * (z.1 + h) ^ n
          + (k * seval (sderiv (f n)) z.2) * ((z.1 + h) ^ n - z.1 ^ n)
          + seval (f n) z.2 * ((z.1 + h) ^ n - z.1 ^ n -
              if n = 0 then 0 else ((n : ℝ) * z.1 ^ (n - 1) * h))| ≤
        (K * ‖w - z‖ ^ 2) * (M * θ ^ n) := by
      intro n
      have hfn_mem := (hf' n).1
      have hfn_norm := (hf' n).2
      have hwn_nn : 0 ≤ wnorm r (f n) := wnorm_nonneg hr.le _
      have h_zh : |z.1 + h| ≤ ε'' := ((abs_add_le z.1 h).trans hx_hk).trans hε''_lo.le
      have ht1 : |(seval (f n) (z.2 + k) - seval (f n) z.2 - k * seval (sderiv (f n)) z.2) *
            (z.1 + h) ^ n| ≤
          (16 / (r - r') ^ 2) * ‖w - z‖ ^ 2 * (M * θ ^ n) := by
        rw [abs_mul, abs_pow]
        have hst := seval_taylor_bound hfn_mem hr'_pos hr'_hi hs_hk
        have hk2 : |k| ^ 2 ≤ ‖w - z‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg k) hk_le 2
        calc _ ≤ ((16 / (r - r') ^ 2) * wnorm r (f n) * |k| ^ 2) * ε'' ^ n :=
              mul_le_mul hst (pow_le_pow_left₀ (abs_nonneg _) h_zh n) (pow_nonneg (abs_nonneg _) n)
                (by positivity)
          _ = (16 / (r - r') ^ 2) * |k| ^ 2 * ((wnorm r (f n) * ε ^ n) * θ ^ n) := by
              simp only [θ, div_pow]; field_simp [hε.ne']
          _ ≤ (16 / (r - r') ^ 2) * ‖w - z‖ ^ 2 * (M * θ ^ n) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left hk2 (by positivity))
                (mul_le_mul_of_nonneg_right hfn_norm (pow_nonneg hθ0 n)) (by positivity) (by positivity)
      have ht2 : |(k * seval (sderiv (f n)) z.2) * ((z.1 + h) ^ n - z.1 ^ n)| ≤
          ((1 / (r - r')) * (1 / (ε'' - ε'))) * ‖w - z‖ ^ 2 * (M * θ ^ n) := by
        cases n with
        | zero => simp; positivity
        | succ m =>
          rw [abs_mul, abs_mul]
          obtain ⟨hdm, hdb⟩ := wmem_and_wnorm_sderiv hr'_pos.le hr'_hi hfn_mem
          have hsd : |seval (sderiv (f (m + 1))) z.2| ≤ (1 / (r - r')) * wnorm r (f (m + 1)) :=
            (abs_seval_le_wnorm hdm hr'_lo.le).trans hdb
          have hpow_d := abs_pow_sub_pow_le z.1 h (m + 1)
          simp only [Nat.add_sub_cancel] at hpow_d
          have hbase : (|z.1| + |h|) ^ m ≤ ε' ^ m := pow_le_pow_left₀ (by positivity) hx_hk m
          have hnat := nat_mul_pow_le_inv_one_sub hη0 hη1 m
          have hdiv : 1 / (1 - ε' / ε'') = ε'' / (ε'' - ε') := by
            have hne : ε'' - ε' ≠ 0 := (sub_pos.mpr hε''_lo).ne'
            field_simp [hε''_pos.ne', hne]
          rw [hdiv] at hnat
          have hmul : ((m + 1 : ℕ) : ℝ) * ε' ^ m ≤ (1 / (ε'' - ε')) * ε'' ^ (m + 1) := by
            have h1' := mul_le_mul_of_nonneg_right hnat (pow_nonneg hε''_pos.le m)
            rw [mul_assoc, div_pow, div_mul_cancel₀ _ (pow_ne_zero m hε''_pos.ne')] at h1'
            calc ((m + 1 : ℕ) : ℝ) * ε' ^ m ≤ ε'' / (ε'' - ε') * ε'' ^ m := h1'
              _ = (1 / (ε'' - ε')) * ε'' ^ (m + 1) := by rw [pow_succ]; ring
          have hkh : |k| * |h| ≤ ‖w - z‖ ^ 2 := by
            rw [sq]; exact mul_le_mul hk_le hh_le (abs_nonneg h) (norm_nonneg _)
          calc |k| * |seval (sderiv (f (m + 1))) z.2| * |(z.1 + h) ^ (m + 1) - z.1 ^ (m + 1)|
              ≤ (|k| * ((1 / (r - r')) * wnorm r (f (m + 1)))) *
                  (((m + 1 : ℕ) : ℝ) * ε' ^ m * |h|) := by
                refine mul_le_mul (mul_le_mul_of_nonneg_left hsd (abs_nonneg k)) ?_
                  (abs_nonneg _) (by positivity)
                exact hpow_d.trans (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hbase (by positivity)) (abs_nonneg h))
            _ ≤ (|k| * ((1 / (r - r')) * wnorm r (f (m + 1)))) *
                  (((1 / (ε'' - ε')) * ε'' ^ (m + 1)) * |h|) := by
                refine mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right hmul (abs_nonneg h)) (by positivity)
            _ = ((1 / (r - r')) * (1 / (ε'' - ε'))) * (|k| * |h|) *
                  ((wnorm r (f (m + 1)) * ε ^ (m + 1)) * θ ^ (m + 1)) := by
                simp only [θ, div_pow]; field_simp [hε.ne']
            _ ≤ ((1 / (r - r')) * (1 / (ε'' - ε'))) * ‖w - z‖ ^ 2 * (M * θ ^ (m + 1)) := by
                refine mul_le_mul (mul_le_mul_of_nonneg_left hkh (by positivity))
                  (mul_le_mul_of_nonneg_right hfn_norm (pow_nonneg hθ0 _))
                  (by positivity) (by positivity)
      have ht3 : |seval (f n) z.2 * ((z.1 + h) ^ n - z.1 ^ n -
            if n = 0 then 0 else ((n : ℝ) * z.1 ^ (n - 1) * h))| ≤
          (16 / (ε'' - ε') ^ 2) * ‖w - z‖ ^ 2 * (M * θ ^ n) := by
        cases n with
        | zero => simp; positivity
        | succ m =>
          cases m with
          | zero => simp; positivity
          | succ m =>
            simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, abs_mul]
            have hse : |seval (f (m + 2)) z.2| ≤ wnorm r (f (m + 2)) :=
              abs_seval_le_wnorm hfn_mem hs.le
            have hrem := abs_pow_taylor_rem_le z.1 h m
            have hbase : (|z.1| + |h|) ^ m ≤ ε' ^ m := pow_le_pow_left₀ (by positivity) hx_hk m
            have hsq := sq_nat_mul_pow_le hη0 hη1 m
            have hdiv : 16 / (1 - ε' / ε'') ^ 2 = 16 * ε'' ^ 2 / (ε'' - ε') ^ 2 := by
              have hne : ε'' - ε' ≠ 0 := (sub_pos.mpr hε''_lo).ne'
              field_simp [hε''_pos.ne', hne]
            rw [hdiv] at hsq
            have hmul : ((m + 2 : ℕ) : ℝ) ^ 2 * ε' ^ m ≤ (16 / (ε'' - ε') ^ 2) * ε'' ^ (m + 2) := by
              have h1' := mul_le_mul_of_nonneg_right hsq (pow_nonneg hε''_pos.le m)
              rw [mul_assoc, div_pow, div_mul_cancel₀ _ (pow_ne_zero m hε''_pos.ne')] at h1'
              calc ((m + 2 : ℕ) : ℝ) ^ 2 * ε' ^ m ≤ 16 * ε'' ^ 2 / (ε'' - ε') ^ 2 * ε'' ^ m := h1'
                _ = (16 / (ε'' - ε') ^ 2) * ε'' ^ (m + 2) := by rw [pow_add]; ring
            have hh2 : |h| ^ 2 ≤ ‖w - z‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg h) hh_le 2
            calc |seval (f (m + 2)) z.2| *
                    |(z.1 + h) ^ (m + 2) - z.1 ^ (m + 2) - ((m + 2 : ℕ) : ℝ) * z.1 ^ (m + 1) * h|
                ≤ wnorm r (f (m + 2)) * (((m + 2 : ℕ) : ℝ) ^ 2 * ε' ^ m * |h| ^ 2) := by
                  refine mul_le_mul hse ?_ (abs_nonneg _) hwn_nn
                  exact hrem.trans (mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hbase (by positivity)) (sq_nonneg _))
              _ ≤ wnorm r (f (m + 2)) * (((16 / (ε'' - ε') ^ 2) * ε'' ^ (m + 2)) * |h| ^ 2) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmul (sq_nonneg _)) hwn_nn
              _ = (16 / (ε'' - ε') ^ 2) * |h| ^ 2 *
                    ((wnorm r (f (m + 2)) * ε ^ (m + 2)) * θ ^ (m + 2)) := by
                  simp only [θ, div_pow]; field_simp [hε.ne']
              _ ≤ (16 / (ε'' - ε') ^ 2) * ‖w - z‖ ^ 2 * (M * θ ^ (m + 2)) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hh2 (by positivity))
                    (mul_le_mul_of_nonneg_right hfn_norm (pow_nonneg hθ0 _))
                    (by positivity) (by positivity)
      have habs12 := abs_add_le
        ((seval (f n) (z.2 + k) - seval (f n) z.2 - k * seval (sderiv (f n)) z.2) * (z.1 + h) ^ n +
          (k * seval (sderiv (f n)) z.2) * ((z.1 + h) ^ n - z.1 ^ n))
        (seval (f n) z.2 * ((z.1 + h) ^ n - z.1 ^ n -
          if n = 0 then 0 else ((n : ℝ) * z.1 ^ (n - 1) * h)))
      have habs1 := abs_add_le
        ((seval (f n) (z.2 + k) - seval (f n) z.2 - k * seval (sderiv (f n)) z.2) * (z.1 + h) ^ n)
        ((k * seval (sderiv (f n)) z.2) * ((z.1 + h) ^ n - z.1 ^ n))
      calc _ ≤ (16 / (r - r') ^ 2) * ‖w - z‖ ^ 2 * (M * θ ^ n) +
            ((1 / (r - r')) * (1 / (ε'' - ε'))) * ‖w - z‖ ^ 2 * (M * θ ^ n) +
            (16 / (ε'' - ε') ^ 2) * ‖w - z‖ ^ 2 * (M * θ ^ n) := by linarith
        _ = (K * ‖w - z‖ ^ 2) * (M * θ ^ n) := by simp only [K]; ring
    have hsum_rem : Summable fun n =>
        |(seval (f n) (z.2 + k) - seval (f n) z.2 - k * seval (sderiv (f n)) z.2) * (z.1 + h) ^ n
          + (k * seval (sderiv (f n)) z.2) * ((z.1 + h) ^ n - z.1 ^ n)
          + seval (f n) z.2 * ((z.1 + h) ^ n - z.1 ^ n -
              if n = 0 then 0 else ((n : ℝ) * z.1 ^ (n - 1) * h))| :=
      (hsum_geom.mul_left (K * ‖w - z‖ ^ 2)).of_nonneg_of_le (fun _ => abs_nonneg _) hterm_bound
    calc |∑' n, _| ≤ ∑' n, |_| := abs_tsum_le_tsum_abs hsum_rem
      _ ≤ ∑' n, (K * ‖w - z‖ ^ 2) * (M * θ ^ n) :=
          hsum_rem.tsum_le_tsum hterm_bound (hsum_geom.mul_left _)
      _ = (K * ‖w - z‖ ^ 2) * ∑' n, M * θ ^ n := tsum_mul_left
      _ = C * ‖w - z‖ ^ 2 := by rw [hgeom]; simp only [C]; ring
  apply HasFDerivAt.of_isLittleO
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  let δ' := min δ (c / (C + 1))
  have hδ' : 0 < δ' := lt_min hδ (div_pos hc (by linarith))
  refine Metric.eventually_nhds_iff.mpr ⟨δ', hδ', fun w hw => ?_⟩
  rw [dist_eq_norm] at hw
  have hlt : ‖w - z‖ < δ := lt_of_lt_of_le hw (min_le_left _ _)
  have hlt2 : ‖w - z‖ ≤ c / (C + 1) := le_of_lt (lt_of_lt_of_le hw (min_le_right _ _))
  have hq := hquad w hlt
  change |beval f w - beval f z -
      (beval (bxderiv f) z * (w.1 - z.1) + beval (bsderiv f) z * (w.2 - z.2))| ≤ c * ‖w - z‖
  calc |beval f w - beval f z -
          (beval (bxderiv f) z * (w.1 - z.1) + beval (bsderiv f) z * (w.2 - z.2))|
      ≤ C * ‖w - z‖ ^ 2 := hq
    _ = (C * ‖w - z‖) * ‖w - z‖ := by ring
    _ ≤ c * ‖w - z‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        have hC_lt : C * (c / (C + 1)) ≤ c := by
          rw [mul_div_assoc', div_le_iff₀ (by linarith : (0 : ℝ) < C + 1)]
          nlinarith
        calc C * ‖w - z‖ ≤ C * (c / (C + 1)) := mul_le_mul_of_nonneg_left hlt2 hC_nn
          _ ≤ c := hC_lt

lemma contDiffAt_beval_nat :
    ∀ (m : ℕ) (f : BiSeries) (r ε : ℝ), GeoBound f r ε →
      ∀ z : ℝ × ℝ, |z.1| < ε → |z.2| < r → ContDiffAt ℝ (m : WithTop ℕ∞) (beval f) z
  | 0, f, r, ε, hf, z, hx, hs => by
    rw [Nat.cast_zero, contDiffAt_zero]
    refine ⟨{w : ℝ × ℝ | |w.1| < ε ∧ |w.2| < r}, ?_, fun w hw =>
      (hasFDerivAt_beval hf hw.1 hw.2).continuousAt.continuousWithinAt⟩
    have hopen : IsOpen {w : ℝ × ℝ | |w.1| < ε ∧ |w.2| < r} :=
      (isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).inter
        (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const)
    exact hopen.mem_nhds ⟨hx, hs⟩
  | m + 1, f, r, ε, hf, z, hx, hs => by
    rw [Nat.cast_add, Nat.cast_one, contDiffAt_succ_iff_hasFDerivAt]
    let f' : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ) := fun w =>
      (beval (bxderiv f) w) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (beval (bsderiv f) w) • ContinuousLinearMap.snd ℝ ℝ ℝ
    refine ⟨f', ⟨{w : ℝ × ℝ | |w.1| < ε ∧ |w.2| < r}, ?_, fun w hw =>
      hasFDerivAt_beval hf hw.1 hw.2⟩, ?_⟩
    · have hopen : IsOpen {w : ℝ × ℝ | |w.1| < ε ∧ |w.2| < r} :=
        (isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).inter
          (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const)
      exact hopen.mem_nhds ⟨hx, hs⟩
    · let ε' := (|z.1| + ε) / 2
      let r' := (|z.2| + r) / 2
      have hε'_lo : |z.1| < ε' := by simp only [ε']; linarith
      have hε'_hi : ε' < ε := by simp only [ε']; linarith
      have hε'_pos : 0 < ε' := lt_of_le_of_lt (abs_nonneg _) hε'_lo
      have hr'_lo : |z.2| < r' := by simp only [r']; linarith
      have hr'_hi : r' < r := by simp only [r']; linarith
      have hr'_pos : 0 < r' := lt_of_le_of_lt (abs_nonneg _) hr'_lo
      have hfx := contDiffAt_beval_nat m (bxderiv f) r ε' (geoBound_bxderiv hε'_pos hε'_hi hf) z hε'_lo hs
      have hfs := contDiffAt_beval_nat m (bsderiv f) r' ε (geoBound_bsderiv hr'_pos hr'_hi hf) z hx hr'_lo
      exact (hfx.smul contDiffAt_const).add (hfs.smul contDiffAt_const)

lemma contDiffAt_beval {f : BiSeries} {r ε : ℝ} (hf : GeoBound f r ε)
    {z : ℝ × ℝ} (hx : |z.1| < ε) (hs : |z.2| < r) :
    ContDiffAt ℝ (⊤ : ℕ∞) (beval f) z :=
  contDiffAt_infty.mpr fun m => contDiffAt_beval_nat m f r ε hf z hx hs

end Wave3.Width.CK