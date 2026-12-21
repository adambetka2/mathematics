module
public import minimum_width.vandermonde_init
@[expose] public section
noncomputable section

/-! 11-variable Cauchy-Kowalevski formal power series, Banach-scale convergence,
and 6-constraint algebraic preservation for the compactified 5-component cubic PDE. -/

namespace Wave3.Width.CK

open Finset BigOperators Matrix

/-! ### Part A: `btail`, `SmallPert`, and matrix-inverse tail bounds -/

def btail (f : BiSeries) : BiSeries := fun n => if n = 0 then 0 else f n

lemma btail_zero_apply (f : BiSeries) : btail f 0 = 0 := by simp [btail]

lemma btail_succ_apply (f : BiSeries) (n : ℕ) : btail f (n + 1) = f (n + 1) := by simp [btail]

lemma bconstS_add_btail (f : BiSeries) : bconstS (f 0) + btail f = f := by
  funext n; cases n <;> simp [bconstS, btail]

lemma btail_zero : btail (0 : BiSeries) = 0 := by
  funext n; cases n <;> simp [btail]

lemma btail_bconstS (s : Series) : btail (bconstS s) = 0 := by
  funext n; cases n <;> simp [btail, bconstS]

lemma btail_bconst (c : ℝ) : btail (bconst c) = 0 := btail_bconstS _

lemma btail_bsvar : btail bsvar = 0 := btail_bconstS _

lemma btail_add (f g : BiSeries) : btail (f + g) = btail f + btail g := by
  funext n; cases n <;> simp [btail]

lemma btail_neg (f : BiSeries) : btail (-f) = -btail f := by
  funext n; cases n <;> simp [btail]

lemma btail_sub (f g : BiSeries) : btail (f - g) = btail f - btail g := by
  funext n; cases n <;> simp [btail]

lemma btail_smul_const (c : ℝ) (f : BiSeries) : btail (c • f) = c • btail f := by
  funext n; cases n <;> simp [btail]

lemma btail_sum {ι : Type*} (s : Finset ι) (f : ι → BiSeries) :
    btail (∑ i ∈ s, f i) = ∑ i ∈ s, btail (f i) := by
  funext n; cases n <;> simp [btail]

lemma btail_sshift (f : BiSeries) : btail (bsshift f) = bsshift (btail f) := by
  funext n; cases n
  · funext k; simp [btail, bsshift, sshift]
  · simp [btail, bsshift]

lemma btail_sev0 (f : BiSeries) : btail (bsev0 f) = bsev0 (btail f) := by
  funext n; cases n
  · funext k; simp [btail, bsev0, sconst]
  · simp [btail, bsev0]

lemma btail_bsderiv (f : BiSeries) : btail (bsderiv f) = bsderiv (btail f) := by
  funext n; cases n
  · funext k; simp [btail, bsderiv, sderiv]
  · simp [btail, bsderiv]

lemma btail_bmul (f g : BiSeries) :
    btail (f ⊛ g) = bconstS (f 0) ⊛ btail g + btail f ⊛ g := by
  funext n
  cases n with
  | zero =>
    simp [btail, bconstS_bmul, bmul_apply, CK.smul_zero, CK.zero_smul]
  | succ n =>
    simp only [btail, Nat.succ_ne_zero, ↓reduceIte]
    have hsplit : f ⊛ g = bconstS (f 0) ⊛ bconstS (g 0) +
        (bconstS (f 0) ⊛ btail g + btail f ⊛ g) := by
      conv_lhs => rw [← bconstS_add_btail f]
      rw [add_bmul]
      conv_lhs => arg 1; rw [← bconstS_add_btail g]
      rw [bmul_add, add_assoc]
    have h0 : (bconstS (f 0) ⊛ bconstS (g 0)) (n + 1) = 0 := by
      rw [bconstS_bmul]; simp [bconstS, CK.smul_zero]
    rw [congr_fun hsplit (n + 1), Pi.add_apply, h0, zero_add]

lemma bound2_constS_of_bound2 {C B : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B) {N : ℕ} {f : BiSeries}
    (hf : Bound2 C B N f) : Bound2 C B N (bconstS (f 0)) := by
  intro n _ r hr1 hr2
  have hpos : 0 < R0 - r := sub_pos.mpr hr2
  cases n with
  | zero =>
    simpa [bconstS] using hf 0 (Nat.zero_le N) r hr1 hr2
  | succ n =>
    simp only [bconstS, Nat.succ_ne_zero, ↓reduceIte]
    exact ⟨wmem_zero r, by rw [wnorm_zero]; positivity⟩

def SmallPert (M C η B : ℝ) (N : ℕ) (f : BiSeries) : Prop :=
  Bound2 M B N f ∧ Bound2 (C * η) B N (btail f)

lemma smallPert_mono {M₁ M₂ C₁ C₂ η B : ℝ} {N : ℕ} {f : BiSeries}
    (hM : M₁ ≤ M₂) (hC : C₁ ≤ C₂) (hη : 0 ≤ η) (hB : 0 ≤ B)
    (hf : SmallPert M₁ C₁ η B N f) : SmallPert M₂ C₂ η B N f :=
  ⟨bound2_mono hM hB hf.1, bound2_mono (mul_le_mul_of_nonneg_right hC hη) hB hf.2⟩

lemma smallPert_constS {M η B : ℝ} (hM : 0 ≤ M) (hB : 0 ≤ B) (N : ℕ)
    {s : Series} (hs : WMem R0 s) (hnorm : wnorm R0 s ≤ M) :
    SmallPert M 0 η B N (bconstS s) :=
  ⟨bound2_constS hM hB N hs hnorm, by rw [btail_bconstS, zero_mul]; exact bound2_zero le_rfl hB N⟩

lemma smallPert_const {η B : ℝ} (hB : 0 ≤ B) (N : ℕ) (c : ℝ) :
    SmallPert |c| 0 η B N (bconst c) :=
  smallPert_constS (abs_nonneg c) hB N (wmem_sconst R0 c) (by rw [wnorm_sconst])

lemma smallPert_add {M₁ M₂ C₁ C₂ η B : ℝ} {N : ℕ} {f g : BiSeries}
    (hf : SmallPert M₁ C₁ η B N f) (hg : SmallPert M₂ C₂ η B N g) :
    SmallPert (M₁ + M₂) (C₁ + C₂) η B N (f + g) := by
  refine ⟨bound2_add hf.1 hg.1, ?_⟩
  rw [btail_add, add_mul]
  exact bound2_add hf.2 hg.2

lemma smallPert_neg {M C η B : ℝ} {N : ℕ} {f : BiSeries}
    (hf : SmallPert M C η B N f) : SmallPert M C η B N (-f) :=
  ⟨bound2_neg hf.1, by rw [btail_neg]; exact bound2_neg hf.2⟩

lemma smallPert_sub {M₁ M₂ C₁ C₂ η B : ℝ} {N : ℕ} {f g : BiSeries}
    (hf : SmallPert M₁ C₁ η B N f) (hg : SmallPert M₂ C₂ η B N g) :
    SmallPert (M₁ + M₂) (C₁ + C₂) η B N (f - g) := by
  rw [sub_eq_add_neg]; exact smallPert_add hf (smallPert_neg hg)

lemma smallPert_smul {M C η B : ℝ} {N : ℕ} (c : ℝ) {f : BiSeries}
    (hf : SmallPert M C η B N f) : SmallPert (|c| * M) (|c| * C) η B N (c • f) := by
  refine ⟨bound2_smul c hf.1, ?_⟩
  rw [btail_smul_const, mul_assoc]
  exact bound2_smul c hf.2

lemma smallPert_sum {ι : Type*} {η B : ℝ} (hB : 0 ≤ B) {N : ℕ}
    (s : Finset ι) (M C : ι → ℝ) (f : ι → BiSeries)
    (hf : ∀ i ∈ s, SmallPert (M i) (C i) η B N (f i)) :
    SmallPert (∑ i ∈ s, M i) (∑ i ∈ s, C i) η B N (∑ i ∈ s, f i) := by
  refine ⟨bound2_sum hB s M f (fun i hi => (hf i hi).1), ?_⟩
  rw [btail_sum, Finset.sum_mul]
  exact bound2_sum hB s (fun i => C i * η) (fun i => btail (f i)) (fun i hi => (hf i hi).2)

lemma smallPert_sshift {M C η B : ℝ} {N : ℕ} {f : BiSeries}
    (hf : SmallPert M C η B N f) : SmallPert M C η B N (bsshift f) :=
  ⟨bound2_sshift hf.1, by rw [btail_sshift]; exact bound2_sshift hf.2⟩

lemma smallPert_sev0 {M C η B : ℝ} {N : ℕ} {f : BiSeries}
    (hf : SmallPert M C η B N f) : SmallPert M C η B N (bsev0 f) :=
  ⟨bound2_sev0 hf.1, by rw [btail_sev0]; exact bound2_sev0 hf.2⟩

lemma smallPert_mul {M₁ M₂ C₁ C₂ η B : ℝ}
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hη : 0 ≤ η) (hB : 0 ≤ B) {N : ℕ} {f g : BiSeries}
    (hf : SmallPert M₁ C₁ η B N f) (hg : SmallPert M₂ C₂ η B N g) :
    SmallPert (16 * M₁ * M₂) (16 * (M₁ * C₂ + C₁ * M₂)) η B N (f ⊛ g) := by
  refine ⟨bound2_mul hM₁ hM₂ hB hf.1 hg.1, ?_⟩
  rw [btail_bmul]
  have hf0 : Bound2 M₁ B N (bconstS (f 0)) := bound2_constS_of_bound2 hM₁ hB hf.1
  have h1 := bound2_mul hM₁ (mul_nonneg hC₂ hη) hB hf0 hg.2
  have h2 := bound2_mul (mul_nonneg hC₁ hη) hM₂ hB hf.2 hg.1
  have hsum := bound2_add h1 h2
  have heq : 16 * M₁ * (C₂ * η) + 16 * (C₁ * η) * M₂ = 16 * (M₁ * C₂ + C₁ * M₂) * η := by ring
  rwa [heq] at hsum

lemma smallPert_bT {M₁ M₂ M₃ C₁ C₂ C₃ η B : ℝ}
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hM₃ : 0 ≤ M₃)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃)
    (hη : 0 ≤ η) (hB : 0 ≤ B) {N : ℕ} {u v w : Fin 5 → BiSeries}
    (hu : ∀ i, SmallPert M₁ C₁ η B N (u i))
    (hv : ∀ i, SmallPert M₂ C₂ η B N (v i))
    (hw : ∀ i, SmallPert M₃ C₃ η B N (w i)) :
    SmallPert (5 * (16 * (16 * M₁ * M₂) * M₃))
      (5 * (16 * ((16 * M₁ * M₂) * C₃ + (16 * (M₁ * C₂ + C₁ * M₂)) * M₃))) η B N (bT u v w) := by
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin 5)),
      SmallPert (16 * (16 * M₁ * M₂) * M₃)
        (16 * ((16 * M₁ * M₂) * C₃ + (16 * (M₁ * C₂ + C₁ * M₂)) * M₃))
        η B N ((u i ⊛ v i) ⊛ w i) := fun i _ =>
    smallPert_mul (by positivity) hM₃ (by positivity) hC₃ hη hB
      (smallPert_mul hM₁ hM₂ hC₁ hC₂ hη hB (hu i) (hv i)) (hw i)
  have hs := smallPert_sum hB Finset.univ _ _ _ hterm
  simpa [bT, Finset.sum_const, Finset.card_univ, Fintype.card_fin] using hs

lemma btail_bmatInvBi {d : ℕ} (M0inv : Matrix (Fin d) (Fin d) Series)
    (M : Matrix (Fin d) (Fin d) BiSeries) (i j : Fin d) :
    btail (bmatInvBi M0inv M i j) =
      -(∑ a : Fin d, bconstS (M0inv i a) ⊛
        ∑ b : Fin d, btail (M a b) ⊛ bmatInvBi M0inv M b j) := by
  funext n
  cases n with
  | zero =>
    simp [btail, bconstS_bmul, bmul_apply, CK.zero_smul, CK.smul_zero]
  | succ n =>
    simp only [btail, Nat.succ_ne_zero, ↓reduceIte, bmatInvBi, Matrix.of_apply, bmatInv,
      Pi.neg_apply, Finset.sum_apply, bconstS_bmul]
    congr 1
    apply Finset.sum_congr rfl; intro a _
    congr 1
    have hinner : ∑ b : Fin d,
        (btail (M a b) ⊛ (fun m => bmatInv M0inv M m b j)) (n + 1) =
        ∑ p ∈ range (n + 1), ∑ b : Fin d, M a b (p + 1) ⋆ bmatInv M0inv M (n - p) b j := by
      have hterm : ∀ b : Fin d,
          (btail (M a b) ⊛ (fun m => bmatInv M0inv M m b j)) (n + 1) =
          ∑ p ∈ range (n + 1), M a b (p + 1) ⋆ bmatInv M0inv M (n - p) b j := fun b => by
        rw [bmul_apply, Finset.sum_range_succ']
        simp only [btail, ↓reduceIte, Nat.succ_ne_zero, Nat.sub_zero, CK.zero_smul, add_zero]
        apply Finset.sum_congr rfl; intro p _
        have hsub : n + 1 - (p + 1) = n - p := by omega
        rw [hsub]
      simp_rw [hterm]
      rw [Finset.sum_comm]
    simpa [bmatInvBi] using hinner.symm

lemma smallPert_bmatInvBi {d : ℕ} {L0 C η B : ℝ}
    (hL0 : 0 ≤ L0) (hC : 0 ≤ C) (hη : 0 ≤ η) (hB : 0 ≤ B) {N : ℕ}
    {M0inv : Matrix (Fin d) (Fin d) Series} {M : Matrix (Fin d) (Fin d) BiSeries}
    (hM0_mem : ∀ i j, WMem R0 (M0inv i j))
    (hM0_norm : ∀ i, ∑ j, wnorm R0 (M0inv i j) ≤ L0)
    (hM_tail : ∀ i j, Bound2 (C * η) B N (btail (M i j)))
    (hsmall : 16 * (d : ℝ) * L0 * (C * η) ≤ 1 / 2) :
    ∀ i j, SmallPert (2 * L0) (512 * (d : ℝ) ^ 2 * L0 ^ 2 * C) η B N (bmatInvBi M0inv M i j) := by
  have hinv : ∀ i j, Bound2 (2 * L0) B N (bmatInvBi M0inv M i j) :=
    bound2_bmatInv hL0 (mul_nonneg hC hη) hB hM0_mem hM0_norm hM_tail hsmall
  have hR0_nn : 0 ≤ R0 := by unfold R0; norm_num
  intro i j
  refine ⟨hinv i j, ?_⟩
  rw [btail_bmatInvBi]
  apply bound2_neg
  have houter : ∀ a ∈ (Finset.univ : Finset (Fin d)),
      Bound2 (16 * L0 * ((d : ℝ) * (16 * (C * η) * (2 * L0)))) B N
        (bconstS (M0inv i a) ⊛ ∑ b : Fin d, btail (M a b) ⊛ bmatInvBi M0inv M b j) := by
    intro a _
    have hM0_entry : Bound2 L0 B N (bconstS (M0inv i a)) :=
      bound2_constS hL0 hB N (hM0_mem i a)
        ((Finset.single_le_sum (f := fun b => wnorm R0 (M0inv i b))
          (fun b _ => wnorm_nonneg hR0_nn _) (Finset.mem_univ a)).trans (hM0_norm i))
    have hinner : Bound2 ((d : ℝ) * (16 * (C * η) * (2 * L0))) B N
        (∑ b : Fin d, btail (M a b) ⊛ bmatInvBi M0inv M b j) := by
      have hs := bound2_sum hB Finset.univ
        (fun _ => 16 * (C * η) * (2 * L0))
        (fun b => btail (M a b) ⊛ bmatInvBi M0inv M b j)
        (fun b _ => bound2_mul (mul_nonneg hC hη) (by positivity) hB (hM_tail a b) (hinv b j))
      simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin] using hs
    exact bound2_mul hL0 (by positivity) hB hM0_entry hinner
  have hsum := bound2_sum hB Finset.univ _ _ houter
  have hconst : ∑ _a : Fin d, 16 * L0 * ((d : ℝ) * (16 * (C * η) * (2 * L0))) =
      512 * (d : ℝ) ^ 2 * L0 ^ 2 * C * η := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  rwa [hconst] at hsum

/-! ### Part B: Polymorphic CK operators and causality -/

def mkM3 (At Bh : Fin 5 → BiSeries) : Matrix (Fin 3) (Fin 5) BiSeries :=
  Matrix.of fun r c =>
    match r with
    | 0 => bsev0 (Bh c ⊛ Bh c)
    | 1 => bsev0 (Bh c ⊛ bsderiv (Bh c))
    | 2 => (2 : ℝ) • bsev0 (At c ⊛ Bh c)

def mkr3 (At : Fin 5 → BiSeries) : Fin 5 → BiSeries :=
  fun c => (3 : ℝ) • bsev0 (At c ⊛ At c)

def mkG (At Bh : Fin 5 → BiSeries) : Matrix (Fin 3) (Fin 3) BiSeries :=
  Matrix.of fun a b => ∑ c : Fin 5, mkM3 At Bh a c ⊛ mkM3 At Bh b c

def mkWBase (At Bh : Fin 5 → BiSeries) (Ginv : Matrix (Fin 3) (Fin 3) BiSeries) :
    Fin 4 → BiSeries
  | 0 => -(∑ b : Fin 3, Ginv 0 b ⊛ ∑ c : Fin 5, mkM3 At Bh b c ⊛ mkr3 At c)
  | 1 => -(∑ b : Fin 3, Ginv 1 b ⊛ ∑ c : Fin 5, mkM3 At Bh b c ⊛ mkr3 At c)
  | 2 => -(∑ b : Fin 3, Ginv 2 b ⊛ ∑ c : Fin 5, mkM3 At Bh b c ⊛ mkr3 At c)
  | 3 => bconst 1

def mkR0_0 (At Bh : Fin 5 → BiSeries) : BiSeries :=
  (-2 : ℝ) • bsev0 (bT At Bh (fun i => bsderiv (At i)))

def mkR1_0 (At Bh : Fin 5 → BiSeries) (q : BiSeries) : BiSeries :=
  bsev0 (bT (fun i => bsderiv (At i)) (fun i => bsderiv (At i)) Bh) +
    (1 / 2 : ℝ) • bsev0 (bsderiv q)

def mkMu (At Bh : Fin 5 → BiSeries) (q : BiSeries)
    (Ginv : Matrix (Fin 3) (Fin 3) BiSeries) : BiSeries :=
  let wB := mkWBase At Bh Ginv
  wB 0 ⊛ mkR0_0 At Bh + wB 1 ⊛ mkR1_0 At Bh q - (1 / 3 : ℝ) • wB 2

def mkW (At Bh : Fin 5 → BiSeries) (q : BiSeries)
    (Ginv : Matrix (Fin 3) (Fin 3) BiSeries) : Fin 4 → BiSeries
  | 0 => mkWBase At Bh Ginv 0 - (2 : ℝ) • (mkMu At Bh q Ginv ⊛ mkWBase At Bh Ginv 2) +
      (3 : ℝ) • (mkMu At Bh q Ginv ⊛ mkMu At Bh q Ginv)
  | 1 => mkWBase At Bh Ginv 1
  | 2 => mkWBase At Bh Ginv 2 - (3 : ℝ) • mkMu At Bh q Ginv
  | 3 => bconst 1

def mkAh (At Bh : Fin 5 → BiSeries) (q : BiSeries)
    (Ginv : Matrix (Fin 3) (Fin 3) BiSeries) (i : Fin 5) : BiSeries :=
  At i + mkMu At Bh q Ginv ⊛ Bh i

def mkBhx (At Bh : Fin 5 → BiSeries) (q : BiSeries)
    (Ginv : Matrix (Fin 3) (Fin 3) BiSeries) (i : Fin 5) : BiSeries :=
  bLs (mkAh At Bh q Ginv i)

def mkM4 (Ah Bh : Fin 5 → BiSeries) : Fin 4 → Fin 5 → BiSeries
  | 0, c => Bh c ⊛ Bh c
  | 1, c => Bh c ⊛ bsderiv (Bh c)
  | 2, c => (2 : ℝ) • (Ah c ⊛ Bh c)
  | 3, c => (3 : ℝ) • (Ah c ⊛ Ah c)

def mkR (Ah Bh Bhx : Fin 5 → BiSeries) (q : BiSeries) : Fin 4 → BiSeries
  | 0 => (-2 : ℝ) • bT Ah Bh Bhx
  | 1 =>
      -(bT Ah Bhx (fun i => bsderiv (Bh i))) +
      (bconst 1 - bsvar ⊛ bsvar) ⊛
        (bT (fun i => bsderiv (Ah i)) (fun i => bsderiv (Ah i)) Bh +
         bT Ah (fun i => bsderiv (Ah i)) (fun i => bsderiv (Bh i)) +
         (1 / 2 : ℝ) • bsderiv q) +
      (5 / 3 : ℝ) • (bsvar ⊛ bT Ah Bh (fun i => bsderiv (Ah i)))
  | 2 => -(bT Ah Ah Bhx)
  | 3 => 0

def mkRtilde (Ah Bh Bhx : Fin 5 → BiSeries) (q μ : BiSeries) : Fin 4 → BiSeries :=
  fun r => mkR Ah Bh Bhx q r - μ ⊛ ∑ c : Fin 5, mkM4 Ah Bh r c ⊛ Bhx c

def mkK (At Bh : Fin 5 → BiSeries) (q : BiSeries)
    (Ginv : Matrix (Fin 3) (Fin 3) BiSeries) : Matrix (Fin 5) (Fin 5) BiSeries :=
  let w := mkW At Bh q Ginv
  let Ah := mkAh At Bh q Ginv
  let M4 := mkM4 Ah Bh
  Matrix.of fun r c =>
    match r with
    | 0 => M4 0 c
    | 1 => M4 1 c
    | 2 => M4 2 c
    | 3 => bsshift (∑ m : Fin 4, w m ⊛ M4 m c)
    | 4 => bconst (if c = 2 then (1 : ℝ) else 0)

def mkRdiv (At Bh : Fin 5 → BiSeries) (q : BiSeries)
    (Ginv : Matrix (Fin 3) (Fin 3) BiSeries) : Fin 5 → BiSeries :=
  let w := mkW At Bh q Ginv
  let μ := mkMu At Bh q Ginv
  let Ah := mkAh At Bh q Ginv
  let Bhx := mkBhx At Bh q Ginv
  let Rt := mkRtilde Ah Bh Bhx q μ
  fun r =>
    match r with
    | 0 => Rt 0
    | 1 => Rt 1
    | 2 => Rt 2
    | 3 => bsshift (∑ m : Fin 4, w m ⊛ Rt m)
    | 4 => 0

def mkAtx (At Bh : Fin 5 → BiSeries) (q : BiSeries)
    (Ginv : Matrix (Fin 3) (Fin 3) BiSeries)
    (Kinv : Matrix (Fin 5) (Fin 5) BiSeries) (i : Fin 5) : BiSeries :=
  ∑ c : Fin 5, Kinv i c ⊛ mkRdiv At Bh q Ginv c

def mkqx (At Bh : Fin 5 → BiSeries) (q : BiSeries)
    (Ginv : Matrix (Fin 3) (Fin 3) BiSeries)
    (Kinv : Matrix (Fin 5) (Fin 5) BiSeries) : BiSeries :=
  let μ := mkMu At Bh q Ginv
  let Ah := mkAh At Bh q Ginv
  let Bhx := mkBhx At Bh q Ginv
  let Atx := mkAtx At Bh q Ginv Kinv
  (2 : ℝ) • bT Ah (fun i => Atx i + μ ⊛ Bhx i) (fun i => bsderiv (Bh i)) -
    (2 : ℝ) • bT Ah (fun i => bsderiv (Ah i)) Bhx

/-! #### Causality lemmas (`mod x^(N+1)`) -/

lemma bT_eq_of_eq_le {u₁ u₂ v₁ v₂ w₁ w₂ : Fin 5 → BiSeries} {N : ℕ}
    (hu : ∀ i, ∀ n ≤ N, u₁ i n = u₂ i n)
    (hv : ∀ i, ∀ n ≤ N, v₁ i n = v₂ i n)
    (hw : ∀ i, ∀ n ≤ N, w₁ i n = w₂ i n) :
    ∀ n ≤ N, bT u₁ v₁ w₁ n = bT u₂ v₂ w₂ n := by
  intro n hn
  simp only [bT, Finset.sum_apply]
  apply Finset.sum_congr rfl; intro i _
  exact bmul_eq_of_eq_le (bmul_eq_of_eq_le (hu i) (hv i)) (hw i) n hn

lemma mkM3_eq_of_eq_le {At₁ At₂ Bh₁ Bh₂ : Fin 5 → BiSeries} {N : ℕ}
    (hAt : ∀ i, ∀ n ≤ N, At₁ i n = At₂ i n)
    (hBh : ∀ i, ∀ n ≤ N, Bh₁ i n = Bh₂ i n) :
    ∀ r c, ∀ n ≤ N, mkM3 At₁ Bh₁ r c n = mkM3 At₂ Bh₂ r c n := by
  have hBhs : ∀ i, ∀ n ≤ N, bsderiv (Bh₁ i) n = bsderiv (Bh₂ i) n := fun i n hn =>
    congr_arg sderiv (hBh i n hn)
  intro r c n hn
  fin_cases r
  · simp only [mkM3, Matrix.of_apply, bsev0]
    rw [bmul_eq_of_eq_le (hBh c) (hBh c) n hn]
  · simp only [mkM3, Matrix.of_apply, bsev0]
    rw [bmul_eq_of_eq_le (hBh c) (hBhs c) n hn]
  · simp only [mkM3, Matrix.of_apply, Pi.smul_apply, bsev0]
    rw [bmul_eq_of_eq_le (hAt c) (hBh c) n hn]

lemma mkr3_eq_of_eq_le {At₁ At₂ : Fin 5 → BiSeries} {N : ℕ}
    (hAt : ∀ i, ∀ n ≤ N, At₁ i n = At₂ i n) :
    ∀ c, ∀ n ≤ N, mkr3 At₁ c n = mkr3 At₂ c n := by
  intro c n hn
  simp only [mkr3, Pi.smul_apply, bsev0]
  rw [bmul_eq_of_eq_le (hAt c) (hAt c) n hn]

lemma mkG_eq_of_eq_le {At₁ At₂ Bh₁ Bh₂ : Fin 5 → BiSeries} {N : ℕ}
    (hAt : ∀ i, ∀ n ≤ N, At₁ i n = At₂ i n)
    (hBh : ∀ i, ∀ n ≤ N, Bh₁ i n = Bh₂ i n) :
    ∀ a b, ∀ n ≤ N, mkG At₁ Bh₁ a b n = mkG At₂ Bh₂ a b n := by
  intro a b n hn
  simp only [mkG, Matrix.of_apply, Finset.sum_apply]
  apply Finset.sum_congr rfl; intro c _
  exact bmul_eq_of_eq_le (mkM3_eq_of_eq_le hAt hBh a c) (mkM3_eq_of_eq_le hAt hBh b c) n hn

lemma mkWBase_eq_of_eq_le {At₁ At₂ Bh₁ Bh₂ : Fin 5 → BiSeries}
    {Ginv₁ Ginv₂ : Matrix (Fin 3) (Fin 3) BiSeries} {N : ℕ}
    (hAt : ∀ i, ∀ n ≤ N, At₁ i n = At₂ i n)
    (hBh : ∀ i, ∀ n ≤ N, Bh₁ i n = Bh₂ i n)
    (hGinv : ∀ a b, ∀ n ≤ N, Ginv₁ a b n = Ginv₂ a b n) :
    ∀ m, ∀ n ≤ N, mkWBase At₁ Bh₁ Ginv₁ m n = mkWBase At₂ Bh₂ Ginv₂ m n := by
  have hw012 : ∀ a, ∀ n ≤ N,
      (-(∑ b : Fin 3, Ginv₁ a b ⊛ ∑ c : Fin 5, mkM3 At₁ Bh₁ b c ⊛ mkr3 At₁ c)) n =
      (-(∑ b : Fin 3, Ginv₂ a b ⊛ ∑ c : Fin 5, mkM3 At₂ Bh₂ b c ⊛ mkr3 At₂ c)) n := by
    intro a n hn
    simp only [Pi.neg_apply, Finset.sum_apply]
    congr 1; apply Finset.sum_congr rfl; intro b _
    refine bmul_eq_of_eq_le (hGinv a b) (fun m hm => ?_) n hn
    simp only [Finset.sum_apply]
    apply Finset.sum_congr rfl; intro c _
    exact bmul_eq_of_eq_le (mkM3_eq_of_eq_le hAt hBh b c) (mkr3_eq_of_eq_le hAt c) m hm
  intro m n hn
  fin_cases m
  · exact hw012 0 n hn
  · exact hw012 1 n hn
  · exact hw012 2 n hn
  · rfl

lemma mkMu_eq_of_eq_le {At₁ At₂ Bh₁ Bh₂ : Fin 5 → BiSeries} {q₁ q₂ : BiSeries}
    {Ginv₁ Ginv₂ : Matrix (Fin 3) (Fin 3) BiSeries} {N : ℕ}
    (hAt : ∀ i, ∀ n ≤ N, At₁ i n = At₂ i n)
    (hBh : ∀ i, ∀ n ≤ N, Bh₁ i n = Bh₂ i n)
    (hq : ∀ n ≤ N, q₁ n = q₂ n)
    (hGinv : ∀ a b, ∀ n ≤ N, Ginv₁ a b n = Ginv₂ a b n) :
    ∀ n ≤ N, mkMu At₁ Bh₁ q₁ Ginv₁ n = mkMu At₂ Bh₂ q₂ Ginv₂ n := by
  have hw := mkWBase_eq_of_eq_le hAt hBh hGinv
  have hAts : ∀ i, ∀ n ≤ N, bsderiv (At₁ i) n = bsderiv (At₂ i) n := fun i n hn =>
    congr_arg sderiv (hAt i n hn)
  have hR0 : ∀ n ≤ N, mkR0_0 At₁ Bh₁ n = mkR0_0 At₂ Bh₂ n := fun n hn => by
    simp only [mkR0_0, Pi.smul_apply, bsev0]
    rw [bT_eq_of_eq_le hAt hBh hAts n hn]
  have hR1 : ∀ n ≤ N, mkR1_0 At₁ Bh₁ q₁ n = mkR1_0 At₂ Bh₂ q₂ n := fun n hn => by
    simp only [mkR1_0, Pi.add_apply, Pi.smul_apply, bsev0]
    rw [bT_eq_of_eq_le hAts hAts hBh n hn, show bsderiv q₁ n = bsderiv q₂ n from congr_arg sderiv (hq n hn)]
  intro n hn
  simp only [mkMu, Pi.sub_apply, Pi.add_apply, Pi.smul_apply]
  rw [bmul_eq_of_eq_le (hw 0) hR0 n hn, bmul_eq_of_eq_le (hw 1) hR1 n hn, hw 2 n hn]

lemma mkW_eq_of_eq_le {At₁ At₂ Bh₁ Bh₂ : Fin 5 → BiSeries} {q₁ q₂ : BiSeries}
    {Ginv₁ Ginv₂ : Matrix (Fin 3) (Fin 3) BiSeries} {N : ℕ}
    (hAt : ∀ i, ∀ n ≤ N, At₁ i n = At₂ i n)
    (hBh : ∀ i, ∀ n ≤ N, Bh₁ i n = Bh₂ i n)
    (hq : ∀ n ≤ N, q₁ n = q₂ n)
    (hGinv : ∀ a b, ∀ n ≤ N, Ginv₁ a b n = Ginv₂ a b n) :
    ∀ m, ∀ n ≤ N, mkW At₁ Bh₁ q₁ Ginv₁ m n = mkW At₂ Bh₂ q₂ Ginv₂ m n := by
  have hw := mkWBase_eq_of_eq_le hAt hBh hGinv
  have hμ := mkMu_eq_of_eq_le hAt hBh hq hGinv
  intro m n hn
  fin_cases m
  · simp only [mkW, Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
    rw [hw 0 n hn, bmul_eq_of_eq_le hμ (hw 2) n hn, bmul_eq_of_eq_le hμ hμ n hn]
  · exact hw 1 n hn
  · simp only [mkW, Pi.sub_apply, Pi.smul_apply]
    rw [hw 2 n hn, hμ n hn]
  · rfl

lemma mkAh_eq_of_eq_le {At₁ At₂ Bh₁ Bh₂ : Fin 5 → BiSeries} {q₁ q₂ : BiSeries}
    {Ginv₁ Ginv₂ : Matrix (Fin 3) (Fin 3) BiSeries} {N : ℕ}
    (hAt : ∀ i, ∀ n ≤ N, At₁ i n = At₂ i n)
    (hBh : ∀ i, ∀ n ≤ N, Bh₁ i n = Bh₂ i n)
    (hq : ∀ n ≤ N, q₁ n = q₂ n)
    (hGinv : ∀ a b, ∀ n ≤ N, Ginv₁ a b n = Ginv₂ a b n) :
    ∀ i, ∀ n ≤ N, mkAh At₁ Bh₁ q₁ Ginv₁ i n = mkAh At₂ Bh₂ q₂ Ginv₂ i n := by
  have hμ := mkMu_eq_of_eq_le hAt hBh hq hGinv
  intro i n hn
  simp only [mkAh, Pi.add_apply]
  rw [hAt i n hn, bmul_eq_of_eq_le hμ (hBh i) n hn]

lemma mkBhx_eq_of_eq_le {At₁ At₂ Bh₁ Bh₂ : Fin 5 → BiSeries} {q₁ q₂ : BiSeries}
    {Ginv₁ Ginv₂ : Matrix (Fin 3) (Fin 3) BiSeries} {N : ℕ}
    (hAt : ∀ i, ∀ n ≤ N, At₁ i n = At₂ i n)
    (hBh : ∀ i, ∀ n ≤ N, Bh₁ i n = Bh₂ i n)
    (hq : ∀ n ≤ N, q₁ n = q₂ n)
    (hGinv : ∀ a b, ∀ n ≤ N, Ginv₁ a b n = Ginv₂ a b n) :
    ∀ i, ∀ n ≤ N, mkBhx At₁ Bh₁ q₁ Ginv₁ i n = mkBhx At₂ Bh₂ q₂ Ginv₂ i n := by
  have hAh := mkAh_eq_of_eq_le hAt hBh hq hGinv
  intro i n hn
  simp only [mkBhx, bLs]
  rw [hAh i n hn]

lemma mkM4_eq_of_eq_le {Ah₁ Ah₂ Bh₁ Bh₂ : Fin 5 → BiSeries} {N : ℕ}
    (hAh : ∀ i, ∀ n ≤ N, Ah₁ i n = Ah₂ i n)
    (hBh : ∀ i, ∀ n ≤ N, Bh₁ i n = Bh₂ i n) :
    ∀ r c, ∀ n ≤ N, mkM4 Ah₁ Bh₁ r c n = mkM4 Ah₂ Bh₂ r c n := by
  have hBhs : ∀ i, ∀ n ≤ N, bsderiv (Bh₁ i) n = bsderiv (Bh₂ i) n := fun i n hn =>
    congr_arg sderiv (hBh i n hn)
  intro r c n hn
  fin_cases r
  · exact bmul_eq_of_eq_le (hBh c) (hBh c) n hn
  · exact bmul_eq_of_eq_le (hBh c) (hBhs c) n hn
  · simp only [mkM4, Pi.smul_apply]; rw [bmul_eq_of_eq_le (hAh c) (hBh c) n hn]
  · simp only [mkM4, Pi.smul_apply]; rw [bmul_eq_of_eq_le (hAh c) (hAh c) n hn]

lemma mkR_eq_of_eq_le {Ah₁ Ah₂ Bh₁ Bh₂ Bhx₁ Bhx₂ : Fin 5 → BiSeries} {q₁ q₂ : BiSeries} {N : ℕ}
    (hAh : ∀ i, ∀ n ≤ N, Ah₁ i n = Ah₂ i n)
    (hBh : ∀ i, ∀ n ≤ N, Bh₁ i n = Bh₂ i n)
    (hBhx : ∀ i, ∀ n ≤ N, Bhx₁ i n = Bhx₂ i n)
    (hq : ∀ n ≤ N, q₁ n = q₂ n) :
    ∀ r, ∀ n ≤ N, mkR Ah₁ Bh₁ Bhx₁ q₁ r n = mkR Ah₂ Bh₂ Bhx₂ q₂ r n := by
  have hAhs : ∀ i, ∀ n ≤ N, bsderiv (Ah₁ i) n = bsderiv (Ah₂ i) n := fun i n hn =>
    congr_arg sderiv (hAh i n hn)
  have hBhs : ∀ i, ∀ n ≤ N, bsderiv (Bh₁ i) n = bsderiv (Bh₂ i) n := fun i n hn =>
    congr_arg sderiv (hBh i n hn)
  intro r n hn
  fin_cases r
  · simp only [mkR, Pi.smul_apply]; rw [bT_eq_of_eq_le hAh hBh hBhx n hn]
  · simp only [mkR, Pi.add_apply, Pi.neg_apply, Pi.smul_apply]
    rw [bT_eq_of_eq_le hAh hBhx hBhs n hn]
    have hmid : ∀ m ≤ N,
        (bT (fun i => bsderiv (Ah₁ i)) (fun i => bsderiv (Ah₁ i)) Bh₁ +
         bT Ah₁ (fun i => bsderiv (Ah₁ i)) (fun i => bsderiv (Bh₁ i)) +
         (1 / 2 : ℝ) • bsderiv q₁) m =
        (bT (fun i => bsderiv (Ah₂ i)) (fun i => bsderiv (Ah₂ i)) Bh₂ +
         bT Ah₂ (fun i => bsderiv (Ah₂ i)) (fun i => bsderiv (Bh₂ i)) +
         (1 / 2 : ℝ) • bsderiv q₂) m := fun m hm => by
      simp only [Pi.add_apply, Pi.smul_apply, bsderiv]
      rw [bT_eq_of_eq_le hAhs hAhs hBh m hm, bT_eq_of_eq_le hAh hAhs hBhs m hm,
          congr_arg sderiv (hq m hm)]
    rw [bmul_eq_of_eq_le (fun _ _ => rfl) hmid n hn,
        bmul_eq_of_eq_le (fun _ _ => rfl) (bT_eq_of_eq_le hAh hBh hAhs) n hn]
  · simp only [mkR, Pi.neg_apply]; rw [bT_eq_of_eq_le hAh hAh hBhx n hn]
  · rfl

lemma mkRtilde_eq_of_eq_le {Ah₁ Ah₂ Bh₁ Bh₂ Bhx₁ Bhx₂ : Fin 5 → BiSeries}
    {q₁ q₂ μ₁ μ₂ : BiSeries} {N : ℕ}
    (hAh : ∀ i, ∀ n ≤ N, Ah₁ i n = Ah₂ i n)
    (hBh : ∀ i, ∀ n ≤ N, Bh₁ i n = Bh₂ i n)
    (hBhx : ∀ i, ∀ n ≤ N, Bhx₁ i n = Bhx₂ i n)
    (hq : ∀ n ≤ N, q₁ n = q₂ n)
    (hμ : ∀ n ≤ N, μ₁ n = μ₂ n) :
    ∀ r, ∀ n ≤ N, mkRtilde Ah₁ Bh₁ Bhx₁ q₁ μ₁ r n = mkRtilde Ah₂ Bh₂ Bhx₂ q₂ μ₂ r n := by
  intro r n hn
  simp only [mkRtilde, Pi.sub_apply]
  rw [mkR_eq_of_eq_le hAh hBh hBhx hq r n hn]
  congr 1
  refine bmul_eq_of_eq_le hμ (fun m hm => ?_) n hn
  simp only [Finset.sum_apply]
  apply Finset.sum_congr rfl; intro c _
  exact bmul_eq_of_eq_le (mkM4_eq_of_eq_le hAh hBh r c) (hBhx c) m hm

lemma mkK_eq_of_eq_le {At₁ At₂ Bh₁ Bh₂ : Fin 5 → BiSeries} {q₁ q₂ : BiSeries}
    {Ginv₁ Ginv₂ : Matrix (Fin 3) (Fin 3) BiSeries} {N : ℕ}
    (hAt : ∀ i, ∀ n ≤ N, At₁ i n = At₂ i n)
    (hBh : ∀ i, ∀ n ≤ N, Bh₁ i n = Bh₂ i n)
    (hq : ∀ n ≤ N, q₁ n = q₂ n)
    (hGinv : ∀ a b, ∀ n ≤ N, Ginv₁ a b n = Ginv₂ a b n) :
    ∀ r c, ∀ n ≤ N, mkK At₁ Bh₁ q₁ Ginv₁ r c n = mkK At₂ Bh₂ q₂ Ginv₂ r c n := by
  have hw := mkW_eq_of_eq_le hAt hBh hq hGinv
  have hAh := mkAh_eq_of_eq_le hAt hBh hq hGinv
  have hM4 := mkM4_eq_of_eq_le hAh hBh
  intro r c n hn
  fin_cases r
  · exact hM4 0 c n hn
  · exact hM4 1 c n hn
  · exact hM4 2 c n hn
  · simp only [mkK, Matrix.of_apply, bsshift]
    congr 1
    simp only [Finset.sum_apply]
    apply Finset.sum_congr rfl; intro m _
    exact bmul_eq_of_eq_le (hw m) (hM4 m c) n hn
  · rfl

lemma mkRdiv_eq_of_eq_le {At₁ At₂ Bh₁ Bh₂ : Fin 5 → BiSeries} {q₁ q₂ : BiSeries}
    {Ginv₁ Ginv₂ : Matrix (Fin 3) (Fin 3) BiSeries} {N : ℕ}
    (hAt : ∀ i, ∀ n ≤ N, At₁ i n = At₂ i n)
    (hBh : ∀ i, ∀ n ≤ N, Bh₁ i n = Bh₂ i n)
    (hq : ∀ n ≤ N, q₁ n = q₂ n)
    (hGinv : ∀ a b, ∀ n ≤ N, Ginv₁ a b n = Ginv₂ a b n) :
    ∀ r, ∀ n ≤ N, mkRdiv At₁ Bh₁ q₁ Ginv₁ r n = mkRdiv At₂ Bh₂ q₂ Ginv₂ r n := by
  have hw := mkW_eq_of_eq_le hAt hBh hq hGinv
  have hμ := mkMu_eq_of_eq_le hAt hBh hq hGinv
  have hAh := mkAh_eq_of_eq_le hAt hBh hq hGinv
  have hBhx := mkBhx_eq_of_eq_le hAt hBh hq hGinv
  have hRt := mkRtilde_eq_of_eq_le hAh hBh hBhx hq hμ
  intro r n hn
  fin_cases r
  · exact hRt 0 n hn
  · exact hRt 1 n hn
  · exact hRt 2 n hn
  · simp only [mkRdiv, bsshift]
    congr 1
    simp only [Finset.sum_apply]
    apply Finset.sum_congr rfl; intro m _
    exact bmul_eq_of_eq_le (hw m) (hRt m) n hn
  · rfl

lemma mkAtx_eq_of_eq_le {At₁ At₂ Bh₁ Bh₂ : Fin 5 → BiSeries} {q₁ q₂ : BiSeries}
    {Ginv₁ Ginv₂ : Matrix (Fin 3) (Fin 3) BiSeries}
    {Kinv₁ Kinv₂ : Matrix (Fin 5) (Fin 5) BiSeries} {N : ℕ}
    (hAt : ∀ i, ∀ n ≤ N, At₁ i n = At₂ i n)
    (hBh : ∀ i, ∀ n ≤ N, Bh₁ i n = Bh₂ i n)
    (hq : ∀ n ≤ N, q₁ n = q₂ n)
    (hGinv : ∀ a b, ∀ n ≤ N, Ginv₁ a b n = Ginv₂ a b n)
    (hKinv : ∀ r c, ∀ n ≤ N, Kinv₁ r c n = Kinv₂ r c n) :
    ∀ i, ∀ n ≤ N, mkAtx At₁ Bh₁ q₁ Ginv₁ Kinv₁ i n = mkAtx At₂ Bh₂ q₂ Ginv₂ Kinv₂ i n := by
  have hRd := mkRdiv_eq_of_eq_le hAt hBh hq hGinv
  intro i n hn
  simp only [mkAtx, Finset.sum_apply]
  apply Finset.sum_congr rfl; intro c _
  exact bmul_eq_of_eq_le (hKinv i c) (hRd c) n hn

lemma mkqx_eq_of_eq_le {At₁ At₂ Bh₁ Bh₂ : Fin 5 → BiSeries} {q₁ q₂ : BiSeries}
    {Ginv₁ Ginv₂ : Matrix (Fin 3) (Fin 3) BiSeries}
    {Kinv₁ Kinv₂ : Matrix (Fin 5) (Fin 5) BiSeries} {N : ℕ}
    (hAt : ∀ i, ∀ n ≤ N, At₁ i n = At₂ i n)
    (hBh : ∀ i, ∀ n ≤ N, Bh₁ i n = Bh₂ i n)
    (hq : ∀ n ≤ N, q₁ n = q₂ n)
    (hGinv : ∀ a b, ∀ n ≤ N, Ginv₁ a b n = Ginv₂ a b n)
    (hKinv : ∀ r c, ∀ n ≤ N, Kinv₁ r c n = Kinv₂ r c n) :
    ∀ n ≤ N, mkqx At₁ Bh₁ q₁ Ginv₁ Kinv₁ n = mkqx At₂ Bh₂ q₂ Ginv₂ Kinv₂ n := by
  have hμ := mkMu_eq_of_eq_le hAt hBh hq hGinv
  have hAh := mkAh_eq_of_eq_le hAt hBh hq hGinv
  have hBhx := mkBhx_eq_of_eq_le hAt hBh hq hGinv
  have hAtx := mkAtx_eq_of_eq_le hAt hBh hq hGinv hKinv
  have hAhs : ∀ i, ∀ n ≤ N, bsderiv (mkAh At₁ Bh₁ q₁ Ginv₁ i) n = bsderiv (mkAh At₂ Bh₂ q₂ Ginv₂ i) n :=
    fun i n hn => congr_arg sderiv (hAh i n hn)
  have hBhs : ∀ i, ∀ n ≤ N, bsderiv (Bh₁ i) n = bsderiv (Bh₂ i) n :=
    fun i n hn => congr_arg sderiv (hBh i n hn)
  have hcomb : ∀ i, ∀ n ≤ N,
      (mkAtx At₁ Bh₁ q₁ Ginv₁ Kinv₁ i + mkMu At₁ Bh₁ q₁ Ginv₁ ⊛ mkBhx At₁ Bh₁ q₁ Ginv₁ i) n =
      (mkAtx At₂ Bh₂ q₂ Ginv₂ Kinv₂ i + mkMu At₂ Bh₂ q₂ Ginv₂ ⊛ mkBhx At₂ Bh₂ q₂ Ginv₂ i) n :=
    fun i m hm => by simp only [Pi.add_apply]; rw [hAtx i m hm, bmul_eq_of_eq_le hμ (hBhx i) m hm]
  intro n hn
  simp only [mkqx, Pi.sub_apply, Pi.smul_apply]
  rw [bT_eq_of_eq_le hAh hcomb hBhs n hn, bT_eq_of_eq_le hAh hAhs hBhx n hn]

/-! ### Part C: Forward 11-variable CK recurrence and basic identities -/

structure CKState where
  At : Fin 5 → Series
  Bh : Fin 5 → Series
  q : Series
  Ginv : Matrix (Fin 3) (Fin 3) Series
  Kinv : Matrix (Fin 5) (Fin 5) Series

def G0invS (init : InitData) : Matrix (Fin 3) (Fin 3) Series :=
  Matrix.of fun a b => sconst (init.G0inv a b)

def initCKState (init : InitData) : CKState :=
  ⟨init.At0, init.Bh0, init.q0, G0invS init, init.K0inv⟩

def extSeries (n : ℕ) (f : BiSeries) (s : Series) : BiSeries :=
  fun k => if k ≤ n then f k else if k = n + 1 then s else 0

lemma bmul_apply_zero (f g : BiSeries) : (f ⊛ g) 0 = f 0 ⋆ g 0 := by
  simp [bmul_apply]

def padAt (n : ℕ) (prev : ∀ k ≤ n, CKState) (i : Fin 5) : BiSeries :=
  fun k => if hk : k ≤ n then (prev k hk).At i else 0

def padBh (n : ℕ) (prev : ∀ k ≤ n, CKState) (i : Fin 5) : BiSeries :=
  fun k => if hk : k ≤ n then (prev k hk).Bh i else 0

def padq (n : ℕ) (prev : ∀ k ≤ n, CKState) : BiSeries :=
  fun k => if hk : k ≤ n then (prev k hk).q else 0

def padGinv (n : ℕ) (prev : ∀ k ≤ n, CKState) : Matrix (Fin 3) (Fin 3) BiSeries :=
  Matrix.of fun a b k => if hk : k ≤ n then (prev k hk).Ginv a b else 0

def padKinv (n : ℕ) (prev : ∀ k ≤ n, CKState) : Matrix (Fin 5) (Fin 5) BiSeries :=
  Matrix.of fun r c k => if hk : k ≤ n then (prev k hk).Kinv r c else 0

def stepAtNext (n : ℕ) (At0 Bh0 : Fin 5 → BiSeries) (q0 : BiSeries)
    (Ginv0 : Matrix (Fin 3) (Fin 3) BiSeries) (Kinv0 : Matrix (Fin 5) (Fin 5) BiSeries) :
    Fin 5 → Series :=
  fun i => (1 / ((n + 1 : ℕ) : ℝ)) • mkAtx At0 Bh0 q0 Ginv0 Kinv0 i n

def stepBhNext (n : ℕ) (At0 Bh0 : Fin 5 → BiSeries) (q0 : BiSeries)
    (Ginv0 : Matrix (Fin 3) (Fin 3) BiSeries) : Fin 5 → Series :=
  fun i => (1 / ((n + 1 : ℕ) : ℝ)) • mkBhx At0 Bh0 q0 Ginv0 i n

def stepqNext (n : ℕ) (At0 Bh0 : Fin 5 → BiSeries) (q0 : BiSeries)
    (Ginv0 : Matrix (Fin 3) (Fin 3) BiSeries) (Kinv0 : Matrix (Fin 5) (Fin 5) BiSeries) : Series :=
  (1 / ((n + 1 : ℕ) : ℝ)) • mkqx At0 Bh0 q0 Ginv0 Kinv0 n

def stepGinvNext (init : InitData) (n : ℕ) (At1 Bh1 : Fin 5 → BiSeries)
    (Ginv0 : Matrix (Fin 3) (Fin 3) BiSeries) : Matrix (Fin 3) (Fin 3) Series :=
  Matrix.of fun i j =>
    -(∑ a : Fin 3, G0invS init i a ⋆
      ∑ p ∈ range (n + 1), ∑ b : Fin 3, mkG At1 Bh1 a b (p + 1) ⋆ Ginv0 b j (n - p))

def stepKinvNext (init : InitData) (n : ℕ) (At1 Bh1 : Fin 5 → BiSeries) (q1 : BiSeries)
    (Ginv1 : Matrix (Fin 3) (Fin 3) BiSeries) (Kinv0 : Matrix (Fin 5) (Fin 5) BiSeries) :
    Matrix (Fin 5) (Fin 5) Series :=
  Matrix.of fun i j =>
    -(∑ a : Fin 5, init.K0inv i a ⋆
      ∑ p ∈ range (n + 1), ∑ b : Fin 5, mkK At1 Bh1 q1 Ginv1 a b (p + 1) ⋆ Kinv0 b j (n - p))

def stepCK (init : InitData) (n : ℕ) (prev : ∀ k ≤ n, CKState) : CKState :=
  let At0 := padAt n prev
  let Bh0 := padBh n prev
  let q0 := padq n prev
  let Ginv0 := padGinv n prev
  let Kinv0 := padKinv n prev
  let At_next := stepAtNext n At0 Bh0 q0 Ginv0 Kinv0
  let Bh_next := stepBhNext n At0 Bh0 q0 Ginv0
  let q_next := stepqNext n At0 Bh0 q0 Ginv0 Kinv0
  let At1 : Fin 5 → BiSeries := fun i => extSeries n (At0 i) (At_next i)
  let Bh1 : Fin 5 → BiSeries := fun i => extSeries n (Bh0 i) (Bh_next i)
  let q1 : BiSeries := extSeries n q0 q_next
  let Ginv_next := stepGinvNext init n At1 Bh1 Ginv0
  let Ginv1 : Matrix (Fin 3) (Fin 3) BiSeries :=
    Matrix.of fun a b => extSeries n (Ginv0 a b) (Ginv_next a b)
  let Kinv_next := stepKinvNext init n At1 Bh1 q1 Ginv1 Kinv0
  ⟨At_next, Bh_next, q_next, Ginv_next, Kinv_next⟩

def ckRec (init : InitData) : ℕ → CKState
  | 0 => initCKState init
  | n + 1 => stepCK init n (fun k _ => ckRec init k)
termination_by n => n
decreasing_by exact Nat.lt_succ_of_le (by assumption)

def ckAt (init : InitData) (i : Fin 5) : BiSeries := fun n => (ckRec init n).At i
def ckBh (init : InitData) (i : Fin 5) : BiSeries := fun n => (ckRec init n).Bh i
def ckq (init : InitData) : BiSeries := fun n => (ckRec init n).q
def ckGinv (init : InitData) : Matrix (Fin 3) (Fin 3) BiSeries :=
  Matrix.of fun a b n => (ckRec init n).Ginv a b
def ckKinv (init : InitData) : Matrix (Fin 5) (Fin 5) BiSeries :=
  Matrix.of fun r c n => (ckRec init n).Kinv r c

def ckM3 (init : InitData) := mkM3 (ckAt init) (ckBh init)
def ckr3 (init : InitData) := mkr3 (ckAt init)
def ckG (init : InitData) := mkG (ckAt init) (ckBh init)
def ckWBase (init : InitData) := mkWBase (ckAt init) (ckBh init) (ckGinv init)
def ckMu (init : InitData) := mkMu (ckAt init) (ckBh init) (ckq init) (ckGinv init)
def ckW (init : InitData) := mkW (ckAt init) (ckBh init) (ckq init) (ckGinv init)
def ckAh (init : InitData) := mkAh (ckAt init) (ckBh init) (ckq init) (ckGinv init)
def ckBhx (init : InitData) := mkBhx (ckAt init) (ckBh init) (ckq init) (ckGinv init)
def ckM4 (init : InitData) := mkM4 (ckAh init) (ckBh init)
def ckR (init : InitData) := mkR (ckAh init) (ckBh init) (ckBhx init) (ckq init)
def ckRtilde (init : InitData) := mkRtilde (ckAh init) (ckBh init) (ckBhx init) (ckq init) (ckMu init)
def ckK (init : InitData) := mkK (ckAt init) (ckBh init) (ckq init) (ckGinv init)
def ckRdiv (init : InitData) := mkRdiv (ckAt init) (ckBh init) (ckq init) (ckGinv init)
def ckAtx (init : InitData) := mkAtx (ckAt init) (ckBh init) (ckq init) (ckGinv init) (ckKinv init)
def ckqx (init : InitData) := mkqx (ckAt init) (ckBh init) (ckq init) (ckGinv init) (ckKinv init)

lemma ckRec_zero (init : InitData) : ckRec init 0 = initCKState init := by
  rw [ckRec]

lemma ckRec_succ (init : InitData) (n : ℕ) :
    ckRec init (n + 1) = stepCK init n (fun k _ => ckRec init k) := by
  rw [ckRec]

lemma ckAt_zero (init : InitData) (i : Fin 5) : ckAt init i 0 = init.At0 i := by
  simp [ckAt, ckRec_zero, initCKState]

lemma ckBh_zero (init : InitData) (i : Fin 5) : ckBh init i 0 = init.Bh0 i := by
  simp [ckBh, ckRec_zero, initCKState]

lemma ckq_zero (init : InitData) : ckq init 0 = init.q0 := by
  simp [ckq, ckRec_zero, initCKState]

lemma ckGinv_zero (init : InitData) (a b : Fin 3) : ckGinv init a b 0 = G0invS init a b := by
  simp [ckGinv, ckRec_zero, initCKState]

lemma ckKinv_zero (init : InitData) (r c : Fin 5) : ckKinv init r c 0 = init.K0inv r c := by
  simp [ckKinv, ckRec_zero, initCKState]

lemma ck_step_eqs (init : InitData) (n : ℕ) :
    (∀ i, ckAt init i (n + 1) = (1 / ((n + 1 : ℕ) : ℝ)) • ckAtx init i n) ∧
    (∀ i, ckBh init i (n + 1) = (1 / ((n + 1 : ℕ) : ℝ)) • ckBhx init i n) ∧
    (ckq init (n + 1) = (1 / ((n + 1 : ℕ) : ℝ)) • ckqx init n) ∧
    (∀ i j, ckGinv init i j (n + 1) =
      -(∑ a : Fin 3, G0invS init i a ⋆
        ∑ p ∈ range (n + 1), ∑ b : Fin 3, ckG init a b (p + 1) ⋆ ckGinv init b j (n - p))) ∧
    (∀ i j, ckKinv init i j (n + 1) =
      -(∑ a : Fin 5, init.K0inv i a ⋆
        ∑ p ∈ range (n + 1), ∑ b : Fin 5, ckK init a b (p + 1) ⋆ ckKinv init b j (n - p))) := by
  let prev : ∀ k ≤ n, CKState := fun k _ => ckRec init k
  let At0 := padAt n prev
  let Bh0 := padBh n prev
  let q0 := padq n prev
  let Ginv0 := padGinv n prev
  let Kinv0 := padKinv n prev
  have hAt0 : ∀ i, ∀ k ≤ n, At0 i k = ckAt init i k := fun i k hk => by simp [At0, padAt, prev, ckAt, hk]
  have hBh0 : ∀ i, ∀ k ≤ n, Bh0 i k = ckBh init i k := fun i k hk => by simp [Bh0, padBh, prev, ckBh, hk]
  have hq0 : ∀ k ≤ n, q0 k = ckq init k := fun k hk => by simp [q0, padq, prev, ckq, hk]
  have hGinv0 : ∀ a b, ∀ k ≤ n, Ginv0 a b k = ckGinv init a b k := fun a b k hk => by
    simp [Ginv0, padGinv, prev, ckGinv, hk]
  have hKinv0 : ∀ r c, ∀ k ≤ n, Kinv0 r c k = ckKinv init r c k := fun r c k hk => by
    simp [Kinv0, padKinv, prev, ckKinv, hk]
  have hAt_next : ∀ i, ckAt init i (n + 1) = (1 / ((n + 1 : ℕ) : ℝ)) • ckAtx init i n := fun i => by
    change (ckRec init (n + 1)).At i = _
    rw [ckRec_succ]; dsimp only [stepCK, stepAtNext]
    rw [mkAtx_eq_of_eq_le hAt0 hBh0 hq0 hGinv0 hKinv0 i n le_rfl]; rfl
  have hBh_next : ∀ i, ckBh init i (n + 1) = (1 / ((n + 1 : ℕ) : ℝ)) • ckBhx init i n := fun i => by
    change (ckRec init (n + 1)).Bh i = _
    rw [ckRec_succ]; dsimp only [stepCK, stepBhNext]
    rw [mkBhx_eq_of_eq_le hAt0 hBh0 hq0 hGinv0 i n le_rfl]; rfl
  have hq_next : ckq init (n + 1) = (1 / ((n + 1 : ℕ) : ℝ)) • ckqx init n := by
    change (ckRec init (n + 1)).q = _
    rw [ckRec_succ]; dsimp only [stepCK, stepqNext]
    rw [mkqx_eq_of_eq_le hAt0 hBh0 hq0 hGinv0 hKinv0 n le_rfl]; rfl
  let At1 : Fin 5 → BiSeries := fun i => extSeries n (At0 i) (stepAtNext n At0 Bh0 q0 Ginv0 Kinv0 i)
  let Bh1 : Fin 5 → BiSeries := fun i => extSeries n (Bh0 i) (stepBhNext n At0 Bh0 q0 Ginv0 i)
  let q1 : BiSeries := extSeries n q0 (stepqNext n At0 Bh0 q0 Ginv0 Kinv0)
  have hAt1 : ∀ i, ∀ k ≤ n + 1, At1 i k = ckAt init i k := fun i k hk => by
    simp only [At1, extSeries]
    by_cases hkn : k ≤ n
    · simp only [hkn, ↓reduceIte]; exact hAt0 i k hkn
    · have hk1 : k = n + 1 := by omega
      simp only [hkn, ↓reduceIte]; subst hk1
      simp only [↓reduceIte, hAt_next i, stepAtNext]
      rw [mkAtx_eq_of_eq_le hAt0 hBh0 hq0 hGinv0 hKinv0 i n le_rfl]; rfl
  have hBh1 : ∀ i, ∀ k ≤ n + 1, Bh1 i k = ckBh init i k := fun i k hk => by
    simp only [Bh1, extSeries]
    by_cases hkn : k ≤ n
    · simp only [hkn, ↓reduceIte]; exact hBh0 i k hkn
    · have hk1 : k = n + 1 := by omega
      simp only [hkn, ↓reduceIte]; subst hk1
      simp only [↓reduceIte, hBh_next i, stepBhNext]
      rw [mkBhx_eq_of_eq_le hAt0 hBh0 hq0 hGinv0 i n le_rfl]; rfl
  have hq1 : ∀ k ≤ n + 1, q1 k = ckq init k := fun k hk => by
    simp only [q1, extSeries]
    by_cases hkn : k ≤ n
    · simp only [hkn, ↓reduceIte]; exact hq0 k hkn
    · have hk1 : k = n + 1 := by omega
      simp only [hkn, ↓reduceIte]; subst hk1
      simp only [↓reduceIte, hq_next, stepqNext]
      rw [mkqx_eq_of_eq_le hAt0 hBh0 hq0 hGinv0 hKinv0 n le_rfl]; rfl
  have hGinv_next : ∀ i j, ckGinv init i j (n + 1) =
      -(∑ a : Fin 3, G0invS init i a ⋆
        ∑ p ∈ range (n + 1), ∑ b : Fin 3, ckG init a b (p + 1) ⋆ ckGinv init b j (n - p)) := by
    intro i j
    change (ckRec init (n + 1)).Ginv i j = _
    rw [ckRec_succ]; dsimp only [stepCK, stepGinvNext, Matrix.of_apply]
    apply congrArg Neg.neg
    apply Finset.sum_congr rfl; intro a _
    apply congrArg (G0invS init i a ⋆ ·)
    apply Finset.sum_congr rfl; intro p hp
    have hp1 : p + 1 ≤ n + 1 := Nat.succ_le_succ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hp))
    apply Finset.sum_congr rfl; intro b _
    exact congrArg₂ (· ⋆ ·) (mkG_eq_of_eq_le hAt1 hBh1 a b (p + 1) hp1)
      (hGinv0 b j (n - p) (Nat.sub_le n p))
  let Ginv1 : Matrix (Fin 3) (Fin 3) BiSeries :=
    Matrix.of fun a b => extSeries n (Ginv0 a b) (stepGinvNext init n At1 Bh1 Ginv0 a b)
  have hGinv1 : ∀ a b, ∀ k ≤ n + 1, Ginv1 a b k = ckGinv init a b k := fun a b k hk => by
    simp only [Ginv1, Matrix.of_apply, extSeries]
    by_cases hkn : k ≤ n
    · simp only [hkn, ↓reduceIte]; exact hGinv0 a b k hkn
    · have hk1 : k = n + 1 := by omega
      simp only [hkn, ↓reduceIte]; subst hk1; simp only [↓reduceIte]
      change stepGinvNext init n At1 Bh1 Ginv0 a b = (ckRec init (n + 1)).Ginv a b
      rw [ckRec_succ]; rfl
  have hKinv_next : ∀ i j, ckKinv init i j (n + 1) =
      -(∑ a : Fin 5, init.K0inv i a ⋆
        ∑ p ∈ range (n + 1), ∑ b : Fin 5, ckK init a b (p + 1) ⋆ ckKinv init b j (n - p)) := by
    intro i j
    change (ckRec init (n + 1)).Kinv i j = _
    rw [ckRec_succ]; dsimp only [stepCK, stepKinvNext, Matrix.of_apply]
    apply congrArg Neg.neg
    apply Finset.sum_congr rfl; intro a _
    apply congrArg (init.K0inv i a ⋆ ·)
    apply Finset.sum_congr rfl; intro p hp
    have hp1 : p + 1 ≤ n + 1 := Nat.succ_le_succ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hp))
    apply Finset.sum_congr rfl; intro b _
    exact congrArg₂ (· ⋆ ·) (mkK_eq_of_eq_le hAt1 hBh1 hq1 hGinv1 a b (p + 1) hp1)
      (hKinv0 b j (n - p) (Nat.sub_le n p))
  exact ⟨hAt_next, hBh_next, hq_next, hGinv_next, hKinv_next⟩

lemma bxderiv_ckAt (init : InitData) (i : Fin 5) : bxderiv (ckAt init i) = ckAtx init i := by
  funext n
  have h := (ck_step_eqs init n).1 i
  simp only [bxderiv, h, smul_smul]
  have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  rw [mul_one_div_cancel hne, one_smul]

lemma bxderiv_ckBh (init : InitData) (i : Fin 5) : bxderiv (ckBh init i) = ckBhx init i := by
  funext n
  have h := (ck_step_eqs init n).2.1 i
  simp only [bxderiv, h, smul_smul]
  have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  rw [mul_one_div_cancel hne, one_smul]

lemma bxderiv_ckq (init : InitData) : bxderiv (ckq init) = ckqx init := by
  funext n
  have h := (ck_step_eqs init n).2.2.1
  simp only [bxderiv, h, smul_smul]
  have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  rw [mul_one_div_cancel hne, one_smul]

lemma ckGinv_eq_bmatInvBi (init : InitData) :
    ckGinv init = bmatInvBi (G0invS init) (ckG init) :=
  bmatInv_eq_of_recurrence (G0invS init) (ckG init) (ckGinv init)
    (ckGinv_zero init) (fun n => (ck_step_eqs init n).2.2.2.1)

lemma ckKinv_eq_bmatInvBi (init : InitData) :
    ckKinv init = bmatInvBi init.K0inv (ckK init) :=
  bmatInv_eq_of_recurrence init.K0inv (ckK init) (ckKinv init)
    (ckKinv_zero init) (fun n => (ck_step_eqs init n).2.2.2.2)

lemma ckM3_zero (init : InitData) (r : Fin 3) (c : Fin 5) :
    ckM3 init r c 0 = sconst (buildM3_0 init.At0 init.Bh0 r c) := by
  fin_cases r
  · simp [ckM3, mkM3, bsev0, bmul_apply_zero, smul_apply_zero, ckBh_zero, buildM3_0, sq]
  · simp [ckM3, mkM3, bsev0, bmul_apply_zero, smul_apply_zero, bsderiv, ckBh_zero, buildM3_0]
  · funext k
    simp only [ckM3, mkM3, Matrix.of_apply, Pi.smul_apply, smul_eq_mul, bsev0, bmul_apply_zero,
      smul_apply_zero, ckAt_zero, ckBh_zero, buildM3_0, sconst]
    split_ifs <;> ring

lemma ckr3_zero (init : InitData) (c : Fin 5) :
    ckr3 init c 0 = sconst (buildR3_0 init.At0 c) := by
  funext k
  simp only [ckr3, mkr3, Pi.smul_apply, smul_eq_mul, bsev0, bmul_apply_zero,
    smul_apply_zero, ckAt_zero, buildR3_0, sconst]
  split_ifs <;> ring

lemma ckG_zero (init : InitData) (a b : Fin 3) :
    ckG init a b 0 = sconst (buildG0 init.At0 init.Bh0 a b) := by
  funext k
  change (∑ c : Fin 5, ckM3 init a c ⊛ ckM3 init b c) 0 k = _
  simp only [Finset.sum_apply, bmul_apply_zero, ckM3_zero, ← sconst_mul,
    buildG0, Matrix.mul_apply, Matrix.transpose_apply, sconst]
  by_cases hk : k = 0 <;> simp [hk]

lemma ckG_mul_ckGinv (init : InitData) (r c : Fin 3) :
    ∑ m : Fin 3, ckG init r m ⊛ ckGinv init m c = bconst (if r = c then (1 : ℝ) else 0) := by
  rw [ckGinv_eq_bmatInvBi]
  apply bmatInv_mul_eq_one
  intro a b
  simp_rw [ckG_zero, G0invS, Matrix.of_apply, ← sconst_mul]
  have hsum : ∑ m : Fin 3, sconst (buildG0 init.At0 init.Bh0 a m * init.G0inv m b) =
      sconst (∑ m : Fin 3, buildG0 init.At0 init.Bh0 a m * init.G0inv m b) := by
    funext k; simp only [Finset.sum_apply, sconst]; split_ifs <;> simp
  rw [hsum]
  have hm := congr_fun (congr_fun init.mul_G0inv a) b
  simpa [Matrix.mul_apply, Matrix.one_apply] using congr_arg sconst hm

lemma ckWBase_zero (init : InitData) (m : Fin 4) :
    ckWBase init m 0 = sconst (buildWBase0 init.At0 init.Bh0 init.G0inv m) := by
  have hw012 : ∀ a : Fin 3,
      (-(∑ b : Fin 3, ckGinv init a b ⊛ ∑ c : Fin 5, ckM3 init b c ⊛ ckr3 init c)) 0 =
      sconst ((init.G0inv *ᵥ -(buildM3_0 init.At0 init.Bh0 *ᵥ buildR3_0 init.At0)) a) := by
    intro a
    have hinner : ∀ b : Fin 3,
        (∑ c : Fin 5, ckM3 init b c ⊛ ckr3 init c) 0 =
        sconst (∑ c : Fin 5, buildM3_0 init.At0 init.Bh0 b c * buildR3_0 init.At0 c) := fun b => by
      funext k
      simp only [Finset.sum_apply, bmul_apply_zero, ckM3_zero, ckr3_zero, ← sconst_mul, sconst]
      split_ifs <;> simp
    have houter : (∑ b : Fin 3, ckGinv init a b ⊛ ∑ c : Fin 5, ckM3 init b c ⊛ ckr3 init c) 0 =
        sconst (∑ b : Fin 3, init.G0inv a b * ∑ c : Fin 5, buildM3_0 init.At0 init.Bh0 b c * buildR3_0 init.At0 c) := by
      funext k
      simp only [Finset.sum_apply, bmul_apply_zero, ckGinv_zero, G0invS, Matrix.of_apply, hinner,
        ← sconst_mul, sconst]
      split_ifs <;> simp
    funext k
    simp only [Pi.neg_apply, houter, Matrix.mulVec, dotProduct, mul_neg, Finset.sum_neg_distrib, sconst]
    split_ifs <;> simp
  fin_cases m
  · exact hw012 0
  · exact hw012 1
  · exact hw012 2
  · simp [ckWBase, mkWBase, buildWBase0, bconst, bconstS]

lemma ckMu_zero (init : InitData) :
    ckMu init 0 = sconst (buildMu0 init.At0 init.Bh0 init.q0
      (buildWBase0 init.At0 init.Bh0 init.G0inv)) := by
  have hR0 : mkR0_0 (ckAt init) (ckBh init) 0 =
      sconst (-2 * ∑ i : Fin 5, init.At0 i 0 * init.Bh0 i 0 * sderiv (init.At0 i) 0) := by
    funext k
    simp only [mkR0_0, Pi.smul_apply, smul_eq_mul, bsev0, bT, Finset.sum_apply, bmul_apply_zero,
      smul_apply_zero, bsderiv, ckAt_zero, ckBh_zero, sconst]
    split_ifs <;> ring
  have hR1 : mkR1_0 (ckAt init) (ckBh init) (ckq init) 0 =
      sconst ((∑ i : Fin 5, (sderiv (init.At0 i) 0) ^ 2 * init.Bh0 i 0) +
        (1 / 2 : ℝ) * sderiv init.q0 0) := by
    funext k
    simp only [mkR1_0, Pi.add_apply, Pi.smul_apply, smul_eq_mul, bsev0, bT, Finset.sum_apply,
      bmul_apply_zero, smul_apply_zero, bsderiv, ckAt_zero, ckBh_zero, ckq_zero, sconst]
    split_ifs
    · congr 1; apply Finset.sum_congr rfl; intro i _; ring
    · ring
  change (ckWBase init 0 ⊛ mkR0_0 (ckAt init) (ckBh init) +
    ckWBase init 1 ⊛ mkR1_0 (ckAt init) (ckBh init) (ckq init) -
    (1 / 3 : ℝ) • ckWBase init 2) 0 = _
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, bmul_apply_zero,
    ckWBase_zero, hR0, hR1, ← sconst_mul]
  funext k
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, buildMu0, sconst]
  split_ifs <;> ring

lemma ckW_zero (init : InitData) (m : Fin 4) :
    ckW init m 0 = sconst (buildW0 (buildWBase0 init.At0 init.Bh0 init.G0inv)
      (buildMu0 init.At0 init.Bh0 init.q0 (buildWBase0 init.At0 init.Bh0 init.G0inv)) m) := by
  fin_cases m
  · change (ckWBase init 0 - (2 : ℝ) • (ckMu init ⊛ ckWBase init 2) +
      (3 : ℝ) • (ckMu init ⊛ ckMu init)) 0 =
      sconst (buildW0 (buildWBase0 init.At0 init.Bh0 init.G0inv)
        (buildMu0 init.At0 init.Bh0 init.q0 (buildWBase0 init.At0 init.Bh0 init.G0inv)) 0)
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, bmul_apply_zero,
      ckWBase_zero, ckMu_zero, ← sconst_mul]
    funext k; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, buildW0,
      Matrix.cons_val_zero, sconst]; split_ifs <;> ring
  · change ckWBase init 1 0 = sconst (buildWBase0 init.At0 init.Bh0 init.G0inv 1)
    exact ckWBase_zero init 1
  · change (ckWBase init 2 - (3 : ℝ) • ckMu init) 0 =
      sconst (buildW0 (buildWBase0 init.At0 init.Bh0 init.G0inv)
        (buildMu0 init.At0 init.Bh0 init.q0 (buildWBase0 init.At0 init.Bh0 init.G0inv)) 2)
    simp only [Pi.sub_apply, Pi.smul_apply, ckWBase_zero, ckMu_zero]
    funext k; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, buildW0, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, sconst]; split_ifs <;> ring
  · simp [ckW, mkW, buildW0, bconst, bconstS]

lemma ckAh_zero (init : InitData) (i : Fin 5) :
    ckAh init i 0 = init.At0 i +
      buildMu0 init.At0 init.Bh0 init.q0 (buildWBase0 init.At0 init.Bh0 init.G0inv) • init.Bh0 i := by
  change ckAt init i 0 + (ckMu init ⊛ ckBh init i) 0 = _
  simp only [bmul_apply_zero, ckAt_zero, ckBh_zero, ckMu_zero, sconst_smul]

lemma ckM4_zero (init : InitData) (r : Fin 4) (c : Fin 5) :
    ckM4 init r c 0 = buildM4_0 (fun i => init.At0 i +
      buildMu0 init.At0 init.Bh0 init.q0 (buildWBase0 init.At0 init.Bh0 init.G0inv) • init.Bh0 i)
      init.Bh0 r c := by
  fin_cases r
  · simp [ckM4, mkM4, bmul_apply_zero, ckBh_zero, buildM4_0]
  · simp [ckM4, mkM4, bmul_apply_zero, bsderiv, ckBh_zero, buildM4_0]
  · simp [ckM4, mkM4, bmul_apply_zero, ckAh_zero, ckBh_zero, buildM4_0]
  · simp [ckM4, mkM4, bmul_apply_zero, ckAh_zero, buildM4_0]

lemma ckK_zero (init : InitData) (r c : Fin 5) :
    ckK init r c 0 = buildK0 init.At0 init.Bh0 init.q0 init.G0inv r c := by
  fin_cases r
  · exact ckM4_zero init 0 c
  · exact ckM4_zero init 1 c
  · exact ckM4_zero init 2 c
  · change sshift ((∑ m : Fin 4, ckW init m ⊛ ckM4 init m c) 0) = _
    simp only [buildK0, Matrix.of_apply, Finset.sum_apply, bmul_apply_zero]
    congr 1
    apply Finset.sum_congr rfl; intro m _
    rw [ckW_zero init m, ckM4_zero init m c, sconst_smul]
  · simp [ckK, mkK, buildK0, bconst, bconstS]

lemma ckK_mul_ckKinv (init : InitData) (r c : Fin 5) :
    ∑ m : Fin 5, ckK init r m ⊛ ckKinv init m c = bconst (if r = c then (1 : ℝ) else 0) := by
  rw [ckKinv_eq_bmatInvBi]
  apply bmatInv_mul_eq_one
  intro a b
  simp_rw [ckK_zero]
  exact init.K0_mul_K0inv a b

lemma ckK_mul_ckAtx (init : InitData) (r : Fin 5) :
    ∑ c : Fin 5, ckK init r c ⊛ ckAtx init c = ckRdiv init r := by
  unfold ckAtx mkAtx
  have h1 : ∑ c : Fin 5, ckK init r c ⊛ ∑ m : Fin 5, ckKinv init c m ⊛ ckRdiv init m =
      ∑ m : Fin 5, (∑ c : Fin 5, ckK init r c ⊛ ckKinv init c m) ⊛ ckRdiv init m := by
    simp_rw [bmul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro m _
    rw [sum_bmul]
    apply Finset.sum_congr rfl; intro c _
    rw [bmul_assoc]
  change ∑ c : Fin 5, ckK init r c ⊛ ∑ m : Fin 5, ckKinv init c m ⊛ ckRdiv init m = ckRdiv init r
  rw [h1]
  simp_rw [ckK_mul_ckKinv]
  rw [Finset.sum_eq_single r]
  · simp [bconst_one_bmul]
  · intro m _ hmr; simp [Ne.symm hmr, bconst_zero, zero_bmul]
  · intro hr; exact absurd (Finset.mem_univ r) hr

/-! #### `s`-constancy (`bsev0 f = f`) of `ckM3`, `ckr3`, `ckG`, `ckGinv`, `ckWBase`, `ckMu`, `ckW` -/

lemma bsev0_bsev0 (f : BiSeries) : bsev0 (bsev0 f) = bsev0 f := by
  funext n k; simp [bsev0, sconst]

lemma bsev0_bconst (c : ℝ) : bsev0 (bconst c) = bconst c := by
  funext n k
  by_cases hn : n = 0 <;> by_cases hk : k = 0 <;> simp [bsev0, bconst, bconstS, sconst, hn, hk]

lemma bsev0_neg (f : BiSeries) : bsev0 (-f) = -bsev0 f := by
  funext n k; simp [bsev0, sconst]; split_ifs <;> simp

lemma bsev0_ckM3 (init : InitData) (r : Fin 3) (c : Fin 5) :
    bsev0 (ckM3 init r c) = ckM3 init r c := by
  fin_cases r
  · exact bsev0_bsev0 _
  · exact bsev0_bsev0 _
  · rw [ckM3, mkM3]; dsimp only [Matrix.of_apply]; rw [bsev0_smul_const, bsev0_bsev0]

lemma bsev0_ckr3 (init : InitData) (c : Fin 5) : bsev0 (ckr3 init c) = ckr3 init c := by
  unfold ckr3 mkr3; rw [bsev0_smul_const, bsev0_bsev0]

lemma bsev0_ckG (init : InitData) (a b : Fin 3) : bsev0 (ckG init a b) = ckG init a b := by
  change bsev0 (∑ c : Fin 5, ckM3 init a c ⊛ ckM3 init b c) = ∑ c : Fin 5, ckM3 init a c ⊛ ckM3 init b c
  rw [bsev0_sum]
  apply Finset.sum_congr rfl; intro c _
  rw [bsev0_bmul, bsev0_ckM3, bsev0_ckM3]

lemma bsev0_ckGinv (init : InitData) (a b : Fin 3) :
    bsev0 (ckGinv init a b) = ckGinv init a b := by
  have h : ∀ n a b, sconst (ckGinv init a b n 0) = ckGinv init a b n := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro a b
      cases n with
      | zero =>
        rw [ckGinv_zero]; simp [G0invS, sconst]
      | succ n =>
        rw [(ck_step_eqs init n).2.2.2.1 a b]
        have hG : ∀ p ∈ range (n + 1), ∀ r c,
            sconst (ckG init r c (p + 1) 0) = ckG init r c (p + 1) := fun p _ r c =>
          congr_fun (bsev0_ckG init r c) (p + 1)
        have hterm : ∀ r : Fin 3, ∀ p ∈ range (n + 1), ∀ c : Fin 3,
            ckG init r c (p + 1) ⋆ ckGinv init c b (n - p) =
            sconst (ckG init r c (p + 1) 0 * ckGinv init c b (n - p) 0) := by
          intro r p hp c
          have hlt : n - p < n + 1 := by have := Finset.mem_range.mp hp; omega
          conv_lhs => rw [← hG p hp r c, ← ih (n - p) hlt c b]
          exact (sconst_mul _ _).symm
        have hinner : ∀ r : Fin 3,
            G0invS init a r ⋆ ∑ p ∈ range (n + 1), ∑ c : Fin 3,
              ckG init r c (p + 1) ⋆ ckGinv init c b (n - p) =
            sconst (init.G0inv a r * ∑ p ∈ range (n + 1), ∑ c : Fin 3,
              ckG init r c (p + 1) 0 * ckGinv init c b (n - p) 0) := by
          intro r
          have hs : ∑ p ∈ range (n + 1), ∑ c : Fin 3,
              ckG init r c (p + 1) ⋆ ckGinv init c b (n - p) =
              sconst (∑ p ∈ range (n + 1), ∑ c : Fin 3,
                ckG init r c (p + 1) 0 * ckGinv init c b (n - p) 0) := by
            funext k
            simp only [Finset.sum_apply, sconst]
            split_ifs with hk
            · subst hk
              apply Finset.sum_congr rfl; intro p hp
              apply Finset.sum_congr rfl; intro c _
              rw [hterm r p hp c]; simp [sconst]
            · apply Finset.sum_eq_zero; intro p hp
              apply Finset.sum_eq_zero; intro c _
              rw [hterm r p hp c]; simp [sconst, hk]
          rw [hs]; simp [G0invS, ← sconst_mul]
        simp_rw [hinner]
        funext k; simp only [Pi.neg_apply, Finset.sum_apply, sconst]; split_ifs <;> simp
  funext n; exact h n a b

lemma bsev0_ckWBase (init : InitData) (m : Fin 4) :
    bsev0 (ckWBase init m) = ckWBase init m := by
  have hw012 : ∀ a : Fin 3,
      bsev0 (-(∑ b : Fin 3, ckGinv init a b ⊛ ∑ c : Fin 5, ckM3 init b c ⊛ ckr3 init c)) =
      -(∑ b : Fin 3, ckGinv init a b ⊛ ∑ c : Fin 5, ckM3 init b c ⊛ ckr3 init c) := by
    intro a
    rw [bsev0_neg, bsev0_sum]
    congr 1; apply Finset.sum_congr rfl; intro b _
    rw [bsev0_bmul, bsev0_ckGinv, bsev0_sum]
    congr 1; apply Finset.sum_congr rfl; intro c _
    rw [bsev0_bmul, bsev0_ckM3, bsev0_ckr3]
  fin_cases m
  · exact hw012 0
  · exact hw012 1
  · exact hw012 2
  · exact bsev0_bconst 1

lemma bsev0_ckMu (init : InitData) : bsev0 (ckMu init) = ckMu init := by
  change bsev0 (ckWBase init 0 ⊛ mkR0_0 (ckAt init) (ckBh init) +
    ckWBase init 1 ⊛ mkR1_0 (ckAt init) (ckBh init) (ckq init) - (1 / 3 : ℝ) • ckWBase init 2) =
    ckWBase init 0 ⊛ mkR0_0 (ckAt init) (ckBh init) +
    ckWBase init 1 ⊛ mkR1_0 (ckAt init) (ckBh init) (ckq init) - (1 / 3 : ℝ) • ckWBase init 2
  unfold mkR0_0 mkR1_0
  rw [bsev0_sub, bsev0_add, bsev0_bmul, bsev0_bmul, bsev0_smul_const, bsev0_smul_const,
      bsev0_add, bsev0_smul_const, bsev0_ckWBase, bsev0_ckWBase, bsev0_ckWBase,
      bsev0_bsev0, bsev0_bsev0, bsev0_bsev0]

lemma bsev0_ckW (init : InitData) (m : Fin 4) : bsev0 (ckW init m) = ckW init m := by
  fin_cases m
  · change bsev0 (ckWBase init 0 - (2 : ℝ) • (ckMu init ⊛ ckWBase init 2) +
      (3 : ℝ) • (ckMu init ⊛ ckMu init)) =
      ckWBase init 0 - (2 : ℝ) • (ckMu init ⊛ ckWBase init 2) + (3 : ℝ) • (ckMu init ⊛ ckMu init)
    rw [bsev0_add, bsev0_sub, bsev0_smul_const, bsev0_smul_const, bsev0_bmul, bsev0_bmul,
        bsev0_ckWBase, bsev0_ckWBase, bsev0_ckMu]
  · exact bsev0_ckWBase init 1
  · change bsev0 (ckWBase init 2 - (3 : ℝ) • ckMu init) = ckWBase init 2 - (3 : ℝ) • ckMu init
    rw [bsev0_sub, bsev0_smul_const, bsev0_ckWBase, bsev0_ckMu]
  · exact bsev0_bconst 1

lemma bsderiv_ckMu (init : InitData) : bsderiv (ckMu init) = 0 := by
  rw [← bsev0_ckMu init]; exact bsderiv_bsev0 _

lemma bsderiv_ckAh (init : InitData) (i : Fin 5) :
    bsderiv (ckAh init i) = bsderiv (ckAt init i) + ckMu init ⊛ bsderiv (ckBh init i) := by
  change bsderiv (ckAt init i + ckMu init ⊛ ckBh init i) = _
  rw [bsderiv_add, bsderiv_bmul, bsderiv_ckMu, zero_bmul, zero_add]

/-! ### Part D: Banach-scale convergence of the 11-variable CK series -/

lemma exists_init_bounds (init : InitData) :
    ∃ (M0 LG0 LK0 : ℝ), 1 ≤ M0 ∧ 1 ≤ LG0 ∧ 1 ≤ LK0 ∧
      (∀ i, wnorm R0 (init.At0 i) ≤ M0) ∧
      (∀ i, wnorm R0 (sderiv (init.At0 i)) ≤ M0) ∧
      (∀ i, wnorm R0 (init.Bh0 i) ≤ M0) ∧
      (∀ i, wnorm R0 (sderiv (init.Bh0 i)) ≤ M0) ∧
      wnorm R0 init.q0 ≤ M0 ∧
      wnorm R0 (sderiv init.q0) ≤ M0 ∧
      (∀ i, ∑ j : Fin 3, wnorm R0 (G0invS init i j) ≤ LG0) ∧
      (∀ i, ∑ j : Fin 5, wnorm R0 (init.K0inv i j) ≤ LK0) := by
  have hR0 : 0 ≤ R0 := by unfold R0; norm_num
  have hnn : ∀ s : Series, 0 ≤ wnorm R0 s := fun s => wnorm_nonneg hR0 s
  let M0 : ℝ := 1 +
    (∑ i : Fin 5, wnorm R0 (init.At0 i)) +
    (∑ i : Fin 5, wnorm R0 (sderiv (init.At0 i))) +
    (∑ i : Fin 5, wnorm R0 (init.Bh0 i)) +
    (∑ i : Fin 5, wnorm R0 (sderiv (init.Bh0 i))) +
    wnorm R0 init.q0 + wnorm R0 (sderiv init.q0)
  let LG0 : ℝ := 1 + ∑ i : Fin 3, ∑ j : Fin 3, wnorm R0 (G0invS init i j)
  let LK0 : ℝ := 1 + ∑ i : Fin 5, ∑ j : Fin 5, wnorm R0 (init.K0inv i j)
  have h1 : 0 ≤ ∑ i : Fin 5, wnorm R0 (init.At0 i) := Finset.sum_nonneg fun i _ => hnn _
  have h2 : 0 ≤ ∑ i : Fin 5, wnorm R0 (sderiv (init.At0 i)) := Finset.sum_nonneg fun i _ => hnn _
  have h3 : 0 ≤ ∑ i : Fin 5, wnorm R0 (init.Bh0 i) := Finset.sum_nonneg fun i _ => hnn _
  have h4 : 0 ≤ ∑ i : Fin 5, wnorm R0 (sderiv (init.Bh0 i)) := Finset.sum_nonneg fun i _ => hnn _
  have h5 : 0 ≤ wnorm R0 init.q0 := hnn _
  have h6 : 0 ≤ wnorm R0 (sderiv init.q0) := hnn _
  have hGnn : ∀ i : Fin 3, 0 ≤ ∑ j : Fin 3, wnorm R0 (G0invS init i j) := fun i =>
    Finset.sum_nonneg fun j _ => hnn _
  have hKnn : ∀ i : Fin 5, 0 ≤ ∑ j : Fin 5, wnorm R0 (init.K0inv i j) := fun i =>
    Finset.sum_nonneg fun j _ => hnn _
  refine ⟨M0, LG0, LK0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linarith
  · change 1 ≤ 1 + ∑ i : Fin 3, ∑ j : Fin 3, wnorm R0 (G0invS init i j)
    have hsum : 0 ≤ ∑ i : Fin 3, ∑ j : Fin 3, wnorm R0 (G0invS init i j) :=
      Finset.sum_nonneg fun i _ => hGnn i
    linarith
  · change 1 ≤ 1 + ∑ i : Fin 5, ∑ j : Fin 5, wnorm R0 (init.K0inv i j)
    have hsum : 0 ≤ ∑ i : Fin 5, ∑ j : Fin 5, wnorm R0 (init.K0inv i j) :=
      Finset.sum_nonneg fun i _ => hKnn i
    linarith
  · intro i
    have hi := Finset.single_le_sum (f := fun j => wnorm R0 (init.At0 j))
      (fun j _ => hnn _) (Finset.mem_univ i)
    linarith
  · intro i
    have hi := Finset.single_le_sum (f := fun j => wnorm R0 (sderiv (init.At0 j)))
      (fun j _ => hnn _) (Finset.mem_univ i)
    linarith
  · intro i
    have hi := Finset.single_le_sum (f := fun j => wnorm R0 (init.Bh0 j))
      (fun j _ => hnn _) (Finset.mem_univ i)
    linarith
  · intro i
    have hi := Finset.single_le_sum (f := fun j => wnorm R0 (sderiv (init.Bh0 j)))
      (fun j _ => hnn _) (Finset.mem_univ i)
    linarith
  · linarith
  · linarith
  · intro i
    have hi := Finset.single_le_sum (f := fun r => ∑ j : Fin 3, wnorm R0 (G0invS init r j))
      (fun r _ => hGnn r) (Finset.mem_univ i)
    change _ ≤ 1 + _; linarith
  · intro i
    have hi := Finset.single_le_sum (f := fun r => ∑ j : Fin 5, wnorm R0 (init.K0inv r j))
      (fun r _ => hKnn r) (Finset.mem_univ i)
    change _ ≤ 1 + _; linarith

lemma exists_eq_nonneg {a : ℝ} (ha : 0 ≤ a) : ∃ x : ℝ, x = a ∧ 0 ≤ x := ⟨a, rfl, ha⟩

/-- Part 1 of Banach-scale closure: uniform `Bound2` bounds on all derived algebraic
quantities (`Ah`, `Ah'`, `Bh`, `Bh'`, `q'`, `μ`, `w`, `M4`, `K⁻¹`) under `A / B ≤ η0`. -/
lemma ck_banach_state_bounds (init : InitData) :
    ∃ (η0 Mv Mμ Mw MAh MM4 LK0 : ℝ),
      0 < η0 ∧ 0 ≤ Mv ∧ 0 ≤ Mμ ∧ 0 ≤ Mw ∧ 0 ≤ MAh ∧ 0 ≤ MM4 ∧ 0 ≤ LK0 ∧ Mv ≤ MAh ∧
      ∀ (A B : ℝ) (N : ℕ), 0 ≤ A → 0 < B → A / B ≤ η0 →
        (∀ i, Bound3 A B N (btail (ckAt init i))) →
        (∀ i, Bound3 A B N (btail (ckBh init i))) →
        Bound3 A B N (btail (ckq init)) →
        (∀ i, Bound2 MAh B N (ckAh init i)) ∧
        (∀ i, Bound2 MAh B N (bsderiv (ckAh init i))) ∧
        (∀ i, Bound2 Mv B N (ckBh init i)) ∧
        (∀ i, Bound2 Mv B N (bsderiv (ckBh init i))) ∧
        Bound2 Mv B N (bsderiv (ckq init)) ∧
        Bound2 Mμ B N (ckMu init) ∧
        (∀ m, Bound2 Mw B N (ckW init m)) ∧
        (∀ r c, Bound2 MM4 B N (ckM4 init r c)) ∧
        (∀ r c, Bound2 (2 * LK0) B N (ckKinv init r c)) := by
  obtain ⟨M0, LG0, LK0, hM0_ge1, hLG0_ge1, hLK0_ge1,
    hAt0_b, hAt0s_b, hBh0_b, hBh0s_b, hq0_b, hq0s_b, hG0_b, hK0_b⟩ := exists_init_bounds init
  have hM0_nn : 0 ≤ M0 := by linarith
  have hLG0_nn : 0 ≤ LG0 := by linarith
  have hLK0_nn : 0 ≤ LK0 := by linarith
  -- Uniform `SmallPert` constants as opaque variables (avoiding exponential `let` unfolding):
  obtain ⟨Mv, hMv, hMv_nn⟩ := exists_eq_nonneg (show 0 ≤ M0 + 3 by linarith)
  obtain ⟨MM3, hMM3, hMM3_nn⟩ := exists_eq_nonneg (show 0 ≤ 32 * Mv ^ 2 by positivity)
  obtain ⟨CM3, hCM3, hCM3_nn⟩ := exists_eq_nonneg (show 0 ≤ 192 * Mv by positivity)
  obtain ⟨Mr3, hMr3, hMr3_nn⟩ := exists_eq_nonneg (show 0 ≤ 48 * Mv ^ 2 by positivity)
  obtain ⟨Cr3, hCr3, hCr3_nn⟩ := exists_eq_nonneg (show 0 ≤ 288 * Mv by positivity)
  obtain ⟨MG, hMG, hMG_nn⟩ := exists_eq_nonneg (show 0 ≤ 80 * MM3 ^ 2 by positivity)
  obtain ⟨CG, hCG, hCG_nn⟩ := exists_eq_nonneg (show 0 ≤ 160 * MM3 * CM3 by positivity)
  obtain ⟨MGinv, hMGinv, hMGinv_nn⟩ := exists_eq_nonneg (show 0 ≤ 2 * LG0 by positivity)
  obtain ⟨CGinv, hCGinv, hCGinv_nn⟩ := exists_eq_nonneg (show 0 ≤ 512 * 9 * LG0 ^ 2 * CG by positivity)
  obtain ⟨Mmr, hMmr, hMmr_nn⟩ := exists_eq_nonneg (show 0 ≤ 80 * MM3 * Mr3 by positivity)
  obtain ⟨Cmr, hCmr, hCmr_nn⟩ := exists_eq_nonneg (show 0 ≤ 80 * (MM3 * Cr3 + CM3 * Mr3) by positivity)
  obtain ⟨MwB, hMwB, hMwB_nn⟩ := exists_eq_nonneg (show 0 ≤ 1 + 48 * MGinv * Mmr by positivity)
  obtain ⟨CwB, hCwB, hCwB_nn⟩ := exists_eq_nonneg (show 0 ≤ 48 * (MGinv * Cmr + CGinv * Mmr) by positivity)
  obtain ⟨MT3, hMT3, hMT3_nn⟩ := exists_eq_nonneg (show 0 ≤ 1280 * Mv ^ 3 by positivity)
  obtain ⟨CT3, hCT3, hCT3_nn⟩ := exists_eq_nonneg (show 0 ≤ 11520 * Mv ^ 2 by positivity)
  obtain ⟨MR00, hMR00, hMR00_nn⟩ := exists_eq_nonneg (show 0 ≤ 2 * MT3 by positivity)
  obtain ⟨CR00, hCR00, hCR00_nn⟩ := exists_eq_nonneg (show 0 ≤ 2 * CT3 by positivity)
  obtain ⟨MR10, hMR10, hMR10_nn⟩ := exists_eq_nonneg (show 0 ≤ MT3 + Mv by positivity)
  obtain ⟨CR10, hCR10, hCR10_nn⟩ := exists_eq_nonneg (show 0 ≤ CT3 + 3 by positivity)
  obtain ⟨Mμ, hMμ, hMμ_nn⟩ := exists_eq_nonneg (show 0 ≤ 16 * MwB * MR00 + 16 * MwB * MR10 + MwB by positivity)
  obtain ⟨Cμ, hCμ, hCμ_nn⟩ := exists_eq_nonneg (show 0 ≤ 16 * (MwB * CR00 + CwB * MR00) + 16 * (MwB * CR10 + CwB * MR10) + CwB by positivity)
  obtain ⟨Mw, hMw, hMw_nn⟩ := exists_eq_nonneg (show 0 ≤ 1 + MwB + 32 * Mμ * MwB + 48 * Mμ ^ 2 + 3 * Mμ by positivity)
  obtain ⟨Cw, hCw, hCw_nn⟩ := exists_eq_nonneg (show 0 ≤ CwB + 32 * (Mμ * CwB + Cμ * MwB) + 96 * Mμ * Cμ + 3 * Cμ by positivity)
  obtain ⟨MAh, hMAh, hMAh_nn⟩ := exists_eq_nonneg (show 0 ≤ Mv + 16 * Mμ * Mv by positivity)
  obtain ⟨CAh, hCAh, hCAh_nn⟩ := exists_eq_nonneg (show 0 ≤ 3 + 16 * (Mμ * 3 + Cμ * Mv) by positivity)
  obtain ⟨MM4, hMM4, hMM4_nn⟩ := exists_eq_nonneg (show 0 ≤ 48 * MAh ^ 2 by positivity)
  obtain ⟨CM4, hCM4, hCM4_nn⟩ := exists_eq_nonneg (show 0 ≤ 96 * MAh * CAh by positivity)
  obtain ⟨MK, hMK, hMK_nn⟩ := exists_eq_nonneg (show 0 ≤ 1 + MM4 + 64 * Mw * MM4 by positivity)
  obtain ⟨CK, hCK, hCK_nn⟩ := exists_eq_nonneg (show 0 ≤ CM4 + 64 * (Mw * CM4 + Cw * MM4) by positivity)
  let η0 : ℝ := min 1 (min (1 / (96 * LG0 * (CG + 1))) (1 / (160 * LK0 * (CK + 1))))
  have hη0_pos : 0 < η0 := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
  have hMv_le_MAh : Mv ≤ MAh := by rw [hMAh]; exact le_add_of_nonneg_right (by positivity)
  refine ⟨η0, Mv, Mμ, Mw, MAh, MM4, LK0, hη0_pos, hMv_nn, hMμ_nn, hMw_nn, hMAh_nn, hMM4_nn, hLK0_nn,
    hMv_le_MAh, fun A B N hA hB hAB hAt3 hBh3 hq3 => ?_⟩
  let η : ℝ := A / B
  have hη_nn : 0 ≤ η := div_nonneg hA hB.le
  have hη_le_η0 : η ≤ η0 := hAB
  have hη_le1 : η ≤ 1 := hη_le_η0.trans (min_le_left _ _)
  have hη_G : 16 * (3 : ℝ) * LG0 * (CG * η) ≤ 1 / 2 := by
    have hle : η ≤ 1 / (96 * LG0 * (CG + 1)) :=
      hη_le_η0.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hCG1 : CG ≤ CG + 1 := by linarith
    calc 16 * (3 : ℝ) * LG0 * (CG * η)
        ≤ 16 * (3 : ℝ) * LG0 * ((CG + 1) * (1 / (96 * LG0 * (CG + 1)))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact mul_le_mul hCG1 hle hη_nn (by positivity)
      _ = 1 / 2 := by
          have h1 : LG0 ≠ 0 := by linarith
          have h2 : CG + 1 ≠ 0 := by linarith
          field_simp [h1, h2]; ring
  have hη_K : 16 * (5 : ℝ) * LK0 * (CK * η) ≤ 1 / 2 := by
    have hle : η ≤ 1 / (160 * LK0 * (CK + 1)) :=
      hη_le_η0.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hCK1 : CK ≤ CK + 1 := by linarith
    calc 16 * (5 : ℝ) * LK0 * (CK * η)
        ≤ 16 * (5 : ℝ) * LK0 * ((CK + 1) * (1 / (160 * LK0 * (CK + 1)))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact mul_le_mul hCK1 hle hη_nn (by positivity)
      _ = 1 / 2 := by
          have h1 : LK0 ≠ 0 := by linarith
          have h2 : CK + 1 ≠ 0 := by linarith
          field_simp [h1, h2]; ring
  -- Helper: combine `WMem R0` at `n = 0` with `Bound3` on `btail` into `SmallPert Mv 3 η B N`
  have mkSP_val : ∀ {f : BiSeries}, WMem R0 (f 0) → wnorm R0 (f 0) ≤ M0 →
      Bound3 A B N (btail f) → SmallPert Mv 3 η B N f := by
    intro f hf0 hfn h3
    have ht : Bound2 (A / (4 * B)) B N (btail f) := bound3_to_bound2 hA hB h3
    have ht3 : Bound2 (3 * η) B N (btail f) := bound2_mono (by
      have : A / (4 * B) = (1 / 4) * η := by simp only [η]; ring
      rw [this]; linarith) hB.le ht
    have htM : Bound2 3 B N (btail f) := bound2_mono (by linarith) hB.le ht3
    refine ⟨?_, ht3⟩
    rw [← bconstS_add_btail f, hMv]
    exact bound2_add (bound2_constS hM0_nn hB.le N hf0 hfn) htM
  have mkSP_der : ∀ {f : BiSeries}, WMem R0 (sderiv (f 0)) → wnorm R0 (sderiv (f 0)) ≤ M0 →
      Bound3 A B N (btail f) → SmallPert Mv 3 η B N (bsderiv f) := by
    intro f hfs0 hfsn h3
    have ht : Bound2 (3 * A / B) B N (bsderiv (btail f)) := bound3_sderiv hA hB h3
    have ht3 : Bound2 (3 * η) B N (btail (bsderiv f)) := by
      rw [btail_bsderiv]
      have heq : 3 * A / B = 3 * η := by simp only [η]; ring
      rwa [heq] at ht
    have htM : Bound2 3 B N (btail (bsderiv f)) := bound2_mono (by linarith) hB.le ht3
    refine ⟨?_, ht3⟩
    rw [← bconstS_add_btail (bsderiv f), hMv]
    exact bound2_add (bound2_constS hM0_nn hB.le N hfs0 hfsn) htM
  have spAt : ∀ i, SmallPert Mv 3 η B N (ckAt init i) := fun i =>
    mkSP_val (by rw [ckAt_zero]; exact init.At0_mem i) (by rw [ckAt_zero]; exact hAt0_b i) (hAt3 i)
  have spAts : ∀ i, SmallPert Mv 3 η B N (bsderiv (ckAt init i)) := fun i =>
    mkSP_der (by rw [ckAt_zero]; exact init.At0s_mem i) (by rw [ckAt_zero]; exact hAt0s_b i) (hAt3 i)
  have spBh : ∀ i, SmallPert Mv 3 η B N (ckBh init i) := fun i =>
    mkSP_val (by rw [ckBh_zero]; exact init.Bh0_mem i) (by rw [ckBh_zero]; exact hBh0_b i) (hBh3 i)
  have spBhs : ∀ i, SmallPert Mv 3 η B N (bsderiv (ckBh init i)) := fun i =>
    mkSP_der (by rw [ckBh_zero]; exact init.Bh0s_mem i) (by rw [ckBh_zero]; exact hBh0s_b i) (hBh3 i)
  have spqs : SmallPert Mv 3 η B N (bsderiv (ckq init)) :=
    mkSP_der (by rw [ckq_zero]; exact init.q0s_mem) (by rw [ckq_zero]; exact hq0s_b) hq3
  -- 1. M3, r3, G, Ginv
  have spM3 : ∀ r c, SmallPert MM3 CM3 η B N (ckM3 init r c) := by
    intro r c
    fin_cases r
    · exact smallPert_mono (by rw [hMM3]; have : 16 * Mv * Mv = 16 * Mv ^ 2 := by ring
                               linarith [sq_nonneg Mv])
        (by rw [hCM3]; linarith) hη_nn hB.le
        (smallPert_sev0 (smallPert_mul hMv_nn hMv_nn (by norm_num) (by norm_num) hη_nn hB.le (spBh c) (spBh c)))
    · exact smallPert_mono (by rw [hMM3]; have : 16 * Mv * Mv = 16 * Mv ^ 2 := by ring
                               linarith [sq_nonneg Mv])
        (by rw [hCM3]; linarith) hη_nn hB.le
        (smallPert_sev0 (smallPert_mul hMv_nn hMv_nn (by norm_num) (by norm_num) hη_nn hB.le (spBh c) (spBhs c)))
    · have h := smallPert_smul (2 : ℝ) (smallPert_sev0
        (smallPert_mul hMv_nn hMv_nn (by norm_num) (by norm_num) hη_nn hB.le (spAt c) (spBh c)))
      refine smallPert_mono ?_ ?_ hη_nn hB.le h
      · rw [hMM3, abs_of_pos two_pos]; exact le_of_eq (by ring)
      · rw [hCM3, abs_of_pos two_pos]; exact le_of_eq (by ring)
  have spr3 : ∀ c, SmallPert Mr3 Cr3 η B N (ckr3 init c) := fun c => by
    have h := smallPert_smul (3 : ℝ) (smallPert_sev0
      (smallPert_mul hMv_nn hMv_nn (by norm_num) (by norm_num) hη_nn hB.le (spAt c) (spAt c)))
    refine smallPert_mono ?_ ?_ hη_nn hB.le h
    · rw [hMr3, abs_of_pos (by norm_num : (0 : ℝ) < 3)]; exact le_of_eq (by ring)
    · rw [hCr3, abs_of_pos (by norm_num : (0 : ℝ) < 3)]; exact le_of_eq (by ring)
  have spG : ∀ a b, SmallPert MG CG η B N (ckG init a b) := fun a b => by
    have hs := smallPert_sum hB.le Finset.univ
      (fun _ => 16 * MM3 * MM3) (fun _ => 16 * (MM3 * CM3 + CM3 * MM3))
      (fun c => ckM3 init a c ⊛ ckM3 init b c)
      (fun c _ => smallPert_mul hMM3_nn hMM3_nn hCM3_nn hCM3_nn hη_nn hB.le (spM3 a c) (spM3 b c))
    refine smallPert_mono ?_ ?_ hη_nn hB.le hs
    · rw [hMG]; simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; exact le_of_eq (by ring)
    · rw [hCG]; simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; exact le_of_eq (by ring)
  have spGinv : ∀ a b, SmallPert MGinv CGinv η B N (ckGinv init a b) := by
    rw [ckGinv_eq_bmatInvBi]
    have h0mem : ∀ i j, WMem R0 (G0invS init i j) := fun i j => wmem_sconst R0 _
    have hGinv_raw := smallPert_bmatInvBi hLG0_nn hCG_nn hη_nn hB.le h0mem hG0_b
      (fun i j => (spG i j).2) (by simpa using hη_G)
    intro a b
    refine smallPert_mono ?_ ?_ hη_nn hB.le (hGinv_raw a b)
    · rw [hMGinv]
    · rw [hCGinv]; exact le_of_eq (by norm_num)
  -- 2. wBase, R0_0, R1_0, μ, w
  have spWBase : ∀ m, SmallPert MwB CwB η B N (ckWBase init m) := by
    have hmr : ∀ b, SmallPert Mmr Cmr η B N (∑ c : Fin 5, ckM3 init b c ⊛ ckr3 init c) := fun b => by
      have hs := smallPert_sum hB.le Finset.univ
        (fun _ => 16 * MM3 * Mr3) (fun _ => 16 * (MM3 * Cr3 + CM3 * Mr3))
        (fun c => ckM3 init b c ⊛ ckr3 init c)
        (fun c _ => smallPert_mul hMM3_nn hMr3_nn hCM3_nn hCr3_nn hη_nn hB.le (spM3 b c) (spr3 c))
      refine smallPert_mono ?_ ?_ hη_nn hB.le hs
      · rw [hMmr]; simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; exact le_of_eq (by ring)
      · rw [hCmr]; simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; exact le_of_eq (by ring)
    have hw012 : ∀ a, SmallPert MwB CwB η B N
        (-(∑ b : Fin 3, ckGinv init a b ⊛ ∑ c : Fin 5, ckM3 init b c ⊛ ckr3 init c)) := fun a => by
      have hs := smallPert_neg (smallPert_sum hB.le Finset.univ
        (fun _ => 16 * MGinv * Mmr) (fun _ => 16 * (MGinv * Cmr + CGinv * Mmr))
        (fun b => ckGinv init a b ⊛ ∑ c : Fin 5, ckM3 init b c ⊛ ckr3 init c)
        (fun b _ => smallPert_mul hMGinv_nn hMmr_nn hCGinv_nn hCmr_nn hη_nn hB.le (spGinv a b) (hmr b)))
      refine smallPert_mono ?_ ?_ hη_nn hB.le hs
      · rw [hMwB]; simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
        have : (3 : ℝ) * (16 * MGinv * Mmr) = 48 * MGinv * Mmr := by ring
        linarith
      · rw [hCwB]; simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; exact le_of_eq (by ring)
    intro m; fin_cases m
    · exact hw012 0
    · exact hw012 1
    · exact hw012 2
    · exact smallPert_mono (by rw [hMwB, abs_one]; linarith [show (0 : ℝ) ≤ 48 * MGinv * Mmr by positivity])
        hCwB_nn hη_nn hB.le (smallPert_const hB.le N 1)
  have spT_Mv : ∀ {u v w : Fin 5 → BiSeries},
      (∀ i, SmallPert Mv 3 η B N (u i)) → (∀ i, SmallPert Mv 3 η B N (v i)) →
      (∀ i, SmallPert Mv 3 η B N (w i)) → SmallPert MT3 CT3 η B N (bT u v w) := by
    intro u v w hu hv hw
    have h := smallPert_bT hMv_nn hMv_nn hMv_nn (by norm_num) (by norm_num) (by norm_num) hη_nn hB.le hu hv hw
    refine smallPert_mono ?_ ?_ hη_nn hB.le h
    · rw [hMT3]; exact le_of_eq (by ring)
    · rw [hCT3]; exact le_of_eq (by ring)
  have spR00 : SmallPert MR00 CR00 η B N (mkR0_0 (ckAt init) (ckBh init)) := by
    have h := smallPert_smul (-2 : ℝ) (smallPert_sev0 (spT_Mv spAt spBh spAts))
    refine smallPert_mono ?_ ?_ hη_nn hB.le h
    · rw [hMR00, abs_neg, abs_of_pos two_pos]
    · rw [hCR00, abs_neg, abs_of_pos two_pos]
  have spR10 : SmallPert MR10 CR10 η B N (mkR1_0 (ckAt init) (ckBh init) (ckq init)) := by
    have h1 := smallPert_sev0 (spT_Mv spAts spAts spBh)
    have h2 := smallPert_smul (1 / 2 : ℝ) (smallPert_sev0 spqs)
    have h := smallPert_add h1 h2
    refine smallPert_mono ?_ ?_ hη_nn hB.le h
    · rw [hMR10, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith
    · rw [hCR10, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith
  have spMu : SmallPert Mμ Cμ η B N (ckMu init) := by
    have h1 := smallPert_mul hMwB_nn hMR00_nn hCwB_nn hCR00_nn hη_nn hB.le (spWBase 0) spR00
    have h2 := smallPert_mul hMwB_nn hMR10_nn hCwB_nn hCR10_nn hη_nn hB.le (spWBase 1) spR10
    have h3 := smallPert_smul (1 / 3 : ℝ) (spWBase 2)
    have h := smallPert_sub (smallPert_add h1 h2) h3
    refine smallPert_mono ?_ ?_ hη_nn hB.le h
    · rw [hMμ, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)]; linarith
    · rw [hCμ, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)]; linarith
  have spW : ∀ m, SmallPert Mw Cw η B N (ckW init m) := by
    intro m; fin_cases m
    · have h1 := smallPert_smul (2 : ℝ) (smallPert_mul hMμ_nn hMwB_nn hCμ_nn hCwB_nn hη_nn hB.le spMu (spWBase 2))
      have h2 := smallPert_smul (3 : ℝ) (smallPert_mul hMμ_nn hMμ_nn hCμ_nn hCμ_nn hη_nn hB.le spMu spMu)
      have h := smallPert_add (smallPert_sub (spWBase 0) h1) h2
      refine smallPert_mono ?_ ?_ hη_nn hB.le h
      · rw [hMw, abs_of_pos two_pos, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
        have : MwB + 2 * (16 * Mμ * MwB) + 3 * (16 * Mμ * Mμ) = MwB + 32 * Mμ * MwB + 48 * Mμ ^ 2 := by ring
        linarith
      · rw [hCw, abs_of_pos two_pos, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
        have : CwB + 2 * (16 * (Mμ * CwB + Cμ * MwB)) + 3 * (16 * (Mμ * Cμ + Cμ * Mμ)) =
            CwB + 32 * (Mμ * CwB + Cμ * MwB) + 96 * Mμ * Cμ := by ring
        linarith
    · exact smallPert_mono (by rw [hMw]; linarith [show (0 : ℝ) ≤ 32 * Mμ * MwB + 48 * Mμ ^ 2 + 3 * Mμ by positivity])
        (by rw [hCw]; linarith [show (0 : ℝ) ≤ 32 * (Mμ * CwB + Cμ * MwB) + 96 * Mμ * Cμ + 3 * Cμ by positivity])
        hη_nn hB.le (spWBase 1)
    · have h := smallPert_sub (spWBase 2) (smallPert_smul (3 : ℝ) spMu)
      refine smallPert_mono ?_ ?_ hη_nn hB.le h
      · rw [hMw, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
        linarith [show (0 : ℝ) ≤ 32 * Mμ * MwB + 48 * Mμ ^ 2 by positivity]
      · rw [hCw, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
        linarith [show (0 : ℝ) ≤ 32 * (Mμ * CwB + Cμ * MwB) + 96 * Mμ * Cμ by positivity]
    · exact smallPert_mono (by rw [hMw, abs_one]; linarith [show (0 : ℝ) ≤ MwB + 32 * Mμ * MwB + 48 * Mμ ^ 2 + 3 * Mμ by positivity])
        hCw_nn hη_nn hB.le (smallPert_const hB.le N 1)
  -- 3. Ah, bsderiv Ah, M4, K, Kinv
  have spAh : ∀ i, SmallPert MAh CAh η B N (ckAh init i) := fun i => by
    rw [hMAh, hCAh]
    exact smallPert_add (spAt i) (smallPert_mul hMμ_nn hMv_nn hCμ_nn (by norm_num) hη_nn hB.le spMu (spBh i))
  have spAhs : ∀ i, SmallPert MAh CAh η B N (bsderiv (ckAh init i)) := fun i => by
    rw [bsderiv_ckAh, hMAh, hCAh]
    exact smallPert_add (spAts i) (smallPert_mul hMμ_nn hMv_nn hCμ_nn (by norm_num) hη_nn hB.le spMu (spBhs i))
  have spBh_A : ∀ i, SmallPert MAh CAh η B N (ckBh init i) := fun i =>
    smallPert_mono hMv_le_MAh (by rw [hCAh]; linarith [show (0 : ℝ) ≤ 16 * (Mμ * 3 + Cμ * Mv) by positivity])
      hη_nn hB.le (spBh i)
  have spBhs_A : ∀ i, SmallPert MAh CAh η B N (bsderiv (ckBh init i)) := fun i =>
    smallPert_mono hMv_le_MAh (by rw [hCAh]; linarith [show (0 : ℝ) ≤ 16 * (Mμ * 3 + Cμ * Mv) by positivity])
      hη_nn hB.le (spBhs i)
  have spM4 : ∀ r c, SmallPert MM4 CM4 η B N (ckM4 init r c) := by
    intro r c; fin_cases r
    · exact smallPert_mono
        (by rw [hMM4]; have : 16 * MAh * MAh = 16 * MAh ^ 2 := by ring
            linarith [sq_nonneg MAh])
        (by rw [hCM4]; have : 16 * (MAh * CAh + CAh * MAh) = 32 * (MAh * CAh) := by ring
            linarith [mul_nonneg hMAh_nn hCAh_nn])
        hη_nn hB.le (smallPert_mul hMAh_nn hMAh_nn hCAh_nn hCAh_nn hη_nn hB.le (spBh_A c) (spBh_A c))
    · exact smallPert_mono
        (by rw [hMM4]; have : 16 * MAh * MAh = 16 * MAh ^ 2 := by ring
            linarith [sq_nonneg MAh])
        (by rw [hCM4]; have : 16 * (MAh * CAh + CAh * MAh) = 32 * (MAh * CAh) := by ring
            linarith [mul_nonneg hMAh_nn hCAh_nn])
        hη_nn hB.le (smallPert_mul hMAh_nn hMAh_nn hCAh_nn hCAh_nn hη_nn hB.le (spBh_A c) (spBhs_A c))
    · have h := smallPert_smul (2 : ℝ) (smallPert_mul hMAh_nn hMAh_nn hCAh_nn hCAh_nn
        hη_nn hB.le (spAh c) (spBh_A c))
      refine smallPert_mono ?_ ?_ hη_nn hB.le h
      · rw [hMM4, abs_of_pos two_pos]
        have : 2 * (16 * MAh * MAh) = 32 * MAh ^ 2 := by ring
        linarith [sq_nonneg MAh]
      · rw [hCM4, abs_of_pos two_pos]
        have : 2 * (16 * (MAh * CAh + CAh * MAh)) = 64 * (MAh * CAh) := by ring
        linarith [mul_nonneg hMAh_nn hCAh_nn]
    · have h := smallPert_smul (3 : ℝ) (smallPert_mul hMAh_nn hMAh_nn hCAh_nn hCAh_nn
        hη_nn hB.le (spAh c) (spAh c))
      refine smallPert_mono ?_ ?_ hη_nn hB.le h
      · rw [hMM4, abs_of_pos (by norm_num : (0 : ℝ) < 3)]; exact le_of_eq (by ring)
      · rw [hCM4, abs_of_pos (by norm_num : (0 : ℝ) < 3)]; exact le_of_eq (by ring)
  have spK : ∀ r c, SmallPert MK CK η B N (ckK init r c) := by
    intro r c; fin_cases r
    · exact smallPert_mono (by rw [hMK]; linarith [show (0 : ℝ) ≤ 64 * Mw * MM4 by positivity])
        (by rw [hCK]; linarith [show (0 : ℝ) ≤ 64 * (Mw * CM4 + Cw * MM4) by positivity])
        hη_nn hB.le (spM4 0 c)
    · exact smallPert_mono (by rw [hMK]; linarith [show (0 : ℝ) ≤ 64 * Mw * MM4 by positivity])
        (by rw [hCK]; linarith [show (0 : ℝ) ≤ 64 * (Mw * CM4 + Cw * MM4) by positivity])
        hη_nn hB.le (spM4 1 c)
    · exact smallPert_mono (by rw [hMK]; linarith [show (0 : ℝ) ≤ 64 * Mw * MM4 by positivity])
        (by rw [hCK]; linarith [show (0 : ℝ) ≤ 64 * (Mw * CM4 + Cw * MM4) by positivity])
        hη_nn hB.le (spM4 2 c)
    · have hs := smallPert_sshift (smallPert_sum hB.le Finset.univ
        (fun _ => 16 * Mw * MM4) (fun _ => 16 * (Mw * CM4 + Cw * MM4))
        (fun m => ckW init m ⊛ ckM4 init m c)
        (fun m _ => smallPert_mul hMw_nn hMM4_nn hCw_nn hCM4_nn hη_nn hB.le (spW m) (spM4 m c)))
      refine smallPert_mono ?_ ?_ hη_nn hB.le hs
      · rw [hMK]; simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
        have : (4 : ℝ) * (16 * Mw * MM4) = 64 * Mw * MM4 := by ring
        linarith
      · rw [hCK]; simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
        have : (4 : ℝ) * (16 * (Mw * CM4 + Cw * MM4)) = 64 * (Mw * CM4 + Cw * MM4) := by ring
        linarith
    · have hc : |(if c = 2 then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> norm_num
      exact smallPert_mono (by rw [hMK]; linarith [show (0 : ℝ) ≤ MM4 + 64 * Mw * MM4 by positivity])
        hCK_nn hη_nn hB.le (smallPert_const hB.le N _)
  have bKinv : ∀ r c, Bound2 (2 * LK0) B N (ckKinv init r c) := by
    rw [ckKinv_eq_bmatInvBi]
    exact bound2_bmatInv hLK0_nn (mul_nonneg hCK_nn hη_nn) hB.le init.K0inv_mem hK0_b
      (fun r c => (spK r c).2) (by simpa using hη_K)
  exact ⟨fun i => (spAh i).1, fun i => (spAhs i).1, fun i => (spBh i).1, fun i => (spBhs i).1,
    spqs.1, spMu.1, fun m => (spW m).1, fun r c => (spM4 r c).1, bKinv⟩

/-- One Banach-scale closure step: given `Bound3 A B N` on all 11 perturbations with
`A / B ≤ η0` (where `η0 > 0` and `Crhs ≥ 0` depend only on `init`), all 11 RHSs have
`Bound2 Crhs B N` and `ckAh`, `ckBh` have `Bound2 Cah B N`. -/
lemma ck_banach_step_constants (init : InitData) :
    ∃ (η0 Crhs Cah : ℝ), 0 < η0 ∧ 0 ≤ Crhs ∧ 0 ≤ Cah ∧
      ∀ (A B : ℝ) (N : ℕ), 0 ≤ A → 0 < B → A / B ≤ η0 →
        (∀ i, Bound3 A B N (btail (ckAt init i))) →
        (∀ i, Bound3 A B N (btail (ckBh init i))) →
        Bound3 A B N (btail (ckq init)) →
        (∀ i, Bound2 Crhs B N (ckAtx init i)) ∧
        (∀ i, Bound2 Crhs B N (ckBhx init i)) ∧
        Bound2 Crhs B N (ckqx init) ∧
        (∀ i, Bound2 Cah B N (ckAh init i)) ∧
        (∀ i, Bound2 Cah B N (ckBh init i)) := by
  obtain ⟨η0, Mv, Mμ, Mw, MAh, MM4, LK0, hη0_pos, hMv_nn, hMμ_nn, hMw_nn, hMAh_nn, hMM4_nn,
    hLK0_nn, hMv_le_MAh, hstate⟩ := ck_banach_state_bounds init
  have hR0_nn : 0 ≤ R0 := by unfold R0; norm_num
  obtain ⟨MBhx, hMBhx, hMBhx_nn⟩ := exists_eq_nonneg
    (show 0 ≤ MAh + 16 * (16 * R0 * R0) * MAh + (1 / 3) * (16 * R0 * MAh) by positivity)
  obtain ⟨M1s2, hM1s2, hM1s2_nn⟩ := exists_eq_nonneg (show 0 ≤ 1 + 16 * R0 * R0 by positivity)
  obtain ⟨MR0, hMR0, hMR0_nn⟩ := exists_eq_nonneg (show 0 ≤ 2 * (5 * 256 * MAh * Mv * MBhx) by positivity)
  obtain ⟨MR1, hMR1, hMR1_nn⟩ := exists_eq_nonneg
    (show 0 ≤ 5 * 256 * MAh * MBhx * Mv +
       16 * M1s2 * (5 * 256 * MAh * MAh * Mv + 5 * 256 * MAh * MAh * Mv + (1 / 2) * Mv) +
       (5 / 3) * (16 * R0 * (5 * 256 * MAh * Mv * MAh)) by positivity)
  obtain ⟨MR2, hMR2, hMR2_nn⟩ := exists_eq_nonneg (show 0 ≤ 5 * 256 * MAh * MAh * MBhx by positivity)
  obtain ⟨MR, hMR, hMR_nn⟩ := exists_eq_nonneg (show 0 ≤ MR0 + MR1 + MR2 by positivity)
  obtain ⟨MRt, hMRt, hMRt_nn⟩ := exists_eq_nonneg
    (show 0 ≤ MR + 16 * Mμ * (5 * (16 * MM4 * MBhx)) by positivity)
  obtain ⟨MRd, hMRd, hMRd_nn⟩ := exists_eq_nonneg (show 0 ≤ MRt + 4 * (16 * Mw * MRt) by positivity)
  obtain ⟨MAtx, hMAtx, hMAtx_nn⟩ := exists_eq_nonneg (show 0 ≤ 5 * (16 * (2 * LK0) * MRd) by positivity)
  obtain ⟨Mqx, hMqx, hMqx_nn⟩ := exists_eq_nonneg
    (show 0 ≤ 2 * (5 * 256 * MAh * (MAtx + 16 * Mμ * MBhx) * Mv) + 2 * (5 * 256 * MAh * MAh * MBhx) by positivity)
  obtain ⟨Crhs, hCrhs, hCrhs_nn⟩ := exists_eq_nonneg (show 0 ≤ MAtx + MBhx + Mqx by positivity)
  refine ⟨η0, Crhs, MAh, hη0_pos, hCrhs_nn, hMAh_nn, fun A B N hA hB hAB hAt3 hBh3 hq3 => ?_⟩
  obtain ⟨bAh, bAhs, bBh, bBhs, bqs, bMu, bW, bM4, bKinv⟩ := hstate A B N hA hB hAB hAt3 hBh3 hq3
  have bSvar : Bound2 R0 B N bsvar := bound2_svar hB.le N
  have bSvar2 : Bound2 (16 * R0 * R0) B N (bsvar ⊛ bsvar) := bound2_mul hR0_nn hR0_nn hB.le bSvar bSvar
  have bBhx : ∀ i, Bound2 MBhx B N (ckBhx init i) := fun i => by
    change Bound2 MBhx B N (bLs (ckAh init i))
    rw [bLs_eq]
    have h1 := bound2_sub (bAhs i) (bound2_mul (by positivity) hMAh_nn hB.le bSvar2 (bAhs i))
    have h2 := bound2_smul (1 / 3 : ℝ) (bound2_mul hR0_nn hMAh_nn hB.le bSvar (bAh i))
    refine bound2_mono ?_ hB.le (bound2_add h1 h2)
    rw [hMBhx, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)]
  have bT_gen : ∀ {C₁ C₂ C₃ : ℝ} {u v w : Fin 5 → BiSeries},
      0 ≤ C₁ → 0 ≤ C₂ → 0 ≤ C₃ →
      (∀ i, Bound2 C₁ B N (u i)) → (∀ i, Bound2 C₂ B N (v i)) → (∀ i, Bound2 C₃ B N (w i)) →
      Bound2 (5 * 256 * C₁ * C₂ * C₃) B N (bT u v w) := by
    intro C₁ C₂ C₃ u v w h1 h2 h3 hu hv hw
    have hs := bound2_sum hB.le Finset.univ (fun _ => 16 * (16 * C₁ * C₂) * C₃)
      (fun i => (u i ⊛ v i) ⊛ w i)
      (fun i _ => bound2_mul (by positivity) h3 hB.le (bound2_mul h1 h2 hB.le (hu i) (hv i)) (hw i))
    refine bound2_mono ?_ hB.le hs
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    exact le_of_eq (by ring)
  have bR : ∀ r, Bound2 MR B N (ckR init r) := by
    intro r; fin_cases r
    · have h := bound2_smul (-2 : ℝ) (bT_gen hMAh_nn hMv_nn hMBhx_nn bAh bBh bBhx)
      refine bound2_mono ?_ hB.le h
      rw [hMR, hMR0, abs_neg, abs_of_pos two_pos]; linarith
    · have h1 := bound2_neg (bT_gen hMAh_nn hMBhx_nn hMv_nn bAh bBhx bBhs)
      have h1s2 : Bound2 M1s2 B N (bconst 1 - bsvar ⊛ bsvar) := by
        rw [hM1s2]; have h := bound2_sub (bound2_const hB.le N 1) bSvar2; simpa [abs_one] using h
      have h2in := bound2_add
        (bound2_add
          (bT_gen hMAh_nn hMAh_nn hMv_nn bAhs bAhs bBh)
          (bT_gen hMAh_nn hMAh_nn hMv_nn bAh bAhs bBhs))
        (bound2_smul (1 / 2 : ℝ) bqs)
      have h2 := bound2_mul hM1s2_nn (by positivity) hB.le h1s2 h2in
      have h3 := bound2_smul (5 / 3 : ℝ) (bound2_mul hR0_nn (by positivity) hB.le bSvar
        (bT_gen hMAh_nn hMv_nn hMAh_nn bAh bBh bAhs))
      have hall := bound2_add (bound2_add h1 h2) h3
      refine bound2_mono ?_ hB.le hall
      rw [hMR, hMR1, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
        abs_of_pos (by norm_num : (0 : ℝ) < 5 / 3)]
      linarith
    · have h := bound2_neg (bT_gen hMAh_nn hMAh_nn hMBhx_nn bAh bAh bBhx)
      refine bound2_mono ?_ hB.le h
      rw [hMR, hMR2]; linarith
    · exact bound2_zero hMR_nn hB.le N
  have bRt : ∀ r, Bound2 MRt B N (ckRtilde init r) := fun r => by
    have hsum := bound2_sum hB.le Finset.univ (fun _ => 16 * MM4 * MBhx)
      (fun c => ckM4 init r c ⊛ ckBhx init c)
      (fun c _ => bound2_mul hMM4_nn hMBhx_nn hB.le (bM4 r c) (bBhx c))
    have hsum' : Bound2 (5 * (16 * MM4 * MBhx)) B N (∑ c : Fin 5, ckM4 init r c ⊛ ckBhx init c) := by
      simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin] using hsum
    rw [hMRt]
    exact bound2_sub (bR r) (bound2_mul hMμ_nn (by positivity) hB.le bMu hsum')
  have bRd : ∀ r, Bound2 MRd B N (ckRdiv init r) := by
    intro r; fin_cases r
    · exact bound2_mono (by rw [hMRd]; exact le_add_of_nonneg_right (by positivity)) hB.le (bRt 0)
    · exact bound2_mono (by rw [hMRd]; exact le_add_of_nonneg_right (by positivity)) hB.le (bRt 1)
    · exact bound2_mono (by rw [hMRd]; exact le_add_of_nonneg_right (by positivity)) hB.le (bRt 2)
    · have hs := bound2_sshift (bound2_sum hB.le Finset.univ (fun _ => 16 * Mw * MRt)
        (fun m => ckW init m ⊛ ckRtilde init m)
        (fun m _ => bound2_mul hMw_nn hMRt_nn hB.le (bW m) (bRt m)))
      refine bound2_mono ?_ hB.le hs
      rw [hMRd]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
      exact le_add_of_nonneg_left hMRt_nn
    · exact bound2_zero hMRd_nn hB.le N
  have bAtx : ∀ i, Bound2 MAtx B N (ckAtx init i) := fun i => by
    change Bound2 MAtx B N (∑ c : Fin 5, ckKinv init i c ⊛ ckRdiv init c)
    have hs := bound2_sum hB.le Finset.univ (fun _ => 16 * (2 * LK0) * MRd)
      (fun c => ckKinv init i c ⊛ ckRdiv init c)
      (fun c _ => bound2_mul (by positivity) hMRd_nn hB.le (bKinv i c) (bRd c))
    rw [hMAtx]
    simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin] using hs
  have bqx : Bound2 Mqx B N (ckqx init) := by
    have hcomb : ∀ i, Bound2 (MAtx + 16 * Mμ * MBhx) B N (ckAtx init i + ckMu init ⊛ ckBhx init i) :=
      fun i => bound2_add (bAtx i) (bound2_mul hMμ_nn hMBhx_nn hB.le bMu (bBhx i))
    have h1 := bound2_smul (2 : ℝ) (bT_gen hMAh_nn (by positivity) hMv_nn bAh hcomb bBhs)
    have h2 := bound2_smul (2 : ℝ) (bT_gen hMAh_nn hMAh_nn hMBhx_nn bAh bAhs bBhx)
    refine bound2_mono ?_ hB.le (bound2_sub h1 h2)
    rw [hMqx, abs_of_pos two_pos]
  refine ⟨fun i => bound2_mono (by rw [hCrhs]; linarith) hB.le (bAtx i),
    fun i => bound2_mono (by rw [hCrhs]; linarith) hB.le (bBhx i),
    bound2_mono (by rw [hCrhs]; linarith) hB.le bqx,
    bAh, fun i => bound2_mono hMv_le_MAh hB.le (bBh i)⟩

theorem ck_convergence (init : InitData) :
    ∃ ε > 0, (∀ i, GeoBound (ckAh init i) ((r0 + R0) / 2) ε) ∧
      (∀ i, GeoBound (ckBh init i) ((r0 + R0) / 2) ε) := by
  obtain ⟨η0, Crhs, Cah, hη0_pos, hCrhs_nn, hCah_nn, hstep⟩ := ck_banach_step_constants init
  let A : ℝ := 8 * Crhs
  let B : ℝ := max 1 (A / η0)
  have hA_nn : 0 ≤ A := by positivity
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hAB : A / B ≤ η0 := by
    have h1 : A / η0 ≤ B := le_max_right _ _
    rw [div_le_iff₀ hB_pos]
    calc A = (A / η0) * η0 := (div_mul_cancel₀ A hη0_pos.ne').symm
      _ ≤ B * η0 := mul_le_mul_of_nonneg_right h1 hη0_pos.le
      _ = η0 * B := mul_comm B η0
  have hind : ∀ N : ℕ,
      (∀ i, Bound3 A B N (btail (ckAt init i))) ∧
      (∀ i, Bound3 A B N (btail (ckBh init i))) ∧
      Bound3 A B N (btail (ckq init)) := by
    intro N
    induction N with
    | zero =>
      refine ⟨fun i => ⟨btail_zero_apply _, fun _ h1 h0 => by omega⟩,
        fun i => ⟨btail_zero_apply _, fun _ h1 h0 => by omega⟩,
        ⟨btail_zero_apply _, fun _ h1 h0 => by omega⟩⟩
    | succ N ih =>
      obtain ⟨hAt3, hBh3, hq3⟩ := ih
      obtain ⟨hAtx, hBhx, hqx, _, _⟩ := hstep A B N hA_nn hB_pos hAB hAt3 hBh3 hq3
      refine ⟨fun i => bound3_integrate hCrhs_nn hB_pos (btail_zero_apply _)
          (fun n _ => by rw [btail_succ_apply]; exact (ck_step_eqs init n).1 i) (hAtx i),
        fun i => bound3_integrate hCrhs_nn hB_pos (btail_zero_apply _)
          (fun n _ => by rw [btail_succ_apply]; exact (ck_step_eqs init n).2.1 i) (hBhx i),
        bound3_integrate hCrhs_nn hB_pos (btail_zero_apply _)
          (fun n _ => by rw [btail_succ_apply]; exact (ck_step_eqs init n).2.2.1) hqx⟩
  have hAh_b2 : ∀ i N, Bound2 Cah B N (ckAh init i) := fun i N =>
    (hstep A B N hA_nn hB_pos hAB (hind N).1 (hind N).2.1 (hind N).2.2).2.2.2.1 i
  have hBh_b2 : ∀ i N, Bound2 Cah B N (ckBh init i) := fun i N =>
    (hstep A B N hA_nn hB_pos hAB (hind N).1 (hind N).2.1 (hind N).2.2).2.2.2.2 i
  let ε := (R0 - (r0 + R0) / 2) / B
  have hε_pos : 0 < ε := div_pos (by unfold r0 R0; norm_num) hB_pos
  exact ⟨ε, hε_pos,
    fun i => geoBound_of_bound2 hCah_nn hB_pos (hAh_b2 i),
    fun i => geoBound_of_bound2 hCah_nn hB_pos (hBh_b2 i)⟩

/-! ### Part E: Six-constraint algebraic preservation (`mod x^(N+1)` induction) -/

def EqMod (N : ℕ) (f g : BiSeries) : Prop := ∀ n ≤ N, f n = g n

lemma eqMod_refl (N : ℕ) (f : BiSeries) : EqMod N f f := fun _ _ => rfl

lemma eqMod_symm {N : ℕ} {f g : BiSeries} (h : EqMod N f g) : EqMod N g f :=
  fun n hn => (h n hn).symm

lemma eqMod_trans {N : ℕ} {f g h : BiSeries} (h1 : EqMod N f g) (h2 : EqMod N g h) :
    EqMod N f h := fun n hn => (h1 n hn).trans (h2 n hn)

lemma eqMod_add {N : ℕ} {f₁ f₂ g₁ g₂ : BiSeries}
    (hf : EqMod N f₁ f₂) (hg : EqMod N g₁ g₂) : EqMod N (f₁ + g₁) (f₂ + g₂) :=
  fun n hn => by simp only [Pi.add_apply, hf n hn, hg n hn]

lemma eqMod_sub {N : ℕ} {f₁ f₂ g₁ g₂ : BiSeries}
    (hf : EqMod N f₁ f₂) (hg : EqMod N g₁ g₂) : EqMod N (f₁ - g₁) (f₂ - g₂) :=
  fun n hn => by simp only [Pi.sub_apply, hf n hn, hg n hn]

lemma eqMod_neg {N : ℕ} {f g : BiSeries} (hf : EqMod N f g) : EqMod N (-f) (-g) :=
  fun n hn => by simp only [Pi.neg_apply, hf n hn]

lemma eqMod_smul {N : ℕ} (c : ℝ) {f g : BiSeries} (hf : EqMod N f g) :
    EqMod N (c • f) (c • g) :=
  fun n hn => by simp only [Pi.smul_apply, hf n hn]

lemma eqMod_sum {ι : Type*} {N : ℕ} (s : Finset ι) {f g : ι → BiSeries}
    (h : ∀ i ∈ s, EqMod N (f i) (g i)) : EqMod N (∑ i ∈ s, f i) (∑ i ∈ s, g i) :=
  fun n hn => by
    simp only [Finset.sum_apply]
    exact Finset.sum_congr rfl fun i hi => h i hi n hn

lemma eqMod_bmul {N : ℕ} {f₁ f₂ g₁ g₂ : BiSeries}
    (hf : EqMod N f₁ f₂) (hg : EqMod N g₁ g₂) : EqMod N (f₁ ⊛ g₁) (f₂ ⊛ g₂) :=
  bmul_eq_of_eq_le hf hg

lemma bsderiv_zero : bsderiv (0 : BiSeries) = 0 := by
  funext n k; simp [bsderiv, sderiv]

lemma bsev0_zero : bsev0 (0 : BiSeries) = 0 := by
  funext n k; simp [bsev0, sconst]

lemma eqMod_bsderiv {N : ℕ} {f g : BiSeries} (hf : EqMod N f g) :
    EqMod N (bsderiv f) (bsderiv g) :=
  fun n hn => congr_arg sderiv (hf n hn)

lemma eqMod_bsderiv_zero {N : ℕ} {f : BiSeries} (hf : EqMod N f 0) :
    EqMod N (bsderiv f) 0 := by
  rw [← bsderiv_zero]; exact eqMod_bsderiv hf

lemma eqMod_bsev0 {N : ℕ} {f g : BiSeries} (hf : EqMod N f g) :
    EqMod N (bsev0 f) (bsev0 g) :=
  fun n hn => by simp only [bsev0, hf n hn]

lemma eqMod_bsev0_zero {N : ℕ} {f : BiSeries} (hf : EqMod N f 0) :
    EqMod N (bsev0 f) 0 := by
  rw [← bsev0_zero]; exact eqMod_bsev0 hf

lemma eqMod_add_zero {N : ℕ} {f g : BiSeries} (hf : EqMod N f 0) (hg : EqMod N g 0) :
    EqMod N (f + g) 0 := fun n hn => by simp [hf n hn, hg n hn]

lemma eqMod_bT {N : ℕ} {u₁ u₂ v₁ v₂ w₁ w₂ : Fin 5 → BiSeries}
    (hu : ∀ i, EqMod N (u₁ i) (u₂ i)) (hv : ∀ i, EqMod N (v₁ i) (v₂ i))
    (hw : ∀ i, EqMod N (w₁ i) (w₂ i)) : EqMod N (bT u₁ v₁ w₁) (bT u₂ v₂ w₂) :=
  bT_eq_of_eq_le hu hv hw

lemma eqMod_of_sub_eq_zero {N : ℕ} {f g : BiSeries} (h : EqMod N (f - g) 0) : EqMod N f g :=
  fun n hn => sub_eq_zero.mp (h n hn)

lemma eqMod_sub_eq_zero_of {N : ℕ} {f g : BiSeries} (h : EqMod N f g) : EqMod N (f - g) 0 :=
  fun n hn => by simp [h n hn]

/-- The 5×5 matrix stacking `M3_0`, `Bh0(0)`, and `At0(0)` is injective. -/
lemma N0_inj (init : InitData) (u : Fin 5 → ℝ)
    (hM3 : buildM3_0 init.At0 init.Bh0 *ᵥ u = 0)
    (hBh : ∑ c : Fin 5, init.Bh0 c 0 * u c = 0)
    (hAt : ∑ c : Fin 5, init.At0 c 0 * u c = 0) : u = 0 := by
  let M3 : Matrix (Fin 3) (Fin 5) ℝ := buildM3_0 init.At0 init.Bh0
  let a : Fin 5 → ℝ := fun c => init.At0 c 0
  let b : Fin 5 → ℝ := fun c => init.Bh0 c 0
  have hM3_surj : Function.Surjective M3.mulVecLin := by
    intro y
    refine ⟨M3.transpose *ᵥ (init.G0inv *ᵥ y), ?_⟩
    change M3 *ᵥ (M3.transpose *ᵥ (init.G0inv *ᵥ y)) = y
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    have h1 : M3 * M3.transpose * init.G0inv = 1 := init.mul_G0inv
    rw [h1, Matrix.one_mulVec]
  have hrange : LinearMap.range M3.mulVecLin = ⊤ :=
    LinearMap.range_eq_top.mpr hM3_surj
  have hker_rank : Module.finrank ℝ (LinearMap.ker M3.mulVecLin) = 2 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker M3.mulVecLin
    rw [hrange, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at hrn
    omega
  have hb_ker : b ∈ LinearMap.ker M3.mulVecLin := by
    rw [LinearMap.mem_ker]
    change M3 *ᵥ b = 0
    ext r; fin_cases r
    · have h4 := congr_fun init.I4_0 0
      simp only [sP, Finset.sum_apply, smul_apply_zero, Pi.zero_apply] at h4
      simpa [M3, b, buildM3_0, Matrix.mulVec, dotProduct, sq, mul_assoc] using h4
    · have h4' := congr_fun (sderiv_sP init.Bh0) 0
      rw [init.I4_0] at h4'
      simp only [sderiv_apply_zero, Pi.zero_apply, Pi.smul_apply, smul_eq_mul, sT, Finset.sum_apply,
        smul_apply_zero] at h4'
      have h0 : ∑ c : Fin 5, init.Bh0 c 0 * init.Bh0 c 0 * sderiv (init.Bh0 c) 0 = 0 := by
        simp only [sderiv_apply_zero]; linarith
      simpa [M3, b, buildM3_0, Matrix.mulVec, dotProduct, mul_assoc, mul_left_comm, mul_comm] using h0
    · have h3 := congr_fun init.I3_0 0
      simp only [sT, Finset.sum_apply, smul_apply_zero, Pi.zero_apply] at h3
      have h0 : ∑ c : Fin 5, 2 * init.At0 c 0 * init.Bh0 c 0 * init.Bh0 c 0 = 0 := by
        have : ∑ c : Fin 5, 2 * init.At0 c 0 * init.Bh0 c 0 * init.Bh0 c 0 =
            2 * ∑ c : Fin 5, init.At0 c 0 * init.Bh0 c 0 * init.Bh0 c 0 := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro c _; ring
        rw [this, h3, mul_zero]
      simpa [M3, b, buildM3_0, Matrix.mulVec, dotProduct] using h0
  have ha_ker : a ∈ LinearMap.ker M3.mulVecLin := by
    rw [LinearMap.mem_ker]
    change M3 *ᵥ a = 0
    ext r; fin_cases r
    · have h3 := congr_fun init.I3_0 0
      simp only [sT, Finset.sum_apply, smul_apply_zero, Pi.zero_apply] at h3
      simpa [M3, a, buildM3_0, Matrix.mulVec, dotProduct, sq, mul_assoc, mul_left_comm, mul_comm] using h3
    · have h5 := congr_fun init.I5_0 0
      simp only [sT, Finset.sum_apply, smul_apply_zero, Pi.zero_apply] at h5
      simpa [M3, a, buildM3_0, Matrix.mulVec, dotProduct, mul_assoc, mul_left_comm, mul_comm] using h5
    · have h2 := congr_fun init.I2_0 0
      simp only [sT, Finset.sum_apply, smul_apply_zero, Pi.zero_apply] at h2
      have h0 : ∑ c : Fin 5, 2 * init.At0 c 0 * init.Bh0 c 0 * init.At0 c 0 = 0 := by
        have : ∑ c : Fin 5, 2 * init.At0 c 0 * init.Bh0 c 0 * init.At0 c 0 =
            2 * ∑ c : Fin 5, init.At0 c 0 * init.At0 c 0 * init.Bh0 c 0 := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro c _; ring
        rw [this, h2, mul_zero]
      simpa [M3, a, buildM3_0, Matrix.mulVec, dotProduct] using h0
  -- `a` and `b` are linearly independent because `M3` has full row rank 3
  have hlin : ∀ α β : ℝ, α • a + β • b = 0 → α = 0 ∧ β = 0 := by
    intro α β hαβ
    by_cases hα : α = 0
    · refine ⟨hα, ?_⟩
      by_contra hβ
      have hb0 : ∀ c : Fin 5, b c = 0 := fun c => by
        have hc := congr_fun hαβ c
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hα, zero_mul,
          zero_add] at hc
        exact (mul_eq_zero.mp hc).resolve_left hβ
      have hG00 : buildG0 init.At0 init.Bh0 *ᵥ ![1, 0, 0] = 0 := by
        ext r
        simp only [buildG0, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
          Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, mul_one, mul_zero, add_zero, Pi.zero_apply]
        apply Finset.sum_eq_zero; intro c _
        have : buildM3_0 init.At0 init.Bh0 0 c = 0 := by
          have hbc : init.Bh0 c 0 = 0 := hb0 c
          simp [buildM3_0, hbc]
        simp [this]
      have hv0 : (![1, 0, 0] : Fin 3 → ℝ) = 0 := by
        have := congr_arg (init.G0inv *ᵥ ·) hG00
        rw [Matrix.mulVec_mulVec, init.G0inv_mul, Matrix.one_mulVec, Matrix.mulVec_zero] at this
        exact this
      have h10 : (1 : ℝ) = 0 := congr_fun hv0 0
      norm_num at h10
    · exfalso
      have hrel : ∀ c : Fin 5, a c = -(β / α) * b c := fun c => by
        have hc := congr_fun hαβ c
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hc
        field_simp [hα]; linarith
      let v : Fin 3 → ℝ := ![2 * (β / α), 0, 1]
      have hMt : M3.transpose *ᵥ v = 0 := by
        ext c
        simp only [M3, v, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_three,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
          Matrix.tail_cons, buildM3_0, Matrix.of_apply, mul_zero, add_zero, mul_one, Pi.zero_apply]
        have hrc := hrel c
        simp only [a, b] at hrc
        rw [hrc]; ring
      have hGv : buildG0 init.At0 init.Bh0 *ᵥ v = 0 := by
        change (M3 * M3.transpose) *ᵥ v = 0
        rw [← Matrix.mulVec_mulVec, hMt, Matrix.mulVec_zero]
      have hv0 : v = 0 := by
        have := congr_arg (init.G0inv *ᵥ ·) hGv
        rw [Matrix.mulVec_mulVec, init.G0inv_mul, Matrix.one_mulVec, Matrix.mulVec_zero] at this
        exact this
      have h10 : (1 : ℝ) = 0 := congr_fun hv0 2
      norm_num at h10
  -- Map `Fin 2 → ℝ` onto `ker M3.mulVecLin`
  let φ : (Fin 2 → ℝ) →ₗ[ℝ] LinearMap.ker M3.mulVecLin :=
    { toFun := fun p => ⟨p 0 • a + p 1 • b,
        Submodule.add_mem _ (Submodule.smul_mem _ _ ha_ker) (Submodule.smul_mem _ _ hb_ker)⟩
      map_add' := fun p q => by
        ext c; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Submodule.coe_add]; ring
      map_smul' := fun r p => by
        ext c; simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, RingHom.id_apply,
          Submodule.coe_smul_of_tower]; ring }
  have hφ_inj : Function.Injective φ := by
    intro p q hpq
    have hsub : (p 0 - q 0) • a + (p 1 - q 1) • b = 0 := by
      have hval : p 0 • a + p 1 • b = q 0 • a + q 1 • b := congr_arg Subtype.val hpq
      ext c; have hc := congr_fun hval c; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Pi.zero_apply] at hc ⊢; linarith
    have ⟨h0, h1⟩ := hlin (p 0 - q 0) (p 1 - q 1) hsub
    ext i; fin_cases i
    · exact sub_eq_zero.mp h0
    · exact sub_eq_zero.mp h1
  have hφ_surj : Function.Surjective φ := by
    have hdim : Module.finrank ℝ (Fin 2 → ℝ) = Module.finrank ℝ (LinearMap.ker M3.mulVecLin) := by
      rw [Module.finrank_fin_fun, hker_rank]
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hφ_inj
  have hu_ker : u ∈ LinearMap.ker M3.mulVecLin := hM3
  obtain ⟨p, hp⟩ := hφ_surj ⟨u, hu_ker⟩
  have hu_eq : u = p 0 • a + p 1 • b := (congr_arg Subtype.val hp).symm
  have hsq : ∑ c : Fin 5, (u c) ^ 2 = 0 := by
    have hexp : ∑ c : Fin 5, (u c) ^ 2 =
        p 0 * (∑ c : Fin 5, a c * u c) + p 1 * (∑ c : Fin 5, b c * u c) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro c _
      have hc := congr_fun hu_eq c
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hc
      conv_lhs => rw [sq]; arg 1; rw [hc]
      ring
    rw [hexp, hAt, hBh]; ring
  ext c
  have hle := Finset.single_le_sum (f := fun j => (u j) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ c)
  have h0 : (u c) ^ 2 = 0 := by nlinarith [sq_nonneg (u c)]
  exact sq_eq_zero_iff.mp h0

def ckI1 (init : InitData) : BiSeries := bP (ckAh init) - bsvar
def ckI2 (init : InitData) : BiSeries := bT (ckAh init) (ckAh init) (ckBh init)
def ckI3 (init : InitData) : BiSeries := bT (ckAh init) (ckBh init) (ckBh init)
def ckI4 (init : InitData) : BiSeries := bP (ckBh init)
def ckI5 (init : InitData) : BiSeries := bT (ckAh init) (ckBh init) (fun i => bsderiv (ckBh init i))
def ckI6 (init : InitData) : BiSeries := ckq init - bT (ckAh init) (ckAh init) (fun i => bsderiv (ckBh init i))

lemma ckI_base_zero (init : InitData) :
    ckI1 init 0 = 0 ∧ ckI2 init 0 = 0 ∧ ckI3 init 0 = 0 ∧
    ckI4 init 0 = 0 ∧ ckI5 init 0 = 0 ∧ ckI6 init 0 = 0 := by
  let μ0 := buildMu0 init.At0 init.Bh0 init.q0 (buildWBase0 init.At0 init.Bh0 init.G0inv)
  let Ah0 : Fin 5 → Series := fun i => init.At0 i + μ0 • init.Bh0 i
  have hAh0 : ∀ i, ckAh init i 0 = Ah0 i := fun i => ckAh_zero init i
  have hBh0 : ∀ i, ckBh init i 0 = init.Bh0 i := fun i => ckBh_zero init i
  have hP_eval : ∀ u : Fin 5 → BiSeries, bP u 0 = sP (fun i => u i 0) := fun u => by
    simp [bP, sP, bmul_apply]
  have hT_eval : ∀ u v w : Fin 5 → BiSeries, bT u v w 0 = sT (fun i => u i 0) (fun i => v i 0) (fun i => w i 0) :=
    fun u v w => by simp [bT, sT, bmul_apply]
  have hBBBp : sT init.Bh0 init.Bh0 (fun i => sderiv (init.Bh0 i)) = 0 := by
    have h := sderiv_sP init.Bh0
    rw [init.I4_0] at h
    funext k
    have hk := congr_fun h k
    simp only [sderiv, Pi.zero_apply, mul_zero, Pi.smul_apply, smul_eq_mul] at hk ⊢
    linarith
  have hI4 : sP init.Bh0 = 0 := init.I4_0
  have hI3 : sT Ah0 init.Bh0 init.Bh0 = 0 := by
    have hexp : sT Ah0 init.Bh0 init.Bh0 = sT init.At0 init.Bh0 init.Bh0 + μ0 • sP init.Bh0 := by
      unfold sT sP Ah0
      rw [Finset.smul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _
      simp only [add_smul, smul_const_left]
    rw [hexp, init.I3_0, hI4, _root_.smul_zero, add_zero]
  have hI2 : sT Ah0 Ah0 init.Bh0 = 0 := by
    have hexp : sT Ah0 Ah0 init.Bh0 =
        sT init.At0 init.At0 init.Bh0 + (2 * μ0) • sT init.At0 init.Bh0 init.Bh0 + (μ0 ^ 2) • sP init.Bh0 := by
      unfold sT sP Ah0
      simp only [Finset.smul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _
      funext k
      simp only [add_smul, smul_add, smul_const_left, smul_const_right, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, smul_comm (init.Bh0 i) (init.At0 i)]
      ring
    rw [hexp, init.I2_0, init.I3_0, hI4, _root_.smul_zero, _root_.smul_zero, add_zero, add_zero]
  have hI1 : sP Ah0 = svar := by
    have hexp : sP Ah0 =
        sP init.At0 + (3 * μ0) • sT init.At0 init.At0 init.Bh0 +
        (3 * μ0 ^ 2) • sT init.At0 init.Bh0 init.Bh0 + (μ0 ^ 3) • sP init.Bh0 := by
      unfold sP sT Ah0
      simp only [Finset.smul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _
      funext k
      simp only [add_smul, smul_add, smul_const_left, smul_const_right, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, smul_comm (init.Bh0 i) (init.At0 i), smul_assoc]
      have hcomm : init.Bh0 i ⋆ (init.At0 i ⋆ init.Bh0 i) = init.At0 i ⋆ (init.Bh0 i ⋆ init.Bh0 i) := by
        rw [← smul_assoc, smul_comm (init.Bh0 i) (init.At0 i), smul_assoc]
      rw [hcomm]; ring
    rw [hexp, init.I1_0, init.I2_0, init.I3_0, hI4, _root_.smul_zero, _root_.smul_zero,
        _root_.smul_zero, add_zero, add_zero, add_zero]
  have hI5 : sT Ah0 init.Bh0 (fun i => sderiv (init.Bh0 i)) = 0 := by
    have hexp : sT Ah0 init.Bh0 (fun i => sderiv (init.Bh0 i)) =
        sT init.At0 init.Bh0 (fun i => sderiv (init.Bh0 i)) +
        μ0 • sT init.Bh0 init.Bh0 (fun i => sderiv (init.Bh0 i)) := by
      unfold sT Ah0
      rw [Finset.smul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _
      simp only [add_smul, smul_const_left]
    rw [hexp, init.I5_0, hBBBp, _root_.smul_zero, add_zero]
  have hI6 : init.q0 = sT Ah0 Ah0 (fun i => sderiv (init.Bh0 i)) := by
    have hexp : sT Ah0 Ah0 (fun i => sderiv (init.Bh0 i)) =
        sT init.At0 init.At0 (fun i => sderiv (init.Bh0 i)) +
        (2 * μ0) • sT init.At0 init.Bh0 (fun i => sderiv (init.Bh0 i)) +
        (μ0 ^ 2) • sT init.Bh0 init.Bh0 (fun i => sderiv (init.Bh0 i)) := by
      unfold sT Ah0
      simp only [Finset.smul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _
      funext k
      simp only [add_smul, smul_add, smul_const_left, smul_const_right, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, smul_comm (init.Bh0 i) (init.At0 i)]
      ring
    rw [hexp, init.I5_0, hBBBp, _root_.smul_zero, _root_.smul_zero, add_zero, add_zero, init.I6_0]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · change bP (ckAh init) 0 - bsvar 0 = 0
    rw [hP_eval]; simp only [hAh0, bsvar, bconstS, ↓reduceIte, hI1, sub_self]
  · change bT (ckAh init) (ckAh init) (ckBh init) 0 = 0
    rw [hT_eval]; simp only [hAh0, hBh0, hI2]
  · change bT (ckAh init) (ckBh init) (ckBh init) 0 = 0
    rw [hT_eval]; simp only [hAh0, hBh0, hI3]
  · change bP (ckBh init) 0 = 0
    rw [hP_eval]; simp only [hBh0, hI4]
  · change bT (ckAh init) (ckBh init) (fun i => bsderiv (ckBh init i)) 0 = 0
    rw [hT_eval]; simp only [hAh0, bsderiv, hBh0, hI5]
  · change ckq init 0 - bT (ckAh init) (ckAh init) (fun i => bsderiv (ckBh init i)) 0 = 0
    rw [ckq_zero, hT_eval]; simp only [hAh0, bsderiv, hBh0, hI6, sub_self]

/-- Polynomial transfer of `I1..I6 = 0 mod x^(N+1)` from `ckAh` to `ckAt = ckAh - ckMu * ckBh`. -/
lemma ckI_At_of_Ah (init : InitData) {N : ℕ}
    (h1 : EqMod N (ckI1 init) 0) (h2 : EqMod N (ckI2 init) 0)
    (h3 : EqMod N (ckI3 init) 0) (h4 : EqMod N (ckI4 init) 0)
    (h5 : EqMod N (ckI5 init) 0) (h6 : EqMod N (ckI6 init) 0) :
    EqMod N (bP (ckAt init)) bsvar ∧
    EqMod N (bT (ckAt init) (ckAt init) (ckBh init)) 0 ∧
    EqMod N (bT (ckAt init) (ckBh init) (ckBh init)) 0 ∧
    EqMod N (bT (ckAt init) (ckBh init) (fun i => bsderiv (ckBh init i))) 0 ∧
    EqMod N (bT (ckAt init) (ckAt init) (fun i => bsderiv (ckBh init i))) (ckq init) := by
  let Ah := ckAh init; let At := ckAt init; let Bh := ckBh init; let μ := ckMu init
  have h2' : EqMod N (bT Ah Ah Bh) 0 := h2
  have h3' : EqMod N (bT Ah Bh Bh) 0 := h3
  have h4' : EqMod N (bP Bh) 0 := h4
  have h5' : EqMod N (bT Ah Bh (fun i => bsderiv (Bh i))) 0 := h5
  have hAt_eq : ∀ i, At i = Ah i - μ ⊛ Bh i := fun i => by
    change ckAt init i = ckAt init i + ckMu init ⊛ ckBh init i - ckMu init ⊛ ckBh init i
    abel
  have hBBBp : EqMod N (bT Bh Bh (fun i => bsderiv (Bh i))) 0 := by
    have h4d : EqMod N (bsderiv (bP Bh)) 0 := eqMod_bsderiv_zero h4'
    rw [bsderiv_bP] at h4d
    intro n hn
    have h := h4d n hn
    funext k
    have hk := congr_fun h k
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk ⊢
    linarith
  have hP_Ah : EqMod N (bP Ah) bsvar := eqMod_of_sub_eq_zero h1
  have hI3_At : EqMod N (bT At Bh Bh) 0 := by
    have hexp : bT At Bh Bh = bT Ah Bh Bh - μ ⊛ bP Bh := by
      unfold bT bP
      rw [bmul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro i _
      rw [hAt_eq i, sub_bmul, sub_bmul, bmul_assoc μ (Bh i) (Bh i), bmul_assoc μ]
    rw [hexp]
    intro n hn
    simp only [Pi.sub_apply, h3' n hn, bmul_eq_zero_of_right_le h4' n hn, sub_zero, Pi.zero_apply]
  have hI2_At : EqMod N (bT At At Bh) 0 := by
    have hexp : bT At At Bh = bT Ah Ah Bh - (2 : ℝ) • (μ ⊛ bT Ah Bh Bh) + (μ ⊛ μ) ⊛ bP Bh := by
      unfold bT bP
      simp only [bmul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _
      rw [hAt_eq i]
      have hring : ∀ x y z : BiSeries,
          ((x - z ⊛ y) ⊛ (x - z ⊛ y)) ⊛ y =
          (x ⊛ x) ⊛ y - (2 : ℝ) • (z ⊛ ((x ⊛ y) ⊛ y)) + (z ⊛ z) ⊛ ((y ⊛ y) ⊛ y) := by
        intro x y z
        have c1 : x ⊛ (z ⊛ y) = z ⊛ (x ⊛ y) := by rw [← bmul_assoc, bmul_comm x z, bmul_assoc]
        have c2 : (z ⊛ y) ⊛ x = z ⊛ (x ⊛ y) := by rw [bmul_comm, c1]
        have c3 : (z ⊛ y) ⊛ (z ⊛ y) = (z ⊛ z) ⊛ (y ⊛ y) := by
          rw [bmul_assoc, ← bmul_assoc y z y, bmul_comm y z, bmul_assoc z y y, ← bmul_assoc]
        have hsq : (x - z ⊛ y) ⊛ (x - z ⊛ y) = x ⊛ x - (2 : ℝ) • (z ⊛ (x ⊛ y)) + (z ⊛ z) ⊛ (y ⊛ y) := by
          rw [sub_bmul, bmul_sub, bmul_sub, c1, c2, c3]
          funext n k; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        rw [hsq, add_bmul, sub_bmul, bmul_const_left, bmul_assoc z (x ⊛ y) y, bmul_assoc (z ⊛ z) (y ⊛ y) y]
      exact hring (Ah i) (Bh i) μ
    rw [hexp]
    intro n hn
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, h2' n hn,
      bmul_eq_zero_of_right_le h3' n hn, bmul_eq_zero_of_right_le h4' n hn,
      _root_.smul_zero, sub_zero, add_zero, Pi.zero_apply]
  have hI1_At : EqMod N (bP At) bsvar := by
    have hexp : bP At = bP Ah - (3 : ℝ) • (μ ⊛ bT Ah Ah Bh) +
        (3 : ℝ) • ((μ ⊛ μ) ⊛ bT Ah Bh Bh) - ((μ ⊛ μ) ⊛ μ) ⊛ bP Bh := by
      unfold bP bT
      simp only [bmul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _
      rw [hAt_eq i]
      have hring : ∀ x y z : BiSeries,
          ((x - z ⊛ y) ⊛ (x - z ⊛ y)) ⊛ (x - z ⊛ y) =
          (x ⊛ x) ⊛ x - (3 : ℝ) • (z ⊛ ((x ⊛ x) ⊛ y)) +
          (3 : ℝ) • ((z ⊛ z) ⊛ ((x ⊛ y) ⊛ y)) - ((z ⊛ z) ⊛ z) ⊛ ((y ⊛ y) ⊛ y) := by
        intro x y z
        have c1 : (x ⊛ (z ⊛ y)) = z ⊛ (x ⊛ y) := by rw [← bmul_assoc, bmul_comm x z, bmul_assoc]
        have c2 : ((z ⊛ y) ⊛ x) = z ⊛ (x ⊛ y) := by rw [bmul_comm, c1]
        have c3 : ((z ⊛ y) ⊛ (z ⊛ y)) = (z ⊛ z) ⊛ (y ⊛ y) := by
          rw [bmul_assoc, ← bmul_assoc y z y, bmul_comm y z, bmul_assoc z y y, ← bmul_assoc]
        have hsq : (x - z ⊛ y) ⊛ (x - z ⊛ y) = x ⊛ x - (2 : ℝ) • (z ⊛ (x ⊛ y)) + (z ⊛ z) ⊛ (y ⊛ y) := by
          rw [sub_bmul, bmul_sub, bmul_sub, c1, c2, c3]
          funext n k; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        rw [hsq, bmul_sub, add_bmul, sub_bmul, add_bmul, sub_bmul]
        have d1 : (x ⊛ x) ⊛ (z ⊛ y) = z ⊛ ((x ⊛ x) ⊛ y) := by
          rw [← bmul_assoc, bmul_comm (x ⊛ x) z, bmul_assoc]
        have d2 : ((2 : ℝ) • (z ⊛ (x ⊛ y))) ⊛ x = (2 : ℝ) • (z ⊛ ((x ⊛ x) ⊛ y)) := by
          rw [bmul_const_left, bmul_assoc, bmul_assoc, bmul_comm y x, ← bmul_assoc x x y]
        have d3 : ((2 : ℝ) • (z ⊛ (x ⊛ y))) ⊛ (z ⊛ y) = (2 : ℝ) • ((z ⊛ z) ⊛ ((x ⊛ y) ⊛ y)) := by
          rw [bmul_const_left, bmul_assoc, ← bmul_assoc (x ⊛ y) z y, bmul_comm (x ⊛ y) z,
              bmul_assoc z (x ⊛ y) y, ← bmul_assoc]
        have d4 : ((z ⊛ z) ⊛ (y ⊛ y)) ⊛ x = (z ⊛ z) ⊛ ((x ⊛ y) ⊛ y) := by
          rw [bmul_assoc (z ⊛ z) (y ⊛ y) x, bmul_comm (y ⊛ y) x, ← bmul_assoc x y y]
        have d5 : ((z ⊛ z) ⊛ (y ⊛ y)) ⊛ (z ⊛ y) = ((z ⊛ z) ⊛ z) ⊛ ((y ⊛ y) ⊛ y) := by
          rw [bmul_assoc, ← bmul_assoc (y ⊛ y) z y, bmul_comm (y ⊛ y) z,
              bmul_assoc z (y ⊛ y) y, ← bmul_assoc]
        rw [d1, d2, d3, d4, d5]
        funext n k; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      exact hring (Ah i) (Bh i) μ
    rw [hexp]
    intro n hn
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, hP_Ah n hn,
      bmul_eq_zero_of_right_le h2' n hn, bmul_eq_zero_of_right_le h3' n hn,
      bmul_eq_zero_of_right_le h4' n hn, _root_.smul_zero, sub_zero, add_zero]
  have hI5_At : EqMod N (bT At Bh (fun i => bsderiv (Bh i))) 0 := by
    have hexp : bT At Bh (fun i => bsderiv (Bh i)) =
        bT Ah Bh (fun i => bsderiv (Bh i)) - μ ⊛ bT Bh Bh (fun i => bsderiv (Bh i)) := by
      unfold bT
      rw [bmul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro i _
      rw [hAt_eq i, sub_bmul, sub_bmul, bmul_assoc μ (Bh i) (Bh i), bmul_assoc μ]
    rw [hexp]
    intro n hn
    simp only [Pi.sub_apply, h5' n hn, bmul_eq_zero_of_right_le hBBBp n hn, sub_zero, Pi.zero_apply]
  have hI6_At : EqMod N (bT At At (fun i => bsderiv (Bh i))) (ckq init) := by
    have hexp : bT At At (fun i => bsderiv (Bh i)) =
        bT Ah Ah (fun i => bsderiv (Bh i)) -
        (2 : ℝ) • (μ ⊛ bT Ah Bh (fun i => bsderiv (Bh i))) +
        (μ ⊛ μ) ⊛ bT Bh Bh (fun i => bsderiv (Bh i)) := by
      unfold bT
      simp only [bmul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _
      rw [hAt_eq i]
      have hring : ∀ x y z w : BiSeries,
          ((x - z ⊛ y) ⊛ (x - z ⊛ y)) ⊛ w =
          (x ⊛ x) ⊛ w - (2 : ℝ) • (z ⊛ ((x ⊛ y) ⊛ w)) + (z ⊛ z) ⊛ ((y ⊛ y) ⊛ w) := by
        intro x y z w
        have c1 : x ⊛ (z ⊛ y) = z ⊛ (x ⊛ y) := by rw [← bmul_assoc, bmul_comm x z, bmul_assoc]
        have c2 : (z ⊛ y) ⊛ x = z ⊛ (x ⊛ y) := by rw [bmul_comm, c1]
        have c3 : (z ⊛ y) ⊛ (z ⊛ y) = (z ⊛ z) ⊛ (y ⊛ y) := by
          rw [bmul_assoc, ← bmul_assoc y z y, bmul_comm y z, bmul_assoc z y y, ← bmul_assoc]
        have hsq : (x - z ⊛ y) ⊛ (x - z ⊛ y) = x ⊛ x - (2 : ℝ) • (z ⊛ (x ⊛ y)) + (z ⊛ z) ⊛ (y ⊛ y) := by
          rw [sub_bmul, bmul_sub, bmul_sub, c1, c2, c3]
          funext n k; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        rw [hsq, add_bmul, sub_bmul, bmul_const_left, bmul_assoc z (x ⊛ y) w, bmul_assoc (z ⊛ z) (y ⊛ y) w]
      exact hring (Ah i) (Bh i) μ (bsderiv (Bh i))
    rw [hexp]
    have hq_Ah : EqMod N (bT Ah Ah (fun i => bsderiv (Bh i))) (ckq init) :=
      eqMod_symm (eqMod_of_sub_eq_zero h6)
    intro n hn
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, hq_Ah n hn,
      bmul_eq_zero_of_right_le h5' n hn, bmul_eq_zero_of_right_le hBBBp n hn,
      _root_.smul_zero, sub_zero, add_zero]
  exact ⟨hI1_At, hI2_At, hI3_At, hI5_At, hI6_At⟩

/-- Left nullspace identity at `s = 0` for `M4(At, Bh)` mod `x^(N+1)`. -/
lemma wBase_dot_M4At_s0_le (init : InitData) {N : ℕ}
    (h1 : EqMod N (ckI1 init) 0) (h2 : EqMod N (ckI2 init) 0)
    (h3 : EqMod N (ckI3 init) 0) (h4 : EqMod N (ckI4 init) 0)
    (h5 : EqMod N (ckI5 init) 0) (h6 : EqMod N (ckI6 init) 0) :
    ∀ c : Fin 5, EqMod N (∑ m : Fin 4, ckWBase init m ⊛ bsev0 (mkM4 (ckAt init) (ckBh init) m c)) 0 := by
  obtain ⟨hI1_At, hI2_At, hI3_At, hI5_At, _⟩ := ckI_At_of_Ah init h1 h2 h3 h4 h5 h6
  let v : Fin 5 → BiSeries := fun c =>
    ∑ m : Fin 4, ckWBase init m ⊛ bsev0 (mkM4 (ckAt init) (ckBh init) m c)
  have hv_form : ∀ c : Fin 5,
      v c = ckr3 init c + ∑ a : Fin 3, ckWBase init a.castSucc ⊛ ckM3 init a c := fun c => by
    simp only [v, Fin.sum_univ_four, Fin.sum_univ_three]
    have hm0 : bsev0 (mkM4 (ckAt init) (ckBh init) 0 c) = ckM3 init 0 c := rfl
    have hm1 : bsev0 (mkM4 (ckAt init) (ckBh init) 1 c) = ckM3 init 1 c := rfl
    have hm2 : bsev0 (mkM4 (ckAt init) (ckBh init) 2 c) = ckM3 init 2 c := by
      simp [mkM4, ckM3, mkM3, bsev0_smul_const]
    have hm3 : bsev0 (mkM4 (ckAt init) (ckBh init) 3 c) = ckr3 init c := by
      simp [mkM4, ckr3, mkr3, bsev0_smul_const]
    have hw3 : ckWBase init 3 = bconst 1 := rfl
    have hc0 : (0 : Fin 3).castSucc = 0 := rfl
    have hc1 : (1 : Fin 3).castSucc = 1 := rfl
    have hc2 : (2 : Fin 3).castSucc = 2 := rfl
    rw [hm0, hm1, hm2, hm3, hw3, hc0, hc1, hc2, bconst_one_bmul]
    abel
  have hv_sev0 : ∀ c : Fin 5, bsev0 (v c) = v c := fun c => by
    rw [hv_form c, bsev0_add, bsev0_ckr3, bsev0_sum]
    congr 1; apply Finset.sum_congr rfl; intro a _
    rw [bsev0_bmul, bsev0_ckWBase, bsev0_ckM3]
  -- Equation 1 (exact, all orders): `ckM3 * v = 0`
  have hM3_v : ∀ r : Fin 3, ∑ c : Fin 5, ckM3 init r c ⊛ v c = 0 := by
    intro r
    simp_rw [hv_form, bmul_add]
    rw [Finset.sum_add_distrib]
    have hsecond : ∑ c : Fin 5, ckM3 init r c ⊛ ∑ a : Fin 3, ckWBase init a.castSucc ⊛ ckM3 init a c =
        ∑ a : Fin 3, ckG init r a ⊛ ckWBase init a.castSucc := by
      simp_rw [bmul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro a _
      change _ = (∑ c : Fin 5, ckM3 init r c ⊛ ckM3 init a c) ⊛ ckWBase init a.castSucc
      rw [sum_bmul]
      apply Finset.sum_congr rfl; intro c _
      rw [bmul_comm (ckWBase init a.castSucc) (ckM3 init a c), bmul_assoc]
    rw [hsecond]
    have hw_eq : ∀ a : Fin 3, ckWBase init a.castSucc =
        -(∑ b : Fin 3, ckGinv init a b ⊛ ∑ c : Fin 5, ckM3 init b c ⊛ ckr3 init c) := fun a => by
      fin_cases a <;> rfl
    have h2 : ∑ a : Fin 3, ckG init r a ⊛ ckWBase init a.castSucc =
        -(∑ b : Fin 3, ∑ a : Fin 3,
            ckG init r a ⊛ (ckGinv init a b ⊛ ∑ c : Fin 5, ckM3 init b c ⊛ ckr3 init c)) := by
      simp_rw [hw_eq, bmul_neg, Finset.sum_neg_distrib]
      congr 1
      calc ∑ a : Fin 3, ckG init r a ⊛ ∑ b : Fin 3,
              ckGinv init a b ⊛ ∑ c : Fin 5, ckM3 init b c ⊛ ckr3 init c
          = ∑ a : Fin 3, ∑ b : Fin 3,
              ckG init r a ⊛ (ckGinv init a b ⊛ ∑ c : Fin 5, ckM3 init b c ⊛ ckr3 init c) :=
            Finset.sum_congr rfl (fun a _ => bmul_sum _ _ _)
        _ = _ := Finset.sum_comm
    have hcol : ∀ b : Fin 3,
        ∑ a : Fin 3, ckG init r a ⊛ (ckGinv init a b ⊛ ∑ c : Fin 5, ckM3 init b c ⊛ ckr3 init c) =
        bconst (if r = b then (1 : ℝ) else 0) ⊛ ∑ c : Fin 5, ckM3 init b c ⊛ ckr3 init c := fun b => by
      simp_rw [← bmul_assoc]
      rw [← sum_bmul, ckG_mul_ckGinv]
    have hsum_col : (∑ b : Fin 3, ∑ a : Fin 3,
          ckG init r a ⊛ (ckGinv init a b ⊛ ∑ c : Fin 5, ckM3 init b c ⊛ ckr3 init c)) =
        ∑ b : Fin 3, bconst (if r = b then (1 : ℝ) else 0) ⊛ ∑ c : Fin 5, ckM3 init b c ⊛ ckr3 init c :=
      Finset.sum_congr rfl (fun b _ => hcol b)
    rw [h2, hsum_col]
    rw [Finset.sum_eq_single r]
    · simp only [↓reduceIte, bconst_one_bmul, add_neg_cancel]
    · intro b _ hbr; simp [Ne.symm hbr, bconst_zero, zero_bmul]
    · intro hr; exact absurd (Finset.mem_univ r) hr
  -- Equation 2 (mod `x^(N+1)`): `bsev0 Bh · v = 0`
  have hBBBp : EqMod N (bT (ckBh init) (ckBh init) (fun i => bsderiv (ckBh init i))) 0 := by
    have h4' : EqMod N (bsderiv (bP (ckBh init))) 0 := eqMod_bsderiv_zero (show EqMod N (bP (ckBh init)) 0 from h4)
    rw [bsderiv_bP] at h4'
    intro n hn; funext k
    have hk := congr_fun (h4' n hn) k
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk ⊢; linarith
  have hBh_v : EqMod N (∑ c : Fin 5, bsev0 (ckBh init c) ⊛ v c) 0 := by
    have hswap : ∑ c : Fin 5, bsev0 (ckBh init c) ⊛ v c =
        ∑ m : Fin 4, ckWBase init m ⊛ bsev0 (∑ c : Fin 5, mkM4 (ckAt init) (ckBh init) m c ⊛ ckBh init c) := by
      simp_rw [v, bmul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro m _
      rw [bsev0_sum, bmul_sum]
      apply Finset.sum_congr rfl; intro c _
      rw [bsev0_bmul, ← bmul_assoc, bmul_comm (bsev0 (ckBh init c)), bmul_assoc,
          bmul_comm (bsev0 (ckBh init c))]
    rw [hswap]
    have hm_zero : ∀ m : Fin 4, EqMod N (∑ c : Fin 5, mkM4 (ckAt init) (ckBh init) m c ⊛ ckBh init c) 0
      | 0 => h4
      | 1 => by
          have heq : ∑ c : Fin 5, (ckBh init c ⊛ bsderiv (ckBh init c)) ⊛ ckBh init c =
              bT (ckBh init) (ckBh init) (fun i => bsderiv (ckBh init i)) := by
            unfold bT; apply Finset.sum_congr rfl; intro c _
            rw [bmul_assoc, bmul_comm (bsderiv (ckBh init c)), ← bmul_assoc]
          change EqMod N (∑ c : Fin 5, (ckBh init c ⊛ bsderiv (ckBh init c)) ⊛ ckBh init c) 0
          rw [heq]; exact hBBBp
      | 2 => by
          have heq : ∑ c : Fin 5, ((2 : ℝ) • (ckAt init c ⊛ ckBh init c)) ⊛ ckBh init c =
              (2 : ℝ) • bT (ckAt init) (ckBh init) (ckBh init) := by
            unfold bT; simp [bmul_const_left, Finset.smul_sum]
          change EqMod N (∑ c : Fin 5, ((2 : ℝ) • (ckAt init c ⊛ ckBh init c)) ⊛ ckBh init c) 0
          rw [heq]; intro n hn; simp [hI3_At n hn]
      | 3 => by
          have heq : ∑ c : Fin 5, ((3 : ℝ) • (ckAt init c ⊛ ckAt init c)) ⊛ ckBh init c =
              (3 : ℝ) • bT (ckAt init) (ckAt init) (ckBh init) := by
            unfold bT; simp [bmul_const_left, Finset.smul_sum]
          change EqMod N (∑ c : Fin 5, ((3 : ℝ) • (ckAt init c ⊛ ckAt init c)) ⊛ ckBh init c) 0
          rw [heq]; intro n hn; simp [hI2_At n hn]
    intro n hn
    simp only [Finset.sum_apply, Pi.zero_apply]
    apply Finset.sum_eq_zero; intro m _
    exact bmul_eq_zero_of_right_le (eqMod_bsev0_zero (hm_zero m)) n hn
  -- Equation 3 (mod `x^(N+1)`): `bsev0 At · v = 0`
  have hAt_v : EqMod N (∑ c : Fin 5, bsev0 (ckAt init c) ⊛ v c) 0 := by
    have hswap : ∑ c : Fin 5, bsev0 (ckAt init c) ⊛ v c =
        ∑ m : Fin 4, ckWBase init m ⊛ bsev0 (∑ c : Fin 5, mkM4 (ckAt init) (ckBh init) m c ⊛ ckAt init c) := by
      simp_rw [v, bmul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro m _
      rw [bsev0_sum, bmul_sum]
      apply Finset.sum_congr rfl; intro c _
      rw [bsev0_bmul, ← bmul_assoc, bmul_comm (bsev0 (ckAt init c)), bmul_assoc,
          bmul_comm (bsev0 (ckAt init c))]
    rw [hswap]
    have hm_zero : ∀ m : Fin 4,
        EqMod N (bsev0 (∑ c : Fin 5, mkM4 (ckAt init) (ckBh init) m c ⊛ ckAt init c)) 0
      | 0 => by
          have heq : ∑ c : Fin 5, (ckBh init c ⊛ ckBh init c) ⊛ ckAt init c =
              bT (ckAt init) (ckBh init) (ckBh init) := by
            unfold bT; apply Finset.sum_congr rfl; intro c _
            rw [bmul_comm (ckBh init c ⊛ ckBh init c), ← bmul_assoc]
          change EqMod N (bsev0 (∑ c : Fin 5, (ckBh init c ⊛ ckBh init c) ⊛ ckAt init c)) 0
          rw [heq]; exact eqMod_bsev0_zero hI3_At
      | 1 => by
          have heq : ∑ c : Fin 5, (ckBh init c ⊛ bsderiv (ckBh init c)) ⊛ ckAt init c =
              bT (ckAt init) (ckBh init) (fun i => bsderiv (ckBh init i)) := by
            unfold bT; apply Finset.sum_congr rfl; intro c _
            rw [bmul_comm (ckBh init c ⊛ bsderiv (ckBh init c)), ← bmul_assoc]
          change EqMod N (bsev0 (∑ c : Fin 5, (ckBh init c ⊛ bsderiv (ckBh init c)) ⊛ ckAt init c)) 0
          rw [heq]; exact eqMod_bsev0_zero hI5_At
      | 2 => by
          have heq : ∑ c : Fin 5, ((2 : ℝ) • (ckAt init c ⊛ ckBh init c)) ⊛ ckAt init c =
              (2 : ℝ) • bT (ckAt init) (ckAt init) (ckBh init) := by
            unfold bT; rw [Finset.smul_sum]; apply Finset.sum_congr rfl; intro c _
            rw [bmul_const_left, bmul_assoc, bmul_comm (ckBh init c), ← bmul_assoc]
          change EqMod N (bsev0 (∑ c : Fin 5, ((2 : ℝ) • (ckAt init c ⊛ ckBh init c)) ⊛ ckAt init c)) 0
          rw [heq]
          exact eqMod_bsev0_zero (fun n hn => by simp [hI2_At n hn])
      | 3 => by
          have heq : ∑ c : Fin 5, ((3 : ℝ) • (ckAt init c ⊛ ckAt init c)) ⊛ ckAt init c =
              (3 : ℝ) • bP (ckAt init) := by
            unfold bP; simp [bmul_const_left, Finset.smul_sum]
          change EqMod N (bsev0 (∑ c : Fin 5, ((3 : ℝ) • (ckAt init c ⊛ ckAt init c)) ⊛ ckAt init c)) 0
          rw [heq]
          have h3 : EqMod N (bsev0 ((3 : ℝ) • bP (ckAt init))) (bsev0 ((3 : ℝ) • bsvar)) :=
            eqMod_bsev0 (eqMod_smul 3 hI1_At)
          have h0 : bsev0 ((3 : ℝ) • bsvar) = 0 := by
            rw [bsev0_smul_const, bsev0_bsvar, _root_.smul_zero]
          rwa [h0] at h3
    intro n hn
    simp only [Finset.sum_apply, Pi.zero_apply]
    apply Finset.sum_eq_zero; intro m _
    exact bmul_eq_zero_of_right_le (hm_zero m) n hn
  -- Strong induction on `n ≤ N` using `N0_inj`
  suffices h : ∀ n ≤ N, ∀ c : Fin 5, v c n = 0 from fun c n hn => h n hn c
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn c
    have hprev : ∀ m < n, ∀ j : Fin 5, v j m = 0 := fun m hm j => ih m hm (by omega) j
    have hconv0 : ∀ f : BiSeries, ∀ j : Fin 5, (f ⊛ v j) n 0 = f 0 0 * v j n 0 := by
      intro f j
      rw [bmul_apply, Finset.sum_range_succ']
      have hrest : ∑ p ∈ range n, f (p + 1) ⋆ v j (n - (p + 1)) = 0 := by
        apply Finset.sum_eq_zero; intro p hp
        have hlt : n - (p + 1) < n := by have := Finset.mem_range.mp hp; omega
        rw [hprev _ hlt j, CK.smul_zero]
      rw [hrest, zero_add, Nat.sub_zero, smul_apply_zero]
    let u : Fin 5 → ℝ := fun j => v j n 0
    have hu_M3 : buildM3_0 init.At0 init.Bh0 *ᵥ u = 0 := by
      ext r
      have hr := congr_fun (congr_fun (hM3_v r) n) 0
      simp only [Finset.sum_apply, hconv0, ckM3_zero, sconst, ↓reduceIte, Pi.zero_apply] at hr
      simpa [Matrix.mulVec, dotProduct, u] using hr
    have hu_Bh : ∑ j : Fin 5, init.Bh0 j 0 * u j = 0 := by
      have h := congr_fun (hBh_v n hn) 0
      simp only [Finset.sum_apply, hconv0, bsev0, ckBh_zero, sconst, ↓reduceIte, Pi.zero_apply] at h
      exact h
    have hu_At : ∑ j : Fin 5, init.At0 j 0 * u j = 0 := by
      have h := congr_fun (hAt_v n hn) 0
      simp only [Finset.sum_apply, hconv0, bsev0, ckAt_zero, sconst, ↓reduceIte, Pi.zero_apply] at h
      exact h
    have hu0 : u = 0 := N0_inj init u hu_M3 hu_Bh hu_At
    have hvc : v c n = sconst (v c n 0) := (congr_fun (hv_sev0 c) n).symm
    rw [hvc, show v c n 0 = u c from rfl, hu0]; funext k; simp [sconst]

/-- Shift invariance of `w · M4` at `s = 0`: `w · M4(Ah, Bh) = wBase · M4(At, Bh)`. -/
lemma w_dot_M4Ah_s0_le (init : InitData) {N : ℕ}
    (h1 : EqMod N (ckI1 init) 0) (h2 : EqMod N (ckI2 init) 0)
    (h3 : EqMod N (ckI3 init) 0) (h4 : EqMod N (ckI4 init) 0)
    (h5 : EqMod N (ckI5 init) 0) (h6 : EqMod N (ckI6 init) 0) :
    ∀ c : Fin 5, EqMod N (bsev0 (∑ m : Fin 4, ckW init m ⊛ ckM4 init m c)) 0 := by
  have hwB := wBase_dot_M4At_s0_le init h1 h2 h3 h4 h5 h6
  intro c
  have heq : bsev0 (∑ m : Fin 4, ckW init m ⊛ ckM4 init m c) =
      ∑ m : Fin 4, ckWBase init m ⊛ bsev0 (mkM4 (ckAt init) (ckBh init) m c) := by
    rw [bsev0_sum]
    simp_rw [bsev0_bmul, bsev0_ckW]
    simp only [Fin.sum_univ_four]
    let w0 := ckWBase init 0; let w1 := ckWBase init 1; let w2 := ckWBase init 2
    let μ := ckMu init
    let a := bsev0 (ckAt init c); let b := bsev0 (ckBh init c); let bp := bsev0 (bsderiv (ckBh init c))
    have hAh_s0 : bsev0 (ckAh init c) = a + μ ⊛ b := by
      change bsev0 (ckAt init c + ckMu init ⊛ ckBh init c) = _
      rw [bsev0_add, bsev0_bmul, bsev0_ckMu]
    have hM0 : bsev0 (ckM4 init 0 c) = b ⊛ b := by simp [ckM4, mkM4, bsev0_bmul, b]
    have hM1 : bsev0 (ckM4 init 1 c) = b ⊛ bp := by simp [ckM4, mkM4, bsev0_bmul, b, bp]
    have hM2 : bsev0 (ckM4 init 2 c) = (2 : ℝ) • ((a + μ ⊛ b) ⊛ b) := by
      simp [ckM4, mkM4, bsev0_smul_const, bsev0_bmul, hAh_s0, b]
    have hM3 : bsev0 (ckM4 init 3 c) = (3 : ℝ) • ((a + μ ⊛ b) ⊛ (a + μ ⊛ b)) := by
      simp [ckM4, mkM4, bsev0_smul_const, bsev0_bmul, hAh_s0]
    have hAt0 : bsev0 (mkM4 (ckAt init) (ckBh init) 0 c) = b ⊛ b := by simp [mkM4, bsev0_bmul, b]
    have hAt1 : bsev0 (mkM4 (ckAt init) (ckBh init) 1 c) = b ⊛ bp := by simp [mkM4, bsev0_bmul, b, bp]
    have hAt2 : bsev0 (mkM4 (ckAt init) (ckBh init) 2 c) = (2 : ℝ) • (a ⊛ b) := by
      simp [mkM4, bsev0_smul_const, bsev0_bmul, a, b]
    have hAt3 : bsev0 (mkM4 (ckAt init) (ckBh init) 3 c) = (3 : ℝ) • (a ⊛ a) := by
      simp [mkM4, bsev0_smul_const, bsev0_bmul, a]
    have hW0 : ckW init 0 = w0 - (2 : ℝ) • (μ ⊛ w2) + (3 : ℝ) • (μ ⊛ μ) := rfl
    have hW1 : ckW init 1 = w1 := rfl
    have hW2 : ckW init 2 = w2 - (3 : ℝ) • μ := rfl
    have hW3 : ckW init 3 = bconst 1 := rfl
    have hWB3 : ckWBase init 3 = bconst 1 := rfl
    rw [hM0, hM1, hM2, hM3, hAt0, hAt1, hAt2, hAt3, hW0, hW1, hW2, hW3, hWB3]
    change (w0 - (2 : ℝ) • (μ ⊛ w2) + (3 : ℝ) • (μ ⊛ μ)) ⊛ (b ⊛ b) +
      w1 ⊛ (b ⊛ bp) + (w2 - (3 : ℝ) • μ) ⊛ ((2 : ℝ) • ((a + μ ⊛ b) ⊛ b)) +
      bconst 1 ⊛ ((3 : ℝ) • ((a + μ ⊛ b) ⊛ (a + μ ⊛ b))) =
      w0 ⊛ (b ⊛ b) + w1 ⊛ (b ⊛ bp) + w2 ⊛ ((2 : ℝ) • (a ⊛ b)) + bconst 1 ⊛ ((3 : ℝ) • (a ⊛ a))
    simp only [bconst_one_bmul, add_bmul, sub_bmul, bmul_add, bmul_const_left, bmul_const_right]
    have e1 : (μ ⊛ w2) ⊛ (b ⊛ b) = w2 ⊛ ((μ ⊛ b) ⊛ b) := by
      rw [bmul_comm μ w2, bmul_assoc, ← bmul_assoc μ b b]
    have e2 : (μ ⊛ μ) ⊛ (b ⊛ b) = (μ ⊛ b) ⊛ (μ ⊛ b) := by
      rw [bmul_assoc, ← bmul_assoc μ b b, bmul_comm (μ ⊛ b) b, ← bmul_assoc]
    have e3 : μ ⊛ ((μ ⊛ b) ⊛ b) = (μ ⊛ b) ⊛ (μ ⊛ b) := by
      rw [bmul_comm (μ ⊛ b) b, ← bmul_assoc]
    have e4 : μ ⊛ (a ⊛ b) = a ⊛ (μ ⊛ b) := by
      rw [← bmul_assoc, bmul_comm μ a, bmul_assoc]
    have e5 : (μ ⊛ b) ⊛ a = a ⊛ (μ ⊛ b) := by rw [bmul_comm]
    rw [e1, e2, e3, e4, e5]
    funext n k
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [heq]; exact hwB c

/-- Compatibility identity at `s = 0`: `w · R|_{s=0} = 0 mod x^(N+1)`. -/
lemma w_dot_R_s0_le (init : InitData) {N : ℕ}
    (h1 : EqMod N (ckI1 init) 0) (h2 : EqMod N (ckI2 init) 0)
    (h3 : EqMod N (ckI3 init) 0) (h4 : EqMod N (ckI4 init) 0)
    (h5 : EqMod N (ckI5 init) 0) (h6 : EqMod N (ckI6 init) 0) :
    EqMod N (bsev0 (∑ m : Fin 4, ckW init m ⊛ ckR init m)) 0 := by
  obtain ⟨hI1_At, hI2_At, hI3_At, hI5_At, _⟩ := ckI_At_of_Ah init h1 h2 h3 h4 h5 h6
  have hwB := wBase_dot_M4At_s0_le init h1 h2 h3 h4 h5 h6
  let At := ckAt init; let Bh := ckBh init; let Ah := ckAh init; let μ := ckMu init
  let Ats : Fin 5 → BiSeries := fun i => bsderiv (At i)
  let Bhs : Fin 5 → BiSeries := fun i => bsderiv (Bh i)
  let Ahs : Fin 5 → BiSeries := fun i => bsderiv (Ah i)
  let w0 := ckWBase init 0; let w1 := ckWBase init 1; let w2 := ckWBase init 2
  let R00 := mkR0_0 At Bh; let R10 := mkR1_0 At Bh (ckq init)
  -- Auxiliary `s`-differentiated identities mod `x^(N+1)`:
  have hBBBp : EqMod N (bT Bh Bh Bhs) 0 := by
    have h : EqMod N (bsderiv (bP Bh)) 0 := eqMod_bsderiv_zero (show EqMod N (bP Bh) 0 from h4)
    rw [bsderiv_bP] at h
    intro n hn; funext k
    have hk := congr_fun (h n hn) k; simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk ⊢; linarith
  have hBBAtp : EqMod N (bT Bh Bh Ats) 0 := by
    have h3d : EqMod N (bsderiv (bT At Bh Bh)) 0 := eqMod_bsderiv_zero hI3_At
    have h5a : EqMod N (bT At Bh Bhs) 0 := hI5_At
    have heq : bT Bh Bh Ats = bsderiv (bT At Bh Bh) - (2 : ℝ) • bT At Bh Bhs := by
      rw [bsderiv_bT, bT_sym1 Ats Bh Bh, bT_sym2 Bh Ats Bh, bT_sym2 Bh Bh Ats, bT_sym2 At Bhs Bh]
      funext n k; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [heq]
    intro n hn; simp [h3d n hn, h5a n hn]
  have hR00_eq : EqMod N R00 (bsev0 (bT At At Bhs)) := by
    have h2d : EqMod N (bsderiv (bT At At Bh)) 0 := eqMod_bsderiv_zero hI2_At
    have heq : bT At At Bhs = bsderiv (bT At At Bh) - (2 : ℝ) • bT At Bh Ats := by
      rw [bsderiv_bT, bT_sym1 Ats At Bh, bT_sym2 At Bh Ats, bT_sym2 At Ats Bh]
      funext n k; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    have h0 : EqMod N (bT At At Bhs) ((-2 : ℝ) • bT At Bh Ats) := by
      rw [heq]; intro n hn; simp only [Pi.sub_apply, h2d n hn, Pi.zero_apply, zero_sub, Pi.smul_apply]
      funext k; simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; ring
    have h0s : EqMod N (bsev0 (bT At At Bhs)) R00 := by
      have h := eqMod_bsev0 h0
      rwa [bsev0_smul_const] at h
    exact eqMod_symm h0s
  have h3AAAp : EqMod N ((3 : ℝ) • bT At At Ats) (bconst 1) := by
    have h := eqMod_bsderiv hI1_At
    rw [bsderiv_bP, bsderiv_bsvar] at h
    exact h
  -- Miracle 1: dot `wBase · M4(At)|_{s=0} = 0` with `Bhs|_{s=0}` → `w1 * T(Bh, Bh', Bh') + 3 R00 = 0`
  have hmir1 : EqMod N (w1 ⊛ bsev0 (bT Bhs Bhs Bh) + (3 : ℝ) • R00) 0 := by
    have hdot : EqMod N (∑ c : Fin 5, (∑ m : Fin 4, ckWBase init m ⊛ bsev0 (mkM4 At Bh m c)) ⊛
        bsev0 (Bhs c)) 0 := fun n hn => by
      simp only [Finset.sum_apply, Pi.zero_apply]
      apply Finset.sum_eq_zero; intro c _
      exact bmul_eq_zero_of_left_le (hwB c) n hn
    have hswap : ∑ c : Fin 5, (∑ m : Fin 4, ckWBase init m ⊛ bsev0 (mkM4 At Bh m c)) ⊛ bsev0 (Bhs c) =
        w0 ⊛ bsev0 (bT Bh Bh Bhs) + w1 ⊛ bsev0 (bT Bhs Bhs Bh) +
        (2 : ℝ) • (w2 ⊛ bsev0 (bT At Bh Bhs)) + (3 : ℝ) • bsev0 (bT At At Bhs) := by
      simp_rw [sum_bmul]
      rw [Finset.sum_comm, Fin.sum_univ_four]
      have s0 : ∑ c : Fin 5, (w0 ⊛ bsev0 (mkM4 At Bh 0 c)) ⊛ bsev0 (Bhs c) = w0 ⊛ bsev0 (bT Bh Bh Bhs) := by
        unfold bT; rw [bsev0_sum, bmul_sum]; apply Finset.sum_congr rfl; intro c _
        simp only [mkM4, bsev0_bmul, bmul_assoc]
      have s1 : ∑ c : Fin 5, (w1 ⊛ bsev0 (mkM4 At Bh 1 c)) ⊛ bsev0 (Bhs c) = w1 ⊛ bsev0 (bT Bhs Bhs Bh) := by
        unfold bT; rw [bsev0_sum, bmul_sum]; apply Finset.sum_congr rfl; intro c _
        simp only [mkM4, bsev0_bmul, bmul_assoc]
        congr 1; rw [bmul_comm (bsev0 (Bh c)), bmul_assoc, bmul_comm (bsev0 (Bhs c)) (bsev0 (Bh c))]
      have s2 : ∑ c : Fin 5, (w2 ⊛ bsev0 (mkM4 At Bh 2 c)) ⊛ bsev0 (Bhs c) =
          (2 : ℝ) • (w2 ⊛ bsev0 (bT At Bh Bhs)) := by
        unfold bT; rw [bsev0_sum, bmul_sum, Finset.smul_sum]; apply Finset.sum_congr rfl; intro c _
        simp only [mkM4, bsev0_smul_const, bsev0_bmul, bmul_const_left, bmul_const_right, bmul_assoc]
      have s3 : ∑ c : Fin 5, (ckWBase init 3 ⊛ bsev0 (mkM4 At Bh 3 c)) ⊛ bsev0 (Bhs c) =
          (3 : ℝ) • bsev0 (bT At At Bhs) := by
        unfold bT; rw [bsev0_sum, Finset.smul_sum]; apply Finset.sum_congr rfl; intro c _
        have hw3 : ckWBase init 3 = bconst 1 := rfl
        simp only [hw3, bconst_one_bmul, mkM4, bsev0_smul_const, bsev0_bmul, bmul_const_left]
      exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) s0 s1) s2) s3
    rw [hswap] at hdot
    have h5a : EqMod N (bT At Bh Bhs) 0 := hI5_At
    intro n hn
    have h := hdot n hn
    simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply,
      bmul_eq_zero_of_right_le (eqMod_bsev0_zero hBBBp) n hn,
      bmul_eq_zero_of_right_le (eqMod_bsev0_zero h5a) n hn,
      _root_.smul_zero, zero_add, add_zero] at h
    rw [← hR00_eq n hn] at h
    exact h
  -- Miracle 2: dot `wBase · M4(At)|_{s=0} = 0` with `Ats|_{s=0}` → `w1 * T(At', Bh', Bh) - w2 * R00 + 1 = 0`
  have hmir2 : EqMod N (w1 ⊛ bsev0 (bT Ats Bhs Bh) - w2 ⊛ R00 + bconst 1) 0 := by
    have hdot : EqMod N (∑ c : Fin 5, (∑ m : Fin 4, ckWBase init m ⊛ bsev0 (mkM4 At Bh m c)) ⊛
        bsev0 (Ats c)) 0 := fun n hn => by
      simp only [Finset.sum_apply, Pi.zero_apply]
      apply Finset.sum_eq_zero; intro c _
      exact bmul_eq_zero_of_left_le (hwB c) n hn
    have hswap : ∑ c : Fin 5, (∑ m : Fin 4, ckWBase init m ⊛ bsev0 (mkM4 At Bh m c)) ⊛ bsev0 (Ats c) =
        w0 ⊛ bsev0 (bT Bh Bh Ats) + w1 ⊛ bsev0 (bT Ats Bhs Bh) -
        w2 ⊛ R00 + bsev0 ((3 : ℝ) • bT At At Ats) := by
      simp_rw [sum_bmul]
      rw [Finset.sum_comm, Fin.sum_univ_four]
      have s0 : ∑ c : Fin 5, (w0 ⊛ bsev0 (mkM4 At Bh 0 c)) ⊛ bsev0 (Ats c) = w0 ⊛ bsev0 (bT Bh Bh Ats) := by
        unfold bT; rw [bsev0_sum, bmul_sum]; apply Finset.sum_congr rfl; intro c _
        simp only [mkM4, bsev0_bmul, bmul_assoc]
      have s1 : ∑ c : Fin 5, (w1 ⊛ bsev0 (mkM4 At Bh 1 c)) ⊛ bsev0 (Ats c) = w1 ⊛ bsev0 (bT Ats Bhs Bh) := by
        unfold bT; rw [bsev0_sum, bmul_sum]; apply Finset.sum_congr rfl; intro c _
        simp only [mkM4, bsev0_bmul, bmul_assoc]
        change w1 ⊛ (bsev0 (Bh c) ⊛ (bsev0 (Bhs c) ⊛ bsev0 (Ats c))) =
          w1 ⊛ (bsev0 (Ats c) ⊛ (bsev0 (Bhs c) ⊛ bsev0 (Bh c)))
        congr 1
        rw [bmul_comm (bsev0 (Bhs c)) (bsev0 (Ats c)), ← bmul_assoc, bmul_comm (bsev0 (Bh c)),
            bmul_assoc, bmul_comm (bsev0 (Bh c)) (bsev0 (Bhs c))]
      have s2 : ∑ c : Fin 5, (w2 ⊛ bsev0 (mkM4 At Bh 2 c)) ⊛ bsev0 (Ats c) = -(w2 ⊛ R00) := by
        unfold R00 mkR0_0 bT
        rw [bmul_const_right, bsev0_sum, bmul_sum, Finset.smul_sum]
        have hlhs : ∑ c : Fin 5, (w2 ⊛ bsev0 (mkM4 At Bh 2 c)) ⊛ bsev0 (Ats c) =
            ∑ c : Fin 5, (2 : ℝ) • (w2 ⊛ ((bsev0 (At c) ⊛ bsev0 (Bh c)) ⊛ bsev0 (Ats c))) := by
          apply Finset.sum_congr rfl; intro c _
          simp only [mkM4, bsev0_smul_const, bsev0_bmul, bmul_const_left, bmul_const_right, bmul_assoc]
        rw [hlhs, ← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl; intro c _
        simp only [bsev0_bmul]
        funext n k; simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; ring
      have s3 : ∑ c : Fin 5, (ckWBase init 3 ⊛ bsev0 (mkM4 At Bh 3 c)) ⊛ bsev0 (Ats c) =
          bsev0 ((3 : ℝ) • bT At At Ats) := by
        unfold bT; rw [bsev0_smul_const, bsev0_sum, Finset.smul_sum]
        apply Finset.sum_congr rfl; intro c _
        have hw3 : ckWBase init 3 = bconst 1 := rfl
        simp only [hw3, bconst_one_bmul, mkM4, bsev0_smul_const, bsev0_bmul, bmul_const_left]
      rw [s0, s1, s2, s3]; abel
    rw [hswap] at hdot
    have h1eq : EqMod N (bsev0 ((3 : ℝ) • bT At At Ats)) (bconst 1) := by
      have h := eqMod_bsev0 h3AAAp; rwa [bsev0_bconst] at h
    intro n hn
    have h := hdot n hn
    simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply,
      bmul_eq_zero_of_right_le (eqMod_bsev0_zero hBBAtp) n hn, h1eq n hn, zero_add] at h
    exact h
  -- Evaluate `bsev0 (ckR init r)` for `r = 0, 1, 2, 3` mod `x^(N+1)`
  have hBhx_s0 : ∀ i, bsev0 (ckBhx init i) = bsev0 (Ahs i) := fun i => by
    change bsev0 (bLs (Ah i)) = _
    rw [bLs_eq, bsev0_add, bsev0_sub, bsev0_bmul, bsev0_bmul, bsev0_smul_const, bsev0_bmul,
        bsev0_bsvar, zero_bmul, zero_bmul, zero_bmul, _root_.smul_zero, sub_zero, add_zero]
  have hAhs_eq : ∀ i, Ahs i = Ats i + μ ⊛ Bhs i := fun i => bsderiv_ckAh init i
  have hR0_s0 : EqMod N (bsev0 (ckR init 0)) R00 := by
    have h0 : bsev0 (ckR init 0) = (-2 : ℝ) • bsev0 (bT Ah Bh Ahs) := by
      change bsev0 ((-2 : ℝ) • bT Ah Bh (ckBhx init)) = _
      rw [bsev0_smul_const]
      congr 1
      unfold bT; rw [bsev0_sum, bsev0_sum]
      apply Finset.sum_congr rfl; intro i _
      simp only [bsev0_bmul, hBhx_s0]
    have hexp : bT Ah Bh Ahs =
        bT At Bh Ats + μ ⊛ (bT Bh Bh Ats + bT At Bh Bhs) + (μ ⊛ μ) ⊛ bT Bh Bh Bhs := by
      unfold bT
      simp only [bmul_sum, bmul_add, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _
      have hA : Ah i = At i + μ ⊛ Bh i := rfl
      rw [hA, hAhs_eq i]
      simp only [add_bmul, bmul_add, bmul_assoc]
      have c2 : At i ⊛ (Bh i ⊛ (μ ⊛ Bhs i)) = μ ⊛ (At i ⊛ (Bh i ⊛ Bhs i)) := by
        rw [← bmul_assoc (Bh i) μ, bmul_comm (Bh i) μ, bmul_assoc μ (Bh i),
            ← bmul_assoc (At i) μ, bmul_comm (At i) μ, bmul_assoc]
      have c3 : μ ⊛ (Bh i ⊛ (Bh i ⊛ (μ ⊛ Bhs i))) = μ ⊛ (μ ⊛ (Bh i ⊛ (Bh i ⊛ Bhs i))) := by
        congr 1
        rw [← bmul_assoc (Bh i) μ, bmul_comm (Bh i) μ, bmul_assoc μ (Bh i),
            ← bmul_assoc (Bh i) μ, bmul_comm (Bh i) μ, bmul_assoc]
      rw [c2, c3]
      abel
    rw [h0, hexp]
    have hsum0 : EqMod N (bT Bh Bh Ats + bT At Bh Bhs) 0 := eqMod_add_zero hBBAtp hI5_At
    have hsum0s : EqMod N (bsev0 (bT Bh Bh Ats) + bsev0 (bT At Bh Bhs)) 0 := by
      rw [← bsev0_add]; exact eqMod_bsev0_zero hsum0
    intro n hn
    simp only [R00, mkR0_0, bsev0_add, bsev0_bmul, Pi.smul_apply, Pi.add_apply,
      bmul_eq_zero_of_right_le hsum0s n hn,
      bmul_eq_zero_of_right_le (eqMod_bsev0_zero hBBBp) n hn, add_zero]
    rfl
  have hR1_s0 : bsev0 (ckR init 1) =
      R10 + (2 : ℝ) • (μ ⊛ bsev0 (bT Ats Bhs Bh)) + (μ ⊛ μ) ⊛ bsev0 (bT Bhs Bhs Bh) := by
    have hcancel : bsev0 (ckR init 1) = bsev0 (bT Ahs Ahs Bh) + (1 / 2 : ℝ) • bsev0 (bsderiv (ckq init)) := by
      change bsev0 (-(bT Ah (ckBhx init) Bhs) +
        (bconst 1 - bsvar ⊛ bsvar) ⊛ (bT Ahs Ahs Bh + bT Ah Ahs Bhs + (1 / 2 : ℝ) • bsderiv (ckq init)) +
        (5 / 3 : ℝ) • (bsvar ⊛ bT Ah Bh Ahs)) = _
      rw [bsev0_add, bsev0_add, bsev0_neg, bsev0_bmul, bsev0_sub, bsev0_bconst, bsev0_bmul,
          bsev0_bsvar, zero_bmul, sub_zero, bconst_one_bmul, bsev0_smul_const, bsev0_bmul,
          bsev0_bsvar, zero_bmul, _root_.smul_zero, add_zero, bsev0_add, bsev0_add, bsev0_smul_const]
      have hsame : bsev0 (bT Ah (ckBhx init) Bhs) = bsev0 (bT Ah Ahs Bhs) := by
        unfold bT; rw [bsev0_sum, bsev0_sum]; apply Finset.sum_congr rfl; intro i _
        simp only [bsev0_bmul, hBhx_s0]
      rw [hsame]; abel
    have hexp : bT Ahs Ahs Bh =
        bT Ats Ats Bh + (2 : ℝ) • (μ ⊛ bT Ats Bhs Bh) + (μ ⊛ μ) ⊛ bT Bhs Bhs Bh := by
      unfold bT
      simp only [bmul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _
      rw [hAhs_eq i]
      have hring : ∀ x y z w : BiSeries,
          ((x + z ⊛ y) ⊛ (x + z ⊛ y)) ⊛ w =
          (x ⊛ x) ⊛ w + (2 : ℝ) • (z ⊛ ((x ⊛ y) ⊛ w)) + (z ⊛ z) ⊛ ((y ⊛ y) ⊛ w) := by
        intro x y z w
        have c1 : x ⊛ (z ⊛ y) = z ⊛ (x ⊛ y) := by rw [← bmul_assoc, bmul_comm x z, bmul_assoc]
        have c2 : (z ⊛ y) ⊛ x = z ⊛ (x ⊛ y) := by rw [bmul_comm, c1]
        have c3 : (z ⊛ y) ⊛ (z ⊛ y) = (z ⊛ z) ⊛ (y ⊛ y) := by
          rw [bmul_assoc, ← bmul_assoc y z y, bmul_comm y z, bmul_assoc z y y, ← bmul_assoc]
        have hsq : (x + z ⊛ y) ⊛ (x + z ⊛ y) = x ⊛ x + (2 : ℝ) • (z ⊛ (x ⊛ y)) + (z ⊛ z) ⊛ (y ⊛ y) := by
          rw [add_bmul, bmul_add, bmul_add, c1, c2, c3]
          funext n k; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        rw [hsq, add_bmul, add_bmul, bmul_const_left, bmul_assoc z (x ⊛ y) w, bmul_assoc (z ⊛ z) (y ⊛ y) w]
      exact hring (Ats i) (Bhs i) μ (Bh i)
    rw [hcancel, hexp, bsev0_add, bsev0_add, bsev0_smul_const, bsev0_bmul, bsev0_bmul,
        bsev0_bmul, bsev0_ckMu]
    unfold R10 mkR1_0; abel
  have hR2_s0 : EqMod N (bsev0 (ckR init 2)) (bconst (-(1 / 3 : ℝ))) := by
    have h2eq : bsev0 (ckR init 2) = -(bsev0 (bT Ah Ah Ahs)) := by
      change bsev0 (-(bT Ah Ah (ckBhx init))) = _
      rw [bsev0_neg]; congr 1
      unfold bT; rw [bsev0_sum, bsev0_sum]
      apply Finset.sum_congr rfl; intro i _; simp only [bsev0_bmul, hBhx_s0]
    have hP_der : EqMod N ((3 : ℝ) • bT Ah Ah Ahs) (bconst 1) := by
      have h := eqMod_bsderiv (eqMod_of_sub_eq_zero h1)
      rwa [bsderiv_bP, bsderiv_bsvar] at h
    have hT_eq : EqMod N (bT Ah Ah Ahs) (bconst (1 / 3 : ℝ)) := fun n hn => by
      have h := hP_der n hn
      funext k; have hk := congr_fun h k
      simp only [Pi.smul_apply, smul_eq_mul, bconst, bconstS] at hk ⊢
      by_cases hn0 : n = 0
      · subst hn0; simp only [↓reduceIte, sconst] at hk ⊢; split_ifs at hk ⊢ <;> linarith
      · simp only [hn0, ↓reduceIte, Pi.zero_apply] at hk ⊢; linarith
    rw [h2eq]
    have hneg := eqMod_neg (eqMod_bsev0 hT_eq)
    have hb : -(bsev0 (bconst (1 / 3 : ℝ))) = bconst (-(1 / 3 : ℝ)) := by
      rw [bsev0_bconst]; funext n k
      by_cases hn0 : n = 0 <;> by_cases hk0 : k = 0 <;> simp [bconst, bconstS, sconst, hn0, hk0]
    rwa [hb] at hneg
  -- Assemble `w · R|_{s=0} = μ + μ (2 (w1 T(At',Bh',Bh) - w2 R00 + 1) - 1) + μ² (w1 T(Bh',Bh',Bh) + 3 R00) - μ = 0`
  rw [bsev0_sum]
  simp_rw [bsev0_bmul, bsev0_ckW]
  simp only [Fin.sum_univ_four]
  have hR3 : bsev0 (ckR init 3) = 0 := by
    change bsev0 (0 : BiSeries) = 0; funext n k; simp [bsev0, sconst]
  rw [hR3, bmul_zero, add_zero]
  have hstep : EqMod N
      (ckW init 0 ⊛ bsev0 (ckR init 0) + ckW init 1 ⊛ bsev0 (ckR init 1) +
        ckW init 2 ⊛ bsev0 (ckR init 2))
      (ckW init 0 ⊛ R00 + ckW init 1 ⊛ (R10 + (2 : ℝ) • (μ ⊛ bsev0 (bT Ats Bhs Bh)) +
        (μ ⊛ μ) ⊛ bsev0 (bT Bhs Bhs Bh)) + ckW init 2 ⊛ bconst (-(1 / 3 : ℝ))) :=
    eqMod_add (eqMod_add (eqMod_bmul (eqMod_refl N _) hR0_s0)
      (by rw [hR1_s0]; exact eqMod_refl N _)) (eqMod_bmul (eqMod_refl N _) hR2_s0)
  have halg : ckW init 0 ⊛ R00 + ckW init 1 ⊛ (R10 + (2 : ℝ) • (μ ⊛ bsev0 (bT Ats Bhs Bh)) +
        (μ ⊛ μ) ⊛ bsev0 (bT Bhs Bhs Bh)) + ckW init 2 ⊛ bconst (-(1 / 3 : ℝ)) =
      (2 : ℝ) • (μ ⊛ (w1 ⊛ bsev0 (bT Ats Bhs Bh) - w2 ⊛ R00 + bconst 1)) +
      (μ ⊛ μ) ⊛ (w1 ⊛ bsev0 (bT Bhs Bhs Bh) + (3 : ℝ) • R00) := by
    have hW0 : ckW init 0 = w0 - (2 : ℝ) • (μ ⊛ w2) + (3 : ℝ) • (μ ⊛ μ) := rfl
    have hW1 : ckW init 1 = w1 := rfl
    have hW2 : ckW init 2 = w2 - (3 : ℝ) • μ := rfl
    have hμdef : μ = w0 ⊛ R00 + w1 ⊛ R10 - (1 / 3 : ℝ) • w2 := rfl
    rw [hW0, hW1, hW2, bmul_bconst]
    simp only [add_bmul, sub_bmul, bmul_add, bmul_sub, bmul_const_left, bmul_const_right,
      bmul_bconst_one]
    have e1 : (μ ⊛ w2) ⊛ R00 = μ ⊛ (w2 ⊛ R00) := by rw [bmul_assoc]
    have e2 : w1 ⊛ (μ ⊛ bsev0 (bT Ats Bhs Bh)) = μ ⊛ (w1 ⊛ bsev0 (bT Ats Bhs Bh)) := by
      rw [← bmul_assoc, bmul_comm w1 μ, bmul_assoc]
    have e3 : w1 ⊛ ((μ ⊛ μ) ⊛ bsev0 (bT Bhs Bhs Bh)) = (μ ⊛ μ) ⊛ (w1 ⊛ bsev0 (bT Bhs Bhs Bh)) := by
      rw [← bmul_assoc, bmul_comm w1 (μ ⊛ μ), bmul_assoc]
    rw [e1, e2, e3]
    funext n k
    have hμk := congr_fun (congr_fun hμdef n) k
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hμk ⊢
    linarith
  refine eqMod_trans hstep ?_
  rw [halg]
  intro n hn
  simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply,
    bmul_eq_zero_of_right_le hmir2 n hn, bmul_eq_zero_of_right_le hmir1 n hn,
    _root_.smul_zero, add_zero]

/-- Full 4-row linear system `M4(Ah, Bh) * bxderiv Ah = R mod x^(N+1)`. -/
lemma M4_mul_Ahx_eq_R_le (init : InitData) {N : ℕ}
    (h1 : EqMod N (ckI1 init) 0) (h2 : EqMod N (ckI2 init) 0)
    (h3 : EqMod N (ckI3 init) 0) (h4 : EqMod N (ckI4 init) 0)
    (h5 : EqMod N (ckI5 init) 0) (h6 : EqMod N (ckI6 init) 0) :
    ∀ r : Fin 4, EqMod N (∑ c : Fin 5, ckM4 init r c ⊛ bxderiv (ckAh init c)) (ckR init r) := by
  have hwM4 := w_dot_M4Ah_s0_le init h1 h2 h3 h4 h5 h6
  have hwR := w_dot_R_s0_le init h1 h2 h3 h4 h5 h6
  -- First recover all 4 rows of `M4 * Atx = Rtilde mod x^(N+1)` from `K * Atx = Rdiv`
  have hAtx_row : ∀ r : Fin 4, EqMod N (∑ c : Fin 5, ckM4 init r c ⊛ ckAtx init c) (ckRtilde init r) := by
    have h0 : ∑ c : Fin 5, ckM4 init 0 c ⊛ ckAtx init c = ckRtilde init 0 := ckK_mul_ckAtx init 0
    have h1r : ∑ c : Fin 5, ckM4 init 1 c ⊛ ckAtx init c = ckRtilde init 1 := ckK_mul_ckAtx init 1
    have h2r : ∑ c : Fin 5, ckM4 init 2 c ⊛ ckAtx init c = ckRtilde init 2 := ckK_mul_ckAtx init 2
    have h3K : ∑ c : Fin 5, bsshift (∑ m : Fin 4, ckW init m ⊛ ckM4 init m c) ⊛ ckAtx init c =
        bsshift (∑ m : Fin 4, ckW init m ⊛ ckRtilde init m) := ckK_mul_ckAtx init 3
    -- Multiply row 3 by `bsvar` and use `bsvar ⊛ bsshift f = f - bsev0 f`
    have h3_mul := congr_arg (bsvar ⊛ ·) h3K
    rw [bmul_sum] at h3_mul
    have hlhs : ∑ c : Fin 5, bsvar ⊛ (bsshift (∑ m : Fin 4, ckW init m ⊛ ckM4 init m c) ⊛ ckAtx init c) =
        (∑ m : Fin 4, ckW init m ⊛ ∑ c : Fin 5, ckM4 init m c ⊛ ckAtx init c) -
        ∑ c : Fin 5, bsev0 (∑ m : Fin 4, ckW init m ⊛ ckM4 init m c) ⊛ ckAtx init c := by
      have hterm : ∀ c : Fin 5,
          bsvar ⊛ (bsshift (∑ m : Fin 4, ckW init m ⊛ ckM4 init m c) ⊛ ckAtx init c) =
          (∑ m : Fin 4, ckW init m ⊛ ckM4 init m c) ⊛ ckAtx init c -
          bsev0 (∑ m : Fin 4, ckW init m ⊛ ckM4 init m c) ⊛ ckAtx init c := fun c => by
        rw [← bmul_assoc, ← sub_bmul]
        congr 1
        have hsh := bsvar_bmul_bsshift (∑ m : Fin 4, ckW init m ⊛ ckM4 init m c)
        exact eq_sub_of_add_eq hsh
      simp_rw [hterm, Finset.sum_sub_distrib]
      congr 1
      simp_rw [sum_bmul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro m _
      rw [bmul_sum]; apply Finset.sum_congr rfl; intro c _; rw [bmul_assoc]
    have hrhs : bsvar ⊛ bsshift (∑ m : Fin 4, ckW init m ⊛ ckRtilde init m) =
        (∑ m : Fin 4, ckW init m ⊛ ckRtilde init m) -
        bsev0 (∑ m : Fin 4, ckW init m ⊛ ckRtilde init m) :=
      eq_sub_of_add_eq (bsvar_bmul_bsshift _)
    rw [hlhs, hrhs] at h3_mul
    have hwRt_s0 : EqMod N (bsev0 (∑ m : Fin 4, ckW init m ⊛ ckRtilde init m)) 0 := by
      have hsplit : ∑ m : Fin 4, ckW init m ⊛ ckRtilde init m =
          (∑ m : Fin 4, ckW init m ⊛ ckR init m) -
          ckMu init ⊛ ∑ c : Fin 5, (∑ m : Fin 4, ckW init m ⊛ ckM4 init m c) ⊛ ckBhx init c := by
        change ∑ m : Fin 4, ckW init m ⊛ (ckR init m - ckMu init ⊛ ∑ c : Fin 5, ckM4 init m c ⊛ ckBhx init c) = _
        simp_rw [bmul_sub, Finset.sum_sub_distrib]
        congr 1
        simp_rw [bmul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro c _
        rw [sum_bmul, bmul_sum]
        apply Finset.sum_congr rfl; intro m _
        rw [← bmul_assoc, bmul_comm (ckW init m) (ckMu init), bmul_assoc, bmul_assoc]
      rw [hsplit, bsev0_sub, bsev0_bmul]
      intro n hn
      have hs0 : EqMod N (bsev0 (∑ c : Fin 5, (∑ m : Fin 4, ckW init m ⊛ ckM4 init m c) ⊛ ckBhx init c)) 0 := by
        rw [bsev0_sum]
        intro k hk
        simp only [Finset.sum_apply, Pi.zero_apply]
        apply Finset.sum_eq_zero; intro c _
        rw [bsev0_bmul]
        exact bmul_eq_zero_of_left_le (hwM4 c) k hk
      simp only [Pi.sub_apply, hwR n hn, bmul_eq_zero_of_right_le hs0 n hn, sub_zero, Pi.zero_apply]
    have h3r : EqMod N (∑ c : Fin 5, ckM4 init 3 c ⊛ ckAtx init c) (ckRtilde init 3) := by
      intro n hn
      have heq := congr_fun h3_mul n
      have hsub1 : (∑ c : Fin 5, bsev0 (∑ m : Fin 4, ckW init m ⊛ ckM4 init m c) ⊛ ckAtx init c) n = 0 := by
        simp only [Finset.sum_apply]
        apply Finset.sum_eq_zero; intro c _
        exact bmul_eq_zero_of_left_le (hwM4 c) n hn
      simp only [Pi.sub_apply, hsub1, hwRt_s0 n hn, Pi.zero_apply, sub_zero] at heq
      simp only [Fin.sum_univ_four, Pi.add_apply, h0, h1r, h2r] at heq
      have hw3 : ckW init 3 = bconst 1 := rfl
      simp only [hw3, bconst_one_bmul] at heq
      funext k
      have hk := congr_fun heq k
      simp only [Pi.add_apply] at hk
      linarith
    intro r
    match r with
    | 0 => rw [h0]; exact eqMod_refl N _
    | 1 => rw [h1r]; exact eqMod_refl N _
    | 2 => rw [h2r]; exact eqMod_refl N _
    | 3 => exact h3r
  -- Add `μ * M4 * Bhx + (bxderiv μ) * M4 * Bh`, noting `M4 * Bh = 0 mod x^(N+1)`
  have hBBBp : EqMod N (bT (ckBh init) (ckBh init) (fun i => bsderiv (ckBh init i))) 0 := by
    have h := eqMod_bsderiv_zero (show EqMod N (bP (ckBh init)) 0 from h4)
    rw [bsderiv_bP] at h
    intro n hn; funext k; have hk := congr_fun (h n hn) k
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk ⊢; linarith
  have hM4_Bh : ∀ r : Fin 4, EqMod N (∑ c : Fin 5, ckM4 init r c ⊛ ckBh init c) 0
    | 0 => h4
    | 1 => by
        have heq : ∑ c : Fin 5, (ckBh init c ⊛ bsderiv (ckBh init c)) ⊛ ckBh init c =
            bT (ckBh init) (ckBh init) (fun i => bsderiv (ckBh init i)) := by
          unfold bT; apply Finset.sum_congr rfl; intro c _
          rw [bmul_assoc, bmul_comm (bsderiv (ckBh init c)), ← bmul_assoc]
        change EqMod N (∑ c : Fin 5, (ckBh init c ⊛ bsderiv (ckBh init c)) ⊛ ckBh init c) 0
        rw [heq]; exact hBBBp
    | 2 => by
        have heq : ∑ c : Fin 5, ((2 : ℝ) • (ckAh init c ⊛ ckBh init c)) ⊛ ckBh init c =
            (2 : ℝ) • ckI3 init := by
          unfold ckI3 bT; simp [bmul_const_left, Finset.smul_sum]
        change EqMod N (∑ c : Fin 5, ((2 : ℝ) • (ckAh init c ⊛ ckBh init c)) ⊛ ckBh init c) 0
        rw [heq]; intro n hn; simp [h3 n hn]
    | 3 => by
        have heq : ∑ c : Fin 5, ((3 : ℝ) • (ckAh init c ⊛ ckAh init c)) ⊛ ckBh init c =
            (3 : ℝ) • ckI2 init := by
          unfold ckI2 bT; simp [bmul_const_left, Finset.smul_sum]
        change EqMod N (∑ c : Fin 5, ((3 : ℝ) • (ckAh init c ⊛ ckAh init c)) ⊛ ckBh init c) 0
        rw [heq]; intro n hn; simp [h2 n hn]
  intro r
  have hAhx : ∀ c : Fin 5, bxderiv (ckAh init c) =
      ckAtx init c + ckMu init ⊛ ckBhx init c + bxderiv (ckMu init) ⊛ ckBh init c := fun c => by
    change bxderiv (ckAt init c + ckMu init ⊛ ckBh init c) = _
    rw [bxderiv_add, bxderiv_bmul, bxderiv_ckAt, bxderiv_ckBh]; abel
  have hsplit : ∑ c : Fin 5, ckM4 init r c ⊛ bxderiv (ckAh init c) =
      (∑ c : Fin 5, ckM4 init r c ⊛ ckAtx init c) +
      ckMu init ⊛ (∑ c : Fin 5, ckM4 init r c ⊛ ckBhx init c) +
      bxderiv (ckMu init) ⊛ (∑ c : Fin 5, ckM4 init r c ⊛ ckBh init c) := by
    simp_rw [hAhx, bmul_add, Finset.sum_add_distrib]
    congr 1
    · congr 1
      rw [bmul_sum]; apply Finset.sum_congr rfl; intro c _
      rw [← bmul_assoc, bmul_comm (ckM4 init r c) (ckMu init), bmul_assoc]
    · rw [bmul_sum]; apply Finset.sum_congr rfl; intro c _
      rw [← bmul_assoc, bmul_comm (ckM4 init r c) (bxderiv (ckMu init)), bmul_assoc]
  rw [hsplit]
  intro n hn
  simp only [Pi.add_apply, hAtx_row r n hn, bmul_eq_zero_of_right_le (hM4_Bh r) n hn, add_zero]
  change (ckR init r - ckMu init ⊛ ∑ c : Fin 5, ckM4 init r c ⊛ ckBhx init c) n +
    (ckMu init ⊛ ∑ c : Fin 5, ckM4 init r c ⊛ ckBhx init c) n = ckR init r n
  simp only [Pi.sub_apply, sub_add_cancel]

/-- Six-step algebraic preservation theorem: all 6 constraints hold to ALL orders `n : ℕ`. -/
theorem ck_constraints (init : InitData) :
    ckI1 init = 0 ∧ ckI2 init = 0 ∧ ckI3 init = 0 ∧
    ckI4 init = 0 ∧ ckI5 init = 0 ∧ ckI6 init = 0 := by
  suffices h : ∀ N : ℕ, EqMod N (ckI1 init) 0 ∧ EqMod N (ckI2 init) 0 ∧ EqMod N (ckI3 init) 0 ∧
      EqMod N (ckI4 init) 0 ∧ EqMod N (ckI5 init) 0 ∧ EqMod N (ckI6 init) 0 by
    refine ⟨funext fun n => (h n).1 n le_rfl, funext fun n => (h n).2.1 n le_rfl,
      funext fun n => (h n).2.2.1 n le_rfl, funext fun n => (h n).2.2.2.1 n le_rfl,
      funext fun n => (h n).2.2.2.2.1 n le_rfl, funext fun n => (h n).2.2.2.2.2 n le_rfl⟩
  intro N
  induction N with
  | zero =>
    obtain ⟨z1, z2, z3, z4, z5, z6⟩ := ckI_base_zero init
    refine ⟨fun n hn => by rw [Nat.le_zero.mp hn]; exact z1,
      fun n hn => by rw [Nat.le_zero.mp hn]; exact z2,
      fun n hn => by rw [Nat.le_zero.mp hn]; exact z3,
      fun n hn => by rw [Nat.le_zero.mp hn]; exact z4,
      fun n hn => by rw [Nat.le_zero.mp hn]; exact z5,
      fun n hn => by rw [Nat.le_zero.mp hn]; exact z6⟩
  | succ N ih =>
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih
    have hM4 := M4_mul_Ahx_eq_R_le init h1 h2 h3 h4 h5 h6
    let Ah := ckAh init; let Bh := ckBh init; let Bhx := ckBhx init
    let Ahx : Fin 5 → BiSeries := fun i => bxderiv (Ah i)
    let Ahs : Fin 5 → BiSeries := fun i => bsderiv (Ah i)
    let Bhs : Fin 5 → BiSeries := fun i => bsderiv (Bh i)
    have hM4' : ∀ r : Fin 4, EqMod N (∑ c : Fin 5, ckM4 init r c ⊛ Ahx c) (ckR init r) := hM4
    -- Helper: lift `EqMod N f 0` and `(bxderiv f) N = 0` to `EqMod (N + 1) f 0`
    have lift : ∀ {f : BiSeries}, EqMod N f 0 → bxderiv f N = 0 → EqMod (N + 1) f 0 := by
      intro f hf hdx n hn
      by_cases hle : n ≤ N
      · exact hf n hle
      · have hn1 : n = N + 1 := by omega
        subst hn1
        have hne : ((N + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)
        funext k
        have hk := congr_fun hdx k
        simp only [bxderiv, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk ⊢
        exact (mul_eq_zero.mp hk).resolve_left hne
    -- 1. `bxderiv I1 = 0` at `N`
    have hdx1 : bxderiv (ckI1 init) N = 0 := by
      have heq : bxderiv (ckI1 init) = ∑ c : Fin 5, ckM4 init 3 c ⊛ Ahx c := by
        unfold ckI1
        rw [bxderiv_sub, bxderiv_bP, bxderiv_bsvar, sub_zero]
        unfold bT; rw [Finset.smul_sum]; apply Finset.sum_congr rfl; intro c _
        simp only [ckM4, mkM4, bmul_const_left]; rfl
      rw [heq]; exact hM4' 3 N le_rfl
    -- 2. `bxderiv I2 = 0` at `N`
    have hdx2 : bxderiv (ckI2 init) N = 0 := by
      have heq : bxderiv (ckI2 init) = (∑ c : Fin 5, ckM4 init 2 c ⊛ Ahx c) + bT Ah Ah Bhx := by
        unfold ckI2
        rw [bxderiv_bT]
        have hsym : bT Ahx Ah Bh + bT Ah Ahx Bh = ∑ c : Fin 5, ckM4 init 2 c ⊛ Ahx c := by
          unfold bT; rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro c _
          simp only [ckM4, mkM4, bmul_const_left, bmul_assoc, bmul_comm (Ahx c) (Ah c),
            bmul_comm (Ahx c) (Bh c)]
          funext n k; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        have hbh : (fun i => bxderiv (Bh i)) = Bhx := funext (bxderiv_ckBh init)
        rw [hsym, hbh]
      rw [heq]; simp only [Pi.add_apply, hM4' 2 N le_rfl]
      change -(bT Ah Ah Bhx N) + bT Ah Ah Bhx N = 0
      abel
    -- 3. `bxderiv I3 = 0` at `N`
    have hdx3 : bxderiv (ckI3 init) N = 0 := by
      have heq : bxderiv (ckI3 init) = (∑ c : Fin 5, ckM4 init 0 c ⊛ Ahx c) + (2 : ℝ) • bT Ah Bh Bhx := by
        unfold ckI3
        rw [bxderiv_bT]
        have h0 : bT Ahx Bh Bh = ∑ c : Fin 5, ckM4 init 0 c ⊛ Ahx c := by
          unfold bT; apply Finset.sum_congr rfl; intro c _
          change (Ahx c ⊛ Bh c) ⊛ Bh c = (Bh c ⊛ Bh c) ⊛ Ahx c
          rw [bmul_assoc, bmul_comm (Ahx c)]
        have hbh : (fun i => bxderiv (Bh i)) = Bhx := funext (bxderiv_ckBh init)
        rw [h0, hbh, bT_sym2 Ah Bhx Bh]
        funext n k; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [heq]; simp only [Pi.add_apply, hM4' 0 N le_rfl]
      change ((-2 : ℝ) • bT Ah Bh Bhx) N + ((2 : ℝ) • bT Ah Bh Bhx) N = 0
      funext k; simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]; ring
    -- 4. `bxderiv I4 = 0` at `N`
    have hdx4 : bxderiv (ckI4 init) N = 0 := by
      have hBBAH : EqMod N (bT Bh Bh Ahs) 0 := by
        have h3' := eqMod_bsderiv_zero h3
        have heq : bT Bh Bh Ahs = bsderiv (ckI3 init) - (2 : ℝ) • ckI5 init := by
          unfold ckI3 ckI5
          rw [bsderiv_bT, bT_sym1 Ahs Bh Bh, bT_sym2 Bh Ahs Bh, bT_sym2 Bh Bh Ahs, bT_sym2 Ah Bhs Bh]
          funext n k; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
        rw [heq]; intro n hn; simp [h3' n hn, h5 n hn]
      have heq : bxderiv (ckI4 init) =
          (3 : ℝ) • ((bconst 1 - bsvar ⊛ bsvar) ⊛ bT Bh Bh Ahs) + bsvar ⊛ ckI3 init := by
        unfold ckI4 ckI3
        rw [bxderiv_bP]
        have hbh : (fun i => bxderiv (Bh i)) = Bhx := funext (bxderiv_ckBh init)
        rw [hbh]
        unfold bT
        simp only [Finset.smul_sum, bmul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro c _
        have hls : Bhx c = (bconst 1 - bsvar ⊛ bsvar) ⊛ Ahs c + (1 / 3 : ℝ) • (bsvar ⊛ Ah c) := by
          change bLs (Ah c) = _; rw [bLs_eq, sub_bmul, bconst_one_bmul]
        rw [hls, bmul_add, bmul_const_right, _root_.smul_add, smul_smul]
        norm_num
        congr 1
        · congr 1
          rw [bmul_comm (Bh c ⊛ Bh c), bmul_assoc, bmul_comm (Ahs c)]
        · rw [bmul_comm (Bh c ⊛ Bh c), bmul_assoc, ← bmul_assoc (Ah c)]
      rw [heq]; simp only [Pi.add_apply, Pi.smul_apply,
        bmul_eq_zero_of_right_le hBBAH N le_rfl, bmul_eq_zero_of_right_le h3 N le_rfl,
        _root_.smul_zero, add_zero]
    -- 5. `bxderiv I6 = 0` at `N`
    have hdx6 : bxderiv (ckI6 init) N = 0 := by
      have hT_const : EqMod N (bT Ah Ah Bhx) (bconst (1 / 3 : ℝ)) := by
        have heq : bT Ah Ah Bhx =
            (1 / 3 : ℝ) • ((bconst 1 - bsvar ⊛ bsvar) ⊛ bsderiv (bP Ah) + bsvar ⊛ bP Ah) := by
          rw [bsderiv_bP]
          unfold bT bP
          simp only [bmul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro c _
          have hls : Bhx c = (bconst 1 - bsvar ⊛ bsvar) ⊛ Ahs c + (1 / 3 : ℝ) • (bsvar ⊛ Ah c) := by
            change bLs (Ah c) = _; rw [bLs_eq, sub_bmul, bconst_one_bmul]
          rw [hls, bmul_add, bmul_const_right, bmul_const_right, _root_.smul_add, smul_smul]
          norm_num
          congr 1
          · rw [bmul_comm (Ah c ⊛ Ah c), bmul_assoc, bmul_comm (Ahs c)]
          · congr 1
            rw [bmul_comm (Ah c ⊛ Ah c), bmul_assoc, bmul_comm (Ah c)]
        rw [heq]
        have hP : EqMod N (bP Ah) bsvar := eqMod_of_sub_eq_zero h1
        have hP' : EqMod N (bsderiv (bP Ah)) (bconst 1) := by
          have := eqMod_bsderiv hP; rwa [bsderiv_bsvar] at this
        have hstep := eqMod_smul (1 / 3 : ℝ)
          (eqMod_add (eqMod_bmul (eqMod_refl N (bconst 1 - bsvar ⊛ bsvar)) hP')
            (eqMod_bmul (eqMod_refl N bsvar) hP))
        have hsimp : (1 / 3 : ℝ) • ((bconst 1 - bsvar ⊛ bsvar) ⊛ bconst 1 + bsvar ⊛ bsvar) =
            bconst (1 / 3 : ℝ) := by
          rw [bmul_bconst_one, sub_add_cancel]
          funext n k
          by_cases hn0 : n = 0 <;> by_cases hk0 : k = 0 <;> simp [bconst, bconstS, sconst, hn0, hk0]
        rwa [hsimp] at hstep
      have hT_der : EqMod N (bsderiv (bT Ah Ah Bhx)) 0 := by
        have h := eqMod_bsderiv hT_const
        rwa [bsderiv_bconst] at h
      have hsplit : bxderiv (ckI6 init) =
          -(2 : ℝ) • (bxderiv (ckMu init) ⊛ ckI5 init) - bsderiv (bT Ah Ah Bhx) := by
        unfold ckI6 ckI5
        rw [bxderiv_sub, bxderiv_ckq, bxderiv_bT, bsderiv_bT]
        have hA_diff : ∀ i, Ahx i = (ckAtx init i + ckMu init ⊛ Bhx i) + bxderiv (ckMu init) ⊛ Bh i :=
          fun i => by
            change bxderiv (ckAt init i + ckMu init ⊛ Bh i) = _
            rw [bxderiv_add, bxderiv_bmul, bxderiv_ckAt, bxderiv_ckBh]; abel
        have h2Ahx : bT Ahx Ah Bhs + bT Ah Ahx Bhs =
            (2 : ℝ) • bT Ah (fun i => ckAtx init i + ckMu init ⊛ Bhx i) Bhs +
            (2 : ℝ) • (bxderiv (ckMu init) ⊛ bT Ah Bh Bhs) := by
          rw [bT_sym1 Ahx Ah Bhs]
          have hadd : bT Ah Ahx Bhs =
              bT Ah (fun i => ckAtx init i + ckMu init ⊛ Bhx i) Bhs +
              bxderiv (ckMu init) ⊛ bT Ah Bh Bhs := by
            rw [← bT_bmul_mid Ah Bh Bhs (bxderiv (ckMu init)), ← bT_add_mid]
            congr 1; funext i; exact hA_diff i
          rw [hadd]
          funext n k; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        have h2Ahs : bT Ahs Ah Bhx + bT Ah Ahs Bhx = (2 : ℝ) • bT Ah Ahs Bhx := by
          rw [bT_sym1 Ahs Ah Bhx]; funext n k; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        have hcomm : (fun i => bxderiv (Bhs i)) = fun i => bsderiv (Bhx i) := funext fun i => by
          change bxderiv (bsderiv (Bh i)) = bsderiv (Bhx i)
          rw [bxderiv_bsderiv, bxderiv_ckBh]
        rw [h2Ahx, h2Ahs, hcomm]
        change (2 : ℝ) • bT Ah (fun i => ckAtx init i + ckMu init ⊛ Bhx i) Bhs -
          (2 : ℝ) • bT Ah Ahs Bhx -
          ((2 : ℝ) • bT Ah (fun i => ckAtx init i + ckMu init ⊛ Bhx i) Bhs +
           (2 : ℝ) • (bxderiv (ckMu init) ⊛ bT Ah Bh Bhs) +
           bT Ah Ah (fun i => bsderiv (Bhx i))) = _
        funext n k; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rw [hsplit]
      simp only [Pi.sub_apply, Pi.smul_apply,
        bmul_eq_zero_of_right_le h5 N le_rfl, hT_der N le_rfl, _root_.smul_zero, Pi.zero_apply, sub_zero]
    -- 6. `bxderiv I5 = 0` at `N`
    have hdx5 : bxderiv (ckI5 init) N = 0 := by
      -- First express `q = -2 T(Ah, Ah', Bh) mod x^(N+1)` using `I6` and `bsderiv I2`
      have hq_eq : EqMod N (ckq init) ((-2 : ℝ) • bT Ah Ahs Bh) := by
        have hq_T : EqMod N (ckq init) (bT Ah Ah Bhs) := eqMod_of_sub_eq_zero h6
        have h2' := eqMod_bsderiv_zero h2
        have heq : bT Ah Ah Bhs = bsderiv (ckI2 init) - (2 : ℝ) • bT Ah Ahs Bh := by
          unfold ckI2
          rw [bsderiv_bT, bT_sym1 Ahs Ah Bh]
          funext n k; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
        refine eqMod_trans hq_T ?_
        rw [heq]; intro n hn; simp only [Pi.sub_apply, h2' n hn, Pi.zero_apply, zero_sub, Pi.smul_apply]
        funext k; simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; ring
      have hq_der : EqMod N ((1 / 2 : ℝ) • bsderiv (ckq init))
          (-(bT Ahs Ahs Bh + bT Ah (fun i => bsderiv (Ahs i)) Bh + bT Ah Ahs Bhs)) := by
        have h := eqMod_smul (1 / 2 : ℝ) (eqMod_bsderiv hq_eq)
        rw [bsderiv_smul_const, bsderiv_bT, smul_smul] at h
        have hneg : ((1 / 2 : ℝ) * -2) • (bT Ahs Ahs Bh + bT Ah (fun i => bsderiv (Ahs i)) Bh + bT Ah Ahs Bhs) =
            -(bT Ahs Ahs Bh + bT Ah (fun i => bsderiv (Ahs i)) Bh + bT Ah Ahs Bhs) := by
          funext n k; simp only [Pi.smul_apply, Pi.neg_apply, smul_eq_mul]; ring
        rwa [hneg] at h
      -- Compute `bsderiv (Bhx i) = (1 - s^2) Ah'' - (5/3) s Ah' + (1/3) Ah`
      have hbs_Bhx : ∀ i, bsderiv (Bhx i) =
          (bconst 1 - bsvar ⊛ bsvar) ⊛ bsderiv (Ahs i) - (5 / 3 : ℝ) • (bsvar ⊛ Ahs i) +
          (1 / 3 : ℝ) • Ah i := fun i => by
        change bsderiv (bLs (Ah i)) = _
        rw [bLs_eq, bsderiv_add, bsderiv_sub, bsderiv_bmul, bsderiv_bmul, bsderiv_smul_const,
            bsderiv_bmul, bsderiv_bsvar, bconst_one_bmul, bmul_bconst_one, sub_bmul, bconst_one_bmul,
            add_bmul, bconst_one_bmul]
        change bsderiv (Ahs i) - (bsvar ⊛ Ahs i + bsvar ⊛ Ahs i + (bsvar ⊛ bsvar) ⊛ bsderiv (Ahs i)) +
          (1 / 3 : ℝ) • (Ah i + bsvar ⊛ Ahs i) =
          bsderiv (Ahs i) - (bsvar ⊛ bsvar) ⊛ bsderiv (Ahs i) - (5 / 3 : ℝ) • (bsvar ⊛ Ahs i) + (1 / 3 : ℝ) • Ah i
        funext n k; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      have hT_Bhxs : bT Ah Bh (fun i => bsderiv (Bhx i)) =
          (bconst 1 - bsvar ⊛ bsvar) ⊛ bT Ah (fun i => bsderiv (Ahs i)) Bh -
          (5 / 3 : ℝ) • (bsvar ⊛ bT Ah Bh Ahs) + (1 / 3 : ℝ) • ckI2 init := by
        unfold ckI2 bT
        simp only [bmul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro i _
        rw [hbs_Bhx i, bmul_add, bmul_sub, bmul_const_right, bmul_const_right]
        congr 1
        · congr 1
          · rw [bmul_comm (Ah i ⊛ Bh i), bmul_assoc (bconst 1 - bsvar ⊛ bsvar)]
            congr 1
            rw [bmul_comm (bsderiv (Ahs i)), bmul_assoc, bmul_comm (Bh i), ← bmul_assoc]
          · congr 1
            rw [bmul_comm (Ah i ⊛ Bh i), bmul_assoc bsvar, bmul_comm (Ahs i)]
        · rw [bmul_assoc, bmul_comm (Bh i) (Ah i), ← bmul_assoc]
      have h5_exp : bxderiv (ckI5 init) =
          (∑ c : Fin 5, ckM4 init 1 c ⊛ Ahx c) + bT Ah Bhx Bhs +
          bT Ah Bh (fun i => bsderiv (Bhx i)) := by
        unfold ckI5
        rw [bxderiv_bT]
        have h1row : bT Ahx Bh Bhs = ∑ c : Fin 5, ckM4 init 1 c ⊛ Ahx c := by
          unfold bT; apply Finset.sum_congr rfl; intro c _
          change (Ahx c ⊛ Bh c) ⊛ Bhs c = (Bh c ⊛ Bhs c) ⊛ Ahx c
          rw [bmul_assoc, bmul_comm (Ahx c)]
        have hbh : (fun i => bxderiv (Bh i)) = Bhx := funext (bxderiv_ckBh init)
        have hcomm : (fun i => bxderiv (Bhs i)) = fun i => bsderiv (Bhx i) := funext fun i => by
          change bxderiv (bsderiv (Bh i)) = bsderiv (Bhx i)
          rw [bxderiv_bsderiv, bxderiv_ckBh]
        rw [h1row, hbh, hcomm]
      rw [h5_exp]
      have hstep : EqMod N (bxderiv (ckI5 init))
          ((bconst 1 - bsvar ⊛ bsvar) ⊛
            (bT Ahs Ahs Bh + bT Ah Ahs Bhs + (1 / 2 : ℝ) • bsderiv (ckq init) +
              bT Ah (fun i => bsderiv (Ahs i)) Bh) + (1 / 3 : ℝ) • ckI2 init) := by
        rw [h5_exp, hT_Bhxs]
        refine eqMod_trans (eqMod_add (eqMod_add (hM4' 1) (eqMod_refl N _)) (eqMod_refl N _)) ?_
        have hcancel : ckR init 1 + bT Ah Bhx Bhs +
            ((bconst 1 - bsvar ⊛ bsvar) ⊛ bT Ah (fun i => bsderiv (Ahs i)) Bh -
              (5 / 3 : ℝ) • (bsvar ⊛ bT Ah Bh Ahs) + (1 / 3 : ℝ) • ckI2 init) =
            (bconst 1 - bsvar ⊛ bsvar) ⊛
              (bT Ahs Ahs Bh + bT Ah Ahs Bhs + (1 / 2 : ℝ) • bsderiv (ckq init) +
                bT Ah (fun i => bsderiv (Ahs i)) Bh) + (1 / 3 : ℝ) • ckI2 init := by
          change (-(bT Ah Bhx Bhs) +
            (bconst 1 - bsvar ⊛ bsvar) ⊛ (bT Ahs Ahs Bh + bT Ah Ahs Bhs + (1 / 2 : ℝ) • bsderiv (ckq init)) +
            (5 / 3 : ℝ) • (bsvar ⊛ bT Ah Bh Ahs)) + bT Ah Bhx Bhs +
            ((bconst 1 - bsvar ⊛ bsvar) ⊛ bT Ah (fun i => bsderiv (Ahs i)) Bh -
              (5 / 3 : ℝ) • (bsvar ⊛ bT Ah Bh Ahs) + (1 / 3 : ℝ) • ckI2 init) = _
          rw [bmul_add (bconst 1 - bsvar ⊛ bsvar) (bT Ahs Ahs Bh + bT Ah Ahs Bhs + (1 / 2 : ℝ) • bsderiv (ckq init))]
          abel
        rw [hcancel]; exact eqMod_refl N _
      have hinner : EqMod N (bT Ahs Ahs Bh + bT Ah Ahs Bhs + (1 / 2 : ℝ) • bsderiv (ckq init) +
          bT Ah (fun i => bsderiv (Ahs i)) Bh) 0 := by
        intro n hn
        simp only [Pi.add_apply, hq_der n hn, Pi.neg_apply, Pi.zero_apply]
        funext k; simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply]; ring
      have hfull := hstep N le_rfl
      rw [h5_exp] at hfull
      rw [hfull]
      simp only [Pi.add_apply, Pi.smul_apply,
        bmul_eq_zero_of_right_le hinner N le_rfl, h2 N le_rfl, Pi.zero_apply, _root_.smul_zero, add_zero]
    exact ⟨lift h1 hdx1, lift h2 hdx2, lift h3 hdx3, lift h4 hdx4, lift h5 hdx5, lift h6 hdx6⟩

/-! ### Part F: Analytic solution of the compactified 5-component PDE on `(-ε, ε) × (-11/8, 11/8)` -/

theorem exists_ck_solution :
    ∃ (ε : ℝ) (Ah Bh : ℝ × ℝ → Fin 5 → ℝ),
      0 < ε ∧
      (∀ i z, |z.1| < ε → |z.2| < 11 / 8 → ContDiffAt ℝ (⊤ : ℕ∞) (fun w => Ah w i) z) ∧
      (∀ i z, |z.1| < ε → |z.2| < 11 / 8 → ContDiffAt ℝ (⊤ : ℕ∞) (fun w => Bh w i) z) ∧
      (∀ z, |z.1| < ε → |z.2| < 11 / 8 →
        (∑ i : Fin 5, (Ah z i) ^ 3 = z.2) ∧
        (∑ i : Fin 5, (Ah z i) ^ 2 * Bh z i = 0) ∧
        (∑ i : Fin 5, Ah z i * (Bh z i) ^ 2 = 0) ∧
        (∑ i : Fin 5, (Bh z i) ^ 3 = 0)) ∧
      (∀ i z, |z.1| < ε → |z.2| < 11 / 8 →
        fderiv ℝ (fun w => Bh w i) z (1, 0) =
          (1 - z.2 ^ 2) * fderiv ℝ (fun w => Ah w i) z (0, 1) + (1 / 3 : ℝ) * z.2 * Ah z i) := by
  obtain ⟨init⟩ := exists_initData
  obtain ⟨ε, hε, hAh_geo0, hBh_geo0⟩ := ck_convergence init
  have hr1 : (r0 + R0) / 2 = (11 / 8 : ℝ) := by unfold r0 R0; norm_num
  have hAh_geo : ∀ i, GeoBound (ckAh init i) (11 / 8) ε := fun i => hr1 ▸ hAh_geo0 i
  have hBh_geo : ∀ i, GeoBound (ckBh init i) (11 / 8) ε := fun i => hr1 ▸ hBh_geo0 i
  obtain ⟨hI1, hI2, hI3, hI4, _, _⟩ := ck_constraints init
  refine ⟨ε, fun w i => beval (ckAh init i) w, fun w i => beval (ckBh init i) w, hε,
    fun i z hx hs => contDiffAt_beval (hAh_geo i) hx hs,
    fun i z hx hs => contDiffAt_beval (hBh_geo i) hx hs, ?_, ?_⟩
  · intro z hx hs
    have hsle : |z.2| ≤ 11 / 8 := hs.le
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hP : bP (ckAh init) = bsvar := sub_eq_zero.mp hI1
      have h := congr_arg (fun f => beval f z) hP
      rw [beval_bP hAh_geo hx hsle, beval_bsvar] at h
      exact h
    · have h := congr_arg (fun f => beval f z) hI2
      rw [ckI2, beval_bT hAh_geo hAh_geo hBh_geo hx hsle, beval_zero] at h
      simpa [sq] using h
    · have h := congr_arg (fun f => beval f z) hI3
      rw [ckI3, beval_bT hAh_geo hBh_geo hBh_geo hx hsle, beval_zero] at h
      simpa [sq, mul_assoc] using h
    · have h := congr_arg (fun f => beval f z) hI4
      rw [ckI4, beval_bP hBh_geo hx hsle, beval_zero] at h
      exact h
  · intro i z hx hs
    have hfd_B := hasFDerivAt_beval (hBh_geo i) hx hs
    have hfd_A := hasFDerivAt_beval (hAh_geo i) hx hs
    have hBx : fderiv ℝ (fun w => beval (ckBh init i) w) z (1, 0) = beval (bxderiv (ckBh init i)) z := by
      rw [hfd_B.fderiv]; simp
    have hAs : fderiv ℝ (fun w => beval (ckAh init i) w) z (0, 1) = beval (bsderiv (ckAh init i)) z := by
      rw [hfd_A.fderiv]; simp
    rw [hBx, hAs, bxderiv_ckBh]
    change beval (bLs (ckAh init i)) z = _
    rw [bLs_eq]
    -- Evaluate `bLs (ckAh init i)` at `z` using intermediate radius `|z.2| < r' < 11/8` and `|z.1| < ε' < ε`
    let r' := (|z.2| + 11 / 8) / 2
    have hr'_lo : |z.2| < r' := by simp only [r']; linarith
    have hr'_hi : r' < 11 / 8 := by simp only [r']; linarith
    have hr'_pos : 0 < r' := lt_of_le_of_lt (abs_nonneg _) hr'_lo
    let ε' := (|z.1| + ε) / 2
    have hε'_lo : |z.1| < ε' := by simp only [ε']; linarith
    have hε'_hi : ε' < ε := by simp only [ε']; linarith
    have hε'_pos : 0 < ε' := lt_of_le_of_lt (abs_nonneg _) hε'_lo
    have hAh_r' : GeoBound (ckAh init i) r' ε :=
      geoBound_mono hr'_pos hr'_hi.le hε le_rfl (hAh_geo i)
    have hAhs_r' : GeoBound (bsderiv (ckAh init i)) r' ε :=
      geoBound_bsderiv hr'_pos hr'_hi (hAh_geo i)
    have hsvar_r' : GeoBound bsvar r' ε := by
      refine ⟨hr'_pos, hε, r', hr'_pos.le, fun n => ?_⟩
      cases n with
      | zero =>
        simp only [bsvar, bconstS, ↓reduceIte, pow_zero, mul_one]
        exact ⟨wmem_svar r', by rw [wnorm_svar]⟩
      | succ n =>
        simp only [bsvar, bconstS, Nat.succ_ne_zero, ↓reduceIte]
        exact ⟨wmem_zero r', by rw [wnorm_zero, zero_mul]; exact hr'_pos.le⟩
    have hsvar2_r' : GeoBound (bsvar ⊛ bsvar) r' ε' :=
      geoBound_bmul hε'_pos hε'_hi hsvar_r' hsvar_r'
    have hAhs_r'ε' : GeoBound (bsderiv (ckAh init i)) r' ε' :=
      geoBound_mono hr'_pos le_rfl hε'_pos hε'_hi.le hAhs_r'
    have hAh_r'ε' : GeoBound (ckAh init i) r' ε' :=
      geoBound_mono hr'_pos le_rfl hε'_pos hε'_hi.le hAh_r'
    have hsvar_r'ε' : GeoBound bsvar r' ε' :=
      geoBound_mono hr'_pos le_rfl hε'_pos hε'_hi.le hsvar_r'
    let ε'' := (|z.1| + ε') / 2
    have hε''_lo : |z.1| < ε'' := by simp only [ε'']; linarith
    have hε''_hi : ε'' < ε' := by simp only [ε'']; linarith
    have hε''_pos : 0 < ε'' := lt_of_le_of_lt (abs_nonneg _) hε''_lo
    have hterm1 : GeoBound ((bsvar ⊛ bsvar) ⊛ bsderiv (ckAh init i)) r' ε'' :=
      geoBound_bmul hε''_pos hε''_hi hsvar2_r' hAhs_r'ε'
    have hterm2 : GeoBound (bsvar ⊛ ckAh init i) r' ε'' :=
      geoBound_bmul hε''_pos hε''_hi hsvar_r'ε' hAh_r'ε'
    have hsub : GeoBound (bsderiv (ckAh init i) - (bsvar ⊛ bsvar) ⊛ bsderiv (ckAh init i)) r' ε'' := by
      have ⟨_, _, M1, hM1, hb1⟩ := geoBound_mono hr'_pos le_rfl hε''_pos hε''_hi.le hAhs_r'ε'
      have ⟨_, _, M2, hM2, hb2⟩ := hterm1
      refine ⟨hr'_pos, hε''_pos, M1 + M2, by linarith, fun n => ?_⟩
      refine ⟨wmem_sub hr'_pos.le (hb1 n).1 (hb2 n).1, ?_⟩
      calc wnorm r' ((bsderiv (ckAh init i) - (bsvar ⊛ bsvar) ⊛ bsderiv (ckAh init i)) n) * ε'' ^ n
          ≤ (wnorm r' (bsderiv (ckAh init i) n) +
              wnorm r' (((bsvar ⊛ bsvar) ⊛ bsderiv (ckAh init i)) n)) * ε'' ^ n :=
            mul_le_mul_of_nonneg_right (wnorm_sub hr'_pos.le (hb1 n).1 (hb2 n).1) (pow_nonneg hε''_pos.le n)
        _ = wnorm r' (bsderiv (ckAh init i) n) * ε'' ^ n +
              wnorm r' (((bsvar ⊛ bsvar) ⊛ bsderiv (ckAh init i)) n) * ε'' ^ n := add_mul _ _ _
        _ ≤ M1 + M2 := add_le_add (hb1 n).2 (hb2 n).2
    have hsmul : GeoBound ((1 / 3 : ℝ) • (bsvar ⊛ ckAh init i)) r' ε'' := by
      have ⟨_, _, M2, hM2, hb2⟩ := hterm2
      refine ⟨hr'_pos, hε''_pos, (1 / 3 : ℝ) * M2, by positivity, fun n => ?_⟩
      refine ⟨wmem_smul_const _ (hb2 n).1, ?_⟩
      rw [Pi.smul_apply, wnorm_smul_const, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3), mul_assoc]
      exact mul_le_mul_of_nonneg_left (hb2 n).2 (by norm_num)
    rw [beval_add hsub hsmul hε''_lo hr'_lo.le,
        beval_sub (geoBound_mono hr'_pos le_rfl hε''_pos hε''_hi.le hAhs_r'ε') hterm1 hε''_lo hr'_lo.le,
        beval_bmul hsvar2_r' hAhs_r'ε' hε'_lo hr'_lo.le,
        beval_bmul hsvar_r' hsvar_r' hx hr'_lo.le,
        beval_smul_const,
        beval_bmul hsvar_r'ε' hAh_r'ε' hε'_lo hr'_lo.le,
        beval_bsvar]
    ring

end Wave3.Width.CK
