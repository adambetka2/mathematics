module

public import MassGap.ScaleAnomaly.DiffusiveIWF

@[expose] public section
noncomputable section
set_option autoImplicit false

open scoped BigOperators

namespace YMMassGap.ScaleAnomaly.LRCommutation

structure BiInvariantGaugeSystem (Idx : Type) [Fintype Idx] (X : Type) where

  XL : Idx → (X → ℝ) → (X → ℝ)

  XR : Idx → (X → ℝ) → (X → ℝ)

  conj : (X → ℝ) → (X → ℝ)
  conj_invol : ∀ f, conj (conj f) = f
  conj_add : ∀ f g, conj (fun x => f x + g x) = fun x => conj f x + conj g x
  conj_smul : ∀ (c : ℝ) f, conj (fun x => c * f x) = fun x => c * conj f x
  conj_mul : ∀ f g, conj (fun x => f x * g x) = fun x => conj f x * conj g x

  comm_LR : ∀ i j f, XL i (XR j f) = XR j (XL i f)

  conj_swap : ∀ i f x, XL i (conj f) x = -conj (XR i f) x

def gammaL {Idx X : Type} [Fintype Idx] (S : BiInvariantGaugeSystem Idx X)
    (f : X → ℝ) (x : X) : ℝ :=
  ∑ i : Idx, (S.XL i f x) ^ 2

def gammaR {Idx X : Type} [Fintype Idx] (S : BiInvariantGaugeSystem Idx X)
    (f : X → ℝ) (x : X) : ℝ :=
  ∑ i : Idx, (S.XR i f x) ^ 2

theorem twisted_lr_carre_du_champ_contraction {Idx X : Type} [Fintype Idx]
    (S : BiInvariantGaugeSystem Idx X) (P : (X → ℝ) → (X → ℝ))
    (hP_sum : ∀ (F : Idx → X → ℝ) (x : X), P (fun y => ∑ i : Idx, F i y) x = ∑ i : Idx, P (F i) x)
    (hP_commL : ∀ i f, S.XL i (P f) = P (S.XL i f))
    (hP_jensen : ∀ g x, (P g x) ^ 2 ≤ P (fun y => (g y) ^ 2) x)
    (f : X → ℝ) (x : X) :
    gammaL S (P f) x ≤ P (gammaL S f) x := by
  unfold gammaL
  rw [hP_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [hP_commL i f]
  exact hP_jensen (S.XL i f) x

def conjEven {Idx X : Type} [Fintype Idx] (S : BiInvariantGaugeSystem Idx X)
    (g : X → ℝ) : X → ℝ :=
  fun x => (1 / 2 : ℝ) * (g x + S.conj g x)

def conjOdd {Idx X : Type} [Fintype Idx] (S : BiInvariantGaugeSystem Idx X)
    (g : X → ℝ) : X → ℝ :=
  fun x => (1 / 2 : ℝ) * (g x - S.conj g x)

lemma conjEven_fixed {Idx X : Type} [Fintype Idx] (S : BiInvariantGaugeSystem Idx X)
    (g : X → ℝ) : S.conj (conjEven S g) = conjEven S g := by
  unfold conjEven
  rw [S.conj_smul, S.conj_add, S.conj_invol]
  ext x; ring

lemma conjOdd_neg {Idx X : Type} [Fintype Idx] (S : BiInvariantGaugeSystem Idx X)
    (g : X → ℝ) : S.conj (conjOdd S g) = fun x => -(conjOdd S g x) := by
  unfold conjOdd
  have hsub : (fun x => g x - S.conj g x) = fun x => g x + (-1 : ℝ) * S.conj g x := by
    ext x; ring
  rw [S.conj_smul, hsub, S.conj_add, S.conj_smul, S.conj_invol]
  ext x; ring

theorem charge_conj_mixed_term_zero {Idx X : Type} [Fintype Idx]
    (S : BiInvariantGaugeSystem Idx X) (avg : (X → ℝ) → ℝ)
    (havg_neg : ∀ h, avg (fun x => -h x) = -avg h)
    (havg_conj : ∀ h, avg (S.conj h) = avg h)
    {f d : X → ℝ} (hf : S.conj f = f) (hd : S.conj d = fun x => -d x) :
    avg (fun x => f x * d x) = 0 := by
  have h1 : avg (S.conj (fun x => f x * d x)) = avg (fun x => f x * d x) :=
    havg_conj _
  have h2 : S.conj (fun x => f x * d x) = fun x => -(f x * d x) := by
    rw [S.conj_mul, hf, hd]
    ext x; ring
  rw [h2, havg_neg] at h1
  linarith

theorem charge_conj_pythagorean_split {Idx X : Type} [Fintype Idx]
    (S : BiInvariantGaugeSystem Idx X) (avg : (X → ℝ) → ℝ)
    (havg_add : ∀ h₁ h₂, avg (fun x => h₁ x + h₂ x) = avg h₁ + avg h₂)
    (havg_smul : ∀ (c : ℝ) h, avg (fun x => c * h x) = c * avg h)
    (havg_conj : ∀ h, avg (S.conj h) = avg h)
    (g : X → ℝ) :
    avg (fun x => (g x) ^ 2) =
      avg (fun x => (conjEven S g x) ^ 2) + avg (fun x => (conjOdd S g x) ^ 2) := by
  have havg_neg : ∀ h, avg (fun x => -h x) = -avg h := fun h => by
    have := havg_smul (-1) h
    have hfun : (fun x => (-1 : ℝ) * h x) = fun x => -h x := by ext x; ring
    rw [hfun] at this; linarith
  have hsplit : (fun x => (g x) ^ 2) =
      fun x => ((conjEven S g x) ^ 2 + (conjOdd S g x) ^ 2) +
        (2 : ℝ) * (conjEven S g x * conjOdd S g x) := by
    ext x; unfold conjEven conjOdd; ring
  rw [hsplit, havg_add, havg_add, havg_smul,
    charge_conj_mixed_term_zero S avg havg_neg havg_conj (conjEven_fixed S g) (conjOdd_neg S g)]
  ring

theorem charge_conj_dirichlet_swap {Idx X : Type} [Fintype Idx]
    (S : BiInvariantGaugeSystem Idx X) (avg : (X → ℝ) → ℝ)
    (havg_conj : ∀ h, avg (S.conj h) = avg h)
    (f : X → ℝ) :
    avg (gammaL S (S.conj f)) = avg (gammaR S f) := by
  have hconj_sum : ∀ (T : Finset Idx) (F : Idx → X → ℝ),
      S.conj (fun x => ∑ i ∈ T, F i x) = fun x => ∑ i ∈ T, S.conj (F i) x := by
    intro T F
    classical
    refine Finset.induction_on T ?_ fun a s ha ih => ?_
    · have h0 : (fun _ : X => (0 : ℝ)) = fun x => (0 : ℝ) * f x := by ext x; ring
      have := S.conj_smul 0 f
      simpa only [Finset.sum_empty, zero_mul] using this
    · have h1 : (fun x => ∑ i ∈ insert a s, F i x) = fun x => F a x + ∑ i ∈ s, F i x := by
        ext x; exact Finset.sum_insert ha
      rw [h1, S.conj_add, ih]
      ext x; symm; exact Finset.sum_insert ha
  have hpt : gammaL S (S.conj f) = S.conj (gammaR S f) := by
    unfold gammaL gammaR
    rw [hconj_sum]
    ext x
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [S.conj_swap i f x]
    have hsq : (fun y => (S.XR i f y) ^ 2) = fun y => S.XR i f y * S.XR i f y := by
      ext y; ring
    rw [hsq, S.conj_mul]
    ring
  rw [hpt, havg_conj]

theorem abelian_lr_defect_vanishes {Idx X : Type} [Fintype Idx]
    (S : BiInvariantGaugeSystem Idx X) {P_R P_L : (X → ℝ) → (X → ℝ)}
    (hconj_dual : ∀ f, S.conj (P_R f) = P_L f)
    (habelian : P_R = P_L) (f : X → ℝ) :
    conjOdd S (P_R f) = fun _ => 0 := by
  unfold conjOdd
  rw [hconj_dual, habelian]
  ext x; ring

theorem lr_surface_supermodular {F : ℝ → ℝ → ℝ} {a₁ a₂ b₁ b₂ : ℝ}
    (hdec : F a₂ b₁ - F a₂ b₂ ≤ F a₁ b₁ - F a₁ b₂) :
    F a₁ b₂ + F a₂ b₁ ≤ F a₁ b₁ + F a₂ b₂ := by
  linarith

theorem lr_surface_first_half_dominance {F : ℝ → ℝ → ℝ} {t a : ℝ}
    (hsym : ∀ u v, F u v = F v u)
    (hhyp : F a (t - a) = 0)
    (hsuper : F 0 (t - a) + F a 0 ≤ F 0 0 + F a (t - a)) :
    F a 0 + F (t - a) 0 ≤ F 0 0 := by
  rw [hhyp, add_zero, hsym 0 (t - a)] at hsuper
  linarith

end YMMassGap.ScaleAnomaly.LRCommutation
