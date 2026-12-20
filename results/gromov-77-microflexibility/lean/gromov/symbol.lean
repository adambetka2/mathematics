module

public import gromov.product
public import gromov.pencil

@[expose] public section

/-! Principal terms of the reversed adjoint equation. A symmetric slot is
represented once, using full weight on diagonal entries and half weight on
each of the two orderings of off-diagonal entries. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Jets

variable {n k : ℕ} {K : Type} [Field K]

def deg (a : MI n) : ℕ := ∑ i, a i

lemma deg_mono {a b : MI n} (h : a ≤ b) : deg a ≤ deg b :=
  Finset.sum_le_sum (fun i _ => h i)

lemma deg_add (a b : MI n) : deg (a+b) = deg a + deg b := by
  simp [deg, Finset.sum_add_distrib]

lemma deg_step (a : MI n) (i : Fin n) : deg (a+unitMI i) = deg a + 1 := by
  rw [deg_add]
  have h : deg (unitMI i) = 1 := by
    unfold deg
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · simp [unitMI]
    · intro j _ hj
      simp [unitMI, hj]
  rw [h]

lemma times_symm (f z : Scalar n K) (a : MI n) : times f z a = times z f a := by
  induction a using mi_induction generalizing f z with
  | base => simp [mul_comm]
  | step a i ih =>
    rw [times_next, times_next z f, ih (delta i f), ih f (delta i z), add_comm]

lemma times_principal (f z : Scalar n K) (a : MI n)
    (low : ∀ b, deg b < deg a → z b = 0) : times f z a = f 0 * z a := by
  induction a using mi_induction generalizing f z with
  | base => exact times_zero _ _
  | step a i ih =>
    rw [times_next, times_local (delta i f) z a, zero_add, ih f (delta i z)]
    · rfl
    · intro b hb
      exact low (b+unitMI i) (by rw [deg_step, deg_step]; omega)
    · intro b hb
      exact low b (by rw [deg_step]; exact Nat.lt_succ_of_le (deg_mono hb))

def pairIndex (p : SymSlot n) : MI n := unitMI p.out.1 + unitMI p.out.2

lemma pair_degree (p : SymSlot n) : deg (pairIndex p) = 2 := by
  have he (i : Fin n) : deg (unitMI i) = 1 := by
    simpa [show deg (0 : MI n) = 0 by simp [deg]] using deg_step 0 i
  rw [pairIndex, deg_add, he, he]

lemma unit_inj {i j : Fin n} (h : unitMI i = unitMI j) : i = j := by
  have he := congrFun h i
  by_contra hn
  simp [unitMI, hn] at he

lemma pair_injective : Function.Injective (@pairIndex n) := by
  intro p q h
  have he : unitMI p.out.1 + unitMI p.out.2 = unitMI q.out.1 + unitMI q.out.2 := h
  have hl : p.out.1 = q.out.1 ∨ p.out.1 = q.out.2 := by
    by_contra! hne
    have e := congrFun he p.out.1
    simp [unitMI, hne.1, hne.2] at e
  apply (Sym2.mk_fst_out_snd_out p).symm.trans
  refine Eq.trans ?_ (Sym2.mk_fst_out_snd_out q)
  apply Sym2.eq_iff.mpr
  rcases hl with h₁ | h₂
  · rw [h₁] at he
    exact Or.inl ⟨h₁, unit_inj (add_left_cancel he)⟩
  · rw [h₂, add_comm (unitMI q.out.1)] at he
    exact Or.inr ⟨h₂, unit_inj (add_left_cancel he)⟩

abbrev Density (n k : ℕ) := (SymSlot n × Box n (k+1)) → ℝ
abbrev Outputs (n k q : ℕ) := (Fin q × Box n k) → ℝ

def extend (e : Density n k) (p : SymSlot n) (a : MI n) : ℝ :=
  if h : ∀ i, a i < k+1 then e (p, fun i => ⟨a i, h i⟩) else 0

def valueMap (n k : ℕ) : Density n k →ₗ[ℝ] (SymSlot n → ℝ) where
  toFun e p := extend e p 0
  map_add' := by
    intro e f
    funext p
    simp [extend]
  map_smul' := by
    intro r e
    funext p
    simp [extend]

lemma extend_add (e f : Density n k) (p : SymSlot n) :
    extend (e+f) p = extend e p + extend f p := by
  funext a
  unfold extend
  simp only [Pi.add_apply]
  split <;> simp

lemma extend_scale (r : ℝ) (e : Density n k) (p : SymSlot n) :
    extend (r • e) p = r • extend e p := by
  funext a
  unfold extend
  simp only [Pi.smul_apply]
  split <;> simp

/-- Symmetric divergence component at multi-index a. Its principal part is
E(0) contracted with the Hessian of X at derivative order |a|+2. -/
def component (X : Scalar n ℝ) (e : Density n k) (p : SymSlot n) (a : MI n) : ℝ :=
  (times (extend e p) (delta p.out.2 X) (a + unitMI p.out.1) +
   times (extend e p) (delta p.out.1 X) (a + unitMI p.out.2)) / 2

lemma component_top (X : Scalar n ℝ) (e : Density n k) (p : SymSlot n) (a : MI n)
    (h : ∀ c, deg c < deg a + 2 → X c = 0) :
    component X e p a = valueMap n k e p * X (a + pairIndex p) := by
  have h' (i j : Fin n) : times (extend e p) (delta j X) (a + unitMI i) =
      extend e p 0 * X (a + unitMI i + unitMI j) := by
    apply times_principal
    intro c hc
    exact h (c+unitMI j) (by rw [deg_step]; rw [deg_step] at hc; omega)
  unfold component
  rw [h', h', add_right_comm a (unitMI p.out.2)]
  change _ = extend e p 0 * X (a + (unitMI p.out.1 + unitMI p.out.2))
  rw [← add_assoc]
  ring

end Gromov.Jets
end
