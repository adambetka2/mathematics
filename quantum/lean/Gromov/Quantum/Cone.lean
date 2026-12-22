module

public import Gromov.Quantum.Susceptibility
public import Gromov.Quantum.Currents

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace
open Gromov.Quantum.Susceptibility Gromov.Quantum.Transfer
namespace Gromov.Quantum.Cone

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K]
  {T : H →L[ℝ] H} {Ω : H}

theorem convex (B : Block T Ω) (x : H) (i : ℕ) :
    ⟪x,T^[i+1] x⟫ - ⟪x,T^[i+2] x⟫ ≤ ⟪x,T^[i] x⟫ - ⟪x,T^[i+1] x⟫ := by
  have hp := nonneg B (x-T x) i
  have hd : T^[i] (x-T x) = T^[i] x - T^[i] (T x) := by
    simp only [← pow_apply_eq_iterate, map_sub]
  rw [hd, inner_sub_left, inner_sub_right, inner_sub_right, B.symm, B.symm,
    ← Function.iterate_succ_apply T i x, ← Function.iterate_succ_apply' T i x,
    ← Function.iterate_succ_apply' T (i+1) x] at hp
  linarith only [hp]

theorem budget (B : Block T Ω) (x : H) (i : ℕ) :
    ((i:ℝ)+1) * (⟪x,T^[i] x⟫ - ⟪x,T^[i+1] x⟫) ≤ ‖x‖^2 - ⟪x,T^[i+1] x⟫ := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.cast_succ]
    linarith only [ih, mul_le_mul_of_nonneg_left (convex B x i)
      (show 0 ≤ (i:ℝ)+1 by positivity)]

def step (T : H →L[ℝ] H) (s : ℕ) : H →L[ℝ] H := T^s - T^(s+1)

theorem step_apply (s : ℕ) (x : H) : step T s x = T^[s] x - T^[s+1] x := by
  simp only [← pow_apply_eq_iterate]
  rfl

theorem step_norm (B : Block T Ω) (s : ℕ) (x : H) :
    ‖step T s x‖ ≤ ((s:ℝ)+1)⁻¹ * ‖x‖ := by
  refine YMMassGap.pos_selfAdj_opNorm_le (step T s) _ (by positivity) ?_ ?_ ?_ x
  · intro u v
    rw [step_apply, step_apply, inner_sub_left, inner_sub_right, move B, move B]
  · intro u
    rw [step_apply, inner_sub_right]
    exact sub_nonneg.mpr (decreasing B u (Nat.le_succ s))
  · intro u
    rw [step_apply, inner_sub_right, le_inv_mul_iff₀ (by positivity : 0 < (s:ℝ)+1)]
    exact (budget B u s).trans (sub_le_self _ (nonneg B u _))

abbrev Grid := ℕ → ℕ → ℝ

def d (f : ℕ → ℝ) (i : ℕ) : ℝ := f i - f (i+1)

def Ray (T : H →L[ℝ] H) (a : ℕ → ℝ) (n : ℕ) (M : ℝ) : Prop :=
  ∃ x y, ‖x‖ * ‖y‖ ≤ M ∧ ∀ i, a i = ⟪x,T^[n+i] y⟫

theorem Ray.bound (B : Block T Ω) {a : ℕ → ℝ} {M : ℝ} (s k : ℕ)
    (h : Ray T a (s*k) M) :
    ∀ i, |d^[k] a i| ≤ (((s:ℝ)+1)⁻¹)^k * M := by
  induction k generalizing a M with
  | zero =>
    obtain ⟨x,y,hxy,ha⟩ := h
    intro i
    rw [Function.iterate_zero_apply, ha, pow_zero, one_mul]
    exact (abs_real_inner_le_norm x _).trans ((mul_le_mul_of_nonneg_left
      (B.iter_contract _ _) (norm_nonneg _)).trans hxy)
  | succ k ih =>
    obtain ⟨x,y,hxy,ha⟩ := h
    have hh : Ray T (d a) (s*k) (((s:ℝ)+1)⁻¹*M) := by
      refine ⟨x,step T s y, ?_, ?_⟩
      · exact (mul_le_mul_of_nonneg_left (step_norm B s y) (norm_nonneg _)).trans
          (by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left hxy (by positivity))
      · intro i
        have hsub (j : ℕ) (u v : H) : T^[j] (u-v) = T^[j] u - T^[j] v := by
          simp only [← pow_apply_eq_iterate, map_sub]
        rw [d, ha, ha, step_apply, hsub, inner_sub_right, ← Function.iterate_add_apply,
          ← Function.iterate_add_apply, Nat.mul_succ]
        congr 3 <;> omega
    intro i
    rw [Function.iterate_succ_apply, pow_succ, mul_assoc]
    exact ih hh i

def row (f : Grid) (i j : ℕ) := f i j - f (i+1) j
def col (f : Grid) (i j : ℕ) := f i j - f i (j+1)
def side (f : Grid) (i j : ℕ) := f (i+1) j - f i (j+1)

theorem row_d (f : Grid) (n i j : ℕ) :
    row^[n] f i j = d^[n] (fun k => f k j) i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply' d, row, d, ih, ih]

theorem col_d (f : Grid) (n i j : ℕ) :
    col^[n] f i j = d^[n] (f i) j := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply' d, col, d, ih, ih]

theorem swap : Function.Commute col row := by
  intro f
  funext i j
  simp only [col, row]
  ring

def Small (f : Grid) (C : ℝ) : Prop := ∀ i j, |f i j| ≤ C

variable {f : Grid} {C : ℝ}

theorem Small.row (h : Small f C) (n : ℕ) : Small (Cone.row^[n] f) (2^n*C) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    intro i j
    rw [Function.iterate_succ_apply', Cone.row, pow_succ']
    exact (abs_sub _ _).trans (by linarith only [ih i j, ih (i+1) j])

theorem Small.col (h : Small f C) (n : ℕ) : Small (Cone.col^[n] f) (2^n*C) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    intro i j
    rw [Function.iterate_succ_apply', Cone.col, pow_succ']
    exact (abs_sub _ _).trans (by linarith only [ih i j, ih i (j+1)])

theorem side_le {n : ℕ}
    (h : ∀ a b, a+b=n → Small (row^[a] (col^[b] f)) C) :
    Small (side^[n] f) (2^n*C) := by
  induction n generalizing f with
  | zero => simpa using h 0 0 rfl
  | succ n ih =>
    have h₁ : Small (side^[n] (col f)) (2^n*C) := by
      apply ih
      intro a b hab
      rw [← Function.iterate_succ_apply]
      exact h _ _ (by omega)
    have h₂ : Small (side^[n] (row f)) (2^n*C) := by
      apply ih
      intro a b hab
      rw [swap.iterate_left b f, ← Function.iterate_succ_apply]
      exact h _ _ (by omega)
    have eq (g : Grid) (m : ℕ) : side^[m+1] g =
        fun i j => side^[m] (col g) i j - side^[m] (row g) i j := by
      induction m with
      | zero => funext i j; simp [side, col, row]
      | succ m hm =>
        funext i j
        rw [Function.iterate_succ_apply', hm, Function.iterate_succ_apply' side m (col g),
          Function.iterate_succ_apply' side m (row g)]
        simp only [side]
        ring
    intro i j
    rw [eq, pow_succ']
    exact (abs_sub _ _).trans (by linarith only [h₁ i j,h₂ i j])

theorem sideways {k : ℕ} (h₁ : Small (row^[k] f) C) (h₂ : Small (col^[k] f) C) :
    Small (side^[2*k] f) (8^k*C) := by
  rw [show (8:ℝ)^k*C = 2^(2*k)*(2^k*C) by
    rw [pow_mul, ← mul_assoc, ← mul_pow]; norm_num]
  apply side_le
  intro a b hab
  by_cases hb : k ≤ b
  · have hh := (h₂.col (b-k)).row a
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hb, ← mul_assoc, ← pow_add,
      show a + (b-k) = k by omega] at hh
    exact hh
  · have ha : k ≤ a := by omega
    have hh := (h₁.row (a-k)).col b
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel ha, swap.iterate_iterate b a f,
      ← mul_assoc, ← pow_add, show b + (a-k) = k by omega] at hh
    exact hh

variable {D : K →L[ℝ] K} {ω : K}

theorem grid (B : Block T Ω) (E : Block D ω) (s k : ℕ) {M : ℝ}
    (ht : ∀ j, Ray T (fun i => f i j) (s*k) M)
    (hd : ∀ i, Ray D (f i) (s*k) M) :
    Small (side^[2*k] f) ((8/((s:ℝ)+1))^k*M) := by
  rw [div_eq_mul_inv, mul_pow, mul_assoc]
  apply sideways
  · intro i j
    rw [row_d]
    exact (ht j).bound B s k i
  · intro i j
    rw [col_d]
    exact (hd i).bound E s k j

def stepBound (s : ℕ) : ℝ := (s : ℝ) ^ s / ((s : ℝ) + 1) ^ (s + 1)

theorem stepBound_nonneg (s : ℕ) : 0 ≤ stepBound s := by
  unfold stepBound; positivity

theorem step_norm_sharp (B : Block T Ω) (s : ℕ) (x : H) :
    ‖step T s x‖ ≤ stepBound s * ‖x‖ := by
  refine YMMassGap.pos_selfAdj_opNorm_le (step T s) (stepBound s) (stepBound_nonneg s) ?_ ?_ ?_ x
  · intro u v
    rw [step_apply, step_apply, inner_sub_left, inner_sub_right, move B, move B]
  · intro u
    rw [step_apply, inner_sub_right]
    exact sub_nonneg.mpr (decreasing B u (Nat.le_succ s))
  · intro u
    rw [step_apply, inner_sub_right]
    rcases (nonneg B u s).eq_or_lt with h0 | hpos
    · have h1 : ⟪u, T^[s + 1] u⟫ = 0 :=
        le_antisymm (h0 ▸ decreasing B u (Nat.le_succ s)) (nonneg B u (s + 1))
      rw [← h0, h1, sub_zero]
      exact mul_nonneg (stepBound_nonneg s) (sq_nonneg _)
    · let r : ℝ := ⟪u, T^[s + 1] u⟫ / ⟪u, T^[s] u⟫
      have hr0 : 0 ≤ r := div_nonneg (nonneg B u (s + 1)) hpos.le
      have hr1 : r ≤ 1 := (div_le_one hpos).mpr (decreasing B u (Nat.le_succ s))
      have hmul_r : ⟪u, T^[s + 1] u⟫ = r * ⟪u, T^[s] u⟫ := (div_mul_cancel₀ _ hpos.ne').symm
      have hpow := moment_power_le B u s
      rw [hmul_r, mul_pow, pow_succ] at hpow
      have hle_a : ⟪u, T^[s] u⟫ ≤ ‖u‖ ^ 2 * r ^ s := by
        have h1 : ⟪u, T^[s] u⟫ * ⟪u, T^[s] u⟫ ^ s ≤ (‖u‖ ^ 2 * r ^ s) * ⟪u, T^[s] u⟫ ^ s := by
          linarith only [hpow]
        exact le_of_mul_le_mul_right h1 (pow_pos hpos s)
      have hsub : ⟪u, T^[s] u⟫ - ⟪u, T^[s + 1] u⟫ = ⟪u, T^[s] u⟫ * (1 - r) := by
        rw [hmul_r]; ring
      rw [hsub]
      calc
        ⟪u, T^[s] u⟫ * (1 - r) ≤ (‖u‖ ^ 2 * r ^ s) * (1 - r) :=
          mul_le_mul_of_nonneg_right hle_a (sub_nonneg.mpr hr1)
        _ = (r ^ s * (1 - r)) * ‖u‖ ^ 2 := by ring
        _ ≤ stepBound s * ‖u‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (pow_mul_one_sub_le_max s hr0 hr1) (sq_nonneg _)

theorem step_norm_sharp_exact (s : ℕ) :
    ∃ (T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (Ω x : EuclideanSpace ℝ (Fin 2)),
      Block T Ω ∧ ⟪x, Ω⟫ = 0 ∧ ‖x‖ = 1 ∧ ‖step T s x‖ = stepBound s * ‖x‖ := by
  let lam : ℝ := (s : ℝ) / ((s : ℝ) + 1)
  have hlam0 : 0 ≤ lam := by positivity
  have hlam1 : lam ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  let diagL : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun v => (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![v.ofLp 0, lam * v.ofLp 1]
      map_add' := fun u v => by ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun c v => by ext i; fin_cases i <;> simp [mul_left_comm] }
  let T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := diagL.toContinuousLinearMap
  let Ω : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 0]
  let x : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, 1]
  have hinner (u v : EuclideanSpace ℝ (Fin 2)) :
      ⟪u, v⟫ = u.ofLp 0 * v.ofLp 0 + u.ofLp 1 * v.ofLp 1 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp [mul_comm]
  have hT_apply (v : EuclideanSpace ℝ (Fin 2)) :
      (T v).ofLp 0 = v.ofLp 0 ∧ (T v).ofLp 1 = lam * v.ofLp 1 := ⟨rfl, rfl⟩
  have hT_iter (k : ℕ) : (T^[k] x).ofLp 0 = 0 ∧ (T^[k] x).ofLp 1 = lam ^ k := by
    induction k with
    | zero => exact ⟨rfl, by simp [x]⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨by rw [(hT_apply _).1, ih.1], by rw [(hT_apply _).2, ih.2, pow_succ']⟩
  have hΩnorm : ‖Ω‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← real_inner_self_eq_norm_sq, hinner]; simp [Ω]
  have hxnorm : ‖x‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← real_inner_self_eq_norm_sq, hinner]; simp [x]
  have hB : Block T Ω := by
    refine ⟨hΩnorm, ?_, ?_, ?_, ?_⟩
    · ext i; fin_cases i <;> simp [T, diagL, Ω]
    · intro u v
      rw [hinner, hinner, (hT_apply u).1, (hT_apply u).2, (hT_apply v).1, (hT_apply v).2]; ring
    · intro u
      rw [hinner, (hT_apply u).1, (hT_apply u).2]
      nlinarith [sq_nonneg (u.ofLp 0), sq_nonneg (u.ofLp 1)]
    · intro u
      rw [hinner, ← real_inner_self_eq_norm_sq, hinner, (hT_apply u).1, (hT_apply u).2]
      nlinarith [sq_nonneg (u.ofLp 1)]
  have horth : ⟪x, Ω⟫ = 0 := by rw [hinner]; simp [x, Ω]
  have hstep : ‖step T s x‖ = stepBound s * ‖x‖ := by
    rw [hxnorm, mul_one, step_apply, ← sq_eq_sq₀ (norm_nonneg _) (stepBound_nonneg s),
      ← real_inner_self_eq_norm_sq, hinner]
    change ((T^[s] x).ofLp 0 - (T^[s + 1] x).ofLp 0) * ((T^[s] x).ofLp 0 - (T^[s + 1] x).ofLp 0) +
      ((T^[s] x).ofLp 1 - (T^[s + 1] x).ofLp 1) * ((T^[s] x).ofLp 1 - (T^[s + 1] x).ofLp 1) =
      stepBound s ^ 2
    rw [(hT_iter s).1, (hT_iter s).2, (hT_iter (s + 1)).1, (hT_iter (s + 1)).2]
    have hdiff : lam ^ s - lam ^ (s + 1) = stepBound s := by
      rw [pow_succ, ← mul_one_sub]
      dsimp only [lam, stepBound]
      have h1 : 1 - (s : ℝ) / ((s : ℝ) + 1) = 1 / ((s : ℝ) + 1) := by field_simp; ring
      rw [h1, div_pow, div_mul_div_comm, mul_one, ← pow_succ]
    rw [sub_self, mul_zero, zero_add, hdiff, sq]
  exact ⟨T, Ω, x, hB, horth, hxnorm, hstep⟩

theorem Ray.bound_sharp (B : Block T Ω) {a : ℕ → ℝ} {M : ℝ} (s k : ℕ)
    (h : Ray T a (s * k) M) :
    ∀ i, |d^[k] a i| ≤ (stepBound s) ^ k * M := by
  induction k generalizing a M with
  | zero =>
    obtain ⟨x, y, hxy, ha⟩ := h
    intro i
    rw [Function.iterate_zero_apply, ha, pow_zero, one_mul]
    exact (abs_real_inner_le_norm x _).trans ((mul_le_mul_of_nonneg_left
      (B.iter_contract _ _) (norm_nonneg _)).trans hxy)
  | succ k ih =>
    obtain ⟨x, y, hxy, ha⟩ := h
    have hh : Ray T (d a) (s * k) (stepBound s * M) := by
      refine ⟨x, step T s y, ?_, ?_⟩
      · exact (mul_le_mul_of_nonneg_left (step_norm_sharp B s y) (norm_nonneg _)).trans
          (by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left hxy (stepBound_nonneg s))
      · intro i
        have hsub (j : ℕ) (u v : H) : T^[j] (u - v) = T^[j] u - T^[j] v := by
          simp only [← pow_apply_eq_iterate, map_sub]
        rw [d, ha, ha, step_apply, hsub, inner_sub_right, ← Function.iterate_add_apply,
          ← Function.iterate_add_apply, Nat.mul_succ]
        congr 3 <;> omega
    intro i
    rw [Function.iterate_succ_apply, pow_succ, mul_assoc]
    exact ih hh i

theorem grid_sharp (B : Block T Ω) (E : Block D ω) (s k : ℕ) {M : ℝ}
    (ht : ∀ j, Ray T (fun i => f i j) (s * k) M)
    (hd : ∀ i, Ray D (f i) (s * k) M) :
    Small (side^[2 * k] f) ((8 * stepBound s) ^ k * M) := by
  rw [mul_pow, mul_assoc]
  apply sideways
  · intro i j
    rw [row_d]
    exact (ht j).bound_sharp B s k i
  · intro i j
    rw [col_d]
    exact (hd i).bound_sharp E s k j

end Gromov.Quantum.Cone
