module

public import MassGap.Torus.Resolution
public import MassGap.Torus.Couplings
public import MassGap.PeriodicSquare

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option linter.unusedSectionVars false
open MeasureTheory Set Real Topology Filter
open Gromov.Quantum.ThermalScale YMMassGap.RigidityStep
open scoped InnerProductSpace

namespace YMMassGap.Torus

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {ν : Measure G} [IsProbabilityMeasure ν] [ν.IsInvInvariant] [ν.IsOpenPosMeasure]
  (A : Action G)

abbrev spaceLaw (ν : Measure G) (a b d : ℕ) : Measure (Slice G (Cube (2*a) (2*b) (2*d))) :=
  links ν (Cube (2*a) (2*b) (2*d) × Fin 3)

abbrev boxStep (ν : Measure G) (a b d : ℕ) :=
  kern A (shift₃ (2*a) (2*b) (2*d)) ν

def resolution (ν : Measure G) [IsProbabilityMeasure ν] [ν.IsInvInvariant] [ν.IsOpenPosMeasure]
    (a b d : ℕ) : Resolution (spaceLaw ν a b d) (boxStep A ν a b d) (kern_cont A _) :=
  Classical.choice (exists_resolution _ (kern_pos A _) (kern_sym A _))

theorem table_exp (a b d : ℕ) {t : ℕ} (ht : 0 < t) :
    exp (table A ν a b d t - t * log ((resolution A ν a b d).top^2)) =
      hs (spaceLaw ν a b d) (chain (spaceLaw ν a b d) (boxStep A ν a b d) t) /
        ((resolution A ν a b d).top^2)^t := by
  have p : 0 < hs (spaceLaw ν a b d) (chain (spaceLaw ν a b d) (boxStep A ν a b d) t) := by
    have h := torus_pos (ν := ν) A (2*a) (2*b) (2*d) (2*t)
    rwa [torus_cyl, part_hs A _ ht] at h
  rw [table_hs A a b d ht, exp_sub, Real.exp_natCast_mul,
    exp_log (pow_pos (resolution A ν a b d).pos 2)]
  congr 1
  exact exp_log p

def tori (ν : Measure G) [IsProbabilityMeasure ν] [ν.IsInvInvariant] [ν.IsOpenPosMeasure] :
    Gromov.Quantum.Thermal.Tori (table A ν) where
  c a b d := log ((resolution A ν a b d).top^2)
  r a b d := (resolution A ν a b d).r
  ratios a b d _ _ _ i := (resolution A ν a b d).r_mem i
  trace a b d t _ _ _ ht := by
    rw [table_exp A a b d (by omega : 0 < t)]
    exact (resolution A ν a b d).trace (by omega)
  axes a b d t _ _ _ _ :=
    ⟨congrArg log (exchange_x A _ _ _ _),congrArg log (exchange_y A _ _ _ _),
      congrArg log (exchange_z A _ _ _ _)⟩

structure Insertion (G : Type) [TopologicalSpace G] (N : ℕ) where
  re : Slice G (Cube (2*N) (2*N) (2*N)) → Slice G (Cube (2*N) (2*N) (2*N)) → ℝ
  im : Slice G (Cube (2*N) (2*N) (2*N)) → Slice G (Cube (2*N) (2*N) (2*N)) → ℝ
  rc : Regular₂ re
  ic : Regular₂ im

namespace Insertion
variable {N : ℕ} (B : Insertion G N) (ν)

def raw (s e : ℕ) : ℝ :=
  Torus.pair (spaceLaw ν N N N) (boxStep A ν N N N) B.re s e +
  Torus.pair (spaceLaw ν N N N) (boxStep A ν N N N) B.im s e

def reading (s e : ℕ) : ℝ := B.raw ν A s e / torus A ν (2*N) (2*N) (2*N) (2*N)

def square (s : ℕ) : Slice G (Cube (2*N) (2*N) (2*N)) → Slice G (Cube (2*N) (2*N) (2*N)) → ℝ :=
  fun x y =>
    compose (spaceLaw ν N N N) (fun x y => B.re y x)
      (compose (spaceLaw ν N N N) (chain (spaceLaw ν N N N) (boxStep A ν N N N) (2*s)) B.re) x y +
    compose (spaceLaw ν N N N) (fun x y => B.im y x)
      (compose (spaceLaw ν N N N) (chain (spaceLaw ν N N N) (boxStep A ν N N N) (2*s)) B.im) x y

def fourfold (s a : ℕ) : ℝ :=
  Torus.pair (spaceLaw ν N N N) (boxStep A ν N N N) (B.square ν A s) a a /
    torus A ν (2*N) (2*N) (2*N) (2*N)

end Insertion

section Diagonal
variable {N : ℕ} (B : Insertion G N)

abbrev R (N : ℕ) := resolution A ν N N N

theorem chain_regular (n : ℕ) :
    Regular₂ (chain (spaceLaw ν N N N) (boxStep A ν N N N) n) := iter_cont (kern_cont A _) _

theorem product_regular {C : Slice G (Cube (2*N) (2*N) (2*N)) → Slice G (Cube (2*N) (2*N) (2*N)) → ℝ}
    (hb : Regular₂ C) (s : ℕ) : Regular₂ (compose (spaceLaw ν N N N) (fun x y => C y x)
      (compose (spaceLaw ν N N N) (chain (spaceLaw ν N N N) (boxStep A ν N N N) (2*s)) C)) :=
  compose_cont (transpose_cont hb) (compose_cont (chain_regular A (2*s)) hb)

theorem square_regular (s : ℕ) : Regular₂ (B.square ν A s) :=
  (compose_cont (transpose_cont B.rc) (compose_cont (chain_regular A (2*s)) B.rc)).add
    (compose_cont (transpose_cont B.ic) (compose_cont (chain_regular A (2*s)) B.ic))

def diag (s : ℕ) (i : (R (ν := ν) A N).ι) : ℝ :=
  (R A N).diagonal B.rc s i + (R A N).diagonal B.ic s i

theorem diag_nonneg (s : ℕ) (i : (R (ν := ν) A N).ι) : 0 ≤ diag A B s i :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem raw_sum (s : ℕ) {e : ℕ} (he : 0 < e) :
    HasSum (fun i => (R (ν := ν) A N).ratio i ^ e * diag A B s i)
      (B.raw ν A s e / ((R (ν := ν) A N).top^2)^e) := by
  have h := ((R (ν := ν) A N).pair_sum B.rc s he).add ((R (ν := ν) A N).pair_sum B.ic s he)
  rw [← add_div] at h
  exact h.congr_fun fun i => mul_add _ _ _

theorem half_diag {B : Slice G (Cube (2*N) (2*N) (2*N)) → Slice G (Cube (2*N) (2*N) (2*N)) → ℝ}
    (hb : Regular₂ B) {s : ℕ} (hs : 0 < s) (i : (R (ν := ν) A N).ι) :
    ⟪(R (ν := ν) A N).b i,op (spaceLaw ν N N N) (product_regular (ν := ν) A hb s)
      ((R (ν := ν) A N).b i)⟫_ℝ =
      (R (ν := ν) A N).diagonal hb s i := by
  have cs := chain_regular (ν := ν) A (N := N) s
  have c2 := chain_regular (ν := ν) A (N := N) (2*s)
  have sym := kern_sym (ν := ν) A (shift₃ (2*N) (2*N) (2*N))
  have kc := kern_cont (ν := ν) A (shift₃ (2*N) (2*N) (2*N))
  rw [op_compose (transpose_cont hb) (compose_cont c2 hb), op_compose c2 hb]

  have ht : Regular₂ (fun x y => B y x) := transpose_cont hb
  have adj (f g : Lp ℝ 2 (spaceLaw ν N N N)) :
      ⟪f,op (K := fun x y => B y x) (spaceLaw ν N N N) ht g⟫_ℝ =
        ⟪op (spaceLaw ν N N N) hb f,g⟫_ℝ := by
    refine vec_dense.induction_on₂ (p := fun f g =>
      ⟪f,op (K := fun x y => B y x) (spaceLaw ν N N N) ht g⟫_ℝ =
        ⟪op (spaceLaw ν N N N) hb f,g⟫_ℝ) ?_ ?_ f g
    · exact isClosed_eq (continuous_fst.inner ((op _ _).continuous.comp continuous_snd))
        (((op _ hb).continuous.comp continuous_fst).inner continuous_snd)
    · intro u v
      rw [op_vec, op_vec, vec_inner, vec_inner]
      change (∫ x, u x * ∫ y, B y x * v y ∂_ ∂_) = ∫ y, (∫ x, B y x * u x ∂_) * v y ∂_
      have h : Continuous (fun p : Slice G (Cube (2*N) (2*N) (2*N)) ×
          Slice G (Cube (2*N) (2*N) (2*N)) => u p.1 * (B p.2 p.1 * v p.2)) :=
        (u.continuous.comp continuous_fst).mul
          ((hb.comp (continuous_snd.prodMk continuous_fst)).mul (v.continuous.comp continuous_snd))
      simp_rw [← integral_const_mul, ← integral_mul_const]
      rw [integral_integral_swap (f := fun x y => u x * (B y x * v y)) (ci h)]
      refine integral_congr_ae (Eventually.of_forall fun y => integral_congr_ae
        (Eventually.of_forall fun x => ?_))
      dsimp only
      ring
  rw [adj]

  have mid : op (spaceLaw ν N N N) c2 (op (spaceLaw ν N N N) hb ((R (ν := ν) A N).b i)) =
      op (spaceLaw ν N N N) cs (op (spaceLaw ν N N N) cs
        (op (spaceLaw ν N N N) hb ((R (ν := ν) A N).b i))) := by
    rw [← op_compose cs cs]
    have e : chain (spaceLaw ν N N N) (boxStep A ν N N N) (2*s) =
        compose (spaceLaw ν N N N) (chain (spaceLaw ν N N N) (boxStep A ν N N N) s)
          (chain (spaceLaw ν N N N) (boxStep A ν N N N) s) := by
      funext x y
      unfold chain
      rw [show 2*s-1 = (s-1)+(s-1)+1 by omega, iter_add kc]
      rfl
    congr 2
  have sw : ⟪op (spaceLaw ν N N N) cs (op (spaceLaw ν N N N) hb ((R (ν := ν) A N).b i)),
        op (spaceLaw ν N N N) cs (op (spaceLaw ν N N N) hb ((R (ν := ν) A N).b i))⟫_ℝ =
      ⟪op (spaceLaw ν N N N) hb ((R (ν := ν) A N).b i),op (spaceLaw ν N N N) cs
        (op (spaceLaw ν N N N) cs (op (spaceLaw ν N N N) hb ((R (ν := ν) A N).b i)))⟫_ℝ :=
    op_symm cs (iter_sym kc sym _) _ _
  rw [mid, ← sw, real_inner_self_eq_norm_sq, ← op_compose cs hb]
  rfl

theorem diag_form {s : ℕ} (hs : 0 < s) (i : (R (ν := ν) A N).ι) :
    ⟪(R (ν := ν) A N).b i,op (spaceLaw ν N N N) (square_regular (ν := ν) A B s) ((R (ν := ν) A N).b i)⟫_ℝ =
      diag A B s i := by
  have e : op (spaceLaw ν N N N) (square_regular (ν := ν) A B s) ((R (ν := ν) A N).b i) =
      op (spaceLaw ν N N N) (product_regular (ν := ν) A B.rc s) ((R (ν := ν) A N).b i) +
      op (spaceLaw ν N N N) (product_regular (ν := ν) A B.ic s) ((R (ν := ν) A N).b i) := by
    generalize (R (ν := ν) A N).b i = f
    refine vec_dense.induction_on (p := fun f =>
      op (spaceLaw ν N N N) (square_regular (ν := ν) A B s) f =
      op (spaceLaw ν N N N) (product_regular (ν := ν) A B.rc s) f +
      op (spaceLaw ν N N N) (product_regular (ν := ν) A B.ic s) f) f ?_ ?_
    · exact isClosed_eq (op _ _).continuous ((op _ _).continuous.add (op _ _).continuous)
    · intro u
      have c₁ := product_regular (ν := ν) A B.rc s
      have c₂ := product_regular (ν := ν) A B.ic s
      rw [op_vec, op_vec, op_vec, ← map_add]
      congr 1
      ext x
      change (∫ y, B.square ν A s x y * u y ∂_) = (∫ y, _ * u y ∂_) + ∫ y, _ * u y ∂_
      have h₁ : Integrable (fun y => compose (spaceLaw ν N N N) (fun x y => B.re y x)
          (compose (spaceLaw ν N N N) (chain (spaceLaw ν N N N) (boxStep A ν N N N) (2*s)) B.re)
            x y * u y) (spaceLaw ν N N N) := ci ((row_cont c₁ x).mul u.continuous)
      have h₂ : Integrable (fun y => compose (spaceLaw ν N N N) (fun x y => B.im y x)
          (compose (spaceLaw ν N N N) (chain (spaceLaw ν N N N) (boxStep A ν N N N) (2*s)) B.im)
            x y * u y) (spaceLaw ν N N N) := ci ((row_cont c₂ x).mul u.continuous)
      rw [← integral_add h₁ h₂]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      exact add_mul _ _ _
  rw [e, inner_add_right, half_diag A B.rc hs, half_diag A B.ic hs]
  rfl

theorem fourfold_bound {s a : ℕ} (hs : 0 < s) (ha : 0 < a) (F : Finset (R (ν := ν) A N).ι) :
    ∑ i ∈ F, (R (ν := ν) A N).ratio i ^ (2*a) * diag A B s i ^ 2 ≤
      Torus.pair (spaceLaw ν N N N) (boxStep A ν N N N) (B.square ν A s) a a /
        ((R (ν := ν) A N).top^2)^(2*a) := by
  have h := (R (ν := ν) A N).pair_sum (square_regular (ν := ν) A B s) a ha
  have tp := (R (ν := ν) A N).top_pow a
  have h₂ := h.div_const (((R (ν := ν) A N).top^2)^a)
  rw [div_div, ← pow_add, ← two_mul] at h₂
  refine le_trans ?_ (sum_le_hasSum F (fun i _ => div_nonneg (mul_nonneg
    (pow_nonneg ((R (ν := ν) A N).ratio_mem i).1 _) (sq_nonneg _)) tp.le) h₂)
  refine Finset.sum_le_sum fun i _ => ?_
  have ca : Regular₂ (iter (spaceLaw ν N N N) (boxStep A ν N N N) (a-1)) :=
    iter_cont (kern_cont A _) _

  have cs : (((R (ν := ν) A N).l i ^ a) * diag A B s i)^2 ≤
      (R (ν := ν) A N).diagonal (square_regular (ν := ν) A B s) a i := by
    rw [← diag_form A B hs i]
    have cd : Regular₂ (compose (spaceLaw ν N N N)
        (iter (spaceLaw ν N N N) (boxStep A ν N N N) (a-1)) (B.square ν A s)) :=
      compose_cont ca (square_regular (ν := ν) A B s)
    have q : ⟪(R (ν := ν) A N).b i,op (spaceLaw ν N N N) cd ((R (ν := ν) A N).b i)⟫_ℝ = (R (ν := ν) A N).l i ^ a *
        ⟪(R (ν := ν) A N).b i,op (spaceLaw ν N N N) (square_regular (ν := ν) A B s)
          ((R (ν := ν) A N).b i)⟫_ℝ := by
      have sw : ⟪op (spaceLaw ν N N N) ca ((R (ν := ν) A N).b i),
            op (spaceLaw ν N N N) (square_regular (ν := ν) A B s) ((R (ν := ν) A N).b i)⟫_ℝ =
          ⟪(R (ν := ν) A N).b i,op (spaceLaw ν N N N) ca
            (op (spaceLaw ν N N N) (square_regular (ν := ν) A B s) ((R (ν := ν) A N).b i))⟫_ℝ :=
        op_symm ca (iter_sym (kern_cont A _) (kern_sym A _) _) _ _
      rw [op_compose ca (square_regular (ν := ν) A B s), ← sw]
      rw [op_power (kern_cont A _) (R (ν := ν) A N).eig, real_inner_smul_left,
        Nat.sub_add_cancel ha]
    rw [← q]
    have n := (R (ν := ν) A N).b.orthonormal.1 i
    have c := abs_real_inner_le_norm ((R (ν := ν) A N).b i)
      (op (spaceLaw ν N N N) cd ((R (ν := ν) A N).b i))
    rw [n, one_mul] at c
    exact sq_le_sq' (by linarith [neg_le_of_abs_le c]) (le_of_abs_le c)
  have split : (R (ν := ν) A N).ratio i ^ (2*a) =
      (R (ν := ν) A N).ratio i ^ a * (R (ν := ν) A N).ratio i ^ a := by rw [two_mul a, pow_add]
  rw [split, mul_assoc, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg ((R (ν := ν) A N).ratio_mem i).1 _)
  rw [le_div_iff₀ tp]
  refine le_trans (le_of_eq ?_) cs
  have tz := (R (ν := ν) A N).pos.ne'
  unfold Resolution.ratio
  rw [div_pow, mul_pow]
  field_simp
  ring

end Diagonal

structure Plan where
  N : ℕ
  t : ℕ
  step : ℕ
  s : ℕ
  E : ℕ
  ht : 3 ≤ t
  hn : 3*t ≤ N
  long : t ≤ step
  gap : 0 < s
  outside : 2*step < E
  fits : s+E ≤ N
  a : ℕ → ℕ

  half : ∀ k, k ≤ 2 → 0 < a k ∧ 2*(a k) + N = 2*(E-k*step)

namespace Plan
variable (p : Plan) (B : Insertion G p.N)

def sample (test : Test (table A ν) p.t) : Periods.Sample where
  Z := table A ν
  box := tori A ν
  N := p.N
  t := p.t
  ht := p.ht
  hn := p.hn
  test := test
  step := p.step
  long := p.long
  b := ((R (ν := ν) A p.N).diagonal (transpose_cont B.rc) p.E (R A p.N).o +
      (R (ν := ν) A p.N).diagonal (transpose_cont B.ic) p.E (R A p.N).o) /
    ((R (ν := ν) A p.N).top^2)^(p.N-p.s)
  c i := (R (ν := ν) A p.N).r i ^ p.s * (R (ν := ν) A p.N).lift (fun i =>
      (R (ν := ν) A p.N).diagonal (transpose_cont B.rc) p.E i +
      (R (ν := ν) A p.N).diagonal (transpose_cont B.ic) p.E i) i /
    ((R (ν := ν) A p.N).top^2)^(p.N-p.s)
  pos i := div_nonneg (mul_nonneg (pow_nonneg ((R (ν := ν) A p.N).r_mem i).1 _)
    ((R (ν := ν) A p.N).lift_mem (S := Ici 0) (mem_Ici.mpr le_rfl)
      (fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) i))
    ((R (ν := ν) A p.N).top_pow _).le
  A k := B.raw ν A (p.s+k*p.step) p.E / ((R (ν := ν) A p.N).top^2)^(p.N+k*p.step)
  trace k _ := by
    have kc := kern_cont (ν := ν) A (shift₃ (2*p.N) (2*p.N) (2*p.N))
    have sym := kern_sym (ν := ν) A (shift₃ (2*p.N) (2*p.N) (2*p.N))
    have hk : 0 < p.s+k*p.step := by have := p.gap; omega
    have h₁ := (R (ν := ν) A p.N).pair_sum (transpose_cont B.rc) p.E hk
    have h₂ := (R (ν := ν) A p.N).pair_sum (transpose_cont B.ic) p.E hk
    rw [← pair_swap kc sym B.rc] at h₁
    rw [← pair_swap kc sym B.ic] at h₂
    have h := (R (ν := ν) A p.N).excited hk ((h₁.add h₂).congr_fun
      (g := fun i => (R (ν := ν) A p.N).ratio i ^ (p.s+k*p.step) *
        ((R (ν := ν) A p.N).diagonal (transpose_cont B.rc) p.E i +
          (R (ν := ν) A p.N).diagonal (transpose_cont B.ic) p.E i)) fun i => mul_add _ _ _)
    have q := h.div_const (((R (ν := ν) A p.N).top^2)^(p.N-p.s))
    convert q using 1
    · funext i
      change ((R (ν := ν) A p.N).r i ^ p.step)^k * _ = _
      rw [← pow_mul, mul_comm p.step k, pow_add]
      ring
    · rw [sub_div, ← add_div, div_div, ← pow_add]
      have := p.fits
      rw [show p.s+k*p.step+(p.N-p.s) = p.N+k*p.step by omega]
      rfl

theorem ratio_zero (test : Test (table A ν) p.t) :
    (p.sample A B test).ratio 0 = torus A ν (2*p.N) (2*p.N) (2*p.N) (2*p.N) /
      ((R (ν := ν) A p.N).top^2)^p.N := by
  have hN : 0 < p.N := by have := p.ht; have := p.hn; omega
  change exp (table A ν p.N p.N p.N (p.N+0*p.step) - ((p.N+0*p.step : ℕ):ℝ) *
    log ((R (ν := ν) A p.N).top^2)) = _
  rw [zero_mul, add_zero, table_exp A p.N p.N p.N hN, torus_cyl, part_hs A _ hN]
  rfl

def square (test : Test (table A ν) p.t) (k : ℕ) (hk : k ≤ 2) :
    Periods.Square (p.sample A B test) k where
  L := p.E-k*p.step
  F := B.reading ν A (p.s+k*p.step) (p.E-k*p.step)
  v := diag A B (p.s+k*p.step) (R (ν := ν) A p.N).o /
    ((R (ν := ν) A p.N).top^2)^(p.N-(p.E-k*p.step))
  d i := (R (ν := ν) A p.N).lift (diag A B (p.s+k*p.step)) i /
    ((R (ν := ν) A p.N).top^2)^(p.N-(p.E-k*p.step))
  pos i := div_nonneg ((R (ν := ν) A p.N).lift_mem (S := Ici 0) (mem_Ici.mpr le_rfl)
    (fun _ => diag_nonneg A B _ _) i) ((R (ν := ν) A p.N).top_pow _).le
  original := by
    have hs : k*p.step ≤ 2*p.step := Nat.mul_le_mul_right _ hk
    have ho := p.outside
    have hf := p.fits
    have he : 0 < p.E-k*p.step := by omega
    have tp := torus_pos (ν := ν) A (2*p.N) (2*p.N) (2*p.N) (2*p.N)
    have h := ((R (ν := ν) A p.N).excited he (raw_sum A B (p.s+k*p.step) he)).div_const
      (((R (ν := ν) A p.N).top^2)^(p.N-(p.E-k*p.step)))
    convert h using 1
    · funext i
      exact mul_div_assoc' _ _ _
    · rw [ratio_zero, sub_div, div_div, ← pow_add,
        show p.E-k*p.step+(p.N-(p.E-k*p.step)) = p.N by omega]
      unfold Insertion.reading
      have z := ((R (ν := ν) A p.N).top_pow p.N).ne'
      field_simp
  extended := by
    have hs : k*p.step ≤ 2*p.step := Nat.mul_le_mul_right _ hk
    have ho := p.outside
    have hf := p.fits
    have e : p.E-k*p.step+k*p.step = p.E := by omega
    have h := ((R (ν := ν) A p.N).excited (by omega : 0 < p.E)
      (raw_sum A B (p.s+k*p.step) (by omega : 0 < p.E))).div_const
      (((R (ν := ν) A p.N).top^2)^(p.N-(p.E-k*p.step)))
    convert h using 1
    · funext i
      change (R (ν := ν) A p.N).r i ^ (p.E-k*p.step+k*p.step) * _ = _
      rw [e]
      exact mul_div_assoc' _ _ _
    · rw [sub_div, div_div, ← pow_add,
        show p.E+(p.N-(p.E-k*p.step)) = p.N+k*p.step by omega]
      rfl

theorem control (test : Test (table A ν) p.t) (k : ℕ) (hk : k ≤ 2) {M : ℝ}
    (h : B.fourfold ν A (p.s+k*p.step) (p.a k) ≤ M) :
    (p.square A B test k hk).Control ((p.sample A B test).ratio 0 * max M 0) := by
  have r₀ := (p.sample A B test).ratio_bounds 0
  obtain ⟨pa,ha⟩ := p.half k hk
  have hs : k*p.step ≤ 2*p.step := Nat.mul_le_mul_right _ hk
  have ho := p.outside
  have hf := p.fits
  have gp : 0 < p.s+k*p.step := by have := p.gap; omega
  refine ⟨mul_nonneg (by linarith only [r₀.1]) (le_max_right _ _),Or.inl ⟨by
    change p.N ≤ 2*(p.E-k*p.step)
    omega,fun m => ?_⟩⟩
  classical
  have tz := (R (ν := ν) A p.N).top_pow
  let J : Finset {i : (R (ν := ν) A p.N).ι // i ≠ (R (ν := ν) A p.N).o ∧
      (R (ν := ν) A p.N).l i ≠ 0} :=
    (Finset.range m).preimage (R (ν := ν) A p.N).num (R (ν := ν) A p.N).inj.injOn
  have inner := fourfold_bound (ν := ν) A B gp pa (J.map (Function.Embedding.subtype _))
  change (∑ i ∈ Finset.range m, (R (ν := ν) A p.N).r i ^ (2*(p.E-k*p.step)-p.N) *
    ((R (ν := ν) A p.N).lift (diag A B (p.s+k*p.step)) i /
      ((R (ν := ν) A p.N).top^2)^(p.N-(p.E-k*p.step)))^2) ≤ _
  have ex : 2*(p.E-k*p.step)-p.N = 2*(p.a k) := by omega
  rw [ex]
  have re : (∑ i ∈ Finset.range m, (R (ν := ν) A p.N).r i ^ (2*(p.a k)) *
      ((R (ν := ν) A p.N).lift (diag A B (p.s+k*p.step)) i /
        ((R (ν := ν) A p.N).top^2)^(p.N-(p.E-k*p.step)))^2) =
      (∑ i ∈ J.map (Function.Embedding.subtype _), (R (ν := ν) A p.N).ratio i ^ (2*(p.a k)) *
        diag A B (p.s+k*p.step) i ^ 2) /
        (((R (ν := ν) A p.N).top^2)^(p.N-(p.E-k*p.step)))^2 := by
    rw [Finset.sum_map, Finset.sum_div]
    have sub : J.image (R (ν := ν) A p.N).num ⊆ Finset.range m := by
      intro n hn
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hn
      exact Finset.mem_preimage.mp hi
    rw [← Finset.sum_subset sub, Finset.sum_image fun x _ y _ h => (R (ν := ν) A p.N).inj h]
    · refine Finset.sum_congr rfl fun i _ => ?_
      unfold Resolution.r Resolution.lift
      rw [(R (ν := ν) A p.N).inj.extend_apply, (R (ν := ν) A p.N).inj.extend_apply]
      change _ = (R (ν := ν) A p.N).ratio i.1 ^ (2*(p.a k)) * diag A B (p.s+k*p.step) i.1 ^ 2 / _
      rw [div_pow]
      exact mul_div_assoc' _ _ _
    · intro n hn no
      have z : (R (ν := ν) A p.N).r n = 0 := by
        refine (R (ν := ν) A p.N).lift_out _ ?_
        rintro ⟨i,rfl⟩
        exact no (Finset.mem_image.mpr ⟨i,Finset.mem_preimage.mpr hn,rfl⟩)
      rw [z, zero_pow (by omega), zero_mul]
  rw [re]
  have tp := torus_pos (ν := ν) A (2*p.N) (2*p.N) (2*p.N) (2*p.N)
  calc
    _ ≤ (Torus.pair (spaceLaw ν p.N p.N p.N) (boxStep A ν p.N p.N p.N)
          (B.square ν A (p.s+k*p.step)) (p.a k) (p.a k) /
        ((R (ν := ν) A p.N).top^2)^(2*(p.a k))) /
        (((R (ν := ν) A p.N).top^2)^(p.N-(p.E-k*p.step)))^2 :=
      div_le_div_of_nonneg_right inner (sq_nonneg _)
    _ = (p.sample A B test).ratio 0 * B.fourfold ν A (p.s+k*p.step) (p.a k) := by
      have e : ((R (ν := ν) A p.N).top^2)^(2*(p.a k)) *
          (((R (ν := ν) A p.N).top^2)^(p.N-(p.E-k*p.step)))^2 =
          ((R (ν := ν) A p.N).top^2)^p.N := by
        rw [← pow_mul (((R (ν := ν) A p.N).top^2)) (p.N-(p.E-k*p.step)) 2, ← pow_add]
        congr 1
        omega
      rw [ratio_zero, div_div, e]
      unfold Insertion.fourfold
      have z := ((R (ν := ν) A p.N).top_pow p.N).ne'
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (h.trans (le_max_left _ _)) (by linarith only [r₀.1])

end Plan

structure Cubes (ν : Measure G) [IsProbabilityMeasure ν] (α β : ℝ) where
  A : ℕ → Action G
  p : ℕ → Plan
  B : ∀ i, Insertion G (p i).N
  test : ∀ i, Test (table (A i) ν) (p i).t
  large : Tendsto (fun i => ((p i).N:ℝ) / (6*((p i).t:ℝ))) atTop atTop
  bound : ℝ
  fourfold : ∀ i k, k ≤ 2 →
    (B i).fourfold ν (A i) ((p i).s+k*(p i).step) ((p i).a k) ≤ bound
  first : Tendsto (fun i => (B i).reading ν (A i) (p i).s (p i).E -
    (B i).reading ν (A i) ((p i).s+(p i).step) ((p i).E-(p i).step)) atTop (𝓝 α)
  second : Tendsto (fun i => (B i).reading ν (A i) ((p i).s+(p i).step) ((p i).E-(p i).step) -
    (B i).reading ν (A i) ((p i).s+2*(p i).step) ((p i).E-2*(p i).step)) atTop (𝓝 β)

theorem Cubes.linked {α β : ℝ} (D : Cubes ν α β) : Periods.Linked α β := by
  let P (i : ℕ) := (D.p i).sample (ν := ν) (D.A i) (D.B i) (D.test i)
  have size : Tendsto (fun i => (P i).size) atTop atTop := D.large
  have ctl (k : ℕ) (hk : k ≤ 2) : ∃ M, ∀ i,
      ((D.p i).square (ν := ν) (D.A i) (D.B i) (D.test i) k hk).Control M := by
    refine ⟨2*max D.bound 0,fun i => ?_⟩
    obtain ⟨h₀,h₁⟩ := (D.p i).control (ν := ν) (D.A i) (D.B i) (D.test i) k hk (D.fourfold i k hk)
    have r := (P i).ratio_bounds 0
    have e : exp (-log (125/98) * (P i).size) ≤ 1 := by
      apply exp_le_one_iff.mpr
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (log_nonneg (by norm_num)))
        (by unfold Periods.Sample.size; positivity)
    have up : (P i).ratio 0 * max D.bound 0 ≤ 2*max D.bound 0 :=
      mul_le_mul_of_nonneg_right (by linarith only [r.2,e]) (le_max_right _ _)
    refine ⟨by positivity,?_⟩
    rcases h₁ with h|h
    · exact Or.inl ⟨h.1,fun m => (h.2 m).trans up⟩
    · exact Or.inr ⟨h.1,fun j => (h.2 j).trans up⟩
  refine Periods.Square.linked size
    (fun i => (D.p i).square (D.A i) (D.B i) (D.test i) 0 (by decide))
    (fun i => (D.p i).square (D.A i) (D.B i) (D.test i) 1 (by decide))
    (fun i => (D.p i).square (D.A i) (D.B i) (D.test i) 2 (by decide))
    (ctl 0 (by decide)) (ctl 1 (by decide)) (ctl 2 (by decide)) ?_ ?_
  · simpa only [Plan.square, zero_mul, add_zero, Nat.sub_zero, one_mul] using D.first
  · simpa only [Plan.square, one_mul] using D.second

end YMMassGap.Torus
