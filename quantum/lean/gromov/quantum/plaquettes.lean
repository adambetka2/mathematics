module

public import gromov.quantum.susceptibility
public import Mathlib.Data.Nat.Dist
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Spatial plaquette sources

Formal parts of quantum/notes/plaquettes.md §§2–4. A flag is a face with
a specified side, equivalently a spatial edge with one incident face.
The estimates apply to arbitrary real coefficients, including zeros.
The single-link integration by parts identity and geometric bounds on
the projected gradients and Hessian blocks must come from the lattice law.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
namespace Gromov.Quantum.Plaquettes

/-- X is the longitudinal component of a conditioned quaternion. The
identity uses the divergence of X grad X, then X(1-X²) ≤ 1-X². -/
theorem transverse {s x₂ x₃ : ℝ} (hs : 0 ≤ s)
    (div : 4*x₂ - 1 = s*x₃) (cap : x₃ ≤ 1-x₂) :
    1/(s+4) ≤ (1-x₂)/3 := by
  apply (div_le_iff₀ (by linarith : 0 < s+4)).mpr
  linarith only [div, mul_le_mul_of_nonneg_left cap hs]

variable {P E : Type*} [Fintype P] [Fintype E]

/-- At each edge only the two surviving transverse coordinates of one
face at a time are used. No simultaneous independence is required. -/
theorem gradient (flags : (E × Fin 4) ≃ (P × Fin 4)) (c : P → ℝ)
    (energy : E → ℝ) (β : ℝ)
    (localBound : ∀ e i, 2 * c (flags (e,i)).1 ^ 2 ≤ (6*β+4)*energy e) :
    2 * ∑ p, c p ^ 2 ≤ (6*β+4) * ∑ e, energy e := by
  have b := sum_le_sum (s := univ) (fun ei : E × Fin 4 => fun _ => localBound ei.1 ei.2)
  change (∑ ei : E × Fin 4, 2 * c (flags ei).1 ^ 2) ≤ _ at b
  rw [Equiv.sum_comp flags (fun pi => 2 * c pi.1 ^ 2),
    Fintype.sum_prod_type, Fintype.sum_prod_type] at b
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat,
    ← mul_sum] at b
  linarith only [b]

/-- Hilbert–Schmidt estimate for the sum of at most four face blocks.
Zero contributions can pad the list. -/
theorem four_blocks {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (v : Fin 4 → H) (a : Fin 4 → ℝ) (h : ∀ i, ‖v i‖ ^ 2 ≤ 3 * a i ^ 2) :
    ‖∑ i, v i‖ ^ 2 ≤ 12 * ∑ i, a i ^ 2 := by
  calc
    _ ≤ (∑ i, ‖v i‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _
    _ ≤ 4 * ∑ i, ‖v i‖ ^ 2 := by
      simpa using sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin 4))
        (fun _ => (1 : ℝ)) (fun i => ‖v i‖)
    _ ≤ _ := by
      have b := sum_le_sum (s := univ) (fun i _ => h i)
      rw [← mul_sum] at b
      linarith only [b]

/-- The factor 192 counts sixteen ordered link pairs per face, four
overlapping faces per block and three tangent directions. -/
theorem hessian {I : Type*} [Fintype I] (c : P → ℝ)
    (cost : I → ℝ) (a : I → Fin 4 → ℝ)
    (blocks : ∀ i, cost i ≤ 12 * ∑ k, a i k ^ 2)
    (count : ∑ i, ∑ k, a i k ^ 2 ≤ 16 * ∑ p, c p ^ 2) :
    ∑ i, cost i ≤ 192 * ∑ p, c p ^ 2 := by
  have h := sum_le_sum (s := univ) (fun i _ => blocks i)
  rw [← mul_sum] at h
  linarith only [h, count]

/-- From the slice divergence cost to the sharper linear-in-Q price. -/
theorem price {β S Q A : ℝ} (grad : 2*S ≤ (6*β+4)*Q)
    (bochner : A ≤ 192*S + (2+18*β)*Q) :
    A ≤ (594*β+386)*Q := by
  linarith only [grad, bochner]

/-- Dual form of (5). R may be the source variance or the transfer loss.
The zero-gradient case is retained. -/
theorem lower {β S Q A R : ℝ} (hb : 1 ≤ β) (hr : 0 ≤ R) (hq : 0 ≤ Q)
    (grad : 2*S ≤ (6*β+4)*Q) (bochner : A ≤ 192*S + (2+18*β)*Q)
    (dual : Q^2 ≤ A*R) :
    2*S / ((6*β+4)*(594*β+386)) ≤ R := by
  have b : 0 < 6*β+4 := by linarith
  have d : 0 < 594*β+386 := by linarith
  have h : Q ≤ (594*β+386)*R := by
    rcases hq.eq_or_lt with z|p
    · exact z.symm.le.trans (mul_nonneg d.le hr)
    apply le_of_mul_le_mul_left _ p
    linarith only [dual, mul_le_mul_of_nonneg_right (price grad bochner) hr]
  apply (div_le_iff₀ (mul_pos b d)).mpr
  linarith only [grad, mul_le_mul_of_nonneg_left h b.le]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {T : H →L[ℝ] H} {Ω f : H}

/-- (5) for arbitrary spatial sums, conditional on the single-edge
estimate, the slice Bochner bound and the integration by parts pairing.
The two vectors are in the ordinary real path L² space. -/
theorem variance_bound (flags : (E × Fin 4) ≃ (P × Fin 4)) (c : P → ℝ)
    (energy : E → ℝ) {β : ℝ} (hb : 1 ≤ β)
    (localBound : ∀ e i, 2 * c (flags (e,i)).1 ^ 2 ≤ (6*β+4)*energy e)
    (nonneg : ∀ e, 0 ≤ energy e) (Z F : H)
    (pair : ⟪Z,F⟫ = ∑ e, energy e)
    (bochner : ‖Z‖^2 ≤ 192 * ∑ p, c p ^ 2 + (2+18*β) * ∑ e, energy e) :
    2 * ∑ p, c p ^ 2 ≤ ((6*β+4)*(594*β+386))*‖F‖^2 := by
  have cs := real_inner_mul_inner_self_le Z F
  rw [pair, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, ← sq] at cs
  have h := lower hb (sq_nonneg ‖F‖) (sum_nonneg fun i _ => nonneg i)
    (gradient flags c energy β localBound) bochner cs
  rw [div_le_iff₀ (mul_pos (by linarith : 0 < 6*β+4) (by linarith : 0 < 594*β+386)),
    mul_comm (‖F‖^2)] at h
  exact h

/-- §3a. The correction using the same single slice, including the price
of the rescaled trial. -/
theorem current (f j : H) {A Q : ℝ} (ha : 0 < A) (hj : ‖j‖^2 ≤ A)
    (pair : ⟪f,j⟫ = Q) :
    ‖f - (Q/A) • j‖^2 ≤ ‖f‖^2 - Q^2/A ∧
    (Q/A)^2*A = Q^2/A ∧ Q^2/A ≤ ‖f‖^2 := by
  have eq : (Q/A)^2*A = Q^2/A := by field_simp
  have b := mul_le_mul_of_nonneg_left hj (sq_nonneg (Q/A))
  rw [eq] at b
  have h : ‖f - (Q/A) • j‖^2 ≤ ‖f‖^2 - Q^2/A := by
    rw [norm_sub_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      real_inner_smul_right, pair]
    linarith only [b, show Q/A*Q = Q^2/A by ring]
  exact ⟨h, eq, sub_nonneg.mp ((sq_nonneg _).trans h)⟩

open Susceptibility
/-- Uniform in the stride. This does not reapply the bound to a
propagated label, which need no longer be a plaquette sum. -/
theorem transfer_gain (B : Transfer.Block T Ω) {A Q η : ℝ}
    (ha : 0 < A) (gain : η*‖f‖^2 ≤ Q^2/A)
    (loss : Q^2 ≤ A*(‖f‖^2-‖T f‖^2)) {b : ℕ} (hb : 1 ≤ b) :
    ‖f - (f - T^[b] f)‖^2 ≤ (1-η)*‖f‖^2 := by
  have h := decreasing B f (Nat.mul_le_mul_left 2 hb)
  change ⟪f,T^[2*b] f⟫ ≤ ⟪f,T^[2*1] f⟫ at h
  rw [even B, even B, Function.iterate_one] at h
  rw [sub_sub_cancel]
  rw [mul_comm A] at loss
  linarith only [h, gain.trans ((div_le_iff₀ ha).mpr loss)]

/-- Total covariance of N consecutive translates, by stationarity. -/
def window (d : ℕ → ℝ) (N : ℕ) :=
  ∑ i ∈ range N, ∑ j ∈ range N, d (Nat.dist i j)

theorem window_succ (d : ℕ → ℝ) (n : ℕ) :
    window d (n+1) = window d n + d 0 + 2 * ∑ k ∈ range n, d (k+1) := by
  have row : ∑ i ∈ range n, d (Nat.dist n i) = ∑ k ∈ range n, d (k+1) := by
    rw [← sum_range_reflect (fun k => d (k+1)) n]
    apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    congr 1
    unfold Nat.dist
    omega
  unfold window
  rw [sum_range_succ, sum_range_succ (fun j => d (Nat.dist n j)), Nat.dist_self]
  have expand (i : ℕ) := sum_range_succ (fun j => d (Nat.dist i j)) n
  simp_rw [expand]
  rw [sum_add_distrib]
  have col : ∑ i ∈ range n, d (Nat.dist i n) = ∑ k ∈ range n, d (k+1) := by
    simpa only [Nat.dist_comm n] using row
  rw [col, row]
  ring

/-- §4. A window of length 2n+1 already suffices for the first n+1
moments. No infinite series or exchange of thermodynamic limits. -/
theorem sum_of_windows (d : ℕ → ℝ) (pos : ∀ k, 0 ≤ d k) {U : ℝ}
    (bound : ∀ N : ℕ, window d N ≤ N * U) (n : ℕ) :
    ∑ k ∈ range (n+1), d k ≤ U := by
  let s := ∑ k ∈ range n, d (k+1)
  have aux (m : ℕ) : ((m : ℝ)+n)*d 0 + 2*m*s ≤ window d (n+m) := by
    induction m with
    | zero =>
      simp only [Nat.cast_zero, zero_add, mul_zero, zero_mul, add_zero]
      induction n with
      | zero => simp [window]
      | succ k ih =>
        rw [window_succ, Nat.cast_succ]
        have z : 0 ≤ ∑ i ∈ range k, d (i+1) := sum_nonneg fun _ _ => pos _
        linarith
    | succ m ih =>
      rw [← Nat.add_assoc, window_succ, Nat.cast_succ]
      have h : s ≤ ∑ k ∈ range (n+m), d (k+1) :=
        sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_add_right n m))
          (fun _ _ _ => pos _)
      linarith only [ih,h]
  have w := (aux (n+1)).trans (bound _)
  simp only [Nat.cast_add, Nat.cast_one] at w
  rw [sum_range_succ']
  change s + d 0 ≤ U
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < n + (n+1) by positivity)
  have hs : 0 ≤ s := sum_nonneg fun _ _ => pos _
  linarith only [w,hs]

/-- §4, with the exact constants before absorbing β into the base scale.
The first hypothesis is the selected pressure covariance bound applied to
time translates. The second is the conclusion of variance_bound. -/
theorem integrated (B : Transfer.Block T Ω) {β S C : ℝ} (hc : 0 ≤ C)
    (cov : ∀ N : ℕ, window (fun k => ⟪f,T^[k] f⟫) N ≤ N * (C*S))
    (var : 2*S ≤ ((6*β+4)*(594*β+386))*‖f‖^2) :
    Integrated T f (C*((6*β+4)*(594*β+386))/2) := by
  intro n
  apply le_trans (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_succ n))
    (fun k _ _ => nonneg B f k))
  apply le_trans (sum_of_windows _ (nonneg B f) cov n)
  linarith only [mul_le_mul_of_nonneg_left var hc]

/-- At the selected couplings, the residual constant depends only on
the width δ and the pressure chord constant C₀. -/
theorem selected (B : Transfer.Block T Ω) {β S C₀ R δ : ℝ} (hc : 0 ≤ C₀)
    (hr : 2 ≤ R) (hd : 0 < δ) (hw : δ ≤ 1) (hb : R ≤ β) (hu : β ≤ (1+δ)*R)
    (cov : ∀ N : ℕ, window (fun k => ⟪f,T^[k] f⟫) N ≤ N * (2*C₀/(δ*R^2)*S))
    (var : 2*S ≤ ((6*β+4)*(594*β+386))*‖f‖^2) :
    Integrated T f (19334*C₀/δ) := by
  have r : 0 < R := by linarith
  have hi := integrated B (by positivity : 0 ≤ 2*C₀/(δ*R^2)) cov var
  have top : β ≤ 2*R := by linarith [mul_le_mul_of_nonneg_right hw r.le]
  have u := mul_le_mul (by linarith : 6*β+4 ≤ 14*R)
    (by linarith : 594*β+386 ≤ 1381*R) (by linarith) (by linarith)
  intro n
  apply (hi n).trans
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  field_simp
  linarith only [mul_le_mul_of_nonneg_left u hc]

/-- A stationary sequence whose positive-lag partial sums are bounded
has an upper window bound at every length. -/
theorem window_upper (d : ℕ → ℝ) (zero : 0 ≤ d 0) {U : ℝ}
    (bound : ∀ n : ℕ, ∑ k ∈ range (n+1), d k ≤ U) (n : ℕ) :
    window d n ≤ 2*n*U := by
  induction n with
  | zero => simp [window]
  | succ n ih =>
    have h := bound n
    rw [sum_range_succ'] at h
    rw [window_succ, Nat.cast_succ]
    linarith only [h,ih,zero]

/-- The two halves of the local current Y_J, written as path vectors.
The caller identifies the two stationary same-side Gram matrices and the
nonnegative cross pairings from the two-sided path. -/
theorem current_norm {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    (B : Transfer.Block T Ω) {M : ℝ} (h : Integrated T f M)
    (L R : ℕ → K)
    (left : ∀ i j, ⟪L i,L j⟫ = ⟪f,T^[2*Nat.dist i j] f⟫)
    (right : ∀ i j, ⟪R i,R j⟫ = ⟪f,T^[2*Nat.dist i j] f⟫)
    (cross : ∀ i j, 0 ≤ ⟪L i,R j⟫) (J : ℕ) :
    ‖∑ j ∈ range J, (L j - R j)‖^2 ≤ 4*J*M*‖f‖^2 := by
  have w := window_upper (fun k => ⟪f,T^[2*k] f⟫) (nonneg B f _)
    (U := M*‖f‖^2) (fun n => le_trans
      (sum_le_sum fun k _ => decreasing B f (show k ≤ 2*k by omega)) (h (n+1))) J
  have side (v : ℕ → K) (hv : ∀ i j, ⟪v i,v j⟫ = ⟪f,T^[2*Nat.dist i j] f⟫) :
      ‖∑ i ∈ range J, v i‖^2 ≤ 2*J*(M*‖f‖^2) := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    simp_rw [inner_sum, hv]
    exact w
  have z : 0 ≤ ⟪∑ i ∈ range J, L i, ∑ i ∈ range J, R i⟫ := by
    rw [sum_inner]
    simp_rw [inner_sum]
    exact sum_nonneg fun i _ => sum_nonneg fun j _ => cross i j
  rw [sum_sub_distrib, norm_sub_sq_real]
  linarith only [z,side L left,side R right]

/-- At slice zero the stationary pairing telescopes, without requiring
a Hilbert space identification of the entire path with the OS space. -/
theorem current_pair {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    (L R : ℕ → K) (g : H) (G : K)
    (left : ∀ j, ⟪L j,G⟫ = ⟪T^[2*j] f,g⟫)
    (right : ∀ j, ⟪R j,G⟫ = ⟪T^[2*(j+1)] f,g⟫) (J : ℕ) :
    ⟪∑ j ∈ range J, (L j - R j), G⟫ = ⟪f - T^[2*J] f,g⟫ := by
  rw [sum_inner, inner_sub_left]
  simp_rw [inner_sub_left, left, right]
  simpa using sum_range_sub' (fun j => ⟪T^[2*j] f,g⟫) J

open MeasureTheory
/-- §3. The same set of couplings works for every test covered by Good.
The density p₂ is the absolutely continuous part of pressure curvature.
The chord bound on its integral and the a.e. covariance comparison are inputs. -/
theorem select_couplings {R δ C : ℝ} (hr : 0 < R) (hd : 0 < δ) (hc : 0 < C)
    (p₂ : ℝ → ℝ) (Good : ℝ → Prop)
    (pos : 0 ≤ᵐ[volume.restrict (Set.Icc R ((1+δ)*R))] p₂)
    (hint : IntegrableOn p₂ (Set.Icc R ((1+δ)*R)))
    (budget : ∫ β in Set.Icc R ((1+δ)*R), p₂ β ≤ C/R)
    (valid : ∀ᵐ β ∂volume.restrict (Set.Icc R ((1+δ)*R)), Good β) :
    ∃ S : Set ℝ, S ⊆ Set.Icc R ((1+δ)*R) ∧ δ*R/2 ≤ volume.real S ∧
      ∀ β ∈ S, Good β ∧ p₂ β ≤ 2*C/(δ*R^2) := by
  let I := Set.Icc R ((1+δ)*R)
  let μ := volume.restrict I
  let t := 2*C/(δ*R^2)
  let bad := {x | t ≤ p₂ x}
  have ht : 0 < t := by unfold t; positivity
  have fee : t * μ.real bad ≤ C/R :=
    (mul_meas_ge_le_integral_of_nonneg pos hint t).trans budget
  have cost : μ.real bad ≤ δ*R/2 := by
    apply le_of_mul_le_mul_left _ ht
    exact fee.trans_eq (by unfold t; field_simp)
  let G := {β | Good β ∧ β ∉ bad}
  refine ⟨G ∩ I, Set.inter_subset_right, ?_, ?_⟩
  · have eq : μ.real G = μ.real badᶜ := by
      apply measureReal_congr
      filter_upwards [valid] with x hx
      exact and_iff_right hx
    have len : μ.real Set.univ = δ*R := by
      rw [measureReal_restrict_apply_univ, Real.volume_real_Icc_of_le
        (by nlinarith : R ≤ (1+δ)*R)]
      ring
    have low : δ*R/2 ≤ μ.real G := by
      have : IsFiniteMeasure μ := by unfold μ I; infer_instance
      rw [eq, measureReal_compl₀ (nullMeasurableSet_le
        aemeasurable_const hint.aemeasurable), len]
      linarith
    rwa [measureReal_restrict_apply' measurableSet_Icc] at low
  · intro β h
    exact ⟨h.1.1, le_of_not_ge h.1.2⟩

/-- Simultaneous version. The null set for the pressure comparison is
independent of the test. The family of labels, Hilbert space, and even the
transfer may vary with β. Only the two covariance inequalities and an
integrated curvature budget are needed. -/
theorem uniform_correction {R δ C : ℝ} (hr : 2 ≤ R) (hd : 0 < δ)
    (hw : δ ≤ 1) (hc : 0 < C) (p₂ : ℝ → ℝ)
    (pos : 0 ≤ᵐ[volume.restrict (Set.Icc R ((1+δ)*R))] p₂)
    (hint : IntegrableOn p₂ (Set.Icc R ((1+δ)*R)))
    (budget : ∫ β in Set.Icc R ((1+δ)*R), p₂ β ≤ C/R)
    {I : ℝ → Type*} (V : ℝ → Type*) [∀ β, NormedAddCommGroup (V β)]
    [∀ β, InnerProductSpace ℝ (V β)]
    (U : ∀ β, V β →L[ℝ] V β) (vac : ∀ β, V β) (block : ∀ β, Transfer.Block (U β) (vac β))
    (v : ∀ β, I β → V β) (mass : ∀ β, I β → ℝ) (hm : ∀ β i, 0 ≤ mass β i)
    (variance : ∀ β ∈ Set.Icc R ((1+δ)*R), ∀ i,
      2*mass β i ≤ ((6*β+4)*(594*β+386))*‖v β i‖^2)
    (cov : ∀ᵐ β ∂volume.restrict (Set.Icc R ((1+δ)*R)), ∀ i N,
      window (fun k => ⟪v β i,(U β)^[k] (v β i)⟫) N ≤ (N:ℝ)*(p₂ β*mass β i)) :
    ∃ S : Set ℝ, S ⊆ Set.Icc R ((1+δ)*R) ∧ δ*R/2 ≤ volume.real S ∧
      ∀ β ∈ S, ∀ i, Integrated (U β) (v β i) (19334*C/δ) ∧
        ∀ b : ℕ, ‖(U β)^[b] (v β i)‖^2 ≤
          (19334*C/δ)*‖v β i‖^2/(2*b+1) := by
  obtain ⟨S,sub,len,good⟩ := select_couplings (by linarith : 0 < R) hd hc p₂ _ pos hint budget cov
  refine ⟨S,sub,len,?_⟩
  intro β hb i
  obtain ⟨lo,hi⟩ := sub hb
  obtain ⟨cv,small⟩ := good β hb
  have int := selected (block β) hc.le hr hd hw lo hi
    (fun N => (cv i N).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right small (hm β i)) (Nat.cast_nonneg N))) (variance β (sub hb) i)
  refine ⟨int,?_⟩
  intro b
  rw [← even (block β), le_div_iff₀ (by positivity)]
  have l := sum_le_sum (s := range (2*b+1)) fun k hk =>
    decreasing (block β) (v β i) (show k ≤ 2*b from Nat.le_of_lt_succ (mem_range.mp hk))
  simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat, Nat.cast_one] at l
  rw [mul_comm]
  exact l.trans (int _)

omit [InnerProductSpace ℝ H] in
/-- §1. The factor 1/6 for a single orientation yields 1 for six
orientations and 1/2 for the three purely spatial orientations. -/
theorem orientations {d : ℕ} (X : Fin d → H) (mass : Fin d → ℝ) (p₂ : ℝ)
    (single : ∀ i, ‖X i‖^2 ≤ p₂/6 * mass i) :
    ‖∑ i, X i‖^2 ≤ (d:ℝ)/6*p₂ * ∑ i, mass i := by
  calc
    _ ≤ (∑ i, ‖X i‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _
    _ ≤ (d:ℝ) * ∑ i, ‖X i‖ ^ 2 := by
      simpa using sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin d))
        (fun _ => (1 : ℝ)) (fun i => ‖X i‖)
    _ ≤ _ := by
      have l := sum_le_sum (s := univ) (fun i _ => single i)
      rw [← mul_sum] at l
      linarith only [mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (α := ℝ) d)]

/-- Count the ordered face pairs directly. At (e,d) the i-th summand
comes from the i-th face through e and vanishes unless d is on that face.
The bound uses the set of sides, so repeated side labels cannot inflate it. -/
theorem hessian_of_support (flags : (E × Fin 4) ≃ (P × Fin 4))
    (sides : P → Finset E) (card : ∀ p, (sides p).card ≤ 4)
    (c : P → ℝ) (v : E → E → Fin 4 → H)
    (support : ∀ e d i, d ∉ sides (flags (e,i)).1 → v e d i = 0)
    (size : ∀ e d i, ‖v e d i‖^2 ≤ 3*c (flags (e,i)).1 ^ 2) :
    ∑ e, ∑ d, ‖∑ i, v e d i‖^2 ≤ 192 * ∑ p, c p ^ 2 := by
  classical
  let a (e d : E) (i : Fin 4) :=
    if d ∈ sides (flags (e,i)).1 then c (flags (e,i)).1 else 0
  have b (e d : E) : ‖∑ i, v e d i‖^2 ≤ 12 * ∑ i, a e d i ^ 2 := by
    apply four_blocks
    intro i
    unfold a
    split
    · exact size _ _ _
    · rename_i h
      simp [support e d i h]
  have count (e : E) (i : Fin 4) :
      ∑ d, a e d i ^ 2 ≤ 4*c (flags (e,i)).1 ^ 2 := by
    simp only [a, ite_pow, zero_pow (by decide : 2 ≠ 0), ← sum_filter,
      filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card _) (sq_nonneg _)
  have total : ∑ e, ∑ i : Fin 4, c (flags (e,i)).1 ^ 2 = 4 * ∑ p, c p ^ 2 := by
    have eq := Equiv.sum_comp flags (fun pi => c pi.1 ^ 2)
    simpa only [Fintype.sum_prod_type, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_ofNat, ← mul_sum] using eq
  calc
    _ ≤ ∑ e, 48 * ∑ i : Fin 4, c (flags (e,i)).1 ^ 2 := by
      apply sum_le_sum
      intro e _
      apply (sum_le_sum (s := univ) (fun d _ => b e d)).trans
      rw [← mul_sum, sum_comm]
      have h := sum_le_sum (s := univ) (fun i _ => count e i)
      rw [← mul_sum] at h
      linarith only [h]
    _ = _ := by rw [← mul_sum, total]; ring

open YMMassGap
/-- Each spatial face is represented by its base and the omitted spatial
axis. Pick one of the two in-plane directions and the near or far edge.
The remaining time coordinate is preserved, including at a periodic seam. -/
def faceFlags (L T : ℕ) [NeZero L] [NeZero T] :
    ((Site4 L T × Fin 3) × Fin 4) ≃ ((Site4 L T × Fin 3) × Fin 4) where
  toFun ei :=
    let ((x,d),i) := ei
    let a : Fin 3 := if i.val < 2 then 1 else 2
    let y := if i.val % 2 = 0 then x else backSite4 x (d-a).castSucc
    ((y,d+a),i)
  invFun pi :=
    let ((x,n),i) := pi
    let a : Fin 3 := if i.val < 2 then 1 else 2
    let y := if i.val % 2 = 0 then x else stepSite4 x (n-a-a).castSucc
    ((y,n-a),i)
  left_inv := by
    rintro ⟨⟨x,d⟩,i⟩
    dsimp
    split_ifs <;> simp [stepSite4_backSite4]
  right_inv := by
    rintro ⟨⟨x,d⟩,i⟩
    dsimp
    split_ifs <;> simp [backSite4_stepSite4]

variable {L Tm : ℕ} [NeZero L] [NeZero Tm]

def incident (x : Site4 L Tm) (d : Fin 3) (i : Fin 4) :=
  let p := (faceFlags L Tm ((x,d),i)).1
  plaqLinks4 p.1 (p.2-1).castSucc (p.2-2).castSucc

def opposite (x : Site4 L Tm) (d : Fin 3) (i : Fin 4) : Site4 L Tm :=
  let a : Fin 3 := if i.val < 2 then 1 else 2
  if i.val % 2 = 0 then stepSite4 x (d-a).castSucc else backSite4 x (d-a).castSucc

set_option maxHeartbeats 600000 in
/-- The two sides parallel to the marked link in the actual Wilson face. -/
theorem parallel (x y : Site4 L Tm) (d : Fin 3) (i : Fin 4) :
    (y,d.castSucc) ∈ incident x d i ↔ y = x ∨ y = opposite x d i := by
  fin_cases d <;> fin_cases i <;>
    simp [incident, faceFlags, plaqLinks4, opposite, Fin.sub_def, show (-1 : Fin 3) = 2 by decide, show (-2 : Fin 3) = 1 by decide,
      stepSite4_backSite4, or_comm]

theorem distinct_steps (hl : 3 ≤ L) (a : Fin L) :
    finSuccMod a ≠ finPredMod a := by
  intro h
  have eq := congrArg Fin.val h
  change (a.val+1)%L = (a.val+L-1)%L at eq
  by_cases z : a.val = 0
  · rw [z, zero_add, zero_add, Nat.mod_eq_of_lt (by omega : 1 < L),
      Nat.mod_eq_of_lt (by omega : L-1 < L)] at eq
    omega
  rw [show a.val+L-1 = a.val-1+L by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt (by omega : a.val-1 < L)] at eq
  by_cases t : a.val+1 = L
  · rw [t, Nat.mod_self] at eq
    omega
  rw [Nat.mod_eq_of_lt (by omega : a.val+1 < L)] at eq
  omega

theorem pred_ne (hl : 3 ≤ L) (a : Fin L) : finPredMod a ≠ a := by
  intro h
  have b := finSuccMod_finPredMod a
  rw [h] at b
  exact finSuccMod_ne_self (by omega) a b

set_option maxHeartbeats 1200000 in
/-- No other spatial face through the edge uses this opposite link.
Length two is excluded because positive and negative neighbors coincide. -/
theorem exclusive (hl : 3 ≤ L) (x : Site4 L Tm) (d : Fin 3) (i j : Fin 4) :
    (opposite x d i,d.castSucc) ∈ incident x d j ↔ i = j := by
  rw [parallel]
  have hs := finSuccMod_ne_self (n := L) (by omega)
  have hp := pred_ne hl
  have hd := distinct_steps hl
  rcases x with ⟨x,y,z,t⟩
  fin_cases d <;> fin_cases i <;> fin_cases j <;>
    simp [opposite, Fin.sub_def, show (-1 : Fin 3) = 2 by decide, show (-2 : Fin 3) = 1 by decide, stepSite4, backSite4, hs, hp, hd,
      Ne.symm (hs _), Ne.symm (hp _), Ne.symm (hd _)]

end Gromov.Quantum.Plaquettes
