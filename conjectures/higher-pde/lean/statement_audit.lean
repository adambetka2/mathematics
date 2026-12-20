import higher_order_pde.defs

/-!
Independent statement audit validating every new definition in `HigherOrderPDE.Defs`
against Mathlib before proving the main theorems.
Run with:
  `lake env lean -DwarningAsError=true higher-pde/lean/statement_audit.lean`
The library does not import this file.
-/

set_option autoImplicit false
noncomputable section

open scoped ContDiff BigOperators
open Filter Topology Set Gromov.Targets Gromov.Nash
open HigherOrderPDE HigherOrderPDE.HigherIsometric HigherOrderPDE.Waring HigherOrderPDE.MongeAmpere

namespace HigherOrderPDE.StatementAudit

/-! ### 1. Combinatorics, Symmetrization, Partial Derivatives, and Support -/

section Combinatorics

/-- Fintype cardinality of `Sym (Fin n) p` equals `symDim n p = C(n + p - 1, p)` for `0 < n`. -/
theorem symSlotP_card {n : ℕ} (hn : 0 < n) (p : ℕ) :
    Fintype.card (SymSlotP n p) = symDim n p := by
  have _ := hn
  rw [Sym.card_sym_eq_multichoose, Fintype.card_fin, Nat.multichoose_eq, symDim]

/-- `symDim n 2` matches `Gromov.slots n = n * (n + 1) / 2`. -/
theorem symDim_two (n : ℕ) : symDim n 2 = n * (n + 1) / 2 := by
  unfold symDim
  cases n with
  | zero => decide
  | succ m =>
    have h1 : m + 1 + 2 - 1 = m + 2 := by omega
    rw [h1, Nat.choose_two_right]
    have h2 : m + 2 - 1 = m + 1 := by omega
    rw [h2, mul_comm]

/-- For `0 < n`, `n + kThreshold n = symDim n 2` (so `k > n(n-1)/2 ↔ n + k > s_{n,2}`). -/
theorem kThreshold_add_n {n : ℕ} (hn : 0 < n) :
    n + kThreshold n = symDim n 2 := by
  rw [symDim_two, kThreshold]
  cases n with
  | zero => omega
  | succ m =>
    simp only [Nat.add_sub_cancel]
    have h2 : (m + 1) * (m + 2) = 2 * (m + 1) + (m + 1) * m := by ring
    rw [h2, Nat.mul_add_div (by decide : 0 < 2)]

/-- Concrete dimension threshold sanity checks. -/
theorem concrete_thresholds :
    symDim 2 3 = 4 ∧ symDim 3 3 = 10 ∧ symDim 2 4 = 5 ∧ symDim 3 4 = 15 ∧
    qThreshold 1 = 2 ∧ qThreshold 2 = 8 ∧ qThreshold 3 = 21 ∧
    kThreshold 1 = 0 ∧ kThreshold 2 = 1 ∧ kThreshold 3 = 3 := by
  decide

/-- `symOfTuple` is invariant under arbitrary index permutations. -/
theorem symOfTuple_perm {n p : ℕ} (σ : Equiv.Perm (Fin p)) (I : Fin p → Fin n) :
    symOfTuple (I ∘ σ) = symOfTuple I := by
  apply Subtype.ext
  change Multiset.ofList (List.ofFn (I ∘ σ)) = Multiset.ofList (List.ofFn I)
  rw [Multiset.ext]
  intro a
  simp only [Multiset.coe_count, List.count_ofFn]
  refine Finset.card_bij (fun i _ => σ i) (fun i hi => ?_) (fun _ _ _ _ h => σ.injective h)
    (fun j hj => ⟨σ.symm j, ?_, by simp⟩)
  · simpa using hi
  · simpa using hj

/-- `symTen T` is always symmetric. -/
theorem symTen_isSym {n p : ℕ} (T : TenP n p) : IsSymTen (symTen T) := by
  intro σ I
  unfold symTen
  congr 1
  refine Fintype.sum_equiv (Equiv.mulLeft σ) _ _ fun _ => rfl

/-- `symTen` acts as the identity on already-symmetric tensors. -/
theorem symTen_of_isSym {n p : ℕ} {T : TenP n p} (hT : IsSymTen T) :
    symTen T = T := by
  funext I
  unfold symTen
  have hsum : (∑ σ : Equiv.Perm (Fin p), T (I ∘ σ)) =
      (Fintype.card (Equiv.Perm (Fin p)) : ℝ) * T I := by
    simp_rw [hT _ I, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hsum, Fintype.card_perm, Fintype.card_fin]
  have hpos : (Nat.factorial p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
  field_simp [hpos]

end Combinatorics

/-! ### 2. Partial Derivatives, Schwarz Symmetry, and Support -/

section Calculus

variable {n : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- `Reg f x` is equivalent to smoothness on an open neighborhood of `x`. -/
theorem reg_iff_open_contDiffOn {f : R n → F} {x : R n} :
    Reg f x ↔ ∃ O, IsOpen O ∧ x ∈ O ∧ ContDiffOn ℝ ∞ f O := by
  constructor
  · exact Reg.openSet
  · rintro ⟨O, hO, hx, hf⟩
    filter_upwards [hO.eventually_mem hx] with y hy
    exact hf.contDiffAt (hO.mem_nhds hy)

lemma reg_d1 {f : R n → F} {x : R n} (hf : Reg f x) (i : Fin n) : Reg (d1 i f) x :=
  hf.mono fun _ hy => (hy.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

lemma reg_coord {q : ℕ} {f : R n → R q} {x : R n} (hf : Reg f x) (r : Fin q) :
    Reg (fun y => f y r) x :=
  hf.mono fun _ hy => contDiffAt_pi.mp hy r

lemma reg_mat_entry {A : R n → Mat n} {x : R n} (hA : Reg A x) (i j : Fin n) :
    Reg (fun y => A y i j) x :=
  hA.mono fun _ hy => contDiffAt_pi.mp (contDiffAt_pi.mp hy i) j

lemma reg_mul_fn {f g : R n → ℝ} {x : R n} (hf : Reg f x) (hg : Reg g x) :
    Reg (fun y => f y * g y) x :=
  (hf.and hg).mono fun _ hy => hy.1.mul hy.2

lemma reg_add_fn {f g : R n → F} {x : R n} (hf : Reg f x) (hg : Reg g x) :
    Reg (fun y => f y + g y) x :=
  (hf.and hg).mono fun _ hy => hy.1.add hy.2

lemma reg_sub_fn {f g : R n → F} {x : R n} (hf : Reg f x) (hg : Reg g x) :
    Reg (fun y => f y - g y) x :=
  (hf.and hg).mono fun _ hy => hy.1.sub hy.2

lemma reg_const_mul {f : R n → ℝ} {x : R n} (c : ℝ) (hf : Reg f x) :
    Reg (fun y => c * f y) x :=
  hf.mono fun _ hy => contDiffAt_const.mul hy

lemma reg_smul_fn {f : R n → F} {x : R n} (c : ℝ) (hf : Reg f x) :
    Reg (c • f) x :=
  hf.mono fun _ hy => hy.const_smul c

lemma reg_sum_fn {ι : Type*} [Fintype ι] {G : ι → R n → ℝ} {x : R n}
    (hG : ∀ t, Reg (G t) x) : Reg (fun y => ∑ t : ι, G t y) x := by
  have hall : ∀ᶠ y in 𝓝 x, ∀ t : ι, ContDiffAt ℝ ∞ (G t) y :=
    Filter.eventually_all.mpr hG
  exact hall.mono fun _ hy => ContDiffAt.sum fun t _ => hy t

lemma d1_congr {f g : R n → F} {x : R n} (he : f =ᶠ[𝓝 x] g) (i : Fin n) :
    d1 i f x = d1 i g x := by
  unfold d1
  rw [he.fderiv_eq]

lemma d2_congr {f g : R n → F} {x : R n} (he : f =ᶠ[𝓝 x] g) (i j : Fin n) :
    d2 i j f x = d2 i j g x := by
  apply d1_congr _ i
  filter_upwards [he.eventuallyEq_nhds] with y hy
  exact d1_congr hy j

lemma d1_add {f g : R n → F} {x : R n} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (i : Fin n) :
    d1 i (f + g) x = d1 i f x + d1 i g x := by
  unfold d1
  rw [fderiv_add hf hg]
  rfl

lemma d1_sub {f g : R n → F} {x : R n} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (i : Fin n) :
    d1 i (f - g) x = d1 i f x - d1 i g x := by
  unfold d1
  rw [fderiv_sub hf hg]
  rfl

lemma d1_const_smul {f : R n → F} {x : R n} (hf : DifferentiableAt ℝ f x)
    (c : ℝ) (i : Fin n) :
    d1 i (c • f) x = c • d1 i f x := by
  unfold d1
  rw [fderiv_const_smul hf]
  rfl

lemma d1_fun_mul {f g : R n → ℝ} {x : R n} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (i : Fin n) :
    d1 i (fun y => f y * g y) x = d1 i f x * g x + f x * d1 i g x := by
  unfold d1
  rw [fderiv_fun_mul hf hg]
  change f x * fderiv ℝ g x (basisVector i) + g x * fderiv ℝ f x (basisVector i) = _
  ring

lemma d1_eval_coord {q : ℕ} {f : R n → R q} {x : R n} (hf : DifferentiableAt ℝ f x)
    (i : Fin n) (r : Fin q) :
    d1 i (fun y => f y r) x = d1 i f x r := by
  let proj : R q →L[ℝ] ℝ := ContinuousLinearMap.proj r
  have h : (fun y => f y r) = proj ∘ f := rfl
  unfold d1
  rw [h, fderiv_comp x proj.differentiableAt hf, proj.fderiv]
  rfl

lemma d1_sum {ι : Type*} [Fintype ι] {G : ι → R n → ℝ} {x : R n}
    (hG : ∀ t, DifferentiableAt ℝ (G t) x) (i : Fin n) :
    d1 i (fun y => ∑ t : ι, G t y) x = ∑ t : ι, d1 i (G t) x := by
  have hfn : (fun y => ∑ t : ι, G t y) = ∑ t : ι, G t := by ext y; simp
  rw [hfn]
  induction (Finset.univ : Finset ι) using Finset.cons_induction with
  | empty => simp only [Finset.sum_empty]; unfold d1; simp
  | cons t₀ S ht₀ ih =>
    rw [Finset.sum_cons, Finset.sum_cons,
        d1_add (hG t₀) (DifferentiableAt.sum fun t _ => hG t), ih]

lemma d2_eq_fderiv2 {f : R n → F} {x : R n} (hf : ContDiffAt ℝ ∞ f x) (i j : Fin n) :
    d2 i j f x = fderiv ℝ (fderiv ℝ f) x (basisVector i) (basisVector j) := by
  have hh : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  change fderiv ℝ (fun y => fderiv ℝ f y (basisVector j)) x (basisVector i) = _
  rw [fderiv_clm_apply hh (differentiableAt_const _)]
  simp

/-- `d2` agrees with Mathlib's `iteratedFDeriv ℝ 2` on basis vectors. -/
theorem d2_eq_iteratedFDeriv {f : R n → F} {x : R n} (hf : ContDiffAt ℝ ∞ f x)
    (i j : Fin n) :
    d2 i j f x = iteratedFDeriv ℝ 2 f x ![basisVector i, basisVector j] := by
  rw [d2_eq_fderiv2 hf, iteratedFDeriv_two_apply]
  rfl

/-- Schwarz symmetry of mixed second partial derivatives `d2`. -/
theorem d2_comm {f : R n → F} {x : R n} (hf : ContDiffAt ℝ ∞ f x) (i j : Fin n) :
    d2 i j f x = d2 j i f x := by
  rw [d2_eq_fderiv2 hf, d2_eq_fderiv2 hf]
  exact hf.isSymmSndFDerivAt (by simp) (basisVector i) (basisVector j)

/-- Symmetry of mixed third partial derivatives `d1 k (d2 i j f)`. -/
theorem d3_comm_12 {f : R n → F} {x : R n} (hf : Reg f x) (k i j : Fin n) :
    d1 k (d2 i j f) x = d1 i (d2 k j f) x :=
  d2_comm ((reg_d1 hf j).atPt) k i

theorem d3_comm_23 {f : R n → F} {x : R n} (hf : Reg f x) (k i j : Fin n) :
    d1 k (d2 i j f) x = d1 k (d2 j i f) x := by
  apply d1_congr _ k
  filter_upwards [hf] with y hy
  exact d2_comm hy i j

lemma d2_eval_coord {q : ℕ} {f : R n → R q} {x : R n} (hf : Reg f x)
    (i j : Fin n) (r : Fin q) :
    d2 i j (fun y => f y r) x = d2 i j f x r := by
  have he : d1 j (fun y => f y r) =ᶠ[𝓝 x] (fun y => d1 j f y r) :=
    hf.mono fun _ hy => d1_eval_coord (hy.differentiableAt (by simp)) j r
  rw [d2, d1_congr he i, d1_eval_coord ((reg_d1 hf j).atPt.differentiableAt (by simp)) i r]
  rfl

lemma d2_add {f g : R n → F} {x : R n} (hf : Reg f x) (hg : Reg g x) (i j : Fin n) :
    d2 i j (f + g) x = d2 i j f x + d2 i j g x := by
  have he : d1 j (f + g) =ᶠ[𝓝 x] d1 j f + d1 j g :=
    (hf.and hg).mono fun _ hy =>
      d1_add (hy.1.differentiableAt (by simp)) (hy.2.differentiableAt (by simp)) j
  rw [d2, d1_congr he i]
  exact d1_add ((reg_d1 hf j).atPt.differentiableAt (by simp))
    ((reg_d1 hg j).atPt.differentiableAt (by simp)) i

lemma d2_const_smul {f : R n → F} {x : R n} (hf : Reg f x) (c : ℝ) (i j : Fin n) :
    d2 i j (c • f) x = c • d2 i j f x := by
  have he : d1 j (c • f) =ᶠ[𝓝 x] c • d1 j f :=
    hf.mono fun _ hy => d1_const_smul (hy.differentiableAt (by simp)) c j
  rw [d2, d1_congr he i]
  exact d1_const_smul ((reg_d1 hf j).atPt.differentiableAt (by simp)) c i

lemma d2_sum {ι : Type*} [Fintype ι] {G : ι → R n → ℝ} {x : R n}
    (hG : ∀ t, Reg (G t) x) (i j : Fin n) :
    d2 i j (fun y => ∑ t : ι, G t y) x = ∑ t : ι, d2 i j (G t) x := by
  have he : d1 j (fun y => ∑ t : ι, G t y) =ᶠ[𝓝 x] fun y => ∑ t : ι, d1 j (G t) y := by
    have hall : ∀ᶠ y in 𝓝 x, ∀ t : ι, ContDiffAt ℝ ∞ (G t) y := Filter.eventually_all.mpr hG
    exact hall.mono fun _ hy => d1_sum (fun t => (hy t).differentiableAt (by simp)) j
  rw [d2, d1_congr he i]
  exact d1_sum (fun t => (reg_d1 (hG t) j).atPt.differentiableAt (by simp)) i

lemma d2_fun_mul {f g : R n → ℝ} {x : R n} (hf : Reg f x) (hg : Reg g x) (i j : Fin n) :
    d2 i j (fun y => f y * g y) x =
      d2 i j f x * g x + d1 j f x * d1 i g x + d1 i f x * d1 j g x + f x * d2 i j g x := by
  have he : d1 j (fun y => f y * g y) =ᶠ[𝓝 x]
      (fun y => d1 j f y * g y) + (fun y => f y * d1 j g y) :=
    (hf.and hg).mono fun _ hy =>
      d1_fun_mul (hy.1.differentiableAt (by simp)) (hy.2.differentiableAt (by simp)) j
  rw [d2, d1_congr he i]
  have hdf := (reg_d1 hf j).atPt.differentiableAt (by simp)
  have hdg := (reg_d1 hg j).atPt.differentiableAt (by simp)
  have hf0 := hf.atPt.differentiableAt (by simp)
  have hg0 := hg.atPt.differentiableAt (by simp)
  rw [d1_add (hdf.fun_mul hg0) (hf0.fun_mul hdg), d1_fun_mul hdf hg0, d1_fun_mul hf0 hdg]
  change d2 i j f x * g x + d1 j f x * d1 i g x + (d1 i f x * d1 j g x + f x * d2 i j g x) = _
  ring

omit [NormedSpace ℝ F] in
/-- For closed `K`, `Off K u` is equivalent to Mathlib's `tsupport u ⊆ K`. -/
theorem off_iff_tsupport_subset {K : Set (R n)} (hK : IsClosed K) {u : R n → F} :
    Off K u ↔ tsupport u ⊆ K := by
  constructor
  · intro h
    refine closure_minimal ?_ hK
    intro x hx
    by_contra hxK
    exact hx (h x hxK)
  · intro h x hxK
    by_contra hne
    exact hxK (h (subset_closure hne))

omit [NormedSpace ℝ F] in
/-- For compact `K`, `Off K u` implies Mathlib's `HasCompactSupport u`. -/
theorem hasCompactSupport_of_off {K : Set (R n)} (hK : IsCompact K) {u : R n → F}
    (h : Off K u) : HasCompactSupport u :=
  hK.of_isClosed_subset isClosed_closure ((off_iff_tsupport_subset hK.isClosed).mp h)

lemma diff_finset_prod {ι : Type*} [DecidableEq ι] {S : Finset ι} {G : ι → R n → ℝ} {x : R n}
    (hG : ∀ t ∈ S, DifferentiableAt ℝ (G t) x) :
    DifferentiableAt ℝ (fun y => ∏ t ∈ S, G t y) x := by
  induction S using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    have hfun : (fun y => ∏ t ∈ Finset.cons a s ha, G t y) = fun y => G a y * ∏ t ∈ s, G t y := by
      ext y; exact Finset.prod_cons ha
    rw [hfun]
    exact (hG a (Finset.mem_cons_self a s)).fun_mul
      (ih fun t ht => hG t (Finset.mem_cons_of_mem ht))

/-- `UniformCompactOpen` implies `CompactLocalOpen`. -/
theorem compactLocalOpen_of_uniform {q : ℕ} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {Phi : (R n → R q) → (R n → W)} {Valid : W → Prop} {Y : R n → R q} {K L : Set (R n)}
    (hY : ∀ x ∈ L, Reg Y x) (hU : UniformCompactOpen Phi Valid Y K L) :
    CompactLocalOpen Phi Valid Y K L := by
  intro m r hr
  obtain ⟨s, ε, hε, H⟩ := hU m r hr
  refine ⟨s, ε, hε, fun he hv ho hs => H hY (fun x _ => ?_) he hv ho hs⟩
  rw [sub_self]
  intro i _
  rw [show iteratedFDeriv ℝ i (0 : R n → R q) x = 0 from by rw [iteratedFDeriv_zero]; rfl]
  simpa using hε.le

end Calculus

/-! ### 3. Audit of Monge–Ampère & Von Kármán (`monge_ampere.lean`) -/

section MongeAmpereAudit

variable {n k : ℕ}

/-- For n = 2, k = 1, `(DetHess v x 0 1 0 1)` is the classical 2D Hessian determinant `v_{00} v_{11} - v_{01}^2`. -/
theorem detHess_two_dim (v : R 2 → R 1) (x : R 2) (hv : ContDiffAt ℝ ∞ v x) :
    DetHess v x 0 1 0 1 = d2 0 0 v x 0 * d2 1 1 v x 0 - (d2 0 1 v x 0) ^ 2 := by
  unfold DetHess
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, sq]
  rw [d2_comm hv 1 0]

/-- Exact Saint-Venant / Gauss identity: `C₂(metric2 v) = -2 * DetHess v`. -/
theorem c2_metric_eq_neg_two_detHess {v : R n → R k} {x : R n} (hv : Reg v x)
    (i j s t : Fin n) :
    C2 (metric2 v) x i j s t = -2 * DetHess v x i j s t := by
  unfold C2 metric2 DetHess
  have hterm (a b c d : Fin n) :
      d2 a c (fun y => ∑ r : Fin k, d1 b v y r * d1 d v y r) x =
        ∑ r : Fin k, (d1 a (d2 c b (fun y => v y r)) x * d1 d v x r +
          d2 c b v x r * d2 a d v x r +
          d2 a b v x r * d2 c d v x r +
          d1 b v x r * d1 a (d2 c d (fun y => v y r)) x) := by
    rw [d2_sum (fun r => reg_mul_fn (reg_coord (reg_d1 hv b) r) (reg_coord (reg_d1 hv d) r))]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hfb : Reg (fun y => d1 b v y r) x := reg_coord (reg_d1 hv b) r
    have hfd : Reg (fun y => d1 d v y r) x := reg_coord (reg_d1 hv d) r
    rw [d2_fun_mul hfb hfd a c]
    have h1b : (fun y => d1 b v y r) =ᶠ[𝓝 x] d1 b (fun y => v y r) :=
      hv.mono fun _ hy => (d1_eval_coord (hy.differentiableAt (by simp)) b r).symm
    have h1d : (fun y => d1 d v y r) =ᶠ[𝓝 x] d1 d (fun y => v y r) :=
      hv.mono fun _ hy => (d1_eval_coord (hy.differentiableAt (by simp)) d r).symm
    have ha1 : d2 a c (fun y => d1 b v y r) x = d1 a (d2 c b (fun y => v y r)) x :=
      d2_congr h1b a c
    have ha2 : d2 a c (fun y => d1 d v y r) x = d1 a (d2 c d (fun y => v y r)) x :=
      d2_congr h1d a c
    rw [ha1, ha2,
      d1_eval_coord ((reg_d1 hv b).atPt.differentiableAt (by simp)) c r,
      d1_eval_coord ((reg_d1 hv d).atPt.differentiableAt (by simp)) a r,
      d1_eval_coord ((reg_d1 hv b).atPt.differentiableAt (by simp)) a r,
      d1_eval_coord ((reg_d1 hv d).atPt.differentiableAt (by simp)) c r]
    rfl
  rw [hterm i j s t, hterm j i t s, hterm i j t s, hterm j i s t]
  rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hvr : Reg (fun y => v y r) x := reg_coord hv r
  have h3_1 : d1 i (d2 s j (fun y => v y r)) x = d1 j (d2 s i (fun y => v y r)) x := by
    rw [d3_comm_23 hvr i s j, d3_comm_12 hvr i j s, d3_comm_23 hvr j i s]
  have h3_2 : d1 i (d2 t j (fun y => v y r)) x = d1 j (d2 t i (fun y => v y r)) x := by
    rw [d3_comm_23 hvr i t j, d3_comm_12 hvr i j t, d3_comm_23 hvr j i t]
  have h3_3 : d1 i (d2 s t (fun y => v y r)) x = d1 i (d2 t s (fun y => v y r)) x :=
    d3_comm_23 hvr i s t
  have h3_4 : d1 j (d2 t s (fun y => v y r)) x = d1 j (d2 s t (fun y => v y r)) x :=
    d3_comm_23 hvr j t s
  have hc1 : d2 s j v x r = d2 j s v x r := congrFun (d2_comm hv.atPt s j) r
  have hc2 : d2 t j v x r = d2 j t v x r := congrFun (d2_comm hv.atPt t j) r
  have hc3 : d2 t i v x r = d2 i t v x r := congrFun (d2_comm hv.atPt t i) r
  have hc4 : d2 s i v x r = d2 i s v x r := congrFun (d2_comm hv.atPt s i) r
  have hc5 : d2 j i v x r = d2 i j v x r := congrFun (d2_comm hv.atPt j i) r
  have hc6 : d2 t s v x r = d2 s t v x r := congrFun (d2_comm hv.atPt t s) r
  rw [h3_1, h3_2, h3_3, h3_4, hc1, hc2, hc3, hc4, hc5, hc6]
  ring

/-- `C₂(sym(∇w)) = 0` identically for smooth vector fields `w`. -/
theorem c2_symGrad_eq_zero {w : R n → R n} {x : R n} (hw : Reg w x)
    (i j s t : Fin n) :
    C2 (symGrad w) x i j s t = 0 := by
  unfold C2 symGrad
  have hterm (a b c d : Fin n) :
      d2 a c (fun y => (1 / 2 : ℝ) * (d1 b w y d + d1 d w y b)) x =
        (1 / 2 : ℝ) * (d1 a (d2 c b (fun y => w y d)) x +
          d1 a (d2 c d (fun y => w y b)) x) := by
    have h1 : Reg (fun y => d1 b w y d) x := reg_coord (reg_d1 hw b) d
    have h2 : Reg (fun y => d1 d w y b) x := reg_coord (reg_d1 hw d) b
    have hsm : (fun y => (1 / 2 : ℝ) * (d1 b w y d + d1 d w y b)) =
        (1 / 2 : ℝ) • ((fun y => d1 b w y d) + (fun y => d1 d w y b)) := by ext y; simp
    rw [hsm, d2_const_smul (h1.add h2), d2_add h1 h2, smul_eq_mul]
    have ha (p q : Fin n) :
        d2 a c (fun y => d1 p w y q) x = d1 a (d2 c p (fun y => w y q)) x :=
      d2_congr (hw.mono fun _ hy => (d1_eval_coord (hy.differentiableAt (by simp)) p q).symm) a c
    rw [ha b d, ha d b]
  rw [hterm i j s t, hterm j i t s, hterm i j t s, hterm j i s t]
  have hwi : Reg (fun y => w y i) x := reg_coord hw i
  have hwj : Reg (fun y => w y j) x := reg_coord hw j
  have hws : Reg (fun y => w y s) x := reg_coord hw s
  have hwt : Reg (fun y => w y t) x := reg_coord hw t
  have e1 : d1 i (d2 s j (fun y => w y t)) x = d1 j (d2 s i (fun y => w y t)) x := by
    rw [d3_comm_23 hwt i s j, d3_comm_12 hwt i j s, d3_comm_23 hwt j i s]
  have e2 : d1 i (d2 s t (fun y => w y j)) x = d1 i (d2 t s (fun y => w y j)) x :=
    d3_comm_23 hwj i s t
  have e3 : d1 j (d2 t i (fun y => w y s)) x = d1 i (d2 t j (fun y => w y s)) x := by
    rw [d3_comm_23 hws j t i, d3_comm_12 hws j i t, d3_comm_23 hws i j t]
  have e4 : d1 j (d2 t s (fun y => w y i)) x = d1 j (d2 s t (fun y => w y i)) x :=
    d3_comm_23 hwi j t s
  rw [e1, e2, e3, e4]
  ring

private lemma reg_metric2 {v : R n → R k} {x : R n} (hv : Reg v x) : Reg (metric2 v) x := by
  have hd : ∀ i : Fin n, Reg (d1 i v) x := fun i => reg_d1 hv i
  have hall : ∀ᶠ y in 𝓝 x, ∀ i : Fin n, ContDiffAt ℝ ∞ (d1 i v) y := Filter.eventually_all.mpr hd
  exact hall.mono fun _ hy =>
    contDiffAt_pi.mpr fun a => contDiffAt_pi.mpr fun b =>
      ContDiffAt.sum fun r _ => (contDiffAt_pi.mp (hy a) r).mul (contDiffAt_pi.mp (hy b) r)

private lemma reg_symGrad {w : R n → R n} {x : R n} (hw : Reg w x) : Reg (symGrad w) x := by
  have hall : ∀ᶠ y in 𝓝 x, ∀ i : Fin n, ContDiffAt ℝ ∞ (d1 i w) y :=
    Filter.eventually_all.mpr fun i => reg_d1 hw i
  exact hall.mono fun _ hy =>
    contDiffAt_pi.mpr fun a => contDiffAt_pi.mpr fun b =>
      contDiffAt_const.mul ((contDiffAt_pi.mp (hy a) b).add (contDiffAt_pi.mp (hy b) a))

private lemma c2_add {A B : R n → Mat n} {x : R n} (hA : Reg A x) (hB : Reg B x)
    (i j s t : Fin n) : C2 (A + B) x i j s t = C2 A x i j s t + C2 B x i j s t := by
  unfold C2
  have hcomp (p q a b : Fin n) :
      d2 p q (fun y => (A + B) y a b) x =
        d2 p q (fun y => A y a b) x + d2 p q (fun y => B y a b) x :=
    d2_add (reg_mat_entry hA a b) (reg_mat_entry hB a b) p q
  rw [hcomp i s j t, hcomp j t i s, hcomp i t j s, hcomp j s i t]
  ring

private lemma c2_smul {A : R n → Mat n} {x : R n} (c : ℝ) (hA : Reg A x)
    (i j s t : Fin n) : C2 (c • A) x i j s t = c * C2 A x i j s t := by
  unfold C2
  have hcomp (p q a b : Fin n) :
      d2 p q (fun y => (c • A) y a b) x = c * d2 p q (fun y => A y a b) x := by
    have hfn : (fun y => (c • A) y a b) = c • (fun y => A y a b) := rfl
    rw [hfn, d2_const_smul (reg_mat_entry hA a b) c p q, smul_eq_mul]
  rw [hcomp i s j t, hcomp j t i s, hcomp i t j s, hcomp j s i t]
  ring

private lemma c2_congr {A B : R n → Mat n} {x : R n} (hAB : A =ᶠ[𝓝 x] B)
    (i j s t : Fin n) : C2 A x i j s t = C2 B x i j s t := by
  unfold C2
  have hcomp (p q a b : Fin n) :
      d2 p q (fun y => A y a b) x = d2 p q (fun y => B y a b) x :=
    d2_congr (hAB.mono fun _ hy => congrFun (congrFun hy a) b) p q
  rw [hcomp i s j t, hcomp j t i s, hcomp i t j s, hcomp j s i t]

/-- Fundamental Von Kármán compatibility identity: `C₂(VK(v, w)) = -DetHess v`. -/
theorem c2_VK_eq_neg_detHess {v : R n → R k} {w : R n → R n} {x : R n}
    (hv : Reg v x) (hw : Reg w x) (i j s t : Fin n) :
    C2 (VK v w) x i j s t = -DetHess v x i j s t := by
  have hm := reg_metric2 hv
  have hsg := reg_symGrad hw
  have hvk : VK v w = (1 / 2 : ℝ) • metric2 v + symGrad w := by ext y a b; rfl
  rw [hvk, c2_add (reg_smul_fn (1 / 2 : ℝ) hm) hsg, c2_smul _ hm,
      c2_metric_eq_neg_two_detHess hv, c2_symGrad_eq_zero hw]
  ring

/-- `C₂(A)` automatically satisfies all algebraic Riemann symmetries and 1st & 2nd Bianchi identities. -/
theorem c2_curvatureCompat {A : R n → Mat n} {x : R n} (hA : Reg A x)
    (hsym : ∀ᶠ y in 𝓝 x, IsSymMat (A y)) :
    CurvatureCompat (C2 A) x := by
  have hcomp (a b : Fin n) : Reg (fun y => A y a b) x := reg_mat_entry hA a b
  have hsym2 (p q a b : Fin n) :
      d2 p q (fun y => A y a b) x = d2 p q (fun y => A y b a) x :=
    d2_congr (hsym.mono fun _ hy => hy a b) p q
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i j s t; unfold C2; ring
  · intro i j s t; unfold C2; ring
  · intro i j s t
    unfold C2
    rw [d2_comm (hcomp j t).atPt i s, d2_comm (hcomp i s).atPt j t,
        d2_comm (hcomp j s).atPt i t, d2_comm (hcomp i t).atPt j s,
        hsym2 s i j t, hsym2 t j i s, hsym2 t i j s, hsym2 s j i t]
    ring
  · intro i j s t
    unfold C2
    rw [hsym2 i s j t, hsym2 i t j s, hsym2 i j s t,
        d2_comm (hcomp s j).atPt i t, d2_comm (hcomp i t).atPt s j,
        hsym2 t i s j,
        d2_comm (hcomp i s).atPt t j, d2_comm (hcomp i j).atPt t s]
    ring
  · intro m i j s t
    have hc2_d1 (u p q r l : Fin n) :
        d1 u (fun y => C2 A y p q r l) x =
          d1 u (d2 p r (fun y => A y q l)) x + d1 u (d2 q l (fun y => A y p r)) x
          - d1 u (d2 p l (fun y => A y q r)) x - d1 u (d2 q r (fun y => A y p l)) x := by
      have f1 : DifferentiableAt ℝ (d2 p r (fun y => A y q l)) x :=
        (reg_d1 (reg_d1 (hcomp q l) r) p).atPt.differentiableAt (by simp)
      have f2 : DifferentiableAt ℝ (d2 q l (fun y => A y p r)) x :=
        (reg_d1 (reg_d1 (hcomp p r) l) q).atPt.differentiableAt (by simp)
      have f3 : DifferentiableAt ℝ (d2 p l (fun y => A y q r)) x :=
        (reg_d1 (reg_d1 (hcomp q r) l) p).atPt.differentiableAt (by simp)
      have f4 : DifferentiableAt ℝ (d2 q r (fun y => A y p l)) x :=
        (reg_d1 (reg_d1 (hcomp p l) r) q).atPt.differentiableAt (by simp)
      change d1 u (((d2 p r (fun y => A y q l) + d2 q l (fun y => A y p r))
        - d2 p l (fun y => A y q r)) - d2 q r (fun y => A y p l)) x = _
      rw [d1_sub ((f1.add f2).sub f3) f4, d1_sub (f1.add f2) f3, d1_add f1 f2]
    rw [hc2_d1 m i j s t, hc2_d1 s i j t m, hc2_d1 t i j m s]
    have c1 := d3_comm_12 (hcomp j t) m i s; rw [d3_comm_23 (hcomp j t) i m s] at c1
    have c2 := d3_comm_12 (hcomp i s) m j t; rw [d3_comm_23 (hcomp i s) j m t] at c2
    have c3 := d3_comm_12 (hcomp j s) m i t; rw [d3_comm_23 (hcomp j s) i m t] at c3
    have c4 := d3_comm_12 (hcomp i t) m j s; rw [d3_comm_23 (hcomp i t) j m s] at c4
    have c5 := d3_comm_12 (hcomp j m) s i t; rw [d3_comm_23 (hcomp j m) i s t] at c5
    have c6 := d3_comm_12 (hcomp i m) s j t; rw [d3_comm_23 (hcomp i m) j s t] at c6
    have d1' := d3_comm_12 (hcomp j t) s i m
    have d2' := d3_comm_12 (hcomp i s) t j m
    have d3' := d3_comm_12 (hcomp j s) t i m
    have d4' := d3_comm_12 (hcomp i t) s j m
    have d5' := d3_comm_12 (hcomp j m) t i s
    have d6' := d3_comm_12 (hcomp i m) t j s
    linarith [c1, c2, c3, c4, c5, c6, d1', d2', d3', d4', d5', d6']

/-- `DetHess v` automatically satisfies `CurvatureCompat`. -/
theorem detHess_curvatureCompat {v : R n → R k} {x : R n} (hv : Reg v x) :
    CurvatureCompat (DetHess v) x := by
  have hm := reg_metric2 hv
  have hsym : ∀ᶠ y in 𝓝 x, IsSymMat (metric2 v y) :=
    Eventually.of_forall fun _ i j => Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hc := c2_curvatureCompat hm hsym
  have heq : DetHess v =ᶠ[𝓝 x] (-(1 / 2 : ℝ)) • C2 (metric2 v) := by
    filter_upwards [eventually_eventually_nhds.mpr hv] with y hy
    ext i j s t
    simp only [Pi.smul_apply, smul_eq_mul, c2_metric_eq_neg_two_detHess hy]
    ring
  have hpt (i j s t : Fin n) : DetHess v x i j s t = -(1 / 2 : ℝ) * C2 (metric2 v) x i j s t := by
    rw [c2_metric_eq_neg_two_detHess hv]; ring
  refine ⟨fun i j s t => by rw [hpt, hpt, hc.1 i j s t]; ring,
    fun i j s t => by rw [hpt, hpt, hc.2.1 i j s t]; ring,
    fun i j s t => by rw [hpt, hpt, hc.2.2.1 i j s t],
    fun i j s t => by rw [hpt, hpt, hpt]; linarith [hc.2.2.2.1 i j s t], ?_⟩
  intro m i j s t
  have hd (p a b c d : Fin n) :
      d1 p (fun y => DetHess v y a b c d) x =
        -(1 / 2 : ℝ) * d1 p (fun y => C2 (metric2 v) y a b c d) x := by
    have hf : (fun y => DetHess v y a b c d) =ᶠ[𝓝 x]
        (-(1 / 2 : ℝ)) • (fun y => C2 (metric2 v) y a b c d) :=
      heq.mono fun _ hy => congrFun (congrFun (congrFun (congrFun hy a) b) c) d
    rw [d1_congr hf p]
    have hdiff : DifferentiableAt ℝ (fun y => C2 (metric2 v) y a b c d) x := by
      have f1 := (reg_d1 (reg_d1 (reg_mat_entry hm b d) c) a).atPt.differentiableAt (by simp)
      have f2 := (reg_d1 (reg_d1 (reg_mat_entry hm a c) d) b).atPt.differentiableAt (by simp)
      have f3 := (reg_d1 (reg_d1 (reg_mat_entry hm b c) d) a).atPt.differentiableAt (by simp)
      have f4 := (reg_d1 (reg_d1 (reg_mat_entry hm a d) c) b).atPt.differentiableAt (by simp)
      exact ((f1.add f2).sub f3).sub f4
    simpa [smul_eq_mul] using d1_const_smul hdiff (-(1 / 2 : ℝ)) p
  rw [hd m i j s t, hd s i j t m, hd t i j m s]
  linarith [hc.2.2.2.2 m i j s t]

/-- Exact quadratic expansion of `VK`. -/
theorem vk_exact_quadratic {v dv : R n → R k} {w dw : R n → R n} {x : R n}
    (hv : DifferentiableAt ℝ v x) (hdv : DifferentiableAt ℝ dv x)
    (hw : DifferentiableAt ℝ w x) (hdw : DifferentiableAt ℝ dw x) :
    VK (v + dv) (w + dw) x =
      VK v w x + linVK v dv dw x + (1 / 2 : ℝ) • metric2 dv x := by
  ext i j
  simp only [VK, linVK, symGrad, metric2, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    d1_add hv hdv, d1_add hw hdw]
  have hsum : (∑ a : Fin k, (d1 i v x a + d1 i dv x a) * (d1 j v x a + d1 j dv x a)) =
      (∑ a : Fin k, d1 i v x a * d1 j v x a) +
      (∑ a : Fin k, (d1 i v x a * d1 j dv x a + d1 j v x a * d1 i dv x a)) +
      (∑ a : Fin k, d1 i dv x a * d1 j dv x a) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun _ _ => by ring
  rw [hsum]
  ring

/-- Genuine Mathlib scalar derivative of `VK` at `t = 0`. -/
theorem vk_first_variation {v dv : R n → R k} {w dw : R n → R n} {x : R n}
    (hv : DifferentiableAt ℝ v x) (hdv : DifferentiableAt ℝ dv x)
    (hw : DifferentiableAt ℝ w x) (hdw : DifferentiableAt ℝ dw x) (i j : Fin n) :
    HasDerivAt (fun t : ℝ => VK (v + t • dv) (w + t • dw) x i j) (linVK v dv dw x i j) 0 := by
  let a := VK v w x i j
  let b := linVK v dv dw x i j
  let e := (1 / 2 : ℝ) * metric2 dv x i j
  have ht := hasDerivAt_id' (0 : ℝ)
  have he : HasDerivAt (fun t : ℝ => a + t * b + t * t * e) b 0 := by
    simpa using ((hasDerivAt_const (0 : ℝ) a).fun_add (ht.mul_const b)).fun_add
      ((ht.fun_mul ht).mul_const e)
  apply he.congr_of_eventuallyEq
  filter_upwards with t
  have hq := congrFun (congrFun (vk_exact_quadratic hv (hdv.const_smul t) hw (hdw.const_smul t)) i) j
  rw [hq]
  simp only [a, b, e, linVK, symGrad, metric2, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    d1_const_smul hdv t, d1_const_smul hdw t]
  have s1 : (∑ r : Fin k, (d1 i v x r * (t * d1 j dv x r) + d1 j v x r * (t * d1 i dv x r))) =
      t * ∑ r : Fin k, (d1 i v x r * d1 j dv x r + d1 j v x r * d1 i dv x r) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
  have s2 : (∑ r : Fin k, (t * d1 i dv x r) * (t * d1 j dv x r)) =
      t * t * ∑ r : Fin k, d1 i dv x r * d1 j dv x r := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
  rw [s1, s2]
  ring

/-- Genuine Mathlib scalar derivative of `DetHess` at `t = 0`. -/
theorem detHess_first_variation {v dv : R n → R k} {x : R n}
    (hv : Reg v x) (hdv : Reg dv x) (i j s t : Fin n) :
    HasDerivAt (fun τ : ℝ => DetHess (v + τ • dv) x i j s t) (linDetHess v dv x i j s t) 0 := by
  let a := DetHess v x i j s t
  let b := linDetHess v dv x i j s t
  let e := DetHess dv x i j s t
  have ht := hasDerivAt_id' (0 : ℝ)
  have he : HasDerivAt (fun τ : ℝ => a + τ * b + τ * τ * e) b 0 := by
    simpa using ((hasDerivAt_const (0 : ℝ) a).fun_add (ht.mul_const b)).fun_add
      ((ht.fun_mul ht).mul_const e)
  apply he.congr_of_eventuallyEq
  filter_upwards with τ
  have hd2 (p q : Fin n) (c : Fin k) :
      d2 p q (v + τ • dv) x c = d2 p q v x c + τ * d2 p q dv x c := by
    rw [d2_add hv (reg_smul_fn τ hdv) p q, d2_const_smul hdv τ p q]
    rfl
  simp only [a, b, e, DetHess, linDetHess, hd2]
  rw [mul_sub, mul_sub, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  have hS (p q r l : Fin n) :
      (∑ c : Fin k, (d2 p q v x c + τ * d2 p q dv x c) * (d2 r l v x c + τ * d2 r l dv x c)) =
        (∑ c : Fin k, d2 p q v x c * d2 r l v x c) +
        (∑ c : Fin k, τ * (d2 p q v x c * d2 r l dv x c + d2 p q dv x c * d2 r l v x c)) +
        (∑ c : Fin k, τ * τ * (d2 p q dv x c * d2 r l dv x c)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun _ _ => by ring
  rw [hS i s j t, hS i t j s]
  ring

/-- Linearized compatibility: `C₂(linVK v dv dw) = -linDetHess v dv`. -/
theorem c2_linVK_eq_neg_linDetHess {v dv : R n → R k} {w dw : R n → R n} {x : R n}
    (hv : Reg v x) (hdv : Reg dv x) (hw : Reg w x) (hdw : Reg dw x) (i j s t : Fin n) :
    C2 (linVK v dv dw) x i j s t = -linDetHess v dv x i j s t := by
  have h1 := c2_VK_eq_neg_detHess (hv.add hdv) (hw.add hdw) i j s t
  have h2 := c2_VK_eq_neg_detHess hv hw i j s t
  have h3 := c2_metric_eq_neg_two_detHess hdv i j s t
  have hq : VK (v + dv) (w + dw) =ᶠ[𝓝 x] VK v w + linVK v dv dw + (1 / 2 : ℝ) • metric2 dv := by
    filter_upwards [hv, hdv, hw, hdw] with y hy1 hy2 hy3 hy4
    exact vk_exact_quadratic (hy1.differentiableAt (by simp)) (hy2.differentiableAt (by simp))
      (hy3.differentiableAt (by simp)) (hy4.differentiableAt (by simp))
  have hvk_reg : Reg (VK v w) x := by
    have h1' : VK v w = (1 / 2 : ℝ) • metric2 v + symGrad w := by ext y a b; rfl
    rw [h1']; exact (reg_smul_fn (1 / 2 : ℝ) (reg_metric2 hv)).add (reg_symGrad hw)
  have hlin_reg : Reg (linVK v dv dw) x := by
    have hdv1 : ∀ᶠ y in 𝓝 x, ∀ i : Fin n, ContDiffAt ℝ ∞ (d1 i v) y :=
      Filter.eventually_all.mpr fun i => reg_d1 hv i
    have hdv2 : ∀ᶠ y in 𝓝 x, ∀ i : Fin n, ContDiffAt ℝ ∞ (d1 i dv) y :=
      Filter.eventually_all.mpr fun i => reg_d1 hdv i
    have hdw1 : ∀ᶠ y in 𝓝 x, ∀ i : Fin n, ContDiffAt ℝ ∞ (d1 i dw) y :=
      Filter.eventually_all.mpr fun i => reg_d1 hdw i
    filter_upwards [hdv1, hdv2, hdw1] with y hv' hdv' hdw'
    refine contDiffAt_pi.mpr fun a => contDiffAt_pi.mpr fun b => ?_
    exact (contDiffAt_const.mul (ContDiffAt.sum fun r _ =>
        ((contDiffAt_pi.mp (hv' a) r).mul (contDiffAt_pi.mp (hdv' b) r)).add
        ((contDiffAt_pi.mp (hv' b) r).mul (contDiffAt_pi.mp (hdv' a) r)))).add
      (contDiffAt_const.mul ((contDiffAt_pi.mp (hdw' a) b).add (contDiffAt_pi.mp (hdw' b) a)))
  have hm_reg := reg_metric2 hdv
  have hDet : DetHess (v + dv) x i j s t =
      DetHess v x i j s t + linDetHess v dv x i j s t + DetHess dv x i j s t := by
    unfold DetHess linDetHess
    simp only [d2_add hv hdv, Pi.add_apply]
    have hS (p q r l : Fin n) :
        (∑ c : Fin k, (d2 p q v x c + d2 p q dv x c) * (d2 r l v x c + d2 r l dv x c)) =
          (∑ c : Fin k, d2 p q v x c * d2 r l v x c) +
          (∑ c : Fin k, (d2 p q v x c * d2 r l dv x c + d2 p q dv x c * d2 r l v x c)) +
          (∑ c : Fin k, d2 p q dv x c * d2 r l dv x c) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun _ _ => by ring
    rw [hS i s j t, hS i t j s]; ring
  change C2 (VK (v + dv) (w + dw)) x i j s t = -DetHess (v + dv) x i j s t at h1
  rw [c2_congr hq, c2_add (hvk_reg.add hlin_reg) (reg_smul_fn (1 / 2 : ℝ) hm_reg),
      c2_add hvk_reg hlin_reg, c2_smul _ hm_reg, h2, h3, hDet] at h1
  linarith

/-- Formal L²-adjoint Green's identity for `linVK` and `(adjVK_v, adjVK_w)`. -/
theorem adjVK_greens_identity {v dv : R n → R k} {dw : R n → R n} {E : R n → Mat n} {x : R n}
    (hv : Reg v x) (hdv : Reg dv x) (hdw : Reg dw x) (hE : Reg E x) (hsym : IsSymMat (E x)) :
    (∑ i : Fin n, ∑ j : Fin n, linVK v dv dw x i j * E x i j) -
    ((∑ a : Fin k, dv x a * adjVK_v v E x a) + (∑ j : Fin n, dw x j * adjVK_w E x j)) =
    ∑ i : Fin n, d1 i (fun y =>
      (∑ a : Fin k, ∑ j : Fin n, dv y a * E y i j * d1 j v y a) +
      (∑ j : Fin n, dw y j * E y i j)) x := by
  have hRHS :
      (∑ i : Fin n, d1 i (fun y =>
        (∑ a : Fin k, ∑ j : Fin n, dv y a * E y i j * d1 j v y a) +
        (∑ j : Fin n, dw y j * E y i j)) x) =
      (∑ i : Fin n, ∑ a : Fin k, ∑ j : Fin n,
        (d1 i dv x a * (E x i j * d1 j v x a) +
         dv x a * d1 i (fun y => E y i j * d1 j v y a) x)) +
      (∑ i : Fin n, ∑ j : Fin n,
        (d1 i dw x j * E x i j + dw x j * d1 i (fun y => E y i j) x)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hterm1 (a : Fin k) (j : Fin n) :
        DifferentiableAt ℝ (fun y => dv y a * E y i j * d1 j v y a) x :=
      (((reg_coord hdv a).atPt.differentiableAt (by simp)).fun_mul
        ((reg_mat_entry hE i j).atPt.differentiableAt (by simp))).fun_mul
      ((reg_coord (reg_d1 hv j) a).atPt.differentiableAt (by simp))
    have hterm2 (j : Fin n) : DifferentiableAt ℝ (fun y => dw y j * E y i j) x :=
      ((reg_coord hdw j).atPt.differentiableAt (by simp)).fun_mul
        ((reg_mat_entry hE i j).atPt.differentiableAt (by simp))
    have hf1 : DifferentiableAt ℝ (fun y => ∑ a : Fin k, ∑ j : Fin n, dv y a * E y i j * d1 j v y a) x :=
      DifferentiableAt.fun_sum fun a _ => DifferentiableAt.fun_sum fun j _ => hterm1 a j
    have hf2 : DifferentiableAt ℝ (fun y => ∑ j : Fin n, dw y j * E y i j) x :=
      DifferentiableAt.fun_sum fun j _ => hterm2 j
    rw [show (fun y => (∑ a : Fin k, ∑ j : Fin n, dv y a * E y i j * d1 j v y a) +
        (∑ j : Fin n, dw y j * E y i j)) =
        (fun y => ∑ a : Fin k, ∑ j : Fin n, dv y a * E y i j * d1 j v y a) +
        (fun y => ∑ j : Fin n, dw y j * E y i j) from rfl,
        d1_add hf1 hf2]
    congr 1
    · rw [d1_sum (fun a => DifferentiableAt.fun_sum fun j _ => hterm1 a j) i]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [d1_sum (fun j => hterm1 a j) i]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hassoc : (fun y => dv y a * E y i j * d1 j v y a) =
          (fun y => dv y a * (E y i j * d1 j v y a)) := by ext y; ring
      rw [hassoc, d1_fun_mul ((reg_coord hdv a).atPt.differentiableAt (by simp))
        (((reg_mat_entry hE i j).atPt.differentiableAt (by simp)).fun_mul
          ((reg_coord (reg_d1 hv j) a).atPt.differentiableAt (by simp))),
        d1_eval_coord (hdv.atPt.differentiableAt (by simp)) i a]
    · rw [d1_sum (fun j => hterm2 j) i]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [d1_fun_mul ((reg_coord hdw j).atPt.differentiableAt (by simp))
        ((reg_mat_entry hE i j).atPt.differentiableAt (by simp)),
        d1_eval_coord (hdw.atPt.differentiableAt (by simp)) i j]
  rw [hRHS]
  unfold linVK symGrad adjVK_v adjVK_w
  have hlin_v :
      (∑ i : Fin n, ∑ j : Fin n,
        (1 / 2 : ℝ) * (∑ a : Fin k, (d1 i v x a * d1 j dv x a + d1 j v x a * d1 i dv x a)) * E x i j) =
      ∑ i : Fin n, ∑ a : Fin k, ∑ j : Fin n, d1 i dv x a * (E x i j * d1 j v x a) := by
    have h1 : (∑ i : Fin n, ∑ j : Fin n,
        (1 / 2 : ℝ) * (∑ a : Fin k, d1 i v x a * d1 j dv x a) * E x i j) =
      (1 / 2 : ℝ) * ∑ i : Fin n, ∑ a : Fin k, ∑ j : Fin n, d1 i dv x a * (E x i j * d1 j v x a) := by
      rw [Finset.sum_comm]
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => by
        rw [hsym j i]; ring
    have h2 : (∑ i : Fin n, ∑ j : Fin n,
        (1 / 2 : ℝ) * (∑ a : Fin k, d1 j v x a * d1 i dv x a) * E x i j) =
      (1 / 2 : ℝ) * ∑ i : Fin n, ∑ a : Fin k, ∑ j : Fin n, d1 i dv x a * (E x i j * d1 j v x a) := by
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => by ring
    have hsplit : (∑ i : Fin n, ∑ j : Fin n,
        (1 / 2 : ℝ) * (∑ a : Fin k, (d1 i v x a * d1 j dv x a + d1 j v x a * d1 i dv x a)) * E x i j) =
        (∑ i : Fin n, ∑ j : Fin n, (1 / 2 : ℝ) * (∑ a : Fin k, d1 i v x a * d1 j dv x a) * E x i j) +
        (∑ i : Fin n, ∑ j : Fin n, (1 / 2 : ℝ) * (∑ a : Fin k, d1 j v x a * d1 i dv x a) * E x i j) := by
      simp_rw [Finset.sum_add_distrib, mul_add, add_mul, Finset.sum_add_distrib]
    rw [hsplit, h1, h2]; ring
  have hlin_w :
      (∑ i : Fin n, ∑ j : Fin n, (1 / 2 : ℝ) * (d1 i dw x j + d1 j dw x i) * E x i j) =
      ∑ i : Fin n, ∑ j : Fin n, d1 i dw x j * E x i j := by
    have h1 : (∑ i : Fin n, ∑ j : Fin n, (1 / 2 : ℝ) * d1 j dw x i * E x i j) =
        (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, d1 i dw x j * E x i j := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by rw [hsym j i]; ring
    have h2 : (∑ i : Fin n, ∑ j : Fin n, (1 / 2 : ℝ) * d1 i dw x j * E x i j) =
        (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, d1 i dw x j * E x i j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hsplit : (∑ i : Fin n, ∑ j : Fin n, (1 / 2 : ℝ) * (d1 i dw x j + d1 j dw x i) * E x i j) =
        (∑ i : Fin n, ∑ j : Fin n, (1 / 2 : ℝ) * d1 i dw x j * E x i j) +
        (∑ i : Fin n, ∑ j : Fin n, (1 / 2 : ℝ) * d1 j dw x i * E x i j) := by
      simp_rw [mul_add, add_mul, Finset.sum_add_distrib]
    rw [hsplit, h1, h2]; ring
  have hadj_v :
      (∑ i : Fin n, ∑ a : Fin k, ∑ j : Fin n, dv x a * d1 i (fun y => E y i j * d1 j v y a) x) =
      -(∑ a : Fin k, dv x a * -(∑ i : Fin n, ∑ j : Fin n, d1 i (fun y => E y i j * d1 j v y a) x)) := by
    rw [Finset.sum_comm]
    simp_rw [mul_neg, Finset.sum_neg_distrib, neg_neg, Finset.mul_sum]
  have hadj_w :
      (∑ i : Fin n, ∑ j : Fin n, dw x j * d1 i (fun y => E y i j) x) =
      -(∑ j : Fin n, dw x j * -(∑ i : Fin n, d1 i (fun y => E y i j) x)) := by
    rw [Finset.sum_comm]
    simp_rw [mul_neg, Finset.sum_neg_distrib, neg_neg, Finset.mul_sum]
  have hL : (∑ i : Fin n, ∑ j : Fin n,
      ((1 / 2 : ℝ) * (∑ a : Fin k, (d1 i v x a * d1 j dv x a + d1 j v x a * d1 i dv x a)) +
        (1 / 2 : ℝ) * (d1 i dw x j + d1 j dw x i)) * E x i j) =
      (∑ i : Fin n, ∑ a : Fin k, ∑ j : Fin n, d1 i dv x a * (E x i j * d1 j v x a)) +
      (∑ i : Fin n, ∑ j : Fin n, d1 i dw x j * E x i j) := by
    have hsp : (∑ i : Fin n, ∑ j : Fin n,
        ((1 / 2 : ℝ) * (∑ a : Fin k, (d1 i v x a * d1 j dv x a + d1 j v x a * d1 i dv x a)) +
          (1 / 2 : ℝ) * (d1 i dw x j + d1 j dw x i)) * E x i j) =
        (∑ i : Fin n, ∑ j : Fin n,
          (1 / 2 : ℝ) * (∑ a : Fin k, (d1 i v x a * d1 j dv x a + d1 j v x a * d1 i dv x a)) * E x i j) +
        (∑ i : Fin n, ∑ j : Fin n, (1 / 2 : ℝ) * (d1 i dw x j + d1 j dw x i) * E x i j) := by
      simp_rw [add_mul, Finset.sum_add_distrib]
    rw [hsp, hlin_v, hlin_w]
  rw [hL]
  simp_rw [Finset.sum_add_distrib]
  rw [hadj_v, hadj_w]
  ring

/-- Pack/split roundtrip for `VKPacked`. -/
theorem splitVK_packVK (v : R n → R k) (w : R n → R n) :
    splitVK (packVK v w) = (v, w) := by
  ext x i <;> simp [splitVK, packVK]

theorem packVK_splitVK (u : R n → R (k + n)) :
    packVK (splitVK u).1 (splitVK u).2 = u := by
  ext x i
  refine Fin.addCases (fun a => ?_) (fun j => ?_) i <;> simp [splitVK, packVK]

end MongeAmpereAudit

/-! ### 4. Audit of Gromov 73–74 Higher Isometric Immersions (`higher_isometric.lean`) -/

section HigherIsometricAudit

variable {n q : ℕ}

/-- Exact equality of the 3-term `extrinsic4` with the full `S₄` symmetrization `symTen (gram2 f x)`. -/
theorem extrinsic4_eq_symTen {f : R n → R q} {x : R n} (hf : ContDiffAt ℝ ∞ f x) :
    extrinsic4 f x = symTen (gram2 f x) := by
  funext I
  unfold extrinsic4 symTen
  have hB_sym (a b c d : Fin n) :
      gram2 f x ![a, b, c, d] = gram2 f x ![b, a, c, d] ∧
      gram2 f x ![a, b, c, d] = gram2 f x ![a, b, d, c] ∧
      gram2 f x ![a, b, c, d] = gram2 f x ![c, d, a, b] := by
    refine ⟨?_, ?_, ?_⟩
    · unfold gram2; refine Finset.sum_congr rfl fun r _ => by
        change d2 a b f x r * d2 c d f x r = d2 b a f x r * d2 c d f x r
        rw [congrFun (d2_comm hf a b) r]
    · unfold gram2; refine Finset.sum_congr rfl fun r _ => by
        change d2 a b f x r * d2 c d f x r = d2 a b f x r * d2 d c f x r
        rw [congrFun (d2_comm hf c d) r]
    · unfold gram2; refine Finset.sum_congr rfl fun r _ => by
        change d2 a b f x r * d2 c d f x r = d2 c d f x r * d2 a b f x r
        rw [mul_comm]
  have hI : I = ![I 0, I 1, I 2, I 3] := by ext t; fin_cases t <;> rfl
  let g0 := gram2 f x ![I 0, I 1, I 2, I 3]
  let g1 := gram2 f x ![I 0, I 2, I 1, I 3]
  let g2 := gram2 f x ![I 0, I 3, I 1, I 2]
  -- Group the 24 permutations by the 3 partitions of Fin 4 into two unordered pairs
  let cls (σ : Equiv.Perm (Fin 4)) : Fin 3 :=
    if (σ 0 = 0 ∧ σ 1 = 1) ∨ (σ 0 = 1 ∧ σ 1 = 0) ∨ (σ 0 = 2 ∧ σ 1 = 3) ∨ (σ 0 = 3 ∧ σ 1 = 2) then 0
    else if (σ 0 = 0 ∧ σ 1 = 2) ∨ (σ 0 = 2 ∧ σ 1 = 0) ∨ (σ 0 = 1 ∧ σ 1 = 3) ∨ (σ 0 = 3 ∧ σ 1 = 1) then 1
    else 2
  have hperm (σ : Equiv.Perm (Fin 4)) :
      gram2 f x (I ∘ σ) = if cls σ = 0 then g0 else if cls σ = 1 then g1 else g2 := by
    have hval : gram2 f x (I ∘ σ) = gram2 f x ![I (σ 0), I (σ 1), I (σ 2), I (σ 3)] := by
      congr 1; ext t; fin_cases t <;> rfl
    rw [hval]
    have h01 := σ.injective.ne (by decide : (0 : Fin 4) ≠ 1)
    have h02 := σ.injective.ne (by decide : (0 : Fin 4) ≠ 2)
    have h03 := σ.injective.ne (by decide : (0 : Fin 4) ≠ 3)
    have h12 := σ.injective.ne (by decide : (1 : Fin 4) ≠ 2)
    have h13 := σ.injective.ne (by decide : (1 : Fin 4) ≠ 3)
    have h23 := σ.injective.ne (by decide : (2 : Fin 4) ≠ 3)
    have hc (a b c d : Fin n) : gram2 f x ![a, b, c, d] = gram2 f x ![b, a, c, d] := (hB_sym a b c d).1
    have hd (a b c d : Fin n) : gram2 f x ![a, b, c, d] = gram2 f x ![a, b, d, c] := (hB_sym a b c d).2.1
    have hp (a b c d : Fin n) : gram2 f x ![a, b, c, d] = gram2 f x ![c, d, a, b] := (hB_sym a b c d).2.2
    -- Case split over the 24 concrete tuples (σ 0, σ 1, σ 2, σ 3)
    have hall : ∀ (a b c d : Fin 4), a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
        gram2 f x ![I a, I b, I c, I d] =
          if (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) then g0
          else if (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) ∨ (a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1) then g1
          else g2 := by
      intro a b c d hab hac had hbc hbd hcd
      fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
        first
        | contradiction
        | (dsimp only [g0, g1, g2]
           try (rw [ite_eq_left (by decide)])
           try (rw [ite_eq_right (by decide), ite_eq_left (by decide)])
           try (rw [ite_eq_right (by decide), ite_eq_right (by decide)])
           first
           | rfl
           | exact hc _ _ _ _
           | exact hd _ _ _ _
           | exact hp _ _ _ _
           | exact (hc _ _ _ _).trans (hd _ _ _ _)
           | exact (hp _ _ _ _).trans (hc _ _ _ _)
           | exact (hp _ _ _ _).trans (hd _ _ _ _)
           | exact ((hp _ _ _ _).trans (hc _ _ _ _)).trans (hd _ _ _ _))
    have hcls : (if cls σ = 0 then g0 else if cls σ = 1 then g1 else g2) =
        if (σ 0 = 0 ∧ σ 1 = 1) ∨ (σ 0 = 1 ∧ σ 1 = 0) ∨ (σ 0 = 2 ∧ σ 1 = 3) ∨ (σ 0 = 3 ∧ σ 1 = 2) then g0
        else if (σ 0 = 0 ∧ σ 1 = 2) ∨ (σ 0 = 2 ∧ σ 1 = 0) ∨ (σ 0 = 1 ∧ σ 1 = 3) ∨ (σ 0 = 3 ∧ σ 1 = 1) then g1
        else g2 := by
      by_cases h1 : (σ 0 = 0 ∧ σ 1 = 1) ∨ (σ 0 = 1 ∧ σ 1 = 0) ∨ (σ 0 = 2 ∧ σ 1 = 3) ∨ (σ 0 = 3 ∧ σ 1 = 2)
      · simp [cls, h1]
      · by_cases h2 : (σ 0 = 0 ∧ σ 1 = 2) ∨ (σ 0 = 2 ∧ σ 1 = 0) ∨ (σ 0 = 1 ∧ σ 1 = 3) ∨ (σ 0 = 3 ∧ σ 1 = 1)
        · simp [cls, h1, h2]
        · simp [cls, h1, h2]
    rw [hcls]
    exact hall (σ 0) (σ 1) (σ 2) (σ 3) h01 h02 h03 h12 h13 h23
  simp_rw [hperm]
  have hsum : (∑ σ : Equiv.Perm (Fin 4),
      if cls σ = 0 then g0 else if cls σ = 1 then g1 else g2) =
      ((Finset.univ.filter fun σ : Equiv.Perm (Fin 4) => cls σ = 0).card : ℝ) * g0 +
      ((Finset.univ.filter fun σ : Equiv.Perm (Fin 4) => cls σ = 1).card : ℝ) * g1 +
      ((Finset.univ.filter fun σ : Equiv.Perm (Fin 4) => cls σ = 2).card : ℝ) * g2 := by
    have hsplit (σ : Equiv.Perm (Fin 4)) :
        (if cls σ = 0 then g0 else if cls σ = 1 then g1 else g2) =
        (if cls σ = 0 then g0 else 0) + (if cls σ = 1 then g1 else 0) +
        (if cls σ = 2 then g2 else 0) := by
      generalize cls σ = c
      fin_cases c <;> simp [Fin.ext_iff]
    simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul]
    ring
  rw [hsum]
  have c0 : (Finset.univ.filter fun σ : Equiv.Perm (Fin 4) => cls σ = 0).card = 8 := by decide
  have c1 : (Finset.univ.filter fun σ : Equiv.Perm (Fin 4) => cls σ = 1).card = 8 := by decide
  have c2 : (Finset.univ.filter fun σ : Equiv.Perm (Fin 4) => cls σ = 2).card = 8 := by decide
  rw [c0, c1, c2]
  have hf4 : (Nat.factorial 4 : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [hf4]
  have hg0 : gram2 f x I = g0 := by dsimp only [g0]; rw [← hI]
  rw [hg0]
  ring

/-- `Psi2 f x` always lands in the symmetric target subspace `ValidTarget2`. -/
theorem psi2_valid {f : R n → R q} {x : R n} (hf : ContDiffAt ℝ ∞ f x) :
    ValidTarget2 (Psi2 f x) := by
  refine ⟨fun i j => ?_, ?_⟩
  · change (∑ r : Fin q, d1 i f x r * d1 j f x r) = ∑ r : Fin q, d1 j f x r * d1 i f x r
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  · rw [show (Psi2 f x).2 = symTen (gram2 f x) from extrinsic4_eq_symTen hf]
    exact symTen_isSym _

/-- Exact quadratic identity in the 2-jet: `Ψ₂(f + u) = Ψ₂(f) + linPsi2(f, u) + Ψ₂(u)`. -/
theorem psi2_exact_quadratic {f u : R n → R q} {x : R n}
    (hf : Reg f x) (hu : Reg u x) :
    Psi2 (f + u) x = Psi2 f x + linPsi2 f u x + Psi2 u x := by
  apply Prod.ext
  · ext i j
    simp only [Psi2, linPsi2, metric2, linMetric2, Prod.fst_add, Pi.add_apply,
      d1_add (hf.atPt.differentiableAt (by simp)) (hu.atPt.differentiableAt (by simp))]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun _ _ => by ring
  · ext I
    have hG (J : Fin 4 → Fin n) :
        gram2 (f + u) x J = gram2 f x J + linGram2 f u x J + gram2 u x J := by
      simp only [gram2, linGram2, d2_add hf hu, Pi.add_apply]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun _ _ => by ring
    simp only [Psi2, linPsi2, extrinsic4, linExtrinsic4, Prod.snd_add, Pi.add_apply]
    rw [hG I, hG ![I 0, I 2, I 1, I 3], hG ![I 0, I 3, I 1, I 2]]
    ring

/-- Genuine Mathlib scalar derivatives of both components of `Ψ₂` at `t = 0`. -/
theorem psi2_first_variation {f u : R n → R q} {x : R n}
    (hf : Reg f x) (hu : Reg u x) :
    (∀ i j, HasDerivAt (fun t : ℝ => (Psi2 (f + t • u) x).1 i j) ((linPsi2 f u x).1 i j) 0) ∧
    (∀ I, HasDerivAt (fun t : ℝ => (Psi2 (f + t • u) x).2 I) ((linPsi2 f u x).2 I) 0) := by
  have hlin_smul (t : ℝ) :
      linPsi2 f (t • u) x = t • linPsi2 f u x ∧ Psi2 (t • u) x = (t * t) • Psi2 u x := by
    constructor
    · apply Prod.ext
      · ext i j
        simp only [linPsi2, linMetric2, Prod.smul_fst, Pi.smul_apply, smul_eq_mul,
          d1_const_smul (hu.atPt.differentiableAt (by simp)) t, Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ => by ring
      · ext I
        have hLG (J : Fin 4 → Fin n) : linGram2 f (t • u) x J = t * linGram2 f u x J := by
          simp only [linGram2, d2_const_smul hu t, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun _ _ => by ring
        simp only [linPsi2, linExtrinsic4, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
        rw [hLG I, hLG ![I 0, I 2, I 1, I 3], hLG ![I 0, I 3, I 1, I 2]]
        ring
    · apply Prod.ext
      · ext i j
        simp only [Psi2, metric2, Prod.smul_fst, Pi.smul_apply, smul_eq_mul,
          d1_const_smul (hu.atPt.differentiableAt (by simp)) t, Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ => by ring
      · ext I
        have hG (J : Fin 4 → Fin n) : gram2 (t • u) x J = t * t * gram2 u x J := by
          simp only [gram2, d2_const_smul hu t, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun _ _ => by ring
        simp only [Psi2, extrinsic4, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
        rw [hG I, hG ![I 0, I 2, I 1, I 3], hG ![I 0, I 3, I 1, I 2]]
        ring
  have ht := hasDerivAt_id' (0 : ℝ)
  constructor
  · intro i j
    let a := (Psi2 f x).1 i j
    let b := (linPsi2 f u x).1 i j
    let e := (Psi2 u x).1 i j
    have he : HasDerivAt (fun t : ℝ => a + t * b + t * t * e) b 0 := by
      simpa using ((hasDerivAt_const (0 : ℝ) a).fun_add (ht.mul_const b)).fun_add
        ((ht.fun_mul ht).mul_const e)
    apply he.congr_of_eventuallyEq
    filter_upwards with t
    have hq := psi2_exact_quadratic hf (reg_smul_fn t hu)
    rw [hq, (hlin_smul t).1, (hlin_smul t).2]
    rfl
  · intro I
    let a := (Psi2 f x).2 I
    let b := (linPsi2 f u x).2 I
    let e := (Psi2 u x).2 I
    have he : HasDerivAt (fun t : ℝ => a + t * b + t * t * e) b 0 := by
      simpa using ((hasDerivAt_const (0 : ℝ) a).fun_add (ht.mul_const b)).fun_add
        ((ht.fun_mul ht).mul_const e)
    apply he.congr_of_eventuallyEq
    filter_upwards with t
    have hq := psi2_exact_quadratic hf (reg_smul_fn t hu)
    rw [hq, (hlin_smul t).1, (hlin_smul t).2]
    rfl

/-- Exact Gauss reconstruction of the full 2-jet Gram tensor `B(f)` from `(g(f), K⁺(f))`:
`B_{ij,kl} = K⁺_{ijkl} - (1/6)(C₂(g)_{ik,jl} + C₂(g)_{il,jk})`. -/
theorem gram2_reconstruct {f : R n → R q} {x : R n} (hf : Reg f x)
    (i j k l : Fin n) :
    gram2 f x ![i, j, k, l] =
      extrinsic4 f x ![i, j, k, l] -
      (1 / 6 : ℝ) * (C2 (metric2 f) x i k j l + C2 (metric2 f) x i l j k) := by
  rw [c2_metric_eq_neg_two_detHess hf i k j l, c2_metric_eq_neg_two_detHess hf i l j k]
  unfold extrinsic4 gram2 DetHess
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have h1 : (∑ r : Fin q, d2 i l f x r * d2 k j f x r) =
      ∑ r : Fin q, d2 i l f x r * d2 j k f x r :=
    Finset.sum_congr rfl fun r _ => by rw [congrFun (d2_comm hf.atPt k j) r]
  have h2 : (∑ r : Fin q, d2 i k f x r * d2 l j f x r) =
      ∑ r : Fin q, d2 i k f x r * d2 j l f x r :=
    Finset.sum_congr rfl fun r _ => by rw [congrFun (d2_comm hf.atPt l j) r]
  have h3 : (∑ r : Fin q, d2 i j f x r * d2 l k f x r) =
      ∑ r : Fin q, d2 i j f x r * d2 k l f x r :=
    Finset.sum_congr rfl fun r _ => by rw [congrFun (d2_comm hf.atPt l k) r]
  rw [h1, h2, h3]
  ring

/-- Formal L²-adjoint Green's identity for `linPsi2` and `adjPsi2`. -/
theorem adjPsi2_greens_identity {f u : R n → R q} {E : R n → Target2 n} {x : R n}
    (hf : Reg f x) (hu : Reg u x) (hE : Reg E x)
    (hvalid : ∀ᶠ y in 𝓝 x, ValidTarget2 (E y)) :
    ((∑ i : Fin n, ∑ j : Fin n, (linPsi2 f u x).1 i j * (E x).1 i j) +
     (∑ I : Fin 4 → Fin n, (linPsi2 f u x).2 I * (E x).2 I)) -
    (∑ r : Fin q, u x r * adjPsi2 f E x r) =
    ∑ i : Fin n, d1 i (fun y =>
      2 * (∑ r : Fin q, ∑ j : Fin n, u y r * (E y).1 i j * d1 j f y r) +
      2 * (∑ r : Fin q, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        (d1 j u y r * ((E y).2 ![i, j, k, l] * d2 k l f y r) -
         u y r * d1 j (fun z => (E z).2 ![i, j, k, l] * d2 k l f z r) y))) x := by
  have hvalid0 : ValidTarget2 (E x) := hvalid.self_of_nhds
  have hE1 (i j : Fin n) : Reg (fun y => (E y).1 i j) x :=
    hE.mono fun _ hy => contDiffAt_pi.mp (contDiffAt_pi.mp hy.fst i) j
  have hE2 (I : Fin 4 → Fin n) : Reg (fun y => (E y).2 I) x :=
    hE.mono fun _ hy => contDiffAt_pi.mp hy.snd I
  have hpair4 :
      (∑ I : Fin 4 → Fin n, linExtrinsic4 f u x I * (E x).2 I) =
      2 * ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, ∑ r : Fin q,
        d2 i j u x r * ((E x).2 ![i, j, k, l] * d2 k l f x r) := by
    have hperm_eq (σ : Equiv.Perm (Fin 4)) (g : (Fin 4 → Fin n) → ℝ) :
        (∑ I : Fin 4 → Fin n, g (I ∘ σ) * (E x).2 I) =
        ∑ I : Fin 4 → Fin n, g I * (E x).2 I := by
      refine Fintype.sum_equiv (Equiv.arrowCongr σ.symm (Equiv.refl (Fin n))) _ _ fun I => ?_
      change g (I ∘ σ) * (E x).2 I = g (I ∘ σ) * (E x).2 (I ∘ σ)
      rw [hvalid0.2 σ I]
    let σ1 : Equiv.Perm (Fin 4) := Equiv.swap 1 2
    let σ2 : Equiv.Perm (Fin 4) := Equiv.swap 1 2 * Equiv.swap 1 3
    have hσ1 (I : Fin 4 → Fin n) : ![I 0, I 2, I 1, I 3] = I ∘ σ1 := by
      ext t; fin_cases t <;> rfl
    have hσ2 (I : Fin 4 → Fin n) : ![I 0, I 3, I 1, I 2] = I ∘ σ2 := by
      ext t; fin_cases t <;> rfl
    have hlin4 :
        (∑ I : Fin 4 → Fin n, linExtrinsic4 f u x I * (E x).2 I) =
        ∑ I : Fin 4 → Fin n, linGram2 f u x I * (E x).2 I := by
      have hsp (I : Fin 4 → Fin n) :
          linExtrinsic4 f u x I * (E x).2 I =
          (1 / 3 : ℝ) * (linGram2 f u x I * (E x).2 I +
            linGram2 f u x (I ∘ σ1) * (E x).2 I +
            linGram2 f u x (I ∘ σ2) * (E x).2 I) := by
        unfold linExtrinsic4; rw [hσ1, hσ2]; ring
      simp_rw [hsp, ← Finset.mul_sum, Finset.sum_add_distrib, hperm_eq σ1, hperm_eq σ2]
      ring
    rw [hlin4]
    let τ : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3
    have hτ (I : Fin 4 → Fin n) :
        (∑ r : Fin q, d2 (I 0) (I 1) f x r * d2 (I 2) (I 3) u x r) =
        ∑ r : Fin q, d2 ((I ∘ τ) 0) ((I ∘ τ) 1) u x r * d2 ((I ∘ τ) 2) ((I ∘ τ) 3) f x r := by
      refine Finset.sum_congr rfl fun r _ => ?_
      have e0 : (I ∘ τ) 0 = I 2 := rfl
      have e1 : (I ∘ τ) 1 = I 3 := rfl
      have e2 : (I ∘ τ) 2 = I 0 := rfl
      have e3 : (I ∘ τ) 3 = I 1 := rfl
      rw [e0, e1, e2, e3, mul_comm]
    have hsplit :
        (∑ I : Fin 4 → Fin n, linGram2 f u x I * (E x).2 I) =
        2 * ∑ I : Fin 4 → Fin n,
          (∑ r : Fin q, d2 (I 0) (I 1) u x r * d2 (I 2) (I 3) f x r) * (E x).2 I := by
      unfold linGram2
      have hsp : (∑ I : Fin 4 → Fin n,
          (∑ r : Fin q, (d2 (I 0) (I 1) f x r * d2 (I 2) (I 3) u x r +
            d2 (I 0) (I 1) u x r * d2 (I 2) (I 3) f x r)) * (E x).2 I) =
        (∑ I : Fin 4 → Fin n,
          (∑ r : Fin q, d2 (I 0) (I 1) f x r * d2 (I 2) (I 3) u x r) * (E x).2 I) +
        (∑ I : Fin 4 → Fin n,
          (∑ r : Fin q, d2 (I 0) (I 1) u x r * d2 (I 2) (I 3) f x r) * (E x).2 I) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun _ _ => by rw [Finset.sum_add_distrib, add_mul]
      rw [hsp]
      have h1 : (∑ I : Fin 4 → Fin n,
          (∑ r : Fin q, d2 (I 0) (I 1) f x r * d2 (I 2) (I 3) u x r) * (E x).2 I) =
        ∑ I : Fin 4 → Fin n,
          (∑ r : Fin q, d2 (I 0) (I 1) u x r * d2 (I 2) (I 3) f x r) * (E x).2 I := by
        simp_rw [hτ]
        exact hperm_eq τ (fun I => ∑ r : Fin q, d2 (I 0) (I 1) u x r * d2 (I 2) (I 3) f x r)
      rw [h1]; ring
    rw [hsplit]
    congr 1
    let e4 : (Fin n × Fin n × Fin n × Fin n) ≃ (Fin 4 → Fin n) :=
      { toFun := fun ⟨i, j, k, l⟩ => ![i, j, k, l]
        invFun := fun I => (I 0, I 1, I 2, I 3)
        left_inv := fun ⟨_, _, _, _⟩ => rfl
        right_inv := fun I => by ext t; fin_cases t <;> rfl }
    have hrew : (∑ I : Fin 4 → Fin n,
        (∑ r : Fin q, d2 (I 0) (I 1) u x r * d2 (I 2) (I 3) f x r) * (E x).2 I) =
      ∑ p : Fin n × Fin n × Fin n × Fin n,
        (∑ r : Fin q, d2 p.1 p.2.1 u x r * d2 p.2.2.1 p.2.2.2 f x r) *
          (E x).2 ![p.1, p.2.1, p.2.2.1, p.2.2.2] := by
      refine Fintype.sum_equiv e4.symm _ _ fun I => ?_
      have hI : I = ![I 0, I 1, I 2, I 3] := by ext t; fin_cases t <;> rfl
      exact congrArg (fun J => (∑ r : Fin q, d2 (I 0) (I 1) u x r * d2 (I 2) (I 3) f x r) * (E x).2 J) hI
    rw [hrew]
    simp only [Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ring
  have hpair2 :
      (∑ i : Fin n, ∑ j : Fin n, linMetric2 f u x i j * (E x).1 i j) =
      2 * ∑ i : Fin n, ∑ r : Fin q, ∑ j : Fin n,
        d1 i u x r * ((E x).1 i j * d1 j f x r) := by
    unfold linMetric2
    simp_rw [Finset.sum_add_distrib, add_mul, Finset.sum_add_distrib]
    have h1 : (∑ i : Fin n, ∑ j : Fin n, (∑ r : Fin q, d1 i f x r * d1 j u x r) * (E x).1 i j) =
        ∑ i : Fin n, ∑ r : Fin q, ∑ j : Fin n, d1 i u x r * ((E x).1 i j * d1 j f x r) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun j _ => by
        rw [hvalid0.1 j i]; ring
    have h2 : (∑ i : Fin n, ∑ j : Fin n, (∑ r : Fin q, d1 i u x r * d1 j f x r) * (E x).1 i j) =
        ∑ i : Fin n, ∑ r : Fin q, ∑ j : Fin n, d1 i u x r * ((E x).1 i j * d1 j f x r) := by
      refine Finset.sum_congr rfl fun _ _ => ?_
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [h1, h2]; ring
  let G (i j k l : Fin n) (r : Fin q) (y : R n) : ℝ :=
    (E y).2 ![i, j, k, l] * d2 k l f y r
  have hGreg (i j k l : Fin n) (r : Fin q) : Reg (G i j k l r) x :=
    reg_mul_fn (hE2 ![i, j, k, l]) (reg_coord (reg_d1 (reg_d1 hf l) k) r)
  have hGsym (i j k l : Fin n) (r : Fin q) : G i j k l r =ᶠ[𝓝 x] G j i k l r := by
    filter_upwards [hvalid] with y hy
    change (E y).2 ![i, j, k, l] * d2 k l f y r = (E y).2 ![j, i, k, l] * d2 k l f y r
    have hsw : ![j, i, k, l] = ![i, j, k, l] ∘ Equiv.swap 0 1 := by ext t; fin_cases t <;> rfl
    rw [hsw, hy.2 (Equiv.swap 0 1)]
  have hGdiff_sym (i j k l : Fin n) (r : Fin q) (m : Fin n) :
      d1 m (G i j k l r) x = d1 m (G j i k l r) x :=
    d1_congr (hGsym i j k l r) m
  have hRHS :
      (∑ i : Fin n, d1 i (fun y =>
        2 * (∑ r : Fin q, ∑ j : Fin n, u y r * (E y).1 i j * d1 j f y r) +
        2 * (∑ r : Fin q, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
          (d1 j u y r * G i j k l r y - u y r * d1 j (G i j k l r) y))) x) =
      2 * (∑ i : Fin n, ∑ r : Fin q, ∑ j : Fin n,
        (d1 i u x r * ((E x).1 i j * d1 j f x r) +
         u x r * d1 i (fun y => (E y).1 i j * d1 j f y r) x)) +
      2 * (∑ i : Fin n, ∑ r : Fin q, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        (d2 i j u x r * G i j k l r x + d1 j u x r * d1 i (G i j k l r) x -
         d1 i u x r * d1 j (G i j k l r) x - u x r * d2 i j (G i j k l r) x)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have ht1 (r : Fin q) (j : Fin n) :
        DifferentiableAt ℝ (fun y => u y r * (E y).1 i j * d1 j f y r) x :=
      (((reg_coord hu r).atPt.differentiableAt (by simp)).fun_mul
        ((hE1 i j).atPt.differentiableAt (by simp))).fun_mul
      ((reg_coord (reg_d1 hf j) r).atPt.differentiableAt (by simp))
    have ht2 (r : Fin q) (j k l : Fin n) :
        DifferentiableAt ℝ (fun y => d1 j u y r * G i j k l r y - u y r * d1 j (G i j k l r) y) x :=
      (((reg_coord (reg_d1 hu j) r).atPt.differentiableAt (by simp)).fun_mul
        ((hGreg i j k l r).atPt.differentiableAt (by simp))).fun_sub
      (((reg_coord hu r).atPt.differentiableAt (by simp)).fun_mul
        ((reg_d1 (hGreg i j k l r) j).atPt.differentiableAt (by simp)))
    have hf1 : DifferentiableAt ℝ (fun y => ∑ r : Fin q, ∑ j : Fin n, u y r * (E y).1 i j * d1 j f y r) x :=
      DifferentiableAt.fun_sum fun r _ => DifferentiableAt.fun_sum fun j _ => ht1 r j
    have hf2 : DifferentiableAt ℝ (fun y => ∑ r : Fin q, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        (d1 j u y r * G i j k l r y - u y r * d1 j (G i j k l r) y)) x :=
      DifferentiableAt.fun_sum fun r _ => DifferentiableAt.fun_sum fun j _ =>
        DifferentiableAt.fun_sum fun k _ => DifferentiableAt.fun_sum fun l _ => ht2 r j k l
    have hsplit : (fun y =>
        2 * (∑ r : Fin q, ∑ j : Fin n, u y r * (E y).1 i j * d1 j f y r) +
        2 * (∑ r : Fin q, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
          (d1 j u y r * G i j k l r y - u y r * d1 j (G i j k l r) y))) =
        (2 : ℝ) • (fun y => ∑ r : Fin q, ∑ j : Fin n, u y r * (E y).1 i j * d1 j f y r) +
        (2 : ℝ) • (fun y => ∑ r : Fin q, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
          (d1 j u y r * G i j k l r y - u y r * d1 j (G i j k l r) y)) := rfl
    rw [hsplit, d1_add (hf1.const_smul 2) (hf2.const_smul 2),
        d1_const_smul hf1 2, d1_const_smul hf2 2, smul_eq_mul, smul_eq_mul]
    congr 1
    · congr 1
      rw [d1_sum (fun r => DifferentiableAt.fun_sum fun j _ => ht1 r j) i]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [d1_sum (fun j => ht1 r j) i]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hassoc : (fun y => u y r * (E y).1 i j * d1 j f y r) =
          (fun y => u y r * ((E y).1 i j * d1 j f y r)) := by ext y; ring
      rw [hassoc, d1_fun_mul ((reg_coord hu r).atPt.differentiableAt (by simp))
        (((hE1 i j).atPt.differentiableAt (by simp)).fun_mul
          ((reg_coord (reg_d1 hf j) r).atPt.differentiableAt (by simp))),
        d1_eval_coord (hu.atPt.differentiableAt (by simp)) i r]
    · congr 1
      rw [d1_sum (fun r => DifferentiableAt.fun_sum fun j _ =>
        DifferentiableAt.fun_sum fun k _ => DifferentiableAt.fun_sum fun l _ => ht2 r j k l) i]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [d1_sum (fun j => DifferentiableAt.fun_sum fun k _ =>
        DifferentiableAt.fun_sum fun l _ => ht2 r j k l) i]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [d1_sum (fun k => DifferentiableAt.fun_sum fun l _ => ht2 r j k l) i]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [d1_sum (fun l => ht2 r j k l) i]
      refine Finset.sum_congr rfl fun l _ => ?_
      have hsub : (fun y => d1 j u y r * G i j k l r y - u y r * d1 j (G i j k l r) y) =
          (fun y => d1 j u y r * G i j k l r y) - (fun y => u y r * d1 j (G i j k l r) y) := rfl
      rw [hsub, d1_sub
        (((reg_coord (reg_d1 hu j) r).atPt.differentiableAt (by simp)).fun_mul
          ((hGreg i j k l r).atPt.differentiableAt (by simp)))
        (((reg_coord hu r).atPt.differentiableAt (by simp)).fun_mul
          ((reg_d1 (hGreg i j k l r) j).atPt.differentiableAt (by simp))),
        d1_fun_mul ((reg_coord (reg_d1 hu j) r).atPt.differentiableAt (by simp))
          ((hGreg i j k l r).atPt.differentiableAt (by simp)),
        d1_fun_mul ((reg_coord hu r).atPt.differentiableAt (by simp))
          ((reg_d1 (hGreg i j k l r) j).atPt.differentiableAt (by simp)),
        d1_eval_coord ((reg_d1 hu j).atPt.differentiableAt (by simp)) i r,
        d1_eval_coord (hu.atPt.differentiableAt (by simp)) i r]
      change d2 i j u x r * G i j k l r x + d1 j u x r * d1 i (G i j k l r) x -
        (d1 i u x r * d1 j (G i j k l r) x + u x r * d2 i j (G i j k l r) x) = _
      ring
  have hcancel :
      (∑ i : Fin n, ∑ r : Fin q, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        (d1 j u x r * d1 i (G i j k l r) x - d1 i u x r * d1 j (G i j k l r) x)) = 0 := by
    simp_rw [Finset.sum_sub_distrib]
    apply sub_eq_zero.mpr
    have hsw : (∑ i : Fin n, ∑ r : Fin q, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        d1 j u x r * d1 i (G i j k l r) x) =
      ∑ j : Fin n, ∑ r : Fin q, ∑ i : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        d1 j u x r * d1 i (G i j k l r) x := by
      conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hsw]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ =>
      Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
      Finset.sum_congr rfl fun l _ => ?_
    rw [hGdiff_sym j i k l r j]
  change ((∑ i : Fin n, ∑ j : Fin n, linMetric2 f u x i j * (E x).1 i j) +
    (∑ I : Fin 4 → Fin n, linExtrinsic4 f u x I * (E x).2 I)) -
    (∑ r : Fin q, u x r * adjPsi2 f E x r) = _
  rw [hRHS, hpair2, hpair4]
  have h4_rearr :
      (∑ i : Fin n, ∑ r : Fin q, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        (d2 i j u x r * G i j k l r x + d1 j u x r * d1 i (G i j k l r) x -
         d1 i u x r * d1 j (G i j k l r) x - u x r * d2 i j (G i j k l r) x)) =
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, ∑ r : Fin q,
        d2 i j u x r * G i j k l r x) -
      (∑ r : Fin q, ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        u x r * d2 i j (G i j k l r) x) := by
    have hsplit : (∑ i : Fin n, ∑ r : Fin q, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        (d2 i j u x r * G i j k l r x + d1 j u x r * d1 i (G i j k l r) x -
         d1 i u x r * d1 j (G i j k l r) x - u x r * d2 i j (G i j k l r) x)) =
      (∑ i : Fin n, ∑ r : Fin q, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, d2 i j u x r * G i j k l r x) +
      (∑ i : Fin n, ∑ r : Fin q, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        (d1 j u x r * d1 i (G i j k l r) x - d1 i u x r * d1 j (G i j k l r) x)) -
      (∑ i : Fin n, ∑ r : Fin q, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, u x r * d2 i j (G i j k l r) x) := by
      simp_rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => by ring
    rw [hsplit, hcancel, add_zero]
    congr 1
    · refine Finset.sum_congr rfl fun _ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun _ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    · rw [Finset.sum_comm]
  rw [h4_rearr]
  unfold adjPsi2
  have hadj_expand :
      (∑ r : Fin q, u x r * (2 * (-(∑ i : Fin n, ∑ j : Fin n, d1 i (fun y => (E y).1 i j * d1 j f y r) x) +
        ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, d2 i j (G i j k l r) x))) =
      -(2 * ∑ i : Fin n, ∑ r : Fin q, ∑ j : Fin n, u x r * d1 i (fun y => (E y).1 i j * d1 j f y r) x) +
      2 * ∑ r : Fin q, ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, u x r * d2 i j (G i j k l r) x := by
    have h1 : ∀ r : Fin q,
        u x r * (2 * (-(∑ i : Fin n, ∑ j : Fin n, d1 i (fun y => (E y).1 i j * d1 j f y r) x) +
          ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, d2 i j (G i j k l r) x)) =
        -(2 * ∑ i : Fin n, ∑ j : Fin n, u x r * d1 i (fun y => (E y).1 i j * d1 j f y r) x) +
        2 * ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, u x r * d2 i j (G i j k l r) x := by
      intro r
      have ha : u x r * (∑ i : Fin n, ∑ j : Fin n, d1 i (fun y => (E y).1 i j * d1 j f y r) x) =
          ∑ i : Fin n, ∑ j : Fin n, u x r * d1 i (fun y => (E y).1 i j * d1 j f y r) x := by
        simp_rw [Finset.mul_sum]
      have hb : u x r * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, d2 i j (G i j k l r) x) =
          ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, u x r * d2 i j (G i j k l r) x := by
        simp_rw [Finset.mul_sum]
      rw [← ha, ← hb]
      ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]
    congr 1; congr 1; congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ => Finset.mul_sum ..
  rw [hadj_expand]
  simp_rw [Finset.sum_add_distrib]
  ring

end HigherIsometricAudit

/-! ### 5. Audit of Differential Waring (`waring.lean`) -/

section WaringAudit

variable {n q : ℕ}

/-- `PhiP 2` coincides with `metric2`. -/
theorem phiP_two_eq_metric2 (f : R n → R q) (x : R n) (i j : Fin n) :
    PhiP 2 f x ![i, j] = metric2 f x i j := by
  unfold PhiP metric2
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Fin.prod_univ_two]
  rfl

/-- `PhiP p f x` is always a symmetric p-tensor. -/
theorem phiP_isSym (p : ℕ) (f : R n → R q) (x : R n) : IsSymTen (PhiP p f x) := by
  intro σ I
  unfold PhiP
  refine Finset.sum_congr rfl fun _ _ => Fintype.prod_equiv σ _ _ fun _ => rfl

/-- Multilinear pullback of `PhiP p f` on arbitrary tangent vectors `v : Fin p → R n`. -/
theorem phiP_pullback (p : ℕ) (f : R n → R q) (x : R n) (v : Fin p → R n) :
    (∑ I : Fin p → Fin n, (∏ m : Fin p, v m (I m)) * PhiP p f x I) =
    ∑ a : Fin q, ∏ m : Fin p, fderiv ℝ f x (v m) a := by
  have hv (z : R n) (a : Fin q) : fderiv ℝ f x z a = ∑ i : Fin n, z i * d1 i f x a := by
    have hz : z = ∑ i : Fin n, z i • basisVector i := by
      ext j
      simp [basisVector, Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hz]
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, d1]
  unfold PhiP
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp_rw [hv _ a, Fintype.prod_sum]
  refine Finset.sum_congr rfl fun _ _ => (Finset.prod_mul_distrib).symm

/-- Genuine Mathlib scalar derivative of `PhiP p` at `t = 0`. -/
theorem phiP_first_variation (p : ℕ) {f u : R n → R q} {x : R n}
    (hf : DifferentiableAt ℝ f x) (hu : DifferentiableAt ℝ u x) (I : Fin p → Fin n) :
    HasDerivAt (fun t : ℝ => PhiP p (f + t • u) x I) (linPhiP p f u x I) 0 := by
  have heq : (fun t : ℝ => PhiP p (f + t • u) x I) =
      fun t => ∑ a : Fin q, ∏ m : Fin p, (d1 (I m) f x a + t * d1 (I m) u x a) := by
    funext t
    unfold PhiP
    refine Finset.sum_congr rfl fun a _ => Finset.prod_congr rfl fun m _ => ?_
    rw [d1_add hf (hu.const_smul t), d1_const_smul hu t]
    simp [smul_eq_mul]
  rw [heq]
  unfold linPhiP
  refine HasDerivAt.fun_sum fun a _ => ?_
  have hprod : ∀ S : Finset (Fin p),
      HasDerivAt (fun t : ℝ => ∏ m ∈ S, (d1 (I m) f x a + t * d1 (I m) u x a))
        (∑ k ∈ S, d1 (I k) u x a * ∏ m ∈ S.erase k, d1 (I m) f x a) 0 := by
    intro S
    induction S using Finset.cons_induction with
    | empty =>
      simpa using hasDerivAt_const (0 : ℝ) (1 : ℝ)
    | cons j s hj ih =>
      have h1 : HasDerivAt (fun t : ℝ => d1 (I j) f x a + t * d1 (I j) u x a)
          (d1 (I j) u x a) 0 := by
        simpa using (hasDerivAt_const (0 : ℝ) (d1 (I j) f x a)).fun_add
          ((hasDerivAt_id' (0 : ℝ)).mul_const (d1 (I j) u x a))
      have hm := h1.fun_mul ih
      have hfun : (fun t : ℝ => ∏ m ∈ Finset.cons j s hj, (d1 (I m) f x a + t * d1 (I m) u x a)) =
          fun t => (d1 (I j) f x a + t * d1 (I j) u x a) *
            ∏ m ∈ s, (d1 (I m) f x a + t * d1 (I m) u x a) := by
        ext t; exact Finset.prod_cons hj
      rw [hfun]
      convert hm using 1
      rw [Finset.sum_cons]
      simp only [zero_mul, add_zero, Finset.erase_cons]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hne : j ≠ k := fun h => hj (h ▸ hk)
      have hcons : (Finset.cons j s hj).erase k = Finset.cons j (s.erase k) (by simp [hj]) := by
        ext m
        simp only [Finset.mem_erase, Finset.mem_cons]
        constructor
        · rintro ⟨hmk, rfl | hm⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hmk, hm⟩
        · rintro (rfl | ⟨hmk, hm⟩)
          · exact ⟨hne, Or.inl rfl⟩
          · exact ⟨hmk, Or.inr hm⟩
      rw [hcons, Finset.prod_cons]
      ring
  exact hprod Finset.univ

/-- Formal L²-adjoint Green's identity for `linPhiP p` and `adjPhiP p`. -/
theorem adjPhiP_greens_identity (p : ℕ) {f u : R n → R q} {E : R n → TenP n p} {x : R n}
    (hf : Reg f x) (hu : Reg u x) (hE : Reg E x) :
    (∑ I : Fin p → Fin n, linPhiP p f u x I * E x I) -
    (∑ a : Fin q, u x a * adjPhiP p f E x a) =
    ∑ i : Fin n, d1 i (fun y =>
      ∑ a : Fin q, ∑ k : Fin p, ∑ I : Fin p → Fin n,
        if I k = i then
          u y a * (E y I * ∏ m ∈ Finset.univ.erase k, d1 (I m) f y a)
        else 0) x := by
  have hEI (I : Fin p → Fin n) : Reg (fun y => E y I) x :=
    hE.mono fun _ hy => contDiffAt_pi.mp hy I
  have hterm (a : Fin q) (k : Fin p) (I : Fin p → Fin n) :
      DifferentiableAt ℝ (fun y => u y a * (E y I * ∏ m ∈ Finset.univ.erase k, d1 (I m) f y a)) x :=
    ((reg_coord hu a).atPt.differentiableAt (by simp)).fun_mul
      (((hEI I).atPt.differentiableAt (by simp)).fun_mul
        (diff_finset_prod fun m _ =>
          (reg_coord (reg_d1 hf (I m)) a).atPt.differentiableAt (by simp)))
  have hRHS :
      (∑ i : Fin n, d1 i (fun y =>
        ∑ a : Fin q, ∑ k : Fin p, ∑ I : Fin p → Fin n,
          if I k = i then u y a * (E y I * ∏ m ∈ Finset.univ.erase k, d1 (I m) f y a) else 0) x) =
      ∑ a : Fin q, ∑ k : Fin p, ∑ I : Fin p → Fin n,
        d1 (I k) (fun y => u y a * (E y I * ∏ m ∈ Finset.univ.erase k, d1 (I m) f y a)) x := by
    have h1 (i : Fin n) :
        d1 i (fun y => ∑ a : Fin q, ∑ k : Fin p, ∑ I : Fin p → Fin n,
          if I k = i then u y a * (E y I * ∏ m ∈ Finset.univ.erase k, d1 (I m) f y a) else 0) x =
        ∑ a : Fin q, ∑ k : Fin p, ∑ I : Fin p → Fin n,
          if I k = i then
            d1 i (fun y => u y a * (E y I * ∏ m ∈ Finset.univ.erase k, d1 (I m) f y a)) x
          else 0 := by
      rw [d1_sum (fun a => DifferentiableAt.fun_sum fun k _ => DifferentiableAt.fun_sum fun I _ => by
        by_cases h : I k = i <;> simp [h, hterm a k I, differentiableAt_const]) i]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [d1_sum (fun k => DifferentiableAt.fun_sum fun I _ => by
        by_cases h : I k = i <;> simp [h, hterm a k I, differentiableAt_const]) i]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [d1_sum (fun I => by
        by_cases h : I k = i <;> simp [h, hterm a k I, differentiableAt_const]) i]
      refine Finset.sum_congr rfl fun I _ => ?_
      by_cases h : I k = i
      · simp [h]
      · simp only [h, ite_false]; unfold d1; simp
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ => by simp
  rw [hRHS]
  have hleib (a : Fin q) (k : Fin p) (I : Fin p → Fin n) :
      d1 (I k) (fun y => u y a * (E y I * ∏ m ∈ Finset.univ.erase k, d1 (I m) f y a)) x =
      d1 (I k) u x a * (E x I * ∏ m ∈ Finset.univ.erase k, d1 (I m) f x a) +
      u x a * d1 (I k) (fun y => E y I * ∏ m ∈ Finset.univ.erase k, d1 (I m) f y a) x := by
    rw [d1_fun_mul ((reg_coord hu a).atPt.differentiableAt (by simp))
      (((hEI I).atPt.differentiableAt (by simp)).fun_mul
        (diff_finset_prod fun m _ =>
          (reg_coord (reg_d1 hf (I m)) a).atPt.differentiableAt (by simp))),
      d1_eval_coord (hu.atPt.differentiableAt (by simp)) (I k) a]
  simp_rw [hleib, Finset.sum_add_distrib]
  unfold linPhiP adjPhiP
  simp_rw [mul_neg, Finset.sum_neg_distrib, sub_neg_eq_add, Finset.mul_sum, Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- Signed-permutation congruence leaves `PhiP p` locally invariant. -/
theorem phiP_invariant_of_signedPerm (p : ℕ) {X Y : R n → R q} {x₀ : R n}
    (hX : Reg X x₀) (hc : SignedPermCongruent p X Y x₀) :
    PhiP p Y =ᶠ[𝓝 x₀] PhiP p X := by
  obtain ⟨σ, ε, c, hε, he⟩ := hc
  filter_upwards [eventually_eventually_nhds.mpr he, hX] with x hx hXx
  ext I
  unfold PhiP
  have hd (i : Fin n) (a : Fin q) : d1 i Y x a = ε a * d1 i X x (σ a) := by
    have hcomp : (fun y => Y y a) =ᶠ[𝓝 x] (fun y => ε a * X y (σ a) + c a) :=
      hx.mono fun _ hy => hy a
    have hdiffX : DifferentiableAt ℝ (fun y => X y (σ a)) x :=
      (contDiffAt_pi.mp hXx (σ a)).differentiableAt (by simp)
    have hYdiff : DifferentiableAt ℝ Y x :=
      differentiableAt_pi.mpr fun b => by
        have hb : (fun y => Y y b) =ᶠ[𝓝 x] (fun y => ε b * X y (σ b) + c b) :=
          hx.mono fun _ hy => hy b
        exact ((differentiableAt_const (ε b)).fun_mul
          ((contDiffAt_pi.mp hXx (σ b)).differentiableAt (by simp))
          |>.fun_add (differentiableAt_const (c b))).congr_of_eventuallyEq hb
    rw [← d1_eval_coord hYdiff i a, ← d1_eval_coord (hXx.differentiableAt (by simp)) i (σ a),
        d1_congr hcomp i]
    unfold d1
    rw [fderiv_add_const,
        show (fun y => ε a * X y (σ a)) = ε a • (fun y => X y (σ a)) from rfl,
        fderiv_const_smul hdiffX]
    rfl
  simp_rw [hd, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    hε, one_mul]
  exact Fintype.sum_equiv σ _ _ fun _ => rfl

/-- Over `ℝ`, for odd `p`, `ε^p = 1` forces `ε = 1`, so `SignedPermCongruent` is pure permutation + translation. -/
theorem signedPerm_odd_iff {p : ℕ} (hp : Odd p) {X Y : R n → R q} {x₀ : R n} :
    SignedPermCongruent p X Y x₀ ↔
      ∃ (σ : Equiv.Perm (Fin q)) (c : R q),
        ∀ᶠ x in 𝓝 x₀, ∀ a, Y x a = X x (σ a) + c a := by
  constructor
  · rintro ⟨σ, ε, c, hε, he⟩
    have h1 (a : Fin q) : ε a = 1 := hp.pow_inj.mp (by rw [hε a, one_pow])
    exact ⟨σ, c, he.mono fun _ hx a => by simpa [h1 a] using hx a⟩
  · rintro ⟨σ, c, he⟩
    exact ⟨σ, fun _ => 1, c, fun _ => one_pow p, he.mono fun _ hx a => by simpa using hx a⟩

/-- Over `ℝ`, for positive even `p`, `ε^p = 1 ↔ ε = 1 ∨ ε = -1`. -/
theorem pow_eq_one_even_iff {p : ℕ} (hp : Even p) (hpos : 0 < p) (ε : ℝ) :
    ε ^ p = 1 ↔ ε = 1 ∨ ε = -1 := by
  constructor
  · intro h
    obtain ⟨m, rfl⟩ := hp
    have hm : 0 < m := by omega
    have hsq : (ε ^ 2) ^ m = 1 ^ m := by
      rw [← pow_mul, one_pow, two_mul]; exact h
    have he2 : ε ^ 2 = 1 :=
      (pow_left_inj₀ (sq_nonneg ε) zero_le_one hm.ne').mp hsq
    exact sq_eq_one_iff.mp he2
  · rintro (rfl | rfl)
    · exact one_pow p
    · exact hp.neg_one_pow

end WaringAudit

end HigherOrderPDE.StatementAudit
end

#print axioms HigherOrderPDE.StatementAudit.symSlotP_card
#print axioms HigherOrderPDE.StatementAudit.symDim_two
#print axioms HigherOrderPDE.StatementAudit.kThreshold_add_n
#print axioms HigherOrderPDE.StatementAudit.concrete_thresholds
#print axioms HigherOrderPDE.StatementAudit.symOfTuple_perm
#print axioms HigherOrderPDE.StatementAudit.symTen_isSym
#print axioms HigherOrderPDE.StatementAudit.symTen_of_isSym
#print axioms HigherOrderPDE.StatementAudit.reg_iff_open_contDiffOn
#print axioms HigherOrderPDE.StatementAudit.d2_eq_iteratedFDeriv
#print axioms HigherOrderPDE.StatementAudit.d2_comm
#print axioms HigherOrderPDE.StatementAudit.off_iff_tsupport_subset
#print axioms HigherOrderPDE.StatementAudit.hasCompactSupport_of_off
#print axioms HigherOrderPDE.StatementAudit.compactLocalOpen_of_uniform
#print axioms HigherOrderPDE.StatementAudit.detHess_two_dim
#print axioms HigherOrderPDE.StatementAudit.c2_metric_eq_neg_two_detHess
#print axioms HigherOrderPDE.StatementAudit.c2_symGrad_eq_zero
#print axioms HigherOrderPDE.StatementAudit.c2_VK_eq_neg_detHess
#print axioms HigherOrderPDE.StatementAudit.c2_curvatureCompat
#print axioms HigherOrderPDE.StatementAudit.detHess_curvatureCompat
#print axioms HigherOrderPDE.StatementAudit.vk_exact_quadratic
#print axioms HigherOrderPDE.StatementAudit.vk_first_variation
#print axioms HigherOrderPDE.StatementAudit.detHess_first_variation
#print axioms HigherOrderPDE.StatementAudit.c2_linVK_eq_neg_linDetHess
#print axioms HigherOrderPDE.StatementAudit.adjVK_greens_identity
#print axioms HigherOrderPDE.StatementAudit.splitVK_packVK
#print axioms HigherOrderPDE.StatementAudit.packVK_splitVK
#print axioms HigherOrderPDE.StatementAudit.extrinsic4_eq_symTen
#print axioms HigherOrderPDE.StatementAudit.psi2_valid
#print axioms HigherOrderPDE.StatementAudit.psi2_exact_quadratic
#print axioms HigherOrderPDE.StatementAudit.psi2_first_variation
#print axioms HigherOrderPDE.StatementAudit.gram2_reconstruct
#print axioms HigherOrderPDE.StatementAudit.adjPsi2_greens_identity
#print axioms HigherOrderPDE.StatementAudit.phiP_two_eq_metric2
#print axioms HigherOrderPDE.StatementAudit.phiP_isSym
#print axioms HigherOrderPDE.StatementAudit.phiP_pullback
#print axioms HigherOrderPDE.StatementAudit.phiP_first_variation
#print axioms HigherOrderPDE.StatementAudit.adjPhiP_greens_identity
#print axioms HigherOrderPDE.StatementAudit.phiP_invariant_of_signedPerm
#print axioms HigherOrderPDE.StatementAudit.signedPerm_odd_iff
#print axioms HigherOrderPDE.StatementAudit.pow_eq_one_even_iff
