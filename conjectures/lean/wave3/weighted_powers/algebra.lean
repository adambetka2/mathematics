module
public import wave3.weighted_powers.statement
public import wave3.differential_powers.proof

@[expose] public section
noncomputable section
namespace Wave3.Weighted
variable {K : Type} [NontriviallyNormedField K] [CharZero K] {n p : ℕ}
  {A : Subalgebra K (Space K n → K)}

structure Closed (A : Subalgebra K (Space K n → K)) : Prop where
  lin : ∀ l : Space K n →L[K] K, ⇑l ∈ A
  smooth : ∀ f ∈ A, Differentiable K f
  direction : ∀ f ∈ A, ∀ v, (fun x => fderiv K f x v) ∈ A

omit [CharZero K] in
theorem pureTerm {a b : Space K n → K} (ha : a ∈ A)
    (hb : b ∈ powers (covectors K n) p) : term a b ∈ tensors A p :=
  Submodule.subset_span ⟨_,ha,_,hb,rfl⟩

theorem product {q : ℕ} {u v : Form K n} (hu : u ∈ tensors A p) (hv : v ∈ tensors A q) :
    u * v ∈ tensors A (p+q) := by
  induction hu using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨a,ha,b,hb,rfl⟩ := h
    induction hv using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨c,hc,d,hd,rfl⟩ := h
      rw [show term a b * term c d = term (a*c) (b*d) by funext; simp [term]; ring]
      exact pureTerm (A.mul_mem ha hc) (combine hb hd)
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ hi hj => rw [mul_add]; exact Submodule.add_mem _ hi hj
    | smul c _ _ hi => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hi
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add _ _ _ _ hi hj => rw [add_mul]; exact Submodule.add_mem _ hi hj
  | smul c _ _ hi => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hi

omit [CharZero K] in
theorem scalar {a : Space K n → K} (ha : a ∈ A) :
    (fun w : Space K n × Space K n => a w.1) ∈ tensors A 0 := by
  have hb := atom (covectors K n).zero_mem 0
  have h := pureTerm ha hb
  unfold term at h
  simpa using h

omit [CharZero K] in
theorem first (hA : Closed A) {f} (hf : f ∈ A) : diff K f ∈ tensors A 1 := by
  let e (i : Fin n) : Space K n := Pi.single i 1
  let t (i : Fin n) := term (fun x => fderiv K f x (e i)) (fun v => v i)
  have he : diff K f = ∑ i, t i := by
    funext w
    have hv : w.2 = ∑ i, w.2 i • e i := by
      conv_lhs => rw [← Finset.univ_sum_single w.2]
      apply Finset.sum_congr rfl
      intro i _
      ext j
      simp [e, Pi.single_apply]
    rw [Finset.sum_apply]
    unfold diff
    conv_lhs => rw [hv, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul]
    exact mul_comm _ _
  rw [he]
  apply Submodule.sum_mem
  intro i _
  exact pureTerm (hA.direction f hf (e i))
    (linear (L := covectors K n) ⟨ContinuousLinearMap.proj i,rfl⟩)

set_option maxHeartbeats 650000 in
theorem necessary (hA : Closed A) {T} (h : WeightedSum A p T) :
    T ∈ tensors A p := by
  obtain ⟨m,ψ,φ,hψ,hφ,h⟩ := h
  let b (i : Fin m) (w : Space K n × Space K n) := ψ i w.1 * diff K (φ i) w
  have hb (i : Fin m) : b i ∈ tensors A 1 :=
    by
      have h := product (scalar (hψ i)) (first hA (hφ i))
      rw [zero_add] at h
      exact h
  have hc (i : Fin m) (r : ℕ) : (b i)^r ∈ tensors A r := by
    induction r with
    | zero => rw [pow_zero]; exact scalar A.one_mem
    | succ r ih => rw [pow_succ]; exact product ih (hb i)
  have he : T = ∑ i, (b i)^p := by
    funext w
    rw [Finset.sum_apply]
    simpa only [Pi.pow_apply,b,mul_pow,diff] using (h w.1 w.2).symm
  rw [he]
  exact Submodule.sum_mem _ (fun i _ => hc i p)

theorem expand (hA : Closed A) (hp : 2 ≤ p) {T} (h : T ∈ tensors A p) :
    T ∈ powers (exactForms A.toSubmodule) p := by
  induction h using Submodule.span_induction with
  | mem _ ht =>
    obtain ⟨a,ha,b,hb,rfl⟩ := ht
    induction hb using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨l,rfl⟩ := h
      obtain ⟨z,hz⟩ := l.property
      have h := cancel (A := A.toSubmodule) hp (hA.smooth _ ha) z.differentiable
        ha (hA.lin z) (A.mul_mem ha (hA.lin z)) (A.mul_mem (hA.lin z) (hA.lin z))
      unfold term
      simp only [Pi.pow_apply, ← hz]
      simpa only [Pi.pow_apply, diff, ContinuousLinearMap.fderiv] using h
    | zero =>
      rw [show term a 0 = 0 by funext; simp [term]]
      exact Submodule.zero_mem _
    | add x y _ _ hi hj =>
      rw [show term a (x+y) = term a x + term a y by funext; simp [term,mul_add]]
      exact Submodule.add_mem _ hi hj
    | smul c x _ hi =>
      rw [show term a (c • x) = c • term a x by funext; simp [term]; ring]
      exact Submodule.smul_mem _ c hi
  | zero => exact Submodule.zero_mem _
  | add _ _ _ _ hi hj => exact Submodule.add_mem _ hi hj
  | smul c _ _ hi => exact Submodule.smul_mem _ c hi

theorem classify (hA : Closed A) (hp : 2 ≤ p) (root : ∀ c : K, ∃ d : K, d^p = c) :
    Classifies A p := by
  intro T
  refine ⟨necessary hA, fun h => ?_⟩
  obtain ⟨m,F,hF,_,h⟩ := realize root (expand hA hp h)
  exact ⟨m,fun _ => 1,F,fun _ => A.one_mem,hF,by simpa using h⟩

end Wave3.Weighted
