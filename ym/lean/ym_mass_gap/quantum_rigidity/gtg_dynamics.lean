module

public import gromov.quantum.gtg
public import ym_mass_gap.quantum_rigidity.gtg_stress_packing
public import ym_mass_gap.quantum_rigidity.stress_limit

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace Topology
open Filter Real Gromov.Quantum.GTG
namespace YMMassGap.QuantumRigidity.GTGDynamics

/-- At one cutoff, S bounds the scores of the whole admissible probe span.
The dimension and Gram budget may change at every successful cutoff. -/
def Packed (A S ε : ℝ) : Prop :=
  ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E)
    (r : ℕ) (w : Fin r → E) (x : E) (L : ℝ),
    0 < L ∧ Overlap w L ∧ ε*A ≤ 2 * power (response w x) / L ∧
    ∀ W ∈ Submodule.span ℝ (Set.range w), 2 * ⟪W,x⟫^2 / ‖W‖^2 ≤ S

theorem Packed.lower {A S ε : ℝ} (h : Packed A S ε) : ε*A ≤ S := by
  obtain ⟨E,instE,instH,_,w,x,L,hL,hw,hl,hu⟩ := h
  obtain ⟨W,hm,he⟩ := GTGPacking.translate_test w x hL hw
  exact hl.trans (he.trans (hu W hm))

variable {I : Type*} {l : Filter I} {ε : ℝ}

/-- The order of refinement is encoded by l. All limits at a hit share it. -/
def Hit (l : Filter I) (ε a b : ℝ) : Prop :=
  ∃ (A B S : I → ℝ) (C : ℕ → I → ℝ) (c : ℕ → ℝ),
    Tendsto A l (𝓝 a) ∧ Tendsto B l (𝓝 b) ∧ (∀ k, Tendsto (C k) l (𝓝 (c k))) ∧
    (∀ k, c k ≤ a) ∧ StressLimit.Estimate l A B C S ∧
    ∃ᶠ i in l, Packed (A i) (S i) ε

theorem Hit.drop {a b : ℝ} (h : Hit l ε a b) (ha : 0 ≤ a) (hb : b ≤ a) :
    b ≤ (1-ε)*a := by
  obtain ⟨A,B,S,C,c,hA,hB,hC,hc,box,win⟩ := h
  exact StressLimit.drop hA hB hC hb ha hc box (win.mono fun _ hi => hi.lower)

theorem decay {D : ℕ → ℝ} (he : 0 < ε) (hlt : ε < 1)
    (pos : ∀ n, 0 ≤ D n) (mono : Antitone D)
    (convex : ∀ n, D (n+1)^2 ≤ D n * D (n+2))
    (hits : ∀ m, ∃ n ≥ m, Hit l ε (D n) (D (n+2))) :
    0 < StressLimit.rate ε ∧ ∀ n, D n ≤ exp (-StressLimit.rate ε)^n * D 0 := by
  refine ⟨StressLimit.rate_pos he hlt, recurrent (exp_pos _).le pos convex ?_⟩
  intro m
  obtain ⟨n,hn,h⟩ := hits m
  refine ⟨n,hn,?_⟩
  rw [exp_neg, le_inv_mul_iff₀ (exp_pos _)]
  exact StressLimit.one_step hlt (pos n) (convex n)
    (h.drop (pos n) (mono (by omega)))

/-- Construct `Packed` directly from a finite family of two-slice additive `dGTG`
observables `diff E (f i)` on a reversible Markov slab `(E, R)` using only their
Dirichlet Gram row sums and Dirichlet response power. -/
theorem Packed.of_twoSlice_diff
    {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    {T : H →L[ℝ] H} (symm : ∀ x y, ⟪T x, y⟫ = ⟪x, T y⟫)
    (E : Gromov.Quantum.Transfer.Edge (T.comp T) K) (R : SlabReflect E)
    {g : H} (hcontr : ‖T g‖ ≤ ‖g‖)
    {r : ℕ} (f : Fin r → H) {A S ε L : ℝ} (hL : 0 < L)
    (hS : ‖g‖ ^ 2 - ‖T g‖ ^ 2 ≤ S)
    (hrows : ∀ i : Fin r, ∑ j : Fin r, 2 * |dirichlet T (f i) (f j)| ≤ L)
    (hcap : ε * A ≤ 2 * (∑ i : Fin r, (dirichlet T (f i) g) ^ 2) / L) :
    Packed A S ε := by
  let w : Fin r → K := fun i => diff E (f i)
  refine ⟨K, inferInstance, inferInstance, r, w, E.right g, L, hL, ?_, ?_, ?_⟩
  · apply of_rows
    intro i
    have hrew : ∀ j : Fin r, |⟪w i, w j⟫| = 2 * |dirichlet T (f i) (f j)| := fun j => by
      simp only [w, diff_inner E symm, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    simp_rw [hrew]
    exact hrows i
  · have hpow : power (response w (E.right g)) = ∑ i : Fin r, (dirichlet T (f i) g) ^ 2 := by
      unfold power response
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [diff_pair_right E symm]
    rw [hpow]
    exact hcap
  · intro W hW
    exact (R.span_diff_score_le_drop symm f hcontr hW).2.trans hS

/-- Depth-independent multiscale Dirichlet-orthogonal `dGTG` constructor for `Packed`:
the Gram budget `L` depends only on within-scale Dirichlet row sums while the response
power sums across all `N` nested resolution scales. -/
theorem Packed.of_multiscale_dirichlet
    {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    {T : H →L[ℝ] H} (symm : ∀ x y, ⟪T x, y⟫ = ⟪x, T y⟫)
    (E : Gromov.Quantum.Transfer.Edge (T.comp T) K) (R : SlabReflect E)
    {g : H} (hcontr : ‖T g‖ ≤ ‖g‖)
    {V : ℕ → Submodule ℝ H} (nested : Monotone V)
    {N m : ℕ} {z u : ℕ → Fin m → H}
    (loc : ∀ n i, z n i ∈ V (n + 1))
    (mem : ∀ n i, u n i ∈ V n)
    (orth : ∀ n i, ∀ v ∈ V n, dirichlet T (z n i - u n i) v = 0)
    {A S ε L : ℝ} (hL : 0 < L)
    (hS : ‖g‖ ^ 2 - ‖T g‖ ^ 2 ≤ S)
    (hrows : ∀ n < N, ∀ i : Fin m,
      ∑ k : Fin m, 2 * |dirichlet T (z n i - u n i) (z n k - u n k)| ≤ L)
    (hcap : ε * A ≤
      2 * (∑ n : Fin N, ∑ i : Fin m, (dirichlet T (z n i - u n i) g) ^ 2) / L) :
    Packed A S ε := by
  let e : Fin N × Fin m ≃ Fin (N * m) := finProdFinEquiv
  let d_prod : Fin N × Fin m → H := fun p => z p.1 p.2 - u p.1 p.2
  let f : Fin (N * m) → H := fun q => d_prod (e.symm q)
  let w : Fin (N * m) → K := fun q => diff E (f q)
  have hov_prod : Overlap (fun p : Fin N × Fin m => diff E (d_prod p)) L :=
    dirichlet_layers E symm nested loc mem orth N hrows
  have hov : Overlap w L := by
    intro c
    have hc := hov_prod (fun p => c (e p))
    have hmix : mix w c = mix (fun p => diff E (d_prod p)) (fun p => c (e p)) := by
      unfold mix
      refine Fintype.sum_equiv e.symm _ _ fun q => ?_
      simp [w, f]
    have hpow : power c = power (fun p => c (e p)) := by
      unfold power
      refine Fintype.sum_equiv e.symm _ _ fun q => ?_
      simp
    rw [hmix, hpow]
    exact hc
  refine ⟨K, inferInstance, inferInstance, N * m, w, E.right g, L, hL, hov, ?_, ?_⟩
  · have hpow : power (response w (E.right g)) =
        ∑ n : Fin N, ∑ i : Fin m, (dirichlet T (z n i - u n i) g) ^ 2 := by
      unfold power response
      rw [← Fintype.sum_prod_type (f := fun p : Fin N × Fin m => (dirichlet T (d_prod p) g) ^ 2)]
      refine Fintype.sum_equiv e.symm _ _ fun q => ?_
      simp only [w, f, diff_pair_right E symm]
    rw [hpow]
    exact hcap
  · intro W hW
    exact (R.span_diff_score_le_drop symm f hcontr hW).2.trans hS

end YMMassGap.QuantumRigidity.GTGDynamics
