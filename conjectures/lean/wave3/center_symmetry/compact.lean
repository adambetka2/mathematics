module
public import wave3.center_symmetry.line
@[expose] public section
noncomputable section
namespace Wave3.Center
open YMMassGap MeasureTheory Filter Topology Set
variable {N : ℕ} (S : Spec N)

def size (N : ℕ) (μ : Law) (i : Fin 4) := |mean μ (component 0 N i)|

lemma size_cont (N : ℕ) : Continuous (fun p : Law × Fin 4 => size N p.1 p.2) := by
  apply continuous_prod_of_discrete_right.mpr
  exact fun i => (mean_cont (component_cont 0 N i)).abs

def batch (n : ℕ) := {p : ConfigZ4 × Law × Fin 4 | ∃ R ≥ n, p.2.1 = S.K R p.1}

lemma batch_gibbs {p : ConfigZ4 × Law × Fin 4} (hp : ∀ n, p ∈ closure (batch S n)) :
    SlabGibbs S p.1 p.2.1 := by
  constructor
  · intro f hf he
    have hc : IsClosed {q : ConfigZ4 × Law × Fin 4 | mean q.2.1 f = f q.1} :=
      isClosed_eq ((mean_cont hf).comp (continuous_fst.comp continuous_snd)) (hf.comp continuous_fst)
    refine closure_minimal ?_ hc (hp 0)
    rintro q ⟨R,_,h⟩
    change mean q.2.1 f = _
    rw [h,S.fixed R _ _ hf (he R)]
  · intro r f hf
    have hc : IsClosed {q : ConfigZ4 × Law × Fin 4 |
        mean q.2.1 (fun U => mean (S.K r U) f) = mean q.2.1 f} :=
      isClosed_eq ((mean_cont ((mean_cont hf).comp (S.cont r))).comp
        (continuous_fst.comp continuous_snd))
        ((mean_cont hf).comp (continuous_fst.comp continuous_snd))
    refine closure_minimal ?_ hc (hp r)
    rintro q ⟨R,hr,h⟩
    simp only [mem_ofPred_eq,h,S.tower r R hr _ f hf]

lemma uniform_small (hn : 1 ≤ N) (hs : Unbroken S) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R in atTop, ∀ U i, size N (S.K R U) i < ε := by
  let T (n) := closure (batch S n) ∩ {p | ε ≤ size N p.2.1 p.2.2}
  have cl (n) : IsClosed (T n) :=
    isClosed_closure.inter (isClosed_le continuous_const ((size_cont N).comp continuous_snd))
  have sub (n) : T (n+1) ⊆ T n := by
    refine inter_subset_inter_left _ ?_
    exact closure_mono fun p ⟨R,h,e⟩ => ⟨R,by omega,e⟩
  by_contra! h
  have ne (n) : (T n).Nonempty := by
    obtain ⟨R,⟨U,i,hi⟩,hr⟩ := (h.and_eventually (eventually_ge_atTop n)).exists
    exact ⟨(U,S.K R U,i),subset_closure ⟨R,hr,rfl⟩,hi⟩
  obtain ⟨p,hp⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    T sub ne (cl 0).isCompact cl
  have g := batch_gibbs S fun n => (mem_iInter.mp hp n).1
  have e : ε ≤ size N p.2.1 p.2.2 := (mem_iInter.mp hp 0).2
  rw [size,symmetric_zero hn hs g,abs_zero] at e
  exact hε.not_ge e

theorem uniform (hn : 1 ≤ N) (hs : Unbroken S) :
    ∃ b : ℕ → ℝ, (∀ R, 0 ≤ b R) ∧ Tendsto b atTop (𝓝 0) ∧
      ∀ R U i, |mean (S.K R U) (component 0 N i)| ≤ b R := by
  have h (R : ℕ) : ∃ p : ConfigZ4 × Fin 4, ∀ U i, size N (S.K R U) i ≤ size N (S.K R p.1) p.2 := by
    have hc : Continuous (fun p : ConfigZ4 × Fin 4 => size N (S.K R p.1) p.2) :=
      (size_cont N).comp (((S.cont R).comp continuous_fst).prodMk continuous_snd)
    obtain ⟨p,_,hp⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hc.continuousOn
    exact ⟨p,fun U i => hp (mem_univ (U,i))⟩
  choose p hp using h
  refine ⟨fun R => size N (S.K R (p R).1) (p R).2,fun _ => abs_nonneg _,?_,hp⟩
  apply tendsto_order.mpr
  exact ⟨fun _ h => Eventually.of_forall fun _ => h.trans_le (abs_nonneg _),
    fun _ e => (uniform_small S hn hs e).mono fun _ he => he _ _⟩
end Wave3.Center
