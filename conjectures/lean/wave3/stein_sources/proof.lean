module
public import wave3.stein_sources.algebra
@[expose] public section
noncomputable section
namespace Wave3.Stein
open scoped ContDiff Manifold
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace H]
  {I : ModelWithCorners ℂ E H} [TopologicalSpace M] [ChartedSpace H M]
  {p n : ℕ}

lemma expand {V : Type} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    (T : MultilinearMap (RingHom.id ℂ) (fun _ : Fin p => V) ℂ)
    (L : Space n →L[ℂ] V) (u : Space n) :
    T (fun _ => L u) = ∑ σ : Fin p → Fin n,
      T (fun j => L (Pi.basisFun ℂ (Fin n) (σ j))) * ∏ j, u (σ j) := by
  let b := Pi.basisFun ℂ (Fin n)
  have he : L u = ∑ i, u i • L (b i) := by
    simpa [map_sum,b] using (congrArg L (b.sum_repr u)).symm
  rw [he,T.map_sum (α := fun _ => Fin n) (fun _ i => u i • L (b i))]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [T.map_smul_univ (fun j => u (σ j)) (fun j => L (b (σ j)))]
  simp [mul_comm,b]

theorem gromov46 (hM : Retract I M) (hp : 2 ≤ p) {g : Field I M p}
    (hg : Holomorphic I g) : Induced I g := by
  obtain ⟨n,e,r,he,hr,re⟩ := hM
  let P (i : Fin n) : Space n →L[ℂ] ℂ := ContinuousLinearMap.proj i
  let Z (i : Fin n) := P i ∘ e
  have hP (i) : ContMDiff 𝓘(ℂ, Space n) 𝓘(ℂ) ω (P i) := (P i).contDiff.contMDiff
  have hz (i) : ContMDiff I 𝓘(ℂ) ω (Z i) := (hP i).comp he
  have dz (i) (w : TM I M) : d I (Z i) w = mvfderiv I e w.1 w.2 i := by
    change mvfderiv I (P i ∘ e) w.1 w.2 = _
    rw [mvfderiv_comp_apply w.1 ((hP i).mdifferentiable (by simp) _)
      (he.mdifferentiable (by simp) _),mvfderiv_eq_fderiv,(P i).fderiv]
    rfl
  let a (σ : Fin p → Fin n) (x : M) := g (r (e x))
    (fun j => mfderiv 𝓘(ℂ, Space n) I r (e x) (Pi.basisFun ℂ (Fin n) (σ j)))
  have ha (σ) : ContMDiff I 𝓘(ℂ) ω (a σ) := fun x =>
    (hg n r (e x) (hr x) (fun j => Pi.basisFun ℂ (Fin n) (σ j))).comp x (he x)
  let G (w : TM I M) := g w.1 (fun _ => w.2)
  have eq : G = ∑ σ : Fin p → Fin n, fun w : TM I M =>
      a σ w.1 * ∏ j, d I (Z (σ j)) w := by
    funext w
    simp only [Finset.sum_apply,dz,a]
    refine Eq.trans ?_ (expand (n := n) (V := TangentSpace I (r (e w.1)))
      (g (r (e w.1))) (mfderiv 𝓘(ℂ, Space n) I r (e w.1)) (mvfderiv I e w.1 w.2))
    have h := mfderiv_comp_apply w.1 ((hr w.1).mdifferentiableAt (by simp))
      (he.mdifferentiable (by simp) w.1) w.2
    change G w = g ((r ∘ e) w.1) (fun _ => mfderiv 𝓘(ℂ, Space n) I r (e w.1)
      (mfderiv I 𝓘(ℂ, Space n) e w.1 w.2))
    rw [← h,re,mfderiv_id]
    rfl
  have hG : G ∈ powers (forms I M) p := by
    rw [eq]
    exact Submodule.sum_mem _ fun σ _ =>
      module_mul hp (ha σ) (monomial (fun j => Z (σ j)) (fun j => hz _))
  obtain ⟨m,l,hl⟩ := unpack (fun c => IsAlgClosed.exists_pow_nat_eq c (by omega)) hG
  have ex (i : Fin m) : ∃ f : M → ℂ, ContMDiff I 𝓘(ℂ) ω f ∧ d I f = (l i).val :=
    (l i).property
  choose f hf ef using ex
  exact ⟨m,f,hf,fun x v => by simpa only [← ef,d,G] using hl ⟨x,v⟩⟩

theorem affine {g : Field 𝓘(ℂ, Space n) (Space n) p} (hp : 2 ≤ p)
    (hg : Holomorphic 𝓘(ℂ, Space n) g) : Induced 𝓘(ℂ, Space n) g :=
  gromov46 ⟨n,id,id,contMDiff_id,fun _ => contMDiffAt_id,rfl⟩ hp hg
end Wave3.Stein
