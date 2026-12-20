module

public import higher_order_pde.waring.exact_result.lift

@[expose] public section

/-! Any smooth order-zero formula which works for all input fields
pulls the target tensor back to the tautological tensor on its total
space. This conclusion requires neither an affine formula nor a left
inverse. -/

set_option autoImplicit false
noncomputable section

namespace HigherOrderPDE.Waring.Exact.Lower
open Finset Filter Topology
open scoped ContDiff
open Gromov.Targets

variable {n p q : ℕ}

abbrev Bundle (n p : ℕ) := R n × Slots n p

def full (n p : ℕ) : Slots n p →L[ℝ] TenP n p :=
  ContinuousLinearMap.pi (fun I => ContinuousLinearMap.proj (symOfTuple I))

theorem full_sym (a : Slots n p) : IsSymTen (full n p a) := by
  intro σ I
  change a (symOfTuple (I ∘ σ)) = a (symOfTuple I)
  apply congrArg a
  apply Subtype.ext
  change Multiset.ofList (List.ofFn (I ∘ σ)) = Multiset.ofList (List.ofFn I)
  rw [List.ofFn_eq_map,List.ofFn_eq_map]
  change Multiset.map (I ∘ σ) (univ : Finset (Fin p)).val =
    Multiset.map I (univ : Finset (Fin p)).val
  rw [← Multiset.map_map]
  have hh : Multiset.map σ (univ : Finset (Fin p)).val = (univ : Finset (Fin p)).val := by
    change (univ.map σ.toEmbedding).val = (univ : Finset (Fin p)).val
    congr 1
    ext j
    simp
  rw [hh]

def eval (u : TenP n p) (v : R n) : ℝ :=
  ∑ I : Fin p → Fin n, u I * ∏ k, v (I k)

def taut (a : Slots n p) (v : R n) := eval (full n p a) v

def powerSum (p : ℕ) (u : R q) : ℝ := ∑ j, u j ^ p

theorem lin_apply (A : R n →L[ℝ] R q) (x : R n) (j : Fin q) :
    ∑ i, A (basisVector i) j * x i = A x j := by
  have he : ∑ i, x i • basisVector i = x := by
    funext l
    simp [Finset.sum_apply,basisVector,Pi.single_apply]
  calc
    _ = (A (∑ i, x i • basisVector i)) j := by
      rw [map_sum,Finset.sum_apply]
      apply sum_congr rfl
      intro i _
      rw [map_smul,Pi.smul_apply,smul_eq_mul,mul_comm]
    _ = _ := by rw [he]

theorem eval_phi (p : ℕ) (f : R n → R q) (x v : R n) :
    eval (PhiP p f x) v = powerSum p (fderiv ℝ f x v) := by
  unfold eval PhiP powerSum
  simp_rw [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  simp_rw [← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (k : Fin p) (i : Fin n) => d1 i f x j * v i)]
  rw [prod_const,card_univ,Fintype.card_fin]
  unfold d1
  rw [lin_apply]

theorem taut_pure (v w : R n) : taut (veronese p w) v = (covector w v)^p := by
  change ∑ I : Fin p → Fin n, veronese p w (symOfTuple I) * ∏ k, v (I k) = _
  simp_rw [tensor_product,← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (_ : Fin p) (i : Fin n) => w i * v i)]
  rw [prod_const,card_univ,Fintype.card_fin,covector_apply]

theorem taut_separates (a : Slots n p) (h : ∀ v, taut a v = 0) : a = 0 := by
  let l : Slots n p →ₗ[ℝ] ℝ :=
    { toFun := fun b => ∑ I : Fin p → Fin n, a (symOfTuple I) * b (symOfTuple I)
      map_add' := by intro b c; simp [mul_add,sum_add_distrib]
      map_smul' := by intro t b; simp [mul_sum,mul_left_comm] }
  have ht : ⊤ ≤ l.ker := by
    rw [← veronese_span_top (n := n) p]
    apply Submodule.span_le.mpr
    rintro _ ⟨v,rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    change ∑ I : Fin p → Fin n, a (symOfTuple I) * veronese p v (symOfTuple I) = 0
    simp_rw [tensor_product]
    exact h v
  have hh : ∑ I : Fin p → Fin n, a (symOfTuple I) * a (symOfTuple I) = 0 :=
    LinearMap.mem_ker.mp (ht (Submodule.mem_top : a ∈ ⊤))
  have hz := (sum_eq_zero_iff_of_nonneg fun I _ => mul_self_nonneg (a (symOfTuple I))).mp hh
  funext t
  have he := hz (repT t) (mem_univ _)
  rw [symOfTuple_repT] at he
  exact mul_self_eq_zero.mp he

/-- Coordinate-free diagonal equality on the total space, written in slots. -/
def Induces (H : Bundle n p → R q) : Prop :=
  ∀ z v, powerSum p (fderiv ℝ H z v) = taut z.2 v.1

def restrict (H : Input n p → R q) (z : Bundle n p) := H (z.1,full n p z.2)

theorem restrict_reg {H : Input n p → R q} (h : ContDiff ℝ ∞ H) :
    ContDiff ℝ ∞ (restrict H) :=
  h.comp (contDiff_fst.prodMk ((full n p).contDiff.comp contDiff_snd))

theorem graph_direction {H : Input n p → R q} (h : ContDiff ℝ ∞ H) (he : SectionAt p H)
    (x : R n) (a : Slots n p) (v : R n) (b : Slots n p) (hv : v ≠ 0) :
    powerSum p (fderiv ℝ (restrict H) (x,a) (v,b)) = taut a v := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hv
  change v j ≠ 0 at hj
  let A := (ContinuousLinearMap.proj j : R n →L[ℝ] ℝ).smulRight ((v j)⁻¹ • b)
  have ha : A v = b := smul_inv_smul₀ hj b
  let g (y : R n) := a + A (y-x)
  have hg : HasFDerivAt g A x := by
    have hu := (A.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const x)).const_add a
    simpa [g, Function.comp_def] using hu
  let G (y : R n) : Bundle n p := (y,g y)
  have hG := (hasFDerivAt_id x).prodMk hg
  have hc := (full n p).differentiableAt.comp x hg.differentiableAt
  have hf := he (full n p ∘ g) x hc (full_sym (g x))
  have heq : PhiP p (restrict H ∘ G) x = full n p a := by
    have hx : g x = a := by simp [g]
    exact hf.trans (congrArg (full n p) hx)
  have hu := congrArg (fun u => eval u v) heq
  rw [eval_phi] at hu
  have hh : DifferentiableAt ℝ (restrict H) (G x) :=
    (restrict_reg h).differentiable (by simp) _
  have HD := (hh.hasFDerivAt.comp x hG).fderiv
  have hx : G x = (x,a) := by simp [G,g]
  have hv' : (ContinuousLinearMap.id ℝ (R n) |>.prod A) v = (v,b) := by
    change (v,A v) = _
    rw [ha]
  change fderiv ℝ (restrict H ∘ G) x =
    (fderiv ℝ (restrict H) (G x)).comp ((ContinuousLinearMap.id ℝ (R n)).prod A) at HD
  rw [HD,ContinuousLinearMap.comp_apply,hx,hv'] at hu
  exact hu

theorem induces_of_section {H : Input n p → R q} (hn : 0 < n)
    (h : ContDiff ℝ ∞ H) (he : SectionAt p H) : Induces (restrict H) := by
  rintro ⟨x,a⟩ ⟨v,b⟩
  by_cases hv : v ≠ 0
  · exact graph_direction h he x a v b hv
  have hz : v = 0 := not_not.mp hv
  let i : Fin n := ⟨0,hn⟩
  let G (s : ℝ) : R n := s • basisVector i
  have hg : Continuous G := by unfold G; fun_prop
  have hL : Continuous (fun s => powerSum p (fderiv ℝ (restrict H) (x,a) (G s,b))) := by
    unfold powerSum
    fun_prop
  have hR : Continuous (fun s => taut a (G s)) := by
    unfold taut eval
    fun_prop
  have ht : ∀ᶠ s in 𝓝[≠] (0 : ℝ),
      powerSum p (fderiv ℝ (restrict H) (x,a) (G s,b)) = taut a (G s) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    apply graph_direction h he
    intro heq
    have hh := congrFun heq i
    simp [G,basisVector] at hh
    exact hs hh
  have hu := tendsto_nhds_unique_of_eventuallyEq
    (hL.continuousAt.continuousWithinAt (x := 0) (s := {0}ᶜ))
    (hR.continuousAt.continuousWithinAt (x := 0) (s := {0}ᶜ)) ht
  simpa [G,hz] using hu

end HigherOrderPDE.Waring.Exact.Lower
