module

public import gromov.curved.patch

@[expose] public section

/-! Nonvacuity on genuine smooth-map jets, with a direction avoiding any fixed denominator except at finitely many parameter values. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Poly
open Gromov.Universal Gromov.Jets Gromov.Curved.Adjoint MvPolynomial

variable {n q k : ℕ}

open scoped ContDiff
open Gromov.Targets Gromov.Jets.RealChart Filter

/-- Triangular interpolation also includes the zero jet. -/
theorem prescribe_family {O : Set (R n)} (hO : IsOpen O) (p : O)
    (S : Finset (Index n q)) :
    ∃ Y : ↥S → Fields p q, ∀ (x : O) (z : Index n q → ℝ), ∃ v : Params ↥S,
      ∀ t ∈ S, sample hO p x t (vary Y v) = z t := by
  classical
  choose Y hY using fun t : ↥S => monomial hO p t.val
  refine ⟨Y,fun x z => ?_⟩
  let D : Params ↥S →ₗ[ℝ] Params ↥S :=
    LinearMap.pi fun w => (sample hO p x w.val).comp (vary Y)
  have he (v : Params ↥S) (w : ↥S) :
      D v w = ∑ r : ↥S, v r * sample hO p x w.val (Y r) := by
    change sample hO p x w.val (vary Y v) = _
    simp [vary,Fintype.linearCombination_apply,map_sum]
  have hi : Function.Injective D := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    by_contra hn
    let B := Finset.univ.filter (fun r => v r ≠ 0)
    obtain ⟨w,hw,hmax⟩ := B.exists_max_image (fun w => deg w.val.2) (by
      obtain ⟨r,hr⟩ := Function.ne_iff.mp hn
      exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hr⟩⟩)
    have h := congrFun hv w
    rw [he,Finset.sum_eq_single_of_mem w (Finset.mem_univ _)] at h
    · rw [hY w _ _ le_rfl, ite_eq_left rfl, mul_one] at h
      exact (Finset.mem_filter.mp hw).2 h
    · intro r _ hr
      by_cases hz : v r = 0
      · rw [hz,zero_mul]
      rw [hY r _ _ (hmax r (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩)),
        ite_eq_right (fun e => hr (Subtype.ext e.symm)),mul_zero]
  obtain ⟨v,hv⟩ := LinearMap.injective_iff_surjective.mp hi (fun w => z w.val)
  exact ⟨v,fun w hw => congrFun hv ⟨w,hw⟩⟩

theorem prescribe_at {O : Set (R n)} (hO : IsOpen O) (p : O)
    (S : Finset (Index n q)) (z : Index n q → ℝ) :
    ∃ Z : Fields p q, ∀ t ∈ S, sample hO p p t Z = z t := by
  obtain ⟨Y,hY⟩ := prescribe_family hO p S
  obtain ⟨v,hv⟩ := hY p z
  exact ⟨vary Y v,hv⟩

theorem attained {b : RingX n q} (hb : b ≠ 0) (hk : Expr.weight b ≤ k) (x : R n) :
    ∃ Y : R n → R q, ContDiff ℝ ∞ Y ∧ denom b k (jet k Y x) ≠ 0 := by
  obtain ⟨z,hz⟩ := not_forall.mp (mt MvPolynomial.funext hb)
  rw [map_zero,← aeval_eq_eval] at hz
  let p : (Set.univ : Set (R n)) := ⟨x,Set.mem_univ _⟩
  obtain ⟨Z,hZ⟩ := prescribe_at isOpen_univ p b.vars z
  let Y : R n → R q := fun y r => (Z r).val (retract p y)
  have hY : OnPatch Set.univ Y := fun y => contDiffAt_pi.mpr fun r => (Z r).property y
  refine ⟨Y,contDiffOn_univ.mp ((onPatch_iff isOpen_univ Y).mp hY),?_⟩
  have he : fields isOpen_univ p hY = Z := by
    funext r
    refine Subtype.ext (funext fun y => ?_)
    change (Z r).val (retract p y.val) = _
    simp [retract]
  have hf : denom b k (jet k Y x) = raw Z p b := by
    have := Expr.read_weight (gather_reads isOpen_univ p p hY k) hk
    rw [he] at this
    exact this
  have hg : raw Z p b = aeval z b := by
    apply MvPolynomial.eval₂Hom_congr' rfl _ rfl
    intro t ht _
    rw [← hZ t ht,sample_apply]
  exact hf.trans_ne (hg.trans_ne hz)

lemma on_line (b : RingX n q) (u v : Tower n k (R q)) :
    ∃ p : Polynomial ℝ, ∀ t : ℝ, denom b k (u + t • v) = p.eval t := by
  unfold denom
  induction b using MvPolynomial.induction_on with
  | C a => exact ⟨Polynomial.C a,fun t => by simp⟩
  | add a b ha hb =>
    obtain ⟨f,hf⟩ := ha
    obtain ⟨g,hg⟩ := hb
    exact ⟨f+g,fun t => by rw [map_add,hf,hg,Polynomial.eval_add]⟩
  | mul_X a i ha =>
    obtain ⟨f,hf⟩ := ha
    refine ⟨f*(Polynomial.C (gather k u i)+Polynomial.X*Polynomial.C (gather k v i)),fun t => ?_⟩
    rw [map_mul,hf,aeval_X]
    simp [gather]
    exact Or.inl (mul_comm _ _)

/-- At one specified point, the good parameters on a suitable line are cofinite. -/
theorem move_at {b : RingX n q} (hb : b ≠ 0) (hk : Expr.weight b ≤ k)
    {X : R n → R q} {x : R n} (hx : ContDiffAt ℝ ∞ X x) :
    ∃ V : R n → R q, ContDiffAt ℝ ∞ V x ∧
      ∀ᶠ t : ℝ in cofinite, denom b k (jet k (X + t • V) x) ≠ 0 := by
  obtain ⟨Y,hY,hy⟩ := attained hb hk x
  let V := Y - X
  have hv : ContDiffAt ℝ ∞ V x := hY.contDiffAt.sub hx
  obtain ⟨p,hp⟩ := on_line b (jet k X x) (jet k V x)
  have he (t : ℝ) : jet k (X + t • V) x = jet k X x + t • jet k V x := by
    have h : jet k (t • V) x = t • jet k V x :=
      funext fun _ => iteratedFDeriv_const_smul_apply (hv.of_le (by simp))
    rw [← h]
    exact funext fun _ => iteratedFDeriv_add_apply (hx.of_le (by simp))
      ((hv.const_smul t).of_le (by simp))
  have hn : p ≠ 0 := by
    intro hz
    have ht := hp 1
    rw [← he,one_smul,show X + V = Y from add_sub_cancel _ _,hz,Polynomial.eval_zero] at ht
    exact hy ht
  refine ⟨V,hv,?_⟩
  simp_rw [he,hp]
  exact (Polynomial.finite_setOfPred_isRoot hn).subset fun t ht => not_ne_iff.mp ht

end Gromov.Curved.Poly
end
