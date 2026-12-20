module

public import gromov.lifting.local_result

@[expose] public section

/-! Actual isometric paths tangent to compactly supported infinitesimal bendings, uniformly for compact families. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff
open Filter Topology Set Gromov.Targets Gromov.Nash

namespace Gromov.Lifting

variable {n q k : ℕ} {P : Type} [TopologicalSpace P]
  {K L : Set (R n)} {X V : P → R n → R q}

lemma Family.scale {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {p : P} {x : R n} {f : P → R n → F} (h : Family f p x)
    {r : P → ℝ} (hr : Continuous r) : Family (fun a => r a • f a) p x := by
  refine ⟨h.reg.mono fun z hz => hz.const_smul _,fun j => ?_⟩
  have hc : ContinuousAt (fun z : P × R n => r z.1) (p,x) :=
    (hr.comp continuous_fst).continuousAt
  exact (hc.smul (h.joint j)).congr (h.reg.mono fun z hz =>
    (iteratedFDeriv_const_smul_apply (hz.of_le (by simp))).symm)

namespace Bending

lemma defect {X V : R n → R q} (hx : ContDiff ℝ ∞ X) (hv : ContDiff ℝ ∞ V)
    (he : variation X V = 0) (t : ℝ) :
    phi X - phi (X + t • V) = (-(t^2)) • phi V := by
  rw [Nash.variation_eq] at he
  funext x i j
  have e := congrFun (congrFun (congrFun he x) i) j
  have h := hx.differentiable (by simp) x
  have g := hv.differentiable (by simp) x
  simp only [Pi.add_apply,Pi.zero_apply,pair_eq] at e
  have h₀ : phi X x i j - phi (X + t • V) x i j =
      -(t^2) * phi V x i j - t * (pair X V x i j + pair V X x i j) := by
    have hand (a : R n) (r : Fin q) : (fderiv ℝ X x + t • fderiv ℝ V x) a r =
        fderiv ℝ X x a r + t * fderiv ℝ V x a r := rfl
    simp only [phi,pair_eq,fderiv_add h (g.const_smul t),fderiv_const_smul g,
      hand,← Finset.sum_sub_distrib,← Finset.sum_add_distrib,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  change phi X x i j - phi (X + t • V) x i j = -(t^2) * phi V x i j
  rw [h₀]
  simp only [pair_eq,e,mul_zero,sub_zero]

lemma outside {V : R n → R q} (hK : IsCompact K) (hv : Off K V) {x : R n} (hx : x ∉ K) :
    phi V =ᶠ[𝓝 x] 0 := by
  filter_upwards [hK.isClosed.isOpen_compl.eventually_mem hx] with y hy
  have h : V =ᶠ[𝓝 y] 0 := hv.near hK.isClosed hy
  simp [phi,pair,h.fderiv_eq]

variable [CompactSpace P]

lemma quadratic (k : ℕ) (hK : IsCompact K) (hx : ∀ p x, Family X p x)
    (hv : ∀ p x, Family V p x) (ho : ∀ p, Off K (V p))
    (he : ∀ p, variation (X p) (V p) = 0) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ p (t : Time),
      Small k (phi (X p) - phi (X p + t.val • V p)) ((B * Real.sqrt t.val)^4) := by
  obtain ⟨B,hB,h⟩ := uniform_bounds (X := V) (g := fun a => phi (V a)) hK
    (fun p x _ => hv p x) (fun p x _ => (hv p x).metric) k
  refine ⟨B,hB,fun p t => ?_⟩
  rw [defect (contDiff_iff_contDiffAt.mpr fun x => (hx p x).atPt)
    (contDiff_iff_contDiffAt.mpr fun x => (hv p x).atPt) (he p)]
  intro x i hi
  have hn := t.property.1
  have hm := (hv p x).metric.atPt
  rw [iteratedFDeriv_const_smul_apply (hm.of_le (by simp)),norm_smul,Real.norm_eq_abs,
    abs_neg,abs_of_nonneg (sq_nonneg _),mul_pow,show (4 : ℕ) = 2*2 from rfl,
    pow_mul (Real.sqrt t.val),Real.sq_sqrt hn,mul_comm (B^_)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply le_trans _ (le_self_pow₀ hB (by decide : 2*2 ≠ 0))
  by_cases hu : x ∈ K
  · exact (h p x hu).2 i hi
  · rw [(outside hK (ho p) hu |>.iteratedFDeriv ℝ i).eq_of_nhds]
    simpa using zero_le_one.trans hB

/-- A common short interval and a uniform O(t^(3/2)) remainder in every spatial
derivative. Parameter spaces may include both signs of a given velocity. -/
theorem integrate (S : Machine n q k) (hK : IsCompact K) (hL : IsCompact L)
    (hKL : K ⊆ interior L) (hx : ∀ p x, Family X p x)
    (hv : ∀ p x, Family V p x) (ho : ∀ p, Off K (V p))
    (hi : ∀ p, ∀ x ∈ L, jet k (X p) x ∈ S.domain)
    (he : ∀ p, variation (X p) (V p) = 0) :
    ∃ (Y : Time × P → R n → R q) (ε : Time), 0 < ε ∧
      (∀ a x, Family Y a x) ∧ (∀ p, Y (0,p) = X p) ∧
      (∀ a, Off L (Y a - X a.2)) ∧ (∀ a, phi (Y a) = phi (X a.2)) ∧
      ∀ j, ∃ C : ℝ, 0 ≤ C ∧ ∀ t ≤ ε, ∀ p,
        Bound j (Y (t,p) - (X p + t.val • V p)) (C * (Real.sqrt t.val)^3) := by
  let A := fun a : Time × P => X a.2 + a.1.val • V a.2
  let G := fun a : Time × P => phi (X a.2)
  have hA (a x) : Family A a x :=
    ((hx a.2 x).reparam continuous_snd.continuousAt rfl).add
      (((hv a.2 x).reparam continuous_snd.continuousAt rfl).scale
        (continuous_subtypeVal.comp continuous_fst))
  have hg (a x) : Family G a x :=
    ((hx a.2 x).reparam continuous_snd.continuousAt rfl).metric
  have hz (p : P) : A (0,p) = X p := by simp [A]
  have hw (a : Time × P) {x : R n} (hu : x ∉ K) : A a =ᶠ[𝓝 x] X a.2 := by
    filter_upwards [(ho a.2).near hK.isClosed hu] with y hy
    simp [A,hy]
  obtain ⟨r,u,hu,huo,hue,hs,hh⟩ := local_estimate S hK hL hKL
    (fun a x _ => hA a x) (fun a x _ => hg a x)
    (fun p x hx => by rw [hz]; exact hi p x hx)
    (fun _ _ _ => Eventually.of_forall fun _ => phi_symm _ _)
    (fun a x h => by simp only [G,phi,pair,(hw a h).fderiv_eq]) (fun p => by rw [hz])
  obtain ⟨B,hB,h⟩ := quadratic k hK hx hv ho he
  obtain ⟨ε,hε,hr⟩ := interval r.fixed
  refine ⟨fun a => A (r.re a) + u a,ε,hε,fun a x =>
    ((hA _ x).reparam r.continuous.continuousAt rfl).add (hu a x),?_,?_,hue,?_⟩
  · intro p
    have hu₀ := hs (0,p) (by rw [r.start,hz])
    dsimp only
    rw [r.start,hz,hu₀,add_zero]
  · intro a x h
    have h₀ : x ∉ K := fun h' => h (interior_subset (hKL h'))
    simp only [Pi.sub_apply,Pi.add_apply,huo a x h,(hw (r.re a) h₀).eq_of_nhds,add_zero]
    exact sub_self _
  intro j
  obtain ⟨C,hC,H⟩ := hh j
  refine ⟨C * B^3,mul_nonneg hC (pow_nonneg (zero_le_one.trans hB) _),?_⟩
  intro t ht p
  have ee : r.re (t,p) = (t,p) := Prod.ext (hr t ht) rfl
  have hb := H (t,p) (B * Real.sqrt t.val)
    (mul_nonneg (zero_le_one.trans hB) (Real.sqrt_nonneg _)) (by rw [ee]; exact h p t)
  rw [mul_pow,← mul_assoc] at hb
  dsimp only
  rw [ee,show A (t,p) = X p + t.val • V p by rfl,add_sub_cancel_left]
  exact hb

end Bending

end Gromov.Lifting
end
