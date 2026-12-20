module

public import gromov.curved.curve_algebra

@[expose] public section

/-! Two independent scalar conditions at every bad curve jet, also where the velocity vanishes. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets

namespace Gromov.Curved.Curve

variable {n q : ℕ}

variable {G : R q × R q → R q} {h : R q → Mat q}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma along {r : E → ℝ} {x v : E} (hr : ContDiff ℝ ∞ r) {w : ℝ}
    (he : ∀ t : ℝ, r (x + t • v) = r x + t * w) :
    fderiv ℝ r x v = w := by
  have ha := (hr.differentiable (by simp) x).hasFDerivAt.comp_hasDerivAt_of_eq 0
    (line x v) (by simp)
  simp only [Function.comp_def,he] at ha
  exact ha.unique (by simpa using ((hasDerivAt_id' (0:ℝ)).mul_const w).const_add (r x))

def two (r s : E → ℝ) (x : E) : R 2 := ![r x,s x]

lemma triangular {r s : E → ℝ} {x v w : E} (hr : ContDiff ℝ ∞ r) (hs : ContDiff ℝ ∞ s)
    (er : r x = 0) (es : s x = 0)
    (h₁ : fderiv ℝ r x v ≠ 0) (h₂ : fderiv ℝ r x w = 0)
    (h₃ : fderiv ℝ s x w ≠ 0) :
    x ∈ Avoid.regular (two r s) := by
  let L : Fin 2 → E →L[ℝ] ℝ := ![fderiv ℝ r x, fderiv ℝ s x]
  refine ⟨?_,ContinuousLinearMap.pi L,hasStrictFDerivAt_pi.mpr ?_,?_⟩
  · funext i
    fin_cases i
    · exact er
    · exact es
  · intro i
    fin_cases i
    · exact hr.contDiffAt.hasStrictFDerivAt (hr.differentiable (by simp) x).hasFDerivAt (by simp)
    · exact hs.contDiffAt.hasStrictFDerivAt (hs.differentiable (by simp) x).hasFDerivAt (by simp)
  · apply LinearMap.range_eq_top.mpr
    intro z
    let a := z 0 / fderiv ℝ r x v
    let b := (z 1 - a * fderiv ℝ s x v) / fderiv ℝ s x w
    refine ⟨a • v + b • w,?_⟩
    funext i
    change L i (a • v + b • w) = _
    fin_cases i
    · change fderiv ℝ r x _ = z 0
      rw [map_add,map_smul,map_smul,h₂,smul_zero,add_zero,smul_eq_mul,div_mul_cancel₀ _ h₁]
    · change fderiv ℝ s x _ = z 1
      rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,div_mul_cancel₀ _ h₃,add_sub_cancel]

def obstacle (G : R q × R q → R q) (i : Option (Param q)) (p : Param q) : J q → R 2 :=
  match i with
  | none => two (fun z => z.1.2 p.1) (fun z => z.1.2 p.2)
  | some ij => two (F G ij) (H G ij)

lemma vertical (hg : ContDiff ℝ ∞ G) (z : J q) (hz : d G z = 0)
    {i j : Fin q} (hij : i ≠ j) (hi : z.1.2 i ≠ 0) :
    z ∈ Avoid.regular (two (F G (i,j)) (H G (i,j))) := by
  let v : J q := ((0,0),basisVector j,0)
  let w : J q := ((0,0),0,basisVector j)
  obtain ⟨hf,_,hh⟩ := components hg (i,j)
  obtain ⟨e₁,e₂⟩ := zero hz (i,j)
  have h0 : z.1 + (0,0) = z.1 := add_zero _
  have he : fderiv ℝ (F G (i,j)) z v = z.1.2 i := by
    refine along hf fun t => ?_
    simp [F,cross_eq,wz,v,basisVector,hij,h0]
    ring
  have he' : fderiv ℝ (F G (i,j)) z w = 0 := by
    refine along hf fun t => ?_
    simp [F,wz,w,h0]
  have hw : fderiv ℝ (H G (i,j)) z w = z.1.2 i * z.1.2 i := by
    refine along hh fun t => ?_
    simp [H,B,wz,wc,cross_eq,w,basisVector,hij,h0]
    ring
  exact triangular hf hh e₁ e₂ (he.trans_ne hi) he' (hw.trans_ne (mul_ne_zero hi hi))

theorem regular_cover (hq : 1 < q) (hg : ContDiff ℝ ∞ G) :
    ∃ r : Option (Param q) → J q → R 2, ∀ z, d G z = 0 → ∃ i, z ∈ Avoid.regular (r i) := by
  let i : Fin q := ⟨0,by omega⟩
  let j : Fin q := ⟨1,hq⟩
  have ne : i ≠ j := by simp [i,j]
  refine ⟨fun a => obstacle G a (i,j),fun z hz => ?_⟩
  by_cases hu : z.1.2 = 0
  · let r : J q → ℝ := fun z => z.1.2 i
    let s : J q → ℝ := fun z => z.1.2 j
    let v : J q := ((0,basisVector i),0,0)
    let w : J q := ((0,basisVector j),0,0)
    have hr : ContDiff ℝ ∞ r := by unfold r; fun_prop
    have hs : ContDiff ℝ ∞ s := by unfold s; fun_prop
    have hv : fderiv ℝ r z v = 1 := along hr fun t => by simp [r,v,basisVector]
    have hw : fderiv ℝ r z w = 0 :=
      along hr fun t => by simp [r,w,basisVector,ne]
    have ht : fderiv ℝ s z w = 1 := along hs fun t => by simp [s,w,basisVector]
    exact ⟨none,triangular hr hs (by simp [hu]) (by simp [hu])
      (hv.trans_ne one_ne_zero) hw (ht.trans_ne one_ne_zero)⟩
  obtain ⟨a,ha⟩ := Function.ne_iff.mp hu
  by_cases hai : a = i
  · exact ⟨some (a,j),vertical hg z hz (hai ▸ ne) ha⟩
  · exact ⟨some (a,i),vertical hg z hz hai ha⟩

end Gromov.Curved.Curve
end
