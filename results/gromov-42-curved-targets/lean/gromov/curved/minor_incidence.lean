module

public import gromov.curved.minor_stack

@[expose] public section

/-! Two incidence equations, with one coefficient normalized in each. The same count controls a second relation and a derivative of the first. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets

namespace Gromov.Curved.Minor

variable {n q : ℕ}

open Gromov.Jets Gromov.Jets.RealChart Gromov.Universal

open Gromov.Curved.FreeMap

open Module
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {O : Set (R n)} {Z : P × R n → Frame n q} {L : P × R n → Rate n q}
    {p : P} {x : R n} {b c : Vec n} {i : Tag n}

abbrev Source (P : Type) (n : ℕ) := P × R n × Vec n × Vec n
abbrev Output (q : ℕ) := (R q × R q) × ℝ × ℝ

def term (d : Option (Fin n)) (B : Rate n q) (b : Vec n) : R q :=
  match d with
  | none => 0
  | some j => columns _ _ (B (axis j b)) b

def joint (Z : P × R n → Frame n q) (L : P × R n → Rate n q)
    (i : Tag n) (d : Option (Fin n)) (z : Source P n) : Output q :=
  let w := (z.1,z.2.1)
  let a := z.2.2.1
  let c := z.2.2.2
  ((columns _ _ (Z w) a,columns _ _ (Z w) c + term d (L w) a),a i - 1,c i)

def fstCol (Z : P × R n → Frame n q) (b : Vec n) (w : P × R n) : R q :=
  columns _ _ (Z w) b

def sndCol (Z : P × R n → Frame n q) (L : P × R n → Rate n q)
    (d : Option (Fin n)) (b c : Vec n) (w : P × R n) : R q :=
  columns _ _ (Z w) c + term d (L w) b

variable {d : Option (Fin n)}

lemma joint_smooth (hZ : ContDiffAt ℝ ∞ Z (p,x)) (hL : ContDiffAt ℝ ∞ L (p,x))
    (i : Tag n) (d : Option (Fin n)) (b c : Vec n) :
    ContDiffAt ℝ ∞ (joint Z L i d) (p,x,b,c) := by
  let z := (p,x,b,c)
  have he : ContDiffAt ℝ ∞ (fun w : Source P n => (w.1,w.2.1)) z := by fun_prop
  have ha : ContDiffAt ℝ ∞ (fun w : Source P n => w.2.2.1) z := by fun_prop
  have hc : ContDiffAt ℝ ∞ (fun w : Source P n => w.2.2.2) z := by fun_prop
  have h := (columns (Tag n) q).contDiff.contDiffAt.comp
    (f := fun w : Source P n => Z (w.1,w.2.1)) z (hZ.comp z he)
  have ht : ContDiffAt ℝ ∞ (fun w : Source P n => term d (L (w.1,w.2.1)) w.2.2.1) z := by
    cases d with
    | none => exact contDiffAt_const
    | some j =>
      have hd := (hL.comp z he).clm_apply ((axis j).contDiff.contDiffAt.comp z ha)
      exact ((columns (Tag n) q).contDiff.contDiffAt.comp z hd).clm_apply ha
  exact ((h.clm_apply ha).prodMk ((h.clm_apply hc).add ht)).prodMk
    (((contDiffAt_pi.mp ha i).sub contDiffAt_const).prodMk (contDiffAt_pi.mp hc i))

lemma first_deriv (hZ : ContDiffAt ℝ ∞ Z (p,x)) (b : Vec n) (v : P × R n) :
    fderiv ℝ (fstCol Z b) (p,x) v = columns _ _ (fderiv ℝ Z (p,x) v) b := by
  let T := (ContinuousLinearMap.apply ℝ (R q) b).comp (columns (Tag n) q)
  change fderiv ℝ (T ∘ Z) (p,x) v = _
  rw [fderiv_comp _ T.differentiableAt (hZ.differentiableAt (by simp)),T.fderiv]
  rfl

lemma regular (hZ : ContDiffAt ℝ ∞ Z (p,x)) (hL : ContDiffAt ℝ ∞ L (p,x))
    (hi : b i = 1) (hc : c i = 0) (hb : columns _ _ (Z (p,x)) b = 0)
    (he : sndCol Z L d b c (p,x) = 0)
    (h1 : ∀ w : R q, ∃ v : P × R n, fderiv ℝ (fstCol Z b) (p,x) v = w)
    (h2 : ∀ w : R q, ∃ v : P × R n, fderiv ℝ (fstCol Z b) (p,x) v = 0 ∧
      fderiv ℝ (sndCol Z L d b c) (p,x) v = w) :
    (p,x,b,c) ∈ Avoid.regular (joint Z L i d) := by
  let z := (p,x,b,c)
  let A := joint Z L i d
  let B := fun w : P × R n => (w.1,w.2,b,c)
  have hh := joint_smooth hZ hL i d b c
  have hd : HasFDerivAt A (fderiv ℝ A z) z := (hh.differentiableAt (by simp)).hasFDerivAt
  have hf : A z = 0 := Prod.ext (Prod.ext hb he) (Prod.ext (sub_eq_zero.mpr hi) hc)
  refine ⟨hf,_,hh.hasStrictFDerivAt hd (by simp),LinearMap.range_eq_top.mpr ?_⟩
  have hB : DifferentiableAt ℝ B (p,x) := by unfold B; fun_prop
  have hA := hd.comp (p,x) hB.hasFDerivAt
  let T := (fderiv ℝ A z).comp (fderiv ℝ B (p,x))
  have eq (v) : T v =
      ((fderiv ℝ (fstCol Z b) (p,x) v,fderiv ℝ (sndCol Z L d b c) (p,x) v),0) := by
    have H₁ : HasFDerivAt (fstCol Z b) _ (p,x) := hA.fst.fst
    have H₂ : HasFDerivAt (sndCol Z L d b c) _ (p,x) := hA.fst.snd
    have H₃ : HasFDerivAt (fun _ : P × R n => (b i-1,c i)) _ (p,x) := hA.snd
    have e := H₃.unique (hasFDerivAt_const _ _)
    rw [H₁.fderiv,H₂.fderiv]
    exact Prod.ext rfl (DFunLike.congr_fun e v)
  have all (w : R q × R q) : ∃ v, fderiv ℝ A z v = (w,0) := by
    obtain ⟨u,hu⟩ := h1 w.1
    obtain ⟨v,hv,hv'⟩ := h2 (w.2 - fderiv ℝ (sndCol Z L d b c) (p,x) u)
    refine ⟨fderiv ℝ B (p,x) (u+v),?_⟩
    change T (u+v) = _
    rw [map_add,eq,eq,hu,hv,hv']
    ext1 <;> simp
  rintro ⟨w,r,s⟩
  let v : Source P n := (0,0,r • b,s • b)
  have hlast : (fderiv ℝ A z v).2 = (r,s) := by
    have ha := hd.snd.comp_hasDerivAt_of_eq 0 (line z v) (by simp)
    have eq' : Prod.snd ∘ A ∘ (fun t : ℝ => z + t • v) =
        fun t : ℝ => (0 : ℝ × ℝ) + t • (r,s) := by
      funext t
      simp [v,z,A,joint,hi,hc]
    change HasDerivAt (Prod.snd ∘ A ∘ _) _ _ at ha
    rw [eq'] at ha
    exact ha.unique (line 0 _)
  obtain ⟨u,hu⟩ := all (w - (fderiv ℝ A z v).1)
  refine ⟨u+v,?_⟩
  change fderiv ℝ A z _ = _
  rw [map_add,hu]
  exact Prod.ext (sub_add_cancel _ _) (by simp [hlast])

end Gromov.Curved.Minor
end
