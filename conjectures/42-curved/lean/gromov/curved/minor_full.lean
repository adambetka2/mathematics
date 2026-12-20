module

public import gromov.curved.minor_symmetric

@[expose] public section

/-! A regular incidence with all n gradient constraints, split according to whether the gradient is zero. -/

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
    {p : P} {x : R n} {b c : Vec n} {i : Tag n} {r : Fin q}

abbrev Full (n q : ℕ) := (Frame n q × R n) × Vec n

def impose (d : Bool) (g : R n) (b : Vec n) := if d then g else action g b

def equations (i : Tag n) (d : Bool) (z : Full n q) :=
  (columns _ _ z.1.1 z.2,z.2 i - 1,impose d z.1.2 z.2)

lemma eq_smooth (i : Tag n) (d : Bool) : ContDiff ℝ ∞ (equations (q := q) i d) := by
  have hz : ContDiff ℝ ∞ (fun w : Full n q => w.1.1) := by fun_prop
  have hb : ContDiff ℝ ∞ (fun w : Full n q => w.2) := by fun_prop
  have hg : ContDiff ℝ ∞ (fun w : Full n q => w.1.2) := by fun_prop
  refine (((columns (Tag n) q).contDiff.comp hz).clm_apply hb).prodMk
    ((by fun_prop : ContDiff ℝ ∞ (fun w : Full n q => w.2 i - 1)).prodMk ?_)
  cases d
  · refine contDiff_pi.mpr fun j => ?_
    change ContDiff ℝ ∞ (fun w : Full n q => ∑ k, axis j w.2 k * w.1.2 k)
    apply ContDiff.sum
    intro k _
    exact (contDiff_pi.mp ((axis j).contDiff.comp hb) k).mul
      (contDiff_pi.mp hg k)
  · exact hg

lemma eq_regular {A : Frame n q} {g : R n} (hi : b i = 1) (hz : columns _ _ A b = 0)
    (he : action g b = 0) :
    ∃ d : Bool, ((A,g),b) ∈ Avoid.regular (equations i d) := by
  classical
  let d := decide (g = 0)
  let z : Full n q := ((A,g),b)
  let F := equations (q := q) i d
  have hh := (eq_smooth (q := q) i d).contDiffAt (x := z)
  have hd := (hh.differentiableAt (by simp)).hasFDerivAt
  have h0 : F z = 0 := by
    by_cases h : g = 0 <;> simp [F,z,equations,hz,hi,d,impose,h,he]
  refine ⟨d,h0,_,hh.hasStrictFDerivAt hd (by simp),LinearMap.range_eq_top.mpr ?_⟩
  rintro ⟨w,t,u⟩
  obtain ⟨c,m,hc,hm⟩ : ∃ (c : Vec n) (m : R n), c i = t ∧
      ∀ a : ℝ, impose d (g+a • m) (b+a • c) = (0 : R n) + a • u := by
    by_cases h : g = 0
    · exact ⟨t • b,u,by simp [hi],by simp [impose,d,h]⟩
    obtain ⟨c,hc,he'⟩ := action_normal h hi he u t
    exact ⟨c,0,hc,by simp [impose,d,h,he,he']⟩
  let B : Frame n q := Pi.single i (w - columns _ _ A c)
  let v : Full n q := ((B,m),c)
  have hv := hd.comp_hasDerivAt_of_eq 0 (line z v) (by simp [z])
  have ha := ((columns (Tag n) q).hasFDerivAt (x := A) |>.comp_hasDerivAt_of_eq 0
    (line A B) (by simp)).clm_apply (line b c)
  have h1 : columns _ _ B b + columns _ _ A c = w := by rw [pick,hi,one_smul,sub_add_cancel]
  have hw : HasDerivAt (fun a : ℝ => columns _ _ (A+a • B) (b+a • c)) w 0 := by
    simpa only [Function.comp_def,zero_smul,add_zero,h1] using ha
  have h2 : HasDerivAt (fun a : ℝ => (b+a • c) i - 1) t 0 := by
    simpa [hi,hc] using (line (0:ℝ) t)
  have h3 : HasDerivAt (fun a : ℝ => impose d (g+a • m) (b+a • c)) u 0 := by
    simp only [hm]
    exact line 0 _
  exact ⟨v,hv.unique (hw.prodMk (h2.prodMk h3))⟩

end Gromov.Curved.Minor
end
