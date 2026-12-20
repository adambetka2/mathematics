module

public import gromov.curved.surface_basis_shift

@[expose] public section

/-! Substitute all normalized coefficients and their total derivatives before applying the finite test theorem. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets

namespace Gromov.Curved.Surface.ChartRing

open Gromov.Jets Gromov.Universal Gromov.Curved.FreeMap

variable {Ω : Region} {ι κ : Type} [Fintype ι] [Fintype κ] {z : Seq}
    {K : Param} {a : ι → Key} {g : Param → (ι → ℝ) → ℝ}

def col (l : Fin 12) : Fin 4 := ⟨l.val / 3,by omega⟩
def pos (l : Fin 12) : Fin 3 := ⟨l.val % 3,by omega⟩
def profile (p : Pair) (l : Fin 12) := normalized p (col l) (pos l)

lemma profile_coord (p : Pair) (i : Fin 4) (j : Fin 3) :
    profile p (coord i j) = normalized p i j := by
  have hc : col (coord i j) = i := by ext; simp [col,coord]; omega
  have hp : pos (coord i j) = j := by ext; simp [pos,coord]
  simp only [profile,hc,hp]

def towerD (α : MI 2) (f : Obs Ω) :=
  ((diff Ω (.rise 0))^[α 0]) (((diff Ω (.rise 1))^[α 1]) f)

lemma towerD_add (f : Obs Ω) (α : MI 2) (i : Fin 2) :
    towerD (α + unitMI i) f = diff Ω (.rise i) (towerD α f) := by
  have hh : Function.Commute (diff Ω (.rise 0)) (diff Ω (.rise 1)) := commute 0 1
  fin_cases i
  · simp [towerD,unitMI,Function.iterate_succ_apply']
  · simp [towerD,unitMI,Function.iterate_succ_apply',(hh.iterate_left (α 0)).eq]

abbrev Addr := Universal.Index 2 12
def letter (p : Pair) (t : Addr) := towerD t.2 (profile p t.1)
def η (p : Pair) : Pol →+* Obs (region p) := (MvPolynomial.aeval (letter p)).toRingHom

lemma letter_zero (p : Pair) (l : Fin 12) : letter p (l,0) = profile p l := rfl

lemma substitute_diff (p : Pair) (i : Fin 2) (f : Pol) :
    η p (total 12 i f) = diff (region p) (.rise i) (η p f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [η,total]
  | add f g hf hg => simp only [map_add,hf,hg]
  | mul_X f t hf =>
    rcases t with ⟨r,α⟩
    simp only [Derivation.leibniz,smul_eq_mul,total_X,map_add,map_mul,hf]
    simp [η,letter,towerD_add]

lemma reads (p : Pair) : Reads (η p) (spatial (region p)) (data p) := by
  constructor
  · exact substitute_diff p
  all_goals intro i; simp [model,row,η,letter_zero,profile_coord,data]

structure Scheme (p : Pair) where
  Y : Program
  b : Pol
  G : Finset (Test (Obs (region p)))
  correct : Inverse Y b
  bad : ∀ (K : Param) (z : Seq) (hz : z ∈ (region p).dom),
    point K hz (η p b) = 0 →
    ∃ t ∈ G, t.holds (vertical (region p) p) (RingHom.ker (point K hz))

def scheme (p : Pair) : Scheme p := Classical.choice (by
  obtain ⟨Y,b,G,h,he⟩ := certificate (reads p) (jets (region p) p) (principal p)
  exact ⟨⟨Y,b,G,h,fun K _ hz => he (point K hz)⟩⟩)

end Gromov.Curved.Surface.ChartRing
end
