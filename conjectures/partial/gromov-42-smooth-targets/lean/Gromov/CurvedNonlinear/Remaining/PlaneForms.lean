module

public import Gromov.CurvedNonlinear.Remaining.CommonQuadrics
public import Gromov.Curved.Mixed.Action

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Frontier.Gram

open Matrix
open Gromov.Curved.Conormal.Mixed (nxt prv axial)

variable {A B : Type} [CommRing A] [CommRing B]
variable {K L : Type} [Field K] [Field L]

structure Triad (A : Type) where
  a : Idx → A
  b : Mat A
  c : Idx → A

namespace Triad

variable (T : Triad A)

def axes : Mat A := Matrix.of fun i => ![T.a i,axial (fun j k => T.b j k) i,T.c i]

def symm : Mat A := Matrix.of fun i j => T.b i j + T.b j i

def map (f : A →+* B) : Triad B := ⟨f ∘ T.a,T.b.map f,f ∘ T.c⟩

lemma symm_symm : T.symm.IsSymm := Matrix.ext (fun _ _ => add_comm _ _)

lemma axes_map (f : A →+* B) : (T.map f).axes = T.axes.map f := by
  ext i j
  fin_cases j <;> simp [axes,map,axial]

lemma symm_map (f : A →+* B) : (T.map f).symm = T.symm.map f := by
  ext i j
  simp [symm,map]

end Triad

lemma gram_map (Q : Mat A) (f : A →+* B) : gram (Q.map f) = (gram Q).map f := by
  ext i j
  simp [gram,map_ofNat]

def cross (x y : Idx → K) (i : Idx) := x (nxt i)*y (prv i) - x (prv i)*y (nxt i)

lemma plane (z : Idx → K) : ∃ x y, cross x y = z := by
  by_cases h : z 0 = 0
  · refine ⟨![1,0,0], ![0,z 2,-z 1], ?_⟩
    funext i
    fin_cases i <;> simp [cross,nxt,prv,h]
  · refine ⟨![-z 1/z 0,1,0], ![-z 2,0,z 0], ?_⟩
    funext i
    fin_cases i <;> simp [cross,nxt,prv,h]

def coord (u z : Idx → K) := ∑ i, u i * z i

lemma mixed (x y : Idx → K) (M : Mat K) :
    bilinear M x y - bilinear M y x =
      -coord (axial (fun i j => M i j)) (cross x y) := by
  simp [bilinear,coord,axial,cross,nxt,prv,Fin.sum_univ_three]
  ring

lemma square_gram (T : Triad K) (z : Idx → K) :
    quad (gram T.axes) z =
      coord (axial (fun i j => T.b i j)) z ^ 2 - 4 * coord T.a z * coord T.c z := by
  simp [quad,bilinear,gram,Triad.axes,coord,Fin.sum_univ_three]
  ring

lemma column_disc (T : Triad K) (x y : Idx → K) :
    (⟨coord T.a (cross x y), bilinear T.b x y - bilinear T.b y x, coord T.c (cross x y)⟩ :
      Binary K).disc = quad (gram T.axes) (cross x y) := by
  simp only [Binary.disc, square_gram, mixed, neg_sq]

set_option maxHeartbeats 800000 in
lemma symmetric_area (M : Mat K) (h : M.IsSymm) (x y : Idx → K) :
    quad M.adjugate (cross x y) = quad M x * quad M y - bilinear M x y ^ 2 := by
  simp [quad,bilinear,adjugate_fin_three,cross,nxt,prv,Fin.sum_univ_three,
    show M 1 0 = M 0 1 from h.apply 0 1, show M 2 0 = M 0 2 from h.apply 0 2,
    show M 2 1 = M 1 2 from h.apply 1 2]
  ring

lemma symm_value (T : Triad K) (x y : Idx → K) :
    bilinear T.symm x y = bilinear T.b x y + bilinear T.b y x := by
  simp only [bilinear, Triad.symm, Matrix.of_apply, Fin.sum_univ_three]
  ring

lemma row_disc (T : Triad K) (x y : Idx → K) :
    (⟨bilinear T.b x x, bilinear T.b x y + bilinear T.b y x, bilinear T.b y y⟩ : Binary K).disc =
      -quad T.symm.adjugate (cross x y) := by
  rw [symmetric_area _ T.symm_symm]
  simp only [Binary.disc, quad, symm_value]
  ring

end Gromov.CurvedNonlinear.Frontier.Gram
end
