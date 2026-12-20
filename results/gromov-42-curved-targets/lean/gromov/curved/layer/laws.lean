module

public import gromov.curved.layer.frame

@[expose] public section

/-! Transport the three centered moments. The row relation cancels the undetermined lower layers in the trace. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Layer

open Mixed (H Block nxt prv axial)
variable {R M K : Type} [CommRing R] [AddCommGroup M] [Module R M] [Field K]

namespace Frame
variable {F : Frame R M K} {l : H} (D : F.Motion l)

lemma across_eq (B : Block R) (v : H → M) (l j : H) :
    across B l j v = turn B l j v + axial B l • v j - pin l j (dot (axial B) v) := by
  fin_cases l <;> fin_cases j <;> simp [across,turn,axial,nxt,prv,pin,dot] <;> module

namespace Motion

def lo := F.g (prv l) • D.h - F.g (nxt l) • D.k
def hi := F.f (nxt l) • D.k - F.f (prv l) • D.h

lemma low (j : H) : F.f j • D.lo = -(F.g j • D.hi) := by
  rw [lo,hi,smul_sub,smul_sub,F.exchange,F.exchange]
  abel

lemma g_x (j : H) : D.L.rate (F.g j) • F.x =
    turn F.b l j F.G + pin l j (dot F.c F.V) - F.c l • F.V j := by
  simp only [D.dg,turn,dot,pin,G,smul_eq_mul,ite_smul,zero_smul,sub_smul,add_smul,mul_smul,F.middle]

lemma g_y (j : H) : D.L.rate (F.g j) • F.y =
    -(turn F.b l j F.V + pin l j (dot F.c F.U) - F.c l • F.U j) := by
  simp only [D.dg,turn,dot,pin,V,U,smul_eq_mul,ite_smul,zero_smul,sub_smul,add_smul,mul_smul,smul_neg]
  split <;> abel

lemma f_x (j : H) : D.L.rate (F.f j) • F.x =
    F.A l j - pin l j (dot F.a F.G) + across F.b l j F.V - D.r • F.G j := by
  simp only [D.df,across,dot,pin,A,G,smul_eq_mul,ite_smul,zero_smul,sub_smul,add_smul,mul_smul,F.middle]

lemma f_y (j : H) : D.L.rate (F.f j) • F.y =
    -(F.a l • F.V j - pin l j (dot F.a F.V) + across F.b l j F.U - D.r • F.V j) := by
  simp only [D.df,across,dot,pin,V,U,smul_eq_mul,ite_smul,zero_smul,sub_smul,add_smul,mul_smul,smul_neg]
  split <;> abel

lemma G_law (j : H) : D.L.map (F.G j) =
    turn F.b l j F.G + pin l j (dot F.c F.V) - (2 : ℕ) • F.c l • F.V j - F.g j • D.lo := by
  rw [G,D.L.prod,D.g_x,D.dx,smul_sub,smul_comm (F.g j) (F.c l)]
  simp only [V,lo,smul_neg]
  abel

lemma V_law (j : H) : D.L.map (F.V j) =
    F.A l j + F.d l • F.V j + turn F.b l j F.V + pin l j (dot F.c F.U) -
    F.c l • F.U j - D.r • F.G j + F.g j • D.hi := by
  rw [V,map_neg,D.L.prod,D.g_y,D.dy]
  simp only [smul_sub,smul_add,smul_neg,smul_comm (F.g j) (F.a l),smul_comm (F.g j) (F.d l),
    smul_comm (F.g j) D.r,hi,A,G]
  abel

lemma U_law (j : H) : D.L.map (F.U j) =
    (2 : ℕ) • F.a l • F.V j - pin l j (dot F.a F.V) + (2 : ℕ) • F.d l • F.U j -
    pin l j (dot F.d F.U) + turn F.b l j F.U - (2 : ℕ) • D.r • F.V j + F.f j • D.hi := by
  rw [U,map_neg,D.L.prod,D.f_y,D.dy,across_eq]
  simp only [smul_sub,smul_add,smul_neg,smul_comm (F.f j) (F.a l),smul_comm (F.f j) (axial F.b l),
    smul_comm (F.f j) D.r,F.middle,hi,U,d]
  abel

include D in
lemma trace : dot F.a F.G + dot F.d F.V + dot F.c F.U = 0 := by
  have he := D.V_law l
  conv_lhs at he => rw [← F.middle,D.L.prod,D.f_x,D.dx]
  rw [across_eq,smul_sub,smul_comm (F.f l) (F.c l),← show D.lo = F.g (prv l) • D.h - F.g (nxt l) • D.k from rfl,D.low] at he
  simp only [pin,ite_true,d] at he
  have hh : F.f l • F.y = -F.U l := by simp [U]
  rw [hh,smul_neg] at he
  unfold d
  apply neg_eq_zero.mp
  convert sub_eq_zero.mpr he using 1
  abel

end Motion

end Frame

end Gromov.Curved.Conormal.Layer
end
