module

public import gromov.curved.transverse
public import gromov.curved.connection
public import gromov.curved.curves

@[expose] public section

/-! Generic simultaneous inversion with polynomial Christoffel symbols in all dimensions. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Poly
open Gromov.Universal Gromov.Jets Gromov.Curved.Adjoint MvPolynomial

variable {n q k : ℕ}

open scoped ContDiff
open Gromov.Targets Gromov.Compare Set

def symmetrize (J : Perturbation n q) : Perturbation n q :=
  fun r i j => half n q * (J r i j + J r j i)

lemma sym_lower {J : Perturbation n q} (h : ∀ r i j, J r i j ∈ layer n q 1) : Lower (symmetrize J) :=
  ⟨fun _ _ _ => mul_mem (half_mem _ _) (add_mem (h _ _ _) (h _ _ _)),
   fun _ _ _ => by rw [symmetrize,symmetrize,add_comm]⟩

lemma sym_ideal (J : Perturbation n q) : I (symmetrize J) = I J := by
  suffices rows (symmetrize J) = rows J by rw [I,I,this]
  funext r
  have he : (∑ i, ∑ j, J r j i • weighted q (Sym2.mk i j)) =
      ∑ i, ∑ j, J r i j • weighted q (Sym2.mk i j) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [Sym2.eq_swap]
  simp only [rows,Stack.zeroth,symmetrize,mul_smul,add_smul,Finset.sum_add_distrib,← Finset.smul_sum,
    he,smul_add]
  rw [← add_smul,half,← map_add,show (1/2 : ℝ) + 1/2 = 1 by norm_num,map_one,one_smul]

def region (b : RingX n q) (k : ℕ) := {z : Tower n k (R q) | denom b k z ≠ 0}

lemma whole {X : R n → R q} : OnPatch univ X ↔ SmoothMap n X := by
  rw [Curve.smooth_self,contDiff_iff_contDiffAt]
  exact ⟨fun h x => h ⟨x,mem_univ _⟩,fun h x => h x.val⟩

theorem generic_rule (hn : 0 < n) (hq : slots n < q) {J : Perturbation n q}
    (h : ∀ r i j, J r i j ∈ layer n q 1) :
    ∃ (A : Plan.System n q) (b : RingX n q), Inverse J A b ∧
      Generic n q (Whitney.family (region b (Expr.budget A b))) := by
  obtain ⟨b,hb,S,G,hs,_,hc⟩ := certificate hn hq (sym_lower h)
  rw [sym_ideal] at hb
  obtain ⟨A,hA⟩ := of_multiplier hb
  let k := Expr.budget A b
  have hk : Expr.weight b ≤ k := le_max_left _ _
  obtain ⟨Y,hy,hd⟩ := dense_patch hs hc hk isOpen_univ (center n)
  refine ⟨A,b,hA,Whitney.generic (Y := Y) ?_ (fun i => whole.mp (hy i)) ?_⟩
  · exact isOpen_ne_fun (denom_smooth b k).continuous continuous_const
  · exact fun X hx => hd X (whole.mpr hx)

/-- The simultaneous conclusion of item 42 for coordinate spaces, with
polynomial connection coefficients in the ambient chart. The degree is
unrestricted. The metric itself need not have polynomial entries. -/
theorem generic_inverse (hn : 0 < n) (hq : slots n < q) {a : Tensors q (R q)}
    (D : Connection (a (std q))) :
    ∃ U : Set (R n → R q), Generic n q U ∧ Inverts n a U := by
  obtain ⟨A,b,hA,hg⟩ := generic_rule hn hq (first_order D.Γ)
  let k := Expr.budget A b
  refine ⟨_,hg,k,k,fun _ _ => Targets.domain b k,fun _ _ => rule D A b k,
    fun _ _ => ⟨domain_open _ _,rule_smooth D A b k⟩,?_,?_⟩
  · intro X hx c t x _
    rw [only c,only t]
    exact hx.2 x (mem_univ _)
  intro X hx g hG
  have hs : ContDiff ℝ ∞ (g (std n)) := contDiffOn_univ.mp (hG.1 (std n))
  have hg' : OnPatch univ (g (std n)) := fun _ => hs.contDiffAt
  have hf : Fits univ X b k := hx.2
  obtain ⟨hv,he⟩ := on_patch D hA isOpen_univ (whole.mpr hx.1) hf hg' (hG.2.1 (std n))
  let V := applyRule (rule D A b k) X (g (std n))
  refine ⟨fun _ => V,along_std X (whole.mp hv),?_⟩
  intro c t x _
  rw [only c,only t]
  exact ⟨he x (mem_univ _),rfl⟩

end Gromov.Curved.Poly
end
