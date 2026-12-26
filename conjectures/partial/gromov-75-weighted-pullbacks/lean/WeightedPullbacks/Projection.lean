module

public import WeightedPullbacks.WeightRank
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly

@[expose] public section
noncomputable section
set_option autoImplicit false

open Finset Filter Topology

namespace Wave3.Pullbacks.Frame

open Gromov Gromov.Jets Gromov.Jets.RealChart HigherOrderPDE HigherOrderPDE.Waring Module LinearMap
open scoped ContDiff
variable {n a d k : ℕ}

abbrev Columns (n d : ℕ) := Fin d → Vec n

def project (U : Columns n d) : Vec d →ₗ[ℝ] Vec n where
  toFun v i := ∑ r, U r i * v r
  map_add' v w := by ext; simp [mul_add, Finset.sum_add_distrib]
  map_smul' s v := by
    funext i
    simp [Finset.mul_sum,mul_left_comm]

lemma rank_open {V W : Type} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {E : Type} [TopologicalSpace E] (x : E) (A : E → V →ₗ[ℝ] W) (h : ∀ v, ContinuousAt (fun t => A t v) x) :
    ∀ᶠ t in 𝓝 x, finrank ℝ (A x).range ≤ finrank ℝ (A t).range := by
  let b := Module.finBasis ℝ (A x).range
  choose v hv using (fun i => (b i).property)
  let y (t : E) (i : Fin (finrank ℝ (A x).range)) := A t (v i)
  have he : LinearIndependent ℝ (y x) := by
    have hh : y x = (A x).range.subtype ∘ b := funext hv
    rw [hh]
    exact b.linearIndependent.map' _ (ker_eq_bot.mpr (Submodule.injective_subtype _))
  have hc : ContinuousAt y x := continuousAt_pi.mpr fun i => h (v i)
  filter_upwards [hc.eventually he.eventually] with t ht
  let z (i : Fin (finrank ℝ (A x).range)) : (A t).range := ⟨y t i,v i,rfl⟩
  have hz : LinearIndependent ℝ z := LinearIndependent.of_comp (A t).range.subtype ht
  simpa only [Fintype.card_fin] using hz.fintype_card_le_finrank

lemma enough (c : Assignment a d) (hc : Used c) (h : symDim n 2 ≤ a+d) : n ≤ d := by
  choose r hr using hc
  have hinj : Function.Injective r := fun i j he => Option.some.inj
    ((hr i).symm.trans ((congrArg c he).trans (hr j)))
  have ha : a ≤ d := by simpa using Fintype.card_le_of_injective r hinj
  simp only [symDim, Nat.choose_two_right] at h
  have hl : 4*n ≤ (n+2-1)*(n+2-1-1) + 2 := by
    rw [show n+2-1=n+1 by omega, Nat.add_sub_cancel]
    rcases n with _|_|_|n <;> nlinarith
  omega

lemma planes_pair (c : Assignment a d) (l : Fin n) (U V : Columns n d) :
    ∀ᶠ t in 𝓝 (0 : ℝ), finrank ℝ (planes c l U).range ≤
      finrank ℝ (planes c l (U+t • V)).range := by
  have hh := rank_open (0 : ℝ) (fun t => planes c l (U+t • V)) (by
    rintro ⟨p,w⟩
    apply continuousAt_pi.mpr
    intro s
    simp only [planes_apply, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, square]
    fun_prop)
  have h0 : U+(0 : ℝ) • V = U := by ext; simp
  filter_upwards [hh] with t ht
  exact le_trans (le_of_eq (congrArg (fun Z : Columns n d => finrank ℝ (planes c l Z).range) h0.symm)) ht

lemma perturb (c : Assignment a d) (l : Fin n) (U : Columns n d) (h : n ≤ d) :
    ∃ V : Columns n d, Function.Surjective (project V) ∧
      finrank ℝ (planes c l U).range ≤ finrank ℝ (planes c l V).range := by
  let j : Fin n ↪ Fin d := Fin.castLEEmb h
  let V : Columns n d := fun r i => if j i = r then 1 else 0
  have hs : Function.Surjective (project V) := by
    intro v
    refine ⟨Function.extend j v 0,?_⟩
    funext i
    change ∑ r, (if j i = r then (1 : ℝ) else 0) * _ = _
    simp [ite_mul, j.injective.extend_apply]
  obtain ⟨R,hR⟩ := (project V).exists_rightInverse_of_surjective (range_eq_top.mpr hs)
  let B : Module.End ℝ (Vec n) := -((project U).comp R)
  have hclosed := ((Module.End.finite_spectrum B).sdiff (t := ({0} : Set ℝ))).isClosed
  have he : ∀ᶠ t in 𝓝[≠] (0 : ℝ), t ∉ spectrum ℝ B := by
    have hn : (0 : ℝ) ∈ (spectrum ℝ B \ {0})ᶜ := by simp
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hclosed.isOpen_compl.mem_nhds hn),
      self_mem_nhdsWithin] with t ht hn0
    exact fun ht' => ht ⟨ht',hn0⟩
  obtain ⟨t, ht, ht'⟩ := (he.and ((planes_pair c l U V).filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨U+t • V, ?_, ht'⟩
  have hi := ((Module.End.isUnit_iff _).mp (spectrum.notMem_iff.mp ht)).2
  have heq : algebraMap ℝ (Module.End ℝ (Vec n)) t - B = (project (U+t • V)).comp R := by
    rw [Algebra.algebraMap_eq_smul_one, show B = -((project U).comp R) from rfl, sub_neg_eq_add]
    change t • (LinearMap.id : Vec n →ₗ[ℝ] Vec n) + _ = _
    rw [← hR]
    ext v i
    simp only [LinearMap.add_apply,LinearMap.smul_apply,LinearMap.comp_apply,Pi.add_apply,
      Pi.smul_apply, project, LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul, add_mul, Finset.sum_add_distrib,
      Finset.mul_sum, mul_assoc]
    rw [add_comm]
  rw [heq] at hi
  exact Function.Surjective.of_comp hi

end Wave3.Pullbacks.Frame
end
