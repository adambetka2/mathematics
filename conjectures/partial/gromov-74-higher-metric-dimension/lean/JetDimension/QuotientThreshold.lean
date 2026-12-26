module

public import JetDimension.InteriorRank
public import JetDimension.NormalInterior

@[expose] public section
noncomputable section
set_option autoImplicit false

open Finset Filter Topology

namespace Wave3.JetDimension.Graded

open Gromov Gromov.Jets Gromov.Jets.RealChart HigherOrderPDE HigherOrderPDE.Waring HigherOrderPDE.HigherIsometric Module LinearMap
open scoped ContDiff
variable {n q m d k : ℕ}


variable {O : Set (Space n)} {p x : O}

lemma interior_eq (hO : IsOpen O) (hn : 0 < n) (hk : 2*(m-1) < k ∨ (q+1)*n*m < k) :
    interior (quotientImage m q k 0 p x) = interior (quotientImage m q k m p x) := by
  refine Set.Subset.antisymm ?_ (interior_mono (quotientImage_mono (Nat.zero_le m) p x))
  apply interior_maximal _ isOpen_interior
  intro y hy
  obtain ⟨X,hX,hs,_,rfl⟩ := interior_subset hy
  exact ⟨X,hX,hs,forced_rank hO hn hk le_rfl hX hy,rfl⟩

lemma normal_diff :
    DifferentiableOn ℝ (fun u : Domain n q k m => normalOutput m k (unpack u))
      {u | independent m (unpack u)} := by
  intro u hu
  apply DifferentiableAt.differentiableWithinAt
  apply differentiableAt_pi.mpr
  rintro ⟨t,b⟩
  have he := (contDiff_pi.mp (smooth_output (components (m := m)) q k m) (t,b)).contDiffAt (x := u)
  have hc := change_smooth (t := t) (independent.mono hu (by omega)) (coord b)
  exact (he.sub hc).differentiableAt (by simp)

theorem normal_lower (hO : IsOpen O) (hn : 0 < n) (hk : (q+1)*n*m < k)
    (hi : (interior (quotientImage m q k 0 p x)).Nonempty) : count n m ≤ q := by
  by_contra! hq
  have hd : finrank ℝ (Domain n q k m) < finrank ℝ (Rows n k m) := by
    simp only [Domain,Rows,Output,Module.finrank_fintype_fun_eq_card,Fintype.card_prod,
      Box,Fintype.card_fun,Fintype.card_fin,cardinal]
    exact (box_gap q m n k hk).trans_le (Nat.mul_le_mul_right _ hq)
  have hm : dimH {u : Domain n q k m | independent m (unpack u)} < finrank ℝ (Rows n k m) := by
    refine lt_of_le_of_lt (dimH_mono (Set.subset_univ _)) ?_
    rw [Real.dimH_univ_eq_finrank]
    exact Nat.cast_lt.mpr hd
  have he := normal_diff.dense_compl_image_of_dimH_lt_finrank hm
  obtain ⟨y,hy,hy'⟩ := he.inter_open_nonempty _ isOpen_interior hi
  rw [interior_eq hO hn (.inr hk)] at hy
  obtain ⟨X,hX,_,hx,rfl⟩ := interior_subset hy
  apply hy'
  refine ⟨trim k m (liftAll p X x),?_,?_⟩
  · exact (cut_independent _ (Nat.lt_add_of_pos_left (show 0 < k by omega))).mpr hx
  · dsimp only
    rw [normal_finite,normal_agrees hO hX hx (by omega)]

theorem quotient_threshold : QuotientThreshold := by
  intro n m q hn _ O hO p x k A B
  have ba : B → A :=
    fun h => h.mono (interior_mono (quotientImage_mono (Nat.zero_le m) p x))
  have hb : count n m ≤ q → B := fun hq => normal_interior hn hq hO p x k
  refine ⟨fun hq => ⟨ba (hb hq),hb hq⟩,fun hk => ?_⟩
  have ha : A → count n m ≤ q := normal_lower hO hn hk
  exact ⟨⟨ha,fun hq => ba (hb hq)⟩,⟨fun h => ha (ba h),hb⟩⟩

end Wave3.JetDimension.Graded
end
