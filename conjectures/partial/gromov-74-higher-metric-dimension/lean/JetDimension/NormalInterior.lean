module

public import JetDimension.TriangularChange

@[expose] public section
noncomputable section
set_option autoImplicit false

open Finset Filter Topology

namespace Wave3.JetDimension.Graded

open Gromov Gromov.Jets Gromov.Jets.RealChart HigherOrderPDE HigherOrderPDE.Waring HigherOrderPDE.HigherIsometric Module LinearMap
open scoped ContDiff
variable {n q m d k : ℕ}


variable {K : ℕ} {O : Set (Space n)}

lemma trim_unpack (y : Domain n q k m) : trim k m (unpack y) = y := by
  funext ⟨r,b⟩
  have he (i : Fin n) : coord b i < k+m := (b i).isLt
  simp only [trim,unpack,dite_eq_left he]
  rfl

lemma stage_image (hn : 0 < n) (hq : count n m ≤ q) (hk : 0 < k) :
    (interior (stage 0 '' {v : Domain n q k m | independent m (unpack v)})).Nonempty := by
  obtain ⟨y,hy,ho⟩ := free_seed hn hq hk
  have hr : ∀ S ∈ 𝓝 y, stage 0 '' S ∈ 𝓝 (stage 0 y) := by
    refine Nat.decreasingInduction' (motive := fun j => ∀ S ∈ 𝓝 y, stage j '' S ∈ 𝓝 (stage j y))
      ?_ (Nat.zero_le m) ?_
    · intro j _ _ ih
      rw [stage_step]
      exact open_shift ih _ (cont_block j hy) (block_rigid j y)
    · rwa [stage_base]
  exact ⟨stage 0 y,mem_interior_iff_mem_nhds.mpr (hr _ hy.domain)⟩

def includeRow (m : ℕ) (hk : k ≤ K) : Labels n m × Box n k → Labels n m × Box n K :=
  fun i => (i.1,fun r => Fin.castLE hk (i.2 r))

lemma include_injective (hk : k ≤ K) : Function.Injective (includeRow (n := n) m hk) := by
  intro i j h
  exact Prod.ext (by have he := congrArg Prod.fst h; exact he) (funext fun r => Fin.castLE_injective hk
    (congrFun (congrArg Prod.snd h) r))

lemma box_bound (b : Box n k) : deg (coord b) ≤ n*k := by
  have hh : deg (coord b) ≤ ∑ _ : Fin n, k :=
    Finset.sum_le_sum fun i _ => (b i).isLt.le
  simpa using hh

lemma realize_stage (hO : IsOpen O) (p x : O) (hk : k ≤ K) (hK : 2*m+n*k < K)
    (u : Domain n q K m) (hu : independent m (unpack u)) :
    LinearMap.funLeft ℝ ℝ (includeRow m hk) (stage 0 u) ∈ quotientImage m q k m p x := by
  choose X hX he using fun r => Pullbacks.exists_smooth_taylor_jet hO p x (K+m)
    (fun b => u (r,b))
  have ht : trim K m (liftAll p X x) = u := funext fun ⟨r,b⟩ => he r b
  have hi : independent m (liftAll p X x) := by
    rw [← cut_independent (k := K) (m := m) _ (by omega),ht]
    exact hu
  refine ⟨X,hX,fun t => normal_smooth hO hX (hi.mono (by omega)),hi,?_⟩
  rw [normal_agrees hO hX hi (by omega)]
  have heq := (normal_finite m K (liftAll p X x)).symm
  rw [ht] at heq
  funext ⟨t,b⟩
  let i := includeRow m hk (n := n) (t,b)
  have hc : coord i.2 = coord b := rfl
  have hd : 2*(i.1.1.val+1)+deg (coord i.2) < K := by
    rw [hc]
    have := box_bound b
    omega
  change normalOutput m K (liftAll p X x) i = stage 0 u i
  rw [heq,stage,ite_eq_left (show 0 ≤ i.1.1.val ∧ _ from ⟨by omega,hd⟩)]
  rfl

theorem normal_interior (hn : 0 < n) (hq : count n m ≤ q) (hO : IsOpen O) (p x : O) (k : ℕ) :
    (interior (quotientImage m q k m p x)).Nonempty := by
  let K := k + 2*m + n*k + 1
  have hk : k ≤ K := by unfold K; omega
  have hK : 2*m+n*k < K := by unfold K; omega
  obtain ⟨y,hy⟩ := stage_image hn hq (k := K) (by omega)
  let L := LinearMap.funLeft ℝ ℝ (includeRow (n := n) m hk)
  have ho : IsOpenMap L := L.isOpenMap_of_finiteDimensional
    (LinearMap.funLeft_surjective_of_injective _ _ _ (include_injective hk))
  refine ⟨L y,mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset
    (ho.image_mem_nhds (mem_interior_iff_mem_nhds.mp hy)) ?_)⟩
  rintro _ ⟨_,⟨u,hu,rfl⟩,rfl⟩
  exact realize_stage hO p x hk hK u hu

end Wave3.JetDimension.Graded
end
