module

public import Conway99.FarVertices

@[expose] public section
set_option autoImplicit false

namespace Conway99.Diagonal

open Finset Rigidity

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y z a b u v : V} {S T : Finset V}

lemma product_sum (h : G.IsSRGWith 99 14 1 2) (xy : y ∈ across G x) :
    ∑ z ∈ far G x y, turn G x y z * turn G y x z ≤ 6 - directions G x y := by
  let f := fun z => turn G x y z * turn G y x z
  have n (z : V) : 0 ≤ f z := mul_nonneg (hit_nonneg _ _) (hit_nonneg _ _)
  have d : Disjoint (far G x y) (common G x y) := disjoint_left.mpr fun _ hz hc =>
    (mem_across.mp (mem_far.mp hz).1).2 (mem_common.mp hc).1
  have E := sum_le_sum_of_subset_of_nonneg (f := f) (subset_univ (far G x y ∪ common G x y))
    fun z _ _ => n z
  have H (z : V) (hz : z ∈ common G x y) : f z = 1 := by
    have hz' : z ∈ common G y x := by rw [common_symm]; exact hz
    simp only [f, turn, tips_at_common h hz, tips_at_common h hz', mul_one]
  rw [sum_union d, sum_congr rfl H, sum_const, two h xy] at E
  simp only [f, turn, moment h, disjoint_iff_inter_eq_empty.mp (tips_disjoint h xy),
    tips_card h xy, tips_card h (reverse xy), card_empty, Nat.cast_zero, nsmul_eq_mul] at E
  unfold turn directions
  omega

lemma sum_double (h : G.IsSRGWith 99 14 1 2) (xy : y ∈ across G x) :
    ∑ z ∈ far G x y, double (turn G x y z) ≤ 1 := by
  let f := fun z => turn G x y z * turn G x y z - turn G x y z
  have H (z : V) : f z = 2 * double (turn G x y z) := by
    obtain ⟨l,u⟩ := turn_bounds h xy z
    unfold f double
    interval_cases turn G x y z <;> decide
  have n (z : V) : 0 ≤ f z := by rw [H]; unfold double; split <;> norm_num
  have E := sum_le_sum_of_subset_of_nonneg (f := f) (subset_univ (insert x (far G x y)))
    fun z _ _ => n z
  have Hx : f x = 2 := by rw [H, turn, hit_all (tips_sub G x y), tips_card h xy]; rfl
  rw [sum_insert (show x ∉ far G x y by simp), Hx,
    sum_congr (s₁ := far G x y) rfl fun z _ => H z, ← mul_sum] at E
  change _ ≤ ∑ z, (hit G (tips G x y) z * hit G (tips G x y) z - hit G (tips G x y) z) at E
  rw [sum_sub_distrib, moment h, total h, inter_self, tips_card h xy, tip_mass h xy] at E
  unfold turn at *
  omega

lemma cross_far (h : G.IsSRGWith 99 14 1 2) (xy : y ∈ across G x)
    (hu : u ∈ tips G x y) (hv : v ∈ tips G y x) (uv : G.Adj u v)
    (uz : G.Adj u z) (vz : G.Adj v z) : z ∈ far G x y := by
  obtain ⟨xu,a,ha,ua⟩ := mem_tips.mp hu
  obtain ⟨yv,b,hb,vb⟩ := mem_tips.mp hv
  obtain ⟨xa,ya⟩ := mem_common.mp ha
  obtain ⟨yb,xb⟩ := mem_common.mp hb
  have xv := tip_private h (reverse xy) hv
  have yu := tip_private h xy hu
  have d : a ≠ b := by
    rintro rfl
    exact (mem_across.mp (reverse xy)).2 ((unique h ua xu.symm xa.symm uv vb.symm).symm ▸ yv)
  have ab := two_eq h (mem_across.mp xy).1 d xa ya xb yb
  have nx : x ≠ z := fun e => xv (e.symm ▸ vz.symm)
  have ny : y ≠ z := fun e => yu (e.symm ▸ uz.symm)
  have zx : ¬ G.Adj x z := by
    intro xz
    have az := unique h xu xa ua xz uz
    exact (mem_across.mp (reverse xy)).2 ((unique h ua xu.symm xa.symm uv (az.symm ▸ vz).symm).symm ▸ yv)
  have zy : ¬ G.Adj y z := by
    intro yz
    have bz := unique h yv yb vb yz vz
    exact (mem_across.mp xy).2 ((unique h vb yv.symm yb.symm uv.symm (bz.symm ▸ uz).symm).symm ▸ xu)
  refine mem_far.mpr ⟨mem_across.mpr ⟨nx,zx⟩, mem_across.mpr ⟨ny,zy⟩, ?_⟩
  intro t ht zt
  simp only [ab, mem_insert, mem_singleton] at ht
  rcases ht with rfl | rfl
  · exact nx (unique h ua xu.symm xa.symm uz zt.symm)
  · exact ny (unique h vb yv.symm yb.symm vz zt.symm)

def sharedMass (G : SimpleGraph V) [DecidableRel G.Adj] (S T : Finset V) (z : V) : ℤ :=
  mass G (S ∩ G.neighborFinset z) (T ∩ G.neighborFinset z)

lemma shared_sum (h : G.IsSRGWith 99 14 1 2) (S T : Finset V) :
    ∑ z, sharedMass G S T z = mass G S T := by
  have e (z : V) : sharedMass G S T z =
      ∑ u ∈ S, ∑ v ∈ T, (edge G z u * edge G z v) * edge G u v := by
    simp only [sharedMass, mass, hit, show ∀ U : Finset V, U ∩ G.neighborFinset z =
      U.filter (G.Adj z) from fun U => by ext; simp, sum_filter]
    refine sum_congr rfl fun u _ => ?_
    by_cases zu : G.Adj z u <;> simp [edge, zu, ← ite_and, and_comm]
  simp_rw [e]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [← sum_mul, pair h]
  by_cases uv : G.Adj u v
  · simp [edge, uv, uv.ne]
  · simp [edge, uv]

lemma middle_sum (h : G.IsSRGWith 99 14 1 2) (xy : y ∈ across G x) :
    ∑ z ∈ far G x y, middle G x y z = directions G x y := by
  refine Eq.trans (sum_subset (subset_univ _) ?_) (shared_sum h _ _)
  intro z _ nz
  apply le_antisymm _ (mass_nonneg _ _)
  by_contra! p
  obtain ⟨u,hu,v,hv,uv⟩ := mass_pos.mp p
  simp only [mem_inter, SimpleGraph.mem_neighborFinset] at hu hv
  exact nz (cross_far h xy hu.1 hv.1 uv hu.2.symm hv.2.symm)

end Conway99.Diagonal
