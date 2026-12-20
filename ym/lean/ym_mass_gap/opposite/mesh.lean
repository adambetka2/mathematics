module

public import ym_mass_gap.opposite.boundary
public import Mathlib.Topology.PartitionOfUnity

/-! A finite measurement can resolve the vertical action at any prescribed
accuracy on each fixed torus. Its number of outcomes is not bounded uniformly. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open MeasureTheory Real Set
open Gromov.Quantum.ThermalScale YMMassGap.RigidityStep

namespace YMMassGap.Opposite
open Torus

/-- Apply the same observation separately to each endpoint. -/
def twins {X I : Type} [TopologicalSpace X] [Fintype I] (M : Observation X I) :
    Observation (X × X) (I × I) where
  mask i p := M.mask i.1 p.1 * M.mask i.2 p.2
  cont i := ((M.cont i.1).comp continuous_fst).mul ((M.cont i.2).comp continuous_snd)
  nn i p := mul_nonneg (M.nn _ _) (M.nn _ _)
  total p := by simp [Fintype.sum_prod_type, ← Finset.mul_sum, M.total]

variable {G V I : Type} [Group G] [TopologicalSpace G] [Fintype V]
variable (A : Action G) (s : Fin 3 → V → V)

structure Mesh (A : Action G) (s : Fin 3 → V → V) (I : Type) [Fintype I] (b : ℝ) where
  obs : Observation (Slice G V) I
  center : I → Slice G V
  near : ∀ i x, 0 < obs.mask i x → Close A s x (center i) b

variable [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G]

omit [SecondCountableTopology G] in
theorem finite_mesh [T2Space G] {b : ℝ} (hb : 0 < b) :
    ∃ S : Finset (Slice G V), Nonempty (Mesh A s S b) := by
  classical
  let bad (z : Slice G V) : Set (Slice G V × Slice G V × Verticals G V) :=
    {p | b ≤ |vertical A s p.1 p.2.1 p.2.2 - vertical A s z p.2.1 p.2.2|}
  let U (z : Slice G V) := (Prod.fst '' bad z)ᶜ
  have ho (z) : IsOpen (U z) := by
    refine (isClosedMap_fst_of_compactSpace _ ?_).isOpen_compl
    exact isClosed_le continuous_const
      (((vertical_cont A s continuous_fst (continuous_fst.comp continuous_snd)
        (continuous_snd.comp continuous_snd)).sub (vertical_cont A s continuous_const
        (continuous_fst.comp continuous_snd) (continuous_snd.comp continuous_snd))).abs)
  have hc : (univ : Set (Slice G V)) ⊆ ⋃ z, U z := by
    intro x _
    refine mem_iUnion.mpr ⟨x,?_⟩
    rintro ⟨⟨y,u,v⟩,h,rfl⟩
    exact hb.not_ge (by simpa [bad] using h)
  obtain ⟨S,hS⟩ := isCompact_univ.elim_finite_subcover U ho hc
  have cov : (univ : Set (Slice G V)) ⊆ ⋃ i : S, U i.val := by
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hS hx)
    obtain ⟨a,ha⟩ := mem_iUnion.mp hi
    exact mem_iUnion.mpr ⟨⟨i,a⟩,ha⟩
  obtain ⟨P,hP⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ
    (fun i : S => U i.val) (fun _ => ho _) cov
  refine ⟨S,⟨⟨⟨fun i => P i,fun i => (P i).continuous,P.nonneg,?_⟩,fun i => i.val,?_⟩⟩⟩
  · intro x
    simpa only [finsum_eq_sum_of_fintype] using P.sum_eq_one (mem_univ x)
  · intro i x hx y g
    have mem : x ∈ U i.val := hP i (subset_tsupport _ (show P i x ≠ 0 from hx.ne'))
    exact le_of_not_ge fun h => mem ⟨(x,y,g),h,rfl⟩

variable [MeasurableSpace G] [BorelSpace G] (ν : Measure G) [IsProbabilityMeasure ν]
  [ν.IsOpenPosMeasure] [ν.IsInvInvariant] {t : ℕ} {b : ℝ}

theorem ratio_pair {x x' y y' : Slice G V}
    (hx : Close A s x x' b) (hy : Close A s y y' b) (ht : 0 < t) :
    ratio (links ν _) (slab A ν s t) x y ≤
      exp (4*b) * ratio (links ν _) (slab A ν s t) x' y' := by
  have a := slab_ratio A s ν hx ht y
  have c := slab_ratio A s ν hy ht x'
  have sym (u v : Slice G V) :
      ratio (links ν _) (slab A ν s t) u v = ratio (links ν _) (slab A ν s t) v u := by
    unfold ratio
    rw [(slab_gluing (ν := ν) A s).sym t ht u v, mul_comm (root _ _ u)]
  rw [sym y x', sym y' x'] at c
  apply a.trans
  rw [show 4*b = 2*b + 2*b by ring,exp_add,mul_assoc]
  exact mul_le_mul_of_nonneg_left c (exp_pos _).le

variable [Fintype I]

def Mesh.reading (M : Mesh A s I b) (t : ℕ) :=
  (twins M.obs).visible ((links ν _).prod (links ν _))
    (joint (links ν _) (slab A ν s t)) (independent (links ν _) (slab A ν s t))

theorem mesh_bound (ht : 0 < t) (M : Mesh A s I b) :
    1 - affinity (links ν _) (slab A ν s t) ≤
      M.reading A s ν t + (exp (4*b)-1)^2/2 := by
  let μ := links ν (V × Fin 3)
  let K := slab A ν s t
  have gl := slab_gluing (ν := ν) A s
  have hc := gl.cont t ht
  have hk := gl.pos t ht
  obtain ⟨w,l,hl,d⟩ := gl.levels
  have hp : 0 < hs μ K := (pow_pos (pow_pos hl t) 2).trans_le (d t ht).lower
  let a := fun i : I × I => ratio μ K (M.center i.1) (M.center i.2)
  have ha (i : I × I) : 0 < a i := div_pos (mul_pos (hk _ _) (sqrt_pos.mpr hp))
    (mul_pos (root_pos μ hc hk _) (root_pos μ hc hk _))
  apply measured (twins M.obs) hc hk hp ha
  rintro ⟨i,j⟩ ⟨x,y⟩ h
  change 0 < M.obs.mask i x * M.obs.mask j y at h
  have hx := M.near i x (pos_of_mul_pos_left h (M.obs.nn j y))
  have hy := M.near j y (pos_of_mul_pos_right h (M.obs.nn i x))
  have flip {z z'} (u : Close A s z z' b) : Close A s z' z b :=
    fun r g => by rw [abs_sub_comm]; exact u r g
  have nn : 0 ≤ independent μ K (x,y) :=
    div_nonneg (mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _)) hp.le
  rw [← ratio_mul hc hk hp, add_sub_cancel]
  constructor
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (ratio_pair A s ν hx hy ht) nn
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (ratio_pair A s ν (flip hx) (flip hy) ht) nn

end YMMassGap.Opposite
