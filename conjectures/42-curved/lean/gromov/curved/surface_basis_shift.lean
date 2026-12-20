module

public import gromov.curved.surface_basis

@[expose] public section

/-! The covariant term is unchanged by varying principal derivatives of the map. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets

namespace Gromov.Curved.Surface.ChartRing

open Gromov.Jets Gromov.Universal Gromov.Curved.FreeMap

variable {Ω : Region} {ι κ : Type} [Fintype ι] [Fintype κ] {z : Seq}
    {K : Param} {a : ι → Key} {g : Param → (ι → ℝ) → ℝ}

variable {p : Pair} {j k : ℕ}

lemma unchanged (p : Pair) (i : Fin 2) (t : ℝ) (z : Seq) (h : 2 ≤ j+k)
    (a : Option (Tag 2)) (ha : deg (code a) < 2) :
    twoJet (z+t • dir p i j k) a = twoJet z a := by
  have hn : code a ≠ multi j k := by
    intro he
    rw [he,deg_multi] at ha
    omega
  change twoJet z a + t • twoJet (dir p i j k) a = _
  rw [twoDir,ite_eq_right hn,smul_zero,add_zero]

lemma shift_entry (K : Param) (hz : z ∈ (region p).dom)
    (i : Fin 2) (l : Fin 4) (m : Fin 3) (t : ℝ) (h : 2 ≤ j+k) :
    entry p K l m (twoJet (z+t • dir p i j k)) = entry p K l m (twoJet z) +
      t * (if pairIndex (Surface.slot m) = multi j k then weight m * basisVector l (extra i) else 0) := by
  have hu (a : Fin 2) := unchanged p i t z h (some (.inl a)) (by simp [FreeMap.code,single_deg])
  have he : base p (twoJet (z+t • dir p i j k)) = base p (twoJet z) := by simp only [base,hu]
  have hv := unchanged p i t z h none (by simp [FreeMap.code,deg])
  have hs (a : SymSlot 2) : twoJet (z+t • dir p i j k) (some (.inr a)) =
      twoJet z (some (.inr a)) +
        t • (if pairIndex a = multi j k then basisVector (p i) else 0) :=
    congrArg (fun w => twoJet z (some (.inr a)) + t • w) (twoDir p i j k (some (.inr a)))
  have hd := solve_spec (Z := base p (twoJet z)) hz (basisVector l) (extra i)
  rw [extra_spec] at hd
  simp only [entry,he,frame,hu,hv,hs]
  split
  · have sm (v w : R 4) : dot (t • v) w = t * dot v w := by
      simp only [dot,Pi.smul_apply,smul_eq_mul,mul_assoc,Finset.mul_sum]
    rw [Curve.add_dot,Curve.add_dot,Curve.add_dot,sm,hd]
    ring
  · simp

lemma move_entry (p : Pair) (i : Fin 2) (l : Fin 4) (m : Fin 3) (h : 2 ≤ j+k) :
    (vertical (region p) p).v i j k (normalized p l m) =
      algebraMap ℝ (Obs (region p))
        (if pairIndex (Surface.slot m) = multi j k then weight m * basisVector l (extra i) else 0) := by
  apply equal
  intro K z hz
  let c := if pairIndex (Surface.slot m) = multi j k then weight m * basisVector l (extra i) else 0
  have hn : HasDerivAt (fun t : ℝ => entry p K l m (twoJet z) + t * c) c 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).mul_const c).const_add (entry p K l m (twoJet z))
  change slope (normalized p l m) K z (dir p i j k) = c
  apply (slope_deriv _ _ hz _).unique
  apply hn.congr_of_eventuallyEq
  filter_upwards [(region p).lines z hz (dir p i j k)] with t ht
  rw [val_eq _ _ ht]
  exact shift_entry K hz i l m t h

lemma ord (p : Pair) (l : Fin 4) (m : Fin 3) :
    Order (vertical (region p) p) 2 (normalized p l m) := by
  intro i j k h
  have hn : pairIndex (Surface.slot m) ≠ multi j k := by
    intro he
    have hh := congrArg deg he
    rw [pair_degree,deg_multi] at hh
    omega
  rw [move_entry p i l m h.le,ite_eq_right hn,map_zero]


lemma read_index (a m : Fin 3) :
    pairIndex (Surface.slot m) = ![multi 2 0,multi 1 1,multi 0 2] a ↔ m = a := by
  have he : ![multi 2 0,multi 1 1,multi 0 2] a = pairIndex (Surface.slot a) := by
    fin_cases a
    · exact (show multi 2 0 = unitMI 0 + unitMI 0 by decide).trans ((double_slot 0 0 _).mpr rfl)
    · exact (show multi 1 1 = unitMI 1 + unitMI 0 by decide).trans ((double_slot 0 1 _).mpr rfl)
    · exact (show multi 0 2 = unitMI 1 + unitMI 1 by decide).trans ((double_slot 1 1 _).mpr rfl)
  rw [he]
  refine ⟨fun h => ?_,fun h => by rw [h]⟩
  have he' : (some (.inr (Surface.slot m)) : Option (Tag 2)) =
      some (.inr (Surface.slot a)) := code_inj h
  exact slot_inj (Sum.inr.inj (Option.some.inj he'))

theorem principal (p : Pair) : Frame (vertical (region p) p) (data p) := by
  have h0 (m) : pairIndex (Surface.slot m) = multi 2 0 ↔ m = 0 := read_index 0 m
  have h1 (m) : pairIndex (Surface.slot m) = multi 1 1 ↔ m = 1 := read_index 1 m
  have h2 (m) : pairIndex (Surface.slot m) = multi 0 2 ↔ m = 2 := read_index 2 m
  refine ⟨ord p 0,ord p 1,ord p 2,ord p 3,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals
    intros
    simp only [data]
    rw [move_entry _ _ _ _ (by omega)]
    simp [h0,h1,h2,extra,basisVector,basic,Pi.single_apply,weight]
  all_goals split <;> simp_all
  all_goals rw [show (2 : ℝ) = 1+1 by norm_num,map_add,map_one,one_add_one_eq_two]

end Gromov.Curved.Surface.ChartRing
end
