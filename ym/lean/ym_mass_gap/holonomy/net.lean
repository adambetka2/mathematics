module

public import ym_mass_gap.holonomy.roots

/-! A finite list of fixed Haar translations suffices on every lattice. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open Real YMMassGap.SU2
namespace YMMassGap.Holonomy

private theorem all_open {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace Y]
    (P : X → Y → Prop) (ho : IsOpen {z : X × Y | P z.1 z.2}) :
    IsOpen {x | ∀ y, P x y} := by
  have eq : {x | ∀ y, P x y} = (Prod.fst '' {z : X × Y | P z.1 z.2}ᶜ)ᶜ := by
    ext x; simp [Set.mem_image,Prod.exists]
  rw [eq]
  exact (isClosedMap_fst_of_compactSpace _ ho.isClosed_compl).isOpen_compl

theorem loop_cont : Continuous loop := by
  unfold loop
  have c (i : Fin 4) : Continuous (fun x : Frame => x i) := continuous_apply _
  exact (((c 0).mul (c 1)).mul (c 2).inv).mul (c 3).inv

def Close (ε : ℝ) (h k : Frame) : Prop :=
  (∀ x, |normTrace (loop (h*x))-normTrace (loop (k*x))| < ε) ∧
  ∀ (i : Fin 4) (g : SU2), |normTrace (h i*g)-normTrace (k i*g)| < 1/1000

theorem finite_net {ε : ℝ} (he : 0 < ε) :
    ∃ B : Finset Frame, ∀ h, ∃ k ∈ B, Close ε h k := by
  have ho (k : Frame) : IsOpen {h : Frame | Close ε h k} := by
    unfold Close
    rw [Set.ofPred_and]
    apply IsOpen.inter
    · apply all_open
      apply isOpen_lt _ continuous_const
      exact ((continuous_normTrace.comp (loop_cont.comp (continuous_fst.mul continuous_snd))).sub
        (continuous_normTrace.comp (loop_cont.comp (continuous_const.mul continuous_snd)))).abs
    · rw [Set.ofPred_forall]
      refine isOpen_iInter_of_finite fun i => ?_
      apply all_open
      apply isOpen_lt _ continuous_const
      exact ((continuous_normTrace.comp (((continuous_apply i).comp continuous_fst).mul
        continuous_snd)).sub (continuous_normTrace.comp (continuous_const.mul continuous_snd))).abs
  obtain ⟨B,hB⟩ := isCompact_univ.elim_finite_subcover _ ho fun h _ =>
    Set.mem_iUnion.mpr ⟨h,by simp [Close,he]⟩
  refine ⟨B,fun h => ?_⟩
  obtain ⟨k,hk,hc⟩ := Set.mem_iUnion₂.mp (hB (Set.mem_univ h))
  exact ⟨k,hk,hc⟩

def Soft (a b : ℝ) (r s : SU2) : Prop :=
  ∀ g : SU2, normTrace g - 3/10 ≤ a*normTrace (r*g)+b*normTrace (s*g)

theorem Soft.inv {a b : ℝ} {r s : SU2} (h : Soft a b r s) : Soft a b r⁻¹ s⁻¹ := by
  intro g
  have t (u : SU2) : normTrace (u⁻¹*g) = normTrace (u*g⁻¹) := by
    rw [← normTrace_inv (u⁻¹*g),mul_inv_rev,inv_inv,normTrace_mul_comm]
  rw [t, t, ← normTrace_inv g]
  exact h _

def Menu (ε : ℝ) (B : Finset Frame) : Prop :=
  ∀ (x : Frame) (y : SU2), ∃ h ∈ B, ∃ k ∈ B, ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a+b=1 ∧
    |normTrace (loop (h*x))-normTrace y| < ε ∧
    |normTrace (loop (k*x))-normTrace y| < ε ∧ ∀ i, Soft a b (h i) (k i)

theorem menu {ε : ℝ} (he : 0 < ε) : ∃ B : Finset Frame, Menu ε B := by
  obtain ⟨B,t⟩ := finite_net he
  refine ⟨B,fun x y => ?_⟩
  obtain ⟨h,k,a,b,pa,pb,l,u,hh,hk,c⟩ := hit x y
  obtain ⟨r,hr,rh⟩ := t h
  obtain ⟨s,hs,sk⟩ := t k
  have p : 0 < a+b := by linarith
  refine ⟨r,hr,s,hs,a/(a+b),b/(a+b),by positivity,by positivity,
    by rw [← add_div,div_self p.ne'],?_,?_,?_⟩
  · rw [← hh,abs_sub_comm]; exact rh.1 _
  · rw [← hk,abs_sub_comm]; exact sk.1 _
  intro i g
  have a1 := mul_le_mul_of_nonneg_left (le_of_lt (abs_lt.mp (rh.2 i g)).2) pa
  have b1 := mul_le_mul_of_nonneg_left (le_of_lt (abs_lt.mp (sk.2 i g)).2) pb
  have ub : a+b ≤ 283/100 := by nlinarith
  have c1 := mul_nonneg (sub_nonneg.mpr l)
    (sub_nonneg.mpr (abs_le.mp (abs_normTrace_le_one g)).2)
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,le_div_iff₀ p]
  linarith only [a1,b1,c i g,c1,ub]

end YMMassGap.Holonomy
