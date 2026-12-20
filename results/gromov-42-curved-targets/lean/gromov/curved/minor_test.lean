module

public import gromov.curved.minor_jets

@[expose] public section

/-! The third-order test on coordinate jets and its interpretation along the parameter family. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets

namespace Gromov.Curved.Minor

variable {n q : ℕ}

open Gromov.Jets Gromov.Jets.RealChart Gromov.Universal

open Gromov.Curved.FreeMap

variable {ι : Type} [Fintype ι] {O : Set (R n)} {p : O} {K : Correction q}
    {X : Fields p q} {Y : ι → Fields p q} {u : Params ι} {x : R n}

abbrev Size (n q : ℕ) := count q (Aux n q)

def readFrame (K : Correction q) : Tower n 2 (R q) → Frame n q :=
  FreeMap.frame K ∘ FreeMap.read n q

def along (K : Correction q) (X : R n → R q) := readFrame K ∘ jet 2 X

def base (K : Correction q) (z : Tower n 3 (R q)) :=
  readFrame K (truncateTower (by decide : 2 ≤ 3) z)

def moving (K : Correction q) (z : Tower n 3 (R q)) : Rate n q :=
  (fderiv ℝ (readFrame K) (truncateTower (by decide : 2 ≤ 3) z)).comp ((rate n 2 (R q)).flip z)

def readStack (K : Correction q) (z : Tower n 3 (R q)) :=
  stack (base K z) (moving K z)

def good (K : Correction q) := {z : Tower n 3 (R q) | independent (readStack K z)}

lemma frame_smooth (hK : Regular K) :
    ContDiff ℝ ∞ (readFrame (n := n) K) := (smooth_frame hK).comp (FreeMap.read n q).contDiff

lemma base_smooth (hK : Regular K) : ContDiff ℝ ∞ (base (n := n) K) :=
  (frame_smooth hK).comp (truncateTower (n := n) (F := R q) (by decide : 2 ≤ 3)).contDiff

lemma moving_smooth (hK : Regular K) : ContDiff ℝ ∞ (moving (n := n) K) := by
  have hd : ContDiff ℝ ∞ (fun z => (rate n 2 (R q)).flip z) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := Tower n 3 (R q))
      (F := R n →L[ℝ] Tower n 2 (R q)) (rate n 2 (R q)).flip
  exact (((frame_smooth hK).fderiv_right (m := ∞) (by simp)).comp
    (truncateTower (n := n) (F := R q) (by decide : 2 ≤ 3)).contDiff).clm_comp hd

lemma read_smooth (hK : Regular K) : ContDiff ℝ ∞ (readStack (n := n) K) :=
  smooth_stack.comp ((base_smooth hK).prodMk (moving_smooth hK))

lemma good_open (hK : Regular K) : IsOpen (good (n := n) K) :=
  open_independent.preimage (read_smooth hK).continuous

lemma moving_jet (hK : Regular K) {F : R n → R q} (hx : ContDiffAt ℝ ∞ F x) :
    moving K (jet 3 F x) = fderiv ℝ (along K F) x := by
  rw [along,fderiv_comp _ ((frame_smooth hK).differentiable (by simp) _)
    ((jet_smooth hx 2).differentiableAt (by simp))]
  apply ContinuousLinearMap.ext
  intro v
  rw [ContinuousLinearMap.comp_apply,rate_jet hx]
  rfl

lemma first_dirs {hO : IsOpen O} (hY : Rich hO Y) (X : Fields p q) (K : Correction q) :
    Directions O (fun z i => family hO K X Y z (.inl i)) := by
  intro u x hx c hc w
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hc
  change c i ≠ 0 at hi
  let W : Fin n → R q := Pi.single i ((c i)⁻¹ • w)
  let A : Frame n q := Sum.elim W (fun _ => 0)
  obtain ⟨v,hv⟩ := raw_onto hY X u x hx (liftFrame A)
  refine ⟨v,fun t => ?_⟩
  let F := fun r j => family hO K X Y (r,x) (.inl j)
  have he : F (u+t • v) = F u + t • W := congrArg (fun z j => z (some (.inl j))) (hv t)
  change columns _ _ (F _) c = columns _ _ (F u) c + _
  rw [he,map_add,map_smul]
  change _ + t • columns _ _ W c = _
  rw [show W = _ from rfl,pick,smul_inv_smul₀ hi]
  rfl

lemma test_meets (hO : IsOpen O) (hK : Regular K) (p : O)
    {F : R n → R q} (hF : OnPatch O F) {V : ι → R n → R q} (hv : ∀ i, OnPatch O (V i))
    {Y : ι → Fields p q} (he : ∀ i r y, V i y r = (Y i r).val (retract p y))
    {u : Params ι}
    (hu : ∀ x ∈ O, independent (stack (family hO K (fields hO p hF) Y (u,x))
      (spatial (family hO K (fields hO p hF) Y) (u,x)))) :
    Whitney.Meets (good K) (addFamily F V u) O := by
  let Z := fields hO p hF
  let A := addFamily F V u
  have ha : OnPatch O A := addFamily_onPatch hF hv u
  have eq : fields hO p ha = Z + vary Y u := by
    funext r
    apply Subtype.ext
    funext y
    change (F y.val + ∑ i, u i • V i y.val) r =
      F y.val r + (smoothRing p).val (vary Y u r) y
    simp [vary,Fintype.linearCombination_apply,Finset.sum_apply,map_sum,he]
  have hh (y) (hy : y ∈ O) : along K A y = family hO K Z Y (u,y) := by
    change FreeMap.frame K (FreeMap.read n q (jet 2 A y)) = _
    rw [present hO p ⟨y,hy⟩ ha,eq]
    have hh : retract p y = ⟨y,hy⟩ := by simp [retract,hy]
    simp only [family,hh]
  intro y hy
  have hg : along K A =ᶠ[𝓝 y] fun x => family hO K Z Y (u,x) :=
    (hO.eventually_mem hy).mono hh
  change independent (stack (along K A y) (moving K (jet 3 A y)))
  rw [hh y hy,moving_jet hK (ha ⟨y,hy⟩),hg.fderiv_eq]
  exact hu y hy


theorem dense_patch (hn : 0 < n) (hq : slots n + n + n/2 ≤ q) (hK : Regular K) :
    Atlas.DenseOnPatches (good (n := n) K) := by
  intro O hO p F hF
  let I := Poly.indices n q 3
  obtain ⟨B,hB⟩ := Poly.prescribe_family hO p I
  have hr : Rich hO B := by
    intro x f
    obtain ⟨v,hv⟩ := hB x (fun t => f t.2 t.1)
    exact ⟨v,fun a ha r => hv (r,a) (Poly.included.mpr ha)⟩
  have hp : 0 < Module.finrank ℝ (Params ↥I) := by
    rw [Module.finrank_pi]
    exact Fintype.card_pos_iff.mpr ⟨⟨(⟨0,by omega⟩,0),Poly.included.mpr (by simp [deg])⟩⟩
  have hdim : n + 2 * Fintype.card (Tag n) ≤ 2*q+1 := by
    rw [Fintype.card_sum,Fintype.card_fin,symSlot_card]
    omega
  have hu : 2*n ≤ q := by
    have hh : n ≤ slots n := by
      unfold slots
      have h := Nat.mul_le_mul_left n (show 2 ≤ n+1 by omega)
      omega
    omega
  let V := fun i y r => (B i r).val (retract p y)
  have hv : ∀ i, OnPatch O (V i) :=
    fun i x => contDiffAt_pi.mpr fun r => (show RealChart.Smooth p _ from (B i r).property) x
  let X := fields hO p hF
  refine ⟨↥I,inferInstance,V,hv,?_⟩
  apply (dense hdim hu hp (family_smooth hO hK X B) (spatial_reg hO hK X B)
    (first_dirs hr X K) (onto hr hK X) (high hr hK X)).mono
  exact fun _ ha => test_meets hO hK p hF hv (Y := B) (fun _ _ _ => rfl) ha

end Gromov.Curved.Minor
end
