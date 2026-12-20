module

public import gromov.curved.minor_formula

@[expose] public section

/-! Simultaneous differential inversion beyond the generic free range. No curvature or signature assumption. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets

namespace Gromov.Curved.Minor

variable {n q : ℕ}

open Gromov.Jets Gromov.Jets.RealChart Gromov.Universal

open Gromov.Curved.FreeMap

variable {m : R q → Mat q} {O : Set (R n)} {X w : R n → R q} {x : R n}
    {Z : R n → Frame n q} {c : R n → Coords (Aux n q)} {g : R n → Mat n}

variable {K : Correction q} {z : Tower n 4 (R q)} {u : Tower n 3 (R q)}

def valid (K : Correction q) : Set (Tower n 4 (R q)) := down n q ⁻¹' good K

lemma correct (hm : Metric m) (hO : IsOpen O) (hx : OnPatch O X)
    (ht : Whitney.Meets (valid (kappa m)) X O) (hg : OnPatch O g) (hs : SymmetricOn O g)
    (x : O) :
    change m X (fun y => formula m (jet 4 X y) (jet 4 g y)) x.val = g x.val := by
  let K := kappa m
  let Z := along K X
  let w := primaryField K X g
  let c := coeffField K X g
  let W := lowerField Z w c
  have hk := kappa_smooth hm
  have H (z : O) : jet 3 X z.val ∈ good K := ht z.val z.property
  have hc : OnPatch O c := fun z =>
    ((coeff_smooth hk (H z)).comp (f := jet 3 X) _ (jet_smooth (hx z) 3)).clm_apply (hg z)
  have he (z : O) : rawRule K (jet 4 X z.val) (jet 4 g z.val) = W z.val :=
    raw_read hk (hx z) (H z) (hg z)
  have hw : OnPatch O W := by
    intro z
    have hh := ((raw_smooth_at (z := jet 4 X z.val) hk (H z)).comp
      (f := jet 4 X) _ (jet_smooth (hx z) 4)).clm_apply (jet_smooth (hg z) 4)
    exact hh.congr_of_eventuallyEq ((hO.eventually_mem z.property).mono fun y hy =>
      (he ⟨y,hy⟩).symm)
  have hu (z) (hz : z ∈ O) (i : Fin n) : dot (D i X z) (w z) = 0 := by
    have ha := joint_spec hk (hx ⟨z,hz⟩) (H ⟨z,hz⟩) g (.inl i)
    have h1 : Z z (.inl i) = D i X z := first_row hO hx ⟨z,hz⟩ m i
    have hh : ∀ p : Aux n q, entries (Z z) (fderiv ℝ Z z) (.inl i) p = 0 := by
      intro p
      simp [entries,symAxis]
    rw [← h1]
    change dot (Z z (.inl i)) (w z) + ∑ p, entries (Z z) (fderiv ℝ Z z) (.inl i) p * c z p = 0 at ha
    simpa only [hh,zero_mul,Finset.sum_const_zero,add_zero] using ha
  have hv : (fun y => formula m (jet 4 X y) (jet 4 g y)) =ᶠ[𝓝 x.val] raised m X W := by
    filter_upwards [hO.eventually_mem x.property] with y hy
    rw [formula,ContinuousLinearMap.comp_apply,value_jet,he ⟨y,hy⟩]
    rfl
  rw [Atlas.germ .rfl hv]
  funext i j
  have h := joint_spec hk (hx x) (H x) g (.inr (Sym2.mk i j))
  dsimp only at h
  rw [data_symm (hs x.val x.property)] at h
  change change m X (raised m X (lowerField (along (kappa m) X)
    (primaryField K X g) (coeffField K X g))) x.val i j = _
  rw [identity hm hO hx hc hw hu x, h]
  ring

theorem patch_solver (hn : 0 < n) (hq : slots n + n + n/2 ≤ q) :
    Atlas.Coordinate n q 4 := by
  intro m hm
  have hk := kappa_smooth hm
  refine ⟨valid (kappa m),formula m,(good_open hk).preimage (down n q).continuous,?_,
    fun _ hz => formula_smooth hm hz,?_⟩
  · intro U ho p X hx
    obtain ⟨ι,hi,Y,hy,hd⟩ := dense_patch hn hq hk U ho p X hx
    exact ⟨ι,hi,Y,hy,hd⟩
  · exact fun ho hx ht hg hs x hy => correct hm ho hx ht hg hs ⟨x,hy⟩

theorem manifold (hn : 0 < n) (hq : slots n + n + n/2 ≤ q) (M N : Type)
    [Nonempty M] [Nonempty N] [TopologicalSpace M] [TopologicalSpace N]
    [T2Space M] [T2Space N] [SecondCountableTopology M] [SecondCountableTopology N]
    [ChartedSpace (R n) M] [ChartedSpace (R q) N]
    [IsManifold 𝓘(ℝ,R n) ∞ M] [IsManifold 𝓘(ℝ,R q) ∞ N]
    {h : Tensors q N} (hh : PseudoMetric h) :
    ∃ U : Set (M → N), Generic n q U ∧ Inverts n h U :=
  Atlas.local_to_global (patch_solver hn hq) M N hh

end Gromov.Curved.Minor
end
