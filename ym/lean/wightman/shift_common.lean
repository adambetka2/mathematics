import ShiftBump
import ym_mass_gap.shift.gram

/-!
# Common translations and adjoints inside each individual phase

The phase specification gives covariance on the real-time boundary.
Use uniqueness of the regularized extension to pass it to the ordered
Euclidean configurations.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open YangMills YangMills.Wilson YangMills.Reconstruction MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate

namespace YMMassGap.Shift.OpenAI.TubeWave

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}
    {χ : T.Character} {H : HilbertSpace} {A : WightmanTheory H T.labels}
    {n : ℕ} (P : PhaseSource T χ H A) (v : Fin n → T.labels.carrier)

theorem adj_twice {L : FieldLabels} {B : WightmanTheory H L}
    (h : B.W1) (faith : B.fields.Faithful) (u : L.carrier) :
    B.adjointLabel (B.adjointLabel u) = u := by
  by_contra he
  obtain ⟨f,hf⟩ := faith _ (sub_ne_zero.mpr he)
  apply hf
  ext x
  let z := B.fields.field (B.adjointLabel (B.adjointLabel u) - u) f x
  have inv : conjugateTest (conjugateTest f) = f := by
    ext x
    exact conj_conj _
  have p := h.adjoint (B.adjointLabel u) (conjugateTest f) z x
  rw [inv] at p
  have q := congrArg (starRingEnd ℂ) (h.adjoint u f x z)
  rw [inner_conj_symm,inner_conj_symm] at q
  have r : inner ℂ z.val z.val = 0 := by
    conv_rhs => rw [← sub_self (inner ℂ z.val (B.fields.field u f x).val)]
    conv_lhs =>
      arg 3
      unfold z
      rw [map_sub,LinearMap.sub_apply,LinearMap.sub_apply,Submodule.coe_sub]
    rw [inner_sub_right,← p,← q]
  exact inner_self_eq_zero.mp r

theorem atom_move (x d : Spacetime) (r : ℝ) :
    tr A d (atom x r) = atom (x+d) r := by
  have h (u : Spacetime) : bump x r (u-d) = bump (x+d) r u := by
    rw [ContDiffBump.apply,ContDiffBump.apply,show u-d-x = u-(x+d) by abel]
    unfold bump
    split <;> rfl
  have e : (∫ u, bump x r u) = ∫ u, bump (x+d) r u := by
    conv_lhs => rw [← integral_sub_right_eq_self (μ:=volume) _ d]
    simp only [h]
  ext u
  rw [tr_eq,atom_eq,atom_eq,ContDiffBump.normed_def,ContDiffBump.normed_def,e,h]

def atomWord (r : ℝ) (x : Points n) (i : Fin n) : Letter T.labels :=
  (v i,atom (x i) r)

def evalAt (r : ℝ) (x : Points n) :=
  A.fields.vacuumExpectation v (fun i => atom (x i) r)

theorem atoms_edge (a b : Fin n → ℝ) (x : Points n) (r s t : ℝ) :
    edgeValue P v a b (pointTest P v x r) s t =
      evalAt (A:=A) v r (x+offset a b s t) := by
  obtain ⟨f,hf,eq⟩ := P.tensor n v (fun i => atom ((x+offset a b s t) i) r)
  have e : SchwartzMap.compSubConstCLM ℂ (offset a b s t) (pointTest P v x r) = f := by
    ext u
    rw [SchwartzMap.compSubConstCLM_apply,pointTest_eq,hf]
    unfold Hierarchy.tensorTest
    refine Finset.prod_congr rfl fun i _ => ?_
    change atom (x i) r (u i-offset a b s t i) = atom (x i+offset a b s t i) r (u i)
    rw [← atom_move (A:=A),tr_eq]
  rw [edgeValue,e]
  exact eq

def together (d : Spacetime) : Points n := WithLp.toLp 2 fun _ => d

include P in
theorem eval_invariant (x : Points n) (r : ℝ) (d : Spacetime) :
    evalAt (A:=A) v r (x+together d) = evalAt (A:=A) v r x := by
  let w := List.ofFn (atomWord v r x)
  have h : List.ofFn (atomWord v r (x+together d)) = w.map (moved A d) := by
    unfold w
    rw [List.map_ofFn]
    congr 1
    funext i
    change (v i,atom (x i+d) r) = (v i,tr A d (atom (x i) r))
    rw [atom_move]
  have vac : A.translations.operator d A.fields.vacuum.val = A.fields.vacuum.val := by
    simpa [FieldSystem.vector] using (move_word P [] d).symm
  have e := (LinearMap.norm_map_iff_inner_map_map
    (A.translations.operator d)).mp (A.translations.unitary d)
      A.fields.vacuum.val (A.fields.vector w).val
  rw [vac] at e
  change inner ℂ A.fields.vacuum.val (A.fields.vector (List.ofFn (atomWord v r (x+together d)))).val =
    inner ℂ A.fields.vacuum.val (A.fields.vector w).val
  rw [h,move_word P]
  exact e

def raise (h : Fin n → ℝ) (c : ℝ) (i : Fin n) := h i+c

theorem raise_strict {h : Fin n → ℝ} (hh : StrictMono h) (c : ℝ) :
    StrictMono (raise h c) := fun _ _ ij => add_lt_add_left (hh ij) c

theorem delay_apply (e : Fin n → ℝ) (d : ℝ) (i : Fin n) :
    delay e d i = clock (e i*d) := by
  ext j
  simp [delay,carry,clock]

theorem clock_add (s t : ℝ) : clock (s+t) = clock s + clock t := by
  ext i
  simp [clock]
  split <;> simp

theorem offset_raise (h : Fin n → ℝ) (c s t : ℝ) :
    offset 0 (raise h c) s t = offset 0 h s t + together (clock (c*(-t))) := by
  apply PiLp.ext
  intro i
  simp only [offset,PiLp.add_apply,delay_apply,raise,add_mul,clock_add,together,
    add_assoc]

theorem one_lift {h : Fin n → ℝ} (hh : StrictMono h) (f : JointTest n) :
    Wave.Lift (edgeValue P v 0 h f) (insideValue P v h f) := by
  have z : Monotone (0 : Fin n → ℝ) := monotone_const
  simpa only [zero_add] using profile_lift P v z hh.monotone (by rwa [zero_add]) f

theorem center_invariant {h : Fin n → ℝ} (hh : StrictMono h) (x : Points n)
    (c : ℝ) (d : Spacetime) :
    center P v (raise h c) (x+together d) = center P v h x := by
  have h' := raise_strict hh c
  have e (r : ℝ) :
      insideValue P v (raise h c) (pointTest P v (x+together d) r) =
      insideValue P v h (pointTest P v x r) := by
    apply (one_lift P v h' _).unique (one_lift P v hh _)
    intro s t
    rw [atoms_edge,atoms_edge,offset_raise]
    have eq : x+together d+(offset 0 h s t+together (clock (c*(-t)))) =
        x+offset 0 h s t+together (d+clock (c*(-t))) := by
      have u : together (n:=n) (d+clock (c*(-t))) = together d + together (clock (c*(-t))) := rfl
      rw [u]
      abel
    rw [eq]
    exact eval_invariant P v _ _ _
  exact tendsto_nhds_unique ((point_limit P v _ h').congr' (Eventually.of_forall e))
    (point_limit P v x hh)

end YMMassGap.Shift.OpenAI.TubeWave

#print axioms YMMassGap.Shift.OpenAI.TubeWave.center_invariant
