module

public import MassGap.Lattice.Wilson4D

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open YMMassGap MeasureTheory Filter Topology Set
namespace Gromov.Quantum.ThermalScale

open YMMassGap.SU2

theorem trace_one {x : SU2} (hx : normTrace x = 1) : x = 1 := by
  have hn := x.2
  change x.val 0 = 1 at hx
  rw [hx] at hn
  apply Subtype.ext
  funext i
  change x.val i = qone i
  fin_cases i
  · exact hx
  all_goals simp only [qone]; nlinarith! [sq_nonneg (x.val 1), sq_nonneg (x.val 2),
    sq_nonneg (x.val 3)]

theorem flat_traces {a b : SU2} (comm : a*b = b*a)
    (ha : normTrace a = 0) (hb : normTrace b = 0)
    (hab : normTrace (a*b) = 0) : False := by
  change a.val 0 = 0 at ha
  change b.val 0 = 0 at hb
  have anti : a*b = negOne * (b*a) := by
    apply Subtype.ext
    funext i
    rw [negOne_mul_coord]
    fin_cases i
    · change normTrace (a*b) = -normTrace (b*a)
      rw [← comm, hab, neg_zero]
    all_goals
      rw [show (a*b).val = qmul a.val b.val from rfl, show (b*a).val = qmul b.val a.val from rfl]
      simp [qmul, ha, hb]
      ring
  rw [comm, ← one_mul (b*a)] at anti
  have h : (1:SU2) = negOne := mul_right_cancel (by simpa using anti : 1*(b*a) = negOne*(b*a))
  have no := congrArg normTrace h
  norm_num [normTrace, negOne, show (1:SU2).val = qone from rfl, qone] at no

variable {n : ℕ}

abbrev Vertex (n : ℕ) := Fin 3 → ZMod n
abbrev Edge (n : ℕ) := Vertex n × Fin 3
abbrev Space (n : ℕ) := Edge n → SU2
abbrev Gauge (n : ℕ) := Vertex n → SU2

def axis (i : Fin 3) : Vertex n := fun j => if i = j then 1 else 0
def move (p : Vertex n) (i : Fin 3) := p + axis i

def advance (x : Space n) (i : Fin 3) (v : Vertex n × SU2) :=
  (move v.1 i, v.2 * x (v.1,i))

def path (x : Space n) (i : Fin 3) (p : Vertex n) : ℕ → SU2
  | 0 => 1
  | k+1 => path x i p k * x (p + k • axis i,i)

def loop (x : Space n) (i : Fin 3) := path x i 0 n

theorem advance_iterate (x : Space n) (i : Fin 3) (p : Vertex n) (a : SU2) (k : ℕ) :
    (advance x i)^[k] (p,a) = (p+k • axis i, a*path x i p k) := by
  induction k with
  | zero => simp [path]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, path, succ_nsmul, ← add_assoc]
    simp [advance, move, mul_assoc]

theorem circuit (x : Space n) (i : Fin 3) (a : SU2) :
    (advance x i)^[n] (0,a) = (0,a*loop x i) := by
  have endpt : n • (axis i : Vertex n) = 0 := by
    ext j
    simp [Pi.smul_apply, nsmul_eq_mul]
  rw [advance_iterate, endpt, add_zero, loop]

def Flat (x : Space n) := ∀ p i j,
  x (p,i) * x (move p i,j) = x (p,j) * x (move p j,i)

theorem flat_loop {x : Space n} (hx : Flat x) (i j : Fin 3) :
    loop x i * loop x j = loop x j * loop x i := by
  have comm : Function.Commute (advance x j) (advance x i) := by
    rintro ⟨p,a⟩
    simp only [advance, Prod.mk.injEq, mul_assoc, hx p i j]
    exact ⟨by simp [move, add_right_comm], trivial⟩
  have h := comm.iterate_iterate n n (0,1)
  simp only [circuit, one_mul, Prod.mk.injEq, true_and] at h
  exact h

def Rel (x y : Space n) := ∃ g : Gauge n, ∀ p i,
  x (p,i) * g (move p i) = g p * y (p,i)

theorem rel_trans {x y z : Space n} (h : Rel x y) (l : Rel y z) : Rel x z := by
  obtain ⟨g,hg⟩ := h
  obtain ⟨f,hf⟩ := l
  refine ⟨fun p => g p * f p, fun p i => ?_⟩
  rw [← mul_assoc, hg, mul_assoc, hf, ← mul_assoc]

theorem rel_loops {x y : Space n} (h : Rel x y) :
    ∃ a : SU2, ∀ i, loop x i = a * loop y i * a⁻¹ := by
  obtain ⟨g,hg⟩ := h
  refine ⟨g 0, fun i => ?_⟩
  have step (k : ℕ) : path x i 0 k * g (k • axis i) = g 0 * path y i 0 k := by
    induction k with
    | zero => simp [path]
    | succ k ih =>
      rw [path,path, zero_add, succ_nsmul, mul_assoc]
      rw [show k • (axis i : Vertex n) + axis i = move (k • axis i) i from rfl, hg,
        ← mul_assoc, ih, mul_assoc]
  have endpt : n • (axis i : Vertex n) = 0 := by
    ext j
    simp [Pi.smul_apply, nsmul_eq_mul]
  have eq := step n
  rw [endpt] at eq
  exact eq_mul_inv_iff_mul_eq.mpr eq

def sign (a : Fin 3) (e : Edge n) : SU2 :=
  if e.2 = a ∧ e.1 a = 0 then negOne else 1

def twist (a : Fin 3) (x : Space n) : Space n := fun e => sign a e * x e

theorem sign_comm (a : Fin 3) (e : Edge n) (x : SU2) : sign a e * x = x * sign a e := by
  unfold sign
  split
  · exact negOne_mul_comm _
  · simp

theorem sign_pair (a : Fin 3) (p : Vertex n) (i j : Fin 3) :
    sign a (p,i) * sign a (move p i,j) = sign a (p,j) * sign a (move p j,i) := by
  by_cases same : i = j
  · rw [same]
  by_cases h : i = a
  · have hj : j ≠ a := fun hj => same (h.trans hj.symm)
    simp [sign,move,axis,h,hj]
  by_cases hj : j = a
  · simp [sign,move,axis,h,hj]
  simp [sign,h,hj]

theorem twist_cont (a : Fin 3) : Continuous (twist (n := n) a) := by
  apply continuous_pi
  intro e
  exact continuous_const.mul (continuous_apply e)

theorem twist_loop [NeZero n] (a i : Fin 3) (x : Space n) :
    loop (twist a x) i = (if i = a then negOne else 1) * loop x i := by
  have main (r : ℕ) (hr : r+1 ≤ n) :
      path (twist a x) i 0 (r+1) = (if i = a then negOne else 1) * path x i 0 (r+1) := by
    induction r with
    | zero => simp [path, twist, sign]
    | succ r ih =>
      have hs : sign (n := n) a (0 + (r+1) • axis i,i) = 1 := by
        by_cases h : i = a
        · have hv : ((↑(r+1 : ℕ)) : ZMod n) ≠ 0 := by
            rw [Ne, ZMod.natCast_eq_zero_iff]
            exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
          simp [sign,h,axis,nsmul_eq_mul, show (r:ZMod n)+1 ≠ 0 by simpa using hv]
        simp [sign,h]
      conv_rhs => rw [path]
      rw [path,ih (by omega),twist_apply_aux a x _ hs, mul_assoc]
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  unfold loop
  have h := main r (by omega)
  rw [show r+1 = n by omega] at h
  exact h
where
  twist_apply_aux (a : Fin 3) (x : Space n) (e) (h : sign a e = 1) :
      twist a x e = x e := by rw [twist, h, one_mul]

theorem rel_data {x y : Space n} (h : Rel x y) :
    normTrace (loop x 0) = normTrace (loop y 0) ∧
    normTrace (loop x 1) = normTrace (loop y 1) ∧
    normTrace (loop x 0 * loop x 1) = normTrace (loop y 0 * loop y 1) := by
  obtain ⟨a,ha⟩ := rel_loops h
  rw [ha 0, ha 1, normTrace_conj, normTrace_conj,
    show a * loop y 0 * a⁻¹ * (a * loop y 1 * a⁻¹) = a * (loop y 0 * loop y 1) * a⁻¹ by group,
    normTrace_conj]
  exact ⟨rfl,rfl,rfl⟩

theorem incompatible [NeZero n] {x : Space n} (h : Flat x)
    (h₀ : Rel (twist 0 x) x) (h₁ : Rel (twist 1 x) x) : False := by
  obtain ⟨e,_,v⟩ := rel_data h₀
  have f := (rel_data h₁).2.1
  rw [twist_loop,ite_eq_left rfl,normTrace_negOne_mul] at e f
  rw [twist_loop,twist_loop,ite_eq_left rfl,ite_eq_right (by decide : (1:Fin 3) ≠ 0),
    one_mul,mul_assoc,normTrace_negOne_mul] at v
  exact flat_traces (flat_loop h 0 1) (by linarith) (by linarith) (by linarith)

theorem rel_reverse {x y : Space n} (h : Rel x y) : Rel y x := by
  obtain ⟨g,hg⟩ := h
  refine ⟨fun p => (g p)⁻¹, fun p i => ?_⟩
  dsimp only
  apply mul_left_cancel (a := g p)
  rw [← mul_assoc, ← hg, mul_inv_cancel_right, mul_inv_cancel_left]

def face (a b : SU2) := 1 - normTrace (a * b⁻¹)

theorem face_nonneg (a b : SU2) : 0 ≤ face a b :=
  sub_nonneg.mpr (le_trans (le_abs_self _) (abs_normTrace_le_one _))

theorem face_zero {a b : SU2} (h : face a b = 0) : a = b :=
  mul_inv_eq_one.mp (trace_one (sub_eq_zero.mp h).symm)

theorem face_l (g a b : SU2) : face (g*a) (g*b) = face a b := by
  rw [face,face,mul_inv_rev,← mul_assoc, mul_assoc g, normTrace_conj]

variable [NeZero n]

def spatial (x : Space n) : ℝ :=
  (∑ p : Vertex n, ∑ i : Fin 3, ∑ j : Fin 3,
    face (x (p,i) * x (move p i,j)) (x (p,j) * x (move p j,i)))/4

def temporal (x y : Space n) (g : Gauge n) : ℝ :=
  ∑ p : Vertex n, ∑ i : Fin 3, face (x (p,i) * g (move p i)) (g p * y (p,i))

def step (x y : Space n) (g : Gauge n) := spatial x + temporal x y g + spatial y

theorem spatial_nonneg (x : Space n) : 0 ≤ spatial x := by
  exact div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => face_nonneg _ _) (by norm_num)

theorem temporal_nonneg (x y : Space n) (g : Gauge n) : 0 ≤ temporal x y g :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => face_nonneg _ _

theorem step_nonneg (x y : Space n) (g : Gauge n) : 0 ≤ step x y g :=
  add_nonneg (add_nonneg (spatial_nonneg _) (temporal_nonneg _ _ _)) (spatial_nonneg _)

theorem step_zero {x y : Space n} {g : Gauge n} (h : step x y g = 0) :
    Flat x ∧ Rel x y := by
  unfold step at h
  have t : temporal x y g = 0 := by
    linarith only [h,spatial_nonneg x,spatial_nonneg y,temporal_nonneg x y g]
  have s : spatial x = 0 := by linarith only [h,t,spatial_nonneg x,spatial_nonneg y]
  simp only [spatial,div_eq_zero_iff,OfNat.ofNat_ne_zero,or_false] at s
  rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => face_nonneg _ _] at s
  unfold temporal at t
  rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => face_nonneg _ _] at t
  refine ⟨fun p i j => face_zero ?_, g, fun p i => face_zero ?_⟩
  · have hs := s p (Finset.mem_univ _)
    rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => face_nonneg _ _] at hs
    have hs' := hs i (Finset.mem_univ _)
    rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ => face_nonneg _ _] at hs'
    exact hs' j (Finset.mem_univ _)
  · have ht := t p (Finset.mem_univ _)
    rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ => face_nonneg _ _] at ht
    exact ht i (Finset.mem_univ _)

theorem step_cont : Continuous (fun p : Space n × Space n × Gauge n => step p.1 p.2.1 p.2.2) := by
  unfold step spatial temporal face
  have hc := SU2.continuous_normTrace
  fun_prop

theorem step_identity : step (1 : Space n) 1 1 = 0 := by
  simp [step,spatial,temporal,face,normTrace_one]

theorem spatial_twist (a : Fin 3) (x : Space n) : spatial (twist a x) = spatial x := by
  have pair (i j : Edge n) : twist a x i * twist a x j =
      (sign a i * sign a j) * (x i * x j) := by
    unfold twist
    rw [mul_assoc, ← mul_assoc (x i), ← sign_comm, mul_assoc (sign a j), mul_assoc]
  unfold spatial
  congr 1
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => ?_
  rw [pair,pair,sign_pair a p i j,face_l]

theorem step_twist (a : Fin 3) (x y : Space n) (g : Gauge n) :
    step (twist a x) (twist a y) g = step x y g := by
  have ht : temporal (twist a x) (twist a y) g = temporal x y g := by
    unfold temporal
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun i _ => ?_
    unfold twist
    rw [mul_assoc, ← mul_assoc (g p), ← sign_comm, mul_assoc (sign a _), face_l]
  rw [step, step, spatial_twist, spatial_twist, ht]

end Gromov.Quantum.ThermalScale
