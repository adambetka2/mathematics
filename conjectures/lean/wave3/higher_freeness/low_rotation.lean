module
public import wave3.higher_freeness.low_defs
@[expose] public section
noncomputable section
namespace Wave3.HigherFreeness.Low
open Certifier Seven Complex Matrix
open scoped ComplexConjugate
variable {n : ℕ}

theorem value_mul (a b : G) : val (prod a b) = val a * val b := by
  simp [prod,val]
  linear_combination -(a.2 : ℂ) * b.2 * Complex.I_sq

theorem value_i (n : ℕ) : val (ipow n) = I^n := by
  induction n with
  | zero => simp [ipow,val]
  | succ n ih => rw [ipow,value_mul,ih,pow_succ]; simp [val]

def component (D : Data n) (i : Fin n) (l : Fin 7) :=
  wave (val (D.amp i l)) ((D.freq i).1,(D.freq i).2+ell l)

def row (D : Data n) (i : Fin n) (z : ℝ × ℝ) := ∑ l, component D i l z
theorem row_ok (D : Data n) (i : Fin n) : SmoothRow (row D i) :=
  SmoothRow.sum _ (fun _ => wave_ok ..)

def A (D : Data n) (x y : ℝ) := Matrix.of fun i j =>
  jet (row D i) (D.ord j).1 (D.ord j).2 x y

theorem actual (D : Data n) (i j : Fin n) (x y : ℝ) :
    A D x y i j = (phase (angle (D.freq i) x y) * signal (term D i j) y).re := by
  unfold A row
  rw [Matrix.of_apply,jet_sum (component D i) (fun _ => wave_ok ..)]
  unfold signal
  rw [Finset.mul_sum,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro l _
  unfold component wave
  rw [jet_phase (trigC_smooth _),trigC_iter]
  have e : angle (D.freq i) x y + (ell l:ℝ)*y =
      ((D.freq i).1:ℝ)*x + (↑((D.freq i).2+ell l):ℝ)*y := by
    unfold angle
    push_cast
    ring
  simp only [term,value_mul,value_i,trigC,← e,Seven.phase_add]
  have em (z : ℤ) : val (z,0) = (z:ℂ) := by simp [val]
  rw [em]
  set z := (D.freq i).2 + ell l
  simp only [mon, Int.cast_mul,Int.cast_pow]
  generalize val (D.amp i l) = c
  generalize phase (angle (D.freq i) x y) = p
  generalize phase (ell l * y) = r
  generalize I ^ ((D.ord j).1 + (D.ord j).2) = w
  simp only [← Complex.ofReal_intCast,← Complex.ofReal_pow,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem cleared (D : Data n) (i j : Fin n) (y : ℝ) :
    matrix (phase y) (raw D) i j =
      (phase y^3*2) * ((signal (term D i j) y).re : ℂ) := by
  change ev (phase y) (raw D i j) = _
  unfold raw
  rw [ev_ofFn]
  have c (z w : G) : val (z.1+w.1,z.2-w.2) = val z + conj (val w) := by
    simp [val]; ring
  simp only [c,mul_add,Finset.sum_add_distrib,shifted,shifted_rev]
  rw [← mul_add,Complex.add_conj]
  push_cast
  ring

def Paired (D : Data n) : Prop :=
  ∀ i, D.freq i = (0,0) ∨ ∃ h : Fin n, D.freq h = D.freq i ∧
    ∃ c : Fin 2, ∀ l, D.amp h l = prod (0,if c.val = 0 then -1 else 1) (D.amp i l)

theorem rotated (D : Data n) (hp : Paired D) (x y : ℝ) (i : Fin n) :
    ∃ w : Fin n → ℝ, ∀ j, w ⬝ᵥ (fun l => A D x y l j) = (signal (term D i j) y).re := by
  rcases hp i with h|⟨l,hl,c,hc⟩
  · exact ⟨Pi.single i 1, fun j => by simp [single_dotProduct,actual,h,angle,phase]⟩
  let z := angle (D.freq i) x y
  let b : ℤ := if c.val = 0 then -1 else 1
  have hb : (b:ℝ)^2 = 1 := by unfold b; split <;> norm_num
  have he (j) : signal (term D l j) y = val (0,b) * signal (term D i j) y := by
    unfold signal
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [term,hl,hc,value_mul,b]
    ring
  refine ⟨Pi.single i (Real.cos z) + Pi.single l (-(b:ℝ) * Real.sin z),fun j => ?_⟩
  rw [add_dotProduct,single_dotProduct,single_dotProduct,actual,actual,hl,he]
  change Real.cos z * (phase z * _).re + _ * (phase z * _).re = _
  generalize signal (term D i j) y = a
  simp [phase,val,Complex.mul_re,Complex.mul_im]
  linear_combination a.re * Real.cos_sq_add_sin_sq z +
    (Real.sin z * (Real.cos z*a.im + Real.sin z*a.re)) * hb

theorem nonsingular (D : Data n) (hp : Paired D)
    (hd : ∀ u : ℂ, ‖u‖ = 1 → (matrix u (raw D)).det ≠ 0) (x y : ℝ) :
    (A D x y).det ≠ 0 := by
  choose w hw using rotated D hp x y
  let B := Matrix.of w
  have he : matrix (phase y) (raw D) =
      (phase y ^ 3 * 2) • ofRealHom.mapMatrix (B * A D x y) := by
    ext i j : 1
    rw [cleared,Matrix.smul_apply,smul_eq_mul]
    exact congrArg (fun r : ℝ => phase y ^ 3 * 2 * (r:ℂ)) (hw i j).symm
  intro h
  have hn := hd (phase y) (Complex.norm_exp_ofReal_mul_I y)
  rw [he,Matrix.det_smul,← RingHom.map_det,Matrix.det_mul,h,mul_zero,map_zero,mul_zero] at hn
  exact hn rfl

def Complete (k : ℕ) (D : Data n) : Prop :=
  (∀ i, 1 ≤ (D.ord i).1 + (D.ord i).2 ∧ (D.ord i).1 + (D.ord i).2 ≤ k) ∧
  (∀ i j, D.ord i = D.ord j → i = j) ∧
  ∀ a b : Fin (k+1), 1 ≤ a.val+b.val → a.val+b.val ≤ k → ∃ j, D.ord j = (a.val,b.val)

theorem realize (k : ℕ) (D : Data n) (hc : n = dimension k) (ho : Complete k D)
    (hp : Paired D) (hd : ∀ u : ℂ, ‖u‖ = 1 → (matrix u (raw D)).det ≠ 0) :
    ExistsFree k := by
  let f : Fin n → Orders k := fun i => ⟨D.ord i,ho.1 i⟩
  have hf : Function.Bijective f := by
    refine ⟨fun i j he => ho.2.1 i j (congrArg Subtype.val he),?_⟩
    rintro ⟨⟨a,b⟩,ha,hb⟩
    change 1 ≤ a+b at ha
    change a+b ≤ k at hb
    obtain ⟨j,hj⟩ := ho.2.2 ⟨a,by omega⟩ ⟨b,by omega⟩ ha hb
    exact ⟨j,Subtype.ext hj⟩
  exact existsFree_of_matrix (by rw [Fintype.card_fin,hc]) (Equiv.ofBijective f hf)
    (row D) (row_ok D) (nonsingular D hp hd)
end Wave3.HigherFreeness.Low
