module

public import ym_mass_gap.holonomy.net
public import ym_mass_gap.holonomy.squares

/-! A bounded action change into any prescribed plaquette trace interval. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
open Real YMMassGap.SU2 Finset
namespace YMMassGap.Holonomy

theorem soft_loop {a b : ℝ} (r s u : Frame)
    (soft : ∀ i, Soft a b (r i) (s i))
    (thin : ∀ (i j : Fin 4), i ≠ j → (r i = 1 ∧ s i = 1) ∨ (r j = 1 ∧ s j = 1)) :
    normTrace (loop u) - 3/10 ≤ a*normTrace (loop (r*u))+b*normTrace (loop (s*u)) := by
  by_cases h : r 0 = 1 ∧ s 0 = 1
  case neg =>
    obtain ⟨r1,s1⟩ := (thin 0 1 (by decide)).resolve_left h
    obtain ⟨r2,s2⟩ := (thin 0 2 (by decide)).resolve_left h
    obtain ⟨r3,s3⟩ := (thin 0 3 (by decide)).resolve_left h
    simpa [loop,r1,r2,r3,s1,s2,s3,mul_assoc] using soft 0 (loop u)
  obtain ⟨r0,s0⟩ := h
  by_cases h : r 1 = 1 ∧ s 1 = 1
  case neg =>
    obtain ⟨r2,s2⟩ := (thin 1 2 (by decide)).resolve_left h
    obtain ⟨r3,s3⟩ := (thin 1 3 (by decide)).resolve_left h
    simp only [loop,Pi.mul_apply,r0,r2,r3,s0,s2,s3,one_mul,mul_assoc]
    rw [normTrace_mul_comm (u 0),normTrace_mul_comm (u 0),normTrace_mul_comm (u 0)]
    simpa only [mul_assoc] using soft 1 (u 1 * (u 2)⁻¹ * (u 3)⁻¹ * u 0)
  obtain ⟨r1,s1⟩ := h
  by_cases h : r 2 = 1 ∧ s 2 = 1
  case neg =>
    obtain ⟨r3,s3⟩ := (thin 2 3 (by decide)).resolve_left h
    simp only [loop,Pi.mul_apply,r0,r1,r3,s0,s1,s3,one_mul,mul_inv_rev,← mul_assoc]
    let w := u 0 * u 1 * (u 2)⁻¹
    change normTrace (w * (u 3)⁻¹) - _ ≤
      a*normTrace (w*(r 2)⁻¹*(u 3)⁻¹)+b*normTrace (w*(s 2)⁻¹*(u 3)⁻¹)
    rw [mul_assoc w,mul_assoc w,normTrace_mul_comm w,normTrace_mul_comm w,normTrace_mul_comm w]
    simpa only [mul_assoc] using (soft 2).inv ((u 3)⁻¹*w)
  obtain ⟨r2,s2⟩ := h
  simp only [loop,Pi.mul_apply,r0,r1,r2,s0,s1,s2,one_mul,mul_inv_rev,← mul_assoc]
  rw [normTrace_mul_comm _ (r 3)⁻¹,normTrace_mul_comm _ (s 3)⁻¹]
  exact (soft 3).inv (loop u)

variable {L T : ℕ} [NeZero L] [NeZero T]

def frame (U : Config4 L T) (f : Face4 L T) : Frame :=
  ![U (f.1,f.2.1), U (stepSite4 f.1 f.2.1,f.2.2), U (stepSite4 f.1 f.2.2,f.2.1), U (f.1,f.2.2)]

def readFace (U : Config4 L T) (f : Face4 L T) :=
  normTrace (plaquetteHol4 U f.1 f.2.1 f.2.2)

theorem read_loop (A U : Config4 L T) (f : Face4 L T) :
    readFace (A*U) f = normTrace (loop (frame A f * frame U f)) := rfl

def paint (x : Site4 L T) (r : Frame) : Config4 L T := fun e =>
  if e = (x,0) then r 0 else
  if e = (stepSite4 x 0,1) then r 1 else
  if e = (stepSite4 x 1,0) then r 2 else
  if e = (x,1) then r 3 else 1

theorem paint_center (hL : 3 ≤ L) (hT : 2 ≤ T) (x : Site4 L T) (r : Frame) :
    frame (paint x r) (center x) = r := by
  have n0 := stepSite4_ne_self (show 2 ≤ L by omega) hT x 0
  have n1 := stepSite4_ne_self (show 2 ≤ L by omega) hT x 1
  funext i; fin_cases i <;> simp [center,frame,paint,n0,n1,Ne.symm n0,Ne.symm n1]

theorem paint_outside (r : Frame) {x : Site4 L T} {e : Link4 L T} (he : e ∉ boundary x) :
    paint x r e = 1 := by
  simp [boundary,plaqLinks4] at he
  simp [paint,he]

theorem read_outside (r : Frame) (U : Config4 L T) {x : Site4 L T}
    {f : Face4 L T} (hp : f.2 ∈ plaqPairs4) (ho : f ∉ patch x) :
    readFace (paint x r*U) f = readFace U f := by
  apply congrArg normTrace
  exact plaquetteHol4_congr_plaqLinks4 fun e he => by
    rw [Pi.mul_apply,paint_outside r (patch_off hp ho e he),one_mul]

theorem paint_soft {a b : ℝ} {r s : Frame} (hab : a+b=1)
    (soft : ∀ i, Soft a b (r i) (s i)) (x : Site4 L T) (e : Link4 L T) :
    Soft a b (paint x r e) (paint x s e) := by
  unfold paint
  split_ifs
  · exact soft 0
  · exact soft 1
  · exact soft 2
  · exact soft 3
  · intro g; rw [one_mul,← add_mul,hab]; linarith


theorem soft_outer (hL : 3 ≤ L) (hT : 2 ≤ T) {a b : ℝ} {r s : Frame}
    (hab : a+b=1) (soft : ∀ i, Soft a b (r i) (s i))
    (x : Site4 L T) (U : Config4 L T) {f : Face4 L T} (hf : f ∈ ringFaces x) :
    readFace U f - 3/10 ≤ a*readFace (paint x r*U) f + b*readFace (paint x s*U) f := by
  have hp := (mem_product.mp (patch_subset x (mem_insert_of_mem hf))).2
  obtain ⟨e,_,he⟩ := mem_biUnion.mp hf
  have hs := other_square hL hT x f.1 (mem_filter.mp hp).2 (mem_erase.mp he).1
  let edge : Fin 4 → Link4 L T :=
    ![(f.1,f.2.1),(stepSite4 f.1 f.2.1,f.2.2),(stepSite4 f.1 f.2.2,f.2.1),(f.1,f.2.2)]
  have check (i j : Fin 4) (ne : i ≠ j) : edge i ∉ boundary x ∨ edge j ∉ boundary x := by
    unfold Sparse at hs
    fin_cases i <;> fin_cases j <;> simp [edge] at ne ⊢ <;> tauto
  rw [read_loop,read_loop]
  refine soft_loop _ _ (frame U f) ?_ ?_
  · intro i; fin_cases i <;> exact paint_soft hab soft _ _
  · intro i j ne
    have hh (t : Fin 4) (ho : edge t ∉ boundary x) :
        frame (paint x r) f t = 1 ∧ frame (paint x s) f t = 1 := by
      have c := And.intro (paint_outside r ho) (paint_outside s ho)
      fin_cases t <;> exact c
    exact (check i j ne).imp (hh _) (hh _)

theorem price (hL : 3 ≤ L) (hT : 2 ≤ T) {a b : ℝ} {r s : Frame}
    (pa : 0 ≤ a) (pb : 0 ≤ b) (hab : a+b=1) (soft : ∀ i, Soft a b (r i) (s i))
    (x : Site4 L T) (U : Config4 L T) :
    wilsonAction4 1 U - 8 ≤
      a*wilsonAction4 1 (paint x r*U) + b*wilsonAction4 1 (paint x s*U) := by
  let loss (f : Face4 L T) := readFace U f -
    (a*readFace (paint x r*U) f + b*readFace (paint x s*U) f)
  have hc : loss (center x) ≤ 2 := by
    have le (V : Config4 L T) : |readFace V (center x)| ≤ 1 := abs_normTrace_le_one _
    unfold loss
    linarith only [hab,(abs_le.mp (le U)).2,
      mul_le_mul_of_nonneg_left (abs_le.mp (le (paint x r*U))).1 pa,
      mul_le_mul_of_nonneg_left (abs_le.mp (le (paint x s*U))).1 pb]
  have lr : ∑ f ∈ ringFaces x, loss f ≤ 6 := by
    calc
      _ ≤ ∑ _f ∈ ringFaces x, (3/10:ℝ) := sum_le_sum fun f hf => by
        unfold loss
        linarith only [soft_outer hL hT hab soft x U hf]
      _ ≤ 6 := by
        rw [sum_const,nsmul_eq_mul]
        have h : ((ringFaces x).card:ℝ) ≤ 20 := by exact_mod_cast ring_card x
        linarith
  have nc : center x ∉ ringFaces x := by simp [ringFaces]
  have total : ∑ f ∈ (univ : Finset (Site4 L T)) ×ˢ plaqPairs4, loss f ≤ 8 := by
    rw [← sum_subset (patch_subset x) (f:=loss) (fun f hf ho => by
      have hp := (mem_product.mp hf).2
      unfold loss
      rw [read_outside r U hp ho,read_outside s U hp ho,← add_mul,hab,one_mul,sub_self]),
      patch,sum_insert nc]
    linarith only [hc,lr]
  simp only [loss,sum_product,readFace,sum_sub_distrib,sum_add_distrib,← mul_sum] at total
  simp only [wilsonAction4,one_mul]
  linarith only [total]

theorem Menu.change {ε : ℝ} {B : Finset Frame} (m : Menu ε B)
    (hL : 3 ≤ L) (hT : 2 ≤ T) (x : Site4 L T) (U : Config4 L T) (y : SU2) :
    ∃ r ∈ B, |readFace (paint x r*U) (center x)-normTrace y| < ε ∧
        wilsonAction4 1 U - 8 ≤ wilsonAction4 1 (paint x r*U) := by
  obtain ⟨r,hr,s,hs,a,b,pa,pb,hab,er,es,soft⟩ := m (frame U (center x)) y
  have c := price hL hT pa pb hab soft x U
  rcases le_total (wilsonAction4 1 (paint x r*U)) (wilsonAction4 1 (paint x s*U)) with e|e
  · refine ⟨s,hs,by rw [read_loop,paint_center hL hT]; exact es,c.trans ?_⟩
    exact (add_le_add_left (mul_le_mul_of_nonneg_left e pa) _).trans_eq
      (by rw [← add_mul,hab,one_mul])
  · refine ⟨r,hr,by rw [read_loop,paint_center hL hT]; exact er,c.trans ?_⟩
    exact (add_le_add_right (mul_le_mul_of_nonneg_left e pb) _).trans_eq
      (by rw [← add_mul,hab,one_mul])

end YMMassGap.Holonomy
