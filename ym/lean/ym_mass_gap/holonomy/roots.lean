module

public import ym_mass_gap.lattice.wilson4_d

/-! Two ways of distributing a prescribed holonomy over the four edges.
The weighted sum of their quaternions is real, including at the cut locus. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
open Real YMMassGap.SU2
namespace YMMassGap.Holonomy

def opp (z : SU2) : SU2 :=
  ⟨fun i => -z.1 i, by simp only [neg_sq]; exact z.2⟩

theorem opp_sq (z : SU2) : opp z * opp z = z * z := by
  apply Subtype.ext; funext i
  change qmul (fun j => -z.1 j) (fun j => -z.1 j) i = qmul z.1 z.1 i
  fin_cases i <;> simp [qmul]

theorem half (z : SU2) :
    ∃ (r : SU2) (a : ℝ), 0 ≤ a ∧ a^2 = 2+2*z.1 0 ∧ r*r = z ∧
      ∀ i, a*r.1 i = qone i + z.1 i := by
  have b := (abs_le.mp (abs_normTrace_le_one z)).1
  change -1 ≤ z.1 0 at b
  have hz := z.2
  rcases b.eq_or_lt with he|hg
  · have z1 : z.1 1 = 0 := by nlinarith [sq_nonneg (z.1 2),sq_nonneg (z.1 3)]
    have z2 : z.1 2 = 0 := by nlinarith [sq_nonneg (z.1 3)]
    have z3 : z.1 3 = 0 := by nlinarith
    let r : SU2 := ⟨![0,1,0,0], by norm_num⟩
    refine ⟨r,0,le_rfl,by linarith,?_,?_⟩
    · apply Subtype.ext; funext i
      change qmul r.1 r.1 i = _
      fin_cases i <;> simp [qmul,r,← he,z1,z2,z3]
    · intro i; fin_cases i <;> simp [qone,← he,z1,z2,z3]
  let a := Real.sqrt (2+2*z.1 0)
  have pa : 0 < a := Real.sqrt_pos_of_pos (by linarith)
  have ha : a^2 = 2+2*z.1 0 := Real.sq_sqrt (by linarith)
  let r : SU2 := ⟨fun i => (qone i + z.1 i)/a, by
    simp only [qone,zero_add]
    field_simp
    linarith⟩
  refine ⟨r,a,pa.le,ha,?_,fun i => mul_div_cancel₀ _ pa.ne'⟩
  apply Subtype.ext; funext i
  change qmul r.1 r.1 i = _
  fin_cases i <;> simp [r,qmul,qone] <;> field_simp <;> rw [ha] <;> linarith

def Blend (a b : ℝ) (r s : SU2) : Prop :=
  ∀ g : SU2, a*normTrace (r*g) + b*normTrace (s*g) = 2*normTrace g

theorem fourth (y : SU2) :
    ∃ (r s : SU2) (a b : ℝ), 0 ≤ a ∧ 0 ≤ b ∧ 2 ≤ a+b ∧ (a+b)^2 ≤ 8 ∧
      (r*r)*(r*r) = y ∧ (s*s)*(s*s) = y ∧ Blend a b r s := by
  obtain ⟨z,_,_,_,hz,_⟩ := half y
  obtain ⟨r,a,pa,ha,er,hr⟩ := half z
  obtain ⟨s,b,pb,hb,es,hs⟩ := half (opp z)
  change b^2 = 2+2*(-z.1 0) at hb
  refine ⟨r,s,a,b,pa,pb,by nlinarith [mul_nonneg pa pb],by nlinarith [sq_nonneg (a-b)],
    by rw [er,hz], by rw [es,opp_sq,hz],?_⟩
  have c (i : Fin 4) : a*r.1 i + b*s.1 i = 2*qone i := by
    rw [hr,hs]; simp only [opp]; ring
  intro g
  change a*qmul r.1 g.1 0 + b*qmul s.1 g.1 0 = 2*g.1 0
  simp only [qmul]
  have c' (i : Fin 4) := congrArg (fun x => x * g.1 i) (c i)
  have c0 := c' 0; have c1 := c' 1; have c2 := c' 2; have c3 := c' 3
  simp only [qone] at c0 c1 c2 c3
  linarith only [c0,c1,c2,c3]


theorem Blend.conj {a b : ℝ} {r s : SU2} (h : Blend a b r s) (x : SU2) :
    Blend a b (x⁻¹*r*x) (x⁻¹*s*x) := by
  intro g
  have t (u : SU2) : normTrace (x⁻¹*u*x*g) = normTrace (u*(x*g*x⁻¹)) := by
    rw [← normTrace_conj x (x⁻¹*u*x*g)]
    congr 1; group
  rw [t, t, h, normTrace_conj]

theorem Blend.inv {a b : ℝ} {r s : SU2} (h : Blend a b r s) : Blend a b r⁻¹ s⁻¹ := by
  intro g
  have t (u : SU2) : normTrace (u⁻¹*g) = normTrace (u*g⁻¹) := by
    rw [← normTrace_inv (u⁻¹*g),mul_inv_rev,inv_inv,normTrace_mul_comm]
  rw [t, t, h, normTrace_inv]

abbrev Frame := Fin 4 → SU2

def loop (x : Frame) : SU2 := x 0 * x 1 * (x 2)⁻¹ * (x 3)⁻¹

def place (x : Frame) (r : SU2) : Frame :=
  let v := x 0 * x 1 * (x 2)⁻¹
  ![r, (x 0)⁻¹*r*x 0, (v⁻¹*r*v)⁻¹, ((loop x)⁻¹*r*loop x)⁻¹]

theorem loop_place (x : Frame) (r : SU2) :
    loop (place x r * x) = (r*r)*(r*r)*loop x := by
  simp [loop,place]
  group

theorem place_blend {a b : ℝ} {r s : SU2} (h : Blend a b r s) (x : Frame) (i : Fin 4) :
    Blend a b (place x r i) (place x s i) := by
  fin_cases i
  · exact h
  · exact h.conj (x 0)
  · exact (h.conj (x 0 * x 1 * (x 2)⁻¹)).inv
  · exact (h.conj (loop x)).inv

/-- Two local changes send the plaquette to exactly the same preassigned target. -/
theorem hit (x : Frame) (target : SU2) :
    ∃ (h k : Frame) (a b : ℝ), 0 ≤ a ∧ 0 ≤ b ∧ 2 ≤ a+b ∧ (a+b)^2 ≤ 8 ∧
      loop (h*x) = target ∧ loop (k*x) = target ∧ ∀ i, Blend a b (h i) (k i) := by
  obtain ⟨r,s,a,b,pa,pb,l,u,hr,hs,c⟩ := fourth (target * (loop x)⁻¹)
  exact ⟨place x r,place x s,a,b,pa,pb,l,u, by rw [loop_place,hr,inv_mul_cancel_right],
    by rw [loop_place,hs,inv_mul_cancel_right],place_blend c x⟩

end YMMassGap.Holonomy
