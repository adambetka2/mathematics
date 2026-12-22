module

public import MassGap.Bending.Shape

@[expose] public section
noncomputable section
set_option autoImplicit false
open Real
namespace YMMassGap.Bending.Strain

def tensor (A B C : ℝ) (d : Fin 3 → ℝ) (i j : Fin 3) : ℝ :=
  if i=j then A*(d i)^2+B*((∑ k, (d k)^2)-(d i)^2) else C*d i*d j

def Conserved (A B C : ℝ) : Prop :=
  ∀ (d : Fin 3 → ℝ) (j : Fin 3), ∑ i, d i*tensor A B C d i j = 0

def Traceless (A B C : ℝ) : Prop :=
  ∀ d : Fin 3 → ℝ, ∑ i, tensor A B C d i i = 0

theorem conservation (A B C : ℝ) : Conserved A B C ↔ A = 0 ∧ C = -B := by
  constructor
  · intro h
    have h₀ := h ![1,0,0] 0
    have h₁ := h ![1,1,0] 0
    norm_num [Fin.sum_univ_succ,tensor] at h₀ h₁
    exact ⟨h₀,by linarith⟩
  · rintro ⟨rfl,rfl⟩ d j
    fin_cases j <;> norm_num [Fin.sum_univ_succ,tensor] <;> ring

theorem obstruction {A B C : ℝ} (hc : Conserved A B C) (ht : Traceless A B C) :
    A = 0 ∧ B = 0 ∧ C = 0 := by
  obtain ⟨rfl,rfl⟩ := (conservation _ _ _).mp hc
  have hh := ht ![1,0,0]
  norm_num [Fin.sum_univ_succ,tensor] at hh
  exact ⟨rfl,by linarith,by linarith⟩

theorem normal (B : ℝ) (d : Fin 3 → ℝ) :
    tensor 0 B (-B) d 0 0 = B*((d 1)^2+(d 2)^2) := by
  simp [tensor,Fin.sum_univ_succ]

def total (a c : ℝ) := 2*a^2+3*a*c+15*c^2/4

def characteristic (a c y : ℝ) :=
  exp (-y)*((2-4*y+y^2)*a^2+3*a*c*(1-y)+15*c^2/4)/total a c

theorem total_pos {a c : ℝ} (h : a ≠ 0 ∨ c ≠ 0) : 0 < total a c := by
  unfold total
  rcases h with ha|hc
  · linarith only [sq_pos_of_ne_zero ha, sq_nonneg (2*a+5*c),sq_nonneg c]
  · linarith only [sq_pos_of_ne_zero hc,sq_nonneg (4*a+3*c)]

theorem eval (a c y : ℝ) (h : a ≠ 0 ∨ c ≠ 0) (j : ℕ) :
    characteristic a c (j*y) = Hankel.profile (exp (-y))
      ((-4*a^2-3*a*c)*y/total a c) (a^2*y^2/total a c) j := by
  have hp := total_pos h
  unfold characteristic Hankel.profile
  rw [← Real.exp_natCast_mul, mul_neg]
  field_simp
  unfold total
  ring

theorem shape {a c y : ℝ} (h : a ≠ 0 ∨ c ≠ 0) (hy : 0 < y) :
    Hankel.Allowed (fun j => characteristic a c (j*y)) ↔ a = 0 := by
  have he := funext (eval a c y h)
  rw [he]
  constructor
  · intro hh
    by_contra ha
    exact Hankel.excluded _ (exp_pos _).ne' (div_ne_zero (mul_ne_zero
      (pow_ne_zero 2 ha) (pow_ne_zero 2 hy.ne')) (total_pos h).ne') hh
  · rintro rfl
    have hh : Hankel.profile (exp (-y)) 0 0 = fun j => exp (-y)^j := by
      funext j
      simp [Hankel.profile]
    simpa [hh] using Hankel.gaussian (exp (-y))

theorem improvement (a : ℝ) {c g y : ℝ} (hc : c ≠ 0) (hg : g ≠ 0) (hy : 0 < y) :
    ∃! B : ℝ, Conserved 0 B (-B) ∧
      Hankel.Allowed (fun j => characteristic (a+B*g) c (j*y)) := by
  refine ⟨-a/g,⟨(conservation _ _ _).mpr ⟨rfl,rfl⟩,?_⟩,?_⟩
  · apply (shape (Or.inr hc) hy).mpr
    rw [div_mul_cancel₀ _ hg,add_neg_cancel]
  · intro B h
    have hh := (shape (Or.inr hc) hy).mp h.2
    exact (eq_div_iff hg).mpr (by linarith)

end YMMassGap.Bending.Strain
