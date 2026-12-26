module

public import MinimumWidth.Powers.Seed

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Wave3.Width.Powers

open PowerSeries Wave3.Width.CK

variable {p : ℕ}

def speed : Sheet := 1 - z^2
def growth (p : ℕ) : Sheet := real ((p : ℝ)⁻¹) * z
def push (p : ℕ) (f g : Sheet) : Sheet := speed * g + growth p * f
def liftField (a : Vec p Sheet) : Vec p Sheet := fun i => push p (a i) (Ds (a i))

def drag (μ : Sheet) : Derivation ℝ Sheet Sheet := Dx - (μ * speed) • Ds

lemma drag_eq (μ f : Sheet) : drag μ f = Dx f - μ * speed * Ds f := by
  rw [drag, _root_.sub_apply, _root_.smul_apply, smul_eq_mul]

lemma growth_spec (hp : 0 < p) : (p : Sheet)*growth p = z := by
  rw [growth, ← mul_assoc, real_nat_inv p hp, one_mul]

lemma homogeneous {w μ f : Sheet} (hd : drag μ f = w * f) (hi : initial f = 0) : f = 0 := by
  apply Agree.all
  intro n
  induction n with
  | zero => exact Agree.of_init (by rw [hi, map_zero])
  | succ n ih =>
    apply Agree.integrate _ (by rw [hi, map_zero])
    rw [drag_eq] at hd
    rw [sub_eq_iff_eq_add.mp hd, map_zero]
    have h := ih.deriv
    rw [map_zero] at h
    simpa only [add_zero] using (ih.left w).add (h.left (μ*speed))

lemma transport_unique {t w μ f g : Sheet}
    (hf : drag μ f = t + w * f) (hg : drag μ g = t + w * g) (hi : initial f = initial g) :
    f = g := by
  apply sub_eq_zero.mp
  apply homogeneous (μ := μ) (w := w)
  · rw [map_sub, hf, hg]
    ring
  rw [map_sub, hi, sub_self]

def invNat (j : ℕ) := real ((j : ℝ)⁻¹)

def sourceTail (a b da db : Vec p Sheet) (j k : ℕ) (dq : Sheet) :=
  speed * (-(invNat (j+1) * (k : Sheet) * dq) -
    j * pair a b (j-1) k (fun i => da i * da i)) +
    (Ds speed + growth p) * pair a b j k da + Ds (growth p) * moment a b (j+1) k +
    k * growth p * pair a b (j+1) (k-1) db

def source (a b da db x : Vec p Sheet) (j k : ℕ) (dq : Sheet) :=
  j * pair a b (j-1) k (fun i => db i * x i) + sourceTail a b da db j k dq

def coefficient (p j : ℕ) (α μ : Sheet) :=
  j * α + μ * (Ds speed + p * growth p)

def cross (a b : Vec p Sheet) (j k : ℕ) := pair a b j k (Ds ∘ b)

structure Motion (m : Seed p) where
  a : Vec p Sheet
  b : Vec p Sheet
  x : Vec p Sheet
  μ : Sheet
  α : Sheet
  w : ℕ → Sheet
  startA : initial ∘ a = m.a
  startB : initial ∘ b = m.b
  shear : Ds μ = 0
  flowA : ∀ i, drag μ (a i) = x i + (α + μ * growth p) * a i
  flowB : ∀ i, drag μ (b i) = liftField a i + μ * growth p * b i
  lower : ∀ j k : ℕ, j+k=p → 0 < j → 0 < k →
    j * pair a b (j-1) k x + k * pair a b j (k-1) (liftField a) = 0
  top : p * pair a b (p-1) 0 x + p * α * (real m.scale*z) + μ * real m.scale = 0
  force : source a b (Ds ∘ a) (Ds ∘ b) x 1 (p-2) (Ds (w 2)) = 0
  startW : ∀ j k : ℕ, j+k+1=p → 0 < j → initial (w j) = initial (cross a b j k)
  flowW : ∀ j k : ℕ, j+k+1=p → 0 < j →
    drag μ (w j) = source a b (Ds ∘ a) (Ds ∘ b) x j k (Ds (w (j+1))) +
      coefficient p j α μ * w j

namespace Motion

variable {m : Seed p} (s : Motion m)

lemma moment_start (j k : ℕ) (hj : j+k=p) :
    initial (moment s.a s.b j k) = if j=p then C m.scale*X else 0 := by
  rw [map_moment, s.startA, s.startB, m.powers _ _ hj]

lemma first_zero (hp : 3 ≤ p) : s.w 1 = 0 := by
  apply homogeneous (μ := s.μ) (w := coefficient p 1 s.α s.μ)
  · rw [s.flowW 1 (p-2) (by omega) one_pos, s.force, zero_add]
  rw [s.startW 1 (p-2) (by omega) one_pos, cross, map_pair, s.startA, s.startB]
  have h : initial ∘ (Ds ∘ s.b) = derivative ∘ m.b := by
    funext i
    rw [← s.startB, Function.comp_apply, Function.comp_apply, initial_Ds]
    rfl
  rw [h, m.tangent]

lemma dx_b (i : Slots p) :
    Dx (s.b i) = push p (s.a i + s.μ*s.b i) (Ds (s.a i + s.μ*s.b i)) := by
  have hh := s.flowB i
  rw [drag_eq, liftField, push] at hh
  rw [sub_eq_iff_eq_add.mp hh, push, map_add, Derivation.leibniz, s.shear, smul_eq_mul, smul_eq_mul]
  ring

lemma drag_ds_b (i : Slots p) :
    drag s.μ (Ds (s.b i)) =
      speed * Ds (Ds (s.a i)) + (Ds speed + growth p) * Ds (s.a i) + Ds (growth p) * s.a i +
      s.μ * ((Ds speed + growth p) * Ds (s.b i) + Ds (growth p) * s.b i) := by
  rw [drag_eq, ← Ds_Dx, s.dx_b]
  simp only [push, map_add, Derivation.leibniz, smul_eq_mul, s.shear, mul_zero, add_zero]
  ring

lemma drag_a : drag s.μ ∘ s.a = fun i => s.x i + (s.α + s.μ*growth p)*s.a i := funext s.flowA
lemma drag_b : drag s.μ ∘ s.b = fun i => liftField s.a i + s.μ*growth p*s.b i := funext s.flowB

end Motion

end Wave3.Width.Powers
end
