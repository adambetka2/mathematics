module

public import Gromov.CurvedNonlinear.Remaining.DeterminantForm

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Frontier

variable {K L : Type} [Field K] [Field L]

structure Binary (K : Type) where
  a : K
  b : K
  c : K

namespace Binary

variable (R : Binary K)

def eval (x y : K) := R.a*x^2 + R.b*x*y + R.c*y^2

def polar (x y u v : K) := 2*R.a*x*u + R.b*(x*v+y*u) + 2*R.c*y*v

def scale (s : K) : Binary K := ⟨s*R.a, s*R.b, s*R.c⟩

def disc := R.b^2 - 4*R.a*R.c

def change (G : Minor K) : Binary K :=
  ⟨R.eval G.a G.b, R.polar G.a G.b G.c G.d, R.eval G.c G.d⟩

def map (σ : K →+* L) : Binary L := ⟨σ R.a, σ R.b, σ R.c⟩

lemma disc_map (σ : K →+* L) : (R.map σ).disc = σ R.disc := by
  simp [disc, map, map_ofNat]

lemma disc_scale (s : K) : (R.scale s).disc = s^2 * R.disc := by
  simp only [scale, disc]
  ring

lemma disc_change (G : Minor K) : (R.change G).disc = G.det^2 * R.disc := by
  simp only [change, eval, polar, disc, Minor.det]
  ring

variable [CharZero K]

lemma singular (h : R.disc = 0) :
    ∃ G : Minor K, G.det ≠ 0 ∧ (R.change G).b = 0 ∧ (R.change G).c = 0 := by
  unfold disc at h
  by_cases ha : R.a = 0
  · have hb : R.b = 0 := by simpa [ha] using h
    exact ⟨⟨0,1,1,0⟩, by simp [Minor.det], by simp [change, polar, hb], by simp [change, eval, ha]⟩
  refine ⟨⟨1,0,-R.b,2*R.a⟩, by simp [Minor.det, ha], ?_, ?_⟩
  · simp only [change, polar]
    ring
  · simp only [change, eval]
    linear_combination -R.a * h

lemma split_axes {r : K} (h : r^2 = R.disc) (hd : R.disc ≠ 0) :
    ∃ G : Minor K, G.det ≠ 0 ∧ (R.change G).a = 0 ∧ (R.change G).c = 0 := by
  have hr : r ≠ 0 := fun he => hd (by rw [← h, he]; norm_num)
  unfold disc at h hd
  by_cases ha : R.a = 0
  · have hb : R.b ≠ 0 := by simpa [ha] using hd
    refine ⟨⟨1,0,-R.c,R.b⟩, by simp [Minor.det,hb], by simp [change,eval,ha], ?_⟩
    simp only [change, eval, ha]
    ring
  refine ⟨⟨-R.b+r,2*R.a,-R.b-r,2*R.a⟩, ?_, ?_, ?_⟩
  · rw [show (⟨-R.b+r,2*R.a,-R.b-r,2*R.a⟩ : Minor K).det = 4*r*R.a by unfold Minor.det; ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) hr) ha
  · simp only [change, eval]
    linear_combination R.a * h
  · simp only [change, eval]
    linear_combination R.a * h

lemma normal {r : K} (h : r^2 = R.disc) (hd : R.disc ≠ 0) :
    ∃ G : Minor K, G.det ≠ 0 ∧ R.change G = ⟨0,2,0⟩ := by
  obtain ⟨G, hg, ha, hc⟩ := R.split_axes h hd
  have hb : (R.change G).b ≠ 0 := by
    have e : (R.change G).disc ≠ 0 := by
      rw [disc_change]
      exact mul_ne_zero (pow_ne_zero _ hg) hd
    simpa [disc, ha] using e
  let t := 2/(R.change G).b
  have ht : t ≠ 0 := div_ne_zero two_ne_zero hb
  have he : t * (R.change G).b = 2 := div_mul_cancel₀ _ hb
  let M : Minor K := ⟨t*G.a,t*G.b,G.c,G.d⟩
  refine ⟨M, ?_, ?_⟩
  · rw [show M.det = t * G.det by unfold Minor.det M; ring]
    exact mul_ne_zero ht hg
  have heq : R.change M = ⟨t^2*(R.change G).a,t*(R.change G).b,(R.change G).c⟩ := by
    simp only [change, eval, polar, M]
    congr 1 <;> ring
  rw [heq, ha, hc, he, mul_zero]

end Binary

end Gromov.CurvedNonlinear.Frontier
end
