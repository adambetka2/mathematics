module

public import gromov.curved.coupled.dual

@[expose] public section

/-! A fourth symmetric test gives a cubic polynomial. Its values at four integers rule out the scalar identity. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Coupled

open Mixed
variable {K : Type} [Field K] [CharZero K] {U : Data K} {T : Block K} {r : K}

theorem Free.impossible (h : Free U) (hz : Identity U) : False := by
  obtain ⟨a,b,c,hp⟩ := (h.rates hz).probes
  obtain ⟨x,y,z,w,δ,hn,hv⟩ := h (couple a a) (couple a b) (couple a c) (couple b c)
  have he (t : K) (ht : δ t = 0) : x + y*t + z*t^2 + w*t^3 = 0 := by
    have ha (j) : δ (quadLine U t j) = 0 := by
      rw [hv.line,ht]
      simp only [line_add,line_scale,couple_zero,mul_zero,add_zero,zero_mul]
    have hh := test_field hv ha
    rw [hz t,map_zero] at hh
    simp only [Prod.snd_add,Prod.fst_add,Prod.smul_snd,Prod.smul_fst,test_add,test_scale,
      couple_test,(hp t).1,(hp t).2.1,(hp t).2.2] at hh
    linear_combination -hh/2
  have h0 := he 0 (by simp)
  have h1 := he 1 (by simp)
  have h2 := he 2 (by rw [one_add_one_eq_two.symm]; simp)
  have h3 := he (-1) (by simp)
  rcases hn with hx|hy|hz'|hw
  · exact hx (by simpa using h0)
  · apply hy
    linear_combination -h0/2 + h1 - h2/6 - h3/3
  · apply hz'
    linear_combination (h1 + h3)/2 - h0
  apply hw
  linear_combination (h2 - 3*h1 + 3*h0 - h3)/6

end Gromov.Curved.Conormal.Coupled
end
