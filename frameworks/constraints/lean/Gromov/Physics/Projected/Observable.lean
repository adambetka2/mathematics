module

public import Gromov.Physics.Projected.Profile

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Projected.Observable
open Profile MomentTable Measurements

def ZeroThrough (f : Source) (n : ℕ) : Prop :=
  ∀ i : Fin 26, i.val < n → basis f i = 0

set_option maxHeartbeats 1500000 in
theorem level_prefix (d : Fin 9) (i : Fin 26) : d.val < level i ↔ i.val < ranks d := by
  fin_cases d <;> fin_cases i <;> decide

theorem prefix_iff (d : Fin 9) (f : Source) :
    Bounded addr (raw f) d.val ↔ ZeroThrough f (ranks d) := by
  rw [classified f d.val (by omega)]
  simp_rw [level_prefix]
  rfl

theorem prefix_succ (f : Source) (n : ℕ) (h : n < 26) :
    ZeroThrough f (n+1) ↔ ZeroThrough f n ∧ basis f ⟨n,h⟩ = 0 := by
  constructor
  · intro hz
    exact ⟨fun i hi => hz i (by omega), hz _ (by simp)⟩
  · rintro ⟨hz,he⟩ i hi
    by_cases hn : i.val < n
    · exact hz i hn
    · have h' : i = ⟨n,h⟩ := Fin.ext (by simp; omega)
      rw [h']
      exact he

theorem first_pair (f : Source) : ZeroThrough f 2 ↔ f 2 0 = 0 ∧ f 3 0 = 0 := by
  rw [prefix_succ f 1 (by decide), prefix_succ f 0 (by decide)]
  have he : ZeroThrough f 0 := by intro i hi; omega
  rw [and_iff_right he]
  rfl

theorem two_momenta (f : Source) :
    Bounded addr (raw f) 6 ↔ f 2 0 = 0 ∧ f 3 0 = 0 :=
  (prefix_iff 6 f).trans (first_pair f)

def Eight (f : Source) : Prop :=
  f 2 0 = 0 ∧ f 3 0 = 0 ∧ f 0 0 = 0 ∧ f 1 0 = 0 ∧
  f 0 1 = 0 ∧ 2 * f 0 2 - f 0 3 = 0 ∧ -f 1 2 + f 2 1 = 0 ∧ -f 2 3 + f 3 2 = 0

theorem first_eight (f : Source) : ZeroThrough f 8 ↔ Eight f := by
  rw [prefix_succ f 7 (by decide), prefix_succ f 6 (by decide),
    prefix_succ f 5 (by decide), prefix_succ f 4 (by decide),
    prefix_succ f 3 (by decide), prefix_succ f 2 (by decide), first_pair]
  change (((((((f 2 0 = 0 ∧ f 3 0 = 0) ∧ f 0 0 = 0) ∧ f 1 0 = 0) ∧
    -2*f 0 2/3 + f 0 3/3 - f 1 2/3 + f 2 1/3 = 0) ∧
    f 0 2/3 - f 0 3/6 = 0) ∧ f 0 1 = 0) ∧ -f 2 3 + f 3 2 = 0) ↔ _
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨hy,hz⟩,hn⟩,hx⟩,ha⟩,hb⟩,hc⟩,hd⟩
    exact ⟨hy,hz,hn,hx,hc,by linarith only [hb],by linarith only [ha,hb],hd⟩
  · rintro ⟨hy,hz,hn,hx,hc,ha,hb,hd⟩
    exact ⟨⟨⟨⟨⟨⟨⟨hy,hz⟩,hn⟩,hx⟩,by linarith only [ha,hb]⟩,by linarith only [ha]⟩,hc⟩,hd⟩

theorem half_power (f : Source) :
    Bounded addr (raw f) 5 ↔ Eight f :=
  (prefix_iff 5 f).trans (first_eight f)

def Flat (f : Source) : Prop :=
  f 0 0 = 0 ∧ f 0 1 = 0 ∧ f 0 2 = 0 ∧ f 0 3 = 0 ∧
  f 1 0 = 0 ∧ f 2 0 = 0 ∧ f 3 0 = 0 ∧
  -f 1 2 + f 2 1 = 0 ∧ -f 1 3 + f 3 1 = 0 ∧ -f 2 3 + f 3 2 = 0

theorem ten_moments (f : Source) :
    Bounded addr (raw f) 4 ↔ Flat f := by
  refine (prefix_iff 4 f).trans ?_
  change ZeroThrough f 10 ↔ _
  rw [prefix_succ f 9 (by decide), prefix_succ f 8 (by decide), first_eight]
  change ((Eight f ∧ -f 0 2/3 = 0) ∧ -f 1 3/3 + f 3 1/3 = 0) ↔ _
  constructor
  · rintro ⟨⟨⟨hy,hz,hn,hx,h₁,h₂,ha,hb⟩,h₃⟩,hc⟩
    exact ⟨hn,h₁,by linarith only [h₃],by linarith only [h₂,h₃],hx,hy,hz,
      ha,by linarith only [hc],hb⟩
  · rintro ⟨hn,h₁,h₂,h₃,hx,hy,hz,ha,hc,hb⟩
    exact ⟨⟨⟨hy,hz,hn,hx,h₁,by linarith only [h₂,h₃],ha,hb⟩,
      by linarith only [h₂]⟩,by linarith only [hc]⟩

theorem dipole (f : Source) (hy : f 2 0 = 0) (hz : f 3 0 = 0)
    (hn : f 0 0 = 0) (hx : f 1 0 = 0) (h₁ : f 0 1 = 0)
    (h₂ : f 0 2 = -1) (h₃ : f 0 3 = -2)
    (ha : -f 1 2 + f 2 1 = 0) (hb : -f 2 3 + f 3 2 = 0) :
    Bounded addr (raw f) 5 ∧ ¬ Bounded addr (raw f) 4 := by
  rw [half_power,ten_moments]
  exact ⟨⟨hy,hz,hn,hx,h₁,by linarith only [h₂,h₃],ha,hb⟩,
    fun h => by linarith only [h.2.2.1,h₂]⟩

end Gromov.Physics.Projected.Observable
