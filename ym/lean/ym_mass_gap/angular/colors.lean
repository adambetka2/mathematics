module

public import ym_mass_gap.angular.interaction

/-! A partition into twelve independent sets works on every periodic box.
A third site color handles the closing edge on cycles of odd length. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
open Real MeasureTheory Finset
namespace YMMassGap.Angular
open MasterAssembly.SU2SchwingerDyson Holonomy
variable {L T : ℕ} [NeZero L] [NeZero T]
variable {F G : Config4 L T → ℝ} {e : Link4 L T} {b : ℝ}

variable {s : Finset (Link4 L T)} {g : Link4 L T → SU2} {d : ℕ}

def mark {n : ℕ} (x : Fin n) : ℕ :=
  if x.val + 1 = n then 2 else x.val % 2

private lemma mark_step {n : ℕ} [NeZero n] (hn : 2 ≤ n) (x : Fin n) :
    mark (finSuccMod x) ≠ mark x ∧ mark (finSuccMod x) < 3 ∧ mark x < 3 := by
  by_cases h : x.val + 1 = n
  · simp only [mark,finSuccMod,h,Nat.mod_self]
    split_ifs <;> omega
  · have l : x.val + 1 < n := by omega
    simp only [mark,finSuccMod,Nat.mod_eq_of_lt l]
    split_ifs <;> omega

def siteColor (x : Site4 L T) : Fin 3 :=
  ⟨(mark x.1 + mark x.2.1 + mark x.2.2.1 + mark x.2.2.2) % 3, by omega⟩

private lemma color_step (hL : 2 ≤ L) (hT : 2 ≤ T) (x : Site4 L T) (ν : Fin 4) :
    siteColor (stepSite4 x ν) ≠ siteColor x := by
  intro eq
  have E := congrArg Fin.val eq
  fin_cases ν <;> simp only [stepSite4,siteColor] at E
  · have := mark_step hL x.1
    omega
  · have := mark_step hL x.2.1
    omega
  · have := mark_step hL x.2.2.1
    omega
  · have := mark_step hT x.2.2.2
    omega

def color (e : Link4 L T) : Fin 4 × Fin 3 := (e.2,siteColor e.1)

theorem separate_color (hL : 2 ≤ L) (hT : 2 ≤ T)
    (s : Finset (Link4 L T)) (c : Fin 4 × Fin 3) :
    Separate (s.filter (fun e => color e = c)) := by
  intro e he j hj _ u U
  have eq := (mem_filter.mp he).2.trans (mem_filter.mp hj).2.symm
  have dir : e.2 = j.2 := congrArg Prod.fst eq
  have loc : siteColor e.1 = siteColor j.1 := congrArg Prod.snd eq
  funext l
  unfold stapleSum4
  apply sum_congr rfl
  intro ν hν
  have ne : ν ≠ e.2 := by rw [dir]; exact (mem_filter.mp hν).2
  have h (x : Site4 L T) : (x,ν) ≠ e := fun a => ne (congrArg Prod.snd a)
  have f : (stepSite4 j.1 ν,j.2) ≠ e := by
    intro a
    have z : stepSite4 j.1 ν = e.1 := congrArg Prod.fst a
    exact color_step hL hT j.1 ν (z ▸ loc : siteColor (stepSite4 j.1 ν) = siteColor j.1)
  have r : (backSite4 j.1 ν,j.2) ≠ e := by
    intro a
    have z : backSite4 j.1 ν = e.1 := congrArg Prod.fst a
    have t := color_step hL hT (backSite4 j.1 ν) ν
    rw [stepSite4_backSite4,z] at t
    exact t loc.symm
  simp only [fwdStaple4,bwdStaple4,singleLinkMul,h,f,r,↓reduceIte]

/-- A sum over all selected links. No loss proportional to their count. -/
theorem aggregate (hL : 2 ≤ L) (hT : 2 ≤ T) (hb : 0 ≤ b)
    {a : ℝ} (ha : 0 ≤ a) (hc : ∀ e ∈ s, 2 * (1 - SU2.normTrace (g e)) ≤ a^2)
    (hf : Observable F) (hg : Observable G) (out : ∀ e ∈ s, Blind e G)
    (h : OrderAtMost d s F) :
    total b s g F ≤ 12 * (4 * exp (6*a*b) * d * error b F G) := by
  unfold total
  rw [← Finset.sum_fiberwise s color]
  have count : (univ : Finset (Fin 4 × Fin 3)).card = 12 := by decide
  rw [← show ((univ : Finset (Fin 4 × Fin 3)).card:ℝ) = 12 by rw [count]; norm_num,
    ← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro c _
  have sub := filter_subset (fun e => color e = c) s
  exact (separate_color hL hT s c).aggregate hL hT hb ha (fun e he => hc e (sub he))
    hf hg (fun e he => out e (sub he)) (h.subset sub)

end YMMassGap.Angular
