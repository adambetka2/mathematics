module

public import gromov.curved.torsion.boundary

@[expose] public section

/-! Kronecker substitution with signed coefficients. The smallest occupied position isolates a nonzero digit modulo the base. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Orbit


abbrev Mon := ℕ × ℕ × ℕ
abbrev Coeff := Mon →₀ ℤ
def index (i : Mon) := i.1 + 6*i.2.1 + 36*i.2.2
def width (i : Mon) := i.1 + i.2.1
def pack (b : ℤ) : Coeff →ₗ[ℤ] ℤ := Finsupp.linearCombination ℤ (fun i => b ^ index i)

theorem inject {i j : Mon} (hi : width i ≤ 5) (hj : width j ≤ 5)
    (he : index i = index j) : i = j := by
  rcases i with ⟨x,y,z⟩
  rcases j with ⟨a,b,c⟩
  simp only [width,index,Prod.mk.injEq] at *
  have hzc : z = c := by omega
  omega

theorem digits {b : ℤ} {f : Coeff} (hb : b ≠ 0)
    (h : ∀ i ∈ f.support, width i ≤ 5 ∧ (f i).natAbs < b.natAbs) (he : pack b f = 0) : f = 0 := by
  by_contra hn
  obtain ⟨i,hi,hle⟩ := Finset.exists_min_image f.support index (Finsupp.support_nonempty_iff.mpr hn)
  have ht : b ^ (index i + 1) ∣ ∑ j ∈ f.support.erase i, f j * b ^ index j := by
    refine Finset.dvd_sum fun j hj => dvd_mul_of_dvd_right (pow_dvd_pow _ ?_) _
    obtain ⟨hne,hj⟩ := Finset.mem_erase.mp hj
    exact Nat.lt_of_le_of_ne (hle j hj) (fun e => hne (inject (h j hj).1 (h i hi).1 e.symm))
  change Finsupp.linearCombination ℤ (fun j => b ^ index j) f = 0 at he
  rw [Finsupp.linearCombination_apply,Finsupp.sum] at he
  simp only [smul_eq_mul] at he
  rw [← Finset.add_sum_erase _ _ hi,add_eq_zero_iff_eq_neg] at he
  have hh : b ^ (index i + 1) ∣ f i * b ^ index i := he.symm ▸ dvd_neg.mpr ht
  rw [pow_succ,mul_comm (f i),mul_dvd_mul_iff_left (pow_ne_zero _ hb)] at hh
  exact Finsupp.mem_support_iff.mp hi (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hh (h i hi).2)

variable {K : Type} [Field K]

structure Input (K : Type) where
  radix : ℤ
  x : K
  y : K
  z : K
  v : ℕ → K

def term (a : Input K) (d : ℕ) (i : Mon) :=
  a.x ^ i.1 * a.y ^ i.2.1 * a.z ^ (d-width i) * a.v i.2.2

def read (a : Input K) (d : ℕ) : Coeff →ₗ[ℤ] K :=
  Finsupp.linearCombination ℤ (term a d)

def Code (a : Input K) (d b : ℕ) (k : ℤ) (u : K) :=
  ∃ f : Coeff, (∀ i ∈ f.support, width i ≤ d ∧ (f i).natAbs ≤ b) ∧
    pack a.radix f = k ∧ read a d f = u

variable {a : Input K} {d b c : ℕ} {k l : ℤ} {u v : K}

theorem Code.zero (h : Code a d b 0 u) (hd : d ≤ 5) (hb : b < a.radix.natAbs) : u = 0 := by
  obtain ⟨f,hf,he,rfl⟩ := h
  have hh := digits (b := a.radix) (by omega) (fun i hi =>
    ⟨(hf i hi).1.trans hd,lt_of_le_of_lt (hf i hi).2 hb⟩) he
  rw [hh,map_zero]

theorem Code.weaken (h : Code a d b k u) (he : b ≤ c) : Code a d c k u := by
  obtain ⟨f,hf,he',hv⟩ := h
  exact ⟨f,fun i hi => ⟨(hf i hi).1,(hf i hi).2.trans he⟩,he',hv⟩

theorem Code.blank : Code a d b 0 0 := by
  exact ⟨0,by simp,map_zero _,map_zero _⟩

theorem Code.start (a : Input K) (i : ℕ) :
    Code a 0 1 (a.radix ^ (36*i)) (a.v i) := by
  refine ⟨Finsupp.single (0,0,i) 1,?_,?_,?_⟩
  · intro j hj
    simp at hj
    subst j
    simp [width]
  · simp [pack,index]
  simp [read,term,width]

theorem Code.add (h : Code a d b k u) (g : Code a d c l v) : Code a d (b+c) (k+l) (u+v) := by
  obtain ⟨f,hf,rfl,rfl⟩ := h
  obtain ⟨r,hr,rfl,rfl⟩ := g
  refine ⟨f+r,?_,map_add _ _ _,map_add _ _ _⟩
  intro i hi
  rw [Finsupp.mem_support_iff,add_apply] at hi
  rw [add_apply]
  by_cases hc : f i = 0
  · have := hr i (Finsupp.mem_support_iff.mpr (by omega))
    omega
  have := hf i (Finsupp.mem_support_iff.mpr hc)
  by_cases ht : r i = 0
  · omega
  have hm := hr i (Finsupp.mem_support_iff.mpr ht)
  omega

theorem Code.neg (h : Code a d b k u) : Code a d b (-k) (-u) := by
  obtain ⟨f,hf,rfl,rfl⟩ := h
  refine ⟨-f,?_,map_neg _ _,map_neg _ _⟩
  simpa using hf

theorem Code.sub (h : Code a d b k u) (g : Code a d c l v) : Code a d (b+c) (k-l) (u-v) := by
  simpa only [sub_eq_add_neg] using h.add g.neg

theorem Code.times (h : Code a d b k u) (t : ℤ) :
    Code a d (t.natAbs*b) (t*k) ((t:K)*u) := by
  obtain ⟨f,hf,rfl,rfl⟩ := h
  refine ⟨t • f,?_,map_smul (pack _) _ _,by rw [map_smul, zsmul_eq_mul]⟩
  intro i hi
  have hu : f i ≠ 0 := by
    intro he
    exact Finsupp.mem_support_iff.mp hi (by simp [he])
  have := hf i (Finsupp.mem_support_iff.mpr hu)
  exact ⟨this.1,by simpa [Int.natAbs_mul] using Nat.mul_le_mul_left t.natAbs this.2⟩

end Gromov.Curved.Conormal.Orbit
end
