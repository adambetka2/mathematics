module

public import gromov.curved.graded_finite
public import gromov.curved.conormal_realize

@[expose] public section

/-! Order filtration in the positive map jets. Target-connection derivatives have order zero. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal
open MvPolynomial

namespace Ambient
open Gromov.Jets
variable {n q : ℕ}

namespace Graded


def generators (n q d : ℕ) : Set (Pol n q) := X '' {t | height t ≤ d}
def layer (n q d : ℕ) := (Algebra.adjoin ℝ (generators n q d)).toSubring
variable {d : ℕ}

lemma monotone (n q : ℕ) : Monotone (layer n q) := by
  intro i j hij
  suffices Algebra.adjoin ℝ (generators n q i) ≤ Algebra.adjoin ℝ (generators n q j) from this
  exact Algebra.adjoin_mono (Set.image_mono fun _ h => le_trans h hij)

lemma coord_mem (r : Fin q) {a : MI n} (ha : deg a ≤ d) : coord r a ∈ layer n q d :=
  Algebra.subset_adjoin ⟨.inl (r,a),ha,rfl⟩

lemma gamma_mem (g : Component q) (a : MI q) : gamma n g a ∈ layer n q d :=
  Algebra.subset_adjoin ⟨.inr (g,a),Nat.zero_le _,rfl⟩

lemma u_mem (r : Fin q) (i : Fin n) : U r i ∈ layer n q (d+1) :=
  coord_mem r (by simp [deg,unitMI])

lemma corr_mem (r : Fin q) (i j : Fin n) : Γ r i j ∈ layer n q 1 :=
  (layer _ _ _).sum_mem fun _ _ => (layer _ _ _).sum_mem fun _ _ =>
    mul_mem (mul_mem (gamma_mem _ _) (u_mem _ _)) (u_mem _ _)

lemma raises (i : Fin n) (f : Pol n q) (h : f ∈ layer n q d) :
    horizontal q i f ∈ layer n q (d+1) := by
  change f ∈ Algebra.adjoin ℝ (generators n q d) at h
  change total q i f ∈ Algebra.adjoin ℝ (generators n q (d+1))
  induction h using Algebra.adjoin_induction with
  | mem z hz =>
    obtain ⟨t,ht,rfl⟩ := hz
    rcases t with ⟨r,a⟩|⟨g,b⟩
    · change total q i (coord r a) ∈ layer n q (d+1)
      rw [map_coord]
      exact coord_mem r (by rw [deg_step]; exact Nat.succ_le_succ ht)
    · change total q i (gamma n g b) ∈ layer n q (d+1)
      rw [map_gamma]
      exact (layer _ _ _).sum_mem fun _ _ => mul_mem (gamma_mem _ _) (u_mem _ _)
  | algebraMap r => simp
  | add p r _ _ hp hr => rw [map_add]; exact add_mem hp hr
  | mul p r hp hr hdp hdr =>
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    have h := monotone n q (Nat.le_succ d)
    exact add_mem (mul_mem (h hp) hdr) (mul_mem (h hr) hdp)

theorem freedom {K : Type} [Field K] [CharZero K] (p : Pol n q →+* K) (hm : mobile (RingHom.ker p)) :
    Adjoint.Free p coord (layer n q) := by
  intro r b hb
  have hn : b ≠ 0 := by intro h; simp [h,deg] at hb
  obtain ⟨δ,hδ⟩ := Conormal.extend (p := p) (hit r b)
    (by rw [hit,side_pos r hn]; exact fun _ h => hm r b hn _ h)
  refine ⟨δ,?_,?_⟩
  · intro j hj v hv
    rw [hδ,hit,side_pos r hn,Derivation.restrictScalars_apply]
    change v ∈ Algebra.adjoin ℝ (generators n q j) at hv
    suffices pderiv (.inl (r,b)) v = 0 by rw [this,map_zero]
    induction hv using Algebra.adjoin_induction with
    | mem z hz =>
      obtain ⟨t,ht,rfl⟩ := hz
      have hh : t ≠ .inl (r,b) := by intro h; subst t; exact (Nat.not_lt_of_ge ht) hj
      simp [pderiv_X,hh]
    | algebraMap a => simp
    | add a b _ _ ha hb => rw [map_add,ha,hb,add_zero]
    | mul a b _ _ ha hb => simp [Derivation.leibniz,ha,hb]
  · intro j a _
    rw [hδ,hit,Derivation.restrictScalars_apply,side_coord]
    split <;> simp

end Graded

end Ambient

end Gromov.Curved.Conormal
end
