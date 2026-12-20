module

public import gromov.curved.region.selection

@[expose] public section

/-! Restrict actual chart identities to maps landing in one prescribed open target region. No bound on the number of independent target derivatives is assumed. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Region

open Gromov.Jets Ambient Ambient.Graded MvPolynomial
variable {n q : ℕ} {K : Type} [Field K] [CharZero K]
    {p : Pol n q →+* K} {P Q J : Ideal (Pol n q)}
open Background
variable {L B : Ideal (Data q)} {g : Data q}
open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets Gromov.Jets.RealChart Gromov.Curved.FreeMap
variable {m : R q → Mat q} {W : Set (R q)} {O : Set (R n)} {F : R n → R q}

def atY (m : R q → Mat q) (y : R q) : Data q →ₐ[ℝ] ℝ :=
  aeval fun j => atTarget m j.1 j.2 y

def vanish (m : R q → Mat q) (W : Set (R q)) : Ideal (Data q) :=
  ⨅ y ∈ W, RingHom.ker (atY m y).toRingHom

lemma vanishing {f : Data q} :
    f ∈ vanish m W ↔ ∀ y ∈ W, atY m y f = 0 := by
  simp only [vanish,Submodule.mem_iInf,RingHom.mem_ker,AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom]

def relations (n : ℕ) (hm : Metric m) (W : Set (R q)) : Ideal (Pol n q) :=
  ⨅ O : Set (R n), ⨅ ho : IsOpen O, ⨅ o : O, ⨅ F : R n → R q,
    ⨅ hf : OnPatch O F, ⨅ _ : MapsTo F O W,
      RingHom.ker (instanceModel hm ho o hf).read.toRingHom

variable (hm : Metric m)

lemma rel_le (ho : IsOpen O) (o : O) (hf : OnPatch O F) (hw : MapsTo F O W) :
    relations n hm W ≤ RingHom.ker (instanceModel hm ho o hf).read.toRingHom :=
  iInf_le_of_le O (iInf_le_of_le ho (iInf_le_of_le o (iInf_le_of_le F
    (iInf_le_of_le hf (iInf_le _ hw)))))

lemma mem_rel {f : Pol n q} (h : ∀ (O : Set (R n)) (ho : IsOpen O)
    (o : O) (F : R n → R q) (hf : OnPatch O F), MapsTo F O W →
      (instanceModel hm ho o hf).read f = 0) : f ∈ relations n hm W := by
  simp only [relations,Submodule.mem_iInf,RingHom.mem_ker,AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom]
  exact h

theorem stable_rel (W : Set (R q)) : Stable (horizontal q) (relations n hm W) := by
  intro i f hf
  apply mem_rel
  intro O ho o F hF hw
  let A := instanceModel hm ho o hF
  have he : A.read f = 0 := rel_le hm ho o hF hw hf
  change A.read (total q i f) = 0
  rw [← A.rule,he,map_zero]

lemma read_at (ho : IsOpen O) (o x : O) (hf : OnPatch O F) (g : Data q) :
    ((instanceModel hm ho o hf).read (includeTarget n q g)).val x =
      atY m (F x.val) g := by
  let A : Fn o →ₐ[ℝ] ℝ := (Pi.evalAlgHom ℝ (fun _ => ℝ) x).comp (smoothRing o).val
  change A ((aeval (symbolAt hm ho o hf)) (includeTarget n q g)) = _
  rw [includeTarget,comp_aeval_apply,comp_aeval_apply]
  simp only [aeval_X]
  rfl

theorem contained (W : Set (R q)) : vanish m W ≤ restriction (relations n hm W) := by
  intro g hg
  change includeTarget n q g ∈ relations n hm W
  apply mem_rel
  intro O ho o F hf hw
  exact Subtype.ext (funext fun x => (read_at hm ho o x hf g).trans
    (vanishing.mp hg _ (hw x.property)))

include hm in
lemma continuous_atY (g : Data q) : Continuous (fun y => atY m y g) := by
  induction g using MvPolynomial.induction_on with
  | C a => simp [atY]; exact continuous_const
  | add a b ha hb => simp only [map_add]; exact ha.add hb
  | mul_X a i ha =>
    simp only [map_mul]
    exact ha.mul (by simp only [atY,aeval_X]; exact (target_smooth hm i.1 i.2).continuous)

theorem subregion (hn : 0 < n) (hq : slots n < q) (ho : IsOpen W) (hw : W.Nonempty) :
    ∃ (V : Set (R q)) (g : Data q), IsOpen V ∧ V.Nonempty ∧ V ⊆ W ∧
      (∀ y ∈ V, atY m y g ≠ 0) ∧ Guarded (relations n hm W) g := by
  obtain ⟨y,hy⟩ := hw
  have hle : vanish m W ≤ RingHom.ker (atY m y).toRingHom :=
    fun _ hf => vanishing.mp hf _ hy
  have : (RingHom.ker (atY m y).toRingHom).IsPrime := RingHom.ker_isPrime _
  obtain ⟨B,hB,_⟩ := Ideal.exists_minimalPrimes_le hle
  obtain ⟨g,hg,hc⟩ := guard hn hq (stable_rel hm W) (contained hm W) hB
  have hne : ¬∀ y ∈ W, atY m y g = 0 := fun h => hg (hB.1.2 (vanishing.mpr h))
  push Not at hne
  obtain ⟨z,hz,hz'⟩ := hne
  exact ⟨W ∩ {y | atY m y g ≠ 0},g,
    ho.inter (isOpen_ne_fun (continuous_atY hm g) continuous_const),⟨z,hz,hz'⟩,
    inter_subset_left,fun _ h => h.2,hc⟩

end Gromov.Curved.Conormal.Region
end
