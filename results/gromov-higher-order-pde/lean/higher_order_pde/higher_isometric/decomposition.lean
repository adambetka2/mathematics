module

public import higher_order_pde.defs.higher_isometric
public import higher_order_pde.monge_ampere.identities

@[expose] public section

/-! Exact algebraic, symmetry, quadratic, and Gauss-reconstruction identities for Gromov Items 73–74
(`l = 2` higher isometric immersions `Ψ₂(f) = (g(f), K⁺(f)) ∈ Sym²(ℝ^n)* × Sym⁴(ℝ^n)*`):
- `extrinsic4_eq_symTen` and `linExtrinsic4_eq_symTen`: exact agreement of the 3-term symmetrization
  with the full `S₄` average `symTen`.
- `psi2_valid` and `linPsi2_valid`: `Ψ₂(f)` and `linPsi2 f u` always take values in `ValidTarget2`.
- `psi2_exact_quadratic`: exact quadratic identity `Ψ₂(f + u) = Ψ₂(f) + linPsi2 f u + Ψ₂(u)` in `j² f`.
- `gram2_reconstruct` and `gram2_determined_by_psi2`: exact Gauss reconstruction of the full 2-jet
  Gram tensor `B(f)_{ij,kl} = ⟨∂_{ij} f, ∂_{kl} f⟩` from `(g(f), K⁺(f))`, showing that prescribing
  `Ψ₂(f)` simultaneously prescribes the induced metric and compatible second fundamental form. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff BigOperators
open Filter Topology Set Gromov.Targets Gromov.Nash
open HigherOrderPDE HigherOrderPDE.MongeAmpere

namespace HigherOrderPDE.HigherIsometric

variable {n q : ℕ}

/-- `symTen T` is always totally symmetric. -/
lemma symTen_isSym {p : ℕ} (T : TenP n p) : IsSymTen (symTen T) := by
  intro σ I
  unfold symTen
  congr 1
  refine Fintype.sum_equiv (Equiv.mulLeft σ) _ _ fun _ => rfl

/-- Generic 3-term averaging equals `symTen` whenever a 4-tensor `B` satisfies pair symmetries
`B_{ab,cd} = B_{ba,cd} = B_{ab,dc} = B_{cd,ab}`. -/
lemma three_term_eq_symTen (B : TenP n 4)
    (hc : ∀ a b c d, B ![a, b, c, d] = B ![b, a, c, d])
    (hd : ∀ a b c d, B ![a, b, c, d] = B ![a, b, d, c])
    (hp : ∀ a b c d, B ![a, b, c, d] = B ![c, d, a, b]) :
    (fun I : Fin 4 → Fin n =>
      (1 / 3 : ℝ) * (B I + B ![I 0, I 2, I 1, I 3] + B ![I 0, I 3, I 1, I 2])) =
      symTen B := by
  funext I
  unfold symTen
  have hI : I = ![I 0, I 1, I 2, I 3] := by ext t; fin_cases t <;> rfl
  let g0 := B ![I 0, I 1, I 2, I 3]
  let g1 := B ![I 0, I 2, I 1, I 3]
  let g2 := B ![I 0, I 3, I 1, I 2]
  let cls (σ : Equiv.Perm (Fin 4)) : Fin 3 :=
    if (σ 0 = 0 ∧ σ 1 = 1) ∨ (σ 0 = 1 ∧ σ 1 = 0) ∨ (σ 0 = 2 ∧ σ 1 = 3) ∨ (σ 0 = 3 ∧ σ 1 = 2) then 0
    else if (σ 0 = 0 ∧ σ 1 = 2) ∨ (σ 0 = 2 ∧ σ 1 = 0) ∨ (σ 0 = 1 ∧ σ 1 = 3) ∨ (σ 0 = 3 ∧ σ 1 = 1) then 1
    else 2
  have hperm (σ : Equiv.Perm (Fin 4)) :
      B (I ∘ σ) = if cls σ = 0 then g0 else if cls σ = 1 then g1 else g2 := by
    have hval : B (I ∘ σ) = B ![I (σ 0), I (σ 1), I (σ 2), I (σ 3)] := by
      congr 1; ext t; fin_cases t <;> rfl
    rw [hval]
    have h01 := σ.injective.ne (by decide : (0 : Fin 4) ≠ 1)
    have h02 := σ.injective.ne (by decide : (0 : Fin 4) ≠ 2)
    have h03 := σ.injective.ne (by decide : (0 : Fin 4) ≠ 3)
    have h12 := σ.injective.ne (by decide : (1 : Fin 4) ≠ 2)
    have h13 := σ.injective.ne (by decide : (1 : Fin 4) ≠ 3)
    have h23 := σ.injective.ne (by decide : (2 : Fin 4) ≠ 3)
    have hall : ∀ (a b c d : Fin 4), a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
        B ![I a, I b, I c, I d] =
          if (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) then g0
          else if (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) ∨ (a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1) then g1
          else g2 := by
      intro a b c d hab hac had hbc hbd hcd
      fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
        first
        | contradiction
        | (dsimp only [g0, g1, g2]
           try (rw [ite_eq_left (by decide)])
           try (rw [ite_eq_right (by decide), ite_eq_left (by decide)])
           try (rw [ite_eq_right (by decide), ite_eq_right (by decide)])
           first
           | rfl
           | exact hc _ _ _ _
           | exact hd _ _ _ _
           | exact hp _ _ _ _
           | exact (hc _ _ _ _).trans (hd _ _ _ _)
           | exact (hp _ _ _ _).trans (hc _ _ _ _)
           | exact (hp _ _ _ _).trans (hd _ _ _ _)
           | exact ((hp _ _ _ _).trans (hc _ _ _ _)).trans (hd _ _ _ _))
    have hcls : (if cls σ = 0 then g0 else if cls σ = 1 then g1 else g2) =
        if (σ 0 = 0 ∧ σ 1 = 1) ∨ (σ 0 = 1 ∧ σ 1 = 0) ∨ (σ 0 = 2 ∧ σ 1 = 3) ∨ (σ 0 = 3 ∧ σ 1 = 2) then g0
        else if (σ 0 = 0 ∧ σ 1 = 2) ∨ (σ 0 = 2 ∧ σ 1 = 0) ∨ (σ 0 = 1 ∧ σ 1 = 3) ∨ (σ 0 = 3 ∧ σ 1 = 1) then g1
        else g2 := by
      by_cases h1 : (σ 0 = 0 ∧ σ 1 = 1) ∨ (σ 0 = 1 ∧ σ 1 = 0) ∨ (σ 0 = 2 ∧ σ 1 = 3) ∨ (σ 0 = 3 ∧ σ 1 = 2)
      · simp [cls, h1]
      · by_cases h2 : (σ 0 = 0 ∧ σ 1 = 2) ∨ (σ 0 = 2 ∧ σ 1 = 0) ∨ (σ 0 = 1 ∧ σ 1 = 3) ∨ (σ 0 = 3 ∧ σ 1 = 1)
        · simp [cls, h1, h2]
        · simp [cls, h1, h2]
    rw [hcls]
    exact hall (σ 0) (σ 1) (σ 2) (σ 3) h01 h02 h03 h12 h13 h23
  simp_rw [hperm]
  have hsum : (∑ σ : Equiv.Perm (Fin 4),
      if cls σ = 0 then g0 else if cls σ = 1 then g1 else g2) =
      ((Finset.univ.filter fun σ : Equiv.Perm (Fin 4) => cls σ = 0).card : ℝ) * g0 +
      ((Finset.univ.filter fun σ : Equiv.Perm (Fin 4) => cls σ = 1).card : ℝ) * g1 +
      ((Finset.univ.filter fun σ : Equiv.Perm (Fin 4) => cls σ = 2).card : ℝ) * g2 := by
    have hsplit (σ : Equiv.Perm (Fin 4)) :
        (if cls σ = 0 then g0 else if cls σ = 1 then g1 else g2) =
        (if cls σ = 0 then g0 else 0) + (if cls σ = 1 then g1 else 0) +
        (if cls σ = 2 then g2 else 0) := by
      generalize cls σ = c
      fin_cases c <;> simp [Fin.ext_iff]
    simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul]
    ring
  rw [hsum]
  have c0 : (Finset.univ.filter fun σ : Equiv.Perm (Fin 4) => cls σ = 0).card = 8 := by decide
  have c1 : (Finset.univ.filter fun σ : Equiv.Perm (Fin 4) => cls σ = 1).card = 8 := by decide
  have c2 : (Finset.univ.filter fun σ : Equiv.Perm (Fin 4) => cls σ = 2).card = 8 := by decide
  rw [c0, c1, c2]
  have hf4 : (Nat.factorial 4 : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [hf4]
  have hg0 : B I = g0 := by dsimp only [g0]; rw [← hI]
  rw [hg0]
  ring

/-- Exact equality of the 3-term `extrinsic4` with the full `S₄` symmetrization `symTen (gram2 f x)`. -/
theorem extrinsic4_eq_symTen {f : R n → R q} {x : R n} (hf : ContDiffAt ℝ ∞ f x) :
    extrinsic4 f x = symTen (gram2 f x) :=
  three_term_eq_symTen (gram2 f x)
    (fun a b c d => Finset.sum_congr rfl fun r _ => by
      change d2 a b f x r * d2 c d f x r = d2 b a f x r * d2 c d f x r
      rw [congrFun (d2_comm hf a b) r])
    (fun a b c d => Finset.sum_congr rfl fun r _ => by
      change d2 a b f x r * d2 c d f x r = d2 a b f x r * d2 d c f x r
      rw [congrFun (d2_comm hf c d) r])
    (fun a b c d => Finset.sum_congr rfl fun r _ => by
      change d2 a b f x r * d2 c d f x r = d2 c d f x r * d2 a b f x r
      rw [mul_comm])

/-- Exact equality of `linExtrinsic4` with `symTen (linGram2 f u x)` for smooth `f, u`. -/
theorem linExtrinsic4_eq_symTen {f u : R n → R q} {x : R n}
    (hf : ContDiffAt ℝ ∞ f x) (hu : ContDiffAt ℝ ∞ u x) :
    linExtrinsic4 f u x = symTen (linGram2 f u x) :=
  three_term_eq_symTen (linGram2 f u x)
    (fun a b c d => Finset.sum_congr rfl fun r _ => by
      change d2 a b f x r * d2 c d u x r + d2 a b u x r * d2 c d f x r =
             d2 b a f x r * d2 c d u x r + d2 b a u x r * d2 c d f x r
      rw [congrFun (d2_comm hf a b) r, congrFun (d2_comm hu a b) r])
    (fun a b c d => Finset.sum_congr rfl fun r _ => by
      change d2 a b f x r * d2 c d u x r + d2 a b u x r * d2 c d f x r =
             d2 a b f x r * d2 d c u x r + d2 a b u x r * d2 d c f x r
      rw [congrFun (d2_comm hf c d) r, congrFun (d2_comm hu c d) r])
    (fun a b c d => Finset.sum_congr rfl fun r _ => by
      change d2 a b f x r * d2 c d u x r + d2 a b u x r * d2 c d f x r =
             d2 c d f x r * d2 a b u x r + d2 c d u x r * d2 a b f x r
      ring)

/-- `Psi2 f x` always lands in `ValidTarget2`. -/
theorem psi2_valid {f : R n → R q} {x : R n} (hf : ContDiffAt ℝ ∞ f x) :
    ValidTarget2 (Psi2 f x) := by
  refine ⟨fun i j => ?_, ?_⟩
  · change (∑ r : Fin q, d1 i f x r * d1 j f x r) = ∑ r : Fin q, d1 j f x r * d1 i f x r
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  · rw [show (Psi2 f x).2 = symTen (gram2 f x) from extrinsic4_eq_symTen hf]
    exact symTen_isSym _

/-- `linPsi2 f u x` always lands in `ValidTarget2` for smooth `f, u`. -/
theorem linPsi2_valid {f u : R n → R q} {x : R n}
    (hf : ContDiffAt ℝ ∞ f x) (hu : ContDiffAt ℝ ∞ u x) :
    ValidTarget2 (linPsi2 f u x) := by
  refine ⟨fun i j => ?_, ?_⟩
  · change (∑ r : Fin q, (d1 i f x r * d1 j u x r + d1 i u x r * d1 j f x r)) =
      ∑ r : Fin q, (d1 j f x r * d1 i u x r + d1 j u x r * d1 i f x r)
    exact Finset.sum_congr rfl fun _ _ => by ring
  · rw [show (linPsi2 f u x).2 = symTen (linGram2 f u x) from linExtrinsic4_eq_symTen hf hu]
    exact symTen_isSym _

/-- Exact quadratic identity in the 2-jet: `Ψ₂(f + u) = Ψ₂(f) + linPsi2(f, u) + Ψ₂(u)`. -/
theorem psi2_exact_quadratic {f u : R n → R q} {x : R n}
    (hf : Reg f x) (hu : Reg u x) :
    Psi2 (f + u) x = Psi2 f x + linPsi2 f u x + Psi2 u x := by
  apply Prod.ext
  · ext i j
    simp only [Psi2, linPsi2, metric2, linMetric2, Prod.fst_add, Pi.add_apply,
      d1_add (hf.atPt.differentiableAt (by simp)) (hu.atPt.differentiableAt (by simp))]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun _ _ => by ring
  · ext I
    have hG (J : Fin 4 → Fin n) :
        gram2 (f + u) x J = gram2 f x J + linGram2 f u x J + gram2 u x J := by
      simp only [gram2, linGram2, d2_add hf hu, Pi.add_apply]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun _ _ => by ring
    simp only [Psi2, linPsi2, extrinsic4, linExtrinsic4, Prod.snd_add, Pi.add_apply]
    rw [hG I, hG ![I 0, I 2, I 1, I 3], hG ![I 0, I 3, I 1, I 2]]
    ring

/-- Exact Gauss reconstruction of the full 2-jet Gram tensor `B(f)_{ij,kl} = ⟨∂_{ij} f, ∂_{kl} f⟩`
from `(g(f), K⁺(f))`:
`B_{ij,kl} = K⁺_{ijkl} - (1/6)(C₂(g)_{ik,jl} + C₂(g)_{il,jk})`. -/
theorem gram2_reconstruct {f : R n → R q} {x : R n} (hf : Reg f x)
    (i j k l : Fin n) :
    gram2 f x ![i, j, k, l] =
      extrinsic4 f x ![i, j, k, l] -
      (1 / 6 : ℝ) * (C2 (metric2 f) x i k j l + C2 (metric2 f) x i l j k) := by
  rw [c2_metric_eq_neg_two_detHess hf i k j l, c2_metric_eq_neg_two_detHess hf i l j k]
  unfold extrinsic4 gram2 DetHess
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have h1 : (∑ r : Fin q, d2 i l f x r * d2 k j f x r) =
      ∑ r : Fin q, d2 i l f x r * d2 j k f x r :=
    Finset.sum_congr rfl fun r _ => by rw [congrFun (d2_comm hf.atPt k j) r]
  have h2 : (∑ r : Fin q, d2 i k f x r * d2 l j f x r) =
      ∑ r : Fin q, d2 i k f x r * d2 j l f x r :=
    Finset.sum_congr rfl fun r _ => by rw [congrFun (d2_comm hf.atPt l j) r]
  have h3 : (∑ r : Fin q, d2 i j f x r * d2 l k f x r) =
      ∑ r : Fin q, d2 i j f x r * d2 k l f x r :=
    Finset.sum_congr rfl fun r _ => by rw [congrFun (d2_comm hf.atPt l k) r]
  rw [h1, h2, h3]
  ring

/-- Local equality of `Ψ₂(f)` and `Ψ₂(g)` near `x` uniquely determines the entire 2-jet Gram
tensor `B(f) = B(g)` at `x` (and hence the compatible second fundamental form). -/
theorem gram2_determined_by_psi2 {f g : R n → R q} {x : R n}
    (hf : Reg f x) (hg : Reg g x) (heq : Psi2 f =ᶠ[𝓝 x] Psi2 g) :
    gram2 f x = gram2 g x := by
  funext I
  have hI : I = ![I 0, I 1, I 2, I 3] := by ext t; fin_cases t <;> rfl
  rw [hI, gram2_reconstruct hf, gram2_reconstruct hg]
  have hmetric : metric2 f =ᶠ[𝓝 x] metric2 g := heq.mono fun _ hy => congrArg Prod.fst hy
  have hextr : extrinsic4 f x = extrinsic4 g x := congrArg Prod.snd heq.self_of_nhds
  have hc2 (a b c d : Fin n) : C2 (metric2 f) x a b c d = C2 (metric2 g) x a b c d := by
    unfold C2
    have hcomp (p q u v : Fin n) :
        d2 p q (fun y => metric2 f y u v) x = d2 p q (fun y => metric2 g y u v) x :=
      d2_congr (hmetric.mono fun _ hy => congrFun (congrFun hy u) v) p q
    rw [hcomp a c b d, hcomp b d a c, hcomp a d b c, hcomp b c a d]
  rw [hextr, hc2, hc2]

end HigherOrderPDE.HigherIsometric
end
