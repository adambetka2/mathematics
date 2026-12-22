from pathlib import Path
import argparse

from projected_moments import monos, data, grade, check

root = Path(__file__).resolve().parents[3] / 'frameworks/constraints/lean/Gromov/Physics/Projected'


def vec(strs, sep=", "):
    return "![" + sep.join(str(s) for s in strs) + "]"


def form(row, name):
    parts = []
    for k,c in enumerate(row):
        if not c:
            continue
        lead = (" - " if parts else "-") if c < 0 else (" + " if parts else "")
        c = abs(c)
        parts.append(lead + ("" if c.p == 1 else f"{c.p}*") + name(k) +
                     ("" if c.q == 1 else f"/{c.q}"))
    return "".join(parts) or "0"


def f(k):
    return f"f {k//35} {k%35}"


def generate():
    tags, A, active, code, R, H = data()
    check(len(tags) == 82 and len(code) == 26 and active == list(range(35)),
          "shape changed")
    g = [grade(tags[i]) for i in code]
    rows = [form(A[i,:],f) for i in range(A.rows)]
    coords = '\n'.join(f'  | {i} => {e}' for i,e in enumerate(rows))
    addresses = vec([f"⟨{i},{u},{v}⟩" for i,u,v in tags],",\n    ")
    inv = '\n'.join(f"  | {i},{u},{v} => {a}" for a,(i,u,v) in enumerate(tags))
    basis = vec([rows[i] for i in code],",\n    ")
    right = '\n'.join(f"  | {i//35},{i%35} => {form(R[i,:],lambda j: f'z {j}')}"
                      for i in range(R.rows) if not R[i,:].is_zero_matrix)
    source = f"""module

public import Gromov.Physics.Projected.MomentTable

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Projected.Measurements

open MomentTable

abbrev Source := Fin 4 → Fin 35 → ℝ
abbrev Values := Fin 26 → ℝ

def addr : Fin 82 → Tag :=
  {addresses}

private def find (a : Tag) : Fin 82 :=
  match a.mode.val, a.radius.val, a.parameter.val with
{inv}
  | _,_,_ => 0

set_option maxHeartbeats 3200000 in
theorem addr_injective : Function.Injective addr := by
  have h : Function.LeftInverse find addr := by
    intro i
    fin_cases i <;> rfl
  exact h.injective

def raw (f : Source) (i : Fin 82) : ℝ :=
  match i.val with
{coords}
  | _ => 0

def selected : Fin 26 → Fin 82 := {vec(code)}

def level : Fin 26 → ℕ := {vec(g)}

def basis (f : Source) : Values :=
  {basis}

theorem selected_raw (f : Source) (i : Fin 26) : raw f (selected i) = basis f i := by
  fin_cases i <;> rfl

theorem selected_grade (i : Fin 26) : grade (addr (selected i)) = level i := by
  fin_cases i <;> rfl

def assign (z : Values) (k : Fin 4) (m : Fin 35) : ℝ :=
  match k.val, m.val with
{right}
  | _,_ => 0

set_option maxHeartbeats 5000000 in
theorem assigned (z : Values) : basis (assign z) = z := by
  funext i
  fin_cases i <;> simp [basis, assign] <;> ring

set_option maxHeartbeats 5000000 in
def measure : Source →ₗ[ℝ] Values where
  toFun := basis
  map_add' u v := by funext i; fin_cases i <;> simp [basis] <;> ring
  map_smul' a v := by funext i; fin_cases i <;> simp [basis] <;> ring

theorem measure_onto : Function.Surjective measure := fun z => ⟨assign z, assigned z⟩

end Gromov.Physics.Projected.Measurements
"""
    proofs = []
    for i,tag in enumerate(tags):
        if i not in active:
            proofs.append("  · exact (Nat.not_lt_zero d hi).elim")
        elif i in code:
            proofs.append(f"  · exact h {code.index(i)} hi")
        else:
            expr = form(H[i,:],lambda k:f"basis f {k}")
            use = [k for k,c in enumerate(H[i,:]) if c]
            if len(use) == 1 and H[i,use[0]] == 1:
                k = use[0]
                proofs.append(f"  · change d < {grade(tag)} at hi\n    exact h {k} (by change d < {g[k]}; omega)")
                continue
            rw = ", ".join(f"h {k} (by change d < {g[k]}; omega)" for k in use)
            proofs.append(f"""  · change d < {grade(tag)} at hi
    calc
      _ = {expr} := by
        change {rows[i]} = _
        simp [basis]
        ring
      _ = 0 := by rw [{rw}]; ring""")
    proof = '\n'.join(proofs)
    second = f"""module

public import Gromov.Physics.Projected.Measurements

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Projected.Profile
open MomentTable Measurements Module

set_option maxHeartbeats 5000000 in
theorem sufficient (f : Source) (d : ℕ)
    (h : ∀ i, d < level i → basis f i = 0) :
    ∀ l, d < grade (addr l) → raw f l = 0 := by
  intro l hi
  fin_cases l
{proof}

theorem classified (f : Source) (d : ℕ) (hd : d ≤ 8) :
    Bounded addr (raw f) d ↔ ∀ i, d < level i → basis f i = 0 := by
  rw [bounded_iff addr_injective _ _ hd]
  refine ⟨fun h i hi => ?_, sufficient f d⟩
  rw [← selected_raw]
  exact h _ (by rw [selected_grade]; exact hi)

def ranks : Fin 9 → ℕ := ![26,24,16,15,10,8,2,2,0]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem count (d : Fin 9) : Fintype.card {{i // d.val < level i}} = ranks d := by
  fin_cases d <;> decide

theorem uniform_profile (d : Fin 9) :
    ∃ S : Submodule ℝ Source,
      (∀ f, f ∈ S ↔ Bounded addr (raw f) d.val) ∧ finrank ℝ (Source ⧸ S) = ranks d := by
  obtain ⟨S,hS,hc⟩ := measured_codim measure measure_onto (fun i => d.val < level i)
  refine ⟨S,fun f => ?_,hc.trans (count d)⟩
  rw [classified f d.val (by omega)]
  exact hS f

end Gromov.Physics.Projected.Profile
"""
    return {"Measurements":source,"Profile":second}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write",action="store_true")
    args = parser.parse_args()
    for name, result in generate().items():
        out = root / (name+".lean")
        if args.write:
            out.write_text(result)
        check(out.read_text() == result, name + ".lean differs")
        print(name + ".lean checked against the exact coefficient table.")
