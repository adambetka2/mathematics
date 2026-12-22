from pathlib import Path
import argparse

import sympy as sp

from projected_moments import data, grade, powers, t
from projected_fields import root, vec


def module(imports,body):
    return f"""module

{chr(10).join("public import Gromov.Physics.Fixed."+s for s in imports.split())}

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Fixed
open Finset MeasureTheory
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace
open Einstein.Augmented Gromov.Targets Gromov.Nash
open scoped Matrix Topology
open Einstein.SharpCost Shrinking Projected.Measurements Frames
open Projected Projected.Bridge Projected.Transfer Projected.Channels
open CostLaw

set_option maxHeartbeats 3200000
set_option maxRecDepth 4096

{body.strip()}

end Gromov.Physics.Fixed
"""


def slices(tags):
    rows = []
    for i in range(10):
        terms = []
        for u in range(11):
            a = [("" if v==0 else "t*")+f"w {l}" for l,(k,b,v) in enumerate(tags[:35]) if k==i and b==u]
            terms.append(" + ".join(a) or "0")
        rows.append(vec(terms))
    arr = "![" + ",\n    ".join(rows) + "]"
    return module("Scalar", f"""def row (w : Fin 82 → ℝ) (t : ℝ) : Fin 10 → Fin 11 → ℝ :=
  {arr}

theorem grouped (w : Fin 82 → ℝ) (t : ℝ) (i : Fin 10) (s : ℝ) :
    sumPoly (row w t i) s = short w i s t := by
  unfold sumPoly short
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  fin_cases i <;> norm_num [row,addr] <;> ring""")



def certificate(tags,A,fixed):
    pre = "centre" if fixed==0 else "off"
    param = "" if fixed==0 else " (t : ℝ)"
    cond = "" if fixed==0 else " (ht : t ≠ 0)"
    co = "" if fixed==0 else ",ht"
    a = "" if fixed==0 else " t"
    v = str(fixed)
    h = {}
    for j,(k,u,b) in enumerate(tags[:35]):
        g = (10 if fixed==0 and powers[k] else 8)-u
        if g<=0:
            continue
        key = (-g,k,u)
        h[key] = h.get(key,sp.zeros(1,140)) + A[j,:]*fixed**b
    keys = [k for k in sorted(h) if not h[k].is_zero_matrix]
    B = sp.Matrix.vstack(*(h[k] for k in keys))
    code = list(B.T.rref()[1])
    H = B[code,:]
    cols = list(H.rref()[1])
    n = len(code)
    R = H[:,cols].inv()
    mix = B[:,cols]*R
    if not (mix*H-B).applyfunc(sp.cancel).is_zero_matrix:
        raise ArithmeticError("reconstruction")
    levels = [-keys[l][0] for l in code]
    def entry(key):
        _,i,u=key
        return " + ".join(("" if b==0 else f"{v}*")+f"raw f {j}"
                         for j,(k,r,b) in enumerate(tags[:35]) if k==i and r==u)
    pick = [entry(keys[l]) for l in code]
    pick = "!["+",\n    ".join(pick)+"]"
    pivots = []
    for j,c in enumerate(cols):
        parts = [f"({str(sp.factor(q)).replace('**','^')})*z {b}" for b,q in enumerate(R[j,:]) if q]
        pivots.append(f"  | {c//35},{c%35} => "+" + ".join(parts))
    necessary = []
    sufficient = []
    for l in code:
        g,i,u = keys[l]
        necessary.append(f"    · exact h {i} {u} (by change d < {-g} at hd; norm_num [index{co}]; omega)")
    for i in range(10):
        for u in range(11):
            g = (10 if fixed==0 and powers[i] else 8)-u
            key = (-g,i,u)
            hd = f"change d + {u} < index {i} {v} at hd; norm_num [index{co}] at hd"
            if g<=0:
                sufficient.append(f"    · {hd} <;> omega")
                continue
            if key not in keys:
                sufficient.append("    · simp [row]")
                continue
            p = keys.index(key)
            if p in code:
                sufficient.append(f"    · exact h {code.index(p)} (by change d < {g}; {hd}; omega)")
                continue
            extra = [(b,q) for b,q in enumerate(mix[p,:]) if q]
            if any(levels[b]<g for b,q in extra):
                raise ArithmeticError("filtration")
            lines=[f"    · {hd}"]
            lines += [f"      have h{b} := h {b} (by change d < {levels[b]}; omega)" for b,_ in extra]
            lines += [f"      norm_num [row,raw,{pre}Pick] at "+' '.join('h'+str(b) for b,_ in extra)+" ⊢",
                    "      linarith only ["+",".join(f"h{b}" for b,q in extra)+"]"]
            sufficient.append("\n".join(lines))
    counts = [sum(x>d for x in levels) for d in range(9)]
    simp = "simp ["+pre+"Pick] <;> norm_num [raw] <;> ring"
    right = f"simp [{pre}Measure,{pre}Pick] <;> norm_num [{pre}Assign,raw] <;> "+("field_simp <;> " if a else "")+"ring"
    app = " ht" if cond else ""
    return module("Solution",f"""set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

def {pre}Level : Fin {n} → ℕ := {vec(map(str,levels))}

def {pre}Pick{param} (f : Source) : Fin {n} → ℝ :=
  {pick}

def {pre}Measure{param} : Source →ₗ[ℝ] (Fin {n} → ℝ) where
  toFun := {pre}Pick{a}
  map_add' f g := by funext l; fin_cases l <;> {simp}
  map_smul' c f := by funext l; fin_cases l <;> {simp}

def {pre}Assign{param} (z : Fin {n} → ℝ) (k : Fin 4) (m : Fin 35) : ℝ :=
  match k.val, m.val with
{chr(10).join(pivots)}
  | _,_ => 0

theorem {pre}Onto{param}{cond} : Function.Surjective ({pre}Measure{a}) := by
  intro z
  refine ⟨{pre}Assign{a} z, ?_⟩
  funext l
  fin_cases l <;> {right}

theorem {pre}Criterion{param}{cond} (f : Source) (d : ℕ) :
    Allowed f {v} d ↔ ∀ l, d < {pre}Level l → {pre}Measure{a} f l = 0 := by
  change _ ↔ ∀ l, d < {pre}Level l → {pre}Pick{a} f l = 0
  constructor
  · intro h l hd
    fin_cases l
{chr(10).join(necessary)}
  · intro h i u hd
    fin_cases i <;> fin_cases u
{chr(10).join(sufficient)}

theorem {pre}Count (d : Fin 9) :
    Fintype.card {{l // d.val < {pre}Level l}} = ({vec(map(str,counts))} : Fin 9 → ℕ) d := by
  fin_cases d <;> decide

theorem {pre}Ranks{param}{cond}{"" if not a else " (ha : |t| ≤ 1)"} (d : Fin 9) :
    ∃ S : Submodule ℝ Y, (∀ f, f ∈ S ↔ CostAt f {v} d.val) ∧
      Module.finrank ℝ (Y ⧸ S) = ({vec(map(str,counts))} : Fin 9 → ℕ) d := by
  have he : Function.Surjective (({pre}Measure{a}).comp Moments.table) :=
    ({pre}Onto{a}{app}).comp Moments.table_onto
  obtain ⟨S,hS,hq⟩ := MomentTable.measured_codim _ he (fun i => d.val < {pre}Level i)
  refine ⟨S,fun f => ?_,hq.trans ({pre}Count d)⟩
  rw [cost_iff _ {("ha" if a else "(by norm_num)")} d.val,{pre}Criterion{a}{app}]
  exact hS f""")



def pair(tags,code):
    lines=[]
    for j,l in enumerate(code):
        i,u,b=tags[l]
        g=grade(tags[l])
        if g<=1:
            lines.append(f"  · change d + 1 < {g} at h; omega")
            continue
        lines.append(f"  · change d + 1 < {g} at h")
        lines.append(f"    have a := h₀ {i} {u} (by norm_num [index]; omega)")
        if b:
            lines.append(f"    have b := h₁ {i} {u} (by norm_num [index]; omega)")
            lines.append("    norm_num [row,selected] at a b ⊢")
            lines.append("    linarith")
        else:
            lines.append("    simpa [row,selected] using a")
    return module("Estimate",f"""theorem pair (f : Source) (d : ℕ) (h₀ : Allowed f 0 d) (h₁ : Allowed f 1 d) :
    ∀ j, d + 1 < level j → basis f j = 0 := by
  intro j h
  rw [← selected_raw]
  fin_cases j
{chr(10).join(lines)}""")


def generate():
    tags,A,active,code,*_=data()
    if active!=list(range(35)) or any(q[2]>1 for q in tags[:35]):
        raise ValueError("unexpected active set")
    yield "Slices",slices(tags)
    yield "Centre",certificate(tags,A,0)
    yield "Outside",certificate(tags,A,t)
    yield "Pair",pair(tags,code)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write", action="store_true")
    write = p.parse_args().write
    for name, body in generate():
        out = root/f"Fixed/{name}.lean"
        if write:
            out.write_text(body,encoding="utf-8")
        elif out.read_text(encoding="utf-8") != body:
            raise ValueError(f"{name} has changed")
        print("wrote" if write else "matched",name)
