import argparse
import sympy as sp

from projected_fields import root, module, vec, fun, expr
from projected_channels import model, weights
from projected_uniform import blocks
from constraint_cost import coords, t


def mat(v):
    return vec(vec(expr(s) for s in row) for row in v.tolist())


dif = """simp (disch := fun_prop) only [pow_succ, pow_zero, div_eq_mul_inv, pderiv_add, pderiv_sub,
      pderiv_neg, pderiv_mul, pderiv_coord, pderiv_const]"""


def derivatives(i, j, F):
    n = F[0,i]
    g = [n.diff(k) for k in coords]
    h = sp.Matrix(g).jacobian(coords)
    v = sp.Matrix(F[1:,i]).jacobian(coords).T
    return f"""private def grad{j} : Frames.Field (Vec 3) := {fun(vec(expr(s) for s in g))}
private def h{j} : Frames.Field (SMat 3) := {fun(mat(h))}
private def z{j} : Frames.Field (SMat 3) := {fun(mat(v))}

private lemma grad{j}_eq (t : ℝ) (x : Vec 3) (a : Fin 3) :
    pderiv a (f{i}.n{j} t) x = grad{j} t x a := by
  simp only [f{i}]
  {dif}
  fin_cases a <;> simp [grad{j}] <;> (try left) <;> ring

private lemma h{j}_eq (t : ℝ) (x : Vec 3) (a b : Fin 3) :
    hes f{i}.n{j} t x a b = h{j} t x a b := by
  change pderiv a (fun y => pderiv b (f{i}.n{j} t) y) x = _
  simp only [grad{j}_eq]
  fin_cases b <;> simp [grad{j}] <;>
    {dif} <;>
    fin_cases a <;> simp [h{j}] <;> (try left) <;> ring

private lemma z{j}_eq (t : ℝ) (x : Vec 3) (a b : Fin 3) :
    jac f{i}.v{j} t x a b = z{j} t x a b := by
  unfold jac
  fin_cases b <;> simp [f{i}] <;>
    {dif} <;>
    fin_cases a <;> simp [z{j}] <;> (try left) <;> ring"""


def weighted(i):
    u, _, errors, *_ = model()
    A, B = [M.diff(u[i]).applyfunc(lambda q: sp.cancel(q / weights[i])) for M in errors[3]]
    return f"""private def aa : Frames.Field (SMat 3) := {fun(mat(A))}
private def bb : Frames.Field (SMat 3) := {fun(mat(B))}

theorem weighted{i} : Weighted f{i} {i} := by
  refine ⟨fun w => (aa w.1 w.2, bb w.1 w.2), ?_, ?_⟩
  · apply Continuous.prodMk <;>
      refine continuous_pi fun a => continuous_pi fun b => ?_
    all_goals fin_cases a <;> fin_cases b <;> simp [aa,bb] <;> fun_prop
  · intro t x
    apply Prod.ext
    · funext a b
      change a1 f{i} t x a b = Projected.Channels.weights t {i} * aa t x a b
      fin_cases a <;> fin_cases b <;>
        simp only [a1,rev,curvature,polar,drift,tr,Fin.sum_univ_three,h3_eq,z2_eq,z1_eq] <;>
        simp [aa,Projected.Channels.weights,f{i},h3,z1,z2,baseK,baseD,vacDKFormula,firstK,firstD,matOne] <;> ring
    · funext a b
      change b2 f{i} t x a b = Projected.Channels.weights t {i} * bb t x a b
      fin_cases a <;> fin_cases b <;>
        simp only [b2,stress,tr,Fin.sum_univ_three,z3_eq] <;>
        simp [bb,Projected.Channels.weights,f{i},z3,baseK,firstK,secondK,matOne] <;> ring"""


def identities(i, F):
    parts = ["""set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false""",*(derivatives(i,j,F[j]) for j in range(1,4 if i>=6 else 3))]
    parts.append(f"""theorem cancels{i} : Cancels f{i} := by
  constructor <;> intro t x a b
  · rw [h1_eq]
    fin_cases a <;> fin_cases b <;> rfl
  · fin_cases a <;> fin_cases b <;>
      simp only [a0,rev,curvature,drift,tr,Fin.sum_univ_three,h2_eq,z1_eq] <;>
      simp [f{i},h2,z1,baseK,baseD,vacDKFormula,matOne] <;> ring
  · fin_cases a <;> fin_cases b <;>
      simp only [b0,stress,tr,Fin.sum_univ_three,z1_eq] <;>
      simp [f{i},z1,baseK,matOne] <;> ring
  · fin_cases a <;> fin_cases b <;>
      simp only [b1,stress,tr,Fin.sum_univ_three,z2_eq] <;>
      simp [f{i},z2,baseK,firstK,matOne] <;> ring""")
    if i>=6:
        parts.append(weighted(i))
    return module(["Defect.Jets",f"Frames.Mode{i}"],"\n\n".join(parts),"Defect").replace(
        "Measurements Sensors","Measurements Sensors Frames Obstruction").replace(
        "frameworks/constraints/experiments/projected_fields.py","frameworks/constraints/experiments/projected_cancel.py")


def generate():
    F = blocks()
    for i in range(10):
        yield f"Defect/Mode{i}.lean", identities(i,F)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write", action="store_true")
    write = p.parse_args().write
    for name, body in generate():
        out = root/name
        if write:
            out.write_text(body,encoding="utf-8")
        elif out.read_text(encoding="utf-8") != body:
            raise ValueError(f"{name} has changed")
        print("wrote" if write else "matched",name)
