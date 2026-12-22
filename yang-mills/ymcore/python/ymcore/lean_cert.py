from fractions import Fraction
import math


def rational_up(x, denominator=10**6):
    return Fraction(math.ceil(Fraction(x) * denominator), denominator)


def rational_down(x, denominator=10**6):
    return Fraction(math.floor(Fraction(x) * denominator), denominator)


def lean_number(q, kind="ℚ"):
    q = Fraction(q)
    return f"({q.numerator} : {kind})" if q.denominator == 1 else f"({q.numerator} / {q.denominator} : {kind})"


def export_lean_certificate(values, checks, namespace, out_path, imports=("Mathlib.Tactic.NormNum", "Mathlib.Algebra.Order.Field.Rat"), kind="ℚ"):
    if not values or not checks:
        raise ValueError("a certificate needs values and checks")
    lines = ["module", ""]
    lines += [f"public import {name}" for name in imports]
    lines += ["", "@[expose] public section", "noncomputable section", "", "set_option autoImplicit false", "", f"namespace {namespace}", ""]
    lines += [f"def {name} : {kind} := {lean_number(value, kind)}" for name, value in values.items()]
    lines += ["", "theorem checked :", "    " + " ∧\n    ".join(f"({check})" for check in checks) + " := by"]
    lines += [f"  norm_num [{', '.join(values)}]", "", f"end {namespace}", ""]
    text = "\n".join(lines)
    with open(out_path, "w") as f:
        f.write(text)
    return text
