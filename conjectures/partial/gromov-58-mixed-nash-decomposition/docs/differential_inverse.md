# Differential inverses for mixed squares

[Gromov, items 57 and 58, p. 50](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=50) asks for global metric decompositions. Consider the differential inverse question from this folder, with $a$ potentials each carrying its own weight and $b$ ordinary potentials. The exact target is `Wave3.Mixed.Adjoint.DifferentialThreshold`. For every $n\ge1$, the existence on some nonempty open chart of smooth data with a finite order linear differential right inverse should be equivalent to $2a+b>n(n+1)/2$. Ask also for strictly positive weights. This would give sharp local existence for the linearized problem, a different condition from representing all metrics.

The existing proofs give necessity, the equivalence in dimension two without the sign condition, and some sufficient cases in all dimensions. The literature search is shared with [grouped pullbacks](../../gromov-75-weighted-pullbacks/docs/jet_interior.md). I found no general sufficient result for this question.

Try the adjoint on a finite box at a point of maximal rank. A stress in its kernel has to be compatible with every variation of the coefficients. Vary weighted potentials, then weights, and ordinary potentials. If some weighted gradient is killed by the stress, exploit the symmetry between weighted potentials and use the equations on the remaining directions.

## Fixed weighted directions

Choose the weighted potentials linear with gradients $U_i$. Impose the algebraic constraints $E(U_i,U_i)=0$ on every coefficient of a stress $E$. The remaining adjoint is linear in the independent weights and ordinary potentials. At a maximal rank point variations recover all ordinary rows if $E(0)\ne0$ and all weight rows with $E(0)U_i\ne0$. Let $J$ be the remaining indices. Choose the gradients so the original squares and the mixed forms $e_l\otimes U_i+U_i\otimes e_l$ for $i\in J$ are independent whenever $|J|\le\min(n-1,s-a)$. Also any $n$ gradients should span. Then the rows in $J$ are jointly onto by varying $E$ in the distinguished direction $l$. This forces the whole map onto, contradicting the dimension gap.
