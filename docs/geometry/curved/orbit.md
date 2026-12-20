# A unique ratio at a persistent point

[Statement in Lean](../../../results/gromov-42-curved-targets/lean/gromov/curved/orbit/boundary.lean) · [Local obstruction](torsion.md) · [The moving analogue](mixed.md)

Suppose a persistent obstruction as in [ResidualPoint](../../../results/gromov-42-curved-targets/lean/gromov/curved/torsion/obstruction.lean) survives, with $n\ge9$ and $q>0$. This is a necessary condition for failure when $9\le n\le2(q-s)+7$ and $q>s=n(n+1)/2$. The six entries $f_i,g_i$ vanish at the point, so they cannot be divided there. Their brackets nevertheless select a unique ratio.

Write $\Omega$ for the bracket matrix after evaluation. Its two alternating diagonal blocks are encoded by $A_i=\{f_j,f_k\}$ and $C_i=\{g_j,g_k\}$ for cyclic $i,j,k$, and its mixed block is $B_{ij}=\{f_i,g_j\}$. Put $d_i=B_{kj}-B_{jk}$. Then
$$
\Delta=d_0 C_1-d_1 C_0\ne0,\qquad
t=\frac{A_1 C_0-A_0 C_1}{\Delta},\qquad A+t d+t^2 C=0.
$$
This says the three formal differences $f_i-tg_i$, keeping $t$ fixed in the brackets, span an isotropic three-plane in the six-dimensional coefficient space. Since $\Delta\ne0$, there is no other root, including at infinity.

## The test family

The available dimension budget leaves at most two restrictions on changing $\Omega$. Propose three changes simultaneously, specified by the coefficients of $x,y,z$ in
$$
A=(-y,0,x),\qquad
B=\begin{pmatrix}z&0&x+y\\y&0&z\\x&-x&0\end{pmatrix},\qquad
C=(-y,z,x).
$$
A nonzero combination lifts. At a pole, normalize $\Omega$ and separately normalize the [twelve-coordinate functional](symbol-pair.md). Its three undifferentiated row equations leave nine coordinates, the three vectors $G,V,U$ of values on $g_i e_0,f_i e_0,-f_i e_1$. Another observation gives $A\cdot G+d\cdot V+C\cdot U=0$.

[Six identities](../../../results/gromov-42-curved-targets/lean/gromov/curved/orbit/weights.lean) express nonzero integer multiples of $x^5 U_i,y^5 U_i$ through the trace observations after at most four further actions. [Digits](../../../results/gromov-42-curved-targets/lean/gromov/curved/orbit/digits.lean) and [Certificate](../../../results/gromov-42-curved-targets/lean/gromov/curved/orbit/certificate.lean) prove the arithmetic check sound. The exponent of a monomial $x^a y^b z^{5-a-b}v_i$ is $a+6b+36i$, with base $2^{300}$. Every coefficient has absolute value below that base. A zero integer forces the lowest occupied coefficient divisible by the base, which is impossible. The proof uses exact kernel reduction. If either $x$ or $y$ survives, invariance then kills $V$ and $G$. Consequently [the only possible limit](../../../results/gromov-42-curved-targets/lean/gromov/curved/orbit/limit.lean) has $x=y=0$ and we may normalize $z=1$.

## Why the conclusion holds before specialization

The limit alone would allow a new root to appear. The denominator $\Delta$ is a unit at the limit. Use the displayed rational formula for $t$ in the original field and put $a=A+t d+t^2 C$. The identity $a_0 C_1=a_1 C_0$ holds before reduction. Recenter the moments and retain
$$
a_i G_j,\qquad V_j-tG_j,\qquad U_j-2tV_j+t^2G_j.
$$
These fifteen coordinates obey a [closed system](../../../results/gromov-42-curved-targets/lean/gromov/curved/orbit/normal.lean). If any survives in the original field, normalize this list independently at the same valuation. The first three entries vanish by the identity above. Twelve [explicit observations](../../../results/gromov-42-curved-targets/lean/gromov/curved/orbit/sample.lean) force all the rest to vanish. This contradiction proves [the common root](../../../results/gromov-42-curved-targets/lean/gromov/curved/orbit/ratio.lean). It gives a constraint on any surviving obstruction, with no assertion of existence. The [next step](layer.md) uses it to rule the obstruction out.
