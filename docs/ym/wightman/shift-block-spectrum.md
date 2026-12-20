# Counting low Wilson transfer levels before the physical scale

[Rectangle estimates](shift-block-rectangles.md) · [Pressure criterion](thermal-calibration.md) · [Boundary problem](shift-edge.md) · [Opposite slices](opposite-bounds.md)

These are consequences of the paper estimates for the actual Wilson integral. They use **all** the positive physical transfer eigenvalues. The statements below apply to every sequence
$$
      \beta\to\infty,\qquad L\to\infty,\qquad
                   \log(3L)\le c\beta
$$
for a sufficiently small fixed $c>0$. No integer block-ratio restriction on $L$ is needed. The spatial torus has side $L$ links, and the eigenvalues $\lambda_0\ge\lambda_1\ge\cdots$ are for a one-link time advance. The kernel is continuous and strictly positive on the compact spatial configuration space, by the Wilson electric and magnetic factors and the gauge average. Thus its top eigenvalue is simple. Count positive eigenvalues with multiplicity. Write
$$
          E_i=L\log(\lambda_0/\lambda_i),\qquad
          B_L=\beta-\sigma\log L,\qquad
          N_L=C_0 B_L^{d/2}(\log B_L)^{\mathbf1_{d=3}},\qquad a=3d/2.
$$
Here $C_0$ includes the **full** flat-sector factor of [the torus calculation](shift-thermal.md#2-assembly-from-the-gauge-charts), and $\sigma$ uses the normalized trace in the Wilson exponent.

## 1. Levels on the scale of the box

For every fixed $0<u<2\pi$,
$$
      \boxed{\quad
       \#\{i:0<E_i\le u\}=(1+o(1))N_L\,\frac{u^{a}}{\Gamma(1+a)}.
      \quad}                                                        \tag{1}
$$
In particular $E_1\to0$, and so does each fixed $E_i$. The whole limiting count divided by $N_L$ up to any fixed $u>0$ is
$$
 \frac1{\Gamma(1+a)}
 \sum_{(h_n)}
         \left(\prod_n {2d-1+h_n\choose h_n}\right)
         \left(u-2\pi\sum_n h_n |n|\right)_+^a .                     \tag{2}
$$
The sum runs over finitely supported nonnegative integers on $\mathbb Z^3\setminus\{0\}$. Only finitely many contribute. The count is for the original gauge-invariant transfer, without an assumed effective Hamiltonian for the constant modes.

Indeed (1)–(2) of [the rectangle note](shift-block-rectangles.md#1-statement) give for each fixed positive integer $k$
$$
    \lim \frac{1}{N_L}\sum_i e^{-k E_i}
          = k^{-a}\prod_{n\ne0}(1-e^{-2\pi k|n|})^{-2d}.              \tag{3}
$$
The contribution of the simple top is $1/N_L\to0$. Expand the product by the ordinary binomial series and use the gamma integral. The right side is the Laplace transform at $k$ of the measure with cumulative distribution (2). For rigor in inverting (3), push all measures to $[0,1]$ by $x=e^{-E}$ after weighting by $e^{-E}$. The resulting finite measures have convergent masses and every polynomial moment converges by (3). Polynomial approximation gives weak convergence. The limiting distribution in (2) has no atoms at finite energies. Undo the bounded weight on $[e^{-u},1]$ to obtain convergence of the indicated counts. This proves (1).

[Levels.recover](../../../ym/lean/ym_mass_gap/shift/levels.lean) checks the inversion step in Lean. It accepts a sequence of summable lists in $[0,1]$ (zero padding allowed), a positive normalization, convergence of every normalized power sum as in (3) and a finite limiting measure with no atom at the chosen positive threshold. It returns convergence of the actual normalized counts, with multiplicities. The Wilson trace estimates and the evaluation of the limiting measure above are paper arguments.

The small value of $E_1$ is a statement in units of **this spatial box**. On the [published mesh](shift-running.md#2-inputs-from-the-constructed-history) these boxes have physical length $L/D_N\to0$. The associated physical energies carry the additional factor $D_N/L$, which diverges. Formula (1) does not give massless states in the continuum.

## 2. Consequences for the two thermal tests

Use $Z(L,k)$ and $D(k)$ as in the rectangle note. The symmetric and rectangular defects, both at the same Wilson coefficient, obey
$$
 \begin{split}
   81\log Z(L,1)-\log Z(3L,1)
           &=80\log N_L-80d\log D(1)+o(1),\\
   2\log Z(3L,1/3)-\log Z(3L,2/3)
           &=\log N_L+d\log\frac{D(2/3)}{D(1/3)^2}+o(1).
 \end{split}                                                        \tag{4}
$$
In both formulas use $N_{3L}/N_L\to1$ and the common bulk term. This gives logarithmic divergence in both tests, with leading coefficients $40d$ and $d/2$ in front of $\log B_L$. In the [pressure notation](thermal-calibration.md#2-a-ladder-on-the-actual-mesh-sequence) take $L=2t$. Any sequence of passing lengths tending to infinity must have $\log(6t)>c\beta$ eventually. In particular for the first pressure crossing $B(t)$ defined there,
$$
                         B(t)\le c^{-1}\log(6t)
$$
for all sufficiently large $t$, by evaluating the pressure at that inverse coupling. This does not require pressure monotonicity in $\beta$.

For the opposite-slice experiment take $L$ even, spatial side $3L$, total time $L$, and place the slices $L/2$ links apart. In the notation of [the Hellinger comparison](opposite-bounds.md#1-what-calibration-measures) the squared top singular weight $s^2$ of the normalized half-amplitude is the reciprocal of the total top-normalized trace at time $L$. By (1) and (2) of the rectangle note,
$$
          s^2=\frac{ D(1/3)^d e^{d\gamma_*/3}+o(1)}{N_L}.
$$
Hence $1-h$ lies between $s^3$ and $s$ and the squared Hellinger distance $h$ tends to one. The joint and product slice laws are asymptotically perfectly distinguishable here. Calibration seeks a scale where this ceases to be true.

