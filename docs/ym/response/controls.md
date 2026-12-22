# Tests of the formulas

[Overview](../response.md) · [Vacuum equation](vacuum.md) · [Stress test](four_dimensions.md) · [Verification targets](../../../checks/targets.tsv)

From the `math` directory, with NumPy and SciPy installed, run

```sh
uv run python ym/experiments/response/rotor.py
uv run python ym/experiments/response/stress.py
./verify.sh response
```

The first two are deterministic numerical checks. The third audits the Lean results under their stated hypotheses. Neither numerical example is four-dimensional Yang–Mills data.

## An interacting compact example

[Code](../../../ym/experiments/response/rotor.py) · [Output](../../../ym/data/response/rotor.txt)

Take the radius-two $SU(2)$ rotor with conjugation-invariant readings, $u$ the scalar part of the unit quaternion and unshifted Hamiltonian $-\Delta-bu$. In each angular sector $j=0,1,2$ diagonalize multiplication by $-bu$ plus the diagonal kinetic term $(n+j)(n+j+2)/4$ in the orthogonal polynomial basis for $(1-u^2)^{j+1/2}$. The ground state lies in sector zero. We compare truncations with 36 and 54 modes per sector and check the radial vacuum equation at the quadrature nodes.

We evaluate the second energy moment spectrally and the three geometric terms by differentiation and Haar quadrature. Separately compute the two exchanges for $f=u$ by conditioning on the middle configuration $y$. Its two neighbors $x,z$ are conditionally independent. The scalar coordinates of the exchanged configurations are

$$
u_x u_y u_z + u_z\,\vec x\cdot\vec y
+u_x\,\vec y\cdot\vec z-u_y\,\vec x\cdot\vec z
\ \pm\ (\vec x\times\vec y)\cdot\vec z.
$$

Their squares require only the first two moments of the neighbors. This explains why angular sectors one and two enter even though the final reading is invariant.

For $b=0$ the centered, unnormalized $u$ gives $M_2=9/64$, $\mathcal B=3/64$, $\mathcal R=3/32$ and $\mathcal V=0$. For $b=2$ the direct vacuum term is $0.076699846$ and the exchange estimate at $h=0.000390625$ is $0.076608671$. The largest difference across all four columns decreases at each of the five step sizes. Comparing different readings in the **same** interacting vacuum after centering and normalizing gives

| Reading | Second moment | Bending | Group curvature | Vacuum contribution |
| --- | ---: | ---: | ---: | ---: |
| $u$ | 2.92969 | 1.11225 | 0.84436 | 0.97308 |
| $(1-u)^2$ | 3.11577 | 1.53598 | 0.85462 | 0.72517 |
| $(1-u)^4$ | 5.12437 | 3.74557 | 1.06705 | 0.31175 |
| $(1-u)^8$ | 10.05757 | 9.44791 | 1.49794 | −0.88829 |

The most negative vacuum contribution here accompanies the **largest** total second moment. A negative contribution alone gives no evidence for a soft excitation.

## A trace signal can miss the edge

[Code](../../../ym/experiments/response/stress.py) · [Output](../../../ym/data/response/stress.txt)

First test the operator optimum on a rotated five-dimensional spectrum containing a vacuum. Then generate positive kinematic stress spectra. With a common factor $30\pi$ removed, a shell of mass $\mu$ gives, using modified Bessel functions,

$$
D_\mu(t)=\frac{\mu^3}{t^3}K_3(\mu t),\qquad
K_\mu^{\mathrm{stress}}(t)=\frac{\mu^5}{t}K_1(\mu t).
$$

A scalar shell has $X=3K^{\mathrm{stress}}/5$, a tensor shell $Y=K^{\mathrm{stress}}$. For zero mass $D_0=8/t^6$ and both stress contributions vanish. At $h=0.7$ we compare the weighted difference with independent quadrature of the second derivative against a triangular window.

* With a single scalar of mass one and $h=1$, the normalized trace signal at $t=100000$ is $0.135328517$. The predicted limiting value is $e^{-2}=0.135335283$.
* With a scalar shell at mass one and a spin-two shell at $0.4$, the trace lower bound is already below $3\times10^{-7}$ at $t=25$. The full weighted difference tends to $(1-e^{-0.28})^2$.
* Add a massless contribution of weight $10^{-14}$ to a unit scalar shell. At $t=25$ the difference changes from $0.221196332$ to $0.221196058$. At $t=50$ the values are $0.236622123$ and $0.000013782$. The true lower edges are one and zero. A long apparent plateau is compatible with a gapless spectrum.

These spectra test the kinematics only. We have not constructed local gauge theories realizing them.

## The order of limits

For $D_n(t)=e^{-t}+e^{-t/n}/n$, each fixed $t$ gives $D_n(t)\to e^{-t}$, whose edge is one. Taking the large-time limit first gives edge $1/n$, which tends to zero. This explicit example explains why convergence of separated correlators justifies the fixed-time limit in the [refinement theorem](four_dimensions.md#the-cancellation-required-by-refinement) and leaves the exchange of limits open.
