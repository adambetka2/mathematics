# Tests that separate the claims

[Summary](../feedback.md) · [Code](../../../ym/experiments/feedback/checks.py) · [Output](../../../ym/data/feedback/checks.txt)

These are analytic controls and deterministic finite computations. They test the arguments and their converses. They contain no Monte Carlo evidence for a four-dimensional continuum gap.

## A direction can cost more than the gap

The finite rotor uses the eight unit quaternions $Q_8=\{\pm1,\pm i,\pm j,\pm k\}$. Take $H=I-P+V-E_0$. The central jump probabilities at each of $\pm i,\pm j,\pm k$ are respectively $0.25,0.15,0.10$. The diagonal potential on $1,-1,\pm i,\pm j,\pm k$ takes values $-0.85,0.85,0.18,0.07,0.27$. We center and normalize the real part of the quaternion in the vacuum law.

We diagonalize the eight-by-eight Hamiltonian and sum all 512 three-slice weights. This is a finite jump process, distinct from the Lie-group diffusion in the [derivation](infinitesimal.md). The same squeeze works since two nontrivial jumps on successive increments have probability $O(h^2)$.

| Half-width $h$ | Exchange $J_h/(4h)$ | Residual $F_h/h$ | Endpoint average $B_h/h$ |
|---:|---:|---:|---:|
| 0.5 | 0.395324 | 0.800418 | 0.819026 |
| 0.02 | 0.836983 | 0.864050 | 0.864097 |
| 0.00016 | 0.863982 | 0.864203 | 0.864203 |

The energy of this direction is $0.864203$. The first positive eigenvalue is $0.797562$. The difference is why the low-energy filtering step matters.

## Fluctuation amplitude alone gives no gap

A centered unit-variance stationary Gaussian Markov mode with correlation $e^{-m|t|}$ has conditional mean $a(L+R)/(1+a^2)$ at the middle, where $a=e^{-mh}$. Its conditional variance is

$$
F_h=1-\frac{2a^2}{1+a^2}=\tanh(mh).
$$

The [fixed-length bound](lattice.md) is saturated. All modes have equal variance. An independent collection with $m_n\downarrow0$ has no positive lower energy floor although each direction in this sequence has a positive rate.

## A large transfer gap can coexist with predictable middles

The lower bound on **every** two-boundary residual at one fixed step is stronger than a gap for general discrete-time systems. Here is a control using standard [projective-plane polarity graphs](https://arxiv.org/abs/1601.05058).

For each prime $q$, use the $N=q^2+q+1$ projective points of $\mathbb F_q^3$. Let $B_{ij}=1$ if the representatives have zero dot product, retaining loops. Each vertex has $q+1$ incident points and any two distinct vertices have a unique common neighbor, by intersecting the two orthogonal planes. Thus $B^2=qI+\mathbf1\mathbf1^\top$.

Take $c=\sqrt q+1$, $T=(B+cI)/(q+1+c)$. The stationary law is uniform. The transfer is symmetric, positive definite, and on centered functions

$$
\|T\|\le\frac{2\sqrt q+1}{q+1+c}\longrightarrow0.
$$

Draw a stationary path of two steps. If neither step used the extra holding component and the endpoints differ, the middle is the unique common neighbor of the endpoints. A predictor that selects the common neighbor when possible and any point otherwise fails with probability at most

$$
\frac{2c}{q+1+c}+\frac1{q+1}.
$$

The last term comes from returning to the start in two pure graph steps. For a centered unit test taking equally many values $\pm\sqrt{N/(N-1)}$ and a single zero, the residual is bounded above by that probability times $4N/(N-1)$. It tends to zero, even as the one-step norm on centered states goes to zero.

One may put these chains on independent coordinates of **one** stationary product chain. On any finite-coordinate cylinder, the orthogonal decomposition into constants and centered factors bounds the norm on centered functions by $\sup_q(2\sqrt q+1)/(q+1+c)<1$. Cylinder functions are dense. A sequence of single-coordinate tests still has residual tending to zero since the other coordinates carry no information about that middle. This disproves the converse for discrete transfers. It does not assert that this chain has a continuous-time Markov embedding or a Yang–Mills interpretation.

## Several blocks can encode one joint reading

The independent-sign experiment in [blocks.md](blocks.md) distinguishes a delocalized sum from a product. For twelve inputs the raw sum of squared flips divided by four equals $12$ for the product, while its variance is $1$. The sum of projected changes is zero. A lower bound based only on individual projected readings can therefore miss a physical joint signal.

## What becomes of the trace anomaly?

In the Euclidean convention of [Suzuki, equation 2.15](https://arxiv.org/pdf/1304.0533#page=5), with the coupling in front of the gauge action, the vacuum-subtracted trace away from contact terms is

$$
\Theta=-\frac{\beta_g(g)}{2g^3}[F^a_{\rho\sigma}F^a_{\rho\sigma}]_R,\qquad
\beta_g(g)=\mu\frac{dg}{d\mu}.
$$

On a running branch, up to scheme normalization, $\Lambda=\mu\exp(-\int^g du/\beta_g(u))$ is invariant under the flow by differentiation. This $\beta_g$ is distinct from the bare lattice parameter. The trace measures scale breaking. Dimensional transmutation supplies a unit in which to express an energy. Even if $m=C\Lambda$, the argument has not shown $C>0$.

The [stress calculation](../bending/quantum_rigidity.md) gives $tM=4+A+B$ and $\dot A=AB-\mathcal Q$ under its conservation and spectral assumptions. An anomalous response in $A$ can be offset by the invisible variance $\mathcal Q$. The [massless scalar control](../bending/quantum_tests.md) illustrates cancellation for a particular stress choice. It does not reproduce the Yang–Mills anomaly. The bridge calculation has a different advantage. Once its law is fixed, a single positive lower estimate on a sum of squares in the late states cannot be canceled by a second term of opposite sign. Deriving that lower estimate remains the hard step.
