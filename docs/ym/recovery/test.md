# One stress correlation, one test per box

[Overview](../recovery.md) · [Threshold proof](ward.md) · [Slab estimate](slabs.md)

## Choose the local experiment once

Fix a physical time step $b>0$. Use the actual continuum energy-density label and its renormalized lattice representatives. Take a nonnegative smooth unit-integral temporal function $g$ supported strictly inside $(0,b)$ and a real smooth spatial bump $u$ of integral one. All bumps are compactly supported. Set $u_\ell(x)=\ell^{-d}u(x/\ell)$, $\widetilde u_\ell(x)=u_\ell(-x)$ and
$$
h(x)=\int_1^2(u_\ell *\widetilde u_\ell)(x)\,d\ell .
$$
Then $\widehat h(k)=\int_1^2|\widehat u(\ell k)|^2\,d\ell>0$ for every finite real $k$. Vanishing at one $k$ would force an entire function of $\ell$ to vanish identically, contradicting $\widehat u(0)=1$. This avoids accidentally removing a spectral edge.

Write $B$ for the Euclidean $T_{00}$ insertion smeared against $g(t)h(x)$, $B_j$ for translation by $jb$, $G_j=B_j-B_{j+1}$, and $\Theta$ for time reflection with conjugation. The component is reflection even. Measure

$$
D_j=\langle(\Theta G_j)G_j\rangle
=C(2jb)-2 C((2j+1)b)+ C((2j+2)b),\qquad C(t)=\langle(\Theta B)B(t)\rangle . \tag{1}
$$

There are no coincident insertions, even at $j=0$. No subtraction of an unknown one-point function is required. These are unnormalized measurements of a **fixed** physical test as the cutoff changes.

## Which threshold does this measure?

In a reconstructed pure phase $\xi$ let $\rho_\xi$ be the positive joint energy-momentum two-point measure of the energy density, allowing a vacuum atom. The ordered Euclidean two-point formula gives
$$
D_j^\xi=\int e^{-2jbE}(1-e^{-bE})^2
  \left|\int g(t)e^{-tE}\,dt\right|^2
  |\widehat h(k)|^2\,d\rho_\xi(E,k). \tag{2}
$$
This uses only separated tests and the Fourier–Laplace continuation of the two-point distribution. The exponential damping from the support of $g$ and the spectrum condition ensure finiteness. All weights at positive energy are strictly positive. Denote the lower positive support edge of $\rho_\xi$ by $M_\xi$, using $+\infty$ for empty positive support. The time difference kills exactly the zero-energy part.

A lower support bound $M_\xi>0$ also applies to the centered vacuum vector of **any** compact Minkowski smearing of this field, by the spectral measure formula with the squared Fourier transform of the smearing. In particular it applies to the unit-integral test in [the threshold argument](ward.md), which gives
$$
M_\xi/2\ \le\ m_\xi\ \le\ M_\xi . \tag{3}
$$
Here $m_\xi$ is the bottom of the full positive energy spectrum. The upper bound follows because the local two-point measure is supported on that spectrum. A nontrivial phase satisfying the Ward hypotheses has nonempty positive support.

For a mixture $D_j=\int D_j^\xi\,d\nu(\xi)$, (2) is a positive moment sequence in $x=e^{-2bE}\in[0,1]$. Thus
$$
\lim_{j\to\infty}D_j^{1/j}=\lim_{j\to\infty}D_{j+1}/D_j
=\exp(-2b\,\operatorname*{ess\,inf}_\xi M_\xi) . \tag{4}
$$
Assume $D_0>0$. The root limit follows by comparing with the mass of every interval touching the top of the support. Cauchy–Schwarz makes the ratios nondecreasing and their geometric mean gives the root limit. For a mixture it suffices to integrate the positive moments, or use (2) phase by phase with Fatou's lemma. If every fixed $D_j^\xi$ is continuous in the phase parameter and $\nu$ has full support, the essential lower bound is an actual lower bound in **every** phase. Indeed the inequalities $D_{j+1}^\xi\le qD_j^\xi$ then extend from a common full-measure set to the whole space. Otherwise conclude only almost everywhere.

## The finite-box implication

Consider a periodic reflection-positive Wilson box with even time period. Approximate $b$ by an integer multiple $b_a$ of the mesh tending to $b$. Use the same lattice test translated exactly by this block spacing, with its pattern fully inside one half of the box at all translations used. Include enough margin for the finite pattern of links. Write $D_{j,a,L}$ for its reflected difference norm. We use here only site reflection, translation invariance and convergence of the specified **separated** correlations.

For $1\le j$ with $G_{j-1},G_{j+1}$ inside the positive half,
$$
D_{j,a,L}=\langle(\Theta G_{j-1})G_{j+1}\rangle,\qquad
D_{j,a,L}^{\,2}\le D_{j-1,a,L}D_{j+1,a,L}. \tag{5}
$$
The first equality is translation invariance. The second is Cauchy–Schwarz for the reflected form. This uses no infinite-volume transfer matrix at finite period.

It suffices to find $0<q<1$, diverging physical volumes $L_i$, integers $n_i\to\infty$ fitting the half-box, and meshes $a_i\to0$ such that

$$
\boxed{D_{n_i+1,a_i,L_i}\le qD_{n_i,a_i,L_i}.} \tag{6}
$$

Require convergence along this sequence at **each fixed** $j$ to (1). By (5), (6) propagates backwards to all $j\le n_i$. For a zero term the same backwards implication follows directly from (5), without division. Taking the limit at each fixed $j$, followed by (4) and (3), gives

$$
\boxed{m_\xi\ge -\frac{\log q}{4b}} \tag{7}
$$
in the phases specified above. For example $q=1/2$ would give $(\log 2)/(4b)$. This is an example of the conversion, with no measured value of $q$.

One can instead take the ultraviolet limit first at fixed $L_i$ and require (6) there. A strict margin permits a diagonal sequence of actual meshes. Conversely, if the limiting mixed stress measure has a positive uniform threshold, for any $q$ strictly above the limit in (4) and below one we can select boxes and meshes diagonally satisfying (6). For each $n_i=i$, keep the ratio strict by matching the first $i+2$ norms sufficiently accurately, choosing the volume first from the prescribed subsequence of continuum boxes, then the mesh. No convergence rate at separations proportional to the box size is needed. A single fixed finite box cannot certify (7).

## Matching an actual construction

The [Yang–Mills group's assessment, sections 4–7](https://github.com/yang-mills-group/YM/blob/main/docs/assessment-1.pdf) discusses renormalized insertions, the sequential limits, phase decomposition and the translation Ward identity. The [November assessment](https://github.com/yang-mills-group/submissions/blob/main/docs/assessments/november-4-assessment.pdf) describes the status of the construction and short-distance matching. Applying the implication here needs the same field on both sides of the [flux argument](flux.md), with reflection-compatible lattice representatives. For example the lattice smearing uses the renormalized insertion $I_{N,p}(T_{00},x;U)$ multiplied by $a_N^4g(a_Nx_0)h(a_N\mathbf x)$ and summed over sites, with fixed convention factors. If the approximating translation displacement is rounded, one must justify convergence for the varying test or fix the displacement exactly on a subsequence. Uniform distributional bounds on compact sets of separated tests suffice for this. They follow from pointwise distributional convergence there by uniform boundedness at each successive limiting step.

The bounded bare plaquette of [the short-distance calculation](packets.md) is not this renormalized operator. That calculation also takes the limits in a different order. Neither the stress estimate (6) nor an identification of all the required hypotheses in a particular formal construction is claimed here.
