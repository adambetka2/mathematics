# Can a small local momentum response force a mass gap?

[Full derivation and controls, §§1–6](construction/momentum.md) · [Local continuum requirements](continuum-target.md) · [Pinned Wightman tests](wightman.md)

**Conditional paper argument.** Assume a nontrivial relativistic vacuum theory and a stress tensor normalized to generate translations. At one physical length $1/s$, a sufficiently small signed response between arbitrary unit boundary states would imply $m\ge s/2$. The open task is to prove that bound from the Yang–Mills action. This argument assumes the continuum fields already exist.

## The proposed test

In scaled coordinates $y=sx$ put $h=H/s$ and $\mathcal T_{\mu\nu}(y)=s^{-4}T_{\mu\nu}(y/s)$. Use the unit-integral even bump $b(u)\propto e^{-1/(1-u^2)}$ on $|u|<1$, zero elsewhere. Set $g(\mathbf y)=\prod_{i=1}^3 b(y_i)$, $b_r(u)=2b(2u/r)/r$ and $X=\int g(\mathbf y)\mathcal T_{01}(0,\mathbf y)\,d^3y$. Define the slab response for $0<r\le1$ by

$$
L_s(r)=\left\|\int b_r(u)e^{-(r-u)h}X e^{-(r+u)h}\,du\right\| . \tag{1}
$$

The norm tests all pairs of unit vectors on bounded energy bands. Assume the [domain, Ward and Wick rotation conditions](construction/momentum.md#the-data-required-of-the-theory), including a unique invariant vacuum line and a cyclic family of local observables. Given $L_s(2^{-j})\le C\,2^{jp}$ for $j\ge1$, with finite $C\ge0$ and integer $p\ge0$, let $n=p+1$ and fix

$$
M=9C(2^p+2^{p+n}\|b^{(n)}\|_1),\qquad B_j=2^{-54}(j+20)^{-5},\qquad
k=\min\{j\ge1:M\le 2^j B_j\}.
$$

The proposed implication is

$$
9 L_s(1)\le B_k
\quad\Longrightarrow\quad
\mathbf1_{[0,s/2)}(H)=|\Omega\rangle\langle\Omega|,
\qquad m\ge s/2. \tag{2}
$$

The time average $J$ of $X$ generates its own spatial translation. A second spatial difference of $J$ enters both factors of a commutator, so the low-energy estimate is quadratic. [Equations (3)–(7)](construction/momentum.md#3-from-a-euclidean-slab-to-a-lorentzian-current) control the high-energy remainder and iterate this estimate. The Ward identity on the whole cyclic family then forces one momentum component to vanish below $s/2$. A boost excludes every positive energy in that interval.

[Lean proves an abstract recurrence](../../ym/lean/ym_mass_gap/descent/iteration.lean) and a [conditional signed estimate](../../ym/lean/ym_mass_gap/descent/signed.lean). These results use their own budget, translation and matching hypotheses. The paper's operator domains, physical shear and bound (2) would require a separate formal application. The [massless and massive scalar controls](construction/momentum.md#6-does-the-same-test-distinguish-known-four-dimensional-fields) check the constants in theories with known spectra.

## 7. The precise input to derive from the Yang–Mills action

Keep one vacuum phase and a fixed $s$. In the convention with the coupling outside the field strength, the renormalized gauge-invariant insertion is

$$
 T^E_{41}=\left[\frac{1}{g_0^2}\sum_a\sum_{i=2,3}F^a_{4i}F^a_{1i}\right]_R .
$$

Its translation action must fix the normalization and orientation. See [Giusti and Pepe on the lattice stress tensor](https://arxiv.org/abs/1503.07042). Integrate the scaled insertion against $b_r(y_4)g(\mathbf y)$ at mesh $a$ to obtain the real, time-odd reading $W_{a,s,r}$. Place the two boundaries at times $\pm r/s$, rounded symmetrically. With $X_-,X_+$ their full slice configurations in the stationary vacuum measure, the signed form is

$$
\mathcal K_{a,s,r}(f_-,f_+)=i\,\mathbb E[\overline{f_-(X_-)}\,W_{a,s,r}\,f_+(X_+)] .
$$

Conditioning on the two slices retains cancellations of opposite contributions in the interior. Taking the absolute value of $W$ first would discard them. Time reversal exchanges the ends and changes the sign, making the phase-restored form Hermitian. Real diagonal tests alone would give a spurious zero.

For every fixed finite family of complex gauge-invariant boundary amplitudes, write $G$ for its one-slice vacuum Gram matrix and $K$ for the matrix of the form. The target in the limit is

$$
-d(r)G\preceq K\preceq d(r)G,\qquad
d(1)=B_k/9,\qquad d(2^{-j})=C\,2^{jp}\quad(j\ge1). \tag{8}
$$

Each finite family in a dense continuum set needs representatives whose Gram and insertion entries converge to the same continuum forms. Vanishing entrywise errors are allowed for that family. Polarization and boundedness extend the form to the completed space. One must still identify this extension with (1) on every bounded-energy band. Density alone cannot identify potentially unbounded forms.

## What remains open

- The [two-box argument](shear.md#2-what-the-continuum-theory-supplies) uses continuum point insertions, the translation commutator and a polynomial slab bound in one phase. It proposes to bound (1) through a signed sixteen-point function and a partition ratio. Its strong-coupling control is at fixed spacing.
- The [one-circle calculation](row.md) removes the auxiliary partition functions. [Integrating out box interiors](walls.md) leaves a collective response on the walls. Suppression along the refining Wilson trajectory remains open.
- Neither the local `Theory` declaration nor the pinned `run.Realizes B` argument here proves (8). Proving it without presupposing a gap would require control of the signed response after vacuum readjustment.
