# Summing Wilson force responses over disjoint spatial patches

[Research plan](stress-block.md) · [Divergence identities](stress-divergence.md) · [Odd probes](stress-innovation.md) · [Score optimization](stress-response.md)

**Paper result.** It suffices to find a single type of patch with a lower bound on the sum of its squared mixed responses over all translations. The proof does not need decorrelation between patches. It uses exact orthogonality of weighted divergences and a comparison of the odd and even variances. The positive lower bound for Wilson theory is open.

[PackingCubes](../../../ym/lean/ym_mass_gap/quantum_rigidity/packing_cubes.lean) proves disjointness, the exact floor-cubed count and its asymptotic normalization. [StressPacking](../../../ym/lean/ym_mass_gap/quantum_rigidity/stress_packing.lean) proves the finite complex packing and quotient estimates. [StressPacking.drops](../../../ym/lean/ym_mass_gap/quantum_rigidity/stress_packing_edge.lean) and [Ward.packing_edge](../../../ym/lean/wightman/shift_packing.lean) carry cofinal successes into the spectral bound under the stated realization and finite projection identities. [PackingMoments](../../../ym/lean/ym_mass_gap/quantum_rigidity/packing_moments.lean) computes the leading radial model ratios. [PackingGram](../../../ym/lean/ym_mass_gap/quantum_rigidity/packing_gram.lean) allows dependent probes with any generalized inverse satisfying $GHG=G$. [PackingFourier](../../../ym/lean/ym_mass_gap/quantum_rigidity/packing_fourier.lean) proves the lower bound for any subset of characters. Passing from the fixed-radius Fourier averages to those radial models remains separate.

```sh
./verify.sh ym-stress-packing
./verify.sh ym-stress-packing-edge
./verify.sh ym-packing-moments
./verify.sh ym-packing-cubes
./verify.sh ym-packing-gram
./verify.sh ym-packing-fourier
CHECK_SHIFT=packing sh checks/openai_continuum.sh
```

## A target using one shape

Use the [ordinary realizing Wilson box](../status.md#exactly-what-to-prove-at-finite-cutoff) and choose a smooth real pin field $v$ supported on a spatial patch. Let $Z=Z_-+Z_+$ be its full weighted divergence with reflected extensions, as in [equation (1)](stress-divergence.md#1-an-identity-on-the-ordinary-periodic-lattice). Include all dependencies and action collars inside physical times $[-1,1]$ and inside the spatial patch. Let $W=Z_--Z_+$, odd in time. Keep the mark $A_n$ strictly inside the positive half after time one. Write $Y$ for the central and antipodal spatial pins, $F_n=\mathbb E[A_n\mid Y]$, $B_n=\|F_n\|^2$. For the spatial translation group $\Lambda$ of the box put
$$
 Z_x=\tau_x Z,\quad W_x=\tau_x W,\quad \sigma^2=\mathbb E[Z^2],\qquad
 r_n(x)=\mathbb E[\bar A_n W_x]=\langle F_n,Z_x\rangle.
$$
Only the trial is translated. By [integration by parts](stress-divergence.md#1-an-identity-on-the-ordinary-periodic-lattice),
$$
 r_n(x)=\mathbb E\big[\bar A_n\,\tau_x\langle\nabla_Y V_- - \nabla_Y V_+,v\rangle_{\rm links}\big].
$$
In particular extensions can reduce the cost $\sigma^2$ while leaving the entire response profile unchanged. The ordinary mixed moment with $Z_x$ itself is zero.

Let $P\subset\Lambda$ be any packing of $M$ translates with disjoint supports including the collars. Define
$$
 \boxed{\quad \rho_n=
 \frac{M}{|\Lambda|}\frac{\sum_{x\in\Lambda}|r_n(x)|^2}{B_n\sigma^2}.\quad}       \tag{1}
$$
Use zero for a zero denominator. If for some $0<a<1$ we have $\rho_n\ge a$ for arbitrarily large $n$, at each such $n$ for arbitrarily large refined periods and there for arbitrarily fine meshes, then
$$
                   m\ge\frac14\log\frac{1+a}{1-a} .                       \tag{2}
$$
A different shape or extension can be used on each box. All moments at one test use the same torus, coupling, token and normalization. For a cube side $l$ in links on a spatial torus of side $L$ one can take $M=\lfloor L/l\rfloor^3$. For fixed physical side $\ell$ and $l\simeq \ell D_N$ the prefactor is asymptotic to $1/(\ell D_N)^3$ as the periods grow and meshes shrink. This is the volume normalization for an integral of the squared profile in physical coordinates. The proof never replaces the sum by an integral.

## Proof

For $x\ne y$ in the same packing, $\langle Z_x,Z_y\rangle=0$. Each is a full weighted divergence. Integration by parts puts the first patch's derivatives on the second, which does not depend on these links. This works even if the underlying fields on the patches are strongly correlated. By Bessel, the squared fraction of $F_n$ projected onto the span of $Z_x$ for $x\in P+s$ is
$$
 a_s=\frac{\sum_{x\in P+s}|r_n(x)|^2}{B_n\sigma^2}\le1 .
$$
Averaging over the common offset $s\in\Lambda$ gives precisely (1). Thus some offset has $a_s\ge\rho_n$. Let $Z'$ be that projection of $F_n$, and combine the $W_x$ with the same complex coefficients to obtain $W'$. For example, with the inner product conjugate linear in the first entry, the coefficients are $\overline{r_n(x)}/\sigma^2$. We have
$$
 \langle A_n,W'\rangle=\langle F_n,Z'\rangle=\|Z'\|^2=a_s B_n .
$$
The halves of the linear combination are conditionally independent reflected copies given $Y$. Hence
$$
 \|W'\|^2=\|Z'\|^2-\|\mathbb E[Z'\mid Y]\|^2
       \le a_s(1-a_s)B_n .
$$
The inequality uses Cauchy against $F_n$. If $a_s>0$, then $W'$ is nonzero and $a_s<1$. The odd probes themselves need not be orthogonal. Their combined variance is bounded by the combined divergence cost, with a further subtraction. Therefore
$$
 \frac{2|\langle A_n,W'\rangle|^2}{\|W'\|^2}
       \ge\frac{2a}{1-a}B_n .
$$
Translate $W'$ backwards one physical unit and apply the [odd estimate](stress-innovation.md#1-one-trial-in-a-fixed-slab) at $n-2$. This gives $D_{n-2}\ge(1+a)D_n/(1-a)$ on the successful indices. One of the intervening one-step ratios is at least the square root of that factor. Apply [stress_edge](../../../ym/lean/wightman/shift_stress.lean#L102) to obtain (2).

The proof also works with a list of probes on each patch. For real probes replace $|r_n(x)|^2/\sigma^2$ by $r_n(x)^*G^\dagger r_n(x)$, where $G$ is the **within-patch** Gram matrix of full divergences and the response column uses the convention of (1). Project onto each patch span. The different spans are orthogonal. No inverse across the whole lattice is needed.

## Which GTG probe to try

Use the [flowed commutator density](stress-divergence.md#4-a-gauge-invariant-candidate) $Q$ and a smooth radial weight $w$ in a patch of fixed physical size. For the packed test start with
$$
       v=\nabla_Y\sum_x w_x Q(x)
$$
**without** taking an additional spatial difference in the patch. The stress mark already has a difference. Keeping all translates lets the projection choose their signs. The undifferenced scalar can have a nonzero response away from the midpoint even when parity forces a zero at the center. For controls add the flowed spatial plaquette action and quadratic combinations of based loop traces on the same patch. Use conditional integration of the open slabs [to minimize the cost](stress-divergence.md#2-optimal-extension-for-a-fixed-choice-of-links). Orthogonalize these probes within each patch and measure the incremental squared response from the commutators. This directly tests whether their non-Abelian structure carries extra predictive information.

A route to (1) would be a lower bound on the low-spatial-momentum part of the squared mixed response. Parseval with the unitary discrete transform permits restricting the sum to any chosen momenta. It is essential to preserve signs **inside** the expectation before squaring it. An estimate of the mean local commutator, or an upper bound on the norm of a single color tensor, supplies no such lower bound. If a fixed patch misses a continuum of internal modes at threshold, the allowed patch size and the list can grow with $n$. Either change must still pay the packing and variance factors in (1).

## A control for the extra spatial difference

Use the [conserved Gaussian improvement tensor](stress-block.md#3-a-massless-control-that-wins-at-short-separation) with the same unit time hat and now a **fixed** radius $R=2$. Take $f(x)=(1-|x|^2/R^2)_+^3$. For each of $g=f,\partial_1 f$ let $\sigma_g^2=(2+2\mu^2/3)\|g\|^2+(2/3)\|\nabla g\|^2$. Pack at spacing $2R$ and average over the offset. Write $\mathbb E_t$ for momentum averaging with density proportional to $|a(p)|^2e^{-t\omega}/(2\omega)$. Plancherel gives
$$
               \rho_g=\frac{\mathbb E_t[2\omega|\widehat g(p)|^2]}
                                 {(2R)^3\sigma_g^2}.
$$
The first-order difference already in $a(p)$ suppresses zero spatial momentum. For the derivative probe there is another $p_1^2$ in $|\widehat g|^2$. For $\mu>0$, $p$ concentrates at order $t^{-1/2}$, so $\rho_f\to2\mu|\widehat f(0)|^2/((2R)^3\sigma_f^2)$ and $\rho_{\partial_1 f}=O(t^{-1})$. At zero mass, $p$ has scale $t^{-1}$ and the rates are $O(t^{-1})$ and $O(t^{-3})$. More precisely the leading numerators after factoring out $|\widehat f(0)|^2$ are $2\mu$ and $54\mu^2/(5t)$ at positive mass, and $16/t$ and $864/t^3$ at zero. The leading angular weight is proportional to $p_1^2/|p|^2$, giving angular mean $3/5$ for this quantity under that weight. The radial weights are proportional to $r^8e^{-tr^2/(2\mu)}$ and $r^7e^{-tr}$ respectively.

| $\mu$ | $t$ | fixed scalar | fixed derivative |
|---:|---:|---:|---:|
| 0 | 256 | 0.002620 | $1.45\cdot10^{-6}$ |
| 0 | 65536 | $1.02\cdot10^{-5}$ | $8.67\cdot10^{-14}$ |
| 1 | 256 | 0.072844 | 0.001089 |
| 1 | 65536 | 0.072519 | $4.16\cdot10^{-6}$ |

The [quadrature](../../../ym/experiments/stress_block.py) checks these [asymptotics](../../../ym/data/stress-block.txt). Even in a massive example an extra spatial derivative on a fixed patch can destroy the witness. The derivative on a **growing** patch in the other control has different scaling. This comparison guides trial design and makes no claim about the Wilson law.
