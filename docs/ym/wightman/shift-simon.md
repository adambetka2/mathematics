# A boundary estimate for the Wilson energy response

[Lean algebra](../../../ym/lean/ym_mass_gap/shift/simon.lean) · [Signed form and local grades](shift-band.md) · [Stress threshold](shift-charge.md)

This is a finite Wilson calculation. The idea of iterating a boundary estimate comes from [Duminil-Copin and Tassion, Lemma 2.7](https://arxiv.org/pdf/1502.03050#page=19). Here the intermediate quantity is a one-form on configuration space. No ferromagnetic sign rule is used. Section 4 specifies what is still conditional.

## 1. Two exterior responses

Use the connected compact product of link groups on a periodic lattice, positive smooth Wilson density $d\mu\propto e^{-\beta S}$ and product metric as in [the signed calculation](shift-signed.md). Take real centered smooth marks $F,G$ with separated derivative supports. Examples include differences of temporal and spatial plaquette energies smeared over two boxes. These examples alone do not identify the renormalized stress tensor.

Write $L=d_\mu^*d$ on functions and $W(h,k)=\langle dh,dk\rangle+\langle d_\mu^*h,d_\mu^*k\rangle$ on one-forms, with $W(h)=W(h,h)$. Solve
$$
 L\psi_F=F,\qquad h_F=d\psi_F .
$$
Compact ellipticity and connectedness give a unique smooth mean-zero solution at each finite cutoff. No uniform inverse bound is used. Then
$$
 W(h_F,k)=\langle dF,k\rangle,\qquad W(h_F,h_G)=\operatorname{Cov}_\mu(F,G).
$$
Measure distance in the graph joining links sharing a plaquette. A scalar cutoff $\chi_F(i)$ multiplies the $i$th component only and is constant in the configuration variables. It is zero at the source and one outside a core. Choose the two cores at graph distance at least two. Set $u=(1-\chi_F)h_F$, $v=(1-\chi_G)h_G$. The source identities give $W(h_F,v)=W(u,h_G)=0$. Also $W(u,v)=0$ by the weighted Weitzenböck formula. The rough derivative and Ricci terms are diagonal in the link index, and the Hessian couples only adjacent links. This works even though the coefficients use every link.

Consequently
$$
 |\operatorname{Cov}(F,G)|=|W(\chi_Fh_F,\chi_Gh_G)|
 \le \sqrt{W(\chi_Fh_F)W(\chi_Gh_G)}.                         \tag{1}
$$
The Lean energy space can be taken to contain the pairs $(dh,d_\mu^*h)$, so even a kernel of $W$ causes no problem.

## 2. Only the transition layers are charged

For $h=h_F$, $\chi=\chi_F$, subtract $W(h,\chi^2 h)=0$. The diagonal terms cancel exactly. Summing unordered pairs gives
$$
 W(\chi h)=-\beta\sum_{i\sim j}(\chi_i-\chi_j)^2
    \mathbb E_\mu S''_{ij}[h_i,h_j].                           \tag{2}
$$
For a ramp of width $r\ge 1$ graph steps this is bounded by $C\beta/r^2$ times the squared norm on the affected layer, by bounded plaquette derivatives and bounded graph degree. This retains the sign through the cancellation.

Choose $s_j=s_0+j(r+1)$ with $s_0\ge 0$. Use $\chi=\min(1,(\operatorname{dist}-s_j)_+/r)$. Put $B=1+\beta$, $X_j=(B/r^2)\|1_{\operatorname{dist}\ge s_j}h\|^2$. Both endpoints of every changing edge have distance in $[s_j,s_{j+1})$. Thus
$$
 W(\chi h)\le C(X_j-X_{j+1}).
$$
For reflected marks with identical profiles, (1) bounds the covariance by this same right side whenever the cores fit. In particular a nonzero limiting covariance forces a response of order at least $r^2/B$ in squared norm in **every** intervening layer, up to a constant depending on the covariance.

## 3. Where rigidity enters

Apply the written [band estimate (2)](shift-band.md#1-statement) to $\chi h$, using a plaquette cover. Denote by $b_j^2$ the sum of squared local gradient approximation errors there, for degree $d$ per link on each chosen plaquette. Use the same band constant $K=K_d$ throughout. Squaring and using the ramp bound gives
$$
 X_{j+1}\le D_j+A(X_j-X_{j+1}),\quad
 D_j=2BK^2 b_j^2/r^2,\qquad A=2CK^2/r^2.                    \tag{3}
$$
If $D_j\le X_j/2+e$ for each intervening layer with a common $e\ge0$, then
$$
 X_n\le q^n(X_0-2e)+2e,\qquad q=(A+1/2)/(A+1).
$$
This uses only the response to the chosen source. With $r$ proportional to the mesh denominator and logarithmic tuning, fixed $d$ gives $A\to0$. The crucial price is the $K^2$ **also multiplying the approximation error**.

A diagnostic follows without a small-error assumption. If $X_{j+1}\ge\rho X_j$ for $0<\rho<1$, then $D_j\ge[\rho-A(1-\rho)]X_j$. Slow propagation loss forces a definite local approximation defect in the units of (3).

## 4. Physical limit and unresolved inputs

Take the cutoff limit at fixed physical separation before sending separation to infinity. Sufficient inputs are:

* Real reflected, localized representatives whose covariances converge to $\langle q,e^{-tH}1_{(0,\infty)}(H)q\rangle$ for the [specified stress vector](shift-charge.md), or a proved equivalent threshold detector. Real-time smearing does not automatically give such a local Euclidean representative.
* At some fixed physical starting radius, a uniform bound on $X_0$ for those normalized marks. Ordinary finite-volume invertibility does not give it.
* At one fixed physical ramp width, the error bound above with $e\to0$ at each fixed separation, and $A$ uniformly bounded. Only finitely many layers are involved at each such separation.

Then one can fit $n\ge c t-O(1)$ layers for some $c>0$ on sufficiently large tori. Equations (1)–(3) give exponential decay with rate $-c\log(\sup q)>0$. Positivity of the energy measure excludes all positive energy below that rate, since any weight below a smaller threshold would give a slower exponential lower bound. The stress theorem then gives half the rate for the full theory under its reconstruction hypotheses.

## 5. Why the degree shortcut fails

Even for a single centered fundamental SU(2) plaquette at $\beta>0$, the Poisson solution cannot be a finite polynomial in all links. If it were nonconstant choose a square on which its maximal total harmonic grade is $m>0$. By [the top-grade identity (3)](shift-band.md#2-a-plaquette-raises-four-weights-simultaneously), that square raises the grade injectively to $m+4$ in $L\psi$. Other squares raise by at most one, and the Haar Laplacian preserves grade. Yet the source has grade at most four on every square. This contradiction rules out automatic finite-degree closure. It gives no quantitative lower bound ruling out approximation.

As a check, in the strong-coupling interval where $\kappa-C_0\beta=\lambda>0$, the product Ricci term and the bounded Hessian row sum give $W(k)\ge\lambda\|k\|^2$. Then $X_{j+1}\le CB(\lambda r^2)^{-1}(X_j-X_{j+1})$ directly, and $X_0\le B\operatorname{Var}(F)/(\lambda r^2)$. This gives exponential decay for bounded local marks at fixed cutoff. This particular lower bound loses positivity on the running trajectory.

For example, take the normalized trace metric and the defining $SU(2)$ representation, so the group is the unit three-sphere and $\kappa=2$. On a product geodesic, each insertion of a link velocity $v_i$ in a plaquette product has operator norm $|v_i|$, and a second derivative on that link costs $|v_i|^2$. The absolute second variation per square is at most $(\sum_{i\in p}|v_i|)^2\le4\sum_{i\in p}|v_i|^2$. Each link meets six squares, so $C_0=24$ suffices. For a changing pair the mixed block costs at most one per square and each link has 18 neighbors counted with multiplicity, so (2) permits $C=9$. Thus for $0<\beta<1/12$ and $r=1$ the direct contraction factor is at most $9\beta/(2-24\beta+9\beta)$, using $\beta$ in (2) before replacing it by $B$. This is a consistency check, weaker than other fixed-cutoff estimates in this repository.

The Lean file checks the exterior inequality, pair cancellation, reflected bound, scalar shell implication, iteration and defect inequality. The Wilson analysis and the band estimate remain paper arguments.
