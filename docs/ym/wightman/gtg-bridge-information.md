# An information bound for absolute changes of a Wilson bridge

20 December 2026 · [Direct approach](../rigidity/gtg-direct.md) · [Bridge shortening](stress-shortening.md) · [Normalized stress state](gtg-marked-slab.md) · [Controls](../../../ym/lean/ym_mass_gap/quantum_rigidity/gtg_marked_slab.lean)

**Paper result.** For a positive, self-adjoint transfer the operator with kernel $|p_m-p_{m+2s}|$ can be bounded using the **logarithm** of a shorter trace. The absolute value is taken at each pair of endpoints, before taking the operator norm. This improves the cost of many simultaneous comparisons on short segments. Subject to the pressure inputs below it replaces the $D^\epsilon$ loss in the [nearly linear rate](stress-shortening.md#4-a-nearly-linear-rate-by-interpolation) by $O((\log D)^5)$, with $D$ links per physical unit. A sum of $D$ such error bounds still need not vanish.

## 1. The finite estimate

Let $P$ have a strictly positive continuous symmetric kernel on a compact probability space as on the Wilson slice, spectrum in $[0,1]$, top eigenvalue one with strictly positive continuous eigenfunction, and finite traces $Z_j=\operatorname{Tr}P^j$ for $j\ge2$. Write $p_j$ for the kernel of $P^j$. Use $\|\,|p_i-p_j|\,\|_{\rm op}$ for the operator norm of the **entrywise** absolute difference. Then for $1\le s\le m/32$,
$$
       \boxed{\quad
       \|\,|p_m-p_{m+2s}|\,\|_{\rm op}
          \ \le C\frac{s}{m}(1+\log Z_{\lfloor m/2\rfloor}).
       \quad}                                                        \tag{1}
$$
This compares even shifts, which suffice for moving one pin. An estimate on $\|P^m-P^{m+2s}\|_{\rm op}$ alone would lose cancellations when marking a set of individual endpoint pairs.

**Proof.** Transform by the positive top eigenfunction $\psi$ of norm one, using stationary law $d\pi=\psi^2 dx$ and transition kernel $q(x,y)=p_1(x,y)/(\psi(x)\psi(y))$ relative to $\pi$. The transformation is unitary and commutes with taking entrywise absolute values of kernels. Denote the Markov operator by $Q$. By symmetry and nonnegativity of the absolute kernel, it suffices to bound its quadratic form at any $f\ge0$ with $\|f\|_{L^2(\pi)}=1$. One may first take strictly positive bounded $f$ bounded away from zero and conclude by density.

Write $a_j=Q^j f$ and introduce the probability density and its entropy
$$
     \nu_j^v(x)=f(x)q_j(x,v)/a_j(v),\qquad
     d_j(v)={\rm KL}(\nu_j^v\,\|\,f^2),\qquad J_j=\int a_j^2 d_j\,d\pi .
$$
Here $q_j$ denotes the $j$-step kernel, $j\ge1$, and densities are relative to $\pi$. Jensen's inequality for the log likelihood ratio gives
$$
            0\le d_j(v)\le \log\frac{q_{2j}(v,v)}{a_j(v)^2}.
$$
Thus the $a_j^2 d\pi$-mass of $\{d_j>t\}$ is at most $\min(1,Z_{2j}e^{-t})$. Integration against $2t\,dt$ gives
$$
  J_j\le\|a_j d_j\|_2\le C(1+\log Z_{2j}).                            \tag{2}
$$

Set $d\gamma_s=q_s(v,w)d\pi(v)d\pi(w)$ and
$$
 K_j=\int a_j(v)a_{j+s}(w)\,{\rm KL}(\nu_j^v\,\|\,\nu_{j+s}^w)
                  \,d\gamma_s(v,w).
$$
Averaging the first posterior with weights $a_j(v) q_s(v,w)$ gives $a_{j+s}(w)\nu_{j+s}^w$. Expand the log ratio through the same reference $f^2$. The exact identity is
$$
 K_j=J_j-J_{j+s}+\int a_j(v)d_j(v)(a_{j+2s}(v)-a_j(v))\,d\pi(v).       \tag{3}
$$
The error is at most $C(s/j)(1+\log Z_{2j})$ by (2) and the spectral bound on $\lambda^j(1-\lambda^{2s})$. We also have
$$
 \int |a_j(v)-a_{j+s}(w)|^2\,d\gamma_s
        =\|a_j\|_2^2-\|a_{j+s}\|_2^2\le s/(j+1).
$$
The equality uses the Markov conditional expectation. For the bound use $\lambda^{2j}(1-\lambda^{2s})\le s/(j+1)$ for $0\le\lambda\le1$.

Write $H_j(v)$ for the function $f(\cdot)q_j(\cdot,v)$ in $L^1(\pi)$. Put
$$
     E_j=\iint \|H_j(v)-H_j(v')\|_1^2\,d\gamma_{2s}(v,v').
$$
For $a,b\ge0$ and probability densities $u,v$,
$\|a u-b v\|_1^2\le 2(a-b)^2+8ab\,{\rm KL}(u\,\|\,v)$.
Indeed take out the difference of masses and use the minimum mass on the remaining difference. Full variation squared is at most four times the relative entropy by Cauchy applied to the difference of square roots and $-\log x\ge1-x$. Therefore the mean squared distance from $H_j(v)$ to $H_{j+s}(w)$ under $\gamma_s$ is at most $2s/(j+1)+8K_j$. Insert $w$ between $v,v'$ in a stationary two-step path of step length $s$. The two edges have the same reversed law. Hence
$$
                   E_j\le 8s/(j+1)+32K_j .                          \tag{4}
$$
Sum (3) and (4) along any arithmetic progression of step $s$ in $[\lceil m/4\rceil,\lfloor3m/4\rfloor]$. The sum of $E_j$ is at most $C(1+\log Z_{\lfloor m/2\rfloor})$, since the $J$ terms telescope and the accumulated error obeys the same bound. Choose a progression of at least $c m/s$ indices in $[\lceil m/4\rceil,\lfloor m/2\rfloor]$ and also use its reflection under $j\mapsto m-j$. Some $j$ satisfies
$$
                 E_j+E_{m-j}\le C(s/m)(1+\log Z_{\lfloor m/2\rfloor}).
$$

The improvement to a linear factor $s/m$ comes from using the differences on **both** halves. By stationarity and symmetry,
$$
  q_m(x,y)-q_{m+2s}(x,y)=\tfrac12\int
    [q_j(x,v)-q_j(x,v')]\,[q_{m-j}(y,v)-q_{m-j}(y,v')]\,d\gamma_{2s}.
                                                                        \tag{5}
$$
Take the absolute value, multiply by $f(x)f(y)$ and integrate. The result is at most $\frac12\sqrt{E_j E_{m-j}}$ by Cauchy, proving (1).

## 2. Exceptionally small entries over a polylogarithmic window

Now use the Wilson transfer at the original coupling, spatial side $RD$ and $R$ fixed. The following two additional estimates are enough. Put $\ell=\log D$, $k=\lceil \ell\rceil$. Assume
$$
   Z_{\lfloor cD\rfloor}=O_{R,c}(1),\qquad
   \log Z_{\lfloor cD/k\rfloor}\le C_{R,c}\, k^3\log(2k)
                       \qquad(c>0\ \text{fixed}).                  \tag{6}
$$
The first follows from (3) of [the pressure calculation](shift-calendar-pressure.md#1-statements). For the second use its subphysical (1) at the cubic length $L=\lfloor cD/k\rfloor$. The log partition density of the rectangle $(RD)^3\times L$ is bounded above by that of $L^4$ by monotonicity in each side. The normalized top eigenvalue subtracts at least the bulk term by letting the time length tend to infinity. Hence $\log Z_L\le (RD/L)^3 Q_\beta(L,1)$ in that notation. The bound $Q_\beta(L,1)=O(\log(2k))$ suffices. This argument inherits all the hypotheses of that paper estimate. The limiting two-point function alone has no such implication.

Let $m\asymp_R D$, and allow an **even** change $u$ of either sign. For each fixed $A>0$ there is $c_A>0$ depending also on the constants in (6) and the length range such that
$$
 |u|\le\frac{c_A D}{\ell^4\log\ell}
    \quad\Longrightarrow\quad
 \left\|p_m\,1_{\{p_{m+u}<p_m/2\}}\right\|_{\rm HS}=O(D^{-A}).       \tag{7}
$$
The norm here is the $L^2$ norm on endpoint pairs.

Use the [simultaneous shortening argument](stress-shortening.md#1-a-lower-tail-for-an-entrywise-ratio) in both directions. Split $m$ into $k$ nearly equal integer lengths $b_i$. Under the positive bridge with the given endpoints let $r_i=p_{b_i+u}/p_{b_i}$ on segment $i$. Replacing any one segment shows $\mathbb E r_i=p_{m+u}/p_m$. At the bad endpoint pairs the expected count of segments with $r_i<3/4$ is at least $k/3$. With probability at least $1/6$ there are at least $k/6$ such segments. In particular at least $j=\lfloor k/12\rfloor$ of them lie in one of the two consecutive halves of the list.

For each choice of $j$ segments in one half the restricted product has a completely unrestricted other half, of Hilbert–Schmidt norm $O_R(1)$ by (6). In the marked half the ordinary factors have operator norm one. Restricted kernels are nonnegative and dominated pointwise by $4|p_{b_i+u}-p_{b_i}|$. By (1) and (6) their operator norms are at most
$$
              C_R |u| k^4\log(2k)/D.
$$
Use (1) starting from the shorter length, since $|u|=o(D/k)$. Choose $c_A$ to make the last display at most $\theta_A$ with $2^k\theta_A^{\lfloor k/12\rfloor}=O(D^{-A})$. Multiply by $p_m$ to undo the conditioning, take the union over choices and use the triangle inequality. This proves (7). The unrestricted half keeps a **single long** Hilbert–Schmidt factor even when the number of segments grows.

## 3. Two-sided interpolation

Fix $m\asymp_R D$. There is an **even** grid spacing $v\asymp_R D/\ell^5$ such that for integers $0\le 2s\le v/4$,
$$
       (1-C s/v)p_m\le p_{m-2s}+E,\qquad
            E\ge0,\quad\|E\|_{\rm HS}=O_R(D^{-12}).                \tag{8}
$$
The same assertion holds with $m+2s$. Constants can be enlarged to cover any fixed power in the remainder.

Set $p=\lceil 12\ell/\log\ell\rceil$ and take $v$ a sufficiently small fixed multiple of $D/\ell^5$ rounded down to an even integer. For $-p\le i\le p$, the set $p_{m+i v}>2p_m$ has $\|p_m 1_{\rm set}\|_{\rm HS}=O_R(D^{-20})$ by (7) applied at $m+i v$ with change $-i v$. This is where comparison in both directions matters. The union has the same bound times $2p+1$.

Here are explicit interpolation weights. Put $x=\pm 2s/v$, $r=\lfloor p/4\rfloor$ and let $L_i$ be the Lagrange basis for the nodes $-p,\ldots,p$. Use
$$
 B(y)=\left(\frac{\sin((2r+1)\arcsin(y/p))}
                       {(2r+1)y/p}\right)^2,\qquad
 c_i=\frac{L_i(x)B(i)}{B(x)},\quad B(0)=1.
$$
The sine multiple-angle formula makes $B$ a polynomial of degree $4r\le p$. It is bounded below by an absolute positive constant for $|x|\le1/4$ since the angle in the numerator stays within $[-\pi/2,\pi/2]$. At a nonzero node $B(i)\le C/i^2$. The weights reproduce all polynomials of degree at most $p$ by interpolating their product with $B$. For $i\ne0$,
$$
 |L_i(x)|= |L_0(x)|\,\frac{|x|}{|x-i|}
                 \frac{(p!)^2}{(p-i)!(p+i)!}\le 2|x|/|i|,
 \qquad |L_0(x)|=\prod_{j=1}^p(1-x^2/j^2)\le1 .
$$
Consequently $\sum c_i=1$ and $|1-c_0|+\sum_{i\ne0}|c_i|\le C|x|$, with no loss depending on the polynomial degree.

On the spectrum write $\lambda=e^{-E_0}>0$. Approximate $\lambda^{m+yv}$ by its Taylor polynomial in $y$ of degree $p$ at zero, for $|y|\le p$. The remainder is at most
$$
 \frac{(p v E_0)^{p+1}}{(p+1)!}\,e^{-(m-pv)E_0}
       \le e^{-m E_0/2}(C p v/m)^{p+1}.
$$
For the last bound $pv\le m/4$ and one can use the $(p+1)$-st term of the exponential series at $m E_0/4$. Zero eigenvalues contribute zero. Thus
$\|p_{m+xv}-\sum c_i p_{m+i v}\|_{\rm HS}
   \le C\sqrt{Z_m}(Cpv/m)^{p+1}=O_R(D^{-20})$.
On the complement of the exceptional union all the grid values are at most $2p_m$, so the bound on the weights proves (8) there up to this remainder. On the union discard the entire positive part of the deficit into $E$, bounded there by $p_m$. This gives (8).

## 4. Consequences for a stress prediction

Use the grade-four bound and pressure hypotheses of [the positive force argument](gtg-marked-slab.md#5-the-positive-force-reading-and-the-derivative-of-the-quotient). At a fixed positive placement and sufficiently large fixed $R$, let $F$ predict the mark from $X_0,X_T$. Write $G_s^-$ for prediction from $X_s,X_T$ (the near pin moves in) and $G_s^+$ for prediction from $X_0,X_{T+s}$ (the far pin moves out). For $1\le s\le c_R D/(\log D)^5$ with sufficiently small $c_R$,
$$
   0\le\|G_s^-\|^2-\|F\|^2\le C_{R,a}\,\frac{s(\log D)^5}{D},
   \qquad
   0\le\|F\|^2-\|G_s^+\|^2\le C_{R,a}\,\frac{s(\log D)^5}{D}.          \tag{9}
$$
For the near pin use (8) at $m=T+s$ and [the same multiplication by the shorter kernel](gtg-marked-slab.md#5-the-positive-force-reading-and-the-derivative-of-the-quotient). Changing the marked kernel's first arm by $s$ costs $O_{R,a}(s/D)$ by (11) there. For the far pin use (8) at the same $m$. Multiply by $p_m |G_s^+|^2$ and integrate to lower bound its norm by $(1-C s/v)$ times the squared Hilbert–Schmidt norm of the extended marked kernel divided by $Z_{2T}$, less $O_R(D^{-4+o(1)})$. Convexity on the empty far arm gives cost $O_{R,a}(s/D)$ using a shorter far arm of length reduced by $\lfloor D/4\rfloor$. For this version of (11) interchange the two sides. Explicitly one may also bound the squared norm after removing $r$ from the far arm by
$$
 \sqrt{\operatorname{Tr}\big[(L^*L)^2\big]\;Z_{4(T/2-r)}},
 \qquad L=P^l J P^{T/2-l-2d}
$$
with $l,J,d$ as there. This uses the same fixed-period four-point limit. The nonnegative signs follow by conditional projection.

In particular $\sup_e\mathbb E|\nabla_e F|^2\le C_{R,a} b^2(\log D)^5/D$ and the additive error of the positive inverse force reading in (12) is $O_{R,a}(b^{3/2}(\log D)^{5/2}/\sqrt D)$. The estimate concerns individual links. Neither a uniform bound after summing all spatial links nor a lower bound for the signed response follows from it.

