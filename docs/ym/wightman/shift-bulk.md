# Cancelling the volume term in the thermal shape calculation

[Main thermal result](shift-thermal.md) · [Gauge charts](shift-torus.md) · [Action difference](shift-heat.md)

The normal error $O(L^4/\beta)$ in the gauge charts need not be charged twice when comparing two shears. Here we isolate a shape-independent term and bound the remainder. This is a calculation inside a central chart, where the Fourier colors have periodic boundary condition. Let $\mathcal D=\beta\partial_\beta$, $\ell=1+\log L$, $V=L^4$. All constants below are uniform in the shear and small harmonic variable $A$, for $\beta\ge C V$.

Denote the remaining normal multiplier in [(5) of the gauge calculation](shift-torus.md#3-volume-and-normal-integration) by $N_{L,s}(A,\beta)$, before the integration in $A$. There is a constant $c_{\rm b}$ independent of $L,s,A,\beta$ such that
$$
 \boxed{\quad
     \left|\mathcal D^j\left(\log N_{L,s}(A,\beta)
                      -c_{\rm b} V/\beta\right)\right|
         \le C\frac{L^2 (1+\ell |A|^2)}{\beta},\qquad j=0,1 .
 \quad}                                                        \tag{1}
$$
The logarithm now comes with a power of the harmonic variable. Its average is harmless even for the three-dimensional algebra.

## 1. The Gaussian variables

Put $\alpha=\beta^{-1/2}$, $a=A/L$, $h=ZY$ with $Y$ standard real Gaussian in the normal coordinates and $Z$ as in the chart proof. Subscripts on forms denote derivatives at $a$. The exponent after the leading Gaussian integration is
$$
 \begin{split}
   U&=-\beta(S(a+\alpha h)-S(a)-\tfrac12\alpha^2 S_2[h,h])
                        +J(a+\alpha h)-J(a)\\
    &=\alpha F+\alpha^2 G+R,\\
   F&=-S_3[h,h,h]/6,\qquad
   G=J_2[h,h]/2-S_4[h,h,h,h]/24.
 \end{split}
$$
There is no linear term in $h$. When working with $U$ insert a smooth radial cutoff $\chi$ in the Gaussian integral equal to one for $|Y|\le c\sqrt\beta$ and zero beyond twice this. Take $c$ small enough that the support is in the normal chart. The cutoff error even after one $\mathcal D$ derivative is $O(e^{-c'\beta})$ by normal convexity. To see the derivative claim use the original fixed domain and differentiate the normalizing powers, action and cutoff there. On the chart these introduce at most a polynomial in $\beta,V$. The same exponential bound applies to differentiating the cutoff after rescaling.

For every fixed finite $p$, writing the subscript $p$ for Gaussian probability norms,
$$
 \|F\|_p\le C_p L^2,\quad \|G\|_p\le C_p V,\qquad
  \|\mathbf1_{\operatorname{supp}\chi}\mathcal D^j R\|_p
             \le C_p \alpha^3 V,\quad j=0,1 .                 \tag{2}
$$
Here and below $\mathcal D$ holds $Y,A$ fixed after the substitution. The $F$ estimate was proved in the [chart calculation](shift-torus.md#3-volume-and-normal-integration), using absence of a linear contraction. For $G$ use locality of the action and the uniform $\ell^2$ Hessian bound for $J$. The local Taylor remainder from $S$ costs $C\alpha^3\sum_e |h_e|^5$ also with the derivative. The rows of $Z$ have bounded norm.

For the other remainder we need
$$
      |J'''(a')[h,h,h]|\le C\sum_e|h_e|^3                     \tag{3}
$$
throughout the small chart. The single-link part is immediate. For the Faddeev–Popov matrix $N=\Delta^{-1/2}\delta D(a')\Delta^{-1/2}$ as in (4) of the chart proof, each derivative $N^{(j)}[h^j]$, $1\le j\le3$, has Schatten norm of order $p=3/j$ at most $C(\sum_e |h_e|^3)^{j/3}$. Indeed the first factor $\Delta^{-1/2}\delta$ is bounded, and the derivative of the gauge map is a bounded sum of shifts and multipliers $b$ with $|b|\le C |h_e|^j$. On a dyadic frequency band of radius $r$ the inverse square root costs $C/r$, with band projector diagonal bounded by $C r^4$. For $p\ge2$,
$$
  \|b P_r\|_{S_p}^p\le\operatorname{tr}P_r|b|^pP_r
                         \le C r^4\sum |b|^p ,
$$
by scalar Jensen on an eigenbasis of the compression of $|b|^2$. For $1\le p<2$ use concavity on the diagonal of $bP_rb^*$ to get $\|bP_r\|_{S_p}^p\le C r^{2p}\sum |b|^p$. Both bounds sum over the bands after taking $p$th roots and charging $C/r$. Color blocks have bounded size. Hölder for the trace, with bounded $N^{-1}$, proves (3). This proves (2), using Taylor's formula also on the first derivative for the differentiated bound.

## 2. Kernel estimates

Use a shortest displacement $x$ on the sheared torus, $R_x=1+|x|$. Write $C_A^{\rm nor}=ZZ^*$ for the translation-invariant covariance and
$$
     B_A=\Delta^{-1/2} N(a)^{-1}\Delta^{-1/2}\delta
$$
for the kernel occurring in $J_2$ after cycling the trace. Here the subscript $A$ denotes the harmonic variable. These two kernels have respective orders $\nu=2,1$. For either kernel $P_A$ and $0\le j\le2$,
$$
  |\partial_A^j P_A(x)|
    \le C L^{-j}
     \begin{cases}
         R_x^{\nu+j-4}, &\nu+j<4,\\
         1+\log(L/R_x)+C', &\nu+j=4 .
     \end{cases}                                               \tag{4}
$$
At $A=0$ the difference from the corresponding infinite-lattice kernel at the same displacement is at most $C L^{\nu-4}$. The comparison holds also for lifts displaced by a bounded stencil from a nearest representative, for sufficiently large $L$.

For the proof use the symbols in [the twisted determinant estimate](shift-twisted.md#proof-of-3). On a dyadic ring of radius $r\gtrsim 1/L$, after $j$ derivatives the symbol and all its fixed rescaled derivatives cost $C L^{-j} r^{-\nu-j}$. This follows by inverting the uniformly elliptic transverse Hessian on its projection in the first case, and the normalized gauge matrix in the second. Cut off the symbols strictly below the lowest nonzero frequency. The continuum Fourier coefficients of each ring cost $C_M L^{-j}r^{4-\nu-j}(1+r|x|)^{-M}$ for arbitrarily large fixed $M$. Sum over the period translates by Fourier sampling. All translates except a nearest one cost in total at most $C_M L^{-j} r^{4-\nu-j}(1+rL)^{-M}$ after decreasing $M$. This also holds with a bounded change of the lifted displacement. Summing proves (4). At zero background compare to the uncut integral, charging the omitted ball at its volume times the singularity scale. This proves the infinite-lattice comparison.

## 3. Fluctuations of the terms through fourth degree

Let $\sigma^2=\mathbb E F^2$. With the gradient taken in the standard Gaussian coordinates,
$$
 \|G-\mathbb E G\|_2\le C L^2\ell^{1/2},\qquad
 \left\|\tfrac13|\nabla F|^2-\sigma^2\right\|_2
                          \le C L^2\ell^{3/2}.                 \tag{5}
$$
For the first inequality the local Gaussian quartic has variance bounded by $C V\sum_x R_x^{-4}$ since after removing the mean at least two covariance lines run between the two stencils. This is at most $C V\ell$. For $J_2$ the variance of the quadratic is twice the squared Hilbert–Schmidt norm of $Z^*J_2 Z$, bounded by $C\operatorname{tr}(ZZ^*)^2\le C V\ell$ by the bounded operator norm of $J_2$ and (4).

The cubic $F$ is pure third Gaussian chaos since the linear contraction vanished. Consequently $\mathbb E|\nabla F|^2=3\sigma^2$. Write its gradient by differentiating the Wick products. In the variance of the squared gradient the two inner products each supply one covariance line, and the remaining Gaussian variables pair between different vertices because each derivative is Wick ordered. The subtracted square of the mean removes the case of two disconnected triples of lines. All remaining graphs have four vertices of valence three and are connected without self-loops. Opposite edges have equal multiplicities, so the three multiplicities are a permutation of $(2,1,0)$ or $(1,1,1)$. Stencil offsets change only constants in (4). Put $k(x)=R_x^{-2}$. The complete graph product is bounded by the average of two products of the first type by the arithmetic-geometric mean inequality. For the first type sum the two double edges, each costing $\sum k^2\le C\ell$. Holding their displacements fixed, sum the two remaining single edges by Cauchy–Schwarz at another cost $C\ell$. The first vertex can be anywhere. This gives $C V\ell^3$ and proves (5).

## 4. Another integration by parts removes the logarithmic loss

The exponential estimates of the [signed Gaussian calculation](shift-saddle.md) apply both to $U$ and to $\alpha F$ on the support of the cutoff. Any fixed exponential moment used here is permitted by taking the chart radius and then $c$ sufficiently small and the constant in $\beta\ge C V$ sufficiently large. All polynomial norms in (5) can equally use any fixed finite exponent with a change of constant, by the Gaussian polynomial moment inequality.

In the following let $X$ stand for either centered quantity in (5). For complex $|t|\le2$ we claim
$$
          |\mathbb E\chi X e^{t\alpha F}|\le C L^2 .           \tag{6}
$$
This gains over (5). Decompose $X=X_2+X_4$ by Gaussian chaos degree. Write the Wick polynomial $F$ with symmetric cubic coefficient tensor $f$. View $f$ as a matrix with one input and two output indices. Its operator norm is at most $CL\ell^{3/4}$. Indeed the degree-two part of $|\nabla F|^2$ has matrix a fixed positive multiple of $f^*f$, by pairing one of the two remaining indices from each differentiated cubic. Its Hilbert–Schmidt norm is at most $C L^2\ell^{3/2}$ by (5) and the Wick isometry.

For $i=2,4$ the polynomial $\nabla X_i\cdot\nabla F$ is a fixed sum of Wick products with the two tensors contracted on at least one index. A contraction on one or two indices uses the operator norm of $f$ or its transpose against the Hilbert–Schmidt norm of the tensor of $X_i$. Symmetrizing the free indices cannot increase this bound. A contraction on three indices leaves only one free index and is zero. Indeed the tensors are translation invariant and there is no invariant vector in the normal variables. Use the natural orthogonal representation on the coordinates given by translating the curl-orthonormal basis. The covariance square root commutes with these translations. We thus have
$$
       \|\nabla X_i\cdot\nabla F\|_2
                 \le C L^3\ell^{9/4}\le C' L^4 .
$$
Integration by parts with $-\Delta_Y+Y\cdot\nabla_Y$ acting on $X_i$ gives
$$
    \mathbb E\chi X_i e^{t\alpha F}
       =\frac{t\alpha}{i}\mathbb E\chi(\nabla X_i\cdot\nabla F)e^{t\alpha F}
                   +O(e^{-c'\beta}).
$$
A derivative on the cutoff costs the exponential tail by Cauchy–Schwarz. This proves (6) by the exponential bound and $\alpha L^2\le C$. The estimate holds also for the $t$ derivative at $t=1$ by Cauchy's formula.

First compute $f_0(t)=\log\mathbb E\,\chi e^{t\alpha F}$ for real $0\le t\le1$. The integral is bounded below by Jensen on the inner ball. Gaussian integration by parts on the third chaos gives
$$
       f_0'(t)=\frac{t\alpha^2}{3}
       \frac{\mathbb E\chi |\nabla F|^2 e^{t\alpha F}}
            {\mathbb E\chi e^{t\alpha F}}+O(e^{-c'\beta})
          =t\alpha^2\sigma^2+O(\alpha^2 L^2).
$$
In the last equality use (6). Integration gives the leading $\alpha^2\sigma^2/2$, and the derivative at $t=1$ multiplied by $-1/2$ gives its $\mathcal D$ derivative up to the same error.

Now compare $e^U$ to $e^{\alpha F+\alpha^2\mathbb E G}$. Keep the linear term $\alpha^2(G-\mathbb E G)$ multiplying the second exponential. In the integral (6) bounds this correction and its scaled derivative by $C\alpha^2 L^2$. The remaining integral error, also with one $\mathcal D$ derivative, is
$$
     O(\alpha^3 V+\alpha^4 V\ell)
                           = O(\alpha^2 L^2).
$$
Indeed use the Taylor remainder bounded by the squared exponent difference times the sum of the exponentials, with (2), (5) and Hölder. The dropped linear remainder $R$ costs $O(\alpha^3 V)$. For clarity the derivative of the second-order remainder for $u,v$ has the form
$$
 (\mathcal Dv)(e^u-e^v-(u-v)e^v)
                  +\mathcal D(u-v)(e^u-e^v).
$$
The differentiated centered quadratic and the differentiated $R$ have the same norm bounds as before, and the derivative of the main exponent has bounded fourth norm. Therefore
$$
     \log N_{L,s}(A,\beta)
         =\beta^{-1}(\mathbb E G+\sigma^2/2)+O(\beta^{-1} L^2)  \tag{7}
$$
with its first scaled derivative.

## 5. Identifying the common volume term

Divide $\mathbb E G+\sigma^2/2$ by $V$. At $A=0$ its infinite-volume value $c_{\rm b}$ is obtained by replacing all the kernels by the corresponding lattice Fourier integrals. The following bounds prove convergence and give a uniform comparison also for nonzero small $A$.

* The local quartic uses products of boundedly many fixed-displacement covariances. For $\sigma^2$ the Wick formula uses three covariance lines between two stencils. The coefficients in the stencils are smooth functions of $A/L$.
* For $J_2$, a single second derivative of the log link volume gives a local term. The second derivative of the determinant gives one term with a single $B_A$ and a local second derivative of the gauge map, and one with two $B_A$ and two first derivatives, with a minus sign. Taking the Gaussian expectation of the latter connects the stencils by another line $C_A^{\rm nor}$. This follows from cycling the trace in (4) of the chart calculation. Thus the two long-range sums have products of orders $(2,2,2)$ and $(1,1,2)$ respectively.
* At $A=0$ the slowest decay is $R_x^{-6}$. The omitted tail of the sum is $O(L^{-2})$. For the variance of the cubic, keep a spatial difference on at least one line. Indeed at zero background the cubic has one linear face difference in each vertex. If that line is replaced its kernel error costs $C L^{-3}$, by including the spatial multiplier in the ring estimate in (4), and the other two lines cost at most $C\ell$ on summation. A replacement of a different line costs at most $C L^{-2}\sum_x R_x^{-5}$. For the determinant trace product the other two kernels are already summable in product. All replacements cost $O(L^{-2})$ in total. This proves the common comparison at zero.
* The finite-volume expression is even in $A$ by simultaneous axis inversion, including for nonzero shear. In two derivatives each differentiated stencil coefficient costs a factor $1/L$ per derivative. Two derivatives on one covariance contribute at worst $C L^{-2}\sum_x R_x^{-4}(1+|\log(L/R_x)|)$, which by itself costs $O(L^{-2}\ell^2)$. For the cubic variance one must retain the first difference in each cubic vertex to improve this estimate. At zero constant background $S_3$ is a sum of products with a linear face difference in one slot, since the face error vanishes at identity. At $A/L$ split off this cubic at zero, with remainder a local tensor of size $O(1/L)$. When a zero-background cubic occurs and the two derivatives are on one covariance, its difference either makes the other lines summable or differentiates that very covariance in space. A spatial difference gains one power of $r$ on each ring of (4), replacing the logarithmic bound by $C L^{-2}R_x^{-1}$ for that twice differentiated factor. In the former case the summable lines leave only $C L^{-2}\ell$. If both vertices are remainders their extra $L^{-2}$ suffices. Products of two first derivatives cost at most $C L^{-2}\sum R_x^{-4}$. The other multilinear terms already have sufficient decay. Thus the second derivative of the density is $O(L^{-2}\ell)$.

Taylor's theorem now gives $|\mathbb E G+\sigma^2/2-c_{\rm b}V|\le C L^2(1+\ell |A|^2)$. Combining with (7) proves (1). In particular the entire $O(V/\beta)$ charge in the normal integral cannot be interpreted as a change of the shape cost.

## 6. Noncentral charts and weights for the chart cover

For any of the finitely many chart centers one has the weaker estimate
$$
       \mathcal D^j (\log N_{L,s}(A,\beta)-c_{\rm b} V/\beta)
                   =O_H(L^3/\beta),\qquad j=0,1 .             \tag{8}
$$
In (4) sum the twisted Fourier rings on each character grid. The period translates gain complex phases of modulus one. Use lifts of the two stencils near their shortest relative displacement, extending the fields with the twists. When moving a whole stencil by a period all its indices transform by the same adjoint map, which leaves each local tensor invariant. At $A=0$ every character has the same infinite-lattice kernel times its color projection. Thus the comparison with the same $c_{\rm b}$ holds, with the fixed character-dependent constants in the low ring. At nonzero $A$ one derivative in $A$ costs $O_H(1/L)$ in the density, since in (4) the product of the three covariance lines then decays at least as $C L^{-1}R_x^{-5}$. The determinant trace has faster decay. This suffices without the axis symmetry. The proofs of (2)–(7) work unchanged since twisted translations are orthogonal with no invariant normal variables. This proves (8).

One can insert a bounded smooth function of finitely many averaged holonomy readings in a chart. Each reading averages a smooth simultaneous-conjugation invariant function of the four period holonomies over all starting vertices, with fixed coordinate paths of length $O(L)$. In the normal integral the inserted factor can be replaced by its value at $u=0$ at absolute cost
$$
                        O_H(L/\sqrt\beta)                     \tag{9}
$$
relative to the Gaussian normalization, also with one $\mathcal D$ derivative. Indeed along a path the change and its derivative under the normal scaling cost $C\alpha$ times the sum of the $|h_e|$ on the path counted with multiplicity. Each row has bounded Gaussian moments. Hölder, the exponential estimate and (2) for the scaled derivative of the exponent prove (9). When the inserted function equals one in a fixed neighborhood of the constant reading, the same statement for the difference can be improved to $O_{H,p}((L/\sqrt\beta)^p)$ for any fixed $p$ by the same argument with higher moments. In particular these insertions do not require any estimate on the norm of an infinite-volume state.

