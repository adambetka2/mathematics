# The signed variation and the cost of integrating time links

[All one-slice derivatives](shift-opposed.md) · [Time cuts](shift-propagation.md) · [Gradient estimate](shift-bracket.md) · [Two-boundary integral](shift-information.md) · [Currents](../../quantum/currents.md) · [Physical target](shift-edge.md)

Fix a periodic four-dimensional lattice with even sides at least four, product probability Haar, and the Wilson law $\mu\propto\exp(-\beta S)$ with $\beta\ge0$. Use the metric and conventions of the [two-plaquette estimate](shift-bracket.md#1-the-estimate). Write $X_t$ for the array of spatial links at time $t$ and $q_{t,i}$ for the outgoing time links. Consider a one-form $h$ with only spatial components, depending smoothly on **all spatial links**. The components do not use $q$. Identify vector fields and one-forms by the metric. Put
$$
 N=\mathbb E_\mu\sum_t |h_t|^2,\qquad
 \mathcal W_\mu(h)=\mathbb E_\mu\big(\|\nabla h\|^2+\kappa |h|^2+
                                     \beta S''[h,h]\big).
$$
Here $S''$ is the **full signed Hessian** and $\kappa=C_A/4$. The weighted Weitzenböck formula gives $\mathcal W_\mu=\|d_\mu^*h\|^2+\|dh\|^2$, with $d$ the exterior derivative on the configuration manifold. For $h=df$ this is $\|L_\mu f\|^2$.

For every fixed faithful representation of a compact connected simple group there are constants $c>0$ and an integer $m\ge2$ independent of the volume and coupling such that
$$
 \mathcal W_\mu(h)\ \ge\ \mathcal W_{\mu_X}(h)
             +c\,\frac{\beta^2}{(1+\beta)^m}\,N ,
 \tag{1}
$$
where $\mu_X$ is the marginal on the spatial links at all times. In the unit quaternion convention put $D=4+6\beta$ and $d_*=2D-5=3+12\beta$. Then
$$
 \begin{split}
 \mathcal W_\mu(h)-\mathcal W_{\mu_X}(h)
   &\ge\frac{16\beta^2}{D\,d_*^2}N,\\
 \mathcal W_\mu(h)&\ge\frac{4\beta^2}{d_*^2}N
       \quad\text{if } h_t=b_t(X_t)\text{ is gauge equivariant}.
 \end{split}                                                    \tag{2}
$$
In the second line the fields can vary with $t$. The coefficient tends to $1/36$ at large coupling. The restriction on the arguments of $h$ matters even for gradients. In particular (1) would make a false inference about the marginal if we just replaced $\mathcal W_\mu$ on the left by $\mathcal W_{\mu_X}$.

## 1. Extracting the positive difference

Given the spatial links, the time layers are independent. In one layer, put $X=X_t$, $Y=X_{t+1}$. Its conditional exponent and its variation are
$$
 B=\beta\sum_{e=ij}\tau(q_i^{-1}X_e q_jY_e^{-1}),\qquad
 \dot B=\partial_X B[h_t]+\partial_Y B[h_{t+1}].
$$
The weighted divergence on the full product is its conditional expectation $d_{\mu_X}^*h$ minus the sum of the centered $\dot B$'s. The exterior derivative is unchanged by pullback. This proves the exact identity
$$
       \mathcal W_\mu(h)-\mathcal W_{\mu_X}(h)
              = \sum_t \mathbb E\operatorname{Var}_{q_t}(\dot B).
 \tag{3}
$$
The identity also follows by differentiating the marginal density twice. In that calculation the covariance enters the marginal Hessian with a **minus** sign.

For a general representation use the [one-variable derivative inequality](shift-information-groups.md#1-a-weighted-derivative-estimate-on-one-group) for the matrix entries and constants. It applies to each conditional tilt, whose second derivative costs at most $C\beta$. With one parity fixed, $\dot B$ is a sum of independent single-site terms, and we may subtract each conditional mean before using that inequality. Average the two parities. It follows that
$$
 \operatorname{Var}_{q_t}(\dot B)
   \ge\frac{c}{1+\beta}\sum_i\mathbb E|\nabla_i\dot B|^2.
$$
Apply the derivative inequality successively to each word of invariant derivatives starting at $i$, next visiting a neighboring $j$, and using only $i,j$ thereafter. A fixed finite list of words of length at most $m$ thus costs $C(1+\beta)^m$ times the variance. The degree is bounded. The first mixed derivative selects one bond since no two vertices have parallel bonds.

To see that some fixed $m$ suffices, remove $\beta$ and absorb the fixed $X_e,Y_e$ into the group variables and color frames. The function on a single bond has the form
$$
           H(g,k)=\tau\big((a g-g b) k^{-1}\big)
$$
with $|a|^2+|b|^2=|h_{t,e}|^2+|h_{t+1,e}|^2$. If every mixed derivative of positive order in both variables vanished at some $(g,k)$, analyticity and connectedness would make $H$ a sum of one-variable functions. Indeed the rectangle difference from that point has zero Taylor series and continues analytically. Both Haar marginals are zero since the Haar mean projects onto the trivial summand. Hence $H=0$. Vary $g k^{-1}$ near identity with $g$ fixed. The first derivative gives $a=\operatorname{Ad}_g b$ for all $g$, forcing $a=b=0$. By compactness, on $|a|^2+|b|^2=1$ the sum of squares of finitely many of the mixed derivatives has positive minimum. Mixed words with the prescribed first two differentiations suffice since the two variables commute. This proves (1).

## 2. A sharper estimate for unit quaternions

Write $P_x=I-xx^\top$ on $\mathbb R^4$. For a unit quaternion spin with tilt $k\cdot x$, $|k|\le6\beta$, and $v=u\cdot x$, we have
$$
 \operatorname{Var}(v)\ge d_*^{-1}\mathbb E |P_x u|^2 .
 \tag{4}
$$
In fact $A=\mathbb E|P_xu|^2\ge 3|u|^2/D$ by the [one-spin moment calculation](shift-information.md#1-two-boundaries-on-a-full-wilson-layer). The Hessian of $v$ is $-v$ times the metric, so
$$
 \|L v\|^2=3\mathbb E v^2+\mathbb E[(2+k\cdot x)|P_x u|^2]
              \le (D-3+2+6\beta) A=d_* A .
$$
Cauchy–Schwarz in $A=\langle v-\mathbb Ev,Lv\rangle$ proves (4).

Write $\dot B=\beta\sum q_i^\top M_e q_j$ where $M_e$ is the derivative of $q\mapsto X_e qY_e^{-1}$, and $s_e=|h_{t,e}|^2+|h_{t+1,e}|^2$. Conditional on the opposite parity apply (4) and sum. In each squared first derivative condition now on the parity of $i$, then retain the sum of the variances for the independent neighbors and apply (4) again. The two orientations of each edge cancel the factor $1/2$ from averaging the parities. Thus
$$
 \operatorname{Var}_{q_t}(\dot B)
    \ge\frac{\beta^2}{d_*^2}\sum_{e=ij}\mathbb E\|P_{q_i} M_e P_{q_j}\|_{\rm HS}^2 .
 \tag{5}
$$
The squared matrix norm before projection is $4s_e$, since left and right imaginary quaternion multiplications are trace orthogonal. The operator norm squared is at most $2s_e$ by the triangle inequality. The projection loses at most $|M_e q_j|^2+|M_e^\top q_i|^2$. Each loss has conditional mean at most $(2-4/D)s_e$, by the raw moment bound $D^{-1}\|M_e\|_{\rm HS}^2+(1-4/D)\|M_e\|_{\rm op}^2$ of the same one-spin calculation. This leaves $8s_e/D$. Sum (5) over layers and use (3) for the first line of (2).


## 3. Positivity on adjacent slices

First take the same equivariant field $b(X_t)$ at every time. For a fixed layer make the change of variables $Y'_e=q_i Y_e q_j^{-1}$ and suppress the prime. All fields vary covariantly under this change, since the time links are held fixed in the differentiation. The joint density of $X,Y$ in this frame is proportional to the pointwise product
$$
     K_{\rm bare}(X,Y) K_{\rm phys}^{\,n-1}(Y,X),
 \tag{6}
$$
where $n$ is the temporal length, $K_{\rm bare}$ includes the two spatial half weights and $\exp(\beta\sum_e X_e\cdot Y_e)$, and $K_{\rm phys}$ averages one endpoint over its gauge group. Indeed the remaining $n-1$ layers include their own gauge integrations. Both kernels in (6) are positive semidefinite. For the bare kernel expand the exponential in tensor powers. The gauge projection commutes with the bare operator. The product is positive semidefinite by the Schur product theorem, or directly by the tensor expansion. In infinite stationary time the second factor is replaced by the product of Perron functions, with the same conclusion.

At one edge write $b_L=b_e(X)X_e^{-1}$ and $b_R=X_e^{-1}b_e(X)$ for the two imaginary coordinates of the tangent vector in the ambient quaternion space. The two projection losses in (5), in the new frame, are exactly
$$
 |b_L(X)-b_L(Y)|^2,\qquad |b_R(X)-b_R(Y)|^2
$$
in some order. This follows by differentiating $X_eY_e^{-1}$ and $X_e^{-1}Y_e$, the two actions on the unit real quaternion. By (6) each expected loss is at most $\mathbb E s_e$. Therefore the expectation in (5) retains at least $2\mathbb E s_e$. For a common field, the stronger estimate holds already for the difference in (3).

For possibly different fields $b_t$ the diagonal of $\mathcal W_\mu$ is a common quadratic form $A(b_t)$. Its only off-diagonal terms are
$$
         -2\sum_t M(b_t,b_{t+1}),\qquad
 M(b,c)=\beta\,\mathbb E_{(6)}\sum_e b_e(X)\cdot c_e(Y).
$$
Indeed the derivative norms and Ricci curvature are diagonal, and only the mixed temporal face derivative joins two times. Again (6) gives $M\ge0$ as a quadratic form. Thus
$$
 \mathcal W_\mu(h)\ge\sum_t [A(b_t)-2M(b_t,b_t)].
$$
Apply the common-field bound to each summand to finish (2). The proof applies to any spatial action built into the two half weights that preserves gauge invariance. In particular it uses the temporal coupling in the constant.

## 4. What is lost in the physical transfer

Work in infinite stationary time at finite spatial volume. The following calculation works for all the groups above. Use the unprojected temporal gauge chain $P$ with stationary slice law $\nu$. For a smooth equivariant $b$, write $g=d_\nu^* b$ and
$$
 R(X,Y)=\partial_X\log P(X,Y)[b(X)],\qquad F=\|R\|_2^2,\qquad
 M=\mathbb E\,\partial_X\partial_Y B[b(X),b(Y)],
$$
where the density is relative to Haar and $B=\beta\sum_e \tau(X_eY_e^{-1})$. Let $J$ swap $X,Y$. Then
$$
 \mathbb E[R\mid X]=0,\qquad \mathbb E[R\mid Y]=Pg(Y),\qquad
 M=\langle g,Pg\rangle-\langle R,JR\rangle.
 \tag{7}
$$
The first two equalities follow from normalization and integration by parts. For the third integrate the $Y$ derivative of $R$ along $b(Y)$ against the joint density. Its negative weighted divergence is $g(Y)-JR$. This proves (7) with the indicated sign.

Put $u=(I-P^2)^{-1}Pg$ on centered functions. The inverse exists at this fixed cutoff by compactness and strict positivity. Then
$$
          I_b=R-u(Y)+Pu(X)
$$
is orthogonal to functions of either slice by (7). Expanding the quadratic forms gives the exact pair
$$
 \begin{aligned}
 \|g\|^2+2F-2M
   &=\left\langle g,\frac{1-P}{1+P}g\right\rangle+\|I_b+J I_b\|^2,\\
 \|g\|^2+2F+2M
   &=\left\langle g,\frac{1+P}{1-P}g\right\rangle+\|I_b-J I_b\|^2 .
 \end{aligned}                                                    \tag{8}
$$
The first line equals the full common-field Witten cost per time **minus** $\|db\|^2$. To check the diagonal use the single-slice divergence $g(X)-R(X,Y)-R(X,Z)$ with independent neighbors $Y,Z$ given $X$. The off-diagonal is $-2M$ as in section 3.

Let $\Pi$ be conditional expectation on the two gauge orbits, with the relative time link integrated. It commutes with $J$, and $g,u,Pu$ are invariant. The term removed from the first line by this projection is
$$
 \|(1-\Pi)(I_b+J I_b)\|^2
   = \mathbb E\operatorname{Var}_{q}(\dot B).
 \tag{9}
$$
To check the conditional law, insert an independent Haar vertex transformation of $Y$ in the two-slice integral, undo it in the fields, and retain the conditional density proportional to $e^B$. The parts of $R$ from normalizing the transition are single-slice functions. Equivariance identifies the derivative of both endpoints with $\dot B$ in that frame. This proves (9). The same statement with $I_b-JI_b$ uses opposite velocities. Equivalently $\Pi R$ is the score of the gauge-averaged transition on physical tests.

For instance in the quaternion convention, with $N_b=\mathbb E_\nu|b|^2$, (5)–(9) give
$$
 \begin{aligned}
 \|(1-\Pi)(I_b+J I_b)\|^2 &\ge\frac{4\beta^2}{d_*^2}N_b,\\
 \|(1-\Pi)(I_b-J I_b)\|^2 &\ge\frac{16\beta^2}{D\,d_*^2}N_b .
 \end{aligned}                                                   \tag{10}
$$
The argument for a single changing boundary gives $\|(1-\Pi)R\|^2\ge 2\beta^2 N_b/d_*^2$ since both projection losses are then exactly $s_e$. This is a strict, volume-independent improvement of the current cost on physical tests. In the notation of [Currents](../../quantum/currents.md), the admissible current $g(X)-\Pi R$ now costs at most $\|g\|^2+F-2\beta^2N_b/d_*^2$. It pairs with tests at $X$ by $g$ and annihilates physical tests at $Y$ by (7). In the second line of (8) one may likewise deduct the second bound of (10) before bounding the large resolvent.

These estimates give a lower bound for a signed second variation in the full Wilson path integral. Equations (8)–(10) locate the entire contribution used to prove it in the conditional noise of the time links. This contribution can be removed from a current testing physical excitations. The large resolvent in (8) still involves the signed diagonal $F$ and the transfer term $M$. No uniform bound on it in units of the physical lattice spacing follows here.

