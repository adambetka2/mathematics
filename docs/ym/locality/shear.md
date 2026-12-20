# A triangular Gaussian trial in gauge directions

19 December 2026 · [The lower bound and the log vacuum](polar.md)

This note proves half of the energy estimate used there. It works for every $N\ge5$, $n=N^3$ and $0<h\le1$ with an absolute constant. In the notation of [the main note](polar.md),
$$
 E\le h\operatorname{Tr} B+Cnh(\sqrt h+1/n).
 \tag{1}
$$
This is a variational bound for the continuous-time link Hamiltonian. Nothing here compares the cost of the vacuum and its first excitation.

## Why change a Gaussian?

Use stereographic coordinates independently on each link,
$$
 U(z)=\frac{(1-|z|^2/16,\ z/2)}{1+|z|^2/16},\qquad
 ds^2=\omega^2 |dz|^2,\quad \omega=(1+|z|^2/16)^{-1}.
$$
The linear trial with precision $B+\delta I$ and covariance $h(B+\delta I)^{-1}/2$ pays $O(h\delta)$ per site for artificially confining gauge directions. Its fourth-order potential remainder costs $O(h^2/\delta^2)$. Balancing gives a relative $h^{1/3}$ error. The second cost comes partly from following a flat direction in a straight line. We bend the trial along a gauge orbit to quadratic order. Only the transverse part of that shift is needed, so the change of variables has determinant one.

## 1. The random variables

Write the real link space as the orthogonal sum of the gradient space $G$, the constant space $K$ and their joint orthogonal complement $T$. The gradient convention is $(d_0\xi)_{xy}=\xi_y-\xi_x$. Let $\Pi$ be projection onto $G^\perp$. Set $\delta=\sqrt h$. Use precision L equal to $\delta I$ on G, $I$ on K, and B on T. Take $l\in G$ and $y\in G^\perp$ independently Gaussian with $l+y$ centered of covariance $hL^{-1}/2$. Write $l=d_0\xi$ with $\xi$ mean zero in space. Set
$$
 q^0_{xy}=-\tfrac12\xi_x\times\xi_y,\qquad
 q(l)=\Pi q^0,\qquad z=l+y+q(l).
$$
The map $(l,y)\mapsto z$ has inverse $l=(I-\Pi)z$, $y=\Pi z-q(l)$. It is a global polynomial diffeomorphism with unit Jacobian. Our trial is the square root of the resulting probability density relative to Haar measure. Its weak form energy is finite. For fixed N and h, both the inverse map and its derivatives have polynomial growth, and the original Gaussian falls faster than any power of $|z|$. This also controls the tails at the omitted poles of the stereographic charts.

Let $\rho=h/\delta=\sqrt h$. For any fixed finite moment order $p\ge2$, each site or link block satisfies
$$
 \|l_e\|_p+\|\xi_x\|_p\le C_p\sqrt\rho,\quad
 \|y_e\|_p+\|(Ly)_e\|_p\le C_p\sqrt h,\quad
 \|q_e\|_p\le C_p\rho,\quad
 \mathbb E\|D_l q\|_{\rm HS}^2\le C n\rho .
 \tag{2}
$$
Here and below the norms are over the trial distribution. To see the first two bounds, the sums $n^{-1}\sum_{k\ne0}s(k)^{-j}$ for $j=1,2$ are bounded uniformly in three dimensions. In centered representatives the shell $|k|_\infty=r$ has $O(r^2)$ points and $s(k)\ge c r/N$. The linear map $l\mapsto\xi_x$ has squared Hilbert–Schmidt norm bounded by the same sum for $j=2$ times the color dimension. This gives the last bound by the product rule and contraction of $\Pi$. Likewise $\mathbb E\|q\|^2\le C n\rho^2$ by projection. Translation invariance gives the estimate per block since there are only three orientations. For completeness, scalar quadratic Gaussian polynomials have $L^p$ norm bounded by a constant depending only on p times their $L^2$ norm. Diagonalize the quadratic part, subtract its mean and expand any even moment. Each surviving index appears at least twice, so every resulting coefficient sum is bounded by the corresponding power of the squared coefficient norm. Reinsert the mean and linear part by the triangle inequality. This argument also applies to the momentum correction below.

## 2. Kinetic energy

The negative h times the Euclidean gradient of the log square root before correcting the Haar density is
$$
 p=L(l+y)-(D_l q)^* Ly .
$$
The correction lies in G and has zero mean conditionally on l. Its expected square is at most $Ch\mathbb E\|D_lq\|_{\rm HS}^2$ by independence and the uniform bound on L. In particular
$$
 \mathbb E\|p\|^2\le\tfrac h2\operatorname{Tr} L+Cnh\rho .
$$
Each block $p_e$ has fourth moment bounded by $Ch^2$ by translation invariance and the quadratic polynomial observation. The Haar volume element is proportional to $\prod_e\omega_e^3$. Thus the kinetic energy is
$$
 \sum_e\mathbb E\left|(1+|z_e|^2/16)p_e-3hz_e/16\right|^2
 \le\tfrac h2\operatorname{Tr} L+Cnh\rho .
$$
Indeed the $L^2$ norm per block of the change to $p_e$ is bounded by $C(\rho\sqrt h+h\sqrt\rho)\le C\rho\sqrt h$ using (2).

## 3. Potential energy

Write the Taylor expansion of a face of $W(z)=(U_p(z)-1)/\sqrt2$ at zero as $A_0z+Q_2(z,z)+Q_3(z,z,z)+\mathcal R_4(z)$, using symmetric multilinear terms. All derivatives through order four are uniformly bounded on the full real chart by the stereographic formula. Each face only involves four links.

The pure gauge links $\exp(-t\xi_x/2)\exp(t\xi_y/2)$, with imaginary quaternion exponents, have stereographic coordinates $t l_{xy}+t^2 q^0_{xy}+O(t^3)$. This follows by multiplication to second order, with the factor two from the chart. Their plaquettes are identically one. Hence
$$
 A_0 q+Q_2(l,l)=0,
$$
since $q^0-q$ is a gradient. After substitution the face field has the form
$$
 W_p=(A_0 y)_p+D_p+R_p,
 \quad D=2Q_2(l,y)+2Q_2(l,q)+Q_3(l,l,l).
$$
The bounds (2) give $\|D_p\|_2\le C h^{3/4}$, $\|R_p\|_2\le Ch$. Every term of D is odd in l, so its scalar product with $A_0y$ averages to zero. Consequently
$$
 \mathbb E V\le \tfrac h2\operatorname{Tr}(B^2 L^{-1})+C n h^{3/2}.
$$
Together with the kinetic estimate this proves (1), since $L+B^2 L^{-1}$ equals $2B$ on T, $\delta I$ on G, and I on the nine-dimensional constant space.

## What this does and does not use

The cross product term is the first noncommuting correction. In a commuting model it vanishes. It corrects the choice of coordinates along gauge directions. Its presence does not itself give a positive physical mass. The uniform estimates use the three-dimensional sum of the inverse Laplacian and the determinant-one transverse shift. No statement about a global gauge slice or concentration on a single chart for the true vacuum is necessary.
