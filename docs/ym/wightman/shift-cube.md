# A finite plaquette reconstruction algorithm and its ambiguity on one cube

[Local rational theorem](shift-reconstruction.md) · [Covariant curl](shift-hodge.md) · [The single-slice calculation](shift-slice.md)

This note makes the local algorithm independent of any search for a polynomial degree in the rational inverse. All matrices have the [tip convention](shift-reconstruction.md). One elementary four-cube has 24 faces. At $w$ take only the following **18**.

* Use the six $P_{ij}=P_{ij}(w)$.
* For every $i<j<k$ use $Q_{ij,k}=P_{ij}(w-e_k)$ and the two analogous squares $Q_{ik,j},Q_{jk,i}$.

Given the four links $L_i=U_i(w-e_i)$, put $Z_{ij,k}=L_k^{-1} Q_{ij,k} L_k$. The unknowns in the following equations are just those four group elements,
$$
            Z_{ij,k} P_{ik} Z_{jk,i}
                  =P_{jk} Z_{ik,j} P_{ij} \qquad(i<j<k).        \tag{1}
$$
Indeed, a path from $w-e_i-e_j-e_k$ taking steps $ijk$ can be changed to $kji$ either by $ijk\to jik\to jki\to kji$ or by $ijk\to ikj\to kij\to kji$. Multiply on the right at each interchange. The first and last steps of the path account for the difference between $P$ and $Z$.

## 1. The finite list

The map from $(L,P,(Q_{ij,k},Q_{jk,i})_{i<j<k})$ to all 18 readings leaves the last 14 given matrices $P,Q$ as they are and solves (1) for the four remaining $Q_{ik,j}$. Denote it by $\Phi$. On the compact group this is a map between products of the same dimension. For independent Haar links in the cube, the **input** of $\Phi$ has product Haar law.

To check the last fact, first take the four $L_i$ at the tip. On the preceding level each $P_{ij}$ uses its own pair of fresh links via their relative product. This makes all six independent Haar given $L$. One level earlier each triple $i,j,k$ has its own three fresh links from a common start. Given the later links, the two selected $Q$ matrices are fixed left and right translates of the two relative products from a tree on those three fresh links. Therefore they too are independent Haar. Every choice in these steps can be realized by links. The six remaining faces of the four-cube are not prescribed.

The absolute Jacobian of $\Phi$ is
$$
                          |\det F_w|,                          \tag{2}
$$
where $F_w$ is [the four incoming block](shift-hodge.md#2-an-exact-identity-at-the-tip-of-a-cube), evaluated on any realization. To see it, hold all 18 readings fixed and vary $L_i$ with left velocity $h_i$. The left velocity of $Z_{ij,k}$ is
$$
          \operatorname{Ad}_{L_k^{-1}}(\operatorname{Ad}_{Q_{ij,k}}-1)h_k .
$$
Move the left velocity of each side of (1) back to the common path origin by the adjoint of the $ijk$ path. For the first factor this gives the difference of the transports along $ji$ and $ij$, applied to $h_k$. The prefix before the second varying factor has changed the path to $jki$, so it gives the difference of $kj$ and $jk$ on $h_i$. On the other side the prefix gives $ikj$, hence the difference of $ki$ and $ik$ on $h_j$. Subtracting gives the negative of the incoming row, up to the conventional row signs. Varying the solved-for $Q_{ik,j}$ in that equation instead is an isometry of one output. This proves (2) by implicit differentiation of the four identities.

It follows from the principal triple witness that the determinant is nonzero almost surely. Therefore almost every actual tuple has a finite nonempty list of solutions of (1), all regular. Indeed the pushforward is absolutely continuous by local inverse charts. Sard's theorem and compactness finish the argument. Any law with a density on the original links has the same almost sure conclusion. The density of the tuple under product Haar is, at regular values, the sum of $1/|\det F_w|$ over that list, by the area formula.

**The ambiguity is real.** Project the four unknowns to $G/Z(G)$, since (1) only uses conjugations by them. At fixed 14 readings, the resulting map $(G/Z(G))^4\to G^4$ computing the missing four matrices has degree zero. Move the 14 given matrices to identity by continuous paths. The final map is constant. Both compact products are oriented, so every attained regular value has at least two projectively distinct preimages. Thus even when the infinitesimal inverse works, these 18 local readings alone admit alternatives beyond center changes.

## 2. Selecting at the next vertex

At each $w=v-e_i$ solve (1) and form the finite lists. Use the six additional faces at $v$. For a choice of previous links $O_i^{ij}=U_i(v-e_i-e_j)$ from those lists, the four current links $L_i=U_i(v-e_i)$ must satisfy
$$
             L_j=(O_i^{ij})^{-1}O_j^{ij} L_i P_{ij}(v)^{-1}.
                                                                  \tag{3}
$$
For each choice, a spanning tree of the complete graph on four indices determines all links from the first one. The other three edges impose three group conjugation tests. One can instead solve (3) as a real polynomial system in the matrix entries with the group constraints. A compatible choice always exists for actual data.

**Every compatible choice returns the same four projective links almost surely**, even if neighbor lists were formed separately. For a proof, normalize the four top links of each previous cube on the right by the inverses of the true top links. The solution list to (1) transforms by exactly these same four right multiplications. Indeed $P_{ij}$ transforms by $r_j^{-1}P_{ij}r_i$ and $Z_{ij,k}$ by $r_k^{-1} Z_{ij,k} r_k$. The two sides of (1) transform by identical left and right multipliers. Thus the finite lists of **ratios** depend only on the strictly earlier links. This property does not require the separate lower cube realizations to agree.

Now use [the six-pair count](shift-reconstruction.md#3-the-six-equations-exclude-every-noncentral-branch). Here is a real dimension version of that count. At fixed earlier data and fixed choices of previous ratios, stratify the four final ratios by their orbit dimensions $d_i$ under conjugation. The strata of an element of class dimension $d$ have dimension at most $3d/2$. In compact coordinates this follows by the normal slice $g\exp X$ with $X$ in the Lie centralizer of $g$. Near $g$ a conjugacy class of unchanged dimension requires $X$ to be central in this centralizer. Indeed on the perpendicular space no new fixed vector can appear, so the entire old centralizer must still be fixed. Its center acts faithfully by commuting skew maps on the $d$-dimensional complement, with at most $d/2$ rotation planes. The local conjugations cost $d$ more parameters. Equivalently one can use the complex dimension estimate there.

For each choice of a largest orbit, the first pair and three other ratios dimension bound, followed by five centralizer bounds, leaves dimension at most $12\dim G-\max_i d_i/2$ for the twelve true earlier links if any final ratio is noncentral. These are ordinary semialgebraic dimension counts. Each one-pair fiber for the last unknown link is empty or a coset of the specified centralizer. The projection of a set of dimension less than $12\dim G$ has Haar measure zero there. The compact matrix groups here are real algebraic. For instance one can separate any matrix outside a compact subgroup of the unitary group by approximating a continuous separating function on the two cosets by polynomials in entries and conjugates, then averaging over the subgroup to get a polynomial constant on each of the cosets. Subtract the value on the subgroup and use finite generation of the resulting ideal. This also justifies measurability of the existence tests by real quantifier elimination.

The lists are finite for almost every earlier sample by the normalization and `1. Apply the preceding argument conditionally and then integrate. This proves the claimed selection. The result uses 18 faces per previous cube and the six new faces, with any coincident readings shared. It also proves that the successful final list is finite, since $Z(G)$ is finite. The rational reconstruction theorem is a stronger statement about the form of the selected answer.

## 3. Formal scope

[`Reconstruct.compare`](../../../ym/lean/ym_mass_gap/shift/reconstruction.lean) checks the finite group calculation turning equality of a face into equality of the two path changes. `normalize` and `remaining` give the right change of coordinates and the residual flat equation. `Reconstruct.rigidity` proves the six-pair argument including the recovery of the missing largest-orbit ratio and the ordering of the five remaining pairs. It uses rank laws `Ranks` for adjoining a single element and for the dimension saved when its conjugation of a known element is known. In the complex proof the rank is transcendence degree over the earlier algebraic closure, capped at $12D$ for unrestricted subgroups, and measured on the field generated by their matrix entries. Capping respects both upper increment bounds since the allowed increments are nonnegative. The geometry producing those rank laws, the local inverse theorem and the analytic assertions are on paper.


The spatial file also proves [`Reconstruct.braid`](../../../ym/lean/ym_mass_gap/shift/spatial.lean), equation (1) expanded into the twelve original link variables. In the [quaternion experiment](../../../ym/experiments/shifted_reconstruction.py) each of the four adjacent cubes produced a competing root of opposite Jacobian sign. For those two choices per cube the six remaining equations form a real homogeneous $24\times16$ linear system in four quaternion unknowns. In the [recorded run](../../../ym/data/shifted-reconstruction.txt) the correct combination gave one null direction and recovered the four adjoint rotations to $8\times10^{-16}$. The 15 other combinations had least singular value at least $0.128$. The check does not presume to enumerate every algebraic root. It also compares (2) to finite differences of the four solved face equations with relative error below $10^{-9}$.

