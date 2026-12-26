# Higher isometric jets

[Gromov, items 73 and 74, p. 67](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=67) considers the graded fully symmetric forms obtained by symmetrizing the pairings on the quotient by lower positive orders at each order $1,\ldots,\ell$. The source asks about actual maps for prescribed data and regularity. The exact unsettled question in this folder concerns the image of jets at one point for the second-order pair $(g,K)$ in the existing definitions. Equality is the gap for all $n\ge2$.

## Targets

For $n,\ell\ge1$, set $Q(n,\ell)=\sum_{j=1}^\ell \binom{n+2j-1}{2j}$. In fixed coordinates use the fully symmetrized products $G_j=\mathrm{Sym}\sum_{r=1}^q (D^j f_r)\otimes(D^j f_r)$. At every fixed point of every open chart, the image of the jets of all $G_j$ with each derivative index below $k$ should have nonempty interior when $q\ge Q(n,\ell)$, for every $k$. For $k>(q+1)n\ell$ this should be an equivalence. Ask it both for formal derivatives and for genuine smooth functions. State the second-order result directly for the repository's `observe` and `actual` too.

The second-order necessity, strict sufficiency and the one-dimensional case are in the folder. I found no general equality result in the code and literature searches, including the titles of 57 OpenAlex and 55 Semantic Scholar citations of Gromov. Direct access to DataCite, LeanSearch and the Reservoir API failed. This would close the dimension gap at finite order without treating every prescribed metric or neighborhood solvability.

## Approach

Choose $f_r=\exp(u_r\cdot x)$ and test the linearization with perturbations $\exp((t-u_r)\cdot x)$ in one coordinate at a time. The derivatives of the response separate into powers of $t$ and a matrix whose columns at $t=0$ are the signed even powers of the $u_r$. By polynomial independence they can span all the outputs simultaneously. A finite jet functional which annihilates the image would vanish as a polynomial in $t$. Finish by submersion and finite Taylor realization.
