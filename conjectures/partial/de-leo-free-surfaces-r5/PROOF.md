# Free embeddings of closed surfaces in five-space

[De Leo](https://arxiv.org/abs/2605.24610) proves in [§3](https://arxiv.org/pdf/2605.24610#page=24) that every closed surface has a free embedding into $\mathbb R^5$; this is a formalization of that argument.

A smooth map $f\colon M\to\mathbb R^5$ from a surface is free if, in a smooth chart at each point, the five vectors
```math
\partial_1f,\ \partial_2f,\ \partial_{11}f,\ \partial_{12}f,\ \partial_{22}f
```
form a basis (`Free`). A free embedding is a free map that is a topological embedding (`FreeEmbedding`).

**Theorem.**

1. If $M$ and $N$ are nonempty Hausdorff surfaces with free maps into $\mathbb R^5$, and $S$ carries the charts of a connected sum of $M$ and $N$ at arbitrarily small scales, then $S$ has a free map into $\mathbb R^5$. (`connected_sum`)
2. A compact smooth surface with a free map into $\mathbb R^5$ has a free embedding into $\mathbb R^5$. (`embed`)
3. Every compact smooth surface that is locally modelled, component by component, on flat tori, on the projective plane in homogeneous coordinates, and on connected sums of such pieces has a free embedding into $\mathbb R^5$. (`presented_embedding`)
4. Concretely, the following explicitly constructed smooth surfaces have free embeddings into $\mathbb R^5$: the sphere, the real projective plane, the torus, the Klein bottle, the closed orientable surface of every genus $g\ge0$, the connected sum of $k+1$ projective planes for every $k\ge0$, and every finite disjoint union of these. (`s2_free_embedding`, `rp2_free_embedding`, `t2_free_embedding`, `kleinBottle_free_embedding`, `orientableSurface_free_embedding`, `nonOrientableSurface_free_embedding`, `surfaceUnion_free_embedding`)

Every free map is an immersion (`Free.immersive`).

The statement for an arbitrary compact smooth surface given only as a Lean type (`DeLeo`) is reduced to the classification of closed surfaces, taken as the hypothesis `Classification`: every compact smooth surface is presented by the standard models (`of_classification`). The classification itself is not proved here.

## Proof

**Step 1. Freeness is local.** Freeness can be checked in one smooth chart at each point. A change of chart acts on the five vectors by a block triangular matrix whose diagonal blocks are the Jacobian and its symmetric square, and an invertible affine map of $\mathbb R^5$ preserves freeness. (`free_of_charts`, `affine`)

**Step 2. The collar (Lemma 1).** For $r>0$ there is a smooth map $F$ on $[0,1]\times S^1$, free for $u\in[0,1]$, equal near $u=0$ to the cylinder
```math
\big(r\cos\theta,\ r\sin\theta,\ r^2u\cos2\theta,\ r^2u\sin2\theta,\ -r^2u^2/2\big)
```
and equal near $u=1$ to the quadratic model
```math
m(x,y)=\big(x,\ y,\ \tfrac{x^2-y^2}{2},\ xy,\ \tfrac{x^2+y^2}{2}\big)
```
in polar coordinates $(x,y)=(2ru\cos\theta,2ru\sin\theta)$. (`collar`)

The map has the polar form $(a\cos\theta,\ a\sin\theta,\ ua\cos2\theta,\ ua\sin2\theta,\ c)$ in the profiles $a(u),c(u)$, rescaled as above, and its frame determinant reduces to
```math
2a^3\big((3ua'-a)c''+(2a'-3ua'')c'\big)>0 .
```
(`polar_det`, `Good`) Explicit polynomial profiles of degree nine satisfy this on $[0,1]$. Positivity of the resulting polynomial $K$ of degree $16$ and of the profile is proved by exact Bernstein expansions on rational subintervals, in place of a Sturm count; $K$ here is twice the polynomial printed in the paper. (`K_pos`, `polyA_pos`) The profiles are then corrected by terms $\delta^3A(u)\chi((u-p)/\delta)$ to agree exactly with the cylinder and the model near the two ends. The second derivatives of a correction carry a factor of at least $\delta$, so for small $\delta$ the determinant keeps its sign by compactness. (`ends`, `patch_good`, `profiles`)

**Step 3. Normalization (Lemma 2).** At a point where $f$ is free, an invertible affine map of $\mathbb R^5$ makes the $2$-jet of $f$ equal to that of $m$. (`normalize`) The remainder $H$ then has zero $2$-jet. It is replaced by $H(\delta B(x/\delta))$, where $B$ vanishes near the inner circle and is the identity outside a bounded set. The possible singularity $\delta^{-1}DH(\delta B(z))$ is controlled because $DH$ is differentiable with zero derivative at $0$. For small $\delta$ this gives a free map equal to $f$ outside a disk of radius $4\delta$ and equal to $m$ on a circle inside it. (`disk`, `regular_disk`, `normalize_collar`) With Step 2 this punctures $f$ and attaches a free collar that ends in a cylinder. (`puncture`)

**Step 4. Gluing.** The cylinder is free, and reflecting target coordinates three and four turns the cylinder at $u$ into the cylinder at $-u$. So the two collars from $M$ and $N$ agree on a neighbourhood of the seam, and the glued map on $S$ is free. (`cylinder_free`, `reflected`, `glued`, `connected_sum`) The charts of $S$ required here (`SumCharts`) are local charts on the two punctured pieces, the two annuli and the seam; no quotient topology is assumed.

**Step 5. The base pieces.** On a surface locally modelled on the flat torus, the doubly periodic free map of the plane of order two from [free tori of higher order](../../solved/de-leo-k-free-tori/) descends. (`torus_free`) On a surface with local homogeneous coordinates to the projective plane, the normalized Veronese map $v\mapsto vv^{\mathsf T}/|v|^2$ is free; it does not depend on the scale or sign of $v$, and rotations act on it linearly. (`rotate`, `projective_free`) By induction over the presentation, every model surface and every presented surface has a free map. (`Model.free`, `Presented.free`)

**Step 6. From free maps to embeddings.** Take an auxiliary smooth embedding $e$ of the compact surface $M$ into some $\mathbb R^n$. Treat the coordinates $t=e_i$ one at a time and replace $g$ by $`g+t\,v`$ for a vector $v\in\mathbb R^5$. The bad vectors, those with $g(x)+t(x)v=g(y)+t(y)v$ for some $x,y$ with $t(x)\ne t(y)$, lie in a finite union of differentiable images of open subsets of $\mathbb R^4$, so their complement is dense. Compactness lets $v$ be chosen small enough to keep $g+tv$ free. (`stable`) After this step, equal images force equal values of $t$ and equal old images. (`separate`) After all $n$ steps the map is injective, hence an embedding of the compact surface. No transversality theorem is used. $\qquad\blacksquare$ (`embed`)

**Step 7. The explicit surfaces.** The sphere, the projective plane and the torus are built as smooth manifolds with explicit atlases and are shown to be models. (`s2_model`, `rp2_model`, `t2_model`) For connected, compact, Hausdorff model surfaces $M,N$ with an orientation-reversing diffeomorphism near a disk (`HasFlip`), the connected sum is built as a quotient, proved to be a compact connected Hausdorff smooth surface, and shown to carry the charts of Step 4. (`ConnSum`, `connSum_sumCharts`, `connSum_model`) Iterating gives the Klein bottle, the orientable surfaces and the connected sums of projective planes; finite disjoint unions are presented. (`orientableSurface_model`, `nonOrientableSurface_model`, `surfaceUnion_presented`)

## Lean

| File | Content |
|---|---|
| [Statement.lean](lean/FreeSurfaces/Statement.lean) | Free maps, free embeddings and the statement |
| [Locality.lean](lean/FreeSurfaces/Locality.lean) | Freeness checked in charts |
| [Stability.lean](lean/FreeSurfaces/Stability.lean) | Small perturbations of a free map on a compact surface stay free |
| [Polar.lean](lean/FreeSurfaces/Polar.lean) | Maps in polar form |
| [Det.lean](lean/FreeSurfaces/Det.lean) | The frame determinant of a polar map |
| [Positive.lean](lean/FreeSurfaces/Positive.lean) | Positivity of the profile polynomials by Bernstein expansions |
| [Profile.lean](lean/FreeSurfaces/Profile.lean) | The positivity condition on profiles |
| [Seam.lean](lean/FreeSurfaces/Seam.lean) | The signed cylinder and gluing of free maps along a seam |
| [Cutoff.lean](lean/FreeSurfaces/Cutoff.lean) | The cutoff corrections |
| [Smooth.lean](lean/FreeSurfaces/Smooth.lean) | Corrected profiles keep the positivity condition |
| [Collar.lean](lean/FreeSurfaces/Collar.lean) | Lemma 1: the free collar |
| [Rescale.lean](lean/FreeSurfaces/Rescale.lean) | Second derivatives of the rescaled remainder |
| [Control.lean](lean/FreeSurfaces/Control.lean) | Continuity of the frame under rescaling |
| [Disk.lean](lean/FreeSurfaces/Disk.lean) | Flattening the remainder on a small disk |
| [Model.lean](lean/FreeSurfaces/Model.lean) | The quadratic model and its frame |
| [Affine.lean](lean/FreeSurfaces/Affine.lean) | Affine maps of $\mathbb R^5$ and normalization of the $2$-jet |
| [Normal.lean](lean/FreeSurfaces/Normal.lean) | Lemma 2: normalization near a point |
| [Geometry.lean](lean/FreeSurfaces/Geometry.lean) | Charts of a connected sum |
| [Surface.lean](lean/FreeSurfaces/Surface.lean) | Local freeness at a point |
| [Puncture.lean](lean/FreeSurfaces/Puncture.lean) | Puncturing a free map and attaching the collar |
| [Connected.lean](lean/FreeSurfaces/Connected.lean) | Theorem 1: connected sums of free surfaces |
| [Rotation.lean](lean/FreeSurfaces/Rotation.lean) | Rotations acting on symmetric matrices in $\mathbb R^5$ |
| [Veronese.lean](lean/FreeSurfaces/Veronese.lean) | The Veronese map in homogeneous coordinates |
| [Torus.lean](lean/FreeSurfaces/Torus.lean) | Free maps on surfaces modelled on the torus |
| [Embedding.lean](lean/FreeSurfaces/Embedding.lean) | From a free map to a free embedding |
| [Proof.lean](lean/FreeSurfaces/Proof.lean) | Models, presented surfaces and the reduction to classification |
| [Immersion.lean](lean/FreeSurfaces/Immersion.lean) | Free maps are immersions |
| [Models.lean](lean/FreeSurfaces/Models.lean) | The sphere, the projective plane and the torus as smooth surfaces |
| [Diffeo.lean](lean/FreeSurfaces/Diffeo.lean) | Diffeomorphisms that move, linearize and flip disks |
| [ConnectedManifold.lean](lean/FreeSurfaces/ConnectedManifold.lean) | The connected sum as a smooth surface |
| [Surfaces.lean](lean/FreeSurfaces/Surfaces.lean) | Klein bottle, orientable and nonorientable surfaces, disjoint unions |
| [Audit.lean](lean/FreeSurfaces/Audit.lean) | Connected sum and embedding statements, with axiom reports |
| [SurfacesAudit.lean](lean/FreeSurfaces/SurfacesAudit.lean) | The explicit surfaces, with axiom reports |
