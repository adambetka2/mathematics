# Jet interior for grouped pullbacks

[Gromov, item 75, p. 68](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=68) asks about sums of pullbacks of Euclidean metrics with one squared smooth weight per group. Items [57 and 58, p. 50](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/nash-copy-Oct9.pdf#page=50) include unweighted coordinates. The global questions concern decompositions of actual metrics on manifolds. The target here is the open finite-jet question in this folder.

For every positive dimension $n$ and assignment of $d$ scalar potentials to $a$ nonempty weighted groups and any unweighted remainder, fix a point of any nonempty open chart. For every rectangular jet size $k>2(a+d+1)n$, the image has nonempty interior exactly when $a+d\ge n(n+1)/2$. Ask this for smooth squared weights, for smooth signed weights and for formal signed weights. Sufficiency is to hold at every jet size. The locked statement is `Wave3.Pullbacks.Frame.JetInterior`.

The repository has necessity and the upper bound with $a=d=n(n+1)/2$. I found no general answer here or in the literature and Lean searches, including the 57 titles in OpenAlex citing Gromov. The search has gaps. Direct requests to LeanSearch, the Reservoir API and Semantic Scholar failed.

If true this determines exactly what the dimension obstruction permits at finite order, including equality. Try the linearization with all weights one. Use the tangential derivatives in one distinguished direction, the normal Hessians and the weight variations to obtain an onto symbol, and solve the jet equations in order. The inverse function theorem would then give an open set in each finite order.

## Stronger target for all orders

The second target `FormalThreshold` asks whether, for every such assignment and positive dimension, $a+d\ge n(n+1)/2$ is equivalent to representing **every** formal symmetric tensor with positive definite value at the origin by a single set of formal potentials and squared weights, with each weight strictly positive at the origin. Coefficients are unscaled partial derivatives. It also asks for smooth data on any open chart realizing every prescribed finite box cut from such a tensor at one point.

A formal solution fixes all derivatives simultaneously. Neither a smooth solution on a neighborhood nor a convergent formal power series is part of this statement. I found no general solution for this weighted problem in the additional search for analytic and formal local results. Try a flat two-jet of the metric with rank-one normal Hessians. Variations in order at least three have nonlinear errors in higher orders. Combined with the preceding finite-order argument this may allow every positive definite jet via rescaling.
