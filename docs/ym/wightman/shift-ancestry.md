# The sizes of coverings under the actual probability law

[Positive construction](shift-positive-covers.md) · [Rare-event proof](shift-rare.md) · [Joining cylinders](shift-cylinder.md)

Here $b=b_i$, $\mathcal L_b=\lceil(\log b)^2\rceil$, and $V_{\rm phys}$ and the minimum physical side $c$ are as in the rare-event proof. We include all sufficiently late indices of the simultaneous representation. An anchor for an outgoing covering label can be any one of its inventoried flagged faces, including its base site and direction. Anchors for other objects are actual read sites. Declared sizes are those in [the positive construction](shift-positive-covers.md#1-statement).

## 1. Probability of specified sizes at specified anchors

Fix $\nu=10^3$ and choose the support ratio $\xi$ in (2) of the positive construction small enough that $\nu\xi<a_0/100$. The earlier geometric conditions on $\xi$ still apply. At any level, for any nonempty list of $n$ prescribed anchors and positive sizes $k_j$, the probability of distinct selected covering labels at those anchors with those sizes is bounded by
$$
      \exp\big(C_c V_{\rm phys}-b^{0.003} n\big)\,
                                b^{-\nu\sum_j k_j}.                    \tag{1}
$$
This bounds the probability **summed over the unspecified details** of the labels. If the requirements are impossible the probability is zero. In particular disjointness of inventories is always in force. The same proof permits testing an arbitrary incident site per label in place of its flag, at the cost of decreasing $\nu$ by a factor two.

At the bare step the covering components are connected sets of flagged faces. Use, for example, declared size four times the number of faces of the component. A traversal from the anchor has at most $C^h$ choices at total face count $h$. Apply (1) of [the rare-event proof](shift-rare.md#1-statement) to the flagged faces, retaining a fixed fraction at different sites. Summation gives (1) with room to spare.

Assume (1) for the input covering. At this step temporarily denote the input coefficient by $b$ and the output by $b'$. For each of the $n$ demanded outgoing labels we have a connected family in the positive construction. Denote the total lengths of the marked incidences, incoming covering labels and optional selections by $h_1,h_2,h_3$, respectively, with $h=h_1+h_2+h_3$. Thus $h_1\ge n$, because of the mandatory outgoing flags. No selected incidence or label is used twice. By (2) there,
$$
                        \sum_j k_j\le n+\xi h.                         \tag{2}
$$

We justify a counting convention for the union bound. There are at most $F^h$ required lists of positions, types and lengths for fixed outgoing anchors and total $h$, where $F=(1+\log b)^C$. **One need not count all the possible graphs on the supports.** For a family of total length $h'$ start from its requested anchor and traverse a tree on its connected enclosing little balls, twice if necessary, visiting one specified location of each constituent. The centers of successive balls are at distance at most $C\mathcal L_b$. Insert a detour to the chosen site of each constituent in its enclosing ball. This takes at most $C h'$ steps of length at most $C\mathcal L_b$, each with at most $F$ choices. Record at the visits the object type and length, using a unary length code, and separate consecutive records at the same site. The total additional length is $O(h')$. An input anchor in a finer block costs at most another $F$ choices for its offset. The types include the round of an optional selection but need not specify its microscopic label, only a chosen incident site and its length. The fixed mark types at a site have at most $F$ choices. Concatenating the rooted records with separators proves the claim regardless of coincidences of projection or spatial winding. The positions in this list are necessary conditions only. We need no estimate on the number of ways of realizing a connected graph with those positions.

For a fixed list use the following probability bounds.

* For the marked incidences use [(2) of the rare-event proof](shift-rare.md#1-statement), giving $\exp(C_c' V_{\rm phys}-b^{0.005}h_1)$ after allowing $b'\sim b$.
* For the incoming labels use (1), dropping the extra negative term in the exponent, giving $\exp(C_c V_{\rm phys}) b^{-\nu h_2}$. These two sets of requirements may be dependent. Take the square root of the product of the bounds for their intersection. The root is taken **after** summing over unspecified labels.
* Condition on the preceding choices for the first optional round. For specified locations and lengths the probability of finding the requested list of distinct selections is at most the product of the price sums at the individual locations and lengths, by dropping distinctness after using the product estimate on distinct lists. By (1) of the positive construction it costs at most $b^{-a_0}$ per unit of length. Use the same estimate conditional on the first round and on the surviving components for the second round. The extra unary choices also have these bounds. Thus the product cost for both rounds is $b^{-a_0 h_3}$. The requirements on the marks and incoming labels were imposed before these rounds. The probability bounds remain valid for the coupled selection law: the second round can forget only data irrelevant to its conditional probabilities.

Take $C_c$ in (1) at least $C'_c$ and the bare constant. The global positive price after combining the two dependent requirements is at most $C_c V_{\rm phys}$ without accumulation over stages. This uses the same physical volume before and after each step. After paying $F^h$ and summing the records one can reserve $b^{-a_0 h/2}$ and $\exp(-b^{0.005}h_1/4)$, with a further summable geometric factor in $h$. Use (2), $h_1\ge n$, $b'/b\to1$ and the choice of $\xi$ to obtain (1) with $b'$ at the output. This proves induction. To start at an incident site rather than an inventory anchor one may first sum over all possible anchors at distance at most $C k\mathcal L_b$ from the site. This costs a factor at most $F(1+k)^4$ per size $k$, which proves the final variant.

## 2. A coarse partition into cells

At the last level, with $b=b_i$, also expand the ordinary small log terms by
$$
        e^{-T_\alpha}=e^{-\|T_\alpha\|_\infty}
                         (1+e^{\|T_\alpha\|_\infty-T_\alpha}-1).
$$
Use a positive selection as before. The conditional selection probabilities are bounded by $2\|T_\alpha\|_\infty$, independently for different terms given the field and the covering. Their price sum at one site and a specified size $k$ is at most $2 b^{-M k}$. Retain the scalar factors in the partition function.

Partition the lattice into rectangular cells with side lengths in $[H,2H]$ where $H$ is an integer between $\frac12 b^{1/4-1/400}$ and $2 b^{1/4-1/400}$. It will suffice that $H$ be comparable to this power and fixed for the different periods of a comparison. Call a cell dirty when it contains any of the following:
* the base of a face of chord at least $\epsilon_b=b^{-1/2+1/200}$,
* a site in the connected enclosing certificate of a selected covering label,
* a site in the analogous certificate of a selected ordinary small log term.

Include the uncontracted status vertices in the reads and one additional layer if needed. These enclosing sets are for the tests here, without changing compatibility. Use connected lattice neighborhoods joining the certifying balls, adding the short paths in a traversal if necessary. For time-local labels use the same choice on the common time cover with the spatial quotient fixed. When only a price sum at actual reads is known, summing over labels whose size-$k$ certificate meets a site costs a further factor $F(1+k)^4$ by summing over reads within $C k\mathcal L_b$. The same assertion holds with any fixed number of **cell** layers added around every dirty cell. For the union of two independent copies and any specified $q$ distinct cells,
$$
     \Pr(\text{all dirty})\le
                        \exp(C_c' V_{\rm phys})\, b^{-a q}           \tag{3}
$$
with some $a>0$ independent of $b$, the periods and the number of cells. In particular the rate per cell is arbitrarily large on sufficiently late fixed levels. The extra factor from adding a fixed number of cell layers only affects $a$ and the starting index.

Here are counting details for this assertion. A connected size certificate of $k$ balls of radius $\mathcal L_b$ can meet at most
$$
                       C(1+k\mathcal L_b/H)                         \tag{4}
$$
distinct cells. Traverse its tree along lattice paths of total length at most $C k \mathcal L_b$, grouping into runs of length $\le H/2$, and use $\mathcal L_b=o(H)$. A fixed-radius thickening in cell units still satisfies (4) with a different $C$. Thus (4) is at most $C'k$.

First consider a list of specified cells that must all be met by covering labels in one copy. Choose a sublist of distinct selected labels witnessing the demands, successively taking the first cell not yet accounted for in a fixed ordering. One may use the **predicted** set of cells along the whole traversal of a chosen label to declare cells accounted for, even if some were only near its actual footprint. This only relaxes the requirements. For total size $K$ the choices of the lengths and the traversals, with an anchor location, cost at most
$$
                               b^{10K}
$$
for large $b$. Indeed for one size $k$ start at an incident site within $O(H)$ of the required cell, at cost $C H^4$, and traverse as in section 1 at cost $F^k$, recording the anchor. All sites and hence a superset of the cells that could be met can be recorded by the enclosing balls of that traversal. There are at most $2^K$ compositions of $K$. This is an overcount with no factorial in the number of cells. There is also no power of $H$ at each *site* of a support. Since $K\ge q/C'$ by (4), use (1) and sum over $K$ to get the required price. For the selected ordinary log terms the same proof uses the conditional price sum with a prescribed incident site and size. For the chord test use (1) of the rare-event proof and the $C H^4$ choices per cell, keeping a fixed fraction of distinct sites after accounting for the fixed number of neighboring cells. For the union in (3) assign a witness type and a copy at each cell, and use just the largest sublist. There are at most $C^q$ assignments. This proves (3), with the empty-list case given by the trivial bound one.

We will also need the probability that a **single** selected covering or ordinary term has size at least $K$ somewhere on a spatial $r$ cylinder of time $T$. The same bounds and a union over sites give
$$
               C r^3 T\,\exp(C_c V_{\rm phys})\, b^{-100 K}.          \tag{5}
$$
In (3) and (5) there is still a global positive error in the exponent. The choice of an index at which this error can be paid is made in [the cylinder proof](shift-cylinder.md). These inequalities do not assert small conditional probabilities if one prescribes an arbitrary coarse field on a large torus.

