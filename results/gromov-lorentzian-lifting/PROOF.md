# Pseudo-Euclidean targets: algebraic embeddings, rigidity and Lorentzian lifting

Gromov's survey (p. 38, Remark (b)) notes that a linear right inverse of the linearized metric operator gives isometric maps into a split pseudo-Euclidean space by an algebraic formula; here this and the threshold results for item 77 are carried over to targets $\mathbb R^{q_+,q_-}$, including short lifting of Lorentzian metric families as in [arXiv:1311.6203](https://arxiv.org/abs/1311.6203).

Write $s_n=n(n+1)/2$. Let $\mathbb R^{q_+,q_-}$ carry the form $\eta=\sum_{r\le q_+}dy_r^2-\sum_{r>q_+}dy_r^2$ and write $g_X=X^*\eta$ and $L_X=dg_X$. All manifolds are smooth, Hausdorff and second countable. A generic class is a set of maps open and dense in the strong Whitney topology.

**Theorem 1 (algebraic embeddings).** Let $n\ge1$, $q>s_n$ and $M$ an $n$-manifold. There are a generic class $\mathcal U$ of maps $M\to\mathbb R^q$ and operators $R_f$ on symmetric tensors such that for every $f\in\mathcal U$ and every smooth symmetric $2$-tensor $g$ on $M$, of any signature or none,
$$
F=\big(f+v,\;v\big)\colon M\to\mathbb R^{q,q},\qquad v=R_f\big(g-g_f\big),
$$
is an immersion with $F^*\eta=g$, and $F$ is a proper embedding whenever $f$ is. If $M$ admits a proper embedding into $\mathbb R^q$, then $\mathcal U$ contains one. For $n\ge3$ a proper embedding $M\to\mathbb R^q$ always exists, so every $g$ is induced by a proper embedding into $\mathbb R^{q,q}$. In particular every smooth spacetime metric on a $4$-manifold is induced by a proper embedding into $\mathbb R^{11,11}$.

**Theorem 2 (thresholds).** Let $n\ge1$ and $q=q_++q_-$.

1. If $q\le s_n$, no finite-order differential right inverse of $L_X$ exists, even on jets at one point.
2. If $q>s_n$, there is a generic class of maps $M\to\mathbb R^{q_+,q_-}$ with a finite-order differential right inverse of $L_X$, on which the metric operator is locally open (nearby metrics are induced by nearby maps of the class) and which has compact-parameter short lifting.
3. If $q<s_n$, generic immersions are rigid: any map inducing the same metric on an open set is locally, and on connected open sets globally, of the form $BX+c$ with $B^{\mathsf T}\eta B=\eta$.

**Theorem 3 (Lorentzian lifting).** Let $n\ge1$, $q_++q_->s_n$ and $p+m=n$. On a generic class with compact-parameter short lifting, the following holds. Let $P$ be compact, $X_a$ ($a\in P$) a continuous family in the class whose metrics have signature $(p,m)$ on an open set $U$, and $g(t,a)$ a family of symmetric tensors, smooth in space and continuous in $(t,a)$, with $g(0,a)=g_{X_a}$ and $g(t,a)=g_{X_a}$ outside a compact $K\subset V\subset U$. Then there are $\varepsilon>0$, a compact $D\subset V$ and a family $Y(t,a)$ in the class with $Y(0,a)=X_a$, $Y=X$ outside $D$, metrics of signature $(p,m)$ on $U$, $g_{Y(t,a)}=g(t,a)$ on $U$ for $t\le\varepsilon$, and $Y(t,a)=X_a$ for all $t$ whenever $g(\cdot,a)$ is constant. The case $n=4$, $\mathbb R^{10,1}$, signature $(3,1)$ is the spacetime case.

**Theorem 4 (splitting and integration).** If $q_++q_->s_n$, on a generic class every $X$ has a linear right inverse $R$ of $L_X$ that is local (it vanishes where the input vanishes on an open set). Every smooth $V$ splits as $V=RL_XV+(V-RL_XV)$ into a lift and an infinitesimal bending, both supported where $V$ is. Every compactly supported $h$ is the velocity of a path $Y_t$, $|t|\le\varepsilon$, in the class with $g_{Y_t}=g_X+t\,h$, $Y_t=X$ outside a compact set and $\partial_tY_t|_{t=0}=Rh$. Every compactly supported infinitesimal bending is the velocity of a path of isometric maps.

## Proof

**Step 1. A global linear inverse.** For $q>s_n$ there are a cover, a partition of unity and a generic class $\mathcal U$ on which the Euclidean linearized operator has a global linear right inverse $R_f$ given by a finite-order rule. (`global_linear`)

**Step 2. The split ansatz.** For $F=(f+v,v)$ in $\mathbb R^{q,q}$,
$$
F^*\eta=|d(f+v)|^2-|dv|^2=g_f+L_fv .
$$
With $v=R_f(g-g_f)$ this is $g$. The difference of the two blocks of $F$ is $f$, so $F$ is an immersion when $f$ is, injective when $f$ is, and proper when $f$ is. (`metricSig_splitAnsatz`, `splitAnsatz_immersion`, `splitAnsatz_injective`, `splitAnsatz_proper`, `splitAnsatz_properEmbedding`)

**Step 3. Proper embeddings.** Proper embeddings form a strongly open set, so the generic class contains one near any proper embedding. This proves Theorem 1 relative to a given proper embedding. (`properEmbedding_open`, `global_algebraic_embedding`, `spacetime_4d_algebraic_embedding`) For $n\ge3$, $q>s_n$ implies $q\ge2n+1$. There are smooth proper maps, hence proper immersions for $q>s_n$, and the easy Whitney theorem makes them proper embeddings. (`exists_smooth_proper_map`, `exists_proper_immersion_of_slots_lt`, `exists_properEmbedding_of_proper_immersion`, `exists_properEmbedding_of_slots_lt`, `global_algebraic_embedding_unconditional`, `spacetime_4d_algebraic_embedding_unconditional`)

**Step 4. The obstruction.** The linearized operator $L_X$ with signature $\eta$ uses one derivative and kills constant vectors. A prolonged right inverse would then force $q>s_n$ by counting jets. (`metric_threshold_sig`, `metric_threshold_sig_on_fields`, `sharp_obstruction_pseudo_euclidean`)

**Step 5. Inversion with signature.** Multiplying the $r$-th coordinate by $\eta_r$ turns the Euclidean linearization into the one for $\eta$, because $\eta_r^2=1$. So the Euclidean inverse composed with this flip inverts $L_X$. (`infinitesimalSig`)

**Step 6. Openness and lifting.** A Nash–Moser iteration with the signature inverse solves $g_{X+u}=g_X+e$ for small compactly supported $e$ with tame estimates. Gluing over a cover gives local openness, and a repair argument over compact parameter spaces gives short lifting. (`SetupSig.run`, `compact_inversionSig`, `localizedSig`, `locally_openSig`, `repairSig`, `liftingSig`, `parametric_pseudo_euclidean`)

**Step 7. Rigidity below the threshold.** For $q<s_n$ the polynomial certificate of [Cartan rigidity](../gromov-76-cartan-rigidity/) carries over: a generic immersion has a jet-level certificate that forces every local realization to be a pseudo-orthogonal motion, and connectedness makes the motion global. (`certificateSig`, `rigidAndGlobalSig`, `genericSig`, `cartan76_pseudo_euclidean`)

**Step 8. Lorentzian lifting.** Lift the metric family on finitely many compact pieces of $K$, as in Step 6. Signature $(p,m)$ is an open condition and the deformation is supported in a compact set, so for a uniform short time the signature persists along the whole compact family. (`hasMatSignature_open`, `signature_stable_family`, `EvolvingData.finite`, `evolving_signature_lifts`, `lorentzian_lifting`, `lorentzian_lifting_11d`)

**Step 9. Splitting and integration.** A linear local right inverse exists on the generic class. The splitting follows from $L_XRL_XV=L_XV$. Integrating $Rh$ with Step 6 gives the paths. $\qquad\blacksquare$ (`exists_linear_same_inv`, `integrate_variationSig`, `lorentzian_splitting_and_integration`)

## Lean

| File | Content |
|---|---|
| [Lorentz.lean](lean/Gromov/Lorentz.lean) | The library root |
| [Statement.lean](lean/Gromov/Lorentz/Statement.lean) | Signatures, the split ansatz, all statements |
| [Algebraic.lean](lean/Gromov/Lorentz/Algebraic.lean) | Theorem 1 relative to a proper embedding |
| [Whitney.lean](lean/Gromov/Lorentz/Whitney.lean) | Proper embeddings for $n\ge3$, $q>s_n$, and Theorem 1 without assumptions |
| [Pseudo77.lean](lean/Gromov/Lorentz/Pseudo77.lean) | Inversion with signature and the obstruction for $q\le s_n$ |
| [NashSig.lean](lean/Gromov/Lorentz/NashSig.lean) | Nash–Moser iteration with signature |
| [OpennessSig.lean](lean/Gromov/Lorentz/OpennessSig.lean) | Local openness |
| [LiftingSig.lean](lean/Gromov/Lorentz/LiftingSig.lean) | Compact-parameter short lifting |
| [RigiditySig.lean](lean/Gromov/Lorentz/RigiditySig.lean) | Rigidity for $q<s_n$ |
| [Signature.lean](lean/Gromov/Lorentz/Signature.lean) | Uniqueness, invariance and openness of signature |
| [LorentzianLifting.lean](lean/Gromov/Lorentz/LorentzianLifting.lean) | Lifting families with fixed signature |
| [Splitting.lean](lean/Gromov/Lorentz/Splitting.lean) | Splitting into lifts and bendings, integration of velocities |
| [Audit.lean](lean/Gromov/Lorentz/Audit.lean) | Axiom reports |
| [StatementAudit.lean](lean/StatementAudit.lean) | Sanity checks of the definitions |
