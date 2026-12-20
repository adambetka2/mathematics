# Using the physical history to set the coefficients on other tori

[Original continuum question](shift-edge.md) · [Reading the published coupling](shift-running.md) · [Fixed step](shift-volume-step.md) · [Pressure](shift-calendar-pressure.md)

The elementary limit $\beta_{N,p}/\log D_N\to\sigma$ leaves an unbounded error in a logarithm of length. Here we use more information. **At a single $(N,p)$** keep the entire list of coefficients, from the bare one through all sufficiently fine stages. Use that very list in the normalized transition probabilities on other periodic tori, without solving for the bare parameter again. The trick is to use the published representation on the original torus only to determine **one scalar** at each step. The vacuum terms on the different tori are compared by a separate local integration. There is no assumption that the auxiliary tori carry a selected history.

This is a paper argument using the interior of the pinned construction. As with the [running estimate](shift-running.md), it is conditional on the stated history data. The source interface `Realizes` alone does not include them.

## 1. Parameters and hypotheses read from the construction

Use the notation of [section 2 of the running estimate](shift-running.md#2-inputs-from-the-constructed-history), including the exact transfers, the pointwise density representation at every level, and the support exponent bound used there. We restate what is needed. Fix $N,p$. Put
$$
     b_i=\beta^{N,p}_i,\quad D_0=1,\quad m_i=D_{i+1}/D_i,\quad
      s_i=J(i+1),\quad n_i=D_N/D_i \qquad(0\le i<N).
$$
Also set $n_N=1$. The physical side at level $i$ is $R_pD_i$ in current links. The histories run from $N$ **down**. Uniformly for $N\ge i$ and all $p$, as $i\to\infty$,
$$
  b_i\sim \widehat\beta_i=\bar b+\sigma\log D_i,\qquad
  b_{i+1}-b_i=\sigma\log m_i+O(s_i^{-2}\log m_i)\quad(i<N).
                                                                    \tag{1}
$$
This is from [`History.Selected`](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/RG/History.lean#L209) and `Calendar.Fits`. In the actual step from $i+1$ to $i$ use the [kernel](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/RG/Block.lean#L48) with coefficient $\kappa b_{i+1}$ in the noise, where $\kappa>0$ is fixed, and [the indicated patch, tag and connector rules](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/RG/Patch.lean#L40).

Two useful numerical properties of this particular schedule are
$$
        s_i\longrightarrow\infty,\qquad s_i^2\log 2\le\log m_i,
                        \qquad m_i\le\log\log\widehat\beta_i.          \tag{2}
$$
The first two use [`Fits.deep` and `Fits.logCost`](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/RG/History.lean#L88), with `Stage.columns_ge`, positivity of the other terms (the path bound is nonnegative by the row budget). Also $s_i\le s_{i+1}\le s_i+1$. The last bound is available for this run, more specifically than the gentle spacing limit in (1). From the [chosen construction's receipts](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/SignedWilsonExpansion/Public/World.lean#L43) use [`PaidP.menu`](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/SignedWilsonExpansion/Warehouse/Election.lean#L48) in [`Liner.gentleLicense`](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/SignedWilsonExpansion/Chron/Binder.lean#L27). The definition of [`GentleS`](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YM/SignedWilsonExpansion/Purchase/Schedule.lean#L20) is exactly the last inequality in (2). In particular $m_i\to\infty$. The two directions of (2) do different work. They allow powers of $e^{C s_i}$ to be absorbed by any positive power of $m_i$, and powers of $m_i$ to be absorbed by any positive power of $\log b_i$.

Finally use two fixed noncommuting Lie elements in the constant-link reading [(1) of the running note](shift-running.md#1-measures-and-readings). For the exact unnormalized pushed density $\rho_i$ on the main torus of volume $v_i=(R_pD_i)^4$, we need
$$
    \frac{[z^4]\big(-\log\rho_i(Q_X(z))\big)}{v_i c_X}
                              = b_i+O_M(b_i^{-M-5})                \tag{3}
$$
for any fixed $M$, uniformly. This follows from [(3) there](shift-running.md#1-measures-and-readings) since $R_pD_i\ge D_i$ and $b_i\asymp\log D_i$. The incoming bare Wilson action has (3) exactly. No bound on a vacuum difference between two published histories is used.

## 2. Simultaneous representation

Start all tori at the **same** $b_N$. For a terminal index $i$ sufficiently large, take periods divisible by $n_i$ and require a shortest period after that division of at least $(\log b_i)^4$. Use the actual kernels through $N-i$ steps, without any change of the parameters in them. This is possible on these tori. The local patches read ordinary finite boxes. The probability identities on the cover hold by `Calendar.BlockControl.branches`, and all Haar densities on the new quotient are defined by the same formulas. A signed-axis image carries the corresponding labels and changes of frame. We include the main torus throughout. The size condition holds there by (1). Earlier minimum sizes hold on every torus since $m_i\to\infty$, $b_{i+1}/b_i\to1$ and the earlier lengths increase by those block factors.

Here is the simultaneous assertion on those tori. There is a representation [(1) of the fixed-step proof](shift-volume-step.md#3-representation-of-the-exact-density) at each such step, with the following changes.

1. Use $b=b_i$, $t=b^{-1/2+1/100}$, support radius $\mathcal L_b=\lceil(\log b)^2\rceil$ and the summability bound (2) there with the same $M=10^4$. Keep $q=8$. In contrast to the fixed step we allow **fixed powers** of $1+\log b$ in the derivative and local coefficient bounds specified below. All vacuum densities, reference forms, short terms and local prescriptions for the small activities are common for the same $N,p,i$. They can depend on all three.
2. The reference forms of kinetic coefficient one use the actual linear predictions and the fixed noise penalty $\kappa$ at each step. Use the exponential bounds of [the varying linear estimate](shift-calendar-linear.md), and range $\lceil(\log b)^{3/2}\rceil$ for truncations, up to fixed multipliers. Use the two-row cost, caps and discounts specified in [the field calculation](shift-calendar-choices.md). They may depend on the stage. They can be used without knowing any output of the integral.
3. For the actual short tensors require
$$
  \|K-K^0\|_{p_2}\le b^{-2/3},\qquad
  |\eta-1|\le C b^{-M},                                             \tag{4}
$$
where $K$ has transverse kinetic coefficient $\eta$, in units of $b$. The exponents $p_i$ in the stability proof of the fixed step apply here too, taken sufficiently large. The quadratic-in-curvature representative can cost $(1+\log b)^C b^{-2/3}$ in the finitely many lower weights. For orders $3,\ldots,q-1$ allow bounds $(1+\log b)^{C_i}$ on the high moments of the tensors and a fixed power of $1+\log b$ on the low moments of the higher-degree representatives. The order-$q$ short remainder bound on the tube can be $(1+\log b)^{C_E}$. Use the same polynomial logarithmic allowances for the extensions and lower derivatives times $t^{q-i}$ as in the fixed step.
4. These claims concern the integrated **unnormalized** density. After $N-i$ steps one removes the factor $\exp(v d_{\rm vac})$ of (1) there with $v$ the **current** number of sites. On the main torus this is the same integral as in the selected history by the pointwise starting identity and exact transfer. On all other tori the integral equals the original partition by normalization.

The [varying linear estimate](shift-calendar-linear.md), [choice and large-field estimates](shift-calendar-choices.md) and [integration proof](shift-calendar-push.md) establish the induction. In particular (3) verifies the second assertion of (4) at the **new** stage, after the new short terms have been computed. This removes any need to sum small errors in a perturbative formula for $\beta^{N,p}_N$ or for the change in $\eta$. Neither historical path independence in the period index nor almost-everywhere coincidence of two independently chosen RG schemes would by itself justify this use of (3).

