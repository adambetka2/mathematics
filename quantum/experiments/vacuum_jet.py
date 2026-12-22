from argparse import ArgumentParser
from pathlib import Path

from mpmath import mp
import sympy as sp


def exact_checks():
    def defect(D, V):
        m, n = V.shape
        rows = []
        for i in range(m):
            for j in range(n):
                W = sp.zeros(m, n)
                W[i, j] = 1
                A = W.T * V + V.T * W
                B = W.T * D * V + V.T * D * W
                rows.append([M[k, l] for M in (A, B)
                             for k in range(n) for l in range(k, n)])
        return n * (n + 1) - sp.Matrix(rows).rank()

    D = sp.diag(1, 2, 4) / 5
    e1, e2, e3 = [sp.eye(3)[:, i] for i in range(3)]
    frames = [(e1 + e3).row_join(e2 + e3), e1.row_join(e2 + e3), e1.row_join(e2)]
    assert [defect(D, V) for V in frames] == [0, 1, 2]
    assert defect(sp.diag(1, 1, 4) / 5, frames[0]) == 1
    assert defect(sp.eye(3) / 2, frames[0]) == 3

    x = sp.Matrix([1, 2, 2]) / 3
    mu = x.dot(D * x)
    r = D * x - mu * x
    J = 2 * x.T.col_join((D * x).T)
    R = ((x - mu * r / r.dot(r)) / 2).row_join(r / (2 * r.dot(r)))
    assert J * R == sp.eye(2)
    assert (mu * R[:, 1]).dot(mu * R[:, 1]) == mu**2 / (4 * r.dot(r))
    assert J * (sp.eye(3) - R * J) == sp.zeros(2, 3)

    a, b, t = sp.symbols("a b t", positive=True)
    assert sp.expand((a * (1-t) + b*t)**2 - 4*a*b*t*(1-t)
                     - (a*(1-t) - b*t)**2) == 0
    sin = 2*t/(1+t**2)
    cos = (1-t**2)/(1+t**2)
    U = sp.Matrix([[cos, -sin], [sin, cos]])
    F = sp.diag(a, b)
    Q = F.inv() * U.T * F * U
    assert sp.factor(Q.det() - 1) == 0
    assert sp.factor(sp.trace(Q) - 2 - (b-a)**2*sin**2/(a*b)) == 0
    F = sp.diag(1, 4)/5
    U = sp.Matrix([[sp.sqrt(7), -sp.sqrt(2)], [sp.sqrt(2), sp.sqrt(7)]])/3
    x, = (U.T * F * U - 2*F).nullspace()
    assert sp.simplify((U*x).dot(F*U*x) - 2*x.dot(F*x)) == 0

    n = sp.Symbol("n", positive=True)
    G = sp.Matrix([[1, 1/(n+1)], [1/(n+1), 1/(2*n+1)]])
    K = G - sp.Matrix([[sp.Rational(1, 2), 1/(n+2)], [1/(n+2), 1/(2*n+2)]])
    A = G.inv() * K
    price_sq = sp.factor(A.det() / (sp.trace(A)**2 - 4*A.det()))
    assert price_sq == 1/(n+1)
    print("Exact Jacobian, inverse, angular extremum, finite turn and uniform law passed.")


def moments(r, p=8, leak=0):
    r, leak = mp.mpf(r), mp.mpf(leak)
    assert 0 < r <= 1 and p > 0 and leak >= 0
    return lambda k: (r**k + leak) / ((1 + leak) * (1+k)**p)


def two_times(C, n):
    if n < 1:
        raise ValueError("the times must be distinct")
    c0, c1, cn, cn1, c2n, c2n1 = [C(k) for k in (0, 1, n, n+1, 2*n, 2*n+1)]
    scale = mp.sqrt(c0 * c2n)
    g = cn / scale
    u, w, v = 1-c1/c0, (cn-cn1)/scale, 1-c2n1/c2n
    det_g = 1 - g*g
    det_k = u*v - w*w
    if det_g <= 0 or det_k <= 0:
        raise ValueError("singular plane or loss form")
    trace = u + v - 2*g*w
    disc = trace**2 - 4*det_k*det_g
    assert disc > 0
    low = 2*det_k / (trace + mp.sqrt(disc))
    high = (trace + mp.sqrt(disc)) / (2*det_g)
    assert 0 < low < high <= 1
    return mp.sqrt(det_k * det_g / disc)


def late_only(C, n):
    t1 = C(2*n+1)/C(2*n)
    t2 = C(2*n+2)/C(2*n)
    return (1-t1) / (2*mp.sqrt(t2 - t1**2))


def limit(r, p=8):
    a, b = 1-r, 1-r/(2**p)
    return mp.sqrt(a*b)/(b-a)


def checks():
    exact_checks()
    r = mp.mpf("0.76")
    soft = moments(1)
    hard = moments(r)
    hidden = moments(r, leak="1e-30")
    uniform = moments(1, 1)
    print("n        massless   shifted    tiny tail  massless at late vector only")
    for n in (1, 4, 16, 64, 100, 128, 256, 1024, 16384):
        assert mp.almosteq(two_times(uniform, n)**2, 1/mp.mpf(n+1),
                           rel_eps=mp.mpf("1e-55"))
        vals = [two_times(C, n) for C in (soft, hard, hidden)] + [late_only(soft, n)]
        print(f"{n:<7d}" + "".join(f"{float(v):11.6f}" for v in vals))
    n = 10**8
    assert abs(two_times(hard, n) - limit(r)) < mp.mpf("1e-6")
    assert abs(late_only(soft, n) - mp.sqrt(8)/2) < mp.mpf("1e-6")
    assert abs(mp.sqrt(n) * two_times(soft, n) - mp.sqrt(4/(1-mp.mpf(2)**-8))) < 1e-6
    assert two_times(hidden, n) < mp.mpf("0.001")
    print("Shifted limit", mp.nstr(limit(r), 12))
    return soft, hard, hidden


def plot(models):
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt
    from matplotlib.ticker import FixedLocator, FuncFormatter

    ns = sorted(set([round(10**(i/80)) for i in range(339)] + list(range(92, 161))))
    with plt.rc_context({"font.family": "DejaVu Sans", "axes.spines.top": False,
                         "axes.spines.right": False, "text.color": "#172f49",
                         "axes.edgecolor": "#90a3b2", "xtick.color": "#3e5669",
                         "ytick.color": "#3e5669", "axes.labelcolor": "#253f59"}):
        fig, ax = plt.subplots(figsize=(9.3, 5.2))
        fig.subplots_adjust(left=.1, right=.965, top=.775, bottom=.16)
        fig.text(.028, .921, "A tiny component can erase the apparent gap",
                 fontsize=17, weight="bold")
        fig.text(.029, .855, "Three model spectra. A lower cost means a smaller rotation can produce the same fractional change.",
                 fontsize=11)
        labels = ["Gapless", "Shifted by 0.2744", "Shifted + gapless tail of weight 10⁻³⁰"]
        colors = ["#226b8e", "#d47722", "#7d3e93"]
        for i, C in enumerate(models):
            ax.plot(ns, [float(two_times(C, n)) for n in ns], label=labels[i],
                    lw=(2.7, 3.2, 2.3)[i], color=colors[i], ls=("--" if i == 2 else "-"))
        ax.set(xscale="log", yscale="log", xlim=(1, 16384), ylim=(.011, 26))
        ax.yaxis.set_major_locator(FixedLocator([.02, .1, 1, 10]))
        ax.xaxis.set_major_locator(FixedLocator([1, 4, 16, 64, 256, 1024, 4096, 16384]))
        normal = FuncFormatter(lambda v, _: f"{v:g}")
        ax.xaxis.set_major_formatter(normal)
        ax.yaxis.set_major_formatter(normal)
        ax.grid(which="major", color="#e2e8ee", linewidth=.8)
        ax.minorticks_off()
        ax.set_axisbelow(True)
        ax.set_xlabel("Separation n in Euclidean time steps", labelpad=8)
        ax.set_ylabel("Minimum angular cost (radians)", labelpad=8)
        ax.legend(loc="upper right", frameon=True, facecolor="white", framealpha=1, edgecolor="none", fontsize=10)
        ax.annotate("The gapped cost stays near 0.646", xy=(1750, .646), xytext=(92, 1.65),
                    arrowprops=dict(arrowstyle="->", color="#865017"),
                    fontsize=9.5, color="#865017")
        fig.savefig(Path(__file__).resolve().parents[1] / "notes/fig/vacuum-jet.png", dpi=160)
        plt.close(fig)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--plot", action="store_true", help="save vacuum_jet.png")
    mp.dps = 80
    args = parser.parse_args()
    models = checks()
    if args.plot:
        plot(models)
