import argparse

import numpy as np
from scipy.optimize import minimize
from scipy.sparse.linalg import LinearOperator, eigsh


def mul(p, q):
    a, b = p[..., :1], p[..., 1:]
    c, d = q[..., :1], q[..., 1:]
    return np.concatenate([a * c - np.sum(b * d, -1, keepdims=True), a * d + c * b + np.cross(b, d)], -1)


def inv(p):
    return p * np.array([1.0, -1.0, -1.0, -1.0])


def expo(v):
    r = np.sqrt(np.sum(v * v, -1, keepdims=True))
    return np.concatenate([np.cos(r), np.sinc(r / np.pi) * v], -1)


class Block:
    def __init__(self, side, lam, frustrated, abelian):
        self.n, self.lam, self.abelian = side, lam, abelian
        self.shape = (side,) * 4
        grid = np.indices(self.shape)
        self.corner = np.all(grid % 2 == 0, axis=0)
        coarse = np.indices((side // 2,) * 4)
        self.sign = np.ones((4,) + (side // 2,) * 4)
        if frustrated:
            for m in range(1, 4):
                self.sign[m] = (-1.0) ** np.sum(coarse[:m], axis=0)

    def step(self, f, m, k=1):
        return np.roll(f, -k, axis=m)

    def value_grad(self, u):
        grad = np.zeros(u.shape[:-1] + (3,))
        val = 0.0
        for m in range(4):
            for v in range(m + 1, 4):
                a, b = u[m], self.step(u[v], m)
                c, d = self.step(u[m], v), u[v]
                p = mul(mul(a, b), mul(inv(c), inv(d)))
                val += np.sum(1.0 - p[..., 0])
                at_b = mul(mul(b, mul(inv(c), inv(d))), a)
                grad[m] += at_b[..., 1:]
                after_b = mul(mul(inv(c), inv(d)), mul(a, b))
                grad[v] += np.roll(after_b[..., 1:], 1, axis=m)
                q = mul(mul(inv(d), mul(a, b)), inv(c))
                after_c = mul(mul(inv(c), q), c)
                grad[m] -= np.roll(after_c[..., 1:], 1, axis=v)
                r = mul(mul(inv(d), p), d)
                grad[v] -= r[..., 1:]
        s = (slice(None, None, 2),) * 4
        for m in range(4):
            a, b = u[m][s], self.step(u[m], m)[s]
            w = mul(a, b) * self.sign[m][..., None]
            val += self.lam * np.sum(1.0 - w[..., 0])
            first = mul(mul(b, w), inv(b))
            grad[m][s] += self.lam * first[..., 1:]
            t = list(s)
            t[m] = slice(1, None, 2)
            grad[m][tuple(t)] += self.lam * w[..., 1:]
        if self.abelian:
            grad[..., 1:] = 0.0
        return val, grad

    def descend(self, u, rounds):
        for _ in range(rounds):
            def fun(x):
                v = x.reshape(u.shape[:-1] + (3,))
                w = mul(u, expo(v))
                val, g = self.value_grad(w)
                r = np.sqrt(np.sum(v * v, -1, keepdims=True)) + 1e-30
                n = v / r
                along = np.sum(n * g, -1, keepdims=True) * n
                f = np.sinc(r / np.pi)
                h = np.sin(r) ** 2 / r
                return val, (along + f * np.cos(r) * (g - along) + h * np.cross(n, g)).ravel()
            res = minimize(fun, np.zeros(u[..., 0].size * 3), jac=True, method="L-BFGS-B",
                           options={"maxiter": 3000, "maxfun": 4000, "ftol": 1e-16, "gtol": 1e-11, "maxcor": 30})
            u = mul(u, expo(res.x.reshape(u.shape[:-1] + (3,))))
            u /= np.sqrt(np.sum(u * u, -1, keepdims=True))
        val, g = self.value_grad(u)
        return u, val, np.max(np.abs(g))

    def gauge(self, u, phi):
        out = np.zeros(u.shape[:-1] + (3,))
        for m in range(4):
            q = np.concatenate([np.zeros(phi.shape[:-1] + (1,)), phi], -1)
            out[m] = mul(mul(inv(u[m]), q), u[m])[..., 1:] - self.step(phi, m)
        return out

    def gauge_adjoint(self, u, xi):
        out = np.zeros(u.shape[1:-1] + (3,))
        for m in range(4):
            q = np.concatenate([np.zeros(xi[m].shape[:-1] + (1,)), xi[m]], -1)
            out += mul(mul(u[m], q), inv(u[m]))[..., 1:] - np.roll(xi[m], 1, axis=m)
        out[self.corner] = 0.0
        return out

    def spectrum(self, u, count, eps=1e-5, weight=2.0):
        size = u[..., 0].size * 3
        shape = u.shape[:-1] + (3,)

        def apply(x):
            v = x.reshape(shape)
            if self.abelian:
                v = v * np.array([1.0, 0.0, 0.0])
            r = np.linalg.norm(v) + 1e-30
            d = v / r
            _, gp = self.value_grad(mul(u, expo(eps * d)))
            _, gm = self.value_grad(mul(u, expo(-eps * d)))
            h = r * (gp - gm) / (2 * eps) + weight * self.gauge(u, self.gauge_adjoint(u, v))
            if self.abelian:
                h = h * np.array([1.0, 0.0, 0.0]) + 100.0 * (x.reshape(shape) * np.array([0.0, 1.0, 1.0]))
            return h.ravel()

        op = LinearOperator((size, size), matvec=lambda x: apply(np.asarray(x).ravel()), dtype=float)
        return np.sort(eigsh(op, k=count, which="SA", tol=1e-5, ncv=max(3 * count, 60),
                             return_eigenvectors=False))


def check_gradient(block, rng):
    u = expo(rng.normal(size=(4,) + block.shape + (3,)))
    if block.abelian:
        return
    d = rng.normal(size=(4,) + block.shape + (3,))
    h = 1e-5
    num = (block.value_grad(mul(u, expo(h * d)))[0] - block.value_grad(mul(u, expo(-h * d)))[0]) / (2 * h)
    assert abs(num - np.sum(block.value_grad(u)[1] * d)) < 1e-4 * abs(num) + 1e-4


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--sides", type=int, nargs="+", default=[4, 8])
    ap.add_argument("--lam", type=float, default=12.0)
    ap.add_argument("--starts", type=int, default=6)
    ap.add_argument("--count", type=int, default=12)
    a = ap.parse_args()
    for abelian in (False, True):
        for frustrated in (False, True):
            for side in a.sides:
                rng = np.random.default_rng(7)
                block = Block(side, a.lam, frustrated, abelian)
                check_gradient(block, rng)
                best = None
                for _ in range(a.starts):
                    v = rng.normal(size=(4,) + block.shape + (3,)) * 0.8
                    if abelian:
                        v = v * np.array([1.0, 0.0, 0.0])
                    u, val, g = block.descend(expo(v), 3)
                    if best is None or val < best[1] - 1e-9:
                        best = (u, val, g)
                eig = block.spectrum(best[0], a.count)
                name = ("U1 " if abelian else "SU2") + (" frustrated" if frustrated else " flat      ")
                print(f"{name} side {side} energy/plaquette {best[1] / (6 * side ** 4):.6f} "
                      f"force {best[2]:.1e} lowest", np.array2string(eig, precision=4, suppress_small=True,
                                                                     max_line_width=200), flush=True)


if __name__ == "__main__":
    main()
