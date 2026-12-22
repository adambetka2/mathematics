import pathlib
import sys
import time
import unittest

import numpy as np

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[1] / "python"))
import ymcore
from ymcore.loop_langevin import LoopLangevin, expo, mul, solve


class LoopTest(unittest.TestCase):
    def test_force_matches_processor(self):
        lat = ymcore.Lattice4D(4)
        for smears, alpha in ((0, 0.0), (1, 0.45), (2, 0.30)):
            eng = LoopLangevin(4)
            rng = np.random.default_rng(1)
            U, V = eng.random(rng, (1, 1, 256, 4)), eng.random(rng, (1, 1, 16, 4))
            eng.links[:], eng.blocks[:] = U, V
            _, g = lat.su2_soft_pin_grad(U.reshape(-1, 4).astype(float), 2.3, V.reshape(-1, 4).astype(float), 27.6, smears, alpha)
            mine = eng.force([2.3], 27.6, smears, alpha).reshape(-1, 3)
            self.assertLess(np.abs(mine - g).max(), 2e-3)

    def test_abelian_force_matches_processor(self):
        lat = ymcore.Lattice4D(4)
        eng = LoopLangevin(4, abelian=True)
        rng = np.random.default_rng(2)
        eng.links[:], eng.blocks[:] = eng.random(rng, (1, 1, 256, 4)), eng.random(rng, (1, 1, 16, 4))
        angle = lambda x: np.arctan2(x[..., 3], x[..., 0]).astype(float).ravel()
        _, g = lat.u1_soft_pin_grad(angle(eng.links), 1.7, angle(eng.blocks), 20.0, 2, 0.30)
        mine = eng.force([1.7], 20.0, 2, 0.30).reshape(-1, 3)
        self.assertLess(np.abs(mine[:, 2] - g).max(), 2e-3)
        self.assertLess(np.abs(mine[:, :2]).max(), 1e-4)

    def test_every_term_against_differences(self):
        rng = np.random.default_rng(3)
        eng = LoopLangevin(4, groups=2)
        base = eng.random(rng, (256, 4)).astype(float)
        x = rng.normal(size=(256, 4, 3))
        h = 2e-3
        eng.links[0, 0], eng.links[1, 0] = mul(base, expo(h * x)), mul(base, expo(-h * x))
        value = eng.loops()[..., 3].astype(float).sum((-1, -2))[:, :, 0]
        slope = (value[:, 0] - value[:, 1]) / (2 * h)
        eng.links[:] = base
        for a in range(6):
            unit_coef = np.zeros(6)
            unit_coef[a] = 1
            exact = -np.sum(eng.force(unit_coef)[0, 0] * x)
            self.assertLess(abs(slope[a] - exact), 2e-3 * max(1, np.linalg.norm(eng.force(unit_coef)[0, 0])), msg=str(a))
            self.assertLess(np.abs(eng.loops()[a, 0, 0, ..., :3] + eng.force(unit_coef)[0, 0]).max(), 2e-3)

    def test_blocks_match_processor(self):
        lat = ymcore.Lattice4D(8)
        U = lat.su2_hot(5)
        lat.su2_heatbath(U, 2.3, n_hb=20, seed=6)
        eng = LoopLangevin(8)
        eng.links[:] = U.reshape(1, 1, -1, 4, 4)
        V = lat.su2_block_2x(U, 2, 0.30)
        self.assertLess(np.abs(eng.blocked(2, 0.30).reshape(-1, 4) - V).max(), 2e-5)

    def test_langevin_keeps_the_right_plaquette(self):
        lat = ymcore.Lattice4D(4)
        U = lat.su2_hot(7)
        lat.su2_heatbath(U, 2.0, n_hb=200, seed=8)
        target = np.mean([lat.su2_heatbath(U, 2.0, n_hb=5, seed=100 + i) for i in range(400)])
        eng = LoopLangevin(4, groups=48)
        eng.links[:] = U.reshape(1, 1, -1, 4, 4)
        got = []
        for i in range(60):
            eng.run(50, [2.0], 0.005, 9 + i)
            if i >= 20:
                got.append(eng.loops()[0, ..., 3].sum((-1, -2)).mean() / (6 * 256))
        self.assertLess(abs(np.mean(got) - target), 0.0015)

    def test_couplings_are_recovered(self):
        lat = ymcore.Lattice4D(8)
        for abelian, beta in ((False, 1.5), (True, 1.5)):
            eng = LoopLangevin(8, groups=24, abelian=abelian)
            x = lat.u1_cold() if abelian else lat.su2_hot(3)
            for i in range(24):
                if abelian:
                    lat.u1_metropolis(x, beta, n_sweeps=400 if i == 0 else 60, seed=5 + i)
                    zero = np.zeros_like(x)
                    links = np.stack([np.cos(x), zero, zero, np.sin(x)], -1)
                else:
                    lat.su2_heatbath(x, beta, n_hb=200 if i == 0 else 30, seed=5 + i, use_metal=True)
                    links = x
                eng.links[i, 0] = links.reshape(-1, 4, 4)
            gram, right, _ = eng.couplings()
            c, err = solve(gram[:, 0], right[:, 0])
            off = np.abs(c - np.array([beta, 0, 0, 0, 0, 0]))
            self.assertTrue(np.all(off < np.maximum(0.03, 4 * err)), msg=str((abelian, c, err)))
            self.assertLess(err.max(), 0.1)

    def test_held_links_do_not_move(self):
        eng = LoopLangevin(4, groups=2, copies=2)
        rng = np.random.default_rng(4)
        eng.links[:] = eng.random(rng, eng.links.shape[:-1])
        before = eng.links.copy()
        eng.speed[::2] = 0
        eng.run(20, [1.5], 0.01, 1)
        self.assertEqual(np.abs(eng.links[:, :, ::2] - before[:, :, ::2]).max(), 0)
        self.assertGreater(np.abs(eng.links[:, :, 1::2] - before[:, :, 1::2]).min(axis=-1).max(), 1e-3)


if __name__ == "__main__":
    for side, groups, copies, terms in ((8, 4, 2, 1), (8, 4, 2, 6), (12, 4, 2, 1)):
        eng = LoopLangevin(side, groups, copies)
        rng = np.random.default_rng(0)
        eng.links[:] = eng.random(rng, eng.links.shape[:-1])
        eng.blocks[:] = eng.random(rng, eng.blocks.shape[:-1])
        for pin in (0.0, 27.6):
            t = time.time()
            eng.run(64, [1.0, -0.05, 0.01, 0.03, -0.02, 0.01][:terms], 0.003, 1, pin, 2, 0.30)
            print(f"side {side}, {groups * copies} lattices, {terms} terms, pinned {pin > 0}: {(time.time() - t) / 64 * 1000:.1f} ms per step")
    unittest.main(verbosity=2)
