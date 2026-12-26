from fractions import Fraction
from math import gcd
from pathlib import Path
import argparse

import numpy as np


WEIGHTS = [(1, 0), (1, 1), (1, 2), (1, 2), (5, 9), (2, 3), (4, 5),
           (1, 1), (5, 4), (3, 2), (2, 1), (5, 2), (3, 1), (4, 1)]
BOUND = 98
RATIOS = np.array(sorted(((p, q) for q in range(10) for p in range(1, 151)
                          if gcd(p, q) == 1), key=lambda pq: Fraction(pq[1], pq[0])))
SIZE = np.arange(1, BOUND + 1)[:, None]
DEGREE = np.tile(np.arange(15), 2)
FAN = np.r_[np.zeros(15, dtype=int), 2 * (np.arange(15) // 2)]
REST = SIZE - 1 - DEGREE


def advance(old, new, lower):
    a, b = old
    c, e = new
    charge = 3 * c * DEGREE + e * FAN
    debit = 3 * a * ((SIZE - 2 * DEGREE) * DEGREE + FAN) + b * FAN * (SIZE + 3 - 3 * DEGREE)
    slope = 6 * lower[REST.clip(0)] - debit

    def minimum(indices):
        p, q = RATIOS[indices].T
        values = charge * p[:, None] + slope * q[:, None]
        values[REST < 0] = 1 << 50
        return values

    left = np.zeros(BOUND, dtype=int)
    right = np.full(BOUND, len(RATIOS) - 1)
    for _ in range(len(RATIOS).bit_length()):
        mid = (left + right) // 2
        active = minimum(mid).argmin(axis=1)
        rising = slope[np.arange(BOUND), active] > 0
        left = np.where(rising, mid + 1, left)
        right = np.where(rising, right, mid)

    def cost(indices):
        num = SIZE[:, 0] * minimum(indices).min(axis=1)
        return -((-num) // (6 * RATIOS[indices, 0]))

    hi = left.clip(1, len(RATIOS) - 1)
    lo = hi - 1
    u, v = cost(lo), cost(hi)
    lower = np.maximum(u, v).clip(0, BOUND**2)
    pairs = RATIOS[np.where(u >= v, lo, hi)]
    return np.vstack(([0, 1, 0], np.column_stack((lower, pairs))))


def render():
    text = ['module', '', 'public import Conway99.DeletionWeights', '',
            '@[expose] public section', 'set_option autoImplicit false',
            'set_option maxHeartbeats 8000000', 'set_option maxRecDepth 10000', '',
            'namespace Conway99.Independent.Table', '',
            'variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]', '']
    lower = np.full(BOUND + 1, BOUND**2)
    lower[0] = 0
    text.extend(['private def row0 : Table :=',
                 f'  ⟨0, 0, (0, 1, 0) :: List.replicate {BOUND} ({BOUND**2}, 1, 0)⟩', '',
                 'omit [DecidableEq V] in',
                 f'private lemma bound0 : row0.Valid 0 {BOUND} G := initial (by decide +kernel)', ''])
    old = (0, 0)
    for i, current in enumerate(WEIGHTS, 1):
        table = advance(old, current, lower)
        lower = table[:, 0]
        old = current
        private = '' if i in (11, 14) else 'private '
        rows = [f'({v},{p},{q})' for v, p, q in table]
        lines = [','.join(rows[j:j + 7]) for j in range(0, len(rows), 7)]
        text.extend([f'{private}def row{i} : Table :=', f'  ⟨{current[0]}, {current[1]},',
                     '    [' + ',\n     '.join(lines) + ']⟩', '',
                     f'{private}lemma bound{i} : row{i}.Valid {i} {BOUND} G :=',
                     f'  step bound{i-1} (by decide +kernel)', ''])
        if i == 11:
            assert lower[59] > 577 and lower[60] > 600
    assert lower[BOUND] * 6 > BOUND * (3 * old[0] + old[1]) * 14
    return '\n'.join(text + ['end Conway99.Independent.Table', ''])


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--write', action='store_true')
    output = Path(__file__).resolve().parents[1] / 'lean' / 'Conway99' / 'DeletionBounds.lean'
    source = render()
    if parser.parse_args().write:
        output.write_text(source)
    elif output.read_text() != source:
        raise SystemExit('DeletionBounds.lean differs from regenerated table')
