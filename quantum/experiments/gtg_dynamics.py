"""Finite stationary walks. Construct odd probes from two endpoints only."""
import numpy as np


def q8():
    # Order 1,i,j,k,-1,-i,-j,-k. Right multiplication by i and j.
    i = np.eye(8)[[1, 4, 7, 2, 5, 0, 3, 6]]
    j = np.eye(8)[[2, 3, 4, 5, 6, 7, 0, 1]]
    assert not np.array_equal(i @ j, j @ i)
    assert np.array_equal(i @ i, j @ j)
    return np.eye(8)/2 + (i+i.T+j+j.T)/8


def cycle(n):
    step = np.roll(np.eye(n), 1, axis=1)
    return np.eye(n)/2 + (step+step.T)/4


def certificate(probes, J):
    # Rows are coefficients in the orthonormal basis of odd edge words.
    gram = probes @ probes.T
    budget = np.max(np.abs(gram).sum(axis=1))
    sources = probes @ J
    return 2 * sources.T @ sources / budget


def dyadic(J):
    """Project normalized interval words off their parents at each resolution."""
    m = len(J)
    assert m & (m-1) == 0
    levels = []
    details = []
    for k in range(m.bit_length()):
        width = m >> k
        level = np.repeat(np.eye(1 << k), width, axis=1) / np.sqrt(width)
        parent = levels[-1] if levels else np.empty((0, m))
        details.append(level - (level @ parent.T) @ parent)
        levels.append(level)
    raw, clean = np.vstack(levels), np.vstack(details)
    np.testing.assert_allclose(clean.T @ clean, np.eye(m), atol=1e-13)
    np.testing.assert_allclose(certificate(clean, J), 2*J.T @ J, atol=1e-13)
    def budget(w):
        return np.max(np.abs(w @ w.T).sum(axis=1))
    return len(levels), budget(raw), budget(clean)


def check(label, T):
    n = len(T)
    np.testing.assert_allclose(T, T.T)
    np.testing.assert_allclose(T.sum(axis=1), 1)
    vals, vecs = np.linalg.eigh(T)
    assert vals[0] > -1e-12 and vals[-2] < 1
    P = T @ T
    a, b = np.where(np.triu(P, 1) > 0)
    # w_ab = +/- sqrt(n/(2 P_ab)) on the two orientations, zero elsewhere.
    # Conditional mean given the first endpoint, in normalized coordinates.
    J = np.sqrt(P[a,b,None]/2) * (np.eye(n)[a]-np.eye(n)[b])
    words = np.eye(len(a))
    full = certificate(words, J)
    np.testing.assert_allclose(full, np.eye(n)-P, atol=1e-13)
    duplicate = certificate(np.vstack([words, words]), J)
    np.testing.assert_allclose(duplicate, full, atol=1e-13)
    slow = vecs[:, -2]
    rate = slow @ full @ slow
    np.testing.assert_allclose(rate, 1-vals[-2]**2, atol=1e-13)
    # Even one lost direction can destroy the certificate on a slow mode.
    v = J @ slow
    missing = certificate(words - np.outer(v,v)/(v@v), J)
    assert abs(slow @ missing @ slow) < 1e-12
    assert np.trace(missing) > 0
    print(f"{label:10s} {n:4d} {len(a):5d} {rate:12.8f} "
          f"{slow @ duplicate @ slow:12.8f} {abs(slow @ missing @ slow):12.8f}")
    return rate, (dyadic(J) if label == "cycle" else None)


if __name__ == "__main__":
    print("walk       size edges    full loss    duplicate      missing")
    check("Q8", q8())
    losses = [check("cycle", cycle(n)) for n in (8, 16, 32, 64, 128)]
    rates = [x for x, _ in losses]
    assert all(x > y for x, y in zip(rates, rates[1:]))
    print("\nlevels   raw budget   detail budget")
    for _, (levels, raw, detail) in losses:
        print(f"{levels:6d} {raw:12.6f} {detail:15.6f}")
