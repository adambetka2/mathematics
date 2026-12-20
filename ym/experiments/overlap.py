"""Loop-angle transfer checks with two freely chosen, non-flat boundaries.

Exact character expansion on an isolated loop and pointwise polynomial tests.
This does not simulate the other spatial faces of a four-dimensional vacuum.
"""
import numpy as np
from scipy.special import ive


def check(b, length, n):
    theta = np.pi*np.arange(1, n+1)/(n+1)
    x = np.cos(theta)
    dim = np.arange(1, min(n, 100)+1)
    chars = np.sin(np.outer(theta, dim))/np.sin(theta[:, None])
    w = 2*np.sin(theta)**2/(n+1)
    k = (chars * (ive(dim, b)/ive(1, b))**length) @ chars.T
    assert k.min() > -1e-10
    k = np.maximum(0., k)
    normalized = k/np.sqrt(np.outer(np.diag(k), np.diag(k)))
    delta = (x[:, None]-x[None, :])**2
    tail = ((1+4/b)**length-1-4*length/b)/4
    price = length/b*(1-x*x)+tail+2*length*x*x/b**2
    bound = np.sqrt(price[:, None]/(price[:, None]+delta))
    assert np.max(normalized-bound) < 1e-11
    # Positive measures with different angle supports. A linear test with
    # the first endpoint as its center has bounded Gram on both bins.
    left = w*((theta > .49) & (theta < .61))
    right = w*((theta > 1.24) & (theta < 1.35))
    def ratio(a, c):
        return a@k@c / np.sqrt((a@k@a)*(c@k@c))
    mixed = ratio(left, right)
    center = np.cos(.55)
    width = np.max(np.abs(x[left>0]-center))
    far = np.min(center-x[right>0])
    var = length/b*(1-2*center*x+center**2)+tail+2*length*center**2/b**2
    risk = var[left>0].max()
    # Test 1+t*(center-trace), t chosen to minimize the bound.
    t = (far-width)/(risk-width*(far-width))
    if t <= 0:
        t = 1e6
    cap = np.sqrt((1+t*width)**2+t*t*risk)/(1+t*far)
    assert mixed < cap+1e-10
    # Check the prediction error under a common amplitude even when
    # that amplitude strongly favors a pair of separated intervals.
    worst = 0.
    for a in (w, w*np.exp(6*x), w*np.exp(-30*(x*x-.5)**2), left+right):
        pair = k*np.outer(a,a)
        pair /= pair.sum()
        v = x@pair.sum(1)
        error = (delta*pair).sum()
        cost = length/b*(1-v*v)+tail+2*length*v*v/b**2
        assert error <= cost+1e-10
        worst = max(worst, error/cost)
    return mixed, cap, worst


if __name__ == '__main__':
    print('  b   length    overlap    bound    max loss/price')
    for b in (10, 30, 60):
        for length in (4, 8):
            vals = check(b, length, 240)
            print(f'{b:3d} {length:7d} {vals[0]:11.6f} {vals[1]:9.6f} {vals[2]:12.6f}')
