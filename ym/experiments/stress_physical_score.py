"""Finite-dimensional checks for stress-physical-score.md."""
import numpy as np
from scipy.special import ive, roots_chebyu


def hat(v):
    x, y, z = v
    return 2*np.array([[0., -z, y], [z, 0., -x], [-y, x, 0.]])


def skew(A):
    return (A-A.T)/2


def check_frames(rng):
    # Independent matrices test the product rule even when the path frames
    # depend on both endpoints and the intervening edge.
    worst = 0.
    for _ in range(500):
        A, B, dA, dB = rng.normal(size=(4, 3, 11))
        R, _ = np.linalg.qr(rng.normal(size=(3, 3)))
        b = rng.normal(size=3)
        dC = dA.T@R@B + A.T@hat(b)@R@B + A.T@R@dB
        p, q = np.linalg.pinv(A), np.linalg.pinv(B)
        actual = skew(p.T@dC@q@R.T)
        expected = hat(b)-skew(dA@p)+R@skew(dB@q)@R.T
        err = np.linalg.norm(actual-expected)
        worst = max(worst, err)
        assert err < 1e-11
        s = np.linalg.svd(A, compute_uv=False)[-1]
        t = np.linalg.svd(B, compute_uv=False)[-1]
        assert s*t*np.linalg.norm(actual) <= np.linalg.norm(dC)+1e-11
    return worst


def check_loop(beta, phi, nodes=192):
    # Exact model on a cycle of four links, modulo both endpoint gauge groups.
    # x=cos(phi), y is the real part of the future plaquette. The pushforward
    # kernel has degree-n coefficient (I_{n+1}/I_1)^4 in SU(2) characters.
    y, weights = roots_chebyu(nodes)
    weights *= 2/np.pi
    theta = np.arccos(y)
    j = np.arange(1, nodes//2)
    k = (ive(j, beta)/ive(1, beta))**4
    chi = np.sin(j*phi)/np.sin(phi)
    dchi = (j*np.cos(j*phi)-chi*np.cos(phi))/np.sin(phi)
    polys = np.sin(np.outer(theta, j))/np.sin(theta)[:, None]
    kernel = polys@(k*chi)
    dkernel = polys@(k*dchi)
    assert np.min(kernel) > 0
    # One spatial plaquette and one outgoing physical layer to a fixed z.
    z_angle = 1.6
    next_kernel = polys@(k*np.sin(j*z_angle)/np.sin(z_angle))
    assert np.min(next_kernel) > 0
    R = np.exp(beta*(y-1))*next_kernel
    p = weights*kernel*R
    p /= sum(p)
    S = dkernel/kernel
    S -= p@S
    H = (y/k[1]-np.cos(phi))/R
    err = max(abs(p@H), abs((p*H)@S+np.sin(phi)*(p@(1/R))))/(p@(1/R))
    assert err < 1e-10
    exact = p@S**2
    trial = ((p*H)@S)**2/(p@H**2)
    bound = np.sin(phi)**2/(1+1/k[1])**2 * (p@(1/R))**2/(p@(1/R**2))
    assert 0 < bound <= trial*(1+1e-10) <= exact*(1+1e-9)
    # The span of unnormalized character innovations through degree d.
    # QR avoids inverting a (possibly very poorly conditioned) Gram matrix.
    tests = (polys[:, 1:33]-k[1:33]*chi[1:33])/R[:, None]
    root = np.sqrt(p)
    V = tests*root[:, None]
    Q, _ = np.linalg.qr(V-np.outer(root, root@V))
    fractions = np.cumsum((Q.T@(root*S))**2)/exact
    assert abs(fractions[0]-trial/exact) < 1e-10
    assert fractions[-1] <= 1+1e-10 and fractions[-1] > .99
    return err, exact, trial, bound, fractions


if __name__ == '__main__':
    print("Max frame identity error", check_frames(np.random.default_rng(42)))
    print("beta angle scaled_error Fisher trial lower fraction1 fraction16 first99")
    for coupling in (.5, 1., 2., 4., 8., 12.):
        for angle in (.4, 1., 2.):
            *info, frac = check_loop(coupling, angle)
            *_, finer = check_loop(coupling, angle, 384)
            assert np.max(abs(frac-finer)) < 1e-7
            print(coupling, angle, *('%.6g' % a for a in (*info, frac[0], frac[15])),
                  1+np.argmax(frac >= .99))
