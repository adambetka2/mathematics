"""SU(2) column integral by disk quadrature and transverse Fourier modes.

The projected staple fields can turn arbitrarily inside a fixed plane.
The temporal seam rotates that plane and its orthogonal complement separately.
"""
import numpy as np
from scipy.special import iv


def process(b, size, radial, angular, modes):
    z, w = np.polynomial.legendre.leggauss(radial)
    rho = np.sqrt((1 + z) / 2)
    s = np.repeat(np.sqrt((1 - z) / 2), angular)
    phi = 2*np.pi*np.arange(angular)/angular
    xy = (rho[:, None]*np.exp(1j*phi)).ravel()
    weight = np.repeat(w/(2*angular), angular)
    disk = xy[:, None].conj()*xy[None, :]
    # An orthogonal 2-plane rotation of angle theta on the seam.
    def kernels(theta):
        base = np.exp(b*((disk*np.exp(1j*theta)).real-1))
        return [base*iv(m, b*np.outer(s, s)) for m in range(modes)]
    bare = kernels(0.)
    seam = kernels(.9)
    def integral(h, twist=False):
        a = weight*np.exp(b*((h[:, None].conj()*xy).real-4))
        total = 0.
        for m, k in enumerate(bare):
            prod = a[0, :, None]*k
            for i in range(1, size-1):
                prod = (prod*a[i]) @ k
            last = (seam if twist else bare)[m]
            val = np.sum(prod * (a[-1, :, None]*last).T)
            total += val*(1 if m == 0 else 2*np.cos(m*(.7 if twist else 0)))
        return np.log(total)

    uniform = 4*np.ones(size, complex)
    zero = integral(uniform)
    # Insert a transverse coordinate twice in the aligned trace.
    # The field axis and insertion lie in the same disk plane.
    ds = np.sqrt(weight*np.exp(4*b*(xy.real-1.)))
    c = np.zeros(size)
    mean = 0.
    for m, k in enumerate(bare):
        op = ds[:,None]*k*ds[None,:]
        power = [np.eye(op.shape[0])]
        for j in range(size):
            power.append(power[-1] @ op)
        fac = (1 if m == 0 else 2) / np.exp(zero)
        mean += fac * np.sum(np.diag(power[-1])*xy.real)
        for j in range(size):
            c[j] += fac * np.sum(xy.imag[:,None]*power[j]*xy.imag[None,:]*power[size-j].T)
    adj = np.roll(np.eye(size),1,axis=1) + np.roll(np.eye(size),-1,axis=1)
    green = np.linalg.inv(6*np.eye(size)-adj)[0]
    row = np.abs(b*c-green).sum()
    ward = abs(4*b*c.sum()-mean)
    assert row <= 3/(4*b) and ward < 1e-5
    num = mean - 4*b*np.fft.rfft(c).real[1:]
    den = 1 - 4*np.fft.rfft(green).real[1:]
    ratios = np.r_[mean, num/den]
    assert ratios.min() >= np.exp(-9/(2*b)) and ratios.max() <= 1+1e-8
    # Two static, noncommuting spatial directions with equal angles.
    angle = .015
    reduced = 4*np.sqrt(1-np.sin(angle)**2*(1-np.cos(angle)**4))
    potential = (zero-integral(reduced*np.ones(size)))/(2*size)
    fitted = potential/(2*b*angle**4)
    assert abs(fitted-mean) < .001
    results_ward = (mean, ward, row, ratios.min(), ratios.max(), fitted)
    rng = np.random.default_rng(42)
    spiral = 4*np.exp(2j*np.pi*np.arange(size)/size)
    ragged = rng.uniform(.25, 4., size)*np.exp(2j*np.pi*rng.random(size))
    alternating = np.tile([4., -4.], size//2)
    results = []
    for name, h, twist in [('opposite', alternating, False),
                           ('turn', spiral, False), ('unequal', ragged, False),
                           ('twist', uniform, True)]:
        u = np.roll(h, -1).astype(complex)
        if twist:
            u[-1] *= np.exp(.9j)
        A = (16-abs(h)**2).sum()
        B = (abs(h)*abs(u)-(h.conj()*u).real).sum()
        lower = b**2*A/(2*(4+6*b))+b**3*B/(4+6*b)**2
        loss = zero-integral(h, twist)
        # Compare with the alternating-kernel trace bound directly.
        pairs = np.mean([integral(np.tile([x,y], size//2)) for x,y in zip(h,u)])
        mirrored = zero-pairs
        assert loss+1e-6 >= mirrored >= lower-1e-6
        results.append((name, lower, mirrored, loss))
    return results, results_ward


if __name__ == '__main__':
    print(' b    case       lower   alternating     loss     change')
    for b in (1., 2.5):
        a, aw = process(b, 6, 6, 24, 5)
        c, cw = process(b, 6, 9, 32, 7)
        print(f"b={b:g} mean={cw[0]:.7f} Ward error={cw[1]:.3e} row error={cw[2]:.7f} bound={3/(4*b):.7f}")
        print(f"relative bounds {np.exp(-9/(2*b)):.6f} <= {cw[3]:.6f} ... {cw[4]:.6f} <= 1")
        print(f"static quartic test V/(2*b*x^4)={cw[5]:.7f} at x=y=0.015")
        assert np.allclose(aw,cw,atol=1e-5)
        for old, (case, lower, mirror, loss) in zip(a, c):
            err = max(abs(loss-old[-1]), abs(mirror-old[-2]))
            print(f'{b:3.1f} {case:9s} {lower:8.4f}  {mirror:10.4f} {loss:10.4f} {err:10.2e}')
            assert err < .002
