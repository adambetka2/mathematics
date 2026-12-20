"""SU(2) conditional integration by parts for stress-score-loss.md, not a 4D simulation."""
import numpy as np
from scipy.special import roots_chebyu, roots_legendre


def check(beta, r, angle):
    # On S^3, K=exp(beta*x.y), R=exp(k*y_0), phi(y)=1-y_0.
    # Integrate along the resultant field. Conditional transverse direction
    # is uniform on S^2 and one component is uniform on [-1,1].
    k = beta * r
    a, b = np.cos(angle), np.sin(angle)
    f = np.array([beta*a+k, beta*b])
    length = np.linalg.norm(f)
    c, d = f/length
    v, w = roots_chebyu(512)
    u, p = roots_legendre(12)
    w *= np.exp(length*(v-1))
    weight = w[:, None]*p[None, :]/(2*w.sum())
    z = np.sqrt(1-v[:, None]**2)*u[None, :]
    s = c*v[:, None]-d*z
    t = a*s+b*(d*v[:, None]+c*z)
    # Hess phi = s*g, hence the twice weighted divergence is Laplacian(R*s)/R.
    h = (a-s - (3*s-k*(1-s*s))/beta + 1.5*s/beta
         + ((2*k+k*k*s)*(1-s*s)-3*s*(1+k*s))/(2*beta**2))
    error = a-s - (a-t*s) + .5*s*(1-t*t) + 1.5*s*(1-t)/beta
    discrepancy = abs(np.sum(weight*(h-error)))
    assert discrepancy < 1e-11, discrepancy
    return discrepancy, beta*np.sqrt(np.sum(weight*h**2)), beta**1.5*np.sqrt(np.sum(weight*error**2))


if __name__ == '__main__':
    print('beta   max integral discrepancy    max beta rms H    max beta^1.5 rms residual')
    for beta in (2, 8, 32, 128, 512):
        rows = [check(beta, r, x/np.sqrt(beta)) for r in (0., .4, 1., 3.) for x in (0., .5, 1.5)]
        print(f'{beta:4}   ' + '  '.join(f'{v:18.9g}' for v in np.max(rows, axis=0)))
