import math
import numpy as np


def wilson():
    print("4D Wilson comparison, temporal profile on 1 to 25 sites")
    print("beta       old bound   exp(-rate)     2 beta")
    for b in [0.001, 0.005, 0.01, 1/72 - 1e-8, 0.04, 0.055]:
        k = (1-6*b)/(6*b)
        r = (1-18*b)*(1-2*b)/(b*(1+6*b))
        lam = math.acosh(1+r/2)
        assert abs(2*lam - math.acosh(1+r*(4+r)/2)) < 1e-12
        if b < 1/72:
            assert math.exp(-lam) < 2*b
            print(f"{b:.7f}  {18*b:.7f}   {math.exp(-lam):.7f}     {2*b:.7f}")
        for t in range(1, 26):
            d = np.minimum(np.arange(t), t-np.arange(t))
            h = 2*np.cosh(lam*d)
            s, u = k*h, h+np.roll(h, -1)
            t_row = b*(6*u+6*s+6*np.roll(s, -1))
            s_row = b*(12*s+np.roll(s, 1)+np.roll(s, -1)+2*np.roll(u, 1)+2*u)
            assert np.max(t_row/u) <= 1+1e-12
            assert np.max(s_row/s) <= 1+1e-12


def quaternion():
    def product(a, b):
        i, j = a % 4, b % 4
        flip = i*j != 0 and (j-i) % 3 != 1
        return (i ^ j) + 4*((a//4) ^ (b//4) ^ int(flip))

    u = np.arange(8)
    m = np.array([[product(a, b) for b in u] for a in u])
    inv = np.array([0,5,6,7,4,1,2,3])
    x, y, z = np.ix_(u, u, u)
    assert np.all(m[m[x, y], z] == m[x, m[y, z]])
    tau = m[m[x, inv[y]], z]
    assert np.all(np.sort(tau, axis=1) == y)
    assert np.any(tau[x, tau, z] != y)
    inc = m[inv[:, None], u]
    jump = np.array([0, .25, .15, .10, 0, .25, .15, .10])[inc]
    v = np.array([-.85, .18, .07, .27, .85, .18, .07, .27])
    w, basis = np.linalg.eigh(np.eye(8)-jump+np.diag(v))
    w -= w[0]
    psi = abs(basis[:, 0])
    f = np.array([1.,0,0,0,-1.,0,0,0])
    f -= psi**2 @ f
    f /= np.linalg.norm(psi*f)
    E = (basis.T @ (f*psi))**2 @ w
    print("\nQ8 rotor with class potential, exact sums in floating point")
    print(f"test energy = {E:.9f}    spectral gap = {w[1]:.9f}")
    print("h          J/(4h)       F/h          midpoint/h   error/h^2")
    for h in [0.5, 0.1, 0.02, 0.004, 0.0008, 0.00016]:
        k = (basis*np.exp(-h*w)) @ basis.T
        W = psi[x]*k[x, y]*k[y, z]*psi[z]
        assert abs(W.sum()-1) < 1e-12 and W.min() >= 0
        Wp = W[x, tau, z]
        mid = (W*f[y]).sum(axis=1, keepdims=True)/W.sum(axis=1, keepdims=True)
        a = (W*f[x]*f[y]).sum()
        b = (W*f[x]*f[z]).sum()
        F = (W*(f[y]-mid)**2).sum()
        J = (np.minimum(W, Wp)*(f[y]-f[tau])**2).sum()
        R = (W*(f[y]+f[tau]-f[x]-f[z])**2).sum()
        B = (W*(f[y]-(f[x]+f[z])/2)**2).sum()
        alpha = math.exp(-2*h*np.ptp(v))
        assert np.min(np.minimum(W, Wp)-alpha*np.maximum(W, Wp)) > -1e-12
        assert abs(B-(1.5-2*a+b/2)) < 1e-12
        assert J <= 4*F+1e-12 and F <= B+1e-12 and 4*alpha*B <= J+R+1e-12
        assert 2*a*a <= (1+b)*(1-F)+1e-12
        print(f"{h:.6f}   {J/(4*h):.9f}  {F/h:.9f}  {B/h:.9f}  {(B-F)/h**2:.7f}")
    assert max(abs(E-J/(4*h)), abs(E-F/h)) < .001


def controls():
    print("\nUnit-variance stationary Gaussian modes, h = 1")
    print("mass       residual       recovered")
    for mass in (1, .1, .001, 1e-6):
        a = math.exp(-mass)
        F = 1-2*a*a/(1+a*a)
        assert abs(math.atanh(F)-mass) < 1e-12
        print(f"{mass:.6f}   {F:.9f}    {math.atanh(F):.9f}")
    print("\nProjective-plane Markov chains, one bounded centered unit test")
    print("q      N      norm upper    residual     two-end estimate upper")
    for q in (2, 3, 5, 7, 11, 17, 23, 31):
        points = np.array([(1,i,j) for i in range(q) for j in range(q)]
                          + [(0,1,j) for j in range(q)] + [(0,0,1)])
        n = len(points)
        adj = (points @ points.T % q == 0).astype(float)
        assert np.all(adj.sum(axis=1) == q+1)
        assert np.array_equal(adj @ adj, q*np.eye(n)+1)
        c = math.sqrt(q)+1
        P = (adj+c*np.eye(n))/(q+1+c)
        f = np.sign(np.arange(n)-n//2)*math.sqrt(n/(n-1))
        assert abs(f.sum()) < 1e-10
        a, b = P @ f, P @ P
        F = 1-(((P*f) @ P)**2/b).sum()/n
        bound = (2*math.sqrt(q)+1)/(q+1+c)
        upper = 4*n/(n-1)*(2*c/(q+1+c)+1/(q+1))
        assert 0 <= F <= upper and np.linalg.norm(a) <= bound*np.linalg.norm(f)+1e-12
        print(f"{q:2d}   {n:4d}     {bound:.6f}     {F:.6f}        {upper:.6f}")



def separated_blocks():
    print("\nIndependent signs and the sum of projected changes")
    print("blocks      test       raw sum/4    projected sum/4   variance")
    for n in (2, 4, 8, 12):
        bits = np.arange(2**n)
        signs = 1-2*((bits[:, None] >> np.arange(n)) & 1)
        for label, f in (("sum", signs.sum(axis=1)/math.sqrt(n)),
                         ("product", signs.prod(axis=1))):
            raw, projected = 0., 0.
            for i in range(n):
                changed = bits ^ (1 << i)
                g = np.where(signs[:, i] == 1, f[signs[:, i] == 1].mean(),
                             f[signs[:, i] == -1].mean()) - f.mean()
                raw += np.mean((f[changed]-f)**2)/4
                projected += np.mean((g[changed]-g)**2)/4
            assert np.isclose(f.var(), 1)
            assert np.isclose(raw, 1 if label == "sum" else n)
            assert np.isclose(projected, 1 if label == "sum" else 0)
            print(f"{n:3}      {label:>7}        {raw:5.2f}          {projected:5.2f}         {f.var():5.2f}")


if __name__ == "__main__":
    wilson()
    quaternion()
    controls()
    separated_blocks()
    print("\nAll finite checks passed.")
