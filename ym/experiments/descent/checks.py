from fractions import Fraction as Q
import math
import numpy as np


def budget(n):
    return Q(1, 2**21 * 256 * (16 * (n + 40))**5)


N, B, M = 192, Q(1, 10**27), Q(4)
assert B <= budget(N) and M**2 <= 2**N * B**2
print(f"Most permissive B = {float(budget(0)):.8g}")
print(f"Feasible example N={N}, B={float(B)}, M={M}")
phase = 2 * 3 * Q(1, 8)
assert 1 - phase**2 / 2 >= Q(1, 2)
p_lower = Q(1, 2) - Q(1, 16)
assert Q(9, 16)**2 + 2 * Q(1, 16)**2 < 1
free = p_lower / 2 / (512 * (2 * math.pi)**3)
assert p_lower / 2 / (512 * 8**3) > budget(0)
print(f"Free massless scalar B >= {free:.8g}, ratio >= {free/float(budget(0)):.8g}")

C = 128 * (16 * (N + 40))**5
for j in range(40):
    w = Q(16) * Q(4, 3)**j
    e = (1 + Q(3, 4)**j) / 2
    en = (1 + Q(3, 4)**(j+1)) / 2
    assert w * (e - en) == 2
    assert (N + 20*j)*w <= 16*(N + 40)*2**j
    r = 32**j
    x = 4*B/r**2
    G = 2*C*r*(x*x + 16*B**2/r**4)
    t = 64*r
    assert (4*B + 2*t**3*G)/t**2 <= 4*B/(32*r)**2
print("40 exact-rational worst-case descent steps passed")

rng = np.random.default_rng(1961)
worst = 0.0
for j in range(8):
    e, en = [(1 + 0.75**i) / 2 for i in [j, j+1]]
    T = 16 * (4/3)**j
    for _ in range(24):
        lo = en - rng.uniform(0, e-en, 7)
        hi = e + rng.uniform(0, e-en, 11)
        x = rng.normal(size=(7,11)) + 1j*rng.normal(size=(7,11))
        y = x * np.sinc(T * (lo[:,None] - hi[None,:]) / math.pi)
        z = y * hi[None,:] - lo[:,None] * y
        assert T*np.linalg.norm(z,2) <= np.linalg.norm(x,2) + 1e-10
        worst = max(worst, np.linalg.norm(y,2)/np.linalg.norm(x,2))
assert worst < 0.5
print(f"192 matrix box averages passed, largest measured norm ratio {worst:.6f}")

def heat(t):
    return np.array([[1+t,1-t],[1-t,1+t]], dtype=object)*Q(1,2)


def row(A):
    return max(abs(A).sum(axis=1))


I = np.array([[Q(1), Q(0)], [Q(0), Q(1)]], dtype=object)
J = np.array([[Q(0), Q(1)], [Q(-1), Q(0)]], dtype=object)
lam = Q(1,2)
mu = 1 - Q(1, 2**20)
n = 100
F = np.kron(heat(lam**n), heat(mu**n))
eps = Q(1,10**30)
vac, odd = np.array([1,1]), np.array([1,-1])
omega, soft = np.kron(vac,vac), np.kron(vac,odd)
assert np.all(F @ omega == omega) and np.all(F @ soft == mu**n * soft)
assert 0 < -n*math.log(mu) < 0.25
rot = (np.outer(omega,soft)-np.outer(soft,omega))*Q(1,4)
assert np.all(F @ rot @ F == mu**n * rot)
assert np.all(rot @ soft == omega) and np.all(rot @ omega == -soft)
print(f"Worst skew direction = {float(mu**n):.8g}")
for coupling in [Q(0), eps, Q(1)]:
    A = np.kron(J, I) + coupling*np.kron(I, J)
    Y = A @ F
    Z = F @ Y
    assert np.all(A.T == -A) and np.all(Z.T == -Z)
    assert (soft @ A @ omega)/4 == coupling
    for a,c in np.ndindex(4,4):
        assert 2*Z[a,c] == sum(A[b,d]*(F[a,b]*F[c,d] - F[a,d]*F[c,b])
                              for b,d in np.ndindex(4,4))
    assert row(Z) <= lam**n + coupling*mu**n
    assert row(F @ abs(A) @ F) == 1+coupling
    if coupling != 1:
        assert row(Y.T @ Y) <= (M/3)**2
        assert row(Z) <= B/9 and row(Z.T @ Z) <= (B/9)**2
    else:
        assert row(Z) > B/9
    print(f"Soft coupling {float(coupling):.0e}, signed row {float(row(Z)):.8g}, "
          f"early absolute row {float(row(F @ abs(A) @ F)):.8g}")
print(f"Visible soft energy in units s=1/{n} for nonzero coupling = {-n*math.log(mu):.8g}")
print("Small rows alone admit a visible light mode. This matrix has no local translation law.")
