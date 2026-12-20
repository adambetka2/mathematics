"""Small transfer matrices for the finite odd estimate. No Wilson data."""
from math import isclose, factorial
import numpy as np


def check(P, marks, h, J, a, b):
    T = J*h
    d = (T-a-b)/h
    k = (T-a-b-h)//h
    assert k > 0 and a > 0 and b > a
    power = lambda j: np.linalg.matrix_power(P, j)
    Z = np.trace(power(2*T))
    A = power(b-a) * marks
    K = power(2*h)
    law = K * power(2*T-2*h).T / Z
    S = S1 = response = 0.
    for M in (A, A.conj().T):
        S += np.linalg.norm(power(a) @ M @ power(T-b))**2 / Z
        S1 += np.linalg.norm(power(a+h) @ M @ power(T-b-h))**2 / Z
        # Exact projection on odd functions of both ends of the trial slab
        H = (power(a) @ M @ power(2*T-2*h-b)).T / power(2*T-2*h).T
        response += .5 * np.sum(law * abs(H-H.T)**2)
    lam, V = np.linalg.eigh(P)
    A = V.T @ A @ V
    expected = expected1 = bound = 0.
    for i, x in enumerate(lam):
        for j in range(i+1):
            y = lam[j]
            r = (y/x)**h
            s = (y/x)**(T-a-b-h)
            c = x**(2*(T-b)) * y**(2*a) * (abs(A[i,j])**2 + abs(A[j,i])**2) / Z
            if i == j:
                c /= 2
            expected += c*(1+(r*s)**2)
            expected1 += c*(r*r+s*s)
            bound += c*(1+r**(J-1)*s)**2 / sum(r**(2*l) for l in range(J-1))
    assert isclose(S, expected, rel_tol=2e-10)
    assert isclose(S1, expected1, rel_tol=2e-10)
    assert response <= bound + 2e-10*S
    assert bound <= S - S1 + 2*S/k + 2e-10*S
    return response/S, bound/S, (S-S1)/S + 2/k


def cone(t):
    # Integral of exp(-tr) r^5 (1-sin(r)/r) dr on the null cone.
    return factorial(5)/t**6 - (factorial(4)/(t-1j)**5).imag


if __name__ == "__main__":
    rng = np.random.default_rng(216)
    for h in (1, 2, 3):
        for eps in (1., .01, .0001):
            for _ in range(10):
                B = rng.uniform(.1, 1, (6, 6))
                P = np.eye(6) + eps * B @ B.T / 6
                P /= np.linalg.eigvalsh(P)[-1]
                mark = rng.normal(size=P.shape) + 1j*rng.normal(size=P.shape)
                result = check(P, mark, h, 22, 4*h+1, 6*h+1)
            print(f"h={h} eps={eps:g}  last response, envelope, upper bound", *result)
    for t in (2, 8, 32, 128, 512):
        ratio = cone(t+1)/cone(t)
        assert ratio <= ((t+1)/(t+2))**8
        print(f"t={t}   scaled one-step loss={t*(1-ratio):.6f}  doubling ratio={cone(2*t)/cone(t):.8f}")
