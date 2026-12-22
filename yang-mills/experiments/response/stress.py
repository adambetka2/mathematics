import math
from scipy.special import kve
from scipy.integrate import quad
import numpy as np


def shell(t, mu, factor):
    if mu == 0:
        return np.array([8*math.exp(factor)/t**6, 0.])
    z = t*mu
    return math.exp(factor-z)*np.array([(mu/t)**3*kve(3,z),
                                         mu**5*kve(1,z)/t])


def test(model, t, h):
    edge = min(mu for _,mu,_ in model)

    def data(s):
        D, X, shear = 0., 0., 0.
        for weight,mu,scalar in model:
            d, k = weight*shell(s,mu,t*edge)
            D += d
            X += .6*k*scalar
            shear += k*(1-scalar)
        return D, X, shear

    z, w = t*t, 2*h*t
    r = [math.sqrt(z+i*w) for i in range(3)]
    d, x, shear = data(t)
    v = [s**6*data(s)[0] for s in r]
    scan = (v[0]-2*v[1]+v[2])/v[0]
    scalar = 5*h*h*data(r[2])[1]/(3*t*t*d)
    assert scalar <= scan+2e-12 and -2e-12 <= scan <= 1+2e-12

    def integrand(u):
        s = math.sqrt(z+w*u)
        _, st, tensor = data(s)
        return min(u,2-u)*w*w*s*s*(5/3*st+tensor)/(4*v[0])

    integrated = quad(integrand,0,2,points=[1],epsabs=1e-13)[0]
    assert abs(integrated-scan) < 1e-10
    q = 1-math.sqrt(max(0., scan))
    predict = (1-q*q)/(1+q*q)
    _, x_end, shear_end = data(r[2])
    endpoint = h*h*(5/3*x_end+shear_end)/(t*t*d)
    assert scalar <= endpoint+2e-12
    return scan, scalar, predict, (5/3*x+shear)/(t*t*d), endpoint


def hilbert():
    rng = np.random.default_rng(42)
    e = np.r_[0., .3, 1., 3., 12.]
    h = .65
    O = np.linalg.qr(rng.normal(size=(len(e),len(e))))[0]
    T = (O*np.exp(-h*e))@O.T
    I = np.eye(len(T))
    Q = np.linalg.solve(I+T@T,I-T@T)
    x = O@np.r_[0.,rng.normal(size=4)]
    u = np.linalg.solve(I+T@T,T@x)

    def loss(v):
        return x@x-4*(T@x)@v+2*v@v+2*(T@v)@(T@v)

    assert abs(loss(u)-x@Q@x)<1e-12
    assert np.allclose(np.linalg.eigvalsh(Q),np.tanh(h*e))
    for _ in range(32):
        v = rng.normal(size=len(e))
        assert abs(loss(v)-loss(u)-2*np.linalg.norm(v-u)**2-2*np.linalg.norm(T@(v-u))**2)<1e-11


def main():
    hilbert()
    h = .7
    models = {
        "one scalar": [(1.,1.,1)],
        "lighter spin two": [(1.,1.,1),(1.,.4,0)],
        "trace-free massive": [(1.,1.,0)],
        "tiny massless part": [(1.,1.,1),(1e-14,0.,0)],
    }
    for name,model in models.items():
        edge = min(mu for _,mu,_ in model)
        print(f"\n{name}    edge = {edge:g}, h = {h:g}")
        print("   t           scan         scalar bound    inferred Q      total        endpoint")
        for t in (2.,8.,25.,50.,100.,1e3,1e5):
            out = test(model,t,h)
            print(f"{t:6.0f}   "+"   ".join(f"{z:12.9f}" for z in out))
        assert abs(out[0]-(1-math.exp(-edge*h))**2) < 5e-5
        assert abs(out[2]-math.tanh(edge*h)) < 5e-5
        assert abs(out[3]-edge**2) < 1e-4
        assert abs(out[4]-(edge*h*math.exp(-edge*h))**2) < 1e-4
    scalar = test(models["one scalar"], 1e5, 1.)
    assert abs(scalar[1]-math.exp(-2)) < 1e-5
    print(f"\nOne scalar at h = 1, t = 100000   signal = {scalar[1]:.9f}   limit = {math.exp(-2):.9f}")
    print("\nNoncommuting limits, D_n(t) = exp(-t) + exp(-t/n)/n")
    for n in (10,100,1000,10000):
        def M(t):
            r = n*math.exp(-t*(1-1/n))
            return (r+1/n)/(1+r)
        print(f"n = {n:5}   M_n(1) = {M(1):.7f}   M_n(n) = {M(n):.7f}")
    print("All checks passed.")


if __name__ == "__main__":
    main()
