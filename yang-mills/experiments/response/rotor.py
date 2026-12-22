from functools import lru_cache
import numpy as np


@lru_cache(maxsize=None)
def jacobi(n, ell):
    j = np.arange(n-1)
    d = .5*np.sqrt((j+1)*(j+2*ell+2)/((j+ell+1)*(j+ell+2)))
    return np.diag(d, 1)+np.diag(d, -1)


def evaluate(u, n, ell):
    a = np.diag(jacobi(n, ell), 1)
    p = np.ones((len(u), n))
    p[:, 1] = u/a[0]
    for j in range(1, n-1):
        p[:, j+1] = (u*p[:, j]-a[j-1]*p[:, j-1])/a[j]
    return p


class Rotor:
    def __init__(self, b, n=36):
        self.b, self.n = b, n
        self.modes = []
        for ell in (0, 1, 2):
            j = np.arange(n)+ell
            h = np.diag(j*(j+2)/4)-b*jacobi(n, ell)
            self.modes.append(np.linalg.eigh(h))
        eig, vec = self.modes[0]
        self.e0 = eig[0]
        self.energies = eig-self.e0
        self.vac = vec[:, 0]*np.sign(vec[0, 0])
        self.u, v = np.linalg.eigh(jacobi(2*n+3, 0))
        self.w = v[0]**2
        self.values = [evaluate(self.u, n, ell) for ell in (0, 1, 2)]
        self.psi = self.values[0]@self.vac
        self.rho = self.psi**2*self.w
        assert np.min(self.psi) > 0 and abs(self.rho.sum()-1) < 1e-12
        self.dpsi = 2*self.values[1][:, :-1] @ (self.vac[1:]*np.sqrt(
            (np.arange(1,n)*(np.arange(1,n)+2))/3))
        self.ddpsi = (3*self.u*self.dpsi-4*(self.b*self.u+self.e0)*self.psi)/(1-self.u**2)
        rhs = self.values[0]@(np.arange(n)*(np.arange(n)+2)/4*self.vac)
        assert np.max(abs(rhs-(b*self.u+self.e0)*self.psi)) < 2e-10

    def transfer(self, ell, f, h):
        weight = self.w*(1-self.u**2)**ell
        weight /= weight.sum()
        p = self.values[ell]
        a = p.T@(weight*self.psi*f)
        eig, vec = self.modes[ell]
        return (p@(vec@(np.exp(-h*(eig-self.e0))*(vec.T@a))))/self.psi

    def split(self, degree=1):
        u, psi = self.u, self.psi
        g2 = (1-u**2)/4
        if degree == 1:
            f, df, ddf = u, np.ones_like(u), np.zeros_like(u)
        else:
            f = (1-u)**degree
            df = -degree*(1-u)**(degree-1)
            ddf = degree*(degree-1)*(1-u)**(degree-2)
        c = self.values[0].T@(self.w*psi*(f-self.rho@f))
        coef = self.modes[0][1].T@c
        m2 = (coef*self.energies)@(coef*self.energies)
        energy = (coef**2)@self.energies
        assert np.isclose(energy, self.rho@(df**2*g2), rtol=1e-9)
        transverse = -u*df/4
        bend = self.rho@((ddf*g2+transverse)**2+2*transverse**2)
        ric = energy/2
        dl = self.dpsi/psi
        ddl = self.ddpsi/psi-dl**2
        drift = -2*self.rho@(df**2*g2*(ddl*g2-u*dl/4))
        assert np.isclose(bend+ric+drift, m2, atol=1e-9, rtol=1e-9)
        return np.array([energy, m2, bend, ric, drift, coef@coef])

    def measure(self, h):
        u = self.u
        r = np.sqrt(1-u**2)
        n = len(u)
        one = np.ones(n)
        m1 = self.transfer(0, u, h)
        m2 = self.transfer(0, u**2, h)
        a = self.transfer(1, one, h)
        b = self.transfer(1, u, h)
        c = self.transfer(2, one, h)
        N = np.zeros((n, 5, 5))
        N[:,0,0] = 1
        N[:,0,1] = N[:,1,0] = m1
        N[:,1,1] = m2
        N[:,0,4] = N[:,4,0] = r*a
        N[:,1,4] = N[:,4,1] = r*b
        N[:,2,2] = N[:,3,3] = (1-m2-r*r*c)/3
        N[:,4,4] = (1-m2+2*r*r*c)/3
        assert np.min(np.linalg.eigvalsh(N)) > -1e-12
        S, A = np.zeros_like(N), np.zeros_like(N)
        S[:,0,0] = S[:,1,1] = u
        S[:,0,1] = S[:,1,0] = -1
        S[:,1,4] = S[:,4,1] = r
        S[:,2,2] = S[:,3,3] = S[:,4,4] = -u
        A[:,2,3], A[:,3,2] = -r, r

        def rate(B):
            return self.rho@np.einsum("ijk,ijk->i", B, N@B@N)/(4*h*h)

        bend, ric = rate(S), rate(A)
        measured = self.rho@((u-m1)**2)/(h*h)
        return np.array([measured, bend, ric, measured-bend-ric])


def check_quaternions():
    def mul(a,b):
        u, v = a[1:], b[1:]
        return np.r_[a[0]*b[0]-u@v, a[0]*v+b[0]*u+np.cross(u,v)]
    rng = np.random.default_rng(42)
    for _ in range(40):
        x,y,z = [a/np.linalg.norm(a) for a in rng.normal(size=(3,4))]
        yi = y*np.array([1,-1,-1,-1])
        p = mul(mul(x,yi),z)[0]
        q = mul(mul(z,yi),x)[0]
        a,b,c = x[1:],y[1:],z[1:]
        assert abs((p+q)/2-(x[0]*y[0]*z[0]+z[0]*(a@b)+x[0]*(b@c)-y[0]*(a@c))) < 1e-14
        assert abs((p-q)/2-np.cross(a,b)@c) < 1e-14


def main():
    check_quaternions()
    print("SU(2) conjugation-invariant rotor, H = -Delta - b u, kappa = 1")
    print("Unnormalized centered u. Direct derivatives vs three-slice measurements.")
    for b in (0., .5, 2.):
        rot = Rotor(b)
        fine = Rotor(b, 54)
        E, M, S, A, V, var = rot.split()
        target = np.array([M,S,A,V])
        print(f"\nb = {b:g}, E0 = {rot.e0:.9f}, class gap = {rot.energies[1]:.9f}")
        print(f"u variance = {var:.9f}, energy / variance = {E/var:.9f}")
        print("       h           second        symmetric     alternating   vacuum")
        print("derivative   ", "   ".join(f"{z:12.9f}" for z in target))
        errors = []
        for h in (.1,.025,.00625,.0015625,.000390625):
            z = rot.measure(h)
            assert np.max(abs(z-fine.measure(h))) < 5e-7
            errors.append(np.max(abs(z-target)))
            print(f"{h:12.9f} ", "   ".join(f"{v:12.9f}" for v in z))
        assert all(y < x for x,y in zip(errors, errors[1:])) and errors[-1] < .00025
        if b == 0:
            assert np.max(abs(target-[9/64,3/64,3/32,0])) < 1e-10
            assert np.max(abs(z[-1])) < 1e-7
    print("\nb = 2, centered probes, each normalized to unit variance")
    print("degree      second       symmetric    alternating       vacuum")
    signs = []
    for k in (1,2,4,8):
        E, M, S, A, V, var = rot.split(k)
        assert np.max(abs(fine.split(k)-rot.split(k))) < 1e-7
        signs.append(V)
        print(f"{k:3}      ", " ".join(f"{z/var:13.8f}" for z in (M,S,A,V)))
    assert min(signs) < 0 < max(signs)
    print("All checks passed.")


if __name__ == "__main__":
    main()
