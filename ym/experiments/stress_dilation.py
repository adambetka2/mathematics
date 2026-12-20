"""Independent shell quadratures for stress-dilation.md. No Wilson sampling."""
from math import exp, pi, sqrt, gamma, log
from scipy.integrate import quad
from scipy.special import beta, kve

def integral(f, a=0, b=float('inf')):
    return quad(f,a,b,epsabs=2e-12,epsrel=2e-11,limit=250)[0]

def check(x,y):
    assert abs(x-y) < 3e-9*max(abs(y),1e-5), (x,y)

def shell(z):
    # t^6 I4(t,m)/(240 pi), z = mt
    return exp(-z)*z**3*kve(3,z)/8 if z else 1.

def signal(x,m,a):
    # x=t^2. Average 1-exp(-a r^2/4) over the shell in energy coordinates.
    t=sqrt(x)
    return integral(lambda v: (v*(v+2*t*m))**2.5 * exp(-v-t*m)
                    * (1-exp(-a*v*(v+2*t*m)/(4*x))))/(120*x**3)

def p(x,m):
    return shell(m*sqrt(x))/x**3

def tail(x,m,a,n):
    if n==0:
        return p(x,m)
    k=3.5*n
    return integral(lambda u: exp((k-1)*log(u)-u)/gamma(k)*p(x+a*u,m))

for t,m in [(1,0),(2,.07),(.5,2),(1,4)]:
    x=t*t
    a=x
    # b = y^2, so the beta singularity cancels
    pure=2/beta(.5,2.5)*integral(lambda y:(1-y*y)**1.5*shell(t*m/y),0,1)
    check(pure,exp(-t*m))
    check(signal(x,m,a),p(x,m)-tail(x,m,a,1))
    for n in (1,2,4,8):
        k=3.5*n
        loss=tail(x,m,a,n)/p(x,m)
        bound=1/((k-1)*(k-2)*(k-3))
        assert loss<=bound+1e-12
    print(f't={t:g} m={m:g} pure={pure:.10g} residual(8)={loss:.5g} bound={bound:.5g}')

# Rechoose the Gaussian width at each scale. Compare the observed beta average
# directly with the mass transform minus its gamma average.
rho=integral(lambda u: u**2.5*exp(-u)/(1+u)**3)/gamma(3.5)
print(f'adaptive contraction = {rho:.12f}')
for z in (0.,.14,1.,4.):
    q=2/beta(.5,2.5)*integral(lambda y:(1-y*y)**1.5*signal(1,z/y,1),0,1)
    r=integral(lambda u:u**2.5*exp(-u-z*sqrt(1+u))/(1+u)**3)/gamma(3.5)
    check(q+r,exp(-z))
    assert q >= (1-rho)*exp(-z)-1e-10
    print(f'mt={z:g} fraction={q*exp(z):.10f}')

def moments(z):
    return [integral(lambda v:v**2.5*exp(-v-(sqrt(1+v)-1)*z)*
                     (1+v)**((j-6)/2))/gamma(3.5) for j in range(3)]

def costs(t):
    rows=[]
    for m in (.2,2.):
        a,b,d=moments(t*m)
        h=m*(1-b)/(1-a)
        r=m*m*((d-2*b+a)/(1-a)+((b-a)/(1-a))**2)
        assert 0<r*t*t<=4*rho*exp(-2)/(1-rho)**2
        rows.append((exp(-t*m)*(1-a),h,r))
    q=sum(w for w,h,r in rows)
    H=sum(w*h for w,h,r in rows)/q
    R=sum(w*r for w,h,r in rows)/q
    W=sum(w*(h-H)**2 for w,h,r in rows)/q
    return H,R,W

for t in (.5,1.,2.,4.):
    H,R,W=costs(t)
    dt=.0001
    derivative=sum(c*costs(t+j*dt)[0] for j,c in
                   [(-2,1),(-1,-8),(1,8),(2,-1)])/(12*dt)
    check(derivative,R-W)
    print(f't={t:g} rigidity={R:.9f} redistribution={W:.9f} slope={derivative:.9f}')
