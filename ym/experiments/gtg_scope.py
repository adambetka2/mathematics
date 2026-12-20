"""SU(2) test of the straight-leg obstruction and a curved closure control."""
from math import cos, sin, sqrt
from itertools import product


def mul(a,b):
    s,x,y,z=a
    t,u,v,w=b
    return (s*t-x*u-y*v-z*w,s*u+t*x+y*w-z*v,s*v+t*y+z*u-x*w,s*w+t*z+x*v-y*u)


def exp_leg(t,x,y):
    norm=sqrt(x*x+y*y)
    scale=sin(t*norm)/norm
    return (cos(t*norm),scale*x,scale*y,0.)


def defect(q):
    # For a unit quaternion this is 1-Re tr(U)/2, stable near identity.
    s,x,y,z=q
    return ((1-s)**2+x*x+y*y+z*z)/2


def run(theta,t):
    c,s=cos(theta),sin(theta)
    a=exp_leg(t,1,0)
    b=exp_leg(t,c,s)
    ab=mul(a,b)
    straight=exp_leg(t,-1-c,-s)
    curved=(ab[0],-ab[1],-ab[2],-ab[3])
    return s*s/2, defect(mul(ab,straight))/t**4, defect(mul(ab,curved))/t**4


if __name__=='__main__':
    print('angle    t         predicted    straight/t^4    curved/t^4')
    for angle,t in product((0.,0.1,1.5707963267948966),(0.1,0.01,0.001)):
        target,d,r=run(angle,t)
        print(f'{angle:6.4f}  {t:5.3f}     {target:10.8f}   {d:12.9f}   {r:.4g}')
        assert abs(target-d)<t*t and r<1e-14

# Local SU(2) control. With probability p both holonomies have the same
# scalar part 1-d. Conditional on activity the two imaginary axes are independent.
def ratio(p,d):
    return 4*(2-d)**2/(3*p)

def matching_activity(mean,observed):
    lo,hi=.5,1.
    assert ratio(lo,mean/lo)>observed>ratio(hi,mean/hi)
    for _ in range(60):
        p=(lo+hi)/2
        if ratio(p,mean/p)>observed:
            lo=p
        else:
            hi=p
    return (lo+hi)/2

if __name__=='__main__':
    mean,observed=.0201,6.9334
    p=matching_activity(mean,observed)
    d=mean/p
    # Rotation-invariant moments can be checked on the three coordinate axes.
    axes=[(1-d,*(sqrt(d*(2-d))*int(i==j) for j in range(3))) for i in range(3)]
    def conj(u):
        return (u[0],-u[1],-u[2],-u[3])
    total=sum(defect(mul(mul(x,y),mul(conj(x),conj(y)))) for x,y in product(axes,repeat=2))
    C=p*total/9
    assert abs(p*d-mean)<1e-14 and abs(C/mean**2-observed)<1e-12
    print(f'p={p:.9f} d={d:.9f} D={p*d:.6f} C={C:.9f} R={C/mean**2:.6f}')
