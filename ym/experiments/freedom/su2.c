// SU(2) Wilson heat bath in D dimensions, then gradient flow. Streams links (float32) to stdout.
// args: L beta ntherm nsep nconf seed nR R1 R2 ...   flow time t = R^2/32, so the smoothing width per axis is R/4.
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <string.h>
#include <stdint.h>
#ifndef D
#define D 4
#endif
typedef struct{double a,b,c,d;}Q;
static int L;static long N;static Q*U,*Z1;static int32_t*up,*dn;
static uint64_t s[4];static inline uint64_t rl(uint64_t x,int k){return(x<<k)|(x>>(64-k));}
static inline double rnd(){uint64_t r=rl(s[1]*5,7)*9,t=s[1]<<17;s[2]^=s[0];s[3]^=s[1];s[1]^=s[2];s[0]^=s[3];s[2]^=t;s[3]=rl(s[3],45);return((r>>11)+0.5)*0x1.0p-53;}
static inline Q mul(Q x,Q y){Q r={x.a*y.a-x.b*y.b-x.c*y.c-x.d*y.d,x.a*y.b+x.b*y.a+x.c*y.d-x.d*y.c,x.a*y.c+x.c*y.a+x.d*y.b-x.b*y.d,x.a*y.d+x.d*y.a+x.b*y.c-x.c*y.b};return r;}
static inline Q cj(Q x){Q r={x.a,-x.b,-x.c,-x.d};return r;}
static inline Q add(Q x,Q y){Q r={x.a+y.a,x.b+y.b,x.c+y.c,x.d+y.d};return r;}
static inline double n2(Q x){return x.a*x.a+x.b*x.b+x.c*x.c+x.d*x.d;}
static inline Q sc(Q x,double f){Q r={x.a*f,x.b*f,x.c*f,x.d*f};return r;}
// sum of staples A with plaquettes U(x,m) A
static inline Q staple(long x,int m){Q A={0,0,0,0};long xm=up[x*D+m];for(int n=0;n<D;n++)if(n!=m){
 long xn=up[x*D+n];A=add(A,mul(mul(U[xm*D+n],cj(U[xn*D+m])),cj(U[x*D+n])));
 long y=dn[x*D+n],ym=up[y*D+m];A=add(A,mul(mul(cj(U[ym*D+n]),cj(U[y*D+m])),U[y*D+n]));}return A;}
static void sweep(double beta,int over){for(long x=0;x<N;x++)for(int m=0;m<D;m++){Q A=staple(x,m);double k=sqrt(n2(A));if(k<1e-12)continue;Q V=sc(A,1/k);
 if(over){Q W=mul(U[x*D+m],V);U[x*D+m]=mul(cj(W),cj(V));continue;}
 double bk=beta*k,a0;for(;;){double r1=-log(rnd())/bk,r2=-log(rnd())/bk,c=cos(2*M_PI*rnd());double d2=r2+r1*c*c;double r=rnd();if(r*r<=1-d2/2){a0=1-d2;break;}}
 double z=2*rnd()-1,ph=2*M_PI*rnd(),q=sqrt(fmax(0,1-a0*a0)),t=sqrt(1-z*z);Q W={a0,q*t*cos(ph),q*t*sin(ph),q*z};Q u=mul(W,cj(V));U[x*D+m]=sc(u,1/sqrt(n2(u)));}}
static inline Q ex(Q v){double a=sqrt(v.b*v.b+v.c*v.c+v.d*v.d),f=a<1e-9?1:sin(a)/a;Q r={cos(a),v.b*f,v.c*f,v.d*f};return r;}
static void flow(double e){
 // Luescher RK3: Z accum = 1/4 Z0 ; 8/9 Z1 -17/36 Z0 ; 3/4 Z2 - (previous)
 static Q*P=0;if(!P)P=malloc(N*D*sizeof(Q));
 for(int k=0;k<3;k++){for(long x=0;x<N;x++)for(int m=0;m<D;m++){Q p=mul(U[x*D+m],staple(x,m));long i=x*D+m;Q z={0,-e*p.b,-e*p.c,-e*p.d};
   if(k==0)P[i]=z;/*Z0*/ if(k==0)Z1[i]=sc(z,.25);if(k==1)Z1[i]=add(sc(z,8./9),sc(P[i],-17./36));if(k==2)Z1[i]=add(sc(z,.75),sc(Z1[i],-1));}
  for(long i=0;i<N*D;i++){Q u=mul(ex(Z1[i]),U[i]);U[i]=sc(u,1/sqrt(n2(u)));}}}
static double plaq(){double p=0;for(long x=0;x<N;x++)for(int m=0;m<D;m++)for(int n=0;n<m;n++){Q q=mul(mul(U[x*D+m],U[(long)up[x*D+m]*D+n]),cj(mul(U[x*D+n],U[(long)up[x*D+n]*D+m])));p+=1-q.a;}return p/N;}
int main(int c,char**v){L=atoi(v[1]);double beta=atof(v[2]);int nt=atoi(v[3]),ns=atoi(v[4]),nc=atoi(v[5]);s[0]=atoi(v[6])*0x9E3779B97F4A7C15ull+1;s[1]=0xBF58476D1CE4E5B9ull;s[2]=s[0]^0x94D049BB133111EBull;s[3]=77;for(int i=0;i<50;i++)rnd();
 int nR=atoi(v[7]);double R[16];for(int i=0;i<nR;i++)R[i]=atof(v[8+i]);
 N=1;for(int i=0;i<D;i++)N*=L;U=malloc(N*D*sizeof(Q));Z1=malloc(N*D*sizeof(Q));up=malloc(N*D*4);dn=malloc(N*D*4);Q*S=malloc(N*D*sizeof(Q));float*o=malloc(N*D*4*4);
 long st[D];st[0]=1;for(int i=1;i<D;i++)st[i]=st[i-1]*L;
 for(long x=0;x<N;x++)for(int m=0;m<D;m++){long k=(x/st[m])%L;up[x*D+m]=x+((k+1)%L-k)*st[m];dn[x*D+m]=x+((k+L-1)%L-k)*st[m];}
 for(long i=0;i<N*D;i++){Q q={1,0,0,0};U[i]=q;}
 for(int i=0;i<nt;i++){sweep(beta,0);sweep(beta,1);}
 for(int k=0;k<nc;k++){for(int i=0;i<ns;i++){sweep(beta,0);sweep(beta,1);sweep(beta,1);}
  double p0=plaq();memcpy(S,U,N*D*sizeof(Q));double t=0;
  for(int r=0;r<nR;r++){double T=R[r]*R[r]/32;int n=(int)ceil((T-t)/.05-1e-9);double e=(T-t)/n;for(int i=0;i<n;i++)flow(e);t=T;
   double h[3]={R[r],p0,plaq()};fwrite(h,8,3,stdout);for(long i=0;i<N*D;i++){o[4*i]=U[i].a;o[4*i+1]=U[i].b;o[4*i+2]=U[i].c;o[4*i+3]=U[i].d;}fwrite(o,4,N*D*4,stdout);}
  fflush(stdout);memcpy(U,S,N*D*sizeof(Q));}
 return 0;}
