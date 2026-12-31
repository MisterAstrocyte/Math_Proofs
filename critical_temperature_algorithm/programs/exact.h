// Heat bath for 512 independent Ising magnets at once, two chains (from all spins up and from all spins down) driven by the same random bits.
// Random bits: AES-128 in counter mode.  Probabilities: 128 binary digits, compared digit by digit until every magnet is decided.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <math.h>
#include <immintrin.h>
#include <time.h>
typedef __m512i V;
#define AND(a,b) _mm512_and_si512(a,b)
#define OR(a,b) _mm512_or_si512(a,b)
#define XOR(a,b) _mm512_xor_si512(a,b)
#define ANDN(a,b) _mm512_andnot_si512(a,b) /* ~a & b */
#define T3(a,b,c,k) _mm512_ternarylogic_epi64(a,b,c,k)
#define MAJ(a,b,c) T3(a,b,c,0xE8)
#define X3(a,b,c) T3(a,b,c,0x96)
#define ZERO(a) (_mm512_test_epi64_mask(a,a)==0)
static __m128i rk[11]; static V RK[11]; static uint64_t ctr_hi, ctr_lo;
static __m128i kx(__m128i k,__m128i g){g=_mm_shuffle_epi32(g,0xff);k=_mm_xor_si128(k,_mm_slli_si128(k,4));k=_mm_xor_si128(k,_mm_slli_si128(k,4));k=_mm_xor_si128(k,_mm_slli_si128(k,4));return _mm_xor_si128(k,g);}
#define KX(i,r) rk[i]=kx(rk[i-1],_mm_aeskeygenassist_si128(rk[i-1],r))
static void rng_key(const uint8_t*key){rk[0]=_mm_loadu_si128((const __m128i*)key);KX(1,1);KX(2,2);KX(3,4);KX(4,8);KX(5,16);KX(6,32);KX(7,64);KX(8,128);KX(9,0x1b);KX(10,0x36);for(int i=0;i<11;i++)RK[i]=_mm512_broadcast_i32x4(rk[i]);}

// random words are addressed by (stream, time of the sweep, site, number of the digit), so a sweep can be repeated with the same random bits
#define PRE 12
static V W12[PRE]; static uint64_t c_hi; static uint64_t c_site;
static inline V ctr_word(int lev){uint64_t c=c_site|((uint64_t)lev<<2);return XOR(_mm512_set_epi64(c_hi,c+3,c_hi,c+2,c_hi,c+1,c_hi,c),RK[0]);}
static inline __attribute__((always_inline)) void pre(int site){c_site=(uint64_t)site<<16;V x[PRE];V b=_mm512_set_epi64(c_hi,c_site+3,c_hi,c_site+2,c_hi,c_site+1,c_hi,c_site);const V st=_mm512_set_epi64(0,4,0,4,0,4,0,4);
 for(int i=0;i<PRE;i++){x[i]=XOR(b,RK[0]);b=_mm512_add_epi64(b,st);}
 for(int r=1;r<10;r++)for(int i=0;i<PRE;i++)x[i]=_mm512_aesenc_epi128(x[i],RK[r]);for(int i=0;i<PRE;i++)W12[i]=_mm512_aesenclast_epi128(x[i],RK[10]);}
static __attribute__((noinline)) V late(int lev){V x=ctr_word(lev);for(int r=1;r<10;r++)x=_mm512_aesenc_epi128(x,RK[r]);return _mm512_aesenclast_epi128(x,RK[10]);}
#define rnd(lev) ((lev)<PRE?W12[lev]:late(lev))
static uint64_t g_stream; static inline void set_time(int64_t tau){c_hi=(g_stream<<40)|(uint64_t)(tau+(1LL<<39));} // time -2^39 .. 2^39
// a second, separate source of 64-bit numbers (for opening bonds)
static uint64_t q_hi,q_lo,qb[64];static int qp=64;static uint64_t r64(void){if(qp==64){V x[8];for(int i=0;i<8;i++){x[i]=XOR(_mm512_set_epi64(q_hi,q_lo+3,q_hi,q_lo+2,q_hi,q_lo+1,q_hi,q_lo),RK[0]);q_lo+=4;}for(int r=1;r<10;r++)for(int i=0;i<8;i++)x[i]=_mm512_aesenc_epi128(x[i],RK[r]);for(int i=0;i<8;i++)_mm512_storeu_si512(qb+8*i,_mm512_aesenclast_epi128(x[i],RK[10]));qp=0;}return qb[qp++];}
// probability tables: PM[z][j][i] = all ones if the i-th binary digit of 1/(1+exp(-2K(2j-z))) is 1, for j < z/2
static V PM[7][3][128];
static void read_probs(const char*f){FILE*h=fopen(f,"r");int z,k;char s[200];while(fscanf(h,"%d %d %199s",&z,&k,s)==3)if(2*k<z){if(s[0]!='0')abort();for(int i=0;i<128;i++)PM[z][k][i]=_mm512_set1_epi64(s[i]=='1'?-1:0);}fclose(h);}
static int N,N0; static int*nbr; static uint8_t*zz; static V*U,*L; // sites 0..N0-1: even, N0..N-1: odd; nbr[6*i+d]=N for a missing neighbour
static inline void count6(const V*S,const int*n,V*k0,V*k1,V*k2){V a=S[n[0]],b=S[n[1]],c=S[n[2]],d=S[n[3]],e=S[n[4]],f=S[n[5]];V s1=X3(a,b,c),c1=MAJ(a,b,c),s2=X3(d,e,f),c2=MAJ(d,e,f),c3=AND(s1,s2);*k0=XOR(s1,s2);*k1=X3(c1,c2,c3);*k2=MAJ(c1,c2,c3);}

// One number U in [0,1) for each magnet; the spin becomes up if U < p_k, k = number of neighbours that are up, p_k = 1/(1+exp(-2K(2k-z))).
// First digit r0 of U; W = U if r0 = 0, 1-U if r0 = 1.  Because p_(z-k) = 1-p_k only the comparisons W < p_j with j < z/2 are needed.

#define SITE(z,nc) \
 pre(i);V k0,k1,k2,r0=rnd(0),c[3],d[3],eq[3],lt[3],h0,h1,g0,g1; count6(U,nbr+6*i,&k0,&k1,&k2); \
 for(int j=0;j<nc;j++)c[j]=CL##z(j); h0=H0##z; h1=H1##z; \
 if(two){count6(L,nbr+6*i,&k0,&k1,&k2);for(int j=0;j<nc;j++)d[j]=CL##z(j);g0=H0##z;g1=H1##z;} \
 for(int j=0;j<nc;j++){eq[j]=two?OR(c[j],d[j]):c[j];lt[j]=_mm512_setzero_si512();} \
 for(int b=1;b<128;b++){V r=XOR(rnd(b),r0),any=_mm512_setzero_si512();for(int j=0;j<nc;j++){V p=PM[z][j][b],e=T3(eq[j],r,p,0x90);lt[j]=T3(lt[j],eq[j],_mm512_andnot_si512(r,p),0xF8);eq[j]=e;any=OR(any,e);}if(b>5&&ZERO(any))break;} \
 V a=_mm512_setzero_si512();for(int j=0;j<nc;j++)a=T3(a,lt[j],c[j],0xF8);U[i]=T3(r0,OR(h0,a),_mm512_andnot_si512(a,h1),0xAC^0x00); \
 if(two){a=_mm512_setzero_si512();for(int j=0;j<nc;j++)a=T3(a,lt[j],d[j],0xF8);L[i]=T3(r0,OR(g0,a),_mm512_andnot_si512(a,g1),0xAC);}
#define KM(t) T3(k2,k1,k0,t)
#define CL6(j) (j==0?KM(0x41):j==1?KM(0x22):KM(0x14))
#define H06 KM(0xF8)
#define H16 KM(0xF0)
#define CL5(j) (j==0?KM(0x21):j==1?KM(0x12):KM(0x0C))
#define H05 KM(0xF8)
#define H15 KM(0xF8)
#define CL4(j) (j==0?KM(0x11):KM(0x0A))
#define H04 KM(0xFC)
#define H14 KM(0xF8)
#define CL3(j) (j==0?KM(0x09):KM(0x06))
#define H03 KM(0xFC)
#define H13 KM(0xFC)
#define CL2(j) KM(0x05)
#define H02 KM(0xFE)
#define H12 KM(0xFC)
#define CL1(j) KM(0x03)
#define H01 KM(0xFE)
#define H11 KM(0xFE)
static inline __attribute__((always_inline)) void sweep_(const int two){for(int i=0;i<N;i++){switch(zz[i]){case 6:{SITE(6,3)}break;case 5:{SITE(5,3)}break;case 4:{SITE(4,2)}break;case 3:{SITE(3,2)}break;case 2:{SITE(2,1)}break;case 1:{SITE(1,1)}break;default:pre(i);U[i]=rnd(0);if(two)L[i]=U[i];}}}
static __attribute__((noinline)) void sweep1(void){sweep_(0);} static __attribute__((noinline)) void sweep2(void){sweep_(1);}
static void sweep(int two){if(two)sweep2();else sweep1();}
static V differ(void){V d=_mm512_setzero_si512();for(int i=0;i<N;i++)d=OR(d,XOR(U[i],L[i]));return d;}
static int bits(V v){uint64_t a[8];_mm512_storeu_si512(a,v);int c=0;for(int i=0;i<8;i++)c+=__builtin_popcountll(a[i]);return c;}
// vertical counters: adds words, gives the number of ones for each of the 512 magnets
typedef struct{V p[24];int n;}VC; static inline void vc0(VC*c){for(int i=0;i<24;i++)c->p[i]=_mm512_setzero_si512();c->n=0;}
static inline void vc_add(VC*c,V x){for(int i=0;i<24;i++){V t=AND(c->p[i],x);c->p[i]=XOR(c->p[i],x);x=t;if(ZERO(x))break;}c->n++;}
static void vc_get(VC*c,int*o){memset(o,0,2048);for(int i=0;i<24;i++){uint64_t a[8];_mm512_storeu_si512(a,c->p[i]);for(int l=0;l<512;l++)o[l]+=(int)((a[l>>6]>>(l&63))&1)<<i;}}
static void build(int n,int*X,int side){ // X: coordinates of the sites (0..side-1), any order
 N=n;int W=side+2;int*id=malloc(4L*W*W*W);for(long i=0;i<(long)W*W*W;i++)id[i]=N;int*ord=malloc(4L*n),q=0;for(int par=0;par<2;par++){for(int i=0;i<n;i++)if(((X[3*i]+X[3*i+1]+X[3*i+2])&1)==par)ord[q++]=i;if(!par)N0=q;}
 int*Y=malloc(12L*n);for(int i=0;i<n;i++)memcpy(Y+3*i,X+3*ord[i],12);memcpy(X,Y,12L*n);
#define AT(x,y,z) id[(((long)(z)+1)*W+(y)+1)*W+(x)+1]
 for(int i=0;i<n;i++)AT(X[3*i],X[3*i+1],X[3*i+2])=i;nbr=malloc(24L*n);zz=malloc(n);
 for(int i=0;i<n;i++){int x=X[3*i],y=X[3*i+1],z=X[3*i+2],*b=nbr+6*i;b[0]=AT(x+1,y,z);b[1]=AT(x-1,y,z);b[2]=AT(x,y+1,z);b[3]=AT(x,y-1,z);b[4]=AT(x,y,z+1);b[5]=AT(x,y,z-1);zz[i]=0;for(int d=0;d<6;d++)zz[i]+=b[d]<N;}
 U=aligned_alloc(64,64L*(N+1));L=aligned_alloc(64,64L*(N+1));free(id);free(ord);free(Y);U[N]=L[N]=_mm512_setzero_si512();}
static void start(void){for(int i=0;i<N;i++){U[i]=_mm512_set1_epi64(-1);L[i]=_mm512_setzero_si512();}}

// exact sample by coupling from the past (Propp and Wilson): both chains start at time -T; T is doubled until they agree at time 0 in all 512 magnets
static long cftp(long T){for(;;T*=2){start();for(long t=-T;t<0;t++){set_time(t);sweep(1);}if(!bits(differ()))return T;fprintf(stderr,"  %d magnets not decided after %ld sweeps, once more from the double time\n",bits(differ()),T);}}
static void hexkey(const char*h,uint8_t*k){for(int i=0;i<16;i++){unsigned x;sscanf(h+2*i,"%2x",&x);k[i]=x;}}
static int*make_cube(int M,int*n){int*X=malloc(12L*M*M*M);*n=0;for(int z=0;z<M;z++)for(int y=0;y<M;y++)for(int x=0;x<M;x++){X[3**n]=x;X[3**n+1]=y;X[3**n+2]=z;(*n)++;}return X;}
static int*make_ball(int R2,int*n,int*side){int m=0;while((m+1)*(m+1)<=R2)m++;*side=2*m+1;int*X=malloc(12L**side**side**side);*n=0;for(int z=-m;z<=m;z++)for(int y=-m;y<=m;y++)for(int x=-m;x<=m;x++)if(x*x+y*y+z*z<=R2){X[3**n]=x+m;X[3**n+1]=y+m;X[3**n+2]=z+m;(*n)++;}return X;}
static double now(void){struct timespec t;clock_gettime(CLOCK_MONOTONIC,&t);return t.tv_sec+1e-9*t.tv_nsec;}
