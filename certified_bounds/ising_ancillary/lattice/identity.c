
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
typedef uint64_t u64; typedef uint32_t u32; static u64 P;
static u64 pw_(u64 a,u64 e){u64 r=1;a%=P;while(e){if(e&1)r=r*a%P;a=a*a%P;e>>=1;}return r;}
int SG[48][48],PW[48][48],JA[24],JB[24],JD[24];
static u64 det(u32 A[48][48]){u64 d=1;for(int k=0;k<48;k++){int r=k;while(r<48&&!A[r][k])r++;if(r==48)return 0;if(r!=k){for(int j=k;j<48;j++){u32 x=A[r][j];A[r][j]=A[k][j];A[k][j]=x;}d=P-d;}
 d=d*A[k][k]%P;u64 iv=pw_(A[k][k],P-2);for(int i=k+1;i<48;i++)if(A[i][k]){u64 f=P-A[i][k]*iv%P;for(int j=k+1;j<48;j++)A[i][j]=(A[i][j]+f*A[k][j])%P;}}return d%P;}
int main(int c,char**v){FILE*f=fopen(v[1],"r");P=strtoull(v[2],0,10);for(int i=0;i<48;i++)for(int j=0;j<48;j++)if(fscanf(f,"%d %d",&SG[i][j],&PW[i][j])!=2)return 1;for(int e=0;e<24;e++)if(fscanf(f,"%d %d %d",JA+e,JB+e,JD+e)!=3)return 1;
 long bad=0,n=0,zero=0;for(u64 t=1;t<=49;t++){u64 t2=t*t%P;u32 B[48][48];u64 tp[3]={1,t,t2};for(int i=0;i<48;i++)for(int j=0;j<48;j++)B[i][j]=SG[i][j]?(SG[i][j]>0?tp[PW[i][j]]:P-tp[PW[i][j]]):0;
  u64 w=(P+1-t2)%P;u64 U=w*w%P,one=(1+t2)%P,o4=pw_(one,4),o8=o4*o4%P,k0=(1+P*10-10*t2+t2*t2%P)%P;u64 U2=U*U%P,U3=U2*U%P,U4=U2*U2%P;
  for(u64 a=1;a<=9;a++)for(u64 b=1;b<=9;b++)for(u64 g=1;g<=9;g++){u64 z[3]={a,b,g},zi[3],x[3];u64 q4=pw_(4,P-2);for(int d=0;d<3;d++){zi[d]=pw_(z[d],P-2);x[d]=(2*P+2-z[d]-zi[d])%P*q4%P;}
   u32 A[48][48];for(int i=0;i<48;i++)for(int j=0;j<48;j++)A[i][j]=B[i][j];
   for(int e=0;e<24;e++){u64 ph=JD[e]<0?1:z[JD[e]],pi=JD[e]<0?1:zi[JD[e]];A[JA[e]][JB[e]]=(A[JA[e]][JB[e]]+ph)%P;A[JB[e]][JA[e]]=(A[JB[e]][JA[e]]+P-pi)%P;}
   u64 e1=(x[0]+x[1]+x[2])%P,e2=(x[0]*x[1]%P+x[1]*x[2]%P+x[2]*x[0]%P)%P,e3=x[0]*x[1]%P*x[2]%P;
   u64 Q=o8*(k0*k0%P)%P;Q=(Q+8*t2%P*o4%P*((U+8*t2)%P)%P*U2%P*e1)%P;u64 t4=t2*t2%P;Q=(Q+16*t4%P*U4%P*(e1*e1%P))%P;Q=(Q+(P-64*t4%P*U4%P*e2%P))%P;Q=(Q+(P-256*t4%P*t2%P*U3%P*e3%P))%P;
   u64 D=det(A);n++;if(D!=Q*Q%P)bad++;if(!D)zero++;}}
 printf("p=%llu places %ld different %ld zeros %ld\n",(unsigned long long)P,n,bad,zero);return bad!=0;}
