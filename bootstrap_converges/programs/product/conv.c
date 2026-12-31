
#include <quadmath.h>
void toQ(int n,const double*h,const double*l,__float128*o){for(int i=0;i<n;i++)o[i]=(__float128)h[i]+l[i];}
void frQ(int n,const __float128*q,double*h,double*l){for(int i=0;i<n;i++){h[i]=(double)q[i];l[i]=(double)(q[i]-h[i]);}}
