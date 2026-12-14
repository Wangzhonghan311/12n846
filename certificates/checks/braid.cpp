// 12n_846 | Optional check using the KnotInfo braid, without PD or interpolation.
// Build with c++ -O2 -std=c++17 braid.cpp -o verify_braid
// Input braid_notation from https://knotinfo.org/homelinks/database_download.php
// No external libraries. This program checks finite field arithmetic only.
#include <cstdlib>
#include <cstdio>
#include <algorithm>
#include <array>
#include <cassert>
#include <vector>
using namespace std;
const int r=2803,q=701;
int mod(int n,int p=q){return (n%p+p)%p;}
int power(int a,int k){int u=1;for(;k;k>>=1,a=a*a%q)if(k&1)u=u*a%q;return u;}
struct F{
 int a,b;
 F(int a=0,int b=0):a(mod(a,r)),b(mod(b,r)){}
 F operator+(F y)const{return {a+y.a,b+y.b};}
 F operator-(F y)const{return {a-y.a,b-y.b};}
 F operator*(F y)const{return {a*y.a-b*y.b,a*y.b+b*y.a};}
 bool operator==(F y)const{return a==y.a&&b==y.b;}
 F pow(int k)const{F x=*this,y=1;for(;k;k>>=1,x=x*x)if(k&1)y=y*x;return y;}
 F inv()const{assert(!(*this==0));F u=F(a*a+b*b).pow(r-2);return F(a,-b)*u;}
};
// z + epsilon*d, with epsilon^2=0. Evaluation at t+epsilon gives the derivative.
struct D{
 F z,d;
 D(int a=0):z(a),d(0){}
 D(F z,F d=0):z(z),d(d){}
 D operator+(D y)const{return D(z+y.z,d+y.d);}
 D operator-(D y)const{return D(z-y.z,d-y.d);}
 D operator*(D y)const{return D(z*y.z,d*y.z+z*y.d);}
 D inv()const{F u=z.inv();return D(u,F(0)-d*u*u);}
};
F Z[q];
using Col=array<int,5>;
using Block=array<array<D,20>,5>;
D det(D m[20][20]){
 D ans=1;
 for(int k=0;k<20;k++){
  int i=k, j=k;
  // Pivot on a unit. If none remains, a block of size >=2 has zero determinant.
  for(;j<20;j++){for(i=k;i<20&&m[i][j].z==0;i++){}if(i<20)break;}
  if(j==20)return k==19?ans*m[k][k]:D(0);
  if(j!=k){for(int s=k;s<20;s++)swap(m[s][k],m[s][j]);ans=D(0)-ans;}
  if(i!=k){for(int s=k;s<20;s++)swap(m[i][s],m[k][s]);ans=D(0)-ans;}
  ans=ans*m[k][k];D iv=m[k][k].inv();
  for(int v=k+1;v<20;v++){
   if(m[v][k].z==0 && m[v][k].d==0)continue;
   D f=m[v][k]*iv;
   for(int w=k+1;w<20;w++)m[v][w]=m[v][w]-f*m[k][w];
  }
 }
 return ans;
}
D fox(int A,int B,F t){
 const int braid[]={-1,-2,3,-2,3,-2,1,1,-2,3,4,-3,-2,4};
 // Fixed colors of the braid action at deck eigenvalues 210 and 464.
 // First and last strand colors are normalized to 1 and 0 in each eigenspace.
 const int u[]={1,490,98,534,0},v[]={1,569,660,479,0};
 D T=D(t,1),Ti=T.inv();
 array<Col,5> C;
 array<Block,5> M{};
 for(int i=0;i<5;i++)for(int k=0;k<5;k++){
  C[i][k]=mod((A*u[i]%q)*power(210,k)+(B*v[i]%q)*power(464,k));
  if(i<4)M[i][k][5*i+k]=1;
 }
 auto init=C;
 // Propagate the colors and the Fox Jacobian through each Artin action.
 // Positive: (X,Y) -> (X Y X^-1, X). Negative: (X,Y) -> (Y, Y^-1 X Y).
 for(int s:braid){
  int i=abs(s)-1,j=i+1;Block tmp; Col h;
  auto &x=C[i],&y=C[j];auto &X=M[i],&Y=M[j];
  for(int k=0;k<5;k++){
   if(s>0){
    int l=(k+1)%5;h[k]=mod(x[k]+y[l]-x[l]);
    D g=(k==4?T:D(1)),e=D(Z[h[k]])*g,f=D(Z[x[k]])*g;
    for(int w=0;w<20;w++)tmp[k][w]=X[k][w]-e*X[l][w]+f*Y[l][w];
   }else{
    int l=(k+4)%5;h[k]=mod(y[k]+x[l]-y[l]);
    D e=D(Z[mod(-y[l])])*(k==0?Ti:D(1)),f=D(Z[mod(x[l]-y[l])]);
    for(int w=0;w<20;w++)tmp[k][w]=e*(X[l][w]-Y[l][w])+f*Y[k][w];
   }
  }
  if(s>0){y=x;x=h;Y=X;X=tmp;}else{x=y;y=h;X=Y;Y=tmp;}
 }
 assert(init==C);
 D H[20][20];
 for(int k=0;k<20;k++)for(int w=0;w<20;w++)H[k][w]=M[k/5][k%5][w]-D(int(k==w));
 return det(H);
}
int main(){
 F zz(488,726);Z[0]=1;for(int i=1;i<q;i++)Z[i]=Z[i-1]*zz;
 assert(zz.pow(q)==1 && !(zz==1) && zz.pow(r)==zz.inv());
 vector<F> unit;
 for(int a=0;a<r;a++){
  F w=F(1,a)*F(1,-a).inv();
  if(!(w==1))unit.push_back(w);
 }
 unit.push_back(F(-1));assert(unit.size()==r);
 for(auto t:unit)assert(t.pow(r+1)==1);
 bool seen_zero=false, seen_mixed=false;
 for(int b=0;b<=5;b++){
  int a=b?1:0;int simple=0;
  for(F t:unit){
   D z=fox(a,b,t);if(!(z.z==0))continue;
   printf("base %d %d, root (%d,%d), derivative (%d,%d) ",a,b,t.a,t.b,z.d.a,z.d.b);
   if(z.d==0){printf("multiple\n");continue;}
   simple++;
   int hits=0;
   for(int d=1;d<q;d++)for(int step=0;step<(b?1:2);step++){
    int x=step?0:d,y=b?mod(-b*power(d,q-2)):(step?d:0);
    D f=fox(x,y,t);
    if(f.z==0){if(hits<6)printf("collides (%d,%d) ",x,y);hits++;}
   }
   if(!hits && b==0)seen_zero=true;
   if(!hits && b==3 && !(fox(0,0,t).z==0))seen_mixed=true;
   printf("collisions %d/%d\n",hits,b?700:1400);
  }
  printf("(%d,%d) simple %d\n",a,b,simple);
 }
 if(!seen_zero || !seen_mixed)return 1;
 puts("Braid checks passed.");
 return 0;
}
