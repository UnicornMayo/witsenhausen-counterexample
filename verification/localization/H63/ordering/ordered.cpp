// Independent full-graph calculation from the supplied table.
// From the retained/ directory generate a table with
// python3 -B -c "import sys,runpy;sys.path.insert(0,'checks');open('ordered.dat','wb').write(runpy.run_path('checks/table.py')['raw'])"
// Compile with clang++ -std=c++17 -O3 ordered.cpp -o ordered and run ./ordered <ordered.dat.
// Uses both signs, all 961 grid positions, no midpoint split, and direct rational interpolation.
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <iostream>
using namespace std;
using I=long long;
using B=__int128;
constexpr I L=217600000,U=307200000,A=3200000,D=1000000000;
constexpr int M=1600,S=480;
constexpr I inf=3000000000000000000LL;
constexpr int mark[]={0,1,2,3,4,5,6,7,8,9,10,11,12,14,16,20,24,22,26,30,34,40,44,48,52,54,56,58,60,62,64,68};
constexpr int quad[]={3624,3580,3528,3466,3347,3200,3050,2770,2460,2200,1980,1780,1070,1070,1070};
I hat[M+1],pdf[M+1],wt[32][S+1],loss[17][433],pay[181][73],tar[181][2],cum[2*M+2];
I mass(int i){return abs(i)<=M?hat[abs(i)]:0;}
I before(int x){return cum[clamp(x+M,0,2*M+1)];}
I ceildiv(I n,I d){return (n+d-1)/d;}
struct arm{
  I low=0,high[321]{};
  int price[321]{};
  int at(int t)const{return t>320?int(U):price[t];}
  I save(int t)const{return high[min(t,320)];}
};
struct vertex{
  arm right,left;
  I w,wmax,rate,fee,all,bad;
  int level;
  void build(int i,int n){
    int m=abs(i),x=4*i;
    int a=max(n-1,n<=16?0:17),b=min(n+1,n<=16?16:31);
    w=wmax=wt[n][m];
    rate=0; level=(n>16)+(n>20);
    for(int z=max(0,m-1);z<=min(S,m+1);++z){
      I v=wt[n][z];
      assert(w>0&&v>0);
      wmax=max(v,wmax);
      rate=max(rate,ceildiv(20000*abs(v-w),min(v,w)));
    }
    int tilt=(i<0?-1:1)*min(112,(m+1)/2);
    int radius=n<=16?clamp(610-14*mark[b],423,480):400;
    for(int sg:{1,-1}){
      arm &e=sg==1?right:left;
      for(int t=0;t<=320;t++){
        I value=A*min(mark[n],62)+(n<=16?4000LL:quad[n-17])*t*t;
        if(n<=16)value-=loss[n][abs(sg*t+tilt)];
        e.price[t]=int(min(U,value));
        if(t>0){
          e.low+=mass(x+sg*t)*max(0LL,L-value);
          e.high[t]=e.high[t-1]+mass(x+sg*t)*max(0LL,U-value);
          if(t>15)assert(e.price[t]>=e.price[t-1]);
        }
      }
      if(n<=20)for(int t=80;t<320;t++){
        int idx=4+max(abs(x+sg*t),abs(x+sg*(t+1)));
        if(idx>M)continue;
        I base=A*mark[a]+(n>16?quad[b-17]:4000LL)*t*t;
        if(n<=16){
          I penalty=0;
          for(int k=a;k<=b;k++)penalty=max(penalty,loss[k][min(432,abs(sg*t+tilt)+2)]);
          base-=penalty;
        }
        I h=max(0,4*radius-5*(t+1));
        e.low-=pdf[idx]*max(0LL,min({base-L,U-L,160*h*h}));
      }
    }
    I covariance=0;
    for(int k:{a,b})covariance=max(covariance,abs(w-wt[k][m])*abs(mark[n]-mark[k])*(D/800));
    fee=mass(x)*left.price[0]-w*mark[n]*(D/200)-covariance;
  }
} v[961][32];
I knot(int j){return I(8+j%8)<<(j/8);}
I credit(const vertex& a,const vertex& b,int d){
  I x=min(a.w,b.w),y=8*max(a.w,b.w);
  I r=I(sqrt((double)(a.wmax*b.wmax)));
  while(r*r<a.wmax*b.wmax)r++;
  while((r-1)*(r-1)>=a.wmax*b.wmax)r--;
  I debit=I((B(r)*(1000*tar[d][0]+max(a.rate,b.rate)*tar[d][1])+999)/1000);
  if(d==180)return -debit;
  if(y>=knot(72)*x)return x*pay[d][72]-debit;
  int l=0,h=72;
  while(l+1<h){int j=(l+h)/2;if(knot(j)*x<=y)l=j;else h=j;}
  B val=B(knot(h)*x-y)*pay[d][l]+B(y-knot(l)*x)*pay[d][h];
  return I(val/(knot(h)-knot(l)))-debit;
}
I edge(const vertex& a,const vertex& b,int d,I m){
  I low=L*m-a.right.low-b.left.low;
  if(d>180)return low;
  I c=credit(a,b,d);
  if(d>=180-6*(a.level+b.level))return low+c;
  int k=0,h=4*d;
  while(k+1<h){
    int t=(k+h)/2;
    if(a.right.at(t)<b.left.at(4*d-t))k=t;else h=t;
  }
  assert(k>=15&&h<=4*d-15);
  return U*m-a.right.save(k)-b.left.save(4*d-h)+c;
}
// A single test on a directed gap, then its opposite orientation.
bool accepts(int left,int right,int outer){
  if(left>150||right<0)return true;
  int d=right-left;
  if(outer>(left<=95?16:left<=120?17:19))return false;
  if(left<=0)return 128<=d&&d<=137;
  if(left<=120)return 123<=d&&d<=143;
  return 117<=d&&d<=150;
}
int main(){
  for(auto&x:hat)cin>>x;
  for(auto&x:pdf)cin>>x;
  for(auto&row:wt)for(auto&x:row)cin>>x;
  for(auto&row:loss)for(auto&x:row)cin>>x;
  for(int d=71;d<=180;d++){
    for(auto&x:tar[d])cin>>x;
    for(auto&x:pay[d])cin>>x;
  }
  assert(cin);
  for(int x=-M;x<=M;x++)cum[x+M+1]=cum[x+M]+mass(x);
  I total=before(M+1),best=L*total,fail=best,edges=0;
  I debit=I(1562500000-total)*A+D*D/40000+D*D/640000;
  for(int j=-S;j<=S;j++){
    for(int m=0;m<32;m++){
      auto& b=v[j+S][m];
      b.build(j,m);
      b.all=before(4*j)*L-b.left.low;
      b.bad=j>=-150?b.all:inf;
    }
    for(int i=-S;i<=j-71;i++){
      I interior=before(4*j)-before(4*i+1);
      for(int n=0;n<32;n++)for(int m=0;m<32;m++){
        auto& a=v[i+S][n];auto& b=v[j+S][m];
        I e=edge(a,b,j-i,interior);
        bool passes=accepts(i,j,m)&&accepts(-j,-i,n);
        b.all=min(b.all,a.all+e);
        I from=passes?a.bad:a.all;
        if(from!=inf)b.bad=min(b.bad,from+e);
        edges++;
      }
    }
    for(auto &b:v[j+S]){
      b.all+=b.fee;
      if(b.bad!=inf)b.bad+=b.fee;
      I tail=(total-before(4*j+1))*L-b.right.low;
      best=min(best,b.all+tail);
      fail=min(fail,(j<=150?b.all:b.bad)+tail);
    }
  }
  assert(edges==406010880 && best-debit==166454620607747342LL && fail-debit==166934107857570737LL);
  cout<<"All directed edges "<<edges<<"\n";
  cout<<"Allowance "<<debit<<"\n";
  cout<<"Minimum and least violation in 1e-18: "<<best-debit<<" "<<fail-debit<<"\n";
}
