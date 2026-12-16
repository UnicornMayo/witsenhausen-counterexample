// Minimize the price of a violating path by cutting it at zero.
// The right piece uses the same table of prefixes as the left.
#include <algorithm>
#include <cassert>
#include <cmath>
#include <iostream>
#include <cstdint>
using namespace std;
using T = int64_t;
using H = __int128;
constexpr T sc=1000000000, Q=640000000, lo=217600000, hi=307200000, inf=2000000000000000000LL;
constexpr int first=480, last=960, N=32;
T hats[1601],den[1601],W[N][481],loss[17][433],tar[181][2],pay[181][73];
constexpr int mark[]={0,1,2,3,4,5,6,7,8,9,10,11,12,14,16,20,24,22,26,30,34,40,44,48,52,54,56,58,60,62,64,68};
constexpr int alpha[]={3624,3580,3528,3466,3347,3200,3050,2770,2460,2200,1980,1780,1070,1070,1070};
// An edge loses six steps of permitted spacing per level at either end.
int level(int n){return (n>16)+(n>20);}
bool high_cap(int d,int n,int m){
    return d+6*(level(n)+level(m))<180;
}
T mass(int x){return abs(x)<=1600?hats[abs(x)]:0;}
struct Arm{
    T v[321],save[321],discount;
    T at(int h)const{return h>320?hi:v[h];}
    T sum(int h)const{return save[min(320,h)];}
};
struct Site{Arm l,r; T fee,wt,big,slope,any,bad;};
Site site[481][N];
T sumH[961],bg,charge;
T add(T v,T c){return v==inf?inf:v+c;}
void init(){
    for(auto &p:hats)cin>>p;
    for(auto &p:den)cin>>p;
    for(auto &row:W)for(auto &p:row)cin>>p;
    for(auto &row:loss)for(auto &p:row)cin>>p;
    for(int d=71;d<=180;d++){
        cin>>tar[d][0]>>tar[d][1];for(auto &p:pay[d])cin>>p;
        assert(is_sorted(pay[d],pay[d]+73));
    }
    assert(cin);
    T total=0;
    for(int i=-first;i<=first;i++){
        sumH[i+first]=total;
        for(int r=0;r<4;r++)total+=mass(4*i+r);
    }
    assert(total==1562399401);
    bg=lo*total;
    charge=(1562500000-total)*(Q/200)+sc*sc/40000+sc*sc/640000;
    for(int i=-first;i<=0;++i)for(int n=0;n<N;n++){
        Site &s=site[i+first][n];
        int a=n-(n!=0&&n!=17),b=n+(n!=16&&n!=31);
        // Radius in hundredths. The upper incident mark is in units of 1/200.
        int radius=n<=16?clamp(610-14*mark[b],423,480):400;
        int x=abs(i);
        s.big=s.wt=W[n][x];s.slope=0;
        T cov=0;
        for(int m=a;m<=b;m++)cov=max(cov,abs(W[m][x]-s.wt)*abs(mark[n]-mark[m])*(sc/800));
        for(int u=max(x-1,0);u<=min(first,x+1);u++){
            T w=W[n][u],z=min(s.wt,w);
            s.big=max(s.big,w);
            s.slope=max(s.slope,(abs(s.wt-w)*20000+z-1)/z);
        }
        for(int dir:{1,-1}){
            Arm& d=dir>0?s.r:s.l;
            int tilt=((i*dir>0)-(i*dir<0))*min(112,(x+1)/2);
            d.discount=d.save[0]=0;
            for(int t=0;t<=320;t++){
                T price=min(62,mark[n])*(Q/200)+T(t)*t*(n<17?4000:alpha[n-17]);
                if(n<17)price-=loss[n][abs(t+tilt)];
                if(t==0)s.fee=price*mass(4*i)-s.wt*mark[n]*(sc/200)-cov;
                d.v[t]=min(price,hi);
                if(t<=15)assert(price<32*Q/100);
                if(t>=269)assert(price>32*Q/100);
                if(t>15)assert(d.v[t]>=d.v[t-1]);
                if(t>=280)assert(price>=lo);
                if(t==320)assert(price>=hi);
                if(t){
                    d.save[t]=d.save[t-1]+(hi-d.v[t])*mass(4*i+dir*t);
                    d.discount+=max(T(0),lo-price)*mass(4*i+dir*t);
                }
            }
            for(int t=80;n<=20 && t<320;t++){
                int f=4+max(abs(4*i+dir*t),abs(4*i+dir*(t+1)));
                if(f>1600)continue;
                T siteprice=mark[a]*(Q/200);
                if(n>=17)siteprice+=T(alpha[b-17])*t*t;
                else{
                    T worst=0;
                    for(int m=a;m<=b;m++)worst=max(worst,loss[m][min(432,abs(t+tilt)+2)]);
                    siteprice+=T(4000)*t*t-worst;
                }
                T h=max(0,4*radius-5*t-5);
                d.discount-=den[f]*max(T(0),min({hi-lo,siteprice-lo,160*h*h}));
            }
        }
    }
}
// Minimum of the two side prices on the open interval, capped at the chosen level.
T interaction(int d,int n,int m,const Site &a,const Site &b,T h,bool center=false){
    T z;
    const Arm &left=center?b.r:b.l;
    if(!high_cap(d,n,m))z=lo*h-a.r.discount-left.discount;
    else{
        int l=15,r=4*d-15;
        while(r-l>1){
            int k=(l+r)/2;
            if(a.r.at(k)<=left.at(4*d-k))l=k;else r=k;
        }
        z=hi*h-a.r.sum(l)-left.sum(4*d-r);
    }
    T p=a.big*b.big,g=T(sqrtl((long double)p));
    while(g*g<p)g++;
    while((g-1)*(g-1)>=p)g--;
    z-=T((H(g)*(1000*tar[d][0]+max(a.slope,b.slope)*tar[d][1])+999)/1000);
    if(d==180)return z;
    T x=min(a.wt,b.wt),y=max(a.wt,b.wt);
    if(y>=512*x)return z+x*pay[d][72];
    // Locate the bracketing powers, then evaluate the whole chord as one rational.
    int k=0;T step=1;
    while((2*step)*x<=y){k+=8;step*=2;}
    T w=step*x;
    int f=int(8*(y-w)/w);
    k+=f;
    T rem=8*y-(8+f)*w;
    assert(0<=rem&&rem<w&&0<=k&&k<72);
    return z+T((H(w-rem)*pay[d][k]+H(rem)*pay[d][k+1])/step);
}
bool wrong(int i,int j,int label){
    if(i>150||j<0)return false;
    int d=j-i;
    return (i<=0?(d<128||d>137):i<=120?(d<123||d>143):(d<117||d>150))
       || label>(i<=95?16:i<=120?17:19);
}

int main(){
    init();
    T best=bg,fail=bg;
    T freeCost[481],marked[481];
    long long count=0;
    // Left pieces, including zero. any stores the unrestricted price.
    for(int j=-480;j<=0;j++){
        int J=j+480;
        T pre=sumH[J]*lo;
        for(auto &b:site[J]){
            b.any=pre-b.l.discount;
            b.bad=j>=-150?b.any:inf;
        }
        for(int i=-480;i<=j-71;i++){
            int I=i+480,d=j-i;
            T h=sumH[J]-sumH[I]-mass(4*i);
            if(d>180){
                bool cross=wrong(-j,-i,0);
                for(auto &b:site[J]){
                    T c=lo*h-b.l.discount;
                    b.bad=min(b.bad,add(cross?freeCost[I]:marked[I],c));
                    b.any=min(b.any,add(freeCost[I],c));
                }
                continue;
            }
            for(int n=0;n<N;n++)for(int m=0;m<N;m++){
                Site &a=site[I][n],&b=site[J][m];
                T c=interaction(d,n,m,a,b,h);
                bool lose=wrong(i,j,m)||wrong(-j,-i,n);
                b.bad=min(b.bad,add(lose?a.any:a.bad,c));
                b.any=min(b.any,add(a.any,c));
                count++;
            }
        }
        freeCost[J]=marked[J]=inf;
        for(auto &b:site[J]){
            b.any=add(b.any,b.fee);b.bad=add(b.bad,b.fee);
            freeCost[J]=min(freeCost[J],add(b.any,-b.r.discount));
            marked[J]=min(marked[J],add(b.bad,-b.r.discount));
        }
        T rest=bg-pre-lo*mass(4*j);
        best=min(best,freeCost[J]+rest);
        fail=min(fail,freeCost[J]+rest);
    }
    // Every path with vertices on both sides of zero has a gap [i,j]
    // through zero. Reflection allows i+j >= 0. Zero may be an endpoint.
    long long firstcount=count;
    for(int i=-480;i<=0;i++)for(int j=max(-i,i+71);j<=480;j++){
        int I=i+480,J=480-j,d=j-i;
        T h=sumH[480+j]-sumH[I]-mass(4*i);
        if(d>180){
            T all=lo*h+freeCost[I]+freeCost[J];
            best=min(best,all);
            fail=min(fail,all);
            continue;
        }
        for(int n=0;n<N;n++)for(int m=0;m<N;m++){
            Site &a=site[I][n],&b=site[J][m];
            // Use reflection for all fee and arm data.
            T c=interaction(d,n,m,a,b,h,true);
            T all=a.any+b.any+c;
            bool lose=wrong(i,j,m)||wrong(-j,-i,n);
            best=min(best, all);
            if(lose)fail=min(fail,all);
            else fail=min(fail,min(a.bad+b.any, a.any+b.bad)+c);
            count++;
        }
    }
    cout<<"short transitions "<<firstcount<<" + "<<count-firstcount<<" = "<<count<<" charge "<<charge<<"\n";
    cout<<"minimum "<<best-charge<<" least violation "<<fail-charge<<" in 1e-18\n";
    assert(count==47196160);
    assert(fail-charge==166934107857570737LL && best-charge==166454620607747342LL);
    assert(fail-charge>166934000000000000LL);
}
