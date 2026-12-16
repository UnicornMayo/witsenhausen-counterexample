// Independent integer sweep of every admissible edge. No interval pruning
// or grouped labels. Build with clang++ -std=c++17 -O3 shortest.cpp -o shortest
// then python3 path_data.py | ./shortest. Assertions must be enabled.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <iostream>
using namespace std;
using I=long long;
using W=__int128;
constexpr I S=2000000000, C=680000000, H=960000000, INF=6000000000000000000LL;
I hats[1601],mass[38][481],local[38][865],rate[160][65][2],cdf_[3842];
I wt(int i){return abs(i)<=1600?hats[abs(i)]:0;}
int mark(int n){return n<25?n:min(68,22+4*(n-25));}
int radius(int n){
    int j=mark(n+(n!=24 && n!=37));
    return n<25?min(1800,max(1524,1960-30*j)):1644-5*j;
}
struct Arm{
    int price[321];
    I discount[321], wing;
    void calc(int i,int n,int dir){
        int r=radius(n),tau=max(-224,min(224,i));
        wing=0;
        for(int j=0;j<=400;++j){
            I m=wt(i*4+j*dir);
            I p=H;
            if(j<=320){
                if(n<25) p=min(p,j*j*(S/160000)+n*(S/200)-local[n][abs(2*j*dir+tau)]);
                else p=min(p,local[n][j]);
                price[j]=int(p);
                discount[j]=(j?discount[j-1]+m*(H-p):0);
                if(j>15)assert(price[j]>=price[j-1]);
                if(j<=15)assert(p<S*32/100);
                if(j>=269)assert(p>S*32/100);
            }
            I b=max(0,2*r-9*j);
            if(j)wing+=m*(C-min(p,C+S*b*b/(25*720*720)));
        }
        assert(price[320]==H);
    }
};
struct Vertex{Arm left,right; I w,fee,pref;};
Vertex g[961][38];
I binary(int k,int n,int m,I x,I y,I upper){
    I val=0;
    // accumulate nonnegative terms from the center toward both sides
    for(int h=0;h<65 && val<upper;h++){
        int r=32+(h%2?-1:1)*((h+1)/2);
        I u=x*rate[k][r][n>=25],v=y*rate[k][64-r][m>=25];
        val+=I((W(u)*v)/(u+v));
    }
    return val;
}
int main(){
#ifdef NDEBUG
#error assertions required
#endif
    for(I &x:hats){cin>>x;assert(x>=0);}
    for(auto &r:mass)for(I &x:r){cin>>x;assert(x>0&&x<=1100000000);}
    for(int n=0;n<38;n++)for(int j=0;j<(n<25?865:321);j++)cin>>local[n][j];
    for(int k=72;k<=159;k++)for(auto &r:rate[k])for(I &x:r){cin>>x;assert(x>0&&x<=4150000000);}
    assert(cin.good());
    for(int j=-1920;j<=1920;j++)cdf_[j+1921]=cdf_[j+1920]+wt(j);
    I total=cdf_[3841],empty=total*C,delta=(S-total)*(S/100)+S*S/40000+S*S/640000;
    I bad=INF,span=empty,far=INF,best=empty;
    I target[4]={INF,INF,INF,INF};
    long long count=0;
    for(int j=-480;j<=480;++j){
        auto &J=g[j+480];
        for(int m=0;m<38;m++){
            auto &v=J[m];
            v.w=mass[m][abs(j)];
            v.left.calc(j,m,-1);
            v.right.calc(j,m,1);
            I cov=0;
            for(int u:{m-1,m+1})if(u>=0&&u<38&&(u>=25)==(m>=25))
                cov=max(cov,abs(v.w-mass[u][abs(j)])*abs(mark(m)-mark(u))*(S/800));
            v.fee=wt(4*j)*v.left.price[0]-v.w*mark(m)*(S/200)-cov;
            v.pref=C*cdf_[1920+j*4]-v.left.wing;
        }
        for(int k=72;k<=j+480;k++){
            int i=j-k;
            auto &I0=g[i+480];
            I M=cdf_[1920+j*4]-cdf_[1921+i*4];
            bool test=j>0 && i<=150;
            int t=!test?-1:(i<=95?(k<=126?0:k==127?1:-1):(k<=123?2:k==124?3:-1));
            bool distanceFail=k<(i<=120?123:117)||k>(i<=0?137:i<=120?143:150);
            for(int n=(k<84?25:0);n<38;n++){
                auto &u=I0[n];
                for(int m=(k<84?25:0);m<38;m++){
                    ++count;
                    auto &v=J[m];
                    bool fail=test&&(distanceFail||(i<=0&&n>=25)||m>(i<=95?24:i<=120?25:27));
                    I f=u.pref;
                    if(k>=200 || 18*(k+1)>radius(n)+radius(m)+200)
                        f+=C*M-u.right.wing-v.left.wing;
                    else if(k>=160)
                        f+=H*M-u.right.discount[320]-v.left.discount[320];
                    else {
                        int left=max(15,4*k-320),right=4*k-left;
                        while(right>left+1){
                            int h=(left+right)/2;
                            if(u.right.price[h]<v.left.price[4*k-h])left=h;
                            else right=h;
                        }
                        f+=H*M-u.right.discount[left]-v.left.discount[4*k-right];
                    }
                    I tail=test?g[480-j][m].pref:0,cut=v.pref;
                    if(fail)cut=max(cut,(k>=200?far:bad)-tail);
                    if(t>=0)cut=max(cut,target[t]-tail);
                    if(f>=cut)continue;
                    if(k<160)f+=binary(k,n,m,u.w,v.w,cut-f);
                    v.pref=min(v.pref,f);
                    if(fail){I &r=k>=200?far:bad;r=min(r,f+tail);}
                    if(t>=0)target[t]=min(target[t],f+tail);
                }
            }
        }
        for(auto &v:J){
            v.pref+=v.fee;
            I val=v.pref+C*(total-cdf_[1921+j*4])-v.right.wing;
            best=min(best,val);
            if(j<=150)span=min(span,val);
        }
    }
    cout<<"Edges "<<count<<" (including gaps >= 200)\n";
    cout<<"Net units at scale 4e18, all, span, long failure, short failure\n";
    cout<<best-delta<<" "<<span-delta<<" "<<far-delta<<" "<<bad-delta<<"\n";
    cout<<"Net minima through short gaps in S3.3 order\n";
    for(I x:target)cout<<x-delta<<" ";
    cout<<endl;
    assert(best-delta==666133533718879534LL);
    assert(min({span,bad,far})-delta==668136159851715674LL);
    I required[]={167030,166900,166934,166850};
    for(int p=0;p<4;p++)assert(target[p]-delta>=required[p]*(S*S/1000000));
}
