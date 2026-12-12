// All finite labelled words satisfying Axioms, including nonstandard words.
#include "axiom.hpp"
struct Universe{
 int H,blocks,level,minimal,mode;
 Loom g;Axioms ax;
 vector<Line>&R;
 U tested=0,probes=0,emitted=0,overflow=0,maxout=0;
 U by[40]{},valid[40]{},tryh[40]{},count[8]{};
 U masks=0,joins=0,roots=0,cuts=0;
 vector<vector<int>> spine;
 vector<Line> save;
 Universe(int h,int d,int f,int m):H(h),blocks(d),level(f),minimal(m),g(4000),ax(g),R(g.R),spine(h+2),save(h+2){}
 void test(int n){
  auto &u=R[n];++by[n];++count[u.dna];
  if(!u.p)return;
  ++valid[n];
  if(!blocks||n<level)return;
  ++probes;
  auto &stored=save[n];stored=u;
  int h=g.emit(n,g.B,blocks);
  emitted+=h-n+1;maxout=max(maxout,(U)h);
  if(h==g.B)++overflow;
  for(int i=minimal==2?h:n;i<=h;i++){
   if(minimal==1&&i>n&&i<h&&R[i].D!=R[i].L)continue;
   if(auto e=ax.check(i)){
    string after=g.dump(i);u=stored;
    cout<<"ALERT n="<<n<<" out="<<i<<" "<<e.message()<<endl<<g.dump(n)<<endl<<after<<endl;
    exit(3);
   }
   ++cuts;
  }
  u=stored;g.now=n;
 }
 void choice(int r,int k,int l){
  auto &u=R[r];u.set(l,k);++tested;++tryh[r];
  if(ax.check(r))return;
  test(r);
  if(r<H)search(r);
 }
 void shortrow(int r,int a,int d){
  auto &u=R[r];auto &S=spine[r];int n=int(S.size());
  int options=n-(a+d+1);
  U limit=U(1)<<options;
  for(U bits=(U(1)<<(d-1))-1;bits<limit;){
   u.v.clear();
   for(int j=a;j<=a+d;++j)u.v.push_back(2*S[j]);
   U live=bits;
   while(live){int j=countr_zero(live);live&=live-1;u.v.push_back(2*S[a+d+1+j]);}
   u.v.push_back(2*r);
   for(int mask=0;mask<(1<<(d-2));++mask){
    for(int j=0;j<d-2;++j){auto &v=u.v[d+2+j];v=(v&~1)|((mask>>j)&1);}
    masks+=mask!=0;
    choice(r,3,d+1);choice(r,5,d+1);
   }
   U b=bits&-bits,z=bits+b;bits=z|(((bits^z)>>2)/b);
  }
 }
 void search(int n){
  int r=n+1;auto &S=spine[r];auto &u=R[r];
  S.clear();for(int i=n;i;i=R[i].q)S.push_back(i);S.push_back(0);reverse(S.begin(),S.end());
  int m=S.size();
  for(int i=0;i<m;++i){
   u.v={2*S[i],2*r};choice(r,1,1);
   if(i+1<m){
    u.v={2*S[i],2*S[i+1],2*r};choice(r,2,1);choice(r,4,1);
   }
   if(i+2<m){
    u.v={2*S[i],2*S[i+1],2*S[i+2],2*r};choice(r,3,2);choice(r,5,2);
   }
   for(int d=2;i+2*d<=m;++d)shortrow(r,i,d);
  }
  if(n&&R[n].L>R[n].D){
   u.v=R[n].v;u.v.back()|=1;u.v.push_back(2*r);
   ++joins;choice(r,R[n].dna,R[n].L);
  }
 }
 void stats(double seconds){
  for(int i=1;i<=H;++i)cout<<"h="<<i<<" words="<<by[i]<<" nonterminal="<<valid[i]<<" candidates="<<tryh[i]<<endl;
  cout<<"checks="<<tested<<" probes="<<probes<<" emitted="<<emitted<<" outputs="<<cuts<<" max="<<maxout<<" truncated="<<overflow
      <<" extraMark="<<g.len.events<<" native="<<g.len.native<<" lows="<<g.len.lows<<" mixed="<<g.len.mixed<<" seconds="<<seconds<<endl;
 }
};
int main(int argc,char**argv){
 if(argc!=5){cerr<<"usage: universe H blocks firstHeight mode (use 0 for all cuts)"<<endl;return 1;}
 int h=atoi(argv[1]),d=atoi(argv[2]),level=atoi(argv[3]),mode=atoi(argv[4]);
 if(h<1||h>24||d<0||d>100||mode<0||mode>2)return 1;
 auto st=chrono::steady_clock::now();
 Universe u(h,d,level,mode);
 u.search(0);u.stats(chrono::duration<double>(chrono::steady_clock::now()-st).count());
}
