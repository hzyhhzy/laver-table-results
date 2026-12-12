// Small height exact prefix traversal. Compile for x86-64 AVX2/BMI2.
// All source and mask positions use the same (zero based) bit numbering as iblp.py.
#include <bit>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <algorithm>
#include <immintrin.h>
#include <thread>
#include <vector>
#include <chrono>
#include <mutex>
using namespace std;
using U=uint64_t;
static inline U b(int i){return U(1)<<i;}
static inline U lt(int i){return b(i)-1;}
static inline int lo(U x){return countr_zero(x);}
static inline int hi(U x){return 63-countl_zero(x);}
static inline int kth(U x,int i){return lo(_pdep_u64(b(i),x));}
static inline U pop(U &x){U y=x&-x;x-=y;return y;}
struct Row{
 U x,m;
 int l;
 int q(int r)const{return hi(x^b(r));}
 int p()const{return kth(x,popcount(x)-l-1);}
 int a() const{return lo(x);}
 int e() const{return kth(x,popcount(x)-l);}
};
struct Stats{
 U total=0,term=0,marks=0,native=0,roots[7]{},by[32]{};
 int deep=0;
 void merge(const Stats &s){
  total+=s.total;term+=s.term;marks+=s.marks;native+=s.native;deep=max(deep,s.deep);
  for(int i=0;i<=6;++i)roots[i]+=s.roots[i];
  for(int i=0;i<32;++i)by[i]+=s.by[i];
 }
};
static mutex mu;
struct Job{
 int H=0,split=0,jobs=1,id=0,start=6,depth=0;
 U tick=0;
 bool strong=false;
 Stats s;
 Row row[64]{},tmp[64]{};
 U rec[64]{};
 int path[8192]{};
 void init(){
  row[1]={3,0,1};row[2]={7,0,1};row[3]={15,0,2};
  row[4]={28,0,1};row[5]={60,0,2};row[6]={112,0,1};
 }
 [[noreturn]] void alarm(int n,const char *what){
  lock_guard<mutex> l(mu);
  printf("ALERT %s n=%d start=%d gain=",what,n,start);
  for(int i=0;i<depth;++i)printf("%s%d",i?",":"",path[i]);
  puts("");for(int i=1;i<=n;i++) printf("%d %llx %llx %d\n",i,row[i].x,row[i].m,row[i].l);
  fflush(stdout);exit(2);
 }
 static U remap(U x,Row c,int p,int d){
  return (x&lt(c.a()))|((x&~lt(p))<<d)|_pdep_u64(_pext_u64(x&lt(p),c.x)<<c.l,c.x);
 }
 // The control after a raw block is the image of the old control.
 Row copy(Row u,Row c,int p,int d,const Row *a){
  Row v{remap(u.x,c,p,d),0,u.l};
  if(!u.m)return v;
  U marks=u.m;
  while(marks){
   U mb=pop(marks);
   int i=popcount(u.x&(mb-1));
   if(i<u.l)continue;
   int h=kth(u.x,i-u.l),x=lo(mb),t=x,first=x;
   while(x>h){t=x;x=a[x].p();if(first>=p)first=x;}
   if(x!=h)continue;
   U dest=remap(mb,c,p,d);
   if(t>=p||first<c.a()||((remap(b(first),c,p,d)&c.m)&&kth(v.x,i-u.l)<=c.a()))v.m|=dest;
  }
  return v;
 }
 void mark(Row &v,int n){
  U mask=v.m;
  while(mask){
   U mb=pop(mask);
   int i=popcount(v.x&(mb-1));
   if(i<v.l)continue;
   int h=kth(v.x,i-v.l),x=lo(mb),t=x;
   while(x>h){t=x;x=row[x].p();if(x>h&&!(row[t].x&b(x+1)))break;}
   if(x!=h||t<n||!rec[t])continue;
   U add=rec[t],right=lt(popcount(add))<<(lo(mb)+1);
   v.x|=add|right;v.m=(v.m&~add)|right;v.l+=popcount(add);++s.marks;
  }
 }
 int native(Row u,int r){
  rec[r]=0;int k=popcount(u.x);
  if(k>2*u.l||u.l==1){row[r]=u;return 1;}
  int p=u.p(),e=u.e();U z=0;
  for(int v=row[e].q(e);v>p;v=row[v].q(v))z|=b(v);
  if(!z){row[r]=u;return 1;}
  rec[r]=z;++s.native;
  int w=popcount(z);
  bool mid=k==2*u.l;
  U base=u.x,stars=u.m&~z;
  if(!mid){base&=~b(e);stars&=~b(e);}
  U left=0;
  for(int j=0;j<w&&r+j<=H;++j){
   left|=pop(z);
   row[r+j]={base|left|(lt(j+1)<<r),stars|(lt(j)<<r),u.l+j+mid};
  }
  if(r+w<=H)row[r+w]={u.x|left|(lt(w+1)<<r),(u.m&~left)|(lt(w)<<r),u.l+w};
  return w+1;
 }
 void fill(int n,Row c,int p){
  int d=n-p;
  // In the raw copy filter all positions below n use the original prefix.
  for(int i=1;i<n;++i)tmp[i]=row[i];
  for(int i=n;i<=H;++i){
   if(i>n&&i==p+2*d){c=copy(c,c,p,d,tmp);p+=d;}
   tmp[i]=copy(tmp[i-d],c,p,d,tmp);
  }
  U slots=lt(n);
  for(int r=n,i=n;r<=H;++i){
   slots|=b(r);
   Row v{_pdep_u64(tmp[i].x,slots),_pdep_u64(tmp[i].m,slots),tmp[i].l};
   if(v.m)mark(v,n);
   r+=native(v,r);
  }
 }
 // The first row of the stream. Any trace used here lives wholly in the old prefix.
 Row single(int n,Row c,int p){
  Row u=row[p];
  Row v=copy(u,c,p,n-p,row);
  if(v.l>1&&popcount(v.x)<=2*v.l){
   int P=v.p(),e=v.e(),y=e;
   for(int q=row[y].q(y);q>P;q=row[y].q(y))y=q;
   if(y!=e){
    if(popcount(v.x)==2*v.l)++v.l;
    else {v.x^=b(e);v.m&=~b(e);}
    v.x|=b(y);v.m&=~b(y);
   }
  }
  return v;
 }
 void extra(int n,Row c,int p){
  if((c.m&~c.x)||hi(c.x)!=n||c.l<1||popcount(c.x)<=c.l)alarm(n,"row");
  int q=c.q(n);
  U chain=1;
  for(int x=q;x;x=row[x].q(x))chain|=b(x);
  if(c.x&~(chain|b(n)))alarm(n,"off-q");
  if((chain&(lt(p)&~lt(c.a())))&~c.x)alarm(n,"D");
  if(c.l>1&&row[c.e()].q(c.e())!=p)alarm(n,"E");
  if(n>=2&&q<row[n-1].q(n-1)){
   int v=n-1;
   while(v>q)v=row[v].q(v);
   if(v!=q)alarm(n,"preorder");
  }
  U z=c.m;while(z){
   U h=pop(z);int i=popcount(c.x&(h-1));
   if(i<c.l)alarm(n,"left-star");
   int x=lo(h),y=kth(c.x,i-c.l);
   while(x>y)x=row[x].p();
   if(x!=y)alarm(n,"trace");
  }
 }
 void walk(int n){
  const int d0=depth;
  const Row old=row[n];
  for(;;){
   Row c=row[n];
   int p=c.p();
   bool count=(n>=split||!id);
   if(count){++s.total;++s.roots[start];++s.by[n];s.deep=max(s.deep,depth);}
   if(!p){
    if(c.x!=(b(n)|1))alarm(n,"non-successor p0");
    if(count)++s.term;
    break;
   }
   U hole=lt(p)&~lt(c.a())&~c.x;
   if(hole)for(int i=p;i<n;++i)if(row[i].x&hole)alarm(n,"BAD");
   if(strong)extra(n,c,p);
   if(n==H)row[n]=single(n,c,p);
   else{
    Row check{};
    if(strong)check=single(n,c,p);
    fill(n,c,p);
    if(strong&&(check.x!=row[n].x||check.m!=row[n].m||check.l!=row[n].l))alarm(n,"bottom");
    for(int i=H;i>n;--i){
     if(n<split&&i>=split&&tick++%jobs!=id)continue;
     path[depth++]=i-n;
     walk(i);--depth;
    }
   }
   if(depth>=8190)alarm(n,"depth");
   path[depth++]=0;
  }
  row[n]=old;depth=d0;
 }
 void run(int h,int loRoot,int cut,int cnt,int k,int audit){
  init();H=h;split=cut;jobs=cnt;id=k;strong=audit;
  for(start=6;start>=loRoot;--start){if(!start){if(!id){++s.total;++s.by[0];++s.roots[0];++s.term;}break;}walk(start);}
 }
};
int main(int argc,char **argv){
 if(argc<6){puts("exact H workers smallestRoot splitHeight audit");return 1;}
 int h=atoi(argv[1]),w=atoi(argv[2]),a=atoi(argv[3]),cut=atoi(argv[4]),audit=atoi(argv[5]);
 if(h<6||h>30||a<0||a>6||cut<7||cut>h+1||w<1||w>12)return 1;
 auto t=chrono::steady_clock::now();
 Stats sum;vector<thread> jobs;
 auto work=[&](int k){
  Job j;j.run(h,a,cut,w,k,audit);
  lock_guard<mutex> l(mu);sum.merge(j.s);
  printf("worker %d nodes %llu split %llu elapsed %.2f\n",k,j.s.total,j.tick,chrono::duration<double>(chrono::steady_clock::now()-t).count());fflush(stdout);
 };
 for(int i=1;i<w;i++)jobs.emplace_back(work,i);
 work(0);for(auto &j:jobs)j.join();
 printf("H=%d workers=%d minRoot=%d split=%d audit=%d total=%llu terminal=%llu depth=%d mark=%llu native=%llu elapsed=%.4f\n",h,w,a,cut,audit,sum.total,sum.term,sum.deep,sum.marks,sum.native,chrono::duration<double>(chrono::steady_clock::now()-t).count());
 for(int k=6;k>=a;--k)printf("start=%d total=%llu\n",k,sum.roots[k]);
 for(int k=0;k<=h;++k)printf("h=%d total=%llu\n",k,sum.by[k]);
}
