// Contiguous integer rows. No star data; only for ordinary inputs.
// The Python replay checks all steps including the original marks.
#ifdef NDEBUG
#error Assertions must be enabled for this checker
#endif
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cstring>
#include <cassert>
#include <algorithm>
#include <vector>
#include <string>
#include <chrono>
using namespace std;
using V=unsigned short;
constexpr int M=96, MAXPATH=4096;
struct Row{
 int a=0,p=0,e=0,q=0,d=0,l=0;
 V s[2*M];
 bool gap=false;
 bool active=false;
 int at(int i)const{return s[l+i];}
 void init(){
    a=s[0];p=s[d-1];e=s[d];q=s[l+d-2];gap=false;
 }
};
using Ptr=const Row*;
struct Tree{
 Ptr t[M];
 Ptr operator[](int i)const{return t[i];}
};
int threshold, bound, zeros, extra, paths[MAXPATH], depthCap, suffix, mode;
int maxDepth=0;
long long visited[M], countLeaf, copied, backEdges, jumps, eventHits, branches;
int prefixN,sols=0;
Row initRows[M], rows[MAXPATH][M], temp[M], singleton[2];
Tree seed;
int degree(const Tree &p,const Row &r,int n, bool inspect=true){
 if(r.d<3||!r.gap)return 1;
 int P=r.p; bool repeated=false,any=false,back=false;
 V index[M],base[M];
 int k=0;
 for(int i=1;i<r.d-1;i++){
    if(p[r.at(i)]->q!=r.at(i-1))index[k++]=i;
 }
 if(k==0)return 1;

 // target source vertex -> slot; all indices < n
 int to[M]; fill(to,to+n,-1);
 for(int i=0;i<k;i++)to[r.s[index[i]]]=i;
 int req[M]={};
 V adj[M][M]; int len[M]={};
 for(int j=0;j<k;j++){
    int i=index[j],lo=r.at(i-1),y=r.s[i],cnt=0;
    for(int w=r.at(i);w!=lo;w=p[w]->q){
        assert(w>lo);
        int x=w;
        while(x>P&&p[x]->d>2)x=p[x]->p;
        if(x==y){++cnt;continue;}
        if(x>P||to[x]<0)continue;
        if(x<y)back=true;
        int v=to[x];
        ++req[v];adj[j][len[j]++]=v;any=true;
    }
    assert(cnt>0);
    if(cnt>1)repeated=true;
 }
 if(inspect&&back)backEdges++;
 if(repeated)return 99;
 if(!any)return 2;
 if(inspect)jumps++;
 int q[M],a=0,b=0;
 for(int j=0;j<k;j++)if(!req[j])q[b++]=j;
 while(a<b){
   int j=q[a++];for(int v=0;v<len[j];v++)if(!--req[adj[j][v]])q[b++]=adj[j][v];
 }
 if(a<k)return 99;
 return 3;
}
void report(const char*msg,int level,int n){
 printf("%s %d %d",msg,prefixN,n);if(level>64&&msg[0]=='I'){puts(" ...");return;}
 for(int i=0;i<level;i++)printf(" %d",paths[i]);
 putchar('\n');fflush(stdout);
}
template<class Visit>
bool generate(const Tree &old,int n,Tree &p,Row *save,int end,Visit visit){
 Ptr C=old[n]; if(!C->p)return false;
 int f[M],width[M],P=C->p;for(int i=0;i<P;i++){f[i]=i;width[i]=0;}
 int N=n;
 while(true){
    for(int i=0;i<C->d-1;i++){
        int v=C->s[i],w=C->at(i);
        f[v]=N==n?w:f[w];
        width[v]=0;
        if(!v)continue;
        int z=f[v],u=f[old[v]->q];
        while((z=p[z]->q)>u)++width[v];
        assert(z==u);
    }
    for(int r=P;r<n;r++){
        const Row &x=*old[r];
        f[r]=N;
        int D=x.d,L=x.l;
        Row &b=save[N];
        p.t[N]=&b;
        b.gap=false;width[r]=0;
        if(L==1){
            b.d=D;b.l=1;
            for(int j=0;j<=D;j++)b.s[j]=f[x.s[j]];
            b.init();
            if(visit(N)||N==end)return true;
            N++;continue;
        }
        if(D>=3)width[r]=width[x.p];
        int h=width[x.e];
        V path[M],H[M];
        int v=f[x.e];path[h+1]=v;
        for(int i=h;i>=1;i--)path[i]=v=p[v]->q;
        path[0]=f[x.p];assert(p[v]->q==path[0]);
        int k=1;
        b.s[0]=f[x.a];H[0]=f[x.at(0)];
        for(int i=1;i<D;i++){
            int y=x.s[i],g=width[y],z=f[y];
            b.s[k+g]=z;H[k+g]=f[x.at(i)];
            for(int j=g;j>0;j--){
                b.s[k+j-1]=z=p[z]->q;
                H[k+j-1]=H[k-1]+j;
            }
            if(i<D-1&&p[H[k+g]]->q!=H[k+g-1])b.gap=true;
            k+=g+1;
        }
        int id=N;
        for(int j=0;j<=h;j++){
            Row &a=save[N];p.t[N]=&a;
            a.gap=b.gap;
            a.d=k+j;a.l=a.d+(D!=L||j<h);
            if(j)copy_n(b.s,k,a.s);
            for(int m=k;m<a.l;m++)a.s[m]=path[1+m-k];
            copy_n(H,k,a.s+a.l);
            for(int m=1;m<=j;m++)a.s[a.l+k-1+m]=id+m;
            a.a=a.s[0];a.p=path[j];a.e=path[j+1];a.q=a.s[a.d+a.l-2];
            assert(a.p==a.s[a.d-1]&&a.e==a.s[a.d]&&a.s[a.d+a.l-1]==N);
            if(visit(N)||N==end)return true;
            N++;
        }
    }
 }
}
void dfs(const Tree &old,int n,int lev,int steps);
struct Each {
 Tree &p;
 int from,lev,steps;
 bool operator()(int n){
    paths[lev]=n-from;
    copied++;
    bool done=steps==1&&n>from;
    if(n==from&&!zeros)done=true;
    if(done&&extra){
        Tree s;
        copy_n(p.t,n+1,s.t);
        for(int j=0;;j++){
            countLeaf++;
            auto &r=*s[n];
            if(degree(s,r,n)>=threshold){
                report("HIT",lev+1+j,n);sols++;exit(0);
            }
            maxDepth=max(maxDepth,lev+j+1);
            if(!r.p)break;
            if(j>=extra||lev+j+2>=MAXPATH){report("INCOMPLETE",lev+1+j,n);exit(2);}
            paths[lev+1+j]=0;
            generate(s,n,s,rows[depthCap+((j+1)&1)],n,[](int){return true;});
        }
    }else if(done){
        if(degree(p,*p[n],n)>=threshold){report("HIT",lev+1,n);sols++;exit(0);}
    }else if(lev+1<depthCap)dfs(p,n,lev+1,steps-int(n>from));
    else{report("INCOMPLETE",lev+1,n);exit(2);}
    return false;
 }
};
void dfs(const Tree &old,int n,int lev,int steps){
 visited[steps]++;
 if((lev||old[n]!=seed[27])&&degree(old,*old[n],n)>=threshold){report("HIT",lev,n);sols++;exit(0);}
 if(!old[n]->p||lev>=depthCap||!steps)return;
 Tree p;copy_n(old.t,n,p.t);
 if(n==bound&&extra==0&&zeros==0)return;
 generate(old,n,p,rows[lev],bound,Each{p,n,lev,steps});
}
int main(int argc,char**argv){
 // name first last height number-of-positive-gains zero-runs final-zero-limit total-depth
 assert(argc>=9);
 FILE*f=fopen((string(argv[1])+".in").c_str(),"r");
 int N;fscanf(f,"%d",&N);
 for(int j=1;j<=N;j++){
    int l,size;fscanf(f,"%d%d",&size,&l);
    auto &x=initRows[j];x.d=size-l;x.l=l;
    for(int i=0;i<size;i++){int v;fscanf(f,"%d",&v);x.s[i]=v;}
    x.init();seed.t[j]=&x;
    for(int i=1;i<x.d-1;i++)if(seed[x.at(i)]->q!=x.at(i-1))x.gap=true;
 }
 fclose(f);
 threshold=argv[1][0]=='E'?99:3;
 assert(degree(seed,*seed[N],N,false)>=threshold);
 bound=atoi(argv[4]);zeros=atoi(argv[6]);extra=atoi(argv[7]);depthCap=atoi(argv[8]);
 int steps=atoi(argv[5]); assert(bound<M&&depthCap+2<MAXPATH&&depthCap>0&&zeros==1&&extra>0&&steps>0&&N==27);
 if(argc>9){
  // Check a supplied trajectory against the original implementation.
  int n=atoi(argv[2]); Tree t=seed;
  for(int j=9;j<argc;j++){
    int target=n+atoi(argv[j]);assert(target<M&&j-9<depthCap);
    Tree p;copy_n(t.t,n,p.t);
    bool ok=generate(t,n,p,rows[j-9],target,[](int){return false;});assert(ok);
    copy_n(p.t,target+1,t.t); n=target;
  }
  for(int i=1;i<=n;i++){
    auto &x=*t[i];printf("%d",x.l);
    for(int j=0;j<x.l+x.d;j++)printf(" %d",int(x.s[j]));
    puts("");
  }
  return 0;
 }
 auto start=chrono::steady_clock::now();
 for(prefixN=atoi(argv[2]);prefixN<=atoi(argv[3]);prefixN++){
    assert(prefixN<=N&&prefixN<=bound);
    dfs(seed,prefixN,0,steps);
    auto ms=chrono::duration_cast<chrono::milliseconds>(chrono::steady_clock::now()-start).count();
    printf("prefix=%d nodes=%lld terminal=%lld multi=%lld reversed=%lld maxdepth=%d ms=%lld\n",prefixN,copied,countLeaf,jumps,backEdges,maxDepth,ms);fflush(stdout);
 }
 return 0;
}
