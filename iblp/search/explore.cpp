// Deterministic sampling of longer gain lists. No claims of completeness.
#define main frontier_entry
#include "frontier.cpp"
#undef main
#include <random>
mt19937 gen;
long long checks=0,og=0,longest=0,twogaps=0,selected=0,attempted=0;
int randbelow(int n){return int(gen()%n);}
static Tree tree,work;
static Row stash[M], temporary[M], best, zero[2];
void evaluate(const Tree &t,int n,int level){
    if (!level && n==27) return;
    checks++;
    if(t[n]->gap){
        og++;
        int count=0;
        auto &r=*t[n];
        for(int i=1;i<r.d-1;i++)if(t[r.at(i)]->q!=r.at(i-1))count++;
        if(count>=2)twogaps++;
    }
    auto oldRev=backEdges;
    if(degree(t,*t[n],n)>=threshold){report("HIT",level,n);exit(0);}
    if(backEdges>oldRev&&backEdges<=20)report("BACK",level,n);
}
void runSample(int first,int last,int limit){
    prefixN=first+randbelow(last-first+1);
    int n=prefixN,depth=0;
    int flavor=randbelow(5),moves=0;
    copy_n(seed.t,n+1,tree.t);
    while(depth+1<MAXPATH){
        int chosen=-1,sum=0;
        auto original=tree.t[n];
        for(int j=0;depth+j+1<MAXPATH;j++){
            auto &r=*tree[n];evaluate(tree,n,depth+j);
            if(!r.p||n>=limit)break;
            int w;
            if(!j)w=20;else w=1;
            if(r.p>=6&&r.a>0&&r.d>=2)w+=10;
            if(r.d>2)w+=4;
            if(!r.a&&r.p>=5)w+=8;
            if(r.gap)w+=15;
            if(r.d==r.l&&r.d>=3)w+=24;
            if(r.p>4&&r.a>0&&r.d==2&&r.at(0)>r.p+1)w+=16;
            if(flavor==0&&j==0)w+=150;
            if(flavor==1&&j>=6)w+=10;
            if(flavor==2&&r.a>=8&&r.d>=2)w+=70;
            if(flavor==3&&j==0&&depth)w+=400;
            if(flavor==4&&r.gap)w+=50;
            sum+=w;
            if(randbelow(sum)<w){chosen=j;best=r;}
            paths[depth+j]=0;
            copy_n(tree.t,n,work.t);bool ok=generate(tree,n,work,temporary,n,[](int){return false;});
            assert(ok);tree.t[n]=work.t[n];
            zero[j%2]=*tree[n];tree.t[n]=&zero[j%2];
        }
        if(chosen<0||n>=limit)break;
        depth+=chosen;tree.t[n]=&best;
        auto &r=*tree[n];
        int budget=limit-n,D=n-r.p,amount=1;
        switch(randbelow(10)){
            case 0:case 1:amount=D;break;
            case 2:case 3:amount=max(1,D-1);break;
            case 4:amount=D+randbelow(6);break;
            case 5:amount=1+randbelow(max(1,D));break;
            case 6:amount=1+randbelow(19);break;
            default:amount=1+randbelow(5);
        }
        if(amount>budget)amount=1+randbelow(budget);
        int end=n+amount;
        copy_n(tree.t,n,work.t);
        assert(generate(tree,n,work,temporary,end,[&](int u){
            paths[depth]=u-n;evaluate(work,u,depth+1);return false;
        }));
        for(int m=n;m<=end;m++){
            stash[m]=*work[m]; tree.t[m]=&stash[m];
        }
        n=end;depth++;moves++;
    }
    selected+=moves;
    longest=max(longest,(long long)moves);
    attempted++;
}
int main(int argc,char**argv){
    assert(argc==5);
    gen.seed(atoi(argv[3]));
    threshold=argv[1][0]=='E'?99:3;
    FILE *f=fopen((string(argv[1])+".in").c_str(),"r");int N;fscanf(f,"%d",&N);assert(N==27);
    for(int j=1;j<=N;j++){
        int l,size;fscanf(f,"%d%d",&size,&l);
        auto& x=initRows[j];x.d=size-l;x.l=l;
        for(int i=0;i<size;i++){int v;fscanf(f,"%d",&v);x.s[i]=v;}
        x.init();seed.t[j]=&x;
        for(int i=1;i<x.d-1;i++)if(seed[x.at(i)]->q!=x.at(i-1))x.gap=true;
    }
    fclose(f);assert(degree(seed,*seed[27],27,false)>=threshold);
    int count=atoi(argv[2]),limit=atoi(argv[4]);assert(limit<M);
    for(int i=0;i<count;i++)runSample(threshold==3?12:8,27,limit);
    printf("%s walks=%lld checks=%lld gap=%lld >=2gaps=%lld edges=%lld reverse=%lld gains=%lld longest=%lld\n",
           argv[1],attempted,checks,og,twogaps,jumps,backEdges,selected,longest);
}
