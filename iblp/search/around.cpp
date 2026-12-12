#define main ordinary_main
#include "frontier.cpp"
#undef main
int main(int argc,char**argv){
    assert(argc>5);
    FILE*f=fopen("E.in","r");int N;fscanf(f,"%d",&N);
    for(int j=1;j<=N;j++){
        int l,size;fscanf(f,"%d%d",&size,&l);
        auto& x=initRows[j];x.d=size-l;x.l=l;
        for(int i=0;i<size;i++){int v;fscanf(f,"%d",&v);x.s[i]=v;}
        x.init();seed.t[j]=&x;
        for(int i=1;i<x.d-1;i++)if(seed[x.at(i)]->q!=x.at(i-1))x.gap=true;
    }
    fclose(f);
    threshold=99;zeros=1;extra=4090;depthCap=4090;
    prefixN=atoi(argv[1]);bound=atoi(argv[2]);assert(bound<M);
    Tree t=seed;int n=prefixN,lev=0,steps=atoi(argv[3]);
    for(int j=4;j<argc;j++){
        int d=atoi(argv[j]);
        int runs=d<0?-d:1;
        if(d<0)d=0;
        for(int k=0;k<runs;k++){
            int end=n+d;
            Tree p;copy_n(t.t,n,p.t);
            assert(end<=bound&&lev<depthCap);
            bool ok=generate(t,n,p,rows[lev],end,[](int){return false;});assert(ok);
            paths[lev++]=d;
            n=end;copy_n(p.t,n+1,t.t);
        }
    }
    assert(n>27);
    dfs(t,n,lev,steps);
    printf("N=%d prefix=%d nodes=%lld terminal=%lld multi=%lld reverse=%lld maxdepth=%d\n",n,prefixN,copied,countLeaf,jumps,backEdges,maxDepth);
    return 0;
}
