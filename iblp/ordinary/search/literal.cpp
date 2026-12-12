// Independent forward replay of IBLP from I. A guard argument of 0 means
// exact mathematical traces. No sequence-specific row formulas are used.
// Build as C++20. Input is a file containing nonnegative integers.
// literal sequence.txt guard [output.txt|-] [walk]
// Guard 0 means no limit. "walk" replaces ancestor queries by actual walks.
#include <algorithm>
#include <array>
#include <bit>
#include <charconv>
#include <chrono>
#include <cstdint>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

using namespace std;
constexpr int COLS=28, LOG=22, MAX_INDEX=(1<<LOG)-1;
static void check(bool ok, const char *why) {
    if(!ok) throw runtime_error(why);
}

// Small fixed buffers for this replay. An exceeded bound is a hard error.
struct Row {
    int x[COLS]{};
    int n=0,L=0;
    uint32_t mask=0;
    int q() const {return x[n-2];}
    int p() const {return x[n-1-L];}
    int top() const {return x[n-1];}
    bool marked(int j) const {return ((mask>>j)&1u)!=0;}
    int find(int y) const {
        for(int j=0;j<n;j++) if(x[j]==y) return j;
        return -1;
    }
    void append(int y,bool star=false) {
        check(n<COLS && y>=0 && (!n||x[n-1]<y),"append / order");
        if(star) mask |= 1u<<n;
        x[n++]=y;
    }
    void put(int y,bool star) {
        int i=0;
        while(i<n&&x[i]<y) ++i;
        if(i==n||x[i]!=y) {
            check(n<COLS,"width");
            for(int j=n;j>i;--j) x[j]=x[j-1];
            x[i]=y; ++n;
            uint32_t low=(1u<<i)-1;
            mask=(mask&low)|((mask&~low)<<1);
        }
        if(star) mask|=1u<<i; else mask&=~(1u<<i);
    }
    void erase(int y) {
        int i=find(y);
        check(i>=0,"erase");
        for(int j=i+1;j<n;j++) x[j-1]=x[j];
        --n;
        uint32_t low=(1u<<i)-1;
        mask=(mask&low)|((mask>>1)&~low);
    }
    vector<int> key() const {
        vector<int> ans;
        for(int i=n-1;i>=0;--i) if(L<=1||!i||i>=L) ans.push_back(x[i]);
        return ans;
    }
    void write(string &out) const {
        out+='(';
        char b[24];
        for(int i=n-1;i>=0;--i) {
            if(i<n-1) out+=',';
            if(marked(i)) out+='*';
            auto end=to_chars(b,b+sizeof(b),x[i]).ptr;
            out.append(b,end);
        }
        out+=')';
        auto end=to_chars(b,b+sizeof(b),L).ptr;
        out.append(b,end);
    }
    string str() const {string s;write(s);return s;}
};

struct Stat {
    uint64_t trace=0,skipped=0,filter_over=0,scan_over=0,links=0;
    int longest=0,marks=0,native=0;
};

// The rootward graph uses p as parent. The sum counts failures of the
// _mark_completion guard "p(u)+1 belongs to row u" along a rootward path.
struct Node {int up[LOG]{},depth=0,bad=0;};
struct Path {int bottom=0,low=-1;bool pass=false;};
struct Archive {
    vector<Row> rows;
    vector<Node> nodes;
    explicit Archive(int bound=8) {
        rows.reserve(bound+1);
        nodes.reserve(bound+1);
        rows.emplace_back();nodes.emplace_back();
    }
    int height() const {return int(rows.size())-1;}
    const Row& operator[](int i) const {return rows[i];}
    void push(const Row &r) {
        int i=height()+1;
        check(i<=MAX_INDEX&&r.n>=2&&r.top()==i&&r.L>0&&r.L<r.n,"row shape or address limit");
        check(!r.marked(r.n-1),"star on own endpoint");
        Node a;
        int p=a.up[0]=r.p();
        check(p>=0&&p<i,"p must decrease");
        a.depth=nodes[p].depth+1;
        a.bad=nodes[p].bad+(r.find(p+1)<0);
        for(int k=1;k<LOG;k++) a.up[k]=nodes[a.up[k-1]].up[k-1];
        rows.push_back(r);nodes.push_back(a);
    }
    void cut() {if(height()){rows.pop_back();nodes.pop_back();}}
    void prefix(const Archive &a,int n) {
        check(0<=n&&n<=a.height(),"prefix");
        rows.assign(a.rows.begin(),a.rows.begin()+n+1);
        nodes.assign(a.nodes.begin(),a.nodes.begin()+n+1);
    }
    int above(int b,int x) const {
        // Last point strictly above x on the p chain from b.
        for(int k=LOG-1;k>=0;--k) {
            int y=nodes[b].up[k];
            if(y>x)b=y;
        }
        return b;
    }
    Path trace(int b,int x,int P,int limit,bool walk,Stat &stats) const {
        check(x>=0&&b>x&&b<=height(),"trace indices");
        ++stats.trace;
        int t,first=-1,length;
        bool pass=true;
        if(walk) {
            // Direct version, without jump or depth queries.
            int y=b;length=1;
            if(y<P)first=y;
            do {
                t=y;y=rows[y].p();++length;
                if(y<P&&first<0)first=y;
                if(y>x&&rows[t].find(y+1)<0)pass=false;
                if(limit&&length>limit)break;
            }while(y>x);
        }else{
            t=above(b,x);
            length=nodes[b].depth-nodes[t].depth+2;
            pass=nodes[b].bad==nodes[t].bad;
            if(P&&t<P)first=b<P?b:rows[above(b,P-1)].p();
        }
        stats.links+=length-1;
        stats.longest=max(stats.longest,length);
        if(limit&&length>limit) {
            if(P)++stats.filter_over;else ++stats.scan_over;
            return {};
        }
        if(rows[t].p()!=x){++stats.skipped;return {};}
        return {t,first,pass};
    }
};

static Row make_row(initializer_list<int> v,int L,int star=-1) {
    Row r;r.L=L;
    for(int x:v) r.append(x,x==star);
    return r;
}
static Archive initial() {
    Archive a;
    a.push(make_row({0,1},1));
    a.push(make_row({0,1,2},1));
    a.push(make_row({0,1,2,3},2));
    a.push(make_row({0,1,2,3,4},2,3));
    a.push(make_row({2,3,4,5},2));
    return a;
}
// Linear audit of all prefix endpoints. Each row can only use its
// ancestors. The path from its minimum through its pivot to its central
// right point must be consecutive. Violating these tests calls for further
// checking, whereas passing them rules out undefined copies on all prefixes.
static int geometry(const Archive& a) {
    vector<uint8_t> live(a.height()+1);
    live[0]=1;
    int tip=0;
    for(int i=1;i<=a.height();++i) {
        const auto &r=a[i];
        while(tip>r.q()) {live[tip]=0;tip=a[tip].q();}
        if(tip!=r.q())return i;
        for(int j=0;j<r.n-1;j++) if(!live[r.x[j]])return i;
        for(int j=1;j<=r.n-r.L;j++) if(a[r.x[j]].q()!=r.x[j-1])return i;
        live[i]=1;tip=i;
    }
    return 0;
}
static int address(int x,const Row& c) {
    if(x<c.x[0])return x;
    if(x>=c.p())return x+c.top()-c.p();
    int i=c.find(x);
    if(i<0||i+c.L>=c.n)return -1;
    return c.x[i+c.L];
}
static int first_missing(const Archive& a,int &row) {
    if(!a.height())return -1;
    auto &c=a[a.height()];
    if(c.n==2&&c.x[0]==0)return -1;
    check(c.p()>0,"pivot zero");
    for(int i=c.p();i<=a.height();i++) {
        auto &u=a[i];
        for(int j=0;j<u.n;j++) if(address(u.x[j],c)<0) {
            row=i;return u.x[j];
        }
    }
    return -1;
}
static Row copy_row(const Archive& raw,const Row& u,const Row& c,
                    int limit,bool walk,Stat &stats) {
    Row v;v.L=u.L;
    const int P=c.p(),a=c.x[0];
    for(int j=0;j<u.n;j++) {
        const int mapped=address(u.x[j],c);
        check(mapped>=0,"copy undefined while replaying");
        bool keep=false;
        if(u.marked(j)&&j>=u.L) {
            Path tr=raw.trace(u.x[j],u.x[j-u.L],P,limit,walk,stats);
            if(tr.bottom) {
                if(tr.bottom>=P||tr.low<a) keep=true;
                else {
                    int i=c.find(tr.low);
                    keep=i>=0&&i+c.L<c.n&&c.marked(i+c.L)&&v.x[j-u.L]<=a;
                }
            }
        }
        v.append(mapped,keep); // checks injectivity and sortedness
    }
    return v;
}
static void mark_complete(Row &row,const Archive& out,const vector<vector<int>>&record,
                          int limit,bool walk,Stat &stats) {
    Row frozen=row;
    for(int i=0;i<frozen.n;i++) if(frozen.marked(i)) {
        int b=frozen.x[i],j=row.find(b);
        if(j<row.L)continue;
        Path tr=out.trace(b,row.x[j-row.L],0,limit,walk,stats);
        if(!tr.bottom||!tr.pass)continue;
        auto &add=record[tr.bottom];
        if(add.empty())continue;
        for(int v:add)row.put(v,false);
        for(int k=1;k<=int(add.size());k++)row.put(b+k,true);
        row.L+=int(add.size());
        ++stats.marks;
    }
}

// Follow the original top-down reconstruction, including the special
// first deletion for a medium row. Do not use any witness formulas here.
static void native_complete(Row row,Archive& out,vector<vector<int>>&record,Stat &stats) {
    int r=row.top();
    vector<int> gap;
    if(row.n<=2*row.L) {
        int p=row.p(),y=row.x[row.n-row.L];
        while(true) {
            int q=y==r?row.q():out[y].q();
            if(q<=p)break;
            gap.push_back(q);y=q;
        }
    }
    int t=int(gap.size());
    record.resize(r+t+1);
    if(!t){out.push(row);return;}
    ++stats.native;
    record[r]=gap;
    const bool mid=row.n==2*row.L;
    for(int v:gap)row.put(v,false);
    for(int k=0;k<=t;k++)row.put(r+k,k<t);
    row.L+=t;
    vector<Row> family(t+1);
    family[t]=row;
    for(int k=t;k>0;--k) {
        Row v=family[k];
        int central=v.x[v.n-v.L];
        v.erase(r+k);
        if(!(mid&&k==t)){v.erase(central);--v.L;}
        v.put(r+k-1,false);
        family[k-1]=v;
    }
    for(auto &v:family)out.push(v);
}

static Archive positive(const Archive& a,int k,int limit,bool walk,Stat &stats) {
    int n=a.height();
    const int m=k==1?1:k-1;
    const int64_t size=int64_t(n)-1+(k==1?1:int64_t(m)*(n-a[n].p()));
    check(size>0&&size<=MAX_INDEX,"raw capacity");
    Archive raw(int(size)+1);
    raw.prefix(a,n-1);
    Row c=a[n];
    // Only the old working row is replaced in a raw copy. Keep it apart
    // from the immutable prefix. No trace can begin at its own row index.
    for(int block=0;block<m;block++) {
        check(c.top()==raw.height()+1,"working address");
        int end=k==1?c.p()+1:c.top();
        for(int i=c.p();i<end;i++) {
            Row v=copy_row(raw,raw[i],c,limit,walk,stats);
            raw.push(v);
        }
        if(k!=1)c=copy_row(raw,c,c,limit,walk,stats);
    }
    check(raw.height()==size,"raw extent");
    // The final c is discarded. Keep actual addresses instead of shifting
    // all later rows on each insertion. Earlier records can never shift.
    Archive out(min<int>(MAX_INDEX,int(size+size/2+32)));
    out.prefix(a,n-1);
    vector<vector<int>> rec;
    rec.reserve(size+size/2+32);rec.resize(n);
    vector<int> pos(size+1);
    for(int i=n;i<=raw.height();i++) {
        int r=out.height()+1;
        pos[i]=r;
        Row u;u.L=raw[i].L;
        for(int j=0;j<raw[i].n;j++) {
            int x=raw[i].x[j];
            u.append(x<n?x:pos[x],raw[i].marked(j));
        }
        if(k!=1)mark_complete(u,out,rec,limit,walk,stats);
        native_complete(u,out,rec,stats);
    }
    if(k==1)while(out.height()>n)out.cut();
    return out;
}
static int compare(const Archive& a,const Archive& b) {
    for(int i=1;i<=min(a.height(),b.height());i++) {
        auto x=a[i].key(),y=b[i].key();
        if(x!=y)return x<y?-1:1;
    }
    return (a.height()>b.height())-(a.height()<b.height());
}
static void dump(const Archive& a,const string& name) {
    check(!filesystem::exists(name),"output already exists");
    ofstream f(name,ios::binary);check(bool(f),"output open");
    string s;s.reserve(1<<20);
    for(int i=1;i<=a.height();i++) {
        a[i].write(s);
        if(s.size()>=(1<<19)){f.write(s.data(),s.size());s.clear();}
    }
    f.write(s.data(),s.size());f.close();check(bool(f),"output write");
}
int main(int argc,char**argv) try {
    check(argc>=3&&argc<=5,"literal sequence.txt guard [output.txt|-] [walk]");
    int limit=stoi(argv[2]);check(limit>=0,"guard");
    bool walk=argc==5;
    if(walk)check(string(argv[4])=="walk","expected walk");
    ifstream data(argv[1]);check(bool(data),"input");
    string s((istreambuf_iterator<char>(data)),{});
    for(char &c:s)if(c==',')c=' ';
    istringstream in(s);int k;vector<int> ops;
    while(in>>k) {check(k>=0,"operation");ops.push_back(k);}
    check(in.eof()&&ops.size()>=3&&ops[0]==0&&ops[1]==3&&ops[2]==0,"expected R prefix");
    auto start=chrono::steady_clock::now();
    auto a=initial();
    Archive root;
    cout<<"guard="<<limit<<" walk="<<walk<<endl;
    int step=0;
    for(int op:ops) {
        int row=-1;
        check(first_missing(a,row)<0,"earlier bad state");
        Stat st;
        if(!op||!a.height()||(a[a.height()].n==2&&!a[a.height()].x[0]))a.cut();
        else a=positive(a,op,limit,walk,st);
        if(++step==3)root=a;
        cout<<"step="<<step<<" op="<<op<<" n="<<a.height()
            <<" filter_over="<<st.filter_over<<" scan_over="<<st.scan_over
            <<" tr="<<st.trace<<" max_len="<<st.longest<<" links="<<st.links
            <<" invalid="<<st.skipped<<" native="<<st.native<<" mark="<<st.marks
            <<" geometry_failure="<<geometry(a)<<endl;
    }
    int row=-1;
    int missing=first_missing(a,row);
    cout<<"compare="<<compare(a,root)<<" first_missing="<<missing<<" row="<<row<<endl;
    if(row>=1)cout<<"source="<<a[row].str()<<endl;
    cout<<"last="<<a[a.height()].str()<<endl;
    if(argc>=4&&string(argv[3])!="-")dump(a,argv[3]);
    cout<<"seconds="<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
    return 0;
}catch(const exception &ex){cerr<<"FAILED: "<<ex.what()<<endl;return 1;}
