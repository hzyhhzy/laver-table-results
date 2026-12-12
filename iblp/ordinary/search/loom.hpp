#pragma once
#include <algorithm>
#include <bit>
#include <cassert>
#include <chrono>
#include <climits>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iostream>
#include <sstream>
#include <random>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
using U=uint64_t;
// Each row entry is twice its point plus the star bit.
struct Line{
#ifdef INHERIT
 int hue=0,id=0;
#endif
 vector<int> v;
 int L=0,q=0,p=0,a=0,e=0,dna=0,D=0;
 int x(int i)const{return v[i]>>1;}
 int count()const{return int(v.size());}
 bool star(int i)const{return v[i]&1;}
 bool marked(int h)const{return binary_search(v.begin(),v.end(),2*h+1);}
 bool has(int h)const{auto it=lower_bound(v.begin(),v.end(),2*h);return it!=v.end()&&(*it>>1)==h;}
 bool succ()const{return count()==2&&!a;}
 bool head()const{return star(count()-2);}
 void set(int len,int color){
  dna=color;L=len;D=count()-L;
  if(D<1)throw logic_error("negative window");
  q=x(count()-2);p=x(D-1);a=x(0);e=x(D);
 }
 string dump()const{
  ostringstream o;o<<"(";
  for(int i=count()-1;i>=0;--i){if(star(i))o<<"*";o<<x(i);if(i)o<<",";}
  o<<")"<<L;return o.str();
 }
};
struct Lens{
 int size=0;long long lows=0,mixed=0,kept=0,events=0,native=0;
};
struct Loom{
 int B,now=0,lastBlock=0;
 vector<Line> R,W;
 vector<vector<int>> rec;
 vector<int> pos,tab,tmp,ins;
 Line ctr,cnext,original,cooked;
 bool trace=false;
 Lens len;
#ifdef REPORT_FIVE
 long long five[3]{},m5=0;
 int first5[3]{};
#endif
 Loom(int cap):B(cap),R(cap+2),W(cap+2),rec(cap+2),pos(cap+2),tab(2*cap+5,-1){}
 void init(int n=6){
  static const int l[]={0,1,1,2,1,2,1,2};
  static const vector<int> v[]={{},{0,2},{0,2,4},{0,2,4,6},{4,6,8},{4,6,8,10},{8,10,12},{8,10,12,14}};
  for(int i=1;i<=7;++i){R[i].v=v[i];R[i].set(l[i],i);}
#ifdef INHERIT
  for(int i=1;i<=7;i++){R[i].hue=(i==1||i==3);R[i].id=i;}
#endif
  now=n;
 }
 U hash(int n=-1)const{
  U h=7;
  auto mix=[&](int j){h=h*1000003u+(j+9);};
  if(n<0)n=now;
  for(int i=1;i<=n;++i){const auto &u=R[i];mix(u.L);mix(u.count());for(auto x:u.v)mix(x);}
  return h;
 }
 string dump(int n=-1)const{
  ostringstream o;if(n<0)n=now;
  for(int i=1;i<=n;++i)o<<R[i].dump();return o.str();
 }
 void setup(const Line &c){
  for(int j=0;j<c.D-1;++j)tab[c.x(j)]=c.v[j+c.L];
 }
 void copy(const Line &u,Line &v,const Line &c,int d,int n){
  int sz=u.count(),P=c.p,a=c.a;
  v.v.resize(sz);
  for(int j=0;j<sz;++j){
   int x=u.x(j),z=x<a?x:x>=P?x+d:tab[x]>>1;
   if(z<0)throw logic_error("map");
   if(u.star(j)&&j>=u.L){
    int thr=u.x(j-u.L),y=x,t=0,first=x;
    while(y>thr){t=y;y=y<n?R[y].p:W[y].p;if(first>=P)first=y;}
    if(y==thr&&t){
     if(t>=P||first<a||((tab[first]&1)&&(v.x(j-u.L)<=a))){
      v.v[j]=2*z+1;++len.kept;continue;
     }
     if(thr>=a)++len.lows;else ++len.mixed;
    }
   }
   v.v[j]=2*z;
  }
  v.set(u.L,u.dna);
#ifdef INHERIT
  v.hue=u.hue;v.id=u.id;
#endif
 }
 // Exact sequential completion of the original frozen stars.
 void resolve(const Line &w,int n,int r){
  auto &v=cooked;v.v.resize(w.v.size());
  int L=w.L;tmp.clear();
  for(int j=0;j<w.count();++j){
   int x=w.x(j);if(x>=n)x=pos[x];
   v.v[j]=2*x+w.star(j);
   if(w.star(j)&&x>=n)tmp.push_back(x);
  }
  for(int h:tmp){
   auto it=lower_bound(v.v.begin(),v.v.end(),2*h);
   int idx=int(it-v.v.begin());
   if(idx<L)continue;
   int thr=v.x(idx-L),y=h,t=0;
   while(y>thr&&y>=n){
    t=y;y=R[y].p;
    if(y>thr&&(!R[t].has(y+1)||y<n))break;
   }
   if(y!=thr||!t||rec[t].empty())continue;
   const auto &lft=rec[t];
   int width=int(lft.size());
   // Sorted union with the left packet (even), then the right packet (odd).
   ins.clear();ins.reserve(v.v.size()+2*width);
   int j=0;
   auto push=[&](int p){
    while(j<v.count()&&v.x(j)<(p>>1))ins.push_back(v.v[j++]);
    if(j<v.count()&&v.x(j)==(p>>1))++j;
    ins.push_back(p);
   };
   for(int z:lft)push(2*z);
   for(int k=1;k<=width;++k)push(2*(h+k)+1);
   ins.insert(ins.end(),v.v.begin()+j,v.v.end());v.v.swap(ins);
   L+=width;++len.events;
#ifdef REPORT_FIVE
   if(w.dna==5)++m5;
#endif
  }
  v.set(L,w.dna);
#ifdef INHERIT
  v.hue=w.hue;v.id=w.id;
#endif
 }
 int native(int r,int cap){
  auto &v=cooked;
  auto &z=rec[r];z.clear();
  if(v.L>1&&v.count()<=2*v.L){
   for(int y=R[v.e].q;y>v.p;y=R[y].q)z.push_back(y);
  }
  if(z.empty()){swap(R[r],v);return 1;}
  ++len.native;
#ifdef REPORT_FIVE
  if(v.dna==5&&ctr.dna!=6){
   int cat=v.L==2?0:(v.D==2?1:2);
   ++five[cat];
   if(!first5[cat])first5[cat]=r;
  }
#endif
  reverse(z.begin(),z.end());
  int w=int(z.size());bool mid=v.D==v.L;
  for(int j=0;j<=w&&r+j<=cap;++j){
   auto &u=R[r+j];u.v.clear();
   u.v.reserve(v.count()+2*j+2);
   u.v.insert(u.v.end(),v.v.begin(),v.v.begin()+v.D);
   for(int i=0;i<min(j+1,w);++i)u.v.push_back(2*z[i]);
   u.v.insert(u.v.end(),v.v.begin()+v.D+(!mid&&j<w),v.v.end()-1);
   for(int i=0;i<j;++i)u.v.push_back(2*(r+i)+1);
   u.v.push_back(2*(r+j));
   u.set(v.L+j+(mid&&j<w),v.dna);
#ifdef INHERIT
   u.hue=j?R[z[j-1]].hue:v.hue;u.id=j?R[z[j-1]].id:v.id;
#endif
  }
  return w+1;
 }
 // blocks == 0 asks for enough of the infinite emitted stream to reach cap.
 // blocks > 0 requests that many whole blocks, truncated at cap.
 int emit(int n,int cap,int blocks=0){
  if(n<1||n>cap||cap>B||!R[n].p)throw logic_error("emit bounds");
  ctr=R[n];int d=n-ctr.p,i=n,r=n;
  lastBlock=0;
  do{
   if(lastBlock){copy(ctr,cnext,ctr,d,n);swap(ctr,cnext);}
   setup(ctr);++lastBlock;
   for(int j=0;j<d;++j,++i){
    int s=i-d;
    copy(s<n?R[s]:W[s],W[i],ctr,d,n);
    pos[i]=r;
    resolve(W[i],n,r);
    r+=native(r,cap);
    if(r>cap){now=cap;return cap;}
   }
  }while(lastBlock!=blocks);
  now=r-1;
  return now;
 }
 // At a fixed height only the bottom member of the first family is needed.
 void scalar(int n){
  auto &c=R[n];int P=c.p;
  if(!P)throw logic_error("scalar on successor");
  setup(c);copy(R[P],cooked,c,n-P,n);
  auto &v=cooked;
  if(v.L>1&&v.D<=v.L){
   int e=v.e,q=R[e].q;
   if(q>v.p){
#ifdef REPORT_FIVE
    if(v.dna==5&&c.dna!=6)++five[v.L==2?0:(v.D==2?1:2)];
#endif
    while(R[q].q>v.p)q=R[q].q;
    if(v.D==v.L){v.v.insert(v.v.begin()+v.D,2*q);++v.L;}
    else v.v[v.D]=2*q;
    v.e=q;
   }
  }
  swap(c,v);now=n;
 }
 // scan for failures of q preorder, ancestorhood, source adjacency, or saturation
 const char* shape(int r)const{
  const auto &u=R[r];
  if(u.x(u.count()-1)!=r||u.star(u.count()-1))return "last";
  int y=r-1;while(y>u.q)y=R[y].q;
  if(y!=u.q)return "preorder";
  for(int j=1;j<u.D;++j)if(R[u.x(j)].q!=u.x(j-1))return "source";
  if(u.L>=2&&R[u.e].q!=u.p)return "saturation";
  for(int j=u.D+1;j<u.count()-1;++j){
   int x=u.x(j-1),v=u.x(j);
   if(v<=x)return "sorted";
   while(v>x)v=R[v].q;
   if(v!=x)return "ancestry";
  }
  if(u.L==1&&u.count()>3)return "long";
  if(u.L>=2&&(u.D>u.L||u.D<u.L-1||(u.L==2&&u.D!=2)))return "shape";
  return nullptr;
 }
 int missing(int n)const{
  if(!n||R[n].succ())return -1;
  const auto &c=R[n];
  for(int r=c.p;r<n;++r)for(auto z:R[r].v){
   int y=z>>1;if(y>=c.p)break;
   if(y>=c.a&&!c.has(y))return y;
  }
  return -1;
 }
 int tr(const Line &u,int j)const{
  int h=u.x(j-u.L),x=u.x(j),t=0;
  while(x>h){t=x;x=R[x].p;}
  return x==h?t:0;
 }
 void op(int k){
  if(!now)return;
  if(k==0||R[now].succ()){--now;return;}
  if(k==1)scalar(now);else emit(now,B,k-1);
 }
};
vector<int> numbers(string s){
 for(auto &c:s)if((c<'0'||c>'9')&&c!='-')c=' ';
 istringstream in(s);int x;vector<int> a;while(in>>x)a.push_back(x);
 return a;
}
