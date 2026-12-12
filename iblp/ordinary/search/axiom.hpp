#pragma once
#include "loom.hpp"
struct Axioms{
 struct Error{
  int row=0,x=0,z=0;string tag;
  explicit operator bool()const{return row!=0;}
  string message()const{return tag+" row="+to_string(row)+" x="+to_string(x)+" z="+to_string(z);}
 };
 Loom&g;vector<Line>&R;
 vector<int> seal,hide,lambda,red,lead,dep,child,low;
 long long checked=0,points=0,covered=0,lost=0,stars=0,projections=0;
 int mode=0;
 Axioms(Loom&l):g(l),R(l.R),seal(l.B+2),hide(l.B+2),lambda(l.B+2),red(l.B+2),lead(l.B+2),dep(l.B+2),child(l.B+2),low(l.B+2){}
 int via(int b,int x)const{
  while(R[x].q>b)x=R[x].q;
  if(R[x].q!=b)throw logic_error("not ancestor");
  return x;
 }
 bool stairs(int r)const{
  const auto &u=R[r];int l=u.L;
  for(int j=1;j<=l-2;++j){
   int x=r-(l-1-j);
   if(u.x(l+j)!=x||!u.star(l+j))return false;
   auto &v=R[x];if(v.L!=j+2||v.D!=j+1||v.dna!=u.dna)return false;
   for(int i=0;i<=j+1;++i)if(v.v[i]!=u.v[i])return false;
   for(int i=0;i<=j;++i)if(v.v[j+2+i]!=(u.v[l+i]-(i==j)))return false;
  }
  return true;
 }
 Error check(int n){
  ++checked;points+=n;
  fill_n(seal.begin(),n+1,0);fill_n(hide.begin(),n+1,0);fill_n(child.begin(),n+1,INT_MAX);
  for(int i=1;i<=n;++i){
   auto &u=R[i];
   int k=u.dna;
   if(!((k==1&&u.L==1&&u.D==1)||((k==2||k==4)&&u.L==1&&u.D==2)||((k==3||k==5)&&u.L>=2)))return {i,k,0,"kind"};
   if(const char *e=g.shape(i))return {i,0,0,e};
   dep[i]=dep[u.q]+1;
   for(int j=0;j<u.count();++j)if(u.star(j)){
    if(j<=u.L||j+1>=u.count())return {i,j,0,"star-pos"};
    int b=u.x(j);
    if(R[b].D>=R[b].L)return {i,b,j,"star-type"};
    int t=g.tr(u,j);
    if(!t||R[t].L==1||R[t].e!=u.x(j-u.L+1))return {i,b,t,"star-align"};
    if(seal[b]||hide[b])return {i,b,0,"export"};
   }
   if(u.L>=3&&u.L==u.D){
    if(!stairs(i))return {i,0,0,"stairs"};
    int x=u.x(u.L+1);
    if(i<n&&R[i+1].q>x)return {i,x,R[i+1].q,"return"};
    seal[x]=i;
    for(int y=x+1;y<=i;++y)hide[y]=i;
   }
  }
  for(int i=1;i<=n;++i){
   if(hide[i])continue;
   ++covered;
   auto &u=R[i];int k=u.dna,a=u.a,h=u.x(u.L);
   if(hide[u.q])return {i,u.q,0,"hidden"};
   bool A=k<=3;
   bool newA=u.D>=3||(u.L==3&&u.D==2&&!seal[i]);
   lambda[i]=A?(newA?h:a):lambda[a];
   red[i]=k==1||(k==3&&(u.D==2||red[u.p]))||(k==5&&u.D==2&&u.L==3&&!seal[i]);
   if(u.q==lambda[i]){
    if(!red[i])return {i,u.q,0,"word-first"};
   }else{
    if(lambda[u.q]!=lambda[i])return {i,u.q,lambda[i],"word-parent"};
    if(R[u.q].q==lambda[i]&&red[i])return {i,u.q,lambda[i],"word-second"};
   }
   if(R[u.q].L>=2&&red[R[u.q].e]&&!red[i])return {i,u.q,R[u.q].e,"hot-child"};
   int z=u.L==1||seal[i]?i:via(u.e,i);
   if(A){
    for(int x=z;x>a;x=R[x].q)if(lambda[x]!=a)return {i,x,a,"A-left"};
    if(u.D>=3)for(int x=i;x>h;x=R[x].q)if(lambda[x]!=h)return {i,x,h,"A-right"};
   }else{
    if(dep[a]-dep[lambda[a]]<2)return {i,a,lambda[a],"B-anchor"};
    for(int x=i;x>a;x=R[x].q)if(lambda[x]!=lambda[a])return {i,x,a,"B-same"};
    for(int x=z;x>a;x=R[x].q)if(red[x]!=(R[x].q==a))return {i,x,a,"B-left"};
    if(u.D>=3)for(int j=1;j<u.D;++j){
     int x=u.x(u.L+j);
     if(R[x].q!=u.x(u.L+j-1)||red[x]!=(j==1))return {i,x,j,"B-right"};
    }
   }
   child[u.q]=min(child[u.q],u.head()?u.x(u.D-2):-1);
   for(int j=1;j<u.D;++j){
    int x=u.x(j-1),y=u.x(j),v=u.x(j+1),b=u.x(j+u.L-1),w=u.x(j+u.L);
    if(R[y].L>1&&red[R[y].e]&&R[y].p>=a)return {i,y,a,"hot-source"};
    if(u.D>=3){
     int c=via(b,w);
     if(red[y]!=red[c])return {i,y,c,"correspondence"};
    }
    if(!red[v]){
     if(R[w].q!=b)return {i,w,b,"blue-gap"};
     if(u.star(j+u.L-1))++lost;
     continue;
    }
    if(!u.star(j+u.L-1))return {i,b,v,"red-unmarked"};
    if(child[b]<x)return {i,b,x,"Q"};
    ++stars;
    int t=b;
    while(R[t].p>x){
     ++projections;
     int y0=R[t].p,e=R[t].e;
     if(e>=t||R[e].q!=y0||!R[e].head()||R[e].x(R[e].D-2)<x)return {i,t,e,"P"};
     t=y0;
    }
   }
  }
  return {};
 }
 void stats(){
  cout<<"checked="<<checked<<" rows="<<points<<" contracted="<<covered<<" unneeded="<<lost<<" protected="<<stars<<" projected="<<projections<<endl;
 }
};
