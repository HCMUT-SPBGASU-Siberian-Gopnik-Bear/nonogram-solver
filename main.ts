import{mkdirSync as md,readdirSync as rd,readFileSync as rf,writeFileSync as wf}from'fs'
let E=process.env,I=E.MAKEFUN_INPUT_DIR??'/input',O=E.MAKEFUN_OUTPUT_DIR??'/output',W,H,N,L,A,Z,Y,C,F,B,P,D,K,Q,q,h,t,n,w,m,f,c,v,
e=x=>{q[x]||(q[x]=1,Q[t++%L]=x,n++)},
S=(g,l)=>{let o=A[l],s=Z[l],z=Y[l],b=C[l],k=b.length,u=z+1,i,j,r,x,a=0
P[0]=0;for(i=0;i<z;i++)P[i+1]=P[i]+(g[o+i*s]==2)
F[0]=1;for(i=1;i<=z;i++)F[i]=F[i-1]&&g[o+(i-1)*s]!=1
for(j=1;j<=k;j++)for(r=j*u,x=b[j-1],F[r]=0,i=1;i<=z;i++){let y=F[r+i-1]&&g[o+(i-1)*s]!=1,p=i-x;if(!y&&p>=0&&P[i]==P[p])y=p?g[o+(p-1)*s]!=1&&F[r-u+p-1]:j==1;F[r+i]=y}
if(!F[k*u+z])return 0
r=k*u;B[r+z]=1;for(i=z;i--;)B[r+i]=B[r+i+1]&&g[o+i*s]!=1
for(j=k;j--;)for(r=j*u,x=b[j],B[r+z]=0,i=z;i--;){let y=B[r+i+1]&&g[o+i*s]!=1,p=i+x;if(!y&&p<=z&&P[p]==P[i])y=p==z?j==k-1:g[o+p*s]!=1&&B[r+u+p+1];B[r+i]=y}
for(i=0;i<=z;i++)D[i]=K[i]=0
for(i=0;i<z;i++)if(g[o+i*s]!=1)for(j=0;j<=k;j++)if(F[j*u+i]&&B[j*u+i+1]){K[i]=1;break}
for(j=0;j<k;j++)for(x=b[j],r=j*u,i=0;i+x<=z;i++){let y=i+x;if(P[y]==P[i]&&(i?g[o+(i-1)*s]!=1&&F[r+i-1]:!j)&&(y==z?j==k-1:g[o+y*s]!=1&&B[r+u+y+1]))D[i]++,D[y]--}
for(i=0;i<z;i++){a+=D[i];let p=o+i*s,y=a>0,d=K[i];if(!y&&!d)return 0;if(!g[p]&&y!=d)g[p]=y?1:2,x=p%W,e(l<H?x+H:(p-x)/W)}
return 1},
X=()=>{for(;n;n--)q[Q[h++%L]]=0;h=t=0},
U=p=>{let x=p%W;e((p-x)/W);e(x+H)},
G=g=>{for(;n;){let l=Q[h++%L];n--;q[l]=0;w++;if(!S(g,l))return X(),0}return h=t=0,1},
T=g=>{for(let ch=1;ch;){ch=0;c=-1;let bs=-1
for(let i=0;i<N;i++){if(g[i])continue;if(w>m)throw T
let a=g.slice(),b=g.slice(),oa,ob,na=0,nb=0,ag=0;a[i]=1;U(i);oa=G(a);if(oa&&!a.includes(0))return f=a,1
b[i]=2;U(i);ob=G(b);if(ob&&!b.includes(0))return f=b,1
if(!oa&&!ob)return 0;if(!oa||!ob){g.set(oa?a:b);ch=1;continue}
for(let j=0;j<N;j++)if(!g[j]){a[j]&&na++;b[j]&&nb++;if(a[j]&&a[j]==b[j])g[j]=a[j],U(j),ag=1}
if(ag){if(!G(g))return 0;ch=1;continue}
let sc=Math.min(na,nb)*1e4+na+nb;if(sc>bs)bs=sc,c=i,v=na>=nb?1:2}}return 1},
J=g=>{if(!T(g))return 0;if(f)return 1;if(c<0)return f=g,1;let x=c,y=v;for(let s of[y,3-y]){let a=g.slice();a[x]=s;U(x);if(G(a)&&J(a))return 1}return 0},
V=g=>{for(let l=0;l<L;l++){let o=A[l],s=Z[l],z=Y[l],b=C[l],j=0,r=0;for(let i=0;i<=z;i++)if(i<z&&g[o+i*s]==1)r++;else if(r){if(b[j++]!=r)return 0;r=0}if(j!=b.length)return 0}return 1},
R=(x,bu)=>{let s=x.trim().split(/\r?\n/),k=1,z,g;[W,H]=s[0].trim().split(/\s+/).map(Number);N=W*H;L=W+H;A=new Int32Array(L);Z=A.slice();Y=A.slice();C=[]
for(let l=0;l<L;l++){let u=(s[1+l]??'0').trim(),b=u=='0'||!u?[]:u.split(/\s+/).map(Number);C.push(b);k=Math.max(k,b.length);l<H?(A[l]=l*W,Z[l]=1,Y[l]=W):(A[l]=l-H,Z[l]=W,Y[l]=H)}
z=Math.max(W,H)+2;F=new Uint8Array((k+1)*z);B=F.slice();P=new Int32Array(z);D=P.slice();K=new Uint8Array(z);Q=new Int32Array(L);q=new Uint8Array(L);h=t=n=0
g=new Int8Array(N);f=null;w=0;m=bu;for(let l=0;l<L;l++)e(l)
try{G(g)&&J(g.slice())}catch(x){if(x!==T)throw x;X()}
return f&&V(f)?f:null},
it=rd(I).sort().map(id=>{let x=rf(I+'/'+id+'/puzzle.txt','utf8'),[a,b]=x.trim().split(/\s+/).map(Number);return{id,x,a,b,n:a*b,r:null}}),le=1e6
for(let p=0;p<2;p++){let td=[...it].sort((a,b)=>a.n-b.n||(a.id<b.id?-1:1)).filter(x=>!x.r),ce=td.reduce((s,x)=>s+x.n,0)
for(let x of td){let bu=Math.floor(le*x.n/ce);ce-=x.n;if(bu<1e3)continue;try{x.r=R(x.x,bu)}catch{x.r=null}le-=Math.min(w,bu)}}
for(let x of it){let s='',g=x.r;for(let y=0;y<x.b;y++){for(let i=0;i<x.a;i++)s+=g&&g[y*x.a+i]==1?'#':'.';s+='\n'}md(O+'/'+x.id,{recursive:true});wf(O+'/'+x.id+'/solution.txt',s)}
