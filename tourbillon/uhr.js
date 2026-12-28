
{
const $=i=>document.getElementById(i), {PI,sin,cos,atan2,hypot,min,max,abs,sqrt,floor,round,exp}=Math, D=PI/180;
const clamp=(x,a=0,b=1)=>max(a,min(b,x)), mix=(a,b,k)=>a+(b-a)*k, smooth=x=>{x=clamp(x);return x*x*(3-2*x)};
const T3=window.THREE, calm=matchMedia('(prefers-reduced-motion:reduce)').matches;

/* ───────── Hemmung: Schweizer Ankerhemmung, exakt aus dem Unruhwinkel berechnet ─────────
   Lokales System: Ankerrad-Achse E im Ursprung, Anker-Achse P(0,dP), Unruh-Achse (0,dE). */
const dE=4.2, R=1.8, Rh=R*1.045, dP=R/cos(30*D), Dp=dE-dP, rho=.5, TL=22*D, AMP=270*D, F=2.5;
const phiM=atan2(rho*sin(TL),Dp-rho*cos(TL)), pA=phiM-2.1*D, pB=phiM-1.0*D, W=6*D, TAU=4.5*D;
const dir=(a,r=1)=>[r*sin(a),r*cos(a)], cw=p=>atan2(p[0],p[1]);
const rotP=(p,f)=>{const x=p[0],y=p[1]-dP,c=cos(f),s=sin(f);return[x*c-y*s,x*s+y*c+dP]};
const stone=s=>{const q=-s,a=s*30*D;return{s,q,a,L:rotP(dir(a,R),-q*pA),I:rotP(dir(a+W,Rh),q*pB),u:dir(a+W/2+12*D)}};
const inS=stone(-1), outS=stone(1);
const lockA=(f,S)=>{const p=rotP(S.L,f),c=cos(f),s=sin(f),u=[S.u[0]*c-S.u[1]*s,S.u[0]*s+S.u[1]*c],b=p[0]*u[0]+p[1]*u[1],k=-b+sqrt(max(0,b*b-(p[0]**2+p[1]**2-R*R)));return cw([p[0]+k*u[0],p[1]+k*u[1]])-S.a};
const push=(f,S)=>{const l=rotP(S.L,f),i=rotP(S.I,f),ri=hypot(...i);
  if(ri>=R)return cw(i)-S.a+TAU*min(1,(ri-R)/(Rh-R));
  const dx=i[0]-l[0],dy=i[1]-l[1],a=dx*dx+dy*dy,b=l[0]*dx+l[1]*dy,c=l[0]**2+l[1]**2-R*R,k=(-b-sqrt(max(0,b*b-a*c)))/a;return cw([l[0]+k*dx,l[1]+k*dy])-S.a};
const prog=(f,S,N)=>{const x=S.q*f;if(x>pA)return lockA(f,S);if(x>-pB)return push(f,S);const k=clamp((-pB-x)/(.6*D));return mix(W+TAU,12*D+lockA(f,N),k)};
function escapement(t){
  const th=AMP*sin(2*PI*F*t), k=round(2*F*t), n=((k%4)+4)%4, c=cos(th);
  const f=(abs(((th+PI)%(2*PI)+2*PI)%(2*PI)-PI)<TL&&abs(th)<TL)?-atan2(rho*sin(th),Dp-rho*c):-Math.sign(th)*phiM;
  const S=n%2?outS:inS;return{th,f,a:12*D*k+prog(f,S,n%2?inS:outS),k};
}

/* ───────── Formen: Distanzfelder → glatte Konturen ───────── */
const circ=(x,y,r)=>(a,b)=>hypot(a-x,b-y)-r;
const cap=(x1,y1,r1,x2,y2,r2=r1)=>(a,b)=>{const dx=x2-x1,dy=y2-y1,t=clamp(((a-x1)*dx+(b-y1)*dy)/(dx*dx+dy*dy));return hypot(a-x1-t*dx,b-y1-t*dy)-mix(r1,r2,t)};
const ring=(x,y,r,w)=>(a,b)=>abs(hypot(a-x,b-y)-r)-w;
const box=(x,y,w,h)=>(a,b)=>max(abs(a-x)-w,abs(b-y)-h);
const uni=(k,...f)=>(a,b)=>{let d=f[0](a,b);for(let i=1;i<f.length;i++){const e=f[i](a,b);if(k>0){const h=max(k-abs(d-e),0)/k;d=min(d,e)-h*h*k/4}else d=min(d,e)}return d};
const cut=(f,...g)=>(a,b)=>{let d=f(a,b);for(const h of g)d=max(d,-h(a,b));return d};
const both=(...f)=>(a,b)=>max(...f.map(g=>g(a,b)));
const arcs=(r1,r2,a1,a2,k=.4)=>(x,y)=>{const m=(a1+a2)/2,h=(a2-a1)/2,r=hypot(x,y);let t=atan2(y,x)-m;t=abs(((t+PI)%(2*PI)+2*PI)%(2*PI)-PI);const p=max((t-h)*r,abs(r-(r1+r2)/2)-(r2-r1)/2+0);const u=(t-h)*r+k,v=abs(r-(r1+r2)/2)-(r2-r1)/2+k;return hypot(max(u,0),max(v,0))+min(max(u,v),0)-k};
function outline(f,x0,y0,x1,y1,h,ds=h*1.2){
  const nx=Math.ceil((x1-x0)/h)+1,ny=Math.ceil((y1-y0)/h)+1,v=new Float32Array(nx*ny);
  for(let j=0;j<ny;j++)for(let i=0;i<nx;i++)v[j*nx+i]=f(x0+i*h,y0+j*h)||1e-6;
  const next=new Map(),pt=new Map(),N=nx*ny;
  for(let j=0;j<ny-1;j++)for(let i=0;i<nx-1;i++){
    const o=j*nx+i,c=[v[o],v[o+1],v[o+nx+1],v[o+nx]];if((c[0]<0)===(c[1]<0)&&(c[1]<0)===(c[2]<0)&&(c[2]<0)===(c[3]<0))continue;
    const id=[o,N+o+1,o+nx,N+o],P=[[i,j],[i+1,j],[i+1,j+1],[i,j+1]],ev=[];
    for(let e=0;e<4;e++){const a=c[e],b=c[(e+1)%4];if((a<0)!==(b<0)){const t=a/(a-b),p=P[e],q=P[(e+1)%4];pt.set(id[e],[x0+h*mix(p[0],q[0],t),y0+h*mix(p[1],q[1],t)]);ev.push([id[e],a<0])}}
    ev.forEach((e,n)=>{if(e[1])next.set(e[0],ev[(n+1)%ev.length][0])});
  }
  const outer=[],holes=[];
  while(next.size){const s=next.keys().next().value;let e=s,L=[];while(next.has(e)){L.push(pt.get(e));const n=next.get(e);next.delete(e);e=n}
    let len=0;const n=L.length,cu=[0];for(let i=0;i<n;i++){const a=L[i],b=L[(i+1)%n];len+=hypot(a[0]-b[0],a[1]-b[1]);cu.push(len)}
    const m=max(8,round(len/ds)),Q=[];for(let i=0,j=0;i<m;i++){const d=len*i/m;while(cu[j+1]<d)j++;const a=L[j],b=L[(j+1)%n],t=(d-cu[j])/max(1e-9,cu[j+1]-cu[j]);Q.push(new T3.Vector2(mix(a[0],b[0],t),mix(a[1],b[1],t)))}
    for(let k=0;k<3;k++){const O=Q.map(q=>[q.x,q.y]);for(let i=0;i<m;i++){const a=O[(i+m-1)%m],b=O[(i+1)%m];Q[i].x=O[i][0]*.5+(a[0]+b[0])*.25;Q[i].y=O[i][1]*.5+(a[1]+b[1])*.25}}
    let A=0;for(let i=0;i<m;i++){const a=Q[i],b=Q[(i+1)%m];A+=a.x*b.y-b.x*a.y}if(abs(A)<h*h)continue;(A>0?outer:holes).push(Q)}
  const inside=(p,q)=>{let c=false;for(let i=0,j=q.length-1;i<q.length;j=i++)if((q[i].y>p.y)!==(q[j].y>p.y)&&p.x<(q[j].x-q[i].x)*(p.y-q[i].y)/(q[j].y-q[i].y)+q[i].x)c=!c;return c};
  return outer.map(o=>{const s=new T3.Shape(o);s.holes=holes.filter(k=>inside(k[0],o)).map(k=>new T3.Path(k));return s});
}
/* Facetten mit weichen Seiten und scharfen Kanten */
function crease(g,ang=34*D){
  g=g.index?g.toNonIndexed():g;const p=g.attributes.position.array,n=p.length/3,fn=new Float32Array(n),K=new Map(),key=new Int32Array(n/3*3),co=cos(ang);
  for(let i=0;i<n;i+=3){const a=i*3,ux=p[a+3]-p[a],uy=p[a+4]-p[a+1],uz=p[a+5]-p[a+2],vx=p[a+6]-p[a],vy=p[a+7]-p[a+1],vz=p[a+8]-p[a+2];
    const x=uy*vz-uz*vy,y=uz*vx-ux*vz,z=ux*vy-uy*vx,l=hypot(x,y,z)||1;fn[i]=x/l;fn[i+1]=y/l;fn[i+2]=z/l;
    for(let j=i;j<i+3;j++){const h=(Math.imul(round(p[j*3]*2e3),73856093)^Math.imul(round(p[j*3+1]*2e3),19349663)^Math.imul(round(p[j*3+2]*2e3),83492791));key[j]=h;const q=K.get(h);q?q.push(j):K.set(h,[j])}}
  const N=new Float32Array(n*3),wt=new Float32Array(n);
  for(let i=0;i<n;i+=3)for(let j=0;j<3;j++){const a=(i+j)*3,b=(i+(j+1)%3)*3,c=(i+(j+2)%3)*3,ux=p[b]-p[a],uy=p[b+1]-p[a+1],uz=p[b+2]-p[a+2],vx=p[c]-p[a],vy=p[c+1]-p[a+1],vz=p[c+2]-p[a+2];wt[i+j]=Math.acos(clamp((ux*vx+uy*vy+uz*vz)/((hypot(ux,uy,uz)*hypot(vx,vy,vz))||1),-1,1))}
  for(let j=0;j<n;j++){const i=j-j%3,a=fn[i],b=fn[i+1],c=fn[i+2];let x=0,y=0,z=0,cap=abs(c)>.9999?c:0;if(!cap)for(const v of K.get(key[j])){const k=v-v%3,w=wt[v];if(fn[k]*a+fn[k+1]*b+fn[k+2]*c>co){if(abs(fn[k+2])>.9999){cap=fn[k+2];break}x+=fn[k]*w;y+=fn[k+1]*w;z+=fn[k+2]*w}}if(cap){x=y=0;z=cap}const l=hypot(x,y,z)||1;N[j*3]=x/l;N[j*3+1]=y/l;N[j*3+2]=z/l}
  g.setAttribute('normal',new T3.BufferAttribute(N,3));return g;
}
const extr=(s,z0,z1,b=.05,seg=2)=>{const g=new T3.ExtrudeGeometry(s,{depth:z1-z0-2*b,bevelEnabled:b>0,bevelThickness:b,bevelSize:b,bevelOffset:-b,bevelSegments:seg,curveSegments:40});g.translate(0,0,z0+b);return crease(g)};
const lathe=(pts,seg=96,raw)=>{if(!raw){let A=0;pts.forEach((p,i)=>{const q=pts[(i+1)%pts.length];A+=p[0]*q[1]-q[0]*p[1]});if(A<0)pts=[...pts].reverse()}const g=new T3.LatheGeometry(pts.map(p=>new T3.Vector2(...p)),seg);g.rotateX(PI/2);return crease(g)};
/* Profil abrunden (Chaikin) */
const round2=(P,n=2)=>{for(;n--;){const Q=[P[0]];for(let i=0;i<P.length-1;i++){const a=P[i],b=P[i+1];Q.push([mix(a[0],b[0],.25),mix(a[1],b[1],.25)],[mix(a[0],b[0],.75),mix(a[1],b[1],.75)])}Q.push(P[P.length-1]);P=Q}return P};
const cyl=(r,z0,z1,seg=32,b=min(.05,r*.3))=>lathe([[0,z1],[r-b,z1],[r,z1-b],[r,z0]],seg);
const flat=(r1,r2,z,seg=128)=>new T3.RingGeometry(r1,r2,seg,1).translate(0,0,z).toNonIndexed();

/* Zahnräder */
function gearShape(Z,m,pin){const rp=Z*m/2,ha=m*(pin?.75:1.1),rf=rp-m*1.45,u=PI/Z,s=new T3.Shape(),
  pr=pin?[[rf,-.4],[rp,-.4],[rp+.45*ha,-.33],[rp+.8*ha,-.18],[rp+ha,0]]:[[rf,-.55],[rp,-.47],[rp+.5*ha,-.36],[rp+.85*ha,-.17],[rp+ha,0]],all=[...pr,...pr.slice(0,4).reverse().map(([r,a])=>[r,-a])];
  const P=[];for(let i=0;i<Z;i++)for(const[r,a]of all){const w=2*u*i+a*u;P.push(new T3.Vector2(r*cos(w),r*sin(w)))}s.setFromPoints(P);return s}
function wheel(Z,m,z0,z1,{n=5,hub=1,rim=.75,w=.5,curve=0}={}){const s=gearShape(Z,m),r2=Z*m/2-m*1.45-rim;
  for(let k=0;k<n;k++){const P=[],a0=2*PI*k/n,a1=2*PI*(k+1)/n,q=9;
    for(let i=0;i<=q;i++){const r=mix(hub,r2,i/q);P.push([r,a0+w/2/r+curve*i/q])}
    for(let i=1;i<36;i++)P.push([r2,mix(a0+w/2/r2,a1-w/2/r2,i/36)+curve]);
    for(let i=q;i>=0;i--){const r=mix(hub,r2,i/q);P.push([r,a1-w/2/r+curve*i/q])}
    const b1=a1-w/2/hub,b0=a0+w/2/hub;for(let i=1;i<14;i++)P.push([hub,mix(b1,b0,i/14)]);
    s.holes.push(new T3.Path(P.map(([r,a])=>new T3.Vector2(r*cos(a),r*sin(a)))))}
  return extr(s,z0,z1,.035,1)}
/* Phase von Rad B, damit es in Rad A (Drehung ra) kämmt */
const mesh=(A,ZA,ra,B,ZB)=>{const d=atan2(B[1]-A[1],B[0]-A[0]),fa=(d-ra)*ZA/2/PI;return d+PI-(.5-fa)*2*PI/ZB};

/* ───────── Maße (mm) ───────── */
const C=[0,0],T=[0,-7.8],m1=.16,m2=.15,m3=dE*2/88,mB=.18;
const d1=m1*45,d2=m2*42.5,bx=(()=>{const L=7.8,y=-(d1*d1-d2*d2+L*L)/(2*L);return[sqrt(d1*d1-y*y),y]})();
const dB=mB*42,B=[dB*cos(118*D),dB*sin(118*D)];

const api={ar:null};
function build(){
const cv=$('c'),gl=new T3.WebGLRenderer({canvas:cv,antialias:true,alpha:true,powerPreference:'high-performance'});
gl.setPixelRatio(min(devicePixelRatio||1,2));gl.toneMapping=T3.ACESFilmicToneMapping;gl.toneMappingExposure=1;
gl.shadowMap.enabled=true;gl.shadowMap.type=T3.PCFSoftShadowMap;
const sc=new T3.Scene(),cam=new T3.PerspectiveCamera(26,1,5,400);
{ /* Studio: dunkler Raum mit Softboxen, spiegelt sich in allem Metall */
  const e=new T3.Scene(),b=(x,y,z,w,h,i,c=0xffffff)=>{const o=new T3.Mesh(new T3.PlaneGeometry(w,h),new T3.MeshBasicMaterial({color:new T3.Color(c).multiplyScalar(i),side:2}));o.position.set(x,y,z);o.lookAt(0,0,0);e.add(o)};
  e.add(new T3.Mesh(new T3.SphereGeometry(40,24,16),new T3.MeshBasicMaterial({color:new T3.Color(0x66636a),side:1})));
  b(-9,9,17,15,7,5,0xfff4e8);b(13,-5,14,5,17,4.2,0xeaf0ff);b(2,-19,7,24,4,5.5);b(-20,-3,5,4,20,5,0xffe0d0);b(5,20,5,26,5,6);b(20,9,2,4,14,5);b(0,0,30,34,34,.62,0xf4f2f6);b(1,1,25,3,9,3.4);for(let i=0;i<7;i++){const a=i/7*2*PI+.3;b(24*cos(a),24*sin(a),-3+(i%2)*5,5,9,i%2?3.4:2,i%3?0xfff0e6:0xe6ecff)}
  const p=new T3.PMREMGenerator(gl);sc.environment=p.fromScene(e,.025).texture;p.dispose();
}
const key=new T3.DirectionalLight(0xfff1e2,1.9);key.position.set(-17,20,46);key.castShadow=true;key.shadow.mapSize.set(1536,1536);
Object.assign(key.shadow.camera,{left:-27,right:27,top:27,bottom:-27,near:5,far:90});key.shadow.bias=-.0006;key.shadow.normalBias=.07;key.shadow.radius=3;sc.add(key,key.target);

/* Oberflächen */
const tex=(w,h,draw,rep)=>{const c=document.createElement('canvas');c.width=w;c.height=h;draw(c.getContext('2d'),w,h);const t=new T3.CanvasTexture(c);t.colorSpace=T3.SRGBColorSpace;t.anisotropy=8;if(rep){t.wrapS=t.wrapT=T3.RepeatWrapping;t.repeat.set(rep,rep)}return t};
const perl=tex(512,512,(g,w)=>{g.fillStyle='#8a8d94';g.fillRect(0,0,w,w);const s=w/8;for(let j=-1;j<10;j++)for(let i=-1;i<10;i++){const x=(i+(j&1)/2)*s,y=j*s,q=g.createConicGradient(.6,x,y);[['#c9ccd3',0],['#8b8e96',.13],['#b4b7bf',.27],['#858890',.4],['#c9ccd3',.5],['#8b8e96',.63],['#b4b7bf',.77],['#858890',.9],['#c9ccd3',1]].forEach(([c,o])=>q.addColorStop(o,c));g.fillStyle=q;g.beginPath();g.arc(x,y,s*.68,0,7);g.fill();g.strokeStyle='#5b5d6455';g.lineWidth=2;g.stroke()}},.078);
const gen=tex(512,512,(g,w)=>{const s=w/4;for(let i=0;i<4;i++){const q=g.createLinearGradient(i*s,0,(i+1)*s,0);q.addColorStop(0,'#9b9da3');q.addColorStop(.12,'#d2d4d8');q.addColorStop(.6,'#fbfbfc');q.addColorStop(.97,'#c4c6cb');q.addColorStop(1,'#8b8d93');g.fillStyle=q;g.fillRect(i*s,0,s+1,w)}g.globalAlpha=.10;for(let i=0;i<900;i++){g.strokeStyle=i&1?'#fff':'#555';const y=Math.random()*w,n=floor(Math.random()*4);g.beginPath();g.ellipse((n+.5)*s,y,s*.5,s*.22,0,PI,2*PI);g.stroke()}},.115);
gen.rotation=-.62;
const st=(color,roughness,o={})=>new T3.MeshStandardMaterial({color,roughness,metalness:1,envMapIntensity:1.15,...o});
const M={steel:st(0xe4e6eb,.17),satin:st(0xb9bdc6,.4),gold:st(0xf6c470,.25),rose:st(0xf6c4a8,.17),caseM:st(0xf5c3a5,.15),blue:st(0x182a88,.24,{envMapIntensity:1.5}),cageB:st(0x7b7f8a,.32),plate:st(0x8f929b,.45,{map:perl}),bridge:st(0xd3d6dc,.3,{map:gen}),
  ruby:new T3.MeshPhysicalMaterial({color:0xb00022,roughness:.1,metalness:0,clearcoat:.6,envMapIntensity:.7,emissive:0x8a0016,emissiveIntensity:.35}),spring:st(0x9aa2b8,.25),hole:new T3.MeshStandardMaterial({color:0x140508,roughness:.7}),
  enamel:new T3.MeshPhysicalMaterial({color:0xfffaf3,roughness:.55,specularIntensity:.3,clearcoat:.12,clearcoatRoughness:.1,envMapIntensity:.55})};

/* Baugruppen */
const root=new T3.Group();sc.add(root);const G={},grp=(n,e,par=root,x=0,y=0,fade=true)=>{const g=new T3.Group();g.position.set(x,y,0);Object.assign(g.userData,{e,acc:new Map(),o:1,to:1,fade});par.add(g);return G[n]=g};
const add=(g,m,geo,x=0,y=0,z=0,r=0)=>{if(geo.index)geo=geo.toNonIndexed();if(r)geo.rotateZ(r);if(x||y||z)geo.translate(x,y,z);const A=g.userData.acc;A.has(m)||A.set(m,[]);A.get(m).push(geo);return geo};
const fuse=L=>{let n=0;L.forEach(g=>n+=g.attributes.position.count);const o=new T3.BufferGeometry();for(const[k,s]of[['position',3],['normal',3],['uv',2]]){const a=new Float32Array(n*s);let i=0;for(const g of L){a.set(g.attributes[k].array,i);i+=g.attributes[k].array.length}o.setAttribute(k,new T3.BufferAttribute(a,s))}return o};
const jewel=(g,x,y,z,r=.42,gold=true)=>{add(g,'ruby',lathe([[r*.2,z-.04],[r*.34,z+.03],[r*.9,z+.06],[r,z],[r,z-.2]],28),x,y);add(g,'steel',cyl(r*.2,z-.2,z+.03,14),x,y);if(gold)add(g,'gold',lathe([[r,z+.02],[r*1.08,z+.07],[r*1.36,z+.07],[r*1.45,z],[r*1.45,z-.2]],36),x,y)};
const screw=(g,x,y,z,r=.42,a=.6)=>{add(g,'satin',lathe([[r*1.02,z+.01],[r*1.3,z+.015],[r*1.34,z-.1]],26),x,y);add(g,'blue',lathe([[0,z+.17],[r*.8,z+.16],[r,z+.07],[r,z-.1]],26),x,y);add(g,'hole',new T3.BoxGeometry(r*1.75,r*.24,.02),x,y,z+.168,a)};
const sdf=(g,m,f,bb,h,z0,z1,b,ds)=>add(g,m,extr(outline(f,...bb,h,ds),z0,z1,b));

/* Gehäuse */
{const g=grp('case',-9,root,0,0,false);
add(g,'caseM',lathe([...round2([[18.62,-1.3],[18.62,4],[18.62,7],[18.75,7.7],[19.4,8.2],[20.2,8.25],[20.9,7.8],[21.1,6.9],[21.05,6.45]],3),...round2([[20.8,6.4],[20.8,6.15],[21.35,6.05],[21.65,5.3],[21.75,3],[21.6,.8],[21.2,.1],[20.9,0]],3),...round2([[20.85,-.05],[20.85,-.3],[20.75,-1.5],[19.7,-2.4],[17,-2.55],[0,-2.55]],3)].reverse(),144));
const lug=new T3.Shape();lug.moveTo(-3,4.6);lug.bezierCurveTo(2.2,5,5.6,3.6,6.8,-2.6);lug.quadraticCurveTo(6.5,-3.6,5.3,-3.2);lug.bezierCurveTo(4,-1.2,1,-.6,-3,-.6);
for(const s of[1,-1])for(const x of[-1,1]){const q=extr(lug,-1.35,1.35,.22,3);q.applyMatrix4(new T3.Matrix4().makeBasis(new T3.Vector3(0,s,0),new T3.Vector3(0,0,1),new T3.Vector3(s,0,0)));add(g,'caseM',q,x*9.4,s*19)}
const cr=extr(gearShape(34,.135),0,2.6,.3,3);cr.applyMatrix4(new T3.Matrix4().makeBasis(new T3.Vector3(0,1,0),new T3.Vector3(0,0,1),new T3.Vector3(1,0,0)));add(g,'caseM',cr,22.1,0,2.7);
const cs=cyl(1.1,0,1.4,28);cs.applyMatrix4(new T3.Matrix4().makeBasis(new T3.Vector3(0,1,0),new T3.Vector3(0,0,1),new T3.Vector3(1,0,0)));add(g,'gold',cs,21.2,0,2.7);
}
/* Platine */
{const g=grp('plate',-3,root,0,0,false);
sdf(g,'plate',cut(circ(0,0,18.45),circ(...B,6.95)),[-19,-19,19,19],.3,-1.1,0,.08,.36);
add(g,'cageB',flat(0,7.4,-1.05),...B);
sdf(g,'gold',ring(0,0,17.2,.12),[-18,-18,18,18],.12,-.02,.05,0,.5);
jewel(g,...T,.05,.42);jewel(g,...bx,.05,.4);
for(const a of[205,232,318,342,25,75])screw(g,15.6*cos(a*D),15.6*sin(a*D),.08,.46,a);
for(const s of[-1,1])add(g,'gold',lathe([[1.05,0],[1.05,.2],[.75,.5],[.75,6.6]],32,1),T[0]+s*11.6,T[1]);
for(const a of[25,75])add(g,'satin',cyl(.8,0,1.75,28),13.1*cos(a*D),13.1*sin(a*D));
for(const p of[[-12.9,3.4],[-1.1,14.2]])add(g,'satin',cyl(.8,0,1.6,28),...p);
}
/* Federhaus mit sichtbarer Zugfeder */
{const g=grp('barrel',4,root,...B);const s=gearShape(72,mB);s.holes.push(new T3.Path().absarc(0,0,5.75,0,2*PI,true));add(g,'gold',extr(s,.3,.72,.035,1));
add(g,'gold',lathe([[5.75,.72],[5.75,-.85],[0,-.85]],96,1));add(g,'gold',lathe([[5.95,-.9],[5.95,.3]],96,1));
sdf(g,'gold',uni(.5,ring(0,0,5.7,.28),cap(0,0,.42,5.7,0,.26),cap(0,0,.42,-2.85,4.94,.26),cap(0,0,.42,-2.85,-4.94,.26),circ(0,0,1.2)),[-6.4,-6.4,6.4,6.4],.12,.72,.92,.05);
const P=[],n=520;for(let i=0;i<=n;i++){const u=i/n,a=u*2*PI*9.5,r=u<.12?mix(1.1,2.2,u/.12):mix(2.2,5.45,((u-.12)/.88)**.8);P.push([r*cos(a),r*sin(a),cos(a),sin(a)])}
const v=[],w=[],uv=[];for(let i=0;i<n;i++){const a=P[i],b=P[i+1];for(const s of[1,-1]){const o=s*.055,q=[[a,o,-.7],[b,o,-.7],[b,o,.5],[a,o,.5]];for(const k of s>0?[0,1,2,0,2,3]:[0,2,1,0,3,2]){const[p,f,z]=q[k];v.push(p[0]+p[2]*f,p[1]+p[3]*f,z);w.push(s*p[2],s*p[3],0);uv.push(0,0)}}const q=[[a,-.055],[a,.055],[b,.055],[b,-.055]];for(const k of[0,1,2,0,2,3]){const[p,f]=q[k];v.push(p[0]+p[2]*f,p[1]+p[3]*f,.5);w.push(0,0,1);uv.push(0,0)}}
const sp=new T3.BufferGeometry();sp.setAttribute('position',new T3.Float32BufferAttribute(v,3));sp.setAttribute('normal',new T3.Float32BufferAttribute(w,3));sp.setAttribute('uv',new T3.Float32BufferAttribute(uv,2));add(g,'steel',sp);
add(g,'steel',cyl(.5,-.8,1.75,28));}
/* Kleinbodenrad, Minutenrad */
{const g=grp('third',4,root,...bx);add(g,'gold',wheel(75,m2,.36,.6,{n:5,hub:.95,rim:.62,w:.42}));add(g,'steel',extr(gearShape(10,m1,1),.62,1.5,.03,1));add(g,'steel',cyl(.2,-.1,1.75,16))}
{const g=grp('centre',7.5);add(g,'gold',wheel(80,m1,1.12,1.38,{n:5,hub:1.25,rim:.7,w:.5}));add(g,'steel',extr(gearShape(12,mB,1),.2,1.1,.03,1));add(g,'steel',cyl(.3,-.1,3,20))}
/* Räderwerkbrücke */
{const g=grp('bridge',11);
const big=both(circ(0,0,14.7),cut((a,b)=>-9,circ(...B,7.35)),(a,b)=>7.7-hypot(a-T[0],b-T[1]),(a,b)=>-(a*cos(20*D)-b*sin(-20*D)*.0)+.3,(a,b)=>-b-.9);
const f=cut(uni(1.6,big,cap(0,0,1.5,3,1.6,1.6),cap(...bx,.95,9.6,-2.2,1.15),cap(9.6,-2.2,1.15,11.6,1,1.8)),arcs(3.0,5.6,16*D,66*D,.7),arcs(7.4,10.2,6*D,34*D,.7),circ(0,0,.62));
sdf(g,'bridge',f,[-3,-7,15.5,15.5],.13,1.75,2.3,.11,.17);
add(g,'ruby',lathe([[.36,2.26],[.5,2.32],[.72,2.32],[.76,2.2]],36));add(g,'gold',lathe([[.74,2.3],[.8,2.38],[1.08,2.38],[1.14,2.28]],40));
jewel(g,...bx,2.32,.4);for(const a of[25,75])screw(g,13.1*cos(a*D),13.1*sin(a*D),2.32,.55,a);screw(g,9.7,-1.9,2.32,.36,.4);screw(g,8.4*cos(46*D),8.4*sin(46*D),2.32,.36,1.4);
const tx=tex(1024,1024,(c,w)=>{c.translate(0,w);c.scale(w/16,-w/16);c.fillStyle='#5b0f22';const s='Tourbillon',L=[...s];c.font='italic 500 1.9px "Bodoni Moda",Didot,Georgia,serif';const tot=L.reduce((q,l)=>q+c.measureText(l).width,0);let a=52*D+tot/2/11.9;for(const l of L){const W=c.measureText(l).width;a-=W/2/11.9;c.save();c.rotate(a);c.translate(11.35,0);c.rotate(-PI/2);c.scale(1,-1);c.fillText(l,-W/2,0);c.restore();a-=W/2/11.9}});
const pl=new T3.Mesh(new T3.PlaneGeometry(16,16).translate(8,8,0),new T3.MeshStandardMaterial({map:tx,transparent:true,roughness:.5,metalness:.2,depthWrite:false,polygonOffset:true,polygonOffsetFactor:-2}));pl.userData.tr=1;pl.position.z=2.312;pl.receiveShadow=true;g.add(pl);
}
{const g=grp('barrelBridge',13);sdf(g,'bridge',cut(uni(1.5,cap(-12.9,3.4,1.15,...B,.8),cap(-1.1,14.2,1.15,...B,.8),circ(...B,1.5))),[-15,1,2,16],.12,1.6,2.1,.1,.16);screw(g,-12.9,3.4,2.12,.5,.3);screw(g,-1.1,14.2,2.12,.5,1.9);screw(g,...B,2.12,.75,1.1)}
/* Zeigerwerk */
const mw=[1.19*1.02,1.19*1.02],dw=hypot(...mw),ma=dw*2/48,mb=dw*2/50;
{const g=grp('cannon',13);add(g,'steel',extr(gearShape(12,ma,1),2.5,2.85,.02,1));add(g,'steel',cyl(.24,2.3,7.95,20))}
{const g=grp('mw',14.5,root,...mw);add(g,'gold',wheel(36,ma,2.52,2.72,{n:4,hub:.35,rim:.16,w:.2}));add(g,'steel',extr(gearShape(10,mb,1),2.75,3.3,.02,1));add(g,'steel',cyl(.12,2.3,3.4,12))}
{const g=grp('hourW',16);const s=gearShape(40,mb);s.holes.push(new T3.Path().absarc(0,0,.3,0,2*PI,true));add(g,'gold',extr(s,2.95,3.2,.03,1));add(g,'steel',lathe([[.27,7.35],[.44,7.35],[.44,3.2]],28))}
/* Zifferring */
const wait=document.fonts?.load?Promise.race([Promise.all([document.fonts.load('italic 500 40px "Bodoni Moda"'),document.fonts.load('500 40px "Bodoni Moda"')]),new Promise(r=>setTimeout(r,2500))]).catch(()=>{}):Promise.resolve();
{const g=grp('dial',22,root,0,0);const S=2048,k=S/36.8;
const paint=c=>{c.setTransform(1,0,0,1,0,0);c.fillStyle='#fffdf8';c.fillRect(0,0,S,S);c.translate(S/2,S/2);
 for(let i=0;i<60;i++){c.save();c.rotate(i*6*D);c.fillStyle=i%5?'#2a1016':'#b3082f';if(i%5)c.fillRect(-.045*k,-18.0*k,.09*k,.55*k);else{c.beginPath();c.arc(0,-17.72*k,.2*k,0,7);c.fill()}c.restore()}
 c.fillStyle='#23090f';c.textAlign='center';c.textBaseline='middle';c.font=`500 ${1.72*k}px "Bodoni Moda",Didot,Georgia,serif`;
 'XII I II III IIII V VI VII VIII IX X XI'.split(' ').forEach((t,i)=>{c.save();c.rotate(i*30*D);c.translate(0,-16.35*k);if(i>3&&i<9)c.rotate(PI);c.scale(.92,1);c.fillText(t,0,.06*k);c.restore()})};
const cn=document.createElement('canvas');cn.width=cn.height=S;const c2=cn.getContext('2d');paint(c2);const t=new T3.CanvasTexture(cn);t.colorSpace=T3.SRGBColorSpace;t.anisotropy=8;wait.then(()=>{paint(c2);t.needsUpdate=true});
const q=new T3.Mesh(new T3.RingGeometry(15.25,18.4,160,1),M.enamel.clone());q.material.map=t;q.position.z=6.01;q.receiveShadow=true;q.userData.own=1;g.add(q);
add(g,'rose',lathe([[15.32,6.0],[15.2,6.1],[15.02,6.06],[15.0,5.5],[18.4,5.4]],160));}
/* Zeiger, gebläut */
{const g=grp('hour',37);sdf(g,'blue',cut(uni(.25,circ(0,0,.85),cap(0,0,.38,0,7.4,.26),ring(0,8.05,.78,.2),cap(0,8.8,.3,0,11.2,.04)),circ(0,0,.3)),[-1.2,-1.2,1.2,11.6],.06,7.05,7.27,.06,.08)}
{const g=grp('min',40);sdf(g,'blue',cut(uni(.22,circ(0,0,.7),cap(0,0,.32,0,11.6,.2),ring(0,12.2,.62,.17),cap(0,12.8,.24,0,16.6,.035)),circ(0,0,.15)),[-1,-1,1,17],.06,7.55,7.75,.055,.08);add(g,'gold',cyl(.36,7.6,8.0,28,.12))}

/* ───────── Tourbillon ───────── */
const tg=new T3.Group();tg.position.set(...T,0);root.add(tg);const cage=new T3.Group();tg.add(cage);
{const g=grp('fixed',6,tg);add(g,'gold',wheel(80,m3,2,2.24,{n:3,hub:1.35,rim:.55,w:.7}));
sdf(g,'satin',arcs(2.75,3.45,150*D,318*D,.3),[-4,-4,4,4],.1,0,2,.06);for(const a of[165,234,303])screw(g,3.1*cos(a*D),3.1*sin(a*D),2.24,.24,a)}
const E=[0,-dE],P=[0,-dE+dP],pil=[-30,90,210].map(a=>[5.85*cos(a*D),5.85*sin(a*D)]);
{const g=grp('cageLow',10,cage);add(g,'steel',extr(gearShape(10,m2,1),.3,.85,.03,1));add(g,'steel',cyl(.32,0,2.6,24));
sdf(g,'cageB',cut(uni(.4,ring(0,0,5.85,.24),...pil.map(p=>cap(0,0,.42,...p,.26)),cap(0,0,.36,...E,.32),cap(...E,.32,0,-5.8,.3),circ(0,0,.72),circ(...E,.55),circ(...P,.38)),circ(...E,.2)),[-6.6,-6.6,6.6,6.6],.1,2.55,2.82,.06,.13);
for(const p of pil){add(g,'steel',lathe([[.27,2.8],[.27,3.15],[.17,3.4],[.17,5.9]],22,1),...p)}
jewel(g,...E,2.83,.26);jewel(g,...P,2.83,.22);jewel(g,0,0,2.84,.26)}
{const g=grp('esc',14,cage,...E);const s=new T3.Shape(),Q=[];for(let i=0;i<15;i++)for(const[r,a]of[[.72*R,6],[.74*R,-5.2],[.8*R,-3.4],[R,0],[Rh,-4.5],[.95*R,-6.2],[.8*R,-9.4],[.735*R,-12.5]].slice(1)){const p=dir((a-0)*D-24*D*i,r);Q.push(new T3.Vector2(...p))}
s.setFromPoints(Q);for(let k=0;k<4;k++){const q=new T3.Path(),a=k*PI/2;q.absarc(0,0,.56*R,a+.17,a+PI/2-.17,false);q.absarc(0,0,.24*R,a+PI/2-.4,a+.4,true);q.closePath();s.holes.push(q)}
add(g,'steel',extr(s,3.02,3.24,.02,1));add(g,'steel',extr(gearShape(8,m3,1),1.92,2.5,.02,1));add(g,'steel',cyl(.13,1.8,3.75,16));add(g,'gold',cyl(.27,2.95,3.3,24))}
{const g=grp('fork',14,cage,...P);const rel=p=>[p[0],p[1]-dP],len=.95,mid=S=>{const c=rel(dir(S.a+W/2,R*1.03));return[c[0]+S.u[0]*.62,c[1]+S.u[1]*.62]};
const a=mid(inS),b=mid(outS);
sdf(g,'satin',cut(uni(.22,circ(0,0,.3),cap(0,0,.17,a[0],a[1],.17),cap(0,0,.17,b[0],b[1],.17),cap(0,0,.13,0,1.3,.09),cap(-.17,1.42,.1,-.15,1.74,.06),cap(.17,1.42,.1,.15,1.74,.06),cap(-.14,1.36,.1,.14,1.36,.1)),box(0,1.7,.088,.26)),[-1.7,-.9,1.7,2],.028,3.0,3.24,.03,.036);
for(const S of[inS,outS]){const l=rel(S.L),i=rel(S.I),s=new T3.Shape([l,i,[i[0]+S.u[0]*len,i[1]+S.u[1]*len],[l[0]+S.u[0]*len,l[1]+S.u[1]*len]].map(p=>new T3.Vector2(...p)));add(g,'ruby',extr(T3.ShapeUtils.isClockWise(s.getPoints())?new T3.Shape(s.getPoints().reverse()):s,2.92,3.34,.012,1))}
add(g,'steel',cyl(.11,2.7,3.75,16))}
{const g=grp('cock',17,cage);sdf(g,'rose',uni(.4,cap(...pil[0],.3,2.4,-3.6,.24),cap(2.4,-3.6,.24,...E,.34),cap(...E,.3,...P,.28)),[-1,-5,6.4,-1],.07,3.62,3.86,.05,.1);jewel(g,...E,3.87,.22);jewel(g,...P,3.87,.19)}
{const g=grp('roller',14,cage);add(g,'steel',lathe([[0,3.62],[.68,3.62],[.72,3.58],[.72,3.44],[.68,3.4],[0,3.4]],40));add(g,'steel',cyl(.13,2.75,4.2,18));const q=grp('pin',14,cage);add(q,'ruby',cyl(.078,2.98,3.41,16,.01),0,-rho)}
/* Unruh: Reif bleibt, Schenkel und Schrauben verwischen bei Tempo */
{const g=grp('rim',21,cage);add(g,'rose',lathe([[4.45,4.3],[4.45,4.78],[4.52,4.84],[4.9,4.84],[4.97,4.78],[4.97,4.3],[4.9,4.24],[4.52,4.24],[4.45,4.3]],128));add(g,'steel',cyl(.16,3.9,6.0,18));add(g,'gold',cyl(.5,5.1,5.5,28))}
const arms=new T3.Group();G.rim.add(arms);
const armG={rose:[extr(outline(uni(.6,...[0,1,2].map(i=>cap(0,0,.34,4.6*cos((i*120+90)*D),4.6*sin((i*120+90)*D),.2)),circ(0,0,.75)),-5,-5,5,5,.09,.12),4.42,4.64,.05)],gold:[]};
for(let i=0;i<18;i++){const a=(i*20+10)*D,q=lathe([[.001,.44],[.17,.42],[.2,.38],[.2,0],[.09,0],[.09,-.1]].reverse(),12);q.applyMatrix4(new T3.Matrix4().makeRotationY(PI/2));q.translate(4.97,0,4.54);q.rotateZ(a);armG.gold.push(q)}
const ghosts=[];for(const k in armG){const geo=fuse(armG[k].map(q=>q.index?q.toNonIndexed():q));for(let i=0;i<6;i++){const o=new T3.Mesh(geo,M[k].clone());o.userData.i=i;o.castShadow=i===0;o.receiveShadow=true;o.renderOrder=2;arms.add(o);ghosts.push(o)}}
/* Spirale */
const SN=460,spG=new T3.BufferGeometry(),spP=new Float32Array((SN+1)*8*3),spNm=new Float32Array((SN+1)*8*3);{const ix=[];for(let i=0;i<SN;i++)for(let s=0;s<4;s++){const a=i*8+s*2,b=a+8;ix.push(a,b,a+1,a+1,b,b+1)}spG.setIndex(ix);spG.setAttribute('position',new T3.BufferAttribute(spP,3).setUsage(35048));spG.setAttribute('normal',new T3.BufferAttribute(spNm,3).setUsage(35048))}
function coil(th){const tw=9.25*2*PI,ro=2.95,ri=.52,h=.028;let n=0;for(let i=0;i<=SN;i++){const u=i/SN,a=PI/2-tw*(1-u)+th*(1-u),r=ri+(ro-ri)*u+.045*th*sin(PI*u),c=cos(a),s=sin(a);
  const q=[[h,5.18,c,s,0],[h,5.44,c,s,0],[h,5.44,0,0,1],[-h,5.44,0,0,1],[-h,5.44,-c,-s,0],[-h,5.18,-c,-s,0],[-h,5.18,0,0,-1],[h,5.18,0,0,-1]];
  for(const[o,z,x,y,w]of q){spP[n]=(r+o)*c;spP[n+1]=(r+o)*s;spP[n+2]=z;spNm[n]=x;spNm[n+1]=y;spNm[n+2]=w;n+=3}}spG.attributes.position.needsUpdate=spG.attributes.normal.needsUpdate=true}
{const g=grp('hair',25,cage);const o=new T3.Mesh(spG,st(0x2338a8,.25,{side:2,envMapIntensity:1.5}));o.frustumCulled=false;o.castShadow=true;g.add(o)}
{const g=grp('cageTop',29,cage);const f=pil.map((p,i)=>{const a=(-30+i*120+34)*D;return[cap(0,0,.42,2.9*cos(a),2.9*sin(a),.24),cap(2.9*cos(a),2.9*sin(a),.24,...p,.3)]}).flat();
sdf(g,'steel',uni(.55,ring(0,0,5.85,.17),...f,circ(0,0,.85),...pil.map(p=>circ(...p,.42))),[-6.5,-6.5,6.5,6.5],.09,5.9,6.14,.07,.12);
jewel(g,0,0,6.16,.3);for(const p of pil)screw(g,...p,6.12,.24,p[0]);add(g,'gold',lathe([[0,5.95],[.2,5.95],[.2,5.12],[0,5.12]],16),0,2.98);
sdf(g,'blue',cap(0,5.9,.2,0,6.85,.03),[-.4,5.5,.4,7],.03,6.4,6.48,.015,.04);add(g,'blue',cyl(.13,6.1,6.46,14),0,5.95)}
{const g=grp('secs',32,tg);const S=1024,k=S/14.4,t=tex(S,S,c=>{c.fillStyle='#fffdf8';c.fillRect(0,0,S,S);c.translate(S/2,S/2);for(let i=0;i<60;i++){c.save();c.rotate(i*6*D);c.fillStyle=i%5?'#2a1016':'#b3082f';const w=i%5?.05:.13;c.fillRect(-w*k/2,-7.06*k,w*k,(i%5?.3:.5)*k);c.restore()}});
const q=new T3.Mesh(new T3.RingGeometry(6.52,7.2,128,1),M.enamel.clone());q.material.map=t;q.position.z=6.31;q.receiveShadow=true;g.add(q);add(g,'rose',lathe([[6.5,6.3],[6.44,6.36],[6.36,6.3],[6.36,6.12],[7.26,6.12],[7.26,6.3],[7.2,6.34],[7.14,6.3]],128));}
{const g=grp('tb',35,tg);sdf(g,'rose',uni(.9,circ(0,0,.86),cap(0,0,.4,6.6,.55,.3),cap(6.6,.55,.3,11.6,0,.9),cap(0,0,.4,-6.6,-.55,.3),cap(-6.6,-.55,.3,-11.6,0,.9)),[-13,-2,13,2],.09,6.58,6.98,.13,.12);
jewel(g,0,0,7.0,.46);for(const s of[-1,1]){screw(g,s*11.6,0,7.0,.5,s);add(g,'rose',cyl(.16,6.3,6.62,14),s*6.85,s*.5)}}

/* Netze backen */
for(const k in G){const g=G[k],u=g.userData;u.mats=[];for(const[m,L]of u.acc){const o=new T3.Mesh(fuse(L),u.fade?M[m].clone():M[m]);o.castShadow=k!=='case';o.receiveShadow=true;o.userData.m=m;g.add(o)}delete u.acc;if(u.fade)g.traverse(o=>{if(o.isMesh&&!ghosts.includes(o))u.mats.push(o)})}

/* ───────── Ansichten und Texte ───────── */
const ROT=['cageLow','esc','fork','roller','pin'],ALL=Object.keys(G),only=(...k)=>ALL.filter(g=>!k.includes(g));
const V={
 uhr:{t:[0,0,3],R:23.6,az:-.42,pol:.6,hide:[],tempo:1,cap:$('cap').textContent,tags:['dial','min','hour','barrel','cage','case'],
  ar:{t:[0,0],R:23.6,up:4,hide:[]}},
 dreh:{t:[...T,4.4],R:9.3,az:.38,pol:.72,hide:['min','hour'],tempo:1,cap:'Das Ankerradtrieb (8 Zähne) rollt auf dem festen Sekundenrad (80 Zähne) ab. So dreht sich das Gestell in 300 kleinen Schritten pro Minute.',tags:['tb','rim','hair','cage','esc','fixed'],
  ar:{t:T,R:8.2,up:.4,hide:only(...ROT,'fixed','cock','rim','hair','cageTop','secs')}},
 hemm:{t:[0,-2.7,3.1],R:3.85,ghost:{roller:.3},az:0,pol:.3,follow:1,hide:['min','hour','tb','secs','cageTop','hair','rim','cock','centre','barrel','barrelBridge','bridge','mw','hourW','cannon'],tempo:.05,cap:'Bei jedem Nulldurchgang löst die Unruh den Anker aus. Ein Zahn gleitet am Rubin entlang und gibt ihr dabei einen neuen Stoß.',tags:['esc','fork','inp','outp','roller','fixed'],
  ar:{t:T,R:6.6,up:.4,hide:only(...ROT,'fixed')}},
 werk:{t:[.3,.4,1],R:16.2,az:-.3,pol:.5,hide:['min','hour','bridge','barrelBridge','tb','secs','mw','hourW','cannon'],tempo:30,cap:'Die Zugfeder treibt über Minutenrad und Kleinbodenrad das Drehgestell an. Übersetzung: 80/10 · 75/10 = 60, also eine Umdrehung pro Minute.',tags:['barrel','centre','third','fixed','cage','plate'],
  ar:{t:[0,0],R:18.6,up:1.2,hide:['case','dial','min','hour','bridge','barrelBridge','tb','secs','mw','hourW','cannon']}}};
const N={ // Name, Gruppe, Ankerpunkt, Text
 dial:['Zifferring','dial',[11.9,11.9,6],'Ring aus weißem Emaille mit Minutenteilung. Die Mitte bleibt offen, damit das Werk sichtbar ist.'],
 min:['Minutenzeiger','min',[0,12.2,7.7],'Sitzt reibschlüssig auf der Achse des Minutenrads, deshalb lassen sich die Zeiger stellen.'],
 hour:['Stundenzeiger','hour',[0,8,7.2],'Das Zeigerwerk untersetzt ihn 12 : 1 gegenüber dem Minutenzeiger (36/12 · 40/10).'],
 barrel:['Federhaus','barrel',[-2.5,2.5,.9],'Hier ist die Zugfeder aufgewickelt, der Energiespeicher der Uhr. Eine Umdrehung dauert 6 Stunden.'],
 cage:['Drehgestell','cageTop',[-4.2,3.6,6.1],'Dreht sich mit Unruh, Anker und Ankerrad einmal pro Minute. Hängt die Uhr senkrecht, mitteln sich so die Gangfehler durch die Schwerkraft heraus. Breguet ließ das 1801 patentieren.'],
 case:['Krone','case',[24.2,0,3.4],'Zum Aufziehen der Zugfeder und zum Stellen der Zeiger.'],
 tb:['Tourbillonbrücke','tb',[9,.3,7],'Hält das obere Lager des Drehgestells. Zwei Säulen tragen sie über dem Gestell.'],
 rim:['Unruh','rim',[-4.7,0,4.8],'Der Taktgeber: 2,5 Schwingungen pro Sekunde mit 270° Amplitude. Mit den Schrauben am Reif wird das Trägheitsmoment eingestellt.'],
 hair:['Spirale','hair',[2,-1,5.4],'Die Rückstellfeder der Unruh. Ihr Rückstellmoment wächst proportional zum Winkel, daher ist die Schwingungsdauer kaum von der Amplitude abhängig.'],
  esc:['Ankerrad','esc',[0,-1.2,3.25],'15 Zähne. Pro Halbschwingung rückt es um einen halben Zahn weiter, also um 12°.'],
 fork:['Anker','fork',[0,.7,3.25],'Kippt zwischen zwei Anschlägen hin und her, insgesamt rund 13°, und gibt das Ankerrad im Takt der Unruh frei.'],
 inp:['Eingangspalette','fork',[inS.L[0]+inS.u[0]*.5,inS.L[1]-dP+inS.u[1]*.5,3.35],'Rubin: hart und reibungsarm. Hält den Zahn fest, bis die Unruh den Anker auslöst.'],
 outp:['Ausgangspalette','fork',[outS.I[0]+outS.u[0]*.5,outS.I[1]-dP+outS.u[1]*.5,3.35],'Das Gegenstück aus Rubin. Fällt die eine Palette ab, fängt die andere sofort den nächsten Zahn.'],
 roller:['Hebelscheibe','roller',[.45,.2,3.62],'Sitzt auf der Unruhwelle. Der rote Hebelstein darunter greift bei jedem Nulldurchgang in die Ankergabel.'],
 fixed:['Festes Sekundenrad','fixed',[-3.4,1.2,2.25],'80 Zähne, mit der Platine verschraubt. Es dreht sich nie, das Ankerradtrieb rollt darauf ab.'],
 centre:['Minutenrad','centre',[3.6,4.6,1.4],'80 Zähne, eine Umdrehung pro Stunde. Auf seiner Achse sitzt der Minutenzeiger.'],
 third:['Kleinbodenrad','third',[4.7,0,.6],'75 Zähne, eine Umdrehung in 7,5 Minuten. Es greift unten in das Trieb des Drehgestells.'],
 plate:['Platine','plate',[-10.5,-5,0],'Die Grundplatte, die alle Lager trägt. Das Muster heißt Perlage.']};
const EXTRA={uhr:['dial','hour','bridge','secs','cage','barrel','case'],dreh:['tb','cage','hair','rim','fork','esc','fixed'],werk:['barrel','centre','third','fixed','cage','plate'],hemm:null};
N.bridge=['Räderwerkbrücke','bridge',[11,6.4,2.3],'Trägt die oberen Rubinlager des Räderwerks. Der Streifenschliff heißt Genfer Streifen.'];
N.secs=['Sekundenring','secs',[-5,5,6.3],'Steht fest. Der blaue Pfeil am Drehgestell läuft darüber.'];

Object.assign(N,{
 gehaeuse:['Gehäuse','case',[0,0,0],'Hält das Werk, den Zifferring und die Krone.'],
 bb:['Federhausbrücke','barrelBridge',[0,0,0],'Hält das obere Lager des Federhauses.'],
 zw:['Zeigerwerk','mw',[0,0,0],'Kleines Getriebe unter den Zeigern. Es untersetzt die Drehung des Minutenzeigers 12 : 1 für den Stundenzeiger.'],
 cock:['Hemmungskloben','cock',[0,0,0],'Hält die oberen Lager von Anker und Ankerrad. Er dreht sich mit dem Gestell.'],
 pin:['Hebelstein','pin',[0,-.5,3.2],'Ein kleiner Rubinstift an der Unruhwelle. Er stößt den Anker an und bekommt von ihm den neuen Schwung.'],
 ruby:['Lagerstein','plate',[0,0,0],'Synthetischer Rubin. Die Zapfen der Stahlwellen laufen darin fast ohne Reibung und Verschleiß.'],
 screw:['Schraube, gebläut','plate',[0,0,0],'Stahl, auf etwa 300 °C erwärmt. Eine dünne Oxidschicht färbt ihn blau und schützt ihn etwas vor Rost.']});
const PART={case:'gehaeuse',barrelBridge:'bb',cannon:'zw',mw:'zw',hourW:'zw',cageLow:'cage',cageTop:'cage'};

/* ───────── Zustand ───────── */
const S={view:'uhr',tempo:1,play:!calm,ex:0,names:false,sound:false,pick:null,hit:null};
const now=()=>{const d=new Date();return(d.getHours()%12)*3600+d.getMinutes()*60+d.getSeconds()+d.getMilliseconds()/1000};
let t=now(),hand=0,ex=0,thOld=0,beat=0,W0=1,H0=1,clock=0,still=0;
const cg={az:-1.1,pol:1.0,R:12,t:new T3.Vector3(T[0],T[1],4),f:0},go={az:V.uhr.az,pol:V.uhr.pol,z:1,x:0,y:0,vx:0,vy:0},pan={x:0,y:0};
const ph3=mesh(T,10,PI/2,bx,75),phC=mesh(bx,10,ph3,C,80),phB=mesh(C,12,phC,B,72),phP=mesh([0,0],80,0,E,8),phM=mesh(C,12,0,mw,36),phH=mesh(mw,10,phM,C,40);
const esc0=escapement(0).a;

function pose(dt,rate){
  const e=escapement(t),g=(e.a-esc0)/10; // Drehgestell im Uhrzeigersinn
  cage.rotation.z=-g;G.third.rotation.z=ph3+g*10/75-0;G.centre.rotation.z=phC-g/60;G.barrel.rotation.z=phB+g/360;
  G.cageLow.children.forEach(o=>o.rotation.z=0);
  G.esc.rotation.z=-(e.a-30*D);G.fork.rotation.z=e.f;G.roller.rotation.z=G.pin.rotation.z=e.th;
  const mi=(t+hand)/3600*2*PI;G.min.rotation.z=-mi;G.hour.rotation.z=-mi/12;G.cannon.rotation.z=-mi;G.mw.rotation.z=phM+mi/3;G.hourW.rotation.z=phH-mi/12;
  let dth=e.th-thOld;if(rate*dt*F>.4)dth=PI*2/3;thOld=e.th;const bl=smooth((abs(dth)-.1)/.5);
  G.rim.userData.gh=[e.th,dth,bl];if(!G.hair.userData.off)coil(e.th);
  if(e.k!==beat){if(S.sound&&S.play&&rate<=1.5)tick(e.k&1);beat=e.k}
}
const vis=(m,o,k)=>{m.opacity=o;const tr=!!k||o<.995;if(m.transparent!==tr){m.transparent=tr;m.needsUpdate=true}m.depthWrite=!k&&o>.6};
const EZ=x=>x*.62;
function fades(dt){
  const xr=api.ar,hide=xr?V[S.view].ar.hide:V[S.view].hide,free=xr?0:smooth(S.ex*3);
  for(const k in G){const g=G[k],u=g.userData;g.position.z=u.e*ex*EZ(1);if(!u.fade){g.visible=!hide.includes(k);continue}
    u.to=hide.includes(k)&&!(S.view==='dreh'?0:free>.5)?0:1;if(!xr&&S.view==='dreh'&&(k==='min'||k==='hour'||k==='cannon'))u.to=0;u.to*=V[S.view].ghost?.[k]??1;
    const o=u.o+(u.to-u.o)*(1-exp(-dt*7));u.o=abs(o-u.to)<.004?u.to:o;g.visible=u.o>0;u.off=!g.visible;
    if(u.last!==u.o){u.last=u.o;for(const m of u.mats){vis(m.material,u.o,m.userData.tr);m.castShadow=!m.userData.tr&&u.o>.5}}}
  const[th,d,b]=G.rim.userData.gh||[0,0,0],o=G.rim.userData.o;
  for(const m of ghosts){const i=m.userData.i;m.rotation.z=th-d*i/6;m.visible=i===0||b>.02;vis(m.material,o*(i===0?mix(1,.3,b):b*.26))}
}
/* ───────── Kamera ───────── */
const Vt=new T3.Vector3(),Up=new T3.Vector3();let panel=0,side=0,top=0;
const wide=matchMedia('(orientation:landscape) and (min-width:600px)');
function size(){W0=innerWidth;H0=innerHeight;gl.setSize(W0,H0,false);cam.aspect=W0/H0;const p=$('panel').getBoundingClientRect(),h=document.querySelector('header').getBoundingClientRect();side=wide.matches?p.width+10:0;panel=side?0:H0-p.top-14;top=side?0:h.height-20;lineBox();api.ar?.size?.()}
function camera(dt){
  const v=V[S.view],k=1-exp(-dt*2.6),g=cage.rotation.z,sw=calm?0:still>2?min(1,(still-2)/3):0;
  let tx=v.t[0],ty=v.t[1],tz=v.t[2];if(v.follow){const c=cos(g),s=sin(g);tx=T[0]-v.t[1]*s;ty=T[1]+v.t[1]*c}
  const tall=S.view==='dreh'?11:S.view==='hemm'?4:12;tz+=ex*tall*(S.view==='dreh'?1.02:.9);
  if(v.follow&&cg.f>.98){cg.t.set(tx,ty,mix(cg.t.z,tz,k))}else cg.t.lerp(Vt.set(tx,ty,tz),k);cg.f=mix(cg.f,v.follow?1:0,k);if(!v.follow&&cg.f<.001)cg.f=0;
  const base=round((cg.az-go.az)/(2*PI));if(base)cg.az-=base*2*PI;
  if(!pts.size&&(go.vx||go.vy)){go.az+=go.vx*dt;go.pol=clamp(go.pol+go.vy*dt,.03,1.5);const f=exp(-dt*3.2);go.vx*=f;go.vy*=f;if(abs(go.vx)+abs(go.vy)<.02)go.vx=go.vy=0}
  const kr=still<1.5?1-exp(-dt*16):k;cg.az=mix(cg.az,go.az,kr);cg.pol=mix(cg.pol,go.pol,kr);
  const w=max(80,W0-side),h=max(80,H0-panel-top),fit=(v.R+ex*tall*.8*sin(cg.pol))*go.z/min(h/H0,w/H0);cg.R=mix(cg.R,fit,still<1.5?1-exp(-dt*12):k);
  let fa=((g%(2*PI))+3*PI)%(2*PI)-PI;const az=cg.az+fa*cg.f+sw*.13*sin(clock*.31),pol=clamp(cg.pol+sw*.06*sin(clock*.23+1),.02,1.52);
  const d=cg.R/Math.tan(cam.fov*D/2),sp=sin(pol),cp=cos(pol);
  cam.position.set(cg.t.x+d*sp*sin(az),cg.t.y-d*sp*cos(az),cg.t.z+d*cp);cam.up.set(-cp*sin(az),cp*cos(az),sp);cam.lookAt(cg.t);
  cam.near=max(1,d-60);cam.far=d+80;const q=1-exp(-dt*10);pan.x=mix(pan.x,go.x,q);pan.y=mix(pan.y,go.y,q);cam.setViewOffset(W0,H0,-side/2-pan.x,(panel-top)/2-pan.y,W0,H0);
}
/* ───────── Beschriftung ───────── */
let tags=[];
function lineBox(){$('lines').setAttribute('viewBox',`0 0 ${W0} ${H0}`)}
function setTags(){
  const L=S.names?[...(S.ex>.35&&EXTRA[S.view]||V[S.view].tags)]:[];if(S.pick&&!L.includes(S.pick))L.push(S.pick);
  const k=S.view+L.join();if(tags.k===k)return;const old=new Map(tags.map(q=>[q.i,q]));
  $('tags').innerHTML=L.map(i=>`<button data-n="${i}" aria-pressed="false">${N[i][0]}</button>`).join('');
  $('lines').innerHTML=L.map(()=>'<line/><circle r="4.5"/>').join('');
  tags=L.map((i,n)=>({i,b:$('tags').children[n],l:$('lines').children[n*2],c:$('lines').children[n*2+1],s:old.get(i)?.s||0,y:old.get(i)?.y??null}));tags.k=k;for(const q of tags){q.w=q.b.offsetWidth;q.h=q.b.offsetHeight}
}
function drawTags(dt){
  if(!tags.length)return;const x0=side+10,x1=W0-10,y0=side?14:top+4,y1=H0-(panel||14)-6,mx=(x0+x1)/2,h=tags[0].h,g=h+8;
  for(const q of tags){const hit=q.i===S.pick&&S.hit,o=hit?hit[0]:G[N[q.i][1]],p=hit?hit[1]:N[q.i][2];Vt.set(...p);o.updateWorldMatrix(true,false);Vt.applyMatrix4(o.matrixWorld).project(cam);q.x=(Vt.x+1)/2*W0;q.t=(1-Vt.y)/2*H0;if(!q.s||abs(q.x-mx)>26)q.s=q.x<mx?-1:1}
  for(const s of[-1,1]){const L=tags.filter(q=>q.s===s).sort((a,b)=>a.t-b.t);let y=y0;for(const q of L){q.g=clamp(q.t-h/2,y,max(y,y1-h));y=q.g+g}for(let i=L.length-1,m=y1-h;i>=0;i--){L[i].g=min(L[i].g,m);m=L[i].g-g}}
  for(const q of tags){q.y=q.y===null?q.g:mix(q.y,q.g,1-exp(-dt*9));const x=q.s<0?x0:x1-q.w;q.b.style.transform=`translate(${x.toFixed(1)}px,${q.y.toFixed(1)}px)`;const a=q.s<0?x+q.w:x;
    q.l.setAttribute('x1',a);q.l.setAttribute('y1',q.y+h/2);q.l.setAttribute('x2',q.x);q.l.setAttribute('y2',q.t);q.c.setAttribute('cx',q.x);q.c.setAttribute('cy',q.t)}
}
/* ───────── Teil antippen ───────── */
const ray=new T3.Raycaster(),nd=new T3.Vector2();
function probe(x,y){
  nd.set(x/W0*2-1,1-y/H0*2);ray.setFromCamera(nd,cam);const L=[];for(const k in G){const g=G[k];if(g.visible&&(!g.userData.fade||g.userData.o>.25))g.traverse(o=>{if(o.isMesh&&!(o.userData.i>0)&&!o.userData.tr)L.push(o)})}
  const h=ray.intersectObjects(L,false)[0];if(!h)return null;let g=h.object;while(!G[Object.keys(G).find(k=>G[k]===g)])g=g.parent;const k=ALL.find(k=>G[k]===g),m=h.object.userData.m,p=g.worldToLocal(h.point.clone());
  let n=PART[k]||k;if(k==='fork'&&m==='ruby')n=p.x<0?'inp':'outp';else if(k==='case'&&p.x>21.9)n='case';else if(m==='ruby'&&k!=='pin')n='ruby';else if(m==='blue'&&k!=='hour'&&k!=='min'&&k!=='cageTop')n='screw';
  return N[n]?{n,hit:[g,[p.x,p.y,p.z]],big:['plate','gehaeuse','dial'].includes(n)}:null;
}
function tapAt(x,y){let b=probe(x,y);if(!b||b.big)for(let i=0;i<7;i++){const r=i<3?12:20,a=i*2.1,q=probe(x+r*cos(a),y+r*sin(a));if(q&&!q.big){b=q;break}}
  if(!b||b.n===S.pick&&S.hit){S.pick=S.hit=null}else{S.pick=b.n;S.hit=b.hit;if(document.body.classList.contains('min'))$('fold').click()}setTags();caption()}
let glow=0;function shine(dt){glow+=dt;const p=S.pick&&N[S.pick],g=p&&(S.hit?S.hit[0]:G[p[1]]),only=S.hit&&/ruby|screw|inp|outp/.test(S.pick)?(S.pick==='screw'?'blue':'ruby'):null;for(const k in G){const u=G[k].userData;if(!u.fade)continue;const on=G[k]===g&&u.mats.length;if(!on&&!u.lit)continue;u.lit=mix(u.lit||0,on?.16+.07*sin(glow*4):0,1-exp(-dt*8));if(!on&&u.lit<.004)u.lit=0;for(const m of k==='rim'?[...u.mats,...ghosts]:u.mats)if(m.userData.m!=='ruby'&&m.material.emissive&&(!only||m.userData.m===only)){m.material.emissive.set(0xffb070);m.material.emissiveIntensity=u.lit}}}

/* ───────── Ticken ───────── */
let ac;const tick=o=>{if(!ac)return;const n=ac.currentTime;for(const[d,f,v]of[[0,o?5200:4600,.10],[.006,o?3300:2900,.16],[.013,o?6100:5600,.24]]){const b=ac.createBufferSource(),q=ac.createBiquadFilter(),g=ac.createGain();b.buffer=noise;q.type='bandpass';q.frequency.value=f;q.Q.value=7;g.gain.setValueAtTime(v,n+d);g.gain.exponentialRampToValueAtTime(.0006,n+d+.035);b.connect(q).connect(g).connect(ac.destination);b.start(n+d);b.stop(n+d+.04)}};let noise;

/* ───────── Schleife ───────── */
function step(dt){
  clock+=dt;still+=dt;let rate=S.play?S.tempo:0;
  if(S.play&&S.tempo===1){let lag=now()-t;if(lag<-.5||lag>=60){const k=floor(lag/60)*60;t+=k;hand-=k;lag-=k}if(lag>.03)rate=1+lag*2.2;hand=((hand+21600)%43200+43200)%43200-21600;hand*=exp(-dt*3);if(abs(hand)<.01)hand=0}
  t+=dt*rate;ex=abs(ex-S.ex)<.001?S.ex:mix(ex,S.ex,1-exp(-dt*6));
  pose(dt,rate);fades(dt);shine(dt);if(!api.ar?.camera?.(dt,ex))camera(dt);
}
const draw=dt=>{gl.render(sc,cam);drawTags(dt)};
let last=0,hold=false,fr=0,sum=0,eco=0;const loop=n=>{if(hold)return;const raw=n-last,dt=min(.08,raw/1000||.016);last=n;
  if(raw<250&&++fr>20){sum+=raw;if(fr===80){if(sum/60>26&&eco<2){eco++;gl.setPixelRatio(eco>1?1:min(devicePixelRatio||1,1.4));size();gl.shadowMap.autoUpdate=false}fr=sum=0}} // langsame Geräte entlasten
  if(eco)gl.shadowMap.needsUpdate=fr%3===0;step(dt);draw(dt);requestAnimationFrame(loop)};

/* ───────── Bedienung ───────── */
const press=(id,at,v)=>{for(const b of $(id).children)b.setAttribute('aria-pressed',b.dataset[at]===String(v))};
const caption=()=>{const c=$('cap'),n=S.pick&&N[S.pick];c.textContent=n?n[3]:V[S.view].cap;if(n){const b=document.createElement('b');b.textContent=n[0];c.prepend(b)}c.scrollTop=0;for(const q of tags)q.b.setAttribute('aria-pressed',q.i===S.pick)};
const setTempo=v=>{S.tempo=v;press('tempo','t',v)};
const setPlay=p=>{S.play=p;$('play').setAttribute('aria-label',p?'Anhalten':'Weiterlaufen');$('play').querySelector('path').setAttribute('d',p?'M8 5v14M16 5v14':'M8 5l11 7-11 7z')};
const tilt=()=>{go.pol=mix(V[S.view].pol,S.view==='hemm'?.9:1.12,smooth(S.ex*1.6))};
const home=()=>{const v=V[S.view];Object.assign(go,{az:v.az,z:1,x:0,y:0,vx:0,vy:0});tilt();still=2;api.ar?.home?.()};
const setView=(v,keep)=>{S.view=v;S.pick=S.hit=null;home();tilt();press('views','v',v);if(!keep)setTempo(V[v].tempo);setTags();caption();still=0;setTimeout(size,30)};
$('views').onclick=e=>{const v=e.target.dataset.v;v&&setView(v)};
$('tempo').onclick=e=>{const v=e.target.dataset.t;if(v){setTempo(+v);setPlay(true)}};
$('play').onclick=()=>setPlay(!S.play);
$('names').onclick=()=>{S.names=!S.names;S.pick=S.hit=null;$('names').setAttribute('aria-pressed',S.names);setTags();caption()};
$('tags').onclick=e=>{const n=e.target.dataset.n;if(n){S.pick=S.pick===n?null:n;S.hit=null;setTags();caption()}};
$('sound').onclick=()=>{S.sound=!S.sound;$('sound').setAttribute('aria-pressed',S.sound);if(S.sound){try{ac=ac||new(window.AudioContext||window.webkitAudioContext)();ac.resume();if(!noise){noise=ac.createBuffer(1,ac.sampleRate*.05,ac.sampleRate);const d=noise.getChannelData(0);for(let i=0;i<d.length;i++)d[i]=Math.random()*2-1}}catch{S.sound=false;$('sound').setAttribute('aria-pressed',false)}}};
const fillEx=()=>$('ex').style.setProperty('--x',S.ex*100+'%');
$('ex').oninput=e=>{S.ex=+e.target.value;fillEx();tilt();setTags()};
$('fold').onclick=()=>{const m=document.body.classList.toggle('min');$('fold').setAttribute('aria-expanded',!m);size()};
const pts=new Map();let two=null,tap=null,lastTap=null;
const pair=()=>{const[a,b]=[...pts.values()];return{d:hypot(a[0]-b[0],a[1]-b[1]),a:atan2(b[1]-a[1],b[0]-a[0]),x:(a[0]+b[0])/2,y:(a[1]+b[1])/2}};
cv.onpointerdown=e=>{try{cv.setPointerCapture(e.pointerId)}catch{}pts.set(e.pointerId,[e.clientX,e.clientY]);two=pts.size>1?pair():null;tap=pts.size===1?{x:e.clientX,y:e.clientY,t:e.timeStamp}:null;go.vx=go.vy=0;still=0};
cv.onpointermove=e=>{const p=pts.get(e.pointerId);if(!p)return;const dx=e.clientX-p[0],dy=e.clientY-p[1];p[0]=e.clientX;p[1]=e.clientY;still=0;
  if(tap&&hypot(e.clientX-tap.x,e.clientY-tap.y)>9)tap=null;
  if(pts.size>1){const n=pair();if(two){let da=n.a-two.a;da=atan2(sin(da),cos(da));zoom(two.d/max(20,n.d));go.az+=da;go.x+=n.x-two.x;go.y+=n.y-two.y}two=n}
  else if(!tap){const s=3.6/min(W0,H0,620),ds=max(.004,(e.timeStamp-(p[2]||0))/1000);p[2]=e.timeStamp;go.az-=dx*s;go.pol=clamp(go.pol-dy*s*.8,.03,1.5);go.vx=mix(go.vx,clamp(-dx*s/ds,-6,6),.35);go.vy=mix(go.vy,clamp(-dy*s*.8/ds,-4,4),.35);p[3]=e.timeStamp}};
cv.onpointerup=cv.onpointercancel=e=>{const p=pts.get(e.pointerId);pts.delete(e.pointerId);two=pts.size>1?pair():null;if(p&&p[3]&&e.timeStamp-p[3]>70||calm)go.vx=go.vy=0;
  if(tap&&e.type==='pointerup'&&e.timeStamp-tap.t<450){const x=e.clientX,y=e.clientY;if(lastTap&&e.timeStamp-lastTap.t<320&&hypot(x-lastTap.x,y-lastTap.y)<30){lastTap=null;S.pick=S.hit=null;home();setTags();caption()}else{lastTap={x,y,t:e.timeStamp};tapAt(x,y)}}tap=null};
const zoom=k=>{const o=go.z;go.z=clamp(go.z*k,.2,1.8);const f=o/go.z;go.x*=f;go.y*=f};
for(const n of['gesturestart','gesturechange','contextmenu'])document.addEventListener(n,e=>e.preventDefault(),{passive:false});
document.addEventListener('dblclick',e=>e.preventDefault());
cv.addEventListener('wheel',e=>{e.preventDefault();still=0;zoom(exp(clamp(e.deltaY,-120,120)*.0014))},{passive:false});
cv.onkeydown=e=>{const k={ArrowLeft:[-.15,0],ArrowRight:[.15,0],ArrowUp:[0,-.1],ArrowDown:[0,.1]}[e.key];if(k){e.preventDefault();go.az+=k[0];go.pol=clamp(go.pol+k[1],.03,1.5);still=0}else if(e.key==='+')zoom(.88);else if(e.key==='-')zoom(1.14);else if(e.key===' '){e.preventDefault();setPlay(!S.play)}};
addEventListener('resize',size);new ResizeObserver(size).observe($('panel'));
const hot=window.claude?.hot;hot?.snapshot?.(()=>({view:S.view,tempo:S.tempo,ex:S.ex,names:S.names,play:S.play}));
const begin=d=>{setPlay(d?.play??S.play);if(V[d?.view]){S.names=!!d.names;$('names').setAttribute('aria-pressed',S.names);S.ex=+d.ex||0;$('ex').value=S.ex;fillEx();setView(d.view,true);setTempo(d.tempo||1)}size();if(calm){cg.az=go.az;cg.pol=go.pol;cg.t.set(...V[S.view].t);cg.R=30}$('load').style.opacity=0;requestAnimationFrame(loop)};
Object.assign(api,{S,V,G,sc,cam,root,key,step,draw,cv,setView,go,pts,tapAt,size,T3,stop(){hold=true},get t(){return t},set t(v){t=v},gl});window.uhr=api;window.dispatchEvent(new Event('uhr'));
hot?.ready?hot.ready(begin):begin(hot?.data);
}
if(!T3)$('load').textContent='Die 3D-Bibliothek konnte nicht geladen werden. Bitte die Seite neu laden.';
else requestAnimationFrame(()=>setTimeout(()=>{try{build()}catch(e){console.error(e);$('load').textContent='Diese Ansicht braucht WebGL. Bitte in einem aktuellen Browser öffnen.'}},30));
}
