/* AR-Ansicht: erkennt den gedruckten Marker im Kamerabild und stellt die Uhr darauf.
   Die Bilderkennung (MindAR) läuft komplett auf dem Gerät, es wird nichts übertragen. */
const $=i=>document.getElementById(i), {max,min,exp,atan,hypot}=Math, mix=(a,b,k)=>a+(b-a)*k;
const MARKER=1.2;          // Durchmesser der Uhr im Verhältnis zur Markerbreite
const FOCAL=.8;            // Brennweite üblicher Handy-Hauptkameras, bezogen auf die lange Bildseite
let u=window.uhr, Mind=null, ctl=null, video=null, stream=null, feed=null, fctx=null, on=false, busy=false, lock=null, dims='';
let mind=null, seen=0, first=false, show=0, lost=0, fs=1, spin0=0, floor=null, dpr=1;
const P=[0,0,0], load=()=>Mind||(Mind=Promise.all([import('./lib/controller-mGt1s8dJ.js'),fetch('lib/marker.mind').then(r=>{if(!r.ok)throw Error('marker');return r.arrayBuffer()})]));

const say=(t,b)=>{$('art').textContent=t;$('argo').textContent=b||'Kamera starten';$('argo').disabled=false};
const open=()=>{if(on)return stop();$('arstart').hidden=false;load().catch(()=>{Mind=null})};
const shut=()=>{$('arstart').hidden=true;if(location.hash==='#ar')history.replaceState(null,'',location.pathname+location.search)};
$('arb').onclick=open;$('arno').onclick=shut;$('argo').onclick=start;

const go=()=>{video?.play()?.catch(()=>{})};
async function start(){
  if(busy)return go();busy=true;const T=u.T3;
  try{
    if(!isSecureContext||!navigator.mediaDevices?.getUserMedia)throw Object.assign(Error(),{name:'Unsicher'});
    $('argo').disabled=true;$('argo').textContent='Kamera wird gestartet …';
    stream=await navigator.mediaDevices.getUserMedia({audio:false,video:{facingMode:{ideal:'environment'},width:{ideal:1280},height:{ideal:720}}});
    video=document.createElement('video');video.id='cam';for(const a of['muted','autoplay','playsinline','webkit-playsinline','disablepictureinpicture'])video.setAttribute(a,'');
    video.muted=true;video.playsInline=true;video.controls=false;video.onloadedmetadata=go;document.body.prepend(video);video.srcObject=stream;go();
    // iPhone: play() meldet sich manchmal nie zurück. Deshalb nur auf das Bild warten und notfalls um ein Antippen bitten
    for(let n=0;!(video.videoWidth&&video.readyState>1);n++){
      await new Promise(r=>setTimeout(r,100));if(n%10===9)go();
      if(n===25){$('argo').disabled=false;$('argo').textContent='Hier tippen, um fortzufahren'}
      if(n>200)throw Object.assign(Error(),{name:'KeinBild'});
    }
    $('argo').disabled=true;
    $('argo').textContent='Bilderkennung wird geladen …';const[m,b]=await load();mind=b;
    const C=Object.values(m).find(f=>f?.prototype?.processVideo);
    P.q=new T.Quaternion();P.p=new T.Vector3();P.tq=new T.Quaternion();P.tp=new T.Vector3();P.C=C;
    if(!floor){floor=new T.Mesh(new T.CircleGeometry(1,48),new T.ShadowMaterial({opacity:.42}));floor.receiveShadow=true;u.sc.add(floor)}
    setup();on=true;show=0;seen=0;first=false;lost=0;floor.visible=true;dpr=u.gl.getPixelRatio();u.gl.setPixelRatio(min(dpr,1.5));
    document.body.classList.add('ar','lost');if(!document.body.classList.contains('min')&&innerHeight>innerWidth)$('fold').click();
    $('arb').setAttribute('aria-pressed',true);$('arb').lastChild.textContent='Ende';$('arb').setAttribute('aria-label','AR beenden');
    u.ar={camera,size,home:()=>{spin0=u.go.az}};u.setView(u.S.view,true);u.size();$('arstart').hidden=true;say($('art').dataset.t);
    try{lock=await navigator.wakeLock?.request('screen')}catch{}
  }catch(e){
    console.warn(e);end();say({NotAllowedError:'Die Kamera ist gesperrt. Erlaube sie in den Einstellungen des Browsers für diese Seite und tippe dann noch einmal.',NotFoundError:'Auf diesem Gerät wurde keine Kamera gefunden.',NotReadableError:'Die Kamera wird gerade von einer anderen App benutzt. Schließe sie und tippe noch einmal.',KeinBild:'Die Kamera liefert kein Bild. Schließe andere Apps und Tabs, die sie benutzen, lade die Seite neu und versuche es noch einmal, am besten in Safari.',Unsicher:'Hier ist die Kamera nicht erreichbar. Öffne die Seite in Safari oder Chrome über eine Adresse mit https.'}[e.name]||'Das hat nicht geklappt. Prüfe die Internetverbindung und tippe noch einmal.','Noch einmal versuchen');
  }
  busy=false;
}
$('art').dataset.t=$('art').textContent;

/* Erkennung für das aktuelle Bildformat einrichten (Hoch- und Querformat) */
function setup(){
  const vw=video.videoWidth,vh=video.videoHeight,k=min(1,640/max(vw,vh)),w=Math.round(vw*k/2)*2,h=Math.round(vh*k/2)*2;dims=vw+'x'+vh;
  try{ctl?.dispose()}catch{}
  feed=document.createElement('canvas');feed.width=w;feed.height=h;fctx=feed.getContext('2d',{willReadFrequently:true});fctx.drawImage(video,0,0,w,h);
  const c=ctl=new P.C({inputWidth:w,inputHeight:h,maxTrack:1,filterMinCF:.002,filterBeta:900,warmupTolerance:2,missTolerance:8,onUpdate:d=>{if(d.type==='updateMatrix'&&ctl===c)found(d.worldMatrix)}});
  P.f=FOCAL*max(w,h);c.projectionTransform=[[P.f,0,w/2],[0,P.f,h/2],[0,0,1]];
  const dm=c.addImageTargetsFromBuffer(mind).dimensions[0],T=u.T3;P.post=new T.Matrix4().makeTranslation(dm[0]/2,dm[1]/2,0);P.w=dm[0];
  c.dummyRun(feed);c.processVideo(feed);
}
function found(m){
  if(!m){seen=0;return}
  const T=u.T3,M=new T.Matrix4().fromArray(m).multiply(P.post),s=new T.Vector3();M.decompose(P.tp,P.tq,s);P.tp.divideScalar(P.w*s.x);
  if(!first||!seen&&lost>.6){P.p.copy(P.tp);P.q.copy(P.tq);first=true}seen=performance.now();lost=0;
}
/* Kamera der 3D-Szene so stellen, dass die Papierebene deckungsgleich ist */
function camera(dt,ex){
  const T=u.T3,v=u.V[u.S.view],a=v.ar,c=u.cam;
  if(video.readyState>1){if(video.videoWidth+'x'+video.videoHeight!==dims&&video.videoWidth)setup(),size();fctx.drawImage(video,0,0,feed.width,feed.height)}
  if(!seen)lost+=dt;const vis=first&&lost<.7;document.body.classList.toggle('lost',!vis);if(!vis&&lost>14)$('seekt').textContent='Geh näher heran, halte das Handy gerade über das Blatt und sorge für mehr Licht';else if(vis)$('seekt').textContent='Kamera von oben auf das Bild mit dem QR-Code halten';
  show=mix(show,vis?1:0,1-exp(-dt*(vis?5:9)));u.root.visible=floor.visible=show>.02;if(!first)return true;
  const q=1-exp(-dt*16);P.p.lerp(P.tp,q);P.q.slerp(P.tq,q);
  const e=1-exp(-dt*5);P.R=mix(P.R??a.R,a.R,e);P.x=mix(P.x??a.t[0],a.t[0],e);P.y=mix(P.y??a.t[1],a.t[1],e);P.z=mix(P.z??1,u.go.z,1-exp(-dt*12));P.s=mix(P.s??0,spin0-u.go.az,1-exp(-dt*12));
  const up=a.up+ex*(u.S.view==='uhr'?5.6:u.S.view==='werk'?1.9:0);P.u=mix(P.u??up,up,e);
  const k=2*P.R*P.z*(1+ex*.45)/(MARKER*max(.02,show*show*(3-2*show)));           // mm im Modell pro Markerbreite
  const M=new T.Matrix4().compose(P.p.clone().multiplyScalar(k),P.q,new T.Vector3(1,1,1)).multiply(new T.Matrix4().makeRotationZ(P.s)).multiply(new T.Matrix4().makeTranslation(-P.x,-P.y,P.u));
  M.invert().decompose(c.position,c.quaternion,new T.Vector3());
  floor.position.set(P.x,P.y,-P.u);floor.scale.setScalar(P.R*2.6);
  const d=P.p.length()*k;c.clearViewOffset();c.fov=2*atan(innerHeight/2/fs)*180/Math.PI;c.aspect=innerWidth/innerHeight;c.near=max(.5,d*.05);c.far=d*3+200;c.updateProjectionMatrix();
  return true;
}
function size(){if(!video?.videoWidth||!feed)return;const s=max(innerWidth/video.videoWidth,innerHeight/video.videoHeight);fs=P.f*(video.videoWidth/feed.width)*s}
function end(){try{ctl?.dispose()}catch{}ctl=null;stream?.getTracks().forEach(t=>t.stop());stream=null;video?.remove();video=null;try{lock?.release()}catch{}lock=null}
function stop(){
  on=false;end();u.ar=null;u.root.visible=true;floor.visible=false;u.gl.setPixelRatio(dpr);document.body.classList.remove('ar','lost');
  $('arb').setAttribute('aria-pressed',false);$('arb').lastChild.textContent='AR';$('arb').setAttribute('aria-label','Uhr auf dem Arbeitsblatt zeigen');if(document.body.classList.contains('min'))$('fold').click();u.setView(u.S.view,true);u.size();
}
document.addEventListener('visibilitychange',()=>{if(on&&!document.hidden)go()});
addEventListener('pointerdown',()=>{if(on&&video?.paused)go()},true);
const ready=()=>{u=window.uhr;if(location.hash==='#ar')open()};u?ready():addEventListener('uhr',ready,{once:true});
addEventListener('hashchange',()=>{if(location.hash==='#ar'&&!on)open()});
