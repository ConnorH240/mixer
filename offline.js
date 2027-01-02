// Offline mode: stands in for REAPER by answering the same requests mix.html already sends.
(()=>{
const realFetch=window.fetch.bind(window), $=id=>document.getElementById(id);
const clean=s=>String(s).replace(/[|;,~^\t\n]/g," "), lin=d=>Math.pow(10,d/20), db=v=>v>0?20*Math.log10(v):-150;
const fdb=x=>x>0?x*72-60:-150, U=60/72, clamp=x=>Math.max(0,Math.min(1,x));
const G=()=>[1,2,3,4,5,6].map(i=>({x:U,name:"Group "+i,color:"#8a979e"}));
const newGate=()=>({on:1,p:[.375,.75,.009,.1,.098]});
const gateValues=p=>[p[0]*80-80,p[1]*80,.1+p[2]*99.9,p[3]*1000,5+p[4]*1995];
const GATE_CODE=`registerProcessor("mixgate",class extends AudioWorkletProcessor{
  static get parameterDescriptors(){return ["on","thr","range","att","hold","rel"].map(name=>({name,defaultValue:0,automationRate:"k-rate"}))}
  constructor(){super();this.g=1;this.env=0;this.h=0;this.pk=0;this.n=0}
  process(inputs,outputs,p){
    const a=inputs[0], b=outputs[0], on=p.on[0]>.5;
    const t=Math.pow(10,p.thr[0]/20), low=Math.pow(10,-p.range[0]/20), hs=p.hold[0]*.001*sampleRate;
    const up=Math.exp(-1/(Math.max(.1,p.att[0])*.001*sampleRate)), down=Math.exp(-1/(Math.max(1,p.rel[0])*.001*sampleRate)), fall=Math.exp(-1/(.01*sampleRate));
    for(let i=0;i<128;i++){
      let x=0;for(let c=0;c<a.length;c++)x=Math.max(x,Math.abs(a[c][i]));
      this.pk=Math.max(this.pk*.9995,x);this.env=Math.max(x,this.env*fall);
      let goal=1;
      if(on){if(this.env>t)this.h=hs;else if(this.h>0)this.h--;else goal=low}
      this.g=goal+(this.g-goal)*(goal>this.g?up:down);
      for(let c=0;c<a.length;c++)b[c][i]=a[c][i]*this.g;
    }
    if(++this.n>=16){this.n=0;this.port.postMessage([-20*Math.log10(Math.max(this.g,.0001)),20*Math.log10(Math.max(this.pk,.00001))])}
    return true;
  }
})`;
let B=[],M,gateReady=false,mfx={},layer=[],mclip=0,gclip=[0,0,0,0,0,0];
const clipping=at=>playing&&Date.now()-at<300?1:0; // just long enough to see a single peak
let pre=1,removed=[],mmute=0,clip={},loopA=-1,loopB=-1,cur=0,at=0,ac,out,T=[],groups=G(),master=U,sel=1,playing=false,pos=0,t0=0,next=0,gen=0,live=[];

// ---- EQ, compressor and ducker values use the same 0..1 scale as the knobs
const hz=x=>20*Math.pow(1000,x), fx=f=>Math.log(f/20)/Math.log(1000), oct=x=>.01+x*3.99, W7=(1.9-.01)/3.99;
const NODE={0:"lowshelf",1:"highshelf",3:"lowpass",4:"highpass",5:"allpass",6:"notch",7:"bandpass",8:"peaking"};
const newEQ=()=>({on:1,b:[[4,0,80],[8,1,300],[8,1,800],[8,1,2000],[8,1,5000],[3,0,12000]].map(([t,e,f])=>({t,e,f:fx(f),g:.5,w:W7}))});
// sessions saved with four bands get the two new ones, flat, so they sound the same
function sixBands(s){
  if(s&&s.eq&&s.eq.b.length===4){const [a,b,c,d]=s.eq.b, n=newEQ().b;s.eq.b=[a,b,n[2],c,n[4],d]}
  return s;
}
const newComp=()=>({on:1,p:[.67,.16,.05,.1]});
const comp=p=>[p[0]*60-60,1+p[1]*19,p[2]*200,10+p[3]*990];
const duck=p=>[p[0]*60-60,p[1]*40,1+p[2]*199,20+p[3]*1980];
const tidy=b=>{if(b.t===3||b.t===4){b.g=.5;b.w=W7}};

// reverb return: a generated room response, rebuilt only when the size changes
const secs=v=>.3+v[0]*5.7, dampHz=v=>16000-v[1]*14000, preMs=v=>v[2]*200;
function room(t){
  const len=Math.round(secs(t.verb)*ac.sampleRate);
  if(t.len0===len)return;
  t.len0=len;
  const b=ac.createBuffer(2,len,ac.sampleRate);
  for(let c=0;c<2;c++){const d=b.getChannelData(c);for(let i=0;i<len;i++)d[i]=(Math.random()*2-1)*Math.pow(.001,i/len)}
  t.conv.buffer=b;
}
function setVerb(t){ // the reverb is built only for channels that use it
  if(!t.wet){
    if(!(t.rv>0))return;
    t.pre=ac.createDelay(1);t.conv=ac.createConvolver();t.damp=ac.createBiquadFilter();t.wet=ac.createGain();t.wet.gain.value=0;
    [t.dk,t.pre,t.conv,t.damp,t.wet,t.fader].reduce((a,b)=>(a.connect(b),b));
  }
  const set=(p,v)=>p.setTargetAtTime(v,ac.currentTime,.015);
  set(t.wet.gain,t.rv>0&&t.rvOn?lin(t.rv*60-48):0);room(t);
  set(t.pre.delayTime,preMs(t.verb)/1000);set(t.damp.frequency,dampHz(t.verb));
}
function setEQ(n,s){
  const set=(p,v)=>p.setTargetAtTime(v,ac.currentTime,.015);
  n.bands.forEach((f,i)=>{
    const b=s.eq&&s.eq.on&&s.eq.b[i];
    if(!b||!b.e){f.type="peaking";set(f.gain,0);return}
    f.type=NODE[b.t]||"peaking";
    const r=Math.pow(2,oct(b.w)), q=Math.sqrt(r)/(r-1);
    set(f.frequency,hz(b.f));set(f.gain,b.g*48-24);
    set(f.Q,b.t===3||b.t===4?db(q):q); // low and high pass take Q in dB
  });
  const c=s.comp&&s.comp.on?comp(s.comp.p):[0,1,3,250];
  set(n.cmp.threshold,c[0]);set(n.cmp.ratio,c[1]);set(n.cmp.attack,c[2]/1000);set(n.cmp.release,c[3]/1000);
}
function setGate(t){ // the gate sits between the gain and the EQ, and is built only when added
  if(!t.gate){if(t.gnode){t.trim.disconnect();t.gnode.disconnect();t.trim.connect(t.bands[0]);t.gnode=null}return}
  if(!gateReady)return;
  if(!t.gnode){
    t.gnode=new AudioWorkletNode(ac,"mixgate");
    t.gnode.port.onmessage=e=>{[t.gred,t.glvl]=e.data};
    t.trim.disconnect();t.trim.connect(t.gnode);t.gnode.connect(t.bands[0]);
  }
  const v=gateValues(t.gate.p);
  ["on","thr","range","att","hold","rel"].forEach((k,i)=>t.gnode.parameters.get(k).value=i?v[i-1]:t.gate.on);
}
function update(){
  const solo=T.some(t=>t.solo);
  for(const t of T){
    const set=(p,v)=>p.setTargetAtTime(v,ac.currentTime,.015);
    set(t.trim.gain,lin(t.gain));
    setGate(t);setEQ(t,t);
    if(t.bus!==t.group){t.panner.disconnect();t.panner.connect(B[t.group].input);t.bus=t.group}
    const g=t.group?groups[t.group-1].x:U;
    const off=t.mute||(t.group&&groups[t.group-1].mute)||(solo&&!t.solo)||t.x<=0||g<=0;
    set(t.fader.gain,off?0:lin(fdb(t.x)+fdb(g)));
    set(t.panner.pan,t.pan);
    setVerb(t);
  }
  groups.forEach((g,i)=>setEQ(B[i+1],g));setEQ(B[0],{});setEQ(M,mfx);
  out.gain.setTargetAtTime(master>0&&!mmute?lin(fdb(master)):0,ac.currentTime,.015);
}
// a mix bus: EQ then compressor, used for each group, for ungrouped channels and for the master
function makeBus(dest){
  const n={input:ac.createGain(),bands:[0,1,2,3,4,5].map(()=>ac.createBiquadFilter()),cmp:ac.createDynamicsCompressor(),an:ac.createAnalyser(),inp:ac.createAnalyser()};
  n.cmp.knee.value=0;n.an.fftSize=n.inp.fftSize=2048;
  [n.input,...n.bands,n.cmp,dest].reduce((a,b)=>(a.connect(b),b));
  n.cmp.connect(n.an);n.bands[5].connect(n.inp);
  return n;
}

const gateURL=()=>URL.createObjectURL(new Blob([GATE_CODE],{type:"text/javascript"}));
function audio(){
  if(!ac){
    if(navigator.audioSession)navigator.audioSession.type="playback";
    ac=new (window.AudioContext||window.webkitAudioContext)({sampleRate:44100});
    out=ac.createGain();out.connect(ac.destination);
    const split=ac.createChannelSplitter(2);out.connect(split);
    out.meters=[0,1].map(c=>{const a=ac.createAnalyser();a.fftSize=2048;split.connect(a,c);return a});
    M=makeBus(out);B=[0,1,2,3,4,5,6].map(()=>makeBus(M.input)); // all channels pass through one bus, so they stay in time
    if(ac.audioWorklet)ac.audioWorklet.addModule(gateURL()).then(()=>{gateReady=true;update()}).catch(()=>{});
  }
  ac.onstatechange=()=>{if(playing&&ac.state!=="running")ac.resume().catch(()=>{})}; // pick up again after an interruption
  ac.resume();
}
function makeTrack(file,info){
  const t={file,...info,name:file?clean(file.name.replace(/\.wav$/i,"")):"Reverb",color:"#8a979e",rv:0,rvOn:1,verb:[.25,.4,.1],x:U,mute:0,solo:0,pan:0,gain:0,group:0,eq:null,comp:null,gate:null,duck:null,dg:1,clip:0,gred:0,glvl:-150};
  t.trim=ac.createGain();t.bands=[0,1,2,3,4,5].map(()=>ac.createBiquadFilter());
  t.cmp=ac.createDynamicsCompressor();t.cmp.knee.value=0;
  t.dk=ac.createGain();t.an=ac.createAnalyser();t.an.fftSize=2048;t.fader=ac.createGain();t.panner=ac.createStereoPanner();
  [...t.bands,t.cmp,t.dk,t.fader,t.panner].reduce((a,b)=>(a.connect(b),b));
  t.dk.connect(t.an);t.inp=ac.createAnalyser();t.inp.fftSize=2048;t.bands[5].connect(t.inp);
  t.trim.connect(t.bands[0]);
  return t;
}

// ---- WAV files are read one second at a time, so long songs don't fill memory
async function header(file){
  const v=new DataView(await file.slice(0,65536).arrayBuffer());
  const id=o=>String.fromCharCode(v.getUint8(o),v.getUint8(o+1),v.getUint8(o+2),v.getUint8(o+3));
  if(id(0)!=="RIFF")throw 0;
  let o=12,h={};
  while(o+8<=v.byteLength){
    const n=v.getUint32(o+4,true);
    if(id(o)==="fmt "){h.fmt=v.getUint16(o+8,true);h.ch=v.getUint16(o+10,true);h.sr=v.getUint32(o+12,true);h.bits=v.getUint16(o+22,true);if(h.fmt===65534)h.fmt=v.getUint16(o+32,true)}
    if(id(o)==="data"){h.off=o+8;h.frame=h.ch*h.bits/8;h.len=Math.floor(Math.min(n,file.size-h.off)/h.frame);break}
    o+=8+n+(n&1);
  }
  if(!h.off||![16,24,32].includes(h.bits))throw 0;
  return h;
}
async function chunk(t,sec){
  const a=Math.round(sec*t.sr), n=Math.min(t.sr,t.len-a);
  if(n<=0)return null;
  const v=new DataView(await t.file.slice(t.off+a*t.frame,t.off+(a+n)*t.frame).arrayBuffer());
  const buf=ac.createBuffer(Math.min(2,t.ch),n,t.sr), step=t.bits/8;
  for(let c=0;c<buf.numberOfChannels;c++){
    const d=buf.getChannelData(c);
    for(let i=0,o=c*step;i<n;i++,o+=t.frame)
      d[i]=t.bits===16?v.getInt16(o,true)/32768
        :t.bits===24?((v.getUint8(o)|v.getUint8(o+1)<<8|v.getInt8(o+2)<<16))/8388608
        :t.fmt===3?v.getFloat32(o,true):v.getInt32(o,true)/2147483648;
  }
  return buf;
}
const looping=p=>loopB>loopA&&loopA>=0&&p<loopB;
function now(){
  if(!playing)return pos;
  const p=pos+Math.max(0,ac.currentTime-t0);
  return looping(pos)&&p>=loopB?loopA+(p-loopB)%(loopB-loopA):p;
}
function stop(){pos=now();playing=false;gen++;live.forEach(s=>s.stop());live=[]}
let busy=0;
async function pump(){
  const g=gen;
  if(!playing||busy===g+1)return;
  busy=g+1;
  while(g===gen&&at<ac.currentTime+2.5){
    const sec=Math.floor(cur), off=cur-sec, loop=looping(cur), len=Math.min(1-off,loop?loopB-cur:1);
    const bufs=await Promise.all(T.map(t=>chunk(t,sec)));
    if(g!==gen)break;
    if(!loop&&bufs.every(b=>!b)){if(at<=ac.currentTime){stop();pos=0}break}
    const late=Math.max(0,ac.currentTime-at);
    bufs.forEach((b,i)=>{
      if(!b||late>=len||off+late>=b.duration)return;
      const s=ac.createBufferSource();s.buffer=b;s.connect(T[i].trim);s.start(at+late,off+late,len-late);
      live.push(s);s.onended=()=>live.splice(live.indexOf(s)>>>0,1);
    });
    at+=len;cur+=len;
    if(loop&&cur>=loopB-1e-6)cur=loopA;
  }
  if(busy===g+1)busy=0;
}
function play(){ // start on a whole chunk boundary plus the leftover
  audio();playing=true;gen++;t0=ac.currentTime+.4;cur=pos;at=t0;pump();
}
setInterval(pump,200);

const samples=new Float32Array(2048);
const peak=a=>{a.getFloatTimeDomainData(samples);return db(samples.reduce((m,v)=>Math.max(m,Math.abs(v)),0))};
// channel meter level, before or after the fader
const level=t=>peak(t.an)+(pre?0:db(t.fader.gain.value));
setInterval(()=>{ // clip lights and ducker
  if(playing){
    for(const t of T)if(level(t)>-.05)t.clip=Date.now();
    B.slice(1).forEach((n,i)=>{if(peak(n.an)>-.05)gclip[i]=Date.now()});
    if(out.meters.some(a=>peak(a)>-.05))mclip=Date.now();
  }
  for(const t of T){
    const d=t.duck;let goal=1,time=.1;
    if(d){
      const [th,depth,att,rel]=duck(d.p);
      if(playing&&peak(d.src.an)>th)goal=lin(-depth);
      time=(goal<t.dg?att:rel)/3000;
    }
    t.dg=goal;t.dk.gain.setTargetAtTime(goal,ac.currentTime,time);
  }
},25);

// ---- export: render the whole song with the current mix, faster than it plays
const PRE=.2; // silence at the start while the settings settle; cut from the file
async function render(progress,cancelled){
  const rate=44100, dur=Math.max(...T.map(t=>t.len/t.sr));
  const tail=Math.max(.1,...T.map(t=>t.rv>0&&t.rvOn?secs(t.verb)+.2:0));
  const frames=Math.ceil((PRE+dur+tail)*rate);
  const off=new (window.OfflineAudioContext||window.webkitOfflineAudioContext)(2,frames,rate);
  if(off.audioWorklet&&gateReady)await off.audioWorklet.addModule(gateURL());
  // build a second copy of the mixer on the offline context, then put the live one back
  const live_=[ac,out,T,B,M,mmute];let mix;
  try{
    ac=off;out=off.createGain();out.connect(off.destination);mmute=0;
    M=makeBus(out);B=[0,1,2,3,4,5,6].map(()=>makeBus(M.input));
    const from=live_[2];
    T=from.map(t=>{
      const c=makeTrack(t.file,{fmt:t.fmt,ch:t.ch,sr:t.sr,bits:t.bits,off:t.off,len:t.len,frame:t.frame});
      for(const k of ["rv","rvOn","verb","x","mute","solo","pan","gain","group","eq","comp","gate"])c[k]=t[k];
      return c;
    });
    from.forEach((t,i)=>{if(t.duck)T[i].duck={src:T[from.indexOf(t.duck.src)],p:t.duck.p}});
    update();mix=T;
  }finally{[ac,out,T,B,M,mmute]=live_}

  let fed=0;
  const feed=async upto=>{
    while(fed<Math.min(upto,dur)){
      const sec=fed++, bufs=await Promise.all(mix.map(t=>chunk(t,sec)));
      bufs.forEach((b,i)=>{if(!b)return;const s=off.createBufferSource();s.buffer=b;s.connect(mix[i].trim);s.start(PRE+sec)});
    }
  };
  const ducking=mix.filter(t=>t.duck);
  const step=(ducking.length?1152:43904)/rate; // duckers need checking as often as they are live
  let failed;const failure=new Promise((_,no)=>failed=no);
  const stopAt=n=>off.suspend(n*step).then(async()=>{
    if(cancelled())return;
    for(const t of ducking){
      const [th,depth,att,rel]=duck(t.duck.p), goal=peak(t.duck.src.an)>th?lin(-depth):1;
      t.dk.gain.setTargetAtTime(goal,off.currentTime,(goal<t.dg?att:rel)/3000);t.dg=goal;
    }
    progress(Math.min(.99,n*step*rate/frames));
    await feed(n*step+2);
    if((n+1)*step*rate<frames)stopAt(n+1);
    off.resume();
  }).catch(failed);
  await feed(3);
  stopAt(1);
  return Promise.race([off.startRendering(),failure]);
}
function wav(buf){ // 24-bit stereo
  const skip=Math.round(PRE*buf.sampleRate), n=buf.length-skip, size=n*6;
  const v=new DataView(new ArrayBuffer(44+size));
  const text=(o,s)=>[...s].forEach((c,i)=>v.setUint8(o+i,c.charCodeAt(0)));
  text(0,"RIFF");v.setUint32(4,36+size,true);text(8,"WAVEfmt ");v.setUint32(16,16,true);v.setUint16(20,1,true);v.setUint16(22,2,true);
  v.setUint32(24,buf.sampleRate,true);v.setUint32(28,buf.sampleRate*6,true);v.setUint16(32,6,true);v.setUint16(34,24,true);text(36,"data");v.setUint32(40,size,true);
  const ch=[buf.getChannelData(0),buf.getChannelData(1)];let o=44,over=false;
  for(let i=skip;i<buf.length;i++)for(let c=0;c<2;c++){
    let x=ch[c][i];if(x>1||x<-1){over=true;x=x>0?1:-1}
    const s=Math.round(x*8388607);
    v.setUint8(o,s&255);v.setUint8(o+1,s>>8&255);v.setUint8(o+2,s>>16&255);o+=3;
  }
  return {file:new File([v.buffer],"mix.wav",{type:"audio/wav"}),over};
}
function share(file){
  if(navigator.canShare&&navigator.canShare({files:[file]})){navigator.share({files:[file]}).catch(()=>{});return}
  const a=document.createElement("a");a.href=URL.createObjectURL(file);a.download=file.name;a.click();
}
async function exportMix(){
  if(!T.length){alert("Open a song first.");return}
  if(T.some(t=>t.solo)&&!await ask("A channel is soloed, so only soloed channels will be in the file. Export anyway?","Export"))return;
  stop();
  const box=document.createElement("div");box.className="sheet";box.style.zIndex=9;
  box.innerHTML='<div style="text-align:center;margin-top:22vh"><h2>Exporting your mix</h2><p></p><button class="go" hidden>Save mix file</button> <button class="no">Cancel</button></div>';
  document.body.appendChild(box);
  const [title,line,go,no]=["h2","p",".go",".no"].map(q=>box.querySelector(q));
  let cancelled=false;no.onclick=()=>{cancelled=true;box.remove()};
  line.textContent="0 %";
  try{
    const buf=await render(x=>line.textContent=Math.round(x*100)+" %",()=>cancelled);
    if(cancelled)return;
    const {file,over}=wav(buf);
    title.textContent="Your mix is ready";no.textContent="Close";
    line.textContent=over?"It went over 0 dB and clipped. Lower the master fader and export again for a clean file.":"WAV, stereo, "+(file.size/1e6).toFixed(0)+" MB";
    go.hidden=false;go.onclick=()=>share(file); // a fresh tap, which the iPad requires before it can save
  }catch(e){
    title.textContent="Export didn’t finish";no.textContent="Close";
    line.textContent="The iPad may be low on memory. Close other apps and try again.";
    console.warn(e);
  }
}

// ---- save and open
function save(){
  const data={v:1,mfx,layer:layer.map(v=>typeof v==="string"?v:T.indexOf(v)),removed,mmute,loop:[loopA,loopB],pos:now(),master,groups,tracks:T.map(t=>({rvOn:t.rvOn,rv:t.rv,verb:t.verb,file:t.file.name,name:t.name,color:t.color,x:t.x,mute:t.mute,solo:t.solo,pan:t.pan,gain:t.gain,group:t.group,eq:t.eq,comp:t.comp,gate:t.gate,duck:t.duck&&{src:T.indexOf(t.duck.src),p:t.duck.p}}))};
  const file=new File([JSON.stringify(data)],"mix-session.json",{type:"application/json"});
  if(navigator.canShare&&navigator.canShare({files:[file]})){navigator.share({files:[file]}).catch(()=>{});return}
  const a=document.createElement("a");a.href=URL.createObjectURL(file);a.download=file.name;a.click();
}
async function open(list){
  const files=[...list], json=files.find(f=>/\.json$/i.test(f.name)), wavs=files.filter(f=>/\.wav$/i.test(f.name));
  wavs.sort((a,b)=>a.name.localeCompare(b.name,undefined,{numeric:true}));
  let data;
  try{if(json)data=JSON.parse(await json.text())}catch(e){alert("That session file can't be read.");return}
  stop();pos=0;
  if(wavs.length){
    loopA=loopB=-1;removed=[];T.forEach(t=>t.panner.disconnect());T=[];groups=G();master=U;mmute=0;mfx={};layer=[];mclip=0;gclip=[0,0,0,0,0,0];
    const bad=[];
    for(const f of wavs){try{T.push(makeTrack(f,await header(f)))}catch(e){bad.push(f.name)}}
    if(bad.length)alert("Couldn't read: "+bad.join(", "));
  }
  if(data){
    data.tracks=data.tracks.filter(s=>s.file!=="*reverb");
    const left=[...T], order=[], missing=[];
    for(const s of data.tracks){
      const i=left.findIndex(t=>t.file.name===s.file);
      if(i<0){missing.push(s.file);order.push(null);continue}
      const t=left.splice(i,1)[0], {file,duck,...rest}=s;
      Object.assign(t,rest);t.duck=null;order.push(t);
    }
    data.tracks.forEach((s,i)=>{const t=order[i],src=s.duck&&order[s.duck.src];if(t&&src)t.duck={src,p:s.duck.p}});
    removed=data.removed||[];
    left.filter(t=>removed.includes(t.file.name)).forEach(t=>t.panner.disconnect());
    T=[...order.filter(Boolean),...left.filter(t=>!removed.includes(t.file.name))];
    mfx=data.mfx||{};
    layer=(data.layer||[]).map(v=>typeof v==="string"?v:order[v]).filter(v=>v&&(typeof v==="string"||T.includes(v)));
    [mfx,...data.groups,...order].forEach(sixBands);
    groups=data.groups;master=data.master;mmute=data.mmute||0;[loopA,loopB]=data.loop||[-1,-1];pos=data.pos||0;
    if(missing.length)alert("Select these audio files together with the session: "+missing.join(", "));
  }
  update();
}

// ---- the same commands mix_bridge.lua handles
function command(key,val){
  if(key==="sel"){sel=+val;return}
  if(key==="bank")return;
  if(key==="pre"){pre=+val;return}
  let m=key.match(/^(dca|gname|gcolor)(\d)$/);
  if(m){const g=groups[m[2]-1];if(m[1]==="dca")g.x=+val;else if(m[1]==="gname")g.name=clean(val);else g.color="#"+val;return}
  if(key==="autosort"){const n=t=>{const m=t.name.match(/^\s*(\d+)/);return m?+m[1]:1e9};T.sort((a,b)=>n(a)-n(b));return}
  if(key==="master"){master=+val;return}
  if(key==="mmute"){mmute=+val;return}
  const gm=key.match(/^gmute(\d)$/);if(gm){groups[gm[1]-1].mute=+val;return}
  if(key==="resetall"){T.forEach(reset);return}
  if(key==="resetgroups"){T.forEach(t=>t.group=0);groups=G();return}
  if(key==="layer"){layer=val.split(".").map(v=>v[0]==="g"?v:T[v-1]).filter(Boolean);return}
  if(key==="resetcolors"){T.forEach(t=>t.color="#8a979e");groups.forEach(g=>g.color="#8a979e");return}
  const i=val.indexOf(":"), n=+val.slice(0,i), v=val.slice(i+1), x=+v, t=n===1000?mfx:n>1000?groups[n-1001]:T[n-1];
  if(key==="loop"){
    const was=playing;stop();
    if(x===1){loopA=pos;loopB=-1}
    else if(x===2){if(pos>Math.max(0,loopA)+.2){loopA=Math.max(0,loopA);loopB=pos;pos=loopA;play();return}}
    else loopA=loopB=-1;
    if(was)play();return;
  }
  if(key==="skip"){const was=playing;stop();pos=Math.max(0,pos+x);if(was)play();return}
  if(!t)return;
  if(key==="addgate"){t.gate=t.gate||newGate();return}
  if(key==="resetgate"){if(t.gate)t.gate=newGate();return}
  if(key==="gton"){if(t.gate)t.gate.on=x;return}
  if(/^gt\d$/.test(key)){if(t.gate)t.gate.p[key[2]]=x;return}
  if(key==="remove"){
    if(v==="verb"){ // take the reverb's nodes out of the channel
      if(t.wet){t.dk.disconnect(t.pre);t.wet.disconnect();t.pre=t.conv=t.damp=t.wet=null;t.len0=0}
      t.rv=0;t.rvOn=1;t.verb=[.25,.4,.1];
    }else t[v]=null;
    return;
  }
  const k=key.match(/^([fmsectzbd])(\d+)$/);
  if(k){
    const p=+k[2], b=t.eq&&t.eq.b[k[1]==="e"?Math.floor(p/3):p];
    switch(k[1]){
      case "f":t.x=x;break;
      case "m":t.mute=x;break;
      case "s":t.solo=x;break;
      case "e":if(b)b["fgw"[p%3]]=clamp(x);break;
      case "c":if(t.comp)t.comp.p[p]=x;break;
      case "t":if(b){b.t=x;tidy(b)}break;
      case "z":if(b)b.g=.5;break;
      case "b":if(b){b.e=x;if(x)tidy(b)}break;
      case "d":if(t.duck)t.duck.p[p]=x;
    }
  }else if(key==="pan")t.pan=x;
  else if(key==="gain")t.gain=x;
  else if(key==="rv")t.rv=x;
  else if(key==="rvon")t.rvOn=x;
  else if(/^v\d$/.test(key))t.verb[key[1]]=x;
  else if(key==="name")t.name=clean(v);
  else if(key==="color")t.color="#"+v;
  else if(key==="group")t.group=x;
  else if(key==="move"){if(T[n-1+x]){T.splice(n-1,1);T.splice(n-1+x,0,t)}}
  else if(key==="addeq")t.eq=t.eq||newEQ();
  else if(key==="addcomp")t.comp=t.comp||newComp();
  else if(key==="reseteq")reset(t);
  else if(key==="del"){
    T.splice(n-1,1);removed.push(t.file.name);t.panner.disconnect();
    T.forEach(q=>{if(q.duck&&q.duck.src===t)q.duck=null});
  }
  else if(key==="resetcomp"){if(t.comp)t.comp=newComp()}
  else if(key==="eqon"){if(t.eq)t.eq.on=x}
  else if(key==="cpon"){if(t.comp)t.comp.on=x}
  else if(key==="duck"){
    const src=T[x-1];
    if(!src)t.duck=null;
    else if(src!==t&&!(src.duck&&src.duck.src===t))t.duck={src,p:t.duck?t.duck.p:[.5,.3,.05,.14]};
  }
  else if(key==="addverb"){if(!(t.rv>0||t.wet)){t.rv=.6;t.rvOn=1}}
  else if(key==="resetverb"){t.rv=.6;t.rvOn=1;t.verb=[.25,.4,.1]}
  else if(key==="copy"){
    const data=x===1?t.eq&&{eq:t.eq}:x===2?t.comp&&{comp:t.comp}:x===4?t.gate&&{gate:t.gate}:(t.rv>0||t.wet)&&{rv:t.rv,rvOn:t.rvOn,verb:t.verb};
    if(data)clip[x]=JSON.stringify(data);
  }
  else if(key==="paste"&&clip[x])Object.assign(t,JSON.parse(clip[x]));
}
function reset(t){if(t.eq)t.eq=newEQ()}

const eqMini=s=>s.eq?s.eq.on+":"+s.eq.b.map(b=>[b.t,b.e,hz(b.f).toFixed(1),(b.g*48-24).toFixed(1),oct(b.w).toFixed(2)].join("/")).join("_"):"";
// compressor strip meter: state, level going in, threshold
const compMini=(s,n)=>[(s.comp?(s.comp.on?(playing?Math.abs(n.cmp.reduction):0):-2):-1).toFixed(1),(s.comp&&playing?peak(n.inp):-150).toFixed(1),(s.comp?comp(s.comp.p)[0]:0).toFixed(1)];
// everything the top half of the screen shows for the selected channel, group or master
function detailOf(s,n,name,isTrack){
  const pair=(x,v)=>x.toFixed(4)+","+v;
  const eq=s.eq?s.eq.b.map(b=>[pair(b.f,hz(b.f).toFixed(1)),pair(b.g,(b.g*48-24).toFixed(1)),pair(b.w,oct(b.w).toFixed(2))].join("^")).join("^"):"";
  const cv=s.comp&&comp(s.comp.p), cp=cv?s.comp.p.map((x,i)=>pair(x,cv[i].toFixed(i>1?0:1))).join("^"):"";
  const spec=new Float32Array(n.an.frequencyBinCount);n.an.getFloatFrequencyData(spec);
  const bin=f=>Math.min(spec.length-1,Math.floor(f*n.an.fftSize/ac.sampleRate));
  const rta=[...Array(48)].map((_,b)=>Math.round(Math.max(-120,...spec.subarray(bin(hz(b/48)),bin(hz((b+1)/48))+1))));
  const dv=isTrack&&s.duck&&duck(s.duck.p);
  let verb="0", gate="";
  if(isTrack){
    const label=[secs(s.verb).toFixed(1)+" s",Math.round(s.verb[1]*100)+" %",Math.round(preMs(s.verb))+" ms"];
    verb=[s.rv.toFixed(3),...(s.rv>0||s.wet?s.verb.map((x,i)=>pair(x,label[i])):[])].join("^");
    if(s.gate){const v=gateValues(s.gate.p);gate=[s.gate.on,...s.gate.p.map((x,i)=>pair(x,v[i].toFixed(1))),(playing?s.glvl:-150).toFixed(1)].join("^")}
  }
  return [sel,name,isTrack?s.pan:0,isTrack?s.gain:"",eq,cp,s.eq?s.eq.b.map(b=>b.t+":"+b.e).join("^"):"",rta.join(","),n.cmp.reduction,
    s.eq&&s.eq.on?1:0,s.comp&&s.comp.on?1:0,
    dv?[T.indexOf(s.duck.src)+1,...s.duck.p.map((x,i)=>pair(x,dv[i].toFixed(0)))].join("^"):"0",
    verb,(playing?peak(n.inp):-150).toFixed(1),gate].join("~");
}
function state(){
  const strips=T.map((t,i)=>{
    const [cs,lvl,thr]=compMini(t,t);
    return [i+1,t.name,t.x.toFixed(3),t.mute,(playing?level(t):-150).toFixed(1),t.color,t.solo,t.group,
      (t.duck?(playing?Math.max(0,-db(t.dg)):0):-1).toFixed(1),eqMini(t),cs,
      t.rv>0||t.wet?t.rvOn:-1,lvl,thr,clipping(t.clip),
      (t.gate?(t.gate.on?(playing?t.gred:0):-2):-1).toFixed(1)].join(",")}).join(";");
  let detail="";
  if(sel===1000)detail=detailOf(mfx,M,"Master");
  else if(sel>1000){const g=groups[sel-1001];if(g)detail=detailOf(g,B[sel-1000],g.name)}
  else if(T[sel-1])detail=detailOf(T[sel-1],T[sel-1],T[sel-1].name,true);
  const meter=a=>(playing?peak(a):-150).toFixed(1);
  const buses=[[mfx,M,mclip],...groups.map((g,i)=>[g,B[i+1],gclip[i]])].map(([s,n,c])=>[eqMini(s),...compMini(s,n),meter(n.an),clipping(c)].join(","));
  const items=layer.map(v=>typeof v==="string"?v:T.indexOf(v)+1).filter(v=>v!==0);
  return [T.length,strips,detail,master.toFixed(3)+","+[meter(out.meters[0]),loopA.toFixed(1),loopB.toFixed(1),mmute,meter(out.meters[1])].join(","),
    groups.map(g=>[g.x.toFixed(3),g.name,g.color,g.mute||0].join(",")).join(";"),[items.join("."),...buses].join(";")].join("|");
}

function engine(path){
  let reply="", changed=false;
  for(const c of path.slice(3).split(";")){
    const p=c.split("/");
    if(p[0]==="SET"){command(p[3],decodeURIComponent(p[4]));changed=changed||!/^(sel|bank|pre)$/.test(p[3])}
    else if(c==="40073"){playing?stop():play()}
    else if(c==="40340"){T.forEach(t=>t.solo=0);changed=true}
    else if(c==="40026")save();
    else if(c==="TRANSPORT")reply+="TRANSPORT\t"+(playing?1:0)+"\n";
    else if(c.startsWith("GET"))reply+="EXTSTATE\tipadmix\tstate\t"+state()+"\n";
  }
  if(changed)update();
  return reply;
}

// ---- mode picker
const menu=document.createElement("div");menu.className="sheet";menu.style.zIndex=9;
menu.innerHTML='<div style="text-align:center;margin-top:20vh"><h2>Choose a mode</h2><button id="mreaper">REAPER mode</button> <button id="moff">Offline mode</button></div>';
document.body.appendChild(menu);
if("serviceWorker" in navigator&&window.isSecureContext)navigator.serviceWorker.register("sw.js").catch(()=>{});
$("mreaper").onclick=()=>{
  if(location.protocol!=="https:"){menu.remove();return}
  // a secure website can't talk to the laptop, so open the laptop's own copy
  let last="";try{last=localStorage.getItem("laptop")||""}catch(e){}
  const ip=(prompt("Laptop IP address",last)||"").trim();
  if(!ip)return;
  try{localStorage.setItem("laptop",ip)}catch(e){}
  location.href="http://"+ip+":8080/mix.html#reaper";
};
if(location.hash==="#reaper")menu.remove();
menu.querySelector("#moff").onclick=()=>{
  audio();
  // answer at once, so that Save and Play still count as a tap
  window.fetch=(url,o)=>{
    if(!String(url).startsWith("/_/"))return realFetch(url,o);
    const r=engine(String(url));
    return Promise.resolve({text:()=>Promise.resolve(r)});
  };
  menu.remove();
  const input=document.createElement("input");input.type="file";input.multiple=true;input.hidden=true;
  input.onchange=()=>{open(input.files).then(()=>input.value="")};
  document.body.appendChild(input);
  const header=document.querySelector("header");
  for(const [text,fn] of [["Open",()=>input.click()],["Save",save]]){
    const b=document.createElement("button");b.textContent=text;b.onclick=fn;header.insertBefore(b,header.firstChild);
  }
  $("saveproj").textContent="Save session";
  const exp=document.createElement("button");exp.id="export";exp.textContent="Export mix";
  exp.onclick=()=>{$("settings").hidden=true;exportMix()};
  $("saveproj").after(" ",exp);
};
})();
