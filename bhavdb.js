/* bhavdb.js — બધી HTML માટે એક સામાન્ય Bhavcopy ડેટાબેઝ (IndexedDB: BhavHubV1).
   help_box.html જેવી જ record રચના: {k:તારીખ,n,s:[સિમ્બોલ],f:Float64Array(n*7: o,h,l,c,p,v,z)} + '~names' */
(function(g){
const SER={EQ:0,BE:1,BZ:2};
function parseCSV(t){const rows=[];let row=[],cur='',q=0;for(let i=0;i<t.length;i++){const c=t.charCodeAt(i);if(q){if(c===34){if(t.charCodeAt(i+1)===34){cur+='"';i++}else q=0}else cur+=t[i]}else if(c===34)q=1;else if(c===44){row.push(cur);cur=''}else if(c===10){row.push(cur);rows.push(row);row=[];cur=''}else if(c!==13)cur+=t[i]}if(cur.length||row.length){row.push(cur);rows.push(row)}return rows}
const MON={JAN:1,FEB:2,MAR:3,APR:4,MAY:5,JUN:6,JUL:7,AUG:8,SEP:9,OCT:10,NOV:11,DEC:12};
function dName(n){let m=n.match(/(\d{2})([A-Z]{3})(\d{4})/i);if(m&&MON[m[2].toUpperCase()])return m[3]+'-'+String(MON[m[2].toUpperCase()]).padStart(2,'0')+'-'+m[1];m=n.match(/(\d{4})(\d{2})(\d{2})/);return m?m[1]+'-'+m[2]+'-'+m[3]:null}
function rowsOf(text,fd){const rows=parseCSV(text);if(rows.length<2)return[];const H=rows[0].map(h=>h.trim().toLowerCase()),f=(...n)=>{for(const x of n){const i=H.indexOf(x);if(i>=0)return i}return -1};
const iS=f('symbol','tckrsymb'),iR=f('series','sctysrs'),iO=f('open','opnpric'),iH=f('high','hghpric'),iL=f('low','lwpric'),iC=f('close','clspric'),iP=f('prevclose','prvsclsgpric'),iV=f('tottrdqty','ttltradgvol'),iD=f('timestamp','traddt','bizdt'),iN=f('fininstrmnm');
if(iS<0||iC<0||iH<0||iL<0||iO<0||iP<0)return[];const out=[];
for(let r=1;r<rows.length;r++){const w=rows[r];if(!w||w.length<5)continue;const s=(w[iS]||'').trim().toUpperCase();if(!s)continue;
const se=iR>=0?(w[iR]||'').trim().toUpperCase():'EQ';if(!(se in SER))continue;
const c=+w[iC],h=+w[iH],l=+w[iL],o=+w[iO],p=+w[iP],v=iV>=0?(+w[iV]||0):0;if(!(c>0&&h>0&&p>0))continue;
let d=fd;if(iD>=0){const m=(w[iD]||'').trim().match(/^\d{4}-\d{2}-\d{2}/);if(m)d=m[0]}if(!d)continue;out.push({s,d,o,h,l,c,p,v,z:SER[se],nm:iN>=0?(w[iN]||'').trim():''})}return out}
/* CRC-32 (ZIP verification માટે) */
const CRC_T=(()=>{const t=new Uint32Array(256);for(let i=0;i<256;i++){let c=i;for(let k=0;k<8;k++)c=c&1?0xEDB88320^(c>>>1):c>>>1;t[i]=c>>>0}return t})();
function crc32(b){let c=0xFFFFFFFF;for(let i=0;i<b.length;i++)c=CRC_T[(c^b[i])&0xFF]^(c>>>8);return (c^0xFFFFFFFF)>>>0}
/* ZIP: બહારની library વગર (ઑફલાઇન પણ ચાલે). ZIP64 + CRC verify. */
async function unzip(buf){
const b=new Uint8Array(buf),u=new DataView(buf);
const B64=o=>Number(u.getBigUint64(o,true));
let e=b.length-22;while(e>=0&&u.getUint32(e,true)!==0x06054b50)e--;
if(e<0)throw new Error('ZIP નથી');
let n=u.getUint16(e+10,true),cdOff=u.getUint32(e+16,true);
if(n===0xFFFF||cdOff===0xFFFFFFFF){
const le=e-20;
if(le<0||u.getUint32(le,true)!==0x07064b50)throw new Error('ZIP64 locator મળ્યો નહીં');
const z64=B64(le+8);
if(z64+56>b.length||u.getUint32(z64,true)!==0x06064b50)throw new Error('ZIP64 EOCD મળ્યો નહીં');
n=B64(z64+32);cdOff=B64(z64+48);
}
const out=[];let p=cdOff;
for(let i=0;i<n;i++){
if(p+46>b.length||u.getUint32(p,true)!==0x02014b50)break;
const method=u.getUint16(p+10,true),crc=u.getUint32(p+16,true);
let csz=u.getUint32(p+20,true),usz=u.getUint32(p+24,true);
const nl=u.getUint16(p+28,true),el=u.getUint16(p+30,true),cl=u.getUint16(p+32,true);
let lho=u.getUint32(p+42,true);
const name=new TextDecoder().decode(b.subarray(p+46,p+46+nl));
if(usz===0xFFFFFFFF||csz===0xFFFFFFFF||lho===0xFFFFFFFF){
let x=p+46+nl;const xe=x+el;
while(x+4<=xe){const tag=u.getUint16(x,true),sz=u.getUint16(x+2,true);
if(tag===0x0001){let y=x+4;
if(usz===0xFFFFFFFF){usz=B64(y);y+=8}
if(csz===0xFFFFFFFF){csz=B64(y);y+=8}
if(lho===0xFFFFFFFF){lho=B64(y);y+=8}
break}
x+=4+sz}
}
const ds=lho+30+u.getUint16(lho+26,true)+u.getUint16(lho+28,true),
raw=b.subarray(ds,ds+csz);
let data;
if(method===0)data=raw;
else if(method===8){try{data=new Uint8Array(await new Response(new Blob([raw]).stream().pipeThrough(new DecompressionStream('deflate-raw'))).arrayBuffer())}catch(x){throw new Error('ફાઇલ ખામીયુક્ત (ખોલી ન શકાઈ): '+name)}}
else throw new Error('ZIP પ્રકાર '+method+' ચાલતો નથી');
if(data.length!==usz)throw new Error('ફાઇલ અધૂરી: '+name+' ('+data.length+' / '+usz+' bytes)');
if(crc32(data)!==crc)throw new Error('ફાઇલ ખામીયુક્ત (CRC મેળ નથી): '+name);
out.push({name,data});
p+=46+nl+el+cl;
}
return out}
async function readFile(f){const out=[],fd=dName(f.name);
if(/\.zip$/i.test(f.name)){for(const z of await unzip(await f.arrayBuffer()))if(/\.csv$/i.test(z.name))for(const r of rowsOf(new TextDecoder().decode(z.data),dName(z.name)||fd))out.push(r)}
else for(const r of rowsOf(await f.text(),fd))out.push(r);return out}
function pack(d,x){const n=x.length,f=new Float64Array(n*7),s=new Array(n);for(let i=0;i<n;i++){const r=x[i],j=i*7;s[i]=r.s;f[j]=r.o;f[j+1]=r.h;f[j+2]=r.l;f[j+3]=r.c;f[j+4]=r.p;f[j+5]=r.v;f[j+6]=r.z}return{k:d,n,s,f}}
/* ---- સ્ટોરેજ ---- */
let _db=null;
const rq=r=>new Promise((s,j)=>{r.onsuccess=()=>s(r.result);r.onerror=()=>j(r.error)});
const IDB={
 async open(){if(_db)return;_db=await new Promise((s,j)=>{const q=indexedDB.open('BhavHubV1',1);q.onupgradeneeded=e=>e.target.result.createObjectStore('d',{keyPath:'k'});q.onsuccess=()=>s(q.result);q.onerror=()=>j(q.error)})},
 async getAll(){await this.open();return rq(_db.transaction('d','readonly').objectStore('d').getAll())},
 async putMany(a){await this.open();for(let i=0;i<a.length;i+=20){const part=a.slice(i,i+20);await new Promise((s,j)=>{const t=_db.transaction('d','readwrite'),o=t.objectStore('d');part.forEach(r=>o.put(r));t.oncomplete=s;t.onerror=()=>j(t.error);t.onabort=()=>j(t.error||new Error('સ્ટોરેજ ભરાઈ ગયું'))})}},
 async clear(){await this.open();await rq(_db.transaction('d','readwrite').objectStore('d').clear())}
};
let store=IDB;
const ymd=d=>d.getFullYear()+'-'+String(d.getMonth()+1).padStart(2,'0')+'-'+String(d.getDate()).padStart(2,'0');
const IGN='bhav_ignore_v1';
const BhavDB={
 _useStore(s){store=s},
 async all(){return store.getAll()},
 async days(n){const a=(await store.getAll()).filter(x=>x.k[0]!=='~').sort((a,b)=>a.k<b.k?-1:1);return n?a.slice(-n):a},
 async names(){const r=(await store.getAll()).find(x=>x.k==='~names');return r?{d:r.d,map:r.map}:{d:'',map:{}}},
 async dates(){return(await this.days()).map(x=>x.k)},
 url(d){return'https://nsearchives.nseindia.com/content/cm/BhavCopy_NSE_CM_0_0_0_'+d.replace(/-/g,'')+'_F_0000.csv.zip'},
 ignored(){try{return JSON.parse(localStorage.getItem(IGN)||'[]')}catch(e){return[]}},
 ignore(list){const s=new Set(this.ignored());[].concat(list).forEach(x=>s.add(x));localStorage.setItem(IGN,JSON.stringify([...s]))},
 async gaps(now){const have=new Set(await this.dates());if(!have.size)return[];const ig=new Set(this.ignored()),t=now||new Date(),first=[...have].sort()[0];
  const end=new Date(t);if(t.getHours()<19)end.setDate(end.getDate()-1);const out=[];
  for(const d=new Date(first+'T12:00:00');d<=end;d.setDate(d.getDate()+1)){const w=d.getDay();if(w===0||w===6)continue;const k=ymd(d);if(!have.has(k)&&!ig.has(k))out.push(k)}return out},
 async addFiles(files,cb){const all=[...files];const have=new Set(await this.dates());const nm0=await this.names();let done=0,added=0,skip=0,bad=0,NM={d:'',map:{}};const errs=[];
  for(let i=0;i<all.length;i+=4){const grp=all.slice(i,i+4),nw=[];
   await Promise.all(grp.map(async f=>{const d=dName(f.name);if(d&&have.has(d)){skip++;return}
    try{const o=await readFile(f);if(!o.length){bad++;errs.push({name:f.name,msg:'ડેટા મળ્યો નહીં (ફોર્મેટ કે તારીખ ખોટી?)'})}for(const r of o)nw.push(r)}catch(x){bad++;errs.push({name:f.name,msg:x.message||'અજાણી ભૂલ'})}}));
   for(const r of nw){if(!r.nm)continue;if(r.d>NM.d)NM={d:r.d,map:{}};if(r.d===NM.d)NM.map[r.s]=r.nm}
   const gp=new Map();for(const r of nw){if(have.has(r.d))continue;let a=gp.get(r.d);if(!a)gp.set(r.d,a=[]);a.push(r)}
   const out=[];for(const[d,rows]of gp){const ex=new Set(),u=[];for(const r of rows)if(!ex.has(r.s)){ex.add(r.s);u.push(r)}out.push(pack(d,u));have.add(d);added++}
   await store.putMany(out);done+=grp.length;if(cb)cb(done,all.length)}
  if(NM.d&&NM.d>nm0.d)await store.putMany([{k:'~names',d:NM.d,map:NM.map}]);
  return{added,skip,bad,errs}},
 async backup(){const rec=(await store.getAll()).sort((a,b)=>a.k<b.k?-1:1),enc=new TextEncoder(),parts=[enc.encode('BHV1')];
  for(const r of rec){const h=enc.encode(JSON.stringify(r.f?{k:r.k,n:r.n,s:r.s}:{k:r.k,d:r.d,map:r.map}));parts.push(new Uint32Array([h.length]),h);if(r.f)parts.push(r.f)}
  return new Response(new Blob(parts).stream().pipeThrough(new CompressionStream('gzip'))).blob()},
 async restore(file){const buf=await new Response(file.stream().pipeThrough(new DecompressionStream('gzip'))).arrayBuffer();const u=new DataView(buf),dec=new TextDecoder();
  if(dec.decode(new Uint8Array(buf,0,4))!=='BHV1')throw new Error('આ બેકઅપ ફાઇલ નથી');let p=4;const out=[];
  while(p<buf.byteLength){const hl=u.getUint32(p,true);p+=4;const h=JSON.parse(dec.decode(new Uint8Array(buf,p,hl)));p+=hl;if(h.n!==undefined){const f=new Float64Array(buf.slice(p,p+h.n*56));p+=h.n*56;out.push({k:h.k,n:h.n,s:h.s,f})}else out.push(h)}
  await store.putMany(out);return out.length},
 async clear(){await store.clear()}
};
g.BhavDB=BhavDB;
})(typeof window!=='undefined'?window:globalThis);
