/* Penn Simulator — walk & fly around a LiDAR-derived University of Pennsylvania campus.
   World data: data/world.js (built by tools/process.py). Coordinates: x = east, z = south, y = up, metres. */
(function () {
'use strict';
const W = window.PENN_WORLD, HALF = W.meta.half;
const Q = new URLSearchParams(location.search); Q.delete('photo'); Q.delete('videoroof');
const $ = id => document.getElementById(id);

// ---------------------------------------------------------------- helpers
function b64i16(s) { const b = atob(s), u = new Uint8Array(b.length); for (let i = 0; i < b.length; i++) u[i] = b.charCodeAt(i); return new Int16Array(u.buffer); }
function hash(n) { let x = Math.imul((n | 0) ^ 0x9e3779b9, 0x85ebca6b); x ^= x >>> 13; x = Math.imul(x, 0xc2b2ae35); x ^= x >>> 16; return (x >>> 0) / 4294967296; }
const clamp = (v, a, b) => v < a ? a : v > b ? b : v;
const lerp = (a, b, t) => a + (b - a) * t;
function flipZ(a) { for (let i = 1; i < a.length; i += 2) a[i] = -a[i]; return a; }
function pip(r, x, z) { let c = false; for (let i = 0, n = r.length, j = n - 2; i < n; j = i, i += 2) { const zi = r[i + 1], zj = r[j + 1]; if ((zi > z) !== (zj > z) && x < (r[j] - r[i]) * (z - zi) / (zj - zi) + r[i]) c = !c; } return c; }
function inPoly(rings, x, z) { if (!pip(rings[0], x, z)) return false; for (let i = 1; i < rings.length; i++) if (pip(rings[i], x, z)) return false; return true; }
function distSeg(x, z, ax, az, bx, bz) { const dx = bx - ax, dz = bz - az, l = dx * dx + dz * dz; let t = l ? ((x - ax) * dx + (z - az) * dz) / l : 0; t = clamp(t, 0, 1); return Math.hypot(x - ax - t * dx, z - az - t * dz); }
function distRing(r, x, z) { let d = 1e9; for (let i = 0, n = r.length, j = n - 2; i < n; j = i, i += 2) d = Math.min(d, distSeg(x, z, r[j], r[j + 1], r[i], r[i + 1])); return d; }

// ---------------------------------------------------------------- world data prep (flip north -> -z)
for (const b of W.buildings) { b.p.forEach(flipZ); if (b.shellBase) b.shellBase.forEach(rings => rings.forEach(flipZ)); b.c[1] = -b.c[1]; if (b.parts) for (const p of b.parts) p.p.forEach(flipZ); }
for (const a of W.areas) { a.p.forEach(flipZ); if (a.c) a.c[1] = -a.c[1]; }
for (const r of W.roads) flipZ(r.l);
for (const r of W.rails) flipZ(r.l);
for (const p of W.pois) { p.z = -p.y; }

const TN = W.terrain.n, TC = W.terrain.cell, TH = b64i16(W.terrain.h), WATER = W.terrain.water;
function terrainH(x, z) {            // bilinear on the 4 m LiDAR DTM
  let c = (x + HALF) / TC - 0.5, r = (-z + HALF) / TC - 0.5;
  c = clamp(c, 0, TN - 1.001); r = clamp(r, 0, TN - 1.001);
  const c0 = c | 0, r0 = r | 0, fc = c - c0, fr = r - r0, i = r0 * TN + c0;
  return (TH[i] * (1 - fr) * (1 - fc) + TH[i + 1] * (1 - fr) * fc + TH[i + TN] * fr * (1 - fc) + TH[i + TN + 1] * fr * fc) * 0.1;
}
// bridge decks (LiDAR class 17) on the 2 m raster
const DN = 915, deckRaw = b64i16(W.deck), deck = new Map();
for (let i = 0; i < deckRaw.length; i += 3) deck.set(deckRaw[i] * DN + deckRaw[i + 1], deckRaw[i + 2] * 0.1);
function deckH(x, z) { const c = Math.floor((x + HALF) / 2), r = Math.floor((-z + HALF) / 2); const v = deck.get(r * DN + c); return v === undefined ? -1e9 : v; }

// solids: every extruded prism, in a 24 m spatial grid
const GC = 24, GN = Math.ceil(2 * HALF / GC), grid = Array.from({ length: GN * GN }, () => []);
const solids = [];
function addSolid(rings, base, top, b) {
  let x0 = 1e9, x1 = -1e9, z0 = 1e9, z1 = -1e9; const o = rings[0];
  for (let i = 0; i < o.length; i += 2) { x0 = Math.min(x0, o[i]); x1 = Math.max(x1, o[i]); z0 = Math.min(z0, o[i + 1]); z1 = Math.max(z1, o[i + 1]); }
  const s = { rings, base, top, b, x0, x1, z0, z1 }; solids.push(s);
  for (let gz = Math.max(0, Math.floor((z0 + HALF) / GC)); gz <= Math.min(GN - 1, Math.floor((z1 + HALF) / GC)); gz++)
    for (let gx = Math.max(0, Math.floor((x0 + HALF) / GC)); gx <= Math.min(GN - 1, Math.floor((x1 + HALF) / GC)); gx++) grid[gz * GN + gx].push(s);
}
const roofTop = new Float32Array(DN * DN).fill(-1e9);
function b64u16(s) { return new Uint16Array(b64i16(s).buffer); }
for (const b of W.buildings) {
  b.top = b.yt + b.h;
  if (b.rf) {                         // LiDAR roof planes: each face is a polygon with z = a*x + b*north + c above ground
    for (const f of b.rf) { f.p.forEach(flipZ); if (f.uvq) flipZ(f.uvq); const [pa, pb, pc] = f.pl, o = f.p[0]; f.y = (x, z) => b.yt + pa * x - pb * z + pc;
      let x0 = 1e9, x1 = -1e9, z0 = 1e9, z1 = -1e9; for (let i = 0; i < o.length; i += 2) { x0 = Math.min(x0, o[i]); x1 = Math.max(x1, o[i]); z0 = Math.min(z0, o[i + 1]); z1 = Math.max(z1, o[i + 1]); }
      for (let r = Math.max(0, Math.floor((z0 + HALF) / 2)); r <= Math.min(DN - 1, Math.floor((z1 + HALF) / 2)); r++) for (let c = Math.max(0, Math.floor((x0 + HALF) / 2)); c <= Math.min(DN - 1, Math.floor((x1 + HALF) / 2)); c++) { const px = c * 2 + 1 - HALF, pz = r * 2 + 1 - HALF; if (pip(o, px, pz)) { const y = f.y(px, pz), k = r * DN + c; if (y > roofTop[k]) roofTop[k] = y; } } }
    b.maxTop = b.yt + b.rs[2]; addSolid(b.p, b.y, b.maxTop, b);
  } else {
    addSolid(b.p, b.y, b.top, b);
    if (b.parts) for (const p of b.parts) { p.top = b.yt + p.h; b.maxTop = Math.max(b.maxTop || b.top, p.top); addSolid(p.p, b.y, p.top, b); }
  }
  b.maxTop = b.maxTop || b.top;
  b.name = (b.penn && b.penn.name) || b.n || null;
}
function topOf(s, x, z) { if (!s.b.rf) return s.top; const v = roofTop[Math.floor((z + HALF) / 2) * DN + Math.floor((x + HALF) / 2)]; return v > -1e8 ? v : s.b.top; }
function cellAt(x, z) { const gx = Math.floor((x + HALF) / GC), gz = Math.floor((z + HALF) / GC); return gx < 0 || gz < 0 || gx >= GN || gz >= GN ? null : grid[gz * GN + gx]; }
function solidAt(x, z, y) {          // is (x,z) inside a wall at foot height y ?
  const c = cellAt(x, z); if (!c) return null;
  for (const s of c) if (x >= s.x0 && x <= s.x1 && z >= s.z0 && z <= s.z1 && s.top > y + 0.6 && s.base < y + 1.7 && inPoly(s.rings, x, z) && topOf(s, x, z) > y + 0.6) {
    const g=s.b.gateway;if(g){const dx=x-s.b.c[0],dz=z-s.b.c[1],u=Math.cos(g.angle)*dx-Math.sin(g.angle)*dz,v=-Math.sin(g.angle)*dx-Math.cos(g.angle)*dz;
      if(Math.abs(u)<g.archRadius-.12&&Math.abs(v)<g.depth/2+.5&&y+1.75<g.base+g.archSpring+Math.sqrt(Math.max(0,g.archRadius*g.archRadius-u*u)))continue;
    }return s;
  }
  return null;
}
function surfaceAt(x, z, y) {        // highest walkable surface at or below y (+ step height)
  let h = Math.max(terrainH(x, z), WATER - 1.25);
  const d = deckH(x, z); if (d > h && y >= d - 1.6) h = d;
  const c = cellAt(x, z);
  if (c) for (const s of c) if (s.top > h && x >= s.x0 && x <= s.x1 && z >= s.z0 && z <= s.z1 && inPoly(s.rings, x, z)) { const t = topOf(s, x, z); if (t > h && t <= y + 0.6) h = t; }
  return h;
}
// named roads in a coarse grid for the "you are on ..." readout
const RC = 40, RN = Math.ceil(2 * HALF / RC), rgrid = Array.from({ length: RN * RN }, () => []);
for (const r of W.roads) if (r.n) for (let i = 0; i + 3 < r.l.length; i += 2) {
  const seg = [r.l[i], r.l[i + 1], r.l[i + 2], r.l[i + 3], r];
  const gx0 = Math.floor((Math.min(seg[0], seg[2]) + HALF) / RC), gx1 = Math.floor((Math.max(seg[0], seg[2]) + HALF) / RC), gz0 = Math.floor((Math.min(seg[1], seg[3]) + HALF) / RC), gz1 = Math.floor((Math.max(seg[1], seg[3]) + HALF) / RC);
  for (let gz = Math.max(0, gz0); gz <= Math.min(RN - 1, gz1); gz++) for (let gx = Math.max(0, gx0); gx <= Math.min(RN - 1, gx1); gx++) rgrid[gz * RN + gx].push(seg);
}
function streetAt(x, z) {
  const gx = Math.floor((x + HALF) / RC), gz = Math.floor((z + HALF) / RC); if (gx < 0 || gz < 0 || gx >= RN || gz >= RN) return null;
  let best = null, bd = 1e9;
  for (const s of rgrid[gz * RN + gx]) { const d = distSeg(x, z, s[0], s[1], s[2], s[3]) - s[4].w / 2; if (d < bd) { bd = d; best = s[4]; } }
  return bd < 6 ? best.n : null;
}

// ---------------------------------------------------------------- 2-D painter (ground textures, minimap, big map)
const AREA_COL = { water: '#3f6f9e', park: '#6f9a55', grass: '#79a65a', cemetery: '#688f57', wood: '#567f49', parking: '#6d6e73', asphalt: '#66676c', plaza: '#c9bba4', sand: '#d8c99a', track: '#b5563f', dirt: '#9a876c', pool: '#5db4d8', rail: '#77726b' };
const PITCH_COL = { tennis: '#3f7fa8', basketball: '#b8744d', baseball: '#6fa858', softball: '#6fa858', soccer: '#4f9a4c', american_football: '#4f9a4c', field_hockey: '#3c8f8a', multi: '#4f9a4c' };
const WALKS = { footway: 1, path: 1, steps: 1, pedestrian: 1, cycleway: 1 };
function ringPath(ctx, rings) { ctx.beginPath(); for (const r of rings) { ctx.moveTo(r[0], r[1]); for (let i = 2; i < r.length; i += 2) ctx.lineTo(r[i], r[i + 1]); ctx.closePath(); } }
function linePath(ctx, l) { ctx.beginPath(); ctx.moveTo(l[0], l[1]); for (let i = 2; i < l.length; i += 2) ctx.lineTo(l[i], l[i + 1]); }
// Franklin Field uses its own local axes, so stripes, end zones and markings follow the rotated footprint.
function paintFranklinField(ctx,a) {
  const r=a.p[0],dx=r[2]-r[0],dz=r[3]-r[1],L=Math.hypot(dx,dz);let ax=r[0],az=r[1],vx=r[6]-ax,vz=r[7]-az;const D=Math.hypot(vx,vz);if(dx*vz-dz*vx<0){ax+=vx;az+=vz;vx=-vx;vz=-vz;}
  ctx.save();ctx.transform(dx/L,dz/L,vx/D,vz/D,ax,az);ctx.fillStyle='#344f3d';ctx.fillRect(0,0,L,D);
  const end=L/12,play=L-2*end;
  for(let i=0;i<20;i++){ctx.fillStyle=i%2?'#3e5d43':'#36553e';ctx.fillRect(end+i*play/20,0,play/20,D);}
  ctx.fillStyle='#192b56';ctx.fillRect(0,0,end,D);ctx.fillRect(L-end,0,end,D);
  ctx.strokeStyle='#eeeee4';ctx.lineWidth=.18;ctx.strokeRect(.2,.2,L-.4,D-.4);
  for(let i=0;i<=20;i++){let x=end+i*play/20;ctx.beginPath();ctx.moveTo(x,.2);ctx.lineTo(x,D-.2);ctx.stroke();}
  for(let i=1;i<100;i++){const x=end+i*play/100;if(i%5===0)continue;for(const y of[D*.39,D*.61]){ctx.beginPath();ctx.moveTo(x,y-.25);ctx.lineTo(x,y+.25);ctx.stroke();}}
  ctx.fillStyle='#eeeee4';ctx.textAlign='center';ctx.textBaseline='middle';ctx.font='bold 1.8px Arial';
  for(let n=10;n<=90;n+=10){const x=end+n*play/100,t=String(n<=50?n:100-n);ctx.fillText(t,x,4);ctx.save();ctx.translate(x,D-4);ctx.rotate(Math.PI);ctx.fillText(t,0,0);ctx.restore();}
  for(const x of[end/2,L-end/2]){ctx.save();ctx.translate(x,D/2);ctx.rotate(-Math.PI/2);ctx.font='bold 5px Georgia';ctx.strokeStyle='#d9d4bd';ctx.lineWidth=.12;ctx.strokeText('PENN',0,0);ctx.fillStyle='#a64444';ctx.fillText('PENN',0,0);ctx.restore();}
  // Red/blue midfield block P; references contain temporary event flooring, which is omitted.
  ctx.save();ctx.translate(L/2,D/2);ctx.rotate(-Math.PI/2);ctx.font='bold 9px Georgia';ctx.strokeStyle='#eee9d8';ctx.lineWidth=.4;ctx.strokeText('P',0,0);ctx.fillStyle='#a94346';ctx.fillText('P',0,0);ctx.restore();
  ctx.restore();
}

function paintWorld(ctx, o) {        // ctx is already transformed so that 1 unit = 1 m and (x, z) are world coords
  const fine = o.ppm >= 1.5;
  ctx.lineJoin = 'round'; ctx.lineCap = 'round';
  ctx.fillStyle = '#a7a698'; ctx.fillRect(-HALF - 200, -HALF - 200, 2 * HALF + 400, 2 * HALF + 400);
  for (const a of W.areas) {
    const k = a.k.split(':'); ringPath(ctx, a.p);
    ctx.fillStyle = a.paint === 'franklinTrack' ? '#a95850' : k[0] === 'pitch' ? (PITCH_COL[k[1]] || '#57a052') : (AREA_COL[k[0]] || '#888');
    ctx.fill('evenodd');
    if (k[0] === 'pitch' && fine) { ctx.strokeStyle = 'rgba(255,255,255,.85)'; ctx.lineWidth = 0.22; ctx.stroke(); }
    if (k[0] === 'parking' && fine) { ctx.save(); ctx.clip('evenodd'); ctx.strokeStyle = 'rgba(255,255,255,.25)'; ctx.lineWidth = 0.15; const r = a.p[0]; let x0 = 1e9, x1 = -1e9, z0 = 1e9, z1 = -1e9; for (let i = 0; i < r.length; i += 2) { x0 = Math.min(x0, r[i]); x1 = Math.max(x1, r[i]); z0 = Math.min(z0, r[i + 1]); z1 = Math.max(z1, r[i + 1]); } ctx.beginPath(); for (let x = x0; x < x1; x += 2.7) { ctx.moveTo(x, z0); ctx.lineTo(x + (z1 - z0) * 0.18, z1); } ctx.stroke(); ctx.restore(); }
  }
  ctx.fillStyle='#aa806c';ctx.fillRect(23,-228,8.2,13);ctx.strokeStyle='#c5c0af';ctx.lineWidth=.22;ctx.strokeRect(23,-228,8.2,13);
  for(const a of W.areas) if(a.paint==='franklin') paintFranklinField(ctx,a);
  const veh = W.roads.filter(r => !WALKS[r.k] && !r.t), walk = W.roads.filter(r => WALKS[r.k]);
  // sidewalks under streets
  ctx.strokeStyle = '#bdb9ad';
  for (const r of veh) if (r.k !== 'service' && r.k !== 'motorway' && r.k !== 'motorway_link' && r.k !== 'track') { ctx.lineWidth = r.w + 6.4; linePath(ctx, r.l); ctx.stroke(); }
  // paths
  for (const r of walk) {
    if (r.x || r.t) continue;
    const brick = r.n && /Locust|Hamilton|Woodland|Smith|Perelman|37th/.test(r.n) || r.s === 'paving_stones' || r.s === 'sett';
    ctx.strokeStyle = r.k === 'steps' ? '#b9b2a2' : r.k === 'cycleway' ? '#8e8f8a' : brick ? '#b8866c' : r.sw ? '#c9c5b9' : '#d3c8b0';
    ctx.lineWidth = r.k === 'pedestrian' ? Math.max(r.w, 6) : r.w; linePath(ctx, r.l); ctx.stroke();
    if (r.k === 'steps' && fine) { ctx.save(); ctx.setLineDash([0.12, 0.38]); ctx.lineCap = 'butt'; ctx.strokeStyle = 'rgba(60,55,50,.5)'; linePath(ctx, r.l); ctx.stroke(); ctx.restore(); }
  }
  // rails
  for (const r of W.rails) { ctx.strokeStyle = '#6d675f'; ctx.lineWidth = 3.4; linePath(ctx, r.l); ctx.stroke(); if (fine) { ctx.strokeStyle = '#3b3835'; ctx.lineWidth = 1.6; ctx.save(); ctx.setLineDash([0.25, 0.5]); ctx.lineCap = 'butt'; linePath(ctx, r.l); ctx.stroke(); ctx.restore(); } }
  // asphalt
  const order = ['service', 'track', 'construction', 'residential', 'unclassified', 'living_street', 'tertiary', 'secondary', 'primary_link', 'primary', 'motorway_link', 'motorway'];
  for (const k of order) for (const r of veh) if (r.k === k) { ctx.strokeStyle = k === 'service' ? '#5a5b60' : k === 'construction' ? '#8c8377' : '#45474d'; ctx.lineWidth = r.w; linePath(ctx, r.l); ctx.stroke(); }
  if (fine) {
    ctx.save(); ctx.lineCap = 'butt';
    for (const r of veh) {
      if (r.k === 'service' || r.k === 'track' || r.k === 'construction') continue;
      if (!r.o && (r.k === 'primary' || r.k === 'secondary' || r.k === 'tertiary')) { ctx.setLineDash([]); ctx.strokeStyle = '#d9b441'; ctx.lineWidth = 0.32; linePath(ctx, r.l); ctx.stroke(); }
      else if (r.w >= 9) { ctx.setLineDash([3, 6]); ctx.strokeStyle = 'rgba(240,240,235,.8)'; ctx.lineWidth = 0.16; linePath(ctx, r.l); ctx.stroke(); }
    }
    ctx.setLineDash([0.5, 0.5]); ctx.strokeStyle = 'rgba(245,245,240,.9)';
    for (const r of walk) if (r.x) { ctx.lineWidth = 3; linePath(ctx, r.l); ctx.stroke(); }
    ctx.restore();
  } else { ctx.strokeStyle = '#d8d2c2'; for (const r of walk) if (r.x) { ctx.lineWidth = 2.4; linePath(ctx, r.l); ctx.stroke(); } }
  if (o.buildings) {
    for (const b of W.buildings) { ringPath(ctx, b.p); ctx.fillStyle = b.penn ? '#8f2f3d' : b.h > 45 ? '#5a6d86' : '#6b6259'; ctx.fill('evenodd'); ctx.strokeStyle = 'rgba(0,0,0,.35)'; ctx.lineWidth = 0.5; ctx.stroke(); }
  }
}

// ---------------------------------------------------------------- three.js scene
const canvas = $('view');
const renderer = new THREE.WebGLRenderer({ canvas, antialias: true, powerPreference: 'high-performance' });
renderer.setPixelRatio(Math.min(window.devicePixelRatio || 1, 2));
renderer.shadowMap.enabled = !Q.has('noshadow'); renderer.shadowMap.type = THREE.PCFSoftShadowMap;
const scene = new THREE.Scene();
const camera = new THREE.PerspectiveCamera(62, 1, 0.3, 6000);
scene.fog = new THREE.Fog(0xbfd4e6, 420, 2900);
const hemi = new THREE.HemisphereLight(0xdfeaff, 0x8a8f78, 1.5); scene.add(hemi);
const sun = new THREE.DirectionalLight(0xfff2dc, 2.6); scene.add(sun); scene.add(sun.target);
sun.castShadow = true; sun.shadow.mapSize.set(2048, 2048); sun.shadow.bias = -0.0006; sun.shadow.normalBias = 0.6;
const SH = 240; Object.assign(sun.shadow.camera, { left: -SH, right: SH, top: SH, bottom: -SH, near: 10, far: 1600 }); sun.shadow.camera.updateProjectionMatrix();

// sky dome
const skyMat = new THREE.ShaderMaterial({ side: THREE.BackSide, depthWrite: false, fog: false,
  uniforms: { top: { value: new THREE.Color() }, hor: { value: new THREE.Color() }, sunDir: { value: new THREE.Vector3() }, sunCol: { value: new THREE.Color() } },
  vertexShader: 'varying vec3 d; void main(){ d = normalize(position); gl_Position = projectionMatrix * modelViewMatrix * vec4(position,1.); }',
  fragmentShader: 'varying vec3 d; uniform vec3 top; uniform vec3 hor; uniform vec3 sunDir; uniform vec3 sunCol; void main(){ float h = clamp(d.y,0.,1.); vec3 c = mix(hor, top, pow(h,.55)); float s = max(dot(normalize(d), sunDir),0.); c += sunCol*(pow(s,350.)*1.6 + pow(s,12.)*.22); if(d.y<0.) c = mix(hor, hor*.82, clamp(-d.y*6.,0.,1.)); gl_FragColor = vec4(c,1.); }' });
const sky = new THREE.Mesh(new THREE.SphereGeometry(5000, 32, 16), skyMat); sky.frustumCulled = false; scene.add(sky);

const progress = (f, msg) => { $('load').firstElementChild.style.width = Math.round(f * 100) + '%'; $('loadmsg').textContent = msg; };
const tick = () => new Promise(r => setTimeout(r, 0));

// ---- ground: LiDAR terrain draped with a painted map
const groundMats = [];
async function buildGround() {
  const maxT = renderer.capabilities.maxTextureSize, small = (navigator.deviceMemory && navigator.deviceMemory < 4) || /Mobi|Android/i.test(navigator.userAgent);
  const TPX = +Q.get('tex') || (small || maxT < 4096 ? 2048 : 4096), T = 2, S = 2 * HALF / T, SEG = 230;
  const noise = document.createElement('canvas'); noise.width = noise.height = 256; { const g = noise.getContext('2d'), im = g.createImageData(256, 256); for (let i = 0; i < im.data.length; i += 4) { const v = 96 + Math.random() * 64; im.data[i] = im.data[i + 1] = im.data[i + 2] = v; im.data[i + 3] = 255; } g.putImageData(im, 0, 0); }
  for (let tz = 0; tz < T; tz++) for (let tx = 0; tx < T; tx++) {
    progress(0.1 + 0.45 * (tz * T + tx) / (T * T), 'Painting the ground…'); await tick();
    const x0 = -HALF + tx * S, z0 = -HALF + tz * S, cv = document.createElement('canvas'); cv.width = cv.height = TPX;
    const ctx = cv.getContext('2d'), ppm = TPX / S; ctx.setTransform(ppm, 0, 0, ppm, -x0 * ppm, -z0 * ppm);
    paintWorld(ctx, { ppm });
    ctx.setTransform(1, 0, 0, 1, 0, 0); ctx.globalCompositeOperation = 'overlay'; ctx.globalAlpha = 0.22; ctx.fillStyle = ctx.createPattern(noise, 'repeat'); ctx.fillRect(0, 0, TPX, TPX);
    const tex = new THREE.CanvasTexture(cv); tex.colorSpace = THREE.SRGBColorSpace; tex.anisotropy = renderer.capabilities.getMaxAnisotropy(); tex.wrapS = tex.wrapT = THREE.ClampToEdgeWrapping;
    const n = SEG + 1, pos = new Float32Array(n * n * 3), uv = new Float32Array(n * n * 2), idx = new Uint32Array(SEG * SEG * 6);
    for (let i = 0; i < n; i++) for (let j = 0; j < n; j++) { const x = x0 + S * j / SEG, z = z0 + S * i / SEG, k = i * n + j; pos[k * 3] = x; pos[k * 3 + 1] = terrainH(x, z); pos[k * 3 + 2] = z; uv[k * 2] = j / SEG; uv[k * 2 + 1] = 1 - i / SEG; }
    let q = 0; for (let i = 0; i < SEG; i++) for (let j = 0; j < SEG; j++) { const a = i * n + j, b = a + 1, c = a + n, d = c + 1; idx[q++] = a; idx[q++] = c; idx[q++] = b; idx[q++] = b; idx[q++] = c; idx[q++] = d; }
    const g = new THREE.BufferGeometry(); g.setAttribute('position', new THREE.BufferAttribute(pos, 3)); g.setAttribute('uv', new THREE.BufferAttribute(uv, 2)); g.setIndex(new THREE.BufferAttribute(idx, 1)); g.computeVertexNormals();
    const m = new THREE.MeshLambertMaterial({ map: tex }); groundMats.push(m);
    const mesh = new THREE.Mesh(g, m); mesh.receiveShadow = true; scene.add(mesh);
  }
  // apron beyond the modelled square so the horizon is not a cliff
  const E = 3200, n = 116, ap = [], ai = [];
  const edge = (fx, fz, ox, oz) => { const base = ap.length / 3; for (let i = 0; i < n; i++) { const t = i / (n - 1), x = fx(t), z = fz(t), h = terrainH(x, z); ap.push(x, h, z, x + ox * 260, h < WATER + 0.6 ? WATER - 2 : lerp(h, 9, 0.6), z + oz * 260, x + ox * E, h < WATER + 0.6 ? WATER - 2 : 9, z + oz * E); } for (let i = 0; i < n - 1; i++) { const a = base + i * 3; for (const o of [0, 1]) ai.push(a + o, a + o + 1, a + o + 3, a + o + 3, a + o + 1, a + o + 4, a + o, a + o + 3, a + o + 1, a + o + 3, a + o + 4, a + o + 1); } };
  edge(t => -HALF + 2 * HALF * t, () => -HALF, 0, -1); edge(t => -HALF + 2 * HALF * t, () => HALF, 0, 1); edge(() => -HALF, t => -HALF + 2 * HALF * t, -1, 0); edge(() => HALF, t => -HALF + 2 * HALF * t, 1, 0);
  for (const [sx, sz] of [[-1, -1], [1, -1], [-1, 1], [1, 1]]) { const b = ap.length / 3, h = terrainH(sx * HALF, sz * HALF), lo = h < WATER + 0.6 ? WATER - 2 : 9; ap.push(sx * HALF, h, sz * HALF, sx * (HALF + E), lo, sz * HALF, sx * HALF, lo, sz * (HALF + E), sx * (HALF + E), lo, sz * (HALF + E)); ai.push(b, b + 1, b + 2, b + 2, b + 1, b + 3, b, b + 2, b + 1, b + 2, b + 3, b + 1); }
  const ag = new THREE.BufferGeometry(); ag.setAttribute('position', new THREE.Float32BufferAttribute(ap, 3)); ag.setIndex(ai); ag.computeVertexNormals();
  scene.add(new THREE.Mesh(ag, new THREE.MeshLambertMaterial({ color: 0x959a8a })));
  // river
  const water = new THREE.Mesh(new THREE.PlaneGeometry(2 * (HALF + E), 2 * (HALF + E)).rotateX(-Math.PI / 2), new THREE.MeshPhongMaterial({ color: 0x3f6f9e, transparent: true, opacity: 0.86, shininess: 90, specular: 0x8899aa }));
  water.position.y = WATER; scene.add(water); world.water = water;
}

// ---- buildings
const PAL = {
  brick: ['#8f4d3d', '#9b5a46', '#7e4236', '#a2644d', '#874838', '#93523a'], stone: ['#b3a58c', '#a39a86', '#c0b59c', '#958d7c'],
  concrete: ['#b9b6ae', '#a8a59d', '#c7c3b9', '#b0aca2'], glass: ['#6e8ca6', '#7d9bb2', '#5f7d98', '#8aa5b8', '#70909c'],
  house: ['#9b5a46', '#a86f55', '#b88b6a', '#8c5544', '#c2a385', '#7f4a3d', '#a19484', '#b56f58'] };
const NAMED = [[/^College Hall/, '#7d9079'], [/Fisher Fine Arts/, '#8e3327'], [/Irvine/, '#9a6b4f'], [/Huntsman/, '#a8674c'], [/Van Pelt/, '#8a6a55'], [/Franklin Field|Palestra/, '#93503c'], [/Museum/, '#8b4a39']];
// Drawn materials: every building gets a wall kind (brick, stone, gothic, concrete, glass, house), a wall colour, a deck colour and a
// pitched-roof colour. Buildings filmed in penn-video/ are set by hand from the recordings; the rest follow their type.
const STYLE = [   // name, kind, wall, flat roof, pitched roof
  [/Huntsman/, 'brick', '#a4483c', '#8a8676', '#5d7f93'], [/Meyerson/, 'brick', '#8e4a3a', '#45464b', '#86b8ac'],
  [/Annenberg Center/, 'brick', '#8a5a44', '#3d3f45', '#6f7478'], [/Buerger|Children/, 'glass', '#c3ccd2', '#d8d8d2', '#c3ccd2'],
  [/Fisher - Bennett/, 'brick', '#8f3f35', '#4a4c52', '#7f8f8a'], [/Hill College/, 'brick', '#9a4636', '#d9d7cf', '#9aa0a0'],
  [/Irvine/, 'gothic', '#7a3a30', '#44464c', '#5a5e66'], [/^The ARCH/, 'brick', '#7a5546', '#44464c', '#4a4f58'],
  [/Annenberg Public Policy/, 'glass', '#9a9478', '#d9d7cf', '#c9cdd0'], [/Annenberg School/, 'concrete', '#d2ccbc', '#3f4147', '#8a8f94'],
  [/Caster/, 'brick', '#7a5a48', '#44464c', '#44464c'], [/Addams/, 'brick', '#8f4337', '#44464c', '#7fb0a4'],
  [/Cohen Hall/, 'gothic', '#93a07c', '#3f434a', '#3f434a'], [/Dinan/, 'brick', '#8a4034', '#44464c', '#44464c'],
  [/Fisher Fine|Furness/, 'plainBrick', '#a2392e', '#4a3c3a', '#9a4a3c'], [/Houston Hall/, 'gothic', '#a39c8c', '#44464c', '#8f9499'],
  [/Lauder/, 'brick', '#6f5244', '#44464c', '#9aa0a0'], [/Lerner/, 'brick', '#7a3d33', '#44464c', '#4a4f58'],
  [/McNeil Building/, 'brick', '#8a4a3a', '#3f4147', '#8fa39a'], [/Franklin Field|Weightman/, 'brick', '#93503c', '#6a6660', '#8a8f94'],
  [/Solomon/, 'brick', '#5f4a3e', '#8a8372', '#8a8372'], [/Steinberg Conference/, 'brick', '#9a4a3c', '#cfcdc6', '#cfcdc6'],
  [/Steinberg Hall/, 'brick', '#7f4a3c', '#44464c', '#8fa39a'], [/Stiteler/, 'brick', '#5a463c', '#3f4147', '#3f4147'],
  [/Graduate School of Education/, 'glass', '#8fa894', '#3f4147', '#3f4147'], [/Vagelos/, 'brick', '#a34238', '#dcdad2', '#dcdad2'],
  [/Van Pelt Library/, 'brick', '#6e4f40', '#3f4147', '#3f4147'], [/Stuart Weitzman/, 'brick', '#8a3d33', '#44464c', '#4a4b50'],
  [/Williams Hall/, 'brick', '#7a4638', '#3f4147', '#8a8f94'], [/Wistar/, 'stone', '#b5a98f', '#d6d4cc', '#d6d4cc'],
  [/Franklin Building Annex/, 'brick', '#8a4a40', '#8f8a78', '#8f8a78'], [/Franklin Building/, 'concrete', '#74403c', '#3a3c42', '#3a3c42', [31.4, '#e4dac8']],
  [/Museum of Arch/, 'brick', '#8b4a39', '#4a4c52', '#8d3d2e'], [/Palestra/, 'brick', '#93503c', '#6a6660', '#8a8f94']];
const DECKS = ['#4a4c52', '#55575c', '#5f5b55', '#3f4146', '#6b6962'], SLATE = ['#4c525b', '#565b63', '#474c57', '#5a5f66', '#4f5a5c'], SHINGLE = ['#4a4541', '#55504a', '#403d3b', '#5b524a'];
// General-reference interpretation of penn-video and overhead_images; not photogrammetry.
// Dimensions are metres. Lower floors continue the upper facade, above a solid plinth.
const BUILDING_DETAILS = [
  [/Weiss Pav/, 'arcade', '#a27860', '#b8b6aa', '#adafa8', 4.5, 4.0],
  [/Caster/, 'brickPier', '#887563', '#484e4e', '#67746e', 3.5, 2.5],
  [/Addams/, 'brick', '#9d7966', '#4e5352', '#6d9485', 4.0, 3.6],
  [/Dinan/, 'brickPier', '#9a6655', '#4c504f', '#69756f', 3.8, 3.2],
  [/Fisher Fine|Furness/, 'plainBrick', '#a64f42', '#57534e', '#a04e43', 4.4, 3.3],
  [/Franklin Building Annex/, 'brick', '#9a6b5c', '#938c7b', '#8f9488', 3.5, 3.0],
  [/Franklin Building/, 'brickPier', '#a56959', '#4c5150', '#707c78', 3.7, 3.2],
  [/Meyerson/, 'brick', '#986352', '#454b4e', '#81a899', 3.8, 3.2],
  [/Franklin Field|Weightman/, 'brick', '#a27860', '#8d8980', '#79827f', 4.2, 3.6],
  [/Solomon/, 'brickPier', '#8b735e', '#575954', '#747e75', 3.8, 2.8],
  [/Stiteler/, 'brickPier', '#9c8369', '#505550', '#75837a', 3.7, 3.0],
  [/^College Hall/, 'gothic', '#92988b', '#9e5150', '#a45452', 4.0, 3.4],
  [/3401 Walnut/, 'concrete', '#b7b2a6', '#c0c1bc', '#6e9690', 3.6, 3.8],
  [/Buerger/, 'glass', '#b8c5c7', '#cbccc5', '#6e9293', 4.1, 2.5],
  [/CHOP Main/, 'brick', '#ae7061', '#a5a59c', '#7b8585', 3.8, 3.2],
  [/Huntsman/, 'brick', '#a65e4f', '#89877e', '#526d80', 4.0, 3.2],
  [/Hill College/, 'brick', '#a05b49', '#d3d2c8', '#8a9592', 3.2, 2.7],
  [/Irvine/, 'brick', '#945f4f', '#454a4a', '#959d9c', 4.8, 3.5],
  [/Fisher.*Bennett/, 'brick', '#96584b', '#535759', '#616f72', 3.8, 3.0],
  [/^The ARCH/, 'gothic', '#a18c70', '#4c5051', '#a8aaa0', 4.2, 3.3],
  [/Annenberg Public Policy/, 'glass', '#b5aa8b', '#d5d4cb', '#bbc1ba', 4.0, 2.8],
  [/Annenberg School/, 'concrete', '#c7bd9f', '#42484a', '#8c9692', 3.7, 3.2],
  [/Annenberg Center/, 'brick', '#a58b70', '#484a49', '#777d79', 4.2, 3.2],
  [/Cohen Hall/, 'gothic', '#b4a58a', '#474d50', '#535e63', 4.2, 3.4],
  [/Houston Hall/, 'gothic', '#ada58f', '#464a4c', '#727b7d', 4.2, 3.4],
  [/McNeil Building/, 'concrete', '#b2a38d', '#43484a', '#87948c', 3.5, 3.1],
  [/Stuart Weitzman/, 'brick', '#a66150', '#54595b', '#545e65', 3.8, 3.1],
  [/Van Pelt Library/, 'concrete', '#b8aa90', '#454b4c', '#788581', 4.0, 3.0],
  [/Steinberg Hall/, 'brick', '#925f50', '#474c4b', '#718e83', 3.6, 3.0],
  [/Steinberg Conference/, 'brick', '#a46d5c', '#c5c7bd', '#84978c', 3.5, 3.0],
  [/Wistar/, 'stone', '#b8ad95', '#c4c7be', '#929c97', 3.8, 3.2],
  [/Vagelos/, 'brick', '#ad6b5c', '#c1c3ba', '#a0aaa4', 3.8, 3.1],
  [/Lerner/, 'brick', '#995a4c', '#484e50', '#59656a', 3.7, 2.8],
  [/Lauder/, 'brick', '#996854', '#4d5252', '#a4aaa0', 3.6, 3.0],
  [/Williams Hall/, 'brick', '#8f6152', '#484e4e', '#65716e', 3.6, 3.0],
];
function facadeLayout(b) {
  if (b.facadeLayout) return b.facadeLayout;
  // Sample edges as well as corners: terrain can rise in the middle of a long wall.
  let grade = b.yt;
  for (const r of b.p) for (let i = 0; i < r.length; i += 2) {
    const j = (i + 2) % r.length, n = Math.max(1, Math.ceil(Math.hypot(r[j] - r[i], r[j + 1] - r[i + 1]) / 2));
    for (let k = 0; k <= n; k++) grade = Math.max(grade, terrainH(lerp(r[i], r[j], k / n), lerp(r[i + 1], r[j + 1], k / n)));
  }
  const detail = BUILDING_DETAILS.find(d => d[0].test(b.name || ''));
  return b.facadeLayout = { base: grade + 0.45, floor: b.district==='pavilion'?5.5:b.district==='quadrangle'?3.4:b.district?3.7:detail?detail[5]:3.5, bay: b.district==='quadrangle'?2.7:b.district==='pavilion'?3.6:detail?detail[6]:2.7 };
}
function buildingStyle(b) {
  if (b.st) return b.st;
  const districts={quadrangle:['quad','#785248','#444a50','#50585e'],hup:['brick','#906b62','#c0c1b8','#697573'],chop:['brickPier','#bd8b7d','#c4c5bb','#7b8985'],pavilion:['hospitalBand','#ae806d','#b4b7ac','#708477']};
  if(districts[b.district]){const[k,w,d,p]=districts[b.district];return b.st={kind:k,wall:new THREE.Color(w),deck:new THREE.Color(d),pitch:new THREE.Color(p)};}
  const r = hash(b.id), r2 = hash(b.id * 7 + 3), c = new THREE.Color(), nm = b.name || ''; let kind, pal, deck, pitch;
  for (const [re, k, w, d, p, band] of BUILDING_DETAILS.map(d => d.slice(0, 5)).concat(STYLE)) if (re.test(nm)) return b.st = { kind: k, wall: c.set(w), deck: new THREE.Color(d), pitch: new THREE.Color(p), band: band || (STYLE.find(d => d[0].test(nm)) || [])[5] };
  if (b.fc) { c.setRGB(b.fc[0] / 255, b.fc[1] / 255, b.fc[2] / 255, THREE.SRGBColorSpace); const k = {}; c.getHSL(k);          // the street photos only vote for a family of material
    if ((k.h < 0.08 || k.h > 0.93) && k.s > 0.14) pal = 'brick'; else if (k.l > 0.58 && k.s < 0.25) pal = r < 0.5 ? 'stone' : 'concrete'; else if (k.h > 0.5 && k.h < 0.7 && k.s > 0.12) pal = 'glass'; }
  if (!pal) {
    if (b.maxTop - b.yt > 48) pal = r < 0.72 ? 'glass' : 'concrete';
    else if (/hospital/.test(b.k || '') || /Hospital|Medicine|Medical|Perelman Center/.test(nm)) pal = r < 0.6 ? 'concrete' : 'glass';
    else if (b.penn) pal = r < 0.55 ? 'brick' : r < 0.85 ? 'stone' : 'concrete';
    else if (/house|residential|terrace|detached|apartments/.test(b.k || '') || b.a < 240) pal = 'house';
    else pal = r < 0.5 ? 'brick' : r < 0.8 ? 'concrete' : 'stone';
  }
  if (b.maxTop - b.yt > 60 && pal === 'brick') pal = 'concrete';
  c.set(PAL[pal][Math.floor(r2 * PAL[pal].length)]).multiplyScalar(0.92 + hash(b.id * 13 + 1) * 0.16);
  const old = b.penn && b.penn.year && b.penn.year < 1935; kind = pal === 'stone' && old ? 'gothic' : pal === 'house' ? 'house' : pal;
  deck = new THREE.Color((pal === 'glass' || pal === 'concrete') && hash(b.id + 9) < 0.45 ? '#cfcdc6' : DECKS[(hash(b.id + 2) * DECKS.length) | 0]);
  pitch = new THREE.Color(old && hash(b.id * 3 + 2) < 0.12 ? '#6f9c8c' : b.penn || b.a > 400 ? SLATE[(hash(b.id + 5) * SLATE.length) | 0] : SHINGLE[(hash(b.id + 5) * SHINGLE.length) | 0]);
  return b.st = { kind, wall: c, deck, pitch };
}
function buildingColor(b) { return buildingStyle(b).wall; }
const KINDS = ['quad', 'hospitalBand','brick', 'stone', 'gothic', 'concrete', 'glass', 'house', 'brickPier', 'arcade', 'plainBrick'];
function wallTextures(kind) {        // 2 x 2 cells, one cell = one 2.7 m bay of one 3.5 m floor: colour, tint mask (white = takes the wall colour), night glow
  const N = 512, S = N / 2, mk = () => { const c = document.createElement('canvas'); c.width = c.height = N; return c; }, ca = mk(), cm = mk(), ce = mk(), g = ca.getContext('2d'), m = cm.getContext('2d'), e = ce.getContext('2d');
  const TRIM = '#ddd6c2', FRAME = '#f1efe8', seed = KINDS.indexOf(kind) * 97; let q = 0; const rnd = () => hash(seed + (q++) * 13.37);
  g.fillStyle = '#ececec'; g.fillRect(0, 0, N, N); m.fillStyle = '#fff'; m.fillRect(0, 0, N, N); e.fillStyle = '#000'; e.fillRect(0, 0, N, N);
  if (kind === 'brick' || kind === 'house' || kind === 'brickPier' || kind === 'arcade' || kind === 'plainBrick' || kind === 'quad') for (let y = 0; y < N; y += 8) { g.fillStyle = '#cfcfcf'; g.fillRect(0, y, N, 1.5); for (let x = (y / 8 % 2) * 12; x < N; x += 24) { g.fillRect(x, y, 1.5, 8); if (rnd() < 0.3) { g.fillStyle = rnd() < 0.5 ? '#dedede' : '#f6f6f6'; g.fillRect(x + 2, y + 2, 21, 6); g.fillStyle = '#cfcfcf'; } } }
  else if (kind === 'stone' || kind === 'gothic') for (let y = 0; y < N; y += 32) for (let x = (y / 32 % 2) * 32 - 64; x < N; x += 64) { g.fillStyle = ['#e2e2e2', '#f4f4f4', '#d8d8d8', '#ebebeb'][(rnd() * 4) | 0]; g.fillRect(x + 1, y + 1, 62, 30); g.fillStyle = '#c4c4c4'; g.fillRect(x, y, 64, 1.5); g.fillRect(x, y, 1.5, 32); }
  else if (kind === 'concrete') { g.fillStyle = '#d0d0d0'; for (let x = 0; x < N; x += S) g.fillRect(x, 0, 2, N); for (let y = 0; y < N; y += S) g.fillRect(0, y, N, 2); }
  const fixed = (fn) => { fn(g); m.save(); m.fillStyle = '#000'; m.strokeStyle = '#000'; fn(m, true); m.restore(); };
  const glass = (x, y, w, h) => { fixed((c, mask) => { if (!mask) { const gr = c.createLinearGradient(x, y, x + w * 0.4, y + h); gr.addColorStop(0,kind==='hospitalBand'?'#535966':'#6a7f95');gr.addColorStop(.45,kind==='hospitalBand'?'#303745':'#34424f');gr.addColorStop(1,kind==='hospitalBand'?'#262d3c':'#27323d'); c.fillStyle = gr; } c.fillRect(x, y, w, h); });
    const lit = rnd(); if (lit > 0.45) { e.fillStyle = lit > 0.8 ? '#ffe2a8' : lit > 0.62 ? '#ffd089' : '#cfe0ff'; e.globalAlpha = 0.5 + rnd() * 0.5; e.fillRect(x, y, w, h); e.globalAlpha = 1; } };
  const bar = (x, y, w, h, colr) => fixed((c, mask) => { if (!mask) c.fillStyle = colr; c.fillRect(x, y, w, h); });
  for (let cy = 0; cy < 2; cy++) for (let cx = 0; cx < 2; cx++) { const x0 = cx * S, y0 = cy * S; if (kind === 'plainBrick') continue;
    if (kind === 'hospitalBand') {
      glass(x0,y0+74,S,76);bar(x0,y0+72,S,3,'#aba69b');bar(x0,y0+150,S,3,'#a6a9a5');
      for(let y=y0+170;y<y0+S;y+=8){g.fillStyle='rgba(50,45,40,.08)';g.fillRect(x0,y,S,1);}
    }
    else if (kind === 'quad') {
      bar(x0,y0+12,S,11,'#b9b5a2');const wx=x0+69,wy=y0+61,ww=118,hh=152;
      bar(wx-12,wy-14,ww+24,hh+29,'#bcb8a8');glass(wx,wy,ww,hh);bar(wx+ww/2-3,wy,6,hh,'#c6c0ac');bar(wx,wy+hh*.5,ww,6,'#c6c0ac');bar(wx-18,wy+hh+4,ww+36,9,'#c1bca8');
    }
    else if (kind === 'glass') { glass(x0 + 6, y0 + 40, S - 12, S - 46); bar(x0 + S / 2 - 3, y0 + 40, 6, S - 46, '#c9ced2'); bar(x0, y0 + 150, S, 5, '#c9ced2'); }
    else if (kind === 'arcade') {
      const arch = (c, mask) => { c.beginPath(); c.moveTo(x0 + 40, y0 + 222); c.lineTo(x0 + 40, y0 + 118); c.arc(x0 + 128, y0 + 118, 88, Math.PI, 0); c.lineTo(x0 + 216, y0 + 222); c.closePath(); c.fill(); };
      fixed((c, mask) => { if (!mask) c.fillStyle = '#c6b498'; arch(c, mask); });
      fixed((c, mask) => { if (!mask) c.fillStyle = '#293235'; c.beginPath(); c.moveTo(x0 + 52, y0 + 222); c.lineTo(x0 + 52, y0 + 118); c.arc(x0 + 128, y0 + 118, 76, Math.PI, 0); c.lineTo(x0 + 204, y0 + 222); c.closePath(); c.fill(); });
      bar(x0, y0 + 235, S, 12, '#b6aa94');
    }
    else if (kind === 'brickPier') {
      bar(x0 + 5, y0, 17, S, '#c6bba7'); bar(x0, y0 + 8, S, 14, '#b9ae98');
      glass(x0 + 38, y0 + 48, S - 63, 164);
      bar(x0 + 38, y0 + 48, S - 63, 7, '#514b42');
      bar(x0 + 130, y0 + 48, 5, 164, '#b4ab98');
      bar(x0 + 33, y0 + 212, S - 53, 9, '#c6bba7');
    }
    else if (kind === 'concrete') { glass(x0 + 16, y0 + 70, S - 32, 120); for (const k of [0.33, 0.66]) bar(x0 + 16 + (S - 32) * k - 2, y0 + 70, 4, 120, '#3a3f45'); bar(x0 + 12, y0 + 190, S - 24, 8, '#f4f4f0'); }
    else if (kind === 'gothic') { bar(x0, y0 + 6, S, 14, TRIM);
      for (const px of [x0 + S * 0.33, x0 + S * 0.67]) { const ww = 52, top = y0 + 78, bot = y0 + S - 44;
        const arch = (c, grow) => { c.beginPath(); c.moveTo(px - ww / 2 - grow, bot + grow); c.lineTo(px - ww / 2 - grow, top + 26); c.quadraticCurveTo(px - ww / 2 - grow, top - 4 - grow, px, top - 18 - grow * 1.6); c.quadraticCurveTo(px + ww / 2 + grow, top - 4 - grow, px + ww / 2 + grow, top + 26); c.lineTo(px + ww / 2 + grow, bot + grow); c.closePath(); c.fill(); };
        fixed((c, mask) => { if (!mask) c.fillStyle = TRIM; arch(c, 8); }); fixed((c, mask) => { if (!mask) c.fillStyle = '#2a3340'; arch(c, 0); });
        const lit = rnd(); if (lit > 0.5) { e.fillStyle = lit > 0.75 ? '#ffe2a8' : '#ffd089'; e.globalAlpha = 0.6; e.fillRect(px - ww / 2, top + 10, ww, bot - top - 10); e.globalAlpha = 1; }
        bar(px - 2, top - 8, 4, bot - top + 8, TRIM); bar(px - ww / 2, (top + bot) / 2 + 8, ww, 4, TRIM); } }
    else { const hs = kind === 'house', ww = hs ? 84 : 104, wh = hs ? 128 : 150, wx = x0 + (S - ww) / 2, wy = y0 + (hs ? 66 : 54);
      bar(wx - 10, wy - 16, ww + 20, 16, TRIM); bar(wx - 8, wy + wh, ww + 16, 10, TRIM); bar(wx - 4, wy - 2, ww + 8, wh + 4, FRAME); glass(wx, wy, ww, wh); bar(wx + ww / 2 - 2, wy, 4, wh, FRAME); bar(wx, wy + wh * 0.48, ww, 4, FRAME);
      if (kind === 'stone') bar(x0, y0 + 4, S, 10, TRIM); }
  }
  const tex = c => { const t = new THREE.CanvasTexture(c); t.wrapS = t.wrapT = THREE.RepeatWrapping; t.anisotropy = renderer.capabilities.getMaxAnisotropy(); return t; }, ta = tex(ca), tm = tex(cm), te = tex(ce); ta.colorSpace = te.colorSpace = THREE.SRGBColorSpace;
  const mat = new THREE.MeshLambertMaterial({ vertexColors: true, map: ta, alphaMap: tm, emissiveMap: te, emissive: 0x000000 });
  mat.onBeforeCompile = sh => { sh.fragmentShader = sh.fragmentShader.replace('#include <map_fragment>', 'vec4 txl = texture2D( map, vMapUv ); float tmk = texture2D( alphaMap, vAlphaMapUv ).g;').replace('#include <color_fragment>', 'diffuseColor.rgb *= mix( txl.rgb, txl.rgb * vColor.rgb, tmk );').replace('#include <alphamap_fragment>', ''); };
  return mat;
}
const wallMats = [], roofMats = [], facadeMeshes = [], lmMats = [];
function buildBuildings() {
  const KA = {}; for (const k of KINDS) KA[k] = { P: [], N: [], C: [], U: [] }; let P, Nn, C, U; const useKind = k => { const a = KA[k] || KA.brick; P = a.P; Nn = a.N; C = a.C; U = a.U; };
  const RPs = [[], [], [], []], RCs = [[], [], [], []], RUs = [[], [], [], []]; let RT = 0;
  // photo facades: walls that have a rectified street-level photo (tools/facades.py) go to per-atlas meshes
  const FAC = Q.has('photo') ? window.PENN_FACADES || [] : [], FP = FAC.map(() => []), FN = FAC.map(() => []), FU = FAC.map(() => []); let curB = null, curE = null;
  const edgesOf = b => { if (!b.ft || !FAC.length) return null; return b.ft.map(([ri, i, pg, x, y, w, h, H]) => { const r = b.p[ri], n = r.length / 2, j = (i + 1) % n, ax = r[i * 2], az = r[i * 2 + 1], dx = r[j * 2] - ax, dz = r[j * 2 + 1] - az; return { ax, az, dx, dz, l2: dx * dx + dz * dz, pg, x, y, w, h, H }; }); };
  const facadeFor = (ax, az, bx, bz) => { if (!curE) return null; for (const e of curE) { const ta = ((ax - e.ax) * e.dx + (az - e.az) * e.dz) / e.l2, tb = ((bx - e.ax) * e.dx + (bz - e.az) * e.dz) / e.l2; if (ta < -0.02 || ta > 1.02 || tb < -0.02 || tb > 1.02) continue; if (Math.hypot(ax - e.ax - ta * e.dx, az - e.az - ta * e.dz) < 0.45 && Math.hypot(bx - e.ax - tb * e.dx, bz - e.az - tb * e.dz) < 0.45) return e; } return null; };
  const fpush = (e, x, y, z, nx, nz) => { const t = clamp(((x - e.ax) * e.dx + (z - e.az) * e.dz) / e.l2, 0, 1), sv = clamp((y - curB.yt) / e.H, 0, 1); FP[e.pg].push(x, y, z); FN[e.pg].push(nx, 0, nz); FU[e.pg].push((e.x + 0.5 + t * (e.w - 1)) / 4096, 1 - (e.y + 0.5 + (1 - sv) * (e.h - 1)) / 4096); };
  const tileOf = (x, z) => (z >= 0 ? 2 : 0) + (x >= 0 ? 1 : 0), rpush = (x, y, z, k) => { const x0 = RT & 1 ? 0 : -HALF, z0 = RT & 2 ? 0 : -HALF; RPs[RT].push(x, y, z); RCs[RT].push(k.r, k.g, k.b); RUs[RT].push((x - x0) / HALF, 1 - (z - z0) / HALF); };
  const col = new THREE.Color(), rc = new THREE.Color(), roofGrey = new THREE.Color('#5c5d62');
  const B = 2;
  function prism(rings, y0, y1, yv, wc, rcol) {
    const layout = facadeLayout(curB), base = Math.max(y0, layout.base), H = y1 - base;
    const nf = H >= 3 ? Math.floor(H / layout.floor) : 0;
    rings.forEach((r, ri) => {
      let area = 0; const n = r.length / 2; for (let i = 0, j = n - 1; i < n; j = i++) area += r[j * 2] * r[i * 2 + 1] - r[i * 2] * r[j * 2 + 1];
      const sgn = (area > 0 ? 1 : -1) * (ri ? -1 : 1);
      for (let i = 0; i < n; i++) {
        const j = (i + 1) % n, ax = r[i * 2], az = r[i * 2 + 1], bx = r[j * 2], bz = r[j * 2 + 1], dx = bx - ax, dz = bz - az, len = Math.hypot(dx, dz); if (len < 0.05) continue;
        const nx = sgn * dz / len, nz = -sgn * dx / len, nb = len < 2.2 ? 0 : Math.max(1, Math.round(len / layout.bay));
        const sh = 0.92 + 0.08 * hash((ax * 31 + az * 17) | 0), fe = facadeFor(ax, az, bx, bz);
        const strip = (lo, hi, windows) => {
          if (hi <= lo) return;
          const a0 = [ax, lo, az, 0, 0], a1 = [ax, hi, az, 0, windows ? nf / B : 0], b0 = [bx, lo, bz, nb / B, 0], b1 = [bx, hi, bz, nb / B, windows ? nf / B : 0];
          for (const q of sgn > 0 ? [a0, b1, b0, a0, a1, b1] : [a0, b0, b1, a0, b1, a1]) {
            if (fe) { fpush(fe, q[0], q[1], q[2], nx, nz); continue; }
            P.push(q[0], q[1], q[2]); Nn.push(nx, 0, nz); C.push(wc.r * sh, wc.g * sh, wc.b * sh); U.push(windows ? q[3] : 0.01, windows ? q[4] : 0.01);
          }
        };
        strip(y0, Math.min(base, y1), false); strip(base, y1, !!(nf && nb));
      }
    });
    const cont = [], holes = []; const toV = r => { const o = []; for (let i = 0; i < r.length; i += 2) o.push(new THREE.Vector2(r[i], r[i + 1])); return o; };
    cont.push(...toV(rings[0])); for (let i = 1; i < rings.length; i++) holes.push(toV(rings[i]));
    const all = cont.concat(...holes), tris = THREE.ShapeUtils.triangulateShape(cont, holes);
    for (const t of tris) { let [a, b, c] = t.map(i => all[i]); if ((b.x - a.x) * (c.y - a.y) - (b.y - a.y) * (c.x - a.x) > 0) { const s = b; b = c; c = s; } RT = tileOf((a.x + b.x + c.x) / 3, (a.y + b.y + c.y) / 3); for (const v of [a, b, c]) rpush(v.x, y1, v.y, rcol); }
  }
  const pitchCol = new THREE.Color();
  // hand-drawn fronts: one wall of a building gets its own drawing instead of the repeating wall tile
  function meyersonFront(g, w, h) {       // 14.8 m x 19.9 m: glazed entrance, concrete fascia with the school's name, three floors of five recessed balconies
    const m = h / 19.9, Y = y => h - y * m, CON = '#b9b2a2', CONS = '#8f897b', GL = '#1e2630';
    g.fillStyle = CON; g.fillRect(0, 0, w, h);
    g.fillStyle = '#151a20'; g.fillRect(0, Y(4.6), w, 4.6 * m);                                                  // entrance: dark glass set back under the fascia
    for (let i = 0; i <= 8; i++) { g.fillStyle = '#3a4048'; g.fillRect(i * w / 8 - 3, Y(4.6), 6, 4.6 * m); }
    g.fillStyle = '#3a4048'; g.fillRect(0, Y(2.6), w, 5);
    for (const cx of [w * 0.44, w * 0.56]) { g.fillStyle = '#0c0f13'; g.fillRect(cx - w * 0.045, Y(2.5), w * 0.09, 2.5 * m); g.strokeStyle = '#59616b'; g.lineWidth = 4; g.strokeRect(cx - w * 0.045, Y(2.5), w * 0.09, 2.5 * m); g.beginPath(); g.moveTo(cx, Y(2.5)); g.lineTo(cx, Y(0)); g.stroke(); }
    const gr = g.createLinearGradient(0, Y(4.6), 0, Y(3.4)); gr.addColorStop(0, 'rgba(0,0,0,0.75)'); gr.addColorStop(1, 'rgba(0,0,0,0)'); g.fillStyle = gr; g.fillRect(0, Y(4.6), w, 1.2 * m);
    g.fillStyle = CON; g.fillRect(0, Y(6.0), w, 1.4 * m); g.fillStyle = CONS; g.fillRect(0, Y(4.6) - 4, w, 4);
    g.fillStyle = '#efeadc'; g.font = '600 ' + Math.round(0.62 * m) + 'px Georgia, serif'; g.textAlign = 'center'; g.textBaseline = 'middle'; try { g.letterSpacing = Math.round(0.42 * m) + 'px'; } catch (e) {} g.fillText('SCHOOL OF DESIGN', w / 2, Y(5.3));
    const fl = 3.85, pier = w * 0.028, bw = (w - pier) / 5;
    for (let k = 0; k < 3; k++) for (let i = 0; i < 5; i++) { const x = pier + i * bw, yb = 6.0 + k * fl, yt = yb + fl - 0.45, X0 = x, X1 = x + bw - pier;
      g.fillStyle = GL; g.fillRect(X0, Y(yt), X1 - X0, (yt - yb) * m);                                           // the recess
      const gg = g.createLinearGradient(0, Y(yt), 0, Y(yb)); gg.addColorStop(0, 'rgba(0,0,0,0.85)'); gg.addColorStop(0.45, 'rgba(0,0,0,0.25)'); gg.addColorStop(1, 'rgba(0,0,0,0)'); 
      g.fillStyle = '#4a5866'; g.fillRect(X0 + 6, Y(yt - 0.5), X1 - X0 - 12, (yt - yb - 0.5) * m); g.fillStyle = '#27303a'; g.fillRect((X0 + X1) / 2 - 3, Y(yt - 0.5), 6, (yt - yb - 0.5) * m);   // glass wall at the back
      g.fillStyle = gg; g.fillRect(X0, Y(yt), X1 - X0, (yt - yb) * m);
      g.strokeStyle = '#d5d2c8'; g.lineWidth = 3; g.beginPath(); g.moveTo(X0, Y(yb + 1.05)); g.lineTo(X1, Y(yb + 1.05)); for (let r = 0; r <= 10; r++) { const rx = X0 + (X1 - X0) * r / 10; g.moveTo(rx, Y(yb + 1.05)); g.lineTo(rx, Y(yb)); } g.stroke();   // railing
    }
    g.fillStyle = CONS; for (let k = 0; k <= 3; k++) g.fillRect(0, Y(6.0 + k * fl) , w, 3);
    g.fillStyle = CON; g.fillRect(0, 0, w, Y(17.55)); g.fillStyle = CONS; g.fillRect(0, Y(17.55) - 3, w, 6);
    for (let y = 0; y < h; y += 37) { g.fillStyle = 'rgba(0,0,0,0.035)'; g.fillRect(0, y, w, 1); }
  }
  const FRONTS = { 32119587: [{ a: [102.8, -240.2], b: [117.5, -238.4], w: 1024, h: 1376, draw: meyersonFront }, { a: [90.0, -240.1], b: [102.6, -238.6], plain: 1 }, { a: [117.1, -236.0], b: [130.4, -234.4], plain: 1 }] };   // the two brick stair towers beside the entrance have no windows
  const frontFor = (b, ax, az, bx, bz) => { for (const f of FRONTS[b.id] || []) { const dx = f.b[0] - f.a[0], dz = f.b[1] - f.a[1], l2 = dx * dx + dz * dz, ta = ((ax - f.a[0]) * dx + (az - f.a[1]) * dz) / l2, tb = ((bx - f.a[0]) * dx + (bz - f.a[1]) * dz) / l2;
    if (ta > -0.05 && ta < 1.05 && tb > -0.05 && tb < 1.05 && Math.abs(ta - tb) > 0.5 && Math.hypot(ax - f.a[0] - ta * dx, az - f.a[1] - ta * dz) < 0.6 && Math.hypot(bx - f.a[0] - tb * dx, bz - f.a[1] - tb * dz) < 0.6) { f.P = f.P || []; f.N = f.N || []; f.U = f.U || []; return [f, ta, tb]; } } return null; };
  const closeFronts = b => { for (const f of FRONTS[b.id] || []) { if (!f.P || !f.P.length) continue; const gg = new THREE.BufferGeometry(); gg.setAttribute('position', new THREE.Float32BufferAttribute(f.P, 3)); gg.setAttribute('normal', new THREE.Float32BufferAttribute(f.N, 3)); gg.setAttribute('uv', new THREE.Float32BufferAttribute(f.U, 2));
    const t = drawnTex(f.w, f.h, f.draw); t.wrapS = t.wrapT = THREE.ClampToEdgeWrapping; const m = new THREE.Mesh(gg, new THREE.MeshLambertMaterial({ map: t })); m.castShadow = m.receiveShadow = true; scene.add(m); } };
  // roofs of the filmed halls: the orthoimage baked from the Google Maps 3D recording (tools/video_tex.py), kept apart from the drawn walls
  let sink = null; const openSink = lm => { sink = lm && lm.roof && (Q.has('videoroof') || Q.has('photo')) && !Q.has('plainroofs') ? { P: [], N: [], U: [], lm } : null; };
  const spush = (x, y, z, nx, ny, nz) => { const [rx0, rn1, ppm] = sink.lm.roof; sink.P.push(x, y, z); sink.N.push(nx, ny, nz); sink.U.push((x - rx0) * ppm / sink.lm.w, 1 - (rn1 + z) * ppm / sink.lm.h); };
  const closeSink = () => { if (!sink || !sink.P.length) { sink = null; return 0; } const g = new THREE.BufferGeometry(); g.setAttribute('position', new THREE.Float32BufferAttribute(sink.P, 3)); g.setAttribute('normal', new THREE.Float32BufferAttribute(sink.N, 3)); g.setAttribute('uv', new THREE.Float32BufferAttribute(sink.U, 2));
    const tex = new THREE.Texture(); tex.colorSpace = THREE.SRGBColorSpace; tex.anisotropy = renderer.capabilities.getMaxAnisotropy(); const im = new Image(); im.onload = () => { tex.image = im; tex.needsUpdate = true; }; im.src = sink.lm.img;
    const m = new THREE.Mesh(g, new THREE.MeshLambertMaterial({ map: tex })); m.castShadow = m.receiveShadow = true; scene.add(m); const n = sink.P.length / 9; sink = null; return n; };
  const onOutline = (b, x, z) => { for (const r of b.p) if (distRing(r, x, z) < 0.7) return true; return false; };
  function lidarRoof(b, wc, rcol) {
    const bst = buildingStyle(b), bandC = bst.band ? new THREE.Color(bst.band[1]) : null; pitchCol.copy(bst.pitch);
    let zb = 1e9;
    { // one body: a deck over the whole footprint just under the lowest roof face, so a gap between faces never opens down to the ground
 for (const f of b.rf) { const r = f.p[0]; for (let i = 0; i < r.length; i += 2) zb = Math.min(zb, f.y(r[i], r[i + 1])); } zb = Math.max(zb, b.y + 2) - 0.05;
      const tv = r => { const o = []; for (let i = 0; i < r.length; i += 2) o.push(new THREE.Vector2(r[i], r[i + 1])); return o; }, cont = tv(b.p[0]), holes = b.p.slice(1).map(tv), all = cont.concat(...holes);
      for (const t of THREE.ShapeUtils.triangulateShape(cont, holes)) { let [a, c, d] = t.map(i => all[i]); if ((c.x - a.x) * (d.y - a.y) - (c.y - a.y) * (d.x - a.x) > 0) { const s = c; c = d; d = s; } RT = tileOf((a.x + c.x + d.x) / 3, (a.y + c.y + d.y) / 3); for (const v of [a, c, d]) rpush(v.x, zb, v.y, rcol); } }
    // A closed structural body also backs buildings with incomplete source wall edges.
    for (const [ri,r] of b.p.entries()) {
      let area=0;for(let i=0,j=r.length-2;i<r.length;j=i,i+=2)area+=r[j]*r[i+1]-r[i]*r[j+1];
      const sg=(area>0?1:-1)*(ri?-1:1);
      for(let i=0;i<r.length;i+=2){const j=(i+2)%r.length,dx=r[j]-r[i],dz=r[j+1]-r[i+1],l=Math.hypot(dx,dz);if(l<.01)continue;
        const nx=sg*dz/l,nz=-sg*dx/l,ax=r[i]-nx*.015,az=r[i+1]-nz*.015,bx=r[j]-nx*.015,bz=r[j+1]-nz*.015;
        const aa=[ax,b.y,az],ab=[ax,zb,az],ba=[bx,b.y,bz],bb=[bx,zb,bz];
        for(const q of sg>0?[aa,bb,ba,aa,ab,bb]:[aa,ba,bb,aa,bb,ab]){P.push(...q);Nn.push(nx,0,nz);C.push(wc.r,wc.g,wc.b);U.push(.01,.01);}
      }
    }
    for (const f of b.rf) {
      const slope = Math.atan(Math.hypot(f.pl[0], f.pl[1])) * 57.3, fcol = f.c ? new THREE.Color(f.c) : null, k = f.finish ? new THREE.Color({slate:'#959d9c',garden:'#788346',quadSlate:'#50585e',membrane:'#42494d',copper:'#78968b',metal:'#7c8984'}[f.finish]) : fcol || (slope < 6 ? rcol : pitchCol), y0 = Math.max(f.wallBase || b.y, fcol || f.w ? Math.max(b.y, zb - 0.3) : b.y), band = !fcol && !f.w && bst.band ? b.yt + bst.band[0] : 1e9;      // f.c: a plain box (roof plant); band: plain top storey
      if(!f.roofOnly) f.p.forEach((r, ri) => {
        let area = 0; const n = r.length / 2; for (let i = 0, j = n - 1; i < n; j = i++) area += r[j * 2] * r[i * 2 + 1] - r[i * 2] * r[j * 2 + 1];
        const sgn = (area > 0 ? 1 : -1) * (ri ? -1 : 1); let u = 0;
        for (let i = 0; i < n; i++) {
          const j = (i + 1) % n, ax = r[i * 2], az = r[i * 2 + 1], bx = r[j * 2], bz = r[j * 2 + 1], dx = bx - ax, dz = bz - az, l = Math.hypot(dx, dz); if (l < 0.03) continue;
          let wallColour=wc;
          if(b.district==='hup') { const mx=(ax+bx)/2,mn=-(az+bz)/2,light=mx>35||mn<-28;useKind(light?'concrete':'brick');wallColour=new THREE.Color(light?'#c3bfb1':'#936e65'); }
          else useKind(bst.kind);
          const ya = f.y(ax, az), yb = f.y(bx, bz), nx = sgn * dz / l, nz = -sgn * dx / l, sh = 0.94 + 0.06 * hash((ax * 31 + az * 17) | 0);
          // windows only on walls that stand on the building's outline, and always as whole bays and whole floors:
          // nb bays fitted to the wall's length, nf floors fitted to its height, anything above the last full floor left plain
          let outer = onOutline(b, ax, az) && onOutline(b, bx, bz) && onOutline(b, (ax + bx) / 2, (az + bz) / 2), ylo = facadeLayout(b).base; const top = Math.min(ya, yb, band);
          if (!outer && !fcol && !f.w) { const rv = roofTop[Math.floor(((az + bz) / 2 + nz * 2.4 + HALF) / 2) * DN + Math.floor(((ax + bx) / 2 + nx * 2.4 + HALF) / 2)], low = rv > -1e8 ? rv : b.yt; if (top - low >= 7) { outer = true; ylo = low + 0.45; } }   // a set-back upper part two floors or more above the roof beside it (a tower) has windows too
          const Hf = top - ylo, nb = l < (b.district==='pavilion'?.1:2.2) ? 0 : Math.max(1, Math.round(l / facadeLayout(b).bay)), nf = Hf < 3 ? 0 : Math.floor(Hf / facadeLayout(b).floor), win = b.id!==51469213 && outer && nb && nf && !fcol && !f.w && !f.blank;
          const vf = y => clamp(b.district==='pavilion'?(y-ylo)/facadeLayout(b).floor:(y-ylo)/Hf*nf, 0, nf + 0.02) / B, A0 = [ax, y0, az, 0, 0], A1 = [ax, ya, az, 0, win ? vf(ya) : 0], B0 = [bx, y0, bz, nb / B, 0], B1 = [bx, yb, bz, nb / B, win ? vf(yb) : 0];
          const fe = facadeFor(ax, az, bx, bz);
          const wq = (a0, a1, b0, b1, cc, plain) => { for (const q of sgn > 0 ? [a0, b1, b0, a0, a1, b1] : [a0, b0, b1, a0, b1, a1]) { if (fe) { fpush(fe, q[0], q[1], q[2], nx, nz); continue; } P.push(q[0], q[1], q[2]); Nn.push(nx, 0, nz); C.push(cc.r * sh, cc.g * sh, cc.b * sh); if (b.id === 51469206) U.push((q[0] * dx + q[2] * dz) / l / 5.4, (q[1] - b.yt) / 7); else U.push(plain ? 0.01 : q[3], plain ? 0.01 : q[4]); } };
          const fr = !fcol && !f.w && FRONTS[b.id] ? frontFor(b, ax, az, bx, bz) : null;
          if (win && ylo > y0) { // the foundation never repeats a window tile below grade
            wq(A0, [ax, ylo, az, 0, 0], B0, [bx, ylo, bz, nb / B, 0], wallColour, true);
            A0[1] = B0[1] = ylo;
          }
          if(win && b.district==='pavilion'){const cap=ylo+nf*facadeLayout(b).floor,am=[ax,cap,az,0,nf/B],bm=[bx,cap,bz,nb/B,nf/B];wq(A0,am,B0,bm,wallColour,false);wq(am,A1,bm,B1,wallColour,true);}
          else if (fr && fr[0].plain) wq(A0, A1, B0, B1, wallColour, true);
          else if (fr) { const [ff, ta, tb] = fr, H = Math.max(ya, yb) - y0, a0 = [ax, y0, az, ta, 0], a1 = [ax, ya, az, ta, (ya - y0) / H], b0 = [bx, y0, bz, tb, 0], b1 = [bx, yb, bz, tb, (yb - y0) / H]; for (const q of sgn > 0 ? [a0, b1, b0, a0, a1, b1] : [a0, b0, b1, a0, b1, a1]) { ff.P.push(q[0], q[1], q[2]); ff.N.push(nx, 0, nz); ff.U.push(q[3], q[4]); } }
          else if (fcol || f.w) wq(A0, A1, B0, B1, f.w ? wallColour : fcol, true);
          else if (Math.min(ya, yb) > band + 0.5) { const Am = [ax, band, az, 0, vf(band)], Bm = [bx, band, bz, nb / B, vf(band)]; wq(A0, Am, B0, Bm, wallColour, !win); wq(Am, A1, Bm, B1, bandC, true); }
          else if (win && Math.abs(ya - yb) > 0.4) { const Am = [ax, top, az, 0, vf(top)], Bm = [bx, top, bz, nb / B, vf(top)]; wq(A0, Am, B0, Bm, wallColour, false); wq(Am, A1, Bm, B1, wallColour, true); }   // sloping top: windows on the level part, plain wall in the gable
          else wq(A0, A1, B0, B1, wallColour, !win);
        }
      });
      const toV = r => { const o = []; for (let i = 0; i < r.length; i += 2) o.push(new THREE.Vector2(r[i], r[i + 1])); return o; }, cont = toV(f.p[0]), holes = f.p.slice(1).map(toV), all = cont.concat(...holes);
      for (const t of THREE.ShapeUtils.triangulateShape(cont, holes)) { let [a, c, d] = t.map(i => all[i]); if ((c.x - a.x) * (d.y - a.y) - (c.y - a.y) * (d.x - a.x) > 0) { const s = c; c = d; d = s; } RT = tileOf((a.x + c.x + d.x) / 3, (a.y + c.y + d.y) / 3); { const nl = Math.hypot(f.pl[0], f.pl[1], 1); for (const v of [a, c, d]) { if (sink) spush(v.x, f.y(v.x, v.y), v.y, -f.pl[0] / nl, 1 / nl, f.pl[1] / nl); else rpush(v.x, f.y(v.x, v.y), v.y, k); } } }
    }
  }
  // landmarks: roofs and walls textured from Google Maps 3D screen recordings (tools/video_tex.py), one atlas per building
  const LM = window.PENN_LANDMARKS || {};
  // clean landmarks: hand-built geometry with drawn (not photographed) materials, so they stay sharp at any distance
  const CLEAN = { 51367353: { wall: '#92988b', trim: '#b69b89', glass: '#293638', roof: '#a45452', deck: '#a05b56', floor: 4.0, bay: 3.4 } };
  function drawnTex(w, h, fn) { const c = document.createElement('canvas'); c.width = w; c.height = h; const g = c.getContext('2d'); fn(g, w, h); const t = new THREE.CanvasTexture(c); t.wrapS = t.wrapT = THREE.RepeatWrapping; t.colorSpace = THREE.SRGBColorSpace; t.anisotropy = renderer.capabilities.getMaxAnisotropy(); return t; }
  // Drawn landmarks must work even when the optional video atlas is absent.
  function cleanMetadata(b) {
    if (b.shell && b.rf.every(f => Array.isArray(f.ws))) return { walls: [], quads: b.rf.map((f, i) => f.mq ? [i] : null).filter(Boolean) };
    const walls = [], quads = [];
    b.rf.forEach((f, fi) => {
      if (f.mq) quads.push([fi]);
      const r = f.p[0], n = r.length / 2; let area = 0;
      for (let i = 0, j = n - 1; i < n; j = i++) area += r[j * 2] * r[i * 2 + 1] - r[i * 2] * r[j * 2 + 1];
      const sg = area > 0 ? 1 : -1;
      for (let i = 0; i < n; i++) {
        const j = (i + 1) % n, ax = r[i * 2], az = r[i * 2 + 1], bx = r[j * 2], bz = r[j * 2 + 1], l = Math.hypot(bx - ax, bz - az); if (l < 0.03) continue;
        const x = (ax + bx) / 2 + sg * (bz - az) / l * 0.15, z = (az + bz) / 2 - sg * (bx - ax) / l * 0.15;
        let base = f.wallBase || b.y; const top = (f.y(ax, az) + f.y(bx, bz)) / 2;
        for (const other of b.rf) if (other !== f && inPoly(other.p, x, z)) base = Math.max(base, other.y(x, z));
        if (top > base + 0.15) walls.push([fi, 0, i, 0, 0, 0, 0, base]);
      }
    });
    return { walls, quads };
  }
  function cleanLandmark(b, lm, st) {
    const audit = world.collegeReference = { portals: 0, directions: [0, 0, 0, 0], roofFinishes: [0, 0] };
    const shade = (hex, k) => '#' + new THREE.Color(hex).multiplyScalar(k).getHexString();
    // References: facades/college hall/{front1,front2,back2,back3,side1,side2,top}.png.
    // Four directional tiles keep the front/rear and side window rhythms distinct.
    const wallTiles = ['north', 'south', 'east', 'west'].map((direction, di) => drawnTex(512, 512, (g, w, h) => {
      g.fillStyle = st.wall; g.fillRect(0, 0, w, h);
      const stones = ['#8f958a', '#989c90', '#9d9f93', '#899286', '#a3a497'];
      for (let y = 0; y < h; y += 27) for (let x = (y / 27 % 2) * -47; x < w; x += 94) {
        g.fillStyle = stones[Math.floor(hash(x * 7 + y * 11 + di) * stones.length)]; g.fillRect(x + 1, y + 1, 91, 24);
        g.fillStyle = 'rgba(35,42,35,.14)'; g.fillRect(x, y + 25, 94, 2);
      }
      g.fillStyle = st.trim; g.fillRect(0, h - 26, w, 15); g.fillStyle = '#756f63'; g.fillRect(0, h - 11, w, 3);
      // A pair of generous sash windows, with segmental sandstone heads; not pointed lancets on every floor.
      const pair = di < 2 ? [0.34, 0.66] : [0.30, 0.70];
      for (const frac of pair) {
        const x = frac * w, ww = di < 2 ? 108 : 100, top = 105, bot = 402;
        g.fillStyle = '#69685e'; g.fillRect(x - ww / 2 - 15, top - 13, ww + 30, bot - top + 28);
        g.fillStyle = st.trim; g.fillRect(x - ww / 2 - 11, top - 10, ww + 22, bot - top + 22);
        g.beginPath(); g.moveTo(x - ww / 2 - 12, top + 13); g.quadraticCurveTo(x, top - 46, x + ww / 2 + 12, top + 13); g.lineTo(x + ww / 2 + 12, top + 29); g.quadraticCurveTo(x, top - 26, x - ww / 2 - 12, top + 29); g.closePath(); g.fill();
        const glass = g.createLinearGradient(0, top, 0, bot); glass.addColorStop(0, '#52625f'); glass.addColorStop(.45, '#27383b'); glass.addColorStop(1, '#202c30');
        g.fillStyle = glass; g.fillRect(x - ww / 2, top + 12, ww, bot - top - 12);
        g.fillStyle = '#beb6a3'; g.fillRect(x - 3, top + 12, 6, bot - top - 12); g.fillRect(x - ww / 2, top + 132, ww, 6);
        g.fillRect(x - ww / 2 - 18, bot + 5, ww + 36, 12);
      }
    }));
    const slopeTiles = ['#a45452', '#4d5359'].map((colour, mi) => drawnTex(512, 512, (g, w, h) => {
      g.fillStyle = colour; g.fillRect(0, 0, w, h);
      if (mi) { // dark slate on the west and central raised roof
        for (let y = 0; y < h; y += 25) for (let x = (y / 25 % 2) * -22; x < w; x += 44) {
          g.fillStyle = shade(colour, .88 + hash(x + y * 7) * .22); g.fillRect(x + 1, y + 1, 42, 23);
        }
      } else { // weathered red standing-seam covering in top.png and the supplied overhead
        for (let x = 0; x < w; x += 45) { g.fillStyle = 'rgba(35,20,20,.24)'; g.fillRect(x, 0, 2, h); g.fillStyle = 'rgba(238,186,164,.19)'; g.fillRect(x + 2, 0, 2, h); }
        for (let i = 0; i < 90; i++) { g.fillStyle = 'rgba(222,181,161,.09)'; g.fillRect(hash(i * 7) * w, hash(i * 13) * h, 3, 8 + hash(i) * 50); }
      }
      // Small, copper-edged gabled dormer. Clear roof surrounds the entire window.
      const cx = w / 2, top = 240, bot = 444;
      g.fillStyle = '#6b5144'; g.beginPath(); g.moveTo(cx - 72, bot); g.lineTo(cx - 72, top); g.lineTo(cx, top - 87); g.lineTo(cx + 72, top); g.lineTo(cx + 72, bot); g.closePath(); g.fill();
      g.strokeStyle = '#c1a087'; g.lineWidth = 10; g.stroke();
      g.fillStyle = '#a89980'; g.fillRect(cx - 51, top + 18, 102, bot - top - 33);
      g.fillStyle = '#25383e'; g.fillRect(cx - 40, top + 32, 80, bot - top - 59);
      g.fillStyle = '#c0b39a'; g.fillRect(cx - 3, top + 32, 6, bot - top - 59); g.fillRect(cx - 40, top + 103, 80, 5);
      g.fillStyle = '#7a6350'; g.fillRect(0, h - 12, w, 12);
    }));
    const portalWall = (ax, az, bx, bz, y0, top, base, nx, nz, sgn, north) => {
      audit.portals++;
      const l = Math.hypot(bx - ax, bz - az), H = top - y0, tx = (bx - ax) / l, tz = (bz - az) / l;
      const tex = drawnTex(768, 768, (g, w, h) => {
        const X = x => x / l * w, Y = y => h - (y - y0) / H * h;
        g.fillStyle = st.wall; g.fillRect(0, 0, w, h);
        for (let y = 0; y < h; y += 25) for (let x = (y / 25 % 2) * -50; x < w; x += 100) { g.fillStyle = shade(st.wall, .88 + hash(x + y) * .24); g.fillRect(x + 1, y + 1, 97, 23); }
        const c = l / 2, bottom = base + .15, apex = Math.min(top - .9, bottom + 4.7);
        const arch = (half, tip, col) => { g.fillStyle = col; g.beginPath(); g.moveTo(X(c - half), Y(bottom)); g.lineTo(X(c - half), Y(tip - half * 1.1)); g.quadraticCurveTo(X(c - half), Y(tip - .7), X(c), Y(tip)); g.quadraticCurveTo(X(c + half), Y(tip - .7), X(c + half), Y(tip - half * 1.1)); g.lineTo(X(c + half), Y(bottom)); g.closePath(); g.fill(); };
        arch(2.0, apex + .45, '#716e64'); arch(1.75, apex + .20, st.trim); arch(1.38, apex, '#242c2b');
        const dh = 2.7, dw = .99; g.fillStyle = '#76543c'; g.fillRect(X(c - dw), Y(bottom + dh), X(dw * 2), dh / H * h);
        for (const off of [-.52, .52]) { g.fillStyle = '#273b3d'; g.fillRect(X(c + off - .32), Y(bottom + 2.35), X(.64), 1.35 / H * h); g.fillStyle = '#b4a07b'; g.fillRect(X(c + off - .28), Y(bottom + .72), X(.56), .025 / H * h); }
        g.fillStyle = '#b59b70'; g.fillRect(X(c - .035), Y(bottom + dh), X(.07), dh / H * h);
        if (north && top - apex > 1.5) { // rose opening on the College Green entrance
          const cy = Y((top + apex) / 2), rad = Math.min(w * .1, (top - apex - .3) / H * h / 2);
          g.fillStyle = st.trim; g.beginPath(); g.arc(w / 2, cy, rad, 0, Math.PI * 2); g.fill(); g.fillStyle = '#283c3e'; g.beginPath(); g.arc(w / 2, cy, rad * .75, 0, Math.PI * 2); g.fill();
          g.strokeStyle = '#bbac96'; g.lineWidth = 3; for (let k = 0; k < 8; k++) { g.beginPath(); g.moveTo(w / 2, cy); g.lineTo(w / 2 + Math.cos(k * Math.PI / 4) * rad * .75, cy + Math.sin(k * Math.PI / 4) * rad * .75); g.stroke(); }
        }
        g.fillStyle = st.trim; g.fillRect(0, 4, w, 13);
      });
      tex.wrapS = tex.wrapT = THREE.ClampToEdgeWrapping;
      const a = [ax, y0, az, 0, 0], b1 = [ax, top, az, 0, 1], c = [bx, y0, bz, 1, 0], d = [bx, top, bz, 1, 1], P = [], N = [], U = [];
      for (const q of sgn > 0 ? [a, d, c, a, b1, d] : [a, c, d, a, d, b1]) { P.push(...q.slice(0, 3)); N.push(nx, 0, nz); U.push(q[3], q[4]); }
      const geo = new THREE.BufferGeometry(); geo.setAttribute('position', new THREE.Float32BufferAttribute(P, 3)); geo.setAttribute('normal', new THREE.Float32BufferAttribute(N, 3)); geo.setAttribute('uv', new THREE.Float32BufferAttribute(U, 2));
      const mesh = new THREE.Mesh(geo, new THREE.MeshLambertMaterial({ map: tex })); mesh.userData.buildingId=b.id; mesh.castShadow = mesh.receiveShadow = true; scene.add(mesh);
      // Broad stone steps follow the doorway rather than drawing a door below grade.
      const mx = (ax + bx) / 2, mz = (az + bz) / 2, ground = terrainH(mx + nx * 1.5, mz + nz * 1.5), rise = Math.max(.3, base + .15 - ground), steps = Math.ceil(rise / .16), width = Math.min(l - .7, 5.0);
      for (let i = 0; i < steps; i++) {
        const depth = (steps - i) * .30, height = rise * (i + 1) / steps, box = new THREE.Mesh(new THREE.BoxGeometry(width, height, depth), new THREE.MeshLambertMaterial({ color: '#aaa89a' }));
        box.rotation.y = -Math.atan2(tz, tx); box.position.set(mx + nx * depth / 2, ground + height / 2, mz + nz * depth / 2); box.castShadow = box.receiveShadow = true; scene.add(box);
        const ring = [mx - tx * width / 2, mz - tz * width / 2, mx + tx * width / 2, mz + tz * width / 2, mx + tx * width / 2 + nx * depth, mz + tz * width / 2 + nz * depth, mx - tx * width / 2 + nx * depth, mz - tz * width / 2 + nz * depth]; addSolid([ring], ground, ground + height, { ...b, rf: null });
      }
    };
    const localU = (x, z) => Math.cos(-6.597 * Math.PI / 180) * x - Math.sin(-6.597 * Math.PI / 180) * z;
    const roofFinish = f => { const r = f.p[0]; let u = 0, top = 0; for (let i = 0; i < r.length; i += 2) { u += localU(r[i], r[i + 1]); top = Math.max(top, f.y(r[i], r[i + 1])); } return u / (r.length / 2) < -12 || top > 42 ? 1 : 0; };
    const wallGroups = Array.from({ length: 4 }, () => ({ P: [], N: [], U: [] })), slopeGroups = Array.from({ length: 2 }, () => ({ P: [], N: [], U: [] })); let WP, WN, WU, SP, SN, SU; const PP = [], PN = [], PC = [], quad = new Map(), rect = new Map(); for (const q of lm.quads || []) quad.set(q[0], q); for (const w of lm.walls) rect.set(w[0] + '_' + w[1] + '_' + w[2], w);
    const deck = new THREE.Color(st.deck), roofC = new THREE.Color(st.roof);
    b.rf.forEach((f, fi) => {
      const finish = roofFinish(f), sg = slopeGroups[finish]; audit.roofFinishes[finish]++; SP = sg.P; SN = sg.N; SU = sg.U;
      const qd = quad.get(fi), r = f.p[0], n = r.length / 2; let area = 0; for (let i = 0, j = n - 1; i < n; j = i++) area += r[j * 2] * r[i * 2 + 1] - r[i * 2] * r[j * 2 + 1]; const sgn = f.ws ? -1 : area > 0 ? 1 : -1;
      const edges = f.ws ? f.ws.map(w => [w[0], -w[1], w[2], -w[3], w[4], w[5]]) : Array.from({length:n}, (_,i) => {const j=(i+1)%n,w=rect.get(fi+'_0_'+i);return [r[i*2],r[i*2+1],r[j*2],r[j*2+1],w?w[7]:null,w?w[7]:null];});
      for (const edge of edges) {
        const [ax,az,bx,bz,lowA,lowB] = edge, dx=bx-ax,dz=bz-az,l=Math.hypot(dx,dz);if(l<.003||lowA===null)continue;
        const ya=f.y(ax,az),yb=f.y(bx,bz),nx=sgn*dz/l,nz=-sgn*dx/l,y0=Math.min(lowA,lowB,ya,yb);     // only walls that are exposed
        const nb = l < 2.2 ? 0 : Math.max(1, Math.round(l / st.bay)), u1 = nb || 0.08, A0 = [ax, y0, az, 0], A1 = [ax, ya, az, 0], B0 = [bx, y0, bz, u1], B1 = [bx, yb, bz, u1];
        const direction = Math.abs(nz) > Math.abs(nx) ? (nz < 0 ? 0 : 1) : (nx > 0 ? 2 : 3), wg = wallGroups[direction]; WP = wg.P; WN = wg.N; WU = wg.U; audit.directions[direction]++;
        const base = Math.max(y0, lowA, lowB, facadeLayout(b).base), top = Math.min(ya, yb), Hc = top - base, nfc = Hc >= 3 ? Math.max(1, Math.round(Hc / st.floor)) : 0;
        const midx = (ax + bx) / 2, midz = (az + bz) / 2, localV = -Math.sin(-6.597 * Math.PI / 180) * midx - Math.cos(-6.597 * Math.PI / 180) * midz;
        if (!(nb && nfc && !f.noWindows)) {
          // Roof-to-roof steps can be wedges: preserve both bottom and top endpoint heights.
          // A horizontal floor split here used to leave triangular holes at gable intersections.
          const aa=[ax,lowA,az],ab=[ax,ya,az],ba=[bx,lowB,bz],bb=[bx,yb,bz],colour=new THREE.Color(st.wall);
          for(const q of sgn>0?[aa,bb,ba,aa,ab,bb]:[aa,ba,bb,aa,bb,ab]){PP.push(...q);PN.push(nx,0,nz);PC.push(colour.r,colour.g,colour.b);}
          continue;
        }
        const strip = (lo, at, bt, textured) => {
          const aa = [ax, lo, az, 0], ab = [ax, at, az, 0], ba = [bx, lo, bz, u1], bb = [bx, bt, bz, u1];
          if (Math.max(at, bt) <= lo) return;
          for (const q of sgn > 0 ? [aa, bb, ba, aa, ab, bb] : [aa, ba, bb, aa, bb, ab]) {
            if (textured) { WP.push(q[0], q[1], q[2]); WN.push(nx, 0, nz); WU.push(q[3], (q[1] - base) / Hc * nfc); }
            else { const c = new THREE.Color(st.wall); PP.push(q[0], q[1], q[2]); PN.push(nx, 0, nz); PC.push(c.r, c.g, c.b); }
          }
        };
        strip(y0, Math.min(base, ya), Math.min(base, yb), false);
        strip(base, top, top, !!(nb && nfc && !f.noWindows)); strip(Math.max(base, top), ya, yb, false);
      }
      const rings = f.p.map(r => { const out=[];for(let i=0;i<r.length;i+=2)out.push(new THREE.Vector2(r[i],r[i+1]));return out; }), all = rings.flat();
      const q = f.uvq || r, nl=Math.hypot(f.pl[0],f.pl[1],1),fnx=-f.pl[0]/nl,fny=1/nl,fnz=f.pl[1]/nl,steep=fny<.97;
      const L=qd?Math.hypot(q[2]-q[0],q[3]-q[1]):0,nb=L<2.4?0:Math.max(1,Math.round(L/st.bay));
      for (const t of THREE.ShapeUtils.triangulateShape(rings[0],rings.slice(1))) {
        let [a,c,d]=t.map(i=>all[i]);if((c.x-a.x)*(d.y-a.y)-(c.y-a.y)*(d.x-a.x)>0)[c,d]=[d,c];
        for(const v of [a,c,d]){const y=f.y(v.x,v.y);
          if(qd){const dx=q[2]-q[0],dz=q[3]-q[1],u=((v.x-q[0])*dx+(v.y-q[1])*dz)/(L*L),den=dx*(q[7]-q[1])-dz*(q[6]-q[0]),vv=den?(dx*(v.y-q[1])-dz*(v.x-q[0]))/den:0;SP.push(v.x,y,v.y);SN.push(fnx,fny,fnz);SU.push(nb?u*nb:.03,clamp(vv,0,1));}
          else {const k=new THREE.Color(finish?(steep?'#4d5359':'#50545b'):(steep?st.roof:st.deck));PP.push(v.x,y,v.y);PN.push(fnx,fny,fnz);PC.push(k.r,k.g,k.b);}
        }
      }
    });
    // Entrance artwork spans the full porch wall, independent of roof-edge splits.
    const porchPoint = (u,v) => {const t=-6.597*Math.PI/180;return [u*Math.cos(t)-v*Math.sin(t),-u*Math.sin(t)-v*Math.cos(t)];};
    for(const [ua,ub,v,top,north] of [[6.3,-4.8,192.93,28.5,true],[-3.7,5,148.57,30,false]]) {
      const a=porchPoint(ua,v),c=porchPoint(ub,v),t=-6.597*Math.PI/180,nx=(north?-1:1)*Math.sin(t),nz=(north?-1:1)*Math.cos(t);
      portalWall(a[0],a[1],c[0],c[1],b.y,top,facadeLayout(b).base,nx,nz,-1,north);
    }
    // Close the underside as well as the roof and vertical shell.
    for (const rings of b.shellBase || []) {
      const vv = rings.map(r => {const a=[];for(let i=0;i<r.length;i+=2)a.push(new THREE.Vector2(r[i],r[i+1]));return a;}),all=vv.flat(),colour=new THREE.Color(st.wall);
      for(const t of THREE.ShapeUtils.triangulateShape(vv[0],vv.slice(1))){let[a,c,d]=t.map(i=>all[i]);if((c.x-a.x)*(d.y-a.y)-(c.y-a.y)*(d.x-a.x)<0)[c,d]=[d,c];for(const v of[a,c,d]){PP.push(v.x,b.y,v.y);PN.push(0,-1,0);PC.push(colour.r,colour.g,colour.b);}}
    }
    const mk = (P, N, U, C, mat) => { const g = new THREE.BufferGeometry(); g.setAttribute('position', new THREE.Float32BufferAttribute(P, 3)); g.setAttribute('normal', new THREE.Float32BufferAttribute(N, 3)); if (U) g.setAttribute('uv', new THREE.Float32BufferAttribute(U, 2)); if (C) g.setAttribute('color', new THREE.Float32BufferAttribute(C, 3)); const m = new THREE.Mesh(g, mat); m.userData.buildingId=b.id; m.castShadow = m.receiveShadow = true; scene.add(m); };
    wallGroups.forEach((a, i) => mk(a.P, a.N, a.U, null, new THREE.MeshLambertMaterial({ map: wallTiles[i] }))); slopeGroups.forEach((a, i) => mk(a.P, a.N, a.U, null, new THREE.MeshLambertMaterial({ map: slopeTiles[i] }))); mk(PP, PN, null, PC, new THREE.MeshLambertMaterial({ vertexColors: true }));
    world.landmarks = (world.landmarks || 0) + 1; return (wallGroups.reduce((n, a) => n + a.P.length, 0) + slopeGroups.reduce((n, a) => n + a.P.length, 0) + PP.length) / 9;
  }
  function landmark(b, lm) {
    if (CLEAN[b.id] && !Q.has('photo')) return cleanLandmark(b, lm, CLEAN[b.id]);
    const LP = [], LN = [], LU = [], AW = lm.w, AH = lm.h, [rx0, rn1, ppm] = lm.roof, rect = new Map(); for (const w of lm.walls) rect.set(w[0] + '_' + w[1] + '_' + w[2], w);
    const quad = new Map(); for (const q of lm.quads || []) quad.set(q[0], q);
    const pu = (lm.patch[0] + 4) / AW, pv = 1 - (lm.patch[1] + 4) / AH;
    b.rf.forEach((f, fi) => {
      f.p.forEach((r, ri) => {
        let area = 0; const n = r.length / 2; for (let i = 0, j = n - 1; i < n; j = i++) area += r[j * 2] * r[i * 2 + 1] - r[i * 2] * r[j * 2 + 1];
        const sgn = (area > 0 ? 1 : -1) * (ri ? -1 : 1);
        for (let i = 0; i < n; i++) {
          const j = (i + 1) % n, ax = r[i * 2], az = r[i * 2 + 1], bx = r[j * 2], bz = r[j * 2 + 1], dx = bx - ax, dz = bz - az, l = Math.hypot(dx, dz); if (l < 0.03) continue;
          const ya = f.y(ax, az), yb = f.y(bx, bz), nx = sgn * dz / l, nz = -sgn * dx / l, w = rect.get(fi + '_' + ri + '_' + i), y0 = w ? Math.min(w[7], ya, yb) : b.y;
          const uv = (t, y) => w ? [(w[3] + 0.5 + t * (w[5] - 1)) / AW, 1 - (w[4] + 0.5 + clamp(1 - (y - w[7]) / (w[8] - w[7]), 0, 1) * (w[6] - 1)) / AH] : [pu, pv];
          const A0 = [ax, y0, az, 0], A1 = [ax, ya, az, 0], B0 = [bx, y0, bz, 1], B1 = [bx, yb, bz, 1];
          for (const q of sgn > 0 ? [A0, B1, B0, A0, A1, B1] : [A0, B0, B1, A0, B1, A1]) { LP.push(q[0], q[1], q[2]); LN.push(nx, 0, nz); const t = uv(q[3], q[1]); LU.push(t[0], t[1]); }
        }
      });
      const toV = r => { const o = []; for (let i = 0; i < r.length; i += 2) o.push(new THREE.Vector2(r[i], r[i + 1])); return o; }, cont = toV(f.p[0]), holes = f.p.slice(1).map(toV), all = cont.concat(...holes);
      const qd = quad.get(fi); const nl = Math.hypot(f.pl[0], f.pl[1], 1), fnx = -f.pl[0] / nl, fny = 1 / nl, fnz = f.pl[1] / nl;
      for (const t of THREE.ShapeUtils.triangulateShape(cont, holes)) { let [a, c, d] = t.map(i => all[i]); if ((c.x - a.x) * (d.y - a.y) - (c.y - a.y) * (d.x - a.x) > 0) { const s = c; c = d; d = s; }
        for (const v of [a, c, d]) { LP.push(v.x, f.y(v.x, v.y), v.y); LN.push(fnx, fny, fnz); const k = qd ? all.indexOf(v) : -1;
          if (k >= 0) LU.push((qd[1] + 0.5 + (k === 1 || k === 2 ? 1 : 0) * (qd[3] - 1)) / AW, 1 - (qd[2] + 0.5 + (k >= 2 ? 0 : 1) * (qd[4] - 1)) / AH);      // mansard slope: its own rectified patch
          else LU.push((v.x - rx0) * ppm / AW, 1 - (rn1 + v.y) * ppm / AH); } }
    });
    const g = new THREE.BufferGeometry(); g.setAttribute('position', new THREE.Float32BufferAttribute(LP, 3)); g.setAttribute('normal', new THREE.Float32BufferAttribute(LN, 3)); g.setAttribute('uv', new THREE.Float32BufferAttribute(LU, 2));
    const tex = new THREE.Texture(); tex.colorSpace = THREE.SRGBColorSpace; tex.anisotropy = renderer.capabilities.getMaxAnisotropy(); const im = new Image(); im.onload = () => { tex.image = im; tex.needsUpdate = true; }; im.src = lm.img;
    const m = new THREE.Mesh(g, new THREE.MeshLambertMaterial({ map: tex, emissiveMap: tex, emissive: 0x4a4a4a, color: 0xd0d0d0 })); lmMats.push(m.material); m.castShadow = m.receiveShadow = true; scene.add(m); world.landmarks = (world.landmarks || 0) + 1; return LP.length / 9;
  }
  function irvineDetails(b) {
    const th = -7.4 * Math.PI / 180, cs = Math.cos(th), sn = Math.sin(th);
    const point = (u, v, y) => [b.c[0] + cs * u - sn * v, y, b.c[1] - sn * u - cs * v];
    const meshQuad = (corners, texture) => {
      const g = new THREE.BufferGeometry(), p = [], uv = [];
      for (const i of [0, 1, 2, 0, 2, 3]) { p.push(...corners[i]); uv.push(...[[0,0],[1,0],[1,1],[0,1]][i]); }
      g.setAttribute('position', new THREE.Float32BufferAttribute(p,3)); g.setAttribute('uv',new THREE.Float32BufferAttribute(uv,2)); g.computeVertexNormals();
      texture.wrapS = texture.wrapT = THREE.ClampToEdgeWrapping;
      const m = new THREE.Mesh(g,new THREE.MeshLambertMaterial({map:texture,side:THREE.DoubleSide})); m.castShadow = m.receiveShadow = true; scene.add(m);
    };
    const towerTex = drawnTex(1024, 768, (g,w,h) => {
      g.fillStyle = '#945f4f'; g.fillRect(0,0,w,h);
      for (let y=0;y<h;y+=10) { g.fillStyle='rgba(213,191,163,.22)';g.fillRect(0,y,w,1);for(let x=(y/10%2)*-23;x<w;x+=46){g.fillStyle='rgba(58,41,34,.15)';g.fillRect(x,y,1,10);} }
      g.fillStyle='#b9b29c';g.fillRect(0,h-23,w,16);g.fillRect(0,12,w,16);
      // Two tall paired traceried windows, one upper hall rather than repeated office floors.
      for(const cx of [w*.32,w*.68]) {
        const half=91,bot=h-75,top=120;
        const arch=(grow,col)=>{g.fillStyle=col;g.beginPath();g.moveTo(cx-half-grow,bot+grow);g.lineTo(cx-half-grow,top+86);g.quadraticCurveTo(cx-half-grow,top+15,cx,top-20-grow);g.quadraticCurveTo(cx+half+grow,top+15,cx+half+grow,top+86);g.lineTo(cx+half+grow,bot+grow);g.closePath();g.fill();};
        arch(13,'#d1c9af');arch(0,'#59686a');
        g.fillStyle='#babaa9';g.fillRect(cx-4,top+6,8,bot-top-6);g.fillRect(cx-half,top+200,half*2,7);g.fillRect(cx-half,top+350,half*2,5);
        for(let x=cx-half+20;x<cx+half;x+=25){g.fillStyle='rgba(225,223,205,.4)';g.fillRect(x,top+100,2,bot-top-100);}
      }
      // Pale corner quoins read clearly in the orbit recordings.
      for(let y=24;y<h;y+=48)for(const x of [0,w-25]){g.fillStyle='#c0b39b';g.fillRect(x,y,25,32);}
    });
    for (const v of [-10.53,10.53]) meshQuad([point(-11,v,42.4),point(11,v,42.4),point(11,v,53.5),point(-11,v,53.5)],towerTex);
    for (const u of [-11.03,11.03]) meshQuad([point(u,-10.5,42.4),point(u,10.5,42.4),point(u,10.5,53.5),point(u,-10.5,53.5)],towerTex);
    // A narrow ground-level lancet on each broad polygonal apse face; the rest stays brick.
    const lancetTex = drawnTex(256,1024,(g,w,h)=>{
      g.fillStyle='#945f4f';g.fillRect(0,0,w,h);
      g.fillStyle='#c7bda5';g.beginPath();g.moveTo(14,h);g.lineTo(14,120);g.quadraticCurveTo(14,45,w/2,4);g.quadraticCurveTo(w-14,45,w-14,120);g.lineTo(w-14,h);g.closePath();g.fill();
      g.fillStyle='#263738';g.beginPath();g.moveTo(42,h-18);g.lineTo(42,130);g.quadraticCurveTo(42,75,w/2,45);g.quadraticCurveTo(w-42,75,w-42,130);g.lineTo(w-42,h-18);g.closePath();g.fill();g.fillStyle='#aaa58f';g.fillRect(w/2-3,90,6,h-105);
    });
    for(const sign of [-1,1]) { const u=sign*25.04,base=Math.max(facadeLayout(b).base+1,18.0), head=Math.min(base+10,31.4);meshQuad([point(u,-.45,base),point(u,1.1,base),point(u,1.1,head),point(u,-.45,head)],lancetTex); }
    // Penn Commons: small paved terrace, retaining/sign wall and broad shallow steps, as in commons.png.
    const at=point(-28,4,0), grade=terrainH(at[0],at[2]), terrace=grade+.55;
    const box = (u,v,y,width,height,depth,color,solid=false) => {
      const p=point(u,v,y),m=new THREE.Mesh(new THREE.BoxGeometry(width,height,depth),new THREE.MeshLambertMaterial({color}));m.position.set(...p);m.rotation.y=th;m.castShadow=m.receiveShadow=true;scene.add(m);
      if(solid){const ring=[];for(const [a,c]of [[-width/2,-depth/2],[width/2,-depth/2],[width/2,depth/2],[-width/2,depth/2]]){const q=point(u+a,v+c,0);ring.push(q[0],q[2]);}addSolid([ring],y-height/2,y+height/2,{...b,rf:null});}
    };
    box(-29,4,terrace-.18,9,.36,17,'#b0afa5',true);
    for(let i=0;i<4;i++)box(-34.0-i*.32,4,grade+(4-i)*.55/4/2,.34,(4-i)*.55/4,17,'#b4b3a8',true);
    box(-25.6,8,terrace+2.55,.65,5.1,8.4,'#8c604d',true);
    box(-25.65,8,terrace+5.16,.82,.18,8.7,'#bdb7a5');
    const signTex=drawnTex(1024,768,(g,w,h)=>{
      g.fillStyle='#e4e0d3';g.fillRect(0,0,w,h);g.fillStyle='#9d3e3d';g.fillRect(18,18,w-36,150);
      g.fillStyle='#f1ede0';g.font='bold 74px Georgia';g.textAlign='center';g.fillText('PENN',w/2,123);
      g.fillStyle='#263f72';g.beginPath();g.moveTo(w/2,191);g.lineTo(810,470);g.lineTo(w/2,650);g.lineTo(214,470);g.closePath();g.fill();
      g.strokeStyle='#edece0';g.lineWidth=28;g.beginPath();g.moveTo(300,390);g.lineTo(660,545);g.stroke();
      for(const [x,y]of [[510,312],[365,470],[646,470]]){g.fillStyle='#edece0';g.beginPath();g.arc(x,y,47,0,Math.PI*2);g.fill();}
      g.fillStyle='#3b403a';g.font='bold 68px Georgia';g.fillText('PENN COMMONS',w/2,737);
    });
    meshQuad([point(-25.97,12.1,terrace+.25),point(-25.97,3.9,terrace+.25),point(-25.97,3.9,terrace+4.95),point(-25.97,12.1,terrace+4.95)],signTex);
    world.irvineReference={towerWindowFaces:4,apseLancets:2,commons:true,roofFaces:b.rf.length,spireTop:74.3};
  }

  function entranceReferenceDetails(b){
    const isLibrary=b.id===32120084,group=new THREE.Group();group.name=isLibrary?'Van Pelt entrance reference':'Meyerson side reference';scene.add(group);
    function sheet(a,c,low,high,draw){
      const dx=c[0]-a[0],dz=c[1]-a[1],len=Math.hypot(dx,dz),u=[dx/len,dz/len];let n=[u[1],-u[0]];
      if(((a[0]+c[0])/2-b.c[0])*n[0]+((a[1]+c[1])/2-b.c[1])*n[1]<0)n=n.map(x=>-x);
      const h=high-low,tex=drawnTex(Math.min(4096,Math.ceil(len*55)),Math.ceil(h*55),(g,w,hh)=>{g.scale(w/len,hh/h);g.translate(0,h);g.scale(1,-1);draw(g,len,h,low);});
      tex.wrapS=tex.wrapT=THREE.ClampToEdgeWrapping;const p=[a[0]+n[0]*.10,low,a[1]+n[1]*.10,c[0]+n[0]*.10,low,c[1]+n[1]*.10,c[0]+n[0]*.10,high,c[1]+n[1]*.10,a[0]+n[0]*.10,high,a[1]+n[1]*.10];
      const geo=new THREE.BufferGeometry();geo.setAttribute('position',new THREE.Float32BufferAttribute(p,3));geo.setAttribute('uv',new THREE.Float32BufferAttribute([0,0,1,0,1,1,0,1],2));geo.setIndex([0,1,2,0,2,3]);geo.computeVertexNormals();const m=new THREE.Mesh(geo,new THREE.MeshLambertMaterial({map:tex,side:THREE.DoubleSide}));m.userData.buildingId=b.id;m.castShadow=m.receiveShadow=true;group.add(m);return {a,c,len,u,n,low,high};
    }
    function brick(g,w,h){g.fillStyle='#98705e';g.fillRect(0,0,w,h);for(let y=0;y<h;y+=.13){g.fillStyle='#ba9b82';g.fillRect(0,y,w,.009);for(let x=-(Math.round(y/.13)%2)*.22;x<w;x+=.44)g.fillRect(x,y,.009,.13);}}
    function glass(g,x,y,w,h){g.fillStyle='#b1ada0';g.fillRect(x-.07,y-.07,w+.14,h+.14);g.fillStyle='#34474d';g.fillRect(x,y,w,h);g.fillStyle='#859294';g.fillRect(x+.06,y+.05,w*.22,h-.1);}
    if(isLibrary){
      const floor=Math.max(b.yt+.65,terrainH(28.8,-268.7)+1.85),top=b.yt+20.1;
      const f=sheet([1.3,-280.2],[67.6,-271.9],b.y,top,(g,w,h,low)=>{
        g.fillStyle='#a18a7b';g.fillRect(0,0,w,h);const bay=w/8,deck=floor-low;
        // Dark double-height ground-floor glazing and four storeys of small recessed panel windows.
        g.fillStyle='#243336';g.fillRect(0,deck,w,5.8);
        for(let i=0;i<8;i++){const x=i*bay;
          for(let row=0;row<4;row++)for(let j=0;j<5;j++){const xx=x+.9+j*(bay-1.8)/5,yy=deck+6.7+row*Math.min(2.65,(h-4.1-deck-6.7)/3);g.fillStyle='#72584c';g.fillRect(xx,yy,(bay-2.6)/5,1.35);g.fillStyle='#a48f7f';g.fillRect(xx+.10,yy+.08,(bay-2.6)/5-.10,1.24);g.fillStyle='#5c5351';g.fillRect(xx,yy,.09,1.35);}
          glass(g,x+.65,h-2.3,bay-1.3,1.65);for(let j=1;j<4;j++){g.fillStyle='#c7c3b5';g.fillRect(x+.65+(bay-1.3)*j/4,h-2.3,.06,1.65);}
          g.fillStyle='#c7c0ad';g.fillRect(x,0,.62,h);g.fillStyle='#e0d9c7';g.fillRect(x+.08,0,.22,h);
          g.fillStyle='#959c96';for(let j=1;j<5;j++)g.fillRect(x+bay*j/5,deck,.055,5.8);g.fillRect(x,deck+2.8,bay,.07);
        }
        g.fillStyle='#d0c9b6';g.fillRect(w-.55,0,.55,h);g.fillRect(0,h-.38,w,.38);
        const centre=w*.43;g.fillStyle='#252f32';g.fillRect(centre-3.4,deck,6.8,3.05);for(const x of[-2.4,-.8,.8,2.4]){glass(g,centre+x-.62,deck+.1,1.24,2.6);g.fillStyle='#d2d2c7';g.fillRect(centre+x+.27,deck+1.15,.07,.5);}
      });
      const centre=f.len*.43,mx=f.a[0]+f.u[0]*centre,mz=f.a[1]+f.u[1]*centre;
      const local=(u,y,v)=>new THREE.Vector3(mx+f.u[0]*u+f.n[0]*v,y,mz+f.u[1]*u+f.n[1]*v);
      const stone=new THREE.MeshLambertMaterial({color:'#c9c4b4'}),metal=new THREE.MeshPhongMaterial({color:'#a8b0ad',shininess:55});
      function box(u,y,v,w,h,d,mat=stone){const m=new THREE.Mesh(new THREE.BoxGeometry(w,h,d),mat);m.rotation.y=-Math.atan2(f.u[1],f.u[0]);m.position.copy(local(u,y,v));m.castShadow=m.receiveShadow=true;group.add(m);}
      function bar(a,c,r=.035){const A=local(...a),C=local(...c),d=C.clone().sub(A),m=new THREE.Mesh(new THREE.CylinderGeometry(r,r,d.length(),7),metal);m.position.copy(A).add(C).multiplyScalar(.5);m.quaternion.setFromUnitVectors(new THREE.Vector3(0,1,0),d.normalize());group.add(m);}
      const landingDepth=2.2,run=5.7,ground=terrainH(mx+f.n[0]*(run+landingDepth),mz+f.n[1]*(run+landingDepth)),rise=Math.max(.35,floor-ground),steps=Math.max(4,Math.ceil(rise/.16)),width=12.4;
      box(0,floor-.18,landingDepth/2,width,.36,landingDepth);
      // Canopy and its two concrete columns frame the recessed glazed door.
      box(0,floor+3.25,1.15,9.4,.32,2.9);for(const u of[-4.4,4.4])box(u,floor+1.55,2.1,.38,3.1,.38);
      for(let i=0;i<steps;i++){
        const depth=run*(steps-i)/steps,h=rise*(i+1)/steps;box(0,ground+h/2,landingDepth+depth/2,width,h,depth);
        const ring=[local(-width/2,0,0),local(width/2,0,0),local(width/2,0,landingDepth+depth),local(-width/2,0,landingDepth+depth)].flatMap(p=>[p.x,p.z]);addSolid([ring],ground,ground+h,{...b,rf:null});
      }
      for(const u of[-width/2,-width/6,width/6,width/2]){
        bar([u,floor+1,0],[u,floor+1,landingDepth]);bar([u,floor+1,landingDepth],[u,ground+1,landingDepth+run]);
        for(let i=0;i<=6;i++){const v=landingDepth+run*i/6,y=floor-rise*i/6;bar([u,y,v],[u,y+1,v]);}
      }
      world.vanPeltEntrance={steps,railings:4,canopy:true,glazedDoors:4,landing:floor};
    }else{
      const low=b.y,top=b.yt+18.05;
      const rear=sheet([105.6,-279.4],[124.6,-277.2],low,top,(g,w,h)=>{
        brick(g,w,h);const x=w*.50,sw=1.35;glass(g,x-sw/2,0.35,sw,h-.7);
        for(let y=.8;y<h-.2;y+=2.0){g.fillStyle='#c2b9a5';g.fillRect(x-sw/2,y,sw,.16);}g.fillStyle='#4b4a40';g.fillRect(x-sw/2,b.yt-low+.08,sw,2.55);g.fillStyle='#c2b34f';g.fillRect(x+.30,b.yt-low+1.15,.08,.13);
        for(const xx of[w*.18,w*.82])glass(g,xx-.8,b.yt-low+1.1,1.6,1.65);glass(g,w*.80,h-5.2,1.1,1.8);
      });
      // Long eastern flank has solid brick piers, small lower openings and projecting concrete bays.
      sheet([130.4,-234.4],[134.4,-267.4],low,top,(g,w,h)=>{
        brick(g,w,h);for(let i=0;i<3;i++){const x=w*(i+.5)/3;
          glass(g,x-.62,b.yt-low+1.1,1.24,1.8);g.fillStyle='#b4afa0';g.fillRect(x-1.25,6.0,2.5,h-6.5);g.fillStyle='#77776e';g.fillRect(x-.1,6.0,.13,h-6.5);g.fillStyle='#929080';g.fillRect(x+1.25,6.2,.22,h-6.7);
        }
      });
      world.meyersonSide={smallDoor:true,stairwellGlazing:true,rearFace:rear.len,sideFacades:2};
    }
  }

  function fisherDetails(b){
    // Reference-specific facade sheets use metres, not a repeating Gothic window tile.
    // Keep the LiDAR roof/body; each opening belongs to exactly one wall segment.
    const group=new THREE.Group();group.name='Fisher reference facades';scene.add(group);
    const base=b.yt, windows=[],faces=[];
    function wall(ax,an,bx,bn,lo,hi,kind,count=1){
      const az=-an,bz=-bn,dx=bx-ax,dz=bz-az,L=Math.hypot(dx,dz);let nx=dz/L,nz=-dx/L;
      const centre=kind==='tower'?[100.3,-196.25]:kind==='apse'||kind==='lower'?[114.39,-209.95]:[108.1,-188.6];
      if(((ax+bx)/2-centre[0])*nx+((az+bz)/2-centre[1])*nz<0){nx=-nx;nz=-nz;}
      const ca=document.createElement('canvas'),ppm=48;ca.width=Math.max(128,Math.ceil(L*ppm));ca.height=Math.max(128,Math.ceil((hi-lo)*ppm));const g=ca.getContext('2d'),sx=ca.width/L,sy=ca.height/(hi-lo);
      g.scale(sx,sy);g.translate(0,hi-lo);g.scale(1,-1);g.fillStyle='#a45044';g.fillRect(0,0,L,hi-lo);
      const rough=kind==='lower';for(let y=0;y<hi-lo;y+=rough?.38:.18){g.fillStyle=rough?'#875348':'#8c4a3e';g.fillRect(0,y,L,rough?.028:.012);for(let x=(Math.round(y/(rough?.38:.18))%2)*-.5;x<L;x+=rough?1.1:.46){g.fillStyle='rgba(65,35,28,.15)';g.fillRect(x,y,.013,rough?.38:.18);}}
      function opening(x,y,w,h,arch=false){
        // x and y are centre and bottom in world metres; masonry remains between bays.
        if(x-w/2<.16||x+w/2>L-.16||y<lo+.3||y+h>hi-.18)return;
        windows.push({face:faces.length,x,y,w,h});const py=y-lo,r=arch?w/2:0;
        const shape=(pad)=>{const left=x-w/2-pad,right=x+w/2+pad,bot=py-pad,shoulder=py+h-r;g.beginPath();g.moveTo(left,bot);g.lineTo(right,bot);if(arch){g.lineTo(right,shoulder);g.arc(x,shoulder,r+pad,0,Math.PI);}else{g.lineTo(right,py+h+pad);g.lineTo(left,py+h+pad);}g.closePath();};
        g.fillStyle='#793b34';shape(.17);g.fill();g.fillStyle='#c3b7a2';shape(.06);g.fill();g.fillStyle='#34404a';shape(0);g.fill();g.save();shape(0);g.clip();const grad=g.createLinearGradient(x-w/2,py,x+w/2,py+h);grad.addColorStop(0,'#7d9298');grad.addColorStop(.5,'#42545b');grad.addColorStop(1,'#263a43');g.fillStyle=grad;g.fillRect(x-w/2,py,w,h);g.fillStyle='#8d6253';g.fillRect(x-.045,py,.09,h);g.fillRect(x-w/2,py+h*.46,w,.07);g.restore();g.fillStyle='#bc7660';g.fillRect(x-w/2-.16,py-.11,w+.32,.12);
      }
      const row=(y,w,h,arch=false,n=count)=>{for(let i=0;i<n;i++)opening(L*(i+.5)/n,y,w,h,arch);};
      if(kind==='hall'){row(base+9.1,1.65,2.65);row(base+14.1,1.9,3.1,true);for(const y of[base+8,base+13.2]){g.fillStyle='#aa6551';g.fillRect(0,y-lo,L,.19);}}
      if(kind==='apse'){row(base+9.1,1.5,1.65,true);row(base+13,1.35,1.8);row(base+16.1,1.5,2.3,true);}
      if(kind==='lower'){if(L>2)row(base+1.3,.5,.8,false,1);}
      if(kind==='wing'){for(const y of[base+1.1,base+4.6])row(y,1.35,2.1);}
      if(kind==='rear'){for(const y of[base+1.5,base+5.3,base+9.1])row(y,1.45,2.25);}
      if(kind==='tower'){row(base+2,1.4,2.3,true,2);row(base+6.8,1.5,2.4,true,2);row(base+12.5,2.35,7.4,true,2);row(base+23.3,.75,1.1,true,5);for(const y of[base+11.6,base+21.8]){g.fillStyle='#ac6654';g.fillRect(0,y-lo,L,.28);}}
      if(kind==='portal'){
        const cx=L/2,py=base+2.5-lo,ww=4.25,r=ww/2,shoulder=py+3.4;
        const archPath=(pad)=>{g.beginPath();g.moveTo(cx-r-pad,py);g.lineTo(cx+r+pad,py);g.lineTo(cx+r+pad,shoulder);g.arc(cx,shoulder,r+pad,0,Math.PI);g.closePath();};
        g.fillStyle='#71392e';archPath(.48);g.fill();g.fillStyle='#c17d68';archPath(.25);g.fill();g.fillStyle='#302728';archPath(0);g.fill();
        g.fillStyle='#4d362e';g.fillRect(cx-r+.36,py,ww-.72,3.3);g.fillStyle='#597278';for(const x of[-1.1,-.37,.37,1.1])g.fillRect(cx+x-.23,py+.5,.46,2.1);g.fillStyle='#b1a07c';g.fillRect(cx-.04,py,.08,3.3);
        g.strokeStyle='#884b40';g.lineWidth=.045;for(let i=0;i<15;i++){let a=i*Math.PI/14;g.beginPath();g.moveTo(cx+Math.cos(a)*(r+.04),shoulder+Math.sin(a)*(r+.04));g.lineTo(cx+Math.cos(a)*(r+.5),shoulder+Math.sin(a)*(r+.5));g.stroke();}
      }
      const tex=new THREE.CanvasTexture(ca);tex.colorSpace=THREE.SRGBColorSpace;tex.anisotropy=8;
      const geo=new THREE.BufferGeometry(),off=.09;
      geo.setAttribute('position',new THREE.Float32BufferAttribute([ax+nx*off,lo,az+nz*off,bx+nx*off,lo,bz+nz*off,bx+nx*off,hi,bz+nz*off,ax+nx*off,hi,az+nz*off],3));geo.setAttribute('uv',new THREE.Float32BufferAttribute([0,0,1,0,1,1,0,1],2));geo.setIndex([0,1,2,0,2,3]);geo.computeVertexNormals();
      const mesh=new THREE.Mesh(geo,new THREE.MeshLambertMaterial({map:tex,side:THREE.DoubleSide}));mesh.userData.buildingId=b.id;mesh.castShadow=mesh.receiveShadow=true;group.add(mesh);faces.push({kind,L,lo,hi});
    }
    // Long reading-room facades: broad segmental heads above rectangular sash windows.
    wall(107.43,210.74,104.22,182.42,base+7.9,base+18.6,'hall',7);
    wall(118.13,180.84,121.34,209.16,base+7.9,base+18.6,'hall',7);
    const inner=[[121.34,209.16],[121.11,211.88],[119.86,214.31],[117.78,216.07],[115.17,216.9],[112.45,216.68],[110.03,215.42],[108.26,213.34],[107.43,210.74]];
    for(let i=0;i<inner.length-1;i++)wall(...inner[i],...inner[i+1],base+7.85,base+18.6,'apse');
    const outer=[[125.28,210.31],[124.47,214.09],[122.39,217.34],[119.31,219.67],[115.61,220.78],[111.76,220.53],[108.24,218.95],[105.49,216.24],[103.85,212.75],[103.54,208.9]];
    for(let i=0;i<outer.length-1;i++)wall(...outer[i],...outer[i+1],b.y,base+6.6,'lower');
    wall(101.67,211.39,100.57,201.75,b.y,base+6.6,'wing',2);
    wall(88.36,185.42,86.19,166.35,b.y,base+9.05,'wing',5);
    wall(133.1,206.32,129.7,176.41,b.y,base+7.85,'wing',7);
    wall(90.92,167.22,124.41,163.42,b.y,base+15.55,'rear',9);
    // Four tower faces, with two large reading-room windows rather than six storeys of lancets.
    const tower=[[94.27,191.4],[105.1,190.17],[106.34,201.1],[95.51,202.33]];
    for(let i=0;i<4;i++)wall(...tower[i],...tower[(i+1)%4],b.y,base+27.65,'tower');
    wall(84.78,185.83,85.59,192.98,b.y,base+11.65,'portal');
    // Modelled approach stairs and red sandstone side cheeks, aligned to the west-facing porch.
    const mx=85.185,mz=-189.405,dx=.81,dz=-7.15,L=Math.hypot(dx,dz),nx=dz/L,nz=-dx/L,landing=base+2.5;
    const ground=terrainH(mx+nx*6,mz+nz*6),rise=Math.max(.25,landing-ground),n=Math.ceil(rise/.17),run=Math.min(6.5,n*.29),angle=-Math.atan2(dz,dx);
    const mat=new THREE.MeshLambertMaterial({color:'#a26e61'}),stoneMat=new THREE.MeshLambertMaterial({color:'#965348'});
    for(let i=0;i<n;i++){const depth=run*(n-i)/n,h=rise*(i+1)/n;const m=new THREE.Mesh(new THREE.BoxGeometry(6.3,h,depth),mat);m.rotation.y=angle;m.position.set(mx+nx*depth/2,ground+h/2,mz+nz*depth/2);m.castShadow=m.receiveShadow=true;group.add(m);}
    for(const side of[-1,1])for(let i=0;i<n;i++){const t=(i+.5)/n,h=.7+rise*(1-t),m=new THREE.Mesh(new THREE.BoxGeometry(.42,h,run/n+.02),stoneMat);m.rotation.y=angle;m.position.set(mx+side*dx/L*3.35+nx*run*t,ground+h/2,mz+side*dz/L*3.35+nz*run*t);group.add(m);}
    world.fisherReference={faces:faces.length,windows:windows.length,sideEntrance:true,stairs:n,windowsLayout:windows};
  }

  function quadDormerWindows(b){
    if(!b.dormers)return;useKind('quad');const colour=buildingStyle(b).wall;
    for(const row of b.dormers){let[a,an,c,cn,base,top,side]=row;if(side<0)[a,an,c,cn]=[c,cn,a,an];const az=-an,cz=-cn,dx=c-a,dz=cz-az,L=Math.hypot(dx,dz),nx=dz/L,nz=-dx/L;
      for(const q of [[a,base,az,0,0],[c,top,cz,.5,.5],[c,base,cz,.5,0],[a,base,az,0,0],[a,top,az,0,.5],[c,top,cz,.5,.5]]){P.push(q[0],q[1],q[2]);Nn.push(nx,0,nz);C.push(colour.r,colour.g,colour.b);U.push(q[3],q[4]);}
    }
  }
  let lmTris = 0;
  for (const b of W.buildings) {
    const st = buildingStyle(b); col.copy(st.wall); rc.copy(st.deck); useKind(b.id === 51469206 ? 'plainBrick' : st.kind); curB = b; curE = edgesOf(b);
    if(b.gateway && window.buildQuadrangleGate){const gate=window.buildQuadrangleGate({THREE,scene,b});(world.quadGates||(world.quadGates=[])).push(gate.userData);continue;}
    if (b.rf && CLEAN[b.id] && !Q.has('photo')) { lmTris += cleanLandmark(b, cleanMetadata(b), CLEAN[b.id]); continue; }
    if (b.rf && LM[b.id] && LM[b.id].img && Q.has('photo')) { openSink(CLEAN[b.id] && Q.has('videoroof') ? LM[b.id] : null); lmTris += landmark(b, LM[b.id]); lmTris += closeSink(); continue; }      // Optional photographic comparison requires an actual atlas.
    if (b.rf) { openSink(LM[b.id]); lidarRoof(b, col, rc); lmTris += closeSink(); closeFronts(b); if(b.id===32120084||b.id===32119587)entranceReferenceDetails(b); if (b.id === 51469206) irvineDetails(b);if(b.id===51469213)fisherDetails(b);if(b.district==='quadrangle')quadDormerWindows(b); continue; }
    prism(b.p, b.y, b.top, b.yt, col, rc);
    if (b.parts) for (const p of b.parts) prism(p.p, b.top - 0.2, p.top, b.yt, col, rc);
  }
  let wt = 0;
  for (const k of KINDS) { const a = KA[k]; if (!a.P.length) continue; wt += a.P.length; const g = new THREE.BufferGeometry(); g.setAttribute('position', new THREE.Float32BufferAttribute(a.P, 3)); g.setAttribute('normal', new THREE.Float32BufferAttribute(a.N, 3)); g.setAttribute('color', new THREE.Float32BufferAttribute(a.C, 3)); g.setAttribute('uv', new THREE.Float32BufferAttribute(a.U, 2));
    const mat = wallTextures(k); wallMats.push(mat); const walls = new THREE.Mesh(g, mat); walls.castShadow = walls.receiveShadow = true; scene.add(walls); }
  FAC.forEach((url, i) => { if (!FP[i].length) return; const fg = new THREE.BufferGeometry(); fg.setAttribute('position', new THREE.Float32BufferAttribute(FP[i], 3)); fg.setAttribute('normal', new THREE.Float32BufferAttribute(FN[i], 3)); fg.setAttribute('uv', new THREE.Float32BufferAttribute(FU[i], 2));
    const tex = new THREE.Texture(); tex.colorSpace = THREE.SRGBColorSpace; tex.anisotropy = 8; const im = new Image(); im.onload = () => { tex.image = im; tex.needsUpdate = true; }; im.src = url;
    const fm = new THREE.Mesh(fg, new THREE.MeshLambertMaterial({ map: tex })); fm.castShadow = fm.receiveShadow = true; scene.add(fm); facadeMeshes.push(fm); });
  world.facadeWalls = FP.reduce((a, v) => a + v.length / 18, 0);
  let rt = 0;
  for (let i = 0; i < 4; i++) { const rg = new THREE.BufferGeometry(); rg.setAttribute('position', new THREE.Float32BufferAttribute(RPs[i], 3)); rg.setAttribute('color', new THREE.Float32BufferAttribute(RCs[i], 3)); rg.setAttribute('uv', new THREE.Float32BufferAttribute(RUs[i], 2)); rg.computeVertexNormals();
    const m = new THREE.MeshLambertMaterial({ vertexColors: true });
    m.onBeforeCompile = sh => {
      sh.vertexShader = 'varying vec3 roofPosition; varying vec3 roofNormal;\n' + sh.vertexShader.replace('#include <begin_vertex>', '#include <begin_vertex>\nroofPosition = position; roofNormal = normal;');
      sh.fragmentShader = 'varying vec3 roofPosition; varying vec3 roofNormal;\n' + sh.fragmentShader.replace('#include <color_fragment>', `#include <color_fragment>
        vec2 rp = roofPosition.xz;
        float grain = fract(sin(dot(floor(rp * 18.0), vec2(12.9898,78.233))) * 43758.5453);
        float course = step(0.965, fract((roofPosition.y + rp.x * 0.12) * 3.0));
        float seam = step(0.985, fract(rp.x / 3.0)) + step(0.985, fract(rp.y / 6.0));
        float pitched = step(0.12, 1.0 - abs(roofNormal.y));
        diffuseColor.rgb *= 0.96 + grain * 0.08 - mix(seam * 0.035, course * 0.09, pitched);
      `);
    }; roofMats.push(m); const roofs = new THREE.Mesh(rg, m); roofs.castShadow = roofs.receiveShadow = true; scene.add(roofs); rt += RPs[i].length; }
  world.tris = (wt + rt) / 9 + lmTris;
}

// ---- aerial imagery: draped on the ground and on every roof, fetched live from public map services
const IMG_SRC = [
  ['City of Philadelphia 2024 orthoimagery (PASDA)', 'https://imagery.pasda.psu.edu/arcgis/rest/services/pasda/PhiladelphiaImagery2024/MapServer/export', 4096],
  ['USDA NAIP (USGS)', 'https://imagery.nationalmap.gov/arcgis/rest/services/USGSNAIPImagery/ImageServer/exportImage', 2048],
  ['Esri World Imagery', 'https://services.arcgisonline.com/arcgis/rest/services/World_Imagery/MapServer/export', 2048]];
const aerial = { tex: [], painted: [], on: false, name: null };
function setAerial(on) {
  if (!aerial.tex.length) { toast('Aerial imagery is not loaded (offline?)'); return; } aerial.on = on;
  for (let i = 0; i < 4; i++) { groundMats[i].map = on ? aerial.tex[i] : aerial.painted[i]; groundMats[i].needsUpdate = true; }
}
async function loadAerial() {
  if (Q.has('noimg')) return; const FT = 0.3048006096, [XC, YC] = W.meta.origin2272, maxT = renderer.capabilities.maxTextureSize;
  const one = (url, px, i) => new Promise((res, rej) => { const tx = i & 1, tz = i >> 1, x0 = -HALF + tx * HALF, z0 = -HALF + tz * HALF, e0 = XC + x0 / FT, e1 = XC + (x0 + HALF) / FT, n1 = YC - z0 / FT, n0 = YC - (z0 + HALF) / FT;
    const im = new Image(); im.crossOrigin = 'anonymous'; im.onload = () => res(im); im.onerror = () => rej(new Error('load')); setTimeout(() => rej(new Error('timeout')), 45000);
    im.src = url + '?bbox=' + [e0, n0, e1, n1].map(v => v.toFixed(1)).join(',') + '&bboxSR=2272&imageSR=2272&size=' + px + ',' + px + '&format=jpg&f=image'; });
  for (const [name, url, px0] of IMG_SRC) {
    try { const px = Math.min(px0, maxT), imgs = await Promise.all([0, 1, 2, 3].map(i => one(url, px, i)));
      // reject blank (all-white / all-black) answers
      const c = document.createElement('canvas'); c.width = c.height = 16; const g = c.getContext('2d'); g.drawImage(imgs[0], 0, 0, 16, 16); const d = g.getImageData(0, 0, 16, 16).data; let mn = 255, mx = 0; for (let k = 0; k < d.length; k += 4) { mn = Math.min(mn, d[k]); mx = Math.max(mx, d[k]); } if (mx - mn < 12) throw new Error('blank');
      aerial.painted = groundMats.map(m => m.map); aerial.tex = imgs.map(im => { const t = new THREE.Texture(im); t.colorSpace = THREE.SRGBColorSpace; t.anisotropy = renderer.capabilities.getMaxAnisotropy(); t.wrapS = t.wrapT = THREE.ClampToEdgeWrapping; t.needsUpdate = true; return t; });
      aerial.name = name; if (Q.has('aerial')) setAerial(true); else toast('Aerial imagery ready: ' + name + ' — press G to lay it on the ground'); return;
    } catch (e) { console.warn('imagery source failed:', name, e.message); }
  }
}

// ---- bridge decks from LiDAR
function buildDecks() {
  const P = [], C = [], top = [0.34, 0.345, 0.36], side = [0.55, 0.54, 0.52];
  const hAt = (r, c) => deck.get(r * DN + c);
  const corner = (r, c) => { let s = 0, n = 0; for (const [dr, dc] of [[0, 0], [-1, 0], [0, -1], [-1, -1]]) { const v = hAt(r + dr, c + dc); if (v !== undefined) { s += v; n++; } } return s / n; };
  const X = c => c * 2 - HALF, Z = r => -(r * 2 - HALF);
  for (const [key] of deck) {
    const r = Math.floor(key / DN), c = key % DN, h00 = corner(r, c), h01 = corner(r, c + 1), h10 = corner(r + 1, c), h11 = corner(r + 1, c + 1);
    const a = [X(c), h00, Z(r)], b = [X(c + 1), h01, Z(r)], d = [X(c), h10, Z(r + 1)], e = [X(c + 1), h11, Z(r + 1)];
    for (const v of [a, b, e, a, e, d]) { P.push(...v); C.push(...top); }
    const wall = (p, q) => { const p2 = [p[0], p[1] - 1.4, p[2]], q2 = [q[0], q[1] - 1.4, q[2]]; for (const v of [p, p2, q, q, p2, q2, p, q, p2, q, q2, p2]) { P.push(...v); C.push(...side); } };
    if (hAt(r - 1, c) === undefined) wall(a, b); if (hAt(r + 1, c) === undefined) wall(e, d); if (hAt(r, c - 1) === undefined) wall(d, a); if (hAt(r, c + 1) === undefined) wall(b, e);
  }
  const g = new THREE.BufferGeometry(); g.setAttribute('position', new THREE.Float32BufferAttribute(P, 3)); g.setAttribute('color', new THREE.Float32BufferAttribute(C, 3)); g.computeVertexNormals();
  const m = new THREE.Mesh(g, new THREE.MeshLambertMaterial({ vertexColors: true })); m.castShadow = m.receiveShadow = true; scene.add(m);
}

// ---- trees: positions, heights and crown widths from the LiDAR canopy; near ones get full branch-and-leaf models
function rng(seed) { let s = seed >>> 0; return () => { s = (s + 0x6D2B79F5) | 0; let t = Math.imul(s ^ s >>> 15, 1 | s); t = t + Math.imul(t ^ t >>> 7, 61 | t) ^ t; return ((t ^ t >>> 14) >>> 0) / 4294967296; }; }
function barkTexture() {
  const c = document.createElement('canvas'); c.width = 128; c.height = 256; const g = c.getContext('2d'), R = rng(11);
  g.fillStyle = '#6a5a49'; g.fillRect(0, 0, 128, 256);
  for (let i = 0; i < 520; i++) { const x = R() * 128, y = R() * 256, l = 14 + R() * 60, w = 1 + R() * 3.5; g.strokeStyle = R() < 0.6 ? 'rgba(38,30,24,' + (0.25 + R() * 0.45) + ')' : 'rgba(150,134,112,' + (0.12 + R() * 0.25) + ')'; g.lineWidth = w; g.beginPath(); g.moveTo(x, y); g.bezierCurveTo(x + (R() - 0.5) * 7, y + l * 0.3, x + (R() - 0.5) * 7, y + l * 0.7, x + (R() - 0.5) * 5, y + l); g.stroke(); }
  const t = new THREE.CanvasTexture(c); t.wrapS = t.wrapT = THREE.RepeatWrapping; t.colorSpace = THREE.SRGBColorSpace; t.anisotropy = 4; return t;
}
function leafTexture(conifer) {
  const S = 512, c = document.createElement('canvas'); c.width = c.height = S; const g = c.getContext('2d'), R = rng(conifer ? 5 : 3);
  for (let cell = 0; cell < 4; cell++) {
    const ox = (cell % 2) * 256, oy = (cell >> 1) * 256; g.save(); g.beginPath(); g.rect(ox + 2, oy + 2, 252, 252); g.clip();
    const n = conifer ? 700 : 900, leaves = [];
    for (let i = 0; i < n; i++) { const a = R() * 6.283, rr = Math.sqrt(R()) * (96 + 22 * Math.sin(a * 3 + cell)); leaves.push([ox + 128 + Math.cos(a) * rr, oy + 128 + Math.sin(a) * rr * 0.92, R()]); }
    leaves.sort((p, q) => p[2] - q[2]);
    if (!conifer) { g.strokeStyle = 'rgba(70,56,40,.9)'; g.lineWidth = 2.2; for (let i = 0; i < 7; i++) { const a = R() * 6.283; g.beginPath(); g.moveTo(ox + 128, oy + 128); g.quadraticCurveTo(ox + 128 + Math.cos(a + 0.4) * 50, oy + 128 + Math.sin(a + 0.4) * 50, ox + 128 + Math.cos(a) * 95, oy + 128 + Math.sin(a) * 95); g.stroke(); } }
    for (const [x, y, k] of leaves) {
      g.save(); g.translate(x, y); g.rotate(R() * 6.283);
      const hue = conifer ? 135 + R() * 22 : 82 + R() * 34, lig = (conifer ? 14 : 17) + k * (conifer ? 20 : 27), sat = 38 + R() * 22; g.fillStyle = 'hsl(' + hue + ',' + sat + '%,' + lig + '%)';
      g.beginPath(); if (conifer) { g.rect(-8, -1, 16, 2); } else { g.moveTo(-6, 0); g.quadraticCurveTo(0, -4, 6, 0); g.quadraticCurveTo(0, 4, -6, 0); } g.fill();
      if (!conifer && k > 0.55) { g.strokeStyle = 'rgba(210,225,150,.28)'; g.lineWidth = 0.8; g.beginPath(); g.moveTo(-5, 0); g.lineTo(5, 0); g.stroke(); }
      g.restore();
    }
    g.restore();
  }
  const t = new THREE.CanvasTexture(c); t.colorSpace = THREE.SRGBColorSpace; t.anisotropy = 4; return t;
}
function makeTreeModel(seed, conifer) {            // unit tree: height 1, crown radius ~0.38
  const R = rng(seed), BP = [], BN = [], BU = [], BI = [], LP = [], LN = [], LU = [], LC = [], LI = [];
  const V = THREE.Vector3, up = new V(0, 1, 0), crownC = new V(0, conifer ? 0.55 : 0.68, 0);
  function tube(p0, p1, r0, r1, seg, v0) {
    const ax = p1.clone().sub(p0), len = ax.length(); ax.normalize(); const a = new V().crossVectors(ax, Math.abs(ax.y) < 0.9 ? up : new V(1, 0, 0)).normalize(), b = new V().crossVectors(ax, a), base = BP.length / 3;
    for (let ring = 0; ring < 2; ring++) for (let k = 0; k <= seg; k++) { const an = k / seg * 6.283, n = a.clone().multiplyScalar(Math.cos(an)).addScaledVector(b, Math.sin(an)), p = (ring ? p1 : p0).clone().addScaledVector(n, ring ? r1 : r0); BP.push(p.x, p.y, p.z); BN.push(n.x, n.y, n.z); BU.push(k / seg * 2, v0 + ring * len * 5); }
    for (let k = 0; k < seg; k++) { const i0 = base + k, i1 = i0 + 1, j0 = i0 + seg + 1, j1 = j0 + 1; BI.push(i0, i1, j0, i1, j1, j0); }
    return v0 + len * 5;
  }
  function card(c, size) {
    const n = new V(R() - 0.5, R() - 0.2, R() - 0.5).normalize(), t = new V().crossVectors(n, Math.abs(n.y) < 0.9 ? up : new V(1, 0, 0)).normalize(), b = new V().crossVectors(n, t), rot = R() * 6.283;
    const tt = t.clone().multiplyScalar(Math.cos(rot)).addScaledVector(b, Math.sin(rot)), bb = new V().crossVectors(n, tt);
    const sn = c.clone().sub(crownC).normalize().multiplyScalar(0.75).add(new V(0, 0.45, 0)).normalize(), base = LP.length / 3, cell = (R() * 4) | 0, u0 = (cell % 2) * 0.5, v0 = (cell >> 1) * 0.5;
    const d = c.distanceTo(crownC), sh = clamp(0.5 + d * 1.15 + (c.y - crownC.y) * 0.5, 0.42, 1.08) * (0.9 + R() * 0.2);
    [[-1, -1, 0, 0], [1, -1, 0.5, 0], [1, 1, 0.5, 0.5], [-1, 1, 0, 0.5]].forEach(q => { const p = c.clone().addScaledVector(tt, q[0] * size).addScaledVector(bb, q[1] * size); LP.push(p.x, p.y, p.z); LN.push(sn.x, sn.y, sn.z); LU.push(u0 + q[2], v0 + q[3]); LC.push(sh, sh, sh); });
    LI.push(base, base + 1, base + 2, base, base + 2, base + 3, base, base + 2, base + 1, base, base + 3, base + 2);
  }
  const cluster = (p, n, spread, size) => { for (let i = 0; i < n; i++) card(p.clone().add(new V((R() - 0.5) * spread, (R() - 0.5) * spread, (R() - 0.5) * spread)), size * (0.8 + R() * 0.45)); };
  if (conifer) {
    tube(new V(0, 0, 0), new V(0, 0.2, 0), 0.03, 0.022, 7, 0); tube(new V(0, 0.2, 0), new V(0, 0.97, 0), 0.022, 0.004, 5, 1);
    for (let y = 0.2; y < 0.97; y += 0.075) { const r = (1 - y) * 0.36 + 0.02, n = Math.round(5 + r * 16); for (let i = 0; i < n; i++) { const a = i / n * 6.283 + y * 9, c = new V(Math.cos(a) * r * 0.6, y - r * 0.12, Math.sin(a) * r * 0.6); card(c, 0.07 + r * 0.36); } }
  } else {
    const trunkH = 0.27 + R() * 0.1, lean = new V((R() - 0.5) * 0.08, 1, (R() - 0.5) * 0.08).normalize(), mid = lean.clone().multiplyScalar(trunkH * 0.5), top = lean.clone().multiplyScalar(trunkH).add(new V((R() - 0.5) * 0.02, 0, (R() - 0.5) * 0.02));
    let v = tube(new V(0, -0.01, 0), new V(0, 0.035, 0), 0.05, 0.03, 8, 0); v = tube(new V(0, 0.035, 0), mid, 0.03, 0.026, 8, v); tube(mid, top, 0.026, 0.022, 8, v);
    (function branch(p, dir, len, rad, depth) {
      const bend = dir.clone().add(new V((R() - 0.5) * 0.35, (R() - 0.3) * 0.2, (R() - 0.5) * 0.35)).normalize(), m = p.clone().addScaledVector(dir, len * 0.5), e = m.clone().addScaledVector(bend, len * 0.5), seg = depth < 2 ? 6 : depth < 3 ? 5 : 4;
      tube(p, m, rad, rad * 0.8, seg, 0); tube(m, e, rad * 0.8, rad * 0.58, seg, 1);
      if (depth >= 2) cluster(m, 2, 0.1, 0.13);
      if (depth >= 3) { cluster(e, 5, 0.13, 0.15); return; }
      const n = depth === 1 ? 3 : 2 + (R() < 0.6 ? 1 : 0), a0 = R() * 6.283;
      for (let i = 0; i < n; i++) { const a = a0 + i / n * 6.283 + (R() - 0.5) * 0.7, perp = new V().crossVectors(bend, new V(Math.cos(a), 0.3, Math.sin(a))).normalize(), d = bend.clone().multiplyScalar(0.62).addScaledVector(perp, 0.55 + R() * 0.3).add(new V(0, 0.22, 0)).normalize(); branch(e, d, len * (0.66 + R() * 0.16), rad * 0.6, depth + 1); }
      if (depth >= 1) cluster(e, 3, 0.12, 0.14);
    })(top, lean.clone(), 0.0001, 0.022, 0);
    // main limbs fan out from the top of the trunk
    const nL = 3 + (R() < 0.5 ? 1 : 0), a0 = R() * 6.283;
    for (let i = 0; i < nL; i++) { const a = a0 + i / nL * 6.283 + (R() - 0.5) * 0.5, d = new V(Math.cos(a) * 0.62, 0.78, Math.sin(a) * 0.62).normalize(); (function limb(p, dir, len, rad, depth) {
      const bend = dir.clone().add(new V((R() - 0.5) * 0.3, 0.12, (R() - 0.5) * 0.3)).normalize(), m = p.clone().addScaledVector(dir, len * 0.5), e = m.clone().addScaledVector(bend, len * 0.5), seg = depth < 2 ? 6 : 4;
      tube(p, m, rad, rad * 0.82, seg, 0); tube(m, e, rad * 0.82, rad * 0.6, seg, 1);
      if (depth >= 2) cluster(m, 3, 0.12, 0.14);
      if (depth >= 3) { cluster(e, 6, 0.15, 0.16); return; }
      const n = 2 + (R() < 0.45 ? 1 : 0), b0 = R() * 6.283;
      for (let j = 0; j < n; j++) { const b = b0 + j / n * 6.283, perp = new V().crossVectors(bend, new V(Math.cos(b), 0.2, Math.sin(b))).normalize(), nd = bend.clone().multiplyScalar(0.7).addScaledVector(perp, 0.5 + R() * 0.25).add(new V(0, 0.16, 0)).normalize(); limb(e, nd, len * (0.68 + R() * 0.14), rad * 0.6, depth + 1); }
      cluster(e, 3, 0.13, 0.15);
    })(top, d, 0.27 + R() * 0.05, 0.016, 1); }
    for (let i = 0; i < 26; i++) { const a = R() * 6.283, ph = Math.acos(1 - 1.5 * R()), r = 0.26 + R() * 0.1; card(new V(Math.cos(a) * Math.sin(ph) * r, crownC.y + Math.cos(ph) * r * 0.85 + 0.03, Math.sin(a) * Math.sin(ph) * r), 0.13 + R() * 0.05); }
  }
  const bg = new THREE.BufferGeometry(); bg.setAttribute('position', new THREE.Float32BufferAttribute(BP, 3)); bg.setAttribute('normal', new THREE.Float32BufferAttribute(BN, 3)); bg.setAttribute('uv', new THREE.Float32BufferAttribute(BU, 2)); bg.setIndex(BI);
  const lg = new THREE.BufferGeometry(); lg.setAttribute('position', new THREE.Float32BufferAttribute(LP, 3)); lg.setAttribute('normal', new THREE.Float32BufferAttribute(LN, 3)); lg.setAttribute('uv', new THREE.Float32BufferAttribute(LU, 2)); lg.setAttribute('color', new THREE.Float32BufferAttribute(LC, 3)); lg.setIndex(LI);
  return [bg, lg];
}
function buildFranklinStatue(){
  const x=27.1,z=-220.8,y=terrainH(x,z),g=new THREE.Group();g.name='Benjamin Franklin seated statue';g.position.set(x,y,z);g.rotation.y=Math.PI;scene.add(g);
  const stone=new THREE.MeshLambertMaterial({color:'#b8b3a4'}),bronze=new THREE.MeshPhongMaterial({color:'#303e38',shininess:24,specular:'#657467'});
  function box(x,y,z,w,h,d,mat=stone){const m=new THREE.Mesh(new THREE.BoxGeometry(w,h,d),mat);m.position.set(x,y,z);m.castShadow=m.receiveShadow=true;g.add(m);return m;}
  function ell(x,y,z,rx,ry,rz){const m=new THREE.Mesh(new THREE.SphereGeometry(1,16,12),bronze);m.position.set(x,y,z);m.scale.set(rx,ry,rz);m.castShadow=true;g.add(m);return m;}
  function limb(a,b,r1,r2){const A=new THREE.Vector3(...a),B=new THREE.Vector3(...b),v=B.clone().sub(A),m=new THREE.Mesh(new THREE.CylinderGeometry(r2,r1,v.length(),10),bronze);m.position.copy(A).add(B).multiplyScalar(.5);m.quaternion.setFromUnitVectors(new THREE.Vector3(0,1,0),v.normalize());m.castShadow=true;g.add(m);}
  box(0,.12,0,3.8,.24,3.4);box(0,.35,0,3.15,.23,2.8);box(0,.58,0,2.6,.24,2.25);box(0,1.32,0,1.95,1.35,1.7);box(0,2.04,0,2.5,.20,2.15);box(0,2.22,0,2.65,.16,2.3);
  // Armchair, long coat, bent legs and a book give the seated memorial its recognizable silhouette.
  box(0,2.98,-.22,1.22,1.25,.18,bronze);box(0,2.62,.03,1.2,.16,.95,bronze);
  for(const s of[-1,1]){box(s*.63,2.94,.02,.13,.12,.96,bronze);limb([s*.53,2.32,-.28],[s*.53,2.97,-.28],.065,.065);}
  ell(0,3.22,-.02,.47,.65,.30);ell(0,3.80,.05,.15,.17,.16);ell(0,4.08,.06,.255,.31,.235);ell(0,3.99,-.10,.29,.26,.23);ell(0,4.18,.13,.21,.21,.15);ell(0,4.06,.285,.055,.08,.06);
  for(const side of[-1,1])limb([side*.08,3.55,.27],[side*.25,3.04,.28],.035,.045);
  for(const s of[-1,1]){limb([s*.24,2.84,.05],[s*.34,2.78,.65],.20,.18);limb([s*.34,2.78,.65],[s*.35,2.35,.82],.17,.12);ell(s*.35,2.35,.98,.15,.10,.31);limb([s*.40,3.58,.03],[s*.62,3.08,.12],.19,.13);limb([s*.62,3.08,.12],[s*.57,3.01,.57],.12,.085);ell(s*.57,3.01,.57,.10,.075,.13);}
  const coat=box(0,2.72,.42,.64,.78,.15,bronze);coat.rotation.x=-.26;const book=box(-.40,3.03,.52,.38,.08,.32,bronze);book.rotation.z=.10;
  const c=document.createElement('canvas');c.width=512;c.height=256;const ctx=c.getContext('2d');ctx.fillStyle='#aaa594';ctx.fillRect(0,0,512,256);ctx.fillStyle='#655f53';ctx.textAlign='center';ctx.font='30px Georgia';ctx.fillText('BENJAMIN',256,102);ctx.fillText('FRANKLIN',256,146);const tx=new THREE.CanvasTexture(c);tx.colorSpace=THREE.SRGBColorSpace;const plaque=new THREE.Mesh(new THREE.PlaneGeometry(1.2,.60),new THREE.MeshLambertMaterial({map:tx}));plaque.position.set(0,1.35,.857);g.add(plaque);
  addSolid([[x-1.9,z-1.7,x+1.9,z-1.7,x+1.9,z+1.7,x-1.9,z+1.7]],y,y+2.3,{rf:null});
  world.franklinStatue={x,z,seated:true,height:4.4};
}

const forest = { near: [], last: null };
function setTrees(on = true) { world.treesOn = on; for (const o of world.treeObjs || []) o.visible = on; if (on && forest.T) updateForest(true); }
function buildTrees() {
  const t = b64i16(W.trees), n = t.length / 4, CAP = +Q.get('trees') || 1200; forest.n = n; forest.cap = CAP;
  const barkMat = new THREE.MeshLambertMaterial({ map: barkTexture() });
  const leafMat = new THREE.MeshLambertMaterial({ map: leafTexture(false), alphaTest: 0.42, vertexColors: true }), needleMat = new THREE.MeshLambertMaterial({ map: leafTexture(true), alphaTest: 0.42, vertexColors: true });
  for (let v = 0; v < 5; v++) { const con = v === 4, [bg, lg] = makeTreeModel(101 + v * 37, con), bark = new THREE.InstancedMesh(bg, barkMat, CAP), leaf = new THREE.InstancedMesh(lg, con ? needleMat : leafMat, CAP);
    for (const o of [bark, leaf]) { o.castShadow = true; o.receiveShadow = true; o.frustumCulled = false; o.count = 0; scene.add(o); } leaf.instanceColor = new THREE.InstancedBufferAttribute(new Float32Array(CAP * 3), 3); forest.near.push({ bark, leaf }); }
  // far LOD: simple trunk + faceted crown
  const trunkG = new THREE.CylinderGeometry(0.5, 0.7, 1, 6).translate(0, 0.5, 0), crownA = new THREE.IcosahedronGeometry(1, 1), crownB = new THREE.ConeGeometry(1, 2, 7).translate(0, 0.25, 0);
  const ft = forest.farTrunk = new THREE.InstancedMesh(trunkG, new THREE.MeshLambertMaterial({ color: 0x5f5142 }), n), fa = forest.farA = new THREE.InstancedMesh(crownA, new THREE.MeshLambertMaterial({ flatShading: true }), n), fb = forest.farB = new THREE.InstancedMesh(crownB, new THREE.MeshLambertMaterial({ flatShading: true }), n);
  for (const o of [ft, fa, fb]) { o.castShadow = true; o.receiveShadow = true; o.frustumCulled = false; scene.add(o); } fa.instanceColor = new THREE.InstancedBufferAttribute(new Float32Array(n * 3), 3); fb.instanceColor = new THREE.InstancedBufferAttribute(new Float32Array(n * 3), 3);
  const T = forest.T = { x: new Float32Array(n), z: new Float32Array(n), variant: new Uint8Array(n), mNear: new Float32Array(n * 16), mTrunk: new Float32Array(n * 16), mCrown: new Float32Array(n * 16), cNear: new Float32Array(n * 3), cFar: new Float32Array(n * 3) };
  const m = new THREE.Matrix4(), q = new THREE.Quaternion(), s = new THREE.Vector3(), p = new THREE.Vector3(), col = new THREE.Color(), up = new THREE.Vector3(0, 1, 0);
  for (let i = 0; i < n; i++) {
    const x = t[i * 4] * 0.1, z = -t[i * 4 + 1] * 0.1, h = Math.max(3.5, t[i * 4 + 2] * 0.1), r = t[i * 4 + 3] * 0.1, y = terrainH(x, z), k = hash(i * 31 + 5), conifer = h < 15 && hash(i * 17 + 9) < 0.1;
    T.x[i] = x; T.z[i] = z; T.variant[i] = conifer ? 4 : (hash(i * 7 + 3) * 4) | 0;
    const sxz = conifer ? h * 0.85 : clamp(r / 0.36, h * 0.7, h * 1.4); q.setFromAxisAngle(up, k * 6.283); p.set(x, y - 0.15, z); s.set(sxz, h, sxz); m.compose(p, q, s); m.toArray(T.mNear, i * 16);
    const gold = hash(i * 11 + 4) < 0.05, b = 0.8 + 0.3 * hash(i * 5 + 2); if (gold) col.setRGB(1.75 * b, 1.3 * b, 0.45 * b); else col.setRGB((0.92 + 0.3 * hash(i * 3 + 1)) * b, b * 1.05, (0.8 + 0.25 * hash(i * 13 + 6)) * b); col.toArray(T.cNear, i * 3);
    const th = h * (0.3 + 0.12 * k), tr = clamp(h * 0.022, 0.16, 0.5), cr = Math.min(r, h * 0.42), ch = (h - th) * 0.5 + 0.8; q.identity(); p.set(x, y - 0.2, z); s.set(tr, th + 0.2, tr); m.compose(p, q, s); m.toArray(T.mTrunk, i * 16);
    q.setFromAxisAngle(up, k * 6.283); if (conifer) { p.set(x, y + th + ch * 0.75, z); s.set(cr * 0.7, ch * 0.95, cr * 0.7); } else { p.set(x, y + th + ch * 0.7, z); s.set(cr, ch, cr); } m.compose(p, q, s); m.toArray(T.mCrown, i * 16);
    if (gold) col.setRGB(0.5, 0.46, 0.12); else col.setHSL(0.27 + 0.05 * hash(i * 3 + 1), 0.4 + 0.12 * k, 0.2 + 0.06 * hash(i * 5 + 2)); col.toArray(T.cFar, i * 3);
  }
  world.trees = n; updateForest(true);
}
function updateForest(force) {
  const T = forest.T; if (!T) return; const cx = camera.position.x, cz = camera.position.z;
  if (!force && forest.last && Math.hypot(cx - forest.last[0], cz - forest.last[1]) < 12) return; forest.last = [cx, cz];
  const R = state.mode === 'fly' ? clamp(200 + (state.pos.y - terrainH(state.pos.x, state.pos.z)) * 0.5, 200, 330) : 210, R2 = R * R, cnt = [0, 0, 0, 0, 0]; let total = 0, nt = 0, na = 0, nb = 0;
  for (let i = 0; i < forest.n; i++) {
    const dx = T.x[i] - cx, dz = T.z[i] - cz, v = T.variant[i];
    if (dx * dx + dz * dz < R2 && total < forest.cap) { const N = forest.near[v], k = cnt[v]++; total++; N.bark.instanceMatrix.array.set(T.mNear.subarray(i * 16, i * 16 + 16), k * 16); N.leaf.instanceMatrix.array.set(T.mNear.subarray(i * 16, i * 16 + 16), k * 16); N.leaf.instanceColor.array.set(T.cNear.subarray(i * 3, i * 3 + 3), k * 3); }
    else { forest.farTrunk.instanceMatrix.array.set(T.mTrunk.subarray(i * 16, i * 16 + 16), nt++ * 16); const F = v === 4 ? forest.farB : forest.farA, k = v === 4 ? nb++ : na++; F.instanceMatrix.array.set(T.mCrown.subarray(i * 16, i * 16 + 16), k * 16); F.instanceColor.array.set(T.cFar.subarray(i * 3, i * 3 + 3), k * 3); }
  }
  forest.near.forEach((N, v) => { N.bark.count = N.leaf.count = cnt[v]; N.bark.instanceMatrix.needsUpdate = N.leaf.instanceMatrix.needsUpdate = N.leaf.instanceColor.needsUpdate = true; });
  forest.farTrunk.count = nt; forest.farA.count = na; forest.farB.count = nb; for (const o of [forest.farTrunk, forest.farA, forest.farB]) { o.instanceMatrix.needsUpdate = true; if (o.instanceColor) o.instanceColor.needsUpdate = true; }
  world.nearTrees = total;
}

// ---- a hint of Center City on the eastern horizon
function buildSkyline() {
  const g = new THREE.BoxGeometry(1, 1, 1).translate(0, 0.5, 0), n = 70, inst = new THREE.InstancedMesh(g, new THREE.MeshLambertMaterial({ color: 0x8fa3b8 }), n);
  const m = new THREE.Matrix4(), q = new THREE.Quaternion(), s = new THREE.Vector3(), p = new THREE.Vector3(), c = new THREE.Color();
  for (let i = 0; i < n; i++) { const a = hash(i * 9 + 1), b = hash(i * 5 + 2), d = hash(i * 3 + 7), core = Math.exp(-Math.pow((a - 0.5) * 3.2, 2)); p.set(1500 + b * 1500, 0, -900 + a * 1500); s.set(35 + d * 45, 40 + core * (90 + 200 * d * d), 35 + b * 40); m.compose(p, q, s); inst.setMatrixAt(i, m); inst.setColorAt(i, c.setHSL(0.58, 0.14, 0.52 + 0.2 * d)); }
  inst.frustumCulled = false; scene.add(inst);
}

// ---- player avatar
const avatar = new THREE.Group(), body = new THREE.Group(); avatar.add(body); scene.add(avatar);
const limbs = {};
(function () {
  const mat = c => new THREE.MeshLambertMaterial({ color: c }), box = (w, h, d, c) => new THREE.Mesh(new THREE.BoxGeometry(w, h, d), mat(c));
  const torso = box(0.46, 0.6, 0.26, 0x14246b); torso.position.y = 1.15; body.add(torso);
  const stripe = box(0.47, 0.1, 0.27, 0xb3122a); stripe.position.y = 1.2; body.add(stripe);
  const head = new THREE.Mesh(new THREE.SphereGeometry(0.17, 12, 10), mat(0xe4b796)); head.position.y = 1.63; body.add(head);
  const hair = new THREE.Mesh(new THREE.SphereGeometry(0.18, 12, 10, 0, 6.3, 0, 1.5), mat(0x3a2a20)); hair.position.y = 1.65; body.add(hair);
  const pack = box(0.34, 0.42, 0.16, 0xb3122a); pack.position.set(0, 1.17, 0.2); body.add(pack);
  const limb = (x, y, len, w, c, name) => { const g = new THREE.Group(); g.position.set(x, y, 0); const m = box(w, len, w, c); m.position.y = -len / 2; g.add(m); body.add(g); limbs[name] = g; };
  limb(-0.13, 0.86, 0.86, 0.17, 0x2b2f3a, 'legL'); limb(0.13, 0.86, 0.86, 0.17, 0x2b2f3a, 'legR'); limb(-0.31, 1.42, 0.6, 0.13, 0x14246b, 'armL'); limb(0.31, 1.42, 0.6, 0.13, 0x14246b, 'armR');
  body.traverse(o => { if (o.isMesh) o.castShadow = true; });
})();

// ---- floating name labels
const labelCache = new Map(), labelPool = [];
function labelFor(key, text, sub) {
  if (labelCache.has(key)) return labelCache.get(key);
  const c = document.createElement('canvas'), g = c.getContext('2d'); g.font = '600 30px system-ui, sans-serif';
  const w = Math.ceil(Math.max(g.measureText(text).width, sub ? g.measureText(sub).width * 0.7 : 0)) + 36; c.width = w; c.height = sub ? 78 : 54;
  g.fillStyle = 'rgba(11,18,48,.78)'; g.beginPath(); g.roundRect(0, 0, w, c.height, 14); g.fill();
  g.font = '600 30px system-ui, sans-serif'; g.fillStyle = '#fff'; g.textAlign = 'center'; g.textBaseline = 'middle'; g.fillText(text, w / 2, 28);
  if (sub) { g.font = '500 21px system-ui, sans-serif'; g.fillStyle = '#ffb3bd'; g.fillText(sub, w / 2, 58); }
  const t = new THREE.CanvasTexture(c); t.colorSpace = THREE.SRGBColorSpace; const v = { t, a: c.width / c.height, big: !!sub }; labelCache.set(key, v); return v;
}
const labelTargets = [], projV = new THREE.Vector3();
for (const b of W.buildings) if (b.name && (b.penn || b.a > 350 || b.district === 'quadrangle')) labelTargets.push({ key: 'b' + b.id, x: b.c[0], z: b.c[1], y: (b.rs ? b.yt + b.rs[2] : b.maxTop) + 5, text: b.label || b.name, sub: b.penn && b.penn.year ? 'Built ' + b.penn.year : null, pr: b.penn ? 0 : 1 });
for (const p of W.pois) if (/penn|artwork|memorial|attraction|museum|viewpoint/.test(p.k)) labelTargets.push({ key: 'p' + p.n, x: p.x, z: p.z, y: null, text: p.n, sub: null, pr: 2 });
for (const a of W.areas) if (a.n && a.c && /park|pitch|track|cemetery/.test(a.k)) labelTargets.push({ key: 'a' + a.n, x: a.c[0], z: a.c[1], y: null, text: a.n, sub: null, pr: 2 });
let labelsOn = true, labelClock = 0;
function setLabels(on = true) { labelsOn=on; labelClock=0; world.labelsOn=on; }
function updateLabels(dt) {
  labelClock -= dt; if (labelClock > 0) return; labelClock = 0.35;
  const R = state.mode === 'orbit' ? clamp(orb.dist * 1.1, 150, 1400) : state.mode === 'fly' ? 420 + state.pos.y * 1.2 : 190, list = [];
  if (labelsOn) for (const t of labelTargets) { const d = Math.hypot(t.x - state.pos.x, t.z - state.pos.z); if (d < R * (t.pr === 2 ? 0.6 : 1)) list.push([d + t.pr * 40, t, d]); }
  list.sort((a, b) => a[0] - b[0]);
  const placed = [], keep = [];
  for (const e of list) { const t = e[1]; if (t.y === null) t.y = terrainH(t.x, t.z) + 7; projV.set(t.x, t.y, t.z).project(camera); if (projV.z > 1 || Math.abs(projV.x) > 1.1 || Math.abs(projV.y) > 1.1) continue; const hw = 0.009 * t.text.length + 0.025; let ok = true; for (const q of placed) if (Math.abs(q[0] - projV.x) < hw + q[2] && Math.abs(q[1] - projV.y) < 0.085) { ok = false; break; } if (!ok) continue; placed.push([projV.x, projV.y, hw]); keep.push(e); if (keep.length >= 14) break; }
  list.length = 0; list.push(...keep); const N = list.length;
  for (let i = 0; i < Math.max(N, labelPool.length); i++) {
    if (!labelPool[i]) { const s = new THREE.Sprite(new THREE.SpriteMaterial({ depthTest: false, transparent: true, sizeAttenuation: false, fog: false })); s.renderOrder = 10; scene.add(s); labelPool[i] = s; }
    const s = labelPool[i]; if (i >= N) { s.visible = false; continue; }
    const [, t, d] = list[i], L = labelFor(t.key, t.text, t.sub);
    s.material.map = L.t; s.material.opacity = clamp(1.25 - d / R, 0.25, 1); s.material.needsUpdate = true; const hgt = L.big ? 0.045 : 0.030; s.scale.set(hgt * L.a, hgt, 1); s.position.set(t.x, t.y, t.z); s.visible = true;
  }
}

// ---------------------------------------------------------------- game state & input
const world = {};
const state = { mode: 'walk', pos: new THREE.Vector3(), vel: new THREE.Vector3(), yaw: 0, pitch: -0.18, face: 0, grounded: true, playing: false, first: false, walkPhase: 0, tod: 0, speed: 0, paused: true };
const keys = new Set();
const spawn = (() => { const p = W.pois.find(p => /Levy Park/.test(p.n)); const b = W.buildings.find(b => b.name === 'College Hall'); return p ? [p.x, p.z] : b ? [b.c[0] - 60, b.c[1] - 10] : [0, 0]; })();
function freeSpot(x, z) { for (let r = 0; r < 80; r += 3) for (let a = 0; a < 6.3; a += 0.7) { const px = x + Math.cos(a) * r, pz = z + Math.sin(a) * r; if (!solidAt(px, pz, terrainH(px, pz))) return [px, pz]; } return [x, z]; }
function teleport(x, z, keepMode) {
  [x, z] = freeSpot(clamp(x, -HALF + 8, HALF - 8), clamp(z, -HALF + 8, HALF - 8));
  const g = surfaceAt(x, z, terrainH(x, z) + 0.5); state.pos.set(x, state.mode === 'fly' && keepMode ? Math.max(state.pos.y, g + 30) : g, z); state.vel.set(0, 0, 0);
}
// Explore mode: a map-style camera like Google Earth (drag to pan, right-drag to rotate and tilt, wheel to zoom to the cursor)
const orb = { x: 0, z: 0, dist: 420, yaw: 0, tilt: 0.85 }, ray = new THREE.Raycaster(), ndc = new THREE.Vector2(), gPlane = new THREE.Plane(new THREE.Vector3(0, 1, 0), 0), gHit = new THREE.Vector3();
function groundUnder(cx, cy) { ndc.set(cx / innerWidth * 2 - 1, -(cy / innerHeight) * 2 + 1); ray.setFromCamera(ndc, camera); gPlane.constant = -terrainH(orb.x, orb.z); return ray.ray.intersectPlane(gPlane, gHit); }
function orbClamp() { orb.x = clamp(orb.x, -HALF, HALF); orb.z = clamp(orb.z, -HALF, HALF); orb.dist = clamp(orb.dist, 12, 2600); orb.tilt = clamp(orb.tilt, 0, 1.5); }
function setMode(m) {
  if (state.mode === m) return; const was = state.mode; state.mode = m;
  $('mWalk').classList.toggle('on', m === 'walk'); $('mFly').classList.toggle('on', m === 'fly'); $('mOrbit').classList.toggle('on', m === 'orbit');
  if (m === 'orbit') { orb.x = state.pos.x; orb.z = state.pos.z; orb.yaw = state.yaw; orb.dist = clamp(was === 'fly' ? (state.pos.y - terrainH(orb.x, orb.z)) * 1.6 : 320, 150, 1200); orb.tilt = 0.85; if (document.exitPointerLock) document.exitPointerLock(); toast('Explore — drag to move, right-drag to rotate and tilt, wheel to zoom'); hint(); return; }
  if (was === 'orbit') { teleport(orb.x, orb.z); state.yaw = orb.yaw; state.pitch = -0.2; if (m === 'fly') state.pos.y += 40; }
  if (m === 'fly') { state.vel.y = 9; state.grounded = false; if (state.pitch < -0.5) state.pitch = -0.25; toast('Fly mode — hold W to go, Space to climb, C to descend'); }
  else toast('Walk mode — you will drop to the ground');
  hint();
}
function hint() {
  $('keys').innerHTML = state.mode === 'orbit' ? '<b>Drag</b> move &nbsp; <b>Right-drag</b> / <kbd>Shift</kbd>+drag rotate &amp; tilt &nbsp; <b>Wheel</b> zoom &nbsp; <b>Double-click</b> fly to &nbsp; <kbd>N</kbd> north up &nbsp; <kbd>U</kbd> top-down &nbsp; <kbd>H</kbd> trees &nbsp; <kbd>L</kbd> labels &nbsp; <kbd>G</kbd> imagery &nbsp; <kbd>1</kbd> walk here'
    : state.mode === 'walk'
    ? '<kbd>WASD</kbd> walk &nbsp; <kbd>Shift</kbd> run &nbsp; <kbd>Space</kbd> jump &nbsp; <kbd>2</kbd>/<kbd>Y</kbd> fly &nbsp; <kbd>M</kbd> map &nbsp; <kbd>T</kbd> time &nbsp; <kbd>G</kbd> imagery &nbsp; <kbd>V</kbd> view'
    : '<kbd>WASD</kbd> fly &nbsp; <kbd>Space</kbd> up &nbsp; <kbd>C</kbd> down &nbsp; <kbd>Shift</kbd> boost &nbsp; <kbd>1</kbd>/<kbd>Y</kbd> land &amp; walk &nbsp; <kbd>M</kbd> map &nbsp; <kbd>T</kbd> time';
}
let toastT = 0; function toast(msg) { const t = $('toast'); t.textContent = msg; t.classList.add('show'); toastT = 3.2; }

addEventListener('keydown', e => {
  if (e.target && /INPUT|SELECT|TEXTAREA/.test(e.target.tagName)) { if (e.code === 'Escape') toggleMap(false); return; }
  if(mapOpen){if(e.code==='Escape')toggleMap(false);return;}
  if(e.target?.tagName==='BUTTON'&&(e.key==='Enter'||e.key===' '))return;
  if (['Space', 'ArrowUp', 'ArrowDown', 'ArrowLeft', 'ArrowRight', 'Tab'].includes(e.code)) e.preventDefault();
  if (e.repeat) return; keys.add(e.code);
  if (!state.playing) { if (e.code === 'Enter') start('walk'); return; }
  switch (e.code) {
    case 'Digit1': setMode('walk'); break; case 'Digit2': setMode('fly'); break; case 'Digit3': setMode('orbit'); break; case 'KeyY': setMode(state.mode === 'walk' ? 'fly' : 'walk'); break;
    case 'KeyN': if (state.mode === 'orbit') orb.yaw = 0; break; case 'KeyU': if (state.mode === 'orbit') orb.tilt = orb.tilt < 0.05 ? 0.85 : 0; break;
    case 'KeyH': setTrees(world.treesOn === false); toast('Trees ' + (world.treesOn ? 'on' : 'off')); break;
    case 'KeyV': state.first = !state.first; break; case 'KeyM': toggleMap(); break; case 'KeyT': setTOD((state.tod + 1) % TOD.length); break;
    case 'KeyG': setAerial(!aerial.on); if (aerial.tex.length) toast(aerial.on ? 'Aerial imagery: ' + aerial.name : 'Painted map'); break;
    case 'KeyL': setLabels(!labelsOn); toast('Labels ' + (labelsOn ? 'on' : 'off')); break;
    case 'KeyR': setTrees(true); setLabels(true); if (state.mode === 'orbit') { orb.x = spawn[0]; orb.z = spawn[1]; } else teleport(spawn[0], spawn[1]); toast('Back at College Green'); break;
    case 'Space': if (state.mode === 'walk' && state.grounded) { state.vel.y = 6.4; state.grounded = false; } break;
  }
});
addEventListener('keyup', e => keys.delete(e.code));
addEventListener('blur', () => keys.clear());
let dragging = false;
let dragBtn = 0; canvas.addEventListener('contextmenu', e => e.preventDefault());
canvas.addEventListener('dblclick', e => { if (state.mode !== 'orbit' || !state.playing) return; const g = groundUnder(e.clientX, e.clientY); if (g) { orb.x = g.x; orb.z = g.z; orb.dist *= 0.5; orbClamp(); } });
canvas.addEventListener('mousedown', e => { dragging = true; dragBtn = e.button === 2 || e.button === 1 || e.shiftKey || e.ctrlKey || e.altKey ? 2 : 0; if (state.mode === 'orbit') return; if (state.playing && !document.pointerLockElement && canvas.requestPointerLock) { try { const p = canvas.requestPointerLock(); if (p && p.catch) p.catch(() => {}); } catch (e) {} } });
addEventListener('mouseup', () => dragging = false);
addEventListener('mousemove', e => { if (!state.playing || mapOpen || settingsOpen) return;
  if (state.mode === 'orbit') { if (!dragging) return;
    if (dragBtn === 2) { orb.yaw -= e.movementX * 0.005; orb.tilt -= e.movementY * 0.004; }
    else { const mpp = orb.dist * 2 * Math.tan(camera.fov * Math.PI / 360) / innerHeight, sy = Math.sin(orb.yaw), cy = Math.cos(orb.yaw), dr = -e.movementX * mpp, df = e.movementY * mpp / Math.max(0.3, Math.cos(orb.tilt)); orb.x += cy * dr - sy * df; orb.z += -sy * dr - cy * df; }
    orbClamp(); return; }
  if (document.pointerLockElement === canvas || dragging) { state.yaw -= e.movementX * 0.0024; state.pitch = clamp(state.pitch - e.movementY * 0.0022, -1.35, 1.2); } });
addEventListener('wheel', e => { if (state.playing && !mapOpen && state.mode === 'orbit') { const k = Math.exp(clamp(e.deltaY, -240, 240) * 0.0022), d0 = orb.dist, g = groundUnder(e.clientX, e.clientY); orb.dist = clamp(d0 * k, 12, 2600); const f = 1 - orb.dist / d0; if (g && g.distanceTo(camera.position) < 6000) { orb.x += (g.x - orb.x) * f; orb.z += (g.z - orb.z) * f; } orbClamp(); return; }
  if (state.playing && !mapOpen) camDist = clamp(camDist * (e.deltaY > 0 ? 1.1 : 0.9), 2.5, 40); }, { passive: true });
let touchId = null, tx = 0, ty = 0;
canvas.addEventListener('touchstart', e => { const t = e.changedTouches[0]; touchId = t.identifier; tx = t.clientX; ty = t.clientY; }, { passive: true });
canvas.addEventListener('touchmove', e => { for (const t of e.changedTouches) if (t.identifier === touchId) { state.yaw -= (t.clientX - tx) * 0.005; state.pitch = clamp(state.pitch - (t.clientY - ty) * 0.004, -1.35, 1.2); tx = t.clientX; ty = t.clientY; } }, { passive: true });
$('mWalk').onclick = () => setMode('walk'); $('mFly').onclick = () => setMode('fly');

// ---------------------------------------------------------------- time of day
const TOD = [
  { name: 'Midday', top: '#3f7fd0', hor: '#bfd6ea', fog: '#c3d6e6', sun: '#fff3dd', si: 2.7, hi: 1.45, dir: [-0.45, 0.78, 0.42], glow: 0, sunCol: '#fff4d6' },
  { name: 'Golden hour', top: '#35549a', hor: '#f3b98a', fog: '#e9bf9e', sun: '#ffc48a', si: 2.5, hi: 0.95, dir: [-0.86, 0.24, 0.3], glow: 0.35, sunCol: '#ffc27a' },
  { name: 'Night', top: '#050a1e', hor: '#1a2547', fog: '#141d3a', sun: '#8fa6ff', si: 0.38, hi: 0.3, dir: [0.4, 0.7, -0.5], glow: 1.5, sunCol: '#aebcff' }];
const sunDir = new THREE.Vector3();
function setTOD(i) {
  state.tod = i; const t = TOD[i];
  skyMat.uniforms.top.value.set(t.top); skyMat.uniforms.hor.value.set(t.hor); skyMat.uniforms.sunCol.value.set(t.sunCol);
  scene.fog.color.set(t.fog); sun.color.set(t.sun); sun.intensity = t.si; hemi.intensity = t.hi; hemi.color.set(i === 2 ? '#5f73b8' : '#dfeaff'); hemi.groundColor.set(i === 2 ? '#1c2030' : '#8a8f78');
  sunDir.set(...t.dir).normalize(); skyMat.uniforms.sunDir.value.copy(sunDir);
  for (const m of wallMats) m.emissive.setScalar(t.glow);
  for (const m of lmMats) m.emissive.setScalar(i === 2 ? 0.06 : i === 1 ? 0.2 : 0.29);   // the photo textures carry their own shading: keep the shadow side readable
  if (world.water) world.water.material.color.set(i === 2 ? '#16294a' : i === 1 ? '#5a6f8e' : '#3f6f9e');
  if (state.playing) toast(t.name);
}

// ---------------------------------------------------------------- simulation
let camDist = 6.5; const camPos = new THREE.Vector3(), camTarget = new THREE.Vector3(), tmp = new THREE.Vector3();
function moveXZ(dx, dz) {            // slide along walls
  const p = state.pos, R = 0.38, y = p.y;
  const blocked = (x, z) => solidAt(x + R, z, y) || solidAt(x - R, z, y) || solidAt(x, z + R, y) || solidAt(x, z - R, y);
  const lim = HALF - 4;
  let nx = clamp(p.x + dx, -lim, lim), nz = clamp(p.z + dz, -lim, lim);
  if (!blocked(nx, nz)) { p.x = nx; p.z = nz; return; }
  if (!blocked(nx, p.z)) { p.x = nx; return; }
  if (!blocked(p.x, nz)) { p.z = nz; }
}
function step(dt) {
  const p = state.pos, v = state.vel, k = c => keys.has(c) ? 1 : 0;
  if (state.mode === 'orbit') {       // keyboard: WASD / arrows pan, Q and E rotate, + and - zoom
    const f = k('KeyW') + k('ArrowUp') - k('KeyS') - k('ArrowDown'), s = k('KeyD') + k('ArrowRight') - k('KeyA') - k('ArrowLeft'), sp = orb.dist * 0.9 * dt * (k('ShiftLeft') ? 2.5 : 1), sy = Math.sin(orb.yaw), cy = Math.cos(orb.yaw);
    orb.x += (cy * s - sy * f) * sp; orb.z += (-sy * s - cy * f) * sp; orb.yaw += (k('KeyQ') - k('KeyE')) * 1.2 * dt; orb.dist *= Math.exp((k('Minus') - k('Equal')) * 1.4 * dt); orbClamp();
    p.set(orb.x, terrainH(orb.x, orb.z), orb.z); v.set(0, 0, 0); state.yaw = orb.yaw; state.speed = 0; state.grounded = true; return;
  }
  state.yaw += (k('ArrowLeft') - k('ArrowRight')) * 1.9 * dt; state.pitch = clamp(state.pitch + (k('ArrowUp') - k('ArrowDown')) * 1.2 * dt, -1.35, 1.2);
  const f = k('KeyW') - k('KeyS'), s = k('KeyD') - k('KeyA'), boost = k('ShiftLeft') || k('ShiftRight');
  const sy = Math.sin(state.yaw), cy = Math.cos(state.yaw);
  if (state.mode === 'walk') {
    const sp = boost ? 12 : 5.2, inWater = p.y < WATER - 0.9 && state.grounded;
    let wx = (-sy * f + cy * s), wz = (-cy * f - sy * s); const l = Math.hypot(wx, wz);
    if (l > 0) { wx /= l; wz /= l; state.face = Math.atan2(-wx, -wz); }
    const tv = (inWater ? 0.45 : 1) * sp, acc = state.grounded ? 14 : 3;
    v.x = lerp(v.x, wx * tv, Math.min(1, acc * dt)); v.z = lerp(v.z, wz * tv, Math.min(1, acc * dt));
    v.y -= 22 * dt; if (v.y < -60) v.y = -60;
    moveXZ(v.x * dt, v.z * dt);
    p.y += v.y * dt;
    const g = surfaceAt(p.x, p.z, p.y + (state.grounded ? 0.55 : 0.05));
    if (p.y <= g) { p.y = g; v.y = 0; state.grounded = true; } else if (state.grounded && p.y - g < 0.6 && v.y <= 0) { p.y = g; v.y = 0; } else state.grounded = false;
    state.speed = Math.hypot(v.x, v.z); state.walkPhase += state.speed * dt * 1.9;
  } else {
    const sp = boost ? 95 : 30, cp = Math.cos(state.pitch), sp_ = Math.sin(state.pitch), up = k('Space') - (k('KeyC') || k('ControlLeft') ? 1 : 0);
    const dx = -sy * cp * f + cy * s, dy = sp_ * f + up * 0.8, dz = -cy * cp * f - sy * s;
    v.x = lerp(v.x, dx * sp, Math.min(1, 2.6 * dt)); v.y = lerp(v.y, dy * sp, Math.min(1, 2.6 * dt)); v.z = lerp(v.z, dz * sp, Math.min(1, 2.6 * dt));
    const n = Math.max(1, Math.ceil(Math.hypot(v.x, v.z) * dt / 1.5));
    for (let i = 0; i < n; i++) { const bx = p.x, bz = p.z; moveXZ(v.x * dt / n, v.z * dt / n); if (bx === p.x && bz === p.z && (v.x || v.z)) { v.x *= 0.2; v.z *= 0.2; break; } }
    p.y += v.y * dt;
    const g = surfaceAt(p.x, p.z, p.y + 0.6) + 0.15; if (p.y < g) { p.y = g; if (v.y < 0) v.y = 0; } if (p.y > 900) { p.y = 900; v.y = Math.min(0, v.y); }
    state.grounded = false; state.speed = v.length(); if (Math.hypot(v.x, v.z) > 2) state.face = Math.atan2(-v.x, -v.z);
  }
}
function animate(dt) {
  avatar.position.copy(state.pos); avatar.visible = !state.first && state.mode !== 'orbit';
  let d = state.face - avatar.rotation.y; d = Math.atan2(Math.sin(d), Math.cos(d)); avatar.rotation.y += d * Math.min(1, 12 * dt);
  const fly = state.mode === 'fly', sw = fly ? 0 : Math.sin(state.walkPhase) * clamp(state.speed / 5, 0, 1.15) * 0.75;
  const lean = fly ? clamp(Math.hypot(state.vel.x, state.vel.z) / 30, 0, 1) * 1.25 : 0;
  body.rotation.x = lerp(body.rotation.x, -lean, Math.min(1, 6 * dt)); body.position.y = fly ? 0.3 : Math.abs(Math.cos(state.walkPhase)) * 0.05 * clamp(state.speed / 5, 0, 1);
  limbs.legL.rotation.x = fly ? 0.15 : sw; limbs.legR.rotation.x = fly ? -0.05 : -sw;
  limbs.armL.rotation.x = fly ? lerp(-0.3, -2.9, lean / 1.25) : -sw * 0.8; limbs.armR.rotation.x = fly ? lerp(-0.3, -2.9, lean / 1.25) : sw * 0.8;
  if (!state.grounded && !fly) { limbs.armL.rotation.x = -2.2; limbs.armR.rotation.x = -2.2; }
}
function updateCamera(dt) {
  if (state.mode === 'orbit' && state.playing) {
    const ty = terrainH(orb.x, orb.z), st = Math.sin(orb.tilt), ct = Math.cos(orb.tilt), sy = Math.sin(orb.yaw), cy = Math.cos(orb.yaw);
    camPos.set(orb.x + sy * st * orb.dist, ty + ct * orb.dist, orb.z + cy * st * orb.dist); camPos.y = Math.max(camPos.y, terrainH(clamp(camPos.x, -HALF, HALF), clamp(camPos.z, -HALF, HALF)) + 3);
    camera.position.lerp(camPos, Math.min(1, 18 * dt)); camera.up.set(-sy, 0.001, -cy).normalize(); if (orb.tilt > 0.02) camera.up.set(0, 1, 0); camera.lookAt(orb.x, ty, orb.z);
    if (Math.abs(camera.fov - 45) > 0.1) { camera.fov = lerp(camera.fov, 45, Math.min(1, 6 * dt)); camera.updateProjectionMatrix(); }
    sky.position.copy(camera.position); const S = SH * clamp(orb.dist / 140, 1, 3.2), c = sun.shadow.camera; if (Math.abs(c.right - S) > 2) { c.left = -S; c.right = S; c.top = S; c.bottom = -S; c.updateProjectionMatrix(); }
    sun.target.position.set(Math.round(orb.x / 8) * 8, ty, Math.round(orb.z / 8) * 8); sun.position.copy(sun.target.position).addScaledVector(sunDir, 800); return;
  }
  camera.up.set(0, 1, 0);
  const p = state.pos, fly = state.mode === 'fly', cp = Math.cos(state.pitch);
  const dir = tmp.set(-Math.sin(state.yaw) * cp, Math.sin(state.pitch), -Math.cos(state.yaw) * cp);
  camTarget.set(p.x, p.y + (fly ? 1.2 : 1.55), p.z);
  if (state.first) { camera.position.copy(camTarget); camera.lookAt(camTarget.x + dir.x, camTarget.y + dir.y, camTarget.z + dir.z); }
  else {
    const want = fly ? camDist * 1.6 + state.speed * 0.05 : camDist; let dist = want;
    for (let i = 1; i <= 14; i++) { const t = want * i / 14, x = camTarget.x - dir.x * t, y = camTarget.y - dir.y * t + 0.6, z = camTarget.z - dir.z * t; if (y < surfaceAt(x, z, y + 0.4) + 0.35 || solidAt(x, z, y - 0.9)) { dist = Math.max(0.8, want * (i - 1) / 14); break; } }
    camPos.set(camTarget.x - dir.x * dist, camTarget.y - dir.y * dist + 0.6, camTarget.z - dir.z * dist);
    camera.position.lerp(camPos, Math.min(1, 14 * dt)); camera.lookAt(camTarget.x + dir.x * 3, camTarget.y + dir.y * 3 + 0.3, camTarget.z + dir.z * 3);
  }
  const fov = fly ? 64 + clamp(state.speed / 95, 0, 1) * 16 : 62; if (Math.abs(camera.fov - fov) > 0.1) { camera.fov = lerp(camera.fov, fov, Math.min(1, 4 * dt)); camera.updateProjectionMatrix(); }
  sky.position.copy(camera.position);
  const sc = state.mode === 'fly' ? clamp(1 + p.y / 120, 1, 3.2) : 1, S = SH * sc; const c = sun.shadow.camera; if (Math.abs(c.right - S) > 2) { c.left = -S; c.right = S; c.top = S; c.bottom = -S; c.updateProjectionMatrix(); }
  sun.target.position.set(Math.round(p.x / 8) * 8, p.y * 0.4, Math.round(p.z / 8) * 8); sun.position.copy(sun.target.position).addScaledVector(sunDir, 800);
}

// ---------------------------------------------------------------- HUD: minimap, location, building cards, discovery
let mapCanvas; const MAPPX = 1536, MS = MAPPX / (2 * HALF);
function buildMap() { mapCanvas = document.createElement('canvas'); mapCanvas.width = mapCanvas.height = MAPPX; const g = mapCanvas.getContext('2d'); g.setTransform(MS, 0, 0, MS, HALF * MS, HALF * MS); paintWorld(g, { ppm: MS, buildings: true }); }
const mini = $('minic').getContext('2d');
function arrow(g, x, y, ang, r) { g.save(); g.translate(x, y); g.rotate(ang); g.beginPath(); g.moveTo(0, -r); g.lineTo(r * 0.7, r * 0.8); g.lineTo(0, r * 0.4); g.lineTo(-r * 0.7, r * 0.8); g.closePath(); g.fillStyle = '#ffdd55'; g.strokeStyle = '#0b1230'; g.lineWidth = 2.5; g.stroke(); g.fill(); g.restore(); }
function drawMini() {
  const zoom = state.mode === 'fly' ? clamp(1.0 - state.pos.y / 500, 0.35, 1.0) * 1.3 : 1.7, sz = 420, src = sz / zoom / (420 / 210) * 0 + sz / zoom;
  const cx = (state.pos.x + HALF) * MS, cz = (state.pos.z + HALF) * MS;
  mini.fillStyle = '#7f8a78'; mini.fillRect(0, 0, sz, sz);
  mini.drawImage(mapCanvas, cx - src / 2, cz - src / 2, src, src, 0, 0, sz, sz);
  arrow(mini, sz / 2, sz / 2, -state.yaw, 15);
}
let discovered = new Set(); try { discovered = new Set(JSON.parse(localStorage.getItem('pennsim.discovered') || '[]')); } catch (e) {}
const pennTotal = W.buildings.filter(b => b.penn).length;
let hudClock = 0, nearB = null, fps = 60;
function nearestBuilding() {
  const p = state.pos; let best = null, bd = 1e9;
  const g0 = Math.floor((p.x + HALF - 45) / GC), g1 = Math.floor((p.x + HALF + 45) / GC), h0 = Math.floor((p.z + HALF - 45) / GC), h1 = Math.floor((p.z + HALF + 45) / GC), seen = new Set();
  for (let gz = Math.max(0, h0); gz <= Math.min(GN - 1, h1); gz++) for (let gx = Math.max(0, g0); gx <= Math.min(GN - 1, g1); gx++) for (const s of grid[gz * GN + gx]) {
    const b = s.b; if (!b.name || seen.has(b)) continue; seen.add(b);
    const d = pip(b.p[0], p.x, p.z) ? 0 : distRing(b.p[0], p.x, p.z); if (d < bd) { bd = d; best = b; }
  }
  return bd < 38 ? [best, bd] : [null, bd];
}
function updateHUD(dt) {
  if (toastT > 0) { toastT -= dt; if (toastT <= 0) $('toast').classList.remove('show'); }
  hudClock -= dt; if (hudClock > 0) return; hudClock = 0.25;
  const p = state.pos, [b, d] = nearestBuilding(), st = streetAt(p.x, p.z);
  const agl = p.y - Math.max(terrainH(p.x, p.z), WATER);
  $('where').innerHTML = '<b>' + (st || (b ? b.name : 'University City')) + '</b><small>' + (b && st ? 'near ' + b.name : b ? (d < 1 ? 'on the roof' : Math.round(d) + ' m away') : 'Philadelphia, PA') + '</small>';
  const hdg = ((-state.yaw * 180 / Math.PI) % 360 + 360) % 360, card = ['N', 'NE', 'E', 'SE', 'S', 'SW', 'W', 'NW'][Math.round(hdg / 45) % 8];
  $('stats').innerHTML = (state.mode === 'fly' ? 'Altitude <b>' + Math.round(agl) + ' m</b> &middot; ' : '') + 'Speed <b>' + Math.round(state.speed * 3.6) + ' km/h</b><br>Heading <b>' + card + ' ' + Math.round(hdg) + '&deg;</b> &middot; ' + TOD[state.tod].name + '<br>Penn buildings found <b>' + discovered.size + ' / ' + pennTotal + '</b>';
  const show = b && b.penn && d < 30 && agl < 80 ? b : null;
  if (show !== nearB) {
    nearB = show; const c = $('card');
    if (show) { const i = show.penn; c.querySelector('h3').textContent = i.name; const ph = window.PENN_PHOTOS && window.PENN_PHOTOS.by[i.slug], pim = c.querySelector('img.ph'); if (pim) { pim.style.display = 'none'; if (ph) { pim.onload = () => { pim.style.display = 'block'; }; pim.onerror = () => { pim.style.display = 'none'; }; pim.src = window.PENN_PHOTOS.base + ph; } } c.querySelector('.meta').textContent = [i.year ? 'Built ' + i.year : null, i.floors ? i.floors + ' floors' : null, Math.round(show.rs ? show.rs[2] : show.maxTop - show.yt) + ' m tall (LiDAR)', i.code ? 'Bldg #' + i.code : null].filter(Boolean).join(' · '); const rs = show.rs; c.querySelector('.roof').textContent = rs ? 'Roof (LiDAR ' + (rs[7] === 'pts' ? 'point cloud' : 'planes') + '): ' + rs[0] + ' · ' + rs[6] + ' faces · eave ' + rs[1] + ' m · top ' + rs[2] + ' m' + (rs[3] ? ' · pitch ≈ ' + rs[3] + '°' : '') + ' · ' + rs[5] + '% flat · ' + rs[4].toLocaleString() + (rs[7] === 'pts' ? ' LiDAR points' : ' m² sampled') : 'Roof: flat estimate (no LiDAR roof returns)'; c.querySelector('p').textContent = i.desc ? i.desc + (i.desc.length > 250 ? '…' : '') : ''; c.classList.add('show');
      if (!discovered.has(i.slug)) { discovered.add(i.slug); toast('Discovered: ' + i.name + '  (' + discovered.size + '/' + pennTotal + ')'); try { localStorage.setItem('pennsim.discovered', JSON.stringify([...discovered])); } catch (e) {} } }
    else c.classList.remove('show');
  }
  drawMini();
}

// big map + search + teleport
let mapOpen = false; const mapc = $('mapc'), mg = mapc.getContext('2d');
const places = []; for (const b of W.buildings) if (b.name) places.push({ n: b.name, x: b.c[0], z: b.c[1], k: b.penn ? 'Penn building' : 'Building', b });
for (const p of W.pois) places.push({ n: p.n, x: p.x, z: p.z, k: p.k === 'penn' ? 'Penn place' : p.k.replace('_', ' ') });
for (const a of W.areas) if (a.n && a.c) places.push({ n: a.n, x: a.c[0], z: a.c[1], k: a.k.split(':')[0] });
const mapView={x:0,z:0,zoom:1};
function mapSpan(){return 2*HALF/mapView.zoom;}
function clampMapView(){const half=mapSpan()/2;mapView.x=clamp(mapView.x,-HALF+half,HALF-half);mapView.z=clamp(mapView.z,-HALF+half,HALF-half);}
function mapPoint(clientX,clientY){const r=mapc.getBoundingClientRect(),span=mapSpan();return {x:mapView.x+((clientX-r.left)/r.width-.5)*span,z:mapView.z+((clientY-r.top)/r.height-.5)*span};}
function zoomMap(factor,cx,cy){
  const r=mapc.getBoundingClientRect();cx=cx??r.left+r.width/2;cy=cy??r.top+r.height/2;const before=mapPoint(cx,cy);
  mapView.zoom=clamp(mapView.zoom*factor,1,24);const after=mapPoint(cx,cy);mapView.x+=before.x-after.x;mapView.z+=before.z-after.z;clampMapView();drawBigMap();
}
function mapBuildingInfo(b,name){
  $('mapInfoTitle').textContent=b?.name||name||'Explore campus';$('mapInfoMeta').textContent=b?[b.penn?.year?'Built '+b.penn.year:null,b.penn?.floors?b.penn.floors+' floors':null,b.penn?.code?'Building '+b.penn.code:null,b.maxTop?Math.round(b.maxTop-b.yt)+' m tall':null].filter(Boolean).join(' · '):'';
  $('mapInfoDesc').textContent=b?.penn?.desc|| (b?'Select Start here to begin near this building. Additional historical information is not available in this dataset.':name?'Select Start here to begin at this location.':'Click a building to see its details. Search by name, zoom with + / − or the mouse wheel, and drag to move the map.');
}
function drawBigMap(hi=chosenStart) {
  const span=mapSpan(),px=mapCanvas.width/(2*HALF),sx=(mapView.x-span/2+HALF)*px,sy=(mapView.z-span/2+HALF)*px,k=mapc.width/span;
  mg.clearRect(0,0,mapc.width,mapc.height);
  if(mapView.zoom>2){mg.save();mg.setTransform(k,0,0,k,(span/2-mapView.x)*k,(span/2-mapView.z)*k);paintWorld(mg,{ppm:k,buildings:true});mg.restore();}
  else mg.drawImage(mapCanvas,sx,sy,span*px,span*px,0,0,mapc.width,mapc.height);
  const project=(x,z)=>[(x-mapView.x+span/2)*k,(z-mapView.z+span/2)*k];
  mg.font='600 26px system-ui,sans-serif';mg.textAlign='center';mg.lineWidth=4;mg.strokeStyle='rgba(11,18,48,.9)';mg.fillStyle='#fff';
  const labels=[];
  for(const b of W.buildings)if(b.penn&&(mapView.zoom>=3||b.a>2600)){
    const[x,y]=project(...b.c);if(x<0||x>mapc.width||y<0||y>mapc.height)continue;
    const width=mg.measureText(b.name).width;if(labels.some(q=>Math.abs(q.x-x)<(q.w+width)/2+12&&Math.abs(q.y-y)<28))continue;
    mg.strokeText(b.name,x,y);mg.fillText(b.name,x,y);labels.push({x,y,w:width});
  }
  const hit=hi?.b|| (hi?W.buildings.find(b=>pip(b.p[0],hi.x,hi.z)&&!b.p.slice(1).some(r=>pip(r,hi.x,hi.z))):null);
  if(hit){mg.beginPath();for(const r of hit.p){for(let i=0;i<r.length;i+=2){const[x,y]=project(r[i],r[i+1]);i?mg.lineTo(x,y):mg.moveTo(x,y);}mg.closePath();}mg.fillStyle='rgba(255,210,72,.38)';mg.fill('evenodd');mg.strokeStyle='#ffe47b';mg.lineWidth=5;mg.stroke();}
  if(hi){const[x,y]=project(hi.x,hi.z);mg.beginPath();mg.arc(x,y,12,0,7);mg.strokeStyle='#ffe47b';mg.lineWidth=4;mg.stroke();}
  const[x,y]=project(state.pos.x,state.pos.z);arrow(mg,x,y,-state.yaw,15);$('mapZoomLevel').textContent=mapView.zoom.toFixed(1)+'×';
  $('mapZoomOut').disabled=mapView.zoom<=1;$('mapZoomIn').disabled=mapView.zoom>=24;
}
let chosenStart=null;
function chooseStartPoint(x,z,name,building){
  const hit=building||W.buildings.find(b=>pip(b.p[0],x,z)&&!b.p.slice(1).some(r=>pip(r,x,z)));
  chosenStart={x,z,n:name||hit?.name||'Selected map location',b:hit};mapBuildingInfo(hit,chosenStart.n);
  $('mapSelection').textContent=chosenStart.n;$('startHere').disabled=false;drawBigMap(chosenStart);$('results').style.display='none';
}
function showPlaceResults(query=''){
  const box=$('results');box.innerHTML='';const q=query.trim().toLowerCase();
  const hits=places.filter(p=>q?p.n.toLowerCase().includes(q):p.b?.penn).sort((a,b)=>a.n.localeCompare(b.n)).slice(0,q?18:12);
  box.style.display=hits.length&&q?'block':'none';
  for(const h of hits){const bt=document.createElement('button');bt.textContent=h.n+' · '+h.k;bt.onmouseenter=()=>drawBigMap(h);bt.onclick=()=>{chooseStartPoint(h.x,h.z,h.n,h.b);mapView.x=h.x;mapView.z=h.z;mapView.zoom=h.b?clamp(2*HALF/(Math.sqrt(h.b.a)*4),3,12):6;clampMapView();drawBigMap();};box.appendChild(bt);}
}
function toggleMap(on) {
  if(!world.ready)return;
  mapOpen=on===undefined?!mapOpen:on;$('mapov').classList.toggle('hidden',!mapOpen);
  if(mapOpen){if(document.exitPointerLock)document.exitPointerLock();keys.clear();$('search').value='';$('startMode').value=state.mode;chosenStart=null;$('startHere').disabled=true;$('mapSelection').textContent='Choose a starting place';mapBuildingInfo(null);drawBigMap();showPlaceResults();setTimeout(()=>$('search').focus(),30);}
  else canvas.focus();
}
$('mapZoomIn').onclick=()=>zoomMap(1.5);$('mapZoomOut').onclick=()=>zoomMap(1/1.5);
$('mapReset').onclick=()=>{Object.assign(mapView,{x:0,z:0,zoom:1});drawBigMap();};
mapc.addEventListener('wheel',e=>{e.preventDefault();zoomMap(Math.exp(-clamp(e.deltaY,-160,160)*.006),e.clientX,e.clientY);},{passive:false});
const mapPointers=new Map();let mapDragged=false,mapPinched=false,mapPinchDistance=0;
mapc.addEventListener('pointerdown',e=>{mapc.focus();mapc.setPointerCapture(e.pointerId);mapPointers.set(e.pointerId,{x:e.clientX,y:e.clientY,startX:e.clientX,startY:e.clientY});if(mapPointers.size===1){mapDragged=false;mapPinched=false;}if(mapPointers.size===2){mapPinched=true;const[a,b]=[...mapPointers.values()];mapPinchDistance=Math.hypot(a.x-b.x,a.y-b.y);}});
mapc.addEventListener('pointermove',e=>{const p=mapPointers.get(e.pointerId);if(!p)return;const dx=e.clientX-p.x,dy=e.clientY-p.y;p.x=e.clientX;p.y=e.clientY;if(Math.hypot(p.x-p.startX,p.y-p.startY)>5)mapDragged=true;
 if(mapPointers.size>=2){const[a,b]=[...mapPointers.values()],d=Math.hypot(a.x-b.x,a.y-b.y);if(mapPinchDistance>0)zoomMap(d/mapPinchDistance,(a.x+b.x)/2,(a.y+b.y)/2);mapPinchDistance=d;}
 else if(mapDragged&&!mapPinched){const r=mapc.getBoundingClientRect();mapView.x-=dx/r.width*mapSpan();mapView.z-=dy/r.height*mapSpan();clampMapView();drawBigMap();}
});
mapc.addEventListener('pointerup',e=>{mapPointers.delete(e.pointerId);if(!mapDragged&&!mapPinched){const p=mapPoint(e.clientX,e.clientY);chooseStartPoint(p.x,p.z);}if(!mapPointers.size)mapPinchDistance=0;});
mapc.addEventListener('pointercancel',e=>{mapPointers.delete(e.pointerId);mapDragged=true;});
mapc.addEventListener('keydown',e=>{if(e.key==='+'||e.key==='='){e.preventDefault();zoomMap(1.5);}else if(e.key==='-'){e.preventDefault();zoomMap(1/1.5);}else if(['ArrowLeft','ArrowRight','ArrowUp','ArrowDown'].includes(e.key)){e.preventDefault();const d=mapSpan()*.12;mapView.x+=(e.key==='ArrowRight'?d:e.key==='ArrowLeft'?-d:0);mapView.z+=(e.key==='ArrowDown'?d:e.key==='ArrowUp'?-d:0);clampMapView();drawBigMap();}});
$('mapClose').onclick=()=>toggleMap(false);
$('search').addEventListener('input',e=>showPlaceResults(e.target.value));
$('search').addEventListener('keydown',e=>{if(e.key==='Enter')$('results').querySelector('button')?.click();});
$('startHere').onclick=()=>{
  if(!chosenStart)return;const pick=chosenStart,mode=$('startMode').value;toggleMap(false);
  if(!state.playing)start(mode);else setMode(mode);
  teleport(pick.x,pick.z,true);
  if(mode==='orbit'){orb.x=state.pos.x;orb.z=state.pos.z;orb.dist=180;orb.tilt=.85;}
  state.yaw=0;toast('Starting at '+pick.n);
};
$('chooseStart').onclick=()=>toggleMap(true);
$('mini').addEventListener('keydown',e=>{if(e.key==='Enter'||e.key===' '){e.preventDefault();toggleMap(true);}});

// ---------------------------------------------------------------- display, weather, settings and photos
let retroEnabled = false, rainEnabled = false, settingsOpen = false, photoMode = false;
let photoPrevious = null, pendingPhoto = false;
const rainPositions = new Float32Array(1800 * 3);
for (let i = 0; i < rainPositions.length; i += 3) { rainPositions[i] = (Math.random() - .5) * 100; rainPositions[i+1] = Math.random() * 65; rainPositions[i+2] = (Math.random() - .5) * 100; }
const rainGeometry = new THREE.BufferGeometry(); rainGeometry.setAttribute('position', new THREE.BufferAttribute(rainPositions, 3));
const rain = new THREE.Points(rainGeometry, new THREE.PointsMaterial({color:0xc5d7eb,size:.13,transparent:true,opacity:.65,depthWrite:false})); rain.visible=false; rain.frustumCulled=false; scene.add(rain);
function setRetro(on) {retroEnabled=on; document.body.classList.toggle('retro',on); $('retroSetting').checked=on; resize();}
function setRain(on) {rainEnabled=on;rain.visible=on;$('rainSetting').checked=on;}
function showSettings(on) {settingsOpen=on;keys.clear();$('settingsOverlay').classList.toggle('hidden',!on);if(on){document.exitPointerLock?.();$('timeSetting').value=state.tod;$('labelSetting').checked=labelsOn;$('closeSettings').focus();}else $('openSettings').focus();}
function togglePhoto() {
 if(!state.playing)return;
 photoMode=!photoMode;document.body.classList.toggle('photograph',photoMode);keys.clear();
 if(photoMode){photoPrevious={mode:state.mode,first:state.first,labels:labelsOn};setMode('fly');state.first=true;setLabels(false);document.exitPointerLock?.();}
 else {setMode(photoPrevious.mode);state.first=photoPrevious.first;setLabels(photoPrevious.labels);}
}
$('openSettings').onclick=()=>showSettings(true);$('closeSettings').onclick=()=>showSettings(false);
$('openPhoto').onclick=togglePhoto;$('leavePhoto').onclick=togglePhoto;$('takePhoto').onclick=()=>pendingPhoto=true;
$('openMap').onclick=()=>{if(state.playing)toggleMap();};$('mini').style.pointerEvents='auto';$('mini').style.cursor='pointer';$('mini').onclick=()=>toggleMap(true);
$('retroSetting').onchange=e=>setRetro(e.target.checked);$('rainSetting').onchange=e=>setRain(e.target.checked);
$('shadowSetting').onchange=e=>{renderer.shadowMap.enabled=e.target.checked;scene.traverse(o=>{if(o.material)for(const m of Array.isArray(o.material)?o.material:[o.material])m.needsUpdate=true;});};
$('labelSetting').onchange=e=>setLabels(e.target.checked);$('timeSetting').onchange=e=>setTOD(+e.target.value);
addEventListener('keydown',e=>{
 if(e.code==='Escape'){e.preventDefault();e.stopImmediatePropagation();if(mapOpen)toggleMap(false);else if(photoMode)togglePhoto();else showSettings(!settingsOpen);return;}
 if(settingsOpen){if(e.code==='Tab'){const nodes=[...$('settingsOverlay').querySelectorAll('input,select,button')],first=nodes[0],last=nodes.at(-1);if(e.shiftKey&&document.activeElement===first){e.preventDefault();last.focus();}else if(!e.shiftKey&&document.activeElement===last){e.preventDefault();first.focus();}}e.stopImmediatePropagation();return;}
 if(/INPUT|SELECT|TEXTAREA/.test(e.target.tagName)||e.repeat)return;
 if(e.code==='KeyF'){e.stopImmediatePropagation();setRetro(!retroEnabled);}
 if(e.code==='KeyP'){e.stopImmediatePropagation();togglePhoto();}
 if(photoMode&&e.code==='Enter'){e.preventDefault();e.stopImmediatePropagation();pendingPhoto=true;}
},true);
for(const b of document.querySelectorAll('[data-key]')){
 b.onpointerdown=e=>{e.preventDefault();b.setPointerCapture(e.pointerId);keys.add(b.dataset.key);if(b.dataset.key==='Space'&&state.mode==='walk'&&state.grounded){state.vel.y=6.4;state.grounded=false;}};
 b.onpointerup=b.onpointercancel=b.onlostpointercapture=()=>keys.delete(b.dataset.key);
}
$('touchFly').onclick=()=>setMode(state.mode==='fly'?'walk':'fly');
let touchLook=null;
canvas.addEventListener('pointerdown',e=>{if(e.pointerType==='touch'&&state.playing){touchLook={id:e.pointerId,x:e.clientX,y:e.clientY};canvas.setPointerCapture(e.pointerId);}});
canvas.addEventListener('pointermove',e=>{if(!touchLook||e.pointerId!==touchLook.id||settingsOpen||mapOpen)return;state.yaw-=(e.clientX-touchLook.x)*.005;state.pitch=clamp(state.pitch-(e.clientY-touchLook.y)*.005,-1.45,1.45);touchLook.x=e.clientX;touchLook.y=e.clientY;});
canvas.addEventListener('pointerup',()=>touchLook=null);canvas.addEventListener('pointercancel',()=>touchLook=null);
// ---------------------------------------------------------------- boot & loop
function resize() { const w = innerWidth, h = innerHeight; renderer.setPixelRatio(retroEnabled ? 1 : Math.min(devicePixelRatio || 1, 2)); renderer.setSize(retroEnabled ? Math.round(w * Math.min(1, 640 / w)) : w, retroEnabled ? Math.round(h * Math.min(1, 640 / w)) : h, false); camera.aspect = w / h; camera.updateProjectionMatrix(); }
addEventListener('resize', resize); resize();
function start(mode) {
  if (state.playing || !world.ready) return; state.playing = true; $('start').classList.add('hidden'); canvas.focus();
  if (mode === 'fly') { state.mode = 'walk'; setMode('fly'); state.pos.y += 45; state.pitch = -0.3; } hint();
  if (mode === 'orbit') { setMode('orbit'); orb.yaw = 0; orb.dist = +Q.get('dist') || 520; if (Q.has('tilt')) orb.tilt = +Q.get('tilt'); return; }
  try { const p = canvas.requestPointerLock && canvas.requestPointerLock(); if (p && p.catch) p.catch(() => {}); } catch (e) {}
}
$('playWalk').onclick = () => start('walk'); $('playFly').onclick = () => start('fly'); $('playOrbit').onclick = () => start('orbit');
$('mWalk').onclick = () => setMode('walk'); $('mFly').onclick = () => setMode('fly'); $('mOrbit').onclick = () => setMode('orbit');
let last = performance.now();
function frame(now) {
  requestAnimationFrame(frame);
  const dt = Math.min(0.05, (now - last) / 1000); last = now; fps = lerp(fps, 1 / Math.max(dt, 1e-3), 0.05);
  if (state.playing && !mapOpen && !settingsOpen) { step(dt); }
  else if (!state.playing && world.ready) { state.yaw += dt * 0.06; }           // slow title-screen orbit
  animate(dt); updateCamera(dt); if (world.ready) { updateForest(); updateLabels(dt); if (state.playing) updateHUD(dt); }
  if(rainEnabled){rain.position.set(camera.position.x,camera.position.y-25,camera.position.z);for(let i=1;i<rainPositions.length;i+=3){rainPositions[i]-=dt*32;if(rainPositions[i]<0)rainPositions[i]+=65;}rainGeometry.attributes.position.needsUpdate=true;}
  renderer.render(scene, camera);
  if(pendingPhoto){pendingPhoto=false;try{const link=document.createElement('a');link.download='penn-campus-'+Date.now()+'.png';link.href=canvas.toDataURL('image/png');link.click();toast('Photo saved');}catch(e){toast('Photo unavailable: '+e.message);}}
}
(async function boot() {
  setTOD(0); progress(0.05, 'Reading LiDAR terrain…'); await tick();
  await buildGround();
  progress(0.6, 'Raising ' + W.buildings.length + ' buildings…'); await tick(); buildBuildings();
  progress(0.75, 'Laying bridges…'); await tick(); buildDecks();
  buildFranklinStatue(); progress(0.82, 'Planting trees…'); await tick(); { const n0 = scene.children.length; buildTrees(); world.treeObjs = scene.children.slice(n0); setTrees(true); } buildSkyline();
  progress(0.92, 'Drawing the map…'); await tick(); buildMap();
  setTOD(+Q.get('tod') || 0);
  state.mode = 'walk'; teleport(+Q.get('x') || spawn[0], Q.has('z') ? +Q.get('z') : spawn[1]); state.yaw = Q.has('yaw') ? +Q.get('yaw') : 2.4; if (Q.has('pitch')) state.pitch = +Q.get('pitch');
  camera.position.set(state.pos.x, state.pos.y + 4, state.pos.z + 8);
  setLabels(true); world.ready = true; progress(1, world.trees + ' trees · ' + W.buildings.length + ' buildings · ready'); $('playWalk').disabled = $('playFly').disabled = $('playOrbit').disabled = false; hint(); drawMini();
  if (Q.has('autostart')) { start(Q.get('mode') || 'walk'); if (Q.has('alt')) state.pos.y = terrainH(state.pos.x, state.pos.z) + +Q.get('alt'); }
  loadAerial();
  window.__game = { mapView, mapPoint, zoomMap, toggleMap, chooseStartPoint, orb, aerial, setRetro, setRain, togglePhoto, showSettings, camera, scene, setAerial, setTrees, setLabels, state, world, teleport, setMode, setTOD, surfaceAt, solidAt, terrainH, keys, renderer, W, step };
})().catch(e => { $('loadmsg').textContent = 'Failed to load: ' + e.message; console.error(e); });
requestAnimationFrame(frame);
})();
