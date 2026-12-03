/* Reference-modelled Quadrangle gateways: dimensions follow the source footprints and LiDAR levels.
   Ornamental stonework is simplified geometry; no reference photographs are embedded. */
(function(){'use strict';
window.buildQuadrangleGate=function({THREE:T,scene,b}){
 const c=b.gateway,root=new T.Group();root.name=b.name+' detailed gate';root.position.set(b.c[0],c.base,b.c[1]);root.rotation.y=c.angle;scene.add(root);
 const brick='#674744',stone='#c4baa2',copper='#719f99',glass='#354d59',W=c.width,D=c.depth,H=c.body,tH=c.tower,tW=c.turret,rad=c.archRadius,spring=c.archSpring;
 const batches=new Map(),rib=[];let domes=0;const windows=[],skippedWindows=[];
 const texture=draw=>{const a=document.createElement('canvas');a.width=a.height=512;draw(a.getContext('2d'),512);const t=new T.CanvasTexture(a);t.colorSpace=T.SRGBColorSpace;t.anisotropy=8;return t;};
 const brickTex=texture((g,S)=>{g.fillStyle=brick;g.fillRect(0,0,S,S);for(let y=0;y<S;y+=16){g.fillStyle='#8c7b6a';g.fillRect(0,y,S,1);for(let x=(y/16%2)*-28;x<S;x+=56){g.fillStyle=['#674744','#704e49','#73514c','#60423e'][(Math.abs((x*13+y*7)|0)%4)];g.fillRect(x+1,y+2,53,12);g.fillStyle='#8c7b6a';g.fillRect(x,y,1,16);}}});brickTex.wrapS=brickTex.wrapT=T.RepeatWrapping;brickTex.repeat.set(3,4);
 const brickMat=new T.MeshLambertMaterial({map:brickTex}),stoneMat=new T.MeshLambertMaterial({color:stone}),darkStone=new T.MeshLambertMaterial({color:'#a69d88'}),copperMat=new T.MeshPhongMaterial({color:copper,shininess:24,specular:'#718d8d'}),glassMat=new T.MeshPhongMaterial({color:glass,shininess:70,specular:'#a7b8bc'}),darkMat=new T.MeshLambertMaterial({color:'#30383b'});
 const add=(geo,mat,x=0,y=0,z=0,rx=0,ry=0,rz=0)=>{let g=geo.index?geo.toNonIndexed():geo.clone();g.applyMatrix4(new T.Matrix4().compose(new T.Vector3(x,y,z),new T.Quaternion().setFromEuler(new T.Euler(rx,ry,rz)),new T.Vector3(1,1,1)));if(!g.attributes.normal)g.computeVertexNormals();let a=batches.get(mat);if(!a){a={p:[],n:[],uv:[]};batches.set(mat,a);}a.p.push(...g.attributes.position.array);a.n.push(...g.attributes.normal.array);if(g.attributes.uv)a.uv.push(...g.attributes.uv.array);else for(let i=0;i<g.attributes.position.count;i++)a.uv.push(0,0);g.dispose();geo.dispose();};
 const box=(x,y,z,w,h,d,mat=stoneMat)=>add(new T.BoxGeometry(w,h,d),mat,x,y,z);
 const panel=(x,y,z,w,h,facing=0)=>{ // Recessed glass, projecting mullions and deep stone surround.
  // Reserve the complete stone frame, including a small masonry gap, on its facade plane.
  // The body and corner turrets share a facade: never place two independent window grids there.
  const normal=[Math.sin(facing),Math.cos(facing)],tangent=[Math.cos(facing),-Math.sin(facing)];
  const frame={x,y,z,w:w+.22,h:h+.25,facing,normal,tangent};
  const clash=windows.some(q=>Math.cos(q.facing-facing)>.999 && Math.abs((x-q.x)*normal[0]+(z-q.z)*normal[1])<.25 && Math.abs((x-q.x)*tangent[0]+(z-q.z)*tangent[1])<(frame.w+q.w)/2+.08 && Math.abs(y-q.y)<(frame.h+q.h)/2+.08);
  if(clash){skippedWindows.push(frame);return;}windows.push(frame);
  const group=new T.Matrix4().makeRotationY(facing),p=new T.Vector3(x,y,z);
  const part=(u,v,d,ww,hh,dd,m)=>{const a=new T.Vector3(u,v,d).applyMatrix4(group).add(p);add(new T.BoxGeometry(ww,hh,dd),m,a.x,a.y,a.z,0,facing,0);};
  part(0,0,0,w+.22,h+.25,.17,stoneMat);part(0,0,-.10,w,h,.08,glassMat);part(0,0,-.17,.065,h,.06,stoneMat);part(0,0,-.17,w,.065,.06,stoneMat);part(0,-h/2-.12,-.10,w+.4,.16,.32,stoneMat);
 };
 const shape=new T.Shape();shape.moveTo(-W/2,0);shape.lineTo(-W/2,H);shape.lineTo(W/2,H);shape.lineTo(W/2,0);shape.lineTo(rad,0);shape.lineTo(rad,spring);shape.absarc(0,spring,rad,0,Math.PI,false);shape.lineTo(-rad,0);shape.closePath();
 const body=new T.ExtrudeGeometry(shape,{depth:D,steps:1,bevelEnabled:false,curveSegments:32});body.translate(0,0,-D/2);add(body,brickMat);
 // Both faces of the passage get a deeply modelled limestone archivolt.
 const arch=new T.Shape(),outer=rad+.58;arch.moveTo(-outer,0);arch.lineTo(-outer,spring);arch.absarc(0,spring,outer,Math.PI,0,true);arch.lineTo(outer,0);arch.lineTo(rad,0);arch.lineTo(rad,spring);arch.absarc(0,spring,rad,0,Math.PI,false);arch.lineTo(-rad,0);arch.closePath();
 for(const sign of[-1,1]){
  const g=new T.ExtrudeGeometry(arch,{depth:.34,bevelEnabled:false,curveSegments:32});g.translate(0,0,sign*D/2-(sign<0?.32:.02));add(g,stoneMat);
  // Individual voussoirs and an emphasized keystone make the opening read as masonry.
  for(let i=0;i<13;i++){const a=(i+.5)*Math.PI/13,x=Math.cos(a)*(rad+.29),y=spring+Math.sin(a)*(rad+.29);add(new T.BoxGeometry(.04,.52,.045),darkStone,x,y,sign*(D/2+.36),0,0,a-Math.PI/2);}
  box(0,spring+rad+.35,sign*(D/2+.25),.45,.8,.48);
 }
 // Connecting roof deck, stone cornices and balustrades.
 box(0,H-.22,0,W+.38,.36,D+.35,stoneMat);box(0,H+.05,0,W-.3,.18,D-.3,darkMat);
 const parapet=(z)=>{box(0,H+.32,z,W,.45,.30,brickMat);box(0,H+1.12,z,W+.2,.18,.46);for(let x=-W/2+.35;x<W/2;x+=.72){box(x,H+.74,z,.14,.65,.18);add(new T.SphereGeometry(.14,6,4),stoneMat,x,H+1.04,z);}};
 parapet(-D/2);parapet(D/2);
 const cornerX=W/2-tW/2+.03,cornerZ=D/2-tW/2+.03;
 const domeProfile=[[0,1],[.11,1.04],[.25,1.02],[.42,.94],[.60,.78],[.76,.55],[.90,.26],[1,.045]];
 function dome(x,z){
  const seg=32,positions=[],indices=[],r=tW*.50;
  for(const[y,rr]of domeProfile)for(let j=0;j<=seg;j++){const a=j/seg*Math.PI*2,cs=Math.cos(a),sn=Math.sin(a),power=c.kind==='memorial'?.62:1;positions.push(x+Math.sign(cs)*Math.pow(Math.abs(cs),power)*r*rr,tH+.43+y*c.dome,z+Math.sign(sn)*Math.pow(Math.abs(sn),power)*r*rr);}
  for(let k=0;k<domeProfile.length-1;k++)for(let j=0;j<seg;j++){let a=k*(seg+1)+j,d=a+seg+1;indices.push(a,d,a+1,a+1,d,d+1);}
  const g=new T.BufferGeometry();g.setAttribute('position',new T.Float32BufferAttribute(positions,3));g.setIndex(indices);g.computeVertexNormals();add(g,copperMat);domes++;
  for(let j=0;j<seg;j+=2)for(let k=0;k<domeProfile.length-1;k++){for(const kk of[k,k+1]){const i=(kk*(seg+1)+j)*3;rib.push(positions[i],positions[i+1],positions[i+2]);}}
  add(new T.ConeGeometry(.17,.60,8),copperMat,x,tH+.43+c.dome+.23,z);add(new T.CylinderGeometry(.025,.04,.85,6),copperMat,x,tH+.43+c.dome+.85,z);add(new T.SphereGeometry(.10,8,6),copperMat,x,tH+.43+c.dome+.50,z);
 }
 for(const sx of[-1,1])for(const sz of[-1,1]){
  const x=sx*cornerX,z=sz*cornerZ;
  if(c.kind==='provost')add(new T.CylinderGeometry(tW*.55,tW*.55,tH,8),brickMat,x,tH/2,z,0,Math.PI/8,0);else box(x,tH/2,z,tW,tH,tW,brickMat);
  for(const y of c.courses){box(x,y,z,tW+.20,.20,tW+.20);box(x,y-.16,z,tW+.08,.10,tW+.08,darkStone);}
  box(x,tH-.12,z,tW+.45,.35,tW+.45);box(x,tH+.23,z,tW+.20,.30,tW+.20);
  // Alternating corner quoins remain 3-D, rather than a flat cream stripe.
  for(let y=.35;y<tH-.5;y+=.62)for(const ux of[-1,1])for(const uz of[-1,1])box(x+ux*(tW/2-.08),y,z+uz*(tW/2-.08),.30+(Math.round(y/.62)%2)*.13,.32,.30);
  for(const y of c.windowRows){panel(x,y,z+sz*(tW/2+.035),tW*.48,1.8,sz<0?0:Math.PI);panel(x+sx*(tW/2+.035),y,z,tW*.46,1.8,sx>0?-Math.PI/2:Math.PI/2);}
  // Small top escutcheon and ornamental stone crest beneath the green roof.
  for(const sign of[-1,1]){box(x,tH-1.9,z+sign*(tW/2+.08),.55,.6,.16);for(const u of[-tW*.34,0,tW*.34]){add(new T.ConeGeometry(.13,.56,4),stoneMat,x+u,tH+.55,z+sign*(tW/2+.11),0,Math.PI/4,0);}}
  box(x,tH+.405,z,tW,.10,tW,copperMat);dome(x,z);
 }
 // Projecting three-sided oriel bay over each arch, including its supporting stone corbels.
 for(const sign of[-1,1]){
  const z=sign*(D/2+.16),bayW=c.kind==='memorial'?3.8:3.15;
  for(let floor=0;floor<3;floor++){
   const y=spring+rad+1.3+floor*3.15;if(y+2.1>H-1.7)continue;
   box(0,y+.65,z+sign*.50,bayW,2.8,1.05,brickMat);box(0,y-.78,z+sign*.52,bayW+.42,.23,1.2);box(0,y+2.03,z+sign*.52,bayW+.42,.23,1.2);
   for(const u of[-bayW*.31,0,bayW*.31])panel(u,y+.65,z+sign*1.07,bayW*.21,2.1,sign<0?0:Math.PI);
  }
  for(const u of[-1.25,1.25])add(new T.ConeGeometry(.28,1.0,4),stoneMat,u,spring+rad+.65,z+sign*.4,Math.PI,Math.PI/4,0);
  for(const x of[-W*.29,W*.29])for(const y of[2.3,6.0,10.1,14.1])if(y<H-1.2&&Math.abs(x)>rad+.6 && Math.abs(x)+.75+.11+.08<cornerX-tW/2)panel(x,y,sign*(D/2+.03),1.5,1.9,sign<0?0:Math.PI);
  if(c.kind==='provost'){
   const faceTex=texture((g,S)=>{g.fillStyle='#263b42';g.beginPath();g.arc(S/2,S/2,239,0,Math.PI*2);g.fill();g.strokeStyle='#d4c28a';g.lineWidth=12;g.beginPath();g.arc(S/2,S/2,237,0,Math.PI*2);g.stroke();const roman=['XII','I','II','III','IV','V','VI','VII','VIII','IX','X','XI'];g.font='34px Georgia';g.fillStyle='#e2ce8e';g.textAlign='center';g.textBaseline='middle';for(let i=0;i<12;i++){let a=i*Math.PI/6-Math.PI/2;g.fillText(roman[i],256+Math.cos(a)*185,256+Math.sin(a)*185);}g.strokeStyle='#e2ce8e';g.lineWidth=11;g.lineCap='round';g.beginPath();g.moveTo(256,256);g.lineTo(169,184);g.moveTo(256,256);g.lineTo(353,158);g.stroke();});
   const m=new T.MeshLambertMaterial({map:faceTex,side:T.DoubleSide});add(new T.CircleGeometry(1.48,48),m,0,H-2.55,sign*(D/2+.23),0,sign>0?0:Math.PI,0);add(new T.TorusGeometry(1.55,.13,8,48),stoneMat,0,H-2.55,sign*(D/2+.24));
   for(const x of[-1.2,0,1.2])add(new T.ConeGeometry(.25,.8,4),stoneMat,x,H+1.63,sign*D/2,0,Math.PI/4,0);
  }else{add(new T.TorusGeometry(.6,.16,8,20),stoneMat,0,H-1.9,sign*(D/2+.3));}
 }
 // Tall grouped chimney pots and small slate end gables join the adjacent dormitory wings.
 for(const x of[-.55,0,.55]){box(x,H+.85,0,.37,1.8,.5,brickMat);box(x,H+1.82,0,.47,.18,.60,darkStone);}
 for(const[mat,a]of batches){const g=new T.BufferGeometry();g.setAttribute('position',new T.Float32BufferAttribute(a.p,3));g.setAttribute('normal',new T.Float32BufferAttribute(a.n,3));g.setAttribute('uv',new T.Float32BufferAttribute(a.uv,2));const m=new T.Mesh(g,mat);m.name=b.name+' structural surfaces';m.userData.buildingId=b.id;m.castShadow=m.receiveShadow=true;root.add(m);}
 const ribs=new T.BufferGeometry();ribs.setAttribute('position',new T.Float32BufferAttribute(rib,3));root.add(new T.LineSegments(ribs,new T.LineBasicMaterial({color:'#416b6b'})));
 root.userData={buildingId:b.id,copperDomes:domes,archPassage:true,clock:c.kind==='provost',windows,skippedWindows:skippedWindows.length};
 return root;
};
})();
