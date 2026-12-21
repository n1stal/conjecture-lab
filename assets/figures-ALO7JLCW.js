var Se="amnesiac-flooding",Le="outcome-equality-bell-facet",Ee="klr-subunit-area-exact-leading",je="erdos-nonseparable-centroid-radius-1976",qe="erdos-graham-1979-infinite-triplefree-density",Ce="frankl-bound-385",Vt="vancott-zhang-nine-ten";function ze(t){let e=Array.from({length:6*t},()=>[]),s=[];function n(i,a){e[i].push(a),e[a].push(i),s.push([i,a])}let r=[];for(let i=0;i<6*t;i+=6){i&&n(i-2,i);for(let a=0;a<4;a++)n(i+a,i+a+1);for(let a=1;a<=3;a++)n(i+5,i+a);r.push(i+2)}let o=[r.flatMap(i=>e[i].map(a=>[i,a]))];for(;o.at(-1).length;){let i=e.map(()=>new Set);for(let[d,h]of o.at(-1))i[h].add(d);let a=[];i.forEach((d,h)=>{if(d.size)for(let l of e[h])d.has(l)||a.push([h,l])}),o.push(a)}return{sources:r,edges:s,rounds:o,radius:Math.floor(5*t/2)}}var Fr=[".+.--...-.","-.+......-","...+..-..-","-.....----","...-.-.-.-","..-..+..--","----.....-","..-.-.-..-","-...-..+.-","--..-.-.-+"],en=[0,1,1,2,2,3,2,2,1,0],sn=[3,1,1,1,3,3,3,1,1,0],nn=[[0,0,1,0],[0,1,-1,0],[0,1,0,0],[0,1,1,0],[1,-1,-1,0],[1,-1,0,0],[1,-1,1,0],[1,0,-1,0],[1,0,0,0],[1,0,1,0],[1,1,-1,0],[1,1,0,0],[1,1,1,0],[0,0,0,1]],Or=[1,2,3,5,6,7,8,9,11,13],Rr=[0,1,2,3,4,7,10,11,12,13],us=(t,e)=>t.reduce((s,n,r)=>s+n*e[r],0),ot=Fr.flatMap((t,e)=>[...t].flatMap((s,n)=>{if(s===".")return[];let r=nn[Or[e]],o=nn[Rr[n]];return[{i:e,j:n,equal:s==="+",alice:en[e],bob:sn[n],local:+(en[e]===sn[n]),quantum:us(r,o)**2/(us(r,r)*us(o,o))}]}));function rn(t){return ot.reduce((e,s)=>{let n=s[t];return e.wins+=s.equal?n:1-n,e.value+=s.equal?n:-n,e},{wins:0,value:0})}function on(t,e,s){let n=s+e*Math.sin(s),r=1+e*Math.cos(n),o=e*Math.sin(n),i=Math.hypot(r,o)**(1/t),a=Math.atan2(o,r)/t;return[i*Math.cos(a),i*Math.sin(a)]}function an(t,e){let s=1,n=1;for(let r=1;r<4096;r++){s*=e*(1-1/(t*r));let o=s**2/(r+1);if(n+=o,o<1e-14*(1-e**2))break}return Math.PI*e**2*n}function Be(t,e){let s=2**(1-1/t),n=s*e**(-1/t),r=Array.from({length:t},(h,l)=>n*Math.cos((2*l+1)*Math.PI/(2*t))),o=e<=1?n*Math.cos(Math.acos(e)/t):n*Math.cosh(Math.acosh(e)/t),i=Math.acos(Math.min(1,e));function a(h,l){let c=h*Math.PI+i+l*(Math.PI-2*i),p=Math.asinh(Math.sqrt(Math.max(0,e**2-Math.cos(c)**2)))/t;return[n*Math.cos(c/t)*Math.cosh(p),n*Math.sin(c/t)*Math.sinh(p)]}let d=e<1?n*Math.cos(Math.floor(t/2)*Math.PI/t):null;return{bound:s,right:o,roots:r,point:a,gap:d}}function He(t){let e=0;for(;t>0&&t%3===0;)e++,t/=3;return e}var ae=["\u2205","{a}","{b}","{a,b}","{c}","{a,c}","{b,c}","{a,b,c}"],le=[0,1,2,4,3,5,6,7];function Ie(t){let e=new Set;for(let n of t){for(let r of[...e])e.add(n|r);e.add(n)}let s=[1,2,4].map(n=>[...e].filter(r=>r&n).length);return{family:e,counts:s}}var Dr={9:[1,2,4,5,7,8,10,13,16],10:[1,2,4,6,9,11,18,23,35,47]},ie=100,hs=new Map;function Zt(t){if(hs.has(t))return hs.get(t);let e=Array.from({length:ie+1},(r,o)=>Array(o).fill(1)),s=e.slice(),n=Dr[t].map(r=>{if(r>1)for(let i=r;i<=ie;i++)e[i]=[r,...e[i-r]],1+s[i-r].length<s[i].length&&(s[i]=[r,...s[i-r]]);let o=e.findIndex((i,a)=>i.length>s[a].length);return{value:r,greedy:e.slice(),optimal:s.slice(),firstFailure:o<0?null:o}});return hs.set(t,n),n}function Pe({system:t,prefix:e,amount:s}){let n=Zt(t)[e-1];return{greedy:n.greedy[s],optimal:n.optimal[s],firstFailure:n.firstFailure}}var Oe="eccles-rooted-families",At=["1","2","12","13","24","123","124"],ft=t=>"{"+[...t].join(",")+"}",Ne=t=>t.map(ft).join(", "),cn=(t,e)=>[...t].every(s=>e.includes(s));function Vr(t,e){let s=[""];for(let n of t){let r=s.map(o=>o+n);s=e===n?r:[...s,...r]}return s}var Fe=[..."1234"].map(t=>{let e=At.filter(r=>r.includes(t)),s=[...new Set(e.flatMap(r=>Vr(r,t)))].filter(r=>!At.includes(r)),n=e.filter(r=>!s.some(o=>cn(o,r)));return{i:t,members:e,roots:n,missing:s}}),Zr=["members","roots"],Re=Zr.flatMap(t=>Fe.map(e=>({...e,rule:t}))),ps=At.map(t=>t.length),Mt=ps.reduce((t,e)=>t+e,0),gs=At.map((t,e)=>e.toString(2).padStart(3,"0")),pt=gs.join("").replaceAll("0","").length;function _r({trial:t}){let e=s=>Re.map(({i:n,...r},o)=>{if(r.rule!==s)return"";let i=r[s].length;return`<td><button type="button" data-choice="trial" data-value="${o}" aria-pressed="${o===t}"
      aria-label="${n} ${s==="roots"?"roots":"belongs to"} ${i} sets">${i}</button></td>`}).join("");return`<table class="eccles-counts">
    <caption class="figure-label script-only">Choose a count</caption>
    <thead><tr><th scope="col">Element</th>${Fe.map(({i:s})=>`<th scope="col">${s}</th>`).join("")}</tr></thead>
    <tbody><tr><th scope="row">Belongs to</th>${e("members")}</tr>
      <tr><th scope="row">Roots</th>${e("roots")}</tr></tbody>
  </table>`}function Wr({trial:t}){let{i:e,rule:s,roots:n,members:r,missing:o}=Re[t],i=Math.max(...Fe.map(p=>p[s].length)),a=r.find(p=>p.length===3&&!n.includes(p)),d=s==="roots",h=Fe.find(p=>p.roots.includes(a)).i,l=d?n.length?`Remove ${h} from ${ft(a)}. The remaining pair still contains ${e}, but <strong class="figure-miss">${ft(o[0])} is missing</strong>. The only root of the triple is ${h}.`:`Element ${e} cannot root either set because <strong class="figure-miss">${ft(e)} is missing</strong>. For ${ft(a)}, the pair ${ft(o.find(p=>p.length===2))} is missing too.`:`Element ${e} appears in ${r.length===5?"five":"two"} sets, including ${ft(a)}. The only root of that triple is ${h}. Counting appearances gives equality.`,c=Mt===pt+i?`${Mt} equals ${pt} plus ${i}.`:`${Mt} exceeds ${pt} plus ${i}, which is ${pt+i}.`;return`<p>${l}</p>
    <div><span class="figure-label">Using the largest ${d?"root":"membership"} count</span>
      <span class="figure-equation" aria-hidden="true">${Mt} ${Mt>pt+i?"&gt;":"="} ${pt} + ${i}${Mt===pt+i?"":" = "+(pt+i)}</span>
      <span class="figure-transcript">${c}</span>
    </div>`}var Yr=gs.map(t=>`<span>${t.replaceAll("1","<b>1</b>")}</span>`).join(""),dn={title:"When is an element a root?",intro:"An element of a set is a root if every subset containing it belongs to the family. Each step down removes one element.",start:{trial:Re.findIndex(t=>t.rule==="roots"&&t.i==="1")},controls:_r,read:Wr,foot:`Elements 1 and 2 each root four sets. Only {1,2} has both roots, so all seven sets have a root.
    Their sizes add to ${ps.slice(0,-1).join(" + ")} + <span class="figure-term">${ps.at(-1)} = ${Mt}</span>. For seven sets, Eccles\u2019s proposed upper bound is the largest root count plus the nine ones in the binary forms of 0 through 6.
    <span class="eccles-binary" aria-hidden="true">${Yr}</span>
    <span class="figure-transcript">The counts of ones are ${gs.map(t=>t.replaceAll("0","").length).join(", ")}.</span>`,supplement:`<details class="eccles-double">
    <summary>What happens if we double the family?</summary>
    <p>Keep the original seven sets and give each a copy containing one extra element, 5. A subset occurs with 5 exactly when it occurs without 5, so each old root count doubles. The singleton {5} is missing, so 5 is never a root.</p>
    <p>The seven copies add seven extra occurrences of 5. Append a 0 and a 1 in turn to each binary number above to get 0 through 13. That gives seven extra ones too.</p>
    <dl>
      <dt>Weight</dt><dd>2 \xD7 14 + 7 = 35</dd>
      <dt>Binary ones</dt><dd>2 \xD7 9 + 7 = 25</dd>
      <dt>Root maximum</dt><dd>2 \xD7 4 = 8</dd>
    </dl>
    <p>The bound is now 25 + 8 = 33. The gap doubles from one to two.</p>
  </details>`},fs={123:[112,62],124:[288,62],13:[40,190],23:[120,190],12:[200,190],14:[280,190],24:[360,190],3:[37,318],1:[112,318],2:[288,318],4:[363,318]},gt="var(--figure-blue)",de="var(--figure-orange)",ue="var(--figure-paper)";function ln(t,e,s,n){let[r,o]=fs[t],[i,a]=fs[e],d=(h,l)=>`<path d="M${r} ${o}Q${(r+i)/2+h*(a-o)} ${(o+a)/2-h*(i-r)} ${i} ${a}" fill="none" stroke="${s}" ${l}/>`;return n?d(0,'stroke-width="2" stroke-dasharray="5 5"'):s!==gt?d(0,'stroke-width="1.5"'):[-2,-1,0,1,2].map(h=>d(h*.045,`class="eccles-ink" pathLength="100" stroke-width="${h?.9:2}"`)).join("")}function Xr(t,e,s){let[n,r]=fs[t],o=[0,29,35,51][t.length],i=e==="counted",a=e==="missing",d=e==="other",h=i?gt:d?"var(--figure-guide)":de,l=ft(t).replace(s,`<tspan font-weight="680">${s}</tspan>`);return`<g transform="translate(${n} ${r})" data-member="${t}" data-status="${e}">
    <circle r="${o}" fill="${i?gt:e==="member"?"var(--figure-implied)":ue}" stroke="${h}" stroke-width="${d?1.4:2}" ${a?'stroke-dasharray="5 4"':""}/>
    ${i?`<circle r="${o-3.5}" stroke="${ue}" fill="none" stroke-opacity=".7"/>`:""}
    <text text-anchor="middle" dominant-baseline="central" font-family="var(--serif,serif)"
      font-size="${t.length===3?27:24}" fill="${i?ue:d?"var(--figure-muted)":de}">${l}</text>
  </g>`}function ce(t,e,s,n,r=!1){return`<g transform="translate(${t} 382)">
    <circle r="8" fill="${s}" stroke="${e}" stroke-width="2" ${r?'stroke-dasharray="3 2"':""}/>
    <text x="16" dominant-baseline="central" font-family="var(--sans,sans-serif)" font-size="17" fill="var(--figure-ink)">${n}</text>
  </g>`}function un({trial:t},e){let{i:s,rule:n,roots:r,members:o,missing:i}=Re[t],a=n==="roots",d=a?r:o,h=a?[...At,...i]:At,l=$=>d.includes($)?"counted":o.includes($)?"member":i.includes($)?"missing":"other",c=[],p=[];for(let $ of h)for(let b of h){if(b.length!==$.length+1||!cn($,b))continue;let v=i.includes($)||i.includes(b);$.includes(s)?c.push(ln($,b,d.includes(b)?gt:de,v)):v||p.push(ln($,b,"var(--figure-guide)"))}let f=p.join("")+c.join("")+h.map($=>Xr($,l($),s)).join("");if(e)return[`<g transform="translate(-18 2) scale(1.09)">${f}</g>`,""];let u=a?ce(16,gt,gt,"Root")+ce(112,de,"var(--figure-implied)","Member only")+ce(272,de,ue,"Missing set",!0):ce(72,gt,gt,`Contains ${s}`)+ce(238,"var(--figure-wire)",ue,"Other set"),g=`The seven sets are ${Ne(At)}. ${s} belongs to ${Ne(o)}.`+(a?` ${s} roots ${r.length?Ne(r):"no sets"}. ${Ne(i)} ${i.length===1?"is":"are"} missing from the family.`:"");return[f+u,g]}var D="var(--figure-ink)",N="var(--figure-paper)",Y="var(--figure-blue)",j="var(--figure-orange)",Tt="var(--figure-teal)",hn="var(--figure-gold)",St="var(--figure-wire)",he="var(--figure-guide)",X=t=>Math.round(t*100)/100,pe=2*Math.PI,it=(t,e)=>Array.from({length:t},(s,n)=>e(n)).join(""),_t=(t,e)=>[X(200+e*Math.cos(t)),X(200+e*Math.sin(t))],De=([t,e],s)=>[X(200+s*t),X(200-s*e)],Z=([t,e],[s,n],r,o=1,i="")=>`<path d="M${t} ${e}L${s} ${n}" stroke="${r}" stroke-width="${o}" ${i}/>`,B=([t,e],s,n,r="")=>`<circle cx="${t}" cy="${e}" r="${X(s)}" fill="${n}" ${r}/>`,pn=(t,e,s="")=>B([200,200],t,"none",`stroke="${e}" ${s}`),E=([t,e],s,n,r=D,o="mono")=>`<text x="${t}" y="${e}" fill="${r}" text-anchor="middle" dominant-baseline="central" font-size="${n}" font-family="var(--${o}, ${o==="mono"?"monospace":o})" pointer-events="none">${s}</text>`;function fn(t,e){return Z([8,200],[392,200],he)+Z([200,8],[200,392],he)+it(e,s=>{let n=pe*s/e,r=s%4===0?9:4;return Z(_t(n,t+2),_t(n,t+r+2),St,1.15)})}function Ur(t,e,s,n){let r=e[0]-t[0],o=e[1]-t[1],i=X(Math.atan2(o,r)*360/pe),a=X(Math.hypot(r,o)-(n?11:8)),d=s?3.5:0;return`<g transform="translate(${t.join(" ")}) rotate(${i}) translate(0 ${d})">
    ${Z([5,0],[a-4,0],Y,2.2)}
    <path d="M${a} 0l-7.5 -3.8v7.6z" fill="${Y}"/>
    <path class="figure-pulse" display="none" d="M6 0H${a-4}" fill="none" pathLength="100"
      stroke="${j}" stroke-width="4" stroke-linecap="round" stroke-dasharray="0.5 104"/>
  </g>`}function Gr({k:t,round:e},s){let{sources:n,edges:r,rounds:o}=ze(t),i=o[e-1],a=[],d=Math.PI/7,h=(pe-d)/(5*t-1);for(let u=0;u<t;u++){let g=-Math.PI/2+d/2+u*5*h;for(let $=0;$<5;$++)a.push(_t(g+$*h,177));a.push(_t(g+2*h,177-h*170))}let l=r.map(([u,g])=>Z(a[u],a[g],St,1.65)).join(""),c=i.map(([u,g])=>Ur(a[u],a[g],i.some(([$,b])=>$===g&&b===u),n.includes(g))).join(""),p=a.map((u,g)=>{if(n.includes(g))return B(u,9.5,N,`stroke="${j}" stroke-width="1.8"`)+B(u,6.5,j);let $=i.some(([,b])=>b===g);return B(u,5.2,$?Y:N,`stroke="${$?Y:D}" stroke-width="1.85"`)}).join(""),f=E([200,143],"ROUND",s?19:16,Y)+E([200,204],e,70,D,"serif")+E([200,251],`${i.length} messages`,s?20:17);return[l+c+p+f,`Round ${e}. ${i.length} directed messages on ${a.length} vertices. ${t} sources are orange.`]}function Kr({strategy:t,test:e},s){let n=ot[e-1],r=s?36:34,o=s?38:69,i=l=>o+l*r,a=s?"":E([222,10],"BOB",17)+`<g transform="translate(11 222) rotate(-90)">${E([0,0],"ALICE",17)}</g>`+B([i(n.j),36],13,D)+B([36,i(n.i)],13,D)+it(10,l=>E([i(l),36],l,18,n.j===l?N:D)+E([36,i(l)],l,18,n.i===l?N:D)),d=it(10,l=>it(10,c=>{let p=i(c),f=i(l),u=ot.findIndex(m=>m.i===l&&m.j===c),g=ot[u],$=g&&!!g[t]===g.equal,b=g?$?Y:j:"var(--figure-idle)",v=g&&!s?` data-test="${u+1}"`:"";return`<g transform="translate(${p} ${f})"${v}>
      <rect x="${-r/2}" y="${-r/2}" width="${r}" height="${r}"
        fill="${b}" stroke="${N}" stroke-width="3" pointer-events="fill"/>
      ${g&&!$?`<path d="M${-r/2} ${-r/2}h12l-12 12Z" fill="${N}" pointer-events="none"/>`:""}
      ${g?E([0,0],g.equal?"=":"\u2260",23,N):""}
    </g>`})),h=s?"":`<rect x="${i(n.j)-r/2}" y="${i(n.i)-r/2}"
      width="${r}" height="${r}" fill="none" stroke="${D}" stroke-width="2" pointer-events="none"/>`;return[a+d+h,"Rows are Alice\u2019s inputs, columns are Bob\u2019s. Blue cells pass, orange cells fail. Gray cells are untested."]}function Qr({n:t,t:e},s){let n=s?166:132,r=s?"thumb-petal":"plot-petal",o=(v,m,w=1,y=0)=>`<path d="${"M"+Array.from({length:112},(M,P)=>{let[ht,nt]=on(t,v,pe*P/112);return De([ht-y,nt],w*n).join(" ")}).join("L")+"Z"}" fill="${Y}" fill-opacity="${m?.07:.14}"
      stroke="${Y}" stroke-opacity="${m?.68:1}" stroke-width="${m?1:2}"/>`,i=[e,e*.82,e*.62,e*.4],a=i.map((v,m)=>o(v,m)).join(""),d=fn(n,48),h=it(t,v=>`<use href="#${r}" transform="rotate(${v*360/t} 200 200)"/>`),l=v=>B(v,4,j,`stroke="${N}" stroke-width="1.25"`),c=s?"":l([14,17])+E([46,17],"Root",17,D,"sans")+Z([283,17],[309,17],St,1.4,'stroke-dasharray="4 4"')+E([353,19],"|z| = 1",21,D,"serif"),p=it(t,v=>{let m=_t(pe*v/t,n);return t>20?B(m,1.9,j):l(m)}),f=(1-e)**(1/t),u=(1+e)**(1/t),g=Math.floor(72/(n*(u-f))),$=(f+u)/2,b=!s&&g>=2?B([200,200],66,N,`stroke="${St}" stroke-width="1.2"`)+`<g transform="translate(0 -10)">${i.map((v,m)=>o(v,m,g,$)).join("")}
       ${l(De([1-$,0],g*n))}</g>`+E([200,242],`Zoom \xD7${g}`,16):B([200,200],2.5,D);return[`<defs><g id="${r}">${a}</g></defs>`+d+pn(n,St,'stroke-dasharray="4 4" stroke-width="1.4"')+h+p+b+c,`${t} separate regions around equally spaced roots on the unit circle at level ${e}.`]}function Jr({n:t,level:e},s){let n=s?103:75,{bound:r,roots:o,point:i,gap:a}=Be(t,e),d=n*r,h=fn(d,48),l=pn(d,j,'stroke-width="1.8" stroke-dasharray="6 4"'),c=s?"thumb-hatch":"plot-hatch",p=`<defs><pattern id="${c}" patternUnits="userSpaceOnUse" width="6" height="6" patternTransform="rotate(32)">
    <rect width="6" height="6" fill="var(--figure-pale)"/>
    <path d="M3 0V6" stroke="${Tt}" stroke-width="1" stroke-opacity=".5"/>
  </pattern></defs>`,f=60,u=y=>Array.from({length:f+1},(x,k)=>{let M=(1-Math.cos(Math.PI*k/f))/2;return De(i(y,M),n)}),g=Array.from({length:t},(y,x)=>u(x)),$=(e>1?[g.flat()]:g).map(y=>{let x=y.slice().reverse().map(([M,P])=>[M,X(400-P)]);return`<path d="M${[...y,...x].map(M=>M.join(" ")).join("L")}Z" fill="url(#${c})" stroke="${Tt}" stroke-width="2"/>`}).join(""),b=o.map(y=>B(De([y,0],n),t>6?2.8:4.4,Tt,`stroke="${N}" stroke-width="1.15"`)).join(""),v=X(200-d),m=`<g transform="rotate(-30 200 200)">
      ${Z([200,200],[200,v],j,1.6)}
      <path d="M195 ${v+9}l5 -9 5 9" fill="none" stroke="${j}" stroke-width="1.6"/>
    </g>`+E(_t(-3*Math.PI/4,d*.8),"R",s?28:23,j,"serif"),w=a===null?"":`<g transform="translate(${X(200+a*n)})">
    <rect x="-20" width="40" height="24" fill="${N}"/>
    ${E([0,12],"Gap",17,j,"sans")}
    ${Z([0,25],[0,384],j,2.2,'stroke-dasharray="2 4"')}
  </g>`;return[p+h+l+$+m+b+w,`The ${t} roots are collinear. ${e===1?"The lobes touch and reach the circle.":e<1?"The lobes separate and extend beyond the circle.":"The region lies inside the circle."}`]}function to({x:t},e){return[it(81,n=>{let r=[200+(n%9-4)*43,200+(Math.floor(n/9)-4)*43],o=n+1,i=He(o)%2===0,a=o===t||o===2*t||o===3*t,d=i?Tt:j;return e&&!a?B(r,10,i?Tt:"none",`stroke="${d}" stroke-width="2"`):(i?"":B(r,19.5,"none",`stroke="${j}" stroke-width="1.6" stroke-dasharray="3 3"`))+B(r,i?18.5:16.5,a?d:i?"var(--figure-pale)":"none")+E(r,o,e?21:18,a?N:i?D:j)}),`Numbers 1 to 81. Multiples of 3 with an odd number of factors of 3 are excluded.
    The highlighted triple is ${t}, ${2*t}, ${3*t}.`]}function eo({selected:t},e){let s=[[200,42],[54,145],[200,145],[54,255],[346,145],[200,255],[346,255],[200,358]],{family:n}=Ie(t),r="",o="";for(let a of le){for(let u of[1,2,4]){if(a&u)continue;let g=n.has(a)&&n.has(a|u);r+=Z(s[a],s[a|u],g?Y:St,g?2.25:1.35)}let d=t.includes(a),h=n.has(a)&&!d,l=e?"":` data-set="${a}"`,c=d?Y:h?"var(--figure-implied)":N,p=d?Y:h?j:St,f=d?N:h?j:"var(--figure-muted)";o+=`<g${l}>`+B(s[a],38,c,`stroke="${p}" stroke-width="1.6"${n.has(a)?"":' stroke-dasharray="4 4"'}`)+E([s[a][0],s[a][1]+2],ae[a],a===7?21:24,f,"serif")+"</g>"}let i=le.filter(a=>n.has(a)).map(a=>ae[a]);return[r+o,i.length?`The closed family contains ${i.join(", ")}.`:"The family is empty."]}function so(t){return`<defs><g id="${t}" stroke="${hn}" fill="none">
    <circle cy="3" r="49" fill="#c69a56" stroke-width="1.6"/>
    <circle r="49" fill="#f3e3b9" stroke-width="1.8"/>
    <circle r="45" stroke-width="4" stroke-dasharray="1.2 2.727"/>
    <circle r="41" fill="#fbf1d8" stroke-width="1.5"/>
    <circle r="38" stroke-width=".75"/>
    ${it(2,e=>`<g transform="rotate(${e*180})">
      <path d="M-20 -26Q-14 -31 -6 -32M6 -32Q14 -31 20 -26" stroke-width="1.2"/>
      <path d="M-3 -32L0 -35 3 -32 0 -29Z" fill="${hn}"/>
    </g>`)}
  </g></defs>`}function no(t,e){let{greedy:s,optimal:n}=Pe(t),r=e?"thumb-coin":"plot-coin";function o(h,l,c,p){let f=[];for(let w of h)h.length>4&&f.at(-1)?.value===w?f.at(-1).count++:f.push({value:w,count:1});let u=e?190:Math.min(140,400/f.length),g=l+(e?100:96),$=`${h.length} coin${h.length===1?"":"s"}`,b=e?"":E([55,l+18],c,18)+Z([110,l+18],[267,l+18],he)+E([333,l+18],$,20,p),v=f.map(({value:w,count:y},x)=>{let k=200+(x-(f.length-1)/2)*u,M=Math.min(u*.38,e?72:y>1?39:50),P=X(M*(.87+.03*Math.log2(w+1))/50),ht=`<use href="#${r}"/>`,nt=Math.min(3,y-1),T=it(nt,A=>`<use href="#${r}" y="${(nt-A)*5}"/>`),S=w>=10?44:56;return(x?E([k-u/2,g],"+",e?34:24,D):"")+`<g transform="translate(${k} ${g})">
        <g class="figure-coin" style="--coin-index:${x}">
          <g transform="scale(${P})">${T}${ht}
            <text text-anchor="middle" y="${w>=10?15:19}" font-size="${S}" font-weight="550"
              font-family="var(--serif, serif)" fill="#54330e">${w}</text>
          </g>
          ${y>1?E([0,62],`\xD7${y}`,19):""}
        </g>
      </g>`}).join(""),m=f.map(({value:w,count:y})=>y>1?`${y} \xD7 ${w}`:w).join(" + ");return{shapes:b+v,description:`${$}, ${m}`}}let i=o(s,0,"GREEDY",s.length>n.length?j:Tt),a=o(n,e?200:175,"OPTIMAL",Tt),d=e?Z([-55,200],[158,200],he)+E([200,200],"=",35)+Z([242,200],[455,200],he):"";return[so(r)+i.shapes+d+a.shapes,`Make ${t.amount}. Greedy uses ${i.description}. One optimal payment uses ${a.description}.`]}var ro={[Oe]:un,[Se]:Gr,[Le]:Kr,[Ee]:Qr,[je]:Jr,[qe]:to,[Ce]:eo,[Vt]:no};function $s(t,e,s=!1){let[n,r]=ro[t](e,s);return`<svg xmlns="http://www.w3.org/2000/svg" ${s?`aria-hidden="true" viewBox="0 0 600 400" preserveAspectRatio="xMidYMid ${t===Vt?"meet":"slice"}"`:`role="img" aria-label="${r}" viewBox="0 0 400 ${t===Vt?350:400}"`} focusable="false" class="figure-${s?"thumbnail":"drawing"}">
    <g${s?' transform="translate(100)"':""}>${n}</g>
  </svg>`}var Et=[0,10,30],Ve=.9,bn=t=>Math.abs(t)<Ve?Math.exp(-t*t/(Ve**2-t*t)):0,ms=[-1,1,1],bs=[[0,1],[0,2],[1,2]].map(([t,e])=>({i:t,j:e,position:(Et[t]+Et[e])/2,distance:Et[e]-Et[t]}));function oo(t){return[ms.length,...bs.map(({i:e,j:s,position:n})=>2*ms[e]*ms[s]*(n===20?t:1))]}var Wt=240,vn=2/(3*Math.PI);function io(){let t=Array.from({length:128},(r,o)=>(o+.5)*Ve/128),e=t.map(r=>bn(r)**2),s=e.reduce((r,o)=>r+o,0),n=Array.from({length:Wt+1},(r,o)=>{let i=(2*o/Wt-1)*Math.PI/5,a=e.reduce((d,h,l)=>d+h*Math.cos(2*i*t[l]),0)/s;return{p:i,envelope:a}});return bs.map(r=>({...r,points:n.map(({p:o,envelope:i})=>({p:o,value:vn*i*Math.cos(r.distance*o)}))}))}var Yt=t=>Math.round(10*t)/10,Lt=(t,e,s,n=22,r="var(--figure-ink)")=>`<text x="${Yt(t)}" y="${e}" text-anchor="middle" dominant-baseline="central" font-size="${n}" fill="${r}">${s}</text>`;function ao(){let t=s=>Yt(32+11.2*s),e=Array.from({length:49},(s,n)=>{let r=Ve*(n/24-1);return`${Yt(r*11.2)},${Yt(-32*bn(r))}`}).join(" ");return'<path d="M12 58H388" stroke="var(--figure-guide)"/>'+Et.map(s=>`<path data-packet="${s}" d="M${e}" transform="translate(${t(s)} 58)" fill="var(--figure-blue)"/>`+Lt(t(s),12,s)).join("")+bs.map(({i:s,j:n,position:r,distance:o})=>{let i=12+o**2*.045;return`<path d="M${t(Et[s])} 58Q${t(r)} ${58+i*2} ${t(Et[n])} 58" stroke="var(--figure-wire)" stroke-width="1.25" fill="none"/>
        <g paint-order="stroke" stroke="var(--figure-paper)" stroke-width="8">${Lt(t(r),58+i,r,22,"var(--figure-blue)")}</g>`}).join("")}function gn(t,e,s){let{distance:n,position:r,points:o}=t,i=p=>Yt(p*336/Wt),a=p=>Yt(-27*(p/vn)**(e?2:1)),d=Wt*5/(2*n),h=[0];if(!e)for(let p=d/2;p<Wt;p+=d)h.push(p);h.push(Wt);let l=["",""];for(let p=0;p<h.length-1;p++){let f=h[p],u=h[p+1],g=`M${i(f)} 0L`;for(let $=f;$<=u;$++)g+=`${i($)},${a(o[$].value)} `;l[p%2]+=g+"V0Z"}let c=l.map((p,f)=>{if(!p)return"";let u=`wigner-${s?"plate":"plot"}-${r}-${e?"square":f}`;return`<g class="wigner-${f?"trough":"crest"}" stroke="currentColor" fill="currentColor">
      <path d="${p}" id="${u}" fill-opacity=".09" stroke-width="1.35"/>
      ${[.2,.4,.6,.8].map(g=>`<use href="#${u}" transform="scale(1 ${g})"/>`).join("")}
    </g>`}).join("");return`<g class="wigner-${e?"square":"signed"}" data-midpoint="${r}">${c}
    <circle class="wigner-crest" cx="168" cy="-27" r="3.5" fill="currentColor"/></g>`}var yn="Packets at 0, 10 and 30 give interference at 5, 15 and 20. As momentum runs from \u2212\u03C0/5 to \u03C0/5, the signed patterns make two, six and four oscillations respectively.";function wn(t=!1){let e=io().map((o,i)=>`<g transform="translate(44 ${161+73*i})">
    ${Lt(-28,0,o.position,23,"var(--figure-blue)")}
    <path d="M0 0H336" stroke="var(--figure-guide)"/>${gn(o,!1,t)}${t?"":gn(o,!0,!1)}
  </g>`).join(""),s="var(--figure-muted)",n=Lt(44,358,"\u2212\u03C0/5",19,s)+Lt(212,358,"0",19,s)+Lt(380,358,"\u03C0/5",19,s)+Lt(212,386,"Momentum",18,s);return`<svg xmlns="http://www.w3.org/2000/svg" ${t?'class="figure-thumbnail" aria-hidden="true" viewBox="0 0 600 400"':`class="figure-drawing" role="img" aria-label="${yn}" viewBox="0 0 400 400"`} focusable="false">
    <g font-family="var(--serif,serif)" transform="${t?"translate(70 0) scale(1.15)":"translate(0 0)"}">
      ${ao()}<path d="M212 131V340" stroke="var(--figure-wire)" stroke-dasharray="3 5"/>
      ${e}${t?"":n}
    </g>
  </svg>`}function $n(t,e,s){return`<fieldset class="figure-controls wigner-switch">
    <legend class="figure-label">${e}</legend><div class="figure-choices">
      ${s.map(([n,r],o)=>`<label><input type="radio" name="wigner-${t}" value="${n}" ${o?"":"checked"}><span>${r}</span></label>`).join("")}
    </div>
  </fieldset>`}function mn(t){let e=oo(t),s=e.reduce((o,i)=>o+i,0),n=e.map((o,i)=>{let a=i?(o<0?" \u2212 ":" + ")+Math.abs(o):o;return i===e.length-1?`<span>${a}</span>`:a}).join(""),r=(s<0?"\u2212":"+")+"1/"+9/Math.abs(s);return`<div class="wigner-verdict" data-sign="${t}">
    <div class="figure-equation" aria-hidden="true">
      <span class="wigner-ratio"><span>${n}</span><span>9</span></span> = <strong>${r}</strong>
    </div>
    <p><span class="figure-transcript">${s<0?"Negative one third.":"Positive one ninth."} </span>
      ${t===1?"The original state gives a valid probability.":"A negative probability rules out a physical state."}
      <span class="wigner-signed">${t===1?"Negative values of F are allowed.":"At 20 the center peak becomes a trough."}</span>
      <span class="wigner-square">Both signs give exactly the same square.</span>
    </p>
  </div>`}function lo(){return`<div class="figure-workspace wigner-workspace">
    <div class="figure-plot">${wn()}</div>
    <div class="figure-pane">
      ${$n("sign","Sign at midpoint 20",[["original","Original"],["reverse","Reversed"]])}
      ${$n("view","Plot",[["signed","Function F"],["square","Square F\xB2"]])}
      <div class="figure-reading" aria-live="polite" aria-atomic="true">
        <span class="figure-label">Predicted probability</span>
        ${mn(1)}${mn(-1)}
      </div>
    </div>
  </div>`}function co(t){let e=()=>{let s=t.querySelector('[value="square"]').checked,n=t.querySelector('[value="reverse"]').checked,r=s?"The squared curves are unchanged by reversal.":n?"At zero momentum, 5 and 15 have peaks while 20 has a trough.":"All three curves peak at zero momentum.";t.querySelector(".figure-drawing").setAttribute("aria-label",yn+" "+r)};t.addEventListener("change",e),e()}var vs={id:"wigner-inner-interference",title:"A sign the square cannot see",intro:"Three identical packets at 0, 10 and 30 interfere in pairs. The curves trace their midpoint patterns as momentum changes.",plate:()=>wn(!0),workspace:lo,mount:co,foot:'The test state combines the packets with weights <span class="figure-term">(\u22121, 1, 1)/\u221A3</span> in position order. The three packet terms give 3/9. At 5 and 15 the two test signs disagree, so each pair subtracts 2/9. At 20 the signs agree. That pair contributes +2/9 originally and \u22122/9 after reversal.',supplement:`<details class="wigner-proof">
    <summary>Why does the identity survive?</summary>
    <p>The identity says that convolving F with itself at position <var>x</var> and momentum <var>p</var> gives \u03C0/2 times F(<var>x</var>/2, <var>p</var>/2)\xB2. Both choices of sign pass this test.</p>
    <p>Each of the six strips extends less than one unit to either side of its center. They never overlap, so reversing one strip leaves F\xB2 unchanged everywhere. In the convolution, the cross-interference formula pairs each surviving sign either with itself or, for a diagonal term, with another diagonal sign. Every such product is +1.</p>
    <p>For these samples we normalize the smooth packet exp(\u2212t\xB2/(0.9\xB2 \u2212 t\xB2)) on |t| &lt; 0.9 and set it to zero elsewhere. For packets a distance <var>d</var> apart, the original midpoint curve is 2 cos(<var>dp</var>)/(3\u03C0) times the average of cos(2<var>pt</var>) under the squared packet density. Each plot uses its own peak height as the unit. The probability follows exactly from the packet coefficients.</p>
  </details>`};var uo=[.65,1.25,4.1],H=10,ws=t=>1-t*(1-t),xn=t=>2*t-1,ys=1e-10;function _e(t,e=.5){if(!Number.isFinite(t)||!Number.isFinite(e)||!(0<e&&e<1))throw new RangeError("Invalid launch");let s=[],n=[],r=e,o=t;for(let i=0;i<H;i++){let a=0;for(;a<1;){let d=ws(a)-r,h=o-xn(a),l=h*h-4*d,c=o<0?-r/o:1/0,p=1-a;if(h>0&&Math.abs(l)<=ys&&h/2<=Math.min(c,p))throw new RangeError("Grazing contact");let f=h>0&&l>0?2*d/(h+Math.sqrt(l)):1/0,u=Math.min(c,f);if(Math.abs(u-p)<=ys)throw new RangeError("Collision at a period boundary");if(u>p){r+=o*p;break}if(!(u>ys)||s.length>1e3)throw new RangeError("Unresolved flight");a+=u;let g=u===f;r=g?ws(a):0;let $=g?xn(a):0,b=2*$-o,v={time:i+a,phase:a,x:r,moving:g,wall:$,before:o,after:b};g&&(v.relative=o-$,v.selected=v.relative>0&&v.relative<1,n.push(v)),s.push(v),o=b}}return{speed:t,start:e,events:s,hits:n}}function We(t,e){if(!(e>=0&&e<=H))throw new RangeError("Time outside the plotted interval");let s=t.events.findLast(a=>a.time<=e),n=s?s.after:t.speed,r=(s?.x??t.start)+n*(e-(s?.time??0)),o=e%1,i=t.hits.findLastIndex(a=>a.time<=e);return{time:e,phase:o,x:r,velocity:n,length:ws(o),index:i}}var I="var(--figure-blue)",Ze="var(--figure-orange)",Ut="var(--figure-paper)",Mn="var(--figure-wire)",Ye="var(--figure-guide)",$t=44,Ue=300,K=13,at=t=>Math.round(t*100)/100,z=(t,e=3)=>t.toFixed(e).replace("-","\u2212"),Ge=(t,e)=>Array.from({length:t},(s,n)=>e(n)).join(""),F=(t,e=I,s=1,n="")=>`<path d="${t}" stroke="${e}" stroke-width="${s}" fill="none" ${n}/>`,Xt=(t,e,s,n=18,r="middle",o=I)=>`<text x="${t}" y="${e}" text-anchor="${r}" dominant-baseline="central" fill="${o}" font-size="${n}">${s}</text>`;function kn(){let t=Ge(25,s=>`M7 ${-27+2.5*s}l7 -4`),e=[-22,22].map(s=>`<circle cx="10.5" cy="${s}" r="3.3" fill="${Ut}" stroke="${I}" stroke-width="1.1"/>`+F(`M8 ${s+1.8}l5 -3.6`)).join("");return`<path d="M1 -37H15L20 -31V31L15 37H1Z" stroke="${I}" stroke-width="1.5" fill="${Ut}"/>`+F("M2 -37V37M5 -37V37M16 -34V34M6 -33H16M6 33H16",I,1.4)+F(t,I,.9)+e+F("M18 -30V30",I,1.5)}function ho(){let t=Ge(13,e=>{let s=-9+e*1.7,n=at(Math.sqrt(K**2-s**2));return F(`M-${n} ${at(s)}Q0 ${at(s+(K-Math.abs(s))*.7)} ${n} ${at(s)}`,I,.55+e*.095)});return`<circle r="${K}" fill="${Ut}" stroke="${I}" stroke-width="1.45"/>
    <g transform="rotate(-36)">${t}</g><circle cx="-4" cy="-5" r="3.6" fill="${Ut}"/>`}var An=t=>at($t+Ue*t.length),Tn=t=>at($t+Ue*t.x),Sn=t=>t.velocity>0?1:-1,Ln=t=>{let e=Ue*(t.velocity>0?t.length-t.x:t.x),s=at(Math.min(e+5,37+4*Math.abs(t.velocity)));return s<27?"":`M19 0H${s}m-7 -4 7 4 -7 4`};function po(t){let e=An(t),s=($t+e)/2,n=Ge(41,r=>`M${$t+r*Ue/40} 112v${r%10===0?9:r%2?3:5}`);return`<g stroke-linecap="round">
    <g data-width transform="translate(${s} 16)">
      ${Xt(0,0,"\u2113 = "+z(t.length),19)}
    </g>
    <g transform="translate(${$t} 16) scale(${t.length} 1)" data-bracket>
      ${F("M0 9V-5M0 0H81M219 0H300M300 -5V9M8 -3L0 0 8 3M292 -3L300 0 292 3",I,1.25)}
    </g>
    ${F("M11 68H393M11 72H393",Ye,.85)}
    ${F("M11 112H389"+n,Mn,1)}
    ${F("M44 31V106M269 31V106M344 31V106",Ye,.95,'stroke-dasharray="2 4"')}
    <g transform="translate(${$t-K} 70) scale(-1 1)">${kn()}</g>
    <g transform="translate(${e+K} 70)" data-piston>
      ${kn()}
    </g>
    <g data-rod transform="translate(${e+K+20} 70) scale(${396-e-K-20} 1)">
      ${F("M0 -6H1M0 -3H1M0 2H1M0 4H1M0 6H1",I,1.15,'stroke-linecap="butt"')}
    </g>
    ${F("M395 54V86M398 56V84",I,1.6)}
    <g transform="translate(${Tn(t)} 70)" data-particle>
      ${ho()}
      <g data-heading transform="scale(${Sn(t)} 1)">${F(Ln(t),I,2)}</g>
      <path d="M-4 36H4L0 41Z" fill="${I}"/>
    </g>
  </g>`}function fo(t,e,s){let n=s?46:36,r=s?556:381,o=s?380:346,i=s?199:175,a=f=>at(n+(r-n)*f),d=f=>at(o-(f+1)*(o-i)/9),h=s?"":Xt(n,147,"Incoming velocity",19,"start")+Xt(r,147,"0 &lt; u &lt; 1",18,"end",Ze)+`<path d="M294 147l6 -6 6 6 -6 6Z" fill="${Ze}"/>`+[0,.5,1].map(f=>Xt(a(f),364,f,17)).join("")+Xt((r+n)/2,388,"Phase at impact",19),l=[-1,0,2,4,6,8].map(f=>F(`M${n} ${d(f)}H${r}`,f===0?Mn:Ye,f===0?1.2:.8)+(s?"":Xt(n-9,d(f),f<0?"\u22121":f,16,"end"))).join("")+Ge(5,f=>F(`M${a(f/4)} ${i}V${o}`,Ye,.8,f%2?'stroke-dasharray="2 4"':"")),c=`M${n} ${d(-1)}L${r} ${d(1)}V${d(2)}L${n} ${d(0)}Z`,p=t.hits.map((f,u)=>{let g=f.selected?Ze:I,$=s?6.5:4.7,b=f.selected?`<path d="M0 -${$+1}L${$+1} 0 0 ${$+1} -${$+1} 0Z"/>`:`<circle r="${$}"/>`;return`<g transform="translate(${a(f.phase)} ${d(f.before)})" data-hit="${u}" stroke="${g}" stroke-width="1.8" fill="${u<=e.index?g:Ut}">
      ${b}<circle class="fermi-focus" r="${$+5}" stroke-width="1.3" fill="none" visibility="${u===Math.max(0,e.index)?"visible":"hidden"}"/>
      ${s?"":'<circle r="10" stroke="none" fill="transparent"/>'}
    </g>`}).join("");return`<g>${h}${l}
    <path d="${c}" fill="var(--figure-implied)" stroke="${Ze}" stroke-width="1.1" stroke-dasharray="3 4"/>
    ${p}
  </g>`}function En(t,e,s=!1){let n=Math.max(0,e.index)+1,r=t.hits.flatMap((i,a)=>i.selected?[a+1]:[]).join(" and ");return`${s?"Playback in progress.":`Time ${z(e.time)}. Position ${z(e.x)}, velocity ${z(e.velocity)}. The right wall is at ${z(e.length)}.`} The plot shows incoming velocity against phase. Hits ${r} of ${t.hits.length} are in the window. The ring marks hit ${n}.`}var Xe=1.25,jt=4.5;function xs(t,e,s=!1){return`<svg xmlns="http://www.w3.org/2000/svg" ${s?'class="figure-thumbnail" aria-hidden="true" viewBox="0 0 600 400"':`class="figure-drawing" role="img" aria-label="${En(t,e)}" viewBox="0 0 400 400"`} focusable="false" font-family="var(--serif,serif)">
    <g transform="${s?"translate(21 0) scale(1.4)":"translate(0 0)"}">${po(e)}</g>
    ${fo(t,e,s)}
  </svg>`}function jn(t,e){let s=Math.max(0,e),n=t.hits[s],r=n.before<0?"The wall catches the particle moving left.":n.after>0?"The particle keeps moving right after the hit.":n.wall<0?"The approaching wall speeds the particle up.":"The retreating wall slows the particle down.";return`<div class="figure-label"><span>${e<0?"Next":"Last"} hit \xB7 ${s+1} of ${t.hits.length}</span><span>t = ${z(n.time)}</span></div>
    <div class="figure-metrics">
      <div><span class="figure-label">Phase</span><strong>${z(n.phase)}</strong></div>
      <div><span class="figure-label">Relative speed</span><strong>${z(n.relative)}</strong></div>
    </div>
    <p><b class="${n.selected?"fermi-inside":"figure-pass"}">${n.selected?"In":"Outside"} the window.</b> ${r}
      Particle velocity changes from ${z(n.before,2)} to ${z(n.after,2)}.</p>`}function go(){let t=_e(Xe),e=We(t,jt);return`<div class="figure-workspace fermi-workspace">
    <div class="figure-plot">${xs(t,e)}</div>
    <div class="figure-pane">
      <fieldset class="figure-controls" aria-label="Particle motion" disabled>
        <div class="figure-field" role="group" aria-label="Starting speed">
          <span class="figure-label">Starting speed</span>
          <div class="figure-choices">${uo.map(s=>`<button type="button" data-speed="${s}" aria-pressed="${s===Xe}">${z(s,2)}</button>`).join("")}</div>
        </div>
        <label class="figure-field">
          <span class="figure-label"><span>Time in periods</span><span data-display="clock">${z(jt,2)} / ${H}</span></span>
          <input type="range" min="0" max="${H}" step="any" value="${jt}" aria-label="Time in periods"
            aria-valuetext="${z(jt)} periods" style="--progress:${100*jt/H}%">
        </label>
        <div class="fermi-actions script-only">
          <button type="button" data-prev>Prev hit</button>
          <button type="button" data-play class="figure-play">Play</button>
          <button type="button" data-next>Next hit</button>
        </div>
      </fieldset>
      <div class="figure-reading" aria-live="polite" aria-atomic="true">${jn(t,e.index)}</div>
      <button type="button" class="figure-advance script-only" data-window disabled>First hit in the window</button>
    </div>
  </div>`}function $o(t){let e=T=>t.querySelector(T),s=e(".figure-controls"),n=e(".figure-plot"),r=e('[type="range"]'),o=e("[data-display]"),i=e("[data-prev]"),a=e("[data-next]"),d=e("[data-play]"),h=e(".figure-reading"),l=e("[data-window]"),c=matchMedia("(prefers-reduced-motion: reduce)"),p=t.closest("dialog"),f=_e(Xe),u=jt,g,$,b,v=!1;function m(){let T=e(".figure-drawing"),S=e("[data-particle]"),C=e("[data-piston]"),A=e("[data-rod]"),V=e("[data-heading]"),cs=V.firstElementChild,Js=e("[data-width]"),Pr=e("[data-bracket]"),Nr=[...n.querySelectorAll("[data-hit]")],oe;return rt=>{let Te=An(rt);S.setAttribute("transform",`translate(${Tn(rt)} 70)`),C.setAttribute("transform",`translate(${Te+K} 70)`),A.setAttribute("transform",`translate(${Te+K+20} 70) scale(${396-Te-K-20} 1)`),V.setAttribute("transform",`scale(${Sn(rt)} 1)`),cs.setAttribute("d",Ln(rt)),Pr.setAttribute("transform",`translate(${$t} 16) scale(${rt.length} 1)`),Js.setAttribute("transform",`translate(${($t+Te)/2} 16)`),w(Js.firstElementChild,"\u2113 = "+z(rt.length)),T.setAttribute("aria-label",En(f,rt,v)),oe!==rt.index&&(oe=rt.index,Nr.forEach((ds,tn)=>{ds.setAttribute("fill",tn<=oe?ds.getAttribute("stroke"):Ut),ds.querySelector(".fermi-focus").setAttribute("visibility",tn===Math.max(0,oe)?"visible":"hidden")}),h.innerHTML=jn(f,oe),w(l,y().label))}}function w(T,S){T.textContent!==S&&(T.textContent=S)}function y(){let T=f.hits.find(C=>C.selected),S=f.hits.find(C=>C.selected&&C.time>u)??T;return{time:S.time,label:S===T?"First hit in the window":"Next hit in the window"}}let x=m();function k(T){u=Math.max(0,Math.min(H,T));let S=We(f,u);x(S),r.value=u,r.setAttribute("aria-valuetext",z(u)+" periods"),r.style.setProperty("--progress",100*u/H+"%"),w(o,z(u,2)+" / "+H),i.disabled=u===0,a.disabled=u===H;let C=f.hits[0].time<u,A=f.hits[S.index+1];w(i,C?"Prev hit":"Start"),w(a,A?"Next hit":"End"),w(d,v?"Pause":u===H?"Replay":"Play"),d.toggleAttribute("data-playing",v)}function M(){v&&(v=!1,cancelAnimationFrame(g),clearTimeout($),b?.disconnect(),document.removeEventListener("visibilitychange",M),window.removeEventListener("pagehide",M),p?.removeEventListener("close",M),c.removeEventListener("change",M),h.setAttribute("aria-live","polite"),k(u))}function P(T){M(),k(T)}function ht(){u===H&&k(0),v=!0,h.setAttribute("aria-live","off"),k(u),document.addEventListener("visibilitychange",M),window.addEventListener("pagehide",M),p?.addEventListener("close",M),c.addEventListener("change",M),"IntersectionObserver"in window&&(b=new IntersectionObserver(([A])=>{A.isIntersecting||M()}),b.observe(n));let T=performance.now();function S(A=performance.now()){if(!v||!t.isConnected||document.hidden||p&&!p.open)return M();let V=c.matches?f.hits.find(cs=>cs.time>u)?.time??H:u+Math.max(0,A-T)/2e3;if(T=A,V>=H)return P(H);k(V),C()}function C(){c.matches?$=setTimeout(S,1100):g=requestAnimationFrame(S)}C()}r.addEventListener("input",()=>P(r.valueAsNumber)),l.addEventListener("click",()=>P(y().time)),i.addEventListener("click",()=>P(f.hits.findLast(T=>T.time<u)?.time??0)),a.addEventListener("click",()=>P(f.hits.find(T=>T.time>u)?.time??H)),d.addEventListener("click",()=>v?M():ht()),n.addEventListener("click",({target:T})=>{let S=T.closest("[data-hit]");S&&P(f.hits[S.dataset.hit].time)});let nt=[...s.querySelectorAll("[data-speed]")];for(let T of nt)T.addEventListener("click",()=>{M();let S=Number(T.dataset.speed);if(S!==f.speed){for(let C of nt)C.setAttribute("aria-pressed",C===T);f=_e(S),n.innerHTML=xs(f,We(f,0)),x=m(),k(0)}});l.disabled=!1,s.disabled=!1,k(u)}var ks={id:"fermi-ulam-bernoulli-returns",title:"A particle between two walls",intro:"The particle starts halfway across a unit gap, moving right. The right wall slides in and out ten times. Each mark is one hit on that wall. Filled marks have already happened.",plate(){let t=_e(Xe);return xs(t,We(t,jt),!0)},workspace:go,mount:$o,foot:'At phase <var>s</var> the gap is <span class="figure-term">\u2113 = 1 \u2212 s + s\xB2</span>. Diamonds mark hits with relative speed <var>u</var> between 0 and 1. The ring identifies the hit shown. Measurements are rounded. This finite example illustrates the return rule in an AI-reviewed preprint with no formal verification or human peer review.',supplement:`<details class="fermi-note">
    <summary>How is a collision calculated?</summary>
    <p>Rightward velocities are positive. Phase <var>s</var> is time since the period began. At phase <var>s</var> the sliding wall moves at <span class="figure-term">w = 2s \u2212 1</span>. If the particle arrives at velocity <var>v</var>, it approaches the wall at <span class="figure-term">u = v \u2212 w</span> and leaves at velocity <span class="figure-term">2w \u2212 v</span>. The fixed wall just reverses the velocity.</p>
    <p>For example, starting at speed 0.65 gives a first hit at phase 0.4. The wall moves at \u22120.2, so the relative speed is 0.85 and the outgoing velocity is \u22121.05. None of the three runs grazes the wall or hits it at a restart.</p>
    <p>Playback slows the motion to two seconds per period. With reduced motion, it steps through individual hits. A finite list of speeds cannot establish the paper\u2019s statistical conclusions.</p>
  </details>`};var Gt=[[0,0],[6,0],[6,6],[3,9],[1,9],[0,6]],Ms=Gt.map(([t,e],s)=>{let[n,r]=Gt[(s+1)%Gt.length];return[n-t,r-e]}),$e=["base","right wall","right slope","top","left slope","left wall"],As=([t,e],[s,n])=>t*n-e*s;function mo(t,e){let s=Ms[e.side];if(As(Ms[t.side],s)<=0)throw Error("Expected a positive pair of sides");for(let[n,r]of Ms.entries()){let o=As(r,s);if(o>=0)continue;let[i,a]=Gt[n],d=As([t.x-300*i,t.y-300*a],s);if(d<=300*o||d>=0)continue;let h=300*i+d*r[0]/o,l=300*a+d*r[1]/o;if(!Number.isSafeInteger(h)||!Number.isSafeInteger(l))throw Error("Off the exact grid");return{x:h,y:l,side:n}}throw Error("The chord hits a corner")}function qn(t){let e={x:t,y:0,side:0},s={x:6*300,y:2*300,side:1},n=[e,s],r=(o,i)=>o.x===i.x&&o.y===i.y;for(let o=1;o<=84;o++)if(n.push(mo(n[o-1],n[o])),r(n[o],e)&&r(n[o+1],s))return n.slice(0,o);throw Error("No return within the certified bound")}var U="4.50",ge="4.51",O={[U]:qn(450*3),[ge]:qn(451*3)},be=(t,e)=>[0,1,2].map(s=>t[(e+s)%t.length]),Q=O[U].length,Ts=[...O[ge],O[ge][0]].flatMap((t,e)=>{let s=O[ge][(e+1)%O[ge].length];return t.side===0&&s.side===1?[{step:e,x:t.x,y:s.y}]:[]}),zn=(t,e)=>e===0?t:zn(e,t%e);function Cn(t){if(t%300===0)return String(t/300);if(t%3===0)return(t/300).toFixed(2);let e=zn(t,300);return`${t/e}/${300/e}`}var bo=(t,e)=>`(${Cn(t)}, ${Cn(e)})`,Kt=t=>bo(t.x,t.y),mt="var(--figure-blue)",lt="var(--figure-orange)",Ke="var(--figure-paper)",Bn="var(--figure-ink)",Hn="var(--figure-guide)",Ct=(t,e)=>t.map(e).join(""),Qe=40,qt=([t,e])=>[40+Qe*t,396-Qe*e],fe=t=>qt([t.x/300,t.y/300]),In=t=>[390+100*Qe*(t.x-1350)/300,213-100*Qe*(t.y-600)/300],zt=([t,e])=>`${+t.toFixed(2)} ${+e.toFixed(2)}`,me=(t,e)=>`M${zt(t)}L${zt(e)}`;function Pn([t,e],[s,n],r=1){let o=Math.atan2(n-e,s-t)*180/Math.PI;return`<path d="M-6 -5L6 0L-6 5L-3 0Z" fill="currentColor"
    transform="translate(${zt([(t+s)/2,(e+n)/2])}) rotate(${o.toFixed(3)}) scale(${r})"/>`}function vo(){let t=Gt.map(n=>zt(qt(n))).join(" "),e=[1,2,3,4,5].map(n=>me(qt([n,0]),qt([n,Math.min(9,12-n)]))),s=[1,2,3,4,5,6,7,8].map(n=>me(qt([Math.max(0,(n-6)/3),n]),qt([Math.min(6,12-n),n])));return`<polygon points="${t}" fill="${mt}" fill-opacity=".046"/>
    <path d="${e.join("")}${s.join("")}" stroke="${Hn}" stroke-width="1" opacity=".58"/>
    <polygon points="${t}" fill="none" stroke="${Bn}" stroke-width="2.4"/>`}function yo(){let t=Ts.map(In);return`<g text-anchor="middle" font-family="var(--serif,serif)" fill="${Bn}">
    <text x="390" y="74" font-size="26"><tspan font-style="italic">(x, y)</tspan> \xD7100</text>
    <path d="M390 150V276 M340 213H440" stroke="${Hn}" stroke-width="1.5" stroke-dasharray="4 5"/>
    <path d="M${t.map(zt).join("L")}" stroke="${lt}" stroke-width="1.9" fill="${lt}" fill-opacity=".062"/>
    <g color="${lt}">${Ct(t.slice(1),(e,s)=>Pn(t[s],e))}</g>
    ${Ct(t.slice(0,-1),e=>`<g transform="translate(${zt(e)})"><circle r="8" fill="${Ke}"/><circle r="5.6" fill="${lt}"/></g>`)}
    <circle cx="390" cy="213" r="6.5" fill="${mt}" stroke="${Ke}" stroke-width="2"/>
    <g font-size="25" fill="${lt}">
      <text x="390" y="136">7</text><text x="318" y="221">14</text>
      <text x="390" y="302">21</text><text x="471" y="221" font-size="23">0, 28</text>
    </g>
  </g>`}var wo=[[0,24],[24,2],[18,-17],[0,-20],[-20,-8],[-21,2]];function Nn(t,e){let s=O[t],n=be(s,e),[r,o,i]=n,a=g=>qt(Gt[g%6]),d=Math.floor(e/Q),h=t===U?{x:s[0].x,y:s[1].y}:Ts[d],l=In(h),c=fe(r),p=fe(i),f=Math.floor(e/Q)*Q;return`<path d="${Ct(Array.from({length:Q},(g,$)=>f+$),g=>{let[$,,b]=be(s,g);return me(fe($),fe(b))})}" fill="none" stroke="${mt}" stroke-width="1.8" opacity=".40"/>
    <path d="${me(a(o.side),a(o.side+1))}" stroke="${lt}" stroke-width="5.6"/>
    <path data-hx-chord d="${me(c,p)}" stroke="${mt}" stroke-width="4" pathLength="1"/>
    <g color="${mt}">${Pn(c,p,1.8)}</g>
    ${Ct(n,(g,$)=>{let[b,v]=wo[g.side],m=$===1?lt:mt;return`<g data-hx-point="${"ABC"[$]}" transform="translate(${zt(fe(g))})">
        <circle r="11" fill="${Ke}"/>
        ${$===1?`<rect x="-7" y="-7" width="14" height="14" fill="${m}"/>`:`<circle r="7" stroke="${m}" fill="${$===0?Ke:m}" stroke-width="3"/>`}
        <text x="${b}" y="${v}" font-family="var(--serif,serif)" font-size="26" font-weight="550" font-style="italic"
          fill="${m}" dominant-baseline="central" text-anchor="middle">${"ABC"[$]}</text>
      </g>`})}
    <circle data-hx-visit cx="${l[0]}" cy="${l[1]}" r="12" stroke="${t===U?mt:lt}" stroke-width="2.8" fill="none"/>
    <text x="390" y="351" font-size="20" text-anchor="middle" fill="var(--figure-muted)"
      font-family="var(--mono,monospace)">Step ${d*Q}</text>
    <text x="390" y="386" text-anchor="middle" font-family="var(--serif,serif)" font-size="25"
      fill="${t===U?mt:lt}">${Kt(h)}</text>`}function Fn(t,e){let[s,n,r]=be(O[t],e);return`Step ${e}. A ${Kt(s)} on the ${$e[s.side]}, B ${Kt(n)} on the ${$e[n.side]}. The parallel chord from A ends at C ${Kt(r)} on the ${$e[r.side]}.`}function On(t=!1){return`<svg xmlns="http://www.w3.org/2000/svg" ${t?'class="figure-thumbnail" aria-hidden="true" viewBox="0 0 600 400"':`class="figure-drawing" role="img" aria-label="${Fn(U,0)}" viewBox="0 0 500 440"`} focusable="false">
    <g transform="${t?"translate(75 2) scale(.9)":"translate(0 0)"}">
      ${vo()}${yo()}<g data-hx-motion>${Nn(U,0)}</g>
    </g></svg>`}function xo(t,e){if(e===O[t].length)return"Both starting points are back in order. This is the first return.";if(e===0)return t===U?"At step seven this pair returns to the center of the inset.":"A starts 0.01 farther right. Check both points after seven steps.";if(e===7)return"A is 0.01 left of its starting point and B is 1/75 higher.";if(e===14)return"B is back at its starting point. A is still 0.02 to the left.";if(e===21)return"A is 0.01 left of its start and B is 1/75 lower. One lap to go.";let[,s]=be(O[t],e),n=["right","up","up and left","left","down and left","down"][s.side];return`The ${$e[s.side]} through B sets the direction. From A, go ${n} to reach C.`}function Rn(t,e){let s=["A","B","C"];return`<span class="figure-transcript">Step ${e} of ${O[t].length}. </span>
    <dl class="hexhouse-points">
      ${Ct(be(O[t],e),(n,r)=>`<div>
        <dt><var>${s[r]}</var> ${$e[n.side]}</dt><dd>${Kt(n)}</dd>
      </div>`)}
    </dl>
    <p>${xo(t,e)}</p>`}function ko(){let t=(e,s)=>`<button type="button" aria-label="${s} step" data-hx-turn="${e}" aria-disabled="${e<0}">
    <svg aria-hidden="true" focusable="false" width="22" height="16" viewBox="-11 -8 22 16">
      <path d="M-9 0H9M2 -7L9 0L2 7" transform="scale(${e} 1)" stroke="currentColor" fill="none" stroke-width="1.6"/>
    </svg>
  </button>`;return`<fieldset class="figure-controls hexhouse-controls" aria-label="Trace an orbit" disabled hidden>
    <div role="group" aria-label="Starting x of A">
      <span class="figure-label">Starting x of A</span>
      <div class="figure-choices">
        ${Ct(Object.keys(O),e=>`<button type="button" data-hx-start="${e}" aria-pressed="${e===U}">
          <span>${e}</span> ${O[e].length} steps
        </button>`)}
      </div>
    </div>
    <div class="hexhouse-position">
      <span class="figure-label">Step <span data-display="turn">0 / 7</span></span>
      <button type="button" data-hx-jump>Go to 7</button>
    </div>
    <input type="range" min="0" max="7" value="0" aria-label="Orbit step" aria-valuetext="0 of 7" style="--progress:0%">
    <div class="hexhouse-player">
      ${t(-1,"Previous")}
      <button type="button" class="figure-play" data-hx-play>Play</button>
      ${t(1,"Next")}
    </div>
  </fieldset>`}function Mo(){return`<div class="figure-workspace hexhouse-workspace">
    <div class="figure-plot">
      ${On()}
      <p class="hexhouse-key">The inset plots A\u2019s base position <var>x</var> and B\u2019s height <var>y</var> every seven steps. The ring marks the latest pair.</p>
    </div>
    <div class="figure-pane">
      ${ko()}
      <div class="figure-reading" aria-live="polite" aria-atomic="true">${Rn(U,0)}</div>
    </div>
  </div>`}var Ao=`<details class="hexhouse-checks">
  <summary>Compare the exact returns</summary>
  <p>Every seven steps A lands on the base and B on the right wall. At each visit the original pair sits at the center of the inset. The shifted pair visits all four corners before it repeats.</p>
  <table class="figure-table">
    <caption class="figure-transcript">The pair of coordinates (A\u2019s x, B\u2019s y) every seven steps</caption>
    <thead><tr><th scope="col">Step</th><th scope="col">Start 4.50</th><th scope="col">Start 4.51</th></tr></thead>
    <tbody>${Ct(Ts,t=>`<tr><th scope="row">${t.step}</th><td>(4.50, 2)</td><td>${Kt(t)}</td></tr>`)}</tbody>
  </table>
  <p>Between visits the points occupy other pairs of sides. This rules out any earlier return.</p>
</details>`;function To(t){let e=y=>t.querySelector(y),s=e(".hexhouse-controls"),n=e('input[type="range"]'),r=e(".figure-drawing"),o=e(".figure-reading"),i=e("[data-hx-jump]"),a=e("[data-hx-play]"),d=t.closest("dialog"),h=U,l=0,c,p,f,u=()=>O[h].length;function g(){a.textContent=c?"Pause":l===u()?"Replay":"Play",a.toggleAttribute("data-playing",!!c)}function $(){clearTimeout(c),c=void 0,f?.disconnect(),p?.abort(),o.setAttribute("aria-live","polite"),g()}function b(y,x=!0){l=Math.max(0,Math.min(y,u())),r.setAttribute("aria-label",Fn(h,l));let k=e("[data-hx-motion]");k.toggleAttribute("data-draw",x),k.innerHTML=Nn(h,l),o.innerHTML=Rn(h,l);for(let M of s.querySelectorAll("[data-hx-start]"))M.setAttribute("aria-pressed",M.dataset.hxStart===h);n.max=u(),n.value=l,n.setAttribute("aria-valuetext",`${l} of ${u()}`),n.style.setProperty("--progress",`${100*l/u()}%`),e('[data-display="turn"]').textContent=`${l} / ${u()}`,i.textContent=l===u()?"Start over":`Go to ${(Math.floor(l/Q)+1)*Q}`,e('[data-hx-turn="-1"]').setAttribute("aria-disabled",l===0),e('[data-hx-turn="1"]').setAttribute("aria-disabled",l===u()),g()}function v(){c=setTimeout(()=>{if(!t.isConnected||document.hidden||d&&!d.open)return $();l+1===u()&&$(),b(l+1),l<u()&&v()},1650)}function m(){let y=r.getBoundingClientRect(),x=s.getBoundingClientRect();if(x.top<y.bottom)return;let k=d?.getBoundingClientRect().top??0,M=d?.clientHeight??window.innerHeight;x.bottom-y.top<M-90&&(y.top<k+60||x.bottom>k+M-5)&&e(".hexhouse-workspace").scrollIntoView({block:"start",behavior:"instant"})}function w(){l===u()&&b(0),p=new AbortController;let{signal:y}=p;window.addEventListener("pagehide",$,{signal:y}),document.addEventListener("visibilitychange",$,{signal:y}),d?.addEventListener("close",$,{signal:y}),f=new MutationObserver(()=>{t.isConnected||$()}),f.observe(t.parentElement,{childList:!0}),o.setAttribute("aria-live","off"),v(),g()}n.addEventListener("input",()=>{$(),b(n.valueAsNumber,!1)}),n.addEventListener("change",m),s.addEventListener("click",y=>{let x=y.target.closest("button");if(!(!x||x.matches('[aria-disabled="true"]'))){if((x!==a||!c)&&m(),x===a)return c?$():w();$(),x===i?b(l===u()?0:(Math.floor(l/Q)+1)*Q):x.dataset.hxStart?(h=x.dataset.hxStart,b(l>u()?(l-1)%Q+1:l,!1)):b(l+Number(x.dataset.hxTurn))}}),s.disabled=s.hidden=!1}var Ss={id:"symplectic-hexhouse-octagon",title:"A shift of 0.01 adds three laps",intro:'Draw a line from A parallel to B\u2019s side. Its far end is C. Replace <span class="figure-term">(A, B)</span> with <span class="figure-term">(B, C)</span> until both points return in order.',plate:()=>On(!0),workspace:Mo,mount:To,foot:"With B at (6, 2), moving A from (4.50, 0) to (4.51, 0) changes the first return from 7 steps to 28. This Hexhouse illustrates an AI-reviewed preprint with no proof-assistant verification or human peer review.",supplement:Ao};var J="ABCDE",Je="H"+J,Dn=["AB","BC","CD","DE","EA"],ts=[...J].map(t=>"H"+t).concat(Dn),Bt=Object.freeze(["HABC","HABD","HABE","HACD","HACE","HADE","HBCD","HBCE","HBDE","HCDE","HABCD","HABCE","HABDE","HACDE","HBCDE","HABCDE",J]);function Vn(t,e){let s=[...t].filter(r=>e.includes(r)),n=ts.filter(([r,o])=>s.includes(r)&&s.includes(o));return{vertices:s,shared:n}}var te=["HACD",J],Jt=Vn(...te),Ht="var(--figure-blue)",Es="var(--figure-orange)",Qt="var(--figure-paper)",js="var(--figure-wire)",tt=(t,e)=>[...t].map(e).join(""),So=t=>t[0]+"\u2013"+t[1],Cs=t=>(t[0]==="H"?"Spoke ":"Rim edge ")+So(t),es=t=>Math.round(t*100)/100,qs=(t,e)=>{let s=t*2*Math.PI/5;return[es(200+e*Math.sin(s)),es(200-e*Math.cos(s))]},ye=145,ss=t=>qs(J.indexOf(t),t==="H"?0:ye),ve=([t,e])=>"M"+ss(t).join(" ")+"L"+ss(e).join(" ");function Lo(t){let e=ye*Math.cos(Math.PI/5);return Array.from({length:t},(s,n)=>{let r=e+(ye-e)*(n+1)/(t+1),o=es(Math.sqrt(ye**2-r**2));return"M-"+o+" -"+es(r)+"H"+o}).join("")}function Eo(t,e){let s=Lo(e?8:12),n=Array.from({length:60},(r,o)=>{let i=qs(o/12,179),a=qs(o/12,o%6===0?190:183);return"M"+i.join(" ")+"L"+a.join(" ")}).join("");return`<g fill="none" stroke="${Ht}">
    <circle cx="200" cy="200" r="177" stroke-width="1" opacity=".42"/>
    <path d="${n}" stroke-width="1.25" opacity=".56"/>
    <circle cx="200" cy="200" r="${ye}" stroke-width="1.3" opacity=".5"/>
    ${tt(Dn,(r,o)=>`<path transform="translate(200 200) rotate(${36+o*72})"
      d="${s}" stroke="${r===t?Es:Ht}" stroke-width="1.1" opacity="${r===t?.8:.34}"/>`)}
  </g>`}function zs({vertices:t,shared:e},s=0,n=!1){let r=e[s],o=tt(ts,l=>`<path data-wheel-edge="${l}" d="${ve(l)}"
    stroke="${e.includes(l)?Ht:js}" stroke-width="${e.includes(l)?2.8:1.8}"
    opacity="${e.includes(l)?1:.92}"/>`),i=`<g data-wheel-mark="${r}" fill="none">
    <path stroke="${Qt}" stroke-width="13" d="${ve(r)}"/>
    <path class="wheel-trace" pathLength="100" stroke="${Es}" stroke-width="${n?10:8}" d="${ve(r)}"/>
    <path stroke="${Qt}" stroke-width="1.5" d="${ve(r)}"/>
  </g>`,a=tt(Je,l=>{let c=t.includes(l),p=n?24:21;return`<g transform="translate(${ss(l).join(" ")})" data-wheel-node="${l}"${c?" data-wheel-common":""}>
      <circle r="${p+6}" fill="${Qt}"/>
      ${r.includes(l)?`<circle r="${p+5}" stroke="${Es}" stroke-width="2.5" fill="none"/>`:""}
      <circle r="${p}" fill="${c?Ht:Qt}" stroke="${c?Ht:js}" stroke-width="2"/>
      <text y="2" text-anchor="middle" dominant-baseline="central" font-family="var(--serif,serif)"
        font-size="${n?31:26}" font-weight="510" fill="${c?Qt:"var(--figure-ink)"}">${l}</text>
    </g>`}),d=e.length>1?tt(e,l=>`<path data-wheel-hit="${l}" d="${ve(l)}" stroke="transparent" stroke-width="36"/>`):"",h=Eo(r,n)+o+i+d+a;return n?`<svg aria-hidden="true" focusable="false" class="figure-thumbnail" viewBox="0 0 600 400" preserveAspectRatio="xMidYMid slice">
    <g transform="translate(100)">${h}</g></svg>`:`<svg class="figure-drawing" viewBox="0 0 400 400" role="img" focusable="false"
      aria-label="Pentagon A, B, C, D, E with hub H. Shared vertices ${t.join(", ")}. ${Cs(r)} is marked.">${h}</svg>`}var Ls=Object.fromEntries([...Je].map(t=>[t,ss(t).map(e=>Math.round(e/8)).join(" ")]));function Bs(t){let e=r=>tt(r,([o,i])=>"M"+Ls[o]+"L"+Ls[i]),s=r=>tt(r,o=>"M"+Ls[o]+"h0"),n=ts.filter(([r,o])=>t.includes(r)&&t.includes(o));return`<svg viewBox="1 1 48 48" aria-hidden="true" focusable="false" stroke-linecap="round">
    <path d="${e(ts)}" stroke="var(--figure-line)"/>
    <path d="${e(n)}" stroke="${Ht}" stroke-width="1.5"/>
    <path d="${s(Je)}" stroke="${js}" stroke-width="7.5"/>
    <path d="${s(Je)}" stroke="${Qt}" stroke-width="5.5"/>
    <path d="${s(t)}" stroke="${Ht}" stroke-width="8"/>
  </svg>`}function jo(){let t=[["Hub and three corners",Bt.slice(0,10)],["Hub and four corners",Bt.slice(10,15)],["Hub and five corners",Bt.slice(15,16)],["Five corners alone",Bt.slice(16)]];return`<details class="wheel-register">
    <summary>Count the 17 sets</summary>
    <p>To keep three corners, choose the two to leave out. There are ten such pairs. To keep four, leave out just one.</p>
    ${tt(t,([e,s])=>`<div class="wheel-group">
      <div class="wheel-rule"><span>${e}</span><strong>${s.length}</strong></div>
      <ul role="list">${tt(s,n=>`<li>${Bs(n)}<span>${n}</span></li>`)}</ul>
    </div>`)}
    <p>The 10 + 5 + 1 sets with H give 120 pairs. Adding the rim gives 16 more pairs. All 136 pairs share at least one edge.</p>
  </details>`}function qo(t,e){let s=e?"Second set":"First set";return`<label class="wheel-choice">
    <span class="wheel-specimen">${Bs(t)}</span>
    <span class="figure-label">${s}</span>
    <select aria-label="${s}" autocomplete="off">
      ${tt(Bt,(n,r)=>`<option value="${n}"${t===n?" selected":""}${te[1-e]===n?" disabled":""}>${r+1} \xB7 ${[...n].join(" ")}</option>`)}
    </select>
  </label>`}function Zn({vertices:t,shared:e}){let s=t.length;if(t.includes("H")){if(s===2)return`The only common corner is ${t[1]}. Both sets also contain H. Together these two vertices give the only shared edge.`;let i=e.length-s+1;return`Each of the ${s-1} common corners forms a spoke with H.`+(i?` The sets also share ${i===1?"one rim edge":i+" rim edges"}.`:" The corners are apart, so there is no shared rim edge.")}if(s===5)return"These sets differ only at the hub. Every side of the pentagon belongs to both.";if(s===4)return`Leaving out ${[...J].find(a=>!t.includes(a))} breaks the rim into a chain of three edges. All three belong to both sets.`;if(e.length===2)return"These three corners are consecutive on the rim. They give two shared edges, one on each side of the middle corner.";let[n,r]=e[0];return`${t.find(i=>i!==n&&i!==r)} belongs to both sets. Neither of its neighbors does, so ${n}\u2013${r} is the only shared edge.`}var _n=t=>t.includes(J)?"Compare two hub sets":"Bring in set 17";function Co(){return`<div class="figure-workspace wheel-space">
    <div class="figure-plot">${zs(Jt)}</div>
    <div class="figure-pane">
      <fieldset class="figure-controls" aria-label="Choose two different sets" disabled>
        ${tt(te,qo)}
        <button type="button" class="wheel-switch script-only">${_n(te)}</button>
      </fieldset>
      <div class="figure-reading" aria-live="polite" aria-atomic="true">
        <span class="figure-label">In both sets <span class="wheel-letters">${Jt.vertices.join(" ")}</span></span>
        <div class="wheel-evidence">
          <strong class="figure-equation">${Cs(Jt.shared[0])}</strong>
          <button type="button" hidden class="wheel-next script-only">
            <span class="figure-transcript">Next shared edge. Showing </span><span class="wheel-index"></span>
          </button>
        </div>
        <p>${Zn(Jt)}</p>
      </div>
    </div>
  </div>
  ${jo()}`}function zo(t){let e=t.querySelector(".figure-plot"),s=t.querySelector(".figure-controls"),n=[...s.querySelectorAll("select")],r=s.querySelectorAll(".wheel-specimen"),o=s.querySelector(".wheel-switch"),i=t.querySelector(".wheel-next"),a=[...te],d=[te[0],"HABE"],h=Jt,l=0;function c(f){l=f;let{shared:u}=h;e.innerHTML=zs(h,l),e.setAttribute("data-wheel-updated",""),t.querySelector(".figure-equation").textContent=Cs(u[l]),i.querySelector(".wheel-index").textContent=`${l+1} of ${u.length}`,i.hidden=u.length<2}function p(f,u){if(!(!Bt.includes(u)||u===a[1-f])){a[f]=u,u!==J&&(d[f]=u),h=Vn(...a),c(0),t.querySelector(".wheel-letters").textContent=h.vertices.join(" "),t.querySelector(".figure-reading p").textContent=Zn(h),o.textContent=_n(a),n[f].value=u,r[f].innerHTML=Bs(u);for(let g of n[1-f].options)g.disabled=g.value===u}}n.forEach((f,u)=>f.addEventListener("change",()=>p(u,f.value))),o.addEventListener("click",()=>{let f=a.indexOf(J);if(f<0)return p(1,J);let u=a[1-f];p(f,d[f]===u?Bt.find(g=>g!==u):d[f])}),i.addEventListener("click",()=>c((l+1)%h.shared.length)),e.addEventListener("click",f=>{let u=h.shared.indexOf(f.target.dataset.wheelHit);u>=0&&u!==l&&c(u)}),s.disabled=!1}var Hs={id:"erdos-sos-weak-intersections-1986",title:"An edge in every intersection",intro:'Sets 1 to 16 contain the hub H and at least three corners. Set 17 takes the rim alone. <span class="script-only">Choose a pair. </span>Solid dots belong to both sets. A double line marks one shared edge.',plate:()=>zs(Jt,0,!0),workspace:Co,mount:zo,foot:"Fix H\u2013A and the other four vertices give 16 choices. One is {H, A}, which meets the rim only at A. Here two triples of corners must overlap, giving a shared spoke. Each triple contains neighbors, so set 17 also works. This gives 17 of 64. The paper rules out 18 separately."};var{sqrt:dt,PI:R,cos:Bo,sin:Ho,hypot:Wn,atan2:Io}=Math,Yn=(t,e)=>t[0]*e[1]-t[1]*e[0],ee=(t,e)=>t[0]*e[0]+t[1]*e[1],Un=(t,e,s)=>Math.min(s,Math.max(e,t)),Po=[[-1,-1],[1,-1],[1,1],[-1,1]],Gn=[2,R,4,2*R,8],Kn=["2","\u03C0","4","2\u03C0","8"];function No(t,e){let s=[e[0]-t[0],e[1]-t[1]],n=ee(s,s),r=ee(t,s),o=ee(t,t)-1,i=r*r-n*o,a=l=>[t[0]+l*s[0],t[1]+l*s[1]],d=[0,1];if(i>0)for(let l of[(-r-dt(i))/n,(-r+dt(i))/n])l>0&&l<1&&d.splice(-1,0,l);let h=0;for(let l=1;l<d.length;l++){let c=d[l-1],p=d[l],f=a(c),u=a(p),g=a((c+p)/2);h+=ee(g,g)<1-1e-14?Yn(f,u):Io(Yn(f,u),ee(f,u))}return h/2}function Fo(t,e,s,n){let r=dt(t*e/R),o=dt(t/(R*e)),i=Bo(n*R/180),a=Ho(n*R/180),d=Po.map(([f,u])=>[((f-s)*i+u*a)/r,(u*i-(f-s)*a)/o]),h=Math.abs(s)+Wn(r*i,o*a)<=1+1e-12&&Wn(r*a,o*i)<=1+1e-12,l=d.every(f=>ee(f,f)<=1+1e-12),c=d.reduce((f,u,g)=>f+No(u,d[(g+1)%4]),0)*r*o,p=h?t:l?4:Un(c,0,Math.min(t,4));return{a:r,b:o,common:p,inside:h,contains:l,error:Math.max(0,t+4-2*p)}}function Oo(t){if(t<=R||t>=2*R)return Math.min(t,4);let e=dt(t/R);return t-4*(e*e*Math.acos(1/e)-dt(e*e-1))}var ct={size:2,shape:146,position:16,turn:-28};function ns({size:t,shape:e,position:s,turn:n}){let r=Gn[t],o=e/100,i=s/100,a=Fo(r,o,i,n),d=Oo(r),h=t>0&&t<4,l=a.inside||a.contains||o===1&&i===0;return{...a,area:r,ratio:o,offset:i,turn:n,unique:h,optimal:l,best:d,room:h?0:r<R?1-dt(r/R):dt(r/R-1)-1}}var se=t=>t.toFixed(3),Xn=t=>Math.round(t*100)/100,Ro="var(--figure-orange)",Is="var(--figure-blue)",Do="var(--figure-paper)",we=28,Qn=t=>Math.min(115,198/(dt(Gn[t]*1.6/R)+we/100));function Ns(t,e=!1){let s=ns(t),{a:n,b:r,offset:o,turn:i}=s,a="ellipse-"+(e?"plate":"plot"),d=e?132:Qn(t.size),h=210+o*d,l=`<rect x="${210-d}" y="${210-d}" width="${2*d}" height="${2*d}"/>`,c=`<ellipse rx="${d*n}" ry="${d*r}" transform="translate(${h} 210) rotate(${-i})"/>`,p=Array.from({length:41},(g,$)=>{let b=10+10*$,v=$%5?4:8;return`M${b} 5v${v}M${b} 415v-${v}M5 ${b}h${v}M415 ${b}h-${v}`}).join(""),f=Array.from({length:16},(g,$)=>{let b=1-($+1)/17;return`<ellipse rx="${Xn(b*d*n)}" ry="${Xn(b*d*r)}"/>`}).join("");return`${e?'<svg class="figure-thumbnail" aria-hidden="true" focusable="false" viewBox="0 0 600 400"><g transform="translate(90 -10)">':`<svg class="figure-drawing ellipse-drawing" viewBox="0 0 420 420"
      role="img" focusable="false" aria-label="Square of area four. Ellipse of area ${Kn[t.size]}. Overlap ${se(s.common)} square units."><g>`}
    <defs>
      <pattern id="${a}-shading" patternUnits="userSpaceOnUse" width="6" height="6" patternTransform="rotate(34)">
        <rect width="6" height="6" fill="var(--figure-implied)"/>
        <path d="M3 0V6" stroke="${Ro}" stroke-width="1.25" opacity=".8"/>
      </pattern>
      <clipPath id="${a}-square">${l}</clipPath>
    </defs>
    <g fill="none" stroke="var(--figure-guide)" stroke-width="1">
      ${e?"":`<path d="${p}"/>`}
      <path d="M210 7V369M7 210H413" stroke-dasharray="4 7"/>
    </g>
    <g fill="url(#${a}-shading)">${l}${c}</g>
    <g clip-path="url(#${a}-square)">
      <g fill="var(--figure-wash)">${c}</g>
      <g transform="translate(${h} 210) rotate(${-i})" fill="none" stroke="${Is}" stroke-width="1" opacity=".46">
        ${f}
        <path d="M${-n*d} 0H${n*d}M0 ${-r*d}V${r*d}" stroke-dasharray="5 6"/>
      </g>
    </g>
    <g stroke="var(--figure-ink)" fill="none" stroke-width="2.1">${l}</g>
    <g fill="none" stroke="${Is}" stroke-width="2.7">${c}</g>
    ${e?"":`<g transform="translate(210 390)" stroke="var(--figure-wire)" fill="none" stroke-width="1">
      <path d="M-${d} -6v12m0 -6H-23M${d} -6v12m0 -6H23"/>
      <text x="0" y="7" stroke="none" fill="var(--figure-muted)" font-family="var(--serif,serif)"
        font-size="24" text-anchor="middle">2</text>
    </g>`}
    <path d="M193 210H227M210 193V227" stroke="var(--figure-ink)" stroke-width="1.35"/>
    <circle cx="${h}" cy="210" r="8" fill="${Is}" stroke="${Do}" stroke-width="2.5"/>
  </g></svg>`}function Vo(t){return t.unique?t.optimal?"This centered disk gives the greatest overlap. Every other ellipse of this area does worse.":t.best-t.common<.001?"The centered disk gains less than 0.001 square unit. It is still the unique best fit.":"A centered disk would cover "+se(t.best)+" square units, gaining "+se(t.best-t.common)+" over this ellipse.":t.inside?"The whole ellipse fits. A disk this size can slide about "+se(t.room)+" from the center without losing any overlap.":t.contains?"The whole square fits. A disk this size can slide about "+se(t.room)+" horizontally and still cover every corner.":t.area<R?"Part of the ellipse sticks out. A centered disk fits with room to slide.":"The ellipse misses part of the square. A centered disk would cover all four corners."}function Jn(t){let e=ns(t),s=(n,r)=>`<div><span class="figure-label">${n}</span><strong>${se(r)}</strong></div>`;return`<div class="figure-metrics">${s("Overlap",e.common)}${s("Error",e.error)}</div>
    <p>${Vo(e)}</p>`}function Ps(t,e,s,n,r){let o=r[t],i=t==="turn"?o+"\xB0":(o/100).toFixed(2);return`<label class="figure-field">
    <span class="figure-label"><span>${e}</span><span data-display="${t}">${i}</span></span>
    <input type="range" min="${s}" max="${n}" step="1" value="${o}" aria-label="${e}"
      data-ellipse="${t}" style="--progress:${100*(o-s)/(n-s)}%">
  </label>`}function Zo(){return`<div class="figure-workspace ellipse-work">
    <div class="figure-plot ellipse-plot">${Ns(ct)}</div>
    <div class="figure-pane">
      <fieldset class="figure-controls script-only" disabled aria-label="Fit the ellipse">
        <span class="figure-label">Ellipse area</span>
        <div class="figure-choices ellipse-area">${Kn.map((t,e)=>`<button type="button" data-size="${e}" aria-pressed="${ct.size===e}">${t}</button>`).join("")}</div>
        ${Ps("shape","Axis ratio",100,160,ct)}
        ${Ps("turn","Angle",-45,45,ct)}
        ${Ps("position","Shift",-we,we,ct)}
        <button type="button" class="ellipse-fit">Show best fit</button>
      </fieldset>
      <div class="figure-reading" aria-live="polite" aria-atomic="true">${Jn(ct)}</div>
    </div>
  </div>`}function _o(t){let e={...ct},s=t.querySelector(".ellipse-plot"),n=t.querySelector(".figure-reading"),r=t.querySelector("fieldset"),o=[...r.querySelectorAll("input")],i=[...r.querySelectorAll("[data-size]")],a=r.querySelector(".ellipse-fit");function d(){s.innerHTML=Ns(e),n.innerHTML=Jn(e);for(let c of o){let p=c.dataset.ellipse,f=e[p];p==="turn"&&(c.disabled=e.shape===100);let u=p==="turn"?f+"\xB0":(f/100).toFixed(2);c.value=f,c.setAttribute("aria-valuetext",u),c.style.setProperty("--progress",100*(f-c.min)/(c.max-c.min)+"%"),r.querySelector('[data-display="'+p+'"]').textContent=u}for(let c of i)c.setAttribute("aria-pressed",String(Number(c.dataset.size)===e.size));a.textContent=h()}function h(){return e.position!==0||e.shape!==100?"Show best fit":ns(e).unique?"Try a tilted ellipse":"Slide to another best fit"}r.addEventListener("focusin",c=>{if(!c.target.matches(":focus-visible")||getComputedStyle(s).position!=="sticky")return;c.target.getBoundingClientRect().top<s.getBoundingClientRect().bottom+4&&c.target.scrollIntoView({block:"start"})}),r.addEventListener("input",c=>{let p=c.target.dataset.ellipse;Object.hasOwn(e,p)&&(e[p]=c.target.valueAsNumber,d())}),r.addEventListener("click",c=>{let p=c.target.closest("button");if(p===a)e.position===0&&e.shape===100?ns(e).unique?Object.assign(e,{...ct,size:e.size}):e.position=16:Object.assign(e,{shape:100,turn:0,position:0});else if(p?.hasAttribute("data-size"))Object.assign(e,{size:Number(p.dataset.size),shape:100,turn:0,position:0});else return;d()});let l;s.addEventListener("pointerdown",c=>{if(!c.isPrimary||c.button!==0||l)return;let p=s.querySelector("svg").getBoundingClientRect(),f=Qn(e.size);l={id:c.pointerId,x:c.clientX,y:c.clientY,horizontal:c.pointerType!=="touch",from:e.position,sensitivity:42e3/(f*p.width)},s.setPointerCapture(c.pointerId)}),s.addEventListener("pointermove",c=>{if(c.pointerId!==l?.id)return;if(!l.horizontal){if(Math.abs(c.clientX-l.x)<Math.max(5,Math.abs(c.clientY-l.y)))return;l.horizontal=!0}let p=Un(Math.round(l.from+(c.clientX-l.x)*l.sensitivity),-we,we);p!==e.position&&(e.position=p,d())});for(let c of["lostpointercapture","pointerup","pointercancel"])s.addEventListener(c,p=>{l?.id===p.pointerId&&(l=null)});r.disabled=!1,d()}var Fs={id:"unique-best-ellipsoid",title:"How much of a square can an ellipse cover?",intro:'The square has side two. Blue marks the overlap. Orange stripes mark the error, where the shapes disagree.<span class="script-only"> Drag the ellipse sideways or change its proportions.</span>',foot:"With the area fixed, each extra unit of overlap removes two units of error. The centered disk is the only best fit from area \u03C0 to 2\u03C0 inclusive. Outside that interval several ellipses tie. This square illustrates the symmetric planar case proved by Bochi. The preprint treats general convex bodies.",plate:()=>Ns(ct,!0),workspace:Zo,mount:_o};var sr=[4,5,6,7],Os=new Map,Rs=new Map;function tr(t,e){let s=t+"/"+e;if(Os.has(s))return Os.get(s);let n=Array.from({length:t*e+1},()=>[]);function r(o,i,a){if(n[i].push(o),o.length!==t)for(let d=a;d>0;--d)r([...o,d],i+d,d)}r([],0,e);for(let o of n)o.sort((i,a)=>new Set(a).size-new Set(i).size);return Os.set(s,n),n}function is(t){if(!sr.includes(t))throw new RangeError("Choose a width from 4 to 7");let e=[];for(let s=0;2*s<=5*t;++s)(5*t-2*s)%3===0&&e.push(s);return e}function nr(t,e){let s=t+"/"+e;if(!is(t).includes(e))throw new RangeError("The two rectangles must have the same shifted center");if(Rs.has(s))return Rs.get(s);let n=5*t,r=(n-2*e)/3,o=tr(5,t),i=tr(3,r),a=o.map((c,p)=>{let f=i[p-e]??[];return{n:p,a:c,b:f,d:c.length-f.length}}),d=a.filter(({n:c,d:p})=>c>0&&2*c<=n&&p<a[c-1].d).map(c=>c.n),h=d[0]??(e===7?9:e||a.find(c=>c.d>0)?.n||0),l={A:t,B:r,s:e,N:n,columns:a,drops:d,focus:h};return Rs.set(s,l),l}function Wo(t){if(t===1)return null;let e=t%2?[3]:[];return e.concat(Array((t-(e[0]??0))/2).fill(2))}var _s=()=>nr(4,1),Pt=(t,e)=>t.map(e).join(""),G=(t,e)=>Array.from({length:t},(s,n)=>e(n)).join(""),q=t=>Math.round(t*100)/100,Nt="var(--figure-blue)",yt="var(--figure-orange)",bt="var(--figure-paper)",It="var(--figure-ink)",vt="var(--figure-wire)";function Ds(t,e,s,n,r,o,i,a=!1){let d=e,h=t+d,l=r/h,c=l*.555,p=o+(t-d)*l/2,f=i-h*c/2,u=s!=null,g=A=>s?.[A]??0,$=A=>"M0 "+A+"H"+d,b=A=>"M"+A+" 0V"+t,v=G(t+1,$)+G(d+1,b),m="M"+d+" 0"+G(t,A=>"H"+g(A)+"v1")+"H0",w=G(t,A=>g(A)?"M0 "+A+"h"+g(A)+"v1H0Z":""),y=a?4:6,x=G(t,A=>g(A)?G(y,V=>"M0 "+q(A+(V+.5)/y)+"H"+g(A)):""),k=G(t,A=>G(g(A),V=>"M"+V+" "+A+"h1v1h-1Z")),M="M0 0H"+d+"V"+t+"H0Z",P="M"+d+" 0V"+t+"H0",ht=[l,c,-l,c,p,f].map(q).join(" "),nt=q(Math.min(7,l*.3)),T=a?.085:.064,C=(e?[[d,0],[0,t]]:[[0,0],[0,1],[0,2],[0,3]]).map(([A,V])=>'<circle cx="'+q(p+l*(A-V))+'" cy="'+q(f+c*(A+V))+'" r="'+(a?5:3.2)+'" stroke="'+bt+'" stroke-width="1.7" fill="'+n+'"/>').join("");return`<g data-sz-grid="${t} ${e}" data-sz-parts="${u?s.join(" "):"outside"}" fill="none">
    <g transform="translate(0 ${nt})">
      <path d="${P}" transform="matrix(${ht})" stroke="${n}" opacity=".36" stroke-width="${T}"/>
    </g>
    <g transform="matrix(${ht})" stroke-width="${T}">
      <path d="${M}" fill="${bt}" stroke="${vt}"/>
      <path d="${v}" stroke="${vt}" stroke-opacity=".64" stroke-width=".046"/>
      ${w?`<path d="${w}" fill="${n}" fill-opacity=".72"/>
        <path d="${x}" stroke="${n}" stroke-width=".082"/>
        <path d="${k}" stroke="${bt}" stroke-width=".058"/>`:""}
      ${u?`<path d="${m}" stroke="${bt}" stroke-width=".28"/>
        <path d="${m}" class="sz-edge" pathLength="100" stroke="${n}" stroke-width="${e?".16":".075"}"/>`:`<path d="${M}" stroke="${vt}" stroke-width=".07" stroke-dasharray=".22 .18"/>`}
    </g>${u?C:""}
  </g>`}var rs=(t,e)=>138+(e+.5)*348/(t+1),os=(t,e,s,n,r=22,o="start")=>`<text x="${q(t)}" y="${e}" font-family="var(--serif,serif)" font-size="${r}" text-anchor="${o}" fill="${n}">${s}</text>`;function rr({A:t,B:e,N:s,columns:n},r){let o=Math.max(0,Math.min(r-1,s-2)),i=n.slice(o,o+3),a=19+40*(r-o),d=(h,l,c,p)=>os(59,h-40,c,p,24,"middle")+Pt(i,(f,u)=>os(19+u*40,h-5,l==="d"?f.d:f[l].length,p,28,"middle"));return`<rect x="${a-18}" y="48" width="36" height="34" fill="${Nt}" opacity=".115"/>
    <rect x="${a-18}" y="138" width="36" height="34" fill="${yt}" opacity=".11"/>
    <rect x="${a-18}" y="228" width="36" height="34" fill="${It}" opacity=".11"/>
    ${d(78,"a","5 \xD7 "+t,Nt)}
    ${d(168,"b","3 \xD7 "+e,yt)}
    ${d(258,"d","Difference",It)}
    ${Pt(i,(h,l)=>os(19+l*40,295,h.n,"var(--figure-muted)",24,"middle"))}`}function or(t,e){let{columns:s,drops:n,N:r,s:o}=t,i=348/s.length,a=68/Math.max(...s.map(p=>p.a.length)),d=p=>rs(r,p),h=i*.78,l=(p,f,u,g)=>{let $="",b="",v="";return f.forEach((m,w)=>{let y=q(d(w)-h/2);if(!m){g===1&&(w<o||w>r-o)&&(v+="M"+y+" "+(u-3)+"h"+q(h));return}$+="M"+y+" "+u+"v-"+q(a*m)+"h"+q(h)+"V"+u+"Z",a>3&&(b+=G(m-1,x=>"M"+y+" "+q(u-(x+1)*a)+"h"+q(h)))}),`<g data-sz-row="${g}">
      <path d="M138 ${u}H486" stroke="${vt}"/>
      <path d="${$}" fill="${p}" fill-opacity=".92"/>
      ${b?`<path d="${b}" stroke="${bt}" stroke-width=".88" opacity=".8"/>`:""}
      ${v?`<path d="${v}" stroke="${vt}" stroke-width="1.7" stroke-dasharray="2 2"/>`:""}
    </g>`},c=q(d(e));return`<svg class="figure-drawing sz-chart" viewBox="0 0 500 302" role="img" focusable="false"
    aria-label="${ir(t,e)}">
    <g data-sz-track transform="translate(${c} 0)">
      <rect x="${-q(i/2)}" y="2" width="${q(i)}" height="258" fill="${It}" opacity=".11"/>
    </g>
    <path d="M312 0V262" stroke="${vt}" stroke-width="1.25" stroke-dasharray="4 4"/>
    ${l(Nt,s.map(p=>p.a.length),78,0)}
    ${l(yt,s.map(p=>p.b.length),168,1)}
    ${l(It,s.map(p=>p.d),258,2)}
    <g data-sz-track transform="translate(${c} 0)" fill="${It}">
      <path d="M0 2V260" stroke="${bt}" stroke-width="4" opacity=".74"/>
      <path d="M0 2V260" stroke="${It}" stroke-width="1.6"/>
      <path d="M-6 0H6L0 8ZM-6 267H6L0 259Z"/>
    </g>
    ${Pt(n,p=>`<path transform="translate(${q(d(p))} ${q(248-a*s[p].d)})"
      data-sz-drop="${p}" d="M0 -6L5 0L0 6L-5 0Z" fill="${yt}" stroke="${bt}" stroke-width="1.5"/>`)}
    ${[0,r/2,r].map(p=>os(d(p),295,p,It,25,"middle")).join("")}
    <g class="sz-lens">${rr(t,e)}</g>
  </svg>`}function Yo(){let{columns:t}=_s(),{a:e,b:s}=t[9],n=Pt(t,({d:r,n:o})=>G(r,i=>`M${88+o*20} ${352-18*i}h16v-14h-16Z`));return`<svg class="figure-thumbnail" aria-hidden="true" focusable="false"
    viewBox="0 0 600 400" preserveAspectRatio="xMidYMid slice">
    <path d="M160 96V189M440 79V241" stroke="${vt}" stroke-dasharray="3 5"/>
    ${Ds(3,6,s[0],yt,280,300,215,!0)}
    ${Ds(5,4,e[0],Nt,280,300,88,!0)}
    <g transform="translate(4 24)">
      <path d="M75 354H524M296 274V366" stroke="${vt}" stroke-dasharray="3 4"/>
      <path d="${n}" fill="${Nt}"/>
      <path d="M116 337l7 10-7 10-7-10Z" stroke="${bt}" fill="${yt}"/>
    </g>
  </svg>`}var Ws=t=>t.a.length+" \u2212 "+t.b.length+" = "+t.d,ir=({A:t,B:e,s,N:n,columns:r,drops:o},i)=>`Counts in the 5 by ${t} box, the 3 by ${e} box shifted by ${s}, and their difference. Common center ${n/2}. `+(o.length?`Drops on the way to the center at ${o.join(", ")}. `:"No drop before the center. ")+`At degree ${i}, ${Ws(r[i])}.`,ar=t=>`<span>${t.a.length}</span> \u2212 <span>${t.b.length}</span> = ${t.d}`,lr=t=>t.replace(" \u2212 "," minus ").replace(" = "," equals "),er=t=>t+(t===1?" square":" squares");function cr(t,e,s,n){let r=s===0,o=r?5:3,i=r?t.A:t.B,a=r?e:e-t.s,d=t.columns[e][r?"a":"b"],h=d.length,l=d[n],c=o+" by "+i,p=h>1,f=h?a?l.join(" + "):"Empty shape":a<0?"Before start":"Past end",u=h?p?`Shape ${n+1} of ${h}`:"One shape":"No shapes",g=r?Nt:yt,$=`${c} box. ${h?er(a)+". ":""}${f}. ${u}.`;return{enabled:p,label:(p?"Show another partition. ":"")+$,html:`<span class="sz-area">${h?er(a):"Outside list"}</span>
      <svg viewBox="0 0 200 122" aria-hidden="true" focusable="false">
        ${Ds(o,i,l,g,178,100,58)}
      </svg>
      <span class="sz-parts">${f}</span>
      <span class="sz-count">${u}${p?'<span aria-hidden="true" class="script-only"> \u21BB</span>':""}</span>`}}function dr({s:t,A:e,B:s,N:n,columns:r,drops:o}){if(t===1)return"<strong>A dip at the start.</strong> The empty orange shape counts once, at degree 1. It cancels the only one-square shape in blue. The differences begin <b>1, 0, 1</b>.";if(o.length){let a=o[0],d=r.slice(a-1,a+2).map(h=>h.d).join(", ");return`<strong>A later dip.</strong> Degrees ${a-1}, ${a} and ${a+1} give <b>${d}</b>. `+(e===4?"Keep shift 7 and try width 7.":"Small widths can still fail near the center.")}return`<strong>One peak, ties allowed.</strong> The differences rise to ${r[Math.floor(n/2)].d} and fall symmetrically. `+(e===7&&t===7?`Degrees 8, 9 and 10 now give <b>${r.slice(8,11).map(a=>a.d).join(", ")}</b>.`:s===0?"Only the empty shape fits the second box.":`The list starts <b>${r.slice(0,3).map(a=>a.d).join(", ")}</b>.`)}function ur({s:t,A:e}){let s=Wo(t),n=s??[1],r=s==null?"1 cannot be made from twos and threes":t===0?"Zero needs no parts":t+" = "+s.join(" + "),o=t?`<svg width="${n.length*32}" height="76" viewBox="0 0 ${n.length*32} 76" aria-hidden="true" focusable="false">
    ${Pt(n,(a,d)=>`<g transform="translate(${d*32+4} 2)" stroke="${a===2?Nt:yt}" fill="none">
      ${G(a,h=>`<rect y="${24*h}" width="24" height="24" stroke-width="1.7" ${a===1?'stroke-dasharray="4 3"':""}/>
        <path transform="translate(0 ${24*h})" d="M3 21l18-18m-18 9l9-9m0 18l9-9" opacity=".53"/>`)}
    </g>`)}
  </svg>`:"",i;return t===1?i="To match the empty orange shape at degree 1, we would need an extra blue shape with one square and no column of height 1. There is none.":t>e?i=`The orange list starts after degree ${e}. The early blue counts stand alone.`:t===0?i="At shift zero every extra orange shape already fits in blue. No columns need to be added.":i="Add the columns shown to each extra orange shape, then sort by height. Each gives a distinct extra blue shape. Removing those columns recovers the original.",`<p>The lattice path traces the row ends of a Young diagram, longest row first. To compare adjacent counts, add a column of height 1 to each previous shape. Through degree ${e} this always fits. The increase counts the shapes left over, those with no column of height 1.</p>
    <p>These extra shapes use columns of height 2 to 5 in blue, 2 or 3 in orange. To pair them, make up the shift with twos and threes. Every nonnegative integer except 1 works.</p>
    <div class="sz-strip">${o}<b>${r}</b></div>
    <p>${i}</p>
    <p>Beyond degree ${e} the proof needs a different estimate. At width 4, shift 4 yields a single peak. Shift 7 gives <b>10, 9, 10</b> at degrees 8 through 10. Widen the first box to 7 at that same shift and those counts become <b>16, 19, 23</b>.</p>`}function hr({A:t,B:e,s,columns:n},r){return`<table class="sz-table">
    <caption>Start the 3 \xD7 ${e} counts at degree ${s}. Subtract them from the 5 \xD7 ${t} counts. Outside the shifted list use zero.</caption>
    <thead><tr><th scope="col">Degree</th><th scope="col">5 \xD7 ${t}</th><th scope="col">3 \xD7 ${e}</th><th scope="col">Net</th></tr></thead>
    <tbody>${Pt(n,o=>`<tr${r===o.n?' aria-current="true"':""}>
      <th scope="row">${o.n}</th><td>${o.a.length}</td><td>${o.b.length}</td><td>${o.d}</td></tr>`)}</tbody>
  </table>`}function Vs(t,e,s){return Pt(t,n=>`<button type="button" data-sz-${e}="${n}" aria-pressed="${s===n}">${n}</button>`)}var pr=({B:t,s:e,N:s})=>`Half the difference in box areas gives the shift, (${s} \u2212 ${3*t}) / 2 = ${e}. Both lists center on ${s/2}.`;function Zs({N:t,drops:e,focus:s},n){let r=Math.floor(t/2);return n!==r?[r,t%2?"See the middle pair":"See the center"]:s===n?[0,"See the start"]:[s,e.length?"See the dip":"Back to degree "+s]}function Xo(){let t=_s(),{A:e,B:s,N:n,columns:r,s:o}=t,i=t.focus;return`<fieldset class="figure-controls sz-params script-only" disabled aria-label="Two centered rectangles">
    <div role="group" aria-label="Width A">
      <span class="figure-label">Width A</span>
      <div class="figure-choices">${Vs(sr,"width",e)}</div>
    </div>
    <div role="group" aria-label="Shift">
      <span class="figure-label">Shift <span class="sz-width">B = ${s}</span></span>
      <div class="figure-choices sz-options">${Vs(is(e),"shift",o)}</div>
    </div>
  </fieldset>
  <div class="figure-workspace sz-work">
    <div class="figure-plot">
      <div class="sz-scope">${or(t,i)}</div>
      <fieldset class="figure-controls sz-slider script-only" disabled aria-label="Read a column">
        <label><span class="figure-label">Degree <span data-display="degree">${i}</span></span>
          <input type="range" min="0" max="${n}" value="${i}" aria-label="Degree" step="1"
            style="--progress:${100*i/n}%" autocomplete="off"></label>
        <button type="button" class="sz-jump">${Zs(t,i)[1]}</button>
      </fieldset>
    </div>
    <div class="figure-pane">
      <div class="sz-equation">
        <span class="figure-label">Degree <span class="sz-n">${i}</span></span>
        <strong class="figure-equation">${ar(r[i])}</strong>
      </div>
      <div class="sz-boards">${[0,1].map(a=>{let{html:d,label:h}=cr(t,i,a,0);return`<button type="button" class="sz-board" aria-label="${h}" disabled>${d}</button>`}).join("")}</div>
      <div class="figure-reading">
        <span aria-live="polite" aria-atomic="true" class="figure-transcript">${lr(Ws(r[i]))}</span>
        <p>${dr(t)}</p>
      </div>
    </div>
  </div>
  <p class="sz-relation"><span>${pr(t)}</span> Diamonds mark drops before or at the center.</p>
  <div class="sz-notes">
    <details><summary>Why one step is different</summary><div class="sz-proof">${ur(t)}</div></details>
    <details><summary>Read all the counts</summary><div class="sz-list">${hr(t,i)}</div></details>
  </div>`}function Uo(t){let e=m=>t.querySelector(m),s=m=>[...t.querySelectorAll(m)],n=e(".sz-scope"),r=e(".sz-slider input"),o=e(".sz-jump"),i=e(".sz-params"),a=s(".sz-board"),d=e(".figure-transcript"),h=[0,0],l=_s(),c=l.focus;function p(){r.style.setProperty("--sz-lo",rs(l.N,0)/5+"%"),r.style.setProperty("--sz-hi",100-rs(l.N,l.N)/5+"%")}function f(m,w){let y=a[m],{html:x,label:k,enabled:M}=cr(l,c,m,w);y.innerHTML=x,y.setAttribute("aria-label",k),y.disabled=!M,h[m]=w}function u(m){if(!Number.isInteger(m)||m<0||m>l.N)return;c=m,r.value=c,r.style.setProperty("--progress",100*c/l.N+"%");for(let k of s('.sz-n, [data-display="degree"]'))k.textContent=c;let w=Ws(l.columns[c]);e(".figure-equation").innerHTML=ar(l.columns[c]);let y=ir(l,c);n.firstElementChild.setAttribute("aria-label",y);for(let k of s("[data-sz-track]"))k.setAttribute("transform","translate("+q(rs(l.N,c))+" 0)");e(".sz-lens").innerHTML=rr(l,c),o.textContent=Zs(l,c)[1];for(let k of[0,1])f(k,0);let x=e(".sz-table");x.querySelector("[aria-current]")?.removeAttribute("aria-current"),x.tBodies[0].rows[c].setAttribute("aria-current","true"),d.textContent=y.replace(w,lr(w))}function g(m,w){let y=l.s===w;if(y&&l.A===m)return u(l.focus);let x=l;if(l=nr(m,w),m!==x.A){for(let M of s("[data-sz-width]"))M.setAttribute("aria-pressed",Number(M.dataset.szWidth)===m);e(".sz-options").innerHTML=Vs(is(m),"shift",w)}else for(let M of s("[data-sz-shift]"))M.setAttribute("aria-pressed",Number(M.dataset.szShift)===w);let k=y&&c<=l.N?c:l.focus;r.max=l.N,p(),e(".sz-width").textContent="B = "+l.B,n.innerHTML=or(l,k),e(".sz-relation span").textContent=pr(l),e(".figure-reading p").innerHTML=dr(l),e(".sz-proof").innerHTML=ur(l),e(".sz-list").innerHTML=hr(l,k),u(k)}i.addEventListener("click",m=>{let w=m.target.closest("button");if(w)if(w.hasAttribute("data-sz-width")){let y=Number(w.dataset.szWidth),x=is(y);g(y,x.includes(l.s)?l.s:x[0])}else g(l.A,Number(w.dataset.szShift))}),r.addEventListener("input",()=>u(r.valueAsNumber)),o.addEventListener("click",()=>u(Zs(l,c)[0]));for(let[m,w]of a.entries())w.addEventListener("click",()=>{let y=l.columns[c][m===0?"a":"b"].length;y<2||(f(m,(h[m]+1)%y),d.textContent=w.getAttribute("aria-label").replace("Show another partition. ",""))});function $(m){let w=n.getBoundingClientRect();return(m.clientX-w.left)*500/w.width}function b(m){let w=Math.floor(($(m)-138)*(l.N+1)/348),y=Math.max(0,Math.min(l.N,w));y!==c&&u(y)}let v;n.addEventListener("pointerdown",m=>{if(!m.isPrimary||m.button!==0)return;n.setPointerCapture(m.pointerId);let w=$(m),y=Math.max(0,Math.min(c-1,l.N-2)),x=w<125?y+Math.min(2,Math.floor(w/40)):null,k=x==null&&m.pointerType!=="touch";v={id:m.pointerId,x:m.clientX,y:m.clientY,target:x,dragging:k},k&&b(m)}),n.addEventListener("pointermove",m=>{if(!(v?.id!==m.pointerId||v.target!=null)){if(!v.dragging){let w=Math.abs(m.clientX-v.x),y=Math.abs(m.clientY-v.y);if(w<Math.max(5,y))return;v.dragging=!0}b(m)}}),n.addEventListener("pointerup",m=>{if(v?.id!==m.pointerId)return;let{x:w,y,target:x,dragging:k}=v;v=null,!(!k&&Math.hypot(m.clientX-w,m.clientY-y)>8)&&(x==null?b(m):x!==c&&u(x))}),n.addEventListener("lostpointercapture",m=>{v?.id===m.pointerId&&(v=null)}),r.max=l.N,r.value=c,p();for(let m of s(".figure-controls"))m.disabled=!1}var Ys={id:"stanley-zanello-unimodality",title:"What the empty shape takes away",intro:'At degree n, count staircases of n squares in the blue box. Subtract those with n \u2212 shift squares in the orange box. <span class="script-only">Move the ruler to 2, then tap the blue shape to split 2 into 1 + 1.</span>',plate:Yo,workspace:Xo,mount:Uo,foot:"For each fixed k \u2265 5, the Lean proof compares k rows with k \u2212 2. Once A is sufficiently large, the differences are nonnegative and unimodal exactly when the shift differs from 1. One bound works for every width B giving a nonnegative integer shift. Stanley and Zanello proved the case k = 5. Koutschan, Uncu and Wong treated 6 and 7."};var Me=["A","B","C","D"],xe=t=>Me.filter((e,s)=>t&1<<s),ke=t=>xe(t).join("")||"\u2205",_=Array.from({length:16},(t,e)=>e).filter(t=>!(t&8)||(t&7)===7).sort((t,e)=>xe(t).length-xe(e).length),br=Me.map((t,e)=>_.filter(s=>s&1<<e).length),vr=_.flatMap(t=>_.filter(e=>(t&e)===t&&xe(e).length===xe(t).length+1).map(e=>[t,e]));function Go(){let t=1.27,e=4/3;for(let s=0;s<50;s++){let n=(t+e)/2;3*n+n**-7<4?t=n:e=n}return((t+e)/2)**2}var L=Go(),Ot=[...Array.from({length:100},(t,e)=>(101+e)/100),L].sort((t,e)=>t-e),fr=Ot.indexOf(L);function yr(t){let e=br.reduce((r,o)=>r+t**o,0)/Me.length,s=t**(_.length/2),n=t===L?0:100*(e/s-1);return{mean:e,target:s,percent:n}}var ut="var(--figure-blue)",Rt="var(--figure-orange)",ne="var(--figure-paper)",Ft="var(--figure-ink)",re=t=>Math.round(t*100)/100,et=(t,e)=>t.map(e).join(""),as=31*Math.PI/180,gr=21*Math.PI/180,$r=186;function st(t){if(t===15)return[st(7)[0],28];let[e,s,n]=[1,2,4].map(i=>t&i?$r/2:-$r/2),r=n*Math.sin(as)-s*Math.cos(as),o=s*Math.sin(as)+n*Math.cos(as);return[re(200+r),re(232-e*Math.cos(gr)-o*Math.sin(gr))]}var wr={0:[34,3],1:[29,28],2:[-32,0],4:[32,0],3:[-39,0],5:[39,0],6:[-30,-32],7:[-51,-14],15:[66,0]},Ko=[[0,1,3,2],[0,4,5,1],[1,3,7,5]],Qo=[[1,3,7,5],[2,3,7,6],[4,5,7,6]],mr=t=>"M"+t.map(e=>st(e).join(" ")).join("L")+"Z",xr=t=>vr.filter(([e])=>e===t);function Jo([t,e]){let[s,n]=st(t),[r,o]=st(e),i=re(Math.atan2(o-n,r-s)*180/Math.PI);return`<path d="M-32 -6L-18 0L-32 6L-29 0Z" fill="${e===15?Rt:ut}"
    transform="translate(${r} ${o}) rotate(${i})"/>`}function ti([t,e,s,n],r){function o(i,a,d){let h=st(a);return st(i).map((l,c)=>re(l+(h[c]-l)*d)).join(" ")}return Array.from({length:r-1},(i,a)=>{let d=(a+1)/r;return`M${o(t,e,d)}L${o(n,s,d)}`}).join("")}function kr(t=!1){let e=et(Ko,(i,a)=>`<path d="${mr(i)}" fill="${ut}" fill-opacity="${[.045,.095,.06][a]}"/>`),s=et(Qo,(i,a)=>`<g data-plane="${a}" opacity="${a?0:1}">
    <path d="${mr(i)}" fill="${ut}" fill-opacity=".12"/>
    <path d="${ti(i,t?19:26)}" stroke="${ut}" stroke-width="1" stroke-opacity=".62"/>
  </g>`),n=et(vr,([i,a])=>{let d=i!==6&&a!==6;return`<path d="M${st(i).join(" ")}L${st(a).join(" ")}" data-edge="${i} ${a}"
      stroke="${a===15?Rt:i&a&1?ut:"var(--figure-wire)"}"
      stroke-width="${a===15||i&a&1?2.8:1.8}"${d?"":' stroke-dasharray="5 5"'}/>`}),r=et(_,i=>{let[a,d]=wr[i],h=!!(i&1),l=i===15?Rt:ut,c=t?11:9;return`<g transform="translate(${st(i).join(" ")})" data-pin="${i}" style="color:${l}">
      <circle r="${c+6}" fill="none" stroke="currentColor" stroke-width="1.5" opacity="${h?1:0}"/>
      <circle r="${c+2}" fill="${ne}"/>
      <circle class="duffus-core" r="${c}" fill="${h?l:ne}" stroke="currentColor" stroke-width="2.3"/>
      <text x="${a}" y="${d+1}" text-anchor="middle" dominant-baseline="central"
        font-family="var(--serif)" font-size="${t?27:24}" font-weight="510"
        paint-order="stroke" stroke="${ne}" stroke-width="4" fill="${h?l:Ft}">${ke(i)}</text>
    </g>`}),o=e+s+n+"<g data-arrows></g>"+r;return t?`<svg aria-hidden="true" focusable="false" class="figure-thumbnail" viewBox="0 0 600 400" preserveAspectRatio="xMidYMid slice">
    <g transform="translate(100)">${o}</g></svg>`:`<svg class="figure-drawing" viewBox="0 0 400 400" role="img" focusable="false"
      aria-label="The cube has corners \u2205, A, B, C, AB, AC, BC and ABC. An extra edge joins ABC to ABCD.">${o}</svg>`}function ei(t,e){let[s,n]=st(t),[r,o]=wr[t],i=6+9*ke(t).length,a=Math.min(-18,r-i),d=Math.max(18,r+i);return`<button type="button" class="duffus-pick" data-ideal="${t}" role="radio" aria-checked="false"
    aria-label="${t?ke(t):"Empty selection"}" tabindex="${e?-1:0}"
    style="left:${(s+(a+d)/2)/4}%;top:${(n+o/2)/4}%;
      width:max(44px, ${(d-a)/4}%);height:max(44px, ${(Math.abs(o)+36)/4}%)"></button>`}function Mr(t,e){if(t===3)return"Only ABCD contains D. Its contribution to the sum is c.";if(t!==null)return`${Me[t]} appears at four corners and in ABCD. Its contribution to the sum is c\u2075.`;let s=xr(e).map(([r,o])=>ke(o-r)),n=e===15?"All four tasks are included.":e===7?"Now you can add D.":`You can add ${new Intl.ListFormat("en",{type:"disjunction"}).format(s)}.`;return`${e?ke(e):"Empty selection"} \xB7 ${_.indexOf(e)+1} of 9. ${n}`}var wt=t=>re(54+290*(t-1)),Xs=t=>re(116-10.5*t),ls=t=>[wt(t),Xs(yr(t).percent)].join(" "),Ar=t=>`M${ls(t)}V200`;function si(){let t=(e,s,n)=>{let r="M"+Array.from({length:65},(o,i)=>ls(e+(s-e)*i/64)).join("L");return`<path d="${r}V116Z" fill="${n}" fill-opacity=".11"/>
      <path d="${r}" fill="none" stroke="${n}" stroke-width="2.7"/>`};return`<svg class="duffus-curve" viewBox="0 0 360 244" role="img" focusable="false"
    aria-label="Difference from target as a percentage of the target. For bases above 1 it starts below zero, crosses at about 1.615918 and stays positive.">
    <g font-family="var(--mono)" font-size="16" fill="var(--figure-muted)">
      ${et([-4,0,4,8],e=>`<path d="M54 ${Xs(e)}H344" stroke="var(--figure-${e?"line":"wire"})" stroke-width="${e?1:1.5}"/>
        <text x="39" y="${Xs(e)+5}" text-anchor="end">${e<0?"\u2212":e>0?"+":""}${Math.abs(e)}%</text>`)}
      ${et([1,1.25,1.5,1.75,2],e=>`<path d="M${wt(e)} 206v7" stroke="var(--figure-wire)"/>
        <text x="${wt(e)}" y="235" text-anchor="middle">${e}</text>`)}
    </g>
    <path d="M${wt(L)} 28V200" stroke="${Ft}" stroke-dasharray="3 4"/>
    <text x="${wt(L)}" y="18" fill="${Ft}" text-anchor="middle" font-family="var(--serif)" font-size="23" font-style="italic">c*</text>
    ${t(1,L,Rt)}${t(L,2,ut)}
    <circle cx="54" cy="116" r="4.3" stroke="${Rt}" fill="${ne}" stroke-width="2"/>
    <circle cx="${wt(L)}" cy="116" r="4" fill="${Ft}"/>
    <path data-drop d="${Ar(L)}" stroke="none" stroke-opacity=".65"/>
    <g data-probe transform="translate(${ls(L)})" style="color:${Ft}">
      <circle r="11" fill="currentColor" fill-opacity=".15"/>
      <circle r="6.5" fill="currentColor" stroke="${ne}" stroke-width="2"/>
    </g>
  </svg>`}function Tr(t){let{mean:e,target:s,percent:n}=yr(t),r=t===L,o=(a,d)=>`<div><span class="figure-label">${a}</span><strong>${d.toFixed(3)}</strong></div>`,i=r?"Equal at the threshold.":`The mean is ${Math.abs(n).toFixed(2)}% ${n<0?"below":"above"} target.`;return`<div class="figure-metrics">${o("Mean",e)}${o("Target",s)}</div>
    <p><strong class="${n<0?"figure-miss":"figure-pass"}">${i}</strong></p>`}var Us=t=>t===L?`\u2248 ${t.toFixed(6)}`:t.toFixed(2),Sr=t=>t===L?`Threshold, approximately ${t.toFixed(6)}`:t.toFixed(2),Lr=t=>`${100*t/(Ot.length-1)}%`;function ni(){return`<div class="figure-workspace duffus">
    <fieldset class="figure-controls" aria-label="The nine valid selections" disabled>
      <div class="figure-plot">
        ${kr()}
        <div role="radiogroup" aria-label="Inspect a selection">${et(_,ei)}</div>
      </div>
      <div class="figure-field" role="group" aria-label="Show selections containing a task">
        <span class="figure-label">Selections per task</span>
        <div class="figure-choices duffus-counts">${et(Me,(t,e)=>`<button type="button" data-task="${e}" aria-pressed="${e===0}">
            ${t} <span>${br[e]}</span></button>`)}</div>
      </div>
      <p class="duffus-note" aria-live="polite" aria-atomic="true">${Mr(0)}</p>
    </fieldset>
    <div class="figure-pane">
      <fieldset class="figure-controls" aria-label="Compare the mean with the target" disabled>
        <span class="figure-label">Mean above or below target</span>
        <div class="duffus-rail">
          ${si()}
          <input type="range" min="0" max="${Ot.length-1}" value="${fr}" aria-label="Base c"
            aria-valuetext="${Sr(L)}" style="--progress:${Lr(fr)}">
        </div>
        <div class="figure-field">
          <span class="figure-label"><span>Base <var>c</var></span><span data-display="base">${Us(L)}</span></span>
        </div>
        <div class="figure-choices" role="group" aria-label="Example bases">
          ${et([1.25,L,2],t=>`<button type="button" data-base="${Ot.indexOf(t)}"
            aria-pressed="${t===L}">${t===L?"Threshold":Us(t)}</button>`)}
        </div>
      </fieldset>
      <div class="figure-reading" aria-live="polite" aria-atomic="true">${Tr(L)}</div>
    </div>
  </div>`}function ri(t){let e=c=>[...t.querySelectorAll(c)],s=e("[data-ideal]"),n=t.querySelector('input[type="range"]'),r=t.querySelector("[data-probe]"),o=t.querySelector(".duffus-curve"),i=t.querySelector("[data-drop]");function a(c,p){let f=u=>c===null?u===p:!!(u&1<<c);t.querySelector("[data-arrows]").innerHTML=et(xr(p),Jo);for(let[u,g]of e("[data-plane]").entries())g.setAttribute("opacity",u===c?"1":"0");for(let u of e("[data-edge]")){let[g,$]=u.dataset.edge.split(" ").map(Number),b=c===null?g===p:f(g)&&f($);u.setAttribute("stroke",$===15?Rt:b?ut:"var(--figure-wire)"),u.setAttribute("stroke-width",b||$===15?"2.8":"1.8")}for(let u of e("[data-pin]")){let g=f(Number(u.dataset.pin));u.firstElementChild.setAttribute("opacity",g?"1":"0"),u.querySelector(".duffus-core").setAttribute("fill",g?"currentColor":ne),u.lastElementChild.setAttribute("fill",g?"currentColor":Ft)}s.forEach((u,g)=>{u.setAttribute("aria-checked",_[g]===p),u.tabIndex=_[g]===(p??0)?0:-1});for(let u of e("[data-task]")){let g=Number(u.dataset.task);u.setAttribute("aria-pressed",g===c),u.toggleAttribute("data-included",!!(p&1<<g))}t.querySelector(".duffus-note").textContent=Mr(c,p)}function d(c){let p=Ot[c];n.value=c,n.setAttribute("aria-valuetext",Sr(p)),n.style.setProperty("--progress",Lr(c)),t.querySelector("[data-display]").textContent=Us(p),r.setAttribute("transform",`translate(${ls(p)})`),r.style.color=p===L?Ft:p<L?Rt:ut,i.setAttribute("stroke",p===L?"none":r.style.color),i.setAttribute("d",Ar(p));for(let f of e("[data-base]"))f.setAttribute("aria-pressed",Number(f.dataset.base)===c);t.querySelector(".figure-reading").innerHTML=Tr(p)}for(let[c,p]of s.entries()){let f=t.querySelector(`[data-pin="${_[c]}"]`);p.addEventListener("pointerenter",()=>f.setAttribute("data-hover","")),p.addEventListener("pointerleave",()=>f.removeAttribute("data-hover")),p.addEventListener("click",()=>a(null,_[c])),p.addEventListener("keydown",u=>{let g={ArrowRight:c+1,ArrowDown:c+1,ArrowLeft:c-1,ArrowUp:c-1,Home:0,End:s.length-1}[u.key];if(g===void 0)return;u.preventDefault();let $=(g+s.length)%s.length;a(null,_[$]),s[$].focus()})}for(let c of e("[data-task]"))c.addEventListener("click",()=>a(Number(c.dataset.task),null));for(let c of e("[data-base]"))c.addEventListener("click",()=>d(Number(c.dataset.base)));n.addEventListener("input",()=>d(n.valueAsNumber));function h(c){let{left:p,width:f}=o.getBoundingClientRect(),u=(c.clientX-p)*360/f,g=Ot.reduce(($,b,v)=>Math.abs(wt(b)-u)<Math.abs(wt(Ot[$])-u)?v:$,0);g!==n.valueAsNumber&&d(g)}let l;o.addEventListener("pointerdown",c=>{!c.isPrimary||c.button!==0||(o.setPointerCapture(c.pointerId),l=c.pointerType==="touch"?c:null,l||h(c))}),o.addEventListener("pointermove",c=>{o.hasPointerCapture(c.pointerId)&&(l&&Math.abs(c.clientX-l.clientX)<Math.max(5,Math.abs(c.clientY-l.clientY))||(l=null,h(c)))}),o.addEventListener("pointerup",c=>{o.hasPointerCapture(c.pointerId)&&h(c)});for(let c of e("fieldset"))c.disabled=!1}var Gs={id:"duffus-sands-1999",title:"The ninth selection",intro:'The eight corners represent all subsets of A, B and C. D requires all three. <span class="script-only">Pick a vertex to see what you can add, or a task to find every selection that contains it.</span>',workspace:ni,mount:ri,plate:()=>kr(!0),foot:'In Duffus and Sands\u2019s example the mean <span class="figure-term">(3c\u2075 + c)/4</span> falls short of the target <span class="figure-term">c<sup>9/2</sup></span> for <span class="figure-term">1 &lt; c &lt; c*</span>. They meet at <span class="figure-term">c* \u2248 1.615918</span>. The paper proves that every base at or above this threshold works for all finite distributive lattices.'};var kt={[Se]:{title:"A broadcast in three rounds",intro:"The orange sources send a message to every neighbor. In each later round, recipients send to every neighbor except those who just sent them the message.",start:{k:4,round:1},thumbnail:{k:5,round:2},controls:t=>Dt("k","Sources",t,3,8)+Ae("round","Round",t,[1,2,3,4].map(e=>[e,e]))+'<button class="figure-play" type="button" data-play>Play rounds</button>',read({k:t,round:e}){let{radius:s,rounds:n}=ze(t),r=[`The ${t} sources each send three messages.`,"Some neighbors send to each other at the same time. The messages stay within their blocks.","Messages cross between blocks. Each recipient hears from all its neighbors at once.","No messages remain to send. The last active round was the third."],o=n.length-1,i=s+t-1;return`<p><span class="figure-transcript">Round ${e}, ${n[e-1].length} messages. </span>${r[e-1]}</p>
        <div class="figure-metrics">${xt("Vertices",6*t)}${xt("Radius",s)}</div>
        <div class="figure-equation">${t} \xD7 ${o} = ${t*o} ${t*o<i?"&lt;":"="} ${i}</div>`},foot:"For connected graphs with an odd cycle, Turau proposed that the number of sources times the flooding time must be at least the radius plus the number of sources minus one. Here the two sides tie at three sources. From four onward, three rounds beat that bound."},[Le]:{title:"Forty-two tests of entanglement",intro:"Alice and Bob each see one input and pick one of four labels without communicating. They must match on = and differ on \u2260. Blue marks a pass, orange a miss.",start:{strategy:"local",test:1},controls:t=>Ae("strategy","Strategy",t,[["local","Local"],["quantum","Quantum"]])+Dt("test","Input pair",t,1,ot.length),read({strategy:t,test:e}){let s=ot[e-1],n=rn(t),r=s[t]===Number(s.equal),o=t==="local"?`Alice replies ${s.alice} and Bob replies ${s.bob}.`:`The probability of matching is ${s.quantum===1?"100%":"0%"}.`;return`<div class="figure-metrics">${xt("Tests won",`${n.wins}/42`)}${xt("Bell score",n.value)}</div>
        <p><strong class="figure-${r?"pass":"miss"}">${r?"Pass":"Miss"}.</strong>
        Inputs (${s.i}, ${s.j}) require ${s.equal?"identical":"different"} labels. ${o}</p>`},foot:"The best fixed local answers pass 41 tests. Sharing randomness cannot improve that average. With an entangled pair of four-level systems, the players pass all 42. The Bell score counts matches on = minus matches on \u2260."},[Ss.id]:Ss,[vs.id]:vs,[Ee]:{title:"Measuring a shrinking lemniscate",intro:'The dots on the unit circle are the roots of <span class="figure-term">z\u207F \u2212 1</span>. The shaded region is where <span class="figure-term">|z\u207F \u2212 1| &lt; t</span>. Hold t fixed and increase the degree n.',start:{n:8,t:.85},thumbnail:{n:10,t:.96},controls:t=>Dt("n","Degree n",t,2,48)+Dt("t","Level t",t,.1,.95,.01),read({n:t,t:e}){let s=an(t,e),n=-Math.PI*Math.log1p(-e*e);return`<div class="figure-metrics">${xt("Area \xD7 n",s.toPrecision(5))}${xt("Limit",n.toPrecision(5))}</div>
        <p>The ${t} regions together have area about ${(s/t).toPrecision(4)}. Multiplying by the degree reveals a limit of <span class="figure-term">\u2212\u03C0 log(1 \u2212 t\xB2)</span>.</p>`},foot:"This example approaches the same scaled limit as the infimum over all monic polynomials with roots in the closed unit disk. The theorem concerns fixed levels strictly between zero and one."},[je]:{title:"The tightest enclosing circle",intro:"The teal dots are roots. Inside the shaded curve, the product of distances to all roots is at most one. Change the spacing to see why the gaps matter.",start:{n:5,level:1},thumbnail:{n:4,level:1},controls:t=>Dt("n","Degree n",t,2,8)+Ae("level","Lobes",t,[[2,"Merged"],[1,"Touching"],[.5,"Apart"]]),read({n:t,level:e}){let{bound:s,right:n}=Be(t,e),r=e===1?"The lobes just touch. The outer tips reach the circle, so no smaller radius works in general.":e>1?"The lobes merge into one connected region. The tips sit inside the circle.":"The dotted line passes through a gap. The theorem no longer applies and the tips cross the circle.";return`<div class="figure-metrics">${xt("Radius R",s.toFixed(4))}${xt("Right tip",n.toFixed(4))}</div>
        <p>${r}</p>`},foot:"If no line separates the region, it fits in a circle of radius R = 2<sup>1\u22121/n</sup> about the mean of the roots. The touching configuration uses the roots of a scaled Chebyshev polynomial."},[ks.id]:ks,[Fs.id]:Fs,[qe]:{title:"A sieve that breaks every triple",intro:"Divide each number by 3 as many times as possible. Keep it if that count is even. Pick x to see which of x, 2x and 3x survive in the first 81 integers.",start:{x:14},controls:t=>Dt("x","Starting integer x",t,1,27),read({x:t}){return`<table class="figure-table"><thead><tr><th>Number</th><th>Factors of 3</th><th>Set</th></tr></thead>
        <tbody>${[t,2*t,3*t].map((s,n)=>{let r=He(s);return`<tr><th scope="row">${["x","2x","3x"][n]} = ${s}</th><td>${r}</td>
          <td class="figure-${r%2?"miss":"kept"}">${r%2?"Out":"Kept"}</td></tr>`}).join("")}</tbody></table>
        <p>Doubling leaves the count unchanged. Tripling adds one, so x and 3x can never both stay.</p>`},foot:"Over all positive integers, the kept fraction tends to 2/3 + 2/27 + 2/243 + \u22EF = 3/4. This is the largest possible natural density for an infinite set avoiding every such triple."},[Ce]:{title:"Building a union-closed family",intro:"Pick any starting sets. Blue marks your choices and orange marks the unions they force. A line connects sets that differ by one element.",start:{selected:[0,1,3,6]},thumbnail:{selected:[0,1,2,4]},controls:t=>Ae("selected","Starting sets",t,le.map(e=>[e,ae[e]])),read({selected:t}){let{family:e,counts:s}=Ie(t),n=s.map((d,h)=>{let l=d/(e.size||1);return`<div class="figure-bar"><span>${"abc"[h]}</span>
          <svg viewBox="0 0 100 14" preserveAspectRatio="none" aria-hidden="true">
            <rect y="3" width="100" height="8" fill="var(--figure-idle)"/>
            <rect y="3" width="${l*100}" height="8" fill="var(--figure-blue)"/>
            <path d="M50 0V14" stroke="var(--figure-ink)" stroke-width="1.5" vector-effect="non-scaling-stroke"/>
          </svg>
          <span>${e.size?`${d}/${e.size}`:"\u2014"}</span></div>`}),r=Math.max(...s),o=[..."abc"].filter((d,h)=>s[h]===r),i=o.length===1?`Element ${o[0]} occurs`:`Elements ${o.length===3?"a, b and c":o.join(" and ")} each occur`,a=r?`${i} in ${r} of ${e.size} ${e.size===1?"set":"sets"}. The line marks one half.`:"Choose a nonempty set to apply the theorem.";return`<div class="figure-bars">${n.join("")}</div><p>${a}</p>`},foot:"For any finite union-closed family of finite sets containing a nonempty member, the paper guarantees some element occurs in more than 38.5000001% of the sets. Frankl\u2019s open conjecture asks for at least 50%."},[Hs.id]:Hs,[Ys.id]:Ys,[Oe]:dn,[Vt]:{title:"Making change with the fewest coins",intro:"Greedy takes the largest coin that fits, then repeats. Pick a value to use unlimited copies of that coin and every smaller one.",start:{system:9,prefix:4,amount:8},controls:t=>Ae("system","Coin system",t,[[9,"9 values"],[10,"10 values"]])+`<div class="figure-field" role="group" aria-label="Largest available coin">
        <span class="figure-label">Use values through <span data-display="prefix">${Ks("prefix",t)}</span></span>
        <div class="figure-choices figure-prefix">${Hr(t)}</div>
        <div class="figure-legend"><span><b class="figure-kept">+</b> Always optimal</span>
          <span><b class="figure-miss">\u2212</b> Can fail</span></div>
      </div><div class="figure-field figure-amount">
        <button type="button" data-nudge="-1" aria-label="Decrease amount by one">\u2212</button>
        ${Dt("amount","Amount to pay",t,1,ie)}
        <button type="button" data-nudge="1" aria-label="Increase amount by one">+</button>
      </div>`,read(t){let{amount:e,prefix:s,system:n}=t,{greedy:r,optimal:o,firstFailure:i}=Pe(t),a=r.length-o.length;if(s===n)return`<p><strong class="figure-kept">Greedy works for every amount.</strong> ${n===9?"Adding 16 ends the run of five failing prefixes.":"For this pattern the smallest possible last value is 47."}</p>`;let d=a?`Greedy uses ${a} extra coin${a===1?"":"s"}.`:`Greedy is optimal for ${e}.`,h=i===null?"This prefix works for every amount.":i===e?`${e} is the first failure for this prefix.`:`This prefix first fails at ${i}.`;return`<p><strong class="figure-${a?"miss":"kept"}">${d}</strong> ${h}</p>`},step:ii,foot:"Each sign describes the prefix ending at that value. The Kozen\u2013Zaks bound puts the first failure, if any, below the sum of the two largest values. These examples illustrate an AI-reviewed preprint with no proof-assistant verification or human peer review."},[Gs.id]:Gs},oi=Object.freeze(Object.keys(kt)),qr=Object.freeze(Object.fromEntries(oi.map(t=>[t,kt[t].title])));function xt(t,e){return`<div><span class="figure-label"><span>${Cr(t)}</span></span><strong>${e}</strong></div>`}function Cr(t){return t.replace(/ ([ntxR])$/," <var>$1</var>")}function Ks(t,e){return t==="t"?e.t.toFixed(2):t==="test"?`${e.test} / ${ot.length}`:t==="prefix"?Zt(e.system)[e.prefix-1].value:e[t]}var zr=(t,e,s)=>`${100*(t-e)/(s-e)}%`;function Dt(t,e,s,n,r,o=1){return`<label class="figure-field">
    <span class="figure-label"><span>${Cr(e)}</span> <span data-display="${t}">${Ks(t,s)}</span></span>
    <input type="range" min="${n}" max="${r}" step="${o}" value="${s[t]}" data-range="${t}" aria-label="${e}"
      style="--progress:${zr(s[t],n,r)}">
  </label>`}function Br(t,e,s){return e==="selected"?t.selected.includes(Number(s)):String(t[e])===String(s)}function Ae(t,e,s,n){return`<div class="figure-field" role="group" aria-label="${e}">
    <span class="figure-label">${e}</span>
    <div class="figure-choices figure-${t}">${n.map(([r,o])=>`<button type="button" data-choice="${t}" data-value="${r}" aria-pressed="${Br(s,t,r)}">${o}</button>`).join("")}</div></div>`}function Hr({system:t,prefix:e}){return Zt(t).map(({value:s,firstFailure:n},r)=>{let o=n?"greedy can fail":"greedy is always optimal";return`<button type="button" data-choice="prefix" data-value="${r+1}" aria-pressed="${e===r+1}"
      aria-label="${s}, ${o}">
      <span>${s}</span><b aria-hidden="true" class="figure-${n?"miss":"kept"}">${n?"\u2212":"+"}</b>
    </button>`}).join("")}function ii({system:t,prefix:e,amount:s}){let n=Zt(t),r=n[e-1];if(r.greedy[s].length>r.optimal[s].length){let h=n.findIndex((c,p)=>p>=e&&c.greedy[s].length===c.optimal[s].length),l=n[h].value;return{prefix:h+1,amount:s,label:h===e?`Add the coin worth ${l}`:`Use values through ${l}`}}let o=n.findIndex((h,l)=>l>=e-1&&h.firstFailure);if(o<0&&e<t)return{prefix:t,amount:s,label:`Use all ${t} values`};let i=o<0?n.findIndex(h=>h.firstFailure):o,a=n[i].firstFailure,d=o<0?"Return to the first failure":i===e-1?`Try making ${a}`:"Find the next failure";return{prefix:i+1,amount:a,label:d}}function Ir(t){if(!Object.hasOwn(kt,t))return"";let{title:e,intro:s,start:n,controls:r,read:o,step:i,foot:a,workspace:d,supplement:h=""}=kt[t];return`<figure class="figure-lab" data-figure="${t}">
    <figcaption class="figure-caption"><h3>${e}</h3><p>${s}</p></figcaption>
    ${d?d():`<div class="figure-workspace">
      <div class="figure-plot">${$s(t,n)}</div>
      <div class="figure-pane">
        <fieldset class="figure-controls" aria-label="${e}" disabled>${r(n)}</fieldset>
        <div class="figure-reading" aria-live="polite" aria-atomic="true">${o(n)}</div>
        ${i?`<button type="button" class="figure-advance script-only" disabled>${i(n).label}</button>`:""}
      </div>
    </div>`}
    <p class="figure-foot">${a}</p>
    ${h}
  </figure>`}var Er=new WeakSet;function jr(t){let{figure:e}=t.dataset;if(Er.has(t)||!Object.hasOwn(kt,e))return;if(Er.add(t),kt[e].mount)return kt[e].mount(t);let{start:s,read:n,step:r}=kt[e],o={...s},i=t.querySelector("[data-play]"),a=t.querySelector(".figure-advance"),d=t.querySelector(".figure-plot"),h=t.querySelector(".figure-reading"),l=t.querySelector(".figure-controls"),c=l.querySelectorAll("[data-range]"),p=l.querySelectorAll("[data-display]"),f;function u(){d.innerHTML=$s(e,o),h.innerHTML=n(o);for(let b of c)b.value=o[b.dataset.range],b.style.setProperty("--progress",zr(b.valueAsNumber,Number(b.min),Number(b.max)));for(let b of p)b.textContent=Ks(b.dataset.display,o);for(let b of l.querySelectorAll("[data-choice]")){let{choice:v,value:m}=b.dataset;b.setAttribute("aria-pressed",Br(o,v,m))}if(a){a.textContent=r(o).label;for(let v of l.querySelectorAll("[data-nudge]")){let m=o.amount+Number(v.dataset.nudge);v.disabled=m<1||m>ie}let b=document.createElement("span");b.className="figure-transcript",b.textContent=" "+d.firstElementChild.getAttribute("aria-label"),h.firstElementChild.append(b)}i&&(i.textContent=f?"Pause":o.round===4?"Replay":"Play rounds",i.toggleAttribute("data-playing",!!f),t.toggleAttribute("data-motion",!!f))}function g(){clearInterval(f),f=void 0}function $(b,v){if(g(),!(b==="system"&&o.system===Number(v))){if(a&&t.toggleAttribute("data-coin-turn",b!=="amount"),b==="system"){o.system=Number(v);let m=Zt(o.system),w=m.findIndex(y=>y.firstFailure);o.prefix=w+1,o.amount=m[w].firstFailure,l.querySelector(".figure-prefix").innerHTML=Hr(o)}else if(b==="selected"){let m=Number(v);o.selected=o.selected.includes(m)?o.selected.filter(w=>w!==m):[...o.selected,m]}else o[b]=b==="strategy"?v:Number(v);u()}}l.addEventListener("input",({target:b})=>{b.dataset.range&&$(b.dataset.range,b.value)}),l.addEventListener("click",({target:b})=>{let v=b.closest("[data-choice]");v&&$(v.dataset.choice,v.dataset.value),b.dataset.nudge&&$("amount",o.amount+Number(b.dataset.nudge))}),a&&(a.disabled=!1,a.addEventListener("click",()=>{let{prefix:b,amount:v}=r(o);o.prefix=b,o.amount=v,t.setAttribute("data-coin-turn",""),u()})),d.addEventListener("click",({target:b})=>{let v=b.closest("[data-test], [data-set]");v&&(v.dataset.test?$("test",v.dataset.test):$("selected",v.dataset.set))}),i?.addEventListener("click",()=>{f?g():(o.round===4&&(o.round=1),f=setInterval(()=>{if(!t.isConnected)return g();o.round++,o.round===4&&g(),u()},2e3)),u()}),l.disabled=!1}function Qs(t=document){t.matches?.(".figure-lab[data-figure]")?jr(t):t.querySelectorAll(".figure-lab[data-figure]").forEach(jr)}Qs(document);var W=document.querySelector(".figure-window");if(W?.showModal){let r=function(){let o=t.findIndex(d=>d.dataset.plate===location.hash.slice(1));if(o<0){W.close();return}let i=t[o],a=i.dataset.plate;s.textContent="Figure "+String(o+1).padStart(2,"0")+" / "+String(t.length).padStart(2,"0"),n.href=i.getAttribute("href").split("#")[0],W.setAttribute("aria-label",qr[a]),e.innerHTML=Ir(a),Qs(e),W.open||W.showModal(),W.scrollTop=0},t=[...document.querySelectorAll("a[data-plate]")],e=W.querySelector(".gallery-live"),s=W.querySelector("[data-caption]"),n=W.querySelector(".gallery-paper a");for(let o of t)o.setAttribute("aria-haspopup","dialog"),o.addEventListener("click",i=>{i.metaKey||i.ctrlKey||i.altKey||i.shiftKey||(i.preventDefault(),history.pushState({figure:!0},"","#"+o.dataset.plate),r())});for(let o of W.querySelectorAll("[data-step]"))o.addEventListener("click",()=>{let a=(t.findIndex(d=>d.dataset.plate===location.hash.slice(1))+t.length+Number(o.dataset.step))%t.length;history.replaceState(history.state,"","#"+t[a].dataset.plate),r()});W.addEventListener("close",()=>{W.open||(e.replaceChildren(),t.some(o=>o.dataset.plate===location.hash.slice(1))&&(history.state?.figure?history.back():history.replaceState(null,"",location.pathname+location.search)))}),window.addEventListener("hashchange",r),r()}
