// Execute frozen independent namespace sources rather than editing them.
'use strict';
const fs = require('node:fs'), vm = require('node:vm'), path=require('node:path');
function call(file,expr) {
 let src=fs.readFileSync(path.join(__dirname,file),'utf8');
 return vm.runInNewContext(src+'\n'+expr);
}
const d=call('source.js','[outerSieve(),thinCert(),panel(true),panel(false)]');
const n=call('neumann.js','[nsieve(),npanel(true),fem(10,4,44),fem(10,4,43),thinNpanel(),nthin()]');
function eq(a,b){if(JSON.stringify(a)!==JSON.stringify(b))throw Error(JSON.stringify({got:a,expected:b}));}
eq([d[0].tests,d[0].minMargin,d[0].at,d[1].cells,d[1].passed,d[2].seen,d[2].negative,d[3].negative],[3434609,142506,586,5857,2929,3922,0,3]);
eq([n[0].tests,n[0].nbad,n[0].minMargin,n[0].at,n[1].seen,n[1].negative,n[2].pos,n[2].neg,n[3].pos,n[3].neg,n[4].seen,n[4].negative,n[5].seen,n[5].negative],[3436048,0,10240,961,10622,0,6,99,5,100,794,0,6024,0]);
console.log(JSON.stringify({dirichlet:d,neumann:n},null,2));
