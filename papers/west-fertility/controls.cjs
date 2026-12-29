'use strict';
const fs=require('node:fs'),path=require('node:path'),vm=require('node:vm'),assert=require('node:assert/strict');
const s=fs.readFileSync(path.join(__dirname,'descending.cjs'),'utf8');
const mutants=[['interleavings',s.replace('s+=p[j]*q[i-j];','let c=1;for(let z=1;z<=j;z++)c=c*(i-z+1)/z;s+=c*p[j]*q[i-j];')],['no-inner-pads',s.replace('for(let t=1;;t++){let z=pads(t,r+1);if(!z)break;let q=convolution(z,p);','for(let t=1;t<1;t++){let z=pads(t,r+1);if(!z)break;let q=convolution(z,p);')]];
assert(!require('./descending.cjs')(900).gap.includes(95));for(const [tag,a] of mutants){assert.notEqual(a,s);const mod={exports:null};vm.runInNewContext(a,{module:mod});const m=mod.exports(900);assert(m.gap.includes(95));console.log(tag,'incorrectly excludes 95; negative control passed ('+m.gap.length+' misses)');}
