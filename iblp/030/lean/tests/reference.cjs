'use strict';
// Optional numerical tests only. Use a trusted local checkout and TypeScript.
const fs = require('node:fs');
const path = require('node:path');
const crypto = require('node:crypto');
const assert = require('node:assert/strict');
if (process.argv.length !== 5) throw new Error('Pass <NER src> <typescript package directory> <output.tsv>');
const src = path.resolve(process.argv[2]);
const ts = require(path.resolve(process.argv[3]));
const cached = new Map();

function load(file) {
  if (cached.has(file)) return cached.get(file);
  if (!file.startsWith(src + path.sep)) throw new Error('Source path outside supplied checkout');
  const m = {};
  cached.set(file, m);
  const source = fs.readFileSync(file, 'utf8');
  const js = ts.transpileModule(source, { compilerOptions:
    { target: ts.ScriptTarget.ES2022, module: ts.ModuleKind.CommonJS } }).outputText;
  const dependency = id => {
    if (id.startsWith('@/')) return load(path.join(src, id.slice(2)));
    if (id.startsWith('.')) return load(path.resolve(path.dirname(file), id));
    throw new Error('Unexpected import ' + id);
  };
  Function('exports', 'require', js)(m, dependency);
  return m;
}
function blob(file) {
  const data = Buffer.from(fs.readFileSync(path.join(src, file), 'utf8').replace(/\r\n/g,'\n'));
  return crypto.createHash('sha1').update('blob ' + data.length + '\0').update(data).digest('hex');
}
const den = 'notations/DEN/DEN2.ts';
const conventions = 'notations/notation_utils.ts';
assert.equal(blob(den), '8fe891d17082a88c9872ca2dbe456042a4f8aaa9');
assert.equal(blob(conventions), 'e5a21685046eac3839c849dc84ddc59e19930f29');
const I = load(path.join(src,den)).DEN2;
const op = is => I.display_equiv['op seq'].from_display(is.join(','));
const key = x => x.map(([d,r]) => r.slice(0,-d).concat(r.slice(-1)).map(p=>p[0]).join(',')).join('|');
const tests = [];
const counts = Object.create(null);
function add(name, is, n, x) {
  const label = I.display.plain(x);
  counts[name] = (counts[name] || 0) + 1;
  tests.push([name, is.join(','), n, label, key(x)].join('\t'));
}
const trials = [
  "0,3,0,2,1,0,2,4,3,3,3",
  "0,3,0,2,1,0,2,1,0,1,3,2,2,2,2,1,2",
  "0,3,0,2,1,3,2,0,0,0,0,0,0,4,2,0,0,1,2",
  "0,3,0,3,2,0,0,0,0,0,0,0,0,3,4,3,1,3,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,3"
].map(s=>s.split(',').map(Number));
for (const seq of trials) {
  let prev;
  for (let n=1; n<=seq.length; n++) {
    const is=seq.slice(0,n);
    const x=op(is);
    if (prev) assert(I.compare(x,prev)<0);
    prev=x;
    add('op',is,0,x);
  }
}
// Bound only the test corpus. The theorem is uniform in every index and length.
for (let i=0; i<=8; i++) add('op',[i],0,op([i]));
let layer=[[0,3,0]];
for (let level=0; level<4; level++) {
  const next=[];
  for (const is of layer) {
    const x=op(is);
    add('op',is,0,x);
    if (x.length>45 || !x.length) continue;
    if (level<3 || is[3]===3) {
      for (const name of ['FS','FS_alter','FS_short']) {
        for (let n=0; n<=4; n++) {
          const z=I[name](x,n);
          assert(I.compare(z,x)<0);
          add(name,is,n,z);
        }
      }
    }
    if (level<3) for (let n=0; n<=4; n++) next.push(is.concat(n));
  }
  layer=next;
}
const data=tests.join('\n')+'\n';
fs.writeFileSync(process.argv[4],data,{flag:'wx'});
console.log(counts);
console.log('TSV SHA256',crypto.createHash('sha256').update(data).digest('hex'));
