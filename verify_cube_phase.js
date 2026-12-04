"use strict";

// Run: node verify_cube_phase.js
// Standard library only. All certificate checks use integer arithmetic.
// Agents 0,1 preserve rows; 2,3 preserve columns. Goods are labelled a..l.
const assert = require("node:assert/strict");
const full = 4095;
const cells = [];
for (let r = 0; r < 4; r++) {
  for (let c = 0; c < 4; c++) if (r !== c) cells.push([r, c]);
}

function shifts(directions) {
  return directions.map((flip, agent) => cells.map(([r, c]) => {
    if (agent >= 2) [r, c] = [c, r];
    if (r === 0) return 0;
    if (c === 0) return 1;
    return c === 1 + (r - 1 + (flip ? 2 : 1)) % 3 ? -1 : 0;
  }));
}

function sums(values) {
  const result = new Int32Array(full + 1);
  for (let m = 1; m <= full; m++) {
    const bit = m & -m;
    result[m] = result[m ^ bit] + values[31 - Math.clz32(bit)];
  }
  return result;
}

function mask(labels) {
  return [...labels].reduce((m, c) => m | (1 << (c.charCodeAt(0) - 97)), 0);
}

function partition(p) {
  let used = 0;
  for (const m of p) {
    assert.equal(used & m, 0);
    used |= m;
  }
  assert.equal(p.length, 4);
  assert.equal(used, full);
}

const w = [1,8,8,3,7,7,3,12,2,11,4,2];
const delta = shifts([0,0,1,1]);
const base = sums(w), slopes = delta.map(sums);
const axes = [["abc","def","ghi","jkl"],["dgj","ahk","bel","cfi"]]
  .map(axis => axis.map(mask));
for (const axis of axes) partition(axis);
for (let t = 0; t < 4; t++) {
  const own = axes[t >> 1], other = axes[1 - (t >> 1)];
  assert.deepEqual(own.map(m => [base[m],slopes[t][m]]), Array(4).fill([17,0]));
  assert.deepEqual(other.map(m => slopes[t][m]), [3,-1,-1,-1]);
  assert.equal(Math.min(...w.filter((_, j) => delta[t][j] < 0)), 2);
}
// Therefore MMS = 17 throughout [0,2]^4. Giving the distinguished
// row/column to the partner of a minimum-amplitude agent guarantees 17-min(s).
for (let m = 0; m <= full; m++) {
  if (base[m] <= 16) assert.ok(slopes.every(v => v[m] <= 2));
}

// For any strongest agent we can give that agent 16+2s, and everyone
// else at least 17 throughout the box. Agents in each pair are interchangeable.
const rowWitness = ["gjl","def","ahk","bci"].map(mask);
const colWitness = ["jkl","ghi","acf","bde"].map(mask);
for (let t = 0; t < 4; t++) {
  const p = (t < 2 ? rowWitness : colWitness).slice();
  if (t % 2) [p[t],p[t-1]] = [p[t-1],p[t]];
  partition(p);
  for (let i = 0; i < 4; i++) {
    if (i === t) assert.deepEqual([base[p[i]],slopes[i][p[i]]], [16,2]);
    else assert.ok(Math.min(base[p[i]],base[p[i]]+2*slopes[i][p[i]]) >= 17);
  }
}

const balanced = [];
for (let m = 1; m <= full; m++) if (base[m] === 17) balanced.push(m);
const counts = new Map();
function equalPartitions(rem, path) {
  if (!rem) {
    partition(path);
    const nA = path.filter(m => slopes[0][m] >= 0).length;
    const nB = path.filter(m => slopes[2][m] >= 0).length;
    const bothTypes = path.filter(m => slopes[0][m] >= 0 || slopes[2][m] >= 0).length;
    assert.ok(nA < 2 || nB < 2 || bothTypes < 4);
    const key = [nA,nB,bothTypes].join(",");
    counts.set(key,(counts.get(key) || 0)+1);
    return;
  }
  const first = rem & -rem;
  for (const m of balanced) {
    if ((m & first) && (m & rem) === m) equalPartitions(rem ^ m,[...path,m]);
  }
}
equalPartitions(full,[]);
assert.equal(balanced.length,52);
assert.deepEqual([...counts].sort(),[["1,4,4",2],["2,3,3",2],["3,2,3",2],["4,1,4",2]]);
// Every partition has a bundle of base <=16, or all four have base 17.
// In the second case some assigned agent has integer slope <= -1.
// With the two constructive lower bounds above, this proves the exact
// capped bottleneck and the feasibility condition for ALL real amplitudes.
console.log("T=17: 52 balanced bundles; 8 unordered balanced partitions.");
console.log("For 0<=s_i<=2: min(17,opt) = 17-max(0,min(min(s),1-2*max(s))).");
console.log("Full MMS iff min(s)=0 or max(s)>=1/2. Worst ratio 50/51 at all s_i=1/3.");

// Enumerate all nonnegative integer base matrices of smaller positive margin.
// Five free entries fix the other seven by the row and column equations.
function* tables(t) {
  for (let a=0; a<=t; a++) for (let b=0; b<=t-a; b++) {
    const c=t-a-b;
    for (let d=0; d<=t; d++) {
      for (let e=Math.max(0,c-d); e<=Math.min(t-d,t-b); e++) {
        const f=t-d-e, i=t-c-f;
        for (let g=Math.max(0,a-i); g<=Math.min(t-i,t-d); g++) {
          const h=t-i-g;
          yield [a,b,c,d,e,f,g,h,i,t-d-g,t-a-h,t-b-e];
        }
      }
    }
  }
}

function universalVerifier(t, orientation) {
  const unit = shifts(orientation), ds = unit.map(sums);
  const drains = unit.map(v => v.flatMap((x,j) => x < 0 ? [j] : []));
  const recent = [];
  return function verify(weights) {
    const cap = drains.map(js => Math.min(...js.map(j => weights[j])));
    // Bundle value is affine in own amplitude. Its minimum on [0,cap]
    // is attained at an endpoint. A passing allocation covers the full box.
    function worst(m,agent,b) {
      return b + Math.min(0,cap[agent]*ds[agent][m]);
    }
    for (let i=0; i<recent.length; i++) {
      const p=recent[i];
      if (p.every((m,agent) => {
        let b=0;
        for (let u=m; u; u&=u-1) b+=weights[31-Math.clz32(u & -u)];
        return worst(m,agent,b)>=t;
      })) {
        if (i) [recent[i-1],recent[i]]=[recent[i],recent[i-1]];
        return;
      }
    }
    const b = sums(weights);
    function find(rem,agent) {
      if (agent===3) return worst(rem,agent,b[rem])>=t ? [rem] : null;
      for (let m=rem; m; m=(m-1)&rem) {
        if (worst(m,agent,b[m])<t) continue;
        let u=m;
        while (u && worst(m^(u & -u),agent,b[m^(u & -u)])<t) u&=u-1;
        if (u) continue;
        const tail=find(rem^m,agent+1);
        if (tail) return [m,...tail];
      }
      return null;
    }
    const p=find(full,0);
    assert.ok(p,"Missing universal allocation for "+[t,orientation,weights].join("/"));
    partition(p);
    assert.ok(p.every((m,i) => worst(m,i,b[m])>=t));
    recent.unshift(p);
    if (recent.length>96) recent.pop();
  };
}

// Swaps within types and simultaneous relabelling of indices 1,2,3
// (an odd permutation reverses all cycle directions) give these five orbits.
const orientations=[[0,0,0,0],[0,0,1,1],[0,1,0,0],[0,0,0,1],[0,1,0,1]];
let n=0;
for (let t=1; t<17; t++) {
  const checks=orientations.map(o => universalVerifier(t,o));
  for (const weights of tables(t)) {
    n++;
    for (const check of checks) check(weights);
  }
}
assert.equal(n,380816);
console.log("T=1..16:", n, "integer base tables;",5*n,"orientation/table cases passed.");
