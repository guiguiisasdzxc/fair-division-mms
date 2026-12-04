"use strict";
// Run with Node.js. No dependencies. All interval coordinates are in twelfths.
// Goods are the twelve off-diagonal matrix cells in row order, a through l.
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


function partition(p) {
  let used = 0;
  for (const m of p) {
    assert.equal(used & m, 0);
    used |= m;
  }
  assert.equal(p.length, 4);
  assert.equal(used, full);
}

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


// Return a full allocation or null. The four predicates may differ and need
// not be monotone. Every submask of the remaining goods is eligible.
function findAllocation(ok) {
  function find(remaining, agent) {
    if (agent === 3) return ok[3][remaining] ? [remaining] : null;
    for (let m = remaining; m; m = (m-1) & remaining) {
      if (!ok[agent][m]) continue;
      const tail = find(remaining ^ m, agent+1);
      if (tail) return [m,...tail];
    }
    return null; // A score of T>0 always requires a nonempty bundle.
  }
  const allocation = find(full,0);
  if (allocation) {
    partition(allocation);
    assert.ok(allocation.every((m,t) => ok[t][m]));
  }
  return allocation;
}

function instance(w, orientation, T) {
  const unit = shifts(orientation), d = unit.map(sums), b = sums(w);
  const cap = unit.map(v => 12*Math.min(...w.filter((_,j) => v[j] < 0)));
  // MMS=T by the four row (type A) or column (type B) bundles and total 4T.
  for (let i=0; i<4; i++) {
    for (let k=0; k<4; k++) {
      const m=cells.reduce((acc,rc,j) => rc[i < 2 ? 0 : 1]===k ? acc | (1<<j) : acc,0);
      assert.equal(b[m],T);
      assert.equal(d[i][m],0);
    }
  }
  return {w, b, d, cap, T};
}

function boxWitness({b,d,T},lo,hi) {
  return findAllocation(d.map((s,i) => b.map((x,m) =>
    12*x + s[m]*(s[m]<0 ? hi[i] : lo[i]) >= 12*T)));
}

// A recursive cover is needed only when different subboxes need different
// allocations. Bundle acceptance can change only at a threshold (T-b)/d.
// With |d|<=3 all cuts are exact integers on the scale used here.
function coverBox(z,lo,hi) {
  if (boxWitness(z,lo,hi)) return true;
  let axis=-1, cuts=[];
  for (let i=0; i<4; i++) {
    const inner=new Set();
    for (let m=1; m<=full; m++) {
      const d=z.d[i][m];
      if (!d) continue;
      const cut=12*(z.T-z.b[m])/d;
      assert.ok(Number.isInteger(cut));
      if (lo[i]<cut && cut<hi[i]) inner.add(cut);
    }
    if (inner.size>cuts.length) { axis=i; cuts=[...inner].sort((a,b)=>a-b); }
  }
  if (axis<0) return false;
  const mid=cuts[cuts.length>>1], left=hi.slice(), right=lo.slice();
  left[axis]=right[axis]=mid;
  return coverBox(z,lo,left) && coverBox(z,right,hi);
}

function certifyPhase(z,thresholds) {
  const {T,b,d,cap}=z;
  // In the open failure box, each agent may choose her own amplitude.
  // A bundle attaining T somewhere in (0,u) has either an endpoint value
  // strictly above T, or the constant value T. This also handles negative d.
  const possible=d.map((s,i)=>b.map((x,m)=>
    x>T || 12*x+s[m]*thresholds[i]>12*T || (x===T && s[m]===0)));
  assert.equal(findAllocation(possible),null);
  for (let i=0; i<4; i++) {
    const lo=[0,0,0,0], hi=cap.slice();
    hi[i]=0;
    assert.ok(boxWitness(z,lo,hi)); // The four faces with a zero amplitude.
    if (cap[i]>=thresholds[i]) {
      lo[i]=thresholds[i];
      assert.ok(coverBox(z,lo,cap)); // Includes equality at the threshold.
    }
  }
}

const weights=[1,9,9,8,5,6,3,12,4,8,6,5];
const distinguished=[0,0,1,1];
const example=instance(weights,distinguished,19);
assert.deepEqual(example.cap,[48,48,48,48]);
certifyPhase(example,[12,12,6,6]);
console.log("T=19: domain [0,4]^4. Full MMS iff some s=0, max(row s)>=1, or max(column s)>=1.");

// Census for T=17 and 18. Recent witnesses speed up the check. At zero
// amplitude all four base scores must equal T. For a box-wide allocation
// the four slopes must also be nonnegative for agents with positive cap.
function census(T) {
  const patterns=[[0,0,0,0],[0,0,1,1],[0,1,0,0],[0,0,0,1],[0,1,0,1]];
  const scans=patterns.map(orientation=>{
    const d=shifts(orientation).map(sums),recent=[];
    return w=>{
      if (recent.some(p=>p.every(m=>{
        let total=0;
        for (let u=m;u;u&=u-1) total+=w[31-Math.clz32(u & -u)];
        return total===T;
      }))) return false; // Only globally nonnegative-slope witnesses are cached.
      const b=sums(w);
      const p=findAllocation(d.map(v=>b.map((x,m)=>x===T && v[m]>=0)));
      if (p) {
        recent.unshift(p);
        if (recent.length>96) recent.pop();
        return false;
      }
      const z=instance(w,orientation,T);
      if (z.cap.includes(0)) {
        assert.ok(boxWitness(z,[0,0,0,0],z.cap));
        return false;
      }
      certifyPhase(z,[6,6,6,6]);
      return true;
    };
  });
  const count=[0,0,0,0,0];
  let n=0;
  for (const w of tables(T)) {
    n++;
    for (let i=0;i<5;i++) if (scans[i](w)) count[i]++;
  }
  assert.equal(n,T===17 ? 145521 : 189202);
  assert.deepEqual(count,T===17 ? [0,24,0,0,0] : [0,78,0,0,0]);
  console.log("T="+T+":",n*5,"table/orientation cases;",count[1],"exceptional cases; half-threshold certified.");
}
// The five orientations quotient swaps within pairs and simultaneous reversal
// of both cycles. For T=1..16 see the companion verify_cube_phase.js.
census(17);
census(18);
