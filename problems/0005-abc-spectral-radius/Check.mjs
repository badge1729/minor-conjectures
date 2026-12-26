// Compare three independent tests on every labelled simple graph through order six (seven with --seven).
// Spectral computation uses the original real symmetric ABC adjacency matrix.
function radius(g) {
  const n=g.length, d=g.map(a=>a.length);
  const A=g.map((adj,i)=>Array.from({length:n},(_,j)=>
    adj.includes(j) ? Math.sqrt((d[i]+d[j]-2)/(d[i]*d[j])) : 0));
  for(let iter=0; iter<200*n*n; ++iter) {
    let p=0,q=0,peak=0;
    for(let i=0;i<n;++i) for(let j=i+1;j<n;++j) {
      const e=Math.abs(A[i][j]);
      if(e>peak) {peak=e; p=i; q=j}
    }
    if(peak<1e-13) {
      const diag=Math.max(...A.map((a,i)=>Math.abs(a[i])));
      return {diag,residual:(n-1)*peak};
    }
    const t=(A[q][q]-A[p][p])/(2*A[p][q]);
    const u=(t<0?-1:1)/(Math.abs(t)+Math.hypot(t,1));
    const c=1/Math.hypot(1,u),s=c*u;
    A[p][p]-=u*A[p][q]; A[q][q]+=u*A[p][q];
    A[p][q]=A[q][p]=0;
    for(let k=0;k<n;k++) if(k!==p&&k!==q) {
      const a=A[k][p],b=A[k][q];
      A[k][p]=A[p][k]=c*a-s*b;
      A[k][q]=A[q][k]=s*a+c*b;
    }
  }
  throw Error('Jacobi iteration did not converge');
}
function shape(g) {
  return g.every((adj,x)=>adj.length<3 || (adj.length===3 && adj.every(y=>
    g[y].length===1 || (g[y].length===2 && g[y].every(z=>z===x||g[z].length===1)))));
}
function witness(g) {
  const d=g.map(adj=>adj.length);
  const near=g.map(adj=>adj.some(y=>d[y]>=3));
  const mid=g.map((adj,x)=>d[x]===2&&near[x]);
  const rim=g.map((adj,x)=>d[x]===2&&!near[x]&&adj.some(y=>mid[y]));
  const w=g.map((adj,x)=>d[x]>=3?24:near[x]?d[x]===2?16:24:
    adj.some(y=>mid[y])?d[x]===2?4:8:adj.some(y=>rim[y])?1:0);
  let gap=0;
  g.forEach((adj,x)=>{
    let row=0;
    for(const y of adj) {
      const a=2*(d[x]+d[y]-2)*w[x]*w[y], r=Math.floor(Math.sqrt(a));
      if(!(r*r<=a&&a<(r+1)*(r+1))) throw Error('Invalid integer radical');
      row+=r;
    }
    const slack=row-2*d[x]*w[x];
    if(slack<0) throw Error('Negative row slack');
    gap+=slack;
  });
  return gap;
}
function connected(g) {
  const seen=new Set([0]);
  for(const i of seen) for(const j of g[i]) seen.add(j);
  return seen.size===g.length;
}
let total=0, maxResidual=0, equalityError=0, nearestAbove=Infinity;
const limit = process.argv.includes('--seven') ? 7 : 6;
const tolerance = 1e-10;
for(let n=1;n<=limit;++n) {
  const count=2**(n*(n-1)/2);
  let accepted=0, conn=0, paths=0, cycles=0, spiders=0;
  for(let mask=0;mask<count;++mask) {
    const g=Array.from({length:n},()=>[]);
    let bit=1;
    for(let i=0;i<n;i++) for(let j=i+1;j<n;j++,bit*=2) if(mask&bit) {
      g[i].push(j); g[j].push(i);
    }
    const {diag,residual}=radius(g), good=shape(g), gap=witness(g);
    maxResidual=Math.max(maxResidual,residual);
    if(!Number.isFinite(diag)||good!==(diag<=Math.SQRT2+tolerance)||good!==(gap===0))
      throw Error(JSON.stringify({n,mask,g,diag,good,gap}));
    if(!good) nearestAbove=Math.min(nearestAbove,diag-Math.SQRT2);
    if(good) ++accepted;
    if(connected(g)) {
      ++conn;
      if(good) {
        const branching=g.filter(a=>a.length===3).length;
        if(branching>1) throw Error('Extra centre');
        if(branching) ++spiders;
        else if(g.every(a=>a.length===2)) ++cycles;
        else {
          if (diag + tolerance >= Math.SQRT2) throw Error('Path lacks strict inequality');
          ++paths;
          continue;
        }
        if (Math.abs(diag - Math.SQRT2) > tolerance) throw Error('Expected equality');
        equalityError=Math.max(equalityError,Math.abs(diag-Math.SQRT2));
      }
    }
  }
  // For n = 4,5,6,7, expect exactly one claw type per order.
  // Divide n! by the permutations of the equal-length arms.
  const expected = [0, 0, 0, 0, 4, 60, 360, 840];
  if (spiders !== expected[n]) throw Error('Unexpected number of short claws');
  total+=count;
  console.log({n,count,accepted,connected:conn,paths,cycles,spiders});
}
console.log({total,mismatches:0,maxResidual,equalityError,nearestAbove});
