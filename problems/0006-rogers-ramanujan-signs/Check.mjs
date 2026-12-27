// Long division directly from the two original denominator products.
const N = 10000;
for (const r of [1,2]) {
  const a = Array(N+1).fill(0n);
  a[0] = 1n;
  for (let k=1; k<=N; ++k) {
    for (let i=k; i<=N; ++i) a[i] -= a[i-k];
    if (k%5 === r || k%5 === 5-r)
      for (let i=k; i<=N; ++i) a[i] += a[i-k];
  }
  const zeros = [];
  for (let i=0; i<=N; ++i) {
    if (a[i]===0n) zeros.push(i);
    if ((i%2===0 ? a[i] : -a[i])<0n) throw Error("Sign mismatch at degree " + i);
  }
  if (JSON.stringify(zeros)!==JSON.stringify(r===1?[1,2]:[])) throw Error("Unexpected zero");
  console.log(JSON.stringify({series: r===1?'G':'H',through:N,zeros,
    first:a.slice(0,12).map(Number),last:a[N].toString()}));
}
