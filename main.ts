import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const TOTAL = 1e6;

let W = 0, H = 0, N = 0, L = 0;
let off: Int32Array, std: Int32Array, len: Int32Array, clues: Int32Array[];
let F = new Uint8Array(0), B = new Uint8Array(0), pe = new Int32Array(0), df = new Int32Array(0), ce = new Uint8Array(0);
let Q = new Int32Array(0), inQ = new Uint8Array(0);
let qh = 0, qt = 0, qn = 0, work = 0, limit = 0;
let found: Int8Array | null = null, bestCell = -1, bestVal = 0;
class Out extends Error {}

function enq(m: number) { if (!inQ[m]) { inQ[m] = 1; Q[qt++ % L] = m; qn++; } }

function solveLine(g: Int8Array, l: number): boolean {
  const o = off[l], s = std[l], n = len[l], b = clues[l], k = b.length, n1 = n + 1;
  pe[0] = 0;
  for (let i = 0; i < n; i++) pe[i + 1] = pe[i] + (g[o + i * s] === 2 ? 1 : 0);
  F[0] = 1;
  for (let i = 1; i <= n; i++) F[i] = F[i - 1] && g[o + (i - 1) * s] !== 1 ? 1 : 0;
  for (let j = 1; j <= k; j++) {
    const r = j * n1, bl = b[j - 1];
    F[r] = 0;
    for (let i = 1; i <= n; i++) {
      let v = F[r + i - 1] && g[o + (i - 1) * s] !== 1 ? 1 : 0;
      const st = i - bl;
      if (!v && st >= 0 && pe[i] === pe[st]) v = st === 0 ? (j === 1 ? 1 : 0) : g[o + (st - 1) * s] !== 1 && F[r - n1 + st - 1] ? 1 : 0;
      F[r + i] = v;
    }
  }
  if (!F[k * n1 + n]) return false;
  const kr = k * n1;
  B[kr + n] = 1;
  for (let i = n - 1; i >= 0; i--) B[kr + i] = B[kr + i + 1] && g[o + i * s] !== 1 ? 1 : 0;
  for (let j = k - 1; j >= 0; j--) {
    const r = j * n1, bl = b[j];
    B[r + n] = 0;
    for (let i = n - 1; i >= 0; i--) {
      let v = B[r + i + 1] && g[o + i * s] !== 1 ? 1 : 0;
      const e = i + bl;
      if (!v && e <= n && pe[e] === pe[i]) v = e === n ? (j === k - 1 ? 1 : 0) : g[o + e * s] !== 1 && B[r + n1 + e + 1] ? 1 : 0;
      B[r + i] = v;
    }
  }
  for (let i = 0; i <= n; i++) { df[i] = 0; ce[i] = 0; }
  for (let i = 0; i < n; i++) {
    if (g[o + i * s] === 1) continue;
    for (let j = 0; j <= k; j++) if (F[j * n1 + i] && B[j * n1 + i + 1]) { ce[i] = 1; break; }
  }
  for (let j = 0; j < k; j++) {
    const bl = b[j], r = j * n1;
    for (let st = 0; st + bl <= n; st++) {
      const e = st + bl;
      if (pe[e] !== pe[st]) continue;
      if (st === 0 ? j !== 0 : g[o + (st - 1) * s] === 1 || !F[r + st - 1]) continue;
      if (e === n ? j !== k - 1 : g[o + e * s] === 1 || !B[r + n1 + e + 1]) continue;
      df[st]++; df[e]--;
    }
  }
  let acc = 0;
  for (let i = 0; i < n; i++) {
    acc += df[i];
    const c = o + i * s, f = acc > 0, e = ce[i] === 1;
    if (!f && !e) return false;
    if (g[c] === 0 && f !== e) {
      g[c] = f ? 1 : 2;
      const x = c % W;
      enq(l < H ? x + H : (c - x) / W);
    }
  }
  return true;
}

function clearQ() { while (qn) { inQ[Q[qh++ % L]] = 0; qn--; } qh = qt = 0; }
function push(c: number) { const x = c % W; enq((c - x) / W); enq(x + H); }
function propagate(g: Int8Array): boolean {
  while (qn) {
    const l = Q[qh++ % L]; qn--; inQ[l] = 0; work++;
    if (!solveLine(g, l)) { clearQ(); return false; }
  }
  qh = qt = 0;
  return true;
}
function unknowns(g: Int8Array) { let u = 0; for (let i = 0; i < N; i++) if (g[i] === 0) u++; return u; }

function probeAll(g: Int8Array): boolean {
  let changed = true;
  while (changed) {
    changed = false; bestCell = -1;
    let bestScore = -1;
    for (let i = 0; i < N; i++) {
      if (g[i] !== 0) continue;
      if (work > limit) throw new Out();
      const a = g.slice(); a[i] = 1; push(i); const oa = propagate(a);
      if (oa && unknowns(a) === 0) { found = a; return true; }
      const b = g.slice(); b[i] = 2; push(i); const ob = propagate(b);
      if (ob && unknowns(b) === 0) { found = b; return true; }
      if (!oa && !ob) return false;
      if (!oa || !ob) { g.set(oa ? a : b); changed = true; continue; }
      let na = 0, nb = 0, agree = false;
      for (let j = 0; j < N; j++) {
        if (g[j] !== 0) continue;
        if (a[j] !== 0) na++;
        if (b[j] !== 0) nb++;
        if (a[j] !== 0 && a[j] === b[j]) { g[j] = a[j]; push(j); agree = true; }
      }
      if (agree) { if (!propagate(g)) return false; changed = true; continue; }
      const sc = Math.min(na, nb) * 10000 + na + nb;
      if (sc > bestScore) { bestScore = sc; bestCell = i; bestVal = na >= nb ? 1 : 2; }
    }
  }
  return true;
}

function dfs(g: Int8Array): boolean {
  if (!probeAll(g)) return false;
  if (found) return true;
  if (bestCell < 0) { found = g; return true; }
  const c = bestCell, v = bestVal;
  for (const side of [v, 3 - v]) {
    const a = g.slice(); a[c] = side; push(c);
    if (propagate(a) && dfs(a)) return true;
  }
  return false;
}

function check(g: Int8Array): boolean {
  for (let l = 0; l < L; l++) {
    const o = off[l], s = std[l], n = len[l], b = clues[l];
    let j = 0, run = 0;
    for (let i = 0; i <= n; i++) {
      if (i < n && g[o + i * s] === 1) run++;
      else if (run) { if (b[j++] !== run) return false; run = 0; }
    }
    if (j !== b.length) return false;
  }
  return true;
}

function solve(text: string, budget: number): Int8Array | null {
  const ls = text.trim().split(/\r?\n/);
  [W, H] = ls[0].trim().split(/\s+/).map(Number);
  N = W * H; L = W + H;
  off = new Int32Array(L); std = new Int32Array(L); len = new Int32Array(L); clues = [];
  let mk = 1;
  for (let l = 0; l < L; l++) {
    const t = (ls[1 + l] ?? '0').trim();
    const c = t === '0' || t === '' ? new Int32Array(0) : Int32Array.from(t.split(/\s+/).map(Number));
    clues.push(c); mk = Math.max(mk, c.length);
    if (l < H) { off[l] = l * W; std[l] = 1; len[l] = W; } else { off[l] = l - H; std[l] = W; len[l] = H; }
  }
  const mn = Math.max(W, H) + 2;
  F = new Uint8Array((mk + 1) * mn); B = new Uint8Array((mk + 1) * mn);
  pe = new Int32Array(mn); df = new Int32Array(mn); ce = new Uint8Array(mn);
  Q = new Int32Array(L); inQ = new Uint8Array(L); qh = qt = qn = 0;
  const g = new Int8Array(N);
  found = null; work = 0; limit = budget;
  for (let l = 0; l < L; l++) enq(l);
  try {
    if (propagate(g)) dfs(g.slice());
  } catch (e) { if (!(e instanceof Out)) throw e; clearQ(); }
  return found && check(found) ? found : null;
}

const items = readdirSync(I).sort().map((id) => {
  const t = readFileSync(join(I, id, 'puzzle.txt'), 'utf8');
  const [w, h] = t.trim().split(/\s+/).map(Number);
  return { id, t, w, h, n: w * h, res: null as Int8Array | null };
});
const order = [...items].sort((a, b) => a.n - b.n || (a.id < b.id ? -1 : 1));
let left = TOTAL;
for (let pass = 0; pass < 2; pass++) {
  const todo = order.filter((it) => !it.res);
  let cells = todo.reduce((s, it) => s + it.n, 0);
  for (const it of todo) {
    const budget = Math.floor(left * it.n / cells);
    cells -= it.n;
    if (budget < 1000) continue;
    try { it.res = solve(it.t, budget); } catch { it.res = null; }
    left -= Math.min(work, budget);
  }
}
for (const it of items) {
  const g = it.res;
  let s = '';
  for (let y = 0; y < it.h; y++) {
    for (let x = 0; x < it.w; x++) s += g && g[y * it.w + x] === 1 ? '#' : '.';
    s += '\n';
  }
  mkdirSync(join(O, it.id), { recursive: true });
  writeFileSync(join(O, it.id, 'solution.txt'), s);
}
