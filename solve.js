// twin-scan: a faster drop-in for makefun-diff 1.0.0's diffPatch (same edit script, same patch, byte for byte).
//
// How it stays identical: lines are cut the same way (after every "\n"), then each distinct line gets a small
// integer id, so the search compares numbers instead of strings. The search is the same greedy Myers walk as the
// reference (d = 0, 1, 2, ...; diagonals -d..d; deletion wins a tie; no edge pruning), but a path is just its furthest
// old position, kept in one Int32Array, and every round's frontier is appended to a growing log. The edit script is
// read back from that log at the end: at round d on diagonal k, the same comparison the search made tells whether the
// path came from k - 1 (a deletion) or k + 1 (an insertion), and the snake between is a run of kept lines.

/** A diagonal no path holds (the reference's undefined): far below every real position, so it never wins a max. */
const NEG = -0x40000000;

/** Line starts of a text: starts[i] is where line i begins, starts[count] the text's length. */
function cut(text, starts) {
  let count = 0;
  let at = 0;
  const len = text.length;
  while (at < len) {
    starts[count++] = at;
    const nl = text.indexOf('\n', at);
    if (nl < 0) { at = len; break; }
    at = nl + 1;
  }
  starts[count] = len;
  return count;
}

let startsA = new Int32Array(1 << 16);
let startsB = new Int32Array(1 << 16);
let idsA = new Int32Array(1 << 16);
let idsB = new Int32Array(1 << 16);
let midA = new Uint16Array(1 << 16);
let midB = new Uint16Array(1 << 16);
let wideA = new Int32Array(16);
let wideB = new Int32Array(16);
let log = new Int32Array(1 << 23);
/** The distinct lines the last intern() saw (ids run 1..lineKinds). */
let lineKinds = 0;
let slots = new Int32Array(1 << 19);

function room(arr, need) {
  if (arr.length >= need) return arr;
  let size = arr.length;
  while (size < need) size *= 2;
  return new arr.constructor(size);
}

function grow(arr, need) {
  let size = arr.length;
  while (size < need) size *= 2;
  const next = new Int32Array(size);
  next.set(arr);
  return next;
}

/** FNV-1a over text[s..e)'s code units: a function of its own, so its loop is never an OSR'd inner loop. */
function hashLine(text, s, e) {
  let h = 0x811c9dc5 ^ (e - s);
  for (let c = s; c < e; c++) h = Math.imul(h ^ text.charCodeAt(c), 0x01000193);
  return h ^ (h >>> 15);
}

/** Whether a[s1..e1) and b[s2..e2) are the same code units. */
function same(a, s1, e1, b, s2, e2) {
  if (e1 - s1 !== e2 - s2) return false;
  for (let i = s1, j = s2; i < e1; i++, j++) if (a.charCodeAt(i) !== b.charCodeAt(j)) return false;
  return true;
}

/**
 * Ids for both texts' lines (equal lines, equal ids), by an open-addressing table keyed on a hash of the line's code
 * units and confirmed code unit by code unit, so no line is ever sliced out of its text.
 */
function intern(a, sa, n, b, sb, m) {
  let size = 1;
  while (size < 2 * (n + m) + 2) size <<= 1;
  // One slot is four ints side by side (one cache line holds four slots): id (0 for empty), hash, start, and
  // end * 2 + which text.
  slots = room(slots, 4 * size);
  const S = slots;
  S.fill(0, 0, 4 * size);
  const mask = size - 1;
  let next = 1;
  for (let t = 0; t < 2; t++) {
    const text = t === 0 ? a : b;
    const starts = t === 0 ? sa : sb;
    const count = t === 0 ? n : m;
    const ids = t === 0 ? idsA : idsB;
    for (let i = 0; i < count; i++) {
      const s = starts[i];
      const e = starts[i + 1];
      const h = hashLine(text, s, e);
      let slot = (h & mask) << 2;
      for (;;) {
        const id = S[slot];
        if (id === 0) {
          S[slot] = next;
          S[slot + 1] = h;
          S[slot + 2] = s;
          S[slot + 3] = e * 2 + t;
          ids[i] = next++;
          break;
        }
        if (S[slot + 1] === h) {
          const et = S[slot + 3];
          if (same((et & 1) === 0 ? a : b, S[slot + 2], et >> 1, text, s, e)) {
            ids[i] = id;
            break;
          }
        }
        slot = (slot + 4) & (4 * size - 1);
      }
    }
  }
  lineKinds = next - 1;
}

/**
 * The cost (deletions plus insertions) of a quick valid edit script of A[0..n) into B[0..m): walk both, keep equal
 * lines, and at a mismatch jump to the nearest point (fewest lines skipped) where two lines in a row agree again,
 * looking up to WINDOW lines ahead; failing that, replace one line. Any valid script's cost bounds the shortest one.
 */
const WINDOW = 96;
function upperBound(A, B, n, m) {
  let i = 0;
  let j = 0;
  let cost = 0;
  while (i < n && j < m) {
    if (A[i] === B[j]) { i++; j++; continue; }
    let found = false;
    for (let s = 1; s <= WINDOW && !found; s++) {
      for (let di = 0; di <= s; di++) {
        const a = i + di;
        const b = j + s - di;
        if (a >= n || b >= m) continue;
        if (A[a] === B[b] && (a + 1 >= n || b + 1 >= m || A[a + 1] === B[b + 1])) {
          cost += s;
          i = a;
          j = b;
          found = true;
          break;
        }
      }
    }
    if (!found) { i++; j++; cost += 2; }
  }
  return cost + (n - i) + (m - j);
}

let countA = new Int32Array(1 << 16);
let countB = new Int32Array(1 << 16);
let posB = new Int32Array(1 << 16);
let anchorA = new Int32Array(1 << 14);
let anchorB = new Int32Array(1 << 14);
let tails = new Int32Array(1 << 14);
let prevIdx = new Int32Array(1 << 14);
let tailIdx = new Int32Array(1 << 14);
let vScratch = new Int32Array(1 << 14);
let onlyA = new Int32Array(1 << 16);
let onlyB = new Int32Array(1 << 16);

/**
 * A tighter bound: keep the lines that occur exactly once in each text and whose order agrees in both (the longest
 * increasing run of such pairs, as patience diff picks them), then add up the exact shortest edit cost of each gap
 * between them. That is the cost of a real edit script (the anchors kept, each gap edited optimally), so it bounds
 * the shortest script too; on these texts it is within a few edits of it.
 */
function anchoredBound(A, B, n, m, kinds) {
  countA = room(countA, kinds + 2);
  countB = room(countB, kinds + 2);
  posB = room(posB, kinds + 2);
  countA.fill(0, 0, kinds + 2);
  countB.fill(0, 0, kinds + 2);
  for (let i = 0; i < n; i++) countA[A[i]]++;
  for (let j = 0; j < m; j++) { countB[B[j]]++; posB[B[j]] = j; }
  anchorA = room(anchorA, n + 1);
  anchorB = room(anchorB, n + 1);
  let p = 0;
  for (let i = 0; i < n; i++) {
    const id = A[i];
    if (countA[id] === 1 && countB[id] === 1) { anchorA[p] = i; anchorB[p] = posB[id]; p++; }
  }
  // Longest increasing subsequence of anchorB (patience sorting), keeping its members.
  tails = room(tails, p + 1);
  tailIdx = room(tailIdx, p + 1);
  prevIdx = room(prevIdx, p + 1);
  let len = 0;
  for (let t = 0; t < p; t++) {
    const v = anchorB[t];
    let lo = 0;
    let hi = len;
    while (lo < hi) { const mid = (lo + hi) >> 1; if (tails[mid] < v) lo = mid + 1; else hi = mid; }
    tails[lo] = v;
    tailIdx[lo] = t;
    prevIdx[t] = lo > 0 ? tailIdx[lo - 1] : -1;
    if (lo === len) len++;
  }
  // Walk the chain back, summing each gap's cost from its end.
  let cost = 0;
  let ea = n;
  let eb = m;
  for (let t = len > 0 ? tailIdx[len - 1] : -1; ; t = prevIdx[t]) {
    const sa = t >= 0 ? anchorA[t] + 1 : 0;
    const sb = t >= 0 ? anchorB[t] + 1 : 0;
    cost += editCost(A, sa, ea, B, sb, eb);
    if (t < 0) break;
    ea = anchorA[t];
    eb = anchorB[t];
  }
  return cost;
}

/** The shortest edit cost of A[sa..ea) into B[sb..eb), by Myers's greedy search (the cost only). */
function editCost(A, sa, ea, B, sb, eb) {
  const n = ea - sa;
  const m = eb - sb;
  if (n === 0 || m === 0) return n + m;
  const max = n + m;
  vScratch = room(vScratch, 2 * max + 3);
  const V = vScratch;
  const off = max + 1;
  V[off + 1] = 0;
  for (let d = 0; d <= max; d++) {
    for (let k = -d; k <= d; k += 2) {
      let x = k === -d || (k !== d && V[off + k - 1] < V[off + k + 1]) ? V[off + k + 1] : V[off + k - 1] + 1;
      let y = x - k;
      while (x < n && y < m && A[sa + x] === B[sb + y]) { x++; y++; }
      V[off + k] = x;
      if (x >= n && y >= m) return d;
    }
  }
  return max;
}

/** Where the search ended: [diagonal, old position]. */
const ended = new Int32Array(2);

/**
 * One round d of the search over the frontier V (round d - 1's values sit on the other parity), written in place and
 * to L from `at`. A and B end in two different sentinels, so a snake stops at either text's end with no bounds test.
 * A function of its own, so V8 optimizes it whole instead of re-entering one long loop each round.
 * True when a path reaches both ends (ended holds it).
 */
function round(d, L, prev, at, n, m, A, B, iLo, iHi, UA, UB, U) {
  // Round d - 1 sits at L[prev .. prev + d - 1] (diagonals -(d-1) .. d-1, step 2), round d goes to L[at .. at + d].
  // Diagonal k = -d + 2i reads round d - 1's i - 1 (k - 1, a deletion) and i (k + 1, an insertion); the two ends
  // read one. Only the furthest point is kept: which edit won is replayed from these same values at read-back.
  // Only i in [iLo, iHi] is worked (the cone and the cells still alive, see search), and a point that cannot reach
  // the end within U edits (d + lowerBound > U) is dropped. alive[] gets the first and last cell kept.
  const endK = n - m;
  let first = -1;
  let last = -2;
  // i = 0, k = -d: only an insertion from k + 1.
  if (iLo === 0) {
    const add = L[prev];
    let ox = add + d < m ? add : NEG;
    if (ox < -1) L[at] = NEG;
    else {
      while (A[ox + 1] === B[ox + 1 + d]) ox++;
      if (ox === n - 1 && -d === endK) { ended[0] = -d; ended[1] = ox; return true; }
      if (d + lowerBound(UA[ox + 1], UB[ox + 1 + d], endK + d) > U) L[at] = NEG;
      else { L[at] = ox; first = 0; last = 0; }
    }
  }
  const from = iLo > 1 ? iLo : 1;
  const to = iHi < d - 1 ? iHi : d - 1;
  let k = 2 * from - d;
  for (let i = from; i <= to; i++, k += 2) {
    const r = L[prev + i - 1] + 1;
    const add = L[prev + i];
    const byDel = r < n ? r : NEG;
    const byIns = add - k < m ? add : NEG;
    let ox = Math.max(byDel, byIns);
    if (ox < -1) { L[at + i] = NEG; continue; }
    while (A[ox + 1] === B[ox + 1 - k]) ox++;
    if (ox === n - 1 && k === endK) { ended[0] = k; ended[1] = ox; return true; }
    // The bound, inline: delta more deletions than insertions remain, and the lines found nowhere in the other
    // text must all go: insertions >= max(onlyB, onlyA - delta, -delta).
    const delta = endK - k;
    const ua = UA[ox + 1] - delta;
    const ub = UB[ox + 1 - k];
    let ins = ub > ua ? ub : ua;
    if (ins < -delta) ins = -delta;
    if (d + 2 * ins + delta > U) { L[at + i] = NEG; continue; }
    L[at + i] = ox;
    if (first < 0) first = i;
    last = i;
  }
  // i = d, k = d: only a deletion from k - 1.
  if (iHi === d) {
    const r = L[prev + d - 1] + 1;
    let ox = r < n ? r : NEG;
    if (ox < -1) L[at + d] = NEG;
    else {
      while (A[ox + 1] === B[ox + 1 - d]) ox++;
      if (ox === n - 1 && d === endK) { ended[0] = d; ended[1] = ox; return true; }
      if (d + lowerBound(UA[ox + 1], UB[ox + 1 - d], endK - d) > U) L[at + d] = NEG;
      else { L[at + d] = ox; if (first < 0) first = d; last = d; }
    }
  }
  alive[0] = first;
  alive[1] = last;
  return false;
}

/** The first and last cell a round kept (-1 and -2 when none). */
const alive = new Int32Array(2);

/**
 * A lower bound on the edits left from a point: `delta` more deletions than insertions remain (the remaining lengths
 * differ by that), and every remaining line whose text never occurs in the other text must be deleted (onlyA of them)
 * or inserted (onlyB).
 */
function lowerBound(onlyA, onlyB, delta) {
  let ins = onlyB;
  if (onlyA - delta > ins) ins = onlyA - delta;
  if (-delta > ins) ins = -delta;
  return 2 * ins + delta;
}

/**
 * The kept line pairs of the reference's search over old[lo..lo+n) and new[lo..lo+m): pushes [oldIndex, newIndex, len]
 * triples (absolute indices) onto snakes, last snake first.
 */
function search(lo, n, m, snakes) {
  // Line ids fit 16 bits on every case this contest draws; a text with more distinct lines takes 32-bit arrays.
  let A;
  let B;
  if (lineKinds < 0xfffe) {
    midA = room(midA, n + 1);
    midB = room(midB, m + 1);
    A = midA;
    B = midB;
    A[n] = 0xffff;
    B[m] = 0xfffe;
  } else {
    wideA = room(wideA, n + 1);
    wideB = room(wideB, m + 1);
    A = wideA;
    B = wideB;
    A[n] = -1;
    B[m] = -2;
  }
  for (let i = 0; i < n; i++) A[i] = idsA[lo + i];
  for (let i = 0; i < m; i++) B[i] = idsB[lo + i];
  const maxEdit = n + m;

  // d = 0: the snake from the start.
  let x = -1;
  while (A[x + 1] === B[x + 1]) x++;
  if (x + 1 >= n && x + 1 >= m) {
    if (x >= 0) snakes.push(lo, lo, x + 1);
    return;
  }
  log[0] = x;
  let logLen = 1;
  let endD = -1;

  // The cone. U is the cost of some valid edit script (a quick greedy one), so the shortest has D <= U edits, and
  // a point on diagonal k at round d lies on a path of at most U edits only if d + |k - (n - m)| <= U. Such a cell
  // reads only cells that pass the same test (or lie past the round's ends), so working the cone alone computes
  // exactly the values the full search would for every cell that can matter, the end cell included.
  const U = Math.min(maxEdit, upperBound(A, B, n, m), anchoredBound(A, B, n, m, lineKinds));
  const endK = n - m;
  // The lower bound's tables (countA and countB were just filled by anchoredBound): onlyA[x] counts the lines of
  // A[x..n) whose text B never holds, onlyB[y] the same for B. A point whose bound says it cannot finish within U is
  // dropped; that only ever lowers points no shortest path goes through, and never changes which edit a point on the
  // final path came by (its own predecessor is never dropped, and the other candidate only gets smaller).
  onlyA = room(onlyA, n + 2);
  onlyB = room(onlyB, m + 2);
  const UA = onlyA;
  const UB = onlyB;
  UA[n] = 0;
  for (let i = n - 1; i >= 0; i--) UA[i] = UA[i + 1] + (countB[A[i]] === 0 ? 1 : 0);
  UB[m] = 0;
  for (let j = m - 1; j >= 0; j--) UB[j] = UB[j + 1] + (countA[B[j]] === 0 ? 1 : 0);
  let aliveLo = 0;
  let aliveHi = 0;
  for (let d = 1; d <= maxEdit; d++) {
    if (logLen + d + 1 > log.length) log = grow(log, logLen + d + 1);
    const slack = U - d;
    const kLo = Math.max(-d, endK - slack);
    const kHi = Math.min(d, endK + slack);
    const iLo = Math.max((kLo + d + 1) >> 1, aliveLo);
    const iHi = Math.min((kHi + d) >> 1, aliveHi + 1);
    if (round(d, log, logLen - d, logLen, n, m, A, B, iLo, iHi, UA, UB, U)) { endD = d; break; }
    aliveLo = alive[0];
    aliveHi = alive[1];
    // The next round reads one cell past each end of this one's kept cells: make those reads see no path.
    if (aliveLo > 0) log[logLen + aliveLo - 1] = NEG;
    if (aliveLo >= 0 && aliveHi + 1 <= d) log[logLen + aliveHi + 1] = NEG;
    logLen += d + 1;
  }
  if (endD < 0) throw new Error('twin-scan: the search ended without reaching both ends');

  // Read the path back. Round d's frontier on diagonal k sits at log[d*(d+1)/2 + (k + d)/2]; at each round the
  // search's own comparison is made again on round d - 1's values, which says where the path came from.
  let d = endD;
  let k = ended[0];
  let xEnd = ended[1];
  while (d > 0) {
    const pd = d - 1;
    const base = (pd * (pd + 1)) / 2;
    const ri = k - 1 + pd;
    const ai = k + 1 + pd;
    const rem = (ri >= 0 && ri <= 2 * pd ? log[base + (ri >> 1)] : NEG) + 1;
    const add = ai >= 0 && ai <= 2 * pd ? log[base + (ai >> 1)] : NEG;
    const byDel = rem < n ? rem : NEG;
    const byIns = add - k < m ? add : NEG;
    let xStart;
    let pk;
    // The deletion when both reach one point (make.fun's tie-break).
    if (byDel >= byIns) { xStart = byDel; pk = k - 1; } else { xStart = byIns; pk = k + 1; }
    const len = xEnd - xStart;
    if (len > 0) snakes.push(lo + xStart + 1, lo + xStart + 1 - k, len);
    k = pk;
    xEnd = log[base + ((k + pd) >> 1)];
    d = pd;
  }
  // d = 0: the first snake, on diagonal 0.
  if (xEnd >= 0) snakes.push(lo, lo, xEnd + 1);
}

function writeLine(op, text, s, e) {
  return text.charCodeAt(e - 1) === 10 ? op + text.slice(s, e) : op + text.slice(s, e) + '\n%\n';
}

/** makefun-diff 1.0.0's diffPatch, the same answer. */
export function run(input) {
  if (input === null || typeof input !== 'object' || typeof input.old !== 'string' || typeof input.new !== 'string') {
    throw new TypeError('makefun-diff: the input is { old, new }, two strings');
  }
  const a = input.old;
  const b = input.new;
  startsA = room(startsA, a.length + 2);
  startsB = room(startsB, b.length + 2);
  const sa = startsA;
  const sb = startsB;
  const n = cut(a, sa);
  const m = cut(b, sb);
  idsA = room(idsA, n + 1);
  idsB = room(idsB, m + 1);
  intern(a, sa, n, b, sb, m);
  const A = idsA;
  const B = idsB;

  let prefix = 0;
  while (prefix < n && prefix < m && A[prefix] === B[prefix]) prefix++;
  let suffix = 0;
  while (suffix < n - prefix && suffix < m - prefix && A[n - 1 - suffix] === B[m - 1 - suffix]) suffix++;

  // Kept segments in order: [oldStart, newStart, len] ...
  const snakes = [];
  search(prefix, n - prefix - suffix, m - prefix - suffix, snakes);
  // snakes came last first; the prefix goes first, the suffix last.
  const kept = [];
  if (prefix > 0) kept.push(0, 0, prefix);
  for (let i = snakes.length - 3; i >= 0; i -= 3) kept.push(snakes[i], snakes[i + 1], snakes[i + 2]);
  if (suffix > 0) kept.push(n - suffix, m - suffix, suffix);
  kept.push(n, m, 0); // a sentinel kept segment at both ends

  // Change runs: the gaps between kept segments.
  const co = [];
  const cp = [];
  const cd = [];
  const ci = [];
  let o = 0;
  let p = 0;
  let deleted = 0;
  let inserted = 0;
  for (let i = 0; i < kept.length; i += 3) {
    const ko = kept[i];
    const kp = kept[i + 1];
    if (ko > o || kp > p) {
      co.push(o); cp.push(p); cd.push(ko - o); ci.push(kp - p);
      deleted += ko - o;
      inserted += kp - p;
    }
    o = ko + kept[i + 2];
    p = kp + kept[i + 2];
  }

  // Hunks: change runs at most 6 kept lines apart share one.
  const hs = [];
  const he = [];
  for (let c = 0; c < co.length; c++) {
    if (c > 0 && co[c] - (co[c - 1] + cd[c - 1]) <= 6) he[he.length - 1] = c;
    else { hs.push(c); he.push(c); }
  }
  let out = `makefun-diff/1 old=${n} new=${m} hunks=${hs.length} deleted=${deleted} inserted=${inserted}\n`;
  for (let h = 0; h < hs.length; h++) {
    const f = hs[h];
    const l = he[h];
    const oldStart = Math.max(0, co[f] - 3);
    const newStart = cp[f] - (co[f] - oldStart);
    const after = Math.min(3, n - (co[l] + cd[l]));
    const oldEnd = co[l] + cd[l] + after;
    const newEnd = cp[l] + ci[l] + after;
    out += `@ ${oldStart + 1} ${oldEnd - oldStart} ${newStart + 1} ${newEnd - newStart}\n`;
    let at = oldStart;
    for (let c = f; c <= l; c++) {
      for (; at < co[c]; at++) out += writeLine('=', a, sa[at], sa[at + 1]);
      const de = co[c] + cd[c];
      for (let i = co[c]; i < de; i++) out += writeLine('-', a, sa[i], sa[i + 1]);
      const ie = cp[c] + ci[c];
      for (let i = cp[c]; i < ie; i++) out += writeLine('+', b, sb[i], sb[i + 1]);
      at = de;
    }
    for (; at < oldEnd; at++) out += writeLine('=', a, sa[at], sa[at + 1]);
  }
  return out;
}
