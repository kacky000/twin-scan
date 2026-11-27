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
let midA = new Int32Array(1 << 16);
let midB = new Int32Array(1 << 16);
let frontier = new Int32Array(1 << 16);
let log = new Int32Array(1 << 22);
let slotId = new Int32Array(1 << 17);
let slotHash = new Int32Array(1 << 17);
let slotStart = new Int32Array(1 << 17);
let slotEnd = new Int32Array(1 << 17);
let slotText = new Uint8Array(1 << 17);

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
  slotId = room(slotId, size);
  slotHash = room(slotHash, size);
  slotStart = room(slotStart, size);
  slotEnd = room(slotEnd, size);
  slotText = room(slotText, size);
  const SI = slotId;
  const SH = slotHash;
  const SS = slotStart;
  const SE = slotEnd;
  const ST = slotText;
  SI.fill(0, 0, size);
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
      let h = 0x811c9dc5 ^ (e - s);
      for (let c = s; c < e; c++) h = Math.imul(h ^ text.charCodeAt(c), 0x01000193);
      h ^= h >>> 15;
      let slot = h & mask;
      for (;;) {
        const id = SI[slot];
        if (id === 0) {
          SI[slot] = next;
          SH[slot] = h;
          SS[slot] = s;
          SE[slot] = e;
          ST[slot] = t;
          ids[i] = next++;
          break;
        }
        if (SH[slot] === h && same(ST[slot] === 0 ? a : b, SS[slot], SE[slot], text, s, e)) {
          ids[i] = id;
          break;
        }
        slot = (slot + 1) & mask;
      }
    }
  }
}

/** Where the search ended: [diagonal, old position]. */
const ended = new Int32Array(2);

/**
 * One round d of the search over the frontier V (round d - 1's values sit on the other parity), written in place and
 * to L from `at`. A and B end in two different sentinels, so a snake stops at either text's end with no bounds test.
 * A function of its own, so V8 optimizes it whole instead of re-entering one long loop each round.
 * True when a path reaches both ends (ended holds it).
 */
function round(d, V, L, at, offset, n, m, A, B) {
  let j = at;
  const endK = n - m;
  for (let k = -d; k <= d; k += 2, j++) {
    const rem = V[offset + k - 1] + 1;
    const add = V[offset + k + 1];
    const byDel = rem < n ? rem : NEG;
    const byIns = add - k < m ? add : NEG;
    let ox = byDel >= byIns ? byDel : byIns;
    if (ox < -1) {
      V[offset + k] = NEG;
      L[j] = NEG;
      continue;
    }
    while (A[ox + 1] === B[ox + 1 - k]) ox++;
    if (ox === n - 1 && k === endK) {
      ended[0] = k;
      ended[1] = ox;
      return true;
    }
    V[offset + k] = ox;
    L[j] = ox;
  }
  return false;
}

/**
 * The kept line pairs of the reference's search over old[lo..lo+n) and new[lo..lo+m): pushes [oldIndex, newIndex, len]
 * triples (absolute indices) onto snakes, last snake first.
 */
function search(lo, n, m, snakes) {
  midA = room(midA, n + 1);
  midB = room(midB, m + 1);
  const A = midA;
  const B = midB;
  for (let i = 0; i < n; i++) A[i] = idsA[lo + i];
  for (let i = 0; i < m; i++) B[i] = idsB[lo + i];
  A[n] = -1;
  B[m] = -2;
  const maxEdit = n + m;
  const offset = maxEdit + 1;
  frontier = room(frontier, 2 * maxEdit + 3);
  const V = frontier;
  V.fill(NEG, 0, 2 * maxEdit + 3);

  // d = 0: the snake from the start.
  let x = -1;
  while (A[x + 1] === B[x + 1]) x++;
  if (x + 1 >= n && x + 1 >= m) {
    if (x >= 0) snakes.push(lo, lo, x + 1);
    return;
  }
  V[offset] = x;
  log[0] = x;
  let logLen = 1;
  let endD = -1;

  for (let d = 1; d <= maxEdit; d++) {
    if (logLen + d + 1 > log.length) log = grow(log, logLen + d + 1);
    if (round(d, V, log, logLen, offset, n, m, A, B)) { endD = d; break; }
    logLen += d + 1;
  }
  if (endD < 0) throw new Error('twin-scan: the search ended without reaching both ends');

  // Read the path back. Round d's frontier on diagonal k sits at log[d*(d+1)/2 + (k + d)/2].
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
