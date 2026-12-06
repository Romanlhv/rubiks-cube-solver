// Deterministic F2-paired shifted-coset 6-axis Two-Phase Rubik's Cube solver (Node 22, zero deps).
// Reads cube.txt from MAKEFUN_INPUT_DIR (/input), writes solution.txt to MAKEFUN_OUTPUT_DIR (/output).
import { chmodSync, existsSync, mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const CF = [
  [8, 9, 20], [6, 18, 38], [0, 36, 47], [2, 45, 11],
  [29, 26, 15], [27, 44, 24], [33, 53, 42], [35, 17, 51],
];
const EF = [
  [5, 10], [7, 19], [3, 37], [1, 46],
  [32, 16], [28, 25], [30, 43], [34, 52],
  [23, 12], [21, 41], [50, 39], [48, 14],
];
const CC = [
  [0, 1, 2], [0, 2, 4], [0, 4, 5], [0, 5, 1],
  [3, 2, 1], [3, 4, 2], [3, 5, 4], [3, 1, 5],
];
const EC = [
  [0, 1], [0, 2], [0, 4], [0, 5],
  [3, 1], [3, 2], [3, 4], [3, 5],
  [2, 1], [2, 4], [5, 4], [5, 1],
];
const FACE_ID = { U: 0, R: 1, F: 2, D: 3, L: 4, B: 5 };
const MOVE_NAMES = ['U', 'U2', "U'", 'R', 'R2', "R'", 'F', 'F2', "F'", 'D', 'D2', "D'", 'L', 'L2', "L'", 'B', 'B2', "B'"];
const INV_MOVE = Int8Array.from([2, 1, 0, 5, 4, 3, 8, 7, 6, 11, 10, 9, 14, 13, 12, 17, 16, 15]);
const P2_MOVES = Int8Array.from([0, 1, 2, 4, 7, 9, 10, 11, 13, 16]);
const P2_FACE = Int8Array.from([0, 0, 0, 1, 2, 3, 3, 3, 4, 5]);
const M18_TO_P2 = Int8Array.from([0, 1, 2, -1, 3, -1, -1, 4, -1, 5, 6, 7, -1, 8, -1, -1, 9, -1]);
const F_TO_FI = Int8Array.from([-1, 0, 1, -1, 2, 3]);
const FI_TO_F2 = Int8Array.from([4, 7, 13, 16]);
const FACE_IS_FB = Uint8Array.from([0, 0, 1, 0, 0, 1]);

function makeCube(cp, co, ep, eo) {
  return { cp: Int8Array.from(cp), co: Int8Array.from(co), ep: Int8Array.from(ep), eo: Int8Array.from(eo) };
}
function idCube() {
  return makeCube([0, 1, 2, 3, 4, 5, 6, 7], [0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]);
}
function mulCube(a, b) {
  const cp = new Int8Array(8), co = new Int8Array(8), ep = new Int8Array(12), eo = new Int8Array(12);
  for (let i = 0; i < 8; i++) { const p = b.cp[i]; cp[i] = a.cp[p]; co[i] = (a.co[p] + b.co[i]) % 3; }
  for (let i = 0; i < 12; i++) { const p = b.ep[i]; ep[i] = a.ep[p]; eo[i] = a.eo[p] ^ b.eo[i]; }
  return { cp, co, ep, eo };
}
function mulCubeInto(a, b, out) {
  const acp = a.cp, aco = a.co, aep = a.ep, aeo = a.eo;
  const bcp = b.cp, bco = b.co, bep = b.ep, beo = b.eo;
  const ocp = out.cp, oco = out.co, oep = out.ep, oeo = out.eo;
  for (let i = 0; i < 8; i++) { const p = bcp[i]; ocp[i] = acp[p]; const o = aco[p] + bco[i]; oco[i] = o >= 3 ? o - 3 : o; }
  for (let i = 0; i < 12; i++) { const p = bep[i]; oep[i] = aep[p]; oeo[i] = aeo[p] ^ beo[i]; }
}
function invCube(a) {
  const cp = new Int8Array(8), co = new Int8Array(8), ep = new Int8Array(12), eo = new Int8Array(12);
  for (let i = 0; i < 8; i++) { cp[a.cp[i]] = i; co[a.cp[i]] = (3 - a.co[i]) % 3; }
  for (let i = 0; i < 12; i++) { ep[a.ep[i]] = i; eo[a.ep[i]] = a.eo[i]; }
  return { cp, co, ep, eo };
}
function fromFacelets(s) {
  const f = new Int8Array(54);
  for (let i = 0; i < 54; i++) f[i] = FACE_ID[s[i]];
  const cp = new Int8Array(8), co = new Int8Array(8), ep = new Int8Array(12), eo = new Int8Array(12);
  for (let i = 0; i < 8; i++) {
    let ori = 0;
    for (; ori < 3; ori++) if (f[CF[i][ori]] === 0 || f[CF[i][ori]] === 3) break;
    const c1 = f[CF[i][(ori + 1) % 3]], c2 = f[CF[i][(ori + 2) % 3]];
    for (let j = 0; j < 8; j++) if (c1 === CC[j][1] && c2 === CC[j][2]) { cp[i] = j; co[i] = ori % 3; break; }
  }
  for (let i = 0; i < 12; i++) {
    const a = f[EF[i][0]], b = f[EF[i][1]];
    for (let j = 0; j < 12; j++) {
      if (a === EC[j][0] && b === EC[j][1]) { ep[i] = j; eo[i] = 0; break; }
      if (a === EC[j][1] && b === EC[j][0]) { ep[i] = j; eo[i] = 1; break; }
    }
  }
  return { cp, co, ep, eo };
}
function isSolved(c) {
  for (let i = 0; i < 8; i++) if (c.cp[i] !== i || c.co[i] !== 0) return false;
  for (let i = 0; i < 12; i++) if (c.ep[i] !== i || c.eo[i] !== 0) return false;
  return true;
}

const BASIC = [
  makeCube([3, 0, 1, 2, 4, 5, 6, 7], [0, 0, 0, 0, 0, 0, 0, 0], [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  makeCube([4, 1, 2, 0, 7, 5, 6, 3], [2, 0, 0, 1, 1, 0, 0, 2], [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  makeCube([1, 5, 2, 3, 0, 4, 6, 7], [1, 2, 0, 0, 2, 1, 0, 0], [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11], [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0]),
  makeCube([0, 1, 2, 3, 5, 6, 7, 4], [0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  makeCube([0, 2, 6, 3, 4, 1, 5, 7], [0, 1, 2, 0, 0, 2, 1, 0], [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  makeCube([0, 1, 3, 7, 4, 5, 2, 6], [0, 0, 1, 2, 0, 0, 2, 1], [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7], [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1]),
];
const MOVES = [];
for (let f = 0; f < 6; f++) { const m1 = BASIC[f], m2 = mulCube(m1, m1), m3 = mulCube(m2, m1); MOVES.push(m1, m2, m3); }

function symFromFaceMap(fmap, mirror) {
  const cp = new Int8Array(8), co = new Int8Array(8), ep = new Int8Array(12), eo = new Int8Array(12);
  for (let j = 0; j < 8; j++) {
    const m = [fmap[CC[j][0]], fmap[CC[j][1]], fmap[CC[j][2]]];
    for (let i = 0; i < 8; i++) {
      const s = CC[i];
      if (m.includes(s[0]) && m.includes(s[1]) && m.includes(s[2])) { cp[i] = j; const o = s.indexOf(m[0]); co[i] = mirror ? o + 3 : o; break; }
    }
  }
  for (let j = 0; j < 12; j++) {
    const m0 = fmap[EC[j][0]], m1 = fmap[EC[j][1]];
    for (let i = 0; i < 12; i++) {
      if (EC[i][0] === m0 && EC[i][1] === m1) { ep[i] = j; eo[i] = 0; break; }
      if (EC[i][0] === m1 && EC[i][1] === m0) { ep[i] = j; eo[i] = 1; break; }
    }
  }
  return { cp, co, ep, eo };
}
const S_URF3 = symFromFaceMap([1, 2, 0, 4, 5, 3], false);
const S_F2 = symFromFaceMap([3, 4, 2, 0, 1, 5], false);
const S_U4 = symFromFaceMap([0, 2, 4, 3, 5, 1], false);
const S_LR2 = symFromFaceMap([0, 4, 2, 3, 1, 5], true);

function mulSym(a, b) {
  const cp = new Int8Array(8), co = new Int8Array(8), ep = new Int8Array(12), eo = new Int8Array(12);
  for (let i = 0; i < 8; i++) {
    const p = b.cp[i]; cp[i] = a.cp[p];
    const oa = a.co[p], ob = b.co[i];
    if (oa < 3 && ob < 3) co[i] = (oa + ob) % 3;
    else if (oa < 3 && ob >= 3) co[i] = ((oa + ob - 3) % 3) + 3;
    else if (oa >= 3 && ob < 3) co[i] = ((oa - 3 - ob + 3) % 3) + 3;
    else co[i] = (oa - ob + 3) % 3;
  }
  for (let i = 0; i < 12; i++) { const p = b.ep[i]; ep[i] = a.ep[p]; eo[i] = a.eo[p] ^ b.eo[i]; }
  return { cp, co, ep, eo };
}
function invSym(a) {
  const cp = new Int8Array(8), co = new Int8Array(8), ep = new Int8Array(12), eo = new Int8Array(12);
  for (let i = 0; i < 8; i++) { const p = a.cp[i]; cp[p] = i; const o = a.co[i]; co[p] = o < 3 ? (3 - o) % 3 : o; }
  for (let i = 0; i < 12; i++) { ep[a.ep[i]] = i; eo[a.ep[i]] = a.eo[i]; }
  return { cp, co, ep, eo };
}
function eqCube(a, b) {
  for (let i = 0; i < 8; i++) if (a.cp[i] !== b.cp[i] || a.co[i] !== b.co[i]) return false;
  for (let i = 0; i < 12; i++) if (a.ep[i] !== b.ep[i] || a.eo[i] !== b.eo[i]) return false;
  return true;
}

const D4H = [];
const D4H_U4ODD = new Uint8Array(16);
{
  let sc = idCube();
  for (let f2 = 0; f2 < 2; f2++) {
    for (let u4 = 0; u4 < 4; u4++) {
      for (let lr2 = 0; lr2 < 2; lr2++) { D4H_U4ODD[D4H.length] = u4 & 1; D4H.push(sc); sc = mulSym(sc, S_LR2); }
      sc = mulSym(sc, S_U4);
    }
    sc = mulSym(sc, S_F2);
  }
}
const D4H_INV_IDX = new Int8Array(16);
const D4H_MUL = new Uint8Array(256);
for (let i = 0; i < 16; i++) {
  const inv = invSym(D4H[i]);
  for (let j = 0; j < 16; j++) if (eqCube(inv, D4H[j])) { D4H_INV_IDX[i] = j; break; }
  for (let j = 0; j < 16; j++) {
    const prod = mulSym(D4H[i], D4H[j]);
    for (let k = 0; k < 16; k++) if (eqCube(prod, D4H[k])) { D4H_MUL[i * 16 + j] = k; break; }
  }
}
const URF = [idCube(), S_URF3, mulSym(S_URF3, S_URF3)];
const URF_INV = [idCube(), URF[2], URF[1]];
const UNMAP_AX = new Uint8Array(3 * 18);
const SYM_MOVE = new Uint8Array(16 * 18);
for (let ax = 0; ax < 3; ax++) {
  for (let m = 0; m < 18; m++) {
    const cm = mulSym(mulSym(URF_INV[ax], MOVES[m]), URF[ax]);
    for (let k = 0; k < 18; k++) if (eqCube(cm, MOVES[k])) { UNMAP_AX[ax * 18 + m] = k; break; }
  }
}
for (let s = 0; s < 16; s++) {
  const si = D4H[D4H_INV_IDX[s]];
  for (let m = 0; m < 18; m++) {
    const cm = mulSym(mulSym(D4H[s], MOVES[m]), si);
    for (let k = 0; k < 18; k++) if (eqCube(cm, MOVES[k])) { SYM_MOVE[s * 18 + m] = k; break; }
  }
}
const SYM_P2 = new Uint8Array(16 * 10);
for (let s = 0; s < 16; s++) for (let p = 0; p < 10; p++) SYM_P2[s * 10 + p] = M18_TO_P2[SYM_MOVE[s * 18 + P2_MOVES[p]]];

const CNK = Array.from({ length: 13 }, () => new Int32Array(13));
for (let n = 0; n <= 12; n++) { CNK[n][0] = 1; for (let k = 1; k <= n; k++) CNK[n][k] = CNK[n - 1][k - 1] + CNK[n - 1][k]; }
const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320];
const POP8 = new Uint8Array(256);
for (let i = 1; i < 256; i++) POP8[i] = POP8[i >> 1] + (i & 1);
function rankPerm8(a) {
  let mask = 0xff, v = a[0]; mask ^= 1 << v; let r = v * 5040;
  v = a[1]; mask ^= 1 << v; r += POP8[mask & ((1 << v) - 1)] * 720;
  v = a[2]; mask ^= 1 << v; r += POP8[mask & ((1 << v) - 1)] * 120;
  v = a[3]; mask ^= 1 << v; r += POP8[mask & ((1 << v) - 1)] * 24;
  v = a[4]; mask ^= 1 << v; r += POP8[mask & ((1 << v) - 1)] * 6;
  v = a[5]; mask ^= 1 << v; r += POP8[mask & ((1 << v) - 1)] * 2;
  v = a[6]; mask ^= 1 << v; r += POP8[mask & ((1 << v) - 1)];
  return r;
}
function rankPerm4(a) {
  let mask = 0xf, v = a[0]; mask ^= 1 << v; let r = v * 6;
  v = a[1]; mask ^= 1 << v; r += POP8[mask & ((1 << v) - 1)] * 2;
  v = a[2]; mask ^= 1 << v; r += POP8[mask & ((1 << v) - 1)];
  return r;
}
const tmpAvail = new Int8Array(8);
function unrankPerm(r, n, out) {
  for (let i = 0; i < n; i++) tmpAvail[i] = i;
  for (let i = 0; i < n; i++) {
    const f = FACT[n - 1 - i], q = (r / f) | 0; r -= q * f;
    out[i] = tmpAvail[q];
    for (let j = q; j < n - 1 - i; j++) tmpAvail[j] = tmpAvail[j + 1];
  }
}

function getTwist(c) { let t = 0; for (let i = 0; i < 7; i++) t = t * 3 + c.co[i]; return t; }
function setTwist(t) { const c = idCube(); let s = 0; for (let i = 6; i >= 0; i--) { c.co[i] = t % 3; s += c.co[i]; t = (t / 3) | 0; } c.co[7] = (3 - (s % 3)) % 3; return c; }
function getFlip(c) { let fl = 0; for (let i = 0; i < 11; i++) fl = (fl << 1) | c.eo[i]; return fl; }
function setFlip(fl) { const c = idCube(); let p = 0; for (let i = 10; i >= 0; i--) { c.eo[i] = fl & 1; p ^= (fl & 1); fl >>= 1; } c.eo[11] = p; return c; }
function getSlice(c) { let idx = 0, x = 0; for (let j = 11; j >= 0; j--) if (c.ep[j] >= 8) idx += CNK[11 - j][++x]; return idx; }
function setSlice(idx) {
  const c = idCube(); c.ep.fill(-1); let x = 4;
  for (let j = 0; j < 12; j++) if (x > 0 && idx >= CNK[11 - j][x]) { idx -= CNK[11 - j][x]; c.ep[j] = 8 + (4 - x); x--; }
  let u = 0; for (let j = 0; j < 12; j++) if (c.ep[j] === -1) c.ep[j] = u++;
  return c;
}
const e4tmp = new Int8Array(4);
function getSliceSorted(ep) {
  let idx = 0, x = 0;
  for (let j = 11; j >= 0; j--) if (ep[j] >= 8) { idx += CNK[11 - j][++x]; e4tmp[4 - x] = ep[j] - 8; }
  return idx * 24 + rankPerm4(e4tmp);
}

// Fast XOR tables for left-multiplied non-G1 quarter turns (f and f' share identical sl, fl, tw)
const MASK_TO_SLICE = new Uint16Array(4096);
for (let m = 0; m < 4096; m++) {
  let idx = 0, x = 0;
  for (let j = 11; j >= 0; j--) if (m & (1 << (11 - j))) idx += CNK[11 - j][++x];
  MASK_TO_SLICE[m] = idx;
}
const FACE_EDGES = [], FACE_CORNERS = [], FACE_CO = [];
for (let f = 0; f < 6; f++) {
  const m1 = MOVES[f * 3], es = [], cs = [], co = [];
  for (let e = 0; e < 12; e++) if (m1.ep[e] !== e) es.push(e);
  for (let c = 0; c < 8; c++) if (m1.cp[c] !== c) { cs.push(c); co.push(m1.co[c]); }
  FACE_EDGES.push(es); FACE_CORNERS.push(cs); FACE_CO.push(co);
}
const POW3 = Int16Array.from([729, 243, 81, 27, 9, 3, 1, 0]);
const TW_DELTA = new Int16Array(8 * 3 * 3);
for (let pos = 0; pos < 7; pos++) {
  for (let co = 0; co < 3; co++) {
    for (let d = 0; d < 3; d++) TW_DELTA[pos * 9 + co * 3 + d] = (((co + d) % 3) - co) * POW3[pos];
  }
}
const NON_G1_FACES = Array.from({ length: 7 }, (_, lf) => {
  const a = [];
  for (const f of [1, 2, 4, 5]) { if (lf < 6 && (f === lf || f === lf - 3)) continue; a.push(f); }
  return Int8Array.from(a);
});

const sliceSortedMove = new Uint16Array(11880 * 18);
{
  const ep = new Int8Array(12), ep2 = new Int8Array(12), e4 = new Int8Array(4), pos = new Int8Array(4);
  for (let sl = 0; sl < 495; sl++) {
    let r = sl, x = 4, pi = 0;
    for (let j = 0; j < 12; j++) if (x > 0 && r >= CNK[11 - j][x]) { r -= CNK[11 - j][x]; pos[pi++] = j; x--; }
    for (let sp = 0; sp < 24; sp++) {
      ep.fill(0); unrankPerm(sp, 4, e4);
      for (let k = 0; k < 4; k++) ep[pos[k]] = 8 + e4[k];
      const base = (sl * 24 + sp) * 18;
      for (let m = 0; m < 18; m++) { const mep = MOVES[m].ep; for (let i = 0; i < 12; i++) ep2[i] = ep[mep[i]]; sliceSortedMove[base + m] = getSliceSorted(ep2); }
    }
  }
}

const twistMove = new Uint16Array(2187 * 18), twistConj = new Uint16Array(2187 * 16);
for (let t = 0; t < 2187; t++) {
  const c = setTwist(t);
  for (let m = 0; m < 18; m++) twistMove[t * 18 + m] = getTwist(mulCube(c, MOVES[m]));
  for (let s = 0; s < 16; s++) twistConj[t * 16 + s] = getTwist(mulSym(mulSym(D4H[s], c), D4H[D4H_INV_IDX[s]]));
}
const flipMove = new Uint16Array(2048 * 18), flipConjBase = new Uint16Array(2048 * 16);
for (let fl = 0; fl < 2048; fl++) {
  const c = setFlip(fl);
  for (let m = 0; m < 18; m++) flipMove[fl * 18 + m] = getFlip(mulCube(c, MOVES[m]));
  for (let s = 0; s < 16; s++) { const ci = D4H[D4H_INV_IDX[s]]; let nfl = 0; for (let i = 0; i < 11; i++) nfl = (nfl << 1) | c.eo[ci.ep[i]]; flipConjBase[fl * 16 + s] = nfl; }
}
const sliceMove = new Uint16Array(495 * 18), sliceConj = new Uint16Array(495 * 16), sliceFlipXor = new Uint16Array(495);
for (let sl = 0; sl < 495; sl++) {
  const c = setSlice(sl); let x = 0;
  for (let i = 0; i < 11; i++) x = (x << 1) | ((c.ep[i] >= 8 ? 1 : 0) ^ (i >= 8 ? 1 : 0));
  sliceFlipXor[sl] = x;
  for (let m = 0; m < 18; m++) sliceMove[sl * 18 + m] = getSlice(mulCube(c, MOVES[m]));
  for (let s = 0; s < 16; s++) sliceConj[sl * 16 + s] = getSlice(mulSym(mulSym(D4H[s], c), D4H[D4H_INV_IDX[s]]));
}

const fsToSym = new Int32Array(495 * 2048).fill(-1);
const fsRep = new Int32Array(64430), fsSelfSym = new Uint16Array(64430);
let nFS = 0;
for (let sl = 0; sl < 495; sl++) {
  for (let fl = 0; fl < 2048; fl++) {
    const raw = (sl << 11) | fl;
    if (fsToSym[raw] !== -1) continue;
    const cls = nFS++; fsRep[cls] = raw; let mask = 0;
    for (let s = 0; s < 16; s++) {
      const nSl = sliceConj[sl * 16 + s];
      let nFl = flipConjBase[fl * 16 + s];
      if (D4H_U4ODD[s]) nFl ^= sliceFlipXor[nSl];
      const nRaw = (nSl << 11) | nFl;
      if (nRaw === raw) mask |= (1 << s);
      if (fsToSym[nRaw] === -1) fsToSym[nRaw] = (cls << 4) | D4H_INV_IDX[s];
    }
    fsSelfSym[cls] = mask;
  }
}
const fsMove = new Int32Array(nFS * 18);
for (let cls = 0; cls < nFS; cls++) {
  const raw = fsRep[cls], sl = raw >> 11, fl = raw & 2047;
  for (let m = 0; m < 18; m++) fsMove[cls * 18 + m] = fsToSym[(sliceMove[sl * 18 + m] << 11) | flipMove[fl * 18 + m]];
}

const d4hCp = D4H.map((s) => s.cp), d4hCpInv = Array.from(D4H_INV_IDX, (i) => D4H[i].cp);
const d4hEp = D4H.map((s) => s.ep), d4hEpInv = Array.from(D4H_INV_IDX, (i) => D4H[i].ep);
const cpMove18 = new Uint16Array(40320 * 18), cpConj = new Uint16Array(40320 * 16);
const udepMove10 = new Uint16Array(40320 * 10), udepConj = new Uint16Array(40320 * 16);
const leftF2Cp = new Uint16Array(40320 * 4), leftF2Udep = new Uint16Array(40320 * 4);
{
  const tmp8 = new Int8Array(8), tmp8b = new Int8Array(8);
  const f2Cp = Array.from(FI_TO_F2, (m) => MOVES[m].cp);
  const f2Ep = Array.from(FI_TO_F2, (m) => MOVES[m].ep);
  for (let r = 0; r < 40320; r++) {
    unrankPerm(r, 8, tmp8);
    for (let m = 0; m < 18; m++) { const mcp = MOVES[m].cp; for (let i = 0; i < 8; i++) tmp8b[i] = tmp8[mcp[i]]; cpMove18[r * 18 + m] = rankPerm8(tmp8b); }
    for (let p = 0; p < 10; p++) { const mep = MOVES[P2_MOVES[p]].ep; for (let i = 0; i < 8; i++) tmp8b[i] = tmp8[mep[i]]; udepMove10[r * 10 + p] = rankPerm8(tmp8b); }
    for (let fi = 0; fi < 4; fi++) {
      const acp = f2Cp[fi], aep = f2Ep[fi];
      for (let i = 0; i < 8; i++) tmp8b[i] = acp[tmp8[i]];
      leftF2Cp[r * 4 + fi] = rankPerm8(tmp8b);
      for (let i = 0; i < 8; i++) tmp8b[i] = aep[tmp8[i]];
      leftF2Udep[r * 4 + fi] = rankPerm8(tmp8b);
    }
    for (let s = 0; s < 16; s++) {
      const cs = d4hCp[s], ci = d4hCpInv[s];
      for (let i = 0; i < 8; i++) tmp8b[i] = cs[tmp8[ci[i]]];
      cpConj[r * 16 + s] = rankPerm8(tmp8b);
      const es = d4hEp[s], ei = d4hEpInv[s];
      for (let i = 0; i < 8; i++) tmp8b[i] = es[tmp8[ei[i]]];
      udepConj[r * 16 + s] = rankPerm8(tmp8b);
    }
  }
}

const cpToSym = new Int32Array(40320).fill(-1);
const cpRep = new Int32Array(2768), cpSelfSym = new Uint16Array(2768);
let nCP = 0;
for (let cp = 0; cp < 40320; cp++) {
  if (cpToSym[cp] !== -1) continue;
  const cls = nCP++; cpRep[cls] = cp; let mask = 0;
  for (let s = 0; s < 16; s++) {
    const ncp = cpConj[cp * 16 + s];
    if (ncp === cp) mask |= (1 << s);
    if (cpToSym[ncp] === -1) cpToSym[ncp] = (cls << 4) | D4H_INV_IDX[s];
  }
  cpSelfSym[cls] = mask;
}
const cpSymMove10 = new Int32Array(nCP * 10);
for (let cls = 0; cls < nCP; cls++) {
  const cp = cpRep[cls];
  for (let p = 0; p < 10; p++) cpSymMove10[cls * 10 + p] = cpToSym[cpMove18[cp * 18 + P2_MOVES[p]]];
}

const spMove10 = new Uint8Array(24 * 10), spConj = new Uint8Array(24 * 16), leftF2Sp = new Uint8Array(24 * 4);
{
  const tmp4 = new Int8Array(4), tmp4b = new Int8Array(4);
  const f2Ep = Array.from(FI_TO_F2, (m) => MOVES[m].ep);
  for (let r = 0; r < 24; r++) {
    unrankPerm(r, 4, tmp4);
    for (let p = 0; p < 10; p++) { const mep = MOVES[P2_MOVES[p]].ep; for (let i = 0; i < 4; i++) tmp4b[i] = tmp4[mep[8 + i] - 8]; spMove10[r * 10 + p] = rankPerm4(tmp4b); }
    for (let fi = 0; fi < 4; fi++) { const aep = f2Ep[fi]; for (let i = 0; i < 4; i++) tmp4b[i] = aep[8 + tmp4[i]] - 8; leftF2Sp[r * 4 + fi] = rankPerm4(tmp4b); }
    for (let s = 0; s < 16; s++) { const es = d4hEp[s], ei = d4hEpInv[s]; for (let i = 0; i < 4; i++) tmp4b[i] = es[8 + tmp4[ei[8 + i] - 8]] - 8; spConj[r * 16 + s] = rankPerm4(tmp4b); }
  }
}

const prunCPSP = new Uint8Array(nCP * 24).fill(255);
{
  const q = new Int32Array(nCP * 24); let h = 0, t = 0; prunCPSP[0] = 0; q[t++] = 0;
  while (h < t) {
    const cur = q[h++], d = prunCPSP[cur] + 1, cls = (cur / 24) | 0, sp = cur % 24;
    for (let p = 0; p < 10; p++) {
      const csm = cpSymMove10[cls * 10 + p], nCls = csm >> 4, nSym = csm & 15;
      const nSp = spConj[spMove10[sp * 10 + p] * 16 + nSym], nIdx = nCls * 24 + nSp;
      if (prunCPSP[nIdx] === 255) {
        prunCPSP[nIdx] = d; q[t++] = nIdx;
        const sm = cpSelfSym[nCls];
        if (sm > 1) for (let s = 1; s < 16; s++) if (sm & (1 << s)) { const sIdx = nCls * 24 + spConj[nSp * 16 + s]; if (prunCPSP[sIdx] === 255) { prunCPSP[sIdx] = d; q[t++] = sIdx; } }
      }
    }
  }
}

// Phase-1 pruning table (4-bit nibbles, exact d <= 8, >= 9 stored as 15)
const prunP1 = new Uint8Array((nFS * 2187 + 1) >> 1).fill(0xff);
prunP1[0] = 0xf0;
{
  let qCls = new Int32Array(800000), qTw = new Int16Array(800000), qLen = 1;
  qCls[0] = 0; qTw[0] = 0;
  let nqCls = new Int32Array(800000), nqTw = new Int16Array(800000);
  for (let d = 0; d <= 7; d++) {
    const nd = d + 1, push = d < 7; let nqLen = 0;
    for (let qi = 0; qi < qLen; qi++) {
      const cls = qCls[qi], tw = qTw[qi], baseM = cls * 18, twB = tw * 18;
      for (let m = 0; m < 18; m++) {
        const fsm = fsMove[baseM + m], nCls = fsm >> 4, nSym = fsm & 15;
        const nTw = twistConj[twistMove[twB + m] * 16 + nSym];
        const nIdx = nCls * 2187 + nTw, p = nIdx >> 1, sh = (nIdx & 1) << 2;
        if (((prunP1[p] >> sh) & 15) === 15) {
          prunP1[p] = (prunP1[p] & (0xf0 >> sh)) | (nd << sh);
          if (push) { nqCls[nqLen] = nCls; nqTw[nqLen] = nTw; } nqLen++;
          const sm = fsSelfSym[nCls];
          if (sm > 1) {
            const nBase = nCls * 2187;
            for (let s = 1; s < 16; s++) if (sm & (1 << s)) {
              const sTw = twistConj[nTw * 16 + s], sIdx = nBase + sTw, sp = sIdx >> 1, ssh = (sIdx & 1) << 2;
              if (((prunP1[sp] >> ssh) & 15) === 15) {
                prunP1[sp] = (prunP1[sp] & (0xf0 >> ssh)) | (nd << ssh);
                if (push) { nqCls[nqLen] = nCls; nqTw[nqLen] = sTw; } nqLen++;
              }
            }
          }
        }
      }
    }
    if (push) { const tc = qCls; qCls = nqCls; nqCls = tc; const tt = qTw; qTw = nqTw; nqTw = tt; qLen = nqLen; }
  }
}

// Phase-2 pruning table (4-bit nibbles, exact d <= 10, >= 11 stored as 15)
const prunP2 = new Uint8Array((nCP * 40320 + 1) >> 1).fill(0xff);
prunP2[0] = 0xf0;
{
  let qCls = new Int16Array(1900000), qEp = new Uint16Array(1900000), qLen = 1;
  qCls[0] = 0; qEp[0] = 0;
  let nqCls = new Int16Array(1900000), nqEp = new Uint16Array(1900000);
  for (let d = 0; d <= 9; d++) {
    const nd = d + 1, push = d < 9; let nqLen = 0;
    for (let qi = 0; qi < qLen; qi++) {
      const cls = qCls[qi], ep = qEp[qi], baseM = cls * 10, epB = ep * 10;
      for (let m = 0; m < 10; m++) {
        const csm = cpSymMove10[baseM + m], nCls = csm >> 4, nSym = csm & 15;
        const nEp = udepConj[udepMove10[epB + m] * 16 + nSym];
        const nIdx = nCls * 40320 + nEp, p = nIdx >> 1, sh = (nIdx & 1) << 2;
        if (((prunP2[p] >> sh) & 15) === 15) {
          prunP2[p] = (prunP2[p] & (0xf0 >> sh)) | (nd << sh);
          if (push) { nqCls[nqLen] = nCls; nqEp[nqLen] = nEp; } nqLen++;
          const sm = cpSelfSym[nCls];
          if (sm > 1) {
            const nBase = nCls * 40320;
            for (let s = 1; s < 16; s++) if (sm & (1 << s)) {
              const sEp = udepConj[nEp * 16 + s], sIdx = nBase + sEp, sp = sIdx >> 1, ssh = (sIdx & 1) << 2;
              if (((prunP2[sp] >> ssh) & 15) === 15) {
                prunP2[sp] = (prunP2[sp] & (0xf0 >> ssh)) | (nd << ssh);
                if (push) { nqCls[nqLen] = nCls; nqEp[nqLen] = sEp; } nqLen++;
              }
            }
          }
        }
      }
    }
    if (push) { const tc = qCls; qCls = nqCls; nqCls = tc; const te = qEp; qEp = nqEp; nqEp = te; qLen = nqLen; }
  }
}

function simplifyMoves(arr) {
  const st = Array.from(arr);
  let changed = true;
  while (changed) {
    changed = false;
    for (let i = 0; i + 1 < st.length; i++) {
      const f1 = (st[i] / 3) | 0, f2 = (st[i + 1] / 3) | 0;
      if (f1 === f2) {
        const p = ((st[i] % 3) + 1 + (st[i + 1] % 3) + 1) % 4;
        if (p === 0) st.splice(i, 2);
        else st.splice(i, 2, f1 * 3 + (p - 1));
        changed = true;
        break;
      }
      if (f1 === f2 + 3) {
        const t = st[i]; st[i] = st[i + 1]; st[i + 1] = t;
        changed = true;
        break;
      }
    }
  }
  return Int8Array.from(st);
}

const P1_NEXT = Array.from({ length: 7 }, (_, lf) => {
  const a = [];
  for (let m = 0; m < 18; m++) { const f = (m / 3) | 0; if (lf < 6 && (f === lf || f === lf - 3)) continue; a.push(m); }
  return Int8Array.from(a);
});
const P1_LAST = Array.from({ length: 7 }, (_, lf) => {
  const a = [];
  for (const m of [3, 5, 6, 8, 12, 14, 15, 17]) { const f = (m / 3) | 0; if (lf < 6 && (f === lf || f === lf - 3)) continue; a.push(m); }
  return Int8Array.from(a);
});
const P2_NEXT = Array.from({ length: 7 }, (_, lf) => {
  const a = [];
  for (let p = 0; p < 10; p++) { const f = P2_FACE[p]; if (lf < 6 && (f === lf || f === lf - 3)) continue; a.push(p); }
  return Int8Array.from(a);
});
const P2_FIRST = Array.from({ length: 7 }, (_, lf) => {
  const a = [];
  for (let p = 0; p < 10; p++) { const f = P2_FACE[p]; if (lf < 6 && f === lf) continue; a.push(p); }
  return Int8Array.from(a);
});

const p1Path = new Int8Array(30), p2Path = new Int8Array(30), curSufArr = new Int8Array(6);
let bestMoves = null, bestLen = 99, p1Steps = 0, p1Cap = 0;
let curProbeEp = new Int8Array(12), curProbeAx = 0, curProbeInv = false, curK = 0, curF2Idx = -1;
const tmpEpA = new Int8Array(12), tmpEpB = new Int8Array(12);
const workCubeA = idCube(), workCubeB = idCube();

function dfsP2(cpCls, cpSym, udep, sp, rem, lf, depth) {
  if (rem === 0) return cpCls === 0 && udep === 0 && sp === 0;
  const moves = depth === 0 ? P2_FIRST[lf] : P2_NEXT[lf];
  const nRem = rem - 1, baseS = cpSym * 10;
  for (let i = 0; i < moves.length; i++) {
    const p = moves[i], pSym = SYM_P2[baseS + p];
    const csm = cpSymMove10[cpCls * 10 + pSym], nCls = csm >> 4, dSym = csm & 15;
    const nSp = spConj[spMove10[sp * 10 + pSym] * 16 + dSym];
    if (prunCPSP[nCls * 24 + nSp] > nRem) continue;
    const nEp = udepConj[udepMove10[udep * 10 + pSym] * 16 + dSym];
    const idx = nCls * 40320 + nEp;
    let hEp = (prunP2[idx >> 1] >> ((idx & 1) << 2)) & 15;
    if (hEp === 15) hEp = 11;
    if (hEp > nRem) continue;
    p2Path[depth] = P2_MOVES[p];
    if (dfsP2(nCls, D4H_MUL[dSym * 16 + cpSym], nEp, nSp, nRem, P2_FACE[p], depth + 1)) return true;
  }
  return false;
}

function recordSol(d1, d2, useAltFirst) {
  const raw = new Int8Array(d1 + d2 + curK);
  for (let i = 0; i < d1; i++) raw[i] = UNMAP_AX[curProbeAx * 18 + p1Path[i]];
  for (let i = 0; i < d2; i++) raw[d1 + i] = UNMAP_AX[curProbeAx * 18 + p2Path[i]];
  if (curK > 0) {
    raw[d1 + d2] = UNMAP_AX[curProbeAx * 18 + (useAltFirst ? (curSufArr[0] + 2) : curSufArr[0])];
    for (let i = 1; i < curK; i++) raw[d1 + d2 + i] = UNMAP_AX[curProbeAx * 18 + curSufArr[i]];
  }
  let sol;
  if (curProbeInv) {
    const rev = new Int8Array(raw.length);
    for (let i = 0; i < raw.length; i++) rev[i] = INV_MOVE[raw[raw.length - 1 - i]];
    sol = simplifyMoves(rev);
  } else sol = simplifyMoves(raw);
  if (sol.length < bestLen) { bestLen = sol.length; bestMoves = sol; }
}

function enterP2(d1, cp, sp, lf) {
  let maxD2 = bestLen - 1 - d1 - curK;
  if (maxD2 < 0) return;
  const csmA = cpToSym[cp], cpClsA = csmA >> 4, cpSymA = csmA & 15;
  const spSA = spConj[sp * 16 + cpSymA];
  const hSpA = prunCPSP[cpClsA * 24 + spSA];

  let hSpB = 99, cpClsB = 0, cpSymB = 0, spSB = 0;
  if (curF2Idx >= 0) {
    const cpB = leftF2Cp[cp * 4 + curF2Idx];
    const spB = leftF2Sp[sp * 4 + curF2Idx];
    const csmB = cpToSym[cpB];
    cpClsB = csmB >> 4; cpSymB = csmB & 15;
    spSB = spConj[spB * 16 + cpSymB];
    hSpB = prunCPSP[cpClsB * 24 + spSB];
  }
  if (hSpA > maxD2 && hSpB > maxD2) return;

  let src = curProbeEp;
  if (d1 > 0) {
    let dst = tmpEpA;
    for (let j = 0; j < d1; j++) {
      const mep = MOVES[p1Path[j]].ep;
      for (let i = 0; i < 12; i++) dst[i] = src[mep[i]];
      src = dst; dst = dst === tmpEpA ? tmpEpB : tmpEpA;
    }
  }
  const udepA = rankPerm8(src);

  if (hSpA <= maxD2) {
    const udepSA = udepConj[udepA * 16 + cpSymA];
    const idxA = cpClsA * 40320 + udepSA;
    let hEpA = (prunP2[idxA >> 1] >> ((idxA & 1) << 2)) & 15;
    if (hEpA === 15) hEpA = 11;
    const h2A = hSpA > hEpA ? hSpA : hEpA;
    if (h2A <= maxD2) {
      for (let d2 = h2A; d2 <= maxD2; d2++) {
        if (dfsP2(cpClsA, cpSymA, udepSA, spSA, d2, lf, 0)) {
          recordSol(d1, d2, false);
          maxD2 = bestLen - 1 - d1 - curK;
          break;
        }
      }
    }
  }
  if (hSpB <= maxD2) {
    const udepB = leftF2Udep[udepA * 4 + curF2Idx];
    const udepSB = udepConj[udepB * 16 + cpSymB];
    const idxB = cpClsB * 40320 + udepSB;
    let hEpB = (prunP2[idxB >> 1] >> ((idxB & 1) << 2)) & 15;
    if (hEpB === 15) hEpB = 11;
    const h2B = hSpB > hEpB ? hSpB : hEpB;
    if (h2B <= maxD2) {
      for (let d2 = h2B; d2 <= maxD2; d2++) {
        if (dfsP2(cpClsB, cpSymB, udepSB, spSB, d2, lf, 0)) {
          recordSol(d1, d2, true);
          break;
        }
      }
    }
  }
}

function dfsP1(cls, sym, tw, cp, sls, rem, lf, depth) {
  if (rem === 0) { enterP2(depth, cp, sls, lf); return; }
  if (++p1Steps > p1Cap) return;
  if (rem === 1) {
    const moves = P1_LAST[lf], baseSym = sym * 18, baseFs = cls * 18, baseTw = tw * 18;
    for (let i = 0; i < moves.length; i++) {
      const m = moves[i], ms = SYM_MOVE[baseSym + m];
      if ((fsMove[baseFs + ms] >>> 4) !== 0) continue;
      if (twistMove[baseTw + ms] !== 0) continue;
      p1Path[depth] = m;
      enterP2(depth + 1, cpMove18[cp * 18 + m], sliceSortedMove[sls * 18 + m], (m / 3) | 0);
      if (depth + 1 + curK >= bestLen) return;
    }
    return;
  }
  const nRem = rem - 1, moves = P1_NEXT[lf];
  const baseSym = sym * 18, baseCp = cp * 18, baseSls = sls * 18, baseFs = cls * 18, baseTw = tw * 18;
  for (let i = 0; i < moves.length; i++) {
    const m = moves[i], ms = SYM_MOVE[baseSym + m];
    const fsm = fsMove[baseFs + ms], nCls = fsm >> 4, dSym = fsm & 15;
    const nTw = twistConj[twistMove[baseTw + ms] * 16 + dSym];
    const idx = nCls * 2187 + nTw;
    let h = (prunP1[idx >> 1] >> ((idx & 1) << 2)) & 15;
    if (h === 15) h = 9;
    if (h > nRem || h === 0) continue;
    p1Path[depth] = m;
    dfsP1(nCls, D4H_MUL[dSym * 16 + sym], nTw, cpMove18[baseCp + m], sliceSortedMove[baseSls + m], nRem, (m / 3) | 0, depth + 1);
    if (p1Steps > p1Cap || depth + rem + curK >= bestLen) return;
  }
}

const stkCubes = Array.from({ length: 7 }, () => idCube());
const invEp = new Int8Array(12), invCp = new Int8Array(8);
const BW0 = Array.from({ length: 6 }, () => Array.from({ length: 10 }, () => Array.from({ length: 6 }, () => [])));
const BW1 = Array.from({ length: 6 }, () => Array.from({ length: 10 }, () => Array.from({ length: 6 }, () => [])));

function collectPairedAll(bases) {
  for (let k = 0; k <= 5; k++) for (let h = 0; h < 10; h++) for (let bi = 0; bi < 6; bi++) { BW0[k][h][bi].length = 0; BW1[k][h][bi].length = 0; }
  for (let bi = 0; bi < 6; bi++) {
    const pc = bases[bi].pc;
    {
      const fs = fsToSym[(getSlice(pc) << 11) | getFlip(pc)];
      const cls = fs >> 4, sym = fs & 15, twS = twistConj[getTwist(pc) * 16 + sym];
      const idx = cls * 2187 + twS;
      let h = (prunP1[idx >> 1] >> ((idx & 1) << 2)) & 15; if (h === 15) h = 9;
      BW0[0][h][bi].push((cls << 16) | (twS << 4) | sym);
      BW1[0][h][bi].push(0);
    }
    stkCubes[0].cp.set(pc.cp); stkCubes[0].co.set(pc.co); stkCubes[0].ep.set(pc.ep); stkCubes[0].eo.set(pc.eo);
    const dfsQ = (depth, lf, qPack) => {
      const cur = stkCubes[depth], nxt = stkCubes[depth + 1], k = depth + 1;
      const keepMaxH = k <= 4 ? 9 : 8;
      {
        const curCp = cur.cp, curCo = cur.co, curEp = cur.ep, curEo = cur.eo;
        let slMask = 0, fl = 0, tw = 0;
        for (let j = 0; j < 12; j++) { const e = curEp[j]; invEp[e] = j; if (e >= 8) slMask |= 1 << (11 - j); if (j < 11) fl = (fl << 1) | curEo[j]; }
        for (let j = 0; j < 8; j++) { invCp[curCp[j]] = j; if (j < 7) tw = tw * 3 + curCo[j]; }
        const faces = NON_G1_FACES[lf];
        for (let fi = 0; fi < faces.length; fi++) {
          const f = faces[fi], fe = FACE_EDGES[f];
          const eMask = (1 << (11 - invEp[fe[0]])) | (1 << (11 - invEp[fe[1]])) | (1 << (11 - invEp[fe[2]])) | (1 << (11 - invEp[fe[3]]));
          const nsl = MASK_TO_SLICE[slMask ^ eMask];
          const nfl = FACE_IS_FB[f] ? (fl ^ (eMask >> 1)) : fl;
          const fs = fsToSym[(nsl << 11) | nfl];
          const cls = fs >> 4, sym = fs & 15;
          const fc = FACE_CORNERS[f], fco = FACE_CO[f];
          const p0 = invCp[fc[0]], p1 = invCp[fc[1]], p2 = invCp[fc[2]], p3 = invCp[fc[3]];
          const tw1 = tw + TW_DELTA[p0 * 9 + curCo[p0] * 3 + fco[0]] + TW_DELTA[p1 * 9 + curCo[p1] * 3 + fco[1]] + TW_DELTA[p2 * 9 + curCo[p2] * 3 + fco[2]] + TW_DELTA[p3 * 9 + curCo[p3] * 3 + fco[3]];
          const twS = twistConj[tw1 * 16 + sym];
          const idx = cls * 2187 + twS;
          let h = (prunP1[idx >> 1] >> ((idx & 1) << 2)) & 15; if (h === 15) h = 9;
          if (h <= keepMaxH) {
            BW0[k][h][bi].push((cls << 16) | (twS << 4) | sym);
            BW1[k][h][bi].push((qPack << 5) | (f * 3));
          }
        }
      }
      if (k === 5) return;
      const moves = P1_NEXT[lf];
      for (let i = 0; i < moves.length; i++) {
        const m = moves[i];
        mulCubeInto(MOVES[m], cur, nxt);
        dfsQ(k, (m / 3) | 0, (qPack << 5) | m);
      }
    };
    dfsQ(0, 6, 0);
  }
}

const sufPath5 = new Int8Array(5);
function streamK5H9D14(bases, perBaseSteps, stopLen) {
  curK = 5;
  for (let bi = 0; bi < 6 && bestLen >= stopLen; bi++) {
    const pc = bases[bi].pc;
    curProbeAx = bases[bi].ax; curProbeInv = bases[bi].inv;
    stkCubes[0].cp.set(pc.cp); stkCubes[0].co.set(pc.co); stkCubes[0].ep.set(pc.ep); stkCubes[0].eo.set(pc.eo);
    let spent = 0;
    const dfs5 = (depth, lf) => {
      if (spent >= perBaseSteps || bestLen < stopLen) return;
      const cur = stkCubes[depth], nxt = stkCubes[depth + 1], k = depth + 1;
      if (k === 5) {
        const curCp = cur.cp, curCo = cur.co, curEp = cur.ep, curEo = cur.eo;
        let slMask = 0, fl = 0, tw = 0;
        for (let j = 0; j < 12; j++) { const e = curEp[j]; invEp[e] = j; if (e >= 8) slMask |= 1 << (11 - j); if (j < 11) fl = (fl << 1) | curEo[j]; }
        for (let j = 0; j < 8; j++) { invCp[curCp[j]] = j; if (j < 7) tw = tw * 3 + curCo[j]; }
        const faces = NON_G1_FACES[lf];
        for (let fi = 0; fi < faces.length && spent < perBaseSteps && bestLen >= stopLen; fi++) {
          const f = faces[fi], fe = FACE_EDGES[f];
          const eMask = (1 << (11 - invEp[fe[0]])) | (1 << (11 - invEp[fe[1]])) | (1 << (11 - invEp[fe[2]])) | (1 << (11 - invEp[fe[3]]));
          const nsl = MASK_TO_SLICE[slMask ^ eMask];
          const nfl = FACE_IS_FB[f] ? (fl ^ (eMask >> 1)) : fl;
          const fs = fsToSym[(nsl << 11) | nfl];
          const cls = fs >> 4, sym = fs & 15;
          const fc = FACE_CORNERS[f], fco = FACE_CO[f];
          const p0 = invCp[fc[0]], p1 = invCp[fc[1]], p2 = invCp[fc[2]], p3 = invCp[fc[3]];
          const tw1 = tw + TW_DELTA[p0 * 9 + curCo[p0] * 3 + fco[0]] + TW_DELTA[p1 * 9 + curCo[p1] * 3 + fco[1]] + TW_DELTA[p2 * 9 + curCo[p2] * 3 + fco[2]] + TW_DELTA[p3 * 9 + curCo[p3] * 3 + fco[3]];
          const twS = twistConj[tw1 * 16 + sym];
          const idx = cls * 2187 + twS;
          if (((prunP1[idx >> 1] >> ((idx & 1) << 2)) & 15) !== 15) continue;
          const m = f * 3;
          mulCubeInto(MOVES[m], cur, workCubeA);
          curSufArr[0] = m;
          for (let j = 1; j < 5; j++) curSufArr[j] = sufPath5[4 - j];
          curF2Idx = F_TO_FI[f];
          curProbeEp = workCubeA.ep;
          p1Steps = 0; p1Cap = perBaseSteps - spent;
          dfsP1(cls, sym, twS, rankPerm8(workCubeA.cp), getSliceSorted(workCubeA.ep), 9, 6, 0);
          spent += p1Steps;
        }
        return;
      }
      const moves = P1_NEXT[lf];
      for (let i = 0; i < moves.length && spent < perBaseSteps && bestLen >= stopLen; i++) {
        const m = moves[i];
        sufPath5[depth] = m;
        mulCubeInto(MOVES[m], cur, nxt);
        dfs5(k, (m / 3) | 0);
      }
    };
    dfs5(0, 6);
  }
}

function gcd(a, b) {
  while (b) { const t = a % b; a = b; b = t; }
  return a;
}

function solveCube(c0) {
  if (isSolved(c0)) return new Int8Array(0);
  const cInv = invCube(c0);
  const bases = [];
  for (let inv = 0; inv < 2; inv++) {
    const b = inv ? cInv : c0;
    for (let ax = 0; ax < 3; ax++) bases.push({ pc: mulSym(mulSym(URF[ax], b), URF_INV[ax]), ax, inv: !!inv });
  }
  collectPairedAll(bases);

  bestMoves = null; bestLen = 30;

  const runBucketBalanced = (k, h, D, limitSteps) => {
    const d1 = D - k;
    if (d1 < h || D >= bestLen) return;
    curK = k;
    const perBase = Math.max(1, Math.floor(limitSteps / 6));
    for (let bi = 0; bi < 6 && D < bestLen; bi++) {
      const w0s = BW0[k][h][bi], w1s = BW1[k][h][bi], n = w0s.length;
      if (n === 0) continue;
      const base = bases[bi];
      curProbeAx = base.ax; curProbeInv = base.inv;
      let spent = 0;
      let stride = n > 100 ? (Math.floor(n / 17) | 1) : 1;
      if (stride > 1) while (gcd(n, stride) !== 1) stride += 2;
      let idx = 0;
      for (let c = 0; c < n && spent < perBase && D < bestLen; c++) {
        const w0 = w0s[idx], w1 = w1s[idx];
        idx += stride; if (idx >= n) idx -= n;
        const cls = w0 >>> 16, twS = (w0 >>> 4) & 4095, sym = w0 & 15;
        let cur = base.pc;
        if (k > 0) {
          let qp = w1;
          for (let j = 0; j < k; j++) { curSufArr[j] = qp & 31; qp >>>= 5; }
          curF2Idx = F_TO_FI[(curSufArr[0] / 3) | 0];
          let dst = workCubeA;
          for (let j = k - 1; j >= 0; j--) {
            mulCubeInto(MOVES[curSufArr[j]], cur, dst);
            cur = dst; dst = dst === workCubeA ? workCubeB : workCubeA;
          }
        } else curF2Idx = -1;
        curProbeEp = cur.ep;
        const cp = rankPerm8(cur.cp), sls = getSliceSorted(cur.ep);
        p1Steps = 0; p1Cap = perBase - spent;
        dfsP1(cls, sym, twS, cp, sls, d1, 6, 0);
        spent += p1Steps;
      }
    }
  };

  // Stage 1: Exhaust D = 0..11 across k = 5..0 (zero-slack first)
  for (let D = 0; D <= 11 && D < bestLen; D++) {
    for (let k = 5; k >= 0 && D < bestLen; k--) {
      const maxH = Math.min(k <= 4 ? 9 : 8, D - k);
      for (let h = maxH; h >= 0 && D < bestLen; h--) {
        runBucketBalanced(k, h, D, (k >= 2 || D <= 10) ? 300000 : 120000);
      }
    }
  }
  if (bestMoves && bestLen <= 14) return bestMoves;

  // Stage 2: D = 12 high-yield exhaustive across k = 5, 4, 3 (+ light k = 2)
  if (12 < bestLen) {
    for (let h = 7; h >= 0 && 12 < bestLen; h--) runBucketBalanced(5, h, 12, 350000);
    for (let h = 8; h >= 0 && 12 < bestLen; h--) runBucketBalanced(4, h, 12, 400000);
    for (let h = 9; h >= 0 && 12 < bestLen; h--) runBucketBalanced(3, h, 12, h === 9 ? 700000 : 220000);
    if (bestLen >= 16) runBucketBalanced(2, 9, 12, 200000);
    if (bestLen >= 16) runBucketBalanced(2, 8, 12, 100000);
  }
  if (bestMoves && bestLen <= 15) return bestMoves;

  // Stage 3: D = 13 deterministic bestLen-adaptive zero-slack-first search
  if (13 < bestLen) {
    runBucketBalanced(5, 8, 13, bestLen <= 16 ? 550000 : 900000);
    if (bestLen >= 17) {
      const capK4H9 = bestLen === 17 ? 650000 : (bestLen === 18 ? 1300000 : 2500000);
      runBucketBalanced(4, 9, 13, capK4H9);
    }
    if (bestLen >= 17) {
      runBucketBalanced(5, 7, 13, bestLen >= 18 ? 250000 : 150000);
      if (bestLen >= 17) runBucketBalanced(4, 8, 13, bestLen >= 18 ? 300000 : 150000);
    }
    if (bestLen >= 18) {
      runBucketBalanced(3, 9, 13, bestLen >= 19 ? 500000 : 250000);
    }
  }

  // Stage 4: D = 14 streaming rescue for bestLen >= 19 and light shot for bestLen === 18
  if (bestLen >= 19) {
    streamK5H9D14(bases, 350000, 19);
    if (bestLen >= 19) runBucketBalanced(5, 8, 14, 600000);
  } else if (bestLen === 18) {
    streamK5H9D14(bases, 60000, 18);
  }

  // Fallback for unusually deep cubes (> 22 moves)
  for (let D = 14; !bestMoves && D <= 24; D++) {
    for (let h = 0; h <= 9 && !bestMoves; h++) runBucketBalanced(0, h, D, 500000);
  }
  return bestMoves ?? new Int8Array(0);
}

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
for (const id of readdirSync(I).sort()) {
  const cubePath = join(I, id, 'cube.txt');
  if (!existsSync(cubePath)) continue;
  const facelets = readFileSync(cubePath, 'utf8').trim();
  const sol = solveCube(fromFacelets(facelets));
  const outDir = join(O, id);
  mkdirSync(outDir, { recursive: true, mode: 0o755 });
  try { chmodSync(outDir, 0o755); } catch {}
  const outPath = join(outDir, 'solution.txt');
  writeFileSync(outPath, Array.from(sol, (m) => MOVE_NAMES[m]).join(' ') + '\n', { mode: 0o644 });
  try { chmodSync(outPath, 0o644); } catch {}
}
