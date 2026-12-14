-- MEngine (agent L2, round 12, merge_engine.py): the Init-only Pilot engine in one module.  Sections, in
-- order: Words, Edges, Swar, Hist2, Hist3, Seg9, Words9, ChainH, ChainU, Check9, Nodes, NodesU, NodesP, NodesL, LinTMk, SegP, WordsP, Check95, ChainB, ChainPX, CheckP.  Every namespace and constant name is unchanged
-- (Pilot.ChainU.chainZ, Pilot.Check9.module, Pilot.SegP.segRecP, ...); only the module name differs.

-- ======== Words ========
-- Pilot P0: packed word helpers (adapted from Task0ad539d6 Packing and Task2ad0eab4 StreamCore).
-- Init only; every definition is noncomputable so no compiled constants enter the olean.
namespace Pilot

noncomputable section

/-- strict evaluation: forces x before continuing (CPS pattern of Task2ad0eab4 StreamingInput) -/
def natStrict {α : Type} (x : Nat) (next : Nat → α) : α := if x = 0 then next 0 else next x

/-- the k low bits -/
def lowMask (k : Nat) : Nat := (1 <<< k) - 1

/-- n lanes of width w, each holding 1 -/
def ones (w n : Nat) : Nat := ((1 <<< (w*n)) - 1) / ((1 <<< w) - 1)

/-- n lanes of width w, each holding the k low bits -/
def mask (w n k : Nat) : Nat := ones w n * lowMask k

/-- lane i (width w) of x -/
def lane (w i x : Nat) : Nat := (x >>> (w*i)) &&& lowMask w

/-- lanes s .. s+n-1 (width w) of x, moved down to lane 0 -/
def cut (w n s x : Nat) : Nat := (x >>> (w*s)) &&& lowMask (w*n)

/-- Mersenne hash modulus 2^61 - 1 -/
def m61 : Nat := (1 <<< 61) - 1

def h61 (x : Nat) : Nat := Nat.mod x m61

/-- doubling replication: x has period p bits; after k steps the word holds 2^k periods -/
def rep (p x : Nat) : Nat → Nat
  | 0 => x
  | k+1 => natStrict (rep p x k) fun y => y ||| (y <<< (p * (1 <<< k)))

/-- replicate a period word x of p bits until its length reaches at least len (fuel f) -/
def grow (len : Nat) : Nat → Nat → Nat → Nat
  | 0, _, x => x
  | f+1, c, x => if len ≤ c then x else natStrict (x ||| (x <<< c)) fun y => grow len f (2*c) y

/-- the first len bits of the infinite repetition of the p-bit word x -/
def periodic (p x len : Nat) : Nat := grow len 40 p x &&& lowMask len

/-- rotate the p-bit word x right by r (r < p): bit i of the result is bit (r+i) mod p of x -/
def rotr (p r x : Nat) : Nat := (x >>> r) ||| ((x &&& lowMask r) <<< (p - r))

/-- packed tree builder: lanes f base .. f (base + 2^d - 1) at width w -/
def packTree (w : Nat) (f : Nat → Nat) : Nat → Nat → Nat
  | 0, base => f base
  | d+1, base => packTree w f d base + (packTree w f d (base + (1 <<< d)) <<< (w * (1 <<< d)))

/-- sum of the 2^d lanes (width w) by halving folds; all intermediate lane sums must stay below 2^w -/
def laneSum (w : Nat) : Nat → Nat → Nat
  | 0, x => x
  | d+1, x => natStrict ((x &&& lowMask (w * (1 <<< d))) + (x >>> (w * (1 <<< d)))) fun y =>
      laneSum w d y

end

end Pilot

-- P0 test theorems (expected values from _work/leanL/ref_words.py)
namespace Pilot.WordsTest
open Pilot

theorem t_ones : h61 (ones 24 40000) = 2282187427449495467 := by decide +kernel
theorem t_mask : h61 (mask 24 40000 7) = 1607427134374180434 := by decide +kernel
theorem t_lane : lane 24 31337 (ones 24 40000 * 5) = 5 := by decide +kernel
theorem t_periodic : h61 (periodic 95 ((1 <<< 94) + 12345) 1000000) = 599154596234145282 := by
  decide +kernel
theorem t_rotr : rotr 95 17 ((1 <<< 94) + 12345) = 3731198426513101119083773952 := by decide +kernel
theorem t_pack : h61 (packTree 24 (fun i => i*i) 10 0) = 1958991467390008623 := by decide +kernel
theorem t_rep : h61 (rep 95 ((1 <<< 94) + 12345) 13) = 581004823441443125 := by decide +kernel
theorem t_laneSum : laneSum 24 4 (ones 24 16 * 3) = 48 := by decide +kernel

end Pilot.WordsTest

-- ======== Edges ========
-- Pilot P1: directed 160-bit exponential brackets and packed edge tiles
-- (adapted from Task0ad539d6 Edges atIndex/up/exactEdge and Mesh lowMicro/rounded/descend).
-- A seed s with s ≤ 2^160 exp(1/R) ≤ s+1 is proved separately (Mathlib side, pattern of Edges unit131072).
namespace Pilot

noncomputable section

namespace Edge

def scale : Nat := 1 <<< 160

def one : Nat × Nat := (scale, scale)

def unit (s : Nat) : Nat × Nat := (s, s+1)

def mul (p r : Nat × Nat) : Nat × Nat := (p.1*r.1/scale, (p.2*r.2+scale-1)/scale)

/-- structural form of atIndex (binary powering, most significant bit first), fuel k -/
def descend (s : Nat) : Nat → Nat → Nat × Nat
  | 0, _ => one
  | k+1, j =>
    if j = 0 then one else
    let p := descend s k (j/2)
    let sq := mul p p
    if Nat.mod j 2 = 0 then sq else mul sq (unit s)

/-- bracket of 2^160 exp(j/R); exact recursion of atIndex for j < 2^40 -/
def atIdx (s j : Nat) : Nat × Nat := descend s 40 j

def up (v : Nat) : Nat := (v + scale - 1)/scale

def isExact (p : Nat × Nat) : Bool := up p.1 == up p.2

/-- E(j) = ceil(exp(j/R)) whenever isExact (atIdx s j) holds -/
def edge (s j : Nat) : Nat := up (atIdx s j).1

def edgeOk (s j v : Nat) : Bool := isExact (atIdx s j) && edge s j == v

/-- bracket side (lower or upper) -/
def side (hi : Bool) (p : Nat × Nat) : Nat := if hi then p.2 else p.1

/-- micro word: 2^d lanes of 384 bits, lane i = side of atIdx s i -/
def micro (s : Nat) (hi : Bool) (d : Nat) : Nat := packTree 384 (fun i => side hi (atIdx s i)) d 0

/-- micro word with one extra lane (2^d + 1 lanes) -/
def microX (s : Nat) (hi : Bool) (d : Nat) : Nat :=
  micro s hi d + (side hi (atIdx s (1 <<< d)) <<< (384 * (1 <<< d)))

def roundBias (n : Nat) : Nat := ones 384 n * lowMask 320

/-- lane i of the result = ceil(x * micro_i / 2^320), cut to 48 bits -/
def rounded (n micro x : Nat) : Nat := ((micro * x + roundBias n) >>> 320) &&& mask 384 n 48

/-- tile check: both bracket sides round to the same 2^d (+ extra) edges -/
def tileCheck (n lo hi : Nat) (p : Nat × Nat) : Bool :=
  Nat.ble p.2 (1 <<< 205) && (rounded n lo p.1 == rounded n hi p.2)

/-- edges E(j), ..., E(j + 2^d - 1) in 384-bit lanes (low 48 bits) -/
def tile (s d j : Nat) : Nat := rounded (1 <<< d) (micro s false d) (atIdx s j).1

def tileOk (s d j : Nat) : Bool := tileCheck (1 <<< d) (micro s false d) (micro s true d) (atIdx s j)

/-- edges E(j), ..., E(j + 2^d) in 384-bit lanes (2^d + 1 lanes) -/
def tileX (s d j : Nat) : Nat := rounded ((1 <<< d) + 1) (microX s false d) (atIdx s j).1

def tileXOk (s d j : Nat) : Bool :=
  tileCheck ((1 <<< d) + 1) (microX s false d) (microX s true d) (atIdx s j)

end Edge

/-- floor(2^160 exp(1/38500)) (q = 95 pilot, R = 38500) -/
def seed38500 : Nat := 1461539598905397359300531375679884499174154892278

/-- floor(2^160 exp(1/462000)) (shared fine grid R0 = 462000, q = 9) -/
def seed462000 : Nat := 1461504800757783965331039969274455490255893366938

end

end Pilot

-- P1 test theorems (R = 38500; expected values from mirror q95_R38500.json and _work/leanL/ref_edges.py)
namespace Pilot.EdgesTest
open Pilot Pilot.Edge

theorem e_J43 : edgeOk seed38500 144806 43 = true := by decide +kernel
theorem e_JB : edgeOk seed38500 797845 999980917 = true := by decide +kernel
theorem e_J0 : edgeOk seed38500 1063794 999991871118 = true := by decide +kernel
theorem e_Jhi : edgeOk seed38500 1152444 10000041806966 = true := by decide +kernel
theorem e_J8 : edgeOk seed38500 709196 99999459 = true := by decide +kernel

theorem tile0_ok : tileOk seed38500 8 144806 = true := by decide +kernel
theorem tile0_h : h61 (tile seed38500 8 144806) = 1951798914500223728 := by decide +kernel
theorem tile1000_ok : tileOk seed38500 8 400806 = true := by decide +kernel
theorem tile1000_h : h61 (tile seed38500 8 400806) = 533395396175409757 := by decide +kernel
theorem tile2550_ok : tileOk seed38500 8 797606 = true := by decide +kernel
theorem tile2550_h : h61 (tile seed38500 8 797606) = 469097680832426328 := by decide +kernel
theorem tileHi_ok : tileOk seed38500 8 1152444 = true := by decide +kernel
theorem tileHi_h : h61 (tile seed38500 8 1152444) = 596671347326037055 := by decide +kernel
theorem tileX8_ok : tileXOk seed38500 8 709196 = true := by decide +kernel
theorem tileX8_h : h61 (tileX seed38500 8 709196) = 426432009790316824 := by decide +kernel

end Pilot.EdgesTest

-- ======== Swar ========
-- Pilot S1 v2: generic packed-lane primitives (each definition is mirrored bit-exactly by _work/leanL/h2.py).
namespace Pilot

noncomputable section

namespace Swar

/-- lane-wise floor(x / d), lanes of C bits holding values below 2^32 -/
def barrett (C n x d : Nat) : Nat := ((x * ((1 <<< 64) / d + 1)) >>> 64) &&& mask C n 40

/-- lane-wise min(x, cap), lanes of C bits holding values below 2^59 -/
def laneMin (C n x cap : Nat) : Nat :=
  let big := ones C n <<< 60
  let t := x + big - ones C n * cap
  let ge := (t >>> 60) &&& ones C n
  x - (t &&& (ge * lowMask 60))

/-- move the single bit of every field (field starts marked in op) up by the field value stored in
    addr at the field start; fields are F bits wide; k steps, high bit first (Task0ad539d6 Packing reach) -/
def reach (F op addr : Nat) : Nat → Nat → Nat
  | 0, x => x
  | k+1, x =>
    let bit := (addr >>> k) &&& op
    let moved := x &&& (bit * lowMask F)
    natStrict (x - moved + (moved <<< (1 <<< k))) fun y => reach F op addr k y

/-- delta swap: exchange the bits at positions p (p in m) and p + d -/
def dswap (x d m : Nat) : Nat :=
  let t := ((x >>> d) ^^^ x) &&& m
  x ^^^ t ^^^ (t <<< d)

/-- zeroMask N t: positions below 2^N whose index bit (N-1-t) is 0 -/
def zeroMask (N : Nat) : Nat → Nat
  | 0 => lowMask (1 <<< (N - 1))
  | t+1 => natStrict (zeroMask N t) fun m => m ^^^ (m <<< (1 <<< (N - 2 - t)))

/-- positions below 2^N whose index has bit B = 1 and bit A = 0 (A > B) -/
def swapMask (N A B : Nat) : Nat :=
  (lowMask (1 <<< N) - zeroMask N (N - 1 - B)) &&& zeroMask N (N - 1 - A)

/-- permute the index bits of a 2^N-bit word by a list of index-bit transpositions (A, B), A > B -/
def perm (N : Nat) : List (Nat × Nat) → Nat → Nat
  | [], x => x
  | ab :: rest, x =>
    natStrict (dswap x ((1 <<< ab.1) - (1 <<< ab.2)) (swapMask N ab.1 ab.2)) fun y => perm N rest y

/-- 2^d copies of x with period w (doubling) -/
def pattern (w x : Nat) : Nat → Nat
  | 0 => x
  | d+1 => natStrict (pattern w x d) fun z => z + (z <<< (w * (1 <<< d)))

/-- 2^lv rows of n bits at stride n moved to stride Q (Q ≥ n); call with k = lv -/
def spreadRows (n Q lv : Nat) : Nat → Nat → Nat
  | 0, x => x
  | k+1, x =>
    let lo := x &&& pattern ((1 <<< (k+1)) * Q) (lowMask ((1 <<< k) * n)) (lv - k - 1)
    natStrict (lo + ((x - lo) <<< ((1 <<< k) * (Q - n)))) fun y => spreadRows n Q lv k y

/-- halving folds modulo 2^(qn) - 1, from 2^k blocks of qn bits -/
def halve (qn : Nat) : Nat → Nat → Nat
  | 0, x => x
  | k+1, x => natStrict ((x &&& lowMask (qn <<< k)) + (x >>> (qn <<< k))) fun y => halve qn k y

def norm (qn x : Nat) : Nat := (x &&& lowMask qn) + (x >>> qn)

/-- the representative modulo 2^(qn) - 1 of a word of 2^hu blocks (exact when the true residue is
    below 2^(qn) - 1) -/
def foldTo (qn hu x : Nat) : Nat := norm qn (norm qn (norm qn (halve qn hu x)))

end Swar

end

end Pilot

-- tests (expected values from _work/leanL/ref_swar.py)
namespace Pilot.SwarTest
open Pilot Pilot.Swar

theorem t_barrett : barrett 128 4 (999999937 + (123456789 <<< 128) + (5 <<< 256) + (189 <<< 384)) 190 =
    5263157 + (649772 <<< 128) := by decide +kernel
theorem t_laneMin : laneMin 64 3 (5 + (1000000005 <<< 64) + (1000000001 <<< 128)) 1000000001 =
    5 + (1000000001 <<< 64) + (1000000001 <<< 128) := by decide +kernel
theorem t_reach : reach 64 (ones 64 4) (5 + (0 <<< 64) + (63 <<< 128) + (17 <<< 192)) 6 (ones 64 4) =
    (1 <<< 5) + (1 <<< 64) + (1 <<< (128 + 63)) + (1 <<< (192 + 17)) := by decide +kernel
theorem t_perm : h61 (perm 12 [(11, 0), (7, 3), (9, 8)] (lowMask 4000 * 12345)) = 281378523621810429 := by
  decide +kernel
theorem t_spread : h61 (spreadRows 64 200 4 4 (lowMask 1024 - 777777)) = 2287564588459498950 := by
  decide +kernel
theorem t_fold : foldTo 95 3 ((1 <<< 700) + (1 <<< 95) + 3) = (1 <<< 35) + 4 := by decide +kernel

end Pilot.SwarTest

-- ======== Hist2 ========
-- Pilot S1 v2: first-order histogram of one batch of bins with a constant number of big-number
-- operations (no per-bin recursion).  Bit-exact Python mirror: _work/leanL/h2.py (batch).
--
-- Batch: n = 2^h lanes, lane i = bin j0 + i (lane n-1 is an extra bin, only used for its D term).
-- A = 2q.  For lane i: E = min(E(j0+i), cap), beta = floor(E/A), b = A*beta, lo = E - b,
-- lam = floor(lo/2), c = beta(next edge) - beta.  Row u of a lane is the odd integer m = b + 2u + 1,
-- so m mod q = (2u+1) mod q and m is odd (A even).  With Cnt = wheel atoms counted per residue:
--   L = Cnt(rows u < q c), D = Cnt(rows u < lam), cnt(bin i) = L(i) - D(i) + D(i+1).
-- Compact stage: lanes of C = 1024 bits, fields: one-hot of the row phase tau_p (row u is a multiple
-- of p iff u = tau_p mod p) for every wheel prime p not dividing 2q (field j at 64j), thermometer of
-- d = c - cmin at 704, thermometer of lam at 768.  The compact word is transposed (index-bit
-- permutation) into rows of n bits; lane i goes to position 8v + s where i = s (n/8) + v.
-- Data stage: U = q 2^hu rows of n bits; atoms X, masks for L and D; for each s < 8 the lanes at
-- positions = s mod 8 are folded modulo 2^(qn) - 1 (8-bit counters).  Output: for each selection s
-- a block of 128 rows of n bits, row a = residue (2a+1) mod q, byte v = cnt(bin j0 + s (n/8) + v);
-- the extra bin j0 + n - 1 holds 0 (see batch, classRow).
namespace Pilot

noncomputable section

namespace Hist2

open Swar

/-- compact lane width -/
def C : Nat := 1024

/-- lane-wise bracket product of the n-lane micro word W with the scalar a (lower or upper side) -/
def lmul (n W a : Nat) (hi : Bool) : Nat :=
  (if hi then (W * a + ones C n * (Edge.scale - 1)) >>> 160 else (W * a) >>> 160) &&& mask C n 200

/-- (lower micro word, upper micro word, bracket of 2^k) for exponents 0 .. 2^k - 1, by doubling -/
def microPair (s : Nat) : Nat → Nat × Nat × (Nat × Nat)
  | 0 => (Edge.scale, Edge.scale, (s, s+1))
  | k+1 =>
    let r := microPair s k
    let n := 1 <<< k
    (r.1 + (lmul n r.1 r.2.2.1 false <<< (C * n)),
     r.2.1 + (lmul n r.2.1 r.2.2.2 true <<< (C * n)),
     Edge.mul r.2.2 r.2.2)

/-- micro words with 2^h + 1 lanes -/
def microX (s h : Nat) : Nat × Nat :=
  let r := microPair s h
  (r.1 + (r.2.2.1 <<< (C * (1 <<< h))), r.2.1 + (r.2.2.2 <<< (C * (1 <<< h))))

def rounded (n micro x : Nat) : Nat := ((micro * x + ones C n * lowMask 320) >>> 320) &&& mask C n 48

/-- (exact flag, edges E(j0), ..., E(j0 + 2^h)) in C-bit lanes -/
def edgesX (s h j0 : Nat) : Bool × Nat :=
  let m := microX s h
  let p := Edge.atIdx s j0
  let n := (1 <<< h) + 1
  let a := rounded n m.1 p.1
  (Nat.ble p.2 (1 <<< 205) && (a == rounded n m.2 p.2), a)

def wheel : List Nat := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41]

def phasePrimes (q : Nat) : List Nat := wheel.filter (fun p => p != 2 && Nat.mod q p != 0)

def alignedPrimes (q : Nat) : List Nat := wheel.filter (fun p => Nat.mod q p == 0)

/-- field words: tau_p (row phase of p) at bit 64 j of every lane -/
def tauAddr (n A beta : Nat) : List Nat → Nat → Nat
  | [], _ => 0
  | p :: ps, j =>
    let inv2 := (p + 1) / 2
    let kap := Nat.mod (p - Nat.mod (A * inv2) p) p
    let dlt := Nat.mod (p - Nat.mod inv2 p) p
    let t := beta * kap + ones C n * dlt
    ((t - p * Swar.barrett C n t p) <<< (64 * j)) + tauAddr n A beta ps (j + 1)

/-- field starts of the 64-bit fields 0 .. k-1 -/
def fieldStarts : Nat → Nat
  | 0 => 0
  | k+1 => fieldStarts k + (1 <<< (64 * k))

/-- index-bit transpositions: compact index (field 10 bits, v, s) to row index (s, v, field) -/
def tswaps : Nat → List (Nat × Nat)
  | 3 => [(10, 0), (11, 1), (12, 2), (10, 3), (11, 4), (12, 5), (10, 6), (11, 7), (12, 8), (10, 9), (11, 10), (12, 11)]
  | 4 => [(11, 0), (12, 1), (13, 2), (10, 3), (11, 4), (12, 5), (13, 6), (10, 7), (11, 8), (12, 9), (13, 10), (13, 11), (13, 12)]
  | 5 => [(12, 0), (13, 1), (14, 2), (10, 3), (11, 4), (12, 5), (13, 6), (14, 7), (10, 8), (11, 9), (12, 10), (13, 11), (14, 12), (14, 13)]
  | 6 => [(13, 0), (14, 1), (15, 2), (10, 3), (11, 4), (12, 5), (13, 6), (14, 7), (15, 8), (10, 9), (11, 10), (12, 11), (13, 12), (14, 13), (15, 14)]
  | 7 => [(14, 0), (15, 1), (16, 2), (10, 3), (11, 4), (12, 5), (13, 6), (14, 7), (15, 8), (16, 9)]
  | 8 => [(15, 0), (16, 1), (17, 2), (10, 3), (11, 4), (12, 5), (13, 6), (14, 7), (15, 8), (16, 9), (17, 10), (17, 11), (17, 12), (17, 13), (17, 14), (17, 15), (17, 16)]
  | 9 => [(16, 0), (17, 1), (18, 2), (10, 3), (11, 4), (12, 5), (13, 6), (14, 7), (15, 8), (16, 9), (17, 10), (18, 11), (17, 12), (18, 13), (17, 14), (18, 15), (17, 16), (18, 17)]
  | 10 => [(17, 0), (18, 1), (19, 2), (10, 3), (11, 4), (12, 5), (13, 6), (14, 7), (15, 8), (16, 9), (17, 10), (18, 11), (19, 12), (17, 13), (18, 14), (19, 15), (17, 16), (18, 17), (19, 18)]
  | 11 => [(18, 0), (19, 1), (20, 2), (10, 3), (11, 4), (12, 5), (13, 6), (14, 7), (15, 8), (16, 9), (17, 10), (18, 11), (19, 12), (20, 13), (17, 14), (18, 15), (19, 16), (20, 17), (20, 18), (20, 19)]
  | 12 => [(19, 0), (20, 1), (21, 2), (10, 3), (11, 4), (12, 5), (13, 6), (14, 7), (15, 8), (16, 9), (17, 10), (18, 11), (19, 12), (20, 13), (21, 14), (17, 15), (18, 16), (19, 17), (20, 18), (21, 19), (21, 20)]
  | 13 => [(20, 0), (21, 1), (22, 2), (10, 3), (11, 4), (12, 5), (13, 6), (14, 7), (15, 8), (16, 9), (17, 10), (18, 11), (19, 12), (20, 13), (21, 14), (22, 15), (17, 16), (18, 17), (19, 18), (20, 19), (21, 20), (22, 21)]
  | 14 => [(21, 0), (22, 1), (23, 2), (10, 3), (11, 4), (12, 5), (13, 6), (14, 7), (15, 8), (16, 9), (17, 10), (18, 11), (19, 12), (20, 13), (21, 14), (22, 15), (23, 16)]
  | 15 => [(22, 0), (23, 1), (24, 2), (10, 3), (11, 4), (12, 5), (13, 6), (14, 7), (15, 8), (16, 9), (17, 10), (18, 11), (19, 12), (20, 13), (21, 14), (22, 15), (23, 16), (24, 17), (24, 18), (24, 19), (24, 20), (24, 21), (24, 22), (24, 23)]
  | 16 => [(23, 0), (24, 1), (25, 2), (10, 3), (11, 4), (12, 5), (13, 6), (14, 7), (15, 8), (16, 9), (17, 10), (18, 11), (19, 12), (20, 13), (21, 14), (22, 15), (23, 16), (24, 17), (25, 18), (24, 19), (25, 20), (24, 21), (25, 22), (24, 23), (25, 24)]
  | 17 => [(24, 0), (25, 1), (26, 2), (10, 3), (11, 4), (12, 5), (13, 6), (14, 7), (15, 8), (16, 9), (17, 10), (18, 11), (19, 12), (20, 13), (21, 14), (22, 15), (23, 16), (24, 17), (25, 18), (26, 19), (24, 20), (25, 21), (26, 22), (24, 23), (25, 24), (26, 25)]
  | _ => []

/-- number of bits of x (fuel f) -/
def bitLen : Nat → Nat → Nat
  | 0, _ => 0
  | f+1, x => if x = 0 then 0 else bitLen f (x >>> 1) + 1

/-- rows u = (r-1)/2 mod r for the primes r dividing q, at least U rows of n bits (doubling) -/
def strikeAligned (n U : Nat) : List Nat → Nat
  | [] => 0
  | r :: rs => Swar.pattern (r * n) (lowMask n <<< (((r - 1) / 2) * n)) (bitLen 40 (U / r + 1)) |||
      strikeAligned n U rs

/-- rows u = tau_p mod p, from the transposed one-hot rows of field j -/
def strikePhase (n U tr : Nat) : List Nat → Nat → Nat
  | [], _ => 0
  | p :: ps, j =>
    Swar.pattern (p * n) ((tr >>> (64 * j * n)) &&& lowMask (p * n)) (bitLen 40 (U / p + 1)) |||
      strikePhase n U tr ps (j + 1)

/-- compact stage of a batch: (edge, d and c checks, transposed field rows) -/
def compactStage (q s h hu cmin j0 cap : Nat) : Bool × Nat :=
  let n := 1 <<< h
  let A := 2 * q
  let e := edgesX s h j0
  let E := Swar.laneMin C n (e.2 &&& lowMask (C * n)) cap
  let En := Swar.laneMin C n (e.2 >>> C) cap
  let beta := Swar.barrett C n E A
  let betan := Swar.barrett C n En A
  let lo := E - A * beta
  let lam := (lo >>> 1) &&& mask C n 8
  let c0 := betan - beta
  let last := lowMask C <<< (C * (n - 1))
  let c := c0 - (c0 &&& last) + (cmin <<< (C * (n - 1)))
  let dd := c + ones C n * 64 - ones C n * cmin
  let okD := (dd &&& (ones C n * 192)) == ones C n * 64
  let d := dd - ones C n * 64
  let okC := (c + ones C n * ((1 <<< 32) - (1 <<< hu) - 1)) &&& (ones C n <<< 32) == 0
  let pp := phasePrimes q
  let addr := tauAddr n A beta pp 0 + (d <<< 704)
  let op1 := ones C n * (fieldStarts pp.length + (1 <<< 704))
  let oh1 := Swar.reach 64 op1 addr 6 op1
  let op2 := ones C n <<< 768
  let oh2 := Swar.reach 128 op2 (lam <<< 768) 7 op2
  let cwd := oh1 + oh2 - ones C n * ((1 <<< 704) + (1 <<< 768))
  (e.1 && okD && okC, Swar.perm (h + 10) (tswaps h) cwd)

/-- one batch: (all checks, output word).  Output layout (selection-major, no final transposition):
    bits s 128n + a n + 8v .. +7 hold cnt(bin j0 + s (n/8) + v) for residue (2a+1) mod q, a < q,
    s < 8, v < n/8; the extra bin (s = 7, v = n/8 - 1) holds 0; all other bits are 0. -/
def batch (q s h hu cmin j0 cap : Nat) : Bool × Nat :=
  let n := 1 <<< h
  let cs := compactStage q s h hu cmin j0 cap
  natStrict cs.2 fun tr =>
  let U := q <<< hu
  let Un := U * n
  let S := strikeAligned n U (alignedPrimes q) ||| strikePhase n U tr (phasePrimes q) 0
  natStrict (lowMask Un - (S &&& lowMask Un)) fun X =>
  let lv := bitLen 7 (min 64 ((1 <<< hu) - cmin) - 1)
  let hiRows := (tr >>> (704 * n)) &&& lowMask ((1 <<< lv) * n)
  let valid := (lowMask (q * cmin * n) |||
    ((Swar.spreadRows n (q * n) lv lv hiRows * ones n q) <<< (q * cmin * n))) &&& lowMask Un
  let invLo := (tr >>> (768 * n)) &&& lowMask (q * n)
  natStrict (X &&& valid) fun Lw =>
  natStrict (X &&& invLo) fun Dw =>
  let qn := q * n
  let notLast := lowMask qn - ((ones n q * 255) <<< (n - 8))
  let zl := fun (t : Nat) => rotr qn t (Swar.foldTo qn hu (Lw &&& (ones 8 (Un / 8) <<< t)))
  let zd := fun (t : Nat) => (Dw &&& (ones 8 (qn / 8) <<< t)) >>> t
  let cnt := fun (t : Nat) =>
    if t = 7 then ((zl 7 &&& notLast) + ((zd 7 >>> 8) &&& notLast)) - (zd 7 &&& notLast)
    else (zl t + (((zd t >>> 8) &&& notLast) + ((zd (t + 1) &&& ones n q) <<< (n - 8)))) - zd t
  let Y := cnt 0 + (cnt 1 <<< (128 * n)) + (cnt 2 <<< (256 * n)) + (cnt 3 <<< (384 * n)) +
    (cnt 4 <<< (512 * n)) + (cnt 5 <<< (640 * n)) + (cnt 6 <<< (768 * n)) + (cnt 7 <<< (896 * n))
  (cs.1, Y)

/-- class row of residue row a: the n bytes of bins j0 .. j0 + n - 1 in bin order -/
def classRow (n a out : Nat) : Nat :=
  let seg := fun (t : Nat) => ((out >>> (t * 128 * n + a * n)) &&& lowMask n) <<< (t * n)
  seg 0 + seg 1 + seg 2 + seg 3 + seg 4 + seg 5 + seg 6 + seg 7

/-- single consumer: h61 of the output when every check holds, otherwise 0 -/
def batchHash (q s h hu cmin j0 cap : Nat) : Nat :=
  let r := batch q s h hu cmin j0 cap
  if r.1 then h61 r.2 else 0

/-- single consumer of the compact stage (memory probe): h61 of the transposed rows, 0 if a check fails -/
def compactHash (q s h hu cmin j0 cap : Nat) : Nat :=
  let r := compactStage q s h hu cmin j0 cap
  if r.1 then h61 r.2 else 0

/-- the first 2^k bytes of a row widened to 24-bit lanes -/
def widen24 (k x : Nat) : Nat := Swar.spreadRows 8 24 k k (x &&& lowMask (8 * (1 <<< k)))

end Hist2

end

end Pilot

-- ======== Hist3 ========
-- Pilot S1 batch engine for boxes (round 10): Hist2.batch with the row block of each selection as a parameter rb
-- (a power of two >= q; Hist2 used 128 for q = 95, q = 9 uses 16, so the output carries no padding), plus the
-- structural preconditions D3 listed, checked in-kernel, and a boxable Nat result with a sentinel bit.
-- Output layout of batchR: bits s rb n + a n + 8v .. +7 hold cnt(bin j0 + s (n/8) + v) for residue (2a+1) mod q,
-- a < q, s < 8, v < n/8 (extra bin s = 7, v = n/8 - 1 holds 0).  Identical to Hist2.batch when rb = 128.
namespace Pilot

noncomputable section

namespace Hist3

open Swar Hist2

/-- Hist2.batch with row block rb -/
def batchR (q rb s h hu cmin j0 cap : Nat) : Bool × Nat :=
  let n := 1 <<< h
  let cs := compactStage q s h hu cmin j0 cap
  natStrict cs.2 fun tr =>
  let U := q <<< hu
  let Un := U * n
  let S := strikeAligned n U (alignedPrimes q) ||| strikePhase n U tr (phasePrimes q) 0
  natStrict (lowMask Un - (S &&& lowMask Un)) fun X =>
  let lv := bitLen 7 (min 64 ((1 <<< hu) - cmin) - 1)
  let hiRows := (tr >>> (704 * n)) &&& lowMask ((1 <<< lv) * n)
  let valid := (lowMask (q * cmin * n) |||
    ((Swar.spreadRows n (q * n) lv lv hiRows * ones n q) <<< (q * cmin * n))) &&& lowMask Un
  let invLo := (tr >>> (768 * n)) &&& lowMask (q * n)
  natStrict (X &&& valid) fun Lw =>
  natStrict (X &&& invLo) fun Dw =>
  let qn := q * n
  let notLast := lowMask qn - ((ones n q * 255) <<< (n - 8))
  let zl := fun (t : Nat) => rotr qn t (Swar.foldTo qn hu (Lw &&& (ones 8 (Un / 8) <<< t)))
  let zd := fun (t : Nat) => (Dw &&& (ones 8 (qn / 8) <<< t)) >>> t
  let cnt := fun (t : Nat) =>
    if t = 7 then ((zl 7 &&& notLast) + ((zd 7 >>> 8) &&& notLast)) - (zd 7 &&& notLast)
    else (zl t + (((zd t >>> 8) &&& notLast) + ((zd (t + 1) &&& ones n q) <<< (n - 8)))) - zd t
  let Y := cnt 0 + (cnt 1 <<< (rb * n)) + (cnt 2 <<< (2 * rb * n)) + (cnt 3 <<< (3 * rb * n)) +
    (cnt 4 <<< (4 * rb * n)) + (cnt 5 <<< (5 * rb * n)) + (cnt 6 <<< (6 * rb * n)) + (cnt 7 <<< (7 * rb * n))
  (cs.1, Y)

/-- structural preconditions (D3): hu <= 7 (8-bit counters cannot wrap), cmin <= 64 and 2^hu + 64 - cmin < 256
    (okD sound), q <= rb, and the barrett bound beta kap + dlt < 2^32 for every beta <= cap / (2q), kap, dlt < 41 -/
def pre (q rb hu cmin cap : Nat) : Bool :=
  Nat.ble hu 7 && Nat.ble cmin 64 && Nat.ble ((1 <<< hu) + 64) (cmin + 255) && Nat.ble q rb &&
    Nat.ble ((cap / (2 * q)) * 41 + 41) ((1 <<< 32) - 1)

/-- boxable batch result: the output word plus a sentinel bit at 8 rb n when every check holds, else 0 -/
def okWord (q rb s h hu cmin j0 cap : Nat) : Nat :=
  let r := batchR q rb s h hu cmin j0 cap
  bif r.1 && pre q rb hu cmin cap then r.2 + (1 <<< (8 * rb * (1 <<< h))) else 0

/-- sentinel test of a boxed batch word -/
def okBox (rb h v : Nat) : Bool := v >>> (8 * rb * (1 <<< h)) == 1

end Hist3

end

end Pilot

-- ======== Seg9 ========
-- q = 9 S1 segment records (round 10, stage b item 1).  One box per batch stores segRec = one Nat:
--   bits 9 n c .. : class c (c = 0..5, residue 2^c mod 9 = 1 2 4 8 7 5) bin i of the batch as a 9-bit field at 9 i,
--   bits 54 n .. : the class total (T) of bin i as a 26-bit field at 26 i,
--   bit 80 n     : sentinel (every check of Hist3.batchR and Hist3.pre holds); the whole value is 0 otherwise.
-- Why 9 and 26: fine bin j sits at 9 (j - 3 a0) in the class fine word, so coarse lane l = j / 3 - a0 is the 27-bit
-- lane holding its three phases r = j mod 3 at 9 r (w = 27 = 3 9), and at 26 (j - 3 a0) in the T fine word, the
-- 78-bit T lane (TW = 78 = 3 26) holding the three phase totals at 26 r.  Phase words are then (F >>> 9 r) AND
-- (low 9 bits of every 27-bit lane), no de-interleave.  Counts per fine bin and class are below 2^8 (8-bit batch
-- counters), totals below 6 2^8 < 2^26.  Bins i < n - 1 are real; lane n - 1 (the extra bin) is 0.
-- Mirror: _work/leanL/seg9.py (checked against brute-force atom counts over the exact edges).
namespace Pilot

noncomputable section

namespace Seg9

open Swar Hist3

/-- the n bytes of residue row a in bin order (Hist2.classRow with row block rb) -/
def rowB (rb n a Y : Nat) : Nat :=
  let seg := fun (t : Nat) => ((Y >>> (t * rb * n + a * n)) &&& lowMask n) <<< (t * n)
  seg 0 + seg 1 + seg 2 + seg 3 + seg 4 + seg 5 + seg 6 + seg 7

/-- segment record of one q = 9 batch (layout in the file header) -/
def segRec (s h hu cmin j0 cap : Nat) : Nat :=
  let n := 1 <<< h
  let r := batchR 9 16 s h hu cmin j0 cap
  bif r.1 && pre 9 16 hu cmin cap then
    natStrict r.2 fun Y =>
    natStrict (rowB 16 n 0 Y) fun b0 =>
    natStrict (rowB 16 n 5 Y) fun b1 =>
    natStrict (rowB 16 n 6 Y) fun b2 =>
    natStrict (rowB 16 n 8 Y) fun b3 =>
    natStrict (rowB 16 n 3 Y) fun b4 =>
    natStrict (rowB 16 n 2 Y) fun b5 =>
    natStrict (spreadRows 8 9 h h b0 + (spreadRows 8 9 h h b1 <<< (9 * n)) +
      (spreadRows 8 9 h h b2 <<< (18 * n)) + (spreadRows 8 9 h h b3 <<< (27 * n)) +
      (spreadRows 8 9 h h b4 <<< (36 * n)) + (spreadRows 8 9 h h b5 <<< (45 * n))) fun F =>
    natStrict (spreadRows 8 26 h h b0 + spreadRows 8 26 h h b1 + spreadRows 8 26 h h b2 +
      spreadRows 8 26 h h b3 + spreadRows 8 26 h h b4 + spreadRows 8 26 h h b5) fun G =>
    F + (G <<< (54 * n)) + (1 <<< (80 * n))
  else 0

/-- sentinel test -/
def okSeg (h v : Nat) : Bool := v >>> (80 * (1 <<< h)) == 1

/-- class c fine slice (9-bit fields, n lanes) -/
def selC (h c v : Nat) : Nat := (v >>> (9 * (1 <<< h) * c)) &&& lowMask (9 * (1 <<< h))

/-- T fine slice (26-bit fields, n lanes) -/
def selT (h v : Nat) : Nat := (v >>> (54 * (1 <<< h))) &&& lowMask (26 * (1 <<< h))

end Seg9

end

end Pilot

-- ======== Words9 ========
-- q = 9 word assembly (round 10, stage b item 2): engine functions for the word boxes.
--   catL w ss       flat concatenation of (len, word) records from the low end: record k occupies lanes
--                   [sum of earlier lens, + len k) of width w, taking the low w len bits of its word.  This is the
--                   word form of HistSeg.segWord / segSum (lane l of record k = lane w l of its word).
--   fine words      class c: catL 9 [(1, 0), (L_g, node_g)], node_g = catL 9 [(2^h_i - 1, selC h_i c seg_i)];
--                   T: the same with w = 26 and selT.  Fine bin j sits at lane j - 3 a0 (J43f = 3 a0 + 1).
--   phase f S r F   phase r word: coarse lanes of width 3 f (27 for classes, 78 for T), S lanes, values the
--                   fine counts of bins 3 (a0 + l) + r.
--   kind            order-1 kinds k = 0 P0, 1 W = P0 + 2 P1 + 2 T P2, 2 R1 = P1 + P2, 3 A = P0 + P1 + P2,
--                   4 Am = P0 + P1 + P2 below lane lm + T (P2 from lane lm on), lm = l* = a* - a0 with
--                   M = E_(3 a* + 2) (phase-2 atoms n >= M move up one coarse lane, Refined.mixIdx).
--   charWord        U word of a character coordinate: (sum_pos kind - sum_neg kind) mod 2^(27 K), K = p.t2,
--                   i.e. the encoder E K of the signed lane values (ENGINE_SEMANTICS 14).
-- Classes c = 0..5 are the residues 2^c mod 9.  Coordinates: chi_3: pos [0, 2, 4] neg [1, 3, 5];
-- chi_1 = (1 + om)^c: a pos [0, 1] neg [3, 4], b pos [1, 2] neg [4, 5]; chi_2 = om^c: a pos [0, 3] neg [2, 5],
-- b pos [1, 4] neg [2, 5].
namespace Pilot

noncomputable section

namespace Words9

/-- flat concatenation of (len, word) records, low end first -/
def catL (w : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (n, x) :: ss => (x &&& lowMask (w * n)) + (catL w ss <<< (w * n))

/-- phase r word of a fine word F with f-bit fields, as S coarse lanes of 3 f bits -/
def phase (f S r F : Nat) : Nat := (F >>> (f * r)) &&& (ones (3 * f) S * lowMask f)

/-- order-1 kind k of a fine word (lane width 3 f, mixing lane lm) -/
def kind (f S lm k F : Nat) : Nat :=
  natStrict (phase f S 0 F) fun p0 =>
  natStrict (phase f S 1 F) fun p1 =>
  natStrict (phase f S 2 F) fun p2 =>
  match k with
  | 0 => p0
  | 1 => p0 + 2 * p1 + 2 * (p2 <<< (3 * f))
  | 2 => p1 + p2
  | 3 => p0 + p1 + p2
  | _ => p0 + p1 + (p2 &&& lowMask (3 * f * lm)) + ((p2 - (p2 &&& lowMask (3 * f * lm))) <<< (3 * f))

/-- sum of a list of words -/
def lsumW : List Nat → Nat
  | [] => 0
  | x :: xs => x + lsumW xs

/-- U word of one character coordinate: (sum of kind k over pos classes - over neg classes) mod 2^(27 K) -/
def charWord (K S lm k : Nat) (Fs pos neg : List Nat) : Nat :=
  natStrict (lsumW (pos.map fun c => kind 9 S lm k (Fs.getD c 0))) fun P =>
  natStrict (lsumW (neg.map fun c => kind 9 S lm k (Fs.getD c 0))) fun N =>
  ((P + (1 <<< (27 * K))) - N) &&& lowMask (27 * K)

end Words9

end

end Pilot

-- ======== ChainH ========
-- Pilot engine ChainH (round 8): Chain5 with the slot count h free, bodies identical to agent D2 specs
-- (_work/proof/lean/LayoutNat.lean patHi cm cT patChk, ChainGSpec.lean cstU chainG, ChainTSpec.lean chainT).
-- Lane = 2 h slots of w bits (lane width 2*h*w), data in slots h .. 2h-1 (slot h + b holds the coefficient of
-- y^b in Z[y]/(y^h - 1)); fold multiplier cm h w = 2^(h w) + 1.  For h = 9 every function equals its Chain5
-- namesake (q = 95: h = 9); q = 9 uses h = 6 (G only).  Mirror: _work/leanL/chainh.py (literal transliteration,
-- checked against the class-domain chain in Z[C_h] for h = 6 and h = 9 and against Chain5 at h = 9).
-- Semantics: _work/leanL/ENGINE_SEMANTICS.md (sections 3 to 8 with 9 replaced by h).
namespace Pilot

noncomputable section

namespace ChainH

/-- ones in the data slots h .. 2h-1 of a 2h-slot lane -/
def patHi (h w : Nat) : Nat := lowMask (h * w) <<< (h * w)

/-- 2^(w-1) in each of the 2h slots -/
def patBias (h w : Nat) : Nat := ones w (2 * h) <<< (w - 1)

/-- 2^(w-1) in each data slot -/
def patCd (h w : Nat) : Nat := (ones w h <<< (w - 1)) <<< (h * w)

/-- bits b .. w-1 of each data slot -/
def patChk (h w b : Nat) : Nat := (ones w h * (lowMask w - lowMask b)) <<< (h * w)

/-- fold multiplier -/
def cm (h w : Nat) : Nat := (1 <<< (h * w)) + 1

/-- unsigned constants: on = floor(2^(m2 lb) / (2^lb - 1)) (a one in every lane), MHI at the 6 lengths -/
structure CU where
  one : Nat
  mh2 : Nat
  mh3 : Nat
  mh4 : Nat
  mh5 : Nat
  mh6 : Nat
  mh7 : Nat

def cstU {α : Type} (h w m2 m3 m4 m5 m6 m7 : Nat) (k : CU → α) : α :=
  natStrict (1 <<< (m2 * (2*h*w))) fun p2 =>
  natStrict (p2 / ((1 <<< (2*h*w)) - 1)) fun onw =>
  natStrict (onw * patHi h w) fun mh2 =>
  natStrict (mh2 >>> ((m2 - m3) * (2*h*w))) fun mh3 =>
  natStrict (mh2 >>> ((m2 - m4) * (2*h*w))) fun mh4 =>
  natStrict (mh2 >>> ((m2 - m5) * (2*h*w))) fun mh5 =>
  natStrict (mh2 >>> ((m2 - m6) * (2*h*w))) fun mh6 =>
  natStrict (mh2 >>> ((m2 - m7) * (2*h*w))) fun mh7 =>
  k ⟨onw, mh2, mh3, mh4, mh5, mh6, mh7⟩

/-- signed constants: MHI_k, MASK (lengths m2, m6), Cd_k, P2_k = 2^(m_k lb), LM_k = P2_k - 1, K2_k = P2_k - Cd_k -/
structure CS where
  mh2 : Nat
  mh3 : Nat
  mh4 : Nat
  mh5 : Nat
  mh6 : Nat
  mh7 : Nat
  ms2 : Nat
  ms6 : Nat
  cd2 : Nat
  cd3 : Nat
  cd4 : Nat
  cd5 : Nat
  cd6 : Nat
  cd7 : Nat
  p22 : Nat
  p24 : Nat
  p26 : Nat
  p27 : Nat
  lm2 : Nat
  lm4 : Nat
  lm6 : Nat
  lm7 : Nat
  k22 : Nat
  k24 : Nat
  k27 : Nat

def cstS {α : Type} (h w m2 m3 m4 m5 m6 m7 : Nat) (k : CS → α) : α :=
  natStrict (1 <<< (m2 * (2*h*w))) fun p22 =>
  natStrict (p22 / ((1 <<< (2*h*w)) - 1)) fun onw =>
  natStrict (onw * patHi h w) fun mh2 =>
  natStrict (mh2 >>> ((m2 - m3) * (2*h*w))) fun mh3 =>
  natStrict (mh2 >>> ((m2 - m4) * (2*h*w))) fun mh4 =>
  natStrict (mh2 >>> ((m2 - m5) * (2*h*w))) fun mh5 =>
  natStrict (mh2 >>> ((m2 - m6) * (2*h*w))) fun mh6 =>
  natStrict (mh2 >>> ((m2 - m7) * (2*h*w))) fun mh7 =>
  natStrict (onw * patBias h w) fun ms2 =>
  natStrict (ms2 >>> ((m2 - m6) * (2*h*w))) fun ms6 =>
  natStrict (onw * patCd h w) fun cd2 =>
  natStrict (cd2 >>> ((m2 - m3) * (2*h*w))) fun cd3 =>
  natStrict (cd2 >>> ((m2 - m4) * (2*h*w))) fun cd4 =>
  natStrict (cd2 >>> ((m2 - m5) * (2*h*w))) fun cd5 =>
  natStrict (cd2 >>> ((m2 - m6) * (2*h*w))) fun cd6 =>
  natStrict (cd2 >>> ((m2 - m7) * (2*h*w))) fun cd7 =>
  natStrict (1 <<< (m4 * (2*h*w))) fun p24 =>
  natStrict (1 <<< (m6 * (2*h*w))) fun p26 =>
  natStrict (1 <<< (m7 * (2*h*w))) fun p27 =>
  natStrict (p22 - 1) fun lm2 =>
  natStrict (p24 - 1) fun lm4 =>
  natStrict (p26 - 1) fun lm6 =>
  natStrict (p27 - 1) fun lm7 =>
  natStrict (p22 - cd2) fun k22 =>
  natStrict (p24 - cd4) fun k24 =>
  natStrict (p27 - cd7) fun k27 =>
  k ⟨mh2, mh3, mh4, mh5, mh6, mh7, ms2, ms6, cd2, cd3, cd4, cd5, cd6, cd7, p22, p24, p26, p27,
     lm2, lm4, lm6, lm7, k22, k24, k27⟩

/-- the data digit check word of G: bits b .. w-1 of every data slot over m2 lanes -/
def chkWord (cu : CU) (h w b : Nat) : Nat := cu.one * patChk h w b

/-- sum of a list, left fold from the head -/
def lsum : List Nat → Nat
  | [] => 0
  | x :: xs => xs.foldl (· + ·) x

def kmul (x k : Nat) : Nat := if k = 1 then x else x * k

/-- (sum P) - (sum N), or sum P when N is empty -/
def psub (P N : List Nat) : Nat :=
  match N with
  | [] => lsum P
  | _ :: _ => lsum P - lsum N

/-- digit combine of biased words F_j with signs s_j (true = +): vout = false gives the biased word of
    sum(+-value_j), vout = true its two's complement modulo 2^(m lb) (p2 = 2^(m lb), cd = Cd at length m) -/
def comb (cd p2 : Nat) (vout : Bool) (ts : List (Bool × Nat)) : Nat :=
  let pos := (ts.filter (fun t => t.1)).map (fun t => t.2)
  let neg := (ts.filter (fun t => !t.1)).map (fun t => t.2)
  let base := (bif vout then 0 else 1) + neg.length
  psub (pos ++ (bif vout then [p2] else []) ++ (if pos.length < base then [kmul cd (base - pos.length)] else []))
    (neg ++ (if base < pos.length then [kmul cd (pos.length - base)] else []))

/-- G chain (unsigned); outputs f2 .. f7 -/
def chainG {α : Type} (h : Nat) (cu : CU) (w P0 Wc R1 R1cT AcT Amc : Nat) (k : List Nat → α) : α :=
  natStrict ((P0 * Wc + R1 * R1cT) &&& cu.mh2) fun f2 =>
  natStrict ((f2 * Amc) &&& cu.mh3) fun f3 =>
  natStrict (f2 &&& cu.mh4) fun f24 =>
  natStrict ((f24 * (f24 * cm h w)) &&& cu.mh4) fun f4 =>
  natStrict ((f4 * AcT) &&& cu.mh5) fun f5 =>
  natStrict (f24 &&& cu.mh6) fun f26 =>
  natStrict (((f4 &&& cu.mh6) * (f26 * cm h w)) &&& cu.mh6) fun f6 =>
  natStrict (((f5 &&& cu.mh7) * ((f26 &&& cu.mh7) * cm h w)) &&& cu.mh7) fun f7 =>
  k [f2, f3, f4, f5, f6, f7]

/-- real signed chain for nonnegative order-1 words; negPW: P0 and Wc carry opposite signs.  Outputs the biased
    words f2 .. f7 (f3 carries the sign of Amc, f5 and f7 the sign of AcT). -/
def chainR {α : Type} (h : Nat) (cs : CS) (w : Nat) (negPW : Bool) (P0 Wc R1 R1cT AcT Amc : Nat) (k : List Nat → α) : α :=
  natStrict (P0 * Wc) fun zp =>
  natStrict (R1 * R1cT) fun zq =>
  natStrict (((bif negPW then (zq + cs.p22) - (zp &&& cs.lm2) else zp + zq) + cs.ms2) &&& cs.mh2) fun f2 =>
  natStrict (f2 + cs.k22) fun v2 =>
  natStrict ((v2 * Amc + cs.ms2) &&& cs.mh3) fun f3 =>
  natStrict (v2 &&& cs.lm4) fun v24 =>
  natStrict ((v24 * (v24 * cm h w) + cs.ms2) &&& cs.mh4) fun f4 =>
  natStrict (f4 + cs.k24) fun v4 =>
  natStrict ((v4 * AcT + cs.ms2) &&& cs.mh5) fun f5 =>
  natStrict (v24 &&& cs.lm6) fun v26 =>
  natStrict (((v4 &&& cs.lm6) * (v26 * cm h w) + cs.ms6) &&& cs.mh6) fun f6 =>
  natStrict (((f5 &&& cs.mh7) + cs.k27) * ((v26 &&& cs.lm7) * cm h w) + cs.ms6 &&& cs.mh7) fun f7 =>
  k [f2, f3, f4, f5, f6, f7]

/-- Karatsuba step: X = (x0, x1, x2) two's complement words of (Re, Im, Re + Im), Y premultiplied factors
    (y0, y1, y2) with signs s; continuation gets the biased (Re, Im) of X Y at the fold given by ms, mh, cd -/
def kara {α : Type} (ms mh cd x0 x1 x2 y0 y1 y2 : Nat) (s1 s2 s3 : Bool) (k : Nat → Nat → α) : α :=
  natStrict ((x0 * y0 + ms) &&& mh) fun f1 =>
  natStrict ((x1 * y1 + ms) &&& mh) fun f2 =>
  natStrict ((x2 * y2 + ms) &&& mh) fun f3 =>
  natStrict (comb cd 0 false [(s1, f1), (!s2, f2)]) fun re =>
  natStrict (comb cd 0 false [(s3, f3), (!s1, f1), (!s2, f2)]) fun im =>
  k re im

/-- Gaussian order-1 words (nonnegative) and their signs (true = +) -/
structure GOps where
  P0r : Nat
  P0i : Nat
  P0s : Nat
  Wcr : Nat
  Wci : Nat
  Wcs : Nat
  R1s : Nat
  R1dcT : Nat
  R1r : Nat
  R1i2cT : Nat
  AcTr : Nat
  AcTi : Nat
  AcTs : Nat
  Amcr : Nat
  Amci : Nat
  Amcs : Nat

structure GSg where
  P0r : Bool
  P0i : Bool
  P0s : Bool
  Wcr : Bool
  Wci : Bool
  Wcs : Bool
  R1s : Bool
  R1dcT : Bool
  R1r : Bool
  R1i2cT : Bool
  AcTr : Bool
  AcTi : Bool
  AcTs : Bool
  Amcr : Bool
  Amci : Bool
  Amcs : Bool

/-- product sign as a Bool (true = +) -/
def sx (a b : Bool) : Bool := a == b

/-- Gaussian chain: outputs [V Re2, V Im2, Re3, Im3, .., Re7, Im7] (two's complement at level 2, biased after) -/
def chainC {α : Type} (h : Nat) (cs : CS) (w : Nat) (o : GOps) (g : GSg) (k : List Nat → α) : α :=
  natStrict ((o.P0r * o.Wcr + cs.ms2) &&& cs.mh2) fun f1 =>
  natStrict ((o.P0i * o.Wci + cs.ms2) &&& cs.mh2) fun f2 =>
  natStrict ((o.P0s * o.Wcs + cs.ms2) &&& cs.mh2) fun f3 =>
  natStrict ((o.R1s * o.R1dcT + cs.ms2) &&& cs.mh2) fun g1 =>
  natStrict ((o.R1r * o.R1i2cT + cs.ms2) &&& cs.mh2) fun g2 =>
  natStrict (comb cs.cd2 cs.p22 true [(sx g.P0r g.Wcr, f1), (!(sx g.P0i g.Wci), f2), (sx g.R1s g.R1dcT, g1)])
    fun vr2 =>
  natStrict (comb cs.cd2 cs.p22 true [(sx g.P0s g.Wcs, f3), (!(sx g.P0r g.Wcr), f1), (!(sx g.P0i g.Wci), f2),
    (sx g.R1r g.R1i2cT, g2)]) fun vi2 =>
  natStrict (vr2 + vi2) fun vs2 =>
  kara cs.ms2 cs.mh3 cs.cd3 vr2 vi2 vs2 o.Amcr o.Amci o.Amcs g.Amcr g.Amci g.Amcs fun re3 im3 =>
  natStrict (vr2 &&& cs.lm4) fun vr4 =>
  natStrict (vi2 &&& cs.lm4) fun vi4 =>
  natStrict (vs2 &&& cs.lm4) fun vs4 =>
  natStrict ((vs4 * (((vr4 + cs.p24) - vi4) * cm h w) + cs.ms2) &&& cs.mh4) fun re4 =>
  natStrict ((vr4 * (vi4 * (2 * cm h w)) + cs.ms2) &&& cs.mh4) fun im4 =>
  natStrict (re4 + cs.k24) fun wr4 =>
  natStrict (im4 + cs.k24) fun wi4 =>
  natStrict (wr4 + wi4) fun ws4 =>
  kara cs.ms2 cs.mh5 cs.cd5 wr4 wi4 ws4 o.AcTr o.AcTi o.AcTs g.AcTr g.AcTi g.AcTs fun re5 im5 =>
  natStrict (vr4 &&& cs.lm6) fun yr6 =>
  natStrict (vi4 &&& cs.lm6) fun yi6 =>
  natStrict (vs4 &&& cs.lm6) fun ys6 =>
  kara cs.ms6 cs.mh6 cs.cd6 (wr4 &&& cs.lm6) (wi4 &&& cs.lm6) (ws4 &&& cs.lm6)
    (yr6 * cm h w) (yi6 * cm h w) (ys6 * cm h w) true true true fun re6 im6 =>
  natStrict ((re5 &&& cs.mh7) + cs.k27) fun xr7 =>
  natStrict ((im5 &&& cs.mh7) + cs.k27) fun xi7 =>
  kara cs.ms6 cs.mh7 cs.cd7 xr7 xi7 (xr7 + xi7)
    ((yr6 &&& cs.lm7) * cm h w) ((yi6 &&& cs.lm7) * cm h w) ((ys6 &&& cs.lm7) * cm h w) true true true fun re7 im7 =>
  k [vr2, vi2, re3, im3, re4, im4, re5, im5, re6, im6, re7, im7]

/-- T check word: (t + (t <<< TW)) AND thi (D2, ChainTSpec.tchk) -/
def tchk (TW thi t : Nat) : Nat := (t + (t <<< TW)) &&& thi

/-- T chain (F1 fix; ChainTSpec body with the check bit B as a parameter and t2 truncated to m3 before the t3
    product, round 9, both reported to D2): lane totals in TW-bit lanes (t5, t7 at offset 1), kept lengths m2 .. m7
    (m2 the largest), thi = bits B .. TW-1 of every lane below m2.  Continuation: [t2 .. t7] and the 11 check words
    tchk of P0, W, R1, A, Am, t2, .. t7, all 0 iff every kept T(l) + T(l-1) < 2^B, sound when every input digit is
    below 2^(TW-1) and 2 m2 (2^B - 1)^2 < 2^(TW-1) (ENGINE_SEMANTICS 7.1).  In use: q = 95 TW 82 B 30, q = 9 TW 77
    B 26. -/
def chainT {α : Type} (TW B m2 m3 m4 m5 m6 m7 P0 W R1 A Am : Nat) (k : List Nat → List Nat → α) : α :=
  natStrict (1 <<< (m2 * TW)) fun p2 =>
  natStrict (p2 - 1) fun l2 =>
  natStrict ((1 <<< (m3 * TW)) - 1) fun l3 =>
  natStrict ((1 <<< (m4 * TW)) - 1) fun l4 =>
  natStrict ((1 <<< (m5 * TW)) - 1) fun l5 =>
  natStrict ((1 <<< (m6 * TW)) - 1) fun l6 =>
  natStrict ((1 <<< (m7 * TW)) - 1) fun l7 =>
  natStrict ((P0 * W + R1 * (R1 <<< TW)) &&& l2) fun t2 =>
  natStrict (((t2 &&& l3) * Am) &&& l3) fun t3 =>
  natStrict (t2 &&& l4) fun t24 =>
  natStrict ((t24 * t24) &&& l4) fun t4 =>
  natStrict ((t4 * (A <<< TW)) &&& l5) fun t5 =>
  natStrict (((t4 &&& l6) * (t24 &&& l6)) &&& l6) fun t6 =>
  natStrict (((t5 &&& l7) * (t24 &&& l7)) &&& l7) fun t7 =>
  natStrict ((p2 / ((1 <<< TW) - 1)) * ((1 <<< TW) - (1 <<< B))) fun thi =>
  k [t2, t3, t4, t5, t6, t7]
    [tchk TW thi P0, tchk TW thi W, tchk TW thi R1, tchk TW thi A, tchk TW thi Am,
     tchk TW thi t2, tchk TW thi t3, tchk TW thi t4, tchk TW thi t5, tchk TW thi t6, tchk TW thi t7]

/-! Synthetic order-1 words for the P5'' probes (mirror: _work/leanL/run_p5v5.py).  A unit pattern every P
lanes (period word onp, top unit lane S - 5): P0 = u(0, s0), W = u(0, s0) + 2 u(3, s1) + 2 u(6, s2),
R1 = u(3, s1) + u(5, s2), A = u(0, s0) + u(3, s1) + u(5, s2), Am = u(0, s0) + u(3, s1) + u(6, s2). -/

def onpW (lb S P : Nat) : Nat := (1 <<< ((S + P - 5) * lb)) / ((1 <<< (P * lb)) - 1)

def unitAt (h w lane slot : Nat) : Nat := 1 <<< (lane * (2*h*w) + h * w + slot * w)

structure Pat where
  P0 : Nat
  W : Nat
  R1 : Nat
  A : Nat
  Am : Nat

def pats (h w s0 s1 s2 : Nat) : Pat :=
  ⟨unitAt h w 0 s0, unitAt h w 0 s0 + 2 * unitAt h w 3 s1 + 2 * unitAt h w 6 s2, unitAt h w 3 s1 + unitAt h w 5 s2,
   unitAt h w 0 s0 + unitAt h w 3 s1 + unitAt h w 5 s2, unitAt h w 0 s0 + unitAt h w 3 s1 + unitAt h w 6 s2⟩

/-- c 2^lb: fold multiplier with the one-lane shift T -/
def cT (h w : Nat) : Nat := cm h w <<< (2 * h * w)

/-- premultiplied real words P0, Wc, R1, R1cT, AcT, Amc of one synthetic component -/
def synthR {α : Type} (h w onp cid : Nat) (k : Nat → Nat → Nat → Nat → Nat → Nat → α) : α :=
  k (onp * (pats h w (Nat.mod cid h) (Nat.mod (cid + 4) h) (Nat.mod (cid + 7) h)).P0)
    (onp * ((pats h w (Nat.mod cid h) (Nat.mod (cid + 4) h) (Nat.mod (cid + 7) h)).W * cm h w))
    (onp * (pats h w (Nat.mod cid h) (Nat.mod (cid + 4) h) (Nat.mod (cid + 7) h)).R1)
    (onp * ((pats h w (Nat.mod cid h) (Nat.mod (cid + 4) h) (Nat.mod (cid + 7) h)).R1 * cT h w))
    (onp * ((pats h w (Nat.mod cid h) (Nat.mod (cid + 4) h) (Nat.mod (cid + 7) h)).A * cT h w))
    (onp * ((pats h w (Nat.mod cid h) (Nat.mod (cid + 4) h) (Nat.mod (cid + 7) h)).Am * cm h w))

/-- Gaussian synthetic words: Re pattern slots (8, 6, 7), Im pattern slots from cid -/
def synthCo (h w onp : Nat) (pr pq : Pat) : GOps :=
  ⟨onp * pr.P0, onp * pq.P0, onp * (pr.P0 + pq.P0),
   onp * (pr.W * cm h w), onp * (pq.W * cm h w), onp * ((pr.W + pq.W) * cm h w),
   onp * (pr.R1 + pq.R1), onp * ((pr.R1 - pq.R1) * cT h w), onp * pr.R1, onp * (pq.R1 * (2 * cT h w)),
   onp * (pr.A * cT h w), onp * (pq.A * cT h w), onp * ((pr.A + pq.A) * cT h w),
   onp * (pr.Am * cm h w), onp * (pq.Am * cm h w), onp * ((pr.Am + pq.Am) * cm h w)⟩

def synthC (h w onp cid : Nat) : GOps :=
  synthCo h w onp (pats h w (Nat.mod 8 h) (Nat.mod 6 h) (Nat.mod 7 h))
    (pats h w (Nat.mod (cid + 1) 5) (Nat.mod (cid + 2) 5) (Nat.mod (cid + 3) 5))

def allPlus : GSg := ⟨true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true⟩

/-- lane totals of the G synthetic words (82-bit lanes) -/
def synthT {α : Type} (S P : Nat) (k : Nat → Nat → Nat → Nat → Nat → α) : α :=
  natStrict ((1 <<< ((S + P - 5) * 82)) / ((1 <<< (P * 82)) - 1)) fun onp =>
  k (onp * 1) (onp * (1 + 2 * (1 <<< 246) + 2 * (1 <<< 492))) (onp * ((1 <<< 246) + (1 <<< 410)))
    (onp * (1 + (1 <<< 246) + (1 <<< 410))) (onp * (1 + (1 <<< 246) + (1 <<< 492)))

end ChainH

end

end Pilot

-- ======== ChainU ========
-- Pilot engine ChainU (round 9): unpadded character words (agent A2's U design) for small cyclic groups, first use
-- q = 9 (C6, class c = 2^c mod 9).  Mirror: _work/leanL/chainu.py (literal traced transliteration, checked against
-- the class-domain chain in Z[C6][lanes]); semantics: ENGINE_SEMANTICS 14.
--
-- A word is the image of a truncated lane polynomial sum_l v_l x^l under the ring hom Z[x]/(x^m) -> Z/2^(m w),
-- x -> 2^w (one data slot per lane, no fold multiplier, signed lanes allowed).  Products masked with 2^(m w) - 1 are
-- exact images whatever the carries, so the chains need no exactness hypothesis; a lane is read back with decodeB,
-- exact when |v_l| < 2^(w-1).  For a character chi, |chi(c_k)(l)| <= T_k(l) < 2^B by the T check (ChainH.chainT
-- with check bit B), so w >= B + 1 certifies every decode (q = 9: B = 26, w = 27, TW = 77).
-- C6 characters: chi_0 = 1 is the T chain itself (exact lane totals), chi_3 = (-1)^c is a Z word (chainZ), chi_1 =
-- (1 + om)^c and chi_2 = om^c (om^2 = -1 - om) are Eisenstein word pairs (chainE, 3-product Karatsuba).
namespace Pilot

noncomputable section

namespace ChainU

/-- biased read-back: lane l is v_l + 2^(w-1) when every lane value of V lies in [-2^(w-1), 2^(w-1)) -/
def decodeB (w m V : Nat) : Nat := (V + (ones w m <<< (w - 1))) &&& lowMask (m * w)

/-- real character chain: the ChainH.chainT products with lane width w, mod 2^(m_k w), no checks; kept lengths are
    the T lengths (c5, c7 at offset 1) -/
def chainZ {α : Type} (w m2 m3 m4 m5 m6 m7 P0 W R1 A Am : Nat) (k : List Nat → α) : α :=
  natStrict ((1 <<< (m2 * w)) - 1) fun l2 =>
  natStrict ((1 <<< (m3 * w)) - 1) fun l3 =>
  natStrict ((1 <<< (m4 * w)) - 1) fun l4 =>
  natStrict ((1 <<< (m5 * w)) - 1) fun l5 =>
  natStrict ((1 <<< (m6 * w)) - 1) fun l6 =>
  natStrict ((1 <<< (m7 * w)) - 1) fun l7 =>
  natStrict ((P0 * W + R1 * (R1 <<< w)) &&& l2) fun t2 =>
  natStrict (((t2 &&& l3) * Am) &&& l3) fun t3 =>
  natStrict (t2 &&& l4) fun t24 =>
  natStrict ((t24 * t24) &&& l4) fun t4 =>
  natStrict ((t4 * (A <<< w)) &&& l5) fun t5 =>
  natStrict (((t4 &&& l6) * (t24 &&& l6)) &&& l6) fun t6 =>
  natStrict (((t5 &&& l7) * (t24 &&& l7)) &&& l7) fun t7 =>
  k [t2, t3, t4, t5, t6, t7]

/-- Eisenstein product mod p = 2^(m w), l = p - 1, of x = xr + xi om and y = yr + yi om:
    re = xr yr - xi yi, im = (xr + xi)(yr + yi) - xr yr - 2 xi yi -/
def emul {α : Type} (p l xr xi yr yi : Nat) (k : Nat → Nat → α) : α :=
  natStrict ((xr * yr) &&& l) fun e1 =>
  natStrict ((xi * yi) &&& l) fun e2 =>
  natStrict (((xr + xi) * (yr + yi)) &&& l) fun e3 =>
  natStrict ((e1 + p - e2) &&& l) fun re =>
  natStrict ((e3 + 3 * p - e1 - 2 * e2) &&& l) fun im =>
  k re im

/-- Eisenstein square: re = xr^2 - xi^2, im = (xr + xi)^2 - xr^2 - 2 xi^2 -/
def esq {α : Type} (p l xr xi : Nat) (k : Nat → Nat → α) : α :=
  natStrict ((xr * xr) &&& l) fun e1 =>
  natStrict ((xi * xi) &&& l) fun e2 =>
  natStrict (((xr + xi) * (xr + xi)) &&& l) fun e3 =>
  natStrict ((e1 + p - e2) &&& l) fun re =>
  natStrict ((e3 + 3 * p - e1 - 2 * e2) &&& l) fun im =>
  k re im

/-- Eisenstein character chain (same algebra and kept lengths as chainZ); outputs [re2, im2, .., re7, im7] -/
def chainE {α : Type} (w m2 m3 m4 m5 m6 m7 P0r P0i Wr Wi R1r R1i Ar Ai Amr Ami : Nat) (k : List Nat → α) : α :=
  natStrict (1 <<< (m2 * w)) fun p2 =>
  natStrict (p2 - 1) fun l2 =>
  natStrict (1 <<< (m3 * w)) fun p3 =>
  natStrict (p3 - 1) fun l3 =>
  natStrict (1 <<< (m4 * w)) fun p4 =>
  natStrict (p4 - 1) fun l4 =>
  natStrict (1 <<< (m5 * w)) fun p5 =>
  natStrict (p5 - 1) fun l5 =>
  natStrict (1 <<< (m6 * w)) fun p6 =>
  natStrict (p6 - 1) fun l6 =>
  natStrict (1 <<< (m7 * w)) fun p7 =>
  natStrict (p7 - 1) fun l7 =>
  emul p2 l2 P0r P0i Wr Wi fun ar ai =>
  esq p2 l2 R1r R1i fun br bi =>
  natStrict ((ar + (br <<< w)) &&& l2) fun c2r =>
  natStrict ((ai + (bi <<< w)) &&& l2) fun c2i =>
  emul p3 l3 (c2r &&& l3) (c2i &&& l3) Amr Ami fun c3r c3i =>
  natStrict (c2r &&& l4) fun d4r =>
  natStrict (c2i &&& l4) fun d4i =>
  esq p4 l4 d4r d4i fun c4r c4i =>
  emul p5 l5 c4r c4i (Ar <<< w) (Ai <<< w) fun c5r c5i =>
  emul p6 l6 (c4r &&& l6) (c4i &&& l6) (d4r &&& l6) (d4i &&& l6) fun c6r c6i =>
  emul p7 l7 (c5r &&& l7) (c5i &&& l7) (d4r &&& l7) (d4i &&& l7) fun c7r c7i =>
  k [c2r, c2i, c3r, c3i, c4r, c4i, c5r, c5i, c6r, c6i, c7r, c7i]

/-- C6 class counts (class c = 2^c mod 9) from character values of one lane or one window sum: x0 = chi_0 (the exact
    T value), d3 = chi_3 + beta, (a1, b1) and (a2, b2) = the Z[om] coordinates of chi_1, chi_2 plus (beta, beta).
    6 cnt(c) = pos_c - neg_c; the flag is true iff every pos_c >= neg_c and 6 divides pos_c - neg_c. -/
def recon6 (beta x0 d3 a1 b1 a2 b2 : Nat) : List Nat × Bool :=
  let ps := [x0 + d3 + 2 * a1 + 2 * a2, x0 + a1 + b1 + 2 * b2, x0 + d3 + 2 * b1, x0 + b1 + 2 * a2 + beta,
             x0 + d3 + 2 * b2, x0 + a1 + 4 * beta]
  let ns := [b1 + b2 + 3 * beta, d3 + a2 + 2 * beta, a1 + a2 + b2, d3 + 2 * a1 + b2, a1 + b1 + a2,
             d3 + 2 * b1 + a2 + b2]
  ((List.zip ps ns).map (fun pn => (pn.1 - pn.2) / 6),
   (List.zip ps ns).all (fun pn => Nat.ble pn.2 pn.1 && Nat.mod (pn.1 - pn.2) 6 == 0))

/-- synthetic order-1 words at lane width lw: the ChainH unit pattern (lanes 0, 3, 5, 6 of every period of P lanes,
    up to lane S + P - 5) with the coefficient g = cid + 1 on some lanes -/
def synthU {α : Type} (lw S P cid : Nat) (k : Nat → Nat → Nat → Nat → Nat → α) : α :=
  natStrict ((1 <<< ((S + P - 5) * lw)) / ((1 <<< (P * lw)) - 1)) fun onp =>
  k (onp * (cid + 1)) (onp * ((cid + 1) + 2 * (1 <<< (3 * lw)) + 2 * (1 <<< (6 * lw))))
    (onp * ((1 <<< (3 * lw)) + (cid + 1) * (1 <<< (5 * lw))))
    (onp * ((cid + 1) + (1 <<< (3 * lw)) + (1 <<< (5 * lw))))
    (onp * ((cid + 1) + (1 <<< (3 * lw)) + (1 <<< (6 * lw))))

end ChainU

end

end Pilot

-- ======== Check9 ========
-- Check9 skeleton (round 9): the statement shape of the q = 9 module decide, unpadded character design (ChainU),
-- for agent D2's Q9.lean.  No decide in this file: S1' (ENGINE_SEMANTICS 9) and the node stage (S4/S5,
-- S45_TARGET.md / CHECK_SHAPE.md) are passed in as functions until they exist; the final file states
--     def check9 : module s1q9 nodes9 p9 = true := by decide +kernel
-- (small literal parameters only; every big value stays inside the decide, commander rule round 8).
-- Classes: (Z/9)* = C6 generated by 2, class c (0 <= c < 6) is the residue 2^c mod 9 (1, 2, 4, 8, 7, 5).
-- Characters: chi_0 = 1 is the T chain (exact lane totals, TW-bit lanes, check bit B); chi_3(c) = (-1)^c is a Z
-- word (chainZ); chi_1(c) = (1 + om)^c and chi_2(c) = om^c are Eisenstein word pairs (chainE), om^2 = -1 - om.
-- Every chain uses the T kept lengths t2 .. t7 (c5, c7 at offset 1).  Decoding a character lane is exact because
-- |chi(c_k)(l)| <= T_k(l) < 2^B (T check) and w >= B + 1 (checked below); classes by ChainU.recon6.
-- Round-8 version (padded G chain, h = 6) is superseded: it breaks the Nat cap at R = 283600.
namespace Pilot.Check9

open Pilot Pilot.ChainH Pilot.ChainU

/-- small literal parameters of a q = 9 module -/
structure Params where
  R : Nat
  M : Nat
  cap : Nat
  a0 : Nat
  n : Nat
  t2 : Nat
  t3 : Nat
  t4 : Nat
  t5 : Nat
  t6 : Nat
  t7 : Nat
  w : Nat
  B : Nat
  TW : Nat

/-- real q = 9 parameters (CHECK_SHAPE section 1 order: R, M, cap, a0, n, T lengths, w, B, TW).  cap is INCLUSIVE:
    atoms 43 <= m <= cap = Node.cap = 10^9 (S1' clips edges at cap + 1).  M = E_(3 a* + 2) = 1400002, the
    phase-2 start of coarse lane a* = logBin(R, 1.4e6) = 4013502 (l* = a* - a0 = 2946826; round 10 decision);
    a0 = J43 = 1066676, n = S order-1 lanes; T lengths n2, n3, n4, n5 + 1, n6, n7 + 1 from the q = 95 size
    formula (to be replaced by agent A constants); w = 27, B = 26, TW = 78 (round 10: 78 = 3 26 for the T phase
    layout; 2 t2 (2^26 - 1)^2 < 2^77; largest T product 788 Mbit) -/
def p9 : Params :=
  ⟨283600, 1400002, 1000000000, 1066676, 4810443, 6355821, 5289145, 4222469, 3155794, 2089117, 1022442, 27, 26, 78⟩

/-- order-1 words as S1' emits them: T words (lane totals, TW lanes), the chi_3 Z words and the Eisenstein
    coordinate words of chi_1 (a) and chi_2 (b), each as residues mod 2^(t2 w) -/
structure O1 where
  TP0 : Nat
  TW : Nat
  TR1 : Nat
  TA : Nat
  TAm : Nat
  ZP0 : Nat
  ZW : Nat
  ZR1 : Nat
  ZA : Nat
  ZAm : Nat
  aP0r : Nat
  aP0i : Nat
  aWr : Nat
  aWi : Nat
  aR1r : Nat
  aR1i : Nat
  aAr : Nat
  aAi : Nat
  aAmr : Nat
  aAmi : Nat
  bP0r : Nat
  bP0i : Nat
  bWr : Nat
  bWi : Nat
  bR1r : Nat
  bR1i : Nat
  bAr : Nat
  bAi : Nat
  bAmr : Nat
  bAmi : Nat

/-- one q = 9 module: S1' passes its words and its own check flag; then the T chain (all 11 check words 0), the
    chi_3 chain, the two Eisenstein chains, and the node stage on (T, chi_3, chi_1, chi_2) outputs. -/
def module (s1 : Params → (O1 → Bool → Bool) → Bool)
    (nodes : Params → List Nat → List Nat → List Nat → List Nat → Bool) (p : Params) : Bool :=
  s1 p fun o ok =>
    ok && Nat.ble (p.B + 1) p.w &&
    (chainT p.TW p.B p.t2 p.t3 p.t4 p.t5 p.t6 p.t7 o.TP0 o.TW o.TR1 o.TA o.TAm fun T D =>
     chainZ p.w p.t2 p.t3 p.t4 p.t5 p.t6 p.t7 o.ZP0 o.ZW o.ZR1 o.ZA o.ZAm fun Z =>
     chainE p.w p.t2 p.t3 p.t4 p.t5 p.t6 p.t7 o.aP0r o.aP0i o.aWr o.aWi o.aR1r o.aR1i o.aAr o.aAi o.aAmr o.aAmi
       fun E1 =>
     chainE p.w p.t2 p.t3 p.t4 p.t5 p.t6 p.t7 o.bP0r o.bP0i o.bWr o.bWi o.bR1r o.bR1i o.bAr o.bAi o.bAmr o.bAmi
       fun E2 =>
     D.all (fun d => d == 0) && nodes p T Z E1 E2)

/-- module body, exactly agent D2's Bridge9.body9 text (round 10 box shape): the chain Bool on order-1 words o read
    from the S1 word boxes (o9 in P9Wa).  The node stage also receives the order-1 A words in front of each list
    (lengths 7, 7, 14, 14; D1 R1, round 10).  Final check: body nodes9 p9 o9 = true by decide +kernel. -/
def body (nodes : Params → List Nat → List Nat → List Nat → List Nat → Bool) (p : Params) (o : O1) : Bool :=
  Nat.ble (p.B + 1) p.w &&
  (chainT p.TW p.B p.t2 p.t3 p.t4 p.t5 p.t6 p.t7 o.TP0 o.TW o.TR1 o.TA o.TAm fun T D =>
   chainZ p.w p.t2 p.t3 p.t4 p.t5 p.t6 p.t7 o.ZP0 o.ZW o.ZR1 o.ZA o.ZAm fun Z =>
   chainE p.w p.t2 p.t3 p.t4 p.t5 p.t6 p.t7 o.aP0r o.aP0i o.aWr o.aWi o.aR1r o.aR1i o.aAr o.aAi
     o.aAmr o.aAmi fun E1 =>
   chainE p.w p.t2 p.t3 p.t4 p.t5 p.t6 p.t7 o.bP0r o.bP0i o.bWr o.bWi o.bR1r o.bR1i o.bAr o.bAi
     o.bAmr o.bAmi fun E2 =>
   D.all (fun d => d == 0) &&
     nodes p (o.TA :: T) (o.ZA :: Z) (o.aAr :: o.aAi :: E1) (o.bAr :: o.bAi :: E2))

end Pilot.Check9

-- ======== Nodes ========
-- Pilot engine Nodes (S4/S5 node stage, agent D1), first slice: the word primitives of S45_DESIGN.md and the
-- exact short functional of one class stream on one page group.  Mirror: _work/proof/gen/nodes_mirror.py
-- (bit-exact, self-checked against the direct S45_TARGET formulas); toy values in Pilot.NodesTest.
--
-- Words are ring images Z[x]/(x^n) -> Z/2^(w n), x -> 2^w (two's complement lanes, as ChainU).  Every
-- function here is a fixed number of big-number operations (no per-lane recursion); hadIdx costs h bit planes.
--
-- shortSide w n h beta Wb Kp Kn ts wins: node j (lane j of the result, j < n - 4) is absolute bin Wb + 4 + j;
-- wins = window words of the orders (lane L = bin Wb + L), ts = the order terms of the side (lane shift
-- d = dn - up, row coefficient c = cp - cn, E coefficient c (3 d + e) = ep - en), Kp - Kn = the side constant
-- (rows below the window and the lanes dropped by positive shifts).  The result lane is
--   Kp - Kn + sum over L < j + 4 of (3 (Wb + L) G L + E L),   G = sum c shift(win), E = sum c (3 d + e) shift(win),
-- which is S45_TARGET section 1 (PagesBase.rowF_table) on that node.  The index product L G L is hadIdx on the
-- biased word G + beta (digits G L + beta < 2 beta), minus beta times the ramp (PagesShort uses beta =
-- 2^(w-1)).  The node lanes are cut from the biased read-back Q of the running sums (digits P + 2^(w-1), so no
-- borrow crosses the cut), and the bias is removed with the constant: Kp - (Kn + 2^(w-1)).
--
-- Tracer (leanL/tr.py through the mirror, synthetic digits below 2^22, 7 orders, both sides, one page group of
-- 81632 nodes, h = 17): w = 81: 0.257 GB traced + 0.109 GB shared constants (ones, ramp, 17 bit masks), 668 ops,
-- largest Nat 13.2 Mbit; w = 96: 0.305 + 0.130 GB.  Peak estimate 0.45 + 1.15 * 0.37 = 0.88 GiB per group stream.
namespace Pilot

noncomputable section

namespace Nodes

/-- one order term of a side: lane shift d = dn - up, row coefficient cp - cn, E coefficient ep - en -/
structure OTerm where
  up : Nat
  dn : Nat
  cp : Nat
  cn : Nat
  ep : Nat
  en : Nat

/-- lane L of the result is lane L + dn - up of x (zero filled below, truncated to the ring) -/
def mv (w Mn up dn x : Nat) : Nat := ((x <<< (w * up)) &&& Mn) >>> (w * dn)

/-- signed scalar multiple (p - q) x in the ring Z/(Mn + 1), for x at most Mn -/
def smulZ (Mn p q x : Nat) : Nat := (x * p + (Mn + 1) * q - x * q) &&& Mn

/-- sum over the terms of (row or E) coefficient times the shifted window word -/
def combo (w Mn : Nat) (e : Bool) : List OTerm → List Nat → Nat
  | t :: ts, x :: xs =>
    (combo w Mn e ts xs + smulZ Mn (if e then t.ep else t.cp) (if e then t.en else t.cn) (mv w Mn t.up t.dn x))
      &&& Mn
  | _, _ => 0

/-- full lanes whose lane index has bit b set (period 2^(b+1) lanes) -/
def bitMask (w n b : Nat) : Nat :=
  periodic (w * (2 * (1 <<< b))) (lowMask (w * (1 <<< b)) <<< (w * (1 <<< b))) (w * n)

/-- index product by bit planes: lane L becomes L times lane L of u (n at most 2^h, products below 2^w) -/
def hadIdx (w n u : Nat) : Nat → Nat
  | 0 => 0
  | b + 1 => hadIdx w n u b + ((u &&& bitMask w n b) <<< b)

/-- lane L holds L -/
def ramp (w n Mn : Nat) : Nat := ((ones w n * ones w n) <<< w) &&& Mn

/-- exclusive running sums: lane m holds the sum of the lanes L below m -/
def run (w n Mn x : Nat) : Nat := (((x <<< w) &&& Mn) * ones w n) &&& Mn

/-- the short functional of one side on nodes 0 .. n - 5 (see the header) -/
def shortSide (w n h beta Wb Kp Kn : Nat) (ts : List OTerm) (wins : List Nat) : Nat :=
  natStrict (lowMask (w * n)) fun Mn =>
  natStrict (combo w Mn false ts wins) fun G =>
  natStrict (combo w Mn true ts wins) fun E =>
  natStrict ((G + ones w n * beta) &&& Mn) fun Gb =>
  natStrict ((hadIdx w n Gb h + (Mn + 1) - ((ramp w n Mn * beta) &&& Mn)) &&& Mn) fun H =>
  natStrict ((G * (3 * Wb) + H * 3 + E) &&& Mn) fun Y =>
  natStrict (run w n Mn Y) fun P =>
  natStrict ((P + ones w n * (1 <<< (w - 1))) &&& Mn) fun Q =>
  natStrict (lowMask (w * (n - 4))) fun M4 =>
  ((Q >>> (w * 4)) + ones w (n - 4) * Kp + smulZ M4 0 (Kn + (1 <<< (w - 1))) (ones w (n - 4))) &&& M4

/-- the order terms of the lower side (orders 1 .. 7, S45_TARGET section 1 table) -/
def termsLo : List OTerm :=
  [⟨0, 0, 840, 0, 0, 0⟩, ⟨0, 1, 0, 420, 0, 2520⟩, ⟨1, 0, 280, 0, 0, 1400⟩, ⟨0, 1, 0, 210, 0, 1890⟩,
   ⟨2, 0, 168, 0, 0, 1344⟩, ⟨0, 2, 0, 140, 0, 2100⟩, ⟨3, 0, 120, 0, 0, 1440⟩]

/-- the order terms of the upper side -/
def termsHi : List OTerm :=
  [⟨0, 1, 840, 0, 5040, 0⟩, ⟨0, 0, 0, 420, 420, 0⟩, ⟨0, 1, 280, 0, 2520, 0⟩, ⟨1, 0, 0, 210, 1050, 0⟩,
   ⟨0, 1, 168, 0, 2016, 0⟩, ⟨2, 0, 0, 140, 1260, 0⟩, ⟨0, 2, 120, 0, 2160, 0⟩]

/-- lower bound of 3 J A for every J in [jlo, jhi], lanewise: 3 jlo A where A is at least 0, 3 jhi A elsewhere
    (A a ring element with every lane below 2^(w-1) in absolute value) -/
def jbound (w n A jlo jhi : Nat) : Nat :=
  natStrict (lowMask (w * n)) fun Mn =>
  natStrict (ones w n * (1 <<< (w - 1))) fun hb =>
  natStrict ((A + hb) &&& Mn) fun Ab =>
  natStrict (((Ab &&& hb) >>> (w - 1)) * lowMask w) fun pm =>
  natStrict (Ab &&& pm) fun Ap =>
  natStrict (hb &&& pm) fun hp =>
  (Ap * (3 * jlo) + (Ab - Ap) * (3 * jhi) + (Mn + 1) * (3 * jhi + 3 * jlo + 1) - (hp * (3 * jlo) + (hb - hp) * (3 * jhi)))
    &&& Mn

/-- every lane of the ring element s is at least 0 (lanes below 2^(w-1) in absolute value) -/
def lanesNonneg (w n s : Nat) : Bool :=
  (((s + ones w n * (1 <<< (w - 1))) &&& lowMask (w * n)) &&& (ones w n * (1 <<< (w - 1)))) ==
    ones w n * (1 <<< (w - 1))

/-- (lane total, first lane moment) of a word with digits at least 0, when both are below 2^w - 1 -/
def fold2 (w x : Nat) : Nat × Nat :=
  (Nat.mod (Nat.mod x (((1 <<< w) - 1) * ((1 <<< w) - 1))) ((1 <<< w) - 1),
   Nat.mod x (((1 <<< w) - 1) * ((1 <<< w) - 1)) / ((1 <<< w) - 1))

/-- repack the 2^d lanes of width w1 of V into lanes of width w2 (tree recursion, about d passes over the word) -/
def spread (w1 w2 : Nat) : Nat → Nat → Nat
  | 0, V => V
  | d + 1, V =>
    natStrict (V &&& lowMask (w1 * (1 <<< d))) fun lo =>
    natStrict (V >>> (w1 * (1 <<< d))) fun hi =>
    spread w1 w2 d lo + (spread w1 w2 d hi <<< (w2 * (1 <<< d)))

/-- the scaled class word 6 g_s of one order (ChainUSpec.inv6): T plus signed multiples (p - q) of the five biased
    character words Z, A1, B1, A2, B2 (chi_3, chi_1 re/im, chi_2 re/im) and the bias correction (bp - bq) on every
    lane, all in w-bit lanes of the ring mod Mn + 1 -/
def classW (w n Mn T Z A1 B1 A2 B2 p3 q3 pa qa pb qb pc qc pd qd bp bq : Nat) : Nat :=
  (T + smulZ Mn p3 q3 Z + smulZ Mn pa qa A1 + smulZ Mn pb qb B1 + smulZ Mn pc qc A2 + smulZ Mn pd qd B2 +
    smulZ Mn bp bq (ones w n)) &&& Mn

end Nodes

end

end Pilot

-- ======== NodesU ========
-- Pilot engine NodesU (agent D1, S4/S5 O3): the node-stage group engine of the U design (classes from the T word
-- and the five character coordinate words chi_3, chi_1 re/im, chi_2 re/im).  Generic in the widths and the plan;
-- the q = 9 modules (N9*) instantiate it.  Mirror: _work/proof/gen/nodesu_mirror.py; toy values in NodesUTest.
--
-- Extracts (one box per chain run): a record per output word,
--   recT TW nW c T     : the nW window lanes of T from lane c, and above them (bit TW nW) the folds of the lanes
--                        below c: foldPair TW = (lane sum, first lane moment) as two 128-bit fields;
--   recC w nW c m V    : the same for a character word (decodeB to biased digits first); the low part is split
--                        into the three lane phases (phase: 3w-bit lanes) and folded at 3w bits (6 fields).
-- Group g (window lanes gb .. gb + 2^h - 1 of the extracts, lane L = bin Wb + L, width 96):
--   classWins: spreadW (SWAR, h levels) to 96 bits and classOf (ChainUSpec.inv6 rows): field 6 i + s = 6 g_s of order i + 2;
--   state St: field 6 (k - 1) + s (256 bits) = (A0, A1) = (sum, first absolute moment) of 6 g_s of order k below Wb;
--   checkGroup: for every class the two shortSide words against 6 tl, 6 th (biased lanes of the threshold
--     words: threshold = lane - 2^89);
--   nextState: the state at Wb + delta (window folds at 96 bits).
-- Order 1 has no lanes in the node windows (all its atoms lie below the first window).
namespace Pilot

noncomputable section

namespace NodesU

open Nodes

/-- field i of width wd -/
def fld (wd i X : Nat) : Nat := (X >>> (wd * i)) &&& lowMask wd

/-- n lanes of width w from lane s -/
def cut (w s n V : Nat) : Nat := (V >>> (w * s)) &&& lowMask (w * n)

/-- concatenation of fields of width wd: field i is the i-th entry -/
def catW (wd : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => x + (catW wd xs <<< wd)

/-- phase p (p < 3) of a word with w-bit lanes, as m lanes of width 3 w: lane t holds lane 3 t + p -/
def phase (w p m V : Nat) : Nat := (V >>> (w * p)) &&& (ones (3 * w) m * lowMask w)

/-- fold2 of x at width w as one Nat: (lane sum) + (first lane moment) 2^128 -/
def foldPair (w x : Nat) : Nat :=
  natStrict ((1 <<< w) - 1) fun m =>
  natStrict (Nat.mod x (m * m)) fun r =>
  Nat.mod r m + ((r / m) <<< 128)

/-- every lane of the n-lane word V is below 2^e, and V has no bits above lane n -/
def lanesBelow (w n e V : Nat) : Bool :=
  (V >>> (w * n) == 0) && ((V &&& (ones w n * (lowMask w - lowMask e))) == 0)

/-- lanewise a - b in the ring mod 2^(w n) -/
def subW (w n a b : Nat) : Nat :=
  ((a &&& lowMask (w * n)) + (lowMask (w * n) + 1) - (b &&& lowMask (w * n))) &&& lowMask (w * n)

/-- one level of the SWAR lane repacking (w1 <= w2): 2^(d - k - 1) blocks of 2^(k+1) lanes of w1 bits at stride
    w2 2^(k+1); the upper half of every block moves up by (w2 - w1) 2^k bits (a fixed number of big-Nat ops) -/
def sprStep (w1 w2 d k V : Nat) : Nat :=
  natStrict (ones (w2 * (1 <<< (k + 1))) (1 <<< (d - (k + 1))) * lowMask (w1 * (1 <<< k))) fun M =>
  natStrict (V &&& M) fun lo =>
  lo + ((V - lo) <<< ((w2 - w1) * (1 <<< k)))

/-- the levels k - 1, ..., 0 -/
def sprLev (w1 w2 d : Nat) : Nat → Nat → Nat
  | 0, V => V
  | k + 1, V => sprLev w1 w2 d k (sprStep w1 w2 d k V)

/-- repack the 2^d lanes (width w1, nothing above) of V into lanes of width w2 >= w1: d SWAR levels -/
def spreadW (w1 w2 d V : Nat) : Nat := sprLev w1 w2 d d V

/-! ### Extract records -/

def recT (TW nW c T : Nat) : Nat := cut TW c nW T + (foldPair TW (T &&& lowMask (TW * c)) <<< (TW * nW))

def recC (w nW c m V : Nat) : Nat :=
  natStrict (ChainU.decodeB w m V) fun Vb =>
  natStrict (Vb &&& lowMask (w * c)) fun Vl =>
  natStrict ((c + 2) / 3) fun mp =>
  cut w c nW Vb + (catW 256 [foldPair (3 * w) (phase w 0 mp Vl), foldPair (3 * w) (phase w 1 mp Vl),
    foldPair (3 * w) (phase w 2 mp Vl)] <<< (w * nW))

def recTs (TW nW : Nat) : List Nat → List Nat → List Nat
  | c :: cs, T :: Ts => recT TW nW c T :: recTs TW nW cs Ts
  | _, _ => []

def recCs (w nW : Nat) : List Nat → List Nat → List Nat → List Nat
  | c :: cs, m :: ms, V :: Vs => recC w nW c m V :: recCs w nW cs ms Vs
  | _, _, _ => []

/-- the extract of a T chain: records of the words Ts (window starts cs) -/
def extT (TW nW : Nat) (cs Ts : List Nat) : Nat := catW (TW * nW + 256) (recTs TW nW cs Ts)

/-- the extract of a character chain: records of the words Vs (window starts cs, lengths ms) -/
def extC (w nW : Nat) (cs ms Vs : List Nat) : Nat := catW (w * nW + 768) (recCs w nW cs ms Vs)

/-! ### Class words -/

/-- the scaled class word 6 g_s (inv6 row s; beta = bias of the decoded character digits) -/
def classOf (w n Mn beta s T Z A1 B1 A2 B2 : Nat) : Nat :=
  match s with
  | 0 => classW w n Mn T Z A1 B1 A2 B2 1 0 2 0 0 1 2 0 0 1 0 (3 * beta)
  | 1 => classW w n Mn T Z A1 B1 A2 B2 0 1 1 0 1 0 0 1 2 0 0 (2 * beta)
  | 2 => classW w n Mn T Z A1 B1 A2 B2 1 0 0 1 2 0 0 1 0 1 0 0
  | 3 => classW w n Mn T Z A1 B1 A2 B2 0 1 0 2 1 0 2 0 0 1 beta 0
  | 4 => classW w n Mn T Z A1 B1 A2 B2 1 0 0 1 0 1 0 1 2 0 0 0
  | _ => classW w n Mn T Z A1 B1 A2 B2 0 1 1 0 0 2 0 1 0 1 (4 * beta) 0

/-- the positive part of inv6 row s on scalars (x3, a1, b1, a2, b2 and the bias amount) -/
def rowP (s x3 a1 b1 a2 b2 bi : Nat) : Nat :=
  match s with
  | 0 => x3 + 2 * a1 + 2 * a2
  | 1 => a1 + b1 + 2 * b2
  | 2 => x3 + 2 * b1
  | 3 => b1 + 2 * a2 + bi
  | 4 => x3 + 2 * b2
  | _ => a1 + 4 * bi

/-- the negative part of inv6 row s on scalars -/
def rowN (s x3 a1 b1 a2 b2 bi : Nat) : Nat :=
  match s with
  | 0 => b1 + b2 + 3 * bi
  | 1 => x3 + a2 + 2 * bi
  | 2 => a1 + a2 + b2
  | 3 => x3 + 2 * a1 + b2
  | 4 => a1 + b1 + a2
  | _ => x3 + 2 * b1 + a2 + b2

/-- the six class words of order index i (order i + 2) of a group window (lanes gb .. gb + 2^h - 1) -/
def orderWins (TW w h nW gb Xt Xz Xa Xb i : Nat) : List Nat :=
  natStrict (1 <<< h) fun n =>
  natStrict (spreadW TW 96 h (cut TW gb n (fld (TW * nW + 256) i Xt))) fun T =>
  natStrict (spreadW w 96 h (cut w gb n (fld (w * nW + 768) i Xz))) fun Z =>
  natStrict (spreadW w 96 h (cut w gb n (fld (w * nW + 768) (2 * i) Xa))) fun A1 =>
  natStrict (spreadW w 96 h (cut w gb n (fld (w * nW + 768) (2 * i + 1) Xa))) fun B1 =>
  natStrict (spreadW w 96 h (cut w gb n (fld (w * nW + 768) (2 * i) Xb))) fun A2 =>
  natStrict (spreadW w 96 h (cut w gb n (fld (w * nW + 768) (2 * i + 1) Xb))) fun B2 =>
  natStrict (lowMask (96 * n)) fun Mn =>
  [classOf 96 n Mn (1 <<< (w - 1)) 0 T Z A1 B1 A2 B2, classOf 96 n Mn (1 <<< (w - 1)) 1 T Z A1 B1 A2 B2,
   classOf 96 n Mn (1 <<< (w - 1)) 2 T Z A1 B1 A2 B2, classOf 96 n Mn (1 <<< (w - 1)) 3 T Z A1 B1 A2 B2,
   classOf 96 n Mn (1 <<< (w - 1)) 4 T Z A1 B1 A2 B2, classOf 96 n Mn (1 <<< (w - 1)) 5 T Z A1 B1 A2 B2]

/-- the class-window box of a group: field 6 i + s (width 96 2^h) = class s of order i + 2 -/
def classWins (TW w h nW gb Xt Xz Xa Xb : Nat) : Nat :=
  catW (96 * (1 <<< h))
    (orderWins TW w h nW gb Xt Xz Xa Xb 0 ++ orderWins TW w h nW gb Xt Xz Xa Xb 1 ++
     orderWins TW w h nW gb Xt Xz Xa Xb 2 ++ orderWins TW w h nW gb Xt Xz Xa Xb 3 ++
     orderWins TW w h nW gb Xt Xz Xa Xb 4 ++ orderWins TW w h nW gb Xt Xz Xa Xb 5)

/-! ### State and side constants -/

/-- A0 (j = 0) or A1 (j = 1) of order k (1 .. 7), class s in the state St -/
def stA (St k s j : Nat) : Nat := fld 128 j (fld 256 (6 * (k - 1) + s) St)

/-- the moment j of order k, class s below Wb + dn (dn <= 2), from the state and the first window lanes W -/
def mom (St Wb W k s dn j : Nat) : Nat :=
  stA St k s j + (if 1 ≤ dn then (if j = 0 then 1 else Wb) * fld 96 0 W else 0) +
    (if 2 ≤ dn then (if j = 0 then 1 else Wb + 1) * fld 96 1 W else 0)

/-- lower side constant, positive part (PagesRows.Klo with rowSum = 3 M1 + e M0); W1 .. W7 the windows -/
def kpLo (St Wb s W1 W3 W5 W7 : Nat) : Nat :=
  2520 * mom St Wb W1 1 s 0 1 + 840 * mom St Wb W3 3 s 0 1 + 504 * mom St Wb W5 5 s 0 1 + 360 * mom St Wb W7 7 s 0 1

def knLo (St Wb s W2 W3 W4 W5 W6 W7 : Nat) : Nat :=
  1260 * mom St Wb W2 2 s 1 1 + 1260 * mom St Wb W2 2 s 1 0 + 560 * mom St Wb W3 3 s 0 0 +
  630 * mom St Wb W4 4 s 1 1 + 1260 * mom St Wb W4 4 s 1 0 + 336 * mom St Wb W5 5 s 0 0 +
  420 * mom St Wb W6 6 s 2 1 + 1260 * mom St Wb W6 6 s 2 0 + 360 * mom St Wb W7 7 s 0 0

/-- upper side constant, positive part (PagesRows.Khi) -/
def kpHi (St Wb s W1 W2 W3 W4 W5 W6 W7 : Nat) : Nat :=
  2520 * mom St Wb W1 1 s 1 1 + 2520 * mom St Wb W1 1 s 1 0 + 420 * mom St Wb W2 2 s 0 0 +
  840 * mom St Wb W3 3 s 1 1 + 1680 * mom St Wb W3 3 s 1 0 + 420 * mom St Wb W4 4 s 0 0 +
  504 * mom St Wb W5 5 s 1 1 + 1512 * mom St Wb W5 5 s 1 0 + 420 * mom St Wb W6 6 s 0 0 +
  360 * mom St Wb W7 7 s 2 1 + 1440 * mom St Wb W7 7 s 2 0

def knHi (St Wb s W2 W4 W6 : Nat) : Nat :=
  1260 * mom St Wb W2 2 s 0 1 + 630 * mom St Wb W4 4 s 0 1 + 420 * mom St Wb W6 6 s 0 1

/-! ### The group check -/

/-- class s of a group: both sides of the short functional (6 g_s windows) against 6 tl and 6 th on the
    n - 5 node lanes; the side constants below 2^92.  The threshold lanes are biased (lane = threshold + 2^89, the
    thresholds are negative): Tl, Th = 6 lane - 6 2^89 lanewise in the ring -/
def classOK (h Wb St cw tlW thW s : Nat) : Bool :=
  natStrict (1 <<< h) fun n =>
  natStrict (fld (96 * n) s cw) fun W2 =>
  natStrict (fld (96 * n) (6 + s) cw) fun W3 =>
  natStrict (fld (96 * n) (12 + s) cw) fun W4 =>
  natStrict (fld (96 * n) (18 + s) cw) fun W5 =>
  natStrict (fld (96 * n) (24 + s) cw) fun W6 =>
  natStrict (fld (96 * n) (30 + s) cw) fun W7 =>
  natStrict (kpLo St Wb s 0 W3 W5 W7) fun kpl =>
  natStrict (knLo St Wb s W2 W3 W4 W5 W6 W7) fun knl =>
  natStrict (kpHi St Wb s 0 W2 W3 W4 W5 W6 W7) fun kph =>
  natStrict (knHi St Wb s W2 W4 W6) fun knh =>
  natStrict (shortSide 96 n h (1 <<< 95) Wb kpl knl termsLo [0, W2, W3, W4, W5, W6, W7]) fun Slo =>
  natStrict (shortSide 96 n h (1 <<< 95) Wb kph knh termsHi [0, W2, W3, W4, W5, W6, W7]) fun Shi =>
  natStrict (ones 96 (n - 5) * (6 * (1 <<< 89))) fun Bz =>
  natStrict (subW 96 (n - 5) (6 * tlW) Bz) fun Tl =>
  natStrict (subW 96 (n - 5) (6 * thW) Bz) fun Th =>
  Nat.blt kpl (1 <<< 92) && Nat.blt knl (1 <<< 92) && Nat.blt kph (1 <<< 92) && Nat.blt knh (1 <<< 92) &&
  lanesNonneg 96 (n - 5) (subW 96 (n - 5) Slo Tl) &&
  lanesNonneg 96 (n - 5) (subW 96 (n - 5) Th Shi)

/-- the group check: threshold lanes below 2^90 and every class -/
def checkGroup (h Wb St cw tlW thW : Nat) : Bool :=
  lanesBelow 96 ((1 <<< h) - 5) 90 tlW && lanesBelow 96 ((1 <<< h) - 5) 90 thW &&
  classOK h Wb St cw tlW thW 0 && classOK h Wb St cw tlW thW 1 && classOK h Wb St cw tlW thW 2 &&
  classOK h Wb St cw tlW thW 3 && classOK h Wb St cw tlW thW 4 && classOK h Wb St cw tlW thW 5

/-! ### State transport -/

/-- field i (= 6 (k - 1) + s) of the state at Wb + delta: order 1 unchanged, orders 2 .. 7 plus the window
    folds of their first delta lanes -/
def stNext (h Wb dl St cw i : Nat) : Nat :=
  if i < 6 then fld 256 i St
  else if i < 42 then
    natStrict (foldPair 96 (fld (96 * (1 <<< h)) (i - 6) cw &&& lowMask (96 * dl))) fun f =>
    natStrict (fld 128 0 f) fun s0 =>
    (fld 128 0 (fld 256 i St) + s0) + ((fld 128 1 (fld 256 i St) + Wb * s0 + fld 128 1 f) <<< 128)
  else 0

def nextState (h Wb dl St cw : Nat) : Nat := packTree 256 (stNext h Wb dl St cw) 6 0

/-! ### The starting state from the extract folds -/

/-- the state field of order k, class s from the T folds (f0, fL) and the five character fold records
    (phase folds of the biased digits), c low lanes, base bin bs, character bias beta -/
def stField (c bs beta fT fZ fA1 fB1 fA2 fB2 s : Nat) : Nat :=
  natStrict (fld 128 0 fT) fun t0 =>
  natStrict (fld 128 1 fT) fun tL =>
  let m0 := fun (f : Nat) => fld 128 0 (fld 256 0 f) + fld 128 0 (fld 256 1 f) + fld 128 0 (fld 256 2 f)
  let mL := fun (f : Nat) => 3 * (fld 128 1 (fld 256 0 f) + fld 128 1 (fld 256 1 f) + fld 128 1 (fld 256 2 f)) +
    fld 128 0 (fld 256 1 f) + 2 * fld 128 0 (fld 256 2 f)
  natStrict (t0 + rowP s (m0 fZ) (m0 fA1) (m0 fB1) (m0 fA2) (m0 fB2) (beta * c) -
    rowN s (m0 fZ) (m0 fA1) (m0 fB1) (m0 fA2) (m0 fB2) (beta * c)) fun a0 =>
  natStrict (tL + rowP s (mL fZ) (mL fA1) (mL fB1) (mL fA2) (mL fB2) (beta * (c * (c - 1) / 2)) -
    rowN s (mL fZ) (mL fA1) (mL fB1) (mL fA2) (mL fB2) (beta * (c * (c - 1) / 2))) fun aL =>
  a0 + ((bs * a0 + aL) <<< 128)

end NodesU

end

end Pilot

-- ======== NodesP ========
-- Pilot engine NodesP (agent D1, O3 generalization; S45_DESIGN.md 7.2 P design): the node-stage extract records
-- and class words of the P design (q = 95 template: chains G, T, Rpm, Rmp, Rmm in P95GR and the Gaussian chains
-- Cp, Cm in P95Cp / P95Cm, Check95).  Definitions only (stubs for L2's chain-once extract boxes); mirror and
-- proofs follow the U design (NodesU) once the q = 95 node plan is fixed.
--
-- A data-slot output word X (one chain output of one order): m lanes of lb = 2 hs w bits, slot b < hs at bit
-- lb l + (hs + b) w, digit d_b(l) in [0, 2^w): unsigned for G, biased (value + 2^(w-1)) for the R and C outputs
-- (the generator biases the two's complement level-2 C outputs first, (V + ms) AND mh as in the biased folds).
namespace Pilot

noncomputable section

namespace NodesP

open Nodes NodesU

/-- slot plane b of a data-slot word: lane l (lb bits) holds d_b(l) -/
def plane (lb hs w m b X : Nat) : Nat := (X >>> ((hs + b) * w)) &&& (ones lb m * lowMask w)

/-- one level of the SWAR lane compaction (w2 <= w1, digits below 2^w2): 2^(d - k - 1) blocks of 2^(k+1) lanes at
    stride w1 2^(k+1), whose lower half is already compact (w2 bits per lane); the upper half moves down by
    (w1 - w2) 2^k bits -/
def cmpStep (w1 w2 d k V : Nat) : Nat :=
  natStrict (ones (w1 * (1 <<< (k + 1))) (1 <<< (d - (k + 1))) * lowMask (w1 * (1 <<< k))) fun M =>
  natStrict (V &&& M) fun lo =>
  lo + ((V - lo) >>> ((w1 - w2) * (1 <<< k)))

/-- the levels 0, ..., j - 1 -/
def cmpLev (w1 w2 d : Nat) : Nat → Nat → Nat
  | 0, V => V
  | j + 1, V => cmpStep w1 w2 d j (cmpLev w1 w2 d j V)

/-- repack the 2^d lanes (width w1, digits below 2^w2, nothing above) of V into lanes of width w2 <= w1 -/
def compW (w1 w2 d V : Nat) : Nat := cmpLev w1 w2 d d V

/-- the record of one slot plane P: the window (lanes c .. c + 2^d - 1 repacked to w-bit lanes; lanes at and above
    m read 0), and above it (from bit w 2^d) the folds of the lanes below c: foldPair lb = (sum, first lane
    moment) as two 128-bit fields -/
def recPlane (lb w d c P : Nat) : Nat :=
  compW lb w d (cut lb c (1 <<< d) P) + (foldPair lb (P &&& lowMask (lb * c)) <<< (w * (1 <<< d)))

/-- the record of one output word: hs plane records (slot b = field b) of width w 2^d + 256 -/
def recP (lb hs w d c m X : Nat) : Nat :=
  catW (w * (1 <<< d) + 256) ((List.range hs).map fun b => recPlane lb w d c (plane lb hs w m b X))

def recPs (lb hs w d : Nat) : List Nat → List Nat → List Nat → List Nat
  | c :: cs, m :: ms, X :: Xs => recP lb hs w d c m X :: recPs lb hs w d cs ms Xs
  | _, _, _ => []

/-- the extract of one chain: the records of its output words Xs (window starts cs, lengths ms), field i = word i
    of the output list -/
def extP (lb hs w d : Nat) (cs ms Xs : List Nat) : Nat :=
  catW (hs * (w * (1 <<< d) + 256)) (recPs lb hs w d cs ms Xs)

/-- signed sum of words in the ring Z/(Mn + 1): terms (p, q, X) contribute (p - q) X -/
def combW (Mn : Nat) : List (Nat × Nat × Nat) → Nat
  | [] => 0
  | (p, q, X) :: r => (smulZ Mn p q X + combW Mn r) &&& Mn

/-- pluggable class word: T + sum of (p - q) X + (bp - bq) on every lane (w-bit lanes, n lanes) -/
def classWP (w n Mn T bp bq : Nat) (terms : List (Nat × Nat × Nat)) : Nat :=
  (T + combW Mn terms + smulZ Mn bp bq (ones w n)) &&& Mn

/-- one signed term: coefficient a with sign neg -/
def sgT (neg : Bool) (a X : Nat) : Nat × Nat × Nat := if neg then (0, a, X) else (a, 0, X)

/-- q = 95, class (e, t) (residue 56^e 2^t mod 95, slot b = t mod 9, u = t mod 4): 8 cnt(e, t) from the slot-b
    windows of G (unsigned) and Rpm, Rmp, Rmm, Cp re / im, Cm re / im (biased, bias beta), ENGINE_SEMANTICS 7:
    8 cnt = G + (-1)^u Rpm + 2 s_u(Cp) + (-1)^e (Rmp + (-1)^u Rmm + 2 s_u(Cm)), s_0 = re, s_1 = im, s_2 = -re,
    s_3 = -im; the bias of the five signed words is removed by the lane constant -/
def class95 (w n Mn beta e t G Rpm Rmp Rmm Cpr Cpi Cmr Cmi : Nat) : Nat :=
  let u := Nat.mod t 4
  let od := Nat.mod u 2 == 1
  let hi := Nat.ble 2 u
  let eo := e == 1
  let ts := [sgT od 1 Rpm, sgT hi 2 (if od then Cpi else Cpr), sgT eo 1 Rmp, sgT (eo != od) 1 Rmm,
    sgT (eo != hi) 2 (if od then Cmi else Cmr)]
  let pos := ts.foldl (fun s x => s + x.1) 0
  let neg := ts.foldl (fun s x => s + x.2.1) 0
  classWP w n Mn G (neg * beta) (pos * beta) ts

end NodesP

end

end Pilot

-- ======== NodesL ========
-- Pilot engine NodesL (agent D1, round 13; S45_DESIGN 7.3, CHECK_SHAPE 8.4): the generic class-word stage of the
-- node engine for every modulus (U and P designs).
--   Tab: the shared class table of one modulus (one generator-emitted value per modulus, read by D1 (O3q) and
--     D2 (lane proofs)): scale N, J components, per class x its residue, slot, component values ch[x][j] and dual
--     coefficients k[x][j]; per component its bias flag (0 unsigned: T, G; 1 biased by 2^(w-1)).
--   orthB: the fiber orthogonality of the table, sum over j < J of k[x0][j] ch[x][j] = N [x = x0] for every pair
--     of classes with equal slots (row by row, decided once per modulus).
--   classJ: the class word of class x from the component window words Ds (96-bit lanes): the J-term linear form
--     with coefficient pairs (k.toNat, (-k).toNat) and the lane constant of the biases; every lane is N cnt >= 0.
-- Mirror: _work/proof/gen/nodesl_mirror.py; toy values in NodesLTest.
namespace Pilot

noncomputable section

namespace NodesL

open NodesU

/-- the shared class table of one modulus -/
structure Tab where
  N : Nat
  J : Nat
  res : List Nat
  sl : List Nat
  bias : List Nat
  ch : List (List Int)
  k : List (List Int)

/-- the number of classes -/
def Tab.nc (t : Tab) : Nat := t.res.length

/-- the slot of class x -/
def Tab.slA (t : Tab) (x : Nat) : Nat := t.sl.getD x 0

/-- the value of component j at class x -/
def Tab.chA (t : Tab) (j x : Nat) : Int := (t.ch.getD x []).getD j 0

/-- the dual coefficient of component j for class x -/
def Tab.kA (t : Tab) (j x : Nat) : Int := (t.k.getD x []).getD j 0

/-- the bias flag of component j -/
def Tab.biasA (t : Tab) (j : Nat) : Nat := t.bias.getD j 0

/-- the sum of f j over j < n -/
def natSum : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => natSum n f + f n

/-- p i for every i < n -/
def allBelow : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n + 1, p => allBelow n p && p n

/-- the dot product of two rows -/
def dotL : List Int → List Int → Int
  | a :: as, b :: bs => a * b + dotL as bs
  | _, _ => 0

/-- the fiber orthogonality of the table (with the list shapes) -/
def Tab.orthB (t : Tab) : Bool :=
  (t.sl.length == t.nc) && (t.ch.length == t.nc) && (t.k.length == t.nc) && (t.bias.length == t.J) &&
  allBelow t.nc (fun x => ((t.ch.getD x []).length == t.J) && ((t.k.getD x []).length == t.J)) &&
  allBelow t.nc (fun x0 => allBelow t.nc (fun x =>
    (t.slA x != t.slA x0) || (dotL (t.k.getD x0 []) (t.ch.getD x []) == (if x = x0 then (t.N : Int) else 0))))

/-- the class word of class x (n lanes of 96 bits) from the component window words Ds; beta = 2^(w-1) -/
def classJ (n beta : Nat) (t : Tab) (x : Nat) (Ds : List Nat) : Nat :=
  natStrict (natSum t.J (fun j => (t.kA j x).toNat * Ds.getD j 0) +
    ones 96 n * natSum t.J (fun j => (-(t.kA j x)).toNat * (t.biasA j * beta))) fun P =>
  P - (natSum t.J (fun j => (-(t.kA j x)).toNat * Ds.getD j 0) +
    ones 96 n * natSum t.J (fun j => (t.kA j x).toNat * (t.biasA j * beta)))

/-! ### Group stage: slices of six classes in the NodesU layout (checkGroup, nextState unchanged) -/

/-- the 2^d fields of width wd of X, passed to k as one list (binary split, every part evaluated once) -/
def unpack {α : Type} (wd : Nat) : Nat → Nat → (List Nat → α) → α
  | 0, X, k => natStrict (X &&& lowMask wd) fun v => k [v]
  | d + 1, X, k =>
    natStrict (X &&& lowMask (wd * (1 <<< d))) fun lo =>
    natStrict (X >>> (wd * (1 <<< d))) fun hi =>
    unpack wd d lo fun L1 => unpack wd d hi fun L2 => k (L1 ++ L2)

/-- the group window (2^h lanes of 96 bits from lane gb) of one component src = (kind, X, e): field e of the
    extract X, a T record (kind 0, TW-bit lanes) or a character record (w-bit lanes).  NodesU.cut is written
    out: inside namespace Pilot a bare cut is Pilot.cut (argument order w n s x) -/
def compWin (TW w h nW gb : Nat) (src : Nat × Nat × Nat) : Nat :=
  natStrict (1 <<< h) fun n =>
  if src.1 = 0 then spreadW TW 96 h (NodesU.cut TW gb n (fld (TW * nW + 256) src.2.2 src.2.1))
  else spreadW w 96 h (NodesU.cut w gb n (fld (w * nW + 768) src.2.2 src.2.1))

/-- the component windows of one order in a group (field j = component j) -/
def compWins (TW w h nW gb : Nat) (srcs : List (Nat × Nat × Nat)) : Nat :=
  catW (96 * (1 <<< h)) (srcs.map (compWin TW w h nW gb))

/-- the scaled class word 6 cnt of class x (classJ = N cnt lanewise; exact division) -/
def clsW (n beta : Nat) (t : Tab) (x : Nat) (Ds : List Nat) : Nat := 6 * (classJ n beta t x Ds / t.N)

/-- six rows of six entries: entry 6 i + s is F i s -/
def rows6 (F : Nat → Nat → Nat) : List Nat :=
  [F 0 0, F 0 1, F 0 2, F 0 3, F 0 4, F 0 5] ++ [F 1 0, F 1 1, F 1 2, F 1 3, F 1 4, F 1 5] ++
  [F 2 0, F 2 1, F 2 2, F 2 3, F 2 4, F 2 5] ++ [F 3 0, F 3 1, F 3 2, F 3 3, F 3 4, F 3 5] ++
  [F 4 0, F 4 1, F 4 2, F 4 3, F 4 4, F 4 5] ++ [F 5 0, F 5 1, F 5 2, F 5 3, F 5 4, F 5 5]

/-- the class windows of a slice of six classes xs (NodesU.classWins layout: field 6 i + s = 6 cnt of class xs[s],
    order i + 2) from the component-window boxes W2 .. W7 (2^d fields each) -/
def classSlice (h d beta : Nat) (t : Tab) (xs : List Nat) (W2 W3 W4 W5 W6 W7 : Nat) : Nat :=
  natStrict (1 <<< h) fun n =>
  unpack (96 * n) d W2 fun D2 => unpack (96 * n) d W3 fun D3 => unpack (96 * n) d W4 fun D4 =>
  unpack (96 * n) d W5 fun D5 => unpack (96 * n) d W6 fun D6 => unpack (96 * n) d W7 fun D7 =>
  catW (96 * n) (rows6 (fun i s => clsW n beta t (xs.getD s 0) ([D2, D3, D4, D5, D6, D7].getD i [])))

/-- (sum, first moment) of the low lanes of a T record (r = the record above its window part) -/
def foldT (r : Nat) : Nat × Nat := (fld 128 0 r, fld 128 1 r)

/-- the same for a character record (three phase folds of the biased digits) -/
def foldC (r : Nat) : Nat × Nat :=
  (fld 128 0 (fld 256 0 r) + fld 128 0 (fld 256 1 r) + fld 128 0 (fld 256 2 r),
   3 * (fld 128 1 (fld 256 0 r) + fld 128 1 (fld 256 1 r) + fld 128 1 (fld 256 2 r)) + fld 128 0 (fld 256 1 r) +
     2 * fld 128 0 (fld 256 2 r))

/-- the low folds of the components srcs of one order (window lanes nW; nW = 0 for order 1) -/
def foldsOf (TW w nW : Nat) (srcs : List (Nat × Nat × Nat)) : List (Nat × Nat) :=
  srcs.map fun src => if src.1 = 0 then foldT (fld (TW * nW + 256) src.2.2 src.2.1 >>> (TW * nW))
    else foldC (fld (w * nW + 768) src.2.2 src.2.1 >>> (w * nW))

/-- the start field A0 + A1 2^128 (A of 6 cnt) of class x for an order with c low lanes from base bs, from the
    component folds fs by the table row (N cnt, exact division) -/
def stFieldL (c bs beta : Nat) (t : Tab) (x : Nat) (fs : List (Nat × Nat)) : Nat :=
  natStrict ((natSum t.J (fun j => (t.kA j x).toNat * (fs.getD j (0, 0)).1) +
      c * natSum t.J (fun j => (-(t.kA j x)).toNat * (t.biasA j * beta))) -
    (natSum t.J (fun j => (-(t.kA j x)).toNat * (fs.getD j (0, 0)).1) +
      c * natSum t.J (fun j => (t.kA j x).toNat * (t.biasA j * beta)))) fun a0N =>
  natStrict ((natSum t.J (fun j => (t.kA j x).toNat * (fs.getD j (0, 0)).2) +
      c * (c - 1) / 2 * natSum t.J (fun j => (-(t.kA j x)).toNat * (t.biasA j * beta))) -
    (natSum t.J (fun j => (-(t.kA j x)).toNat * (fs.getD j (0, 0)).2) +
      c * (c - 1) / 2 * natSum t.J (fun j => (t.kA j x).toNat * (t.biasA j * beta)))) fun aLN =>
  natStrict (6 * (a0N / t.N)) fun a0 =>
  a0 + ((bs * a0 + 6 * (aLN / t.N)) <<< 128)

/-- the start state of a slice (NodesU state layout, field 6 (k - 1) + s): order k with c = cs[k-1] low lanes from
    base bss[k-1] and component folds folds[k-1] -/
def st0L (beta : Nat) (t : Tab) (xs cs bss : List Nat) (folds : List (List (Nat × Nat))) : Nat :=
  packTree 256 (fun i => if i < 42 then stFieldL (cs.getD (i / 6) 0) (bss.getD (i / 6) 0) beta t
    (xs.getD (Nat.mod i 6) 0) (folds.getD (i / 6) []) else 0) 6 0

end NodesL

end

end Pilot

-- ======== LinTMk ========
-- The family tables and the class-table builder of the shared per-modulus tables (agent D1; S45_DESIGN 7.3,
-- CHECK_SHAPE 8.4; generated by _work/proof/gen/gen_lintab.py).  coordRows n: the coordinates of zeta_n^e in the
-- family basis (n <= 2: [1] / [-1]; n = 3, 6: (1, om); n = 4: (1, i); else the power basis mod Phi_n), row e < n;
-- trRow n: the traces Tr(zeta_n^m), m < n; mkTab: the table of words (n, bias, exponent per class).
namespace Pilot.LinT

open Pilot Pilot.NodesL

/-- the concatenation of the images -/
def catMap {α β : Type} (f : α → List β) : List α → List β
  | [] => []
  | a :: as => f a ++ catMap f as

/-- the coordinates of zeta_n^e (row e) in the family basis -/
def coordRows (n : Nat) : List (List Int) :=
  match n with
  | 1 => [([1] : List Int)]
  | 2 => [([1] : List Int), ([-1] : List Int)]
  | 3 => [([1, 0] : List Int), ([0, 1] : List Int), ([-1, -1] : List Int)]
  | 4 => [([1, 0] : List Int), ([0, 1] : List Int), ([-1, 0] : List Int), ([0, -1] : List Int)]
  | 5 => [([1, 0, 0, 0] : List Int), ([0, 1, 0, 0] : List Int), ([0, 0, 1, 0] : List Int), ([0, 0, 0, 1] : List Int), ([-1, -1, -1, -1] : List Int)]
  | 6 => [([1, 0] : List Int), ([1, 1] : List Int), ([0, 1] : List Int), ([-1, 0] : List Int), ([-1, -1] : List Int), ([0, -1] : List Int)]
  | 9 => [([1, 0, 0, 0, 0, 0] : List Int), ([0, 1, 0, 0, 0, 0] : List Int), ([0, 0, 1, 0, 0, 0] : List Int), ([0, 0, 0, 1, 0, 0] : List Int), ([0, 0, 0, 0, 1, 0] : List Int), ([0, 0, 0, 0, 0, 1] : List Int), ([-1, 0, 0, -1, 0, 0] : List Int), ([0, -1, 0, 0, -1, 0] : List Int), ([0, 0, -1, 0, 0, -1] : List Int)]
  | 10 => [([1, 0, 0, 0] : List Int), ([0, 1, 0, 0] : List Int), ([0, 0, 1, 0] : List Int), ([0, 0, 0, 1] : List Int), ([-1, 1, -1, 1] : List Int), ([-1, 0, 0, 0] : List Int), ([0, -1, 0, 0] : List Int), ([0, 0, -1, 0] : List Int), ([0, 0, 0, -1] : List Int), ([1, -1, 1, -1] : List Int)]
  | 12 => [([1, 0, 0, 0] : List Int), ([0, 1, 0, 0] : List Int), ([0, 0, 1, 0] : List Int), ([0, 0, 0, 1] : List Int), ([-1, 0, 1, 0] : List Int), ([0, -1, 0, 1] : List Int), ([-1, 0, 0, 0] : List Int), ([0, -1, 0, 0] : List Int), ([0, 0, -1, 0] : List Int), ([0, 0, 0, -1] : List Int), ([1, 0, -1, 0] : List Int), ([0, 1, 0, -1] : List Int)]
  | 18 => [([1, 0, 0, 0, 0, 0] : List Int), ([0, 1, 0, 0, 0, 0] : List Int), ([0, 0, 1, 0, 0, 0] : List Int), ([0, 0, 0, 1, 0, 0] : List Int), ([0, 0, 0, 0, 1, 0] : List Int), ([0, 0, 0, 0, 0, 1] : List Int), ([-1, 0, 0, 1, 0, 0] : List Int), ([0, -1, 0, 0, 1, 0] : List Int), ([0, 0, -1, 0, 0, 1] : List Int), ([-1, 0, 0, 0, 0, 0] : List Int), ([0, -1, 0, 0, 0, 0] : List Int), ([0, 0, -1, 0, 0, 0] : List Int), ([0, 0, 0, -1, 0, 0] : List Int), ([0, 0, 0, 0, -1, 0] : List Int), ([0, 0, 0, 0, 0, -1] : List Int), ([1, 0, 0, -1, 0, 0] : List Int), ([0, 1, 0, 0, -1, 0] : List Int), ([0, 0, 1, 0, 0, -1] : List Int)]
  | 20 => [([1, 0, 0, 0, 0, 0, 0, 0] : List Int), ([0, 1, 0, 0, 0, 0, 0, 0] : List Int), ([0, 0, 1, 0, 0, 0, 0, 0] : List Int), ([0, 0, 0, 1, 0, 0, 0, 0] : List Int), ([0, 0, 0, 0, 1, 0, 0, 0] : List Int), ([0, 0, 0, 0, 0, 1, 0, 0] : List Int), ([0, 0, 0, 0, 0, 0, 1, 0] : List Int), ([0, 0, 0, 0, 0, 0, 0, 1] : List Int), ([-1, 0, 1, 0, -1, 0, 1, 0] : List Int), ([0, -1, 0, 1, 0, -1, 0, 1] : List Int), ([-1, 0, 0, 0, 0, 0, 0, 0] : List Int), ([0, -1, 0, 0, 0, 0, 0, 0] : List Int), ([0, 0, -1, 0, 0, 0, 0, 0] : List Int), ([0, 0, 0, -1, 0, 0, 0, 0] : List Int), ([0, 0, 0, 0, -1, 0, 0, 0] : List Int), ([0, 0, 0, 0, 0, -1, 0, 0] : List Int), ([0, 0, 0, 0, 0, 0, -1, 0] : List Int), ([0, 0, 0, 0, 0, 0, 0, -1] : List Int), ([1, 0, -1, 0, 1, 0, -1, 0] : List Int), ([0, 1, 0, -1, 0, 1, 0, -1] : List Int)]
  | _ => []

/-- the traces Tr(zeta_n^m), m < n -/
def trRow (n : Nat) : List Int :=
  match n with
  | 1 => ([1] : List Int)
  | 2 => ([1, -1] : List Int)
  | 3 => ([2, -1, -1] : List Int)
  | 4 => ([2, 0, -2, 0] : List Int)
  | 5 => ([4, -1, -1, -1, -1] : List Int)
  | 6 => ([2, 1, -1, -2, -1, 1] : List Int)
  | 9 => ([6, 0, 0, -3, 0, 0, -3, 0, 0] : List Int)
  | 10 => ([4, 1, -1, 1, -1, -4, -1, 1, -1, 1] : List Int)
  | 12 => ([4, 0, 2, 0, -2, 0, -4, 0, -2, 0, 2, 0] : List Int)
  | 18 => ([6, 0, 0, 3, 0, 0, -3, 0, 0, -6, 0, 0, -3, 0, 0, 3, 0, 0] : List Int)
  | 20 => ([8, 0, 2, 0, -2, 0, 2, 0, -2, 0, -8, 0, -2, 0, 2, 0, -2, 0, 2, 0] : List Int)
  | _ => []

/-- the number of coordinates of the family n -/
def rk (n : Nat) : Nat := ((coordRows n).getD 0 []).length

/-- the basis exponent of coordinate i (Eisenstein: 1, om = zeta_n^(n/3); otherwise zeta_n^i) -/
def bexp (n i : Nat) : Nat := if n = 3 ∨ n = 6 then (if i = 0 then 0 else n / 3) else i

/-- coordinate i of zeta_n^e -/
def chOf (n e i : Nat) : Int := ((coordRows n).getD (Nat.mod e n) []).getD i 0

/-- the dual coefficient of coordinate i at exponent e: Tr(zeta_n^(b_i - e)) -/
def kOf (n e i : Nat) : Int := (trRow n).getD (Nat.mod (bexp n i + n - Nat.mod e n) n) 0

/-- the class table of the words ws = (n, bias, exponent per class) -/
def mkTab (N : Nat) (res sl : List Nat) (ws : List (Nat × Nat × List Nat)) : Tab :=
  { N := N
    J := (catMap (fun w => List.replicate (rk w.1) w.2.1) ws).length
    res := res
    sl := sl
    bias := catMap (fun w => List.replicate (rk w.1) w.2.1) ws
    ch := (List.range res.length).map fun x =>
      catMap (fun w => (List.range (rk w.1)).map fun i => chOf w.1 (w.2.2.getD x 0) i) ws
    k := (List.range res.length).map fun x =>
      catMap (fun w => (List.range (rk w.1)).map fun i => kOf w.1 (w.2.2.getD x 0) i) ws }

/-! ### The fiber orthogonality by Kronecker products (orthK; proof side PagesL1b.orth_ofK) -/

/-- the part p of an integer: p = 0 gives v.toNat, otherwise (-v).toNat -/
def part (p : Nat) (v : Int) : Nat := if p = 0 then v.toNat else (-v).toNat

/-- concatenation in reverse order: entry j of the list sits in field (length - 1 - j) -/
def catWR (wd : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => catWR wd xs + (x <<< (wd * xs.length))

/-- the dual-coefficient rows of part p: field x0 (32 J bits) holds row x0 forward in 32-bit lanes -/
def matK (t : Tab) (p : Nat) : Nat :=
  NodesU.catW (32 * t.J) ((List.range t.nc).map fun x0 => NodesU.catW 32 ((t.k.getD x0 []).map (part p)))

/-- the component rows of part p: field x holds row x reversed in 32-bit lanes -/
def matC (t : Tab) (p : Nat) : Nat :=
  NodesU.catW (32 * t.J) ((List.range t.nc).map fun x => catWR 32 ((t.ch.getD x []).map (part p)))

/-- lane J - 1 of the product of a forward row and a reversed row: the dot product of the rows -/
def dotW (J a c : Nat) : Nat := NodesU.fld 32 (J - 1) (a * c)

/-- the fiber orthogonality of the table (the statement of Tab.orthB) with one big product per pair and part
    pair: rows of length J (1 <= J <= 256), parts below 256, and for classes with equal slots
    sum (k+ ch+ + k- ch-) = N [x = x0] + sum (k+ ch- + k- ch+) -/
def orthK (t : Tab) : Bool :=
  Nat.ble 1 t.J && Nat.ble t.J 256 &&
  allBelow t.nc (fun x => ((t.ch.getD x []).length == t.J) && ((t.k.getD x []).length == t.J)) &&
  allBelow t.nc (fun x => allBelow t.J (fun j => Nat.blt (part 0 (t.kA j x)) 256 &&
    Nat.blt (part 1 (t.kA j x)) 256 && Nat.blt (part 0 (t.chA j x)) 256 && Nat.blt (part 1 (t.chA j x)) 256)) &&
  natStrict (matK t 0) fun K0 => natStrict (matK t 1) fun K1 =>
  natStrict (matC t 0) fun C0 => natStrict (matC t 1) fun C1 =>
  allBelow t.nc fun x0 =>
    natStrict (NodesU.fld (32 * t.J) x0 K0) fun a0 => natStrict (NodesU.fld (32 * t.J) x0 K1) fun a1 =>
    allBelow t.nc fun x => (t.slA x != t.slA x0) ||
      (natStrict (NodesU.fld (32 * t.J) x C0) fun c0 => natStrict (NodesU.fld (32 * t.J) x C1) fun c1 =>
        dotW t.J a0 c0 + dotW t.J a1 c1 == (if x = x0 then t.N else 0) + dotW t.J a0 c1 + dotW t.J a1 c0)

end Pilot.LinT

-- ======== SegP ========
-- Store-box S1 segment records for the P design (padded chain words) and the U design other than q = 9 (agent L2,
-- round 12, v2).  One box per batch stores one Nat.  Semantics: _work/leanL/ENGINE_SEMANTICS.md section 16.
-- P design.  A coordinate of a P word (G, a real R word, Re or Im of a complex word) is, per data slot b, a signed
-- sum of classes.  A part is a list of entries (a, b, neg): class with Hist2 residue row a (residue (2a + 1) mod q),
-- data slot b, sign; a signed part is stored biased: digit = POS - NEG + 2^(fs - 1) (bia = 1), an unsigned part
-- (G) as POS (bia = 0).  Chain layout of a part word (lane width L = 2 hs w, data slots hs .. 2 hs - 1): coarse lane
-- l = fine bins 3 (a0 + l) + r, the phase r digit of slot b at bit (hs + b) w + fs r (3 fs <= w).  The record
-- stores only the data halves: lanes of hs w bits, slot b at b w + fs r.
-- Record of a batch of n = 2^h bins (first bin j0, rho = (j0 - 3 a0) mod 3, nl h lanes per part slice): part X
-- (data halves) at bit nl h * (sum of hs w of the parts before X), lane k = coarse lane (j0 - 3 a0) / 3 + k; then
-- the T slice (class total of bin i as an ft-bit field at ft i, fine-linear, TW = 3 ft); then the sentinel bit.
-- The bias sits on the real bins only (i < n - 1).  The value is 0 unless every check holds: Hist3.batchR flags,
-- Hist3.pre, 3 a0 <= j0, and every count below 64 (a part has at most 4 classes per slot and sign at fs = 9,
-- 8 unsigned, so digits stay in [0, 2^fs); the generator splits parts otherwise).
-- v2.1 (after the q = 95 timing probe): the part entries are literal lists (Cfg), so the row index of an entry is a
-- numeral and the kernel cache shares rowP / tri / spread of a class between all parts and the T slice (the packed
-- 12-bit entries of v2 gave a different row term in every part: 2.4x compile, 3x record replay).  Values unchanged.
-- Mirror: _work/leanL/pdesign.py, checked by prun.py seg against brute-force atom counts on every bin.
namespace Pilot

noncomputable section

/-- one stored segment together with its plan entry, as the box states it (D3 generator interface, round 13) -/
abbrev SegBox (sg : Nat → Nat → Nat → Nat → Nat) : Type :=
  (h : Nat) × (hu : Nat) × (cmin : Nat) × (j0 : Nat) × {v : Nat // v = sg h hu cmin j0}

/-- one step of the linear flags proof of a segment list (D3 generator interface B'): Bool.and_eq_true_iff.mpr -/
theorem okc {a b : Bool} (h1 : a = true) (h2 : b = true) : (a && b) = true := Bool.and_eq_true_iff.mpr ⟨h1, h2⟩

namespace SegP

open Swar Hist3

/-- lanes per part slice of a batch of 2^h bins (first bin at phase rho <= 2) -/
def nl (h : Nat) : Nat := ((1 <<< h) + 4) / 3

/-- selection block t of the batch output (rows of n bits, row block 128) -/
def blk (h t Y : Nat) : Nat := (Y >>> (t * 128 * (1 <<< h))) &&& lowMask (128 * (1 <<< h))

/-- the n bytes of residue row a in bin order (= Seg9.rowB 128, read through the 8 selection blocks) -/
def rowP (h a Y : Nat) : Nat :=
  let n := 1 <<< h
  let seg := fun (t : Nat) => ((blk h t Y >>> (a * n)) &&& lowMask n) <<< (t * n)
  seg 0 + seg 1 + seg 2 + seg 3 + seg 4 + seg 5 + seg 6 + seg 7

/-- a byte row R shifted by rho bins, as rows of 3 bins (24 bits) spread to 32-bit rows, the phase bytes 0, 1, 2
    moved to bits 0, fs, 2 fs of the row -/
def triR (h fs rho R : Nat) : Nat :=
  natStrict (spreadRows 24 32 (h - 1) (h - 1) (R <<< (8 * rho))) fun t =>
  (t &&& (ones 32 (1 <<< (h - 1)) * 255)) +
    ((t &&& (ones 32 (1 <<< (h - 1)) * (255 <<< 8))) <<< (fs - 8)) +
    ((t &&& (ones 32 (1 <<< (h - 1)) * (255 <<< 16))) <<< (2 * fs - 16))

/-- class row a as 3-bin rows -/
def tri (h fs rho Y a : Nat) : Nat := triR h fs rho (rowP h a Y)

/-- class row a in data slot b of the data half of a lane (lanes of hs w bits) -/
def half (h hs w fs rho Y a b : Nat) : Nat :=
  spreadRows 32 (hs * w) (h - 1) (h - 1) (tri h fs rho Y a) <<< (b * w)

/-- mode 0: sum of half over the entries of sign ng (one spread per class, shared by the parts of equal hs, w, fs) -/
def sumE (h hs w fs rho Y : Nat) (ng : Bool) : List (Nat × Nat × Bool) → Nat
  | [] => 0
  | (a, b, g) :: r => bif g == ng then half h hs w fs rho Y a b + sumE h hs w fs rho Y ng r
                      else sumE h hs w fs rho Y ng r

/-- sum of the tri rows of the entries of slot b and sign ng -/
def triS (h fs rho Y b : Nat) (ng : Bool) : List (Nat × Nat × Bool) → Nat
  | [] => 0
  | (a, c, g) :: r => bif c == b && g == ng then tri h fs rho Y a + triS h fs rho Y b ng r
                      else triS h fs rho Y b ng r

/-- mode 1: the tri rows of each slot summed first, one spread per slot (slots b < k) -/
def sumS (h hs w fs rho Y : Nat) (ng : Bool) (es : List (Nat × Nat × Bool)) : Nat → Nat
  | 0 => 0
  | k + 1 => (spreadRows 32 (hs * w) (h - 1) (h - 1) (triS h fs rho Y k ng es) <<< (k * w)) +
      sumS h hs w fs rho Y ng es k

/-- bias of a batch slice: 2^(fs - 1) in every phase subfield of every data slot of the real bins i < n - 1 -/
def biasH (h hs w fs rho : Nat) : Nat :=
  spreadRows 32 (hs * w) (h - 1) (h - 1) (triR h fs rho (ones 8 ((1 <<< h) - 1))) * (ones w hs <<< (fs - 1))

/-- data halves of a part: POS (bia = 0) or (POS + bias) - NEG (bia = 1) -/
def part (h hs w fs mode bia rho Y : Nat) (es : List (Nat × Nat × Bool)) : Nat :=
  let pos := bif mode == 0 then sumE h hs w fs rho Y false es else sumS h hs w fs rho Y false es hs
  bif bia == 0 then pos
  else (pos + biasH h hs w fs rho) -
    (bif mode == 0 then sumE h hs w fs rho Y true es else sumS h hs w fs rho Y true es hs)

/-- part configuration: (hs, w, fs, mode, bia, entries (row, slot, neg)) per part, in record order; the entry
    lists are literals -/
abbrev Cfg := List (Nat × Nat × Nat × Nat × Nat × List (Nat × Nat × Bool))

/-- total data-half width of the parts -/
def cfgW : Cfg → Nat
  | [] => 0
  | (hs, w, _, _, _, _) :: r => hs * w + cfgW r

/-- the part slices of a batch, part X at bit off + nl h * (data-half widths before X) -/
def recP (h rho Y : Nat) : Nat → Cfg → Nat
  | _, [] => 0
  | off, (hs, w, fs, mode, bia, es) :: r =>
    (part h hs w fs mode bia rho Y es <<< off) + recP h rho Y (off + nl h * (hs * w)) r

/-- T slice: class total of bin i as an ft-bit field at ft i (rows us = the unit residue rows) -/
def tsl (h ft Y : Nat) : List Nat → Nat
  | [] => 0
  | a :: r => spreadRows 8 ft h h (rowP h a Y) + tsl h ft Y r

/-- P segment record of one batch (layout in the file header); 0 if a check fails -/
def segRecP (q s cap a0 ft : Nat) (us : List Nat) (cfg : Cfg) (h hu cmin j0 : Nat) : Nat :=
  let n := 1 <<< h
  let r := batchR q 128 s h hu cmin j0 cap
  bif r.1 && pre q 128 hu cmin cap && Nat.ble (3 * a0) j0 then
    natStrict r.2 fun Y =>
    bif (Y &&& (ones 8 (128 * n) * 192)) == 0 then
      natStrict (recP h (Nat.mod (j0 - 3 * a0) 3) Y 0 cfg) fun P =>
      natStrict (tsl h ft Y us) fun T =>
      P + (T <<< (nl h * cfgW cfg)) + (1 <<< (nl h * cfgW cfg + n * ft))
    else 0
  else 0

/-- sentinel test of a record (lw = data-half width of the parts, or w * phi for a U record) -/
def okSegP (ft lw h v : Nat) : Bool := v >>> (nl h * lw + (1 <<< h) * ft) == 1

/-! U design (unpadded character words, any q other than 9, whose frozen Seg9 format stays): one slice per class
(class order = the list us of residue rows), lanes of w bits, the phase r count of coarse lane k at bit fs r of the
lane (3 fs <= w), then the T slice and the sentinel as in segRecP (counts below 128). -/

/-- class row a as w-bit lanes, phase r at bit fs r (bytes 2, then 1, moved up inside the lane) -/
def triU (h w fs rho Y a : Nat) : Nat :=
  natStrict (spreadRows 24 w (h - 1) (h - 1) (rowP h a Y <<< (8 * rho))) fun t =>
  natStrict (t &&& (ones w (1 <<< (h - 1)) * (255 <<< 16))) fun t2 =>
  natStrict ((t - t2) + (t2 <<< (2 * fs - 16))) fun u =>
  natStrict (u &&& (ones w (1 <<< (h - 1)) * (255 <<< 8))) fun t1 =>
  (u - t1) + (t1 <<< (fs - 8))

/-- the class slices of a batch, class c at bit off + nl h * w * c -/
def recU (h w fs rho Y : Nat) : Nat → List Nat → Nat
  | _, [] => 0
  | off, a :: r => (triU h w fs rho Y a <<< off) + recU h w fs rho Y (off + nl h * w) r

/-- U segment record of one batch; 0 if a check fails -/
def segRecU (q s cap a0 ft w fs : Nat) (us : List Nat) (h hu cmin j0 : Nat) : Nat :=
  let n := 1 <<< h
  let r := batchR q 128 s h hu cmin j0 cap
  bif r.1 && pre q 128 hu cmin cap && Nat.ble (3 * a0) j0 then
    natStrict r.2 fun Y =>
    bif (Y &&& (ones 8 (128 * n) * 128)) == 0 then
      natStrict (recU h w fs (Nat.mod (j0 - 3 * a0) 3) Y 0 us) fun P =>
      natStrict (tsl h ft Y us) fun T =>
      P + (T <<< (nl h * w * us.length)) + (1 <<< (nl h * w * us.length + n * ft))
    else 0
  else 0

end SegP

end

end Pilot

-- ======== WordsP ========
-- Store-box word assembly (agent L2, round 12, v2): engine functions of the fine boxes, the order-1 word boxes and
-- the chain consumers of the P design (q = 95 first) and of the U design other than q = 9.  Semantics:
-- _work/leanL/ENGINE_SEMANTICS.md section 16.
--   hsOf rs          batch h list from run-length pairs (count, h); j0 of batch i + 1 = j0 + 2^h - 1
--   leavesH          P part leaves: the record's data halves of part X spread to full lanes 2 hs w (data slots
--                    hs .. 2 hs - 1), start = coarse lane (j0 - 3 a0) / 3
--   leavesP          slices kept as stored (U class words: lanes of w bits), same starts
--   leavesT          T slices at fine bin j0 - 3 a0 (unit ft bits)
--   catS u k l       balanced pairwise concatenation of (start, x) leaves: (s1, x1), (s2, x2) -> (s1, x1 +
--                    (x2 <<< u (s2 - s1))), k rounds, result placed at u s of the first leaf (adjacent leaves meet
--                    only in disjoint bit fields: shared boundary lane, different phase subfields)
--   phaseP / kindOf / kindS   phase words and the order-1 kinds of a sum of part words (as Words9.kind)
--   biasF            the bias word of a P coordinate: c in every phase subfield of every data slot of the fine bins
--                    J43f .. JBf (lane 0 from phase p0, lane S - 1 up to phase rt)
--   wordB            P order-1 word: |kind (sum of the coordinate's m parts) - kind (m bias words)|, sign s
--                    baked; m = 0: unsigned (G), no bias
--   sabs s P N       |P - N| when s is the sign (true: N <= P); 0 when s is wrong and P <> N, so a consumer check
--                    Nat.ble 1 v certifies s = Nat.ble N P and v = |P - N|
--   ssum sa sb sr    |sa a + sb b| for sign-magnitude inputs, result sign sr baked the same way (0 if sr is wrong)
--   charU            U character coordinate word: (kind POS - kind NEG) mod 2^(w K) (encoder E K, section 14)
namespace Pilot

noncomputable section

namespace WordsP

open SegP Swar

/-- batch h list from run-length pairs (count, h) -/
def hsOf : List (Nat × Nat) → List Nat
  | [] => []
  | (c, h) :: r => List.replicate c h ++ hsOf r

/-- P part leaves: data halves of the part at offset pre (units of nl h bits), spread to full chain lanes -/
def leavesH (a0 pre hs w : Nat) : Nat → List Nat → List Nat → List (Nat × Nat)
  | j0, h :: hl, v :: vs =>
    ((j0 - 3 * a0) / 3,
      spreadRows (hs * w) (2 * hs * w) (h - 1) (h - 1) ((v >>> (nl h * pre)) &&& lowMask (nl h * (hs * w)))
        <<< (hs * w)) :: leavesH a0 pre hs w (j0 + (1 <<< h) - 1) hl vs
  | _, _, _ => []

/-- slices kept as stored: lane width L at offset pre (units of nl h bits) -/
def leavesP (a0 pre L : Nat) : Nat → List Nat → List Nat → List (Nat × Nat)
  | j0, h :: hl, v :: vs =>
    ((j0 - 3 * a0) / 3, (v >>> (nl h * pre)) &&& lowMask (nl h * L)) :: leavesP a0 pre L (j0 + (1 <<< h) - 1) hl vs
  | _, _, _ => []

/-- T slice leaves: the T slice of every record (after the parts of total width lw per lane) -/
def leavesT (a0 lw ft : Nat) : Nat → List Nat → List Nat → List (Nat × Nat)
  | j0, h :: hl, v :: vs =>
    (j0 - 3 * a0, (v >>> (nl h * lw)) &&& lowMask ((1 <<< h) * ft)) :: leavesT a0 lw ft (j0 + (1 <<< h) - 1) hl vs
  | _, _, _ => []

/-- fine-linear leaves of frozen q = 9 Seg9 slices (sel h v: n fields of u bits, bin i at field i): batch starts
    j0 + 2^h - 1 except the last batch, which starts at jl; a batch starting below the previous end drops the
    overlapping fields -/
def leavesF (sel : Nat → Nat → Nat) (u a0 jl : Nat) : Nat → List Nat → List Nat → List (Nat × Nat)
  | jn, [h], [v] => (jn - 3 * a0, bif jn == jl then sel h v else sel h v >>> (u * (jn - jl))) :: []
  | jn, h :: hl, v :: vs => (jn - 3 * a0, sel h v) :: leavesF sel u a0 jl (jn + (1 <<< h) - 1) hl vs
  | _, _, _ => []

/-- one round of pairwise concatenation -/
def pairS (u : Nat) : List (Nat × Nat) → List (Nat × Nat)
  | (s1, x1) :: (s2, x2) :: r => (s1, x1 + (x2 <<< (u * (s2 - s1)))) :: pairS u r
  | l => l

/-- balanced concatenation of the leaves (k rounds of pairS), placed at u s of the first leaf -/
def catS (u : Nat) : Nat → List (Nat × Nat) → Nat
  | _, [] => 0
  | _, [(s, x)] => bif s == 0 then x else x <<< (u * s)
  | 0, (s, x) :: _ => bif s == 0 then x else x <<< (u * s)
  | k + 1, l => catS u k (pairS u l)

/-- data-slot mask of one lane: the low fs bits of slots hs .. 2 hs - 1 -/
def dmask (hs w fs : Nat) : Nat := (ones w hs * lowMask fs) <<< (hs * w)

/-- phase r word of a part word F (S lanes of width L) -/
def phaseP (L S msk fs r F : Nat) : Nat := (F >>> (fs * r)) &&& (ones L S * msk)

/-- sum of a nonempty list (no + 0) -/
def lsum1 : List Nat → Nat
  | [] => 0
  | [x] => x
  | x :: xs => x + lsum1 xs

/-- order-1 kind k from the three phase words (lane width L, mixing lane lm) -/
def kindOf (L lm k p0 p1 p2 : Nat) : Nat :=
  match k with
  | 0 => p0
  | 1 => p0 + 2 * p1 + 2 * (p2 <<< L)
  | 2 => p1 + p2
  | 3 => p0 + p1 + p2
  | _ => p0 + p1 + (p2 &&& lowMask (L * lm)) + ((p2 - (p2 &&& lowMask (L * lm))) <<< L)

/-- kind k of the sum of the part words Fs (only the phases kind k reads are formed) -/
def kindS (L S msk fs lm k : Nat) (Fs : List Nat) : Nat :=
  match k with
  | 0 => lsum1 (Fs.map (phaseP L S msk fs 0))
  | 2 => natStrict (lsum1 (Fs.map (phaseP L S msk fs 1))) fun p1 =>
         natStrict (lsum1 (Fs.map (phaseP L S msk fs 2))) fun p2 => p1 + p2
  | _ => natStrict (lsum1 (Fs.map (phaseP L S msk fs 0))) fun p0 =>
         natStrict (lsum1 (Fs.map (phaseP L S msk fs 1))) fun p1 =>
         natStrict (lsum1 (Fs.map (phaseP L S msk fs 2))) fun p2 => kindOf L lm k p0 p1 p2

/-- bias word: c in each phase subfield of each data slot of fine bins 3 a0 + p0 .. 3 (a0 + S - 1) + rt -/
def biasF (hs w fs S p0 rt c : Nat) : Nat :=
  let L := 2 * hs * w
  let sl := fun (x : Nat) => (ones w hs * x) <<< (hs * w)
  ((ones L S * sl (c * ones fs 3)) - sl (c * ones fs p0)) -
    (sl ((c * ones fs (2 - rt)) <<< (fs * (rt + 1))) <<< (L * (S - 1)))

/-- |P - N| with the sign s baked (true: N <= P) -/
def sabs (s : Bool) (P N : Nat) : Nat := bif s then P - N else N - P

/-- P order-1 word: kind k of the coordinate's m parts Ds minus the kind of their m bias words (each 2^(fs - 1)
    per subfield); m = 0: unsigned (G), no bias -/
def wordB (hs w fs S lm p0 rt k m : Nat) (s : Bool) (Ds : List Nat) : Nat :=
  natStrict (kindS (2 * hs * w) S (dmask hs w fs) fs lm k Ds) fun P =>
  bif m == 0 then P
  else natStrict (kindS (2 * hs * w) S (dmask hs w fs) fs lm k
    (List.replicate m (biasF hs w fs S p0 rt (1 <<< (fs - 1))))) fun N => sabs s P N

/-- |sa a + sb b| with the result sign sr baked (0 when sr is inconsistent) -/
def ssum (sa sb sr : Bool) (a b : Nat) : Nat :=
  bif sa == sb then (bif sr == sa then a + b else 0) else (bif sr == sa then a - b else b - a)

/-- U word of one character coordinate (lane-phase class words of w bits, phase subfields of fs bits):
    (kind of the POS classes - kind of the NEG classes) mod 2^(w K), the encoder E K of section 14 -/
def charU (K w fs S lm k : Nat) (Ps Ns : List Nat) : Nat :=
  natStrict (kindS w S (lowMask fs) fs lm k Ps) fun P =>
  match Ns with
  | [] => P
  | _ => natStrict (kindS w S (lowMask fs) fs lm k Ns) fun N => ((P + (1 <<< (w * K))) - N) &&& lowMask (w * K)

end WordsP

end

end Pilot

-- ======== Check95 ========
-- Check95 (agent L2, round 12): the q = 95 P-design consumer Bools, single source (D2 request): the decide modules
-- P95GR / P95Cp / P95Cm state bodyGR ... = true and bodyC ... = true on the word-box values (W95).
-- Words (ENGINE_SEMANTICS 16): every stored order-1 word is |kind POS - kind NEG| (WordsP.wordB, sign baked as a
-- literal in its box); the conjuncts Nat.ble 1 x certify every baked sign (sabs / ssum give 0 on a wrong sign).
-- Premultiplication (Wc = W cm, R1cT, AcT, Amc) and the GOps s / d forms (ssum, signs read from the GSg) are formed
-- here.  T: TW = 81 = 3 * 27 (the T fine word is fine-linear at 27-bit fields; 2 t2 (2^30 - 1)^2 < 2^80).
namespace Pilot.Check95

open Pilot Pilot.ChainH Pilot.WordsP

/-- the five order-1 kinds of one coordinate word -/
structure WR where
  P0 : Nat
  W : Nat
  R1 : Nat
  A : Nat
  Am : Nat

/-- the five words as a list -/
def WR.toList (x : WR) : List Nat := [x.P0, x.W, x.R1, x.A, x.Am]

/-- module 1: G chain + G check (G < 2^25), T chain (TW 81, B 30), the real chains (+,-1), (-,1), (-,-1) with
    negPW flags nPm nMp nMm; true iff all check words are 0, every order-1 word is >= 1 and every output nonzero -/
def bodyGR (G T Rpm Rmp Rmm : WR) (nPm nMp nMm : Bool) : Bool :=
  cstU 9 30 502016 417767 333518 249270 165020 80772 fun cu =>
  chainG 9 cu 30 G.P0 (G.W * cm 9 30) G.R1 (G.R1 * cT 9 30) (G.A * cT 9 30) (G.Am * cm 9 30) fun FG =>
  natStrict (chkWord cu 9 30 25) fun ck =>
  chainT 81 30 502015 417765 333515 249266 165015 80766 T.P0 T.W T.R1 T.A T.Am fun Tk D =>
  cstS 9 27 502016 417767 333518 249270 165020 80772 fun cs =>
  chainR 9 cs 27 nPm Rpm.P0 (Rpm.W * cm 9 27) Rpm.R1 (Rpm.R1 * cT 9 27) (Rpm.A * cT 9 27) (Rpm.Am * cm 9 27) fun R1 =>
  chainR 9 cs 27 nMp Rmp.P0 (Rmp.W * cm 9 27) Rmp.R1 (Rmp.R1 * cT 9 27) (Rmp.A * cT 9 27) (Rmp.Am * cm 9 27) fun R2 =>
  chainR 9 cs 27 nMm Rmm.P0 (Rmm.W * cm 9 27) Rmm.R1 (Rmm.R1 * cT 9 27) (Rmm.A * cT 9 27) (Rmm.Am * cm 9 27) fun R3 =>
  D.all (fun d => d == 0) && FG.all (fun f => (f &&& ck) == 0) &&
  (G.toList ++ Rpm.toList ++ Rmp.toList ++ Rmm.toList).all (fun x => Nat.ble 1 x) &&
  (FG ++ Tk ++ R1 ++ R2 ++ R3).all (fun x => Nat.ble 1 x)

/-- modules 2 and 3: the Gaussian chain of one complex word (re, im) with signs g; the s / d forms are ssum of the
    re / im words with the signs of g (g.R1i2cT is the sign of im R1); true iff the 10 words and the 6 derived
    forms are >= 1 and every output is nonzero -/
def bodyC (g : GSg) (re im : WR) : Bool :=
  cstS 9 27 502016 417767 333518 249270 165020 80772 fun cs =>
  natStrict (ssum g.P0r g.P0i g.P0s re.P0 im.P0) fun P0s =>
  natStrict (ssum g.Wcr g.Wci g.Wcs re.W im.W) fun Ws =>
  natStrict (ssum g.R1r g.R1i2cT g.R1s re.R1 im.R1) fun R1s =>
  natStrict (ssum g.AcTr g.AcTi g.AcTs re.A im.A) fun As =>
  natStrict (ssum g.Amcr g.Amci g.Amcs re.Am im.Am) fun Ams =>
  natStrict (ssum g.R1r (!g.R1i2cT) g.R1dcT re.R1 im.R1) fun R1d =>
  chainC 9 cs 27 ⟨re.P0, im.P0, P0s, re.W * cm 9 27, im.W * cm 9 27, Ws * cm 9 27, R1s, R1d * cT 9 27, re.R1,
      im.R1 * (2 * cT 9 27), re.A * cT 9 27, im.A * cT 9 27, As * cT 9 27, re.Am * cm 9 27, im.Am * cm 9 27,
      Ams * cm 9 27⟩ g fun F =>
  (re.toList ++ im.toList ++ [P0s, Ws, R1s, R1d, As, Ams]).all (fun x => Nat.ble 1 x) &&
  F.all (fun x => Nat.ble 1 x)

end Pilot.Check95

