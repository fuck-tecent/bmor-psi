import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.MEngine
-- Pilot engine Thr (agent D4): obligation O2 of the node stage (S45_DESIGN.md 7.1), the class-free thresholds.
-- Mirror and generator: _work/proof/gen/thr_num.py, thr_gen.py (bit-exact transliteration, all leaves checked).
--
-- Data.  A Page is a register page: the node values x with a cap <= x < b cap share the register state
-- record (3R) (x / cap) (inverse sums il iu, the two log box ends adlo adhi, nz nonzero divisors).  Its leaves
-- are runs of consecutive nodes s .. s + len - 1 with two integer cubics (the thresholds of the node lanes:
-- tl lane t = a0 + a1 t + a2 t^2 + a3 t^3, th lane t = b0 + .. + b3 t^3).
--
-- leafOk (all in lanes of 256 bits, n = len lanes, lane t = node s + t):
--   * the exact edges x_(s-1+i), i <= 2^h, by edgesX (precision 96, the bodies of CutSound.EdgeG);
--     Xd, Xc, Xu = lanes x_(s-1+t), x_(s+t), x_(s+t+1); JX = t x_(s+t) (Nodes.hadIdx);
--   * page membership a cap <= x_(s+t) <= b cap - 1;
--   * the threshold cubics TL, TH; the stored words tlW, thW hold them biased: lane s - gb + t of tlW is
--     TL t + 2^89 (compared in 96-bit lanes), with 0 <= TL + 2^89, TH + 2^89 <= 2^90 - 1;
--   * lo lanes t < lo:  vLo = phi 9 R^2 f x_c - Jm (10080 R f x_u - 4 phi f tl - 3360 phi (H cl - f nz D (3J+1))) >= 0,
--     hi lanes t >= hs: vHi = phi 9 R^2 f x_d - Jm (4 phi f th + 3360 phi (H ch + f (nz D + 13) (3J+1)) - 10080 R f x_d) >= 0,
--     with J = J0 + s + t, Jm = 3 (J0 + s + len) + 1 (at least Jt of every cell of the leaf), cl / ch the center
--     box ends of the register page, as linear combinations of the lane words with integer coefficients;
--   * magnitude bounds on the coefficients (lane values stay below 2^255 in absolute value).
-- groupOk: every leaf of every page; the power words O, T1, T2, T3 (4096 lanes) are built once per group.
-- walk: the register state along d = 1, 2, .. (mu by muW, logBin(3R, d) by pins on 160-bit brackets),
--   compared with every page.
-- asm: the threshold words (96-bit lanes, slots gb .. gb + st - 1) assembled from the cubics (box values); the
--   leaves are joined by balanced halves (bld), so the work and the cached intermediates are O(width log leaves);
--   a modulus file boxes one word per slice and joins the slice words of a group with cat.
namespace Pilot

noncomputable section

namespace Thr

/-! ### Edges at precision P in lanes of width W (same bodies as CutSound.EdgeG) -/

def scale (P : Nat) : Nat := 1 <<< P
def one (P : Nat) : Nat × Nat := (scale P, scale P)
def unit (s : Nat) : Nat × Nat := (s, s+1)
def mul (P : Nat) (p r : Nat × Nat) : Nat × Nat := (p.1*r.1/scale P, (p.2*r.2+scale P-1)/scale P)

def descend (P s : Nat) : Nat → Nat → Nat × Nat
  | 0, _ => one P
  | k+1, j =>
    if j = 0 then one P else
    let p := descend P s k (j/2)
    let sq := mul P p p
    if Nat.mod j 2 = 0 then sq else mul P sq (unit s)

def atIdx (P s j : Nat) : Nat × Nat := descend P s 40 j

def roundW (W n P q micro x : Nat) : Nat :=
  ((micro * x + ones W n * lowMask (2*P)) >>> (2*P)) &&& mask W n q

def lmul (W P B n Wd a : Nat) (hi : Bool) : Nat :=
  (if hi then (Wd * a + ones W n * (scale P - 1)) >>> P else (Wd * a) >>> P) &&& mask W n B

def microPair (W P B s : Nat) : Nat → Nat × Nat × (Nat × Nat)
  | 0 => (scale P, scale P, (s, s+1))
  | k+1 =>
    let r := microPair W P B s k
    let n := 1 <<< k
    (r.1 + (lmul W P B n r.1 r.2.2.1 false <<< (W * n)),
     r.2.1 + (lmul W P B n r.2.1 r.2.2.2 true <<< (W * n)),
     mul P r.2.2 r.2.2)

def microX (W P B s h : Nat) : Nat × Nat :=
  let r := microPair W P B s h
  (r.1 + (r.2.2.1 <<< (W * (1 <<< h))), r.2.1 + (r.2.2.2 <<< (W * (1 <<< h))))

def edgesX (W P B q T s h j0 : Nat) : Bool × Nat :=
  let m := microX W P B s h
  let p := atIdx P s j0
  let n := (1 <<< h) + 1
  let a := roundW W n P q m.1 p.1
  (Nat.ble p.2 (1 <<< T) && (a == roundW W n P q m.2 p.2), a)

/-! ### Signed lane arithmetic -/

/-- signed scalar multiple z x in the ring Z/(Mn + 1) (x at most Mn) -/
def smulI (Mn : Nat) (z : Int) (x : Nat) : Nat := Nodes.smulZ Mn z.toNat (-z).toNat x

/-- ring difference a - b (b at most Mn) -/
def subW (Mn a b : Nat) : Nat := (a + (Mn + 1) - b) &&& Mn

/-- the cubic c0 + c1 t + c2 t^2 + c3 t^3 on the lanes t, from the power words O T1 T2 T3 -/
def polyW (Mn O T1 T2 T3 : Nat) (c0 c1 c2 c3 : Int) : Nat :=
  (smulI Mn c0 O + smulI Mn c1 T1 + smulI Mn c2 T2 + smulI Mn c3 T3) &&& Mn

/-- lanes k .. k + m - 1 of the ring element s (n lanes of w bits, lanes below 2^(w-1) in absolute value)
    are at least 0 -/
def nonnegIn (w n k m s : Nat) : Bool :=
  ((((s + ones w n * (1 <<< (w - 1))) &&& lowMask (w * n)) >>> (w * k)) &&& (ones w m * (1 <<< (w - 1)))) ==
    ones w m * (1 <<< (w - 1))

/-- the lane bias of the stored threshold words: lane = threshold + 2^89, in [0, 2^90) -/
def bias : Int := 618970019642690137449562112

/-- the integer z is below 2^k in absolute value -/
def small (k : Nat) (z : Int) : Bool := Nat.blt z.natAbs (1 <<< k)

/-! ### Data -/

/-- modulus constants: resolution, first node bin, unit seed at precision 96, fac q, Rank.numerator,
    cap F, the long allowance D, cap, phi = totient q -/
structure Cst where
  R : Nat
  J0 : Nat
  seed : Nat
  f : Nat
  H : Nat
  BF : Nat
  D : Nat
  cap : Nat
  phi : Nat

/-- a run of nodes s .. s + len - 1 with tile size 2^h, lo lanes t below lo, hi lanes t from hs (the threshold
    cubics are derived from the exact edges, coefs) -/
structure Leaf where
  s : Nat
  len : Nat
  h : Nat
  lo : Nat
  hs : Nat

/-- a register page: x / cap in [a, b), the derived register values, and its leaves -/
structure Page where
  a : Nat
  b : Nat
  il : Int
  iu : Int
  adlo : Int
  adhi : Int
  nz : Nat
  leaves : List Leaf

/-- the power words of a group: 4096 lanes of t^k, in 256-bit (O T1 T2 T3) and 96-bit (P0 P1 P2 P3) lanes -/
structure GW where
  O : Nat
  T1 : Nat
  T2 : Nat
  T3 : Nat
  P0 : Nat
  P1 : Nat
  P2 : Nat
  P3 : Nat

/-! ### Coefficients of the two lane checks -/

/-- Jm = 3 (J0 + s + len - 1) + 4 -/
def jm (C : Cst) (L : Leaf) : Nat := 3 * (C.J0 + L.s + L.len) + 1

def j1 (C : Cst) (L : Leaf) : Int := ((C.J0 + L.s : Nat) : Int)

def clo (C : Cst) (p : Page) : Int := if 0 ≤ p.il then -3 * (C.R : Int) else 1 - 3 * (C.R : Int)
def chi (C : Cst) (p : Page) : Int := if 0 ≤ p.iu then 1 - 3 * (C.R : Int) else -3 * (C.R : Int)

def cXc (C : Cst) (p : Page) (L : Leaf) : Int :=
  (C.phi : Int) * (9 * (C.R : Int) * (C.R : Int) * (C.f : Int)) +
    3360 * (C.phi : Int) * (jm C L : Int) * (C.H : Int) * p.il * (3 * j1 C L + clo C p)
def cXu (C : Cst) (L : Leaf) : Int := -(10080 * (C.R : Int) * (C.f : Int) * (jm C L : Int))
def cJX (C : Cst) (p : Page) (L : Leaf) : Int := 10080 * (C.phi : Int) * (jm C L : Int) * (C.H : Int) * p.il
def cOne (C : Cst) (p : Page) (L : Leaf) : Int :=
  -(3360 * (C.phi : Int) * (jm C L : Int) * ((C.H : Int) * (C.BF : Int) * p.adhi +
    (C.f : Int) * (p.nz : Int) * (C.D : Int) * (3 * j1 C L + 1)))
def cRm (C : Cst) (p : Page) (L : Leaf) : Int :=
  -(10080 * (C.phi : Int) * (jm C L : Int) * (C.f : Int) * (p.nz : Int) * (C.D : Int))
def cTL (C : Cst) (L : Leaf) : Int := 4 * (C.phi : Int) * (C.f : Int) * (jm C L : Int)

def dXd (C : Cst) (L : Leaf) : Int :=
  (C.phi : Int) * (9 * (C.R : Int) * (C.R : Int) * (C.f : Int)) +
    10080 * (C.R : Int) * (C.f : Int) * (jm C L : Int)
def dXc (C : Cst) (p : Page) (L : Leaf) : Int :=
  -(3360 * (C.phi : Int) * (jm C L : Int) * (C.H : Int) * p.iu * (3 * j1 C L + chi C p))
def dJX (C : Cst) (p : Page) (L : Leaf) : Int := -(10080 * (C.phi : Int) * (jm C L : Int) * (C.H : Int) * p.iu)
def dOne (C : Cst) (p : Page) (L : Leaf) : Int :=
  3360 * (C.phi : Int) * (jm C L : Int) * ((C.H : Int) * (C.BF : Int) * p.adlo -
    (C.f : Int) * ((p.nz : Int) * (C.D : Int) + 13) * (3 * j1 C L + 1))
def dRm (C : Cst) (p : Page) (L : Leaf) : Int :=
  -(10080 * (C.phi : Int) * (jm C L : Int) * (C.f : Int) * ((p.nz : Int) * (C.D : Int) + 13))
def dTH (C : Cst) (L : Leaf) : Int := -(4 * (C.phi : Int) * (C.f : Int) * (jm C L : Int))

/-! ### The threshold cubics of a leaf, derived from four node samples -/

/-- lane i (256 bits) of a tile word, as an integer -/
def tlane (E i : Nat) : Int := (((E >>> (256 * i)) &&& lowMask 256 : Nat) : Int)

/-- the relaxed lo requirement at lane t (xs i = x_(s - 1 + i)): the least tl with vLo lane t at least 0 -/
def reqLo (C : Cst) (p : Page) (L : Leaf) (xs : Nat → Int) (t : Nat) : Int :=
  let l := xs (t + 1)
  let u := xs (t + 2)
  let J : Int := j1 C L + (t : Int)
  let Hc := (C.H : Int) * (l * (p.il * (3 * J + clo C p)) - (C.BF : Int) * p.adhi) -
    (C.f : Int) * (p.nz : Int) * (C.D : Int) * (3 * J + 1)
  let num := (jm C L : Int) * (10080 * (C.R : Int) * (C.f : Int) * u - 3360 * (C.phi : Int) * Hc) -
    9 * (C.phi : Int) * (C.R : Int) * (C.R : Int) * (C.f : Int) * l
  Int.neg ((-num) / (4 * (C.phi : Int) * (C.f : Int) * (jm C L : Int)))

/-- the relaxed hi requirement at lane t: the greatest th with vHi lane t at least 0 -/
def reqHi (C : Cst) (p : Page) (L : Leaf) (xs : Nat → Int) (t : Nat) : Int :=
  let l := xs t
  let x := xs (t + 1)
  let J : Int := j1 C L + (t : Int)
  let Hc := (C.H : Int) * (x * (p.iu * (3 * J + chi C p)) - (C.BF : Int) * p.adlo) +
    (C.f : Int) * ((p.nz : Int) * (C.D : Int) + 13) * (3 * J + 1)
  let num := 9 * (C.phi : Int) * (C.R : Int) * (C.R : Int) * (C.f : Int) * l +
    (jm C L : Int) * (10080 * (C.R : Int) * (C.f : Int) * l - 3360 * (C.phi : Int) * Hc)
  num / (4 * (C.phi : Int) * (C.f : Int) * (jm C L : Int))

/-- n / d rounded to the nearest integer (d > 0) -/
def rnd (n d : Int) : Int := (2 * n + d) / (2 * d)

/-- the cubic through (t0, y0) .. (t3, y3), coefficients c0 .. c3 rounded -/
def lag (t0 t1 t2 t3 y0 y1 y2 y3 : Int) : Int × Int × Int × Int :=
  let d0 := (t0 - t1) * (t0 - t2) * (t0 - t3)
  let d1 := (t1 - t0) * (t1 - t2) * (t1 - t3)
  let d2 := (t2 - t0) * (t2 - t1) * (t2 - t3)
  let d3 := (t3 - t0) * (t3 - t1) * (t3 - t2)
  let w0 := y0 * (d1 * d2 * d3)
  let w1 := y1 * (d0 * d2 * d3)
  let w2 := y2 * (d0 * d1 * d3)
  let w3 := y3 * (d0 * d1 * d2)
  let n3 := w0 + w1 + w2 + w3
  let n2 := -(w0 * (t1 + t2 + t3) + w1 * (t0 + t2 + t3) + w2 * (t0 + t1 + t3) + w3 * (t0 + t1 + t2))
  let n1 := w0 * (t1 * t2 + t1 * t3 + t2 * t3) + w1 * (t0 * t2 + t0 * t3 + t2 * t3) +
    w2 * (t0 * t1 + t0 * t3 + t1 * t3) + w3 * (t0 * t1 + t0 * t2 + t1 * t2)
  let n0 := -(w0 * (t1 * t2 * t3) + w1 * (t0 * t2 * t3) + w2 * (t0 * t1 * t3) + w3 * (t0 * t1 * t2))
  let D := d0 * d1 * d2 * d3
  let sg : Int := if D < 0 then -1 else 1
  (rnd (sg * n0) (sg * D), rnd (sg * n1) (sg * D), rnd (sg * n2) (sg * D), rnd (sg * n3) (sg * D))

def imax (a b : Int) : Int := if a ≤ b then b else a
def imin (a b : Int) : Int := if a ≤ b then a else b

/-- the cubic on the n lanes o .. o + n - 1 from the requirement f: interpolation at four lanes (n at least 4) or
    the extreme of the lanes (n below 4), shifted by sh up (lo side) or down (hi side) -/
def fit3 (n o : Nat) (f : Nat → Int) (up : Bool) (sh : Int) : Int × Int × Int × Int :=
  if n < 4 then
    let v0 := f o
    let v1 := f (o + min 1 (n - 1))
    let v2 := f (o + min 2 (n - 1))
    if up then (imax (imax v0 v1) v2 + sh, 0, 0, 0) else (imin (imin v0 v1) v2 - sh, 0, 0, 0)
  else
    let a := o + (n - 1) / 3
    let b := o + 2 * (n - 1) / 3
    let c := o + (n - 1)
    let r := lag (o : Int) (a : Int) (b : Int) (c : Int) (f o) (f a) (f b) (f c)
    (if up then r.1 + sh else r.1 - sh, r.2.1, r.2.2.1, r.2.2.2)

/-- the two cubics (tl, th) of a leaf from its node values xs; fillers for a leaf without lo or hi lanes -/
def coefs (C : Cst) (p : Page) (L : Leaf) (xs : Nat → Int) : (Int × Int × Int × Int) × (Int × Int × Int × Int) :=
  let sh : Int := (9 * (C.R : Int) * (C.R : Int) * xs 1) / (4 * (jm C L : Int) * 512)
  (if L.lo = 0 then (-bias, 0, 0, 0) else fit3 L.lo 0 (reqLo C p L xs) true sh,
   if L.len ≤ L.hs then (bias - 1, 0, 0, 0) else fit3 (L.len - L.hs) L.hs (reqHi C p L xs) false sh)

/-- the exact-edge tile of a leaf (lanes x_(s - 1 + i), i <= 2^h) -/
def tile (C : Cst) (L : Leaf) : Nat := (edgesX 256 96 100 48 141 C.seed L.h (C.J0 + L.s - 1)).2

def cf (C : Cst) (p : Page) (L : Leaf) : (Int × Int × Int × Int) × (Int × Int × Int × Int) :=
  coefs C p L (tlane (tile C L))

def ca0 (C : Cst) (p : Page) (L : Leaf) : Int := (cf C p L).1.1
def ca1 (C : Cst) (p : Page) (L : Leaf) : Int := (cf C p L).1.2.1
def ca2 (C : Cst) (p : Page) (L : Leaf) : Int := (cf C p L).1.2.2.1
def ca3 (C : Cst) (p : Page) (L : Leaf) : Int := (cf C p L).1.2.2.2
def cb0 (C : Cst) (p : Page) (L : Leaf) : Int := (cf C p L).2.1
def cb1 (C : Cst) (p : Page) (L : Leaf) : Int := (cf C p L).2.2.1
def cb2 (C : Cst) (p : Page) (L : Leaf) : Int := (cf C p L).2.2.2.1
def cb3 (C : Cst) (p : Page) (L : Leaf) : Int := (cf C p L).2.2.2.2

/-- the scalar side conditions of a leaf: shape and magnitudes -/
def scalOk (C : Cst) (gb : Nat) (p : Page) (L : Leaf) : Bool :=
  Nat.ble 1 L.len && Nat.ble (L.len + 1) (1 <<< L.h) && Nat.ble L.h 12 && Nat.ble L.lo L.len &&
  Nat.ble L.hs L.len && Nat.ble gb L.s && Nat.ble 1 (C.J0 + L.s) &&
  small 200 (ca0 C p L) && small 200 (ca1 C p L) && small 200 (ca2 C p L) && small 200 (ca3 C p L) &&
  small 200 (cb0 C p L) && small 200 (cb1 C p L) && small 200 (cb2 C p L) && small 200 (cb3 C p L) &&
  small 200 (cXc C p L) && small 200 (cXu C L) && small 190 (cJX C p L) && small 250 (cOne C p L) &&
  small 240 (cRm C p L) && small 155 (cTL C L) &&
  small 200 (dXd C L) && small 200 (dXc C p L) && small 190 (dJX C p L) && small 250 (dOne C p L) &&
  small 240 (dRm C p L) && small 155 (dTH C L) && small 60 (((p.a * C.cap : Nat) : Int)) &&
  small 60 (((p.b * C.cap : Nat) : Int))

/-! ### The leaf check -/

/-- every lane check of one leaf (n = len lanes of 256 bits); tlW, thW the stored threshold words of the
    group with first slot gb -/
def leafOk (C : Cst) (G : GW) (tlW thW gb : Nat) (p : Page) (L : Leaf) : Bool :=
  scalOk C gb p L &&
  let e := edgesX 256 96 100 48 141 C.seed L.h (C.J0 + L.s - 1)
  e.1 &&
  natStrict (lowMask (256 * L.len)) fun Mn =>
  natStrict (lowMask (96 * L.len)) fun M96 =>
  natStrict (e.2 &&& Mn) fun Xd =>
  natStrict ((e.2 >>> 256) &&& Mn) fun Xc =>
  natStrict ((e.2 >>> 512) &&& Mn) fun Xu =>
  natStrict (Nodes.hadIdx 256 L.len Xc L.h) fun JX =>
  natStrict (G.O &&& Mn) fun O =>
  natStrict (G.T1 &&& Mn) fun T1 =>
  natStrict (G.T2 &&& Mn) fun T2 =>
  natStrict (G.T3 &&& Mn) fun T3 =>
  natStrict (polyW Mn O T1 T2 T3 (ca0 C p L) (ca1 C p L) (ca2 C p L) (ca3 C p L)) fun TL =>
  natStrict (polyW Mn O T1 T2 T3 (cb0 C p L) (cb1 C p L) (cb2 C p L) (cb3 C p L)) fun TH =>
  natStrict (polyW Mn O T1 T2 T3 ((ca0 C p L) + bias) (ca1 C p L) (ca2 C p L) (ca3 C p L)) fun TLB =>
  natStrict (polyW Mn O T1 T2 T3 ((cb0 C p L) + bias) (cb1 C p L) (cb2 C p L) (cb3 C p L)) fun THB =>
  natStrict (smulI Mn ((1 <<< 90) - 1 : Nat) O) fun TOP =>
  nonnegIn 256 L.len 0 L.len (subW Mn Xc (smulI Mn ((p.a * C.cap : Nat) : Int) O)) &&
  nonnegIn 256 L.len 0 L.len (subW Mn (smulI Mn ((p.b * C.cap - 1 : Nat) : Int) O) Xc) &&
  nonnegIn 256 L.len 0 L.len TLB && nonnegIn 256 L.len 0 L.len (subW Mn TOP TLB) &&
  nonnegIn 256 L.len 0 L.len THB && nonnegIn 256 L.len 0 L.len (subW Mn TOP THB) &&
  (polyW M96 (G.P0 &&& M96) (G.P1 &&& M96) (G.P2 &&& M96) (G.P3 &&& M96) ((ca0 C p L) + bias) (ca1 C p L) (ca2 C p L) (ca3 C p L) ==
    ((tlW >>> (96 * (L.s - gb))) &&& M96)) &&
  (polyW M96 (G.P0 &&& M96) (G.P1 &&& M96) (G.P2 &&& M96) (G.P3 &&& M96) ((cb0 C p L) + bias) (cb1 C p L) (cb2 C p L) (cb3 C p L) ==
    ((thW >>> (96 * (L.s - gb))) &&& M96)) &&
  nonnegIn 256 L.len 0 L.lo
    ((smulI Mn (cXc C p L) Xc + smulI Mn (cXu C L) Xu + smulI Mn (cJX C p L) JX + smulI Mn (cOne C p L) O +
      smulI Mn (cRm C p L) T1 + smulI Mn (cTL C L) TL) &&& Mn) &&
  nonnegIn 256 L.len L.hs (L.len - L.hs)
    ((smulI Mn (dXd C L) Xd + smulI Mn (dXc C p L) Xc + smulI Mn (dJX C p L) JX + smulI Mn (dOne C p L) O +
      smulI Mn (dRm C p L) T1 + smulI Mn (dTH C L) TH) &&& Mn)

/-- the power words of a group -/
def withGW (k : GW → Bool) : Bool :=
  natStrict (lowMask (256 * 4096)) fun M =>
  natStrict (ones 256 4096) fun O =>
  natStrict (Nodes.ramp 256 4096 M) fun T1 =>
  natStrict (Nodes.hadIdx 256 4096 T1 12) fun T2 =>
  natStrict (Nodes.hadIdx 256 4096 T2 12) fun T3 =>
  natStrict (lowMask (96 * 4096)) fun M' =>
  natStrict (ones 96 4096) fun P0 =>
  natStrict (Nodes.ramp 96 4096 M') fun P1 =>
  natStrict (Nodes.hadIdx 96 4096 P1 12) fun P2 =>
  natStrict (Nodes.hadIdx 96 4096 P2 12) fun P3 =>
  k ⟨O, T1, T2, T3, P0, P1, P2, P3⟩

-- every leaf of every page of a group
/-- the leaves run through the nodes from a on, in order; the lo lanes reach min (end, N), the hi lanes start at
    max (s, 1); the result is the node after the last leaf -/
def tilesL (N : Nat) : Nat → List Leaf → Option Nat
  | a, [] => some a
  | a, L :: Ls =>
    if (L.s == a && Nat.ble 1 L.len && Nat.ble (min (L.s + L.len) N) (L.s + L.lo) &&
        Nat.ble (L.s + L.hs) (max L.s 1)) then tilesL N (L.s + L.len) Ls else none

/-- the leaves of the pages tile the nodes a .. b - 1 -/
def tiles (N : Nat) : Nat → List Page → Nat → Bool
  | a, [], b => a == b
  | a, p :: ps, b =>
    match tilesL N a p.leaves with
    | none => false
    | some a' => tiles N a' ps b

/-- the group check: the leaves tile the nodes A .. B - 1 and every leaf passes -/
def groupOk (C : Cst) (N tlW thW gb A B : Nat) (ps : List Page) : Bool :=
  tiles N A ps B && withGW fun G => ps.all fun p => p.leaves.all fun L => leafOk C G tlW thW gb p L

/-! ### The register walk -/

/-- the register state (inverse sum ends, mass, log box ends, nonzero divisors), as Node.refState -/
structure Reg where
  il : Int
  iu : Int
  mass : Int
  ll : Int
  lu : Int
  nz : Nat

def regEmpty : Reg := ⟨0, 0, 0, 0, 0, 0⟩

/-- add the divisor d with Moebius value m and log bin j (Registers.update of the accepted module, F = 2^48) -/
def update (s : Reg) (m : Int) (j d : Nat) : Reg :=
  ⟨s.il + (281474976710656 * m) / (d : Int), s.iu + -((-(281474976710656 * m)) / (d : Int)), s.mass + m,
   s.ll + (if 0 ≤ m then m * (j : Int) else m * ((j : Int) + 1)),
   s.lu + (if 0 ≤ m then m * ((j : Int) + 1) else m * (j : Int)), s.nz + (if m = 0 then 0 else 1)⟩

/-- the smallest k in [k0, k0 + fuel) dividing d, or 0 -/
def spf (d : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, k => if Nat.mod d k = 0 then k else spf d fuel (k + 1)

/-- Moebius on numbers below 107^2 coprime to the wheel w (0 otherwise): the least divisor in [43, 107) -/
def muW (w d : Nat) : Int :=
  if Nat.gcd d w = 1 then
    (if d = 1 then 1 else
      let p := spf d 64 43
      if p = 0 then -1 else if p = d then -1 else if d = p * p then 0 else 1)
  else 0

/-- logBin(3R, d) = j by the 160-bit brackets of exp(j/(3R)) and exp((j+1)/(3R)) -/
def pin (s3 d j : Nat) : Bool :=
  let p := Edge.atIdx s3 j
  let r := Edge.mul p (Edge.unit s3)
  Nat.blt j (1 <<< 40) && Nat.ble p.2 (d <<< 160) && Nat.blt (d <<< 160) r.1

/-- the page values from a register state (logBin(3R, cap) = jb) -/
def derivedOk (R jb : Nat) (st : Reg) (p : Page) : Bool :=
  let lbl : Int := (jb : Int) - 3 * (R : Int)
  let lbh : Int := (jb : Int) + 1 - 3 * (R : Int)
  let tlo : Int := if 0 ≤ st.mass then st.mass * lbl else st.mass * lbh
  let thi : Int := if 0 ≤ st.mass then st.mass * lbh else st.mass * lbl
  (st.il == p.il) && (st.iu == p.iu) && (tlo + st.ll == p.adlo) && (thi + st.lu == p.adhi) && (st.nz == p.nz)

/-- k steps from n: the state after d = n + 1 .. n + k, consuming the log bins of the active d -/
def adv (w s3 : Nat) : Nat → Nat → Reg → List Nat → Option (Reg × List Nat)
  | 0, _, st, logs => some (st, logs)
  | k + 1, n, st, logs =>
    let m := muW w (n + 1)
    if m = 0 then adv w s3 k (n + 1) st logs else
    match logs with
    | [] => none
    | j :: ls => if pin s3 (n + 1) j then adv w s3 k (n + 1) (update st m j (n + 1)) ls else none

/-- no active d in n + 1 .. n + k -/
def quiet (w : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | k + 1, n => (muW w (n + 1) == 0) && quiet w k (n + 1)

/-- the walk over the pages: (n, st) with st the state at n; (pa, sa) the state at the start pa of the previous
    page, unchanged up to n -/
def walk (w s3 R jb : Nat) : List Page → Nat → Reg → Nat → Reg → List Nat → Bool
  | [], _, _, _, _, _ => true
  | p :: ps, n, st, pa, sa, logs =>
    if p.a = pa then
      Nat.ble p.b (n + 1) && derivedOk R jb sa p && walk w s3 R jb ps n st pa sa logs
    else
      Nat.blt n p.a && Nat.blt p.a p.b && Nat.ble p.b 11449 &&
      match adv w s3 (p.a - n) n st logs with
      | none => false
      | some (st', logs') =>
        derivedOk R jb st' p && quiet w (p.b - 1 - p.a) p.a &&
          walk w s3 R jb ps (p.b - 1) st' p.a st' logs'

/-! ### Threshold words (box values; not part of the soundness argument) -/

/-- the 96-bit power words of 4096 lanes (lane t: 1, t, t^2, t^3), built once per box -/
def withP (k : Nat → Nat → Nat → Nat → Nat) : Nat :=
  natStrict (lowMask (96 * 4096)) fun M =>
  natStrict (ones 96 4096) fun P0 =>
  natStrict (Nodes.ramp 96 4096 M) fun P1 =>
  natStrict (Nodes.hadIdx 96 4096 P1 12) fun P2 =>
  natStrict (Nodes.hadIdx 96 4096 P2 12) fun P3 =>
  k P0 P1 P2 P3

/-- the exact edge x_(s - 1 + i) of a leaf from its bracket (equal to tile lane i when the tile is exact) -/
def exs (C : Cst) (L : Leaf) (i : Nat) : Int :=
  (((atIdx 96 C.seed (C.J0 + L.s - 1 + i)).1 + scale 96 - 1) / scale 96 : Nat)

/-- the cubic of a leaf on its len lanes of 96 bits (the power words masked to len lanes) -/
def cub (sel : Bool) (C : Cst) (p : Page) (P0 P1 P2 P3 : Nat) (L : Leaf) : Nat :=
  let k := coefs C p L (exs C L)
  natStrict (lowMask (96 * L.len)) fun M =>
  if sel then polyW M (P0 &&& M) (P1 &&& M) (P2 &&& M) (P3 &&& M) (k.2.1 + bias) k.2.2.1 k.2.2.2.1 k.2.2.2.2
  else polyW M (P0 &&& M) (P1 &&& M) (P2 &&& M) (P3 &&& M) (k.1.1 + bias) k.1.2.1 k.1.2.2.1 k.1.2.2.2

/-- the word of the first n (page, leaf) pairs of contiguous leaves (lane i: the i-th node of the pairs), built by
    joining two halves with one shift (depth at most the fuel d), its lane count, and the other pairs -/
def bld (sel : Bool) (C : Cst) (P0 P1 P2 P3 : Nat) :
    Nat → Nat → List (Page × Leaf) → (Nat × Nat) × List (Page × Leaf)
  | _, _, [] => ((0, 0), [])
  | 0, _, x :: xs => ((cub sel C x.1 P0 P1 P2 P3 x.2, x.2.len), xs)
  | d + 1, n, x :: xs =>
    if n ≤ 1 then ((cub sel C x.1 P0 P1 P2 P3 x.2, x.2.len), xs) else
    let r := bld sel C P0 P1 P2 P3 d (n / 2) (x :: xs)
    let u := bld sel C P0 P1 P2 P3 d (n - n / 2) r.2
    ((r.1.1 + (u.1.1 <<< (96 * r.1.2)), r.1.2 + u.1.2), u.2)

/-- the (page, leaf) pairs of the pages in node order -/
def pairs (ps : List Page) : List (Page × Leaf) := ps.flatMap fun p => p.leaves.map fun L => (p, L)

/-- the leaves of the pages (contiguous) placed from their first node on -/
def place (sel : Bool) (C : Cst) (P0 P1 P2 P3 : Nat) (ps : List Page) : Nat :=
  (bld sel C P0 P1 P2 P3 24 (pairs ps).length (pairs ps)).1.1

/-- the threshold word of pages: slots gb .. gb + st - 1 of the placed leaves (first node L0 at most gb) -/
def asm (sel : Bool) (C : Cst) (L0 gb st : Nat) (ps : List Page) : Nat :=
  withP fun P0 P1 P2 P3 => (place sel C P0 P1 P2 P3 ps >>> (96 * (gb - L0))) &&& lowMask (96 * st)

/-- a group word from slice words (word, first node of the slice; L0 at most every first node and at most gb):
    slots gb .. gb + st - 1 -/
def cat (L0 gb st : Nat) (ws : List (Nat × Nat)) : Nat :=
  ((ws.foldl (fun (acc : Nat) (w : Nat × Nat) => acc + (w.1 <<< (96 * (w.2 - L0)))) 0) >>> (96 * (gb - L0))) &&&
    lowMask (96 * st)

/-! ### Compact page data -/

/-- a compact page: b, il, iu - il, adlo, adhi - adlo, nz, the leaf lengths -/
structure PC where
  b : Nat
  il : Int
  diu : Int
  adlo : Int
  dad : Int
  nz : Nat
  lens : List Nat

/-- the leaf at node s of length n (node 0 and node N are single leaves without hi resp. lo lanes) -/
def mkL (N s n : Nat) : Leaf := ⟨s, n, Nat.log2 n + 1, if s = N then 0 else n, if s = 0 then 1 else 0⟩

def leavesOf (N : Nat) : Nat → List Nat → List Leaf
  | _, [] => []
  | s, n :: ns => mkL N s n :: leavesOf N (s + n) ns

/-- the pages from the first page bound a and the first node s on -/
def unpack (N : Nat) : Nat → Nat → List PC → List Page
  | _, _, [] => []
  | a, s, c :: cs => ⟨a, c.b, c.il, c.il + c.diu, c.adlo, c.adlo + c.dad, c.nz, leavesOf N s c.lens⟩ ::
      unpack N c.b (s + c.lens.foldl (· + ·) 0) cs

end Thr

end

end Pilot
