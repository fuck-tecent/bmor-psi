import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.MEngine
-- MEngineB (agent L2, merge_engine.py): continuation of the merged engine (split at
-- module granularity to keep every file under 118 KiB).

-- ======== ChainB ========
-- Pilot engine ChainB (agent L3, round 13): generic unpadded character chain of the U design for any coefficient
-- ring Z[z]/Phi_n given by a bilinear scheme (Gauss = Phi_4, Cyc5, Cyc10, Cyc12, Cyc20, Cyc9, Cyc18; power basis,
-- coordinates of every root of unity in -1, 0, 1).  Semantics: _work/leanL/ENGINE_SEMANTICS.md section 17.1.
-- Mirror: _work/leanL/chainb.py (literal traced transliteration, checked against the class-domain chain);
-- schemes: _work/leanL/schemes.py (Karatsuba forms, reduction mod Phi_n, structure-tensor identity checked).
--
-- A ring element is a list of r coordinate words, each a residue mod p = 2^(m w) of a truncated lane polynomial
-- (the E K words of ChainU, section 14; one data slot per lane, signed lanes, no fold).  A scheme (fs, os) has
-- forms f_j over the coordinates and output forms g_c over the products: P_j = f_j(x) f_j(y) mod p and
-- z_c = sum_j g_cj P_j mod p is coordinate c of x y in Z[z]/Phi_n, lane-wise truncated to m lanes, when
--   sum_j g_cj f_j(i) f_j(i2) = coordinate c of z^(i + i2) mod Phi_n   for all i, i2, c  (scheme identity).
-- A form is a list of terms (index, coefficient, negative).  Products are masked mod p, so no carry hypothesis
-- is needed anywhere; a lane is read back by ChainU.decodeB, exact when |lane| < 2^(w-1) (T check: w >= B + 1).
-- The chain is chainE with the Eisenstein product replaced by the scheme product: the same product graph, kept
-- lengths (m2 .. m7 = T lengths) and offsets (c5, c7 at offset 1).  chainB2 / chainB3 / chainB47 split it so that
-- a large family (Cyc20 at q = 25, Cyc9 / Cyc18 at q = 27) can keep c2 in a box between modules.
namespace Pilot

noncomputable section

namespace ChainB

/-- a bilinear scheme: forms fs (used on both factors) and output forms os over the products -/
structure Sch where
  fs : List (List (Nat × Nat × Bool))
  os : List (List (Nat × Nat × Bool))

/-- evaluate every element of the list once, in order, then continue with the list -/
def strictL {α : Type} : List Nat → (List Nat → α) → α
  | [], k => k []
  | x :: xs, k => natStrict x fun v => strictL xs fun vs => k (v :: vs)

/-- sum of a list (no + 0) -/
def lsum1 : List Nat → Nat
  | [] => 0
  | [x] => x
  | x :: xs => x + lsum1 xs

/-- value c x_i of a term (no multiplication when c = 1) -/
def tval (xs : List Nat) (t : Nat × Nat × Bool) : Nat := ChainH.kmul (xs.getD t.1 0) t.2.1

/-- the form is one positive term with coefficient 1 -/
def single : List (Nat × Nat × Bool) → Bool
  | [(_, c, n)] => c == 1 && !n
  | _ => false

/-- signed linear form mod p (l = p - 1): a single term (i, 1, +) is x_i itself; a form without negative terms
    is the plain sum (a representative mod p, not masked); otherwise
    ((sum of the positive terms) + (sum of the negative coefficients) p - (sum of the negative terms)) AND l,
    which does not underflow when every x_i used by a negative term is below p -/
def lin (p l : Nat) (xs : List Nat) (ts : List (Nat × Nat × Bool)) : Nat :=
  bif single ts then xs.getD ((ts.headD (0, 0, false)).1) 0
  else match ts.filter (fun t => t.2.2) with
    | [] => lsum1 (ts.map (tval xs))
    | ns => ((lsum1 ((ts.filter (fun t => !t.2.2)).map (tval xs)) + lsum1 (ns.map (fun t => t.2.1)) * p) -
              lsum1 (ns.map (tval xs))) &&& l

/-- scheme product mod p: P_j = (f_j(xs) f_j(ys)) AND l, outputs g_c(P) -/
def bmul {α : Type} (p l : Nat) (s : Sch) (xs ys : List Nat) (k : List Nat → α) : α :=
  strictL (s.fs.map (fun f => (lin p l xs f * lin p l ys f) &&& l)) fun ps =>
  strictL (s.os.map (lin p l ps)) k

/-- scheme square mod p: P_j = f_j(xs)^2 AND l, outputs g_c(P) -/
def bsq {α : Type} (p l : Nat) (s : Sch) (xs : List Nat) (k : List Nat → α) : α :=
  strictL (s.fs.map (fun f => natStrict (lin p l xs f) fun v => (v * v) &&& l)) fun ps =>
  strictL (s.os.map (lin p l ps)) k

/-- level 2: c2 = P0 W + (R1 R1) <<< w (mod 2^(m2 w)) -/
def chainB2 {α : Type} (w m2 : Nat) (s : Sch) (P0 W R1 : List Nat) (k : List Nat → α) : α :=
  natStrict (1 <<< (m2 * w)) fun p2 =>
  natStrict (p2 - 1) fun l2 =>
  bmul p2 l2 s P0 W fun a =>
  bsq p2 l2 s R1 fun b =>
  strictL (List.zipWith (fun x y => (x + (y <<< w)) &&& l2) a b) k

/-- level 3 from c2: c3 = (c2 mod 2^(m3 w)) Am (mod 2^(m3 w)) -/
def chainB3 {α : Type} (w m3 : Nat) (s : Sch) (c2 Am : List Nat) (k : List Nat → α) : α :=
  natStrict (1 <<< (m3 * w)) fun p3 =>
  natStrict (p3 - 1) fun l3 =>
  strictL (c2.map (fun x => x &&& l3)) fun d3 =>
  bmul p3 l3 s d3 Am k

/-- levels 4 .. 7 from c2: d4 = c2 mod 2^(m4 w), c4 = d4^2, c5 = c4 (A <<< w), c6 = c4 d4, c7 = c5 d4 (each
    factor truncated to the kept length of its result first, as chainE) -/
def chainB47 {α : Type} (w m4 m5 m6 m7 : Nat) (s : Sch) (c2 A : List Nat)
    (k : List Nat → List Nat → List Nat → List Nat → α) : α :=
  natStrict (1 <<< (m4 * w)) fun p4 =>
  natStrict (p4 - 1) fun l4 =>
  natStrict (1 <<< (m5 * w)) fun p5 =>
  natStrict (p5 - 1) fun l5 =>
  natStrict (1 <<< (m6 * w)) fun p6 =>
  natStrict (p6 - 1) fun l6 =>
  natStrict (1 <<< (m7 * w)) fun p7 =>
  natStrict (p7 - 1) fun l7 =>
  strictL (c2.map (fun x => x &&& l4)) fun d4 =>
  bsq p4 l4 s d4 fun c4 =>
  strictL (A.map (fun x => x <<< w)) fun As =>
  bmul p5 l5 s c4 As fun c5 =>
  strictL (c4.map (fun x => x &&& l6)) fun e4 =>
  strictL (d4.map (fun x => x &&& l6)) fun e2 =>
  bmul p6 l6 s e4 e2 fun c6 =>
  strictL (c5.map (fun x => x &&& l7)) fun f5 =>
  strictL (d4.map (fun x => x &&& l7)) fun f2 =>
  bmul p7 l7 s f5 f2 fun c7 =>
  k c4 c5 c6 c7

/-- the whole chain; outputs level-major: the r coordinates of c2, then c3, .., c7 (as chainE: re, im per level) -/
def chainB {α : Type} (w m2 m3 m4 m5 m6 m7 : Nat) (s : Sch) (P0 W R1 A Am : List Nat) (k : List Nat → α) : α :=
  chainB2 w m2 s P0 W R1 fun c2 =>
  chainB3 w m3 s c2 Am fun c3 =>
  chainB47 w m4 m5 m6 m7 s c2 A fun c4 c5 c6 c7 =>
  k (c2 ++ c3 ++ c4 ++ c5 ++ c6 ++ c7)

/-- synthetic order-1 coordinate lists for probes: coordinate i = ChainU.synthU lw S P (c0 + i), i < r -/
def synthB {α : Type} (lw S P c0 : Nat) : Nat → List Nat → List Nat → List Nat → List Nat → List Nat →
    (List Nat → List Nat → List Nat → List Nat → List Nat → α) → α
  | 0, a, b, c, d, e, k => k a.reverse b.reverse c.reverse d.reverse e.reverse
  | n + 1, a, b, c, d, e, k => ChainU.synthU lw S P (c0 + a.length) fun x0 x1 x2 x3 x4 =>
      synthB lw S P c0 n (x0 :: a) (x1 :: b) (x2 :: c) (x3 :: d) (x4 :: e) k

end ChainB

end

end Pilot

-- ======== ChainPX ========
-- Pilot engine ChainPX (agent L3, round 13): the missing P-design chains (ENGINE_SEMANTICS 17.2 - 17.4).
-- Mirror: _work/leanL/chainpx.py (literal traced transliteration; algebra checked against the direct chain in
-- O[y]/(y^h - tau)[x] on random data, O = Z[i] or Z[om]).
--   chainCX eis tau : complex P words over O = Z[i] (eis = false) or Z[om] (eis = true, om^2 = -1 - om) with the
--                     fold y^h = tau, tau code 0: 1, 1: -1, 2: i or om, 3: -i or om^2.  The fold is the
--                     premultiplication of every y factor by kappa = 2^(h w) + tau (tau = 1: kappa = cm, today).
--                     Same level graph, offsets, lengths and biased extraction as ChainH.chainC; every product is a
--                     karaX step (no special 2-product squares).  Eisenstein Karatsuba with a bounded third form:
--                     (a + b om)(c + d om) = (ac - bd) + (ac - (a - b)(c - d)) om.
--   chainRc c       : ChainH.chainR with the fold constant c as a parameter (c = cm h w is chainR; c = 2^(h w) - 1
--                     is the scalar twist y^h = -1).
--   chainGs, chainRt: q = 69 cap fix, chainG / chainR with the level-3 product split / truncated; the outputs are
--                     bit-identical to chainG / chainR (the products agree modulo 2^(m3 lb) and mh3 < 2^(m3 lb)).
namespace Pilot

noncomputable section

namespace ChainPX

open ChainH

/-- negacyclic fold constant 2^(h w) - 1 -/
def cn (h w : Nat) : Nat := (1 <<< (h * w)) - 1

/-- third Karatsuba form of two's complement words a, b (b masked below p): a + b (Gauss) or a + p - b (Eisenstein) -/
def xthird (eis : Bool) (p a b : Nat) : Nat := bif eis then (a + p) - b else a + b

/-- Karatsuba step over O: x = (x0, x1, x2) two's complement words of (re, im, third form), y = (y0, y1, y2)
    premultiplied factors with signs s; continuation gets the biased (re, im) of x y at the fold (ms, mh, cd).
    Gauss: re = f1 - f2, im = f3 - f1 - f2 (= ChainH.kara).  Eisenstein: re = f1 - f2, im = f1 - f3. -/
def karaX {α : Type} (eis : Bool) (ms mh cd x0 x1 x2 y0 y1 y2 : Nat) (s1 s2 s3 : Bool) (k : Nat → Nat → α) : α :=
  natStrict ((x0 * y0 + ms) &&& mh) fun f1 =>
  natStrict ((x1 * y1 + ms) &&& mh) fun f2 =>
  natStrict ((x2 * y2 + ms) &&& mh) fun f3 =>
  natStrict (comb cd 0 false [(s1, f1), (!s2, f2)]) fun re =>
  natStrict (bif eis then comb cd 0 false [(s1, f1), (!s3, f3)] else comb cd 0 false [(s3, f3), (!s1, f1), (!s2, f2)])
    fun im =>
  k re im

/-- the three premultiplied factors y kappa (re, im, third form) of the two's complement pair (c, d), both below p,
    modulo p; sh = h w; kappa = 2^sh + tau.  tau 0, 1: scalar 2^sh + 1, 2^sh - 1.  tau 2: Gauss i: y kappa =
    (c 2^sh - d) + (d 2^sh + c) i, third (c + d) 2^sh + (c - d); Eisenstein om: (c 2^sh - d) + (d 2^sh + c - d) om,
    third (c - d) 2^sh - c.  tau 3: Gauss -i: (c 2^sh + d) + (d 2^sh - c) i, third (c + d) 2^sh + (d - c);
    Eisenstein om^2: (c 2^sh + d - c) + (d 2^sh - c) om, third (c - d) 2^sh + d. -/
def premul {α : Type} (eis : Bool) (tau sh p c d : Nat) (k : Nat → Nat → Nat → α) : α :=
  natStrict (xthird eis p c d) fun x =>
  match tau with
  | 0 => natStrict ((1 <<< sh) + 1) fun q => k (c * q) (d * q) (x * q)
  | 1 => natStrict ((1 <<< sh) - 1) fun q => k (c * q) (d * q) (x * q)
  | 2 => bif eis then k (((c <<< sh) + p) - d) (((d <<< sh) + c + p) - d) (((x <<< sh) + p) - c)
         else k (((c <<< sh) + p) - d) ((d <<< sh) + c) (((x <<< sh) + c + p) - d)
  | _ => bif eis then k (((c <<< sh) + d + p) - c) (((d <<< sh) + p) - c) ((x <<< sh) + d)
         else k ((c <<< sh) + d) (((d <<< sh) + p) - c) (((x <<< sh) + d + p) - c)

/-- order-1 words of one complex coordinate pair (all >= 0, signs in XSg): x forms of P0 and R1 (re, im, third)
    and the premultiplied y forms of W (W kappa), R1 (R1 kappa 2^lb), A (A kappa 2^lb), Am (Am kappa) -/
structure XOps where
  P0r : Nat
  P0i : Nat
  P0x : Nat
  R1r : Nat
  R1i : Nat
  R1x : Nat
  Wr : Nat
  Wi : Nat
  Wx : Nat
  Rr : Nat
  Ri : Nat
  Rx : Nat
  Ar : Nat
  Ai : Nat
  Ax : Nat
  Mr : Nat
  Mi : Nat
  Mx : Nat

structure XSg where
  P0r : Bool
  P0i : Bool
  P0x : Bool
  R1r : Bool
  R1i : Bool
  R1x : Bool
  Wr : Bool
  Wi : Bool
  Wx : Bool
  Rr : Bool
  Ri : Bool
  Rx : Bool
  Ar : Bool
  Ai : Bool
  Ax : Bool
  Mr : Bool
  Mi : Bool
  Mx : Bool

/-- levels 2 and 3 of chainCX: continuation gets V re2, V im2 (two's complement) and the biased re3, im3; the fold
    of these levels is carried by the premultiplied order-1 y forms, so tau does not occur -/
def chainCX23 {α : Type} (eis : Bool) (cs : CS) (o : XOps) (g : XSg) (k : Nat → Nat → Nat → Nat → α) : α :=
  natStrict ((o.P0r * o.Wr + cs.ms2) &&& cs.mh2) fun f1 =>
  natStrict ((o.P0i * o.Wi + cs.ms2) &&& cs.mh2) fun f2 =>
  natStrict ((o.P0x * o.Wx + cs.ms2) &&& cs.mh2) fun f3 =>
  natStrict ((o.R1r * o.Rr + cs.ms2) &&& cs.mh2) fun g1 =>
  natStrict ((o.R1i * o.Ri + cs.ms2) &&& cs.mh2) fun g2 =>
  natStrict ((o.R1x * o.Rx + cs.ms2) &&& cs.mh2) fun g3 =>
  natStrict (comb cs.cd2 cs.p22 true [(sx g.P0r g.Wr, f1), (!(sx g.P0i g.Wi), f2), (sx g.R1r g.Rr, g1),
    (!(sx g.R1i g.Ri), g2)]) fun vr2 =>
  natStrict (bif eis then comb cs.cd2 cs.p22 true [(sx g.P0r g.Wr, f1), (!(sx g.P0x g.Wx), f3), (sx g.R1r g.Rr, g1),
      (!(sx g.R1x g.Rx), g3)]
    else comb cs.cd2 cs.p22 true [(sx g.P0x g.Wx, f3), (!(sx g.P0r g.Wr), f1), (!(sx g.P0i g.Wi), f2),
      (sx g.R1x g.Rx, g3), (!(sx g.R1r g.Rr), g1), (!(sx g.R1i g.Ri), g2)]) fun vi2 =>
  natStrict (xthird eis cs.p22 vr2 (vi2 &&& cs.lm2)) fun vx2 =>
  karaX eis cs.ms2 cs.mh3 cs.cd3 vr2 vi2 vx2 o.Mr o.Mi o.Mx g.Mr g.Mi g.Mx fun re3 im3 =>
  k vr2 vi2 re3 im3

/-- levels 4 .. 7 of chainCX from V re2, V im2 and the premultiplied A forms (Ar, Ai, Ax) with signs (sr, si, sx3):
    continuation gets the biased [re4, im4, .., re7, im7] -/
def chainCX47 {α : Type} (eis : Bool) (tau h : Nat) (cs : CS) (w vr2 vi2 Ar Ai Ax : Nat) (sr si sx3 : Bool)
    (k : List Nat → α) : α :=
  natStrict (vr2 &&& cs.lm4) fun vr4 =>
  natStrict (vi2 &&& cs.lm4) fun vi4 =>
  natStrict (xthird eis cs.p24 vr4 vi4) fun vx4 =>
  premul eis tau (h * w) cs.p24 vr4 vi4 fun y0 y1 y2 =>
  karaX eis cs.ms2 cs.mh4 cs.cd4 vr4 vi4 vx4 y0 y1 y2 true true true fun re4 im4 =>
  natStrict (re4 + cs.k24) fun wr4 =>
  natStrict (im4 + cs.k24) fun wi4 =>
  natStrict (xthird eis cs.p24 wr4 (wi4 &&& cs.lm4)) fun wx4 =>
  karaX eis cs.ms2 cs.mh5 cs.cd5 wr4 wi4 wx4 Ar Ai Ax sr si sx3 fun re5 im5 =>
  natStrict (vr4 &&& cs.lm6) fun yr6 =>
  natStrict (vi4 &&& cs.lm6) fun yi6 =>
  premul eis tau (h * w) cs.p26 yr6 yi6 fun z0 z1 z2 =>
  karaX eis cs.ms6 cs.mh6 cs.cd6 (wr4 &&& cs.lm6) (wi4 &&& cs.lm6) (wx4 &&& cs.lm6) z0 z1 z2 true true true
    fun re6 im6 =>
  natStrict ((re5 &&& cs.mh7) + cs.k27) fun xr7 =>
  natStrict ((im5 &&& cs.mh7) + cs.k27) fun xi7 =>
  natStrict (xthird eis cs.p27 xr7 (xi7 &&& cs.lm7)) fun xx7 =>
  premul eis tau (h * w) cs.p27 (yr6 &&& cs.lm7) (yi6 &&& cs.lm7) fun u0 u1 u2 =>
  karaX eis cs.ms6 cs.mh7 cs.cd7 xr7 xi7 xx7 u0 u1 u2 true true true fun re7 im7 =>
  k [re4, im4, re5, im5, re6, im6, re7, im7]

/-- complex chain over O with the fold y^h = tau: outputs [V re2, V im2, re3, im3, .., re7, im7] (two's complement
    at level 2, biased after), as ChainH.chainC; the composition of chainCX23 and chainCX47 (a box boundary may sit
    between them, V re2 and V im2 stored) -/
def chainCX {α : Type} (eis : Bool) (tau h : Nat) (cs : CS) (w : Nat) (o : XOps) (g : XSg) (k : List Nat → α) : α :=
  chainCX23 eis cs o g fun vr2 vi2 re3 im3 =>
  chainCX47 eis tau h cs w vr2 vi2 o.Ar o.Ai o.Ax g.Ar g.Ai g.Ax fun r =>
  k ([vr2, vi2, re3, im3] ++ r)

/-- ChainH.chainR with the fold constant c as a parameter (chainR h cs w = chainRc (cm h w) cs w) -/
def chainRc {α : Type} (c : Nat) (cs : CS) (w : Nat) (negPW : Bool) (P0 Wc R1 R1cT AcT Amc : Nat)
    (k : List Nat → α) : α :=
  natStrict (P0 * Wc) fun zp =>
  natStrict (R1 * R1cT) fun zq =>
  natStrict (((bif negPW then (zq + cs.p22) - (zp &&& cs.lm2) else zp + zq) + cs.ms2) &&& cs.mh2) fun f2 =>
  natStrict (f2 + cs.k22) fun v2 =>
  natStrict ((v2 * Amc + cs.ms2) &&& cs.mh3) fun f3 =>
  natStrict (v2 &&& cs.lm4) fun v24 =>
  natStrict ((v24 * (v24 * c) + cs.ms2) &&& cs.mh4) fun f4 =>
  natStrict (f4 + cs.k24) fun v4 =>
  natStrict ((v4 * AcT + cs.ms2) &&& cs.mh5) fun f5 =>
  natStrict (v24 &&& cs.lm6) fun v26 =>
  natStrict (((v4 &&& cs.lm6) * (v26 * c) + cs.ms6) &&& cs.mh6) fun f6 =>
  natStrict (((f5 &&& cs.mh7) + cs.k27) * ((v26 &&& cs.lm7) * c) + cs.ms6 &&& cs.mh7) fun f7 =>
  k [f2, f3, f4, f5, f6, f7]

/-- ChainH.chainG with the level-3 product split at s lanes (lane width lb = 2 h w, m3 kept lanes):
    f3 = ((f2 AND mh3) (Amc AND low s lanes) + ((f2 AND mh3 >>> s lb) (Amc >>> s lb)) <<< s lb) AND mh3 -/
def chainGs {α : Type} (h : Nat) (cu : CU) (w m3 s : Nat) (P0 Wc R1 R1cT AcT Amc : Nat) (k : List Nat → α) : α :=
  natStrict ((P0 * Wc + R1 * R1cT) &&& cu.mh2) fun f2 =>
  natStrict (s * (2 * h * w)) fun sb =>
  natStrict (f2 &&& cu.mh3) fun f2a =>
  natStrict (f2 &&& (cu.mh3 >>> sb)) fun f2b =>
  natStrict (((f2a * (Amc &&& lowMask sb) + ((f2b * (Amc >>> sb)) <<< sb))) &&& cu.mh3) fun f3 =>
  natStrict (f2 &&& cu.mh4) fun f24 =>
  natStrict ((f24 * (f24 * cm h w)) &&& cu.mh4) fun f4 =>
  natStrict ((f4 * AcT) &&& cu.mh5) fun f5 =>
  natStrict (f24 &&& cu.mh6) fun f26 =>
  natStrict (((f4 &&& cu.mh6) * (f26 * cm h w)) &&& cu.mh6) fun f6 =>
  natStrict (((f5 &&& cu.mh7) * ((f26 &&& cu.mh7) * cm h w)) &&& cu.mh7) fun f7 =>
  k [f2, f3, f4, f5, f6, f7]

/-- ChainH.chainR with the level-3 factor v2 truncated to m3 lanes first (lb = 2 h w) -/
def chainRt {α : Type} (h : Nat) (cs : CS) (w m3 : Nat) (negPW : Bool) (P0 Wc R1 R1cT AcT Amc : Nat)
    (k : List Nat → α) : α :=
  natStrict (P0 * Wc) fun zp =>
  natStrict (R1 * R1cT) fun zq =>
  natStrict (((bif negPW then (zq + cs.p22) - (zp &&& cs.lm2) else zp + zq) + cs.ms2) &&& cs.mh2) fun f2 =>
  natStrict (f2 + cs.k22) fun v2 =>
  natStrict (((v2 &&& lowMask (m3 * (2 * h * w))) * Amc + cs.ms2) &&& cs.mh3) fun f3 =>
  natStrict (v2 &&& cs.lm4) fun v24 =>
  natStrict ((v24 * (v24 * cm h w) + cs.ms2) &&& cs.mh4) fun f4 =>
  natStrict (f4 + cs.k24) fun v4 =>
  natStrict ((v4 * AcT + cs.ms2) &&& cs.mh5) fun f5 =>
  natStrict (v24 &&& cs.lm6) fun v26 =>
  natStrict (((v4 &&& cs.lm6) * (v26 * cm h w) + cs.ms6) &&& cs.mh6) fun f6 =>
  natStrict (((f5 &&& cs.mh7) + cs.k27) * ((v26 &&& cs.lm7) * cm h w) + cs.ms6 &&& cs.mh7) fun f7 =>
  k [f2, f3, f4, f5, f6, f7]

end ChainPX

end

end Pilot

-- ======== CheckP ========
-- CheckP (agent L4, round 14): the generic P-design consumer bodies (single source, as Check95.bodyC) and the
-- chain-once extract records of the P and U designs (ENGINE_SEMANTICS 18).  Mirror: _work/leanL/checkp.py
-- (literal traced transliteration; real-data check against the class-domain chain).
--   bodyCX eis tau h w cs g re im k : one complex P word (re, im : stored order-1 words, sign-magnitude, signs in g)
--       through ChainPX.chainCX; x forms of P0 and R1 (re, im, third by ssum); premultiplied y forms of W, R1 2^lb,
--       A 2^lb and Am by yforms (tau 0 / 1: times the scalar fold constant cm / cn; tau 2 / 3: ssum of (|H| <<< h w)
--       and |L| as in the ChainPX.premul doc comment); k gets the certificate Bool (every stored word and every
--       derived form is >= 1, so every baked sign is right) and the 12 outputs.  bodyCX = bodyCX23 then bodyCX47.
--   bodyR / bodyRt : one real P word (chainRc with c = cm or cn; q = 69 chainRt), bodyGT / bodyGTs: G (+ q = 69
--       chainGs) and T chains, k gets the checks (T words 0, G digits below 2^b, words >= 1) and the G outputs.
--   Records: withChk E ok x = x + (0 or 1) 2^E (the extract x below 2^E, the check bit above), ckTop E v = nothing
--       above bit E (the cheap decide of every extract box); the P extracts are NodesP.extP of the outputs (level-2
--       chainCX outputs biased first, bias2), the U extracts NodesU.extT / extC.  A split chainCX box stores V re2,
--       V im2 truncated to m4 lanes above its extract (rec23; chainCX47 reads them through vr2 AND lm4).
namespace Pilot

noncomputable section

namespace CheckP

open ChainH ChainPX WordsP Check95 NodesU NodesP

/-- signs of one complex P word: the 10 stored words (r, i), the x third forms of P0 and R1 (x), the signs of
    re + im (s) and re - im (d) of W, R1, A, Am, and the twisted y forms (yr, yi, yx; tau 2 and 3 only) -/
structure CXSg where
  P0r : Bool
  P0i : Bool
  Wr : Bool
  Wi : Bool
  Rr : Bool
  Ri : Bool
  Ar : Bool
  Ai : Bool
  Mr : Bool
  Mi : Bool
  P0x : Bool
  Rx : Bool
  Ws : Bool
  Wd : Bool
  Rs : Bool
  Rd : Bool
  As : Bool
  Ad : Bool
  Ms : Bool
  Md : Bool
  Wyr : Bool
  Wyi : Bool
  Wyx : Bool
  Ryr : Bool
  Ryi : Bool
  Ryx : Bool
  Ayr : Bool
  Ayi : Bool
  Ayx : Bool
  Myr : Bool
  Myi : Bool
  Myx : Bool

/-- x shifted by t bits, no op when t = 0 -/
def shl0 (t x : Nat) : Nat := bif t == 0 then x else x <<< t

/-- the third form of a sign-magnitude pair: |re + im| (Gauss) or |re - im| (Eisenstein), sign sx baked -/
def xform (eis sa sb sx : Bool) (a b : Nat) : Nat := ssum sa (bif eis then !sb else sb) sx a b

/-- the scalar fold constant: 2^(h w) - 1 for tau code 1, else 2^(h w) + 1 -/
def foldC (tau h w : Nat) : Nat := bif tau == 1 then cn h w else cm h w

/-- premultiplied order-1 y forms (re, im, third) of one kind (magnitudes a, b with signs sa, sb) for the fold
    y^h = tau (kappa = 2^sh + tau), shifted by t bits; c = foldC (tau 0, 1).  ss, sd: signs of re + im and re - im;
    yr, yi, yx: signs of the twisted forms (tau 2, 3).  tau 0, 1: (a c, b c, x c) 2^t with x = xform.  tau 2 (Gauss i:
    (re 2^sh - im, im 2^sh + re, (re + im) 2^sh + (re - im)); Eisenstein om: (re 2^sh - im, im 2^sh + (re - im),
    (re - im) 2^sh - re)), tau 3 (Gauss -i: (re 2^sh + im, im 2^sh - re, (re + im) 2^sh + (im - re)); Eisenstein
    om^2: (re 2^sh + (im - re), im 2^sh - re, (re - im) 2^sh + im)), each an ssum of (|H| <<< sh) and |L|.
    Continuation: the three forms and the Bool that every derived form is >= 1. -/
def yforms {α : Type} (eis : Bool) (tau sh t c : Nat) (sa sb ss sd yr yi yx : Bool) (a b : Nat)
    (k : Nat → Nat → Nat → Bool → α) : α :=
  match tau with
  | 0 => natStrict (xform eis sa sb (bif eis then sd else ss) a b) fun x =>
         natStrict (shl0 t c) fun ct => k (a * ct) (b * ct) (x * ct) (Nat.ble 1 x)
  | 1 => natStrict (xform eis sa sb (bif eis then sd else ss) a b) fun x =>
         natStrict (shl0 t c) fun ct => k (a * ct) (b * ct) (x * ct) (Nat.ble 1 x)
  | 2 => natStrict (ssum sa (!sb) sd a b) fun M =>
         bif eis then
           natStrict (ssum sa (!sb) yr (a <<< sh) b) fun u0 =>
           natStrict (ssum sb sd yi (b <<< sh) M) fun u1 =>
           natStrict (ssum sd (!sa) yx (M <<< sh) a) fun u2 =>
           k (shl0 t u0) (shl0 t u1) (shl0 t u2) (Nat.ble 1 M && Nat.ble 1 u0 && Nat.ble 1 u1 && Nat.ble 1 u2)
         else
           natStrict (ssum sa sb ss a b) fun P =>
           natStrict (ssum sa (!sb) yr (a <<< sh) b) fun u0 =>
           natStrict (ssum sb sa yi (b <<< sh) a) fun u1 =>
           natStrict (ssum ss sd yx (P <<< sh) M) fun u2 =>
           k (shl0 t u0) (shl0 t u1) (shl0 t u2)
             (Nat.ble 1 M && Nat.ble 1 P && Nat.ble 1 u0 && Nat.ble 1 u1 && Nat.ble 1 u2)
  | _ => natStrict (ssum sa (!sb) sd a b) fun M =>
         bif eis then
           natStrict (ssum sa (!sd) yr (a <<< sh) M) fun u0 =>
           natStrict (ssum sb (!sa) yi (b <<< sh) a) fun u1 =>
           natStrict (ssum sd sb yx (M <<< sh) b) fun u2 =>
           k (shl0 t u0) (shl0 t u1) (shl0 t u2) (Nat.ble 1 M && Nat.ble 1 u0 && Nat.ble 1 u1 && Nat.ble 1 u2)
         else
           natStrict (ssum sa sb ss a b) fun P =>
           natStrict (ssum sa sb yr (a <<< sh) b) fun u0 =>
           natStrict (ssum sb (!sa) yi (b <<< sh) a) fun u1 =>
           natStrict (ssum ss (!sd) yx (P <<< sh) M) fun u2 =>
           k (shl0 t u0) (shl0 t u1) (shl0 t u2)
             (Nat.ble 1 M && Nat.ble 1 P && Nat.ble 1 u0 && Nat.ble 1 u1 && Nat.ble 1 u2)

/-- the chain sign of a y form: the stored sign (tau 0, 1) or the twisted one (tau 2, 3) -/
def tw (tau : Nat) (a b : Bool) : Bool := bif Nat.blt tau 2 then a else b

/-- the sign of the third y form at tau 0, 1: re + im (Gauss) or re - im (Eisenstein) -/
def thd (eis s d : Bool) : Bool := bif eis then d else s

/-- the XSg signs of chainCX from the word signs -/
def xsgOf (eis : Bool) (tau : Nat) (g : CXSg) : XSg :=
  ⟨g.P0r, g.P0i, g.P0x, g.Rr, g.Ri, g.Rx,
   tw tau g.Wr g.Wyr, tw tau g.Wi g.Wyi, tw tau (thd eis g.Ws g.Wd) g.Wyx,
   tw tau g.Rr g.Ryr, tw tau g.Ri g.Ryi, tw tau (thd eis g.Rs g.Rd) g.Ryx,
   tw tau g.Ar g.Ayr, tw tau g.Ai g.Ayi, tw tau (thd eis g.As g.Ad) g.Ayx,
   tw tau g.Mr g.Myr, tw tau g.Mi g.Myi, tw tau (thd eis g.Ms g.Md) g.Myx⟩

/-- levels 2 and 3 of a complex P word: order-1 forms of P0, R1, W, Am (the A fields of the XOps are unused by
    chainCX23 and set to 0); k gets the certificate Bool of these forms and of the 8 stored words other than A,
    then V re2, V im2 (two's complement) and the biased re3, im3 -/
def bodyCX23 {α : Type} (eis : Bool) (tau h w : Nat) (cs : CS) (g : CXSg) (re im : WR)
    (k : Bool → Nat → Nat → Nat → Nat → α) : α :=
  natStrict (foldC tau h w) fun c =>
  natStrict (xform eis g.P0r g.P0i g.P0x re.P0 im.P0) fun P0x =>
  natStrict (xform eis g.Rr g.Ri g.Rx re.R1 im.R1) fun R1x =>
  yforms eis tau (h * w) 0 c g.Wr g.Wi g.Ws g.Wd g.Wyr g.Wyi g.Wyx re.W im.W fun Wr Wi Wx okW =>
  yforms eis tau (h * w) (2 * h * w) c g.Rr g.Ri g.Rs g.Rd g.Ryr g.Ryi g.Ryx re.R1 im.R1 fun Rr Ri Rx okR =>
  yforms eis tau (h * w) 0 c g.Mr g.Mi g.Ms g.Md g.Myr g.Myi g.Myx re.Am im.Am fun Mr Mi Mx okM =>
  chainCX23 eis cs ⟨re.P0, im.P0, P0x, re.R1, im.R1, R1x, Wr, Wi, Wx, Rr, Ri, Rx, 0, 0, 0, Mr, Mi, Mx⟩
    (xsgOf eis tau g) fun vr2 vi2 re3 im3 =>
  k ([re.P0, im.P0, re.W, im.W, re.R1, im.R1, re.Am, im.Am, P0x, R1x].all (fun x => Nat.ble 1 x) &&
     okW && okR && okM) vr2 vi2 re3 im3

/-- levels 4 .. 7 of a complex P word from V re2, V im2 (read through AND lm4): order-1 forms of A; k gets the
    certificate Bool of the A words and forms and the biased [re4, im4, .., re7, im7] -/
def bodyCX47 {α : Type} (eis : Bool) (tau h w : Nat) (cs : CS) (g : CXSg) (re im : WR) (vr2 vi2 : Nat)
    (k : Bool → List Nat → α) : α :=
  natStrict (foldC tau h w) fun c =>
  yforms eis tau (h * w) (2 * h * w) c g.Ar g.Ai g.As g.Ad g.Ayr g.Ayi g.Ayx re.A im.A fun Ar Ai Ax okA =>
  chainCX47 eis tau h cs w vr2 vi2 Ar Ai Ax (tw tau g.Ar g.Ayr) (tw tau g.Ai g.Ayi) (tw tau (thd eis g.As g.Ad) g.Ayx)
    fun r =>
  k (Nat.ble 1 re.A && Nat.ble 1 im.A && okA) r

/-- one complex P word through chainCX (= bodyCX23 then bodyCX47): k gets the certificate Bool and the outputs
    [V re2, V im2, re3, im3, .., re7, im7] -/
def bodyCX {α : Type} (eis : Bool) (tau h w : Nat) (cs : CS) (g : CXSg) (re im : WR) (k : Bool → List Nat → α) : α :=
  bodyCX23 eis tau h w cs g re im fun ok1 vr2 vi2 re3 im3 =>
  bodyCX47 eis tau h w cs g re im vr2 vi2 fun ok2 r =>
  k (ok1 && ok2) ([vr2, vi2, re3, im3] ++ r)

/-- one real P word (nonnegative stored words; negPW: P0 and W carry opposite signs) through chainRc with the fold
    constant of tau (cm or cn): k gets the certificate Bool (every word >= 1) and the biased outputs f2 .. f7 -/
def bodyR {α : Type} (tau h w : Nat) (cs : CS) (negPW : Bool) (x : WR) (k : Bool → List Nat → α) : α :=
  natStrict (foldC tau h w) fun c =>
  natStrict (c <<< (2 * h * w)) fun ct =>
  chainRc c cs w negPW x.P0 (x.W * c) x.R1 (x.R1 * ct) (x.A * ct) (x.Am * c) fun F =>
  k (x.toList.all (fun v => Nat.ble 1 v)) F

/-- the same with chainRt (q = 69: level-3 factor truncated to m3 lanes; tau = 1) -/
def bodyRt {α : Type} (h w m3 : Nat) (cs : CS) (negPW : Bool) (x : WR) (k : Bool → List Nat → α) : α :=
  natStrict (cm h w) fun c =>
  natStrict (c <<< (2 * h * w)) fun ct =>
  chainRt h cs w m3 negPW x.P0 (x.W * c) x.R1 (x.R1 * ct) (x.A * ct) (x.Am * c) fun F =>
  k (x.toList.all (fun v => Nat.ble 1 v)) F

/-- G and T chains of a P modulus: chainG (lengths of cu, lane width 2 h w) and its digit check (every G data digit
    below 2^b), chainT (TW, B, T lengths t2 .. t7); k gets the check Bool (T check words 0, G check words 0, every G
    word >= 1) and the G outputs f2 .. f7 -/
def bodyGT {α : Type} (h w b TW B t2 t3 t4 t5 t6 t7 : Nat) (cu : CU) (G T : WR) (k : Bool → List Nat → α) : α :=
  natStrict (cm h w) fun c =>
  natStrict (c <<< (2 * h * w)) fun ct =>
  chainG h cu w G.P0 (G.W * c) G.R1 (G.R1 * ct) (G.A * ct) (G.Am * c) fun FG =>
  natStrict (chkWord cu h w b) fun ck =>
  chainT TW B t2 t3 t4 t5 t6 t7 T.P0 T.W T.R1 T.A T.Am fun _ D =>
  k (D.all (fun d => d == 0) && FG.all (fun f => (f &&& ck) == 0) && G.toList.all (fun v => Nat.ble 1 v)) FG

/-- the same with chainGs (q = 69: level-3 product split at s lanes) -/
def bodyGTs {α : Type} (h w b m3 s TW B t2 t3 t4 t5 t6 t7 : Nat) (cu : CU) (G T : WR) (k : Bool → List Nat → α) : α :=
  natStrict (cm h w) fun c =>
  natStrict (c <<< (2 * h * w)) fun ct =>
  chainGs h cu w m3 s G.P0 (G.W * c) G.R1 (G.R1 * ct) (G.A * ct) (G.Am * c) fun FG =>
  natStrict (chkWord cu h w b) fun ck =>
  chainT TW B t2 t3 t4 t5 t6 t7 T.P0 T.W T.R1 T.A T.Am fun _ D =>
  k (D.all (fun d => d == 0) && FG.all (fun f => (f &&& ck) == 0) && G.toList.all (fun v => Nat.ble 1 v)) FG

/-! ### Chain-once extract records -/

/-- the record of an extract box: the extract x (below 2^E) and the check bit above it (0 iff ok) -/
def withChk (E : Nat) (ok : Bool) (x : Nat) : Nat := bif ok then x else x + (1 <<< E)

/-- the cheap check of a stored record: nothing above bit E -/
def ckTop (E v : Nat) : Bool := v >>> E == 0

/-- n bits of X from bit s -/
def fldAt (s n X : Nat) : Nat := (X >>> s) &&& lowMask n

/-- the level-2 two's complement outputs of chainCX (V re2, V im2, the list head) biased to data-slot words:
    (V + ms2) AND mh2; the other outputs unchanged -/
def bias2 (cs : CS) : List Nat → List Nat
  | a :: b :: r => ((a + cs.ms2) &&& cs.mh2) :: ((b + cs.ms2) &&& cs.mh2) :: r
  | l => l

/-- chainRc outputs with the true signs: f3 carries the sign of Am, f5 and f7 the sign of A (the stored words are
    magnitudes); a negative one is replaced by 2 Cd - f (every biased data digit d becomes 2^w - d) -/
def fixR (cs : CS) (sAm sA : Bool) : List Nat → List Nat
  | [f2, f3, f4, f5, f6, f7] =>
    [f2, bif sAm then f3 else (cs.cd3 <<< 1) - f3, f4, bif sA then f5 else (cs.cd5 <<< 1) - f5, f6,
     bif sA then f7 else (cs.cd7 <<< 1) - f7]
  | l => l

/-- slot mask of the slots b < hs with b mod 3 = 0 (w bits each, from the bottom of a lane); shifted by w and 2 w
    it selects the slot classes 1 and 2 (it stays inside the lane: b + 2 < 2 hs, and the slots hs, hs + 1 of the
    shifted low lanes are 0) -/
def gmask0 (hs w : Nat) : Nat :=
  (List.range hs).foldl (fun s b => bif Nat.mod b 3 == 0 then s + (lowMask w <<< (b * w)) else s) 0

/-- fold of the lanes of x at width lb: (lane sum) + (first lane moment) 2^lb (both below 2^lb - 1) -/
def fold2 (lb x : Nat) : Nat :=
  natStrict ((1 <<< lb) - 1) fun m =>
  natStrict (Nat.mod x (m * m)) fun r =>
  Nat.mod r m + ((r / m) <<< lb)

/-- the fold field of slot b from the fold f of its slot class (fields of 3 w bits at b w in both halves) -/
def slotF (lb w b f : Nat) : Nat :=
  (((f &&& lowMask lb) >>> (b * w)) &&& lowMask (3 * w)) + ((((f >>> lb) >>> (b * w)) &&& lowMask (3 * w)) <<< 128)

/-- window record of one data-slot output word X (lanes of lb = 2 hs w bits, data slots hs .. 2 hs - 1 of w bits,
    nothing above lane c + nW): the nW window lanes X >>> lb c (all slots, lane width lb), then from bit lb nW the
    hs fold fields of 256 bits, field b = (sum over l < c of d_b(l)) + (sum over l < c of l d_b(l)) 2^128 (the fold
    part of NodesP.recPlane).  The low lanes are moved to the low half (>>> hs w) and folded once per slot class
    mod 3 (fold2 lb; slots of a class are 3 w bits apart; exact when c < 2^21 and w >= 23) -/
def recW (lb hs w nW g0 g1 g2 c X : Nat) : Nat :=
  natStrict ((X &&& lowMask (lb * c)) >>> (hs * w)) fun L =>
  natStrict (fold2 lb (L &&& g0)) fun f0 =>
  natStrict (fold2 lb (L &&& g1)) fun f1 =>
  natStrict (fold2 lb (L &&& g2)) fun f2 =>
  (X >>> (lb * c)) + (catW 256 ((List.range hs).map fun b =>
    slotF lb w b (bif Nat.mod b 3 == 0 then f0 else bif Nat.mod b 3 == 1 then f1 else f2)) <<< (lb * nW))

def recWs (lb hs w nW g0 g1 g2 : Nat) : List Nat → List Nat → List Nat
  | c :: cs, X :: Xs => recW lb hs w nW g0 g1 g2 c X :: recWs lb hs w nW g0 g1 g2 cs Xs
  | _, _ => []

/-- the window extract of a P chain: the records of its outputs Xs (window starts cs), field i = output i, width
    lb nW + 256 hs; the slot class masks g0, g1 = g0 <<< w, g2 = g0 <<< 2 w are built once, over the largest c (the
    shifted low lanes of every output are 0 above their c lanes) -/
def extW (lb hs w nW : Nat) (cs Xs : List Nat) : Nat :=
  natStrict (ones lb (cs.foldl max 0) * gmask0 hs w) fun g0 =>
  natStrict (g0 <<< w) fun g1 =>
  natStrict (g0 <<< (2 * w)) fun g2 =>
  catW (lb * nW + 256 * hs) (recWs lb hs w nW g0 g1 g2 cs Xs)

/-- record of a split chainCX23 box: the extract x of [V re2, V im2 (biased), re3, im3] (below 2^E), then V re2 and
    V im2 truncated to m4 lanes (K = m4 lb bits each), then the check bit (at E + 2 K) -/
def rec23 (E K : Nat) (cs : CS) (ok : Bool) (x vr2 vi2 : Nat) : Nat :=
  withChk (E + 2 * K) ok (x + ((vr2 &&& cs.lm4) <<< E) + ((vi2 &&& cs.lm4) <<< (E + K)))

/-- record of a U chainB2 box (split families): the extract x of the c2 coordinate words (below 2^E), then the r
    words c2 (K = m2 w bits each), then the check bit (at E + r K) -/
def recB2 (E K : Nat) (ok : Bool) (x : Nat) (c2 : List Nat) : Nat :=
  withChk (E + c2.length * K) ok (x + (catW K c2 <<< E))

/-- the r words of K bits stored from bit E -/
def wordsAt (E K r X : Nat) : List Nat := (List.range r).map fun i => fldAt (E + i * K) K X

end CheckP

end

end Pilot

-- ======== SegQ ========
-- Low-step route of the P segment record (agent L2, round 14).  segRecQ has the same value as SegP.segRecP on
-- every checked batch (layout: ENGINE_SEMANTICS.md section 16, unchanged); it needs far fewer reduction steps:
-- all 128 Hist2 rows are spread and tri-converted at once, every part is formed slot-stacked at tri level and
-- spread to its lanes in one call, the T slice is two spreads of the even / odd byte sums.  Mirror:
-- _work/leanL/pdesignq.py (same op order), checked against pdesign.py segRecP by qcheck.py on the real batches.
-- Probe status: not yet in the bundle (merge_engine ORDER unchanged); probe file T95Q.
namespace Pilot

noncomputable section

namespace SegQ

open Swar Hist3 SegP

/-- all 128 rows of the Hist2 output (8 selection blocks, rows of n bits): row a (n bytes, bin order) at bit
    12 n a -/
def rowsQ (h Y : Nat) : Nat :=
  let n := 1 <<< h
  let sp := fun (t : Nat) => spreadRows n (12 * n) 7 7 (blk h t Y) <<< (t * n)
  sp 0 + sp 1 + sp 2 + sp 3 + sp 4 + sp 5 + sp 6 + sp 7

/-- tri rows of every row, the rows shifted by rho bins: tri row k of row a at bit 32 (2^(h-1) a + k), its
    three bins at bits 0, fs, 2 fs (SegP.triR on all rows at once) -/
def tqQ (h fs rho Y : Nat) : Nat :=
  natStrict (spreadRows 24 32 (h + 6) (h + 6) (rowsQ h Y <<< (8 * rho))) fun t =>
  (t &&& (ones 32 (1 <<< (h + 6)) * 255)) +
    ((t &&& (ones 32 (1 <<< (h + 6)) * (255 <<< 8))) <<< (fs - 8)) +
    ((t &&& (ones 32 (1 <<< (h + 6)) * (255 <<< 16))) <<< (2 * fs - 16))

/-- the tri block of row a (16 n bits) moved to slot block b -/
def shQ (h fs rho Y a b : Nat) : Nat :=
  ((tqQ h fs rho Y >>> (16 * (1 <<< h) * a)) &&& lowMask (16 * (1 <<< h))) <<< (16 * (1 <<< h) * b)

/-- sum of shQ over the entries of sign ng -/
def sumQ (h fs rho Y : Nat) (ng : Bool) : List (Nat × Nat × Bool) → Nat
  | [] => 0
  | (a, b, g) :: r => bif g == ng then shQ h fs rho Y a b + sumQ h fs rho Y ng r else sumQ h fs rho Y ng r

/-- ceil (log2 x) for x <= 2^f -/
def cl2 : Nat → Nat → Nat
  | 0, _ => 0
  | f + 1, x => bif Nat.ble x 1 then 0 else cl2 f ((x + 1) / 2) + 1

/-- fold of 2^k blocks of B bits: the sum of block i shifted by s i -/
def halveS (B s : Nat) : Nat → Nat → Nat
  | 0, x => x
  | k + 1, x => natStrict ((x &&& lowMask (B <<< k)) + ((x >>> (B <<< k)) <<< (s <<< k))) fun y => halveS B s k y

/-- bias of a signed part, slot-stacked at tri level: 2^(fs - 1) in every phase field of the real bins of every
    slot block -/
def biasQ (h hs fs rho : Nat) : Nat :=
  (triR h fs rho (ones 8 ((1 <<< h) - 1)) <<< (fs - 1)) * ones (16 * (1 <<< h)) hs

/-- data halves of a part (same value as SegP.part): slot-stacked digit rows, one spread to lanes of hs w bits,
    slot blocks folded to slot offsets w b -/
def partQ (h hs w fs bia rho Y : Nat) (es : List (Nat × Nat × Bool)) : Nat :=
  let ks := cl2 8 hs
  let sx := bif bia == 0 then sumQ h fs rho Y false es
    else (sumQ h fs rho Y false es + biasQ h hs fs rho) - sumQ h fs rho Y true es
  halveS ((1 <<< (h - 1)) * (hs * w)) w ks (spreadRows 32 (hs * w) (h - 1 + ks) (h - 1 + ks) sx)

/-- the part slices of a batch, part X at bit off + nl h * (data-half widths before X) (as SegP.recP) -/
def recQ (h rho Y : Nat) : Nat → Cfg → Nat
  | _, [] => 0
  | off, (hs, w, fs, _, bia, es) :: r =>
    (partQ h hs w fs bia rho Y es <<< off) + recQ h rho Y (off + nl h * (hs * w)) r

/-- bitmap of a row list -/
def bmQ : List Nat → Nat
  | [] => 0
  | a :: r => (1 <<< a) + bmQ r

/-- T slice (same value as SegP.tsl): the rows of us, even and odd bytes summed over the rows in 16-bit fields,
    each spread to fields of 2 ft bits -/
def tslQ (h ft : Nat) (us : List Nat) (Y : Nat) : Nat :=
  let n := 1 <<< h
  natStrict (rowsQ h Y &&& (spreadRows 1 (12 * n) 7 7 (bmQ us) * lowMask (8 * n))) fun X =>
  natStrict (halve (12 * n) 7 (X &&& (ones 16 (96 * n) * 255))) fun E =>
  natStrict (halve (12 * n) 7 ((X >>> 8) &&& (ones 16 (96 * n) * 255))) fun O =>
  spreadRows 16 (2 * ft) (h - 1) (h - 1) E + (spreadRows 16 (2 * ft) (h - 1) (h - 1) O <<< ft)

/-- op-lean P segment record of one batch (same value and layout as SegP.segRecP); 0 if a check fails -/
def segRecQ (q s cap a0 ft : Nat) (us : List Nat) (cfg : Cfg) (h hu cmin j0 : Nat) : Nat :=
  let n := 1 <<< h
  let r := batchR q 128 s h hu cmin j0 cap
  bif r.1 && pre q 128 hu cmin cap && Nat.ble (3 * a0) j0 then
    natStrict r.2 fun Y =>
    bif (Y &&& (ones 8 (128 * n) * 192)) == 0 then
      natStrict (recQ h (Nat.mod (j0 - 3 * a0) 3) Y 0 cfg) fun P =>
      natStrict (tslQ h ft us Y) fun T =>
      P + (T <<< (nl h * cfgW cfg)) + (1 <<< (nl h * cfgW cfg + n * ft))
    else 0
  else 0

/-! Variant B (same value again): the per-class tri rows and the per-slot spreads of SegP stay (no wider words),
but every part is formed in one pass over its slot-ordered entries (per slot: POS and NEG tri sums, one spread of
POS + bias - NEG, or of POS when bia = 0) and the T slice comes from the even / odd byte sums of the unit rows. -/

/-- the bias tri rows of one slot: 2^(fs - 1) in every phase field of the real bins -/
def biasT (h fs rho : Nat) : Nat := triR h fs rho (ones 8 ((1 <<< h) - 1)) <<< (fs - 1)

/-- slot b of a part: its digit rows spread to lanes of hs w bits and placed at w b -/
def slotB (h hs w fs bia rho b P N : Nat) : Nat :=
  spreadRows 32 (hs * w) (h - 1) (h - 1) (bif bia == 0 then P else (P + biasT h fs rho) - N) <<< (b * w)

/-- m slots b, b + 1, .. without entries (bias only when bia = 1) -/
def gapB (h hs w fs bia rho : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | m + 1, b => slotB h hs w fs bia rho b 0 0 + gapB h hs w fs bia rho m (b + 1)

/-- one pass over the slot-ordered entries of a part: slot b is open with its POS / NEG tri sums P, N; acc holds
    the finished slots; a slot change closes b and the empty slots between (call with b = P = N = acc = 0) -/
def passB (h hs w fs bia rho Y : Nat) : List (Nat × Nat × Bool) → Nat → Nat → Nat → Nat → Nat
  | [], b, P, N, acc => acc + slotB h hs w fs bia rho b P N + gapB h hs w fs bia rho (hs - 1 - b) (b + 1)
  | (a, c, g) :: r, b, P, N, acc =>
    bif c == b then
      (bif g then natStrict (N + tri h fs rho Y a) fun N' => passB h hs w fs bia rho Y r b P N' acc
       else natStrict (P + tri h fs rho Y a) fun P' => passB h hs w fs bia rho Y r b P' N acc)
    else natStrict (acc + slotB h hs w fs bia rho b P N + gapB h hs w fs bia rho (c - 1 - b) (b + 1)) fun acc' =>
      (bif g then passB h hs w fs bia rho Y r c 0 (tri h fs rho Y a) acc'
       else passB h hs w fs bia rho Y r c (tri h fs rho Y a) 0 acc')

/-- the part slices of a batch (as SegP.recP), parts formed by passB -/
def recB (h rho Y : Nat) : Nat → Cfg → Nat
  | _, [] => 0
  | off, (hs, w, fs, _, bia, es) :: r =>
    (passB h hs w fs bia rho Y es 0 0 0 0 <<< off) + recB h rho Y (off + nl h * (hs * w)) r

/-- even bytes of the rows of us summed in the low 8 n bits, odd bytes in the next 8 n bits (16-bit fields) -/
def eoB (h Y : Nat) : List Nat → Nat
  | [] => 0
  | a :: r => natStrict (rowP h a Y) fun x =>
      ((x &&& (ones 16 (1 <<< (h - 1)) * 255)) + (((x >>> 8) &&& (ones 16 (1 <<< (h - 1)) * 255)) <<< (8 * (1 <<< h)))) +
        eoB h Y r

/-- T slice (same value as SegP.tsl) from the even / odd byte sums -/
def tslB (h ft : Nat) (us : List Nat) (Y : Nat) : Nat :=
  natStrict (eoB h Y us) fun S =>
  spreadRows 16 (2 * ft) (h - 1) (h - 1) (S &&& lowMask (8 * (1 <<< h))) +
    (spreadRows 16 (2 * ft) (h - 1) (h - 1) (S >>> (8 * (1 <<< h))) <<< ft)

/-- P segment record of one batch, variant B (same value and layout as SegP.segRecP); 0 if a check fails -/
def segRecB (q s cap a0 ft : Nat) (us : List Nat) (cfg : Cfg) (h hu cmin j0 : Nat) : Nat :=
  let n := 1 <<< h
  let r := batchR q 128 s h hu cmin j0 cap
  bif r.1 && pre q 128 hu cmin cap && Nat.ble (3 * a0) j0 then
    natStrict r.2 fun Y =>
    bif (Y &&& (ones 8 (128 * n) * 192)) == 0 then
      natStrict (recB h (Nat.mod (j0 - 3 * a0) 3) Y 0 cfg) fun P =>
      natStrict (tslB h ft us Y) fun T =>
      P + (T <<< (nl h * cfgW cfg)) + (1 <<< (nl h * cfgW cfg + n * ft))
    else 0
  else 0

/-- U segment record with the byte-sum T slice (same value and layout as SegP.segRecU; counts below 128, so the
    16-bit field sums stay below 2^16 for up to 516 rows); 0 if a check fails -/
def segRecUB (q s cap a0 ft w fs : Nat) (us : List Nat) (h hu cmin j0 : Nat) : Nat :=
  let n := 1 <<< h
  let r := batchR q 128 s h hu cmin j0 cap
  bif r.1 && pre q 128 hu cmin cap && Nat.ble (3 * a0) j0 then
    natStrict r.2 fun Y =>
    bif (Y &&& (ones 8 (128 * n) * 128)) == 0 then
      natStrict (recU h w fs (Nat.mod (j0 - 3 * a0) 3) Y 0 us) fun P =>
      natStrict (tslB h ft us Y) fun T =>
      P + (T <<< (nl h * w * us.length)) + (1 <<< (nl h * w * us.length + n * ft))
    else 0
  else 0

end SegQ

end

end Pilot

namespace Pilot.LinT
open Pilot Pilot.NodesL

-- the class table of q = 91
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def t91 : Tab :=
  mkTab 72 ([1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 27, 29, 30, 31, 32, 33, 34, 36, 37, 38, 40, 41, 43, 44, 45, 46, 47, 48, 50, 51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 64, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90] : List Nat) ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Nat)
    ([(1, 0, ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Nat)),
    (12, 1, ([0, 1, 2, 2, 7, 3, 3, 4, 8, 11, 4, 9, 4, 8, 5, 7, 9, 0, 10, 5, 2, 6, 0, 10, 11, 5, 1, 9, 6, 7, 8, 10, 3, 6, 1, 11, 11, 1, 6, 3, 10, 8, 7, 6, 9, 1, 5, 11, 10, 0, 6, 2, 5, 10, 0, 9, 7, 5, 8, 4, 9, 4, 11, 8, 4, 3, 3, 7, 2, 2, 1, 0] : List Nat)),
    (12, 1, ([0, 9, 8, 6, 5, 5, 3, 4, 2, 11, 2, 1, 0, 6, 1, 1, 11, 8, 6, 11, 10, 0, 4, 10, 1, 9, 7, 3, 10, 3, 10, 8, 1, 2, 5, 9, 3, 11, 8, 7, 2, 4, 9, 4, 9, 1, 3, 7, 4, 10, 6, 4, 5, 0, 2, 5, 7, 7, 0, 6, 7, 8, 5, 8, 10, 9, 11, 11, 0, 2, 3, 6] : List Nat)),
    (3, 1, ([0, 1, 0, 2, 2, 1, 0, 0, 0, 0, 2, 2, 1, 2, 1, 0, 1, 1, 1, 0, 1, 0, 2, 0, 1, 2, 0, 0, 2, 1, 1, 2, 2, 1, 2, 2, 2, 2, 1, 2, 2, 1, 1, 2, 0, 0, 2, 1, 0, 2, 0, 1, 0, 1, 1, 1, 0, 1, 2, 1, 2, 2, 0, 0, 0, 0, 1, 2, 2, 0, 1, 0] : List Nat)),
    (3, 1, ([0, 1, 2, 2, 1, 0, 0, 1, 2, 2, 1, 0, 1, 2, 2, 1, 0, 0, 1, 2, 2, 0, 0, 1, 2, 2, 1, 0, 0, 1, 2, 1, 0, 0, 1, 2, 2, 1, 0, 0, 1, 2, 1, 0, 0, 1, 2, 2, 1, 0, 0, 2, 2, 1, 0, 0, 1, 2, 2, 1, 0, 1, 2, 2, 1, 0, 0, 1, 2, 2, 1, 0] : List Nat)),
    (3, 1, ([0, 0, 2, 0, 2, 2, 0, 1, 2, 2, 2, 1, 0, 0, 1, 1, 2, 2, 0, 2, 1, 0, 1, 1, 1, 0, 1, 0, 1, 0, 1, 2, 1, 2, 2, 0, 0, 2, 2, 1, 2, 1, 0, 1, 0, 1, 0, 1, 1, 1, 0, 1, 2, 0, 2, 2, 1, 1, 0, 0, 1, 2, 2, 2, 1, 0, 2, 2, 0, 2, 0, 0] : List Nat)),
    (6, 1, ([0, 5, 4, 4, 5, 3, 3, 2, 4, 1, 2, 3, 2, 4, 1, 5, 3, 0, 2, 1, 4, 0, 0, 2, 1, 1, 5, 3, 0, 5, 4, 2, 3, 0, 5, 1, 1, 5, 0, 3, 2, 4, 5, 0, 3, 5, 1, 1, 2, 0, 0, 4, 1, 2, 0, 3, 5, 1, 4, 2, 3, 2, 1, 4, 2, 3, 3, 5, 4, 4, 5, 0] : List Nat)),
    (6, 1, ([0, 1, 1, 2, 0, 2, 3, 2, 1, 1, 3, 1, 4, 5, 3, 2, 2, 2, 4, 4, 0, 3, 4, 2, 0, 5, 2, 0, 4, 1, 3, 3, 4, 2, 3, 2, 5, 0, 5, 1, 0, 0, 4, 1, 3, 5, 2, 3, 5, 1, 0, 3, 1, 1, 5, 5, 5, 0, 2, 1, 4, 0, 4, 4, 5, 0, 5, 3, 5, 4, 4, 3] : List Nat)),
    (6, 1, ([0, 5, 3, 4, 4, 2, 3, 0, 3, 3, 1, 1, 2, 1, 5, 0, 2, 2, 2, 0, 2, 3, 4, 0, 2, 1, 0, 0, 4, 5, 5, 1, 4, 2, 1, 4, 1, 4, 5, 1, 4, 2, 2, 1, 3, 3, 4, 5, 3, 1, 0, 5, 3, 5, 5, 5, 3, 2, 4, 5, 4, 4, 0, 0, 3, 0, 5, 1, 1, 0, 2, 3] : List Nat)),
    (6, 1, ([0, 5, 0, 4, 1, 5, 3, 0, 0, 3, 4, 1, 2, 4, 5, 3, 5, 2, 2, 3, 2, 0, 4, 0, 5, 1, 3, 3, 4, 5, 2, 4, 1, 2, 1, 1, 1, 1, 2, 1, 4, 2, 5, 4, 3, 3, 1, 5, 0, 4, 0, 2, 3, 2, 2, 5, 3, 5, 4, 2, 1, 4, 3, 0, 0, 3, 5, 1, 4, 0, 5, 0] : List Nat)),
    (6, 1, ([0, 0, 1, 0, 1, 1, 0, 2, 1, 4, 1, 2, 0, 3, 2, 5, 1, 4, 0, 1, 2, 3, 2, 2, 5, 0, 5, 3, 2, 0, 5, 1, 5, 4, 4, 3, 0, 1, 1, 2, 4, 2, 3, 5, 0, 2, 3, 2, 5, 5, 0, 5, 4, 3, 1, 4, 2, 5, 0, 3, 5, 4, 1, 4, 5, 3, 4, 4, 3, 4, 3, 3] : List Nat)),
    (6, 1, ([0, 2, 3, 4, 1, 5, 0, 0, 3, 0, 1, 4, 2, 1, 2, 3, 5, 2, 2, 3, 2, 3, 4, 0, 5, 4, 3, 3, 4, 2, 5, 1, 1, 2, 4, 1, 4, 1, 5, 4, 4, 2, 5, 1, 0, 0, 1, 2, 3, 1, 0, 5, 0, 5, 5, 2, 0, 5, 4, 5, 1, 4, 3, 0, 3, 3, 2, 4, 1, 0, 5, 3] : List Nat)),
    (6, 1, ([0, 2, 1, 4, 5, 3, 0, 2, 1, 4, 5, 0, 2, 1, 4, 5, 3, 0, 2, 1, 4, 3, 0, 2, 1, 4, 5, 3, 0, 2, 1, 5, 3, 0, 2, 1, 4, 5, 3, 0, 2, 4, 5, 3, 0, 2, 1, 4, 5, 3, 0, 1, 4, 5, 3, 0, 2, 1, 4, 5, 3, 2, 1, 4, 5, 3, 0, 2, 1, 4, 5, 3] : List Nat)),
    (6, 1, ([0, 1, 4, 2, 3, 5, 3, 2, 4, 1, 0, 1, 4, 2, 3, 5, 5, 2, 4, 1, 0, 0, 4, 2, 3, 5, 5, 3, 4, 1, 0, 0, 1, 2, 3, 5, 5, 3, 2, 1, 0, 0, 1, 4, 3, 5, 5, 3, 2, 4, 0, 0, 1, 4, 2, 5, 5, 3, 2, 4, 1, 0, 1, 4, 2, 3, 5, 3, 2, 4, 1, 0] : List Nat)),
    (6, 1, ([0, 3, 1, 0, 4, 4, 3, 2, 1, 1, 1, 5, 0, 3, 5, 2, 4, 4, 0, 4, 2, 3, 2, 2, 2, 3, 2, 0, 2, 3, 5, 1, 2, 4, 1, 0, 3, 4, 1, 5, 4, 2, 0, 5, 3, 5, 0, 5, 5, 5, 0, 5, 1, 3, 1, 1, 5, 2, 0, 3, 2, 4, 4, 4, 5, 0, 1, 1, 3, 4, 0, 3] : List Nat)),
    (6, 1, ([0, 5, 1, 4, 2, 0, 3, 2, 1, 1, 5, 3, 2, 1, 1, 2, 0, 0, 2, 4, 4, 3, 0, 2, 4, 1, 2, 0, 0, 5, 1, 5, 0, 0, 5, 4, 1, 2, 3, 3, 2, 4, 2, 3, 3, 5, 4, 1, 5, 3, 0, 1, 1, 5, 3, 3, 5, 4, 4, 5, 0, 2, 4, 4, 5, 0, 3, 5, 1, 4, 2, 3] : List Nat)),
    (4, 1, ([0, 3, 2, 2, 1, 1, 1, 0, 0, 1, 0, 3, 0, 0, 3, 1, 3, 0, 2, 3, 2, 2, 0, 2, 1, 3, 3, 3, 2, 1, 0, 2, 1, 2, 3, 1, 1, 3, 2, 1, 2, 0, 1, 2, 3, 3, 3, 1, 2, 0, 2, 2, 3, 2, 0, 3, 1, 3, 0, 0, 3, 0, 1, 0, 0, 1, 1, 1, 2, 2, 3, 0] : List Nat)),
    (4, 1, ([0, 3, 0, 2, 3, 3, 1, 0, 2, 1, 2, 3, 0, 2, 3, 3, 1, 0, 2, 1, 2, 0, 0, 2, 3, 3, 1, 1, 2, 1, 2, 0, 3, 2, 3, 3, 1, 1, 0, 1, 2, 0, 3, 0, 3, 3, 1, 1, 0, 2, 2, 0, 3, 0, 2, 3, 1, 1, 0, 2, 1, 0, 3, 0, 2, 3, 1, 1, 0, 2, 1, 2] : List Nat)),
    (12, 1, ([0, 1, 0, 2, 5, 1, 3, 0, 6, 3, 2, 5, 4, 2, 1, 9, 7, 4, 10, 3, 10, 0, 8, 6, 1, 5, 3, 3, 2, 7, 10, 8, 5, 10, 5, 5, 11, 11, 4, 11, 2, 4, 1, 8, 9, 9, 11, 7, 0, 2, 6, 4, 9, 4, 10, 1, 3, 7, 8, 10, 11, 8, 9, 0, 6, 9, 7, 11, 8, 6, 7, 6] : List Nat)),
    (12, 1, ([0, 5, 2, 10, 3, 7, 3, 4, 8, 11, 0, 5, 8, 4, 9, 7, 1, 4, 2, 5, 6, 6, 8, 10, 3, 1, 1, 9, 2, 11, 0, 6, 11, 10, 9, 7, 7, 9, 10, 11, 6, 0, 11, 2, 9, 1, 1, 3, 10, 8, 6, 6, 5, 2, 4, 1, 7, 9, 4, 8, 5, 0, 11, 8, 4, 3, 7, 3, 10, 2, 5, 0] : List Nat)),
    (12, 1, ([0, 9, 2, 6, 11, 11, 3, 4, 8, 11, 8, 1, 0, 0, 1, 7, 5, 8, 6, 5, 10, 6, 4, 10, 7, 9, 1, 9, 10, 3, 4, 2, 7, 2, 5, 3, 3, 5, 2, 7, 2, 4, 3, 10, 9, 1, 9, 7, 10, 4, 6, 10, 5, 6, 8, 5, 7, 1, 0, 0, 1, 8, 11, 8, 4, 3, 11, 11, 6, 2, 9, 0] : List Nat)),
    (12, 1, ([0, 5, 8, 10, 9, 1, 3, 4, 2, 11, 6, 5, 8, 10, 9, 1, 7, 4, 2, 11, 6, 0, 8, 10, 9, 1, 7, 3, 2, 11, 6, 0, 5, 10, 9, 1, 7, 3, 4, 11, 6, 0, 5, 8, 9, 1, 7, 3, 4, 2, 6, 0, 5, 8, 10, 1, 7, 3, 4, 2, 11, 0, 5, 8, 10, 9, 7, 3, 4, 2, 11, 6] : List Nat)),
    (12, 1, ([0, 1, 6, 2, 11, 7, 3, 0, 0, 3, 8, 5, 4, 8, 1, 3, 1, 4, 10, 9, 10, 6, 8, 6, 7, 5, 9, 9, 2, 7, 4, 2, 11, 10, 5, 11, 11, 5, 10, 11, 2, 4, 7, 2, 9, 9, 5, 7, 6, 8, 6, 10, 9, 10, 4, 1, 3, 1, 8, 4, 5, 8, 3, 0, 0, 3, 7, 11, 2, 6, 1, 0] : List Nat)),
    (12, 1, ([0, 1, 8, 2, 1, 9, 3, 4, 2, 11, 10, 9, 4, 2, 5, 1, 3, 0, 10, 11, 2, 0, 0, 10, 5, 5, 7, 3, 6, 7, 2, 4, 9, 6, 1, 5, 11, 7, 0, 3, 10, 8, 1, 0, 9, 1, 11, 11, 4, 6, 6, 8, 5, 4, 6, 9, 7, 11, 8, 10, 3, 4, 5, 8, 10, 9, 3, 7, 8, 2, 7, 6] : List Nat)),
    (3, 1, ([0, 2, 2, 1, 0, 1, 0, 1, 2, 2, 0, 2, 2, 1, 0, 1, 1, 1, 2, 2, 0, 0, 2, 1, 0, 1, 1, 0, 2, 2, 0, 0, 2, 1, 0, 1, 1, 0, 1, 2, 0, 0, 2, 2, 0, 1, 1, 0, 1, 2, 0, 0, 2, 2, 1, 1, 1, 0, 1, 2, 2, 0, 2, 2, 1, 0, 1, 0, 1, 2, 2, 0] : List Nat)),
    (6, 1, ([0, 4, 1, 2, 3, 5, 0, 2, 1, 4, 3, 4, 4, 5, 0, 5, 5, 2, 4, 1, 0, 3, 4, 2, 3, 2, 5, 3, 4, 4, 3, 3, 1, 2, 0, 5, 2, 3, 5, 4, 0, 0, 1, 1, 0, 2, 5, 0, 5, 1, 0, 3, 4, 1, 5, 2, 2, 3, 2, 1, 1, 0, 1, 4, 5, 3, 2, 0, 5, 4, 1, 3] : List Nat)),
    (6, 1, ([0, 3, 4, 0, 1, 1, 3, 2, 4, 1, 4, 5, 0, 0, 5, 5, 1, 4, 0, 1, 2, 0, 2, 2, 5, 3, 5, 3, 2, 3, 2, 4, 5, 4, 1, 3, 3, 1, 4, 5, 4, 2, 3, 2, 3, 5, 3, 5, 2, 2, 0, 2, 1, 0, 4, 1, 5, 5, 0, 0, 5, 4, 1, 4, 2, 3, 1, 1, 0, 4, 3, 0] : List Nat)),
    (2, 1, ([0, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 1, 1, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 1] : List Nat)),
    (2, 1, ([0, 1, 0, 0, 1, 1, 1, 0, 0, 1, 0, 1, 0, 0, 1, 1, 1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 1, 1, 0, 0, 0, 0, 1, 0, 0, 1, 1, 1, 0, 0, 1, 0, 1, 0, 0, 1, 1, 1, 0, 0, 1, 0] : List Nat)),
    (2, 1, ([0, 1, 1, 0, 0, 0, 1, 0, 1, 1, 1, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 1, 1, 0, 0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 1, 1, 0, 0, 1] : List Nat))] : List (Nat × Nat × List Nat))

end Pilot.LinT

namespace Pilot.LinT
open Pilot Pilot.NodesL

-- the class table of q = 65
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def t65 : Tab :=
  mkTab 48 ([1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 14, 16, 17, 18, 19, 21, 22, 23, 24, 27, 28, 29, 31, 32, 33, 34, 36, 37, 38, 41, 42, 43, 44, 46, 47, 48, 49, 51, 53, 54, 56, 57, 58, 59, 61, 62, 63, 64] : List Nat) ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Nat)
    ([(1, 0, ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Nat)),
    (12, 1, ([0, 1, 4, 2, 5, 11, 3, 8, 7, 6, 0, 4, 2, 9, 5, 3, 8, 10, 7, 0, 1, 4, 9, 5, 11, 3, 10, 7, 6, 1, 4, 2, 9, 11, 3, 8, 10, 6, 0, 1, 2, 9, 5, 11, 8, 10, 7, 6] : List Nat)),
    (12, 1, ([0, 1, 1, 2, 2, 5, 3, 2, 10, 3, 6, 4, 11, 3, 8, 6, 11, 1, 4, 3, 7, 10, 6, 5, 11, 0, 4, 1, 9, 10, 7, 5, 0, 2, 9, 5, 10, 0, 9, 4, 8, 9, 11, 8, 8, 7, 7, 6] : List Nat)),
    (12, 1, ([0, 1, 7, 2, 8, 5, 3, 2, 4, 9, 6, 4, 5, 3, 2, 0, 5, 7, 10, 9, 7, 10, 0, 5, 11, 6, 4, 1, 3, 4, 1, 11, 6, 8, 9, 11, 10, 0, 3, 10, 8, 9, 11, 2, 8, 1, 7, 6] : List Nat)),
    (6, 1, ([0, 5, 2, 4, 1, 1, 3, 4, 5, 0, 0, 2, 4, 3, 1, 3, 4, 2, 5, 0, 5, 2, 3, 1, 1, 3, 2, 5, 0, 5, 2, 4, 3, 1, 3, 4, 2, 0, 0, 5, 4, 3, 1, 1, 4, 2, 5, 0] : List Nat)),
    (4, 1, ([0, 3, 2, 2, 1, 1, 1, 0, 3, 0, 0, 0, 0, 3, 1, 3, 2, 0, 3, 2, 3, 0, 1, 3, 1, 3, 2, 1, 0, 1, 2, 0, 1, 3, 1, 2, 2, 2, 2, 1, 2, 3, 3, 3, 0, 0, 1, 2] : List Nat)),
    (4, 1, ([0, 3, 1, 2, 0, 3, 1, 2, 0, 3, 2, 0, 3, 1, 2, 0, 3, 1, 2, 3, 1, 2, 0, 3, 1, 2, 0, 3, 1, 0, 3, 1, 2, 0, 3, 1, 2, 0, 1, 2, 0, 3, 1, 2, 0, 3, 1, 2] : List Nat)),
    (4, 1, ([0, 3, 0, 2, 3, 1, 1, 0, 1, 2, 0, 0, 2, 3, 3, 1, 0, 2, 1, 0, 3, 0, 3, 3, 1, 1, 2, 1, 2, 3, 0, 2, 3, 1, 1, 0, 2, 2, 0, 3, 2, 3, 3, 1, 0, 2, 1, 2] : List Nat)),
    (2, 1, ([0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0] : List Nat)),
    (2, 1, ([0, 0, 1, 0, 1, 0, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0, 0] : List Nat)),
    (2, 1, ([0, 1, 0, 0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1, 0, 1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 0, 0, 1, 1, 1, 0, 0, 0, 0, 1, 0, 1, 1, 1, 0, 0, 1, 0] : List Nat)),
    (12, 1, ([0, 10, 7, 8, 5, 8, 6, 2, 7, 3, 6, 4, 11, 0, 11, 3, 5, 1, 1, 9, 4, 10, 9, 2, 2, 9, 10, 4, 9, 1, 1, 5, 3, 11, 0, 11, 4, 6, 3, 7, 2, 6, 8, 5, 8, 7, 10, 0] : List Nat)),
    (12, 1, ([0, 4, 7, 8, 11, 2, 0, 2, 1, 3, 6, 4, 11, 6, 5, 9, 5, 1, 7, 9, 10, 10, 3, 8, 8, 3, 10, 10, 9, 7, 1, 5, 9, 5, 6, 11, 4, 6, 3, 1, 2, 0, 2, 11, 8, 7, 4, 0] : List Nat)),
    (12, 1, ([0, 1, 10, 2, 11, 11, 3, 8, 1, 0, 0, 4, 8, 9, 11, 9, 2, 4, 1, 6, 1, 4, 3, 5, 11, 9, 10, 7, 0, 7, 10, 8, 3, 5, 3, 2, 10, 6, 6, 7, 2, 9, 5, 5, 8, 4, 7, 6] : List Nat)),
    (3, 1, ([0, 1, 1, 2, 2, 2, 0, 2, 1, 0, 0, 1, 2, 0, 2, 0, 2, 1, 1, 0, 1, 1, 0, 2, 2, 0, 1, 1, 0, 1, 1, 2, 0, 2, 0, 2, 1, 0, 0, 1, 2, 0, 2, 2, 2, 1, 1, 0] : List Nat)),
    (6, 1, ([0, 2, 5, 4, 1, 4, 0, 4, 5, 3, 0, 2, 1, 0, 1, 3, 1, 5, 5, 3, 2, 2, 3, 4, 4, 3, 2, 2, 3, 5, 5, 1, 3, 1, 0, 1, 2, 0, 3, 5, 4, 0, 4, 1, 4, 5, 2, 0] : List Nat)),
    (6, 1, ([0, 5, 5, 4, 4, 1, 3, 4, 2, 3, 0, 2, 1, 3, 4, 0, 1, 5, 2, 3, 5, 2, 0, 1, 1, 0, 2, 5, 3, 2, 5, 1, 0, 4, 3, 1, 2, 0, 3, 2, 4, 3, 1, 4, 4, 5, 5, 0] : List Nat)),
    (4, 1, ([0, 3, 3, 2, 2, 3, 1, 2, 2, 1, 2, 0, 1, 1, 0, 2, 1, 3, 0, 1, 1, 2, 2, 3, 1, 0, 0, 3, 3, 2, 1, 3, 0, 2, 3, 3, 2, 0, 3, 0, 0, 3, 1, 0, 0, 1, 1, 2] : List Nat)),
    (4, 1, ([0, 0, 1, 0, 1, 2, 0, 2, 3, 1, 2, 0, 1, 2, 3, 3, 3, 3, 1, 3, 2, 2, 1, 0, 0, 1, 2, 2, 3, 1, 3, 3, 3, 3, 2, 1, 0, 2, 1, 3, 2, 0, 2, 1, 0, 1, 0, 0] : List Nat)),
    (4, 1, ([0, 2, 1, 0, 3, 0, 2, 2, 1, 1, 2, 0, 1, 0, 1, 1, 3, 3, 3, 3, 0, 2, 3, 2, 2, 3, 2, 0, 3, 3, 3, 3, 1, 1, 0, 1, 0, 2, 1, 1, 2, 2, 0, 3, 0, 1, 2, 0] : List Nat))] : List (Nat × Nat × List Nat))

end Pilot.LinT

namespace Pilot.LinT
open Pilot Pilot.NodesL

-- the class table of q = 63
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def t63 : Tab :=
  mkTab 36 ([1, 2, 4, 5, 8, 10, 11, 13, 16, 17, 19, 20, 22, 23, 25, 26, 29, 31, 32, 34, 37, 38, 40, 41, 43, 44, 46, 47, 50, 52, 53, 55, 58, 59, 61, 62] : List Nat) ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Nat)
    ([(1, 0, ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Nat)),
    (3, 1, ([0, 2, 1, 2, 0, 1, 1, 0, 2, 1, 2, 0, 0, 2, 1, 2, 0, 1, 1, 0, 2, 1, 2, 0, 0, 2, 1, 2, 0, 1, 1, 0, 2, 1, 2, 0] : List Nat)),
    (3, 1, ([0, 2, 1, 1, 0, 0, 2, 1, 2, 0, 0, 2, 1, 1, 2, 0, 2, 1, 1, 2, 0, 2, 1, 1, 2, 0, 0, 2, 1, 2, 0, 0, 1, 1, 2, 0] : List Nat)),
    (3, 1, ([0, 0, 0, 2, 0, 2, 1, 1, 0, 2, 1, 2, 1, 2, 1, 1, 2, 0, 0, 2, 1, 1, 2, 1, 2, 1, 2, 0, 1, 1, 2, 0, 2, 0, 0, 0] : List Nat)),
    (6, 1, ([0, 0, 0, 1, 0, 1, 2, 5, 0, 1, 5, 1, 2, 4, 2, 5, 4, 3, 0, 1, 2, 5, 1, 5, 4, 2, 4, 3, 2, 5, 4, 3, 4, 3, 3, 3] : List Nat)),
    (6, 1, ([0, 1, 2, 2, 3, 3, 1, 5, 4, 0, 3, 4, 2, 5, 4, 0, 1, 5, 5, 1, 0, 4, 5, 2, 4, 3, 0, 4, 5, 1, 3, 3, 2, 2, 1, 0] : List Nat)),
    (6, 1, ([0, 1, 2, 5, 3, 0, 1, 2, 4, 3, 0, 1, 2, 5, 4, 3, 1, 2, 5, 4, 0, 1, 2, 5, 4, 3, 0, 1, 5, 4, 3, 0, 2, 5, 4, 3] : List Nat)),
    (6, 1, ([0, 3, 0, 4, 3, 1, 5, 5, 0, 4, 5, 4, 2, 1, 2, 2, 1, 3, 3, 1, 2, 2, 1, 2, 4, 5, 4, 0, 5, 5, 1, 3, 4, 0, 3, 0] : List Nat)),
    (6, 1, ([0, 4, 2, 3, 0, 1, 0, 1, 4, 1, 5, 5, 4, 0, 0, 5, 2, 5, 2, 5, 2, 3, 3, 1, 2, 2, 4, 1, 4, 3, 4, 3, 0, 5, 1, 3] : List Nat)),
    (3, 1, ([0, 2, 1, 0, 0, 2, 0, 2, 2, 2, 1, 1, 2, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 2, 1, 1, 2, 2, 2, 0, 2, 0, 0, 1, 2, 0] : List Nat)),
    (6, 1, ([0, 1, 2, 1, 3, 2, 5, 0, 4, 5, 4, 3, 0, 1, 2, 1, 3, 2, 5, 0, 4, 5, 4, 3, 0, 1, 2, 1, 3, 2, 5, 0, 4, 5, 4, 3] : List Nat)),
    (6, 1, ([0, 1, 2, 0, 3, 1, 3, 1, 4, 4, 5, 2, 4, 3, 0, 2, 5, 5, 5, 5, 2, 0, 3, 4, 2, 5, 4, 4, 1, 3, 1, 3, 0, 2, 1, 0] : List Nat)),
    (6, 1, ([0, 1, 2, 4, 3, 5, 5, 3, 4, 2, 1, 0, 0, 1, 2, 4, 3, 5, 5, 3, 4, 2, 1, 0, 0, 1, 2, 4, 3, 5, 5, 3, 4, 2, 1, 0] : List Nat)),
    (6, 1, ([0, 1, 2, 3, 3, 4, 3, 4, 4, 1, 2, 5, 4, 3, 0, 5, 5, 2, 5, 2, 2, 3, 0, 1, 2, 5, 4, 1, 1, 0, 1, 0, 0, 5, 4, 3] : List Nat)),
    (6, 1, ([0, 4, 2, 1, 0, 5, 2, 3, 4, 5, 1, 3, 0, 4, 2, 1, 0, 5, 2, 3, 4, 5, 1, 3, 0, 4, 2, 1, 0, 5, 2, 3, 4, 5, 1, 3] : List Nat)),
    (6, 1, ([0, 3, 0, 1, 3, 4, 5, 2, 0, 1, 2, 1, 2, 1, 2, 5, 1, 0, 3, 4, 2, 5, 4, 5, 4, 5, 4, 3, 5, 2, 1, 0, 4, 3, 0, 3] : List Nat)),
    (6, 1, ([0, 4, 2, 5, 0, 3, 4, 5, 4, 3, 3, 1, 2, 2, 4, 3, 4, 5, 2, 1, 0, 1, 5, 5, 4, 0, 0, 1, 2, 1, 0, 3, 2, 5, 1, 3] : List Nat)),
    (2, 1, ([0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 1, 1] : List Nat)),
    (2, 1, ([0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1] : List Nat)),
    (2, 1, ([0, 1, 0, 0, 1, 1, 1, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 1, 1, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 1, 1, 1, 0, 0, 1, 0] : List Nat))] : List (Nat × Nat × List Nat))

end Pilot.LinT

namespace Pilot.LinT
open Pilot Pilot.NodesL

-- the class table of q = 77
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def t77 : Tab :=
  mkTab 12 ([1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 13, 15, 16, 17, 18, 19, 20, 23, 24, 25, 26, 27, 29, 30, 31, 32, 34, 36, 37, 38, 39, 40, 41, 43, 45, 46, 47, 48, 50, 51, 52, 53, 54, 57, 58, 59, 60, 61, 62, 64, 65, 67, 68, 69, 71, 72, 73, 74, 75, 76] : List Nat) ([0, 3, 4, 1, 2, 2, 4, 3, 0, 0, 3, 1, 2, 2, 1, 4, 3, 0, 3, 4, 1, 2, 1, 4, 3, 0, 0, 4, 1, 2, 2, 1, 4, 0, 0, 3, 4, 1, 2, 1, 4, 3, 0, 3, 4, 1, 2, 2, 1, 3, 0, 0, 3, 4, 2, 2, 1, 4, 3, 0] : List Nat)
    ([(1, 0, ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Nat)),
    (6, 1, ([0, 5, 1, 4, 5, 0, 3, 2, 4, 5, 0, 0, 2, 4, 1, 2, 3, 2, 4, 4, 5, 3, 3, 5, 1, 1, 3, 0, 2, 1, 1, 2, 0, 3, 1, 1, 5, 3, 3, 5, 4, 4, 2, 3, 2, 1, 4, 2, 0, 0, 5, 4, 2, 3, 0, 5, 4, 1, 5, 0] : List Nat)),
    (3, 1, ([0, 1, 2, 2, 1, 0, 0, 1, 2, 1, 0, 0, 1, 2, 2, 1, 0, 1, 2, 2, 1, 0, 0, 1, 2, 2, 0, 0, 1, 2, 2, 1, 0, 0, 2, 2, 1, 0, 0, 1, 2, 2, 1, 0, 1, 2, 2, 1, 0, 0, 1, 2, 1, 0, 0, 1, 2, 2, 1, 0] : List Nat)),
    (2, 1, ([0, 0, 1, 0, 1, 1, 0, 0, 1, 1, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1] : List Nat)),
    (6, 1, ([0, 2, 1, 4, 5, 3, 0, 2, 1, 5, 3, 0, 2, 1, 4, 5, 3, 2, 1, 4, 5, 3, 0, 2, 1, 4, 3, 0, 2, 1, 4, 5, 3, 0, 1, 4, 5, 3, 0, 2, 1, 4, 5, 0, 2, 1, 4, 5, 3, 0, 2, 4, 5, 3, 0, 2, 1, 4, 5, 3] : List Nat)),
    (6, 1, ([0, 5, 4, 4, 2, 3, 3, 2, 1, 2, 3, 0, 2, 1, 1, 5, 0, 2, 1, 4, 2, 0, 3, 5, 4, 1, 0, 0, 2, 4, 1, 5, 3, 3, 4, 1, 2, 0, 3, 5, 1, 4, 5, 3, 2, 4, 4, 5, 3, 0, 5, 4, 5, 0, 0, 5, 1, 1, 2, 3] : List Nat)),
    (2, 1, ([0, 1, 0, 0, 0, 1, 1, 0, 1, 0, 1, 0, 0, 1, 1, 1, 0, 0, 1, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 1, 1, 1, 1, 0, 1, 0, 0, 1, 1, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 1, 0, 1, 0, 0, 1, 1, 1, 0, 1] : List Nat)),
    (2, 1, ([0, 1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 1, 0] : List Nat))] : List (Nat × Nat × List Nat))

end Pilot.LinT

namespace Pilot.LinT
open Pilot Pilot.NodesL

-- the class table of q = 95
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def t95 : Tab :=
  mkTab 8 ([1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 13, 14, 16, 17, 18, 21, 22, 23, 24, 26, 27, 28, 29, 31, 32, 33, 34, 36, 37, 39, 41, 42, 43, 44, 46, 47, 48, 49, 51, 52, 53, 54, 56, 58, 59, 61, 62, 63, 64, 66, 67, 68, 69, 71, 72, 73, 74, 77, 78, 79, 81, 82, 83, 84, 86, 87, 88, 89, 91, 92, 93, 94] : List Nat) ([0, 7, 1, 5, 8, 6, 3, 2, 3, 6, 8, 4, 1, 7, 0, 7, 1, 5, 4, 6, 3, 2, 2, 6, 8, 4, 5, 7, 0, 0, 1, 5, 4, 8, 3, 2, 2, 3, 8, 4, 5, 1, 0, 0, 7, 5, 4, 8, 6, 2, 2, 3, 6, 4, 5, 1, 7, 0, 7, 1, 4, 8, 6, 3, 2, 3, 6, 8, 5, 1, 7, 0] : List Nat)
    ([(1, 0, ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Nat)),
    (4, 1, ([0, 1, 3, 2, 0, 3, 3, 2, 0, 1, 3, 0, 0, 3, 3, 2, 1, 1, 2, 0, 1, 1, 0, 2, 1, 3, 0, 0, 1, 2, 2, 3, 1, 2, 2, 3, 3, 2, 2, 1, 3, 2, 2, 1, 0, 0, 3, 1, 2, 0, 1, 1, 0, 2, 1, 1, 2, 3, 3, 0, 0, 3, 1, 0, 2, 3, 3, 0, 2, 3, 1, 0] : List Nat)),
    (2, 1, ([0, 1, 1, 0, 0, 0, 1, 0, 0, 1, 1, 1, 0, 0, 1, 1, 1, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0, 1] : List Nat)),
    (4, 1, ([0, 1, 3, 2, 0, 1, 3, 2, 0, 1, 3, 2, 0, 1, 3, 0, 1, 3, 2, 0, 1, 3, 2, 0, 1, 3, 2, 0, 1, 2, 0, 1, 3, 2, 0, 1, 3, 2, 0, 1, 3, 2, 0, 3, 2, 0, 1, 3, 2, 0, 1, 3, 2, 0, 1, 3, 2, 1, 3, 2, 0, 1, 3, 2, 0, 1, 3, 2, 0, 1, 3, 2] : List Nat)),
    (2, 1, ([0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0] : List Nat)),
    (2, 1, ([0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 1, 1, 0, 0, 1, 0, 0, 0, 1, 1, 1, 0, 1, 1, 0, 0, 1, 0, 0, 0, 1, 1, 1, 0, 1, 1, 0, 0, 0, 1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1] : List Nat))] : List (Nat × Nat × List Nat))

end Pilot.LinT

namespace Pilot.LinT
open Pilot Pilot.NodesL

-- the class table of q = 85
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def t85 : Tab :=
  mkTab 8 ([1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 13, 14, 16, 18, 19, 21, 22, 23, 24, 26, 27, 28, 29, 31, 32, 33, 36, 37, 38, 39, 41, 42, 43, 44, 46, 47, 48, 49, 52, 53, 54, 56, 57, 58, 59, 61, 62, 63, 64, 66, 67, 69, 71, 72, 73, 74, 76, 77, 78, 79, 81, 82, 83, 84] : List Nat) ([0, 2, 1, 4, 3, 3, 6, 2, 3, 5, 0, 5, 0, 4, 6, 4, 5, 7, 7, 2, 3, 7, 1, 5, 2, 4, 6, 1, 0, 1, 7, 6, 6, 7, 1, 0, 1, 6, 4, 2, 5, 1, 7, 3, 2, 7, 7, 5, 4, 6, 4, 0, 5, 0, 5, 3, 2, 6, 3, 3, 4, 1, 2, 0] : List Nat)
    ([(1, 0, ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Nat)),
    (4, 1, ([0, 3, 0, 2, 3, 2, 1, 0, 1, 2, 1, 1, 2, 3, 2, 2, 0, 2, 1, 0, 0, 0, 3, 1, 1, 1, 2, 0, 3, 1, 1, 1, 3, 3, 3, 1, 2, 0, 3, 3, 3, 1, 2, 2, 2, 3, 0, 2, 0, 0, 1, 0, 3, 3, 0, 3, 2, 3, 0, 1, 0, 2, 1, 2] : List Nat)),
    (2, 1, ([0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 0, 1, 0, 1, 0, 0, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 0, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0] : List Nat)),
    (4, 1, ([0, 1, 0, 2, 1, 0, 3, 0, 1, 2, 1, 1, 0, 1, 0, 0, 2, 2, 3, 2, 0, 2, 1, 3, 1, 1, 2, 2, 1, 1, 1, 1, 3, 3, 3, 3, 0, 0, 3, 3, 1, 3, 0, 2, 0, 1, 0, 0, 2, 2, 3, 2, 3, 3, 0, 3, 2, 1, 2, 3, 0, 2, 3, 2] : List Nat)),
    (2, 1, ([0, 1, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 1, 1, 0, 1, 1, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1, 0] : List Nat)),
    (2, 1, ([0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0] : List Nat))] : List (Nat × Nat × List Nat))

end Pilot.LinT

namespace Pilot.LinT
open Pilot Pilot.NodesL

-- the class table of q = 87
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def t87 : Tab :=
  mkTab 8 ([1, 2, 4, 5, 7, 8, 10, 11, 13, 14, 16, 17, 19, 20, 22, 23, 25, 26, 28, 31, 32, 34, 35, 37, 38, 40, 41, 43, 44, 46, 47, 49, 50, 52, 53, 55, 56, 59, 61, 62, 64, 65, 67, 68, 70, 71, 73, 74, 76, 77, 79, 80, 82, 83, 85, 86] : List Nat) ([0, 3, 6, 3, 1, 2, 6, 5, 5, 4, 5, 0, 6, 2, 1, 4, 6, 1, 0, 3, 1, 3, 4, 2, 2, 5, 0, 4, 4, 0, 5, 2, 2, 4, 3, 1, 3, 0, 1, 6, 4, 1, 2, 6, 0, 5, 4, 5, 5, 6, 2, 1, 3, 6, 3, 0] : List Nat)
    ([(1, 0, ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Nat)),
    (4, 1, ([0, 1, 2, 0, 0, 3, 1, 1, 2, 1, 0, 1, 3, 2, 2, 2, 0, 3, 2, 3, 1, 2, 0, 1, 0, 3, 3, 3, 3, 3, 3, 0, 1, 0, 2, 1, 3, 2, 3, 0, 2, 2, 2, 3, 1, 0, 1, 2, 1, 1, 3, 0, 0, 2, 1, 0] : List Nat)),
    (2, 1, ([0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 1, 1, 0, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1, 0, 1, 0, 0, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 1, 1] : List Nat)),
    (4, 1, ([0, 1, 2, 2, 0, 3, 3, 1, 2, 1, 0, 1, 1, 0, 2, 0, 0, 3, 2, 1, 1, 2, 2, 3, 2, 1, 3, 1, 3, 1, 3, 0, 1, 0, 0, 3, 3, 0, 1, 2, 2, 0, 2, 3, 3, 2, 3, 0, 3, 1, 1, 2, 0, 0, 3, 2] : List Nat)),
    (2, 1, ([0, 1, 0, 0, 0, 1, 1, 1, 0, 1, 0, 1, 1, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 0, 1, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 1, 0, 1, 1, 1, 0, 0, 0, 1, 0] : List Nat)),
    (2, 1, ([0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1] : List Nat))] : List (Nat × Nat × List Nat))

end Pilot.LinT

namespace Pilot.LinT
open Pilot Pilot.NodesL

-- the class table of q = 45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def t45 : Tab :=
  mkTab 24 ([1, 2, 4, 7, 8, 11, 13, 14, 16, 17, 19, 22, 23, 26, 28, 29, 31, 32, 34, 37, 38, 41, 43, 44] : List Nat) ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Nat)
    ([(1, 0, ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Nat)),
    (12, 1, ([0, 1, 2, 1, 3, 4, 11, 2, 4, 9, 6, 5, 11, 0, 3, 10, 8, 5, 10, 9, 7, 8, 7, 6] : List Nat)),
    (3, 1, ([0, 1, 2, 1, 0, 1, 2, 2, 1, 0, 0, 2, 2, 0, 0, 1, 2, 2, 1, 0, 1, 2, 1, 0] : List Nat)),
    (4, 1, ([0, 3, 2, 3, 1, 0, 1, 2, 0, 3, 2, 3, 1, 0, 1, 2, 0, 3, 2, 3, 1, 0, 1, 2] : List Nat)),
    (4, 1, ([0, 3, 2, 1, 1, 2, 3, 0, 0, 3, 2, 1, 1, 2, 3, 0, 0, 3, 2, 1, 1, 2, 3, 0] : List Nat)),
    (2, 1, ([0, 1, 0, 0, 1, 1, 0, 1, 0, 1, 0, 0, 1, 1, 0, 1, 0, 1, 0, 0, 1, 1, 0, 1] : List Nat)),
    (12, 1, ([0, 1, 2, 7, 3, 10, 5, 8, 4, 9, 6, 11, 11, 6, 9, 4, 8, 5, 10, 3, 7, 2, 1, 0] : List Nat)),
    (6, 1, ([0, 2, 4, 5, 0, 5, 1, 1, 2, 0, 0, 1, 4, 3, 3, 5, 4, 4, 2, 3, 2, 1, 5, 3] : List Nat)),
    (6, 1, ([0, 5, 4, 5, 3, 2, 1, 4, 2, 3, 0, 1, 1, 0, 3, 2, 4, 1, 2, 3, 5, 4, 5, 0] : List Nat)),
    (6, 1, ([0, 5, 4, 2, 3, 5, 4, 1, 2, 3, 0, 4, 1, 3, 0, 5, 4, 1, 2, 0, 5, 1, 2, 3] : List Nat)),
    (2, 1, ([0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0] : List Nat)),
    (2, 1, ([0, 0, 0, 1, 0, 1, 1, 1, 0, 0, 0, 1, 0, 1, 1, 1, 0, 0, 0, 1, 0, 1, 1, 1] : List Nat))] : List (Nat × Nat × List Nat))

end Pilot.LinT

namespace Pilot.LinT
open Pilot Pilot.NodesL

-- the class table of q = 39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def t39 : Tab :=
  mkTab 24 ([1, 2, 4, 5, 7, 8, 10, 11, 14, 16, 17, 19, 20, 22, 23, 25, 28, 29, 31, 32, 34, 35, 37, 38] : List Nat) ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Nat)
    ([(1, 0, ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Nat)),
    (12, 1, ([0, 7, 2, 3, 11, 9, 10, 1, 6, 4, 8, 5, 5, 8, 4, 6, 1, 10, 9, 11, 3, 2, 7, 0] : List Nat)),
    (3, 1, ([0, 1, 2, 0, 2, 0, 1, 1, 0, 1, 2, 2, 2, 2, 1, 0, 1, 1, 0, 2, 0, 2, 1, 0] : List Nat)),
    (6, 1, ([0, 2, 4, 0, 1, 0, 2, 2, 3, 2, 1, 1, 4, 4, 5, 0, 5, 5, 3, 4, 3, 1, 5, 3] : List Nat)),
    (2, 1, ([0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 1, 1, 0, 1, 1, 1, 1] : List Nat)),
    (2, 1, ([0, 1, 0, 1, 1, 1, 0, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 1, 1, 1, 0, 1, 0] : List Nat)),
    (2, 1, ([0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1] : List Nat)),
    (12, 1, ([0, 7, 2, 3, 5, 9, 10, 1, 0, 4, 2, 11, 5, 8, 10, 6, 7, 4, 3, 11, 9, 8, 1, 6] : List Nat)),
    (6, 1, ([0, 5, 4, 3, 4, 3, 2, 5, 3, 2, 1, 4, 1, 4, 5, 0, 2, 5, 0, 1, 0, 1, 2, 3] : List Nat)),
    (6, 1, ([0, 5, 4, 3, 1, 3, 2, 5, 0, 2, 4, 1, 1, 4, 2, 0, 5, 2, 3, 1, 3, 4, 5, 0] : List Nat)),
    (4, 1, ([0, 1, 2, 1, 3, 3, 2, 3, 0, 0, 2, 1, 3, 0, 2, 2, 1, 0, 1, 1, 3, 0, 3, 2] : List Nat)),
    (4, 1, ([0, 1, 2, 1, 1, 3, 2, 3, 2, 0, 0, 3, 3, 0, 0, 2, 3, 2, 3, 1, 1, 2, 1, 0] : List Nat))] : List (Nat × Nat × List Nat))

end Pilot.LinT

namespace Pilot.LinT
open Pilot Pilot.NodesL

-- the class table of q = 35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def t35 : Tab :=
  mkTab 24 ([1, 2, 3, 4, 6, 8, 9, 11, 12, 13, 16, 17, 18, 19, 22, 23, 24, 26, 27, 29, 31, 32, 33, 34] : List Nat) ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Nat)
    ([(1, 0, ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Nat)),
    (3, 1, ([0, 2, 1, 1, 0, 0, 2, 1, 2, 0, 2, 1, 1, 2, 0, 2, 1, 2, 0, 0, 1, 1, 2, 0] : List Nat)),
    (6, 1, ([0, 4, 5, 2, 3, 0, 4, 2, 1, 3, 4, 5, 2, 1, 0, 4, 5, 1, 3, 0, 5, 2, 1, 3] : List Nat)),
    (6, 1, ([0, 1, 5, 2, 0, 3, 4, 2, 1, 3, 4, 5, 5, 4, 3, 1, 2, 4, 3, 0, 2, 5, 1, 0] : List Nat)),
    (6, 1, ([0, 1, 2, 2, 3, 3, 4, 2, 4, 0, 4, 2, 5, 1, 3, 1, 5, 1, 0, 0, 5, 5, 4, 3] : List Nat)),
    (4, 1, ([0, 3, 1, 2, 0, 1, 2, 0, 3, 1, 0, 3, 1, 2, 3, 1, 2, 0, 3, 2, 0, 3, 1, 2] : List Nat)),
    (4, 1, ([0, 3, 3, 2, 2, 1, 2, 0, 1, 3, 0, 1, 1, 0, 3, 1, 0, 2, 1, 2, 2, 3, 3, 0] : List Nat)),
    (2, 1, ([0, 0, 1, 0, 1, 0, 0, 0, 1, 1, 0, 1, 0, 1, 0, 0, 1, 1, 1, 0, 1, 0, 1, 1] : List Nat)),
    (12, 1, ([0, 5, 7, 10, 0, 3, 2, 4, 5, 3, 8, 1, 7, 2, 9, 11, 10, 8, 9, 6, 4, 1, 11, 6] : List Nat)),
    (12, 1, ([0, 5, 1, 10, 6, 3, 2, 4, 11, 9, 8, 7, 7, 8, 9, 11, 4, 2, 3, 6, 10, 1, 5, 0] : List Nat)),
    (2, 1, ([0, 1, 1, 0, 0, 1, 0, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 0, 1, 0, 0, 1, 1, 0] : List Nat)),
    (2, 1, ([0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 0, 1] : List Nat))] : List (Nat × Nat × List Nat))

end Pilot.LinT

namespace Pilot.LinT
open Pilot Pilot.NodesL

-- the class table of q = 93
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def t93 : Tab :=
  mkTab 6 ([1, 2, 4, 5, 7, 8, 10, 11, 13, 14, 16, 17, 19, 20, 22, 23, 25, 26, 28, 29, 32, 34, 35, 37, 38, 40, 41, 43, 44, 46, 47, 49, 50, 52, 53, 55, 56, 58, 59, 61, 64, 65, 67, 68, 70, 71, 73, 74, 76, 77, 79, 80, 82, 83, 85, 86, 88, 89, 91, 92] : List Nat) ([0, 8, 6, 0, 6, 4, 8, 1, 7, 4, 2, 9, 8, 6, 9, 9, 0, 5, 2, 3, 0, 7, 6, 5, 6, 4, 8, 3, 7, 7, 2, 2, 8, 3, 9, 1, 0, 1, 2, 5, 8, 7, 0, 5, 4, 4, 1, 3, 4, 7, 9, 2, 6, 3, 9, 1, 5, 1, 3, 5] : List Nat)
    ([(1, 0, ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Nat)),
    (3, 1, ([0, 0, 0, 2, 1, 0, 2, 2, 2, 1, 0, 1, 1, 2, 2, 0, 1, 2, 1, 0, 0, 1, 0, 1, 1, 2, 2, 1, 2, 0, 0, 2, 1, 2, 2, 1, 1, 0, 1, 0, 0, 1, 2, 1, 0, 2, 2, 1, 1, 0, 1, 2, 2, 2, 0, 1, 2, 0, 0, 0] : List Nat)),
    (2, 1, ([0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1] : List Nat)),
    (6, 1, ([0, 3, 0, 1, 2, 3, 4, 1, 4, 5, 0, 5, 2, 1, 4, 3, 2, 1, 2, 3, 3, 2, 3, 2, 5, 4, 1, 2, 1, 0, 3, 4, 5, 4, 1, 2, 5, 0, 5, 0, 0, 5, 4, 5, 0, 1, 4, 5, 2, 3, 2, 1, 4, 1, 0, 5, 4, 3, 0, 3] : List Nat))] : List (Nat × Nat × List Nat))

end Pilot.LinT

namespace Pilot.LinT
open Pilot Pilot.NodesL

-- the class table of q = 99
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def t99 : Tab :=
  mkTab 6 ([1, 2, 4, 5, 7, 8, 10, 13, 14, 16, 17, 19, 20, 23, 25, 26, 28, 29, 31, 32, 34, 35, 37, 38, 40, 41, 43, 46, 47, 49, 50, 52, 53, 56, 58, 59, 61, 62, 64, 65, 67, 68, 70, 71, 73, 74, 76, 79, 80, 82, 83, 85, 86, 89, 91, 92, 94, 95, 97, 98] : List Nat) ([0, 3, 6, 7, 6, 9, 0, 8, 9, 2, 7, 4, 3, 5, 4, 1, 2, 1, 8, 5, 0, 3, 6, 7, 6, 9, 0, 8, 9, 2, 7, 4, 3, 5, 4, 1, 2, 1, 8, 5, 0, 3, 6, 7, 6, 9, 0, 8, 9, 2, 7, 4, 3, 5, 4, 1, 2, 1, 8, 5] : List Nat)
    ([(1, 0, ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Nat)),
    (2, 1, ([0, 1, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 1, 0, 1, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 1, 0, 1, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 1] : List Nat)),
    (3, 1, ([0, 1, 2, 2, 1, 0, 0, 2, 2, 1, 0, 0, 1, 2, 1, 0, 0, 1, 2, 2, 1, 0, 0, 1, 2, 2, 1, 0, 1, 2, 2, 1, 0, 1, 2, 2, 1, 0, 0, 1, 2, 2, 1, 0, 0, 1, 2, 1, 0, 0, 1, 2, 2, 0, 0, 1, 2, 2, 1, 0] : List Nat)),
    (6, 1, ([0, 5, 4, 4, 5, 3, 3, 1, 4, 2, 3, 3, 2, 4, 2, 0, 3, 5, 4, 1, 2, 3, 0, 2, 1, 1, 5, 3, 2, 4, 1, 5, 0, 2, 4, 4, 5, 3, 0, 5, 4, 1, 2, 0, 3, 5, 1, 5, 0, 0, 5, 1, 4, 0, 0, 2, 1, 1, 2, 3] : List Nat))] : List (Nat × Nat × List Nat))

end Pilot.LinT

namespace Pilot.LinT
open Pilot Pilot.NodesL

-- the class table of q = 75
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def t75 : Tab :=
  mkTab 8 ([1, 2, 4, 7, 8, 11, 13, 14, 16, 17, 19, 22, 23, 26, 28, 29, 31, 32, 34, 37, 38, 41, 43, 44, 46, 47, 49, 52, 53, 56, 58, 59, 61, 62, 64, 67, 68, 71, 73, 74] : List Nat) ([0, 4, 3, 0, 2, 4, 1, 4, 1, 2, 2, 3, 4, 0, 3, 3, 2, 0, 1, 1, 1, 1, 0, 2, 3, 3, 0, 4, 3, 2, 2, 1, 4, 1, 4, 2, 0, 3, 4, 0] : List Nat)
    ([(1, 0, ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Nat)),
    (4, 1, ([0, 1, 2, 1, 3, 0, 3, 2, 0, 1, 2, 1, 3, 0, 3, 2, 0, 1, 2, 1, 3, 0, 3, 2, 0, 1, 2, 1, 3, 0, 3, 2, 0, 1, 2, 1, 3, 0, 3, 2] : List Nat)),
    (2, 1, ([0, 0, 0, 1, 0, 1, 1, 1, 0, 0, 0, 1, 0, 1, 1, 1, 0, 0, 0, 1, 0, 1, 1, 1, 0, 0, 0, 1, 0, 1, 1, 1, 0, 0, 0, 1, 0, 1, 1, 1] : List Nat)),
    (4, 1, ([0, 3, 2, 1, 1, 2, 3, 0, 0, 3, 2, 1, 1, 2, 3, 0, 0, 3, 2, 1, 1, 2, 3, 0, 0, 3, 2, 1, 1, 2, 3, 0, 0, 3, 2, 1, 1, 2, 3, 0] : List Nat)),
    (2, 1, ([0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0] : List Nat)),
    (2, 1, ([0, 1, 0, 0, 1, 1, 0, 1, 0, 1, 0, 0, 1, 1, 0, 1, 0, 1, 0, 0, 1, 1, 0, 1, 0, 1, 0, 0, 1, 1, 0, 1, 0, 1, 0, 0, 1, 1, 0, 1] : List Nat))] : List (Nat × Nat × List Nat))

end Pilot.LinT

namespace Pilot.LinT
open Pilot Pilot.NodesL

-- the class table of q = 55
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def t55 : Tab :=
  mkTab 8 ([1, 2, 3, 4, 6, 7, 8, 9, 12, 13, 14, 16, 17, 18, 19, 21, 23, 24, 26, 27, 28, 29, 31, 32, 34, 36, 37, 38, 39, 41, 42, 43, 46, 47, 48, 49, 51, 52, 53, 54] : List Nat) ([0, 4, 2, 3, 1, 3, 2, 4, 0, 4, 2, 1, 1, 3, 2, 0, 0, 4, 3, 1, 1, 3, 4, 0, 0, 2, 3, 1, 1, 2, 4, 0, 4, 2, 3, 1, 3, 2, 4, 0] : List Nat)
    ([(1, 0, ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Nat)),
    (4, 1, ([0, 3, 3, 2, 2, 3, 1, 2, 1, 1, 2, 0, 3, 1, 0, 2, 3, 0, 0, 1, 1, 0, 0, 3, 2, 0, 1, 3, 0, 2, 1, 1, 2, 1, 3, 2, 2, 3, 3, 0] : List Nat)),
    (2, 1, ([0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 1, 0, 1, 0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 0, 1, 1] : List Nat)),
    (4, 1, ([0, 1, 3, 2, 0, 1, 3, 2, 1, 3, 2, 0, 1, 3, 2, 0, 3, 2, 0, 1, 3, 2, 0, 1, 2, 0, 1, 3, 2, 0, 1, 3, 0, 1, 3, 2, 0, 1, 3, 2] : List Nat)),
    (2, 1, ([0, 1, 1, 0, 0, 1, 1, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 1, 1, 0, 0, 1, 1, 0] : List Nat)),
    (2, 1, ([0, 1, 0, 0, 1, 1, 1, 0, 0, 1, 0, 0, 1, 1, 1, 1, 0, 1, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 1] : List Nat))] : List (Nat × Nat × List Nat))

end Pilot.LinT

namespace Pilot.LinT
open Pilot Pilot.NodesL

-- the class table of q = 81
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def t81 : Tab :=
  mkTab 6 ([1, 2, 4, 5, 7, 8, 10, 11, 13, 14, 16, 17, 19, 20, 22, 23, 25, 26, 28, 29, 31, 32, 34, 35, 37, 38, 40, 41, 43, 44, 46, 47, 49, 50, 52, 53, 55, 56, 58, 59, 61, 62, 64, 65, 67, 68, 70, 71, 73, 74, 76, 77, 79, 80] : List Nat) ([0, 5, 1, 7, 8, 6, 3, 2, 4, 4, 2, 3, 6, 8, 7, 1, 5, 0, 0, 5, 1, 7, 8, 6, 3, 2, 4, 4, 2, 3, 6, 8, 7, 1, 5, 0, 0, 5, 1, 7, 8, 6, 3, 2, 4, 4, 2, 3, 6, 8, 7, 1, 5, 0] : List Nat)
    ([(1, 0, ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Nat)),
    (2, 1, ([0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1] : List Nat)),
    (3, 1, ([0, 1, 0, 2, 0, 1, 1, 2, 0, 2, 0, 0, 2, 2, 0, 2, 2, 2, 1, 0, 1, 1, 1, 0, 2, 1, 1, 1, 1, 2, 0, 1, 1, 1, 0, 1, 2, 2, 2, 0, 2, 2, 0, 0, 2, 0, 2, 1, 1, 0, 2, 0, 1, 0] : List Nat)),
    (6, 1, ([0, 5, 0, 1, 0, 5, 2, 1, 0, 1, 0, 3, 4, 1, 0, 1, 4, 1, 2, 3, 2, 5, 2, 3, 4, 5, 2, 5, 2, 1, 0, 5, 2, 5, 0, 5, 4, 1, 4, 3, 4, 1, 0, 3, 4, 3, 4, 5, 2, 3, 4, 3, 2, 3] : List Nat))] : List (Nat × Nat × List Nat))

end Pilot.LinT

namespace Pilot.LinT
open Pilot Pilot.NodesL

-- the class table of q = 51
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def t51 : Tab :=
  mkTab 8 ([1, 2, 4, 5, 7, 8, 10, 11, 13, 14, 16, 19, 20, 22, 23, 25, 26, 28, 29, 31, 32, 35, 37, 38, 40, 41, 43, 44, 46, 47, 49, 50] : List Nat) ([0, 2, 0, 1, 3, 2, 3, 3, 0, 1, 0, 2, 1, 1, 3, 2, 2, 3, 1, 1, 2, 0, 1, 0, 3, 3, 2, 3, 1, 0, 2, 0] : List Nat)
    ([(1, 0, ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Nat)),
    (4, 1, ([0, 3, 3, 0, 1, 2, 3, 2, 1, 1, 2, 1, 3, 2, 0, 0, 0, 0, 2, 3, 1, 2, 1, 1, 2, 3, 2, 1, 0, 3, 3, 0] : List Nat)),
    (2, 1, ([0, 1, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1, 1, 0] : List Nat)),
    (4, 1, ([0, 1, 3, 0, 3, 0, 1, 2, 1, 1, 2, 1, 3, 0, 0, 0, 2, 2, 2, 1, 3, 0, 3, 3, 0, 3, 2, 1, 2, 1, 3, 2] : List Nat)),
    (2, 1, ([0, 1, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 1, 1, 1, 1, 1, 1, 0, 0, 0, 1, 1, 0, 1] : List Nat)),
    (2, 1, ([0, 0, 1, 0, 0, 1, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 1, 1, 0, 1, 1] : List Nat))] : List (Nat × Nat × List Nat))

end Pilot.LinT

namespace Pilot.LinT
open Pilot Pilot.NodesL

-- the class table of q = 69
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def t69 : Tab :=
  mkTab 4 ([1, 2, 4, 5, 7, 8, 10, 11, 13, 14, 16, 17, 19, 20, 22, 25, 26, 28, 29, 31, 32, 34, 35, 37, 38, 40, 41, 43, 44, 47, 49, 50, 52, 53, 55, 56, 58, 59, 61, 62, 64, 65, 67, 68] : List Nat) ([0, 6, 1, 3, 2, 7, 9, 5, 9, 8, 2, 10, 1, 4, 0, 6, 4, 3, 10, 7, 8, 5, 5, 8, 7, 10, 3, 4, 6, 0, 4, 1, 10, 2, 8, 9, 5, 9, 7, 2, 3, 1, 6, 0] : List Nat)
    ([(1, 0, ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Nat)),
    (2, 1, ([0, 1, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 1, 0, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1, 0] : List Nat)),
    (2, 1, ([0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1] : List Nat)),
    (2, 1, ([0, 0, 0, 1, 1, 0, 1, 1, 0, 1, 0, 1, 1, 1, 1, 0, 0, 1, 0, 0, 0, 1, 0, 1, 1, 1, 0, 1, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 1, 1, 1] : List Nat))] : List (Nat × Nat × List Nat))

end Pilot.LinT

namespace Pilot.LinT
open Pilot Pilot.NodesL

-- the class table of q = 49
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def t49 : Tab :=
  mkTab 6 ([1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40, 41, 43, 44, 45, 46, 47, 48] : List Nat) ([0, 5, 1, 3, 1, 6, 1, 2, 6, 5, 4, 5, 2, 6, 4, 0, 0, 4, 3, 3, 2, 2, 3, 3, 4, 0, 0, 4, 6, 2, 5, 4, 5, 6, 2, 1, 6, 1, 3, 1, 5, 0] : List Nat)
    ([(1, 0, ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Nat)),
    (2, 1, ([0, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 1] : List Nat)),
    (3, 1, ([0, 2, 1, 1, 2, 0, 0, 2, 1, 1, 2, 0, 0, 2, 1, 1, 2, 0, 0, 2, 1, 1, 2, 0, 0, 2, 1, 1, 2, 0, 0, 2, 1, 1, 2, 0, 0, 2, 1, 1, 2, 0] : List Nat)),
    (6, 1, ([0, 4, 5, 2, 1, 3, 0, 4, 5, 2, 1, 3, 0, 4, 5, 2, 1, 3, 0, 4, 5, 2, 1, 3, 0, 4, 5, 2, 1, 3, 0, 4, 5, 2, 1, 3, 0, 4, 5, 2, 1, 3] : List Nat))] : List (Nat × Nat × List Nat))

end Pilot.LinT

namespace Pilot.LinT
open Pilot Pilot.NodesL

-- the class table of q = 33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def t33 : Tab :=
  mkTab 20 ([1, 2, 4, 5, 7, 8, 10, 13, 14, 16, 17, 19, 20, 23, 25, 26, 28, 29, 31, 32] : List Nat) ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Nat)
    ([(1, 0, ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Nat)),
    (5, 1, ([0, 3, 1, 2, 1, 4, 0, 3, 4, 2, 2, 4, 3, 0, 4, 1, 2, 1, 3, 0] : List Nat)),
    (10, 1, ([0, 1, 2, 4, 7, 3, 5, 1, 8, 4, 9, 3, 6, 0, 8, 2, 9, 7, 6, 5] : List Nat)),
    (2, 1, ([0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1] : List Nat)),
    (2, 1, ([0, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0, 1, 1, 1, 0, 1, 1, 0, 0, 0] : List Nat)),
    (10, 1, ([0, 1, 2, 9, 2, 3, 0, 6, 3, 4, 9, 8, 1, 5, 8, 7, 4, 7, 6, 5] : List Nat)),
    (10, 1, ([0, 6, 2, 9, 7, 8, 5, 1, 3, 4, 4, 3, 1, 5, 8, 7, 9, 2, 6, 0] : List Nat)),
    (2, 1, ([0, 1, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 1] : List Nat))] : List (Nat × Nat × List Nat))

end Pilot.LinT

namespace Pilot.LinT
open Pilot Pilot.NodesL

-- the class table of q = 57
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def t57 : Tab :=
  mkTab 6 ([1, 2, 4, 5, 7, 8, 10, 11, 13, 14, 16, 17, 20, 22, 23, 25, 26, 28, 29, 31, 32, 34, 35, 37, 40, 41, 43, 44, 46, 47, 49, 50, 52, 53, 55, 56] : List Nat) ([0, 5, 4, 2, 0, 3, 1, 0, 1, 5, 2, 2, 0, 5, 4, 4, 0, 4, 1, 3, 1, 1, 2, 3, 5, 5, 2, 4, 3, 4, 0, 3, 5, 1, 2, 3] : List Nat)
    ([(1, 0, ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Nat)),
    (2, 1, ([0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1] : List Nat)),
    (3, 1, ([0, 0, 2, 2, 1, 1, 1, 2, 2, 1, 0, 1, 0, 2, 2, 1, 1, 0, 1, 0, 2, 0, 0, 2, 0, 2, 2, 1, 1, 0, 2, 0, 1, 0, 1, 2] : List Nat)),
    (6, 1, ([0, 3, 4, 1, 2, 5, 2, 1, 4, 5, 0, 5, 3, 4, 1, 2, 5, 0, 5, 0, 1, 0, 3, 4, 0, 1, 4, 5, 2, 3, 4, 3, 2, 3, 2, 1] : List Nat))] : List (Nat × Nat × List Nat))

end Pilot.LinT

namespace Pilot.LinT
open Pilot Pilot.NodesL

-- the class table of q = 25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def t25 : Tab :=
  mkTab 20 ([1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 13, 14, 16, 17, 18, 19, 21, 22, 23, 24] : List Nat) ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Nat)
    ([(1, 0, ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Nat)),
    (5, 1, ([0, 2, 4, 4, 1, 0, 1, 3, 2, 3, 3, 2, 3, 1, 0, 1, 4, 4, 2, 0] : List Nat)),
    (10, 1, ([0, 9, 3, 8, 2, 5, 7, 6, 4, 1, 1, 4, 6, 7, 5, 2, 8, 3, 9, 0] : List Nat)),
    (4, 1, ([0, 1, 3, 2, 0, 1, 3, 2, 0, 1, 3, 2, 0, 1, 3, 2, 0, 1, 3, 2] : List Nat)),
    (20, 1, ([0, 13, 11, 6, 4, 5, 19, 2, 8, 17, 7, 18, 12, 9, 15, 14, 16, 1, 3, 10] : List Nat)),
    (2, 1, ([0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0] : List Nat))] : List (Nat × Nat × List Nat))

end Pilot.LinT

namespace Pilot.LinT
open Pilot Pilot.NodesL

-- the class table of q = 27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def t27 : Tab :=
  mkTab 18 ([1, 2, 4, 5, 7, 8, 10, 11, 13, 14, 16, 17, 19, 20, 22, 23, 25, 26] : List Nat) ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Nat)
    ([(1, 0, ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Nat)),
    (3, 1, ([0, 2, 1, 1, 2, 0, 0, 2, 1, 1, 2, 0, 0, 2, 1, 1, 2, 0] : List Nat)),
    (6, 1, ([0, 1, 2, 5, 4, 3, 0, 1, 2, 5, 4, 3, 0, 1, 2, 5, 4, 3] : List Nat)),
    (9, 1, ([0, 5, 1, 7, 8, 6, 3, 2, 4, 4, 2, 3, 6, 8, 7, 1, 5, 0] : List Nat)),
    (2, 1, ([0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1] : List Nat)),
    (18, 1, ([0, 1, 2, 5, 16, 3, 6, 13, 8, 17, 4, 15, 12, 7, 14, 11, 10, 9] : List Nat))] : List (Nat × Nat × List Nat))

end Pilot.LinT

namespace Pilot.LinT
open Pilot Pilot.NodesL

-- the class table of q = 21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def t21 : Tab :=
  mkTab 12 ([1, 2, 4, 5, 8, 10, 11, 13, 16, 17, 19, 20] : List Nat) ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Nat)
    ([(1, 0, ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Nat)),
    (3, 1, ([0, 2, 1, 2, 0, 1, 1, 0, 2, 1, 2, 0] : List Nat)),
    (2, 1, ([0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 1, 1] : List Nat)),
    (6, 1, ([0, 4, 2, 1, 0, 5, 2, 3, 4, 5, 1, 3] : List Nat)),
    (2, 1, ([0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1] : List Nat)),
    (6, 1, ([0, 1, 2, 1, 3, 2, 5, 0, 4, 5, 4, 3] : List Nat)),
    (2, 1, ([0, 1, 0, 0, 1, 1, 1, 1, 0, 0, 1, 0] : List Nat)),
    (6, 1, ([0, 1, 2, 4, 3, 5, 5, 3, 4, 2, 1, 0] : List Nat))] : List (Nat × Nat × List Nat))

end Pilot.LinT

namespace Pilot.LinT
open Pilot Pilot.NodesL

-- the class table of q = 15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def t15 : Tab :=
  mkTab 8 ([1, 2, 4, 7, 8, 11, 13, 14] : List Nat) ([0, 0, 0, 0, 0, 0, 0, 0] : List Nat)
    ([(1, 0, ([0, 0, 0, 0, 0, 0, 0, 0] : List Nat)),
    (2, 1, ([0, 0, 0, 1, 0, 1, 1, 1] : List Nat)),
    (4, 1, ([0, 1, 2, 1, 3, 0, 3, 2] : List Nat)),
    (4, 1, ([0, 1, 2, 3, 3, 2, 1, 0] : List Nat)),
    (2, 1, ([0, 1, 0, 1, 1, 0, 1, 0] : List Nat)),
    (2, 1, ([0, 1, 0, 0, 1, 1, 0, 1] : List Nat))] : List (Nat × Nat × List Nat))

end Pilot.LinT

