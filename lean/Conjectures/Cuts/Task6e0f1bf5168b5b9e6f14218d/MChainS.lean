import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.MParams
-- Pilot engine ChainS (agent L2, round 14, Nd memory re-plan; ENGINE_SEMANTICS 19): the P extract boxes split by
-- chain levels (and level 2 of a complex word by coordinate), so that every box declaration stays below the
-- 5.5 G compile cap.  Every chain step repeats the expressions of its ChainH / ChainPX / CheckP original in the
-- same order: each output of a split box equals the matching output of the one-box body (bodyR, bodyRt, bodyGT,
-- bodyGTs, bodyCX), the values a later box reads are stored in the record of an earlier box (recB2, read back by
-- fldAt / wordsAt) and checked below 2^K (fitW, in the ok bit).  Mirror: _work/leanL/chains.py (literal traced
-- transliteration; every split output checked equal to the one-box output on real-size synthetic words).
--   cstL2, cstL3, cstL45, cstL67, cstL47 : the ChainH.cstS fields of a box (cstS expressions, the other fields 0)
--   chainR2, chainR3, chainR3t, chainV24, chainR45, chainR67 : chainRc / chainRt by levels
--   chainG2, chainG3, chainG3s, chainG45, chainG67 : chainG / chainGs by levels; okT : the T chain check alone
--   chainC2r, chainC2i, chainC3, chainC4, chainC5, chainC67 : chainCX (level 2 by coordinate)
--   bodyRa .. bodyR67, bodyGa .. bodyG67, opsC2, bodyC2r, bodyC2i, bodyC3, bodyC5 : order-1 forms, certificates
--   flipR, fitW : one output of fixR, stored words below 2^K
--   (agent L5) bodyR4, bodyR5, bodyG4, bodyG5 : q69-size fine split; bodyPF01 / PF2 / PG01 / PG2 : product groups of
--   level 2; chainT2 / chainT37, chainZ2 / chainZ37, chainE2 / chainE37 : U chains split at level 2
namespace Pilot

noncomputable section

namespace ChainS

open ChainH ChainPX CheckP Check95 NodesU ChainU

/-! ### Restricted constant builders -/

/-- the cstS fields of level 2: p22, mh2, ms2, cd2, lm2 (the other fields 0) -/
def cstL2 {α : Type} (h w m2 m3 m4 m5 m6 m7 : Nat) (k : CS → α) : α :=
  natStrict (1 <<< (m2 * (2*h*w))) fun p22 =>
  natStrict (p22 / ((1 <<< (2*h*w)) - 1)) fun onw =>
  natStrict (onw * patHi h w) fun mh2 =>
  natStrict (onw * patBias h w) fun ms2 =>
  natStrict (onw * patCd h w) fun cd2 =>
  natStrict (p22 - 1) fun lm2 =>
  k ⟨mh2, 0, 0, 0, 0, 0, ms2, 0, cd2, 0, 0, 0, 0, 0, p22, 0, 0, 0, lm2, 0, 0, 0, 0, 0, 0⟩

/-- the cstS fields of levels 2, 3: p22, mh2, mh3, ms2, cd2, cd3, lm2, k22, p24, lm4 -/
def cstL3 {α : Type} (h w m2 m3 m4 m5 m6 m7 : Nat) (k : CS → α) : α :=
  natStrict (1 <<< (m2 * (2*h*w))) fun p22 =>
  natStrict (p22 / ((1 <<< (2*h*w)) - 1)) fun onw =>
  natStrict (onw * patHi h w) fun mh2 =>
  natStrict (mh2 >>> ((m2 - m3) * (2*h*w))) fun mh3 =>
  natStrict (onw * patBias h w) fun ms2 =>
  natStrict (onw * patCd h w) fun cd2 =>
  natStrict (cd2 >>> ((m2 - m3) * (2*h*w))) fun cd3 =>
  natStrict (p22 - 1) fun lm2 =>
  natStrict (p22 - cd2) fun k22 =>
  natStrict (1 <<< (m4 * (2*h*w))) fun p24 =>
  natStrict (p24 - 1) fun lm4 =>
  k ⟨mh2, mh3, 0, 0, 0, 0, ms2, 0, cd2, cd3, 0, 0, 0, 0, p22, p24, 0, 0, lm2, lm4, 0, 0, k22, 0, 0⟩

/-- (agent L5) the cstS fields read by bodyC3c / chainC3: p22, mh2, mh3, ms2, cd2, cd3, lm2 (cstL3 without k22, p24,
    lm4) -/
def cstL3c {α : Type} (h w m2 m3 m4 m5 m6 m7 : Nat) (k : CS → α) : α :=
  natStrict (1 <<< (m2 * (2*h*w))) fun p22 =>
  natStrict (p22 / ((1 <<< (2*h*w)) - 1)) fun onw =>
  natStrict (onw * patHi h w) fun mh2 =>
  natStrict (mh2 >>> ((m2 - m3) * (2*h*w))) fun mh3 =>
  natStrict (onw * patBias h w) fun ms2 =>
  natStrict (onw * patCd h w) fun cd2 =>
  natStrict (cd2 >>> ((m2 - m3) * (2*h*w))) fun cd3 =>
  natStrict (p22 - 1) fun lm2 =>
  k ⟨mh2, mh3, 0, 0, 0, 0, ms2, 0, cd2, cd3, 0, 0, 0, 0, p22, 0, 0, 0, lm2, 0, 0, 0, 0, 0, 0⟩

/-- (agent L5) the cstS fields read by bodyR3 (level 3 of a real word from a stored f2): p22, mh2, mh3, ms2, cd2,
    cd3, k22 (lm4 = 0: the unused v24 of chainR3 is then 0) -/
def cstL3r {α : Type} (h w m2 m3 m4 m5 m6 m7 : Nat) (k : CS → α) : α :=
  natStrict (1 <<< (m2 * (2*h*w))) fun p22 =>
  natStrict (p22 / ((1 <<< (2*h*w)) - 1)) fun onw =>
  natStrict (onw * patHi h w) fun mh2 =>
  natStrict (mh2 >>> ((m2 - m3) * (2*h*w))) fun mh3 =>
  natStrict (onw * patBias h w) fun ms2 =>
  natStrict (onw * patCd h w) fun cd2 =>
  natStrict (cd2 >>> ((m2 - m3) * (2*h*w))) fun cd3 =>
  natStrict (p22 - cd2) fun k22 =>
  k ⟨mh2, mh3, 0, 0, 0, 0, ms2, 0, cd2, cd3, 0, 0, 0, 0, p22, 0, 0, 0, 0, 0, 0, 0, k22, 0, 0⟩

/-- the cstS fields of levels 4, 5: p22, mh2, mh4, mh5, mh7, ms2, cd2, cd4, cd5, k22, p24, lm4, k24, p26, lm6 -/
def cstL45 {α : Type} (h w m2 m3 m4 m5 m6 m7 : Nat) (k : CS → α) : α :=
  natStrict (1 <<< (m2 * (2*h*w))) fun p22 =>
  natStrict (p22 / ((1 <<< (2*h*w)) - 1)) fun onw =>
  natStrict (onw * patHi h w) fun mh2 =>
  natStrict (mh2 >>> ((m2 - m4) * (2*h*w))) fun mh4 =>
  natStrict (mh2 >>> ((m2 - m5) * (2*h*w))) fun mh5 =>
  natStrict (mh2 >>> ((m2 - m7) * (2*h*w))) fun mh7 =>
  natStrict (onw * patBias h w) fun ms2 =>
  natStrict (onw * patCd h w) fun cd2 =>
  natStrict (cd2 >>> ((m2 - m4) * (2*h*w))) fun cd4 =>
  natStrict (cd2 >>> ((m2 - m5) * (2*h*w))) fun cd5 =>
  natStrict (p22 - cd2) fun k22 =>
  natStrict (1 <<< (m4 * (2*h*w))) fun p24 =>
  natStrict (p24 - 1) fun lm4 =>
  natStrict (p24 - cd4) fun k24 =>
  natStrict (1 <<< (m6 * (2*h*w))) fun p26 =>
  natStrict (p26 - 1) fun lm6 =>
  k ⟨mh2, 0, mh4, mh5, 0, mh7, ms2, 0, cd2, 0, cd4, cd5, 0, 0, p22, p24, p26, 0, 0, lm4, lm6, 0, k22, k24, 0⟩

/-- the cstS fields of levels 6, 7: p22, mh2, mh6, mh7, ms2, ms6, cd2, cd6, cd7, k22, p24, lm4, p26, lm6, p27,
    lm7, k27 -/
def cstL67 {α : Type} (h w m2 m3 m4 m5 m6 m7 : Nat) (k : CS → α) : α :=
  natStrict (1 <<< (m2 * (2*h*w))) fun p22 =>
  natStrict (p22 / ((1 <<< (2*h*w)) - 1)) fun onw =>
  natStrict (onw * patHi h w) fun mh2 =>
  natStrict (mh2 >>> ((m2 - m6) * (2*h*w))) fun mh6 =>
  natStrict (mh2 >>> ((m2 - m7) * (2*h*w))) fun mh7 =>
  natStrict (onw * patBias h w) fun ms2 =>
  natStrict (ms2 >>> ((m2 - m6) * (2*h*w))) fun ms6 =>
  natStrict (onw * patCd h w) fun cd2 =>
  natStrict (cd2 >>> ((m2 - m6) * (2*h*w))) fun cd6 =>
  natStrict (cd2 >>> ((m2 - m7) * (2*h*w))) fun cd7 =>
  natStrict (p22 - cd2) fun k22 =>
  natStrict (1 <<< (m4 * (2*h*w))) fun p24 =>
  natStrict (p24 - 1) fun lm4 =>
  natStrict (1 <<< (m6 * (2*h*w))) fun p26 =>
  natStrict (p26 - 1) fun lm6 =>
  natStrict (1 <<< (m7 * (2*h*w))) fun p27 =>
  natStrict (p27 - 1) fun lm7 =>
  natStrict (p27 - cd7) fun k27 =>
  k ⟨mh2, 0, 0, 0, mh6, mh7, ms2, ms6, cd2, 0, 0, 0, cd6, cd7, p22, p24, p26, p27, 0, lm4, lm6, lm7, k22, 0, k27⟩

/-- the cstS fields of levels 4 .. 7 (cstL45 and the further fields of cstL67) -/
def cstL47 {α : Type} (h w m2 m3 m4 m5 m6 m7 : Nat) (k : CS → α) : α :=
  natStrict (1 <<< (m2 * (2*h*w))) fun p22 =>
  natStrict (p22 / ((1 <<< (2*h*w)) - 1)) fun onw =>
  natStrict (onw * patHi h w) fun mh2 =>
  natStrict (mh2 >>> ((m2 - m4) * (2*h*w))) fun mh4 =>
  natStrict (mh2 >>> ((m2 - m5) * (2*h*w))) fun mh5 =>
  natStrict (mh2 >>> ((m2 - m7) * (2*h*w))) fun mh7 =>
  natStrict (onw * patBias h w) fun ms2 =>
  natStrict (onw * patCd h w) fun cd2 =>
  natStrict (cd2 >>> ((m2 - m4) * (2*h*w))) fun cd4 =>
  natStrict (cd2 >>> ((m2 - m5) * (2*h*w))) fun cd5 =>
  natStrict (p22 - cd2) fun k22 =>
  natStrict (1 <<< (m4 * (2*h*w))) fun p24 =>
  natStrict (p24 - 1) fun lm4 =>
  natStrict (p24 - cd4) fun k24 =>
  natStrict (1 <<< (m6 * (2*h*w))) fun p26 =>
  natStrict (p26 - 1) fun lm6 =>
  natStrict (mh2 >>> ((m2 - m6) * (2*h*w))) fun mh6 =>
  natStrict (ms2 >>> ((m2 - m6) * (2*h*w))) fun ms6 =>
  natStrict (cd2 >>> ((m2 - m6) * (2*h*w))) fun cd6 =>
  natStrict (cd2 >>> ((m2 - m7) * (2*h*w))) fun cd7 =>
  natStrict (1 <<< (m7 * (2*h*w))) fun p27 =>
  natStrict (p27 - 1) fun lm7 =>
  natStrict (p27 - cd7) fun k27 =>
  k ⟨mh2, 0, mh4, mh5, mh6, mh7, ms2, ms6, cd2, 0, cd4, cd5, cd6, cd7, p22, p24, p26, p27, 0, lm4, lm6, lm7, k22, k24,
     k27⟩

/-! ### Real words: chainRc (chainRt) by levels -/

/-- chainRc level 2: f2 -/
def chainR2 {α : Type} (cs : CS) (negPW : Bool) (P0 Wc R1 R1cT : Nat) (k : Nat → α) : α :=
  natStrict (P0 * Wc) fun zp =>
  natStrict (R1 * R1cT) fun zq =>
  natStrict (((bif negPW then (zq + cs.p22) - (zp &&& cs.lm2) else zp + zq) + cs.ms2) &&& cs.mh2) k

/-- chainRc level 3 from f2: k gets f3 and v24 = v2 AND lm4 -/
def chainR3 {α : Type} (cs : CS) (f2 Amc : Nat) (k : Nat → Nat → α) : α :=
  natStrict (f2 + cs.k22) fun v2 =>
  natStrict ((v2 * Amc + cs.ms2) &&& cs.mh3) fun f3 =>
  natStrict (v2 &&& cs.lm4) fun v24 =>
  k f3 v24

/-- chainRt level 3 (q = 69): the factor v2 truncated to m3 lanes first (lane width 2 h w) -/
def chainR3t {α : Type} (h : Nat) (cs : CS) (w m3 f2 Amc : Nat) (k : Nat → Nat → α) : α :=
  natStrict (f2 + cs.k22) fun v2 =>
  natStrict (((v2 &&& lowMask (m3 * (2 * h * w))) * Amc + cs.ms2) &&& cs.mh3) fun f3 =>
  natStrict (v2 &&& cs.lm4) fun v24 =>
  k f3 v24

/-- v24 of a stored f2 -/
def chainV24 {α : Type} (cs : CS) (f2 : Nat) (k : Nat → α) : α :=
  natStrict (f2 + cs.k22) fun v2 =>
  natStrict (v2 &&& cs.lm4) k

/-- chainRc levels 4, 5 from v24: k gets f4, f5 and what levels 6, 7 read: v4 AND lm6, f5 AND mh7 -/
def chainR45 {α : Type} (c : Nat) (cs : CS) (v24 AcT : Nat) (k : Nat → Nat → Nat → Nat → α) : α :=
  natStrict ((v24 * (v24 * c) + cs.ms2) &&& cs.mh4) fun f4 =>
  natStrict (f4 + cs.k24) fun v4 =>
  natStrict ((v4 * AcT + cs.ms2) &&& cs.mh5) fun f5 =>
  k f4 f5 (v4 &&& cs.lm6) (f5 &&& cs.mh7)

/-- chainRc levels 6, 7 from v24, v4l = v4 AND lm6 and f5h = f5 AND mh7 -/
def chainR67 {α : Type} (c : Nat) (cs : CS) (v24 v4l f5h : Nat) (k : Nat → Nat → α) : α :=
  natStrict (v24 &&& cs.lm6) fun v26 =>
  natStrict ((v4l * (v26 * c) + cs.ms6) &&& cs.mh6) fun f6 =>
  natStrict (((f5h + cs.k27) * ((v26 &&& cs.lm7) * c) + cs.ms6) &&& cs.mh7) fun f7 =>
  k f6 f7

/-- one output of fixR: f with the sign s (a negative one becomes 2 Cd - f) -/
def flipR (s : Bool) (cd f : Nat) : Nat := bif s then f else (cd <<< 1) - f

/-- the stored words of a record fit in K bits -/
def fitW (K : Nat) (vs : List Nat) : Bool := vs.all fun v => v >>> K == 0

/-- level 3 of chainRc (m3t = 0) or chainRt (m3t lanes) -/
def chainR3x {α : Type} (h : Nat) (cs : CS) (w m3t f2 Amc : Nat) (k : Nat → Nat → α) : α :=
  bif m3t == 0 then chainR3 cs f2 Amc k else chainR3t h cs w m3t f2 Amc k

/-- R box a (levels 2, 3; bodyR / bodyRt): k gets the certificate (P0, W, R1, Am >= 1), f2, f3 with the sign of Am
    (flipR sAm) and v24 -/
def bodyRa {α : Type} (tau h w m3t : Nat) (cs : CS) (negPW sAm : Bool) (x : WR) (k : Bool → Nat → Nat → Nat → α) : α :=
  natStrict (foldC tau h w) fun c =>
  natStrict (c <<< (2 * h * w)) fun ct =>
  chainR2 cs negPW x.P0 (x.W * c) x.R1 (x.R1 * ct) fun f2 =>
  chainR3x h cs w m3t f2 (x.Am * c) fun f3 v24 =>
  k ([x.P0, x.W, x.R1, x.Am].all (fun v => Nat.ble 1 v)) f2 (flipR sAm cs.cd3 f3) v24

/-- R box b (levels 4 .. 7 from v24): k gets the certificate (A >= 1) and [f4, f5, f6, f7] with the sign of A -/
def bodyRb {α : Type} (tau h w : Nat) (cs : CS) (sA : Bool) (x : WR) (v24 : Nat) (k : Bool → List Nat → α) : α :=
  natStrict (foldC tau h w) fun c =>
  natStrict (c <<< (2 * h * w)) fun ct =>
  chainR45 c cs v24 (x.A * ct) fun f4 f5 v4l f5h =>
  chainR67 c cs v24 v4l f5h fun f6 f7 =>
  k (Nat.ble 1 x.A) [f4, flipR sA cs.cd5 f5, f6, flipR sA cs.cd7 f7]

/-- R box 2 (level 2 alone): certificate (P0, W, R1 >= 1) and f2 -/
def bodyR2 {α : Type} (tau h w : Nat) (cs : CS) (negPW : Bool) (x : WR) (k : Bool → Nat → α) : α :=
  natStrict (foldC tau h w) fun c =>
  natStrict (c <<< (2 * h * w)) fun ct =>
  chainR2 cs negPW x.P0 (x.W * c) x.R1 (x.R1 * ct) fun f2 =>
  k ([x.P0, x.W, x.R1].all (fun v => Nat.ble 1 v)) f2

/-- R box 3 (level 3 from a stored f2): certificate (Am >= 1) and f3 with the sign of Am -/
def bodyR3 {α : Type} (tau h w m3t : Nat) (cs : CS) (sAm : Bool) (x : WR) (f2 : Nat) (k : Bool → Nat → α) : α :=
  natStrict (foldC tau h w) fun c =>
  chainR3x h cs w m3t f2 (x.Am * c) fun f3 _ =>
  k (Nat.ble 1 x.Am) (flipR sAm cs.cd3 f3)

/-- R box 45 (levels 4, 5 from a stored f2): certificate (A >= 1), f4, f5 with the sign of A, v4 AND lm6 and
    f5 AND mh7 (unsigned, for box 67) -/
def bodyR45 {α : Type} (tau h w : Nat) (cs : CS) (sA : Bool) (x : WR) (f2 : Nat)
    (k : Bool → Nat → Nat → Nat → Nat → α) : α :=
  natStrict (foldC tau h w) fun c =>
  natStrict (c <<< (2 * h * w)) fun ct =>
  chainV24 cs f2 fun v24 =>
  chainR45 c cs v24 (x.A * ct) fun f4 f5 v4l f5h =>
  k (Nat.ble 1 x.A) f4 (flipR sA cs.cd5 f5) v4l f5h

/-- R box 67 (levels 6, 7 from a stored f2 and the stored v4 AND lm6, f5 AND mh7): f6, f7 with the sign of A -/
def bodyR67 {α : Type} (tau h w : Nat) (cs : CS) (sA : Bool) (f2 v4l f5h : Nat) (k : Nat → Nat → α) : α :=
  natStrict (foldC tau h w) fun c =>
  chainV24 cs f2 fun v24 =>
  chainR67 c cs v24 v4l f5h fun f6 f7 =>
  k f6 (flipR sA cs.cd7 f7)

/-! ### G words: chainG (chainGs) by levels -/

/-- chainG level 2: f2 -/
def chainG2 {α : Type} (cu : CU) (P0 Wc R1 R1cT : Nat) (k : Nat → α) : α :=
  natStrict ((P0 * Wc + R1 * R1cT) &&& cu.mh2) k

/-- chainG level 3 from f2: k gets f3 and f24 = f2 AND mh4 -/
def chainG3 {α : Type} (cu : CU) (f2 Amc : Nat) (k : Nat → Nat → α) : α :=
  natStrict ((f2 * Amc) &&& cu.mh3) fun f3 =>
  natStrict (f2 &&& cu.mh4) fun f24 =>
  k f3 f24

/-- chainGs level 3 (q = 69): the product split at s lanes (lane width 2 h w) -/
def chainG3s {α : Type} (h : Nat) (cu : CU) (w s f2 Amc : Nat) (k : Nat → Nat → α) : α :=
  natStrict (s * (2 * h * w)) fun sb =>
  natStrict (f2 &&& cu.mh3) fun f2a =>
  natStrict (f2 &&& (cu.mh3 >>> sb)) fun f2b =>
  natStrict (((f2a * (Amc &&& lowMask sb) + ((f2b * (Amc >>> sb)) <<< sb))) &&& cu.mh3) fun f3 =>
  natStrict (f2 &&& cu.mh4) fun f24 =>
  k f3 f24

/-- level 3 of chainG (s = 0) or chainGs (s lanes) -/
def chainG3x {α : Type} (h : Nat) (cu : CU) (w s f2 Amc : Nat) (k : Nat → Nat → α) : α :=
  bif s == 0 then chainG3 cu f2 Amc k else chainG3s h cu w s f2 Amc k

/-- chainG levels 4, 5 from f24: k gets f4, f5 and what levels 6, 7 read: f4 AND mh6, f5 AND mh7 -/
def chainG45 {α : Type} (h : Nat) (cu : CU) (w f24 AcT : Nat) (k : Nat → Nat → Nat → Nat → α) : α :=
  natStrict ((f24 * (f24 * cm h w)) &&& cu.mh4) fun f4 =>
  natStrict ((f4 * AcT) &&& cu.mh5) fun f5 =>
  k f4 f5 (f4 &&& cu.mh6) (f5 &&& cu.mh7)

/-- chainG levels 6, 7 from f24, f4h = f4 AND mh6 and f5h = f5 AND mh7 -/
def chainG67 {α : Type} (h : Nat) (cu : CU) (w f24 f4h f5h : Nat) (k : Nat → Nat → α) : α :=
  natStrict (f24 &&& cu.mh6) fun f26 =>
  natStrict ((f4h * (f26 * cm h w)) &&& cu.mh6) fun f6 =>
  natStrict ((f5h * ((f26 &&& cu.mh7) * cm h w)) &&& cu.mh7) fun f7 =>
  k f6 f7

/-- the G digit check of outputs: every data digit below 2^b (bodyGT) -/
def okG (cu : CU) (h w b : Nat) (fs : List Nat) : Bool :=
  natStrict (chkWord cu h w b) fun ck => fs.all fun f => (f &&& ck) == 0

/-- the T chain check of bodyGT alone (a kernel-only theorem; the T words are those of the G box) -/
def okT (TW B t2 t3 t4 t5 t6 t7 : Nat) (T : WR) : Bool :=
  chainT TW B t2 t3 t4 t5 t6 t7 T.P0 T.W T.R1 T.A T.Am fun _ D => D.all (fun d => d == 0)

/-- G box a (levels 2, 3): k gets the check (G digits of f2, f3, words P0, W, R1, Am >= 1), f2, f3, f24 -/
def bodyGa {α : Type} (h w b s : Nat) (cu : CU) (G : WR) (k : Bool → Nat → Nat → Nat → α) : α :=
  natStrict (cm h w) fun c =>
  natStrict (c <<< (2 * h * w)) fun ct =>
  chainG2 cu G.P0 (G.W * c) G.R1 (G.R1 * ct) fun f2 =>
  chainG3x h cu w s f2 (G.Am * c) fun f3 f24 =>
  k (okG cu h w b [f2, f3] && [G.P0, G.W, G.R1, G.Am].all (fun v => Nat.ble 1 v)) f2 f3 f24

/-- G box b (levels 4 .. 7 from f24): k gets the check (digits, A >= 1) and [f4, f5, f6, f7] -/
def bodyGb {α : Type} (h w b : Nat) (cu : CU) (G : WR) (f24 : Nat) (k : Bool → List Nat → α) : α :=
  natStrict (cm h w) fun c =>
  natStrict (c <<< (2 * h * w)) fun ct =>
  chainG45 h cu w f24 (G.A * ct) fun f4 f5 f4h f5h =>
  chainG67 h cu w f24 f4h f5h fun f6 f7 =>
  k (okG cu h w b [f4, f5, f6, f7] && Nat.ble 1 G.A) [f4, f5, f6, f7]

/-- G box 2 (level 2 alone): check (digits of f2, P0, W, R1 >= 1) and f2 -/
def bodyG2 {α : Type} (h w b : Nat) (cu : CU) (G : WR) (k : Bool → Nat → α) : α :=
  natStrict (cm h w) fun c =>
  natStrict (c <<< (2 * h * w)) fun ct =>
  chainG2 cu G.P0 (G.W * c) G.R1 (G.R1 * ct) fun f2 =>
  k (okG cu h w b [f2] && [G.P0, G.W, G.R1].all (fun v => Nat.ble 1 v)) f2

/-- G box 3 (level 3 from a stored f2): check (digits of f3, Am >= 1) and f3 -/
def bodyG3 {α : Type} (h w b s : Nat) (cu : CU) (G : WR) (f2 : Nat) (k : Bool → Nat → α) : α :=
  natStrict (cm h w) fun c =>
  chainG3x h cu w s f2 (G.Am * c) fun f3 _ =>
  k (okG cu h w b [f3] && Nat.ble 1 G.Am) f3

/-- G box 45 (levels 4, 5 from a stored f2): check, f4, f5, f4 AND mh6, f5 AND mh7 -/
def bodyG45 {α : Type} (h w b : Nat) (cu : CU) (G : WR) (f2 : Nat) (k : Bool → Nat → Nat → Nat → Nat → α) : α :=
  natStrict (cm h w) fun c =>
  natStrict (c <<< (2 * h * w)) fun ct =>
  natStrict (f2 &&& cu.mh4) fun f24 =>
  chainG45 h cu w f24 (G.A * ct) fun f4 f5 f4h f5h =>
  k (okG cu h w b [f4, f5] && Nat.ble 1 G.A) f4 f5 f4h f5h

/-- G box 67 (levels 6, 7 from a stored f2 and the stored f4 AND mh6, f5 AND mh7): check, f6, f7 -/
def bodyG67 {α : Type} (h w b : Nat) (cu : CU) (f2 f4h f5h : Nat) (k : Bool → Nat → Nat → α) : α :=
  natStrict (f2 &&& cu.mh4) fun f24 =>
  chainG67 h cu w f24 f4h f5h fun f6 f7 =>
  k (okG cu h w b [f6, f7]) f6 f7

/-! ### Complex words: chainCX by levels, level 2 by coordinate -/

/-- chainCX23, V re2 alone: the products f1, f2, g1, g2 -/
def chainC2r {α : Type} (cs : CS) (o : XOps) (g : XSg) (k : Nat → α) : α :=
  natStrict ((o.P0r * o.Wr + cs.ms2) &&& cs.mh2) fun f1 =>
  natStrict ((o.P0i * o.Wi + cs.ms2) &&& cs.mh2) fun f2 =>
  natStrict ((o.R1r * o.Rr + cs.ms2) &&& cs.mh2) fun g1 =>
  natStrict ((o.R1i * o.Ri + cs.ms2) &&& cs.mh2) fun g2 =>
  natStrict (comb cs.cd2 cs.p22 true [(sx g.P0r g.Wr, f1), (!(sx g.P0i g.Wi), f2), (sx g.R1r g.Rr, g1),
    (!(sx g.R1i g.Ri), g2)]) k

/-- chainCX23, V im2 alone: the products f1, f3, g1, g3 (Eisenstein) or all six (Gauss) -/
def chainC2i {α : Type} (eis : Bool) (cs : CS) (o : XOps) (g : XSg) (k : Nat → α) : α :=
  natStrict ((o.P0r * o.Wr + cs.ms2) &&& cs.mh2) fun f1 =>
  natStrict ((o.P0x * o.Wx + cs.ms2) &&& cs.mh2) fun f3 =>
  natStrict ((o.R1r * o.Rr + cs.ms2) &&& cs.mh2) fun g1 =>
  natStrict ((o.R1x * o.Rx + cs.ms2) &&& cs.mh2) fun g3 =>
  bif eis then
    natStrict (comb cs.cd2 cs.p22 true [(sx g.P0r g.Wr, f1), (!(sx g.P0x g.Wx), f3), (sx g.R1r g.Rr, g1),
      (!(sx g.R1x g.Rx), g3)]) k
  else
    natStrict ((o.P0i * o.Wi + cs.ms2) &&& cs.mh2) fun f2 =>
    natStrict ((o.R1i * o.Ri + cs.ms2) &&& cs.mh2) fun g2 =>
    natStrict (comb cs.cd2 cs.p22 true [(sx g.P0x g.Wx, f3), (!(sx g.P0r g.Wr), f1), (!(sx g.P0i g.Wi), f2),
      (sx g.R1x g.Rx, g3), (!(sx g.R1r g.Rr), g1), (!(sx g.R1i g.Ri), g2)]) k

/-- chainCX23 level 3 from V re2, V im2: k gets the biased re3, im3 -/
def chainC3 {α : Type} (eis : Bool) (cs : CS) (vr2 vi2 Mr Mi Mx : Nat) (sr si sx3 : Bool) (k : Nat → Nat → α) : α :=
  natStrict (xthird eis cs.p22 vr2 (vi2 &&& cs.lm2)) fun vx2 =>
  karaX eis cs.ms2 cs.mh3 cs.cd3 vr2 vi2 vx2 Mr Mi Mx sr si sx3 k

/-- chainCX47 level 4 from V re2, V im2: k gets re4, im4 and wr4 = re4 + K24, wi4 = im4 + K24 -/
def chainC4 {α : Type} (eis : Bool) (tau h : Nat) (cs : CS) (w vr2 vi2 : Nat) (k : Nat → Nat → Nat → Nat → α) : α :=
  natStrict (vr2 &&& cs.lm4) fun vr4 =>
  natStrict (vi2 &&& cs.lm4) fun vi4 =>
  natStrict (xthird eis cs.p24 vr4 vi4) fun vx4 =>
  premul eis tau (h * w) cs.p24 vr4 vi4 fun y0 y1 y2 =>
  karaX eis cs.ms2 cs.mh4 cs.cd4 vr4 vi4 vx4 y0 y1 y2 true true true fun re4 im4 =>
  natStrict (re4 + cs.k24) fun wr4 =>
  natStrict (im4 + cs.k24) fun wi4 =>
  k re4 im4 wr4 wi4

/-- chainCX47 level 5 from wr4, wi4 and the A forms: k gets re5, im5 -/
def chainC5 {α : Type} (eis : Bool) (cs : CS) (wr4 wi4 Ar Ai Ax : Nat) (sr si sx3 : Bool) (k : Nat → Nat → α) : α :=
  natStrict (xthird eis cs.p24 wr4 (wi4 &&& cs.lm4)) fun wx4 =>
  karaX eis cs.ms2 cs.mh5 cs.cd5 wr4 wi4 wx4 Ar Ai Ax sr si sx3 k

/-- chainCX47 levels 6, 7 from V re2, V im2, wr4, wi4, r5h = re5 AND mh7, i5h = im5 AND mh7: k gets
    [re6, im6, re7, im7] -/
def chainC67 {α : Type} (eis : Bool) (tau h : Nat) (cs : CS) (w vr2 vi2 wr4 wi4 r5h i5h : Nat) (k : List Nat → α) : α :=
  natStrict (vr2 &&& cs.lm4) fun vr4 =>
  natStrict (vi2 &&& cs.lm4) fun vi4 =>
  natStrict (xthird eis cs.p24 wr4 (wi4 &&& cs.lm4)) fun wx4 =>
  natStrict (vr4 &&& cs.lm6) fun yr6 =>
  natStrict (vi4 &&& cs.lm6) fun yi6 =>
  premul eis tau (h * w) cs.p26 yr6 yi6 fun z0 z1 z2 =>
  karaX eis cs.ms6 cs.mh6 cs.cd6 (wr4 &&& cs.lm6) (wi4 &&& cs.lm6) (wx4 &&& cs.lm6) z0 z1 z2 true true true
    fun re6 im6 =>
  natStrict (r5h + cs.k27) fun xr7 =>
  natStrict (i5h + cs.k27) fun xi7 =>
  natStrict (xthird eis cs.p27 xr7 (xi7 &&& cs.lm7)) fun xx7 =>
  premul eis tau (h * w) cs.p27 (yr6 &&& cs.lm7) (yi6 &&& cs.lm7) fun u0 u1 u2 =>
  karaX eis cs.ms6 cs.mh7 cs.cd7 xr7 xi7 xx7 u0 u1 u2 true true true fun re7 im7 =>
  k [re6, im6, re7, im7]

/-- the order-1 forms of level 2 of a complex word (bodyCX23 without Am; the A, Am fields of the XOps 0): k gets
    the certificate (the 6 stored words, P0x, R1x and the W, R1 forms >= 1) and the XOps -/
def opsC2 {α : Type} (eis : Bool) (tau h w : Nat) (g : CXSg) (re im : WR) (k : Bool → XOps → α) : α :=
  natStrict (foldC tau h w) fun c =>
  natStrict (xform eis g.P0r g.P0i g.P0x re.P0 im.P0) fun P0x =>
  natStrict (xform eis g.Rr g.Ri g.Rx re.R1 im.R1) fun R1x =>
  yforms eis tau (h * w) 0 c g.Wr g.Wi g.Ws g.Wd g.Wyr g.Wyi g.Wyx re.W im.W fun Wr Wi Wx okW =>
  yforms eis tau (h * w) (2 * h * w) c g.Rr g.Ri g.Rs g.Rd g.Ryr g.Ryi g.Ryx re.R1 im.R1 fun Rr Ri Rx okR =>
  k ([re.P0, im.P0, re.W, im.W, re.R1, im.R1, P0x, R1x].all (fun x => Nat.ble 1 x) && okW && okR)
    ⟨re.P0, im.P0, P0x, re.R1, im.R1, R1x, Wr, Wi, Wx, Rr, Ri, Rx, 0, 0, 0, 0, 0, 0⟩

/-- C box 2r: certificate and V re2 -/
def bodyC2r {α : Type} (eis : Bool) (tau h w : Nat) (cs : CS) (g : CXSg) (re im : WR) (k : Bool → Nat → α) : α :=
  opsC2 eis tau h w g re im fun ok o =>
  chainC2r cs o (xsgOf eis tau g) fun vr2 => k ok vr2

/-- C box 2i: certificate and V im2 -/
def bodyC2i {α : Type} (eis : Bool) (tau h w : Nat) (cs : CS) (g : CXSg) (re im : WR) (k : Bool → Nat → α) : α :=
  opsC2 eis tau h w g re im fun ok o =>
  chainC2i eis cs o (xsgOf eis tau g) fun vi2 => k ok vi2

/-- C box 3 (level 3 from the stored V re2, V im2): certificate (Am words and forms >= 1), re3, im3 -/
def bodyC3 {α : Type} (eis : Bool) (tau h w : Nat) (cs : CS) (g : CXSg) (re im : WR) (vr2 vi2 : Nat)
    (k : Bool → Nat → Nat → α) : α :=
  natStrict (foldC tau h w) fun c =>
  yforms eis tau (h * w) 0 c g.Mr g.Mi g.Ms g.Md g.Myr g.Myi g.Myx re.Am im.Am fun Mr Mi Mx okM =>
  chainC3 eis cs vr2 vi2 Mr Mi Mx (tw tau g.Mr g.Myr) (tw tau g.Mi g.Myi) (tw tau (thd eis g.Ms g.Md) g.Myx)
    fun re3 im3 =>
  k (Nat.ble 1 re.Am && Nat.ble 1 im.Am && okM) re3 im3

/-- C box 5 (level 5 from the stored wr4, wi4): certificate (A words and forms >= 1), re5, im5 -/
def bodyC5 {α : Type} (eis : Bool) (tau h w : Nat) (cs : CS) (g : CXSg) (re im : WR) (wr4 wi4 : Nat)
    (k : Bool → Nat → Nat → α) : α :=
  natStrict (foldC tau h w) fun c =>
  yforms eis tau (h * w) (2 * h * w) c g.Ar g.Ai g.As g.Ad g.Ayr g.Ayi g.Ayx re.A im.A fun Ar Ai Ax okA =>
  chainC5 eis cs wr4 wi4 Ar Ai Ax (tw tau g.Ar g.Ayr) (tw tau g.Ai g.Ayi) (tw tau (thd eis g.As g.Ad) g.Ayx)
    fun re5 im5 =>
  k (Nat.ble 1 re.A && Nat.ble 1 im.A && okA) re5 im5

/-! ### Fine split (option a): one level (or one coordinate) per box, outputs stored, separate extract boxes -/

/-- chainRc level 4 alone from v24: f4 -/
def chainR4 {α : Type} (c : Nat) (cs : CS) (v24 : Nat) (k : Nat → α) : α :=
  natStrict ((v24 * (v24 * c) + cs.ms2) &&& cs.mh4) k

/-- chainRc level 5 from a stored f4: v4 = f4 + K24, then f5 -/
def chainR5 {α : Type} (cs : CS) (f4 AcT : Nat) (k : Nat → α) : α :=
  natStrict (f4 + cs.k24) fun v4 =>
  natStrict ((v4 * AcT + cs.ms2) &&& cs.mh5) k

/-- chainRc level 6 from v24 and v4l = v4 AND lm6: f6 -/
def chainR6 {α : Type} (c : Nat) (cs : CS) (v24 v4l : Nat) (k : Nat → α) : α :=
  natStrict (v24 &&& cs.lm6) fun v26 =>
  natStrict ((v4l * (v26 * c) + cs.ms6) &&& cs.mh6) k

/-- chainRc level 7 from v24 and f5h = f5 AND mh7: f7 -/
def chainR7 {α : Type} (c : Nat) (cs : CS) (v24 f5h : Nat) (k : Nat → α) : α :=
  natStrict (v24 &&& cs.lm6) fun v26 =>
  natStrict (((f5h + cs.k27) * ((v26 &&& cs.lm7) * c) + cs.ms6) &&& cs.mh7) k

/-- chainG level 4 alone from f24: f4 -/
def chainG4 {α : Type} (h : Nat) (cu : CU) (w f24 : Nat) (k : Nat → α) : α :=
  natStrict ((f24 * (f24 * cm h w)) &&& cu.mh4) k

/-- chainG level 5 from a stored f4: f5 -/
def chainG5 {α : Type} (cu : CU) (f4 AcT : Nat) (k : Nat → α) : α :=
  natStrict ((f4 * AcT) &&& cu.mh5) k

/-- chainG level 6 from f24 and f4h = f4 AND mh6: f6 -/
def chainG6 {α : Type} (h : Nat) (cu : CU) (w f24 f4h : Nat) (k : Nat → α) : α :=
  natStrict (f24 &&& cu.mh6) fun f26 =>
  natStrict ((f4h * (f26 * cm h w)) &&& cu.mh6) k

/-- chainG level 7 from f24 and f5h = f5 AND mh7: f7 -/
def chainG7 {α : Type} (h : Nat) (cu : CU) (w f24 f5h : Nat) (k : Nat → α) : α :=
  natStrict (f24 &&& cu.mh6) fun f26 =>
  natStrict ((f5h * ((f26 &&& cu.mh7) * cm h w)) &&& cu.mh7) k

/-- the premultiplied W forms of a complex word (as in bodyCX23): certificate (W words and forms >= 1), Wr, Wi, Wx -/
def formsW {α : Type} (eis : Bool) (tau h w : Nat) (g : CXSg) (re im : WR) (k : Bool → Nat → Nat → Nat → α) : α :=
  natStrict (foldC tau h w) fun c =>
  yforms eis tau (h * w) 0 c g.Wr g.Wi g.Ws g.Wd g.Wyr g.Wyi g.Wyx re.W im.W fun Wr Wi Wx okW =>
  k (Nat.ble 1 re.W && Nat.ble 1 im.W && okW) Wr Wi Wx

/-- the premultiplied R1 forms (shift 2 h w): certificate (R1 words and forms >= 1), Rr, Ri, Rx -/
def formsR {α : Type} (eis : Bool) (tau h w : Nat) (g : CXSg) (re im : WR) (k : Bool → Nat → Nat → Nat → α) : α :=
  natStrict (foldC tau h w) fun c =>
  yforms eis tau (h * w) (2 * h * w) c g.Rr g.Ri g.Rs g.Rd g.Ryr g.Ryi g.Ryx re.R1 im.R1 fun Rr Ri Rx okR =>
  k (Nat.ble 1 re.R1 && Nat.ble 1 im.R1 && okR) Rr Ri Rx

/-- one level-2 product of chainCX23, (a b + ms2) AND mh2 -/
def prodC1 {α : Type} (cs : CS) (a b : Nat) (k : Nat → α) : α :=
  natStrict ((a * b + cs.ms2) &&& cs.mh2) k

/-- three level-2 products of chainCX23, (a_i b_i + ms2) AND mh2 -/
def prodC2 {α : Type} (cs : CS) (a0 a1 a2 b0 b1 b2 : Nat) (k : Nat → Nat → Nat → α) : α :=
  natStrict ((a0 * b0 + cs.ms2) &&& cs.mh2) fun e1 =>
  natStrict ((a1 * b1 + cs.ms2) &&& cs.mh2) fun e2 =>
  natStrict ((a2 * b2 + cs.ms2) &&& cs.mh2) fun e3 =>
  k e1 e2 e3

/-- C box 2pf: the products f1, f2, f3 of P0 and the W forms; certificate (P0 words, P0x, W words and forms) -/
def bodyPF {α : Type} (eis : Bool) (tau h w : Nat) (cs : CS) (g : CXSg) (re im : WR) (k : Bool → Nat → Nat → Nat → α) : α :=
  natStrict (xform eis g.P0r g.P0i g.P0x re.P0 im.P0) fun P0x =>
  formsW eis tau h w g re im fun okW Wr Wi Wx =>
  prodC2 cs re.P0 im.P0 P0x Wr Wi Wx fun f1 f2 f3 =>
  k ([re.P0, im.P0, P0x].all (fun x => Nat.ble 1 x) && okW) f1 f2 f3

/-- C box 2pg: the products g1, g2, g3 of R1 and the R1 forms; certificate (R1 words, R1x, R1 forms) -/
def bodyPG {α : Type} (eis : Bool) (tau h w : Nat) (cs : CS) (g : CXSg) (re im : WR) (k : Bool → Nat → Nat → Nat → α) : α :=
  natStrict (xform eis g.Rr g.Ri g.Rx re.R1 im.R1) fun R1x =>
  formsR eis tau h w g re im fun okR Rr Ri Rx =>
  prodC2 cs re.R1 im.R1 R1x Rr Ri Rx fun g1 g2 g3 =>
  k ([re.R1, im.R1, R1x].all (fun x => Nat.ble 1 x) && okR) g1 g2 g3

/-- V re2, V im2 of chainCX23 from the six stored products -/
def combV {α : Type} (eis : Bool) (cs : CS) (g : XSg) (f1 f2 f3 g1 g2 g3 : Nat) (k : Nat → Nat → α) : α :=
  natStrict (comb cs.cd2 cs.p22 true [(sx g.P0r g.Wr, f1), (!(sx g.P0i g.Wi), f2), (sx g.R1r g.Rr, g1),
    (!(sx g.R1i g.Ri), g2)]) fun vr2 =>
  natStrict (bif eis then comb cs.cd2 cs.p22 true [(sx g.P0r g.Wr, f1), (!(sx g.P0x g.Wx), f3), (sx g.R1r g.Rr, g1),
      (!(sx g.R1x g.Rx), g3)]
    else comb cs.cd2 cs.p22 true [(sx g.P0x g.Wx, f3), (!(sx g.P0r g.Wr), f1), (!(sx g.P0i g.Wi), f2),
      (sx g.R1x g.Rx, g3), (!(sx g.R1r g.Rr), g1), (!(sx g.R1i g.Ri), g2)]) fun vi2 =>
  k vr2 vi2

/-- the re output of karaX alone (products f1, f2) -/
def karaXr (ms mh cd x0 x1 y0 y1 : Nat) (s1 s2 : Bool) : Nat :=
  natStrict ((x0 * y0 + ms) &&& mh) fun f1 =>
  natStrict ((x1 * y1 + ms) &&& mh) fun f2 =>
  comb cd 0 false [(s1, f1), (!s2, f2)]

/-- the im output of karaX alone (Eisenstein: products f1, f3; Gauss: f1, f2, f3) -/
def karaXi (eis : Bool) (ms mh cd x0 x1 x2 y0 y1 y2 : Nat) (s1 s2 s3 : Bool) : Nat :=
  natStrict ((x0 * y0 + ms) &&& mh) fun f1 =>
  natStrict ((x2 * y2 + ms) &&& mh) fun f3 =>
  bif eis then comb cd 0 false [(s1, f1), (!s3, f3)]
  else natStrict ((x1 * y1 + ms) &&& mh) fun f2 => comb cd 0 false [(s3, f3), (!s1, f1), (!s2, f2)]

/-- C box 3 by coordinate (co = false: re3, true: im3) from V re2, V im2: certificate (Am words and forms) and the
    output -/
def bodyC3c {α : Type} (co eis : Bool) (tau h w : Nat) (cs : CS) (g : CXSg) (re im : WR) (vr2 vi2 : Nat)
    (k : Bool → Nat → α) : α :=
  natStrict (foldC tau h w) fun c =>
  yforms eis tau (h * w) 0 c g.Mr g.Mi g.Ms g.Md g.Myr g.Myi g.Myx re.Am im.Am fun Mr Mi Mx okM =>
  natStrict (bif co then karaXi eis cs.ms2 cs.mh3 cs.cd3 vr2 vi2 (xthird eis cs.p22 vr2 (vi2 &&& cs.lm2)) Mr Mi Mx
      (tw tau g.Mr g.Myr) (tw tau g.Mi g.Myi) (tw tau (thd eis g.Ms g.Md) g.Myx)
    else karaXr cs.ms2 cs.mh3 cs.cd3 vr2 vi2 Mr Mi (tw tau g.Mr g.Myr) (tw tau g.Mi g.Myi)) fun v =>
  k (Nat.ble 1 re.Am && Nat.ble 1 im.Am && okM) v

/-- C box 4 by coordinate from V re2, V im2: re4 (co = false) or im4 -/
def chainC4c {α : Type} (co eis : Bool) (tau h : Nat) (cs : CS) (w vr2 vi2 : Nat) (k : Nat → α) : α :=
  natStrict (vr2 &&& cs.lm4) fun vr4 =>
  natStrict (vi2 &&& cs.lm4) fun vi4 =>
  premul eis tau (h * w) cs.p24 vr4 vi4 fun y0 y1 y2 =>
  natStrict (bif co then karaXi eis cs.ms2 cs.mh4 cs.cd4 vr4 vi4 (xthird eis cs.p24 vr4 vi4) y0 y1 y2 true true true
    else karaXr cs.ms2 cs.mh4 cs.cd4 vr4 vi4 y0 y1 true true) k

/-- C box 5 by coordinate from the stored re4, im4 (wr4 = re4 + K24): certificate (A words and forms), re5 or im5 -/
def bodyC5c {α : Type} (co eis : Bool) (tau h w : Nat) (cs : CS) (g : CXSg) (re im : WR) (re4 im4 : Nat)
    (k : Bool → Nat → α) : α :=
  natStrict (foldC tau h w) fun c =>
  yforms eis tau (h * w) (2 * h * w) c g.Ar g.Ai g.As g.Ad g.Ayr g.Ayi g.Ayx re.A im.A fun Ar Ai Ax okA =>
  natStrict (re4 + cs.k24) fun wr4 =>
  natStrict (im4 + cs.k24) fun wi4 =>
  natStrict (bif co then karaXi eis cs.ms2 cs.mh5 cs.cd5 wr4 wi4 (xthird eis cs.p24 wr4 (wi4 &&& cs.lm4)) Ar Ai Ax
      (tw tau g.Ar g.Ayr) (tw tau g.Ai g.Ayi) (tw tau (thd eis g.As g.Ad) g.Ayx)
    else karaXr cs.ms2 cs.mh5 cs.cd5 wr4 wi4 Ar Ai (tw tau g.Ar g.Ayr) (tw tau g.Ai g.Ayi)) fun v =>
  k (Nat.ble 1 re.A && Nat.ble 1 im.A && okA) v

/-- chainCX47 level 6 from V re2, V im2 and the stored re4, im4: k gets re6, im6 -/
def chainC6 {α : Type} (eis : Bool) (tau h : Nat) (cs : CS) (w vr2 vi2 re4 im4 : Nat) (k : Nat → Nat → α) : α :=
  natStrict (re4 + cs.k24) fun wr4 =>
  natStrict (im4 + cs.k24) fun wi4 =>
  natStrict (xthird eis cs.p24 wr4 (wi4 &&& cs.lm4)) fun wx4 =>
  natStrict ((vr2 &&& cs.lm4) &&& cs.lm6) fun yr6 =>
  natStrict ((vi2 &&& cs.lm4) &&& cs.lm6) fun yi6 =>
  premul eis tau (h * w) cs.p26 yr6 yi6 fun z0 z1 z2 =>
  karaX eis cs.ms6 cs.mh6 cs.cd6 (wr4 &&& cs.lm6) (wi4 &&& cs.lm6) (wx4 &&& cs.lm6) z0 z1 z2 true true true k

/-! ### Agent L5 additions: q69-size fine split bodies and product groups of level 2 -/

/-- R box 4 (fine split, level 4 alone from a stored f2): f4 -/
def bodyR4 {α : Type} (tau h w : Nat) (cs : CS) (f2 : Nat) (k : Nat → α) : α :=
  natStrict (foldC tau h w) fun c =>
  chainV24 cs f2 fun v24 =>
  chainR4 c cs v24 k

/-- R box 5 (fine split, level 5 from a stored f4): certificate (A >= 1), f5 with the sign of A, v4 AND lm6 and
    f5 AND mh7 (unsigned, for box 67); the expressions of chainR45 -/
def bodyR5 {α : Type} (tau h w : Nat) (cs : CS) (sA : Bool) (x : WR) (f4 : Nat) (k : Bool → Nat → Nat → Nat → α) : α :=
  natStrict (foldC tau h w) fun c =>
  natStrict (c <<< (2 * h * w)) fun ct =>
  natStrict (f4 + cs.k24) fun v4 =>
  natStrict ((v4 * (x.A * ct) + cs.ms2) &&& cs.mh5) fun f5 =>
  k (Nat.ble 1 x.A) (flipR sA cs.cd5 f5) (v4 &&& cs.lm6) (f5 &&& cs.mh7)

/-- G box 4 (fine split, level 4 alone from a stored f2): check (digits of f4) and f4 -/
def bodyG4 {α : Type} (h w b : Nat) (cu : CU) (f2 : Nat) (k : Bool → Nat → α) : α :=
  natStrict (f2 &&& cu.mh4) fun f24 =>
  chainG4 h cu w f24 fun f4 =>
  k (okG cu h w b [f4]) f4

/-- G box 5 (fine split, level 5 from a stored f4): check (digits of f5, A >= 1), f5, f4 AND mh6, f5 AND mh7 -/
def bodyG5 {α : Type} (h w b : Nat) (cu : CU) (G : WR) (f4 : Nat) (k : Bool → Nat → Nat → Nat → α) : α :=
  natStrict (cm h w) fun c =>
  natStrict (c <<< (2 * h * w)) fun ct =>
  chainG5 cu f4 (G.A * ct) fun f5 =>
  k (okG cu h w b [f5] && Nat.ble 1 G.A) f5 (f4 &&& cu.mh6) (f5 &&& cu.mh7)

/-- C box 2pf, product group 01: f1, f2 (P0 re / im times the W forms re / im); certificate (P0 words, W words and
    forms); with bodyPF2 the products and the certificate of bodyPF -/
def bodyPF01 {α : Type} (eis : Bool) (tau h w : Nat) (cs : CS) (g : CXSg) (re im : WR) (k : Bool → Nat → Nat → α) : α :=
  formsW eis tau h w g re im fun okW Wr Wi _ =>
  prodC1 cs re.P0 Wr fun f1 =>
  prodC1 cs im.P0 Wi fun f2 =>
  k (Nat.ble 1 re.P0 && Nat.ble 1 im.P0 && okW) f1 f2

/-- C box 2pf, product group 2: f3 (P0 third form times the W third form); certificate (P0x, W words and forms) -/
def bodyPF2 {α : Type} (eis : Bool) (tau h w : Nat) (cs : CS) (g : CXSg) (re im : WR) (k : Bool → Nat → α) : α :=
  natStrict (xform eis g.P0r g.P0i g.P0x re.P0 im.P0) fun P0x =>
  formsW eis tau h w g re im fun okW _ _ Wx =>
  prodC1 cs P0x Wx fun f3 =>
  k (Nat.ble 1 P0x && okW) f3

/-- C box 2pg, product group 01: g1, g2; certificate (R1 words, R1 forms) -/
def bodyPG01 {α : Type} (eis : Bool) (tau h w : Nat) (cs : CS) (g : CXSg) (re im : WR) (k : Bool → Nat → Nat → α) : α :=
  formsR eis tau h w g re im fun okR Rr Ri _ =>
  prodC1 cs re.R1 Rr fun g1 =>
  prodC1 cs im.R1 Ri fun g2 =>
  k (Nat.ble 1 re.R1 && Nat.ble 1 im.R1 && okR) g1 g2

/-- C box 2pg, product group 2: g3; certificate (R1x, R1 words and forms) -/
def bodyPG2 {α : Type} (eis : Bool) (tau h w : Nat) (cs : CS) (g : CXSg) (re im : WR) (k : Bool → Nat → α) : α :=
  natStrict (xform eis g.Rr g.Ri g.Rx re.R1 im.R1) fun R1x =>
  formsR eis tau h w g re im fun okR _ _ Rx =>
  prodC1 cs R1x Rx fun g3 =>
  k (Nat.ble 1 R1x && okR) g3

/-- C box 3f (level 3 product split): the first product f1 = (vr2 Mr + ms2) AND mh3 of karaXr / karaXi (both
    coordinates), with the certificate of the Am words and forms -/
def bodyC3f {α : Type} (eis : Bool) (tau h w : Nat) (cs : CS) (g : CXSg) (re im : WR) (vr2 : Nat)
    (k : Bool → Nat → α) : α :=
  natStrict (foldC tau h w) fun c =>
  yforms eis tau (h * w) 0 c g.Mr g.Mi g.Ms g.Md g.Myr g.Myi g.Myx re.Am im.Am fun Mr _ _ okM =>
  natStrict ((vr2 * Mr + cs.ms2) &&& cs.mh3) fun f1 =>
  k (Nat.ble 1 re.Am && Nat.ble 1 im.Am && okM) f1

/-- C box 3 by coordinate with the stored first product f1 (bodyC3f): re3 = comb of f1 and f2 (co = false), im3 =
    comb of f1 and f3 (Eisenstein) or of f3, f1, f2 (Gauss); the other products as in karaXr / karaXi -/
def bodyC3g {α : Type} (co eis : Bool) (tau h w : Nat) (cs : CS) (g : CXSg) (re im : WR) (vr2 vi2 f1 : Nat)
    (k : Nat → α) : α :=
  natStrict (foldC tau h w) fun c =>
  yforms eis tau (h * w) 0 c g.Mr g.Mi g.Ms g.Md g.Myr g.Myi g.Myx re.Am im.Am fun _ Mi Mx _ =>
  natStrict (bif co then
      (natStrict (((xthird eis cs.p22 vr2 (vi2 &&& cs.lm2)) * Mx + cs.ms2) &&& cs.mh3) fun f3 =>
        (bif eis then comb cs.cd3 0 false [(tw tau g.Mr g.Myr, f1), (!(tw tau (thd eis g.Ms g.Md) g.Myx), f3)]
         else (natStrict ((vi2 * Mi + cs.ms2) &&& cs.mh3) fun f2 =>
          comb cs.cd3 0 false [(tw tau (thd eis g.Ms g.Md) g.Myx, f3), (!(tw tau g.Mr g.Myr), f1),
            (!(tw tau g.Mi g.Myi), f2)])))
    else
      (natStrict ((vi2 * Mi + cs.ms2) &&& cs.mh3) fun f2 =>
        comb cs.cd3 0 false [(tw tau g.Mr g.Myr, f1), (!(tw tau g.Mi g.Myi), f2)])) k

/-- C box 3m (level 3 with stored forms): the y forms Mr, Mi, Mx of the Am words (as bodyC3c) with their
    certificate, to be stored -/
def bodyC3m {α : Type} (eis : Bool) (tau h w : Nat) (g : CXSg) (re im : WR) (k : Bool → Nat → Nat → Nat → α) : α :=
  natStrict (foldC tau h w) fun c =>
  yforms eis tau (h * w) 0 c g.Mr g.Mi g.Ms g.Md g.Myr g.Myi g.Myx re.Am im.Am fun Mr Mi Mx okM =>
  k (Nat.ble 1 re.Am && Nat.ble 1 im.Am && okM) Mr Mi Mx

/-- C box 3 by coordinate on the stored Am forms (bodyC3m): the karaXr / karaXi expression of bodyC3c -/
def bodyC3s {α : Type} (co eis : Bool) (tau : Nat) (cs : CS) (g : CXSg) (vr2 vi2 Mr Mi Mx : Nat) (k : Nat → α) : α :=
  natStrict (bif co then karaXi eis cs.ms2 cs.mh3 cs.cd3 vr2 vi2 (xthird eis cs.p22 vr2 (vi2 &&& cs.lm2)) Mr Mi Mx
      (tw tau g.Mr g.Myr) (tw tau g.Mi g.Myi) (tw tau (thd eis g.Ms g.Md) g.Myx)
    else karaXr cs.ms2 cs.mh3 cs.cd3 vr2 vi2 Mr Mi (tw tau g.Mr g.Myr) (tw tau g.Mi g.Myi)) k

/-- V re2 alone from f1, f2, g1, g2 (the first comb of combV) -/
def combVr {α : Type} (cs : CS) (g : XSg) (f1 f2 g1 g2 : Nat) (k : Nat → α) : α :=
  natStrict (comb cs.cd2 cs.p22 true [(sx g.P0r g.Wr, f1), (!(sx g.P0i g.Wi), f2), (sx g.R1r g.Rr, g1),
    (!(sx g.R1i g.Ri), g2)]) k

/-- V im2 of an Eisenstein word alone from f1, f3, g1, g3 (the second comb of combV, eis = true) -/
def combViE {α : Type} (cs : CS) (g : XSg) (f1 f3 g1 g3 : Nat) (k : Nat → α) : α :=
  natStrict (comb cs.cd2 cs.p22 true [(sx g.P0r g.Wr, f1), (!(sx g.P0x g.Wx), f3), (sx g.R1r g.Rr, g1),
    (!(sx g.R1x g.Rx), g3)]) k

/-! ### Agent L5: U level splits (level 2 | levels 3 .. 7, the level-2 outputs stored by the first box and read
back by the second); every expression as in ChainH.chainT / ChainU.chainZ / ChainU.chainE (chainB has chainB2 /
chainB3 / chainB47 already) -/

/-- ChainH.chainT level 2: k gets t2 and 4 of the 11 check words of chainT (tchk of P0, W, R1, t2) -/
def chainT2 {α : Type} (TW B m2 P0 W R1 : Nat) (k : Nat → List Nat → α) : α :=
  natStrict (1 <<< (m2 * TW)) fun p2 =>
  natStrict (p2 - 1) fun l2 =>
  natStrict ((P0 * W + R1 * (R1 <<< TW)) &&& l2) fun t2 =>
  natStrict ((p2 / ((1 <<< TW) - 1)) * ((1 <<< TW) - (1 <<< B))) fun thi =>
  k t2 [tchk TW thi P0, tchk TW thi W, tchk TW thi R1, tchk TW thi t2]

/-- ChainH.chainT levels 3 .. 7 from a stored t2: k gets [t3, .., t7] and the other 7 check words of chainT (tchk of
    A, Am, t3, .., t7) -/
def chainT37 {α : Type} (TW B m2 m3 m4 m5 m6 m7 A Am t2 : Nat) (k : List Nat → List Nat → α) : α :=
  natStrict (1 <<< (m2 * TW)) fun p2 =>
  natStrict ((1 <<< (m3 * TW)) - 1) fun l3 =>
  natStrict ((1 <<< (m4 * TW)) - 1) fun l4 =>
  natStrict ((1 <<< (m5 * TW)) - 1) fun l5 =>
  natStrict ((1 <<< (m6 * TW)) - 1) fun l6 =>
  natStrict ((1 <<< (m7 * TW)) - 1) fun l7 =>
  natStrict (((t2 &&& l3) * Am) &&& l3) fun t3 =>
  natStrict (t2 &&& l4) fun t24 =>
  natStrict ((t24 * t24) &&& l4) fun t4 =>
  natStrict ((t4 * (A <<< TW)) &&& l5) fun t5 =>
  natStrict (((t4 &&& l6) * (t24 &&& l6)) &&& l6) fun t6 =>
  natStrict (((t5 &&& l7) * (t24 &&& l7)) &&& l7) fun t7 =>
  natStrict ((p2 / ((1 <<< TW) - 1)) * ((1 <<< TW) - (1 <<< B))) fun thi =>
  k [t3, t4, t5, t6, t7]
    [tchk TW thi A, tchk TW thi Am, tchk TW thi t3, tchk TW thi t4, tchk TW thi t5, tchk TW thi t6, tchk TW thi t7]

/-- ChainU.chainZ level 2: t2 -/
def chainZ2 {α : Type} (w m2 P0 W R1 : Nat) (k : Nat → α) : α :=
  natStrict ((1 <<< (m2 * w)) - 1) fun l2 =>
  natStrict ((P0 * W + R1 * (R1 <<< w)) &&& l2) k

/-- ChainU.chainZ levels 3 .. 7 from a stored t2: [t3, .., t7] -/
def chainZ37 {α : Type} (w m3 m4 m5 m6 m7 A Am t2 : Nat) (k : List Nat → α) : α :=
  natStrict ((1 <<< (m3 * w)) - 1) fun l3 =>
  natStrict ((1 <<< (m4 * w)) - 1) fun l4 =>
  natStrict ((1 <<< (m5 * w)) - 1) fun l5 =>
  natStrict ((1 <<< (m6 * w)) - 1) fun l6 =>
  natStrict ((1 <<< (m7 * w)) - 1) fun l7 =>
  natStrict (((t2 &&& l3) * Am) &&& l3) fun t3 =>
  natStrict (t2 &&& l4) fun t24 =>
  natStrict ((t24 * t24) &&& l4) fun t4 =>
  natStrict ((t4 * (A <<< w)) &&& l5) fun t5 =>
  natStrict (((t4 &&& l6) * (t24 &&& l6)) &&& l6) fun t6 =>
  natStrict (((t5 &&& l7) * (t24 &&& l7)) &&& l7) fun t7 =>
  k [t3, t4, t5, t6, t7]

/-- ChainU.chainE level 2: c2r, c2i -/
def chainE2 {α : Type} (w m2 P0r P0i Wr Wi R1r R1i : Nat) (k : Nat → Nat → α) : α :=
  natStrict (1 <<< (m2 * w)) fun p2 =>
  natStrict (p2 - 1) fun l2 =>
  emul p2 l2 P0r P0i Wr Wi fun ar ai =>
  esq p2 l2 R1r R1i fun br bi =>
  natStrict ((ar + (br <<< w)) &&& l2) fun c2r =>
  natStrict ((ai + (bi <<< w)) &&& l2) fun c2i =>
  k c2r c2i

/-- ChainU.chainE levels 3 .. 7 from the stored c2r, c2i: [c3r, c3i, .., c7r, c7i] -/
def chainE37 {α : Type} (w m3 m4 m5 m6 m7 Ar Ai Amr Ami c2r c2i : Nat) (k : List Nat → α) : α :=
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
  emul p3 l3 (c2r &&& l3) (c2i &&& l3) Amr Ami fun c3r c3i =>
  natStrict (c2r &&& l4) fun d4r =>
  natStrict (c2i &&& l4) fun d4i =>
  esq p4 l4 d4r d4i fun c4r c4i =>
  emul p5 l5 c4r c4i (Ar <<< w) (Ai <<< w) fun c5r c5i =>
  emul p6 l6 (c4r &&& l6) (c4i &&& l6) (d4r &&& l6) (d4i &&& l6) fun c6r c6i =>
  emul p7 l7 (c5r &&& l7) (c5i &&& l7) (d4r &&& l7) (d4i &&& l7) fun c7r c7i =>
  k [c3r, c3i, c4r, c4i, c5r, c5i, c6r, c6i, c7r, c7i]

/-- chainCX47 level 7 from V re2, V im2 and the stored re5, im5: k gets re7, im7 -/
def chainC7 {α : Type} (eis : Bool) (tau h : Nat) (cs : CS) (w vr2 vi2 re5 im5 : Nat) (k : Nat → Nat → α) : α :=
  natStrict ((re5 &&& cs.mh7) + cs.k27) fun xr7 =>
  natStrict ((im5 &&& cs.mh7) + cs.k27) fun xi7 =>
  natStrict (xthird eis cs.p27 xr7 (xi7 &&& cs.lm7)) fun xx7 =>
  premul eis tau (h * w) cs.p27 (((vr2 &&& cs.lm4) &&& cs.lm6) &&& cs.lm7) (((vi2 &&& cs.lm4) &&& cs.lm6) &&& cs.lm7)
    fun u0 u1 u2 =>
  karaX eis cs.ms6 cs.mh7 cs.cd7 xr7 xi7 xx7 u0 u1 u2 true true true k

end ChainS

end

end Pilot
