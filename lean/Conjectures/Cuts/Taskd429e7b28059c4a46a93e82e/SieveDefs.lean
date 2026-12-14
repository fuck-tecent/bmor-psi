import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.MEngineB

section
/-! Adapted from wanyank's Task6e0f1bf5168b5b9e6f14218d, MEngine and MEngineB (Apache-2.0). -/
noncomputable section

namespace PrimeAP

/- The phase wheel can require twelve fields.  Reserve thirteen 64-bit fields,
then a 64-bit field for the count and a 128-bit field for the residue. -/
open Pilot Pilot.Swar

namespace Hist2
open Pilot.Hist2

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
  let addr := tauAddr n A beta pp 0 + (d <<< 832)
  let op1 := ones C n * (fieldStarts pp.length + (1 <<< 832))
  let oh1 := Swar.reach 64 op1 addr 6 op1
  let op2 := ones C n <<< 896
  let oh2 := Swar.reach 128 op2 (lam <<< 896) 7 op2
  let cwd := oh1 + oh2 - ones C n * ((1 <<< 832) + (1 <<< 896))
  (e.1 && okD && okC, Swar.perm (h + 10) (tswaps h) cwd)

end Hist2

namespace Hist3
open Pilot.Hist2

def batchR (q rb s h hu cmin j0 cap : Nat) : Bool × Nat :=
  let n := 1 <<< h
  let cs := PrimeAP.Hist2.compactStage q s h hu cmin j0 cap
  natStrict cs.2 fun tr =>
  let U := q <<< hu
  let Un := U * n
  let S := strikeAligned n U (alignedPrimes q) ||| strikePhase n U tr (phasePrimes q) 0
  natStrict (lowMask Un - (S &&& lowMask Un)) fun X =>
  let lv := bitLen 7 (min 64 ((1 <<< hu) - cmin) - 1)
  let hiRows := (tr >>> (832 * n)) &&& lowMask ((1 <<< lv) * n)
  let valid := (lowMask (q * cmin * n) |||
    ((Swar.spreadRows n (q * n) lv lv hiRows * ones n q) <<< (q * cmin * n))) &&& lowMask Un
  let invLo := (tr >>> (896 * n)) &&& lowMask (q * n)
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

/- A wheel prime is at most 41.  The 40-bit quotient field suffices even
when the phase numerator is wider than 32 bits. -/
def pre (q rb hu cmin cap : Nat) : Bool :=
  Nat.ble hu 7 && Nat.ble cmin 64 && Nat.ble ((1 <<< hu) + 64) (cmin + 255) && Nat.ble q rb &&
    Nat.ble cap ((1 <<< 32) - 1)

end Hist3

open Pilot.Hist3 Pilot.SegP

namespace SegP

def segRecP (q s cap a0 ft : Nat) (us : List Nat) (cfg : Cfg) (h hu cmin j0 : Nat) : Nat :=
  let n := 1 <<< h
  let r := PrimeAP.Hist3.batchR q 128 s h hu cmin j0 cap
  bif r.1 && PrimeAP.Hist3.pre q 128 hu cmin cap && Nat.ble (3 * a0) j0 then
    natStrict r.2 fun Y =>
    bif (Y &&& (ones 8 (128 * n) * 192)) == 0 then
      natStrict (recP h (Nat.mod (j0 - 3 * a0) 3) Y 0 cfg) fun P =>
      natStrict (tsl h ft Y us) fun T =>
      P + (T <<< (nl h * cfgW cfg)) + (1 <<< (nl h * cfgW cfg + n * ft))
    else 0
  else 0

def segRecU (q s cap a0 ft w fs : Nat) (us : List Nat) (h hu cmin j0 : Nat) : Nat :=
  let n := 1 <<< h
  let r := PrimeAP.Hist3.batchR q 128 s h hu cmin j0 cap
  bif r.1 && PrimeAP.Hist3.pre q 128 hu cmin cap && Nat.ble (3 * a0) j0 then
    natStrict r.2 fun Y =>
    bif (Y &&& (ones 8 (128 * n) * 128)) == 0 then
      natStrict (recU h w fs (Nat.mod (j0 - 3 * a0) 3) Y 0 us) fun P =>
      natStrict (tsl h ft Y us) fun T =>
      P + (T <<< (nl h * w * us.length)) + (1 <<< (nl h * w * us.length + n * ft))
    else 0
  else 0

end SegP

namespace SegQ
open Pilot.SegQ

def segRecB (q s cap a0 ft : Nat) (us : List Nat) (cfg : Cfg) (h hu cmin j0 : Nat) : Nat :=
  let n := 1 <<< h
  let r := PrimeAP.Hist3.batchR q 128 s h hu cmin j0 cap
  bif r.1 && PrimeAP.Hist3.pre q 128 hu cmin cap && Nat.ble (3 * a0) j0 then
    natStrict r.2 fun Y =>
    bif (Y &&& (ones 8 (128 * n) * 192)) == 0 then
      natStrict (recB h (Nat.mod (j0 - 3 * a0) 3) Y 0 cfg) fun P =>
      natStrict (tslB h ft us Y) fun T =>
      P + (T <<< (nl h * cfgW cfg)) + (1 <<< (nl h * cfgW cfg + n * ft))
    else 0
  else 0

def segRecUB (q s cap a0 ft w fs : Nat) (us : List Nat) (h hu cmin j0 : Nat) : Nat :=
  let n := 1 <<< h
  let r := PrimeAP.Hist3.batchR q 128 s h hu cmin j0 cap
  bif r.1 && PrimeAP.Hist3.pre q 128 hu cmin cap && Nat.ble (3 * a0) j0 then
    natStrict r.2 fun Y =>
    bif (Y &&& (ones 8 (128 * n) * 128)) == 0 then
      natStrict (recU h w fs (Nat.mod (j0 - 3 * a0) 3) Y 0 us) fun P =>
      natStrict (tslB h ft us Y) fun T =>
      P + (T <<< (nl h * w * us.length)) + (1 <<< (nl h * w * us.length + n * ft))
    else 0
  else 0

end SegQ

end PrimeAP
end
end

section
/-! Adapted from wanyank's Task6e0f1bf5168b5b9e6f14218d, MEngine (Apache-2.0).
The unit group for modulus three has a single positive/negative pair.
Spread the three adjacent bytes directly into the final lane. -/

noncomputable section
namespace PrimeAP.Seg3

open Pilot Pilot.Swar

def tri24 (h w fs rho R : Nat) : Nat :=
  natStrict (spreadRows 24 w (h - 1) (h - 1) (R <<< (8 * rho))) fun t =>
  natStrict (t &&& (ones w (1 <<< (h - 1)) * (255 <<< 16))) fun t2 =>
  natStrict ((t - t2) + (t2 <<< (2 * fs - 16))) fun u =>
  natStrict (u &&& (ones w (1 <<< (h - 1)) * (255 <<< 8))) fun t1 =>
  (u - t1) + (t1 <<< (fs - 8))

def half (h hs w fs rho Y a b : Nat) : Nat :=
  tri24 h (hs * w) fs rho (Pilot.SegP.rowP h a Y) <<< (b * w)

def sumE (h hs w fs rho Y : Nat) (ng : Bool) : List (Nat × Nat × Bool) → Nat
  | [] => 0
  | (a, b, g) :: r => bif g == ng then half h hs w fs rho Y a b + sumE h hs w fs rho Y ng r
                      else sumE h hs w fs rho Y ng r

def biasH (h hs w fs rho : Nat) : Nat :=
  tri24 h (hs * w) fs rho (ones 8 ((1 <<< h) - 1)) * (ones w hs <<< (fs - 1))

def part (h hs w fs bia rho Y : Nat) (es : List (Nat × Nat × Bool)) : Nat :=
  bif bia == 0 then sumE h hs w fs rho Y false es
  else (sumE h hs w fs rho Y false es + biasH h hs w fs rho) - sumE h hs w fs rho Y true es

def recP (h rho Y : Nat) : Nat → Pilot.SegP.Cfg → Nat
  | _, [] => 0
  | off, (hs, w, fs, _, bia, es) :: r =>
    (part h hs w fs bia rho Y es <<< off) + recP h rho Y (off + Pilot.SegP.nl h * (hs * w)) r

def segRec (q s cap a0 ft : Nat) (us : List Nat) (cfg : Pilot.SegP.Cfg) (h hu cmin j0 : Nat) : Nat :=
  let n := 1 <<< h
  let r := PrimeAP.Hist3.batchR q 128 s h hu cmin j0 cap
  bif r.1 && PrimeAP.Hist3.pre q 128 hu cmin cap && Nat.ble (3 * a0) j0 then
    natStrict r.2 fun Y =>
    bif (Y &&& (ones 8 (128 * n) * 192)) == 0 then
      natStrict (recP h (Nat.mod (j0 - 3 * a0) 3) Y 0 cfg) fun P =>
      natStrict (Pilot.SegP.tsl h ft Y us) fun T =>
      P + (T <<< (Pilot.SegP.nl h * Pilot.SegP.cfgW cfg)) + (1 <<< (Pilot.SegP.nl h * Pilot.SegP.cfgW cfg + n * ft))
    else 0
  else 0

end PrimeAP.Seg3
end
end
