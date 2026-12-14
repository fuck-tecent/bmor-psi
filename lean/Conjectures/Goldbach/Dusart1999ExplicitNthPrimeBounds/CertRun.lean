import Mathlib

/-!
# Kernel Certificate Runner for Dusart (1999) Lower Bound

Runs the one-sided SWAR bitmask sieve certificate up to `42,991,616 = 164 * 2^18`.
Adapted from the SWAR bitmask sieve pattern in `Conjectures.Goldbach.RhSchoenfeldPiAssembly`.
-/

namespace Dusart1999

def S : ℕ := 1000000000

def dLogHi (b a : ℕ) : ℕ :=
  if b ≤ a then 0
  else (S * (b - a) * (a + b) + 2 * a * b - 1) / (2 * a * b)

def firstHit (start p : ℕ) : ℕ :=
  let minVal := if 2 * start + 1 < p * p then p * p else 2 * start + 1
  let rem := minVal % p
  let hit := if rem == 0 then minVal else minVal + (p - rem)
  let oddHit := if hit % 2 == 0 then hit + p else hit
  (oddHit - (2 * start + 1)) / 2

def sievePrime (start W : ℕ) (mask : ℕ) (pp : ℕ × ℕ) : ℕ :=
  let p := pp.1
  let pat := pp.2
  let r := firstHit start p
  if r >= W then mask
  else mask ||| (pat <<< r)

def sieveBlock (start W full : ℕ) (primes : List (ℕ × ℕ)) : ℕ :=
  let comp := primes.foldl (sievePrime start W) 0
  full - (comp &&& full)

def swarMask (W step : ℕ) : ℕ :=
  let period := 2 * step
  let unit := (1 <<< step) - 1
  (((1 <<< W) - 1) / ((1 <<< period) - 1)) * unit

def mkSwarMasksGo : ℕ → ℕ → ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, _, _, acc => acc.reverse
  | fuel + 1, W, step, acc =>
    if step >= W then acc.reverse
    else mkSwarMasksGo fuel W (2 * step) ((step, swarMask W step) :: acc)

def mkSwarMasks (W : ℕ) : List (ℕ × ℕ) :=
  mkSwarMasksGo W W 1 []

def popcountMasks (masks : List (ℕ × ℕ)) (x : ℕ) : ℕ :=
  masks.foldl (fun acc sm => (acc &&& sm.2) + ((acc >>> sm.1) &&& sm.2)) x

def isSmallPrimeGo (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, d =>
    if d * d > n then true
    else if n % d == 0 then false
    else isSmallPrimeGo n fuel (d + 2)

def isSmallPrimeOdd (n : ℕ) : Bool :=
  if n < 3 then false else isSmallPrimeGo n n 3

def mkPat (W p : ℕ) : ℕ :=
  let m := W / p + 1
  ((1 <<< (p * m)) - 1) / ((1 <<< p) - 1)

def oddPrimeTableGo (W : ℕ) : ℕ → ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, _, acc => acc
  | fuel + 1, k, acc =>
    if k < 3 then acc
    else
      let acc' :=
        if isSmallPrimeOdd k then (k, mkPat W k) :: acc
        else acc
      oddPrimeTableGo W fuel (k - 2) acc'

def oddPrimeTable (N W : ℕ) : List (ℕ × ℕ) :=
  let k0 := if N % 2 == 0 then N - 1 else N
  oddPrimeTableGo W (k0 / 2 + 1) k0 []

structure CertState where
  a : ℕ
  cnt : ℕ
  logHi : ℕ
  llHi : ℕ
  ok : Bool

def stepChunk (subW : ℕ) (masks : List (ℕ × ℕ)) (st : CertState) (bits : ℕ) : CertState :=
  let dc := popcountMasks masks bits
  let a' := st.a + 2 * subW
  let cnt' := st.cnt + dc
  let logHi' := if dc == 0 then st.logHi else st.logHi + dLogHi cnt' st.cnt
  let llHi' := if dc == 0 then st.llHi else st.llHi + dLogHi logHi' st.logHi
  let ok' := st.ok && Nat.blt (cnt' * (logHi' + llHi' - S)) (st.a * S)
  { a := a', cnt := cnt', logHi := logHi', llHi := llHi', ok := ok' }

def runChunks (subW : ℕ) (masks : List (ℕ × ℕ)) (subMask : ℕ) :
    ℕ → ℕ → CertState → CertState
  | 0, _, st => st
  | k + 1, pm, st =>
    let st' := stepChunk subW masks st (pm &&& subMask)
    runChunks subW masks subMask k (pm >>> subW) st'

def runBlocksGo (ps : List (ℕ × ℕ)) (W full : ℕ)
    (subW : ℕ) (masks : List (ℕ × ℕ)) (subMask : ℕ)
    (chunksPerBlock : ℕ) : ℕ → ℕ → CertState → CertState
  | 0, _, st => st
  | rem + 1, b, st =>
    let pm := sieveBlock (b * W) W full ps
    let st' := runChunks subW masks subMask chunksPerBlock pm st
    runBlocksGo ps W full subW masks subMask chunksPerBlock rem (b + 1) st'

def runBlocks (ps : List (ℕ × ℕ)) (W full : ℕ)
    (subW : ℕ) (masks : List (ℕ × ℕ)) (subMask : ℕ)
    (startBlock numBlocks : ℕ) (st : CertState) : CertState :=
  runBlocksGo ps W full subW masks subMask (W / subW) numBlocks startBlock st

def initCertState : CertState :=
  { a := 2048, cnt := 309, logHi := 5733341300, llHi := 1746298600, ok := true }

def runDusartCert : CertState :=
  let W := 131072
  let full := (1 <<< W) - 1
  let ps := oddPrimeTable 6557 W
  let pm0 := sieveBlock 0 W full ps
  let st0 := initCertState
  let m8 := mkSwarMasks 8
  let st1 := runChunks 8 m8 ((1 <<< 8) - 1) 896 (pm0 >>> 1024) st0
  let m16 := mkSwarMasks 16
  let st2 := runChunks 16 m16 ((1 <<< 16) - 1) 1536 (pm0 >>> 8192) st1
  let m64 := mkSwarMasks 64
  let st3 := runChunks 64 m64 ((1 <<< 64) - 1) 1536 (pm0 >>> 32768) st2
  let m128 := mkSwarMasks 128
  let st4 := runBlocks ps W full 128 m128 ((1 <<< 128) - 1) 1 3 st3
  let m512 := mkSwarMasks 512
  let st5 := runBlocks ps W full 512 m512 ((1 <<< 512) - 1) 4 12 st4
  let m2048 := mkSwarMasks 2048
  let st6 := runBlocks ps W full 2048 m2048 ((1 <<< 2048) - 1) 16 48 st5
  let m8192 := mkSwarMasks 8192
  runBlocks ps W full 8192 m8192 ((1 <<< 8192) - 1) 64 100 st6

def checkDusartFinal (st : CertState) : Bool :=
  st.ok && (st.a == 42991616)

set_option maxRecDepth 20000 in
theorem dusart_cert_ok : checkDusartFinal runDusartCert = true := by
  decide +kernel

end Dusart1999
