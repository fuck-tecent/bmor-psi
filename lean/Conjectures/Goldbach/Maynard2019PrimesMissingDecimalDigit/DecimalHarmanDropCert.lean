import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring

/-!
# Certified Rational Box-Cover Bounds for Base-10 Harman Dropped Mass

Pure `ℕ` fixed-point arithmetic (coordinate scale `C = 10^6`, value scale `V = 10^9`)
certifying that the 8 dropped-region model integrals at
`θ₁ = 3601 / 10000`, `θ₂ = 4249 / 10000`, `omegaMax = 5672 / 10000`
sum to at most `996800000 / 10^9 < 0.997 < 1`.
-/

namespace Maynard2019PrimesMissingDecimalDigit

namespace DropCert

def C : ℕ := 1000000
def V : ℕ := 1000000000
def TH1 : ℕ := 360100
def TH2 : ℕ := 424900
def GAP : ℕ := 64800
def Z5 : ℕ := 575100
def Z6 : ℕ := 639900
def WMAX : ℕ := 567200

/-- Ceiling division `(a + b - 1) / b` for `b > 0`. -/
def cdiv (a b : ℕ) : ℕ := (a + b - 1) / b

/-- Upper bound on `V * log (a1 / a0)` via `log (a1 / a0) ≤ (a1 - a0) * (a1 + a0) / (2 * a0 * a1)`. -/
def logUbN (a0 a1 : ℕ) : ℕ :=
  if a0 < a1 then cdiv ((a1 - a0) * (a1 + a0) * V) (2 * a0 * a1) else 0

/-- Upper bound on `V * (1 / (a0 / C) - 1 / (a1 / C)) = V * C * (a1 - a0) / (a0 * a1)`. -/
def invDiffN (a0 a1 : ℕ) : ℕ :=
  if a0 < a1 then cdiv ((a1 - a0) * C * V) (a0 * a1) else 0

/-- Ceiling product `ceil (x * y / V)`. -/
def mulV (x y : ℕ) : ℕ := cdiv (x * y) V

/-- Last-variable Buchstab factor in units of `V` for last exponent in `[b0, b1]`
and sum of exponents in `[sumLo, sumHi]`. -/
def lastFacN (b0 b1 sumLo sumHi : ℕ) : ℕ :=
  if b0 < b1 then
    let remLo := max b0 (if sumHi < C then C - sumHi else 0)
    let remHi := if sumLo < C then C - sumLo else 0
    if remHi ≤ 2 * b0 then
      cdiv (logUbN b0 b1 * C) remLo
    else if 2 * b1 ≤ remLo then
      cdiv (invDiffN b0 b1 * WMAX) C
    else
      let om := max (cdiv (b1 * C) remLo) WMAX
      cdiv (invDiffN b0 b1 * om) C
  else 0

/-- Subtract one open interval `(elo, ehi)` from a list of intervals. -/
def subOneIv (elo ehi : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | (lo, hi) :: rest =>
    let tail := subOneIv elo ehi rest
    if ehi ≤ lo ∨ hi ≤ elo then
      (lo, hi) :: tail
    else
      let r1 := if ehi < hi then (ehi, hi) :: tail else tail
      if lo < elo then (lo, elo) :: r1 else r1

/-- Subtract a list of open intervals `(elo, ehi)` (ignoring empty ones `ehi ≤ elo`). -/
def subIvs : List (ℕ × ℕ) → List (ℕ × ℕ) → List (ℕ × ℕ)
  | ivs, [] => ivs
  | ivs, (elo, ehi) :: es =>
    if elo < ehi then subIvs (subOneIv elo ehi ivs) es else subIvs ivs es

/-- Uniform integer grid point `i` of `n` on `[lo, hi]`. -/
def gridPt (lo hi n i : ℕ) : ℕ :=
  if n ≤ i then hi else lo + ((hi - lo) * i) / n

/-- Linear sum `f 0 + ... + f (n - 1)` for small `n ≤ 120`. -/
def sumNat (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => sumNat f n + f n

lemma sumNat_eq_finset_sum (f : ℕ → ℕ) (n : ℕ) :
    sumNat f n = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sumNat, Finset.sum_range_succ, ih]

/-- Binary-tree sum of `f lo + ... + f (lo + 2^d - 1)` (max recursion depth `d`). -/
def sumPow2 (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, lo => f lo
  | d + 1, lo => sumPow2 f d lo + sumPow2 f d (lo + 2 ^ d)

lemma sumPow2_eq_finset_sum (f : ℕ → ℕ) (d lo : ℕ) :
    sumPow2 f d lo = ∑ i ∈ Finset.Ico lo (lo + 2 ^ d), f i := by
  induction d generalizing lo with
  | zero =>
    simp [sumPow2]
  | succ d ih =>
    rw [sumPow2, ih lo, ih (lo + 2 ^ d)]
    have h1 : lo ≤ lo + 2 ^ d := Nat.le_add_right lo (2 ^ d)
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
    have h2 : lo + 2 ^ d ≤ lo + 2 ^ (d + 1) := by omega
    have heq : lo + 2 ^ d + 2 ^ d = lo + 2 ^ (d + 1) := by omega
    rw [heq, Finset.sum_Ico_consecutive f h1 h2]

lemma sumPow2_zero_eq_range (f : ℕ → ℕ) (d : ℕ) :
    sumPow2 f d 0 = ∑ i ∈ Finset.range (2 ^ d), f i := by
  rw [sumPow2_eq_finset_sum, zero_add, Nat.Ico_zero_eq_range]

def sumList (f : ℕ × ℕ → ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | x :: xs => f x + sumList f xs

def exclPair (x0 x1 : ℕ) : List (ℕ × ℕ) :=
  [(TH1 - x0, TH2 - x1), (Z5 - x0, Z6 - x1)]

/-! ### 2D regions: U1, U2, U7, U8 -/

def cellU1 (ia : ℕ) : ℕ :=
  let a0 := gridPt (Z6 / 2) TH1 64 ia
  let a1 := gridPt (Z6 / 2) TH1 64 (ia + 1)
  let blo := max GAP (Z6 - a1)
  let bhi := min a1 ((C - a0 + 1) / 2)
  if blo < bhi then
    let la := logUbN a0 a1
    sumPow2 (fun ib =>
      let b0 := gridPt blo bhi 16 ib
      let b1 := gridPt blo bhi 16 (ib + 1)
      mulV la (lastFacN b0 b1 (a0 + b0) (a1 + b1))) 4 0
  else 0

def cellU2 (ia : ℕ) : ℕ :=
  let a0 := gridPt (Z6 / 3) TH1 384 ia
  let a1 := gridPt (Z6 / 3) TH1 384 (ia + 1)
  let blo := max GAP (max (TH2 - a1) ((Z6 - a1) / 2))
  let bhi := min a1 (min (Z5 - a0) ((C - a0 + 1) / 2))
  if blo < bhi then
    let la := logUbN a0 a1
    sumPow2 (fun ib =>
      let b0 := gridPt blo bhi 32 ib
      let b1 := gridPt blo bhi 32 (ib + 1)
      if b0 < b1 then
        let remLo := max b0 (if a1 + b1 < C then C - a1 - b1 else 0)
        mulV la (cdiv (logUbN b0 b1 * C) remLo)
      else 0) 5 0
  else 0

def cellU7 (ia : ℕ) : ℕ :=
  let a0 := gridPt TH2 (C / 2) 384 ia
  let a1 := gridPt TH2 (C / 2) 384 (ia + 1)
  let blo := max GAP (Z6 - a1)
  let bhi := min a1 ((C - a0 + 1) / 2)
  if blo < bhi then
    let la := logUbN a0 a1
    sumPow2 (fun ib =>
      let b0 := gridPt blo bhi 32 ib
      let b1 := gridPt blo bhi 32 (ib + 1)
      mulV la (lastFacN b0 b1 (a0 + b0) (a1 + b1))) 5 0
  else 0

def cellU8 (ia : ℕ) : ℕ :=
  let a0 := gridPt TH2 (C / 2) 384 ia
  let a1 := gridPt TH2 (C / 2) 384 (ia + 1)
  let blo := max GAP (max (TH2 - a1) ((Z6 - a1) / 2))
  let bhi := min a1 (min (Z5 - a0) ((C - a0 + 1) / 2))
  if blo < bhi then
    let la := logUbN a0 a1
    sumPow2 (fun ib =>
      let b0 := gridPt blo bhi 32 ib
      let b1 := gridPt blo bhi 32 (ib + 1)
      mulV la (lastFacN b0 b1 (a0 + b0) (a1 + b1))) 5 0
  else 0

def totalU1 : ℕ := sumPow2 cellU1 6 0
def totalU2 : ℕ :=
  sumPow2 cellU2 6 0 + sumPow2 cellU2 6 64 + sumPow2 cellU2 6 128 +
  sumPow2 cellU2 6 192 + sumPow2 cellU2 6 256 + sumPow2 cellU2 6 320
def totalU7 : ℕ :=
  sumPow2 cellU7 6 0 + sumPow2 cellU7 6 64 + sumPow2 cellU7 6 128 +
  sumPow2 cellU7 6 192 + sumPow2 cellU7 6 256 + sumPow2 cellU7 6 320
def totalU8 : ℕ :=
  sumPow2 cellU8 6 0 + sumPow2 cellU8 6 64 + sumPow2 cellU8 6 128 +
  sumPow2 cellU8 6 192 + sumPow2 cellU8 6 256 + sumPow2 cellU8 6 320

/-! ### 3D region: U34 -/

def cellU34 (ia : ℕ) : ℕ :=
  let a0 := gridPt (Z6 / 3) TH1 96 ia
  let a1 := gridPt (Z6 / 3) TH1 96 (ia + 1)
  let blo := max GAP (max (TH2 - a1) ((Z6 - a1) / 2))
  let bhi := min a1 (min (Z5 - a0) ((C - a0 + 1) / 2))
  if blo < bhi then
    let la := logUbN a0 a1
    sumPow2 (fun ib =>
      let b0 := gridPt blo bhi 32 ib
      let b1 := gridPt blo bhi 32 (ib + 1)
      let clo := b0
      let chi := (C - a0 - b0 + 1) / 2
      if b0 < b1 ∧ clo < chi then
        let lab := mulV la (logUbN b0 b1)
        let excls := exclPair 0 0 ++ exclPair a0 a1 ++ exclPair b0 b1 ++ exclPair (a0 + b0) (a1 + b1)
        let ivs := subIvs [(clo, chi)] excls
        sumList (fun iv =>
          let m := (iv.1 + iv.2) / 2
          mulV lab (lastFacN iv.1 m (a0 + b0 + iv.1) (a1 + b1 + m)) +
          mulV lab (lastFacN m iv.2 (a0 + b0 + m) (a1 + b1 + iv.2))) ivs
      else 0) 5 0
  else 0

def totalU34 : ℕ :=
  sumPow2 cellU34 5 0 + sumPow2 cellU34 5 32 + sumPow2 cellU34 5 64

/-! ### 4D regions: U5, U9 -/

def cellU5 (ia : ℕ) : ℕ :=
  let a0 := gridPt (TH2 / 2) TH1 48 ia
  let a1 := gridPt (TH2 / 2) TH1 48 (ia + 1)
  let blo := max GAP (TH2 - a1)
  let bhi := min a1 (min (Z5 - a0) ((Z6 - a0 + 1) / 2))
  if blo < bhi then
    let la := logUbN a0 a1
    sumNat (fun ib =>
      let b0 := gridPt blo bhi 24 ib
      let b1 := gridPt blo bhi 24 (ib + 1)
      let clo := GAP
      let chi := min b1 (C - a0 - b0 - 2 * GAP)
      if b0 < b1 ∧ clo < chi then
        let lab := mulV la (logUbN b0 b1)
        let cExcls := exclPair a0 a1 ++ exclPair b0 b1 ++ exclPair (a0 + b0) (a1 + b1)
        let cIvs := subIvs [(clo, chi)] cExcls
        sumList (fun civ =>
          sumPow2 (fun ic =>
            let c0 := gridPt civ.1 civ.2 8 ic
            let c1 := gridPt civ.1 civ.2 8 (ic + 1)
            let dlo := GAP
            let dhi := min c1 ((C - a0 - b0 - c0 + 1) / 2)
            if c0 < c1 ∧ dlo < dhi then
              let labc := mulV lab (logUbN c0 c1)
              let dExcls :=
                exclPair a0 a1 ++ exclPair b0 b1 ++ exclPair c0 c1 ++
                exclPair (a0 + b0) (a1 + b1) ++ exclPair (a0 + c0) (a1 + c1) ++
                exclPair (b0 + c0) (b1 + c1) ++ exclPair (a0 + b0 + c0) (a1 + b1 + c1)
              let dIvs := subIvs [(dlo, dhi)] dExcls
              sumList (fun div_ =>
                mulV labc (lastFacN div_.1 div_.2 (a0 + b0 + c0 + div_.1) (a1 + b1 + c1 + div_.2))) dIvs
            else 0) 3 0) cIvs
      else 0) 24
  else 0

def totalU5 : ℕ :=
  sumPow2 cellU5 3 0 + sumPow2 cellU5 3 8 + sumPow2 cellU5 3 16 +
  sumPow2 cellU5 3 24 + sumPow2 cellU5 3 32 + sumPow2 cellU5 3 40

def cellU9 (ia : ℕ) : ℕ :=
  let a0 := gridPt TH2 (C / 2) 8 ia
  let a1 := gridPt TH2 (C / 2) 8 (ia + 1)
  let blo := max GAP (TH2 - a1)
  let bhi := min a1 (min (Z5 - a0) ((Z6 - a0 + 1) / 2))
  if blo < bhi then
    let la := logUbN a0 a1
    sumPow2 (fun ib =>
      let b0 := gridPt blo bhi 8 ib
      let b1 := gridPt blo bhi 8 (ib + 1)
      let clo := GAP
      let chi := min b1 (C - a0 - b0 - 2 * GAP)
      if b0 < b1 ∧ clo < chi then
        let lab := mulV la (logUbN b0 b1)
        let cExcls := exclPair a0 a1 ++ exclPair b0 b1 ++ exclPair (a0 + b0) (a1 + b1)
        let cIvs := subIvs [(clo, chi)] cExcls
        sumList (fun civ =>
          sumPow2 (fun ic =>
            let c0 := gridPt civ.1 civ.2 4 ic
            let c1 := gridPt civ.1 civ.2 4 (ic + 1)
            let dlo := GAP
            let dhi := min c1 ((C - a0 - b0 - c0 + 1) / 2)
            if c0 < c1 ∧ dlo < dhi then
              let labc := mulV lab (logUbN c0 c1)
              let dExcls :=
                exclPair a0 a1 ++ exclPair b0 b1 ++ exclPair c0 c1 ++
                exclPair (a0 + b0) (a1 + b1) ++ exclPair (a0 + c0) (a1 + c1) ++
                exclPair (b0 + c0) (b1 + c1) ++ exclPair (a0 + b0 + c0) (a1 + b1 + c1)
              let dIvs := subIvs [(dlo, dhi)] dExcls
              sumList (fun div_ =>
                mulV labc (lastFacN div_.1 div_.2 (a0 + b0 + c0 + div_.1) (a1 + b1 + c1 + div_.2))) dIvs
            else 0) 2 0) cIvs
      else 0) 3 0
  else 0

def totalU9 : ℕ := sumPow2 cellU9 3 0

/-! ### 4D region: U6 (zero-List 2-piece grid `76 + 28 = 104` with full symmetry) -/

def u6Mid : ℕ := 180000
def u6M1 : ℕ := 76
def u6M2 : ℕ := 28
def u6M : ℕ := 104

def u6Pt (i : ℕ) : ℕ :=
  if i ≤ u6M1 then
    GAP + ((u6Mid - GAP) * i) / u6M1
  else if i < u6M then
    u6Mid + ((TH1 - GAP - u6Mid) * (i - u6M1)) / u6M2
  else
    TH1 - GAP

def inT2Box (lo hi : ℕ) : Bool :=
  (TH1 < lo && hi < TH2) || (Z5 < lo && hi < Z6)

def trim1 (lo hi elo ehi : ℕ) : ℕ × ℕ :=
  if lo < hi && elo < ehi then
    let lo' := if elo ≤ lo && lo < ehi then ehi else lo
    let hi' := if elo < hi && hi ≤ ehi then elo else hi
    (lo', hi')
  else (lo, hi)

def evalU6Seg (a0 a1 b0 b1 c0 c1 labc sym1 sym2 p0 p1 : ℕ) : ℕ :=
  let (p0, p1) := trim1 p0 p1 (Z5 - (a0 + b0 + c0)) (Z6 - (a1 + b1 + c1))
  let (p0, p1) := trim1 p0 p1 (TH1 - (a0 + c0)) (TH2 - (a1 + c1))
  let (p0, p1) := trim1 p0 p1 (TH1 - (b0 + c0)) (TH2 - (b1 + c1))
  if p0 < p1 then
    if p1 ≤ c0 then
      cdiv (mulV labc (lastFacN p0 p1 (a0 + b0 + c0 + p0) (a1 + b1 + c1 + p1))) sym1
    else if c0 ≤ p0 then
      let remLo := max p0 (if a1 + b1 + c1 + p1 < C then C - a1 - b1 - c1 - p1 else 0)
      let om := if 2 * p1 ≤ remLo then WMAX else max (cdiv (p1 * C) remLo) WMAX
      cdiv (mulV labc (cdiv (cdiv (logUbN p0 p1 * C) p0 * om) C)) sym2
    else
      let lf1 := lastFacN p0 c0 (a0 + b0 + c0 + p0) (a1 + b1 + c1 + c0)
      let remLo := max c0 (if a1 + b1 + c1 + p1 < C then C - a1 - b1 - c1 - p1 else 0)
      let om := if 2 * p1 ≤ remLo then WMAX else max (cdiv (p1 * C) remLo) WMAX
      let lf2 := cdiv (cdiv (logUbN c0 p1 * C) c0 * om) C
      cdiv (mulV labc lf1) sym1 + cdiv (mulV labc lf2) sym2
  else 0

def evalU6Split2 (a0 a1 b0 b1 c0 c1 labc sym1 sym2 q0 q1 : ℕ) : ℕ :=
  if q0 < q1 then
    let f0 := TH1 - (a0 + b0)
    let f1 := TH2 - (a1 + b1)
    if f0 < f1 then
      evalU6Seg a0 a1 b0 b1 c0 c1 labc sym1 sym2 q0 (min q1 f0) +
      evalU6Seg a0 a1 b0 b1 c0 c1 labc sym1 sym2 (max q0 f1) q1
    else
      evalU6Seg a0 a1 b0 b1 c0 c1 labc sym1 sym2 q0 q1
  else 0

def cellU6 (ia : ℕ) : ℕ :=
  let a0 := u6Pt ia
  let a1 := u6Pt (ia + 1)
  let la := logUbN a0 a1
  sumNat (fun ib =>
    let b0 := u6Pt ib
    let b1 := u6Pt (ib + 1)
    if a0 + b0 < TH1 then
      let lab := mulV la (logUbN b0 b1)
      sumNat (fun ic =>
        let c0 := u6Pt ic
        let c1 := u6Pt (ic + 1)
        if inT2Box (a0 + c0) (a1 + c1) || inT2Box (b0 + c0) (b1 + c1) ||
           inT2Box (a0 + b0 + c0) (a1 + b1 + c1) then
          0
        else
          let dlo := GAP
          let dhi := min c1 ((C - a0 - b0 - c0 + 1) / 2)
          if dlo < dhi then
            let sym1 := if ia = ib ∧ ib = ic then 6 else if ia = ib ∨ ib = ic then 2 else 1
            let sym2 := if ia = ib ∧ ib = ic then 24 else if ib = ic then 6 else if ia = ib then 4 else 2
            let labc := mulV lab (logUbN c0 c1)
            let e0 := TH1 - (a0 + b0 + c0)
            let e1 := TH2 - (a1 + b1 + c1)
            if e0 < e1 then
              evalU6Split2 a0 a1 b0 b1 c0 c1 labc sym1 sym2 dlo (min dhi e0) +
              evalU6Split2 a0 a1 b0 b1 c0 c1 labc sym1 sym2 (max dlo e1) dhi
            else
              evalU6Split2 a0 a1 b0 b1 c0 c1 labc sym1 sym2 dlo dhi
          else 0) (ib + 1)
    else 0) (ia + 1)

def totalU6 : ℕ :=
  sumPow2 cellU6 3 0 + sumPow2 cellU6 3 8 + sumPow2 cellU6 3 16 +
  sumPow2 cellU6 3 24 + sumPow2 cellU6 3 32 + sumPow2 cellU6 3 40 +
  sumPow2 cellU6 3 48 + sumPow2 cellU6 3 56 + sumPow2 cellU6 3 64 +
  sumPow2 cellU6 3 72 + sumPow2 cellU6 3 80 + sumPow2 cellU6 3 88 +
  sumPow2 cellU6 3 96

/-! ### Certified Numeric Bounds (`by decide`) -/

lemma cert_U1 : totalU1 ≤ 29850000 := by decide

lemma cert_U2 : totalU2 ≤ 360480000 := by decide
lemma cert_U7 : totalU7 ≤ 222490000 := by decide
lemma cert_U8 : totalU8 ≤ 207560000 := by decide

lemma cert_U34_0 : sumPow2 cellU34 5 0 ≤ 21544000 := by decide
lemma cert_U34_1 : sumPow2 cellU34 5 32 ≤ 23591000 := by decide
lemma cert_U34_2 : sumPow2 cellU34 5 64 ≤ 21456000 := by decide
lemma cert_U34 : totalU34 ≤ 66591000 := by
  unfold totalU34
  have h0 := cert_U34_0; have h1 := cert_U34_1; have h2 := cert_U34_2; omega

lemma cert_U5_0 : sumPow2 cellU5 3 0 ≤ 2154000 := by decide
lemma cert_U5_1 : sumPow2 cellU5 3 8 ≤ 74000 := by decide
lemma cert_U5_2 : sumPow2 cellU5 3 16 ≤ 350000 := by decide
lemma cert_U5_3 : sumPow2 cellU5 3 24 ≤ 228000 := by decide
lemma cert_U5_4 : sumPow2 cellU5 3 32 ≤ 1987000 := by decide
lemma cert_U5_5 : sumPow2 cellU5 3 40 ≤ 7776000 := by decide
lemma cert_U5 : totalU5 ≤ 12569000 := by
  unfold totalU5
  have h0 := cert_U5_0; have h1 := cert_U5_1; have h2 := cert_U5_2
  have h3 := cert_U5_3; have h4 := cert_U5_4; have h5 := cert_U5_5; omega

lemma cert_U9 : totalU9 ≤ 721000 := by decide

end DropCert

end Maynard2019PrimesMissingDecimalDigit
