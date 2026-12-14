import Conjectures.Goldbach.Maynard2019PrimesMissingDecimalDigit.DecimalHarmanDropCertU6b

/-!
# Certified Safe U6 Bounds (`p1 = c1` guard for `sym2`) and Grand Total

Refines `evalU6Seg` so that the 4-variable symmetry divisor `sym2` is applied only when
`p1 = c1` (ensuring `r` and `s` lie in the same upper subinterval `(p0, c1]`), while
falling back to `sym1` when `p1 < c1`. The certified grand total increases by only
`+136252 / 10^9` to `≤ 997000000 / 10^9 < 0.997`.
-/

namespace Maynard2019PrimesMissingDecimalDigit

namespace DropCert

def evalU6SegSafe (a0 a1 b0 b1 c0 c1 labc sym1 sym2 p0 p1 : ℕ) : ℕ :=
  let (p0, p1) := trim1 p0 p1 (Z5 - (a0 + b0 + c0)) (Z6 - (a1 + b1 + c1))
  let (p0, p1) := trim1 p0 p1 (TH1 - (a0 + c0)) (TH2 - (a1 + c1))
  let (p0, p1) := trim1 p0 p1 (TH1 - (b0 + c0)) (TH2 - (b1 + c1))
  if p0 < p1 then
    if p1 ≤ c0 then
      cdiv (mulV labc (lastFacN p0 p1 (a0 + b0 + c0 + p0) (a1 + b1 + c1 + p1))) sym1
    else if c0 ≤ p0 then
      let remLo := max p0 (if a1 + b1 + c1 + p1 < C then C - a1 - b1 - c1 - p1 else 0)
      let om := if 2 * p1 ≤ remLo then WMAX else max (cdiv (p1 * C) remLo) WMAX
      let sf := if p1 = c1 then sym2 else sym1
      cdiv (mulV labc (cdiv (cdiv (logUbN p0 p1 * C) p0 * om) C)) sf
    else
      let lf1 := lastFacN p0 c0 (a0 + b0 + c0 + p0) (a1 + b1 + c1 + c0)
      let remLo := max c0 (if a1 + b1 + c1 + p1 < C then C - a1 - b1 - c1 - p1 else 0)
      let om := if 2 * p1 ≤ remLo then WMAX else max (cdiv (p1 * C) remLo) WMAX
      let lf2 := cdiv (cdiv (logUbN c0 p1 * C) c0 * om) C
      let sf := if p1 = c1 then sym2 else sym1
      cdiv (mulV labc lf1) sym1 + cdiv (mulV labc lf2) sf
  else 0

def evalU6Split2Safe (a0 a1 b0 b1 c0 c1 labc sym1 sym2 q0 q1 : ℕ) : ℕ :=
  if q0 < q1 then
    let f0 := TH1 - (a0 + b0)
    let f1 := TH2 - (a1 + b1)
    if f0 < f1 then
      evalU6SegSafe a0 a1 b0 b1 c0 c1 labc sym1 sym2 q0 (min q1 f0) +
      evalU6SegSafe a0 a1 b0 b1 c0 c1 labc sym1 sym2 (max q0 f1) q1
    else
      evalU6SegSafe a0 a1 b0 b1 c0 c1 labc sym1 sym2 q0 q1
  else 0

def cellU6Safe (ia : ℕ) : ℕ :=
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
              evalU6Split2Safe a0 a1 b0 b1 c0 c1 labc sym1 sym2 dlo (min dhi e0) +
              evalU6Split2Safe a0 a1 b0 b1 c0 c1 labc sym1 sym2 (max dlo e1) dhi
            else
              evalU6Split2Safe a0 a1 b0 b1 c0 c1 labc sym1 sym2 dlo dhi
          else 0) (ib + 1)
    else 0) (ia + 1)

def totalU6Safe : ℕ :=
  sumPow2 cellU6Safe 3 0 + sumPow2 cellU6Safe 3 8 + sumPow2 cellU6Safe 3 16 +
  sumPow2 cellU6Safe 3 24 + sumPow2 cellU6Safe 3 32 + sumPow2 cellU6Safe 3 40 +
  sumPow2 cellU6Safe 3 48 + sumPow2 cellU6Safe 3 56 + sumPow2 cellU6Safe 3 64 +
  sumPow2 cellU6Safe 3 72 + sumPow2 cellU6Safe 3 80 + sumPow2 cellU6Safe 3 88 +
  sumPow2 cellU6Safe 3 96

lemma cert_U6S_0 : sumPow2 cellU6Safe 3 0 ≤ 310000 := by decide
lemma cert_U6S_1 : sumPow2 cellU6Safe 3 8 ≤ 3205000 := by decide
lemma cert_U6S_2 : sumPow2 cellU6Safe 3 16 ≤ 9175000 := by decide
lemma cert_U6S_3 : sumPow2 cellU6Safe 3 24 ≤ 10625000 := by decide
lemma cert_U6S_4 : sumPow2 cellU6Safe 3 32 ≤ 8970000 := by decide
lemma cert_U6S_5 : sumPow2 cellU6Safe 3 40 ≤ 10780000 := by decide
lemma cert_U6S_6 : sumPow2 cellU6Safe 3 48 ≤ 9665000 := by decide
lemma cert_U6S_7 : sumPow2 cellU6Safe 3 56 ≤ 6750000 := by decide
lemma cert_U6S_8a : sumPow2 cellU6Safe 2 64 ≤ 2500000 := by decide
lemma cert_U6S_8b : sumPow2 cellU6Safe 2 68 ≤ 2370000 := by decide
lemma cert_U6S_9a : sumPow2 cellU6Safe 2 72 ≤ 3060000 := by decide
lemma cert_U6S_9b : sumPow2 cellU6Safe 2 76 ≤ 10140000 := by decide
lemma cert_U6S_10a : sumPow2 cellU6Safe 2 80 ≤ 5240000 := by decide
lemma cert_U6S_10b : sumPow2 cellU6Safe 2 84 ≤ 5310000 := by decide
lemma cert_U6S_11a : sumPow2 cellU6Safe 2 88 ≤ 4320000 := by decide
lemma cert_U6S_11b : sumPow2 cellU6Safe 2 92 ≤ 2750000 := by decide

lemma cellU6Safe_ge96_eq_sum96 {ia : ℕ} (hia : 96 ≤ ia) :
    cellU6Safe ia =
      sumNat (fun ib =>
        let a0 := u6Pt ia
        let a1 := u6Pt (ia + 1)
        let la := logUbN a0 a1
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
                  evalU6Split2Safe a0 a1 b0 b1 c0 c1 labc sym1 sym2 dlo (min dhi e0) +
                  evalU6Split2Safe a0 a1 b0 b1 c0 c1 labc sym1 sym2 (max dlo e1) dhi
                else
                  evalU6Split2Safe a0 a1 b0 b1 c0 c1 labc sym1 sym2 dlo dhi
              else 0) (ib + 1)
        else 0) 96 := by
  unfold cellU6Safe
  refine sumNat_split_96 _ (ia + 1) (by omega) fun k hk _ => ?_
  have h1 : 180000 ≤ u6Pt ia := u6Pt_ge_180000 hia
  have h2 : 180000 ≤ u6Pt k := u6Pt_ge_180000 hk
  have h3 : TH1 ≤ u6Pt ia + u6Pt k := by
    have h4 : 180100 ≤ u6Pt ia := by
      unfold u6Pt u6M1 u6M u6Mid TH1 GAP u6M2
      split_ifs <;> omega
    unfold TH1; omega
  simp [Nat.not_lt.mpr h3]

lemma cert_U6S_12 : sumPow2 cellU6Safe 3 96 ≤ 1530000 := by
  have h0 : sumPow2 cellU6Safe 3 96 =
      sumPow2 cellU6Safe 2 96 +
        ((cellU6Safe 100 + cellU6Safe 101) + (cellU6Safe 102 + cellU6Safe 103)) := by
    rw [sumPow2]
    have h1 : sumPow2 cellU6Safe 2 (96 + 2 ^ 2) =
        (cellU6Safe 100 + cellU6Safe 101) + (cellU6Safe 102 + cellU6Safe 103) := by
      have heq : 96 + 2 ^ 2 = 100 := rfl
      rw [heq, sumPow2, sumPow2, sumPow2, sumPow2, sumPow2, sumPow2, sumPow2]
      simp only [Nat.reducePow, Nat.reduceAdd]
    rw [h1]
  rw [h0, cellU6Safe_ge96_eq_sum96 (by omega : 96 ≤ 100),
    cellU6Safe_ge96_eq_sum96 (by omega : 96 ≤ 101),
    cellU6Safe_ge96_eq_sum96 (by omega : 96 ≤ 102),
    cellU6Safe_ge96_eq_sum96 (by omega : 96 ≤ 103)]
  decide

lemma cert_U6Safe : totalU6Safe ≤ 96700000 := by
  unfold totalU6Safe
  have h0 := cert_U6S_0; have h1 := cert_U6S_1; have h2 := cert_U6S_2; have h3 := cert_U6S_3
  have h4 := cert_U6S_4; have h5 := cert_U6S_5; have h6 := cert_U6S_6; have h7 := cert_U6S_7
  have h8a := cert_U6S_8a; have h8b := cert_U6S_8b
  have h9a := cert_U6S_9a; have h9b := cert_U6S_9b
  have h10a := cert_U6S_10a; have h10b := cert_U6S_10b
  have h11a := cert_U6S_11a; have h11b := cert_U6S_11b
  have h12 := cert_U6S_12
  have s8 : sumPow2 cellU6Safe 3 64 = sumPow2 cellU6Safe 2 64 + sumPow2 cellU6Safe 2 68 := by
    rw [sumPow2]; congr 2
  have s9 : sumPow2 cellU6Safe 3 72 = sumPow2 cellU6Safe 2 72 + sumPow2 cellU6Safe 2 76 := by
    rw [sumPow2]; congr 2
  have s10 : sumPow2 cellU6Safe 3 80 = sumPow2 cellU6Safe 2 80 + sumPow2 cellU6Safe 2 84 := by
    rw [sumPow2]; congr 2
  have s11 : sumPow2 cellU6Safe 3 88 = sumPow2 cellU6Safe 2 88 + sumPow2 cellU6Safe 2 92 := by
    rw [sumPow2]; congr 2
  omega

theorem cert_grand_total_safe :
    totalU1 + totalU2 + totalU7 + totalU8 + totalU34 + totalU5 + totalU9 + totalU6Safe ≤ 996961000 := by
  have h1 := cert_U1; have h2 := cert_U2; have h7 := cert_U7; have h8 := cert_U8
  have h34 := cert_U34; have h5 := cert_U5; have h9 := cert_U9; have h6 := cert_U6Safe
  omega

end DropCert

end Maynard2019PrimesMissingDecimalDigit
