import Conjectures.Goldbach.Maynard2019PrimesMissingDecimalDigit.DecimalHarmanDropCertU6a

/-!
# Certified U6 Bounds (Part B: indices 64..103) and Grand Total
-/

namespace Maynard2019PrimesMissingDecimalDigit

namespace DropCert

lemma cert_U6_8a : sumPow2 cellU6 2 64 ≤ 2500000 := by decide
lemma cert_U6_8b : sumPow2 cellU6 2 68 ≤ 2370000 := by decide
lemma cert_U6_9a : sumPow2 cellU6 2 72 ≤ 3060000 := by decide
lemma cert_U6_9b : sumPow2 cellU6 2 76 ≤ 10120000 := by decide
lemma cert_U6_10a : sumPow2 cellU6 2 80 ≤ 5230000 := by decide
lemma cert_U6_10b : sumPow2 cellU6 2 84 ≤ 5300000 := by decide
lemma cert_U6_11a : sumPow2 cellU6 2 88 ≤ 4320000 := by decide
lemma cert_U6_11b : sumPow2 cellU6 2 92 ≤ 2750000 := by decide
lemma sumNat_split_96 (f : ℕ → ℕ) (n : ℕ) (h : 96 ≤ n) (hz : ∀ k, 96 ≤ k → k < n → f k = 0) :
    sumNat f n = sumNat f 96 := by
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases hm : 96 ≤ m
    · rw [sumNat, hz m hm (by omega), add_zero, ih hm (fun k hk1 hk2 => hz k hk1 (by omega))]
    · have : m + 1 = 96 := by omega
      rw [this]

lemma u6Pt_ge_180000 {k : ℕ} (hk : 96 ≤ k) : 180000 ≤ u6Pt k := by
  unfold u6Pt u6M1 u6M u6Mid TH1 GAP u6M2
  split_ifs <;> omega

lemma cellU6_ge96_eq_sum96 {ia : ℕ} (hia : 96 ≤ ia) :
    cellU6 ia =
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
                  evalU6Split2 a0 a1 b0 b1 c0 c1 labc sym1 sym2 dlo (min dhi e0) +
                  evalU6Split2 a0 a1 b0 b1 c0 c1 labc sym1 sym2 (max dlo e1) dhi
                else
                  evalU6Split2 a0 a1 b0 b1 c0 c1 labc sym1 sym2 dlo dhi
              else 0) (ib + 1)
        else 0) 96 := by
  unfold cellU6
  refine sumNat_split_96 _ (ia + 1) (by omega) fun k hk _ => ?_
  have h1 : 180000 ≤ u6Pt ia := u6Pt_ge_180000 hia
  have h2 : 180000 ≤ u6Pt k := u6Pt_ge_180000 hk
  have h3 : TH1 ≤ u6Pt ia + u6Pt k := by
    have h4 : 180100 ≤ u6Pt ia := by
      unfold u6Pt u6M1 u6M u6Mid TH1 GAP u6M2
      split_ifs <;> omega
    unfold TH1; omega
  simp [Nat.not_lt.mpr h3]

lemma cert_U6_12 : sumPow2 cellU6 3 96 ≤ 1522000 := by
  have h0 : sumPow2 cellU6 3 96 =
      sumPow2 cellU6 2 96 + ((cellU6 100 + cellU6 101) + (cellU6 102 + cellU6 103)) := by
    rw [sumPow2]
    have h1 : sumPow2 cellU6 2 (96 + 2 ^ 2) =
        (cellU6 100 + cellU6 101) + (cellU6 102 + cellU6 103) := by
      have heq : 96 + 2 ^ 2 = 100 := rfl
      rw [heq, sumPow2, sumPow2, sumPow2, sumPow2, sumPow2, sumPow2, sumPow2]
      simp only [Nat.reducePow, Nat.reduceAdd]
    rw [h1]
  rw [h0, cellU6_ge96_eq_sum96 (by omega : 96 ≤ 100), cellU6_ge96_eq_sum96 (by omega : 96 ≤ 101),
    cellU6_ge96_eq_sum96 (by omega : 96 ≤ 102), cellU6_ge96_eq_sum96 (by omega : 96 ≤ 103)]
  decide

lemma cert_U6 : totalU6 ≤ 96588000 := by
  unfold totalU6
  have hA := cert_U6_partA
  have h8a := cert_U6_8a; have h8b := cert_U6_8b
  have h9a := cert_U6_9a; have h9b := cert_U6_9b
  have h10a := cert_U6_10a; have h10b := cert_U6_10b
  have h11a := cert_U6_11a; have h11b := cert_U6_11b
  have h12 := cert_U6_12
  have s8 : sumPow2 cellU6 3 64 = sumPow2 cellU6 2 64 + sumPow2 cellU6 2 68 := by rw [sumPow2]; congr 2
  have s9 : sumPow2 cellU6 3 72 = sumPow2 cellU6 2 72 + sumPow2 cellU6 2 76 := by rw [sumPow2]; congr 2
  have s10 : sumPow2 cellU6 3 80 = sumPow2 cellU6 2 80 + sumPow2 cellU6 2 84 := by rw [sumPow2]; congr 2
  have s11 : sumPow2 cellU6 3 88 = sumPow2 cellU6 2 88 + sumPow2 cellU6 2 92 := by rw [sumPow2]; congr 2
  omega

theorem cert_grand_total :
    totalU1 + totalU2 + totalU7 + totalU8 + totalU34 + totalU5 + totalU9 + totalU6 ≤ 996849000 := by
  have h1 := cert_U1; have h2 := cert_U2; have h7 := cert_U7; have h8 := cert_U8
  have h34 := cert_U34; have h5 := cert_U5; have h9 := cert_U9; have h6 := cert_U6
  omega

end DropCert

end Maynard2019PrimesMissingDecimalDigit
