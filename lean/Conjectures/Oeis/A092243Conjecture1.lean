import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Bitwise
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Int.Order.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- A092243, statement adapted by the platform from the Formal Conjectures
Authors (Apache-2.0), FormalConjectures/OEIS/92243.lean, conjecture1.
https://www.apache.org/licenses/LICENSE-2.0
https://github.com/google-deepmind/formal-conjectures/blob/3bc39c3ca064f803f3c959ece04039846e6b3b33/FormalConjectures/OEIS/92243.lean
https://oeis.org/A092243
Independent proof via bit-parallel Sieve of Eratosthenes, bit-parallel
prime-gap sign classification, and SWAR parallel popcount up to
p_261150 = 3666581. -/

open scoped BigOperators

namespace OeisA092243Conjecture1Proof

private def M : ℕ := 1833291

private def B21 : ℕ := 2097152

private lemma B21_eq : B21 = 2 ^ 21 := by rfl

private lemma M_le_B21 : M ≤ B21 := by decide

private def sh1 (n : ℕ) : ℕ := 1 <<< n

private lemma sh1_eq (n : ℕ) : sh1 n = 2 ^ n := by
  simp [sh1, Nat.shiftLeft_eq]

private lemma testBit_add_mul_two_pow (a b W j : ℕ) (ha : a < 2 ^ W) :
    (a + 2 ^ W * b).testBit j =
      if j < W then a.testBit j else b.testBit (j - W) := by
  simp only [Nat.testBit_eq_decide_div_mod_eq]
  split_ifs with hj
  · have hW : W = j + (W - j) := by omega
    have hdiv : (a + 2 ^ W * b) / 2 ^ j = a / 2 ^ j + 2 ^ (W - j) * b := by
      conv_lhs => rw [hW]
      rw [pow_add, mul_assoc, Nat.add_mul_div_left _ _ (Nat.two_pow_pos j)]
    rw [hdiv]
    have hpow : 2 ∣ 2 ^ (W - j) := dvd_pow_self 2 (by omega)
    rcases hpow with ⟨t, ht⟩
    rw [ht, mul_assoc, Nat.add_mul_mod_self_left]
  · have hj' : j = W + (j - W) := by omega
    conv_lhs => rw [hj']
    rw [pow_add, ← Nat.div_div_eq_div_mul,
      Nat.add_mul_div_left _ _ (Nat.two_pow_pos W), Nat.div_eq_of_lt ha, zero_add]

private lemma testBit_eq_false_of_ge_of_lt {x n j : ℕ} (hx : x < 2 ^ n) (hj : n ≤ j) :
    x.testBit j = false :=
  Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) hj))

private lemma lt_two_pow_of_testBit_false : ∀ n x,
    (∀ j, n ≤ j → x.testBit j = false) → x < 2 ^ n
  | 0, x, h => by
    have hx : x = 0 := Nat.eq_of_testBit_eq fun j => by
      rw [Nat.zero_testBit]; exact h j (Nat.zero_le j)
    omega
  | n + 1, x, h => by
    have hdiv : x / 2 < 2 ^ n := lt_two_pow_of_testBit_false n (x / 2) fun j hj => by
      have h1 := h (j + 1) (by omega)
      rwa [Nat.testBit_succ] at h1
    rw [pow_succ]; omega

/-! ### Part 1: Periodic bitmasks via exact division -/

private def repMask (p c : ℕ) : ℕ :=
  (sh1 (p * c) - 1) / (sh1 p - 1)

private lemma repMask_zero (p : ℕ) : repMask p 0 = 0 := by
  simp [repMask, sh1_eq]

private lemma repMask_mul (p c : ℕ) (hp : 1 ≤ p) :
    (2 ^ p - 1) * repMask p c = 2 ^ (p * c) - 1 := by
  induction c with
  | zero => simp [repMask_zero]
  | succ c ih =>
    have hpos : 0 < 2 ^ p - 1 := by
      have : 2 ≤ 2 ^ p := Nat.le_self_pow (by omega) 2
      omega
    have hpc1 : 1 ≤ 2 ^ (p * c) := Nat.one_le_pow _ _ (by omega)
    have hp1 : 1 ≤ 2 ^ p := Nat.one_le_pow _ _ (by omega)
    have h2 : 2 ^ p ≤ 2 ^ p * 2 ^ (p * c) := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
    have hstep : (2 ^ p - 1) * (1 + 2 ^ p * repMask p c) = 2 ^ (p * (c + 1)) - 1 := by
      rw [mul_add, mul_one, ← mul_assoc, mul_comm (2 ^ p - 1) (2 ^ p), mul_assoc, ih,
        Nat.mul_sub_left_distrib, mul_one, mul_add p c 1, mul_one, pow_add,
        mul_comm (2 ^ (p * c)) (2 ^ p)]
      omega
    have hdiv : repMask p (c + 1) = 1 + 2 ^ p * repMask p c := by
      rw [repMask, sh1_eq, sh1_eq, ← hstep, Nat.mul_div_cancel_left _ hpos]
    rw [hdiv, hstep]

private lemma repMask_succ (p c : ℕ) (hp : 1 ≤ p) :
    repMask p (c + 1) = 1 + 2 ^ p * repMask p c := by
  have hpos : 0 < 2 ^ p - 1 := by
    have : 2 ≤ 2 ^ p := Nat.le_self_pow (by omega) 2
    omega
  have h1 := repMask_mul p (c + 1) hp
  have h2 := repMask_mul p c hp
  have hp1 : 1 ≤ 2 ^ p := Nat.one_le_pow _ _ (by omega)
  have hpc1 : 1 ≤ 2 ^ (p * c) := Nat.one_le_pow _ _ (by omega)
  have hle : 2 ^ p ≤ 2 ^ p * 2 ^ (p * c) := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  apply Nat.eq_of_mul_eq_mul_left hpos
  rw [h1, mul_add (2 ^ p - 1) 1, mul_one, ← mul_assoc, mul_comm (2 ^ p - 1) (2 ^ p), mul_assoc, h2,
    Nat.mul_sub_left_distrib, mul_one, mul_add p c 1, mul_one, pow_add,
    mul_comm (2 ^ (p * c)) (2 ^ p)]
  omega

private lemma testBit_repMask (p c j : ℕ) (hp : 1 ≤ p) :
    (repMask p c).testBit j = decide (j < p * c ∧ j % p = 0) := by
  induction c generalizing j with
  | zero => simp [repMask_zero]
  | succ c ih =>
    rw [repMask_succ p c hp]
    have h1lt : 1 < 2 ^ p := by
      have : 2 ≤ 2 ^ p := Nat.le_self_pow (by omega) 2
      omega
    rw [testBit_add_mul_two_pow 1 (repMask p c) p j h1lt]
    split_ifs with hj
    · have h1bit : (1 : ℕ).testBit j = decide (0 = j) := by
        simpa using (Nat.testBit_two_pow (n := 0) (m := j))
      rw [h1bit]
      by_cases hj0 : j = 0
      · subst hj0
        have hpos : 0 < p * (c + 1) := Nat.mul_pos (by omega) (by omega)
        simp [hpos]
      · have hmod : j % p ≠ 0 := by
          rw [Nat.mod_eq_of_lt hj]
          exact hj0
        have hne : 0 ≠ j := fun h => hj0 h.symm
        simp [hne, hmod]
    · rw [ih (j - p)]
      have hlt_iff : j - p < p * c ↔ j < p * (c + 1) := by
        rw [mul_add, mul_one]; omega
      have hmod_iff : (j - p) % p = 0 ↔ j % p = 0 := by
        have hsub : j = (j - p) + p := by omega
        conv_rhs => rw [hsub, Nat.add_mod_right]
      simp [hlt_iff, hmod_iff]

/-! ### Part 2: Sieve of Eratosthenes bitmask for odd numbers <= 3666581 -/

private def multMask (p : ℕ) : ℕ :=
  let k0 := (3 * p - 1) / 2
  let count := (M - 1 - k0) / p + 1
  repMask p count <<< k0

private lemma testBit_multMask {p k : ℕ} (hp3 : 3 ≤ p) (hpodd : p % 2 = 1)
    (hk0 : (3 * p - 1) / 2 < M) :
    (multMask p).testBit k = true ↔
      k < M ∧ p ∣ (2 * k + 1) ∧ 3 * p ≤ 2 * k + 1 := by
  unfold multMask
  dsimp only
  set k0 := (3 * p - 1) / 2
  set count := (M - 1 - k0) / p + 1
  have hk0_eq : 2 * k0 + 1 = 3 * p := by omega
  have htop : k0 + p * (count - 1) ≤ M - 1 := by
    have hq : count - 1 = (M - 1 - k0) / p := Nat.add_sub_cancel _ 1
    rw [hq]
    have hmul : p * ((M - 1 - k0) / p) ≤ M - 1 - k0 := Nat.mul_div_le (M - 1 - k0) p
    omega
  have htop2 : M - 1 < k0 + p * count := by
    have hlt : M - 1 - k0 < p * ((M - 1 - k0) / p + 1) :=
      Nat.lt_mul_div_succ (M - 1 - k0) (by omega : 0 < p)
    dsimp [count]
    omega
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
    testBit_repMask p count (k - k0) (by omega), decide_eq_true_eq]
  constructor
  · rintro ⟨hge, hlt, hmod⟩
    have hdvd_diff : p ∣ (k - k0) := Nat.dvd_of_mod_eq_zero hmod
    have h2k : 2 * k + 1 = 3 * p + 2 * (k - k0) := by omega
    have hdvd : p ∣ (2 * k + 1) := by
      rw [h2k]
      exact Nat.dvd_add (dvd_mul_left p 3) (dvd_mul_of_dvd_right hdvd_diff 2)
    have hkle : k < M := by
      have hdiv_lt : (k - k0) / p < count :=
        (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [mul_comm]; exact hlt)
      have hdiv_le : (k - k0) / p ≤ count - 1 := by omega
      have hkeq : k - k0 = p * ((k - k0) / p) := by
        have := Nat.div_add_mod (k - k0) p
        omega
      have : k - k0 ≤ p * (count - 1) := by
        rw [hkeq]; exact Nat.mul_le_mul_left p hdiv_le
      omega
    exact ⟨hkle, hdvd, by omega⟩
  · rintro ⟨hklM, hdvd, hge3p⟩
    have hge : k0 ≤ k := by omega
    have hlt : k - k0 < p * count := by omega
    have h2diff : p ∣ 2 * (k - k0) := by
      have h2k : 2 * k + 1 = 3 * p + 2 * (k - k0) := by omega
      rw [h2k] at hdvd
      exact (Nat.dvd_add_right (dvd_mul_left p 3)).mp hdvd
    have hcop : Nat.Coprime p 2 := by
      rw [Nat.coprime_comm]
      exact Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
    have hdiff : p ∣ (k - k0) := hcop.dvd_of_dvd_mul_left h2diff
    exact ⟨hge, hlt, Nat.mod_eq_zero_of_dvd hdiff⟩

private inductive PrimeTree where
  | leaf : ℕ → PrimeTree
  | node : ℕ → PrimeTree → PrimeTree → PrimeTree

private def PrimeTree.orMask : PrimeTree → ℕ
  | .leaf p => multMask p
  | .node _ l r => l.orMask ||| r.orMask

private def PrimeTree.contains (x : ℕ) : PrimeTree → Prop
  | .leaf p => x = p
  | .node _ l r => l.contains x ∨ r.contains x

private def PrimeTree.mem (x : ℕ) : PrimeTree → Bool
  | .leaf p => x == p
  | .node pivot l r => if x < pivot then l.mem x else r.mem x

private def PrimeTree.allValid : PrimeTree → Bool
  | .leaf p => decide (3 ≤ p ∧ p % 2 = 1 ∧ (3 * p - 1) / 2 < M)
  | .node _ l r => l.allValid && r.allValid

private lemma PrimeTree.contains_of_mem {t : PrimeTree} {x : ℕ} (h : t.mem x = true) :
    t.contains x := by
  induction t with
  | leaf p =>
    simp only [PrimeTree.mem, beq_iff_eq] at h
    exact h
  | node pivot l r ihl ihr =>
    simp only [PrimeTree.mem] at h
    split_ifs at h
    · exact Or.inl (ihl h)
    · exact Or.inr (ihr h)

private lemma PrimeTree.testBit_orMask (t : PrimeTree) (k : ℕ) :
    t.orMask.testBit k = true ↔ ∃ p, t.contains p ∧ (multMask p).testBit k = true := by
  induction t with
  | leaf p =>
    simp [PrimeTree.orMask, PrimeTree.contains]
  | node _ l r ihl ihr =>
    simp only [PrimeTree.orMask, PrimeTree.contains, Nat.testBit_lor, Bool.or_eq_true, ihl, ihr]
    constructor
    · rintro (⟨p, hp, hk⟩ | ⟨p, hp, hk⟩)
      · exact ⟨p, Or.inl hp, hk⟩
      · exact ⟨p, Or.inr hp, hk⟩
    · rintro ⟨p, (hp | hp), hk⟩
      · exact Or.inl ⟨p, hp, hk⟩
      · exact Or.inr ⟨p, hp, hk⟩

private lemma PrimeTree.valid_of_contains {t : PrimeTree} (hv : t.allValid = true) {p : ℕ}
    (hm : t.contains p) : 3 ≤ p ∧ p % 2 = 1 ∧ (3 * p - 1) / 2 < M := by
  induction t with
  | leaf q =>
    simp only [PrimeTree.allValid, decide_eq_true_eq] at hv
    simp only [PrimeTree.contains] at hm
    subst hm
    exact hv
  | node _ l r ihl ihr =>
    simp only [PrimeTree.allValid, Bool.and_eq_true] at hv
    simp only [PrimeTree.contains] at hm
    rcases hm with hm | hm
    · exact ihl hv.1 hm
    · exact ihr hv.2 hm

private def oddPrimeTree : PrimeTree :=
  (.node 857 (.node 379 (.node 163 (.node 71 (.node 31 (.node 13 (.node 7 (.node 5 (.leaf 3)
  (.leaf 5)) (.node 11 (.leaf 7) (.leaf 11))) (.node 19 (.node 17 (.leaf 13) (.leaf 17)) (.node
  23 (.leaf 19) (.node 29 (.leaf 23) (.leaf 29))))) (.node 47 (.node 41 (.node 37 (.leaf 31)
  (.leaf 37)) (.node 43 (.leaf 41) (.leaf 43))) (.node 59 (.node 53 (.leaf 47) (.leaf 53))
  (.node 61 (.leaf 59) (.node 67 (.leaf 61) (.leaf 67)))))) (.node 109 (.node 89 (.node 79
  (.node 73 (.leaf 71) (.leaf 73)) (.node 83 (.leaf 79) (.leaf 83))) (.node 101 (.node 97
  (.leaf 89) (.leaf 97)) (.node 103 (.leaf 101) (.node 107 (.leaf 103) (.leaf 107))))) (.node
  137 (.node 127 (.node 113 (.leaf 109) (.leaf 113)) (.node 131 (.leaf 127) (.leaf 131)))
  (.node 149 (.node 139 (.leaf 137) (.leaf 139)) (.node 151 (.leaf 149) (.node 157 (.leaf 151)
  (.leaf 157))))))) (.node 263 (.node 211 (.node 181 (.node 173 (.node 167 (.leaf 163) (.leaf
  167)) (.node 179 (.leaf 173) (.leaf 179))) (.node 193 (.node 191 (.leaf 181) (.leaf 191))
  (.node 197 (.leaf 193) (.node 199 (.leaf 197) (.leaf 199))))) (.node 233 (.node 227 (.node
  223 (.leaf 211) (.leaf 223)) (.node 229 (.leaf 227) (.leaf 229))) (.node 241 (.node 239
  (.leaf 233) (.leaf 239)) (.node 251 (.leaf 241) (.node 257 (.leaf 251) (.leaf 257))))))
  (.node 313 (.node 281 (.node 271 (.node 269 (.leaf 263) (.leaf 269)) (.node 277 (.leaf 271)
  (.leaf 277))) (.node 293 (.node 283 (.leaf 281) (.leaf 283)) (.node 307 (.leaf 293) (.node
  311 (.leaf 307) (.leaf 311))))) (.node 349 (.node 331 (.node 317 (.leaf 313) (.leaf 317))
  (.node 337 (.leaf 331) (.node 347 (.leaf 337) (.leaf 347)))) (.node 359 (.node 353 (.leaf
  349) (.leaf 353)) (.node 367 (.leaf 359) (.node 373 (.leaf 367) (.leaf 373)))))))) (.node 607
  (.node 487 (.node 433 (.node 401 (.node 389 (.node 383 (.leaf 379) (.leaf 383)) (.node 397
  (.leaf 389) (.leaf 397))) (.node 419 (.node 409 (.leaf 401) (.leaf 409)) (.node 421 (.leaf
  419) (.node 431 (.leaf 421) (.leaf 431))))) (.node 457 (.node 443 (.node 439 (.leaf 433)
  (.leaf 439)) (.node 449 (.leaf 443) (.leaf 449))) (.node 463 (.node 461 (.leaf 457) (.leaf
  461)) (.node 467 (.leaf 463) (.node 479 (.leaf 467) (.leaf 479)))))) (.node 557 (.node 509
  (.node 499 (.node 491 (.leaf 487) (.leaf 491)) (.node 503 (.leaf 499) (.leaf 503))) (.node
  523 (.node 521 (.leaf 509) (.leaf 521)) (.node 541 (.leaf 523) (.node 547 (.leaf 541) (.leaf
  547))))) (.node 577 (.node 569 (.node 563 (.leaf 557) (.leaf 563)) (.node 571 (.leaf 569)
  (.leaf 571))) (.node 593 (.node 587 (.leaf 577) (.leaf 587)) (.node 599 (.leaf 593) (.node
  601 (.leaf 599) (.leaf 601))))))) (.node 727 (.node 659 (.node 631 (.node 617 (.node 613
  (.leaf 607) (.leaf 613)) (.node 619 (.leaf 617) (.leaf 619))) (.node 643 (.node 641 (.leaf
  631) (.leaf 641)) (.node 647 (.leaf 643) (.node 653 (.leaf 647) (.leaf 653))))) (.node 683
  (.node 673 (.node 661 (.leaf 659) (.leaf 661)) (.node 677 (.leaf 673) (.leaf 677))) (.node
  701 (.node 691 (.leaf 683) (.leaf 691)) (.node 709 (.leaf 701) (.node 719 (.leaf 709) (.leaf
  719)))))) (.node 787 (.node 751 (.node 739 (.node 733 (.leaf 727) (.leaf 733)) (.node 743
  (.leaf 739) (.leaf 743))) (.node 761 (.node 757 (.leaf 751) (.leaf 757)) (.node 769 (.leaf
  761) (.node 773 (.leaf 769) (.leaf 773))))) (.node 823 (.node 809 (.node 797 (.leaf 787)
  (.leaf 797)) (.node 811 (.leaf 809) (.node 821 (.leaf 811) (.leaf 821)))) (.node 829 (.node
  827 (.leaf 823) (.leaf 827)) (.node 839 (.leaf 829) (.node 853 (.leaf 839) (.leaf
  853))))))))) (.node 1381 (.node 1097 (.node 983 (.node 919 (.node 881 (.node 863 (.node 859
  (.leaf 857) (.leaf 859)) (.node 877 (.leaf 863) (.leaf 877))) (.node 887 (.node 883 (.leaf
  881) (.leaf 883)) (.node 907 (.leaf 887) (.node 911 (.leaf 907) (.leaf 911))))) (.node 947
  (.node 937 (.node 929 (.leaf 919) (.leaf 929)) (.node 941 (.leaf 937) (.leaf 941))) (.node
  967 (.node 953 (.leaf 947) (.leaf 953)) (.node 971 (.leaf 967) (.node 977 (.leaf 971) (.leaf
  977)))))) (.node 1039 (.node 1013 (.node 997 (.node 991 (.leaf 983) (.leaf 991)) (.node 1009
  (.leaf 997) (.leaf 1009))) (.node 1021 (.node 1019 (.leaf 1013) (.leaf 1019)) (.node 1031
  (.leaf 1021) (.node 1033 (.leaf 1031) (.leaf 1033))))) (.node 1063 (.node 1051 (.node 1049
  (.leaf 1039) (.leaf 1049)) (.node 1061 (.leaf 1051) (.leaf 1061))) (.node 1087 (.node 1069
  (.leaf 1063) (.leaf 1069)) (.node 1091 (.leaf 1087) (.node 1093 (.leaf 1091) (.leaf
  1093))))))) (.node 1231 (.node 1171 (.node 1123 (.node 1109 (.node 1103 (.leaf 1097) (.leaf
  1103)) (.node 1117 (.leaf 1109) (.leaf 1117))) (.node 1151 (.node 1129 (.leaf 1123) (.leaf
  1129)) (.node 1153 (.leaf 1151) (.node 1163 (.leaf 1153) (.leaf 1163))))) (.node 1201 (.node
  1187 (.node 1181 (.leaf 1171) (.leaf 1181)) (.node 1193 (.leaf 1187) (.leaf 1193))) (.node
  1217 (.node 1213 (.leaf 1201) (.leaf 1213)) (.node 1223 (.leaf 1217) (.node 1229 (.leaf 1223)
  (.leaf 1229)))))) (.node 1297 (.node 1277 (.node 1249 (.node 1237 (.leaf 1231) (.leaf 1237))
  (.node 1259 (.leaf 1249) (.leaf 1259))) (.node 1283 (.node 1279 (.leaf 1277) (.leaf 1279))
  (.node 1289 (.leaf 1283) (.node 1291 (.leaf 1289) (.leaf 1291))))) (.node 1321 (.node 1303
  (.node 1301 (.leaf 1297) (.leaf 1301)) (.node 1307 (.leaf 1303) (.node 1319 (.leaf 1307)
  (.leaf 1319)))) (.node 1361 (.node 1327 (.leaf 1321) (.leaf 1327)) (.node 1367 (.leaf 1361)
  (.node 1373 (.leaf 1367) (.leaf 1373)))))))) (.node 1621 (.node 1499 (.node 1451 (.node 1427
  (.node 1409 (.node 1399 (.leaf 1381) (.leaf 1399)) (.node 1423 (.leaf 1409) (.leaf 1423)))
  (.node 1433 (.node 1429 (.leaf 1427) (.leaf 1429)) (.node 1439 (.leaf 1433) (.node 1447
  (.leaf 1439) (.leaf 1447))))) (.node 1481 (.node 1459 (.node 1453 (.leaf 1451) (.leaf 1453))
  (.node 1471 (.leaf 1459) (.leaf 1471))) (.node 1487 (.node 1483 (.leaf 1481) (.leaf 1483))
  (.node 1489 (.leaf 1487) (.node 1493 (.leaf 1489) (.leaf 1493)))))) (.node 1571 (.node 1543
  (.node 1523 (.node 1511 (.leaf 1499) (.leaf 1511)) (.node 1531 (.leaf 1523) (.leaf 1531)))
  (.node 1553 (.node 1549 (.leaf 1543) (.leaf 1549)) (.node 1559 (.leaf 1553) (.node 1567
  (.leaf 1559) (.leaf 1567))))) (.node 1601 (.node 1583 (.node 1579 (.leaf 1571) (.leaf 1579))
  (.node 1597 (.leaf 1583) (.leaf 1597))) (.node 1609 (.node 1607 (.leaf 1601) (.leaf 1607))
  (.node 1613 (.leaf 1609) (.node 1619 (.leaf 1613) (.leaf 1619))))))) (.node 1777 (.node 1699
  (.node 1663 (.node 1637 (.node 1627 (.leaf 1621) (.leaf 1627)) (.node 1657 (.leaf 1637)
  (.leaf 1657))) (.node 1669 (.node 1667 (.leaf 1663) (.leaf 1667)) (.node 1693 (.leaf 1669)
  (.node 1697 (.leaf 1693) (.leaf 1697))))) (.node 1733 (.node 1721 (.node 1709 (.leaf 1699)
  (.leaf 1709)) (.node 1723 (.leaf 1721) (.leaf 1723))) (.node 1747 (.node 1741 (.leaf 1733)
  (.leaf 1741)) (.node 1753 (.leaf 1747) (.node 1759 (.leaf 1753) (.leaf 1759)))))) (.node 1861
  (.node 1801 (.node 1787 (.node 1783 (.leaf 1777) (.leaf 1783)) (.node 1789 (.leaf 1787)
  (.leaf 1789))) (.node 1823 (.node 1811 (.leaf 1801) (.leaf 1811)) (.node 1831 (.leaf 1823)
  (.node 1847 (.leaf 1831) (.leaf 1847))))) (.node 1879 (.node 1871 (.node 1867 (.leaf 1861)
  (.leaf 1867)) (.node 1873 (.leaf 1871) (.node 1877 (.leaf 1873) (.leaf 1877)))) (.node 1901
  (.node 1889 (.leaf 1879) (.leaf 1889)) (.node 1907 (.leaf 1901) (.node 1913 (.leaf 1907)
  (.leaf 1913))))))))))

private def hasSmallDiv (n : ℕ) : ℕ → Bool
  | 0 => false
  | k + 1 =>
    let d := 2 * k + 3
    (decide (d < n) && n % d == 0) || hasSmallDiv n k

private lemma exists_dvd_of_hasSmallDiv {n m : ℕ} (h : hasSmallDiv n m = true) :
    ∃ d, 3 ≤ d ∧ d < n ∧ d ∣ n := by
  induction m with
  | zero => simp [hasSmallDiv] at h
  | succ k ih =>
    simp only [hasSmallDiv, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      beq_iff_eq] at h
    rcases h with ⟨hlt, hmod⟩ | hrest
    · exact ⟨2 * k + 3, by omega, hlt, Nat.dvd_of_mod_eq_zero hmod⟩
    · exact ih hrest

private def checkSmallPrimesAux : ℕ → ℕ → Bool
  | 0, k =>
    let n := 2 * k + 3
    if n < 1915 then oddPrimeTree.mem n || hasSmallDiv n 21 else true
  | depth + 1, k =>
    let half := 1 <<< depth
    checkSmallPrimesAux depth k && checkSmallPrimesAux depth (k + half)

private def checkSmallPrimes : Bool := checkSmallPrimesAux 10 0

private lemma checkSmallPrimesAux_sound : ∀ depth k,
    checkSmallPrimesAux depth k = true →
    ∀ j, k ≤ j → j < k + 2 ^ depth →
      let n := 2 * j + 3
      n < 1915 → oddPrimeTree.mem n = true ∨ hasSmallDiv n 21 = true
  | 0, k, h, j, hkj, hjk, hlt => by
    have heq : j = k := by omega
    subst heq
    simp only [checkSmallPrimesAux, hlt, ↓reduceIte, Bool.or_eq_true] at h
    exact h
  | depth + 1, k, h, j, hkj, hjk, hlt => by
    simp only [checkSmallPrimesAux, Bool.and_eq_true, Nat.shiftLeft_eq, one_mul] at h
    have hpow : 2 ^ (depth + 1) = 2 ^ depth + 2 ^ depth := by
      rw [pow_succ, mul_two]
    by_cases hmid : j < k + 2 ^ depth
    · exact checkSmallPrimesAux_sound depth k h.1 j hkj hmid hlt
    · exact checkSmallPrimesAux_sound depth (k + 2 ^ depth) h.2 j (by omega) (by omega) hlt

private lemma contains_oddPrimeTree_of_prime (hc : checkSmallPrimes = true)
    {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hp1915 : p < 1915) :
    oddPrimeTree.contains p := by
  have hpodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | hodd
    · omega
    · exact hodd
  set j := (p - 3) / 2
  have hp_eq : 2 * j + 3 = p := by omega
  have hj_lt : j < 0 + 2 ^ 10 := by omega
  have hdisj := checkSmallPrimesAux_sound 10 0 hc j (by omega) hj_lt (by omega)
  rw [hp_eq] at hdisj
  rcases hdisj with hmem | hdiv
  · exact PrimeTree.contains_of_mem hmem
  · rcases exists_dvd_of_hasSmallDiv hdiv with ⟨d, hd3, hdlt, hddvd⟩
    rcases hp.eq_one_or_self_of_dvd d hddvd with rfl | rfl <;> omega

private def compositeMask : ℕ := 1 ||| oddPrimeTree.orMask

private def primeMask : ℕ := (sh1 M - 1) ^^^ compositeMask

private lemma bool_eq_true_of_ne_false {b : Bool} (h : b ≠ false) : b = true := by
  cases b with
  | false => exact absurd rfl h
  | true => rfl

private lemma compositeMask_testBit_false_of_ge (hv : oddPrimeTree.allValid = true)
    (k : ℕ) (hk : M ≤ k) : compositeMask.testBit k = false := by
  by_contra h
  have ht := bool_eq_true_of_ne_false h
  simp only [compositeMask, Nat.testBit_lor, Bool.or_eq_true] at ht
  rcases ht with h1 | htree
  · have h1bit : (1 : ℕ).testBit k = decide (0 = k) := by
      simpa using (Nat.testBit_two_pow (n := 0) (m := k))
    rw [h1bit, decide_eq_true_eq] at h1
    dsimp [M] at hk
    omega
  · rw [PrimeTree.testBit_orMask] at htree
    rcases htree with ⟨p, hpm, hpk⟩
    have ⟨hp3, hpodd, hk0⟩ := PrimeTree.valid_of_contains hv hpm
    rw [testBit_multMask hp3 hpodd hk0] at hpk
    omega

private lemma primeMask_testBit_iff (hv : oddPrimeTree.allValid = true)
    (hc : checkSmallPrimes = true) (k : ℕ) :
    primeMask.testBit k = true ↔ k < M ∧ Nat.Prime (2 * k + 1) := by
  unfold primeMask
  rw [sh1_eq, Nat.testBit_xor, Nat.testBit_two_pow_sub_one]
  by_cases hk : k < M
  · simp only [hk, decide_true, Bool.true_xor, Bool.not_eq_true', true_and]
    constructor
    · intro hcf
      by_contra hnp
      have hct : compositeMask.testBit k = true := by
        by_cases hk0 : k = 0
        · subst hk0
          simp [compositeMask]
        · have hge3 : 3 ≤ 2 * k + 1 := by omega
          set n := 2 * k + 1
          set p := n.minFac
          have hp : p.Prime := Nat.minFac_prime (by omega)
          have hpdvd : p ∣ n := Nat.minFac_dvd n
          have hpsq : p * p ≤ n := by
            simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
          have hpodd : p % 2 = 1 := by
            rcases hp.eq_two_or_odd with h2 | hodd
            · exfalso
              have h2dvd : 2 ∣ n := by rw [← h2]; exact hpdvd
              omega
            · exact hodd
          have hp3 : 3 ≤ p := by
            have := hp.two_le
            omega
          have hp1915 : p < 1915 := by
            have hnle : n ≤ 2 * M - 1 := by omega
            dsimp [M] at hnle
            by_contra hge
            have : 1915 * 1915 ≤ p * p := Nat.mul_le_mul (by omega) (by omega)
            omega
          have hpmem : oddPrimeTree.contains p :=
            contains_oddPrimeTree_of_prime hc hp hp3 hp1915
          have ⟨_, _, hk0'⟩ := PrimeTree.valid_of_contains hv hpmem
          have h3p : 3 * p ≤ n := by nlinarith only [hp3, hpsq]
          have hmk : (multMask p).testBit k = true :=
            (testBit_multMask hp3 hpodd hk0').mpr ⟨hk, hpdvd, h3p⟩
          simp only [compositeMask, Nat.testBit_lor, Bool.or_eq_true]
          exact Or.inr ((PrimeTree.testBit_orMask oddPrimeTree k).mpr ⟨p, hpmem, hmk⟩)
      rw [hcf] at hct
      exact Bool.false_ne_true hct
    · intro hpr
      by_contra hct
      have hct' : compositeMask.testBit k = true := by
        cases hbit : compositeMask.testBit k <;> simp_all
      simp only [compositeMask, Nat.testBit_lor, Bool.or_eq_true] at hct'
      rcases hct' with h1 | htree
      · have h1bit : (1 : ℕ).testBit k = decide (0 = k) := by
          simpa using (Nat.testBit_two_pow (n := 0) (m := k))
        rw [h1bit, decide_eq_true_eq] at h1
        subst h1
        exact Nat.not_prime_one hpr
      · rw [PrimeTree.testBit_orMask] at htree
        rcases htree with ⟨p, hpm, hpk⟩
        have ⟨hp3, hpodd, hk0'⟩ := PrimeTree.valid_of_contains hv hpm
        rw [testBit_multMask hp3 hpodd hk0'] at hpk
        rcases hpk with ⟨_, hpdvd, h3p⟩
        rcases hpr.eq_one_or_self_of_dvd p hpdvd with rfl | heq <;> omega
  · have hcf := compositeMask_testBit_false_of_ge hv k (by omega)
    simp [hk, hcf]

/-! ### Part 3: Bit-parallel prime-gap sign classification -/

private def interiorPrimes : ℕ :=
  (primeMask ^^^ sh1 1) ^^^ sh1 (M - 1)

private def gapLoop (P : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ × ℕ × ℕ × ℕ)
  | 0, active, pos, neg, d => (active, pos, neg, d)
  | fuel + 1, active, pos, neg, d =>
    if active == 0 then (0, pos, neg, d)
    else
      let hitL := active &&& (P <<< d)
      let hitR := active &&& (P >>> d)
      let both := hitL &&& hitR
      let pos1 := pos ||| (hitL ^^^ both)
      let neg1 := neg ||| (hitR ^^^ both)
      let active1 := active ^^^ (hitL ||| hitR)
      if pos1 == 0 && neg1 == 0 then gapLoop P fuel active1 0 0 (d + 1)
      else gapLoop P fuel active1 pos1 neg1 (d + 1)

private def gapRes : ℕ × ℕ × ℕ × ℕ :=
  gapLoop primeMask 100 interiorPrimes 0 0 1

private def noNear (P j d : ℕ) : Prop :=
  ∀ δ, 1 ≤ δ → δ < d → P.testBit (j - δ) = false ∧ P.testBit (j + δ) = false

private def isPosLt (P intP j D : ℕ) : Prop :=
  intP.testBit j = true ∧
    ∃ d, 1 ≤ d ∧ d < D ∧ d ≤ j ∧ noNear P j d ∧
      P.testBit (j - d) = true ∧ P.testBit (j + d) = false

private def isNegLt (P intP j D : ℕ) : Prop :=
  intP.testBit j = true ∧
    ∃ d, 1 ≤ d ∧ d < D ∧ d ≤ j ∧ noNear P j d ∧
      P.testBit (j - d) = false ∧ P.testBit (j + d) = true

private lemma interiorPrimes_testBit_iff (h1 : primeMask.testBit 1 = true)
    (hM : primeMask.testBit (M - 1) = true)
    (hv : oddPrimeTree.allValid = true) (hc : checkSmallPrimes = true) (j : ℕ) :
    interiorPrimes.testBit j = true ↔ 1 < j ∧ j < M - 1 ∧ primeMask.testBit j = true := by
  unfold interiorPrimes
  rw [Nat.testBit_xor, Nat.testBit_xor, sh1_eq, sh1_eq, Nat.testBit_two_pow, Nat.testBit_two_pow]
  have hM1 : 1 < M - 1 := by dsimp [M]; omega
  by_cases hj1 : 1 = j
  · subst hj1; simp [h1, show M - 1 ≠ 1 by omega]
  · by_cases hjM : M - 1 = j
    · subst hjM; simp [hM, show 1 ≠ M - 1 by omega]
    · simp only [hj1, hjM, decide_false, Bool.xor_false]
      constructor
      · intro hpj
        have ⟨hjlt, hpr⟩ := (primeMask_testBit_iff hv hc j).mp hpj
        have hj0 : j ≠ 0 := by
          intro h0; subst h0; exact Nat.not_prime_one hpr
        exact ⟨by omega, by omega, hpj⟩
      · rintro ⟨_, _, hpj⟩; exact hpj

private lemma gapLoop_inv (P intP : ℕ)
    (hP1 : P.testBit 1 = true)
    (hint2 : ∀ j, intP.testBit j = true → 2 ≤ j) :
    ∀ fuel active pos neg d,
      1 ≤ d →
      (∀ j, active.testBit j = true ↔ intP.testBit j = true ∧ noNear P j d) →
      (∀ j, pos.testBit j = true ↔ isPosLt P intP j d) →
      (∀ j, neg.testBit j = true ↔ isNegLt P intP j d) →
      let r := gapLoop P fuel active pos neg d
      1 ≤ r.2.2.2 ∧
      (∀ j, r.1.testBit j = true ↔ intP.testBit j = true ∧ noNear P j r.2.2.2) ∧
      (∀ j, r.2.1.testBit j = true ↔ isPosLt P intP j r.2.2.2) ∧
      (∀ j, r.2.2.1.testBit j = true ↔ isNegLt P intP j r.2.2.2)
  | 0, active, pos, neg, d, hd, ha, hp, hn => ⟨hd, ha, hp, hn⟩
  | fuel + 1, active, pos, neg, d, hd, ha, hp, hn => by
    by_cases hact0 : (active == 0) = true
    · have hact : active = 0 := beq_iff_eq.mp hact0
      subst hact
      have h0 : gapLoop P (fuel + 1) 0 pos neg d = (0, pos, neg, d) := by simp [gapLoop]
      dsimp only
      rw [h0]
      exact ⟨hd, ha, hp, hn⟩
    · set hitL := active &&& (P <<< d)
      set hitR := active &&& (P >>> d)
      set both := hitL &&& hitR
      set pos1 := pos ||| (hitL ^^^ both)
      set neg1 := neg ||| (hitR ^^^ both)
      set active1 := active ^^^ (hitL ||| hitR)
      have hstep : gapLoop P (fuel + 1) active pos neg d =
          gapLoop P fuel active1 pos1 neg1 (d + 1) := by
        conv_lhs => unfold gapLoop
        rw [ite_eq_right hact0]
        by_cases hz : (pos1 == 0 && neg1 == 0) = true
        · have hz' : pos1 = 0 ∧ neg1 = 0 := by
            simpa only [Bool.and_eq_true, beq_iff_eq] using hz
          change (if (pos1 == 0 && neg1 == 0) = true then gapLoop P fuel active1 0 0 (d + 1)
            else gapLoop P fuel active1 pos1 neg1 (d + 1)) = gapLoop P fuel active1 pos1 neg1 (d + 1)
          rw [ite_eq_left hz, hz'.1, hz'.2]
        · change (if (pos1 == 0 && neg1 == 0) = true then gapLoop P fuel active1 0 0 (d + 1)
            else gapLoop P fuel active1 pos1 neg1 (d + 1)) = gapLoop P fuel active1 pos1 neg1 (d + 1)
          rw [ite_eq_right hz]
      dsimp only
      rw [hstep]
      have hd_le : ∀ j, active.testBit j = true → d ≤ j := by
        intro j haj
        rcases (ha j).mp haj with ⟨hintj, hnn⟩
        have hj2 := hint2 j hintj
        by_contra hgt
        have h1 : 1 ≤ j - 1 := by omega
        have h2 : j - 1 < d := by omega
        have hfalse := (hnn (j - 1) h1 h2).1
        have hsub : j - (j - 1) = 1 := by omega
        rw [hsub, hP1] at hfalse
        exact Bool.noConfusion hfalse
      have ha1 : ∀ j, active1.testBit j = true ↔ intP.testBit j = true ∧ noNear P j (d + 1) := by
        intro j
        simp only [active1, hitL, hitR, Nat.testBit_xor, Nat.testBit_lor, Nat.testBit_land,
          Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
        by_cases haj : active.testBit j = true
        · have hdj := hd_le j haj
          have ⟨hintj, hnn⟩ := (ha j).mp haj
          simp only [haj, hdj, decide_true, Bool.true_and, Nat.add_comm d j]
          cases hL : P.testBit (j - d) <;> cases hR : P.testBit (j + d)
          · simp only [Bool.or_false, Bool.xor_false, true_iff]
            refine ⟨hintj, fun δ h1 hlt => ?_⟩
            by_cases hδ : δ = d
            · subst hδ; exact ⟨hL, hR⟩
            · exact hnn δ h1 (by omega)
          · simp only [Bool.or_true, Bool.xor_self, Bool.false_eq_true, false_iff]
            rintro ⟨_, hnn'⟩
            have hcontra := (hnn' d hd (by omega)).2
            rw [hR] at hcontra; exact Bool.noConfusion hcontra
          · simp only [Bool.true_or, Bool.xor_self, Bool.false_eq_true, false_iff]
            rintro ⟨_, hnn'⟩
            have hcontra := (hnn' d hd (by omega)).1
            rw [hL] at hcontra; exact Bool.noConfusion hcontra
          · simp only [Bool.true_or, Bool.xor_self, Bool.false_eq_true, false_iff]
            rintro ⟨_, hnn'⟩
            have hcontra := (hnn' d hd (by omega)).1
            rw [hL] at hcontra; exact Bool.noConfusion hcontra
        · have hajf : active.testBit j = false := by
            cases hbit : active.testBit j <;> simp_all
          simp only [hajf, Bool.false_and, Bool.or_false, Bool.xor_false, Bool.false_eq_true,
            false_iff]
          rintro ⟨hintj, hnn'⟩
          have haj' : active.testBit j = true :=
            (ha j).mpr ⟨hintj, fun δ h1 hlt => hnn' δ h1 (by omega)⟩
          exact haj haj'
      have hp1 : ∀ j, pos1.testBit j = true ↔ isPosLt P intP j (d + 1) := by
        intro j
        simp only [pos1, both, hitL, hitR, Nat.testBit_lor, Nat.testBit_xor, Nat.testBit_land,
          Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Bool.or_eq_true, hp]
        constructor
        · rintro (⟨hintj, d0, h1, hlt, hle, hnn, hL, hR⟩ | hnew)
          · exact ⟨hintj, d0, h1, by omega, hle, hnn, hL, hR⟩
          · have haj : active.testBit j = true := by
              by_contra hnf
              have : active.testBit j = false := by cases hbit : active.testBit j <;> simp_all
              simp [this] at hnew
            have hdj := hd_le j haj
            have ⟨hintj, hnn⟩ := (ha j).mp haj
            simp only [haj, hdj, decide_true, Bool.true_and, Nat.add_comm d j] at hnew
            cases hL : P.testBit (j - d) <;> cases hR : P.testBit (j + d) <;> simp [hL, hR] at hnew
            exact ⟨hintj, d, hd, by omega, hdj, hnn, hL, hR⟩
        · rintro ⟨hintj, d0, h1, hlt, hle, hnn, hL, hR⟩
          by_cases hlt' : d0 < d
          · exact Or.inl ⟨hintj, d0, h1, hlt', hle, hnn, hL, hR⟩
          · have hd0 : d0 = d := by omega
            subst hd0
            right
            have haj : active.testBit j = true := (ha j).mpr ⟨hintj, hnn⟩
            rw [Nat.add_comm d0 j]
            simp [haj, hle, hL, hR]
      have hn1 : ∀ j, neg1.testBit j = true ↔ isNegLt P intP j (d + 1) := by
        intro j
        simp only [neg1, both, hitL, hitR, Nat.testBit_lor, Nat.testBit_xor, Nat.testBit_land,
          Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Bool.or_eq_true, hn]
        constructor
        · rintro (⟨hintj, d0, h1, hlt, hle, hnn, hL, hR⟩ | hnew)
          · exact ⟨hintj, d0, h1, by omega, hle, hnn, hL, hR⟩
          · have haj : active.testBit j = true := by
              by_contra hnf
              have : active.testBit j = false := by cases hbit : active.testBit j <;> simp_all
              simp [this] at hnew
            have hdj := hd_le j haj
            have ⟨hintj, hnn⟩ := (ha j).mp haj
            simp only [haj, hdj, decide_true, Bool.true_and, Nat.add_comm d j] at hnew
            cases hL : P.testBit (j - d) <;> cases hR : P.testBit (j + d) <;> simp [hL, hR] at hnew
            exact ⟨hintj, d, hd, by omega, hdj, hnn, hL, hR⟩
        · rintro ⟨hintj, d0, h1, hlt, hle, hnn, hL, hR⟩
          by_cases hlt' : d0 < d
          · exact Or.inl ⟨hintj, d0, h1, hlt', hle, hnn, hL, hR⟩
          · have hd0 : d0 = d := by omega
            subst hd0
            right
            have haj : active.testBit j = true := (ha j).mpr ⟨hintj, hnn⟩
            rw [Nat.add_comm d0 j]
            simp [haj, hle, hL, hR]
      exact gapLoop_inv P intP hP1 hint2 fuel active1 pos1 neg1 (d + 1) (by omega) ha1 hp1 hn1

/-! ### Part 4: SWAR parallel popcount soundness for 2^21 bits -/

private def swarMask (w : ℕ) : ℕ :=
  ((sh1 B21 - 1) / (sh1 (2 * w) - 1)) * (sh1 w - 1)

private def popcountAux : ℕ → ℕ → ℕ → ℕ
  | 0, x, _ => x
  | fuel + 1, x, w =>
    let m := swarMask w
    let x1 := (x &&& m) + ((x >>> w) &&& m)
    if x1 == 0 then 0 else popcountAux fuel x1 (2 * w)

private def popcount21 (x : ℕ) : ℕ := popcountAux 21 x 1

private lemma popcountAux_zero : ∀ fuel w, popcountAux fuel 0 w = 0
  | 0, _ => rfl
  | fuel + 1, w => by
    simp [popcountAux]

private lemma testBit_swarMask_gen (w c j : ℕ) (hw : 1 ≤ w) :
    (repMask (2 * w) c * (2 ^ w - 1)).testBit j =
      decide (j < 2 * w * c ∧ j % (2 * w) < w) := by
  induction c generalizing j with
  | zero => simp [repMask_zero]
  | succ c ih =>
    rw [repMask_succ (2 * w) c (by omega), add_mul, one_mul, mul_assoc]
    have hlt : 2 ^ w - 1 < 2 ^ (2 * w) := by
      have h1 : 2 ^ w ≤ 2 ^ (2 * w) := Nat.pow_le_pow_right (by omega) (by omega)
      have h2 : 1 ≤ 2 ^ w := Nat.one_le_pow _ _ (by omega)
      omega
    rw [testBit_add_mul_two_pow (2 ^ w - 1) (repMask (2 * w) c * (2 ^ w - 1)) (2 * w) j hlt]
    split_ifs with hj
    · rw [Nat.testBit_two_pow_sub_one, Nat.mod_eq_of_lt hj]
      have hltc : j < 2 * w * (c + 1) := by
        have : 2 * w ≤ 2 * w * (c + 1) := Nat.le_mul_of_pos_right _ (by omega)
        omega
      simp [hltc]
    · rw [ih (j - 2 * w)]
      have hlt_iff : j - 2 * w < 2 * w * c ↔ j < 2 * w * (c + 1) := by
        rw [mul_add, mul_one]; omega
      have hmod_eq : (j - 2 * w) % (2 * w) = j % (2 * w) := by
        have hsub : j = (j - 2 * w) + 2 * w := by omega
        conv_rhs => rw [hsub, Nat.add_mod_right]
      simp [hlt_iff, hmod_eq]

private lemma testBit_swarMask {k j : ℕ} (hk : k < 21) :
    (swarMask (2 ^ k)).testBit j =
      decide (j < B21 ∧ j % (2 * 2 ^ k) < 2 ^ k) := by
  have h21 : B21 = 2 * 2 ^ k * 2 ^ (20 - k) := by
    rw [B21_eq]
    have : 2 * 2 ^ k * 2 ^ (20 - k) = 2 ^ (1 + k + (20 - k)) := by
      rw [pow_add, pow_add, pow_one]
    rw [this, show 1 + k + (20 - k) = 21 by omega]
  have hEq : swarMask (2 ^ k) = repMask (2 * 2 ^ k) (2 ^ (20 - k)) * (2 ^ (2 ^ k) - 1) := by
    unfold swarMask repMask
    simp only [h21, sh1_eq]
  rw [hEq, testBit_swarMask_gen (2 ^ k) (2 ^ (20 - k)) j (Nat.one_le_pow _ _ (by omega)), ← h21]

private lemma sum_blocks_lt (W : ℕ) (d : ℕ → ℕ) :
    ∀ c, (∀ r < c, d r < 2 ^ W) →
      (∑ r ∈ Finset.range c, d r * 2 ^ (r * W)) < 2 ^ (c * W)
  | 0, _ => by simp
  | c + 1, hd => by
    rw [Finset.sum_range_succ]
    have hprev := sum_blocks_lt W d c (fun r hr => hd r (by omega))
    have hcur := hd c (by omega)
    have hpow : 2 ^ ((c + 1) * W) = 2 ^ W * 2 ^ (c * W) := by
      rw [← pow_add, add_mul, one_mul, add_comm]
    rw [hpow]
    have hstep : d c * 2 ^ (c * W) + 2 ^ (c * W) ≤ 2 ^ W * 2 ^ (c * W) := by
      have : (d c + 1) * 2 ^ (c * W) ≤ 2 ^ W * 2 ^ (c * W) :=
        Nat.mul_le_mul_right _ (by omega)
      rwa [add_mul, one_mul] at this
    omega

private lemma testBit_sum_blocks (W : ℕ) (hW : 1 ≤ W) (d : ℕ → ℕ) :
    ∀ c, (∀ r < c, d r < 2 ^ W) → ∀ j,
      (∑ r ∈ Finset.range c, d r * 2 ^ (r * W)).testBit j =
        if j < c * W then (d (j / W)).testBit (j % W) else false
  | 0, _, j => by simp
  | c + 1, hd, j => by
    rw [Finset.sum_range_succ, mul_comm (d c) (2 ^ (c * W))]
    have hprev_lt := sum_blocks_lt W d c (fun r hr => hd r (by omega))
    rw [testBit_add_mul_two_pow _ (d c) (c * W) j hprev_lt]
    by_cases hlt1 : j < c * W
    · have hlt2 : j < (c + 1) * W := by
        have : c * W ≤ (c + 1) * W := Nat.mul_le_mul_right W (by omega)
        omega
      rw [ite_eq_left hlt1, ite_eq_left hlt2]
      exact (testBit_sum_blocks W hW d c (fun r hr => hd r (by omega)) j).trans (by simp [hlt1])
    · rw [ite_eq_right hlt1]
      by_cases hlt2 : j < (c + 1) * W
      · rw [ite_eq_left hlt2]
        have hdiv : j / W = c := Nat.div_eq_of_lt_le (le_of_not_gt hlt1) hlt2
        have hmod : j % W = j - c * W := by
          have := Nat.div_add_mod j W
          rw [hdiv, mul_comm] at this
          omega
        rw [hdiv, hmod]
      · rw [ite_eq_right hlt2]
        have hge : W ≤ j - c * W := by
          rw [add_mul, one_mul] at hlt2; omega
        exact testBit_eq_false_of_ge_of_lt (hd c (by omega)) hge

private def bitCount (x a b : ℕ) : ℕ :=
  ((Finset.Ico a b).filter (fun j => x.testBit j = true)).card

private lemma bitCount_le (x a b : ℕ) : bitCount x a b ≤ b - a := by
  unfold bitCount
  exact le_trans (Finset.card_filter_le _ _) (by simp)

private lemma bitCount_split (x a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c) :
    bitCount x a c = bitCount x a b + bitCount x b c := by
  unfold bitCount
  rw [← Finset.Ico_union_Ico_eq_Ico hab hbc, Finset.filter_union, Finset.card_union_of_disjoint]
  exact Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive a b c)

private lemma popcountAux_sound (x0 : ℕ) :
    ∀ fuel k x, fuel + k = 21 →
      x = ∑ b ∈ Finset.range (2 ^ fuel), bitCount x0 (b * 2 ^ k) ((b + 1) * 2 ^ k) * 2 ^ (b * 2 ^ k) →
      popcountAux fuel x (2 ^ k) = bitCount x0 0 B21
  | 0, k, x, hk, hx => by
    have hk21 : k = 21 := by omega
    subst hk21
    rw [B21_eq]
    simp only [popcountAux, pow_zero, Finset.range_one, Finset.sum_singleton, zero_mul, pow_zero,
      mul_one, zero_add, one_mul] at hx ⊢
    exact hx
  | fuel + 1, k, x, hk, hx => by
    have hk_lt : k < 21 := by omega
    set w := 2 ^ k
    have hw : 1 ≤ w := Nat.one_le_pow _ _ (by omega)
    have h2w : 1 ≤ 2 * w := by omega
    set c := 2 ^ fuel
    have h2c : 2 ^ (fuel + 1) = 2 * c := by rw [pow_succ, mul_comm]
    have h2wc : 2 * w * c = B21 := by
      rw [B21_eq]
      change 2 * 2 ^ k * 2 ^ fuel = 2 ^ 21
      rw [← pow_succ', ← pow_add, show k + 1 + fuel = 21 by omega]
    have hbd : ∀ b, bitCount x0 (b * w) ((b + 1) * w) < 2 ^ w := by
      intro b
      have hsub : (b + 1) * w - b * w = w := by
        rw [add_mul, one_mul, Nat.add_sub_cancel_left]
      have hle : bitCount x0 (b * w) ((b + 1) * w) ≤ w :=
        le_trans (bitCount_le x0 (b * w) ((b + 1) * w)) (le_of_eq hsub)
      exact lt_of_le_of_lt hle Nat.lt_two_pow_self
    have hlt_w_2w : 2 ^ w ≤ 2 ^ (2 * w) := Nat.pow_le_pow_right (by omega) (by omega)
    have hEven : (x &&& swarMask w) =
        ∑ r ∈ Finset.range c, bitCount x0 ((2 * r) * w) ((2 * r + 1) * w) * 2 ^ (r * (2 * w)) := by
      apply Nat.eq_of_testBit_eq
      intro j
      rw [Nat.testBit_land, testBit_swarMask hk_lt, hx,
        testBit_sum_blocks w hw _ (2 ^ (fuel + 1)) (fun b _ => hbd b) j,
        testBit_sum_blocks (2 * w) h2w _ c (fun r _ => lt_of_lt_of_le (hbd (2 * r)) hlt_w_2w) j]
      have hmul_eq : 2 ^ (fuel + 1) * w = B21 := by
        rw [h2c]; linarith only [h2wc]
      have hmul_eq2 : c * (2 * w) = B21 := by linarith only [h2wc]
      rw [hmul_eq, hmul_eq2]
      by_cases hj : j < B21
      · rw [ite_eq_left hj, ite_eq_left hj]
        by_cases hmod : j % (2 * w) < w
        · have hdec : decide (j < B21 ∧ j % (2 * 2 ^ k) < 2 ^ k) = true :=
            decide_eq_true ⟨hj, hmod⟩
          rw [hdec, Bool.and_true]
          have hdiv : j / w = 2 * (j / (2 * w)) := by
            have h1 := Nat.div_add_mod j (2 * w)
            have h2 : j = w * (2 * (j / (2 * w))) + j % (2 * w) := by linarith only [h1]
            conv_lhs => rw [h2]
            rw [Nat.mul_add_div hw, Nat.div_eq_of_lt hmod, add_zero]
          have hmod' : j % w = j % (2 * w) := by
            have h1 := Nat.div_add_mod j (2 * w)
            have h2 : j = w * (2 * (j / (2 * w))) + j % (2 * w) := by linarith only [h1]
            conv_lhs => rw [h2]
            rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hmod]
          rw [hdiv, hmod']
        · have hdec : decide (j < B21 ∧ j % (2 * 2 ^ k) < 2 ^ k) = false :=
            decide_eq_false (fun h => hmod h.2)
          rw [hdec, Bool.and_false]
          symm
          exact testBit_eq_false_of_ge_of_lt (hbd (2 * (j / (2 * w)))) (by omega)
      · rw [ite_eq_right hj, ite_eq_right hj, Bool.false_and]
    have hOdd : ((x >>> w) &&& swarMask w) =
        ∑ r ∈ Finset.range c, bitCount x0 ((2 * r + 1) * w) ((2 * r + 2) * w) * 2 ^ (r * (2 * w)) := by
      apply Nat.eq_of_testBit_eq
      intro j
      rw [Nat.testBit_land, Nat.testBit_shiftRight, testBit_swarMask hk_lt, hx,
        testBit_sum_blocks w hw _ (2 ^ (fuel + 1)) (fun b _ => hbd b) (w + j),
        testBit_sum_blocks (2 * w) h2w _ c (fun r _ => lt_of_lt_of_le (hbd (2 * r + 1)) hlt_w_2w) j]
      have hmul_eq : 2 ^ (fuel + 1) * w = B21 := by
        rw [h2c]; linarith only [h2wc]
      have hmul_eq2 : c * (2 * w) = B21 := by linarith only [h2wc]
      rw [hmul_eq, hmul_eq2]
      by_cases hj : j < B21
      · rw [ite_eq_left hj]
        by_cases hmod : j % (2 * w) < w
        · have hdec : decide (j < B21 ∧ j % (2 * 2 ^ k) < 2 ^ k) = true :=
            decide_eq_true ⟨hj, hmod⟩
          rw [hdec, Bool.and_true]
          have hwj_lt : w + j < B21 := by
            have hq : j / (2 * w) < c :=
              (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [mul_comm]; linarith only [hj, h2wc])
            have h1 := Nat.div_add_mod j (2 * w)
            have hle : 2 * w * (j / (2 * w) + 1) ≤ 2 * w * c :=
              Nat.mul_le_mul_left (2 * w) (by omega)
            rw [mul_add, mul_one] at hle
            linarith only [h1, hle, h2wc, hmod]
          rw [ite_eq_left hwj_lt]
          have hdiv : (w + j) / w = 2 * (j / (2 * w)) + 1 := by
            have h1 := Nat.div_add_mod j (2 * w)
            have h2 : w + j = w * (2 * (j / (2 * w)) + 1) + j % (2 * w) := by linarith only [h1]
            conv_lhs => rw [h2]
            rw [Nat.mul_add_div hw, Nat.div_eq_of_lt hmod, add_zero]
          have hmod' : (w + j) % w = j % (2 * w) := by
            have h1 := Nat.div_add_mod j (2 * w)
            have h2 : w + j = w * (2 * (j / (2 * w)) + 1) + j % (2 * w) := by linarith only [h1]
            conv_lhs => rw [h2]
            rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hmod]
          rw [hdiv, hmod']
        · have hdec : decide (j < B21 ∧ j % (2 * 2 ^ k) < 2 ^ k) = false :=
            decide_eq_false (fun h => hmod h.2)
          rw [hdec, Bool.and_false]
          symm
          exact testBit_eq_false_of_ge_of_lt (hbd (2 * (j / (2 * w)) + 1)) (by omega)
      · have hdec : decide (j < B21 ∧ j % (2 * 2 ^ k) < 2 ^ k) = false :=
          decide_eq_false (fun h => hj h.1)
        rw [ite_eq_right hj, hdec, Bool.and_false]
    set x1 := (x &&& swarMask w) + ((x >>> w) &&& swarMask w)
    have hx1 : x1 = ∑ r ∈ Finset.range c,
        bitCount x0 (r * 2 ^ (k + 1)) ((r + 1) * 2 ^ (k + 1)) * 2 ^ (r * 2 ^ (k + 1)) := by
      dsimp only [x1]
      rw [hEven, hOdd, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← add_mul]
      have hw2 : 2 ^ (k + 1) = 2 * w := by dsimp [w]; rw [pow_succ, mul_comm]
      rw [hw2]
      have hsplit := bitCount_split x0 ((2 * r) * w) ((2 * r + 1) * w) ((2 * r + 2) * w)
        (Nat.mul_le_mul_right w (by omega)) (Nat.mul_le_mul_right w (by omega))
      have ha : (2 * r) * w = r * (2 * w) := by ring
      have hb : (2 * r + 2) * w = (r + 1) * (2 * w) := by ring
      rw [← hsplit, ha, hb]
    have hstep : popcountAux (fuel + 1) x w = popcountAux fuel x1 (2 * w) := by
      conv_lhs => unfold popcountAux
      by_cases hz : (x1 == 0) = true
      · change (if (x1 == 0) = true then 0 else popcountAux fuel x1 (2 * w)) =
          popcountAux fuel x1 (2 * w)
        rw [ite_eq_left hz]
        have hx10 : x1 = 0 := beq_iff_eq.mp hz
        rw [hx10, popcountAux_zero]
      · change (if (x1 == 0) = true then 0 else popcountAux fuel x1 (2 * w)) =
          popcountAux fuel x1 (2 * w)
        rw [ite_eq_right hz]
    rw [hstep]
    have hw2 : 2 * w = 2 ^ (k + 1) := by dsimp [w]; rw [pow_succ, mul_comm]
    rw [hw2]
    exact popcountAux_sound x0 fuel (k + 1) x1 (by omega) hx1

private lemma popcount21_eq_card {x : ℕ} (hx : x < 2 ^ B21) :
    popcount21 x = ((Finset.range B21).filter (fun j => x.testBit j = true)).card := by
  have hx_repr :
      x = ∑ b ∈ Finset.range (2 ^ 21),
        bitCount x (b * 2 ^ 0) ((b + 1) * 2 ^ 0) * 2 ^ (b * 2 ^ 0) := by
    apply Nat.eq_of_testBit_eq
    intro j
    have hbd : ∀ b < 2 ^ 21, bitCount x (b * 1) ((b + 1) * 1) < 2 ^ 1 := by
      intro b _
      have := bitCount_le x (b * 1) ((b + 1) * 1)
      omega
    simp only [pow_zero]
    rw [testBit_sum_blocks 1 (by omega) _ (2 ^ 21) hbd j]
    simp only [mul_one, Nat.div_one, Nat.mod_one]
    by_cases hj : j < 2 ^ 21
    · rw [ite_eq_left hj]
      have hbc : bitCount x j (j + 1) = if x.testBit j = true then 1 else 0 := by
        unfold bitCount
        rw [Nat.Ico_succ_singleton]
        by_cases hbit : x.testBit j = true
        · rw [ite_eq_left hbit, Finset.filter_singleton, ite_eq_left hbit, Finset.card_singleton]
        · rw [ite_eq_right hbit, Finset.filter_singleton, ite_eq_right hbit, Finset.card_empty]
      rw [hbc]
      cases hbit : x.testBit j <;> decide
    · rw [ite_eq_right hj]
      exact testBit_eq_false_of_ge_of_lt hx (by rw [B21_eq]; omega)
  have hpop := popcountAux_sound x 21 0 x (by omega) hx_repr
  simpa [popcount21, bitCount, Nat.Ico_zero_eq_range] using hpop

/-! ### Part 5: Single kernel certificate check -/

private def certCheck : Bool :=
  oddPrimeTree.allValid &&
  checkSmallPrimes &&
  primeMask.testBit 1 &&
  primeMask.testBit (M - 1) &&
  (gapRes.1 == 0) &&
  (popcount21 primeMask == 261150) &&
  (popcount21 gapRes.2.1 == popcount21 gapRes.2.2.1)

private theorem certCheck_true : certCheck = true := by decide +kernel

/-! ### Part 6: Bridge to Nat.nth Nat.Prime and cumulative prime gap sign sum -/

private lemma infinite_primes : (Set.ofPred Nat.Prime).Infinite :=
  Set.infinite_of_forall_exists_gt fun n => by
    rcases Nat.exists_infinite_primes (n + 1) with ⟨p, hge, hp⟩
    exact ⟨p, hp, by omega⟩

private lemma nth_prime_0 : Nat.nth Nat.Prime 0 = 2 := by
  have hc : Nat.count Nat.Prime 2 = 0 := by
    rw [Nat.count_eq_card_filter_range]
    decide
  simpa [hc] using Nat.nth_count Nat.prime_two

private lemma nth_prime_1 : Nat.nth Nat.Prime 1 = 3 := by
  have hc : Nat.count Nat.Prime 3 = 1 := by
    rw [Nat.count_eq_card_filter_range]
    decide
  simpa [hc] using Nat.nth_count Nat.prime_three

private lemma nth_prime_2 : Nat.nth Nat.Prime 2 = 5 := by
  have hc : Nat.count Nat.Prime 5 = 2 := by
    rw [Nat.count_eq_card_filter_range]
    decide
  simpa [hc] using Nat.nth_count (by decide : Nat.Prime 5)

private lemma cert_parts :
    oddPrimeTree.allValid = true ∧
    checkSmallPrimes = true ∧
    primeMask.testBit 1 = true ∧
    primeMask.testBit (M - 1) = true ∧
    gapRes.1 = 0 ∧
    popcount21 primeMask = 261150 ∧
    popcount21 gapRes.2.1 = popcount21 gapRes.2.2.1 := by
  have h := certCheck_true
  simp only [certCheck, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨hv, hc⟩, hP1⟩, hPM⟩, hrem0⟩, hpi⟩, hposeq⟩
  exact ⟨hv, hc, hP1, hPM, hrem0, hpi, hposeq⟩

private lemma primeMask_iff (k : ℕ) :
    primeMask.testBit k = true ↔ k < M ∧ Nat.Prime (2 * k + 1) :=
  primeMask_testBit_iff cert_parts.1 cert_parts.2.1 k

private lemma interiorPrimes_iff (j : ℕ) :
    interiorPrimes.testBit j = true ↔ 1 < j ∧ j < M - 1 ∧ primeMask.testBit j = true :=
  interiorPrimes_testBit_iff cert_parts.2.2.1 cert_parts.2.2.2.1
    cert_parts.1 cert_parts.2.1 j

private lemma nth_prime_261150 : Nat.nth Nat.Prime 261150 = 2 * M - 1 := by
  have hPM := cert_parts.2.2.2.1
  have hpi := cert_parts.2.2.2.2.2.1
  have hP_lt_M : primeMask < 2 ^ M :=
    lt_two_pow_of_testBit_false M primeMask fun j hj => by
      by_contra h
      exact absurd ((primeMask_iff j).mp (bool_eq_true_of_ne_false h)).1 (by omega)
  have hP_lt21 : primeMask < 2 ^ B21 :=
    lt_of_lt_of_le hP_lt_M (Nat.pow_le_pow_right (by omega) M_le_B21)
  have hodd_card : ((Finset.range M).filter (fun j => primeMask.testBit j = true)).card = 261150 := by
    have hpop := popcount21_eq_card hP_lt21
    rw [hpi] at hpop
    rw [hpop]
    apply congrArg Finset.card
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨_, hpj⟩
      exact ⟨lt_of_lt_of_le ((primeMask_iff j).mp hpj).1 M_le_B21, hpj⟩
    · rintro ⟨_, hpj⟩
      exact ⟨((primeMask_iff j).mp hpj).1, hpj⟩
  have hcount_2M : Nat.count Nat.Prime (2 * M) = 261151 := by
    rw [Nat.count_eq_card_filter_range]
    have hset :
        (Finset.range (2 * M)).filter Nat.Prime =
          insert 2 (((Finset.range M).filter (fun j => primeMask.testBit j = true)).image
            (fun j => 2 * j + 1)) := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_image]
      constructor
      · rintro ⟨hqlt, hqp⟩
        rcases hqp.eq_two_or_odd with rfl | hodd
        · exact Or.inl rfl
        · right
          refine ⟨(q - 1) / 2, ⟨by omega, (primeMask_iff _).mpr ⟨by omega, ?_⟩⟩, by omega⟩
          have : 2 * ((q - 1) / 2) + 1 = q := by omega
          rwa [this]
      · rintro (rfl | ⟨j, ⟨hjM, hpj⟩, rfl⟩)
        · exact ⟨by dsimp [M]; omega, Nat.prime_two⟩
        · exact ⟨by omega, ((primeMask_iff j).mp hpj).2⟩
    rw [hset, Finset.card_insert_of_notMem, Finset.card_image_of_injective, hodd_card]
    · intro a b hab; dsimp only at hab; omega
    · simp only [Finset.mem_image]
      rintro ⟨j, _, hj⟩
      omega
  have htop_prime : Nat.Prime (2 * M - 1) := by
    have h := ((primeMask_iff (M - 1)).mp hPM).2
    rwa [show 2 * (M - 1) + 1 = 2 * M - 1 by decide] at h
  have hcount_top : Nat.count Nat.Prime (2 * M - 1) = 261150 := by
    have hsucc : 2 * M = (2 * M - 1) + 1 := by decide
    rw [hsucc, Nat.count_succ, ite_eq_left htop_prime] at hcount_2M
    omega
  simpa [hcount_top] using Nat.nth_count htop_prime

private lemma gapRes_spec :
    1 ≤ gapRes.2.2.2 ∧
    (∀ j, gapRes.1.testBit j = true ↔ interiorPrimes.testBit j = true ∧ noNear primeMask j gapRes.2.2.2) ∧
    (∀ j, gapRes.2.1.testBit j = true ↔ isPosLt primeMask interiorPrimes j gapRes.2.2.2) ∧
    (∀ j, gapRes.2.2.1.testBit j = true ↔ isNegLt primeMask interiorPrimes j gapRes.2.2.2) := by
  exact gapLoop_inv primeMask interiorPrimes cert_parts.2.2.1
    (fun j hj => by have := (interiorPrimes_iff j).mp hj; omega)
    100 interiorPrimes 0 0 1 (by omega)
    (fun j => by
      constructor
      · intro h; exact ⟨h, fun δ h1 hlt => by omega⟩
      · exact And.left)
    (fun j => by simp [isPosLt])
    (fun j => by simp [isNegLt])

private def S_int : Finset ℕ :=
  (Finset.range M).filter (fun j => interiorPrimes.testBit j = true)

private lemma term_sign_eq {m : ℕ} (hm2 : 2 ≤ m) (hmle : m ≤ 261149) :
    let pL := Nat.nth Nat.Prime (m - 1)
    let pC := Nat.nth Nat.Prime m
    let pR := Nat.nth Nat.Prime (m + 1)
    let j := (pC - 1) / 2
    j ∈ S_int ∧
    (((pR - pC : ℕ) : ℤ) - ((pC - pL : ℕ) : ℤ)).sign =
      (if gapRes.2.1.testBit j = true then (1 : ℤ) else 0) -
      (if gapRes.2.2.1.testBit j = true then (1 : ℤ) else 0) := by
  have hrem0 := cert_parts.2.2.2.2.1
  rcases gapRes_spec with ⟨_, hact_inv, hpos_inv, hneg_inv⟩
  have hmono : StrictMono (Nat.nth Nat.Prime) := Nat.nth_strictMono infinite_primes
  dsimp only
  set pL := Nat.nth Nat.Prime (m - 1)
  set pC := Nat.nth Nat.Prime m
  set pR := Nat.nth Nat.Prime (m + 1)
  have hpL : pL.Prime := Nat.nth_mem_of_infinite infinite_primes (m - 1)
  have hpC : pC.Prime := Nat.nth_mem_of_infinite infinite_primes m
  have hpR : pR.Prime := Nat.nth_mem_of_infinite infinite_primes (m + 1)
  have h3L : 3 ≤ pL := by
    rw [← nth_prime_1]; exact hmono.monotone (by omega)
  have hLC : pL < pC := hmono (by omega)
  have hCR : pC < pR := hmono (by omega)
  have hRtop : pR ≤ 2 * M - 1 := by
    rw [← nth_prime_261150]; exact hmono.monotone (by omega)
  have hoddL : pL % 2 = 1 := hpL.eq_two_or_odd.resolve_left (by omega)
  have hoddC : pC % 2 = 1 := hpC.eq_two_or_odd.resolve_left (by omega)
  have hoddR : pR % 2 = 1 := hpR.eq_two_or_odd.resolve_left (by omega)
  set jL := (pL - 1) / 2
  set j := (pC - 1) / 2
  set jR := (pR - 1) / 2
  have h2jL : 2 * jL + 1 = pL := by omega
  have h2j : 2 * j + 1 = pC := by omega
  have h2jR : 2 * jR + 1 = pR := by omega
  have hj_bounds : 1 ≤ jL ∧ jL < j ∧ j < jR ∧ jR ≤ M - 1 := by omega
  have hPj : primeMask.testBit j = true := (primeMask_iff j).mpr ⟨by omega, by rwa [h2j]⟩
  have hPjL : primeMask.testBit jL = true := (primeMask_iff jL).mpr ⟨by omega, by rwa [h2jL]⟩
  have hPjR : primeMask.testBit jR = true := (primeMask_iff jR).mpr ⟨by omega, by rwa [h2jR]⟩
  have hintj : interiorPrimes.testBit j = true :=
    (interiorPrimes_iff j).mpr ⟨by omega, by omega, hPj⟩
  have hjS : j ∈ S_int := by
    simp only [S_int, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, hintj⟩
  refine ⟨hjS, ?_⟩
  set dL := j - jL
  set dR := jR - j
  have hdL_pos : 1 ≤ dL := by omega
  have hdR_pos : 1 ≤ dR := by omega
  have hnoL : ∀ δ, 1 ≤ δ → δ < dL → primeMask.testBit (j - δ) = false := by
    intro δ h1 hlt
    by_contra h
    have hq := ((primeMask_iff (j - δ)).mp (bool_eq_true_of_ne_false h)).2
    set q := 2 * (j - δ) + 1
    set r := Nat.count Nat.Prime q
    have hr : Nat.nth Nat.Prime r = q := Nat.nth_count hq
    have hrL : m - 1 < r := hmono.lt_iff_lt.mp (by rw [hr]; omega)
    have hrC : r < m := hmono.lt_iff_lt.mp (by rw [hr]; omega)
    omega
  have hnoR : ∀ δ, 1 ≤ δ → δ < dR → primeMask.testBit (j + δ) = false := by
    intro δ h1 hlt
    by_contra h
    have hq := ((primeMask_iff (j + δ)).mp (bool_eq_true_of_ne_false h)).2
    set q := 2 * (j + δ) + 1
    set r := Nat.count Nat.Prime q
    have hr : Nat.nth Nat.Prime r = q := Nat.nth_count hq
    have hrC : m < r := hmono.lt_iff_lt.mp (by rw [hr]; omega)
    have hrR : r < m + 1 := hmono.lt_iff_lt.mp (by rw [hr]; omega)
    omega
  set dMin := min dL dR
  have hnnMin : noNear primeMask j dMin := fun δ h1 hlt =>
    ⟨hnoL δ h1 (lt_of_lt_of_le hlt (min_le_left _ _)),
     hnoR δ h1 (lt_of_lt_of_le hlt (min_le_right _ _))⟩
  have hdMin_lt_D : dMin < gapRes.2.2.2 := by
    by_contra hge
    have hnnD : noNear primeMask j gapRes.2.2.2 := fun δ h1 hlt => hnnMin δ h1 (by omega)
    have hactj : gapRes.1.testBit j = true := (hact_inv j).mpr ⟨hintj, hnnD⟩
    rw [hrem0, Nat.zero_testBit] at hactj
    exact Bool.false_ne_true hactj
  have hd_unique : ∀ d, 1 ≤ d → noNear primeMask j d →
      (primeMask.testBit (j - d) = true ∨ primeMask.testBit (j + d) = true) → d = dMin := by
    intro d h1 hnn hhit
    have hle : d ≤ dMin := by
      by_contra hgt
      have hfalse := hnn dMin (by omega) (by omega)
      rcases min_cases dL dR with ⟨heq, _⟩ | ⟨heq, _⟩
      · have : j - dMin = jL := by omega
        rw [this, hPjL] at hfalse; exact Bool.noConfusion hfalse.1
      · have : j + dMin = jR := by omega
        rw [this, hPjR] at hfalse; exact Bool.noConfusion hfalse.2
    have hge : dMin ≤ d := by
      by_contra hlt
      have hfalse := hnnMin d h1 (by omega)
      rcases hhit with hL | hR
      · rw [hfalse.1] at hL; exact Bool.false_ne_true hL
      · rw [hfalse.2] at hR; exact Bool.false_ne_true hR
    omega
  have hgapL : pC - pL = 2 * dL := by omega
  have hgapR : pR - pC = 2 * dR := by omega
  rw [hgapL, hgapR]
  rcases lt_trichotomy dL dR with hlt | heq | hgt
  · have hmin : dMin = dL := min_eq_left (le_of_lt hlt)
    have hposj : gapRes.2.1.testBit j = true :=
      (hpos_inv j).mpr ⟨hintj, dL, hdL_pos, by omega, by omega,
        by rwa [← hmin], by rwa [show j - dL = jL by omega], hnoR dL hdL_pos hlt⟩
    have hnegj : gapRes.2.2.1.testBit j = false := by
      by_contra h
      rcases (hneg_inv j).mp (bool_eq_true_of_ne_false h) with ⟨_, d0, h1, _, _, hnn, hLf, hRt⟩
      have hd0 := hd_unique d0 h1 hnn (Or.inr hRt)
      rw [hd0, hmin, show j - dL = jL by omega, hPjL] at hLf
      exact Bool.noConfusion hLf
    rw [hposj, hnegj, ite_eq_left rfl, ite_eq_right Bool.false_ne_true, sub_zero]
    exact Int.sign_eq_one_of_pos (by omega)
  · have hmin : dMin = dL := by simp [dMin, heq]
    have hposj : gapRes.2.1.testBit j = false := by
      by_contra h
      rcases (hpos_inv j).mp (bool_eq_true_of_ne_false h) with ⟨_, d0, h1, _, _, hnn, hLt, hRf⟩
      have hd0 := hd_unique d0 h1 hnn (Or.inl hLt)
      rw [hd0, hmin, heq, show j + dR = jR by omega, hPjR] at hRf
      exact Bool.noConfusion hRf
    have hnegj : gapRes.2.2.1.testBit j = false := by
      by_contra h
      rcases (hneg_inv j).mp (bool_eq_true_of_ne_false h) with ⟨_, d0, h1, _, _, hnn, hLf, hRt⟩
      have hd0 := hd_unique d0 h1 hnn (Or.inr hRt)
      rw [hd0, hmin, show j - dL = jL by omega, hPjL] at hLf
      exact Bool.noConfusion hLf
    rw [hposj, hnegj, ite_eq_right Bool.false_ne_true, sub_self, heq, sub_self, Int.sign_zero]
  · have hmin : dMin = dR := min_eq_right (le_of_lt hgt)
    have hposj : gapRes.2.1.testBit j = false := by
      by_contra h
      rcases (hpos_inv j).mp (bool_eq_true_of_ne_false h) with ⟨_, d0, h1, _, _, hnn, hLt, hRf⟩
      have hd0 := hd_unique d0 h1 hnn (Or.inl hLt)
      rw [hd0, hmin, show j + dR = jR by omega, hPjR] at hRf
      exact Bool.noConfusion hRf
    have hnegj : gapRes.2.2.1.testBit j = true :=
      (hneg_inv j).mpr ⟨hintj, dR, hdR_pos, by omega, by omega,
        by rwa [← hmin], hnoL dR hdR_pos hgt, by rwa [show j + dR = jR by omega]⟩
    rw [hposj, hnegj, ite_eq_right Bool.false_ne_true, ite_eq_left rfl, zero_sub]
    exact Int.sign_eq_neg_one_of_neg (by omega)

private lemma main_witness :
    let primeGap (n : ℕ) : ℕ :=
      Nat.nth Nat.Prime n - Nat.nth Nat.Prime (n - 1)
    let a (n : ℕ) : ℤ :=
      if n ≤ 1 then 0
      else
        ∑ k ∈ Finset.Icc 2 n,
          ((primeGap k : ℤ) - (primeGap (k - 1) : ℤ)).sign
    a 261150 > 0 := by
  have hposeq := cert_parts.2.2.2.2.2.2
  rcases gapRes_spec with ⟨_, _, hpos_inv, hneg_inv⟩
  have hmono : StrictMono (Nat.nth Nat.Prime) := Nat.nth_strictMono infinite_primes
  have hpos_lt21 : gapRes.2.1 < 2 ^ B21 :=
    lt_two_pow_of_testBit_false B21 gapRes.2.1 fun j hj => by
      by_contra h
      have h1 := ((interiorPrimes_iff j).mp ((hpos_inv j).mp (bool_eq_true_of_ne_false h)).1).2.1
      have hMle := M_le_B21
      omega
  have hneg_lt21 : gapRes.2.2.1 < 2 ^ B21 :=
    lt_two_pow_of_testBit_false B21 gapRes.2.2.1 fun j hj => by
      by_contra h
      have h1 := ((interiorPrimes_iff j).mp ((hneg_inv j).mp (bool_eq_true_of_ne_false h)).1).2.1
      have hMle := M_le_B21
      omega
  have hpos_card :
      (S_int.filter (fun j => gapRes.2.1.testBit j = true)).card = popcount21 gapRes.2.1 := by
    rw [popcount21_eq_card hpos_lt21]
    apply congrArg Finset.card
    ext j
    simp only [S_int, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨⟨hjM, _⟩, hpj⟩
      exact ⟨lt_of_lt_of_le hjM M_le_B21, hpj⟩
    · rintro ⟨_, hpj⟩
      have hintj := ((hpos_inv j).mp hpj).1
      have hjM := ((interiorPrimes_iff j).mp hintj).2.1
      exact ⟨⟨by omega, hintj⟩, hpj⟩
  have hneg_card :
      (S_int.filter (fun j => gapRes.2.2.1.testBit j = true)).card = popcount21 gapRes.2.2.1 := by
    rw [popcount21_eq_card hneg_lt21]
    apply congrArg Finset.card
    ext j
    simp only [S_int, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨⟨hjM, _⟩, hnj⟩
      exact ⟨lt_of_lt_of_le hjM M_le_B21, hnj⟩
    · rintro ⟨_, hnj⟩
      have hintj := ((hneg_inv j).mp hnj).1
      have hjM := ((interiorPrimes_iff j).mp hintj).2.1
      exact ⟨⟨by omega, hintj⟩, hnj⟩
  dsimp only
  rw [ite_eq_right (by omega : ¬ (261150 ≤ 1))]
  have hsplit_Icc : Finset.Icc 2 261150 = insert 2 ((Finset.Icc 2 261149).image (· + 1)) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_image]
    constructor
    · intro ⟨h2, hle⟩
      by_cases hk2 : k = 2
      · exact Or.inl hk2
      · exact Or.inr ⟨k - 1, ⟨by omega, by omega⟩, by omega⟩
    · rintro (rfl | ⟨m, ⟨hm2, hmle⟩, rfl⟩) <;> omega
  rw [hsplit_Icc, Finset.sum_insert (by simp),
    Finset.sum_image (fun a _ b _ hab => by omega)]
  have hfirst :
      (((Nat.nth Nat.Prime 2 - Nat.nth Nat.Prime (2 - 1) : ℕ) : ℤ) -
        ((Nat.nth Nat.Prime (2 - 1) - Nat.nth Nat.Prime (2 - 1 - 1) : ℕ) : ℤ)).sign = 1 := by
    simp only [show 2 - 1 = 1 by rfl, show 1 - 1 = 0 by rfl, nth_prime_0, nth_prime_1, nth_prime_2]
    decide
  rw [hfirst]
  have hsum_eq :
      ∑ m ∈ Finset.Icc 2 261149,
        (((Nat.nth Nat.Prime (m + 1) - Nat.nth Nat.Prime (m + 1 - 1) : ℕ) : ℤ) -
          ((Nat.nth Nat.Prime (m + 1 - 1) - Nat.nth Nat.Prime (m + 1 - 1 - 1) : ℕ) : ℤ)).sign =
      ∑ j ∈ S_int,
        ((if gapRes.2.1.testBit j = true then (1 : ℤ) else 0) -
          (if gapRes.2.2.1.testBit j = true then (1 : ℤ) else 0)) := by
    refine Finset.sum_bij (fun m _ => (Nat.nth Nat.Prime m - 1) / 2) ?_ ?_ ?_ ?_
    · intro m hm
      simp only [Finset.mem_Icc] at hm
      exact (term_sign_eq hm.1 hm.2).1
    · intro m1 hm1 m2 hm2 heq
      simp only [Finset.mem_Icc] at hm1 hm2
      have h1 : 3 < Nat.nth Nat.Prime m1 := by rw [← nth_prime_1]; exact hmono (by omega)
      have h2 : 3 < Nat.nth Nat.Prime m2 := by rw [← nth_prime_1]; exact hmono (by omega)
      have ho1 := (Nat.nth_mem_of_infinite infinite_primes m1).eq_two_or_odd.resolve_left (by omega)
      have ho2 := (Nat.nth_mem_of_infinite infinite_primes m2).eq_two_or_odd.resolve_left (by omega)
      have hp_eq : Nat.nth Nat.Prime m1 = Nat.nth Nat.Prime m2 := by omega
      exact hmono.injective hp_eq
    · intro j hj
      simp only [S_int, Finset.mem_filter, Finset.mem_range] at hj
      rcases (interiorPrimes_iff j).mp hj.2 with ⟨hj1, hjM, hPj⟩
      have hq : Nat.Prime (2 * j + 1) := ((primeMask_iff j).mp hPj).2
      set m := Nat.count Nat.Prime (2 * j + 1)
      have hm_nth : Nat.nth Nat.Prime m = 2 * j + 1 := Nat.nth_count hq
      have hm1 : 1 < m := hmono.lt_iff_lt.mp (by rw [nth_prime_1, hm_nth]; omega)
      have hm2 : m < 261150 := hmono.lt_iff_lt.mp (by rw [nth_prime_261150, hm_nth]; omega)
      exact ⟨m, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by rw [hm_nth]; omega⟩
    · intro m hm
      simp only [Finset.mem_Icc] at hm
      simpa only [Nat.add_sub_cancel] using (term_sign_eq hm.1 hm.2).2
  rw [hsum_eq, Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.sum_filter,
    Finset.sum_const, Finset.sum_const, hpos_card, hneg_card, hposeq, sub_self, add_zero]
  omega

end OeisA092243Conjecture1Proof

theorem Conjectures.Oeis.A092243Conjecture1 : (by
  classical
  exact
    let primeGap (n : ℕ) : ℕ :=
      Nat.nth Nat.Prime n - Nat.nth Nat.Prime (n - 1)
    let a (n : ℕ) : ℤ :=
      if n ≤ 1 then 0
      else
        ∑ k ∈ Finset.Icc 2 n,
          ((primeGap k : ℤ) - (primeGap (k - 1) : ℤ)).sign
    ∃ n > 250000, a n > 0) := by
  classical
  exact ⟨261150, by omega, OeisA092243Conjecture1Proof.main_witness⟩
