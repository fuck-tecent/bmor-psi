import Mathlib

/- Adapted from the Apache-2.0 A113258 refutation of WillyNilsson, including
the shorter proof by Cameron-Lyons.
https://lefttosolve.com/p/OeisA113258.conjecture -/

namespace OeisA113258
open scoped BigOperators
def a (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, (Nat.factorial (i + 1)) ^ (Nat.factorial (n - i))
end OeisA113258

section
/-
# Intermediate results on OEIS A113258

The registered problem asks whether any term after the fourth is a perfect power.
The principal theorem, `exponent_factors_ge_index`, proves that any prime factor of
the exponent in such a representation must be at least the index. Terms five through
eight are ruled out for all exponents.
-/

namespace OeisA113258

/- For n at least three, only the first two summands contribute modulo three. -/
end OeisA113258


namespace FactorialSeries

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def partialSum (n : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => partialSum n k + (Nat.factorial (k+1)) ^ (Nat.factorial (n-k))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def term (n : Nat) := partialSum n n

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def summand (n i : Nat) := (Nat.factorial (i+1))^(Nat.factorial (n-i))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem facAtLeastTwo {k : Nat} (hk : 2 ≤ k) : 2 ≤ Nat.factorial k := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  change 2 ≤ (t+1)*Nat.factorial t
  exact Nat.le_trans hk (Nat.le_mul_of_pos_right _ (Nat.factorial_pos _))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nextLeFac {k : Nat} (hk : 3 ≤ k) : k+1 ≤ Nat.factorial k := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have := Nat.mul_le_mul_left (t+1) (facAtLeastTwo (k := t) (by omega))
  change t+1+1 ≤ (t+1)*Nat.factorial t
  omega

/- After the third summand, each exponent shrinks fast enough to offset its larger base. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem summand_le_prev {n i : Nat} (hi : 2 ≤ i) (hin : i+1 < n) :
    summand n (i+1) ≤ summand n i := by
  have b := nextLeFac (k:=i+1) (by omega)
  have hsq : Nat.factorial (i+2) ≤ Nat.factorial (i+1)^2 := by
    change (i+2)*Nat.factorial (i+1) ≤ Nat.factorial (i+1)^2
    rw [Nat.pow_two]
    exact Nat.mul_le_mul_right _ b
  have hbase := Nat.le_trans hsq
    (Nat.pow_le_pow_right (Nat.factorial_pos (i+1)) (by omega : 2 ≤ n-i))
  have hpow := Nat.pow_le_pow_left hbase (Nat.factorial (n-(i+1)))
  change Nat.factorial (i+2)^Nat.factorial (n-(i+1)) ≤ Nat.factorial (i+1)^Nat.factorial (n-i)
  rw [← Nat.pow_mul] at hpow
  have hfac : Nat.factorial (n-i) = (n-i)*Nat.factorial (n-(i+1)) := by
    conv => lhs; rw [show n-i = (n-(i+1))+1 by omega]
    change ((n-(i+1))+1)*_ = (n-i)*_
    rw [show (n-(i+1))+1 = n-i by omega]
  rwa [hfac]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem summand_le_third (n t : Nat) (h : t+2<n) : summand n (t+2) ≤ 6^Nat.factorial (n-2) := by
  induction t with
  | zero => exact Nat.le_refl _
  | succ t ih => exact Nat.le_trans (summand_le_prev (i:=t+2) (by omega) (by omega)) (ih (by omega))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sum_bounds (n t : Nat) (h : t+2≤n) :
    (1 + 2^Nat.factorial (n-1) ≤ partialSum n (t+2)) ∧
    (partialSum n (t+2) ≤ 1 + 2^Nat.factorial (n-1) + t*6^Nat.factorial (n-2)) := by
  induction t with
  | zero =>
    change (1+2^Nat.factorial (n-1) ≤ 0+1^Nat.factorial (n-0)+2^Nat.factorial (n-1)) ∧ _
    simp [partialSum, Nat.factorial]
  | succ t ih =>
    have ⟨hl, hu⟩ := ih (by omega)
    have hs := summand_le_third n t (by omega)
    change (1 + 2^Nat.factorial (n-1) ≤ partialSum n (t+2) + summand n (t+2)) ∧
      partialSum n (t+2) + summand n (t+2) ≤ 1 + 2^Nat.factorial (n-1) + (t+1)*6^Nat.factorial (n-2)
    rw [Nat.add_mul, Nat.one_mul]
    omega

/- The second summand dominates, and all other summands fit inside a gap between powers. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem gap_bounds {n : Nat} (hn : 9 ≤ n) :
    2^Nat.factorial (n-1) < term n ∧ term n < 2^Nat.factorial (n-1) + 2^(4*Nat.factorial (n-2)) := by
  obtain ⟨hl,hu⟩ := sum_bounds n (n-2) (by omega)
  rw [show n-2+2 = n by omega] at hl hu
  let E := Nat.factorial (n-2)
  have hE : n-1 ≤ E := by
    have := nextLeFac (k:=n-2) (by omega)
    dsimp [E]; omega
  have hg : n-1 < 2^E := Nat.lt_of_le_of_lt hE (Nat.lt_pow_self (by decide))
  have h6 : 6^E ≤ 8^E := Nat.pow_le_pow_left (by decide) E
  have hpos := Nat.one_le_pow E 8 (by decide)
  have hle := Nat.mul_le_mul_left (n-2) h6
  have hlarger := Nat.mul_lt_mul_of_pos_right hg (by omega : 0<8^E)
  have hsub : n-1 = (n-2)+1 := by omega
  rw [hsub, Nat.add_mul, Nat.one_mul] at hlarger
  have hprod : 2^E * 8^E = 2^(4*E) := by
    rw [show (8:Nat)=2^3 by decide, ← Nat.pow_mul, ← Nat.pow_add]
    congr 1; omega
  rw [hprod] at hlarger
  change 2 ^ Nat.factorial (n-1) < partialSum n n ∧ partialSum n n < 2 ^ Nat.factorial (n-1) + 2^(4*E)
  change partialSum n n ≤ 1+2^Nat.factorial (n-1)+(n-2)*6^E at hu
  omega

/- The leading term is an e-th power because e divides (n-1)!, and the next e-th power is too large. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ne_small_power {n e : Nat} (hn : 9 ≤ n) (he : 2 ≤ e) (hen : e < n) (b : Nat) :
    term n ≠ b^e := by
  obtain ⟨lo,hi⟩ := gap_bounds hn
  obtain ⟨j,hj⟩ := Nat.dvd_factorial (by omega : 0 < e) (by omega : e ≤ n - 1)
  let X := 2^j
  have hX : X^e = 2^Nat.factorial (n-1) := by dsimp [X]; rw [← Nat.pow_mul,hj,Nat.mul_comm j e]
  intro heq
  rw [heq, ← hX] at lo
  have hXb := (Nat.pow_lt_pow_iff_left (by omega : e≠0)).mp lo
  have epos : 0 < e-1 := by omega
  have hj_le : j ≤ j*(e-1) := Nat.le_mul_of_pos_right j epos
  have hprod : j*(e-1)+j = Nat.factorial (n-1) := by
    rw [← Nat.mul_succ,show (e-1).succ=e by omega,Nat.mul_comm,hj]
  have big : 8*Nat.factorial (n-2) ≤ Nat.factorial (n-1) := by
    have hfac : Nat.factorial (n-1)=(n-1)*Nat.factorial (n-2) := by
      conv => lhs; rw [show n-1=(n-2)+1 by omega]
      change ((n-2)+1)*_=(n-1)*_
      rw [show (n-2)+1=n-1 by omega]
    rw [hfac]; exact Nat.mul_le_mul_right _ (by omega)
  have hgrow := Nat.pow_le_pow_right (n:=2) (by decide) (show 4*Nat.factorial (n-2) ≤ j*(e-1) by omega)
  change 2^(4*Nat.factorial (n-2)) ≤ 2^(j*(e-1)) at hgrow
  rw [Nat.pow_mul 2 j (e-1)] at hgrow
  change 2^(4*Nat.factorial (n-2)) ≤ X^(e-1) at hgrow
  have hgap : X^e + X^(e-1) ≤ (X+1)^e := by
    have hmon := Nat.mul_le_mul_right (X+1) (Nat.pow_le_pow_left (Nat.le_succ X) (e-1))
    rw [Nat.mul_add, Nat.mul_one] at hmon
    have cut (t : Nat) : t^(e-1)*t = t^e := by
      rw [← Nat.pow_succ,show (e-1).succ=e by omega]
    rwa [cut X, cut (X+1)] at hmon
  have hlast := Nat.pow_le_pow_left hXb e
  change (X+1)^e ≤ b^e at hlast
  rw [← hX, heq] at hi
  omega


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem partialSum_eq (n t : ℕ) :
    partialSum n t = ∑ i ∈ Finset.range t, (i+1).factorial ^ (n-i).factorial := by
  induction t with
  | zero => simp [partialSum]
  | succ t ih => rw [partialSum, Finset.sum_range_succ, ih]

end FactorialSeries

namespace OeisA113258

/- For all n ≥ 9, the sequence avoids every nontrivial e-th power for e < n. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ne_power_of_exponent_lt {n e : ℕ} (hn : 9 ≤ n) (he : 2 ≤ e) (hen : e < n) (b : ℕ) :
    a n ≠ b^e := by
  simpa only [FactorialSeries.term, FactorialSeries.partialSum_eq, a] using
    FactorialSeries.ne_small_power hn he hen b

end OeisA113258

namespace OeisA113258

/- A prime dividing a number exactly once certifies that it is not a nontrivial power. -/
private theorem FactorialPowers_not_power_of_single_prime_factor {m p b e : ℕ} (hp : p.Prime)
    (hd : p ∣ m) (hs : ¬ p^2 ∣ m) (he : 2 ≤ e) : m ≠ b^e := by
  rintro rfl
  exact hs (pow_dvd_pow_of_dvd_of_le (hp.dvd_of_dvd_pow hd) he)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ne_power_five_to_eight {n b e : ℕ} (lo : 5 ≤ n) (hi : n ≤ 8) (he : 2 ≤ e) :
    a n ≠ b^e := by
  have hs : n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 := by omega
  rcases hs with rfl | rfl | rfl | rfl
  · apply FactorialPowers_not_power_of_single_prime_factor (p:=23) (by decide) _ _ he <;> decide +kernel
  · apply FactorialPowers_not_power_of_single_prime_factor (p:=661) (by decide) _ _ he <;> decide +kernel
  · apply FactorialPowers_not_power_of_single_prime_factor (p:=13) (by decide) _ _ he <;> decide +kernel
  · apply FactorialPowers_not_power_of_single_prime_factor (p:=733) (by decide) _ _ he <;> decide +kernel

/- Any nontrivial power after term four has prime factors of its exponent at least n. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exponent_factors_ge_index {n b e p : ℕ} (hn : 4 < n) (hp : p.Prime) (hd : p ∣ e)
    (he : 2 ≤ e) (ht : a n = b^e) : n ≤ p := by
  by_contra h
  by_cases hs : n ≤ 8
  · exact (ne_power_five_to_eight hn hs he) ht
  obtain ⟨k, hk⟩ := hd
  apply ne_power_of_exponent_lt (by omega : 9 ≤ n) hp.two_le (by omega : p < n) (b^k)
  rw [ht, hk, Nat.mul_comm p k, Nat.pow_mul]

end OeisA113258


namespace OeisA113258

/- A single modular witness excludes all p-th powers with the same residue. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exclude_power_by_witness {q p t : ℕ} (hq : q.Prime) (hpq : p ∣ q - 1)
    (ht : (t : ZMod q) ≠ 0) (hw : (t : ZMod q) ^ ((q - 1) / p) ≠ 1)
    (b : ℕ) : t ≠ b ^ p := by
  intro heq
  let _ : Fact q.Prime := ⟨hq⟩
  by_cases hp0 : p = 0
  · subst p
    simp at hw
  have hcast : (t : ZMod q) = (b : ZMod q)^p := by rw [heq, Nat.cast_pow]
  have hb : (b : ZMod q) ≠ 0 := by
    intro h
    apply ht
    rw [hcast, h, zero_pow hp0]
  apply hw
  rw [hcast, ← pow_mul, Nat.mul_comm p, Nat.div_mul_cancel hpq]
  exact ZMod.pow_card_sub_one_eq_one hb

/- The exponent bound established in the written argument using Laurent's Corollary 2. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def AnalyticCutoff : Prop :=
  ∀ n p b : ℕ, 9 ≤ n → p.Prime → a n = b^p → p < 6000 ∧ (p < 3000 ∨ n ≤ 100)

/- The finite modular certificate checked by the two companion programs. -/
end OeisA113258
end
