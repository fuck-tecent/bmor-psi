import Mathlib
import Main
import Conjectures.Goldbach.GmUnsmoothPsiAp

/- The HathiSqfree proof below is by whymustihaveaname, from the published
Goldbach Proofs contribution R32HathiJohnstonSqfree, commit 89ccd79ee6844a466f8cd2e90245b1bd31f5d84d. -/

/-
For the finite range choose a prime in a residue class modulo twelve that
avoids the square factors four and nine in its complement. Count the other
square factors first by their root, then by their cofactor. A bit sieve covers
the initial interval where the whole list of candidate primes is unavailable.

For larger targets use the logarithmic prime weight in one class modulo four.
Grenié and Molteni's progression estimate controls the small prime squares.
Summing over the positive cofactors controls the remaining squares.

Dudek proved the unrestricted representation theorem. Hathi and Johnston
extended it to squarefree summands subject to divisibility conditions.
-/

/- The union of translated masks follows Anders Hafreager and 26day in
FinitePostBoundaryThrough524288, under the Apache License, Version 2.0.
Each blocked position is a multiple of
a square, and each surviving translated position gives a witness. -/
namespace HathiSqfree.FiniteBase

def unionBits (f : ℕ → ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: s => f a ||| unionBits f s

private theorem unionBits_iff (f : ℕ → ℕ) (s : List ℕ) (i : ℕ) :
    (unionBits f s).testBit i = true ↔ ∃ a ∈ s, (f a).testBit i = true := by
  induction s with
  | nil => simp [unionBits]
  | cons a s ih => simp [unionBits, Nat.testBit_or, ih]

private def multiples (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | r + 1 => let x := multiples d r
             x ||| (x <<< (d * 2 ^ r))

private theorem multiples_bit (d r j : ℕ) (hj : j < 2 ^ r) :
    (multiples d r).testBit (d * j) = true := by
  induction r generalizing j with
  | zero => have : j = 0 := by simpa using hj
            simp [this, multiples]
  | succ r ih =>
    rw [multiples, Nat.testBit_or, Bool.or_eq_true]
    by_cases h : j < 2 ^ r
    · exact Or.inl (ih j h)
    · right
      have hle : 2 ^ r ≤ j := by omega
      have hsub : j - 2 ^ r < 2 ^ r := by rw [pow_succ] at hj; omega
      have hmul := Nat.mul_le_mul_left d hle
      rw [Nat.testBit_shiftLeft]
      simp [hmul, ← Nat.mul_sub, ih (j - 2 ^ r) hsub]

private def width : ℕ := 524289
private def roots : List ℕ := List.range' 2 723
private def squareBits (d : ℕ) : ℕ :=
  multiples (d * d) ((width / (d * d)).log2 + 1)
private def low : ℕ := (1 <<< width) - 1
private def good : ℕ := low ^^^ unionBits squareBits roots
private def primes : List ℕ := [2,31,17,7,109,293,59,13,3,5,11]
private def representable : ℕ := unionBits (fun p => good <<< p) primes

private theorem squareBits_hit (d j : ℕ) (hd : 0 < d) (hj : d * d * j < width) :
    (squareBits d).testBit (d * d * j) = true := by
  apply multiples_bit
  have hle : j ≤ width / (d * d) := (Nat.le_div_iff_mul_le (by positivity)).2 (by nlinarith)
  exact lt_of_le_of_lt hle Nat.lt_log2_self

private theorem low_bit {q : ℕ} (hq : q < width) : low.testBit q = true := by
  simp [low, Nat.shiftLeft_eq, Nat.testBit_two_pow_sub_one, hq]

private theorem squarefree_of_good {q : ℕ} (hlt : q < width) (h : good.testBit q = true) :
    Squarefree q := by
  have havoid (d j : ℕ) (hd : 2 ≤ d) (hle : d ≤ 724) (heq : q = d * d * j) : False := by
    have hm : d ∈ roots := by apply List.mem_range'_1.mpr; omega
    have hh := squareBits_hit d j (by omega) (heq ▸ hlt)
    rw [← heq] at hh
    have hb := (unionBits_iff squareBits roots q).2 ⟨d, hm, hh⟩
    simp [good, Nat.testBit_xor, low_bit hlt, hb] at h
  have hpos : 0 < q := by
    by_contra!
    exact havoid 2 0 (by decide) (by decide) (by omega)
  rw [Nat.squarefree_iff_prime_squarefree]
  intro d hd hbad
  obtain ⟨j, heq⟩ := hbad
  have hj : 0 < j := by
    cases j with
    | zero => simp at heq; omega
    | succ j => omega
  have hsq : d * d ≤ q := heq ▸ Nat.le_mul_of_pos_right _ hj
  have hbound : d ≤ 724 := by
    change q < 524289 at hlt
    by_contra! hn
    have := Nat.mul_le_mul hn hn
    omega
  exact havoid d j hd.two_le hbound heq

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cover : ((representable >>> 3) &&& ((1 <<< (width - 3)) - 1)) =
    (1 <<< (width - 3)) - 1 := by decide +kernel

private theorem all_primes {p : ℕ} (hp : p ∈ primes) : p.Prime := by
  have h : primes.all (fun x => decide x.Prime) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h p hp)

theorem base {n : ℕ} (hn : 2 < n) (hlt : n ≤ 524288) :
    ∃ p q : ℕ, p.Prime ∧ Squarefree q ∧ n = p + q := by
  have hi : n - 3 < width - 3 := by unfold width; omega
  have hc := congrArg (fun m : ℕ => m.testBit (n - 3)) cover
  have hbit : representable.testBit n = true := by
    simpa [Nat.testBit_and, Nat.testBit_shiftRight, Nat.shiftLeft_eq,
      Nat.testBit_two_pow_sub_one, hi, show 3 + (n - 3) = n by omega,
      show n - 3 + 3 = n by omega] using hc
  obtain ⟨p, hp, hh⟩ := (unionBits_iff _ _ _).1 hbit
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hh
  exact ⟨p, n - p, all_primes hp, squarefree_of_good (by unfold width; omega) hh.2, by omega⟩

end HathiSqfree.FiniteBase

namespace HathiSqfree.FiniteTable

/-- This literal equals the factorial of 632. Every composite up to
400000 has a prime divisor at most 632. -/
private def productBound : ℕ := 0x48b4a5ccfd2ca104c0f2034b8777a8d395eb994e1ee0a31bc155167219b8e8aa661b1dc1ad04a104ee4019f8d0f10980c5b7613e94b2f38660d7414fbcccbae86580f0ba5cb3581cd462b838bb15b8e1066adec3f57579321513ff6b4d7b8caf639350832703b4f147d1f74a9085b399f5153b3fecf2ead2990f3900c808307a327988c78e67c52eb3a72fb7e6c6bda57bb07064872e2010b646f9a45a864b606d60eb573d18067fc79b74e1581b0f8f7fd7dea8aec2472e6483f70b333643980bb89df2a2dfbb77a87a858352bfa5eed49c4303034fd64f49e5ea27664de0f8d0cb718dc1599c81c3ff5b702310ca161eb163139e857752118824734c2cfa528a7dc57887d0039a1da8f82c27cdd8479a1b0226b8ae4a22584ae433ae9bb5ddb5337c206d099b74fb192bb0d72e42267b54181f1117d2dc8bcadc8dcd37e14882e00444af4f1bb52d13fe947371c9c351c6b368156d14895096c0f3f0f94203df9ac74adf8b23462226f721acd3f1db40468cd2ae68fecfd1e190f9b2085cb733598f243f907c13cad685c94aefa6b01147138ce1bd76b7a6db4c3d872d39d64aa07fb09cf36c296a8b7946452e371e7a7b9ab0a319d92a3c9d87cb6791a0dd9ff101d6cb42fd1522e6ca270988096cb6e4667bf8c0ef7136c367640f8579fbd8653b3f23d8c2fd5dba8dc4224fa8069fdd5ce748daa8aa151a73370b176ecec97876715363375d18ca961e8851bc5a0fa8f5f48ecae9ca6ae1d9fc72285968000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

set_option maxRecDepth 4096 in
private theorem productBound_eq : productBound = Nat.factorial 632 := by decide +kernel

/-- Sum a fixed interval by bisecting it until every part is a singleton. -/
def splitSum (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, s => f s
  | h + 1, s => splitSum f h s + splitSum f h (s + 2 ^ h)

theorem splitSum_eq (f : ℕ → ℕ) (h s : ℕ) :
    splitSum f h s = ∑ i ∈ Finset.range (2 ^ h), f (s + i) := by
  induction h generalizing s with
  | zero => simp [splitSum]
  | succ h ih =>
    rw [splitSum, ih, ih, pow_succ, Nat.mul_two, Finset.sum_range_add]
    simp only [Nat.add_assoc]

private def val (a i : ℕ) : ℕ := 12 * (100 + i) + a
private def indicator (a i : ℕ) : ℕ := if Nat.gcd (val a i) productBound = 1 then 1 else 0

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem table : ∀ a ∈ ([1,5,7,11] : List ℕ), 8000 ≤ splitSum (indicator a) 15 0 := by
  have h : [1,5,7,11].all (fun a => decide (8000 ≤ splitSum (indicator a) 15 0)) = true := by
    decide +kernel
  intro a ha
  exact of_decide_eq_true (List.all_eq_true.mp h a ha)

private theorem prime_of_gcd {p : ℕ} (hp : 2 ≤ p) (hb : p ≤ 400000)
    (hg : Nat.gcd p productBound = 1) : p.Prime := by
  by_contra h
  have hs := Nat.minFac_sq_le_self (by omega : 0 < p) h
  have hd : p.minFac ≤ 632 := by
    by_contra! hn
    have := Nat.mul_le_mul hn hn
    rw [pow_two] at hs
    omega
  have hf := Nat.dvd_factorial (Nat.minFac_pos p) hd
  rw [← productBound_eq] at hf
  have : p.minFac = 1 := Nat.eq_one_of_dvd_coprimes hg (Nat.minFac_dvd _) hf
  exact (Nat.minFac_prime (by omega : p ≠ 1)).ne_one this

theorem candidates (a : ℕ) (ha : a ∈ ([1,5,7,11] : List ℕ)) :
    ∃ s : Finset ℕ, 8000 ≤ s.card ∧
      ∀ p ∈ s, p.Prime ∧ p ≤ 400000 ∧ p % 12 = a := by
  have ha12 : a < 12 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    omega
  let inds := (Finset.range (2 ^ 15)).filter (fun i => Nat.gcd (val a i) productBound = 1)
  refine ⟨inds.image (val a), ?_, ?_⟩
  · have hh : Function.Injective (val a) := by intro x y he; unfold val at he; omega
    rw [Finset.card_image_of_injective _ hh]
    have h := table a ha
    rw [splitSum_eq] at h
    simpa only [inds, Finset.card_eq_sum_ones, Finset.sum_filter, indicator,
      Nat.zero_add] using h
  · intro p hp
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hit, hg⟩ := Finset.mem_filter.mp hi
    have hb := Finset.mem_range.mp hit
    have hlo : 2 ≤ val a i := by unfold val; omega
    have hhi : val a i ≤ 400000 := by unfold val; omega
    exact ⟨prime_of_gcd hlo hhi hg, hhi, by unfold val; omega⟩

end HathiSqfree.FiniteTable

namespace HathiSqfree

private def middleIndices (u : ℕ) : Finset ℕ :=
  (Finset.Icc 5 u).filter (fun d => d % 6 = 1 ∨ d % 6 = 5)

private theorem middle_indices_card : (middleIndices 10000).card ≤ 3334 := by
  let A := (Finset.range 1667).image (fun k => 6 * k + 1)
  let B := (Finset.range 1667).image (fun k => 6 * k + 5)
  have hsub : middleIndices 10000 ⊆ A ∪ B := by
    intro d hd
    obtain ⟨hdI, hdres⟩ := Finset.mem_filter.mp hd
    have hdmax := (Finset.mem_Icc.mp hdI).2
    have hquot : d / 6 ∈ Finset.range 1667 := Finset.mem_range.mpr (by omega)
    rcases hdres with h | h
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨d / 6, hquot, by omega⟩))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨d / 6, hquot, by omega⟩))
  have hA : A.card ≤ 1667 := Finset.card_image_le.trans (le_of_eq (Finset.card_range _))
  have hB : B.card ≤ 1667 := Finset.card_image_le.trans (le_of_eq (Finset.card_range _))
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le A B).trans (by omega))

private def middleCost (d : ℕ) : ℕ := 400000 / (12 * d * d)

private theorem middle_indices_cost : (∑ d ∈ middleIndices 10000, middleCost d) = 3134 := by
  have hsmall : middleIndices 182 ⊆ middleIndices 10000 := by
    intro d hd
    obtain ⟨hi, hr⟩ := Finset.mem_filter.mp hd
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨(Finset.mem_Icc.mp hi).1, (Finset.mem_Icc.mp hi).2.trans (by decide)⟩, hr⟩
  suffices short : (∑ d ∈ middleIndices 182, middleCost d) = 3134 by
    rw [← short]
    symm
    refine Finset.sum_subset hsmall ?_
    intro d hd hnot
    obtain ⟨hi, hr⟩ := Finset.mem_filter.mp hd
    have hdlo : 183 ≤ d := by
      by_contra! hc
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1, by omega⟩, hr⟩)
    exact Nat.div_eq_of_lt (calc 400000 < 12 * 183 * 183 := by decide
                                  _ ≤ 12 * d * d := by gcongr)
  decide +kernel

private def middleRow (n r d : ℕ) : Finset ℕ :=
  (Finset.range 400001).filter fun p => Nat.ModEq (12 * d * d) p (n - d * d * r)

private theorem middle_row_card (n r d : ℕ) : (middleRow n r d).card ≤ 1 + middleCost d := by
  let m := 12 * d * d
  have hc : (middleRow n r d).card ≤ (Finset.range (middleCost d + 1)).card := by
    apply Finset.card_le_card_of_injOn (fun p => p / m)
    · intro p hp
      have hpp := Finset.mem_range.mp (Finset.mem_filter.mp hp).1
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega : p ≤ 400000)))
    · intro p hp q hq he
      have hpm := (Finset.mem_filter.mp hp).2
      have hqm := (Finset.mem_filter.mp hq).2
      have hres : p % m = q % m := hpm.trans hqm.symm
      have ep := Nat.div_add_mod p m
      have eq := Nat.div_add_mod q m
      change p / m = q / m at he
      rw [he, hres] at ep
      omega
  simpa [Nat.add_comm] using hc

private theorem middle_row_mem {n r p d k : ℕ} (hple : p ≤ 400000) (hkr : k % 12 = r)
    (hn : n = p + d * d * k) : p ∈ middleRow n r d := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
  have hsplit : k = r + 12 * (k / 12) := by omega
  have hsum : n = p + (12 * d * d) * (k / 12) + d * d * r := by
    calc
      n = p + d * d * (r + 12 * (k / 12)) := by
        rw [hn]
        exact congrArg (fun v => p + d * d * v) hsplit
      _ = _ := by ring
  rw [hsum, Nat.add_sub_cancel]
  exact (Nat.modEq_iff_dvd' (Nat.le_add_right _ _)).mpr
    (by rw [Nat.add_sub_cancel_left]; exact dvd_mul_right _ _)

private theorem middle_card_le_sum (n r : ℕ) (s I : Finset ℕ)
    (hw : ∀ p ∈ s, ∃ d ∈ I, p ∈ middleRow n r d) :
    s.card ≤ I.card + ∑ d ∈ I, middleCost d := by
  have hcover : s ⊆ I.biUnion (middleRow n r) := fun p hp => Finset.mem_biUnion.mpr (hw p hp)
  calc
    s.card ≤ (I.biUnion (middleRow n r)).card := Finset.card_le_card hcover
    _ ≤ ∑ d ∈ I, (middleRow n r d).card := Finset.card_biUnion_le
    _ ≤ ∑ d ∈ I, (1 + middleCost d) := Finset.sum_le_sum (fun d _ => middle_row_card n r d)
    _ = _ := by simp [Finset.sum_add_distrib]

theorem middle_card {n r : ℕ} (s : Finset ℕ)
    (hs : ∀ p ∈ s, p ≤ 400000 ∧ ∃ d k : ℕ, 5 ≤ d ∧ d ≤ 10000 ∧
      (d % 6 = 1 ∨ d % 6 = 5) ∧ k % 12 = r ∧ n = p + d * d * k) :
    s.card ≤ 6500 := by
  refine (middle_card_le_sum n r s (middleIndices 10000) ?_).trans ?_
  · intro p hp
    obtain ⟨hple, d, k, hd5, hdmax, hres, hkr, hn⟩ := hs p hp
    exact ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd5, hdmax⟩, hres⟩,
      middle_row_mem hple hkr hn⟩
  · rw [middle_indices_cost]
    exact (Nat.add_le_add_right middle_indices_card 3134).trans (by decide)

end HathiSqfree

namespace HathiSqfree

private theorem large_square_spacing {d e k : ℕ} (hd : 10000 < d) (hde : d < e) (hk : 0 < k) :
    d * d * k + 20000 * k < e * e * k := by
  have hs := Nat.mul_le_mul (show d + 1 ≤ e by omega) (show d + 1 ≤ e by omega)
  have hdiff : d * d + 20000 < e * e := by nlinarith only [hs, hd]
  simpa only [Nat.add_mul] using Nat.mul_lt_mul_of_pos_right hdiff hk

private theorem large_square_unique {n p q d e k : ℕ} (hd : 10000 < d) (he : 10000 < e)
    (hk : 0 < k) (hpd : n = p + d * d * k) (hqe : n = q + e * e * k)
    (hpq : p ≤ q + 20000 * k) (hqp : q ≤ p + 20000 * k) : p = q := by
  rcases lt_trichotomy d e with h | h | h
  · have hsep := large_square_spacing hd h hk
    omega
  · rw [h] at hpd
    omega
  · have hsep := large_square_spacing he h hk
    omega

theorem large_card {n r : ℕ} (hn : n ≤ 2 ^ 40) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p ≤ 400000 ∧ ∃ d k : ℕ,
      10000 < d ∧ 0 < k ∧ k % 12 = r ∧ n = p + d * d * k) : s.card ≤ 1400 := by
  classical
  have hchoose : ∀ p : ℕ, ∃ d k : ℕ, p ∈ s →
      p ≤ 400000 ∧ 10000 < d ∧ 0 < k ∧ k % 12 = r ∧ n = p + d * d * k := by
    intro p
    by_cases hp : p ∈ s
    · obtain ⟨hb, d, k, hd, hk, hr, heq⟩ := hs p hp
      exact ⟨d, k, fun _ => ⟨hb, hd, hk, hr, heq⟩⟩
    · exact ⟨0, 0, fun h => (hp h).elim⟩
  choose d k hw using hchoose
  let code (p : ℕ) := if k p ≤ 20 then 21 * k p + p / 20000 else 441 + k p / 12
  have hbound := Finset.card_le_card_of_injOn (s := s) (t := Finset.range 1400) code
  rw [← Finset.card_range 1400]
  apply hbound
  · intro p hp
    obtain ⟨hpB, hd, _, _, heq⟩ := hw p hp
    have hc : 100000000 ≤ d p * d p :=
      Nat.mul_le_mul (show 10000 ≤ d p by omega) (show 10000 ≤ d p by omega)
    have hq := Nat.mul_le_mul_right (k p) hc
    have hnB : n ≤ 1099511627776 := hn
    have hkB : k p ≤ 11000 := by omega
    change code p ∈ Finset.range 1400
    rw [Finset.mem_range]
    unfold code
    split <;> omega
  · intro p hp q hq hcode
    obtain ⟨hpB, hd, hk, hpRes, hpd⟩ := hw p hp
    obtain ⟨hqB, he, _, hqRes, hqe⟩ := hw q hq
    have heq : k p = k q := by
      by_cases hpS : k p ≤ 20 <;> by_cases hqS : k q ≤ 20 <;>
        simp only [code, hpS, hqS, ite_true, ite_false] at hcode <;> omega
    rw [← heq] at hqe
    by_cases hsmall : k p ≤ 20
    · have hbins : p / 20000 = q / 20000 := by simpa [code, ← heq, hsmall] using hcode
      exact large_square_unique hd he hk hpd hqe (by omega) (by omega)
    · exact large_square_unique hd he hk hpd hqe (by omega) (by omega)

end HathiSqfree

namespace HathiSqfree

private theorem choose_residue (n : ℕ) :
    ∃ a ∈ ([1,5,7,11] : List ℕ), a % 3 ≠ n % 3 ∧ a % 4 ≠ n % 4 := by
  have h : ∀ t : Fin 12, ∃ a : Fin 12, a.val ∈ ([1,5,7,11] : List ℕ) ∧
      a.val % 3 ≠ t.val % 3 ∧ a.val % 4 ≠ t.val % 4 := by decide
  obtain ⟨a, ha, h3, h4⟩ := h ⟨n % 12, Nat.mod_lt _ (by decide)⟩
  exact ⟨a.val, ha, by dsimp at h3; omega, by dsimp at h4; omega⟩

private theorem unit_square {d : ℕ} (hd : d.Prime) (hlo : 5 ≤ d) :
    (d % 6 = 1 ∨ d % 6 = 5) ∧ (d * d) % 12 = 1 := by
  have h2 : ¬2 ∣ d := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hd).mp h
    omega
  have h3 : ¬3 ∣ d := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hd).mp h
    omega
  have hu : d % 12 = 1 ∨ d % 12 = 5 ∨ d % 12 = 7 ∨ d % 12 = 11 := by omega
  constructor
  · omega
  · rw [Nat.mul_mod]
    rcases hu with h | h | h | h <;> rw [h]

private theorem bad_factor {n p a : ℕ} (hpn : p < n) (hp : p % 12 = a)
    (hne3 : a % 3 ≠ n % 3) (hne4 : a % 4 ≠ n % 4) (hbad : ¬Squarefree (n-p)) :
    ∃ d k : ℕ, 5 ≤ d ∧ (d % 6 = 1 ∨ d % 6 = 5) ∧ 0 < k ∧
      k % 12 = (n - a) % 12 ∧ n = p + d * d * k := by
  classical
  rw [Nat.squarefree_iff_prime_squarefree] at hbad
  push Not at hbad
  obtain ⟨d, hd, k, hk⟩ := hbad
  have heq : n = p + d * d * k := by omega
  have hkpos : 0 < k := by cases k with
    | zero => simp at heq; omega
    | succ k => omega
  have hne2 : d ≠ 2 := by rintro rfl; omega
  have hne3d : d ≠ 3 := by rintro rfl; omega
  have hd5 : 5 ≤ d := by
    have := hd.two_le
    have hn4 : d ≠ 4 := by rintro rfl; exact (by decide : ¬Nat.Prime 4) hd
    omega
  obtain ⟨hunit, hsq⟩ := unit_square hd hd5
  have heqm : n % 12 = (a + k % 12) % 12 := by
    conv_lhs => rw [heq, Nat.add_mod, hp, Nat.mul_mod, hsq, one_mul, Nat.mod_mod]
  have hkl : k % 12 = (n - a) % 12 := by omega
  exact ⟨d, k, hd5, hunit, hkpos, hkl, heq⟩

theorem finite_range
    {n : ℕ} (hn : 2 < n) (hN : n ≤ 2 ^ 40) :
    ∃ p q : ℕ, p.Prime ∧ Squarefree q ∧ n = p + q := by
  classical
  by_cases hb : n ≤ 524288
  · exact FiniteBase.base hn hb
  obtain ⟨a, ha, h3, h4⟩ := choose_residue n
  obtain ⟨s, hs, hsp⟩ := FiniteTable.candidates a ha
  by_contra hbad
  let r := (n - a) % 12
  have factors (p : ℕ) (hp : p ∈ s) : ∃ d k : ℕ, 5 ≤ d ∧ (d % 6 = 1 ∨ d % 6 = 5) ∧
      0 < k ∧ k % 12 = r ∧ n = p + d * d * k := by
    obtain ⟨hpP, hx, hpa⟩ := hsp p hp
    apply bad_factor (by omega) hpa h3 h4
    exact fun hq => hbad ⟨p, n - p, hpP, hq, by omega⟩
  let mid := s.filter (fun p => ∃ d k : ℕ, 5 ≤ d ∧ d ≤ 10000 ∧
    (d % 6 = 1 ∨ d % 6 = 5) ∧ k % 12 = r ∧ n = p + d * d * k)
  have hmid : mid.card ≤ 6500 := by
    apply middle_card (n := n) (r := r)
    intro p hp
    obtain ⟨hp', hf⟩ := Finset.mem_filter.mp hp
    exact ⟨(hsp p hp').2.1, hf⟩
  have hlarge : (s \ mid).card ≤ 1400 := by
    apply large_card (r := r) hN
    intro p hp
    obtain ⟨hps, hm⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨d,k,h5,hunit,hk,hr,he⟩ := factors p hps
    refine ⟨(hsp p hps).2.1, d, k, ?_, hk, hr, he⟩
    by_contra! hd
    exact hm (Finset.mem_filter.mpr ⟨hps, d, k, h5, hd, hunit, hr, he⟩)
  have : (s \ mid).card + mid.card = s.card := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  omega

end HathiSqfree

namespace HathiSqfree

noncomputable def theta (n d a : ℕ) : ℝ :=
  ∑ p ∈ (Finset.Icc 1 n).filter (fun p => p.Prime ∧ Nat.ModEq d p a), Real.log (p : ℝ)

private def tail (n D : ℕ) : Finset ℕ :=
  (Finset.range n).filter fun p => ∃ r ∈ Finset.Icc (D + 1) n, r ^ 2 ∣ n - p

-- The square-divisor tail argument follows pacholigoooo's BlueChenBandSquareCount.
private theorem tail_card (n D : ℕ) (hD : 1 ≤ D) :
    ((tail n D).card : ℝ) ≤ (n : ℝ) / D := by
  classical
  let I := Finset.Icc (D + 1) n
  let M (r : ℕ) := (Finset.Icc 1 (n / r ^ 2)).image (fun k => n - r ^ 2 * k)
  have hcover : tail n D ⊆ I.biUnion M := by
    intro p hp
    obtain ⟨hp, r, hr, k, hk⟩ := Finset.mem_filter.mp hp
    have hp' := Finset.mem_range.mp hp
    have hr' := (Finset.mem_Icc.mp hr).1
    have hk0 : 1 ≤ k := by
      by_contra! hkzero
      have : k = 0 := by omega
      simp [this] at hk
      omega
    have hkn : k ≤ n / r ^ 2 := (Nat.le_div_iff_mul_le (pow_pos (by omega) 2)).mpr (by
      rw [mul_comm k]
      omega)
    exact Finset.mem_biUnion.mpr ⟨r, hr, Finset.mem_image.mpr
      ⟨k, Finset.mem_Icc.mpr ⟨hk0, hkn⟩, by omega⟩⟩
  have hM (r : ℕ) (hr : r ∈ I) : ((M r).card : ℝ) ≤ (n : ℝ) / (r : ℝ) ^ 2 := by
    have hr' := (Finset.mem_Icc.mp hr).1
    have hr0 : 0 < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
    have hc : (M r).card ≤ n / r ^ 2 := by
      calc
        (M r).card ≤ (Finset.Icc 1 (n / r ^ 2)).card := Finset.card_image_le
        _ = n / r ^ 2 := by simp
    calc
      ((M r).card : ℝ) ≤ ((n / r ^ 2 : ℕ) : ℝ) := by exact_mod_cast hc
      _ ≤ (n : ℝ) / (r : ℝ) ^ 2 := (le_div_iff₀ (pow_pos hr0 2)).mpr (by
        exact_mod_cast Nat.div_mul_le_self n (r ^ 2))
  have htel (v : ℕ) (hv : D ≤ v) :
      (∑ r ∈ Finset.Icc (D + 1) v, (n : ℝ) / (r : ℝ) ^ 2) ≤
        (n : ℝ) / D - (n : ℝ) / v := by
    induction v, hv using Nat.le_induction with
    | base => simp
    | succ v hv ih =>
      have hv0 : 0 < (v : ℝ) := by exact_mod_cast (show 0 < v by omega)
      have hv1 : 0 < (v : ℝ) + 1 := by positivity
      have hterm : (n : ℝ) / ((v : ℝ) + 1) ^ 2 ≤ (n : ℝ) / v - (n : ℝ) / (v + 1) := by
        calc
          (n : ℝ) / ((v : ℝ) + 1) ^ 2 ≤ (n : ℝ) / ((v : ℝ) * (v + 1)) :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg _) (mul_pos hv0 hv1) (by nlinarith)
          _ = _ := by field_simp [hv0.ne', hv1.ne']; ring
      rw [Finset.sum_Icc_succ_top (by omega : D + 1 ≤ v + 1)]
      push_cast
      linarith only [ih, hterm]
  calc
    ((tail n D).card : ℝ) ≤ ((I.biUnion M).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hcover
    _ ≤ ∑ r ∈ I, ((M r).card : ℝ) := by
      exact_mod_cast (Finset.card_biUnion_le (s := I) (t := M))
    _ ≤ ∑ r ∈ I, (n : ℝ) / (r : ℝ) ^ 2 := Finset.sum_le_sum hM
    _ ≤ (n : ℝ) / D := by
      by_cases h : D ≤ n
      · exact (htel n h).trans (sub_le_self _ (by positivity))
      · have he : I = ∅ := Finset.Icc_eq_empty_of_lt (by omega)
        simp [he]
        positivity

theorem sieve_cover {n D b : ℕ} (hn : 2 < n) (hD : 1 ≤ D) (hb : ¬ Nat.ModEq 4 n b)
    (hbad : ¬ ∃ p q : ℕ, p.Prime ∧ Squarefree q ∧ n = p + q) :
    theta n 4 b ≤ (∑ r ∈ (Finset.Icc 3 D).filter Nat.Prime, theta n (r ^ 2) n) +
      (n : ℝ) / D * Real.log n := by
  classical
  let B := (Finset.Icc 1 n).filter (fun p => p.Prime ∧ Nat.ModEq 4 p b)
  let R := (Finset.Icc 3 D).filter Nat.Prime
  let f (p r : ℕ) : ℝ := if Nat.ModEq (r ^ 2) p n then Real.log p else 0
  let t (p : ℕ) : ℝ := if p ∈ tail n D then Real.log n else 0
  have hnlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have hcharge (p : ℕ) (hp : p ∈ B) : Real.log p ≤ (∑ r ∈ R, f p r) + t p := by
    obtain ⟨hpI, hpp, hpb⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp1, hpn⟩ := Finset.mem_Icc.mp hpI
    have hpne : p ≠ n := by rintro rfl; exact hb hpb
    have hlog : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp1)
    have hf (r : ℕ) : 0 ≤ f p r := by
      dsimp [f]
      split
      · exact hlog
      · exact le_rfl
    have hnsq : ¬ Squarefree (n - p) := fun h => hbad ⟨p, n - p, hpp, h, by omega⟩
    rw [Nat.squarefree_iff_prime_squarefree] at hnsq
    push Not at hnsq
    obtain ⟨r, hr, hdiv⟩ := hnsq
    have hdiv' : r ^ 2 ∣ n - p := by simpa only [pow_two] using hdiv
    have hcong := (Nat.modEq_iff_dvd' hpn).mpr hdiv'
    have hr2 : r ≠ 2 := by
      rintro rfl
      exact hb ((show Nat.ModEq 4 p n from hcong).symm.trans hpb)
    by_cases hrD : r ≤ D
    · have hrR : r ∈ R := Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨by have := hr.two_le; omega, hrD⟩, hr⟩
      have hsingle := Finset.single_le_sum (f := f p) (fun i _ => hf i) hrR
      rw [show f p r = Real.log p by simp [f, hcong]] at hsingle
      have ht : 0 ≤ t p := by dsimp [t]; split <;> positivity
      linarith
    · have hrn : r ≤ n :=
        (Nat.le_of_dvd (by omega : 0 < n - p)
          ((dvd_pow_self r (by decide : 2 ≠ 0)).trans hdiv')).trans (Nat.sub_le _ _)
      have hpt : p ∈ tail n D := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), r, Finset.mem_Icc.mpr ⟨by omega, hrn⟩, hdiv'⟩
      have hnonneg := Finset.sum_nonneg (s := R) (f := f p) (fun i _ => hf i)
      have hle := Real.log_le_log (by exact_mod_cast (show 0 < p by omega))
        (by exact_mod_cast hpn : (p : ℝ) ≤ n)
      simpa only [t, ite_eq_left hpt] using
        (show Real.log p ≤ (∑ r ∈ R, f p r) + Real.log n by linarith)
  have hsmall (r : ℕ) : (∑ p ∈ B, f p r) ≤ theta n (r ^ 2) n := by
    unfold f theta
    rw [← Finset.sum_filter]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro p hp
      obtain ⟨hpB, hpr⟩ := Finset.mem_filter.mp hp
      obtain ⟨hpI, hpp, _⟩ := Finset.mem_filter.mp hpB
      exact Finset.mem_filter.mpr ⟨hpI, hpp, hpr⟩
    · intro p hp _
      exact Real.log_nonneg (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1)
  have htail : (∑ p ∈ B, t p) ≤ (n : ℝ) / D * Real.log n := by
    unfold t
    rw [← Finset.sum_filter]
    simp only [Finset.sum_const, nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ hnlog
    have hsub : B.filter (fun p => p ∈ tail n D) ⊆ tail n D :=
      fun p hp => (Finset.mem_filter.mp hp).2
    exact (show ((B.filter (fun p => p ∈ tail n D)).card : ℝ) ≤ (tail n D).card by
      exact_mod_cast Finset.card_le_card hsub).trans (tail_card n D hD)
  calc
    theta n 4 b ≤ ∑ p ∈ B, ((∑ r ∈ R, f p r) + t p) := Finset.sum_le_sum hcharge
    _ = (∑ r ∈ R, ∑ p ∈ B, f p r) + ∑ p ∈ B, t p := by
      rw [Finset.sum_add_distrib, Finset.sum_comm]
    _ ≤ _ := add_le_add (Finset.sum_le_sum (fun r _ => hsmall r)) htail

theorem prime_sq_recip_sum_le (D : ℕ) :
    (∑ r ∈ (Finset.Icc 3 D).filter Nat.Prime, (1 : ℝ) / ((r : ℝ) * ((r : ℝ) - 1))) ≤
      1 / 3 := by
  classical
  let w (r : ℕ) := (1 : ℝ) / ((r : ℝ) * ((r : ℝ) - 1))
  let f (k : ℕ) := 2 * k + 1
  have hsub : (Finset.Icc 3 D).filter Nat.Prime ⊆ (Finset.Icc 1 D).image f := by
    intro r hr
    obtain ⟨hrI, hp⟩ := Finset.mem_filter.mp hr
    obtain ⟨hr3, hrD⟩ := Finset.mem_Icc.mp hrI
    obtain ⟨k, hk⟩ := hp.odd_iff.mpr hr3
    exact Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by dsimp [f]; omega⟩
  have hins : Set.InjOn f (↑(Finset.Icc 1 D) : Set ℕ) := by
    intro i _ j _ h
    dsimp [f] at h
    omega
  have hw (k : ℕ) (hk : 1 ≤ k) :
      w (f k) ≤ 1 / (3 * (k : ℝ)) - 1 / (3 * ((k : ℝ) + 1)) := by
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hk0 : 0 < (k : ℝ) := by linarith
    calc
      w (f k) = 1 / ((2 * (k : ℝ) + 1) * (2 * k)) := by
        dsimp [f, w]
        push_cast
        ring
      _ ≤ 1 / (3 * (k : ℝ) * (k + 1)) := by
        apply one_div_le_one_div_of_le (by positivity)
        nlinarith [mul_nonneg (show 0 ≤ (k : ℝ) by positivity) (show 0 ≤ (k : ℝ) - 1 by linarith)]
      _ = _ := by field_simp; ring
  have hsum (v : ℕ) : (∑ k ∈ Finset.Icc 1 v, w (f k)) ≤
      1 / 3 - 1 / (3 * ((v : ℝ) + 1)) := by
    induction v with
    | zero => norm_num
    | succ v ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ v + 1)]
      have h := hw (v + 1) (by omega)
      push_cast at h ⊢
      linarith only [ih, h]
  calc
    (∑ r ∈ (Finset.Icc 3 D).filter Nat.Prime, w r) ≤
        ∑ r ∈ (Finset.Icc 1 D).image f, w r := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro r hr _
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hr
      have hk1 := (Finset.mem_Icc.mp hk).1
      have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
      dsimp [w, f]
      push_cast
      apply div_nonneg (by norm_num) (mul_nonneg (by positivity) (by linarith))
    _ = ∑ k ∈ Finset.Icc 1 D, w (f k) := Finset.sum_image hins
    _ ≤ 1 / 3 - 1 / (3 * ((D : ℝ) + 1)) := hsum D
    _ ≤ 1 / 3 := sub_le_self _ (by positivity)

end HathiSqfree

namespace HathiSqfree

private theorem log_cube_sqrt {x : ℝ} (hx : (2 : ℝ) ^ 40 ≤ x) :
    24 ≤ Real.log x ∧ 40 * (Real.log x) ^ 3 ≤ Real.sqrt x := by
  have hx0 : 0 < x := lt_of_lt_of_le (by norm_num) hx
  have hbase : 40 * Real.log 2 ≤ Real.log x := by
    simpa only [Real.log_pow, Nat.cast_ofNat] using
      Real.log_le_log (by norm_num : (0 : ℝ) < 2 ^ 40) hx
  have hL : 24 ≤ Real.log x := by linarith only [hbase, Real.log_two_gt_d9]
  let u := Real.log x / 2 - 20 * Real.log 2
  have hu : 0 ≤ u := by dsimp [u]; linarith only [hbase]
  have hL28 : Real.log x ≤ 28 + 2 * u := by
    dsimp [u]
    linarith only [Real.log_two_lt_d9]
  have h1 : Real.log x ≤ 28 * Real.exp (u / 3) := by
    linarith only [hu, hL28, Real.add_one_le_exp (u / 3)]
  have h3 := pow_le_pow_left₀ (by linarith only [hL] : 0 ≤ Real.log x) h1 3
  have hpow : Real.exp (u / 3) ^ 3 = Real.exp u := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hshift : (2 : ℝ) ^ 20 * Real.exp u = Real.sqrt x := by
    calc
      (2 : ℝ) ^ 20 * Real.exp u = Real.exp (20 * Real.log 2) * Real.exp u := by
        rw [show Real.exp (20 * Real.log 2) = Real.exp (Real.log 2) ^ 20 from
          Real.exp_nat_mul _ 20, Real.exp_log (by norm_num)]
      _ = Real.exp (Real.log x / 2) := by rw [← Real.exp_add]; congr 1; dsimp [u]; ring
      _ = Real.sqrt x := by rw [Real.exp_half, Real.exp_log hx0]
  refine ⟨hL, ?_⟩
  calc
    40 * (Real.log x) ^ 3 ≤ 40 * (28 * Real.exp (u / 3)) ^ 3 := by linarith only [h3]
    _ = (40 * 28 ^ 3) * Real.exp u := by rw [mul_pow, hpow]; ring
    _ ≤ 2 ^ 20 * Real.exp u := mul_le_mul_of_nonneg_right (by norm_num) (Real.exp_pos _).le
    _ = _ := hshift

theorem numerical_budget {x : ℝ} (hx : (2 : ℝ) ^ 40 ≤ x) :
    let L := Real.log x
    let D : ℕ := ⌈8 * L⌉₊
    let E := Real.sqrt x * L ^ 2 / 6
    24 ≤ L ∧ 3 ≤ D ∧ 8 * L ≤ (D : ℝ) ∧
      (∀ d : ℕ, 3 ≤ d → d ≤ D ^ 2 →
        Real.sqrt x * (L ^ 2 / (8 * Real.pi) + Real.log (d : ℝ) * L / (2 * Real.pi) +
          (3 / 4 : ℝ) * L + (1 / 2 : ℝ) * Real.log (d : ℝ)) ≤ E) ∧
      L ≤ E ∧ ((D : ℝ) + 1) * E + 2 * Real.sqrt x * L < x / 24 := by
  let L := Real.log x
  let D : ℕ := ⌈8 * L⌉₊
  have hx1 : 1 ≤ x := (by norm_num : (1 : ℝ) ≤ 2 ^ 40).trans hx
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.2 hx0
  have hs1 : 1 ≤ Real.sqrt x := Real.one_le_sqrt.mpr hx1
  obtain ⟨hL, hc⟩ : 24 ≤ L ∧ 40 * L ^ 3 ≤ Real.sqrt x := log_cube_sqrt hx
  have hL0 : 0 ≤ L := by linarith only [hL]
  have hD : 8 * L ≤ (D : ℝ) := Nat.le_ceil _
  have hDu : (D : ℝ) < 8 * L + 1 := Nat.ceil_lt_add_one (mul_nonneg (by norm_num) hL0)
  have hD3 : 3 ≤ D := by exact_mod_cast (by linarith only [hD, hL] : (3 : ℝ) ≤ D)
  have hL2 : 24 * L ≤ L ^ 2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hL) hL0]
  have hL3 : 24 * L ^ 2 ≤ L ^ 3 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hL) (sq_nonneg L)]
  have hD9 : (D : ℝ) ≤ 9 * L := by linarith only [hDu, hL]
  have hD2 : (D : ℝ) ^ 2 ≤ Real.sqrt x := calc
    (D : ℝ) ^ 2 ≤ (9 * L) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hD9 2
    _ ≤ 40 * L ^ 3 := by nlinarith only [hL3, sq_nonneg L]
    _ ≤ _ := hc
  refine ⟨hL, hD3, hD, ?_, ?_, ?_⟩
  · intro d hd hdD
    have hd0 : 0 < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    have hd2 : (d : ℝ) ≤ (D : ℝ) ^ 2 := by exact_mod_cast hdD
    have hdl : Real.log (d : ℝ) ≤ L / 2 := by
      simpa only [Real.log_sqrt hx0.le] using Real.log_le_log hd0 (hd2.trans hD2)
    have hπ8 : (24 : ℝ) ≤ 8 * Real.pi := by linarith only [Real.pi_gt_three]
    have hπ2 : (6 : ℝ) ≤ 2 * Real.pi := by linarith only [Real.pi_gt_three]
    have hA : L ^ 2 / (8 * Real.pi) ≤ L ^ 2 / 24 :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) hπ8
    have hB : Real.log (d : ℝ) * L / (2 * Real.pi) ≤ (L / 2) * L / 6 := calc
      _ ≤ (L / 2) * L / (2 * Real.pi) := by gcongr
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by norm_num) hπ2
    change Real.sqrt x * (L ^ 2 / (8 * Real.pi) + Real.log (d : ℝ) * L / (2 * Real.pi) +
      (3 / 4 : ℝ) * L + (1 / 2 : ℝ) * Real.log (d : ℝ)) ≤ Real.sqrt x * L ^ 2 / 6
    rw [mul_div_assoc (Real.sqrt x) (L ^ 2) 6]
    apply mul_le_mul_of_nonneg_left _ hs.le
    nlinarith only [hA, hB, hdl, hL2]
  · change L ≤ Real.sqrt x * L ^ 2 / 6
    have h := mul_le_mul_of_nonneg_right hs1 (sq_nonneg L)
    linarith only [h, hL2, hL]
  · have hmul := mul_le_mul_of_nonneg_right hDu.le (sq_nonneg L)
    have hpoly : ((D : ℝ) + 1) * L ^ 2 / 6 + 2 * L < 40 * L ^ 3 / 24 := by
      nlinarith only [hmul, hL2, hL3, hL]
    have hlast : ((D : ℝ) + 1) * L ^ 2 / 6 + 2 * L < Real.sqrt x / 24 :=
      hpoly.trans_le (div_le_div_of_nonneg_right hc (by norm_num))
    calc
      ((D : ℝ) + 1) * (Real.sqrt x * L ^ 2 / 6) + 2 * Real.sqrt x * L =
          Real.sqrt x * (((D : ℝ) + 1) * L ^ 2 / 6 + 2 * L) := by ring
      _ < Real.sqrt x * (Real.sqrt x / 24) := mul_lt_mul_of_pos_left hlast hs
      _ = x / 24 := by rw [← mul_div_assoc, Real.mul_self_sqrt hx0.le]

end HathiSqfree

namespace HathiSqfree

open Finset

private noncomputable def psiClass (n d a : ℕ) : ℝ :=
  ∑ k ∈ (Icc 1 n).filter (fun k => Nat.ModEq d k a), ArithmeticFunction.vonMangoldt k

private theorem prime_power_loss {n : ℕ} (hn : 1 ≤ n) (d a : ℕ) :
    theta n d a ≤ psiClass n d a ∧
      psiClass n d a ≤ theta n d a + 2 * Real.sqrt n * Real.log n := by
  classical
  let T := Icc 1 n
  let S := T.filter (fun k => Nat.ModEq d k a)
  let w := ArithmeticFunction.vonMangoldt
  have hprime : (∑ k ∈ S.filter Nat.Prime, w k) = theta n d a := by
    have heq : S.filter Nat.Prime = T.filter (fun k => k.Prime ∧ Nat.ModEq d k a) := by
      ext k
      simp only [S, mem_filter]
      tauto
    rw [heq]
    exact sum_congr rfl fun k hk => ArithmeticFunction.vonMangoldt_apply_prime (mem_filter.mp hk).2.1
  have hsplit := sum_filter_add_sum_filter_not S Nat.Prime (fun k => w k)
  change _ + _ = psiClass n d a at hsplit
  rw [hprime] at hsplit
  have hnn : 0 ≤ ∑ k ∈ S.filter (fun k => ¬ k.Prime), w k :=
    sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
  have hsub : S.filter (fun k => ¬ k.Prime) ⊆ T.filter (fun k => ¬ k.Prime) := by
    intro k hk
    obtain ⟨hkS, hkP⟩ := mem_filter.mp hk
    exact mem_filter.mpr ⟨(mem_filter.mp hkS).1, hkP⟩
  have hle := sum_le_sum_of_subset_of_nonneg (f := fun k => w k) hsub
    (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
  have hI : T = Ioc 0 n := Icc_succ_left_eq_Ioc 0 n
  have hpsi : (∑ k ∈ T, w k) = Chebyshev.psi n := by
    rw [hI, Chebyshev.psi, Nat.floor_natCast]
  have htheta : (∑ k ∈ T.filter Nat.Prime, w k) = Chebyshev.theta n := by
    rw [hI, Chebyshev.theta, Nat.floor_natCast]
    exact sum_congr rfl fun k hk => ArithmeticFunction.vonMangoldt_apply_prime (mem_filter.mp hk).2
  have htotal := sum_filter_add_sum_filter_not T Nat.Prime (fun k => w k)
  rw [hpsi, htheta] at htotal
  have hbound := (abs_le.mp (Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log
    (x := (n : ℝ)) (by exact_mod_cast hn))).2
  constructor <;> linarith

private theorem theta_nonunit {n r : ℕ} (hr : r.Prime) (hrn : r ∣ n) :
    theta n (r ^ 2) n ≤ Real.log n := by
  classical
  let S := (Icc 1 n).filter (fun p => p.Prime ∧ Nat.ModEq (r ^ 2) p n)
  have hsub : S ⊆ {r} := by
    intro p hp
    obtain ⟨_, hprime, heq⟩ := mem_filter.mp hp
    have hdiv : r ∣ p := (heq.dvd_iff (dvd_pow_self r (by decide : 2 ≠ 0))).mpr hrn
    exact mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hr hprime).mp hdiv).symm
  by_cases hS : S.Nonempty
  · obtain ⟨p,hp⟩ := hS
    have hpn := (mem_Icc.mp (mem_filter.mp hp).1).2
    have hpr := mem_singleton.mp (hsub hp)
    have hle : (∑ k ∈ S, Real.log (k : ℝ)) ≤ ∑ k ∈ ({r} : Finset ℕ), Real.log (k : ℝ) :=
      sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => Real.log_natCast_nonneg k)
    rw [sum_singleton] at hle
    apply hle.trans
    exact Real.log_le_log (by exact_mod_cast hr.pos) (by exact_mod_cast (hpr ▸ hpn : r ≤ n))
  · change (∑ k ∈ S, _) ≤ _
    rw [Finset.not_nonempty_iff_eq_empty.mp hS, sum_empty]
    exact Real.log_natCast_nonneg n

private theorem small_square_sum {n D : ℕ} {E : ℝ} (hn : 1 ≤ n) (hE : Real.log n ≤ E)
    (hbound : ∀ r ∈ (Icc 3 D).filter Nat.Prime, Nat.Coprime n (r^2) →
      psiClass n (r^2) n ≤ (n : ℝ) / ((r ^ 2).totient : ℝ) + E) :
    (∑ r ∈ (Icc 3 D).filter Nat.Prime, theta n (r^2) n) ≤ (n : ℝ) / 3 + D * E := by
  classical
  let P := (Icc 3 D).filter Nat.Prime
  let f := fun r : ℕ => (1 : ℝ) / ((r : ℝ) * ((r : ℝ) - 1))
  have heach (r : ℕ) (hrP : r ∈ P) : theta n (r^2) n ≤ (n : ℝ) * f r + E := by
    have hr := (mem_filter.mp hrP).2
    have hr3 := (mem_Icc.mp (mem_filter.mp hrP).1).1
    have hr1 : 1 ≤ r := by omega
    by_cases h : r ∣ n
    · have hnon : 0 ≤ (n : ℝ) * f r := by
        dsimp [f]
        have : (1 : ℝ) ≤ r := by exact_mod_cast hr1
        positivity
      linarith [theta_nonunit hr h]
    · have hc : Nat.Coprime n (r ^ 2) := (hr.coprime_iff_not_dvd.mpr h).symm.pow_right 2
      have hb := (prime_power_loss hn (r ^ 2) n).1.trans (hbound r hrP hc)
      have hphi : (r ^ 2).totient = r * (r - 1) := by
        simpa only [pow_one] using Nat.totient_prime_pow_succ hr 1
      rw [hphi, Nat.cast_mul, Nat.cast_sub hr1, Nat.cast_one] at hb
      simpa only [f, div_eq_mul_inv, one_mul] using hb
  have hcard : P.card ≤ D := by
    have h := (card_le_card (filter_subset Nat.Prime (Icc 3 D)))
    simp only [Nat.card_Icc] at h
    change ((Icc 3 D).filter Nat.Prime).card ≤ D
    omega
  have hE0 := (Real.log_natCast_nonneg n).trans hE
  calc
    (∑ r ∈ P, theta n (r^2) n) ≤ ∑ r ∈ P, ((n : ℝ) * f r + E) := sum_le_sum heach
    _ = (n : ℝ) * (∑ r ∈ P, f r) + (P.card : ℝ) * E := by
      rw [sum_add_distrib, mul_sum, sum_const, nsmul_eq_mul]
    _ ≤ (n : ℝ) * (1 / 3) + D * E := add_le_add
      (mul_le_mul_of_nonneg_left (prime_sq_recip_sum_le D) (Nat.cast_nonneg _))
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hE0)
    _ = (n : ℝ) / 3 + D * E := by ring

private def goodClass (n : ℕ) : ℕ := if Nat.ModEq 4 n 1 then 3 else 1

private theorem good_class_spec (n : ℕ) : Nat.Coprime (goodClass n) 4 ∧ ¬ Nat.ModEq 4 n (goodClass n) := by
  unfold goodClass
  split_ifs with h
  · refine ⟨by decide, fun h3 => ?_⟩
    exact (by decide : ¬ Nat.ModEq 4 1 3) (h.symm.trans h3)
  · exact ⟨by decide, h⟩

theorem large_range {n : ℕ} (hn : 2^40 ≤ n)
    (hap : ∀ d a : ℕ, 3 ≤ d → Nat.Coprime a d →
      |(∑ k ∈ (Icc 1 n).filter (fun k => Nat.ModEq d k a), ArithmeticFunction.vonMangoldt k) -
        (n : ℝ) / (d.totient : ℝ)| ≤ Real.sqrt n *
        ((Real.log n)^2 / (8 * Real.pi) + Real.log d * Real.log n / (2 * Real.pi) +
          (3/4 : ℝ) * Real.log n + (1/2 : ℝ) * Real.log d)) :
    ∃ p q : ℕ, p.Prime ∧ Squarefree q ∧ n = p + q := by
  classical
  let L := Real.log (n : ℝ)
  let D : ℕ := ⌈8 * L⌉₊
  let E := Real.sqrt n * L^2 / 6
  obtain ⟨hL, hD, hLD, hGM, hE, herr⟩ := numerical_budget (x := (n : ℝ)) (by exact_mod_cast hn)
  change 3 ≤ D at hD
  change 8 * L ≤ (D : ℝ) at hLD
  change L ≤ E at hE
  change ((D : ℝ) + 1) * E + 2 * Real.sqrt n * L < (n : ℝ) / 24 at herr
  have hn1 : 1 ≤ n := by omega
  have hgm (d a : ℕ) (hd : 3 ≤ d) (hdD : d ≤ D ^ 2) (ha : Nat.Coprime a d) :
      |psiClass n d a - (n : ℝ) / (d.totient : ℝ)| ≤ E :=
    (hap d a hd ha).trans (hGM d hd hdD)
  obtain ⟨hb, hneq⟩ := good_class_spec n
  have h4 : 4 ≤ D^2 := by nlinarith [sq_nonneg (D : ℤ)]
  have hlo := (abs_le.mp (hgm 4 (goodClass n) (by decide) h4 hb)).1
  rw [show Nat.totient 4 = 2 by decide, Nat.cast_ofNat] at hlo
  have hpowers := (prime_power_loss hn1 4 (goodClass n)).2
  have hsum := small_square_sum (D := D) hn1 hE (by
    intro r hr hc
    obtain ⟨hrI, _⟩ := mem_filter.mp hr
    obtain ⟨hr3, hrD⟩ := mem_Icc.mp hrI
    have hrSq : 3 ≤ r^2 := by nlinarith
    exact sub_le_iff_le_add'.mp (abs_le.mp (hgm (r^2) n hrSq (Nat.pow_le_pow_left hrD 2) hc)).2)
  have htail : (n : ℝ) / D * L ≤ (n : ℝ) / 8 := by
    have hpos : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
    rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
    nlinarith [mul_le_mul_of_nonneg_left hLD (Nat.cast_nonneg n)]
  by_contra hbad
  have hc := sieve_cover (n := n) (D := D) (by omega) (by omega) hneq hbad
  change theta n 4 (goodClass n) ≤ _ + (n : ℝ) / D * L at hc
  change psiClass n 4 (goodClass n) ≤ theta n 4 (goodClass n) + 2 * Real.sqrt n * L at hpowers
  linarith

end HathiSqfree

private theorem prime_add_squarefree : (by
    classical
    exact ∀ n : ℕ, 2 < n → ∃ p q : ℕ, p.Prime ∧ Squarefree q ∧ n = p + q) := by
  intro n hn
  by_cases h : n ≤ 2 ^ 40
  · exact HathiSqfree.finite_range hn h
  apply HathiSqfree.large_range (by omega : 2 ^ 40 ≤ n)
  intro d a hd ha
  have hn100 : 100 ≤ n := by omega
  simpa only [Nat.floor_natCast] using Conjectures.Goldbach.GmUnsmoothPsiAp
    LFunction_ne_zero_of_half_lt_re (n : ℝ) d a (by exact_mod_cast hn100) hd ha

theorem Conjectures.Goldbach.Estermann1931Dudek2017PrimePlusSquarefree : (letI := Classical.propDecidable;
∀ n : ℕ, 3 ≤ n →
  ∃ p s : ℕ, Nat.Prime p ∧ 1 ≤ s ∧ Squarefree s ∧ p + s = n) := by
  intro n hn
  obtain ⟨p, s, hp, hs, hsum⟩ := prime_add_squarefree n hn
  exact ⟨p, s, hp, Nat.one_le_iff_ne_zero.mpr hs.ne_zero, hs, hsum.symm⟩
