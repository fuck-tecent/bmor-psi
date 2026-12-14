import Mathlib
import Conjectures.Goldbach.OaiDec12B02Abc


/-
Copyright 2026 Yao Xu, author of cadamcat/catalan-lean4. Licensed under Apache-2.0.
The mathematical proof is due to Preda Mihăilescu and follows Yuri Bilu’s exposition.
Ported from cadamcat/catalan-lean4 at 7088db731e4c3e30f865ab0cb6d7c7b361571249.
The class field theory, valued field theory and Galois cohomology sources are copyright
2026 Naganori Yamaguchi, assisted by OpenAI Codex. The upstream repository is
n-yamaguchi-0729/ClassFieldTheory, originally at 2930b56f4b5c33ddab9ef91a45a4811d6f7a683f
and ported by the Catalan project from 7713795234690681b4406ae198b07aa95e82716a.
The present version groups source modules, updates proofs for the 4.36.0 toolchain,
and uses the attribution and Apache License 2.0 in the project distribution.
The source modules DigitValuation and ClassReduction acknowledge xroblot/SKW at
4db8676808a63d892a8f36ead11308ca8dd58520.
https://github.com/cadamcat/catalan-lean4/blob/7088db731e4c3e30f865ab0cb6d7c7b361571249/LICENSE
https://github.com/cadamcat/catalan-lean4/blob/7088db731e4c3e30f865ab0cb6d7c7b361571249/NOTICE
https://github.com/cadamcat/catalan-lean4/blob/7088db731e4c3e30f865ab0cb6d7c7b361571249/THIRD_PARTY.md

Upstream NOTICE (paths refer to the original release)

catalan-lean4
Copyright 2026 Yao Xu

This project includes fixed source files from
n-yamaguchi-0729/ClassFieldTheory at commit
2930b56f4b5c33ddab9ef91a45a4811d6f7a683f.
They are modified for v4.35.0-rc3 and the module system; each
changed file carries a notice, and THIRD_PARTY.md records the changes.
They remain under the Apache License 2.0; the upstream repository
provides no NOTICE file.
See vendor/ClassFieldTheory/LICENSE and THIRD_PARTY.md.
The repository root LICENSE includes the Apache License 2.0.
-/



-- Extracted the classical exponent two cases from Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.
-- Books 001, 104 to 107 and 110. Shortened KoChao to its exponent conclusion.
-- Catalan.Cassels.PowerFactors
section
namespace Catalan

lemma int_eq_odd_pow_of_natAbs_eq_pow (n : ℕ) (hn : Odd n)
    (z : ℤ) (r : ℕ) (h : z.natAbs = r ^ n) :
    ∃ a : ℤ, z = a ^ n := by
  have habs : |z| = (r : ℤ) ^ n := by
    simpa only [Int.natCast_natAbs, Nat.cast_pow] using
      congrArg (fun k : ℕ => (k : ℤ)) h
  by_cases hz : 0 ≤ z
  · exact ⟨r, by simpa only [abs_of_nonneg hz] using habs⟩
  · refine ⟨-(r : ℤ), ?_⟩
    rw [hn.neg_pow]
    rw [abs_of_neg (lt_of_not_ge hz)] at habs
    omega

lemma cassels_coprime_power_factors (n : ℕ) (hn : Odd n)
    (A B C : ℤ) (hA : A ≠ 0) (hB : B ≠ 0)
    (hg : Int.gcd A B = 1) (h : A * B = C ^ n) :
    ∃ a b : ℤ, A = a ^ n ∧ B = b ^ n := by
  have hnat : A.natAbs * B.natAbs = C.natAbs ^ n := by
    simpa only [Int.natAbs_mul, Int.natAbs_pow] using congrArg Int.natAbs h
  have hgNat : IsUnit (GCDMonoid.gcd A.natAbs B.natAbs) := by
    change IsUnit (Nat.gcd A.natAbs B.natAbs)
    change Int.gcd A B = 1 at hg
    rw [show Nat.gcd A.natAbs B.natAbs = 1 from hg]
    exact isUnit_one
  obtain ⟨a, ha⟩ := exists_eq_pow_of_mul_eq_pow hgNat hnat
  have hgNat' : IsUnit (GCDMonoid.gcd B.natAbs A.natAbs) := by
    simpa only [gcd_comm] using hgNat
  obtain ⟨b, hb⟩ := exists_eq_pow_of_mul_eq_pow hgNat' (by
    simpa only [Nat.mul_comm] using hnat)
  obtain ⟨a', ha'⟩ := int_eq_odd_pow_of_natAbs_eq_pow n hn A a ha
  obtain ⟨b', hb'⟩ := int_eq_odd_pow_of_natAbs_eq_pow n hn B b hb
  exact ⟨a', b', ha', hb'⟩


end Catalan
end


-- Catalan.Cassels.Defs
section
open scoped BigOperators

namespace Catalan

def casselsCyclo (n : ℕ) (x : ℤ) : ℤ :=
  ∑ i ∈ Finset.range n, x ^ i

lemma int_pow_sub_one_factor (n : ℕ) (x : ℤ) :
    x ^ n - 1 = (x - 1) * casselsCyclo n x := by
  exact (mul_geom_sum x n).symm

lemma cassels_cyclo_sub_dvd (n : ℕ) (x : ℤ) :
    x - 1 ∣ casselsCyclo n x - (n : ℤ) := by
  induction n with
  | zero =>
      simp only [casselsCyclo, Finset.range_zero, Finset.sum_empty,
        Nat.cast_zero, sub_zero]
      exact dvd_zero _
  | succ n ih =>
      have he : casselsCyclo (n + 1) x - ((n + 1 : ℕ) : ℤ) =
          (casselsCyclo n x - (n : ℤ)) + (x ^ n - 1) := by
        simp only [casselsCyclo, Finset.sum_range_succ, Nat.cast_add,
          Nat.cast_one]
        ring
      rw [he]
      exact dvd_add ih (sub_one_dvd_pow_sub_one x n)

lemma gcd_x_sub_one_cyclotomic (p : ℕ) (hp : p.Prime) (x : ℤ) :
    Int.gcd (x - 1) (casselsCyclo p x) = 1 ∨
      Int.gcd (x - 1) (casselsCyclo p x) = p := by
  let g : ℕ := Int.gcd (x - 1) (casselsCyclo p x)
  have hgx : (g : ℤ) ∣ x - 1 := Int.gcd_dvd_left _ _
  have hgs : (g : ℤ) ∣ casselsCyclo p x := Int.gcd_dvd_right _ _
  have hgd : (g : ℤ) ∣ casselsCyclo p x - (p : ℤ) :=
    dvd_trans hgx (cassels_cyclo_sub_dvd p x)
  have hgp : (g : ℤ) ∣ (p : ℤ) := by
    have ht := dvd_sub hgs hgd
    have he : casselsCyclo p x - (casselsCyclo p x - (p : ℤ)) = p := by ring
    rwa [he] at ht
  have hgpN : g ∣ p := by exact_mod_cast hgp
  exact (Nat.dvd_prime hp).mp hgpN

lemma cassels_prime_dvd_of_dvd_pow (p : ℕ) (hp : p.Prime)
    (a : ℤ) (n : ℕ) (h : (p : ℤ) ∣ a ^ n) : (p : ℤ) ∣ a := by
  exact (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow h

lemma cassels_bad_factor (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hq2 : q ≠ 2) (x y : ℤ) (hy : y ≠ 0)
    (h : x ^ p = y ^ q + 1) (hpy : ¬ (p : ℤ) ∣ y) :
    ∃ a : ℤ, a ≠ 0 ∧ x - 1 = a ^ q := by
  have hprod : (x - 1) * casselsCyclo p x = y ^ q := by
    rw [← int_pow_sub_one_factor p x]
    linarith
  have hA : x - 1 ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hprod
    exact (pow_ne_zero q hy) hprod.symm
  have hB : casselsCyclo p x ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hprod
    exact (pow_ne_zero q hy) hprod.symm
  have hg : Int.gcd (x - 1) (casselsCyclo p x) = 1 := by
    rcases gcd_x_sub_one_cyclotomic p hp x with hg | hg
    · exact hg
    · exfalso
      have hpA : (p : ℤ) ∣ x - 1 := by
        have ht := Int.gcd_dvd_left (x - 1) (casselsCyclo p x)
        rwa [hg] at ht
      have hpPow : (p : ℤ) ∣ y ^ q := by
        rw [← hprod]
        exact dvd_mul_of_dvd_left hpA _
      exact hpy (cassels_prime_dvd_of_dvd_pow p hp y q hpPow)
  obtain ⟨a, b, ha, hb⟩ := cassels_coprime_power_factors q
    (hq.odd_of_ne_two hq2) (x - 1) (casselsCyclo p x) y hA hB hg hprod
  refine ⟨a, ?_, ha⟩
  intro ha0
  rw [ha0, zero_pow hq.ne_zero] at ha
  exact hA ha

lemma cassels_consecutive_gap (n : ℕ) (z : ℤ) (hz : 1 ≤ z) :
    (n : ℤ) ≤ (z + 1) ^ n - z ^ n := by
  have hpow : ∀ k : ℕ, (1 : ℤ) ≤ z ^ k := by
    intro k
    induction k with
    | zero => simp only [pow_zero, le_refl]
    | succ k ih =>
        rw [pow_succ]
        have hm := mul_le_mul_of_nonneg_right ih (show 0 ≤ z by omega)
        nlinarith
  induction n with
  | zero => norm_num
  | succ n ih =>
      have hm := mul_le_mul_of_nonneg_left ih (show 0 ≤ z + 1 by omega)
      have hnz : 0 ≤ (n : ℤ) * z :=
        mul_nonneg (Nat.cast_nonneg n) (by omega)
      have hzpow := hpow n
      rw [pow_succ, pow_succ, Nat.cast_succ]
      nlinarith

end Catalan
end
-- Catalan.Classical.Euler.Arithmetic
section
namespace Catalan.Euler

lemma sq_of_nonneg_coprime_product (a b c : ℤ) (ha : 0 ≤ a)
    (hab : IsCoprime a b) (h : a * b = c ^ 2) :
    ∃ r : ℤ, 0 ≤ r ∧ a = r ^ 2 := by
  obtain ⟨r, hr | hr⟩ := Int.sq_of_isCoprime hab h
  · exact ⟨|r|, abs_nonneg r, by simpa only [sq_abs] using hr⟩
  · exact ⟨0, le_rfl, by nlinarith [sq_nonneg r]⟩

end Catalan.Euler
end
-- Catalan.Classical.Lebesgue.Binomial
section
namespace Catalan.Lebesgue
open scoped BigOperators

private def gaussianRe : GaussianInt →+ ℤ where
  toFun z := z.re
  map_zero' := rfl
  map_add' _ _ := rfl

lemma gaussian_imag_pow_even (v : ℤ) (j : ℕ) :
    (⟨0, v⟩ : GaussianInt) ^ (2 * j) = (((-1 : ℤ) ^ j * v ^ (2 * j) : ℤ) : GaussianInt) := by
  have hsq : (⟨0, v⟩ : GaussianInt) ^ 2 = ((-v ^ 2 : ℤ) : GaussianInt) := by
    ext <;> simp [pow_two, Zsqrtd.re_mul, Zsqrtd.im_mul]
  rw [pow_mul, hsq, ← Int.cast_pow]
  congr 1
  rw [neg_pow, pow_mul]

lemma gaussian_imag_pow_odd_re (v : ℤ) (j : ℕ) :
    ((⟨0, v⟩ : GaussianInt) ^ (2 * j + 1)).re = 0 := by
  rw [pow_succ, gaussian_imag_pow_even]
  simp only [Zsqrtd.re_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast, mul_zero, zero_mul, add_zero]

lemma gaussian_imag_pow_re (v : ℤ) (k : ℕ) :
    ((⟨0, v⟩ : GaussianInt) ^ k).re =
      if Even k then (-1 : ℤ) ^ (k / 2) * v ^ k else 0 := by
  rcases Nat.even_or_odd k with he | ho
  · obtain ⟨j, hj⟩ := he
    have hk : k = 2 * j := by omega
    rw [hk, gaussian_imag_pow_even, if_pos (even_two_mul j)]
    have hd : 2 * j / 2 = j := by omega
    simp only [Zsqrtd.re_intCast, hd]
  · obtain ⟨j, hj⟩ := ho
    have hk : k = 2 * j + 1 := by omega
    rw [hk, gaussian_imag_pow_odd_re, if_neg (by
      intro hEven
      obtain ⟨t, ht⟩ := hEven
      omega : ¬Even (2 * j + 1))]

lemma gaussian_re_binomial (v : ℤ) (p : ℕ) :
    ((⟨1, v⟩ : GaussianInt) ^ p).re =
      ∑ j ∈ Finset.range (p / 2 + 1), (-1 : ℤ) ^ j * (p.choose (2 * j) : ℤ) * v ^ (2 * j) := by
  classical
  have hz : (⟨1, v⟩ : GaussianInt) = (⟨0, v⟩ : GaussianInt) + 1 := by ext <;> simp
  have hfull : ((⟨1, v⟩ : GaussianInt) ^ p).re =
      ∑ k ∈ Finset.range (p + 1), ((⟨0, v⟩ : GaussianInt) ^ k).re * (p.choose k : ℤ) := by
    change gaussianRe ((⟨1, v⟩ : GaussianInt) ^ p) = _
    rw [hz, add_pow, map_sum]
    apply Finset.sum_congr rfl
    intro k _
    change (((⟨0, v⟩ : GaussianInt) ^ k * (1 : GaussianInt) ^ (p - k) * (p.choose k : GaussianInt))).re = _
    simp
  rw [hfull]
  have hfiltered :
      (∑ k ∈ Finset.range (p + 1), ((⟨0, v⟩ : GaussianInt) ^ k).re * (p.choose k : ℤ)) =
      ∑ k ∈ (Finset.range (p + 1)).filter Even,
        (-1 : ℤ) ^ (k / 2) * v ^ k * (p.choose k : ℤ) := by
    simp only [Finset.sum_filter, gaussian_imag_pow_re, ite_mul, zero_mul]
  rw [hfiltered]
  symm
  refine Finset.sum_bij (fun j _ => 2 * j) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
    exact ⟨by omega, even_two_mul j⟩
  · intro i hi j hj hij
    omega
  · intro k hk
    obtain ⟨hklt, j, hj⟩ := Finset.mem_filter.mp hk
    refine ⟨j, ?_, ?_⟩
    · simp only [Finset.mem_range] at hklt ⊢
      omega
    · omega
  · intro j _
    have hj : 2 * j / 2 = j := by omega
    rw [hj]
    ring

end Catalan.Lebesgue
end


-- Catalan.Classical.Lebesgue.Orders
section
namespace Catalan.Lebesgue

lemma lebesgue_even_term_order
    (p j : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (hj : 2 ≤ j) (hjp : 2 * j ≤ p)
    (v : ℤ) (hv : Even v) (hv0 : v ≠ 0) :
    emultiplicity (2 : ℤ) ((p.choose 2 : ℤ) * v ^ 2) <
      emultiplicity (2 : ℤ) ((p.choose (2 * j) : ℤ) * v ^ (2 * j)) := by
  let twoPrime : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hp3 : 3 ≤ p := Nat.succ_le_of_lt (lt_of_le_of_ne hp.two_le (Ne.symm hp2))
  have hj0 : j ≠ 0 := by omega
  have hjodd0 : 2 * j - 1 ≠ 0 := by omega
  have hchoose0 : p.choose 2 ≠ 0 := Nat.choose_ne_zero (le_trans (by decide : 2 ≤ 3) hp3)
  have hchoosej0 : p.choose (2 * j) ≠ 0 := Nat.choose_ne_zero hjp
  have hchooseTail0 : (p - 2).choose (2 * j - 2) ≠ 0 := Nat.choose_ne_zero (by omega)
  have hchoose2 : (2 * j).choose 2 = j * (2 * j - 1) := by
    rw [Nat.choose_two_right]
    calc
      2 * j * (2 * j - 1) / 2 = (j * (2 * j - 1) * 2) / 2 := by congr 1; ring
      _ = j * (2 * j - 1) := Nat.mul_div_cancel _ (by decide)
  have hbin : p.choose (2 * j) * (j * (2 * j - 1)) =
      p.choose 2 * (p - 2).choose (2 * j - 2) := by
    simpa only [hchoose2] using (Nat.choose_mul (n := p) (k := 2 * j) (s := 2) (by omega))
  have hodd : multiplicity 2 (2 * j - 1) = 0 :=
    padicValNat.eq_zero_of_not_dvd (by omega)
  have horder : multiplicity 2 (p.choose (2 * j)) + multiplicity 2 j =
      multiplicity 2 (p.choose 2) + multiplicity 2 ((p - 2).choose (2 * j - 2)) := by
    have hh := congrArg (multiplicity 2) hbin
    rw [padicValNat.mul hchoosej0 (mul_ne_zero hj0 hjodd0),
      padicValNat.mul hj0 hjodd0, hodd, add_zero,
      padicValNat.mul hchoose0 hchooseTail0] at hh
    exact hh
  have hjorder : multiplicity 2 j < 2 * j - 2 :=
    ((padicValNat_le_nat_log j).trans_lt (Nat.log_lt_self 2 hj0)).trans_le (by omega)
  have hvabs0 : v.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hv0
  have hvorder : 1 ≤ multiplicity 2 v.natAbs :=
    one_le_padicValNat_of_dvd hvabs0 (even_iff_two_dvd.mp hv.natAbs)
  have hmain : multiplicity 2 (p.choose 2 * v.natAbs ^ 2) <
      multiplicity 2 (p.choose (2 * j) * v.natAbs ^ (2 * j)) := by
    rw [padicValNat.mul hchoose0 (pow_ne_zero _ hvabs0),
      padicValNat.mul hchoosej0 (pow_ne_zero _ hvabs0),
      padicValNat.pow, padicValNat.pow]
    have hjadd : (2 * j - 2) + 2 = 2 * j := by omega
    have hmul : 2 * j - 2 ≤ (2 * j - 2) * multiplicity 2 v.natAbs := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left (2 * j - 2) hvorder
    have hdist : (2 * j - 2) * multiplicity 2 v.natAbs +
        2 * multiplicity 2 v.natAbs = 2 * j * multiplicity 2 v.natAbs := by
      rw [← Nat.add_mul, hjadd]
    omega
  have hA := Int.emultiplicity_natAbs 2 ((p.choose 2 : ℤ) * v ^ 2)
  have hB := Int.emultiplicity_natAbs 2 ((p.choose (2 * j) : ℤ) * v ^ (2 * j))
  norm_num only [Nat.cast_ofNat] at hA hB
  rw [← hA, ← hB]
  simp only [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_pow]
  rw [← padicValNat_eq_emultiplicity (mul_ne_zero hchoose0 (pow_ne_zero _ hvabs0)),
    ← padicValNat_eq_emultiplicity (mul_ne_zero hchoosej0 (pow_ne_zero _ hvabs0))]
  exact_mod_cast hmain

lemma int_sum_ne_zero_of_unique_min_order
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (i : ι) (hi : i ∈ s)
    (f : ι → ℤ) (hfi : f i ≠ 0)
    (hmin : ∀ j ∈ s, j ≠ i →
      emultiplicity (2 : ℤ) (f i) < emultiplicity (2 : ℤ) (f j)) :
    ∑ j ∈ s, f j ≠ 0 := by
  let twoPrime : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hfin : emultiplicity (2 : ℤ) (f i) < ⊤ :=
    emultiplicity_lt_top.mpr (padicValRat.finite_int_prime_iff.mpr hfi)
  have hsum : ∀ t : Finset ι,
      (∀ j ∈ t, emultiplicity (2 : ℤ) (f i) < emultiplicity (2 : ℤ) (f j)) →
        emultiplicity (2 : ℤ) (f i) < emultiplicity (2 : ℤ) (∑ j ∈ t, f j) := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      intro _
      simpa only [Finset.sum_empty, emultiplicity_zero] using hfin
    | @insert j t hjt ih =>
      intro ht
      rw [Finset.sum_insert hjt]
      apply lt_of_lt_of_le _ min_le_emultiplicity_add
      apply lt_min
      · exact ht j (Finset.mem_insert_self _ _)
      · exact ih (fun k hk => ht k (Finset.mem_insert_of_mem hk))
  have htail := hsum (s.erase i) (fun j hj =>
    hmin j (Finset.mem_erase.mp hj).2 (Finset.mem_erase.mp hj).1)
  have heq : emultiplicity (2 : ℤ) (∑ j ∈ s, f j) = emultiplicity (2 : ℤ) (f i) := by
    rw [← Finset.sum_erase_add _ _ hi]
    exact emultiplicity_add_of_gt htail
  intro hz
  rw [hz, emultiplicity_zero] at heq
  exact (ne_of_lt hfin) heq.symm

end Catalan.Lebesgue
end



-- Catalan.Classical.KoChao.Inequalities
section
namespace Catalan.KoChao

lemma integer_square_gap (b c : ℤ) (h : b ^ 2 ≠ c ^ 2) :
    2 * |b| - 1 ≤ |b ^ 2 - c ^ 2| := by
  have hne : |b| ≠ |c| := by
    intro he
    apply h
    calc
      b ^ 2 = |b| ^ 2 := (sq_abs b).symm
      _ = |c| ^ 2 := by rw [he]
      _ = c ^ 2 := sq_abs c
  have hb := abs_nonneg b
  have hc := abs_nonneg c
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hm : 0 ≤ (|c| - |b| - 1) * (|c| + |b| + 1) :=
      mul_nonneg (by omega) (by omega)
    have hsq : b ^ 2 ≤ c ^ 2 := by nlinarith [sq_abs b, sq_abs c]
    rw [abs_of_nonpos (by omega : b ^ 2 - c ^ 2 ≤ 0)]
    nlinarith [sq_abs b, sq_abs c]
  · have hm : 0 ≤ (|b| - |c| - 1) * (|b| + |c| - 1) :=
      mul_nonneg (by omega) (by omega)
    have hsq : c ^ 2 ≤ b ^ 2 := by nlinarith [sq_abs b, sq_abs c]
    rw [abs_of_nonneg (by omega : 0 ≤ b ^ 2 - c ^ 2)]
    nlinarith [sq_abs b, sq_abs c]

lemma oriented_factor_abs_lt
    (q : ℕ) (hq : 5 ≤ q) (z a b : ℤ) (hb : b ≠ 0)
    (hminus : z - 1 = 2 ^ (q - 1) * a ^ q)
    (hplus : z + 1 = 2 * b ^ q) : |a| < |b| := by
  have h2 : (16 : ℤ) ≤ 2 ^ (q - 1) := by
    calc
      (16 : ℤ) = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ (q - 1) := by
        have hq4 : 4 ≤ q - 1 := by omega
        exact pow_le_pow_right₀ (by norm_num) hq4
  have haPow : 2 ^ (q - 1) * |a| ^ q = |z - 1| := by
    rw [hminus, abs_mul, abs_pow, abs_pow]
    norm_num
  have hbPow : 2 * |b| ^ q = |z + 1| := by
    rw [hplus, abs_mul, abs_pow]
    norm_num
  have hbpos : 0 < |b| ^ q := pow_pos (abs_pos.mpr hb) q
  have hz1 : 1 ≤ |z + 1| := by omega
  have htri : |z - 1| ≤ |z + 1| + 2 := by
    calc
      |z - 1| = |(z + 1) + (-2)| := by congr 1; ring
      _ ≤ |z + 1| + |(-2 : ℤ)| := abs_add_le _ _
      _ = |z + 1| + 2 := by norm_num
  have hscaled := mul_le_mul_of_nonneg_right h2 (pow_nonneg (abs_nonneg a) q)
  have hpow : |a| ^ q < |b| ^ q := by nlinarith
  by_contra! hab
  have hpow' : |b| ^ q ≤ |a| ^ q := by gcongr
  omega

lemma oriented_difference_not_square
    (q : ℕ) (hq : 5 ≤ q) (z a b : ℤ) (ha : a ≠ 0) (hb : b ≠ 0)
    (hminus : z - 1 = 2 ^ (q - 1) * a ^ q)
    (hplus : z + 1 = 2 * b ^ q) : ¬ ∃ c : ℤ, b ^ 2 - 2 * a = c ^ 2 := by
  rintro ⟨c, hc⟩
  have hne : b ^ 2 ≠ c ^ 2 := by intro he; apply ha; omega
  have hgap := integer_square_gap b c hne
  have he : b ^ 2 - c ^ 2 = 2 * a := by omega
  rw [he, abs_mul] at hgap
  norm_num at hgap
  have hlt := oriented_factor_abs_lt q hq z a b hb hminus hplus
  omega

lemma oriented_square_identity
    (q : ℕ) (hq : 0 < q) (z a b : ℤ)
    (hminus : z - 1 = 2 ^ (q - 1) * a ^ q)
    (hplus : z + 1 = 2 * b ^ q) :
    (b ^ 2) ^ q - (2 * a) ^ q = (b ^ q - 2) ^ 2 := by
  have h2pow : (2 : ℤ) ^ q = 2 * 2 ^ (q - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ q from hq), pow_succ]
    ring
  have h2a : (2 * a) ^ q = 4 * b ^ q - 4 := by
    rw [mul_pow, h2pow]
    nlinarith only [hminus, hplus]
  have hb2 : (b ^ 2) ^ q = (b ^ q) ^ 2 := by
    rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  rw [h2a, hb2]
  ring

end Catalan.KoChao
end



-- Catalan.Classical.Lebesgue.Coordinates
section
namespace Catalan.Lebesgue

lemma gaussian_re_dvd_re_pow_odd (z : GaussianInt) (n : ℕ) (hn : Odd n) :
    z.re ∣ (z ^ n).re
 := by
  obtain ⟨k, rfl⟩ := hn
  induction k with
  | zero => simp
  | succ k ih =>
      have he : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
      have hrec : (z ^ (2 * (k + 1) + 1)).re =
          (z ^ (2 * k + 1)).re * (z.re ^ 2 - z.im ^ 2) -
            (z ^ (2 * k + 1)).im * (2 * z.re * z.im) := by
        rw [he, pow_add, pow_two]
        simp only [Zsqrtd.re_mul, Zsqrtd.im_mul]
        ring
      obtain ⟨t, ht⟩ := ih
      rw [hrec, ht]
      refine ⟨t * (z.re ^ 2 - z.im ^ 2) - 2 * (z ^ (2 * k + 1)).im * z.im, ?_⟩
      ring

lemma gaussian_re_pow_mod_four_of_even_im
    (z : GaussianInt) (hz : Even z.im) (n : ℕ) :
    (z ^ n).re ≡ z.re ^ n [ZMOD 4]
 := by
  have him (k : ℕ) : Even (z ^ k).im := by
    induction k with
    | zero => simp
    | succ k ih =>
        rw [pow_succ, Zsqrtd.im_mul]
        exact (hz.mul_left _).add (ih.mul_right _)
  induction n with
  | zero => simp
  | succ n ih =>
      have hcross : (4 : ℤ) ∣ (z ^ n).im * z.im := by
        obtain ⟨r, hr⟩ := (even_iff_two_dvd.mp (him n))
        obtain ⟨s, hs⟩ := (even_iff_two_dvd.mp hz)
        refine ⟨r * s, ?_⟩
        rw [hr, hs]
        ring
      rw [Int.modEq_iff_dvd] at ih ⊢
      simp only [pow_succ, Zsqrtd.re_mul]
      have he : z.re ^ n * z.re -
          ((z ^ n).re * z.re + (-1) * (z ^ n).im * z.im) =
          (z.re ^ n - (z ^ n).re) * z.re + (z ^ n).im * z.im := by ring
      rw [he]
      exact dvd_add (dvd_mul_of_dvd_left ih _) hcross

end Catalan.Lebesgue
end



-- Catalan.Classical.KoChao.Homogeneous
section
open scoped BigOperators
namespace Catalan.KoChao

lemma gcd_sub_homogeneous_sum
    (q : ℕ) (hq : q.Prime) (A B : ℤ) (hcop : IsCoprime A B) :
    Int.gcd (A - B) (∑ i ∈ Finset.range q, A ^ i * B ^ (q - 1 - i)) = 1 ∨
      Int.gcd (A - B) (∑ i ∈ Finset.range q, A ^ i * B ^ (q - 1 - i)) = q := by
  let S : ℤ := ∑ i ∈ Finset.range q, A ^ i * B ^ (q - 1 - i)
  have hcop_sub_B : IsCoprime (A - B) B := by
    rw [show A - B = A + (-1) * B by ring]
    exact (IsCoprime.add_mul_right_left_iff (x := A) (y := B) (z := -1)).2 hcop
  have hg_sub : (Int.gcd (A - B) S : ℤ) ∣ A - B :=
    Int.gcd_dvd_left (A - B) S
  have hg_sum : (Int.gcd (A - B) S : ℤ) ∣ S :=
    Int.gcd_dvd_right (A - B) S
  have hg_B : IsCoprime (Int.gcd (A - B) S : ℤ) B := by
    obtain ⟨u, v, huv⟩ := hcop_sub_B
    obtain ⟨t, ht⟩ := hg_sub
    refine ⟨u * t, v, ?_⟩
    calc
      (u * t) * (Int.gcd (A - B) S : ℤ) + v * B =
          u * ((Int.gcd (A - B) S : ℤ) * t) + v * B := by ring
      _ = u * (A - B) + v * B := by rw [← ht]
      _ = 1 := huv
  have hg_Bpow : IsCoprime (Int.gcd (A - B) S : ℤ) (B ^ (q - 1)) :=
    hg_B.pow_right
  have hg_qpow : (Int.gcd (A - B) S : ℤ) ∣
      (q : ℤ) * B ^ (q - 1) := by
    apply (dvd_geom_sum₂_iff_of_dvd_sub hg_sub).mp
    exact hg_sum
  have hg_q : (Int.gcd (A - B) S : ℤ) ∣ (q : ℤ) := by
    apply hg_Bpow.dvd_of_dvd_mul_left
    simpa only [mul_comm] using hg_qpow
  have hg_nat : Int.gcd (A - B) S ∣ q :=
    Int.natCast_dvd_natCast.mp hg_q
  have hcases := (Nat.dvd_prime hq).mp hg_nat
  simpa only [S] using hcases

end Catalan.KoChao
end



-- Catalan.Classical.KoChao.Factors
section
namespace Catalan.KoChao

lemma square_base_oriented_factors
    (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2)
    (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0) (hxodd : Odd x)
    (h : x ^ 2 = y ^ q + 1) :
    ∃ z a b : ℤ, (z = x ∨ z = -x) ∧ a ≠ 0 ∧ b ≠ 0 ∧ Odd b ∧
      z - 1 = 2 ^ (q - 1) * a ^ q ∧ z + 1 = 2 * b ^ q ∧
      IsCoprime (b ^ 2) (2 * a)
 := by
  have hqodd : Odd q := hq.odd_of_ne_two hq2
  have horient : ∃ z k : ℤ, (z = x ∨ z = -x) ∧ z = 4 * k + 1 := by
    obtain ⟨t, ht⟩ := hxodd
    rcases Int.even_or_odd t with he | ho
    · obtain ⟨s, hs⟩ := he
      exact ⟨x, s, Or.inl rfl, by omega⟩
    · obtain ⟨s, hs⟩ := ho
      exact ⟨-x, -s - 1, Or.inr rfl, by omega⟩
  obtain ⟨z, k, hzx, hzk⟩ := horient
  have hzs : z ^ 2 = y ^ q + 1 := by
    rcases hzx with hz | hz <;> simpa only [hz, neg_sq] using h
  let B : ℤ := 2 * k + 1
  have hBodd : Odd B := ⟨k, rfl⟩
  have hcop2 : IsCoprime (2 : ℤ) B := Int.isCoprime_two_left.mpr hBodd
  have hcopHalf : IsCoprime (z - 1) B := by
    obtain ⟨r, s, hrs⟩ := hcop2
    refine ⟨-r, 2 * r + s, ?_⟩
    dsimp only [B] at hrs ⊢
    rw [hzk]
    nlinarith only [hrs]
  have hcop : IsCoprime (2 * (z - 1)) B := hcop2.mul_left hcopHalf
  have hprod : (2 * (z - 1)) * B = y ^ q := by
    dsimp only [B]
    rw [hzk] at hzs ⊢
    nlinarith only [hzs]
  have hprod0 : (2 * (z - 1)) * B ≠ 0 := by
    rw [hprod]
    exact pow_ne_zero q hy
  have hA0 : 2 * (z - 1) ≠ 0 := left_ne_zero_of_mul hprod0
  have hB0 : B ≠ 0 := right_ne_zero_of_mul hprod0
  obtain ⟨c, b, hc, hb⟩ := cassels_coprime_power_factors q hqodd
    (2 * (z - 1)) B y hA0 hB0 (Int.isCoprime_iff_gcd_eq_one.mp hcop) hprod
  have hc0 : c ≠ 0 := by
    intro he
    rw [he, zero_pow hq.ne_zero] at hc
    exact hA0 hc
  have hb0 : b ≠ 0 := by
    intro he
    rw [he, zero_pow hq.ne_zero] at hb
    exact hB0 hb
  have hbodd : Odd b := by
    apply (Int.odd_pow' hq.ne_zero).mp
    rw [← hb]
    exact hBodd
  have hc2 : (2 : ℤ) ∣ c := by
    apply Int.prime_two.dvd_of_dvd_pow
    rw [← hc]
    exact dvd_mul_right 2 (z - 1)
  obtain ⟨a, hca⟩ := hc2
  have ha0 : a ≠ 0 := by
    intro he
    exact hc0 (by simpa only [he, mul_zero] using hca)
  have hpow2 : (2 : ℤ) ^ q = 2 * (2 : ℤ) ^ (q - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hq.one_le, pow_succ']
  have hzminus : z - 1 = 2 ^ (q - 1) * a ^ q := by
    have hh := hc
    rw [hca, mul_pow, hpow2] at hh
    nlinarith only [hh]
  have hzplus : z + 1 = 2 * b ^ q := by
    rw [← hb]
    dsimp only [B]
    omega
  have hcb : IsCoprime c b := by
    apply (IsCoprime.pow_iff hq.pos hq.pos).mp
    rw [← hc, ← hb]
    exact hcop
  have hb2a : IsCoprime b (2 * a) := by
    rw [← hca]
    exact hcb.symm
  exact ⟨z, a, b, hzx, ha0, hb0, hbodd, hzminus, hzplus, hb2a.pow_left⟩

end Catalan.KoChao
end


-- Catalan.Classical.KoChao.PellDivisibility
section
namespace Catalan.KoChao

lemma square_base_positive_even
    (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2)
    (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : x ^ 2 = y ^ q + 1) : 0 < y ∧ Even y ∧ Odd x := by
  have ho : Odd q := hq.odd_of_ne_two hq2
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  have hyPow : 0 ≤ y ^ q := by have := sq_pos_of_ne_zero hx; omega
  have hyNonneg : 0 ≤ y := ho.pow_le_pow.mp (by
    simpa only [zero_pow hq.ne_zero] using hyPow)
  have hypos : 0 < y := lt_of_le_of_ne hyNonneg (Ne.symm hy)
  have hX : 1 < |x| := by
    have hyPowOne : (1 : ℤ) ≤ y ^ q := one_le_pow₀ (by omega : (1 : ℤ) ≤ y)
    nlinarith [sq_abs x, abs_nonneg x]
  have hyEven : Even y := by
    by_contra hn
    have hnot : ¬ (2 : ℤ) ∣ y := fun hd => hn (even_iff_two_dvd.mpr hd)
    have hpos : |x| ^ 2 = y ^ q + 1 := by simpa only [sq_abs] using h
    have hneg : (-|x|) ^ 2 = y ^ q + 1 := by simpa only [neg_sq, sq_abs] using h
    obtain ⟨a, _, ha⟩ := cassels_bad_factor 2 q Nat.prime_two hq hq2 |x| y hy hpos hnot
    obtain ⟨b, _, hb⟩ := cassels_bad_factor 2 q Nat.prime_two hq hq2 (-|x|) y hy hneg hnot
    have hb' : |x| + 1 = (-b) ^ q := by rw [ho.neg_pow]; omega
    have haPos : 1 ≤ a := by
      have hpowPos : (0 : ℤ) ^ q < a ^ q := by rw [zero_pow hq.ne_zero]; omega
      have := ho.pow_lt_pow.mp hpowPos
      omega
    have hab : a < -b := ho.pow_lt_pow.mp (by omega)
    have hmon : (a + 1) ^ q ≤ (-b) ^ q := ho.pow_le_pow.mpr (by omega)
    have hgap := cassels_consecutive_gap q a haPos
    have hq3Z : (3 : ℤ) ≤ q := by exact_mod_cast hq3
    omega
  refine ⟨hypos, hyEven, ?_⟩
  have hxsq : Odd (x ^ 2) := by rw [h]; exact (hyEven.pow_of_ne_zero hq.ne_zero).add_one
  exact (Int.odd_pow' (by decide : 2 ≠ 0)).mp hxsq

lemma square_base_q_dvd_x
    (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2)
    (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : x ^ 2 = y ^ q + 1) : (q : ℤ) ∣ x := by
  obtain ⟨hypos, hyEven, _⟩ := square_base_positive_even q hq hq2 x y hx hy h
  have ho : Odd q := hq.odd_of_ne_two hq2
  by_contra hqx
  let Q : ℤ := casselsCyclo q (-y)
  have hprod : (y + 1) * Q = x ^ 2 := by
    have hh := int_pow_sub_one_factor q (-y)
    rw [ho.neg_pow] at hh
    change -y ^ q - 1 = (-y - 1) * Q at hh
    nlinarith only [hh, h]
  have hgcd : Int.gcd (y + 1) Q = 1 := by
    rcases gcd_x_sub_one_cyclotomic q hq (-y) with hg | hg
    · have he : -y - 1 = -(y + 1) := by ring
      simpa only [he, Int.neg_gcd, Q] using hg
    · have hqA : (q : ℤ) ∣ y + 1 := by
        have hd := Int.gcd_dvd_left (-y - 1) (casselsCyclo q (-y))
        rw [hg] at hd
        have he : -y - 1 = -(y + 1) := by ring
        rwa [he, dvd_neg] at hd
      have hqpow : (q : ℤ) ∣ x ^ 2 := by
        rw [← hprod]
        exact dvd_mul_of_dvd_left hqA Q
      exact (hqx (cassels_prime_dvd_of_dvd_pow q hq x 2 hqpow)).elim
  obtain ⟨r, hr0, hroot⟩ := Euler.sq_of_nonneg_coprime_product (y + 1) Q x
    (by omega) (Int.isCoprime_iff_gcd_eq_one.mpr hgcd) hprod
  let D : ℕ := y.natAbs
  let u : ℕ := r.natAbs
  have hD : (D : ℤ) = y := by
    dsimp only [D]
    rw [Int.natCast_natAbs, abs_of_nonneg hypos.le]
  have hu : (u : ℤ) = r := by
    dsimp only [u]
    rw [Int.natCast_natAbs, abs_of_nonneg hr0]
  have hDpos : 0 < D := by exact_mod_cast (hD ▸ hypos : (0 : ℤ) < D)
  have hDeven : Even D := hyEven.natAbs
  have hDu : D + 1 = u ^ 2 := by
    have he : (D : ℤ) + 1 = (u : ℤ) ^ 2 := by rw [hD, hu]; exact hroot
    exact_mod_cast he
  have hu1 : 1 < u := by nlinarith only [hDu, hDpos]
  have hcop : u.Coprime D := by
    apply Nat.coprime_iff_gcd_eq_one.mpr
    apply Nat.dvd_one.mp
    have hd := Nat.dvd_sub
      (dvd_mul_of_dvd_left (Nat.gcd_dvd_left u D) u) (Nat.gcd_dvd_right u D)
    have he : u * u = D + 1 := by nlinarith only [hDu]
    rwa [he, Nat.add_sub_cancel_left] at hd
  let k : ℕ := (q - 1) / 2
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  have hkpos : 0 < k := by
    have hodd := Nat.odd_iff.mp ho
    dsimp only [k]
    omega
  have hqk : q = 2 * k + 1 := by
    have hodd := Nat.odd_iff.mp ho
    dsimp only [k]
    omega
  have hnat : x.natAbs ^ 2 = D ^ q + 1 := by
    have he : (x.natAbs : ℤ) ^ 2 = (D : ℤ) ^ q + 1 := by
      rw [Int.natCast_natAbs, sq_abs, hD]
      exact h
    exact_mod_cast he
  have hdiscr : u * u - 1 = D := by
    have he : u * u = D + 1 := by nlinarith only [hDu]
    omega
  have hpow : D ^ q = D * (D ^ k) * (D ^ k) := by
    rw [hqk, pow_succ, Nat.mul_comm 2 k, pow_mul]
    ring
  have hpell : x.natAbs * x.natAbs - (u * u - 1) * (D ^ k) * (D ^ k) = 1 := by
    rw [hdiscr]
    rw [pow_two, hpow] at hnat
    omega
  obtain ⟨n, _, hyn⟩ : ∃ n : ℕ,
      x.natAbs = Pell.xn hu1 n ∧ D ^ k = Pell.yn hu1 n := by
    apply Pell.eq_pell hu1
    change x.natAbs * x.natAbs - (u * u - 1) * (D ^ k) * (D ^ k) = 1
    exact hpell
  have htwo : 2 ∣ Pell.yn hu1 n := by
    rw [← hyn]
    exact even_iff_two_dvd.mp (hDeven.pow_of_ne_zero hkpos.ne')
  have hnEven : 2 ∣ n := Nat.modEq_zero_iff_dvd.mp
    ((Pell.yn_modEq_two hu1 n).symm.trans (Nat.modEq_zero_iff_dvd.mpr htwo))
  have hdiv := (Pell.y_dvd_iff hu1 2 n).mpr hnEven
  have hy2 : Pell.yn hu1 2 = 2 * u := by
    simpa only [Pell.xn_one, Pell.yn_one, one_mul, two_mul] using Pell.yn_succ hu1 1
  rw [hy2, ← hyn] at hdiv
  have hudvd : u ∣ D ^ k := (dvd_mul_left u 2).trans hdiv
  have hueq : u = 1 := Nat.eq_one_of_dvd_coprimes (hcop.pow_right k) dvd_rfl hudvd
  omega

end Catalan.KoChao
end



-- Catalan.Classical.KoChao.SecondCongruence
section
open scoped BigOperators
namespace Catalan.KoChao

lemma prime_dvd_or_square_of_pow_sub_pow_eq_sq
    (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (A B C : ℤ)
    (hcop : IsCoprime A B) (h : A ^ q - B ^ q = C ^ 2) :
    (q : ℤ) ∣ C ∨ ∃ r : ℤ, A - B = r ^ 2 := by
  let S : ℤ := ∑ i ∈ Finset.range q, A ^ i * B ^ (q - 1 - i)
  have hprod : (A - B) * S = C ^ 2 := by
    rw [mul_comm]
    exact (geom_sum₂_mul A B q).trans h
  rcases gcd_sub_homogeneous_sum q hq A B hcop with hg | hg
  · right
    have hnonneg : 0 ≤ A - B := by
      have hle : B ^ q ≤ A ^ q := by nlinarith only [h, sq_nonneg C]
      exact sub_nonneg.mpr ((hq.odd_of_ne_two hq2).pow_le_pow.mp hle)
    obtain ⟨r, _, hr⟩ := Euler.sq_of_nonneg_coprime_product (A - B) S C hnonneg
      (Int.isCoprime_iff_gcd_eq_one.mpr hg) hprod
    exact ⟨r, hr⟩
  · left
    have hqd : (q : ℤ) ∣ A - B := by
      have hd := Int.gcd_dvd_left (A - B) S
      change Int.gcd (A - B) S = q at hg
      rwa [hg] at hd
    apply (Nat.prime_iff_prime_int.mp hq).dvd_of_dvd_pow
    rw [← hprod]
    exact dvd_mul_of_dvd_left hqd S

lemma oriented_second_congruence
    (q : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (z a b : ℤ)
    (ha : a ≠ 0) (hb : b ≠ 0)
    (hminus : z - 1 = 2 ^ (q - 1) * a ^ q)
    (hplus : z + 1 = 2 * b ^ q) (hcop : IsCoprime (b ^ 2) (2 * a)) :
    (q : ℤ) ∣ z - 3 := by
  have halt := prime_dvd_or_square_of_pow_sub_pow_eq_sq q hq (by omega)
    (b ^ 2) (2 * a) (b ^ q - 2) hcop (oriented_square_identity q hq.pos z a b hminus hplus)
  rcases halt with hdvd | hsq
  · have he : z - 3 = 2 * (b ^ q - 2) := by linarith only [hplus]
    rw [he]
    exact dvd_mul_of_dvd_right hdvd 2
  · exact False.elim (oriented_difference_not_square q hq5 z a b ha hb hminus hplus hsq)

lemma prime_eq_three_of_two_congruences
    (q : ℕ) (hq : q.Prime) (z : ℤ) (hz : (q : ℤ) ∣ z)
    (hz3 : (q : ℤ) ∣ z - 3) : q = 3 := by
  have h3 : (q : ℤ) ∣ 3 := by
    have hd := dvd_sub hz hz3
    have he : z - (z - 3) = 3 := by ring
    rwa [he] at hd
  have hn : q ∣ 3 := by exact_mod_cast h3
  exact ((Nat.dvd_prime Nat.prime_three).mp hn).resolve_left hq.ne_one

end Catalan.KoChao
end



-- Catalan.Classical.Lebesgue.Normalize
section
namespace Catalan.Lebesgue

lemma gaussian_root_normalization
    (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (y : ℤ) (hy : Even y) (hy0 : y ≠ 0)
    (z : GaussianInt) (hz : z ^ p = (⟨1, y⟩ : GaussianInt)) :
    ∃ v : ℤ, Even v ∧ v ≠ 0 ∧ z = (⟨1, v⟩ : GaussianInt)
 := by
  have hpodd : Odd p := hp.odd_of_ne_two hp2
  have hdiv : z.re ∣ (1 : ℤ) := by
    simpa only [hz] using gaussian_re_dvd_re_pow_odd z p hpodd
  have hrepm : z.re = 1 ∨ z.re = -1 := Int.isUnit_iff.mp (isUnit_iff_dvd_one.mpr hdiv)
  have hre2 : z.re ^ 2 = 1 := by
    rcases hrepm with h | h <;> simp [h]
  have hnormpow : z.norm ^ p = 1 + y ^ 2 := by
    calc
      z.norm ^ p = (z ^ p).norm :=
        (map_pow (Zsqrtd.normMonoidHom : GaussianInt →* ℤ) z p).symm
      _ = (⟨1, y⟩ : GaussianInt).norm := congrArg Zsqrtd.norm hz
      _ = 1 + y ^ 2 := by simp [Zsqrtd.norm_def, pow_two]
  have hnormodd : Odd z.norm := by
    apply (Int.odd_pow' hp.ne_zero).mp
    rw [hnormpow]
    exact (hy.pow_of_ne_zero (by decide : (2 : ℕ) ≠ 0)).one_add
  have hnorm : z.norm = 1 + z.im ^ 2 := by
    rw [Zsqrtd.norm_def]
    nlinarith only [hre2]
  have him2 : Even (z.im ^ 2) := by
    rw [hnorm] at hnormodd
    exact (Int.odd_add.mp hnormodd).mp odd_one
  have him : Even z.im := by
    by_contra h
    have ho : Odd z.im := Int.not_even_iff_odd.mp h
    exact (Int.not_even_iff_odd.mpr (ho.pow (n := 2))) him2
  have hre : z.re = 1 := by
    rcases hrepm with h | h
    · exact h
    · have hm := gaussian_re_pow_mod_four_of_even_im z him p
      rw [hz, h, hpodd.neg_one_pow] at hm
      norm_num [Int.ModEq] at hm
  refine ⟨z.im, him, ?_, ?_⟩
  · intro hi0
    have hz1 : z = 1 := by
      apply Zsqrtd.ext
      · exact hre
      · exact hi0
    rw [hz1, one_pow] at hz
    have hy1 := congrArg Zsqrtd.im hz
    exact hy0 (by simpa using hy1.symm)
  · exact Zsqrtd.ext hre rfl

end Catalan.Lebesgue
end



-- Catalan.Classical.KoChao
section
namespace Catalan

theorem koChao_p_two (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : x ^ 2 = y ^ q + 1) : q = 3 := by
  have hq3 : q = 3 := by
    by_contra hq3
    have hq5 : 5 ≤ q := by
      have hqge := hq.two_le
      have hqodd := Nat.odd_iff.mp (hq.odd_of_ne_two hq2)
      omega
    have hqx := KoChao.square_base_q_dvd_x q hq hq2 x y hx hy h
    have hxodd := (KoChao.square_base_positive_even q hq hq2 x y hx hy h).2.2
    obtain ⟨z, a, b, hz, ha, hb, _, hminus, hplus, hcop⟩ :=
      KoChao.square_base_oriented_factors q hq hq2 x y hx hy hxodd h
    have hqz : (q : ℤ) ∣ z := by
      rcases hz with hz | hz
      · simpa only [hz] using hqx
      · simpa only [hz, dvd_neg] using hqx
    have hqz3 := KoChao.oriented_second_congruence q hq hq5 z a b ha hb hminus hplus hcop
    exact hq3 (KoChao.prime_eq_three_of_two_congruences q hq z hqz hqz3)
  exact hq3

end Catalan
end

-- Catalan.Classical.Lebesgue.Gaussian
section
namespace Catalan.Lebesgue

lemma lebesgue_solution_parity
    (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (x y : ℤ)
    (h : x ^ p = y ^ 2 + 1) : Even y ∧ Odd x := by
  have hpgt : 2 < p := lt_of_le_of_ne hp.two_le (Ne.symm hp2)
  have odd_not_even : ∀ z : ℤ, Odd z → Even z → False := by
    intro z ho he
    obtain ⟨a, ha⟩ := ho
    obtain ⟨b, hb⟩ := he
    omega
  have hy : Even y := by
    by_contra hye
    have hyodd : Odd y := (Int.even_or_odd y).resolve_left hye
    have hy2odd : Odd (y ^ 2) := by simpa only [pow_two] using hyodd.mul hyodd
    have hrhs : Even (y ^ 2 + 1) := hy2odd.add_one
    have hxpow : Even (x ^ p) := by
      rw [h]
      exact hrhs
    have hx_even : Even x := by
      by_contra hxe
      have hxodd : Odd x := (Int.even_or_odd x).resolve_left hxe
      exact odd_not_even (x ^ p) (hxodd.pow) hxpow
    obtain ⟨kx, hkx⟩ := hx_even
    obtain ⟨ky, hky⟩ := hyodd
    have hfour : (4 : ℤ) ∣ x ^ p := by
      refine ⟨x ^ (p - 2) * kx ^ 2, ?_⟩
      calc
        x ^ p = x ^ ((p - 2) + 2) :=
          congrArg (fun r : ℕ => x ^ r) (Nat.sub_add_cancel hpgt.le).symm
        _ = x ^ (p - 2) * x ^ 2 := pow_add x (p - 2) 2
        _ = 4 * (x ^ (p - 2) * kx ^ 2) := by rw [hkx]; ring
    obtain ⟨m, hm⟩ := hfour
    rw [h] at hm
    rw [hky] at hm
    have hmod : 4 * (ky ^ 2 + ky) + 2 = 4 * m := by
      nlinarith [hm]
    omega
  have hxpow : Odd (x ^ p) := by
    have hy2 : Even (y ^ 2) := by
      simpa only [pow_two] using hy.mul_left y
    rw [h]
    exact hy2.add_one
  have hx : Odd x := by
    by_contra hxo
    have hxe : Even x := (Int.even_or_odd x).resolve_right hxo
    have hpone : 1 ≤ p := hp.one_le
    have hxpow_even : Even (x ^ p) := by
      have he := Even.mul_left hxe (x ^ (p - 1))
      simpa only [← pow_succ, Nat.sub_add_cancel hpone] using he
    exact odd_not_even (x ^ p) hxpow hxpow_even
  exact ⟨hy, hx⟩

lemma gaussian_conjugate_coprime_of_even (y : ℤ) (hy : Even y) :
    IsCoprime (⟨1, y⟩ : GaussianInt) (⟨1, -y⟩ : GaussianInt) := by
  obtain ⟨k, hk⟩ := hy
  refine ⟨⟨1, -k⟩, ⟨0, -k⟩, ?_⟩
  subst y
  ext <;> simp [Zsqrtd.re_mul, Zsqrtd.im_mul]
  all_goals ring

lemma gaussian_unit_pow_four (u : GaussianIntˣ) : u ^ 4 = 1 := by
  have hnorm : (u : GaussianInt).norm = 1 :=
    (Zsqrtd.norm_eq_one_iff' (d := -1) (by norm_num) (u : GaussianInt)).mpr u.isUnit
  have hre_bound : -1 ≤ (u : GaussianInt).re ∧ (u : GaussianInt).re ≤ 1 := by
    rw [Zsqrtd.norm_def] at hnorm
    constructor <;> nlinarith [sq_nonneg (u : GaussianInt).re,
      sq_nonneg (u : GaussianInt).im]
  have him_bound : -1 ≤ (u : GaussianInt).im ∧ (u : GaussianInt).im ≤ 1 := by
    rw [Zsqrtd.norm_def] at hnorm
    constructor <;> nlinarith [sq_nonneg (u : GaussianInt).re,
      sq_nonneg (u : GaussianInt).im]
  have hre : (u : GaussianInt).re = -1 ∨ (u : GaussianInt).re = 0 ∨
      (u : GaussianInt).re = 1 := by omega
  have him : (u : GaussianInt).im = -1 ∨ (u : GaussianInt).im = 0 ∨
      (u : GaussianInt).im = 1 := by omega
  apply Units.ext
  simp only [Units.val_pow_eq_pow_val, Units.val_one]
  rcases hre with hre | hre | hre <;> rcases him with him | him | him
  all_goals
    try
      rw [Zsqrtd.norm_def, hre, him] at hnorm
      norm_num at hnorm
  all_goals
    change ((⟨(u : GaussianInt).re, (u : GaussianInt).im⟩ : GaussianInt) ^ 4) = 1
    rw [hre, him]
    ext <;> simp [pow_succ, Zsqrtd.re_mul, Zsqrtd.im_mul]

lemma gaussian_unit_pow_surjective (n : ℕ) (hn : Odd n)
    (u : GaussianIntˣ) : ∃ v : GaussianIntˣ, v ^ n = u := by
  have horder : orderOf u ∣ 4 := orderOf_dvd_of_pow_eq_one
    (gaussian_unit_pow_four u)
  have hcop4 : n.Coprime 4 := by
    have hcop4' := Nat.Coprime.pow_right 2 hn.coprime_two_left.symm
    norm_num at hcop4'
    exact hcop4'
  have hcop : n.Coprime (orderOf u) := Nat.Coprime.of_dvd_right horder hcop4
  obtain ⟨m, hm⟩ := exists_pow_eq_self_of_coprime hcop
  refine ⟨u ^ m, ?_⟩
  calc
    (u ^ m) ^ n = u ^ (m * n) := (pow_mul u m n).symm
    _ = u ^ (n * m) := by rw [Nat.mul_comm]
    _ = (u ^ n) ^ m := pow_mul u n m
    _ = u := hm

end Catalan.Lebesgue
end



-- Catalan.Classical.Lebesgue.RealPart
section
namespace Catalan.Lebesgue
open scoped BigOperators

lemma gaussian_even_imag_real_ne_one
    (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (v : ℤ) (hv : Even v) (hv0 : v ≠ 0) :
    ((⟨1, v⟩ : GaussianInt) ^ p).re ≠ 1 := by
  classical
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  let f : ℕ → ℤ := fun j => (-1 : ℤ) ^ j * (p.choose (2 * j) : ℤ) * v ^ (2 * j)
  let s := (Finset.range (p / 2 + 1)).erase 0
  have h1s : 1 ∈ s := by
    simp only [s, Finset.mem_erase, Finset.mem_range]
    omega
  have hf1 : f 1 ≠ 0 := by
    change (-1 : ℤ) ^ 1 * (p.choose (2 * 1) : ℤ) * v ^ (2 * 1) ≠ 0
    norm_num only [pow_one, mul_one, neg_one_mul]
    exact mul_ne_zero (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.choose_ne_zero hp.two_le)))
      (pow_ne_zero 2 hv0)
  have h2prime : Prime (2 : ℤ) := by norm_num
  have horder (j : ℕ) : emultiplicity (2 : ℤ) (f j) =
      emultiplicity (2 : ℤ) ((p.choose (2 * j) : ℤ) * v ^ (2 * j)) := by
    dsimp only [f]
    rw [mul_assoc, emultiplicity_mul h2prime,
      emultiplicity_of_isUnit_right h2prime.not_isUnit (isUnit_one.neg.pow j), zero_add]
  have hmin : ∀ j ∈ s, j ≠ 1 → emultiplicity (2 : ℤ) (f 1) < emultiplicity (2 : ℤ) (f j) := by
    intro j hj hj1
    have hj' := Finset.mem_erase.mp hj
    have hjlt := Finset.mem_range.mp hj'.2
    have hj2 : 2 ≤ j := by omega
    have hjp : 2 * j ≤ p := by omega
    rw [horder 1, horder j]
    simpa only [mul_one] using lebesgue_even_term_order p j hp hp2 hj2 hjp v hv hv0
  have hnonzero := int_sum_ne_zero_of_unique_min_order s 1 h1s f hf1 hmin
  intro heq
  have hsum : (∑ j ∈ Finset.range (p / 2 + 1), f j) = 1 :=
    (gaussian_re_binomial v p).symm.trans heq
  have hsplit := Finset.sum_erase_add (s := Finset.range (p / 2 + 1)) (f := f)
    (show 0 ∈ Finset.range (p / 2 + 1) by simp)
  have hf0 : f 0 = 1 := by simp [f]
  change (∑ j ∈ s, f j) + f 0 = _ at hsplit
  rw [hf0, hsum] at hsplit
  exact hnonzero (by omega)

end Catalan.Lebesgue
end



-- Catalan.Classical.Lebesgue
section
namespace Catalan.Lebesgue

lemma exists_gaussian_root_of_solution
    (p : ℕ) (hp : Odd p) (x y : ℤ) (hy : Even y)
    (h : x ^ p = y ^ 2 + 1) :
    ∃ z : GaussianInt, z ^ p = (⟨1, y⟩ : GaussianInt) := by
  have hprod : (⟨1, y⟩ : GaussianInt) * (⟨1, -y⟩ : GaussianInt) = (x : GaussianInt) ^ p := by
    rw [← Int.cast_pow, h]
    ext <;> simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast] <;> ring
  obtain ⟨z, u, hu⟩ := exists_associated_pow_of_mul_eq_pow'
    (gaussian_conjugate_coprime_of_even y hy) hprod
  obtain ⟨w, hw⟩ := gaussian_unit_pow_surjective p hp u
  refine ⟨z * (w : GaussianInt), ?_⟩
  rw [mul_pow, ← Units.val_pow_eq_pow_val, hw, hu]

end Catalan.Lebesgue

namespace Catalan

theorem lebesgue_q_two (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0) :
    x ^ p ≠ y ^ 2 + 1 := by
  intro h
  obtain ⟨hyeven, _⟩ := Lebesgue.lebesgue_solution_parity p hp hp2 x y h
  obtain ⟨z, hz⟩ := Lebesgue.exists_gaussian_root_of_solution p (hp.odd_of_ne_two hp2) x y hyeven h
  obtain ⟨v, hv, hv0, hshape⟩ := Lebesgue.gaussian_root_normalization p hp hp2 y hyeven hy z hz
  apply Lebesgue.gaussian_even_imag_real_ne_one p hp hp2 v hv hv0
  have hre := congrArg Zsqrtd.re hz
  simpa only [hshape] using hre

end Catalan
end




namespace Anon16Work

theorem small_rad (x y z p c : ℕ) (hx : 0 < x) (hy : 0 < y) (hz : 1 < z)
    (hp : 40 ≤ p) (hX : x ^ 4 ≤ c) (hY : y ^ 5 ≤ c) (hZ : z ^ p ≤ c) :
    ((x ^ 4 * y ^ 5 * z ^ p).primeFactors.prod id) ^ 2 < c := by
  have hzp : 0 < z := by omega
  have hc : 1 < c := lt_of_lt_of_le (Nat.one_lt_pow (by omega) hz) hZ
  have hrad : (x ^ 4 * y ^ 5 * z ^ p).primeFactors = (x * y * z).primeFactors := by
    rw [Nat.primeFactors_mul (by positivity) (by positivity),
        Nat.primeFactors_mul (by positivity) (by positivity),
        Nat.primeFactors_pow _ (by decide), Nat.primeFactors_pow _ (by decide),
        Nat.primeFactors_pow _ (by omega), Nat.primeFactors_mul (by positivity) (by positivity),
        Nat.primeFactors_mul (by positivity) (by positivity)]
  rw [hrad]
  have hr : (x * y * z).primeFactors.prod id ≤ x * y * z :=
    Nat.le_of_dvd (by positivity) (Nat.prod_primeFactors_dvd _)
  apply lt_of_le_of_lt (Nat.pow_le_pow_left hr 2)
  apply (Nat.pow_lt_pow_iff_left (n := 20) (by decide)).mp
  calc
    ((x * y * z) ^ 2) ^ 20 = (x ^ 4)^10 * (y ^ 5)^8 * z^40 := by
      simp only [← pow_mul, mul_pow]
    _ ≤ c ^ 10 * c ^ 8 * c :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left hX 10) (Nat.pow_le_pow_left hY 8))
        ((Nat.pow_le_pow_right hzp hp).trans hZ)
    _ = c ^ 19 := by ring
    _ < c ^ 20 := Nat.pow_lt_pow_right hc (by decide)

theorem pair (a b c : ℕ) (he : a + b = c)
    (hg : ∀ k : ℕ, k.Prime → k ∣ a → k ∣ b → k ∣ c → k ∣ 1) :
    ({a, b, c} : Set ℕ).Pairwise Nat.Coprime := by
  subst c
  have h : a.Coprime b := Nat.coprime_of_dvd' fun k hk ha hb => hg k hk ha hb (dvd_add ha hb)
  have ha := Nat.coprime_self_add_right.mpr h
  have hb := Nat.coprime_add_self_right.mpr h.symm
  simp only [Set.pairwise_insert, Set.pairwise_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨⟨trivial, fun d hd _ => by subst d; exact ⟨hb, hb.symm⟩⟩,
    fun d hd _ => by
      rcases hd with rfl | rfl
      · exact ⟨h, h.symm⟩
      · exact ⟨ha, ha.symm⟩⟩

theorem finish (habc : (by
  classical
  exact
    let radical := fun n : ℕ => n.primeFactors.prod id
    ∀ (ε : ℝ) (_hε : 0 < ε), {(a, b, c) : ℕ × ℕ × ℕ | 0 < a ∧ 0 < b ∧ 0 < c ∧ ({a, b, c} : Set ℕ).Pairwise Nat.Coprime ∧
        a + b = c ∧ (radical <| a * b * c : ℝ)^(1 + ε) < c}.Finite)) :
    ∃ P : ℕ, ∀ p : ℕ, Nat.Prime p → P < p → ∀ x y z : ℤ,
    Nat.gcd (Nat.gcd x.natAbs y.natAbs) z.natAbs = 1 → x*y*z ≠ 0 → x^4 + y^5 ≠ z^p := by
  classical
  obtain ⟨M, hM⟩ := ((habc 1 (by norm_num)).image (fun t => t.2.2)).bddAbove
  refine ⟨max M 40, ?_⟩
  intro p _ hp x y z hg hn he
  have hx : 0 < x.natAbs := Int.natAbs_pos.mpr (by intro h; simp [h] at hn)
  have hy : 0 < y.natAbs := Int.natAbs_pos.mpr (by intro h; simp [h] at hn)
  have hz : 0 < z.natAbs := Int.natAbs_pos.mpr (by intro h; simp [h] at hn)
  have hx4 := Nat.pow_pos (n := 4) hx
  have hy5 := Nat.pow_pos (n := 5) hy
  have hzp := Nat.pow_pos (n := p) hz
  have hsign : x.natAbs^4 + y.natAbs^5 = z.natAbs^p ∨
      z.natAbs^p + y.natAbs^5 = x.natAbs^4 ∨ x.natAbs^4 + z.natAbs^p = y.natAbs^5 := by
    rw [← Int.natAbs_pow, ← Int.natAbs_pow, ← Int.natAbs_pow]
    have hxnn : 0 ≤ x ^ 4 := by positivity
    omega
  have hz2 : 1 < z.natAbs := by
    by_contra! h
    rw [show z.natAbs = 1 by omega, one_pow] at hsign
    rcases hsign with h | h | h
    · omega
    · have ht : x.natAbs ^ 4 = y.natAbs ^ 5 + 1 := by omega
      have ht' : (x.natAbs : ℤ)^4 = (y.natAbs : ℤ)^5 + 1 := by exact_mod_cast ht
      have hf := Catalan.koChao_p_two 5 (by decide) (by decide)
        ((x.natAbs : ℤ)^2) y.natAbs (by positivity) (by positivity)
        (by rw [← pow_mul]; exact ht')
      contradiction
    · have ht : y.natAbs ^ 5 = x.natAbs ^ 4 + 1 := by omega
      have ht' : (y.natAbs : ℤ)^5 = (x.natAbs : ℤ)^4 + 1 := by exact_mod_cast ht
      exact Catalan.lebesgue_q_two 5 (by decide) (by decide) y.natAbs
        ((x.natAbs : ℤ)^2) (by positivity) (by positivity) (by rw [← pow_mul]; exact ht')
  have hprim (k : ℕ) (hk : k.Prime) (h1 : k ∣ x.natAbs^4)
      (h2 : k ∣ y.natAbs^5) (h3 : k ∣ z.natAbs^p) : k ∣ 1 := by
    rw [← hg]
    exact Nat.dvd_gcd (Nat.dvd_gcd (hk.dvd_of_dvd_pow h1) (hk.dvd_of_dvd_pow h2))
      (hk.dvd_of_dvd_pow h3)
  have bad (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hs : a+b=c)
      (hpair : ({a,b,c} : Set ℕ).Pairwise Nat.Coprime)
      (hprod : a*b*c = x.natAbs^4 * y.natAbs^5 * z.natAbs^p)
      (hX : x.natAbs^4 ≤ c) (hY : y.natAbs^5 ≤ c) (hZ : z.natAbs^p ≤ c) : False := by
    have hr := small_rad _ _ _ _ _ hx hy hz2 (by omega) hX hY hZ
    have hcM : c ≤ M := by
      apply hM
      refine ⟨(a,b,c), ⟨ha,hb,hc,hpair,hs,?_⟩, rfl⟩
      change (((a*b*c).primeFactors.prod id : ℕ) : ℝ) ^ (1 + (1 : ℝ)) < (c : ℝ)
      rw [hprod, one_add_one_eq_two, Real.rpow_two]
      exact_mod_cast hr
    have := (Nat.lt_two_pow_self (n := p)).trans_le ((Nat.pow_le_pow_left hz2 p).trans hZ)
    omega
  rcases hsign with h | h | h
  · exact bad _ _ _ hx4 hy5 hzp h (pair _ _ _ h hprim) rfl (by omega) (by omega) le_rfl
  · exact bad _ _ _ hzp hy5 hx4 h (pair _ _ _ h fun k hk u v w => hprim k hk w v u)
      (by ring) le_rfl (by omega) (by omega)
  · exact bad _ _ _ hx4 hzp hy5 h (pair _ _ _ h fun k hk u v w => hprim k hk u w v)
      (by ring) (by omega) le_rfl (by omega)

end Anon16Work


theorem Conjectures.Goldbach.Anon16Asymptotic : (by
  classical
  exact
    ∃ P : ℕ, ∀ p : ℕ, Nat.Prime p → P < p → ∀ x y z : ℤ, Nat.gcd (Nat.gcd x.natAbs y.natAbs) z.natAbs = 1 → x*y*z ≠ 0 → x^4 + y^5 ≠ z^p) := by
  exact Anon16Work.finish Conjectures.Goldbach.OaiDec12B02Abc
