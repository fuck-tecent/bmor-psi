import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuMesh
import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuSigned
import Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.Sieve

/-!
SPDX-License-Identifier: Apache-2.0

A path chooses one prime from each of its distinct mesh cells.
A permutation or splitting of the path leaves the same convolution.
The digit computations adapt Goldbach-Proofs,
WeakChenUnrestrictedComplementMass/ChenMarkDefs.lean and ChenMark.lean.
Uniqueness of the supported divisor in a convolution adapts
Bfi1986WellFactorableLevelToPrimePairTransfer/Helpers.lean.
-/

noncomputable section
namespace WuChen.Mesh

open Finset Dyadic2k.RI
open WangSieve (band band_mem band_info Supported prime_support_le prime_support_mul)
open scoped Classical

def cellPrimes (n N i : ℕ) : Finset ℕ := band (bot n i) (top n i) N

def digit (n N i : ℕ) : ArithmeticFunction ℝ :=
  ∑ q ∈ cellPrimes n N i, WangSieve.mark q

def mark (n N : ℕ) (xs : List ℕ) : ArithmeticFunction ℝ :=
  (xs.map (digit n N)).prod

variable {n N i j d m : ℕ} {xs ys : List ℕ}

@[simp] theorem mark_nil (n N : ℕ) : mark n N [] = 1 := rfl

@[simp] theorem mark_cons (n N i : ℕ) (xs : List ℕ) :
    mark n N (i :: xs) = digit n N i * mark n N xs := by simp [mark]

theorem mark_append (n N : ℕ) (xs ys : List ℕ) :
    mark n N (xs ++ ys) = mark n N xs * mark n N ys := by simp [mark]

theorem mark_perm (n N : ℕ) (hp : xs.Perm ys) : mark n N xs = mark n N ys :=
  (hp.map (digit n N)).prod_eq

theorem cellPrimes_sub {l u : ℝ} (hN : 1 ≤ N) (hl : Edge n l) (hi : i ∈ cells n l u) :
    cellPrimes n N i ⊆ band l u N := by
  intro p hp
  obtain ⟨hpr, ho, hd, hb, ht⟩ := band_mem.mp hp
  have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  exact band_mem.mpr ⟨hpr, ho, hd,
    (Real.rpow_le_rpow_of_exponent_le h1 (bot_ge hl hi)).trans_lt hb,
    ht.trans (Real.rpow_le_rpow_of_exponent_le h1 (mem_cells.mp hi).2.2.2)⟩

theorem cellPrimes_disjoint (n : ℕ) (hN : 1 ≤ N) (hij : i ≠ j) :
    Disjoint (cellPrimes n N i) (cellPrimes n N j) := by
  have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  refine disjoint_left.mpr fun p hp hq => ?_
  obtain ⟨_, _, _, hpi, hpi'⟩ := band_mem.mp hp
  obtain ⟨_, _, _, hpj, hpj'⟩ := band_mem.mp hq
  rcases lt_or_gt_of_ne hij with hi | hj
  · exact hpj.not_ge (hpi'.trans (Real.rpow_le_rpow_of_exponent_le h1 (top_gap hi)))
  exact hpi.not_ge (hpj'.trans (Real.rpow_le_rpow_of_exponent_le h1 (top_gap hj)))

theorem digit_apply (n N i d : ℕ) :
    digit n N i d = if d ∈ cellPrimes n N i then 1 else 0 := by
  rw [digit, WangSieve.arith_sum_apply]
  by_cases hd : d ∈ cellPrimes n N i
  · have h0 := (band_info hd).1.ne_zero
    simp [WangSieve.mark_apply, h0, hd]
  rw [ite_eq_right hd]
  exact sum_eq_zero fun q hq => by
    rw [WangSieve.mark_apply, ite_eq_right]
    exact fun h => hd (h.1.symm ▸ hq)

theorem digit_mem_of_ne_zero (hd : digit n N i d ≠ 0) : d ∈ cellPrimes n N i := by
  by_contra h
  exact hd ((digit_apply _ _ _ _).trans (ite_eq_right h))

theorem digit_abs_le_one (n N i d : ℕ) : |digit n N i d| ≤ 1 := by
  rw [digit_apply]
  split <;> norm_num

theorem digit_support (n N i : ℕ) : Supported ⌊(N:ℝ)^(top n i)⌋₊ (digit n N i) := by
  intro d hd
  by_contra h
  obtain ⟨_, ho, _, _, hu⟩ := band_mem.mp (digit_mem_of_ne_zero h)
  exact hd ⟨ho, Nat.le_floor hu⟩

theorem digit_prime (n N i : ℕ) : HasPrimeSupport (cellPrimes n N i) (digit n N i) := by
  intro d hd p hp
  have h := digit_mem_of_ne_zero hd
  obtain ⟨hpr, hdiv, _⟩ := Nat.mem_primeFactors.mp hp
  rw [(Nat.prime_dvd_prime_iff_eq hpr (band_info h).1).mp hdiv]
  exact h

theorem digit_divisorSum (n N i : ℕ) (hm : m ≠ 0) :
    divisorSum (digit n N i) m = hits (cellPrimes n N i) m := by
  have he : m.divisors.filter (fun q => q ∈ cellPrimes n N i) =
      (cellPrimes n N i).filter (fun q => q ∣ m) := by
    ext q
    simp [Nat.mem_divisors, hm, and_comm]
  unfold divisorSum hits
  simp_rw [digit_apply]
  rw [← sum_filter, he, sum_const, nsmul_eq_mul, mul_one]

theorem digit_mass (n N i : ℕ) :
    oddTotientMass ⌊(N:ℝ)^(top n i)⌋₊ (digit n N i) =
      ∑ q ∈ cellPrimes n N i, 1 / ((q:ℝ)-1) := by
  unfold oddTotientMass
  trans ∑ d ∈ cellPrimes n N i, digit n N i d / (d.totient:ℝ)
  · symm
    apply sum_subset
    · intro d hd
      obtain ⟨hp, ho, _, _, hu⟩ := band_mem.mp hd
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.pos, Nat.le_floor hu⟩, ho⟩
    intro d _ hd
    rw [digit_apply, ite_eq_right hd, zero_div]
  refine sum_congr rfl fun d hd => ?_
  have hp := (band_info hd).1
  rw [digit_apply, ite_eq_left hd, Nat.totient_prime hp, Nat.cast_sub hp.pos, Nat.cast_one]

private lemma cons_budget (hN : 1 ≤ N) (n i : ℕ) (xs : List ℕ) :
    ⌊(N:ℝ)^(top n i)⌋₊ * ⌊(N:ℝ)^(xs.map (top n)).sum⌋₊ ≤
      ⌊(N:ℝ)^((i :: xs).map (top n)).sum⌋₊ := by
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  apply Nat.le_floor
  rw [List.map_cons, List.sum_cons, Real.rpow_add hn, Nat.cast_mul]
  exact mul_le_mul (Nat.floor_le (by positivity)) (Nat.floor_le (by positivity))
    (Nat.cast_nonneg _) (by positivity)

theorem mark_support (hN : 1 ≤ N) :
    Supported ⌊(N:ℝ)^(xs.map (top n)).sum⌋₊ (mark n N xs) := by
  induction xs with
  | nil =>
    intro d hd
    rw [mark_nil]
    refine ArithmeticFunction.one_apply_ne ?_
    rintro rfl
    exact hd (by simp)
  | cons i xs ih =>
    rw [mark_cons]
    exact oddSupport_convolution (cons_budget hN n i xs) (digit_support n N i) ih

theorem mark_prime {S : Finset ℕ} (hs : ∀ i ∈ xs, cellPrimes n N i ⊆ S) :
    HasPrimeSupport S (mark n N xs) := by
  induction xs with
  | nil =>
    intro d hd
    have h1 : d = 1 := by
      by_contra h
      rw [mark_nil, ArithmeticFunction.one_apply_ne h] at hd
      exact hd rfl
    simp [h1]
  | cons i xs ih =>
    rw [mark_cons]
    exact prime_support_mul (prime_support_le (digit_prime n N i) (hs i List.mem_cons_self))
      (ih (fun j hj => hs j (List.mem_cons_of_mem _ hj)))

theorem mark_prime_band {l u : ℝ} (hN : 1 ≤ N) (hl : Edge n l)
    (hs : ∀ i ∈ xs, i ∈ cells n l u) :
    HasPrimeSupport (band l u N) (mark n N xs) :=
  mark_prime (fun i hi => cellPrimes_sub hN hl (hs i hi))

theorem mark_carrier (n N : ℕ) (xs : List ℕ) :
    HasPrimeSupport (xs.toFinset.biUnion (cellPrimes n N)) (mark n N xs) :=
  mark_prime fun j hj _ hp => mem_biUnion.mpr ⟨j, List.mem_toFinset.mpr hj, hp⟩

theorem mark_coprime {z : ℝ} {f : ArithmeticFunction ℝ} (hN : 1 ≤ N)
    (hx : ∀ i ∈ xs, z ≤ bot n i) (hf : HasPrimeSupport (WangSieve.primeSet z N) f) :
    ∀ x y : ℕ, mark n N xs x ≠ 0 → f y ≠ 0 → x.Coprime y := by
  have hd : Disjoint (xs.toFinset.biUnion (cellPrimes n N)) (WangSieve.primeSet z N) := by
    refine disjoint_left.mpr fun p hp hq => ?_
    obtain ⟨j, hj, hjp⟩ := mem_biUnion.mp hp
    have hu := (WangSieve.primeSet_mem.mp hq).2.2.2
    have hl := (band_mem.mp hjp).2.2.2.1
    exact hl.not_ge (hu.trans (Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast hN) (hx j (List.mem_toFinset.mp hj))))
  exact fun _ _ => coprime_of_disjoint_prime_support hd (mark_carrier n N xs) hf

theorem digit_mark_coprime (n : ℕ) (hN : 1 ≤ N) (hi : i ∉ xs) :
    ∀ x y : ℕ, digit n N i x ≠ 0 → mark n N xs y ≠ 0 → x.Coprime y := by
  let S := xs.toFinset.biUnion (cellPrimes n N)
  have hs : HasPrimeSupport S (mark n N xs) := mark_carrier n N xs
  have hd : Disjoint (cellPrimes n N i) S := by
    refine disjoint_left.mpr fun p hp hq => ?_
    obtain ⟨j, hj, hq⟩ := mem_biUnion.mp hq
    have hij : i ≠ j := by rintro rfl; exact hi (List.mem_toFinset.mp hj)
    exact disjoint_left.mp (cellPrimes_disjoint n hN hij) hp hq
  exact fun _ _ => coprime_of_disjoint_prime_support hd (digit_prime n N i) hs

theorem abs_mul_of_coprime {f g : ArithmeticFunction ℝ}
    (hc : ∀ x y : ℕ, f x ≠ 0 → g y ≠ 0 → x.Coprime y)
    (hf : ∀ x, |f x| ≤ 1) (hg : ∀ y, |g y| ≤ 1) (d : ℕ) :
    |(f * g) d| ≤ 1 := by
  by_cases hz : (f * g) d = 0
  · rw [hz, abs_zero]
    exact zero_le_one
  rw [convolution_apply] at hz ⊢
  obtain ⟨x, hx, hne⟩ := exists_ne_zero_of_sum_ne_zero hz
  have hu (a : ℕ) (ha : a ∈ d.divisors) (hne' : a ≠ x) : f a * g (d / a) = 0 := by
    by_contra hn
    have hx' := (Nat.mem_divisors.mp hx).1
    have ha' := (Nat.mem_divisors.mp ha).1
    have h1 := hc a (d/x) (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hne)
    have h2 := hc x (d/a) (left_ne_zero_of_mul hne) (right_ne_zero_of_mul hn)
    exact hne' (Nat.dvd_antisymm
      (h1.dvd_of_dvd_mul_right (by rw [Nat.mul_div_cancel' hx']; exact ha'))
      (h2.dvd_of_dvd_mul_right (by rw [Nat.mul_div_cancel' ha']; exact hx')))
  rw [sum_eq_single_of_mem x hx hu, abs_mul]
  exact (mul_le_mul (hf x) (hg (d/x)) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

theorem mark_bounded (hN : 1 ≤ N) (hd : xs.Nodup) (d : ℕ) : |mark n N xs d| ≤ 1 := by
  induction xs generalizing d with
  | nil =>
    rw [mark_nil, ArithmeticFunction.one_apply]
    split <;> norm_num
  | cons i xs ih =>
    obtain ⟨hi, ht⟩ := List.nodup_cons.mp hd
    rw [mark_cons]
    exact abs_mul_of_coprime (digit_mark_coprime n hN hi)
      (digit_abs_le_one n N i) (ih ht) d

theorem mark_mass (hN : 1 ≤ N) (hd : xs.Nodup) :
    oddTotientMass ⌊(N:ℝ)^(xs.map (top n)).sum⌋₊ (mark n N xs) =
      (xs.map fun i => ∑ q ∈ cellPrimes n N i, 1 / ((q:ℝ)-1)).prod := by
  induction xs with
  | nil => simp [oddTotientMass, oddModuli, Finset.sum_filter]
  | cons i xs ih =>
    obtain ⟨hi, ht⟩ := List.nodup_cons.mp hd
    rw [mark_cons, oddTotientMass_convolution (cons_budget hN n i xs)
      (digit_support n N i) (mark_support hN) (digit_mark_coprime n hN hi),
      digit_mass, ih ht, List.map_cons, List.prod_cons]

theorem mark_divisorSum (hN : 1 ≤ N) (hd : xs.Nodup) (hm : m ≠ 0) :
    divisorSum (mark n N xs) m =
      (xs.map fun i => hits (cellPrimes n N i) m).prod := by
  induction xs with
  | nil => simp [divisorSum, ArithmeticFunction.one_apply, Nat.mem_divisors, hm]
  | cons i xs ih =>
    obtain ⟨hi, ht⟩ := List.nodup_cons.mp hd
    rw [mark_cons, divisorSum_convolution_of_coprime (digit_mark_coprime n hN hi) hm,
      digit_divisorSum n N i hm, ih ht, List.map_cons, List.prod_cons]

theorem mark_lower (hN : 1 ≤ N) (hd : mark n N xs d ≠ 0) :
    (N:ℝ)^(xs.map (bot n)).sum ≤ d := by
  induction xs generalizing d with
  | nil =>
    have h1 : d = 1 := by
      by_contra h
      rw [mark_nil, ArithmeticFunction.one_apply_ne h] at hd
      exact hd rfl
    simp [h1]
  | cons i xs ih =>
    rw [mark_cons, convolution_apply] at hd
    obtain ⟨q, hq, hne⟩ := exists_ne_zero_of_sum_ne_zero hd
    have hp := digit_mem_of_ne_zero (left_ne_zero_of_mul hne)
    have hl := (band_mem.mp hp).2.2.2.1
    have hn : (0:ℝ) < N := by exact_mod_cast hN
    rw [List.map_cons, List.sum_cons, Real.rpow_add hn]
    refine (mul_le_mul hl.le (ih (right_ne_zero_of_mul hne)) (by positivity)
      (Nat.cast_nonneg q)).trans_eq ?_
    rw [← Nat.cast_mul, Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hq)]

end WuChen.Mesh
end
