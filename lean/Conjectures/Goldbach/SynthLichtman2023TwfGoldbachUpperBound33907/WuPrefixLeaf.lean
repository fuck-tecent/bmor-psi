import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuPrefix

/-!
SPDX-License-Identifier: Apache-2.0

A path and a presieved Rosser weight use disjoint prime bands. This file
separates their masses and proves the two pointwise sieve inequalities.
Adapted from Goldbach-Proofs, PortWangSieveS1BaseCountLowerPremise/Sieve.lean
and SieveBlocks.lean.
-/

noncomputable section
namespace WuChen.Mesh

open Finset Dyadic2k.RI
open WangSieve hiding mark
open scoped Classical

def leafLevel (n N : ℕ) (xs : List ℕ) (d : ℝ) : ℕ :=
  ⌊(N:ℝ)^(xs.map (top n)).sum⌋₊ * (smallLevel N * ⌊(N:ℝ)^d⌋₊)

def leafUpper (n N : ℕ) (xs : List ℕ) (η z d : ℝ) (aU : ArithmeticFunction ℝ) :
    ArithmeticFunction ℝ :=
  mark n N xs * (aU * rosserArithmeticWeight (band η z N) ⌊(N:ℝ)^d⌋₊ true)

def leafLower (n N : ℕ) (xs : List ℕ) (η z d : ℝ) (aL aU : ArithmeticFunction ℝ) :
    ArithmeticFunction ℝ :=
  mark n N xs * presievedLower aL aU
    (rosserArithmeticWeight (band η z N) ⌊(N:ℝ)^d⌋₊ false)
    (rosserArithmeticWeight (band η z N) ⌊(N:ℝ)^d⌋₊ true)

variable {n N m M D r : ℕ} {xs : List ℕ} {η z d e : ℝ} {aL aU a : ArithmeticFunction ℝ}

private lemma leafRosser_support (η z : ℝ) (N D : ℕ) (t : Bool) :
    Supported D (rosserArithmeticWeight (band η z N) D t) :=
  rosser_support (fun _ h => band_info h) le_rfl

private lemma leafRosser_prime (η z : ℝ) (N D : ℕ) (t : Bool) :
    HasPrimeSupport (band η z N) (rosserArithmeticWeight (band η z N) D t) :=
  fun _ h => (rosserArithmeticWeight_support _ _ _ (fun _ hp => band_info hp) h).2.2.2

private lemma single_support (ha : Seed η N a) (z : ℝ) (D : ℕ) (t : Bool) :
    Supported (smallLevel N * D) (a * rosserArithmeticWeight (band η z N) D t) :=
  oddSupport_convolution le_rfl ha.support (leafRosser_support η z N D t)

private lemma signed_support (hl : Seed η N aL) (hu : Seed η N aU) (z : ℝ) (D : ℕ) :
    Supported (smallLevel N * D) (presievedLower aL aU
      (rosserArithmeticWeight (band η z N) D false)
      (rosserArithmeticWeight (band η z N) D true)) :=
  fun _ hd => (presievedRosser_support _ _ _ _ le_rfl hl.support hu.support
    (leafRosser_support η z N D false) (leafRosser_support η z N D true) _ hd).1

private lemma single_prime (hN : 1 ≤ N) (hη : η ≤ z) (ha : Seed η N a) (D : ℕ) (t : Bool) :
    HasPrimeSupport (primeSet z N) (a * rosserArithmeticWeight (band η z N) D t) :=
  prime_support_mul (prime_support_le ha.prime (primeSet_mono hN hη))
    (prime_support_le (leafRosser_prime η z N D t) sdiff_subset)

private lemma signed_prime (hN : 1 ≤ N) (hη : η ≤ z) (hl : Seed η N aL) (hu : Seed η N aU)
    (D : ℕ) :
    HasPrimeSupport (primeSet z N) (presievedLower aL aU
      (rosserArithmeticWeight (band η z N) D false)
      (rosserArithmeticWeight (band η z N) D true)) := by
  unfold presievedLower
  intro m hm
  by_cases hp : (aU * rosserArithmeticWeight (band η z N) D false) m = 0
  · rw [add_apply, hp, zero_add] at hm
    exact prime_support_mul
      (prime_support_le (prime_support_sub hl.prime hu.prime) (primeSet_mono hN hη))
      (prime_support_le (leafRosser_prime η z N D true) sdiff_subset) _ hm
  exact single_prime hN hη hu D false _ hp

theorem leafUpper_support (hN : 1 ≤ N) (hu : Seed η N aU)
    (hM : leafLevel n N xs d ≤ M) :
    Supported M (leafUpper n N xs η z d aU) :=
  oddSupport_convolution hM (mark_support hN) (single_support hu z _ true)

theorem leafLower_support (hN : 1 ≤ N) (hl : Seed η N aL) (hu : Seed η N aU)
    (hM : leafLevel n N xs d ≤ M) :
    Supported M (leafLower n N xs η z d aL aU) :=
  oddSupport_convolution hM (mark_support hN) (signed_support hl hu z _)

private lemma marked_coprime {f : ArithmeticFunction ℝ}
    (hf : HasPrimeSupport (primeSet z N) f) (hr : (mark n N xs * f) r ≠ 0) :
    Nat.Coprime N r := by
  refine prime_support_coprime ?_ (prime_support_mul
    (prime_support_le (mark_carrier n N xs) subset_union_left)
    (prime_support_le hf subset_union_right)) hr
  intro p hp
  rcases mem_union.mp hp with hp | hp
  · obtain ⟨i, _, h⟩ := mem_biUnion.mp hp
    exact (band_mem.mp h).2.2.1
  exact (primeSet_mem.mp hp).2.2.1

theorem leafUpper_coprime (hN : 1 ≤ N) (hη : η ≤ z) (hu : Seed η N aU)
    (hr : leafUpper n N xs η z d aU r ≠ 0) : Nat.Coprime N r :=
  marked_coprime (n := n) (xs := xs) (single_prime hN hη hu ⌊(N:ℝ)^d⌋₊ true) hr

theorem leafLower_coprime (hN : 1 ≤ N) (hη : η ≤ z) (hl : Seed η N aL) (hu : Seed η N aU)
    (hr : leafLower n N xs η z d aL aU r ≠ 0) : Nat.Coprime N r :=
  marked_coprime (n := n) (xs := xs) (signed_prime hN hη hl hu ⌊(N:ℝ)^d⌋₊) hr

private lemma marked_mass {f : ArithmeticFunction ℝ}
    (hN : 1 ≤ N) (hd : xs.Nodup) (hx : ∀ i ∈ xs, z ≤ bot n i)
    (hf : HasPrimeSupport (primeSet z N) f) (hfs : Supported (smallLevel N * ⌊(N:ℝ)^d⌋₊) f)
    (hM : leafLevel n N xs d ≤ M) :
    oddTotientMass M (mark n N xs * f) =
      (xs.map fun i => ∑ q ∈ cellPrimes n N i, 1 / ((q:ℝ)-1)).prod *
        oddTotientMass (smallLevel N * ⌊(N:ℝ)^d⌋₊) f := by
  rw [← mark_mass hN hd]
  exact oddTotientMass_convolution hM (mark_support hN) hfs (mark_coprime hN hx hf)

theorem leafUpper_mass_of_le (hN : 1 ≤ N) (hd : xs.Nodup) (hx : ∀ i ∈ xs, z ≤ bot n i)
    (hη : η ≤ z) (hs : SeedPair η e N aL aU) (hM : leafLevel n N xs d ≤ M) :
    oddTotientMass M (leafUpper n N xs η z d aU) =
      (xs.map fun i => ∑ q ∈ cellPrimes n N i, 1 / ((q:ℝ)-1)).prod *
        oddTotientMass (smallLevel N * ⌊(N:ℝ)^d⌋₊)
          (aU * rosserArithmeticWeight (band η z N) ⌊(N:ℝ)^d⌋₊ true) :=
  marked_mass hN hd hx (single_prime hN hη hs.upper _ true) (single_support hs.upper z _ true) hM

theorem leafLower_mass_of_le (hN : 1 ≤ N) (hd : xs.Nodup) (hx : ∀ i ∈ xs, z ≤ bot n i)
    (hη : η ≤ z) (hs : SeedPair η e N aL aU) (hM : leafLevel n N xs d ≤ M) :
    oddTotientMass M (leafLower n N xs η z d aL aU) =
      (xs.map fun i => ∑ q ∈ cellPrimes n N i, 1 / ((q:ℝ)-1)).prod *
        oddTotientMass (smallLevel N * ⌊(N:ℝ)^d⌋₊) (presievedLower aL aU
          (rosserArithmeticWeight (band η z N) ⌊(N:ℝ)^d⌋₊ false)
          (rosserArithmeticWeight (band η z N) ⌊(N:ℝ)^d⌋₊ true)) :=
  marked_mass hN hd hx (signed_prime hN hη hs.lower hs.upper _) (signed_support hs.lower hs.upper z _) hM

theorem leafUpper_mass (hN : 1 ≤ N) (hd : xs.Nodup) (hx : ∀ i ∈ xs, z ≤ bot n i)
    (hη : η < z) (hs : SeedPair η e N aL aU) :
    oddTotientMass (leafLevel n N xs d) (leafUpper n N xs η z d aU) =
      (xs.map fun i => ∑ q ∈ cellPrimes n N i, 1 / ((q:ℝ)-1)).prod *
        oddTotientMass (smallLevel N * ⌊(N:ℝ)^d⌋₊)
          (aU * rosserArithmeticWeight (band η z N) ⌊(N:ℝ)^d⌋₊ true) :=
  leafUpper_mass_of_le hN hd hx hη.le hs le_rfl

theorem leafLower_mass (hN : 1 ≤ N) (hd : xs.Nodup) (hx : ∀ i ∈ xs, z ≤ bot n i)
    (hη : η < z) (hs : SeedPair η e N aL aU) :
    oddTotientMass (leafLevel n N xs d) (leafLower n N xs η z d aL aU) =
      (xs.map fun i => ∑ q ∈ cellPrimes n N i, 1 / ((q:ℝ)-1)).prod *
        oddTotientMass (smallLevel N * ⌊(N:ℝ)^d⌋₊) (presievedLower aL aU
          (rosserArithmeticWeight (band η z N) ⌊(N:ℝ)^d⌋₊ false)
          (rosserArithmeticWeight (band η z N) ⌊(N:ℝ)^d⌋₊ true)) :=
  leafLower_mass_of_le hN hd hx hη.le hs le_rfl

theorem leaf_pointwise (hN : 1 ≤ N) (hd : xs.Nodup) (hx : ∀ i ∈ xs, z ≤ bot n i)
    (hη : η ≤ z) (hs : SeedPair η e N aL aU) (hD : ∀ p ∈ band η z N, p < ⌊(N:ℝ)^d⌋₊)
    (hD1 : 1 < ⌊(N:ℝ)^d⌋₊) (hm : m ≠ 0) :
    divisorSum (leafLower n N xs η z d aL aU) m ≤
      (xs.map fun i => hits (cellPrimes n N i) m).prod * sieveSetIndicator (primeSet z N) m ∧
    (xs.map fun i => hits (cellPrimes n N i) m).prod * sieveSetIndicator (primeSet z N) m ≤
      divisorSum (leafUpper n N xs η z d aU) m := by
  let D := ⌊(N:ℝ)^d⌋₊
  have hq := rosser_divisor_sum_sandwich (band η z N) D hm
    (fun _ h => (band_info h).1) hD hD1
  have h := presievedRosser_pointwise (band_disjoint η z N) _ _ _ _
    hs.lower.prime hs.upper.prime (leafRosser_prime η z N D false)
    (leafRosser_prime η z N D true) hm (hs.pointwise m hm) hq
  rw [band_union hN hη] at h
  have hp : 0 ≤ (xs.map fun i => hits (cellPrimes n N i) m).prod := by
    apply List.prod_nonneg
    intro x hx'
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx'
    exact Nat.cast_nonneg _
  rw [leafLower, leafUpper,
    divisorSum_convolution_of_coprime (mark_coprime hN hx (signed_prime hN hη hs.lower hs.upper D)) hm,
    divisorSum_convolution_of_coprime (mark_coprime hN hx (single_prime hN hη hs.upper D true)) hm,
    mark_divisorSum hN hd hm]
  exact ⟨mul_le_mul_of_nonneg_left h.1 hp, mul_le_mul_of_nonneg_left h.2 hp⟩

theorem leaf_single_abs (hN : 1 ≤ N) (hd : xs.Nodup) (hx : ∀ i ∈ xs, z ≤ bot n i)
    (hη : η ≤ z) (ha : Seed η N a) (D : ℕ) (t : Bool) (r : ℕ) :
    |(mark n N xs * (a * rosserArithmeticWeight (band η z N) D t)) r| ≤ 1 :=
  abs_mul_of_coprime (mark_coprime hN hx (single_prime hN hη ha D t))
    (mark_bounded hN hd) (abs_mul_of_coprime
      (fun _ _ => coprime_of_disjoint_prime_support (band_disjoint η z N)
        ha.prime (leafRosser_prime η z N D t)) ha.bounded
      (rosserArithmeticWeight_abs_le_one _ _ _)) r

theorem leafUpper_bounded (hN : 1 ≤ N) (hd : xs.Nodup) (hx : ∀ i ∈ xs, z ≤ bot n i)
    (hη : η ≤ z) (hu : Seed η N aU) (r : ℕ) :
    |leafUpper n N xs η z d aU r| ≤ (r.divisors.card : ℝ)^3 := by
  by_cases h : r = 0
  · simp [h]
  have hτ : 1 ≤ (r.divisors.card : ℝ) := by
    exact_mod_cast show 1 ≤ r.divisors.card from
      card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr h⟩
  exact (leaf_single_abs hN hd hx hη hu ⌊(N:ℝ)^d⌋₊ true r).trans (one_le_pow₀ hτ)

private lemma rosser_one_eq (P : Finset ℕ) (D : ℕ) :
    rosserArithmeticWeight P D false 1 = rosserArithmeticWeight P D true 1 := by
  change mainRosser P D false 1 = mainRosser P D true 1
  simp [rosser_signed_indicator, rosserPermitted, UpperRosserAdmissibleSet,
    LowerRosserAdmissibleSet]

private lemma signed_leaf_one (w f g a b : ArithmeticFunction ℝ) (he : a 1 = b 1) :
    (w * presievedLower f g a b) 1 = (w * (f * b)) 1 := by
  rw [presievedLower, ArithmeticFunction.mul_apply_one, add_apply,
    ArithmeticFunction.mul_apply_one, ArithmeticFunction.mul_apply_one, sub_apply, he,
    ArithmeticFunction.mul_apply_one, ArithmeticFunction.mul_apply_one]
  ring

private lemma signed_leaf_abs {x y w : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hw : |w| ≤ 1) :
    |x + (y - w)| ≤ 3 := by
  rw [sub_eq_add_neg]
  refine (abs_add_le _ _).trans ?_
  have h := abs_add_le y (-w)
  rw [abs_neg] at h
  linarith

theorem leafLower_bounded (hN : 1 ≤ N) (hd : xs.Nodup) (hx : ∀ i ∈ xs, z ≤ bot n i)
    (hη : η ≤ z) (hl : Seed η N aL) (hu : Seed η N aU) (r : ℕ) :
    |leafLower n N xs η z d aL aU r| ≤ (r.divisors.card : ℝ)^3 := by
  by_cases h : r = 0
  · simp [h]
  by_cases hr : r = 1
  · subst r
    rw [leafLower, signed_leaf_one _ _ _ _ _ (rosser_one_eq _ _)]
    simpa using leaf_single_abs hN hd hx hη hl ⌊(N:ℝ)^d⌋₊ true 1
  have hτ : 2 ≤ (r.divisors.card : ℝ) := by
    have h2 : 1 < r.divisors.card := by
      by_contra! hsmall
      exact hr (card_le_one.mp hsmall r (Nat.mem_divisors_self _ h) 1 (Nat.one_mem_divisors.mpr h))
    exact_mod_cast show 2 ≤ r.divisors.card from h2
  have h3 : (3:ℝ) ≤ (r.divisors.card : ℝ)^3 :=
    le_trans (by norm_num : (3:ℝ) ≤ 2^3) (pow_le_pow_left₀ (by norm_num) hτ _)
  rw [leafLower, presievedLower, sub_mul, mul_add, mul_sub, add_apply, sub_apply]
  exact (signed_leaf_abs (leaf_single_abs hN hd hx hη hu _ false r)
    (leaf_single_abs hN hd hx hη hl _ true r) (leaf_single_abs hN hd hx hη hu _ true r)).trans h3

end WuChen.Mesh
end
