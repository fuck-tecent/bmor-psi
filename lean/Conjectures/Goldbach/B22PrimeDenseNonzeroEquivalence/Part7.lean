import Conjectures.Goldbach.B22PrimeDenseNonzeroEquivalence.Part6

section

-- B22PrimeDenseNonzeroProof.B22CommonDivisorSaving

open Finset Filter
open scoped Classical

namespace B22PrimeDenseNonzeroProof

noncomputable section

open DyadicMixedB4EnergyTail (logBudget one_le_logBudget)

def b22GoodVaughanRestOnMultiples (n D : ℕ) : ℕ → ℕ → ℝ :=
  b22RestrictPhysical (fun m => D ∣ m) (b22GoodVaughanRest n)

def b22GoodPhysicalLargeDivisorError (n : ℕ) : ℂ :=
  ∑ D ∈ Icc 1 n, b22CommonDivisorCoefficient (b22CommonDivisorCutoff n) D *
    b22SeparatedWeighted n (b22GoodVaughanRestOnMultiples n D) (b22GoodVaughanRestOnMultiples n D)

theorem b22GoodPhysicalLargeDivisorError_eq (n : ℕ) :
    b22GoodPhysicalLargeDivisorError n =
      b22SeparatedWeightedPhysicalCut n (b22GoodVaughanRest n) (b22GoodVaughanRest n)
        (fun x y => b22CommonDivisorCutoff n < x.gcd y) :=
  b22SeparatedWeightedlargeCommonDivisor_eq n (b22CommonDivisorCutoff n) _ _

private theorem b22GoodRest_on_divisor_support {n D : ℕ} {a : Atom} (ha : a ∈ atoms n .second)
    (h : b22GoodVaughanRestOnMultiples n D a.short a.long ≠ 0) :
    D ∣ a.physical ∧ D.gcd n ≤ b22PhysicalCutoff n := by
  have hD : D ∣ a.physical := b22RestrictPhysical_support ha h
  have hGood : b22GoodPhysical n a.physical := by
    apply b22RestrictPhysical_support ha (u := b22VaughanRest n)
    intro hZ
    change b22GoodVaughanRest n a.short a.long = 0 at hZ
    exact h (by simp [b22GoodVaughanRestOnMultiples, b22RestrictPhysical, hZ])
  have hG := Nat.dvd_gcd ((Nat.gcd_dvd_left D n).trans hD) (Nat.gcd_dvd_right D n)
  have hm := (mem_Icc.mp (b22Atom_physical_mem_Icc ha)).1
  exact ⟨hD, (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left n hm) hG).trans hGood.1⟩

private theorem b22GoodPhysicalLargeDivisorError_finite_bound {n : ℕ} {T : ℝ} (hn : 1 ≤ n) (hT : 1 ≤ T)
    (hDiv : ∀ d ≤ n, (d.divisors.card : ℝ) ≤ T)
    (hDisjoint : 2 * b22NormalizedArcWidth n * (edgeTwo n : ℝ) < 1) :
    ‖b22GoodPhysicalLargeDivisorError n‖ ≤
      (41 * 16396) * T ^ 11 * logBudget n ^ 6 * (n : ℝ) ^ (47 / 48 : ℝ) := by
  let Z := b22CommonDivisorCutoff n
  let L := logBudget n
  let I := Icc 1 n
  let P := (n : ℝ) ^ (-(1 / 48) : ℝ)
  let B := (41 * 16396) * T ^ 11 * L ^ 5 * (n : ℝ) ^ (47 / 48 : ℝ)
  have hT0 := zero_le_one.trans hT
  have hL0 : 0 ≤ L := zero_le_one.trans (one_le_logBudget n)
  have hB0 : 0 ≤ B := by unfold B; positivity
  have hnR : (0 : ℝ) < n := by exact_mod_cast zero_lt_one.trans_le hn
  have hPow : P * (n : ℝ) = (n : ℝ) ^ (47 / 48 : ℝ) := by
    dsimp only [P]
    rw [← Real.rpow_add_one hnR.ne']
    congr 1
    norm_num
  have hDTerm (D : ℕ) (hD : D ∈ I) :
      ‖b22CommonDivisorCoefficient Z D * b22SeparatedWeighted n
        (b22GoodVaughanRestOnMultiples n D) (b22GoodVaughanRestOnMultiples n D)‖ ≤ B * (D : ℝ)⁻¹ := by
    by_cases hSmall : D ≤ Z
    · rw [b22CommonDivisorCoefficient_eq_zero hSmall, zero_mul, norm_zero]
      exact mul_nonneg hB0 (inv_nonneg.mpr (Nat.cast_nonneg _))
    let U := b22GoodVaughanRestOnMultiples n D
    by_cases hGcd : D.gcd n ≤ b22PhysicalCutoff n
    · have hD0 := (mem_Icc.mp hD).1
      have hnD := (mem_Icc.mp hD).2
      have hC0 : 0 ≤ T ^ 2 * L := by positivity
      have hWeight (a : Atom) (ha : a ∈ atoms n .second) :
          ‖U a.short a.long‖ ≤ T ^ 2 * L :=
        norm_b22RestrictPhysical_le hC0 (norm_b22RestrictPhysical_le hC0
          (norm_b22VaughanRest_le (b22Atom_long_le ha) hT hDiv))
      have hSupp (a : Atom) (ha : a ∈ atoms n .second) (hw : U a.short a.long ≠ 0) :
          D * 1 ∣ a.physical := by simpa only [mul_one] using (b22GoodRest_on_divisor_support ha hw).1
      have hPair := b22SeparatedWeighted_le_of_common_composite_factor hn hD0
        (b22_large_common_divisor_not_dvd hn (lt_of_not_ge hSmall) hGcd) Nat.one_pos
        hDisjoint hDiv hWeight hWeight hSupp hSupp
      simp only [Nat.cast_one, div_one] at hPair
      have hC := b22_compositeArcLiftCost_le hn (lt_of_not_ge hSmall) hGcd
      have hC' : compositeArcLiftCost D (edgeTwo n) n (b22NormalizedArcWidth n) ≤
          T ^ 2 * (16396 * L ^ 2 * P) := hC.trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (Nat.cast_nonneg _) (hDiv D hnD) 2) (by positivity))
      have hc := (norm_b22CommonDivisorCoefficient_le Z D).trans (hDiv D hnD)
      rw [norm_mul]
      calc
        _ ≤ T * ‖b22SeparatedWeighted n U U‖ := mul_le_mul_of_nonneg_right hc (norm_nonneg _)
        _ ≤ T * ((41 * L) * (compositeArcLiftCost D (edgeTwo n) n (b22NormalizedArcWidth n) *
              (((n : ℝ) / (D : ℝ)) * (T ^ 4 * L) ^ 2))) :=
          mul_le_mul_of_nonneg_left hPair hT0
        _ ≤ T * ((41 * L) * ((T ^ 2 * (16396 * L ^ 2 * P)) *
              (((n : ℝ) / (D : ℝ)) * (T ^ 4 * L) ^ 2))) := by
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hC' (by positivity)) (by positivity)) hT0
        _ = _ := by dsimp only [B]; rw [← hPow]; simp only [div_eq_mul_inv]; ring
    · have hZero (a : Atom) (ha : a ∈ atoms n .second) : U a.short a.long = 0 := by
        by_contra hNZ
        exact hGcd (b22GoodRest_on_divisor_support ha hNZ).2
      have hPair : b22SeparatedWeighted n U U = 0 := by
        rw [b22SeparatedWeighted_congr_atoms (u' := fun _ _ => 0) (v' := U) hZero (fun _ _ => rfl)]
        simp [b22SeparatedWeighted, Atom.weight]
      change ‖b22CommonDivisorCoefficient Z D * b22SeparatedWeighted n U U‖ ≤ _
      rw [hPair, mul_zero, norm_zero]
      exact mul_nonneg hB0 (inv_nonneg.mpr (Nat.cast_nonneg _))
  calc
    _ ≤ ∑ D ∈ I, ‖b22CommonDivisorCoefficient Z D * b22SeparatedWeighted n
        (b22GoodVaughanRestOnMultiples n D) (b22GoodVaughanRestOnMultiples n D)‖ := norm_sum_le _ _
    _ ≤ ∑ D ∈ I, B * (D : ℝ)⁻¹ := sum_le_sum hDTerm
    _ = B * ∑ D ∈ I, (D : ℝ)⁻¹ := (mul_sum _ _ _).symm
    _ ≤ B * L := mul_le_mul_of_nonneg_left (harmonic_bound_logBudget n hn) hB0
    _ = _ := by dsimp only [B, L]; ring

/-- The part of the genuine bilateral remainder whose two good physical
addends have a large common divisor has a fixed-target power saving. -/
theorem b22GoodPhysicalLargeDivisorError_power_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      ‖b22GoodPhysicalLargeDivisorError n‖ ≤ C * (n : ℝ) ^ (47 / 48 + ε) :=
  b22_pointwise_power_of_divisor_log_bound (j := 11) (k := 6) (by norm_num) (by decide)
    (eventually_b22WideArc_cover_disjoint.mono fun _ hW hn _ hT hDiv =>
      b22GoodPhysicalLargeDivisorError_finite_bound hn hT hDiv hW) hε

theorem b22GoodPhysicalLargeDivisorError_saving : Saving b22GoodPhysicalLargeDivisorError :=
  b22_saving_of_pointwise_power (by norm_num : (47 / 48 : ℝ) < 1)
    (fun _ => b22GoodPhysicalLargeDivisorError_power_bound)

end

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22CommonDivisorCrossPartition

open Finset
open scoped Classical

namespace B22PrimeDenseNonzeroProof

noncomputable section

def b22CrossLeftOnDivisor (n D : ℕ) : ℂ :=
  ∑ r ∈ b22GoodPrimeMarks n, b22SeparatedWeighted n
    (b22RestrictPhysical (fun m => D ∣ m) (b22GoodVaughanMark n r))
    (b22RestrictPhysical (fun m => D ∣ m) (b22RestrictPhysical (fun m => r ∣ m) (b22GoodVaughanRest n)))

def b22CrossRightOnDivisor (n D : ℕ) : ℂ :=
  ∑ s ∈ b22GoodPrimeMarks n, b22SeparatedWeighted n
    (b22RestrictPhysical (fun m => D ∣ m) (b22RestrictPhysical (fun m => s ∣ m) (b22GoodVaughanRest n)))
    (b22RestrictPhysical (fun m => D ∣ m) (b22GoodVaughanMark n s))

def b22CrossBothOnDivisor (n D : ℕ) : ℂ :=
  ∑ r ∈ b22GoodPrimeMarks n, ∑ s ∈ b22GoodPrimeMarks n, b22SeparatedWeighted n
    (b22RestrictPhysical (fun m => D ∣ m) (b22MarkOnMultiples n r s))
    (b22RestrictPhysical (fun m => D ∣ m) (b22MarkOnMultiples n s r))

def b22BilateralNoCrossOnDivisor (n D : ℕ) : ℂ :=
  ∑ r ∈ b22GoodPrimeMarks n, ∑ s ∈ b22GoodPrimeMarks n, b22SeparatedWeighted n
    (b22RestrictPhysical (fun m => D ∣ m) (b22MarkOffMultiples n r s))
    (b22RestrictPhysical (fun m => D ∣ m) (b22MarkOffMultiples n s r))

def b22CrossErrorOnDivisor (n D : ℕ) : ℂ :=
  b22CrossLeftOnDivisor n D + b22CrossRightOnDivisor n D - b22CrossBothOnDivisor n D

private theorem restricted_mark_expansion {n : ℕ} (hn : 1 ≤ n) {a : Atom} (ha : a ∈ atoms n .second)
    (P : ℕ → Prop) :
    b22RestrictPhysical P (b22GoodVaughanRest n) a.short a.long =
      ∑ r ∈ b22GoodPrimeMarks n, b22RestrictPhysical P (b22GoodVaughanMark n r) a.short a.long :=
  (b22RestrictPhysical_congr P (u := b22GoodVaughanRest n)
    (v := fun a k => ∑ r ∈ b22GoodPrimeMarks n, b22GoodVaughanMark n r a k)
    (b22GoodVaughanRest_eq_sum_prime_marks hn ha)).trans
    (b22RestrictPhysical_sum P (b22GoodPrimeMarks n) (b22GoodVaughanMark n) a.short a.long)

private theorem restricted_cross_expansion {n s : ℕ} (hn : 1 ≤ n) {a : Atom} (ha : a ∈ atoms n .second)
    (P : ℕ → Prop) :
    b22RestrictPhysical P (b22RestrictPhysical (fun m => s ∣ m) (b22GoodVaughanRest n)) a.short a.long =
      ∑ r ∈ b22GoodPrimeMarks n, b22RestrictPhysical P (b22MarkOnMultiples n r s) a.short a.long :=
  (b22RestrictPhysical_congr P (u := b22RestrictPhysical (fun m => s ∣ m) (b22GoodVaughanRest n))
    (v := fun a k => ∑ r ∈ b22GoodPrimeMarks n, b22MarkOnMultiples n r s a k)
    (b22Cross_restrict_sum hn ha)).trans
    (b22RestrictPhysical_sum P (b22GoodPrimeMarks n) (fun r => b22MarkOnMultiples n r s) a.short a.long)

theorem b22Bilateral_onDivisor_noCross_partition {n : ℕ} (hn : 1 ≤ n) (D : ℕ) :
    b22BilateralNoCrossOnDivisor n D + b22CrossErrorOnDivisor n D =
      b22SeparatedWeighted n (b22GoodVaughanRestOnMultiples n D) (b22GoodVaughanRestOnMultiples n D) := by
  let P (m : ℕ) := D ∣ m
  let I := b22GoodPrimeMarks n
  let U (r : ℕ) := b22RestrictPhysical P (b22GoodVaughanMark n r)
  let V (r s : ℕ) := b22RestrictPhysical P (b22MarkOnMultiples n r s)
  have hGood : b22SeparatedWeighted n (b22GoodVaughanRestOnMultiples n D) (b22GoodVaughanRestOnMultiples n D) =
      ∑ r ∈ I, ∑ s ∈ I, b22SeparatedWeighted n (U r) (U s) :=
    b22SeparatedWeighted_expand_on_atoms I I U U
      (fun _ ha => restricted_mark_expansion hn ha P) (fun _ ha => restricted_mark_expansion hn ha P)
  have hLeft : b22CrossLeftOnDivisor n D =
      ∑ r ∈ I, ∑ s ∈ I, b22SeparatedWeighted n (U r) (V s r) := by
    refine sum_congr rfl fun r _ => ?_
    rw [b22SeparatedWeighted_congr_atoms (v' := fun a k => ∑ s ∈ I, V s r a k)
      (fun _ _ => rfl) (fun _ ha => restricted_cross_expansion hn ha P)]
    exact b22SeparatedWeighted_sum_right n _ _ _
  have hRight : b22CrossRightOnDivisor n D =
      ∑ r ∈ I, ∑ s ∈ I, b22SeparatedWeighted n (V r s) (U s) := by
    rw [sum_comm]
    refine sum_congr rfl fun s _ => ?_
    rw [b22SeparatedWeighted_congr_atoms (u' := fun a k => ∑ r ∈ I, V r s a k)
      (fun _ ha => restricted_cross_expansion hn ha P) (fun _ _ => rfl)]
    exact b22SeparatedWeighted_sum_left n _ _ _
  rw [b22CrossErrorOnDivisor, hLeft, hRight, b22CrossBothOnDivisor, b22BilateralNoCrossOnDivisor, hGood]
  dsimp only [I]
  simp only [← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun r _ => sum_congr rfl fun s _ => ?_
  unfold b22SeparatedWeighted
  simp only [← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
  by_cases hD1 : D ∣ a.physical
  · by_cases hD2 : D ∣ b.physical
    · by_cases hShort : balancedShorts n a b <;> by_cases hA : s ∣ a.physical <;> by_cases hB : r ∣ b.physical <;>
        simp [hShort, hD1, hD2, hA, hB, U, V, P, Atom.weight, b22MarkOffMultiples, b22MarkOnMultiples,
          b22RestrictPhysical, ← b22Atom_physical_eq_mul ha, ← b22Atom_physical_eq_mul hb]
    · by_cases hShort : balancedShorts n a b <;> simp [hShort, hD2, U, V, P, Atom.weight,
        b22RestrictPhysical, ← b22Atom_physical_eq_mul hb]
  · by_cases hShort : balancedShorts n a b <;> simp [hShort, hD1, U, V, P, Atom.weight,
      b22RestrictPhysical, ← b22Atom_physical_eq_mul ha]

def b22NoCrossLargeDivisorError (n : ℕ) : ℂ :=
  ∑ D ∈ Icc 1 n, b22CommonDivisorCoefficient (b22CommonDivisorCutoff n) D *
    b22BilateralNoCrossOnDivisor n D

def b22CrossLargeDivisorError (n : ℕ) : ℂ :=
  ∑ D ∈ Icc 1 n, b22CommonDivisorCoefficient (b22CommonDivisorCutoff n) D * b22CrossErrorOnDivisor n D

theorem b22NoCrossLargeDivisorError_eq {n : ℕ} (hn : 1 ≤ n) :
    b22NoCrossLargeDivisorError n = b22GoodPhysicalLargeDivisorError n - b22CrossLargeDivisorError n := by
  unfold b22NoCrossLargeDivisorError b22GoodPhysicalLargeDivisorError b22CrossLargeDivisorError
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun D _ => by rw [← b22Bilateral_onDivisor_noCross_partition hn D]; ring

def b22NoCrossSmallDivisorValue (n : ℕ) : ℂ :=
  ∑ r ∈ b22GoodPrimeMarks n, ∑ s ∈ b22GoodPrimeMarks n,
    b22SeparatedWeightedPhysicalCut n (b22MarkOffMultiples n r s) (b22MarkOffMultiples n s r)
      (fun x y => x.gcd y ≤ b22CommonDivisorCutoff n)

theorem b22BilateralNoCross_commonDivisor_partition (n : ℕ) :
    b22NoCrossSmallDivisorValue n + b22NoCrossLargeDivisorError n = b22BilateralNoCrossValue n := by
  let I := b22GoodPrimeMarks n
  let Z := b22CommonDivisorCutoff n
  have hLarge : b22NoCrossLargeDivisorError n =
      ∑ r ∈ I, ∑ s ∈ I,
        b22SeparatedWeightedPhysicalCut n (b22MarkOffMultiples n r s) (b22MarkOffMultiples n s r)
          (fun x y => Z < x.gcd y) := by
    unfold b22NoCrossLargeDivisorError b22BilateralNoCrossOnDivisor
    simp only [mul_sum]
    rw [sum_comm (s := Icc 1 n) (t := b22GoodPrimeMarks n)]
    refine sum_congr rfl fun r _ => ?_
    rw [sum_comm (s := Icc 1 n) (t := b22GoodPrimeMarks n)]
    exact sum_congr rfl fun s _ => b22SeparatedWeightedlargeCommonDivisor_eq n Z _ _
  rw [hLarge, b22NoCrossSmallDivisorValue, b22BilateralNoCrossValue]
  dsimp only [I]
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun r _ => sum_congr rfl fun s _ => ?_
  unfold b22SeparatedWeightedPhysicalCut b22SeparatedWeighted
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  by_cases hShort : ¬balancedShorts n a b <;> by_cases hCut : a.physical.gcd b.physical ≤ b22CommonDivisorCutoff n <;>
    simp [hShort, hCut, Z, not_lt_of_ge, lt_of_not_ge]

end

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22LcmHarmonic

open Finset
open scoped Classical

namespace B22PrimeDenseNonzeroProof

noncomputable section

/-- Thin a reciprocal sum to the multiples of a fixed divisor. -/
theorem sum_divisor_fractions_le_harmonic (n : ℕ) {g : ℕ} (hg : 0 < g) :
    (∑ D ∈ (Icc 1 n).filter (fun D => g ∣ D), (g : ℝ) / (D : ℝ)) ≤
      ∑ k ∈ Icc 1 n, (k : ℝ)⁻¹ := by
  let S := (Icc 1 n).filter fun D => g ∣ D
  let f (D : ℕ) := D / g
  have hMaps : S.image f ⊆ Icc 1 n := by
    intro k hk
    obtain ⟨D, hD, rfl⟩ := mem_image.mp hk
    obtain ⟨hI, hDiv⟩ := mem_filter.mp hD
    obtain ⟨hD0, hDn⟩ := mem_Icc.mp hI
    exact mem_Icc.mpr ⟨(Nat.le_div_iff_mul_le hg).2 (by simpa using Nat.le_of_dvd hD0 hDiv),
      (Nat.div_le_self _ _).trans hDn⟩
  have hInj : Set.InjOn f (S : Set ℕ) := by
    intro D hD F hF hEq
    exact (Nat.div_mul_cancel (mem_filter.mp hD).2).symm.trans
      ((congrArg (fun z : ℕ => z * g) hEq).trans (Nat.div_mul_cancel (mem_filter.mp hF).2))
  calc
    _ = ∑ D ∈ S, ((f D : ℕ) : ℝ)⁻¹ := by
      refine sum_congr rfl fun D hD => ?_
      obtain ⟨hI, hDiv⟩ := mem_filter.mp hD
      have hD0 : (0 : ℝ) < D := by exact_mod_cast (mem_Icc.mp hI).1
      have hgR : (0 : ℝ) < g := by exact_mod_cast hg
      have hFD : ((f D : ℕ) : ℝ) * g = (D : ℝ) := by exact_mod_cast Nat.div_mul_cancel hDiv
      have hF0 : (0 : ℝ) < (f D : ℕ) := by
        exact_mod_cast (mem_Icc.mp (hMaps (mem_image_of_mem _ hD))).1
      rw [inv_eq_one_div]
      exact (div_eq_div_iff hD0.ne' hF0.ne').2 (by rw [mul_comm (g : ℝ), hFD, one_mul])
    _ = ∑ k ∈ S.image f, (k : ℝ)⁻¹ := by rw [sum_image hInj]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hMaps fun k _ _ => inv_nonneg.mpr (Nat.cast_nonneg k)

/-- Summing the inverses of least common multiples costs a harmonic sum and
one factor equal to the divisor count of the fixed modulus. -/
theorem sum_inverse_lcm_le_harmonic (n : ℕ) {K : ℕ} (hK : 0 < K) :
    (∑ D ∈ Icc 1 n, (D.lcm K : ℝ)⁻¹) ≤
      (K.divisors.card : ℝ) * (K : ℝ)⁻¹ * (∑ d ∈ Icc 1 n, (d : ℝ)⁻¹) := by
  let I := Icc 1 n
  let R := (K : ℝ)⁻¹
  have hKR : (0 : ℝ) < K := by exact_mod_cast hK
  have hR : 0 ≤ R := inv_nonneg.mpr hKR.le
  have hEach (D : ℕ) (hD : D ∈ I) :
      (D.lcm K : ℝ)⁻¹ ≤ ∑ g ∈ K.divisors, if g ∣ D then R * ((g : ℝ) / D) else 0 := by
    have hD0 := (mem_Icc.mp hD).1
    have hDR : (0 : ℝ) < D := by exact_mod_cast hD0
    have hLK : (0 : ℝ) < D.lcm K := by exact_mod_cast Nat.lcm_pos hD0 hK
    have hEq : (D.gcd K : ℝ) * (D.lcm K : ℝ) = (D : ℝ) * K := by exact_mod_cast Nat.gcd_mul_lcm D K
    have hMem := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right D K, hK.ne'⟩
    calc
      _ = R * ((D.gcd K : ℝ) / D) := by
        dsimp only [R]
        field_simp [hLK.ne', hKR.ne', hDR.ne']
        nlinarith only [hEq]
      _ ≤ _ := by
        have hPos (g : ℕ) : 0 ≤ (if g ∣ D then R * ((g : ℝ) / D) else 0) := by split_ifs <;> positivity
        simpa only [ite_eq_left (Nat.gcd_dvd_left D K)] using
          (single_le_sum (f := fun g => if g ∣ D then R * ((g : ℝ) / D) else 0) (fun g _ => hPos g) hMem)
  calc
    _ ≤ ∑ D ∈ I, ∑ g ∈ K.divisors, if g ∣ D then R * ((g : ℝ) / D) else 0 := sum_le_sum hEach
    _ = ∑ g ∈ K.divisors, ∑ D ∈ I, if g ∣ D then R * ((g : ℝ) / D) else 0 := sum_comm
    _ ≤ ∑ _ ∈ K.divisors, R * (∑ d ∈ I, (d : ℝ)⁻¹) := by
      refine sum_le_sum fun g hg => ?_
      have hg0 := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hg).1 hK
      rw [← sum_filter, ← mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_divisor_fractions_le_harmonic n hg0) hR
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_assoc]

end

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22CrossDivisorBudget

open Finset
open scoped Classical

namespace B22PrimeDenseNonzeroProof

noncomputable section

open DyadicMixedB4EnergyTail (logBudget one_le_logBudget)

def b22CrossDivisorWeights (n D : ℕ) : ℝ :=
  2 * (∑ r ∈ b22GoodPrimeMarks n, (D.lcm r : ℝ)⁻¹) +
    ∑ r ∈ b22GoodPrimeMarks n, ∑ s ∈ b22GoodPrimeMarks n,
      if s = r then (D.lcm r : ℝ)⁻¹ else (D.lcm (r * s) : ℝ)⁻¹

private theorem nonzero_of_restrictPhysical {P : ℕ → Prop} {u : ℕ → ℕ → ℝ} {a k : ℕ}
    (h : b22RestrictPhysical P u a k ≠ 0) : u a k ≠ 0 := by
  intro hZ
  exact h (by simp [b22RestrictPhysical, hZ])

private theorem goodPrime_conditions {n r : ℕ} (hr : r ∈ b22GoodPrimeMarks n) :
    cutoff n < r ∧ r.Prime ∧ ¬r ∣ n := by
  obtain ⟨hrI, hP, hN⟩ := mem_filter.mp hr
  exact ⟨(mem_Icc.mp hrI).1, hP, hN⟩

private theorem norm_pair_le_common_lcm {n D d r : ℕ} {T : ℝ} {u v : ℕ → ℕ → ℝ}
    (hn : 1 ≤ n) (hD : 0 < D) (hd : 0 < d) (hrd : r ∣ d) (hr : r ∈ b22GoodPrimeMarks n)
    (hDisjoint : 2 * b22NormalizedArcWidth n * (edgeTwo n : ℝ) < 1)
    (hDiv : ∀ k ≤ n, (k.divisors.card : ℝ) ≤ T)
    (hu : ∀ a ∈ atoms n .second, ‖u a.short a.long‖ ≤ T ^ 2 * logBudget n)
    (hv : ∀ a ∈ atoms n .second, ‖v a.short a.long‖ ≤ T ^ 2 * logBudget n)
    (hU : ∀ a ∈ atoms n .second, u a.short a.long ≠ 0 → D.lcm d ∣ a.physical)
    (hV : ∀ a ∈ atoms n .second, v a.short a.long ≠ 0 → D.lcm d ∣ a.physical) :
    ‖b22SeparatedWeighted n u v‖ ≤ b22CommonPhysicalBudget n T * (D.lcm d : ℝ)⁻¹ := by
  obtain ⟨hCut, hP, hN⟩ := goodPrime_conditions hr
  let s := D.lcm d / r
  have hLC : 0 < D.lcm d := Nat.lcm_pos hD hd
  have hrL : r ∣ D.lcm d := hrd.trans (Nat.dvd_lcm_right D d)
  have hrS : r * s = D.lcm d := Nat.mul_div_cancel' hrL
  have hs : 0 < s := Nat.pos_of_ne_zero (fun h => by rw [h, mul_zero] at hrS; exact hLC.ne' hrS.symm)
  have hrR : (0 : ℝ) < r := by exact_mod_cast hP.pos
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  have hMul : (r : ℝ) * (s : ℝ) = (D.lcm d : ℝ) := by exact_mod_cast hrS
  calc
    _ ≤ b22CommonPhysicalBudget n T * (r : ℝ)⁻¹ * (s : ℝ)⁻¹ :=
      b22SeparatedWeighted_le_harmonic_of_common_physical_factor hn hP hN hCut hs hDisjoint hDiv hu hv
        (by rwa [hrS]) (by rwa [hrS])
    _ = _ := by rw [← hMul]; field_simp [hrR.ne', hsR.ne']

theorem b22CrossErrorOnDivisor_norm_le {n D : ℕ} {T : ℝ} (hn : 1 ≤ n) (hD : 0 < D) (hT : 1 ≤ T)
    (hDiv : ∀ k ≤ n, (k.divisors.card : ℝ) ≤ T)
    (hDisjoint : 2 * b22NormalizedArcWidth n * (edgeTwo n : ℝ) < 1) :
    ‖b22CrossErrorOnDivisor n D‖ ≤ b22CommonPhysicalBudget n T * b22CrossDivisorWeights n D := by
  let I := b22GoodPrimeMarks n
  let B := b22CommonPhysicalBudget n T
  let C := T ^ 2 * logBudget n
  let P (m : ℕ) := D ∣ m
  let U (r : ℕ) := b22RestrictPhysical P (b22GoodVaughanMark n r)
  let V (r : ℕ) := b22RestrictPhysical P (b22RestrictPhysical (fun m => r ∣ m) (b22GoodVaughanRest n))
  let W (r s : ℕ) := b22RestrictPhysical P (b22MarkOnMultiples n r s)
  let F := ∑ r ∈ I, (D.lcm r : ℝ)⁻¹
  let G := ∑ r ∈ I, ∑ s ∈ I, if s = r then (D.lcm r : ℝ)⁻¹ else (D.lcm (r * s) : ℝ)⁻¹
  have hL0 := zero_le_one.trans (one_le_logBudget n)
  have hC0 : 0 ≤ C := mul_nonneg (sq_nonneg _) hL0
  have hRest (a : Atom) (ha : a ∈ atoms n .second) :
      ‖b22GoodVaughanRest n a.short a.long‖ ≤ C :=
    norm_b22RestrictPhysical_le hC0 (norm_b22VaughanRest_le (b22Atom_long_le ha) hT hDiv)
  have hMark (r : ℕ) (a : Atom) (ha : a ∈ atoms n .second) :
      ‖b22GoodVaughanMark n r a.short a.long‖ ≤ C := by
    apply norm_b22RestrictPhysical_le hC0
    refine (norm_b22VaughanMarkedRest_le (b22Atom_long_le ha) hT hDiv).trans ?_
    exact mul_le_mul_of_nonneg_right (by nlinarith only [hT, sq_nonneg (T - 1)]) hL0
  have hU (r : ℕ) (a : Atom) (ha : a ∈ atoms n .second) :
      U r a.short a.long ≠ 0 → D.lcm r ∣ a.physical := fun h =>
    Nat.lcm_dvd (b22RestrictPhysical_support ha h)
      (b22GoodVaughanMark_support hn ha (nonzero_of_restrictPhysical h)).2.1
  have hV (r : ℕ) (a : Atom) (ha : a ∈ atoms n .second) :
      V r a.short a.long ≠ 0 → D.lcm r ∣ a.physical := fun h =>
    Nat.lcm_dvd (b22RestrictPhysical_support ha h)
      (b22RestrictPhysical_support ha (nonzero_of_restrictPhysical h))
  have hW (r s : ℕ) (a : Atom) (ha : a ∈ atoms n .second) (h : W r s a.short a.long ≠ 0) :
      D ∣ a.physical ∧ r ∣ a.physical ∧ s ∣ a.physical := by
    have hInner : b22MarkOnMultiples n r s a.short a.long ≠ 0 := nonzero_of_restrictPhysical h
    exact ⟨b22RestrictPhysical_support ha h,
      (b22GoodVaughanMark_support hn ha (nonzero_of_restrictPhysical hInner)).2.1,
      b22RestrictPhysical_support ha hInner⟩
  have hWeightU (r : ℕ) (a : Atom) (ha : a ∈ atoms n .second) : ‖U r a.short a.long‖ ≤ C :=
    norm_b22RestrictPhysical_le hC0 (hMark r a ha)
  have hWeightV (r : ℕ) (a : Atom) (ha : a ∈ atoms n .second) : ‖V r a.short a.long‖ ≤ C :=
    norm_b22RestrictPhysical_le hC0 (norm_b22RestrictPhysical_le hC0 (hRest a ha))
  have hWeightW (r s : ℕ) (a : Atom) (ha : a ∈ atoms n .second) : ‖W r s a.short a.long‖ ≤ C :=
    norm_b22RestrictPhysical_le hC0 (norm_b22RestrictPhysical_le hC0 (hMark r a ha))
  have hLeft : ‖b22CrossLeftOnDivisor n D‖ ≤ B * F := by
    unfold b22CrossLeftOnDivisor F
    rw [mul_sum]
    exact (norm_sum_le _ _).trans (sum_le_sum fun r hr =>
      norm_pair_le_common_lcm hn hD (goodPrime_conditions hr).2.1.pos (dvd_refl r) hr hDisjoint hDiv
        (hWeightU r) (hWeightV r) (hU r) (hV r))
  have hRight : ‖b22CrossRightOnDivisor n D‖ ≤ B * F := by
    unfold b22CrossRightOnDivisor F
    rw [mul_sum]
    exact (norm_sum_le _ _).trans (sum_le_sum fun r hr =>
      norm_pair_le_common_lcm hn hD (goodPrime_conditions hr).2.1.pos (dvd_refl r) hr hDisjoint hDiv
        (hWeightV r) (hWeightU r) (hV r) (hU r))
  have hBothTerm (r s : ℕ) (hr : r ∈ I) (hs : s ∈ I) :
      ‖b22SeparatedWeighted n (W r s) (W s r)‖ ≤ B *
        (if s = r then (D.lcm r : ℝ)⁻¹ else (D.lcm (r * s) : ℝ)⁻¹) := by
    have hrP := (goodPrime_conditions hr).2.1
    have hsP := (goodPrime_conditions hs).2.1
    by_cases hEq : s = r
    · subst s
      rw [ite_eq_left rfl]
      have hSupport (a : Atom) (ha : a ∈ atoms n .second) (h : W r r a.short a.long ≠ 0) :
          D.lcm r ∣ a.physical := Nat.lcm_dvd (hW r r a ha h).1 (hW r r a ha h).2.1
      exact norm_pair_le_common_lcm hn hD hrP.pos (dvd_refl r) hr hDisjoint hDiv
        (hWeightW r r) (hWeightW r r) hSupport hSupport
    · rw [ite_eq_right hEq]
      have hCo := (Nat.coprime_primes hrP hsP).2 (Ne.symm hEq)
      refine norm_pair_le_common_lcm hn hD (Nat.mul_pos hrP.pos hsP.pos) (dvd_mul_right r s) hr hDisjoint hDiv
        (hWeightW r s) (hWeightW s r) (fun a ha h => ?_) (fun a ha h => ?_)
      · obtain ⟨hD', hr', hs'⟩ := hW r s a ha h
        exact Nat.lcm_dvd hD' (hCo.mul_dvd_of_dvd_of_dvd hr' hs')
      · obtain ⟨hD', hs', hr'⟩ := hW s r a ha h
        exact Nat.lcm_dvd hD' (hCo.mul_dvd_of_dvd_of_dvd hr' hs')
  have hBoth : ‖b22CrossBothOnDivisor n D‖ ≤ B * G := by
    unfold b22CrossBothOnDivisor G
    simp only [mul_sum]
    exact (norm_sum_le _ _).trans (sum_le_sum fun r hr =>
      (norm_sum_le _ _).trans (sum_le_sum fun s hs => hBothTerm r s hr hs))
  calc
    _ ≤ (‖b22CrossLeftOnDivisor n D‖ + ‖b22CrossRightOnDivisor n D‖) + ‖b22CrossBothOnDivisor n D‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ (B * F + B * F) + B * G := add_le_add (add_le_add hLeft hRight) hBoth
    _ = _ := by change _ = B * (2 * F + G); ring

end

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22CrossDivisorSaving

open Finset Filter
open scoped Classical

namespace B22PrimeDenseNonzeroProof

noncomputable section

open DyadicMixedB4EnergyTail (logBudget one_le_logBudget)

private theorem prime_divisors_card {r : ℕ} (hr : r.Prime) : r.divisors.card = 2 := by
  simpa only [pow_one, card_map, card_range] using congrArg Finset.card (Nat.divisors_prime_pow hr 1)

private theorem good_marks_harmonic {n : ℕ} (hn : 1 ≤ n) :
    (∑ r ∈ b22GoodPrimeMarks n, (r : ℝ)⁻¹) ≤ logBudget n :=
  (sum_le_sum_of_subset_of_nonneg (b22GoodPrimeMarks_subset n) (fun r _ _ => by positivity)).trans
    (harmonic_bound_logBudget n hn)

private theorem b22_sumCrossDivisorWeights_le {n : ℕ} (hn : 1 ≤ n) :
    (∑ D ∈ Icc 1 n, b22CrossDivisorWeights n D) ≤ 10 * logBudget n ^ 3 := by
  let I := b22GoodPrimeMarks n
  let J := Icc 1 n
  let L := logBudget n
  let F (r : ℕ) := (r : ℝ)⁻¹
  let A (D r : ℕ) := (D.lcm r : ℝ)⁻¹
  let G (D r s : ℕ) := if s = r then A D r else A D (r * s)
  have hL1 : 1 ≤ L := one_le_logBudget n
  have hL0 := zero_le_one.trans hL1
  have hInv : (∑ r ∈ I, F r) ≤ L := good_marks_harmonic hn
  have hLcm (d : ℕ) (hd : 0 < d) :
      (∑ D ∈ J, A D d) ≤ (d.divisors.card : ℝ) * F d * L :=
    (sum_inverse_lcm_le_harmonic n hd).trans (mul_le_mul_of_nonneg_left (harmonic_bound_logBudget n hn)
      (by positivity))
  have hPrime (r : ℕ) (hr : r ∈ I) : r.Prime := (mem_filter.mp hr).2.1
  have hOne (r : ℕ) (hr : r ∈ I) : (∑ D ∈ J, A D r) ≤ (2 * L) * F r := by
    calc
      _ ≤ (r.divisors.card : ℝ) * F r * L := hLcm r (hPrime r hr).pos
      _ = _ := by rw [prime_divisors_card (hPrime r hr)]; push_cast; ring
  have hSumOne : (∑ D ∈ J, ∑ r ∈ I, A D r) ≤ (2 * L) * L := by
    rw [sum_comm]
    calc
      _ ≤ ∑ r ∈ I, (2 * L) * F r := sum_le_sum hOne
      _ = (2 * L) * ∑ r ∈ I, F r := (mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hInv (by positivity)
  have hTwo (r s : ℕ) (hr : r ∈ I) (hs : s ∈ I) :
      (∑ D ∈ J, G D r s) ≤ (if s = r then (2 * L) * F r else 0) + (4 * L * F r) * F s := by
    by_cases hEq : s = r
    · subst s
      simp only [G, ite_eq_left rfl]
      exact (hOne r hr).trans (le_add_of_nonneg_right (by positivity))
    · simp only [G, ite_eq_right hEq, zero_add]
      have hR := hPrime r hr
      have hS := hPrime s hs
      have hCo := (Nat.coprime_primes hR hS).2 (Ne.symm hEq)
      calc
        _ ≤ ((r * s).divisors.card : ℝ) * F (r * s) * L :=
          hLcm (r * s) (Nat.mul_pos hR.pos hS.pos)
        _ = _ := by
          rw [hCo.card_divisors_mul, prime_divisors_card hR, prime_divisors_card hS]
          dsimp only [F]
          push_cast
          have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast hR.ne_zero
          have hs0 : (s : ℝ) ≠ 0 := by exact_mod_cast hS.ne_zero
          field_simp [hr0, hs0]
  have hRow (r : ℕ) (hr : r ∈ I) :
      (∑ s ∈ I, ∑ D ∈ J, G D r s) ≤ (2 * L + 4 * L ^ 2) * F r := by
    calc
      _ ≤ ∑ s ∈ I, ((if s = r then (2 * L) * F r else 0) + (4 * L * F r) * F s) :=
        sum_le_sum fun s hs => hTwo r s hr hs
      _ = (2 * L) * F r + (4 * L * F r) * ∑ s ∈ I, F s := by
        rw [sum_add_distrib, mul_sum]
        simp [hr]
      _ ≤ (2 * L) * F r + (4 * L * F r) * L :=
        (add_le_add) le_rfl (mul_le_mul_of_nonneg_left hInv (by positivity))
      _ = _ := by ring
  have hSumTwo : (∑ D ∈ J, ∑ r ∈ I, ∑ s ∈ I, G D r s) ≤ (2 * L + 4 * L ^ 2) * L := by
    rw [sum_comm (s := J) (t := I)]
    calc
      _ = ∑ r ∈ I, ∑ s ∈ I, ∑ D ∈ J, G D r s := sum_congr rfl fun r _ => sum_comm
      _ ≤ ∑ r ∈ I, (2 * L + 4 * L ^ 2) * F r := sum_le_sum hRow
      _ = (2 * L + 4 * L ^ 2) * ∑ r ∈ I, F r := (mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hInv (by positivity)
  unfold b22CrossDivisorWeights
  change (∑ D ∈ J, ((2 * (∑ r ∈ I, A D r)) + (∑ r ∈ I, ∑ s ∈ I, G D r s))) ≤ 10 * L ^ 3
  rw [sum_add_distrib, ← mul_sum]
  calc
    _ ≤ 2 * ((2 * L) * L) + (2 * L + 4 * L ^ 2) * L :=
      (add_le_add) (mul_le_mul_of_nonneg_left hSumOne (by norm_num)) hSumTwo
    _ ≤ _ := by nlinarith only [mul_nonneg (sq_nonneg L) (sub_nonneg.mpr hL1)]

private theorem b22CrossLargeDivisorError_finite_bound {n : ℕ} {T : ℝ} (hn : 1 ≤ n) (hT : 1 ≤ T)
    (hDiv : ∀ d ≤ n, (d.divisors.card : ℝ) ≤ T)
    (hDisjoint : 2 * b22NormalizedArcWidth n * (edgeTwo n : ℝ) < 1) :
    ‖b22CrossLargeDivisorError n‖ ≤
      (10 * (41 * 16388)) * T ^ 9 * logBudget n ^ 8 * (n : ℝ) ^ (15 / 16 : ℝ) := by
  let Z := b22CommonDivisorCutoff n
  let I := Icc 1 n
  let B := b22CommonPhysicalBudget n T
  have hT0 := zero_le_one.trans hT
  have hB := b22CommonPhysicalBudget_nonneg n T
  calc
    _ ≤ ∑ D ∈ I, ‖b22CommonDivisorCoefficient Z D * b22CrossErrorOnDivisor n D‖ := norm_sum_le _ _
    _ ≤ ∑ D ∈ I, (T * B) * b22CrossDivisorWeights n D := by
      refine sum_le_sum fun D hD => ?_
      rw [norm_mul, mul_assoc]
      have hC := (norm_b22CommonDivisorCoefficient_le Z D).trans (hDiv D (mem_Icc.mp hD).2)
      exact mul_le_mul hC (b22CrossErrorOnDivisor_norm_le hn (mem_Icc.mp hD).1 hT hDiv hDisjoint)
        (norm_nonneg _) hT0
    _ = (T * B) * ∑ D ∈ I, b22CrossDivisorWeights n D := (mul_sum _ _ _).symm
    _ ≤ (T * B) * (10 * logBudget n ^ 3) :=
      mul_le_mul_of_nonneg_left (b22_sumCrossDivisorWeights_le hn) (mul_nonneg hT0 hB)
    _ = _ := by dsimp only [B, b22CommonPhysicalBudget]; ring

theorem b22CrossLargeDivisorError_power_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      ‖b22CrossLargeDivisorError n‖ ≤ C * (n : ℝ) ^ (15 / 16 + ε) :=
  b22_pointwise_power_of_divisor_log_bound (j := 9) (k := 8) (by norm_num) (by decide)
    (eventually_b22WideArc_cover_disjoint.mono fun _ hW hn _ hT hDiv =>
      b22CrossLargeDivisorError_finite_bound hn hT hDiv hW) hε

theorem b22CrossLargeDivisorError_saving : Saving b22CrossLargeDivisorError :=
  b22_saving_of_pointwise_power (by norm_num : (15 / 16 : ℝ) < 1)
    (fun _ => b22CrossLargeDivisorError_power_bound)

theorem b22NoCrossLargeDivisorError_power_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      ‖b22NoCrossLargeDivisorError n‖ ≤ C * (n : ℝ) ^ (47 / 48 + ε) := by
  obtain ⟨C, hC, hGood⟩ := b22GoodPhysicalLargeDivisorError_power_bound hε
  obtain ⟨B, hB, hCross⟩ := b22CrossLargeDivisorError_power_bound hε
  refine ⟨C + B, add_pos hC hB, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ), hGood, hCross] with n hn hG hX
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hPow : (n : ℝ) ^ (15 / 16 + ε) ≤ (n : ℝ) ^ (47 / 48 + ε) :=
    Real.rpow_le_rpow_of_exponent_le hnR (by linarith)
  rw [b22NoCrossLargeDivisorError_eq hn, add_mul]
  exact (norm_sub_le _ _).trans (add_le_add hG (hX.trans (mul_le_mul_of_nonneg_left hPow hB.le)))

theorem b22NoCrossLargeDivisorError_saving : Saving b22NoCrossLargeDivisorError :=
  b22_saving_of_pointwise_power (by norm_num : (47 / 48 : ℝ) < 1)
    (fun _ => b22NoCrossLargeDivisorError_power_bound)

end

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22SmallCommonDivisorExceptional

open Finset

namespace B22PrimeDenseNonzeroProof

noncomputable section

/-- Control on the same sparse even targets, with exact original weights,
uncrossed prime marks, and a small gcd of the two physical addends. -/
def B22SmallCommonDivisorExceptional : Prop :=
  ∀ e : ℝ, 0 < e → ∃ X₀ : ℕ, ∀ k n : ℕ, X₀ ≤ 2 ^ k →
    n ∈ b22SeparatedBilateralExceptionalTargets (2 ^ k) →
      ‖b22NoCrossSmallDivisorValue n‖ ≤ e * (n : ℝ)

theorem b22Separated_iff_smallCommonDivisor_exceptional :
    B22Separated ↔ B22SmallCommonDivisorExceptional := by
  rw [b22Separated_iff_primeSupport_exceptional]
  constructor
  · intro h e he
    obtain ⟨N, hN⟩ := h (e / 2) (half_pos he)
    obtain ⟨M, hM⟩ := b22NoCrossLargeDivisorError_saving (e / 2) (half_pos he)
    refine ⟨max N M, fun k n hk hn => ?_⟩
    have hTarget := mem_filter.mp (mem_filter.mp hn).1
    have hXn := (mem_Icc.mp hTarget.1).1
    have hOriginal := hN k n ((le_max_left N M).trans hk) hn
    have hError := hM n (((le_max_right N M).trans hk).trans hXn) hTarget.2
    rw [eq_sub_of_add_eq (b22BilateralNoCross_commonDivisor_partition n)]
    exact (norm_sub_le _ _).trans (by linarith only [hOriginal, hError])
  · intro h e he
    obtain ⟨N, hN⟩ := h (e / 2) (half_pos he)
    obtain ⟨M, hM⟩ := b22NoCrossLargeDivisorError_saving (e / 2) (half_pos he)
    refine ⟨max N M, fun k n hk hn => ?_⟩
    have hTarget := mem_filter.mp (mem_filter.mp hn).1
    have hXn := (mem_Icc.mp hTarget.1).1
    have hNew := hN k n ((le_max_left N M).trans hk) hn
    have hError := hM n (((le_max_right N M).trans hk).trans hXn) hTarget.2
    rw [← b22BilateralNoCross_commonDivisor_partition n]
    exact (norm_add_le _ _).trans (by linarith only [hNew, hError])

theorem b22_recovery_of_smallCommonDivisor_exceptional (hBalanced : B22Balanced)
    (hRest : B22SmallCommonDivisorExceptional) : Frozen.B22 :=
  b22_recovery hBalanced (b22Separated_iff_smallCommonDivisor_exceptional.mpr hRest)

end

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22RationalArcKernel

open Finset MeasureTheory Set
open scoped Classical

namespace B22PrimeDenseNonzeroProof

noncomputable section

def b22RamanujanPhase (q : ℕ) (h : ℤ) : ℂ :=
  ∑ a ∈ (range q).filter (fun a => a.Coprime q), phase ((h : ℝ) * (a : ℝ) / q)

private theorem integral_mode_translate (h : ℤ) (a b c : ℝ) :
    (∫ t in (a + c)..(b + c), mode h t) =
      phase ((h : ℝ) * c) * (∫ t in a..b, mode h t) := by
  rw [← intervalIntegral.integral_comp_add_right]
  simp_rw [show ∀ x : ℝ, mode h (x + c) = phase ((h : ℝ) * c) * mode h x from fun x => by
    unfold mode
    rw [phase_add]
    congr 1
    ring]
  exact intervalIntegral.integral_const_mul _ _

private theorem kernel_inter_unitInterval (S : Set ℝ) (h : ℤ) :
    kernel S h = kernel (S ∩ Icc 0 1) h := by
  unfold kernel
  apply intervalIntegral.integral_congr
  intro x hx
  have hx' : x ∈ Icc (0 : ℝ) 1 := by
    simpa only [Set.uIcc_of_le zero_le_one] using hx
  simp [indicator_apply, hx']

private theorem kernel_eq_integral_of_closedInterval {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (h : ℤ) :
    kernel (Icc a b) h = ∫ t in a..b, mode h t := by
  unfold kernel
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le hab,
    integral_indicator measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc]
  have hAlmost : Icc a b =ᵐ[volume] Ioc a b :=
    (Ioc_ae_eq_Icc' (measure_singleton a)).symm
  have hSub : Ioc a b ⊆ Ioc (0 : ℝ) 1 := fun x hx => ⟨ha.trans_lt hx.1, hx.2.trans hb⟩
  have hRef : Ioc (0 : ℝ) 1 =ᵐ[volume] Ioc (0 : ℝ) 1 := by rfl
  exact (setIntegral_congr_set (ae_eq_set_inter hAlmost hRef)).trans
    (by rw [inter_eq_left.mpr hSub])

private theorem rationalArcWindow_eq_Icc {q a : ℕ} {w : ℝ} (hq : 0 < q) :
    rationalArcWindow q a w =
      Icc ((a : ℝ) / q - w / q) ((a : ℝ) / q + w / q) := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  ext x
  change (q : ℝ) * |x - (a : ℝ) / q| ≤ w ↔ _
  rw [← le_div_iff₀' hqr, abs_le, Set.mem_Icc]
  constructor <;> intro h <;> constructor <;> linarith only [h.1, h.2]

private theorem kernel_arcWindow_interior {q a : ℕ} {w : ℝ} (hw : 0 ≤ w) (hwOne : w < 1)
    (hq : 1 < q) (ha : a ≤ q) (hc : a.Coprime q) (h : ℤ) :
    kernel (rationalArcWindow q a w) h =
      phase ((h : ℝ) * (a : ℝ) / q) * ∫ t in (-(w / q))..(w / q), mode h t := by
  have hq0 := zero_lt_one.trans hq
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq0
  have ha0 : 1 ≤ a := by
    by_contra! ha0
    have : a = 0 := by omega
    subst a
    simp at hc
    omega
  have haq : a + 1 ≤ q := by
    by_contra! hh
    have : a = q := by omega
    subst a
    simp at hc
    omega
  have haR : (1 : ℝ) ≤ a := by exact_mod_cast ha0
  have haqR : (a : ℝ) + 1 ≤ q := by exact_mod_cast haq
  have hwl : 0 ≤ w / (q : ℝ) := div_nonneg hw hqr.le
  have hLow : 0 ≤ (a : ℝ) / q - w / q := by
    rw [← sub_div]
    exact div_nonneg (sub_nonneg.mpr (hwOne.le.trans haR)) hqr.le
  have hHigh : (a : ℝ) / q + w / q ≤ 1 := by
    rw [← add_div, div_le_one hqr]
    linarith only [haqR, hwOne]
  rw [rationalArcWindow_eq_Icc hq0, kernel_eq_integral_of_closedInterval hLow (by linarith) hHigh]
  have hs := integral_mode_translate h (-(w / (q : ℝ))) (w / (q : ℝ)) ((a : ℝ) / q)
  rw [show -(w / (q : ℝ)) + (a : ℝ) / q = (a : ℝ) / q - w / q by ring,
    (add_comm) (w / (q : ℝ)) ((a : ℝ) / q), ← mul_div_assoc] at hs
  exact hs

private theorem kernel_arcWindow_endpoints {w : ℝ} (hw : 0 ≤ w) (hwOne : w ≤ 1) (h : ℤ) :
    kernel (rationalArcWindow 1 0 w) h + kernel (rationalArcWindow 1 1 w) h =
      ∫ t in (-w)..w, mode h t := by
  have h0 : kernel (rationalArcWindow 1 0 w) h = ∫ t in (0 : ℝ)..w, mode h t := by
    rw [rationalArcWindow_eq_Icc (by decide), kernel_inter_unitInterval]
    simp only [Nat.cast_zero, Nat.cast_one, div_one, zero_sub, zero_add]
    have hSet : Icc (-w) w ∩ Icc 0 1 = Icc 0 w := by
      ext x
      simp only [mem_inter_iff, Set.mem_Icc]
      constructor
      · exact fun hx => ⟨hx.2.1, hx.1.2⟩
      · exact fun hx => ⟨⟨(neg_nonpos.mpr hw).trans hx.1, hx.2⟩, hx.1, hx.2.trans hwOne⟩
    rw [hSet]
    exact kernel_eq_integral_of_closedInterval le_rfl hw hwOne h
  have h1 : kernel (rationalArcWindow 1 1 w) h = ∫ t in (-w)..(0 : ℝ), mode h t := by
    rw [rationalArcWindow_eq_Icc (by decide), kernel_inter_unitInterval]
    simp only [Nat.cast_one, div_one]
    have hSet : Icc (1 - w) (1 + w) ∩ Icc 0 1 = Icc (1 - w) 1 := by
      ext x
      simp only [mem_inter_iff, Set.mem_Icc]
      constructor
      · exact fun hx => ⟨hx.1.1, hx.2.2⟩
      · exact fun hx => ⟨⟨hx.1, hx.2.trans (le_add_of_nonneg_right hw)⟩, (sub_nonneg.mpr hwOne).trans hx.1, hx.2⟩
    rw [hSet, kernel_eq_integral_of_closedInterval (sub_nonneg.mpr hwOne) (sub_le_self _ hw) le_rfl]
    have hs := integral_mode_translate h (-w) 0 1
    simpa only [show -w + 1 = 1 - w by ring, zero_add, mul_one, phase_intCast, one_mul] using hs
  rw [h0, h1, add_comm]
  have hCont : Continuous (mode h) := by unfold mode phase; fun_prop
  exact intervalIntegral.integral_add_adjacent_intervals
    (hCont.intervalIntegrable _ _) (hCont.intervalIntegrable _ _)

private theorem kernel_arcWindow_sum_numerators {q : ℕ} {w : ℝ} (hw : 0 ≤ w)
    (hwOne : w < 1) (hq : 0 < q) (h : ℤ) :
    (∑ a ∈ (range (q + 1)).filter (fun a => a.Coprime q), kernel (rationalArcWindow q a w) h) =
      b22RamanujanPhase q h * ∫ t in (-(w / q))..(w / q), mode h t := by
  by_cases hq1 : q = 1
  · subst q
    simpa [sum_filter, sum_range_succ, b22RamanujanPhase, phase] using kernel_arcWindow_endpoints hw hwOne.le h
  · have hq2 : 1 < q := by omega
    have hFilter : (range (q + 1)).filter (fun a => a.Coprime q) =
        (range q).filter (fun a => a.Coprime q) := by
      ext a
      simp only [mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨ha, hc⟩
        refine ⟨lt_of_le_of_ne (Nat.le_of_lt_succ ha) ?_, hc⟩
        intro hh
        subst a
        simp at hc
        omega
      · exact fun ha => ⟨ha.1.trans (Nat.lt_succ_self q), ha.2⟩
    rw [hFilter, b22RamanujanPhase, sum_mul]
    refine sum_congr rfl fun a ha => ?_
    exact kernel_arcWindow_interior hw hwOne hq2 (mem_range.mp (mem_filter.mp ha).1).le (mem_filter.mp ha).2 h

private theorem kernel_cover_eq_sum_centers {Q : ℕ} {w : ℝ} (hw : 0 ≤ w)
    (hwQ : 2 * w * Q < 1) (h : ℤ) :
    kernel (rationalArcCover Q w) h =
      ∑ c ∈ reducedArcCenters Q, kernel (rationalArcWindow c.1 c.2 w) h := by
  let S := reducedArcCenters Q
  have hFun (x : ℝ) : (rationalArcCover Q w).indicator (mode h) x =
      ∑ c ∈ S, (rationalArcWindow c.1 c.2 w).indicator (mode h) x := by
    by_cases hx : x ∈ rationalArcCover Q w
    · obtain ⟨q, a, hC, hW⟩ := hx
      have hmem : (q, a) ∈ S := mem_reducedArcCenters.mpr hC
      rw [sum_eq_single_of_mem (q, a) hmem]
      · rw [indicator_of_mem (show x ∈ rationalArcCover Q w from ⟨q,a,hC,hW⟩), indicator_of_mem hW]
      · intro c hc hneq
        obtain ⟨r, b⟩ := c
        have hn := mem_reducedArcCenters.mp hc
        apply indicator_of_notMem
        intro hne
        exact (Set.disjoint_left.mp
          (rationalArcWindow_disjoint hw hwQ hn.1 hC.1 hn.2.1 hC.2.1 hn.2.2.2 hC.2.2.2 hneq)) hne hW
    · rw [indicator_of_notMem hx]
      symm
      refine sum_eq_zero fun c hc => indicator_of_notMem (fun hh => hx ?_) _
      exact ⟨c.1, c.2, mem_reducedArcCenters.mp hc, hh⟩
  unfold kernel
  simp_rw [hFun]
  exact intervalIntegral.integral_finsetSum fun c _ =>
    kernel_integrable _ (measurableSet_rationalArcWindow c.1 c.2 w) h

/-- Fourier decomposition of the actual wide arc cover. The two half
windows at the ends of the period contribute one full window. -/
theorem b22Kernel_rationalArcCover_eq_ramanujan {Q : ℕ} {w : ℝ} (hQ : 0 < Q)
    (hw : 0 ≤ w) (hwQ : 2 * w * Q < 1) (h : ℤ) :
    kernel (rationalArcCover Q w) h =
      ∑ q ∈ Icc 1 Q, b22RamanujanPhase q h * ∫ t in (-(w / q))..(w / q), mode h t := by
  have hQ' : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hwOne : w < 1 := by nlinarith only [hwQ, mul_le_mul_of_nonneg_left hQ' hw, hw]
  rw [kernel_cover_eq_sum_centers hw hwQ, reducedArcCenters, sum_filter, sum_product]
  refine sum_congr rfl fun q hq => ?_
  rw [← kernel_arcWindow_sum_numerators hw hwOne (mem_Icc.mp hq).1 h, sum_filter]
  refine sum_subset (range_mono (Nat.succ_le_succ (mem_Icc.mp hq).2)) ?_ |>.symm.trans ?_
  · intro a _ ha
    rw [ite_eq_right]
    exact fun hC => ha (mem_range.mpr (Nat.lt_succ_of_le hC.1))
  · exact sum_congr rfl fun a ha => by
      simp only [and_iff_right (Nat.le_of_lt_succ (Finset.mem_range.mp ha))]

end

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22KernelAbsoluteMass

open Finset MeasureTheory
open scoped Classical

namespace B22PrimeDenseNonzeroProof

noncomputable section

open DyadicMixedB4EnergyTail (logBudget one_le_logBudget)

private def modeFrequency (h : ℤ) : ℂ := ((2 * Real.pi * (h : ℝ) : ℝ) : ℂ) * Complex.I

private theorem norm_modeFrequency (h : ℤ) :
    ‖modeFrequency h‖ = 2 * Real.pi * (h.natAbs : ℝ) := by
  unfold modeFrequency
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 2 * Real.pi by positivity), ← Int.cast_abs, ← Nat.cast_natAbs]

private theorem integral_mode_endpoints (h : ℤ) (hh : h ≠ 0) (a b : ℝ) :
    (∫ t in a..b, mode h t) = (mode h b - mode h a) / modeFrequency h := by
  have hz : modeFrequency h ≠ 0 := by
    intro h0
    have hh0 : h.natAbs ≠ 0 := by simpa using hh
    have habs : (0 : ℝ) < (h.natAbs : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hh0
    have hp : 0 < ‖modeFrequency h‖ := by rw [norm_modeFrequency]; positivity
    simp [h0] at hp
  have hMode (t : ℝ) : mode h t = Complex.exp (modeFrequency h * (t : ℂ)) := by
    unfold mode modeFrequency phase
    congr 1
    push_cast
    ring
  simpa only [hMode] using integral_exp_mul_complex (a := a) (b := b) hz

private theorem norm_mode_integral_le_inv_natAbs (h : ℤ) (hh : h ≠ 0) (a b : ℝ) :
    ‖∫ t in a..b, mode h t‖ ≤ (h.natAbs : ℝ)⁻¹ := by
  have hh0 : h.natAbs ≠ 0 := by simpa using hh
  have habs : (0 : ℝ) < (h.natAbs : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hh0
  have hPi : 1 ≤ Real.pi := by linarith only [Real.pi_gt_three]
  have hNum : ‖mode h b - mode h a‖ ≤ 2 := by
    exact (norm_sub_le _ _).trans_eq (by norm_num [mode, norm_circle_phase])
  rw [integral_mode_endpoints h hh, norm_div, norm_modeFrequency, inv_eq_one_div]
  calc
    _ ≤ 2 / (2 * Real.pi * (h.natAbs : ℝ)) :=
      div_le_div_of_nonneg_right hNum (by positivity)
    _ ≤ 2 / (2 * (h.natAbs : ℝ)) := by
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      nlinarith only [mul_le_mul_of_nonneg_right hPi habs.le]
    _ = _ := by field_simp [habs.ne']

theorem kernel_compl_eq_neg_of_ne_zero {S : Set ℝ} (hS : MeasurableSet S) {h : ℤ} (hh : h ≠ 0) :
    kernel Sᶜ h = -kernel S h := by
  have hFull : (∫ t in (0 : ℝ)..1, mode h t) = 0 := by
    have hOne : mode h 1 = 1 := by simpa only [mode, mul_one] using phase_intCast h
    have hZero : mode h 0 = 1 := by simp [mode, phase]
    rw [integral_mode_endpoints h hh, hOne, hZero, sub_self, zero_div]
  have hSum : kernel Sᶜ h + kernel S h = ∫ t in (0 : ℝ)..1, mode h t := by
    unfold kernel
    rw [← intervalIntegral.integral_add (kernel_integrable _ hS.compl h) (kernel_integrable _ hS h)]
    exact intervalIntegral.integral_congr fun t _ => by
      by_cases ht : t ∈ S <;> simp [ht]
  exact eq_neg_iff_add_eq_zero.mpr (hSum.trans hFull)

private theorem norm_kernel_le_one {S : Set ℝ} (hS : MeasurableSet S) (h : ℤ) :
    ‖kernel S h‖ ≤ 1 := by
  have hi := (kernel_integrable S hS h).norm
  have hj : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 1 := intervalIntegrable_const
  calc
    _ ≤ ∫ t in (0 : ℝ)..1, ‖S.indicator (mode h) t‖ :=
      intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _ ≤ ∫ _ in (0 : ℝ)..1, (1 : ℝ) := by
      apply intervalIntegral.integral_mono_on zero_le_one hi hj
      intro t _
      by_cases ht : t ∈ S <;> simp [ht, mode, norm_circle_phase]
    _ = _ := by simp

private theorem b22RamanujanPhase_norm_neg (q : ℕ) (h : ℤ) :
    ‖b22RamanujanPhase q (-h)‖ = ‖b22RamanujanPhase q h‖ := by
  have hConj (x : ℝ) : starRingEnd ℂ (phase x) = phase (-x) := by
    unfold phase
    rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring_nf
  have hS : starRingEnd ℂ (b22RamanujanPhase q h) = b22RamanujanPhase q (-h) := by
    unfold b22RamanujanPhase
    rw [map_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [hConj, Int.cast_neg]
    congr 1
    ring
  rw [← hS]
  exact norm_star _

/-- The exact-gcd lift over a complete period bounds each Ramanujan phase sum
by its divisor envelope. This uses the same phase convention as the arc kernel. -/
theorem b22RamanujanPhase_norm_le_divisorSum {q : ℕ} (hq : 0 < q) (h : ℤ) :
    ‖b22RamanujanPhase q h‖ ≤ ∑ d ∈ q.divisors, if d ∣ h.natAbs then (d : ℝ) else 0 := by
  have hNeg (m : ℕ) : ‖b22RamanujanPhase q (-(m : ℤ))‖ ≤
      ∑ d ∈ q.divisors, if d ∣ m then (d : ℝ) else 0 := by
    have hC (j : ℕ) : q.gcd (0 + j * 1) = 1 ↔ j.Coprime q := by simp [Nat.Coprime, Nat.gcd_comm]
    have hBound := norm_gcd_row_phase_sum_le (D := q) (g := 1) (n := m) (b := 0) (v := 1)
      hq Nat.one_pos (one_dvd q) (by simp)
    simp only [hC, Nat.div_one, one_mul] at hBound
    unfold b22RamanujanPhase
    rw [sum_filter]
    simp only [Int.cast_neg, Int.cast_natCast]
    exact hBound.trans_eq (Nat.sum_div_divisors q (fun d => if d ∣ m then (d : ℝ) else 0))
  cases h with
  | ofNat m =>
      change ‖b22RamanujanPhase q (m : ℤ)‖ ≤ ∑ d ∈ q.divisors, if d ∣ m then (d : ℝ) else 0
      rw [← b22RamanujanPhase_norm_neg]
      exact hNeg m
  | negSucc m =>
      change ‖b22RamanujanPhase q (Int.negSucc m)‖ ≤ ∑ d ∈ q.divisors, if d ∣ m + 1 then (d : ℝ) else 0
      rw [show Int.negSucc m = -((m + 1 : ℕ) : ℤ) by omega]
      exact hNeg (m + 1)

def b22DivisorKernelMajorant (Q k : ℕ) : ℝ :=
  ∑ q ∈ Icc 1 Q, ∑ d ∈ q.divisors, if d ∣ k then (d : ℝ) / k else 0

theorem b22DivisorKernelMajorant_nonneg (Q k : ℕ) : 0 ≤ b22DivisorKernelMajorant Q k :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> positivity

private theorem b22Kernel_deep_norm_le_majorant {Q : ℕ} {w : ℝ} (hQ : 0 < Q) (hw : 0 ≤ w)
    (hwQ : 2 * w * Q < 1) {h : ℤ} (hh : h ≠ 0) :
    ‖kernel (rationalArcCover Q w)ᶜ h‖ ≤ b22DivisorKernelMajorant Q h.natAbs := by
  rw [kernel_compl_eq_neg_of_ne_zero (measurableSet_rationalArcCover Q w) hh, norm_neg,
    b22Kernel_rationalArcCover_eq_ramanujan hQ hw hwQ]
  refine (norm_sum_le _ _).trans (sum_le_sum fun q hq => ?_)
  rw [norm_mul]
  calc
    _ ≤ (∑ d ∈ q.divisors, if d ∣ h.natAbs then (d : ℝ) else 0) * (h.natAbs : ℝ)⁻¹ :=
      mul_le_mul (b22RamanujanPhase_norm_le_divisorSum (mem_Icc.mp hq).1 h)
        (norm_mode_integral_le_inv_natAbs h hh _ _) (norm_nonneg _)
        (sum_nonneg fun _ _ => by split_ifs <;> positivity)
    _ = _ := by
      rw [sum_mul]
      exact sum_congr rfl fun d _ => by split_ifs <;> simp [div_eq_mul_inv]

private theorem divisor_card_sum_le_harmonic (Q : ℕ) :
    (∑ q ∈ Icc 1 Q, (q.divisors.card : ℝ)) ≤
      (Q : ℝ) * ∑ d ∈ Icc 1 Q, (d : ℝ)⁻¹ := by
  have hD (q : ℕ) (hq : q ∈ Icc 1 Q) :
      (q.divisors.card : ℝ) = ∑ e ∈ Icc 1 Q, if e ∣ q then (1 : ℝ) else 0 := by
    have hpos := (mem_Icc.mp hq).1
    have hFilter : (Icc 1 Q).filter (fun e => e ∣ q) = q.divisors := by
      ext e
      constructor
      · exact fun he => Nat.mem_divisors.mpr ⟨(mem_filter.mp he).2, Nat.ne_of_gt hpos⟩
      · intro he
        have heD := (Nat.mem_divisors.mp he).1
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos heD hpos,
          (Nat.le_of_dvd hpos heD).trans (mem_Icc.mp hq).2⟩, heD⟩
    rw [← sum_filter, hFilter]
    simp
  calc
    _ = ∑ q ∈ Icc 1 Q, ∑ e ∈ Icc 1 Q, if e ∣ q then (1 : ℝ) else 0 := sum_congr rfl hD
    _ = ∑ e ∈ Icc 1 Q, ∑ q ∈ Icc 1 Q, if e ∣ q then (1 : ℝ) else 0 := sum_comm
    _ ≤ ∑ e ∈ Icc 1 Q, (Q : ℝ) / e := by
      refine sum_le_sum fun e he => ?_
      rw [← sum_filter]
      simpa using card_multiples_in_Icc_le_div (n := Q) (mem_Icc.mp he).1
    _ = _ := by simp only [div_eq_mul_inv, mul_sum]

private theorem b22DivisorKernelMajorant_sum_le {n Q : ℕ} (hn : 1 ≤ n) (hQn : Q ≤ n) :
    (∑ k ∈ Icc 1 n, b22DivisorKernelMajorant Q k) ≤ (Q : ℝ) * logBudget n ^ 2 := by
  let L := logBudget n
  have hL : 0 ≤ L := zero_le_one.trans (one_le_logBudget n)
  have hH := harmonic_bound_logBudget n hn
  have hHQ : (∑ e ∈ Icc 1 Q, (e : ℝ)⁻¹) ≤ L :=
    (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hQn)
      (fun _ _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))).trans hH
  have hQsum : (∑ q ∈ Icc 1 Q, (q.divisors.card : ℝ)) ≤ (Q : ℝ) * L :=
    (divisor_card_sum_le_harmonic Q).trans (mul_le_mul_of_nonneg_left hHQ (Nat.cast_nonneg _))
  unfold b22DivisorKernelMajorant
  rw [sum_comm]
  calc
    _ ≤ ∑ q ∈ Icc 1 Q, (q.divisors.card : ℝ) * L := by
      refine sum_le_sum fun q hq => ?_
      rw [sum_comm]
      calc
        _ ≤ ∑ _ ∈ q.divisors, L := by
          refine sum_le_sum fun e he => ?_
          rw [← sum_filter]
          exact (sum_divisor_fractions_le_harmonic n
            (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp he).1 (mem_Icc.mp hq).1)).trans hH
        _ = _ := by simp only [sum_const, nsmul_eq_mul]
    _ = (∑ q ∈ Icc 1 Q, (q.divisors.card : ℝ)) * L := (sum_mul _ _ _).symm
    _ ≤ ((Q : ℝ) * L) * L := mul_le_mul_of_nonneg_right hQsum hL
    _ = _ := by simp [L, pow_two, mul_assoc]

/-- A finite absolute sum for the Fourier coefficients of the complement of
the disjoint rational arcs of half-width `w / q`. The additive parameter
`n` only sets the range of signed offsets. -/
theorem rationalArcKernelAbsoluteMass_le {n Q : ℕ} {w : ℝ} (hn : 1 ≤ n)
    (hQ : 0 < Q) (hQn : Q ≤ n) (hw : 0 ≤ w) (hSmall : 2 * w * (Q : ℝ) < 1) :
    (∑ m ∈ Icc 0 (2 * n), ‖kernel (rationalArcCover Q w)ᶜ ((m : ℤ) - n)‖) ≤
      3 * (Q : ℝ) * logBudget n ^ 2 := by
  let L := logBudget n
  let S := Icc 0 (2 * n)
  let F := b22DivisorKernelMajorant Q
  have hMass := b22DivisorKernelMajorant_sum_le hn hQn
  have hPiece (U : Finset ℕ) (f : ℕ → ℕ)
      (hMap : ∀ m ∈ U, f m ∈ Icc 1 n) (hInj : Set.InjOn f (U : Set ℕ)) :
      (∑ m ∈ U, F (f m)) ≤ (Q : ℝ) * L ^ 2 := by
    calc
      _ = ∑ k ∈ U.image f, F k := by rw [sum_image hInj]
      _ ≤ ∑ k ∈ Icc 1 n, F k :=
        sum_le_sum_of_subset_of_nonneg (by simpa only [image_subset_iff] using hMap)
          (fun k _ _ => b22DivisorKernelMajorant_nonneg Q k)
      _ ≤ _ := hMass
  have hLeft : (∑ m ∈ S, if m < n then F (n - m) else 0) ≤ (Q : ℝ) * L^2 := by
    rw [← sum_filter]
    apply hPiece
    · intro m hm
      have hlt := (mem_filter.mp hm).2
      exact mem_Icc.mpr ⟨by omega, Nat.sub_le n m⟩
    · intro m hm k hk heq
      have hlt := (mem_filter.mp (show m ∈ S.filter (· < n) from hm)).2
      have hlt' := (mem_filter.mp (show k ∈ S.filter (· < n) from hk)).2
      change n - m = n - k at heq
      omega
  have hRight : (∑ m ∈ S, if n < m then F (m - n) else 0) ≤ (Q : ℝ) * L^2 := by
    rw [← sum_filter]
    apply hPiece
    · intro m hm
      obtain ⟨hmS, hlt⟩ := mem_filter.mp hm
      have hmax : m ≤ 2 * n := (mem_Icc.mp hmS).2
      exact mem_Icc.mpr ⟨by omega, by omega⟩
    · intro m hm k hk heq
      have hlt := (mem_filter.mp (show m ∈ S.filter (n < ·) from hm)).2
      have hlt' := (mem_filter.mp (show k ∈ S.filter (n < ·) from hk)).2
      change m - n = k - n at heq
      omega
  have hCenter : (∑ m ∈ S, if m = n then (1 : ℝ) else 0) = 1 := by
    have hnS : n ∈ S := mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩
    simp [hnS]
  have hPoint (m : ℕ) : ‖kernel (rationalArcCover Q w)ᶜ ((m : ℤ) - n)‖ ≤
      (if m = n then (1 : ℝ) else 0) + (if m < n then F (n - m) else 0) +
        (if n < m then F (m - n) else 0) := by
    rcases lt_trichotomy m n with hlt | heq | hgt
    · have hh : (m : ℤ) - (n : ℤ) ≠ 0 := by omega
      have hAbs : ((m : ℤ) - (n : ℤ)).natAbs = n - m := by omega
      rw [ite_eq_right hlt.ne, ite_eq_left hlt, ite_eq_right hlt.not_gt, zero_add, add_zero, ← hAbs]
      exact b22Kernel_deep_norm_le_majorant hQ hw hSmall hh
    · subst m
      simpa using
        norm_kernel_le_one (measurableSet_rationalArcCover Q w).compl (0 : ℤ)
    · have hh : (m : ℤ) - (n : ℤ) ≠ 0 := by omega
      have hAbs : ((m : ℤ) - (n : ℤ)).natAbs = m - n := by omega
      rw [ite_eq_right hgt.ne', ite_eq_right hgt.not_gt, ite_eq_left hgt, zero_add, zero_add, ← hAbs]
      exact b22Kernel_deep_norm_le_majorant hQ hw hSmall hh
  have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hL1 : 1 ≤ L := one_le_logBudget n
  have hUnit : 1 ≤ (Q : ℝ) * L ^ 2 := by
    exact one_le_mul_of_one_le_of_one_le hQ1 (one_le_pow₀ hL1)
  calc
    _ ≤ ∑ m ∈ S, ((if m = n then (1 : ℝ) else 0) + (if m < n then F (n - m) else 0) +
          (if n < m then F (m - n) else 0)) := sum_le_sum fun m _ => hPoint m
    _ ≤ 1 + (Q : ℝ) * L ^ 2 + (Q : ℝ) * L ^ 2 := by
      simp only [sum_add_distrib, hCenter]
      exact add_le_add (add_le_add le_rfl hLeft) hRight
    _ ≤ _ := by nlinarith only [hUnit]

/-- The same absolute sum for the original B22 wide arcs. -/
theorem b22KernelAbsoluteMass_le {n : ℕ} (hn : 1 ≤ n)
    (hSmall : 2 * b22NormalizedArcWidth n * (edgeTwo n : ℝ) < 1) :
    (∑ m ∈ Icc 0 (2 * n), ‖kernel (wideArcs n)ᶜ ((m : ℤ) - n)‖) ≤
      3 * (edgeTwo n : ℝ) * logBudget n ^ 2 := by
  rw [← rationalArcCover_eq_wideArcs]
  exact rationalArcKernelAbsoluteMass_le hn (b22EdgeTwo_pos hn) (b22EdgeTwo_le_self hn)
    (by unfold b22NormalizedArcWidth; positivity) hSmall

/-- Each rational denominator contributes at most its total arc length,
uniformly in the Fourier mode. -/
private theorem norm_mode_centeredArcIntegral_le_width {w : ℝ} (hw : 0 ≤ w)
    {q : ℕ} (hq : 0 < q) (h : ℤ) :
    ‖∫ t in (-(w / (q : ℝ)))..(w / (q : ℝ)), mode h t‖ ≤ 2 * w / (q : ℝ) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hwq : 0 ≤ w / (q : ℝ) := div_nonneg hw hq0.le
  have hEnds : -(w / (q : ℝ)) ≤ w / (q : ℝ) := by linarith only [hwq]
  calc
    _ ≤ ∫ t in (-(w / (q : ℝ)))..(w / (q : ℝ)), ‖mode h t‖ :=
      intervalIntegral.norm_integral_le_integral_norm hEnds
    _ = _ := by simp [mode, norm_circle_phase, two_mul, add_div]

theorem norm_kernel_rationalArcCover_le_width {Q : ℕ} {w : ℝ}
    (hQ : 0 < Q) (hw : 0 ≤ w) (hDisjoint : 2 * w * (Q : ℝ) < 1) (h : ℤ) :
    ‖kernel (rationalArcCover Q w) h‖ ≤ 2 * w * (Q : ℝ) := by
  have hTerm (q : ℕ) (hq : q ∈ Icc 1 Q) :
      ‖b22RamanujanPhase q h * ∫ t in (-(w / (q : ℝ)))..(w / (q : ℝ)), mode h t‖ ≤ 2 * w := by
    have hq0 : (0 : ℝ) < q := by exact_mod_cast (mem_Icc.mp hq).1
    have hRam : ‖b22RamanujanPhase q h‖ ≤ (q : ℝ) := by
      unfold b22RamanujanPhase
      calc
        _ ≤ ∑ a ∈ (range q).filter (fun a => a.Coprime q), ‖phase ((h : ℝ) * (a : ℝ) / q)‖ :=
          norm_sum_le _ _
        _ = (((range q).filter (fun a => a.Coprime q)).card : ℝ) := by simp [norm_circle_phase]
        _ ≤ _ := by exact_mod_cast (card_filter_le (range q) (fun a => a.Coprime q)).trans_eq (card_range q)
    have hInt := norm_mode_centeredArcIntegral_le_width hw (mem_Icc.mp hq).1 h
    rw [norm_mul]
    exact (mul_le_mul hRam hInt (norm_nonneg _) hq0.le).trans_eq
      (by field_simp [hq0.ne'])
  rw [b22Kernel_rationalArcCover_eq_ramanujan hQ hw hDisjoint]
  calc
    _ ≤ ∑ q ∈ Icc 1 Q, ‖b22RamanujanPhase q h * ∫ t in (-(w / (q : ℝ)))..(w / (q : ℝ)), mode h t‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _ ∈ Icc 1 Q, 2 * w := sum_le_sum hTerm
    _ = _ := by simp only [sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]; ring

/-- A nonzero wide-arc-complement mode is bounded by the total arc length. -/
theorem b22Kernel_norm_le_width_of_ne_zero {n : ℕ} (hn : 1 ≤ n)
    (hDisjoint : 2 * b22NormalizedArcWidth n * (edgeTwo n : ℝ) < 1)
    {h : ℤ} (hh : h ≠ 0) :
    ‖kernel (wideArcs n)ᶜ h‖ ≤ 2 * b22NormalizedArcWidth n * (edgeTwo n : ℝ) := by
  rw [kernel_compl_eq_neg_of_ne_zero (wideArcs_measurable n) hh, norm_neg,
    ← rationalArcCover_eq_wideArcs]
  exact norm_kernel_rationalArcCover_le_width (b22EdgeTwo_pos hn)
    (by unfold b22NormalizedArcWidth; positivity) hDisjoint h

/-- For one nonzero mode, interchange the common divisors of the mode
with the rational denominators. -/
theorem b22DivisorKernelMajorant_le_divisorTail {Q k : ℕ} (hk : 0 < k) :
    b22DivisorKernelMajorant Q k ≤ (Q : ℝ) * (k.divisors.card : ℝ) / (k : ℝ) := by
  let I := Icc 1 Q
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hRow (q : ℕ) (hq : q ∈ I) :
      (∑ d ∈ q.divisors, if d ∣ k then (d : ℝ) / (k : ℝ) else 0) =
        ∑ d ∈ k.divisors, if d ∣ q then (d : ℝ) / (k : ℝ) else 0 := by
    have hq0 : q ≠ 0 := (zero_lt_one.trans_le (mem_Icc.mp hq).1).ne'
    rw [← sum_filter, ← sum_filter]
    congr 1
    ext d
    simp only [mem_filter, Nat.mem_divisors]
    exact ⟨fun h => ⟨⟨h.2, hk.ne'⟩, h.1.1⟩, fun h => ⟨⟨h.2, hq0⟩, h.1.1⟩⟩
  calc
    _ = ∑ q ∈ I, ∑ d ∈ k.divisors, if d ∣ q then (d : ℝ) / (k : ℝ) else 0 :=
      sum_congr rfl hRow
    _ = ∑ d ∈ k.divisors, ∑ q ∈ I, if d ∣ q then (d : ℝ) / (k : ℝ) else 0 := sum_comm
    _ ≤ ∑ _ ∈ k.divisors, (Q : ℝ) / (k : ℝ) := by
      refine sum_le_sum fun d hd => ?_
      have hd0 := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 hk
      have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      calc
        _ ≤ (Q : ℝ) / (d : ℝ) * ((d : ℝ) / (k : ℝ)) :=
          mul_le_mul_of_nonneg_right (card_multiples_in_Icc_le_div (n := Q) hd0) (by positivity)
        _ = _ := by field_simp [hdR.ne', hk0.ne']
    _ = _ := by rw [sum_const, nsmul_eq_mul]; ring

theorem b22Kernel_norm_le_divisorTail {n : ℕ} (hn : 1 ≤ n)
    (hDisjoint : 2 * b22NormalizedArcWidth n * (edgeTwo n : ℝ) < 1)
    {h : ℤ} (hh : h ≠ 0) :
    ‖kernel (wideArcs n)ᶜ h‖ ≤
      (edgeTwo n : ℝ) * (h.natAbs.divisors.card : ℝ) / (h.natAbs : ℝ) := by
  rw [← rationalArcCover_eq_wideArcs]
  exact (b22Kernel_deep_norm_le_majorant (b22EdgeTwo_pos hn)
    (by unfold b22NormalizedArcWidth; positivity) hDisjoint hh).trans
    (b22DivisorKernelMajorant_le_divisorTail (Nat.pos_of_ne_zero (by simpa using hh)))

/-- At a nonzero offset the Ramanujan divisor bound and the width of each
arc can be used together. The denominator sum then costs a harmonic factor. -/
theorem norm_kernel_rationalArcCover_compl_le_width_divisors {Q : ℕ} {w : ℝ}
    (hQ : 0 < Q) (hw : 0 ≤ w) (hDisjoint : 2 * w * (Q : ℝ) < 1)
    {h : ℤ} (hh : h ≠ 0) :
    ‖kernel (rationalArcCover Q w)ᶜ h‖ ≤
      2 * w * (h.natAbs.divisors.card : ℝ) * ∑ q ∈ Icc 1 Q, (q : ℝ)⁻¹ := by
  let I := Icc 1 Q
  let k := h.natAbs
  have hk : 0 < k := Nat.pos_of_ne_zero (by simpa [k] using hh)
  have hTerm (q : ℕ) (hq : q ∈ I) :
      ‖b22RamanujanPhase q h * ∫ t in (-(w / (q : ℝ)))..(w / (q : ℝ)), mode h t‖ ≤
        (∑ d ∈ q.divisors, if d ∣ k then (d : ℝ) / (q : ℝ) else 0) * (2 * w) := by
    have hqpos := (mem_Icc.mp hq).1
    rw [norm_mul]
    calc
      _ ≤ (∑ d ∈ q.divisors, if d ∣ k then (d : ℝ) else 0) * (2 * w / (q : ℝ)) :=
        mul_le_mul (b22RamanujanPhase_norm_le_divisorSum hqpos h)
          (norm_mode_centeredArcIntegral_le_width hw hqpos h) (norm_nonneg _)
          (sum_nonneg fun _ _ => by split_ifs <;> positivity)
      _ = _ := by
        rw [sum_mul, sum_mul]
        refine sum_congr rfl fun d _ => ?_
        by_cases hd : d ∣ k
        · simp only [hd, ite_true, div_eq_mul_inv]
          ring
        · simp [hd]
  have hSwap (q : ℕ) (hq : q ∈ I) :
      (∑ d ∈ q.divisors, if d ∣ k then (d : ℝ) / q else 0) =
        ∑ d ∈ k.divisors, if d ∣ q then (d : ℝ) / q else 0 := by
    have hq0 : q ≠ 0 := Nat.ne_of_gt (mem_Icc.mp hq).1
    rw [← sum_filter, ← sum_filter]
    congr 1
    ext d
    simp only [mem_filter, Nat.mem_divisors]
    exact ⟨fun x => ⟨⟨x.2, hk.ne'⟩, x.1.1⟩, fun x => ⟨⟨x.2, hq0⟩, x.1.1⟩⟩
  rw [kernel_compl_eq_neg_of_ne_zero (measurableSet_rationalArcCover Q w) hh, norm_neg,
    b22Kernel_rationalArcCover_eq_ramanujan hQ hw hDisjoint]
  calc
    _ ≤ ∑ q ∈ I, ‖b22RamanujanPhase q h * ∫ t in (-(w / (q : ℝ)))..(w / (q : ℝ)), mode h t‖ :=
      norm_sum_le _ _
    _ ≤ ∑ q ∈ I, (∑ d ∈ q.divisors, if d ∣ k then (d : ℝ) / q else 0) * (2 * w) :=
      sum_le_sum hTerm
    _ = (∑ d ∈ k.divisors, ∑ q ∈ I, if d ∣ q then (d : ℝ) / q else 0) * (2 * w) := by
      rw [← sum_mul, sum_congr rfl hSwap, sum_comm]
    _ ≤ (∑ _ ∈ k.divisors, ∑ q ∈ I, (q : ℝ)⁻¹) * (2 * w) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      refine sum_le_sum fun d hd => ?_
      rw [← sum_filter]
      exact sum_divisor_fractions_le_harmonic Q (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 hk)
    _ = _ := by simp only [sum_const, nsmul_eq_mul]; dsimp only [k, I]; ring

theorem b22Kernel_norm_le_arcWidth_divisors {n : ℕ} (hn : 1 ≤ n)
    (hDisjoint : 2 * b22NormalizedArcWidth n * (edgeTwo n : ℝ) < 1)
    {h : ℤ} (hh : h ≠ 0) :
    ‖kernel (wideArcs n)ᶜ h‖ ≤
      2 * b22NormalizedArcWidth n * (h.natAbs.divisors.card : ℝ) * logBudget n := by
  have hw : 0 ≤ b22NormalizedArcWidth n := by unfold b22NormalizedArcWidth; positivity
  have hSub : Icc 1 (edgeTwo n) ⊆ Icc 1 n := fun q hq =>
    mem_Icc.mpr ⟨(mem_Icc.mp hq).1, (mem_Icc.mp hq).2.trans (b22EdgeTwo_le_self hn)⟩
  have hHarm : (∑ q ∈ Icc 1 (edgeTwo n), (q : ℝ)⁻¹) ≤ logBudget n :=
    (sum_le_sum_of_subset_of_nonneg hSub (fun q _ _ => by positivity)).trans
      (harmonic_bound_logBudget n hn)
  rw [← rationalArcCover_eq_wideArcs]
  exact (norm_kernel_rationalArcCover_compl_le_width_divisors
    (b22EdgeTwo_pos hn) hw hDisjoint hh).trans (mul_le_mul_of_nonneg_left hHarm (by positivity))

end

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22MarkedPhysicalPairs

open Finset
open scoped Classical

namespace B22PrimeDenseNonzeroProof

noncomputable section

/-- Pairs of positive physical frequencies with prescribed divisors and total. -/
def b22MultiplePairs (n r s m : ℕ) : Finset (ℕ × ℕ) :=
  ((Icc 1 n) ×ˢ Icc 1 n).filter fun p => r ∣ p.1 ∧ s ∣ p.2 ∧ p.1 + p.2 = m

/-- At a fixed total only one eligible physical pair occurs in each interval
of length the least common multiple of the two markers. -/
theorem b22MultiplePairs_card_le_lcm {n r s m : ℕ}
    (hr : 0 < r) (hs : 0 < s) :
    (b22MultiplePairs n r s m).card ≤ n / (r.lcm s) + 1 := by
  let S := b22MultiplePairs n r s m
  let f (p : ℕ × ℕ) := p.1 / (r.lcm s)
  have hrs := Nat.lcm_pos hr hs
  have hMap (p : ℕ × ℕ) (hp : p ∈ S) : f p ∈ range (n / (r.lcm s) + 1) := by
    have hpn := (mem_Icc.mp (mem_product.mp (mem_filter.mp hp).1).1).2
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hpn))
  have hOrdered (p q : ℕ × ℕ) (hp : p ∈ S) (hq : q ∈ S)
      (hpq : p.1 ≤ q.1) (heq : f p = f q) : p = q := by
    obtain ⟨hpR, hpS, hpM⟩ := (mem_filter.mp hp).2
    obtain ⟨hqR, hqS, hqM⟩ := (mem_filter.mp hq).2
    have hSecond : p.2 = q.2 + (q.1 - p.1) := by omega
    have hS : s ∣ q.1 - p.1 :=
      (Nat.dvd_add_iff_right hqS).mpr (by rwa [← hSecond])
    have hD : r.lcm s ∣ q.1 - p.1 := Nat.lcm_dvd (Nat.dvd_sub hqR hpR) hS
    have hpLow : f p * (r.lcm s) ≤ p.1 := Nat.div_mul_le_self _ _
    have hqHigh : q.1 < (f q + 1) * (r.lcm s) :=
      (Nat.div_lt_iff_lt_mul hrs).1 (Nat.lt_succ_self _)
    rw [← heq, Nat.add_mul, one_mul] at hqHigh
    have hFirst : p.1 = q.1 := by
      by_contra hne
      have hDiff : 0 < q.1 - p.1 := by omega
      have hAtLeast := Nat.le_of_dvd hDiff hD
      omega
    exact Prod.ext hFirst (by omega)
  have hInj : Set.InjOn f (S : Set (ℕ × ℕ)) := by
    intro p hp q hq heq
    rcases le_total p.1 q.1 with h | h
    · exact hOrdered p q hp hq h heq
    · exact (hOrdered q p hq hp h heq.symm).symm
  simpa only [card_range] using card_le_card_of_injOn f hMap hInj

theorem b22MultiplePairs_card_le {n r s m : ℕ}
    (hr : 0 < r) (hs : 0 < s) (hC : r.Coprime s) :
    (b22MultiplePairs n r s m).card ≤ n / (r * s) + 1 := by
  simpa only [hC.lcm_eq_mul] using b22MultiplePairs_card_le_lcm (n := n) (m := m) hr hs

private def b22AtomPairsOnMultiples (n r s : ℕ) : Finset (Atom × Atom) :=
  (atoms n .second ×ˢ atoms n .second).filter fun p => r ∣ p.1.physical ∧ s ∣ p.2.physical

private theorem b22AtomPairsOnMultiples_fiber_card_le {n r s m : ℕ} {T : ℝ}
    (hr : 0 < r) (hs : 0 < s) (hC : r.Coprime s)
    (hDiv : ∀ a ≤ n, (a.divisors.card : ℝ) ≤ T) :
    (((b22AtomPairsOnMultiples n r s).filter (fun p => p.1.physical + p.2.physical = m)).card : ℝ)
      ≤ T ^ 4 * (1 + (n : ℝ) / ((r : ℝ) * s)) := by
  let A := atoms n .second
  let F := (b22AtomPairsOnMultiples n r s).filter (fun p => p.1.physical + p.2.physical = m)
  let G := b22MultiplePairs n r s m
  let fiber (z : ℕ × ℕ) := (A.filter (fun a => a.physical = z.1)) ×ˢ (A.filter (fun a => a.physical = z.2))
  have hCover : F ⊆ G.biUnion fiber := by
    intro p hp
    obtain ⟨hpF, hpM⟩ := mem_filter.mp hp
    obtain ⟨hpA, hpR, hpS⟩ := mem_filter.mp hpF
    obtain ⟨hp1, hp2⟩ := mem_product.mp hpA
    exact mem_biUnion.mpr ⟨(p.1.physical, p.2.physical),
      mem_filter.mpr ⟨mem_product.mpr ⟨b22Atom_physical_mem_Icc hp1, b22Atom_physical_mem_Icc hp2⟩,
        hpR, hpS, hpM⟩, mem_product.mpr ⟨mem_filter.mpr ⟨hp1,rfl⟩, mem_filter.mpr ⟨hp2,rfl⟩⟩⟩
  have hF (a : ℕ) (ha : a ≤ n) : ((A.filter (fun u => u.physical = a)).card : ℝ) ≤ T ^ 2 := by
    have hC := b22AtomPhysicalFiber_card_le n a
    have hCR : ((A.filter (fun u => u.physical = a)).card : ℝ) ≤ (a.divisors.card : ℝ)^2 := by
      exact_mod_cast hC
    exact hCR.trans (pow_le_pow_left₀ (by positivity) (hDiv a ha) 2)
  have hFiber (z : ℕ × ℕ) (hz : z ∈ G) : ((fiber z).card : ℝ) ≤ T ^ 4 := by
    obtain ⟨hz1, hz2⟩ := mem_product.mp (mem_filter.mp hz).1
    simp only [fiber, card_product, Nat.cast_mul]
    exact (mul_le_mul (hF z.1 (mem_Icc.mp hz1).2) (hF z.2 (mem_Icc.mp hz2).2)
      (by positivity) (by positivity)).trans_eq (by ring)
  have hrs := Nat.mul_pos hr hs
  have hrsR : (0 : ℝ) < (r : ℝ) * s := by positivity
  have hnD : ((n / (r * s) : ℕ) : ℝ) ≤ (n : ℝ) / ((r : ℝ) * s) :=
    (le_div_iff₀ hrsR).2 (by exact_mod_cast Nat.div_mul_le_self n (r * s))
  have hG : (G.card : ℝ) ≤ 1 + (n : ℝ) / ((r : ℝ) * s) := by
    have hGN : (G.card : ℝ) ≤ ((n / (r * s) : ℕ) : ℝ) + 1 := by
      exact_mod_cast b22MultiplePairs_card_le (n := n) (m := m) hr hs hC
    linarith only [hGN, hnD]
  calc
    (F.card : ℝ) ≤ ∑ z ∈ G, ((fiber z).card : ℝ) := by
      exact_mod_cast (card_le_card hCover).trans card_biUnion_le
    _ ≤ ∑ _ ∈ G, T ^ 4 := sum_le_sum hFiber
    _ = (G.card : ℝ) * T ^ 4 := by simp
    _ ≤ _ := (mul_le_mul_of_nonneg_right hG (by positivity)).trans_eq (mul_comm _ _)

/-- The same weighted physical pair with a factor depending on its total. -/
def b22SeparatedWeightedTotal (n : ℕ) (u v : ℕ → ℕ → ℝ) (P : ℕ → ℕ → Prop) (k : ℕ → ℂ) : ℂ :=
  ∑ a ∈ atoms n .second, ∑ b ∈ atoms n .second,
    if P a.physical b.physical ∧ ¬balancedShorts n a b then
      (a.weight (u a.short) : ℂ) * (b.weight (v b.short) : ℂ) * k (a.physical + b.physical)
    else 0

/-- A prescribed function of the physical total costs its absolute mass.
The physical cut and the original strict short-scale condition are retained. -/
theorem b22SeparatedWeightedTotal_norm_le_weightMass
    {n r s : ℕ} {T W : ℝ} (u v : ℕ → ℕ → ℝ) (P : ℕ → ℕ → Prop) (k : ℕ → ℂ)
    (hr : 0 < r) (hs : 0 < s) (hC : r.Coprime s) (hW : 0 ≤ W)
    (hDiv : ∀ m ≤ n, (m.divisors.card : ℝ) ≤ T)
    (hu : ∀ a ∈ atoms n .second, ‖a.weight (u a.short)‖ ≤ W)
    (hv : ∀ a ∈ atoms n .second, ‖a.weight (v a.short)‖ ≤ W)
    (hU : ∀ a ∈ atoms n .second, u a.short a.long ≠ 0 → r ∣ a.physical)
    (hV : ∀ a ∈ atoms n .second, v a.short a.long ≠ 0 → s ∣ a.physical) :
    ‖b22SeparatedWeightedTotal n u v P k‖ ≤
      W ^ 2 * T ^ 4 * (1 + (n : ℝ) / ((r : ℝ) * s)) *
        (∑ m ∈ Icc 0 (2 * n), ‖k m‖) := by
  let A := atoms n .second
  let S := b22AtomPairsOnMultiples n r s
  let M := Icc 0 (2 * n)
  let t (p : Atom × Atom) := p.1.physical + p.2.physical
  let K (m : ℕ) := ‖k m‖
  have hMaps (p : Atom × Atom) (hp : p ∈ S) : t p ∈ M := by
    have hA := mem_product.mp (mem_filter.mp hp).1
    have h1 := (mem_Icc.mp (b22Atom_physical_mem_Icc hA.1)).2
    have h2 := (mem_Icc.mp (b22Atom_physical_mem_Icc hA.2)).2
    exact mem_Icc.mpr ⟨Nat.zero_le _, by dsimp only [t]; omega⟩
  have hCore : ‖b22SeparatedWeightedTotal n u v P k‖ ≤
      ∑ p ∈ S, W ^ 2 * K (t p) := by
    unfold b22SeparatedWeightedTotal
    have hE : (∑ p ∈ S, W ^ 2 * K (t p)) =
        ∑ a ∈ A, ∑ b ∈ A, if r ∣ a.physical ∧ s ∣ b.physical then
          W ^ 2 * K (a.physical + b.physical) else 0 := by
      rw [show S = (A ×ˢ A).filter (fun p => r ∣ p.1.physical ∧ s ∣ p.2.physical) from rfl, sum_filter, sum_product]
    rw [hE]
    refine (norm_sum_le _ _).trans (sum_le_sum fun a ha => (norm_sum_le _ _).trans (sum_le_sum fun b hb => ?_))
    by_cases hD : r ∣ a.physical ∧ s ∣ b.physical
    · rw [ite_eq_left hD]
      by_cases hP : P a.physical b.physical ∧ ¬balancedShorts n a b
      · rw [ite_eq_left hP, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real]
        change ‖a.weight (u a.short)‖ * ‖b.weight (v b.short)‖ *
          ‖k (a.physical + b.physical)‖ ≤ W ^ 2 * K (a.physical + b.physical)
        dsimp only [K]
        rw [pow_two]
        exact mul_le_mul_of_nonneg_right (mul_le_mul (hu a ha) (hv b hb) (norm_nonneg _) hW) (norm_nonneg _)
      · rw [ite_eq_right hP, norm_zero]
        exact mul_nonneg (sq_nonneg _) (norm_nonneg _)
    · rw [ite_eq_right hD]
      have hin : u a.short a.long = 0 ∨ v b.short b.long = 0 := by
        by_contra! hn
        exact hD ⟨hU a ha hn.1, hV b hb hn.2⟩
      rcases hin with hu0 | hv0
      · simp [Atom.weight, hu0]
      · simp [Atom.weight, hv0]
  have hGroup (m : ℕ) (hm : m ∈ M) :
      (∑ p ∈ S.filter (fun p => t p = m), W ^ 2 * K (t p)) ≤
        (W ^ 2 * T ^ 4 * (1 + (n : ℝ) / ((r : ℝ) * s))) * K m := by
    let F := S.filter (fun p => t p = m)
    have hCard := b22AtomPairsOnMultiples_fiber_card_le (m := m) hr hs hC hDiv
    calc
      _ = ∑ _ ∈ F, W ^ 2 * K m := by
        exact sum_congr rfl fun p hp => by rw [(mem_filter.mp hp).2]
      _ = (F.card : ℝ) * (W ^ 2 * K m) := by simp
      _ ≤ (T ^ 4 * (1 + (n : ℝ) / ((r : ℝ) * s))) * (W ^ 2 * K m) :=
        mul_le_mul_of_nonneg_right hCard (mul_nonneg (sq_nonneg _) (norm_nonneg _))
      _ = _ := by ring
  refine hCore.trans ?_
  rw [← sum_fiberwise_of_maps_to hMaps]
  exact (sum_le_sum hGroup).trans_eq (mul_sum _ _ _).symm

theorem b22SeparatedWeightedTotal_eq_physicalCut (n : ℕ) (u v : ℕ → ℕ → ℝ)
    (P : ℕ → ℕ → Prop) :
    b22SeparatedWeightedTotal n u v P (fun m => kernel (wideArcs n)ᶜ ((m : ℤ) - n)) =
      b22SeparatedWeightedPhysicalCut n u v P := by
  unfold b22SeparatedWeightedTotal b22SeparatedWeightedPhysicalCut
  simp only [Nat.cast_add]

theorem b22SeparatedWeightedPhysicalCut_norm_le_offsetMass
    {n r s : ℕ} {T W : ℝ} (u v : ℕ → ℕ → ℝ) (P : ℕ → ℕ → Prop)
    (hr : 0 < r) (hs : 0 < s) (hC : r.Coprime s) (hW : 0 ≤ W)
    (hDiv : ∀ m ≤ n, (m.divisors.card : ℝ) ≤ T)
    (hu : ∀ a ∈ atoms n .second, ‖a.weight (u a.short)‖ ≤ W)
    (hv : ∀ a ∈ atoms n .second, ‖a.weight (v a.short)‖ ≤ W)
    (hU : ∀ a ∈ atoms n .second, u a.short a.long ≠ 0 → r ∣ a.physical)
    (hV : ∀ a ∈ atoms n .second, v a.short a.long ≠ 0 → s ∣ a.physical) :
    ‖b22SeparatedWeightedPhysicalCut n u v P‖ ≤
      W ^ 2 * T ^ 4 * (1 + (n : ℝ) / ((r : ℝ) * s)) *
        (∑ m ∈ Icc 0 (2 * n), ‖kernel (wideArcs n)ᶜ ((m : ℤ) - n)‖) := by
  simpa only [b22SeparatedWeightedTotal, b22SeparatedWeightedPhysicalCut, Nat.cast_add] using
    b22SeparatedWeightedTotal_norm_le_weightMass u v P
      (fun m => kernel (wideArcs n)ᶜ ((m : ℤ) - n)) hr hs hC hW hDiv hu hv hU hV

end

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22NearMarkerScales

open Finset Filter
open scoped Classical

namespace B22PrimeDenseNonzeroProof

noncomputable section

private theorem half_le_natFloor {x : ℝ} (hx : 1 ≤ x) : x / 2 ≤ (⌊x⌋₊ : ℝ) := by
  have hOne : (1 : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast Nat.le_floor hx
  have hlt := Nat.lt_floor_add_one x
  linarith only [hOne, hlt]

private theorem b22VerifiedStepCap_lower {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) ^ (127 / 256 : ℝ) / 4 ≤ (verifiedStepCap n : ℝ) := by
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 := zero_lt_one.trans_le hnR
  have hA : 1 ≤ (n : ℝ) ^ (1 / 16 : ℝ) := Real.one_le_rpow hnR (by norm_num)
  have hB : 1 ≤ (n : ℝ) ^ (111 / 256 : ℝ) := Real.one_le_rpow hnR (by norm_num)
  calc
    _ = ((n : ℝ) ^ (1 / 16 : ℝ) / 2) * ((n : ℝ) ^ (111 / 256 : ℝ) / 2) := by
      rw [div_mul_div_comm, ← Real.rpow_add hn0]
      norm_num
    _ ≤ (cutoff n : ℝ) * (⌊(n : ℝ) ^ (111 / 256 : ℝ)⌋₊ : ℝ) :=
      mul_le_mul (half_le_natFloor hA) (half_le_natFloor hB) (by positivity) (Nat.cast_nonneg _)
    _ = _ := by unfold verifiedStepCap; push_cast; rfl

/-- A nonzero marker has to leave room for the short label and a second
large divisor in its actual physical addend. -/
theorem b22GoodVaughanMark_le_power {n r : ℕ} {a : Atom} (hn : 1 ≤ n) (ha : a ∈ atoms n .second)
    (hMark : b22GoodVaughanMark n r a.short a.long ≠ 0) :
    (r : ℝ) ≤ 2 * (n : ℝ) ^ (321 / 512 : ℝ) := by
  let V := b22SecondaryCutoff n a.short
  have hM : b22VaughanMarkedRest n r a.short a.long ≠ 0 := by
    intro hZ
    exact hMark (by simp [b22GoodVaughanMark, b22RestrictPhysical, hZ])
  have hMem : r ∈ a.long.divisors := by
    by_contra he
    exact hM (by simp [b22VaughanMarkedRest, he])
  have hDiv := (Nat.mem_divisors.mp hMem).1
  have hMu : b22VaughanMuFactor V (a.long / r) ≠ 0 := by
    intro hZ
    change b22VaughanMuFactor (b22SecondaryCutoff n a.short) (a.long / r) = 0 at hZ
    exact hM (by simp [b22VaughanMarkedRest, hMem, hZ])
  have hd : ∃ d ∈ (a.long / r).divisors, V < d := by
    by_contra! h
    apply hMu
    rw [b22VaughanMuFactor_apply]
    exact sum_eq_zero fun d hd => ite_eq_right (not_lt_of_ge (h d hd))
  obtain ⟨d, hd, hdV⟩ := hd
  obtain ⟨j, hj⟩ := (Nat.mem_divisors.mp hd).1
  have hRD : r * d ∣ a.long := by
    refine ⟨j, ?_⟩
    rw [← Nat.div_mul_cancel hDiv, hj]
    ring
  have hPhys := mem_Icc.mp (b22Atom_physical_mem_Icc ha)
  have hadr : a.short * d * r ≤ n := by
    have hDvd : (a.short * d * r) ∣ a.physical := by
      rw [b22Atom_physical_eq_mul ha, mul_assoc, mul_comm d r]
      exact Nat.mul_dvd_mul_left _ hRD
    exact (Nat.le_of_dvd hPhys.1 hDvd).trans hPhys.2
  have ha0 := b22Atom_short_pos ha
  have hStep : verifiedStepCap n < a.short * d * d := b22Secondary_step_gt ha0 hdV hdV
  have haLow : edgeOne n < a.short := (mem_filter.mp (mem_sigma.mp (mem_sigma.mp ha).2).1).2.1
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 := zero_lt_one.trans_le hnR
  have haR : (n : ℝ) ^ (1 / 4 : ℝ) ≤ (a.short : ℝ) :=
    ((Nat.floor_lt (by positivity)).1 haLow).le
  have hStepR : (n : ℝ) ^ (127 / 256 : ℝ) / 4 ≤ (a.short : ℝ) * (d : ℝ) * d :=
    (b22VerifiedStepCap_lower hn).trans (by exact_mod_cast hStep.le)
  have hsquare : ((n : ℝ) ^ (191 / 512 : ℝ) / 2)^2 ≤ ((a.short : ℝ) * (d : ℝ))^2 := by
    calc
      _ = ((n : ℝ) ^ (1 / 4 : ℝ)) * ((n : ℝ) ^ (127 / 256 : ℝ) / 4) := by
        have hSq : ((n : ℝ) ^ (191 / 512 : ℝ)) ^ (2 : ℕ) = (n : ℝ) ^ (191 / 256 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
          norm_num
        rw [div_pow, hSq, show (2 : ℝ)^2 = 4 by norm_num, ← mul_div_assoc, ← Real.rpow_add hn0]
        norm_num
      _ ≤ (a.short : ℝ) * ((a.short : ℝ) * (d : ℝ) * d) :=
        mul_le_mul haR hStepR (by positivity) (Nat.cast_nonneg _)
      _ = _ := by ring
  have hLow := (sq_le_sq₀ (by positivity : 0 ≤ (n : ℝ) ^ (191 / 512 : ℝ) / 2)
    (by positivity : 0 ≤ (a.short : ℝ) * (d : ℝ))).1 hsquare
  have hDen : 0 < (n : ℝ) ^ (191 / 512 : ℝ) / 2 := by positivity
  have hNum : ((n : ℝ) ^ (191 / 512 : ℝ) / 2) * (r : ℝ) ≤ n :=
    (mul_le_mul_of_nonneg_right hLow (Nat.cast_nonneg _)).trans (by exact_mod_cast hadr)
  calc
    _ ≤ (n : ℝ) / ((n : ℝ) ^ (191 / 512 : ℝ) / 2) :=
      (le_div_iff₀' hDen).2 hNum
    _ = 2 * (n : ℝ) ^ (321 / 512 : ℝ) := by
      have hQuot : (n : ℝ) / (n : ℝ) ^ (191 / 512 : ℝ) = (n : ℝ) ^ (321 / 512 : ℝ) := by
        calc
          _ = (n : ℝ) ^ (1 : ℝ) / (n : ℝ) ^ (191 / 512 : ℝ) := by rw [Real.rpow_one]
          _ = _ := by rw [← Real.rpow_sub hn0]; norm_num
      rw [div_div_eq_mul_div, mul_comm (n : ℝ) 2, mul_div_assoc, hQuot]

def b22NearMarkLower (n : ℕ) : ℕ := ⌈(n : ℝ) ^ (3 / 8 : ℝ)⌉₊

def b22NearMarkRadius (n : ℕ) : ℕ := ⌊(n : ℝ) ^ (1 / 32 : ℝ)⌋₊

def b22NearMarkCap (n : ℕ) : ℕ := ⌊2 * (n : ℝ) ^ (321 / 512 : ℝ)⌋₊

def b22NearMarks (n r s : ℕ) : Prop :=
  b22NearMarkLower n ≤ r ∧ b22NearMarkLower n ≤ s ∧ r ≠ s ∧
    r ≤ s + b22NearMarkRadius n ∧ s ≤ r + b22NearMarkRadius n

theorem b22GoodVaughanMark_le_nearMarkCap {n r : ℕ} {a : Atom} (hn : 1 ≤ n) (ha : a ∈ atoms n .second)
    (hMark : b22GoodVaughanMark n r a.short a.long ≠ 0) :
    r ≤ b22NearMarkCap n := Nat.le_floor (b22GoodVaughanMark_le_power hn ha hMark)

theorem b22NearMarkLower_pos {n : ℕ} (hn : 1 ≤ n) : 0 < b22NearMarkLower n := by
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h := (Real.one_le_rpow hnR (by norm_num : (0 : ℝ) ≤ 3 / 8)).trans
    (Nat.le_ceil ((n : ℝ) ^ (3 / 8 : ℝ)))
  unfold b22NearMarkLower
  exact_mod_cast h

theorem eventually_b22NearMarkRadius_le_half_lower :
    ∀ᶠ n : ℕ in atTop, 2 * b22NearMarkRadius n ≤ b22NearMarkLower n := by
  have ht := ((tendsto_rpow_atTop (show (0 : ℝ) < 3 / 8 - 1 / 32 by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 2
  filter_upwards [ht, eventually_ge_atTop (1 : ℕ)] with n hLarge hn
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 := zero_lt_one.trans_le hnR
  have hLarge' : 2 * (n : ℝ) ^ (1 / 32 : ℝ) ≤ (n : ℝ) ^ (3 / 8 : ℝ) := by
    change 2 ≤ (n : ℝ) ^ (3 / 8 - 1 / 32 : ℝ) at hLarge
    have hS := mul_le_mul_of_nonneg_right hLarge (Real.rpow_nonneg hn0.le (1 / 32 : ℝ))
    rw [← Real.rpow_add hn0] at hS
    norm_num at hS ⊢
    exact hS
  have hRadius : (b22NearMarkRadius n : ℝ) ≤ (n : ℝ) ^ (1 / 32 : ℝ) := Nat.floor_le (by positivity)
  have hLower : (n : ℝ) ^ (3 / 8 : ℝ) ≤ b22NearMarkLower n := Nat.le_ceil _
  exact_mod_cast (show (2 : ℝ) * (b22NearMarkRadius n : ℝ) ≤ b22NearMarkLower n by
    linarith only [hLarge', hRadius, hLower])

end

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22NearMarksSaving

open Finset Filter
open scoped Classical

namespace B22PrimeDenseNonzeroProof

noncomputable section

open DyadicMixedB4EnergyTail (logBudget one_le_logBudget)

private def smallDivisorMarkedPair (n r s : ℕ) : ℂ :=
  b22SeparatedWeightedPhysicalCut n (b22MarkOffMultiples n r s) (b22MarkOffMultiples n s r)
    (fun x y => x.gcd y ≤ b22CommonDivisorCutoff n)

def b22NoCrossNearMarkValue (n : ℕ) : ℂ :=
  ∑ r ∈ b22GoodPrimeMarks n, ∑ s ∈ b22GoodPrimeMarks n,
    if b22NearMarks n r s then smallDivisorMarkedPair n r s else 0

def b22NoCrossOtherMarkValue (n : ℕ) : ℂ :=
  ∑ r ∈ b22GoodPrimeMarks n, ∑ s ∈ b22GoodPrimeMarks n,
    if b22NearMarks n r s then 0 else smallDivisorMarkedPair n r s

theorem b22NoCrossSmallDivisor_nearMarks_partition (n : ℕ) :
    b22NoCrossOtherMarkValue n + b22NoCrossNearMarkValue n = b22NoCrossSmallDivisorValue n := by
  unfold b22NoCrossOtherMarkValue b22NoCrossNearMarkValue b22NoCrossSmallDivisorValue
  simp only [← sum_add_distrib]
  refine sum_congr rfl (fun r _ => sum_congr rfl (fun s _ => ?_))
  by_cases hrs : b22NearMarks n r s <;> simp [hrs, smallDivisorMarkedPair]

/-- The close-mark pairs with an arbitrary physical cut and a weight on their total. -/
def b22NoCrossNearMarkedWeightedValue (n : ℕ) (P : ℕ → ℕ → Prop) (k : ℕ → ℂ) : ℂ :=
  ∑ r ∈ b22GoodPrimeMarks n, ∑ s ∈ b22GoodPrimeMarks n,
    if b22NearMarks n r s then
      b22SeparatedWeightedTotal n (b22MarkOffMultiples n r s) (b22MarkOffMultiples n s r) P k
    else 0

def b22NoCrossNearPhysicalValue (n : ℕ) (P : ℕ → ℕ → Prop) : ℂ :=
  b22NoCrossNearMarkedWeightedValue n P (fun m => kernel (wideArcs n)ᶜ ((m : ℤ) - n))

private theorem b22MarkOffMultiples_nonzero {n r s a m : ℕ}
    (h : b22MarkOffMultiples n r s a m ≠ 0) : b22GoodVaughanMark n r a m ≠ 0 := by
  intro hz
  exact h (by simp [b22MarkOffMultiples, b22RestrictPhysical, hz])

private theorem b22MarkedPhysicalTotal_eq_zero_of_gt {n r s : ℕ} (P : ℕ → ℕ → Prop) (k : ℕ → ℂ)
    (hn : 1 ≤ n) (hr : b22NearMarkCap n < r) :
    b22SeparatedWeightedTotal n (b22MarkOffMultiples n r s) (b22MarkOffMultiples n s r) P k = 0 := by
  unfold b22SeparatedWeightedTotal
  refine sum_eq_zero (fun a ha => sum_eq_zero (fun b _ => ?_))
  have hz : b22MarkOffMultiples n r s a.short a.long = 0 := by
    by_contra h
    exact hr.not_ge (b22GoodVaughanMark_le_nearMarkCap hn ha (b22MarkOffMultiples_nonzero h))
  split_ifs <;> simp [Atom.weight, hz]

private theorem norm_b22MarkedPhysicalTotal_le {n r s : ℕ} {T M : ℝ}
    (P : ℕ → ℕ → Prop) (k : ℕ → ℂ) (hn : 1 ≤ n) (hT : 1 ≤ T)
    (hDiv : ∀ m ≤ n, (m.divisors.card : ℝ) ≤ T)
    (hMass : (∑ m ∈ Icc 0 (2 * n), ‖k m‖) ≤ M)
    (hr : r ∈ b22GoodPrimeMarks n) (hs : s ∈ b22GoodPrimeMarks n) (hrs : r ≠ s) :
    ‖b22SeparatedWeightedTotal n (b22MarkOffMultiples n r s) (b22MarkOffMultiples n s r) P k‖ ≤
      (T ^ 6 * logBudget n ^ 2 * M) * (1 + (n : ℝ) / ((r : ℝ) * s)) := by
  let W := T * logBudget n
  have hW0 : 0 ≤ W := mul_nonneg (zero_le_one.trans hT) (zero_le_one.trans (one_le_logBudget n))
  have hrP : r.Prime := (mem_filter.mp hr).2.1
  have hsP : s.Prime := (mem_filter.mp hs).2.1
  have hC : r.Coprime s := (Nat.coprime_primes hrP hsP).2 hrs
  have hWeight (r s : ℕ) : ∀ a ∈ atoms n .second, ‖b22MarkOffMultiples n r s a.short a.long‖ ≤ W := by
    intro a ha
    exact norm_b22RestrictPhysical_le hW0
      (norm_b22RestrictPhysical_le hW0 (norm_b22VaughanMarkedRest_le (b22Atom_long_le ha) hT hDiv))
  have hAtom (r s : ℕ) (a : Atom) (ha : a ∈ atoms n .second) :
      ‖a.weight (b22MarkOffMultiples n r s a.short)‖ ≤ W := by
    simpa only [b22AtomPhaseWeight, mul_one, Complex.norm_real] using
      norm_b22AtomPhaseWeight_le (z := fun _ => 1) ha hW0 (hWeight r s) (by simp)
  have hSupport (r s : ℕ) (a : Atom) (ha : a ∈ atoms n .second)
      (h : b22MarkOffMultiples n r s a.short a.long ≠ 0) : r ∣ a.physical :=
    (b22GoodVaughanMark_support hn ha (b22MarkOffMultiples_nonzero h)).2.1
  have hPair := b22SeparatedWeightedTotal_norm_le_weightMass
    (b22MarkOffMultiples n r s) (b22MarkOffMultiples n s r) P k hrP.pos hsP.pos hC hW0 hDiv
    (hAtom r s) (hAtom s r) (hSupport r s) (hSupport s r)
  calc
    _ ≤ _ := hPair
    _ ≤ W ^ 2 * T ^ 4 * (1 + (n : ℝ) / ((r : ℝ) * s)) * M :=
      mul_le_mul_of_nonneg_left hMass (by positivity)
    _ = _ := by dsimp only [W]; ring

private theorem nearMarkSum_bound {n R U : ℕ} (hR : 0 < R) :
    (∑ r ∈ Icc R U, (1 + 2 * (n : ℝ) / (r : ℝ)^2)) ≤ (U : ℝ) + 4 * (n : ℝ) / R := by
  by_cases hRU : R ≤ U
  · have hSplit : insert R (Ico (R + 1) (U + 1)) = Icc R U := by
      ext r
      simp only [mem_insert, mem_Ico, mem_Icc]
      omega
    have hNot : R ∉ Ico (R + 1) (U + 1) := by simp
    have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
    have hR0 : (0 : ℝ) < R := zero_lt_one.trans_le hR'
    have hRInv : ((R : ℝ)^2)⁻¹ ≤ (R : ℝ)⁻¹ := by
      apply inv_anti₀ hR0
      nlinarith only [mul_le_mul_of_nonneg_right hR' hR0.le]
    have hTail :
        (∑ r ∈ Icc R U, ((r : ℝ)^2)⁻¹) ≤ 2 * (R : ℝ)⁻¹ := by
      rw [← hSplit, sum_insert hNot, two_mul]
      exact add_le_add hRInv (reciprocal_square_tail_le hR hRU)
    have hCard : ((Icc R U).card : ℝ) ≤ U := by
      exact_mod_cast (show (Icc R U).card ≤ U by rw [Nat.card_Icc]; omega)
    simp only [sum_add_distrib, div_eq_mul_inv, ← mul_sum, sum_const, nsmul_eq_mul, mul_one]
    calc
      _ ≤ (U : ℝ) + 2 * (n : ℝ) * (2 * (R : ℝ)⁻¹) :=
        (add_le_add) hCard (mul_le_mul_of_nonneg_left hTail (by positivity))
      _ = _ := by ring
  · rw [Icc_eq_empty_of_lt (lt_of_not_ge hRU), sum_empty]
    positivity

/-- The same fixed-total count controls any coefficient on the physical total,
including a single total and the original integrated arc kernel. -/
theorem b22NoCrossNearMarkedWeightedValue_finite_bound {n : ℕ} {T M : ℝ}
    (P : ℕ → ℕ → Prop) (k : ℕ → ℂ) (hn : 1 ≤ n) (hT : 1 ≤ T)
    (hDiv : ∀ m ≤ n, (m.divisors.card : ℝ) ≤ T)
    (hMass : (∑ m ∈ Icc 0 (2 * n), ‖k m‖) ≤ M)
    (hRadius : 2 * b22NearMarkRadius n ≤ b22NearMarkLower n) :
    ‖b22NoCrossNearMarkedWeightedValue n P k‖ ≤
      18 * T ^ 6 * logBudget n ^ 2 * M * (n : ℝ) ^ (337 / 512 : ℝ) := by
  let G := b22GoodPrimeMarks n
  let R := b22NearMarkLower n
  let U := b22NearMarkCap n
  let J := b22NearMarkRadius n
  let A := G.filter fun r => r ∈ Icc R U
  let S (r : ℕ) := G.filter (b22NearMarks n r)
  let F (r s : ℕ) := b22SeparatedWeightedTotal n (b22MarkOffMultiples n r s) (b22MarkOffMultiples n s r) P k
  let C := T ^ 6 * logBudget n ^ 2 * M
  have hM : 0 ≤ M := (sum_nonneg fun _ _ => norm_nonneg _).trans hMass
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hR := b22NearMarkLower_pos hn
  have hRestrict : b22NoCrossNearMarkedWeightedValue n P k = ∑ r ∈ A, ∑ s ∈ S r, F r s := by
    unfold b22NoCrossNearMarkedWeightedValue
    rw [show A = G.filter (· ∈ Icc R U) from rfl, sum_filter]
    refine sum_congr rfl fun r _ => ?_
    by_cases hr : r ∈ Icc R U
    · rw [ite_eq_left hr, show S r = G.filter (b22NearMarks n r) from rfl, sum_filter]
    · rw [ite_eq_right hr]
      refine sum_eq_zero fun s _ => ?_
      by_cases hNear : b22NearMarks n r s
      · rw [ite_eq_left hNear]
        have hAbove : U < r := by
          have hL : R ≤ r := hNear.1
          exact lt_of_not_ge (fun h => hr (mem_Icc.mpr ⟨hL, h⟩))
        exact b22MarkedPhysicalTotal_eq_zero_of_gt P k hn hAbove
      · exact ite_eq_right hNear
  have hNeighbor (r : ℕ) : (S r).card ≤ 2 * J + 1 := by
    have hSub : S r ⊆ Icc (r - J) (r + J) := by
      intro s hs
      obtain ⟨_, _, _, hL, hU⟩ := (mem_filter.mp hs).2
      change r ≤ s + J at hL
      exact mem_Icc.mpr ⟨by omega, hU⟩
    exact (card_le_card hSub).trans (by rw [Nat.card_Icc]; omega)
  have hRatio (r s : ℕ) (hNear : b22NearMarks n r s) :
      (n : ℝ) / ((r : ℝ) * s) ≤ 2 * (n : ℝ) / (r : ℝ)^2 := by
    obtain ⟨hr, hs, _, hLow, _⟩ := hNear
    change 2 * J ≤ R at hRadius
    change R ≤ r at hr
    change R ≤ s at hs
    change r ≤ s + J at hLow
    have hrs : (r : ℝ) ≤ 2 * (s : ℝ) := by exact_mod_cast (show r ≤ 2*s by omega)
    have hr0 : (0 : ℝ) < r := by exact_mod_cast hR.trans_le hr
    have hs0 : (0 : ℝ) < s := by exact_mod_cast hR.trans_le hs
    apply (div_le_div_iff₀ (mul_pos hr0 hs0) (sq_pos_of_pos hr0)).2
    calc
      _ = ((n : ℝ) * r) * r := by ring
      _ ≤ ((n : ℝ) * r) * (2 * (s : ℝ)) := mul_le_mul_of_nonneg_left hrs (by positivity)
      _ = _ := by ring
  have hRow (r : ℕ) (hr : r ∈ A) :
      (∑ s ∈ S r, ‖F r s‖) ≤
        (C * (2 * (J : ℝ) + 1)) * (1 + 2 * (n : ℝ) / (r : ℝ)^2) := by
    let f := 1 + 2 * (n : ℝ) / (r : ℝ)^2
    have hF : 0 ≤ f := by dsimp only [f]; positivity
    have hN : ((S r).card : ℝ) ≤ 2 * (J : ℝ) + 1 := by exact_mod_cast hNeighbor r
    calc
      _ ≤ ∑ _ ∈ S r, C * f := by
        refine sum_le_sum fun s hs => ?_
        obtain ⟨hsG, hNear⟩ := mem_filter.mp hs
        exact (norm_b22MarkedPhysicalTotal_le P k hn hT hDiv hMass (mem_filter.mp hr).1 hsG hNear.2.2.1).trans
          (mul_le_mul_of_nonneg_left (add_le_add le_rfl (hRatio r s hNear)) hC)
      _ = ((S r).card : ℝ) * (C * f) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (2 * (J : ℝ) + 1) * (C * f) := mul_le_mul_of_nonneg_right hN (mul_nonneg hC hF)
      _ = _ := by dsimp only [f]; ring
  have hSum :
      ‖b22NoCrossNearMarkedWeightedValue n P k‖ ≤ C * (2 * (J : ℝ) + 1) * ((U : ℝ) + 4 * (n : ℝ) / R) := by
    rw [hRestrict]
    refine (norm_sum_le _ _).trans ((sum_le_sum fun _ _ => norm_sum_le _ _).trans ?_)
    calc
      _ ≤ ∑ r ∈ A, (C * (2 * (J : ℝ) + 1)) * (1 + 2 * (n : ℝ) / (r : ℝ)^2) := sum_le_sum hRow
      _ = _ * (∑ r ∈ A, (1 + 2 * (n : ℝ) / (r : ℝ)^2)) := (mul_sum _ _ _).symm
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact (sum_le_sum_of_subset_of_nonneg (fun r hr => (mem_filter.mp hr).2)
          (fun _ _ _ => by positivity)).trans (nearMarkSum_bound (n := n) (U := U) hR)
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 := zero_lt_one.trans_le hnR
  have hJ : 2 * (J : ℝ) + 1 ≤ 3 * (n : ℝ) ^ (1 / 32 : ℝ) := by
    have hFloor : (J : ℝ) ≤ (n : ℝ) ^ (1 / 32 : ℝ) := Nat.floor_le (by positivity)
    linarith only [hFloor, Real.one_le_rpow hnR (by norm_num : (0 : ℝ) ≤ 1 / 32)]
  have hU : (U : ℝ) ≤ 2 * (n : ℝ) ^ (321 / 512 : ℝ) := Nat.floor_le (by positivity)
  have hNR : (n : ℝ) / R ≤ (n : ℝ) ^ (321 / 512 : ℝ) := by
    have hCeil : (n : ℝ) ^ (3 / 8 : ℝ) ≤ (R : ℝ) := Nat.le_ceil _
    calc
      _ ≤ (n : ℝ) / (n : ℝ) ^ (3 / 8 : ℝ) := div_le_div_of_nonneg_left (by positivity) (by positivity) hCeil
      _ = (n : ℝ) ^ (5 / 8 : ℝ) := by
        calc
          _ = (n : ℝ) ^ (1 : ℝ) / (n : ℝ) ^ (3 / 8 : ℝ) := by rw [Real.rpow_one]
          _ = _ := by rw [← Real.rpow_sub hn0]; norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hnR (by norm_num)
  have hU' : (U : ℝ) + 4 * (n : ℝ) / R ≤ 6 * (n : ℝ) ^ (321 / 512 : ℝ) := by
    calc
      _ = (U : ℝ) + 4 * ((n : ℝ) / R) := by ring
      _ ≤ (2 * (n : ℝ) ^ (321 / 512 : ℝ)) + 4 * (n : ℝ) ^ (321 / 512 : ℝ) :=
        (add_le_add) hU (mul_le_mul_of_nonneg_left hNR (by norm_num))
      _ = _ := by ring
  calc
    _ ≤ _ := hSum
    _ ≤ C * (3 * (n : ℝ) ^ (1 / 32 : ℝ)) * (6 * (n : ℝ) ^ (321 / 512 : ℝ)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hJ hC) hU' (by positivity) (by positivity)
    _ = _ := by
      calc
        _ = (18 * T ^ 6 * logBudget n ^ 2 * M) *
            ((n : ℝ) ^ (1 / 32 : ℝ) * (n : ℝ) ^ (321 / 512 : ℝ)) := by dsimp only [C]; ring
        _ = _ := by rw [← Real.rpow_add hn0]; norm_num

theorem b22NoCrossNearPhysicalValue_finite_bound {n : ℕ} {T : ℝ} (P : ℕ → ℕ → Prop)
    (hn : 1 ≤ n) (hT : 1 ≤ T) (hDiv : ∀ m ≤ n, (m.divisors.card : ℝ) ≤ T)
    (hW : 2 * b22NormalizedArcWidth n * (edgeTwo n : ℝ) < 1)
    (hRadius : 2 * b22NearMarkRadius n ≤ b22NearMarkLower n) :
    ‖b22NoCrossNearPhysicalValue n P‖ ≤ 54 * T ^ 6 * logBudget n ^ 4 * (n : ℝ) ^ (1523 / 1536 : ℝ) := by
  have hQ : (edgeTwo n : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := Nat.floor_le (by positivity)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (zero_lt_one.trans_le hn)
  calc
    _ ≤ 18 * T ^ 6 * logBudget n ^ 2 * (3 * (edgeTwo n : ℝ) * logBudget n ^ 2) *
        (n : ℝ) ^ (337 / 512 : ℝ) :=
      b22NoCrossNearMarkedWeightedValue_finite_bound P _ hn hT hDiv (b22KernelAbsoluteMass_le hn hW) hRadius
    _ = (54 * T ^ 6 * logBudget n ^ 4) * (edgeTwo n : ℝ) * (n : ℝ) ^ (337 / 512 : ℝ) := by ring
    _ ≤ (54 * T ^ 6 * logBudget n ^ 4) * (n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (337 / 512 : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQ (by positivity)) (by positivity)
    _ = _ := by rw [mul_assoc, ← Real.rpow_add hn0]; norm_num

theorem b22NoCrossNearMarkValue_finite_bound {n : ℕ} {T : ℝ} (hn : 1 ≤ n) (hT : 1 ≤ T)
    (hDiv : ∀ m ≤ n, (m.divisors.card : ℝ) ≤ T)
    (hW : 2 * b22NormalizedArcWidth n * (edgeTwo n : ℝ) < 1)
    (hRadius : 2 * b22NearMarkRadius n ≤ b22NearMarkLower n) :
    ‖b22NoCrossNearMarkValue n‖ ≤ 54 * T ^ 6 * logBudget n ^ 4 * (n : ℝ) ^ (1523 / 1536 : ℝ) := by
  let P (x y : ℕ) := x.gcd y ≤ b22CommonDivisorCutoff n
  have hEq : b22NoCrossNearPhysicalValue n P = b22NoCrossNearMarkValue n := by
    unfold b22NoCrossNearPhysicalValue b22NoCrossNearMarkedWeightedValue b22NoCrossNearMarkValue
    refine sum_congr rfl fun r _ => sum_congr rfl fun s _ => ?_
    by_cases h : b22NearMarks n r s
    · simp only [h, ite_true]
      exact b22SeparatedWeightedTotal_eq_physicalCut n _ _ P
    · simp only [h, ite_false]
  rw [← hEq]
  exact b22NoCrossNearPhysicalValue_finite_bound P hn hT hDiv hW hRadius

theorem b22NoCrossNearPhysicalValue_power_bound (P : ℕ → ℕ → ℕ → Prop) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      ‖b22NoCrossNearPhysicalValue n (P n)‖ ≤ C * (n : ℝ) ^ (1523 / 1536 + ε) := by
  refine b22_pointwise_power_of_divisor_log_bound (A := 54) (j := 6) (k := 4)
    (by norm_num) (by decide) ?_ hε
  filter_upwards [eventually_b22WideArc_cover_disjoint, eventually_b22NearMarkRadius_le_half_lower]
    with n hW hR
  exact fun hn _ hT hDiv => b22NoCrossNearPhysicalValue_finite_bound (P n) hn hT hDiv hW hR

theorem b22NoCrossNearPhysicalValue_saving (P : ℕ → ℕ → ℕ → Prop) :
    Saving (fun n => b22NoCrossNearPhysicalValue n (P n)) :=
  b22_saving_of_pointwise_power (by norm_num : (1523 / 1536 : ℝ) < 1)
    (fun _ => b22NoCrossNearPhysicalValue_power_bound P)

def b22NoCrossNearMarkAtTotal (n m : ℕ) (P : ℕ → ℕ → Prop) : ℂ :=
  b22NoCrossNearMarkedWeightedValue n P (fun t => if t = m then 1 else 0)

theorem b22NoCrossNearMarkAtTotal_power_bound (P : ℕ → ℕ → ℕ → Prop) (m : ℕ → ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      ‖b22NoCrossNearMarkAtTotal n (m n) (P n)‖ ≤ C * (n : ℝ) ^ (337 / 512 + ε) := by
  refine b22_pointwise_power_of_divisor_log_bound (A := 18) (j := 6) (k := 2)
    (by norm_num) (by decide) ?_ hε
  filter_upwards [eventually_b22NearMarkRadius_le_half_lower] with n hR
  intro hn T hT hDiv
  have hMass : (∑ t ∈ Icc 0 (2 * n), ‖if t = m n then (1 : ℂ) else 0‖) ≤ 1 := by
    simp only [apply_ite, norm_one, norm_zero, sum_ite_eq']
    split_ifs <;> norm_num
  simpa only [b22NoCrossNearMarkAtTotal, mul_one] using
    b22NoCrossNearMarkedWeightedValue_finite_bound (P n) _ hn hT hDiv hMass hR

theorem b22NoCrossNearMarkValue_power_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      ‖b22NoCrossNearMarkValue n‖ ≤ C * (n : ℝ) ^ (1523 / 1536 + ε) := by
  refine b22_pointwise_power_of_divisor_log_bound (A := 54) (j := 6) (k := 4)
    (by norm_num) (by decide) ?_ hε
  filter_upwards [eventually_b22WideArc_cover_disjoint, eventually_b22NearMarkRadius_le_half_lower]
    with n hW hR
  exact fun hn _ hT hDiv => b22NoCrossNearMarkValue_finite_bound hn hT hDiv hW hR

theorem b22NoCrossNearMarkValue_saving : Saving b22NoCrossNearMarkValue :=
  b22_saving_of_pointwise_power (by norm_num : (1523 / 1536 : ℝ) < 1)
    (fun _ => b22NoCrossNearMarkValue_power_bound)

end

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22OtherMarksExceptional

open Finset

namespace B22PrimeDenseNonzeroProof

noncomputable section

/-- Control of the remaining mark pairs on the same sparse even targets,
with the original weights and the physical common-divisor cut. -/
def B22OtherMarksExceptional : Prop :=
  ∀ e : ℝ, 0 < e → ∃ X₀ : ℕ, ∀ k n : ℕ, X₀ ≤ 2 ^ k →
    n ∈ b22SeparatedBilateralExceptionalTargets (2 ^ k) →
      ‖b22NoCrossOtherMarkValue n‖ ≤ e * (n : ℝ)

theorem b22Separated_iff_otherMarks_exceptional :
    B22Separated ↔ B22OtherMarksExceptional := by
  rw [b22Separated_iff_smallCommonDivisor_exceptional]
  constructor
  · intro h e he
    obtain ⟨N, hN⟩ := h (e / 2) (half_pos he)
    obtain ⟨M, hM⟩ := b22NoCrossNearMarkValue_saving (e / 2) (half_pos he)
    refine ⟨max N M, fun k n hk hn => ?_⟩
    have hTarget := mem_filter.mp (mem_filter.mp hn).1
    have hXn := (mem_Icc.mp hTarget.1).1
    have hOriginal := hN k n ((le_max_left N M).trans hk) hn
    have hError := hM n (((le_max_right N M).trans hk).trans hXn) hTarget.2
    rw [eq_sub_of_add_eq (b22NoCrossSmallDivisor_nearMarks_partition n)]
    exact (norm_sub_le _ _).trans (by linarith only [hOriginal, hError])
  · intro h e he
    obtain ⟨N, hN⟩ := h (e / 2) (half_pos he)
    obtain ⟨M, hM⟩ := b22NoCrossNearMarkValue_saving (e / 2) (half_pos he)
    refine ⟨max N M, fun k n hk hn => ?_⟩
    have hTarget := mem_filter.mp (mem_filter.mp hn).1
    have hXn := (mem_Icc.mp hTarget.1).1
    have hNew := hN k n ((le_max_left N M).trans hk) hn
    have hError := hM n (((le_max_right N M).trans hk).trans hXn) hTarget.2
    rw [← b22NoCrossSmallDivisor_nearMarks_partition n]
    exact (norm_add_le _ _).trans (by linarith only [hNew, hError])

theorem b22_recovery_of_otherMarks_exceptional (hBalanced : B22Balanced)
    (hRest : B22OtherMarksExceptional) : Frozen.B22 :=
  b22_recovery hBalanced (b22Separated_iff_otherMarks_exceptional.mpr hRest)

end

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22OtherMarkPhysicalCoefficients

open Finset
open scoped Classical

namespace B22PrimeDenseNonzeroProof

noncomputable section

open DyadicMixedB4EnergyTail (logBudget one_le_logBudget)

/-- Both original atomic weights, with the mark restrictions and the physical
common-divisor cut retained before multiplication by the arc kernel. -/
def b22OtherMarkPairWeight (n : ℕ) (a b : Atom) : ℂ :=
  if a.physical.gcd b.physical ≤ b22CommonDivisorCutoff n ∧ ¬balancedShorts n a b then
    ∑ r ∈ b22GoodPrimeMarks n, ∑ s ∈ b22GoodPrimeMarks n,
      if b22NearMarks n r s then 0 else
        (a.weight (b22MarkOffMultiples n r s a.short) : ℂ) *
          (b.weight (b22MarkOffMultiples n s r b.short) : ℂ)
  else 0

/-- The signed coefficient for prescribed physical addends, after grouping
all original atoms and prime marks. -/
def b22OtherMarkPhysicalCoefficient (n x y : ℕ) : ℂ :=
  ∑ a ∈ (atoms n .second).filter (fun a => a.physical = x),
    ∑ b ∈ (atoms n .second).filter (fun b => b.physical = y), b22OtherMarkPairWeight n a b

def b22OtherMarkPhysicalValue (n : ℕ) (P : ℕ → ℕ → Prop) : ℂ :=
  ∑ x ∈ Icc 1 n, ∑ y ∈ Icc 1 n,
    if P x y then b22OtherMarkPhysicalCoefficient n x y *
      kernel (wideArcs n)ᶜ ((x : ℤ) + y - n) else 0

private theorem norm_b22MarkOffMultiples_weight_le (n r s : ℕ) (a : Atom) :
    ‖a.weight (b22MarkOffMultiples n r s a.short)‖ ≤
      ‖a.weight (b22GoodVaughanMark n r a.short)‖ := by
  by_cases h : s ∣ a.short * a.long
  · simp [Atom.weight, b22MarkOffMultiples, b22RestrictPhysical, h]
    positivity
  · simp [Atom.weight, b22MarkOffMultiples, b22RestrictPhysical, h]

private def b22AbsoluteMarkWeight (n : ℕ) (a : Atom) : ℝ :=
  ∑ r ∈ b22GoodPrimeMarks n, ‖a.weight (b22GoodVaughanMark n r a.short)‖

private theorem b22AbsoluteMarkWeight_nonneg (n : ℕ) (a : Atom) : 0 ≤ b22AbsoluteMarkWeight n a :=
  sum_nonneg fun _ _ => norm_nonneg _

private theorem b22AbsoluteMarkWeight_le_physical {n : ℕ} (hn : 1 ≤ n) {a : Atom}
    (ha : a ∈ atoms n .second) :
    b22AbsoluteMarkWeight n a ≤ (a.physical.divisors.card : ℝ) ^ 2 * logBudget n := by
  let D : ℝ := a.physical.divisors.card
  let L := logBudget n
  let G := b22GoodPrimeMarks n
  let R := G.filter (fun r => r ∣ a.physical)
  let f (r : ℕ) := ‖a.weight (b22GoodVaughanMark n r a.short)‖
  have hPhys := mem_Icc.mp (b22Atom_physical_mem_Icc ha)
  have hPhys0 : a.physical ≠ 0 := (zero_lt_one.trans_le hPhys.1).ne'
  have hLong : a.long ∣ a.physical := by
    rw [b22Atom_physical_eq_mul ha]
    exact dvd_mul_left _ _
  have hLongCard : (a.long.divisors.card : ℝ) ≤ D := by
    dsimp only [D]
    exact_mod_cast card_le_card (Nat.divisors_subset_of_dvd hPhys0 hLong)
  have hW0 : 0 ≤ D * L := mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans (one_le_logBudget n))
  have hWeight (r : ℕ) : f r ≤ D * L := by
    have hMarked := (norm_b22VaughanMarkedRest_le_divisorCard (r := r) (a := a.short)
      (b22Atom_long_le ha)).trans
      (mul_le_mul_of_nonneg_right hLongCard (zero_le_one.trans (one_le_logBudget n)))
    exact norm_b22AtomWeight_le_of_norm_value_le (norm_b22RestrictPhysical_le hW0 hMarked)
  have hSub : R ⊆ a.physical.divisors := by
    intro r hr
    exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hr).2, hPhys0⟩
  have hCard : (R.card : ℝ) ≤ D := by
    dsimp only [D]
    exact_mod_cast card_le_card hSub
  calc
    b22AbsoluteMarkWeight n a = ∑ r ∈ R, f r := by
      rw [show R = G.filter (fun r => r ∣ a.physical) from rfl, sum_filter]
      refine sum_congr rfl fun r _ => ?_
      by_cases hr : r ∣ a.physical
      · simp [hr, f]
      · have hz : b22GoodVaughanMark n r a.short a.long = 0 := by
          by_contra h
          exact hr (b22GoodVaughanMark_support hn ha h).2.1
        simp [hr, f, Atom.weight, hz]
    _ ≤ ∑ _ ∈ R, D * L := sum_le_sum fun r _ => hWeight r
    _ = (R.card : ℝ) * (D * L) := by simp only [sum_const, nsmul_eq_mul]
    _ ≤ D * (D * L) := mul_le_mul_of_nonneg_right hCard hW0
    _ = _ := by rw [pow_two, mul_assoc]

/-- The absolute Vaughan mass above one physical position is controlled by
its own divisor count, with optional short phases. -/
theorem sum_norm_b22GoodRestPhysicalCoefficient_le_local {n : ℕ} (hn : 1 ≤ n)
    (m : ℕ) (z : ℕ → ℂ) (hz : ∀ j, ‖z j‖ ≤ 1) :
    (∑ a ∈ (atoms n .second).filter (fun a => a.physical = m),
      ‖b22AtomPhaseWeight (b22GoodVaughanRest n) z a‖) ≤
      (m.divisors.card : ℝ) ^ 4 * logBudget n := by
  let A := (atoms n .second).filter (fun a => a.physical = m)
  let W := (m.divisors.card : ℝ) ^ 2 * logBudget n
  have hW : 0 ≤ W := mul_nonneg (sq_nonneg _) (zero_le_one.trans (one_le_logBudget n))
  have hCard : (A.card : ℝ) ≤ (m.divisors.card : ℝ) ^ 2 := by
    exact_mod_cast b22AtomPhysicalFiber_card_le n m
  have hWeight (a : Atom) (ha : a ∈ A) :
      ‖b22AtomPhaseWeight (b22GoodVaughanRest n) z a‖ ≤ W := by
    obtain ⟨haA, haX⟩ := mem_filter.mp ha
    have hRest : ‖a.weight (b22GoodVaughanRest n a.short)‖ ≤ b22AbsoluteMarkWeight n a := by
      rw [Atom.weight, b22GoodVaughanRest_eq_sum_prime_marks hn haA, mul_sum]
      exact norm_sum_le _ _
    have hLocal := (hRest.trans (b22AbsoluteMarkWeight_le_physical hn haA))
    rw [haX] at hLocal
    rw [b22AtomPhaseWeight, norm_mul, Complex.norm_real]
    exact (mul_le_mul hLocal (hz _) (norm_nonneg _) hW).trans_eq (mul_one W)
  calc
    _ ≤ ∑ _ ∈ A, W := sum_le_sum hWeight
    _ = (A.card : ℝ) * W := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (m.divisors.card : ℝ) ^ 2 * W := mul_le_mul_of_nonneg_right hCard hW
    _ = _ := by dsimp only [W]; ring

/-- The true one-sided Vaughan signal with optional short phases has the
same local divisor majorant used in the two-sided physical estimate. -/
theorem norm_b22GoodRestPhysicalCoefficient_le_local {n : ℕ} (hn : 1 ≤ n)
    (m : ℕ) (z : ℕ → ℂ) (hz : ∀ j, ‖z j‖ ≤ 1) :
    ‖b22PhysicalQuotientCoefficient n 1 (b22AtomPhaseWeight (b22GoodVaughanRest n) z) m‖ ≤
      (m.divisors.card : ℝ) ^ 4 * logBudget n := by
  unfold b22PhysicalQuotientCoefficient
  simp only [one_mul]
  exact (norm_sum_le _ _).trans (sum_norm_b22GoodRestPhysicalCoefficient_le_local hn m z hz)

private theorem norm_b22OtherMarkPairWeight_le (n : ℕ) (a b : Atom) :
    ‖b22OtherMarkPairWeight n a b‖ ≤ b22AbsoluteMarkWeight n a * b22AbsoluteMarkWeight n b := by
  by_cases h : a.physical.gcd b.physical ≤ b22CommonDivisorCutoff n ∧ ¬balancedShorts n a b
  · unfold b22OtherMarkPairWeight b22AbsoluteMarkWeight
    rw [ite_eq_left h, sum_mul]
    refine (norm_sum_le _ _).trans (sum_le_sum fun r _ => ?_)
    rw [mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun s _ => ?_)
    by_cases hNear : b22NearMarks n r s
    · rw [ite_eq_left hNear, norm_zero]
      positivity
    · rw [ite_eq_right hNear, norm_mul, Complex.norm_real, Complex.norm_real]
      exact mul_le_mul (norm_b22MarkOffMultiples_weight_le n r s a)
        (norm_b22MarkOffMultiples_weight_le n s r b) (norm_nonneg _) (norm_nonneg _)
  · rw [b22OtherMarkPairWeight, ite_eq_right h, norm_zero]
    exact mul_nonneg (b22AbsoluteMarkWeight_nonneg n a) (b22AbsoluteMarkWeight_nonneg n b)

/-- The two physical positions have separate divisor-count majorants. -/
theorem norm_b22OtherMarkPhysicalCoefficient_le_local {n x y : ℕ} (hn : 1 ≤ n) :
    ‖b22OtherMarkPhysicalCoefficient n x y‖ ≤
      ((x.divisors.card : ℝ) ^ 4 * (y.divisors.card : ℝ) ^ 4) * logBudget n ^ 2 := by
  let A (m : ℕ) := (atoms n .second).filter (fun a => a.physical = m)
  let D (m : ℕ) : ℝ := m.divisors.card
  let B (m : ℕ) := D m ^ 2 * logBudget n
  have hB0 (m : ℕ) : 0 ≤ B m := mul_nonneg (sq_nonneg _) (zero_le_one.trans (one_le_logBudget n))
  have hFiberCard (m : ℕ) : ((A m).card : ℝ) ≤ D m ^ 2 := by
    dsimp only [D, A]
    exact_mod_cast b22AtomPhysicalFiber_card_le n m
  have hWeight (m : ℕ) (a : Atom) (ha : a ∈ A m) : b22AbsoluteMarkWeight n a ≤ B m := by
    have h := b22AbsoluteMarkWeight_le_physical hn (mem_filter.mp ha).1
    rwa [(mem_filter.mp ha).2] at h
  unfold b22OtherMarkPhysicalCoefficient
  calc
    _ ≤ ∑ a ∈ A x, ∑ b ∈ A y, ‖b22OtherMarkPairWeight n a b‖ :=
      (norm_sum_le _ _).trans (sum_le_sum fun _ _ => norm_sum_le _ _)
    _ ≤ ∑ _ ∈ A x, ∑ _ ∈ A y, B x * B y := by
      refine sum_le_sum fun a ha => sum_le_sum fun b hb => ?_
      exact (norm_b22OtherMarkPairWeight_le n a b).trans
        (mul_le_mul (hWeight x a ha) (hWeight y b hb) (b22AbsoluteMarkWeight_nonneg n b) (hB0 x))
    _ = (((A x).card : ℝ) * ((A y).card : ℝ)) * (B x * B y) := by
      simp only [sum_const, nsmul_eq_mul]
      ring
    _ ≤ (D x ^ 2 * D y ^ 2) * (B x * B y) := mul_le_mul_of_nonneg_right
      (mul_le_mul (hFiberCard x) (hFiberCard y) (Nat.cast_nonneg _) (sq_nonneg _))
      (mul_nonneg (hB0 x) (hB0 y))
    _ = _ := by dsimp only [B, D]; ring

theorem norm_b22OtherMarkPhysicalCoefficient_le {n x y : ℕ} {T : ℝ} (hn : 1 ≤ n)
    (_hT : 1 ≤ T) (hDiv : ∀ m ≤ n, (m.divisors.card : ℝ) ≤ T) (hx : x ≤ n) (hy : y ≤ n) :
    ‖b22OtherMarkPhysicalCoefficient n x y‖ ≤ T ^ 8 * logBudget n ^ 2 := by
  refine (norm_b22OtherMarkPhysicalCoefficient_le_local hn).trans ?_
  calc
    _ ≤ (T ^ 4 * T ^ 4) * logBudget n ^ 2 := mul_le_mul_of_nonneg_right
      (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) (hDiv x hx) 4)
        (pow_le_pow_left₀ (Nat.cast_nonneg _) (hDiv y hy) 4) (by positivity) (by positivity))
      (sq_nonneg _)
    _ = _ := by ring

end

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22OtherMarkOffsetProjection

open Finset
open scoped Classical

namespace B22PrimeDenseNonzeroProof

noncomputable section

open DyadicMixedB4EnergyTail (logBudget one_le_logBudget)

/-- Grouping the far-mark weights by their two physical positions commutes
with both a physical cut and a weight on the physical total. -/
theorem b22OtherMarkPhysicalCoeff_sum_eq_atomic (n : ℕ) (P : ℕ → ℕ → Prop) (k : ℕ → ℂ) :
    (∑ x ∈ Icc 1 n, ∑ y ∈ Icc 1 n,
      if P x y then b22OtherMarkPhysicalCoefficient n x y * k (x + y) else 0) =
      ∑ a ∈ atoms n .second, ∑ b ∈ atoms n .second,
        if P a.physical b.physical then
          b22OtherMarkPairWeight n a b * k (a.physical + b.physical) else 0 := by
  let I := Icc 1 n
  let A := atoms n .second
  let f (p : Atom × Atom) := (p.1.physical, p.2.physical)
  let K (p : ℕ × ℕ) := if P p.1 p.2 then k (p.1 + p.2) else 0
  have hMaps (p : Atom × Atom) (hp : p ∈ A ×ˢ A) : f p ∈ I ×ˢ I := by
    obtain ⟨ha, hb⟩ := mem_product.mp hp
    exact mem_product.mpr ⟨b22Atom_physical_mem_Icc ha, b22Atom_physical_mem_Icc hb⟩
  have hFiber (xy : ℕ × ℕ) :
      (A ×ˢ A).filter (fun p => f p = xy) =
        (A.filter (fun a => a.physical = xy.1)) ×ˢ (A.filter (fun b => b.physical = xy.2)) := by
    ext p
    simp only [mem_filter, mem_product, f, Prod.ext_iff]
    tauto
  have hPhysical (xy : ℕ × ℕ) :
      b22OtherMarkPhysicalCoefficient n xy.1 xy.2 * K xy =
        ∑ p ∈ (A ×ˢ A).filter (fun p => f p = xy), b22OtherMarkPairWeight n p.1 p.2 * K (f p) := by
    rw [hFiber, sum_product, b22OtherMarkPhysicalCoefficient, sum_mul]
    refine sum_congr rfl fun a ha => ?_
    rw [sum_mul]
    refine sum_congr rfl fun b hb => ?_
    have hx : a.physical = xy.1 := (mem_filter.mp ha).2
    have hy : b.physical = xy.2 := (mem_filter.mp hb).2
    rw [show f (a, b) = xy from Prod.ext hx hy]
  calc
    _ = ∑ xy ∈ I ×ˢ I, b22OtherMarkPhysicalCoefficient n xy.1 xy.2 * K xy := by
      simp only [I, K, sum_product, mul_ite, mul_zero]
    _ = ∑ xy ∈ I ×ˢ I, ∑ p ∈ (A ×ˢ A).filter (fun p => f p = xy),
          b22OtherMarkPairWeight n p.1 p.2 * K (f p) := sum_congr rfl fun xy _ => hPhysical xy
    _ = ∑ p ∈ A ×ˢ A, b22OtherMarkPairWeight n p.1 p.2 * K (f p) :=
      sum_fiberwise_of_maps_to hMaps _
    _ = _ := by simp only [A, K, f, sum_product, mul_ite, mul_zero]

theorem b22OtherMarkPhysicalValue_true (n : ℕ) :
    b22OtherMarkPhysicalValue n (fun _ _ => True) = b22NoCrossOtherMarkValue n := by
  let A := atoms n .second
  let G := b22GoodPrimeMarks n
  let f (p : Atom × Atom) := (p.1.physical, p.2.physical)
  let K (p : ℕ × ℕ) := kernel (wideArcs n)ᶜ ((p.1 : ℤ) + p.2 - n)
  let term (r s : ℕ) (a b : Atom) :=
    if a.physical.gcd b.physical ≤ b22CommonDivisorCutoff n ∧ ¬balancedShorts n a b then
      if b22NearMarks n r s then 0 else
        (a.weight (b22MarkOffMultiples n r s a.short) : ℂ) *
          (b.weight (b22MarkOffMultiples n s r b.short) : ℂ) * K (a.physical, b.physical)
    else 0
  have hAtomic (p : Atom × Atom) :
      b22OtherMarkPairWeight n p.1 p.2 * K (f p) =
        ∑ rs ∈ G ×ˢ G, term rs.1 rs.2 p.1 p.2 := by
    rw [sum_product]
    by_cases h : p.1.physical.gcd p.2.physical ≤ b22CommonDivisorCutoff n ∧ ¬balancedShorts n p.1 p.2
    · rw [b22OtherMarkPairWeight, ite_eq_left h, sum_mul]
      refine sum_congr rfl fun r _ => ?_
      rw [sum_mul]
      refine sum_congr rfl fun s _ => ?_
      by_cases hNear : b22NearMarks n r s <;> simp [term, h, hNear, f]
    · simp [b22OtherMarkPairWeight, h, term]
  calc
    _ = ∑ p ∈ A ×ˢ A, b22OtherMarkPairWeight n p.1 p.2 * K (f p) := by
      simpa only [b22OtherMarkPhysicalValue, A, K, f, sum_product, ite_true, Nat.cast_add] using
        b22OtherMarkPhysicalCoeff_sum_eq_atomic n (fun _ _ => True)
          (fun m => kernel (wideArcs n)ᶜ ((m : ℤ) - n))
    _ = ∑ p ∈ A ×ˢ A, ∑ rs ∈ G ×ˢ G, term rs.1 rs.2 p.1 p.2 := sum_congr rfl fun p _ => hAtomic p
    _ = ∑ rs ∈ G ×ˢ G, ∑ p ∈ A ×ˢ A, term rs.1 rs.2 p.1 p.2 := sum_comm
    _ = _ := by
      rw [b22NoCrossOtherMarkValue, sum_product]
      refine sum_congr rfl fun r _ => sum_congr rfl fun s _ => ?_
      by_cases hNear : b22NearMarks n r s
      · simp [term, hNear]
      · rw [ite_eq_right hNear, sum_product]
        change (∑ a ∈ A, ∑ b ∈ A, term r s a b) = b22SeparatedWeightedPhysicalCut n
          (b22MarkOffMultiples n r s) (b22MarkOffMultiples n s r)
          (fun x y => x.gcd y ≤ b22CommonDivisorCutoff n)
        unfold b22SeparatedWeightedPhysicalCut
        refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
        by_cases hCut : a.physical.gcd b.physical ≤ b22CommonDivisorCutoff n ∧ ¬balancedShorts n a b
        · simp [term, hNear, K, hCut]
        · simp [term, hCut]

theorem b22OtherMarkPhysicalValue_partition (n : ℕ) (P : ℕ → ℕ → Prop) :
    b22OtherMarkPhysicalValue n (fun x y => ¬P x y) + b22OtherMarkPhysicalValue n P =
      b22NoCrossOtherMarkValue n := by
  rw [← b22OtherMarkPhysicalValue_true]
  unfold b22OtherMarkPhysicalValue
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  by_cases hp : P x y <;> simp [hp]

def b22PhysicalPairsAtTotal (n m : ℕ) (P : ℕ → ℕ → Prop) : Finset (ℕ × ℕ) :=
  (((Icc 1 n) ×ˢ Icc 1 n).filter (fun p => P p.1 p.2)).filter (fun p => p.1 + p.2 = m)

theorem b22PhysicalPairsAtTotal_card_le_first {n m : ℕ} {P : ℕ → ℕ → Prop} {I : Finset ℕ}
    (h : ∀ p ∈ b22PhysicalPairsAtTotal n m P, p.1 ∈ I) :
    (b22PhysicalPairsAtTotal n m P).card ≤ I.card := by
  refine card_le_card_of_injOn Prod.fst h ?_
  intro p hp q hq he
  have hp' : p ∈ b22PhysicalPairsAtTotal n m P := hp
  have hq' : q ∈ b22PhysicalPairsAtTotal n m P := hq
  have ht := (mem_filter.mp hp').2
  have hu := (mem_filter.mp hq').2
  exact Prod.ext he (by omega)

theorem b22PhysicalPairsAtTotal_card_le_second {n m : ℕ} {P : ℕ → ℕ → Prop} {I : Finset ℕ}
    (h : ∀ p ∈ b22PhysicalPairsAtTotal n m P, p.2 ∈ I) :
    (b22PhysicalPairsAtTotal n m P).card ≤ I.card := by
  refine card_le_card_of_injOn Prod.snd h ?_
  intro p hp q hq he
  have hp' : p ∈ b22PhysicalPairsAtTotal n m P := hp
  have hq' : q ∈ b22PhysicalPairsAtTotal n m P := hq
  have ht := (mem_filter.mp hp').2
  have hu := (mem_filter.mp hq').2
  exact Prod.ext (by omega) he

theorem b22PhysicalPairsAtTotal_card_le (n m : ℕ) (P : ℕ → ℕ → Prop) :
    (b22PhysicalPairsAtTotal n m P).card ≤ n := by
  simpa [Nat.card_Icc] using b22PhysicalPairsAtTotal_card_le_first (I := Icc 1 n)
    (fun p hp => (mem_product.mp (mem_filter.mp (mem_filter.mp hp).1).1).1)

theorem b22OtherMarkPhysicalValue_eq_sum_totals {n : ℕ} (P : ℕ → ℕ → Prop) (M : Finset ℕ)
    (hM : ∀ x ∈ Icc 1 n, ∀ y ∈ Icc 1 n, P x y → x + y ∈ M) :
    b22OtherMarkPhysicalValue n P =
      ∑ m ∈ M, (∑ p ∈ b22PhysicalPairsAtTotal n m P, b22OtherMarkPhysicalCoefficient n p.1 p.2) *
        kernel (wideArcs n)ᶜ ((m : ℤ) - n) := by
  let S := ((Icc 1 n) ×ˢ Icc 1 n).filter (fun p : ℕ × ℕ => P p.1 p.2)
  let t (p : ℕ × ℕ) := p.1 + p.2
  let F (p : ℕ × ℕ) := b22OtherMarkPhysicalCoefficient n p.1 p.2 *
    kernel (wideArcs n)ᶜ (((t p : ℕ) : ℤ) - n)
  have hMaps (p : ℕ × ℕ) (hp : p ∈ S) : t p ∈ M := by
    obtain ⟨hxy, hp⟩ := mem_filter.mp hp
    obtain ⟨hx, hy⟩ := mem_product.mp hxy
    exact hM p.1 hx p.2 hy hp
  calc
    _ = ∑ p ∈ S, F p := by
      simp only [S, sum_filter, sum_product, F, t, Nat.cast_add, b22OtherMarkPhysicalValue]
    _ = ∑ m ∈ M, ∑ p ∈ S.filter (fun p => t p = m), F p :=
      (sum_fiberwise_of_maps_to hMaps F).symm
    _ = _ := by
      refine sum_congr rfl fun m _ => ?_
      rw [sum_mul]
      refine sum_congr rfl fun p hp => ?_
      have h : t p = m := (mem_filter.mp hp).2
      simp only [F, h]

/-- Uniform counting of physical pairs at each total controls any fixed
collection of original offsets. -/
theorem b22OtherMarkPhysicalValue_norm_le_by_total {n B : ℕ} {T : ℝ}
    (hn : 1 ≤ n) (hT : 1 ≤ T) (hDiv : ∀ m ≤ n, (m.divisors.card : ℝ) ≤ T)
    (P : ℕ → ℕ → Prop) (M : Finset ℕ)
    (hM : ∀ x ∈ Icc 1 n, ∀ y ∈ Icc 1 n, P x y → x + y ∈ M)
    (hCount : ∀ m ∈ M, (b22PhysicalPairsAtTotal n m P).card ≤ B) :
    ‖b22OtherMarkPhysicalValue n P‖ ≤ (B : ℝ) * (T ^ 8 * logBudget n ^ 2) *
      ∑ m ∈ M, ‖kernel (wideArcs n)ᶜ ((m : ℤ) - n)‖ := by
  rw [b22OtherMarkPhysicalValue_eq_sum_totals P M hM, mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun m hm => ?_)
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  calc
    _ ≤ ∑ p ∈ b22PhysicalPairsAtTotal n m P, ‖b22OtherMarkPhysicalCoefficient n p.1 p.2‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _ ∈ b22PhysicalPairsAtTotal n m P, T ^ 8 * logBudget n ^ 2 := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨hp1, hp2⟩ := mem_product.mp (mem_filter.mp (mem_filter.mp hp).1).1
      exact norm_b22OtherMarkPhysicalCoefficient_le hn hT hDiv (mem_Icc.mp hp1).2 (mem_Icc.mp hp2).2
    _ = ((b22PhysicalPairsAtTotal n m P).card : ℝ) * (T ^ 8 * logBudget n ^ 2) := by
      rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hCount m hm) (by positivity)

end

end B22PrimeDenseNonzeroProof

end
