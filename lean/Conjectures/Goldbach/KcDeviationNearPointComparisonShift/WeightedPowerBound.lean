import Mathlib
import Conjectures.Goldbach.KcDeviationNearPointComparisonShift.BetaFourier
import Conjectures.Goldbach.KcDeviationNearPointComparisonShift.PrimeBandBeta
import Conjectures.Goldbach.KcDeviationNearPointComparisonShift.Power.WeylPowerShiftV1
import Conjectures.Goldbach.KcDeviationNearPointComparisonShift.Power.WeylFractionSeparationV1
import Conjectures.Goldbach.KcDeviationNearPointComparisonShift.Power.WeylWindowV1

/- The exact q term is retained, including at zero approximation error. -/
noncomputable section
namespace KcNpcShift
open Erdos12Proof

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (m : ι → ℕ) [∀ i, NeZero (m i)]

def shiftErrorConstant (d : ℕ) : ℝ := Real.pi * (d : ℝ) * (3 : ℝ) ^ (d - 1)

theorem shiftErrorConstant_nonneg (d : ℕ) : 0 ≤ shiftErrorConstant d := by
  unfold shiftErrorConstant
  positivity

theorem powerSpectrumSum_norm_le_length (d : ℕ) (α : ℝ) (u ℓ : ℕ)
    (k : ComplexSieveCube m) : ‖powerSpectrumSum m d α u ℓ k‖ ≤ (ℓ : ℝ) := by
  simpa [powerSpectrumSum] using
    (KcNpc.model_norm_sum_le (Finset.Icc 1 ℓ)
      (fun n => α * ((u + n : ℕ) : ℝ) ^ d +
        sieveFrequency m k * ((u + n : ℕ) : ℝ)))

theorem powerSpectrumSum_nonresonant_bound
    (d N ℓ u q : ℕ) (α V : ℝ) (a : ℤ)
    (hd : 1 ≤ d) (hN : 1 ≤ N) (hℓ : ℓ ≤ N) (hu : u + ℓ ≤ 2 * N)
    (hq : q ≤ N) (hV : 0 ≤ V)
    (happrox : |(q : ℝ) * α - (a : ℝ)| ≤ V / (N : ℝ) ^ d)
    (k : ComplexSieveCube m)
    (hnot : unitExp ((q : ℝ) * sieveFrequency m k) ≠ 1) :
    ‖powerSpectrumSum m d α u ℓ k‖ ≤
      ((q : ℝ) + shiftErrorConstant d * V) * (spectralDenominator m k : ℝ) := by
  have hb : (0 : ℝ) < spectralDenominator m k :=
    Nat.cast_pos.mpr (spectralDenominator_pos m k)
  have hsep := spectral_nonresonant_lower m k q hnot
  have hshift := power_nonresonant d N ℓ u q α (sieveFrequency m k) V a
    hd hN hℓ hu hq hV happrox
  change ‖1 - KcNpc.eK ((q : ℝ) * sieveFrequency m k)‖ *
    ‖powerSpectrumSum m d α u ℓ k‖ ≤ _ at hshift
  have hm := (mul_le_mul_of_nonneg_right hsep
    (norm_nonneg (powerSpectrumSum m d α u ℓ k))).trans hshift
  apply (mul_le_mul_iff_right₀ (show (0 : ℝ) < 2 by norm_num)).mp
  calc
    2 * ‖powerSpectrumSum m d α u ℓ k‖ =
        ((2 / (spectralDenominator m k : ℝ)) *
          ‖powerSpectrumSum m d α u ℓ k‖) * (spectralDenominator m k : ℝ) := by
      field_simp [hb.ne'] <;> ring
    _ ≤ (2 * (q : ℝ) +
        (2 * Real.pi * (d : ℝ) * (3 : ℝ) ^ (d - 1)) * V) *
          (spectralDenominator m k : ℝ) :=
      mul_le_mul_of_nonneg_right hm hb.le
    _ = 2 * (((q : ℝ) + shiftErrorConstant d * V) *
        (spectralDenominator m k : ℝ)) := by
      unfold shiftErrorConstant
      ring

theorem betaPowerSum_bound_of_approximation
    (hprime : ∀ i, (m i).Prime)
    (hcop : ∀ i j, i ≠ j → (m i).Coprime (m j))
    (hinj : Function.Injective m) (D : ℕ) (hD : 0 < D)
    (hlarge : ∀ i, 5 ^ (2 * D) ≤ m i)
    (R : ℝ) (hR : 1 < R)
    (d N ℓ u q : ℕ) (α V : ℝ) (a : ℤ)
    (hd : 1 ≤ d) (hN : 1 ≤ N) (hℓ : ℓ ≤ N) (hu : u + ℓ ≤ 2 * N)
    (hq0 : 0 < q) (hq : q ≤ N) (hV : 0 ≤ V)
    (happrox : |(q : ℝ) * α - (a : ℝ)| ≤ V / (N : ℝ) ^ d)
    (S : ℝ) (hS : 0 ≤ S)
    (hmax : ∀ k : ComplexSieveCube m, (spectralDenominator m k : ℝ) < R ^ 2 →
      ‖powerSpectrumSum m d α u ℓ k‖ ≤ S) :
    ‖betaPowerSum m R d α u ℓ‖ ≤
      S * (q : ℝ) ^ (1 / (2 * (D : ℝ))) +
        ((q : ℝ) + shiftErrorConstant d * V) * Real.exp 4 * R ^ 6 := by
  classical
  let Ω : Finset (ComplexSieveCube m) :=
    Finset.univ.filter (fun k => (spectralDenominator m k : ℝ) < R ^ 2)
  let P (k : ComplexSieveCube m) : Prop := unitExp ((q : ℝ) * sieveFrequency m k) = 1
  let c (k : ComplexSieveCube m) : ℝ := |betaCoefficient m R k|
  let F (k : ComplexSieveCube m) : ℝ := ‖powerSpectrumSum m d α u ℓ k‖
  let B : ℝ := (q : ℝ) + shiftErrorConstant d * V
  have hm : ∀ i, 1 < m i := fun i => (hprime i).one_lt
  have hc (k : ComplexSieveCube m) : 0 ≤ c k := abs_nonneg _
  have hB : 0 ≤ B := add_nonneg (Nat.cast_nonneg q)
    (mul_nonneg (shiftErrorConstant_nonneg d) hV)
  have hresmass :
      (∑ k : ComplexSieveCube m with P k, c k) ≤ (q : ℝ) ^ (1 / (2 * (D : ℝ))) := by
    simpa only [P, c, betaCoefficient] using
      scaled_resonant_coefficient_power_bound m hprime hcop D q hD hq0 hlarge R hR
  have hdenmass :
      (∑ k ∈ Ω, (spectralDenominator m k : ℝ) * c k) ≤ Real.exp 4 * R ^ 6 := by
    simpa only [Ω, c, betaCoefficient] using
      scaled_spectrum_denominator_mass_bound m hm hinj R hR
  have hres :
      (∑ k ∈ Ω with P k, c k * F k) ≤ S * (q : ℝ) ^ (1 / (2 * (D : ℝ))) := by
    have hsub : Ω.filter P ⊆ Finset.univ.filter P := by
      intro k hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩
    calc
      _ ≤ ∑ k ∈ Ω with P k, c k * S := by
        apply Finset.sum_le_sum
        intro k hk
        have hkΩ := (Finset.mem_filter.mp hk).1
        exact mul_le_mul_of_nonneg_left (hmax k (Finset.mem_filter.mp hkΩ).2) (hc k)
      _ = S * ∑ k ∈ Ω with P k, c k := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k hk
        ring
      _ ≤ S * ∑ k : ComplexSieveCube m with P k, c k :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => hc k)) hS
      _ ≤ _ := mul_le_mul_of_nonneg_left hresmass hS
  have hnonres : (∑ k ∈ Ω with ¬ P k, c k * F k) ≤ B * Real.exp 4 * R ^ 6 := by
    have hsub : Ω.filter (fun k => ¬ P k) ⊆ Ω := Finset.filter_subset _ _
    calc
      _ ≤ ∑ k ∈ Ω with ¬ P k, c k * (B * (spectralDenominator m k : ℝ)) := by
        apply Finset.sum_le_sum
        intro k hk
        exact mul_le_mul_of_nonneg_left
          (powerSpectrumSum_nonresonant_bound m d N ℓ u q α V a hd hN hℓ hu hq hV
            happrox k (Finset.mem_filter.mp hk).2) (hc k)
      _ = B * ∑ k ∈ Ω with ¬ P k, (spectralDenominator m k : ℝ) * c k := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k hk
        ring
      _ ≤ B * ∑ k ∈ Ω, (spectralDenominator m k : ℝ) * c k :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg hsub
            (fun k _ _ => mul_nonneg (Nat.cast_nonneg _) (hc k))) hB
      _ ≤ B * (Real.exp 4 * R ^ 6) := mul_le_mul_of_nonneg_left hdenmass hB
      _ = _ := by ring
  calc
    _ ≤ ∑ k ∈ Ω, c k * F k := betaPowerSum_norm_le_spectral m hm R (by linarith) d α u ℓ
    _ = (∑ k ∈ Ω with P k, c k * F k) + (∑ k ∈ Ω with ¬ P k, c k * F k) :=
      (Finset.sum_filter_add_sum_filter_not Ω P (fun k => c k * F k)).symm
    _ ≤ _ := add_le_add hres hnonres

theorem betaPowerSum_bound_of_approximation_le
    (hprime : ∀ i, (m i).Prime)
    (hcop : ∀ i j, i ≠ j → (m i).Coprime (m j))
    (hinj : Function.Injective m) (D : ℕ) (hD : 0 < D)
    (hlarge : ∀ i, 5 ^ (2 * D) ≤ m i)
    (R : ℝ) (hR : 1 < R)
    (d N ℓ u q : ℕ) (α V : ℝ) (a : ℤ)
    (hd : 1 ≤ d) (hN : 1 ≤ N) (hℓ : ℓ ≤ N) (hu : u + ℓ ≤ 2 * N)
    (hq0 : 0 < q) (hq : q ≤ N) (hV : 0 ≤ V) (hqV : (q : ℝ) ≤ V)
    (happrox : |(q : ℝ) * α - (a : ℝ)| ≤ V / (N : ℝ) ^ d)
    (S : ℝ) (hS : 0 ≤ S)
    (hmax : ∀ k : ComplexSieveCube m, (spectralDenominator m k : ℝ) < R ^ 2 →
      ‖powerSpectrumSum m d α u ℓ k‖ ≤ S) :
    ‖betaPowerSum m R d α u ℓ‖ ≤
      S * (q : ℝ) ^ (1 / (2 * (D : ℝ))) +
        (1 + shiftErrorConstant d) * V * Real.exp 4 * R ^ 6 := by
  apply (betaPowerSum_bound_of_approximation m hprime hcop hinj D hD hlarge R hR
    d N ℓ u q α V a hd hN hℓ hu hq0 hq hV happrox S hS hmax).trans
  apply add_le_add (le_refl _)
  have hB : (q : ℝ) + shiftErrorConstant d * V ≤ (1 + shiftErrorConstant d) * V := by
    nlinarith
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hB (Real.exp_pos 4).le) (by positivity)

theorem betaPowerSum_zero_norm_le
    (hprime : ∀ i, (m i).Prime)
    (hcop : ∀ i j, i ≠ j → (m i).Coprime (m j))
    (hinj : Function.Injective m) (D : ℕ) (hD : 0 < D)
    (hlarge : ∀ i, 5 ^ (2 * D) ≤ m i)
    (R : ℝ) (hR : 1 < R) (d N ℓ u : ℕ)
    (hd : 1 ≤ d) (hN : 1 ≤ N) (hℓ : ℓ ≤ N) (hu : u + ℓ ≤ 2 * N) :
    ‖betaPowerSum m R d 0 u ℓ‖ ≤ (N : ℝ) + Real.exp 4 * R ^ 6 := by
  have hmax (k : ComplexSieveCube m) (_hk : (spectralDenominator m k : ℝ) < R ^ 2) :
      ‖powerSpectrumSum m d 0 u ℓ k‖ ≤ (N : ℝ) :=
    (powerSpectrumSum_norm_le_length m d 0 u ℓ k).trans (by exact_mod_cast hℓ)
  have hb := betaPowerSum_bound_of_approximation m hprime hcop hinj D hD hlarge R hR
    d N ℓ u 1 0 0 0 hd hN hℓ hu (by decide) hN (by norm_num)
    (by simp) (N : ℝ) (Nat.cast_nonneg N) hmax
  simpa only [Nat.cast_one, Real.one_rpow, mul_one, mul_zero, add_zero, one_mul] using hb

theorem bandLevel_six_le (D : ℕ) (hD : 0 < D) (N : ℕ) (hN : 1 ≤ N) :
    bandLevel D N ^ 6 ≤ (N : ℝ) := by
  have hDr : (1 : ℝ) ≤ D := by exact_mod_cast (show 1 ≤ D by omega)
  have hden : (0 : ℝ) < 1024 * (D : ℝ) := by positivity
  have he : bandLevelExponent D * 6 ≤ 1 := by
    unfold bandLevelExponent
    calc
      (1 / (1024 * (D : ℝ))) * 6 = 6 / (1024 * (D : ℝ)) := by ring
      _ ≤ 1 := (div_le_one hden).mpr (by linarith)
  calc
    _ = (N : ℝ) ^ (bandLevelExponent D * 6) := by
      rw [bandLevel, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg N)]
      norm_num
    _ ≤ (N : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) he
    _ = _ := Real.rpow_one _

theorem band_betaPowerSum_norm_le_total
    (D : ℕ) (hD : 0 < D) (d N ℓ u : ℕ)
    (hd : 1 ≤ d) (hN : 2 ≤ N) (hℓ : ℓ ≤ N) (hu : u + ℓ ≤ 2 * N) (α : ℝ) :
    ‖betaPowerSum (bandModulus (bandLower D) (bandLevel D N))
      (bandLevel D N) d α u ℓ‖ ≤ (1 + Real.exp 4) * (N : ℝ) := by
  let R := bandLevel D N
  let m := bandModulus (bandLower D) R
  have hR : 1 < R := Real.one_lt_rpow (by exact_mod_cast (show 1 < N by omega))
    (bandLevelExponent_pos D hD)
  have hm : ∀ i, 1 < m i := fun i => (bandModulus_prime (bandLower D) R i).one_lt
  have hlarge (i : primeBand (bandLower D) R) : 5 ^ (2 * D) ≤ m i := by
    have hi := (bandModulus_lower (bandLower D) R i).le
    unfold bandLower at hi
    exact_mod_cast hi
  have hzero := betaPowerSum_zero_norm_le m (bandModulus_prime (bandLower D) R)
    (bandModulus_pairwise_coprime (bandLower D) R) Subtype.val_injective
    D hD hlarge R hR d N ℓ u hd (by omega) hℓ hu
  have hmass : betaWindowMass m R u ℓ ≤ (N : ℝ) + Real.exp 4 * R ^ 6 := by
    rw [← betaPowerSum_zero_norm m hm R hR d u ℓ]
    exact hzero
  calc
    _ ≤ betaWindowMass m R u ℓ := betaPowerSum_norm_le_mass m hm R hR d α u ℓ
    _ ≤ (N : ℝ) + Real.exp 4 * R ^ 6 := hmass
    _ ≤ (1 + Real.exp 4) * (N : ℝ) := by
      have hle := mul_le_mul_of_nonneg_left (bandLevel_six_le D hD N (by omega))
        (Real.exp_pos 4).le
      change Real.exp 4 * R ^ 6 ≤ Real.exp 4 * (N : ℝ) at hle
      nlinarith

def weightedPowerRateConstant (d : ℕ) : ℝ :=
  1 + Real.exp 4 * (2 + shiftErrorConstant d)

theorem bandLevel_four_small_rate (D : ℕ) (hD : 0 < D) (N : ℕ) (hN : 1 ≤ N) :
    bandLevel D N ^ 4 * (N : ℝ) ^ (1 - 1 / (8 * (D : ℝ))) ≤
      (N : ℝ) ^ (1 - 1 / (16 * (D : ℝ))) := by
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hDr : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have he : bandLevelExponent D * 4 + (1 - 1 / (8 * (D : ℝ))) ≤
      1 - 1 / (16 * (D : ℝ)) := by
    unfold bandLevelExponent
    simp only [div_eq_mul_inv, mul_inv_rev]
    norm_num
    nlinarith [inv_nonneg.mpr hDr.le]
  calc
    _ = (N : ℝ) ^ (bandLevelExponent D * 4 + (1 - 1 / (8 * (D : ℝ)))) := by
      rw [bandLevel, ← Real.rpow_natCast, ← Real.rpow_mul hNp.le]
      norm_num only [Nat.cast_ofNat]
      rw [← Real.rpow_add hNp]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) he

theorem bandLevel_six_error_rate (D : ℕ) (hD : 0 < D) (N : ℕ) (hN : 1 ≤ N) :
    (N : ℝ) ^ (1 / 8 : ℝ) * bandLevel D N ^ 6 ≤
      (N : ℝ) ^ (1 - 1 / (16 * (D : ℝ))) := by
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hDr : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast (show 1 ≤ D by omega)
  have hi : (D : ℝ)⁻¹ ≤ 1 := by
    simpa only [one_div] using (div_le_one hDr).mpr hD1
  have he : (1 / 8 : ℝ) + bandLevelExponent D * 6 ≤
      1 - 1 / (16 * (D : ℝ)) := by
    unfold bandLevelExponent
    simp only [div_eq_mul_inv, mul_inv_rev]
    norm_num
    nlinarith
  calc
    _ = (N : ℝ) ^ ((1 / 8 : ℝ) + bandLevelExponent D * 6) := by
      rw [bandLevel, ← Real.rpow_natCast, ← Real.rpow_mul hNp.le]
      norm_num only [Nat.cast_ofNat]
      rw [← Real.rpow_add hNp]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) he

/-- A good leading phase yields the asserted weighted decay on every finite Nat window. -/
theorem band_betaPowerSum_good_phase
    (d D N ℓ u : ℕ) (α U : ℝ) (hd : 2 ≤ d)
    (hD : inverseExponent d ≤ D) (hN : 2 ≤ N) (hℓ : ℓ ≤ N)
    (hu : u + ℓ ≤ 2 * N) (hU : 2 ≤ U)
    (hminor : ∀ q : ℕ, ∀ a : ℤ, 1 ≤ q → (q : ℝ) ≤ U ^ D →
      U ^ D / (N : ℝ) ^ d < |(q : ℝ) * α - (a : ℝ)|) :
    ‖betaPowerSum (bandModulus (bandLower D) (bandLevel D N))
      (bandLevel D N) d α u ℓ‖ ≤
        weightedPowerRateConstant d * (N : ℝ) *
          (U ^ (-(1 : ℝ) / 2) + (N : ℝ) ^ (-1 / (16 * (D : ℝ)))) := by
  classical
  have hDpos : 0 < D := (inverseExponent_pos d).trans_le hD
  have hDr : (0 : ℝ) < D := Nat.cast_pos.mpr hDpos
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hUp : 0 < U := by linarith
  let R := bandLevel D N
  let m := bandModulus (bandLower D) R
  have hR : 1 < R := Real.one_lt_rpow (by exact_mod_cast (show 1 < N by omega))
    (bandLevelExponent_pos D hDpos)
  have hm : ∀ i, 1 < m i := fun i => (bandModulus_prime (bandLower D) R i).one_lt
  have hlargeMod (i : primeBand (bandLower D) R) : 5 ^ (2 * D) ≤ m i := by
    have hi := (bandModulus_lower (bandLower D) R i).le
    unfold bandLower at hi
    exact_mod_cast hi
  let Ω : Finset (ComplexSieveCube m) :=
    Finset.univ.filter (fun k => (spectralDenominator m k : ℝ) < R ^ 2)
  have hzero : (0 : ComplexSieveCube m) ∈ Ω := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    have hR2 : (1 : ℝ) < R ^ 2 := by nlinarith
    simpa [spectralDenominator, frequencySupport] using hR2
  obtain ⟨k₀, hk₀, hmax₀⟩ := Finset.exists_max_image Ω
    (fun k => ‖powerSpectrumSum m d α u ℓ k‖) ⟨0, hzero⟩
  let S := ‖powerSpectrumSum m d α u ℓ k₀‖
  have hS0 : 0 ≤ S := norm_nonneg _
  have hmax (k : ComplexSieveCube m) (hk : (spectralDenominator m k : ℝ) < R ^ 2) :
      ‖powerSpectrumSum m d α u ℓ k‖ ≤ S :=
    hmax₀ k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩)
  have hSbound : S ≤ (N : ℝ) / U := by
    have hpow : U ^ inverseExponent d ≤ U ^ D := pow_le_pow_right₀ (by linarith) hD
    have hminor' (q : ℕ) (a : ℤ) (hq1 : 1 ≤ q)
        (hqU : (q : ℝ) ≤ U ^ inverseExponent d) :
        U ^ inverseExponent d / (N : ℝ) ^ d < |(q : ℝ) * α - (a : ℝ)| :=
      lt_of_le_of_lt (div_le_div_of_nonneg_right hpow (by positivity))
        (hminor q a hq1 (hqU.trans hpow))
    have hs := minor_power_interval d hd α (sieveFrequency m k₀) (u : ℝ)
      N ℓ (by omega) hℓ U hU hminor'
    have hs' : S < (N : ℝ) / U := by
      simpa only [S, powerSpectrumSum, Nat.cast_add, add_comm] using hs
    exact hs'.le
  let E : ℝ := (N : ℝ) ^ (1 - 1 / (16 * (D : ℝ)))
  let C := weightedPowerRateConstant d
  have hK0 := shiftErrorConstant_nonneg d
  have hExp0 := (Real.exp_pos 4).le
  have hC1 : 1 ≤ C := by
    have hp : 0 ≤ Real.exp 4 * (2 + shiftErrorConstant d) :=
      mul_nonneg hExp0 (by linarith)
    dsimp [C, weightedPowerRateConstant]
    linarith
  have hCE : Real.exp 4 ≤ C := by
    have hp := mul_nonneg hExp0 hK0
    dsimp [C, weightedPowerRateConstant]
    nlinarith
  have hCA : (1 + shiftErrorConstant d) * Real.exp 4 ≤ C := by
    dsimp [C, weightedPowerRateConstant]
    nlinarith
  have hC0 : 0 ≤ C := by linarith
  have hdecay : E = (N : ℝ) * (N : ℝ) ^ (-1 / (16 * (D : ℝ))) := by
    dsimp [E]
    calc
      _ = (N : ℝ) ^ ((1 : ℝ) + (-1 / (16 * (D : ℝ)))) := by
        apply congrArg (fun z : ℝ => (N : ℝ) ^ z)
        ring
      _ = _ := by rw [Real.rpow_add hNp, Real.rpow_one]
  have hEU : 0 ≤ (N : ℝ) * U ^ (-(1 : ℝ) / 2) := by positivity
  have hEN : 0 ≤ (N : ℝ) * (N : ℝ) ^ (-1 / (16 * (D : ℝ))) := by positivity
  by_cases hsmall : S ≤ (N : ℝ) ^ (1 - 1 / (8 * (D : ℝ)))
  · have hraw : ‖betaPowerSum m R d α u ℓ‖ ≤ Real.exp 4 * R ^ 4 * S := by
      calc
        _ ≤ ∑ k ∈ Ω, |betaCoefficient m R k| * ‖powerSpectrumSum m d α u ℓ k‖ :=
          betaPowerSum_norm_le_spectral m hm R (by linarith) d α u ℓ
        _ ≤ ∑ k ∈ Ω, |betaCoefficient m R k| * S := by
          apply Finset.sum_le_sum
          intro k hk
          exact mul_le_mul_of_nonneg_left (hmax k (Finset.mem_filter.mp hk).2) (abs_nonneg _)
        _ = (∑ k ∈ Ω, |betaCoefficient m R k|) * S := (Finset.sum_mul Ω (fun k => |betaCoefficient m R k|) S).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (band_beta_spectral_mass (bandLower D) R hR) hS0
    have hsRate : R ^ 4 * S ≤ E :=
      (mul_le_mul_of_nonneg_left hsmall (by positivity)).trans
        (bandLevel_four_small_rate D hDpos N (by omega))
    calc
      _ ≤ Real.exp 4 * (R ^ 4 * S) := by simpa only [mul_assoc] using hraw
      _ ≤ Real.exp 4 * E := mul_le_mul_of_nonneg_left hsRate hExp0
      _ ≤ C * E := mul_le_mul_of_nonneg_right hCE (by dsimp [E]; positivity)
      _ = C * ((N : ℝ) * (N : ℝ) ^ (-1 / (16 * (D : ℝ)))) := by rw [hdecay]
      _ ≤ C * ((N : ℝ) * (U ^ (-(1 : ℝ) / 2) +
          (N : ℝ) ^ (-1 / (16 * (D : ℝ))))) :=
        mul_le_mul_of_nonneg_left
          (by nlinarith [hEU]) hC0
      _ = _ := by dsimp only [C]; ring
  · have hSlarge : (N : ℝ) ^ (1 - 1 / (8 * (D : ℝ))) < S := lt_of_not_ge hsmall
    have hSp : 0 < S := (Real.rpow_pos_of_pos hNp _).trans hSlarge
    let T := (N : ℝ) / S
    have hT : 2 ≤ T := by
      apply (le_div_iff₀ hSp).mpr
      have hsU := (le_div_iff₀ hUp).mp hSbound
      have hSU := mul_le_mul_of_nonneg_left hU hS0
      nlinarith
    have hTp : 0 < T := by linarith
    have hNt : (N : ℝ) / T = S := by
      dsimp [T]
      field_simp [hNp.ne', hSp.ne']
    have hlargeWindow : (N : ℝ) / T ≤
        ‖∑ n ∈ Finset.Icc 1 ℓ, KcNpc.eK
          (α * ((n : ℝ) + (u : ℝ)) ^ d + sieveFrequency m k₀ * ((n : ℝ) + (u : ℝ)))‖ := by
      have hh : (N : ℝ) / T ≤ S := hNt.le
      simpa only [S, powerSpectrumSum, Nat.cast_add, add_comm] using hh
    obtain ⟨q, a, hq1, hqT₀, happrox₀⟩ := inverse_power_interval d hd α
      (sieveFrequency m k₀) (u : ℝ) N ℓ (by omega) hℓ T hT hlargeWindow
    have hIpow : T ^ inverseExponent d ≤ T ^ D := pow_le_pow_right₀ (by linarith) hD
    have hqT : (q : ℝ) ≤ T ^ D := hqT₀.trans hIpow
    have happrox : |(q : ℝ) * α - (a : ℝ)| ≤ T ^ D / (N : ℝ) ^ d :=
      happrox₀.trans (div_le_div_of_nonneg_right hIpow (by positivity))
    have hTle : T ≤ (N : ℝ) ^ (1 / (8 * (D : ℝ))) := by
      apply (div_le_iff₀ hSp).mpr
      calc
        (N : ℝ) = (N : ℝ) ^ (1 / (8 * (D : ℝ))) *
            (N : ℝ) ^ (1 - 1 / (8 * (D : ℝ))) := by
          calc
            _ = (N : ℝ) ^ (1 : ℝ) := (Real.rpow_one (N : ℝ)).symm
            _ = (N : ℝ) ^ ((1 / (8 * (D : ℝ))) +
                (1 - 1 / (8 * (D : ℝ)))) :=
              congrArg (fun z : ℝ => (N : ℝ) ^ z) (by ring)
            _ = _ := Real.rpow_add hNp _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left hSlarge.le (by positivity)
    have hTpow : T ^ D ≤ (N : ℝ) ^ (1 / 8 : ℝ) := by
      calc
        _ ≤ ((N : ℝ) ^ (1 / (8 * (D : ℝ)))) ^ D :=
          pow_le_pow_left₀ hTp.le hTle D
        _ = (N : ℝ) ^ ((1 / (8 * (D : ℝ))) * (D : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hNp.le]
        _ = _ := by
          apply congrArg (fun z : ℝ => (N : ℝ) ^ z)
          field_simp [hDr.ne'] <;> ring
    have hqN : q ≤ N := by
      have hh := hqT.trans (hTpow.trans
        (Real.rpow_le_self_of_one_le hN1 (by norm_num : (1 / 8 : ℝ) ≤ 1)))
      exact_mod_cast hh
    have hraw := betaPowerSum_bound_of_approximation_le m
      (bandModulus_prime (bandLower D) R)
      (bandModulus_pairwise_coprime (bandLower D) R) Subtype.val_injective
      D hDpos hlargeMod R hR d N ℓ u q α (T ^ D) a (by omega) (by omega) hℓ hu
      (by omega) hqN (by positivity) hqT happrox S hS0 hmax
    have hqroot : (q : ℝ) ^ (1 / (2 * (D : ℝ))) ≤ Real.sqrt T := by
      calc
        _ ≤ (T ^ D) ^ (1 / (2 * (D : ℝ))) :=
          Real.rpow_le_rpow (Nat.cast_nonneg q) hqT (by positivity)
        _ = T ^ ((D : ℝ) * (1 / (2 * (D : ℝ)))) :=
          (Real.rpow_natCast_mul hTp.le D (1 / (2 * (D : ℝ)))).symm
        _ = T ^ (1 / 2 : ℝ) := by
          apply congrArg (fun z : ℝ => T ^ z)
          field_simp [hDr.ne'] <;> ring
        _ = _ := (Real.sqrt_eq_rpow T).symm
    have hres : S * (q : ℝ) ^ (1 / (2 * (D : ℝ))) ≤
        (N : ℝ) * U ^ (-(1 : ℝ) / 2) := by
      calc
        _ ≤ S * Real.sqrt T := mul_le_mul_of_nonneg_left hqroot hS0
        _ = Real.sqrt ((N : ℝ) * S) := by
          calc
            _ = Real.sqrt (S ^ 2) * Real.sqrt T := by rw [Real.sqrt_sq hS0]
            _ = Real.sqrt (S ^ 2 * T) := (Real.sqrt_mul (sq_nonneg S) T).symm
            _ = _ := by
              apply congrArg Real.sqrt
              dsimp [T]
              field_simp [hSp.ne'] <;> ring
        _ ≤ Real.sqrt ((N : ℝ) * ((N : ℝ) / U)) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hSbound hNp.le)
        _ = (N : ℝ) / Real.sqrt U := by
          rw [show (N : ℝ) * ((N : ℝ) / U) = (N : ℝ) ^ 2 / U by ring,
            Real.sqrt_div (sq_nonneg (N : ℝ)) U, Real.sqrt_sq hNp.le]
        _ = (N : ℝ) * U ^ (-((1 : ℝ) / 2)) := by
          rw [Real.sqrt_eq_rpow, div_eq_mul_inv, Real.rpow_neg hUp.le]
        _ = _ := congrArg (fun z : ℝ => (N : ℝ) * U ^ z) (by ring)
    have herr : (1 + shiftErrorConstant d) * T ^ D * Real.exp 4 * R ^ 6 ≤
        ((1 + shiftErrorConstant d) * Real.exp 4) * E := by
      have hp : 0 ≤ (1 + shiftErrorConstant d) * Real.exp 4 :=
        mul_nonneg (by linarith) hExp0
      calc
        _ = ((1 + shiftErrorConstant d) * Real.exp 4) * (T ^ D * R ^ 6) := by ring
        _ ≤ ((1 + shiftErrorConstant d) * Real.exp 4) *
            ((N : ℝ) ^ (1 / 8 : ℝ) * R ^ 6) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hTpow (by positivity)) hp
        _ ≤ _ := mul_le_mul_of_nonneg_left (bandLevel_six_error_rate D hDpos N (by omega)) hp
    calc
      _ ≤ S * (q : ℝ) ^ (1 / (2 * (D : ℝ))) +
          (1 + shiftErrorConstant d) * T ^ D * Real.exp 4 * R ^ 6 := hraw
      _ ≤ (N : ℝ) * U ^ (-(1 : ℝ) / 2) +
          ((1 + shiftErrorConstant d) * Real.exp 4) * E := add_le_add hres herr
      _ ≤ C * ((N : ℝ) * U ^ (-(1 : ℝ) / 2)) + C * E := by
        exact add_le_add (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hC1 hEU)
          (mul_le_mul_of_nonneg_right hCA (by dsimp [E]; positivity))
      _ = _ := by rw [hdecay]; dsimp only [C]; ring

end KcNpcShift
