import Conjectures.Cuts.Refuted0433ff96e50a765e89f3b86

open Finset Real MeasureTheory Filter Erdos859Verification
open scoped Topology

namespace Conjectures.Goldbach.Ford

def envelopeBound (K : ℝ) : Prop :=
  ∀ᶠ v : ℕ in atTop, ∀ k : ℕ, 0 < k → k ≤ 10 * v →
    fordUnitEnvelopeMoment k (v : ℝ) ≤
      K * (1 + ((k : ℝ) - v) ^ 2) /
        (((k : ℝ) + 1) * (1 + exp (log 2 * ((k : ℝ) - v))))

def SharpEnvelope : Prop := ∃ K : ℝ, 0 < K ∧ envelopeBound K

def SharpSupportMass : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop, ∀ (P : Finset ℕ) (d : ℝ),
    (∀ p ∈ P, p.Prime) → (∀ p ∈ P, p ≤ N) → 0 ≤ d →
    insertionWeightedSum P fordPrimeOdds (fun S ↦ volume.real (primeSubsetSumSupport S d)) ≤
      2 * d + K * (d + fordPrimeCoordinateConstant) *
        (log (N : ℝ)) ^ fordUpperExponent / (log (log (N : ℝ))) ^ (3 / 2 : ℝ)

private theorem mediumSum {K : ℝ} (hK : 0 < K) (h : envelopeBound K) :
    ∀ᶠ v : ℕ in atTop, ∀ (P : Finset ℕ) (N : ℕ) (d : ℝ),
      (∀ p ∈ P, p.Prime) → (∀ p ∈ P, p ≤ N) → 0 ≤ d →
      fordPrimeCumulativeOdds N ≤ log 2 * v →
      (∑ S ∈ P.powerset.filter (fun S ↦ 1 ≤ S.card ∧ S.card ≤ 10 * v),
        (∏ p ∈ S, fordPrimeOdds p) * volume.real (primeSubsetSumSupport S d)) ≤
        (500 * K) * (d + fordPrimeCoordinateConstant) *
          fordFactorialCoefficient v v := by
  filter_upwards [h,
    eventually_ge_atTop 10] with v hmoment hv10
  intro P N d hP hPN hd hM
  have hv : 0 < v := by omega
  have hvR : (0 : ℝ) < v := Nat.cast_pos.mpr hv
  have hDC : 0 ≤ d + fordPrimeCoordinateConstant := add_nonneg
     hd fordPrimeCoordinateConstant_pos.le
  have hlog : 0 ≤ log (2 : ℝ) := log_nonneg (by norm_num)
  have hcard (k : ℕ) (hk : k ∈ Icc 1 (10 * v)) :
      (∑ S ∈ P.powerset.filter (fun S ↦ S.card = k),
        (∏ p ∈ S, fordPrimeOdds p) * volume.real (primeSubsetSumSupport S d)) ≤
        (K * (d + fordPrimeCoordinateConstant)) *
          fordCardinalityProfile v k := by
    have hkpos : 0 < k := by have := (mem_Icc.mp hk).1; omega
    have hkhi := (mem_Icc.mp hk).2
    have hcoef : 0 ≤ (d + fordPrimeCoordinateConstant) *
        (2 * log 2 * v) ^ k / (k.factorial : ℝ) := by positivity
    calc
      _ ≤ ((d + fordPrimeCoordinateConstant) * (2 * log 2 * v) ^ k / (k.factorial : ℝ)) *
          fordUnitEnvelopeMoment k (v : ℝ) :=
        ford_prime_support_unit_integral hP hPN hd hvR hM
      _ ≤ ((d + fordPrimeCoordinateConstant) * (2 * log 2 * v) ^ k / (k.factorial : ℝ)) *
          (K * (1 + ((k : ℝ) - v) ^ 2) /
            (((k : ℝ) + 1) * (1 + exp (log 2 * ((k : ℝ) - v))))) :=
        mul_le_mul_of_nonneg_left (hmoment k hkpos hkhi) hcoef
      _ = _ := by
        unfold fordCardinalityProfile fordFactorialCoefficient
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        field_simp
  calc
    _ = ∑ k ∈ Icc 1 (10 * v), ∑ S ∈ P.powerset.filter (fun S ↦ S.card = k),
        (∏ p ∈ S, fordPrimeOdds p) * volume.real (primeSubsetSumSupport S d) := by
      simpa only [mem_Icc] using ford_powerset_sum_by_card P (Icc 1 (10 * v))
        (fun S ↦ (∏ p ∈ S, fordPrimeOdds p) * volume.real (primeSubsetSumSupport S d))
    _ ≤ ∑ k ∈ Icc 1 (10 * v),
        (K * (d + fordPrimeCoordinateConstant)) *
          fordCardinalityProfile v k := sum_le_sum fun k hk ↦ hcard k hk
    _ = (K * (d + fordPrimeCoordinateConstant)) *
        ∑ k ∈ Icc 1 (10 * v), fordCardinalityProfile v k := by rw [mul_sum]
    _ ≤ (K * (d + fordPrimeCoordinateConstant)) *
        (500 * fordFactorialCoefficient v v) :=
      mul_le_mul_of_nonneg_left (fordCardinalityProfile_sum_bound hv10 _) (by positivity)
    _ = _ := by ring

noncomputable def stirlingConstant : ℝ :=
  exp (fordUpperExponent * (fordCumulativeShiftConstant + log 2)) *
    (2 * log 2) ^ (3 / 2 : ℝ)

theorem stirlingConstant_pos : 0 < stirlingConstant := by
  unfold stirlingConstant
  have : 0 < log (2 : ℝ) := log_pos (by norm_num)
  positivity

private theorem scaleBound {N : ℕ} (hN : 2 ≤ N)
    (hlarge : 2 * (fordCumulativeShiftConstant + log 2) ≤ log (log (N : ℝ))) :
    fordFactorialCoefficient (fordPrimeCubeScale N) (fordPrimeCubeScale N) ≤
      stirlingConstant * (log (N : ℝ)) ^ fordUpperExponent /
        (log (log (N : ℝ))) ^ (3 / 2 : ℝ) := by
  let v := fordPrimeCubeScale N
  let C := fordCumulativeShiftConstant + log 2
  have hl : 0 < log (2 : ℝ) := log_pos (by norm_num)
  have hC : 0 < C := add_pos fordCumulativeShiftConstant_pos hl
  have hL : 0 < log (log (N : ℝ)) := by linarith
  have hlogN : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (by omega : 1 < N))
  have hv := fordPrimeCubeScale_pos hN
  have hvr : (0 : ℝ) < v := by exact_mod_cast hv
  have hshift := abs_le.mp (fordPrimeCubeScale_loglog hN)
  have hlow : log (log (N : ℝ)) / (2 * log 2) ≤ (v : ℝ) := by
    apply (div_le_iff₀ (by positivity : 0 < 2 * log (2 : ℝ))).mpr
    change log (log (N : ℝ)) ≤ (v : ℝ) * (2 * log 2)
    dsimp only [v]
    linarith
  have hexp : exp (fordCriticalRate * (v : ℝ)) ≤
      exp (fordUpperExponent * C) * (log (N : ℝ)) ^ fordUpperExponent := by
    rw [rpow_def_of_pos hlogN, ← exp_add]
    apply exp_le_exp.mpr
    have hm := mul_le_mul_of_nonneg_left hshift.2 fordUpperExponent_pos.le
    have hid : fordUpperExponent * (log 2 * (v : ℝ)) = fordCriticalRate * v := by
      unfold fordUpperExponent
      field_simp
    dsimp only [v, C] at *
    nlinarith
  have hpow := rpow_le_rpow (by positivity : 0 ≤ log (log (N : ℝ)) / (2 * log 2)) hlow
    (by norm_num : (0 : ℝ) ≤ 3 / 2)
  calc
    _ ≤ exp (fordCriticalRate * v) / (v : ℝ) ^ (3 / 2 : ℝ) :=
      fordFactorialCoefficient_stirling hv
    _ ≤ (exp (fordUpperExponent * C) * (log (N : ℝ)) ^ fordUpperExponent) /
        (log (log (N : ℝ)) / (2 * log 2)) ^ (3 / 2 : ℝ) :=
      div_le_div₀ (by positivity) hexp (by positivity) hpow
    _ = _ := by
      rw [div_rpow hL.le (by positivity)]
      unfold stirlingConstant
      dsimp only [C]
      rw [div_div_eq_mul_div]
      ring

private theorem sumByScale {K : ℝ} (hK : 0 < K) (h : envelopeBound K) :
    ∀ᶠ v : ℕ in atTop, ∀ (P : Finset ℕ) (N : ℕ) (d : ℝ),
      (∀ p ∈ P, p.Prime) → (∀ p ∈ P, p ≤ N) → 0 ≤ d →
      fordPrimeCumulativeOdds N ≤ log 2 * v →
      insertionWeightedSum P fordPrimeOdds (fun S ↦ volume.real (primeSubsetSumSupport S d)) ≤
        2 * d + (500 * K) * (d + fordPrimeCoordinateConstant) *
          fordFactorialCoefficient v v := by
  filter_upwards [mediumSum hK h] with v hv
  intro P N d hP hPN hd hM
  have hzero := ford_prime_support_cardinality_zero P hd
  have hmedium := hv P N d hP hPN hd hM
  have hhigh := ford_prime_support_high_cardinality hP hPN hd hM
  have hsplit : insertionWeightedSum P fordPrimeOdds (fun S ↦ volume.real (primeSubsetSumSupport S d)) =
      (∑ S ∈ P.powerset.filter (fun S ↦ S.card = 0),
        (∏ p ∈ S, fordPrimeOdds p) * volume.real (primeSubsetSumSupport S d)) +
      (∑ S ∈ P.powerset.filter (fun S ↦ 1 ≤ S.card ∧ S.card ≤ 10 * v),
        (∏ p ∈ S, fordPrimeOdds p) * volume.real (primeSubsetSumSupport S d)) +
      (∑ S ∈ P.powerset.filter (fun S ↦ 10 * v < S.card),
        (∏ p ∈ S, fordPrimeOdds p) * volume.real (primeSubsetSumSupport S d)) := by
    unfold insertionWeightedSum
    rw [sum_filter, sum_filter, sum_filter, ← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro S _
    by_cases hz : S.card = 0
    · simp [hz]
    · have hpos : 1 ≤ S.card := by omega
      by_cases hm : S.card ≤ 10 * v
      · simp [hz, hpos, hm, not_lt.mpr hm]
      · simp [hz, hpos, hm, lt_of_not_ge hm]
  rw [hsplit]
  linarith

theorem sharpSupportMass_of_envelope : SharpEnvelope → SharpSupportMass := by
  rintro ⟨K, hK, h⟩
  refine ⟨(500 * K) * stirlingConstant, mul_pos (by positivity) stirlingConstant_pos, ?_⟩
  have hloglog : Tendsto (fun N : ℕ ↦ log (log (N : ℝ))) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [fordPrimeCubeScale_tendsto_atTop.eventually (sumByScale hK h),
    eventually_ge_atTop 2,
    hloglog.eventually_ge_atTop (2 * (fordCumulativeShiftConstant + log 2))] with N hscale hN hlarge
  intro P d hP hPN hd
  have hsum := hscale P N d hP hPN hd (fordPrimeCubeScale_covers N)
  have hcrit := scaleBound hN hlarge
  have hcoef : 0 ≤ (500 * K) * (d + fordPrimeCoordinateConstant) := by
    have := fordPrimeCoordinateConstant_pos
    positivity
  have hm := mul_le_mul_of_nonneg_left hcrit hcoef
  apply hsum.trans
  convert add_le_add_left hm (2 * d) using 1 <;> ring

end Conjectures.Goldbach.Ford
