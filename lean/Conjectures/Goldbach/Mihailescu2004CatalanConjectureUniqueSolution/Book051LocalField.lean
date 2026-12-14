import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book048LubinTate
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book049LocalField

-- ValuedFieldTheory.LocalField.Analytic.LogExpSeries.SeriesTerms
section
open Filter
open Polynomial
open scoped Topology
open scoped PowerSeries.WithPiTopology
noncomputable section

noncomputable local instance instanceSeriesTerms1PropDecidable :
    (a : Prop) → Decidable a := @Classical.propDecidable


universe u

open ValuationTheory.DiscreteValuationField
open LocalFieldTheory.DiscreteValuationField

namespace LocalFieldTheory.DiscreteValuationField
namespace MultiplicativeIntegerValuation

variable {K : Type u} [Field K]

noncomputable def logSeriesTerm
    (x : Kˣ) (hnK : ∀ n : ℕ, (((n + 1 : ℕ) : K) ≠ 0)) (n : ℕ) : K :=
  ((x ^ (n + 1) /
    Units.mk0 (((n + 1 : ℕ) : K)) (hnK n) : Kˣ) : K)

@[simp] theorem logSeriesTerm_zero
    (x : Kˣ) (hnK : ∀ n : ℕ, (((n + 1 : ℕ) : K) ≠ 0)) :
    logSeriesTerm x hnK 0 = (x : K) := by
  simp [logSeriesTerm]

noncomputable def signedLogSeriesTerm
    (x : Kˣ) (hnK : ∀ n : ℕ, (((n + 1 : ℕ) : K) ≠ 0)) (n : ℕ) : K :=
  (-1 : K) ^ n * logSeriesTerm x hnK n

@[simp] theorem signedLogSeriesTerm_zero
    (x : Kˣ) (hnK : ∀ n : ℕ, (((n + 1 : ℕ) : K) ≠ 0)) :
    signedLogSeriesTerm x hnK 0 = (x : K) := by
  simp [signedLogSeriesTerm]

noncomputable def logOnePlusPartialSum
    (x : Kˣ) (hnK : ∀ n : ℕ, (((n + 1 : ℕ) : K) ≠ 0)) (N : ℕ) : K :=
  ∑ n ∈ Finset.range N, signedLogSeriesTerm x hnK n

@[simp] theorem logOnePlusPartialSum_zero
    (x : Kˣ) (hnK : ∀ n : ℕ, (((n + 1 : ℕ) : K) ≠ 0)) :
    logOnePlusPartialSum x hnK 0 = 0 := by
  simp [logOnePlusPartialSum]

@[simp] theorem logOnePlusPartialSum_one
    (x : Kˣ) (hnK : ∀ n : ℕ, (((n + 1 : ℕ) : K) ≠ 0)) :
    logOnePlusPartialSum x hnK 1 = (x : K) := by
  simp [logOnePlusPartialSum]

noncomputable def logOnePlusSeriesOfWithZeroValuation
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    (x : Kˣ) (hnK : ∀ n : ℕ, (((n + 1 : ℕ) : K) ≠ 0)) : K := by
  letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  exact ∑' n : ℕ, signedLogSeriesTerm x hnK n

noncomputable def logSeriesTermField
    (x : K) (hnK : ∀ n : ℕ, (((n + 1 : ℕ) : K) ≠ 0)) (n : ℕ) : K :=
  x ^ (n + 1) /
    ((Units.mk0 (((n + 1 : ℕ) : K)) (hnK n) : Kˣ) : K)

@[simp] theorem logSeriesTermField_zero
    (x : K) (hnK : ∀ n : ℕ, (((n + 1 : ℕ) : K) ≠ 0)) :
    logSeriesTermField x hnK 0 = x := by
  simp [logSeriesTermField]

noncomputable def signedLogSeriesTermField
    (x : K) (hnK : ∀ n : ℕ, (((n + 1 : ℕ) : K) ≠ 0)) (n : ℕ) : K :=
  (-1 : K) ^ n * logSeriesTermField x hnK n

@[simp] theorem signedLogSeriesTermField_zero
    (x : K) (hnK : ∀ n : ℕ, (((n + 1 : ℕ) : K) ≠ 0)) :
    signedLogSeriesTermField x hnK 0 = x := by
  simp [signedLogSeriesTermField]

theorem powerSeries_log_coeff_mul_pow_eq_signedLogSeriesTermField
    [Algebra ℚ K] (x : K)
    (hnK : ∀ n : ℕ, (((n + 1 : ℕ) : K) ≠ 0)) (n : ℕ) :
    PowerSeries.coeff (n + 1) (PowerSeries.log K) *
        x ^ (n + 1) =
      signedLogSeriesTermField x hnK n := by
  have hcoeff :
      algebraMap ℚ K (((-1 : ℚ) ^ n) / (((n + 1 : ℕ) : ℚ))) =
        (-1 : K) ^ n / (((n + 1 : ℕ) : K)) := by
    rw [map_div₀, map_pow, map_neg]
    rw [(algebraMap ℚ K).map_one]
    congr 1
    exact map_natCast (algebraMap ℚ K) (n + 1)
  have hsign : (-1 : ℚ) ^ (n + 1 + 1) = (-1 : ℚ) ^ n := by
    rw [show n + 1 + 1 = n + 2 by omega, pow_add]
    norm_num
  rw [PowerSeries.coeff_log, ite_eq_right (Nat.succ_ne_zero n), hsign, hcoeff]
  simp [signedLogSeriesTermField, logSeriesTermField, div_eq_mul_inv,
    mul_assoc, mul_left_comm, mul_comm]

noncomputable def logOnePlusPartialSumField
    (x : K) (hnK : ∀ n : ℕ, (((n + 1 : ℕ) : K) ≠ 0)) (N : ℕ) : K :=
  ∑ n ∈ Finset.range N, signedLogSeriesTermField x hnK n

@[simp] theorem logOnePlusPartialSumField_zero
    (x : K) (hnK : ∀ n : ℕ, (((n + 1 : ℕ) : K) ≠ 0)) :
    logOnePlusPartialSumField x hnK 0 = 0 := by
  simp [logOnePlusPartialSumField]

@[simp] theorem logOnePlusPartialSumField_one
    (x : K) (hnK : ∀ n : ℕ, (((n + 1 : ℕ) : K) ≠ 0)) :
    logOnePlusPartialSumField x hnK 1 = x := by
  simp [logOnePlusPartialSumField]

theorem powerSeries_log_partial_eval_eq_logOnePlusPartialSumField
    [Algebra ℚ K] (x : K)
    (hnK : ∀ n : ℕ, (((n + 1 : ℕ) : K) ≠ 0)) (N : ℕ) :
    (∑ n ∈ Finset.range N,
        PowerSeries.coeff (n + 1) (PowerSeries.log K) *
          x ^ (n + 1)) =
      logOnePlusPartialSumField x hnK N := by
  rw [logOnePlusPartialSumField]
  exact Finset.sum_congr rfl fun n _ =>
    powerSeries_log_coeff_mul_pow_eq_signedLogSeriesTermField
      (K := K) x hnK n

noncomputable def logOnePlusSeriesFieldOfWithZeroValuation
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    (x : K) (hnK : ∀ n : ℕ, (((n + 1 : ℕ) : K) ≠ 0)) : K := by
  letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  exact ∑' n : ℕ, signedLogSeriesTermField x hnK n

noncomputable def expSeriesTerm
    (x : Kˣ) (hnK : ∀ n : ℕ, (((n.factorial : ℕ) : K) ≠ 0))
    (n : ℕ) : K :=
  ((x ^ n /
    Units.mk0 (((n.factorial : ℕ) : K)) (hnK n) : Kˣ) : K)

@[simp] theorem expSeriesTerm_zero
    (x : Kˣ) (hnK : ∀ n : ℕ, (((n.factorial : ℕ) : K) ≠ 0)) :
    expSeriesTerm x hnK 0 = 1 := by
  simp [expSeriesTerm]

noncomputable def expSeriesPartialSum
    (x : Kˣ) (hnK : ∀ n : ℕ, (((n.factorial : ℕ) : K) ≠ 0))
    (N : ℕ) : K :=
  ∑ n ∈ Finset.range N, expSeriesTerm x hnK n

@[simp] theorem expSeriesPartialSum_zero
    (x : Kˣ) (hnK : ∀ n : ℕ, (((n.factorial : ℕ) : K) ≠ 0)) :
    expSeriesPartialSum x hnK 0 = 0 := by
  simp [expSeriesPartialSum]

@[simp] theorem expSeriesPartialSum_one
    (x : Kˣ) (hnK : ∀ n : ℕ, (((n.factorial : ℕ) : K) ≠ 0)) :
    expSeriesPartialSum x hnK 1 = 1 := by
  simp [expSeriesPartialSum]

noncomputable def expSeriesOfWithZeroValuation
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    (x : Kˣ) (hnK : ∀ n : ℕ, (((n.factorial : ℕ) : K) ≠ 0)) : K := by
  letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  exact ∑' n : ℕ, expSeriesTerm x hnK n

noncomputable def expSeriesTermField
    (x : K) (hnK : ∀ n : ℕ, (((n.factorial : ℕ) : K) ≠ 0))
    (n : ℕ) : K :=
  x ^ n / ((Units.mk0 (((n.factorial : ℕ) : K)) (hnK n) : Kˣ) : K)

@[simp] theorem expSeriesTermField_zero
    (x : K) (hnK : ∀ n : ℕ, (((n.factorial : ℕ) : K) ≠ 0)) :
    expSeriesTermField x hnK 0 = 1 := by
  simp [expSeriesTermField]

theorem formalExpPowerSeries_coeff_mul_pow_eq_expSeriesTermField
    [Algebra ℚ K] (x : K)
    (hnK : ∀ n : ℕ, (((n.factorial : ℕ) : K) ≠ 0)) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.exp K) * x ^ n =
      expSeriesTermField x hnK n := by
  rw [PowerSeries.coeff_exp]
  simp [expSeriesTermField, div_eq_mul_inv, mul_comm]

noncomputable def expSeriesPartialSumField
    (x : K) (hnK : ∀ n : ℕ, (((n.factorial : ℕ) : K) ≠ 0))
    (N : ℕ) : K :=
  ∑ n ∈ Finset.range N, expSeriesTermField x hnK n

@[simp] theorem expSeriesPartialSumField_zero
    (x : K) (hnK : ∀ n : ℕ, (((n.factorial : ℕ) : K) ≠ 0)) :
    expSeriesPartialSumField x hnK 0 = 0 := by
  simp [expSeriesPartialSumField]

@[simp] theorem expSeriesPartialSumField_one
    (x : K) (hnK : ∀ n : ℕ, (((n.factorial : ℕ) : K) ≠ 0)) :
    expSeriesPartialSumField x hnK 1 = 1 := by
  simp [expSeriesPartialSumField]

theorem formalExpPowerSeries_partial_eval_eq_expSeriesPartialSumField
    [Algebra ℚ K] (x : K)
    (hnK : ∀ n : ℕ, (((n.factorial : ℕ) : K) ≠ 0)) (N : ℕ) :
    (∑ n ∈ Finset.range N,
        PowerSeries.coeff n (PowerSeries.exp K) * x ^ n) =
      expSeriesPartialSumField x hnK N := by
  rw [expSeriesPartialSumField]
  exact Finset.sum_congr rfl fun n _ =>
    formalExpPowerSeries_coeff_mul_pow_eq_expSeriesTermField
      (K := K) x hnK n

theorem expSeriesTermField_add_eq_sum_antidiagonal
    [Algebra ℚ K] (x y : K)
    (hnK : ∀ n : ℕ, (((n.factorial : ℕ) : K) ≠ 0)) (n : ℕ) :
    expSeriesTermField (x + y) hnK n =
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
        expSeriesTermField x hnK ij.1 *
          expSeriesTermField y hnK ij.2 := by
  symm
  calc
    (∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
        expSeriesTermField x hnK ij.1 *
          expSeriesTermField y hnK ij.2) =
        ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
          (PowerSeries.coeff ij.1 (PowerSeries.exp K) * x ^ ij.1) *
            (PowerSeries.coeff ij.2 (PowerSeries.exp K) * y ^ ij.2) := by
      exact Finset.sum_congr rfl fun ij _ => by
        rw [formalExpPowerSeries_coeff_mul_pow_eq_expSeriesTermField
          (K := K) x hnK ij.1,
          formalExpPowerSeries_coeff_mul_pow_eq_expSeriesTermField
          (K := K) y hnK ij.2]
    _ = ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
          PowerSeries.coeff ij.1
              (PowerSeries.rescale x (PowerSeries.exp K)) *
            PowerSeries.coeff ij.2
              (PowerSeries.rescale y (PowerSeries.exp K)) := by
      exact Finset.sum_congr rfl fun ij _ => by
        simp [mul_assoc, mul_left_comm, mul_comm]
    _ = PowerSeries.coeff n
          (PowerSeries.rescale x (PowerSeries.exp K) *
            PowerSeries.rescale y (PowerSeries.exp K)) := by
      rw [PowerSeries.coeff_mul]
    _ = PowerSeries.coeff n
          (PowerSeries.rescale (x + y) (PowerSeries.exp K)) := by
      rw [PowerSeries.exp_mul_exp_eq_exp_add]
    _ = PowerSeries.coeff n (PowerSeries.exp K) * (x + y) ^ n := by
      simp [mul_comm]
    _ = expSeriesTermField (x + y) hnK n :=
      formalExpPowerSeries_coeff_mul_pow_eq_expSeriesTermField
        (K := K) (x + y) hnK n

theorem expSeriesTermField_add_eq_sum_range_succ
    [Algebra ℚ K] (x y : K)
    (hnK : ∀ n : ℕ, (((n.factorial : ℕ) : K) ≠ 0)) (n : ℕ) :
    expSeriesTermField (x + y) hnK n =
      ∑ i ∈ Finset.range n.succ,
        expSeriesTermField x hnK i *
          expSeriesTermField y hnK (n - i) := by
  rw [expSeriesTermField_add_eq_sum_antidiagonal]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => expSeriesTermField x hnK i * expSeriesTermField y hnK j) n

theorem expSeriesPartialSumField_add_eq_sum_range_antidiagonal
    [Algebra ℚ K] (x y : K)
    (hnK : ∀ n : ℕ, (((n.factorial : ℕ) : K) ≠ 0)) (N : ℕ) :
    expSeriesPartialSumField (x + y) hnK N =
      ∑ n ∈ Finset.range N,
        ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
          expSeriesTermField x hnK ij.1 *
            expSeriesTermField y hnK ij.2 := by
  rw [expSeriesPartialSumField]
  exact Finset.sum_congr rfl fun n _ =>
    expSeriesTermField_add_eq_sum_antidiagonal
      (K := K) x y hnK n

theorem expSeriesPartialSumField_add_eq_sum_range_range_succ
    [Algebra ℚ K] (x y : K)
    (hnK : ∀ n : ℕ, (((n.factorial : ℕ) : K) ≠ 0)) (N : ℕ) :
    expSeriesPartialSumField (x + y) hnK N =
      ∑ n ∈ Finset.range N,
        ∑ i ∈ Finset.range n.succ,
          expSeriesTermField x hnK i *
            expSeriesTermField y hnK (n - i) := by
  rw [expSeriesPartialSumField]
  exact Finset.sum_congr rfl fun n _ =>
    expSeriesTermField_add_eq_sum_range_succ
      (K := K) x y hnK n

theorem expSeriesPartialSumField_mul_eq_sum_range_range
    (x y : K) (hnK : ∀ n : ℕ, (((n.factorial : ℕ) : K) ≠ 0))
    (M N : ℕ) :
    expSeriesPartialSumField x hnK M *
        expSeriesPartialSumField y hnK N =
      ∑ i ∈ Finset.range M,
        ∑ j ∈ Finset.range N,
          expSeriesTermField x hnK i * expSeriesTermField y hnK j := by
  rw [expSeriesPartialSumField, expSeriesPartialSumField]
  exact Finset.sum_mul_sum _ _ _ _

noncomputable def expSeriesFieldOfWithZeroValuation
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    (x : K) (hnK : ∀ n : ℕ, (((n.factorial : ℕ) : K) ≠ 0)) : K := by
  letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  exact ∑' n : ℕ, expSeriesTermField x hnK n

theorem logSeriesTermField_eq_logSeriesTerm_mk0
    {x : K} (hx : x ≠ 0)
    (hnK : ∀ n : ℕ, (((n + 1 : ℕ) : K) ≠ 0)) (n : ℕ) :
    logSeriesTermField x hnK n =
      logSeriesTerm (Units.mk0 x hx) hnK n := by
  simp [logSeriesTermField, logSeriesTerm]

theorem signedLogSeriesTermField_eq_signedLogSeriesTerm_mk0
    {x : K} (hx : x ≠ 0)
    (hnK : ∀ n : ℕ, (((n + 1 : ℕ) : K) ≠ 0)) (n : ℕ) :
    signedLogSeriesTermField x hnK n =
      signedLogSeriesTerm (Units.mk0 x hx) hnK n := by
  simp [signedLogSeriesTermField, signedLogSeriesTerm,
    logSeriesTermField_eq_logSeriesTerm_mk0 hx hnK n]

theorem logOnePlusSeriesField_eq_logOnePlusSeries_mk0
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {x : K} (hx : x ≠ 0)
    (hnK : ∀ n : ℕ, (((n + 1 : ℕ) : K) ≠ 0)) :
    logOnePlusSeriesFieldOfWithZeroValuation v x hnK =
      logOnePlusSeriesOfWithZeroValuation v (Units.mk0 x hx) hnK := by
  let : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  simp [logOnePlusSeriesFieldOfWithZeroValuation,
    logOnePlusSeriesOfWithZeroValuation]
  apply tsum_congr
  intro n
  exact signedLogSeriesTermField_eq_signedLogSeriesTerm_mk0 hx hnK n

theorem expSeriesTermField_eq_expSeriesTerm_mk0
    {x : K} (hx : x ≠ 0)
    (hnK : ∀ n : ℕ, (((n.factorial : ℕ) : K) ≠ 0)) (n : ℕ) :
    expSeriesTermField x hnK n =
      expSeriesTerm (Units.mk0 x hx) hnK n := by
  simp [expSeriesTermField, expSeriesTerm]

theorem expSeriesField_eq_expSeries_mk0
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {x : K} (hx : x ≠ 0)
    (hnK : ∀ n : ℕ, (((n.factorial : ℕ) : K) ≠ 0)) :
    expSeriesFieldOfWithZeroValuation v x hnK =
      expSeriesOfWithZeroValuation v (Units.mk0 x hx) hnK := by
  let : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  simp [expSeriesFieldOfWithZeroValuation, expSeriesOfWithZeroValuation]
  apply tsum_congr
  intro n
  exact expSeriesTermField_eq_expSeriesTerm_mk0 hx hnK n

theorem nonarchimedeanRing_ofWithZeroValuation
    (v : Valuation K (WithZero (Multiplicative ℤ))) :
    letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
    NonarchimedeanRing K := by
  let : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  simpa [Valued.mk'] using v.subgroups_basis.nonarchimedean

theorem isTopologicallyNilpotent_ofWithZeroValuation_lt_one
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {x : K} (hx : v x < (1 : WithZero (Multiplicative ℤ))) :
    letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
    IsTopologicallyNilpotent x := by
  let : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  exact Valued.tendsto_zero_pow_of_v_lt_one hx

theorem ofWithZeroValuation_val_mk0_pos_of_lt_one
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {x : K} (hx : x ≠ 0)
    (hvx : v x < (1 : WithZero (Multiplicative ℤ))) :
    0 < (ofWithZeroValuation v).val (Units.mk0 x hx) := by
  have hxv_ne : v x ≠ 0 := (Valuation.ne_zero_iff v).2 hx
  have hlogneg : WithZero.log (v x) < (0 : ℤ) := by
    have hloglt :
        WithZero.log (v x) <
          WithZero.log (1 : WithZero (Multiplicative ℤ)) := by
      rw [WithZero.log_lt_log hxv_ne one_ne_zero]
      exact hvx
    simpa using hloglt
  rw [ofWithZeroValuation_val]
  simpa using (neg_pos.mpr hlogneg)

theorem ofWithZeroValuation_val_mk0_one_lt_of_lt_exp_neg_one
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {x : K} (hx : x ≠ 0)
    (hvx : v x < WithZero.exp (-1 : ℤ)) :
    1 < ((ofWithZeroValuation v).val (Units.mk0 x hx) : ℝ) := by
  have hxv_ne : v x ≠ 0 := (Valuation.ne_zero_iff v).2 hx
  have hloglt : WithZero.log (v x) < (-1 : ℤ) := by
    simpa using
      ((WithZero.log_lt_log hxv_ne
        (WithZero.exp_ne_zero (a := (-1 : ℤ)))).2 hvx)
  have hint : (1 : ℤ) < -WithZero.log (v x) := by
    linarith
  have hreal : (1 : ℝ) < ((-WithZero.log (v x) : ℤ) : ℝ) := by
    exact_mod_cast hint
  simpa [ofWithZeroValuation_val] using hreal

theorem valuation_lt_one_of_ofWithZeroValuation_val_pos
    (v : Valuation K (WithZero (Multiplicative ℤ))) (x : Kˣ)
    (hpos : 0 < (ofWithZeroValuation v).val x) :
    v (x : K) < (1 : WithZero (Multiplicative ℤ)) := by
  have hxv_ne : v (x : K) ≠ 0 :=
    (Valuation.ne_zero_iff v).2 x.ne_zero
  have hlogneg : WithZero.log (v (x : K)) < (0 : ℤ) := by
    rw [ofWithZeroValuation_val] at hpos
    linarith
  rw [← WithZero.log_lt_log hxv_ne one_ne_zero]
  simpa using hlogneg

theorem valuation_lt_of_ofWithZeroValuation_val_lt
    (v : Valuation K (WithZero (Multiplicative ℤ))) {x y : Kˣ}
    (hxy : (ofWithZeroValuation v).val x <
      (ofWithZeroValuation v).val y) :
    v (y : K) < v (x : K) := by
  have hxv_ne : v (x : K) ≠ 0 :=
    (Valuation.ne_zero_iff v).2 x.ne_zero
  have hyv_ne : v (y : K) ≠ 0 :=
    (Valuation.ne_zero_iff v).2 y.ne_zero
  have hlog : WithZero.log (v (y : K)) < WithZero.log (v (x : K)) := by
    rw [ofWithZeroValuation_val, ofWithZeroValuation_val] at hxy
    linarith
  rw [← WithZero.log_lt_log hyv_ne hxv_ne]
  exact hlog

theorem ofWithZeroValuation_val_lt_of_valuation_lt
    (v : Valuation K (WithZero (Multiplicative ℤ))) {x y : Kˣ}
    (hyx : v (y : K) < v (x : K)) :
    (ofWithZeroValuation v).val x <
      (ofWithZeroValuation v).val y := by
  have hxv_ne : v (x : K) ≠ 0 :=
    (Valuation.ne_zero_iff v).2 x.ne_zero
  have hyv_ne : v (y : K) ≠ 0 :=
    (Valuation.ne_zero_iff v).2 y.ne_zero
  have hlog : WithZero.log (v (y : K)) < WithZero.log (v (x : K)) :=
    (WithZero.log_lt_log hyv_ne hxv_ne).2 hyx
  rw [ofWithZeroValuation_val, ofWithZeroValuation_val]
  linarith

theorem ofWithZeroValuation_val_eq_of_valuation_eq
    (v : Valuation K (WithZero (Multiplicative ℤ))) {x y : Kˣ}
    (hxy : v (x : K) = v (y : K)) :
    (ofWithZeroValuation v).val x = (ofWithZeroValuation v).val y := by
  simp [ofWithZeroValuation_val, hxy]

theorem ofWithZeroValuation_val_add_ge_min
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x + y ≠ 0) :
    min ((ofWithZeroValuation v).val (Units.mk0 x hx))
        ((ofWithZeroValuation v).val (Units.mk0 y hy)) ≤
      (ofWithZeroValuation v).val (Units.mk0 (x + y) hxy) := by
  have hsum : v (x + y) ≤ max (v x) (v y) :=
    map_add_le_max v x y
  by_cases hxyv : v x ≤ v y
  · have hsum_y : v (x + y) ≤ v y := by
      simpa [max_eq_right hxyv] using hsum
    have hsum_ne : v (x + y) ≠ 0 :=
      (Valuation.ne_zero_iff v).2 hxy
    have hy_ne : v y ≠ 0 :=
      (Valuation.ne_zero_iff v).2 hy
    have hlog :
        WithZero.log (v (x + y)) ≤ WithZero.log (v y) :=
      (WithZero.log_le_log hsum_ne hy_ne).2 hsum_y
    have hy_le_sum :
        (ofWithZeroValuation v).val (Units.mk0 y hy) ≤
          (ofWithZeroValuation v).val (Units.mk0 (x + y) hxy) := by
      simp [ofWithZeroValuation_val]
      linarith
    exact le_trans (min_le_right _ _) hy_le_sum
  · have hyxv : v y ≤ v x := le_of_not_ge hxyv
    have hsum_x : v (x + y) ≤ v x := by
      simpa [max_eq_left hyxv] using hsum
    have hsum_ne : v (x + y) ≠ 0 :=
      (Valuation.ne_zero_iff v).2 hxy
    have hx_ne : v x ≠ 0 :=
      (Valuation.ne_zero_iff v).2 hx
    have hlog :
        WithZero.log (v (x + y)) ≤ WithZero.log (v x) :=
      (WithZero.log_le_log hsum_ne hx_ne).2 hsum_x
    have hx_le_sum :
        (ofWithZeroValuation v).val (Units.mk0 x hx) ≤
          (ofWithZeroValuation v).val (Units.mk0 (x + y) hxy) := by
      simp [ofWithZeroValuation_val]
      linarith
    exact le_trans (min_le_left _ _) hx_le_sum

theorem valuation_limit_lt_of_tendsto_of_eventually_lt
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {γ : WithZero (Multiplicative ℤ)} (hγ : γ ≠ 0)
    {u : ℕ → K} {z : K}
    (hu :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      Tendsto u atTop (𝓝 z))
    (hsmall : ∀ᶠ n : ℕ in atTop, v (u n) < γ) :
    v z < γ := by
  let : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  by_contra hznot
  have hzle : γ ≤ v z := le_of_not_gt hznot
  have hvz0 : v z ≠ 0 := by
    intro hvz
    apply hγ
    apply le_antisymm
    · simpa [hvz] using hzle
    · exact zero_le
  have hdiff :
      Tendsto (fun n : ℕ => z - u n) atTop (𝓝 (0 : K)) := by
    have hz : Tendsto (fun _ : ℕ => z) atTop (𝓝 z) := tendsto_const_nhds
    simpa using hz.sub hu
  have hball : {w : K | v w < v z} ∈ 𝓝 (0 : K) := by
    rw [Valued.mem_nhds_zero]
    refine ⟨Units.mk0 (v.restrict z) (by simpa using hvz0), ?_⟩
    intro w hw
    change v.restrict w < v.restrict z at hw
    exact v.restrict_lt_iff.mp hw
  have hdiff_small : ∀ᶠ n : ℕ in atTop, v (z - u n) < v z :=
    hdiff.eventually hball
  have hcontra : ∀ᶠ n : ℕ in atTop, False := by
    filter_upwards [hsmall, hdiff_small] with n hun hdiffn
    have hun_lt_z : v (u n) < v z := lt_of_lt_of_le hun hzle
    have hsub : v (z - u n) = v z :=
      v.map_sub_eq_of_lt_left hun_lt_z
    rw [hsub] at hdiffn
    exact (lt_irrefl _ hdiffn)
  rcases hcontra.exists with ⟨_, hfalse⟩
  exact hfalse

theorem valuation_limit_lt_one_of_tendsto_of_eventually_lt_one
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {u : ℕ → K} {z : K}
    (hu :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      Tendsto u atTop (𝓝 z))
    (hsmall :
      ∀ᶠ n : ℕ in atTop,
        v (u n) < (1 : WithZero (Multiplicative ℤ))) :
    v z < (1 : WithZero (Multiplicative ℤ)) := by
  exact
    valuation_limit_lt_of_tendsto_of_eventually_lt
      (v := v) (γ := (1 : WithZero (Multiplicative ℤ))) one_ne_zero
      hu hsmall

theorem valuation_mul_lt_one_of_lt_one
    {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation K Γ₀) {x y : K}
    (hx : v x < 1) (hy : v y < 1) :
    v (x * y) < 1 := by
  rw [v.map_mul]
  exact Left.mul_lt_one' hx hy

theorem valuation_add_lt_of_lt
    {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation K Γ₀) {γ : Γ₀} {x y : K}
    (hx : v x < γ) (hy : v y < γ) :
    v (x + y) < γ := by
  exact lt_of_le_of_lt (map_add_le_max v x y) (max_lt hx hy)

theorem valuation_add_lt_exp_neg_one_of_lt_exp_neg_one
    (v : Valuation K (WithZero (Multiplicative ℤ))) {x y : K}
    (hx : v x < WithZero.exp (-1 : ℤ))
    (hy : v y < WithZero.exp (-1 : ℤ)) :
    v (x + y) < WithZero.exp (-1 : ℤ) :=
  valuation_add_lt_of_lt v hx hy

theorem valuation_log_mul_argument_lt_one_of_lt_one
    {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation K Γ₀) {x y : K}
    (hx : v x < 1) (hy : v y < 1) :
    v (x + y + x * y) < 1 := by
  have hxy : v (x * y) < 1 :=
    valuation_mul_lt_one_of_lt_one v hx hy
  have hsum_le : v (x + y) ≤ max (v x) (v y) :=
    map_add_le_max v x y
  have hsum_lt : v (x + y) < 1 :=
    lt_of_le_of_lt hsum_le (max_lt hx hy)
  have htotal_le : v ((x + y) + x * y) ≤ max (v (x + y)) (v (x * y)) :=
    map_add_le_max v (x + y) (x * y)
  exact lt_of_le_of_lt htotal_le (max_lt hsum_lt hxy)

theorem ofWithZeroValuation_val_log_term_tendsto_atTop_of_pos
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {p : ℕ} [Fact p.Prime] (x : Kˣ)
    (hnK : ∀ n : ℕ, (((n + 1 : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n + 1 : ℕ) : K)) =
        WithZero.exp (-(padicValNat p (n + 1) : ℤ)))
    (hxpos : 0 < (ofWithZeroValuation v).val x) :
    Tendsto
      (fun n : ℕ =>
        ((ofWithZeroValuation v).val
          (x ^ (n + 1) /
            Units.mk0 (((n + 1 : ℕ) : K)) (hnK n)) : ℝ))
      atTop atTop := by
  have hxone : (1 : ℤ) ≤ (ofWithZeroValuation v).val x := by
    omega
  have hxoneReal : (1 : ℝ) ≤ ((ofWithZeroValuation v).val x : ℝ) := by
    exact_mod_cast hxone
  exact
    ofWithZeroValuation_val_pow_succ_div_natCast_tendsto_atTop
      (v := v) (p := p) x hnK hnval
      (hcpos := by norm_num)
      (hc := hxoneReal)

theorem eventually_le_ofWithZeroValuation_val_log_term_of_pos
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {p : ℕ} [Fact p.Prime] (x : Kˣ)
    (hnK : ∀ n : ℕ, (((n + 1 : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n + 1 : ℕ) : K)) =
        WithZero.exp (-(padicValNat p (n + 1) : ℤ)))
    (hxpos : 0 < (ofWithZeroValuation v).val x)
    (N : ℤ) :
    ∀ᶠ n : ℕ in atTop,
      N ≤
        (ofWithZeroValuation v).val
          (x ^ (n + 1) /
            Units.mk0 (((n + 1 : ℕ) : K)) (hnK n)) := by
  have htendsto :=
    ofWithZeroValuation_val_log_term_tendsto_atTop_of_pos
      (v := v) (p := p) x hnK hnval hxpos
  have hreal :
      ∀ᶠ n : ℕ in atTop,
        (N : ℝ) ≤
          ((ofWithZeroValuation v).val
            (x ^ (n + 1) /
              Units.mk0 (((n + 1 : ℕ) : K)) (hnK n)) : ℝ) :=
    tendsto_atTop.1 htendsto (N : ℝ)
  filter_upwards [hreal] with n hn
  exact_mod_cast hn

theorem tendsto_zero_log_term_ofWithZeroValuation_of_pos
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {p : ℕ} [Fact p.Prime] (x : Kˣ)
    (hnK : ∀ n : ℕ, (((n + 1 : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n + 1 : ℕ) : K)) =
        WithZero.exp (-(padicValNat p (n + 1) : ℤ)))
    (hxpos : 0 < (ofWithZeroValuation v).val x) :
    letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
    Tendsto
      (fun n : ℕ =>
        ((x ^ (n + 1) /
          Units.mk0 (((n + 1 : ℕ) : K)) (hnK n) : Kˣ) : K))
      atTop (𝓝 (0 : K)) := by
  let : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  rw [tendsto_iff_forall_eventually_mem]
  intro s hs
  rw [Valued.mem_nhds_zero] at hs
  rcases hs with ⟨γ, hγs⟩
  let γ' : (WithZero (Multiplicative ℤ))ˣ :=
    Units.map (MonoidWithZeroHom.ValueGroup₀.embedding
      (f := (v : K →*₀ WithZero (Multiplicative ℤ)))) γ
  rcases WithZero.exists_exp_neg_natCast_lt γ'.ne_zero with ⟨N, hNγ⟩
  have hterm :=
    eventually_le_ofWithZeroValuation_val_log_term_of_pos
      (v := v) (p := p) x hnK hnval hxpos (N : ℤ)
  filter_upwards [hterm] with n hn
  apply hγs
  let y : Kˣ :=
    x ^ (n + 1) /
      Units.mk0 (((n + 1 : ℕ) : K)) (hnK n)
  have hlog :
      WithZero.log (v (y : K)) ≤ -(N : ℤ) := by
    have hNlog : (N : ℤ) ≤ -WithZero.log (v (y : K)) := by
      simpa [y, ofWithZeroValuation_val] using hn
    linarith
  have hvle : v (y : K) ≤ WithZero.exp (-(N : ℤ)) :=
    WithZero.le_exp_of_log_le hlog
  change v.restrict (y : K) < γ.1
  rw [Valuation.restrict_lt_iff_lt_embedding]
  exact lt_of_le_of_lt hvle (by simpa [γ'] using hNγ)

theorem tendsto_zero_signed_log_term_ofWithZeroValuation_of_pos
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {p : ℕ} [Fact p.Prime] (x : Kˣ)
    (hnK : ∀ n : ℕ, (((n + 1 : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n + 1 : ℕ) : K)) =
        WithZero.exp (-(padicValNat p (n + 1) : ℤ)))
    (hxpos : 0 < (ofWithZeroValuation v).val x) :
    letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
    Tendsto
      (fun n : ℕ =>
        (-1 : K) ^ n *
          ((x ^ (n + 1) /
            Units.mk0 (((n + 1 : ℕ) : K)) (hnK n) : Kˣ) : K))
      atTop (𝓝 (0 : K)) := by
  let : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  rw [tendsto_iff_forall_eventually_mem]
  intro s hs
  rw [Valued.mem_nhds_zero] at hs
  rcases hs with ⟨γ, hγs⟩
  let γ' : (WithZero (Multiplicative ℤ))ˣ :=
    Units.map (MonoidWithZeroHom.ValueGroup₀.embedding
      (f := (v : K →*₀ WithZero (Multiplicative ℤ)))) γ
  rcases WithZero.exists_exp_neg_natCast_lt γ'.ne_zero with ⟨N, hNγ⟩
  have hterm :=
    eventually_le_ofWithZeroValuation_val_log_term_of_pos
      (v := v) (p := p) x hnK hnval hxpos (N : ℤ)
  filter_upwards [hterm] with n hn
  apply hγs
  let y : Kˣ :=
    x ^ (n + 1) /
      Units.mk0 (((n + 1 : ℕ) : K)) (hnK n)
  have hlog :
      WithZero.log (v (y : K)) ≤ -(N : ℤ) := by
    have hNlog : (N : ℤ) ≤ -WithZero.log (v (y : K)) := by
      simpa [y, ofWithZeroValuation_val] using hn
    linarith
  have hvle : v (y : K) ≤ WithZero.exp (-(N : ℤ)) :=
    WithZero.le_exp_of_log_le hlog
  have hsign : v ((-1 : K) ^ n) = 1 := by
    rw [v.map_pow]
    simp
  have hvsigned :
      v ((-1 : K) ^ n * (y : K)) ≤ WithZero.exp (-(N : ℤ)) := by
    rw [v.map_mul, hsign, one_mul]
    exact hvle
  change v.restrict ((-1 : K) ^ n * (y : K)) < γ.1
  rw [Valuation.restrict_lt_iff_lt_embedding]
  exact lt_of_le_of_lt hvsigned (by simpa [γ'] using hNγ)

theorem summable_log_term_ofWithZeroValuation_of_pos
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {p : ℕ} [Fact p.Prime] (x : Kˣ)
    (hnK : ∀ n : ℕ, (((n + 1 : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n + 1 : ℕ) : K)) =
        WithZero.exp (-(padicValNat p (n + 1) : ℤ)))
    (hxpos : 0 < (ofWithZeroValuation v).val x)
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K) :
    letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
    Summable
      (fun n : ℕ =>
        ((x ^ (n + 1) /
          Units.mk0 (((n + 1 : ℕ) : K)) (hnK n) : Kˣ) : K)) := by
  let : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  let : CompleteSpace K := hcomplete
  have : NonarchimedeanRing K := nonarchimedeanRing_ofWithZeroValuation v
  have hzero :
      Tendsto
        (fun n : ℕ =>
          ((x ^ (n + 1) /
            Units.mk0 (((n + 1 : ℕ) : K)) (hnK n) : Kˣ) : K))
        atTop (𝓝 (0 : K)) :=
    tendsto_zero_log_term_ofWithZeroValuation_of_pos
      (v := v) (p := p) x hnK hnval hxpos
  have hcofinite :
      Tendsto
        (fun n : ℕ =>
          ((x ^ (n + 1) /
            Units.mk0 (((n + 1 : ℕ) : K)) (hnK n) : Kˣ) : K))
        cofinite (𝓝 (0 : K)) := by
    simpa [Nat.cofinite_eq_atTop] using hzero
  rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero]
  exact hcofinite

theorem summable_signed_log_term_ofWithZeroValuation_of_pos
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {p : ℕ} [Fact p.Prime] (x : Kˣ)
    (hnK : ∀ n : ℕ, (((n + 1 : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n + 1 : ℕ) : K)) =
        WithZero.exp (-(padicValNat p (n + 1) : ℤ)))
    (hxpos : 0 < (ofWithZeroValuation v).val x)
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K) :
    letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
    Summable
      (fun n : ℕ =>
        (-1 : K) ^ n *
          ((x ^ (n + 1) /
            Units.mk0 (((n + 1 : ℕ) : K)) (hnK n) : Kˣ) : K)) := by
  let : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  let : CompleteSpace K := hcomplete
  have : NonarchimedeanRing K := nonarchimedeanRing_ofWithZeroValuation v
  have hzero :
      Tendsto
        (fun n : ℕ =>
          (-1 : K) ^ n *
            ((x ^ (n + 1) /
              Units.mk0 (((n + 1 : ℕ) : K)) (hnK n) : Kˣ) : K))
        atTop (𝓝 (0 : K)) :=
    tendsto_zero_signed_log_term_ofWithZeroValuation_of_pos
      (v := v) (p := p) x hnK hnval hxpos
  have hcofinite :
      Tendsto
        (fun n : ℕ =>
          (-1 : K) ^ n *
            ((x ^ (n + 1) /
              Units.mk0 (((n + 1 : ℕ) : K)) (hnK n) : Kˣ) : K))
        cofinite (𝓝 (0 : K)) := by
    simpa [Nat.cofinite_eq_atTop] using hzero
  rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero]
  exact hcofinite

theorem hasSum_signedLogSeriesTerm_logOnePlusSeries_ofWithZeroValuation_of_pos
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {p : ℕ} [Fact p.Prime] (x : Kˣ)
    (hnK : ∀ n : ℕ, (((n + 1 : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n + 1 : ℕ) : K)) =
        WithZero.exp (-(padicValNat p (n + 1) : ℤ)))
    (hxpos : 0 < (ofWithZeroValuation v).val x)
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K) :
    letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
    HasSum (fun n : ℕ => signedLogSeriesTerm x hnK n)
      (logOnePlusSeriesOfWithZeroValuation v x hnK) := by
  let : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  have hs :
      Summable
        (fun n : ℕ =>
          (-1 : K) ^ n *
            ((x ^ (n + 1) /
              Units.mk0 (((n + 1 : ℕ) : K)) (hnK n) : Kˣ) : K)) :=
    summable_signed_log_term_ofWithZeroValuation_of_pos
      (v := v) (p := p) x hnK hnval hxpos hcomplete
  simpa [logOnePlusSeriesOfWithZeroValuation, signedLogSeriesTerm,
    logSeriesTerm] using hs.hasSum

theorem tendsto_logOnePlusPartialSum_ofWithZeroValuation_of_pos
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {p : ℕ} [Fact p.Prime] (x : Kˣ)
    (hnK : ∀ n : ℕ, (((n + 1 : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n + 1 : ℕ) : K)) =
        WithZero.exp (-(padicValNat p (n + 1) : ℤ)))
    (hxpos : 0 < (ofWithZeroValuation v).val x)
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K) :
    letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
    Tendsto (fun N : ℕ => logOnePlusPartialSum x hnK N) atTop
      (𝓝 (logOnePlusSeriesOfWithZeroValuation v x hnK)) := by
  let : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  have hsum :=
    hasSum_signedLogSeriesTerm_logOnePlusSeries_ofWithZeroValuation_of_pos
      (v := v) (p := p) x hnK hnval hxpos hcomplete
  simpa [logOnePlusPartialSum] using hsum.tendsto_sum_nat

theorem ofWithZeroValuation_val_log_term_scaled_tendsto_atTop_of_pos
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {p : ℕ} [Fact p.Prime] (e : ℕ) (x : Kˣ)
    (hnK : ∀ n : ℕ, (((n + 1 : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n + 1 : ℕ) : K)) =
        WithZero.exp (-((e : ℤ) * (padicValNat p (n + 1) : ℤ))))
    (hxpos : 0 < (ofWithZeroValuation v).val x) :
    Tendsto
      (fun n : ℕ =>
        ((ofWithZeroValuation v).val
          (x ^ (n + 1) /
            Units.mk0 (((n + 1 : ℕ) : K)) (hnK n)) : ℝ))
      atTop atTop := by
  have hxone : (1 : ℤ) ≤ (ofWithZeroValuation v).val x := by
    omega
  have hxoneReal : (1 : ℝ) ≤ ((ofWithZeroValuation v).val x : ℝ) := by
    exact_mod_cast hxone
  exact
    ofWithZeroValuation_val_pow_succ_div_natCast_scaled_tendsto_atTop
      (v := v) (p := p) e x hnK hnval
      (hcpos := by norm_num)
      (hc := hxoneReal)

theorem eventually_le_ofWithZeroValuation_val_log_term_scaled_of_pos
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {p : ℕ} [Fact p.Prime] (e : ℕ) (x : Kˣ)
    (hnK : ∀ n : ℕ, (((n + 1 : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n + 1 : ℕ) : K)) =
        WithZero.exp (-((e : ℤ) * (padicValNat p (n + 1) : ℤ))))
    (hxpos : 0 < (ofWithZeroValuation v).val x)
    (N : ℤ) :
    ∀ᶠ n : ℕ in atTop,
      N ≤
        (ofWithZeroValuation v).val
          (x ^ (n + 1) /
            Units.mk0 (((n + 1 : ℕ) : K)) (hnK n)) := by
  have htendsto :=
    ofWithZeroValuation_val_log_term_scaled_tendsto_atTop_of_pos
      (v := v) (p := p) e x hnK hnval hxpos
  have hreal :
      ∀ᶠ n : ℕ in atTop,
        (N : ℝ) ≤
          ((ofWithZeroValuation v).val
            (x ^ (n + 1) /
              Units.mk0 (((n + 1 : ℕ) : K)) (hnK n)) : ℝ) :=
    tendsto_atTop.1 htendsto (N : ℝ)
  filter_upwards [hreal] with n hn
  exact_mod_cast hn

theorem tendsto_zero_signed_log_term_ofWithZeroValuation_scaled_of_pos
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {p : ℕ} [Fact p.Prime] (e : ℕ) (x : Kˣ)
    (hnK : ∀ n : ℕ, (((n + 1 : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n + 1 : ℕ) : K)) =
        WithZero.exp (-((e : ℤ) * (padicValNat p (n + 1) : ℤ))))
    (hxpos : 0 < (ofWithZeroValuation v).val x) :
    letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
    Tendsto
      (fun n : ℕ =>
        (-1 : K) ^ n *
          ((x ^ (n + 1) /
            Units.mk0 (((n + 1 : ℕ) : K)) (hnK n) : Kˣ) : K))
      atTop (𝓝 (0 : K)) := by
  let : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  rw [tendsto_iff_forall_eventually_mem]
  intro s hs
  rw [Valued.mem_nhds_zero] at hs
  rcases hs with ⟨γ, hγs⟩
  let γ' : (WithZero (Multiplicative ℤ))ˣ :=
    Units.map (MonoidWithZeroHom.ValueGroup₀.embedding
      (f := (v : K →*₀ WithZero (Multiplicative ℤ)))) γ
  rcases WithZero.exists_exp_neg_natCast_lt γ'.ne_zero with ⟨N, hNγ⟩
  have hterm :=
    eventually_le_ofWithZeroValuation_val_log_term_scaled_of_pos
      (v := v) (p := p) e x hnK hnval hxpos (N : ℤ)
  filter_upwards [hterm] with n hn
  apply hγs
  let y : Kˣ :=
    x ^ (n + 1) /
      Units.mk0 (((n + 1 : ℕ) : K)) (hnK n)
  have hlog :
      WithZero.log (v (y : K)) ≤ -(N : ℤ) := by
    have hNlog : (N : ℤ) ≤ -WithZero.log (v (y : K)) := by
      simpa [y, ofWithZeroValuation_val] using hn
    linarith
  have hvle : v (y : K) ≤ WithZero.exp (-(N : ℤ)) :=
    WithZero.le_exp_of_log_le hlog
  have hsign : v ((-1 : K) ^ n) = 1 := by
    rw [v.map_pow]
    simp
  have hvsigned :
      v ((-1 : K) ^ n * (y : K)) ≤ WithZero.exp (-(N : ℤ)) := by
    rw [v.map_mul, hsign, one_mul]
    exact hvle
  change v.restrict ((-1 : K) ^ n * (y : K)) < γ.1
  rw [Valuation.restrict_lt_iff_lt_embedding]
  exact lt_of_le_of_lt hvsigned (by simpa [γ'] using hNγ)

theorem summable_signed_log_term_ofWithZeroValuation_scaled_of_pos
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {p : ℕ} [Fact p.Prime] (e : ℕ) (x : Kˣ)
    (hnK : ∀ n : ℕ, (((n + 1 : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n + 1 : ℕ) : K)) =
        WithZero.exp (-((e : ℤ) * (padicValNat p (n + 1) : ℤ))))
    (hxpos : 0 < (ofWithZeroValuation v).val x)
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K) :
    letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
    Summable
      (fun n : ℕ =>
        (-1 : K) ^ n *
          ((x ^ (n + 1) /
            Units.mk0 (((n + 1 : ℕ) : K)) (hnK n) : Kˣ) : K)) := by
  let : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  let : CompleteSpace K := hcomplete
  have : NonarchimedeanRing K := nonarchimedeanRing_ofWithZeroValuation v
  have hzero :
      Tendsto
        (fun n : ℕ =>
          (-1 : K) ^ n *
            ((x ^ (n + 1) /
              Units.mk0 (((n + 1 : ℕ) : K)) (hnK n) : Kˣ) : K))
        atTop (𝓝 (0 : K)) :=
    tendsto_zero_signed_log_term_ofWithZeroValuation_scaled_of_pos
      (v := v) (p := p) e x hnK hnval hxpos
  have hcofinite :
      Tendsto
        (fun n : ℕ =>
          (-1 : K) ^ n *
            ((x ^ (n + 1) /
              Units.mk0 (((n + 1 : ℕ) : K)) (hnK n) : Kˣ) : K))
        cofinite (𝓝 (0 : K)) := by
    simpa [Nat.cofinite_eq_atTop] using hzero
  rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero]
  exact hcofinite

theorem hasSum_signedLogSeriesTerm_logOnePlusSeries_ofWithZeroValuation_scaled_of_pos
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {p : ℕ} [Fact p.Prime] (e : ℕ) (x : Kˣ)
    (hnK : ∀ n : ℕ, (((n + 1 : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n + 1 : ℕ) : K)) =
        WithZero.exp (-((e : ℤ) * (padicValNat p (n + 1) : ℤ))))
    (hxpos : 0 < (ofWithZeroValuation v).val x)
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K) :
    letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
    HasSum (fun n : ℕ => signedLogSeriesTerm x hnK n)
      (logOnePlusSeriesOfWithZeroValuation v x hnK) := by
  let : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  have hs :
      Summable
        (fun n : ℕ =>
          (-1 : K) ^ n *
            ((x ^ (n + 1) /
              Units.mk0 (((n + 1 : ℕ) : K)) (hnK n) : Kˣ) : K)) :=
    summable_signed_log_term_ofWithZeroValuation_scaled_of_pos
      (v := v) (p := p) e x hnK hnval hxpos hcomplete
  simpa [logOnePlusSeriesOfWithZeroValuation, signedLogSeriesTerm,
    logSeriesTerm] using hs.hasSum

theorem tendsto_logOnePlusPartialSum_ofWithZeroValuation_scaled_of_pos
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {p : ℕ} [Fact p.Prime] (e : ℕ) (x : Kˣ)
    (hnK : ∀ n : ℕ, (((n + 1 : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n + 1 : ℕ) : K)) =
        WithZero.exp (-((e : ℤ) * (padicValNat p (n + 1) : ℤ))))
    (hxpos : 0 < (ofWithZeroValuation v).val x)
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K) :
    letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
    Tendsto (fun N : ℕ => logOnePlusPartialSum x hnK N) atTop
      (𝓝 (logOnePlusSeriesOfWithZeroValuation v x hnK)) := by
  let : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  have hsum :=
    hasSum_signedLogSeriesTerm_logOnePlusSeries_ofWithZeroValuation_scaled_of_pos
      (v := v) (p := p) e x hnK hnval hxpos hcomplete
  simpa [logOnePlusPartialSum] using hsum.tendsto_sum_nat

end MultiplicativeIntegerValuation
end LocalFieldTheory.DiscreteValuationField

end
end


-- ValuedFieldTheory.LocalField.Analytic.LogExpSeries.ExpConvergence
section
open Filter
open Polynomial
open scoped Topology
open scoped PowerSeries.WithPiTopology
noncomputable section

noncomputable local instance instanceExpConvergence1PropDecidable :
    (a : Prop) → Decidable a := @Classical.propDecidable


universe u

open ValuationTheory.DiscreteValuationField
open LocalFieldTheory.DiscreteValuationField

namespace LocalFieldTheory.DiscreteValuationField
namespace MultiplicativeIntegerValuation

variable {K : Type u} [Field K]

theorem ofWithZeroValuation_val_exp_term_tendsto_atTop_of_one_lt
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {p : ℕ} [Fact p.Prime] (x : Kˣ)
    (hnK : ∀ n : ℕ, (((n.factorial : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n.factorial : ℕ) : K)) =
        WithZero.exp (-(padicValNat p n.factorial : ℤ)))
    (hxone : 1 < ((ofWithZeroValuation v).val x : ℝ)) :
    Tendsto
      (fun n : ℕ =>
        ((ofWithZeroValuation v).val
          (x ^ n /
            Units.mk0 (((n.factorial : ℕ) : K)) (hnK n)) : ℝ))
      atTop atTop :=
  ofWithZeroValuation_val_pow_div_natCast_factorial_tendsto_atTop
    (v := v) (p := p) x hnK hnval
    (c := ((ofWithZeroValuation v).val x : ℝ)) hxone le_rfl

theorem eventually_le_ofWithZeroValuation_val_exp_term_of_one_lt
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {p : ℕ} [Fact p.Prime] (x : Kˣ)
    (hnK : ∀ n : ℕ, (((n.factorial : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n.factorial : ℕ) : K)) =
        WithZero.exp (-(padicValNat p n.factorial : ℤ)))
    (hxone : 1 < ((ofWithZeroValuation v).val x : ℝ))
    (N : ℤ) :
    ∀ᶠ n : ℕ in atTop,
      N ≤
        (ofWithZeroValuation v).val
          (x ^ n /
            Units.mk0 (((n.factorial : ℕ) : K)) (hnK n)) := by
  have htendsto :=
    ofWithZeroValuation_val_exp_term_tendsto_atTop_of_one_lt
      (v := v) (p := p) x hnK hnval hxone
  have hreal :
      ∀ᶠ n : ℕ in atTop,
        (N : ℝ) ≤
          ((ofWithZeroValuation v).val
            (x ^ n /
              Units.mk0 (((n.factorial : ℕ) : K)) (hnK n)) : ℝ) :=
    tendsto_atTop.1 htendsto (N : ℝ)
  filter_upwards [hreal] with n hn
  exact_mod_cast hn

theorem tendsto_zero_exp_term_ofWithZeroValuation_of_one_lt
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {p : ℕ} [Fact p.Prime] (x : Kˣ)
    (hnK : ∀ n : ℕ, (((n.factorial : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n.factorial : ℕ) : K)) =
        WithZero.exp (-(padicValNat p n.factorial : ℤ)))
    (hxone : 1 < ((ofWithZeroValuation v).val x : ℝ)) :
    letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
    Tendsto
      (fun n : ℕ =>
        ((x ^ n /
          Units.mk0 (((n.factorial : ℕ) : K)) (hnK n) : Kˣ) : K))
      atTop (𝓝 (0 : K)) := by
  let : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  rw [tendsto_iff_forall_eventually_mem]
  intro s hs
  rw [Valued.mem_nhds_zero] at hs
  rcases hs with ⟨γ, hγs⟩
  let γ' : (WithZero (Multiplicative ℤ))ˣ :=
    Units.map (MonoidWithZeroHom.ValueGroup₀.embedding
      (f := (v : K →*₀ WithZero (Multiplicative ℤ)))) γ
  rcases WithZero.exists_exp_neg_natCast_lt γ'.ne_zero with ⟨N, hNγ⟩
  have hterm :=
    eventually_le_ofWithZeroValuation_val_exp_term_of_one_lt
      (v := v) (p := p) x hnK hnval hxone (N : ℤ)
  filter_upwards [hterm] with n hn
  apply hγs
  let y : Kˣ :=
    x ^ n /
      Units.mk0 (((n.factorial : ℕ) : K)) (hnK n)
  have hlog :
      WithZero.log (v (y : K)) ≤ -(N : ℤ) := by
    have hNlog : (N : ℤ) ≤ -WithZero.log (v (y : K)) := by
      simpa [y, ofWithZeroValuation_val] using hn
    linarith
  have hvle : v (y : K) ≤ WithZero.exp (-(N : ℤ)) :=
    WithZero.le_exp_of_log_le hlog
  change v.restrict (y : K) < γ.1
  rw [Valuation.restrict_lt_iff_lt_embedding]
  exact lt_of_le_of_lt hvle (by simpa [γ'] using hNγ)

theorem summable_exp_term_ofWithZeroValuation_of_one_lt
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {p : ℕ} [Fact p.Prime] (x : Kˣ)
    (hnK : ∀ n : ℕ, (((n.factorial : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n.factorial : ℕ) : K)) =
        WithZero.exp (-(padicValNat p n.factorial : ℤ)))
    (hxone : 1 < ((ofWithZeroValuation v).val x : ℝ))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K) :
    letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
    Summable
      (fun n : ℕ =>
        ((x ^ n /
          Units.mk0 (((n.factorial : ℕ) : K)) (hnK n) : Kˣ) : K)) := by
  let : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  let : CompleteSpace K := hcomplete
  have : NonarchimedeanRing K := nonarchimedeanRing_ofWithZeroValuation v
  have hzero :
      Tendsto
        (fun n : ℕ =>
          ((x ^ n /
            Units.mk0 (((n.factorial : ℕ) : K)) (hnK n) : Kˣ) : K))
        atTop (𝓝 (0 : K)) :=
    tendsto_zero_exp_term_ofWithZeroValuation_of_one_lt
      (v := v) (p := p) x hnK hnval hxone
  have hcofinite :
      Tendsto
        (fun n : ℕ =>
          ((x ^ n /
            Units.mk0 (((n.factorial : ℕ) : K)) (hnK n) : Kˣ) : K))
        cofinite (𝓝 (0 : K)) := by
    simpa [Nat.cofinite_eq_atTop] using hzero
  rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero]
  exact hcofinite

theorem hasSum_expSeriesTerm_expSeries_ofWithZeroValuation_of_one_lt
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {p : ℕ} [Fact p.Prime] (x : Kˣ)
    (hnK : ∀ n : ℕ, (((n.factorial : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n.factorial : ℕ) : K)) =
        WithZero.exp (-(padicValNat p n.factorial : ℤ)))
    (hxone : 1 < ((ofWithZeroValuation v).val x : ℝ))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K) :
    letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
    HasSum (fun n : ℕ => expSeriesTerm x hnK n)
      (expSeriesOfWithZeroValuation v x hnK) := by
  let : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  have hs :
      Summable
        (fun n : ℕ =>
          ((x ^ n /
            Units.mk0 (((n.factorial : ℕ) : K)) (hnK n) : Kˣ) : K)) :=
    summable_exp_term_ofWithZeroValuation_of_one_lt
      (v := v) (p := p) x hnK hnval hxone hcomplete
  simpa [expSeriesOfWithZeroValuation, expSeriesTerm] using hs.hasSum

theorem tendsto_expSeriesPartialSum_ofWithZeroValuation_of_one_lt
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {p : ℕ} [Fact p.Prime] (x : Kˣ)
    (hnK : ∀ n : ℕ, (((n.factorial : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n.factorial : ℕ) : K)) =
        WithZero.exp (-(padicValNat p n.factorial : ℤ)))
    (hxone : 1 < ((ofWithZeroValuation v).val x : ℝ))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K) :
    letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
    Tendsto (fun N : ℕ => expSeriesPartialSum x hnK N) atTop
      (𝓝 (expSeriesOfWithZeroValuation v x hnK)) := by
  let : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  have hsum :=
    hasSum_expSeriesTerm_expSeries_ofWithZeroValuation_of_one_lt
      (v := v) (p := p) x hnK hnval hxone hcomplete
  simpa [expSeriesPartialSum] using hsum.tendsto_sum_nat

theorem ofWithZeroValuation_val_exp_term_scaled_tendsto_atTop_of_threshold
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {p : ℕ} [Fact p.Prime] (e : ℕ) (x : Kˣ)
    (hnK : ∀ n : ℕ, (((n.factorial : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n.factorial : ℕ) : K)) =
        WithZero.exp (-((e : ℤ) * (padicValNat p n.factorial : ℤ))))
    (hxthreshold :
      (e : ℝ) / ((p : ℝ) - 1) <
        ((ofWithZeroValuation v).val x : ℝ)) :
    Tendsto
      (fun n : ℕ =>
        ((ofWithZeroValuation v).val
          (x ^ n /
            Units.mk0 (((n.factorial : ℕ) : K)) (hnK n)) : ℝ))
      atTop atTop :=
  ofWithZeroValuation_val_pow_div_natCast_factorial_scaled_tendsto_atTop
    (v := v) (p := p) e x hnK hnval
    (c := ((ofWithZeroValuation v).val x : ℝ)) hxthreshold le_rfl

theorem eventually_le_ofWithZeroValuation_val_exp_term_scaled_of_threshold
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {p : ℕ} [Fact p.Prime] (e : ℕ) (x : Kˣ)
    (hnK : ∀ n : ℕ, (((n.factorial : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n.factorial : ℕ) : K)) =
        WithZero.exp (-((e : ℤ) * (padicValNat p n.factorial : ℤ))))
    (hxthreshold :
      (e : ℝ) / ((p : ℝ) - 1) <
        ((ofWithZeroValuation v).val x : ℝ))
    (N : ℤ) :
    ∀ᶠ n : ℕ in atTop,
      N ≤
        (ofWithZeroValuation v).val
          (x ^ n /
            Units.mk0 (((n.factorial : ℕ) : K)) (hnK n)) := by
  have htendsto :=
    ofWithZeroValuation_val_exp_term_scaled_tendsto_atTop_of_threshold
      (v := v) (p := p) e x hnK hnval hxthreshold
  have hreal :
      ∀ᶠ n : ℕ in atTop,
        (N : ℝ) ≤
          ((ofWithZeroValuation v).val
            (x ^ n /
              Units.mk0 (((n.factorial : ℕ) : K)) (hnK n)) : ℝ) :=
    tendsto_atTop.1 htendsto (N : ℝ)
  filter_upwards [hreal] with n hn
  exact_mod_cast hn

theorem tendsto_zero_exp_term_ofWithZeroValuation_scaled_of_threshold
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {p : ℕ} [Fact p.Prime] (e : ℕ) (x : Kˣ)
    (hnK : ∀ n : ℕ, (((n.factorial : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n.factorial : ℕ) : K)) =
        WithZero.exp (-((e : ℤ) * (padicValNat p n.factorial : ℤ))))
    (hxthreshold :
      (e : ℝ) / ((p : ℝ) - 1) <
        ((ofWithZeroValuation v).val x : ℝ)) :
    letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
    Tendsto
      (fun n : ℕ =>
        ((x ^ n /
          Units.mk0 (((n.factorial : ℕ) : K)) (hnK n) : Kˣ) : K))
      atTop (𝓝 (0 : K)) := by
  let : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  rw [tendsto_iff_forall_eventually_mem]
  intro s hs
  rw [Valued.mem_nhds_zero] at hs
  rcases hs with ⟨γ, hγs⟩
  let γ' : (WithZero (Multiplicative ℤ))ˣ :=
    Units.map (MonoidWithZeroHom.ValueGroup₀.embedding
      (f := (v : K →*₀ WithZero (Multiplicative ℤ)))) γ
  rcases WithZero.exists_exp_neg_natCast_lt γ'.ne_zero with ⟨N, hNγ⟩
  have hterm :=
    eventually_le_ofWithZeroValuation_val_exp_term_scaled_of_threshold
      (v := v) (p := p) e x hnK hnval hxthreshold (N : ℤ)
  filter_upwards [hterm] with n hn
  apply hγs
  let y : Kˣ :=
    x ^ n /
      Units.mk0 (((n.factorial : ℕ) : K)) (hnK n)
  have hlog :
      WithZero.log (v (y : K)) ≤ -(N : ℤ) := by
    have hNlog : (N : ℤ) ≤ -WithZero.log (v (y : K)) := by
      simpa [y, ofWithZeroValuation_val] using hn
    linarith
  have hvle : v (y : K) ≤ WithZero.exp (-(N : ℤ)) :=
    WithZero.le_exp_of_log_le hlog
  change v.restrict (y : K) < γ.1
  rw [Valuation.restrict_lt_iff_lt_embedding]
  exact lt_of_le_of_lt hvle (by simpa [γ'] using hNγ)

theorem summable_exp_term_ofWithZeroValuation_scaled_of_threshold
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {p : ℕ} [Fact p.Prime] (e : ℕ) (x : Kˣ)
    (hnK : ∀ n : ℕ, (((n.factorial : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n.factorial : ℕ) : K)) =
        WithZero.exp (-((e : ℤ) * (padicValNat p n.factorial : ℤ))))
    (hxthreshold :
      (e : ℝ) / ((p : ℝ) - 1) <
        ((ofWithZeroValuation v).val x : ℝ))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K) :
    letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
    Summable
      (fun n : ℕ =>
        ((x ^ n /
          Units.mk0 (((n.factorial : ℕ) : K)) (hnK n) : Kˣ) : K)) := by
  let : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  let : CompleteSpace K := hcomplete
  have : NonarchimedeanRing K := nonarchimedeanRing_ofWithZeroValuation v
  have hzero :
      Tendsto
        (fun n : ℕ =>
          ((x ^ n /
            Units.mk0 (((n.factorial : ℕ) : K)) (hnK n) : Kˣ) : K))
        atTop (𝓝 (0 : K)) :=
    tendsto_zero_exp_term_ofWithZeroValuation_scaled_of_threshold
      (v := v) (p := p) e x hnK hnval hxthreshold
  have hcofinite :
      Tendsto
        (fun n : ℕ =>
          ((x ^ n /
            Units.mk0 (((n.factorial : ℕ) : K)) (hnK n) : Kˣ) : K))
        cofinite (𝓝 (0 : K)) := by
    simpa [Nat.cofinite_eq_atTop] using hzero
  rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero]
  exact hcofinite

theorem hasSum_expSeriesTerm_expSeries_ofWithZeroValuation_scaled_of_threshold
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {p : ℕ} [Fact p.Prime] (e : ℕ) (x : Kˣ)
    (hnK : ∀ n : ℕ, (((n.factorial : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n.factorial : ℕ) : K)) =
        WithZero.exp (-((e : ℤ) * (padicValNat p n.factorial : ℤ))))
    (hxthreshold :
      (e : ℝ) / ((p : ℝ) - 1) <
        ((ofWithZeroValuation v).val x : ℝ))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K) :
    letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
    HasSum (fun n : ℕ => expSeriesTerm x hnK n)
      (expSeriesOfWithZeroValuation v x hnK) := by
  let : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  have hs :
      Summable
        (fun n : ℕ =>
          ((x ^ n /
            Units.mk0 (((n.factorial : ℕ) : K)) (hnK n) : Kˣ) : K)) :=
    summable_exp_term_ofWithZeroValuation_scaled_of_threshold
      (v := v) (p := p) e x hnK hnval hxthreshold hcomplete
  simpa [expSeriesOfWithZeroValuation, expSeriesTerm] using hs.hasSum

theorem tendsto_expSeriesPartialSum_ofWithZeroValuation_scaled_of_threshold
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {p : ℕ} [Fact p.Prime] (e : ℕ) (x : Kˣ)
    (hnK : ∀ n : ℕ, (((n.factorial : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n.factorial : ℕ) : K)) =
        WithZero.exp (-((e : ℤ) * (padicValNat p n.factorial : ℤ))))
    (hxthreshold :
      (e : ℝ) / ((p : ℝ) - 1) <
        ((ofWithZeroValuation v).val x : ℝ))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K) :
    letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
    Tendsto (fun N : ℕ => expSeriesPartialSum x hnK N) atTop
      (𝓝 (expSeriesOfWithZeroValuation v x hnK)) := by
  let : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  have hsum :=
    hasSum_expSeriesTerm_expSeries_ofWithZeroValuation_scaled_of_threshold
      (v := v) (p := p) e x hnK hnval hxthreshold hcomplete
  simpa [expSeriesPartialSum] using hsum.tendsto_sum_nat

theorem expSeriesTermField_eq_zero_of_eq_zero_of_ne_zero
    {x : K} (hx : x = 0)
    (hnK : ∀ n : ℕ, (((n.factorial : ℕ) : K) ≠ 0))
    {n : ℕ} (hn : n ≠ 0) :
    expSeriesTermField x hnK n = 0 := by
  cases n with
  | zero => exact False.elim (hn rfl)
  | succ n => simp [expSeriesTermField, hx]

@[simp] theorem expSeriesField_zero_ofWithZeroValuation
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    (hnK : ∀ n : ℕ, (((n.factorial : ℕ) : K) ≠ 0)) :
    expSeriesFieldOfWithZeroValuation v 0 hnK = 1 := by
  let : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  calc
    expSeriesFieldOfWithZeroValuation v 0 hnK =
        ∑' n : ℕ, expSeriesTermField (0 : K) hnK n := by
      rfl
    _ = expSeriesTermField (0 : K) hnK 0 := by
      exact tsum_eq_single 0 fun n hn =>
        expSeriesTermField_eq_zero_of_eq_zero_of_ne_zero rfl hnK hn
    _ = 1 := by
      simp

theorem tendsto_zero_expSeriesTermField_ofWithZeroValuation_of_lt_exp_neg_one
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {p : ℕ} [Fact p.Prime] (x : K)
    (hnK : ∀ n : ℕ, (((n.factorial : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n.factorial : ℕ) : K)) =
        WithZero.exp (-(padicValNat p n.factorial : ℤ)))
    (hvx : v x < WithZero.exp (-1 : ℤ)) :
    letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
    Tendsto (fun n : ℕ => expSeriesTermField x hnK n) atTop
      (𝓝 (0 : K)) := by
  let : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  by_cases hx : x = 0
  · have hconst :
        (fun n : ℕ => expSeriesTermField x hnK n) =ᶠ[atTop]
          fun _ : ℕ => (0 : K) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hnzero : n ≠ 0 := by omega
      exact expSeriesTermField_eq_zero_of_eq_zero_of_ne_zero hx hnK hnzero
    exact hconst.tendsto
  · have hxone :
        1 < ((ofWithZeroValuation v).val (Units.mk0 x hx) : ℝ) :=
      ofWithZeroValuation_val_mk0_one_lt_of_lt_exp_neg_one
        (v := v) hx hvx
    have hunit :=
      tendsto_zero_exp_term_ofWithZeroValuation_of_one_lt
        (v := v) (p := p) (Units.mk0 x hx) hnK hnval hxone
    simpa [expSeriesTermField, expSeriesTerm] using hunit

theorem summable_expSeriesTermField_ofWithZeroValuation_of_lt_exp_neg_one
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {p : ℕ} [Fact p.Prime] (x : K)
    (hnK : ∀ n : ℕ, (((n.factorial : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n.factorial : ℕ) : K)) =
        WithZero.exp (-(padicValNat p n.factorial : ℤ)))
    (hvx : v x < WithZero.exp (-1 : ℤ))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K) :
    letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
    Summable (fun n : ℕ => expSeriesTermField x hnK n) := by
  let : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  let : CompleteSpace K := hcomplete
  have : NonarchimedeanRing K := nonarchimedeanRing_ofWithZeroValuation v
  have hzero :
      Tendsto (fun n : ℕ => expSeriesTermField x hnK n) atTop
        (𝓝 (0 : K)) :=
    tendsto_zero_expSeriesTermField_ofWithZeroValuation_of_lt_exp_neg_one
      (v := v) (p := p) x hnK hnval hvx
  have hcofinite :
      Tendsto (fun n : ℕ => expSeriesTermField x hnK n) cofinite
        (𝓝 (0 : K)) := by
    simpa [Nat.cofinite_eq_atTop] using hzero
  rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero]
  exact hcofinite

theorem hasSum_expSeriesTermField_expSeriesField_ofWithZeroValuation_of_lt_exp_neg_one
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {p : ℕ} [Fact p.Prime] (x : K)
    (hnK : ∀ n : ℕ, (((n.factorial : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n.factorial : ℕ) : K)) =
        WithZero.exp (-(padicValNat p n.factorial : ℤ)))
    (hvx : v x < WithZero.exp (-1 : ℤ))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K) :
    letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
    HasSum (fun n : ℕ => expSeriesTermField x hnK n)
      (expSeriesFieldOfWithZeroValuation v x hnK) := by
  let : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  have hs :
      Summable (fun n : ℕ => expSeriesTermField x hnK n) :=
    summable_expSeriesTermField_ofWithZeroValuation_of_lt_exp_neg_one
      (v := v) (p := p) x hnK hnval hvx hcomplete
  simpa [expSeriesFieldOfWithZeroValuation] using hs.hasSum

theorem tendsto_zero_expSeriesTermField_ofWithZeroValuation_scaled_of_threshold
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {p : ℕ} [Fact p.Prime] (e : ℕ) (x : K)
    (hnK : ∀ n : ℕ, (((n.factorial : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n.factorial : ℕ) : K)) =
        WithZero.exp (-((e : ℤ) * (padicValNat p n.factorial : ℤ))))
    (hxthreshold : ∀ hx : x ≠ 0,
      (e : ℝ) / ((p : ℝ) - 1) <
        ((ofWithZeroValuation v).val (Units.mk0 x hx) : ℝ)) :
    letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
    Tendsto (fun n : ℕ => expSeriesTermField x hnK n) atTop
      (𝓝 (0 : K)) := by
  let : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  by_cases hx : x = 0
  · have hconst :
        (fun n : ℕ => expSeriesTermField x hnK n) =ᶠ[atTop]
          fun _ : ℕ => (0 : K) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hnzero : n ≠ 0 := by omega
      exact expSeriesTermField_eq_zero_of_eq_zero_of_ne_zero hx hnK hnzero
    exact hconst.tendsto
  · have hunit :=
      tendsto_zero_exp_term_ofWithZeroValuation_scaled_of_threshold
        (v := v) (p := p) e (Units.mk0 x hx) hnK hnval (hxthreshold hx)
    simpa [expSeriesTermField, expSeriesTerm] using hunit

theorem summable_expSeriesTermField_ofWithZeroValuation_scaled_of_threshold
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {p : ℕ} [Fact p.Prime] (e : ℕ) (x : K)
    (hnK : ∀ n : ℕ, (((n.factorial : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n.factorial : ℕ) : K)) =
        WithZero.exp (-((e : ℤ) * (padicValNat p n.factorial : ℤ))))
    (hxthreshold : ∀ hx : x ≠ 0,
      (e : ℝ) / ((p : ℝ) - 1) <
        ((ofWithZeroValuation v).val (Units.mk0 x hx) : ℝ))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K) :
    letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
    Summable (fun n : ℕ => expSeriesTermField x hnK n) := by
  let : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  let : CompleteSpace K := hcomplete
  have : NonarchimedeanRing K := nonarchimedeanRing_ofWithZeroValuation v
  have hzero :
      Tendsto (fun n : ℕ => expSeriesTermField x hnK n) atTop
        (𝓝 (0 : K)) :=
    tendsto_zero_expSeriesTermField_ofWithZeroValuation_scaled_of_threshold
      (v := v) (p := p) e x hnK hnval hxthreshold
  have hcofinite :
      Tendsto (fun n : ℕ => expSeriesTermField x hnK n) cofinite
        (𝓝 (0 : K)) := by
    simpa [Nat.cofinite_eq_atTop] using hzero
  rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero]
  exact hcofinite

theorem hasSum_expSeriesTermField_expSeriesField_ofWithZeroValuation_scaled_of_threshold
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {p : ℕ} [Fact p.Prime] (e : ℕ) (x : K)
    (hnK : ∀ n : ℕ, (((n.factorial : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n.factorial : ℕ) : K)) =
        WithZero.exp (-((e : ℤ) * (padicValNat p n.factorial : ℤ))))
    (hxthreshold : ∀ hx : x ≠ 0,
      (e : ℝ) / ((p : ℝ) - 1) <
        ((ofWithZeroValuation v).val (Units.mk0 x hx) : ℝ))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K) :
    letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
    HasSum (fun n : ℕ => expSeriesTermField x hnK n)
      (expSeriesFieldOfWithZeroValuation v x hnK) := by
  let : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  have hs :
      Summable (fun n : ℕ => expSeriesTermField x hnK n) :=
    summable_expSeriesTermField_ofWithZeroValuation_scaled_of_threshold
      (v := v) (p := p) e x hnK hnval hxthreshold hcomplete
  simpa [expSeriesFieldOfWithZeroValuation] using hs.hasSum

theorem tendsto_expSeriesPartialSumField_ofWithZeroValuation_scaled_of_threshold
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {p : ℕ} [Fact p.Prime] (e : ℕ) (x : K)
    (hnK : ∀ n : ℕ, (((n.factorial : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n.factorial : ℕ) : K)) =
        WithZero.exp (-((e : ℤ) * (padicValNat p n.factorial : ℤ))))
    (hxthreshold : ∀ hx : x ≠ 0,
      (e : ℝ) / ((p : ℝ) - 1) <
        ((ofWithZeroValuation v).val (Units.mk0 x hx) : ℝ))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K) :
    letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
    Tendsto (fun N : ℕ => expSeriesPartialSumField x hnK N) atTop
      (𝓝 (expSeriesFieldOfWithZeroValuation v x hnK)) := by
  let : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  have hsum :=
    hasSum_expSeriesTermField_expSeriesField_ofWithZeroValuation_scaled_of_threshold
      (v := v) (p := p) e x hnK hnval hxthreshold hcomplete
  simpa [expSeriesPartialSumField] using hsum.tendsto_sum_nat

theorem hasSum_formalExpPowerSeries_eval_expSeriesField
    [Algebra ℚ K]
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {p : ℕ} [Fact p.Prime] (x : K)
    (hnK : ∀ n : ℕ, (((n.factorial : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n.factorial : ℕ) : K)) =
        WithZero.exp (-(padicValNat p n.factorial : ℤ)))
    (hvx : v x < WithZero.exp (-1 : ℤ))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K) :
    letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
    HasSum
      (fun n : ℕ =>
        PowerSeries.coeff n (PowerSeries.exp K) * x ^ n)
      (expSeriesFieldOfWithZeroValuation v x hnK) := by
  let : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  have hsum :=
    hasSum_expSeriesTermField_expSeriesField_ofWithZeroValuation_of_lt_exp_neg_one
      (v := v) (p := p) x hnK hnval hvx hcomplete
  exact hsum.congr_fun fun n =>
    formalExpPowerSeries_coeff_mul_pow_eq_expSeriesTermField
      (K := K) x hnK n

theorem summable_expSeriesTermField_mul_prod_ofWithZeroValuation_of_lt_exp_neg_one
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {p : ℕ} [Fact p.Prime] (x y : K)
    (hnK : ∀ n : ℕ, (((n.factorial : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n.factorial : ℕ) : K)) =
        WithZero.exp (-(padicValNat p n.factorial : ℤ)))
    (hvx : v x < WithZero.exp (-1 : ℤ))
    (hvy : v y < WithZero.exp (-1 : ℤ))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K) :
    letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
    Summable
      (fun ij : ℕ × ℕ =>
        expSeriesTermField x hnK ij.1 *
          expSeriesTermField y hnK ij.2) := by
  let : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  have : NonarchimedeanRing K := nonarchimedeanRing_ofWithZeroValuation v
  have hxsum :
      Summable (fun n : ℕ => expSeriesTermField x hnK n) :=
    summable_expSeriesTermField_ofWithZeroValuation_of_lt_exp_neg_one
      (v := v) (p := p) x hnK hnval hvx hcomplete
  have hysum :
      Summable (fun n : ℕ => expSeriesTermField y hnK n) :=
    summable_expSeriesTermField_ofWithZeroValuation_of_lt_exp_neg_one
      (v := v) (p := p) y hnK hnval hvy hcomplete
  exact hxsum.mul_of_nonarchimedean hysum

theorem hasSum_expSeriesTermField_cauchyProduct_expSeriesField_mul_ofWithZeroValuation_of_lt_exp_neg_one
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {p : ℕ} [Fact p.Prime] (x y : K)
    (hnK : ∀ n : ℕ, (((n.factorial : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n.factorial : ℕ) : K)) =
        WithZero.exp (-(padicValNat p n.factorial : ℤ)))
    (hvx : v x < WithZero.exp (-1 : ℤ))
    (hvy : v y < WithZero.exp (-1 : ℤ))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K) :
    letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
    HasSum
      (fun n : ℕ =>
        ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
          expSeriesTermField x hnK ij.1 *
            expSeriesTermField y hnK ij.2)
      (expSeriesFieldOfWithZeroValuation v x hnK *
        expSeriesFieldOfWithZeroValuation v y hnK) := by
  let : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  have : NonarchimedeanRing K := nonarchimedeanRing_ofWithZeroValuation v
  have hxsum :
      Summable (fun n : ℕ => expSeriesTermField x hnK n) :=
    summable_expSeriesTermField_ofWithZeroValuation_of_lt_exp_neg_one
      (v := v) (p := p) x hnK hnval hvx hcomplete
  have hysum :
      Summable (fun n : ℕ => expSeriesTermField y hnK n) :=
    summable_expSeriesTermField_ofWithZeroValuation_of_lt_exp_neg_one
      (v := v) (p := p) y hnK hnval hvy hcomplete
  have hprod :
      Summable
        (fun ij : ℕ × ℕ =>
          expSeriesTermField x hnK ij.1 *
            expSeriesTermField y hnK ij.2) :=
    hxsum.mul_of_nonarchimedean hysum
  have hcauchy :
      Summable
        (fun n : ℕ =>
          ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
            expSeriesTermField x hnK ij.1 *
              expSeriesTermField y hnK ij.2) :=
    summable_sum_mul_antidiagonal_of_summable_mul hprod
  have htsum :
      expSeriesFieldOfWithZeroValuation v x hnK *
          expSeriesFieldOfWithZeroValuation v y hnK =
        ∑' n : ℕ,
          ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
            expSeriesTermField x hnK ij.1 *
              expSeriesTermField y hnK ij.2 := by
    simpa [expSeriesFieldOfWithZeroValuation] using
      hxsum.tsum_mul_tsum_eq_tsum_sum_antidiagonal hysum hprod
  exact htsum.symm ▸ hcauchy.hasSum

theorem expSeriesField_add_eq_mul_ofWithZeroValuation_of_lt_exp_neg_one
    [Algebra ℚ K]
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {p : ℕ} [Fact p.Prime] (x y : K)
    (hnK : ∀ n : ℕ, (((n.factorial : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n.factorial : ℕ) : K)) =
        WithZero.exp (-(padicValNat p n.factorial : ℤ)))
    (hvx : v x < WithZero.exp (-1 : ℤ))
    (hvy : v y < WithZero.exp (-1 : ℤ))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K) :
    expSeriesFieldOfWithZeroValuation v (x + y) hnK =
      expSeriesFieldOfWithZeroValuation v x hnK *
        expSeriesFieldOfWithZeroValuation v y hnK := by
  let : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  have hxy :
      v (x + y) < WithZero.exp (-1 : ℤ) :=
    valuation_add_lt_exp_neg_one_of_lt_exp_neg_one v hvx hvy
  have hsumAdd :=
    hasSum_expSeriesTermField_expSeriesField_ofWithZeroValuation_of_lt_exp_neg_one
      (v := v) (p := p) (x + y) hnK hnval hxy hcomplete
  have hsumCauchyAdd :
      HasSum
        (fun n : ℕ =>
          ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
            expSeriesTermField x hnK ij.1 *
              expSeriesTermField y hnK ij.2)
        (expSeriesFieldOfWithZeroValuation v (x + y) hnK) :=
    hsumAdd.congr_fun fun n =>
      (expSeriesTermField_add_eq_sum_antidiagonal
        (K := K) x y hnK n).symm
  have hsumProduct :=
    hasSum_expSeriesTermField_cauchyProduct_expSeriesField_mul_ofWithZeroValuation_of_lt_exp_neg_one
      (v := v) (p := p) x y hnK hnval hvx hvy hcomplete
  exact hsumCauchyAdd.unique hsumProduct

theorem summable_expSeriesTermField_mul_prod_ofWithZeroValuation_scaled_of_threshold
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {p : ℕ} [Fact p.Prime] (e : ℕ) (x y : K)
    (hnK : ∀ n : ℕ, (((n.factorial : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n.factorial : ℕ) : K)) =
        WithZero.exp (-((e : ℤ) * (padicValNat p n.factorial : ℤ))))
    (hxthreshold : ∀ hx : x ≠ 0,
      (e : ℝ) / ((p : ℝ) - 1) <
        ((ofWithZeroValuation v).val (Units.mk0 x hx) : ℝ))
    (hythreshold : ∀ hy : y ≠ 0,
      (e : ℝ) / ((p : ℝ) - 1) <
        ((ofWithZeroValuation v).val (Units.mk0 y hy) : ℝ))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K) :
    letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
    Summable
      (fun ij : ℕ × ℕ =>
        expSeriesTermField x hnK ij.1 *
          expSeriesTermField y hnK ij.2) := by
  let : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  have : NonarchimedeanRing K := nonarchimedeanRing_ofWithZeroValuation v
  have hxsum :
      Summable (fun n : ℕ => expSeriesTermField x hnK n) :=
    summable_expSeriesTermField_ofWithZeroValuation_scaled_of_threshold
      (v := v) (p := p) e x hnK hnval hxthreshold hcomplete
  have hysum :
      Summable (fun n : ℕ => expSeriesTermField y hnK n) :=
    summable_expSeriesTermField_ofWithZeroValuation_scaled_of_threshold
      (v := v) (p := p) e y hnK hnval hythreshold hcomplete
  exact hxsum.mul_of_nonarchimedean hysum

theorem hasSum_expSeriesTermField_cauchyProduct_expSeriesField_mul_ofWithZeroValuation_scaled_of_threshold
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {p : ℕ} [Fact p.Prime] (e : ℕ) (x y : K)
    (hnK : ∀ n : ℕ, (((n.factorial : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n.factorial : ℕ) : K)) =
        WithZero.exp (-((e : ℤ) * (padicValNat p n.factorial : ℤ))))
    (hxthreshold : ∀ hx : x ≠ 0,
      (e : ℝ) / ((p : ℝ) - 1) <
        ((ofWithZeroValuation v).val (Units.mk0 x hx) : ℝ))
    (hythreshold : ∀ hy : y ≠ 0,
      (e : ℝ) / ((p : ℝ) - 1) <
        ((ofWithZeroValuation v).val (Units.mk0 y hy) : ℝ))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K) :
    letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
    HasSum
      (fun n : ℕ =>
        ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
          expSeriesTermField x hnK ij.1 *
            expSeriesTermField y hnK ij.2)
      (expSeriesFieldOfWithZeroValuation v x hnK *
        expSeriesFieldOfWithZeroValuation v y hnK) := by
  let : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  have : NonarchimedeanRing K := nonarchimedeanRing_ofWithZeroValuation v
  have hxsum :
      Summable (fun n : ℕ => expSeriesTermField x hnK n) :=
    summable_expSeriesTermField_ofWithZeroValuation_scaled_of_threshold
      (v := v) (p := p) e x hnK hnval hxthreshold hcomplete
  have hysum :
      Summable (fun n : ℕ => expSeriesTermField y hnK n) :=
    summable_expSeriesTermField_ofWithZeroValuation_scaled_of_threshold
      (v := v) (p := p) e y hnK hnval hythreshold hcomplete
  have hprod :
      Summable
        (fun ij : ℕ × ℕ =>
          expSeriesTermField x hnK ij.1 *
            expSeriesTermField y hnK ij.2) :=
    hxsum.mul_of_nonarchimedean hysum
  have hcauchy :
      Summable
        (fun n : ℕ =>
          ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
            expSeriesTermField x hnK ij.1 *
              expSeriesTermField y hnK ij.2) :=
    summable_sum_mul_antidiagonal_of_summable_mul hprod
  have htsum :
      expSeriesFieldOfWithZeroValuation v x hnK *
          expSeriesFieldOfWithZeroValuation v y hnK =
        ∑' n : ℕ,
          ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
            expSeriesTermField x hnK ij.1 *
              expSeriesTermField y hnK ij.2 := by
    simpa [expSeriesFieldOfWithZeroValuation] using
      hxsum.tsum_mul_tsum_eq_tsum_sum_antidiagonal hysum hprod
  exact htsum.symm ▸ hcauchy.hasSum

theorem expSeriesField_add_eq_mul_ofWithZeroValuation_scaled_of_threshold
    [Algebra ℚ K]
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {p : ℕ} [Fact p.Prime] (e : ℕ) (x y : K)
    (hnK : ∀ n : ℕ, (((n.factorial : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n.factorial : ℕ) : K)) =
        WithZero.exp (-((e : ℤ) * (padicValNat p n.factorial : ℤ))))
    (hxthreshold : ∀ hx : x ≠ 0,
      (e : ℝ) / ((p : ℝ) - 1) <
        ((ofWithZeroValuation v).val (Units.mk0 x hx) : ℝ))
    (hythreshold : ∀ hy : y ≠ 0,
      (e : ℝ) / ((p : ℝ) - 1) <
        ((ofWithZeroValuation v).val (Units.mk0 y hy) : ℝ))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K) :
    expSeriesFieldOfWithZeroValuation v (x + y) hnK =
      expSeriesFieldOfWithZeroValuation v x hnK *
        expSeriesFieldOfWithZeroValuation v y hnK := by
  let : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  have hxythreshold : ∀ hxy : x + y ≠ 0,
      (e : ℝ) / ((p : ℝ) - 1) <
        ((ofWithZeroValuation v).val (Units.mk0 (x + y) hxy) : ℝ) := by
    intro hxy
    by_cases hx : x = 0
    · have hy : y ≠ 0 := by
        intro hy
        exact hxy (by simp [hx, hy])
      simpa [hx] using hythreshold hy
    · by_cases hy : y = 0
      · simpa [hy] using hxthreshold hx
      · have hmin :
            min ((ofWithZeroValuation v).val (Units.mk0 x hx))
                ((ofWithZeroValuation v).val (Units.mk0 y hy)) ≤
              (ofWithZeroValuation v).val (Units.mk0 (x + y) hxy) :=
          ofWithZeroValuation_val_add_ge_min v hx hy hxy
        have hminR :
            ((min ((ofWithZeroValuation v).val (Units.mk0 x hx))
                ((ofWithZeroValuation v).val (Units.mk0 y hy)) : ℤ) : ℝ) ≤
              ((ofWithZeroValuation v).val (Units.mk0 (x + y) hxy) : ℝ) := by
          exact_mod_cast hmin
        have hthresholdMin :
            (e : ℝ) / ((p : ℝ) - 1) <
              ((min ((ofWithZeroValuation v).val (Units.mk0 x hx))
                  ((ofWithZeroValuation v).val (Units.mk0 y hy)) : ℤ) : ℝ) := by
          rw [Int.cast_min]
          exact lt_min (hxthreshold hx) (hythreshold hy)
        exact lt_of_lt_of_le hthresholdMin hminR
  have hsumAdd :=
    hasSum_expSeriesTermField_expSeriesField_ofWithZeroValuation_scaled_of_threshold
      (v := v) (p := p) e (x + y) hnK hnval hxythreshold hcomplete
  have hsumCauchyAdd :
      HasSum
        (fun n : ℕ =>
          ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
            expSeriesTermField x hnK ij.1 *
              expSeriesTermField y hnK ij.2)
        (expSeriesFieldOfWithZeroValuation v (x + y) hnK) :=
    hsumAdd.congr_fun fun n =>
      (expSeriesTermField_add_eq_sum_antidiagonal
        (K := K) x y hnK n).symm
  have hsumProduct :=
    hasSum_expSeriesTermField_cauchyProduct_expSeriesField_mul_ofWithZeroValuation_scaled_of_threshold
      (v := v) (p := p) e x y hnK hnval hxthreshold hythreshold
      hcomplete
  exact hsumCauchyAdd.unique hsumProduct

theorem expSeriesField_neg_mul_self_eq_one_ofWithZeroValuation_of_lt_exp_neg_one
    [Algebra ℚ K]
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {p : ℕ} [Fact p.Prime] (x : K)
    (hnK : ∀ n : ℕ, (((n.factorial : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n.factorial : ℕ) : K)) =
        WithZero.exp (-(padicValNat p n.factorial : ℤ)))
    (hvx : v x < WithZero.exp (-1 : ℤ))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K) :
    expSeriesFieldOfWithZeroValuation v (-x) hnK *
        expSeriesFieldOfWithZeroValuation v x hnK = 1 := by
  let : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  have hneg :
      v (-x) < WithZero.exp (-1 : ℤ) := by
    simpa using hvx
  have hmul :=
    expSeriesField_add_eq_mul_ofWithZeroValuation_of_lt_exp_neg_one
      (v := v) (p := p) (-x) x hnK hnval hneg hvx hcomplete
  simpa [neg_add_cancel] using hmul.symm

theorem expSeriesField_mul_neg_self_eq_one_ofWithZeroValuation_of_lt_exp_neg_one
    [Algebra ℚ K]
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {p : ℕ} [Fact p.Prime] (x : K)
    (hnK : ∀ n : ℕ, (((n.factorial : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n.factorial : ℕ) : K)) =
        WithZero.exp (-(padicValNat p n.factorial : ℤ)))
    (hvx : v x < WithZero.exp (-1 : ℤ))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K) :
    expSeriesFieldOfWithZeroValuation v x hnK *
        expSeriesFieldOfWithZeroValuation v (-x) hnK = 1 := by
  let : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  have hneg :
      v (-x) < WithZero.exp (-1 : ℤ) := by
    simpa using hvx
  have hmul :=
    expSeriesField_add_eq_mul_ofWithZeroValuation_of_lt_exp_neg_one
      (v := v) (p := p) x (-x) hnK hnval hvx hneg hcomplete
  simpa [add_neg_cancel] using hmul.symm

theorem expSeriesField_neg_eq_inv_self_ofWithZeroValuation_of_lt_exp_neg_one
    [Algebra ℚ K]
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {p : ℕ} [Fact p.Prime] (x : K)
    (hnK : ∀ n : ℕ, (((n.factorial : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n.factorial : ℕ) : K)) =
        WithZero.exp (-(padicValNat p n.factorial : ℤ)))
    (hvx : v x < WithZero.exp (-1 : ℤ))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K) :
    expSeriesFieldOfWithZeroValuation v (-x) hnK =
      (expSeriesFieldOfWithZeroValuation v x hnK)⁻¹ := by
  exact
    eq_inv_of_mul_eq_one_left
      (expSeriesField_neg_mul_self_eq_one_ofWithZeroValuation_of_lt_exp_neg_one
        (v := v) (p := p) x hnK hnval hvx hcomplete)

theorem expSeriesField_inv_eq_neg_self_ofWithZeroValuation_of_lt_exp_neg_one
    [Algebra ℚ K]
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {p : ℕ} [Fact p.Prime] (x : K)
    (hnK : ∀ n : ℕ, (((n.factorial : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n.factorial : ℕ) : K)) =
        WithZero.exp (-(padicValNat p n.factorial : ℤ)))
    (hvx : v x < WithZero.exp (-1 : ℤ))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K) :
    (expSeriesFieldOfWithZeroValuation v x hnK)⁻¹ =
      expSeriesFieldOfWithZeroValuation v (-x) hnK := by
  exact
    inv_eq_of_mul_eq_one_right
      (expSeriesField_mul_neg_self_eq_one_ofWithZeroValuation_of_lt_exp_neg_one
        (v := v) (p := p) x hnK hnval hvx hcomplete)

theorem tendsto_expSeriesPartialSumField_ofWithZeroValuation_of_lt_exp_neg_one
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {p : ℕ} [Fact p.Prime] (x : K)
    (hnK : ∀ n : ℕ, (((n.factorial : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n.factorial : ℕ) : K)) =
        WithZero.exp (-(padicValNat p n.factorial : ℤ)))
    (hvx : v x < WithZero.exp (-1 : ℤ))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K) :
    letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
    Tendsto (fun N : ℕ => expSeriesPartialSumField x hnK N) atTop
      (𝓝 (expSeriesFieldOfWithZeroValuation v x hnK)) := by
  let : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  have hsum :=
    hasSum_expSeriesTermField_expSeriesField_ofWithZeroValuation_of_lt_exp_neg_one
      (v := v) (p := p) x hnK hnval hvx hcomplete
  simpa [expSeriesPartialSumField] using hsum.tendsto_sum_nat

theorem valuation_zero_lt_exp_neg_one
    (v : Valuation K (WithZero (Multiplicative ℤ))) :
    v (0 : K) < WithZero.exp (-1 : ℤ) := by
  simp

def expConvergenceAddSubgroupOfWithZeroValuation
    (v : Valuation K (WithZero (Multiplicative ℤ))) :
    AddSubgroup K := by
  refine
    { carrier := {x : K | v x < WithZero.exp (-1 : ℤ)}
      zero_mem' := ?zeroClosure, add_mem' := ?addClosure, neg_mem' := ?negClosure }
  case zeroClosure => exact valuation_zero_lt_exp_neg_one (K := K) v
  case addClosure =>
    intro x y hx hy
    exact valuation_add_lt_exp_neg_one_of_lt_exp_neg_one v hx hy
  case negClosure =>
    intro x hx
    simpa using hx

@[simp] theorem mem_expConvergenceAddSubgroupOfWithZeroValuation
    (v : Valuation K (WithZero (Multiplicative ℤ))) {x : K} :
    x ∈ expConvergenceAddSubgroupOfWithZeroValuation v ↔
      v x < WithZero.exp (-1 : ℤ) :=
  Iff.rfl

theorem valuation_expSeriesTermField_lt_one_of_lt_exp_neg_one
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {p : ℕ} [Fact p.Prime] (x : K)
    (hnK : ∀ n : ℕ, (((n.factorial : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n.factorial : ℕ) : K)) =
        WithZero.exp (-(padicValNat p n.factorial : ℤ)))
    (hvx : v x < WithZero.exp (-1 : ℤ))
    {n : ℕ} (hn : n ≠ 0) :
    v (expSeriesTermField x hnK n) <
      (1 : WithZero (Multiplicative ℤ)) := by
  by_cases hx : x = 0
  · have hterm :
        expSeriesTermField x hnK n = 0 :=
      expSeriesTermField_eq_zero_of_eq_zero_of_ne_zero hx hnK hn
    simp [hterm]
  · let y : Kˣ :=
      (Units.mk0 x hx) ^ n /
        Units.mk0 (((n.factorial : ℕ) : K)) (hnK n)
    have hxoneReal :
        1 < ((ofWithZeroValuation v).val (Units.mk0 x hx) : ℝ) :=
      ofWithZeroValuation_val_mk0_one_lt_of_lt_exp_neg_one
        (v := v) hx hvx
    have hxone : 1 < (ofWithZeroValuation v).val (Units.mk0 x hx) := by
      exact_mod_cast hxoneReal
    have hpos :
        0 < (ofWithZeroValuation v).val y :=
      ofWithZeroValuation_val_pow_div_natCast_factorial_pos_of_one_lt
        (v := v) (p := p) (n := n) (Units.mk0 x hx)
        (hnK n) (hnval n) hxone hn
    have hlt :
        v (y : K) < (1 : WithZero (Multiplicative ℤ)) :=
      valuation_lt_one_of_ofWithZeroValuation_val_pos v y hpos
    simpa [y, expSeriesTermField, expSeriesTerm] using hlt

theorem expSeriesPartialSumField_succ_eq_one_add_tail
    (x : K) (hnK : ∀ n : ℕ, (((n.factorial : ℕ) : K) ≠ 0))
    (N : ℕ) :
    expSeriesPartialSumField x hnK (N + 1) =
      1 + ∑ n ∈ Finset.range N, expSeriesTermField x hnK (n + 1) := by
  calc
    expSeriesPartialSumField x hnK (N + 1) =
        (∑ n ∈ Finset.range N, expSeriesTermField x hnK (n + 1)) +
          expSeriesTermField x hnK 0 := by
      rw [expSeriesPartialSumField, Finset.sum_range_succ']
    _ = 1 + ∑ n ∈ Finset.range N, expSeriesTermField x hnK (n + 1) := by
      simp [add_comm]

theorem valuation_expSeriesTailPartialSumField_lt_one_of_lt_exp_neg_one
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {p : ℕ} [Fact p.Prime] (x : K)
    (hnK : ∀ n : ℕ, (((n.factorial : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n.factorial : ℕ) : K)) =
        WithZero.exp (-(padicValNat p n.factorial : ℤ)))
    (hvx : v x < WithZero.exp (-1 : ℤ)) (N : ℕ) :
    v (∑ n ∈ Finset.range N, expSeriesTermField x hnK (n + 1)) <
      (1 : WithZero (Multiplicative ℤ)) := by
  exact
    v.map_sum_lt' (show (0 : WithZero (Multiplicative ℤ)) < 1 from zero_lt_one)
      (fun n _hn =>
        valuation_expSeriesTermField_lt_one_of_lt_exp_neg_one
          (v := v) (p := p) x hnK hnval hvx (Nat.succ_ne_zero n))

theorem valuation_expSeriesPartialSumField_sub_one_lt_one_of_lt_exp_neg_one
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {p : ℕ} [Fact p.Prime] (x : K)
    (hnK : ∀ n : ℕ, (((n.factorial : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n.factorial : ℕ) : K)) =
        WithZero.exp (-(padicValNat p n.factorial : ℤ)))
    (hvx : v x < WithZero.exp (-1 : ℤ)) (N : ℕ) :
    v (expSeriesPartialSumField x hnK (N + 1) - 1) <
      (1 : WithZero (Multiplicative ℤ)) := by
  have hsplit :=
    expSeriesPartialSumField_succ_eq_one_add_tail x hnK N
  have htail :
      expSeriesPartialSumField x hnK (N + 1) - 1 =
        ∑ n ∈ Finset.range N, expSeriesTermField x hnK (n + 1) := by
    rw [hsplit]
    abel
  rw [htail]
  exact
    valuation_expSeriesTailPartialSumField_lt_one_of_lt_exp_neg_one
      (v := v) (p := p) x hnK hnval hvx N

end MultiplicativeIntegerValuation
end LocalFieldTheory.DiscreteValuationField

end
end


-- ClassFieldTheory.LubinTate.FormalModule.DegreeStabilization
section
noncomputable section

open scoped BigOperators
noncomputable local instance instanceDegreeStabilization1PropDecidable :
    (a : Prop) → Decidable a := @Classical.propDecidable


universe u v w

namespace LubinTate
namespace SameUniformizer

open LocalFieldTheory.DiscreteValuationField

theorem truncTotal_succ_eq_iff_coeff_eq_degree_le
    {R : Type*} [CommSemiring R]
    {τ : Type*} [Finite τ]
    {H H' : MvPowerSeries τ R} (m : ℕ) :
    H.truncTotal (m + 1) = H'.truncTotal (m + 1) ↔
      ∀ d : τ →₀ ℕ, d.degree ≤ m →
        MvPowerSeries.coeff d H = MvPowerSeries.coeff d H' := by
  constructor
  · intro h d hd
    have hd' : d.degree < m + 1 := Nat.lt_succ_iff.mpr hd
    calc
      MvPowerSeries.coeff d H =
          (H.truncTotal (m + 1)).coeff d :=
        (MvPowerSeries.coeff_truncTotal H hd').symm
      _ = (H'.truncTotal (m + 1)).coeff d := by rw [h]
      _ = MvPowerSeries.coeff d H' :=
        MvPowerSeries.coeff_truncTotal H' hd'
  · intro h
    ext d
    by_cases hd : d.degree < m + 1
    · rw [MvPowerSeries.coeff_truncTotal H hd,
        MvPowerSeries.coeff_truncTotal H' hd]
      exact h d (Nat.lt_succ_iff.mp hd)
    · rw [MvPowerSeries.coeff_truncTotal_eq_zero H (not_lt.mp hd),
        MvPowerSeries.coeff_truncTotal_eq_zero H' (not_lt.mp hd)]

variable {K : Type u} [Field K]
variable {F : LocalField.{u, v} K} {π : F.valuationSubring}
variable {σ : Type w} [Fintype σ]

private theorem truncTotal_powerSeries_subst_eq_of_truncTotal_eq
    (e : LubinTateSeries F π)
    {H H' : MvPowerSeries σ F.valuationSubring}
    (hH : MvPowerSeries.constantCoeff H = 0)
    (hH' : MvPowerSeries.constantCoeff H' = 0)
    {k : ℕ} (htrunc : H.truncTotal k = H'.truncTotal k) :
    (PowerSeries.subst H e.toPowerSeries).truncTotal k =
      (PowerSeries.subst H' e.toPowerSeries).truncTotal k := by
  have hHsubst : PowerSeries.HasSubst H :=
    PowerSeries.HasSubst.of_constantCoeff_zero hH
  have hH'subst : PowerSeries.HasSubst H' :=
    PowerSeries.HasSubst.of_constantCoeff_zero hH'
  change
    (MvPowerSeries.subst (fun _ : Unit ↦ H) e.toPowerSeries).truncTotal k =
      (MvPowerSeries.subst (fun _ : Unit ↦ H') e.toPowerSeries).truncTotal k
  calc
    (MvPowerSeries.subst (fun _ : Unit ↦ H) e.toPowerSeries).truncTotal k =
        (MvPowerSeries.subst
          (fun _ : Unit ↦ (H.truncTotal k).toMvPowerSeries)
          e.toPowerSeries).truncTotal k := by
      exact
        MvPowerSeries.truncTotal_subst_eq_truncTotal_subst_truncTotal_of_le
          (f := e.toPowerSeries) (a := fun _ : Unit ↦ H)
          (x := fun _ : Unit ↦ k) hHsubst.const (fun _ ↦ le_rfl)
    _ = (MvPowerSeries.subst
          (fun _ : Unit ↦ (H'.truncTotal k).toMvPowerSeries)
          e.toPowerSeries).truncTotal k := by
      rw [htrunc]
    _ = (MvPowerSeries.subst (fun _ : Unit ↦ H')
          e.toPowerSeries).truncTotal k := by
      exact
        (MvPowerSeries.truncTotal_subst_eq_truncTotal_subst_truncTotal_of_le
          (f := e.toPowerSeries) (a := fun _ : Unit ↦ H')
          (x := fun _ : Unit ↦ k) hH'subst.const
          (fun _ ↦ le_rfl)).symm

private theorem truncTotal_inVariables_subst_eq_of_truncTotal_eq
    (ebar : LubinTateSeries F π)
    {H H' : MvPowerSeries σ F.valuationSubring}
    {k : ℕ} (htrunc : H.truncTotal k = H'.truncTotal k) :
    (MvPowerSeries.subst (fun i : σ ↦ inVariable ebar i) H).truncTotal k =
      (MvPowerSeries.subst (fun i : σ ↦ inVariable ebar i) H').truncTotal k := by
  have hconstant :
      ∀ i : σ,
        MvPowerSeries.constantCoeff (inVariable ebar i) = 0 :=
    fun i ↦ constantCoeff_inVariable ebar i
  calc
    (MvPowerSeries.subst (fun i : σ ↦ inVariable ebar i) H).truncTotal k =
        (MvPowerSeries.subst (fun i : σ ↦ inVariable ebar i)
          (H.truncTotal k).toMvPowerSeries).truncTotal k := by
      exact
        MvPowerSeries.truncTotal_subst_eq_truncTotal_truncTotal_subst
          (f := H) (a := fun i : σ ↦ inVariable ebar i) hconstant
    _ = (MvPowerSeries.subst (fun i : σ ↦ inVariable ebar i)
          (H'.truncTotal k).toMvPowerSeries).truncTotal k := by
      rw [htrunc]
    _ = (MvPowerSeries.subst (fun i : σ ↦ inVariable ebar i) H').truncTotal k := by
      exact
        (MvPowerSeries.truncTotal_subst_eq_truncTotal_truncTotal_subst
          (f := H') (a := fun i : σ ↦ inVariable ebar i) hconstant).symm

theorem coeff_defect_eq_of_coeff_eq_degree_le
    (e ebar : LubinTateSeries F π)
    {H H' : MvPowerSeries σ F.valuationSubring}
    (hH : MvPowerSeries.constantCoeff H = 0)
    (hH' : MvPowerSeries.constantCoeff H' = 0)
    {m : ℕ}
    (hcoeff : ∀ q : σ →₀ ℕ, q.degree ≤ m →
      MvPowerSeries.coeff q H = MvPowerSeries.coeff q H')
    {d : σ →₀ ℕ} (hd : d.degree ≤ m) :
    MvPowerSeries.coeff d (defect e ebar H) =
      MvPowerSeries.coeff d (defect e ebar H') := by
  let k := m + 1
  have htrunc : H.truncTotal k = H'.truncTotal k := by
    exact
      (truncTotal_succ_eq_iff_coeff_eq_degree_le
        (H := H) (H' := H') m).2 hcoeff
  have hleft :
      (PowerSeries.subst H e.toPowerSeries).truncTotal k =
        (PowerSeries.subst H' e.toPowerSeries).truncTotal k :=
    truncTotal_powerSeries_subst_eq_of_truncTotal_eq
      e hH hH' htrunc
  have hright :
      (MvPowerSeries.subst (fun i : σ ↦ inVariable ebar i) H).truncTotal k =
        (MvPowerSeries.subst
          (fun i : σ ↦ inVariable ebar i) H').truncTotal k :=
    truncTotal_inVariables_subst_eq_of_truncTotal_eq ebar htrunc
  have hdefect :
      (defect e ebar H).truncTotal k =
        (defect e ebar H').truncTotal k := by
    calc
      (defect e ebar H).truncTotal k =
          (PowerSeries.subst H e.toPowerSeries).truncTotal k -
            (MvPowerSeries.subst
              (fun i : σ ↦ inVariable ebar i) H).truncTotal k := by
        rw [defect, map_sub]
      _ = (PowerSeries.subst H' e.toPowerSeries).truncTotal k -
            (MvPowerSeries.subst
              (fun i : σ ↦ inVariable ebar i) H').truncTotal k := by
        rw [hleft, hright]
      _ = (defect e ebar H').truncTotal k := by
        rw [defect, map_sub]
  have hd' : d.degree < k := by
    dsimp only [k]
    exact Nat.lt_succ_iff.mpr hd
  calc
    MvPowerSeries.coeff d (defect e ebar H) =
        ((defect e ebar H).truncTotal k).coeff d :=
      (MvPowerSeries.coeff_truncTotal (defect e ebar H) hd').symm
    _ = ((defect e ebar H').truncTotal k).coeff d := by
      rw [hdefect]
    _ = MvPowerSeries.coeff d (defect e ebar H') :=
      MvPowerSeries.coeff_truncTotal (defect e ebar H') hd'

private theorem degree_le_order_monomial_stabilization
    {R : Type*} [CommRing R] {τ : Type*}
    (d : τ →₀ ℕ) (c : R) :
    (d.degree : ℕ∞) ≤ (MvPowerSeries.monomial d c).order := by
  classical
  by_cases hc : c = 0
  · simp [hc]
  · rw [MvPowerSeries.order_monomial_of_ne_zero hc]

private theorem natCast_le_order_pow_of_one_le_order_stabilization
    {R : Type*} [CommRing R] {τ : Type*}
    (f : MvPowerSeries τ R) (n : ℕ)
    (hf : (1 : ℕ∞) ≤ f.order) :
    (n : ℕ∞) ≤ (f ^ n).order := by
  calc
    (n : ℕ∞) = n • (1 : ℕ∞) := by simp
    _ ≤ n • f.order := nsmul_le_nsmul_right hf n
    _ ≤ (f ^ n).order := MvPowerSeries.le_order_pow n

private theorem le_order_finset_sum_stabilization
    {R : Type*} [CommRing R] {τ ι : Type*}
    {s : Finset ι} {f : ι → MvPowerSeries τ R} {m : ℕ∞}
    (h : ∀ i ∈ s, m ≤ (f i).order) :
    m ≤ (∑ i ∈ s, f i).order := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact
        (le_min
          (h i (Finset.mem_insert_self i s))
          (ih fun j hj => h j (Finset.mem_insert_of_mem hj))).trans
        MvPowerSeries.min_order_le_add

private theorem natCast_sum_le_order_finset_prod_pow_stabilization
    {R : Type*} [CommRing R] {τ ι : Type*}
    {s : Finset ι} (f : ι → MvPowerSeries τ R) (n : ι → ℕ)
    (hf : ∀ i ∈ s, (1 : ℕ∞) ≤ (f i).order) :
    ((∑ i ∈ s, n i : ℕ) : ℕ∞) ≤
      (∏ i ∈ s, (f i) ^ n i).order := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi]
      calc
        ((n i + ∑ j ∈ s, n j : ℕ) : ℕ∞) =
            (n i : ℕ∞) + ((∑ j ∈ s, n j : ℕ) : ℕ∞) := by
          norm_cast
        _ ≤ ((f i) ^ n i).order +
            (∏ j ∈ s, (f j) ^ n j).order := add_le_add
            (natCast_le_order_pow_of_one_le_order_stabilization
              (f i) (n i) (hf i (Finset.mem_insert_self i s)))
            (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))
        _ ≤ ((f i) ^ n i * ∏ j ∈ s, (f j) ^ n j).order :=
          MvPowerSeries.le_order_mul

private theorem order_sub_add_pred_le_order_pow_sub_pow_stabilization
    {R : Type*} [CommRing R] {τ : Type*}
    (f g : MvPowerSeries τ R)
    (hf : (1 : ℕ∞) ≤ f.order)
    (hg : (1 : ℕ∞) ≤ g.order)
    (n : ℕ) :
    (f - g).order + ((n - 1 : ℕ) : ℕ∞) ≤
      (f ^ n - g ^ n).order := by
  let q :=
    ∑ i ∈ Finset.range n, f ^ i * g ^ (n - 1 - i)
  have hq : ((n - 1 : ℕ) : ℕ∞) ≤ q.order := by
    apply le_order_finset_sum_stabilization
    intro i hi
    have hi' : i < n := Finset.mem_range.mp hi
    calc
      ((n - 1 : ℕ) : ℕ∞) =
          (i : ℕ∞) + ((n - 1 - i : ℕ) : ℕ∞) := by
        norm_cast
        omega
      _ ≤ (f ^ i).order + (g ^ (n - 1 - i)).order := add_le_add
          (natCast_le_order_pow_of_one_le_order_stabilization f i hf)
          (natCast_le_order_pow_of_one_le_order_stabilization
            g (n - 1 - i) hg)
      _ ≤ (f ^ i * g ^ (n - 1 - i)).order :=
        MvPowerSeries.le_order_mul
  have hfactor :
      (f - g) * q = f ^ n - g ^ n := by
    exact (Commute.all f g).mul_geom_sum₂ n
  calc
    (f - g).order + ((n - 1 : ℕ) : ℕ∞) ≤
        (f - g).order + q.order := add_le_add_right hq _
    _ ≤ ((f - g) * q).order :=
      MvPowerSeries.le_order_mul
    _ = (f ^ n - g ^ n).order :=
      congrArg (fun h : MvPowerSeries τ R => h.order) hfactor

private theorem natCast_sum_add_one_le_order_prod_pow_sub_prod_pow_stabilization
    {R : Type*} [CommRing R] {τ ι : Type*}
    {s : Finset ι}
    (f g : ι → MvPowerSeries τ R) (n : ι → ℕ)
    (hn : ∀ i ∈ s, n i ≠ 0)
    (hf : ∀ i ∈ s, (1 : ℕ∞) ≤ (f i).order)
    (hg : ∀ i ∈ s, (1 : ℕ∞) ≤ (g i).order)
    (hfg : ∀ i ∈ s, (2 : ℕ∞) ≤ (f i - g i).order) :
    (((∑ i ∈ s, n i) + 1 : ℕ) : ℕ∞) ≤
      ((∏ i ∈ s, (f i) ^ n i) -
        ∏ i ∈ s, (g i) ^ n i).order := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      have hni : n i ≠ 0 :=
        hn i (Finset.mem_insert_self i s)
      have hpowDifference :
          ((n i + 1 : ℕ) : ℕ∞) ≤
            ((f i) ^ n i - (g i) ^ n i).order := by
        calc
          ((n i + 1 : ℕ) : ℕ∞) =
              (2 : ℕ∞) + ((n i - 1 : ℕ) : ℕ∞) := by
            norm_cast
            omega
          _ ≤ (f i - g i).order +
              ((n i - 1 : ℕ) : ℕ∞) := add_le_add_left
              (hfg i (Finset.mem_insert_self i s)) _
          _ ≤ ((f i) ^ n i - (g i) ^ n i).order :=
            order_sub_add_pred_le_order_pow_sub_pow_stabilization
              (f i) (g i)
              (hf i (Finset.mem_insert_self i s))
              (hg i (Finset.mem_insert_self i s))
              (n i)
      have hprodF :
          ((∑ j ∈ s, n j : ℕ) : ℕ∞) ≤
            (∏ j ∈ s, (f j) ^ n j).order :=
        natCast_sum_le_order_finset_prod_pow_stabilization f n
          (fun j hj => hf j (Finset.mem_insert_of_mem hj))
      have hpowG :
          (n i : ℕ∞) ≤ ((g i) ^ n i).order :=
        natCast_le_order_pow_of_one_le_order_stabilization
          (g i) (n i) (hg i (Finset.mem_insert_self i s))
      have hprodDifference :
          (((∑ j ∈ s, n j) + 1 : ℕ) : ℕ∞) ≤
            ((∏ j ∈ s, (f j) ^ n j) -
              ∏ j ∈ s, (g j) ^ n j).order :=
        ih
          (fun j hj => hn j (Finset.mem_insert_of_mem hj))
          (fun j hj => hf j (Finset.mem_insert_of_mem hj))
          (fun j hj => hg j (Finset.mem_insert_of_mem hj))
          (fun j hj => hfg j (Finset.mem_insert_of_mem hj))
      have hleft :
          (((n i + ∑ j ∈ s, n j) + 1 : ℕ) : ℕ∞) ≤
            (((f i) ^ n i - (g i) ^ n i) *
              ∏ j ∈ s, (f j) ^ n j).order := by
        calc
          (((n i + ∑ j ∈ s, n j) + 1 : ℕ) : ℕ∞) =
              ((n i + 1 : ℕ) : ℕ∞) +
                ((∑ j ∈ s, n j : ℕ) : ℕ∞) := by
            norm_cast
            omega
          _ ≤ ((f i) ^ n i - (g i) ^ n i).order +
              (∏ j ∈ s, (f j) ^ n j).order := add_le_add hpowDifference hprodF
          _ ≤ (((f i) ^ n i - (g i) ^ n i) *
              ∏ j ∈ s, (f j) ^ n j).order :=
            MvPowerSeries.le_order_mul
      have hright :
          (((n i + ∑ j ∈ s, n j) + 1 : ℕ) : ℕ∞) ≤
            ((g i) ^ n i *
              ((∏ j ∈ s, (f j) ^ n j) -
                ∏ j ∈ s, (g j) ^ n j)).order := by
        calc
          (((n i + ∑ j ∈ s, n j) + 1 : ℕ) : ℕ∞) =
              (n i : ℕ∞) +
                (((∑ j ∈ s, n j) + 1 : ℕ) : ℕ∞) := by
            norm_cast
          _ ≤ ((g i) ^ n i).order +
              ((∏ j ∈ s, (f j) ^ n j) -
                ∏ j ∈ s, (g j) ^ n j).order := add_le_add hpowG hprodDifference
          _ ≤ ((g i) ^ n i *
              ((∏ j ∈ s, (f j) ^ n j) -
                ∏ j ∈ s, (g j) ^ n j)).order :=
            MvPowerSeries.le_order_mul
      rw [Finset.sum_insert hi, Finset.prod_insert hi,
        Finset.prod_insert hi]
      rw [show
        (f i) ^ n i * (∏ j ∈ s, (f j) ^ n j) -
            (g i) ^ n i * (∏ j ∈ s, (g j) ^ n j) =
          ((f i) ^ n i - (g i) ^ n i) *
              (∏ j ∈ s, (f j) ^ n j) +
            (g i) ^ n i *
              ((∏ j ∈ s, (f j) ^ n j) -
                ∏ j ∈ s, (g j) ^ n j) by ring]
      exact
        (le_min hleft hright).trans
          MvPowerSeries.min_order_le_add

private noncomputable def linearInVariableStabilization
    (π : F.valuationSubring) (i : σ) :
    MvPowerSeries σ F.valuationSubring :=
  MvPowerSeries.C π * MvPowerSeries.X i

omit [Fintype σ] in
private theorem linearInVariableStabilization_constantCoeff
    (π : F.valuationSubring) (i : σ) :
    MvPowerSeries.constantCoeff
        (linearInVariableStabilization π i) = 0 := by
  rw [linearInVariableStabilization, map_mul,
    MvPowerSeries.constantCoeff_C,
    ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
    MvPowerSeries.coeff_zero_X, mul_zero]

private theorem linearInVariableStabilization_hasSubst
    (π : F.valuationSubring) :
    MvPowerSeries.HasSubst
      (linearInVariableStabilization (σ := σ) π) :=
  MvPowerSeries.hasSubst_of_constantCoeff_zero
    (linearInVariableStabilization_constantCoeff π)

omit [Fintype σ] in
private theorem one_le_order_inVariable_stabilization
    (ebar : LubinTateSeries F π) (i : σ) :
    (1 : ℕ∞) ≤ (inVariable ebar i).order :=
  MvPowerSeries.one_le_order_iff_constCoeff_eq_zero.mpr
    (constantCoeff_inVariable ebar i)

omit [Fintype σ] in
private theorem one_le_order_linearInVariableStabilization
    (π : F.valuationSubring) (i : σ) :
    (1 : ℕ∞) ≤ (linearInVariableStabilization π i).order :=
  MvPowerSeries.one_le_order_iff_constCoeff_eq_zero.mpr
    (linearInVariableStabilization_constantCoeff π i)

omit [Fintype σ] in
private theorem two_le_order_inVariable_sub_linearInVariableStabilization
    (ebar : LubinTateSeries F π) (i : σ) :
    (2 : ℕ∞) ≤
      (inVariable ebar i -
        linearInVariableStabilization π i).order := by
  classical
  apply MvPowerSeries.nat_le_order
  intro d hd
  rw [map_sub]
  by_cases hdi : d = Finsupp.single i (d i)
  · by_cases hzero : d i = 0
    · have hd0 : d = 0 := by
        rw [hdi, hzero]
        simp
      subst d
      simp [inVariable, linearInVariableStabilization,
        PowerSeries.coeff_subst_single,
        LubinTateSeries.constantCoeff_eq_zero]
    · have hone : d i = 1 := by
        have hdegree : d.degree = d i := by
          simpa only [Finsupp.degree_single] using
            congrArg Finsupp.degree hdi
        have hlt : d i < 2 := by
          rw [← hdegree]
          exact hd
        omega
      have hd1 : d = Finsupp.single i 1 := by
        rw [hdi, hone]
      subst d
      simp [inVariable, linearInVariableStabilization,
        PowerSeries.coeff_subst_single,
        LubinTateSeries.coeff_one_eq_uniformizer]
  · have hsingle : d ≠ Finsupp.single i 1 := by
      intro h
      apply hdi
      rw [h]
      simp
    have hX :
        MvPowerSeries.coeff d
          (MvPowerSeries.X i :
            MvPowerSeries σ F.valuationSubring) = 0 := by
      rw [MvPowerSeries.coeff_X, ite_eq_right hsingle]
    simp [inVariable, linearInVariableStabilization,
      PowerSeries.coeff_subst_single, hdi, hX]

private theorem degree_add_one_le_order_subst_monomial_sub_linear_stabilization
    (ebar : LubinTateSeries F π)
    (d : σ →₀ ℕ) (c : F.valuationSubring) :
    ((d.degree + 1 : ℕ) : ℕ∞) ≤
      (MvPowerSeries.subst (fun i : σ => inVariable ebar i)
          (MvPowerSeries.monomial d c) -
        MvPowerSeries.subst
          (linearInVariableStabilization (σ := σ) π)
          (MvPowerSeries.monomial d c)).order := by
  have hprod :
      ((d.degree + 1 : ℕ) : ℕ∞) ≤
        (d.prod (fun i n => (inVariable ebar i) ^ n) -
          d.prod (fun i n =>
            (linearInVariableStabilization π i) ^ n)).order := by
    simpa only [Finsupp.prod, Finsupp.degree_apply] using
      natCast_sum_add_one_le_order_prod_pow_sub_prod_pow_stabilization
        (s := d.support)
        (fun i : σ => inVariable ebar i)
        (linearInVariableStabilization (σ := σ) π)
        (fun i => d i)
        (fun i hi => Finsupp.mem_support_iff.mp hi)
        (fun i _ => one_le_order_inVariable_stabilization ebar i)
        (fun i _ =>
          one_le_order_linearInVariableStabilization π i)
        (fun i _ =>
          two_le_order_inVariable_sub_linearInVariableStabilization
            ebar i)
  rw [
    MvPowerSeries.subst_monomial
      (inVariable_hasSubst ebar) d c,
    MvPowerSeries.subst_monomial
      (linearInVariableStabilization_hasSubst (σ := σ) π) d c,
    ← MvPowerSeries.c_eq_algebraMap]
  rw [show
    MvPowerSeries.C c *
          d.prod (fun i n => (inVariable ebar i) ^ n) -
        MvPowerSeries.C c *
          d.prod (fun i n =>
            (linearInVariableStabilization π i) ^ n) =
      c •
        (d.prod (fun i n => (inVariable ebar i) ^ n) -
          d.prod (fun i n =>
            (linearInVariableStabilization π i) ^ n)) by
    rw [MvPowerSeries.smul_eq_C_mul]
    ring]
  exact hprod.trans MvPowerSeries.le_order_smul

omit [Fintype σ] in
private theorem coeff_subst_linearInVariableStabilization_monomial
    (q d : σ →₀ ℕ) (c : F.valuationSubring) :
    MvPowerSeries.coeff q
        (MvPowerSeries.subst
          (linearInVariableStabilization (σ := σ) π)
          (MvPowerSeries.monomial d c)) =
      if q = d then π ^ d.degree * c else 0 := by
  have hlinear :
      (Function.const σ π •
          (MvPowerSeries.X :
            σ → MvPowerSeries σ F.valuationSubring)) =
        linearInVariableStabilization (σ := σ) π := by
    funext i
    simp [linearInVariableStabilization, Pi.smul_apply',
      MvPowerSeries.smul_eq_C_mul]
  rw [← hlinear, ← MvPowerSeries.rescale_eq_subst,
    MvPowerSeries.coeff_rescale]
  by_cases hqd : q = d
  · subst q
    rw [MvPowerSeries.coeff_monomial_same, ite_eq_left rfl]
    simp only [Finsupp.prod, Function.const_apply,
      Finset.prod_pow_eq_pow_sum, Finsupp.degree_apply]
  · rw [MvPowerSeries.coeff_monomial_ne hqd, mul_zero,
      ite_eq_right hqd]

private theorem coeff_subst_inVariables_monomial_of_degree_le
    (ebar : LubinTateSeries F π)
    (q d : σ →₀ ℕ) (hq : q.degree ≤ d.degree)
    (c : F.valuationSubring) :
    MvPowerSeries.coeff q
        (MvPowerSeries.subst (fun i : σ => inVariable ebar i)
          (MvPowerSeries.monomial d c)) =
      if q = d then π ^ d.degree * c else 0 := by
  have horder :=
    degree_add_one_le_order_subst_monomial_sub_linear_stabilization
      ebar d c
  have hlt :
      (q.degree : ℕ∞) <
        (MvPowerSeries.subst (fun i : σ => inVariable ebar i)
            (MvPowerSeries.monomial d c) -
          MvPowerSeries.subst
            (linearInVariableStabilization (σ := σ) π)
            (MvPowerSeries.monomial d c)).order :=
    by
      have hqNat : q.degree < d.degree + 1 :=
        Nat.lt_succ_of_le hq
      have hqCast :
          (q.degree : ℕ∞) < ((d.degree + 1 : ℕ) : ℕ∞) := by
        exact_mod_cast hqNat
      exact hqCast.trans_le horder
  have hcoeff :=
    MvPowerSeries.coeff_of_lt_order hlt
  rw [map_sub, sub_eq_zero] at hcoeff
  rw [hcoeff,
    coeff_subst_linearInVariableStabilization_monomial]

private theorem coeff_subst_inVariables_add_monomial_of_degree_le
    (ebar : LubinTateSeries F π)
    (H : MvPowerSeries σ F.valuationSubring)
    (q d : σ →₀ ℕ) (hq : q.degree ≤ d.degree)
    (c : F.valuationSubring) :
    MvPowerSeries.coeff q
        (MvPowerSeries.subst (fun i : σ => inVariable ebar i)
          (H + MvPowerSeries.monomial d c)) =
      MvPowerSeries.coeff q
          (MvPowerSeries.subst (fun i : σ => inVariable ebar i) H) +
        if q = d then π ^ d.degree * c else 0 := by
  rw [
    MvPowerSeries.subst_add (inVariable_hasSubst ebar),
    map_add,
    coeff_subst_inVariables_monomial_of_degree_le ebar q d hq c]

private theorem constantCoeff_monomial_eq_zero_stabilization
    {R : Type*} [CommRing R] {τ : Type*}
    {d : τ →₀ ℕ} (hd : d ≠ 0) (c : R) :
    MvPowerSeries.constantCoeff (MvPowerSeries.monomial d c) = 0 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
    MvPowerSeries.coeff_monomial_ne]
  exact Ne.symm hd

private theorem coeff_pow_add_monomial_sub_pow_of_degree_le
    {R : Type*} [CommRing R] {τ : Type*}
    {H : MvPowerSeries τ R}
    (hH : MvPowerSeries.constantCoeff H = 0)
    (q d : τ →₀ ℕ) (hq : q.degree ≤ d.degree)
    (hd : 1 ≤ d.degree) (c : R) (n : ℕ) :
    MvPowerSeries.coeff q
        ((H + MvPowerSeries.monomial d c) ^ n - H ^ n) =
      if n = 1 then (if q = d then c else 0) else 0 := by
  classical
  have hd0 : d ≠ 0 := by
    intro h
    subst d
    simp at hd
  by_cases hn : n = 1
  · subst n
    simp [MvPowerSeries.coeff_monomial]
  · rcases n with _ | n
    · simp
    · have hn0 : n ≠ 0 := by
        intro h
        apply hn
        omega
      let M := MvPowerSeries.monomial d c
      let A := H + M
      have hMconstant :
          MvPowerSeries.constantCoeff M = 0 :=
        constantCoeff_monomial_eq_zero_stabilization hd0 c
      have hAconstant :
          MvPowerSeries.constantCoeff A = 0 := by
        simp [A, hH, hMconstant]
      have hHorder : (1 : ℕ∞) ≤ H.order :=
        MvPowerSeries.one_le_order_iff_constCoeff_eq_zero.mpr hH
      have hAorder : (1 : ℕ∞) ≤ A.order :=
        MvPowerSeries.one_le_order_iff_constCoeff_eq_zero.mpr hAconstant
      have hpow :
          M.order + (n : ℕ∞) ≤
            (A ^ (n + 1) - H ^ (n + 1)).order := by
        simpa [A, M, add_sub_cancel_left] using
          order_sub_add_pred_le_order_pow_sub_pow_stabilization
            A H hAorder hHorder (n + 1)
      have hdegree : (d.degree : ℕ∞) ≤ M.order :=
        degree_le_order_monomial_stabilization d c
      have hn' : (1 : ℕ∞) ≤ (n : ℕ∞) := by
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn0
      have horder :
          ((d.degree + 1 : ℕ) : ℕ∞) ≤
            (A ^ (n + 1) - H ^ (n + 1)).order := by
        calc
          ((d.degree + 1 : ℕ) : ℕ∞) =
              (d.degree : ℕ∞) + 1 := by norm_cast
          _ ≤ M.order + (n : ℕ∞) := add_le_add hdegree hn'
          _ ≤ (A ^ (n + 1) - H ^ (n + 1)).order :=
            hpow
      have hlt :
          (q.degree : ℕ∞) <
            (A ^ (n + 1) - H ^ (n + 1)).order :=
        by
          have hqNat : q.degree < d.degree + 1 :=
            Nat.lt_succ_of_le hq
          have hqCast :
              (q.degree : ℕ∞) <
                ((d.degree + 1 : ℕ) : ℕ∞) := by
            exact_mod_cast hqNat
          exact hqCast.trans_le horder
      have hzero := MvPowerSeries.coeff_of_lt_order hlt
      simpa [A, M, hn, hn0] using hzero

private theorem coeff_pow_add_monomial_of_degree_le
    {R : Type*} [CommRing R] {τ : Type*}
    {H : MvPowerSeries τ R}
    (hH : MvPowerSeries.constantCoeff H = 0)
    (q d : τ →₀ ℕ) (hq : q.degree ≤ d.degree)
    (hd : 1 ≤ d.degree) (c : R) (n : ℕ) :
    MvPowerSeries.coeff q
        ((H + MvPowerSeries.monomial d c) ^ n) =
      MvPowerSeries.coeff q (H ^ n) +
        if n = 1 then (if q = d then c else 0) else 0 := by
  have h :=
    coeff_pow_add_monomial_sub_pow_of_degree_le
      hH q d hq hd c n
  rw [map_sub, sub_eq_iff_eq_add] at h
  simpa [add_comm] using h

omit [Fintype σ] in
private theorem coeff_subst_lubinTateSeries_add_monomial_of_degree_le
    (e : LubinTateSeries F π)
    {H : MvPowerSeries σ F.valuationSubring}
    (hH : MvPowerSeries.constantCoeff H = 0)
    (q d : σ →₀ ℕ) (hq : q.degree ≤ d.degree)
    (hd : 1 ≤ d.degree) (c : F.valuationSubring) :
    MvPowerSeries.coeff q
        (PowerSeries.subst
          (H + MvPowerSeries.monomial d c)
          e.toPowerSeries) =
      MvPowerSeries.coeff q
          (PowerSeries.subst H e.toPowerSeries) +
        π * (if q = d then c else 0) := by
  have hd0 : d ≠ 0 := by
    intro h
    subst d
    simp at hd
  have hMconstant :
      MvPowerSeries.constantCoeff
          (MvPowerSeries.monomial d c) = 0 :=
    constantCoeff_monomial_eq_zero_stabilization hd0 c
  have hnewSubst :
      PowerSeries.HasSubst
        (H + MvPowerSeries.monomial d c) :=
    PowerSeries.HasSubst.of_constantCoeff_zero (by
      simp [hH, hMconstant])
  have hHsubst : PowerSeries.HasSubst H :=
    PowerSeries.HasSubst.of_constantCoeff_zero hH
  let oldTerm : ℕ → F.valuationSubring := fun n =>
    PowerSeries.coeff n e.toPowerSeries •
      MvPowerSeries.coeff q (H ^ n)
  let deltaTerm : ℕ → F.valuationSubring := fun n =>
    PowerSeries.coeff n e.toPowerSeries •
      if n = 1 then (if q = d then c else 0) else 0
  have hold : Function.HasFiniteSupport oldTerm := by
    simpa only [oldTerm] using
      PowerSeries.coeff_subst_finite hHsubst e.toPowerSeries q
  have hdelta : Function.HasFiniteSupport deltaTerm := by
    rw [Function.HasFiniteSupport]
    refine (Set.finite_singleton 1).subset ?_
    intro n hn
    simp only [Function.mem_support] at hn
    simp only [Set.mem_singleton_iff]
    by_contra hne
    apply hn
    simp [deltaTerm, hne]
  rw [
    PowerSeries.coeff_subst hnewSubst e.toPowerSeries q,
    PowerSeries.coeff_subst hHsubst e.toPowerSeries q]
  calc
    ∑ᶠ n : ℕ,
        PowerSeries.coeff n e.toPowerSeries •
          MvPowerSeries.coeff q
            ((H + MvPowerSeries.monomial d c) ^ n) =
        (∑ᶠ n : ℕ, (oldTerm n + deltaTerm n)) := by
      apply finsum_congr
      intro n
      rw [coeff_pow_add_monomial_of_degree_le
        hH q d hq hd c n, smul_add]
    _ = (∑ᶠ n : ℕ, oldTerm n) +
        ∑ᶠ n : ℕ, deltaTerm n :=
      finsum_add_distrib hold hdelta
    _ = (∑ᶠ n : ℕ, oldTerm n) +
        PowerSeries.coeff 1 e.toPowerSeries *
          (if q = d then c else 0) := by
      congr 1
      rw [finsum_eq_single _ 1]
      · simp [deltaTerm, smul_eq_mul]
      · intro n hn
        simp [deltaTerm, hn]
    _ = (∑ᶠ n : ℕ, oldTerm n) +
        π * (if q = d then c else 0) := by
      rw [LubinTateSeries.coeff_one_eq_uniformizer]

private theorem coeff_defect_add_monomial_eq_of_degree_le_constantCoeff
    (e ebar : LubinTateSeries F π)
    {H : MvPowerSeries σ F.valuationSubring}
    (hH : MvPowerSeries.constantCoeff H = 0)
    (q d : σ →₀ ℕ) (hq : q.degree ≤ d.degree)
    (hd : 1 ≤ d.degree) (c : F.valuationSubring) :
    MvPowerSeries.coeff q
        (defect e ebar (H + MvPowerSeries.monomial d c)) =
      MvPowerSeries.coeff q (defect e ebar H) +
        if q = d then
          π * ((1 - π ^ (d.degree - 1)) * c)
        else 0 := by
  simp only [
    defect,
    map_sub,
    coeff_subst_lubinTateSeries_add_monomial_of_degree_le
      e hH q d hq hd c,
    coeff_subst_inVariables_add_monomial_of_degree_le
      ebar H q d hq c]
  by_cases hqd : q = d
  · subst q
    simp only [ite_eq_left]
    have hdegree : d.degree = (d.degree - 1) + 1 := by
      omega
    have hpow :
        π ^ d.degree = π * π ^ (d.degree - 1) := by
      calc
        π ^ d.degree =
            π ^ ((d.degree - 1) + 1) :=
          congrArg (fun n : ℕ => π ^ n) hdegree
        _ = π * π ^ (d.degree - 1) := by
          rw [pow_succ, mul_comm]
    rw [hpow]
    ring
  · simp [hqd]

theorem coeff_defect_add_monomial_eq_of_degree_le
    (e ebar : LubinTateSeries F π)
    {H : MvPowerSeries σ F.valuationSubring}
    {L : σ → F.valuationSubring} (hH : HasLinearTerm H L)
    (q d : σ →₀ ℕ) (hq : q.degree ≤ d.degree)
    (hd : 2 ≤ d.degree) (c : F.valuationSubring) :
    MvPowerSeries.coeff q
        (defect e ebar (H + MvPowerSeries.monomial d c)) =
      MvPowerSeries.coeff q (defect e ebar H) +
        if q = d then
          π * ((1 - π ^ (d.degree - 1)) * c)
        else 0 :=
  coeff_defect_add_monomial_eq_of_degree_le_constantCoeff
    e ebar hH.constantCoeff_eq_zero q d hq (by omega) c

private theorem linearForm_eq_sum_monomial_stabilization
    (L : σ → F.valuationSubring) :
    linearForm L =
      ∑ i, MvPowerSeries.monomial
        (Finsupp.single i 1) (L i) := by
  rw [linearForm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← MvPowerSeries.monomial_zero_eq_C_apply,
    MvPowerSeries.X_def,
    MvPowerSeries.monomial_mul_monomial]
  simp

private theorem coeff_defect_sum_linear_monomials_eq_zero
    (e ebar : LubinTateSeries F π)
    (L : σ → F.valuationSubring)
    (s : Finset σ) (q : σ →₀ ℕ) (hq : q.degree ≤ 1) :
    MvPowerSeries.coeff q
        (defect e ebar
          (∑ i ∈ s, MvPowerSeries.monomial
            (Finsupp.single i 1) (L i))) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      have hleft :
          PowerSeries.subst
            (0 : MvPowerSeries σ F.valuationSubring)
            e.toPowerSeries = 0 :=
        PowerSeries.subst_zero_of_constantCoeff_zero
          e.constantCoeff_eq_zero
      have hright :
          MvPowerSeries.subst
            (fun i : σ => inVariable ebar i)
            (0 : MvPowerSeries σ F.valuationSubring) = 0 := by
        rw [← MvPowerSeries.substAlgHom_apply
          (inVariable_hasSubst ebar), map_zero]
      simp [defect, hleft, hright]
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi, add_comm]
      have hconstant :
          MvPowerSeries.constantCoeff
            (∑ j ∈ s, MvPowerSeries.monomial
              (Finsupp.single j 1) (L j)) = 0 := by
        rw [map_sum]
        apply Finset.sum_eq_zero
        intro j _
        exact
          constantCoeff_monomial_eq_zero_stabilization
            (Finsupp.single_ne_zero.mpr one_ne_zero) (L j)
      have hq' :
          q.degree ≤ (Finsupp.single i 1).degree := by
        simpa only [Finsupp.degree_single] using hq
      rw [
        coeff_defect_add_monomial_eq_of_degree_le_constantCoeff
          e ebar hconstant q (Finsupp.single i 1) hq'
          (by simp) (L i),
        ih]
      simp

private theorem coeff_defect_linearForm_eq_zero_of_degree_le_one
    (e ebar : LubinTateSeries F π)
    (L : σ → F.valuationSubring)
    (q : σ →₀ ℕ) (hq : q.degree ≤ 1) :
    MvPowerSeries.coeff q (defect e ebar (linearForm L)) = 0 := by
  rw [linearForm_eq_sum_monomial_stabilization]
  simpa using
    coeff_defect_sum_linear_monomials_eq_zero
      e ebar L Finset.univ q hq

theorem two_le_order_defect
    (e ebar : LubinTateSeries F π)
    {H : MvPowerSeries σ F.valuationSubring}
    {L : σ → F.valuationSubring} (hH : HasLinearTerm H L) :
    (2 : ℕ∞) ≤ (defect e ebar H).order := by
  classical
  apply MvPowerSeries.nat_le_order
  intro q hq
  have hqle : q.degree ≤ 1 :=
    Nat.le_of_lt_succ (by simpa using hq)
  have hcoeff :
      ∀ r : σ →₀ ℕ, r.degree ≤ 1 →
        MvPowerSeries.coeff r H =
          MvPowerSeries.coeff r (linearForm L) := by
    intro r hr
    have hlt :
        (r.degree : ℕ∞) < (H - linearForm L).order :=
      by
        have hrNat : r.degree < 2 := Nat.lt_succ_of_le hr
        have hrCast : (r.degree : ℕ∞) < (2 : ℕ∞) := by
          exact_mod_cast hrNat
        exact hrCast.trans_le hH
    have hzero := MvPowerSeries.coeff_of_lt_order hlt
    rw [map_sub, sub_eq_zero] at hzero
    exact hzero
  have hdefect :
      MvPowerSeries.coeff q (defect e ebar H) =
        MvPowerSeries.coeff q
          (defect e ebar (linearForm L)) :=
    coeff_defect_eq_of_coeff_eq_degree_le
      e ebar hH.constantCoeff_eq_zero
      (constantCoeff_linearForm L)
      (m := 1) hcoeff hqle
  rw [hdefect]
  exact
    coeff_defect_linearForm_eq_zero_of_degree_le_one
      e ebar L q hqle

end SameUniformizer
end LubinTate

end
end


-- ValuedFieldTheory.Valuation.Topology.AdicContractingFixedPoint
section
namespace IsAdicComplete

variable {R : Type*} [CommRing R]

private def contractingApproximation
    (T : R →+ R) (b : R) : ℕ → R
  | 0 => 0
  | n + 1 => b + T (contractingApproximation T b n)

private theorem contractingApproximation_succ
    (T : R →+ R) (b : R) (n : ℕ) :
    contractingApproximation T b (n + 1) =
      b + T (contractingApproximation T b n) :=
  rfl

private theorem ideal_smul_top_eq_self (J : Ideal R) :
    J • (⊤ : Submodule R R) = (J : Submodule R R) := by
  rw [Ideal.smul_top_eq_map, Algebra.algebraMap_self, Ideal.map_id,
    Submodule.restrictScalars_self]

private theorem map_smodEq_pow_succ
    (I : Ideal R) (T : R →+ R)
    (hT : ∀ (n : ℕ) {x : R}, x ∈ I ^ n → T x ∈ I ^ (n + 1))
    (n : ℕ) {x y : R}
    (hxy : x ≡ y [SMOD (I ^ n : Ideal R)]) :
    T x ≡ T y [SMOD (I ^ (n + 1) : Ideal R)] := by
  rw [SModEq.sub_mem, ← T.map_sub]
  exact hT n ((SModEq.sub_mem).1 hxy)

private theorem contractingApproximation_sub_mem_pow
    (I : Ideal R) (T : R →+ R)
    (hT : ∀ (n : ℕ) {x : R}, x ∈ I ^ n → T x ∈ I ^ (n + 1))
    (b : R) :
    ∀ n, contractingApproximation T b n -
      contractingApproximation T b (n + 1) ∈ I ^ n := by
  intro n
  induction n with
  | zero =>
      rw [pow_zero, Ideal.one_eq_top]
      exact (Submodule.mem_top :
        contractingApproximation T b 0 -
          contractingApproximation T b (0 + 1) ∈ (⊤ : Ideal R))
  | succ n ih =>
      simpa only [contractingApproximation_succ, add_sub_add_left_eq_sub, ← T.map_sub] using hT n ih

private theorem contractingApproximation_limit_is_fixed
    (I : Ideal R) [IsHausdorff I R]
    (T : R →+ R)
    (hT : ∀ (n : ℕ) {x : R}, x ∈ I ^ n → T x ∈ I ^ (n + 1))
    (b a : R)
    (ha : ∀ n, contractingApproximation T b n ≡
      a [SMOD (I ^ n : Ideal R)]) :
    a = b + T a := by
  apply (IsHausdorff.eq_iff_smodEq (I := I)).2
  intro n
  rw [ideal_smul_top_eq_self]
  have hpow :
      (I ^ (n + 1) : Ideal R) ≤ I ^ n :=
    Ideal.pow_le_pow_right (Nat.le_succ n)
  have haleft :
      a ≡ contractingApproximation T b (n + 1)
        [SMOD (I ^ n : Ideal R)] :=
    SModEq.mono hpow (ha (n + 1)).symm
  have hTcongr :
      T (contractingApproximation T b n) ≡ T a
        [SMOD (I ^ (n + 1) : Ideal R)] :=
    map_smodEq_pow_succ I T hT n (ha n)
  have haright :
      contractingApproximation T b (n + 1) ≡ b + T a
        [SMOD (I ^ n : Ideal R)] := by
    apply SModEq.mono hpow
    simpa only [contractingApproximation_succ] using
      SModEq.add
        (SModEq.rfl :
          b ≡ b [SMOD (I ^ (n + 1) : Ideal R)])
        hTcongr
  exact haleft.trans haright

private theorem eq_of_eq_add_of_maps_pow_succ
    (I : Ideal R) [IsHausdorff I R]
    (T : R →+ R)
    (hT : ∀ (n : ℕ) {x : R}, x ∈ I ^ n → T x ∈ I ^ (n + 1))
    (b : R) {x y : R}
    (hx : x = b + T x) (hy : y = b + T y) :
    x = y := by
  have hsub : ∀ n, x - y ∈ I ^ n := by
    intro n
    induction n with
    | zero =>
        rw [pow_zero, Ideal.one_eq_top]
        exact (Submodule.mem_top : x - y ∈ (⊤ : Ideal R))
    | succ n ih =>
        rw [hx, hy, add_sub_add_left_eq_sub, ← T.map_sub]
        exact hT n ih
  apply (IsHausdorff.eq_iff_smodEq (I := I)).2
  intro n
  rw [ideal_smul_top_eq_self, SModEq.sub_mem]
  exact hsub n

theorem existsUnique_eq_add_of_maps_pow_succ
    (I : Ideal R) [IsAdicComplete I R]
    (T : R →+ R)
    (hT : ∀ (n : ℕ) {x : R}, x ∈ I ^ n → T x ∈ I ^ (n + 1))
    (b : R) :
    ∃! x : R, x = b + T x := by
  let x : ℕ → R := contractingApproximation T b
  have hcauchy : AdicCompletion.IsAdicCauchy I R x :=
    (AdicCompletion.isAdicCauchy_iff I R x).2 (by
      intro n
      rw [ideal_smul_top_eq_self, SModEq.sub_mem]
      simpa only [x] using contractingApproximation_sub_mem_pow I T hT b n)
  obtain ⟨a, ha⟩ :=
    (inferInstance : IsPrecomplete I R).prec hcauchy
  have ha' :
      ∀ n, x n ≡ a [SMOD (I ^ n : Ideal R)] := by
    intro n
    simpa only [ideal_smul_top_eq_self] using ha n
  have hfix : a = b + T a :=
    contractingApproximation_limit_is_fixed I T hT b a (by
      simpa only [x] using ha')
  refine ⟨a, hfix, ?_⟩
  intro y hy
  exact eq_of_eq_add_of_maps_pow_succ I T hT b hy hfix

end IsAdicComplete
end

