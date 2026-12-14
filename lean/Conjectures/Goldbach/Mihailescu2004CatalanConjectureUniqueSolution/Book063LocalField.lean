import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book059LocalField

-- ValuedFieldTheory.LocalField.Analytic.LogExpSeries.Homomorphisms
section
open Filter
open Polynomial
open scoped Topology
open scoped PowerSeries.WithPiTopology
noncomputable section

noncomputable local instance instanceHomomorphisms1PropDecidable :
    (a : Prop) → Decidable a := @Classical.propDecidable


universe u

open ValuationTheory.DiscreteValuationField
open LocalFieldTheory.DiscreteValuationField

namespace LocalFieldTheory.DiscreteValuationField
namespace MultiplicativeIntegerValuation

variable {K : Type u} [Field K]

noncomputable def principalUnitLogPartialSumOfWithZeroValuation
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    (u : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) 1)
    (hnK : ∀ n : ℕ, (((n + 1 : ℕ) : K) ≠ 0)) (N : ℕ) : K :=
  logOnePlusPartialSumField (principalUnitSubOneOfWithZeroValuation v u) hnK N

@[simp] theorem principalUnitLogPartialSum_zero_ofWithZeroValuation
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    (u : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) 1)
    (hnK : ∀ n : ℕ, (((n + 1 : ℕ) : K) ≠ 0)) :
    principalUnitLogPartialSumOfWithZeroValuation v u hnK 0 = 0 := by
  simp [principalUnitLogPartialSumOfWithZeroValuation]

@[simp] theorem principalUnitLogPartialSum_one_ofWithZeroValuation
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    (u : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) 1)
    (hnK : ∀ n : ℕ, (((n + 1 : ℕ) : K) ≠ 0)) :
    principalUnitLogPartialSumOfWithZeroValuation v u hnK 1 =
      principalUnitSubOneOfWithZeroValuation v u := by
  simp [principalUnitLogPartialSumOfWithZeroValuation]

@[simp] theorem principalUnitLogSeries_one_ofWithZeroValuation
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    (hnK : ∀ n : ℕ, (((n + 1 : ℕ) : K) ≠ 0)) :
    principalUnitLogSeriesOfWithZeroValuation v
        (1 : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) 1)
        hnK = 0 := by
  simp [principalUnitLogSeriesOfWithZeroValuation]

theorem principalUnitLogSeries_valuation_eq_subOne_of_inv_sub_one_lt
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    {p : ℕ} [Fact p.Prime]
    (u : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) 1)
    (hnK : ∀ n : ℕ, (((n + 1 : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n + 1 : ℕ) : K)) =
        WithZero.exp (-(padicValNat p (n + 1) : ℤ)))
    (hne : principalUnitSubOneOfWithZeroValuation v u ≠ 0)
    (hthreshold :
      1 / ((p : ℚ) - 1) <
        ((ofWithZeroValuation v).val
          (Units.mk0 (principalUnitSubOneOfWithZeroValuation v u) hne) :
          ℚ))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K) :
    v (principalUnitLogSeriesOfWithZeroValuation v u hnK) =
      v (principalUnitSubOneOfWithZeroValuation v u) := by
  have hvx :
      v (principalUnitSubOneOfWithZeroValuation v u) <
        (1 : WithZero (Multiplicative ℤ)) :=
    principalUnitSubOne_val_lt_one_ofWithZeroValuation v u
  simpa [principalUnitLogSeriesOfWithZeroValuation] using
    valuation_logOnePlusSeriesField_eq_self_of_inv_sub_one_lt
      (v := v) (p := p)
      (x := principalUnitSubOneOfWithZeroValuation v u) hne
      hnK hnval hvx hthreshold hcomplete

theorem principalUnitLogSeries_ne_zero_of_inv_sub_one_lt
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    {p : ℕ} [Fact p.Prime]
    (u : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) 1)
    (hnK : ∀ n : ℕ, (((n + 1 : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n + 1 : ℕ) : K)) =
        WithZero.exp (-(padicValNat p (n + 1) : ℤ)))
    (hne : principalUnitSubOneOfWithZeroValuation v u ≠ 0)
    (hthreshold :
      1 / ((p : ℚ) - 1) <
        ((ofWithZeroValuation v).val
          (Units.mk0 (principalUnitSubOneOfWithZeroValuation v u) hne) :
          ℚ))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K) :
    principalUnitLogSeriesOfWithZeroValuation v u hnK ≠ 0 := by
  intro hzero
  have hv :
      v (principalUnitLogSeriesOfWithZeroValuation v u hnK) =
        v (principalUnitSubOneOfWithZeroValuation v u) :=
    principalUnitLogSeries_valuation_eq_subOne_of_inv_sub_one_lt
      (v := v) (p := p) u hnK hnval hne hthreshold hcomplete
  rw [hzero, map_zero] at hv
  exact ((Valuation.ne_zero_iff v).2 hne) hv.symm

theorem principalUnitLogSeries_eq_zero_iff_subOne_eq_zero_of_inv_sub_one_lt
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    {p : ℕ} [Fact p.Prime]
    (u : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) 1)
    (hnK : ∀ n : ℕ, (((n + 1 : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n + 1 : ℕ) : K)) =
        WithZero.exp (-(padicValNat p (n + 1) : ℤ)))
    (hthreshold : ∀ hne : principalUnitSubOneOfWithZeroValuation v u ≠ 0,
      1 / ((p : ℚ) - 1) <
        ((ofWithZeroValuation v).val
          (Units.mk0 (principalUnitSubOneOfWithZeroValuation v u) hne) :
          ℚ))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K) :
    principalUnitLogSeriesOfWithZeroValuation v u hnK = 0 ↔
      principalUnitSubOneOfWithZeroValuation v u = 0 := by
  constructor
  · intro hlog
    by_contra hne
    exact
      (principalUnitLogSeries_ne_zero_of_inv_sub_one_lt
        (v := v) (p := p) u hnK hnval hne (hthreshold hne) hcomplete)
        hlog
  · intro hsub
    simp [principalUnitLogSeriesOfWithZeroValuation, hsub]

theorem principalUnitLogSeries_eq_zero_iff_eq_one_of_inv_sub_one_lt
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    {p : ℕ} [Fact p.Prime]
    (u : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) 1)
    (hnK : ∀ n : ℕ, (((n + 1 : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n + 1 : ℕ) : K)) =
        WithZero.exp (-(padicValNat p (n + 1) : ℤ)))
    (hthreshold : ∀ hne : principalUnitSubOneOfWithZeroValuation v u ≠ 0,
      1 / ((p : ℚ) - 1) <
        ((ofWithZeroValuation v).val
          (Units.mk0 (principalUnitSubOneOfWithZeroValuation v u) hne) :
          ℚ))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K) :
    principalUnitLogSeriesOfWithZeroValuation v u hnK = 0 ↔
      u = (1 : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) 1) := by
  rw [principalUnitLogSeries_eq_zero_iff_subOne_eq_zero_of_inv_sub_one_lt
    (v := v) (p := p) u hnK hnval hthreshold hcomplete]
  exact principalUnitSubOne_eq_zero_iff_ofWithZeroValuation v u

theorem principalUnitLogSeries_val_lt_exp_neg_one_of_subOne_val_lt_exp_neg_one
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    {p : ℕ} [Fact p.Prime]
    (u : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) 1)
    (hnK : ∀ n : ℕ, (((n + 1 : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n + 1 : ℕ) : K)) =
        WithZero.exp (-(padicValNat p (n + 1) : ℤ)))
    (hne : principalUnitSubOneOfWithZeroValuation v u ≠ 0)
    (hthreshold :
      1 / ((p : ℚ) - 1) <
        ((ofWithZeroValuation v).val
          (Units.mk0 (principalUnitSubOneOfWithZeroValuation v u) hne) :
          ℚ))
    (hsubExp :
      v (principalUnitSubOneOfWithZeroValuation v u) <
        WithZero.exp (-1 : ℤ))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K) :
    v (principalUnitLogSeriesOfWithZeroValuation v u hnK) <
      WithZero.exp (-1 : ℤ) := by
  have hv :
      v (principalUnitLogSeriesOfWithZeroValuation v u hnK) =
        v (principalUnitSubOneOfWithZeroValuation v u) :=
    principalUnitLogSeries_valuation_eq_subOne_of_inv_sub_one_lt
      (v := v) (p := p) u hnK hnval hne hthreshold hcomplete
  rw [hv]
  exact hsubExp

theorem principalUnitExpSeries_logSeries_eq_one_iff_eq_one_ofWithZeroValuation
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    {p : ℕ} [Fact p.Prime]
    (u : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) 1)
    (hnKexp : ∀ n : ℕ, (((n.factorial : ℕ) : K) ≠ 0))
    (hnvalExp : ∀ n : ℕ,
      v (((n.factorial : ℕ) : K)) =
        WithZero.exp (-(padicValNat p n.factorial : ℤ)))
    (hnKlog : ∀ n : ℕ, (((n + 1 : ℕ) : K) ≠ 0))
    (hnvalLog : ∀ n : ℕ,
      v (((n + 1 : ℕ) : K)) =
        WithZero.exp (-(padicValNat p (n + 1) : ℤ)))
    (hvlogExp :
      v (principalUnitLogSeriesOfWithZeroValuation v u hnKlog) <
        WithZero.exp (-1 : ℤ))
    (hthreshold : ∀ hne : principalUnitSubOneOfWithZeroValuation v u ≠ 0,
      1 / ((p : ℚ) - 1) <
        ((ofWithZeroValuation v).val
          (Units.mk0 (principalUnitSubOneOfWithZeroValuation v u) hne) :
          ℚ))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K) :
    principalUnitExpSeriesOfWithZeroValuation
        (v := v) (p := p)
        (principalUnitLogSeriesOfWithZeroValuation v u hnKlog)
        hnKexp hnvalExp hvlogExp hcomplete =
        (1 : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) 1) ↔
      u = (1 : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) 1) := by
  rw [principalUnitExpSeries_eq_one_iff_ofWithZeroValuation
    (v := v) (p := p)
    (x := principalUnitLogSeriesOfWithZeroValuation v u hnKlog)
    hnKexp hnvalExp hvlogExp hcomplete]
  exact
    principalUnitLogSeries_eq_zero_iff_eq_one_of_inv_sub_one_lt
      (v := v) (p := p) u hnKlog hnvalLog hthreshold hcomplete

theorem principalUnitLogSeries_expSeries_valuation_eq_self_ofWithZeroValuation
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    {p : ℕ} [Fact p.Prime] {x : K} (hx : x ≠ 0)
    (hnKexp : ∀ n : ℕ, (((n.factorial : ℕ) : K) ≠ 0))
    (hnvalExp : ∀ n : ℕ,
      v (((n.factorial : ℕ) : K)) =
        WithZero.exp (-(padicValNat p n.factorial : ℤ)))
    (hnKlog : ∀ n : ℕ, (((n + 1 : ℕ) : K) ≠ 0))
    (hnvalLog : ∀ n : ℕ,
      v (((n + 1 : ℕ) : K)) =
        WithZero.exp (-(padicValNat p (n + 1) : ℤ)))
    (hvx : v x < WithZero.exp (-1 : ℤ))
    (hthreshold :
      1 / ((p : ℚ) - 1) <
        ((ofWithZeroValuation v).val (Units.mk0 x hx) : ℚ))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K) :
    v (principalUnitLogSeriesOfWithZeroValuation v
      (principalUnitExpSeriesOfWithZeroValuation
        (v := v) (p := p) x hnKexp hnvalExp hvx hcomplete) hnKlog) =
      v x := by
  let u :=
    principalUnitExpSeriesOfWithZeroValuation
      (v := v) (p := p) x hnKexp hnvalExp hvx hcomplete
  have hne : principalUnitSubOneOfWithZeroValuation v u ≠ 0 := by
    dsimp [u]
    exact
      principalUnitSubOne_expSeries_ne_zero_ofWithZeroValuation
        (v := v) (p := p) (x := x) hx hnKexp hnvalExp hvx hcomplete
  have hthresholdSub :
      1 / ((p : ℚ) - 1) <
        ((ofWithZeroValuation v).val
          (Units.mk0 (principalUnitSubOneOfWithZeroValuation v u) hne) :
          ℚ) := by
    dsimp [u]
    exact
      principalUnitSubOne_expSeries_threshold_ofWithZeroValuation
        (v := v) (p := p) (x := x) hx hnKexp hnvalExp hvx hthreshold
        hcomplete hne
  have hvlog :
      v (principalUnitLogSeriesOfWithZeroValuation v u hnKlog) =
        v (principalUnitSubOneOfWithZeroValuation v u) :=
    principalUnitLogSeries_valuation_eq_subOne_of_inv_sub_one_lt
      (v := v) (p := p) u hnKlog hnvalLog hne hthresholdSub hcomplete
  have hvsub :
      v (principalUnitSubOneOfWithZeroValuation v u) = v x := by
    dsimp [u]
    exact
      principalUnitSubOne_expSeries_valuation_eq_self_ofWithZeroValuation
        (v := v) (p := p) (x := x) hx hnKexp hnvalExp hvx hcomplete
  exact hvlog.trans hvsub

theorem principalUnitLogSeries_expSeries_ne_zero_ofWithZeroValuation
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    {p : ℕ} [Fact p.Prime] {x : K} (hx : x ≠ 0)
    (hnKexp : ∀ n : ℕ, (((n.factorial : ℕ) : K) ≠ 0))
    (hnvalExp : ∀ n : ℕ,
      v (((n.factorial : ℕ) : K)) =
        WithZero.exp (-(padicValNat p n.factorial : ℤ)))
    (hnKlog : ∀ n : ℕ, (((n + 1 : ℕ) : K) ≠ 0))
    (hnvalLog : ∀ n : ℕ,
      v (((n + 1 : ℕ) : K)) =
        WithZero.exp (-(padicValNat p (n + 1) : ℤ)))
    (hvx : v x < WithZero.exp (-1 : ℤ))
    (hthreshold :
      1 / ((p : ℚ) - 1) <
        ((ofWithZeroValuation v).val (Units.mk0 x hx) : ℚ))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K) :
    principalUnitLogSeriesOfWithZeroValuation v
      (principalUnitExpSeriesOfWithZeroValuation
        (v := v) (p := p) x hnKexp hnvalExp hvx hcomplete) hnKlog ≠ 0 := by
  intro hzero
  have hv :
      v (principalUnitLogSeriesOfWithZeroValuation v
        (principalUnitExpSeriesOfWithZeroValuation
          (v := v) (p := p) x hnKexp hnvalExp hvx hcomplete) hnKlog) =
        v x :=
    principalUnitLogSeries_expSeries_valuation_eq_self_ofWithZeroValuation
      (v := v) (p := p) (x := x) hx hnKexp hnvalExp hnKlog hnvalLog
      hvx hthreshold hcomplete
  rw [hzero, map_zero] at hv
  exact ((Valuation.ne_zero_iff v).2 hx) hv.symm

theorem principalUnitLogSeries_expSeries_eq_zero_iff_ofWithZeroValuation
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    {p : ℕ} [Fact p.Prime] {x : K}
    (hnKexp : ∀ n : ℕ, (((n.factorial : ℕ) : K) ≠ 0))
    (hnvalExp : ∀ n : ℕ,
      v (((n.factorial : ℕ) : K)) =
        WithZero.exp (-(padicValNat p n.factorial : ℤ)))
    (hnKlog : ∀ n : ℕ, (((n + 1 : ℕ) : K) ≠ 0))
    (hnvalLog : ∀ n : ℕ,
      v (((n + 1 : ℕ) : K)) =
        WithZero.exp (-(padicValNat p (n + 1) : ℤ)))
    (hvx : v x < WithZero.exp (-1 : ℤ))
    (hthreshold : ∀ hx : x ≠ 0,
      1 / ((p : ℚ) - 1) <
        ((ofWithZeroValuation v).val (Units.mk0 x hx) : ℚ))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K) :
    principalUnitLogSeriesOfWithZeroValuation v
      (principalUnitExpSeriesOfWithZeroValuation
        (v := v) (p := p) x hnKexp hnvalExp hvx hcomplete) hnKlog = 0 ↔
      x = 0 := by
  constructor
  · intro hlog
    by_contra hx
    exact
      (principalUnitLogSeries_expSeries_ne_zero_ofWithZeroValuation
        (v := v) (p := p) (x := x) hx hnKexp hnvalExp hnKlog hnvalLog
        hvx (hthreshold hx) hcomplete) hlog
  · intro hx
    subst x
    have hExp :
        principalUnitExpSeriesOfWithZeroValuation
          (v := v) (p := p) (0 : K) hnKexp hnvalExp hvx hcomplete =
          (1 : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) 1) :=
      (principalUnitExpSeries_eq_one_iff_ofWithZeroValuation
        (v := v) (p := p) (x := (0 : K)) hnKexp hnvalExp hvx hcomplete).2 rfl
    simp [hExp]

theorem principalUnitLogSeries_mul_argument_ofWithZeroValuation
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    (u w : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) 1)
    (hnK : ∀ n : ℕ, (((n + 1 : ℕ) : K) ≠ 0)) :
    principalUnitLogSeriesOfWithZeroValuation v (u * w) hnK =
      logOnePlusSeriesFieldOfWithZeroValuation v
        (principalUnitSubOneOfWithZeroValuation v u +
          principalUnitSubOneOfWithZeroValuation v w +
            principalUnitSubOneOfWithZeroValuation v u *
              principalUnitSubOneOfWithZeroValuation v w) hnK := by
  simp [principalUnitLogSeriesOfWithZeroValuation,
    principalUnitSubOne_mul_ofWithZeroValuation]

theorem principalUnitLogPartialSum_mul_argument_ofWithZeroValuation
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    (u w : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) 1)
    (hnK : ∀ n : ℕ, (((n + 1 : ℕ) : K) ≠ 0)) (N : ℕ) :
    principalUnitLogPartialSumOfWithZeroValuation v (u * w) hnK N =
      logOnePlusPartialSumField
        (principalUnitSubOneOfWithZeroValuation v u +
          principalUnitSubOneOfWithZeroValuation v w +
            principalUnitSubOneOfWithZeroValuation v u *
              principalUnitSubOneOfWithZeroValuation v w) hnK N := by
  simp [principalUnitLogPartialSumOfWithZeroValuation,
    principalUnitSubOne_mul_ofWithZeroValuation]

theorem hasSum_principalUnitLogSeries_mul_argument_ofWithZeroValuation
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    {p : ℕ} [Fact p.Prime]
    (u w : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) 1)
    (hnK : ∀ n : ℕ, (((n + 1 : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n + 1 : ℕ) : K)) =
        WithZero.exp (-(padicValNat p (n + 1) : ℤ)))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K) :
    letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
    HasSum
      (fun n : ℕ =>
        signedLogSeriesTermField
          (principalUnitSubOneOfWithZeroValuation v u +
            principalUnitSubOneOfWithZeroValuation v w +
              principalUnitSubOneOfWithZeroValuation v u *
                principalUnitSubOneOfWithZeroValuation v w) hnK n)
      (principalUnitLogSeriesOfWithZeroValuation v (u * w) hnK) := by
  let : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  have hvu :
      v (principalUnitSubOneOfWithZeroValuation v u) <
        (1 : WithZero (Multiplicative ℤ)) :=
    principalUnitSubOne_val_lt_one_ofWithZeroValuation v u
  have hvw :
      v (principalUnitSubOneOfWithZeroValuation v w) <
        (1 : WithZero (Multiplicative ℤ)) :=
    principalUnitSubOne_val_lt_one_ofWithZeroValuation v w
  have hsum :=
    hasSum_signedLogSeriesTermField_logOnePlusSeriesField_mul_argument
      (v := v) (p := p)
      (principalUnitSubOneOfWithZeroValuation v u)
      (principalUnitSubOneOfWithZeroValuation v w)
      hnK hnval hvu hvw hcomplete
  simpa [principalUnitLogSeries_mul_argument_ofWithZeroValuation] using hsum

theorem tendsto_principalUnitLogPartialSum_mul_argument_ofWithZeroValuation
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    {p : ℕ} [Fact p.Prime]
    (u w : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) 1)
    (hnK : ∀ n : ℕ, (((n + 1 : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n + 1 : ℕ) : K)) =
        WithZero.exp (-(padicValNat p (n + 1) : ℤ)))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K) :
    letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
    Tendsto
      (fun N : ℕ =>
        logOnePlusPartialSumField
          (principalUnitSubOneOfWithZeroValuation v u +
            principalUnitSubOneOfWithZeroValuation v w +
              principalUnitSubOneOfWithZeroValuation v u *
                principalUnitSubOneOfWithZeroValuation v w) hnK N)
      atTop (𝓝 (principalUnitLogSeriesOfWithZeroValuation v (u * w) hnK)) := by
  let : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  have hsum :=
    hasSum_principalUnitLogSeries_mul_argument_ofWithZeroValuation
      (v := v) (p := p) u w hnK hnval hcomplete
  simpa [logOnePlusPartialSumField] using hsum.tendsto_sum_nat

theorem hasSum_principalUnitLogSeries_ofWithZeroValuation
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    {p : ℕ} [Fact p.Prime]
    (u : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) 1)
    (hnK : ∀ n : ℕ, (((n + 1 : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n + 1 : ℕ) : K)) =
        WithZero.exp (-(padicValNat p (n + 1) : ℤ)))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K) :
    letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
    HasSum
      (fun n : ℕ =>
        signedLogSeriesTermField
          (principalUnitSubOneOfWithZeroValuation v u) hnK n)
      (principalUnitLogSeriesOfWithZeroValuation v u hnK) := by
  let : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  have hvx :
      v (principalUnitSubOneOfWithZeroValuation v u) <
        (1 : WithZero (Multiplicative ℤ)) :=
    principalUnitSubOne_val_lt_one_ofWithZeroValuation v u
  simpa [principalUnitLogSeriesOfWithZeroValuation] using
    hasSum_signedLogSeriesTermField_logOnePlusSeriesField_ofWithZeroValuation_of_lt_one
      (v := v) (p := p)
      (principalUnitSubOneOfWithZeroValuation v u) hnK hnval hvx hcomplete

theorem tendsto_principalUnitLogPartialSum_ofWithZeroValuation
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    {p : ℕ} [Fact p.Prime]
    (u : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) 1)
    (hnK : ∀ n : ℕ, (((n + 1 : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n + 1 : ℕ) : K)) =
        WithZero.exp (-(padicValNat p (n + 1) : ℤ)))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K) :
    letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
    Tendsto
      (fun N : ℕ =>
        principalUnitLogPartialSumOfWithZeroValuation v u hnK N)
      atTop (𝓝 (principalUnitLogSeriesOfWithZeroValuation v u hnK)) := by
  let : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  have hvx :
      v (principalUnitSubOneOfWithZeroValuation v u) <
        (1 : WithZero (Multiplicative ℤ)) :=
    principalUnitSubOne_val_lt_one_ofWithZeroValuation v u
  simpa [principalUnitLogPartialSumOfWithZeroValuation,
    principalUnitLogSeriesOfWithZeroValuation] using
    tendsto_logOnePlusPartialSumField_ofWithZeroValuation_of_lt_one
      (v := v) (p := p)
      (principalUnitSubOneOfWithZeroValuation v u) hnK hnval hvx hcomplete

theorem hasSum_principalUnitLogSeries_add_ofWithZeroValuation
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    {p : ℕ} [Fact p.Prime]
    (u w : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) 1)
    (hnK : ∀ n : ℕ, (((n + 1 : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n + 1 : ℕ) : K)) =
        WithZero.exp (-(padicValNat p (n + 1) : ℤ)))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K) :
    letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
    HasSum
      (fun n : ℕ =>
        signedLogSeriesTermField
            (principalUnitSubOneOfWithZeroValuation v u) hnK n +
          signedLogSeriesTermField
            (principalUnitSubOneOfWithZeroValuation v w) hnK n)
      (principalUnitLogSeriesOfWithZeroValuation v u hnK +
        principalUnitLogSeriesOfWithZeroValuation v w hnK) := by
  let : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  exact
    (hasSum_principalUnitLogSeries_ofWithZeroValuation
      (v := v) (p := p) u hnK hnval hcomplete).add
      (hasSum_principalUnitLogSeries_ofWithZeroValuation
        (v := v) (p := p) w hnK hnval hcomplete)

theorem principalUnitLogPartialSum_add_eq_sum_add_terms_ofWithZeroValuation
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    (u w : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) 1)
    (hnK : ∀ n : ℕ, (((n + 1 : ℕ) : K) ≠ 0)) (N : ℕ) :
    principalUnitLogPartialSumOfWithZeroValuation v u hnK N +
        principalUnitLogPartialSumOfWithZeroValuation v w hnK N =
      ∑ n ∈ Finset.range N,
        (signedLogSeriesTermField
            (principalUnitSubOneOfWithZeroValuation v u) hnK n +
          signedLogSeriesTermField
            (principalUnitSubOneOfWithZeroValuation v w) hnK n) := by
  simpa [principalUnitLogPartialSumOfWithZeroValuation] using
    logOnePlusPartialSumField_add_eq_sum_add_terms
      (principalUnitSubOneOfWithZeroValuation v u)
      (principalUnitSubOneOfWithZeroValuation v w) hnK N

theorem tendsto_principalUnitLogPartialSum_add_ofWithZeroValuation
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    {p : ℕ} [Fact p.Prime]
    (u w : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) 1)
    (hnK : ∀ n : ℕ, (((n + 1 : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n + 1 : ℕ) : K)) =
        WithZero.exp (-(padicValNat p (n + 1) : ℤ)))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K) :
    letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
    Tendsto
      (fun N : ℕ =>
        principalUnitLogPartialSumOfWithZeroValuation v u hnK N +
          principalUnitLogPartialSumOfWithZeroValuation v w hnK N)
      atTop
      (𝓝 (principalUnitLogSeriesOfWithZeroValuation v u hnK +
        principalUnitLogSeriesOfWithZeroValuation v w hnK)) := by
  let : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  have hu :=
    tendsto_principalUnitLogPartialSum_ofWithZeroValuation
      (v := v) (p := p) u hnK hnval hcomplete
  have hw :=
    tendsto_principalUnitLogPartialSum_ofWithZeroValuation
      (v := v) (p := p) w hnK hnval hcomplete
  exact hu.add hw

theorem eq_of_tendsto_sub_zero
    [TopologicalSpace K] [T2Space K] [ContinuousAdd K] [ContinuousNeg K]
    {f g : ℕ → K} {a b : K}
    (hf : Tendsto f atTop (𝓝 a))
    (hg : Tendsto g atTop (𝓝 b))
    (hsub : Tendsto (fun n => f n - g n) atTop (𝓝 0)) :
    a = b := by
  have hfg :
      Tendsto (fun n => (f n - g n) + g n) atTop (𝓝 (0 + b)) :=
    hsub.add hg
  have hf' : Tendsto f atTop (𝓝 b) := by
    simpa [sub_eq_add_neg, add_assoc] using hfg
  exact tendsto_nhds_unique hf hf'

theorem principalUnitLogPartialSum_product_defect_eq_field_defect_ofWithZeroValuation
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    (u w : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) 1)
    (hnK : ∀ n : ℕ, (((n + 1 : ℕ) : K) ≠ 0)) (N : ℕ) :
    principalUnitLogPartialSumOfWithZeroValuation v (u * w) hnK N -
        (principalUnitLogPartialSumOfWithZeroValuation v u hnK N +
          principalUnitLogPartialSumOfWithZeroValuation v w hnK N) =
      logOnePlusPartialSumField
          (principalUnitSubOneOfWithZeroValuation v u +
            principalUnitSubOneOfWithZeroValuation v w +
              principalUnitSubOneOfWithZeroValuation v u *
                principalUnitSubOneOfWithZeroValuation v w) hnK N -
        (logOnePlusPartialSumField
            (principalUnitSubOneOfWithZeroValuation v u) hnK N +
          logOnePlusPartialSumField
            (principalUnitSubOneOfWithZeroValuation v w) hnK N) := by
  rw [principalUnitLogPartialSum_mul_argument_ofWithZeroValuation]
  simp [principalUnitLogPartialSumOfWithZeroValuation]

theorem principalUnitLogSeries_mul_eq_add_of_tendsto_defect_ofWithZeroValuation
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    {p : ℕ} [Fact p.Prime]
    (u w : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) 1)
    (hnK : ∀ n : ℕ, (((n + 1 : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n + 1 : ℕ) : K)) =
        WithZero.exp (-(padicValNat p (n + 1) : ℤ)))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K)
    (hdefect :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      Tendsto
        (fun N : ℕ =>
          principalUnitLogPartialSumOfWithZeroValuation v (u * w) hnK N -
            (principalUnitLogPartialSumOfWithZeroValuation v u hnK N +
              principalUnitLogPartialSumOfWithZeroValuation v w hnK N))
        atTop (𝓝 (0 : K))) :
    principalUnitLogSeriesOfWithZeroValuation v (u * w) hnK =
      principalUnitLogSeriesOfWithZeroValuation v u hnK +
        principalUnitLogSeriesOfWithZeroValuation v w hnK := by
  let : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  have hprod :=
    tendsto_principalUnitLogPartialSum_ofWithZeroValuation
      (v := v) (p := p) (u * w) hnK hnval hcomplete
  have hadd :=
    tendsto_principalUnitLogPartialSum_add_ofWithZeroValuation
      (v := v) (p := p) u w hnK hnval hcomplete
  exact
    eq_of_tendsto_sub_zero
      (K := K) hprod hadd hdefect

theorem principalUnitLogSeries_mul_eq_add_of_tendsto_field_defect_ofWithZeroValuation
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    {p : ℕ} [Fact p.Prime]
    (u w : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) 1)
    (hnK : ∀ n : ℕ, (((n + 1 : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n + 1 : ℕ) : K)) =
        WithZero.exp (-(padicValNat p (n + 1) : ℤ)))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K)
    (hdefect :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      Tendsto
        (fun N : ℕ =>
          logOnePlusPartialSumField
              (principalUnitSubOneOfWithZeroValuation v u +
                principalUnitSubOneOfWithZeroValuation v w +
                  principalUnitSubOneOfWithZeroValuation v u *
                    principalUnitSubOneOfWithZeroValuation v w) hnK N -
            (logOnePlusPartialSumField
                (principalUnitSubOneOfWithZeroValuation v u) hnK N +
              logOnePlusPartialSumField
                (principalUnitSubOneOfWithZeroValuation v w) hnK N))
        atTop (𝓝 (0 : K))) :
    principalUnitLogSeriesOfWithZeroValuation v (u * w) hnK =
      principalUnitLogSeriesOfWithZeroValuation v u hnK +
        principalUnitLogSeriesOfWithZeroValuation v w hnK := by
  apply principalUnitLogSeries_mul_eq_add_of_tendsto_defect_ofWithZeroValuation
    (v := v) (p := p) u w hnK hnval hcomplete
  let : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  simpa [principalUnitLogPartialSum_product_defect_eq_field_defect_ofWithZeroValuation
    (v := v) u w hnK] using hdefect

noncomputable def principalUnitLogSeriesHomOfTendstoFieldDefect_ofWithZeroValuation
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    {p : ℕ} [Fact p.Prime]
    (hnK : ∀ n : ℕ, (((n + 1 : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n + 1 : ℕ) : K)) =
        WithZero.exp (-(padicValNat p (n + 1) : ℤ)))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K)
    (hdefect :
      ∀ u w : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) 1,
        letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
        Tendsto
          (fun N : ℕ =>
            logOnePlusPartialSumField
                (principalUnitSubOneOfWithZeroValuation v u +
                  principalUnitSubOneOfWithZeroValuation v w +
                    principalUnitSubOneOfWithZeroValuation v u *
                      principalUnitSubOneOfWithZeroValuation v w) hnK N -
              (logOnePlusPartialSumField
                  (principalUnitSubOneOfWithZeroValuation v u) hnK N +
                logOnePlusPartialSumField
                  (principalUnitSubOneOfWithZeroValuation v w) hnK N))
          atTop (𝓝 (0 : K))) :
    (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) 1 →*
      Multiplicative K where
  toFun u := Multiplicative.ofAdd
    (principalUnitLogSeriesOfWithZeroValuation v u hnK)
  map_one' := by
    simp
  map_mul' u w := by
    change
      Multiplicative.ofAdd
          (principalUnitLogSeriesOfWithZeroValuation v (u * w) hnK) =
        Multiplicative.ofAdd
          (principalUnitLogSeriesOfWithZeroValuation v u hnK +
            principalUnitLogSeriesOfWithZeroValuation v w hnK)
    rw [principalUnitLogSeries_mul_eq_add_of_tendsto_field_defect_ofWithZeroValuation
      (v := v) (p := p) u w hnK hnval hcomplete (hdefect u w)]

@[simp] theorem principalUnitLogSeriesHom_apply_toAdd_ofWithZeroValuation
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    {p : ℕ} [Fact p.Prime]
    (hnK : ∀ n : ℕ, (((n + 1 : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n + 1 : ℕ) : K)) =
        WithZero.exp (-(padicValNat p (n + 1) : ℤ)))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K)
    (hdefect :
      ∀ u w : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) 1,
        letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
        Tendsto
          (fun N : ℕ =>
            logOnePlusPartialSumField
                (principalUnitSubOneOfWithZeroValuation v u +
                  principalUnitSubOneOfWithZeroValuation v w +
                    principalUnitSubOneOfWithZeroValuation v u *
                      principalUnitSubOneOfWithZeroValuation v w) hnK N -
              (logOnePlusPartialSumField
                  (principalUnitSubOneOfWithZeroValuation v u) hnK N +
                logOnePlusPartialSumField
                  (principalUnitSubOneOfWithZeroValuation v w) hnK N))
          atTop (𝓝 (0 : K)))
    (u : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) 1) :
    Multiplicative.toAdd
        (principalUnitLogSeriesHomOfTendstoFieldDefect_ofWithZeroValuation
          (v := v) (p := p) hnK hnval hcomplete hdefect u) =
      principalUnitLogSeriesOfWithZeroValuation v u hnK := by
  rfl

noncomputable def fieldUnitDecompositionLogHomOfPrincipalUnitHom
    (F : CompleteDVF K) [Finite F.residueField]
    {A : Type*} [AddCommGroup A]
    (φ : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 →* Multiplicative A) :
    LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.fieldUnitDecompositionFactors F →*
      Multiplicative A where
  toFun z := φ z.1.2
  map_one' := by
    simp
  map_mul' z w := by
    simp

@[simp] theorem fieldUnitDecompositionLogHomOfPrincipalUnitHom_apply
    (F : CompleteDVF K) [Finite F.residueField]
    {A : Type*} [AddCommGroup A]
    (φ : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 →* Multiplicative A)
    (z : LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.fieldUnitDecompositionFactors F) :
    fieldUnitDecompositionLogHomOfPrincipalUnitHom (F := F) φ z = φ z.1.2 :=
  rfl

@[simp] theorem fieldUnitDecompositionLogHomOfPrincipalUnitHom_root
    (F : CompleteDVF K) [Finite F.residueField]
    {A : Type*} [AddCommGroup A]
    (φ : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 →* Multiplicative A)
    (ζ : LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.residueRootsOfUnityGroup F) :
    fieldUnitDecompositionLogHomOfPrincipalUnitHom (F := F) φ
        ((ζ, 1), (1 : Multiplicative ℤ)) = 1 := by
  simp

@[simp] theorem fieldUnitDecompositionLogHomOfPrincipalUnitHom_principal
    (F : CompleteDVF K) [Finite F.residueField]
    {A : Type*} [AddCommGroup A]
    (φ : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 →* Multiplicative A)
    (u : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) :
    fieldUnitDecompositionLogHomOfPrincipalUnitHom (F := F) φ
        (((1 : LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.residueRootsOfUnityGroup F), u),
          (1 : Multiplicative ℤ)) = φ u := by
  simp

@[simp] theorem fieldUnitDecompositionLogHomOfPrincipalUnitHom_uniformizer
    (F : CompleteDVF K) [Finite F.residueField]
    {A : Type*} [AddCommGroup A]
    (φ : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 →* Multiplicative A)
    (m : ℤ) :
    fieldUnitDecompositionLogHomOfPrincipalUnitHom (F := F) φ
        (((1 : LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.residueRootsOfUnityGroup F),
            (1 : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)),
          Multiplicative.ofAdd m) = 1 := by
  simp

noncomputable def fieldUnitLogHomOfPrincipalUnitHom
    (F : CompleteDVF K) [Finite F.residueField]
    {A : Type*} [AddCommGroup A]
    (e : LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.fieldUnitDecompositionFactors F ≃* Kˣ)
    (φ : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 →* Multiplicative A) :
    Kˣ →* Multiplicative A :=
  (fieldUnitDecompositionLogHomOfPrincipalUnitHom (F := F) φ).comp
    e.symm.toMonoidHom

@[simp] theorem fieldUnitLogHomOfPrincipalUnitHom_apply
    (F : CompleteDVF K) [Finite F.residueField]
    {A : Type*} [AddCommGroup A]
    (e : LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.fieldUnitDecompositionFactors F ≃* Kˣ)
    (φ : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 →* Multiplicative A) (x : Kˣ) :
    fieldUnitLogHomOfPrincipalUnitHom (F := F) e φ x =
      φ ((e.symm x).1.2) :=
  rfl

theorem fieldUnitLogHomOfPrincipalUnitHom_apply_of_decomposition_eq
    (F : CompleteDVF K) [Finite F.residueField]
    {A : Type*} [AddCommGroup A]
    (e : LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.fieldUnitDecompositionFactors F ≃* Kˣ)
    (φ : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 →* Multiplicative A)
    (z : LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.fieldUnitDecompositionFactors F)
    {x : Kˣ} (hx : e z = x) :
    fieldUnitLogHomOfPrincipalUnitHom (F := F) e φ x = φ z.1.2 := by
  subst x
  simp

theorem fieldUnitLogHomOfPrincipalUnitHom_eq_one_of_root_decomposition
    (F : CompleteDVF K) [Finite F.residueField]
    {A : Type*} [AddCommGroup A]
    (e : LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.fieldUnitDecompositionFactors F ≃* Kˣ)
    (φ : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 →* Multiplicative A)
    (ζ : LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.residueRootsOfUnityGroup F)
    {x : Kˣ}
    (hx : e ((ζ, 1), (1 : Multiplicative ℤ)) = x) :
    fieldUnitLogHomOfPrincipalUnitHom (F := F) e φ x = 1 := by
  simpa using
    fieldUnitLogHomOfPrincipalUnitHom_apply_of_decomposition_eq
      (F := F) e φ ((ζ, 1), (1 : Multiplicative ℤ)) hx

theorem fieldUnitLogHomOfPrincipalUnitHom_eq_of_principal_decomposition
    (F : CompleteDVF K) [Finite F.residueField]
    {A : Type*} [AddCommGroup A]
    (e : LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.fieldUnitDecompositionFactors F ≃* Kˣ)
    (φ : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 →* Multiplicative A)
    (u : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) {x : Kˣ}
    (hx :
      e (((1 : LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.residueRootsOfUnityGroup F),
          u), (1 : Multiplicative ℤ)) = x) :
    fieldUnitLogHomOfPrincipalUnitHom (F := F) e φ x = φ u := by
  simpa using
    fieldUnitLogHomOfPrincipalUnitHom_apply_of_decomposition_eq
      (F := F) e φ
      (((1 : LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.residueRootsOfUnityGroup F), u),
        (1 : Multiplicative ℤ)) hx

theorem fieldUnitLogHomOfPrincipalUnitHom_eq_one_of_uniformizer_decomposition
    (F : CompleteDVF K) [Finite F.residueField]
    {A : Type*} [AddCommGroup A]
    (e : LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.fieldUnitDecompositionFactors F ≃* Kˣ)
    (φ : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 →* Multiplicative A)
    (m : ℤ) {x : Kˣ}
    (hx :
      e (((1 : LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.residueRootsOfUnityGroup F),
          (1 : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)),
        Multiplicative.ofAdd m) = x) :
    fieldUnitLogHomOfPrincipalUnitHom (F := F) e φ x = 1 := by
  simpa using
    fieldUnitLogHomOfPrincipalUnitHom_apply_of_decomposition_eq
      (F := F) e φ
      (((1 : LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.residueRootsOfUnityGroup F),
          (1 : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)),
        Multiplicative.ofAdd m) hx

theorem fieldUnitLogHomOfPrincipalUnitHom_eq_one_of_completeDVF_root
    (F : CompleteDVF K) [Finite F.residueField]
    {π : F.valuationSubring} (hπ : F.valuation.IsUniformizer (π : K))
    {A : Type*} [AddCommGroup A]
    (φ : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 →* Multiplicative A)
    (ζ : LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.residueRootsOfUnityGroup F) :
    fieldUnitLogHomOfPrincipalUnitHom
        (F := F)
        (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.fieldUnitsEquivRootsPrincipalUnitsUniformizer_of_completeDVF
          F hπ) φ
        (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.valuationSubringUnitFieldUnitHom F
          (ζ : F.valuationSubringˣ)) = 1 := by
  apply fieldUnitLogHomOfPrincipalUnitHom_eq_one_of_root_decomposition
    (F := F)
    (e :=
      LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.fieldUnitsEquivRootsPrincipalUnitsUniformizer_of_completeDVF
        F hπ)
    (φ := φ) (ζ := ζ)
  simp [LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.fieldUnitsEquivRootsPrincipalUnitsUniformizer_of_completeDVF_apply]

theorem fieldUnitLogHomOfPrincipalUnitHom_eq_of_completeDVF_principal
    (F : CompleteDVF K) [Finite F.residueField]
    {π : F.valuationSubring} (hπ : F.valuation.IsUniformizer (π : K))
    {A : Type*} [AddCommGroup A]
    (φ : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 →* Multiplicative A)
    (u : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) :
    fieldUnitLogHomOfPrincipalUnitHom
        (F := F)
        (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.fieldUnitsEquivRootsPrincipalUnitsUniformizer_of_completeDVF
          F hπ) φ
        (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.valuationSubringUnitFieldUnitHom F
          (u : F.valuationSubringˣ)) = φ u := by
  apply fieldUnitLogHomOfPrincipalUnitHom_eq_of_principal_decomposition
    (F := F)
    (e :=
      LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.fieldUnitsEquivRootsPrincipalUnitsUniformizer_of_completeDVF
        F hπ)
    (φ := φ) (u := u)
  simp [LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.fieldUnitsEquivRootsPrincipalUnitsUniformizer_of_completeDVF_apply]

theorem fieldUnitLogHomOfPrincipalUnitHom_eq_one_of_completeDVF_uniformizer
    (F : CompleteDVF K) [Finite F.residueField]
    {π : F.valuationSubring} (hπ : F.valuation.IsUniformizer (π : K))
    {A : Type*} [AddCommGroup A]
    (φ : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 →* Multiplicative A) :
    fieldUnitLogHomOfPrincipalUnitHom
        (F := F)
        (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.fieldUnitsEquivRootsPrincipalUnitsUniformizer_of_completeDVF
          F hπ) φ
        (Units.mk0 (π : K) hπ.ne_zero) = 1 := by
  apply fieldUnitLogHomOfPrincipalUnitHom_eq_one_of_uniformizer_decomposition
    (F := F)
    (e :=
      LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.fieldUnitsEquivRootsPrincipalUnitsUniformizer_of_completeDVF
        F hπ)
    (φ := φ) (m := 1)
  simp [LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.fieldUnitsEquivRootsPrincipalUnitsUniformizer_of_completeDVF_apply]

noncomputable def fieldUnitLogSeriesHomOfTendstoFieldDefect_ofWithZeroValuation
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    {p : ℕ} [Fact p.Prime]
    [Finite (completeDVFOfWithZeroValuation v).residueField]
    (e :
      LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.fieldUnitDecompositionFactors
          (completeDVFOfWithZeroValuation v) ≃* Kˣ)
    (hnK : ∀ n : ℕ, (((n + 1 : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n + 1 : ℕ) : K)) =
        WithZero.exp (-(padicValNat p (n + 1) : ℤ)))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K)
    (hdefect :
      ∀ u w : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) 1,
        letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
        Tendsto
          (fun N : ℕ =>
            logOnePlusPartialSumField
                (principalUnitSubOneOfWithZeroValuation v u +
                  principalUnitSubOneOfWithZeroValuation v w +
                    principalUnitSubOneOfWithZeroValuation v u *
                      principalUnitSubOneOfWithZeroValuation v w) hnK N -
              (logOnePlusPartialSumField
                  (principalUnitSubOneOfWithZeroValuation v u) hnK N +
                logOnePlusPartialSumField
                  (principalUnitSubOneOfWithZeroValuation v w) hnK N))
          atTop (𝓝 (0 : K))) :
    Kˣ →* Multiplicative K :=
  fieldUnitLogHomOfPrincipalUnitHom
    (F := completeDVFOfWithZeroValuation v) e
    (principalUnitLogSeriesHomOfTendstoFieldDefect_ofWithZeroValuation
      (v := v) (p := p) hnK hnval hcomplete hdefect)

noncomputable def fieldUnitLogSeriesHomOfTendstoFieldDefect_ofWithZeroValuationUniformizer
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    {p : ℕ} [Fact p.Prime]
    [Finite (completeDVFOfWithZeroValuation v).residueField]
    {π : (completeDVFOfWithZeroValuation v).valuationSubring}
    (hπ : v.IsUniformizer (π : K))
    (hnK : ∀ n : ℕ, (((n + 1 : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n + 1 : ℕ) : K)) =
        WithZero.exp (-(padicValNat p (n + 1) : ℤ)))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K)
    (hdefect :
      ∀ u w : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) 1,
        letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
        Tendsto
          (fun N : ℕ =>
            logOnePlusPartialSumField
                (principalUnitSubOneOfWithZeroValuation v u +
                  principalUnitSubOneOfWithZeroValuation v w +
                    principalUnitSubOneOfWithZeroValuation v u *
                      principalUnitSubOneOfWithZeroValuation v w) hnK N -
              (logOnePlusPartialSumField
                  (principalUnitSubOneOfWithZeroValuation v u) hnK N +
                logOnePlusPartialSumField
                  (principalUnitSubOneOfWithZeroValuation v w) hnK N))
          atTop (𝓝 (0 : K))) :
    Kˣ →* Multiplicative K :=
  fieldUnitLogSeriesHomOfTendstoFieldDefect_ofWithZeroValuation
    (v := v) (p := p)
    (e :=
      LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.fieldUnitsEquivRootsPrincipalUnitsUniformizer_of_completeDVF
        (completeDVFOfWithZeroValuation v) hπ)
    hnK hnval hcomplete hdefect

theorem fieldUnitLogSeriesHomOfTendstoFieldDefect_ofWithZeroValuationUniformizer_principal
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    {p : ℕ} [Fact p.Prime]
    [Finite (completeDVFOfWithZeroValuation v).residueField]
    {π : (completeDVFOfWithZeroValuation v).valuationSubring}
    (hπ : v.IsUniformizer (π : K))
    (hnK : ∀ n : ℕ, (((n + 1 : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n + 1 : ℕ) : K)) =
        WithZero.exp (-(padicValNat p (n + 1) : ℤ)))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K)
    (hdefect :
      ∀ u w : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) 1,
        letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
        Tendsto
          (fun N : ℕ =>
            logOnePlusPartialSumField
                (principalUnitSubOneOfWithZeroValuation v u +
                  principalUnitSubOneOfWithZeroValuation v w +
                    principalUnitSubOneOfWithZeroValuation v u *
                      principalUnitSubOneOfWithZeroValuation v w) hnK N -
              (logOnePlusPartialSumField
                  (principalUnitSubOneOfWithZeroValuation v u) hnK N +
                logOnePlusPartialSumField
                  (principalUnitSubOneOfWithZeroValuation v w) hnK N))
          atTop (𝓝 (0 : K)))
    (u : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) 1) :
    fieldUnitLogSeriesHomOfTendstoFieldDefect_ofWithZeroValuationUniformizer
        (v := v) (p := p) hπ hnK hnval hcomplete hdefect
        (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.valuationSubringUnitFieldUnitHom
          (completeDVFOfWithZeroValuation v) (u : _)) =
      principalUnitLogSeriesHomOfTendstoFieldDefect_ofWithZeroValuation
        (v := v) (p := p) hnK hnval hcomplete hdefect u := by
  simpa [fieldUnitLogSeriesHomOfTendstoFieldDefect_ofWithZeroValuationUniformizer,
    fieldUnitLogSeriesHomOfTendstoFieldDefect_ofWithZeroValuation] using
    fieldUnitLogHomOfPrincipalUnitHom_eq_of_completeDVF_principal
      (F := completeDVFOfWithZeroValuation v) hπ
      (principalUnitLogSeriesHomOfTendstoFieldDefect_ofWithZeroValuation
        (v := v) (p := p) hnK hnval hcomplete hdefect) u

theorem fieldUnitLogSeriesHomOfTendstoFieldDefect_ofWithZeroValuationUniformizer_principal_toAdd
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    {p : ℕ} [Fact p.Prime]
    [Finite (completeDVFOfWithZeroValuation v).residueField]
    {π : (completeDVFOfWithZeroValuation v).valuationSubring}
    (hπ : v.IsUniformizer (π : K))
    (hnK : ∀ n : ℕ, (((n + 1 : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n + 1 : ℕ) : K)) =
        WithZero.exp (-(padicValNat p (n + 1) : ℤ)))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K)
    (hdefect :
      ∀ u w : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) 1,
        letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
        Tendsto
          (fun N : ℕ =>
            logOnePlusPartialSumField
                (principalUnitSubOneOfWithZeroValuation v u +
                  principalUnitSubOneOfWithZeroValuation v w +
                    principalUnitSubOneOfWithZeroValuation v u *
                      principalUnitSubOneOfWithZeroValuation v w) hnK N -
              (logOnePlusPartialSumField
                  (principalUnitSubOneOfWithZeroValuation v u) hnK N +
                logOnePlusPartialSumField
                  (principalUnitSubOneOfWithZeroValuation v w) hnK N))
          atTop (𝓝 (0 : K)))
    (u : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) 1) :
    Multiplicative.toAdd
        (fieldUnitLogSeriesHomOfTendstoFieldDefect_ofWithZeroValuationUniformizer
          (v := v) (p := p) hπ hnK hnval hcomplete hdefect
          (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.valuationSubringUnitFieldUnitHom
            (completeDVFOfWithZeroValuation v) (u : _))) =
      principalUnitLogSeriesOfWithZeroValuation v u hnK := by
  rw [fieldUnitLogSeriesHomOfTendstoFieldDefect_ofWithZeroValuationUniformizer_principal
    (v := v) (p := p) hπ hnK hnval hcomplete hdefect u]
  rfl

theorem fieldUnitLogSeriesHomOfTendstoFieldDefect_ofWithZeroValuationUniformizer_root
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    {p : ℕ} [Fact p.Prime]
    [Finite (completeDVFOfWithZeroValuation v).residueField]
    {π : (completeDVFOfWithZeroValuation v).valuationSubring}
    (hπ : v.IsUniformizer (π : K))
    (hnK : ∀ n : ℕ, (((n + 1 : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n + 1 : ℕ) : K)) =
        WithZero.exp (-(padicValNat p (n + 1) : ℤ)))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K)
    (hdefect :
      ∀ u w : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) 1,
        letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
        Tendsto
          (fun N : ℕ =>
            logOnePlusPartialSumField
                (principalUnitSubOneOfWithZeroValuation v u +
                  principalUnitSubOneOfWithZeroValuation v w +
                    principalUnitSubOneOfWithZeroValuation v u *
                      principalUnitSubOneOfWithZeroValuation v w) hnK N -
              (logOnePlusPartialSumField
                  (principalUnitSubOneOfWithZeroValuation v u) hnK N +
                logOnePlusPartialSumField
                  (principalUnitSubOneOfWithZeroValuation v w) hnK N))
          atTop (𝓝 (0 : K)))
    (ζ :
      LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.residueRootsOfUnityGroup
        (completeDVFOfWithZeroValuation v)) :
    fieldUnitLogSeriesHomOfTendstoFieldDefect_ofWithZeroValuationUniformizer
        (v := v) (p := p) hπ hnK hnval hcomplete hdefect
        (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.valuationSubringUnitFieldUnitHom
          (completeDVFOfWithZeroValuation v) (ζ : _)) = 1 := by
  simpa [fieldUnitLogSeriesHomOfTendstoFieldDefect_ofWithZeroValuationUniformizer,
    fieldUnitLogSeriesHomOfTendstoFieldDefect_ofWithZeroValuation] using
    fieldUnitLogHomOfPrincipalUnitHom_eq_one_of_completeDVF_root
      (F := completeDVFOfWithZeroValuation v) hπ
      (principalUnitLogSeriesHomOfTendstoFieldDefect_ofWithZeroValuation
        (v := v) (p := p) hnK hnval hcomplete hdefect) ζ

theorem fieldUnitLogSeriesHomOfTendstoFieldDefect_ofWithZeroValuationUniformizer_root_toAdd
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    {p : ℕ} [Fact p.Prime]
    [Finite (completeDVFOfWithZeroValuation v).residueField]
    {π : (completeDVFOfWithZeroValuation v).valuationSubring}
    (hπ : v.IsUniformizer (π : K))
    (hnK : ∀ n : ℕ, (((n + 1 : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n + 1 : ℕ) : K)) =
        WithZero.exp (-(padicValNat p (n + 1) : ℤ)))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K)
    (hdefect :
      ∀ u w : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) 1,
        letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
        Tendsto
          (fun N : ℕ =>
            logOnePlusPartialSumField
                (principalUnitSubOneOfWithZeroValuation v u +
                  principalUnitSubOneOfWithZeroValuation v w +
                    principalUnitSubOneOfWithZeroValuation v u *
                      principalUnitSubOneOfWithZeroValuation v w) hnK N -
              (logOnePlusPartialSumField
                  (principalUnitSubOneOfWithZeroValuation v u) hnK N +
                logOnePlusPartialSumField
                  (principalUnitSubOneOfWithZeroValuation v w) hnK N))
          atTop (𝓝 (0 : K)))
    (ζ :
      LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.residueRootsOfUnityGroup
        (completeDVFOfWithZeroValuation v)) :
    Multiplicative.toAdd
        (fieldUnitLogSeriesHomOfTendstoFieldDefect_ofWithZeroValuationUniformizer
          (v := v) (p := p) hπ hnK hnval hcomplete hdefect
          (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.valuationSubringUnitFieldUnitHom
            (completeDVFOfWithZeroValuation v) (ζ : _))) = 0 := by
  rw [fieldUnitLogSeriesHomOfTendstoFieldDefect_ofWithZeroValuationUniformizer_root
    (v := v) (p := p) hπ hnK hnval hcomplete hdefect ζ]
  rfl

theorem fieldUnitLogSeriesHomOfTendstoFieldDefect_ofWithZeroValuationUniformizer_uniformizer
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    {p : ℕ} [Fact p.Prime]
    [Finite (completeDVFOfWithZeroValuation v).residueField]
    {π : (completeDVFOfWithZeroValuation v).valuationSubring}
    (hπ : v.IsUniformizer (π : K))
    (hnK : ∀ n : ℕ, (((n + 1 : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n + 1 : ℕ) : K)) =
        WithZero.exp (-(padicValNat p (n + 1) : ℤ)))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K)
    (hdefect :
      ∀ u w : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) 1,
        letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
        Tendsto
          (fun N : ℕ =>
            logOnePlusPartialSumField
                (principalUnitSubOneOfWithZeroValuation v u +
                  principalUnitSubOneOfWithZeroValuation v w +
                    principalUnitSubOneOfWithZeroValuation v u *
                      principalUnitSubOneOfWithZeroValuation v w) hnK N -
              (logOnePlusPartialSumField
                  (principalUnitSubOneOfWithZeroValuation v u) hnK N +
                logOnePlusPartialSumField
                  (principalUnitSubOneOfWithZeroValuation v w) hnK N))
          atTop (𝓝 (0 : K))) :
    fieldUnitLogSeriesHomOfTendstoFieldDefect_ofWithZeroValuationUniformizer
        (v := v) (p := p) hπ hnK hnval hcomplete hdefect
        (Units.mk0 (π : K) hπ.ne_zero) = 1 := by
  simpa [fieldUnitLogSeriesHomOfTendstoFieldDefect_ofWithZeroValuationUniformizer,
    fieldUnitLogSeriesHomOfTendstoFieldDefect_ofWithZeroValuation] using
    fieldUnitLogHomOfPrincipalUnitHom_eq_one_of_completeDVF_uniformizer
      (F := completeDVFOfWithZeroValuation v) hπ
      (principalUnitLogSeriesHomOfTendstoFieldDefect_ofWithZeroValuation
        (v := v) (p := p) hnK hnval hcomplete hdefect)

theorem fieldUnitLogSeriesHomOfTendstoFieldDefect_ofWithZeroValuationUniformizer_uniformizer_toAdd
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    {p : ℕ} [Fact p.Prime]
    [Finite (completeDVFOfWithZeroValuation v).residueField]
    {π : (completeDVFOfWithZeroValuation v).valuationSubring}
    (hπ : v.IsUniformizer (π : K))
    (hnK : ∀ n : ℕ, (((n + 1 : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n + 1 : ℕ) : K)) =
        WithZero.exp (-(padicValNat p (n + 1) : ℤ)))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K)
    (hdefect :
      ∀ u w : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) 1,
        letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
        Tendsto
          (fun N : ℕ =>
            logOnePlusPartialSumField
                (principalUnitSubOneOfWithZeroValuation v u +
                  principalUnitSubOneOfWithZeroValuation v w +
                    principalUnitSubOneOfWithZeroValuation v u *
                      principalUnitSubOneOfWithZeroValuation v w) hnK N -
              (logOnePlusPartialSumField
                  (principalUnitSubOneOfWithZeroValuation v u) hnK N +
                logOnePlusPartialSumField
                  (principalUnitSubOneOfWithZeroValuation v w) hnK N))
          atTop (𝓝 (0 : K))) :
    Multiplicative.toAdd
        (fieldUnitLogSeriesHomOfTendstoFieldDefect_ofWithZeroValuationUniformizer
          (v := v) (p := p) hπ hnK hnval hcomplete hdefect
          (Units.mk0 (π : K) hπ.ne_zero)) = 0 := by
  rw [fieldUnitLogSeriesHomOfTendstoFieldDefect_ofWithZeroValuationUniformizer_uniformizer
    (v := v) (p := p) hπ hnK hnval hcomplete hdefect]
  rfl

end MultiplicativeIntegerValuation
end LocalFieldTheory.DiscreteValuationField

end
end


-- ValuedFieldTheory.LocalField.Analytic.LogExpAdditivity
section
open Filter
open Polynomial
open scoped Topology
open scoped PowerSeries.WithPiTopology

noncomputable section

noncomputable local instance instanceLogExpAdditivity1PropDecidable :
    (a : Prop) → Decidable a := @Classical.propDecidable


universe u

open ValuationTheory.DiscreteValuationField
open LocalFieldTheory.DiscreteValuationField

namespace LocalFieldTheory.DiscreteValuationField
namespace MultiplicativeIntegerValuation

variable {K : Type u} [Field K]

theorem hasSum_powerSeries_log_eval_logOnePlusSeriesField_ofWithZeroValuation_scaled
    [Algebra ℚ K]
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {p : ℕ} [Fact p.Prime] (e : ℕ) (x : K)
    (hnK : ∀ n : ℕ, (((n + 1 : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n + 1 : ℕ) : K)) =
        WithZero.exp (-((e : ℤ) * (padicValNat p (n + 1) : ℤ))))
    (hvx : v x < (1 : WithZero (Multiplicative ℤ)))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K) :
    letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
    HasSum
      (fun n : ℕ =>
        PowerSeries.coeff (n + 1) (PowerSeries.log K) *
          x ^ (n + 1))
      (logOnePlusSeriesFieldOfWithZeroValuation v x hnK) := by
  let : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  have hsum :=
    hasSum_signedLogSeriesTermField_logOnePlusSeriesField_ofWithZeroValuation_scaled_of_lt_one
      (v := v) (p := p) e x hnK hnval hvx hcomplete
  exact hsum.congr_fun fun n =>
    powerSeries_log_coeff_mul_pow_eq_signedLogSeriesTermField
      (K := K) x hnK n

theorem hasSum_powerSeries_log_eval_nat_logOnePlusSeriesField_ofWithZeroValuation_scaled
    [Algebra ℚ K]
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {p : ℕ} [Fact p.Prime] (e : ℕ) (x : K)
    (hnK : ∀ n : ℕ, (((n + 1 : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n + 1 : ℕ) : K)) =
        WithZero.exp (-((e : ℤ) * (padicValNat p (n + 1) : ℤ))))
    (hvx : v x < (1 : WithZero (Multiplicative ℤ)))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K) :
    letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
    HasSum
      (fun n : ℕ =>
        PowerSeries.coeff n (PowerSeries.log K) * x ^ n)
      (logOnePlusSeriesFieldOfWithZeroValuation v x hnK) := by
  let : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  let f : ℕ → K := fun n =>
    PowerSeries.coeff n (PowerSeries.log K) * x ^ n
  have htail :
      HasSum (fun n : ℕ => f (n + 1))
        (logOnePlusSeriesFieldOfWithZeroValuation v x hnK) := by
    simpa only [f] using
      hasSum_powerSeries_log_eval_logOnePlusSeriesField_ofWithZeroValuation_scaled
        (v := v) (p := p) e x hnK hnval hvx hcomplete
  have hfull :=
    (hasSum_nat_add_iff
      (f := f)
      (g := logOnePlusSeriesFieldOfWithZeroValuation v x hnK) 1).1 htail
  simpa [f, PowerSeries.coeff_log] using hfull

theorem hasSum_formalLogOnePlusLeftVariableLogSubst_monomialValue_pair_ofWithZeroValuation_scaled
    [Algebra ℚ K]
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {p : ℕ} [Fact p.Prime] (e : ℕ) (x y : K)
    (hnK : ∀ n : ℕ, (((n + 1 : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n + 1 : ℕ) : K)) =
        WithZero.exp (-((e : ℤ) * (padicValNat p (n + 1) : ℤ))))
    (hvx : v x < (1 : WithZero (Multiplicative ℤ)))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K) :
    letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
    HasSum
      (fun d : Fin 2 →₀ ℕ =>
        MvPowerSeries.coeff d (formalLogOnePlusLeftVariableLogSubst K) *
          mvPowerSeriesMonomialValue
            (fun i : Fin 2 => if i = 0 then x else y) d)
      (logOnePlusSeriesFieldOfWithZeroValuation v x hnK) := by
  let : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  let term : (Fin 2 →₀ ℕ) → K := fun d =>
    MvPowerSeries.coeff d (formalLogOnePlusLeftVariableLogSubst K) *
      mvPowerSeriesMonomialValue
        (fun i : Fin 2 => if i = 0 then x else y) d
  let axis : ℕ → (Fin 2 →₀ ℕ) := fun n => Finsupp.single (0 : Fin 2) n
  have haxis_inj : Function.Injective axis := by
    intro m n h
    have hcoord := congrArg (fun d : Fin 2 →₀ ℕ => d (0 : Fin 2)) h
    simpa [axis] using hcoord
  have haxis :
      HasSum (term ∘ axis)
        (logOnePlusSeriesFieldOfWithZeroValuation v x hnK) := by
    refine
      (hasSum_powerSeries_log_eval_nat_logOnePlusSeriesField_ofWithZeroValuation_scaled
        (v := v) (p := p) e x hnK hnval hvx hcomplete).congr_fun ?_
    intro n
    simp [term, axis, formalLogOnePlusLeftVariableLogSubst_coeff_single,
      mvPowerSeriesMonomialValue]
  have hout : ∀ d, d ∉ Set.range axis → term d = 0 := by
    intro d hd
    have hne : ∀ n : ℕ, d ≠ Finsupp.single (0 : Fin 2) n := by
      intro n h
      exact hd ⟨n, by simpa [axis] using h.symm⟩
    simp [term, formalLogOnePlusLeftVariableLogSubst_coeff_of_ne_axis K d hne]
  exact (haxis_inj.hasSum_iff (f := term) hout).1 haxis

theorem hasSum_formalLogOnePlusRightVariableLogSubst_monomialValue_pair_ofWithZeroValuation_scaled
    [Algebra ℚ K]
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {p : ℕ} [Fact p.Prime] (e : ℕ) (x y : K)
    (hnK : ∀ n : ℕ, (((n + 1 : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n + 1 : ℕ) : K)) =
        WithZero.exp (-((e : ℤ) * (padicValNat p (n + 1) : ℤ))))
    (hvy : v y < (1 : WithZero (Multiplicative ℤ)))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K) :
    letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
    HasSum
      (fun d : Fin 2 →₀ ℕ =>
        MvPowerSeries.coeff d (formalLogOnePlusRightVariableLogSubst K) *
          mvPowerSeriesMonomialValue
            (fun i : Fin 2 => if i = 0 then x else y) d)
      (logOnePlusSeriesFieldOfWithZeroValuation v y hnK) := by
  let : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  let term : (Fin 2 →₀ ℕ) → K := fun d =>
    MvPowerSeries.coeff d (formalLogOnePlusRightVariableLogSubst K) *
      mvPowerSeriesMonomialValue
        (fun i : Fin 2 => if i = 0 then x else y) d
  let axis : ℕ → (Fin 2 →₀ ℕ) := fun n => Finsupp.single (1 : Fin 2) n
  have haxis_inj : Function.Injective axis := by
    intro m n h
    have hcoord := congrArg (fun d : Fin 2 →₀ ℕ => d (1 : Fin 2)) h
    simpa [axis] using hcoord
  have haxis :
      HasSum (term ∘ axis)
        (logOnePlusSeriesFieldOfWithZeroValuation v y hnK) := by
    refine
      (hasSum_powerSeries_log_eval_nat_logOnePlusSeriesField_ofWithZeroValuation_scaled
        (v := v) (p := p) e y hnK hnval hvy hcomplete).congr_fun ?_
    intro n
    simp [term, axis, formalLogOnePlusRightVariableLogSubst_coeff_single,
      mvPowerSeriesMonomialValue]
  have hout : ∀ d, d ∉ Set.range axis → term d = 0 := by
    intro d hd
    have hne : ∀ n : ℕ, d ≠ Finsupp.single (1 : Fin 2) n := by
      intro n h
      exact hd ⟨n, by simpa [axis] using h.symm⟩
    simp [term, formalLogOnePlusRightVariableLogSubst_coeff_of_ne_axis K d hne]
  exact (haxis_inj.hasSum_iff (f := term) hout).1 haxis

theorem hasSum_formalLogOnePlusProductRightSide_monomialValue_pair_ofWithZeroValuation_scaled
    [Algebra ℚ K]
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {p : ℕ} [Fact p.Prime] (e : ℕ) (x y : K)
    (hnK : ∀ n : ℕ, (((n + 1 : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n + 1 : ℕ) : K)) =
        WithZero.exp (-((e : ℤ) * (padicValNat p (n + 1) : ℤ))))
    (hvx : v x < (1 : WithZero (Multiplicative ℤ)))
    (hvy : v y < (1 : WithZero (Multiplicative ℤ)))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K) :
    letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
    HasSum
      (fun d : Fin 2 →₀ ℕ =>
        MvPowerSeries.coeff d (formalLogOnePlusProductRightSide K) *
          mvPowerSeriesMonomialValue
            (fun i : Fin 2 => if i = 0 then x else y) d)
      (logOnePlusSeriesFieldOfWithZeroValuation v x hnK +
        logOnePlusSeriesFieldOfWithZeroValuation v y hnK) := by
  let : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  have hleft :=
    hasSum_formalLogOnePlusLeftVariableLogSubst_monomialValue_pair_ofWithZeroValuation_scaled
      (v := v) (p := p) e x y hnK hnval hvx hcomplete
  have hright :=
    hasSum_formalLogOnePlusRightVariableLogSubst_monomialValue_pair_ofWithZeroValuation_scaled
      (v := v) (p := p) e x y hnK hnval hvy hcomplete
  refine (hleft.add hright).congr_fun ?_
  intro d
  rw [formalLogOnePlusProductRightSide_coeff]
  ring

theorem valuation_natCast_le_one_ofWithZeroValuation_scaled
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {p : ℕ} (e : ℕ)
    (hnval : ∀ n : ℕ,
      v (((n + 1 : ℕ) : K)) =
        WithZero.exp (-((e : ℤ) * (padicValNat p (n + 1) : ℤ))))
    (m : ℕ) :
    v (m : K) ≤ 1 := by
  cases m with
  | zero => simp
  | succ n =>
      rw [hnval n]
      calc
        WithZero.exp (-((e : ℤ) * (padicValNat p (n + 1) : ℤ))) ≤
            WithZero.exp (0 : ℤ) :=
          WithZero.exp_le_exp.mpr (by
            apply neg_nonpos.mpr
            exact mul_nonneg (Int.natCast_nonneg e)
              (Int.natCast_nonneg (padicValNat p (n + 1))))
        _ = 1 := WithZero.exp_zero

theorem mvPowerSeriesMonomialValue_pair
    (x y : K) (d : Fin 2 →₀ ℕ) :
    mvPowerSeriesMonomialValue
        (fun i : Fin 2 => if i = 0 then x else y) d =
      x ^ d 0 * y ^ d 1 := by
  rw [mvPowerSeriesMonomialValue, Finsupp.prod_fintype]
  · rw [Fin.prod_univ_two]
    simp
  · intro i
    simp

theorem formalLogOnePlusProductArgument_pow_coeff_ne_zero_q_le_coord_sum
    [Algebra ℚ K] (q : ℕ) (d : Fin 2 →₀ ℕ)
    (hcoeff :
      MvPowerSeries.coeff d
          ((formalLogOnePlusProductArgument K) ^ q) ≠ 0) :
    q ≤ d 0 + d 1 := by
  rw [formalLogOnePlusProductArgument_pow_coeff_eq_card_choices] at hcoeff
  have hcard :
      (formalLogOnePlusProductArgumentBasicFactorChoices q d).card ≠ 0 := by
    intro hzero
    apply hcoeff
    simp [hzero]
  exact
    (formalLogOnePlusProductArgumentBasicFactorChoices_nonempty_q_range
      (Finset.card_ne_zero.mp hcard)).2.2

theorem valuation_mvPowerSeriesMonomialValue_pair_le_max_pow
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {x y : K}
    (hvx : v x < (1 : WithZero (Multiplicative ℤ)))
    (hvy : v y < (1 : WithZero (Multiplicative ℤ)))
    (q : ℕ) (d : Fin 2 →₀ ℕ) (hq : q ≤ d 0 + d 1) :
    v (mvPowerSeriesMonomialValue
        (fun i : Fin 2 => if i = 0 then x else y) d) ≤
      max (v x ^ q) (v y ^ q) := by
  rw [mvPowerSeriesMonomialValue_pair, v.map_mul, v.map_pow, v.map_pow]
  let r := max (v x) (v y)
  have hxr : v x ≤ r := le_max_left _ _
  have hyr : v y ≤ r := le_max_right _ _
  have hr : r ≤ 1 := max_le (le_of_lt hvx) (le_of_lt hvy)
  have hprod : v x ^ d 0 * v y ^ d 1 ≤ r ^ (d 0 + d 1) := by
    calc
      v x ^ d 0 * v y ^ d 1 ≤ r ^ d 0 * r ^ d 1 :=
        mul_le_mul (pow_le_pow_left' hxr _) (pow_le_pow_left' hyr _)
          (by simp) (by simp)
      _ = r ^ (d 0 + d 1) := by rw [pow_add]
  have hpow : r ^ (d 0 + d 1) ≤ r ^ q :=
    pow_le_pow_of_le_one (by exact bot_le) hr hq
  calc
    v x ^ d 0 * v y ^ d 1 ≤ r ^ (d 0 + d 1) := hprod
    _ ≤ r ^ q := hpow
    _ = max (v x ^ q) (v y ^ q) := by
      by_cases hxy : v x ≤ v y
      · simp [r, max_eq_right hxy, pow_le_pow_left' hxy]
      · have hyx : v y ≤ v x := le_of_not_ge hxy
        simp [r, max_eq_left hyx, pow_le_pow_left' hyx]

theorem valuation_formalLogOnePlusProductArgument_sigmaTerm_le_max
    [Algebra ℚ K]
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {p : ℕ} (e : ℕ)
    (hnval : ∀ n : ℕ,
      v (((n + 1 : ℕ) : K)) =
        WithZero.exp (-((e : ℤ) * (padicValNat p (n + 1) : ℤ))))
    {x y : K}
    (hvx : v x < (1 : WithZero (Multiplicative ℤ)))
    (hvy : v y < (1 : WithZero (Multiplicative ℤ)))
    (q : ℕ) (d : Fin 2 →₀ ℕ) :
    v (PowerSeries.coeff q (PowerSeries.log K) *
        MvPowerSeries.coeff d
          ((formalLogOnePlusProductArgument K) ^ q) *
        mvPowerSeriesMonomialValue
          (fun i : Fin 2 => if i = 0 then x else y) d) ≤
      max
        (v (PowerSeries.coeff q (PowerSeries.log K) * x ^ q))
        (v (PowerSeries.coeff q (PowerSeries.log K) * y ^ q)) := by
  by_cases hc :
      MvPowerSeries.coeff d
          ((formalLogOnePlusProductArgument K) ^ q) = 0
  · simp [hc]
  · have hq : q ≤ d 0 + d 1 :=
      formalLogOnePlusProductArgument_pow_coeff_ne_zero_q_le_coord_sum q d hc
    have hcoeff :
        v (MvPowerSeries.coeff d
            ((formalLogOnePlusProductArgument K) ^ q)) ≤ 1 := by
      rw [formalLogOnePlusProductArgument_pow_coeff_eq_card_choices]
      exact valuation_natCast_le_one_ofWithZeroValuation_scaled v e hnval _
    have hmono :=
      valuation_mvPowerSeriesMonomialValue_pair_le_max_pow
        v hvx hvy q d hq
    rw [v.map_mul, v.map_mul, v.map_mul, v.map_mul, v.map_pow, v.map_pow]
    calc
      v (PowerSeries.coeff q (PowerSeries.log K)) *
          v (MvPowerSeries.coeff d
            ((formalLogOnePlusProductArgument K) ^ q)) *
          v (mvPowerSeriesMonomialValue
            (fun i : Fin 2 => if i = 0 then x else y) d) ≤
        v (PowerSeries.coeff q (PowerSeries.log K)) * 1 *
          max (v x ^ q) (v y ^ q) := by gcongr
      _ = max
          (v (PowerSeries.coeff q (PowerSeries.log K)) * v x ^ q)
          (v (PowerSeries.coeff q (PowerSeries.log K)) * v y ^ q) := by
        simp [mul_max]

theorem summable_formalLogOnePlusProductArgument_logDegree_monomialValue_pair_ofWithZeroValuation_scaled
    [Algebra ℚ K]
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {p : ℕ} [Fact p.Prime] (e : ℕ) (x y : K)
    (hnK : ∀ n : ℕ, (((n + 1 : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n + 1 : ℕ) : K)) =
        WithZero.exp (-((e : ℤ) * (padicValNat p (n + 1) : ℤ))))
    (hvx : v x < (1 : WithZero (Multiplicative ℤ)))
    (hvy : v y < (1 : WithZero (Multiplicative ℤ)))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K) :
    letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
    Summable
      (fun qd : Sigma fun _ : ℕ => Fin 2 →₀ ℕ =>
        PowerSeries.coeff qd.1 (PowerSeries.log K) *
          MvPowerSeries.coeff qd.2
            ((formalLogOnePlusProductArgument K) ^ qd.1) *
          mvPowerSeriesMonomialValue
            (fun i : Fin 2 => if i = 0 then x else y) qd.2) := by
  let : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  let : CompleteSpace K := hcomplete
  have : NonarchimedeanRing K := nonarchimedeanRing_ofWithZeroValuation v
  let term : (Sigma fun _ : ℕ => Fin 2 →₀ ℕ) → K := fun qd =>
    PowerSeries.coeff qd.1 (PowerSeries.log K) *
      MvPowerSeries.coeff qd.2
        ((formalLogOnePlusProductArgument K) ^ qd.1) *
      mvPowerSeriesMonomialValue
        (fun i : Fin 2 => if i = 0 then x else y) qd.2
  change Summable term
  rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero]
  rw [tendsto_def]
  intro s hs
  have hrepr := Valued.mem_nhds_zero.mp hs
  let γ := Classical.choose hrepr
  have hγ := Classical.choose_spec hrepr
  have hball :
      {z : K |
        v z < MonoidWithZeroHom.ValueGroup₀.embedding γ.1} ∈ nhds (0 : K) := by
    apply Valued.mem_nhds_zero.mpr
    exact ⟨γ, by
      intro z hz
      change Valued.v.restrict z < γ.1 at hz
      rw [Valuation.restrict_lt_iff_lt_embedding] at hz
      exact hz⟩
  have hxsum :=
    hasSum_powerSeries_log_eval_nat_logOnePlusSeriesField_ofWithZeroValuation_scaled
      (v := v) (p := p) e x hnK hnval hvx hcomplete
  have hysum :=
    hasSum_powerSeries_log_eval_nat_logOnePlusSeriesField_ofWithZeroValuation_scaled
      (v := v) (p := p) e y hnK hnval hvy hcomplete
  have hxzero :
      Tendsto
        (fun q : ℕ =>
          PowerSeries.coeff q (PowerSeries.log K) * x ^ q)
        atTop (nhds (0 : K)) := by
    have h := hxsum.summable.tendsto_cofinite_zero
    simpa [Nat.cofinite_eq_atTop] using h
  have hyzero :
      Tendsto
        (fun q : ℕ =>
          PowerSeries.coeff q (PowerSeries.log K) * y ^ q)
        atTop (nhds (0 : K)) := by
    have h := hysum.summable.tendsto_cofinite_zero
    simpa [Nat.cofinite_eq_atTop] using h
  have hevent : ∀ᶠ q : ℕ in atTop,
      v (PowerSeries.coeff q (PowerSeries.log K) * x ^ q) <
          MonoidWithZeroHom.ValueGroup₀.embedding γ.1 ∧
      v (PowerSeries.coeff q (PowerSeries.log K) * y ^ q) <
          MonoidWithZeroHom.ValueGroup₀.embedding γ.1 :=
    (hxzero.eventually hball).and (hyzero.eventually hball)
  have hexN := Filter.eventually_atTop.mp hevent
  let N := Classical.choose hexN
  have hN := Classical.choose_spec hexN
  let P : MvPolynomial (Fin 2) K :=
    formalLogOnePlusProductArgumentPolynomial K
  let E : Finset (Sigma fun _ : ℕ => Fin 2 →₀ ℕ) :=
    (Finset.range N).sigma fun q => (P ^ q).support
  apply Filter.mem_cofinite.mpr
  apply E.finite_toSet.subset
  intro qd hbad
  by_contra hnotE
  have hgood : term qd ∈ s := by
    by_cases hqsmall : qd.1 < N
    · have hdnot : qd.2 ∉ (P ^ qd.1).support := by
        intro hd
        apply hnotE
        exact Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr hqsmall, hd⟩
      have hpoly : (P ^ qd.1).coeff qd.2 = 0 := by
        by_contra hp
        exact hdnot (MvPolynomial.mem_support_iff.mpr hp)
      have hcoeff :
          MvPowerSeries.coeff qd.2
              ((formalLogOnePlusProductArgument K) ^ qd.1) = 0 := by
        rw [formalLogOnePlusProductArgument_eq_coe_polynomial,
          ← MvPolynomial.coe_pow, MvPolynomial.coeff_coe]
        exact hpoly
      have htermzero : term qd = 0 := by simp [term, hcoeff]
      rw [htermzero]
      exact mem_of_mem_nhds hs
    · have hqN : N ≤ qd.1 := Nat.le_of_not_gt hqsmall
      have hcomp := hN qd.1 hqN
      apply hγ
      change Valued.v.restrict (term qd) < γ.1
      rw [Valuation.restrict_lt_iff_lt_embedding]
      have hbound :=
        valuation_formalLogOnePlusProductArgument_sigmaTerm_le_max
          (v := v) (p := p) e hnval hvx hvy qd.1 qd.2
      exact lt_of_le_of_lt hbound (max_lt hcomp.1 hcomp.2)
  exact hbad hgood

theorem hasSum_formalLogOnePlusProductArgument_logDegree_monomialValue_pair_sigma_ofWithZeroValuation_scaled
    [Algebra ℚ K]
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {p : ℕ} [Fact p.Prime] (e : ℕ) (x y : K)
    (hnK : ∀ n : ℕ, (((n + 1 : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n + 1 : ℕ) : K)) =
        WithZero.exp (-((e : ℤ) * (padicValNat p (n + 1) : ℤ))))
    (hvx : v x < (1 : WithZero (Multiplicative ℤ)))
    (hvy : v y < (1 : WithZero (Multiplicative ℤ)))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K) :
    letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
    HasSum
      (fun qd : Sigma fun _ : ℕ => Fin 2 →₀ ℕ =>
        PowerSeries.coeff qd.1 (PowerSeries.log K) *
          MvPowerSeries.coeff qd.2
            ((formalLogOnePlusProductArgument K) ^ qd.1) *
          mvPowerSeriesMonomialValue
            (fun i : Fin 2 => if i = 0 then x else y) qd.2)
      (logOnePlusSeriesFieldOfWithZeroValuation v (x + y + x * y) hnK) := by
  let : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  have harg :
      v (x + y + x * y) < (1 : WithZero (Multiplicative ℤ)) :=
    valuation_log_mul_argument_lt_one_of_lt_one v hvx hvy
  have houter :
      HasSum
        (fun q : ℕ =>
          PowerSeries.coeff q (PowerSeries.log K) *
            (x + y + x * y) ^ q)
        (logOnePlusSeriesFieldOfWithZeroValuation v
          (x + y + x * y) hnK) :=
    hasSum_powerSeries_log_eval_nat_logOnePlusSeriesField_ofWithZeroValuation_scaled
      (v := v) (p := p) e (x + y + x * y) hnK hnval harg hcomplete
  have hinner :
      ∀ q : ℕ,
        HasSum
          (fun d : Fin 2 →₀ ℕ =>
            PowerSeries.coeff q (PowerSeries.log K) *
              MvPowerSeries.coeff d
                ((formalLogOnePlusProductArgument K) ^ q) *
              mvPowerSeriesMonomialValue
                (fun i : Fin 2 => if i = 0 then x else y) d)
          (PowerSeries.coeff q (PowerSeries.log K) *
            (x + y + x * y) ^ q) := by
    intro q
    exact
      hasSum_formalLogOnePlusProductArgument_pow_monomialValue_pair_mul_left
        K (PowerSeries.coeff q (PowerSeries.log K)) x y q
  have hsigma :=
    summable_formalLogOnePlusProductArgument_logDegree_monomialValue_pair_ofWithZeroValuation_scaled
      (v := v) (p := p) e x y hnK hnval hvx hvy hcomplete
  exact HasSum.sigma_of_hasSum houter hinner hsigma

theorem hasSum_formalLogOnePlusProductArgument_logSubst_monomialValue_pair_ofWithZeroValuation_scaled
    [Algebra ℚ K]
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {p : ℕ} [Fact p.Prime] (e : ℕ) (x y : K)
    (hnK : ∀ n : ℕ, (((n + 1 : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n + 1 : ℕ) : K)) =
        WithZero.exp (-((e : ℤ) * (padicValNat p (n + 1) : ℤ))))
    (hvx : v x < (1 : WithZero (Multiplicative ℤ)))
    (hvy : v y < (1 : WithZero (Multiplicative ℤ)))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K) :
    letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
    HasSum
      (fun d : Fin 2 →₀ ℕ =>
        MvPowerSeries.coeff d
            (PowerSeries.subst (formalLogOnePlusProductArgument K) (PowerSeries.log K)) *
          mvPowerSeriesMonomialValue
            (fun i : Fin 2 => if i = 0 then x else y) d)
      (logOnePlusSeriesFieldOfWithZeroValuation v (x + y + x * y) hnK) := by
  let : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  let sigmaTerm : (Sigma fun _ : ℕ => Fin 2 →₀ ℕ) → K := fun qd =>
    PowerSeries.coeff qd.1 (PowerSeries.log K) *
      MvPowerSeries.coeff qd.2
        ((formalLogOnePlusProductArgument K) ^ qd.1) *
      mvPowerSeriesMonomialValue
        (fun i : Fin 2 => if i = 0 then x else y) qd.2
  have hsigma :
      HasSum sigmaTerm
        (logOnePlusSeriesFieldOfWithZeroValuation v
          (x + y + x * y) hnK) := by
    simpa [sigmaTerm] using
      hasSum_formalLogOnePlusProductArgument_logDegree_monomialValue_pair_sigma_ofWithZeroValuation_scaled
        (v := v) (p := p) e x y hnK hnval hvx hvy hcomplete
  let swap :
      (Sigma fun _ : (Fin 2 →₀ ℕ) => ℕ) ≃
        (Sigma fun _ : ℕ => Fin 2 →₀ ℕ) :=
    { toFun := fun dq => ⟨dq.2, dq.1⟩
      invFun := fun qd => ⟨qd.2, qd.1⟩
      left_inv := by intro dq; cases dq; rfl
      right_inv := by intro qd; cases qd; rfl }
  have hswapped :
      HasSum (sigmaTerm ∘ swap)
        (logOnePlusSeriesFieldOfWithZeroValuation v
          (x + y + x * y) hnK) :=
    (swap.hasSum_iff).2 hsigma
  have hfiber :
      ∀ d : Fin 2 →₀ ℕ,
        HasSum
          (fun q : ℕ => (sigmaTerm ∘ swap) ⟨d, q⟩)
          (MvPowerSeries.coeff d
              (PowerSeries.subst (formalLogOnePlusProductArgument K) (PowerSeries.log K)) *
            mvPowerSeriesMonomialValue
              (fun i : Fin 2 => if i = 0 then x else y) d) := by
    intro d
    let monomial :=
      mvPowerSeriesMonomialValue
        (fun i : Fin 2 => if i = 0 then x else y) d
    let fiberTerm : ℕ → K := fun q =>
      PowerSeries.coeff q (PowerSeries.log K) *
        MvPowerSeries.coeff d
          ((formalLogOnePlusProductArgument K) ^ q) * monomial
    have hfinite :
        HasSum fiberTerm
          (∑ q ∈ Finset.range (Finsupp.degree d + 1), fiberTerm q) := by
      apply hasSum_sum_of_ne_finset_zero
      intro q hq
      have hqge : Finsupp.degree d + 1 ≤ q := by
        simpa only [Finset.mem_range, not_lt] using hq
      have hdegree : Finsupp.degree d < q := Nat.lt_of_succ_le hqge
      have hzero :=
        formalLogOnePlusProductArgument_pow_coeff_eq_zero_of_degree_lt
          K q d hdegree
      simp [fiberTerm, hzero]
    have hsum :
        (∑ q ∈ Finset.range (Finsupp.degree d + 1), fiberTerm q) =
          MvPowerSeries.coeff d
              (PowerSeries.subst (formalLogOnePlusProductArgument K)
                (PowerSeries.log K)) *
            monomial := by
      rw [formalLogOnePlusProductArgument_logSubst_coeff_eq_sum_range_degree_succ]
      simp only [smul_eq_mul, fiberTerm]
      rw [Finset.sum_mul]
    rw [hsum] at hfinite
    simpa [fiberTerm, monomial, sigmaTerm, swap, Function.comp_def] using hfinite
  exact hswapped.sigma hfiber

theorem logOnePlusSeriesField_mul_argument_eq_add_ofWithZeroValuation_scaled
    [Algebra ℚ K]
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {p : ℕ} [Fact p.Prime] (e : ℕ) (x y : K)
    (hnK : ∀ n : ℕ, (((n + 1 : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n + 1 : ℕ) : K)) =
        WithZero.exp (-((e : ℤ) * (padicValNat p (n + 1) : ℤ))))
    (hvx : v x < (1 : WithZero (Multiplicative ℤ)))
    (hvy : v y < (1 : WithZero (Multiplicative ℤ)))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K) :
    letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
    logOnePlusSeriesFieldOfWithZeroValuation v (x + y + x * y) hnK =
      logOnePlusSeriesFieldOfWithZeroValuation v x hnK +
        logOnePlusSeriesFieldOfWithZeroValuation v y hnK := by
  let : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  have hleft :=
    hasSum_formalLogOnePlusProductArgument_logSubst_monomialValue_pair_ofWithZeroValuation_scaled
      (v := v) (p := p) e x y hnK hnval hvx hvy hcomplete
  have hright :=
    hasSum_formalLogOnePlusProductRightSide_monomialValue_pair_ofWithZeroValuation_scaled
      (v := v) (p := p) e x y hnK hnval hvx hvy hcomplete
  exact formalLogOnePlusProductFormula_hasSum_monomialValue_eq
    (A := K) hleft hright

theorem principalUnitLogSeries_mul_eq_add_ofWithZeroValuation_scaled
    [Algebra ℚ K]
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    {p : ℕ} [Fact p.Prime] (e : ℕ)
    (u w : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) 1)
    (hnK : ∀ n : ℕ, (((n + 1 : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n + 1 : ℕ) : K)) =
        WithZero.exp (-((e : ℤ) * (padicValNat p (n + 1) : ℤ))))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K) :
    principalUnitLogSeriesOfWithZeroValuation v (u * w) hnK =
      principalUnitLogSeriesOfWithZeroValuation v u hnK +
        principalUnitLogSeriesOfWithZeroValuation v w hnK := by
  let x := principalUnitSubOneOfWithZeroValuation v u
  let y := principalUnitSubOneOfWithZeroValuation v w
  have hvx : v x < (1 : WithZero (Multiplicative ℤ)) := by
    simpa [x] using principalUnitSubOne_val_lt_one_ofWithZeroValuation v u
  have hvy : v y < (1 : WithZero (Multiplicative ℤ)) := by
    simpa [y] using principalUnitSubOne_val_lt_one_ofWithZeroValuation v w
  have hadd :=
    logOnePlusSeriesField_mul_argument_eq_add_ofWithZeroValuation_scaled
      (v := v) (p := p) e x y hnK hnval hvx hvy hcomplete
  rw [principalUnitLogSeries_mul_argument_ofWithZeroValuation]
  simpa [principalUnitLogSeriesOfWithZeroValuation, x, y] using hadd

noncomputable def principalUnitLogSeriesHomOfWithZeroValuationScaled
    [Algebra ℚ K]
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    {p : ℕ} [Fact p.Prime] (e : ℕ)
    (hnK : ∀ n : ℕ, (((n + 1 : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n + 1 : ℕ) : K)) =
        WithZero.exp (-((e : ℤ) * (padicValNat p (n + 1) : ℤ))))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K) :
    (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) 1 →*
      Multiplicative K where
  toFun u := Multiplicative.ofAdd
    (principalUnitLogSeriesOfWithZeroValuation v u hnK)
  map_one' := by simp
  map_mul' u w := by
    change
      Multiplicative.ofAdd
          (principalUnitLogSeriesOfWithZeroValuation v (u * w) hnK) =
        Multiplicative.ofAdd
          (principalUnitLogSeriesOfWithZeroValuation v u hnK +
            principalUnitLogSeriesOfWithZeroValuation v w hnK)
    rw [principalUnitLogSeries_mul_eq_add_ofWithZeroValuation_scaled
      (v := v) (p := p) e u w hnK hnval hcomplete]

@[simp] theorem principalUnitLogSeriesHomOfWithZeroValuationScaled_apply_toAdd
    [Algebra ℚ K]
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    {p : ℕ} [Fact p.Prime] (e : ℕ)
    (hnK : ∀ n : ℕ, (((n + 1 : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n + 1 : ℕ) : K)) =
        WithZero.exp (-((e : ℤ) * (padicValNat p (n + 1) : ℤ))))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K)
    (u : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) 1) :
    Multiplicative.toAdd
        (principalUnitLogSeriesHomOfWithZeroValuationScaled
          (v := v) (p := p) e hnK hnval hcomplete u) =
      principalUnitLogSeriesOfWithZeroValuation v u hnK := by
  rfl

end MultiplicativeIntegerValuation
end LocalFieldTheory.DiscreteValuationField

end
end


-- ValuedFieldTheory.LocalField.Analytic.FieldUnitLogExtension
section
noncomputable section

universe u

open ValuationTheory.DiscreteValuationField
open LocalFieldTheory.DiscreteValuationField

namespace LocalFieldTheory.DiscreteValuationField
namespace MultiplicativeIntegerValuation

variable {K : Type u} [Field K]

noncomputable def fieldUnitDecompositionLogHomWithUniformizerValue
    (F : CompleteDVF K) [Finite F.residueField]
    {A : Type*} [AddCommGroup A]
    (φ : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 →* Multiplicative A) (c : A) :
    CompleteDVF.higherPrincipalUnitGroup.fieldUnitDecompositionFactors F →*
      Multiplicative A where
  toFun z :=
    φ z.1.2 * Multiplicative.ofAdd (Multiplicative.toAdd z.2 • c)
  map_one' := by simp
  map_mul' z w := by
    apply Multiplicative.toAdd.injective
    change
      Multiplicative.toAdd (φ (z.1.2 * w.1.2)) +
          (Multiplicative.toAdd z.2 + Multiplicative.toAdd w.2) • c =
        (Multiplicative.toAdd (φ z.1.2) + Multiplicative.toAdd z.2 • c) +
          (Multiplicative.toAdd (φ w.1.2) + Multiplicative.toAdd w.2 • c)
    rw [φ.map_mul]
    simp only [toAdd_mul, add_zsmul]
    abel

@[simp] theorem fieldUnitDecompositionLogHomWithUniformizerValue_apply
    (F : CompleteDVF K) [Finite F.residueField]
    {A : Type*} [AddCommGroup A]
    (φ : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 →* Multiplicative A) (c : A)
    (z : CompleteDVF.higherPrincipalUnitGroup.fieldUnitDecompositionFactors F) :
    fieldUnitDecompositionLogHomWithUniformizerValue F φ c z =
      φ z.1.2 * Multiplicative.ofAdd (Multiplicative.toAdd z.2 • c) :=
  rfl

@[simp] theorem fieldUnitDecompositionLogHomWithUniformizerValue_root
    (F : CompleteDVF K) [Finite F.residueField]
    {A : Type*} [AddCommGroup A]
    (φ : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 →* Multiplicative A) (c : A)
    (ζ : CompleteDVF.higherPrincipalUnitGroup.residueRootsOfUnityGroup F) :
    fieldUnitDecompositionLogHomWithUniformizerValue F φ c
        ((ζ, 1), (1 : Multiplicative ℤ)) = 1 := by
  simp

@[simp] theorem fieldUnitDecompositionLogHomWithUniformizerValue_principal
    (F : CompleteDVF K) [Finite F.residueField]
    {A : Type*} [AddCommGroup A]
    (φ : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 →* Multiplicative A) (c : A)
    (u : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) :
    fieldUnitDecompositionLogHomWithUniformizerValue F φ c
        (((1 : CompleteDVF.higherPrincipalUnitGroup.residueRootsOfUnityGroup F), u),
          (1 : Multiplicative ℤ)) = φ u := by
  simp

@[simp] theorem fieldUnitDecompositionLogHomWithUniformizerValue_uniformizer
    (F : CompleteDVF K) [Finite F.residueField]
    {A : Type*} [AddCommGroup A]
    (φ : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 →* Multiplicative A) (c : A)
    (m : ℤ) :
    fieldUnitDecompositionLogHomWithUniformizerValue F φ c
        (((1 : CompleteDVF.higherPrincipalUnitGroup.residueRootsOfUnityGroup F),
            (1 : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1)),
          Multiplicative.ofAdd m) = Multiplicative.ofAdd (m • c) := by
  simp

noncomputable def fieldUnitLogHomWithUniformizerValue
    (F : CompleteDVF K) [Finite F.residueField]
    {A : Type*} [AddCommGroup A]
    (d : CompleteDVF.higherPrincipalUnitGroup.fieldUnitDecompositionFactors F ≃* Kˣ)
    (φ : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 →* Multiplicative A) (c : A) :
    Kˣ →* Multiplicative A :=
  (fieldUnitDecompositionLogHomWithUniformizerValue F φ c).comp
    d.symm.toMonoidHom

@[simp] theorem fieldUnitLogHomWithUniformizerValue_apply
    (F : CompleteDVF K) [Finite F.residueField]
    {A : Type*} [AddCommGroup A]
    (d : CompleteDVF.higherPrincipalUnitGroup.fieldUnitDecompositionFactors F ≃* Kˣ)
    (φ : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 →* Multiplicative A) (c : A) (x : Kˣ) :
    fieldUnitLogHomWithUniformizerValue F d φ c x =
      φ (d.symm x).1.2 *
        Multiplicative.ofAdd (Multiplicative.toAdd (d.symm x).2 • c) :=
  rfl

theorem fieldUnitLogHomWithUniformizerValue_apply_of_decomposition_eq
    (F : CompleteDVF K) [Finite F.residueField]
    {A : Type*} [AddCommGroup A]
    (d : CompleteDVF.higherPrincipalUnitGroup.fieldUnitDecompositionFactors F ≃* Kˣ)
    (φ : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 →* Multiplicative A) (c : A)
    (z : CompleteDVF.higherPrincipalUnitGroup.fieldUnitDecompositionFactors F)
    {x : Kˣ} (hx : d z = x) :
    fieldUnitLogHomWithUniformizerValue F d φ c x =
      φ z.1.2 * Multiplicative.ofAdd (Multiplicative.toAdd z.2 • c) := by
  subst x
  simp

theorem fieldUnitLogHomWithUniformizerValue_eq_of_principal_decomposition
    (F : CompleteDVF K) [Finite F.residueField]
    {A : Type*} [AddCommGroup A]
    (d : CompleteDVF.higherPrincipalUnitGroup.fieldUnitDecompositionFactors F ≃* Kˣ)
    (φ : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 →* Multiplicative A) (c : A)
    (u : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) {x : Kˣ}
    (hx :
      d (((1 : CompleteDVF.higherPrincipalUnitGroup.residueRootsOfUnityGroup F), u),
          (1 : Multiplicative ℤ)) = x) :
    fieldUnitLogHomWithUniformizerValue F d φ c x = φ u := by
  simpa using
    fieldUnitLogHomWithUniformizerValue_apply_of_decomposition_eq
      F d φ c
      (((1 : CompleteDVF.higherPrincipalUnitGroup.residueRootsOfUnityGroup F), u),
        (1 : Multiplicative ℤ)) hx

theorem fieldUnitLogHomWithUniformizerValue_eq_of_completeDVF_principal
    (F : CompleteDVF K) [Finite F.residueField]
    {π : F.valuationSubring} (hπ : F.valuation.IsUniformizer (π : K))
    {A : Type*} [AddCommGroup A]
    (φ : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 →* Multiplicative A) (c : A)
    (u : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) :
    fieldUnitLogHomWithUniformizerValue F
        (CompleteDVF.higherPrincipalUnitGroup.fieldUnitsEquivRootsPrincipalUnitsUniformizer_of_completeDVF
          F hπ) φ c
        (CompleteDVF.higherPrincipalUnitGroup.valuationSubringUnitFieldUnitHom F
          (u : F.valuationSubringˣ)) = φ u := by
  apply fieldUnitLogHomWithUniformizerValue_eq_of_principal_decomposition
    (F := F)
    (d :=
      CompleteDVF.higherPrincipalUnitGroup.fieldUnitsEquivRootsPrincipalUnitsUniformizer_of_completeDVF
        F hπ)
    (φ := φ) (c := c) (u := u)
  simp [CompleteDVF.higherPrincipalUnitGroup.fieldUnitsEquivRootsPrincipalUnitsUniformizer_of_completeDVF_apply]

theorem continuous_fieldUnitDecompositionLogHomWithUniformizerValue
    [TopologicalSpace K] (F : CompleteDVF K) [Finite F.residueField]
    {A : Type*} [AddCommGroup A] [TopologicalSpace A]
    [IsTopologicalAddGroup A]
    (φ : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 →* Multiplicative A) (c : A)
    (hφ : Continuous φ) :
    Continuous (fieldUnitDecompositionLogHomWithUniformizerValue F φ c) := by
  have hprincipal :
      Continuous
        (fun z :
            CompleteDVF.higherPrincipalUnitGroup.fieldUnitDecompositionFactors F =>
          φ z.1.2) :=
    hφ.comp (continuous_snd.comp continuous_fst)
  have huniformizer :
      Continuous
        (fun z :
            CompleteDVF.higherPrincipalUnitGroup.fieldUnitDecompositionFactors F =>
          Multiplicative.ofAdd (Multiplicative.toAdd z.2 • c)) := by
    have hdisc :
        Continuous
          (fun m : Multiplicative ℤ =>
            Multiplicative.ofAdd (Multiplicative.toAdd m • c)) :=
      continuous_of_discreteTopology
    exact hdisc.comp continuous_snd
  exact hprincipal.mul huniformizer

theorem continuous_fieldUnitLogHomWithUniformizerValue
    [TopologicalSpace K] (F : CompleteDVF K) [Finite F.residueField]
    {A : Type*} [AddCommGroup A] [TopologicalSpace A]
    [IsTopologicalAddGroup A]
    (d : CompleteDVF.higherPrincipalUnitGroup.fieldUnitDecompositionFactors F ≃ₜ* Kˣ)
    (φ : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 →* Multiplicative A) (c : A)
    (hφ : Continuous φ) :
    Continuous (fieldUnitLogHomWithUniformizerValue F d.toMulEquiv φ c) := by
  exact
    (continuous_fieldUnitDecompositionLogHomWithUniformizerValue F φ c hφ).comp
      d.symm.continuous

noncomputable def uniformizerLogValueKilling
    (F : CompleteDVF K) [Finite F.residueField] [CharZero K]
    (d : CompleteDVF.higherPrincipalUnitGroup.fieldUnitDecompositionFactors F ≃* Kˣ)
    (φ : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 →* Multiplicative K) (a : Kˣ) : K :=
  -(((Multiplicative.toAdd (d.symm a).2 : ℤ) : K)⁻¹ *
      Multiplicative.toAdd (φ (d.symm a).1.2))

theorem fieldUnitLogHomWithUniformizerValue_uniformizerLogValueKilling
    (F : CompleteDVF K) [Finite F.residueField] [CharZero K]
    (d : CompleteDVF.higherPrincipalUnitGroup.fieldUnitDecompositionFactors F ≃* Kˣ)
    (φ : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1 →* Multiplicative K) (a : Kˣ)
    (ha : Multiplicative.toAdd (d.symm a).2 ≠ 0) :
    fieldUnitLogHomWithUniformizerValue F d φ
        (uniformizerLogValueKilling F d φ a) a = 1 := by
  apply Multiplicative.toAdd.injective
  change
    Multiplicative.toAdd (φ (d.symm a).1.2) +
        Multiplicative.toAdd (d.symm a).2 •
          uniformizerLogValueKilling F d φ a = 0
  rw [uniformizerLogValueKilling]
  simp [zsmul_eq_mul, ha]

end MultiplicativeIntegerValuation
end LocalFieldTheory.DiscreteValuationField
end
end


-- ValuedFieldTheory.LocalField.DiscreteValuationField.PadicField
section
noncomputable section

namespace LocalFieldTheory.DiscreteValuationField
namespace Examples
namespace Qp

open Filter
open scoped Topology
open scoped WithZero

open ValuationTheory.DiscreteValuationField
open LocalFieldTheory.DiscreteValuationField

noncomputable def padicMulValuationNhds
    (p : ℕ) [Fact p.Prime] (x : ℚ_[p]) : Filter ℚ_[p] :=
  @nhds ℚ_[p] (@UniformSpace.toTopologicalSpace ℚ_[p]
    (Valued.mk' (Padic.mulValuation (p := p))).toUniformSpace) x

theorem padicMulValuationNhds_eq_valuedNhds
    (p : ℕ) [Fact p.Prime] (x : ℚ_[p]) :
    padicMulValuationNhds p x =
      @nhds ℚ_[p] (@UniformSpace.toTopologicalSpace ℚ_[p]
        (Valued.mk' (Padic.mulValuation (p := p))).toUniformSpace) x :=
  rfl

abbrev padicDVRValuation (p : ℕ) [Fact p.Prime] :
    Valuation ℚ_[p] ℤᵐ⁰ :=
  (IsDiscreteValuationRing.maximalIdeal ℤ_[p]).valuation ℚ_[p]

noncomputable def padicIntEquivValuationSubring
    (p : ℕ) [Fact p.Prime] :
    ℤ_[p] ≃+* (padicDVRValuation p).valuationSubring :=
  IsDiscreteValuationRing.equivValuationSubring (A := ℤ_[p]) (K := ℚ_[p])

@[simp]
theorem padicIntEquivValuationSubring_coe
    (p : ℕ) [Fact p.Prime] (x : ℤ_[p]) :
    ((padicIntEquivValuationSubring p x :
        (padicDVRValuation p).valuationSubring) : ℚ_[p]) =
      (x : ℚ_[p]) :=
  rfl

noncomputable def padicIntResidueFieldEquivZMod
    (p : ℕ) [Fact p.Prime] :
    IsLocalRing.ResidueField ℤ_[p] ≃+* ZMod p :=
  PadicInt.residueField

theorem padicInt_residueField_finite
    (p : ℕ) [Fact p.Prime] :
    Finite (IsLocalRing.ResidueField ℤ_[p]) :=
  Finite.of_equiv (ZMod p)
    (padicIntResidueFieldEquivZMod p).symm.toEquiv

instance padicDVRValuation_isRankOneDiscrete
    (p : ℕ) [Fact p.Prime] :
    (padicDVRValuation p).IsRankOneDiscrete := by
  dsimp [padicDVRValuation]
  infer_instance

theorem padicDVRValuation_apply_p
    (p : ℕ) [Fact p.Prime] :
    padicDVRValuation p (p : ℚ_[p]) =
      WithZero.exp (-1 : ℤ) := by
  change (IsDiscreteValuationRing.maximalIdeal ℤ_[p]).valuation ℚ_[p]
      (((p : ℤ_[p]) : ℚ_[p])) = WithZero.exp (-1 : ℤ)
  calc
    (IsDiscreteValuationRing.maximalIdeal ℤ_[p]).valuation ℚ_[p]
        (((p : ℤ_[p]) : ℚ_[p])) =
        (IsDiscreteValuationRing.maximalIdeal ℤ_[p]).intValuation
          (p : ℤ_[p]) := by
      simpa using
        (IsDiscreteValuationRing.maximalIdeal ℤ_[p]).valuation_of_algebraMap
          (K := ℚ_[p]) (p : ℤ_[p])
    _ = WithZero.exp (-1 : ℤ) :=
      IsDedekindDomain.HeightOneSpectrum.intValuation_singleton
        (IsDiscreteValuationRing.maximalIdeal ℤ_[p])
        (by exact_mod_cast (Fact.out : Nat.Prime p).ne_zero)
        PadicInt.maximalIdeal_eq_span_p

theorem padicDVRValuation_isUniformizer_p
    (p : ℕ) [Fact p.Prime] :
    (padicDVRValuation p).IsUniformizer (p : ℚ_[p]) :=
  WithZeroValuation.isUniformizer_of_valuation_eq_exp_neg_one
    (padicDVRValuation p) (p : ℚ_[p])
    (padicDVRValuation_apply_p p)

theorem padicDVRValuation_isAdicComplete
    (p : ℕ) [Fact p.Prime] :
    IsAdicComplete
      (IsLocalRing.maximalIdeal (padicDVRValuation p).valuationSubring)
      (padicDVRValuation p).valuationSubring := by
  let e : ℤ_[p] ≃+* (padicDVRValuation p).valuationSubring :=
    padicIntEquivValuationSubring p
  let : Algebra ℤ_[p] (padicDVRValuation p).valuationSubring :=
    e.toRingHom.toAlgebra
  let eLin : ℤ_[p] ≃ₗ[ℤ_[p]] (padicDVRValuation p).valuationSubring :=
    { toFun := e
      invFun := e.symm
      left_inv := e.left_inv
      right_inv := e.right_inv
      map_add' := e.map_add
      map_smul' := by
        intro r x
        change e (r * x) =
          (algebraMap ℤ_[p] (padicDVRValuation p).valuationSubring r) * e x
        simp [RingHom.algebraMap_toAlgebra] }
  have hcompleteZp :
      IsAdicComplete (IsLocalRing.maximalIdeal ℤ_[p]) ℤ_[p] :=
    inferInstance
  let : IsAdicComplete (IsLocalRing.maximalIdeal ℤ_[p]) ℤ_[p] :=
    hcompleteZp
  have hcompleteAsZp :
      IsAdicComplete
        (IsLocalRing.maximalIdeal ℤ_[p])
        (padicDVRValuation p).valuationSubring :=
    isAdicComplete_of_linearEquiv
      (M := ℤ_[p]) (N := (padicDVRValuation p).valuationSubring)
      (IsLocalRing.maximalIdeal ℤ_[p]) eLin
  have hcompleteMap :
      IsAdicComplete
        ((IsLocalRing.maximalIdeal ℤ_[p]).map
          (algebraMap ℤ_[p] (padicDVRValuation p).valuationSubring))
        (padicDVRValuation p).valuationSubring :=
    (isAdicComplete_map_algebraMap_iff
      (I := IsLocalRing.maximalIdeal ℤ_[p])
      (S := (padicDVRValuation p).valuationSubring)).2 hcompleteAsZp
  have hmem (x : ℤ_[p]) :
      algebraMap ℤ_[p] (padicDVRValuation p).valuationSubring x ∈
          IsLocalRing.maximalIdeal (padicDVRValuation p).valuationSubring ↔
        x ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
    simp only [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    constructor
    · intro hx hunit
      exact hx (hunit.map (algebraMap ℤ_[p]
        (padicDVRValuation p).valuationSubring))
    · intro hx hunit
      apply hx
      have hpre := hunit.map e.symm.toRingHom
      simpa [RingHom.algebraMap_toAlgebra] using hpre
  have hmapMax :
      (IsLocalRing.maximalIdeal ℤ_[p]).map
          (algebraMap ℤ_[p] (padicDVRValuation p).valuationSubring) =
        IsLocalRing.maximalIdeal (padicDVRValuation p).valuationSubring := by
    apply le_antisymm
    · rw [Ideal.map_le_iff_le_comap]
      intro x hx
      exact (hmem x).2 hx
    · intro y hy
      have hx :
          e.symm y ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
        apply (hmem (e.symm y)).1
        simpa [RingHom.algebraMap_toAlgebra] using hy
      have hmap :=
        Ideal.mem_map_of_mem
          (algebraMap ℤ_[p] (padicDVRValuation p).valuationSubring) hx
      simpa [RingHom.algebraMap_toAlgebra] using hmap
  simpa [hmapMax] using hcompleteMap

instance padicDVRValuation_isCompleteDiscrete
    (p : ℕ) [Fact p.Prime] :
    Valuation.IsCompleteDiscrete (padicDVRValuation p) where
  isAdicComplete := padicDVRValuation_isAdicComplete p

noncomputable def padicCompleteDVF
    (p : ℕ) [Fact p.Prime] :
    CompleteDVF ℚ_[p] where
  ValueGroup := ℤᵐ⁰
  valuation := padicDVRValuation p
  instCompleteDiscrete := inferInstance

theorem padicCompleteDVF_residueField_finite
    (p : ℕ) [Fact p.Prime] :
    Finite (padicCompleteDVF p).residueField := by
  let e : ℤ_[p] ≃+* (padicDVRValuation p).valuationSubring :=
    padicIntEquivValuationSubring p
  let : Finite (IsLocalRing.ResidueField ℤ_[p]) :=
    padicInt_residueField_finite p
  have hfiniteVal :
      Finite (IsLocalRing.ResidueField
        (padicDVRValuation p).valuationSubring) :=
    Finite.of_equiv (IsLocalRing.ResidueField ℤ_[p])
      (IsLocalRing.ResidueField.mapEquiv e)
  simpa [padicCompleteDVF, CompleteDVF.residueField,
    CompleteDVF.valuationSubring, CompleteDVF.toDVF] using hfiniteVal

theorem padicCompleteDVF_residueField_card
    (p : ℕ) [Fact p.Prime] :
    Nat.card (padicCompleteDVF p).residueField = p := by
  let eO : ℤ_[p] ≃+* (padicDVRValuation p).valuationSubring :=
    padicIntEquivValuationSubring p
  let eRes :
      IsLocalRing.ResidueField (padicDVRValuation p).valuationSubring ≃+*
        ZMod p :=
    (IsLocalRing.ResidueField.mapEquiv eO).symm.trans
      (padicIntResidueFieldEquivZMod p)
  change
    Nat.card
        (IsLocalRing.ResidueField
          (padicDVRValuation p).valuationSubring) =
      p
  calc
    Nat.card
        (IsLocalRing.ResidueField
          (padicDVRValuation p).valuationSubring) =
        Nat.card (ZMod p) :=
      Nat.card_congr eRes.toEquiv
    _ = p := Nat.card_zmod p

noncomputable def padicLocalField
    (p : ℕ) [Fact p.Prime] :
    LocalField ℚ_[p] := by
  let F : CompleteDVF ℚ_[p] := padicCompleteDVF p
  haveI : Finite F.residueField := by
    simpa [F] using padicCompleteDVF_residueField_finite p
  exact { toCompleteDVF := F }

theorem padic_mulValuation_natCast_of_ne_zero
    (p n : ℕ) [Fact p.Prime] (hn : n ≠ 0) :
    Padic.mulValuation (p := p) ((n : ℕ) : ℚ_[p]) =
      WithZero.exp (-(padicValNat p n : ℤ)) := by
  have hnQp : (((n : ℕ) : ℚ_[p]) ≠ 0) :=
    Nat.cast_ne_zero.mpr hn
  simp [Padic.mulValuation, hnQp, Nat.padicValNat_def]

theorem padic_mulValuation_logSeries_denominator
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Padic.mulValuation (p := p) ((n + 1 : ℕ) : ℚ_[p]) =
      WithZero.exp (-(padicValNat p (n + 1) : ℤ)) := by
  simpa using
    padic_mulValuation_natCast_of_ne_zero
      p (n + 1) (Nat.succ_ne_zero n)

theorem padic_mulValuation_expSeries_denominator
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Padic.mulValuation (p := p) ((n.factorial : ℕ) : ℚ_[p]) =
      WithZero.exp (-(padicValNat p n.factorial : ℤ)) := by
  simpa using
    padic_mulValuation_natCast_of_ne_zero
      p n.factorial (Nat.factorial_ne_zero n)

theorem tendsto_zero_logSeriesTermField_padic_mulValuation_of_lt_one
    (p : ℕ) [Fact p.Prime] (x : ℚ_[p])
    (hvx : Padic.mulValuation (p := p) x <
      (1 : WithZero (Multiplicative ℤ))) :
    Tendsto
      (fun n : ℕ =>
        MultiplicativeIntegerValuation.logSeriesTermField x
          (fun n => Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)) n)
      atTop (padicMulValuationNhds p (0 : ℚ_[p])) := by
  rw [padicMulValuationNhds_eq_valuedNhds]
  exact
    MultiplicativeIntegerValuation.tendsto_zero_logSeriesTermField_ofWithZeroValuation_of_lt_one
      (v := Padic.mulValuation (p := p)) (p := p) x
      (fun n => Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
      (padic_mulValuation_logSeries_denominator p) hvx

theorem tendsto_zero_signedLogSeriesTermField_padic_mulValuation_of_lt_one
    (p : ℕ) [Fact p.Prime] (x : ℚ_[p])
    (hvx : Padic.mulValuation (p := p) x <
      (1 : WithZero (Multiplicative ℤ))) :
    Tendsto
      (fun n : ℕ =>
        MultiplicativeIntegerValuation.signedLogSeriesTermField x
          (fun n => Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)) n)
      atTop (padicMulValuationNhds p (0 : ℚ_[p])) := by
  rw [padicMulValuationNhds_eq_valuedNhds]
  exact
    MultiplicativeIntegerValuation.tendsto_zero_signedLogSeriesTermField_ofWithZeroValuation_of_lt_one
      (v := Padic.mulValuation (p := p)) (p := p) x
      (fun n => Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
      (padic_mulValuation_logSeries_denominator p) hvx

theorem tendsto_zero_expSeriesTermField_padic_mulValuation_of_lt_exp_neg_one
    (p : ℕ) [Fact p.Prime] (x : ℚ_[p])
    (hvx : Padic.mulValuation (p := p) x < WithZero.exp (-1 : ℤ)) :
    Tendsto
      (fun n : ℕ =>
        MultiplicativeIntegerValuation.expSeriesTermField x
          (fun n => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)) n)
      atTop (padicMulValuationNhds p (0 : ℚ_[p])) := by
  rw [padicMulValuationNhds_eq_valuedNhds]
  exact
    MultiplicativeIntegerValuation.tendsto_zero_expSeriesTermField_ofWithZeroValuation_of_lt_exp_neg_one
      (v := Padic.mulValuation (p := p)) (p := p) x
      (fun n => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
      (padic_mulValuation_expSeries_denominator p) hvx

theorem mem_rootsOfUnity_padic_iff
    (p m : ℕ) [Fact p.Prime] (ζ : (ℚ_[p])ˣ) :
    ζ ∈ rootsOfUnity (p ^ m) ℚ_[p] ↔ ζ ^ (p ^ m) = 1 :=
  mem_rootsOfUnity (p ^ m) ζ

theorem mem_rootsOfUnity_padic_iff_coe_pow
    (p m : ℕ) [Fact p.Prime] (ζ : (ℚ_[p])ˣ) :
    ζ ∈ rootsOfUnity (p ^ m) ℚ_[p] ↔
      ((ζ : ℚ_[p]) ^ (p ^ m) = 1) :=
  mem_rootsOfUnity' (p ^ m) ζ

theorem one_mem_rootsOfUnity_padic
    (p m : ℕ) [Fact p.Prime] :
    (1 : (ℚ_[p])ˣ) ∈ rootsOfUnity (p ^ m) ℚ_[p] :=
  (mem_rootsOfUnity_padic_iff p m 1).2 (by simp)

theorem primitiveRoot_isRoot_cyclotomic_padic
    (p m : ℕ) [Fact p.Prime] {ζ : ℚ_[p]}
    (hζ : IsPrimitiveRoot ζ (p ^ m)) :
    (Polynomial.cyclotomic (p ^ m) ℚ_[p]).IsRoot ζ := by
  exact IsPrimitiveRoot.isRoot_cyclotomic
    (pow_pos (Fact.out : Nat.Prime p).pos m) hζ

end Qp
end Examples
end LocalFieldTheory.DiscreteValuationField

end
end


-- ClassFieldTheory.LubinTate.Padic.ChangedUniformizerCoefficient
section
noncomputable section

namespace LubinTate

open LocalFieldTheory.DiscreteValuationField
open LocalFieldTheory.DiscreteValuationField.Examples.Qp

abbrev padicCompletedUnramifiedWittRing (p : ℕ) [Fact p.Prime] :=
  WittVector p (AlgebraicClosure (ZMod p))

noncomputable def padicIntToCompletedUnramifiedWittRing
    (p : ℕ) [Fact p.Prime] :
    ℤ_[p] →+* padicCompletedUnramifiedWittRing p :=
  (WittVector.map
      (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)))).comp
    (WittVector.equiv p).symm.toRingHom

theorem padicIntToCompletedUnramifiedWittRing_frobenius
    (p : ℕ) [Fact p.Prime] (z : ℤ_[p]) :
    WittVector.frobenius
        (padicIntToCompletedUnramifiedWittRing p z) =
      padicIntToCompletedUnramifiedWittRing p z := by
  apply WittVector.ext
  intro n
  simp only [padicIntToCompletedUnramifiedWittRing,
    RingHom.comp_apply, WittVector.coeff_frobenius_charP,
    WittVector.map_coeff]
  rw [← map_pow, ZMod.pow_card]

noncomputable def padicValuationSubringToCompletedUnramifiedWittRing
    (p : ℕ) [Fact p.Prime] :
    (padicLocalField p).valuationSubring →+*
      padicCompletedUnramifiedWittRing p := by
  change (padicDVRValuation p).valuationSubring →+*
    padicCompletedUnramifiedWittRing p
  exact
    (padicIntToCompletedUnramifiedWittRing p).comp
      (padicIntEquivValuationSubring p).symm.toRingHom

@[simp]
theorem padicValuationSubringToCompletedUnramifiedWittRing_uniformizer
    (p : ℕ) [Fact p.Prime] :
    padicValuationSubringToCompletedUnramifiedWittRing p
        (padicIntEquivValuationSubring p (p : ℤ_[p])) =
      (p : padicCompletedUnramifiedWittRing p) := by
  change
    padicIntToCompletedUnramifiedWittRing p
        ((padicIntEquivValuationSubring p).symm
          (padicIntEquivValuationSubring p (p : ℤ_[p]))) =
      (p : padicCompletedUnramifiedWittRing p)
  rw [RingEquiv.symm_apply_apply, map_natCast]

theorem padicValuationSubringToCompletedUnramifiedWittRing_frobenius
    (p : ℕ) [Fact p.Prime]
    (z : (padicLocalField p).valuationSubring) :
    WittVector.frobenius
        (padicValuationSubringToCompletedUnramifiedWittRing p z) =
      padicValuationSubringToCompletedUnramifiedWittRing p z := by
  change
    WittVector.frobenius
        (padicIntToCompletedUnramifiedWittRing p
          ((padicIntEquivValuationSubring p).symm z)) =
      padicIntToCompletedUnramifiedWittRing p
        ((padicIntEquivValuationSubring p).symm z)
  exact
    padicIntToCompletedUnramifiedWittRing_frobenius p
      ((padicIntEquivValuationSubring p).symm z)

noncomputable def padicValuationUnitToCompletedUnramifiedWittUnit
    (p : ℕ) [Fact p.Prime] :
    (padicLocalField p).valuationSubringˣ →*
      (padicCompletedUnramifiedWittRing p)ˣ :=
  Units.map
    (padicValuationSubringToCompletedUnramifiedWittRing p).toMonoidHom

theorem completedUnramifiedWittUnit_coeff_zero_ne_zero
    (p : ℕ) [Fact p.Prime]
    (u : (padicCompletedUnramifiedWittRing p)ˣ) :
    ((u : padicCompletedUnramifiedWittRing p).coeff 0) ≠ 0 := by
  have hu :
      IsUnit
        (WittVector.constantCoeff
          (u : padicCompletedUnramifiedWittRing p)) :=
    u.isUnit.map WittVector.constantCoeff
  simpa only [WittVector.constantCoeff_apply] using hu.ne_zero

theorem padicChangedUniformizerRotation_coeff_zero_ne_zero
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) :
    (WittVector.frobeniusRotation p
      (show
        ((1 : padicCompletedUnramifiedWittRing p).coeff 0) ≠ 0 by
        simp)
      (completedUnramifiedWittUnit_coeff_zero_ne_zero p
        (padicValuationUnitToCompletedUnramifiedWittUnit p u))).coeff 0 ≠ 0 := by
  simpa only [WittVector.frobeniusRotation,
    WittVector.coeff_mk, WittVector.frobeniusRotationCoeff] using
    (WittVector.RecursionBase.solution_nonzero p
      (show
        ((1 : padicCompletedUnramifiedWittRing p).coeff 0) ≠ 0 by
        simp)
      (completedUnramifiedWittUnit_coeff_zero_ne_zero p
        (padicValuationUnitToCompletedUnramifiedWittUnit p u)))

noncomputable def padicChangedUniformizerLinearCoefficient
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) :
    (padicCompletedUnramifiedWittRing p)ˣ :=
  Classical.choose
    (WittVector.isUnit_of_coeff_zero_ne_zero
      (WittVector.frobeniusRotation p
        (show
          ((1 : padicCompletedUnramifiedWittRing p).coeff 0) ≠ 0 by
          simp)
        (completedUnramifiedWittUnit_coeff_zero_ne_zero p
          (padicValuationUnitToCompletedUnramifiedWittUnit p u)))
      (padicChangedUniformizerRotation_coeff_zero_ne_zero p u))

@[simp]
private theorem padicChangedUniformizerLinearCoefficient_coe
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) :
    (padicChangedUniformizerLinearCoefficient p u :
        padicCompletedUnramifiedWittRing p) =
      WittVector.frobeniusRotation p
        (show
          ((1 : padicCompletedUnramifiedWittRing p).coeff 0) ≠ 0 by
          simp)
        (completedUnramifiedWittUnit_coeff_zero_ne_zero p
          (padicValuationUnitToCompletedUnramifiedWittUnit p u)) :=
  Classical.choose_spec
    (WittVector.isUnit_of_coeff_zero_ne_zero
      (WittVector.frobeniusRotation p
        (show
          ((1 : padicCompletedUnramifiedWittRing p).coeff 0) ≠ 0 by
          simp)
        (completedUnramifiedWittUnit_coeff_zero_ne_zero p
          (padicValuationUnitToCompletedUnramifiedWittUnit p u)))
      (padicChangedUniformizerRotation_coeff_zero_ne_zero p u))

theorem padicChangedUniformizerLinearCoefficient_frobenius
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) :
    WittVector.frobenius
        (padicChangedUniformizerLinearCoefficient p u :
          padicCompletedUnramifiedWittRing p) =
      (padicChangedUniformizerLinearCoefficient p u :
          padicCompletedUnramifiedWittRing p) *
        (padicValuationUnitToCompletedUnramifiedWittUnit p u :
          padicCompletedUnramifiedWittRing p) := by
  rw [padicChangedUniformizerLinearCoefficient_coe]
  simpa only [mul_one] using
    (WittVector.frobenius_frobeniusRotation p
      (show
        ((1 : padicCompletedUnramifiedWittRing p).coeff 0) ≠ 0 by
        simp)
      (completedUnramifiedWittUnit_coeff_zero_ne_zero p
        (padicValuationUnitToCompletedUnramifiedWittUnit p u)))

private noncomputable def padicChangedUniformizerCoefficientOperator
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ)
    (m : ℕ) :
    padicCompletedUnramifiedWittRing p →+
      padicCompletedUnramifiedWittRing p where
  toFun a :=
    (↑((padicValuationUnitToCompletedUnramifiedWittUnit p u)⁻¹) :
        padicCompletedUnramifiedWittRing p) *
      (p : padicCompletedUnramifiedWittRing p) ^ (m - 1) *
      WittVector.frobenius a
  map_zero' := by simp
  map_add' a b := by
    simp only [map_add, mul_add]

private theorem padicChangedUniformizerCoefficientOperator_maps_pow_succ
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ)
    (m : ℕ) (hm : 2 ≤ m) :
    let I : Ideal (padicCompletedUnramifiedWittRing p) :=
      Ideal.span ({(p : padicCompletedUnramifiedWittRing p)} : Set _)
    ∀ (n : ℕ) {x : padicCompletedUnramifiedWittRing p},
      x ∈ I ^ n →
        padicChangedUniformizerCoefficientOperator p u m x ∈
          I ^ (n + 1) := by
  dsimp only
  let W := padicCompletedUnramifiedWittRing p
  let I : Ideal W := Ideal.span ({(p : W)} : Set W)
  let φ : W →+* W := WittVector.frobenius
  have hφI : I.map φ = I := by
    dsimp only [I]
    rw [Ideal.map_span, Set.image_singleton]
    dsimp only [φ]
    rw [map_natCast]
  have hpI : (p : W) ∈ I :=
    Ideal.subset_span (Set.mem_singleton (p : W))
  have hmPos : 0 < m - 1 := by omega
  have hpPowI : (p : W) ^ (m - 1) ∈ I :=
    I.pow_mem_of_mem hpI (m - 1) hmPos
  have hcI :
      (↑((padicValuationUnitToCompletedUnramifiedWittUnit p u)⁻¹) : W) *
          (p : W) ^ (m - 1) ∈ I :=
    I.mul_mem_left
      (↑((padicValuationUnitToCompletedUnramifiedWittUnit p u)⁻¹) : W)
      hpPowI
  intro n x hx
  have hφxMap : φ x ∈ (I ^ n).map φ :=
    Ideal.mem_map_of_mem φ hx
  have hφx : φ x ∈ I ^ n := by
    rw [Ideal.map_pow φ I n, hφI] at hφxMap
    exact hφxMap
  have hmul :
      ((↑((padicValuationUnitToCompletedUnramifiedWittUnit p u)⁻¹) : W) *
          (p : W) ^ (m - 1)) * φ x ∈ I * I ^ n :=
    Ideal.mul_mem_mul hcI hφx
  change
    ((↑((padicValuationUnitToCompletedUnramifiedWittUnit p u)⁻¹) : W) *
          (p : W) ^ (m - 1)) * φ x ∈ I ^ (n + 1)
  rw [pow_succ, mul_comm (I ^ n) I]
  exact hmul

theorem existsUnique_padicChangedUniformizerCoefficient
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ)
    (m : ℕ) (hm : 2 ≤ m)
    (b : padicCompletedUnramifiedWittRing p) :
    ∃! a : padicCompletedUnramifiedWittRing p,
      a =
        b +
          (↑((padicValuationUnitToCompletedUnramifiedWittUnit p u)⁻¹) :
              padicCompletedUnramifiedWittRing p) *
            (p : padicCompletedUnramifiedWittRing p) ^ (m - 1) *
            WittVector.frobenius a := by
  let I : Ideal (padicCompletedUnramifiedWittRing p) :=
    Ideal.span
      ({(p : padicCompletedUnramifiedWittRing p)} : Set _)
  change
    ∃! a : padicCompletedUnramifiedWittRing p,
      a = b + padicChangedUniformizerCoefficientOperator p u m a
  exact
    IsAdicComplete.existsUnique_eq_add_of_maps_pow_succ
      I (padicChangedUniformizerCoefficientOperator p u m)
      (padicChangedUniformizerCoefficientOperator_maps_pow_succ
        p u m hm)
      b

end LubinTate

end
end


-- Catalan.Thaine.UnitPowerReflection
section
noncomputable section
namespace Catalan.Thaine

lemma exists_unit_of_power_in_integrally_closed
    (D K : Type*) [CommRing D] [IsDomain D] [IsIntegrallyClosed D]
    [Field K] [Algebra D K] [IsFractionRing D K]
    (q : ℕ) (hq : 0 < q) (b : K) (u : Dˣ)
    (hpower : algebraMap D K (u : D) = b ^ q) :
    ∃ v : Dˣ, algebraMap D K (v : D) = b := by
  have hbpow : IsIntegral D (b ^ q) :=
    IsIntegrallyClosed.isIntegral_iff.mpr ⟨(u : D), hpower⟩
  obtain ⟨v, hv⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow hq hbpow
  have hpowMap : algebraMap D K (v ^ q) = algebraMap D K (u : D) := by
    calc
      algebraMap D K (v ^ q) = (algebraMap D K v) ^ q := map_pow _ _ _
      _ = b ^ q := by rw [hv]
      _ = algebraMap D K (u : D) := hpower.symm
  have hpowD : v ^ q = (u : D) := IsFractionRing.injective D K hpowMap
  have hvpow : IsUnit (v ^ q) := by
    rw [hpowD]
    exact u.isUnit
  have hvunit : IsUnit v := (isUnit_pow_iff (Nat.ne_of_gt hq)).mp hvpow
  refine ⟨hvunit.unit, ?_⟩
  rw [hvunit.unit_spec]
  exact hv

end Catalan.Thaine
end
end

