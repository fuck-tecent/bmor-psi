import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book055LocalClassFieldTheory

-- ValuedFieldTheory.LocalField.Analytic.LogExpSeries.PrincipalUnitExp
section
open Filter
open Polynomial
open scoped Topology
open scoped PowerSeries.WithPiTopology
noncomputable section

noncomputable local instance instancePrincipalUnitExp1PropDecidable :
    (a : Prop) → Decidable a := @Classical.propDecidable


universe u

open ValuationTheory.DiscreteValuationField
open LocalFieldTheory.DiscreteValuationField

namespace LocalFieldTheory.DiscreteValuationField
namespace MultiplicativeIntegerValuation

variable {K : Type u} [Field K]

noncomputable def principalUnitExpSeriesOfWithZeroValuation
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    {p : ℕ} [Fact p.Prime] (x : K)
    (hnK : ∀ n : ℕ, (((n.factorial : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n.factorial : ℕ) : K)) =
        WithZero.exp (-(padicValNat p n.factorial : ℤ)))
    (hvx : v x < WithZero.exp (-1 : ℤ))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K) :
    (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) 1 := by
  let F : CompleteDVF.{u, 0} K := completeDVFOfWithZeroValuation v
  have hlt :
      v (expSeriesFieldOfWithZeroValuation v x hnK - 1) <
        (1 : WithZero (Multiplicative ℤ)) :=
    valuation_expSeriesField_sub_one_lt_one_ofWithZeroValuation_of_lt_exp_neg_one
      (v := v) (p := p) x hnK hnval hvx hcomplete
  let a : F.valuationSubring :=
    ⟨expSeriesFieldOfWithZeroValuation v x hnK - 1,
      (CompleteDVF.mem_valuationSubring_iff F
        (expSeriesFieldOfWithZeroValuation v x hnK - 1)).2
        (by
          change v (expSeriesFieldOfWithZeroValuation v x hnK - 1) ≤ 1
          exact le_of_lt hlt)⟩
  have ha : a ∈ F.maximalIdeal ^ 1 := by
    have ha0 : a ∈ F.maximalIdeal := by
      rw [CompleteDVF.mem_maximalIdeal_iff]
      change v (expSeriesFieldOfWithZeroValuation v x hnK - 1) < 1
      exact hlt
    simpa [pow_one] using ha0
  exact
    LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.principalUnitOneAddOfMemPowSubgroup
      F (n := 1) le_rfl a ha

noncomputable def principalUnitExpSeriesOfMaximalIdealPowOfWithZeroValuationScaled
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    {p : ℕ} [Fact p.Prime] (e n : ℕ)
    {π : (completeDVFOfWithZeroValuation v).valuationSubring}
    (hπ : v.IsUniformizer (π : K))
    (hπval : v (π : K) = WithZero.exp (-1 : ℤ))
    (hn : 1 ≤ n)
    (hlevel : (e : ℚ) / ((p : ℚ) - 1) < (n : ℚ))
    (hnK : ∀ m : ℕ, (((m.factorial : ℕ) : K) ≠ 0))
    (hnval : ∀ m : ℕ,
      v (((m.factorial : ℕ) : K)) =
        WithZero.exp (-((e : ℤ) * (padicValNat p m.factorial : ℤ))))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K)
    (a :
      ((completeDVFOfWithZeroValuation v).maximalIdeal ^ n :
        Ideal (completeDVFOfWithZeroValuation v).valuationSubring)) :
    (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) n := by
  let F : CompleteDVF.{u, 0} K := completeDVFOfWithZeroValuation v
  let x : K := ((a : F.valuationSubring) : K)
  have hxthreshold :
      ∀ hx : x ≠ 0,
        (e : ℚ) / ((p : ℚ) - 1) <
          ((ofWithZeroValuation v).val (Units.mk0 x hx) : ℚ) := by
    intro hx
    have hge :
        (n : ℤ) ≤
          (ofWithZeroValuation v).val (Units.mk0 x hx) := by
      simpa [F, x] using
        ofWithZeroValuation_val_ge_of_mem_maximalIdeal_pow
          (v := v) (π := π) hπ hπval n
          (a := (a : F.valuationSubring)) a.property hx
    exact lt_of_lt_of_le hlevel (by exact_mod_cast hge)
  have hbLe :
      v (expSeriesFieldOfWithZeroValuation v x hnK - 1) ≤
        (1 : WithZero (Multiplicative ℤ)) := by
    by_cases hx : x = 0
    · simp [x, hx]
    · have hv :
          v (expSeriesFieldOfWithZeroValuation v x hnK - 1) = v x :=
        valuation_expSeriesField_sub_one_eq_self_ofWithZeroValuation_scaled_of_threshold
          (v := v) (p := p) e (x := x) hx hnK hnval
          (hxthreshold hx) hcomplete
      have hxInt : v x ≤ (1 : WithZero (Multiplicative ℤ)) := by
        have hxMem : x ∈ F.valuation.valuationSubring := by
          change ((a : F.valuationSubring) : K) ∈ F.valuation.valuationSubring
          exact (a : F.valuationSubring).property
        have hxBound := (CompleteDVF.mem_valuationSubring_iff F x).1 hxMem
        change v x ≤ 1 at hxBound
        exact hxBound
      simpa [hv] using hxInt
  let b : F.valuationSubring :=
    ⟨expSeriesFieldOfWithZeroValuation v x hnK - 1,
      (CompleteDVF.mem_valuationSubring_iff F
        (expSeriesFieldOfWithZeroValuation v x hnK - 1)).2
        (by
          change v (expSeriesFieldOfWithZeroValuation v x hnK - 1) ≤ 1
          exact hbLe)⟩
  have hbmem : b ∈ F.maximalIdeal ^ n := by
    apply
      mem_maximalIdeal_pow_ofWithZeroValuation_val_ge
        (v := v) (π := π) hπ hπval n b
    intro hbne
    by_cases hx : x = 0
    · have hbzero : (b : K) = 0 := by
        simp [b, x, hx]
      exact False.elim (hbne hbzero)
    · have hv :
          v (b : K) = v x := by
        simpa [b] using
          valuation_expSeriesField_sub_one_eq_self_ofWithZeroValuation_scaled_of_threshold
            (v := v) (p := p) e (x := x) hx hnK hnval
            (hxthreshold hx) hcomplete
      have hge :
          (n : ℤ) ≤
            (ofWithZeroValuation v).val (Units.mk0 x hx) := by
        simpa [F, x] using
          ofWithZeroValuation_val_ge_of_mem_maximalIdeal_pow
            (v := v) (π := π) hπ hπval n
            (a := (a : F.valuationSubring)) a.property hx
      have hvaleq :
          (ofWithZeroValuation v).val (Units.mk0 (b : K) hbne) =
            (ofWithZeroValuation v).val (Units.mk0 x hx) := by
        simp [ofWithZeroValuation_val, hv]
      rw [hvaleq]
      exact hge
  exact
    LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.principalUnitOneAddOfMemPowSubgroup
      F hn b hbmem

@[simp] theorem principalUnitExpSeries_maximalIdealPow_val_ofWithZeroValuationScaled
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    {p : ℕ} [Fact p.Prime] (e n : ℕ)
    {π : (completeDVFOfWithZeroValuation v).valuationSubring}
    (hπ : v.IsUniformizer (π : K))
    (hπval : v (π : K) = WithZero.exp (-1 : ℤ))
    (hn : 1 ≤ n)
    (hlevel : (e : ℚ) / ((p : ℚ) - 1) < (n : ℚ))
    (hnK : ∀ m : ℕ, (((m.factorial : ℕ) : K) ≠ 0))
    (hnval : ∀ m : ℕ,
      v (((m.factorial : ℕ) : K)) =
        WithZero.exp (-((e : ℤ) * (padicValNat p m.factorial : ℤ))))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K)
    (a :
      ((completeDVFOfWithZeroValuation v).maximalIdeal ^ n :
        Ideal (completeDVFOfWithZeroValuation v).valuationSubring)) :
    let F : CompleteDVF.{u, 0} K := completeDVFOfWithZeroValuation v
    ((((principalUnitExpSeriesOfMaximalIdealPowOfWithZeroValuationScaled
        (v := v) (p := p) e n (π := π) hπ hπval hn hlevel
        hnK hnval hcomplete a : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) n) :
        F.valuationSubringˣ) : F.valuationSubring) : K) =
      expSeriesFieldOfWithZeroValuation v
        (((a : F.valuationSubring) : K)) hnK := by
  simp [principalUnitExpSeriesOfMaximalIdealPowOfWithZeroValuationScaled]

theorem principalUnitExpSeries_maximalIdealPow_add_eq_mul_ofWithZeroValuationScaled
    [Algebra ℚ K]
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    {p : ℕ} [Fact p.Prime] (e n : ℕ)
    {π : (completeDVFOfWithZeroValuation v).valuationSubring}
    (hπ : v.IsUniformizer (π : K))
    (hπval : v (π : K) = WithZero.exp (-1 : ℤ))
    (hn : 1 ≤ n)
    (hlevel : (e : ℚ) / ((p : ℚ) - 1) < (n : ℚ))
    (hnK : ∀ m : ℕ, (((m.factorial : ℕ) : K) ≠ 0))
    (hnval : ∀ m : ℕ,
      v (((m.factorial : ℕ) : K)) =
        WithZero.exp (-((e : ℤ) * (padicValNat p m.factorial : ℤ))))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K)
    (a b :
      ((completeDVFOfWithZeroValuation v).maximalIdeal ^ n :
        Ideal (completeDVFOfWithZeroValuation v).valuationSubring)) :
    principalUnitExpSeriesOfMaximalIdealPowOfWithZeroValuationScaled
        (v := v) (p := p) e n (π := π) hπ hπval hn hlevel
        hnK hnval hcomplete (a + b) =
      principalUnitExpSeriesOfMaximalIdealPowOfWithZeroValuationScaled
          (v := v) (p := p) e n (π := π) hπ hπval hn hlevel
          hnK hnval hcomplete a *
        principalUnitExpSeriesOfMaximalIdealPowOfWithZeroValuationScaled
          (v := v) (p := p) e n (π := π) hπ hπval hn hlevel
          hnK hnval hcomplete b := by
  let F : CompleteDVF.{u, 0} K := completeDVFOfWithZeroValuation v
  let x : K := ((a : F.valuationSubring) : K)
  let y : K := ((b : F.valuationSubring) : K)
  have hlevelR : (e : ℝ) / ((p : ℝ) - 1) < (n : ℝ) := by
    exact_mod_cast hlevel
  have hxthreshold : ∀ hx : x ≠ 0,
      (e : ℝ) / ((p : ℝ) - 1) <
        ((ofWithZeroValuation v).val (Units.mk0 x hx) : ℝ) := by
    intro hx
    have hge :
        (n : ℤ) ≤
          (ofWithZeroValuation v).val (Units.mk0 x hx) := by
      simpa [F, x] using
        ofWithZeroValuation_val_ge_of_mem_maximalIdeal_pow
          (v := v) (π := π) hπ hπval n
          (a := (a : F.valuationSubring)) a.property hx
    exact lt_of_lt_of_le hlevelR (by exact_mod_cast hge)
  have hythreshold : ∀ hy : y ≠ 0,
      (e : ℝ) / ((p : ℝ) - 1) <
        ((ofWithZeroValuation v).val (Units.mk0 y hy) : ℝ) := by
    intro hy
    have hge :
        (n : ℤ) ≤
          (ofWithZeroValuation v).val (Units.mk0 y hy) := by
      simpa [F, y] using
        ofWithZeroValuation_val_ge_of_mem_maximalIdeal_pow
          (v := v) (π := π) hπ hπval n
          (a := (b : F.valuationSubring)) b.property hy
    exact lt_of_lt_of_le hlevelR (by exact_mod_cast hge)
  have hfield :
      expSeriesFieldOfWithZeroValuation v (x + y) hnK =
        expSeriesFieldOfWithZeroValuation v x hnK *
          expSeriesFieldOfWithZeroValuation v y hnK :=
    expSeriesField_add_eq_mul_ofWithZeroValuation_scaled_of_threshold
      (v := v) (p := p) e x y hnK hnval hxthreshold hythreshold
      hcomplete
  apply Subtype.ext
  apply Units.ext
  apply Subtype.ext
  simpa [F, x, y] using hfield

noncomputable def principalUnitSubOneOfWithZeroValuation
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    (u : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) 1) : K :=
  (((u : (completeDVFOfWithZeroValuation v).valuationSubringˣ) :
      (completeDVFOfWithZeroValuation v).valuationSubring) : K) - 1

@[simp] theorem principalUnitSubOne_expSeries_ofWithZeroValuation
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    {p : ℕ} [Fact p.Prime] (x : K)
    (hnK : ∀ n : ℕ, (((n.factorial : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n.factorial : ℕ) : K)) =
        WithZero.exp (-(padicValNat p n.factorial : ℤ)))
    (hvx : v x < WithZero.exp (-1 : ℤ))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K) :
    principalUnitSubOneOfWithZeroValuation v
      (principalUnitExpSeriesOfWithZeroValuation
        (v := v) (p := p) x hnK hnval hvx hcomplete) =
      expSeriesFieldOfWithZeroValuation v x hnK - 1 := by
  simp [principalUnitSubOneOfWithZeroValuation,
    principalUnitExpSeriesOfWithZeroValuation]

theorem principalUnitSubOne_expSeries_valuation_eq_self_ofWithZeroValuation
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    {p : ℕ} [Fact p.Prime] {x : K} (hx : x ≠ 0)
    (hnK : ∀ n : ℕ, (((n.factorial : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n.factorial : ℕ) : K)) =
        WithZero.exp (-(padicValNat p n.factorial : ℤ)))
    (hvx : v x < WithZero.exp (-1 : ℤ))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K) :
    v (principalUnitSubOneOfWithZeroValuation v
      (principalUnitExpSeriesOfWithZeroValuation
        (v := v) (p := p) x hnK hnval hvx hcomplete)) =
      v x := by
  rw [principalUnitSubOne_expSeries_ofWithZeroValuation]
  exact
    valuation_expSeriesField_sub_one_eq_self_ofWithZeroValuation_of_lt_exp_neg_one
      (v := v) (p := p) (x := x) hx hnK hnval hvx hcomplete

theorem principalUnitSubOne_expSeries_ne_zero_ofWithZeroValuation
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    {p : ℕ} [Fact p.Prime] {x : K} (hx : x ≠ 0)
    (hnK : ∀ n : ℕ, (((n.factorial : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n.factorial : ℕ) : K)) =
        WithZero.exp (-(padicValNat p n.factorial : ℤ)))
    (hvx : v x < WithZero.exp (-1 : ℤ))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K) :
    principalUnitSubOneOfWithZeroValuation v
      (principalUnitExpSeriesOfWithZeroValuation
        (v := v) (p := p) x hnK hnval hvx hcomplete) ≠ 0 := by
  rw [principalUnitSubOne_expSeries_ofWithZeroValuation]
  exact
    expSeriesField_sub_one_ne_zero_ofWithZeroValuation_of_lt_exp_neg_one
      (v := v) (p := p) (x := x) hx hnK hnval hvx hcomplete

theorem principalUnitSubOne_expSeries_ofWithZeroValuation_val_eq_self
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    {p : ℕ} [Fact p.Prime] {x : K} (hx : x ≠ 0)
    (hnK : ∀ n : ℕ, (((n.factorial : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n.factorial : ℕ) : K)) =
        WithZero.exp (-(padicValNat p n.factorial : ℤ)))
    (hvx : v x < WithZero.exp (-1 : ℤ))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K)
    (hne : principalUnitSubOneOfWithZeroValuation v
      (principalUnitExpSeriesOfWithZeroValuation
        (v := v) (p := p) x hnK hnval hvx hcomplete) ≠ 0) :
    (ofWithZeroValuation v).val
        (Units.mk0
          (principalUnitSubOneOfWithZeroValuation v
            (principalUnitExpSeriesOfWithZeroValuation
              (v := v) (p := p) x hnK hnval hvx hcomplete)) hne) =
      (ofWithZeroValuation v).val (Units.mk0 x hx) := by
  exact
    ofWithZeroValuation_val_eq_of_valuation_eq v
      (principalUnitSubOne_expSeries_valuation_eq_self_ofWithZeroValuation
        (v := v) (p := p) (x := x) hx hnK hnval hvx hcomplete)

theorem principalUnitSubOne_expSeries_threshold_ofWithZeroValuation
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    {p : ℕ} [Fact p.Prime] {x : K} (hx : x ≠ 0)
    (hnK : ∀ n : ℕ, (((n.factorial : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n.factorial : ℕ) : K)) =
        WithZero.exp (-(padicValNat p n.factorial : ℤ)))
    (hvx : v x < WithZero.exp (-1 : ℤ))
    (hthreshold :
      1 / ((p : ℚ) - 1) <
        ((ofWithZeroValuation v).val (Units.mk0 x hx) : ℚ))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K)
    (hne : principalUnitSubOneOfWithZeroValuation v
      (principalUnitExpSeriesOfWithZeroValuation
        (v := v) (p := p) x hnK hnval hvx hcomplete) ≠ 0) :
    1 / ((p : ℚ) - 1) <
      ((ofWithZeroValuation v).val
        (Units.mk0
          (principalUnitSubOneOfWithZeroValuation v
            (principalUnitExpSeriesOfWithZeroValuation
              (v := v) (p := p) x hnK hnval hvx hcomplete)) hne) : ℚ) := by
  have hval :
      (ofWithZeroValuation v).val
          (Units.mk0
            (principalUnitSubOneOfWithZeroValuation v
              (principalUnitExpSeriesOfWithZeroValuation
                (v := v) (p := p) x hnK hnval hvx hcomplete)) hne) =
        (ofWithZeroValuation v).val (Units.mk0 x hx) :=
    principalUnitSubOne_expSeries_ofWithZeroValuation_val_eq_self
      (v := v) (p := p) (x := x) hx hnK hnval hvx hcomplete hne
  rw [hval]
  exact hthreshold

@[simp] theorem principalUnitExpSeries_val_ofWithZeroValuation
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    {p : ℕ} [Fact p.Prime] (x : K)
    (hnK : ∀ n : ℕ, (((n.factorial : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n.factorial : ℕ) : K)) =
        WithZero.exp (-(padicValNat p n.factorial : ℤ)))
    (hvx : v x < WithZero.exp (-1 : ℤ))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K) :
    let F : CompleteDVF.{u, 0} K := completeDVFOfWithZeroValuation v
    ((((principalUnitExpSeriesOfWithZeroValuation
        (v := v) (p := p) x hnK hnval hvx hcomplete :
          (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) : F.valuationSubringˣ) :
          F.valuationSubring) : K) =
      expSeriesFieldOfWithZeroValuation v x hnK := by
  simp [principalUnitExpSeriesOfWithZeroValuation]

theorem principalUnitExpSeries_val_valuation_eq_one_ofWithZeroValuation
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    {p : ℕ} [Fact p.Prime] (x : K)
    (hnK : ∀ n : ℕ, (((n.factorial : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n.factorial : ℕ) : K)) =
        WithZero.exp (-(padicValNat p n.factorial : ℤ)))
    (hvx : v x < WithZero.exp (-1 : ℤ))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K) :
    let F : CompleteDVF.{u, 0} K := completeDVFOfWithZeroValuation v
    v ((((principalUnitExpSeriesOfWithZeroValuation
        (v := v) (p := p) x hnK hnval hvx hcomplete :
          (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) : F.valuationSubringˣ) :
          F.valuationSubring) : K) =
      (1 : WithZero (Multiplicative ℤ)) := by
  have hval :=
    principalUnitExpSeries_val_ofWithZeroValuation
      (v := v) (p := p) x hnK hnval hvx hcomplete
  dsimp at hval ⊢
  rw [hval]
  exact
    valuation_expSeriesField_eq_one_ofWithZeroValuation_of_lt_exp_neg_one
      (v := v) (p := p) x hnK hnval hvx hcomplete

@[simp] theorem principalUnitExpSeries_zero_ofWithZeroValuation
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    {p : ℕ} [Fact p.Prime]
    (hnK : ∀ n : ℕ, (((n.factorial : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n.factorial : ℕ) : K)) =
        WithZero.exp (-(padicValNat p n.factorial : ℤ)))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K) :
    principalUnitExpSeriesOfWithZeroValuation
      (v := v) (p := p) (0 : K) hnK hnval
      (valuation_zero_lt_exp_neg_one (K := K) v) hcomplete =
      (1 : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) 1) := by
  apply Subtype.ext
  apply Units.ext
  apply Subtype.ext
  simp

theorem principalUnitExpSeries_eq_one_iff_ofWithZeroValuation
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    {p : ℕ} [Fact p.Prime] {x : K}
    (hnK : ∀ n : ℕ, (((n.factorial : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n.factorial : ℕ) : K)) =
        WithZero.exp (-(padicValNat p n.factorial : ℤ)))
    (hvx : v x < WithZero.exp (-1 : ℤ))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K) :
    principalUnitExpSeriesOfWithZeroValuation
        (v := v) (p := p) x hnK hnval hvx hcomplete =
        (1 : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) 1) ↔
      x = 0 := by
  constructor
  · intro h
    by_contra hx
    have hne :
        principalUnitSubOneOfWithZeroValuation v
          (principalUnitExpSeriesOfWithZeroValuation
            (v := v) (p := p) x hnK hnval hvx hcomplete) ≠ 0 :=
      principalUnitSubOne_expSeries_ne_zero_ofWithZeroValuation
        (v := v) (p := p) (x := x) hx hnK hnval hvx hcomplete
    have hzero :
        principalUnitSubOneOfWithZeroValuation v
          (principalUnitExpSeriesOfWithZeroValuation
            (v := v) (p := p) x hnK hnval hvx hcomplete) = 0 := by
      simp [h, principalUnitSubOneOfWithZeroValuation]
    exact hne hzero
  · intro hx
    subst x
    simp

@[simp] theorem principalUnitExpSeries_mul_val_ofWithZeroValuation
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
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
    let F : CompleteDVF.{u, 0} K := completeDVFOfWithZeroValuation v
    (((((principalUnitExpSeriesOfWithZeroValuation
          (v := v) (p := p) x hnK hnval hvx hcomplete) *
        (principalUnitExpSeriesOfWithZeroValuation
          (v := v) (p := p) y hnK hnval hvy hcomplete) :
          (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) 1) : F.valuationSubringˣ) :
          F.valuationSubring) : K) =
      expSeriesFieldOfWithZeroValuation v x hnK *
        expSeriesFieldOfWithZeroValuation v y hnK := by
  simp

theorem principalUnitExpSeries_add_eq_mul_ofWithZeroValuation
    [Algebra ℚ K]
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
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
    principalUnitExpSeriesOfWithZeroValuation
        (v := v) (p := p) (x + y) hnK hnval
        (valuation_add_lt_exp_neg_one_of_lt_exp_neg_one v hvx hvy)
        hcomplete =
      (principalUnitExpSeriesOfWithZeroValuation
          (v := v) (p := p) x hnK hnval hvx hcomplete) *
        (principalUnitExpSeriesOfWithZeroValuation
          (v := v) (p := p) y hnK hnval hvy hcomplete) := by
  apply Subtype.ext
  apply Units.ext
  apply Subtype.ext
  simpa [principalUnitExpSeriesOfWithZeroValuation] using
    expSeriesField_add_eq_mul_ofWithZeroValuation_of_lt_exp_neg_one
      (v := v) (p := p) x y hnK hnval hvx hvy hcomplete

theorem principalUnitExpSeries_neg_mul_self_eq_one_ofWithZeroValuation
    [Algebra ℚ K]
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    {p : ℕ} [Fact p.Prime] (x : K)
    (hnK : ∀ n : ℕ, (((n.factorial : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n.factorial : ℕ) : K)) =
        WithZero.exp (-(padicValNat p n.factorial : ℤ)))
    (hvx : v x < WithZero.exp (-1 : ℤ))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K) :
    (principalUnitExpSeriesOfWithZeroValuation
        (v := v) (p := p) (-x) hnK hnval
        (by simpa using hvx) hcomplete) *
      (principalUnitExpSeriesOfWithZeroValuation
        (v := v) (p := p) x hnK hnval hvx hcomplete) =
        (1 : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) 1) := by
  have hmul :=
    principalUnitExpSeries_add_eq_mul_ofWithZeroValuation
      (v := v) (p := p) (-x) x hnK hnval (by simpa using hvx) hvx
      hcomplete
  simpa [neg_add_cancel] using hmul.symm

theorem principalUnitExpSeries_mul_neg_self_eq_one_ofWithZeroValuation
    [Algebra ℚ K]
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    {p : ℕ} [Fact p.Prime] (x : K)
    (hnK : ∀ n : ℕ, (((n.factorial : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n.factorial : ℕ) : K)) =
        WithZero.exp (-(padicValNat p n.factorial : ℤ)))
    (hvx : v x < WithZero.exp (-1 : ℤ))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K) :
    (principalUnitExpSeriesOfWithZeroValuation
        (v := v) (p := p) x hnK hnval hvx hcomplete) *
      (principalUnitExpSeriesOfWithZeroValuation
        (v := v) (p := p) (-x) hnK hnval
        (by simpa using hvx) hcomplete) =
        (1 : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) 1) := by
  have hmul :=
    principalUnitExpSeries_add_eq_mul_ofWithZeroValuation
      (v := v) (p := p) x (-x) hnK hnval hvx (by simpa using hvx)
      hcomplete
  simpa [add_neg_cancel] using hmul.symm

theorem principalUnitExpSeries_neg_eq_inv_self_ofWithZeroValuation
    [Algebra ℚ K]
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    {p : ℕ} [Fact p.Prime] (x : K)
    (hnK : ∀ n : ℕ, (((n.factorial : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n.factorial : ℕ) : K)) =
        WithZero.exp (-(padicValNat p n.factorial : ℤ)))
    (hvx : v x < WithZero.exp (-1 : ℤ))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K) :
    principalUnitExpSeriesOfWithZeroValuation
        (v := v) (p := p) (-x) hnK hnval
        (by simpa using hvx) hcomplete =
      (principalUnitExpSeriesOfWithZeroValuation
        (v := v) (p := p) x hnK hnval hvx hcomplete)⁻¹ := by
  exact
    eq_inv_of_mul_eq_one_left
      (principalUnitExpSeries_neg_mul_self_eq_one_ofWithZeroValuation
        (v := v) (p := p) x hnK hnval hvx hcomplete)

theorem principalUnitExpSeries_inv_eq_neg_self_ofWithZeroValuation
    [Algebra ℚ K]
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    {p : ℕ} [Fact p.Prime] (x : K)
    (hnK : ∀ n : ℕ, (((n.factorial : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n.factorial : ℕ) : K)) =
        WithZero.exp (-(padicValNat p n.factorial : ℤ)))
    (hvx : v x < WithZero.exp (-1 : ℤ))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K) :
    (principalUnitExpSeriesOfWithZeroValuation
        (v := v) (p := p) x hnK hnval hvx hcomplete)⁻¹ =
      principalUnitExpSeriesOfWithZeroValuation
        (v := v) (p := p) (-x) hnK hnval
        (by simpa using hvx) hcomplete := by
  exact
    inv_eq_of_mul_eq_one_right
      (principalUnitExpSeries_mul_neg_self_eq_one_ofWithZeroValuation
        (v := v) (p := p) x hnK hnval hvx hcomplete)

noncomputable def principalUnitExpSeriesHomOfWithZeroValuation
    [Algebra ℚ K]
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    {p : ℕ} [Fact p.Prime]
    (hnK : ∀ n : ℕ, (((n.factorial : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n.factorial : ℕ) : K)) =
        WithZero.exp (-(padicValNat p n.factorial : ℤ)))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K) :
    Multiplicative (expConvergenceAddSubgroupOfWithZeroValuation v) →*
      (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) 1 where
  toFun x :=
    principalUnitExpSeriesOfWithZeroValuation
      (v := v) (p := p) (x.toAdd : K) hnK hnval x.toAdd.property
      hcomplete
  map_one' := by
    simp
  map_mul' := by
    intro x y
    simpa using
      principalUnitExpSeries_add_eq_mul_ofWithZeroValuation
        (v := v) (p := p) (x.toAdd : K) (y.toAdd : K)
        hnK hnval x.toAdd.property y.toAdd.property hcomplete

@[simp] theorem principalUnitExpSeriesHom_apply_ofAdd
    [Algebra ℚ K]
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    {p : ℕ} [Fact p.Prime]
    (hnK : ∀ n : ℕ, (((n.factorial : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n.factorial : ℕ) : K)) =
        WithZero.exp (-(padicValNat p n.factorial : ℤ)))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K)
    (x : expConvergenceAddSubgroupOfWithZeroValuation v) :
    principalUnitExpSeriesHomOfWithZeroValuation
        (v := v) (p := p) hnK hnval hcomplete
        (Multiplicative.ofAdd x) =
      principalUnitExpSeriesOfWithZeroValuation
        (v := v) (p := p) (x : K) hnK hnval x.property hcomplete :=
  rfl

theorem principalUnitExpSeriesHom_eq_one_iff_ofWithZeroValuation
    [Algebra ℚ K]
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    {p : ℕ} [Fact p.Prime]
    (hnK : ∀ n : ℕ, (((n.factorial : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n.factorial : ℕ) : K)) =
        WithZero.exp (-(padicValNat p n.factorial : ℤ)))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K)
    (x : Multiplicative (expConvergenceAddSubgroupOfWithZeroValuation v)) :
    principalUnitExpSeriesHomOfWithZeroValuation
        (v := v) (p := p) hnK hnval hcomplete x = 1 ↔
      x = 1 := by
  constructor
  · intro hx
    have hx0 :
        ((x.toAdd : expConvergenceAddSubgroupOfWithZeroValuation v) : K) =
          0 := by
      exact
        (principalUnitExpSeries_eq_one_iff_ofWithZeroValuation
          (v := v) (p := p)
          (x := ((x.toAdd : expConvergenceAddSubgroupOfWithZeroValuation v) : K))
          hnK hnval x.toAdd.property hcomplete).1
          (by
            simpa [principalUnitExpSeriesHomOfWithZeroValuation] using hx)
    have hxSub :
        x.toAdd =
          (0 : expConvergenceAddSubgroupOfWithZeroValuation v) :=
      Subtype.ext hx0
    apply Multiplicative.ext
    simpa using hxSub
  · intro hx
    simp [hx]

theorem principalUnitExpSeriesHom_injective_ofWithZeroValuation
    [Algebra ℚ K]
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    {p : ℕ} [Fact p.Prime]
    (hnK : ∀ n : ℕ, (((n.factorial : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n.factorial : ℕ) : K)) =
        WithZero.exp (-(padicValNat p n.factorial : ℤ)))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K) :
    Function.Injective
      (principalUnitExpSeriesHomOfWithZeroValuation
        (v := v) (p := p) hnK hnval hcomplete) := by
  rw [injective_iff_map_eq_one']
  intro x
  exact
    principalUnitExpSeriesHom_eq_one_iff_ofWithZeroValuation
      (v := v) (p := p) hnK hnval hcomplete x

theorem principalUnitExpSeriesHom_ker_eq_bot_ofWithZeroValuation
    [Algebra ℚ K]
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    {p : ℕ} [Fact p.Prime]
    (hnK : ∀ n : ℕ, (((n.factorial : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n.factorial : ℕ) : K)) =
        WithZero.exp (-(padicValNat p n.factorial : ℤ)))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K) :
    (principalUnitExpSeriesHomOfWithZeroValuation
        (v := v) (p := p) hnK hnval hcomplete).ker = ⊥ := by
  exact
    (MonoidHom.ker_eq_bot_iff _).2
      (principalUnitExpSeriesHom_injective_ofWithZeroValuation
        (v := v) (p := p) hnK hnval hcomplete)

noncomputable def principalUnitExpSeriesMulEquivRangeOfWithZeroValuation
    [Algebra ℚ K]
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    {p : ℕ} [Fact p.Prime]
    (hnK : ∀ n : ℕ, (((n.factorial : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n.factorial : ℕ) : K)) =
        WithZero.exp (-(padicValNat p n.factorial : ℤ)))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K) :
    Multiplicative (expConvergenceAddSubgroupOfWithZeroValuation v) ≃*
      (principalUnitExpSeriesHomOfWithZeroValuation
        (v := v) (p := p) hnK hnval hcomplete).range :=
  MonoidHom.ofInjective
    (principalUnitExpSeriesHom_injective_ofWithZeroValuation
      (v := v) (p := p) hnK hnval hcomplete)

@[simp] theorem principalUnitExpSeriesMulEquivRange_apply_coe
    [Algebra ℚ K]
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    {p : ℕ} [Fact p.Prime]
    (hnK : ∀ n : ℕ, (((n.factorial : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n.factorial : ℕ) : K)) =
        WithZero.exp (-(padicValNat p n.factorial : ℤ)))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K)
    (x : Multiplicative (expConvergenceAddSubgroupOfWithZeroValuation v)) :
    ((principalUnitExpSeriesMulEquivRangeOfWithZeroValuation
        (v := v) (p := p) hnK hnval hcomplete x :
      (principalUnitExpSeriesHomOfWithZeroValuation
        (v := v) (p := p) hnK hnval hcomplete).range) :
      (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) 1) =
      principalUnitExpSeriesHomOfWithZeroValuation
        (v := v) (p := p) hnK hnval hcomplete x :=
  MonoidHom.ofInjective_apply
    (principalUnitExpSeriesHom_injective_ofWithZeroValuation
      (v := v) (p := p) hnK hnval hcomplete)

@[simp] theorem principalUnitExpSeriesMulEquivRange_apply_ofAdd_coe
    [Algebra ℚ K]
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    {p : ℕ} [Fact p.Prime]
    (hnK : ∀ n : ℕ, (((n.factorial : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n.factorial : ℕ) : K)) =
        WithZero.exp (-(padicValNat p n.factorial : ℤ)))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K)
    (x : expConvergenceAddSubgroupOfWithZeroValuation v) :
    ((principalUnitExpSeriesMulEquivRangeOfWithZeroValuation
        (v := v) (p := p) hnK hnval hcomplete
        (Multiplicative.ofAdd x) :
      (principalUnitExpSeriesHomOfWithZeroValuation
        (v := v) (p := p) hnK hnval hcomplete).range) :
      (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) 1) =
      principalUnitExpSeriesOfWithZeroValuation
        (v := v) (p := p) (x : K) hnK hnval x.property hcomplete := by
  simp

@[simp] theorem principalUnitExpSeriesHom_apply_mulEquivRange_symm
    [Algebra ℚ K]
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    {p : ℕ} [Fact p.Prime]
    (hnK : ∀ n : ℕ, (((n.factorial : ℕ) : K) ≠ 0))
    (hnval : ∀ n : ℕ,
      v (((n.factorial : ℕ) : K)) =
        WithZero.exp (-(padicValNat p n.factorial : ℤ)))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K)
    (u :
      (principalUnitExpSeriesHomOfWithZeroValuation
        (v := v) (p := p) hnK hnval hcomplete).range) :
    principalUnitExpSeriesHomOfWithZeroValuation
        (v := v) (p := p) hnK hnval hcomplete
        ((principalUnitExpSeriesMulEquivRangeOfWithZeroValuation
          (v := v) (p := p) hnK hnval hcomplete).symm u) =
      u := by
  exact
    MonoidHom.apply_ofInjective_symm
      (principalUnitExpSeriesHom_injective_ofWithZeroValuation
        (v := v) (p := p) hnK hnval hcomplete) u

theorem principalUnitSubOne_val_lt_one_ofWithZeroValuation
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    (u : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) 1) :
    v (principalUnitSubOneOfWithZeroValuation v u) <
      (1 : WithZero (Multiplicative ℤ)) := by
  let F : CompleteDVF.{u, 0} K := completeDVFOfWithZeroValuation v
  have hu :
      ((u : F.valuationSubringˣ) : F.valuationSubring) - 1 ∈
        F.maximalIdeal := by
    have hmemPow :
        ((u : F.valuationSubringˣ) : F.valuationSubring) - 1 ∈
          F.maximalIdeal ^ 1 :=
      (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.mem_iff
        (F := F) 1 (u : F.valuationSubringˣ)).1 u.property
    have hpow : F.maximalIdeal ^ 1 = F.maximalIdeal := by
      change F.maximalIdeal ^ (Nat.succ 0) = F.maximalIdeal
      rw [pow_succ, pow_zero, one_mul]
    rwa [hpow] at hmemPow
  have hlt := (CompleteDVF.mem_maximalIdeal_iff F
    (((u : F.valuationSubringˣ) : F.valuationSubring) - 1)).1 hu
  change v ((((u : F.valuationSubringˣ) : F.valuationSubring) - 1 :
    F.valuationSubring) : K) < (1 : WithZero (Multiplicative ℤ)) at hlt
  simpa [principalUnitSubOneOfWithZeroValuation, F] using hlt

theorem principalUnitSubOne_isTopologicallyNilpotent_ofWithZeroValuation
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    (u : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) 1) :
    letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
    IsTopologicallyNilpotent
      (principalUnitSubOneOfWithZeroValuation v u) := by
  let : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  exact
    isTopologicallyNilpotent_ofWithZeroValuation_lt_one
      (v := v) (principalUnitSubOne_val_lt_one_ofWithZeroValuation v u)

theorem principalUnitSubOne_pair_hasEval_ofWithZeroValuation
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    (u w : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) 1) :
    letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
    MvPowerSeries.HasEval
      (fun i : Fin 2 =>
        if i = 0 then principalUnitSubOneOfWithZeroValuation v u
        else principalUnitSubOneOfWithZeroValuation v w) := by
  let : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  exact
    mvPowerSeries_hasEval_fin_two
      (principalUnitSubOne_isTopologicallyNilpotent_ofWithZeroValuation v u)
      (principalUnitSubOne_isTopologicallyNilpotent_ofWithZeroValuation v w)

@[simp] theorem principalUnitSubOne_one_ofWithZeroValuation
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v] :
    principalUnitSubOneOfWithZeroValuation v
        (1 : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) 1) =
      0 := by
  simp [principalUnitSubOneOfWithZeroValuation]

theorem principalUnitSubOne_eq_zero_iff_ofWithZeroValuation
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    (u : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) 1) :
    principalUnitSubOneOfWithZeroValuation v u = 0 ↔
      u = (1 : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) 1) := by
  let F : CompleteDVF.{u, 0} K := completeDVFOfWithZeroValuation v
  constructor
  · intro h
    apply Subtype.ext
    apply Units.ext
    apply Subtype.ext
    simpa [principalUnitSubOneOfWithZeroValuation, F] using
      (sub_eq_zero.mp h)
  · intro h
    subst u
    simp [principalUnitSubOneOfWithZeroValuation]

theorem principalUnitSubOne_mul_ofWithZeroValuation
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    (u w : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) 1) :
    principalUnitSubOneOfWithZeroValuation v (u * w) =
      principalUnitSubOneOfWithZeroValuation v u +
        principalUnitSubOneOfWithZeroValuation v w +
          principalUnitSubOneOfWithZeroValuation v u *
            principalUnitSubOneOfWithZeroValuation v w := by
  simp [principalUnitSubOneOfWithZeroValuation]
  ring

theorem principalUnitSubOne_expSeries_mul_ofWithZeroValuation
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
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
    principalUnitSubOneOfWithZeroValuation v
      ((principalUnitExpSeriesOfWithZeroValuation
          (v := v) (p := p) x hnK hnval hvx hcomplete) *
        (principalUnitExpSeriesOfWithZeroValuation
          (v := v) (p := p) y hnK hnval hvy hcomplete)) =
      (expSeriesFieldOfWithZeroValuation v x hnK - 1) +
        (expSeriesFieldOfWithZeroValuation v y hnK - 1) +
          (expSeriesFieldOfWithZeroValuation v x hnK - 1) *
            (expSeriesFieldOfWithZeroValuation v y hnK - 1) := by
  rw [principalUnitSubOne_mul_ofWithZeroValuation]
  simp

end MultiplicativeIntegerValuation
end LocalFieldTheory.DiscreteValuationField

end
end


-- ValuedFieldTheory.LocalField.Analytic.LogExpSeries.PrincipalUnitLog
section
open Filter
open Polynomial
open scoped Topology
open scoped PowerSeries.WithPiTopology
noncomputable section

noncomputable local instance instancePrincipalUnitLog1PropDecidable :
    (a : Prop) → Decidable a := @Classical.propDecidable


universe u

open ValuationTheory.DiscreteValuationField
open LocalFieldTheory.DiscreteValuationField

namespace LocalFieldTheory.DiscreteValuationField
namespace MultiplicativeIntegerValuation

variable {K : Type u} [Field K]

noncomputable def principalUnitLogSeriesOfWithZeroValuation
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    (u : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) 1)
    (hnK : ∀ n : ℕ, (((n + 1 : ℕ) : K) ≠ 0)) : K :=
  logOnePlusSeriesFieldOfWithZeroValuation v
    (principalUnitSubOneOfWithZeroValuation v u) hnK

noncomputable def principalUnitLogSeriesOfHigherPrincipalUnitGroupOfWithZeroValuationScaled
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    {p : ℕ} [Fact p.Prime] (e n : ℕ)
    {π : (completeDVFOfWithZeroValuation v).valuationSubring}
    (hπ : v.IsUniformizer (π : K))
    (hπval : v (π : K) = WithZero.exp (-1 : ℤ))
    (hn : 1 ≤ n)
    (hlevel : (e : ℚ) / ((p : ℚ) - 1) < (n : ℚ))
    (hnK : ∀ m : ℕ, (((m + 1 : ℕ) : K) ≠ 0))
    (hnval : ∀ m : ℕ,
      v (((m + 1 : ℕ) : K)) =
        WithZero.exp (-((e : ℤ) * (padicValNat p (m + 1) : ℤ))))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K)
    (u : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) n) :
    ((completeDVFOfWithZeroValuation v).maximalIdeal ^ n :
      Ideal (completeDVFOfWithZeroValuation v).valuationSubring) := by
  let F : CompleteDVF.{u, 0} K := completeDVFOfWithZeroValuation v
  let aSub : F.valuationSubring :=
    ((u : F.valuationSubringˣ) : F.valuationSubring) - 1
  let x : K := (aSub : K)
  have haMem : aSub ∈ F.maximalIdeal ^ n := by
    simpa [aSub] using
      (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.mem_iff
        (F := F) n (u : F.valuationSubringˣ)).1 u.property
  have hxthreshold :
      ∀ hx : x ≠ 0,
        (e : ℚ) / ((p : ℚ) - 1) <
          ((ofWithZeroValuation v).val (Units.mk0 x hx) : ℚ) := by
    intro hx
    have hge :
        (n : ℤ) ≤
          (ofWithZeroValuation v).val (Units.mk0 x hx) := by
      simpa [F, x] using
        ofWithZeroValuation_val_ge_of_mem_maximalIdeal_pow
          (v := v) (π := π) hπ hπval n aSub haMem hx
    exact lt_of_lt_of_le hlevel (by exact_mod_cast hge)
  have haMemOne : aSub ∈ F.maximalIdeal := by
    have hle : F.maximalIdeal ^ n ≤ F.maximalIdeal ^ 1 :=
      Ideal.pow_le_pow_right hn
    simpa [pow_one] using hle haMem
  have hxlt : v x < (1 : WithZero (Multiplicative ℤ)) := by
    have hbound := (CompleteDVF.mem_maximalIdeal_iff F aSub).1 haMemOne
    change v (aSub : K) < 1 at hbound
    exact hbound
  have hbLe :
      v (logOnePlusSeriesFieldOfWithZeroValuation v x hnK) ≤
        (1 : WithZero (Multiplicative ℤ)) := by
    by_cases hx : x = 0
    · simp [x, hx]
    · have hv :
          v (logOnePlusSeriesFieldOfWithZeroValuation v x hnK) = v x :=
        valuation_logOnePlusSeriesField_eq_self_of_scaled_inv_sub_one_lt
          (v := v) (p := p) e (x := x) hx hnK hnval
          hxlt (hxthreshold hx) hcomplete
      have hxInt : v x ≤ (1 : WithZero (Multiplicative ℤ)) :=
        le_of_lt hxlt
      simpa [hv] using hxInt
  let b : F.valuationSubring :=
    ⟨logOnePlusSeriesFieldOfWithZeroValuation v x hnK,
      (CompleteDVF.mem_valuationSubring_iff F
        (logOnePlusSeriesFieldOfWithZeroValuation v x hnK)).2
        (by
          change v (logOnePlusSeriesFieldOfWithZeroValuation v x hnK) ≤ 1
          exact hbLe)⟩
  have hbmem : b ∈ F.maximalIdeal ^ n := by
    apply
      mem_maximalIdeal_pow_ofWithZeroValuation_val_ge
        (v := v) (π := π) hπ hπval n b
    intro hbne
    by_cases hx : x = 0
    · have hbzero : (b : K) = 0 := by
        simp [b, x, hx]
      exact False.elim (hbne hbzero)
    · have hv :
          v (b : K) = v x := by
        simpa [b] using
          valuation_logOnePlusSeriesField_eq_self_of_scaled_inv_sub_one_lt
            (v := v) (p := p) e (x := x) hx hnK hnval
            hxlt (hxthreshold hx) hcomplete
      have hge :
          (n : ℤ) ≤
            (ofWithZeroValuation v).val (Units.mk0 x hx) := by
        simpa [F, x] using
          ofWithZeroValuation_val_ge_of_mem_maximalIdeal_pow
            (v := v) (π := π) hπ hπval n aSub haMem hx
      have hvaleq :
          (ofWithZeroValuation v).val (Units.mk0 (b : K) hbne) =
            (ofWithZeroValuation v).val (Units.mk0 x hx) := by
        simp [ofWithZeroValuation_val, hv]
      rw [hvaleq]
      exact hge
  exact ⟨b, hbmem⟩

theorem principalUnitLogSeries_expSeries_maximalIdealPowSuccQuot_eq_self_ofWithZeroValuationScaled
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    {p : ℕ} [Fact p.Prime] (e n : ℕ)
    {π : (completeDVFOfWithZeroValuation v).valuationSubring}
    (hπ : v.IsUniformizer (π : K))
    (hπval : v (π : K) = WithZero.exp (-1 : ℤ))
    (hn : 1 ≤ n)
    (hlevel : (e : ℚ) / ((p : ℚ) - 1) < (n : ℚ))
    (hnKexp : ∀ m : ℕ, (((m.factorial : ℕ) : K) ≠ 0))
    (hnvalExp : ∀ m : ℕ,
      v (((m.factorial : ℕ) : K)) =
        WithZero.exp (-((e : ℤ) * (padicValNat p m.factorial : ℤ))))
    (hnKlog : ∀ m : ℕ, (((m + 1 : ℕ) : K) ≠ 0))
    (hnvalLog : ∀ m : ℕ,
      v (((m + 1 : ℕ) : K)) =
        WithZero.exp (-((e : ℤ) * (padicValNat p (m + 1) : ℤ))))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K)
    (a :
      ((completeDVFOfWithZeroValuation v).maximalIdeal ^ n :
        Ideal (completeDVFOfWithZeroValuation v).valuationSubring)) :
    (completeDVFOfWithZeroValuation v).toDVF.maximalIdealPowSuccQuotMk n
        (principalUnitLogSeriesOfHigherPrincipalUnitGroupOfWithZeroValuationScaled
          (v := v) (p := p) e n (π := π) hπ hπval hn hlevel
          hnKlog hnvalLog hcomplete
          (principalUnitExpSeriesOfMaximalIdealPowOfWithZeroValuationScaled
            (v := v) (p := p) e n (π := π) hπ hπval hn hlevel
            hnKexp hnvalExp hcomplete a)) =
      (completeDVFOfWithZeroValuation v).toDVF.maximalIdealPowSuccQuotMk n a := by
  let F : CompleteDVF.{u, 0} K := completeDVFOfWithZeroValuation v
  let expu : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) n :=
    principalUnitExpSeriesOfMaximalIdealPowOfWithZeroValuationScaled
      (v := v) (p := p) e n (π := π) hπ hπval hn hlevel
      hnKexp hnvalExp hcomplete a
  let l : ((F.maximalIdeal ^ n : Ideal F.valuationSubring) : Type u) :=
    principalUnitLogSeriesOfHigherPrincipalUnitGroupOfWithZeroValuationScaled
      (v := v) (p := p) e n (π := π) hπ hπval hn hlevel
      hnKlog hnvalLog hcomplete expu
  rw [DVF.maximalIdealPowSuccQuotMk_eq_iff]
  change ((l : F.valuationSubring) - (a : F.valuationSubring)) ∈
    F.maximalIdeal ^ (n + 1)
  refine
    logOnePlusSeries_expSeries_sub_self_mem_maximalIdeal_pow_succ_of_mem_maximalIdeal_pow
      (v := v) (p := p) e n (π := π) hπ hπval hlevel
      hnKexp hnvalExp hnKlog hnvalLog hcomplete
      (a := (a : F.valuationSubring))
      (b := (l : F.valuationSubring) - (a : F.valuationSubring))
      a.property ?_
  simp [l, expu, principalUnitLogSeriesOfHigherPrincipalUnitGroupOfWithZeroValuationScaled,
    principalUnitExpSeriesOfMaximalIdealPowOfWithZeroValuationScaled, F]

theorem principalUnitExpSeries_logSeries_principalUnitSuccQuot_eq_self_ofWithZeroValuationScaled
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    {p : ℕ} [Fact p.Prime] (e n : ℕ)
    {π : (completeDVFOfWithZeroValuation v).valuationSubring}
    (hπ : v.IsUniformizer (π : K))
    (hπval : v (π : K) = WithZero.exp (-1 : ℤ))
    (hn : 1 ≤ n)
    (hlevel : (e : ℚ) / ((p : ℚ) - 1) < (n : ℚ))
    (hnKlog : ∀ m : ℕ, (((m + 1 : ℕ) : K) ≠ 0))
    (hnvalLog : ∀ m : ℕ,
      v (((m + 1 : ℕ) : K)) =
        WithZero.exp (-((e : ℤ) * (padicValNat p (m + 1) : ℤ))))
    (hnKexp : ∀ m : ℕ, (((m.factorial : ℕ) : K) ≠ 0))
    (hnvalExp : ∀ m : ℕ,
      v (((m.factorial : ℕ) : K)) =
        WithZero.exp (-((e : ℤ) * (padicValNat p m.factorial : ℤ))))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K)
    (u : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) n) :
    LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.principalUnitSuccQuotMk
        (completeDVFOfWithZeroValuation v) n
        (principalUnitExpSeriesOfMaximalIdealPowOfWithZeroValuationScaled
          (v := v) (p := p) e n (π := π) hπ hπval hn hlevel
          hnKexp hnvalExp hcomplete
          (principalUnitLogSeriesOfHigherPrincipalUnitGroupOfWithZeroValuationScaled
            (v := v) (p := p) e n (π := π) hπ hπval hn hlevel
            hnKlog hnvalLog hcomplete u)) =
      LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.principalUnitSuccQuotMk
        (completeDVFOfWithZeroValuation v) n u := by
  let F : CompleteDVF.{u, 0} K := completeDVFOfWithZeroValuation v
  let loga : ((F.maximalIdeal ^ n : Ideal F.valuationSubring) : Type u) :=
    principalUnitLogSeriesOfHigherPrincipalUnitGroupOfWithZeroValuationScaled
      (v := v) (p := p) e n (π := π) hπ hπval hn hlevel
      hnKlog hnvalLog hcomplete u
  let expLogu : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) n :=
    principalUnitExpSeriesOfMaximalIdealPowOfWithZeroValuationScaled
      (v := v) (p := p) e n (π := π) hπ hπval hn hlevel
      hnKexp hnvalExp hcomplete loga
  have class_eq_subOne :
      ∀ (w : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) n) (w0 : F.valuationSubring),
        w0 = ((w : F.valuationSubringˣ) : F.valuationSubring) - 1 →
        ∀ hw0 : w0 ∈ F.maximalIdeal ^ n,
        LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.principalUnitSuccQuotMk F n w =
          LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.principalUnitSuccQuotOfIdealPow
            F n hn ⟨w0, hw0⟩ := by
    intro w w0 hw0eq hw0
    subst w0
    rw [LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.principalUnitSuccQuotOfIdealPow_apply]
    congr 1
    dsimp
    apply Subtype.ext
    rw [LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.principalUnitOneAddOfMemPowSubgroup_val]
    apply Units.ext
    rw [LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.principalUnitOneAddOfMemPow_val]
    ring
  let a0 : F.valuationSubring :=
    ((u : F.valuationSubringˣ) : F.valuationSubring) - 1
  have ha0 : a0 ∈ F.maximalIdeal ^ n := by
    dsimp [a0]
    exact (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.mem_iff
      (F := F) n (u : F.valuationSubringˣ)).1 u.property
  let a : ((F.maximalIdeal ^ n : Ideal F.valuationSubring) : Type u) :=
    ⟨a0, ha0⟩
  let b0 : F.valuationSubring :=
    ((expLogu : F.valuationSubringˣ) : F.valuationSubring) - 1
  have hb0 : b0 ∈ F.maximalIdeal ^ n := by
    dsimp [b0]
    exact (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.mem_iff
      (F := F) n (expLogu : F.valuationSubringˣ)).1 expLogu.property
  let b : ((F.maximalIdeal ^ n : Ideal F.valuationSubring) : Type u) :=
    ⟨b0, hb0⟩
  have hdiff : (b : F.valuationSubring) - (a : F.valuationSubring) ∈
      F.maximalIdeal ^ (n + 1) := by
    change b0 - a0 ∈ F.maximalIdeal ^ (n + 1)
    refine
      expSeries_logOnePlusSeries_sub_one_sub_self_mem_maximalIdeal_pow_succ_of_mem_maximalIdeal_pow
        (v := v) (p := p) e n (π := π) hπ hπval hlevel
        hnKlog hnvalLog hnKexp hnvalExp hcomplete
        (a := a0) (b := b0 - a0) ha0 ?_
    simp [a0, b0, expLogu, loga,
      principalUnitExpSeriesOfMaximalIdealPowOfWithZeroValuationScaled,
      principalUnitLogSeriesOfHigherPrincipalUnitGroupOfWithZeroValuationScaled, F]
  rw [class_eq_subOne expLogu b0 rfl hb0, class_eq_subOne u a0 rfl ha0]
  exact
    LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.principalUnitSuccQuotOfIdealPow_eq_of_sub_mem_succ
      F n hn b a hdiff

theorem principalUnitLogSeries_expSeries_sub_self_mem_maximalIdeal_pow_succ_ofWithZeroValuationScaled
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    {p : ℕ} [Fact p.Prime] (e n : ℕ)
    {π : (completeDVFOfWithZeroValuation v).valuationSubring}
    (hπ : v.IsUniformizer (π : K))
    (hπval : v (π : K) = WithZero.exp (-1 : ℤ))
    (hn : 1 ≤ n)
    (hlevel : (e : ℚ) / ((p : ℚ) - 1) < (n : ℚ))
    (hnKexp : ∀ m : ℕ, (((m.factorial : ℕ) : K) ≠ 0))
    (hnvalExp : ∀ m : ℕ,
      v (((m.factorial : ℕ) : K)) =
        WithZero.exp (-((e : ℤ) * (padicValNat p m.factorial : ℤ))))
    (hnKlog : ∀ m : ℕ, (((m + 1 : ℕ) : K) ≠ 0))
    (hnvalLog : ∀ m : ℕ,
      v (((m + 1 : ℕ) : K)) =
        WithZero.exp (-((e : ℤ) * (padicValNat p (m + 1) : ℤ))))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K)
    (a :
      ((completeDVFOfWithZeroValuation v).maximalIdeal ^ n :
        Ideal (completeDVFOfWithZeroValuation v).valuationSubring)) :
    (principalUnitLogSeriesOfHigherPrincipalUnitGroupOfWithZeroValuationScaled
          (v := v) (p := p) e n (π := π) hπ hπval hn hlevel
          hnKlog hnvalLog hcomplete
          (principalUnitExpSeriesOfMaximalIdealPowOfWithZeroValuationScaled
            (v := v) (p := p) e n (π := π) hπ hπval hn hlevel
            hnKexp hnvalExp hcomplete a) :
        (completeDVFOfWithZeroValuation v).valuationSubring) -
      (a : (completeDVFOfWithZeroValuation v).valuationSubring) ∈
        (completeDVFOfWithZeroValuation v).maximalIdeal ^ (n + 1) := by
  let F : CompleteDVF.{u, 0} K := completeDVFOfWithZeroValuation v
  let expu : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) n :=
    principalUnitExpSeriesOfMaximalIdealPowOfWithZeroValuationScaled
      (v := v) (p := p) e n (π := π) hπ hπval hn hlevel
      hnKexp hnvalExp hcomplete a
  let l : ((F.maximalIdeal ^ n : Ideal F.valuationSubring) : Type u) :=
    principalUnitLogSeriesOfHigherPrincipalUnitGroupOfWithZeroValuationScaled
      (v := v) (p := p) e n (π := π) hπ hπval hn hlevel
      hnKlog hnvalLog hcomplete expu
  change ((l : F.valuationSubring) - (a : F.valuationSubring)) ∈
    F.maximalIdeal ^ (n + 1)
  refine
    logOnePlusSeries_expSeries_sub_self_mem_maximalIdeal_pow_succ_of_mem_maximalIdeal_pow
      (v := v) (p := p) e n (π := π) hπ hπval hlevel
      hnKexp hnvalExp hnKlog hnvalLog hcomplete
      (a := (a : F.valuationSubring))
      (b := (l : F.valuationSubring) - (a : F.valuationSubring))
      a.property ?_
  simp [l, expu, principalUnitLogSeriesOfHigherPrincipalUnitGroupOfWithZeroValuationScaled,
    principalUnitExpSeriesOfMaximalIdealPowOfWithZeroValuationScaled, F]

theorem principalUnitLogSeries_expSeries_idealQuotient_succ_eq_self_ofWithZeroValuationScaled
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    {p : ℕ} [Fact p.Prime] (e n : ℕ)
    {π : (completeDVFOfWithZeroValuation v).valuationSubring}
    (hπ : v.IsUniformizer (π : K))
    (hπval : v (π : K) = WithZero.exp (-1 : ℤ))
    (hn : 1 ≤ n)
    (hlevel : (e : ℚ) / ((p : ℚ) - 1) < (n : ℚ))
    (hnKexp : ∀ m : ℕ, (((m.factorial : ℕ) : K) ≠ 0))
    (hnvalExp : ∀ m : ℕ,
      v (((m.factorial : ℕ) : K)) =
        WithZero.exp (-((e : ℤ) * (padicValNat p m.factorial : ℤ))))
    (hnKlog : ∀ m : ℕ, (((m + 1 : ℕ) : K) ≠ 0))
    (hnvalLog : ∀ m : ℕ,
      v (((m + 1 : ℕ) : K)) =
        WithZero.exp (-((e : ℤ) * (padicValNat p (m + 1) : ℤ))))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K)
    (a :
      ((completeDVFOfWithZeroValuation v).maximalIdeal ^ n :
        Ideal (completeDVFOfWithZeroValuation v).valuationSubring)) :
    Ideal.Quotient.mk ((completeDVFOfWithZeroValuation v).maximalIdeal ^ (n + 1))
        (principalUnitLogSeriesOfHigherPrincipalUnitGroupOfWithZeroValuationScaled
          (v := v) (p := p) e n (π := π) hπ hπval hn hlevel
          hnKlog hnvalLog hcomplete
          (principalUnitExpSeriesOfMaximalIdealPowOfWithZeroValuationScaled
            (v := v) (p := p) e n (π := π) hπ hπval hn hlevel
            hnKexp hnvalExp hcomplete a) :
          (completeDVFOfWithZeroValuation v).valuationSubring) =
      Ideal.Quotient.mk ((completeDVFOfWithZeroValuation v).maximalIdeal ^ (n + 1))
        (a : (completeDVFOfWithZeroValuation v).valuationSubring) := by
  exact
    (Ideal.Quotient.mk_eq_mk_iff_sub_mem
      (I := (completeDVFOfWithZeroValuation v).maximalIdeal ^ (n + 1))
      (x :=
        (principalUnitLogSeriesOfHigherPrincipalUnitGroupOfWithZeroValuationScaled
          (v := v) (p := p) e n (π := π) hπ hπval hn hlevel
          hnKlog hnvalLog hcomplete
          (principalUnitExpSeriesOfMaximalIdealPowOfWithZeroValuationScaled
            (v := v) (p := p) e n (π := π) hπ hπval hn hlevel
            hnKexp hnvalExp hcomplete a) :
          (completeDVFOfWithZeroValuation v).valuationSubring))
      (y := (a : (completeDVFOfWithZeroValuation v).valuationSubring))).2
      (principalUnitLogSeries_expSeries_sub_self_mem_maximalIdeal_pow_succ_ofWithZeroValuationScaled
        (v := v) (p := p) e n (π := π) hπ hπval hn hlevel
        hnKexp hnvalExp hnKlog hnvalLog hcomplete a)

theorem principalUnitExpSeries_logSeries_sub_self_mem_maximalIdeal_pow_succ_ofWithZeroValuationScaled
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    {p : ℕ} [Fact p.Prime] (e n : ℕ)
    {π : (completeDVFOfWithZeroValuation v).valuationSubring}
    (hπ : v.IsUniformizer (π : K))
    (hπval : v (π : K) = WithZero.exp (-1 : ℤ))
    (hn : 1 ≤ n)
    (hlevel : (e : ℚ) / ((p : ℚ) - 1) < (n : ℚ))
    (hnKlog : ∀ m : ℕ, (((m + 1 : ℕ) : K) ≠ 0))
    (hnvalLog : ∀ m : ℕ,
      v (((m + 1 : ℕ) : K)) =
        WithZero.exp (-((e : ℤ) * (padicValNat p (m + 1) : ℤ))))
    (hnKexp : ∀ m : ℕ, (((m.factorial : ℕ) : K) ≠ 0))
    (hnvalExp : ∀ m : ℕ,
      v (((m.factorial : ℕ) : K)) =
        WithZero.exp (-((e : ℤ) * (padicValNat p m.factorial : ℤ))))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K)
    (u : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) n) :
    (((principalUnitExpSeriesOfMaximalIdealPowOfWithZeroValuationScaled
          (v := v) (p := p) e n (π := π) hπ hπval hn hlevel
          hnKexp hnvalExp hcomplete
          (principalUnitLogSeriesOfHigherPrincipalUnitGroupOfWithZeroValuationScaled
            (v := v) (p := p) e n (π := π) hπ hπval hn hlevel
            hnKlog hnvalLog hcomplete u) :
        (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) n) :
        (completeDVFOfWithZeroValuation v).valuationSubringˣ) :
        (completeDVFOfWithZeroValuation v).valuationSubring) -
      (((u : (completeDVFOfWithZeroValuation v).valuationSubringˣ) :
        (completeDVFOfWithZeroValuation v).valuationSubring)) ∈
        (completeDVFOfWithZeroValuation v).maximalIdeal ^ (n + 1) := by
  let F : CompleteDVF.{u, 0} K := completeDVFOfWithZeroValuation v
  let loga : ((F.maximalIdeal ^ n : Ideal F.valuationSubring) : Type u) :=
    principalUnitLogSeriesOfHigherPrincipalUnitGroupOfWithZeroValuationScaled
      (v := v) (p := p) e n (π := π) hπ hπval hn hlevel
      hnKlog hnvalLog hcomplete u
  let expLogu : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) n :=
    principalUnitExpSeriesOfMaximalIdealPowOfWithZeroValuationScaled
      (v := v) (p := p) e n (π := π) hπ hπval hn hlevel
      hnKexp hnvalExp hcomplete loga
  let a0 : F.valuationSubring :=
    ((u : F.valuationSubringˣ) : F.valuationSubring) - 1
  have ha0 : a0 ∈ F.maximalIdeal ^ n := by
    dsimp [a0]
    exact (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.mem_iff
      (F := F) n (u : F.valuationSubringˣ)).1 u.property
  let b0 : F.valuationSubring :=
    ((expLogu : F.valuationSubringˣ) : F.valuationSubring) - 1
  have hdiff : b0 - a0 ∈ F.maximalIdeal ^ (n + 1) := by
    refine
      expSeries_logOnePlusSeries_sub_one_sub_self_mem_maximalIdeal_pow_succ_of_mem_maximalIdeal_pow
        (v := v) (p := p) e n (π := π) hπ hπval hlevel
        hnKlog hnvalLog hnKexp hnvalExp hcomplete
        (a := a0) (b := b0 - a0) ha0 ?_
    simp [a0, b0, expLogu, loga,
      principalUnitExpSeriesOfMaximalIdealPowOfWithZeroValuationScaled,
      principalUnitLogSeriesOfHigherPrincipalUnitGroupOfWithZeroValuationScaled, F]
  have hsub :
      ((expLogu : F.valuationSubringˣ) : F.valuationSubring) -
        ((u : F.valuationSubringˣ) : F.valuationSubring) =
      b0 - a0 := by
    simp [a0, b0]
  simpa [F, expLogu] using hsub ▸ hdiff

theorem principalUnitExpSeries_logSeries_idealQuotient_succ_eq_self_ofWithZeroValuationScaled
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    {p : ℕ} [Fact p.Prime] (e n : ℕ)
    {π : (completeDVFOfWithZeroValuation v).valuationSubring}
    (hπ : v.IsUniformizer (π : K))
    (hπval : v (π : K) = WithZero.exp (-1 : ℤ))
    (hn : 1 ≤ n)
    (hlevel : (e : ℚ) / ((p : ℚ) - 1) < (n : ℚ))
    (hnKlog : ∀ m : ℕ, (((m + 1 : ℕ) : K) ≠ 0))
    (hnvalLog : ∀ m : ℕ,
      v (((m + 1 : ℕ) : K)) =
        WithZero.exp (-((e : ℤ) * (padicValNat p (m + 1) : ℤ))))
    (hnKexp : ∀ m : ℕ, (((m.factorial : ℕ) : K) ≠ 0))
    (hnvalExp : ∀ m : ℕ,
      v (((m.factorial : ℕ) : K)) =
        WithZero.exp (-((e : ℤ) * (padicValNat p m.factorial : ℤ))))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K)
    (u : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) n) :
    Ideal.Quotient.mk ((completeDVFOfWithZeroValuation v).maximalIdeal ^ (n + 1))
        ((((principalUnitExpSeriesOfMaximalIdealPowOfWithZeroValuationScaled
            (v := v) (p := p) e n (π := π) hπ hπval hn hlevel
            hnKexp hnvalExp hcomplete
            (principalUnitLogSeriesOfHigherPrincipalUnitGroupOfWithZeroValuationScaled
              (v := v) (p := p) e n (π := π) hπ hπval hn hlevel
              hnKlog hnvalLog hcomplete u) :
          (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) n) :
          (completeDVFOfWithZeroValuation v).valuationSubringˣ) :
          (completeDVFOfWithZeroValuation v).valuationSubring)) =
      Ideal.Quotient.mk ((completeDVFOfWithZeroValuation v).maximalIdeal ^ (n + 1))
        (((u : (completeDVFOfWithZeroValuation v).valuationSubringˣ) :
          (completeDVFOfWithZeroValuation v).valuationSubring)) := by
  let F : CompleteDVF.{u, 0} K := completeDVFOfWithZeroValuation v
  let lhs : F.valuationSubring :=
    (((principalUnitExpSeriesOfMaximalIdealPowOfWithZeroValuationScaled
      (v := v) (p := p) e n (π := π) hπ hπval hn hlevel
      hnKexp hnvalExp hcomplete
      (principalUnitLogSeriesOfHigherPrincipalUnitGroupOfWithZeroValuationScaled
        (v := v) (p := p) e n (π := π) hπ hπval hn hlevel
        hnKlog hnvalLog hcomplete u) :
      (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) n) : F.valuationSubringˣ) : F.valuationSubring)
  let rhs : F.valuationSubring :=
    ((u : F.valuationSubringˣ) : F.valuationSubring)
  change Ideal.Quotient.mk (F.maximalIdeal ^ (n + 1)) lhs =
    Ideal.Quotient.mk (F.maximalIdeal ^ (n + 1)) rhs
  exact
    (Ideal.Quotient.mk_eq_mk_iff_sub_mem
      (I := F.maximalIdeal ^ (n + 1)) lhs rhs).2
      (by
        simpa [F, lhs, rhs] using
          principalUnitExpSeries_logSeries_sub_self_mem_maximalIdeal_pow_succ_ofWithZeroValuationScaled
            (v := v) (p := p) e n (π := π) hπ hπval hn hlevel
            hnKlog hnvalLog hnKexp hnvalExp hcomplete u)

theorem maximalIdealPowSubtype_eq_of_idealQuotient_eq_all
    (F : CompleteDVF.{u, 0} K) {n : ℕ}
    {a b : ((F.maximalIdeal ^ n : Ideal F.valuationSubring) : Type u)}
    (h :
      ∀ r : ℕ,
        Ideal.Quotient.mk (F.maximalIdeal ^ r) (a : F.valuationSubring) =
          Ideal.Quotient.mk (F.maximalIdeal ^ r) (b : F.valuationSubring)) :
    a = b := by
  apply Subtype.ext
  have hsub :
      ∀ r : ℕ,
        (a : F.valuationSubring) - (b : F.valuationSubring) ∈
          F.maximalIdeal ^ r := by
    intro r
    exact
      (Ideal.Quotient.mk_eq_mk_iff_sub_mem
        (I := F.maximalIdeal ^ r)
        (x := (a : F.valuationSubring))
        (y := (b : F.valuationSubring))).1 (h r)
  exact sub_eq_zero.mp (F.eq_zero_of_mem_maximalIdeal_pow_all hsub)

theorem maximalIdealPowSubtype_eq_of_idealQuotient_eq_ge
    (F : CompleteDVF.{u, 0} K) {n : ℕ}
    {a b : ((F.maximalIdeal ^ n : Ideal F.valuationSubring) : Type u)}
    (h :
      ∀ r : ℕ, n ≤ r →
        Ideal.Quotient.mk (F.maximalIdeal ^ r) (a : F.valuationSubring) =
          Ideal.Quotient.mk (F.maximalIdeal ^ r) (b : F.valuationSubring)) :
    a = b := by
  apply maximalIdealPowSubtype_eq_of_idealQuotient_eq_all F
  intro r
  by_cases hr : n ≤ r
  · exact h r hr
  · have hrle : r ≤ n := Nat.le_of_not_ge hr
    apply
      (Ideal.Quotient.mk_eq_mk_iff_sub_mem
        (I := F.maximalIdeal ^ r)
        (x := (a : F.valuationSubring))
        (y := (b : F.valuationSubring))).2
    have ha : (a : F.valuationSubring) ∈ F.maximalIdeal ^ r :=
      Ideal.pow_le_pow_right hrle a.property
    have hb : (b : F.valuationSubring) ∈ F.maximalIdeal ^ r :=
      Ideal.pow_le_pow_right hrle b.property
    exact (F.maximalIdeal ^ r).sub_mem ha hb

theorem higherPrincipalUnitGroup_eq_of_idealQuotient_eq_all
    (F : CompleteDVF.{u, 0} K) {n : ℕ}
    {u₁ u₂ : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) n}
    (h :
      ∀ r : ℕ,
        Ideal.Quotient.mk (F.maximalIdeal ^ r)
            ((u₁ : F.valuationSubringˣ) : F.valuationSubring) =
          Ideal.Quotient.mk (F.maximalIdeal ^ r)
            ((u₂ : F.valuationSubringˣ) : F.valuationSubring)) :
    u₁ = u₂ := by
  apply Subtype.ext
  exact F.unit_eq_of_idealQuotient_eq_all h

theorem higherPrincipalUnitGroup_eq_of_idealQuotient_eq_ge
    (F : CompleteDVF.{u, 0} K) {n : ℕ}
    {u₁ u₂ : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup F) n}
    (h :
      ∀ r : ℕ, n ≤ r →
        Ideal.Quotient.mk (F.maximalIdeal ^ r)
            ((u₁ : F.valuationSubringˣ) : F.valuationSubring) =
          Ideal.Quotient.mk (F.maximalIdeal ^ r)
            ((u₂ : F.valuationSubringˣ) : F.valuationSubring)) :
    u₁ = u₂ := by
  apply higherPrincipalUnitGroup_eq_of_idealQuotient_eq_all F
  intro r
  by_cases hr : n ≤ r
  · exact h r hr
  · have hrle : r ≤ n := Nat.le_of_not_ge hr
    apply
      (Ideal.Quotient.mk_eq_mk_iff_sub_mem
        (I := F.maximalIdeal ^ r)
        (x := ((u₁ : F.valuationSubringˣ) : F.valuationSubring))
        (y := ((u₂ : F.valuationSubringˣ) : F.valuationSubring))).2
    have hu₁n :
        ((u₁ : F.valuationSubringˣ) : F.valuationSubring) - 1 ∈
          F.maximalIdeal ^ n :=
      (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.mem_iff
        (F := F) n (u₁ : F.valuationSubringˣ)).1 u₁.property
    have hu₂n :
        ((u₂ : F.valuationSubringˣ) : F.valuationSubring) - 1 ∈
          F.maximalIdeal ^ n :=
      (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.mem_iff
        (F := F) n (u₂ : F.valuationSubringˣ)).1 u₂.property
    have hu₁r :
        ((u₁ : F.valuationSubringˣ) : F.valuationSubring) - 1 ∈
          F.maximalIdeal ^ r :=
      Ideal.pow_le_pow_right hrle hu₁n
    have hu₂r :
        ((u₂ : F.valuationSubringˣ) : F.valuationSubring) - 1 ∈
          F.maximalIdeal ^ r :=
      Ideal.pow_le_pow_right hrle hu₂n
    have hsub :
        ((u₁ : F.valuationSubringˣ) : F.valuationSubring) -
            ((u₂ : F.valuationSubringˣ) : F.valuationSubring) =
          (((u₁ : F.valuationSubringˣ) : F.valuationSubring) - 1) -
            (((u₂ : F.valuationSubringˣ) : F.valuationSubring) - 1) := by
      ring
    rw [hsub]
    exact (F.maximalIdeal ^ r).sub_mem hu₁r hu₂r

theorem principalUnitLogSeries_expSeries_eq_self_of_idealQuotient_eq_ge_ofWithZeroValuationScaled
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    {p : ℕ} [Fact p.Prime] (e n : ℕ)
    {π : (completeDVFOfWithZeroValuation v).valuationSubring}
    (hπ : v.IsUniformizer (π : K))
    (hπval : v (π : K) = WithZero.exp (-1 : ℤ))
    (hn : 1 ≤ n)
    (hlevel : (e : ℚ) / ((p : ℚ) - 1) < (n : ℚ))
    (hnKexp : ∀ m : ℕ, (((m.factorial : ℕ) : K) ≠ 0))
    (hnvalExp : ∀ m : ℕ,
      v (((m.factorial : ℕ) : K)) =
        WithZero.exp (-((e : ℤ) * (padicValNat p m.factorial : ℤ))))
    (hnKlog : ∀ m : ℕ, (((m + 1 : ℕ) : K) ≠ 0))
    (hnvalLog : ∀ m : ℕ,
      v (((m + 1 : ℕ) : K)) =
        WithZero.exp (-((e : ℤ) * (padicValNat p (m + 1) : ℤ))))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K)
    (a :
      ((completeDVFOfWithZeroValuation v).maximalIdeal ^ n :
        Ideal (completeDVFOfWithZeroValuation v).valuationSubring))
    (hquot :
      ∀ r : ℕ, n ≤ r →
        Ideal.Quotient.mk ((completeDVFOfWithZeroValuation v).maximalIdeal ^ r)
            (principalUnitLogSeriesOfHigherPrincipalUnitGroupOfWithZeroValuationScaled
              (v := v) (p := p) e n (π := π) hπ hπval hn hlevel
              hnKlog hnvalLog hcomplete
              (principalUnitExpSeriesOfMaximalIdealPowOfWithZeroValuationScaled
                (v := v) (p := p) e n (π := π) hπ hπval hn hlevel
                hnKexp hnvalExp hcomplete a) :
              (completeDVFOfWithZeroValuation v).valuationSubring) =
          Ideal.Quotient.mk ((completeDVFOfWithZeroValuation v).maximalIdeal ^ r)
            (a : (completeDVFOfWithZeroValuation v).valuationSubring)) :
    principalUnitLogSeriesOfHigherPrincipalUnitGroupOfWithZeroValuationScaled
        (v := v) (p := p) e n (π := π) hπ hπval hn hlevel
        hnKlog hnvalLog hcomplete
        (principalUnitExpSeriesOfMaximalIdealPowOfWithZeroValuationScaled
          (v := v) (p := p) e n (π := π) hπ hπval hn hlevel
          hnKexp hnvalExp hcomplete a) =
      a := by
  exact
    maximalIdealPowSubtype_eq_of_idealQuotient_eq_ge
      (completeDVFOfWithZeroValuation v) hquot

theorem principalUnitExpSeries_logSeries_eq_self_of_idealQuotient_eq_ge_ofWithZeroValuationScaled
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    {p : ℕ} [Fact p.Prime] (e n : ℕ)
    {π : (completeDVFOfWithZeroValuation v).valuationSubring}
    (hπ : v.IsUniformizer (π : K))
    (hπval : v (π : K) = WithZero.exp (-1 : ℤ))
    (hn : 1 ≤ n)
    (hlevel : (e : ℚ) / ((p : ℚ) - 1) < (n : ℚ))
    (hnKlog : ∀ m : ℕ, (((m + 1 : ℕ) : K) ≠ 0))
    (hnvalLog : ∀ m : ℕ,
      v (((m + 1 : ℕ) : K)) =
        WithZero.exp (-((e : ℤ) * (padicValNat p (m + 1) : ℤ))))
    (hnKexp : ∀ m : ℕ, (((m.factorial : ℕ) : K) ≠ 0))
    (hnvalExp : ∀ m : ℕ,
      v (((m.factorial : ℕ) : K)) =
        WithZero.exp (-((e : ℤ) * (padicValNat p m.factorial : ℤ))))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K)
    (u : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) n)
    (hquot :
      ∀ r : ℕ, n ≤ r →
        Ideal.Quotient.mk ((completeDVFOfWithZeroValuation v).maximalIdeal ^ r)
            (((principalUnitExpSeriesOfMaximalIdealPowOfWithZeroValuationScaled
                (v := v) (p := p) e n (π := π) hπ hπval hn hlevel
                hnKexp hnvalExp hcomplete
                (principalUnitLogSeriesOfHigherPrincipalUnitGroupOfWithZeroValuationScaled
                  (v := v) (p := p) e n (π := π) hπ hπval hn hlevel
                  hnKlog hnvalLog hcomplete u) :
              (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) n) :
              (completeDVFOfWithZeroValuation v).valuationSubringˣ) :
              (completeDVFOfWithZeroValuation v).valuationSubring) =
          Ideal.Quotient.mk ((completeDVFOfWithZeroValuation v).maximalIdeal ^ r)
            (((u : (completeDVFOfWithZeroValuation v).valuationSubringˣ) :
              (completeDVFOfWithZeroValuation v).valuationSubring))) :
    principalUnitExpSeriesOfMaximalIdealPowOfWithZeroValuationScaled
        (v := v) (p := p) e n (π := π) hπ hπval hn hlevel
        hnKexp hnvalExp hcomplete
        (principalUnitLogSeriesOfHigherPrincipalUnitGroupOfWithZeroValuationScaled
          (v := v) (p := p) e n (π := π) hπ hπval hn hlevel
          hnKlog hnvalLog hcomplete u) =
      u := by
  exact
    higherPrincipalUnitGroup_eq_of_idealQuotient_eq_ge
      (completeDVFOfWithZeroValuation v) hquot

theorem principalUnitLogSeries_expSeries_eq_self_of_sub_mem_ge_ofWithZeroValuationScaled
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    {p : ℕ} [Fact p.Prime] (e n : ℕ)
    {π : (completeDVFOfWithZeroValuation v).valuationSubring}
    (hπ : v.IsUniformizer (π : K))
    (hπval : v (π : K) = WithZero.exp (-1 : ℤ))
    (hn : 1 ≤ n)
    (hlevel : (e : ℚ) / ((p : ℚ) - 1) < (n : ℚ))
    (hnKexp : ∀ m : ℕ, (((m.factorial : ℕ) : K) ≠ 0))
    (hnvalExp : ∀ m : ℕ,
      v (((m.factorial : ℕ) : K)) =
        WithZero.exp (-((e : ℤ) * (padicValNat p m.factorial : ℤ))))
    (hnKlog : ∀ m : ℕ, (((m + 1 : ℕ) : K) ≠ 0))
    (hnvalLog : ∀ m : ℕ,
      v (((m + 1 : ℕ) : K)) =
        WithZero.exp (-((e : ℤ) * (padicValNat p (m + 1) : ℤ))))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K)
    (a :
      ((completeDVFOfWithZeroValuation v).maximalIdeal ^ n :
        Ideal (completeDVFOfWithZeroValuation v).valuationSubring))
    (hmem :
      ∀ r : ℕ, n ≤ r →
        (principalUnitLogSeriesOfHigherPrincipalUnitGroupOfWithZeroValuationScaled
              (v := v) (p := p) e n (π := π) hπ hπval hn hlevel
              hnKlog hnvalLog hcomplete
              (principalUnitExpSeriesOfMaximalIdealPowOfWithZeroValuationScaled
                (v := v) (p := p) e n (π := π) hπ hπval hn hlevel
                hnKexp hnvalExp hcomplete a) :
            (completeDVFOfWithZeroValuation v).valuationSubring) -
          (a : (completeDVFOfWithZeroValuation v).valuationSubring) ∈
            (completeDVFOfWithZeroValuation v).maximalIdeal ^ r) :
    principalUnitLogSeriesOfHigherPrincipalUnitGroupOfWithZeroValuationScaled
        (v := v) (p := p) e n (π := π) hπ hπval hn hlevel
        hnKlog hnvalLog hcomplete
        (principalUnitExpSeriesOfMaximalIdealPowOfWithZeroValuationScaled
          (v := v) (p := p) e n (π := π) hπ hπval hn hlevel
          hnKexp hnvalExp hcomplete a) =
      a := by
  apply
    principalUnitLogSeries_expSeries_eq_self_of_idealQuotient_eq_ge_ofWithZeroValuationScaled
      (v := v) (p := p) e n (π := π) hπ hπval hn hlevel
      hnKexp hnvalExp hnKlog hnvalLog hcomplete a
  intro r hr
  exact
    (Ideal.Quotient.mk_eq_mk_iff_sub_mem
      (I := (completeDVFOfWithZeroValuation v).maximalIdeal ^ r)
      (x :=
        (principalUnitLogSeriesOfHigherPrincipalUnitGroupOfWithZeroValuationScaled
            (v := v) (p := p) e n (π := π) hπ hπval hn hlevel
            hnKlog hnvalLog hcomplete
            (principalUnitExpSeriesOfMaximalIdealPowOfWithZeroValuationScaled
              (v := v) (p := p) e n (π := π) hπ hπval hn hlevel
              hnKexp hnvalExp hcomplete a) :
          (completeDVFOfWithZeroValuation v).valuationSubring))
      (y := (a : (completeDVFOfWithZeroValuation v).valuationSubring))).2
      (hmem r hr)

theorem principalUnitExpSeries_logSeries_eq_self_of_sub_mem_ge_ofWithZeroValuationScaled
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    {p : ℕ} [Fact p.Prime] (e n : ℕ)
    {π : (completeDVFOfWithZeroValuation v).valuationSubring}
    (hπ : v.IsUniformizer (π : K))
    (hπval : v (π : K) = WithZero.exp (-1 : ℤ))
    (hn : 1 ≤ n)
    (hlevel : (e : ℚ) / ((p : ℚ) - 1) < (n : ℚ))
    (hnKlog : ∀ m : ℕ, (((m + 1 : ℕ) : K) ≠ 0))
    (hnvalLog : ∀ m : ℕ,
      v (((m + 1 : ℕ) : K)) =
        WithZero.exp (-((e : ℤ) * (padicValNat p (m + 1) : ℤ))))
    (hnKexp : ∀ m : ℕ, (((m.factorial : ℕ) : K) ≠ 0))
    (hnvalExp : ∀ m : ℕ,
      v (((m.factorial : ℕ) : K)) =
        WithZero.exp (-((e : ℤ) * (padicValNat p m.factorial : ℤ))))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K)
    (u : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) n)
    (hmem :
      ∀ r : ℕ, n ≤ r →
        (((principalUnitExpSeriesOfMaximalIdealPowOfWithZeroValuationScaled
              (v := v) (p := p) e n (π := π) hπ hπval hn hlevel
              hnKexp hnvalExp hcomplete
              (principalUnitLogSeriesOfHigherPrincipalUnitGroupOfWithZeroValuationScaled
                (v := v) (p := p) e n (π := π) hπ hπval hn hlevel
                hnKlog hnvalLog hcomplete u) :
            (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) n) :
            (completeDVFOfWithZeroValuation v).valuationSubringˣ) :
            (completeDVFOfWithZeroValuation v).valuationSubring) -
          (((u : (completeDVFOfWithZeroValuation v).valuationSubringˣ) :
            (completeDVFOfWithZeroValuation v).valuationSubring)) ∈
            (completeDVFOfWithZeroValuation v).maximalIdeal ^ r) :
    principalUnitExpSeriesOfMaximalIdealPowOfWithZeroValuationScaled
        (v := v) (p := p) e n (π := π) hπ hπval hn hlevel
        hnKexp hnvalExp hcomplete
        (principalUnitLogSeriesOfHigherPrincipalUnitGroupOfWithZeroValuationScaled
          (v := v) (p := p) e n (π := π) hπ hπval hn hlevel
          hnKlog hnvalLog hcomplete u) =
      u := by
  apply
    principalUnitExpSeries_logSeries_eq_self_of_idealQuotient_eq_ge_ofWithZeroValuationScaled
      (v := v) (p := p) e n (π := π) hπ hπval hn hlevel
      hnKlog hnvalLog hnKexp hnvalExp hcomplete u
  intro r hr
  exact
    (Ideal.Quotient.mk_eq_mk_iff_sub_mem
      (I := (completeDVFOfWithZeroValuation v).maximalIdeal ^ r)
      (x :=
        (((principalUnitExpSeriesOfMaximalIdealPowOfWithZeroValuationScaled
              (v := v) (p := p) e n (π := π) hπ hπval hn hlevel
              hnKexp hnvalExp hcomplete
              (principalUnitLogSeriesOfHigherPrincipalUnitGroupOfWithZeroValuationScaled
                (v := v) (p := p) e n (π := π) hπ hπval hn hlevel
                hnKlog hnvalLog hcomplete u) :
            (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) n) :
            (completeDVFOfWithZeroValuation v).valuationSubringˣ) :
            (completeDVFOfWithZeroValuation v).valuationSubring))
      (y :=
        (((u : (completeDVFOfWithZeroValuation v).valuationSubringˣ) :
          (completeDVFOfWithZeroValuation v).valuationSubring)))).2
      (hmem r hr)

noncomputable def principalUnitExpLogEquivOfExact_ofWithZeroValuationScaled
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    {p : ℕ} [Fact p.Prime] (e n : ℕ)
    {π : (completeDVFOfWithZeroValuation v).valuationSubring}
    (hπ : v.IsUniformizer (π : K))
    (hπval : v (π : K) = WithZero.exp (-1 : ℤ))
    (hn : 1 ≤ n)
    (hlevel : (e : ℚ) / ((p : ℚ) - 1) < (n : ℚ))
    (hnKexp : ∀ m : ℕ, (((m.factorial : ℕ) : K) ≠ 0))
    (hnvalExp : ∀ m : ℕ,
      v (((m.factorial : ℕ) : K)) =
        WithZero.exp (-((e : ℤ) * (padicValNat p m.factorial : ℤ))))
    (hnKlog : ∀ m : ℕ, (((m + 1 : ℕ) : K) ≠ 0))
    (hnvalLog : ∀ m : ℕ,
      v (((m + 1 : ℕ) : K)) =
        WithZero.exp (-((e : ℤ) * (padicValNat p (m + 1) : ℤ))))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K)
    (hlog_exp :
      ∀ a :
        ((completeDVFOfWithZeroValuation v).maximalIdeal ^ n :
          Ideal (completeDVFOfWithZeroValuation v).valuationSubring),
        principalUnitLogSeriesOfHigherPrincipalUnitGroupOfWithZeroValuationScaled
          (v := v) (p := p) e n (π := π) hπ hπval hn hlevel
          hnKlog hnvalLog hcomplete
          (principalUnitExpSeriesOfMaximalIdealPowOfWithZeroValuationScaled
            (v := v) (p := p) e n (π := π) hπ hπval hn hlevel
            hnKexp hnvalExp hcomplete a) =
        a)
    (hexp_log :
      ∀ u : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) n,
        principalUnitExpSeriesOfMaximalIdealPowOfWithZeroValuationScaled
          (v := v) (p := p) e n (π := π) hπ hπval hn hlevel
          hnKexp hnvalExp hcomplete
          (principalUnitLogSeriesOfHigherPrincipalUnitGroupOfWithZeroValuationScaled
            (v := v) (p := p) e n (π := π) hπ hπval hn hlevel
            hnKlog hnvalLog hcomplete u) =
        u) :
    ((completeDVFOfWithZeroValuation v).maximalIdeal ^ n :
      Ideal (completeDVFOfWithZeroValuation v).valuationSubring) ≃
      (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) n where
  toFun a :=
    principalUnitExpSeriesOfMaximalIdealPowOfWithZeroValuationScaled
      (v := v) (p := p) e n (π := π) hπ hπval hn hlevel
      hnKexp hnvalExp hcomplete a
  invFun u :=
    principalUnitLogSeriesOfHigherPrincipalUnitGroupOfWithZeroValuationScaled
      (v := v) (p := p) e n (π := π) hπ hπval hn hlevel
      hnKlog hnvalLog hcomplete u
  left_inv a := hlog_exp a
  right_inv u := hexp_log u

noncomputable def principalUnitExpLogMulEquivOfExact_ofWithZeroValuationScaled
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    [Algebra ℚ K]
    {p : ℕ} [Fact p.Prime] (e n : ℕ)
    {π : (completeDVFOfWithZeroValuation v).valuationSubring}
    (hπ : v.IsUniformizer (π : K))
    (hπval : v (π : K) = WithZero.exp (-1 : ℤ))
    (hn : 1 ≤ n)
    (hlevel : (e : ℚ) / ((p : ℚ) - 1) < (n : ℚ))
    (hnKexp : ∀ m : ℕ, (((m.factorial : ℕ) : K) ≠ 0))
    (hnvalExp : ∀ m : ℕ,
      v (((m.factorial : ℕ) : K)) =
        WithZero.exp (-((e : ℤ) * (padicValNat p m.factorial : ℤ))))
    (hnKlog : ∀ m : ℕ, (((m + 1 : ℕ) : K) ≠ 0))
    (hnvalLog : ∀ m : ℕ,
      v (((m + 1 : ℕ) : K)) =
        WithZero.exp (-((e : ℤ) * (padicValNat p (m + 1) : ℤ))))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K)
    (hlog_exp :
      ∀ a :
        ((completeDVFOfWithZeroValuation v).maximalIdeal ^ n :
          Ideal (completeDVFOfWithZeroValuation v).valuationSubring),
        principalUnitLogSeriesOfHigherPrincipalUnitGroupOfWithZeroValuationScaled
          (v := v) (p := p) e n (π := π) hπ hπval hn hlevel
          hnKlog hnvalLog hcomplete
          (principalUnitExpSeriesOfMaximalIdealPowOfWithZeroValuationScaled
            (v := v) (p := p) e n (π := π) hπ hπval hn hlevel
            hnKexp hnvalExp hcomplete a) =
        a)
    (hexp_log :
      ∀ u : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) n,
        principalUnitExpSeriesOfMaximalIdealPowOfWithZeroValuationScaled
          (v := v) (p := p) e n (π := π) hπ hπval hn hlevel
          hnKexp hnvalExp hcomplete
          (principalUnitLogSeriesOfHigherPrincipalUnitGroupOfWithZeroValuationScaled
            (v := v) (p := p) e n (π := π) hπ hπval hn hlevel
            hnKlog hnvalLog hcomplete u) =
        u) :
    Multiplicative
      ((completeDVFOfWithZeroValuation v).maximalIdeal ^ n :
        Ideal (completeDVFOfWithZeroValuation v).valuationSubring) ≃*
      (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) n where
  toFun a :=
    principalUnitExpSeriesOfMaximalIdealPowOfWithZeroValuationScaled
      (v := v) (p := p) e n (π := π) hπ hπval hn hlevel
      hnKexp hnvalExp hcomplete a.toAdd
  invFun u :=
    Multiplicative.ofAdd
      (principalUnitLogSeriesOfHigherPrincipalUnitGroupOfWithZeroValuationScaled
        (v := v) (p := p) e n (π := π) hπ hπval hn hlevel
        hnKlog hnvalLog hcomplete u)
  left_inv a := by
    apply Multiplicative.ext
    simpa using hlog_exp a.toAdd
  right_inv u := by
    simpa using hexp_log u
  map_mul' a b := by
    simpa using
      principalUnitExpSeries_maximalIdealPow_add_eq_mul_ofWithZeroValuationScaled
        (v := v) (p := p) e n (π := π) hπ hπval hn hlevel
        hnKexp hnvalExp hcomplete a.toAdd b.toAdd

noncomputable def principalUnitExpLogEquivOfIdealQuotient_ge_ofWithZeroValuationScaled
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    {p : ℕ} [Fact p.Prime] (e n : ℕ)
    {π : (completeDVFOfWithZeroValuation v).valuationSubring}
    (hπ : v.IsUniformizer (π : K))
    (hπval : v (π : K) = WithZero.exp (-1 : ℤ))
    (hn : 1 ≤ n)
    (hlevel : (e : ℚ) / ((p : ℚ) - 1) < (n : ℚ))
    (hnKexp : ∀ m : ℕ, (((m.factorial : ℕ) : K) ≠ 0))
    (hnvalExp : ∀ m : ℕ,
      v (((m.factorial : ℕ) : K)) =
        WithZero.exp (-((e : ℤ) * (padicValNat p m.factorial : ℤ))))
    (hnKlog : ∀ m : ℕ, (((m + 1 : ℕ) : K) ≠ 0))
    (hnvalLog : ∀ m : ℕ,
      v (((m + 1 : ℕ) : K)) =
        WithZero.exp (-((e : ℤ) * (padicValNat p (m + 1) : ℤ))))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K)
    (hlog_exp_quot :
      ∀ a :
        ((completeDVFOfWithZeroValuation v).maximalIdeal ^ n :
          Ideal (completeDVFOfWithZeroValuation v).valuationSubring),
        ∀ r : ℕ, n ≤ r →
          Ideal.Quotient.mk ((completeDVFOfWithZeroValuation v).maximalIdeal ^ r)
              (principalUnitLogSeriesOfHigherPrincipalUnitGroupOfWithZeroValuationScaled
                (v := v) (p := p) e n (π := π) hπ hπval hn hlevel
                hnKlog hnvalLog hcomplete
                (principalUnitExpSeriesOfMaximalIdealPowOfWithZeroValuationScaled
                  (v := v) (p := p) e n (π := π) hπ hπval hn hlevel
                  hnKexp hnvalExp hcomplete a) :
                (completeDVFOfWithZeroValuation v).valuationSubring) =
            Ideal.Quotient.mk ((completeDVFOfWithZeroValuation v).maximalIdeal ^ r)
              (a : (completeDVFOfWithZeroValuation v).valuationSubring))
    (hexp_log_quot :
      ∀ u : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) n,
        ∀ r : ℕ, n ≤ r →
          Ideal.Quotient.mk ((completeDVFOfWithZeroValuation v).maximalIdeal ^ r)
              (((principalUnitExpSeriesOfMaximalIdealPowOfWithZeroValuationScaled
                  (v := v) (p := p) e n (π := π) hπ hπval hn hlevel
                  hnKexp hnvalExp hcomplete
                  (principalUnitLogSeriesOfHigherPrincipalUnitGroupOfWithZeroValuationScaled
                    (v := v) (p := p) e n (π := π) hπ hπval hn hlevel
                    hnKlog hnvalLog hcomplete u) :
                (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) n) :
                (completeDVFOfWithZeroValuation v).valuationSubringˣ) :
                (completeDVFOfWithZeroValuation v).valuationSubring) =
            Ideal.Quotient.mk ((completeDVFOfWithZeroValuation v).maximalIdeal ^ r)
              (((u : (completeDVFOfWithZeroValuation v).valuationSubringˣ) :
                (completeDVFOfWithZeroValuation v).valuationSubring))) :
    ((completeDVFOfWithZeroValuation v).maximalIdeal ^ n :
      Ideal (completeDVFOfWithZeroValuation v).valuationSubring) ≃
      (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) n :=
  principalUnitExpLogEquivOfExact_ofWithZeroValuationScaled
    (v := v) (p := p) e n (π := π) hπ hπval hn hlevel
    hnKexp hnvalExp hnKlog hnvalLog hcomplete
    (fun a =>
      principalUnitLogSeries_expSeries_eq_self_of_idealQuotient_eq_ge_ofWithZeroValuationScaled
        (v := v) (p := p) e n (π := π) hπ hπval hn hlevel
        hnKexp hnvalExp hnKlog hnvalLog hcomplete a (hlog_exp_quot a))
    (fun u =>
      principalUnitExpSeries_logSeries_eq_self_of_idealQuotient_eq_ge_ofWithZeroValuationScaled
        (v := v) (p := p) e n (π := π) hπ hπval hn hlevel
        hnKlog hnvalLog hnKexp hnvalExp hcomplete u (hexp_log_quot u))

noncomputable def principalUnitExpLogMulEquivOfIdealQuotient_ge_ofWithZeroValuationScaled
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    [Algebra ℚ K]
    {p : ℕ} [Fact p.Prime] (e n : ℕ)
    {π : (completeDVFOfWithZeroValuation v).valuationSubring}
    (hπ : v.IsUniformizer (π : K))
    (hπval : v (π : K) = WithZero.exp (-1 : ℤ))
    (hn : 1 ≤ n)
    (hlevel : (e : ℚ) / ((p : ℚ) - 1) < (n : ℚ))
    (hnKexp : ∀ m : ℕ, (((m.factorial : ℕ) : K) ≠ 0))
    (hnvalExp : ∀ m : ℕ,
      v (((m.factorial : ℕ) : K)) =
        WithZero.exp (-((e : ℤ) * (padicValNat p m.factorial : ℤ))))
    (hnKlog : ∀ m : ℕ, (((m + 1 : ℕ) : K) ≠ 0))
    (hnvalLog : ∀ m : ℕ,
      v (((m + 1 : ℕ) : K)) =
        WithZero.exp (-((e : ℤ) * (padicValNat p (m + 1) : ℤ))))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K)
    (hlog_exp_quot :
      ∀ a :
        ((completeDVFOfWithZeroValuation v).maximalIdeal ^ n :
          Ideal (completeDVFOfWithZeroValuation v).valuationSubring),
        ∀ r : ℕ, n ≤ r →
          Ideal.Quotient.mk ((completeDVFOfWithZeroValuation v).maximalIdeal ^ r)
              (principalUnitLogSeriesOfHigherPrincipalUnitGroupOfWithZeroValuationScaled
                (v := v) (p := p) e n (π := π) hπ hπval hn hlevel
                hnKlog hnvalLog hcomplete
                (principalUnitExpSeriesOfMaximalIdealPowOfWithZeroValuationScaled
                  (v := v) (p := p) e n (π := π) hπ hπval hn hlevel
                  hnKexp hnvalExp hcomplete a) :
                (completeDVFOfWithZeroValuation v).valuationSubring) =
            Ideal.Quotient.mk ((completeDVFOfWithZeroValuation v).maximalIdeal ^ r)
              (a : (completeDVFOfWithZeroValuation v).valuationSubring))
    (hexp_log_quot :
      ∀ u : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) n,
        ∀ r : ℕ, n ≤ r →
          Ideal.Quotient.mk ((completeDVFOfWithZeroValuation v).maximalIdeal ^ r)
              (((principalUnitExpSeriesOfMaximalIdealPowOfWithZeroValuationScaled
                  (v := v) (p := p) e n (π := π) hπ hπval hn hlevel
                  hnKexp hnvalExp hcomplete
                  (principalUnitLogSeriesOfHigherPrincipalUnitGroupOfWithZeroValuationScaled
                    (v := v) (p := p) e n (π := π) hπ hπval hn hlevel
                    hnKlog hnvalLog hcomplete u) :
                (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) n) :
                (completeDVFOfWithZeroValuation v).valuationSubringˣ) :
                (completeDVFOfWithZeroValuation v).valuationSubring) =
            Ideal.Quotient.mk ((completeDVFOfWithZeroValuation v).maximalIdeal ^ r)
              (((u : (completeDVFOfWithZeroValuation v).valuationSubringˣ) :
                (completeDVFOfWithZeroValuation v).valuationSubring))) :
    Multiplicative
      ((completeDVFOfWithZeroValuation v).maximalIdeal ^ n :
        Ideal (completeDVFOfWithZeroValuation v).valuationSubring) ≃*
      (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) n :=
  principalUnitExpLogMulEquivOfExact_ofWithZeroValuationScaled
    (v := v) (p := p) e n (π := π) hπ hπval hn hlevel
    hnKexp hnvalExp hnKlog hnvalLog hcomplete
    (fun a =>
      principalUnitLogSeries_expSeries_eq_self_of_idealQuotient_eq_ge_ofWithZeroValuationScaled
        (v := v) (p := p) e n (π := π) hπ hπval hn hlevel
        hnKexp hnvalExp hnKlog hnvalLog hcomplete a (hlog_exp_quot a))
    (fun u =>
      principalUnitExpSeries_logSeries_eq_self_of_idealQuotient_eq_ge_ofWithZeroValuationScaled
        (v := v) (p := p) e n (π := π) hπ hπval hn hlevel
        hnKlog hnvalLog hnKexp hnvalExp hcomplete u (hexp_log_quot u))

noncomputable def principalUnitExpLogEquivOfSubMem_ge_ofWithZeroValuationScaled
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    {p : ℕ} [Fact p.Prime] (e n : ℕ)
    {π : (completeDVFOfWithZeroValuation v).valuationSubring}
    (hπ : v.IsUniformizer (π : K))
    (hπval : v (π : K) = WithZero.exp (-1 : ℤ))
    (hn : 1 ≤ n)
    (hlevel : (e : ℚ) / ((p : ℚ) - 1) < (n : ℚ))
    (hnKexp : ∀ m : ℕ, (((m.factorial : ℕ) : K) ≠ 0))
    (hnvalExp : ∀ m : ℕ,
      v (((m.factorial : ℕ) : K)) =
        WithZero.exp (-((e : ℤ) * (padicValNat p m.factorial : ℤ))))
    (hnKlog : ∀ m : ℕ, (((m + 1 : ℕ) : K) ≠ 0))
    (hnvalLog : ∀ m : ℕ,
      v (((m + 1 : ℕ) : K)) =
        WithZero.exp (-((e : ℤ) * (padicValNat p (m + 1) : ℤ))))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K)
    (hlog_exp_mem :
      ∀ a :
        ((completeDVFOfWithZeroValuation v).maximalIdeal ^ n :
          Ideal (completeDVFOfWithZeroValuation v).valuationSubring),
        ∀ r : ℕ, n ≤ r →
          (principalUnitLogSeriesOfHigherPrincipalUnitGroupOfWithZeroValuationScaled
                (v := v) (p := p) e n (π := π) hπ hπval hn hlevel
                hnKlog hnvalLog hcomplete
                (principalUnitExpSeriesOfMaximalIdealPowOfWithZeroValuationScaled
                  (v := v) (p := p) e n (π := π) hπ hπval hn hlevel
                  hnKexp hnvalExp hcomplete a) :
              (completeDVFOfWithZeroValuation v).valuationSubring) -
            (a : (completeDVFOfWithZeroValuation v).valuationSubring) ∈
              (completeDVFOfWithZeroValuation v).maximalIdeal ^ r)
    (hexp_log_mem :
      ∀ u : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) n,
        ∀ r : ℕ, n ≤ r →
          (((principalUnitExpSeriesOfMaximalIdealPowOfWithZeroValuationScaled
                (v := v) (p := p) e n (π := π) hπ hπval hn hlevel
                hnKexp hnvalExp hcomplete
                (principalUnitLogSeriesOfHigherPrincipalUnitGroupOfWithZeroValuationScaled
                  (v := v) (p := p) e n (π := π) hπ hπval hn hlevel
                  hnKlog hnvalLog hcomplete u) :
              (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) n) :
              (completeDVFOfWithZeroValuation v).valuationSubringˣ) :
              (completeDVFOfWithZeroValuation v).valuationSubring) -
            (((u : (completeDVFOfWithZeroValuation v).valuationSubringˣ) :
              (completeDVFOfWithZeroValuation v).valuationSubring)) ∈
              (completeDVFOfWithZeroValuation v).maximalIdeal ^ r) :
    ((completeDVFOfWithZeroValuation v).maximalIdeal ^ n :
      Ideal (completeDVFOfWithZeroValuation v).valuationSubring) ≃
      (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) n :=
  principalUnitExpLogEquivOfExact_ofWithZeroValuationScaled
    (v := v) (p := p) e n (π := π) hπ hπval hn hlevel
    hnKexp hnvalExp hnKlog hnvalLog hcomplete
    (fun a =>
      principalUnitLogSeries_expSeries_eq_self_of_sub_mem_ge_ofWithZeroValuationScaled
        (v := v) (p := p) e n (π := π) hπ hπval hn hlevel
        hnKexp hnvalExp hnKlog hnvalLog hcomplete a (hlog_exp_mem a))
    (fun u =>
      principalUnitExpSeries_logSeries_eq_self_of_sub_mem_ge_ofWithZeroValuationScaled
        (v := v) (p := p) e n (π := π) hπ hπval hn hlevel
        hnKlog hnvalLog hnKexp hnvalExp hcomplete u (hexp_log_mem u))

noncomputable def principalUnitExpLogMulEquivOfSubMem_ge_ofWithZeroValuationScaled
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    [Algebra ℚ K]
    {p : ℕ} [Fact p.Prime] (e n : ℕ)
    {π : (completeDVFOfWithZeroValuation v).valuationSubring}
    (hπ : v.IsUniformizer (π : K))
    (hπval : v (π : K) = WithZero.exp (-1 : ℤ))
    (hn : 1 ≤ n)
    (hlevel : (e : ℚ) / ((p : ℚ) - 1) < (n : ℚ))
    (hnKexp : ∀ m : ℕ, (((m.factorial : ℕ) : K) ≠ 0))
    (hnvalExp : ∀ m : ℕ,
      v (((m.factorial : ℕ) : K)) =
        WithZero.exp (-((e : ℤ) * (padicValNat p m.factorial : ℤ))))
    (hnKlog : ∀ m : ℕ, (((m + 1 : ℕ) : K) ≠ 0))
    (hnvalLog : ∀ m : ℕ,
      v (((m + 1 : ℕ) : K)) =
        WithZero.exp (-((e : ℤ) * (padicValNat p (m + 1) : ℤ))))
    (hcomplete :
      letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
      CompleteSpace K)
    (hlog_exp_mem :
      ∀ a :
        ((completeDVFOfWithZeroValuation v).maximalIdeal ^ n :
          Ideal (completeDVFOfWithZeroValuation v).valuationSubring),
        ∀ r : ℕ, n ≤ r →
          (principalUnitLogSeriesOfHigherPrincipalUnitGroupOfWithZeroValuationScaled
                (v := v) (p := p) e n (π := π) hπ hπval hn hlevel
                hnKlog hnvalLog hcomplete
                (principalUnitExpSeriesOfMaximalIdealPowOfWithZeroValuationScaled
                  (v := v) (p := p) e n (π := π) hπ hπval hn hlevel
                  hnKexp hnvalExp hcomplete a) :
              (completeDVFOfWithZeroValuation v).valuationSubring) -
            (a : (completeDVFOfWithZeroValuation v).valuationSubring) ∈
              (completeDVFOfWithZeroValuation v).maximalIdeal ^ r)
    (hexp_log_mem :
      ∀ u : (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) n,
        ∀ r : ℕ, n ≤ r →
          (((principalUnitExpSeriesOfMaximalIdealPowOfWithZeroValuationScaled
                (v := v) (p := p) e n (π := π) hπ hπval hn hlevel
                hnKexp hnvalExp hcomplete
                (principalUnitLogSeriesOfHigherPrincipalUnitGroupOfWithZeroValuationScaled
                  (v := v) (p := p) e n (π := π) hπ hπval hn hlevel
                  hnKlog hnvalLog hcomplete u) :
              (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) n) :
              (completeDVFOfWithZeroValuation v).valuationSubringˣ) :
              (completeDVFOfWithZeroValuation v).valuationSubring) -
            (((u : (completeDVFOfWithZeroValuation v).valuationSubringˣ) :
              (completeDVFOfWithZeroValuation v).valuationSubring)) ∈
              (completeDVFOfWithZeroValuation v).maximalIdeal ^ r) :
    Multiplicative
      ((completeDVFOfWithZeroValuation v).maximalIdeal ^ n :
        Ideal (completeDVFOfWithZeroValuation v).valuationSubring) ≃*
      (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (completeDVFOfWithZeroValuation v)) n :=
  principalUnitExpLogMulEquivOfExact_ofWithZeroValuationScaled
    (v := v) (p := p) e n (π := π) hπ hπval hn hlevel
    hnKexp hnvalExp hnKlog hnvalLog hcomplete
    (fun a =>
      principalUnitLogSeries_expSeries_eq_self_of_sub_mem_ge_ofWithZeroValuationScaled
        (v := v) (p := p) e n (π := π) hπ hπval hn hlevel
        hnKexp hnvalExp hnKlog hnvalLog hcomplete a (hlog_exp_mem a))
    (fun u =>
      principalUnitExpSeries_logSeries_eq_self_of_sub_mem_ge_ofWithZeroValuationScaled
        (v := v) (p := p) e n (π := π) hπ hπval hn hlevel
        hnKlog hnvalLog hnKexp hnvalExp hcomplete u (hexp_log_mem u))

end MultiplicativeIntegerValuation
end LocalFieldTheory.DiscreteValuationField

end
end


-- ValuedFieldTheory.Valuation.DiscreteValuationField.CompleteDVRExpansion
section
noncomputable section

namespace LubinTate
namespace Valuations

universe u v

open ValuationTheory.DiscreteValuationField

structure residueRepresentativeSystemOf
    (O : Type u) [CommRing O] [IsLocalRing O] where

  repr : IsLocalRing.ResidueField O → O

  residue_repr : ∀ a : IsLocalRing.ResidueField O,
    IsLocalRing.residue O (repr a) = a

  repr_zero : repr 0 = 0

namespace residueRepresentativeSystemOf

variable (O : Type u) [CommRing O] [IsLocalRing O]

noncomputable def ofChoice : residueRepresentativeSystemOf O := by
  classical
  refine
    { repr := fun a =>
        if ha : a = 0 then 0 else Classical.choose (IsLocalRing.residue_surjective a)
      residue_repr := ?_
      repr_zero := ?_ }
  · intro a
    by_cases ha : a = 0
    · simp [ha]
    · simp [ha, Classical.choose_spec (IsLocalRing.residue_surjective a)]
  · simp

end residueRepresentativeSystemOf

abbrev residueRepresentativeSystem
    {K : Type u} [Field K]
    (F : CompleteDVF.{u, v} K) :=
  residueRepresentativeSystemOf F.valuationSubring

namespace residueRepresentativeSystem

variable {K : Type u} [Field K]
variable (F : CompleteDVF.{u, v} K)

noncomputable def ofChoice : residueRepresentativeSystem F := by
  exact residueRepresentativeSystemOf.ofChoice F.valuationSubring

end residueRepresentativeSystem

variable {K : Type u} [Field K]
variable (F : CompleteDVF.{u, v} K)

theorem exists_remainder_step
    (R : residueRepresentativeSystem F)
    (π : F.valuationSubring) (hπ : F.valuation.IsUniformizer (π : K))
    (r : F.valuationSubring) :
    ∃ b : F.valuationSubring,
      r = R.repr (F.residueMap r) + π * b := by
  have hres :
      F.residueMap (r - R.repr (F.residueMap r)) = 0 := by
    simp [map_sub, R.residue_repr]
  have hmem :
      r - R.repr (F.residueMap r) ∈ F.maximalIdeal :=
    (F.residue_eq_zero_iff _).1 hres
  have hspan :
      r - R.repr (F.residueMap r) ∈
        Ideal.span ({π} : Set F.valuationSubring) := by
    simpa [F.maximalIdeal_eq_span_uniformizer hπ] using hmem
  rcases (Ideal.mem_span_singleton.mp hspan) with ⟨b, hb⟩
  refine ⟨b, ?_⟩
  rw [sub_eq_iff_eq_add] at hb
  simpa [add_comm] using hb

noncomputable def remainder
    (R : residueRepresentativeSystem F)
    (π : F.valuationSubring) (hπ : F.valuation.IsUniformizer (π : K))
    (u : F.valuationSubring) :
    ℕ → F.valuationSubring
  | 0 => u
  | n + 1 =>
      Classical.choose
        (exists_remainder_step F R π hπ
          (remainder R π hπ u n))

noncomputable def coeff
    (R : residueRepresentativeSystem F)
    (π : F.valuationSubring) (hπ : F.valuation.IsUniformizer (π : K))
    (u : F.valuationSubring) (n : ℕ) :
    F.valuationSubring :=
  R.repr (F.residueMap (remainder F R π hπ u n))

theorem remainder_step
    (R : residueRepresentativeSystem F)
    (π : F.valuationSubring) (hπ : F.valuation.IsUniformizer (π : K))
    (u : F.valuationSubring) (n : ℕ) :
    remainder F R π hπ u n =
      coeff F R π hπ u n +
        π * remainder F R π hπ u (n + 1) := by
  exact
    Classical.choose_spec
      (exists_remainder_step F R π hπ
        (remainder F R π hπ u n))

theorem residueMap_add_uniformizer_mul
    (π : F.valuationSubring) (hπ : F.valuation.IsUniformizer (π : K))
    (a b : F.valuationSubring) :
    F.residueMap (a + π * b) = F.residueMap a := by
  have hπ_res : F.residueMap π = 0 :=
    (F.residue_eq_zero_iff π).2 (F.uniformizer_mem_maximalIdeal hπ)
  rw [map_add, map_mul, hπ_res, zero_mul, add_zero]

theorem coeff_remainder_unique
    (R : residueRepresentativeSystem F)
    (π : F.valuationSubring) (hπ : F.valuation.IsUniformizer (π : K))
    (u : F.valuationSubring)
    (c b : ℕ → F.valuationSubring)
    (hb0 : b 0 = u)
    (hstep : ∀ n : ℕ, b n = c n + π * b (n + 1))
    (hcoeff_repr : ∀ n : ℕ, ∃ a : F.residueField, c n = R.repr a) :
    ∀ n : ℕ,
      b n = remainder F R π hπ u n ∧
        c n = coeff F R π hπ u n := by
  classical
  have hπ_ne : π ≠ 0 := by
    intro hzero
    exact hπ.ne_zero (by simpa using congrArg (fun x : F.valuationSubring => (x : K)) hzero)
  have coeff_eq_of_remainder_eq :
      ∀ n : ℕ,
        b n = remainder F R π hπ u n →
          c n = coeff F R π hπ u n := by
    intro n hb
    rcases hcoeff_repr n with ⟨a, ha⟩
    have hres_eq : F.residueMap (b n) = F.residueMap (c n) := by
      rw [hstep n]
      exact residueMap_add_uniformizer_mul F π hπ
        (c n) (b (n + 1))
    calc
      c n = R.repr a := ha
      _ = R.repr (F.residueMap (c n)) := by rw [ha, R.residue_repr]
      _ = R.repr (F.residueMap (b n)) := by rw [hres_eq]
      _ = coeff F R π hπ u n := by
          simp [coeff, hb]
  have next_remainder_eq_of :
      ∀ n : ℕ,
        b n = remainder F R π hπ u n →
          c n = coeff F R π hπ u n →
            b (n + 1) = remainder F R π hπ u (n + 1) := by
    intro n hb hc
    have hmul : π * b (n + 1) =
        π * remainder F R π hπ u (n + 1) := by
      apply add_left_cancel (a := coeff F R π hπ u n)
      calc
        coeff F R π hπ u n + π * b (n + 1)
            = c n + π * b (n + 1) := by rw [hc]
        _ = b n := (hstep n).symm
        _ = remainder F R π hπ u n := hb
        _ = coeff F R π hπ u n +
              π * remainder F R π hπ u (n + 1) :=
            remainder_step F R π hπ u n
    exact mul_left_cancel₀ hπ_ne hmul
  intro n
  induction n with
  | zero =>
      have hb : b 0 = remainder F R π hπ u 0 := by
        simp [remainder, hb0]
      exact ⟨hb, coeff_eq_of_remainder_eq 0 hb⟩
  | succ n ih =>
      have hb_succ : b (n + 1) = remainder F R π hπ u (n + 1) :=
        next_remainder_eq_of n ih.1 ih.2
      exact ⟨hb_succ, coeff_eq_of_remainder_eq (n + 1) hb_succ⟩

theorem exists_laurent_unit
    (π : F.valuationSubring) (hπ : F.valuation.IsUniformizer (π : K))
    {x : K} (hx : x ≠ 0) :
    ∃ m : ℤ, ∃ u : F.valuationSubring,
      IsUnit u ∧ x = (π : K) ^ m * (u : K) := by
  classical
  rcases F.valuation.valuationSubring.mem_or_inv_mem x with hxmem | hxinvmem
  · let r : F.valuationSubring := ⟨x, hxmem⟩
    have hr : r ≠ 0 := by
      intro hr0
      exact hx (by simpa [r] using congrArg (fun y : F.valuationSubring => (y : K)) hr0)
    rcases Valuation.exists_pow_Uniformizer (v := F.valuation) hr
        (Valuation.Uniformizer.mk π hπ) with ⟨n, u, hu⟩
    let u0 : F.valuationSubring := u.val
    have hu0 : IsUnit u0 := by
      simp [u0]
    have hcoe_pow :
        ((π ^ n : F.valuationSubring) : K) = (π : K) ^ n := by
      exact map_pow F.valuation.integer.subtype π n
    refine ⟨(n : ℤ), u0, hu0, ?_⟩
    calc
      x = ((π ^ n : F.valuationSubring) : K) * (u0 : K) := by
        change x = ((π ^ n : F.valuationSubring) : K) * (u0 : K) at hu
        exact hu
      _ = (π : K) ^ (n : ℤ) * (u0 : K) := by
        rw [hcoe_pow, zpow_natCast]
  · let r : F.valuationSubring := ⟨x⁻¹, hxinvmem⟩
    have hr : r ≠ 0 := by
      intro hr0
      have hxinv0 : x⁻¹ = 0 := by
        simpa [r] using congrArg (fun y : F.valuationSubring => (y : K)) hr0
      exact inv_ne_zero hx hxinv0
    rcases Valuation.exists_pow_Uniformizer (v := F.valuation) hr
        (Valuation.Uniformizer.mk π hπ) with ⟨n, u, hu⟩
    let u0 : F.valuationSubring := (u⁻¹).val
    have hu0 : IsUnit u0 := by
      simp [u0]
    have hcoe_pow :
        ((π ^ n : F.valuationSubring) : K) = (π : K) ^ n := by
      exact map_pow F.valuation.integer.subtype π n
    have huK : x⁻¹ = (π : K) ^ n * ((u.val : F.valuationSubring) : K) := by
      calc
        x⁻¹ = ((π ^ n : F.valuationSubring) : K) *
            ((u.val : F.valuationSubring) : K) := by
          change x⁻¹ = ((π ^ n : F.valuationSubring) : K) *
            ((u.val : F.valuationSubring) : K) at hu
          exact hu
        _ = (π : K) ^ n * ((u.val : F.valuationSubring) : K) := by
          rw [hcoe_pow]
    have huinv : (((u.val : F.valuationSubring) : K))⁻¹ = (u0 : K) := by
      have hmulO :
          (u.val : F.valuationSubring) * ((u⁻¹).val : F.valuationSubring) = 1 :=
        Units.mul_inv u
      have hmulK : ((u.val : F.valuationSubring) : K) * (u0 : K) = 1 := by
        change
          (((u.val : F.valuationSubring) * ((u⁻¹).val : F.valuationSubring) :
              F.valuationSubring) : K) = (1 : K)
        rw [hmulO]
        rfl
      exact inv_eq_of_mul_eq_one_right hmulK
    refine ⟨-((n : ℤ)), u0, hu0, ?_⟩
    calc
      x = (x⁻¹)⁻¹ := by rw [inv_inv]
      _ = ((π : K) ^ n * ((u.val : F.valuationSubring) : K))⁻¹ := by rw [huK]
      _ = (((u.val : F.valuationSubring) : K))⁻¹ * ((π : K) ^ n)⁻¹ := by
        rw [mul_inv_rev]
      _ = ((π : K) ^ n)⁻¹ * (((u.val : F.valuationSubring) : K))⁻¹ := by
        rw [mul_comm]
      _ = (π : K) ^ (-((n : ℤ))) * (u0 : K) := by
        rw [huinv]
        rw [zpow_neg, zpow_natCast]

theorem laurent_exponent_unique
    (π : F.valuationSubring) (hπ : F.valuation.IsUniformizer (π : K))
    {m n : ℤ} {u w : F.valuationSubring}
    (hu : IsUnit u) (hw : IsUnit w)
    (h : (π : K) ^ m * (u : K) = (π : K) ^ n * (w : K)) :
    m = n := by
  have huval : F.valuation (u : K) = 1 := by
    change F.valuation ((algebraMap F.valuationSubring K) u) = 1
    exact
      (Valuation.Integers.isUnit_iff_valuation_eq_one
        (Valuation.integer.integers F.valuation) (x := u)).mp hu
  have hwval : F.valuation (w : K) = 1 := by
    change F.valuation ((algebraMap F.valuationSubring K) w) = 1
    exact
      (Valuation.Integers.isUnit_iff_valuation_eq_one
        (Valuation.integer.integers F.valuation) (x := w)).mp hw
  have hval :
      F.valuation ((π : K) ^ m * (u : K)) =
        F.valuation ((π : K) ^ n * (w : K)) :=
    congrArg F.valuation h
  rw [map_mul, map_mul, map_zpow₀, map_zpow₀, huval, hwval, mul_one, mul_one] at hval
  exact zpow_right_injective₀ hπ.val_pos (ne_of_lt hπ.val_lt_one) hval

theorem laurent_unit_unique
    (π : F.valuationSubring) (hπ : F.valuation.IsUniformizer (π : K))
    {m n : ℤ} {u w : F.valuationSubring}
    (hu : IsUnit u) (hw : IsUnit w)
    (h : (π : K) ^ m * (u : K) = (π : K) ^ n * (w : K)) :
    m = n ∧ u = w := by
  have hm : m = n := laurent_exponent_unique F π hπ hu hw h
  subst n
  have hπ_ne : (π : K) ≠ 0 := hπ.ne_zero
  have hpow_ne : (π : K) ^ m ≠ 0 := zpow_ne_zero m hπ_ne
  have hu_eq : (u : K) = (w : K) := mul_left_cancel₀ hpow_ne h
  exact ⟨rfl, Subtype.ext hu_eq⟩

noncomputable def partialSum
    (R : residueRepresentativeSystem F)
    (π : F.valuationSubring) (hπ : F.valuation.IsUniformizer (π : K))
    (u : F.valuationSubring) :
    ℕ → F.valuationSubring
  | 0 => 0
  | n + 1 =>
      partialSum R π hπ u n +
        coeff F R π hπ u n * π ^ n

theorem partialSum_add_remainder
    (R : residueRepresentativeSystem F)
    (π : F.valuationSubring) (hπ : F.valuation.IsUniformizer (π : K))
    (u : F.valuationSubring) (n : ℕ) :
    u =
      partialSum F R π hπ u n +
        π ^ n * remainder F R π hπ u n := by
  induction n with
  | zero =>
      simp [partialSum, remainder]
  | succ n ih =>
      calc
        u =
            partialSum F R π hπ u n +
              π ^ n * remainder F R π hπ u n := ih
        _ =
            partialSum F R π hπ u n +
              π ^ n *
                (coeff F R π hπ u n +
                  π * remainder F R π hπ u (n + 1)) := by
          rw [remainder_step F R π hπ u n]
        _ =
            partialSum F R π hπ u (n + 1) +
              π ^ (n + 1) * remainder F R π hπ u (n + 1) := by
          change
            partialSum F R π hπ u n +
                π ^ n *
                  (coeff F R π hπ u n +
                    π * remainder F R π hπ u (n + 1)) =
              (partialSum F R π hπ u n +
                  coeff F R π hπ u n * π ^ n) +
                π ^ (n + 1) * remainder F R π hπ u (n + 1)
          rw [pow_succ]
          ring

theorem partialSum_congr
    (R : residueRepresentativeSystem F)
    (π : F.valuationSubring) (hπ : F.valuation.IsUniformizer (π : K))
    (u : F.valuationSubring) (n : ℕ) :
    u - partialSum F R π hπ u n ∈ F.maximalIdeal ^ n := by
  let ps := partialSum F R π hπ u n
  let rem := remainder F R π hπ u n
  have hsum :
      u = ps + π ^ n * rem := by
    simpa [ps, rem] using
      partialSum_add_remainder F R π hπ u n
  have hdiff :
      u - ps = π ^ n * rem := by
    nth_rewrite 1 [hsum]
    ring
  have hpow :
      π ^ n * rem ∈
        Ideal.span ({π ^ n} : Set F.valuationSubring) := by
    rw [Ideal.mem_span_singleton]
    exact ⟨rem, by rw [mul_comm]⟩
  have hspan_eq := F.maximalIdeal_pow_eq_span_uniformizer_pow hπ n
  simpa [ps, rem, hdiff, hspan_eq] using hpow

def PartialSumsConvergeAdically
    (R : residueRepresentativeSystem F)
    (π : F.valuationSubring) (hπ : F.valuation.IsUniformizer (π : K))
    (u : F.valuationSubring) : Prop :=
  Filter.Tendsto
    (fun n =>
      WithTopology.toTopology F.maximalIdeal.adicTopology
        (partialSum F R π hπ u n))
    Filter.atTop
    (nhds
      (WithTopology.toTopology F.maximalIdeal.adicTopology u))

theorem partialSum_tendsto_adic
    (R : residueRepresentativeSystem F)
    (π : F.valuationSubring) (hπ : F.valuation.IsUniformizer (π : K))
    (u : F.valuationSubring) :
    PartialSumsConvergeAdically F R π hπ u := by
  classical
  unfold PartialSumsConvergeAdically
  apply WithTopology.tendsto_nhds_iff.mpr
  let : TopologicalSpace F.valuationSubring := F.maximalIdeal.adicTopology
  rw [Filter.tendsto_def]
  intro s hs
  rw [Filter.mem_atTop_sets]
  rcases (Ideal.hasBasis_nhds_adic F.maximalIdeal u).mem_iff.mp hs with
    ⟨m, _hm, hms⟩
  refine ⟨m, ?_⟩
  intro n hn
  apply hms
  let ps := partialSum F R π hπ u n
  refine ⟨ps - u, ?_, ?_⟩
  · have hcongr : u - ps ∈ F.maximalIdeal ^ n := by
      simpa [ps] using partialSum_congr F R π hπ u n
    have hneg : ps - u ∈ F.maximalIdeal ^ n := by
      simpa [ps, sub_eq_add_neg] using
        (F.maximalIdeal ^ n).neg_mem hcongr
    exact Ideal.pow_le_pow_right hn hneg
  · simp [ps, sub_eq_add_neg]

theorem residue_coeff
    (R : residueRepresentativeSystem F)
    (π : F.valuationSubring) (hπ : F.valuation.IsUniformizer (π : K))
    (u : F.valuationSubring) (n : ℕ) :
      F.residueMap (coeff F R π hπ u n) =
      F.residueMap (remainder F R π hπ u n) := by
  simp [coeff, R.residue_repr]

theorem coeff_zero_ne_zero_of_isUnit
    (R : residueRepresentativeSystem F)
    (π : F.valuationSubring) (hπ : F.valuation.IsUniformizer (π : K))
    {u : F.valuationSubring} (hu : IsUnit u) :
    coeff F R π hπ u 0 ≠ 0 := by
  intro hzero
  have hres_coeff :
      F.residueMap (coeff F R π hπ u 0) = 0 := by
    simp [hzero]
  have hres_u : F.residueMap u = 0 := by
    have hcoeff :=
      residue_coeff F R π hπ u 0
    rw [hres_coeff] at hcoeff
    simpa [remainder] using hcoeff.symm
  have hne : F.residueMap u ≠ 0 :=
    (F.residue_ne_zero_iff_isUnit u).2 hu
  exact hne hres_u

theorem exists_laurent_expansion_data
    (R : residueRepresentativeSystem F)
    (π : F.valuationSubring) (hπ : F.valuation.IsUniformizer (π : K))
    {x : K} (hx : x ≠ 0) :
    ∃ m : ℤ, ∃ u : F.valuationSubring,
      IsUnit u ∧
        x = (π : K) ^ m * (u : K) ∧
        coeff F R π hπ u 0 ≠ 0 ∧
        PartialSumsConvergeAdically F R π hπ u ∧
        ∀ n : ℕ,
          x =
            (π : K) ^ m *
              (((partialSum F R π hπ u n +
                π ^ n * remainder F R π hπ u n) :
                  F.valuationSubring) : K) := by
  rcases exists_laurent_unit F π hπ hx with ⟨m, u, hu, hx_eq⟩
  refine
    ⟨m, u, hu, hx_eq, coeff_zero_ne_zero_of_isUnit F R π hπ hu,
      partialSum_tendsto_adic F R π hπ u, ?_⟩
  intro n
  have hstage : (u : K) =
      (((partialSum F R π hπ u n +
        π ^ n * remainder F R π hπ u n) :
          F.valuationSubring) : K) := by
    simpa using
      congrArg (fun y : F.valuationSubring => (y : K))
        (partialSum_add_remainder F R π hπ u n)
  rw [hx_eq, hstage]

def isLaurentExpansion
    (R : residueRepresentativeSystem F)
    (π : F.valuationSubring) (hπ : F.valuation.IsUniformizer (π : K))
    (x : K) (m : ℤ) (u : F.valuationSubring) : Prop :=
  IsUnit u ∧
    x = (π : K) ^ m * (u : K) ∧
      coeff F R π hπ u 0 ≠ 0 ∧
        PartialSumsConvergeAdically F R π hπ u ∧
        ∀ n : ℕ,
          x =
            (π : K) ^ m *
              (((partialSum F R π hπ u n +
                π ^ n * remainder F R π hπ u n) :
                  F.valuationSubring) : K)

theorem exists_unique_laurent_expansion
    (R : residueRepresentativeSystem F)
    (π : F.valuationSubring) (hπ : F.valuation.IsUniformizer (π : K))
    {x : K} (hx : x ≠ 0) :
    ∃! p : ℤ × F.valuationSubring,
      isLaurentExpansion F R π hπ x p.1 p.2 := by
  rcases exists_laurent_expansion_data F R π hπ hx with
    ⟨m, u, hu, hx_eq, hcoeff0, htendsto, hstage⟩
  refine ⟨(m, u), ?_, ?_⟩
  · exact ⟨hu, hx_eq, hcoeff0, htendsto, hstage⟩
  · intro p hp
    rcases p with ⟨n, w⟩
    rcases hp with ⟨hw, hx_eq_w, _hcoeff0_w, _htendsto_w, _hstage_w⟩
    have hsame :
        (π : K) ^ m * (u : K) = (π : K) ^ n * (w : K) := by
      rw [← hx_eq, ← hx_eq_w]
    rcases laurent_unit_unique F π hπ hu hw hsame with
      ⟨hm, huw⟩
    exact Prod.ext hm.symm huw.symm

end Valuations
end LubinTate

end
end


-- GaloisCohomology.Kummer.Concrete.Cyclotomic.RationalCyclotomicField
section
noncomputable section

namespace KummerTheory

def rationalCyclotomicField :
    IntermediateField ℚ (SeparableClosure ℚ) :=
  IntermediateField.adjoin ℚ
    {ζ : SeparableClosure ℚ |
      ∃ n ∈ (Set.univ : Set ℕ), n ≠ 0 ∧ ζ ^ n = 1}

noncomputable instance rationalCyclotomicField_isCyclotomicExtension :
    IsCyclotomicExtension (Set.univ : Set ℕ) ℚ
      rationalCyclotomicField := by
  exact
    IntermediateField.isCyclotomicExtension_adjoin_of_exists_isPrimitiveRoot
      (Set.univ : Set ℕ) ℚ (SeparableClosure ℚ)
      (fun n _hn hn0 =>
        IsCyclotomicExtension.exists_isPrimitiveRoot
          (S := (Set.univ : Set ℕ))
          (SeparableClosure ℚ) (SeparableClosure ℚ)
          (Set.mem_univ n) hn0)

noncomputable instance rationalCyclotomicField_isAbelianGalois :
    IsAbelianGalois ℚ rationalCyclotomicField :=
  IsCyclotomicExtension.isAbelianGalois
    (Set.univ : Set ℕ) ℚ rationalCyclotomicField

def rationalCyclotomicLevel (n : ℕ+) :
    IntermediateField ℚ rationalCyclotomicField :=
  IntermediateField.adjoin ℚ
    {ζ : rationalCyclotomicField |
      ∃ m ∈ ({(n : ℕ)} : Set ℕ),
        m ≠ 0 ∧ ζ ^ m = 1}

noncomputable instance rationalCyclotomicLevel_isCyclotomicExtension
    (n : ℕ+) :
    IsCyclotomicExtension {(n : ℕ)} ℚ
      (rationalCyclotomicLevel n) := by
  exact
    IntermediateField.isCyclotomicExtension_adjoin_of_exists_isPrimitiveRoot
      {(n : ℕ)} ℚ rationalCyclotomicField
      (fun m _hm _hm0 =>
        IsCyclotomicExtension.exists_isPrimitiveRoot
          (S := (Set.univ : Set ℕ))
          ℚ rationalCyclotomicField
          (Set.mem_univ m) _hm0)

noncomputable instance rationalCyclotomicLevel_isGalois
    (n : ℕ+) :
    IsGalois ℚ (rationalCyclotomicLevel n) :=
  IsCyclotomicExtension.isGalois
    {(n : ℕ)} ℚ (rationalCyclotomicLevel n)

noncomputable instance rationalCyclotomicLevel_numberField
    (n : ℕ+) :
    NumberField (rationalCyclotomicLevel n) :=
  IsCyclotomicExtension.numberField
    {(n : ℕ)} ℚ (rationalCyclotomicLevel n)

theorem rationalCyclotomicLevel_mono
    {m n : ℕ+}
    (h : (m : ℕ) ∣ (n : ℕ)) :
    rationalCyclotomicLevel m ≤
      rationalCyclotomicLevel n :=
  IntermediateField.isCyclotomicExtension_le_of_dvd
    ℚ rationalCyclotomicField (m : ℕ) (n : ℕ)
    (rationalCyclotomicLevel m)
    (rationalCyclotomicLevel n)
    (h₁ := rationalCyclotomicLevel_isCyclotomicExtension m)
    (h₂ := rationalCyclotomicLevel_isCyclotomicExtension n)
    h

theorem iSup_rationalCyclotomicLevel :
    (⨆ n : ℕ+, rationalCyclotomicLevel n) = ⊤ := by
  have htop :
      IntermediateField.adjoin ℚ
          {ζ : rationalCyclotomicField |
            ∃ n : ℕ, n ∈ (Set.univ : Set ℕ) ∧
              n ≠ 0 ∧ ζ ^ n = 1} =
        ⊤ :=
    IntermediateField.adjoin_eq_top_of_algebra ℚ _
      ((IsCyclotomicExtension.iff_adjoin_eq_top
        (Set.univ : Set ℕ) ℚ rationalCyclotomicField).1
          inferInstance).2
  apply le_antisymm le_top
  rw [← htop, IntermediateField.adjoin_le_iff]
  rintro ζ ⟨n, _hn, hn0, hpow⟩
  let npos : ℕ+ := ⟨n, Nat.pos_of_ne_zero hn0⟩
  exact
    (le_iSup
      (fun m : ℕ+ => rationalCyclotomicLevel m) npos)
      (IntermediateField.subset_adjoin ℚ
        {x : rationalCyclotomicField |
          ∃ m ∈ ({(npos : ℕ)} : Set ℕ),
            m ≠ 0 ∧ x ^ m = 1}
        (by
          refine
            ⟨(npos : ℕ), by simp, npos.ne_zero, ?_⟩
          change ζ ^ n = 1
          exact hpow))

end KummerTheory
end
end

