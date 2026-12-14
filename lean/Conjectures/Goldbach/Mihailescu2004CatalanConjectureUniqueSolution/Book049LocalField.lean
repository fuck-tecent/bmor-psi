import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book042AbstractClassFieldTheory
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book044LocalClassFieldTheory
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book045LocalField

-- ValuedFieldTheory.LocalField.Analytic.LogExpSeries.FormalProduct
section
open Filter
open Polynomial
open scoped Topology
open scoped PowerSeries.WithPiTopology
noncomputable section

noncomputable local instance instanceFormalProduct1PropDecidable :
    (a : Prop) → Decidable a := @Classical.propDecidable


universe u

open LocalFieldTheory.DiscreteValuationField

namespace LocalFieldTheory.DiscreteValuationField
namespace MultiplicativeIntegerValuation

variable {K : Type u} [Field K]

theorem formalLogOnePlusProductArgument_choiceCounts_q_range
    {q : ℕ} {e : Fin 2 →₀ ℕ} {l : ℕ →₀ (Fin 2 →₀ ℕ)}
    (hl : l ∈ Finset.finsuppAntidiag (Finset.range q) e)
    (hbasic : ∀ i ∈ Finset.range q,
      formalLogOnePlusProductArgumentBasicFactor (l i)) :
    e (0 : Fin 2) ≤ q ∧ e (1 : Fin 2) ≤ q ∧
      q ≤ e (0 : Fin 2) + e (1 : Fin 2) := by
  exact
    ⟨formalLogOnePlusProductArgument_choiceCounts_left_coord_le_q
        hl hbasic,
      formalLogOnePlusProductArgument_choiceCounts_right_coord_le_q
        hl hbasic,
      formalLogOnePlusProductArgument_choiceCounts_q_le_coord_sum
        hl hbasic⟩

theorem formalLogOnePlusProductArgumentBasicFactorChoices_nonempty_q_range
    {q : ℕ} {e : Fin 2 →₀ ℕ}
    (h :
      (formalLogOnePlusProductArgumentBasicFactorChoices q e).Nonempty) :
    e (0 : Fin 2) ≤ q ∧ e (1 : Fin 2) ≤ q ∧
      q ≤ e (0 : Fin 2) + e (1 : Fin 2) := by
  rcases h with ⟨l, hl⟩
  rw [mem_formalLogOnePlusProductArgumentBasicFactorChoices] at hl
  exact formalLogOnePlusProductArgument_choiceCounts_q_range hl.1 hl.2

theorem formalLogOnePlusProductArgumentBasicFactorChoices_eq_empty_of_q_lt_left_coord
    {q : ℕ} {e : Fin 2 →₀ ℕ}
    (hleft : q < e (0 : Fin 2)) :
    formalLogOnePlusProductArgumentBasicFactorChoices q e = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.2
  intro l hl
  rw [mem_formalLogOnePlusProductArgumentBasicFactorChoices] at hl
  exact
    (not_le_of_gt hleft)
      (formalLogOnePlusProductArgument_choiceCounts_q_range hl.1 hl.2).1

theorem formalLogOnePlusProductArgumentBasicFactorChoices_eq_empty_of_q_lt_right_coord
    {q : ℕ} {e : Fin 2 →₀ ℕ}
    (hright : q < e (1 : Fin 2)) :
    formalLogOnePlusProductArgumentBasicFactorChoices q e = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.2
  intro l hl
  rw [mem_formalLogOnePlusProductArgumentBasicFactorChoices] at hl
  exact
    (not_le_of_gt hright)
      (formalLogOnePlusProductArgument_choiceCounts_q_range hl.1 hl.2).2.1

theorem formalLogOnePlusProductArgumentBasicFactorChoices_eq_empty_of_coord_sum_lt_q
    {q : ℕ} {e : Fin 2 →₀ ℕ}
    (hsum : e (0 : Fin 2) + e (1 : Fin 2) < q) :
    formalLogOnePlusProductArgumentBasicFactorChoices q e = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.2
  intro l hl
  rw [mem_formalLogOnePlusProductArgumentBasicFactorChoices] at hl
  exact
    (not_le_of_gt hsum)
      (formalLogOnePlusProductArgument_choiceCounts_q_range hl.1 hl.2).2.2

theorem formalLogOnePlusProductArgument_pow_term_prod_eq_one_of_factors_basic
    (A : Type*) [CommRing A] {q : ℕ} {l : ℕ →₀ (Fin 2 →₀ ℕ)}
    (hbasic : ∀ i ∈ Finset.range q,
      l i = Finsupp.single (0 : Fin 2) 1 ∨
        l i = Finsupp.single (1 : Fin 2) 1 ∨
          l i =
            Finsupp.single (0 : Fin 2) 1 +
              Finsupp.single (1 : Fin 2) 1) :
    (∏ i ∈ Finset.range q,
      MvPowerSeries.coeff (l i) (formalLogOnePlusProductArgument A)) = 1 := by
  apply Finset.prod_eq_one
  intro i hi
  rcases hbasic i hi with hleft | hrightOrMixed
  · simp [hleft]
  · rcases hrightOrMixed with hright | hmixed
    · simp [hright]
    · simp [hmixed]

theorem formalLogOnePlusProductArgument_pow_term_prod_eq_one_of_basicFactor
    (A : Type*) [CommRing A] {q : ℕ} {l : ℕ →₀ (Fin 2 →₀ ℕ)}
    (hbasic : ∀ i ∈ Finset.range q,
      formalLogOnePlusProductArgumentBasicFactor (l i)) :
    (∏ i ∈ Finset.range q,
      MvPowerSeries.coeff (l i) (formalLogOnePlusProductArgument A)) = 1 :=
  formalLogOnePlusProductArgument_pow_term_prod_eq_one_of_factors_basic
    A (fun i hi => by
      simpa [formalLogOnePlusProductArgumentBasicFactor] using hbasic i hi)

theorem formalLogOnePlusProductArgument_pow_term_prod_eq_one_of_ne_zero
    (A : Type*) [CommRing A] {q : ℕ}
    {l : ℕ →₀ (Fin 2 →₀ ℕ)}
    (hprod :
      (∏ i ∈ Finset.range q,
        MvPowerSeries.coeff (l i) (formalLogOnePlusProductArgument A)) ≠ 0) :
    (∏ i ∈ Finset.range q,
      MvPowerSeries.coeff (l i) (formalLogOnePlusProductArgument A)) = 1 := by
  exact
    formalLogOnePlusProductArgument_pow_term_prod_eq_one_of_factors_basic
      A (fun i hi =>
        formalLogOnePlusProductArgument_pow_term_factor_eq_basic_of_prod_ne_zero
          A hprod hi)

theorem formalLogOnePlusProductArgument_pow_coeff_eq_sum_basicFactor
    (A : Type*) [CommRing A] (q : ℕ) (e : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff e ((formalLogOnePlusProductArgument A) ^ q) =
      ∑ l ∈ Finset.finsuppAntidiag (Finset.range q) e,
        if ∀ i ∈ Finset.range q,
            formalLogOnePlusProductArgumentBasicFactor (l i)
        then (1 : A) else 0 := by
  classical
  rw [MvPowerSeries.coeff_pow]
  apply Finset.sum_congr rfl
  intro l hl
  by_cases hbasic :
      ∀ i ∈ Finset.range q,
        formalLogOnePlusProductArgumentBasicFactor (l i)
  · rw [formalLogOnePlusProductArgument_pow_term_prod_eq_one_of_basicFactor
      A hbasic]
    rw [ite_eq_left hbasic]
  · have hprodZero :
        (∏ i ∈ Finset.range q,
          MvPowerSeries.coeff (l i) (formalLogOnePlusProductArgument A)) = 0 := by
      by_contra hprodNe
      apply hbasic
      intro i hi
      exact
        formalLogOnePlusProductArgument_coeff_ne_zero_eq_basic A (l i) (by
          intro hzero
          exact hprodNe (Finset.prod_eq_zero hi hzero))
    rw [hprodZero]
    rw [ite_eq_right hbasic]

theorem formalLogOnePlusProductArgument_basicFactor_sum_eq_card_choices
    (A : Type*) [CommRing A] (q : ℕ) (e : Fin 2 →₀ ℕ) :
    (∑ l ∈ Finset.finsuppAntidiag (Finset.range q) e,
      if ∀ i ∈ Finset.range q,
          formalLogOnePlusProductArgumentBasicFactor (l i)
      then (1 : A) else 0) =
      ((formalLogOnePlusProductArgumentBasicFactorChoices q e).card : A) := by
  classical
  simp [formalLogOnePlusProductArgumentBasicFactorChoices]

theorem formalLogOnePlusProductArgument_pow_coeff_eq_card_choices
    (A : Type*) [CommRing A] (q : ℕ) (e : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff e ((formalLogOnePlusProductArgument A) ^ q) =
      ((formalLogOnePlusProductArgumentBasicFactorChoices q e).card : A) := by
  rw [formalLogOnePlusProductArgument_pow_coeff_eq_sum_basicFactor,
    formalLogOnePlusProductArgument_basicFactor_sum_eq_card_choices]

theorem formalLogOnePlusProductArgument_pow_coeff_eq_zero_of_coord_sum_lt
    (A : Type*) [CommRing A] (q : ℕ) (e : Fin 2 →₀ ℕ)
    (hsum : e (0 : Fin 2) + e (1 : Fin 2) < q) :
    MvPowerSeries.coeff e ((formalLogOnePlusProductArgument A) ^ q) = 0 := by
  rw [formalLogOnePlusProductArgument_pow_coeff_eq_card_choices,
    formalLogOnePlusProductArgumentBasicFactorChoices_eq_empty_of_coord_sum_lt_q
      hsum]
  simp

theorem formalLogOnePlusProductArgument_pow_coeff_eq_zero_of_left_coord_lt
    (A : Type*) [CommRing A] (q : ℕ) (e : Fin 2 →₀ ℕ)
    (hleft : q < e (0 : Fin 2)) :
    MvPowerSeries.coeff e ((formalLogOnePlusProductArgument A) ^ q) = 0 := by
  classical
  rw [MvPowerSeries.coeff_pow]
  apply Finset.sum_eq_zero
  intro l hl
  rw [Finset.mem_finsuppAntidiag] at hl
  by_cases hprod :
      ∏ i ∈ Finset.range q,
        MvPowerSeries.coeff (l i) (formalLogOnePlusProductArgument A) = 0
  · exact hprod
  · exfalso
    have hfactor :
        ∀ i ∈ Finset.range q,
          MvPowerSeries.coeff (l i)
            (formalLogOnePlusProductArgument A) ≠ 0 := by
      intro i hi hzero
      exact hprod (Finset.prod_eq_zero hi hzero)
    have hcoord :
        (∑ i ∈ Finset.range q, l i (0 : Fin 2)) = e (0 : Fin 2) := by
      simpa [Finsupp.finsetSum_apply] using
        congrArg (fun m : Fin 2 →₀ ℕ => m (0 : Fin 2)) hl.1
    have hsum_le :
        (∑ i ∈ Finset.range q, l i (0 : Fin 2)) ≤
          ∑ _i ∈ Finset.range q, 1 := by
      exact Finset.sum_le_sum fun i hi =>
        formalLogOnePlusProductArgument_coeff_ne_zero_left_coord_le_one
          A (l i) (hfactor i hi)
    have hcoord_le : e (0 : Fin 2) ≤ q := by
      simpa [hcoord] using hsum_le
    exact (not_lt_of_ge hcoord_le) hleft

theorem formalLogOnePlusProductArgument_pow_coeff_eq_zero_of_right_coord_lt
    (A : Type*) [CommRing A] (q : ℕ) (e : Fin 2 →₀ ℕ)
    (hright : q < e (1 : Fin 2)) :
    MvPowerSeries.coeff e ((formalLogOnePlusProductArgument A) ^ q) = 0 := by
  classical
  rw [MvPowerSeries.coeff_pow]
  apply Finset.sum_eq_zero
  intro l hl
  rw [Finset.mem_finsuppAntidiag] at hl
  by_cases hprod :
      ∏ i ∈ Finset.range q,
        MvPowerSeries.coeff (l i) (formalLogOnePlusProductArgument A) = 0
  · exact hprod
  · exfalso
    have hfactor :
        ∀ i ∈ Finset.range q,
          MvPowerSeries.coeff (l i)
            (formalLogOnePlusProductArgument A) ≠ 0 := by
      intro i hi hzero
      exact hprod (Finset.prod_eq_zero hi hzero)
    have hcoord :
        (∑ i ∈ Finset.range q, l i (1 : Fin 2)) = e (1 : Fin 2) := by
      simpa [Finsupp.finsetSum_apply] using
        congrArg (fun m : Fin 2 →₀ ℕ => m (1 : Fin 2)) hl.1
    have hsum_le :
        (∑ i ∈ Finset.range q, l i (1 : Fin 2)) ≤
          ∑ _i ∈ Finset.range q, 1 := by
      exact Finset.sum_le_sum fun i hi =>
        formalLogOnePlusProductArgument_coeff_ne_zero_right_coord_le_one
          A (l i) (hfactor i hi)
    have hcoord_le : e (1 : Fin 2) ≤ q := by
      simpa [hcoord] using hsum_le
    exact (not_lt_of_ge hcoord_le) hright

theorem formalLogOnePlusProductArgument_pow_coeff_eq_zero_of_degree_lt
    (A : Type*) [CommRing A] (q : ℕ) (e : Fin 2 →₀ ℕ)
    (hdegree : Finsupp.degree e < q) :
    MvPowerSeries.coeff e ((formalLogOnePlusProductArgument A) ^ q) = 0 := by
  have hnil :
      MvPowerSeries.constantCoeff (formalLogOnePlusProductArgument A) ^ 1 =
        0 := by
    simp [formalLogOnePlusProductArgument_constantCoeff A]
  exact
    MvPowerSeries.coeff_eq_zero_of_constantCoeff_nilpotent
      (f := formalLogOnePlusProductArgument A) (m := 1) hnil
      (d := e) (n := q) (by
        have hs : Finsupp.degree e + 1 ≤ q :=
          Nat.succ_le_of_lt hdegree
        simpa [Nat.add_comm] using hs)

theorem formalLogOnePlusProductArgument_logSubst_coeff_term_eq_zero_of_degree_lt
    (A : Type*) [CommRing A] [Algebra ℚ A] (q : ℕ) (e : Fin 2 →₀ ℕ)
    (hdegree : Finsupp.degree e < q) :
    PowerSeries.coeff q (PowerSeries.log A) •
        MvPowerSeries.coeff e ((formalLogOnePlusProductArgument A) ^ q) =
      0 := by
  rw [formalLogOnePlusProductArgument_pow_coeff_eq_zero_of_degree_lt
    A q e hdegree]
  simp

theorem formalLogOnePlusProductArgument_logSubst_coeff_term_eq_zero_of_left_coord_lt
    (A : Type*) [CommRing A] [Algebra ℚ A] (q : ℕ) (e : Fin 2 →₀ ℕ)
    (hleft : q < e (0 : Fin 2)) :
    PowerSeries.coeff q (PowerSeries.log A) •
        MvPowerSeries.coeff e ((formalLogOnePlusProductArgument A) ^ q) =
      0 := by
  rw [formalLogOnePlusProductArgument_pow_coeff_eq_zero_of_left_coord_lt
    A q e hleft]
  simp

theorem formalLogOnePlusProductArgument_logSubst_coeff_term_eq_zero_of_right_coord_lt
    (A : Type*) [CommRing A] [Algebra ℚ A] (q : ℕ) (e : Fin 2 →₀ ℕ)
    (hright : q < e (1 : Fin 2)) :
    PowerSeries.coeff q (PowerSeries.log A) •
        MvPowerSeries.coeff e ((formalLogOnePlusProductArgument A) ^ q) =
      0 := by
  rw [formalLogOnePlusProductArgument_pow_coeff_eq_zero_of_right_coord_lt
    A q e hright]
  simp

theorem formalLogOnePlusProductArgument_logSubst_coeff_eq_sum_range_degree_succ
    (A : Type*) [CommRing A] [Algebra ℚ A] (e : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff e
        (PowerSeries.subst (formalLogOnePlusProductArgument A) (PowerSeries.log A)) =
      ∑ q ∈ Finset.range (Finsupp.degree e + 1),
        PowerSeries.coeff q (PowerSeries.log A) •
          MvPowerSeries.coeff e
            ((formalLogOnePlusProductArgument A) ^ q) := by
  rw [PowerSeries.coeff_subst
    (formalLogOnePlusProductArgument_hasSubst A) (PowerSeries.log A) e]
  apply finsum_eq_sum_of_support_subset
  intro q hq
  by_contra hmem
  rw [Finset.mem_coe, Finset.mem_range] at hmem
  have hdegree : Finsupp.degree e < q := Nat.lt_of_succ_le
    (Nat.le_of_not_gt hmem)
  exact hq
    (formalLogOnePlusProductArgument_logSubst_coeff_term_eq_zero_of_degree_lt
      A q e hdegree)

theorem formalLogOnePlusProductArgument_logSubst_coeff_eq_sum_range_degree_succ_filter_coord_le
    (A : Type*) [CommRing A] [Algebra ℚ A] (e : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff e
        (PowerSeries.subst (formalLogOnePlusProductArgument A) (PowerSeries.log A)) =
      ∑ q ∈
        (Finset.range (Finsupp.degree e + 1)).filter
          (fun q : ℕ => e (0 : Fin 2) ≤ q ∧ e (1 : Fin 2) ≤ q),
        PowerSeries.coeff q (PowerSeries.log A) •
          MvPowerSeries.coeff e
            ((formalLogOnePlusProductArgument A) ^ q) := by
  rw [formalLogOnePlusProductArgument_logSubst_coeff_eq_sum_range_degree_succ]
  exact
    (Finset.sum_subset (Finset.filter_subset _ _) (fun q hq hnot => by
      by_cases hleft : e (0 : Fin 2) ≤ q
      · by_cases hright : e (1 : Fin 2) ≤ q
        · exfalso
          exact hnot (by simpa [hleft, hright] using hq)
        · exact
            formalLogOnePlusProductArgument_logSubst_coeff_term_eq_zero_of_right_coord_lt
              A q e (Nat.lt_of_not_ge hright)
      · exact
          formalLogOnePlusProductArgument_logSubst_coeff_term_eq_zero_of_left_coord_lt
            A q e (Nat.lt_of_not_ge hleft))).symm

theorem formalLogOnePlusProductArgument_sub_leftVariable_dvd_rightVariable
    (A : Type*) [CommRing A] :
    (MvPowerSeries.X (1 : Fin 2) : MvPowerSeries (Fin 2) A) ∣
      formalLogOnePlusProductArgument A -
        MvPowerSeries.X (0 : Fin 2) := by
  let X0 : MvPowerSeries (Fin 2) A := MvPowerSeries.X (0 : Fin 2)
  let X1 : MvPowerSeries (Fin 2) A := MvPowerSeries.X (1 : Fin 2)
  refine ⟨1 + X0, ?_⟩
  change formalLogOnePlusProductArgument A - X0 = X1 * (1 + X0)
  simp [formalLogOnePlusProductArgument]
  ring

theorem formalLogOnePlusProductArgument_sub_rightVariable_dvd_leftVariable
    (A : Type*) [CommRing A] :
    (MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) A) ∣
      formalLogOnePlusProductArgument A -
        MvPowerSeries.X (1 : Fin 2) := by
  let X0 : MvPowerSeries (Fin 2) A := MvPowerSeries.X (0 : Fin 2)
  let X1 : MvPowerSeries (Fin 2) A := MvPowerSeries.X (1 : Fin 2)
  refine ⟨1 + X1, ?_⟩
  change formalLogOnePlusProductArgument A - X1 = X0 * (1 + X1)
  simp [formalLogOnePlusProductArgument]
  ring

theorem formalLogOnePlusProductArgument_pow_sub_leftVariable_pow_dvd_rightVariable
    (A : Type*) [CommRing A] (d : ℕ) :
    (MvPowerSeries.X (1 : Fin 2) : MvPowerSeries (Fin 2) A) ∣
      (formalLogOnePlusProductArgument A) ^ d -
        (MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) A) ^ d := by
  exact
    (formalLogOnePlusProductArgument_sub_leftVariable_dvd_rightVariable A).trans
      (sub_dvd_pow_sub_pow
        (formalLogOnePlusProductArgument A)
        (MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) A) d)

theorem formalLogOnePlusProductArgument_pow_sub_rightVariable_pow_dvd_leftVariable
    (A : Type*) [CommRing A] (d : ℕ) :
    (MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) A) ∣
      (formalLogOnePlusProductArgument A) ^ d -
        (MvPowerSeries.X (1 : Fin 2) : MvPowerSeries (Fin 2) A) ^ d := by
  exact
    (formalLogOnePlusProductArgument_sub_rightVariable_dvd_leftVariable A).trans
      (sub_dvd_pow_sub_pow
        (formalLogOnePlusProductArgument A)
        (MvPowerSeries.X (1 : Fin 2) : MvPowerSeries (Fin 2) A) d)

theorem formalLogOnePlusProductArgument_pow_coeff_single_left
    (A : Type*) [CommRing A] (d n : ℕ) :
    MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) n)
        ((formalLogOnePlusProductArgument A) ^ d) =
      MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) n)
        ((MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) A) ^ d) := by
  have hdiv :=
    formalLogOnePlusProductArgument_pow_sub_leftVariable_pow_dvd_rightVariable
      A d
  have hcoeffSub :
      MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) n)
        ((formalLogOnePlusProductArgument A) ^ d -
          (MvPowerSeries.X (0 : Fin 2) :
            MvPowerSeries (Fin 2) A) ^ d) = 0 := by
    have hvanish :=
      (MvPowerSeries.X_pow_dvd_iff
        (s := (1 : Fin 2)) (n := 1)
        (φ := (formalLogOnePlusProductArgument A) ^ d -
          (MvPowerSeries.X (0 : Fin 2) :
            MvPowerSeries (Fin 2) A) ^ d)).1
        (by simpa using hdiv)
    exact hvanish (Finsupp.single (0 : Fin 2) n) (by
      have h10 : (1 : Fin 2) ≠ (0 : Fin 2) := by decide
      simp [Finsupp.single_eq_of_ne h10])
  rw [map_sub] at hcoeffSub
  exact sub_eq_zero.mp hcoeffSub

theorem formalLogOnePlusProductArgument_pow_coeff_single_right
    (A : Type*) [CommRing A] (d n : ℕ) :
    MvPowerSeries.coeff (Finsupp.single (1 : Fin 2) n)
        ((formalLogOnePlusProductArgument A) ^ d) =
      MvPowerSeries.coeff (Finsupp.single (1 : Fin 2) n)
        ((MvPowerSeries.X (1 : Fin 2) : MvPowerSeries (Fin 2) A) ^ d) := by
  have hdiv :=
    formalLogOnePlusProductArgument_pow_sub_rightVariable_pow_dvd_leftVariable
      A d
  have hcoeffSub :
      MvPowerSeries.coeff (Finsupp.single (1 : Fin 2) n)
        ((formalLogOnePlusProductArgument A) ^ d -
          (MvPowerSeries.X (1 : Fin 2) :
            MvPowerSeries (Fin 2) A) ^ d) = 0 := by
    have hvanish :=
      (MvPowerSeries.X_pow_dvd_iff
        (s := (0 : Fin 2)) (n := 1)
        (φ := (formalLogOnePlusProductArgument A) ^ d -
          (MvPowerSeries.X (1 : Fin 2) :
            MvPowerSeries (Fin 2) A) ^ d)).1
        (by simpa using hdiv)
    exact hvanish (Finsupp.single (1 : Fin 2) n) (by
      have h01 : (0 : Fin 2) ≠ (1 : Fin 2) := by decide
      simp [Finsupp.single_eq_of_ne h01])
  rw [map_sub] at hcoeffSub
  exact sub_eq_zero.mp hcoeffSub

theorem formalLogOnePlusLeftVariable_pow_coeff
    (A : Type*) [CommRing A] (e : Fin 2 →₀ ℕ) (d : ℕ) :
    MvPowerSeries.coeff e
        ((MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) A) ^ d) =
      if e = Finsupp.single (0 : Fin 2) d then 1 else 0 := by
  simpa using
    MvPowerSeries.coeff_X_pow (R := A) e (0 : Fin 2) d

theorem formalLogOnePlusRightVariable_pow_coeff
    (A : Type*) [CommRing A] (e : Fin 2 →₀ ℕ) (d : ℕ) :
    MvPowerSeries.coeff e
        ((MvPowerSeries.X (1 : Fin 2) : MvPowerSeries (Fin 2) A) ^ d) =
      if e = Finsupp.single (1 : Fin 2) d then 1 else 0 := by
  simpa using
    MvPowerSeries.coeff_X_pow (R := A) e (1 : Fin 2) d

theorem formalLogOnePlusProductArgument_logSubst_coeff_single_left
    (A : Type*) [CommRing A] [Algebra ℚ A] (n : ℕ) :
    MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) n)
        (PowerSeries.subst (formalLogOnePlusProductArgument A) (PowerSeries.log A)) =
      PowerSeries.coeff n (PowerSeries.log A) := by
  rw [PowerSeries.coeff_subst
    (formalLogOnePlusProductArgument_hasSubst A) (PowerSeries.log A)
    (Finsupp.single (0 : Fin 2) n)]
  rw [finsum_eq_single _ n]
  · rw [formalLogOnePlusProductArgument_pow_coeff_single_left]
    simp [formalLogOnePlusLeftVariable_pow_coeff]
  · intro d hd
    rw [formalLogOnePlusProductArgument_pow_coeff_single_left]
    rw [formalLogOnePlusLeftVariable_pow_coeff]
    have hsingle :
        Finsupp.single (0 : Fin 2) n ≠ Finsupp.single (0 : Fin 2) d := by
      intro h
      apply hd
      have hcoord := congrArg (fun e : Fin 2 →₀ ℕ => e (0 : Fin 2)) h
      simpa using hcoord.symm
    simp [hsingle]

theorem formalLogOnePlusProductArgument_logSubst_coeff_single_right
    (A : Type*) [CommRing A] [Algebra ℚ A] (n : ℕ) :
    MvPowerSeries.coeff (Finsupp.single (1 : Fin 2) n)
        (PowerSeries.subst (formalLogOnePlusProductArgument A) (PowerSeries.log A)) =
      PowerSeries.coeff n (PowerSeries.log A) := by
  rw [PowerSeries.coeff_subst
    (formalLogOnePlusProductArgument_hasSubst A) (PowerSeries.log A)
    (Finsupp.single (1 : Fin 2) n)]
  rw [finsum_eq_single _ n]
  · rw [formalLogOnePlusProductArgument_pow_coeff_single_right]
    simp [formalLogOnePlusRightVariable_pow_coeff]
  · intro d hd
    rw [formalLogOnePlusProductArgument_pow_coeff_single_right]
    rw [formalLogOnePlusRightVariable_pow_coeff]
    have hsingle :
        Finsupp.single (1 : Fin 2) n ≠ Finsupp.single (1 : Fin 2) d := by
      intro h
      apply hd
      have hcoord := congrArg (fun e : Fin 2 →₀ ℕ => e (1 : Fin 2)) h
      simpa using hcoord.symm
    simp [hsingle]

noncomputable def formalLogOnePlusLeftVariableLogSubst
    (A : Type*) [CommRing A] [Algebra ℚ A] : MvPowerSeries (Fin 2) A :=
  PowerSeries.subst
    (MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) A)
    (PowerSeries.log A)

noncomputable def formalLogOnePlusRightVariableLogSubst
    (A : Type*) [CommRing A] [Algebra ℚ A] : MvPowerSeries (Fin 2) A :=
  PowerSeries.subst
    (MvPowerSeries.X (1 : Fin 2) : MvPowerSeries (Fin 2) A)
    (PowerSeries.log A)

noncomputable def formalLogOnePlusProductRightSide
    (A : Type*) [CommRing A] [Algebra ℚ A] : MvPowerSeries (Fin 2) A :=
  formalLogOnePlusLeftVariableLogSubst A +
    formalLogOnePlusRightVariableLogSubst A

theorem formalLogOnePlusLeftVariableLogSubst_coeff_single
    (A : Type*) [CommRing A] [Algebra ℚ A] (n : ℕ) :
    MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) n)
        (formalLogOnePlusLeftVariableLogSubst A) =
      PowerSeries.coeff n (PowerSeries.log A) := by
  simp [formalLogOnePlusLeftVariableLogSubst, PowerSeries.coeff_subst_single]

theorem formalLogOnePlusRightVariableLogSubst_coeff_single
    (A : Type*) [CommRing A] [Algebra ℚ A] (n : ℕ) :
    MvPowerSeries.coeff (Finsupp.single (1 : Fin 2) n)
        (formalLogOnePlusRightVariableLogSubst A) =
      PowerSeries.coeff n (PowerSeries.log A) := by
  simp [formalLogOnePlusRightVariableLogSubst, PowerSeries.coeff_subst_single]

theorem formalLogOnePlusLeftVariableLogSubst_coeff_of_ne_axis
    (A : Type*) [CommRing A] [Algebra ℚ A] (e : Fin 2 →₀ ℕ)
    (he : ∀ d : ℕ, e ≠ Finsupp.single (0 : Fin 2) d) :
    MvPowerSeries.coeff e (formalLogOnePlusLeftVariableLogSubst A) = 0 := by
  simp [formalLogOnePlusLeftVariableLogSubst, PowerSeries.coeff_subst_single, he]

theorem formalLogOnePlusRightVariableLogSubst_coeff_of_ne_axis
    (A : Type*) [CommRing A] [Algebra ℚ A] (e : Fin 2 →₀ ℕ)
    (he : ∀ d : ℕ, e ≠ Finsupp.single (1 : Fin 2) d) :
    MvPowerSeries.coeff e (formalLogOnePlusRightVariableLogSubst A) = 0 := by
  simp [formalLogOnePlusRightVariableLogSubst, PowerSeries.coeff_subst_single, he]

theorem formalLogOnePlusProductRightSide_coeff
    (A : Type*) [CommRing A] [Algebra ℚ A] (e : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff e (formalLogOnePlusProductRightSide A) =
      MvPowerSeries.coeff e (formalLogOnePlusLeftVariableLogSubst A) +
        MvPowerSeries.coeff e (formalLogOnePlusRightVariableLogSubst A) := by
  simp [formalLogOnePlusProductRightSide]

theorem formalLogOnePlusProductArgument_logSubst_constantCoeff
    (A : Type*) [CommRing A] [Algebra ℚ A] :
    MvPowerSeries.constantCoeff
        (PowerSeries.subst (formalLogOnePlusProductArgument A) (PowerSeries.log A)) = 0 :=
  PowerSeries.constantCoeff_subst_eq_zero
    (formalLogOnePlusProductArgument_constantCoeff A)
    (PowerSeries.log A) PowerSeries.constantCoeff_log

theorem formalLogOnePlusProductRightSide_coeff_single_left
    (A : Type*) [CommRing A] [Algebra ℚ A] (n : ℕ) :
    MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) n)
        (formalLogOnePlusProductRightSide A) =
      PowerSeries.coeff n (PowerSeries.log A) := by
  rw [formalLogOnePlusProductRightSide_coeff,
    formalLogOnePlusLeftVariableLogSubst_coeff_single]
  have hright :
      MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) n)
          (formalLogOnePlusRightVariableLogSubst A) = 0 := by
    by_cases hn : n = 0
    · subst n
      simpa [Finsupp.single_zero] using
        formalLogOnePlusRightVariableLogSubst_coeff_single A 0
    · exact
        formalLogOnePlusRightVariableLogSubst_coeff_of_ne_axis A
          (Finsupp.single (0 : Fin 2) n)
          (fun d h => by
            apply hn
            have hcoord :=
              congrArg (fun e : Fin 2 →₀ ℕ => e (0 : Fin 2)) h
            simpa using hcoord)
  simp [hright]

theorem formalLogOnePlusProductRightSide_coeff_single_right
    (A : Type*) [CommRing A] [Algebra ℚ A] (n : ℕ) :
    MvPowerSeries.coeff (Finsupp.single (1 : Fin 2) n)
        (formalLogOnePlusProductRightSide A) =
      PowerSeries.coeff n (PowerSeries.log A) := by
  rw [formalLogOnePlusProductRightSide_coeff,
    formalLogOnePlusRightVariableLogSubst_coeff_single]
  have hleft :
      MvPowerSeries.coeff (Finsupp.single (1 : Fin 2) n)
          (formalLogOnePlusLeftVariableLogSubst A) = 0 := by
    by_cases hn : n = 0
    · subst n
      simpa [Finsupp.single_zero] using
        formalLogOnePlusLeftVariableLogSubst_coeff_single A 0
    · exact
        formalLogOnePlusLeftVariableLogSubst_coeff_of_ne_axis A
          (Finsupp.single (1 : Fin 2) n)
          (fun d h => by
            apply hn
            have hcoord :=
              congrArg (fun e : Fin 2 →₀ ℕ => e (1 : Fin 2)) h
            simpa using hcoord)
  abel_nf
  simp [hleft]

theorem formalLogOnePlusProductRightSide_coeff_of_ne_axes
    (A : Type*) [CommRing A] [Algebra ℚ A] (e : Fin 2 →₀ ℕ)
    (heLeft : ∀ d : ℕ, e ≠ Finsupp.single (0 : Fin 2) d)
    (heRight : ∀ d : ℕ, e ≠ Finsupp.single (1 : Fin 2) d) :
    MvPowerSeries.coeff e (formalLogOnePlusProductRightSide A) = 0 := by
  rw [formalLogOnePlusProductRightSide_coeff]
  simp [formalLogOnePlusLeftVariableLogSubst_coeff_of_ne_axis A e heLeft,
    formalLogOnePlusRightVariableLogSubst_coeff_of_ne_axis A e heRight]

theorem formalLogOnePlusProductFormula_coeff_single_left
    (A : Type*) [CommRing A] [Algebra ℚ A] (n : ℕ) :
    MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) n)
        (PowerSeries.subst (formalLogOnePlusProductArgument A) (PowerSeries.log A)) =
      MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) n)
        (formalLogOnePlusProductRightSide A) := by
  rw [formalLogOnePlusProductArgument_logSubst_coeff_single_left,
    formalLogOnePlusProductRightSide_coeff_single_left]

theorem formalLogOnePlusProductFormula_coeff_single_right
    (A : Type*) [CommRing A] [Algebra ℚ A] (n : ℕ) :
    MvPowerSeries.coeff (Finsupp.single (1 : Fin 2) n)
        (PowerSeries.subst (formalLogOnePlusProductArgument A) (PowerSeries.log A)) =
      MvPowerSeries.coeff (Finsupp.single (1 : Fin 2) n)
        (formalLogOnePlusProductRightSide A) := by
  rw [formalLogOnePlusProductArgument_logSubst_coeff_single_right,
    formalLogOnePlusProductRightSide_coeff_single_right]

theorem finsupp_fin_two_eq_single_left_of_right_eq_zero
    (e : Fin 2 →₀ ℕ) (he : e (1 : Fin 2) = 0) :
    e = Finsupp.single (0 : Fin 2) (e (0 : Fin 2)) := by
  ext i
  fin_cases i <;> simp [he]

theorem finsupp_fin_two_eq_single_right_of_left_eq_zero
    (e : Fin 2 →₀ ℕ) (he : e (0 : Fin 2) = 0) :
    e = Finsupp.single (1 : Fin 2) (e (1 : Fin 2)) := by
  ext i
  fin_cases i <;> simp [he]

theorem finsupp_fin_two_left_pos_of_not_right_axis
    (e : Fin 2 →₀ ℕ)
    (he : ∀ d : ℕ, e ≠ Finsupp.single (1 : Fin 2) d) :
    0 < e (0 : Fin 2) := by
  apply Nat.pos_of_ne_zero
  intro hzero
  exact he (e (1 : Fin 2))
    (finsupp_fin_two_eq_single_right_of_left_eq_zero e hzero)

theorem finsupp_fin_two_right_pos_of_not_left_axis
    (e : Fin 2 →₀ ℕ)
    (he : ∀ d : ℕ, e ≠ Finsupp.single (0 : Fin 2) d) :
    0 < e (1 : Fin 2) := by
  apply Nat.pos_of_ne_zero
  intro hzero
  exact he (e (0 : Fin 2))
    (finsupp_fin_two_eq_single_left_of_right_eq_zero e hzero)

theorem finsupp_fin_two_degree_eq (e : Fin 2 →₀ ℕ) :
    Finsupp.degree e = e (0 : Fin 2) + e (1 : Fin 2) := by
  classical
  have huniv :
      (Finset.univ : Finset (Fin 2)) =
        {0, 1} := by
    ext i
    fin_cases i <;> simp
  rw [Finsupp.degree_eq_sum, huniv]
  simp

theorem finsupp_fin_two_ne_single_left_of_right_pos
    (e : Fin 2 →₀ ℕ) (hpos : 0 < e (1 : Fin 2)) (d : ℕ) :
    e ≠ Finsupp.single (0 : Fin 2) d := by
  intro h
  have hcoord : e (1 : Fin 2) = 0 := by
    simp [h]
  exact (Nat.ne_of_gt hpos) hcoord

theorem finsupp_fin_two_ne_single_right_of_left_pos
    (e : Fin 2 →₀ ℕ) (hpos : 0 < e (0 : Fin 2)) (d : ℕ) :
    e ≠ Finsupp.single (1 : Fin 2) d := by
  intro h
  have hcoord : e (0 : Fin 2) = 0 := by
    simp [h]
  exact (Nat.ne_of_gt hpos) hcoord

theorem formalLogOnePlusProductRightSide_coeff_of_pos_coords
    (A : Type*) [CommRing A] [Algebra ℚ A] (e : Fin 2 →₀ ℕ)
    (hleft : 0 < e (0 : Fin 2)) (hright : 0 < e (1 : Fin 2)) :
    MvPowerSeries.coeff e (formalLogOnePlusProductRightSide A) = 0 :=
  formalLogOnePlusProductRightSide_coeff_of_ne_axes A e
    (finsupp_fin_two_ne_single_left_of_right_pos e hright)
    (finsupp_fin_two_ne_single_right_of_left_pos e hleft)

theorem formalLogOnePlusProductFormula_coeff_of_right_coord_zero
    (A : Type*) [CommRing A] [Algebra ℚ A] (e : Fin 2 →₀ ℕ)
    (he : e (1 : Fin 2) = 0) :
    MvPowerSeries.coeff e
        (PowerSeries.subst (formalLogOnePlusProductArgument A) (PowerSeries.log A)) =
      MvPowerSeries.coeff e (formalLogOnePlusProductRightSide A) := by
  rw [finsupp_fin_two_eq_single_left_of_right_eq_zero e he]
  exact formalLogOnePlusProductFormula_coeff_single_left A (e (0 : Fin 2))

theorem formalLogOnePlusProductFormula_coeff_of_left_coord_zero
    (A : Type*) [CommRing A] [Algebra ℚ A] (e : Fin 2 →₀ ℕ)
    (he : e (0 : Fin 2) = 0) :
    MvPowerSeries.coeff e
        (PowerSeries.subst (formalLogOnePlusProductArgument A) (PowerSeries.log A)) =
      MvPowerSeries.coeff e (formalLogOnePlusProductRightSide A) := by
  rw [finsupp_fin_two_eq_single_right_of_left_eq_zero e he]
  exact formalLogOnePlusProductFormula_coeff_single_right A (e (1 : Fin 2))

noncomputable def formalLogOnePlusProductFormulaDefect
    (A : Type*) [CommRing A] [Algebra ℚ A] : MvPowerSeries (Fin 2) A :=
  PowerSeries.subst (formalLogOnePlusProductArgument A) (PowerSeries.log A) -
      formalLogOnePlusProductRightSide A

theorem formalLogOnePlusProductFormulaDefect_coeff_of_right_coord_zero
    (A : Type*) [CommRing A] [Algebra ℚ A] (e : Fin 2 →₀ ℕ)
    (he : e (1 : Fin 2) = 0) :
    MvPowerSeries.coeff e
        (formalLogOnePlusProductFormulaDefect A) = 0 := by
  simp [formalLogOnePlusProductFormulaDefect,
    formalLogOnePlusProductFormula_coeff_of_right_coord_zero A e he]

theorem formalLogOnePlusProductFormulaDefect_coeff_of_left_coord_zero
    (A : Type*) [CommRing A] [Algebra ℚ A] (e : Fin 2 →₀ ℕ)
    (he : e (0 : Fin 2) = 0) :
    MvPowerSeries.coeff e
        (formalLogOnePlusProductFormulaDefect A) = 0 := by
  simp [formalLogOnePlusProductFormulaDefect,
    formalLogOnePlusProductFormula_coeff_of_left_coord_zero A e he]

theorem formalLogOnePlusProductFormulaDefect_coeff_of_pos_coords_eq_sum_range_degree_succ_filter_coord_le
    (A : Type*) [CommRing A] [Algebra ℚ A] (e : Fin 2 →₀ ℕ)
    (hleft : 0 < e (0 : Fin 2)) (hright : 0 < e (1 : Fin 2)) :
    MvPowerSeries.coeff e
        (formalLogOnePlusProductFormulaDefect A) =
      ∑ q ∈
        (Finset.range (Finsupp.degree e + 1)).filter
          (fun q : ℕ => e (0 : Fin 2) ≤ q ∧ e (1 : Fin 2) ≤ q),
        PowerSeries.coeff q (PowerSeries.log A) •
          MvPowerSeries.coeff e
            ((formalLogOnePlusProductArgument A) ^ q) := by
  simp [formalLogOnePlusProductFormulaDefect,
    formalLogOnePlusProductRightSide_coeff_of_pos_coords A e hleft hright,
    formalLogOnePlusProductArgument_logSubst_coeff_eq_sum_range_degree_succ_filter_coord_le]

theorem formalProductDefect_coeff_pos_eq_filtered_sum
    (A : Type*) [CommRing A] [Algebra ℚ A] (e : Fin 2 →₀ ℕ)
    (hleft : 0 < e (0 : Fin 2)) (hright : 0 < e (1 : Fin 2)) :
    MvPowerSeries.coeff e
        (formalLogOnePlusProductFormulaDefect A) =
      ∑ q ∈
        (Finset.range (e (0 : Fin 2) + e (1 : Fin 2) + 1)).filter
          (fun q : ℕ => e (0 : Fin 2) ≤ q ∧ e (1 : Fin 2) ≤ q),
        PowerSeries.coeff q (PowerSeries.log A) •
          MvPowerSeries.coeff e
            ((formalLogOnePlusProductArgument A) ^ q) := by
  rw [formalLogOnePlusProductFormulaDefect_coeff_of_pos_coords_eq_sum_range_degree_succ_filter_coord_le
    A e hleft hright]
  rw [finsupp_fin_two_degree_eq]

theorem formalLogOnePlusProductFormulaDefect_coeff_of_pos_coords_eq_sum_basicFactor
    (A : Type*) [CommRing A] [Algebra ℚ A] (e : Fin 2 →₀ ℕ)
    (hleft : 0 < e (0 : Fin 2)) (hright : 0 < e (1 : Fin 2)) :
    MvPowerSeries.coeff e
        (formalLogOnePlusProductFormulaDefect A) =
      ∑ q ∈
        (Finset.range (e (0 : Fin 2) + e (1 : Fin 2) + 1)).filter
          (fun q : ℕ => e (0 : Fin 2) ≤ q ∧ e (1 : Fin 2) ≤ q),
        PowerSeries.coeff q (PowerSeries.log A) •
          (∑ l ∈ Finset.finsuppAntidiag (Finset.range q) e,
            if ∀ i ∈ Finset.range q,
                formalLogOnePlusProductArgumentBasicFactor (l i)
            then (1 : A) else 0) := by
  rw [formalProductDefect_coeff_pos_eq_filtered_sum
    A e hleft hright]
  apply Finset.sum_congr rfl
  intro q _hq
  rw [formalLogOnePlusProductArgument_pow_coeff_eq_sum_basicFactor]

theorem formalLogOnePlusProductFormulaDefect_coeff_of_pos_coords_eq_sum_card_choices
    (A : Type*) [CommRing A] [Algebra ℚ A] (e : Fin 2 →₀ ℕ)
    (hleft : 0 < e (0 : Fin 2)) (hright : 0 < e (1 : Fin 2)) :
    MvPowerSeries.coeff e
        (formalLogOnePlusProductFormulaDefect A) =
      ∑ q ∈
        (Finset.range (e (0 : Fin 2) + e (1 : Fin 2) + 1)).filter
          (fun q : ℕ => e (0 : Fin 2) ≤ q ∧ e (1 : Fin 2) ≤ q),
        PowerSeries.coeff q (PowerSeries.log A) •
          ((formalLogOnePlusProductArgumentBasicFactorChoices q e).card : A) := by
  rw [formalLogOnePlusProductFormulaDefect_coeff_of_pos_coords_eq_sum_basicFactor
    A e hleft hright]
  apply Finset.sum_congr rfl
  intro q _hq
  rw [formalLogOnePlusProductArgument_basicFactor_sum_eq_card_choices]

theorem sum_range_add_filter_coord_le_reindex
    {R : Type*} [AddCommMonoid R] (a b : ℕ) (F : ℕ → R) :
    (∑ q ∈ (Finset.range (a + b + 1)).filter (fun q => a ≤ q ∧ b ≤ q),
      F q) =
      ∑ m ∈ (Finset.range (a + 1)).filter (fun m => m ≤ b),
        F (a + b - m) := by
  refine Finset.sum_bij'
    (fun q _ => a + b - q)
    (fun m _ => a + b - m)
    ?_ ?_ ?_ ?_ ?_
  · intro q hq
    rw [Finset.mem_filter] at hq ⊢
    constructor
    · rw [Finset.mem_range]
      omega
    · omega
  · intro m hm
    rw [Finset.mem_filter] at hm ⊢
    have hmle_a : m ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm.1)
    have hmle_b : m ≤ b := hm.2
    have hleftRewrite : a + b - m = a + (b - m) := by
      exact Nat.add_sub_assoc hmle_b a
    have hrightRewrite : a + b - m = b + (a - m) := by
      rw [Nat.add_comm a b]
      exact Nat.add_sub_assoc hmle_a b
    constructor
    · rw [Finset.mem_range]
      omega
    · constructor
      · rw [hleftRewrite]
        omega
      · rw [hrightRewrite]
        omega
  · intro q hq
    rw [Finset.mem_filter] at hq
    have hqle : q ≤ a + b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq.1)
    exact Nat.sub_sub_self hqle
  · intro m hm
    rw [Finset.mem_filter] at hm
    have hmle_a : m ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm.1)
    have hmle : m ≤ a + b := by omega
    exact Nat.sub_sub_self hmle
  · intro q hq
    rw [Finset.mem_filter] at hq
    have hqle : q ≤ a + b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq.1)
    simp [Nat.sub_sub_self hqle]

theorem formalLogOnePlusProduct_alternating_sum_choose_eq_zero
    (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    (∑ m ∈ Finset.range (a + 1),
      ((-1 : ℚ) ^ m) * (Nat.choose a m : ℚ) *
        (Nat.choose (a + b - 1 - m) (a - 1) : ℚ)) = 0 := by
  let P : ℚ[X] := X + 1
  have hcoeff :
      (∑ m ∈ Finset.range (a + 1),
        ((-1 : ℚ) ^ m) * (Nat.choose a m : ℚ) *
          (Nat.choose (a + b - 1 - m) (a - 1) : ℚ)) =
        AddMonoidAlgebra.coeff
          (∑ m ∈ Finset.range (a + 1),
            C (((-1 : ℚ) ^ m) * (Nat.choose a m : ℚ)) *
              P ^ (a + b - 1 - m)) (a - 1) := by
    have hsumcoeff :
        AddMonoidAlgebra.coeff
          (∑ m ∈ Finset.range (a + 1),
            C (((-1 : ℚ) ^ m) * (Nat.choose a m : ℚ)) *
              P ^ (a + b - 1 - m)) (a - 1) =
          ∑ m ∈ Finset.range (a + 1),
            AddMonoidAlgebra.coeff
              (C (((-1 : ℚ) ^ m) * (Nat.choose a m : ℚ)) *
                P ^ (a + b - 1 - m)) (a - 1) := by
      simp
    rw [hsumcoeff]
    apply Finset.sum_congr rfl
    intro m hm
    rw [Polynomial.coeff_C_mul]
    have hpowcoeff :
        AddMonoidAlgebra.coeff (P ^ (a + b - 1 - m)) (a - 1) =
          (Nat.choose (a + b - 1 - m) (a - 1) : ℚ) := by
      dsimp [P]
      rw [Polynomial.coeff_X_add_one_pow]
    rw [hpowcoeff]
  rw [hcoeff]
  have hpoly :
      (∑ m ∈ Finset.range (a + 1),
        C (((-1 : ℚ) ^ m) * (Nat.choose a m : ℚ)) *
          P ^ (a + b - 1 - m)) =
        X ^ a * P ^ (b - 1) := by
    calc
      (∑ m ∈ Finset.range (a + 1),
        C (((-1 : ℚ) ^ m) * (Nat.choose a m : ℚ)) *
          P ^ (a + b - 1 - m))
          =
        ∑ k ∈ Finset.range (a + 1),
          C (((-1 : ℚ) ^ (a - k)) * (Nat.choose a (a - k) : ℚ)) *
            P ^ (a + b - 1 - (a - k)) := by
            simpa using
              (Finset.sum_range_reflect
                (fun m =>
                  C (((-1 : ℚ) ^ m) * (Nat.choose a m : ℚ)) *
                    P ^ (a + b - 1 - m)) (a + 1)).symm
      _ =
        ∑ k ∈ Finset.range (a + 1),
          C (((-1 : ℚ) ^ (k + a)) * (Nat.choose a k : ℚ)) *
            P ^ (k + (b - 1)) := by
            apply Finset.sum_congr rfl
            intro k hk
            have hk_le : k ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            have hchoose : Nat.choose a (a - k) = Nat.choose a k :=
              Nat.choose_symm hk_le
            have hpow : ((-1 : ℚ) ^ (a - k)) = (-1 : ℚ) ^ (k + a) := by
              have hadd : k + a = a - k + 2 * k := by omega
              rw [hadd, pow_add, pow_mul]
              simp [pow_two]
            have hexp : a + b - 1 - (a - k) = k + (b - 1) := by omega
            rw [hchoose, hpow, hexp]
      _ =
        (∑ k ∈ Finset.range (a + 1),
          C (((-1 : ℚ) ^ (k + a)) * (Nat.choose a k : ℚ)) *
            P ^ k) * P ^ (b - 1) := by
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro k hk
            rw [pow_add]
            ring
      _ = (P - 1) ^ a * P ^ (b - 1) := by
            rw [sub_pow]
            simp [P, mul_assoc, mul_comm]
      _ = X ^ a * P ^ (b - 1) := by
            simp [P]
  rw [hpoly]
  have hdiv : X ^ a ∣ (X ^ a * P ^ (b - 1) : ℚ[X]) := ⟨P ^ (b - 1), rfl⟩
  exact
    (Polynomial.X_pow_dvd_iff.mp hdiv (a - 1)
      (Nat.sub_lt ha Nat.one_pos))

theorem formalLogOnePlusProduct_alternating_sum_choose_filter_eq_zero
    (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    (∑ m ∈ (Finset.range (a + 1)).filter (fun m => m ≤ b),
      ((-1 : ℚ) ^ m) * (Nat.choose a m : ℚ) *
        (Nat.choose (a + b - 1 - m) (a - 1) : ℚ)) = 0 := by
  rw [← formalLogOnePlusProduct_alternating_sum_choose_eq_zero a b ha hb]
  exact
    (Finset.sum_subset (Finset.filter_subset _ _) (fun m hm hnot => by
      have hle_a : m ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have hlt_b : b < m := Nat.lt_of_not_ge (by
        intro hmb
        exact hnot (Finset.mem_filter.mpr ⟨hm, hmb⟩))
      have hchooseZero :
          Nat.choose (a + b - 1 - m) (a - 1) = 0 := by
        apply Nat.choose_eq_zero_of_lt
        omega
      change
        ((-1 : ℚ) ^ m) * (Nat.choose a m : ℚ) *
          (Nat.choose (a + b - 1 - m) (a - 1) : ℚ) = 0
      rw [hchooseZero]
      simp))

theorem formalLogOnePlusProduct_rational_mixed_reindexed_term
    (a b m : ℕ) (ha : 0 < a) (hmle_a : m ≤ a) (hmle_b : m ≤ b) :
    let q := a + b - m
    (a : ℚ) *
        (((-1 : ℚ) ^ (q - 1) / (q : ℚ)) *
          ((Nat.choose q m * Nat.choose (q - m) (q - b) : ℕ) : ℚ)) =
      ((-1 : ℚ) ^ (a + b - 1)) *
        (((-1 : ℚ) ^ m) * (Nat.choose a m : ℚ) *
          (Nat.choose (a + b - 1 - m) (a - 1) : ℚ)) := by
  intro q
  subst q
  have hqpos : 0 < a + b - m := by omega
  have hq_ne : ((a + b - m : ℕ) : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hqpos)
  have hq_sub_b : a + b - m - b = a - m := by omega
  have hq_pred : a + b - m - 1 = a + b - 1 - m := by omega
  have hprodNat :
      Nat.choose (a + b - m) m *
          Nat.choose (a + b - m - m) (a + b - m - b) =
        Nat.choose (a + b - m) a * Nat.choose a m := by
    rw [hq_sub_b]
    exact
      (Nat.choose_mul (n := a + b - m) (k := a) (s := m) hmle_a).symm
  have hsuccNat :
      (a + b - m) * Nat.choose (a + b - m - 1) (a - 1) =
        Nat.choose (a + b - m) a * a := by
    calc
      (a + b - m) * Nat.choose (a + b - m - 1) (a - 1)
          =
        ((a + b - m - 1) + 1) *
          Nat.choose (a + b - m - 1) (a - 1) := by
            rw [Nat.sub_add_cancel (Nat.succ_le_of_lt hqpos)]
      _ =
        Nat.choose ((a + b - m - 1) + 1) ((a - 1) + 1) *
          ((a - 1) + 1) := by
            exact Nat.add_one_mul_choose_eq (a + b - m - 1) (a - 1)
      _ = Nat.choose (a + b - m) a * a := by
            rw [Nat.sub_add_cancel (Nat.succ_le_of_lt hqpos),
              Nat.sub_add_cancel (Nat.succ_le_of_lt ha)]
  have hsuccQ :
      ((a + b - m : ℕ) : ℚ) *
          (Nat.choose (a + b - m - 1) (a - 1) : ℚ) =
        (Nat.choose (a + b - m) a : ℚ) * (a : ℚ) := by
    exact_mod_cast hsuccNat
  have hsuccQ' :
      ((a + b - m : ℕ) : ℚ) *
          (Nat.choose (a + b - 1 - m) (a - 1) : ℚ) =
        (Nat.choose (a + b - m) a : ℚ) * (a : ℚ) := by
    simpa [hq_pred] using hsuccQ
  have hsign :
      (-1 : ℚ) ^ (a + b - m - 1) =
        (-1 : ℚ) ^ (a + b - 1) * (-1 : ℚ) ^ m := by
    calc
      (-1 : ℚ) ^ (a + b - m - 1)
          = (-1 : ℚ) ^ ((a + b - 1) + m) := by
            have hadd : (a + b - 1) + m = a + b - m - 1 + 2 * m := by
              omega
            rw [hadd, pow_add, pow_mul]
            simp [pow_two]
      _ = (-1 : ℚ) ^ (a + b - 1) * (-1 : ℚ) ^ m := by
            rw [pow_add]
  rw [hprodNat, hsign]
  field_simp [hq_ne]
  rw [Nat.cast_mul]
  calc
    (a : ℚ) *
        ((Nat.choose (a + b - m) a : ℚ) * (Nat.choose a m : ℚ))
        =
      ((Nat.choose (a + b - m) a : ℚ) * (a : ℚ)) *
        (Nat.choose a m : ℚ) := by
          ring
    _ =
      (((a + b - m : ℕ) : ℚ) *
          (Nat.choose (a + b - 1 - m) (a - 1) : ℚ)) *
        (Nat.choose a m : ℚ) := by
          rw [← hsuccQ']
    _ =
      ((a + b - m : ℕ) : ℚ) * (Nat.choose a m : ℚ) *
        (Nat.choose (a + b - 1 - m) (a - 1) : ℚ) := by
          ring

theorem formalLogOnePlusProduct_rational_mixed_sum_eq_zero
    (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    (∑ q ∈
      (Finset.range (a + b + 1)).filter (fun q : ℕ => a ≤ q ∧ b ≤ q),
      (((-1 : ℚ) ^ (q - 1) / (q : ℚ)) *
        ((Nat.choose q (a + b - q) *
          Nat.choose (q - (a + b - q)) (q - b) : ℕ) : ℚ))) = 0 := by
  let F : ℕ → ℚ := fun q =>
    (((-1 : ℚ) ^ (q - 1) / (q : ℚ)) *
      ((Nat.choose q (a + b - q) *
        Nat.choose (q - (a + b - q)) (q - b) : ℕ) : ℚ))
  change
    (∑ q ∈
      (Finset.range (a + b + 1)).filter (fun q : ℕ => a ≤ q ∧ b ≤ q),
      F q) = 0
  rw [sum_range_add_filter_coord_le_reindex a b F]
  have haQ : (a : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt ha)
  apply (mul_eq_zero.mp ?_).resolve_left haQ
  calc
    (a : ℚ) *
        (∑ m ∈ (Finset.range (a + 1)).filter (fun m => m ≤ b),
          F (a + b - m))
        =
      ∑ m ∈ (Finset.range (a + 1)).filter (fun m => m ≤ b),
        (a : ℚ) * F (a + b - m) := by
          rw [Finset.mul_sum]
    _ =
      ∑ m ∈ (Finset.range (a + 1)).filter (fun m => m ≤ b),
        ((-1 : ℚ) ^ (a + b - 1)) *
          (((-1 : ℚ) ^ m) * (Nat.choose a m : ℚ) *
            (Nat.choose (a + b - 1 - m) (a - 1) : ℚ)) := by
          apply Finset.sum_congr rfl
          intro m hm
          rw [Finset.mem_filter] at hm
          have hmle_a : m ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm.1)
          have hmle_b : m ≤ b := hm.2
          have hmle_sum : m ≤ a + b := by omega
          have hsub : a + b - (a + b - m) = m := Nat.sub_sub_self hmle_sum
          change
            (a : ℚ) *
                (((-1 : ℚ) ^ (a + b - m - 1) /
                    ((a + b - m : ℕ) : ℚ)) *
                  ((Nat.choose (a + b - m) (a + b - (a + b - m)) *
                    Nat.choose
                      (a + b - m - (a + b - (a + b - m)))
                      (a + b - m - b) : ℕ) : ℚ)) =
              ((-1 : ℚ) ^ (a + b - 1)) *
                (((-1 : ℚ) ^ m) * (Nat.choose a m : ℚ) *
                  (Nat.choose (a + b - 1 - m) (a - 1) : ℚ))
          rw [hsub]
          exact formalLogOnePlusProduct_rational_mixed_reindexed_term
            a b m ha hmle_a hmle_b
    _ =
      ((-1 : ℚ) ^ (a + b - 1)) *
        (∑ m ∈ (Finset.range (a + 1)).filter (fun m => m ≤ b),
          ((-1 : ℚ) ^ m) * (Nat.choose a m : ℚ) *
            (Nat.choose (a + b - 1 - m) (a - 1) : ℚ)) := by
          rw [Finset.mul_sum]
    _ = 0 := by
          rw [formalLogOnePlusProduct_alternating_sum_choose_filter_eq_zero
            a b ha hb]
          simp

theorem formalLogOnePlusProductFormulaDefect_coeff_of_pos_coords_eq_zero
    (A : Type*) [CommRing A] [Algebra ℚ A] (e : Fin 2 →₀ ℕ)
    (hleft : 0 < e (0 : Fin 2)) (hright : 0 < e (1 : Fin 2)) :
    MvPowerSeries.coeff e
        (formalLogOnePlusProductFormulaDefect A) = 0 := by
  rw [formalLogOnePlusProductFormulaDefect_coeff_of_pos_coords_eq_sum_card_choices
    A e hleft hright]
  let S :=
    (Finset.range (e (0 : Fin 2) + e (1 : Fin 2) + 1)).filter
      (fun q : ℕ => e (0 : Fin 2) ≤ q ∧ e (1 : Fin 2) ≤ q)
  let T : ℕ → ℚ := fun q =>
    (((-1 : ℚ) ^ (q - 1) / (q : ℚ)) *
      ((Nat.choose q (e (0 : Fin 2) + e (1 : Fin 2) - q) *
        Nat.choose
          (q - (e (0 : Fin 2) + e (1 : Fin 2) - q))
          (q - e (1 : Fin 2)) : ℕ) : ℚ))
  change
    (∑ q ∈ S,
      PowerSeries.coeff q (PowerSeries.log A) •
        ((formalLogOnePlusProductArgumentBasicFactorChoices q e).card : A)) = 0
  calc
    (∑ q ∈ S,
      PowerSeries.coeff q (PowerSeries.log A) •
        ((formalLogOnePlusProductArgumentBasicFactorChoices q e).card : A))
        = ∑ q ∈ S, algebraMap ℚ A (T q) := by
          apply Finset.sum_congr rfl
          intro q hq
          have hqmem := (Finset.mem_filter.mp hq)
          have hqleft : e (0 : Fin 2) ≤ q := hqmem.2.1
          have hqright : e (1 : Fin 2) ≤ q := hqmem.2.2
          have hqsum : q ≤ e (0 : Fin 2) + e (1 : Fin 2) :=
            Nat.lt_succ_iff.mp (Finset.mem_range.mp hqmem.1)
          rw [formalLogOnePlusProductArgumentBasicFactorChoices_card_eq_choose_mul_choose
            hqleft hqright hqsum]
          have hqpos : 0 < q := lt_of_lt_of_le hleft hqleft
          obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero
            (Nat.ne_of_gt hqpos)
          simp [T, smul_eq_mul, pow_succ]
    _ = algebraMap ℚ A (∑ q ∈ S, T q) := by
          rw [map_sum]
    _ = 0 := by
          rw [formalLogOnePlusProduct_rational_mixed_sum_eq_zero
            (e (0 : Fin 2)) (e (1 : Fin 2)) hleft hright]
          simp

theorem formalLogOnePlusProductFormulaDefect_coeff_eq_zero
    (A : Type*) [CommRing A] [Algebra ℚ A] (e : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff e
        (formalLogOnePlusProductFormulaDefect A) = 0 := by
  by_cases h0 : e (0 : Fin 2) = 0
  · exact formalLogOnePlusProductFormulaDefect_coeff_of_left_coord_zero
      A e h0
  · by_cases h1 : e (1 : Fin 2) = 0
    · exact formalLogOnePlusProductFormulaDefect_coeff_of_right_coord_zero
        A e h1
    · exact formalLogOnePlusProductFormulaDefect_coeff_of_pos_coords_eq_zero
        A e (Nat.pos_of_ne_zero h0) (Nat.pos_of_ne_zero h1)

theorem formalLogOnePlusProductFormula
    (A : Type*) [CommRing A] [Algebra ℚ A] :
    PowerSeries.subst (formalLogOnePlusProductArgument A) (PowerSeries.log A) =
      formalLogOnePlusProductRightSide A := by
  ext e
  have h := formalLogOnePlusProductFormulaDefect_coeff_eq_zero A e
  have hsub :
      MvPowerSeries.coeff e
          (PowerSeries.subst (formalLogOnePlusProductArgument A) (PowerSeries.log A)) -
        MvPowerSeries.coeff e (formalLogOnePlusProductRightSide A) = 0 := by
    simpa [formalLogOnePlusProductFormulaDefect] using h
  exact sub_eq_zero.mp hsub

theorem mvPowerSeries_hasEval_of_finite_topologicallyNilpotent
    {σ : Type*} {S : Type*} [CommRing S] [TopologicalSpace S] [Finite σ]
    {a : σ → S} (hpow : ∀ s, IsTopologicallyNilpotent (a s)) :
    MvPowerSeries.HasEval a := by
  refine ⟨hpow, ?_⟩
  rw [Filter.cofinite_eq_bot]
  exact Filter.tendsto_bot

theorem mvPowerSeries_hasEval_fin_two
    {S : Type*} [CommRing S] [TopologicalSpace S] {x y : S}
    (hx : IsTopologicallyNilpotent x) (hy : IsTopologicallyNilpotent y) :
    MvPowerSeries.HasEval (fun i : Fin 2 => if i = 0 then x else y) := by
  apply mvPowerSeries_hasEval_of_finite_topologicallyNilpotent
  intro i
  fin_cases i <;> simp [hx, hy]

theorem formalLogOnePlusProductFormula_aeval
    (A : Type*) [CommRing A] [Algebra ℚ A]
    [UniformSpace A] [IsUniformAddGroup A]
    [CompleteSpace A] [T2Space A] [IsTopologicalRing A]
    [IsLinearTopology A A]
    {a : Fin 2 → A} (ha : MvPowerSeries.HasEval a) :
    MvPowerSeries.aeval ha
        (PowerSeries.subst (formalLogOnePlusProductArgument A) (PowerSeries.log A)) =
      MvPowerSeries.aeval ha (formalLogOnePlusProductRightSide A) := by
  exact congrArg (fun f => MvPowerSeries.aeval ha f)
    (formalLogOnePlusProductFormula A)

noncomputable def mvPowerSeriesMonomialValue
    {σ : Type*} {A : Type*} [CommMonoid A]
    (a : σ → A) (d : σ →₀ ℕ) : A :=
  d.prod fun s e => a s ^ e

theorem formalLogOnePlusProductArgument_pow_monomialValue_sum_eq
    (A : Type*) [CommRing A] (x y : A) (q : ℕ) :
    (∑ d ∈ (formalLogOnePlusProductArgumentPolynomial A ^ q).support,
      MvPowerSeries.coeff d ((formalLogOnePlusProductArgument A) ^ q) *
        mvPowerSeriesMonomialValue
          (fun i : Fin 2 => if i = 0 then x else y) d) =
      (x + y + x * y) ^ q := by
  classical
  let P : MvPolynomial (Fin 2) A :=
    formalLogOnePlusProductArgumentPolynomial A
  let a : Fin 2 → A := fun i => if i = 0 then x else y
  have hpow :
      ((P ^ q : MvPolynomial (Fin 2) A) : MvPowerSeries (Fin 2) A) =
        (formalLogOnePlusProductArgument A) ^ q := by
    simp [P, formalLogOnePlusProductArgument_eq_coe_polynomial]
  calc
    (∑ d ∈ (formalLogOnePlusProductArgumentPolynomial A ^ q).support,
      MvPowerSeries.coeff d ((formalLogOnePlusProductArgument A) ^ q) *
        mvPowerSeriesMonomialValue
          (fun i : Fin 2 => if i = 0 then x else y) d)
        =
      ∑ d ∈ (P ^ q).support,
        (P ^ q).coeff d * d.prod (fun i e => a i ^ e) := by
          subst P
          subst a
          apply Finset.sum_congr rfl
          intro d hd
          rw [← hpow, MvPolynomial.coeff_coe]
          simp [mvPowerSeriesMonomialValue]
    _ = MvPolynomial.eval a (P ^ q) := by
          rw [MvPolynomial.eval_eq]
          simp [Finsupp.prod]
    _ = (MvPolynomial.eval a P) ^ q := by
          simp
    _ = (x + y + x * y) ^ q := by
          simp [P, a]

theorem hasSum_formalLogOnePlusProductArgument_pow_monomialValue_pair
    (A : Type*) [CommRing A] [TopologicalSpace A] (x y : A) (q : ℕ) :
    HasSum
      (fun d : Fin 2 →₀ ℕ =>
        MvPowerSeries.coeff d ((formalLogOnePlusProductArgument A) ^ q) *
          mvPowerSeriesMonomialValue
            (fun i : Fin 2 => if i = 0 then x else y) d)
      ((x + y + x * y) ^ q) := by
  classical
  let P : MvPolynomial (Fin 2) A :=
    formalLogOnePlusProductArgumentPolynomial A
  let term : (Fin 2 →₀ ℕ) → A := fun d =>
    MvPowerSeries.coeff d ((formalLogOnePlusProductArgument A) ^ q) *
      mvPowerSeriesMonomialValue
        (fun i : Fin 2 => if i = 0 then x else y) d
  have hpow :
      ((P ^ q : MvPolynomial (Fin 2) A) : MvPowerSeries (Fin 2) A) =
        (formalLogOnePlusProductArgument A) ^ q := by
    simp [P, formalLogOnePlusProductArgument_eq_coe_polynomial]
  have hzero :
      ∀ d ∉ (formalLogOnePlusProductArgumentPolynomial A ^ q).support,
        term d = 0 := by
    intro d hd
    have hcoeff_poly :
        (formalLogOnePlusProductArgumentPolynomial A ^ q).coeff d = 0 :=
      by
        by_contra hne
        exact hd (MvPolynomial.mem_support_iff.mpr hne)
    have hcoeff_poly_P : (P ^ q).coeff d = 0 := by
      simpa [P] using hcoeff_poly
    have hcoeff :
        MvPowerSeries.coeff d
            ((formalLogOnePlusProductArgument A) ^ q) = 0 := by
      rw [← hpow]
      rw [MvPolynomial.coeff_coe]
      exact hcoeff_poly_P
    simp [term, hcoeff]
  have hfinite : HasSum term
      (∑ d ∈ (formalLogOnePlusProductArgumentPolynomial A ^ q).support,
        term d) :=
    hasSum_sum_of_ne_finset_zero hzero
  have hsum :
      (∑ d ∈ (formalLogOnePlusProductArgumentPolynomial A ^ q).support,
        term d) =
        (x + y + x * y) ^ q := by
    simpa [term] using
      formalLogOnePlusProductArgument_pow_monomialValue_sum_eq A x y q
  simpa [hsum, term] using hfinite

theorem hasSum_formalLogOnePlusProductArgument_pow_monomialValue_pair_mul_left
    (A : Type*) [CommRing A] [TopologicalSpace A] [IsTopologicalSemiring A]
    (c x y : A) (q : ℕ) :
    HasSum
      (fun d : Fin 2 →₀ ℕ =>
        c * MvPowerSeries.coeff d ((formalLogOnePlusProductArgument A) ^ q) *
          mvPowerSeriesMonomialValue
            (fun i : Fin 2 => if i = 0 then x else y) d)
      (c * (x + y + x * y) ^ q) := by
  refine
    ((hasSum_formalLogOnePlusProductArgument_pow_monomialValue_pair
      A x y q).mul_left c).congr_fun ?_
  intro d
  ring

theorem formalLogOnePlusProductFormula_hasSum_monomialValue_eq
    (A : Type*) [CommRing A] [Algebra ℚ A] [TopologicalSpace A] [T2Space A]
    {a : Fin 2 → A} {L R : A}
    (hleft :
      HasSum
        (fun d : Fin 2 →₀ ℕ =>
          MvPowerSeries.coeff d
              (PowerSeries.subst (formalLogOnePlusProductArgument A) (PowerSeries.log A)) *
            mvPowerSeriesMonomialValue a d) L)
    (hright :
      HasSum
        (fun d : Fin 2 →₀ ℕ =>
          MvPowerSeries.coeff d (formalLogOnePlusProductRightSide A) *
            mvPowerSeriesMonomialValue a d) R) :
    L = R := by
  rw [formalLogOnePlusProductFormula A] at hleft
  exact hleft.unique hright

end MultiplicativeIntegerValuation
end LocalFieldTheory.DiscreteValuationField

end
end


-- ClassFieldTheory.LocalClassFieldTheory.Finite.LocalReciprocity.AbstractFixedFieldNorm
section
private theorem finite_finrank_eq {k E : Type*} [Field k] [AddCommGroup E] [Finite k] [Finite E]
    (a b : Module k E) : @Module.finrank k E _ _ a = @Module.finrank k E _ _ b := by
  letI := Fintype.ofFinite k
  letI := Fintype.ofFinite E
  apply Nat.pow_right_injective (a := Fintype.card k) Fintype.one_lt_card
  calc
    _ = Fintype.card E := by letI := a; exact Module.card_eq_pow_finrank.symm
    _ = _ := by letI := b; exact Module.card_eq_pow_finrank

namespace LocalClassFieldTheory
open RamificationTheory CyclicCohomology KummerTheory ClassFormation

open LocalFieldTheory

noncomputable section

open scoped ValuativeRel
variable (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω]
  [IsGalois K Ω] [IsSepClosed Ω]

theorem relativeNorm_coe_eq_of_closedSubgroup_eq
    {G : Type} [Group G] [TopologicalSpace G]
    (A : Rep ℤ G)
    (B B' C C' : ClosedSubgroup G)
    (hCB : C.toSubgroup ≤ B.toSubgroup)
    (hC'B' : C'.toSubgroup ≤ B'.toSubgroup)
    [hfinite : Finite
      (B.toSubgroup ⧸ extensionSubgroup B C hCB)]
    [hfinite' : Finite
      (B'.toSubgroup ⧸ extensionSubgroup B' C' hC'B')]
    (hB : B = B') (hC : C = C')
    (x : ambientFixedAddSubgroup A C)
    (x' : ambientFixedAddSubgroup A C')
    (hx : x.1 = x'.1) :
    ((relativeNorm A B C hCB x : ambientFixedAddSubgroup A B) : A.V) =
      ((relativeNorm A B' C' hC'B' x' :
        ambientFixedAddSubgroup A B') : A.V) := by
  subst B'
  subst C'
  have hle : hCB = hC'B' := Subsingleton.elim _ _
  subst hC'B'
  have hfin : hfinite = hfinite' := Subsingleton.elim _ _
  subst hfinite'
  have hxx' : x = x' := Subtype.ext hx
  subst x'
  rfl

theorem normToBase_abstractFixedFieldUnit_val_of_isSeparable
    (H : ClosedSubgroup (Gal(Ω / K)))
    [Finite ((baseField (Gal(Ω / K))).toSubgroup ⧸
      extensionSubgroup (baseField (Gal(Ω / K))) H (le_baseField H))]
    [FiniteDimensional K (abstractFixedField K Ω H)]
    [Algebra.IsSeparable K (abstractFixedField K Ω H)]
    (x : (abstractFixedField K Ω H)ˣ) :
    ((Additive.toMul
      ((normToBase (galoisAmbientUnitsRep K Ω) H
        (abstractFixedFieldUnitsEquivGaloisFixed K Ω H
          (Additive.ofMul x))).1 : Additive Ωˣ) : Ωˣ) : Ω) =
      algebraMap K Ω (Algebra.norm K
        (x : abstractFixedField K Ω H)) := by
  let E := abstractFixedField K Ω H
  let y : ambientFixedAddSubgroup (galoisAmbientUnitsRep K Ω) H :=
    abstractFixedFieldUnitsEquivGaloisFixed K Ω H (Additive.ofMul x)
  let yE := intermediateFieldUnitsEquivGaloisFixed K Ω E (Additive.ofMul x)
  have hy : yE.1 = y.1 := by
    rw [intermediateFieldUnitsEquivGaloisFixed_coe]
    exact (abstractFixedFieldUnitsEquivGaloisFixed_coe
      K Ω H (Additive.ofMul x)).symm
  have hnorm :=
    relativeNorm_intermediateFieldUnit_val_of_isSeparable K Ω E x
  have htransport := relativeNorm_coe_eq_of_closedSubgroup_eq
    (galoisAmbientUnitsRep K Ω)
    (closedFixingSubgroup K Ω (⊥ : IntermediateField K Ω))
    (baseField (Gal(Ω / K)))
    (closedFixingSubgroup K Ω E) H
    (fixingSubgroupLeBase K Ω E) (le_baseField H)
    (closedFixingSubgroup_bot_eq_baseField K Ω)
    (closedFixingSubgroup_abstractFixedField_eq K Ω H)
    yE y hy
  have htransport' := congrArg
    (fun z : Additive Ωˣ => ((Additive.toMul z : Ωˣ) : Ω)) htransport
  change
    ((Additive.toMul
      ((normToBase (galoisAmbientUnitsRep K Ω) H y).1 :
        Additive Ωˣ) : Ωˣ) : Ω) = _
  exact htransport'.symm.trans hnorm

theorem localBaseValuation_normToBase_abstractFixedFieldUnit
    (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (H : ClosedSubgroup (Gal(SeparableClosure K / K)))
    [Finite ((baseField (Gal(SeparableClosure K / K))).toSubgroup ⧸
      extensionSubgroup (baseField (Gal(SeparableClosure K / K))) H
        (le_baseField H))]
    [FiniteDimensional K
      (abstractFixedField K (SeparableClosure K) H)]
    (x : (abstractFixedField K (SeparableClosure K) H)ˣ) :
    localBaseValuation K
        (normToBase
          (galoisAmbientUnitsRep K (SeparableClosure K)) H
          (abstractFixedFieldUnitsEquivGaloisFixed
            K (SeparableClosure K) H (Additive.ofMul x))) =
      Int.castRingHom ZHat
        (LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K
          (Additive.ofMul
            (normUnits K (abstractFixedField K (SeparableClosure K) H) x))) := by
  let E := abstractFixedField K (SeparableClosure K) H
  let a := normToBase
    (galoisAmbientUnitsRep K (SeparableClosure K)) H
    (abstractFixedFieldUnitsEquivGaloisFixed
      K (SeparableClosure K) H (Additive.ofMul x))
  have ha : (baseFieldUnitsEquiv K).symm a =
      Additive.ofMul (normUnits K E x) := by
    apply (baseFieldUnitsEquiv K).injective
    rw [(baseFieldUnitsEquiv K).apply_symm_apply]
    apply Subtype.ext
    apply Additive.ext
    apply Units.ext
    calc
      ((Additive.toMul
          ((normToBase
            (galoisAmbientUnitsRep K (SeparableClosure K)) H
            (abstractFixedFieldUnitsEquivGaloisFixed
              K (SeparableClosure K) H (Additive.ofMul x))).1 :
              Additive (SeparableClosure K)ˣ) :
            (SeparableClosure K)ˣ) : SeparableClosure K) =
          algebraMap K (SeparableClosure K)
            (Algebra.norm K (x : E)) :=
        normToBase_abstractFixedFieldUnit_val_of_isSeparable
          K (SeparableClosure K) H x
      _ = algebraMap K (SeparableClosure K)
          ((normUnits K E x : Kˣ) : K) := by
        rw [LocalFieldTheory.normUnits_apply_coe]
      _ =
          ((Additive.toMul
            ((baseFieldUnitsEquiv K
              (Additive.ofMul (normUnits K E x))).1 :
                Additive (SeparableClosure K)ˣ) :
              (SeparableClosure K)ˣ) : SeparableClosure K) :=
        (baseFieldUnitsEquiv_val K (normUnits K E x)).symm
  rw [show normToBase
      (galoisAmbientUnitsRep K (SeparableClosure K)) H
      (abstractFixedFieldUnitsEquivGaloisFixed
        K (SeparableClosure K) H (Additive.ofMul x)) = a from rfl]
  change Int.castRingHom ZHat
      (LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K
        ((baseFieldUnitsEquiv K).symm a)) = _
  rw [ha]

theorem localBaseValuation_comp_normToBase_range_eq_residueFinrank
    (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (H : ClosedSubgroup (Gal(SeparableClosure K / K)))
    [Finite ((baseField (Gal(SeparableClosure K / K))).toSubgroup ⧸
      extensionSubgroup (baseField (Gal(SeparableClosure K / K))) H
        (le_baseField H))]
    [FiniteDimensional K
      (abstractFixedField K (SeparableClosure K) H)]
    [ValuativeRel (abstractFixedField K (SeparableClosure K) H)]
    [TopologicalSpace (abstractFixedField K (SeparableClosure K) H)]
    [IsNonarchimedeanLocalField
      (abstractFixedField K (SeparableClosure K) H)]
    [Valuation.HasExtension (ValuativeRel.valuation K)
      (ValuativeRel.valuation
        (abstractFixedField K (SeparableClosure K) H))]
    [hIntegralClosure : IsIntegralClosure
      𝒪[abstractFixedField K (SeparableClosure K) H] 𝒪[K]
      (abstractFixedField K (SeparableClosure K) H)] :
    ((localBaseValuation K).comp
      (normToBase
        (galoisAmbientUnitsRep K (SeparableClosure K)) H)).range =
      nsmulImage (localBaseValuation K).range
        (Module.finrank 𝓀[K]
          𝓀[abstractFixedField K (SeparableClosure K) H]) := by
  let f := Module.finrank 𝓀[K]
    𝓀[abstractFixedField K (SeparableClosure K) H]
  ext z
  constructor
  · rintro ⟨a, rfl⟩
    let x : Additive
        (abstractFixedField K (SeparableClosure K) H)ˣ :=
      (abstractFixedFieldUnitsEquivGaloisFixed
        K (SeparableClosure K) H).symm a
    have hxa : abstractFixedFieldUnitsEquivGaloisFixed
        K (SeparableClosure K) H x = a :=
      (abstractFixedFieldUnitsEquivGaloisFixed
        K (SeparableClosure K) H).apply_symm_apply a
    rw [← hxa]
    change localBaseValuation K
      (normToBase (galoisAmbientUnitsRep K (SeparableClosure K)) H
        (abstractFixedFieldUnitsEquivGaloisFixed
          K (SeparableClosure K) H
            (Additive.ofMul (Additive.toMul x)))) ∈ _
    rw [localBaseValuation_normToBase_abstractFixedFieldUnit]
    have hnorm :=
      @v_normUnits_eq_residue_finrank_mul_of_isSeparable
        K (abstractFixedField K (SeparableClosure K) H)
          _ _ _ _ _ _ _ _ _ _ _ _ hIntegralClosure (Additive.toMul x)
    have hnorm' :
        LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K
            (Additive.ofMul
              (normUnits K
                (abstractFixedField K (SeparableClosure K) H)
                (Additive.toMul x))) =
          (f : Int) *
            LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap
              (abstractFixedField K (SeparableClosure K) H) x := by
      simp only [LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap_apply, f]
      convert hnorm using 1
      congr 2 <;> exact finite_finrank_eq _ _
    rw [hnorm', mem_nsmulImage_iff]
    refine ⟨Int.castRingHom ZHat
        (LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap
          (abstractFixedField K (SeparableClosure K) H) x),
      intToProCInteger_mem_localBaseValuation_range K _, ?_⟩
    rw [← map_nsmul]
    congr 1
  · rw [mem_nsmulImage_iff]
    rintro ⟨w, hw, hwz⟩
    rw [localBaseValuation_range K] at hw
    obtain ⟨m, rfl⟩ := hw
    obtain ⟨x, hx⟩ :=
      LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap_surjective
        (abstractFixedField K (SeparableClosure K) H) m
    refine ⟨abstractFixedFieldUnitsEquivGaloisFixed
      K (SeparableClosure K) H x, ?_⟩
    change localBaseValuation K
      (normToBase (galoisAmbientUnitsRep K (SeparableClosure K)) H
        (abstractFixedFieldUnitsEquivGaloisFixed
          K (SeparableClosure K) H
            (Additive.ofMul (Additive.toMul x)))) = z
    rw [localBaseValuation_normToBase_abstractFixedFieldUnit]
    have hnorm :=
      @v_normUnits_eq_residue_finrank_mul_of_isSeparable
        K (abstractFixedField K (SeparableClosure K) H)
          _ _ _ _ _ _ _ _ _ _ _ _ hIntegralClosure (Additive.toMul x)
    have hnorm' :
        LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K
            (Additive.ofMul
              (normUnits K
                (abstractFixedField K (SeparableClosure K) H)
                (Additive.toMul x))) =
          (f : Int) *
            LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap
              (abstractFixedField K (SeparableClosure K) H) x := by
      simp only [LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap_apply, f]
      convert hnorm using 1
      congr 2 <;> exact finite_finrank_eq _ _
    rw [hnorm', hx]
    calc
      Int.castRingHom ZHat
          ((f : Int) * m) =
          f • Int.castRingHom ZHat m := by
        rw [← map_nsmul]
        congr 1
      _ = z := hwz

end
end LocalClassFieldTheory
end


-- ClassFieldTheory.AlgebraicNumberTheory.RayClass.FullModulus
section
open scoped Classical NumberField
open NumberField IsDedekindDomain

noncomputable section

variable {K : Type*} [Field K] [NumberField K]

namespace RayClass

abbrev RealPlace (K : Type*) [Field K] [NumberField K] :=
  {v : InfinitePlace K // v.IsReal}

structure Modulus (K : Type*) [Field K] [NumberField K] where

  finitePart : FiniteModulus K

  infinitePart : Finset (RealPlace K)

namespace Modulus

def ofFinite (m : FiniteModulus K) : Modulus K where
  finitePart := m
  infinitePart := ∅

noncomputable def narrowOfFinite (m : FiniteModulus K) : Modulus K where
  finitePart := m
  infinitePart := Finset.univ

instance : Zero (Modulus K) where
  zero := ofFinite 0

@[simp]
theorem finitePart_ofFinite (m : FiniteModulus K) :
    (ofFinite m).finitePart = m :=
  rfl

@[simp]
theorem infinitePart_ofFinite (m : FiniteModulus K) :
    (ofFinite m).infinitePart = ∅ :=
  rfl

@[simp]
theorem finitePart_narrowOfFinite (m : FiniteModulus K) :
    (narrowOfFinite m).finitePart = m :=
  rfl

@[simp]
theorem infinitePart_narrowOfFinite (m : FiniteModulus K) :
    (narrowOfFinite m).infinitePart = Finset.univ :=
  rfl

@[simp]
theorem finitePart_zero :
    (0 : Modulus K).finitePart = 0 :=
  rfl

@[simp]
theorem infinitePart_zero :
    (0 : Modulus K).infinitePart = ∅ :=
  rfl

theorem ext {m n : Modulus K}
    (hfinite : m.finitePart = n.finitePart)
    (hinfinite : m.infinitePart = n.infinitePart) :
    m = n := by
  cases m
  cases n
  cases hfinite
  cases hinfinite
  rfl

instance : LE (Modulus K) where
  le m n :=
    m.finitePart ≤ n.finitePart ∧ m.infinitePart ⊆ n.infinitePart

@[simp]
theorem le_iff {m n : Modulus K} :
    m ≤ n ↔
      m.finitePart ≤ n.finitePart ∧ m.infinitePart ⊆ n.infinitePart :=
  Iff.rfl

instance : PartialOrder (Modulus K) where
  le_refl m := ⟨le_rfl, fun _ hx => hx⟩
  le_trans m n p hmn hnp :=
    ⟨hmn.1.trans hnp.1, fun x hx => hnp.2 (hmn.2 hx)⟩
  le_antisymm m n hmn hnm :=
    ext (le_antisymm hmn.1 hnm.1) (by
      apply Finset.ext
      intro x
      exact ⟨fun hx => hmn.2 hx, fun hx => hnm.2 hx⟩)
noncomputable instance : SemilatticeInf (Modulus K) where
  inf m n :=
    { finitePart := m.finitePart ⊓ n.finitePart
      infinitePart := m.infinitePart ∩ n.infinitePart }
  inf_le_left _ _ :=
    ⟨inf_le_left, fun _ hx => (Finset.mem_inter.mp hx).1⟩
  inf_le_right _ _ :=
    ⟨inf_le_right, fun _ hx => (Finset.mem_inter.mp hx).2⟩
  le_inf _ _ _ hmn hmp :=
    ⟨le_inf hmn.1 hmp.1,
      fun _ hx => Finset.mem_inter.mpr ⟨hmn.2 hx, hmp.2 hx⟩⟩

noncomputable instance : SemilatticeSup (Modulus K) where
  sup m n :=
    { finitePart := m.finitePart ⊔ n.finitePart
      infinitePart := m.infinitePart ∪ n.infinitePart }
  le_sup_left _ _ :=
    ⟨le_sup_left, fun _ hx => Finset.mem_union.mpr (Or.inl hx)⟩
  le_sup_right _ _ :=
    ⟨le_sup_right, fun _ hx => Finset.mem_union.mpr (Or.inr hx)⟩
  sup_le _ _ _ hmp hnp :=
    ⟨sup_le hmp.1 hnp.1, fun _ hx => by
      rcases Finset.mem_union.mp hx with hx | hx
      · exact hmp.2 hx
      · exact hnp.2 hx⟩

instance : Bot (Modulus K) where
  bot := 0

instance : OrderBot (Modulus K) where
  bot_le _ := ⟨bot_le, Finset.empty_subset _⟩

def replaceFinitePart
    (m : Modulus K) (f : FiniteModulus K) : Modulus K where
  finitePart := f
  infinitePart := m.infinitePart

@[simp]
theorem finitePart_replaceFinitePart
    (m : Modulus K) (f : FiniteModulus K) :
    (m.replaceFinitePart f).finitePart = f :=
  rfl

@[simp]
theorem infinitePart_replaceFinitePart
    (m : Modulus K) (f : FiniteModulus K) :
    (m.replaceFinitePart f).infinitePart = m.infinitePart :=
  rfl

noncomputable def eraseRealPlace
    (m : Modulus K) (v : RealPlace K) : Modulus K where
  finitePart := m.finitePart
  infinitePart := m.infinitePart.erase v

@[simp]
theorem finitePart_eraseRealPlace
    (m : Modulus K) (v : RealPlace K) :
    (m.eraseRealPlace v).finitePart = m.finitePart :=
  rfl

@[simp]
theorem infinitePart_eraseRealPlace
    (m : Modulus K) (v : RealPlace K) :
    (m.eraseRealPlace v).infinitePart = m.infinitePart.erase v :=
  rfl

noncomputable def eraseRealPlaces
    (m : Modulus K) (s : Finset (RealPlace K)) : Modulus K where
  finitePart := m.finitePart
  infinitePart := m.infinitePart \ s

@[simp]
theorem finitePart_eraseRealPlaces
    (m : Modulus K) (s : Finset (RealPlace K)) :
    (m.eraseRealPlaces s).finitePart = m.finitePart :=
  rfl

@[simp]
theorem infinitePart_eraseRealPlaces
    (m : Modulus K) (s : Finset (RealPlace K)) :
    (m.eraseRealPlaces s).infinitePart = m.infinitePart \ s :=
  rfl

@[simp]
theorem eraseRealPlaces_empty (m : Modulus K) :
    m.eraseRealPlaces ∅ = m := by
  apply ext
  · rfl
  · exact Finset.sdiff_empty

@[simp]
theorem eraseRealPlaces_insert
    (m : Modulus K) (s : Finset (RealPlace K)) (v : RealPlace K) :
    m.eraseRealPlaces (insert v s) =
      (m.eraseRealPlaces s).eraseRealPlace v := by
  apply ext
  · rfl
  · exact Finset.sdiff_insert _ _ _

noncomputable def localInfiniteCongruenceSubgroup (m : Modulus K)
    (w : InfinitePlace K) : Subgroup w.Completionˣ := by
  classical
  exact if hw : w.IsReal then
    if hmem : (⟨w, hw⟩ : RealPlace K) ∈ m.infinitePart then
      infinitePositiveSubgroup w
    else ⊤
  else ⊤

@[simp]
theorem localInfiniteCongruenceSubgroup_replaceFinitePart
    (m : Modulus K) (f : FiniteModulus K) (w : InfinitePlace K) :
    (m.replaceFinitePart f).localInfiniteCongruenceSubgroup w =
      m.localInfiniteCongruenceSubgroup w := by
  rfl

@[simp]
theorem localInfiniteCongruenceSubgroup_of_mem
    (m : Modulus K) (v : RealPlace K) (hv : v ∈ m.infinitePart) :
    m.localInfiniteCongruenceSubgroup v.1 = infinitePositiveSubgroup v.1 := by
  simp [localInfiniteCongruenceSubgroup, v.property, hv]

@[simp]
theorem localInfiniteCongruenceSubgroup_of_not_mem
    (m : Modulus K) (v : RealPlace K) (hv : v ∉ m.infinitePart) :
    m.localInfiniteCongruenceSubgroup v.1 = ⊤ := by
  simp [localInfiniteCongruenceSubgroup, v.property, hv]

@[simp]
theorem localInfiniteCongruenceSubgroup_of_not_isReal
    (m : Modulus K) (w : InfinitePlace K) (hw : ¬ w.IsReal) :
    m.localInfiniteCongruenceSubgroup w = ⊤ := by
  simp [localInfiniteCongruenceSubgroup, hw]

def infiniteCongruenceSubgroup (m : Modulus K) :
    Subgroup (InfiniteIdeleGroup K) :=
  Subgroup.comap ContinuousMulEquiv.piUnits.toMonoidHom
    (Subgroup.pi Set.univ (fun w => m.localInfiniteCongruenceSubgroup w))

@[simp]
theorem mem_infiniteCongruenceSubgroup_iff_local
    (m : Modulus K) (a : InfiniteIdeleGroup K) :
    a ∈ m.infiniteCongruenceSubgroup ↔
      ∀ w, ContinuousMulEquiv.piUnits a w ∈ m.localInfiniteCongruenceSubgroup w := by
  change ContinuousMulEquiv.piUnits a ∈
      Subgroup.pi Set.univ (fun w => m.localInfiniteCongruenceSubgroup w) ↔ _
  rw [Subgroup.mem_pi]
  simp only [Set.mem_univ, true_implies]

@[simp]
theorem mem_infiniteCongruenceSubgroup_iff
    (m : Modulus K) (a : InfiniteIdeleGroup K) :
    a ∈ m.infiniteCongruenceSubgroup ↔
      ∀ v : RealPlace K, v ∈ m.infinitePart →
        ContinuousMulEquiv.piUnits a v.1 ∈ infinitePositiveSubgroup v.1 :=
  by
    rw [mem_infiniteCongruenceSubgroup_iff_local]
    constructor
    · intro ha v hv
      have hlocal := ha v.1
      rw [localInfiniteCongruenceSubgroup_of_mem m v hv] at hlocal
      exact hlocal
    · intro ha w
      by_cases hw : w.IsReal
      · by_cases hmem : (⟨w, hw⟩ : RealPlace K) ∈ m.infinitePart
        · simpa [localInfiniteCongruenceSubgroup, hw, hmem] using
            ha ⟨w, hw⟩ hmem
        · simp [localInfiniteCongruenceSubgroup, hw, hmem]
      · simp [localInfiniteCongruenceSubgroup, hw]

theorem infiniteCongruenceSubgroup_narrowOfFinite (f : FiniteModulus K) :
    (narrowOfFinite f).infiniteCongruenceSubgroup =
      narrowInfiniteCongruenceSubgroup (K := K) := by
  ext a
  rw [mem_infiniteCongruenceSubgroup_iff,
    mem_narrowInfiniteCongruenceSubgroup_iff]
  simp only [infinitePart_narrowOfFinite, Finset.mem_univ, true_implies]
  constructor
  · intro ha w
    by_cases hw : w.IsReal
    · exact ha ⟨w, hw⟩
    · rw [mem_infinitePositiveSubgroup_iff]
      exact fun hreal => (hw hreal).elim
  · intro ha v
    exact ha v.1

def ideleCongruenceSubgroup (m : Modulus K) :
    Subgroup (IdeleGroup K) :=
  m.infiniteCongruenceSubgroup.prod
    (finiteCongruenceSubgroup m.finitePart)

@[simp]
theorem mem_ideleCongruenceSubgroup_iff
    (m : Modulus K) (a : IdeleGroup K) :
    a ∈ m.ideleCongruenceSubgroup ↔
      a.1 ∈ m.infiniteCongruenceSubgroup ∧
        a.2 ∈ finiteCongruenceSubgroup m.finitePart :=
  Iff.rfl

theorem ideleCongruenceSubgroup_narrowOfFinite (f : FiniteModulus K) :
    (narrowOfFinite f).ideleCongruenceSubgroup =
      (narrowInfiniteCongruenceSubgroup (K := K)).prod
        (finiteCongruenceSubgroup f) := by
  simp only [ideleCongruenceSubgroup, finitePart_narrowOfFinite]
  rw [infiniteCongruenceSubgroup_narrowOfFinite]

def congruenceSubgroup (m : Modulus K) :
    Subgroup (IdeleClassGroup K) :=
  Subgroup.map
    (QuotientGroup.mk' (IdeleGroup.principalSubgroup K))
    (m.ideleCongruenceSubgroup ⊔ IdeleGroup.principalSubgroup K)

instance congruenceSubgroup_normal (m : Modulus K) :
    m.congruenceSubgroup.Normal := by
  let : IsMulCommutative (IdeleClassGroup K) := ⟨⟨fun a b => mul_comm a b⟩⟩
  exact Subgroup.normal_of_isMulCommutative _

end Modulus

abbrev RayClassGroup (m : Modulus K) :=
  IdeleClassGroup K ⧸ m.congruenceSubgroup

def rayClassGroupEquivIdeleQuotient (m : Modulus K) :
    RayClassGroup m ≃*
      IdeleGroup K ⧸
        (m.ideleCongruenceSubgroup ⊔ IdeleGroup.principalSubgroup K) :=
  QuotientGroup.quotientQuotientEquivQuotient
    (IdeleGroup.principalSubgroup K)
    (m.ideleCongruenceSubgroup ⊔ IdeleGroup.principalSubgroup K)
    le_sup_right

end RayClass
end
end


-- ClassFieldTheory.AlgebraicNumberTheory.RayClass.Topology
section
open scoped Classical NumberField RestrictedProduct WithZero
open NumberField IsDedekindDomain
open Topology

noncomputable section

variable {K : Type*} [Field K] [NumberField K]

namespace RayClass

def localIntegralValue
    (v : HeightOneSpectrum (𝓞 K))
    (y : (v.adicCompletionIntegers K).units) :
    v.adicCompletionIntegers K :=
  ((v.adicCompletionIntegers K).toSubmonoid.unitsEquivUnitsType y :
    (v.adicCompletionIntegers K)ˣ).1

theorem localHigherUnitMap_eq_one_iff
    (v : HeightOneSpectrum (𝓞 K)) (n : ℕ)
    (y : (v.adicCompletionIntegers K).units) :
    localHigherUnitMap v n y = 1 ↔
      localIntegralValue v y - 1 ∈
          (IsLocalRing.maximalIdeal
            (v.adicCompletionIntegers K)) ^ n := by
  let I :=
    (IsLocalRing.maximalIdeal
      (v.adicCompletionIntegers K)) ^ n
  change
    Units.map (Ideal.Quotient.mk I).toMonoidHom
        ((v.adicCompletionIntegers K).toSubmonoid.unitsEquivUnitsType y) =
      1 ↔ _
  rw [Units.ext_iff]
  change Ideal.Quotient.mk I (localIntegralValue v y) =
      Ideal.Quotient.mk I 1 ↔ _
  exact Ideal.Quotient.mk_eq_mk_iff_sub_mem
    (I := I) (localIntegralValue v y)
      (1 : v.adicCompletionIntegers K)

theorem localHigherUnitGroup_antitone
    (v : HeightOneSpectrum (𝓞 K))
    {m n : ℕ} (hmn : m ≤ n) :
    localHigherUnitGroup v n ≤ localHigherUnitGroup v m := by
  intro x hx
  rw [mem_localHigherUnitGroup_iff] at hx ⊢
  obtain ⟨y, rfl, hy⟩ := hx
  refine ⟨y, rfl, ?_⟩
  rw [localHigherUnitMap_eq_one_iff] at hy ⊢
  exact Ideal.pow_le_pow_right hmn hy

theorem isOpen_localHigherUnitGroup
    (v : HeightOneSpectrum (𝓞 K)) (n : ℕ) :
    IsOpen
      ((localHigherUnitGroup v n :
        Subgroup (v.adicCompletion K)ˣ) :
          Set (v.adicCompletion K)ˣ) := by
  let D : Subgroup (v.adicCompletion K)ˣ :=
    (v.adicCompletionIntegers K).units
  let I : Ideal (v.adicCompletionIntegers K) :=
    (IsLocalRing.maximalIdeal
      (v.adicCompletionIntegers K)) ^ n
  let toInteger : D → v.adicCompletionIntegers K :=
    fun y ↦ localIntegralValue v y
  have htoInteger : Continuous toInteger := by
    apply continuous_induced_rng.mpr
    exact Units.continuous_val.comp continuous_subtype_val
  let W : Set D := {y | toInteger y - 1 ∈ I}
  have : CompactSpace (v.adicCompletionIntegers K) :=
    Valued.integer.properSpace_iff_compactSpace_integer.mp inferInstance
  have hIOpen : IsOpen (I : Set (v.adicCompletionIntegers K)) := by
    exact IsLocalRing.isOpen_maximalIdeal_pow
      (v.adicCompletionIntegers K) n
  have hWOpen : IsOpen W := by
    exact hIOpen.preimage (htoInteger.sub continuous_const)
  have hDOpen : IsOpen (D : Set (v.adicCompletion K)ˣ) := by
    exact isOpen_finiteLocalUnits K v
  have himageOpen :
      IsOpen (Subtype.val '' W : Set (v.adicCompletion K)ˣ) :=
    hDOpen.isOpenEmbedding_subtypeVal.isOpenMap W hWOpen
  have heq :
      (localHigherUnitGroup v n :
          Set (v.adicCompletion K)ˣ) =
        Subtype.val '' W := by
    ext x
    constructor
    · intro hx
      obtain ⟨y, rfl, hy⟩ :=
        (mem_localHigherUnitGroup_iff v n x).1 hx
      refine ⟨y, ?_, rfl⟩
      exact (localHigherUnitMap_eq_one_iff v n y).1 hy
    · rintro ⟨y, hyW, rfl⟩
      let y' : (v.adicCompletionIntegers K).units := y
      apply (mem_localHigherUnitGroup_iff v n y).2
      refine ⟨y', rfl, ?_⟩
      exact (localHigherUnitMap_eq_one_iff v n y').2 hyW
  rw [heq]
  exact himageOpen

theorem localHigherUnitGroup_le_finiteLocalUnits
    (v : HeightOneSpectrum (𝓞 K)) (n : ℕ) :
    localHigherUnitGroup v n ≤
      (v.adicCompletionIntegers K).units := by
  intro x hx
  rw [mem_localHigherUnitGroup_iff] at hx
  obtain ⟨y, rfl, _⟩ := hx
  exact y.property

theorem isOpen_finiteCongruenceSubgroup (m : FiniteModulus K) :
    IsOpen
      ((finiteCongruenceSubgroup m :
        Subgroup (FiniteIdeleGroup K)) :
          Set (FiniteIdeleGroup K)) := by
  let T := m.support
  let U : Set (FiniteIdeleGroup K) :=
    (FiniteIdeleGroup.integralSubgroup (K := K) :
      Set (FiniteIdeleGroup K)) ∩
    ⋂ v ∈ T,
      (fun a : FiniteIdeleGroup K ↦ a v) ⁻¹'
        (localHigherUnitGroup v (m v) :
          Set (v.adicCompletion K)ˣ)
  have hIntegralOpen :
      IsOpen
        ((FiniteIdeleGroup.integralSubgroup (K := K) :
          Subgroup (FiniteIdeleGroup K)) :
            Set (FiniteIdeleGroup K)) := by
    change IsOpen {a : FiniteIdeleGroup K |
      ∀ v, a v ∈ (v.adicCompletionIntegers K).units}
    exact RestrictedProduct.isOpen_forall_mem
      (fun v ↦ isOpen_finiteLocalUnits K v)
  have hUOpen : IsOpen U := by
    apply hIntegralOpen.inter
    apply isOpen_biInter_finset
    intro v hv
    exact (isOpen_localHigherUnitGroup v (m v)).preimage
      (RestrictedProduct.continuous_eval v)
  have heq :
      (finiteCongruenceSubgroup m : Set (FiniteIdeleGroup K)) = U := by
    ext a
    constructor
    · intro ha
      have ha' :=
        (mem_finiteCongruenceSubgroup_iff m a).1 ha
      constructor
      · exact fun v ↦
          localHigherUnitGroup_le_finiteLocalUnits v (m v) (ha' v)
      · apply Set.mem_iInter.mpr
        intro v
        apply Set.mem_iInter.mpr
        intro _hv
        exact ha' v
    · rintro ⟨haIntegral, haT⟩
      apply (mem_finiteCongruenceSubgroup_iff m a).2
      intro v
      by_cases hv : v ∈ T
      · have h₁ := Set.mem_iInter.mp haT v
        exact Set.mem_iInter.mp h₁ hv
      · have hmv : m v = 0 := by
          by_contra hne
          exact hv (Finsupp.mem_support_iff.mpr hne)
        rw [hmv, localHigherUnitGroup_zero]
        exact haIntegral v
  rw [heq]
  exact hUOpen

omit [NumberField K] in

theorem isOpen_infinitePositiveSubgroup (v : InfinitePlace K) :
    IsOpen
      ((infinitePositiveSubgroup v : Subgroup v.Completionˣ) :
        Set v.Completionˣ) := by
  by_cases hv : v.IsReal
  · rw [show
      (infinitePositiveSubgroup v : Set v.Completionˣ) =
        {x : v.Completionˣ |
          0 <
            InfinitePlace.Completion.extensionEmbeddingOfIsReal
              hv (x : v.Completion)} by
        ext x
        simp only [Set.mem_ofPred_eq]
        constructor
        · intro h
          exact h hv
        · intro h hv'
          simpa only [Subsingleton.elim hv' hv] using h]
    have hmap : Continuous (fun x : v.Completionˣ =>
        InfinitePlace.Completion.extensionEmbeddingOfIsReal hv (x : v.Completion)) :=
      (InfinitePlace.Completion.isometry_extensionEmbeddingOfIsReal hv).continuous.comp
        Units.continuous_val
    exact isOpen_lt continuous_const hmap
  · have htop :
        infinitePositiveSubgroup v = ⊤ := by
      ext x
      simp [mem_infinitePositiveSubgroup_iff, hv]
    rw [htop]
    exact isOpen_univ

theorem isOpen_infinitePositivePiSubgroup :
    IsOpen
      ((Subgroup.pi Set.univ (fun v : InfinitePlace K ↦
          infinitePositiveSubgroup v) :
        Subgroup ((v : InfinitePlace K) → v.Completionˣ)) :
          Set ((v : InfinitePlace K) → v.Completionˣ)) := by
  change IsOpen
    (Set.univ.pi fun v : InfinitePlace K ↦
      (infinitePositiveSubgroup v : Set v.Completionˣ))
  exact isOpen_set_pi Set.finite_univ fun v _ ↦
    isOpen_infinitePositiveSubgroup v

theorem isOpen_narrowInfiniteCongruenceSubgroup :
    IsOpen
      ((narrowInfiniteCongruenceSubgroup (K := K) :
        Subgroup (InfiniteIdeleGroup K)) :
          Set (InfiniteIdeleGroup K)) :=
  isOpen_infinitePositivePiSubgroup.preimage
    ContinuousMulEquiv.piUnits.continuous

theorem isOpen_infiniteCongruenceSubgroup (m : Modulus K) :
    IsOpen
      ((m.infiniteCongruenceSubgroup :
        Subgroup (InfiniteIdeleGroup K)) :
          Set (InfiniteIdeleGroup K)) := by
  let U : Set (InfiniteIdeleGroup K) :=
    ⋂ v ∈ m.infinitePart,
      (fun a : InfiniteIdeleGroup K ↦ ContinuousMulEquiv.piUnits a v.1) ⁻¹'
        (infinitePositiveSubgroup v.1 : Set v.1.Completionˣ)
  have hUOpen : IsOpen U := by
    apply isOpen_biInter_finset
    intro v hv
    have hEval : Continuous
        (fun a : InfiniteIdeleGroup K ↦ ContinuousMulEquiv.piUnits a v.1) :=
      (continuous_apply v.1).comp ContinuousMulEquiv.piUnits.continuous
    exact (isOpen_infinitePositiveSubgroup v.1).preimage hEval
  have hU :
      (m.infiniteCongruenceSubgroup : Set (InfiniteIdeleGroup K)) = U := by
    ext a
    change a ∈ m.infiniteCongruenceSubgroup ↔ a ∈ U
    rw [Modulus.mem_infiniteCongruenceSubgroup_iff]
    constructor
    · intro ha
      apply Set.mem_iInter.mpr
      intro v
      apply Set.mem_iInter.mpr
      intro hv
      exact ha v hv
    · intro ha v hv
      exact Set.mem_iInter.mp (Set.mem_iInter.mp ha v) hv
  rw [hU]
  exact hUOpen

theorem isOpen_ideleCongruenceSubgroup (m : Modulus K) :
    IsOpen
      ((m.ideleCongruenceSubgroup :
        Subgroup (IdeleGroup K)) :
          Set (IdeleGroup K)) :=
  (isOpen_infiniteCongruenceSubgroup m).prod
    (isOpen_finiteCongruenceSubgroup m.finitePart)

theorem localHigherUnit_norm_sub_one_le
    (v : HeightOneSpectrum (𝓞 K))
    (ϖ : v.adicCompletionIntegers K) (hϖ : Irreducible ϖ)
    (n : ℕ) {x : (v.adicCompletion K)ˣ}
    (hx : x ∈ localHigherUnitGroup v n) :
    ‖(x : v.adicCompletion K) - 1‖ ≤ ‖ϖ‖ ^ n := by
  obtain ⟨y, rfl, hy⟩ :=
    (mem_localHigherUnitGroup_iff v n x).1 hx
  have hyIdeal :
      localIntegralValue v y - 1 ∈
        (IsLocalRing.maximalIdeal
          (v.adicCompletionIntegers K)) ^ n :=
    (localHigherUnitMap_eq_one_iff v n y).1 hy
  have hIdealSet :=
    Valuation.Integers.maximalIdeal_pow_eq_setOfPred_le_v_algebraMap_pow
      (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers.integers
        K v) hϖ n
  have hyVal :
      (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰)
          (algebraMap (v.adicCompletionIntegers K)
            (v.adicCompletion K) (localIntegralValue v y - 1)) ≤
        (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰)
            (algebraMap (v.adicCompletionIntegers K)
              (v.adicCompletion K) ϖ) ^ n := by
    exact (Set.ext_iff.mp hIdealSet
      (localIntegralValue v y - 1)).mp hyIdeal
  have hcoe :
      (((y : (v.adicCompletionIntegers K).units) :
          (v.adicCompletion K)ˣ) : v.adicCompletion K) =
        ((localIntegralValue v y :
          v.adicCompletionIntegers K) : v.adicCompletion K) :=
    rfl
  rw [hcoe]
  change
    ‖((localIntegralValue v y :
        v.adicCompletionIntegers K) : v.adicCompletion K) - 1‖ ≤
      ‖((ϖ : v.adicCompletionIntegers K) :
        v.adicCompletion K)‖ ^ n
  rw [← norm_pow]
  apply Valued.toNormedField.norm_le_iff.mpr
  have hyVal' :
      @LE.le ℤᵐ⁰ WithZero.instPreorder.toLE
        ((Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰)
          (((localIntegralValue v y :
            v.adicCompletionIntegers K) :
              v.adicCompletion K) - 1))
        ((Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰)
          (((ϖ : v.adicCompletionIntegers K) :
            v.adicCompletion K) ^ n)) := by
    have hAlgebraMap :
        ∀ z : v.adicCompletionIntegers K,
          algebraMap (v.adicCompletionIntegers K)
              (v.adicCompletion K) z =
            (z : v.adicCompletion K) :=
      fun _ ↦ rfl
    simpa [hAlgebraMap] using hyVal
  have withZeroPreorder_le :
      ∀ a b : ℤᵐ⁰,
        @LE.le ℤᵐ⁰ WithZero.instPreorder.toLE a b →
          a ≤ b := by
    intro a b hab
    cases a <;> cases b <;>
      simp_all
  exact withZeroPreorder_le _ _ hyVal'

theorem local_irreducible_norm_lt_one
    (v : HeightOneSpectrum (𝓞 K))
    {ϖ : v.adicCompletionIntegers K} (hϖ : Irreducible ϖ) :
    ‖ϖ‖ < 1 := by
  change
    ‖((ϖ : v.adicCompletionIntegers K) :
      v.adicCompletion K)‖ < 1
  apply Valued.toNormedField.norm_lt_one_iff.mpr
  simpa only using!
    ((IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers.integers
      K v).valuation_irreducible_lt_one hϖ)

theorem exists_localHigherUnitGroup_subset
    (v : HeightOneSpectrum (𝓞 K))
    {U : Set (v.adicCompletion K)ˣ}
    (hU : U ∈ 𝓝 (1 : (v.adicCompletion K)ˣ)) :
    ∃ n : ℕ,
      (localHigherUnitGroup v n :
        Set (v.adicCompletion K)ˣ) ⊆ U := by
  have hU' :
      U ∈ Filter.comap
        (Units.val : (v.adicCompletion K)ˣ →
          v.adicCompletion K)
        (𝓝 (1 : v.adicCompletion K)) := by
    have heq :
        𝓝 (1 : (v.adicCompletion K)ˣ) =
          Filter.comap
            (Units.val : (v.adicCompletion K)ˣ →
              v.adicCompletion K)
            (𝓝 (1 : v.adicCompletion K)) := by
      simpa using
        Units.isEmbedding_val₀.nhds_eq_comap
          (1 : (v.adicCompletion K)ˣ)
    rw [← heq]
    exact hU
  obtain ⟨V, hV, hVU⟩ := Filter.mem_comap.mp hU'
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hV
  obtain ⟨ϖ, hϖ⟩ :=
    IsDiscreteValuationRing.exists_irreducible
      (v.adicCompletionIntegers K)
  have hϖlt : ‖ϖ‖ < 1 :=
    local_irreducible_norm_lt_one v hϖ
  obtain ⟨n, hn⟩ :
      ∃ n : ℕ, ‖ϖ‖ ^ n < ε :=
    exists_pow_lt_of_lt_one hε hϖlt
  refine ⟨n, ?_⟩
  intro x hx
  apply hVU
  apply hball
  change dist
      (((x : (v.adicCompletion K)ˣ) :
        v.adicCompletion K))
      1 < ε
  rw [dist_eq_norm]
  exact (localHigherUnit_norm_sub_one_le v ϖ hϖ n hx).trans_lt hn

theorem exists_finiteCongruenceSubgroup_subset
    {U : Set (FiniteIdeleGroup K)}
    (hUopen : IsOpen U) (hUone : (1 : FiniteIdeleGroup K) ∈ U) :
    ∃ m : FiniteModulus K,
      (finiteCongruenceSubgroup m :
        Set (FiniteIdeleGroup K)) ⊆ U := by
  let D :=
    fun v : HeightOneSpectrum (𝓞 K) ↦
      (v.adicCompletionIntegers K).units
  let s : (∀ v, D v) → FiniteIdeleGroup K :=
    FiniteIdeleGroup.integralStructureMap
  let V : Set (∀ v, D v) := s ⁻¹' U
  have hs : Continuous s := by
    exact RestrictedProduct.isEmbedding_structureMap.continuous
  have hVopen : IsOpen V :=
    hUopen.preimage hs
  have hVone : (1 : ∀ v, D v) ∈ V := by
    change s 1 ∈ U
    have hsone : s 1 = 1 := by
      ext v
      rfl
    rw [hsone]
    exact hUone
  obtain ⟨T, u, hu, hTu⟩ :=
    isOpen_pi_iff.mp hVopen (1 : ∀ v, D v) hVone
  let W :
      ∀ v : T, Set (v.1.adicCompletion K)ˣ :=
    fun v ↦ Subtype.val '' u v.1
  have hWopen (v : T) : IsOpen (W v) := by
    exact
      (isOpen_finiteLocalUnits K v.1).isOpenEmbedding_subtypeVal.isOpenMap
        (u v.1) (hu v.1 v.2).1
  have hWone (v : T) :
      (1 : (v.1.adicCompletion K)ˣ) ∈ W v := by
    exact ⟨1, (hu v.1 v.2).2, rfl⟩
  have hWnhds (v : T) :
      W v ∈ 𝓝 (1 : (v.1.adicCompletion K)ˣ) :=
    (hWopen v).mem_nhds (hWone v)
  choose n hn using fun v : T ↦
    exists_localHigherUnitGroup_subset v.1 (hWnhds v)
  let exponent : HeightOneSpectrum (𝓞 K) → ℕ :=
    fun v ↦ if hv : v ∈ T then n ⟨v, hv⟩ else 0
  have hexponent :
      ∀ v, exponent v ≠ 0 → v ∈ T := by
    intro v hv
    by_contra hvT
    exact hv (by simp [exponent, hvT])
  let m : FiniteModulus K :=
    Finsupp.onFinset T exponent hexponent
  refine ⟨m, ?_⟩
  intro a ha
  have ha' :
      ∀ v, a v ∈ localHigherUnitGroup v (m v) :=
    (mem_finiteCongruenceSubgroup_iff m a).1 ha
  have haIntegral :
      ∀ v, a v ∈ (v.adicCompletionIntegers K).units :=
    fun v ↦ localHigherUnitGroup_le_finiteLocalUnits v (m v) (ha' v)
  let d : ∀ v, D v :=
    fun v ↦ ⟨a v, haIntegral v⟩
  have hdTu : d ∈ (T : Set _).pi u := by
    intro v hv
    have hv' : v ∈ T :=
      Finset.mem_coe.mp hv
    let vt : T := ⟨v, hv'⟩
    have hmv : m v = n vt := by
      simp [m, exponent, hv', vt]
    have hav :
        a v ∈ localHigherUnitGroup v (n vt) := by
      simpa only [hmv] using ha' v
    obtain ⟨z, hzu, hza⟩ := hn vt hav
    have hzd : z = d v :=
      Subtype.ext hza
    rwa [← hzd]
  have hdV : d ∈ V :=
    hTu hdTu
  have hsd : s d = a := by
    ext v
    rfl
  change s d ∈ U at hdV
  rwa [hsd] at hdV

def realCompletionContinuousMulEquiv
    (v : InfinitePlace K) (hv : v.IsReal) :
    v.Completion ≃ₜ* ℝ where
  __ :=
    (InfinitePlace.Completion.ringEquivRealOfIsReal hv).toMulEquiv
  continuous_toFun :=
    (InfinitePlace.Completion.isometryEquivRealOfIsReal hv).continuous
  continuous_invFun :=
    (InfinitePlace.Completion.isometryEquivRealOfIsReal hv).symm.continuous

def complexCompletionContinuousMulEquiv
    (v : InfinitePlace K) (hv : v.IsComplex) :
    v.Completion ≃ₜ* ℂ where
  __ :=
    (InfinitePlace.Completion.ringEquivComplexOfIsComplex hv).toMulEquiv
  continuous_toFun :=
    (InfinitePlace.Completion.isometryEquivComplexOfIsComplex hv).continuous
  continuous_invFun :=
    (InfinitePlace.Completion.isometryEquivComplexOfIsComplex hv).symm.continuous

def positiveRealUnit (x : Set.Ioi (0 : ℝ)) : ℝˣ :=
  Units.mk0 x.1 x.2.ne'

theorem continuous_positiveRealUnit :
    Continuous positiveRealUnit := by
  apply Units.continuous_iff.mpr
  constructor
  · change Continuous
      (fun x : Set.Ioi (0 : ℝ) ↦ (x : ℝ))
    exact continuous_subtype_val
  · change Continuous
      (fun x : Set.Ioi (0 : ℝ) ↦ ((x : ℝ)⁻¹))
    exact continuous_subtype_val.inv₀
      (fun x : Set.Ioi (0 : ℝ) ↦ x.2.ne')

omit [NumberField K] in

theorem isConnected_infinitePositiveSubgroup
    (v : InfinitePlace K) :
    IsConnected
      ((infinitePositiveSubgroup v : Subgroup v.Completionˣ) :
        Set v.Completionˣ) := by
  rw [isConnected_iff_connectedSpace]
  by_cases hv : v.IsReal
  · let e : v.Completionˣ ≃ₜ* ℝˣ :=
      Units.mapContinuousMulEquiv
        (realCompletionContinuousMulEquiv v hv)
    let f : Set.Ioi (0 : ℝ) → infinitePositiveSubgroup v :=
      fun x ↦
        ⟨e.symm (positiveRealUnit x), by
          apply (mem_infinitePositiveSubgroup_iff v _).2
          intro hv'
          have heq : hv' = hv :=
            Subsingleton.elim _ _
          subst hv'
          change
            0 < ((e (e.symm (positiveRealUnit x)) : ℝˣ) : ℝ)
          rw [e.apply_symm_apply]
          exact x.2⟩
    let : ConnectedSpace (Set.Ioi (0 : ℝ)) :=
      isConnected_iff_connectedSpace.mp isConnected_Ioi
    apply Function.Surjective.connectedSpace (f := f)
    · intro z
      have hzpos :
          0 < ((e z.1 : ℝˣ) : ℝ) := by
        change 0 <
          InfinitePlace.Completion.extensionEmbeddingOfIsReal
            hv (z.1 : v.Completion)
        exact
          ((mem_infinitePositiveSubgroup_iff v z.1).1 z.2 hv)
      let x : Set.Ioi (0 : ℝ) :=
        ⟨((e z.1 : ℝˣ) : ℝ), hzpos⟩
      refine ⟨x, ?_⟩
      apply Subtype.ext
      change e.symm (positiveRealUnit x) = z.1
      apply e.injective
      simp [x, positiveRealUnit]
    · apply continuous_induced_rng.mpr
      exact e.symm.continuous.comp continuous_positiveRealUnit
  · have hvc : v.IsComplex :=
      InfinitePlace.not_isReal_iff_isComplex.mp hv
    let e : v.Completionˣ ≃ₜ* ℂˣ :=
      Units.mapContinuousMulEquiv
        (complexCompletionContinuousMulEquiv v hvc)
    let f : ℂˣ → infinitePositiveSubgroup v :=
      fun x ↦
        ⟨e.symm x, by
          apply (mem_infinitePositiveSubgroup_iff v _).2
          intro hv'
          exact (hv hv').elim⟩
    apply Function.Surjective.connectedSpace (f := f)
    · intro z
      refine ⟨e z.1, ?_⟩
      apply Subtype.ext
      exact e.symm_apply_apply z.1
    · apply continuous_induced_rng.mpr
      exact e.symm.continuous

omit [NumberField K] in

theorem isConnected_narrowInfiniteCongruenceSubgroup :
    IsConnected
      ((narrowInfiniteCongruenceSubgroup (K := K) :
        Subgroup (InfiniteIdeleGroup K)) :
          Set (InfiniteIdeleGroup K)) := by
  rw [isConnected_iff_connectedSpace]
  let (v : InfinitePlace K) :
      ConnectedSpace (infinitePositiveSubgroup v) :=
    isConnected_iff_connectedSpace.mp
      (isConnected_infinitePositiveSubgroup v)
  let f :
      (∀ v : InfinitePlace K, infinitePositiveSubgroup v) →
        narrowInfiniteCongruenceSubgroup (K := K) :=
    fun x ↦
      ⟨ContinuousMulEquiv.piUnits.symm
          (fun v ↦ (x v : v.Completionˣ)), by
        apply (mem_narrowInfiniteCongruenceSubgroup_iff _).2
        intro v
        exact (x v).2⟩
  apply Function.Surjective.connectedSpace (f := f)
  · intro a
    let x : ∀ v : InfinitePlace K, infinitePositiveSubgroup v :=
      fun v ↦
        ⟨ContinuousMulEquiv.piUnits a.1 v,
          (mem_narrowInfiniteCongruenceSubgroup_iff a.1).1 a.2 v⟩
    refine ⟨x, ?_⟩
    apply Subtype.ext
    change ContinuousMulEquiv.piUnits.symm
        (fun v ↦ (x v : v.Completionˣ)) = a.1
    apply ContinuousMulEquiv.piUnits.injective
    simp [x]
  · apply continuous_induced_rng.mpr
    apply ContinuousMulEquiv.piUnits.symm.continuous.comp
    exact continuous_pi fun v ↦
      continuous_subtype_val.comp (continuous_apply v)

def realPlaceSign
    (v : {w : InfinitePlace K // w.IsReal}) :
    v.1.Completionˣ →* SignTypeˣ :=
  (Units.map signHom.toMonoidHom).comp
    (Units.map
      (InfinitePlace.Completion.extensionEmbeddingOfIsReal
        v.2).toMonoidHom)

def infiniteSign :
    InfiniteIdeleGroup K →*
      ((v : {w : InfinitePlace K // w.IsReal}) → SignTypeˣ) :=
  MonoidHom.pi fun v ↦
    (realPlaceSign v).comp (InfiniteIdeleGroup.component v.1)

omit [NumberField K] in

theorem infiniteSign_ker_eq_narrowInfiniteCongruenceSubgroup :
    (infiniteSign (K := K)).ker =
      narrowInfiniteCongruenceSubgroup (K := K) := by
  ext a
  constructor
  · intro ha
    have ha' : infiniteSign (K := K) a = 1 :=
      MonoidHom.mem_ker.mp ha
    apply (mem_narrowInfiniteCongruenceSubgroup_iff a).2
    intro v
    apply (mem_infinitePositiveSubgroup_iff v
      (ContinuousMulEquiv.piUnits a v)).2
    intro hv
    have hsign :=
      congrArg Units.val (congrFun ha' ⟨v, hv⟩)
    change
      SignType.sign
          (InfinitePlace.Completion.extensionEmbeddingOfIsReal hv
            ((InfiniteIdeleGroup.component v a :
              v.Completionˣ) : v.Completion)) =
        1 at hsign
    exact sign_eq_one_iff.mp hsign
  · intro ha
    apply MonoidHom.mem_ker.mpr
    funext v
    apply Units.ext
    change
      SignType.sign
          (InfinitePlace.Completion.extensionEmbeddingOfIsReal v.2
            ((InfiniteIdeleGroup.component v.1 a :
              v.1.Completionˣ) : v.1.Completion)) =
        1
    rw [sign_eq_one_iff]
    exact
      ((mem_narrowInfiniteCongruenceSubgroup_iff a).1 ha v.1) v.2

instance narrowInfiniteCongruenceSubgroupFiniteIndex :
    (narrowInfiniteCongruenceSubgroup (K := K)).FiniteIndex := by
  rw [← infiniteSign_ker_eq_narrowInfiniteCongruenceSubgroup (K := K)]
  exact Subgroup.finiteIndex_ker (infiniteSign (K := K))

instance Modulus.infiniteCongruenceSubgroupFiniteIndex
    (m : Modulus K) :
    m.infiniteCongruenceSubgroup.FiniteIndex := by
  apply Subgroup.finiteIndex_of_le
    (H := narrowInfiniteCongruenceSubgroup (K := K))
    (K := m.infiniteCongruenceSubgroup)
  intro a ha
  rw [Modulus.mem_infiniteCongruenceSubgroup_iff]
  intro v _
  exact (mem_narrowInfiniteCongruenceSubgroup_iff a).1 ha v.1

theorem finiteCongruenceSubgroup_le_integralSubgroup
    (m : FiniteModulus K) :
    finiteCongruenceSubgroup m ≤
      FiniteIdeleGroup.integralSubgroup (K := K) := by
  intro a ha v
  exact localHigherUnitGroup_le_finiteLocalUnits v (m v) (ha v)

instance finiteCongruenceSubgroupFiniteRelIndex
    (m : FiniteModulus K) :
    (finiteCongruenceSubgroup m).IsFiniteRelIndex
      (FiniteIdeleGroup.integralSubgroup (K := K)) := by
  rw [Subgroup.isFiniteRelIndex_iff_finiteIndex]
  let U := FiniteIdeleGroup.integralSubgroup (K := K)
  let J := finiteCongruenceSubgroup m
  have hJU : J ≤ U :=
    finiteCongruenceSubgroup_le_integralSubgroup m
  let J' : Subgroup U := J.subgroupOf U
  have : CompactSpace U :=
    isCompact_iff_compactSpace.mp
      (FiniteIdeleGroup.isCompact_integralSubgroup (K := K))
  have hJOpen : IsOpen (J' : Set U) := by
    exact Subgroup.subgroupOf_isOpen U J
      (isOpen_finiteCongruenceSubgroup m)
  have : Finite (U ⧸ J') :=
    J'.quotient_finite_of_isOpen hJOpen
  exact Subgroup.finiteIndex_of_finite_quotient

theorem finiteCongruenceSubgroup_antitone
    {m n : FiniteModulus K} (hmn : m ≤ n) :
    finiteCongruenceSubgroup n ≤ finiteCongruenceSubgroup m := by
  intro a ha
  rw [mem_finiteCongruenceSubgroup_iff] at ha ⊢
  intro v
  exact localHigherUnitGroup_antitone v (hmn v) (ha v)

theorem Modulus.infiniteCongruenceSubgroup_antitone
    {m n : Modulus K} (hmn : m ≤ n) :
    n.infiniteCongruenceSubgroup ≤ m.infiniteCongruenceSubgroup := by
  intro a ha
  rw [Modulus.mem_infiniteCongruenceSubgroup_iff] at ha ⊢
  intro v hv
  exact ha v (hmn.2 hv)

theorem Modulus.ideleCongruenceSubgroup_antitone
    {m n : Modulus K} (hmn : m ≤ n) :
    n.ideleCongruenceSubgroup ≤ m.ideleCongruenceSubgroup := by
  intro a ha
  rw [Modulus.mem_ideleCongruenceSubgroup_iff] at ha ⊢
  exact ⟨Modulus.infiniteCongruenceSubgroup_antitone hmn ha.1,
    finiteCongruenceSubgroup_antitone hmn.1 ha.2⟩

theorem Modulus.congruenceSubgroup_antitone
    {m n : Modulus K} (hmn : m ≤ n) :
    n.congruenceSubgroup ≤ m.congruenceSubgroup := by
  unfold Modulus.congruenceSubgroup
  apply Subgroup.map_mono
  exact sup_le
    ((Modulus.ideleCongruenceSubgroup_antitone hmn).trans le_sup_left)
    le_sup_right

def integralIdeleEquiv :
    IdeleGroup.integralAtFinitePlaces (K := K) ≃*
      InfiniteIdeleGroup K ×
        FiniteIdeleGroup.integralSubgroup (K := K) where
  toFun a := (a.1.1, ⟨a.1.2, a.2⟩)
  invFun a := ⟨(a.1, a.2.1), a.2.2⟩
  left_inv a := by
    apply Subtype.ext
    rfl
  right_inv a := rfl
  map_mul' a b := rfl

theorem map_ideleCongruenceSubgroup_subgroupOf_integral (m : Modulus K) :
    ((m.ideleCongruenceSubgroup).subgroupOf
      (IdeleGroup.integralAtFinitePlaces (K := K))).map
        (integralIdeleEquiv (K := K)).toMonoidHom =
      m.infiniteCongruenceSubgroup.prod
        ((finiteCongruenceSubgroup m.finitePart).subgroupOf
          (FiniteIdeleGroup.integralSubgroup (K := K))) := by
  ext a
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨hx.1, hx.2⟩
  · rintro ⟨ha, hb⟩
    refine ⟨⟨(a.1, a.2.1), a.2.2⟩, ⟨ha, hb⟩, rfl⟩

instance ideleCongruenceSubgroupFiniteRelIndex
    (m : Modulus K) :
    m.ideleCongruenceSubgroup.IsFiniteRelIndex
      (IdeleGroup.integralAtFinitePlaces (K := K)) := by
  rw [Subgroup.isFiniteRelIndex_iff_finiteIndex,
    Subgroup.finiteIndex_iff]
  rw [← Subgroup.index_map_equiv
      ((m.ideleCongruenceSubgroup).subgroupOf
        (IdeleGroup.integralAtFinitePlaces (K := K)))
      (integralIdeleEquiv (K := K))]
  change
    (((m.ideleCongruenceSubgroup).subgroupOf
      (IdeleGroup.integralAtFinitePlaces (K := K))).map
        (integralIdeleEquiv (K := K)).toMonoidHom).index ≠ 0
  rw [map_ideleCongruenceSubgroup_subgroupOf_integral]
  let :
      ((finiteCongruenceSubgroup m.finitePart).subgroupOf
        (FiniteIdeleGroup.integralSubgroup (K := K))).FiniteIndex :=
    Subgroup.IsFiniteRelIndex.to_finiteIndex_subgroupOf
  rw [Subgroup.index_prod]
  exact mul_ne_zero
    (Subgroup.FiniteIndex.index_ne_zero :
      m.infiniteCongruenceSubgroup.index ≠ 0)
    (Subgroup.FiniteIndex.index_ne_zero :
      ((finiteCongruenceSubgroup m.finitePart).subgroupOf
        (FiniteIdeleGroup.integralSubgroup (K := K))).index ≠ 0)

instance ordinaryIdealClassSubgroupFiniteIndex :
    (IdeleGroup.integralAtFinitePlaces (K := K) ⊔
      IdeleGroup.principalSubgroup K).FiniteIndex := by
  let : Finite
      (IdeleGroup K ⧸
        (IdeleGroup.integralAtFinitePlaces (K := K) ⊔
          IdeleGroup.principalSubgroup K)) :=
    Finite.of_equiv (ClassGroup (𝓞 K))
    (IdeleGroup.quotientIntegralSupPrincipalEquiv
      (K := K)).symm.toEquiv
  exact Subgroup.finiteIndex_of_finite_quotient

instance ideleCongruenceSupPrincipalFiniteIndex
    (m : Modulus K) :
    (m.ideleCongruenceSubgroup ⊔
      IdeleGroup.principalSubgroup K).FiniteIndex := by
  let J := m.ideleCongruenceSubgroup
  let P := IdeleGroup.principalSubgroup K
  let U := IdeleGroup.integralAtFinitePlaces (K := K)
  let H := J ⊔ P
  let V := U ⊔ P
  have hJU : J ≤ U := by
    intro a ha
    exact finiteCongruenceSubgroup_le_integralSubgroup m.finitePart ha.2
  have hHV : H ≤ V :=
    sup_le (hJU.trans le_sup_left) le_sup_right
  have hJUfinite : J.IsFiniteRelIndex U :=
    ideleCongruenceSubgroupFiniteRelIndex m
  have hHUfinite : H.IsFiniteRelIndex U :=
    Subgroup.isFiniteRelIndex_of_le_left U le_sup_left
  have hsup : U ⊔ H = V := by
    dsimp only [H, V]
    calc
      U ⊔ (J ⊔ P) = (U ⊔ J) ⊔ P := (sup_assoc U J P).symm
      _ = U ⊔ P := by rw [sup_eq_left.mpr hJU]
  have hrel : H.relIndex V ≠ 0 := by
    rw [← hsup, Subgroup.relIndex_sup_right]
    exact Subgroup.relIndex_ne_zero
  have hVindex : V.index ≠ 0 :=
    Subgroup.FiniteIndex.index_ne_zero
  change H.FiniteIndex
  rw [Subgroup.finiteIndex_iff,
    ← Subgroup.relIndex_mul_index hHV]
  exact mul_ne_zero hrel hVindex

theorem isOpen_congruenceSubgroup (m : Modulus K) :
    IsOpen
      ((m.congruenceSubgroup :
        Subgroup (IdeleClassGroup K)) :
          Set (IdeleClassGroup K)) := by
  let J := m.ideleCongruenceSubgroup
  let P := IdeleGroup.principalSubgroup K
  have hsupOpen : IsOpen ((J ⊔ P : Subgroup (IdeleGroup K)) :
      Set (IdeleGroup K)) :=
    Subgroup.isOpen_mono le_sup_left
      (isOpen_ideleCongruenceSubgroup m)
  rw [Modulus.congruenceSubgroup, Subgroup.coe_map]
  exact QuotientGroup.isOpenMap_coe _ hsupOpen

theorem isClosed_congruenceSubgroup (m : Modulus K) :
    IsClosed
      ((m.congruenceSubgroup :
        Subgroup (IdeleClassGroup K)) :
          Set (IdeleClassGroup K)) :=
  (m.congruenceSubgroup).isClosed_of_isOpen
    (isOpen_congruenceSubgroup m)

instance congruenceSubgroupFiniteIndex (m : Modulus K) :
    m.congruenceSubgroup.FiniteIndex := by
  let : Finite (RayClassGroup m) :=
    Finite.of_equiv
    (IdeleGroup K ⧸
      (m.ideleCongruenceSubgroup ⊔
        IdeleGroup.principalSubgroup K))
    (rayClassGroupEquivIdeleQuotient m).symm.toEquiv
  exact Subgroup.finiteIndex_of_finite_quotient

theorem narrowInfiniteCongruenceSubgroup_mapsTo_openSubgroup
    (H : Subgroup (IdeleClassGroup K))
    (hH : IsOpen (H : Set (IdeleClassGroup K)))
    {a : InfiniteIdeleGroup K}
    (ha : a ∈ narrowInfiniteCongruenceSubgroup (K := K)) :
    (((a, (1 : FiniteIdeleGroup K)) : IdeleGroup K) :
      IdeleClassGroup K) ∈ H := by
  let : ConnectedSpace
      (narrowInfiniteCongruenceSubgroup (K := K)) :=
    isConnected_iff_connectedSpace.mp
      isConnected_narrowInfiniteCongruenceSubgroup
  let f :
      narrowInfiniteCongruenceSubgroup (K := K) →
        IdeleClassGroup K :=
    fun x ↦
      (((x.1, (1 : FiniteIdeleGroup K)) : IdeleGroup K) :
        IdeleClassGroup K)
  have hf : Continuous f := by
    apply QuotientGroup.continuous_mk.comp
    exact continuous_subtype_val.prodMk continuous_const
  have hf_one : f 1 = 1 := by
    change
      ((QuotientGroup.mk'
        (IdeleGroup.principalSubgroup K))
          ((1 : InfiniteIdeleGroup K),
            (1 : FiniteIdeleGroup K))) = 1
    exact map_one _
  have hinter :
      (Set.range f ∩ (H : Set (IdeleClassGroup K))).Nonempty := by
    refine ⟨1, ?_, H.one_mem⟩
    exact ⟨1, hf_one⟩
  have hsubset : Set.range f ⊆ (H : Set (IdeleClassGroup K)) :=
    (isConnected_range hf).isPreconnected.subset_isClopen
      ⟨H.isClosed_of_isOpen hH, hH⟩ hinter
  exact hsubset ⟨⟨a, ha⟩, rfl⟩

theorem exists_congruenceSubgroup_le_of_isOpen
    (H : Subgroup (IdeleClassGroup K))
    (hH : IsOpen (H : Set (IdeleClassGroup K))) :
    ∃ m : Modulus K, m.congruenceSubgroup ≤ H := by
  let P := IdeleGroup.principalSubgroup K
  let q : IdeleGroup K →* IdeleClassGroup K :=
    QuotientGroup.mk' P
  let g : FiniteIdeleGroup K → IdeleClassGroup K :=
    fun b ↦ q ((1 : InfiniteIdeleGroup K), b)
  let U : Set (FiniteIdeleGroup K) := g ⁻¹' (H : Set _)
  have hq : Continuous q :=
    QuotientGroup.continuous_mk
  have hg : Continuous g := by
    exact hq.comp (continuous_const.prodMk continuous_id)
  have hUopen : IsOpen U :=
    hH.preimage hg
  have hUone : (1 : FiniteIdeleGroup K) ∈ U := by
    change g 1 ∈ H
    have hg_one : g 1 = 1 := by
      change q
          ((1 : InfiniteIdeleGroup K),
            (1 : FiniteIdeleGroup K)) = 1
      exact map_one q
    rw [hg_one]
    exact H.one_mem
  obtain ⟨f, hf⟩ :=
    exists_finiteCongruenceSubgroup_subset hUopen hUone
  let m : Modulus K := Modulus.narrowOfFinite f
  have hJ :
      m.ideleCongruenceSubgroup ≤ Subgroup.comap q H := by
    intro x hx
    have hx' := (Modulus.mem_ideleCongruenceSubgroup_iff m x).1 hx
    have hinf :
        q (x.1, (1 : FiniteIdeleGroup K)) ∈ H := by
      apply narrowInfiniteCongruenceSubgroup_mapsTo_openSubgroup H hH
      rw [← Modulus.infiniteCongruenceSubgroup_narrowOfFinite f]
      simpa [m] using hx'.1
    have hfin :
        q ((1 : InfiniteIdeleGroup K), x.2) ∈ H := by
      have hfinite : x.2 ∈ finiteCongruenceSubgroup f := by
        simpa [m] using hx'.2
      have := hf hfinite
      change g x.2 ∈ H at this
      exact this
    have hmul := H.mul_mem hinf hfin
    have hqx :
        q x =
          q (x.1, (1 : FiniteIdeleGroup K)) *
            q ((1 : InfiniteIdeleGroup K), x.2) := by
      rw [← map_mul]
      apply congrArg q
      apply Prod.ext
      · exact (mul_one x.1).symm
      · exact (one_mul x.2).symm
    rw [← hqx] at hmul
    exact hmul
  refine ⟨m, ?_⟩
  rw [Modulus.congruenceSubgroup, Subgroup.map_le_iff_le_comap]
  apply sup_le
  · exact hJ
  · intro x hx
    change q x ∈ H
    have hxone : q x = 1 := by
      exact QuotientGroup.eq_one_iff x |>.2 hx
    rw [hxone]
    exact H.one_mem

noncomputable def chosenModulusInside
    (H : Subgroup (IdeleClassGroup K))
    (hH : IsOpen (H : Set (IdeleClassGroup K))) :
    Modulus K :=
  Classical.choose
    (exists_congruenceSubgroup_le_of_isOpen H hH)

theorem chosenModulusInside_spec
    (H : Subgroup (IdeleClassGroup K))
    (hH : IsOpen (H : Set (IdeleClassGroup K))) :
    (chosenModulusInside H hH).congruenceSubgroup ≤ H :=
  Classical.choose_spec
    (exists_congruenceSubgroup_le_of_isOpen H hH)

noncomputable def modulusInsideClosedFiniteIndex
    (H : Subgroup (IdeleClassGroup K))
    (hclosed : IsClosed (H : Set (IdeleClassGroup K)))
    [H.FiniteIndex] :
    Modulus K :=
  chosenModulusInside H
    (H.isOpen_of_isClosed_of_finiteIndex hclosed)

theorem modulusInsideClosedFiniteIndex_spec
    (H : Subgroup (IdeleClassGroup K))
    (hclosed : IsClosed (H : Set (IdeleClassGroup K)))
    [H.FiniteIndex] :
    (modulusInsideClosedFiniteIndex H hclosed).congruenceSubgroup ≤ H :=
  chosenModulusInside_spec H
    (H.isOpen_of_isClosed_of_finiteIndex hclosed)

theorem isClosed_and_finiteIndex_iff_exists_congruenceSubgroup_le
    (H : Subgroup (IdeleClassGroup K)) :
    (IsClosed (H : Set (IdeleClassGroup K)) ∧ H.FiniteIndex) ↔
      ∃ m : Modulus K, m.congruenceSubgroup ≤ H := by
  constructor
  · rintro ⟨hHclosed, hHfinite⟩
    let : H.FiniteIndex := hHfinite
    exact exists_congruenceSubgroup_le_of_isOpen H
      (H.isOpen_of_isClosed_of_finiteIndex hHclosed)
  · rintro ⟨m, hm⟩
    have hHopen : IsOpen (H : Set (IdeleClassGroup K)) :=
      Subgroup.isOpen_mono hm (isOpen_congruenceSubgroup m)
    have : H.FiniteIndex :=
      Subgroup.finiteIndex_of_le hm
    exact ⟨H.isClosed_of_isOpen hHopen, inferInstance⟩

end RayClass
end
end


-- ClassFieldTheory.LubinTate.FormalModule.Reduction
section
noncomputable section

universe u v w

namespace LubinTate
namespace SameUniformizer

open LocalFieldTheory.DiscreteValuationField

theorem mvPowerSeries_expand_natCard
    {k : Type u} [Field k] [Finite k]
    {σ : Type w} [Finite σ] (f : MvPowerSeries σ k) :
    MvPowerSeries.expand (Nat.card k) (Nat.ne_of_gt Nat.card_pos) f =
      f ^ Nat.card k := by
  let : Fintype k := Fintype.ofFinite k
  obtain ⟨p, hp⟩ := CharP.exists k
  rcases FiniteField.card k p with ⟨⟨n, npos⟩, ⟨hpprime, hn⟩⟩
  let : Fact p.Prime := ⟨hpprime⟩
  have hncard : Fintype.card k = p ^ n := by
    simpa using hn
  have hn' : Nat.card k = p ^ n := by
    simpa only [Nat.card_eq_fintype_card] using hncard
  have hpow :
      MvPowerSeries.expand (p ^ n) (pow_ne_zero n hpprime.ne_zero) f =
        f ^ (p ^ n) := by
    rw [← MvPowerSeries.map_iterateFrobenius_expand,
      iterateFrobenius_eq_pow, FiniteField.frobenius_pow hncard,
      RingHom.one_def, MvPowerSeries.map_id]
    · rfl
    · exact hpprime.ne_zero
  simpa only [hn'] using hpow

variable {K : Type u} [Field K]
variable {F : LocalField.{u, v} K} {π : F.valuationSubring}
variable {σ : Type w} [Fintype σ]

omit [Fintype σ] in

theorem map_inVariable (e : LubinTateSeries F π) (i : σ) :
    MvPowerSeries.map F.residueMap (inVariable e i) =
      (MvPowerSeries.X i : MvPowerSeries σ F.residueField) ^
        Nat.card F.residueField := by
  have hX : PowerSeries.HasSubst
      (MvPowerSeries.X i : MvPowerSeries σ F.valuationSubring) :=
    PowerSeries.HasSubst.X i
  have hXbar : PowerSeries.HasSubst
      (MvPowerSeries.X i : MvPowerSeries σ F.residueField) :=
    PowerSeries.HasSubst.X i
  rw [inVariable, PowerSeries.map_subst hX e.toPowerSeries,
    e.map_residue_eq_frobenius, MvPowerSeries.map_X,
    PowerSeries.subst_pow hXbar, PowerSeries.subst_X hXbar]

theorem map_subst_lubinTateSeries
    (e : LubinTateSeries F π)
    {H : MvPowerSeries σ F.valuationSubring}
    {L : σ → F.valuationSubring} (hH : HasLinearTerm H L) :
    MvPowerSeries.map F.residueMap
        (PowerSeries.subst H e.toPowerSeries) =
      (MvPowerSeries.map F.residueMap H) ^
        Nat.card F.residueField := by
  have hmap : PowerSeries.HasSubst
      (MvPowerSeries.map F.residueMap H) :=
    PowerSeries.HasSubst.of_constantCoeff_zero (by
      simp [hH.constantCoeff_eq_zero])
  rw [PowerSeries.map_subst hH.hasSubst e.toPowerSeries,
    e.map_residue_eq_frobenius, PowerSeries.subst_pow hmap,
    PowerSeries.subst_X hmap]

theorem map_subst_inVariables
    (ebar : LubinTateSeries F π)
    (H : MvPowerSeries σ F.valuationSubring) :
    MvPowerSeries.map F.residueMap
        (MvPowerSeries.subst
          (fun i : σ ↦ inVariable ebar i) H) =
      MvPowerSeries.expand (Nat.card F.residueField)
        (Nat.ne_of_gt Nat.card_pos)
        (MvPowerSeries.map F.residueMap H) := by
  rw [MvPowerSeries.map_subst (inVariable_hasSubst ebar) H]
  simp_rw [map_inVariable]
  rw [MvPowerSeries.expand, MvPowerSeries.substAlgHom_apply]

theorem map_defect_eq_zero
    (e ebar : LubinTateSeries F π)
    {H : MvPowerSeries σ F.valuationSubring}
    {L : σ → F.valuationSubring} (hH : HasLinearTerm H L) :
    MvPowerSeries.map F.residueMap (defect e ebar H) = 0 := by
  rw [defect, map_sub, map_subst_lubinTateSeries e hH,
    map_subst_inVariables ebar H,
    mvPowerSeries_expand_natCard]
  exact sub_self _

theorem uniformizer_dvd_coeff_defect
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (e ebar : LubinTateSeries F π)
    {H : MvPowerSeries σ F.valuationSubring}
    {L : σ → F.valuationSubring} (hH : HasLinearTerm H L)
    (d : σ →₀ ℕ) :
    π ∣ MvPowerSeries.coeff d (defect e ebar H) := by
  apply uniformizer_dvd_of_residueMap_eq_zero hπ
  have hcoeff := congrArg (MvPowerSeries.coeff d)
    (map_defect_eq_zero e ebar hH)
  simpa using hcoeff

end SameUniformizer
end LubinTate

end
end


-- ValuedFieldTheory.LocalField.DiscreteValuationField.RamificationAddVal
section
noncomputable section

universe u v w x

namespace LocalFieldTheory.DiscreteValuationField
open ValuationTheory.DiscreteValuationField
namespace ValuedExtension
open ValuationTheory.DiscreteValuationField.ValuedExtension

variable {K : Type u} {L : Type w} [Field K] [Field L]
variable [Algebra K L]
variable (base : CompleteDVF.{u, v} K) (target : CompleteDVF.{w, x} L)
variable [base.valuation.HasExtension target.valuation]

theorem addVal_integerMap_eq_ramificationIndex_nsmul
    (a : base.valuationSubring) :
    IsDiscreteValuationRing.addVal target.valuationSubring
        (integerMap base.toDVF target.toDVF a) =
      ramificationIndex base.toDVF target.toDVF •
        IsDiscreteValuationRing.addVal base.valuationSubring a := by
  let e := ramificationIndex base.toDVF target.toDVF
  have he_ne : e ≠ 0 := by
    intro he
    have hle :=
      maximalIdeal_map_integerMap_le base.toDVF target.toDVF
    have hmap :=
      maximalIdeal_map_eq_target_maximalIdeal_pow_ramificationIndex
        base target
    rw [show ramificationIndex base.toDVF target.toDVF = e from rfl,
      he, pow_zero] at hmap
    rw [hmap] at hle
    have hle_top :
        (⊤ : Ideal target.valuationSubring) ≤
          IsLocalRing.maximalIdeal target.valuationSubring := by
      simpa only [Ideal.one_eq_top] using hle
    exact
      (IsLocalRing.maximalIdeal.isMaximal
        target.valuationSubring).ne_top (top_unique hle_top)
  by_cases ha : a = 0
  · subst a
    have he_coe_ne : (e : ℕ∞) ≠ 0 := by
      exact_mod_cast he_ne
    rw [map_zero, IsDiscreteValuationRing.addVal_zero,
      IsDiscreteValuationRing.addVal_zero, nsmul_eq_mul,
      ENat.mul_top he_coe_ne]
  obtain ⟨pi, hpi⟩ :=
    IsDiscreteValuationRing.exists_irreducible base.valuationSubring
  obtain ⟨varpi, hvarpi⟩ :=
    IsDiscreteValuationRing.exists_irreducible target.valuationSubring
  obtain ⟨m, unit, ha_decomp⟩ :=
    IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha hpi
  have hspan :
      Ideal.span
          ({integerMap base.toDVF target.toDVF pi} :
            Set target.valuationSubring) =
        Ideal.span ({varpi ^ e} : Set target.valuationSubring) := by
    calc
      Ideal.span
          ({integerMap base.toDVF target.toDVF pi} :
            Set target.valuationSubring) =
          Ideal.map (integerMap base.toDVF target.toDVF)
            (Ideal.span ({pi} : Set base.valuationSubring)) := by
              rw [Ideal.map_span, Set.image_singleton]
      _ = Ideal.map (integerMap base.toDVF target.toDVF)
          base.maximalIdeal := by
            rw [show base.maximalIdeal =
                IsLocalRing.maximalIdeal base.valuationSubring from rfl,
              hpi.maximalIdeal_eq]
      _ = target.maximalIdeal ^ e := by
            exact
              maximalIdeal_map_eq_target_maximalIdeal_pow_ramificationIndex
                base target
      _ = Ideal.span ({varpi ^ e} : Set target.valuationSubring) := by
            rw [show target.maximalIdeal =
                IsLocalRing.maximalIdeal target.valuationSubring from rfl,
              hvarpi.maximalIdeal_eq, Ideal.span_singleton_pow]
  have hmap_uniformizer :
      IsDiscreteValuationRing.addVal target.valuationSubring
          (integerMap base.toDVF target.toDVF pi) =
        (e : ℕ∞) := by
    calc
      IsDiscreteValuationRing.addVal target.valuationSubring
          (integerMap base.toDVF target.toDVF pi) =
          IsDiscreteValuationRing.addVal target.valuationSubring
            (varpi ^ e) :=
        (IsDiscreteValuationRing.addVal_eq_iff_associated _ _).2
          (Ideal.span_singleton_eq_span_singleton.mp hspan)
      _ = (e : ℕ∞) := hvarpi.addVal_pow e
  rw [ha_decomp, map_mul, map_pow,
    IsDiscreteValuationRing.addVal_mul,
    IsDiscreteValuationRing.addVal_pow, hmap_uniformizer,
    IsDiscreteValuationRing.addVal_def
      ((unit : base.valuationSubring) * pi ^ m)
      unit hpi m rfl]
  have hmap_unit :
      IsDiscreteValuationRing.addVal target.valuationSubring
          (integerMap base.toDVF target.toDVF
            (unit : base.valuationSubring)) = 0 := by
    exact
      IsDiscreteValuationRing.addVal_eq_zero_iff.mpr
        ((unit.isUnit : IsUnit (unit : base.valuationSubring)).map
          (integerMap base.toDVF target.toDVF))
  rw [hmap_unit, zero_add]
  simp [e, nsmul_eq_mul, mul_comm]

theorem addVal_integerMap_eq_ramificationIndex_of_irreducible
    {a : base.valuationSubring} (ha : Irreducible a) :
    IsDiscreteValuationRing.addVal target.valuationSubring
        (integerMap base.toDVF target.toDVF a) =
      (ramificationIndex base.toDVF target.toDVF : ℕ∞) := by
  rw [addVal_integerMap_eq_ramificationIndex_nsmul base target a,
    IsDiscreteValuationRing.addVal_uniformizer ha, nsmul_eq_mul, mul_one]

theorem ramificationIndex_eq_one_of_integerMap_uniformizer
    (a : base.valuationSubring)
    (ha : base.valuation.IsUniformizer (a : K))
    (hmap :
      target.valuation.IsUniformizer
        ((integerMap base.toDVF target.toDVF a :
          target.valuationSubring) : L)) :
    ramificationIndex base.toDVF target.toDVF = 1 := by
  have haIrreducible : Irreducible a :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer a).2
      (base.maximalIdeal_eq_span_uniformizer ha)
  have hmapIrreducible :
      Irreducible (integerMap base.toDVF target.toDVF a) :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer
      (integerMap base.toDVF target.toDVF a)).2
      (target.maximalIdeal_eq_span_uniformizer hmap)
  have hadd :=
    addVal_integerMap_eq_ramificationIndex_nsmul base target a
  rw [IsDiscreteValuationRing.addVal_uniformizer hmapIrreducible,
    IsDiscreteValuationRing.addVal_uniformizer haIrreducible,
    nsmul_eq_mul, mul_one] at hadd
  have hcoe :
      (ramificationIndex base.toDVF target.toDVF : ℕ∞) = 1 :=
    hadd.symm
  exact_mod_cast hcoe

end ValuedExtension
end LocalFieldTheory.DiscreteValuationField

end
end


-- ClassFieldTheory.LubinTate.FormalModule.RecursiveCoefficient
section
noncomputable section

universe u v w

namespace LubinTate
namespace SameUniformizer

open LocalFieldTheory.DiscreteValuationField

variable {K : Type u} [Field K]
variable {F : LocalField.{u, v} K} {π : F.valuationSubring}
variable {σ : Type w} [Fintype σ]

noncomputable def normalizedDefectCoefficient
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (e ebar : LubinTateSeries F π)
    {H : MvPowerSeries σ F.valuationSubring}
    {L : σ → F.valuationSubring} (hH : HasLinearTerm H L)
    (d : σ →₀ ℕ) :
    F.valuationSubring :=
  Classical.choose (uniformizer_dvd_coeff_defect hπ e ebar hH d)

theorem uniformizer_mul_normalizedDefectCoefficient
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (e ebar : LubinTateSeries F π)
    {H : MvPowerSeries σ F.valuationSubring}
    {L : σ → F.valuationSubring} (hH : HasLinearTerm H L)
    (d : σ →₀ ℕ) :
    π * normalizedDefectCoefficient hπ e ebar hH d =
      MvPowerSeries.coeff d (defect e ebar H) := by
  exact
    (Classical.choose_spec
      (uniformizer_dvd_coeff_defect hπ e ebar hH d)).symm

noncomputable def correctionCoefficient
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (e ebar : LubinTateSeries F π)
    {H : MvPowerSeries σ F.valuationSubring}
    {L : σ → F.valuationSubring} (hH : HasLinearTerm H L)
    (d : σ →₀ ℕ) (hd : 2 ≤ d.degree) :
    F.valuationSubring :=
  Classical.choose
    (existsUnique_one_sub_uniformizer_pow_mul_eq hπ
      (by omega : d.degree - 1 ≠ 0)
      (-normalizedDefectCoefficient hπ e ebar hH d))

theorem correctionCoefficient_spec
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (e ebar : LubinTateSeries F π)
    {H : MvPowerSeries σ F.valuationSubring}
    {L : σ → F.valuationSubring} (hH : HasLinearTerm H L)
    (d : σ →₀ ℕ) (hd : 2 ≤ d.degree) :
    (1 - π ^ (d.degree - 1)) *
        correctionCoefficient hπ e ebar hH d hd =
      -normalizedDefectCoefficient hπ e ebar hH d := by
  exact
    (Classical.choose_spec
      (existsUnique_one_sub_uniformizer_pow_mul_eq hπ
        (by omega : d.degree - 1 ≠ 0)
        (-normalizedDefectCoefficient hπ e ebar hH d))).1

theorem correctionCoefficient_unique
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (e ebar : LubinTateSeries F π)
    {H : MvPowerSeries σ F.valuationSubring}
    {L : σ → F.valuationSubring} (hH : HasLinearTerm H L)
    (d : σ →₀ ℕ) (hd : 2 ≤ d.degree)
    {c : F.valuationSubring}
    (hc :
      (1 - π ^ (d.degree - 1)) * c =
        -normalizedDefectCoefficient hπ e ebar hH d) :
    c = correctionCoefficient hπ e ebar hH d hd := by
  exact
    (Classical.choose_spec
      (existsUnique_one_sub_uniformizer_pow_mul_eq hπ
        (by omega : d.degree - 1 ≠ 0)
        (-normalizedDefectCoefficient hπ e ebar hH d))).2 c hc

end SameUniformizer
end LubinTate

end
end


-- ValuedFieldTheory.LocalField.DiscreteValuationField.IwasawaIndexing
section
noncomputable section

namespace LocalFieldTheory.DiscreteValuationField

def IwasawaDegree (p : ℕ) := {n : ℕ // 1 ≤ n ∧ Nat.Coprime n p}

abbrev IwasawaIndex (p f : ℕ) := IwasawaDegree p × Fin f

def iwasawaDegreeEmbedding (p : ℕ) (hp : 0 < p) : ℕ ↪ IwasawaDegree p where
  toFun k :=
    ⟨1 + p * k, by
      constructor
      · omega
      · exact (Nat.coprime_add_mul_left_left 1 p k).2 (by simp)⟩
  inj' := by
    intro a b h
    have hv : 1 + p * a = 1 + p * b := congrArg Subtype.val h
    apply Nat.mul_left_cancel hp
    exact Nat.add_left_cancel hv

theorem infinite_iwasawaIndex (p f : ℕ) (hp : 0 < p) (hf : 0 < f) :
    Infinite (IwasawaIndex p f) := by
  let j : ℕ ↪ IwasawaIndex p f :=
    { toFun := fun k => (iwasawaDegreeEmbedding p hp k, ⟨0, hf⟩)
      inj' := by
        intro a b h
        exact (iwasawaDegreeEmbedding p hp).injective
          (congrArg (fun z : IwasawaIndex p f => z.1) h) }
  exact Infinite.of_injective j j.injective

noncomputable def chosenIwasawaIndexEquivNat (p f : ℕ) (hp : 0 < p) (hf : 0 < f) :
    IwasawaIndex p f ≃ ℕ := by
  letI : Infinite (IwasawaIndex p f) := infinite_iwasawaIndex p f hp hf
  letI : Countable (IwasawaDegree p) := by
    unfold IwasawaDegree
    infer_instance
  letI : Countable (IwasawaIndex p f) := by
    change Countable (IwasawaDegree p × Fin f)
    infer_instance
  let d : Denumerable (IwasawaIndex p f) :=
    Classical.choice (nonempty_denumerable (IwasawaIndex p f))
  exact @Denumerable.eqv (IwasawaIndex p f) d

noncomputable def iwasawaPadicIntProductContinuousAddEquivNat
    (p f : ℕ) [Fact p.Prime] (hp : 0 < p) (hf : 0 < f) :
    (IwasawaIndex p f → ℤ_[p]) ≃ₜ+ (ℕ → ℤ_[p]) := by
  let e := chosenIwasawaIndexEquivNat p f hp hf
  exact ContinuousAddEquiv.mk'
    (Homeomorph.piCongrLeft (Y := fun _ : ℕ => ℤ_[p]) e)
    (by
      intro x y
      apply funext
      intro j
      obtain ⟨i, rfl⟩ := e.surjective j
      simp)

end LocalFieldTheory.DiscreteValuationField
end
end

