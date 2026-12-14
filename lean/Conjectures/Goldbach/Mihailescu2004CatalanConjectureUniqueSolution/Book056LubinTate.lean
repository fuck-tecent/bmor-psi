import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book051LocalField
import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book053Ramification

-- ClassFieldTheory.LubinTate.FormalModule.RecursiveIntertwiner
section
noncomputable section

universe u v w

namespace LubinTate
namespace SameUniformizer

open LocalFieldTheory.DiscreteValuationField

variable {K : Type u} [Field K]
variable {F : LocalField.{u, v} K} {pi : F.valuationSubring}
variable {sigma : Type w} [Fintype sigma]

theorem linearForm_hasLinearTerm
    (L : sigma → F.valuationSubring) :
    HasLinearTerm (linearForm L) L := by
  simp [HasLinearTerm]

abbrev Approximation
    (L : sigma → F.valuationSubring) :=
  {H : MvPowerSeries sigma F.valuationSubring // HasLinearTerm H L}

noncomputable def degreeIndexList (m : ℕ) :
    List {d : sigma →₀ ℕ // d.degree = m} :=
  letI : Fintype {d : sigma →₀ ℕ // d.degree = m} :=
    (Finsupp.finite_of_degree_eq m).fintype
  Finset.univ.toList

theorem degreeIndexList_nodup (m : ℕ) :
    (degreeIndexList (sigma := sigma) m).Nodup := by
  classical
  simp [degreeIndexList, Finset.nodup_toList]

theorem mem_degreeIndexList
    (m : ℕ) (d : {d : sigma →₀ ℕ // d.degree = m}) :
    d ∈ degreeIndexList (sigma := sigma) m := by
  classical
  simp [degreeIndexList]

noncomputable def correctionStep
    (hpi : F.toCompleteDVF.valuation.IsUniformizer (pi : K))
    (e ebar : LubinTateSeries F pi)
    {L : sigma → F.valuationSubring}
    {m : ℕ} (hm : 2 ≤ m)
    (H : Approximation (F := F) L)
    (d : {d : sigma →₀ ℕ // d.degree = m}) :
    Approximation (F := F) L := by
  have hd : 2 ≤ d.1.degree := by
    simpa only [d.2] using hm
  exact
    ⟨correctedIntertwiner hpi e ebar H.2 d.1 hd,
      correctedIntertwiner_hasLinearTerm hpi e ebar H.2 d.1 hd⟩

noncomputable def correctList
    (hpi : F.toCompleteDVF.valuation.IsUniformizer (pi : K))
    (e ebar : LubinTateSeries F pi)
    {L : sigma → F.valuationSubring}
    {m : ℕ} (hm : 2 ≤ m)
    (ds : List {d : sigma →₀ ℕ // d.degree = m})
    (H : Approximation (F := F) L) :
    Approximation (F := F) L :=
  ds.foldl (correctionStep hpi e ebar hm) H

theorem coeff_correctionStep_eq_of_degree_lt
    (hpi : F.toCompleteDVF.valuation.IsUniformizer (pi : K))
    (e ebar : LubinTateSeries F pi)
    {L : sigma → F.valuationSubring}
    {m : ℕ} (hm : 2 ≤ m)
    (H : Approximation (F := F) L)
    (d : {d : sigma →₀ ℕ // d.degree = m})
    (q : sigma →₀ ℕ) (hq : q.degree < m) :
    MvPowerSeries.coeff q (correctionStep hpi e ebar hm H d).1 =
      MvPowerSeries.coeff q H.1 := by
  have hqd : q ≠ d.1 := by
    intro h
    have hdegree : q.degree = d.1.degree :=
      congrArg (fun x : sigma →₀ ℕ => x.degree) h
    rw [d.2] at hdegree
    omega
  simp only [correctionStep, correctedIntertwiner,
    monomialCorrection, map_add,
    MvPowerSeries.coeff_monomial_ne hqd, add_zero]

theorem coeff_correctList_eq_of_degree_lt
    (hpi : F.toCompleteDVF.valuation.IsUniformizer (pi : K))
    (e ebar : LubinTateSeries F pi)
    {L : sigma → F.valuationSubring}
    {m : ℕ} (hm : 2 ≤ m)
    (ds : List {d : sigma →₀ ℕ // d.degree = m})
    (H : Approximation (F := F) L)
    (q : sigma →₀ ℕ) (hq : q.degree < m) :
    MvPowerSeries.coeff q (correctList hpi e ebar hm ds H).1 =
      MvPowerSeries.coeff q H.1 := by
  induction ds generalizing H with
  | nil => rfl
  | cons d ds ih =>
      calc
        MvPowerSeries.coeff q
              (correctList hpi e ebar hm (d :: ds) H).1 =
            MvPowerSeries.coeff q
              (correctList hpi e ebar hm ds
                (correctionStep hpi e ebar hm H d)).1 := by
              rfl
        _ = MvPowerSeries.coeff q
              (correctionStep hpi e ebar hm H d).1 :=
          ih (correctionStep hpi e ebar hm H d)
        _ = MvPowerSeries.coeff q H.1 :=
          coeff_correctionStep_eq_of_degree_lt
            hpi e ebar hm H d q hq

theorem coeff_defect_correctionStep_eq_of_ne
    (hpi : F.toCompleteDVF.valuation.IsUniformizer (pi : K))
    (e ebar : LubinTateSeries F pi)
    {L : sigma → F.valuationSubring}
    {m : ℕ} (hm : 2 ≤ m)
    (H : Approximation (F := F) L)
    (q d : {d : sigma →₀ ℕ // d.degree = m})
    (hqd : q ≠ d) :
    MvPowerSeries.coeff q.1
        (defect e ebar (correctionStep hpi e ebar hm H d).1) =
      MvPowerSeries.coeff q.1 (defect e ebar H.1) := by
  have hval : q.1 ≠ d.1 := by
    intro h
    exact hqd (Subtype.ext h)
  change
    MvPowerSeries.coeff q.1
        (defect e ebar
          (H.1 + MvPowerSeries.monomial d.1 _)) =
      MvPowerSeries.coeff q.1 (defect e ebar H.1)
  rw [coeff_defect_add_monomial_eq_of_degree_le
    e ebar H.2 q.1 d.1 (by omega) (by omega)]
  simp [hval]

theorem coeff_defect_correctList_eq_of_not_mem
    (hpi : F.toCompleteDVF.valuation.IsUniformizer (pi : K))
    (e ebar : LubinTateSeries F pi)
    {L : sigma → F.valuationSubring}
    {m : ℕ} (hm : 2 ≤ m)
    (ds : List {d : sigma →₀ ℕ // d.degree = m})
    (H : Approximation (F := F) L)
    (q : {d : sigma →₀ ℕ // d.degree = m})
    (hq : q ∉ ds) :
    MvPowerSeries.coeff q.1
        (defect e ebar (correctList hpi e ebar hm ds H).1) =
      MvPowerSeries.coeff q.1 (defect e ebar H.1) := by
  induction ds generalizing H with
  | nil => rfl
  | cons d ds ih =>
      have hqd : q ≠ d := by
        intro h
        apply hq
        simp [h]
      have hqds : q ∉ ds := by
        intro h
        exact hq (List.mem_cons_of_mem d h)
      calc
        MvPowerSeries.coeff q.1
              (defect e ebar
                (correctList hpi e ebar hm (d :: ds) H).1) =
            MvPowerSeries.coeff q.1
              (defect e ebar
                (correctList hpi e ebar hm ds
                  (correctionStep hpi e ebar hm H d)).1) := by
              rfl
        _ = MvPowerSeries.coeff q.1
              (defect e ebar
                (correctionStep hpi e ebar hm H d).1) :=
          ih (correctionStep hpi e ebar hm H d) hqds
        _ = MvPowerSeries.coeff q.1 (defect e ebar H.1) :=
          coeff_defect_correctionStep_eq_of_ne
            hpi e ebar hm H q d hqd

theorem coeff_defect_correctList_eq_zero_of_mem
    (hpi : F.toCompleteDVF.valuation.IsUniformizer (pi : K))
    (e ebar : LubinTateSeries F pi)
    {L : sigma → F.valuationSubring}
    {m : ℕ} (hm : 2 ≤ m)
    (ds : List {d : sigma →₀ ℕ // d.degree = m})
    (H : Approximation (F := F) L)
    (hds : ds.Nodup)
    (q : {d : sigma →₀ ℕ // d.degree = m})
    (hq : q ∈ ds) :
    MvPowerSeries.coeff q.1
        (defect e ebar (correctList hpi e ebar hm ds H).1) = 0 := by
  induction ds generalizing H with
  | nil => simp at hq
  | cons d ds ih =>
      have hdnot : d ∉ ds := (List.nodup_cons.mp hds).1
      have hds' : ds.Nodup := (List.nodup_cons.mp hds).2
      by_cases hqd : q = d
      · subst q
        calc
          MvPowerSeries.coeff d.1
                (defect e ebar
                  (correctList hpi e ebar hm (d :: ds) H).1) =
              MvPowerSeries.coeff d.1
                (defect e ebar
                  (correctList hpi e ebar hm ds
                    (correctionStep hpi e ebar hm H d)).1) := by
                rfl
          _ = MvPowerSeries.coeff d.1
                (defect e ebar
                  (correctionStep hpi e ebar hm H d).1) :=
            coeff_defect_correctList_eq_of_not_mem
              hpi e ebar hm ds
                (correctionStep hpi e ebar hm H d) d hdnot
          _ = 0 := by
            change
              MvPowerSeries.coeff d.1
                (defect e ebar
                  (correctedIntertwiner hpi e ebar H.2 d.1 _)) = 0
            exact
              coeff_defect_correctedIntertwiner_eq_zero
                hpi e ebar H.2 d.1 (by omega)
      · have hqds : q ∈ ds := by
          exact (List.mem_cons.mp hq).resolve_left hqd
        change
          MvPowerSeries.coeff q.1
              (defect e ebar
                (correctList hpi e ebar hm ds
                  (correctionStep hpi e ebar hm H d)).1) = 0
        exact
          ih (correctionStep hpi e ebar hm H d) hds' hqds

noncomputable def correctDegree
    (hpi : F.toCompleteDVF.valuation.IsUniformizer (pi : K))
    (e ebar : LubinTateSeries F pi)
    {L : sigma → F.valuationSubring}
    (H : Approximation (F := F) L)
    (m : ℕ) (hm : 2 ≤ m) :
    Approximation (F := F) L :=
  correctList hpi e ebar hm (degreeIndexList (sigma := sigma) m) H

theorem coeff_correctDegree_eq_of_degree_lt
    (hpi : F.toCompleteDVF.valuation.IsUniformizer (pi : K))
    (e ebar : LubinTateSeries F pi)
    {L : sigma → F.valuationSubring}
    (H : Approximation (F := F) L)
    (m : ℕ) (hm : 2 ≤ m)
    (q : sigma →₀ ℕ) (hq : q.degree < m) :
    MvPowerSeries.coeff q (correctDegree hpi e ebar H m hm).1 =
      MvPowerSeries.coeff q H.1 :=
  coeff_correctList_eq_of_degree_lt
    hpi e ebar hm (degreeIndexList (sigma := sigma) m) H q hq

theorem coeff_defect_correctDegree_eq_zero
    (hpi : F.toCompleteDVF.valuation.IsUniformizer (pi : K))
    (e ebar : LubinTateSeries F pi)
    {L : sigma → F.valuationSubring}
    (H : Approximation (F := F) L)
    (m : ℕ) (hm : 2 ≤ m)
    (q : sigma →₀ ℕ) (hq : q.degree = m) :
    MvPowerSeries.coeff q
        (defect e ebar (correctDegree hpi e ebar H m hm).1) = 0 := by
  let q' : {d : sigma →₀ ℕ // d.degree = m} := ⟨q, hq⟩
  change
    MvPowerSeries.coeff q'.1
        (defect e ebar
          (correctList hpi e ebar hm
            (degreeIndexList (sigma := sigma) m) H).1) = 0
  exact
    coeff_defect_correctList_eq_zero_of_mem
      hpi e ebar hm (degreeIndexList (sigma := sigma) m) H
        (degreeIndexList_nodup (sigma := sigma) m) q'
        (mem_degreeIndexList (sigma := sigma) m q')

noncomputable def approximation
    (hpi : F.toCompleteDVF.valuation.IsUniformizer (pi : K))
    (e ebar : LubinTateSeries F pi)
    (L : sigma → F.valuationSubring) :
    ℕ → Approximation (F := F) L
  | 0 => ⟨linearForm L, linearForm_hasLinearTerm L⟩
  | n + 1 =>
      correctDegree hpi e ebar
        (approximation hpi e ebar L n) (n + 2) (by omega)

noncomputable def intertwinerApproximation
    (hpi : F.toCompleteDVF.valuation.IsUniformizer (pi : K))
    (e ebar : LubinTateSeries F pi)
    (L : sigma → F.valuationSubring) (n : ℕ) :
    MvPowerSeries sigma F.valuationSubring :=
  (approximation hpi e ebar L n).1

theorem intertwinerApproximation_hasLinearTerm
    (hpi : F.toCompleteDVF.valuation.IsUniformizer (pi : K))
    (e ebar : LubinTateSeries F pi)
    (L : sigma → F.valuationSubring) (n : ℕ) :
    HasLinearTerm (intertwinerApproximation hpi e ebar L n) L :=
  (approximation hpi e ebar L n).2

@[simp]
theorem intertwinerApproximation_zero
    (hpi : F.toCompleteDVF.valuation.IsUniformizer (pi : K))
    (e ebar : LubinTateSeries F pi)
    (L : sigma → F.valuationSubring) :
    intertwinerApproximation hpi e ebar L 0 = linearForm L :=
  rfl

theorem coeff_intertwinerApproximation_succ_eq_of_degree_lt
    (hpi : F.toCompleteDVF.valuation.IsUniformizer (pi : K))
    (e ebar : LubinTateSeries F pi)
    (L : sigma → F.valuationSubring)
    (n : ℕ) (q : sigma →₀ ℕ) (hq : q.degree < n + 2) :
    MvPowerSeries.coeff q
        (intertwinerApproximation hpi e ebar L (n + 1)) =
      MvPowerSeries.coeff q
        (intertwinerApproximation hpi e ebar L n) := by
  exact
    coeff_correctDegree_eq_of_degree_lt
      hpi e ebar (approximation hpi e ebar L n)
        (n + 2) (by omega) q hq

theorem coeff_defect_intertwinerApproximation_succ_eq_zero
    (hpi : F.toCompleteDVF.valuation.IsUniformizer (pi : K))
    (e ebar : LubinTateSeries F pi)
    (L : sigma → F.valuationSubring)
    (n : ℕ) (q : sigma →₀ ℕ) (hq : q.degree = n + 2) :
    MvPowerSeries.coeff q
        (defect e ebar
          (intertwinerApproximation hpi e ebar L (n + 1))) = 0 := by
  exact
    coeff_defect_correctDegree_eq_zero
      hpi e ebar (approximation hpi e ebar L n)
        (n + 2) (by omega) q hq

theorem coeff_intertwinerApproximation_eq_of_le
    (hpi : F.toCompleteDVF.valuation.IsUniformizer (pi : K))
    (e ebar : LubinTateSeries F pi)
    (L : sigma → F.valuationSubring)
    (q : sigma →₀ ℕ) {m n : ℕ} (hmn : m ≤ n)
    (hq : q.degree < m + 2) :
    MvPowerSeries.coeff q
        (intertwinerApproximation hpi e ebar L n) =
      MvPowerSeries.coeff q
        (intertwinerApproximation hpi e ebar L m) := by
  induction n, hmn using Nat.le_induction with
  | base => rfl
  | succ n hmn ih =>
      rw [
        coeff_intertwinerApproximation_succ_eq_of_degree_lt
          hpi e ebar L n q (by omega)]
      exact ih

noncomputable def recursiveIntertwiner
    (hpi : F.toCompleteDVF.valuation.IsUniformizer (pi : K))
    (e ebar : LubinTateSeries F pi)
    (L : sigma → F.valuationSubring) :
    MvPowerSeries sigma F.valuationSubring :=
  fun d =>
    MvPowerSeries.coeff d
      (intertwinerApproximation hpi e ebar L (d.degree - 1))

@[simp]
theorem coeff_recursiveIntertwiner
    (hpi : F.toCompleteDVF.valuation.IsUniformizer (pi : K))
    (e ebar : LubinTateSeries F pi)
    (L : sigma → F.valuationSubring) (d : sigma →₀ ℕ) :
    MvPowerSeries.coeff d (recursiveIntertwiner hpi e ebar L) =
      MvPowerSeries.coeff d
        (intertwinerApproximation hpi e ebar L (d.degree - 1)) :=
  rfl

theorem coeff_recursiveIntertwiner_eq_intertwinerApproximation
    (hpi : F.toCompleteDVF.valuation.IsUniformizer (pi : K))
    (e ebar : LubinTateSeries F pi)
    (L : sigma → F.valuationSubring)
    (n : ℕ) (d : sigma →₀ ℕ) (hd : d.degree ≤ n + 1) :
    MvPowerSeries.coeff d (recursiveIntertwiner hpi e ebar L) =
      MvPowerSeries.coeff d
        (intertwinerApproximation hpi e ebar L n) := by
  rw [coeff_recursiveIntertwiner]
  symm
  exact
    coeff_intertwinerApproximation_eq_of_le
      hpi e ebar L d (by omega) (by omega)

theorem recursiveIntertwiner_hasLinearTerm
    (hpi : F.toCompleteDVF.valuation.IsUniformizer (pi : K))
    (e ebar : LubinTateSeries F pi)
    (L : sigma → F.valuationSubring) :
    HasLinearTerm (recursiveIntertwiner hpi e ebar L) L := by
  rw [HasLinearTerm]
  apply MvPowerSeries.nat_le_order
  intro d hd
  have hdNat : d.degree < 2 := by
    exact_mod_cast hd
  rw [map_sub,
    coeff_recursiveIntertwiner_eq_intertwinerApproximation
      hpi e ebar L 0 d (by omega),
    intertwinerApproximation_zero,
    sub_self]

theorem coeff_defect_recursiveIntertwiner_eq_zero
    (hpi : F.toCompleteDVF.valuation.IsUniformizer (pi : K))
    (e ebar : LubinTateSeries F pi)
    (L : sigma → F.valuationSubring)
    (d : sigma →₀ ℕ) :
    MvPowerSeries.coeff d
        (defect e ebar (recursiveIntertwiner hpi e ebar L)) = 0 := by
  by_cases hd : d.degree < 2
  · have hlt :
        (d.degree : ℕ∞) <
          (defect e ebar (recursiveIntertwiner hpi e ebar L)).order := by
      have hd' : (d.degree : ℕ∞) < (2 : ℕ∞) := by
        exact_mod_cast hd
      exact
        hd'.trans_le
          (two_le_order_defect e ebar
            (recursiveIntertwiner_hasLinearTerm hpi e ebar L))
    exact MvPowerSeries.coeff_of_lt_order hlt
  · let n := d.degree - 2
    have hdegree : d.degree = n + 2 := by
      dsimp only [n]
      omega
    have hcoeff :
        ∀ q : sigma →₀ ℕ, q.degree ≤ d.degree →
          MvPowerSeries.coeff q
              (recursiveIntertwiner hpi e ebar L) =
            MvPowerSeries.coeff q
              (intertwinerApproximation hpi e ebar L (n + 1)) := by
      intro q hq
      apply
        coeff_recursiveIntertwiner_eq_intertwinerApproximation
          hpi e ebar L (n + 1) q
      omega
    have hstable :=
      coeff_defect_eq_of_coeff_eq_degree_le
        e ebar
        (recursiveIntertwiner_hasLinearTerm
          hpi e ebar L).constantCoeff_eq_zero
        (intertwinerApproximation_hasLinearTerm
          hpi e ebar L (n + 1)).constantCoeff_eq_zero
        (m := d.degree) hcoeff (d := d) (by rfl)
    rw [hstable]
    exact
      coeff_defect_intertwinerApproximation_succ_eq_zero
        hpi e ebar L n d hdegree

theorem recursiveIntertwiner_intertwines
    (hpi : F.toCompleteDVF.valuation.IsUniformizer (pi : K))
    (e ebar : LubinTateSeries F pi)
    (L : sigma → F.valuationSubring) :
    Intertwines e ebar (recursiveIntertwiner hpi e ebar L) := by
  rw [intertwines_iff_defect_eq_zero]
  apply MvPowerSeries.ext
  intro d
  exact coeff_defect_recursiveIntertwiner_eq_zero hpi e ebar L d

theorem hasLinearTerm_add_monomial
    {H : MvPowerSeries sigma F.valuationSubring}
    {L : sigma → F.valuationSubring}
    (hH : HasLinearTerm H L)
    (d : sigma →₀ ℕ) (hd : 2 ≤ d.degree)
    (c : F.valuationSubring) :
    HasLinearTerm (H + MvPowerSeries.monomial d c) L := by
  rw [HasLinearTerm]
  have hmonomial :
      (2 : ℕ∞) ≤ (MvPowerSeries.monomial d c).order := by
    apply MvPowerSeries.nat_le_order
    intro q hq
    have hqNat : q.degree < 2 := by
      exact_mod_cast hq
    have hqd : q ≠ d := by
      intro h
      have hdegree :=
        congrArg (fun x : sigma →₀ ℕ => x.degree) h
      omega
    rw [MvPowerSeries.coeff_monomial_ne hqd]
  rw [show
    H + MvPowerSeries.monomial d c - linearForm L =
      (H - linearForm L) + MvPowerSeries.monomial d c by ring]
  exact
    (le_min hH hmonomial).trans
      MvPowerSeries.min_order_le_add

noncomputable def replacementStep
    {L : sigma → F.valuationSubring}
    {m : ℕ} (hm : 2 ≤ m)
    (target : MvPowerSeries sigma F.valuationSubring)
    (H : Approximation (F := F) L)
    (d : {d : sigma →₀ ℕ // d.degree = m}) :
    Approximation (F := F) L :=
  ⟨H.1 + MvPowerSeries.monomial d.1
      (MvPowerSeries.coeff d.1 target -
        MvPowerSeries.coeff d.1 H.1),
    hasLinearTerm_add_monomial H.2 d.1 (by omega)
      (MvPowerSeries.coeff d.1 target -
        MvPowerSeries.coeff d.1 H.1)⟩

noncomputable def replaceList
    {L : sigma → F.valuationSubring}
    {m : ℕ} (hm : 2 ≤ m)
    (target : MvPowerSeries sigma F.valuationSubring)
    (ds : List {d : sigma →₀ ℕ // d.degree = m})
    (H : Approximation (F := F) L) :
    Approximation (F := F) L :=
  ds.foldl (replacementStep hm target) H

theorem coeff_replacementStep_self
    {L : sigma → F.valuationSubring}
    {m : ℕ} (hm : 2 ≤ m)
    (target : MvPowerSeries sigma F.valuationSubring)
    (H : Approximation (F := F) L)
    (d : {d : sigma →₀ ℕ // d.degree = m}) :
    MvPowerSeries.coeff d.1 (replacementStep hm target H d).1 =
      MvPowerSeries.coeff d.1 target := by
  simp [replacementStep, MvPowerSeries.coeff_monomial_same]

theorem coeff_replacementStep_eq_of_ne
    {L : sigma → F.valuationSubring}
    {m : ℕ} (hm : 2 ≤ m)
    (target : MvPowerSeries sigma F.valuationSubring)
    (H : Approximation (F := F) L)
    (q d : {d : sigma →₀ ℕ // d.degree = m})
    (hqd : q ≠ d) :
    MvPowerSeries.coeff q.1 (replacementStep hm target H d).1 =
      MvPowerSeries.coeff q.1 H.1 := by
  have hval : q.1 ≠ d.1 := by
    intro h
    exact hqd (Subtype.ext h)
  simp [replacementStep, MvPowerSeries.coeff_monomial_ne hval]

theorem coeff_replaceList_eq_of_degree_lt
    {L : sigma → F.valuationSubring}
    {m : ℕ} (hm : 2 ≤ m)
    (target : MvPowerSeries sigma F.valuationSubring)
    (ds : List {d : sigma →₀ ℕ // d.degree = m})
    (H : Approximation (F := F) L)
    (q : sigma →₀ ℕ) (hq : q.degree < m) :
    MvPowerSeries.coeff q (replaceList hm target ds H).1 =
      MvPowerSeries.coeff q H.1 := by
  induction ds generalizing H with
  | nil => rfl
  | cons d ds ih =>
      have hqd : q ≠ d.1 := by
        intro h
        have hdegree :=
          congrArg (fun x : sigma →₀ ℕ => x.degree) h
        omega
      calc
        MvPowerSeries.coeff q
              (replaceList hm target (d :: ds) H).1 =
            MvPowerSeries.coeff q
              (replaceList hm target ds
                (replacementStep hm target H d)).1 := by
              rfl
        _ = MvPowerSeries.coeff q
              (replacementStep hm target H d).1 :=
          ih (replacementStep hm target H d)
        _ = MvPowerSeries.coeff q H.1 := by
          simp [replacementStep,
            MvPowerSeries.coeff_monomial_ne hqd]

theorem coeff_replaceList_eq_of_not_mem
    {L : sigma → F.valuationSubring}
    {m : ℕ} (hm : 2 ≤ m)
    (target : MvPowerSeries sigma F.valuationSubring)
    (ds : List {d : sigma →₀ ℕ // d.degree = m})
    (H : Approximation (F := F) L)
    (q : {d : sigma →₀ ℕ // d.degree = m})
    (hq : q ∉ ds) :
    MvPowerSeries.coeff q.1 (replaceList hm target ds H).1 =
      MvPowerSeries.coeff q.1 H.1 := by
  induction ds generalizing H with
  | nil => rfl
  | cons d ds ih =>
      have hqd : q ≠ d := by
        intro h
        apply hq
        simp [h]
      have hqds : q ∉ ds := by
        intro h
        exact hq (List.mem_cons_of_mem d h)
      calc
        MvPowerSeries.coeff q.1
              (replaceList hm target (d :: ds) H).1 =
            MvPowerSeries.coeff q.1
              (replaceList hm target ds
                (replacementStep hm target H d)).1 := by
              rfl
        _ = MvPowerSeries.coeff q.1
              (replacementStep hm target H d).1 :=
          ih (replacementStep hm target H d) hqds
        _ = MvPowerSeries.coeff q.1 H.1 :=
          coeff_replacementStep_eq_of_ne
            hm target H q d hqd

theorem coeff_replaceList_eq_target_of_mem
    {L : sigma → F.valuationSubring}
    {m : ℕ} (hm : 2 ≤ m)
    (target : MvPowerSeries sigma F.valuationSubring)
    (ds : List {d : sigma →₀ ℕ // d.degree = m})
    (H : Approximation (F := F) L)
    (hds : ds.Nodup)
    (q : {d : sigma →₀ ℕ // d.degree = m})
    (hq : q ∈ ds) :
    MvPowerSeries.coeff q.1 (replaceList hm target ds H).1 =
      MvPowerSeries.coeff q.1 target := by
  induction ds generalizing H with
  | nil => simp at hq
  | cons d ds ih =>
      have hdnot : d ∉ ds := (List.nodup_cons.mp hds).1
      have hds' : ds.Nodup := (List.nodup_cons.mp hds).2
      by_cases hqd : q = d
      · subst q
        calc
          MvPowerSeries.coeff d.1
                (replaceList hm target (d :: ds) H).1 =
              MvPowerSeries.coeff d.1
                (replaceList hm target ds
                  (replacementStep hm target H d)).1 := by
                rfl
          _ = MvPowerSeries.coeff d.1
                (replacementStep hm target H d).1 :=
            coeff_replaceList_eq_of_not_mem
              hm target ds (replacementStep hm target H d) d hdnot
          _ = MvPowerSeries.coeff d.1 target :=
            coeff_replacementStep_self hm target H d
      · have hqds : q ∈ ds :=
          (List.mem_cons.mp hq).resolve_left hqd
        change
          MvPowerSeries.coeff q.1
              (replaceList hm target ds
                (replacementStep hm target H d)).1 =
            MvPowerSeries.coeff q.1 target
        exact
          ih (replacementStep hm target H d) hds' hqds

theorem coeff_defect_replacementStep_eq_of_ne
    (e ebar : LubinTateSeries F pi)
    {L : sigma → F.valuationSubring}
    {m : ℕ} (hm : 2 ≤ m)
    (target : MvPowerSeries sigma F.valuationSubring)
    (H : Approximation (F := F) L)
    (q d : {d : sigma →₀ ℕ // d.degree = m})
    (hqd : q ≠ d) :
    MvPowerSeries.coeff q.1
        (defect e ebar (replacementStep hm target H d).1) =
      MvPowerSeries.coeff q.1 (defect e ebar H.1) := by
  have hval : q.1 ≠ d.1 := by
    intro h
    exact hqd (Subtype.ext h)
  change
    MvPowerSeries.coeff q.1
        (defect e ebar
          (H.1 + MvPowerSeries.monomial d.1 _)) =
      MvPowerSeries.coeff q.1 (defect e ebar H.1)
  rw [coeff_defect_add_monomial_eq_of_degree_le
    e ebar H.2 q.1 d.1 (by omega) (by omega)]
  simp [hval]

theorem coeff_defect_replaceList_eq_of_not_mem
    (e ebar : LubinTateSeries F pi)
    {L : sigma → F.valuationSubring}
    {m : ℕ} (hm : 2 ≤ m)
    (target : MvPowerSeries sigma F.valuationSubring)
    (ds : List {d : sigma →₀ ℕ // d.degree = m})
    (H : Approximation (F := F) L)
    (q : {d : sigma →₀ ℕ // d.degree = m})
    (hq : q ∉ ds) :
    MvPowerSeries.coeff q.1
        (defect e ebar (replaceList hm target ds H).1) =
      MvPowerSeries.coeff q.1 (defect e ebar H.1) := by
  induction ds generalizing H with
  | nil => rfl
  | cons d ds ih =>
      have hqd : q ≠ d := by
        intro h
        apply hq
        simp [h]
      have hqds : q ∉ ds := by
        intro h
        exact hq (List.mem_cons_of_mem d h)
      calc
        MvPowerSeries.coeff q.1
              (defect e ebar
                (replaceList hm target (d :: ds) H).1) =
            MvPowerSeries.coeff q.1
              (defect e ebar
                (replaceList hm target ds
                  (replacementStep hm target H d)).1) := by
              rfl
        _ = MvPowerSeries.coeff q.1
              (defect e ebar
                (replacementStep hm target H d).1) :=
          ih (replacementStep hm target H d) hqds
        _ = MvPowerSeries.coeff q.1
              (defect e ebar H.1) :=
          coeff_defect_replacementStep_eq_of_ne
            e ebar hm target H q d hqd

theorem coeff_defect_replaceList_of_mem
    (e ebar : LubinTateSeries F pi)
    {L : sigma → F.valuationSubring}
    {m : ℕ} (hm : 2 ≤ m)
    (target : MvPowerSeries sigma F.valuationSubring)
    (ds : List {d : sigma →₀ ℕ // d.degree = m})
    (H : Approximation (F := F) L)
    (hds : ds.Nodup)
    (q : {d : sigma →₀ ℕ // d.degree = m})
    (hq : q ∈ ds) :
    MvPowerSeries.coeff q.1
        (defect e ebar (replaceList hm target ds H).1) =
      MvPowerSeries.coeff q.1 (defect e ebar H.1) +
        pi * ((1 - pi ^ (m - 1)) *
          (MvPowerSeries.coeff q.1 target -
            MvPowerSeries.coeff q.1 H.1)) := by
  induction ds generalizing H with
  | nil => simp at hq
  | cons d ds ih =>
      have hdnot : d ∉ ds := (List.nodup_cons.mp hds).1
      have hds' : ds.Nodup := (List.nodup_cons.mp hds).2
      by_cases hqd : q = d
      · subst q
        have htail :
            MvPowerSeries.coeff d.1
                (defect e ebar
                  (replaceList hm target ds
                    (replacementStep hm target H d)).1) =
              MvPowerSeries.coeff d.1
                (defect e ebar
                  (replacementStep hm target H d).1) := by
          exact
            coeff_defect_replaceList_eq_of_not_mem
              e ebar hm target ds
                (replacementStep hm target H d) d hdnot
        calc
          MvPowerSeries.coeff d.1
                (defect e ebar
                  (replaceList hm target (d :: ds) H).1) =
              MvPowerSeries.coeff d.1
                (defect e ebar
                  (replacementStep hm target H d).1) := by
                rw [show
                  replaceList hm target (d :: ds) H =
                    replaceList hm target ds
                      (replacementStep hm target H d) by rfl]
                exact htail
          _ = MvPowerSeries.coeff d.1 (defect e ebar H.1) +
                pi * ((1 - pi ^ (m - 1)) *
                  (MvPowerSeries.coeff d.1 target -
                    MvPowerSeries.coeff d.1 H.1)) := by
            change
              MvPowerSeries.coeff d.1
                  (defect e ebar
                    (H.1 + MvPowerSeries.monomial d.1 _)) =
                _
            rw [coeff_defect_add_monomial_eq_of_degree_le
              e ebar H.2 d.1 d.1 (by rfl) (by omega)]
            simp [d.2]
      · have hqds : q ∈ ds :=
          (List.mem_cons.mp hq).resolve_left hqd
        calc
          MvPowerSeries.coeff q.1
                (defect e ebar
                  (replaceList hm target (d :: ds) H).1) =
              MvPowerSeries.coeff q.1
                (defect e ebar
                  (replaceList hm target ds
                    (replacementStep hm target H d)).1) := by
                rfl
          _ = MvPowerSeries.coeff q.1
                (defect e ebar
                  (replacementStep hm target H d).1) +
              pi * ((1 - pi ^ (m - 1)) *
                (MvPowerSeries.coeff q.1 target -
                  MvPowerSeries.coeff q.1
                    (replacementStep hm target H d).1)) :=
            ih (replacementStep hm target H d) hds' hqds
          _ = MvPowerSeries.coeff q.1 (defect e ebar H.1) +
              pi * ((1 - pi ^ (m - 1)) *
                (MvPowerSeries.coeff q.1 target -
                  MvPowerSeries.coeff q.1 H.1)) := by
            rw [
              coeff_defect_replacementStep_eq_of_ne
                e ebar hm target H q d hqd,
              coeff_replacementStep_eq_of_ne
                hm target H q d hqd]

noncomputable def replaceDegree
    {L : sigma → F.valuationSubring}
    (target : MvPowerSeries sigma F.valuationSubring)
    (H : Approximation (F := F) L)
    (m : ℕ) (hm : 2 ≤ m) :
    Approximation (F := F) L :=
  replaceList hm target (degreeIndexList (sigma := sigma) m) H

theorem coeff_replaceDegree_eq_target_of_degree_le
    {L : sigma → F.valuationSubring}
    (target : MvPowerSeries sigma F.valuationSubring)
    (H : Approximation (F := F) L)
    (m : ℕ) (hm : 2 ≤ m)
    (hlower : ∀ q : sigma →₀ ℕ, q.degree < m →
      MvPowerSeries.coeff q H.1 =
        MvPowerSeries.coeff q target)
    (q : sigma →₀ ℕ) (hq : q.degree ≤ m) :
    MvPowerSeries.coeff q (replaceDegree target H m hm).1 =
      MvPowerSeries.coeff q target := by
  by_cases hlt : q.degree < m
  · calc
      MvPowerSeries.coeff q (replaceDegree target H m hm).1 =
          MvPowerSeries.coeff q H.1 :=
        coeff_replaceList_eq_of_degree_lt
          hm target (degreeIndexList (sigma := sigma) m) H q hlt
      _ = MvPowerSeries.coeff q target := hlower q hlt
  · have heq : q.degree = m := by omega
    let q' : {d : sigma →₀ ℕ // d.degree = m} := ⟨q, heq⟩
    exact
      coeff_replaceList_eq_target_of_mem
        hm target (degreeIndexList (sigma := sigma) m) H
          (degreeIndexList_nodup m) q'
          (mem_degreeIndexList m q')

theorem coeff_defect_replaceDegree
    (e ebar : LubinTateSeries F pi)
    {L : sigma → F.valuationSubring}
    (target : MvPowerSeries sigma F.valuationSubring)
    (H : Approximation (F := F) L)
    (m : ℕ) (hm : 2 ≤ m)
    (q : sigma →₀ ℕ) (hq : q.degree = m) :
    MvPowerSeries.coeff q
        (defect e ebar (replaceDegree target H m hm).1) =
      MvPowerSeries.coeff q (defect e ebar H.1) +
        pi * ((1 - pi ^ (m - 1)) *
          (MvPowerSeries.coeff q target -
            MvPowerSeries.coeff q H.1)) := by
  let q' : {d : sigma →₀ ℕ // d.degree = m} := ⟨q, hq⟩
  exact
    coeff_defect_replaceList_of_mem
      e ebar hm target (degreeIndexList (sigma := sigma) m) H
        (degreeIndexList_nodup m) q'
        (mem_degreeIndexList m q')

theorem coeff_eq_linearForm_of_hasLinearTerm
    {H : MvPowerSeries sigma F.valuationSubring}
    {L : sigma → F.valuationSubring}
    (hH : HasLinearTerm H L)
    (d : sigma →₀ ℕ) (hd : d.degree < 2) :
    MvPowerSeries.coeff d H =
      MvPowerSeries.coeff d (linearForm L) := by
  have hd' : (d.degree : ℕ∞) < (2 : ℕ∞) := by
    exact_mod_cast hd
  have hzero :=
    MvPowerSeries.coeff_of_lt_order (hd'.trans_le hH)
  rw [map_sub, sub_eq_zero] at hzero
  exact hzero

theorem eq_recursiveIntertwiner_of_hasLinearTerm_of_intertwines
    (hpi : F.toCompleteDVF.valuation.IsUniformizer (pi : K))
    (e ebar : LubinTateSeries F pi)
    (L : sigma → F.valuationSubring)
    {H : MvPowerSeries sigma F.valuationSubring}
    (hH : HasLinearTerm H L)
    (hI : Intertwines e ebar H) :
    H = recursiveIntertwiner hpi e ebar L := by
  let R := recursiveIntertwiner hpi e ebar L
  have hRlin : HasLinearTerm R L :=
    recursiveIntertwiner_hasLinearTerm hpi e ebar L
  have hHdef : defect e ebar H = 0 :=
    (intertwines_iff_defect_eq_zero e ebar H).mp hI
  have hRdef : defect e ebar R = 0 :=
    (intertwines_iff_defect_eq_zero e ebar R).mp
      (recursiveIntertwiner_intertwines hpi e ebar L)
  apply MvPowerSeries.ext
  intro d
  have hall :
      ∀ m : ℕ, ∀ q : sigma →₀ ℕ, q.degree = m →
        MvPowerSeries.coeff q H =
          MvPowerSeries.coeff q R := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
        intro q hq
        by_cases hm : m < 2
        · have hq2 : q.degree < 2 := by omega
          calc
            MvPowerSeries.coeff q H =
                MvPowerSeries.coeff q (linearForm L) :=
              coeff_eq_linearForm_of_hasLinearTerm hH q hq2
            _ = MvPowerSeries.coeff q R :=
              (coeff_eq_linearForm_of_hasLinearTerm
                hRlin q hq2).symm
        · have hm2 : 2 ≤ m := by omega
          let HA : Approximation (F := F) L := ⟨H, hH⟩
          let J := replaceDegree R HA m hm2
          have hlower :
              ∀ r : sigma →₀ ℕ, r.degree < m →
                MvPowerSeries.coeff r H =
                  MvPowerSeries.coeff r R := by
            intro r hr
            exact ih r.degree hr r rfl
          have hthrough :
              ∀ r : sigma →₀ ℕ, r.degree ≤ m →
                MvPowerSeries.coeff r J.1 =
                  MvPowerSeries.coeff r R := by
            intro r hr
            exact
              coeff_replaceDegree_eq_target_of_degree_le
                R HA m hm2 hlower r hr
          have hdefeq :
              MvPowerSeries.coeff q (defect e ebar J.1) =
                MvPowerSeries.coeff q (defect e ebar R) :=
            coeff_defect_eq_of_coeff_eq_degree_le
              e ebar J.2.constantCoeff_eq_zero
                hRlin.constantCoeff_eq_zero
                (m := m) hthrough (d := q) (by omega)
          have hJzero :
              MvPowerSeries.coeff q (defect e ebar J.1) = 0 := by
            rw [hdefeq, hRdef, MvPowerSeries.coeff_zero]
          have hformula :=
            coeff_defect_replaceDegree
              e ebar R HA m hm2 q hq
          have hproduct :
              pi * ((1 - pi ^ (m - 1)) *
                (MvPowerSeries.coeff q R -
                  MvPowerSeries.coeff q H)) = 0 := by
            rw [show J = replaceDegree R HA m hm2 by rfl] at hJzero
            rw [hJzero, hHdef, MvPowerSeries.coeff_zero,
              zero_add] at hformula
            exact hformula.symm
          have hpine : pi ≠ (0 : F.valuationSubring) := by
            intro hp
            apply hpi.ne_zero
            simpa using congrArg
              (fun x : F.valuationSubring => (x : K)) hp
          have hunit :
              IsUnit (1 - pi ^ (m - 1)) :=
            isUnit_one_sub_uniformizer_pow hpi (by omega)
          have hrest :
              (1 - pi ^ (m - 1)) *
                (MvPowerSeries.coeff q R -
                  MvPowerSeries.coeff q H) = 0 :=
            (mul_eq_zero.mp hproduct).resolve_left hpine
          have hdiff :
              MvPowerSeries.coeff q R -
                MvPowerSeries.coeff q H = 0 :=
            (mul_eq_zero.mp hrest).resolve_left hunit.ne_zero
          exact (sub_eq_zero.mp hdiff).symm
  exact hall d.degree d rfl

theorem eq_of_hasLinearTerm_of_intertwines
    (hpi : F.toCompleteDVF.valuation.IsUniformizer (pi : K))
    (e ebar : LubinTateSeries F pi)
    (L : sigma → F.valuationSubring)
    {H H' : MvPowerSeries sigma F.valuationSubring}
    (hH : HasLinearTerm H L) (hI : Intertwines e ebar H)
    (hH' : HasLinearTerm H' L) (hI' : Intertwines e ebar H') :
    H = H' :=
  (eq_recursiveIntertwiner_of_hasLinearTerm_of_intertwines
      hpi e ebar L hH hI).trans
    (eq_recursiveIntertwiner_of_hasLinearTerm_of_intertwines
      hpi e ebar L hH' hI').symm

theorem existsUnique_intertwiner
    (hpi : F.toCompleteDVF.valuation.IsUniformizer (pi : K))
    (e ebar : LubinTateSeries F pi)
    (L : sigma → F.valuationSubring) :
    ∃! H : MvPowerSeries sigma F.valuationSubring,
      HasLinearTerm H L ∧ Intertwines e ebar H := by
  refine
    ⟨recursiveIntertwiner hpi e ebar L,
      ⟨recursiveIntertwiner_hasLinearTerm hpi e ebar L,
        recursiveIntertwiner_intertwines hpi e ebar L⟩, ?_⟩
  intro H hH
  exact
    eq_recursiveIntertwiner_of_hasLinearTerm_of_intertwines
      hpi e ebar L hH.1 hH.2

end SameUniformizer
end LubinTate

end
end


-- ClassFieldTheory.AlgebraicNumberTheory.Adele.RestrictedProduct
section
open scoped NumberField TensorProduct
open NumberField IsDedekindDomain

noncomputable section

universe u v

variable
    {K : Type u} {L : Type v}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L]

structure RelativeLocalAdeleData where

  infinite :
    ∀ w : InfinitePlace K,
      w.Completion ⊗[K] L

  finite :
    ∀ w : HeightOneSpectrum (𝓞 K),
      w.adicCompletion K ⊗[K] L

  eventually_integral :
    ∀ i : RelativeAdeleBasisIndex (K := K) (L := L),
      ∀ᶠ w : HeightOneSpectrum (𝓞 K) in Filter.cofinite,
        (Algebra.TensorProduct.basis
            (w.adicCompletion K)
            (relativeExtensionBasis
              (K := K) (L := L))).repr
            (finite w) i ∈
          w.adicCompletionIntegers K

omit [NumberField L] in
theorem RelativeLocalAdeleData.ext
    {a b : RelativeLocalAdeleData (K := K) (L := L)}
    (hinfinite : a.infinite = b.infinite)
    (hfinite : a.finite = b.finite) :
    a = b := by
  cases a
  cases b
  simp_all

noncomputable def relativeLocalAdeleCoefficient
    (a : RelativeLocalAdeleData (K := K) (L := L))
    (i : RelativeAdeleBasisIndex (K := K) (L := L)) :
    NumberField.AdeleRing (𝓞 K) K :=
  ⟨fun w =>
      (Algebra.TensorProduct.basis
          w.Completion
          (relativeExtensionBasis
            (K := K) (L := L))).repr
          (a.infinite w) i,
    ⟨fun w =>
        (Algebra.TensorProduct.basis
            (w.adicCompletion K)
            (relativeExtensionBasis
              (K := K) (L := L))).repr
            (a.finite w) i,
      a.eventually_integral i⟩⟩

omit [NumberField L] in
@[simp]
theorem relativeLocalAdeleCoefficient_infinite
    (a : RelativeLocalAdeleData (K := K) (L := L))
    (i : RelativeAdeleBasisIndex (K := K) (L := L))
    (w : InfinitePlace K) :
    (relativeLocalAdeleCoefficient
      (K := K) (L := L) a i).1 w =
      (Algebra.TensorProduct.basis
          w.Completion
          (relativeExtensionBasis
            (K := K) (L := L))).repr
          (a.infinite w) i :=
  rfl

omit [NumberField L] in
@[simp]
theorem relativeLocalAdeleCoefficient_finite
    (a : RelativeLocalAdeleData (K := K) (L := L))
    (i : RelativeAdeleBasisIndex (K := K) (L := L))
    (w : HeightOneSpectrum (𝓞 K)) :
    (relativeLocalAdeleCoefficient
      (K := K) (L := L) a i).2 w =
      (Algebra.TensorProduct.basis
          (w.adicCompletion K)
          (relativeExtensionBasis
            (K := K) (L := L))).repr
          (a.finite w) i :=
  rfl

noncomputable def relativeAdeleOfLocalData
    (a : RelativeLocalAdeleData (K := K) (L := L)) :
    RelativeAdeleRing K L :=
  relativeAdeleOfCoefficients
    (K := K) (L := L)
    (relativeLocalAdeleCoefficient
      (K := K) (L := L) a)

omit [NumberField L] in
@[simp]
theorem relativeAdeleOfLocalData_infiniteComponent
    (a : RelativeLocalAdeleData (K := K) (L := L))
    (w : InfinitePlace K) :
    relativeAdeleInfiniteComponent
        (K := K) (L := L) w
        (relativeAdeleOfLocalData
          (K := K) (L := L) a) =
      a.infinite w := by
  apply
    (Algebra.TensorProduct.basis
      w.Completion
      (relativeExtensionBasis
        (K := K) (L := L))).repr.injective
  apply Finsupp.ext
  intro i
  rw [relativeAdeleInfiniteComponent_basis_repr]
  have h :=
    relativeAdeleCoefficient_ofCoefficients
      (K := K) (L := L)
      (relativeLocalAdeleCoefficient
        (K := K) (L := L) a) i
  exact congrArg
    (fun q : NumberField.AdeleRing (𝓞 K) K =>
      q.1 w) h

omit [NumberField L] in
@[simp]
theorem relativeAdeleOfLocalData_finiteComponent
    (a : RelativeLocalAdeleData (K := K) (L := L))
    (w : HeightOneSpectrum (𝓞 K)) :
    relativeAdeleFiniteComponent
        (K := K) (L := L) w
        (relativeAdeleOfLocalData
          (K := K) (L := L) a) =
      a.finite w := by
  apply
    (Algebra.TensorProduct.basis
      (w.adicCompletion K)
      (relativeExtensionBasis
        (K := K) (L := L))).repr.injective
  apply Finsupp.ext
  intro i
  rw [relativeAdeleFiniteComponent_basis_repr]
  have h :=
    relativeAdeleCoefficient_ofCoefficients
      (K := K) (L := L)
      (relativeLocalAdeleCoefficient
        (K := K) (L := L) a) i
  exact congrArg
    (fun q : NumberField.AdeleRing (𝓞 K) K =>
      q.2.1 w) h

noncomputable def relativeAdeleToLocalData
    (z : RelativeAdeleRing K L) :
    RelativeLocalAdeleData (K := K) (L := L) where
  infinite w :=
    relativeAdeleInfiniteComponent
      (K := K) (L := L) w z
  finite w :=
    relativeAdeleFiniteComponent
      (K := K) (L := L) w z
  eventually_integral i := by
    filter_upwards [
      (relativeAdeleCoefficient
        (K := K) (L := L) z i).2.2] with w hw
    rw [relativeAdeleFiniteComponent_basis_repr]
    change
      (relativeAdeleCoefficient
        (K := K) (L := L) z i).2.1 w ∈
          w.adicCompletionIntegers K at hw ⊢
    exact hw

omit [NumberField L] in
@[simp]
theorem relativeAdeleOfLocalData_toLocalData
    (z : RelativeAdeleRing K L) :
    relativeAdeleOfLocalData
        (K := K) (L := L)
        (relativeAdeleToLocalData
          (K := K) (L := L) z) =
      z := by
  apply relativeAdele_ext_of_components
  · intro w
    rw [relativeAdeleOfLocalData_infiniteComponent
      (K := K) (L := L)]
    rfl
  · intro w
    rw [relativeAdeleOfLocalData_finiteComponent
      (K := K) (L := L)]
    rfl

omit [NumberField L] in
@[simp]
theorem relativeAdeleToLocalData_ofLocalData
    (a : RelativeLocalAdeleData (K := K) (L := L)) :
    relativeAdeleToLocalData
        (K := K) (L := L)
        (relativeAdeleOfLocalData
          (K := K) (L := L) a) =
      a := by
  apply RelativeLocalAdeleData.ext
  · funext w
    change
      relativeAdeleInfiniteComponent
          (K := K) (L := L) w
          (relativeAdeleOfLocalData
            (K := K) (L := L) a) =
        a.infinite w
    rw [relativeAdeleOfLocalData_infiniteComponent
      (K := K) (L := L)]
  · funext w
    change
      relativeAdeleFiniteComponent
          (K := K) (L := L) w
          (relativeAdeleOfLocalData
            (K := K) (L := L) a) =
        a.finite w
    rw [relativeAdeleOfLocalData_finiteComponent
      (K := K) (L := L)]

noncomputable def relativeAdeleEquivLocalData :
    RelativeAdeleRing K L ≃
      RelativeLocalAdeleData (K := K) (L := L) where
  toFun :=
    relativeAdeleToLocalData (K := K) (L := L)
  invFun :=
    relativeAdeleOfLocalData (K := K) (L := L)
  left_inv :=
    relativeAdeleOfLocalData_toLocalData
      (K := K) (L := L)
  right_inv :=
    relativeAdeleToLocalData_ofLocalData
      (K := K) (L := L)

structure RelativeLocalIdeleData where

  infinite :
    ∀ w : InfinitePlace K,
      (w.Completion ⊗[K] L)ˣ

  finite :
    ∀ w : HeightOneSpectrum (𝓞 K),
      (w.adicCompletion K ⊗[K] L)ˣ

  eventually_integral :
    ∀ i : RelativeAdeleBasisIndex (K := K) (L := L),
      ∀ᶠ w : HeightOneSpectrum (𝓞 K) in Filter.cofinite,
        (Algebra.TensorProduct.basis
            (w.adicCompletion K)
            (relativeExtensionBasis
              (K := K) (L := L))).repr
            (finite w : w.adicCompletion K ⊗[K] L) i ∈
          w.adicCompletionIntegers K

  eventually_inverse_integral :
    ∀ i : RelativeAdeleBasisIndex (K := K) (L := L),
      ∀ᶠ w : HeightOneSpectrum (𝓞 K) in Filter.cofinite,
        (Algebra.TensorProduct.basis
            (w.adicCompletion K)
            (relativeExtensionBasis
              (K := K) (L := L))).repr
            (↑((finite w)⁻¹) :
              w.adicCompletion K ⊗[K] L) i ∈
          w.adicCompletionIntegers K

omit [NumberField L] in
theorem RelativeLocalIdeleData.ext
    {a b : RelativeLocalIdeleData (K := K) (L := L)}
    (hinfinite : a.infinite = b.infinite)
    (hfinite : a.finite = b.finite) :
    a = b := by
  cases a
  cases b
  simp_all

noncomputable def RelativeLocalIdeleData.value
    (a : RelativeLocalIdeleData (K := K) (L := L)) :
    RelativeLocalAdeleData (K := K) (L := L) where
  infinite w := a.infinite w
  finite w := a.finite w
  eventually_integral := a.eventually_integral

noncomputable def RelativeLocalIdeleData.inverse
    (a : RelativeLocalIdeleData (K := K) (L := L)) :
    RelativeLocalAdeleData (K := K) (L := L) where
  infinite w :=
    (↑((a.infinite w)⁻¹) :
      w.Completion ⊗[K] L)
  finite w :=
    (↑((a.finite w)⁻¹) :
      w.adicCompletion K ⊗[K] L)
  eventually_integral := a.eventually_inverse_integral

noncomputable def relativeIdeleToLocalData
    (z : RelativeIdeleGroup K L) :
    RelativeLocalIdeleData (K := K) (L := L) where
  infinite w :=
    RelativeIdeleGroup.infiniteComponent
      (K := K) (L := L) w z
  finite w :=
    RelativeIdeleGroup.finiteComponent
      (K := K) (L := L) w z
  eventually_integral i := by
    filter_upwards [
      (relativeAdeleCoefficient
        (K := K) (L := L)
      (z : RelativeAdeleRing K L) i).2.2] with w hw
    rw [RelativeIdeleGroup.finiteComponent_coe,
      relativeAdeleFiniteComponent_basis_repr]
    change
      (relativeAdeleCoefficient
        (K := K) (L := L)
        (z : RelativeAdeleRing K L) i).2.1 w ∈
          w.adicCompletionIntegers K at hw ⊢
    exact hw
  eventually_inverse_integral i := by
    filter_upwards [
      (relativeAdeleCoefficient
        (K := K) (L := L)
      ((z⁻¹ : RelativeIdeleGroup K L) :
          RelativeAdeleRing K L) i).2.2] with w hw
    rw [← map_inv
      (RelativeIdeleGroup.finiteComponent
        (K := K) (L := L) w) z,
      RelativeIdeleGroup.finiteComponent_coe,
      relativeAdeleFiniteComponent_basis_repr]
    change
      (relativeAdeleCoefficient
        (K := K) (L := L)
        ((z⁻¹ : RelativeIdeleGroup K L) :
          RelativeAdeleRing K L) i).2.1 w ∈
          w.adicCompletionIntegers K at hw ⊢
    exact hw

noncomputable def relativeIdeleOfLocalData
    (a : RelativeLocalIdeleData (K := K) (L := L)) :
    RelativeIdeleGroup K L := by
  let x :=
    relativeAdeleOfLocalData
      (K := K) (L := L) a.value
  let y :=
    relativeAdeleOfLocalData
      (K := K) (L := L) a.inverse
  have hxy : x * y = 1 := by
    apply relativeAdele_ext_of_components
    · intro w
      rw [map_mul,
        relativeAdeleOfLocalData_infiniteComponent,
        relativeAdeleOfLocalData_infiniteComponent,
        map_one]
      change
        (((a.infinite w) * (a.infinite w)⁻¹ :
          (w.Completion ⊗[K] L)ˣ) :
            w.Completion ⊗[K] L) = 1
      simp
    · intro w
      rw [map_mul,
        relativeAdeleOfLocalData_finiteComponent,
        relativeAdeleOfLocalData_finiteComponent,
        map_one]
      change
        (((a.finite w) * (a.finite w)⁻¹ :
          (w.adicCompletion K ⊗[K] L)ˣ) :
            w.adicCompletion K ⊗[K] L) = 1
      simp
  exact Units.mkOfMulEqOne x y hxy

omit [NumberField L] in
@[simp]
theorem relativeIdeleOfLocalData_infiniteComponent
    (a : RelativeLocalIdeleData (K := K) (L := L))
    (w : InfinitePlace K) :
    RelativeIdeleGroup.infiniteComponent
        (K := K) (L := L) w
        (relativeIdeleOfLocalData
          (K := K) (L := L) a) =
      a.infinite w := by
  apply Units.ext
  change
    relativeAdeleInfiniteComponent
        (K := K) (L := L) w
        (relativeAdeleOfLocalData
          (K := K) (L := L) a.value) =
      (a.infinite w :
        w.Completion ⊗[K] L)
  rw [relativeAdeleOfLocalData_infiniteComponent]
  change
    (↑(a.infinite w) :
      w.Completion ⊗[K] L) =
      (↑(a.infinite w) :
        w.Completion ⊗[K] L)
  rfl

omit [NumberField L] in
@[simp]
theorem relativeIdeleOfLocalData_finiteComponent
    (a : RelativeLocalIdeleData (K := K) (L := L))
    (w : HeightOneSpectrum (𝓞 K)) :
    RelativeIdeleGroup.finiteComponent
        (K := K) (L := L) w
        (relativeIdeleOfLocalData
          (K := K) (L := L) a) =
      a.finite w := by
  apply Units.ext
  change
    relativeAdeleFiniteComponent
        (K := K) (L := L) w
        (relativeAdeleOfLocalData
          (K := K) (L := L) a.value) =
      (a.finite w :
        w.adicCompletion K ⊗[K] L)
  rw [relativeAdeleOfLocalData_finiteComponent]
  change
    (↑(a.finite w) :
      w.adicCompletion K ⊗[K] L) =
      (↑(a.finite w) :
        w.adicCompletion K ⊗[K] L)
  rfl

omit [NumberField L] in
@[simp]
theorem relativeIdeleOfLocalData_toLocalData
    (z : RelativeIdeleGroup K L) :
    relativeIdeleOfLocalData
        (K := K) (L := L)
        (relativeIdeleToLocalData
          (K := K) (L := L) z) =
      z := by
  apply relativeIdeleLocalComponents_injective
  apply Prod.ext
  · funext w
    change
      RelativeIdeleGroup.infiniteComponent
          (K := K) (L := L) w
          (relativeIdeleOfLocalData
            (K := K) (L := L)
            (relativeIdeleToLocalData
              (K := K) (L := L) z)) =
        RelativeIdeleGroup.infiniteComponent
          (K := K) (L := L) w z
    rw [relativeIdeleOfLocalData_infiniteComponent
      (K := K) (L := L)]
    rfl
  · funext w
    change
      RelativeIdeleGroup.finiteComponent
          (K := K) (L := L) w
          (relativeIdeleOfLocalData
            (K := K) (L := L)
            (relativeIdeleToLocalData
              (K := K) (L := L) z)) =
        RelativeIdeleGroup.finiteComponent
          (K := K) (L := L) w z
    rw [relativeIdeleOfLocalData_finiteComponent
      (K := K) (L := L)]
    rfl

omit [NumberField L] in
@[simp]
theorem relativeIdeleToLocalData_ofLocalData
    (a : RelativeLocalIdeleData (K := K) (L := L)) :
    relativeIdeleToLocalData
        (K := K) (L := L)
        (relativeIdeleOfLocalData
          (K := K) (L := L) a) =
      a := by
  apply RelativeLocalIdeleData.ext
  · funext w
    change
      RelativeIdeleGroup.infiniteComponent
          (K := K) (L := L) w
          (relativeIdeleOfLocalData
            (K := K) (L := L) a) =
        a.infinite w
    rw [relativeIdeleOfLocalData_infiniteComponent
      (K := K) (L := L)]
  · funext w
    change
      RelativeIdeleGroup.finiteComponent
          (K := K) (L := L) w
          (relativeIdeleOfLocalData
            (K := K) (L := L) a) =
        a.finite w
    rw [relativeIdeleOfLocalData_finiteComponent
      (K := K) (L := L)]

noncomputable def relativeIdeleEquivLocalData :
    RelativeIdeleGroup K L ≃
      RelativeLocalIdeleData (K := K) (L := L) where
  toFun :=
    relativeIdeleToLocalData (K := K) (L := L)
  invFun :=
    relativeIdeleOfLocalData (K := K) (L := L)
  left_inv :=
    relativeIdeleOfLocalData_toLocalData
      (K := K) (L := L)
  right_inv :=
    relativeIdeleToLocalData_ofLocalData
      (K := K) (L := L)

noncomputable instance relativeLocalIdeleDataGroup :
    Group
      (RelativeLocalIdeleData
        (K := K) (L := L)) :=
  (relativeIdeleEquivLocalData
    (K := K) (L := L)).symm.group

noncomputable def relativeIdeleMulEquivLocalData :
    RelativeIdeleGroup K L ≃*
      RelativeLocalIdeleData (K := K) (L := L) :=
  ((relativeIdeleEquivLocalData
    (K := K) (L := L)).symm.mulEquiv).symm

omit [NumberField L] in
@[simp]
theorem relativeIdeleMulEquivLocalData_apply
    (z : RelativeIdeleGroup K L) :
    relativeIdeleMulEquivLocalData
        (K := K) (L := L) z =
      relativeIdeleToLocalData
        (K := K) (L := L) z :=
  rfl

omit [NumberField L] in
@[simp]
theorem RelativeLocalIdeleData.infinite_mul
    (a b : RelativeLocalIdeleData (K := K) (L := L))
    (w : InfinitePlace K) :
    (a * b).infinite w =
      a.infinite w * b.infinite w := by
  change
    (relativeIdeleToLocalData
      (K := K) (L := L)
      (relativeIdeleOfLocalData
          (K := K) (L := L) a *
        relativeIdeleOfLocalData
          (K := K) (L := L) b)).infinite w =
      a.infinite w * b.infinite w
  change
    RelativeIdeleGroup.infiniteComponent
        (K := K) (L := L) w
        (relativeIdeleOfLocalData
            (K := K) (L := L) a *
          relativeIdeleOfLocalData
            (K := K) (L := L) b) =
      a.infinite w * b.infinite w
  rw [map_mul,
    relativeIdeleOfLocalData_infiniteComponent,
    relativeIdeleOfLocalData_infiniteComponent]

omit [NumberField L] in
@[simp]
theorem RelativeLocalIdeleData.finite_mul
    (a b : RelativeLocalIdeleData (K := K) (L := L))
    (w : HeightOneSpectrum (𝓞 K)) :
    (a * b).finite w =
      a.finite w * b.finite w := by
  change
    (relativeIdeleToLocalData
      (K := K) (L := L)
      (relativeIdeleOfLocalData
          (K := K) (L := L) a *
        relativeIdeleOfLocalData
          (K := K) (L := L) b)).finite w =
      a.finite w * b.finite w
  change
    RelativeIdeleGroup.finiteComponent
        (K := K) (L := L) w
        (relativeIdeleOfLocalData
            (K := K) (L := L) a *
          relativeIdeleOfLocalData
            (K := K) (L := L) b) =
      a.finite w * b.finite w
  rw [map_mul,
    relativeIdeleOfLocalData_finiteComponent,
    relativeIdeleOfLocalData_finiteComponent]
end
end


-- ClassFieldTheory.LubinTate.FiniteLevel.NormUniformizer
section
noncomputable section

open scoped Polynomial

universe u v

namespace LubinTate

open LocalFieldTheory.DiscreteValuationField

variable {K : Type u} [Field K]

private theorem algebraNorm_neg
    {R S : Type*} [Field R] [Field S] [Algebra R S] (x : S) :
    Algebra.norm R (-x) =
      (-1) ^ Module.finrank R S * Algebra.norm R x := by
  rw [show -x = algebraMap R S (-1) * x by simp]
  rw [map_mul, Algebra.norm_algebraMap]

@[simp]
theorem standardLubinTatePrimitivePolynomialOverField_coeff_zero
    (F : LocalField.{u, v} K) (π : F.valuationSubring) (n : ℕ) :
    (standardLubinTatePrimitivePolynomialOverField F π n).coeff 0 =
      (π : K) := by
  simp [standardLubinTatePrimitivePolynomialOverField]

theorem standardLubinTate_norm_neg_levelGenerator
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    Algebra.norm K (-standardLubinTateLevelGenerator hπ n) = (π : K) := by
  let pb := standardLubinTateLevelPowerBasis hπ n
  have hfinrank :
      Module.finrank K (standardLubinTateLevelField hπ n) = pb.dim := by
    simpa [pb] using pb.finrank
  rw [algebraNorm_neg,
    show standardLubinTateLevelGenerator hπ n = pb.gen by rfl,
    Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly,
    standardLubinTateLevelPowerBasis_minpoly hπ n,
    standardLubinTatePrimitivePolynomialOverField_coeff_zero]
  rw [hfinrank]
  rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul]
  simp

end LubinTate

end
end


-- ClassFieldTheory.LubinTate.FormalModule.StandardFormalGroup
section
noncomputable section

open scoped BigOperators
noncomputable local instance instanceStandardFormalGroup1PropDecidable :
    (a : Prop) → Decidable a := @Classical.propDecidable


universe u v w w'

namespace LubinTate
namespace SameUniformizer

open LocalFieldTheory.DiscreteValuationField

variable {K : Type u} [Field K]
variable {F : LocalField.{u, v} K} {π : F.valuationSubring}

section LinearTerms

variable {R : Type*} [CommRing R]
variable {σ : Type w} [Fintype σ]
variable {τ : Type w'} [Fintype τ]

namespace HasLinearTerm

theorem coeff_eq_linearForm
    {H : MvPowerSeries σ R} {L : σ → R}
    (hH : HasLinearTerm H L)
    (d : σ →₀ ℕ) (hd : d.degree < 2) :
    MvPowerSeries.coeff d H =
      MvPowerSeries.coeff d (linearForm L) := by
  have hd' : (d.degree : ℕ∞) < (2 : ℕ∞) := by
    exact_mod_cast hd
  have hzero :=
    MvPowerSeries.coeff_of_lt_order (hd'.trans_le hH)
  rw [map_sub, sub_eq_zero] at hzero
  exact hzero

theorem coeff_single
    {H : MvPowerSeries σ R} {L : σ → R}
    (hH : HasLinearTerm H L) (i : σ) :
    MvPowerSeries.coeff (Finsupp.single i 1) H = L i := by
  rw [hH.coeff_eq_linearForm (Finsupp.single i 1) (by simp)]
  classical
  simp [linearForm, MvPowerSeries.coeff_index_single_X]

theorem linearForm_weighted_sum
    (L : σ → R) (M : σ → τ → R) :
    (∑ i, MvPowerSeries.C (L i) * linearForm (M i)) =
      linearForm (fun j => ∑ i, L i * M i j) := by
  classical
  apply MvPowerSeries.ext
  intro d
  simp only [linearForm, map_sum, MvPowerSeries.coeff_C_mul,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [mul_assoc]

theorem subst
    {H : MvPowerSeries σ R} {L : σ → R}
    (hH : HasLinearTerm H L)
    {G : σ → MvPowerSeries τ R} {M : σ → τ → R}
    (hG : ∀ i, HasLinearTerm (G i) (M i)) :
    HasLinearTerm (MvPowerSeries.subst G H)
      (fun j => ∑ i, L i * M i j) := by
  have hGsubst : MvPowerSeries.HasSubst G :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero
      (fun i => (hG i).constantCoeff_eq_zero)
  have hGorder : ∀ i, (1 : ℕ∞) ≤ (G i).order :=
    fun i =>
      MvPowerSeries.one_le_order_iff_constCoeff_eq_zero.mpr
        (hG i).constantCoeff_eq_zero
  have hinf : (1 : ℕ∞) ≤ ⨅ i, (G i).order :=
    le_iInf hGorder
  have houter :
      (2 : ℕ∞) ≤
        (MvPowerSeries.subst G (H - linearForm L)).order := by
    refine
      (show
        (2 : ℕ∞) ≤
          (⨅ i, (G i).order) * (H - linearForm L).order by
        calc
          (2 : ℕ∞) = 1 * 2 := by norm_num
          _ ≤ (⨅ i, (G i).order) *
              (H - linearForm L).order :=
            mul_le_mul hinf hH (by simp) (by simp)).trans
        (MvPowerSeries.le_order_subst hGsubst
          (H - linearForm L))
  have hsubstLinear :
      MvPowerSeries.subst G (linearForm L) =
        ∑ i, MvPowerSeries.C (L i) * G i := by
    classical
    rw [linearForm,
      ← MvPowerSeries.substAlgHom_apply hGsubst, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_mul, MvPowerSeries.substAlgHom_X]
    simp
  have hlinearIdentity :
      MvPowerSeries.subst G (linearForm L) -
          linearForm (fun j => ∑ i, L i * M i j) =
        ∑ i, MvPowerSeries.C (L i) *
          (G i - linearForm (M i)) := by
    rw [hsubstLinear, ← linearForm_weighted_sum L M,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hlinear :
      (2 : ℕ∞) ≤
        (MvPowerSeries.subst G (linearForm L) -
          linearForm (fun j => ∑ i, L i * M i j)).order := by
    rw [hlinearIdentity]
    apply MvPowerSeries.nat_le_order
    intro d hd
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [MvPowerSeries.coeff_C_mul]
    have hd' : (d.degree : ℕ∞) < (2 : ℕ∞) := by
      exact_mod_cast hd
    rw [MvPowerSeries.coeff_of_lt_order
      (hd'.trans_le (hG i)), mul_zero]
  rw [HasLinearTerm]
  have hdecompose :
      MvPowerSeries.subst G H -
          linearForm (fun j => ∑ i, L i * M i j) =
        MvPowerSeries.subst G (H - linearForm L) +
          (MvPowerSeries.subst G (linearForm L) -
            linearForm (fun j => ∑ i, L i * M i j)) := by
    rw [MvPowerSeries.subst_sub hGsubst]
    ring
  rw [hdecompose]
  exact
    (le_min houter hlinear).trans
      MvPowerSeries.min_order_le_add

end HasLinearTerm

theorem linearForm_basis (i : σ) :
    linearForm (R := R)
        (fun j : σ => if j = i then (1 : R) else 0) =
      (MvPowerSeries.X i : MvPowerSeries σ R) := by
  classical
  simp [linearForm]

theorem hasLinearTerm_X (i : σ) :
    HasLinearTerm (MvPowerSeries.X i : MvPowerSeries σ R)
      (fun j => if j = i then (1 : R) else 0) := by
  rw [HasLinearTerm, linearForm_basis i, sub_self]
  simp

theorem hasLinearTerm_zero :
    HasLinearTerm (0 : MvPowerSeries σ R) (fun _ => 0) := by
  simp [HasLinearTerm, linearForm]

end LinearTerms

section SubstitutionClosure

variable {σ : Type w}
variable {τ : Type w'}

theorem subst_powerSeries_subst
    {H : MvPowerSeries σ F.valuationSubring}
    (hH : PowerSeries.HasSubst H)
    {G : σ → MvPowerSeries τ F.valuationSubring}
    (hG : MvPowerSeries.HasSubst G)
    (f : PowerSeries F.valuationSubring) :
    MvPowerSeries.subst G (PowerSeries.subst H f) =
      PowerSeries.subst (MvPowerSeries.subst G H) f := by
  change
    MvPowerSeries.subst G
        (MvPowerSeries.subst (fun _ : Unit => H) f) =
      MvPowerSeries.subst
        (fun _ : Unit => MvPowerSeries.subst G H) f
  exact MvPowerSeries.subst_comp_subst_apply hH.const hG f

theorem subst_inVariable
    (e : LubinTateSeries F π)
    {G : σ → MvPowerSeries τ F.valuationSubring}
    (hG : MvPowerSeries.HasSubst G) (i : σ) :
    MvPowerSeries.subst G (inVariable e i) =
      PowerSeries.subst (G i) e.toPowerSeries := by
  rw [inVariable]
  rw [subst_powerSeries_subst (PowerSeries.HasSubst.X i) hG]
  simp [MvPowerSeries.subst_X hG]

namespace Intertwines

theorem subst
    [Fintype σ] [Fintype τ]
    {e ebar ehat : LubinTateSeries F π}
    {H : MvPowerSeries σ F.valuationSubring}
    (hH : Intertwines e ebar H)
    (hHsubst : PowerSeries.HasSubst H)
    {G : σ → MvPowerSeries τ F.valuationSubring}
    (hGsubst : MvPowerSeries.HasSubst G)
    (hG : ∀ i, Intertwines ebar ehat (G i)) :
    Intertwines e ehat (MvPowerSeries.subst G H) := by
  rw [Intertwines] at hH ⊢
  calc
    PowerSeries.subst (MvPowerSeries.subst G H) e.toPowerSeries =
        MvPowerSeries.subst G
          (PowerSeries.subst H e.toPowerSeries) :=
      (subst_powerSeries_subst hHsubst hGsubst
        e.toPowerSeries).symm
    _ = MvPowerSeries.subst G
          (MvPowerSeries.subst
            (fun i : σ => inVariable ebar i) H) := by
      rw [hH]
    _ = MvPowerSeries.subst
          (fun i : σ =>
            MvPowerSeries.subst G (inVariable ebar i)) H :=
      MvPowerSeries.subst_comp_subst_apply
        (inVariable_hasSubst ebar) hGsubst H
    _ = MvPowerSeries.subst
          (fun i : σ =>
            PowerSeries.subst (G i) ebar.toPowerSeries) H := by
      congr 1
      funext i
      exact subst_inVariable ebar hGsubst i
    _ = MvPowerSeries.subst
          (fun i : σ =>
            MvPowerSeries.subst
              (fun j : τ => inVariable ehat j) (G i)) H := by
      congr 1
      funext i
      exact hG i
    _ = MvPowerSeries.subst
          (fun j : τ => inVariable ehat j)
          (MvPowerSeries.subst G H) :=
      (MvPowerSeries.subst_comp_subst_apply
        hGsubst (inVariable_hasSubst ehat) H).symm

theorem reindex
    [Fintype σ] [Fintype τ]
    {e ebar : LubinTateSeries F π}
    {H : MvPowerSeries σ F.valuationSubring}
    (hH : Intertwines e ebar H)
    (hHsubst : PowerSeries.HasSubst H)
    (f : σ → τ) :
    Intertwines e ebar
      (MvPowerSeries.subst
        (fun i => MvPowerSeries.X (f i)) H) := by
  apply hH.subst hHsubst
    (MvPowerSeries.hasSubst_of_constantCoeff_zero
      (fun _ => by simp))
  intro i
  exact intertwines_X ebar (f i)

theorem powerSeries_subst
    [Fintype τ]
    {e ebar ehat : LubinTateSeries F π}
    {H : PowerSeries F.valuationSubring}
    (hH : Intertwines e ebar H)
    (hHsubst : PowerSeries.HasSubst H)
    {G : MvPowerSeries τ F.valuationSubring}
    (hG : Intertwines ebar ehat G)
    (hGsubst : PowerSeries.HasSubst G) :
    Intertwines e ehat (PowerSeries.subst G H) := by
  exact hH.subst hHsubst hGsubst.const (fun _ => hG)

end Intertwines

theorem intertwines_zero
    [Fintype σ]
    (e ebar : LubinTateSeries F π) :
    Intertwines e ebar
      (0 : MvPowerSeries σ F.valuationSubring) := by
  rw [Intertwines]
  change
    MvPowerSeries.subst
        (0 : Unit →
          MvPowerSeries σ F.valuationSubring)
        e.toPowerSeries =
      MvPowerSeries.subst
        (fun i : σ => inVariable ebar i) 0
  rw [MvPowerSeries.subst_zero_of_constantCoeff_zero
    e.constantCoeff_eq_zero]
  rw [← MvPowerSeries.substAlgHom_apply
    (inVariable_hasSubst ebar), map_zero]

end SubstitutionClosure

section StandardFormalGroup

variable (hπ :
  F.toCompleteDVF.valuation.IsUniformizer (π : K))

abbrev standardSeries :
    LubinTateSeries F π :=
  standardLubinTateSeries hπ

noncomputable def standardFormalGroupPowerSeries :
    MvPowerSeries (Fin 2) F.valuationSubring :=
  recursiveIntertwiner hπ (standardSeries hπ)
    (standardSeries hπ) (fun _ => 1)

theorem standardFormalGroupPowerSeries_hasLinearTerm :
    HasLinearTerm (standardFormalGroupPowerSeries hπ)
      (fun _ : Fin 2 => 1) :=
  recursiveIntertwiner_hasLinearTerm hπ
    (standardSeries hπ) (standardSeries hπ) (fun _ => 1)

theorem standardFormalGroupPowerSeries_intertwines :
    Intertwines (standardSeries hπ) (standardSeries hπ)
      (standardFormalGroupPowerSeries hπ) :=
  recursiveIntertwiner_intertwines hπ
    (standardSeries hπ) (standardSeries hπ) (fun _ => 1)

theorem existsUnique_standardFormalGroupPowerSeries :
    ∃! H : MvPowerSeries (Fin 2) F.valuationSubring,
      HasLinearTerm H (fun _ : Fin 2 => 1) ∧
        Intertwines (standardSeries hπ) (standardSeries hπ) H :=
  existsUnique_intertwiner hπ
    (standardSeries hπ) (standardSeries hπ) (fun _ => 1)

theorem standardFormalGroupPowerSeries_subst_hasLinearTerm
    {τ : Type w} [Fintype τ]
    {G₀ G₁ : MvPowerSeries τ F.valuationSubring}
    {M₀ M₁ : τ → F.valuationSubring}
    (hG₀ : HasLinearTerm G₀ M₀)
    (hG₁ : HasLinearTerm G₁ M₁) :
    HasLinearTerm
      (MvPowerSeries.subst ![G₀, G₁]
        (standardFormalGroupPowerSeries hπ))
      (fun j => M₀ j + M₁ j) := by
  have h :=
    (standardFormalGroupPowerSeries_hasLinearTerm hπ).subst
      (G := ![G₀, G₁]) (M := ![M₀, M₁])
      (by
        intro i
        fin_cases i
        · exact hG₀
        · exact hG₁)
  simpa [Fin.sum_univ_two] using h

theorem standardFormalGroupPowerSeries_subst_intertwines
    {τ : Type w} [Fintype τ]
    {G₀ G₁ : MvPowerSeries τ F.valuationSubring}
    {M₀ M₁ : τ → F.valuationSubring}
    (hG₀ : HasLinearTerm G₀ M₀)
    (hG₁ : HasLinearTerm G₁ M₁)
    (hI₀ : Intertwines (standardSeries hπ)
      (standardSeries hπ) G₀)
    (hI₁ : Intertwines (standardSeries hπ)
      (standardSeries hπ) G₁) :
    Intertwines (standardSeries hπ) (standardSeries hπ)
      (MvPowerSeries.subst ![G₀, G₁]
        (standardFormalGroupPowerSeries hπ)) := by
  apply
    (standardFormalGroupPowerSeries_intertwines hπ).subst
      (standardFormalGroupPowerSeries_hasLinearTerm hπ).hasSubst
      (MvPowerSeries.hasSubst_of_constantCoeff_zero
        (fun i => by
          fin_cases i
          · exact hG₀.constantCoeff_eq_zero
          · exact hG₁.constantCoeff_eq_zero))
  intro i
  fin_cases i
  · exact hI₀
  · exact hI₁

theorem standardFormalGroupPowerSeries_subst_X_zero :
    MvPowerSeries.subst
        ![(MvPowerSeries.X () :
            PowerSeries F.valuationSubring), 0]
        (standardFormalGroupPowerSeries hπ) =
      (MvPowerSeries.X () :
        PowerSeries F.valuationSubring) := by
  have hX :
      HasLinearTerm
        (MvPowerSeries.X () :
          PowerSeries F.valuationSubring)
        (fun _ : Unit => 1) := by
    simpa using
      (hasLinearTerm_X (R := F.valuationSubring) ())
  have hzero :
      HasLinearTerm
        (0 : PowerSeries F.valuationSubring)
        (fun _ : Unit => 0) :=
    hasLinearTerm_zero
  have hleft :=
    standardFormalGroupPowerSeries_subst_hasLinearTerm
      hπ hX hzero
  have hleft' :
      HasLinearTerm
        (MvPowerSeries.subst
          ![(MvPowerSeries.X () :
              PowerSeries F.valuationSubring), 0]
          (standardFormalGroupPowerSeries hπ))
        (fun _ : Unit => 1) := by
    simpa using hleft
  have hIleft :=
    standardFormalGroupPowerSeries_subst_intertwines
      hπ hX hzero
        (intertwines_X (standardSeries hπ) ())
        (intertwines_zero
          (standardSeries hπ) (standardSeries hπ))
  exact
    eq_of_hasLinearTerm_of_intertwines hπ
      (standardSeries hπ) (standardSeries hπ)
      (fun _ : Unit => 1)
      hleft' hIleft hX
      (intertwines_X (standardSeries hπ) ())

theorem standardFormalGroupPowerSeries_subst_zero_X :
    MvPowerSeries.subst
        ![0, (MvPowerSeries.X () :
            PowerSeries F.valuationSubring)]
        (standardFormalGroupPowerSeries hπ) =
      (MvPowerSeries.X () :
        PowerSeries F.valuationSubring) := by
  have hX :
      HasLinearTerm
        (MvPowerSeries.X () :
          PowerSeries F.valuationSubring)
        (fun _ : Unit => 1) := by
    simpa using
      (hasLinearTerm_X (R := F.valuationSubring) ())
  have hzero :
      HasLinearTerm
        (0 : PowerSeries F.valuationSubring)
        (fun _ : Unit => 0) :=
    hasLinearTerm_zero
  have hright :=
    standardFormalGroupPowerSeries_subst_hasLinearTerm
      hπ hzero hX
  have hright' :
      HasLinearTerm
        (MvPowerSeries.subst
          ![0, (MvPowerSeries.X () :
              PowerSeries F.valuationSubring)]
          (standardFormalGroupPowerSeries hπ))
        (fun _ : Unit => 1) := by
    simpa using hright
  have hIright :=
    standardFormalGroupPowerSeries_subst_intertwines
      hπ hzero hX
        (intertwines_zero
          (standardSeries hπ) (standardSeries hπ))
        (intertwines_X (standardSeries hπ) ())
  exact
    eq_of_hasLinearTerm_of_intertwines hπ
      (standardSeries hπ) (standardSeries hπ)
      (fun _ : Unit => 1)
      hright' hIright hX
      (intertwines_X (standardSeries hπ) ())

theorem standardFormalGroupPowerSeries_assoc :
    MvPowerSeries.subst
        ![
          MvPowerSeries.subst
            ![
              (MvPowerSeries.X 0 :
                MvPowerSeries (Fin 3) F.valuationSubring),
              MvPowerSeries.X 1]
            (standardFormalGroupPowerSeries hπ),
          MvPowerSeries.X 2]
        (standardFormalGroupPowerSeries hπ) =
      MvPowerSeries.subst
        ![
          (MvPowerSeries.X 0 :
            MvPowerSeries (Fin 3) F.valuationSubring),
          MvPowerSeries.subst
            ![MvPowerSeries.X 1, MvPowerSeries.X 2]
            (standardFormalGroupPowerSeries hπ)]
        (standardFormalGroupPowerSeries hπ) := by
  let B : Fin 3 → Fin 3 → F.valuationSubring :=
    fun i j =>
      @ite F.valuationSubring (j = i)
        (Classical.propDecidable (j = i)) 1 0
  have hX (i : Fin 3) :
      HasLinearTerm
        (MvPowerSeries.X i :
          MvPowerSeries (Fin 3) F.valuationSubring)
        (B i) := by
    simpa [B] using
      (hasLinearTerm_X (R := F.valuationSubring) i)
  have hIX (i : Fin 3) :
      Intertwines (standardSeries hπ) (standardSeries hπ)
        (MvPowerSeries.X i :
          MvPowerSeries (Fin 3) F.valuationSubring) :=
    intertwines_X (standardSeries hπ) i
  have hF₀₁ :
      HasLinearTerm
        (MvPowerSeries.subst
          ![
            (MvPowerSeries.X 0 :
              MvPowerSeries (Fin 3) F.valuationSubring),
            MvPowerSeries.X 1]
          (standardFormalGroupPowerSeries hπ))
        (fun j => B 0 j + B 1 j) :=
    standardFormalGroupPowerSeries_subst_hasLinearTerm
      hπ (hX 0) (hX 1)
  have hIF₀₁ :
      Intertwines (standardSeries hπ) (standardSeries hπ)
        (MvPowerSeries.subst
          ![
            (MvPowerSeries.X 0 :
              MvPowerSeries (Fin 3) F.valuationSubring),
            MvPowerSeries.X 1]
          (standardFormalGroupPowerSeries hπ)) :=
    standardFormalGroupPowerSeries_subst_intertwines
      hπ (hX 0) (hX 1) (hIX 0) (hIX 1)
  have hF₁₂ :
      HasLinearTerm
        (MvPowerSeries.subst
          ![
            (MvPowerSeries.X 1 :
              MvPowerSeries (Fin 3) F.valuationSubring),
            MvPowerSeries.X 2]
          (standardFormalGroupPowerSeries hπ))
        (fun j => B 1 j + B 2 j) :=
    standardFormalGroupPowerSeries_subst_hasLinearTerm
      hπ (hX 1) (hX 2)
  have hIF₁₂ :
      Intertwines (standardSeries hπ) (standardSeries hπ)
        (MvPowerSeries.subst
          ![
            (MvPowerSeries.X 1 :
              MvPowerSeries (Fin 3) F.valuationSubring),
            MvPowerSeries.X 2]
          (standardFormalGroupPowerSeries hπ)) :=
    standardFormalGroupPowerSeries_subst_intertwines
      hπ (hX 1) (hX 2) (hIX 1) (hIX 2)
  have hleft :=
    standardFormalGroupPowerSeries_subst_hasLinearTerm
      hπ hF₀₁ (hX 2)
  have hright :=
    standardFormalGroupPowerSeries_subst_hasLinearTerm
      hπ (hX 0) hF₁₂
  have hleft' :
      HasLinearTerm
        (MvPowerSeries.subst
          ![
            MvPowerSeries.subst
              ![
                (MvPowerSeries.X 0 :
                  MvPowerSeries (Fin 3)
                    F.valuationSubring),
                MvPowerSeries.X 1]
              (standardFormalGroupPowerSeries hπ),
            MvPowerSeries.X 2]
          (standardFormalGroupPowerSeries hπ))
        (fun _ : Fin 3 => 1) := by
    convert hleft using 1
    funext j
    fin_cases j <;> simp [B]
  have hright' :
      HasLinearTerm
        (MvPowerSeries.subst
          ![
            (MvPowerSeries.X 0 :
              MvPowerSeries (Fin 3) F.valuationSubring),
            MvPowerSeries.subst
              ![MvPowerSeries.X 1, MvPowerSeries.X 2]
              (standardFormalGroupPowerSeries hπ)]
          (standardFormalGroupPowerSeries hπ))
        (fun _ : Fin 3 => 1) := by
    convert hright using 1
    funext j
    fin_cases j <;> simp [B]
  have hIleft :=
    standardFormalGroupPowerSeries_subst_intertwines
      hπ hF₀₁ (hX 2) hIF₀₁ (hIX 2)
  have hIright :=
    standardFormalGroupPowerSeries_subst_intertwines
      hπ (hX 0) hF₁₂ (hIX 0) hIF₁₂
  exact
    eq_of_hasLinearTerm_of_intertwines hπ
      (standardSeries hπ) (standardSeries hπ)
      (fun _ : Fin 3 => 1)
      hleft' hIleft hright' hIright

theorem standardFormalGroupPowerSeries_comm :
    standardFormalGroupPowerSeries hπ =
      MvPowerSeries.subst
        ![
          (MvPowerSeries.X 1 :
            MvPowerSeries (Fin 2) F.valuationSubring),
          MvPowerSeries.X 0]
        (standardFormalGroupPowerSeries hπ) := by
  let B : Fin 2 → Fin 2 → F.valuationSubring :=
    fun i j =>
      @ite F.valuationSubring (j = i)
        (Classical.propDecidable (j = i)) 1 0
  have hX (i : Fin 2) :
      HasLinearTerm
        (MvPowerSeries.X i :
          MvPowerSeries (Fin 2) F.valuationSubring)
        (B i) := by
    simpa [B] using
      (hasLinearTerm_X (R := F.valuationSubring) i)
  have hswap :=
    standardFormalGroupPowerSeries_subst_hasLinearTerm
      hπ (hX 1) (hX 0)
  have hswap' :
      HasLinearTerm
        (MvPowerSeries.subst
          ![
            (MvPowerSeries.X 1 :
              MvPowerSeries (Fin 2) F.valuationSubring),
            MvPowerSeries.X 0]
          (standardFormalGroupPowerSeries hπ))
        (fun _ : Fin 2 => 1) := by
    convert hswap using 1
    funext j
    fin_cases j <;> simp [B]
  have hIswap :=
    standardFormalGroupPowerSeries_subst_intertwines
      hπ (hX 1) (hX 0)
        (intertwines_X (standardSeries hπ) 1)
        (intertwines_X (standardSeries hπ) 0)
  exact
    eq_of_hasLinearTerm_of_intertwines hπ
      (standardSeries hπ) (standardSeries hπ)
      (fun _ : Fin 2 => 1)
      (standardFormalGroupPowerSeries_hasLinearTerm hπ)
      (standardFormalGroupPowerSeries_intertwines hπ)
      hswap' hIswap

noncomputable def standardFormalGroup :
    FormalGroup F.valuationSubring where
  toPowerSeries := standardFormalGroupPowerSeries hπ
  zero_constantCoeff :=
    (standardFormalGroupPowerSeries_hasLinearTerm
      hπ).constantCoeff_eq_zero
  lin_coeff_X :=
    (standardFormalGroupPowerSeries_hasLinearTerm
      hπ).coeff_single 0
  lin_coeff_Y :=
    (standardFormalGroupPowerSeries_hasLinearTerm
      hπ).coeff_single 1
  assoc := standardFormalGroupPowerSeries_assoc hπ

noncomputable instance standardFormalGroup_isComm :
    (standardFormalGroup hπ).IsComm where
  comm := standardFormalGroupPowerSeries_comm hπ

end StandardFormalGroup

section StandardEndomorphisms

variable (hπ :
  F.toCompleteDVF.valuation.IsUniformizer (π : K))

abbrev standardSeries' :
    LubinTateSeries F π :=
  standardLubinTateSeries hπ

noncomputable def standardLubinTateEndomorphism
    (a : F.valuationSubring) :
    PowerSeries F.valuationSubring :=
  recursiveIntertwiner hπ (standardSeries' hπ)
    (standardSeries' hπ) (fun _ : Unit => a)

theorem standardLubinTateEndomorphism_hasLinearTerm
    (a : F.valuationSubring) :
    HasLinearTerm (standardLubinTateEndomorphism hπ a)
      (fun _ : Unit => a) :=
  recursiveIntertwiner_hasLinearTerm hπ
    (standardSeries' hπ) (standardSeries' hπ)
    (fun _ : Unit => a)

theorem standardLubinTateEndomorphism_intertwines
    (a : F.valuationSubring) :
    Intertwines (standardSeries' hπ) (standardSeries' hπ)
      (standardLubinTateEndomorphism hπ a) :=
  recursiveIntertwiner_intertwines hπ
    (standardSeries' hπ) (standardSeries' hπ)
    (fun _ : Unit => a)

theorem existsUnique_standardLubinTateEndomorphism
    (a : F.valuationSubring) :
    ∃! f : PowerSeries F.valuationSubring,
      HasLinearTerm f (fun _ : Unit => a) ∧
        Intertwines (standardSeries' hπ) (standardSeries' hπ) f :=
  existsUnique_intertwiner hπ
    (standardSeries' hπ) (standardSeries' hπ)
    (fun _ : Unit => a)

@[simp]
theorem standardLubinTateEndomorphism_coeff_one
    (a : F.valuationSubring) :
    PowerSeries.coeff 1
      (standardLubinTateEndomorphism hπ a) = a := by
  exact
    (standardLubinTateEndomorphism_hasLinearTerm
      hπ a).coeff_single ()

theorem standardLubinTateEndomorphism_one :
    standardLubinTateEndomorphism hπ 1 =
      PowerSeries.X := by
  have hX :
      HasLinearTerm
        (PowerSeries.X :
          PowerSeries F.valuationSubring)
        (fun _ : Unit => 1) := by
    simpa [PowerSeries.X] using
      (hasLinearTerm_X (R := F.valuationSubring) ())
  exact
    eq_of_hasLinearTerm_of_intertwines hπ
      (standardSeries' hπ) (standardSeries' hπ)
      (fun _ : Unit => 1)
      (standardLubinTateEndomorphism_hasLinearTerm hπ 1)
      (standardLubinTateEndomorphism_intertwines hπ 1)
      hX (intertwines_X (standardSeries' hπ) ())

theorem standardLubinTateEndomorphism_zero :
    standardLubinTateEndomorphism hπ 0 = 0 := by
  exact
    eq_of_hasLinearTerm_of_intertwines hπ
      (standardSeries' hπ) (standardSeries' hπ)
      (fun _ : Unit => 0)
      (standardLubinTateEndomorphism_hasLinearTerm hπ 0)
      (standardLubinTateEndomorphism_intertwines hπ 0)
      hasLinearTerm_zero
      (intertwines_zero
        (standardSeries' hπ) (standardSeries' hπ))

theorem standardLubinTateEndomorphism_add
    (a b : F.valuationSubring) :
    standardLubinTateEndomorphism hπ (a + b) =
      MvPowerSeries.subst
        ![
          standardLubinTateEndomorphism hπ a,
          standardLubinTateEndomorphism hπ b]
        (standardFormalGroupPowerSeries hπ) := by
  have hright :=
    standardFormalGroupPowerSeries_subst_hasLinearTerm
      hπ
      (standardLubinTateEndomorphism_hasLinearTerm hπ a)
      (standardLubinTateEndomorphism_hasLinearTerm hπ b)
  have hright' :
      HasLinearTerm
        (MvPowerSeries.subst
          ![
            standardLubinTateEndomorphism hπ a,
            standardLubinTateEndomorphism hπ b]
          (standardFormalGroupPowerSeries hπ))
        (fun _ : Unit => a + b) := by
    simpa using hright
  have hIright :=
    standardFormalGroupPowerSeries_subst_intertwines
      hπ
      (standardLubinTateEndomorphism_hasLinearTerm hπ a)
      (standardLubinTateEndomorphism_hasLinearTerm hπ b)
      (standardLubinTateEndomorphism_intertwines hπ a)
      (standardLubinTateEndomorphism_intertwines hπ b)
  exact
    eq_of_hasLinearTerm_of_intertwines hπ
      (standardSeries' hπ) (standardSeries' hπ)
      (fun _ : Unit => a + b)
      (standardLubinTateEndomorphism_hasLinearTerm hπ (a + b))
      (standardLubinTateEndomorphism_intertwines hπ (a + b))
      hright' hIright

theorem standardLubinTateEndomorphism_mul
    (a b : F.valuationSubring) :
    standardLubinTateEndomorphism hπ (a * b) =
      PowerSeries.subst
        (standardLubinTateEndomorphism hπ b)
        (standardLubinTateEndomorphism hπ a) := by
  have hcomp :=
    (standardLubinTateEndomorphism_hasLinearTerm hπ a).subst
      (G := fun _ : Unit =>
        standardLubinTateEndomorphism hπ b)
      (M := fun _ : Unit => fun _ : Unit => b)
      (fun _ =>
        standardLubinTateEndomorphism_hasLinearTerm hπ b)
  have hcomp' :
      HasLinearTerm
        (PowerSeries.subst
          (standardLubinTateEndomorphism hπ b)
          (standardLubinTateEndomorphism hπ a))
        (fun _ : Unit => a * b) := by
    simpa [PowerSeries.subst_def] using hcomp
  have hIcomp :=
    (standardLubinTateEndomorphism_intertwines
      hπ a).powerSeries_subst
        (standardLubinTateEndomorphism_hasLinearTerm
          hπ a).hasSubst
        (standardLubinTateEndomorphism_intertwines hπ b)
        (standardLubinTateEndomorphism_hasLinearTerm
          hπ b).hasSubst
  exact
    eq_of_hasLinearTerm_of_intertwines hπ
      (standardSeries' hπ) (standardSeries' hπ)
      (fun _ : Unit => a * b)
      (standardLubinTateEndomorphism_hasLinearTerm hπ (a * b))
      (standardLubinTateEndomorphism_intertwines hπ (a * b))
      hcomp' hIcomp

noncomputable def standardLubinTateEndomorphismInVariable
    {σ : Type w} (a : F.valuationSubring) (i : σ) :
    MvPowerSeries σ F.valuationSubring :=
  PowerSeries.subst (MvPowerSeries.X i)
    (standardLubinTateEndomorphism hπ a)

theorem standardLubinTateEndomorphismInVariable_hasLinearTerm
    {σ : Type w} [Fintype σ]
    (a : F.valuationSubring) (i : σ) :
    HasLinearTerm
      (standardLubinTateEndomorphismInVariable hπ a i)
      (fun j => if j = i then a else 0) := by
  have h :=
    (standardLubinTateEndomorphism_hasLinearTerm hπ a).subst
      (G := fun _ : Unit =>
        (MvPowerSeries.X i :
          MvPowerSeries σ F.valuationSubring))
      (M := fun _ : Unit =>
        fun j : σ => if j = i then 1 else 0)
      (fun _ =>
        hasLinearTerm_X (R := F.valuationSubring) i)
  simpa [standardLubinTateEndomorphismInVariable,
    PowerSeries.subst_def] using h

theorem standardLubinTateEndomorphismInVariable_intertwines
    {σ : Type w} [Fintype σ]
    (a : F.valuationSubring) (i : σ) :
    Intertwines (standardSeries' hπ) (standardSeries' hπ)
      (standardLubinTateEndomorphismInVariable hπ a i) := by
  simpa [standardLubinTateEndomorphismInVariable,
    PowerSeries.subst_def] using
    (standardLubinTateEndomorphism_intertwines
      hπ a).reindex
        (standardLubinTateEndomorphism_hasLinearTerm
          hπ a).hasSubst
        (fun _ : Unit => i)

theorem standardLubinTateEndomorphism_map_formalGroup
    (a : F.valuationSubring) :
    PowerSeries.subst
        (standardFormalGroupPowerSeries hπ)
        (standardLubinTateEndomorphism hπ a) =
      MvPowerSeries.subst
        ![
          standardLubinTateEndomorphismInVariable hπ a
            (0 : Fin 2),
          standardLubinTateEndomorphismInVariable hπ a
            (1 : Fin 2)]
        (standardFormalGroupPowerSeries hπ) := by
  have hleft :=
    (standardLubinTateEndomorphism_hasLinearTerm hπ a).subst
      (G := fun _ : Unit =>
        standardFormalGroupPowerSeries hπ)
      (M := fun _ : Unit =>
        fun _ : Fin 2 => 1)
      (fun _ =>
        standardFormalGroupPowerSeries_hasLinearTerm hπ)
  have hleft' :
      HasLinearTerm
        (PowerSeries.subst
          (standardFormalGroupPowerSeries hπ)
          (standardLubinTateEndomorphism hπ a))
        (fun _ : Fin 2 => a) := by
    simpa [PowerSeries.subst_def] using hleft
  have hIleft :=
    (standardLubinTateEndomorphism_intertwines
      hπ a).powerSeries_subst
        (standardLubinTateEndomorphism_hasLinearTerm
          hπ a).hasSubst
        (standardFormalGroupPowerSeries_intertwines hπ)
        (standardFormalGroupPowerSeries_hasLinearTerm
          hπ).hasSubst
  have hright :=
    standardFormalGroupPowerSeries_subst_hasLinearTerm
      hπ
      (standardLubinTateEndomorphismInVariable_hasLinearTerm
        hπ a (0 : Fin 2))
      (standardLubinTateEndomorphismInVariable_hasLinearTerm
        hπ a (1 : Fin 2))
  have hright' :
      HasLinearTerm
        (MvPowerSeries.subst
          ![
            standardLubinTateEndomorphismInVariable hπ a
              (0 : Fin 2),
            standardLubinTateEndomorphismInVariable hπ a
              (1 : Fin 2)]
          (standardFormalGroupPowerSeries hπ))
        (fun _ : Fin 2 => a) := by
    convert hright using 1
    funext j
    fin_cases j <;> simp
  have hIright :=
    standardFormalGroupPowerSeries_subst_intertwines
      hπ
      (standardLubinTateEndomorphismInVariable_hasLinearTerm
        hπ a (0 : Fin 2))
      (standardLubinTateEndomorphismInVariable_hasLinearTerm
        hπ a (1 : Fin 2))
      (standardLubinTateEndomorphismInVariable_intertwines
        hπ a (0 : Fin 2))
      (standardLubinTateEndomorphismInVariable_intertwines
        hπ a (1 : Fin 2))
  exact
    eq_of_hasLinearTerm_of_intertwines hπ
      (standardSeries' hπ) (standardSeries' hπ)
      (fun _ : Fin 2 => a)
      hleft' hIleft hright' hIright

end StandardEndomorphisms

end SameUniformizer
end LubinTate

end
end


-- ClassFieldTheory.AlgebraicNumberTheory.Adele.RestrictedAction
section
open scoped NumberField TensorProduct
open NumberField IsDedekindDomain

noncomputable section

universe u v w

variable
    {K : Type u} {L : Type v}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L]

noncomputable abbrev relativeIdeleRestrictedMulDistribMulAction :
    MulDistribMulAction
      (L ≃ₐ[K] L) (RelativeIdeleGroup K L) where
  __ := RelativeIdeleGroup.relativeIdeleMulAction K L
  smul_one σ :=
    map_one
      (RelativeIdeleGroup.conjugationIdele K L σ)
  smul_mul σ a b :=
    map_mul
      (RelativeIdeleGroup.conjugationIdele K L σ) a b

section ScalarTensor

variable
    {A : Type w} [CommRing A] [Algebra K A]

noncomputable def scalarTensorConjugation
    (σ : L ≃ₐ[K] L) :
    A ⊗[K] L ≃ₐ[A] A ⊗[K] L := by
  let f : A ⊗[K] L →ₐ[A] A ⊗[K] L :=
    Algebra.TensorProduct.map
      (AlgHom.id A A) σ.toAlgHom
  let g : A ⊗[K] L →ₐ[A] A ⊗[K] L :=
    Algebra.TensorProduct.map
      (AlgHom.id A A) σ.symm.toAlgHom
  exact AlgEquiv.ofAlgHom f g
    (by ext x; simp [f, g])
    (by ext x; simp [f, g])

omit [NumberField K] [NumberField L]
    [FiniteDimensional K L] in
@[simp]
theorem scalarTensorConjugation_tmul
    (σ : L ≃ₐ[K] L) (a : A) (x : L) :
    scalarTensorConjugation
        (K := K) (L := L) (A := A) σ
        (a ⊗ₜ[K] x) =
      a ⊗ₜ[K] σ x :=
  rfl

omit [NumberField K] [NumberField L]
    [FiniteDimensional K L] in
theorem scalarTensorConjugation_one
    (z : A ⊗[K] L) :
    scalarTensorConjugation
        (K := K) (L := L) (A := A)
        (1 : L ≃ₐ[K] L) z = z := by
  induction z using TensorProduct.inductionOn with
  | tmul a x => simp
  | add x y hx hy => simp [hx, hy]

omit [NumberField K] [NumberField L]
    [FiniteDimensional K L] in
theorem scalarTensorConjugation_mul
    (σ τ : L ≃ₐ[K] L)
    (z : A ⊗[K] L) :
    scalarTensorConjugation
        (K := K) (L := L) (A := A) (σ * τ) z =
      scalarTensorConjugation
        (K := K) (L := L) (A := A) σ
        (scalarTensorConjugation
          (K := K) (L := L) (A := A) τ z) := by
  induction z using TensorProduct.inductionOn with
  | tmul a x => simp
  | add x y hx hy => simp [hx, hy]

noncomputable abbrev scalarTensorUnitsAction :
    MulDistribMulAction
      (L ≃ₐ[K] L) (A ⊗[K] L)ˣ where
  smul σ z :=
    Units.mapEquiv
      (scalarTensorConjugation
        (K := K) (L := L) (A := A) σ).toMulEquiv z
  one_smul z := by
    apply Units.ext
    exact scalarTensorConjugation_one
      (K := K) (L := L) (A := A)
      (z : A ⊗[K] L)
  mul_smul σ τ z := by
    apply Units.ext
    exact scalarTensorConjugation_mul
      (K := K) (L := L) (A := A)
      σ τ (z : A ⊗[K] L)
  smul_one σ := by
    apply Units.ext
    exact
      (scalarTensorConjugation
        (K := K) (L := L) (A := A) σ).map_one
  smul_mul σ x y := by
    apply Units.ext
    exact
      (scalarTensorConjugation
        (K := K) (L := L) (A := A) σ).map_mul
        (x : A ⊗[K] L) (y : A ⊗[K] L)

omit [NumberField K] [NumberField L]
    [FiniteDimensional K L] in
@[simp]
theorem scalarTensorUnitsAction_coe
    (σ : L ≃ₐ[K] L)
    (z : (A ⊗[K] L)ˣ) :
    letI := scalarTensorUnitsAction
      (K := K) (L := L) (A := A)
    ((σ • z : (A ⊗[K] L)ˣ) :
        A ⊗[K] L) =
      scalarTensorConjugation
        (K := K) (L := L) (A := A) σ
        (z : A ⊗[K] L) :=
  rfl

end ScalarTensor

omit [NumberField L] [FiniteDimensional K L] in

theorem relativeAdeleInfiniteComponent_conjugation
    (w : InfinitePlace K)
    (σ : L ≃ₐ[K] L)
    (z : RelativeAdeleRing K L) :
    relativeAdeleInfiniteComponent
        (K := K) (L := L) w
        (RelativeIdeleGroup.conjugation K L σ z) =
      scalarTensorConjugation
        (K := K) (L := L)
        (A := w.Completion) σ
        (relativeAdeleInfiniteComponent
          (K := K) (L := L) w z) := by
  induction z using TensorProduct.inductionOn with
  | tmul a x => rfl
  | add x y hx hy => simp [hx, hy]

omit [NumberField L] [FiniteDimensional K L] in

theorem relativeAdeleFiniteComponent_conjugation
    (w : HeightOneSpectrum (𝓞 K))
    (σ : L ≃ₐ[K] L)
    (z : RelativeAdeleRing K L) :
    relativeAdeleFiniteComponent
        (K := K) (L := L) w
        (RelativeIdeleGroup.conjugation K L σ z) =
      scalarTensorConjugation
        (K := K) (L := L)
        (A := w.adicCompletion K) σ
        (relativeAdeleFiniteComponent
          (K := K) (L := L) w z) := by
  induction z using TensorProduct.inductionOn with
  | tmul a x => rfl
  | add x y hx hy => simp [hx, hy]

omit [NumberField L] [FiniteDimensional K L] in

theorem RelativeIdeleGroup.infiniteComponent_smul
    (w : InfinitePlace K)
    (σ : L ≃ₐ[K] L)
    (z : RelativeIdeleGroup K L) :
    letI := scalarTensorUnitsAction
      (K := K) (L := L) (A := w.Completion)
    RelativeIdeleGroup.infiniteComponent
        (K := K) (L := L) w (σ • z) =
      σ • RelativeIdeleGroup.infiniteComponent
        (K := K) (L := L) w z := by
  let _ := scalarTensorUnitsAction
    (K := K) (L := L) (A := w.Completion)
  apply Units.ext
  exact relativeAdeleInfiniteComponent_conjugation
    (K := K) (L := L) w σ
      (z : RelativeAdeleRing K L)

omit [NumberField L] [FiniteDimensional K L] in

theorem RelativeIdeleGroup.finiteComponent_smul
    (w : HeightOneSpectrum (𝓞 K))
    (σ : L ≃ₐ[K] L)
    (z : RelativeIdeleGroup K L) :
    letI := scalarTensorUnitsAction
      (K := K) (L := L)
      (A := w.adicCompletion K)
    RelativeIdeleGroup.finiteComponent
        (K := K) (L := L) w (σ • z) =
      σ • RelativeIdeleGroup.finiteComponent
        (K := K) (L := L) w z := by
  let _ := scalarTensorUnitsAction
    (K := K) (L := L)
    (A := w.adicCompletion K)
  apply Units.ext
  exact relativeAdeleFiniteComponent_conjugation
    (K := K) (L := L) w σ
      (z : RelativeAdeleRing K L)

noncomputable abbrev relativeLocalIdeleDataMulDistribMulAction :
    MulDistribMulAction
      (L ≃ₐ[K] L)
      (RelativeLocalIdeleData
        (K := K) (L := L)) := by
  letI : MulDistribMulAction
      (L ≃ₐ[K] L) (RelativeIdeleGroup K L) :=
    relativeIdeleRestrictedMulDistribMulAction
      (K := K) (L := L)
  let e :=
    relativeIdeleMulEquivLocalData
      (K := K) (L := L)
  exact
    { smul := fun σ a => e (σ • e.symm a)
      one_smul := by
        intro a
        change e (1 • e.symm a) = a
        rw [one_smul, e.apply_symm_apply]
      mul_smul := by
        intro σ τ a
        change
          e ((σ * τ) • e.symm a) =
            e (σ • e.symm (e (τ • e.symm a)))
        rw [e.symm_apply_apply, mul_smul]
      smul_one := by
        intro σ
        change e (σ • e.symm 1) = 1
        rw [e.symm.map_one, smul_one, e.map_one]
      smul_mul := by
        intro σ a b
        change
          e (σ • e.symm (a * b)) =
            e (σ • e.symm a) *
              e (σ • e.symm b)
        rw [e.symm.map_mul,
          MulDistribMulAction.smul_mul, e.map_mul] }

omit [NumberField L] in

theorem relativeIdeleMulEquivLocalData_smul
    (σ : L ≃ₐ[K] L)
    (z : RelativeIdeleGroup K L) :
    letI :=
      relativeIdeleRestrictedMulDistribMulAction
        (K := K) (L := L)
    letI :=
      relativeLocalIdeleDataMulDistribMulAction
        (K := K) (L := L)
    relativeIdeleMulEquivLocalData
        (K := K) (L := L) (σ • z) =
      σ • relativeIdeleMulEquivLocalData
        (K := K) (L := L) z := by
  let _ :=
    relativeIdeleRestrictedMulDistribMulAction
      (K := K) (L := L)
  let _ :=
    relativeLocalIdeleDataMulDistribMulAction
      (K := K) (L := L)
  change
    relativeIdeleMulEquivLocalData
        (K := K) (L := L) (σ • z) =
      relativeIdeleMulEquivLocalData
        (K := K) (L := L)
        (σ •
          (relativeIdeleMulEquivLocalData
            (K := K) (L := L)).symm
            (relativeIdeleMulEquivLocalData
              (K := K) (L := L) z))
  rw [(relativeIdeleMulEquivLocalData
    (K := K) (L := L)).symm_apply_apply]

omit [NumberField L] in

theorem RelativeLocalIdeleData.infinite_smul
    (σ : L ≃ₐ[K] L)
    (a : RelativeLocalIdeleData (K := K) (L := L))
    (w : InfinitePlace K) :
    letI :=
      relativeIdeleRestrictedMulDistribMulAction
        (K := K) (L := L)
    letI :=
      relativeLocalIdeleDataMulDistribMulAction
        (K := K) (L := L)
    letI := scalarTensorUnitsAction
      (K := K) (L := L) (A := w.Completion)
    (σ • a).infinite w =
      σ • a.infinite w := by
  let _ :=
    relativeIdeleRestrictedMulDistribMulAction
      (K := K) (L := L)
  let _ :=
    relativeLocalIdeleDataMulDistribMulAction
      (K := K) (L := L)
  let _ := scalarTensorUnitsAction
    (K := K) (L := L) (A := w.Completion)
  change
    RelativeIdeleGroup.infiniteComponent
        (K := K) (L := L) w
        (σ • relativeIdeleOfLocalData
          (K := K) (L := L) a) =
      σ • a.infinite w
  rw [RelativeIdeleGroup.infiniteComponent_smul,
    relativeIdeleOfLocalData_infiniteComponent]

omit [NumberField L] in

theorem RelativeLocalIdeleData.finite_smul
    (σ : L ≃ₐ[K] L)
    (a : RelativeLocalIdeleData (K := K) (L := L))
    (w : HeightOneSpectrum (𝓞 K)) :
    letI :=
      relativeIdeleRestrictedMulDistribMulAction
        (K := K) (L := L)
    letI :=
      relativeLocalIdeleDataMulDistribMulAction
        (K := K) (L := L)
    letI := scalarTensorUnitsAction
      (K := K) (L := L)
      (A := w.adicCompletion K)
    (σ • a).finite w =
      σ • a.finite w := by
  let _ :=
    relativeIdeleRestrictedMulDistribMulAction
      (K := K) (L := L)
  let _ :=
    relativeLocalIdeleDataMulDistribMulAction
      (K := K) (L := L)
  let _ := scalarTensorUnitsAction
    (K := K) (L := L)
    (A := w.adicCompletion K)
  change
    RelativeIdeleGroup.finiteComponent
        (K := K) (L := L) w
        (σ • relativeIdeleOfLocalData
          (K := K) (L := L) a) =
      σ • a.finite w
  rw [RelativeIdeleGroup.finiteComponent_smul,
    relativeIdeleOfLocalData_finiteComponent]
end
end


-- ClassFieldTheory.LubinTate.FiniteLevel.NormSubgroup
section
noncomputable section

universe u v

namespace LubinTate

open LocalFieldTheory.DiscreteValuationField

variable {K : Type u} [Field K]

def standardLubinTateNormSubgroup
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (n : ℕ) : Subgroup Kˣ :=
  LocalFieldTheory.localNormSubgroup K
    (standardLubinTateLevelField hπ n)

noncomputable def standardLubinTateBaseUniformizerUnit
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) :
    Kˣ :=
  Units.mk0 (π : K) hπ.ne_zero

@[simp]
theorem standardLubinTateBaseUniformizerUnit_coe
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) :
    (standardLubinTateBaseUniformizerUnit hπ : K) = (π : K) :=
  rfl

theorem standardLubinTateBaseUniformizerUnit_mem_normSubgroup
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (n : ℕ) :
    standardLubinTateBaseUniformizerUnit hπ ∈
      standardLubinTateNormSubgroup hπ n := by
  let : FiniteDimensional K (standardLubinTateLevelField hπ n) :=
    standardLubinTateLevelField_finiteDimensional hπ n
  let y : (standardLubinTateLevelField hπ n)ˣ :=
    Units.mk0 (-standardLubinTateLevelGenerator hπ n)
      (neg_ne_zero.mpr (by
        intro hzero
        apply chosenStandardLubinTatePrimitiveRoot_ne_zero hπ n
        simpa using congrArg Subtype.val hzero))
  have hyNorm :
      LocalFieldTheory.normUnits K
          (standardLubinTateLevelField hπ n) y =
        standardLubinTateBaseUniformizerUnit hπ := by
    apply Units.ext
    exact standardLubinTate_norm_neg_levelGenerator hπ n
  have hyMem :
      LocalFieldTheory.normUnits K
          (standardLubinTateLevelField hπ n) y ∈
        LocalFieldTheory.localNormSubgroup K
          (standardLubinTateLevelField hπ n) :=
    ⟨y, rfl⟩
  rw [hyNorm] at hyMem
  exact hyMem

theorem standardLubinTateBaseUniformizerUnit_inv_mem_normSubgroup
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (n : ℕ) :
    (standardLubinTateBaseUniformizerUnit hπ)⁻¹ ∈
      standardLubinTateNormSubgroup hπ n :=
  (standardLubinTateNormSubgroup hπ n).inv_mem
    (standardLubinTateBaseUniformizerUnit_mem_normSubgroup hπ n)

theorem standardLubinTateBaseUniformizerUnit_zpowers_le_normSubgroup
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (n : ℕ) :
    Subgroup.zpowers (standardLubinTateBaseUniformizerUnit hπ) ≤
      standardLubinTateNormSubgroup hπ n := by
  rw [Subgroup.zpowers_le]
  exact standardLubinTateBaseUniformizerUnit_mem_normSubgroup hπ n

theorem standardLubinTateBaseUniformizerUnit_inv_zpowers_le_normSubgroup
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (n : ℕ) :
    Subgroup.zpowers ((standardLubinTateBaseUniformizerUnit hπ)⁻¹) ≤
      standardLubinTateNormSubgroup hπ n := by
  rw [Subgroup.zpowers_le]
  exact standardLubinTateBaseUniformizerUnit_inv_mem_normSubgroup hπ n

end LubinTate

end
end


-- ValuedFieldTheory.LocalField.NonarchimedeanLocalField.UnramifiedFrobenius
section
namespace LocalFieldTheory

noncomputable section

universe u

open scoped ValuativeRel
open LocalFieldTheory.IsNonarchimedeanLocalField

noncomputable def residueExtensionArithmeticFrobeniusOfValuationExtension
    (K L : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)] :
    𝓀[L] ≃ₐ[𝓀[K]] 𝓀[L] := by
  letI := Fintype.ofFinite 𝓀[K]
  letI : Algebra.IsAlgebraic 𝓀[K] 𝓀[L] := inferInstance
  exact FiniteField.frobeniusAlgEquivOfAlgebraic 𝓀[K] 𝓀[L]

theorem residueExtensionArithmeticFrobeniusOfValuationExtension_apply
    (K L : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    (x : 𝓀[L]) :
    residueExtensionArithmeticFrobeniusOfValuationExtension K L x =
      x ^ Nat.card 𝓀[K] := by
  let := Fintype.ofFinite 𝓀[K]
  let : Algebra.IsAlgebraic 𝓀[K] 𝓀[L] := inferInstance
  change
    FiniteField.frobeniusAlgEquivOfAlgebraic 𝓀[K] 𝓀[L] x =
      x ^ Nat.card 𝓀[K]
  simp [Nat.card_eq_fintype_card]

theorem residueExtensionArithmeticFrobeniusOfValuationExtension_preserves_base
    (K L : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    (x : 𝓀[K]) :
    residueExtensionArithmeticFrobeniusOfValuationExtension K L
        (algebraMap 𝓀[K] 𝓀[L] x) =
      algebraMap 𝓀[K] 𝓀[L] x := by
  let := Fintype.ofFinite 𝓀[K]
  let : Algebra.IsAlgebraic 𝓀[K] 𝓀[L] := inferInstance
  simp [residueExtensionArithmeticFrobeniusOfValuationExtension]

theorem orderOf_residueExtensionArithmeticFrobeniusOfValuationExtension
    (K L : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)] :
    orderOf (residueExtensionArithmeticFrobeniusOfValuationExtension K L) =
      Module.finrank 𝓀[K] 𝓀[L] := by
  let := Fintype.ofFinite 𝓀[K]
  let : Algebra.IsAlgebraic 𝓀[K] 𝓀[L] := inferInstance
  simpa [residueExtensionArithmeticFrobeniusOfValuationExtension] using
    (FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic
      (K := 𝓀[K]) (L := 𝓀[L]))

theorem orderOf_residueExtensionArithmeticFrobeniusOfUnramifiedValuation
    (K L : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L]
    [FiniteDimensional K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [Module.Finite 𝒪[K] 𝒪[L]]
    [LocalFieldTheory.IsNonarchimedeanLocalField.IsUnramifiedValuedExtension K L] :
    orderOf (residueExtensionArithmeticFrobeniusOfValuationExtension K L) =
      Module.finrank K L := by
  rw [orderOf_residueExtensionArithmeticFrobeniusOfValuationExtension K L,
    LocalFieldTheory.IsNonarchimedeanLocalField.unramifiedValuation_residue_finrank_eq_finrank K L]

theorem residueExtensionArithmeticFrobeniusOfValuationExtension_generates
    (K L : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)] :
    ∀ σ : 𝓀[L] ≃ₐ[𝓀[K]] 𝓀[L],
      σ ∈ Subgroup.zpowers (residueExtensionArithmeticFrobeniusOfValuationExtension K L) := by
  let := Fintype.ofFinite 𝓀[K]
  let : Algebra.IsAlgebraic 𝓀[K] 𝓀[L] := inferInstance
  intro σ
  rcases
      (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow
        (K := 𝓀[K]) (L := 𝓀[L])).2 σ with
    ⟨n, hn⟩
  refine ⟨(n : ℕ), ?_⟩
  rw [← hn]
  simp [residueExtensionArithmeticFrobeniusOfValuationExtension]

noncomputable def arithmeticFrobeniusOfUnramifiedValuation
    (K L : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L] [Module.Finite 𝒪[K] 𝒪[L]]
    [LocalFieldTheory.IsNonarchimedeanLocalField.IsUnramifiedValuedExtension K L] :
    Gal(L / K) :=
  (galoisGroupEquivResidueAlgEquivOfUnramifiedValuationOfIsIntegralClosure K L).symm
    (residueExtensionArithmeticFrobeniusOfValuationExtension K L)

@[simp]
theorem galoisGroupEquivResidueAlgEquivOfUnramifiedValuationOfIsIntegralClosure_arithmeticFrobenius
    (K L : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L] [Module.Finite 𝒪[K] 𝒪[L]]
    [LocalFieldTheory.IsNonarchimedeanLocalField.IsUnramifiedValuedExtension K L] :
    galoisGroupEquivResidueAlgEquivOfUnramifiedValuationOfIsIntegralClosure K L
        (arithmeticFrobeniusOfUnramifiedValuation K L) =
      residueExtensionArithmeticFrobeniusOfValuationExtension K L := by
  simp [arithmeticFrobeniusOfUnramifiedValuation]

@[simp]
theorem galoisGroupResidueAlgEquivOfIsIntegralClosure_arithmeticFrobenius
    (K L : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L] [Module.Finite 𝒪[K] 𝒪[L]]
    [LocalFieldTheory.IsNonarchimedeanLocalField.IsUnramifiedValuedExtension K L] :
    galoisGroupResidueAlgEquivOfIsIntegralClosure K L
        (arithmeticFrobeniusOfUnramifiedValuation K L) =
      residueExtensionArithmeticFrobeniusOfValuationExtension K L := by
  simpa [galoisGroupEquivResidueAlgEquivOfUnramifiedValuationOfIsIntegralClosure_apply]
    using
      galoisGroupEquivResidueAlgEquivOfUnramifiedValuationOfIsIntegralClosure_arithmeticFrobenius
        K L

theorem galoisGroupResidueAlgEquivOfIsIntegralClosure_arithmeticFrobenius_apply
    (K L : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L] [Module.Finite 𝒪[K] 𝒪[L]]
    [LocalFieldTheory.IsNonarchimedeanLocalField.IsUnramifiedValuedExtension K L]
    (x : 𝓀[L]) :
    galoisGroupResidueAlgEquivOfIsIntegralClosure K L
        (arithmeticFrobeniusOfUnramifiedValuation K L) x =
      x ^ Nat.card 𝓀[K] := by
  rw [galoisGroupResidueAlgEquivOfIsIntegralClosure_arithmeticFrobenius]
  exact residueExtensionArithmeticFrobeniusOfValuationExtension_apply K L x

theorem eq_of_simple_roots_of_residue_eq
    {R : Type*} [CommRing R] [IsDomain R] [IsLocalRing R]
    {f : Polynomial R} {a b : R}
    (ha : f.IsRoot a) (hb : f.IsRoot b)
    (hres : IsLocalRing.residue R b = IsLocalRing.residue R a)
    (hderiv : IsUnit (f.derivative.eval a)) :
    b = a := by
  let q : Polynomial R := f /ₘ (Polynomial.X - Polynomial.C a)
  have hfactor : (Polynomial.X - Polynomial.C a) * q = f := by
    dsimp [q]
    rw [Polynomial.mul_divByMonic_eq_iff_isRoot]
    exact ha
  have hqEval : q.eval a = f.derivative.eval a := by
    simpa [q] using
      ValuationTheory.DiscreteValuationField.divByMonic_X_sub_C_eval_eq_derivative_eval f a
  have hqUnit : IsUnit (q.eval a) := by
    simpa [hqEval] using hderiv
  have hqResidue :
      IsLocalRing.residue R (q.eval b) =
        IsLocalRing.residue R (q.eval a) := by
    calc
      IsLocalRing.residue R (q.eval b) =
          (q.map (IsLocalRing.residue R)).eval
            (IsLocalRing.residue R b) := by
        exact (Polynomial.eval_map_apply
          (f := IsLocalRing.residue R) (p := q) b).symm
      _ = (q.map (IsLocalRing.residue R)).eval
            (IsLocalRing.residue R a) := by rw [hres]
      _ = IsLocalRing.residue R (q.eval a) := by
        exact Polynomial.eval_map_apply
          (f := IsLocalRing.residue R) (p := q) a
  have hqResidueNe : IsLocalRing.residue R (q.eval b) ≠ 0 := by
    rw [hqResidue]
    exact (IsLocalRing.residue_ne_zero_iff_isUnit (q.eval a)).2 hqUnit
  have hqNe : q.eval b ≠ 0 := by
    intro hzero
    exact hqResidueNe (by rw [hzero, map_zero])
  have hmul : (b - a) * q.eval b = 0 := by
    have hbEval : ((Polynomial.X - Polynomial.C a) * q).eval b = 0 := by
      rw [hfactor]
      exact Polynomial.IsRoot.def.mp hb
    simpa [Polynomial.eval_mul, Polynomial.eval_sub] using hbEval
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hqNe)

theorem arithmeticFrobeniusOfUnramifiedValuation_apply_primitiveRoot
    (K L : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L] [Module.Finite 𝒪[K] 𝒪[L]]
    [LocalFieldTheory.IsNonarchimedeanLocalField.IsUnramifiedValuedExtension K L]
    {n : Nat} {ζ : L} (hζ : IsPrimitiveRoot ζ n)
    (hcoprime : (Nat.card 𝓀[K]).Coprime n) :
    arithmeticFrobeniusOfUnramifiedValuation K L ζ =
      ζ ^ Nat.card 𝓀[K] := by
  classical
  let := Fintype.ofFinite 𝓀[K]
  obtain ⟨d, hp, hcard⟩ :=
    FiniteField.card 𝓀[K] (ringChar 𝓀[K])
  have hpCard : ringChar 𝓀[K] ∣ Nat.card 𝓀[K] := by
    rw [Nat.card_eq_fintype_card, hcard]
    exact dvd_pow_self (ringChar 𝓀[K]) d.ne_zero
  have hnChar : ¬ringChar 𝓀[K] ∣ n :=
    hp.coprime_iff_not_dvd.mp (hcoprime.coprime_dvd_left hpCard)
  have hnK : (n : 𝓀[K]) ≠ 0 := by
    intro hzero
    exact hnChar ((ringChar.spec 𝓀[K] n).mp hzero)
  have hnL : (n : 𝓀[L]) ≠ 0 := by
    intro hzero
    apply hnK
    apply (algebraMap 𝓀[K] 𝓀[L]).injective
    calc
      algebraMap 𝓀[K] 𝓀[L] (n : 𝓀[K]) = (n : 𝓀[L]) := map_natCast _ n
      _ = 0 := hzero
      _ = algebraMap 𝓀[K] 𝓀[L] 0 := (map_zero _).symm
  have hn : n ≠ 0 := by
    intro hzero
    exact hnK (by simp [hzero])
  have hζIntegral : IsIntegral 𝒪[K] ζ := by
    apply IsIntegral.of_pow (Nat.pos_iff_ne_zero.mpr hn)
    rw [hζ.pow_eq_one]
    exact isIntegral_one
  rcases
      (IsIntegralClosure.isIntegral_iff
        (A := 𝒪[L]) (R := 𝒪[K]) (B := L)).1 hζIntegral with
    ⟨a, ha⟩
  change (a : L) = ζ at ha
  let φ : Gal(L / K) :=
    arithmeticFrobeniusOfUnramifiedValuation K L
  let b : 𝒪[L] :=
    galoisGroupIntegerRingEquivOfIsIntegralClosure K L φ a
  let c : 𝒪[L] := a ^ Nat.card 𝓀[K]
  let f : Polynomial 𝒪[L] := Polynomial.X ^ n - 1
  have haPow : a ^ n = 1 := by
    apply 𝒪[L].subtype_injective
    change (a : L) ^ n = 1
    rw [ha]
    exact hζ.pow_eq_one
  have hbPow : b ^ n = 1 := by
    have hφa : φ (a : L) ^ n = 1 := by
      rw [ha]
      simpa using congrArg φ hζ.pow_eq_one
    apply 𝒪[L].subtype_injective
    simpa [b] using hφa
  have hcPow : c ^ n = 1 := by
    change (a ^ Nat.card 𝓀[K]) ^ n = 1
    rw [← pow_mul, Nat.mul_comm, pow_mul, haPow, one_pow]
  have hbRoot : f.IsRoot b := by
    rw [Polynomial.IsRoot.def]
    simp [f, hbPow]
  have hcRoot : f.IsRoot c := by
    rw [Polynomial.IsRoot.def]
    simp [f, hcPow]
  have hres :
      IsLocalRing.residue 𝒪[L] b =
        IsLocalRing.residue 𝒪[L] c := by
    calc
      IsLocalRing.residue 𝒪[L] b =
          galoisGroupResidueAlgEquivOfIsIntegralClosure K L φ
            (IsLocalRing.residue 𝒪[L] a) := by
        exact
          (galoisGroupResidueFieldEquivOfIsIntegralClosure_residue
            K L φ a).symm
      _ = (IsLocalRing.residue 𝒪[L] a) ^ Nat.card 𝓀[K] := by
        simpa [φ] using
          galoisGroupResidueAlgEquivOfIsIntegralClosure_arithmeticFrobenius_apply
            K L (IsLocalRing.residue 𝒪[L] a)
      _ = IsLocalRing.residue 𝒪[L] c := by
        simp [c]
  have hnUnit : IsUnit (n : 𝒪[L]) := by
    apply (IsLocalRing.residue_ne_zero_iff_isUnit (n : 𝒪[L])).1
    simpa using hnL
  have hcUnit : IsUnit c :=
    IsUnit.of_pow_eq_one hcPow hn
  have hderiv : IsUnit (f.derivative.eval c) := by
    simpa [f, Polynomial.derivative_sub, Polynomial.derivative_one,
      Polynomial.derivative_X_pow, Polynomial.eval_mul] using
      hnUnit.mul (hcUnit.pow (n - 1))
  have hbc : b = c :=
    eq_of_simple_roots_of_residue_eq hcRoot hbRoot hres hderiv
  have hval := congrArg (fun x : 𝒪[L] => (x : L)) hbc
  have hval' :
      φ (a : L) = (a : L) ^ Nat.card 𝓀[K] := by
    simpa [b, c] using hval
  change φ ζ = ζ ^ Nat.card 𝓀[K]
  calc
    φ ζ = φ (a : L) := by rw [ha]
    _ = (a : L) ^ Nat.card 𝓀[K] := hval'
    _ = ζ ^ Nat.card 𝓀[K] := by rw [ha]

theorem orderOf_arithmeticFrobeniusOfUnramifiedValuation
    (K L : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L] [Module.Finite 𝒪[K] 𝒪[L]]
    [LocalFieldTheory.IsNonarchimedeanLocalField.IsUnramifiedValuedExtension K L] :
    orderOf (arithmeticFrobeniusOfUnramifiedValuation K L) =
      Module.finrank K L := by
  have horder :=
    (galoisGroupEquivResidueAlgEquivOfUnramifiedValuationOfIsIntegralClosure K L).orderOf_eq
      (arithmeticFrobeniusOfUnramifiedValuation K L)
  rw [galoisGroupEquivResidueAlgEquivOfUnramifiedValuationOfIsIntegralClosure_arithmeticFrobenius]
    at horder
  exact horder.symm.trans
    (orderOf_residueExtensionArithmeticFrobeniusOfUnramifiedValuation K L)

theorem arithmeticFrobeniusOfUnramifiedValuation_generates
    (K L : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L] [Module.Finite 𝒪[K] 𝒪[L]]
    [LocalFieldTheory.IsNonarchimedeanLocalField.IsUnramifiedValuedExtension K L] :
    ∀ σ : Gal(L / K),
      σ ∈ Subgroup.zpowers (arithmeticFrobeniusOfUnramifiedValuation K L) := by
  intro σ
  let e := galoisGroupEquivResidueAlgEquivOfUnramifiedValuationOfIsIntegralClosure K L
  rcases residueExtensionArithmeticFrobeniusOfValuationExtension_generates K L (e σ) with
    ⟨i, hi⟩
  refine ⟨i, ?_⟩
  apply e.injective
  simpa [e, map_zpow,
    galoisGroupEquivResidueAlgEquivOfUnramifiedValuationOfIsIntegralClosure_arithmeticFrobenius]
    using hi

theorem arithmeticFrobeniusOfUnramifiedValuation_zpowers_eq_top
    (K L : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L] [Module.Finite 𝒪[K] 𝒪[L]]
    [LocalFieldTheory.IsNonarchimedeanLocalField.IsUnramifiedValuedExtension K L] :
    Subgroup.zpowers (arithmeticFrobeniusOfUnramifiedValuation K L) = ⊤ := by
  ext σ
  simp [arithmeticFrobeniusOfUnramifiedValuation_generates K L σ]

theorem isCyclic_galoisGroup_of_unramifiedValuation
    (K L : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L] [Module.Finite 𝒪[K] 𝒪[L]]
    [LocalFieldTheory.IsNonarchimedeanLocalField.IsUnramifiedValuedExtension K L] :
    IsCyclic Gal(L / K) := by
  rw [isCyclic_iff_exists_zpowers_eq_top]
  exact ⟨arithmeticFrobeniusOfUnramifiedValuation K L,
    arithmeticFrobeniusOfUnramifiedValuation_zpowers_eq_top K L⟩

theorem galoisGroup_card_eq_finrank_of_unramifiedValuation
    (K L : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L] [Module.Finite 𝒪[K] 𝒪[L]]
    [LocalFieldTheory.IsNonarchimedeanLocalField.IsUnramifiedValuedExtension K L] :
    Nat.card Gal(L / K) = Module.finrank K L := by
  have hcard :=
    orderOf_eq_card_of_zpowers_eq_top
      (arithmeticFrobeniusOfUnramifiedValuation_zpowers_eq_top K L)
  exact hcard.symm.trans (orderOf_arithmeticFrobeniusOfUnramifiedValuation K L)

noncomputable def galoisGroupEquivZModOfUnramifiedValuation
    (K L : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L] [Module.Finite 𝒪[K] 𝒪[L]]
    [LocalFieldTheory.IsNonarchimedeanLocalField.IsUnramifiedValuedExtension K L] :
    Gal(L / K) ≃* Multiplicative (ZMod (Module.finrank K L)) := by
  letI : IsCyclic Gal(L / K) :=
    isCyclic_galoisGroup_of_unramifiedValuation K L
  exact (galoisGroup_card_eq_finrank_of_unramifiedValuation K L) ▸
    (zmodCyclicMulEquiv (G := Gal(L / K)) inferInstance).symm

noncomputable def zmodAddEquivOfGenerator {A : Type*} [AddGroup A]
    (g : A) {n : Nat} (horder : addOrderOf g = n)
    (hgen : AddSubgroup.zmultiples g = ⊤) :
    ZMod n ≃+ A := by
  let f : { f : ℤ →+ A // f n = 0 } :=
    ⟨zmultiplesHom A g, by
      rw [← horder]
      simp [zmultiplesHom_apply]⟩
  refine AddEquiv.ofBijective (ZMod.lift n f) ⟨?_, ?_⟩
  · rw [ZMod.lift_injective]
    intro m hm
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    rw [show f.1 m = (m : ℤ) • g by rfl] at hm
    rw [← horder]
    exact (addOrderOf_dvd_iff_zsmul_eq_zero (x := g)).mpr hm
  · intro x
    have hx : x ∈ AddSubgroup.zmultiples g := by
      rw [hgen]
      exact AddSubgroup.mem_top x
    rcases hx with ⟨i, hi⟩
    exact ⟨(i : ZMod n), by simpa [f, ZMod.lift_coe] using hi⟩

theorem zmodAddEquivOfGenerator_apply_one {A : Type*} [AddGroup A]
    (g : A) {n : Nat} (horder : addOrderOf g = n)
    (hgen : AddSubgroup.zmultiples g = ⊤) :
    zmodAddEquivOfGenerator g horder hgen (1 : ZMod n) = g := by
  unfold zmodAddEquivOfGenerator
  dsimp [AddEquiv.ofBijective, Equiv.ofBijective]
  let f : { f : ℤ →+ A // f n = 0 } :=
    ⟨zmultiplesHom A g, by
      rw [← horder]
      simp [zmultiplesHom_apply]⟩
  change (ZMod.lift n f) (1 : ZMod n) = g
  have hcast : Int.castAddHom (ZMod n) (1 : ℤ) = (1 : ZMod n) := by
    simp [Int.castAddHom]
  rw [← hcast, ZMod.lift_castAddHom]
  simp [f, zmultiplesHom_apply]

lemma additive_zmultiples_eq_top_of_zpowers_eq_top {G : Type*} [Group G]
    (g : G) (hgen : Subgroup.zpowers g = ⊤) :
    AddSubgroup.zmultiples (Additive.ofMul g) = ⊤ := by
  ext x
  constructor
  · intro _
    exact AddSubgroup.mem_top x
  · intro _
    change x ∈ (AddSubgroup.zmultiples (Additive.ofMul g) : Set (Additive G))
    rw [← ofMul_image_zpowers_eq_zmultiples_ofMul]
    refine ⟨Additive.toMul x, ?_, rfl⟩
    rw [hgen]
    exact Subgroup.mem_top (Additive.toMul x)

noncomputable def zmodCyclicMulEquivOfGenerator {G : Type*} [Group G]
    (g : G) {n : Nat} (horder : orderOf g = n)
    (hgen : Subgroup.zpowers g = ⊤) :
    Multiplicative (ZMod n) ≃* G :=
  AddEquiv.toMultiplicative <|
    zmodAddEquivOfGenerator (Additive.ofMul g)
      (by simpa [addOrderOf_ofMul_eq_orderOf] using horder)
      (additive_zmultiples_eq_top_of_zpowers_eq_top g hgen)

theorem zmodCyclicMulEquivOfGenerator_apply_one {G : Type*} [Group G]
    (g : G) {n : Nat} (horder : orderOf g = n)
    (hgen : Subgroup.zpowers g = ⊤) :
    zmodCyclicMulEquivOfGenerator g horder hgen
      (Multiplicative.ofAdd (1 : ZMod n)) = g := by
  unfold zmodCyclicMulEquivOfGenerator
  change Additive.toMul
      (zmodAddEquivOfGenerator (Additive.ofMul g)
        (by simpa [addOrderOf_ofMul_eq_orderOf] using horder)
        (additive_zmultiples_eq_top_of_zpowers_eq_top g hgen) (1 : ZMod n)) = g
  rw [zmodAddEquivOfGenerator_apply_one]
  rfl

noncomputable def galoisGroupEquivZModOfUnramifiedValuationNormalized
    (K L : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L] [Module.Finite 𝒪[K] 𝒪[L]]
    [LocalFieldTheory.IsNonarchimedeanLocalField.IsUnramifiedValuedExtension K L] :
    Gal(L / K) ≃* Multiplicative (ZMod (Module.finrank K L)) :=
  (zmodCyclicMulEquivOfGenerator
    (arithmeticFrobeniusOfUnramifiedValuation K L)
    (orderOf_arithmeticFrobeniusOfUnramifiedValuation K L)
    (arithmeticFrobeniusOfUnramifiedValuation_zpowers_eq_top K L)).symm

@[simp]
theorem galoisGroupEquivZModOfUnramifiedValuationNormalized_arithmeticFrobenius
    (K L : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L] [Module.Finite 𝒪[K] 𝒪[L]]
    [LocalFieldTheory.IsNonarchimedeanLocalField.IsUnramifiedValuedExtension K L] :
    galoisGroupEquivZModOfUnramifiedValuationNormalized K L
        (arithmeticFrobeniusOfUnramifiedValuation K L) =
      Multiplicative.ofAdd (1 : ZMod (Module.finrank K L)) := by
  let e :=
    zmodCyclicMulEquivOfGenerator
      (arithmeticFrobeniusOfUnramifiedValuation K L)
      (orderOf_arithmeticFrobeniusOfUnramifiedValuation K L)
      (arithmeticFrobeniusOfUnramifiedValuation_zpowers_eq_top K L)
  change e.symm (arithmeticFrobeniusOfUnramifiedValuation K L) =
    Multiplicative.ofAdd (1 : ZMod (Module.finrank K L))
  rw [← zmodCyclicMulEquivOfGenerator_apply_one
    (arithmeticFrobeniusOfUnramifiedValuation K L)
    (orderOf_arithmeticFrobeniusOfUnramifiedValuation K L)
    (arithmeticFrobeniusOfUnramifiedValuation_zpowers_eq_top K L)]
  exact e.symm_apply_apply _

@[simp]
theorem galoisGroupEquivZModOfUnramifiedValuationNormalized_arithmeticFrobenius_zpow
    (K L : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L] [Module.Finite 𝒪[K] 𝒪[L]]
    [LocalFieldTheory.IsNonarchimedeanLocalField.IsUnramifiedValuedExtension K L] (m : Int) :
    galoisGroupEquivZModOfUnramifiedValuationNormalized K L
        ((arithmeticFrobeniusOfUnramifiedValuation K L) ^ m) =
      Multiplicative.ofAdd (m : ZMod (Module.finrank K L)) := by
  rw [map_zpow, galoisGroupEquivZModOfUnramifiedValuationNormalized_arithmeticFrobenius]
  rw [← ofAdd_zsmul]
  simp [zsmul_eq_mul]

end
end LocalFieldTheory
end


-- GaloisCohomology.Cyclic.Herbrand.HerbrandLowDegree.Index
section
noncomputable section

namespace CyclicCohomology

open CyclicCohomology.ProfiniteCohomology.Herbrand

universe uG uA

variable {G : Type uG} {A : Type uA}
    [Group G] [Fintype G]
    [CommGroup A] [MulDistribMulAction G A]

theorem herbrandH0_card_eq_mul_herbrandHMinusOne_card
    (σ : G) (n : ℕ)
    [Finite (HerbrandH0 G A)]
    [Finite (HerbrandHMinusOne G A σ)]
    (hquotient :
      herbrandQuotient (G := G) (A := A) σ = n) :
    Nat.card (HerbrandH0 G A) =
      n * Nat.card
        (HerbrandHMinusOne G A σ) := by
  rw [herbrandQuotient_eq_card_ratio] at hquotient
  have hden :
      ((Nat.card
          (HerbrandHMinusOne G A σ) : ℚ) ≠ 0) :=
    Nat.cast_ne_zero.mpr
      (Finite.card_pos
        (α := HerbrandHMinusOne G A σ)).ne'
  have hrat :
      (Nat.card (HerbrandH0 G A) : ℚ) =
        (n : ℚ) *
          Nat.card
            (HerbrandHMinusOne G A σ) :=
    (div_eq_iff hden).mp hquotient
  exact_mod_cast hrat

theorem le_herbrandH0_card_of_herbrandQuotient_eq_nat
    (σ : G) (n : ℕ)
    [Finite (HerbrandH0 G A)]
    [Finite (HerbrandHMinusOne G A σ)]
    (hquotient :
      herbrandQuotient (G := G) (A := A) σ = n) :
    n ≤ Nat.card (HerbrandH0 G A) := by
  rw [herbrandH0_card_eq_mul_herbrandHMinusOne_card
    σ n hquotient]
  calc
    n = n * 1 := by simp
    _ ≤ n *
        Nat.card
          (HerbrandHMinusOne G A σ) :=
      Nat.mul_le_mul_left n
        (Finite.card_pos
          (α := HerbrandHMinusOne G A σ))

theorem lowDegree_card_eq_of_herbrandQuotient_eq_nat_of_le
    (σ : G) (n : ℕ) (hn : 0 < n)
    [Finite (HerbrandH0 G A)]
    [Finite (HerbrandHMinusOne G A σ)]
    (hquotient :
      herbrandQuotient (G := G) (A := A) σ = n)
    (hle : Nat.card (HerbrandH0 G A) ≤ n) :
    Nat.card (HerbrandH0 G A) = n ∧
      Nat.card (HerbrandHMinusOne G A σ) = 1 := by
  let a := Nat.card (HerbrandH0 G A)
  let b := Nat.card (HerbrandHMinusOne G A σ)
  have hmul : a = n * b :=
    herbrandH0_card_eq_mul_herbrandHMinusOne_card
      σ n hquotient
  have hb : 1 ≤ b :=
    Finite.card_pos
      (α := HerbrandHMinusOne G A σ)
  have hnle : n ≤ a := by
    rw [hmul]
    simpa using Nat.mul_le_mul_left n hb
  have ha : a = n :=
    Nat.le_antisymm hle hnle
  refine ⟨ha, ?_⟩
  have hcancel : n * b = n * 1 := by
    rw [← hmul, ha, mul_one]
  exact Nat.eq_of_mul_eq_mul_left hn hcancel

theorem herbrandHMinusOne_subsingleton_of_herbrandQuotient_eq_nat_of_le
    (σ : G) (n : ℕ) (hn : 0 < n)
    [Finite (HerbrandH0 G A)]
    [Finite (HerbrandHMinusOne G A σ)]
    (hquotient :
      herbrandQuotient (G := G) (A := A) σ = n)
    (hle : Nat.card (HerbrandH0 G A) ≤ n) :
    Subsingleton (HerbrandHMinusOne G A σ) := by
  have hcard :
      Nat.card (HerbrandHMinusOne G A σ) = 1 := by
    exact
      (lowDegree_card_eq_of_herbrandQuotient_eq_nat_of_le
        σ n hn hquotient hle).2
  exact (Nat.card_eq_one_iff_unique.mp hcard).1

end CyclicCohomology
end
end

