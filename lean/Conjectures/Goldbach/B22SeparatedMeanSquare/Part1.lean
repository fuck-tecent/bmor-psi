import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Tactic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FinCases
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.NumberTheory.Divisors
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Tactic.Choose
import Mathlib.Algebra.BigOperators.Option
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Int.GCD
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Basic.Real.Basic
import Conjectures.Goldbach.B13BilateralVaughanReduction
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.BigOperators.Module

section

open Finset

namespace B22SeparatedMeanSquareProof

/-- The scale and position of a half-open interval of length a power of two. -/
abbrev DyadicCell := ℕ × ℕ

def dyadicCell (c : DyadicCell) : Finset ℕ :=
  Ico (c.2 * 2 ^ c.1) ((c.2 + 1) * 2 ^ c.1)

private def doubleCell : DyadicCell ↪ DyadicCell where
  toFun c := (c.1 + 1, c.2)
  inj' := by
    intro a b h
    have h' : (a.1 + 1, a.2) = (b.1 + 1, b.2) := h
    have hFirst := congrArg Prod.fst h'
    have hSecond := congrArg Prod.snd h'
    exact Prod.ext (Nat.succ.inj hFirst) hSecond

private def boundaryCell (b x : ℕ) : Finset DyadicCell :=
  if b % 2 = 1 then {(0, x)} else ∅

/-- Peel off at most two singletons, and divide the remaining interval by two. -/
def dyadicIntervalCells : ℕ → ℕ → ℕ → Finset DyadicCell
  | 0, lo, hi => if lo < hi then {(0, 0)} else ∅
  | depth + 1, lo, hi =>
      if lo < hi then
        ((dyadicIntervalCells depth ((lo + 1) / 2) (hi / 2)).map doubleCell ∪
          boundaryCell lo lo) ∪ boundaryCell hi (hi - 1)
      else ∅

private theorem mem_dyadicCell_zero (x j : ℕ) :
    x ∈ dyadicCell (0, j) ↔ x = j := by
  simp only [dyadicCell, pow_zero, Nat.mul_one, mem_Ico]
  omega

private theorem mem_dyadicCell_double (c : DyadicCell) (x : ℕ) :
    x ∈ dyadicCell (doubleCell c) ↔ x / 2 ∈ dyadicCell c := by
  simp only [dyadicCell, mem_Ico]
  change (c.2 * 2 ^ (c.1 + 1) ≤ x ∧ x < (c.2 + 1) * 2 ^ (c.1 + 1)) ↔
    c.2 * 2 ^ c.1 ≤ x / 2 ∧ x / 2 < (c.2 + 1) * 2 ^ c.1
  simp only [pow_succ, ← Nat.mul_assoc]
  exact and_congr (Nat.le_div_iff_mul_le (by decide : 0 < (2 : ℕ))).symm
    (Nat.div_lt_iff_lt_mul (by decide : 0 < (2 : ℕ))).symm

private theorem mem_boundaryCell {b x : ℕ} {c : DyadicCell} :
    c ∈ boundaryCell b x ↔ b % 2 = 1 ∧ c = (0, x) := by
  by_cases h : b % 2 = 1 <;> simp [boundaryCell, h]

private theorem doubleCell_disjoint_boundary (C : Finset DyadicCell) (b x : ℕ) :
    Disjoint (C.map doubleCell) (boundaryCell b x) := by
  refine Finset.disjoint_left.mpr fun c hc hb => ?_
  obtain ⟨a, _, ha⟩ := mem_map.mp hc
  have hz := congrArg Prod.fst (ha.trans (mem_boundaryCell.mp hb).2)
  change a.1 + 1 = 0 at hz
  omega

private theorem boundaryCell_disjoint {lo hi : ℕ} (hlo : lo < hi) :
    Disjoint (boundaryCell lo lo) (boundaryCell hi (hi - 1)) := by
  refine Finset.disjoint_left.mpr fun c hl hr => ?_
  obtain ⟨hl, hcl⟩ := mem_boundaryCell.mp hl
  obtain ⟨hr, hcr⟩ := mem_boundaryCell.mp hr
  have h := congrArg Prod.snd (hcl.symm.trans hcr)
  change lo = hi - 1 at h
  have hgap := Nat.succ_le_of_lt hlo
  omega

private theorem sum_boundaryCell_indicator {A : Type*} [AddCommMonoid A]
    (b j x : ℕ) (v : A) :
    (∑ c ∈ boundaryCell b j, if x ∈ dyadicCell c then v else 0) =
      if b % 2 = 1 ∧ x = j then v else 0 := by
  by_cases h : b % 2 = 1 <;> simp [boundaryCell, h, mem_dyadicCell_zero]

/-- The selected cells count each point of the interval exactly once. -/
theorem dyadicInterval_sum_indicator {A : Type*} [AddCommMonoid A]
    (depth lo hi x : ℕ) (hHi : hi ≤ 2 ^ depth) (v : A) :
    (∑ c ∈ dyadicIntervalCells depth lo hi, if x ∈ dyadicCell c then v else 0) =
      if lo ≤ x ∧ x < hi then v else 0 := by
  induction depth generalizing lo hi x with
  | zero =>
    by_cases hlt : lo < hi
    · have hHi' : hi ≤ 1 := by simpa only [pow_zero] using hHi
      obtain rfl : lo = 0 := by omega
      obtain rfl : hi = 1 := by omega
      have hx : x < 1 ↔ x = 0 := by omega
      simp [dyadicIntervalCells, mem_dyadicCell_zero, hx]
    · have hx : ¬ (lo ≤ x ∧ x < hi) := by omega
      simp [dyadicIntervalCells, hlt, hx]
  | succ depth ih =>
    by_cases hlt : lo < hi
    · let C := dyadicIntervalCells depth ((lo + 1) / 2) (hi / 2)
      have hRight : Disjoint (C.map doubleCell ∪ boundaryCell lo lo)
          (boundaryCell hi (hi - 1)) := by
        refine Finset.disjoint_left.mpr fun c hc hr => ?_
        rcases mem_union.mp hc with hc | hc
        · exact Finset.disjoint_left.mp (doubleCell_disjoint_boundary C hi (hi - 1)) hc hr
        · exact Finset.disjoint_left.mp (boundaryCell_disjoint hlt) hc hr
      have hDepth : hi / 2 ≤ 2 ^ depth := by rw [pow_succ] at hHi; omega
      rw [dyadicIntervalCells, ite_eq_left hlt, sum_union hRight,
        sum_union (doubleCell_disjoint_boundary C lo lo), sum_map]
      simp only [mem_dyadicCell_double]
      change (∑ c ∈ dyadicIntervalCells depth ((lo + 1) / 2) (hi / 2),
          if x / 2 ∈ dyadicCell c then v else 0) + _ + _ = _
      rw [ih ((lo + 1) / 2) (hi / 2) (x / 2) hDepth,
        sum_boundaryCell_indicator, sum_boundaryCell_indicator]
      by_cases hm : (lo + 1) / 2 ≤ x / 2 ∧ x / 2 < hi / 2
      · have hl : ¬ (lo % 2 = 1 ∧ x = lo) := by omega
        have hr : ¬ (hi % 2 = 1 ∧ x = hi - 1) := by omega
        have hx : lo ≤ x ∧ x < hi := by omega
        simp only [ite_eq_left hm, ite_eq_right hl, ite_eq_right hr, ite_eq_left hx, add_zero]
      · by_cases hl : lo % 2 = 1 ∧ x = lo
        · have hr : ¬ (hi % 2 = 1 ∧ x = hi - 1) := by omega
          have hx : lo ≤ x ∧ x < hi := by omega
          simp only [ite_eq_right hm, ite_eq_left hl, ite_eq_right hr, ite_eq_left hx, zero_add, add_zero]
        · by_cases hr : hi % 2 = 1 ∧ x = hi - 1
          · have hx : lo ≤ x ∧ x < hi := by omega
            simp only [ite_eq_right hm, ite_eq_right hl, ite_eq_left hr, ite_eq_left hx, zero_add]
          · have hx : ¬ (lo ≤ x ∧ x < hi) := by omega
            simp only [ite_eq_right hm, ite_eq_right hl, ite_eq_right hr, ite_eq_right hx, add_zero]
    · have hx : ¬ (lo ≤ x ∧ x < hi) := by omega
      simp [dyadicIntervalCells, hlt, hx]

private theorem boundaryCell_card_le (b x : ℕ) : (boundaryCell b x).card ≤ 1 := by
  by_cases h : b % 2 = 1 <;> simp [boundaryCell, h]

/-- The interval uses at most two cells per recursion step. -/
theorem dyadicIntervalCells_card_le (depth lo hi : ℕ) :
    (dyadicIntervalCells depth lo hi).card ≤ 2 * (depth + 1) := by
  induction depth generalizing lo hi with
  | zero => by_cases h : lo < hi <;> simp [dyadicIntervalCells, h]
  | succ depth ih =>
    by_cases h : lo < hi
    · let C := (dyadicIntervalCells depth ((lo + 1) / 2) (hi / 2)).map doubleCell
      rw [dyadicIntervalCells, ite_eq_left h]
      have hC : C.card ≤ 2 * (depth + 1) := by
        simpa only [C, card_map] using ih ((lo + 1) / 2) (hi / 2)
      have hl := boundaryCell_card_le lo lo
      have hr := boundaryCell_card_le hi (hi - 1)
      have hu := card_union_le C (boundaryCell lo lo)
      have hv := card_union_le (C ∪ boundaryCell lo lo) (boundaryCell hi (hi - 1))
      change ((C ∪ boundaryCell lo lo) ∪ boundaryCell hi (hi - 1)).card ≤ _
      omega
    · simp [dyadicIntervalCells, h]

private theorem dyadicIntervalCells_level_le {depth lo hi : ℕ} {c : DyadicCell}
    (hc : c ∈ dyadicIntervalCells depth lo hi) : c.1 ≤ depth := by
  induction depth generalizing lo hi c with
  | zero =>
    by_cases h : lo < hi
    · have hc' : c = (0, 0) := by simpa [dyadicIntervalCells, h] using hc
      simp [hc']
    · simp [dyadicIntervalCells, h] at hc
  | succ depth ih =>
    by_cases h : lo < hi
    · rw [dyadicIntervalCells, ite_eq_left h] at hc
      rcases mem_union.mp hc with hc | hc
      · rcases mem_union.mp hc with hc | hc
        · obtain ⟨b, hb, rfl⟩ := mem_map.mp hc
          change b.1 + 1 ≤ depth + 1
          exact Nat.succ_le_succ (ih hb)
        · rw [(mem_boundaryCell.mp hc).2]
          exact Nat.zero_le _
      · rw [(mem_boundaryCell.mp hc).2]
        exact Nat.zero_le _
    · simp [dyadicIntervalCells, h] at hc

/-- A selected cell is entirely contained in the original interval. -/
theorem dyadicInterval_cell_subset {depth lo hi : ℕ} (hHi : hi ≤ 2 ^ depth)
    {c : DyadicCell} (hc : c ∈ dyadicIntervalCells depth lo hi) :
    dyadicCell c ⊆ Ico lo hi := by
  intro x hx
  have hOne := single_le_sum (f := fun b => if x ∈ dyadicCell b then (1 : ℕ) else 0)
    (fun _ _ => Nat.zero_le _) hc
  rw [ite_eq_left hx, dyadicInterval_sum_indicator depth lo hi x hHi 1] at hOne
  by_contra h
  have h' : ¬ (lo ≤ x ∧ x < hi) := fun hh => h (mem_Ico.mpr hh)
  simp [h'] at hOne

/-- Distinct cells chosen for the same interval are disjoint. -/
theorem dyadicInterval_cells_disjoint {depth lo hi : ℕ} (hHi : hi ≤ 2 ^ depth)
    {a b : DyadicCell}
    (ha : a ∈ dyadicIntervalCells depth lo hi) (hb : b ∈ dyadicIntervalCells depth lo hi)
    (hne : a ≠ b) : Disjoint (dyadicCell a) (dyadicCell b) := by
  refine Finset.disjoint_left.mpr fun x hx hy => ?_
  have hs : ({a, b} : Finset DyadicCell) ⊆ dyadicIntervalCells depth lo hi :=
    insert_subset_iff.mpr ⟨ha, singleton_subset_iff.mpr hb⟩
  have hTwo : 2 ≤ ∑ c ∈ dyadicIntervalCells depth lo hi, if x ∈ dyadicCell c then (1 : ℕ) else 0 := by
    calc
      2 = ∑ c ∈ ({a, b} : Finset DyadicCell), if x ∈ dyadicCell c then (1 : ℕ) else 0 := by
        rw [sum_insert (notMem_singleton.mpr hne), sum_singleton, ite_eq_left hx, ite_eq_left hy]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Nat.zero_le _)
  rw [dyadicInterval_sum_indicator depth lo hi x hHi 1] at hTwo
  split at hTwo <;> omega

/-- One finite collection accommodates every target with endpoints in this range. -/
def dyadicCells (depth : ℕ) : Finset DyadicCell :=
  range (depth + 1) ×ˢ range (2 ^ depth)

theorem dyadicIntervalCells_subset (depth lo hi : ℕ) (hHi : hi ≤ 2 ^ depth) :
    dyadicIntervalCells depth lo hi ⊆ dyadicCells depth := by
  intro c hc
  have hPos : 0 < 2 ^ c.1 := pow_pos (by decide) _
  have hx : c.2 * 2 ^ c.1 ∈ dyadicCell c := by
    exact mem_Ico.mpr ⟨le_rfl, Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) hPos⟩
  have hUpper := (mem_Ico.mp (dyadicInterval_cell_subset hHi hc hx)).2
  refine mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (dyadicIntervalCells_level_le hc)), ?_⟩
  apply mem_range.mpr
  calc
    c.2 = c.2 * 1 := (Nat.mul_one _).symm
    _ ≤ c.2 * 2 ^ c.1 := Nat.mul_le_mul_left _ hPos
    _ < 2 ^ depth := hUpper.trans_le hHi

/-- All positions at a common scale give disjoint intervals. -/
theorem dyadicCell_disjoint_of_same_level {a b : DyadicCell}
    (hlevel : a.1 = b.1) (hne : a ≠ b) : Disjoint (dyadicCell a) (dyadicCell b) := by
  have hn : a.2 ≠ b.2 := fun h => hne (Prod.ext hlevel h)
  refine Finset.disjoint_left.mpr fun x hx hy => ?_
  simp only [dyadicCell, mem_Ico] at hx hy
  rw [← hlevel] at hy
  rcases lt_or_gt_of_ne hn with h | h
  · have hmul := Nat.mul_le_mul_right (2 ^ a.1) (Nat.succ_le_of_lt h)
    exact (Nat.lt_irrefl x) (hx.2.trans_le (hmul.trans hy.1))
  · have hmul := Nat.mul_le_mul_right (2 ^ a.1) (Nat.succ_le_of_lt h)
    exact (Nat.lt_irrefl x) (hy.2.trans_le (hmul.trans hx.1))


section Rectangles

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Cartesian product of the exact interval selections in each coordinate. -/
def dyadicRectangleCells (depth lo hi : ι → ℕ) : Finset (ι → DyadicCell) :=
  Fintype.piFinset fun i => dyadicIntervalCells (depth i) (lo i) (hi i)

def dyadicRectangles (depth : ι → ℕ) : Finset (ι → DyadicCell) :=
  Fintype.piFinset fun i => dyadicCells (depth i)

theorem dyadicRectangleCells_subset (depth lo hi : ι → ℕ) (hHi : ∀ i, hi i ≤ 2 ^ depth i) :
    dyadicRectangleCells depth lo hi ⊆ dyadicRectangles depth :=
  Fintype.piFinset_subset _ _ fun i => dyadicIntervalCells_subset (depth i) (lo i) (hi i) (hHi i)

theorem dyadicRectangleCells_card_le (depth lo hi : ι → ℕ) :
    (dyadicRectangleCells depth lo hi).card ≤ ∏ i, 2 * (depth i + 1) := by
  rw [dyadicRectangleCells, Fintype.card_piFinset]
  exact Finset.prod_le_prod fun i _ => dyadicIntervalCells_card_le (depth i) (lo i) (hi i)

omit [DecidableEq ι] in
private theorem prod_indicator (p : ι → Prop) [DecidablePred p] [Decidable (∀ i, p i)] :
    (∏ i, if p i then (1 : ℕ) else 0) = if ∀ i, p i then 1 else 0 := by
  by_cases h : ∀ i, p i
  · simp [h]
  · rw [ite_eq_right h]
    obtain ⟨i, hi⟩ := not_forall.mp h
    exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

/-- Every point of a rectangle belongs to exactly one of its selected dyadic boxes. -/
theorem dyadicRectangle_sum_indicator (depth lo hi x : ι → ℕ)
    (hHi : ∀ i, hi i ≤ 2 ^ depth i) :
    (∑ c ∈ dyadicRectangleCells depth lo hi, if ∀ i, x i ∈ dyadicCell (c i) then (1 : ℕ) else 0) =
      if ∀ i, lo i ≤ x i ∧ x i < hi i then 1 else 0 := by
  classical
  calc
    _ = ∑ c ∈ dyadicRectangleCells depth lo hi, ∏ i, if x i ∈ dyadicCell (c i) then (1 : ℕ) else 0 :=
      sum_congr rfl fun c _ => (prod_indicator (fun i => x i ∈ dyadicCell (c i))).symm
    _ = ∏ i, ∑ c ∈ dyadicIntervalCells (depth i) (lo i) (hi i),
        if x i ∈ dyadicCell c then (1 : ℕ) else 0 := by
      exact (prod_univ_sum (fun i => dyadicIntervalCells (depth i) (lo i) (hi i))
        (fun i c => if x i ∈ dyadicCell c then (1 : ℕ) else 0)).symm
    _ = _ := by
      simp_rw [dyadicInterval_sum_indicator _ _ _ _ (hHi _) 1]
      exact prod_indicator (fun i => lo i ≤ x i ∧ x i < hi i)

/-- Split any weighted finite collection by its coordinate cuts before summing. -/
theorem dyadicRectangle_sum_filter {α A : Type*} [AddCommMonoid A]
    (S : Finset α) (coord : α → ι → ℕ) (f : α → A) (depth lo hi : ι → ℕ)
    (hHi : ∀ i, hi i ≤ 2 ^ depth i) :
    (∑ x ∈ S.filter (fun x => ∀ i, lo i ≤ coord x i ∧ coord x i < hi i), f x) =
      ∑ c ∈ dyadicRectangleCells depth lo hi,
        ∑ x ∈ S.filter (fun x => ∀ i, coord x i ∈ dyadicCell (c i)), f x := by
  classical
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  have h := congrArg (fun n : ℕ => n • f x) (dyadicRectangle_sum_indicator depth lo hi (coord x) hHi)
  simpa only [← sum_nsmul_assoc, ite_smul, one_nsmul, zero_nsmul] using h.symm

omit [Fintype ι] [DecidableEq ι] in
/-- Boxes of the same coordinate scales have disjoint supports unless they agree. -/
theorem dyadicRectangle_disjoint_of_same_levels {a b : ι → DyadicCell}
    (hLevels : ∀ i, (a i).1 = (b i).1) (hne : a ≠ b) :
    Disjoint {x : ι → ℕ | ∀ i, x i ∈ dyadicCell (a i)}
      {x : ι → ℕ | ∀ i, x i ∈ dyadicCell (b i)} := by
  refine Set.disjoint_left.mpr fun x hx hy => hne (funext fun i => ?_)
  by_contra hi
  exact Finset.disjoint_left.mp (dyadicCell_disjoint_of_same_level (hLevels i) hi) (hx i) (hy i)

end Rectangles

end B22SeparatedMeanSquareProof

end

section

open Finset MeasureTheory

namespace B22SeparatedMeanSquareProof

noncomputable section

inductive Band where
  | first
  | second
  | third

def cutoff (n : ℕ) : ℕ := ⌊(n : ℝ) ^ (1 / 16 : ℝ)⌋₊
def edgeOne (n : ℕ) : ℕ := ⌊(n : ℝ) ^ (1 / 4 : ℝ)⌋₊
def edgeTwo (n : ℕ) : ℕ := ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊
def edgeThree (n : ℕ) : ℕ := ⌊(n : ℝ) ^ (2 / 3 : ℝ)⌋₊

def lower (n : ℕ) : Band → ℕ
  | .first => cutoff n
  | .second => edgeOne n
  | .third => edgeTwo n

def upper (n : ℕ) : Band → ℕ
  | .first => edgeOne n
  | .second => edgeTwo n
  | .third => edgeThree n

def shortDivisors (n : ℕ) (band : Band) (m : ℕ) : Finset ℕ :=
  m.divisors.filter fun a => lower n band < a ∧ a ≤ upper n band ∧ cutoff n < m / a

def height (n : ℕ) : ℕ := 256 * edgeTwo n * (Nat.log 2 (n + 2)) ^ 2

def wideArcs (n : ℕ) : Set ℝ :=
  {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ edgeTwo n ∧ a ≤ q ∧ Nat.Coprime a q ∧
    |t - (a : ℝ) / (q : ℝ)| ≤ (height n : ℝ) / ((q : ℝ) * (n : ℝ))}

theorem wideArcs_measurable (n : ℕ) : MeasurableSet (wideArcs n) := by
  let arc (q a : ℕ) : Set ℝ :=
    if 1 ≤ q ∧ q ≤ edgeTwo n ∧ a ≤ q ∧ Nat.Coprime a q then
      {t : ℝ | |t - (a : ℝ) / (q : ℝ)| ≤ (height n : ℝ) / ((q : ℝ) * (n : ℝ))}
    else ∅
  have eq : wideArcs n = ⋃ q : ℕ, ⋃ a : ℕ, arc q a := by
    ext t
    simp only [wideArcs, Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨q, a, hq, hQ, ha, hc, h⟩
      refine ⟨q, a, ?_⟩
      dsimp only [arc]
      rw [ite_eq_left (show 1 ≤ q ∧ q ≤ edgeTwo n ∧ a ≤ q ∧ Nat.Coprime a q from ⟨hq, hQ, ha, hc⟩)]
      exact h
    · rintro ⟨q, a, h⟩
      dsimp only [arc] at h
      by_cases hc : 1 ≤ q ∧ q ≤ edgeTwo n ∧ a ≤ q ∧ Nat.Coprime a q
      · rw [ite_eq_left hc] at h
        exact ⟨q, a, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2, h⟩
      · rw [ite_eq_right hc] at h
        exact (Set.notMem_empty t h).elim
  rw [eq]
  exact MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun a => by
    unfold arc
    split
    · exact (isClosed_le (continuous_id.sub continuous_const).abs continuous_const).measurableSet
    · exact MeasurableSet.empty

def phase (x : ℝ) : ℂ := Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)

theorem phase_add (x y : ℝ) : phase x * phase y = phase (x + y) := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

def mode (h : ℤ) (t : ℝ) : ℂ := phase ((h : ℝ) * t)

def series (n : ℕ) (v : ℕ → ℝ) (t : ℝ) : ℂ :=
  ∑ m ∈ range (n + 1), (v m : ℂ) * phase ((m : ℝ) * t)

def pairIntegral (s : Set ℝ) (n : ℕ) (u v : ℕ → ℝ) : ℂ :=
  ∫ t in (0 : ℝ)..1, s.indicator (fun x => series n u x * series n v x *
    phase (-(n : ℝ) * x)) t

def kernel (s : Set ℝ) (h : ℤ) : ℂ :=
  ∫ t in (0 : ℝ)..1, s.indicator (mode h) t

theorem kernel_integrable (s : Set ℝ) (hs : MeasurableSet s) (h : ℤ) :
    IntervalIntegrable (s.indicator (mode h)) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  have hc : Continuous (mode h) := by unfold mode phase; fun_prop
  exact hc.integrableOn_Ioc.indicator hs

theorem pairIntegral_eq (s : Set ℝ) (hs : MeasurableSet s) (n : ℕ) (u v : ℕ → ℝ) :
    pairIntegral s n u v = ∑ m ∈ range (n + 1), ∑ k ∈ range (n + 1),
      (u m : ℂ) * (v k : ℂ) * kernel s ((m : ℤ) + k - n) := by
  let f (m k : ℕ) : ℝ → ℂ := fun t =>
    (u m : ℂ) * (v k : ℂ) * s.indicator (mode ((m : ℤ) + k - n)) t
  have hf (m k : ℕ) : IntervalIntegrable (f m k) volume 0 1 :=
    (kernel_integrable s hs _).const_mul _
  calc
    _ = ∫ t in (0 : ℝ)..1, ∑ m ∈ range (n + 1), ∑ k ∈ range (n + 1), f m k t := by
      apply intervalIntegral.integral_congr
      intro t _
      by_cases ht : t ∈ s
      · simp only [Set.indicator_of_mem ht, series, f, mode]
        rw [sum_mul_sum, sum_mul]
        refine sum_congr rfl fun m _ => ?_
        rw [sum_mul]
        refine sum_congr rfl fun k _ => ?_
        calc
          _ = (u m : ℂ) * (v k : ℂ) *
              (phase ((m : ℝ) * t) * phase ((k : ℝ) * t) * phase (-(n : ℝ) * t)) := by ring
          _ = _ := by rw [phase_add, phase_add]; push_cast; ring_nf
      · simp [f, ht]
    _ = ∑ m ∈ range (n + 1), ∑ k ∈ range (n + 1), ∫ t in (0 : ℝ)..1, f m k t := by
      rw [intervalIntegral.integral_finsetSum]
      · refine sum_congr rfl fun m _ => ?_
        exact intervalIntegral.integral_finsetSum fun k _ => hf m k
      · intro m _
        convert IntervalIntegrable.sum (f := f m) (range (n + 1)) (fun k _ => hf m k) using 1
        ext t
        simp only [Finset.sum_apply]
    _ = _ := by simp only [f, intervalIntegral.integral_const_mul, kernel]

def mu (d : ℕ) : ℝ := ((ArithmeticFunction.moebius d : ℤ) : ℝ)

def upperCoefficient (n : ℕ) (band : Band) (v : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ a ∈ shortDivisors n band m,
    (∑ d ∈ a.divisors.filter (fun d => cutoff n < d), mu d) * v (m / a)

def mobiusWeight (n a : ℕ) : ℝ :=
  ∑ d ∈ a.divisors.filter (fun d => d ≤ cutoff n), -mu d

theorem mobiusWeight_eq (n : ℕ) {a : ℕ} (ha : 1 < a) :
    mobiusWeight n a = ∑ d ∈ a.divisors.filter (fun d => cutoff n < d), mu d := by
  have total : (∑ d ∈ a.divisors, mu d) = 0 := by
    unfold mu
    exact_mod_cast (show (∑ d ∈ a.divisors, ArithmeticFunction.moebius d) = 0 by
      rw [← ArithmeticFunction.coe_mul_zeta_apply (f := ArithmeticFunction.moebius),
        ArithmeticFunction.moebius_mul_coe_zeta, ArithmeticFunction.one_apply_ne (by omega)])
  have h := sum_filter_add_sum_filter_not a.divisors (fun d => cutoff n < d) mu
  rw [total] at h
  unfold mobiusWeight
  rw [sum_neg_distrib]
  simp only [not_lt] at h
  linarith

theorem one_le_lower (n : ℕ) (hn : 1 ≤ n) (band : Band) : 1 ≤ lower n band := by
  have hx : (1 : ℝ) ≤ n := by exact_mod_cast hn
  cases band
  · exact Nat.le_floor (Real.one_le_rpow hx (by norm_num : (0 : ℝ) ≤ 1 / 16))
  · exact Nat.le_floor (Real.one_le_rpow hx (by norm_num : (0 : ℝ) ≤ 1 / 4))
  · exact Nat.le_floor (Real.one_le_rpow hx (by norm_num : (0 : ℝ) ≤ 1 / 3))

abbrev Atom := Σ _ : ℕ, Σ _ : ℕ, ℕ

def atoms (n : ℕ) (band : Band) : Finset Atom :=
  (range (n + 1)).sigma fun m =>
    (shortDivisors n band m).sigma fun a =>
      a.divisors.filter fun d => d ≤ cutoff n

def Atom.physical (r : Atom) : ℕ := r.1
def Atom.short (r : Atom) : ℕ := r.2.1
def Atom.divisor (r : Atom) : ℕ := r.2.2
def Atom.long (r : Atom) : ℕ := r.physical / r.short
def Atom.weight (v : ℕ → ℝ) (r : Atom) : ℝ := -mu r.divisor * v r.long

theorem sum_atoms (n : ℕ) (hn : 1 ≤ n) (band : Band) (v : ℕ → ℝ) (f : ℕ → ℂ) :
    (∑ r ∈ atoms n band, (r.weight v : ℂ) * f r.physical) =
      ∑ m ∈ range (n + 1), (upperCoefficient n band v m : ℂ) * f m := by
  simp only [atoms, Finset.sum_sigma, Atom.weight, Atom.divisor, Atom.long, Atom.physical, Atom.short,
    upperCoefficient, Complex.ofReal_sum, Complex.ofReal_mul, sum_mul]
  refine sum_congr rfl fun m _ => sum_congr rfl fun a ha => ?_
  have hl : 1 < a := (one_le_lower n hn band).trans_lt ((mem_filter.mp ha).2.1)
  simp only [← sum_mul, ← Complex.ofReal_sum]
  exact congrArg (fun z : ℝ => (z : ℂ) * (v (m / a) : ℂ) * f m) (mobiusWeight_eq n hl)

def part (s : Set ℝ) (n : ℕ) (i j : Band) (u v : ℕ → ℝ)
    (p : Atom → Atom → Prop) [DecidableRel p] : ℂ :=
  ∑ r ∈ atoms n i, ∑ t ∈ atoms n j,
    if p r t then
      (r.weight u : ℂ) * (t.weight v : ℂ) * kernel s ((r.physical : ℤ) + t.physical - n)
    else 0

theorem part_split (s : Set ℝ) (n : ℕ) (i j : Band) (u v : ℕ → ℝ)
    (p : Atom → Atom → Prop) [DecidableRel p] :
    part s n i j u v p + part s n i j u v (fun r t => ¬ p r t) =
      part s n i j u v (fun _ _ => True) := by
  unfold part
  rw [← sum_add_distrib]
  refine sum_congr rfl fun r _ => ?_
  rw [← sum_add_distrib]
  exact sum_congr rfl fun t _ => by by_cases h : p r t <;> simp [h]

theorem part_total (s : Set ℝ) (hs : MeasurableSet s) (n : ℕ) (hn : 1 ≤ n)
    (i j : Band) (u v : ℕ → ℝ) :
    part s n i j u v (fun _ _ => True) =
      pairIntegral s n (upperCoefficient n i u) (upperCoefficient n j v) := by
  rw [pairIntegral_eq s hs]
  simp only [part, ite_true, mul_assoc]
  calc
    _ = ∑ r ∈ atoms n i, (r.weight u : ℂ) *
        ∑ t ∈ atoms n j, (t.weight v : ℂ) * kernel s ((r.physical : ℤ) + t.physical - n) := by
      simp only [mul_sum]
    _ = ∑ r ∈ atoms n i, (r.weight u : ℂ) *
        ∑ k ∈ range (n + 1), (upperCoefficient n j v k : ℂ) * kernel s ((r.physical : ℤ) + k - n) := by
      refine sum_congr rfl fun r _ => ?_
      exact congrArg ((r.weight u : ℂ) * ·)
        (sum_atoms n hn j v (fun k => kernel s ((r.physical : ℤ) + k - n)))
    _ = _ := by
      exact sum_atoms n hn i u
        (fun m => ∑ k ∈ range (n + 1),
          (upperCoefficient n j v k : ℂ) * kernel s ((m : ℤ) + k - n)) |>.trans (by
            simp only [mul_sum])

def lambda : ℕ → ℝ := ArithmeticFunction.vonMangoldt

def cell (i j : Band) (n : ℕ) : ℂ :=
  pairIntegral (wideArcs n)ᶜ n (upperCoefficient n i lambda) (upperCoefficient n j lambda)

def deepPart (i j : Band) (p : ℕ → Atom → Atom → Prop)
    [∀ n, DecidableRel (p n)] (n : ℕ) : ℂ :=
  part (wideArcs n)ᶜ n i j lambda lambda (p n)

theorem deepPart_split (i j : Band) (p : ℕ → Atom → Atom → Prop)
    [∀ n, DecidableRel (p n)] (n : ℕ) (hn : 1 ≤ n) :
    deepPart i j p n + deepPart i j (fun n r t => ¬ p n r t) n = cell i j n := by
  exact (part_split ..).trans (part_total _ (wideArcs_measurable n).compl n hn i j lambda lambda)

def Saving (f : ℕ → ℂ) : Prop :=
  ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n → ‖f n‖ ≤ e * (n : ℝ)

def LowerSaving (f : ℕ → ℂ) : Prop :=
  ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n → -(e * (n : ℝ)) ≤ (f n).re

theorem Saving.add {f g h : ℕ → ℂ} (hf : Saving f) (hg : Saving g)
    (heq : ∀ n : ℕ, 1 ≤ n → f n + g n = h n) : Saving h := by
  intro e he
  obtain ⟨N, hN⟩ := hf (e / 2) (half_pos he)
  obtain ⟨M, hM⟩ := hg (e / 2) (half_pos he)
  refine ⟨max 1 (max N M), fun n hn hEven => ?_⟩
  rw [← heq n (le_trans (le_max_left _ _) hn)]
  have hF := hN n ((le_max_left N M).trans ((le_max_right 1 _).trans hn)) hEven
  have hG := hM n ((le_max_right N M).trans ((le_max_right 1 _).trans hn)) hEven
  linarith only [norm_add_le (f n) (g n), hF, hG]

theorem LowerSaving.add {f g h : ℕ → ℂ} (hf : LowerSaving f) (hg : LowerSaving g)
    (heq : ∀ n : ℕ, 1 ≤ n → f n + g n = h n) : LowerSaving h := by
  intro e he
  obtain ⟨N, hN⟩ := hf (e / 2) (half_pos he)
  obtain ⟨M, hM⟩ := hg (e / 2) (half_pos he)
  refine ⟨max 1 (max N M), fun n hn hEven => ?_⟩
  rw [← heq n (le_trans (le_max_left _ _) hn), Complex.add_re]
  have hF := hN n ((le_max_left N M).trans ((le_max_right 1 _).trans hn)) hEven
  have hG := hM n ((le_max_right N M).trans ((le_max_right 1 _).trans hn)) hEven
  linarith only [hF, hG]

theorem Savings_to_cell (i j : Band) (p : ℕ → Atom → Atom → Prop)
    [∀ n, DecidableRel (p n)]
    (h₁ : Saving (deepPart i j p))
    (h₂ : Saving (deepPart i j (fun n r t => ¬ p n r t))) : Saving (cell i j) :=
  h₁.add h₂ (deepPart_split i j p)

theorem lowerSavings_to_cell (i j : Band) (p : ℕ → Atom → Atom → Prop)
    [∀ n, DecidableRel (p n)]
    (h₁ : LowerSaving (deepPart i j p))
    (h₂ : LowerSaving (deepPart i j (fun n r t => ¬ p n r t))) : LowerSaving (cell i j) :=
  h₁.add h₂ (deepPart_split i j p)

end

end B22SeparatedMeanSquareProof

end

section

open Finset MeasureTheory
open scoped Classical

namespace B22SeparatedMeanSquareProof

noncomputable section

def rationalArcDistance (q a : ℕ) (x : ℝ) : ℝ :=
  (q : ℝ) * |x - (a : ℝ) / (q : ℝ)|

def rationalArcWindow (q a : ℕ) (width : ℝ) : Set ℝ :=
  {x | rationalArcDistance q a x ≤ width}

theorem continuous_rationalArcDistance (q a : ℕ) : Continuous (rationalArcDistance q a) := by
  unfold rationalArcDistance
  exact continuous_const.mul (continuous_id.sub continuous_const).abs

theorem measurableSet_rationalArcWindow (q a : ℕ) (width : ℝ) :
    MeasurableSet (rationalArcWindow q a width) :=
  (isClosed_le (continuous_rationalArcDistance q a) continuous_const).measurableSet

private theorem reducedCross_ne {q a r b : ℕ} (hq : 0 < q)
    (hqa : Nat.Coprime a q) (hrb : Nat.Coprime b r) (hne : (q, a) ≠ (r, b)) :
    (a : ℤ) * r - (b : ℤ) * q ≠ 0 := by
  intro hz
  have hCross : a * r = b * q := by exact_mod_cast (sub_eq_zero.mp hz)
  have hqDiv : q ∣ a * r := ⟨b, hCross.trans (Nat.mul_comm b q)⟩
  have hrDiv : r ∣ b * q := ⟨a, hCross.symm.trans (Nat.mul_comm a r)⟩
  have hqr : q = r := Nat.dvd_antisymm
    (hqa.symm.dvd_of_dvd_mul_left hqDiv) (hrb.symm.dvd_of_dvd_mul_left hrDiv)
  subst r
  exact hne (Prod.ext rfl (Nat.eq_of_mul_eq_mul_right hq hCross))

/-- Separation of distinct reduced fractions in their common denominator scale. -/
theorem reducedFraction_one_le_scaled_distance {q a r b : ℕ}
    (hq : 0 < q) (hr : 0 < r) (hqa : Nat.Coprime a q) (hrb : Nat.Coprime b r)
    (hne : (q, a) ≠ (r, b)) :
    (1 : ℝ) ≤ (q : ℝ) * (r : ℝ) * |(a : ℝ) / q - (b : ℝ) / r| := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hOne : (1 : ℤ) ≤ |(a : ℤ) * r - (b : ℤ) * q| := by
    have hPos := abs_pos.mpr (reducedCross_ne hq hqa hrb hne)
    omega
  have hSub : (a : ℝ) / q - (b : ℝ) / r =
      (((a : ℤ) * r - (b : ℤ) * q : ℤ) : ℝ) / ((q : ℝ) * (r : ℝ)) := by
    push_cast
    field_simp
  rw [hSub, abs_div, abs_of_pos (mul_pos hq' hr'), mul_div_cancel₀ _ (ne_of_gt (mul_pos hq' hr'))]
  exact_mod_cast hOne

/-- If the widest normalized radius is less than 1/(2*Q), the widest
windows around distinct reduced fractions of denominators at most Q are disjoint. -/
theorem rationalArcWindow_disjoint {Q q a r b : ℕ} {width : ℝ}
    (hWidth : 0 ≤ width) (hSmall : 2 * width * Q < 1)
    (hq : 0 < q) (hr : 0 < r) (hqQ : q ≤ Q) (hrQ : r ≤ Q)
    (hqa : Nat.Coprime a q) (hrb : Nat.Coprime b r) (hne : (q, a) ≠ (r, b)) :
    Disjoint (rationalArcWindow q a width) (rationalArcWindow r b width) := by
  refine Set.disjoint_left.mpr fun x hx hy => ?_
  let A := (a : ℝ) / q
  let B := (b : ℝ) / r
  have hq0 : 0 ≤ (q : ℝ) := Nat.cast_nonneg _
  have hr0 : 0 ≤ (r : ℝ) := Nat.cast_nonneg _
  have hqQ' : (q : ℝ) ≤ Q := by exact_mod_cast hqQ
  have hrQ' : (r : ℝ) ≤ Q := by exact_mod_cast hrQ
  change (q : ℝ) * |x - A| ≤ width at hx
  change (r : ℝ) * |x - B| ≤ width at hy
  have hTriangle : |A - B| ≤ |x - A| + |x - B| := by
    rw [abs_sub_comm x A]
    exact abs_sub_le A x B
  have hScaled : (1 : ℝ) ≤ (q : ℝ) * (r : ℝ) * |A - B| :=
    reducedFraction_one_le_scaled_distance hq hr hqa hrb hne
  have hTooLarge : (1 : ℝ) ≤ 2 * width * Q := calc
    1 ≤ (q : ℝ) * (r : ℝ) * |A - B| := hScaled
    _ ≤ (q : ℝ) * (r : ℝ) * (|x - A| + |x - B|) :=
      mul_le_mul_of_nonneg_left hTriangle (mul_nonneg hq0 hr0)
    _ = (r : ℝ) * ((q : ℝ) * |x - A|) + (q : ℝ) * ((r : ℝ) * |x - B|) := by ring
    _ ≤ (r : ℝ) * width + (q : ℝ) * width :=
      by exact add_le_add (mul_le_mul_of_nonneg_left hx hr0) (mul_le_mul_of_nonneg_left hy hq0)
    _ ≤ (Q : ℝ) * width + (Q : ℝ) * width :=
      by exact add_le_add (mul_le_mul_of_nonneg_right hrQ' hWidth) (mul_le_mul_of_nonneg_right hqQ' hWidth)
    _ = 2 * width * Q := by ring
  exact (not_lt_of_ge hTooLarge) hSmall

def b22NormalizedArcWidth (n : ℕ) : ℝ := (height n : ℝ) / n

/-- The normalized distance condition is equivalent to the frozen wide arc. -/
theorem b22_mem_wideArcs_normalized {n : ℕ} {x : ℝ} :
    x ∈ wideArcs n ↔ ∃ q a : ℕ, 1 ≤ q ∧ q ≤ edgeTwo n ∧ a ≤ q ∧ Nat.Coprime a q ∧
      x ∈ rationalArcWindow q a (b22NormalizedArcWidth n) := by
  have hWindow (q a : ℕ) (hq : 1 ≤ q) :
      x ∈ rationalArcWindow q a (b22NormalizedArcWidth n) ↔
        |x - (a : ℝ) / q| ≤ (height n : ℝ) / ((q : ℝ) * n) := by
    have hq' : (0 : ℝ) < q := by exact_mod_cast hq
    change (q : ℝ) * |x - (a : ℝ) / q| ≤ (height n : ℝ) / n ↔ _
    rw [mul_comm (q : ℝ), ← le_div_iff₀ hq', div_div, mul_comm (n : ℝ) (q : ℝ)]
  constructor
  · rintro ⟨q, a, hq, hqQ, ha, hCoprime, hx⟩
    exact ⟨q, a, hq, hqQ, ha, hCoprime, (hWindow q a hq).mpr hx⟩
  · rintro ⟨q, a, hq, hqQ, ha, hCoprime, hx⟩
    exact ⟨q, a, hq, hqQ, ha, hCoprime, (hWindow q a hq).mp hx⟩

/-- Count the available thresholds strictly below a real coordinate. -/
def finiteThresholdRank (S : Finset ℝ) (x : ℝ) : ℕ := (S.filter fun y => y < x).card

theorem finiteThresholdRank_le_card (S : Finset ℝ) (x : ℝ) :
    finiteThresholdRank S x ≤ S.card := card_le_card (filter_subset _ _)

theorem measurable_finiteThresholdRank (S : Finset ℝ) : Measurable (finiteThresholdRank S) := by
  have h : finiteThresholdRank S =
      fun x => ∑ t ∈ S, (Set.Ioi t).indicator (fun _ => (1 : ℕ)) x := by
    funext x
    simp [finiteThresholdRank, Set.indicator_apply]
  rw [h]
  exact Finset.measurable_fun_sum S fun _ _ => measurable_const.indicator measurableSet_Ioi

/-- The rank of an available threshold preserves its closed inequality exactly. -/
theorem finiteThresholdRank_le_iff {S : Finset ℝ} {c x : ℝ} (hc : c ∈ S) :
    finiteThresholdRank S x ≤ finiteThresholdRank S c ↔ x ≤ c := by
  constructor
  · intro h
    by_contra hx
    have hlt : c < x := lt_of_not_ge hx
    have hsub : S.filter (fun y => y < c) ⊆ S.filter (fun y => y < x) := by
      intro y hy
      obtain ⟨hy, hcy⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨hy, hcy.trans hlt⟩
    have hne : S.filter (fun y => y < c) ≠ S.filter (fun y => y < x) := by
      intro he
      have hmem : c ∈ S.filter (fun y => y < c) := he ▸ mem_filter.mpr ⟨hc, hlt⟩
      exact (lt_irrefl c) (mem_filter.mp hmem).2
    exact (not_lt_of_ge h) (card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩))
  · intro h
    refine card_le_card fun y hy => ?_
    obtain ⟨hy, hxy⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨hy, hxy.trans_le h⟩

theorem mem_rationalArcWindow_iff_rank {S : Finset ℝ} {width x : ℝ}
    (hc : width ∈ S) (q a : ℕ) :
    x ∈ rationalArcWindow q a width ↔
      finiteThresholdRank S (rationalArcDistance q a x) ≤ finiteThresholdRank S width :=
  (finiteThresholdRank_le_iff hc).symm

end

end B22SeparatedMeanSquareProof

end

section

open Finset MeasureTheory
open scoped Classical

namespace B22SeparatedMeanSquareProof

noncomputable section

def normalizedArcIndex (Q q a : ℕ) : Prop :=
  1 ≤ q ∧ q ≤ Q ∧ a ≤ q ∧ Nat.Coprime a q

private theorem measurableSet_exists_arcIndex (Q : ℕ) (E : ℕ → ℕ → Set ℝ)
    (hE : ∀ q a, MeasurableSet (E q a)) :
    MeasurableSet {x | ∃ q a, normalizedArcIndex Q q a ∧ x ∈ E q a} := by
  have heq : {x | ∃ q a, normalizedArcIndex Q q a ∧ x ∈ E q a} =
      ⋃ q : ℕ, ⋃ a : ℕ, if normalizedArcIndex Q q a then E q a else ∅ := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨q, a, hi, ht⟩
      exact ⟨q, a, by simpa only [ite_eq_left hi] using ht⟩
    · rintro ⟨q, a, ht⟩
      by_cases hi : normalizedArcIndex Q q a
      · exact ⟨q, a, hi, by simpa only [ite_eq_left hi] using ht⟩
      · simp [hi] at ht
  rw [heq]
  exact MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun a => by
    split
    · exact hE q a
    · exact MeasurableSet.empty

def rationalArcCover (Q : ℕ) (width : ℝ) : Set ℝ :=
  {x | ∃ q a, normalizedArcIndex Q q a ∧ x ∈ rationalArcWindow q a width}

theorem measurableSet_rationalArcCover (Q : ℕ) (width : ℝ) :
    MeasurableSet (rationalArcCover Q width) :=
  measurableSet_exists_arcIndex Q _ fun q a => measurableSet_rationalArcWindow q a width

private theorem wideArcs_subset_rationalArcCover {Q n : ℕ} {width : ℝ}
    (hq : edgeTwo n ≤ Q) (hw : b22NormalizedArcWidth n ≤ width) :
    wideArcs n ⊆ rationalArcCover Q width := by
  intro x hx
  obtain ⟨q, a, hq0, hqN, ha, hC, hX⟩ := b22_mem_wideArcs_normalized.mp hx
  exact ⟨q, a, ⟨hq0, hqN.trans hq, ha, hC⟩, le_trans hX hw⟩

/-- The complement of a common inner cover contains each target deep-arc set. -/
theorem b22_deepArcs_subset_of_innerCover {Q n : ℕ} {width : ℝ}
    (hq : Q ≤ edgeTwo n) (hw : width ≤ b22NormalizedArcWidth n) :
    (wideArcs n)ᶜ ⊆ (rationalArcCover Q width)ᶜ := by
  apply Set.compl_subset_compl.mpr
  rintro x ⟨q, a, ⟨hq0, hqQ, ha, hC⟩, hX⟩
  exact b22_mem_wideArcs_normalized.mpr ⟨q, a, hq0, hqQ.trans hq, ha, hC, le_trans hX hw⟩

private theorem normalizedArcIndex_unique {Q q a r b : ℕ} {width x : ℝ}
    (hWidth : 0 ≤ width) (hSmall : 2 * width * Q < 1)
    (hqa : normalizedArcIndex Q q a) (hrb : normalizedArcIndex Q r b)
    (hx : x ∈ rationalArcWindow q a width) (hy : x ∈ rationalArcWindow r b width) :
    (q, a) = (r, b) := by
  rcases hqa with ⟨hq, hqQ, _, hCq⟩
  rcases hrb with ⟨hr, hrQ, _, hCr⟩
  by_contra hne
  exact Set.disjoint_left.mp (rationalArcWindow_disjoint hWidth hSmall hq hr hqQ hrQ hCq hCr hne) hx hy

def b22ArcCoordinates (S : Finset ℝ) (q a : ℕ) (x : ℝ) : Fin 2 → ℕ :=
  ![q, finiteThresholdRank S (rationalArcDistance q a x)]

private theorem measurable_b22ArcCoordinate (S : Finset ℝ) (q a : ℕ) (i : Fin 2) :
    Measurable fun x => b22ArcCoordinates S q a x i := by
  fin_cases i
  · exact measurable_const
  · exact (measurable_finiteThresholdRank S).comp (continuous_rationalArcDistance q a).measurable

/-- A fixed mask obtained by cutting the denominator and the normalized radius rank. -/
def b22RankedArcMask (D : Set ℝ) (S : Finset ℝ) (Q : ℕ) (width : ℝ)
    (C : Fin 2 → DyadicCell) : Set ℝ :=
  D ∩ {x | ∃ q a, normalizedArcIndex Q q a ∧
    x ∈ rationalArcWindow q a width ∩
      ⋂ i, (fun t => b22ArcCoordinates S q a t i) ⁻¹' (dyadicCell (C i) : Set ℕ)}

theorem measurableSet_b22RankedArcMask {D : Set ℝ} (hD : MeasurableSet D)
    (S : Finset ℝ) (Q : ℕ) (width : ℝ) (C : Fin 2 → DyadicCell) :
    MeasurableSet (b22RankedArcMask D S Q width C) :=
  hD.inter (measurableSet_exists_arcIndex Q _ fun q a =>
    (measurableSet_rationalArcWindow q a width).inter <| MeasurableSet.iInter fun i =>
      measurable_b22ArcCoordinate S q a i (dyadicCell (C i)).measurableSet)

private theorem mem_b22RankedArcMask {D : Set ℝ} {S : Finset ℝ} {Q : ℕ} {width x : ℝ}
    {C : Fin 2 → DyadicCell} :
    x ∈ b22RankedArcMask D S Q width C ↔ x ∈ D ∧ ∃ q a, normalizedArcIndex Q q a ∧
      x ∈ rationalArcWindow q a width ∧ ∀ i, b22ArcCoordinates S q a x i ∈ dyadicCell (C i) := by
  simp [b22RankedArcMask]

private theorem mem_b22RankedArcMask_of_window {D : Set ℝ} {S : Finset ℝ} {Q q a : ℕ}
    {width x : ℝ} {C : Fin 2 → DyadicCell}
    (hWidth : 0 ≤ width) (hSmall : 2 * width * Q < 1)
    (hi : normalizedArcIndex Q q a) (hx : x ∈ rationalArcWindow q a width) :
    x ∈ b22RankedArcMask D S Q width C ↔ x ∈ D ∧
      ∀ i, b22ArcCoordinates S q a x i ∈ dyadicCell (C i) := by
  rw [mem_b22RankedArcMask]
  constructor
  · rintro ⟨hD, r, b, hir, hr, h⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (normalizedArcIndex_unique hWidth hSmall hi hir hx hr)
    exact ⟨hD, h⟩
  · rintro ⟨hD, h⟩
    exact ⟨hD, q, a, hi, hx, h⟩

theorem b22RankedArcMask_disjoint_of_same_levels {D : Set ℝ} {S : Finset ℝ} {Q : ℕ}
    {width : ℝ} {C E : Fin 2 → DyadicCell}
    (hWidth : 0 ≤ width) (hSmall : 2 * width * Q < 1)
    (hLevels : ∀ i, (C i).1 = (E i).1) (hne : C ≠ E) :
    Disjoint (b22RankedArcMask D S Q width C) (b22RankedArcMask D S Q width E) := by
  refine Set.disjoint_left.mpr fun x hx hy => ?_
  obtain ⟨_, q, a, hi, hx, hC⟩ := mem_b22RankedArcMask.mp hx
  have hE := ((mem_b22RankedArcMask_of_window hWidth hSmall hi hx).mp hy).2
  exact Set.disjoint_left.mp (dyadicRectangle_disjoint_of_same_levels hLevels hne) hC hE

def b22ArcBoxDepth (S : Finset ℝ) (Q : ℕ) : ℕ := Nat.clog 2 (max Q S.card + 1)

private def b22ArcCutUpper (S : Finset ℝ) (n : ℕ) : Fin 2 → ℕ :=
  ![edgeTwo n + 1, finiteThresholdRank S (b22NormalizedArcWidth n) + 1]

private theorem b22ArcCutUpper_le_pow {S : Finset ℝ} {Q n : ℕ} (hnQ : edgeTwo n ≤ Q) (i : Fin 2) :
    b22ArcCutUpper S n i ≤ 2 ^ b22ArcBoxDepth S Q := by
  refine le_trans ?_ (Nat.le_pow_clog (by decide : 1 < (2 : ℕ)) (max Q S.card + 1))
  fin_cases i
  · exact Nat.succ_le_succ (hnQ.trans (le_max_left _ _))
  · exact Nat.succ_le_succ ((finiteThresholdRank_le_card S _).trans (le_max_right _ _))

def b22ArcTargetCells (S : Finset ℝ) (Q n : ℕ) : Finset (Fin 2 → DyadicCell) :=
  dyadicRectangleCells (fun _ => b22ArcBoxDepth S Q) (fun _ => 0) (b22ArcCutUpper S n)

theorem b22ArcTargetCells_subset {S : Finset ℝ} {Q n : ℕ} (hnQ : edgeTwo n ≤ Q) :
    b22ArcTargetCells S Q n ⊆ dyadicRectangles (fun _ : Fin 2 => b22ArcBoxDepth S Q) :=
  dyadicRectangleCells_subset _ _ _ (b22ArcCutUpper_le_pow hnQ)

theorem b22ArcTargetCells_card_le (S : Finset ℝ) (Q n : ℕ) :
    (b22ArcTargetCells S Q n).card ≤ (2 * (b22ArcBoxDepth S Q + 1)) ^ 2 := by
  simpa only [b22ArcTargetCells, prod_const, card_univ, Fintype.card_fin] using
    dyadicRectangleCells_card_le (fun _ => b22ArcBoxDepth S Q) (fun _ => 0) (b22ArcCutUpper S n)

private theorem mem_wideArcs_iff_arcCuts {S : Finset ℝ} {Q n q a : ℕ} {width x : ℝ}
    (hWidth : 0 ≤ width) (hSmall : 2 * width * Q < 1)
    (hnQ : edgeTwo n ≤ Q) (hnW : b22NormalizedArcWidth n ≤ width) (hnS : b22NormalizedArcWidth n ∈ S)
    (hi : normalizedArcIndex Q q a) (hx : x ∈ rationalArcWindow q a width) :
    x ∈ wideArcs n ↔ ∀ i, (0 : ℕ) ≤ b22ArcCoordinates S q a x i ∧
      b22ArcCoordinates S q a x i < b22ArcCutUpper S n i := by
  constructor
  · intro h i
    obtain ⟨r, b, hr, hrQ, hb, hrC, hX⟩ := b22_mem_wideArcs_normalized.mp h
    have hrO : normalizedArcIndex Q r b := ⟨hr, hrQ.trans hnQ, hb, hrC⟩
    have hrW : x ∈ rationalArcWindow r b width := le_trans hX hnW
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (normalizedArcIndex_unique hWidth hSmall hi hrO hx hrW)
    fin_cases i
    · exact ⟨Nat.zero_le _, Nat.lt_succ_of_le hrQ⟩
    · exact ⟨Nat.zero_le _, Nat.lt_succ_of_le ((mem_rationalArcWindow_iff_rank hnS _ _).mp hX)⟩
  · intro h
    exact b22_mem_wideArcs_normalized.mpr
      ⟨q, a, hi.1, Nat.le_of_lt_succ (h 0).2, hi.2.2.1, hi.2.2.2,
        (mem_rationalArcWindow_iff_rank hnS _ _).mpr (Nat.le_of_lt_succ (h 1).2)⟩

/-- The wide arcs removed from the common set are exactly the selected masks. -/
theorem b22ArcTargetCells_sum_indicator {D : Set ℝ} {S : Finset ℝ} {Q n : ℕ} {width : ℝ}
    (hWidth : 0 ≤ width) (hSmall : 2 * width * Q < 1)
    (hnQ : edgeTwo n ≤ Q) (hnW : b22NormalizedArcWidth n ≤ width) (hnS : b22NormalizedArcWidth n ∈ S)
    (x : ℝ) :
    (∑ C ∈ b22ArcTargetCells S Q n, if x ∈ b22RankedArcMask D S Q width C then (1 : ℕ) else 0) =
      if x ∈ D ∩ wideArcs n then 1 else 0 := by
  by_cases hD : x ∈ D
  · by_cases hOut : x ∈ rationalArcCover Q width
    · obtain ⟨q, a, hi, hx⟩ := hOut
      have hMask (C : Fin 2 → DyadicCell) : x ∈ b22RankedArcMask D S Q width C ↔
          ∀ i, b22ArcCoordinates S q a x i ∈ dyadicCell (C i) := by
        simpa only [hD, true_and] using (mem_b22RankedArcMask_of_window (D := D)
          (S := S) (C := C) hWidth hSmall hi hx)
      simp_rw [hMask]
      have hPoint := dyadicRectangle_sum_indicator (fun _ => b22ArcBoxDepth S Q) (fun _ => 0)
        (b22ArcCutUpper S n) (b22ArcCoordinates S q a x) (b22ArcCutUpper_le_pow hnQ)
      have hCuts := mem_wideArcs_iff_arcCuts hWidth hSmall hnQ hnW hnS hi hx
      simp only [Set.mem_inter_iff, hD, true_and]
      refine Eq.trans ?_ (hPoint.trans ?_)
      · exact sum_congr rfl fun C _ => by
          by_cases h : ∀ i, b22ArcCoordinates S q a x i ∈ dyadicCell (C i) <;> simp [h]
      · by_cases h : x ∈ wideArcs n
        · simp only [ite_eq_left (hCuts.mp h), ite_eq_left h]
        · simp only [ite_eq_right (mt hCuts.mpr h), ite_eq_right h]
    · have hn : x ∉ wideArcs n := fun h => hOut (wideArcs_subset_rationalArcCover hnQ hnW h)
      have hMask (C : Fin 2 → DyadicCell) : x ∉ b22RankedArcMask D S Q width C := by
        intro h
        obtain ⟨_, q, a, hi, hx, _⟩ := mem_b22RankedArcMask.mp h
        exact hOut ⟨q, a, hi, hx⟩
      simp [hn, hMask]
  · have hMask (C : Fin 2 → DyadicCell) : x ∉ b22RankedArcMask D S Q width C :=
      fun h => hD (mem_b22RankedArcMask.mp h).1
    simp [hD, hMask]

/-- Recover the exact original deep-arc indicator using the common set and
the finitely many masks selected by this target. -/
theorem b22DeepArc_indicator_add_masks {D : Set ℝ} {S : Finset ℝ} {Q n : ℕ} {width : ℝ}
    (hD : (wideArcs n)ᶜ ⊆ D) (hWidth : 0 ≤ width) (hSmall : 2 * width * Q < 1)
    (hnQ : edgeTwo n ≤ Q) (hnW : b22NormalizedArcWidth n ≤ width) (hnS : b22NormalizedArcWidth n ∈ S)
    (x : ℝ) :
    (if x ∈ (wideArcs n)ᶜ then (1 : ℕ) else 0) +
      (∑ C ∈ b22ArcTargetCells S Q n, if x ∈ b22RankedArcMask D S Q width C then 1 else 0) =
      if x ∈ D then 1 else 0 := by
  rw [b22ArcTargetCells_sum_indicator hWidth hSmall hnQ hnW hnS]
  by_cases hx : x ∈ wideArcs n
  · simp [hx]
  · have hDx := hD hx
    simp [hx, hDx]

/-- Integration preserves the exact decomposition of the original deep-arc kernel. -/
theorem b22Kernel_add_rankedArcMasks {D : Set ℝ} {S : Finset ℝ} {Q n : ℕ} {width : ℝ}
    (hD : MeasurableSet D) (hDeep : (wideArcs n)ᶜ ⊆ D)
    (hWidth : 0 ≤ width) (hSmall : 2 * width * Q < 1)
    (hnQ : edgeTwo n ≤ Q) (hnW : b22NormalizedArcWidth n ≤ width) (hnS : b22NormalizedArcWidth n ∈ S)
    (k : ℤ) :
    kernel (wideArcs n)ᶜ k +
      (∑ C ∈ b22ArcTargetCells S Q n, kernel (b22RankedArcMask D S Q width C) k) = kernel D k := by
  have hInt (C : Fin 2 → DyadicCell) :
      IntervalIntegrable ((b22RankedArcMask D S Q width C).indicator (mode k)) volume 0 1 :=
    kernel_integrable _ (measurableSet_b22RankedArcMask hD _ _ _ _) k
  have hSumInt : IntervalIntegrable (fun t => ∑ C ∈ b22ArcTargetCells S Q n,
      (b22RankedArcMask D S Q width C).indicator (mode k) t) volume 0 1 := by
    convert IntervalIntegrable.sum (b22ArcTargetCells S Q n) (fun C _ => hInt C) using 1
    ext t
    simp
  unfold kernel
  rw [← intervalIntegral.integral_finsetSum (fun C _ => hInt C),
    ← intervalIntegral.integral_add (kernel_integrable _ (wideArcs_measurable n).compl k) hSumInt]
  refine intervalIntegral.integral_congr fun x _ => ?_
  simpa only [add_nsmul, ← sum_nsmul_assoc, ite_smul, one_nsmul, zero_nsmul, Set.indicator_apply] using
    congrArg (fun m : ℕ => m • mode k x) (b22DeepArc_indicator_add_masks hDeep hWidth hSmall hnQ hnW hnS x)

end

end B22SeparatedMeanSquareProof

end

section

namespace B22SeparatedMeanSquareProof

/-- Outside a common inner cover on the unit interval, the reduced
Dirichlet approximant lies strictly above the covered denominators. -/
theorem exists_reduced_approx_of_not_mem_rationalArcCover {α width : ℝ} {Q N : ℕ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hN : 0 < N)
    (hWidth : 1 / ((N : ℝ) + 1) ≤ width) (hOut : α ∉ rationalArcCover Q width) :
    ∃ q : ℕ, ∃ r : ℤ, 0 < q ∧ Q < q ∧ q ≤ N ∧ 0 ≤ r ∧ r ≤ (q : ℤ) ∧ IsCoprime (q : ℤ) r ∧
      |α - (r : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) ^ 2) := by
  obtain ⟨t, hDirichlet, hDen⟩ := Real.exists_rat_abs_sub_le_and_den_le α hN
  let q := t.den
  let r := t.num
  have hq : 0 < q := t.pos
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : 0 < (N : ℝ) + 1 := by positivity
  have hDist : |α - (r : ℝ) / (q : ℝ)| ≤ 1 / (((N : ℝ) + 1) * (q : ℝ)) := by
    simpa only [Rat.cast_def, q, r] using hDirichlet
  have hScaled : (q : ℝ) * |α - (r : ℝ) / (q : ℝ)| ≤ 1 / ((N : ℝ) + 1) := by
    calc
      _ ≤ (q : ℝ) * (1 / (((N : ℝ) + 1) * (q : ℝ))) := mul_le_mul_of_nonneg_left hDist hqR.le
      _ = _ := by field_simp [hqR.ne', hN1.ne']
  have hOne : 1 / ((N : ℝ) + 1) < 1 := (div_lt_one hN1).mpr (by linarith)
  have hScaledEq : (q : ℝ) * |α - (r : ℝ) / (q : ℝ)| = |(q : ℝ) * α - (r : ℝ)| := by
    have hMul : (q : ℝ) * (α - (r : ℝ) / (q : ℝ)) = (q : ℝ) * α - (r : ℝ) := by
      field_simp [hqR.ne']
    rw [← hMul, abs_mul, abs_of_pos hqR]
  have hNear : |(q : ℝ) * α - (r : ℝ)| < 1 := by
    rw [← hScaledEq]
    exact hScaled.trans_lt hOne
  have hαlo : 0 ≤ (q : ℝ) * α := mul_nonneg hqR.le hα.1
  have hαhi : (q : ℝ) * α ≤ q := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hα.2 hqR.le
  have hr0 : 0 ≤ r := by
    by_contra! hneg
    have hNeg : (r : ℝ) ≤ -1 := by exact_mod_cast (show r ≤ -1 by omega)
    linarith only [(abs_lt.mp hNear).2, hαlo, hNeg]
  have hrq : r ≤ (q : ℤ) := by
    by_contra! hLarge
    have hLargeR : (q : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast (show (q : ℤ) + 1 ≤ r by omega)
    linarith only [(abs_lt.mp hNear).1, hαhi, hLargeR]
  have hNat : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr0
  have hAbs : r.natAbs = r.toNat := (congrArg Int.natAbs hNat.symm).trans (Int.natAbs_natCast _)
  have hC : Nat.Coprime r.toNat q := by
    rw [← hAbs]
    exact t.reduced
  have hSmall : Q < q := by
    by_contra! hle
    have ha : r.toNat ≤ q := by exact_mod_cast (hNat.trans_le hrq)
    have haR : (r.toNat : ℝ) = (r : ℝ) := by exact_mod_cast hNat
    exact hOut ⟨q, r.toNat, ⟨hq, hle, ha, hC⟩, by
      change (q : ℝ) * |α - (r.toNat : ℝ) / (q : ℝ)| ≤ width
      rw [haR]
      exact hScaled.trans hWidth⟩
  have hCI : IsCoprime (q : ℤ) r := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_eq_natAbs_gcd_natAbs, Int.natAbs_natCast, hAbs]
    exact hC.symm
  refine ⟨q, r, hq, hSmall, hDen, hr0, hrq, hCI, hDist.trans ?_⟩
  have hqN : (q : ℝ) ≤ N := by exact_mod_cast hDen
  exact one_div_le_one_div_of_le (by positivity) (by
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right (by linarith only [hqN]) hqR.le)

end B22SeparatedMeanSquareProof

end

section

namespace B22SeparatedMeanSquareProof

noncomputable section

/-- The common inner arc complement for the targets between X and 2X. -/
def b22CommonDeepArcs (X : ℕ) : Set ℝ :=
  (rationalArcCover (edgeTwo X) (1 / ((edgeThree X : ℝ) + 1)))ᶜ

theorem measurableSet_b22CommonDeepArcs (X : ℕ) : MeasurableSet (b22CommonDeepArcs X) :=
  (measurableSet_rationalArcCover _ _).compl

/-- The actual frozen width contains the common Dirichlet-width cover of
denominator at most the cube root of the base target. -/
theorem b22_deepArcs_subset_commonDeepArcs {X n : ℕ} (hX : 1 ≤ X) (hXn : X ≤ n) (hn : n ≤ 2 * X) :
    (wideArcs n)ᶜ ⊆ b22CommonDeepArcs X := by
  have hXR1 : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hXR : (0 : ℝ) < X := zero_lt_one.trans_le hXR1
  have hXRn : (X : ℝ) ≤ n := by exact_mod_cast hXn
  have hnR : (0 : ℝ) < n := hXR.trans_le hXRn
  have hQ : edgeTwo X ≤ edgeTwo n := by
    unfold edgeTwo
    exact Nat.floor_mono (Real.rpow_le_rpow hXR.le hXRn (by norm_num))
  have hQ1 : 1 ≤ edgeTwo X := by
    exact Nat.le_floor (by simpa only [Nat.cast_one] using Real.one_le_rpow hXR1 (by norm_num : 0 ≤ (1 / 3 : ℝ)))
  have hQ1R : (1 : ℝ) ≤ edgeTwo X := by exact_mod_cast hQ1
  have hFloor : (X : ℝ) ^ (1 / 3 : ℝ) < (edgeTwo X : ℝ) + 1 := Nat.lt_floor_add_one _
  have hNFloor : (X : ℝ) ^ (2 / 3 : ℝ) ≤ (edgeThree X : ℝ) + 1 := (Nat.lt_floor_add_one _).le
  have hLog : 1 ≤ Nat.log 2 (n + 2) := Nat.le_log_of_pow_le (by decide) (by simp)
  have hLogSq : 1 ≤ (Nat.log 2 (n + 2)) ^ 2 := Nat.succ_le_of_lt (pow_pos hLog _)
  have hHeightNat : 4 * edgeTwo X ≤ height n := calc
    _ ≤ 256 * edgeTwo n := Nat.mul_le_mul (by decide) hQ
    _ ≤ _ := by simpa only [height, Nat.mul_one] using Nat.mul_le_mul_left (256 * edgeTwo n) hLogSq
  have hHeightR : (4 : ℝ) * (edgeTwo X : ℝ) ≤ height n := by exact_mod_cast hHeightNat
  have hHeight : 2 * (X : ℝ) ^ (1 / 3 : ℝ) ≤ height n := by
    linarith only [hFloor, hQ1R, hHeightR]
  have hPower : (X : ℝ) ^ (2 / 3 : ℝ) * (X : ℝ) ^ (1 / 3 : ℝ) = X := by
    rw [← Real.rpow_add hXR, show (2 / 3 : ℝ) + 1 / 3 = 1 by norm_num, Real.rpow_one]
  have hProduct : (n : ℝ) ≤ ((edgeThree X : ℝ) + 1) * (height n : ℝ) := calc
    _ ≤ 2 * (X : ℝ) := by exact_mod_cast hn
    _ = 2 * ((X : ℝ) ^ (2 / 3 : ℝ) * (X : ℝ) ^ (1 / 3 : ℝ)) := congrArg (2 * ·) hPower.symm
    _ = (X : ℝ) ^ (2 / 3 : ℝ) * (2 * (X : ℝ) ^ (1 / 3 : ℝ)) := by ring
    _ ≤ _ := mul_le_mul hNFloor hHeight (by positivity) (by positivity)
  unfold b22CommonDeepArcs
  apply b22_deepArcs_subset_of_innerCover hQ
  unfold b22NormalizedArcWidth
  exact (div_le_div_iff₀ (by positivity) hnR).mpr (by simpa only [one_mul, mul_one, mul_comm] using hProduct)

/-- The reduced approximant for the common B22 deep arcs has the actual
one-third to two-thirds denominator range. -/
theorem b22CommonDeepArcs_exists_reduced_approx {X : ℕ} (hX : 1 ≤ X) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hDeep : α ∈ b22CommonDeepArcs X) :
    ∃ q : ℕ, ∃ r : ℤ, 0 < q ∧ (X : ℝ) ^ (1 / 3 : ℝ) ≤ q ∧ q ≤ (X : ℝ) ^ (2 / 3 : ℝ) ∧
      IsCoprime (q : ℤ) r ∧ |α - (r : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) ^ 2) := by
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hN : 0 < edgeThree X := by
    exact Nat.le_floor (by simpa only [Nat.cast_one] using Real.one_le_rpow hX1 (by norm_num : 0 ≤ (2 / 3 : ℝ)))
  obtain ⟨q, r, hq, hQ, hqN, _, _, hC, hError⟩ :=
    exists_reduced_approx_of_not_mem_rationalArcCover hα hN le_rfl hDeep
  have hLower : (X : ℝ) ^ (1 / 3 : ℝ) ≤ q := calc
    _ ≤ (edgeTwo X : ℝ) + 1 := (Nat.lt_floor_add_one _).le
    _ ≤ _ := by exact_mod_cast Nat.succ_le_of_lt hQ
  have hUpper : (q : ℝ) ≤ (X : ℝ) ^ (2 / 3 : ℝ) := calc
    _ ≤ (edgeThree X : ℝ) := by exact_mod_cast hqN
    _ ≤ _ := Nat.floor_le (by positivity)
  exact ⟨q, r, hq, hLower, hUpper, hC, hError⟩

end

end B22SeparatedMeanSquareProof

end

section

open Finset

namespace B22SeparatedMeanSquareProof

/-- The number of positive divisors of a natural number. -/
def natDivisorCount (n : ℕ) : ℕ := n.divisors.card

theorem natDivisorCount_mul_le {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    natDivisorCount (a * b) ≤ natDivisorCount a * natDivisorCount b := by
  let pairs := a.divisors ×ˢ b.divisors
  let product (p : ℕ × ℕ) := p.1 * p.2
  have hsub : (a * b).divisors ⊆ pairs.image product := by
    intro d hd
    obtain ⟨s, t, hs, ht, hst⟩ := exists_dvd_and_dvd_of_dvd_mul (Nat.mem_divisors.mp hd).1
    exact mem_image.mpr ⟨(s, t), mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨hs, ha⟩, Nat.mem_divisors.mpr ⟨ht, hb⟩⟩, hst.symm⟩
  calc
    _ ≤ (pairs.image product).card := card_le_card hsub
    _ ≤ pairs.card := card_image_le
    _ = _ := card_product _ _

/-- Reindex the divisor sum by the two positive factors of each integer. -/
theorem sum_divisorSplits_eq {A : Type*} [AddCommMonoid A] (M : ℕ) (f : ℕ → ℕ → A) :
    (∑ m ∈ Icc 1 M, ∑ d ∈ m.divisors, f d (m / d)) =
      ∑ d ∈ Icc 1 M, ∑ e ∈ Icc 1 (M / d), f d e := by
  rw [sum_sigma', sum_sigma']
  refine sum_bij (fun x _ => ⟨x.2, x.1 / x.2⟩) ?_ ?_ ?_ ?_
  · rintro ⟨m, d⟩ h
    obtain ⟨hm, hmM⟩ := mem_Icc.mp (mem_sigma.mp h).1
    have hd : d ∣ m := (Nat.mem_divisors.mp (mem_sigma.mp h).2).1
    have hd0 := Nat.pos_of_dvd_of_pos hd hm
    have hdm := Nat.le_of_dvd hm hd
    exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨hd0, hdm.trans hmM⟩,
      mem_Icc.mpr ⟨Nat.div_pos hdm hd0, Nat.div_le_div_right hmM⟩⟩
  · rintro ⟨m, d⟩ hm ⟨m', d'⟩ hm' heq
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
    obtain ⟨hd, he⟩ := heq
    have h1 : d * (m / d) = m := Nat.mul_div_cancel' (Nat.mem_divisors.mp (mem_sigma.mp hm).2).1
    have h2 : d' * (m' / d') = m' := Nat.mul_div_cancel' (Nat.mem_divisors.mp (mem_sigma.mp hm').2).1
    have hFactor : m = m' :=
      h1.symm.trans ((congrArg₂ (· * ·) hd he).trans h2)
    exact Sigma.ext hFactor (heq_of_eq hd)
  · rintro ⟨d, e⟩ h
    obtain ⟨hd, _⟩ := mem_Icc.mp (mem_sigma.mp h).1
    obtain ⟨he, heM⟩ := mem_Icc.mp (mem_sigma.mp h).2
    have hPos : 0 < d * e := Nat.mul_pos hd he
    have hBound : d * e ≤ M := (Nat.mul_le_mul_left d heM).trans (Nat.mul_div_le M d)
    refine ⟨⟨d * e, d⟩, mem_sigma.mpr ⟨mem_Icc.mpr ⟨hPos, hBound⟩,
      Nat.mem_divisors.mpr ⟨dvd_mul_right d e, hPos.ne'⟩⟩, ?_⟩
    exact Sigma.ext rfl (heq_of_eq (Nat.mul_div_cancel_left e hd))
  · intro _ _
    rfl

/-- A divisor of a positive integer splits the next moment between two factors. -/
theorem natDivisorCount_pow_succ_le {m : ℕ} (hm : 0 < m) (k : ℕ) :
    (natDivisorCount m : ℝ) ^ (k + 1) ≤
      ∑ d ∈ m.divisors, (natDivisorCount d : ℝ) ^ k * (natDivisorCount (m / d) : ℝ) ^ k := by
  calc
    _ = ∑ _d ∈ m.divisors, (natDivisorCount m : ℝ) ^ k := by
      rw [sum_const, nsmul_eq_mul, pow_succ, mul_comm]
      rfl
    _ ≤ _ := by
      refine sum_le_sum fun d hd => ?_
      have hdiv := (Nat.mem_divisors.mp hd).1
      have hPos := Nat.pos_of_dvd_of_pos hdiv hm
      have he := Nat.div_pos (Nat.le_of_dvd hm hdiv) hPos
      have hc : natDivisorCount m ≤ natDivisorCount d * natDivisorCount (m / d) := by
        simpa only [Nat.mul_div_cancel' hdiv] using natDivisorCount_mul_le hPos.ne' he.ne'
      have hR : (natDivisorCount m : ℝ) ≤
          (natDivisorCount d : ℝ) * (natDivisorCount (m / d) : ℝ) := by exact_mod_cast hc
      simpa only [mul_pow] using pow_le_pow_left₀ (Nat.cast_nonneg _) hR k

private theorem weightedDivisorMoment_step (M k : ℕ) :
    (∑ m ∈ Icc 1 M, (natDivisorCount m : ℝ) ^ (k + 1) / m) ≤
      (∑ m ∈ Icc 1 M, (natDivisorCount m : ℝ) ^ k / m) ^ 2 := by
  let w (d : ℕ) : ℝ := (natDivisorCount d : ℝ) ^ k / d
  have hw (d : ℕ) : 0 ≤ w d := by dsimp [w]; positivity
  calc
    _ ≤ ∑ m ∈ Icc 1 M, ∑ d ∈ m.divisors, w d * w (m / d) := by
      refine sum_le_sum fun m hm => ?_
      have hm0 : 0 < m := (mem_Icc.mp hm).1
      have h := div_le_div_of_nonneg_right (natDivisorCount_pow_succ_le hm0 k) (Nat.cast_nonneg m)
      rw [sum_div] at h
      refine h.trans_eq (sum_congr rfl fun d hd => ?_)
      have hprod : (d : ℝ) * (m / d : ℕ) = m := by
        exact_mod_cast Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1
      simp only [w, div_mul_div_comm, hprod]
    _ = ∑ d ∈ Icc 1 M, ∑ e ∈ Icc 1 (M / d), w d * w e :=
      sum_divisorSplits_eq M fun d e => w d * w e
    _ ≤ (∑ m ∈ Icc 1 M, w m) ^ 2 := by
      rw [pow_two, sum_mul_sum]
      refine sum_le_sum fun d _ => sum_le_sum_of_subset_of_nonneg ?_ fun e _ _ =>
        mul_nonneg (hw d) (hw e)
      intro e he
      exact mem_Icc.mpr ⟨(mem_Icc.mp he).1, (mem_Icc.mp he).2.trans (Nat.div_le_self _ _)⟩

/-- Every fixed reciprocal-weighted divisor moment has a logarithmic bound. -/
theorem weightedDivisorMoment_le (M k : ℕ) :
    (∑ m ∈ Icc 1 M, (natDivisorCount m : ℝ) ^ k / m) ≤
      (1 + Real.log (M : ℝ)) ^ (2 ^ k) := by
  have hL : 0 ≤ 1 + Real.log (M : ℝ) := by
    by_cases h0 : M = 0
    · simp [h0]
    · have hm : (1 : ℝ) ≤ M := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0
      exact add_nonneg zero_le_one (Real.log_nonneg hm)
  induction k with
  | zero =>
    simp only [pow_zero, one_div, pow_one]
    simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using
      harmonic_le_one_add_log M
  | succ k ih =>
    have h0 : 0 ≤ ∑ m ∈ Icc 1 M, (natDivisorCount m : ℝ) ^ k / m :=
      sum_nonneg fun _ _ => by positivity
    calc
      _ ≤ (∑ m ∈ Icc 1 M, (natDivisorCount m : ℝ) ^ k / m) ^ 2 :=
        weightedDivisorMoment_step M k
      _ ≤ ((1 + Real.log (M : ℝ)) ^ (2 ^ k)) ^ 2 := pow_le_pow_left₀ h0 ih 2
      _ = _ := by rw [pow_succ (2 : ℕ), pow_mul]

/-- The unweighted divisor moment, with explicit exponent and constant. -/
theorem divisorMoment_le (M k : ℕ) (hM : 1 ≤ M) :
    (∑ m ∈ Icc 1 M, (natDivisorCount m : ℝ) ^ k) ≤
      (M : ℝ) * (1 + Real.log (M : ℝ)) ^ (2 ^ k - 1) := by
  induction k generalizing M with
  | zero => simp [Nat.card_Icc]
  | succ k ih =>
    let L := 1 + Real.log (M : ℝ)
    have hMR : (1 : ℝ) ≤ M := by exact_mod_cast hM
    have hL : 0 ≤ L := add_nonneg zero_le_one (Real.log_nonneg hMR)
    have hsplit : (∑ m ∈ Icc 1 M, (natDivisorCount m : ℝ) ^ (k + 1)) ≤
        ∑ d ∈ Icc 1 M, (natDivisorCount d : ℝ) ^ k *
          ∑ e ∈ Icc 1 (M / d), (natDivisorCount e : ℝ) ^ k := by
      calc
        _ ≤ ∑ m ∈ Icc 1 M, ∑ d ∈ m.divisors,
            (natDivisorCount d : ℝ) ^ k * (natDivisorCount (m / d) : ℝ) ^ k :=
          sum_le_sum fun _ hm => natDivisorCount_pow_succ_le (mem_Icc.mp hm).1 k
        _ = _ := by
          rw [sum_divisorSplits_eq M (fun d e => (natDivisorCount d : ℝ) ^ k * (natDivisorCount e : ℝ) ^ k)]
          simp only [mul_sum]
    calc
      _ ≤ _ := hsplit
      _ ≤ ∑ d ∈ Icc 1 M, (natDivisorCount d : ℝ) ^ k *
          ((M : ℝ) / d * L ^ (2 ^ k - 1)) := by
        refine sum_le_sum fun d hd => mul_le_mul_of_nonneg_left ?_ (by positivity)
        obtain ⟨hd0, hdM⟩ := mem_Icc.mp hd
        have hU : 1 ≤ M / d := Nat.div_pos hdM hd0
        have hUM : M / d ≤ M := Nat.div_le_self _ _
        have hUR : (0 : ℝ) < (M / d : ℕ) := by exact_mod_cast hU
        have hUR' : ((M / d : ℕ) : ℝ) ≤ M := by exact_mod_cast hUM
        have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
        have hUL : 1 + Real.log (↑(M / d) : ℝ) ≤ L :=
          by exact add_le_add le_rfl (Real.log_le_log hUR hUR')
        have hUL0 : 0 ≤ 1 + Real.log (↑(M / d) : ℝ) :=
          by exact add_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast hU))
        refine (ih (M / d) hU).trans ?_
        refine mul_le_mul ((le_div_iff₀ hdR).2 ?_) (pow_le_pow_left₀ hUL0 hUL _)
          (pow_nonneg hUL0 _) (by positivity)
        exact_mod_cast Nat.div_mul_le_self M d
      _ = ((M : ℝ) * L ^ (2 ^ k - 1)) *
          ∑ d ∈ Icc 1 M, (natDivisorCount d : ℝ) ^ k / d := by
        rw [mul_sum]
        exact sum_congr rfl fun d _ => by simp only [div_eq_mul_inv]; ring
      _ ≤ ((M : ℝ) * L ^ (2 ^ k - 1)) * L ^ (2 ^ k) :=
        mul_le_mul_of_nonneg_left (weightedDivisorMoment_le M k) (by positivity)
      _ = _ := by
        rw [mul_assoc, ← pow_add]
        have hPow : (0 : ℕ) < 2 ^ k := pow_pos (by decide) _
        have hExp : 2 ^ k - 1 + 2 ^ k = 2 ^ (k + 1) - 1 := by
          rw [pow_succ]
          omega
        rw [hExp]

end B22SeparatedMeanSquareProof

end

section

open Finset Filter

namespace B22SeparatedMeanSquareProof

private theorem eventually_one_add_log_pow_le_self (k : ℕ) :
    ∀ᶠ x : ℝ in atTop, (1 + Real.log x) ^ k ≤ x := by
  have hBound := (isLittleO_log_rpow_rpow_atTop (k : ℝ) (show (0 : ℝ) < 1 by norm_num)).bound
    (show (0 : ℝ) < ((2 : ℝ) ^ k)⁻¹ by positivity)
  filter_upwards [hBound, Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ),
    eventually_ge_atTop (1 : ℝ)] with x hx hLog hx1
  have h0 : 0 ≤ Real.log x := zero_le_one.trans hLog
  have hx0 : 0 ≤ x := zero_le_one.trans hx1
  have hLogPow : (Real.log x) ^ k ≤ ((2 : ℝ) ^ k)⁻¹ * x := by
    simpa only [Real.rpow_natCast, Real.rpow_one, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg h0 _), abs_of_nonneg hx0] using hx
  calc
    _ ≤ (2 * Real.log x) ^ k := pow_le_pow_left₀ (by positivity) (by linarith) _
    _ = (2 : ℝ) ^ k * (Real.log x) ^ k := mul_pow _ _ _
    _ ≤ (2 : ℝ) ^ k * (((2 : ℝ) ^ k)⁻¹ * x) :=
      mul_le_mul_of_nonneg_left hLogPow (by positivity)
    _ = x := by rw [← mul_assoc, mul_inv_cancel₀ (by positivity : (2 : ℝ) ^ k ≠ 0), one_mul]

/-- The divisor moments give eventual subpower bounds on each fixed power of the
divisor count. This is useful for the few terms closest to an integer phase. -/
theorem eventually_natDivisorCount_pow_le_rpow (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (natDivisorCount n : ℝ) ^ k ≤ (n : ℝ) ^ ε := by
  obtain ⟨j, hj⟩ := exists_nat_gt (2 / ε)
  have hjR : (0 : ℝ) < j := (show (0 : ℝ) < 2 / ε by positivity).trans hj
  have hj0 : 0 < j := by exact_mod_cast hjR
  have hExp : (2 : ℝ) ≤ ε * j := by
    simpa only [mul_comm] using ((div_lt_iff₀ hε).mp hj).le
  have hCast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hLog := hCast.eventually (eventually_one_add_log_pow_le_self (2 ^ (k * j) - 1))
  filter_upwards [hLog, eventually_ge_atTop (1 : ℕ)] with n hnLog hn1
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn0 : (0 : ℝ) ≤ n := zero_le_one.trans hnR
  have hSelf : (natDivisorCount n : ℝ) ^ (k * j) ≤
      ∑ m ∈ Icc 1 n, (natDivisorCount m : ℝ) ^ (k * j) :=
    single_le_sum (f := fun m : ℕ => (natDivisorCount m : ℝ) ^ (k * j))
      (fun _ _ => by positivity) (mem_Icc.mpr ⟨hn1, le_rfl⟩)
  have hPow : ((natDivisorCount n : ℝ) ^ k) ^ j ≤ ((n : ℝ) ^ ε) ^ j := calc
    _ = (natDivisorCount n : ℝ) ^ (k * j) := (pow_mul _ _ _).symm
    _ ≤ (n : ℝ) * (1 + Real.log (n : ℝ)) ^ (2 ^ (k * j) - 1) :=
      hSelf.trans (divisorMoment_le n (k * j) hn1)
    _ ≤ (n : ℝ) * n := mul_le_mul_of_nonneg_left hnLog hn0
    _ = (n : ℝ) ^ (2 : ℝ) := (pow_two (n : ℝ)).symm.trans (Real.rpow_two _).symm
    _ ≤ (n : ℝ) ^ (ε * j) := Real.rpow_le_rpow_of_exponent_le hnR hExp
    _ = _ := by rw [Real.rpow_mul hn0, Real.rpow_natCast]
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) hj0.ne').mp hPow

end B22SeparatedMeanSquareProof

end

section

open Finset Filter

namespace B22SeparatedMeanSquareProof

noncomputable section

/-- Integer powers of this scale express the two sets of Vaughan bounds. -/
def b22VaughanScale (X : ℕ) : ℝ := (X : ℝ) ^ (1 / 24 : ℝ)

/-- A common auxiliary Vaughan cutoff for every short slice. -/
def b22VaughanUniformCutoff (X : ℕ) : ℕ := ⌊(b22VaughanScale X) ^ 2⌋₊

/-- A common logarithmic bound for the coefficient and harmonic estimates. -/
def b22VaughanLogScale (cap : ℕ) : ℝ := 1 + Real.log ((8 * (cap + 1) : ℕ) : ℝ)

theorem b22VaughanScale_pow (X k : ℕ) :
    (b22VaughanScale X) ^ k = (X : ℝ) ^ ((k : ℝ) / 24) := by
  unfold b22VaughanScale
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg X)]
  congr 1
  ring

theorem b22VaughanScale_one_le {X : ℕ} (hX : 1 ≤ X) : 1 ≤ b22VaughanScale X :=
  Real.one_le_rpow (by exact_mod_cast hX) (by norm_num)

theorem b22VaughanScale_pow_twentyFour (X : ℕ) : (b22VaughanScale X) ^ 24 = (X : ℝ) := by
  rw [b22VaughanScale_pow]
  norm_num

theorem b22VaughanScale_pow_six (X : ℕ) : (b22VaughanScale X) ^ 6 = (X : ℝ) ^ (1 / 4 : ℝ) := by
  rw [b22VaughanScale_pow, show ((6 : ℕ) : ℝ) / 24 = 1 / 4 by norm_num]

theorem b22VaughanScale_pow_eight (X : ℕ) : (b22VaughanScale X) ^ 8 = (X : ℝ) ^ (1 / 3 : ℝ) := by
  rw [b22VaughanScale_pow, show ((8 : ℕ) : ℝ) / 24 = 1 / 3 by norm_num]

theorem b22VaughanScale_pow_sixteen (X : ℕ) : (b22VaughanScale X) ^ 16 = (X : ℝ) ^ (2 / 3 : ℝ) := by
  rw [b22VaughanScale_pow, show ((16 : ℕ) : ℝ) / 24 = 2 / 3 by norm_num]

/-- The fixed short window contains the original short range of every
target between X and 2X. -/
def b22VaughanShortRange (X : ℕ) : Finset ℕ := Ico (edgeOne X + 1) (edgeTwo (2 * X) + 1)

theorem b22VaughanShortRange_mem {X n a : ℕ} (hXn : X ≤ n) (hn : n ≤ 2 * X)
    (ha : edgeOne n < a) (ha' : a ≤ edgeTwo n) : a ∈ b22VaughanShortRange X := by
  have h1 : edgeOne X ≤ edgeOne n := Nat.floor_mono <|
    Real.rpow_le_rpow (Nat.cast_nonneg X) (by exact_mod_cast hXn) (by norm_num)
  have h2 : edgeTwo n ≤ edgeTwo (2 * X) := Nat.floor_mono <|
    Real.rpow_le_rpow (Nat.cast_nonneg n) (by exact_mod_cast hn) (by norm_num)
  exact mem_Ico.mpr ⟨Nat.succ_le_of_lt (h1.trans_lt ha), Nat.lt_succ_of_le (ha'.trans h2)⟩

theorem b22VaughanShortRange_scales {X : ℕ} (hX : 1 ≤ X) :
    (b22VaughanScale X) ^ 6 ≤ (↑(edgeOne X + 1) : ℝ) ∧
      (↑(edgeTwo (2 * X) + 1) : ℝ) ≤ 3 * (b22VaughanScale X) ^ 8 := by
  constructor
  · rw [b22VaughanScale_pow_six, Nat.cast_add, Nat.cast_one]
    exact (Nat.lt_floor_add_one _).le
  · rw [Nat.cast_add, Nat.cast_one, b22VaughanScale_pow_eight]
    have hEnd : (edgeTwo (2 * X) : ℝ) ≤ (↑(2 * X) : ℝ) ^ (1 / 3 : ℝ) :=
      Nat.floor_le (by positivity)
    have hDouble : (↑(2 * X) : ℝ) ^ (1 / 3 : ℝ) ≤ 2 * (X : ℝ) ^ (1 / 3 : ℝ) := by
      push_cast
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (Nat.cast_nonneg X)]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1 / 3 : ℝ) ≤ 1)
    have hRoot : 1 ≤ (X : ℝ) ^ (1 / 3 : ℝ) := Real.one_le_rpow (by exact_mod_cast hX) (by norm_num)
    linarith only [hEnd.trans hDouble, hRoot]

theorem b22VaughanUniformCutoff_scales {X : ℕ} (hX : 1 ≤ X) :
    1 ≤ b22VaughanUniformCutoff X ∧ (b22VaughanUniformCutoff X : ℝ) ≤ (b22VaughanScale X) ^ 2 ∧
      (b22VaughanScale X) ^ 2 < (↑(b22VaughanUniformCutoff X + 1) : ℝ) ∧
      (b22VaughanUniformCutoff X) ^ 2 ≤ X := by
  let s := b22VaughanScale X
  let V := b22VaughanUniformCutoff X
  have hs := b22VaughanScale_one_le hX
  have hV : (V : ℝ) ≤ s ^ 2 := Nat.floor_le (by positivity)
  have hV2 : (V : ℝ) ^ 2 ≤ X := calc
    _ ≤ (s ^ 2) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hV 2
    _ = s ^ 4 := by ring
    _ ≤ s ^ 24 := pow_le_pow_right₀ hs (by decide)
    _ = _ := b22VaughanScale_pow_twentyFour X
  refine ⟨Nat.le_floor (by simpa using pow_le_pow_left₀ zero_le_one hs 2), hV, ?_, by exact_mod_cast hV2⟩
  rw [Nat.cast_add, Nat.cast_one]
  exact Nat.lt_floor_add_one _

theorem b22VaughanLogScale_bounds (cap m : ℕ) (hm : m ≤ 8 * (cap + 1)) :
    1 + Real.log (m : ℝ) ≤ b22VaughanLogScale cap := by
  by_cases h0 : m = 0
  · subst m
    simp only [Nat.cast_zero, Real.log_zero, add_zero, b22VaughanLogScale]
    exact le_add_of_nonneg_right (Real.log_natCast_nonneg _)
  · have hmPos : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero h0
    have hmR : (m : ℝ) ≤ ((8 * (cap + 1) : ℕ) : ℝ) := by exact_mod_cast hm
    exact add_le_add le_rfl (Real.log_le_log hmPos hmR)

theorem b22VaughanLogScale_one_le (cap : ℕ) : 1 ≤ b22VaughanLogScale cap := by
  simpa only [Nat.cast_zero, Real.log_zero, add_zero] using b22VaughanLogScale_bounds cap 0 (Nat.zero_le _)

theorem b22VaughanLogScale_harmonic_le {cap q : ℕ} (hq : q ≤ cap) :
    (harmonic (2 * q - 2) : ℝ) ≤ b22VaughanLogScale cap :=
  (harmonic_le_one_add_log _).trans (b22VaughanLogScale_bounds cap _ (by omega))

/-- The endpoint-row bound needed in the Type I estimate holds uniformly
throughout every relevant row interval at sufficiently large ambient size. -/
theorem eventually_b22VaughanRowDivisorBound :
    ∀ᶠ X : ℕ in atTop, ∀ x : ℕ, (b22VaughanScale X) ^ 6 ≤ (x : ℝ) → x ≤ 8 * X →
      (natDivisorCount x : ℝ) ^ 3 ≤ 64 * b22VaughanScale X := by
  obtain ⟨b, hb⟩ := eventually_atTop.1
    (eventually_natDivisorCount_pow_le_rpow 3 (show (0 : ℝ) < 1 / 24 by norm_num))
  refine eventually_atTop.2 ⟨(b + 1) ^ 4, ?_⟩
  intro X hX x hx hCap
  have hPow : (((b + 1 : ℕ) ^ 4 : ℕ) : ℝ) ^ (1 / 4 : ℝ) = (↑(b + 1) : ℝ) := by
    rw [Nat.cast_pow, ← Real.rpow_natCast (↑(b + 1) : ℝ) 4, ← Real.rpow_mul (Nat.cast_nonneg (b + 1)),
      show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one]
  have hbX : (↑(b + 1) : ℝ) ≤ (b22VaughanScale X) ^ 6 := by
    rw [b22VaughanScale_pow_six, ← hPow]
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hX) (by norm_num)
  have hbx : b ≤ x := by
    exact (Nat.le_succ b).trans (by exact_mod_cast hbX.trans hx)
  have hEight : (8 : ℝ) ^ (1 / 24 : ℝ) ≤ 8 := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 8) (by norm_num : (1 / 24 : ℝ) ≤ 1)
  calc
    _ ≤ (x : ℝ) ^ (1 / 24 : ℝ) := hb x hbx
    _ ≤ (8 * (X : ℝ)) ^ (1 / 24 : ℝ) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hCap) (by norm_num)
    _ = (8 : ℝ) ^ (1 / 24 : ℝ) * b22VaughanScale X :=
      Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 8) (Nat.cast_nonneg X)
    _ ≤ _ := mul_le_mul_of_nonneg_right (hEight.trans (by norm_num)) (by unfold b22VaughanScale; positivity)

end

end B22SeparatedMeanSquareProof

end

section

open Finset

namespace B22SeparatedMeanSquareProof

/-- Rounding each endpoint separately changes their difference by less than one. -/
theorem floorDifference_error_lt_one (x y : ℝ) :
    |((⌊x⌋ - ⌊y⌋ : ℤ) : ℝ) - (x - y)| < 1 := by
  push_cast
  exact abs_lt.mpr ⟨by linarith [Int.floor_le y, Int.lt_floor_add_one x],
    by linarith [Int.floor_le x, Int.lt_floor_add_one y]⟩

/-- A gap in the real readings preserves a strict threshold under integer labels. -/
theorem floorDifference_strictCut_iff {x y t : ℝ} (hgap : 1 ≤ abs (|x - y| - t)) :
    ⌊t⌋ < |(⌊x⌋ - ⌊y⌋ : ℤ)| ↔ t < |x - y| := by
  rw [Int.floor_lt, Int.cast_abs]
  let z : ℝ := ((⌊x⌋ - ⌊y⌋ : ℤ) : ℝ)
  have hUpper : |z| - |x - y| < 1 :=
    (abs_sub_abs_le_abs_sub _ _).trans_lt (floorDifference_error_lt_one x y)
  have hLower : |x - y| - |z| < 1 := by
    refine (abs_sub_abs_le_abs_sub _ _).trans_lt ?_
    rw [abs_sub_comm]
    exact floorDifference_error_lt_one x y
  change t < |z| ↔ t < |x - y|
  constructor
  · intro h
    by_contra! hn
    rw [abs_of_nonpos (sub_nonpos.mpr hn)] at hgap
    linarith
  · intro h
    rw [abs_of_pos (sub_pos.mpr h)] at hgap
    linarith

/-- Moving the threshold between its adjacent readings preserves ties and
places it at least half the separation distance from every reading. -/
theorem finiteThreshold_with_margin (S : Finset ℝ) {δ t : ℝ}
    (hSep : ∀ x ∈ S, ∀ y ∈ S, x < y → δ ≤ y - x)
    (hLeft : ∃ x ∈ S, x ≤ t) (hRight : ∃ x ∈ S, t < x) :
    ∃ t' : ℝ, ∀ x ∈ S, (x ≤ t ↔ x ≤ t') ∧ δ / 2 ≤ |x - t'| := by
  let left := S.filter fun x => x ≤ t
  let right := S.filter fun x => t < x
  have hl : left.Nonempty := by simpa [left, Finset.Nonempty] using hLeft
  have hr : right.Nonempty := by simpa [right, Finset.Nonempty] using hRight
  let l := left.max' hl
  let r := right.min' hr
  have hlmem := mem_filter.mp (max'_mem left hl)
  have hrmem := mem_filter.mp (min'_mem right hr)
  have hGap : δ ≤ r - l := hSep l hlmem.1 r hrmem.1 (hlmem.2.trans_lt hrmem.2)
  refine ⟨(l + r) / 2, fun x hx => ?_⟩
  rcases le_or_gt x t with hx' | hx'
  · have hxl : x ≤ l := le_max' left x (mem_filter.mpr ⟨hx, hx'⟩)
    have hxmid : x ≤ (l + r) / 2 := by linarith
    refine ⟨iff_of_true hx' hxmid, ?_⟩
    rw [abs_of_nonpos (sub_nonpos.mpr hxmid)]
    linarith
  · have hxr : r ≤ x := min'_le right x (mem_filter.mpr ⟨hx, hx'⟩)
    have hmid : (l + r) / 2 < x := by linarith
    refine ⟨iff_of_false hx'.not_ge hmid.not_ge, ?_⟩
    rw [abs_of_pos (sub_pos.mpr hmid)]
    linarith

/-- Distinct positive ratios with bounded numerator and denominator give
uniformly separated logarithmic readings. -/
theorem logRatio_sub_logRatio_ge {a b c d B : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (haB : a ≤ B) (hdB : d ≤ B) (hRatio : c * b < a * d) :
    1 / (B : ℝ) ^ 2 ≤ Real.log ((a : ℝ) / b) - Real.log ((c : ℝ) / d) := by
  let u := (a : ℝ) * d
  let v := (c : ℝ) * b
  have hu : 0 < u := mul_pos (by exact_mod_cast ha) (by exact_mod_cast hd)
  have hv : 0 < v := mul_pos (by exact_mod_cast hc) (by exact_mod_cast hb)
  have huB : u ≤ (B : ℝ) ^ 2 := by
    dsimp [u]
    exact_mod_cast (Nat.mul_le_mul haB hdB).trans_eq (pow_two B).symm
  have huv : v + 1 ≤ u := by
    dsimp [v, u]
    exact_mod_cast (show c * b + 1 ≤ a * d from hRatio)
  have hLogs : Real.log ((a : ℝ) / b) - Real.log ((c : ℝ) / d) = -Real.log (v / u) := by
    dsimp [v, u]
    rw [Real.log_div (by positivity) (by positivity), Real.log_div (by positivity) (by positivity),
      Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)]
    ring
  calc
    _ ≤ 1 / u := one_div_le_one_div_of_le hu huB
    _ ≤ (u - v) / u := div_le_div_of_nonneg_right (by linarith) hu.le
    _ = 1 - v / u := by rw [sub_div, div_self hu.ne']
    _ ≤ _ := by
      rw [hLogs]
      linarith [Real.log_le_sub_one_of_pos (div_pos hv hu)]

/-- A short-factor label at resolution finer than the gap between rational readings. -/
noncomputable def shortLogLabel (B a : ℕ) : ℤ :=
  ⌊(8 * (B : ℝ) ^ 2) * Real.log (a : ℝ)⌋

private theorem abs_log_ratio (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    |Real.log ((a : ℝ) / b)| = Real.log (((max a b : ℕ) : ℝ) / (min a b : ℕ)) := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  rcases le_total b a with h | h
  · rw [max_eq_left h, min_eq_right h, abs_of_nonneg]
    exact Real.log_nonneg ((le_div_iff₀ hb').2 (by simpa only [one_mul, Nat.cast_le] using h))
  · rw [max_eq_right h, min_eq_left h, abs_of_nonpos]
    · rw [Real.log_div ha'.ne' hb'.ne', Real.log_div hb'.ne' ha'.ne']
      ring
    · exact Real.log_nonpos (div_nonneg ha'.le hb'.le)
        ((div_le_iff₀ hb').2 (by simpa only [one_mul, Nat.cast_le] using h))

/-- Uniform bounds for all labels in the original short-factor range. -/
theorem shortLogLabel_bounds {B a : ℕ} (ha : 1 ≤ a) (hB : a ≤ B) :
    0 ≤ shortLogLabel B a ∧ shortLogLabel B a ≤ shortLogLabel B B := by
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hB' : (a : ℝ) ≤ B := by exact_mod_cast hB
  exact ⟨Int.floor_nonneg.mpr (mul_nonneg (by positivity) (Real.log_nonneg ha')),
    Int.floor_mono (mul_le_mul_of_nonneg_left
      (Real.log_le_log (zero_lt_one.trans_le ha') hB') (by positivity))⟩

/-- An odd period with room for all signed differences of the short labels. -/
noncomputable def shortRatioModulus (B : ℕ) : ℕ :=
  4 * ((shortLogLabel B B).toNat + 1) + 1

instance (B : ℕ) : NeZero (shortRatioModulus B) := ⟨by unfold shortRatioModulus; omega⟩

theorem shortRatioModulus_properties {B : ℕ} (hB : 0 < B) :
    2 * shortLogLabel B B < (shortRatioModulus B : ℤ) ∧
      shortRatioModulus B % 2 = 1 ∧ 3 ≤ shortRatioModulus B := by
  have hD := (shortLogLabel_bounds hB le_rfl).1
  unfold shortRatioModulus
  omega

theorem shortRatioModulus_log_le {B : ℕ} (hB : 0 < B) :
    Real.log (shortRatioModulus B : ℝ) ≤ Real.log 37 + 3 * Real.log B := by
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hD := (shortLogLabel_bounds hB le_rfl).1
  have hDUpper : (shortLogLabel B B : ℝ) ≤ 8 * (B : ℝ) ^ 3 := calc
    _ ≤ 8 * (B : ℝ) ^ 2 * Real.log B := Int.floor_le _
    _ ≤ 8 * (B : ℝ) ^ 2 * (B : ℝ) :=
      mul_le_mul_of_nonneg_left ((Real.log_le_sub_one_of_pos hB').trans (by linarith)) (by positivity)
    _ = _ := by ring
  have hCast : ((shortLogLabel B B).toNat : ℝ) = (shortLogLabel B B : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hD
  have hPow : (1 : ℝ) ≤ (B : ℝ) ^ 3 := one_le_pow₀ hB1
  have hBound : (shortRatioModulus B : ℝ) ≤ 37 * (B : ℝ) ^ 3 := by
    unfold shortRatioModulus
    push_cast
    rw [hCast]
    linarith
  have hN : (0 : ℝ) < shortRatioModulus B := by exact_mod_cast NeZero.pos (shortRatioModulus B)
  apply (Real.log_le_log hN hBound).trans_eq
  rw [Real.log_mul (by norm_num) (pow_ne_zero _ hB'.ne'), Real.log_pow]
  norm_num

set_option maxHeartbeats 800000 in
/-- Every real threshold on the full short-factor grid is exactly an integer cut
on differences of one common set of labels. A threshold of `-1` admits every pair. -/
theorem shortLogLabel_realCut (B : ℕ) (hB : 0 < B) (s : ℝ) :
    ∃ d : ℤ, -1 ≤ d ∧ d ≤ shortLogLabel B B ∧
      ∀ a b : ℕ, 1 ≤ a → a ≤ B → 1 ≤ b → b ≤ B →
        (d < |shortLogLabel B a - shortLogLabel B b| ↔
          Real.exp s * ((min a b : ℕ) : ℝ) < ((max a b : ℕ) : ℝ)) := by
  classical
  let S := Icc 1 B ×ˢ Icc 1 B
  let reading : ℕ × ℕ → ℝ := fun p => |Real.log ((p.1 : ℝ) / p.2)|
  let R := S.image reading
  let K : ℝ := 8 * (B : ℝ) ^ 2
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  have hK : 0 < K := by dsimp [K]; positivity
  have hD : 0 ≤ shortLogLabel B B := (shortLogLabel_bounds hB le_rfl).1
  have hmem (a b : ℕ) (ha : 1 ≤ a) (haB : a ≤ B) (hb : 1 ≤ b) (hbB : b ≤ B) :
      reading (a, b) ∈ R :=
    mem_image_of_mem reading (mem_product.mpr ⟨mem_Icc.mpr ⟨ha, haB⟩, mem_Icc.mpr ⟨hb, hbB⟩⟩)
  have hReal (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
      s < reading (a, b) ↔ Real.exp s * ((min a b : ℕ) : ℝ) < ((max a b : ℕ) : ℝ) := by
    have hm : (0 : ℝ) < (min a b : ℕ) := by exact_mod_cast lt_min ha hb
    have hM : (0 : ℝ) < (max a b : ℕ) := by exact_mod_cast ha.trans (le_max_left a b)
    change s < |Real.log ((a : ℝ) / b)| ↔ _
    rw [abs_log_ratio a b ha hb, ← lt_div_iff₀ hm]
    exact Real.exp_lt_exp.symm.trans (by rw [Real.exp_log (div_pos hM hm)])
  have hRange : ∀ x ∈ R, 0 ≤ x ∧ x ≤ Real.log B := by
    intro x hx
    obtain ⟨⟨a, b⟩, hp, rfl⟩ := mem_image.mp hx
    obtain ⟨⟨ha, haB⟩, ⟨hb, hbB⟩⟩ :=
      (mem_product.mp hp).imp (fun h => mem_Icc.mp h) (fun h => mem_Icc.mp h)
    refine ⟨abs_nonneg _, ?_⟩
    have hm : (1 : ℝ) ≤ (min a b : ℕ) := by exact_mod_cast le_min ha hb
    have hM : (0 : ℝ) < (max a b : ℕ) := by exact_mod_cast ha.trans (le_max_left a b)
    have hMB : ((max a b : ℕ) : ℝ) ≤ B := by exact_mod_cast max_le haB hbB
    change |Real.log ((a : ℝ) / b)| ≤ _
    rw [abs_log_ratio a b ha hb]
    exact Real.log_le_log (div_pos hM (by positivity))
      ((div_le_self hM.le hm).trans hMB)
  have hSep : ∀ x ∈ R, ∀ y ∈ R, x < y → 1 / (B : ℝ) ^ 2 ≤ y - x := by
    intro x hx y hy hxy
    obtain ⟨⟨a, b⟩, hp, rfl⟩ := mem_image.mp hx
    obtain ⟨⟨c, e⟩, hq, rfl⟩ := mem_image.mp hy
    obtain ⟨⟨ha, haB⟩, ⟨hb, hbB⟩⟩ :=
      (mem_product.mp hp).imp (fun h => mem_Icc.mp h) (fun h => mem_Icc.mp h)
    obtain ⟨⟨hc, hcB⟩, ⟨he, heB⟩⟩ :=
      (mem_product.mp hq).imp (fun h => mem_Icc.mp h) (fun h => mem_Icc.mp h)
    change |Real.log ((a : ℝ) / b)| < |Real.log ((c : ℝ) / e)| at hxy
    rw [abs_log_ratio a b ha hb, abs_log_ratio c e hc he] at hxy
    have hLowPos : (0 : ℝ) < (min a b : ℕ) := by exact_mod_cast lt_min ha hb
    have hHighPos : (0 : ℝ) < (min c e : ℕ) := by exact_mod_cast lt_min hc he
    have haPos : (0 : ℝ) < (max a b : ℕ) := by exact_mod_cast ha.trans (le_max_left a b)
    have hcPos : (0 : ℝ) < (max c e : ℕ) := by exact_mod_cast hc.trans (le_max_left c e)
    have hRat := (Real.log_lt_log_iff (div_pos haPos hLowPos) (div_pos hcPos hHighPos)).mp hxy
    have hCross := (div_lt_div_iff₀ hLowPos hHighPos).mp hRat
    change 1 / (B : ℝ) ^ 2 ≤ |Real.log ((c : ℝ) / e)| - |Real.log ((a : ℝ) / b)|
    rw [abs_log_ratio a b ha hb, abs_log_ratio c e hc he]
    exact logRatio_sub_logRatio_ge (hc.trans (le_max_left c e)) (lt_min hc he)
      (ha.trans (le_max_left a b)) (lt_min ha hb) (max_le hcB heB) (le_trans (min_le_left a b) haB)
      (by exact_mod_cast hCross)
  by_cases hL : ∃ x ∈ R, x ≤ s
  · by_cases hR : ∃ x ∈ R, s < x
    · obtain ⟨t, ht⟩ := finiteThreshold_with_margin R hSep hL hR
      obtain ⟨l, hl, hl'⟩ := hL
      obtain ⟨r, hr, hr'⟩ := hR
      have htB : t ≤ Real.log B := (lt_of_not_ge (fun h => hr'.not_ge ((ht r hr).1.mpr h))).le.trans
        (hRange r hr).2
      refine ⟨⌊K * t⌋, ?_, Int.floor_mono (mul_le_mul_of_nonneg_left htB hK.le), ?_⟩
      · have ht0 := (hRange l hl).1.trans ((ht l hl).1.mp hl')
        exact (by omega : (-1 : ℤ) ≤ 0).trans (Int.floor_nonneg.mpr (mul_nonneg hK.le ht0))
      · intro a b ha haB hb hbB
        have hT := ht _ (hmem a b ha haB hb hbB)
        have hscaled : |K * Real.log (a : ℝ) - K * Real.log (b : ℝ)| = K * reading (a, b) := by
          change _ = K * |Real.log ((a : ℝ) / b)|
          rw [← mul_sub, abs_mul, abs_of_pos hK, Real.log_div (by positivity) (by positivity)]
        have hgap : 1 ≤ abs (|K * Real.log (a : ℝ) - K * Real.log (b : ℝ)| - K * t) := by
          rw [hscaled, ← mul_sub, abs_mul, abs_of_pos hK]
          refine le_trans ?_ (mul_le_mul_of_nonneg_left hT.2 hK.le)
          dsimp [K]
          field_simp [hB'.ne']
          norm_num
        change ⌊K * t⌋ < |(⌊K * Real.log (a : ℝ)⌋ - ⌊K * Real.log (b : ℝ)⌋ : ℤ)| ↔ _
        rw [floorDifference_strictCut_iff hgap, hscaled, mul_lt_mul_iff_right₀ hK, ← hReal a b ha hb]
        simpa only [not_le] using hT.1.not.symm
    · refine ⟨shortLogLabel B B, (by omega), le_rfl, ?_⟩
      intro a b ha haB hb hbB
      have ha' := shortLogLabel_bounds ha haB
      have hb' := shortLogLabel_bounds hb hbB
      have hab : |shortLogLabel B a - shortLogLabel B b| ≤ shortLogLabel B B := abs_le.mpr
        ⟨by omega, by omega⟩
      exact iff_of_false hab.not_gt (fun h => hR ⟨_, hmem _ _ ha haB hb hbB, (hReal _ _ ha hb).mpr h⟩)
  · refine ⟨-1, le_rfl, by omega, ?_⟩
    intro a b ha haB hb hbB
    rw [← hReal a b ha hb]
    exact iff_of_true ((by omega : (-1 : ℤ) < 0).trans_le (abs_nonneg _))
      (lt_of_not_ge fun h => hL ⟨_, hmem _ _ ha haB hb hbB, h⟩)

end B22SeparatedMeanSquareProof

end

section

open Finset

namespace B22SeparatedMeanSquareProof

noncomputable section

variable {N : ℕ} [NeZero N]

/-- Normalize the discrete Fourier coefficients so inversion is a sum of characters. -/
def normalizedDFT (f : ZMod N → ℂ) (k : ZMod N) : ℂ :=
  (N : ℂ)⁻¹ * ZMod.dft f k

theorem normalizedDFT_sub (f : ZMod N → ℂ) (a b : ZMod N) :
    f (a - b) = ∑ k : ZMod N, normalizedDFT f k *
      ZMod.stdAddChar (k * a) * ZMod.stdAddChar (-(k * b)) := by
  have h := congrFun (ZMod.dft.symm_apply_apply f) (a - b)
  rw [ZMod.invDFT_apply] at h
  rw [← h]
  simp only [smul_eq_mul, mul_sum, normalizedDFT]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_sub, sub_eq_add_neg, AddChar.map_add_eq_mul]
  ring

/-- The indicator of the part outside the centered interval `[-d,d]`. -/
def centeredShortCut (d : ℤ) (x : ZMod N) : ℂ :=
  if d < |x.valMinAbs| then 1 else 0

/-- A single envelope for all centered cuts at this modulus. -/
def centeredCutEnvelope (k : ZMod N) : ℝ :=
  if k.valMinAbs = 0 then 1 else 1 / (2 * |(k.valMinAbs : ℝ)|)

omit [NeZero N] in
theorem centeredCutEnvelope_nonneg (k : ZMod N) : 0 ≤ centeredCutEnvelope k := by
  unfold centeredCutEnvelope
  split_ifs <;> positivity

private theorem sum_centeredInterval {A : Type*} [AddCommMonoid A]
    (f : ZMod N → A) {d : ℤ} (hd : 2 * d < (N : ℤ)) :
    ∑ x : ZMod N, (if |x.valMinAbs| ≤ d then f x else 0) =
      ∑ x ∈ Icc (-d) d, f (x : ZMod N) := by
  classical
  rw [← sum_filter]
  refine sum_bij (fun x _ => x.valMinAbs) ?_ ?_ ?_ ?_
  · intro x hx
    exact mem_Icc.mpr (abs_le.mp (mem_filter.mp hx).2)
  · exact fun _ _ _ _ h => ZMod.injective_valMinAbs h
  · intro x hx
    obtain ⟨hl, hu⟩ := mem_Icc.mp hx
    have hv : (x : ZMod N).valMinAbs = x := (ZMod.valMinAbs_spec _ _).2
      ⟨rfl, ⟨by omega, by omega⟩⟩
    refine ⟨(x : ZMod N), mem_filter.mpr ⟨mem_univ _, ?_⟩, hv⟩
    rw [hv]
    exact abs_le.mpr ⟨hl, hu⟩
  · intro x _
    rw [ZMod.coe_valMinAbs]

private theorem norm_stdAddChar (x : ZMod N) : ‖ZMod.stdAddChar x‖ = 1 := by
  rw [ZMod.stdAddChar_apply]
  simp

private theorem centeredInterval_geometric (d : ℤ) (k : ZMod N) :
    ∑ x ∈ Icc (-d) d, ZMod.stdAddChar (-( (x : ZMod N) * k)) =
      ZMod.stdAddChar ((d : ZMod N) * k) *
        ∑ j ∈ range (2 * d + 1).toNat, (ZMod.stdAddChar (-k)) ^ j := by
  rw [mul_sum]
  symm
  refine sum_bij (fun j _ => (j : ℤ) - d) ?_ ?_ ?_ ?_
  · intro j hj
    have hj' := mem_range.mp hj
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  · intro i _ j _ hij
    omega
  · intro x hx
    obtain ⟨hl, hu⟩ := mem_Icc.mp hx
    exact ⟨(x + d).toNat, mem_range.mpr (by omega), by omega⟩
  · intro j _
    rw [← (ZMod.stdAddChar (N := N)).map_nsmul_eq_pow, nsmul_eq_mul,
      ← AddChar.map_add_eq_mul]
    congr 1
    push_cast
    ring

private theorem centeredCut_dft_mul_chord_le {d : ℤ} (hd : 2 * d < (N : ℤ))
    {k : ZMod N} (hk : k ≠ 0) :
    ‖ZMod.dft (centeredShortCut d) k‖ * ‖ZMod.stdAddChar (-k) - 1‖ ≤ 2 := by
  have hZero : ∑ x : ZMod N, ZMod.stdAddChar (-(x * k)) = 0 := by
    simp only [mul_comm _ k, ← neg_mul]
    exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar N (neg_ne_zero.mpr hk))
  have hCut : ZMod.dft (centeredShortCut d) k =
      -(∑ x ∈ Icc (-d) d, ZMod.stdAddChar (-( (x : ZMod N) * k))) := by
    rw [ZMod.dft_apply]
    calc
      _ = ∑ x : ZMod N, (ZMod.stdAddChar (-(x * k)) -
          if |x.valMinAbs| ≤ d then ZMod.stdAddChar (-(x * k)) else 0) := by
        refine sum_congr rfl fun x _ => ?_
        by_cases hx : |x.valMinAbs| ≤ d
        · simp [centeredShortCut, hx, not_lt_of_ge hx]
        · simp [centeredShortCut, hx, lt_of_not_ge hx]
      _ = _ := by rw [sum_sub_distrib, hZero, zero_sub, sum_centeredInterval _ hd]
  rw [hCut, norm_neg, centeredInterval_geometric, norm_mul, norm_stdAddChar, one_mul, ← norm_mul,
    geom_sum_mul]
  exact (norm_sub_le _ _).trans_eq (by rw [norm_pow, norm_stdAddChar, one_pow, norm_one]; norm_num)

private theorem stdAddChar_chord_lower (k : ZMod N) :
    4 * |(k.valMinAbs : ℝ)| / (N : ℝ) ≤ ‖ZMod.stdAddChar k - 1‖ := by
  let u : ℝ := k.valMinAbs
  let r : ℝ := Real.pi * u / N
  have hN : 0 < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hPos : u * 2 ≤ (N : ℝ) := by
    dsimp only [u]
    exact_mod_cast (ZMod.valMinAbs_mem_Ioc k).2
  have hNeg : -(N : ℝ) < u * 2 := by
    dsimp only [u]
    exact_mod_cast (ZMod.valMinAbs_mem_Ioc k).1
  have hU : |u| ≤ (N : ℝ) / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hr : |r| ≤ Real.pi / 2 := by
    dsimp [r]
    rw [abs_div, abs_mul, abs_of_pos hN, abs_of_pos Real.pi_pos]
    exact (div_le_iff₀ hN).2 (by
      have h := mul_le_mul_of_nonneg_left hU Real.pi_pos.le
      linarith only [h, (show Real.pi * (↑N / 2) = Real.pi / 2 * ↑N by ring)])
  have hExp : ZMod.stdAddChar k = Complex.exp (Complex.I * ((2 * r : ℝ) : ℂ)) := by
    calc
      _ = ZMod.stdAddChar (k.valMinAbs : ZMod N) := by rw [ZMod.coe_valMinAbs]
      _ = _ := by
        rw [ZMod.stdAddChar_coe]
        congr 1
        dsimp [r, u]
        push_cast
        ring
  have hSin := Real.mul_abs_le_abs_sin hr
  rw [hExp, Complex.norm_exp_I_mul_ofReal_sub_one, mul_div_cancel_left₀ _ (by norm_num),
    Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  calc
    _ = 2 * (2 / Real.pi * |r|) := by
      dsimp [r, u]
      rw [abs_div, abs_mul, abs_of_pos hN, abs_of_pos Real.pi_pos]
      field_simp [Real.pi_ne_zero]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hSin (by norm_num)

theorem normalizedDFT_centeredShortCut_le {d : ℤ} (hd : 2 * d < (N : ℤ)) (k : ZMod N) :
    ‖normalizedDFT (centeredShortCut d) k‖ ≤ centeredCutEnvelope k := by
  have hN : 0 < (N : ℝ) := by exact_mod_cast NeZero.pos N
  by_cases hk : k = 0
  · subst k
    rw [centeredCutEnvelope, ZMod.valMinAbs_zero, ite_eq_left rfl, normalizedDFT, norm_mul,
      norm_inv, Complex.norm_natCast, ZMod.dft_apply_zero]
    have hSum : ‖∑ x : ZMod N, centeredShortCut d x‖ ≤ N := by
      refine (norm_sum_le _ _).trans ?_
      calc
        _ ≤ ∑ _x : ZMod N, (1 : ℝ) := by
          refine sum_le_sum fun x _ => ?_
          unfold centeredShortCut
          split_ifs <;> simp
        _ = _ := by simp
    exact (mul_le_mul_of_nonneg_left hSum (inv_nonneg.mpr hN.le)).trans_eq
      (inv_mul_cancel₀ hN.ne')
  · have hval : k.valMinAbs ≠ 0 := fun h => hk (ZMod.valMinAbs_inj.mp (by simpa using h))
    have hD : 0 < |(k.valMinAbs : ℝ)| := abs_pos.mpr (by exact_mod_cast hval)
    have hChord := stdAddChar_chord_lower (-k)
    have hAbs : |((-k).valMinAbs : ℝ)| = |(k.valMinAbs : ℝ)| := by
      simp only [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast, ZMod.natAbs_valMinAbs_neg]
    rw [hAbs] at hChord
    have hProd := centeredCut_dft_mul_chord_le hd hk
    have hDft := (le_div_iff₀ (show 0 < 4 * |(k.valMinAbs : ℝ)| / (N : ℝ) by positivity)).2
      ((mul_le_mul_of_nonneg_left hChord (norm_nonneg _)).trans hProd)
    rw [centeredCutEnvelope, ite_eq_right hval, normalizedDFT, norm_mul, norm_inv, Complex.norm_natCast]
    refine (mul_le_mul_of_nonneg_left hDft (inv_nonneg.mpr hN.le)).trans_eq ?_
    field_simp [hD.ne', hN.ne']
    ring

private theorem sum_symmetric_integer_interval (M : ℕ) (f : ℤ → ℝ) :
    (∑ i ∈ Icc (-(M : ℤ)) (M : ℤ), f i) =
      f 0 + ∑ j ∈ Icc 1 M, (f (j : ℤ) + f (-(j : ℤ))) := by
  let P : Finset ℤ := Icc 1 (M : ℤ)
  let Q := P.map (Equiv.neg ℤ).toEmbedding
  have memQ (i : ℤ) : i ∈ Q ↔ -i ∈ P := by
    change i ∈ P.map (Equiv.neg ℤ).toEmbedding ↔ _
    rw [mem_map]
    constructor
    · rintro ⟨j, hj, heq⟩
      change -j = i at heq
      rwa [show -i = j by omega]
    · exact fun hi => ⟨-i, hi, neg_neg i⟩
  have hSplit : Icc (-(M : ℤ)) (M : ℤ) = insert 0 (P ∪ Q) := by
    ext i
    simp only [mem_insert, mem_union, memQ, P, mem_Icc]
    have hM : (0 : ℤ) ≤ M := by positivity
    omega
  have hZero : (0 : ℤ) ∉ P ∪ Q := by
    simp [memQ, P]
  have hDisjoint : Disjoint P Q := disjoint_left.mpr fun i hi hj => by
    have hi' := (mem_Icc.mp hi).1
    have hj' := (mem_Icc.mp ((memQ i).mp hj)).1
    omega
  have hCast :
      (∑ j ∈ Icc 1 M, (f (j : ℤ) + f (-(j : ℤ)))) = ∑ i ∈ P, (f i + f (-i)) := by
    refine sum_bij (fun j _ => (j : ℤ)) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro j hj
      obtain ⟨hl, hr⟩ := mem_Icc.mp hj
      exact mem_Icc.mpr ⟨by exact_mod_cast hl, by exact_mod_cast hr⟩
    · exact fun _ _ _ _ h => Int.ofNat_inj.mp h
    · intro i hi
      obtain ⟨hl, hr⟩ := mem_Icc.mp hi
      exact ⟨i.toNat, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  rw [hSplit, sum_insert hZero, sum_union hDisjoint, hCast, sum_add_distrib]
  simp only [Q, sum_map, Equiv.toEmbedding_apply, Equiv.neg_apply]

/-- The common envelope has logarithmic mass. The modulus used by the short-factor
labels is odd, so every centered integer up to its half-range occurs exactly once. -/
theorem centeredCutEnvelope_sum_le (hOdd : N % 2 = 1) (hN : 3 ≤ N) :
    ∑ k : ZMod N, centeredCutEnvelope k ≤ 2 + Real.log N := by
  let M := N / 2
  let f : ℤ → ℝ := fun j => if j = 0 then 1 else 1 / (2 * |(j : ℝ)|)
  have hMN : 2 * (M : ℤ) < (N : ℤ) := by dsimp [M]; omega
  have hFull (x : ZMod N) : |x.valMinAbs| ≤ (M : ℤ) := by
    have h : (x.valMinAbs.natAbs : ℤ) ≤ (M : ℤ) := by
      exact_mod_cast ZMod.natAbs_valMinAbs_le x
    simpa only [Int.natCast_natAbs] using h
  have hExpand : (∑ k : ZMod N, centeredCutEnvelope k) = ∑ j ∈ Icc (-(M : ℤ)) (M : ℤ), f j := by
    calc
      _ = ∑ j ∈ Icc (-(M : ℤ)) (M : ℤ), centeredCutEnvelope (j : ZMod N) := by
        simpa only [hFull, ite_true] using sum_centeredInterval centeredCutEnvelope hMN
      _ = _ := by
        refine sum_congr rfl fun j hj => ?_
        obtain ⟨hl, hr⟩ := mem_Icc.mp hj
        have hv : (j : ZMod N).valMinAbs = j := (ZMod.valMinAbs_spec _ _).2
          ⟨rfl, ⟨by omega, by omega⟩⟩
        rw [centeredCutEnvelope, hv]
  have hPair (j : ℕ) (hj : j ∈ Icc 1 M) :
      f (j : ℤ) + f (-(j : ℤ)) = (j : ℝ)⁻¹ := by
    have hj' := (mem_Icc.mp hj).1
    have hj0 : (j : ℤ) ≠ 0 := by omega
    have hjR : (0 : ℝ) < j := by exact_mod_cast hj'
    simp only [f, hj0, neg_eq_zero, ite_false, Int.cast_neg, Int.cast_natCast, abs_neg,
      abs_of_nonneg hjR.le]
    field_simp
    ring
  have hM : 0 < M := by dsimp [M]; omega
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hML : Real.log M ≤ Real.log N := Real.log_le_log hM'
    (by exact_mod_cast (Nat.div_le_self N 2))
  have hH : (∑ j ∈ Icc 1 M, (j : ℝ)⁻¹) ≤ 1 + Real.log M := by
    simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using
      harmonic_le_one_add_log M
  rw [hExpand, sum_symmetric_integer_interval, show f 0 = 1 by simp [f],
    sum_congr rfl hPair]
  linarith only [hH, hML]

open scoped Classical in
/-- A sharp ratio cutoff factors exactly into fixed phases on the two coordinates.
The coefficient envelope is independent of the real threshold. -/
theorem shortLogLabel_fourierCut (B : ℕ) (hB : 0 < B) (s : ℝ)
    (hN : 2 * shortLogLabel B B < (N : ℤ)) :
    ∃ c : ZMod N → ℂ, (∀ k, ‖c k‖ ≤ centeredCutEnvelope k) ∧
      ∀ a b : ℕ, 1 ≤ a → a ≤ B → 1 ≤ b → b ≤ B →
        (if Real.exp s * min (a : ℝ) b < max (a : ℝ) b then (1 : ℂ) else 0) =
          ∑ k : ZMod N, c k * ZMod.stdAddChar (k * (shortLogLabel B a : ZMod N)) *
            ZMod.stdAddChar (-(k * (shortLogLabel B b : ZMod N))) := by
  obtain ⟨d, _, hd, hcut⟩ := shortLogLabel_realCut B hB s
  refine ⟨normalizedDFT (centeredShortCut d), normalizedDFT_centeredShortCut_le (by omega), ?_⟩
  intro a b ha haB hb hbB
  have ha' := shortLogLabel_bounds ha haB
  have hb' := shortLogLabel_bounds hb hbB
  let z := shortLogLabel B a - shortLogLabel B b
  have hz : (z : ZMod N).valMinAbs = z := (ZMod.valMinAbs_spec _ _).2
    ⟨rfl, ⟨by dsimp [z]; omega, by dsimp [z]; omega⟩⟩
  have hCondition : (Real.exp s * min (a : ℝ) b < max (a : ℝ) b) ↔ d < |z| := by
    simpa only [Nat.cast_min, Nat.cast_max, z] using (hcut a b ha haB hb hbB).symm
  rw [← normalizedDFT_sub, ← Int.cast_sub]
  change _ = centeredShortCut d (z : ZMod N)
  simp only [hCondition, centeredShortCut, hz]

/-- A logarithmic common envelope at the uniform short-label modulus. -/
theorem shortRatioEnvelope_sum_le (B : ℕ) (hB : 0 < B) :
    ∑ k : ZMod (shortRatioModulus B), centeredCutEnvelope k ≤ 2 + Real.log 37 + 3 * Real.log B := by
  have hMod := shortRatioModulus_properties hB
  exact (centeredCutEnvelope_sum_le hMod.2.1 hMod.2.2).trans (by
    linarith only [shortRatioModulus_log_le hB])

end

end B22SeparatedMeanSquareProof

end

section

namespace B22SeparatedMeanSquareProof.Frozen

open Finset MeasureTheory

noncomputable section

def B11 : Prop :=
  let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I); let S := fun (n : ℕ) (u : ℕ → ℝ) (t : ℝ) => Finset.sum (Finset.range (n+1)) (fun k => (u k:ℂ)*E ((k:ℝ)*t)); let Q := fun n : ℕ => (Nat.log 2 (n+2))^2; let Q₁ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊; let H := fun n : ℕ => 256 * Q₁ n * Q n; let wideArcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q₁ n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (H n:ℝ)/((q:ℝ)*(n:ℝ))}; let Λ := ArithmeticFunction.vonMangoldt; let μ := fun d : ℕ => ((ArithmeticFunction.moebius d : ℤ) : ℝ); let U := fun n : ℕ => ⌊(n:ℝ)^(1/16:ℝ)⌋₊; let B₁ := fun n : ℕ => ⌊(n:ℝ)^(1/4:ℝ)⌋₊; let τ₁ := fun (n m : ℕ) => ∑ a ∈ (Nat.divisors m).filter (fun a => U n < a ∧ a ≤ B₁ n ∧ U n < m / a), (∑ d ∈ (Nat.divisors a).filter (fun d => U n < d), μ d) * Λ (m / a); let Jdeep := fun (n : ℕ) (u v : ℕ → ℝ) => intervalIntegral (fun t => (wideArcs n)ᶜ.indicator (fun x => S n u x * S n v x * E (-(n:ℝ)*x)) t) (0:ℝ) 1 MeasureTheory.volume; ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n → ‖Jdeep n (τ₁ n) (τ₁ n)‖ ≤ e * (n : ℝ)

def B12 : Prop :=
  let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I); let S := fun (n : ℕ) (u : ℕ → ℝ) (t : ℝ) => Finset.sum (Finset.range (n+1)) (fun k => (u k:ℂ)*E ((k:ℝ)*t)); let Q := fun n : ℕ => (Nat.log 2 (n+2))^2; let Q₁ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊; let H := fun n : ℕ => 256 * Q₁ n * Q n; let wideArcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q₁ n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (H n:ℝ)/((q:ℝ)*(n:ℝ))}; let Λ := ArithmeticFunction.vonMangoldt; let μ := fun d : ℕ => ((ArithmeticFunction.moebius d : ℤ) : ℝ); let U := fun n : ℕ => ⌊(n:ℝ)^(1/16:ℝ)⌋₊; let B₁ := fun n : ℕ => ⌊(n:ℝ)^(1/4:ℝ)⌋₊; let B₂ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊; let τ₁ := fun (n m : ℕ) => ∑ a ∈ (Nat.divisors m).filter (fun a => U n < a ∧ a ≤ B₁ n ∧ U n < m / a), (∑ d ∈ (Nat.divisors a).filter (fun d => U n < d), μ d) * Λ (m / a); let τ₂ := fun (n m : ℕ) => ∑ a ∈ (Nat.divisors m).filter (fun a => B₁ n < a ∧ a ≤ B₂ n ∧ U n < m / a), (∑ d ∈ (Nat.divisors a).filter (fun d => U n < d), μ d) * Λ (m / a); let Jdeep := fun (n : ℕ) (u v : ℕ → ℝ) => intervalIntegral (fun t => (wideArcs n)ᶜ.indicator (fun x => S n u x * S n v x * E (-(n:ℝ)*x)) t) (0:ℝ) 1 MeasureTheory.volume; ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n → ‖Jdeep n (τ₁ n) (τ₂ n)‖ ≤ e * (n : ℝ)

def B13 : Prop :=
  let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I); let S := fun (n : ℕ) (u : ℕ → ℝ) (t : ℝ) => Finset.sum (Finset.range (n+1)) (fun k => (u k:ℂ)*E ((k:ℝ)*t)); let Q := fun n : ℕ => (Nat.log 2 (n+2))^2; let Q₁ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊; let H := fun n : ℕ => 256 * Q₁ n * Q n; let wideArcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q₁ n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (H n:ℝ)/((q:ℝ)*(n:ℝ))}; let Λ := ArithmeticFunction.vonMangoldt; let μ := fun d : ℕ => ((ArithmeticFunction.moebius d : ℤ) : ℝ); let U := fun n : ℕ => ⌊(n:ℝ)^(1/16:ℝ)⌋₊; let B₁ := fun n : ℕ => ⌊(n:ℝ)^(1/4:ℝ)⌋₊; let B₂ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊; let B₃ := fun n : ℕ => ⌊(n:ℝ)^(2/3:ℝ)⌋₊; let τ₁ := fun (n m : ℕ) => ∑ a ∈ (Nat.divisors m).filter (fun a => U n < a ∧ a ≤ B₁ n ∧ U n < m / a), (∑ d ∈ (Nat.divisors a).filter (fun d => U n < d), μ d) * Λ (m / a); let τ₃ := fun (n m : ℕ) => ∑ a ∈ (Nat.divisors m).filter (fun a => B₂ n < a ∧ a ≤ B₃ n ∧ U n < m / a), (∑ d ∈ (Nat.divisors a).filter (fun d => U n < d), μ d) * Λ (m / a); let Jdeep := fun (n : ℕ) (u v : ℕ → ℝ) => intervalIntegral (fun t => (wideArcs n)ᶜ.indicator (fun x => S n u x * S n v x * E (-(n:ℝ)*x)) t) (0:ℝ) 1 MeasureTheory.volume; ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n → ‖Jdeep n (τ₁ n) (τ₃ n)‖ ≤ e * (n : ℝ)

def B22 : Prop :=
  let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I); let S := fun (n : ℕ) (u : ℕ → ℝ) (t : ℝ) => Finset.sum (Finset.range (n+1)) (fun k => (u k:ℂ)*E ((k:ℝ)*t)); let Q := fun n : ℕ => (Nat.log 2 (n+2))^2; let Q₁ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊; let H := fun n : ℕ => 256 * Q₁ n * Q n; let wideArcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q₁ n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (H n:ℝ)/((q:ℝ)*(n:ℝ))}; let Λ := ArithmeticFunction.vonMangoldt; let μ := fun d : ℕ => ((ArithmeticFunction.moebius d : ℤ) : ℝ); let U := fun n : ℕ => ⌊(n:ℝ)^(1/16:ℝ)⌋₊; let B₁ := fun n : ℕ => ⌊(n:ℝ)^(1/4:ℝ)⌋₊; let B₂ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊; let τ₂ := fun (n m : ℕ) => ∑ a ∈ (Nat.divisors m).filter (fun a => B₁ n < a ∧ a ≤ B₂ n ∧ U n < m / a), (∑ d ∈ (Nat.divisors a).filter (fun d => U n < d), μ d) * Λ (m / a); let Jdeep := fun (n : ℕ) (u v : ℕ → ℝ) => intervalIntegral (fun t => (wideArcs n)ᶜ.indicator (fun x => S n u x * S n v x * E (-(n:ℝ)*x)) t) (0:ℝ) 1 MeasureTheory.volume; ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n → ‖Jdeep n (τ₂ n) (τ₂ n)‖ ≤ e * (n : ℝ)

def B23 : Prop :=
  let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I); let S := fun (n : ℕ) (u : ℕ → ℝ) (t : ℝ) => Finset.sum (Finset.range (n+1)) (fun k => (u k:ℂ)*E ((k:ℝ)*t)); let Q := fun n : ℕ => (Nat.log 2 (n+2))^2; let Q₁ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊; let H := fun n : ℕ => 256 * Q₁ n * Q n; let wideArcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q₁ n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (H n:ℝ)/((q:ℝ)*(n:ℝ))}; let Λ := ArithmeticFunction.vonMangoldt; let μ := fun d : ℕ => ((ArithmeticFunction.moebius d : ℤ) : ℝ); let U := fun n : ℕ => ⌊(n:ℝ)^(1/16:ℝ)⌋₊; let B₁ := fun n : ℕ => ⌊(n:ℝ)^(1/4:ℝ)⌋₊; let B₂ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊; let B₃ := fun n : ℕ => ⌊(n:ℝ)^(2/3:ℝ)⌋₊; let τ₂ := fun (n m : ℕ) => ∑ a ∈ (Nat.divisors m).filter (fun a => B₁ n < a ∧ a ≤ B₂ n ∧ U n < m / a), (∑ d ∈ (Nat.divisors a).filter (fun d => U n < d), μ d) * Λ (m / a); let τ₃ := fun (n m : ℕ) => ∑ a ∈ (Nat.divisors m).filter (fun a => B₂ n < a ∧ a ≤ B₃ n ∧ U n < m / a), (∑ d ∈ (Nat.divisors a).filter (fun d => U n < d), μ d) * Λ (m / a); let Jdeep := fun (n : ℕ) (u v : ℕ → ℝ) => intervalIntegral (fun t => (wideArcs n)ᶜ.indicator (fun x => S n u x * S n v x * E (-(n:ℝ)*x)) t) (0:ℝ) 1 MeasureTheory.volume; ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n → ‖Jdeep n (τ₂ n) (τ₃ n)‖ ≤ e * (n : ℝ)

def B33 : Prop :=
  let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I); let S := fun (n : ℕ) (u : ℕ → ℝ) (t : ℝ) => Finset.sum (Finset.range (n+1)) (fun k => (u k:ℂ)*E ((k:ℝ)*t)); let Q := fun n : ℕ => (Nat.log 2 (n+2))^2; let Q₁ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊; let H := fun n : ℕ => 256 * Q₁ n * Q n; let wideArcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q₁ n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (H n:ℝ)/((q:ℝ)*(n:ℝ))}; let Λ := ArithmeticFunction.vonMangoldt; let μ := fun d : ℕ => ((ArithmeticFunction.moebius d : ℤ) : ℝ); let U := fun n : ℕ => ⌊(n:ℝ)^(1/16:ℝ)⌋₊; let B₂ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊; let B₃ := fun n : ℕ => ⌊(n:ℝ)^(2/3:ℝ)⌋₊; let τ₃ := fun (n m : ℕ) => ∑ a ∈ (Nat.divisors m).filter (fun a => B₂ n < a ∧ a ≤ B₃ n ∧ U n < m / a), (∑ d ∈ (Nat.divisors a).filter (fun d => U n < d), μ d) * Λ (m / a); let Jdeep := fun (n : ℕ) (u v : ℕ → ℝ) => intervalIntegral (fun t => (wideArcs n)ᶜ.indicator (fun x => S n u x * S n v x * E (-(n:ℝ)*x)) t) (0:ℝ) 1 MeasureTheory.volume; ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n → -(e * (n : ℝ)) ≤ (Jdeep n (τ₃ n) (τ₃ n)).re

end

end B22SeparatedMeanSquareProof.Frozen

end

section

open Finset MeasureTheory
open scoped Classical ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace B22SeparatedMeanSquareProof

noncomputable section

/-! B11 partitions the original deep kernel by the long-cofactor gap. -/

def closeLong (n : ℕ) (r t : Atom) : Prop :=
  Int.natAbs ((r.long : ℤ) - t.long) ≤ ⌊(n : ℝ) ^ (23 / 32 : ℝ)⌋₊

def B11Near : Prop := Saving (deepPart .first .first closeLong)
def B11Far : Prop := Saving (deepPart .first .first (fun n r t => ¬ closeLong n r t))

theorem b11_recovery (hNear : B11Near) (hFar : B11Far) : Frozen.B11 :=
  Savings_to_cell .first .first closeLong hNear hFar

/-! B12 uses a second exact Vaughan split on the long weights. -/

def truncate (f : ArithmeticFunction ℝ) (D : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun m => if m ≤ D then f m else 0, by simp⟩

def vaughanMain (D : ℕ) : ArithmeticFunction ℝ :=
  (truncate (μ : ArithmeticFunction ℝ) D) * ArithmeticFunction.log -
  ((truncate (μ : ArithmeticFunction ℝ) D) * truncate ArithmeticFunction.vonMangoldt D) *
    (ζ : ArithmeticFunction ℝ) + truncate ArithmeticFunction.vonMangoldt D

def vaughanRest (D : ℕ) : ArithmeticFunction ℝ :=
  (((μ : ArithmeticFunction ℝ) - truncate (μ : ArithmeticFunction ℝ) D) *
    (ArithmeticFunction.vonMangoldt - truncate ArithmeticFunction.vonMangoldt D)) *
    (ζ : ArithmeticFunction ℝ)

theorem secondary_vaughan (D : ℕ) :
    vaughanMain D + vaughanRest D = ArithmeticFunction.vonMangoldt := by
  let M := (μ : ArithmeticFunction ℝ)
  let u := truncate M D
  let v := truncate ArithmeticFunction.vonMangoldt D
  let Z := (ζ : ArithmeticFunction ℝ)
  change u * ArithmeticFunction.log - (u * v) * Z + v +
    ((M - u) * (ArithmeticFunction.vonMangoldt - v)) * Z = ArithmeticFunction.vonMangoldt
  rw [← ArithmeticFunction.vonMangoldt_mul_zeta]
  change u * (ArithmeticFunction.vonMangoldt * Z) - (u * v) * Z + v +
    ((M - u) * (ArithmeticFunction.vonMangoldt - v)) * Z = ArithmeticFunction.vonMangoldt
  have inv : M * Z = 1 := ArithmeticFunction.coe_moebius_mul_coe_zeta
  calc
    _ = (M * Z) * ArithmeticFunction.vonMangoldt + (1 - M * Z) * v := by ring
    _ = _ := by rw [inv]; simp

theorem coefficient_add (n : ℕ) (band : Band) (u v : ℕ → ℝ) :
    upperCoefficient n band (fun k => u k + v k) =
      fun m => upperCoefficient n band u m + upperCoefficient n band v m := by
  funext m
  simp only [upperCoefficient, mul_add, sum_add_distrib]

theorem pair_add_left (s : Set ℝ) (hs : MeasurableSet s) (n : ℕ) (u v w : ℕ → ℝ) :
    pairIntegral s n (fun m => u m + v m) w =
      pairIntegral s n u w + pairIntegral s n v w := by
  simp only [pairIntegral_eq s hs, Complex.ofReal_add, add_mul, sum_add_distrib]

theorem pair_add_right (s : Set ℝ) (hs : MeasurableSet s) (n : ℕ) (u v w : ℕ → ℝ) :
    pairIntegral s n u (fun m => v m + w m) =
      pairIntegral s n u v + pairIntegral s n u w := by
  simp only [pairIntegral_eq s hs, Complex.ofReal_add, mul_add, add_mul, sum_add_distrib]

def b12Main (n : ℕ) : ℕ → ℝ := vaughanMain (cutoff n)
def b12Rest (n : ℕ) : ℕ → ℝ := vaughanRest (cutoff n)

theorem b12_vaughan_weights (n : ℕ) (band : Band) :
    upperCoefficient n band lambda = fun m =>
      upperCoefficient n band (b12Main n) m + upperCoefficient n band (b12Rest n) m := by
  have heq : lambda = fun k => b12Main n k + b12Rest n k := by
    funext k
    exact DFunLike.congr_fun (secondary_vaughan (cutoff n)).symm k
  rw [← coefficient_add, ← heq]

def b12Mixed (n : ℕ) : ℂ :=
  pairIntegral (wideArcs n)ᶜ n
      (upperCoefficient n .first (b12Main n)) (upperCoefficient n .second lambda) +
    pairIntegral (wideArcs n)ᶜ n
      (upperCoefficient n .first (b12Rest n)) (upperCoefficient n .second (b12Main n))

def b12Bilateral (n : ℕ) : ℂ :=
  pairIntegral (wideArcs n)ᶜ n
    (upperCoefficient n .first (b12Rest n)) (upperCoefficient n .second (b12Rest n))

theorem b12_partition (n : ℕ) : b12Mixed n + b12Bilateral n = cell .first .second n := by
  unfold cell b12Mixed b12Bilateral
  rw [b12_vaughan_weights n .first, pair_add_left _ (wideArcs_measurable n).compl, add_assoc]
  congr 1
  rw [b12_vaughan_weights n .second, pair_add_right _ (wideArcs_measurable n).compl]

def B12Mixed : Prop := Saving b12Mixed
def B12Bilateral : Prop := Saving b12Bilateral

theorem b12_recovery (hMixed : B12Mixed) (hBilateral : B12Bilateral) : Frozen.B12 :=
  Saving.add hMixed hBilateral (fun n _ => b12_partition n)

/-! B22 uses one scale boundary and complementary subsets of the same finite sum. -/

def balancedShorts (n : ℕ) (r t : Atom) : Prop :=
  (max r.short t.short : ℝ) ≤
    Real.exp ((1 + Real.log n) ^ (3 / 50 : ℝ)) * (min r.short t.short : ℝ)

def B22Balanced : Prop := Saving (deepPart .second .second balancedShorts)
def B22Separated : Prop :=
  Saving (deepPart .second .second (fun n r t => ¬ balancedShorts n r t))

theorem b22_recovery (hBalanced : B22Balanced) (hSeparated : B22Separated) : Frozen.B22 :=
  Savings_to_cell .second .second balancedShorts hBalanced hSeparated

/-! B23 retains exactly the verified short-step cutoff. -/

def verifiedStepCap (n : ℕ) : ℕ := cutoff n * ⌊(n : ℝ) ^ (111 / 256 : ℝ)⌋₊

def b23Short (n m : ℕ) : ℝ :=
  ∑ a ∈ m.divisors.filter (fun a => edgeTwo n < a ∧ cutoff n < m / a),
    ∑ d ∈ a.divisors.filter
        (fun d => d ≤ cutoff n ∧ d * (m / a) ≤ verifiedStepCap n ∧ a ≤ edgeThree n),
      -mu d * lambda (m / a)

def b23Long (n m : ℕ) : ℝ :=
  ∑ a ∈ m.divisors.filter (fun a => edgeTwo n < a ∧ cutoff n < m / a),
    ∑ d ∈ a.divisors.filter
        (fun d => d ≤ cutoff n ∧ verifiedStepCap n < d * (m / a) ∧ a ≤ edgeThree n),
      -mu d * lambda (m / a)

theorem step_coefficient_eq (n : ℕ) (hn : 1 ≤ n) :
    upperCoefficient n .third lambda = fun m => b23Short n m + b23Long n m := by
  funext m
  unfold upperCoefficient b23Short b23Long shortDivisors lower upper
  rw [← sum_add_distrib]
  rw [Finset.sum_filter]
  simp only [Finset.sum_filter]
  refine sum_congr rfl fun a _ => ?_
  by_cases hlow : edgeTwo n < a <;> by_cases hhi : a ≤ edgeThree n <;>
    by_cases hp : cutoff n < m / a
  all_goals try simp [hlow, hhi, hp]
  have ha : 1 < a := (one_le_lower n hn .third).trans_lt hlow
  have hw := mobiusWeight_eq n ha
  rw [Finset.sum_filter] at hw
  rw [← hw]
  unfold mobiusWeight
  simp only [Finset.sum_filter, Finset.sum_mul]
  rw [← Finset.sum_add_distrib]
  refine sum_congr rfl fun d _ => ?_
  by_cases hd : d ≤ cutoff n <;> by_cases hstep : d * (m / a) ≤ verifiedStepCap n
  all_goals simp [hhi, hd, hstep, lt_of_not_ge, ite_mul]

def B23Short : Prop :=
  Saving (fun n => pairIntegral (wideArcs n)ᶜ n (upperCoefficient n .second lambda) (b23Short n))

def B23Long : Prop :=
  Saving (fun n => pairIntegral (wideArcs n)ᶜ n (upperCoefficient n .second lambda) (b23Long n))

theorem b23_recovery_of_short (hShort : B23Short) (hLong : B23Long) : Frozen.B23 := by
  change Saving (cell .second .third)
  apply Saving.add hShort hLong
  intro n hn
  unfold cell
  rw [step_coefficient_eq n hn, pair_add_right _ (wideArcs_measurable n).compl]

/-! B33 keeps the original one-sided target on both complementary parts. -/

def smallMarkers (n : ℕ) (r t : Atom) : Prop :=
  min r.long t.long ≤ ⌊(n : ℝ) ^ (7 / 16 : ℝ)⌋₊ ∨
  max r.long t.long ≤ ⌊(n : ℝ) ^ (59 / 128 : ℝ)⌋₊

def B33Small : Prop := LowerSaving (deepPart .third .third smallMarkers)
def B33Rest : Prop :=
  LowerSaving (deepPart .third .third (fun n r t => ¬ smallMarkers n r t))

theorem b33_recovery (hSmall : B33Small) (hRest : B33Rest) : Frozen.B33 :=
  lowerSavings_to_cell .third .third smallMarkers hSmall hRest

end

end B22SeparatedMeanSquareProof

end

section

open Finset
open scoped Classical

namespace B22SeparatedMeanSquareProof

noncomputable section

/-- The auxiliary cutoff depends on the actual short factor. -/
def b22SecondaryCutoff (n a : ℕ) : ℕ := Nat.sqrt (verifiedStepCap n / a)

def b22VaughanMain (n a k : ℕ) : ℝ := vaughanMain (b22SecondaryCutoff n a) k

def b22VaughanRest (n a k : ℕ) : ℝ := vaughanRest (b22SecondaryCutoff n a) k

/-- The two factors retained by the secondary remainder cross the original step cap. -/
theorem b22Secondary_step_gt {n a d r : ℕ} (ha : 0 < a)
    (hd : b22SecondaryCutoff n a < d) (hr : b22SecondaryCutoff n a < r) :
    verifiedStepCap n < a * d * r := by
  have hs : verifiedStepCap n / a < (b22SecondaryCutoff n a + 1) *
      (b22SecondaryCutoff n a + 1) :=
    Nat.sqrt_lt.mp (Nat.lt_succ_self (b22SecondaryCutoff n a))
  have h := (Nat.div_lt_iff_lt_mul ha).mp (hs.trans_le (Nat.mul_le_mul hd hr))
  simpa only [mul_assoc, mul_left_comm, mul_comm] using h

/-- The remaining free multiplier is restricted by the step cap. -/
theorem b22Secondary_free_le {n a d r h : ℕ} (ha : 0 < a)
    (hd : b22SecondaryCutoff n a < d) (hr : b22SecondaryCutoff n a < r)
    (hProduct : a * d * r * h ≤ n) : h ≤ n / (verifiedStepCap n + 1) := by
  apply (Nat.le_div_iff_mul_le (Nat.succ_pos _)).2
  refine (Nat.mul_le_mul_left h (Nat.succ_le_of_lt (b22Secondary_step_gt ha hd hr))).trans ?_
  simpa only [mul_comm h] using hProduct

/-- Evaluate replacement long weights on the original atoms and sharp scale condition. -/
def b22SeparatedWeighted (n : ℕ) (u v : ℕ → ℕ → ℝ) : ℂ :=
  ∑ r ∈ atoms n .second, ∑ t ∈ atoms n .second,
    if ¬ balancedShorts n r t then
      (r.weight (u r.short) : ℂ) * (t.weight (v t.short) : ℂ) *
        kernel (wideArcs n)ᶜ ((r.physical : ℤ) + t.physical - n)
    else 0

def b22SeparatedMixedValue (n : ℕ) : ℂ :=
  b22SeparatedWeighted n (b22VaughanMain n) (fun _ => lambda) +
    b22SeparatedWeighted n (fun _ => lambda) (b22VaughanMain n) -
    b22SeparatedWeighted n (b22VaughanMain n) (b22VaughanMain n)

def b22SeparatedBilateralValue (n : ℕ) : ℂ :=
  b22SeparatedWeighted n (b22VaughanRest n) (b22VaughanRest n)

private theorem b22Vaughan_at (n a k : ℕ) :
    b22VaughanMain n a k + b22VaughanRest n a k = lambda k :=
  DFunLike.congr_fun (secondary_vaughan (b22SecondaryCutoff n a)) k

/-- Exact partition at each target, with the original wide-arc complement, both
original short weights, and the strict ratio test. -/
theorem b22Separated_vaughan_partition (n : ℕ) :
    b22SeparatedMixedValue n + b22SeparatedBilateralValue n =
      deepPart .second .second (fun n r t => ¬ balancedShorts n r t) n := by
  change _ = b22SeparatedWeighted n (fun _ => lambda) (fun _ => lambda)
  unfold b22SeparatedMixedValue b22SeparatedBilateralValue b22SeparatedWeighted
  simp only [← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun r _ => sum_congr rfl fun t _ => ?_
  by_cases h : ¬ balancedShorts n r t
  · simp only [ite_eq_left h, Atom.weight, ← b22Vaughan_at n r.short r.long,
      ← b22Vaughan_at n t.short t.long]
    push_cast
    ring
  · simp [h]

/-- An analytic input for the terms with at least one Vaughan main weight. -/
def B22SeparatedMixed : Prop := Saving b22SeparatedMixedValue

/-- The fixed-target correlation of the two secondary Vaughan remainders. -/
def B22SeparatedBilateral : Prop := Saving b22SeparatedBilateralValue

theorem b22Separated_recovery (hMixed : B22SeparatedMixed)
    (hBilateral : B22SeparatedBilateral) : B22Separated :=
  hMixed.add hBilateral (fun n _ => b22Separated_vaughan_partition n)

end

end B22SeparatedMeanSquareProof

end

section

open Finset MeasureTheory Set

namespace B22SeparatedMeanSquareProof

/-- A uniform finite cover transfers targetwise coefficients to the second moments
of a common collection of coefficients. Each target may choose different terms. -/
theorem varyingTargetEnergy_le {ι κ : Type*}
    (T : Finset ι) (boxes : Finset κ) (use : ι → Finset κ) (limit : ℕ)
    (F : ι → ℂ) (coeff : κ → ι → ℂ) (w : ι → κ → ℂ) (mass : κ → ℝ)
    (hSub : ∀ n ∈ T, use n ⊆ boxes)
    (hSize : ∀ n ∈ T, (use n).card ≤ limit)
    (hWeight : ∀ n ∈ T, ∀ k ∈ use n, ‖w n k‖ ≤ 1)
    (hF : ∀ n ∈ T, F n = ∑ k ∈ use n, w n k * coeff k n)
    (hMass : ∀ k ∈ boxes, ∑ n ∈ T, ‖coeff k n‖ ^ 2 ≤ mass k) :
    ∑ n ∈ T, ‖F n‖ ^ 2 ≤ (limit : ℝ) * ∑ k ∈ boxes, mass k := by
  calc
    _ ≤ ∑ n ∈ T, (limit : ℝ) * ∑ k ∈ boxes, ‖coeff k n‖ ^ 2 := by
      refine sum_le_sum fun n hn => ?_
      have hNorm : ‖F n‖ ≤ ∑ k ∈ use n, ‖coeff k n‖ := by
        rw [hF n hn]
        refine (norm_sum_le _ _).trans (sum_le_sum fun k hk => ?_)
        rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (hWeight n hn k hk)
      have hCauchy := sum_mul_sq_le_sq_mul_sq (use n) (fun _ => (1 : ℝ)) (fun k => ‖coeff k n‖)
      have hSize' : ((use n).card : ℝ) ≤ limit := by exact_mod_cast hSize n hn
      calc
        _ ≤ (∑ k ∈ use n, ‖coeff k n‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hNorm 2
        _ ≤ ((use n).card : ℝ) * ∑ k ∈ use n, ‖coeff k n‖ ^ 2 := by simpa using hCauchy
        _ ≤ _ := mul_le_mul hSize'
          (sum_le_sum_of_subset_of_nonneg (hSub n hn) (fun k _ _ => sq_nonneg ‖coeff k n‖))
          (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
    _ = (limit : ℝ) * ∑ k ∈ boxes, ∑ n ∈ T, ‖coeff k n‖ ^ 2 := by
      rw [← mul_sum, sum_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_le_sum hMass) (Nat.cast_nonneg _)

/-- Bessel's inequality after a target-dependent choice from a fixed family of functions. -/
theorem varyingFourierTargetEnergy_le {κ : Type*}
    (T : Finset ℤ) (boxes : Finset κ) (use : ℤ → Finset κ) (limit : ℕ)
    (F : ℤ → ℂ) (g : κ → ℝ → ℂ) (w : ℤ → κ → ℂ)
    (hSub : ∀ n ∈ T, use n ⊆ boxes)
    (hSize : ∀ n ∈ T, (use n).card ≤ limit)
    (hWeight : ∀ n ∈ T, ∀ k ∈ use n, ‖w n k‖ ≤ 1)
    (hF : ∀ n ∈ T, F n =
      ∑ k ∈ use n, w n k * fourierCoeffOn (show (0 : ℝ) < 1 by norm_num) (g k) n)
    (hL2 : ∀ k ∈ boxes, MemLp (g k) 2 (volume.restrict (Set.Ioc (0 : ℝ) 1))) :
    ∑ n ∈ T, ‖F n‖ ^ 2 ≤
      (limit : ℝ) * ∑ k ∈ boxes, ∫ t in (0 : ℝ)..1, ‖g k t‖ ^ 2 := by
  refine varyingTargetEnergy_le T boxes use limit F
    (fun k => fourierCoeffOn (show (0 : ℝ) < 1 by norm_num) (g k)) w
    (fun k => ∫ t in (0 : ℝ)..1, ‖g k t‖ ^ 2) hSub hSize hWeight hF ?_
  intro k hk
  have hParseval := hasSum_sq_fourierCoeffOn (show (0 : ℝ) < 1 by norm_num) (hL2 k hk)
  exact (hParseval.summable.sum_le_tsum T (fun i _ => sq_nonneg _)).trans_eq
    (by simpa using hParseval.tsum_eq)

/-- A common absolute envelope allows the Fourier coefficients of the cutoff to
vary with the target, at the cost of the square of the envelope's mass. -/
theorem varyingWeightedTargetEnergy_le {ι κ : Type*}
    (T : Finset ι) (frequencies : Finset κ) (F : ι → ℂ)
    (coeff w : ι → κ → ℂ) (envelope : κ → ℝ) (budget : ℝ)
    (hWeight : ∀ n ∈ T, ∀ k ∈ frequencies, ‖w n k‖ ≤ envelope k)
    (hEnvelope : ∀ k ∈ frequencies, 0 ≤ envelope k)
    (hF : ∀ n ∈ T, F n = ∑ k ∈ frequencies, w n k * coeff n k)
    (hBudget : ∀ k ∈ frequencies, ∑ n ∈ T, ‖coeff n k‖ ^ 2 ≤ budget) :
    ∑ n ∈ T, ‖F n‖ ^ 2 ≤ (∑ k ∈ frequencies, envelope k) ^ 2 * budget := by
  let W := ∑ k ∈ frequencies, envelope k
  have hW : 0 ≤ W := sum_nonneg hEnvelope
  have hLocal (n : ι) (hn : n ∈ T) :
      ‖F n‖ ^ 2 ≤ W * ∑ k ∈ frequencies, envelope k * ‖coeff n k‖ ^ 2 := by
    have hNorm : ‖F n‖ ≤ ∑ k ∈ frequencies, envelope k * ‖coeff n k‖ := by
      rw [hF n hn]
      refine (norm_sum_le _ _).trans (sum_le_sum fun k hk => ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hWeight n hn k hk) (norm_nonneg _)
    refine (pow_le_pow_left₀ (norm_nonneg _) hNorm 2).trans ?_
    exact sum_sq_le_sum_mul_sum_of_sq_le_mul frequencies hEnvelope
      (fun k hk => mul_nonneg (hEnvelope k hk) (sq_nonneg _)) fun k _ => by
        rw [mul_pow]
        ring_nf
        exact le_rfl
  calc
    _ ≤ ∑ n ∈ T, W * ∑ k ∈ frequencies, envelope k * ‖coeff n k‖ ^ 2 := sum_le_sum hLocal
    _ = W * ∑ k ∈ frequencies, envelope k * ∑ n ∈ T, ‖coeff n k‖ ^ 2 := by
      rw [← mul_sum, sum_comm]
      congr 1
      exact sum_congr rfl fun k _ => (mul_sum ..).symm
    _ ≤ W * ∑ k ∈ frequencies, envelope k * budget :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun k hk =>
        mul_le_mul_of_nonneg_left (hBudget k hk) (hEnvelope k hk)) hW
    _ = _ := by rw [← sum_mul, ← mul_assoc, ← pow_two]

/-- An energy budget bounds the number of targets exceeding a fixed threshold. -/
theorem count_large_targets_mul_sq_le {ι : Type*} (T : Finset ι) (F : ι → ℂ)
    {threshold : ℝ} (hThreshold : 0 ≤ threshold) :
    ((T.filter fun n => threshold ≤ ‖F n‖).card : ℝ) * threshold ^ 2 ≤
      ∑ n ∈ T, ‖F n‖ ^ 2 := by
  let S := T.filter fun n => threshold ≤ ‖F n‖
  calc
    _ = ∑ _n ∈ S, threshold ^ 2 := by simp [S, sum_const, nsmul_eq_mul]
    _ ≤ ∑ n ∈ S, ‖F n‖ ^ 2 := by
      exact sum_le_sum fun n hn => pow_le_pow_left₀ hThreshold (mem_filter.mp hn).2 2
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)

/-- The quantitative exception bound obtained from an `X ^ (8 / 3)` budget. -/
theorem count_large_targets_le_of_eightThirds_energy {ι : Type*} (T : Finset ι) (F : ι → ℂ)
    {X L C : ℝ} (K J : ℕ) (hX : 0 < X) (hL : 0 < L)
    (hEnergy : ∑ n ∈ T, ‖F n‖ ^ 2 ≤ C * X ^ (8 / 3 : ℝ) * L ^ K) :
    ((T.filter fun n => X / L ^ J ≤ ‖F n‖).card : ℝ) ≤
      C * X ^ (2 / 3 : ℝ) * L ^ (K + 2 * J) := by
  have hcut : 0 < X / L ^ J := div_pos hX (pow_pos hL J)
  have hExp : X ^ (8 / 3 : ℝ) = X ^ (2 / 3 : ℝ) * X ^ 2 := by
    rw [← Real.rpow_natCast X 2, ← Real.rpow_add hX]
    norm_num
  have hLog : L ^ (2 * J) = (L ^ J) ^ 2 := by rw [mul_comm 2 J, pow_mul]
  apply (mul_le_mul_iff_left₀ (pow_pos hcut 2)).mp
  calc
    _ ≤ C * X ^ (8 / 3 : ℝ) * L ^ K :=
      (count_large_targets_mul_sq_le T F hcut.le).trans hEnergy
    _ = (C * X ^ (2 / 3 : ℝ) * L ^ (K + 2 * J)) * (X / L ^ J) ^ 2 := by
      rw [hExp, pow_add, hLog, div_pow]
      field_simp

end B22SeparatedMeanSquareProof

end
