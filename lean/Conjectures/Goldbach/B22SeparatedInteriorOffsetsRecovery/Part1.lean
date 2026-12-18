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
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.NumberTheory.Divisors
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Tactic.Choose
import Mathlib.Data.Int.GCD
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Conjectures.Goldbach.B12SecondaryVaughanMixed
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Option
import Mathlib.Analysis.Real.Sqrt
import Conjectures.Goldbach.B13BilateralVaughanReduction
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Analysis.Complex.Norm
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

section

open Finset

namespace B22SeparatedInteriorOffsetsRecoveryProof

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

end B22SeparatedInteriorOffsetsRecoveryProof

end

section

open Finset MeasureTheory

namespace B22SeparatedInteriorOffsetsRecoveryProof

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

end B22SeparatedInteriorOffsetsRecoveryProof

end

section

open Finset MeasureTheory
open scoped Classical

namespace B22SeparatedInteriorOffsetsRecoveryProof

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

end B22SeparatedInteriorOffsetsRecoveryProof

end

section

open Finset MeasureTheory
open scoped Classical

namespace B22SeparatedInteriorOffsetsRecoveryProof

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

end B22SeparatedInteriorOffsetsRecoveryProof

end

section

open Finset
open scoped Classical

namespace B22SeparatedInteriorOffsetsRecoveryProof

noncomputable section

/-- Reduced fractions in the actual interval, with both endpoint representatives. -/
def reducedArcCenters (Q : ℕ) : Finset (ℕ × ℕ) :=
  ((Icc 1 Q) ×ˢ range (Q + 1)).filter fun c =>
    c.2 ≤ c.1 ∧ Nat.Coprime c.2 c.1

theorem mem_reducedArcCenters {Q : ℕ} {c : ℕ × ℕ} :
    c ∈ reducedArcCenters Q ↔ normalizedArcIndex Q c.1 c.2 := by
  rcases c with ⟨v, b⟩
  simp only [reducedArcCenters, normalizedArcIndex, mem_filter, mem_product, mem_Icc,
    mem_range]
  omega

/-- A rational window written after multiplying by its denominator. -/
theorem mem_rationalArcWindow_scaled_iff {q a : ℕ} {x w : ℝ} (hq : 0 < q) :
    x ∈ rationalArcWindow q a w ↔ |(q : ℝ) * x - a| ≤ w := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have h : (q : ℝ) * (x - (a : ℝ) / q) = (q : ℝ) * x - a := by
    field_simp [hqR.ne']
  have hd : (q : ℝ) * |x - (a : ℝ) / q| = |(q : ℝ) * x - a| := by
    rw [← h, abs_mul, abs_of_pos hqR]
  change (q : ℝ) * |x - (a : ℝ) / q| ≤ w ↔ _
  rw [hd]

/-- The condition that the lift with index j lies in the arc over b/v. -/
def primeArcLift (r Q : ℕ) (w u : ℝ) (v b j : ℕ) : Prop :=
  (r ∣ b + j * v ∧ |(v : ℝ) * u - b| ≤ (r : ℝ) * w) ∨
  (¬ r ∣ b + j * v ∧ r * v ≤ Q ∧ |(v : ℝ) * u - b| ≤ w)

def nearbyArcCenters (r Q : ℕ) (w u : ℝ) : Finset (ℕ × ℕ) :=
  (reducedArcCenters Q).filter fun c => |(c.1 : ℝ) * u - c.2| ≤ (r : ℝ) * w

/-- Shift the numerator of a narrow window by the integer lift index. -/
theorem arcLift_translate_numerator {A v j : ℕ} {u s : ℝ} (hu0 : 0 ≤ u)
    (hu1 : u ≤ 1) (hs : s < 1) (h : |(v : ℝ) * (u + j) - A| ≤ s) :
    ∃ b ≤ v, b + j * v = A ∧ |(v : ℝ) * u - b| ≤ s := by
  have hv : (0 : ℝ) ≤ v := Nat.cast_nonneg v
  have hBelow : j * v ≤ A := by
    by_contra! hBad
    have hGap : (A : ℝ) + 1 ≤ (j : ℝ) * v := by
      exact_mod_cast (show A + 1 ≤ j * v by omega)
    nlinarith only [(abs_le.mp h).2, hs, hGap, mul_nonneg hv hu0]
  have hAbove : A ≤ j * v + v := by
    by_contra! hBad
    have hGap : (j : ℝ) * v + v + 1 ≤ A := by
      exact_mod_cast (show j * v + v + 1 ≤ A by omega)
    nlinarith only [(abs_le.mp h).1, hs, hGap, mul_le_mul_of_nonneg_left hu1 hv]
  let b := A - j * v
  have hb : b ≤ v := by dsimp [b]; omega
  have hSum : b + j * v = A := Nat.sub_add_cancel hBelow
  have hSumR : (b : ℝ) + (j : ℝ) * v = A := by exact_mod_cast hSum
  refine ⟨b, hb, hSum, ?_⟩
  have hEq : (v : ℝ) * u - b = (v : ℝ) * (u + j) - A := by
    linear_combination -hSumR
  rwa [hEq]

/-- A hit on the original arcs gives a reduced centre of the projected cover. -/
theorem primeArcLift_of_mem_cover {r Q j : ℕ} {w u : ℝ}
    (hr : r.Prime) (hw : 0 ≤ w) (hSmall : (r : ℝ) * w < 1)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hHit : (u + (j : ℝ)) / r ∈ rationalArcCover Q w) :
    ∃ c ∈ nearbyArcCenters r Q w u, primeArcLift r Q w u c.1 c.2 j := by
  obtain ⟨q, a, ⟨hq, hqQ, _, hCop⟩, hx⟩ := hHit
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr.pos
  have hrOne : (1 : ℝ) ≤ r := by exact_mod_cast hr.one_le
  have hWidth : w ≤ (r : ℝ) * w := le_mul_of_one_le_left hw hrOne
  have hScale := (mem_rationalArcWindow_scaled_iff hq).mp hx
  by_cases hDiv : r ∣ q
  · obtain ⟨v, rfl⟩ := hDiv
    have hv : 0 < v := Nat.pos_of_ne_zero (fun h => by simp [h] at hq)
    have hvQ : v ≤ Q := (Nat.le_mul_of_pos_left _ hr.pos).trans hqQ
    have hEq : ((r * v : ℕ) : ℝ) * ((u + (j : ℝ)) / r) = (v : ℝ) * (u + j) := by
      push_cast
      field_simp [hrR.ne']
    rw [hEq] at hScale
    obtain ⟨b, hb, hSum, hBand⟩ := arcLift_translate_numerator hu0 hu1 (hWidth.trans_lt hSmall) hScale
    have hCopv : Nat.Coprime a v := hCop.coprime_dvd_right (dvd_mul_left v r)
    have hC : Nat.Coprime b v :=
      (Nat.coprime_add_mul_right_left b v j).mp (by rwa [hSum])
    have hNot : ¬ r ∣ b + j * v := by
      rw [hSum]
      exact hr.coprime_iff_not_dvd.mp (hCop.coprime_dvd_right (dvd_mul_right r v)).symm
    have hCenter : (v, b) ∈ reducedArcCenters Q :=
      mem_reducedArcCenters.mpr ⟨hv, hvQ, hb, hC⟩
    exact ⟨(v, b), mem_filter.mpr ⟨hCenter, hBand.trans hWidth⟩,
      Or.inr ⟨hNot, hqQ, hBand⟩⟩
  · have hEq : (q : ℝ) * (u + (j : ℝ)) - (r * a : ℕ) =
        (r : ℝ) * ((q : ℝ) * ((u + (j : ℝ)) / r) - a) := by
      push_cast
      field_simp [hrR.ne']
    have hScaled : |(q : ℝ) * (u + (j : ℝ)) - (r * a : ℕ)| ≤ (r : ℝ) * w := by
      rw [hEq, abs_mul, abs_of_pos hrR]
      exact mul_le_mul_of_nonneg_left hScale hrR.le
    obtain ⟨b, hb, hSum, hBand⟩ := arcLift_translate_numerator hu0 hu1 hSmall hScaled
    have hRap : Nat.Coprime (r * a) q := (hr.coprime_iff_not_dvd.mpr hDiv).mul_left hCop
    have hC : Nat.Coprime b q :=
      (Nat.coprime_add_mul_right_left b q j).mp (by rwa [hSum])
    have hCenter : (q, b) ∈ reducedArcCenters Q :=
      mem_reducedArcCenters.mpr ⟨hq, hqQ, hb, hC⟩
    have hD : r ∣ b + j * q := ⟨a, hSum⟩
    exact ⟨(q, b), mem_filter.mpr ⟨hCenter, hBand⟩, Or.inl ⟨hD, hBand⟩⟩

/-- Recover the original arc index and its exact centre from a projected lift. -/
theorem primeArcLift_original_index {r Q v b j : ℕ} {w u : ℝ} (hr : r.Prime)
    (hj : j < r) (hc : normalizedArcIndex Q v b) (h : primeArcLift r Q w u v b j) :
    ∃ q a, normalizedArcIndex Q q a ∧ (u + (j : ℝ)) / r ∈ rationalArcWindow q a w ∧
      (a : ℝ) / q = ((b : ℝ) + (j : ℝ) * v) / ((r : ℝ) * v) := by
  obtain ⟨hv, hvQ, hb, hCop⟩ := hc
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr.pos
  have hvR : (0 : ℝ) < v := by exact_mod_cast hv
  have hCopSum : Nat.Coprime (b + j * v) v :=
    (Nat.coprime_add_mul_right_left b v j).mpr hCop
  have hSumR : b + j * v ≤ r * v := calc
    _ ≤ v + j * v := Nat.add_le_add_right hb _
    _ = (j + 1) * v := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hj)
  rcases h with ⟨hDiv, hBand⟩ | ⟨hNot, hCap, hBand⟩
  · let a := (b + j * v) / r
    have haEq : a * r = b + j * v := Nat.div_mul_cancel hDiv
    have ha : a ≤ v := Nat.le_of_mul_le_mul_right
      (by rw [haEq, mul_comm v r]; exact hSumR) hr.pos
    have haD : a ∣ b + j * v := ⟨r, haEq.symm⟩
    have haC := hCopSum.coprime_dvd_left haD
    have hCross : (a : ℝ) * r = (b : ℝ) + (j : ℝ) * v := by exact_mod_cast haEq
    refine ⟨v, a, ⟨hv, hvQ, ha, haC⟩, ?_, ?_⟩
    · apply (mem_rationalArcWindow_scaled_iff hv).mpr
      have hEq : (v : ℝ) * ((u + (j : ℝ)) / r) - a = ((v : ℝ) * u - b) / r := by
        field_simp [hrR.ne']
        linear_combination -hCross
      rw [hEq, abs_div, abs_of_pos hrR]
      exact (div_le_iff₀ hrR).mpr (by simpa only [mul_comm] using hBand)
    · rw [← hCross]
      field_simp [hrR.ne', hvR.ne']
  · have hBoth : Nat.Coprime (b + j * v) (r * v) :=
      Nat.coprime_mul_iff_right.mpr ⟨(hr.coprime_iff_not_dvd.mpr hNot).symm, hCopSum⟩
    have hq : 0 < r * v := Nat.mul_pos hr.pos hv
    refine ⟨r * v, b + j * v, ⟨hq, hCap, hSumR, hBoth⟩, ?_, ?_⟩
    · apply (mem_rationalArcWindow_scaled_iff hq).mpr
      have hEq : ((r * v : ℕ) : ℝ) * ((u + (j : ℝ)) / r) - (b + j * v : ℕ) =
          (v : ℝ) * u - b := by
        push_cast
        field_simp [hrR.ne']
        ring
      rwa [hEq]
    · push_cast
      rfl

/-- A prime not dividing the denominator gives at most one short-denominator lift. -/
theorem primeArcLift_dvd_unique {r v b j k : ℕ} (hr : r.Prime)
    (hCop : Nat.Coprime b v) (hj : j < r) (hk : k < r)
    (hjD : r ∣ b + j * v) (hkD : r ∣ b + k * v) : j = k := by
  have hv : ¬ r ∣ v := by
    intro hv
    have hb : r ∣ b := (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right hv j)).mpr hjD
    have hg := Nat.dvd_gcd hb hv
    rw [hCop.gcd_eq_one] at hg
    exact hr.not_dvd_one hg
  have hOrder {j k : ℕ} (hk : k < r) (hjD : r ∣ b + j * v)
      (hkD : r ∣ b + k * v) (hjk : j ≤ k) : j = k := by
    have hEq : b + k * v = (b + j * v) + (k - j) * v := by
      rw [Nat.sub_mul, add_assoc, Nat.add_sub_cancel' (Nat.mul_le_mul_right _ hjk)]
    have hDel : r ∣ (k - j) * v := (Nat.dvd_add_iff_right hjD).mpr (hEq ▸ hkD)
    have hGap : r ∣ k - j := (hr.dvd_mul.mp hDel).resolve_right hv
    have hz : k - j = 0 := Nat.eq_zero_of_dvd_of_lt hGap (by omega)
    omega
  rcases le_total j k with hjk | hkj
  · exact hOrder hk hjD hkD hjk
  · exact (hOrder hj hkD hjD hkj).symm

end

end B22SeparatedInteriorOffsetsRecoveryProof

end

section

open Finset
open scoped Classical

namespace B22SeparatedInteriorOffsetsRecoveryProof

noncomputable section

private theorem shifted_center {r v b j : ℕ} (hr : 0 < r) (hv : 0 < v) :
    (r : ℝ) * (((b : ℝ) + (j : ℝ) * v) / ((r : ℝ) * v)) - j = (b : ℝ) / v := by
  have hrR : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  have hvR : (v : ℝ) ≠ 0 := by exact_mod_cast hv.ne'
  field_simp [hrR, hvR]
  ring

private theorem eq_of_primeArcLift {r Q j : ℕ} {c d : ℕ × ℕ} {w u : ℝ}
    (hr : r.Prime) (hw : 0 ≤ w) (hDisjoint : 2 * w * Q < 1) (hj : j < r)
    (hc : normalizedArcIndex Q c.1 c.2) (hd : normalizedArcIndex Q d.1 d.2)
    (hcl : primeArcLift r Q w u c.1 c.2 j) (hdl : primeArcLift r Q w u d.1 d.2 j) :
    c = d := by
  obtain ⟨q, a, hqa, hqWin, hqCenter⟩ := primeArcLift_original_index hr hj hc hcl
  obtain ⟨v, b, hvb, hvWin, hvCenter⟩ := primeArcLift_original_index hr hj hd hdl
  have hOrig : (q, a) = (v, b) := by
    by_contra hNe
    exact Set.disjoint_left.mp
      (rationalArcWindow_disjoint hw hDisjoint hqa.1 hvb.1 hqa.2.1 hvb.2.1
        hqa.2.2.2 hvb.2.2.2 hNe) hqWin hvWin
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hOrig
  have hCross := hqCenter.symm.trans hvCenter
  have hFraction : (c.2 : ℝ) / c.1 = (d.2 : ℝ) / d.1 := calc
    _ = (r : ℝ) * (((c.2 : ℝ) + (j : ℝ) * c.1) / ((r : ℝ) * c.1)) - j :=
      (shifted_center hr.pos hc.1).symm
    _ = (r : ℝ) * (((d.2 : ℝ) + (j : ℝ) * d.1) / ((r : ℝ) * d.1)) - j := by rw [hCross]
    _ = _ := shifted_center hr.pos hd.1
  by_contra hCd
  have hSep := reducedFraction_one_le_scaled_distance hc.1 hd.1 hc.2.2.2 hd.2.2.2
    (show (c.1, c.2) ≠ (d.1, d.2) from hCd)
  rw [hFraction, sub_self, abs_zero, mul_zero] at hSep
  norm_num at hSep

/-- The indicator at each lift is the sum over the actual projected centres. -/
theorem primeArcCover_weighted_lift_eq {r Q j : ℕ} {w u : ℝ} (z : ℂ)
    (hr : r.Prime) (hw : 0 ≤ w) (hDisjoint : 2 * w * Q < 1) (hSmall : (r : ℝ) * w < 1)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hj : j < r) :
    (if (u + (j : ℝ)) / r ∈ rationalArcCover Q w then z else 0) =
      ∑ c ∈ nearbyArcCenters r Q w u, if primeArcLift r Q w u c.1 c.2 j then z else 0 := by
  classical
  by_cases hHit : (u + (j : ℝ)) / r ∈ rationalArcCover Q w
  · obtain ⟨c, hc, hcl⟩ := primeArcLift_of_mem_cover hr hw hSmall hu0 hu1 hHit
    rw [ite_eq_left hHit, sum_eq_single_of_mem c hc]
    · rw [ite_eq_left hcl]
    · intro d hd hdc
      apply ite_eq_right
      intro hdl
      exact hdc (eq_of_primeArcLift hr hw hDisjoint hj
        (mem_reducedArcCenters.mp (mem_filter.mp hd).1)
        (mem_reducedArcCenters.mp (mem_filter.mp hc).1) hdl hcl)
  · rw [ite_eq_right hHit]
    symm
    refine sum_eq_zero fun c hc => ite_eq_right ?_
    intro hcl
    obtain ⟨q, a, hqa, hWin, _⟩ := primeArcLift_original_index hr hj
      (mem_reducedArcCenters.mp (mem_filter.mp hc).1) hcl
    exact hHit ⟨q, a, hqa, hWin⟩

private theorem primeArc_row_norm_le {r Q v b : ℕ} {w u : ℝ} (ω : ℕ → ℂ)
    (hr : r.Prime) (hω : ∀ j < r, ‖ω j‖ ≤ 1)
    (hZero : ∑ j ∈ range r, ω j = 0) (hCop : Nat.Coprime b v)
    (hNear : |(v : ℝ) * u - b| ≤ (r : ℝ) * w) :
    ‖∑ j ∈ range r, if primeArcLift r Q w u v b j then ω j else 0‖ ≤ 1 := by
  classical
  by_cases hAll : r * v ≤ Q ∧ |(v : ℝ) * u - b| ≤ w
  · have hLift (j : ℕ) : primeArcLift r Q w u v b j := by
      by_cases hDiv : r ∣ b + j * v
      · exact Or.inl ⟨hDiv, hNear⟩
      · exact Or.inr ⟨hDiv, hAll.1, hAll.2⟩
    simp only [hLift, ite_true, hZero, norm_zero, zero_le_one]
  · have hLift (j : ℕ) : primeArcLift r Q w u v b j ↔ r ∣ b + j * v := by
      constructor
      · rintro (⟨hDiv, _⟩ | ⟨_, hQ, hClose⟩)
        · exact hDiv
        · exact (hAll ⟨hQ, hClose⟩).elim
      · exact fun hDiv => Or.inl ⟨hDiv, hNear⟩
    simp_rw [hLift, ← sum_filter]
    let J := (range r).filter (fun j => r ∣ b + j * v)
    have hCard : J.card ≤ 1 := card_le_one.mpr (by
      intro j hj k hk
      obtain ⟨hjR, hjD⟩ := mem_filter.mp hj
      obtain ⟨hkR, hkD⟩ := mem_filter.mp hk
      exact primeArcLift_dvd_unique hr hCop (mem_range.mp hjR) (mem_range.mp hkR) hjD hkD)
    calc
      ‖∑ j ∈ J, ω j‖ ≤ ∑ j ∈ J, ‖ω j‖ := norm_sum_le _ _
      _ ≤ ∑ _ ∈ J, (1 : ℝ) := sum_le_sum fun j hj => hω j (mem_range.mp (mem_filter.mp hj).1)
      _ ≤ 1 := by simpa only [sum_const, nsmul_eq_mul, mul_one] using
        (show (J.card : ℝ) ≤ 1 by exact_mod_cast hCard)

/-- Exact phase cancellation on the complete prime fibres, with at most one
surviving phase per nearby projected centre. -/
theorem primeArcCover_norm_weighted_lifts_le {r Q : ℕ} {w u : ℝ} (ω : ℕ → ℂ)
    (hr : r.Prime) (hw : 0 ≤ w) (hDisjoint : 2 * w * Q < 1) (hSmall : (r : ℝ) * w < 1)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hω : ∀ j < r, ‖ω j‖ ≤ 1)
    (hZero : ∑ j ∈ range r, ω j = 0) :
    ‖∑ j ∈ range r, if (u + (j : ℝ)) / r ∈ rationalArcCover Q w then ω j else 0‖ ≤
      ((nearbyArcCenters r Q w u).card : ℝ) := by
  classical
  let S := nearbyArcCenters r Q w u
  let f (c : ℕ × ℕ) (j : ℕ) := if primeArcLift r Q w u c.1 c.2 j then ω j else 0
  have hExact : (∑ j ∈ range r, if (u + (j : ℝ)) / r ∈ rationalArcCover Q w then ω j else 0) =
      ∑ c ∈ S, ∑ j ∈ range r, f c j := by
    rw [sum_comm]
    exact sum_congr rfl fun j hj =>
      primeArcCover_weighted_lift_eq (ω j) hr hw hDisjoint hSmall hu0 hu1 (mem_range.mp hj)
  rw [hExact]
  calc
    _ ≤ ∑ c ∈ S, ‖∑ j ∈ range r, f c j‖ := norm_sum_le _ _
    _ ≤ ∑ _ ∈ S, (1 : ℝ) := by
      refine sum_le_sum fun c hc => ?_
      obtain ⟨hc, hNear⟩ := mem_filter.mp hc
      exact primeArc_row_norm_le ω hr hω hZero (mem_reducedArcCenters.mp hc).2.2.2 hNear
    _ = _ := by simp [S]

end

end B22SeparatedInteriorOffsetsRecoveryProof

end

section

open Finset
open scoped Classical

namespace B22SeparatedInteriorOffsetsRecoveryProof

/-- In an interval of length at most K times the spacing, there are at most
K + 1 distinct values of a separated finite real set. -/
theorem card_real_band_le_of_spacing (S : Finset ℝ) {δ R x : ℝ} {K : ℕ}
    (hδ : 0 < δ) (hK : 2 * R ≤ (K : ℝ) * δ)
    (hSep : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → δ ≤ |u - v|) :
    (S.filter (fun u => |u - x| ≤ R)).card ≤ K + 1 := by
  let C := S.filter (fun u => |u - x| ≤ R)
  let t (u : ℝ) := (u - (x - R)) / δ
  let pack (u : ℝ) := ⌊t u⌋₊
  have hLow : ∀ u ∈ C, 0 ≤ t u := by
    intro u hu
    have h := (abs_le.mp (mem_filter.mp hu).2).1
    exact div_nonneg (by linarith) hδ.le
  have hUpper : ∀ u ∈ C, t u ≤ (K : ℝ) := by
    intro u hu
    have h := (abs_le.mp (mem_filter.mp hu).2).2
    exact (div_le_iff₀ hδ).mpr (by linarith)
  have hMap : ∀ u ∈ C, pack u ∈ range (K + 1) := fun u hu =>
    mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_le_of_le (hUpper u hu)))
  have hInj : Set.InjOn pack (C : Set ℝ) := by
    intro u hu v hv he
    have hef : (⌊t u⌋₊ : ℝ) = (⌊t v⌋₊ : ℝ) := by exact_mod_cast he
    have hClose : |t u - t v| < 1 := abs_lt.mpr
      ⟨by linarith [Nat.floor_le (hLow u hu), Nat.lt_floor_add_one (t v)],
       by linarith [Nat.floor_le (hLow v hv), Nat.lt_floor_add_one (t u)]⟩
    have hDiff : t u - t v = (u - v) / δ := by
      dsimp only [t]
      rw [← sub_div]
      congr 1
      ring
    rw [hDiff, abs_div, abs_of_pos hδ] at hClose
    have hSmall := (div_lt_iff₀ hδ).mp hClose
    by_contra hne
    exact (not_lt_of_ge (hSep u (mem_filter.mp hu).1 v (mem_filter.mp hv).1 hne))
      (by simpa only [one_mul] using hSmall)
  simpa only [card_range] using card_le_card_of_injOn pack hMap hInj

private theorem product_filter_sum {α : Type*} (S : Finset α) (J : α → α → Prop)
    [DecidableRel J] (f : α → α → ℝ) :
    (∑ z ∈ (S ×ˢ S).filter (fun z => J z.1 z.2), f z.1 z.2) =
      ∑ x ∈ S, ∑ y ∈ S.filter (J x), f x y := by
  simp only [sum_filter, sum_product]

/-- A symmetric pair relation of degree at most K has quadratic form at most
K times the squared Euclidean norm of the weights. -/
theorem weighted_pairs_le_diagonal_of_degree {α : Type*} (S : Finset α)
    (J : α → α → Prop) [DecidableRel J] (w : α → ℝ) {K : ℕ}
    (hSym : ∀ x y, J x y ↔ J y x)
    (hDegree : ∀ x ∈ S, (S.filter (J x)).card ≤ K) :
    (∑ z ∈ (S ×ˢ S).filter (fun z => J z.1 z.2), w z.1 * w z.2) ≤
      (K : ℝ) * ∑ x ∈ S, w x ^ 2 := by
  let L := ∑ x ∈ S, ∑ y ∈ S.filter (J x), w x ^ 2
  let R := ∑ x ∈ S, ∑ y ∈ S.filter (J x), w y ^ 2
  have hSwap : R = L := by
    dsimp only [R,L]
    simp only [sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    by_cases h : J y x
    · rw [ite_eq_left h, ite_eq_left ((hSym y x).mp h)]
    · rw [ite_eq_right h, ite_eq_right (fun hy => h ((hSym x y).mp hy))]
  have hL : L ≤ (K : ℝ) * ∑ x ∈ S, w x ^ 2 := by
    rw [mul_sum]
    apply sum_le_sum
    intro x hx
    rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hDegree x hx) (sq_nonneg _)
  rw [product_filter_sum S J (fun x y => w x * w y)]
  have hTwice :
      2 * (∑ x ∈ S, ∑ y ∈ S.filter (J x), w x * w y) ≤ L + R := by
    rw [mul_sum]
    dsimp only [L,R]
    rw [← sum_add_distrib]
    apply sum_le_sum fun x _ => ?_
    rw [mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun y _ => by nlinarith [sq_nonneg (w x - w y)]
  linarith

/-- Sum the weights of all records with the same label before taking a pair
energy. This grouping preserves arbitrary real weights exactly. -/
theorem weighted_pairs_group_by_label {α β : Type*} [DecidableEq β]
    (S : Finset α) (f : α → β) (J : β → β → Prop) [DecidableRel J] (w : α → ℝ) :
    (∑ z ∈ (S ×ˢ S).filter (fun z => J (f z.1) (f z.2)), w z.1 * w z.2) =
      ∑ z ∈ (S.image f ×ˢ S.image f).filter (fun z => J z.1 z.2),
        (∑ x ∈ S.filter (fun x => f x = z.1), w x) *
          (∑ y ∈ S.filter (fun y => f y = z.2), w y) := by
  let U := (S ×ˢ S).filter (fun z => J (f z.1) (f z.2))
  let V := (S.image f ×ˢ S.image f).filter (fun z => J z.1 z.2)
  let label (z : α × α) := (f z.1, f z.2)
  have hMaps : ∀ z ∈ U, label z ∈ V := by
    intro z hz
    obtain ⟨hMem,hJ⟩ := mem_filter.mp hz
    obtain ⟨hx,hy⟩ := mem_product.mp hMem
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_image_of_mem f hx,mem_image_of_mem f hy⟩,hJ⟩
  change (∑ z ∈ U, w z.1 * w z.2) = ∑ z ∈ V,
    (∑ x ∈ S.filter (fun x => f x = z.1), w x) *
      (∑ y ∈ S.filter (fun y => f y = z.2), w y)
  rw [← sum_fiberwise_of_maps_to hMaps]
  apply sum_congr rfl
  intro z hz
  have hJ := (mem_filter.mp hz).2
  have hFiber : U.filter (fun r => label r = z) =
      (S.filter (fun x => f x = z.1)) ×ˢ (S.filter (fun y => f y = z.2)) := by
    ext r
    constructor
    · intro hr
      obtain ⟨hr,hLabel⟩ := mem_filter.mp hr
      obtain ⟨hx,hy⟩ := mem_product.mp (mem_filter.mp hr).1
      exact mem_product.mpr ⟨mem_filter.mpr ⟨hx,congrArg Prod.fst hLabel⟩,
        mem_filter.mpr ⟨hy,congrArg Prod.snd hLabel⟩⟩
    · intro hr
      obtain ⟨hx,hy⟩ := mem_product.mp hr
      obtain ⟨hx,hfx⟩ := mem_filter.mp hx
      obtain ⟨hy,hfy⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,
        by rwa [hfx,hfy]⟩, Prod.ext hfx hfy⟩
  rw [hFiber, sum_product, sum_mul]
  simp only [mul_sum]

/-- Group equal labels before using a degree bound for a symmetric relation
on distinct labels. The input records can carry arbitrary real weights. -/
theorem weighted_label_pairs_le_equal_energy {α β : Type*} [DecidableEq β] (S : Finset α)
    (f : α → β) (J : β → β → Prop) [DecidableRel J] (w : α → ℝ) {K : ℕ}
    (hSym : ∀ x y, J x y ↔ J y x)
    (hDegree : ∀ x ∈ S.image f, ((S.image f).filter (J x)).card ≤ K) :
    (∑ z ∈ (S ×ˢ S).filter (fun z => J (f z.1) (f z.2)), w z.1 * w z.2) ≤
      (K : ℝ) * ∑ z ∈ (S ×ˢ S).filter (fun z => f z.1 = f z.2), w z.1 * w z.2 := by
  rw [weighted_pairs_group_by_label S f J w,
    weighted_pairs_group_by_label S f (fun x y => x = y) w]
  let T := S.image f
  let mass (v : β) := ∑ x ∈ S.filter (fun x => f x = v), w x
  have hDiag : (∑ z ∈ (T ×ˢ T).filter (fun z => z.1 = z.2), mass z.1 * mass z.2) =
      ∑ x ∈ T, mass x ^ 2 := by
    rw [product_filter_sum T (fun x y => x = y) (fun x y => mass x * mass y)]
    refine sum_congr rfl fun x hx => ?_
    have hSingle : T.filter (fun y => x = y) = {x} := by
      ext y
      simp only [mem_filter, mem_singleton]
      constructor
      · exact fun h => h.2.symm
      · rintro rfl
        exact ⟨hx,rfl⟩
    rw [hSingle, sum_singleton, pow_two]
  change (∑ z ∈ (T ×ˢ T).filter (fun z => J z.1 z.2), mass z.1 * mass z.2) ≤
    (K : ℝ) *
      ∑ z ∈ (T ×ˢ T).filter (fun z => z.1 = z.2), mass z.1 * mass z.2
  rw [hDiag]
  exact weighted_pairs_le_diagonal_of_degree T J mass hSym hDegree

/-- For an arbitrary finite family with separated real ratio values, the
weighted energy of a small difference band is paid by the exact equal-ratio
energy. Multiple records with the same ratio stay in the same weight sum. -/
theorem weighted_ratio_band_le_equal_energy {α : Type*} (S : Finset α) (f : α → ℝ)
    (w : α → ℝ) {δ R : ℝ} {K : ℕ} (hδ : 0 < δ) (hK : 2 * R ≤ (K : ℝ) * δ)
    (hSep : ∀ u ∈ S.image f, ∀ v ∈ S.image f, u ≠ v → δ ≤ |u - v|) :
    (∑ z ∈ (S ×ˢ S).filter (fun z => |f z.1 - f z.2| ≤ R), w z.1 * w z.2) ≤
      ((K + 1 : ℕ) : ℝ) *
        ∑ z ∈ (S ×ˢ S).filter (fun z => f z.1 = f z.2), w z.1 * w z.2 := by
  refine weighted_label_pairs_le_equal_energy S f (fun x y => |x - y| ≤ R) w
    (fun x y => by rw [abs_sub_comm x y]) ?_
  intro x _
  simp only [abs_sub_comm x]
  exact card_real_band_le_of_spacing (S.image f) hδ hK hSep

end B22SeparatedInteriorOffsetsRecoveryProof

end

section

open Finset
open scoped Classical

namespace B22SeparatedInteriorOffsetsRecoveryProof

noncomputable section

private def arcCenter (c : ℕ × ℕ) : ℝ := (c.2 : ℝ) / c.1

private def centerLayer (c : ℕ × ℕ) : ℕ := Nat.log 2 c.1

private theorem arcCenter_injective {Q : ℕ} :
    Set.InjOn arcCenter (reducedArcCenters Q : Set (ℕ × ℕ)) := by
  intro c hc d hd heq
  have hc' := mem_reducedArcCenters.mp hc
  have hd' := mem_reducedArcCenters.mp hd
  by_contra hne
  have hSep := reducedFraction_one_le_scaled_distance hc'.1 hd'.1 hc'.2.2.2 hd'.2.2.2
    (show (c.1, c.2) ≠ (d.1, d.2) from hne)
  change (c.2 : ℝ) / c.1 = (d.2 : ℝ) / d.1 at heq
  rw [heq, sub_self, abs_zero, mul_zero] at hSep
  norm_num at hSep

private theorem nearbyArcCenters_layer_card_le (r Q k : ℕ) {w u : ℝ} (hw : 0 ≤ w) :
    (((nearbyArcCenters r Q w u).filter fun c => centerLayer c = k).card : ℝ) ≤
      8 * (r : ℝ) * w * (2 : ℝ) ^ k + 2 := by
  let D : ℕ := 2 ^ k
  let S := (reducedArcCenters Q).filter fun c => centerLayer c = k
  let T := (nearbyArcCenters r Q w u).filter fun c => centerLayer c = k
  let R := (r : ℝ) * w / (D : ℝ)
  let δ : ℝ := 1 / (4 * (D : ℝ) ^ 2)
  let K := ⌈8 * (r : ℝ) * w * (D : ℝ)⌉₊
  have hD : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by dsimp [D]; positivity)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hWidth : 2 * R ≤ (K : ℝ) * δ := calc
    _ = (8 * (r : ℝ) * w * (D : ℝ)) * δ := by
      dsimp only [R, δ]
      field_simp [hD.ne']
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.le_ceil _) hδ.le
  have hBounds {c : ℕ × ℕ} (hc : c ∈ S) : (D : ℝ) ≤ c.1 ∧ (c.1 : ℝ) ≤ 2 * D := by
    obtain ⟨hc0, hcK⟩ := mem_filter.mp hc
    have hp := (mem_reducedArcCenters.mp hc0).1
    have hLow := Nat.pow_log_le_self 2 (Nat.ne_of_gt hp)
    have hHigh := Nat.lt_pow_succ_log_self (by decide : 1 < (2 : ℕ)) c.1
    change Nat.log 2 c.1 = k at hcK
    rw [hcK] at hLow hHigh
    rw [pow_succ, mul_comm] at hHigh
    exact ⟨by exact_mod_cast hLow, by exact_mod_cast hHigh.le⟩
  have hSep : ∀ x ∈ S.image arcCenter, ∀ y ∈ S.image arcCenter, x ≠ y → δ ≤ |x - y| := by
    intro x hx y hy hNe
    obtain ⟨c, hc, rfl⟩ := mem_image.mp hx
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hy
    have hc' := mem_reducedArcCenters.mp (mem_filter.mp hc).1
    have hd' := mem_reducedArcCenters.mp (mem_filter.mp hd).1
    have hSep' : (1 : ℝ) ≤ (c.1 : ℝ) * d.1 * |arcCenter c - arcCenter d| :=
      reducedFraction_one_le_scaled_distance hc'.1 hd'.1 hc'.2.2.2 hd'.2.2.2
        (fun heq => hNe (congrArg arcCenter heq))
    have hDen : (c.1 : ℝ) * d.1 ≤ 4 * (D : ℝ) ^ 2 := by
      calc
        _ ≤ (2 * (D : ℝ)) * (2 * (D : ℝ)) :=
          mul_le_mul (hBounds hc).2 (hBounds hd).2 (Nat.cast_nonneg _) (by positivity)
        _ = _ := by ring
    apply (div_le_iff₀ (by positivity : 0 < 4 * (D : ℝ) ^ 2)).2
    exact hSep'.trans ((mul_le_mul_of_nonneg_right hDen (abs_nonneg _)).trans_eq (mul_comm _ _))
  have hSub : ∀ c ∈ T, c ∈ S := by
    intro c hc
    obtain ⟨hc0, hcK⟩ := mem_filter.mp hc
    exact mem_filter.mpr ⟨(mem_filter.mp hc0).1, hcK⟩
  have hMap : ∀ c ∈ T, arcCenter c ∈ (S.image arcCenter).filter (fun z => |z - u| ≤ R) := by
    intro c hc
    have hcS := hSub c hc
    have hv : (0 : ℝ) < c.1 := hD.trans_le (hBounds hcS).1
    have hBand := (mem_filter.mp (mem_filter.mp hc).1).2
    refine mem_filter.mpr ⟨mem_image_of_mem _ hcS, ?_⟩
    have heq : arcCenter c - u = ((c.2 : ℝ) - (c.1 : ℝ) * u) / c.1 := by
      unfold arcCenter
      field_simp [hv.ne']
    rw [heq, abs_div, abs_of_pos hv, abs_sub_comm]
    exact (div_le_div_of_nonneg_right hBand hv.le).trans
      (div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg r) hw) hD (hBounds hcS).1)
  have hInject : Set.InjOn arcCenter (T : Set (ℕ × ℕ)) :=
    fun c hc d hd => arcCenter_injective (mem_filter.mp (hSub c hc)).1 (mem_filter.mp (hSub d hd)).1
  have hCount : T.card ≤ K + 1 := (card_le_card_of_injOn arcCenter hMap hInject).trans
    (card_real_band_le_of_spacing (S.image arcCenter) hδ hWidth hSep)
  have hCast : (T.card : ℝ) ≤ (K : ℝ) + 1 := by exact_mod_cast hCount
  have hCeil : (K : ℝ) < 8 * (r : ℝ) * w * (D : ℝ) + 1 := by
    dsimp only [K]
    exact Nat.ceil_lt_add_one (by positivity)
  have hPower : (D : ℝ) = (2 : ℝ) ^ k := by dsimp [D]; norm_cast
  rw [hPower] at hCeil
  exact hCast.trans (by linarith only [hCeil])

private theorem sum_two_pow_range (L : ℕ) : (∑ k ∈ range L, (2 : ℝ) ^ k) = 2 ^ L - 1 := by
  induction L with
  | zero => simp
  | succ L h => rw [sum_range_succ, h, pow_succ]; ring

/-- Spacing bounds the number of reduced centres hit by the projected window,
summing the denominator scales before estimating the powers of two. -/
theorem nearbyArcCenters_card_le (r Q : ℕ) {w u : ℝ} (hw : 0 ≤ w) (hQ : 0 < Q) :
    ((nearbyArcCenters r Q w u).card : ℝ) ≤
      16 * (r : ℝ) * w * Q + 2 * ((Nat.log 2 Q : ℝ) + 1) := by
  let L := Nat.log 2 Q + 1
  let S := nearbyArcCenters r Q w u
  have hLevels : ∀ c ∈ S, centerLayer c ∈ range L := by
    intro c hc
    have hCap := (mem_reducedArcCenters.mp (mem_filter.mp hc).1).2.1
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.log_monotone hCap))
  have hSum : (S.card : ℝ) = ∑ k ∈ range L, (((S.filter fun c => centerLayer c = k).card : ℕ) : ℝ) := by
    simpa only [sum_const, nsmul_eq_mul, mul_one] using
      (sum_fiberwise_of_maps_to hLevels (fun _ => (1 : ℝ))).symm
  have hBound : (2 : ℝ) ^ L ≤ 2 * (Q : ℝ) := by
    have h := Nat.mul_le_mul_right 2 (Nat.pow_log_le_self 2 hQ.ne')
    change (2 : ℝ) ^ (Nat.log 2 Q + 1) ≤ _
    rw [pow_succ, mul_comm 2 (Q : ℝ)]
    exact_mod_cast h
  calc
    _ = _ := hSum
    _ ≤ ∑ k ∈ range L, (8 * (r : ℝ) * w * (2 : ℝ) ^ k + 2) :=
      sum_le_sum fun k _ => nearbyArcCenters_layer_card_le r Q k hw
    _ = 8 * (r : ℝ) * w * ((2 : ℝ) ^ L - 1) + 2 * (L : ℝ) := by
      rw [sum_add_distrib, ← mul_sum, sum_two_pow_range]
      simp only [sum_const, card_range, nsmul_eq_mul, mul_comm (L : ℝ) 2]
    _ ≤ 8 * (r : ℝ) * w * (2 * (Q : ℝ)) + 2 * (L : ℝ) := by
      have hDiff : (2 : ℝ) ^ L - 1 ≤ 2 * (Q : ℝ) := by linarith only [hBound]
      have hCoeff : 0 ≤ 8 * (r : ℝ) * w := by positivity
      exact add_le_add (mul_le_mul_of_nonneg_left hDiff hCoeff) le_rfl
    _ = _ := by dsimp only [L]; push_cast; ring

end

end B22SeparatedInteriorOffsetsRecoveryProof

end

section

open Finset
open scoped Classical

namespace B22SeparatedInteriorOffsetsRecoveryProof

noncomputable section

/-- Lift indices admitting an integer in the scaled denominator window. -/
def arcDenominatorHits (r q : ℕ) (w u : ℝ) : Finset ℕ :=
  (range r).filter fun j => ∃ a : ℤ,
    |(q : ℝ) * u + (((q : ℤ) * j - (r : ℤ) * a : ℤ) : ℝ)| ≤ (r : ℝ) * w

theorem arcDenominatorHits_card_le_coprime {r q : ℕ} {w u : ℝ}
    (hw : 0 ≤ w) (hCop : q.Coprime r) :
    ((arcDenominatorHits r q w u).card : ℝ) ≤ 2 * (r : ℝ) * w + 2 := by
  let S := arcDenominatorHits r q w u
  let a (j : ℕ) : ℤ := if h : j ∈ S then Classical.choose (mem_filter.mp h).2 else 0
  let k (j : ℕ) : ℤ := (q : ℤ) * j - (r : ℤ) * a j
  let f (j : ℕ) : ℝ := (k j : ℝ)
  let K := ⌈2 * ((r : ℝ) * w)⌉₊
  have ha (j : ℕ) (hj : j ∈ S) : |(q : ℝ) * u + f j| ≤ (r : ℝ) * w := by
    simpa only [f, k, a, dite_eq_left hj] using Classical.choose_spec (mem_filter.mp hj).2
  have hMap (j : ℕ) (hj : j ∈ S) :
      f j ∈ (S.image f).filter (fun x => |x - (-(q : ℝ) * u)| ≤ (r : ℝ) * w) := by
    refine mem_filter.mpr ⟨mem_image_of_mem _ hj, ?_⟩
    rw [show f j - (-(q : ℝ) * u) = (q : ℝ) * u + f j by ring]
    exact ha j hj
  have hInj : Set.InjOn f (S : Set ℕ) := by
    intro j hj l hl hEq
    have hjR := mem_range.mp (mem_filter.mp hj).1
    have hlR := mem_range.mp (mem_filter.mp hl).1
    have hInt : k j = k l := Int.cast_injective hEq
    have hMod := congrArg (fun x : ℤ => (x : ZMod r)) hInt
    dsimp only [k] at hMod
    push_cast at hMod
    simp only [ZMod.natCast_self, zero_mul, sub_zero] at hMod
    obtain ⟨e, he⟩ := (ZMod.isUnit_iff_coprime q r).2 hCop
    have hInv : (↑(e⁻¹) : ZMod r) * (q : ZMod r) = 1 := by
      rw [← he, ← Units.val_mul, inv_mul_cancel, Units.val_one]
    have hCancel : (j : ZMod r) = (l : ZMod r) := by
      have h := congrArg (fun z : ZMod r => (↑(e⁻¹) : ZMod r) * z) hMod
      simpa only [← mul_assoc, hInv, one_mul] using h
    have hJL := congrArg ZMod.val hCancel
    simpa only [ZMod.val_natCast_of_lt hjR, ZMod.val_natCast_of_lt hlR] using hJL
  have hSep : ∀ x ∈ S.image f, ∀ y ∈ S.image f, x ≠ y → (1 : ℝ) ≤ |x - y| := by
    intro x hx y hy hNe
    obtain ⟨j, _, rfl⟩ := mem_image.mp hx
    obtain ⟨l, _, rfl⟩ := mem_image.mp hy
    have hn : k j ≠ k l := fun heq => hNe (congrArg (fun x : ℤ => (x : ℝ)) heq)
    have hab : (1 : ℤ) ≤ |k j - k l| := by
      have h := abs_pos.mpr (sub_ne_zero.mpr hn)
      omega
    change (1 : ℝ) ≤ |(k j : ℝ) - (k l : ℝ)|
    exact_mod_cast hab
  have hWidth : 2 * ((r : ℝ) * w) ≤ (K : ℝ) * 1 := by rw [mul_one]; exact Nat.le_ceil _
  have hC : S.card ≤ K + 1 := (card_le_card_of_injOn f hMap hInj).trans
    (card_real_band_le_of_spacing (S.image f) zero_lt_one hWidth hSep)
  have hC' : (S.card : ℝ) ≤ (K : ℝ) + 1 := by exact_mod_cast hC
  have hK : (K : ℝ) < 2 * ((r : ℝ) * w) + 1 := Nat.ceil_lt_add_one (by positivity)
  linarith only [hC', hK]

/-- Positive multiples of `r` below `Q` are indexed by their quotients. -/
theorem card_multiples_in_Icc_le (r Q : ℕ) (hr : 0 < r) :
    ((Icc 1 Q).filter fun q => r ∣ q).card ≤ Q / r := by
  let S := (Icc 1 Q).filter fun q => r ∣ q
  have hMaps (q : ℕ) (hq : q ∈ S) : q / r ∈ Icc 1 (Q / r) := by
    obtain ⟨hqCap, hqD⟩ := mem_filter.mp hq
    obtain ⟨hq1, hqQ⟩ := mem_Icc.mp hqCap
    have hqr := Nat.le_of_dvd hq1 hqD
    refine mem_Icc.mpr ⟨(Nat.le_div_iff_mul_le hr).mpr (by simpa using hqr),
      Nat.div_le_div_right hqQ⟩
  have hInj : Set.InjOn (fun q : ℕ => q / r) (S : Set ℕ) := by
    intro q hq t ht heq
    exact (Nat.div_mul_cancel (mem_filter.mp hq).2).symm.trans
      ((congrArg (fun x : ℕ => x * r) heq).trans (Nat.div_mul_cancel (mem_filter.mp ht).2))
  simpa [Nat.card_Icc] using card_le_card_of_injOn (fun q : ℕ => q / r) hMaps hInj

private theorem primeArcCover_hits_card_le_large {r Q : ℕ} {w u : ℝ}
    (hr : r.Prime) (hLarge : 1 ≤ (r : ℝ) * w) :
    (((range r).filter fun (j : ℕ) => (u + (j : ℝ)) / r ∈ rationalArcCover Q w).card : ℝ) ≤
      5 * (r : ℝ) * w * Q := by
  let J := (range r).filter fun (j : ℕ) => (u + (j : ℝ)) / r ∈ rationalArcCover Q w
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr.pos
  have hw : 0 ≤ w := by
    by_contra! hw
    have h := mul_neg_of_pos_of_neg hrR hw
    linarith only [h, hLarge]
  have hSub : J ⊆ (Icc 1 Q).biUnion (fun q => arcDenominatorHits r q w u) := by
    intro j hj
    obtain ⟨hjR, q, a, hqa, hArc⟩ := mem_filter.mp hj
    refine mem_biUnion.mpr ⟨q, mem_Icc.mpr ⟨hqa.1, hqa.2.1⟩, mem_filter.mpr ⟨hjR, ?_⟩⟩
    refine ⟨(a : ℤ), ?_⟩
    have hEq : (q : ℝ) * u + (((q : ℤ) * j - (r : ℤ) * (a : ℤ) : ℤ) : ℝ) =
        (r : ℝ) * ((q : ℝ) * ((u + (j : ℝ)) / r) - a) := by
      push_cast
      field_simp [hrR.ne']
      ring
    rw [hEq, abs_mul, abs_of_pos hrR]
    exact mul_le_mul_of_nonneg_left ((mem_rationalArcWindow_scaled_iff hqa.1).mp hArc) hrR.le
  have hUnion : (J.card : ℝ) ≤ ∑ q ∈ Icc 1 Q, ((arcDenominatorHits r q w u).card : ℝ) := by
    exact_mod_cast (card_le_card hSub).trans card_biUnion_le
  have hEach (q : ℕ) : ((arcDenominatorHits r q w u).card : ℝ) ≤
      (2 * (r : ℝ) * w + 2) + if r ∣ q then (r : ℝ) else 0 := by
    by_cases hD : r ∣ q
    · rw [ite_eq_left hD]
      have hCard : (arcDenominatorHits r q w u).card ≤ r := by
        apply (card_le_card (filter_subset _ _)).trans
        simp
      have hBase : 0 ≤ 2 * (r : ℝ) * w + 2 := by positivity
      exact (show ((arcDenominatorHits r q w u).card : ℝ) ≤ r by exact_mod_cast hCard).trans
        (by linarith only [hBase])
    · simpa only [ite_eq_right hD, add_zero] using arcDenominatorHits_card_le_coprime hw (hr.coprime_iff_not_dvd.mpr hD).symm
  have hMultiple : (r : ℝ) * (((Icc 1 Q).filter fun q => r ∣ q).card : ℝ) ≤ Q := by
    have hCount : (((Icc 1 Q).filter fun q => r ∣ q).card : ℝ) ≤ ↑(Q / r : ℕ) := by
      exact_mod_cast card_multiples_in_Icc_le r Q hr.pos
    have hDiv : (r : ℝ) * ↑(Q / r : ℕ) ≤ Q := by
      exact_mod_cast (show r * (Q / r) ≤ Q by
        rw [mul_comm]
        exact Nat.div_mul_le_self Q r)
    exact (mul_le_mul_of_nonneg_left hCount hrR.le).trans hDiv
  have hNQ : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  calc
    _ ≤ _ := hUnion
    _ ≤ ∑ q ∈ Icc 1 Q, ((2 * (r : ℝ) * w + 2) + if r ∣ q then (r : ℝ) else 0) :=
      sum_le_sum fun q _ => hEach q
    _ = (Q : ℝ) * (2 * (r : ℝ) * w + 2) +
        (r : ℝ) * (((Icc 1 Q).filter fun q => r ∣ q).card : ℝ) := by
      rw [sum_add_distrib, ← sum_filter]
      simp [Nat.card_Icc, nsmul_eq_mul, mul_comm]
      ring
    _ ≤ (Q : ℝ) * (2 * (r : ℝ) * w + 2) + Q := add_le_add le_rfl hMultiple
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left hLarge hNQ
      nlinarith only [h]

/-- The unnormalised signed mask is bounded by the arc measure term and a
logarithmic number of exceptional projected centres. -/
theorem primeArcCover_weighted_lifts_bound {r Q : ℕ} {w u : ℝ} (ω : ℕ → ℂ)
    (hr : r.Prime) (hQ : 0 < Q) (hw : 0 ≤ w) (hDisjoint : 2 * w * Q < 1)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hω : ∀ j < r, ‖ω j‖ ≤ 1)
    (hZero : ∑ j ∈ range r, ω j = 0) :
    ‖∑ j ∈ range r, if (u + (j : ℝ)) / r ∈ rationalArcCover Q w then ω j else 0‖ ≤
      16 * (r : ℝ) * w * Q + 2 * ((Nat.log 2 Q : ℝ) + 1) := by
  by_cases h : (r : ℝ) * w < 1
  · exact (primeArcCover_norm_weighted_lifts_le ω hr hw hDisjoint h hu0 hu1 hω hZero).trans
      (nearbyArcCenters_card_le r Q hw hQ)
  · rw [← sum_filter]
    let J := (range r).filter fun (j : ℕ) => (u + (j : ℝ)) / r ∈ rationalArcCover Q w
    have hJ : ‖∑ j ∈ J, ω j‖ ≤ (J.card : ℝ) := calc
      _ ≤ ∑ j ∈ J, ‖ω j‖ := norm_sum_le _ _
      _ ≤ ∑ _ ∈ J, (1 : ℝ) := sum_le_sum fun j hj => hω j (mem_range.mp (mem_filter.mp hj).1)
      _ = _ := by simp
    refine (hJ.trans (primeArcCover_hits_card_le_large hr (le_of_not_gt h))).trans ?_
    have hProd : 0 ≤ (r : ℝ) * w * Q := by positivity
    have hLog : 0 ≤ (Nat.log 2 Q : ℝ) := Nat.cast_nonneg _
    nlinarith only [hProd, hLog]

end

end B22SeparatedInteriorOffsetsRecoveryProof

end

section

namespace B22SeparatedInteriorOffsetsRecoveryProof.Frozen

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

end B22SeparatedInteriorOffsetsRecoveryProof.Frozen

end

section

open Finset MeasureTheory
open scoped Classical ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace B22SeparatedInteriorOffsetsRecoveryProof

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

end B22SeparatedInteriorOffsetsRecoveryProof

end

section

open Finset
open scoped Classical

namespace B22SeparatedInteriorOffsetsRecoveryProof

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

end B22SeparatedInteriorOffsetsRecoveryProof

end

section

open Finset

namespace B22SeparatedInteriorOffsetsRecoveryProof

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

theorem natDivisorCount_le_of_dvd {a b : ℕ} (hb : b ≠ 0) (h : a ∣ b) :
    natDivisorCount a ≤ natDivisorCount b :=
  card_le_card (Nat.divisors_subset_of_dvd hb h)

theorem natDivisorCount_mul_le_of_bounds {a b A B : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hA : natDivisorCount a ≤ A) (hB : natDivisorCount b ≤ B) :
    natDivisorCount (a * b) ≤ A * B :=
  (natDivisorCount_mul_le ha.ne' hb.ne').trans (Nat.mul_le_mul hA hB)

theorem natDivisorCount_prod_le_of_bounds {ι : Type*} (F : Finset ι) (f : ι → ℕ) {S : ℕ}
    (hPos : ∀ i ∈ F, 0 < f i) (hCount : ∀ i ∈ F, natDivisorCount (f i) ≤ S) :
    natDivisorCount (∏ i ∈ F, f i) ≤ S ^ F.card := by
  classical
  induction F using Finset.induction_on with
  | empty => simp [natDivisorCount]
  | @insert i F hi ih =>
    rw [prod_insert hi,card_insert_of_notMem hi,pow_succ']
    have hPosF : ∀ j ∈ F, 0 < f j := fun j hj => hPos j (mem_insert_of_mem hj)
    have hCountF : ∀ j ∈ F, natDivisorCount (f j) ≤ S := fun j hj => hCount j (mem_insert_of_mem hj)
    exact natDivisorCount_mul_le_of_bounds (hPos i (mem_insert_self i F))
      (Finset.prod_pos hPosF) (hCount i (mem_insert_self i F)) (ih hPosF hCountF)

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

end B22SeparatedInteriorOffsetsRecoveryProof

end

section

open Finset
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace B22SeparatedInteriorOffsetsRecoveryProof

noncomputable section

/-- The first free factor of the genuine Vaughan remainder. -/
def b22VaughanMuFactor (V : ℕ) : ArithmeticFunction ℝ :=
  ((μ : ArithmeticFunction ℝ) - truncate (μ : ArithmeticFunction ℝ) V) * (ζ : ArithmeticFunction ℝ)

/-- The second free factor of the genuine Vaughan remainder. -/
def b22VaughanLambdaFactor (V : ℕ) : ArithmeticFunction ℝ :=
  ArithmeticFunction.vonMangoldt - truncate ArithmeticFunction.vonMangoldt V

theorem vaughanRest_eq_twoFactors (V : ℕ) :
    vaughanRest V = b22VaughanMuFactor V * b22VaughanLambdaFactor V := by
  unfold vaughanRest b22VaughanMuFactor b22VaughanLambdaFactor
  ac_rfl

theorem vaughanRest_apply_eq_divisorSum (V p : ℕ) :
    vaughanRest V p = ∑ u ∈ p.divisors, b22VaughanMuFactor V u * b22VaughanLambdaFactor V (p / u) := by
  rw [vaughanRest_eq_twoFactors, ArithmeticFunction.mul_apply]
  exact Nat.sum_divisorsAntidiagonal (fun u v => b22VaughanMuFactor V u * b22VaughanLambdaFactor V v)

theorem b22VaughanMuFactor_apply (V u : ℕ) :
    b22VaughanMuFactor V u = ∑ d ∈ u.divisors, if V < d then mu d else 0 := by
  rw [b22VaughanMuFactor, mul_comm]
  change ((ζ : ArithmeticFunction ℝ) • ((μ : ArithmeticFunction ℝ) - truncate (μ : ArithmeticFunction ℝ) V)) u = _
  rw [ArithmeticFunction.coe_zeta_smul_apply]
  refine sum_congr rfl fun d _ => ?_
  change mu d - (if d ≤ V then mu d else 0) = _
  by_cases h : d ≤ V
  · rw [ite_eq_left h, ite_eq_right (not_lt_of_ge h), sub_self]
  · rw [ite_eq_right h, ite_eq_left (lt_of_not_ge h), sub_zero]

theorem b22VaughanMuFactor_eq_zero {V u : ℕ} (hu : u ≤ V) :
    b22VaughanMuFactor V u = 0 := by
  rw [b22VaughanMuFactor_apply]
  refine sum_eq_zero fun d hd => ?_
  obtain ⟨hDiv, hne⟩ := Nat.mem_divisors.mp hd
  exact ite_eq_right (not_lt_of_ge ((Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hDiv).trans hu))

theorem norm_b22VaughanMuFactor_le (V u : ℕ) :
    ‖b22VaughanMuFactor V u‖ ≤ (natDivisorCount u : ℝ) := by
  rw [b22VaughanMuFactor_apply]
  calc
    _ ≤ ∑ d ∈ u.divisors, ‖if V < d then mu d else 0‖ := norm_sum_le _ _
    _ ≤ ∑ _ ∈ u.divisors, (1 : ℝ) := by
      refine sum_le_sum fun d _ => ?_
      split_ifs
      · have habs : |mu d| ≤ 1 := by
          unfold mu
          exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
        simpa only [Real.norm_eq_abs] using habs
      · simp
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_one, natDivisorCount]

theorem b22VaughanLambdaFactor_apply (V v : ℕ) :
    b22VaughanLambdaFactor V v = if V < v then lambda v else 0 := by
  change lambda v - (if v ≤ V then lambda v else 0) = _
  by_cases h : v ≤ V
  · rw [ite_eq_left h, ite_eq_right (not_lt_of_ge h), sub_self]
  · rw [ite_eq_right h, ite_eq_left (lt_of_not_ge h), sub_zero]

theorem b22VaughanLambdaFactor_eq_zero {V v : ℕ} (hv : v ≤ V) :
    b22VaughanLambdaFactor V v = 0 := by
  rw [b22VaughanLambdaFactor_apply, ite_eq_right (not_lt_of_ge hv)]

theorem norm_b22VaughanLambdaFactor_le_log (V v : ℕ) :
    ‖b22VaughanLambdaFactor V v‖ ≤ Real.log (v : ℝ) := by
  rw [b22VaughanLambdaFactor_apply]
  split_ifs
  · change ‖ArithmeticFunction.vonMangoldt v‖ ≤ Real.log (v : ℝ)
    rw [Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    exact ArithmeticFunction.vonMangoldt_le_log
  · simpa only [norm_zero] using Real.log_natCast_nonneg v

end

end B22SeparatedInteriorOffsetsRecoveryProof

end

section

open Finset
open scoped Classical

namespace B22SeparatedInteriorOffsetsRecoveryProof

noncomputable section

/-- Read a single von Mangoldt divisor of the genuine secondary Vaughan
remainder, with the actual cutoff at the short factor. -/
def b22VaughanMarkedRest (n r a k : ℕ) : ℝ :=
  if r ∈ k.divisors then b22VaughanLambdaFactor (b22SecondaryCutoff n a) r *
    b22VaughanMuFactor (b22SecondaryCutoff n a) (k / r) else 0

theorem b22VaughanMarkedRest_eq_zero_of_not_dvd {n r a k : ℕ} (h : ¬r ∣ k) :
    b22VaughanMarkedRest n r a k = 0 := by
  unfold b22VaughanMarkedRest
  exact ite_eq_right (fun hm => h (Nat.mem_divisors.mp hm).1)

theorem b22VaughanMarkedRest_eq_zero_of_cutoff {n r a k : ℕ} (h : r ≤ b22SecondaryCutoff n a) :
    b22VaughanMarkedRest n r a k = 0 := by
  simp [b22VaughanMarkedRest, b22VaughanLambdaFactor_eq_zero h]

theorem b22VaughanRest_eq_sum_divisor_marks (n a k : ℕ) :
    b22VaughanRest n a k = ∑ r ∈ k.divisors, b22VaughanMarkedRest n r a k := by
  let V := b22SecondaryCutoff n a
  let term (r : ℕ) := b22VaughanLambdaFactor V r * b22VaughanMuFactor V (k / r)
  have hExact : b22VaughanRest n a k = ∑ r ∈ k.divisors, term r := by
    unfold b22VaughanRest
    rw [vaughanRest_eq_twoFactors, mul_comm, ArithmeticFunction.mul_apply]
    exact Nat.sum_divisorsAntidiagonal fun r d => b22VaughanLambdaFactor V r * b22VaughanMuFactor V d
  rw [hExact]
  exact sum_congr rfl fun r hr => by simp [b22VaughanMarkedRest, term, V, hr]

/-- Every mark is an original divisor, and reassembling the marks is exactly
the original signed arithmetic function. -/
theorem b22VaughanRest_eq_sum_marks (n a k : ℕ) (hk : k ≤ n) :
    b22VaughanRest n a k = ∑ r ∈ Icc 1 n, b22VaughanMarkedRest n r a k := by
  have hSub : k.divisors ⊆ Icc 1 n := by
    intro r hr
    obtain ⟨hd, hk0⟩ := Nat.mem_divisors.mp hr
    have hkP := Nat.pos_of_ne_zero hk0
    exact mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hd hkP, (Nat.le_of_dvd hkP hd).trans hk⟩
  rw [b22VaughanRest_eq_sum_divisor_marks]
  exact sum_subset hSub (fun r _ hr => ite_eq_right hr)

theorem b22SecondaryCutoff_ge_cutoff {n a : ℕ} (hn : 1 ≤ n) (ha : 0 < a)
    (hCap : a ≤ edgeTwo n) : cutoff n ≤ b22SecondaryCutoff n a := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have haR : (a : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) :=
    (show (a : ℝ) ≤ edgeTwo n by exact_mod_cast hCap).trans
      (Nat.floor_le (by positivity))
  have hCutR : (cutoff n : ℝ) ≤ (n : ℝ) ^ (1 / 16 : ℝ) :=
    Nat.floor_le (by positivity)
  have hPow : (↑(a * cutoff n : ℕ) : ℝ) ≤ (n : ℝ) ^ (111 / 256 : ℝ) := by
    push_cast
    calc
      _ ≤ (n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (1 / 16 : ℝ) :=
        mul_le_mul haR hCutR (Nat.cast_nonneg _) (by positivity)
      _ ≤ _ := by
        rw [← Real.rpow_add (zero_lt_one.trans_le hnR)]
        exact Real.rpow_le_rpow_of_exponent_le hnR (by norm_num)
  have hProd : a * cutoff n ≤ ⌊(n : ℝ) ^ (111 / 256 : ℝ)⌋₊ := Nat.le_floor hPow
  apply Nat.le_sqrt.mpr
  apply (Nat.le_div_iff_mul_le ha).mpr
  calc
    _ = cutoff n * (a * cutoff n) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hProd

theorem b22Atom_long_le {n : ℕ} {a : Atom} (ha : a ∈ atoms n .second) : a.long ≤ n :=
  (Nat.div_le_self _ _).trans (Nat.le_of_lt_succ (mem_range.mp (mem_sigma.mp ha).1))

theorem b22Atom_physical_eq_mul {n : ℕ} {a : Atom} (ha : a ∈ atoms n .second) :
    a.physical = a.short * a.long := by
  have haD := (Nat.mem_divisors.mp (mem_filter.mp (mem_sigma.mp (mem_sigma.mp ha).2).1).1).1
  exact (Nat.mul_div_cancel' haD).symm

theorem b22Atom_short_le_edgeTwo {n : ℕ} {a : Atom} (ha : a ∈ atoms n .second) :
    a.short ≤ edgeTwo n :=
  (mem_filter.mp (mem_sigma.mp (mem_sigma.mp ha).2).1).2.2.1

/-- Finite exact partition of the frozen bilateral kernel by both genuine
Vaughan divisor marks. -/
theorem b22SeparatedBilateral_eq_mark_pairs (n : ℕ) :
    b22SeparatedBilateralValue n = ∑ r ∈ Icc 1 n, ∑ s ∈ Icc 1 n,
      b22SeparatedWeighted n (b22VaughanMarkedRest n r) (b22VaughanMarkedRest n s) := by
  let A := atoms n .second
  let W (r : ℕ) (a : Atom) : ℂ := (a.weight (b22VaughanMarkedRest n r a.short) : ℂ)
  let K (a b : Atom) := kernel (wideArcs n)ᶜ ((a.physical : ℤ) + b.physical - n)
  let pair (a b : Atom) (r s : ℕ) : ℂ :=
    if ¬ balancedShorts n a b then W r a * W s b * K a b else 0
  have hAtom (a : Atom) (ha : a ∈ A) :
      (a.weight (b22VaughanRest n a.short) : ℂ) = ∑ r ∈ Icc 1 n, W r a := by
    simp only [W, Atom.weight, b22VaughanRest_eq_sum_marks n _ _ (b22Atom_long_le ha),
      Complex.ofReal_mul, Complex.ofReal_sum, mul_sum]
  calc
    _ = ∑ a ∈ A, ∑ b ∈ A, ∑ r ∈ Icc 1 n, ∑ s ∈ Icc 1 n, pair a b r s := by
      unfold b22SeparatedBilateralValue b22SeparatedWeighted
      refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
      by_cases h : ¬ balancedShorts n a b
      · rw [ite_eq_left h, hAtom a ha, hAtom b hb, sum_mul_sum, sum_mul]
        refine sum_congr rfl fun r _ => ?_
        rw [sum_mul]
        simp only [pair, ite_eq_left h, K]
      · simp [h, pair]
    _ = ∑ a ∈ A, ∑ r ∈ Icc 1 n, ∑ b ∈ A, ∑ s ∈ Icc 1 n, pair a b r s :=
      sum_congr rfl fun _ _ => sum_comm
    _ = ∑ r ∈ Icc 1 n, ∑ a ∈ A, ∑ b ∈ A, ∑ s ∈ Icc 1 n, pair a b r s := sum_comm
    _ = ∑ r ∈ Icc 1 n, ∑ a ∈ A, ∑ s ∈ Icc 1 n, ∑ b ∈ A, pair a b r s :=
      sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
    _ = ∑ r ∈ Icc 1 n, ∑ s ∈ Icc 1 n, ∑ a ∈ A, ∑ b ∈ A, pair a b r s :=
      sum_congr rfl fun _ _ => sum_comm
    _ = _ := rfl

end

end B22SeparatedInteriorOffsetsRecoveryProof

end
