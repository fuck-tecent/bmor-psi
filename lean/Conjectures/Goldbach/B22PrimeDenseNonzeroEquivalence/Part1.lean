import Mathlib
import Conjectures.Goldbach.B12SecondaryVaughanMixed
import Conjectures.Goldbach.B13BilateralVaughanReduction
import Conjectures.Goldbach.B13NondividingResidueReduction
import Conjectures.Goldbach.FrontierType2B2B3ShortStep

/-! B22 interior recovery from the three frozen remainder claims. -/

section

-- B22PrimeDenseNonzeroProof.B22ArcSpacing

namespace B22PrimeDenseNonzeroProof

/-- A rational approximation of quality `q⁻²` separates all phases whose
frequencies differ by a nonzero integer of absolute value at most `q/2`. -/
theorem rationalApprox_difference_abs_ge {α : ℝ} {a q h k : ℤ}
    (hq : 0 < q) (hCoprime : IsCoprime q a) (hh : h ≠ 0) (hHalf : 2 * |h| ≤ q)
    (hApprox : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2) :
    1 / (2 * (q : ℝ)) ≤ |α * (h : ℝ) - (k : ℝ)| := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hsmall : h.natAbs < q.natAbs := by
    have h : (h.natAbs : ℤ) < (q.natAbs : ℤ) := by
      rw [Int.natCast_natAbs, Int.natCast_natAbs, abs_of_pos hq]
      have h0 := abs_nonneg h
      omega
    exact_mod_cast h
  have hDet : a * h - k * q ≠ 0 := by
    intro hzero
    have hdiv : q ∣ a * h := ⟨k, (sub_eq_zero.mp hzero).trans (mul_comm _ _)⟩
    exact hh (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (hCoprime.dvd_of_dvd_mul_left hdiv) hsmall)
  have hDetOne : (1 : ℝ) ≤ |((a * h - k * q : ℤ) : ℝ)| := by
    have hInt : (1 : ℤ) ≤ |a * h - k * q| := by
      have hPos := abs_pos.mpr hDet
      omega
    exact_mod_cast hInt
  have hRational : 1 / (q : ℝ) ≤ |(a : ℝ) / q * (h : ℝ) - (k : ℝ)| := by
    rw [show (a : ℝ) / q * (h : ℝ) - (k : ℝ) =
        ((a * h - k * q : ℤ) : ℝ) / q by push_cast; field_simp,
      abs_div, abs_of_pos hq']
    exact div_le_div_of_nonneg_right hDetOne hq'.le
  have hhHalf : |(h : ℝ)| ≤ (q : ℝ) / 2 := by
    have h : 2 * |(h : ℝ)| ≤ (q : ℝ) := by exact_mod_cast hHalf
    linarith
  have hError : |(α - (a : ℝ) / q) * (h : ℝ)| ≤ 1 / (2 * (q : ℝ)) := by
    rw [abs_mul]
    calc
      _ ≤ (1 / (q : ℝ) ^ 2) * ((q : ℝ) / 2) :=
        mul_le_mul hApprox hhHalf (abs_nonneg _) (by positivity)
      _ = _ := by field_simp
  have hTriangle := abs_sub_abs_le_abs_sub ((a : ℝ) / q * h - k) (α * h - k)
  rw [show ((a : ℝ) / q * h - k) - (α * h - k) = -((α - (a : ℝ) / q) * h) by ring,
    abs_neg] at hTriangle
  have hSplit : 1 / (q : ℝ) = 1 / (2 * (q : ℝ)) + 1 / (2 * (q : ℝ)) := by
    field_simp
    norm_num
  linarith only [hRational, hError, hTriangle, hSplit]

/-- Label the fractional phase by its interval of length `1 / (2*q)`. -/
noncomputable def arcSpacingLabel (q : ℕ) (α : ℝ) (h : ℤ) : ℕ :=
  ⌊2 * (q : ℝ) * Int.fract (α * (h : ℝ))⌋₊

theorem arcSpacingLabel_lt {q : ℕ} (hq : 0 < q) (α : ℝ) (h : ℤ) :
    arcSpacingLabel q α h < 2 * q := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  unfold arcSpacingLabel
  apply (Nat.floor_lt (mul_nonneg (by positivity) (Int.fract_nonneg _))).2
  push_cast
  simpa only [mul_one] using mul_lt_mul_of_pos_left (Int.fract_lt_one (α * (h : ℝ)))
    (show (0 : ℝ) < 2 * q by positivity)

/-- A short frequency block occupies each fractional-phase interval at most once. -/
theorem arcSpacingLabel_injOn {q : ℕ} (hq : 0 < q) {a : ℤ} {α : ℝ} (S : Set ℤ)
    (hCoprime : IsCoprime (q : ℤ) a)
    (hApprox : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2)
    (hDiameter : ∀ x ∈ S, ∀ y ∈ S, 2 * |x - y| ≤ (q : ℤ)) :
    Set.InjOn (arcSpacingLabel q α) S := by
  intro x hx y hy heq
  by_contra hne
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  let s : ℝ := 2 * (q : ℝ) * Int.fract (α * (x : ℝ))
  let t : ℝ := 2 * (q : ℝ) * Int.fract (α * (y : ℝ))
  have hEqNat : ⌊s⌋₊ = ⌊t⌋₊ := heq
  have hEq : (⌊s⌋₊ : ℝ) = (⌊t⌋₊ : ℝ) := by exact_mod_cast hEqNat
  have hs : 0 ≤ s := mul_nonneg (by positivity) (Int.fract_nonneg _)
  have ht : 0 ≤ t := mul_nonneg (by positivity) (Int.fract_nonneg _)
  have hClose : |s - t| < 1 := abs_lt.mpr
    ⟨by linarith [Nat.floor_le hs, Nat.lt_floor_add_one t],
     by linarith [Nat.floor_le ht, Nat.lt_floor_add_one s]⟩
  change |2 * (q : ℝ) * Int.fract (α * ↑x) - 2 * (q : ℝ) * Int.fract (α * ↑y)| < 1 at hClose
  rw [← mul_sub, abs_mul, abs_of_pos (show (0 : ℝ) < 2 * q by positivity)] at hClose
  have hd : |Int.fract (α * (x : ℝ)) - Int.fract (α * (y : ℝ))| < 1 / (2 * (q : ℝ)) :=
    (lt_div_iff₀ (by positivity)).2 (by simpa only [mul_comm] using hClose)
  have hFrac : Int.fract (α * (x : ℝ)) - Int.fract (α * (y : ℝ)) =
      α * ((x - y : ℤ) : ℝ) -
        ((⌊α * (x : ℝ)⌋ - ⌊α * (y : ℝ)⌋ : ℤ) : ℝ) := by
    unfold Int.fract
    push_cast
    ring
  have hFar := rationalApprox_difference_abs_ge
    (k := ⌊α * (x : ℝ)⌋ - ⌊α * (y : ℝ)⌋) (by exact_mod_cast hq) hCoprime
    (sub_ne_zero.mpr hne) (hDiameter x hx y hy)
    (by simpa only [Int.cast_natCast] using hApprox)
  rw [← hFrac] at hFar
  exact hd.not_ge hFar

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22ArcHarmonic

open Finset

namespace B22PrimeDenseNonzeroProof

noncomputable section

/-- The geometric-sum majorant, with the value at an integral phase set to
the length of the summation interval. -/
def cappedPhaseInverse (A θ : ℝ) : ℝ :=
  let d := min (Int.fract θ) (1 - Int.fract θ)
  if d = 0 then A else min A d⁻¹

private def arcSlotWeight (q : ℕ) (A : ℝ) (j : ℕ) : ℝ :=
  if j = 0 ∨ j + 1 = 2 * q then A
  else 2 * (q : ℝ) * ((j : ℝ)⁻¹ + ((2 * q - (j + 1) : ℕ) : ℝ)⁻¹)

private theorem arcSlotWeight_nonneg (q : ℕ) {A : ℝ} (hA : 0 ≤ A) (j : ℕ) :
    0 ≤ arcSlotWeight q A j := by
  unfold arcSlotWeight
  split
  · exact hA
  · positivity

private theorem cappedPhaseInverse_le_arcSlotWeight {q : ℕ} (hq : 0 < q)
    (A α : ℝ) (h : ℤ) :
    cappedPhaseInverse A (α * (h : ℝ)) ≤ arcSlotWeight q A (arcSpacingLabel q α h) := by
  let j := arcSpacingLabel q α h
  let m := 2 * q - (j + 1)
  let z := Int.fract (α * (h : ℝ))
  let scale : ℝ := 2 * (q : ℝ)
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hScale : 0 < scale := by dsimp [scale]; positivity
  have hJ := arcSpacingLabel_lt hq α h
  change cappedPhaseInverse A (α * (h : ℝ)) ≤ arcSlotWeight q A j
  by_cases he : j = 0 ∨ j + 1 = 2 * q
  · rw [arcSlotWeight, ite_eq_left he]
    change (if min z (1 - z) = 0 then A else min A (min z (1 - z))⁻¹) ≤ A
    split
    · exact le_rfl
    · exact min_le_left _ _
  · have hj : 0 < j := Nat.pos_of_ne_zero (not_or.mp he).1
    have hm : 0 < m := by dsimp [m]; omega
    have hjR : (0 : ℝ) < j := by exact_mod_cast hj
    have hmR : (0 : ℝ) < m := by exact_mod_cast hm
    have hLow : (j : ℝ) ≤ scale * z :=
      Nat.floor_le (mul_nonneg hScale.le (Int.fract_nonneg _))
    have hHigh : scale * z < (j : ℝ) + 1 := Nat.lt_floor_add_one _
    have hLo : (j : ℝ) / scale ≤ z := (div_le_iff₀ hScale).2 (by linarith)
    have hHi : (m : ℝ) / scale ≤ 1 - z := by
      have hCast : (m : ℝ) = scale - ((j : ℝ) + 1) := by
        dsimp [m, scale]
        rw [Nat.cast_sub (Nat.succ_le_of_lt hJ)]
        push_cast
        ring
      exact (div_le_iff₀ hScale).2 (by linarith only [hCast, hHigh])
    have hz : 0 < z := (div_pos hjR hScale).trans_le hLo
    have hz' : 0 < 1 - z := (div_pos hmR hScale).trans_le hHi
    have hd : 0 < min z (1 - z) := lt_min hz hz'
    rw [arcSlotWeight, ite_eq_right he]
    change (if min z (1 - z) = 0 then A else min A (min z (1 - z))⁻¹) ≤
      scale * ((j : ℝ)⁻¹ + (m : ℝ)⁻¹)
    rw [ite_eq_right hd.ne']
    refine (min_le_right _ _).trans ?_
    rcases le_total z (1 - z) with hle | hle
    · rw [min_eq_left hle]
      calc
        _ ≤ ((j : ℝ) / scale)⁻¹ := inv_anti₀ (div_pos hjR hScale) hLo
        _ = scale * (j : ℝ)⁻¹ := by rw [inv_div, div_eq_mul_inv]
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hScale.le
    · rw [min_eq_right hle]
      calc
        _ ≤ ((m : ℝ) / scale)⁻¹ := inv_anti₀ (div_pos hmR hScale) hHi
        _ = scale * (m : ℝ)⁻¹ := by rw [inv_div, div_eq_mul_inv]
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) hScale.le

private theorem sum_arcSlotWeight (q : ℕ) (hq : 0 < q) (A : ℝ) :
    ∑ j ∈ range (2 * q), arcSlotWeight q A j =
      2 * A + 4 * (q : ℝ) * (harmonic (2 * q - 2) : ℝ) := by
  let d := 2 * q - 1
  let inner := Icc 1 (d - 1)
  have hRange : range (2 * q) = insert 0 (insert d inner) := by
    ext j
    simp only [mem_range, mem_insert, inner, mem_Icc, d]
    omega
  have hd0 : 0 < d := by dsimp [d]; omega
  have hz : 0 ∉ insert d inner := by simp [hd0.ne, inner]
  have hdin : d ∉ inner := by
    intro hd
    have h := (mem_Icc.mp hd).2
    omega
  have hLast : d + 1 = 2 * q := by dsimp [d]; omega
  have hW (j : ℕ) (hj : j ∈ inner) :
      arcSlotWeight q A j = 2 * (q : ℝ) * ((j : ℝ)⁻¹ + ((d - j : ℕ) : ℝ)⁻¹) := by
    obtain ⟨hl, hu⟩ := mem_Icc.mp hj
    have h0 : j ≠ 0 := by omega
    have hend : j + 1 ≠ 2 * q := by omega
    have hSub : 2 * q - (j + 1) = d - j := by dsimp [d]; omega
    simp only [arcSlotWeight, h0, hend, or_self, ite_false, hSub]
  have hMirror : ∑ j ∈ inner, ((d - j : ℕ) : ℝ)⁻¹ = ∑ j ∈ inner, (j : ℝ)⁻¹ := by
    refine sum_bij (fun j _ => d - j) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro j hj
      obtain ⟨hl, hu⟩ := mem_Icc.mp hj
      exact mem_Icc.mpr ⟨by omega, by omega⟩
    · intro i hi j hj heq
      have hi' := (mem_Icc.mp hi).2
      have hj' := (mem_Icc.mp hj).2
      omega
    · intro j hj
      obtain ⟨hl, hu⟩ := mem_Icc.mp hj
      exact ⟨d - j, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  have hH : (∑ j ∈ inner, (j : ℝ)⁻¹) = (harmonic (2 * q - 2) : ℝ) := by
    simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    rw [show 2 * q - 2 = d - 1 by dsimp [d]; omega]
  rw [hRange, sum_insert hz, sum_insert hdin,
    show arcSlotWeight q A 0 = A by simp [arcSlotWeight],
    show arcSlotWeight q A d = A by simp [arcSlotWeight, hLast],
    sum_congr rfl hW, ← mul_sum, sum_add_distrib, hMirror, hH]
  ring

/-- The one-block harmonic estimate used on the common deep arcs. -/
theorem cappedPhaseInverse_sum_le_of_rationalApprox {q : ℕ} (hq : 0 < q) {a : ℤ} {α A : ℝ}
    (hA : 0 ≤ A) (S : Finset ℤ) (hCoprime : IsCoprime (q : ℤ) a)
    (hApprox : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2)
    (hDiameter : ∀ x ∈ S, ∀ y ∈ S, 2 * |x - y| ≤ (q : ℤ)) :
    ∑ h ∈ S, cappedPhaseInverse A (α * (h : ℝ)) ≤
      2 * A + 4 * (q : ℝ) * (harmonic (2 * q - 2) : ℝ) := by
  let label := arcSpacingLabel q α
  have hInj := arcSpacingLabel_injOn hq (↑S : Set ℤ) hCoprime hApprox hDiameter
  have hSub : S.image label ⊆ range (2 * q) := by
    intro j hj
    obtain ⟨x, _, rfl⟩ := mem_image.mp hj
    exact mem_range.mpr (arcSpacingLabel_lt hq α x)
  calc
    _ ≤ ∑ x ∈ S, arcSlotWeight q A (label x) :=
      sum_le_sum fun x _ => cappedPhaseInverse_le_arcSlotWeight hq A α x
    _ = ∑ j ∈ S.image label, arcSlotWeight q A j :=
      (sum_image (fun _ hi _ hj h => hInj hi hj h)).symm
    _ ≤ ∑ j ∈ range (2 * q), arcSlotWeight q A j :=
      sum_le_sum_of_subset_of_nonneg hSub fun j _ _ => arcSlotWeight_nonneg q hA j
    _ = _ := sum_arcSlotWeight q hq A

/-- The two slots touching zero and one in the fractional-part grid. -/
abbrev arcEndpointSlot (q : ℕ) (α : ℝ) (x : ℤ) : Prop :=
  arcSpacingLabel q α x = 0 ∨ arcSpacingLabel q α x + 1 = 2 * q

/-- Each endpoint slot contains at most one row in a single rational block. -/
theorem arcEndpointSlot_count_le_of_rationalApprox {q : ℕ} (hq : 0 < q)
    {a : ℤ} {α : ℝ} (S : Finset ℤ) (hCoprime : IsCoprime (q : ℤ) a)
    (hApprox : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2)
    (hDiameter : ∀ x ∈ S, ∀ y ∈ S, 2 * |x - y| ≤ (q : ℤ)) :
    (S.filter (arcEndpointSlot q α)).card ≤ 2 := by
  let T := S.filter (arcEndpointSlot q α)
  let label := arcSpacingLabel q α
  have hInj := arcSpacingLabel_injOn hq (↑S : Set ℤ) hCoprime hApprox hDiameter
  have hSub : T.image label ⊆ ({0, 2 * q - 1} : Finset ℕ) := by
    intro j hj
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hj
    obtain h | h := (mem_filter.mp hx).2
    · exact mem_insert.mpr (Or.inl h)
    · exact mem_insert.mpr (Or.inr (mem_singleton.mpr (by change arcSpacingLabel q α x = 2 * q - 1; omega)))
  calc
    _ = (T.image label).card :=
      (card_image_of_injOn (fun _ hx _ hy h => hInj (mem_filter.mp hx).1 (mem_filter.mp hy).1 h)).symm
    _ ≤ ({0, 2 * q - 1} : Finset ℕ).card := card_le_card hSub
    _ ≤ 2 := by simpa only [card_singleton] using (card_insert_le (s := {2 * q - 1}) (a := 0))

/-- Off the two endpoint slots, the reciprocal-phase budget is independent
of the original length cutoff. -/
theorem cappedPhaseInverse_sum_away_le_of_rationalApprox {q : ℕ} (hq : 0 < q)
    {a : ℤ} {α A : ℝ} (S : Finset ℤ) (hCoprime : IsCoprime (q : ℤ) a)
    (hApprox : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2)
    (hDiameter : ∀ x ∈ S, ∀ y ∈ S, 2 * |x - y| ≤ (q : ℤ)) :
    (∑ x ∈ S.filter (fun x => ¬arcEndpointSlot q α x), cappedPhaseInverse A (α * (x : ℝ))) ≤
      4 * (q : ℝ) * (harmonic (2 * q - 2) : ℝ) := by
  let T := S.filter (fun x => ¬arcEndpointSlot q α x)
  let label := arcSpacingLabel q α
  have hInj := arcSpacingLabel_injOn hq (↑S : Set ℤ) hCoprime hApprox hDiameter
  have hSub : T.image label ⊆ range (2 * q) := by
    intro j hj
    obtain ⟨x, _, rfl⟩ := mem_image.mp hj
    exact mem_range.mpr (arcSpacingLabel_lt hq α x)
  calc
    _ ≤ ∑ x ∈ T, arcSlotWeight q 0 (label x) := by
      refine sum_le_sum fun x hx => ?_
      have hOff := (mem_filter.mp hx).2
      have hMajor := cappedPhaseInverse_le_arcSlotWeight hq A α x
      simpa only [label, arcSlotWeight, ite_eq_right hOff] using hMajor
    _ = ∑ j ∈ T.image label, arcSlotWeight q 0 j :=
      (sum_image (fun _ hx _ hy h => hInj (mem_filter.mp hx).1 (mem_filter.mp hy).1 h)).symm
    _ ≤ ∑ j ∈ range (2 * q), arcSlotWeight q 0 j :=
      sum_le_sum_of_subset_of_nonneg hSub fun j _ _ => arcSlotWeight_nonneg q le_rfl j
    _ = _ := by simpa only [mul_zero, zero_add] using sum_arcSlotWeight q hq 0

end

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.Kernel

open Finset MeasureTheory

namespace B22PrimeDenseNonzeroProof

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

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22ArcGeometric

open Finset

namespace B22PrimeDenseNonzeroProof

noncomputable section

private theorem norm_phase_eq_one (θ : ℝ) : ‖phase θ‖ = 1 := by
  simp [phase, Complex.norm_exp]

theorem phase_intCast (k : ℤ) : phase (k : ℝ) = 1 := by
  unfold phase
  rw [show ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I =
    (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring,
    Complex.exp_int_mul_two_pi_mul_I]

private theorem phase_fract (θ : ℝ) : phase θ = phase (Int.fract θ) := by
  have hθ : (⌊θ⌋ : ℝ) + Int.fract θ = θ := by unfold Int.fract; ring
  calc
    _ = phase ((⌊θ⌋ : ℝ) + Int.fract θ) := congrArg phase hθ.symm
    _ = _ := by rw [← phase_add, phase_intCast, one_mul]

private theorem phase_chord_lower (θ : ℝ) :
    4 * min (Int.fract θ) (1 - Int.fract θ) ≤ ‖phase θ - 1‖ := by
  let z := Int.fract θ
  let d := min z (1 - z)
  have hz : 0 ≤ z := Int.fract_nonneg _
  have hz' : z < 1 := Int.fract_lt_one _
  have hd : 0 ≤ d := le_min hz (by linarith)
  have hd' : d ≤ 1 / 2 := by
    have h1 : d ≤ z := min_le_left _ _
    have h2 : d ≤ 1 - z := min_le_right _ _
    linarith only [h1, h2]
  have hp : Real.pi * d ≤ Real.pi / 2 := by
    simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hd' Real.pi_pos.le
  have hSin : 2 * d ≤ Real.sin (Real.pi * d) := by
    calc
      _ = 2 / Real.pi * (Real.pi * d) := by field_simp [Real.pi_ne_zero]
      _ ≤ _ := Real.mul_le_sin (mul_nonneg Real.pi_pos.le hd) hp
  have hSymm : Real.sin (Real.pi * z) = Real.sin (Real.pi * d) := by
    rcases le_total z (1 - z) with hzL | hzR
    · simp only [d, min_eq_left hzL]
    · rw [show d = 1 - z from min_eq_right hzR, mul_sub, mul_one, Real.sin_pi_sub]
  have hPhase : phase z = Complex.exp (Complex.I * ((2 * Real.pi * z : ℝ) : ℂ)) := by
    unfold phase
    rw [mul_comm]
  have hSin0 : 0 ≤ Real.sin (Real.pi * d) := by linarith only [hSin, hd]
  change 4 * d ≤ ‖phase θ - 1‖
  rw [phase_fract, show Int.fract θ = z from rfl, hPhase, Complex.norm_exp_I_mul_ofReal_sub_one,
    show (2 * Real.pi * z) / 2 = Real.pi * z by ring, hSymm, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (by norm_num) hSin0)]
  linarith only [hSin]

/-- A genuine phase sum on an interval is controlled by its capped reciprocal
distance from the integers. -/
theorem norm_phase_Ico_sum_le_cappedInverse (a b : ℕ) (hab : a ≤ b) (θ : ℝ) :
    ‖∑ j ∈ Ico a b, phase ((j : ℝ) * θ)‖ ≤ cappedPhaseInverse (↑(b - a) : ℝ) θ := by
  let z := phase θ
  let G := ∑ j ∈ Ico a b, z ^ j
  let d := min (Int.fract θ) (1 - Int.fract θ)
  have hz : ‖z‖ = 1 := norm_phase_eq_one θ
  have hPow (j : ℕ) : phase ((j : ℝ) * θ) = z ^ j := by
    induction j with
    | zero => simp [phase]
    | succ j ih => rw [Nat.cast_succ, add_mul, ← phase_add, ih, one_mul, pow_succ]
  simp_rw [hPow]
  change ‖G‖ ≤ if d = 0 then (↑(b - a) : ℝ) else min (↑(b - a) : ℝ) d⁻¹
  have hLength : ‖G‖ ≤ (↑(b - a) : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    simp [norm_pow, hz, Nat.card_Ico]
  by_cases hd : d = 0
  · simpa only [hd, ite_true] using hLength
  · have hd0 : 0 < d := lt_of_le_of_ne
      (le_min (Int.fract_nonneg _) (sub_nonneg.mpr (Int.fract_lt_one θ).le)) (fun h => hd h.symm)
    rw [ite_eq_right hd]
    refine le_min hLength ?_
    have hGeo : ‖G‖ * ‖z - 1‖ ≤ 2 := by
      dsimp only [G]
      rw [← norm_mul, geom_sum_Ico_mul _ hab]
      exact (norm_sub_le _ _).trans_eq (by simp [norm_pow, hz]; norm_num)
    have hChord : 4 * d ≤ ‖z - 1‖ := phase_chord_lower θ
    have hMult := (mul_le_mul_of_nonneg_left hChord (norm_nonneg G)).trans hGeo
    rw [← one_div]
    exact (le_div_iff₀ hd0).2 (by linarith only [hMult])

end

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22PrimeLiftIntegral

open Finset MeasureTheory
open scoped Classical

namespace B22PrimeDenseNonzeroProof

noncomputable section

private theorem continuous_circle_phase : Continuous phase := by
  unfold phase
  fun_prop

theorem norm_circle_phase (x : ℝ) : ‖phase x‖ = 1 := by
  simp [phase, Complex.norm_exp]

/-- The target phase makes a complete set of prime lift indices sum to zero
whenever the lift modulus does not divide the target. -/
theorem sum_phase_lift_eq_zero {n r : ℕ} (hr : 0 < r) (hNot : ¬r ∣ n) :
    ∑ j ∈ range r, phase (-(n : ℝ) * (j : ℝ) / r) = 0 := by
  let t : ℝ := -(n : ℝ) / r
  let z := phase t
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hPower (j : ℕ) : phase ((j : ℝ) * t) = z ^ j := by
    induction j with
    | zero => simp [phase]
    | succ j hi => rw [Nat.cast_succ, add_mul, one_mul, ← phase_add, hi, pow_succ]
  have hz : z ^ r = 1 := by
    rw [← hPower]
    have h : (r : ℝ) * t = ((-(n : ℤ) : ℤ) : ℝ) := by
      dsimp only [t]
      push_cast
      field_simp [hrR.ne']
    rw [h, phase_intCast]
  have hne : z ≠ 1 := by
    intro hz1
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hz1
    have hI : ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I =
        ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I :=
      hk.trans (by push_cast; ring)
    have hReal := Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero hI)
    have hArg : t = (k : ℝ) :=
      mul_left_cancel₀ (show (2 * Real.pi : ℝ) ≠ 0 by positivity) hReal
    have hT : -(n : ℝ) = (k : ℝ) * r := (div_eq_iff hrR.ne').mp hArg
    have hInt : (n : ℤ) = (r : ℤ) * (-k) := by
      exact_mod_cast (show (n : ℝ) = (r : ℝ) * (-(k : ℝ)) by nlinarith only [hT])
    exact hNot (Int.natCast_dvd_natCast.mp ⟨-k, hInt⟩)
  have hProd : (∑ j ∈ range r, z ^ j) * (z - 1) = 0 := by
    rw [geom_sum_mul, hz, sub_self]
  calc
    _ = ∑ j ∈ range r, z ^ j := by
      refine sum_congr rfl fun j _ => ?_
      rw [← hPower]
      congr 1
      dsimp only [t]
      ring
    _ = 0 := (mul_eq_zero.mp hProd).resolve_right (sub_ne_zero.mpr hne)

/-- The signed sum of the indicators at the lifts of one parameter. -/
def signedLiftMask (A : Set ℝ) (n r : ℕ) (u : ℝ) : ℂ :=
  ∑ j ∈ range r, if (u + (j : ℝ)) / r ∈ A then phase (-(n : ℝ) * (j : ℝ) / r) else 0

private def liftTerm (A : Set ℝ) (n r : ℕ) (F : ℝ → ℂ) (j : ℕ) : ℝ → ℂ :=
  ((fun u : ℝ => (u + (j : ℝ)) / r) ⁻¹' A).indicator fun u =>
    F u * phase (-(n : ℝ) * u / r) * phase (-(n : ℝ) * (j : ℝ) / r)

private theorem intervalIntegrable_liftTerm (A : Set ℝ) (n r : ℕ) (F : ℝ → ℂ) (j : ℕ)
    (hA : MeasurableSet A) (hF : Continuous F) :
    IntervalIntegrable (liftTerm A n r F j) volume 0 1 := by
  have hP := continuous_circle_phase.comp (show Continuous (fun u : ℝ => -(n : ℝ) * u / r) by fun_prop)
  have hC := (hF.mul hP).mul (continuous_const (y := phase (-(n : ℝ) * (j : ℝ) / r)))
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2
    (hC.integrableOn_Ioc.indicator (hA.preimage (by fun_prop)))

private theorem sum_liftTerm_eq (A : Set ℝ) (n r : ℕ) (F : ℝ → ℂ) (u : ℝ) :
    (∑ j ∈ range r, liftTerm A n r F j u) = F u * phase (-(n : ℝ) * u / r) * signedLiftMask A n r u := by
  unfold signedLiftMask
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : (u + (j : ℝ)) / r ∈ A <;> simp [liftTerm, h]

/-- Exact lift substitution for a one-periodic factor with the fixed target phase. -/
theorem integral_signedLiftMask_eq (A : Set ℝ) (n r : ℕ) (F : ℝ → ℂ) (hr : 0 < r)
    (hA : MeasurableSet A) (hF : Continuous F) (hPeriod : ∀ u : ℝ, ∀ j : ℕ, F (u + j) = F u) :
    (∫ x in 0..1, A.indicator (fun t => F ((r : ℝ) * t) * phase (-(n : ℝ) * t)) x) =
      ((r : ℝ)⁻¹) •
        ∫ u in 0..1, F u * phase (-(n : ℝ) * u / r) * signedLiftMask A n r u := by
  let f := A.indicator (fun t => F ((r : ℝ) * t) * phase (-(n : ℝ) * t))
  let cut (j : ℕ) : ℝ := (j : ℝ) / r
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hC : Continuous (fun t : ℝ => F ((r : ℝ) * t) * phase (-(n : ℝ) * t)) :=
    (hF.comp (by fun_prop)).mul (continuous_circle_phase.comp (by fun_prop))
  have hAlong (j : ℕ) (_ : j < r) : IntervalIntegrable f volume (cut j) (cut (j + 1)) := by
    have hOrder : cut j ≤ cut (j + 1) := by
      dsimp only [cut]
      gcongr
      omega
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hOrder).2 (hC.integrableOn_Ioc.indicator hA)
  have hSum := (intervalIntegral.sum_integral_adjacent_intervals (f := f) hAlong).symm
  have hStart : cut 0 = 0 := by simp [cut]
  have hEnd : cut r = 1 := by simp [cut, hrR.ne']
  rw [hStart, hEnd] at hSum
  have hChange (j : ℕ) : (∫ x in cut j..cut (j + 1), f x) =
      ((r : ℝ)⁻¹) • ∫ u in 0..1, liftTerm A n r F j u := by
    have hCuts : cut (j + 1) = (j : ℝ) / r + (1 : ℝ) / r := by
      simp [cut, Nat.cast_add, add_div]
    rw [hCuts]
    calc
      _ = ((r : ℝ)⁻¹) • ∫ u in 0..1, f ((j : ℝ) / r + u / r) := by
        simpa only [cut, zero_div, add_zero] using
          (intervalIntegral.inv_smul_integral_comp_add_div (a := 0) (b := 1) f (r : ℝ)
            ((j : ℝ) / r)).symm
      _ = _ := by
        congr 1
        apply intervalIntegral.integral_congr
        intro u _
        change f ((j : ℝ) / r + u / r) = liftTerm A n r F j u
        rw [show (j : ℝ) / r + u / r = (u + (j : ℝ)) / r by rw [← add_div, add_comm]]
        have hShift : F ((r : ℝ) * ((u + (j : ℝ)) / r)) = F u := by
          rw [show (r : ℝ) * ((u + (j : ℝ)) / r) = u + (j : ℝ) by field_simp [hrR.ne'], hPeriod]
        have hPhase : phase (-(n : ℝ) * ((u + (j : ℝ)) / r)) =
            phase (-(n : ℝ) * u / r) * phase (-(n : ℝ) * (j : ℝ) / r) := by
          rw [phase_add]
          congr 1
          ring
        by_cases h : (u + (j : ℝ)) / r ∈ A
        · simp only [f, liftTerm, Set.indicator_apply, Set.mem_preimage, h, ite_true, hShift, hPhase, mul_assoc]
        · simp only [f, liftTerm, Set.indicator_apply, Set.mem_preimage, h, ite_false]
  rw [hSum]
  simp_rw [hChange]
  rw [← smul_sum, ← intervalIntegral.integral_finsetSum]
  · congr 1
    exact intervalIntegral.integral_congr (fun u _ => sum_liftTerm_eq A n r F u)
  · exact fun j _ => intervalIntegrable_liftTerm A n r F j hA hF

/-- A uniform bound on the signed mask controls the original fixed target
integral, without changing the periodic factor. -/
theorem norm_integral_signedLiftMask_le (A : Set ℝ) (n r : ℕ) (F : ℝ → ℂ) (hr : 0 < r)
    (hA : MeasurableSet A) (hF : Continuous F) (hPeriod : ∀ u : ℝ, ∀ j : ℕ, F (u + j) = F u)
    (K : ℝ) (hBound : ∀ u ∈ Set.Icc (0 : ℝ) 1, ‖signedLiftMask A n r u‖ ≤ K) :
    ‖∫ x in 0..1, A.indicator (fun t => F ((r : ℝ) * t) * phase (-(n : ℝ) * t)) x‖ ≤
      (K / (r : ℝ)) * ∫ u in 0..1, ‖F u‖ := by
  let G (u : ℝ) := F u * phase (-(n : ℝ) * u / r) * signedLiftMask A n r u
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hG : IntervalIntegrable G volume 0 1 := by
    have h := IntervalIntegrable.sum (range r)
      (fun j _ => intervalIntegrable_liftTerm A n r F j hA hF)
    convert h using 1
    ext u
    rw [Finset.sum_apply, sum_liftTerm_eq]
  have hR : IntervalIntegrable (fun u => K * ‖F u‖) volume 0 1 :=
    (hF.norm.intervalIntegrable 0 1).const_mul K
  rw [integral_signedLiftMask_eq A n r F hr hA hF hPeriod, norm_smul]
  have hInv : ‖(r : ℝ)⁻¹‖ = (r : ℝ)⁻¹ := Real.norm_of_nonneg (inv_nonneg.mpr hrR.le)
  rw [hInv]
  change (r : ℝ)⁻¹ * ‖∫ u in 0..1, G u‖ ≤ _
  calc
    _ ≤ (r : ℝ)⁻¹ * ∫ u in 0..1, ‖G u‖ :=
      mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_integral_norm zero_le_one)
        (inv_nonneg.mpr hrR.le)
    _ ≤ (r : ℝ)⁻¹ * ∫ u in 0..1, K * ‖F u‖ := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hrR.le)
      refine intervalIntegral.integral_mono_on zero_le_one hG.norm hR fun u hu => ?_
      dsimp only [G]
      rw [norm_mul, norm_mul, norm_circle_phase, mul_one, mul_comm K]
      exact mul_le_mul_of_nonneg_left (hBound u hu) (norm_nonneg _)
    _ = _ := by rw [intervalIntegral.integral_const_mul]; ring

end

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22FejerWeights

open Finset MeasureTheory
open scoped Classical

namespace B22PrimeDenseNonzeroProof

noncomputable section

private def fejerIndexPairs (N : ℕ) : Finset (ℕ × ℕ) := range (N + 1) ×ˢ range (N + 1)

private def fejerDifference (p : ℕ × ℕ) : ℤ := (p.1 : ℤ) - p.2

/-- The Fourier coefficient of the normalized Fejér kernel with support
in the integer interval from `-N` to `N`. -/
def fejerWeight (N : ℕ) (h : ℤ) : ℝ :=
  ((fejerIndexPairs N).filter (fun p => fejerDifference p = h)).card / ((N : ℝ) + 1)

theorem fejerWeight_zero (N : ℕ) : fejerWeight N 0 = 1 := by
  have hDiag : (fejerIndexPairs N).filter (fun p => fejerDifference p = 0) =
      (range (N + 1)).image (fun i => (i, i)) := by
    ext p
    rcases p with ⟨a, b⟩
    simp only [fejerIndexPairs, fejerDifference, mem_filter, mem_product, mem_range, mem_image,
      Prod.mk.injEq, sub_eq_zero, Int.natCast_inj]
    constructor
    · rintro ⟨⟨ha, _⟩, rfl⟩
      exact ⟨_, ha, rfl, rfl⟩
    · rintro ⟨i, hi, rfl, rfl⟩
      exact ⟨⟨hi, hi⟩, rfl⟩
  have hInj : Function.Injective (fun i : ℕ => (i, i)) :=
    fun _ _ h => congrArg Prod.fst h
  rw [fejerWeight, hDiag, card_image_of_injective _ hInj, card_range, Nat.cast_add, Nat.cast_one]
  exact div_self (by positivity)

theorem fejerWeight_eq_zero_of_not_mem {N : ℕ} {h : ℤ}
    (hout : h ∉ Icc (-(N : ℤ)) (N : ℤ)) : fejerWeight N h = 0 := by
  have hEmpty : (fejerIndexPairs N).filter (fun p => fejerDifference p = h) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    simp only [fejerIndexPairs, mem_filter, mem_product, mem_range] at hp
    obtain ⟨⟨ha, hb⟩, he⟩ := hp
    unfold fejerDifference at he
    exact hout (mem_Icc.mpr ⟨by omega, by omega⟩)
  simp [fejerWeight, hEmpty]

theorem fejerWeight_nonneg (N : ℕ) (h : ℤ) : 0 ≤ fejerWeight N h := by
  unfold fejerWeight
  positivity

theorem fejerWeight_le_one (N : ℕ) (h : ℤ) : fejerWeight N h ≤ 1 := by
  have hCard : ((fejerIndexPairs N).filter (fun p => fejerDifference p = h)).card ≤ N + 1 := by
    rw [← card_range (N + 1)]
    refine card_le_card_of_injOn Prod.fst ?_ ?_
    · exact fun p hp => (mem_product.mp (mem_filter.mp hp).1).1
    · intro p hp q hq heq
      have hp' : p ∈ (fejerIndexPairs N).filter (fun p => fejerDifference p = h) := hp
      have hq' : q ∈ (fejerIndexPairs N).filter (fun p => fejerDifference p = h) := hq
      have ht := (mem_filter.mp hp').2
      have hu := (mem_filter.mp hq').2
      unfold fejerDifference at ht hu
      exact Prod.ext heq (by omega)
  exact (div_le_one (by positivity)).2 (by exact_mod_cast hCard)

/-- The normalized square of the geometric trigonometric sum. -/
def fejerWave (N : ℕ) (t : ℝ) : ℂ :=
  (((N : ℝ) + 1 : ℝ) : ℂ)⁻¹ *
    ((∑ j ∈ range (N + 1), mode (j : ℤ) t) *
      starRingEnd ℂ (∑ j ∈ range (N + 1), mode (j : ℤ) t))

theorem continuous_fejerWave (N : ℕ) : Continuous (fejerWave N) := by
  unfold fejerWave mode phase
  fun_prop

private theorem mode_conj_eq (h : ℤ) (t : ℝ) : starRingEnd ℂ (mode h t) = mode (-h) t := by
  unfold mode phase
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, Int.cast_neg]
  push_cast
  congr 1
  ring

private theorem mode_mul_mode (h k : ℤ) (t : ℝ) : mode h t * mode k t = mode (h + k) t := by
  rw [mode, mode, mode, phase_add, Int.cast_add, add_mul]

theorem fejerWave_eq_sum_modes (N : ℕ) (t : ℝ) :
    fejerWave N t = ∑ h ∈ Icc (-(N : ℤ)) (N : ℤ), (fejerWeight N h : ℂ) * mode h t := by
  let S := fejerIndexPairs N
  let M := Icc (-(N : ℤ)) (N : ℤ)
  let D := (((N : ℝ) + 1 : ℝ) : ℂ)⁻¹
  let f (p : ℕ × ℕ) := mode (fejerDifference p) t
  have hMap (p : ℕ × ℕ) (hp : p ∈ S) : fejerDifference p ∈ M := by
    obtain ⟨ha, hb⟩ := mem_product.mp hp
    have h1 := mem_range.mp ha
    have h2 := mem_range.mp hb
    exact mem_Icc.mpr ⟨by unfold fejerDifference; omega, by unfold fejerDifference; omega⟩
  calc
    _ = D * ∑ p ∈ S, f p := by
      dsimp only [fejerWave, S, fejerIndexPairs]
      rw [map_sum, sum_mul_sum, sum_product]
      simp only [f, D, mode_conj_eq, mode_mul_mode, fejerDifference, sub_eq_add_neg]
    _ = D * ∑ h ∈ M, ∑ p ∈ S.filter (fun p => fejerDifference p = h), f p := by
      rw [sum_fiberwise_of_maps_to hMap f]
    _ = _ := by
      rw [mul_sum]
      refine sum_congr rfl fun h _ => ?_
      have hTerm (p : ℕ × ℕ) (hp : p ∈ S.filter (fun p => fejerDifference p = h)) :
          f p = mode h t := congrArg (fun z => mode z t) (mem_filter.mp hp).2
      rw [sum_congr rfl hTerm, sum_const, nsmul_eq_mul]
      simp only [D, S, fejerWeight, div_eq_mul_inv, Complex.ofReal_mul, Complex.ofReal_natCast,
        Complex.ofReal_inv, Complex.ofReal_add, Complex.ofReal_one]
      ring

/-- Integrate the normalized finite geometric square over a measurable mask
without changing the angular kernel of the original modes. -/
theorem fejer_weighted_kernel_eq_integral {S : Set ℝ} (hS : MeasurableSet S) (N : ℕ) :
    (∑ h ∈ Icc (-(N : ℤ)) (N : ℤ), (fejerWeight N h : ℂ) * kernel S h) =
      ∫ t in (0 : ℝ)..1, S.indicator (fejerWave N) t := by
  let f (h : ℤ) (t : ℝ) := (fejerWeight N h : ℂ) * S.indicator (mode h) t
  have hInt (h : ℤ) : IntervalIntegrable (f h) volume 0 1 :=
    (kernel_integrable _ hS _).const_mul _
  calc
    _ = ∑ h ∈ Icc (-(N : ℤ)) (N : ℤ), ∫ t in (0 : ℝ)..1, f h t := by
      simp only [f, intervalIntegral.integral_const_mul, kernel]
    _ = ∫ t in (0 : ℝ)..1, ∑ h ∈ Icc (-(N : ℤ)) (N : ℤ), f h t := by
      rw [intervalIntegral.integral_finsetSum (fun h _ => hInt h)]
    _ = _ := by
      apply intervalIntegral.integral_congr
      intro t _
      by_cases h : t ∈ S
      · simp only [f, Set.indicator_of_mem h, fejerWave_eq_sum_modes]
      · simp [f, h]

theorem norm_fejerWave_le_inverse_squares (N : ℕ) {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    ‖fejerWave N t‖ ≤ ((N : ℝ) + 1)⁻¹ * ((t ^ 2)⁻¹ + ((1 - t) ^ 2)⁻¹) := by
  let G := ∑ j ∈ range (N + 1), mode (j : ℤ) t
  let d := min t (1 - t)
  have hd : 0 < d := lt_min ht (sub_pos.mpr ht1)
  have hBound : ‖G‖ ≤ d⁻¹ := by
    have hGeo := norm_phase_Ico_sum_le_cappedInverse 0 (N + 1) (Nat.zero_le _) t
    rw [Nat.Ico_zero_eq_range, cappedPhaseInverse, Int.fract_eq_self.mpr ⟨ht.le, ht1⟩] at hGeo
    simp only [show min t (1 - t) ≠ 0 from hd.ne', ite_false] at hGeo
    exact (by simpa only [G, mode, Int.cast_natCast] using hGeo.trans (min_le_right _ _))
  have hNorm : ‖fejerWave N t‖ = ((N : ℝ) + 1)⁻¹ * ‖G‖ ^ 2 := by
    unfold fejerWave
    rw [norm_mul, norm_mul, norm_inv]
    change ‖(((N : ℝ) + 1 : ℝ) : ℂ)‖⁻¹ * (‖G‖ * ‖star G‖) = _
    rw [norm_star]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    simp only [G, pow_two]
  have hD : (d⁻¹) ^ 2 ≤ (t ^ 2)⁻¹ + ((1 - t) ^ 2)⁻¹ := by
    simp only [inv_pow]
    rcases le_total t (1 - t) with h | h
    · rw [show d = t from min_eq_left h]
      exact le_add_of_nonneg_right (by positivity)
    · rw [show d = 1 - t from min_eq_right h]
      exact le_add_of_nonneg_left (show 0 ≤ (t ^ 2)⁻¹ by positivity)
  rw [hNorm]
  exact mul_le_mul_of_nonneg_left
    ((pow_le_pow_left₀ (norm_nonneg G) hBound 2).trans hD) (by positivity)

end

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22FejerArcTail

open Finset MeasureTheory
open scoped Classical

namespace B22PrimeDenseNonzeroProof

noncomputable section

private def clippedInverseSquare (w x : ℝ) : ℝ := ((max w x) ^ 2)⁻¹

private theorem clippedInverseSquare_nonneg (w x : ℝ) : 0 ≤ clippedInverseSquare w x :=
  inv_nonneg.mpr (sq_nonneg _)

private theorem continuous_clippedInverseSquare {w : ℝ} (hw : 0 < w) :
    Continuous (clippedInverseSquare w) := by
  unfold clippedInverseSquare
  exact ((continuous_const.max continuous_id).pow 2).inv₀ (fun x =>
    pow_ne_zero 2 (ne_of_gt (hw.trans_le (le_max_left w x))))

private theorem integral_clippedInverseSquare_le {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) :
    (∫ x in (0 : ℝ)..1, clippedInverseSquare w x) ≤ 2 * w⁻¹ := by
  have hCont := continuous_clippedInverseSquare hw
  have hLower : (∫ x in (0 : ℝ)..w, clippedInverseSquare w x) = w⁻¹ := by
    calc
      _ = ∫ _ in (0 : ℝ)..w, (w ^ 2)⁻¹ := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_le hw.le] at ht
        change ((max w t) ^ 2)⁻¹ = _
        rw [max_eq_left ht.2]
      _ = _ := by
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
        field_simp [hw.ne']
  have hUpper : (∫ x in w..(1 : ℝ), clippedInverseSquare w x) = w⁻¹ - 1 := by
    have hZero : (0 : ℝ) ∉ Set.uIcc w 1 := by
      rw [Set.uIcc_of_le hw1]
      exact fun h => hw.not_ge h.1
    calc
      _ = ∫ x in w..(1 : ℝ), x ^ (-2 : ℤ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_le hw1] at ht
        change ((max w t) ^ 2)⁻¹ = _
        rw [max_eq_right ht.1]
        norm_num [zpow_neg]
      _ = _ := by
        rw [integral_zpow (Or.inr ⟨by norm_num, hZero⟩)]
        norm_num [zpow_neg]
        ring
  rw [← intervalIntegral.integral_add_adjacent_intervals (hCont.intervalIntegrable 0 w)
    (hCont.intervalIntegrable w 1), hLower, hUpper]
  linarith only []

private def fejerEnvelope (w t : ℝ) : ℝ :=
  clippedInverseSquare w (Int.fract t) + clippedInverseSquare w (1 - Int.fract t)

private theorem fejerEnvelope_periodic (w : ℝ) : Function.Periodic (fejerEnvelope w) 1 := by
  intro t
  simp only [fejerEnvelope, Int.fract_add_one]

private theorem fejerEnvelope_eq_on_unit (w : ℝ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    fejerEnvelope w t = clippedInverseSquare w t + clippedInverseSquare w (1 - t) := by
  rcases lt_or_eq_of_le ht.2 with h | rfl
  · rw [fejerEnvelope, Int.fract_eq_self.mpr ⟨ht.1, h⟩]
  · have hOne : Int.fract (1 : ℝ) = 0 := by simp
    simp [fejerEnvelope, hOne, add_comm]

private theorem fejerEnvelope_intervalIntegrable {w : ℝ} (hw : 0 < w) (a b : ℝ) :
    IntervalIntegrable (fejerEnvelope w) volume a b := by
  have hC := continuous_clippedInverseSquare hw
  have hC' : Continuous (fun x : ℝ => clippedInverseSquare w (1 - x)) :=
    hC.comp (continuous_const.sub continuous_id)
  have hSum := (hC.add hC').intervalIntegrable (μ := volume) 0 1
  have h01 : IntervalIntegrable (fejerEnvelope w) volume 0 1 := by
    refine hSum.congr fun t ht => ?_
    rw [Set.uIoc_of_le zero_le_one] at ht
    exact (fejerEnvelope_eq_on_unit w (Set.Ioc_subset_Icc_self ht)).symm
  exact (fejerEnvelope_periodic w).intervalIntegrable₀ one_ne_zero h01 a b

private theorem fejerEnvelope_integral_le {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) :
    (∫ t in (0 : ℝ)..1, fejerEnvelope w t) ≤ 4 * w⁻¹ := by
  have hC := continuous_clippedInverseSquare hw
  have hC' : Continuous (fun x : ℝ => clippedInverseSquare w (1 - x)) :=
    hC.comp (continuous_const.sub continuous_id)
  have hEq : (∫ t in (0 : ℝ)..1, fejerEnvelope w t) =
      ∫ t in (0 : ℝ)..1, (clippedInverseSquare w t + clippedInverseSquare w (1 - t)) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    exact fejerEnvelope_eq_on_unit w ht
  rw [hEq, intervalIntegral.integral_add (hC.intervalIntegrable 0 1) (hC'.intervalIntegrable 0 1),
    intervalIntegral.integral_comp_sub_left (clippedInverseSquare w) 1, sub_self, sub_zero]
  linarith only [integral_clippedInverseSquare_le hw hw1]

theorem fejerWave_eq_fract (N : ℕ) (x : ℝ) :
    fejerWave N x = fejerWave N (Int.fract x) := by
  rw [fejerWave_eq_sum_modes, fejerWave_eq_sum_modes]
  refine sum_congr rfl fun h _ => ?_
  have hx : Int.fract x + (⌊x⌋ : ℝ) = x := by unfold Int.fract; ring
  have hMode : mode h x = mode h (Int.fract x) := by
    calc
      mode h x = mode h (Int.fract x + (⌊x⌋ : ℝ)) := congrArg (mode h) hx.symm
      _ = _ := by
        unfold mode
        rw [mul_add, ← phase_add, show (h : ℝ) * (⌊x⌋ : ℝ) =
          ((h * ⌊x⌋ : ℤ) : ℝ) by push_cast; rfl, phase_intCast, mul_one]
  rw [hMode]

private theorem integral_fejerEnvelope_dilation {w : ℝ} (hw : 0 < w) {d : ℕ} (hd : 0 < d) (β : ℝ) :
    (∫ t in (0 : ℝ)..1, fejerEnvelope w ((d : ℝ) * t - β)) =
      ∫ t in (0 : ℝ)..1, fejerEnvelope w t := by
  let f := fejerEnvelope w
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hPeriod := fejerEnvelope_periodic w
  have hCycles := hPeriod.intervalIntegral_add_zsmul_eq (d : ℤ) (-β)
    (fun a b => fejerEnvelope_intervalIntegrable hw a b)
  have hRange : (∫ t in -β..(d : ℝ) - β, f t) = (d : ℝ) * ∫ t in (0 : ℝ)..1, f t := by
    have hEnd : (d : ℝ) - β = -β + (d : ℤ) • (1 : ℝ) := by
      simp only [zsmul_eq_mul, Int.cast_natCast, mul_one]
      ring
    rw [hEnd]
    change (∫ t in -β..-β + (d : ℤ) • (1 : ℝ), fejerEnvelope w t) = _
    rw [hCycles, hPeriod.intervalIntegral_add_eq (-β) 0, zero_add]
    simp [zsmul_eq_mul, f]
  rw [intervalIntegral.integral_comp_mul_sub _ hdR.ne', mul_zero, mul_one, zero_sub, hRange, smul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ hdR.ne', one_mul]

/-- A periodic Fejér wave with an arbitrary integer target phase has small
integral over a mask that avoids all its translated peaks. -/
theorem norm_masked_fejerWave_integral_le {S : Set ℝ} (hS : MeasurableSet S)
    (N : ℕ) {d : ℕ} (hd : 0 < d) (r : ℤ) (β : ℝ) {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hGap : ∀ t ∈ Set.Icc (0 : ℝ) 1, t ∈ S →
      w ≤ Int.fract ((d : ℝ) * t - β) ∧ Int.fract ((d : ℝ) * t - β) ≤ 1 - w) :
    ‖∫ t in (0 : ℝ)..1, S.indicator (fun y => mode r y * fejerWave N ((d : ℝ) * y - β)) t‖ ≤
      4 / (((N : ℝ) + 1) * w) := by
  let f := S.indicator (fun y => mode r y * fejerWave N ((d : ℝ) * y - β))
  let c := ((N : ℝ) + 1)⁻¹
  let E := fejerEnvelope w
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  have hWave := continuous_fejerWave N
  have hCont : Continuous (fun y : ℝ => mode r y * fejerWave N ((d : ℝ) * y - β)) := by
    unfold mode phase
    fun_prop
  have hf : IntervalIntegrable f volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2
      ((hCont.integrableOn_Ioc).indicator hS)
  have hPart : IntervalIntegrable (fun x => E (x - β)) volume 0 (d : ℝ) := by
    have h := (fejerEnvelope_intervalIntegrable hw (-β) ((d : ℝ) - β)).comp_sub_right β
    simpa [E] using h
  have hAll : IntervalIntegrable (fun x => E ((d : ℝ) * x - β)) volume 0 1 := by
    simpa [hdR.ne'] using hPart.comp_mul_left (c := (d : ℝ))
  have hDom (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : ‖f t‖ ≤ c * E ((d : ℝ) * t - β) := by
    by_cases hs : t ∈ S
    · have h := hGap t ht hs
      let v := Int.fract ((d : ℝ) * t - β)
      have hv : 0 < v := hw.trans_le h.1
      have hv1 : v < 1 := Int.fract_lt_one _
      change ‖S.indicator _ t‖ ≤ _
      rw [Set.indicator_of_mem hs, norm_mul, mode, norm_circle_phase, one_mul, fejerWave_eq_fract]
      have hvLe : v ≤ 1 - w := h.2
      have h' : w ≤ 1 - v := by linarith only [hvLe]
      unfold E fejerEnvelope clippedInverseSquare
      rw [max_eq_right h.1, max_eq_right h']
      exact norm_fejerWave_le_inverse_squares N hv hv1
    · dsimp only [f]
      rw [Set.indicator_of_notMem hs, norm_zero]
      exact mul_nonneg hc (add_nonneg (clippedInverseSquare_nonneg _ _) (clippedInverseSquare_nonneg _ _))
  calc
    _ ≤ ∫ t in (0 : ℝ)..1, ‖f t‖ := intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _ ≤ ∫ t in (0 : ℝ)..1, c * E ((d : ℝ) * t - β) :=
      intervalIntegral.integral_mono_on zero_le_one hf.norm (hAll.const_mul c) hDom
    _ = c * ∫ t in (0 : ℝ)..1, E t := by
      rw [intervalIntegral.integral_const_mul, integral_fejerEnvelope_dilation hw hd]
    _ ≤ c * (4 * w⁻¹) := mul_le_mul_of_nonneg_left (fejerEnvelope_integral_le hw hw1) hc
    _ = _ := by dsimp only [c]; field_simp [hw.ne']

end

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22RationalArcWindows

open Finset MeasureTheory
open scoped Classical

namespace B22PrimeDenseNonzeroProof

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

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22FejerRationalTails

open Finset MeasureTheory
open scoped Classical

namespace B22PrimeDenseNonzeroProof

noncomputable section

private theorem mem_wideArcs_of_scaled_integer_distance {n D a : ℕ} {t : ℝ}
    (hD : 0 < D) (hDQ : D ≤ edgeTwo n) (ha : a ≤ D)
    (ht : |(D : ℝ) * t - (a : ℝ)| ≤ b22NormalizedArcWidth n) : t ∈ wideArcs n := by
  let g := a.gcd D
  let q := D / g
  let b := a / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_right a hD
  have hdvd : g ∣ D := Nat.gcd_dvd_right a D
  have hq : 0 < q := Nat.div_pos (Nat.le_of_dvd hD hdvd) hg
  have hqD : q ≤ D := Nat.div_le_self _ _
  have hbq : b ≤ q := Nat.div_le_div_right ha
  have hb : b.Coprime q := Nat.coprime_div_gcd_div_gcd hg
  have hgR : (0 : ℝ) < g := by exact_mod_cast hg
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  have hqg : (q : ℝ) * g = D := by exact_mod_cast Nat.div_mul_cancel hdvd
  have hbg : (b : ℝ) * g = a := by exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_left a D)
  have hCenter : (b : ℝ) / q = (a : ℝ) / D := by
    calc
      _ = ((b : ℝ) * (g : ℝ)) / ((q : ℝ) * (g : ℝ)) := by field_simp [hgR.ne', hqR.ne']
      _ = _ := by rw [hbg, hqg]
  refine b22_mem_wideArcs_normalized.mpr ⟨q, b, hq, hqD.trans hDQ, hbq, hb, ?_⟩
  change (q : ℝ) * |t - (b : ℝ) / q| ≤ b22NormalizedArcWidth n
  rw [hCenter]
  calc
    _ ≤ (D : ℝ) * |t - (a : ℝ) / D| :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hqD) (abs_nonneg _)
    _ = |(D : ℝ) * (t - (a : ℝ) / D)| := by rw [abs_mul, abs_of_pos hDR]
    _ = |(D : ℝ) * t - (a : ℝ)| := by
      congr 1
      field_simp [hDR.ne']
    _ ≤ _ := ht

private theorem width_lt_scaled_integer_distance {n D : ℕ} {t : ℝ} (hD : 0 < D)
    (hDQ : D ≤ edgeTwo n) (hw : b22NormalizedArcWidth n < 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hS : t ∈ (wideArcs n)ᶜ) (j : ℤ) :
    b22NormalizedArcWidth n < |(D : ℝ) * t - (j : ℝ)| := by
  have hDR : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  by_cases hj0 : 0 ≤ j
  · by_cases hjD : j ≤ (D : ℤ)
    · let a := j.toNat
      have hja : (a : ℤ) = j := Int.toNat_of_nonneg hj0
      have ha : a ≤ D := by omega
      have hjaR : (a : ℝ) = (j : ℝ) := by exact_mod_cast hja
      rw [← hjaR]
      exact lt_of_not_ge (fun hd => hS (mem_wideArcs_of_scaled_integer_distance hD hDQ ha hd))
    · have hjR : (D : ℝ) + 1 ≤ (j : ℝ) := by
        exact_mod_cast (show (D : ℤ) + 1 ≤ j by omega)
      have ht' : (D : ℝ) * t ≤ D := (mul_le_mul_of_nonneg_left ht.2 hDR).trans_eq (mul_one _)
      rw [abs_of_nonpos (by linarith only [ht', hjR])]
      linarith only [hw, ht', hjR]
  · have hjR : (j : ℝ) ≤ -1 := by exact_mod_cast (show j ≤ -1 by omega)
    have ht' : 0 ≤ (D : ℝ) * t := mul_nonneg hDR ht.1
    rw [abs_of_nonneg (by linarith only [ht', hjR])]
    linarith only [hw, ht', hjR]

/-- All peaks of a dilated, rationally translated Fejér wave are covered by
the original rational arcs when the product of the denominators is allowed. -/
theorem b22_fejer_fract_gap {n d q : ℕ} (hd : 0 < d) (hq : 0 < q)
    (hArc : d * q ≤ edgeTwo n) (hw : b22NormalizedArcWidth n < 1)
    (a : ℤ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (hS : t ∈ (wideArcs n)ᶜ) :
    b22NormalizedArcWidth n / (q : ℝ) ≤ Int.fract ((d : ℝ) * t - (a : ℝ) / q) ∧
      Int.fract ((d : ℝ) * t - (a : ℝ) / q) ≤ 1 - b22NormalizedArcWidth n / (q : ℝ) := by
  let z := (d : ℝ) * t - (a : ℝ) / q
  let v := Int.fract z
  let k := ⌊z⌋
  let D := d * q
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hD : 0 < D := Nat.mul_pos hd hq
  have hz : z - (k : ℝ) = v := rfl
  have hLow : (D : ℝ) * t - (((q : ℤ) * k + a : ℤ) : ℝ) = (q : ℝ) * v := by
    calc
      _ = (q : ℝ) * (z - (k : ℝ)) := by
        dsimp only [D, z]
        push_cast
        field_simp [hqr.ne']
        ring
      _ = _ := by rw [hz]
  have hHigh : (D : ℝ) * t - (((q : ℤ) * (k + 1) + a : ℤ) : ℝ) = (q : ℝ) * (v - 1) := by
    have h : (D : ℝ) * t - (((q : ℤ) * (k + 1) + a : ℤ) : ℝ) =
        ((D : ℝ) * t - (((q : ℤ) * k + a : ℤ) : ℝ)) - (q : ℝ) := by
      push_cast
      ring
    rw [h, hLow]
    ring
  have h1 := width_lt_scaled_integer_distance hD hArc hw ht hS ((q : ℤ) * k + a)
  have h2 := width_lt_scaled_integer_distance hD hArc hw ht hS ((q : ℤ) * (k + 1) + a)
  have hv0 : 0 ≤ v := Int.fract_nonneg _
  have hv1 : v < 1 := Int.fract_lt_one _
  rw [hLow, abs_of_nonneg (mul_nonneg hqr.le hv0)] at h1
  rw [hHigh, abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hqr.le (sub_nonpos.mpr hv1.le))] at h2
  refine ⟨(div_le_iff₀ hqr).2 (by linarith only [h1]), ?_⟩
  have h2' : b22NormalizedArcWidth n / (q : ℝ) ≤ 1 - v :=
    (div_le_iff₀ hqr).2 (by linarith only [h2])
  linarith only [h2']

theorem b22Width_pos {n : ℕ} (hn : 1 ≤ n) : 0 < b22NormalizedArcWidth n := by
  have hn0 : 0 < n := hn
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hQ : 0 < edgeTwo n := Nat.le_floor (Real.one_le_rpow hn1 (by norm_num))
  have hk : 1 ≤ Nat.log 2 (n + 2) :=
    Nat.le_log_of_pow_le (by decide) (by simp)
  have hH : 0 < height n := by
    unfold height
    exact Nat.mul_pos (Nat.mul_pos (by decide) hQ) (pow_pos hk _)
  unfold b22NormalizedArcWidth
  exact div_pos (by exact_mod_cast hH) hnR

theorem norm_b22_rational_fejerWave_integral_le {n N d q : ℕ}
    (hn : 1 ≤ n) (hd : 0 < d) (hq : 0 < q) (hArc : d * q ≤ edgeTwo n)
    (hw : b22NormalizedArcWidth n < 1) (r a : ℤ) :
    ‖∫ t in (0 : ℝ)..1, (wideArcs n)ᶜ.indicator
      (fun y => mode r y * fejerWave N ((d : ℝ) * y - (a : ℝ) / (q : ℝ))) t‖ ≤
      4 / (((N : ℝ) + 1) * (b22NormalizedArcWidth n / (q : ℝ))) := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  exact norm_masked_fejerWave_integral_le (wideArcs_measurable n).compl N hd r ((a : ℝ) / (q : ℝ))
    (div_pos (b22Width_pos hn) hqr) ((div_le_one hqr).2 (hw.le.trans hq1))
    (fun _ ht hS => b22_fejer_fract_gap hd hq hArc hw a ht hS)

end

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22FejerFourier

open Finset MeasureTheory
open scoped Classical

namespace B22PrimeDenseNonzeroProof

noncomputable section

private theorem mode_mul_dilated_mode (r h : ℤ) (d : ℕ) (β t : ℝ) :
    mode r t * mode h ((d : ℝ) * t - β) =
      phase (-(h : ℝ) * β) * mode (r + (d : ℤ) * h) t := by
  simp only [mode, phase_add]
  congr 1
  push_cast
  ring

/-- The Fourier coefficients of a dilated, shifted Fejér wave test a single
arithmetic progression of offsets in the kernel of the chosen mask. -/
theorem fejer_progression_kernel_eq_integral {S : Set ℝ} (hS : MeasurableSet S)
    (N d : ℕ) (r : ℤ) (β : ℝ) :
    (∑ h ∈ Icc (-(N : ℤ)) (N : ℤ),
      ((fejerWeight N h : ℂ) * phase (-(h : ℝ) * β)) * kernel S (r + (d : ℤ) * h)) =
      ∫ t in (0 : ℝ)..1, S.indicator (fun y => mode r y * fejerWave N ((d : ℝ) * y - β)) t := by
  let f (h : ℤ) (t : ℝ) :=
    ((fejerWeight N h : ℂ) * phase (-(h : ℝ) * β)) * S.indicator (mode (r + (d : ℤ) * h)) t
  have hInt (h : ℤ) : IntervalIntegrable (f h) volume 0 1 :=
    (kernel_integrable _ hS _).const_mul _
  calc
    _ = ∑ h ∈ Icc (-(N : ℤ)) (N : ℤ), ∫ t in (0 : ℝ)..1, f h t := by
      simp only [f, intervalIntegral.integral_const_mul, kernel]
    _ = ∫ t in (0 : ℝ)..1, ∑ h ∈ Icc (-(N : ℤ)) (N : ℤ), f h t := by
      rw [intervalIntegral.integral_finsetSum (fun h _ => hInt h)]
    _ = _ := by
      apply intervalIntegral.integral_congr
      intro t _
      by_cases ht : t ∈ S
      · simp only [f, Set.indicator_of_mem ht, fejerWave_eq_sum_modes, mul_sum]
        refine sum_congr rfl fun h _ => ?_
        rw [mul_left_comm, mode_mul_dilated_mode, mul_assoc]
      · simp [f, ht]

/-- A rationally phased triangular test on a progression of offsets has
small contribution to the original wide-arc complement. -/
theorem norm_b22_fejer_progression_kernel_le {n N d q : ℕ}
    (hn : 1 ≤ n) (hd : 0 < d) (hq : 0 < q) (hArc : d * q ≤ edgeTwo n)
    (hw : b22NormalizedArcWidth n < 1) (r a : ℤ) :
    ‖∑ h ∈ Icc (-(N : ℤ)) (N : ℤ),
      ((fejerWeight N h : ℂ) * phase (-(h : ℝ) * ((a : ℝ) / (q : ℝ)))) *
        kernel (wideArcs n)ᶜ (r + (d : ℤ) * h)‖ ≤
      4 / (((N : ℝ) + 1) * (b22NormalizedArcWidth n / (q : ℝ))) := by
  rw [fejer_progression_kernel_eq_integral (wideArcs_measurable n).compl]
  exact norm_b22_rational_fejerWave_integral_le hn hd hq hArc hw r a

/-- A finite Fejér reference with the same value at zero leaves an exact
nonzero-offset sum and a single multiple of the Fejér kernel integral. -/
theorem sum_kernel_eq_sum_centered_fejer_add (S : Set ℝ) (N : ℕ) (C : ℤ → ℂ) :
    (∑ h ∈ Icc (-(N : ℤ)) (N : ℤ), C h * kernel S h) =
      (∑ h ∈ (Icc (-(N : ℤ)) (N : ℤ)).erase 0,
        (C h - (fejerWeight N h : ℂ) * C 0) * kernel S h) +
      C 0 * ∑ h ∈ Icc (-(N : ℤ)) (N : ℤ), (fejerWeight N h : ℂ) * kernel S h := by
  let H := Icc (-(N : ℤ)) (N : ℤ)
  let f (h : ℤ) := (C h - (fejerWeight N h : ℂ) * C 0) * kernel S h
  have h0 : (0 : ℤ) ∈ H := mem_Icc.mpr ⟨by omega, by omega⟩
  have hz : f 0 = 0 := by simp [f, fejerWeight_zero]
  calc
    _ = (∑ h ∈ H, f h) +
        C 0 * ∑ h ∈ H, (fejerWeight N h : ℂ) * kernel S h := by
      rw [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun h _ => ?_
      dsimp only [f]
      ring
    _ = _ := by
      rw [← sum_erase_add H f h0, hz, add_zero]

end

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22DyadicBoxes

open Finset

namespace B22PrimeDenseNonzeroProof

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

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22DyadicArcMasks

open Finset MeasureTheory
open scoped Classical

namespace B22PrimeDenseNonzeroProof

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

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22PrimeLiftCover

open Finset
open scoped Classical

namespace B22PrimeDenseNonzeroProof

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

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22PrimeLiftSum

open Finset
open scoped Classical

namespace B22PrimeDenseNonzeroProof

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

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22SeparatedRatioEnergy

open Finset
open scoped Classical

namespace B22PrimeDenseNonzeroProof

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

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22PrimeLiftSpacing

open Finset
open scoped Classical

namespace B22PrimeDenseNonzeroProof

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

end B22PrimeDenseNonzeroProof

end
