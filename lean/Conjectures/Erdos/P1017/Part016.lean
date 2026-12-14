import Conjectures.Erdos.P1017.Part015
import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
import Mathlib.Logic.Equiv.Option

-- Plasma AI, erdos-1017, cf0e7c8e. Apache-2.0. Modified for P1017. See P1017.lean.

-- TwoHeadFamilyBoundary
section
noncomputable section
open scoped BigOperators
namespace Erdos1017.TwoHeadFamilyBoundary
theorem value_zero_head {S : ℝ} (hS : 0 ≤ S) :
    MultipartiteDust.value (fun _ : Fin 1 => (0 : ℝ)) S =
      Selector.Collision.collisionCurve S := by
  by_cases hS0 : S = 0
  · subst S
    rw [TwoHeadCountLaw.value_zero_dust (by norm_num)]
    simp [Selector.Collision.collisionCurve]
  have hSpos : 0 < S := lt_of_le_of_ne hS (Ne.symm hS0)
  have hindex : TwoHeadCountLaw.selectedIndex 0 S = ⌈S⌉₊ := by
    unfold TwoHeadCountLaw.selectedIndex
    have hR : TwoHeadCountLaw.conditionalMoment 0 S ⌊S⌋₊ / S = S := by
      simp [TwoHeadCountLaw.conditionalMoment, pow_two, hS0]
    rw [hR]
  have hdraw : Selector.Collision.drawIndex S = ⌈S⌉₊ :=
    max_eq_right (Nat.one_le_ceil_iff.mpr hSpos)
  rw [TwoHeadCountLaw.value_eq_selected (by norm_num) (by norm_num) hSpos]
  simp only [hindex, Selector.Collision.collisionCurve, hS0, ite_false, hdraw,
    TwoHeadCountLaw.cellValue, zero_mul, mul_zero, sub_zero, zero_add]
  ring
theorem zero_head_scaled {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    r ^ 2 * MultipartiteDust.value (fun _ : Fin 1 => (0 : ℝ)) ((1 - r) / r) =
      Benchmark.splitValue r := by
  rw [value_zero_head (div_nonneg (by linarith) hr.le)]
  exact Multipartite.collision_curve_normalization hr
theorem zero_head_normalization {S : ℝ} (hS : 0 ≤ S) :
    MultipartiteDust.value (fun _ : Fin 1 => (0 : ℝ)) S / (1 + S) ^ 2 =
      Benchmark.splitValue (1 / (1 + S)) := by
  have hd : 0 < 1 + S := by linarith
  have hr : 0 < 1 / (1 + S) := by positivity
  have hr1 : 1 / (1 + S) ≤ 1 := (div_le_one hd).mpr (by linarith)
  have hS' : (1 - 1 / (1 + S)) / (1 / (1 + S)) = S := by
    field_simp
    ring
  have h := zero_head_scaled hr hr1
  rw [hS'] at h
  convert h using 1
  field_simp
theorem splitPolynomial_le_splitValue (j : ℕ) (hj : 0 < j) {r : ℝ}
    (hr : r ∈ Set.Icc (0 : ℝ) 1) : Benchmark.splitPolynomial j r ≤ Benchmark.splitValue r := by
  have hj0 : (j : ℝ) ≠ 0 := (Nat.cast_pos.mpr hj).ne'
  have hj1 : (j : ℝ) + 1 ≠ 0 := by positivity
  by_cases hr0 : r = 0
  · subst r
    simp only [Benchmark.splitPolynomial, Benchmark.splitValue, ite_true,
      zero_pow (by decide : 2 ≠ 0), mul_zero, zero_add, zero_sub]
    exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)
  have hrpos : 0 < r := lt_of_le_of_ne hr.1 (Ne.symm hr0)
  have h := mul_le_mul_of_nonneg_left
    (TwoHeadCountLaw.cellValue_le_value j 0 hj (Nat.zero_le _) 0 ((1 - r) / r)) (sq_nonneg r)
  rw [zero_head_scaled hrpos hr.2] at h
  have hid : r ^ 2 * TwoHeadCountLaw.cellValue j 0 0 ((1 - r) / r) =
      Benchmark.splitPolynomial j r := by
    unfold TwoHeadCountLaw.cellValue Benchmark.splitPolynomial
    norm_num
    field_simp
    ring
  rwa [hid] at h
theorem splitValue_lower_bound {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    r ^ 2 * (1 - r) ≤ Benchmark.splitValue r := by
  by_cases hr0 : r = 0
  · subst r
    simp [Benchmark.splitValue]
  have hrpos : 0 < r := lt_of_le_of_ne hr.1 (Ne.symm hr0)
  let S := (1 - r) / r
  have hS : 0 ≤ S := div_nonneg (by linarith [hr.2]) hr.1
  have hd : 0 < 1 + S := by linarith
  have h := MultipartiteProfiles.oneHeadValue_lower_bound (x := 0) (S := S)
    (by norm_num) hS
  rw [MultipartiteProfiles.oneHeadValue_eq_finite] at h
  have hactual : S / (1 + S) ≤ MultipartiteDust.value (fun _ : Fin 1 => (0 : ℝ)) S := by
    simpa using h
  have hscaled := mul_le_mul_of_nonneg_left hactual (sq_nonneg r)
  rw [show S = (1 - r) / r from rfl, zero_head_scaled hrpos hr.2] at hscaled
  have hid : r ^ 2 * (((1 - r) / r) / (1 + (1 - r) / r)) = r ^ 2 * (1 - r) := by
    have hd' : 1 + (1 - r) / r ≠ 0 := ne_of_gt hd
    field_simp
    ring
  rwa [hid] at hscaled
theorem value_le_short {x S : ℝ} (hx : 0 ≤ x) (hS : 0 ≤ S) (hT : x + S ≤ 1) :
    MultipartiteDust.value (fun _ : Fin 1 => x) S ≤ x + S - x * S - S ^ 2 / 2 := by
  let w : Fin 4 → ℝ := ![x * S, S ^ 2 / 2, x * (1 - S), S * (1 - x - S)]
  let b : Fin 4 → Bool := ![true, false, true, false]
  let k : Fin 4 → ℕ := ![1, 2, 0, 1]
  have hw (ω : Fin 4) : 0 ≤ w ω := by
    fin_cases ω
    · change 0 ≤ x * S
      positivity
    · change 0 ≤ S ^ 2 / 2
      positivity
    · change 0 ≤ x * (1 - S)
      exact mul_nonneg hx (by linarith)
    · change 0 ≤ S * (1 - x - S)
      exact mul_nonneg hS (by linarith)
  have hm :
      (∑ ω, w ω * Selector.bit (b ω)) = x ∧
        (∑ ω, w ω * (k ω : ℝ)) = S ∧
        (∑ ω, w ω * Selector.bit (b ω) * (k ω : ℝ)) = x * S ∧
        (∑ ω, w ω * (k ω : ℝ) * ((k ω : ℝ) - 1)) = S ^ 2 := by
    norm_num [Fin.sum_univ_succ, w, b, k, Selector.bit]
    constructor <;> ring
  have hsum : (∑ ω, w ω) = x + S - x * S - S ^ 2 / 2 := by
    norm_num [Fin.sum_univ_succ, w]
    ring
  have h := TwoHeadCountLaw.value_le_count_law w b k hw x S
    hm.1 hm.2.1 hm.2.2.1 hm.2.2.2
  rwa [hsum] at h
theorem normalized_value_le_missing {x S : ℝ} (hx : 0 ≤ x) (hS : 0 ≤ S)
    (hT : x + S ≤ 1) :
    MultipartiteDust.value (fun _ : Fin 1 => x) S / (1 + x + S) ^ 2 ≤
      (1 + x ^ 2) / (2 * (1 + x + S) ^ 2) := by
  have hd : 0 < (1 + x + S) ^ 2 := by positivity
  rw [div_mul_eq_div_div]
  apply (div_le_div_iff_of_pos_right hd).mpr
  have h := value_le_short hx hS hT
  nlinarith [sq_nonneg (1 - x - S)]
theorem normalized_unit_head_le_missing {S : ℝ} (hS : 0 ≤ S) :
    MultipartiteDust.value (fun _ : Fin 1 => (1 : ℝ)) S / (2 + S) ^ 2 ≤
      (1 + (1 : ℝ) ^ 2) / (2 * (2 + S) ^ 2) := by
  rw [TwoHeadCountLaw.value_unit_head hS]
  norm_num [div_mul_eq_div_div]
end Erdos1017.TwoHeadFamilyBoundary
end
end
-- TwoHeadTailAlgebra
section
noncomputable section
namespace Erdos1017.TwoHeadTailAlgebra
open TwoHeadCountLaw
theorem floorMoment_gap_identity (t : ℕ) (S : ℝ) :
    S ^ 2 - floorMoment t S = (t : ℝ) + (S - (t : ℝ)) ^ 2 := by
  unfold floorMoment
  ring
theorem floorMoment_gap_remainder (t : ℕ) (S : ℝ) :
    S ^ 2 - floorMoment t S = S - (S - (t : ℝ)) * (1 - (S - (t : ℝ))) := by
  unfold floorMoment
  ring
theorem floorMoment_gap_bounds (t : ℕ) {S : ℝ} (hS : 0 < S)
    (htlo : (t : ℝ) ≤ S) (hthi : S ≤ (t : ℝ) + 1) :
    0 < S ^ 2 - floorMoment t S ∧ S ^ 2 - floorMoment t S ≤ S := by
  constructor
  · rw [floorMoment_gap_identity]
    by_cases ht : t = 0
    · subst t
      simpa using sq_pos_of_pos hS
    · have htpos : (0 : ℝ) < t := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ht)
      positivity
  · rw [floorMoment_gap_remainder]
    have hp := mul_nonneg (sub_nonneg.mpr htlo)
      (show 0 ≤ 1 - (S - (t : ℝ)) by linarith)
    linarith
theorem conditionalMoment_gt_sq (t : ℕ) {x S : ℝ} (hx : 0 < x) (hx1 : x < 1)
    (hS : 0 < S) (htlo : (t : ℝ) ≤ S) (hthi : S ≤ (t : ℝ) + 1) :
    S ^ 2 < conditionalMoment x S t := by
  have hgap := (floorMoment_gap_bounds t hS htlo hthi).1
  unfold conditionalMoment
  apply (lt_div_iff₀ (by linarith : 0 < 1 - x)).mpr
  nlinarith [mul_pos hx hgap]
theorem conditional_ratio_identity (t : ℕ) {x S : ℝ} (hx1 : x < 1) (hS : S ≠ 0) :
    conditionalMoment x S t / S =
      S + (x / (1 - x)) * ((S ^ 2 - floorMoment t S) / S) := by
  have hx' : 1 - x ≠ 0 := by linarith
  unfold conditionalMoment
  field_simp
  ring
theorem conditional_ratio_le (t : ℕ) {x S : ℝ} (hx : 0 ≤ x) (hx1 : x < 1)
    (hS : 0 < S) (htlo : (t : ℝ) ≤ S) (hthi : S ≤ (t : ℝ) + 1) :
    conditionalMoment x S t / S ≤ S + x / (1 - x) := by
  have hgap := (floorMoment_gap_bounds t hS htlo hthi).2
  have hratio : (S ^ 2 - floorMoment t S) / S ≤ 1 := (div_le_one hS).mpr hgap
  have hxratio : 0 ≤ x / (1 - x) := div_nonneg hx (by linarith)
  rw [conditional_ratio_identity t hx1 hS.ne']
  nlinarith [mul_le_mul_of_nonneg_left hratio hxratio]
theorem floor_lt_selectedIndex {x S : ℝ} (hx : 0 < x) (hx1 : x < 1) (hS : 0 < S) :
    ⌊S⌋₊ < selectedIndex x S := by
  have hR := conditionalMoment_gt_sq ⌊S⌋₊ hx hx1 hS
    (Nat.floor_le hS.le) (Nat.lt_floor_add_one S).le
  have hratio : S < conditionalMoment x S ⌊S⌋₊ / S :=
    (lt_div_iff₀ hS).mpr (by simpa only [pow_two] using hR)
  unfold selectedIndex
  exact Nat.lt_ceil.mpr ((Nat.floor_le hS.le).trans_lt hratio)
theorem cellValue_conditional (j t : ℕ) {x S : ℝ} (hj : 0 < j) (hx1 : x < 1) :
    cellValue j t x S = x + (1 - x) *
      ((2 * (j : ℝ) * S - conditionalMoment x S t) / ((j : ℝ) * ((j : ℝ) + 1))) := by
  have hj0 : (j : ℝ) ≠ 0 := (Nat.cast_pos.mpr hj).ne'
  have hj1 : (j : ℝ) + 1 ≠ 0 := by positivity
  have hx' : 1 - x ≠ 0 := by linarith
  unfold cellValue conditionalMoment floorMoment
  field_simp
  ring
theorem cellValue_le_count_bound (j t : ℕ) {x S : ℝ} (hj : 0 < j) (hx1 : x < 1)
    (hRlo : ((j : ℝ) - 1) * S ≤ conditionalMoment x S t) :
    cellValue j t x S ≤ x + (1 - x) * S / (j : ℝ) := by
  have hj0 : (0 : ℝ) < j := Nat.cast_pos.mpr hj
  have hJ : 0 < (j : ℝ) * ((j : ℝ) + 1) := by positivity
  have hquot : (2 * (j : ℝ) * S - conditionalMoment x S t) /
      ((j : ℝ) * ((j : ℝ) + 1)) ≤ S / (j : ℝ) := by
    apply (div_le_iff₀ hJ).mpr
    have hid : (S / (j : ℝ)) * ((j : ℝ) * ((j : ℝ) + 1)) = ((j : ℝ) + 1) * S := by
      field_simp
    rw [hid]
    linarith
  rw [cellValue_conditional j t hj hx1]
  have h := mul_le_mul_of_nonneg_left hquot (show 0 ≤ 1 - x by linarith)
  simpa only [mul_div_assoc] using add_le_add (le_refl x) h
theorem comparison_identity_of_sq (j t : ℕ) {x S ρ : ℝ} (hj : 0 < j)
    (hM : 1 + x + S ≠ 0) (hρ : ρ ^ 2 = 1 + x ^ 2) (hρ1 : ρ + 1 ≠ 0) :
    ((j : ℝ) * ((j : ℝ) + 1)) *
        ((1 + x + S) ^ 2 * Benchmark.splitPolynomial j (ρ / (1 + x + S)) -
          cellValue j t x S) =
      2 * ((j : ℝ) + 1) * x ^ 2 * (S + x - ρ) / (ρ + 1) -
        x * ((j : ℝ) - (t : ℝ) - 1) * ((j : ℝ) + (t : ℝ) - 2 * S) := by
  have hj0 : (j : ℝ) ≠ 0 := (Nat.cast_pos.mpr hj).ne'
  have hj1 : (j : ℝ) + 1 ≠ 0 := by positivity
  have hfactor : (ρ + 1) *
      (((j : ℝ) * ((j : ℝ) + 1)) *
          ((1 + x + S) ^ 2 * Benchmark.splitPolynomial j (ρ / (1 + x + S)) -
            cellValue j t x S) -
        (2 * ((j : ℝ) + 1) * x ^ 2 * (S + x - ρ) / (ρ + 1) -
          x * ((j : ℝ) - (t : ℝ) - 1) * ((j : ℝ) + (t : ℝ) - 2 * S))) =
      (ρ ^ 2 - 1 - x ^ 2) *
        (-2 * ρ * (j : ℝ) - ρ + 2 * S * (j : ℝ) + 2 * S + 2 * (j : ℝ) * x + 2 * x + 1) := by
    unfold Benchmark.splitPolynomial cellValue
    field_simp
    ring
  have hzero : ρ ^ 2 - 1 - x ^ 2 = 0 := by linarith
  rw [hzero, zero_mul] at hfactor
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfactor).resolve_left hρ1)
theorem comparison_identity (j t : ℕ) {x S : ℝ} (hj : 0 < j) (hM : 1 + x + S ≠ 0) :
    ((j : ℝ) * ((j : ℝ) + 1)) *
        ((1 + x + S) ^ 2 *
          Benchmark.splitPolynomial j (Real.sqrt (1 + x ^ 2) / (1 + x + S)) -
          cellValue j t x S) =
      2 * ((j : ℝ) + 1) * x ^ 2 * (S + x - Real.sqrt (1 + x ^ 2)) /
          (Real.sqrt (1 + x ^ 2) + 1) -
        x * ((j : ℝ) - (t : ℝ) - 1) * ((j : ℝ) + (t : ℝ) - 2 * S) := by
  exact comparison_identity_of_sq j t hj hM (Real.sq_sqrt (by positivity))
    (ne_of_gt (by positivity))
end Erdos1017.TwoHeadTailAlgebra
end
end
-- TwoHeadTailScalar
section
namespace Erdos1017.TwoHeadTailScalar
def tailPolynomial (S x : ℝ) : ℝ :=
  -(1 - x) * S ^ 2 + (3 - 4 * x + 5 * x ^ 2) * S - 2 * x ^ 4 + 4 * x ^ 3 - 6 * x ^ 2
theorem tailPolynomial_nonneg {S x : ℝ} (hS : S ∈ Set.Icc (1 : ℝ) 2)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ tailPolynomial S x := by
  have hx0 : 0 ≤ x := hx.1
  have hx2 : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hN1 : 0 ≤ tailPolynomial 1 x := by
    have hid : tailPolynomial 1 x = (1 - x) * (2 * (1 - x) * (1 - x ^ 2) + x) := by
      unfold tailPolynomial
      ring
    rw [hid]
    have ht : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
    positivity
  have hN2 : 0 ≤ tailPolynomial 2 x := by
    have hid : tailPolynomial 2 x = 2 * (1 - x) ^ 2 + 2 * x ^ 2 +
        2 * x ^ 3 * (2 - x) := by
      unfold tailPolynomial
      ring
    rw [hid]
    have ht : 0 ≤ 2 - x := by linarith [hx.2]
    positivity
  have hid : tailPolynomial S x = (2 - S) * tailPolynomial 1 x +
      (S - 1) * tailPolynomial 2 x + (1 - x) * (S - 1) * (2 - S) := by
    unfold tailPolynomial
    ring
  rw [hid]
  have hS1 : 0 ≤ S - 1 := sub_nonneg.mpr hS.1
  have hS2 : 0 ≤ 2 - S := sub_nonneg.mpr hS.2
  have hx1 : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
  positivity
theorem large_index_count_le_splitLower {S x : ℝ} (hS : S ∈ Set.Icc (1 : ℝ) 2)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    x + (1 - x) * S / 4 ≤ TwoHeadFamilyCertificates.splitLower S x := by
  have hden : 0 < 1 + x + S := by linarith [hx.1, hS.1]
  have hid : 4 * (1 + x + S) *
      (TwoHeadFamilyCertificates.rationalLower S x - (x + (1 - x) * S / 4)) =
        tailPolynomial S x := by
    unfold TwoHeadFamilyCertificates.rationalLower tailPolynomial
    field_simp
    ring
  have hpoly := tailPolynomial_nonneg hS hx
  have hgap : x + (1 - x) * S / 4 ≤ TwoHeadFamilyCertificates.rationalLower S x := by
    have hnonneg : 0 ≤ TwoHeadFamilyCertificates.rationalLower S x -
        (x + (1 - x) * S / 4) := by
      apply (mul_nonneg_iff_of_pos_left (by positivity : 0 < 4 * (1 + x + S))).mp
      rwa [hid]
    linarith
  exact hgap.trans (TwoHeadFamilyCertificates.rationalLower_le_splitLower hS.1 hx.1)
theorem two_count_bound_le {x : ℝ} (hx : 1 / 2 ≤ x) :
    (3 + 2 * x) / 5 ≤ 16 * (1 + x ^ 2) / 25 := by
  have hgap := mul_nonneg (show 0 ≤ x - 1 / 2 by linarith)
    (show 0 ≤ x - 1 / 8 by linarith)
  nlinarith
end Erdos1017.TwoHeadTailScalar
end
-- TwoHeadTailComparison
section
noncomputable section
namespace Erdos1017.TwoHeadTailComparison
open TwoHeadCountLaw
private theorem radius_bounds {x S : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hS : 1 ≤ S) :
    0 < Real.sqrt (1 + x ^ 2) / (1 + x + S) ∧
      Real.sqrt (1 + x ^ 2) / (1 + x + S) ≤ 1 / 2 := by
  have hM : 0 < 1 + x + S := by linarith [hx.1]
  have hρ0 := Real.sqrt_nonneg (1 + x ^ 2)
  have hρsq := Real.sq_sqrt (show 0 ≤ 1 + x ^ 2 by positivity)
  have hρ : 0 < Real.sqrt (1 + x ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hx2 : x ^ 2 ≤ x := by nlinarith [mul_nonneg hx.1 (sub_nonneg.mpr hx.2)]
  refine ⟨div_pos hρ hM, ?_⟩
  apply (div_le_iff₀ hM).mpr
  nlinarith [sq_nonneg (S - 1), mul_nonneg hx.1 (sub_nonneg.mpr hS)]
private theorem value_le_split_of_small_radius {x S : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hS : 0 ≤ S)
    (hr : Real.sqrt (1 + x ^ 2) / (1 + x + S) ≤ 4 / 13) :
    MultipartiteDust.value (fun _ : Fin 1 => x) S / (1 + x + S) ^ 2 ≤
      Benchmark.splitValue (Real.sqrt (1 + x ^ 2) / (1 + x + S)) := by
  have hM : 0 < 1 + x + S := by linarith [hx.1]
  have hM2 : 0 < (1 + x + S) ^ 2 := sq_pos_of_pos hM
  have hρ0 := Real.sqrt_nonneg (1 + x ^ 2)
  have hρsq := Real.sq_sqrt (show 0 ≤ 1 + x ^ 2 by positivity)
  have hρ1 : 1 ≤ Real.sqrt (1 + x ^ 2) := by nlinarith [sq_nonneg x]
  have ha : 0 < 1 / (1 + x + S) := by positivity
  have har : 1 / (1 + x + S) ≤ Real.sqrt (1 + x ^ 2) / (1 + x + S) :=
    div_le_div_of_nonneg_right hρ1 hM.le
  have hraw := MultipartiteDust.value_le_split_add_square (fun _ : Fin 1 => x)
    (fun _ => hx) S hS
  simp only [Fin.sum_univ_one] at hraw
  have hnorm : MultipartiteDust.value (fun _ : Fin 1 => x) S / (1 + x + S) ^ 2 ≤
      Benchmark.splitValue (1 / (1 + x + S)) + (x ^ 2 / (1 + x + S) ^ 2) / 2 := by
    apply (div_le_iff₀ hM2).mpr
    convert hraw using 1
    field_simp
  have hsq : (Real.sqrt (1 + x ^ 2) / (1 + x + S)) ^ 2 =
      (1 / (1 + x + S)) ^ 2 + x ^ 2 / (1 + x + S) ^ 2 := by
    rw [div_pow, hρsq]
    field_simp
  exact DenseMultipartite.collision_bound_le_split ha har hr hsq hnorm
theorem value_le_split_of_three_le_dust {x S : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hS : 3 ≤ S) :
    MultipartiteDust.value (fun _ : Fin 1 => x) S / (1 + x + S) ^ 2 ≤
      Benchmark.splitValue (Real.sqrt (1 + x ^ 2) / (1 + x + S)) := by
  have hM : 0 < 1 + x + S := by linarith [hx.1]
  have hρ0 := Real.sqrt_nonneg (1 + x ^ 2)
  have hρsq := Real.sq_sqrt (show 0 ≤ 1 + x ^ 2 by positivity)
  have hx2 : x ^ 2 ≤ x := by nlinarith [mul_nonneg hx.1 (sub_nonneg.mpr hx.2)]
  apply value_le_split_of_small_radius hx (by linarith)
  apply (div_le_iff₀ hM).mpr
  have hsmall : 13 * Real.sqrt (1 + x ^ 2) ≤ 4 * (4 + x) := by
    apply (sq_le_sq₀ (by positivity : 0 ≤ 13 * Real.sqrt (1 + x ^ 2))
      (by linarith [hx.1] : 0 ≤ 4 * (4 + x))).mp
    nlinarith [hx.1, hx.2]
  linarith
private theorem cell_le_split_of_polynomial {j t : ℕ} {x S : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hS : 1 ≤ S)
    (hj : 0 < j)
    (hpoly : cellValue j t x S ≤ (1 + x + S) ^ 2 *
      Benchmark.splitPolynomial j (Real.sqrt (1 + x ^ 2) / (1 + x + S))) :
    cellValue j t x S / (1 + x + S) ^ 2 ≤
      Benchmark.splitValue (Real.sqrt (1 + x ^ 2) / (1 + x + S)) := by
  have hM : 0 < 1 + x + S := by linarith [hx.1]
  have hr := radius_bounds hx hS
  have hsplit := TwoHeadFamilyBoundary.splitPolynomial_le_splitValue j hj
    (show Real.sqrt (1 + x ^ 2) / (1 + x + S) ∈ Set.Icc (0 : ℝ) 1 from
      ⟨hr.1.le, by linarith [hr.2]⟩)
  apply le_trans _ hsplit
  apply (div_le_iff₀ (sq_pos_of_pos hM)).mpr
  simpa only [mul_comm] using hpoly
private theorem cell_le_split_of_lower {j t : ℕ} {x S : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hS : 1 ≤ S)
    (hlower : cellValue j t x S ≤ TwoHeadFamilyCertificates.splitLower S x) :
    cellValue j t x S / (1 + x + S) ^ 2 ≤
      Benchmark.splitValue (Real.sqrt (1 + x ^ 2) / (1 + x + S)) := by
  have hM : 0 < 1 + x + S := by linarith [hx.1]
  have hr := radius_bounds hx hS
  have hρsq := Real.sq_sqrt (show 0 ≤ 1 + x ^ 2 by positivity)
  have hfloor := TwoHeadFamilyBoundary.splitValue_lower_bound
    (show Real.sqrt (1 + x ^ 2) / (1 + x + S) ∈ Set.Icc (0 : ℝ) 1 from
      ⟨hr.1.le, by linarith [hr.2]⟩)
  apply le_trans _ hfloor
  apply (div_le_iff₀ (sq_pos_of_pos hM)).mpr
  convert hlower using 1
  unfold TwoHeadFamilyCertificates.splitLower
  rw [div_pow, hρsq]
  field_simp
private theorem kappa_nonneg {x S : ℝ} (hx : 0 ≤ x) (hS : 1 ≤ S) :
    0 ≤ (S + x - Real.sqrt (1 + x ^ 2)) / (Real.sqrt (1 + x ^ 2) + 1) := by
  have hρ0 := Real.sqrt_nonneg (1 + x ^ 2)
  have hρsq := Real.sq_sqrt (show 0 ≤ 1 + x ^ 2 by positivity)
  have hρhi : Real.sqrt (1 + x ^ 2) ≤ 1 + x := by
    apply (sq_le_sq₀ hρ0 (by linarith : 0 ≤ 1 + x)).mp
    nlinarith
  exact div_nonneg (by linarith) (by positivity)
private theorem kappa_gt_two_fifths {x S : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hS : 2 ≤ S) :
    2 / 5 < (S + x - Real.sqrt (1 + x ^ 2)) / (Real.sqrt (1 + x ^ 2) + 1) := by
  have hρ0 := Real.sqrt_nonneg (1 + x ^ 2)
  have hρsq := Real.sq_sqrt (show 0 ≤ 1 + x ^ 2 by positivity)
  have hρhi : Real.sqrt (1 + x ^ 2) ≤ 1 + x := by
    apply (sq_le_sq₀ hρ0 (by linarith [hx.1] : 0 ≤ 1 + x)).mp
    nlinarith [hx.1]
  have hρsmall : Real.sqrt (1 + x ^ 2) < 3 / 2 := by
    nlinarith [hx.1, hx.2, mul_nonneg hx.1 (sub_nonneg.mpr hx.2)]
  apply (lt_div_iff₀ (by positivity : 0 < Real.sqrt (1 + x ^ 2) + 1)).mpr
  linarith
private theorem kappa_ge_half_sub_one {x S : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hS : S ∈ Set.Icc (1 : ℝ) 2) :
    (S - 1) / 2 ≤ (S + x - Real.sqrt (1 + x ^ 2)) / (Real.sqrt (1 + x ^ 2) + 1) := by
  have hρ0 := Real.sqrt_nonneg (1 + x ^ 2)
  have hρsq := Real.sq_sqrt (show 0 ≤ 1 + x ^ 2 by positivity)
  have hρlo : 1 ≤ Real.sqrt (1 + x ^ 2) := by nlinarith [sq_nonneg x]
  have hρhi := TwoHeadFamilyCertificates.sqrt_one_add_sq_le x
  have hx2 : x ^ 2 ≤ x := by nlinarith [mul_nonneg hx.1 (sub_nonneg.mpr hx.2)]
  have hprod := mul_nonneg (show 0 ≤ 2 - S by linarith [hS.2])
    (show 0 ≤ Real.sqrt (1 + x ^ 2) - 1 by linarith)
  apply (le_div_iff₀ (by positivity : 0 < Real.sqrt (1 + x ^ 2) + 1)).mpr
  nlinarith
private theorem adjacent_cell_le_split (t : ℕ) {x S : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hS : 1 ≤ S) :
    cellValue (t + 1) t x S / (1 + x + S) ^ 2 ≤
      Benchmark.splitValue (Real.sqrt (1 + x ^ 2) / (1 + x + S)) := by
  have hj : 0 < t + 1 := by omega
  have hM : 0 < 1 + x + S := by linarith [hx.1]
  have hκ := kappa_nonneg hx.1 hS
  have hid := TwoHeadTailAlgebra.comparison_identity (t + 1) t hj hM.ne'
  have hJ : 0 < ((t + 1 : ℕ) : ℝ) * (((t + 1 : ℕ) : ℝ) + 1) := by positivity
  have hnonneg : 0 ≤ 2 * (((t + 1 : ℕ) : ℝ) + 1) * x ^ 2 *
      ((S + x - Real.sqrt (1 + x ^ 2)) / (Real.sqrt (1 + x ^ 2) + 1)) := by positivity
  apply cell_le_split_of_polynomial hx hS hj
  apply sub_nonneg.mp
  apply (mul_nonneg_iff_of_pos_left hJ).mp
  rw [hid]
  convert hnonneg using 1
  push_cast
  ring
private theorem three_one_tail_le_split {x S : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (hS : S ∈ Set.Ico (5 / 3 : ℝ) 2)
    (hRlo : 2 * S < conditionalMoment x S 1) :
    cellValue 3 1 x S / (1 + x + S) ^ 2 ≤
      Benchmark.splitValue (Real.sqrt (1 + x ^ 2) / (1 + x + S)) := by
  let κ := (S + x - Real.sqrt (1 + x ^ 2)) / (Real.sqrt (1 + x ^ 2) + 1)
  have hM : 0 < 1 + x + S := by linarith [hx.1, hS.1]
  have hκ : (S - 1) / 2 ≤ κ := kappa_ge_half_sub_one ⟨hx.1.le, hx.2.le⟩
    ⟨by linarith [hS.1], hS.2.le⟩
  have hclear := (lt_div_iff₀ (show 0 < 1 - x by linarith [hx.2])).mp hRlo
  unfold conditionalMoment floorMoment at hclear
  norm_num only [Nat.cast_ofNat] at hclear
  have hxlo : S * (2 - S) / 2 ≤ x := by nlinarith
  have hp₁ := mul_nonneg (sub_nonneg.mpr hxlo) (show 0 ≤ S - 1 by linarith [hS.1])
  have hp₂ := mul_nonneg hx.1.le (sub_nonneg.mpr hκ)
  have hη : 0 < 2 - S := by linarith [hS.2]
  have hSS : 1 < S * (S - 1) := by nlinarith [sq_nonneg (S - 5 / 3), hS.1]
  have hp₃ := mul_pos (sub_pos.mpr hSS) hη
  have hgap : 0 < 4 * x * κ - (2 - S) := by nlinarith
  have hp := mul_pos hx.1 hgap
  have hid := TwoHeadTailAlgebra.comparison_identity 3 1 (by omega) hM.ne'
  norm_num only [Nat.cast_ofNat] at hid
  have hident : 8 * x ^ 2 * (S + x - Real.sqrt (1 + x ^ 2)) /
      (Real.sqrt (1 + x ^ 2) + 1) - x * 1 * (4 - 2 * S) =
        2 * x * (4 * x * κ - (2 - S)) := by
    dsimp only [κ]
    ring
  rw [hident] at hid
  apply cell_le_split_of_polynomial ⟨hx.1.le, hx.2.le⟩ (by linarith [hS.1]) (by omega)
  nlinarith
private theorem four_two_le_split {x S : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (hS : S ∈ Set.Ico (2 : ℝ) 3)
    (hRlo : 3 * S < conditionalMoment x S 2) :
    cellValue 4 2 x S / (1 + x + S) ^ 2 ≤
      Benchmark.splitValue (Real.sqrt (1 + x ^ 2) / (1 + x + S)) := by
  let κ := (S + x - Real.sqrt (1 + x ^ 2)) / (Real.sqrt (1 + x ^ 2) + 1)
  have hM : 0 < 1 + x + S := by linarith [hx.1, hS.1]
  have hSpos : 0 < S := by linarith [hS.1]
  have hratio := TwoHeadTailAlgebra.conditional_ratio_le 2 hx.1.le hx.2 hSpos
    (by norm_num; exact hS.1) (by norm_num; exact hS.2.le)
  have hlo : 3 < conditionalMoment x S 2 / S := (lt_div_iff₀ hSpos).mpr hRlo
  have hxratio : 3 - S < x / (1 - x) := by linarith
  have hxclear := (lt_div_iff₀ (show 0 < 1 - x by linarith [hx.2])).mp hxratio
  have hxlo : (3 - S) / 2 < x := by
    nlinarith [mul_nonneg hx.1.le (show 0 ≤ S - 2 by linarith [hS.1])]
  have hκ : 2 / 5 < κ := kappa_gt_two_fifths ⟨hx.1.le, hx.2.le⟩ hS.1
  have hp₁ := mul_pos hx.1 (sub_pos.mpr hκ)
  have hgap : 0 < 10 * x * κ - 2 * (3 - S) := by nlinarith
  have hp := mul_pos hx.1 hgap
  have hid := TwoHeadTailAlgebra.comparison_identity 4 2 (by omega) hM.ne'
  norm_num only [Nat.cast_ofNat] at hid
  have hident : 10 * x ^ 2 * (S + x - Real.sqrt (1 + x ^ 2)) /
      (Real.sqrt (1 + x ^ 2) + 1) - x * 1 * (6 - 2 * S) =
        x * (10 * x * κ - 2 * (3 - S)) := by
    dsimp only [κ]
    ring
  rw [hident] at hid
  apply cell_le_split_of_polynomial ⟨hx.1.le, hx.2.le⟩ (by linarith [hS.1]) (by omega)
  nlinarith
private theorem large_one_le_split (j : ℕ) (hj : 4 ≤ j) {x S : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hS : S ∈ Set.Icc (1 : ℝ) 2)
    (hRlo : ((j : ℝ) - 1) * S ≤ conditionalMoment x S 1) :
    cellValue j 1 x S / (1 + x + S) ^ 2 ≤
      Benchmark.splitValue (Real.sqrt (1 + x ^ 2) / (1 + x + S)) := by
  have hjpos : 0 < j := by omega
  have hjreal : (4 : ℝ) ≤ j := by exact_mod_cast hj
  have hcount := TwoHeadTailAlgebra.cellValue_le_count_bound j 1 hjpos hx.2 hRlo
  have hquot : S / (j : ℝ) ≤ S / 4 := by
    apply (div_le_iff₀ (Nat.cast_pos.mpr hjpos)).mpr
    nlinarith [mul_nonneg (show 0 ≤ S by linarith [hS.1])
      (show 0 ≤ (j : ℝ) - 4 by linarith)]
  have hp := mul_le_mul_of_nonneg_left hquot (show 0 ≤ 1 - x by linarith [hx.2])
  have hbound : cellValue j 1 x S ≤ x + (1 - x) * S / 4 := by
    rw [mul_div_assoc] at hcount ⊢
    linarith
  apply cell_le_split_of_lower ⟨hx.1.le, hx.2.le⟩ hS.1
  exact hbound.trans (TwoHeadTailScalar.large_index_count_le_splitLower hS ⟨hx.1.le, hx.2.le⟩)
private theorem large_two_le_split (j : ℕ) (hj : 5 ≤ j) {x S : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hS : S ∈ Set.Ico (2 : ℝ) 3)
    (hRlo : ((j : ℝ) - 1) * S < conditionalMoment x S 2) :
    cellValue j 2 x S / (1 + x + S) ^ 2 ≤
      Benchmark.splitValue (Real.sqrt (1 + x ^ 2) / (1 + x + S)) := by
  have hjpos : 0 < j := by omega
  have hjreal : (5 : ℝ) ≤ j := by exact_mod_cast hj
  have hSpos : 0 < S := by linarith [hS.1]
  have hratio := TwoHeadTailAlgebra.conditional_ratio_le 2 hx.1.le hx.2 hSpos
    (by norm_num; exact hS.1) (by norm_num; exact hS.2.le)
  have hlo : 4 < conditionalMoment x S 2 / S := by
    apply (lt_div_iff₀ hSpos).mpr
    nlinarith [mul_nonneg hSpos.le (show 0 ≤ (j : ℝ) - 5 by linarith)]
  have hxratio : 1 < x / (1 - x) := by linarith [hS.2]
  have hxhalf : 1 / 2 ≤ x := by
    have h := (lt_div_iff₀ (show 0 < 1 - x by linarith [hx.2])).mp hxratio
    linarith
  have hcount := TwoHeadTailAlgebra.cellValue_le_count_bound j 2 hjpos hx.2 hRlo.le
  have hquot : S / (j : ℝ) ≤ 3 / 5 := by
    apply (div_le_iff₀ (Nat.cast_pos.mpr hjpos)).mpr
    linarith [hS.2]
  have hp := mul_le_mul_of_nonneg_left hquot (show 0 ≤ 1 - x by linarith [hx.2])
  have hbound : cellValue j 2 x S ≤ (3 + 2 * x) / 5 := by
    rw [mul_div_assoc] at hcount
    nlinarith
  have hρ0 := Real.sqrt_nonneg (1 + x ^ 2)
  have hρsq := Real.sq_sqrt (show 0 ≤ 1 + x ^ 2 by positivity)
  have hx2 : x ^ 2 ≤ x := by nlinarith [mul_nonneg hx.1.le (sub_nonneg.mpr hx.2.le)]
  have hM : 0 < 1 + x + S := by linarith [hx.1, hS.1]
  have hsmall : Real.sqrt (1 + x ^ 2) / (1 + x + S) < 9 / 25 := by
    have hlin : 25 * Real.sqrt (1 + x ^ 2) < 9 * (3 + x) := by
      apply (sq_lt_sq₀ (by positivity : 0 ≤ 25 * Real.sqrt (1 + x ^ 2))
        (by linarith [hx.1] : 0 ≤ 9 * (3 + x))).mp
      nlinarith [hx.1, hx.2]
    apply (div_lt_iff₀ hM).mpr
    linarith [hS.1]
  have hgap := mul_pos (show 0 < 1 + x ^ 2 by positivity) (sub_pos.mpr hsmall)
  have hlower : 16 * (1 + x ^ 2) / 25 < TwoHeadFamilyCertificates.splitLower S x := by
    unfold TwoHeadFamilyCertificates.splitLower
    nlinarith
  apply cell_le_split_of_lower ⟨hx.1.le, hx.2.le⟩ (by linarith [hS.1])
  exact (hbound.trans (TwoHeadTailScalar.two_count_bound_le hxhalf)).trans hlower.le
theorem actual_value_le_split {x S : ℝ} (hx : 0 ≤ x) (hx1 : x < 1) (hS : 1 ≤ S) :
    MultipartiteDust.value (fun _ : Fin 1 => x) S / (1 + x + S) ^ 2 ≤
      Benchmark.splitValue (Real.sqrt (1 + x ^ 2) / (1 + x + S)) := by
  have hSpos : 0 < S := by linarith
  by_cases hx0 : x = 0
  · subst x
    simpa using (TwoHeadFamilyBoundary.zero_head_normalization hSpos.le).le
  have hxpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
  have hxI : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hxpos, hx1⟩
  have hxC : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx, hx1.le⟩
  by_cases hS3 : 3 ≤ S
  · exact value_le_split_of_three_le_dust hxC hS3
  have hS3' : S < 3 := lt_of_not_ge hS3
  let j := selectedIndex x S
  have hjspec := selectedIndex_spec hx hx1 hSpos
  have hjfloor := TwoHeadTailAlgebra.floor_lt_selectedIndex hxpos hx1 hSpos
  rw [value_eq_selected hx hx1 hSpos]
  by_cases hS2 : S < 2
  · have ht : ⌊S⌋₊ = 1 := (Nat.floor_eq_iff hSpos.le).mpr (by norm_num; exact ⟨hS, hS2⟩)
    have hjlo : 2 ≤ j := by rw [ht] at hjfloor; change 1 < j at hjfloor; omega
    have hRlo : ((j : ℝ) - 1) * S < conditionalMoment x S 1 := by
      simpa only [ht] using hjspec.2.2.1
    rw [ht]
    change cellValue j 1 x S / (1 + x + S) ^ 2 ≤ _
    by_cases hj2 : j = 2
    · rw [hj2]
      exact adjacent_cell_le_split 1 hxC hS
    by_cases hj3 : j = 3
    · rw [hj3]
      by_cases hSfive : S ≤ 5 / 3
      · apply cell_le_split_of_lower hxC hS
        have hcert := TwoHeadFamilyCertificates.branchValue_lt_splitLower ⟨hS, hSfive⟩ hxC
        simpa only [cellValue_three_one, TwoHeadFamilyCertificates.branchValue] using hcert.le
      · apply three_one_tail_le_split hxI ⟨(lt_of_not_ge hSfive).le, hS2⟩
        simpa only [hj3, Nat.cast_ofNat, show (3 : ℝ) - 1 = 2 by norm_num] using hRlo
    · exact large_one_le_split j (by omega) hxI ⟨hS, hS2.le⟩ hRlo.le
  · have hS2' : 2 ≤ S := le_of_not_gt hS2
    have ht : ⌊S⌋₊ = 2 := (Nat.floor_eq_iff hSpos.le).mpr (by norm_num; exact ⟨hS2', hS3'⟩)
    have hjlo : 3 ≤ j := by rw [ht] at hjfloor; change 2 < j at hjfloor; omega
    have hRlo : ((j : ℝ) - 1) * S < conditionalMoment x S 2 := by
      simpa only [ht] using hjspec.2.2.1
    rw [ht]
    change cellValue j 2 x S / (1 + x + S) ^ 2 ≤ _
    by_cases hj3 : j = 3
    · rw [hj3]
      exact adjacent_cell_le_split 2 hxC hS
    by_cases hj4 : j = 4
    · rw [hj4]
      apply four_two_le_split hxI ⟨hS2', hS3'⟩
      simpa only [hj4, Nat.cast_ofNat, show (4 : ℝ) - 1 = 3 by norm_num] using hRlo
    · exact large_two_le_split j (by omega) hxI ⟨hS2', hS3'⟩ hRlo
end Erdos1017.TwoHeadTailComparison
end
end
-- TwoHeadStationaryComparison
section
namespace Erdos1017.Benchmark
theorem twoHeadDensity_bounds_full {z : ℝ} (hz : z ∈ Set.Icc (2 / 3 : ℝ) (4 / 5)) :
    twoHeadDensity z ∈ Set.Icc (13 / 121 : ℝ) (1 / 4) := by
  have hlo := twoHeadDensity_strictAntiOn_full.antitoneOn hz
    (show (4 / 5 : ℝ) ∈ Set.Icc (2 / 3) (4 / 5) by norm_num) hz.2
  have hhi := twoHeadDensity_strictAntiOn_full.antitoneOn
    (show (2 / 3 : ℝ) ∈ Set.Icc (2 / 3) (4 / 5) by norm_num) hz hz.1
  rw [show twoHeadDensity (4 / 5) = 13 / 121 by norm_num [twoHeadDensity, twoHeadDenominator]] at hlo
  rw [twoHeadDensity_two_thirds] at hhi
  exact ⟨hlo, hhi⟩
theorem twoHead_split_square_gap {z : ℝ} (hz : 2 / 3 ≤ z) :
    (twoHeadValue z + 5 / 3 * twoHeadDensity z + 1 / 6) ^ 2 - 2 * twoHeadDensity z =
      z ^ 2 * (z - 1) ^ 2 * twoHeadRootPolynomial z / (576 * twoHeadDenominator z ^ 4) := by
  have hd := (twoHeadDenominator_pos hz).ne'
  unfold twoHeadValue twoHeadDensity twoHeadRootPolynomial
  field_simp
  unfold twoHeadDenominator
  ring
theorem twoHeadRootPolynomial_pos_below_three_quarters {z : ℝ}
    (hz : z ∈ Set.Icc (2 / 3 : ℝ) (3 / 4)) : 0 < twoHeadRootPolynomial z := by
  have hid : twoHeadRootPolynomial z = 25 / 256 + (3 / 4 - z) *
      (95 * (z - 2 / 3) ^ 3 + (973 / 4) * (z - 2 / 3) ^ 2 +
        (2141 / 48) * (z - 2 / 3) + 5143 / 1728) := by
    unfold twoHeadRootPolynomial
    ring
  rw [hid]
  have ht : 0 ≤ z - 2 / 3 := sub_nonneg.mpr hz.1
  have hu : 0 ≤ 3 / 4 - z := sub_nonneg.mpr hz.2
  positivity
theorem twoHeadRootPolynomial_nonneg_of_le_zC {z : ℝ} (hz : 2 / 3 ≤ z) (hzc : z ≤ zC) :
    0 ≤ twoHeadRootPolynomial z := by
  by_cases hlo : z ≤ 3 / 4
  · exact (twoHeadRootPolynomial_pos_below_three_quarters ⟨hz, hlo⟩).le
  have h := twoHeadRootPolynomial_strictAntiOn.antitoneOn
    (show z ∈ Set.Ici (3 / 4 : ℝ) from (lt_of_not_ge hlo).le)
    zC_spec.1.1 hzc
  rwa [zC_spec.2] at h
theorem twoHeadValue_le_twoHeadCurve_density {z : ℝ}
    (hz : z ∈ Set.Icc (2 / 3 : ℝ) (4 / 5)) :
    twoHeadValue z ≤ twoHeadCurve (twoHeadDensity z) := by
  have he := twoHeadDensity_bounds_full hz
  have he0 : twoHeadDensity z ≠ 0 := by linarith [he.1]
  by_cases hzc : z ≤ zC
  · have heC : epsilonC ≤ twoHeadDensity z :=
      twoHeadDensity_strictAntiOn.antitoneOn ⟨hz.1, hzc⟩
        ⟨by linarith [zC_spec.1.1], le_rfl⟩ hzc
    have hinv := twoHeadInverse_unique ⟨heC, he.2⟩ ⟨hz.1, hzc⟩ rfl
    simp only [twoHeadCurve, he0, ite_false]
    split_ifs with hle
    · have heq : twoHeadDensity z = epsilonC := le_antisymm hle heC
      have hzEq : z = zC := twoHeadDensity_strictAntiOn.injOn
        ⟨hz.1, hzc⟩ ⟨by linarith [zC_spec.1.1], le_rfl⟩ heq
      rw [hzEq]
      exact twoHeadValue_zC.le
    · rw [← hinv]
  · have hzgt : zC < z := lt_of_not_ge hzc
    have heC : twoHeadDensity z < epsilonC :=
      twoHeadDensity_strictAntiOn_full
        ⟨by linarith [zC_spec.1.1], zC_spec.1.2⟩ hz hzgt
    have hp := twoHeadRootPolynomial_strictAntiOn.antitoneOn
      zC_spec.1.1 (zC_spec.1.1.trans hzgt.le) hzgt.le
    rw [zC_spec.2] at hp
    have hgap := twoHead_split_square_gap hz.1
    have hnonpos : z ^ 2 * (z - 1) ^ 2 * twoHeadRootPolynomial z /
        (576 * twoHeadDenominator z ^ 4) ≤ 0 := by
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hp)
        (by positivity)
    have hr0 := Real.sqrt_nonneg (2 * twoHeadDensity z)
    have hrsq := Real.sq_sqrt (show 0 ≤ 2 * twoHeadDensity z by linarith [he.1])
    have hr : Real.sqrt (2 * twoHeadDensity z) ∈ Set.Icc (1 / 3 : ℝ) (1 / 2) := by
      constructor <;> nlinarith [he.1, epsilonC_lt_nine_eightieths]
    have hvalue := twoHeadValue_ge_density hz
    have harg : 0 ≤ twoHeadValue z + 5 / 3 * twoHeadDensity z + 1 / 6 := by linarith [he.1]
    have hle : twoHeadValue z + 5 / 3 * twoHeadDensity z + 1 / 6 ≤
        Real.sqrt (2 * twoHeadDensity z) := by nlinarith
    simp only [twoHeadCurve, he0, ite_false, heC.le, ite_true]
    rw [splitValue_on_cell 1 (by
      norm_num only [Nat.cast_one]
      exact hr)]
    norm_num only [splitPolynomial, Nat.cast_ofNat]
    nlinarith
theorem splitValue_le_twoHeadCurve {e : ℝ} (he : e ∈ Set.Icc (0 : ℝ) (1 / 4)) :
    splitValue (Real.sqrt (2 * e)) ≤ twoHeadCurve e := by
  by_cases he0 : e = 0
  · simp [he0, twoHeadCurve, splitValue]
  by_cases heC : e ≤ epsilonC
  · simp [twoHeadCurve, he0, heC]
  have hegt : epsilonC < e := lt_of_not_ge heC
  by_cases heighth : 1 / 8 ≤ e
  · have hr0 := Real.sqrt_nonneg (2 * e)
    have hrsq := Real.sq_sqrt (show 0 ≤ 2 * e by linarith [he.1])
    have hr : Real.sqrt (2 * e) ∈ Set.Icc (1 / 2 : ℝ) 1 := by
      constructor <;> nlinarith [he.2]
    have hsplit : splitValue (Real.sqrt (2 * e)) ≤ e := by
      rw [splitValue_on_cell 0 (by
        norm_num only [Nat.cast_zero, zero_add, one_div_one]
        exact hr)]
      norm_num only [splitPolynomial, Nat.cast_ofNat]
      nlinarith [sq_nonneg (Real.sqrt (2 * e) - 1 / 2)]
    exact hsplit.trans (twoHeadCurve_ge_epsilon_of_eighth_le ⟨heighth, he.2⟩)
  · have hi := twoHeadInverse_spec ⟨hegt.le, he.2⟩
    have hz : twoHeadInverse e ∈ Set.Icc (2 / 3 : ℝ) (4 / 5) :=
      ⟨hi.1.1, hi.1.2.trans zC_spec.1.2⟩
    have hp := twoHeadRootPolynomial_nonneg_of_le_zC hi.1.1 hi.1.2
    have hgap := twoHead_split_square_gap hi.1.1
    rw [hi.2] at hgap
    have hnonneg : 0 ≤ (twoHeadInverse e) ^ 2 * (twoHeadInverse e - 1) ^ 2 *
        twoHeadRootPolynomial (twoHeadInverse e) /
          (576 * twoHeadDenominator (twoHeadInverse e) ^ 4) := by positivity
    have hr0 := Real.sqrt_nonneg (2 * e)
    have hrsq := Real.sq_sqrt (show 0 ≤ 2 * e by linarith [he.1])
    have hr : Real.sqrt (2 * e) ∈ Set.Icc (1 / 3 : ℝ) (1 / 2) := by
      constructor <;> nlinarith [tenth_lt_epsilonC]
    have hvalue := twoHeadValue_ge_density hz
    rw [hi.2] at hvalue
    have harg : 0 ≤ twoHeadValue (twoHeadInverse e) + 5 / 3 * e + 1 / 6 := by
      linarith [he.1]
    have hle : Real.sqrt (2 * e) ≤ twoHeadValue (twoHeadInverse e) + 5 / 3 * e + 1 / 6 := by
      nlinarith
    simp only [twoHeadCurve, he0, ite_false, heC]
    rw [splitValue_on_cell 1 (by
      norm_num only [Nat.cast_one]
      exact hr)]
    norm_num only [splitPolynomial, Nat.cast_ofNat]
    nlinarith
end Erdos1017.Benchmark
end
-- TwoHeadInteriorComparison
section
noncomputable section
open scoped BigOperators
namespace Erdos1017.TwoHeadInteriorComparison
def quadraticCost (a b : ℝ) : ℝ :=
  a * b + (4 * (a - b) * (1 - a - b) - (1 - a - b) ^ 2) / 6
theorem quadraticCost_expansion (a b : ℝ) :
    quadraticCost a b = -5 * a ^ 2 / 6 + b ^ 2 / 2 + 2 * a * b / 3 + a - b / 3 - 1 / 6 := by
  unfold quadraticCost
  ring
def profileFiber (ε : ℝ) : Set (ℝ × ℝ) :=
  {p | p ∈ Set.Icc (0, 0) (1 / 2, 1 / 2) ∧ p.2 ≤ p.1 ∧
    1 - p.1 - p.2 ≤ p.1 ∧ p.1 ^ 2 + p.2 ^ 2 = 2 * ε}
theorem profileFiber_isCompact (ε : ℝ) : IsCompact (profileFiber ε) := by
  have hc : IsClosed (profileFiber ε) :=
    isClosed_Icc.inter ((isClosed_le continuous_snd continuous_fst).inter
      ((isClosed_le (by fun_prop) continuous_fst).inter (isClosed_eq (by fun_prop) continuous_const)))
  exact isCompact_Icc.of_isClosed_subset hc (fun _ hp => hp.1)
theorem exists_quadratic_maximum {ε : ℝ} (hne : (profileFiber ε).Nonempty) :
    ∃ p ∈ profileFiber ε, ∀ q ∈ profileFiber ε, quadraticCost q.1 q.2 ≤ quadraticCost p.1 p.2 := by
  obtain ⟨p, hp, hmax⟩ := (profileFiber_isCompact ε).exists_isMaxOn
    (f := fun q => quadraticCost q.1 q.2) hne (by
      unfold quadraticCost
      fun_prop)
  exact ⟨p, hp, fun q hq => hmax hq⟩
theorem profile_density_bounds {ε : ℝ} {p : ℝ × ℝ} (hp : p ∈ profileFiber ε) :
    ε ∈ Set.Icc (1 / 10 : ℝ) (1 / 4) := by
  have ha0 := hp.1.1.1
  have hb0 := hp.1.1.2
  have ha1 := hp.1.2.1
  have hb1 := hp.1.2.2
  have hsum : 1 ≤ 2 * p.1 + p.2 := by linarith [hp.2.2.1]
  constructor
  · nlinarith [sq_nonneg (p.1 - 2 * p.2), hp.2.2.2]
  · nlinarith [mul_nonneg ha0 (sub_nonneg.mpr ha1), mul_nonneg hb0 (sub_nonneg.mpr hb1), hp.2.2.2]
def circleA (a b t : ℝ) : ℝ := (a * (1 - t ^ 2) + 2 * b * t) / (1 + t ^ 2)
def circleB (a b t : ℝ) : ℝ := (b * (1 - t ^ 2) - 2 * a * t) / (1 + t ^ 2)
theorem circle_density (a b t : ℝ) :
    circleA a b t ^ 2 + circleB a b t ^ 2 = a ^ 2 + b ^ 2 := by
  have hd : 1 + t ^ 2 ≠ 0 := by positivity
  unfold circleA circleB
  field_simp
  ring
theorem circleA_hasDerivAt (a b : ℝ) : HasDerivAt (circleA a b) (2 * b) 0 := by
  have hi := hasDerivAt_id (0 : ℝ)
  have hn := ((hasDerivAt_const 0 (1 : ℝ)).sub (hi.pow 2)).const_mul a |>.add (hi.const_mul (2 * b))
  have hd := (hasDerivAt_const 0 (1 : ℝ)).add (hi.pow 2)
  convert hn.div hd (by norm_num) using 1
  · funext t
    rfl
  · norm_num [circleA]
theorem circleB_hasDerivAt (a b : ℝ) : HasDerivAt (circleB a b) (-2 * a) 0 := by
  have hi := hasDerivAt_id (0 : ℝ)
  have hn := ((hasDerivAt_const 0 (1 : ℝ)).sub (hi.pow 2)).const_mul b |>.sub (hi.const_mul (2 * a))
  have hd := (hasDerivAt_const 0 (1 : ℝ)).add (hi.pow 2)
  convert hn.div hd (by norm_num) using 1
  · funext t
    rfl
  · norm_num [circleB]
theorem stationary_of_quadratic_max {ε a b : ℝ}
    (hp : (a, b) ∈ profileFiber ε)
    (hmax : ∀ q ∈ profileFiber ε, quadraticCost q.1 q.2 ≤ quadraticCost a b)
    (hb : 0 < b) (hab : b < a) (ha : a < 1 / 2) (hm : 1 - a - b < a) :
    2 * a ^ 2 + 8 * a * b - 2 * b ^ 2 - a - 3 * b = 0 := by
  let U : Set (ℝ × ℝ) := {q | 0 < q.2 ∧ q.2 < q.1 ∧ q.1 < 1 / 2 ∧ 1 - q.1 - q.2 < q.1}
  have hU : IsOpen U :=
    (isOpen_lt (continuous_const (y := (0 : ℝ))) continuous_snd).inter
      ((isOpen_lt continuous_snd continuous_fst).inter
        ((isOpen_lt continuous_fst (continuous_const (y := (1/2 : ℝ)))).inter (isOpen_lt (show Continuous (fun q : ℝ × ℝ => 1-q.1-q.2) by fun_prop) continuous_fst)))
  have hc : ContinuousAt (fun t : ℝ => (circleA a b t, circleB a b t)) 0 := by
    unfold circleA circleB
    fun_prop (disch := positivity)
  have hnear : ∀ᶠ t in nhds (0 : ℝ), (circleA a b t, circleB a b t) ∈ U := by
    apply hc.eventually
    apply hU.mem_nhds
    simpa [U, circleA, circleB] using And.intro hb (And.intro hab (And.intro ha hm))
  have hlocal : IsLocalMax (fun t => quadraticCost (circleA a b t) (circleB a b t)) 0 := by
    change ∀ᶠ t in nhds (0 : ℝ), _ ≤ _
    filter_upwards [hnear] with t ht
    have hmem : (circleA a b t, circleB a b t) ∈ profileFiber ε := by
      refine ⟨⟨⟨?_, ht.1.le⟩, ⟨ht.2.2.1.le, ?_⟩⟩, ht.2.1.le, ht.2.2.2.le, ?_⟩
      · exact ht.1.le.trans ht.2.1.le
      · exact ht.2.1.le.trans ht.2.2.1.le
      · rw [circle_density]
        exact hp.2.2.2
    simpa [circleA, circleB] using hmax _ hmem
  have hA := circleA_hasDerivAt a b
  have hB := circleB_hasDerivAt a b
  have hder := ((((((hA.pow 2).const_mul (-5 / 6 : ℝ)).add
    ((hB.pow 2).const_mul (1 / 2))).add ((hA.mul hB).const_mul (2 / 3))).add hA).sub
      (hB.const_mul (1 / 3))).sub_const (1 / 6)
  have hder' : HasDerivAt (fun t => quadraticCost (circleA a b t) (circleB a b t))
      (-(2 / 3) * (2 * a ^ 2 + 8 * a * b - 2 * b ^ 2 - a - 3 * b)) 0 := by
    convert hder using 1
    · funext t
      change quadraticCost (circleA a b t) (circleB a b t) =
        (-5 / 6) * circleA a b t ^ 2 + (1 / 2) * circleB a b t ^ 2 +
          (2 / 3) * (circleA a b t * circleB a b t) + circleA a b t -
            (1 / 3) * circleB a b t - 1 / 6
      rw [quadraticCost_expansion]
      ring
    · norm_num [circleA, circleB]
      ring
  have hzero := hlocal.hasDerivAt_eq_zero hder'
  linarith
theorem stationary_profile_classification {ε a b : ℝ}
    (hp : (a, b) ∈ profileFiber ε) (hab : b < a) (ha : a < 1 / 2)
    (hstat : 2 * a ^ 2 + 8 * a * b - 2 * b ^ 2 - a - 3 * b = 0) :
    ∃ z ∈ Set.Icc (2 / 3 : ℝ) (4 / 5),
      ε = Benchmark.twoHeadDensity z ∧ quadraticCost a b = Benchmark.twoHeadValue z := by
  let m := 1 - a - b
  have hm : 0 < m := by
    dsimp [m]
    linarith [hp.2.1]
  let z := (a - b) / m
  have hz0 : 0 < z := div_pos (sub_pos.mpr hab) hm
  have hz1 : z < 1 := (div_lt_one hm).mpr (by
    dsimp [m]
    linarith)
  have hzm : z * m = a - b := div_mul_cancel₀ _ hm.ne'
  have hae : a = (1 - m + z * m) / 2 := by
    dsimp [m] at ⊢
    nlinarith [hzm]
  have hbe : b = (1 - m - z * m) / 2 := by
    dsimp [m] at ⊢
    nlinarith [hzm]
  have hconstraint : m * (3 - z) ≤ 1 := by nlinarith [hp.2.2.1, hae]
  have hid : 2 * a ^ 2 + 8 * a * b - 2 * b ^ 2 - a - 3 * b =
      -m * (2 - 3 * z + 2 * m * (z ^ 2 + z - 1)) := by
    rw [hae, hbe]
    ring
  have hs : 2 - 3 * z + 2 * m * (z ^ 2 + z - 1) = 0 := by
    have hprod : m * (2 - 3 * z + 2 * m * (z ^ 2 + z - 1)) = 0 := by
      linarith [hid]
    exact (mul_eq_zero.mp hprod).resolve_left hm.ne'
  have hzg : 2 / 3 < z := by
    by_contra h
    have hz : z ≤ 2 / 3 := le_of_not_gt h
    by_cases hD : z ^ 2 + z - 1 < 0
    · have hbase : 0 < (z - 1) * (5 * z - 4) :=
        mul_pos_of_neg_of_neg (by linarith) (by linarith)
      have hmul := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hconstraint) hD.le
      have hsmul := congrArg (fun v : ℝ => v * (3 - z)) hs
      nlinarith
    · have hnonneg := mul_nonneg hm.le (le_of_not_gt hD)
      have heq : z = 2 / 3 := by nlinarith
      rw [heq] at hs
      nlinarith
  have hD : 0 < z ^ 2 + z - 1 := by
    simpa [Benchmark.twoHeadDenominator] using Benchmark.twoHeadDenominator_pos hzg.le
  have hzu : z ≤ 4 / 5 := by
    have hmul := mul_nonneg hD.le (sub_nonneg.mpr hconstraint)
    have hsmul := congrArg (fun v : ℝ => v * (3 - z)) hs
    have hprod : 0 ≤ (z - 1) * (5 * z - 4) := by nlinarith
    by_contra h
    have hnegative := mul_neg_of_neg_of_pos (sub_neg.mpr hz1) (by linarith : 0 < 5 * z - 4)
    linarith
  have hD0 : z ^ 2 + z - 1 ≠ 0 := ne_of_gt hD
  have haform : a = z * (5 * z - 3) / (4 * (z ^ 2 + z - 1)) := by
    apply (eq_div_iff (mul_ne_zero (by norm_num) hD0)).mpr
    have haeD := congrArg (fun v : ℝ => v * (2 * (z ^ 2 + z - 1))) hae
    have hsz := congrArg (fun v : ℝ => v * z) hs
    nlinarith
  have hbform : b = z * (1 - z) / (4 * (z ^ 2 + z - 1)) := by
    apply (eq_div_iff (mul_ne_zero (by norm_num) hD0)).mpr
    have hbeD := congrArg (fun v : ℝ => v * (2 * (z ^ 2 + z - 1))) hbe
    have hsz := congrArg (fun v : ℝ => v * z) hs
    nlinarith
  refine ⟨z, ⟨hzg.le, hzu⟩, ?_, ?_⟩
  · have he : Benchmark.twoHeadDensity z = (a ^ 2 + b ^ 2) / 2 := by
      rw [haform, hbform]
      unfold Benchmark.twoHeadDensity Benchmark.twoHeadDenominator
      field_simp [hD0]
      ring
    rw [he]
    nlinarith [hp.2.2.2]
  · rw [haform, hbform]
    unfold quadraticCost Benchmark.twoHeadValue Benchmark.twoHeadDensity Benchmark.twoHeadDenominator
    generalize hq : z ^ 2 + z - 1 = q at hD0 ⊢
    field_simp [hD0]
    rw [← hq]
    ring
theorem epsilon_le_twoHeadCurve {ε : ℝ} (hε : ε ∈ Set.Icc (1 / 10 : ℝ) (1 / 4)) :
    ε ≤ Benchmark.twoHeadCurve ε := by
  by_cases hc : ε ≤ Benchmark.epsilonC
  · have hr := Real.sqrt_nonneg (2 * ε)
    have hrsq := Real.sq_sqrt (show 0 ≤ 2 * ε by linarith [hε.1])
    have hbounds : Real.sqrt (2 * ε) ∈ Set.Icc (1 / 3 : ℝ) (1 / 2) := by
      constructor <;> nlinarith [hε.1, hc.trans Benchmark.epsilonC_bounds.2]
    have hvalue := Benchmark.splitValue_on_cell (r := Real.sqrt (2 * ε)) 1
      (by
        norm_num only [Nat.cast_one]
        exact hbounds)
    have hprod : 0 ≤ (1 - 2 * Real.sqrt (2 * ε)) * (4 * Real.sqrt (2 * ε) - 1) :=
      mul_nonneg (by linarith [hbounds.2]) (by linarith [hbounds.1])
    rw [Benchmark.twoHeadCurve, ite_eq_right (by linarith [hε.1] : ε ≠ 0), ite_eq_left hc, hvalue]
    unfold Benchmark.splitPolynomial
    norm_num only [Nat.cast_one, Nat.cast_ofNat]
    nlinarith
  · have he := Benchmark.twoHeadInverse_spec
      (show ε ∈ Set.Icc Benchmark.epsilonC (1 / 4) from ⟨le_of_not_ge hc, hε.2⟩)
    have hval := Benchmark.twoHeadValue_ge_density ⟨he.1.1, he.1.2.trans Benchmark.zC_spec.1.2⟩
    rw [Benchmark.twoHeadCurve, ite_eq_right (by linarith [hε.1] : ε ≠ 0), ite_eq_right hc]
    rwa [he.2] at hval
theorem quadraticCost_le_split_of_tail_boundary {ε a b : ℝ}
    (hp : (a, b) ∈ profileFiber ε) (htail : 1 - a - b = a) :
    quadraticCost a b ≤ Benchmark.splitValue (Real.sqrt (2 * ε)) := by
  have ha0 := hp.1.1.1
  have hb0 := hp.1.1.2
  have ha1 := hp.1.2.1
  have hab := hp.2.1
  have ha3 : 1 / 3 ≤ a := by linarith
  have hr := Real.sqrt_nonneg (2 * ε)
  have hrsq : Real.sqrt (2 * ε) ^ 2 = a ^ 2 + b ^ 2 := by
    rw [Real.sq_sqrt (by linarith [profile_density_bounds hp |>.1] : 0 ≤ 2 * ε)]
    exact hp.2.2.2.symm
  have hra : a ≤ Real.sqrt (2 * ε) := by nlinarith [sq_nonneg b]
  have hrab : Real.sqrt (2 * ε) ≤ a + b := by nlinarith [mul_nonneg ha0 hb0]
  have hsum : Real.sqrt (2 * ε) + a ≤ 1 := by linarith
  have hupper : Real.sqrt (2 * ε) ≤ 1 / 2 := by
    have hprod := mul_nonneg (show 0 ≤ 1 / 2 - a by linarith)
      (show 0 ≤ 5 * a - 3 / 2 by linarith)
    have hbe : b = 1 - 2 * a := by linarith
    rw [hbe] at hrsq
    nlinarith
  have hcell : Real.sqrt (2 * ε) ∈ Set.Icc (1 / 3 : ℝ) (1 / 2) := ⟨ha3.trans hra, hupper⟩
  rw [Benchmark.splitValue_on_cell (r := Real.sqrt (2 * ε)) 1
    (by
      norm_num only [Nat.cast_one]
      exact hcell)]
  have hcost : quadraticCost a b = a ^ 2 / 2 + a * b / 3 := by
    unfold quadraticCost
    rw [htail]
    ring
  rw [hcost]
  unfold Benchmark.splitPolynomial
  norm_num only [Nat.cast_one, Nat.cast_ofNat]
  have hprod := mul_nonneg (sub_nonneg.mpr hra) (show 0 ≤ 1 - Real.sqrt (2 * ε) - a by linarith)
  nlinarith
set_option maxHeartbeats 1200000 in
theorem quadraticCost_le_twoHeadCurve {ε a b : ℝ} (hp : (a, b) ∈ profileFiber ε) :
    quadraticCost a b ≤ Benchmark.twoHeadCurve ε := by
  by_contra h
  have hgap := lt_of_not_ge h
  obtain ⟨⟨A, B⟩, hAB, hmax⟩ := exists_quadratic_maximum ⟨(a, b), hp⟩
  have hlarge : Benchmark.twoHeadCurve ε < quadraticCost A B := hgap.trans_le (hmax (a,b) hp)
  have hε := profile_density_bounds hAB
  have hεcurve := epsilon_le_twoHeadCurve hε
  have hA : A < 1 / 2 := by
    by_contra hA
    have heq : A = 1 / 2 := le_antisymm hAB.1.2.1 (le_of_not_gt hA)
    have hcost : quadraticCost A B = ε := by
      rw [quadraticCost_expansion, heq]
      have hq : A^2+B^2=2*ε := hAB.2.2.2
      rw [heq] at hq
      linarith only [hq]
    rw [hcost] at hlarge
    exact (not_lt_of_ge hεcurve) hlarge
  have hBA : B < A := by
    by_contra hBA
    have heq : B = A := le_antisymm hAB.2.1 (le_of_not_gt hBA)
    have hcost : quadraticCost A B ≤ ε := by
      rw [quadraticCost_expansion, heq]
      have hq : A^2+B^2=2*ε := hAB.2.2.2
      rw [heq] at hq
      linarith only [hq, sq_nonneg (1 - 2 * A)]
    exact (not_lt_of_ge (hcost.trans hεcurve)) hlarge
  have hB : 0 < B := by
    have hB0 := hAB.1.1.2
    linarith only [hAB.2.2.1,hA]
  have hm : 1 - A - B < A := by
    by_contra hm
    have heq : 1 - A - B = A := le_antisymm hAB.2.2.1 (le_of_not_gt hm)
    have hcost := (quadraticCost_le_split_of_tail_boundary hAB heq).trans
      (Benchmark.splitValue_le_twoHeadCurve ⟨by linarith only [hε.1], hε.2⟩)
    exact (not_lt_of_ge hcost) hlarge
  have hstationary := stationary_of_quadratic_max hAB hmax hB hBA hA hm
  obtain ⟨z, hz, heq, hcost⟩ := stationary_profile_classification hAB hBA hA hstationary
  have hupper := Benchmark.twoHeadValue_le_twoHeadCurve_density hz
  have hu := hcost.trans_le (hupper.trans_eq (congrArg Benchmark.twoHeadCurve heq.symm))
  exact (not_lt_of_ge hu) hlarge
def indexGap (j : ℕ) (z : ℝ) : ℝ :=
  -z ^ 2 / 2 + 2 * z / ((j : ℝ) + 1) - 1 / ((j : ℝ) * ((j : ℝ) + 1))
theorem indexGap_le_one_twenty_fourth {j : ℕ} (hj : 3 ≤ j) (z : ℝ) :
    indexGap j z ≤ 1 / 24 := by
  have hj3 : (3 : ℝ) ≤ j := by exact_mod_cast hj
  have hj0 : (j : ℝ) ≠ 0 := by positivity
  have hj1 : (j : ℝ) + 1 ≠ 0 := by positivity
  have hid : indexGap j z = ((j : ℝ) - 1) / ((j : ℝ) * ((j : ℝ) + 1) ^ 2) -
      (z - 2 / ((j : ℝ) + 1)) ^ 2 / 2 := by
    unfold indexGap
    field_simp
    ring
  have hconstant : ((j : ℝ) - 1) / ((j : ℝ) * ((j : ℝ) + 1) ^ 2) ≤ 1 / 24 := by
    apply (div_le_iff₀ (by positivity : 0 < (j : ℝ) * ((j : ℝ) + 1) ^ 2)).mpr
    have hprod := mul_nonneg (show 0 ≤ (j : ℝ) - 3 by linarith)
      (show 0 ≤ (j : ℝ) ^ 2 + 5 * (j : ℝ) - 8 by nlinarith)
    nlinarith
  rw [hid]
  nlinarith [sq_nonneg (z - 2 / ((j : ℝ) + 1))]
theorem exists_half_parameter_profile {ε a b : ℝ}
    (hp : (a, b) ∈ profileFiber ε) (hdiff : a - b ≤ (1 - a - b) / 2) :
    ∃ u ∈ Set.Icc (1 - a - b) (2 / 5 : ℝ),
      (1 / 2 - u / 4, 1 / 2 - 3 * u / 4) ∈ profileFiber ε ∧
        quadraticCost (1 / 2 - u / 4) (1 / 2 - 3 * u / 4) = ε + u ^ 2 / 24 := by
  let m := 1 - a - b
  let f : ℝ → ℝ := fun u => ((1 - u) ^ 2 + u ^ 2 / 4) / 4
  have hm0 : 0 ≤ m := by
    dsimp [m]
    linarith [hp.1.2.1, hp.1.2.2]
  have hm4 : m ≤ 2 / 5 := by
    dsimp [m] at ⊢
    linarith [hp.2.2.1]
  have heupper : ε ≤ f m := by
    have hprod := mul_nonneg (show 0 ≤ m / 2 - (a - b) by
      dsimp [m]
      linarith)
      (show 0 ≤ m / 2 + (a - b) by linarith [hp.2.1])
    dsimp [f, m] at *
    nlinarith [hp.2.2.2]
  have helower : f (2 / 5) ≤ ε := by
    dsimp [f]
    norm_num
    exact (profile_density_bounds hp).1
  obtain ⟨u, hu, heq⟩ := intermediate_value_Icc' hm4
    (show ContinuousOn f (Set.Icc m (2 / 5)) by
      dsimp [f]
      fun_prop) ⟨helower, heupper⟩
  have hu0 : 0 ≤ u := hm0.trans hu.1
  refine ⟨u, hu, ?_, ?_⟩
  · refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_, ?_, ?_⟩
    · linarith [hu.2]
    · linarith [hu.2]
    · linarith
    · linarith
    · linarith
    · linarith [hu.2]
    · dsimp [f] at heq
      nlinarith
  · unfold quadraticCost
    dsimp [f] at heq
    nlinarith
theorem higher_index_cost_le_twoHeadCurve {ε a b : ℝ} {j : ℕ}
    (hp : (a, b) ∈ profileFiber ε) (hj : 3 ≤ j)
    (hdiff : a - b ≤ (1 - a - b) / 2) (z : ℝ) :
    ε + (1 - a - b) ^ 2 * indexGap j z ≤ Benchmark.twoHeadCurve ε := by
  obtain ⟨u, hu, hprofile, hcost⟩ := exists_half_parameter_profile hp hdiff
  have hm0 : 0 ≤ 1 - a - b := by linarith [hp.1.2.1, hp.1.2.2]
  have hsq : (1 - a - b) ^ 2 ≤ u ^ 2 := by nlinarith [hu.1]
  have hgap := mul_le_mul_of_nonneg_left (indexGap_le_one_twenty_fourth hj z)
    (sq_nonneg (1 - a - b))
  have hcurve := quadraticCost_le_twoHeadCurve hprofile
  rw [hcost] at hcurve
  nlinarith
def physicalCell (j : ℕ) (a b : ℝ) : ℝ :=
  a * b + (2 * (j : ℝ) * (a - b) * (1 - a - b) - (1 - a - b) ^ 2) /
    ((j : ℝ) * ((j : ℝ) + 1))
theorem physicalCell_two (a b : ℝ) : physicalCell 2 a b = quadraticCost a b := by
  unfold physicalCell quadraticCost
  norm_num
theorem physicalCell_gap {j : ℕ} (hj : 0 < j) {a b : ℝ} (hm : 1 - a - b ≠ 0) :
    physicalCell j a b = (a ^ 2 + b ^ 2) / 2 +
      (1 - a - b) ^ 2 * indexGap j ((a - b) / (1 - a - b)) := by
  have hj0 : (j : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hj)
  have hj1 : (j : ℝ) + 1 ≠ 0 := by positivity
  unfold physicalCell indexGap
  field_simp
  ring
theorem cellValue_zero_normalization (j : ℕ) {x S : ℝ} (hD : 1 + x + S ≠ 0) :
    TwoHeadCountLaw.cellValue j 0 x S / (1 + x + S) ^ 2 =
      physicalCell j (1 / (1 + x + S)) (x / (1 + x + S)) := by
  unfold TwoHeadCountLaw.cellValue physicalCell
  norm_num only [Nat.cast_zero, zero_add, zero_mul, zero_div, sub_zero, one_mul]
  by_cases hj : j = 0
  · subst j
    simp
    field_simp
  · have hj0 : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hj
    have hj1 : (j : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring
theorem cellValue_zero_le_twoHeadCurve {j : ℕ} {x S : ℝ}
    (hx : 0 ≤ x) (hx1 : x < 1) (hS : 0 < S) (hS1 : S ≤ 1)
    (hanchor : 1 / (1 + x + S) ≤ 1 / 2) (hj : 2 ≤ j)
    (hjlo : ((j : ℝ) - 1) * (1 - x) ≤ S) :
    TwoHeadCountLaw.cellValue j 0 x S / (1 + x + S) ^ 2 ≤
      Benchmark.twoHeadCurve ((1 + x ^ 2) / (2 * (1 + x + S) ^ 2)) := by
  have hD : 0 < 1 + x + S := by positivity
  let a := 1 / (1 + x + S)
  let b := x / (1 + x + S)
  let ε := (1 + x ^ 2) / (2 * (1 + x + S) ^ 2)
  have ha : 0 < a := one_div_pos.mpr hD
  have hb : 0 ≤ b := div_nonneg hx hD.le
  have hba : b ≤ a := (div_le_div_iff_of_pos_right hD).mpr hx1.le
  have hm : 1 - a - b = S / (1 + x + S) := by
    dsimp [a, b]
    field_simp
    ring
  have hmass : 1 - a - b ≤ a := by
    rw [hm]
    exact (div_le_div_iff_of_pos_right hD).mpr hS1
  have hε : a ^ 2 + b ^ 2 = 2 * ε := by
    dsimp [a, b, ε]
    field_simp
  have hp : (a, b) ∈ profileFiber ε :=
    ⟨⟨⟨ha.le, hb⟩, ⟨hanchor, hba.trans hanchor⟩⟩, hba, hmass, hε⟩
  rw [cellValue_zero_normalization j hD.ne']
  change physicalCell j a b ≤ Benchmark.twoHeadCurve ε
  by_cases hj2 : j = 2
  · rw [hj2, physicalCell_two]
    exact quadraticCost_le_twoHeadCurve hp
  · have hj3 : 3 ≤ j := by omega
    have hj3r : (3 : ℝ) ≤ j := by exact_mod_cast hj3
    have htwo : 2 * (1 - x) ≤ S := by
      nlinarith [mul_nonneg (show 0 ≤ (j : ℝ) - 3 by linarith)
        (show 0 ≤ 1 - x by linarith)]
    have hdiff : a - b ≤ (1 - a - b) / 2 := by
      rw [hm]
      dsimp [a, b]
      apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
      apply (le_div_iff₀ hD).mpr
      field_simp
      nlinarith
    rw [physicalCell_gap (by omega : 0 < j) (by
      rw [hm]
      positivity), hε]
    have h := higher_index_cost_le_twoHeadCurve hp hj3 hdiff ((a - b) / (1 - a - b))
    nlinarith
theorem selected_cell_zero_le_twoHeadCurve {x S : ℝ}
    (hx : 0 ≤ x) (hx1 : x < 1) (hS : 0 < S) (hS1 : S < 1)
    (hanchor : 1 / (1 + x + S) < 1 / 2) :
    TwoHeadCountLaw.cellValue (TwoHeadCountLaw.selectedIndex x S) 0 x S / (1 + x + S) ^ 2 ≤
      Benchmark.twoHeadCurve ((1 + x ^ 2) / (2 * (1 + x + S) ^ 2)) := by
  have hfloor : ⌊S⌋₊ = 0 := Nat.floor_eq_zero.mpr hS1
  have hspec := TwoHeadCountLaw.selectedIndex_spec hx hx1 hS
  rw [hfloor] at hspec
  have hD : 0 < 1 + x + S := by positivity
  have hsmall : 1 - x < S := by
    have h := (div_lt_iff₀ hD).mp hanchor
    linarith
  have hcond : TwoHeadCountLaw.conditionalMoment x S 0 = S ^ 2 / (1 - x) := by
    simp [TwoHeadCountLaw.conditionalMoment, TwoHeadCountLaw.floorMoment]
  rw [hcond] at hspec
  have hupper := (div_le_iff₀ (show 0 < 1 - x by linarith)).mp hspec.2.2.2
  have hj : 2 ≤ TwoHeadCountLaw.selectedIndex x S := by
    by_contra h
    have hj1 : TwoHeadCountLaw.selectedIndex x S = 1 := by omega
    rw [hj1] at hupper
    norm_num at hupper
    nlinarith
  have hlower := (lt_div_iff₀ (show 0 < 1 - x by linarith)).mp hspec.2.2.1
  have hjlo : ((TwoHeadCountLaw.selectedIndex x S : ℝ) - 1) * (1 - x) ≤ S := by
    nlinarith
  exact cellValue_zero_le_twoHeadCurve hx hx1 hS hS1.le hanchor.le hj hjlo
theorem actual_value_zero_le_twoHeadCurve {x S : ℝ}
    (hx : 0 ≤ x) (hx1 : x < 1) (hS : 0 < S) (hS1 : S < 1)
    (hanchor : 1 / (1 + x + S) < 1 / 2) :
    MultipartiteDust.value (fun _ : Fin 1 => x) S / (1 + x + S) ^ 2 ≤
      Benchmark.twoHeadCurve ((1 + x ^ 2) / (2 * (1 + x + S) ^ 2)) := by
  rw [TwoHeadCountLaw.value_eq_selected hx hx1 hS, Nat.floor_eq_zero.mpr hS1]
  exact selected_cell_zero_le_twoHeadCurve hx hx1 hS hS1 hanchor
theorem actual_value_zero_le_benchmark {x S : ℝ}
    (hx : 0 ≤ x) (hx1 : x < 1) (hS : 0 < S) (hS1 : S < 1)
    (hanchor : 1 / (1 + x + S) < 1 / 2) :
    MultipartiteDust.value (fun _ : Fin 1 => x) S / (1 + x + S) ^ 2 ≤
      benchmark (1 / 2 - (1 + x ^ 2) / (2 * (1 + x + S) ^ 2)) := by
  have hD : 0 < 1 + x + S := by positivity
  have hD2 : 2 < 1 + x + S := by
    have h := (div_lt_iff₀ hD).mp hanchor
    linarith
  have hε0 : 0 < (1 + x ^ 2) / (2 * (1 + x + S) ^ 2) := by positivity
  have hε1 : (1 + x ^ 2) / (2 * (1 + x + S) ^ 2) < 1 / 4 := by
    apply (div_lt_iff₀ (by positivity : 0 < 2 * (1 + x + S) ^ 2)).mpr
    nlinarith [mul_nonneg hx (show 0 ≤ 1 - x by linarith)]
  have hquarter : ¬1 / 2 - (1 + x ^ 2) / (2 * (1 + x + S) ^ 2) ≤ 1 / 4 := by linarith
  have hhalf : 1 / 2 - (1 + x ^ 2) / (2 * (1 + x + S) ^ 2) < 1 / 2 := by linarith
  rw [benchmark, ite_eq_right hquarter, ite_eq_left hhalf]
  have hid : 1 / 2 - (1 / 2 - (1 + x ^ 2) / (2 * (1 + x + S) ^ 2)) =
      (1 + x ^ 2) / (2 * (1 + x + S) ^ 2) := by ring
  rw [hid]
  exact (actual_value_zero_le_twoHeadCurve hx hx1 hS hS1 hanchor).trans (le_max_right _ _)
end Erdos1017.TwoHeadInteriorComparison
end
end
-- BenchmarkSplitComparison
section
namespace Erdos1017.Benchmark
theorem splitValue_le_benchmark {d : ℝ} (hd : d ∈ Set.Icc (1 / 4 : ℝ) (1 / 2)) :
    splitValue (Real.sqrt (1 - 2 * d)) ≤ benchmark d := by
  by_cases hhalf : d = 1 / 2
  · subst d
    norm_num [splitValue]
  have hdhalf : d < 1 / 2 := lt_of_le_of_ne hd.2 hhalf
  have hr0 := Real.sqrt_nonneg (1 - 2 * d)
  have hrsq := Real.sq_sqrt (show 0 ≤ 1 - 2 * d by linarith)
  by_cases hlow : d ≤ 3 / 8
  · have hr : Real.sqrt (1 - 2 * d) ∈ Set.Icc (1 / 2 : ℝ) 1 := by
      constructor <;> nlinarith [hd.1]
    have hsplit := splitValue_on_cell 0 (r := Real.sqrt (1 - 2 * d)) (by
      norm_num only [Nat.cast_zero, zero_add, one_div_one]
      exact hr)
    have hbound : splitValue (Real.sqrt (1 - 2 * d)) ≤ 1 / 2 - d := by
      rw [hsplit]
      norm_num [splitPolynomial]
      nlinarith [sq_nonneg (Real.sqrt (1 - 2 * d) - 1 / 2)]
    exact hbound.trans (benchmark_ge_missing_of_low ⟨hd.1, hlow⟩)
  · have hdlo : 3 / 8 < d := lt_of_not_ge hlow
    have hquarter : 1 / 4 < d := by linarith
    have hepos : 0 < 1 / 2 - d := by linarith
    have hsqrt : Real.sqrt (2 * (1 / 2 - d)) = Real.sqrt (1 - 2 * d) := by
      congr 1
      ring
    have hmax : mixedCurve (1 / 2 - d) ≤ benchmark d := by
      simp only [benchmark, not_le.mpr hquarter, ite_false, hdhalf, ite_true]
      exact le_max_left _ _
    by_cases he : 1 / 2 - d ≤ epsilonStar
    · have heq : mixedCurve (1 / 2 - d) = splitValue (Real.sqrt (1 - 2 * d)) := by
        simp only [mixedCurve, he, ite_true, hsqrt]
      rwa [heq] at hmax
    · have heS : epsilonStar < 1 / 2 - d := lt_of_not_ge he
      have heD : 1 / 2 - d ≤ epsilonD := by linarith [eighth_lt_epsilonD]
      have hr : Real.sqrt (2 * (1 / 2 - d)) ∈ Set.Icc (1 / 3 : ℝ) (1 / 2) := by
        rw [hsqrt]
        constructor <;> nlinarith [two_twenty_fifths_lt_epsilonStar]
      have hsplit := split_lt_mixedCurve ⟨heS, heD⟩ hr
      rw [hsqrt] at hsplit
      exact hsplit.le.trans hmax
theorem benchmark_ge_missing {d : ℝ} (hd : d ∈ Set.Icc (1 / 4 : ℝ) (1 / 2)) :
    1 / 2 - d ≤ benchmark d := by
  by_cases hlow : d ≤ 3 / 8
  · exact benchmark_ge_missing_of_low ⟨hd.1, hlow⟩
  have hdhi : 3 / 8 < d := lt_of_not_ge hlow
  have hr0 := Real.sqrt_nonneg (1 - 2 * d)
  have hrsq := Real.sq_sqrt (show 0 ≤ 1 - 2 * d by linarith [hd.2])
  have hrhi : Real.sqrt (1 - 2 * d) ≤ 1 / 2 := by nlinarith
  have hlower := TwoHeadFamilyBoundary.splitValue_lower_bound
    (show Real.sqrt (1 - 2 * d) ∈ Set.Icc (0 : ℝ) 1 from ⟨hr0, by linarith⟩)
  have hgap := mul_nonneg (sq_nonneg (Real.sqrt (1 - 2 * d)))
    (show 0 ≤ 1 / 2 - Real.sqrt (1 - 2 * d) by linarith)
  have hbase : 1 / 2 - d ≤ splitValue (Real.sqrt (1 - 2 * d)) := by nlinarith
  exact hbase.trans (splitValue_le_benchmark hd)
theorem twoHeadCurve_le_benchmark {d : ℝ} (hd : d ∈ Set.Icc (1 / 4 : ℝ) (1 / 2)) :
    twoHeadCurve (1 / 2 - d) ≤ benchmark d := by
  by_cases hhalf : d = 1 / 2
  · subst d
    norm_num
  by_cases hquarter : d = 1 / 4
  · subst d
    norm_num [benchmark]
  have hdhalf : d < 1 / 2 := lt_of_le_of_ne hd.2 hhalf
  have hdquarter : 1 / 4 < d := lt_of_le_of_ne hd.1 (Ne.symm hquarter)
  simp only [benchmark, not_le.mpr hdquarter, ite_false, hdhalf, ite_true]
  exact le_max_right _ _
end Erdos1017.Benchmark
end
-- TwoHeadFamilyUpper
section
noncomputable section
open scoped BigOperators
namespace Erdos1017.TwoHeadFamilyUpper
theorem normalized_value_le_benchmark {x S : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hS : 0 ≤ S)
    (hd : 1 / 2 - (1 + x ^ 2) / (2 * (1 + x + S) ^ 2) ∈
      Set.Icc (1 / 4 : ℝ) (1 / 2)) :
    MultipartiteDust.value (fun _ : Fin 1 => x) S / (1 + x + S) ^ 2 ≤
      benchmark (1 / 2 - (1 + x ^ 2) / (2 * (1 + x + S) ^ 2)) := by
  let M := 1 + x + S
  let e := (1 + x ^ 2) / (2 * M ^ 2)
  let d := 1 / 2 - e
  have hM : 0 < M := by dsimp [M]; linarith [hx.1]
  change d ∈ Set.Icc (1 / 4 : ℝ) (1 / 2) at hd
  change MultipartiteDust.value (fun _ : Fin 1 => x) S / M ^ 2 ≤ benchmark d
  have hmissing : e ≤ benchmark d := by
    have h := Benchmark.benchmark_ge_missing hd
    simpa only [d, sub_sub_cancel] using h
  by_cases hx1 : x = 1
  · have hvalue : MultipartiteDust.value (fun _ : Fin 1 => x) S = 1 := by
      rw [hx1, TwoHeadCountLaw.value_unit_head hS]
    have heq : MultipartiteDust.value (fun _ : Fin 1 => x) S / M ^ 2 = e := by
      rw [hvalue]
      dsimp only [e]
      rw [hx1]
      field_simp
      ring
    rw [heq]
    exact hmissing
  have hxlt : x < 1 := lt_of_le_of_ne hx.2 hx1
  by_cases hshort : x + S ≤ 1
  · have h := TwoHeadFamilyBoundary.normalized_value_le_missing hx.1 hS hshort
    exact h.trans hmissing
  have htotal : 1 < x + S := lt_of_not_ge hshort
  by_cases htail : 1 ≤ S
  · have h := TwoHeadTailComparison.actual_value_le_split hx.1 hxlt htail
    have hsqrt : Real.sqrt (1 - 2 * d) = Real.sqrt (1 + x ^ 2) / M := by
      have he : 0 ≤ e := by dsimp [e]; positivity
      have hrad : 0 ≤ 1 - 2 * d := by dsimp [d]; linarith
      apply (Real.sqrt_eq_iff_eq_sq hrad (by positivity)).mpr
      rw [div_pow, Real.sq_sqrt (show 0 ≤ 1 + x ^ 2 by positivity)]
      dsimp [d, e]
      field_simp
      ring
    have hsplit := Benchmark.splitValue_le_benchmark hd
    rw [hsqrt] at hsplit
    exact h.trans hsplit
  · have hSpos : 0 < S := by linarith [hx.2]
    have hSlt : S < 1 := lt_of_not_ge htail
    have hanchor : 1 / (1 + x + S) < 1 / 2 := by
      apply (div_lt_iff₀ hM).mpr
      linarith
    exact TwoHeadInteriorComparison.actual_value_zero_le_benchmark hx.1 hxlt hSpos hSlt hanchor
end Erdos1017.TwoHeadFamilyUpper
namespace Erdos1017.MultipartiteProfiles
theorem oneHeadValue_le_benchmark {L : ℝ} {x : Profile} (hx : x ∈ space L)
    (hd : density x ∈ Set.Icc (1 / 4 : ℝ) (1 / 2)) :
    oneHeadValue x.1 (∑' i, (x.2 i) ^ 2) / (1 + x.1) ^ 2 ≤ benchmark (density x) := by
  let Q := ∑' i, (x.2 i) ^ 2
  have hmass := oneHead_mass_bounds hx
  have hQ : 0 ≤ Q := tsum_nonneg (fun _ => sq_nonneg _)
  have hsqrt : (Real.sqrt Q) ^ 2 = Q := Real.sq_sqrt hQ
  have htotal : 1 + Real.sqrt Q + (x.1 - Real.sqrt Q) = 1 + x.1 := by ring
  have hdensity : 1 / 2 - (1 + (Real.sqrt Q) ^ 2) /
      (2 * (1 + Real.sqrt Q + (x.1 - Real.sqrt Q)) ^ 2) = density x := by
    rw [htotal, hsqrt]
    rfl
  have h := TwoHeadFamilyUpper.normalized_value_le_benchmark
    ⟨hmass.1, hmass.2.1⟩ hmass.2.2 (by rwa [hdensity])
  rw [hdensity, htotal] at h
  rw [oneHeadValue_eq_finite]
  exact h
end Erdos1017.MultipartiteProfiles
end
end
-- MultipartiteBenchmarkTheorem
section
noncomputable section
namespace Erdos1017.MultipartiteProfiles
theorem normalizedValue_le_benchmark {L : ℝ} {x : Profile} (hx : x ∈ space L) :
    normalizedValue x ≤ benchmark (density x) :=
  normalizedValue_le_benchmark_of_oneHead_family_bound
    (fun _ _ hy hd => oneHeadValue_le_benchmark hy hd) hx
end Erdos1017.MultipartiteProfiles
namespace Erdos1017.MultipartiteCountableDual
open scoped BigOperators
theorem normalized_value_le_benchmark (p : ℕ → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hp1 : ∀ i, p i ≤ 1) (hsum : Summable p) (s : ℝ) (hs : 0 ≤ s)
    (hQ : (∑' i, (p i) ^ 2) ≤ 1) :
    value p s / (1 + (s + ∑' i, p i)) ^ 2 ≤
      benchmark (1 / 2 - (1 + ∑' i, (p i) ^ 2) / (2 * (1 + (s + ∑' i, p i)) ^ 2)) := by
  obtain ⟨x, hx, hxT, _, hxQ, hxvalue⟩ := MultipartiteProfiles.exists_sorted_representative
    p hp hp1 hsum s hs (s + ∑' i, p i) le_rfl hQ
  have h := MultipartiteProfiles.normalizedValue_le_benchmark hx
  unfold MultipartiteProfiles.normalizedValue MultipartiteProfiles.density MultipartiteProfiles.missingDensity at h
  rwa [hxT, hxQ, ← hxvalue] at h
end Erdos1017.MultipartiteCountableDual
end
end
-- FiniteMultipartiteBenchmark
section
noncomputable section
open scoped BigOperators
namespace Erdos1017.Multipartite
private theorem exists_reindexed_primal {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (e : ι ≃ κ) (a : κ → ℝ) (w : Selection ι → ℝ)
    (hw : PrimalFeasible (fun i => a (e i)) w) :
    ∃ v, PrimalFeasible a v ∧ cost v = cost w := by
  classical
  let E := Equiv.arrowCongr e (Equiv.refl Bool)
  let v : Selection κ → ℝ := fun X => w (E.symm X)
  have hsum (f : Selection κ → ℝ) : (∑ X, v X * f X) = ∑ X, w X * f (E X) := by
    rw [← E.sum_comp]
    simp [v]
  refine ⟨v, ⟨fun X => hw.1 _, ?_, ?_⟩, ?_⟩
  · intro X hX
    apply hw.2.1
    rintro ⟨i, j, hij, hi, hj⟩
    apply hX
    exact ⟨e i, e j, fun h => hij (e.injective h), hi, hj⟩
  · intro i j hij
    rw [hsum]
    simpa [E, Equiv.arrowCongr_apply] using
      hw.2.2 (e.symm i) (e.symm j) (fun h => hij (e.symm.injective h))
  · simpa [cost] using hsum (fun _ => 1)
theorem value_reindex {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (e : ι ≃ κ) (a : κ → ℝ) : value (fun i => a (e i)) = value a := by
  unfold value
  apply congrArg sInf
  ext c
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨v, hv, heq⟩ := exists_reindexed_primal e a w hw
    exact ⟨v, hv, heq⟩
  · rintro ⟨w, hw, rfl⟩
    have hw' : PrimalFeasible (fun i => (fun j => a (e j)) (e.symm i)) w := by
      simpa using hw
    obtain ⟨v, hv, heq⟩ := exists_reindexed_primal e.symm (fun j => a (e j)) w hw'
    exact ⟨v, hv, heq⟩
end Erdos1017.Multipartite
namespace Erdos1017.Selector
theorem value_le_zero_dust {m : ℕ} (p : Fin m → ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) : value p ≤ MultipartiteDust.value p 0 := by
  obtain ⟨D, hD, halpha, hbeta⟩ := exists_bounded_optimal p hp
  let C := DustCellBridge.coefficients D (fun _ => 0) ∅
  have hobj (q : Fin m → ℝ) (s : ℝ) :
      MultipartiteDust.objective q s C = objective q D := by
    rw [DustCellBridge.objective_eq_averagedValue]
    have hmask : DustCellBridge.maskedMass ∅ q = q := by
      funext i
      simp [DustCellBridge.maskedMass]
    rw [hmask]
    simp [averagedValue, dustLinear, dustPenalty]
  have hC : C ∈ MultipartiteDust.feasible m := by
    constructor
    · have hbox (c : MultipartiteDust.Coordinate m) : 0 ≤ C c ∧ C c ≤ 1 := by
        rcases c with i | (⟨i, j⟩ | (i | b))
        · simpa [C, DustCellBridge.coefficients, DustCellBridge.maskedDual, removeZeros] using
            halpha i
        · have hb := hbeta i j
          have hmin : min (D.alpha i) (D.alpha j) ≤ 1 := (min_le_left _ _).trans (halpha i).2
          simpa [C, DustCellBridge.coefficients, DustCellBridge.maskedDual, removeZeros] using
            (show 0 ≤ -D.beta i j ∧ -D.beta i j ≤ 1 by constructor <;> linarith)
        · simp [C, DustCellBridge.coefficients, DustCellBridge.mixedRow]
        · cases b <;> simp [C, DustCellBridge.coefficients, dustLinear, dustPenalty]
      exact ⟨fun c => (hbox c).1, fun c => (hbox c).2⟩
    · intro X k
      rw [DustCellBridge.charge_eq_objective, hobj]
      simpa [C, MultipartiteDust.penalty, DustCellBridge.coefficients, dustPenalty, quadratic] using
        hD.1 X
  rw [← optimal_objective_eq_value p hp D hD]
  rw [← hobj p 0]
  exact le_csSup ((MultipartiteDust.feasible_isCompact m).image
    (MultipartiteDust.objective_continuous p 0)).bddAbove ⟨C, hC, rfl⟩
theorem normalized_value_le_benchmark {m : ℕ} (p : Fin m → ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (hQ : (∑ i, (p i) ^ 2) ≤ 1) :
    value p / (1 + ∑ i, p i) ^ 2 ≤
      benchmark (1 / 2 - (1 + ∑ i, (p i) ^ 2) / (2 * (1 + ∑ i, p i) ^ 2)) := by
  let q : ℕ → ℝ := fun k => if hk : k < m then p ⟨k, hk⟩ else 0
  have hq (k : ℕ) : 0 ≤ q k := by
    dsimp only [q]
    split_ifs with hk
    · exact (hp ⟨k, hk⟩).1
    · exact le_rfl
  have hq1 (k : ℕ) : q k ≤ 1 := by
    dsimp only [q]
    split_ifs with hk
    · exact (hp ⟨k, hk⟩).2
    · exact zero_le_one
  have hqsum : Summable q := summable_of_ne_finset_zero (s := Finset.range m) (by
    intro k hk
    simp only [Finset.mem_range] at hk
    simp [q, hk])
  have htotal : (∑' k, q k) = ∑ i, p i := by
    rw [tsum_eq_sum (s := Finset.range m) (by
      intro k hk
      simp only [Finset.mem_range] at hk
      simp [q, hk]), ← Fin.sum_univ_eq_sum_range]
    simp [q]
  have hmoment : (∑' k, (q k) ^ 2) = ∑ i, (p i) ^ 2 := by
    rw [tsum_eq_sum (s := Finset.range m) (by
      intro k hk
      simp only [Finset.mem_range] at hk
      simp [q, hk]), ← Fin.sum_univ_eq_sum_range]
    simp [q]
  have hbound := MultipartiteCountableDual.normalized_value_le_benchmark q hq hq1 hqsum
    0 le_rfl (by rwa [hmoment])
  rw [zero_add, htotal, hmoment] at hbound
  have hfinite := MultipartiteCountableDual.finite_value_le_value q hq hqsum 0 m
  have hprefix : (fun i : Fin m => q i.val) = p := by funext i; simp [q]
  rw [hprefix] at hfinite
  have hden : 0 < (1 + ∑ i, p i) ^ 2 := by
    have hsum : 0 ≤ ∑ i, p i := Finset.sum_nonneg (fun i _ => (hp i).1)
    positivity
  exact ((div_le_div_iff_of_pos_right hden).mpr ((value_le_zero_dust p hp).trans hfinite)).trans
    hbound
end Erdos1017.Selector
namespace Erdos1017.Multipartite
theorem anchored_value_le_benchmark {m : ℕ} (a : Option (Fin m) → ℝ)
    (ha : 0 < a none) (hsecondary : ∀ i, 0 ≤ a (some i) ∧ a (some i) ≤ a none)
    (hsum : ∑ i, a i = 1) :
    value a ≤ benchmark ((1 - ∑ i, (a i) ^ 2) / 2) := by
  let p : Fin m → ℝ := fun i => a (some i) / a none
  have hp (i : Fin m) : 0 ≤ p i ∧ p i ≤ 1 :=
    ⟨div_nonneg (hsecondary i).1 ha.le, (div_le_one ha).mpr (hsecondary i).2⟩
  have hT : ∑ i, p i = (1 - a none) / a none := by
    dsimp [p]
    rw [← Finset.sum_div]
    congr 1
    simp only [Fintype.sum_option] at hsum
    linarith
  have hM : 1 + ∑ i, p i = 1 / a none := by
    rw [hT]
    field_simp
    ring
  have hQ : a none ^ 2 * ∑ i, (p i) ^ 2 = ∑ i, (a (some i)) ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [p]
    field_simp
  by_cases hsmall : (∑ i, (p i) ^ 2) ≤ 1
  · have h := Selector.normalized_value_le_benchmark p hp hsmall
    have hdensity : 1 / 2 - (1 + ∑ i, (p i) ^ 2) / (2 * (1 + ∑ i, p i) ^ 2) =
        (1 - ∑ i, (a i) ^ 2) / 2 := by
      rw [hM, Fintype.sum_option]
      field_simp
      nlinarith [hQ]
    have hvalue : value a = Selector.value p / (1 + ∑ i, p i) ^ 2 := by
      rw [largest_part_anchoring a ha hsecondary, hM]
      change a none ^ 2 * Selector.value p = Selector.value p / (1 / a none) ^ 2
      field_simp
    rwa [← hvalue, hdensity] at h
  · have hlarge : a none ^ 2 < ∑ i, (a (some i)) ^ 2 := by
      nlinarith [mul_pos (sq_pos_of_pos ha) (sub_pos.mpr (lt_of_not_ge hsmall))]
    have hsq : (∑ i, (a i) ^ 2) ≤ a none := by
      calc
        (∑ i, (a i) ^ 2) ≤ ∑ i, a none * a i := by
          apply Finset.sum_le_sum
          intro i _
          cases i with
          | none => ring_nf; exact le_rfl
          | some i =>
            simpa only [pow_two] using
              mul_le_mul_of_nonneg_right (hsecondary i).2 (hsecondary i).1
        _ = a none := by rw [← Finset.mul_sum, hsum, mul_one]
    have hhalf : a none < 1 / 2 := by
      rw [Fintype.sum_option] at hsq
      nlinarith [sq_nonneg (a none - 1 / 2)]
    have hd : (1 - ∑ i, (a i) ^ 2) / 2 ∈ Set.Icc (1 / 4 : ℝ) (1 / 2) := by
      constructor
      · linarith
      · linarith [Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => sq_nonneg (a i))]
    calc
      value a ≤ a none ^ 2 := value_le_largest_part_sq a ha hsecondary
      _ ≤ 1 / 2 - (1 - ∑ i, (a i) ^ 2) / 2 := by
        rw [Fintype.sum_option]
        linarith
      _ ≤ benchmark ((1 - ∑ i, (a i) ^ 2) / 2) := Benchmark.benchmark_ge_missing hd
theorem value_le_benchmark {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (hsum : ∑ i, a i = 1) :
    value a ≤ benchmark ((1 - ∑ i, (a i) ^ 2) / 2) := by
  classical
  have hne : Nonempty ι := by
    by_contra h
    have : IsEmpty ι := not_nonempty_iff.mp h
    simp at hsum
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ a (Finset.univ_nonempty_iff.mpr hne)
  have hpos : 0 < a i := by
    by_contra h
    have hle : (∑ j, a j) ≤ 0 := Finset.sum_nonpos (fun j _ =>
      (hi j (Finset.mem_univ j)).trans (le_of_not_gt h))
    linarith
  let e : Option (Fin (Fintype.card {j : ι // j ≠ i})) ≃ ι :=
    (Equiv.optionCongr (Fintype.equivFin {j : ι // j ≠ i}).symm).trans
      (Equiv.optionSubtypeNe i)
  have he : e none = i := by rfl
  have h := anchored_value_le_benchmark (fun j => a (e j)) (by simpa [he] using hpos)
    (fun j => ⟨ha _, hi _ (Finset.mem_univ _)⟩) ((e.sum_comp a).trans hsum)
  rw [value_reindex e a] at h
  have hsquares : (∑ j, (a (e j)) ^ 2) = ∑ j, (a j) ^ 2 := e.sum_comp (fun j => (a j) ^ 2)
  rwa [hsquares] at h
end Erdos1017.Multipartite
end
end
-- CliquePackingCompletion
section
noncomputable section
namespace Erdos1017
open scoped BigOperators
variable {n : ℕ}
def IsCliqueEdgePacking (G : SimpleGraph (Fin n)) (P : Finset (Finset (Fin n))) : Prop :=
  (∀ S ∈ P, 2 ≤ S.card ∧ G.IsClique (S : Set (Fin n))) ∧
    ∀ u v, u ≠ v → ∀ S ∈ P, u ∈ S → v ∈ S →
      ∀ T ∈ P, u ∈ T → v ∈ T → S = T
def packingResidual (G : SimpleGraph (Fin n)) (P : Finset (Finset (Fin n))) : SimpleGraph (Fin n) :=
  G.deleteEdges {e | ∃ S ∈ P, e.toFinset ⊆ S}
theorem packingResidual_adj (G : SimpleGraph (Fin n)) (P : Finset (Finset (Fin n))) (u v : Fin n) :
    (packingResidual G P).Adj u v ↔ G.Adj u v ∧ ¬∃ S ∈ P, u ∈ S ∧ v ∈ S := by
  simp only [packingResidual, SimpleGraph.deleteEdges_adj, Set.mem_ofPred_eq,
    Sym2.toFinset_mk_eq, Finset.insert_subset_iff, Finset.singleton_subset_iff]
theorem packingResidual_le (G : SimpleGraph (Fin n)) (P : Finset (Finset (Fin n))) :
    packingResidual G P ≤ G := G.deleteEdges_le _
theorem packing_union_partition (G : SimpleGraph (Fin n)) (P Q : Finset (Finset (Fin n)))
    (hP : IsCliqueEdgePacking G P) (hQ : (packingResidual G P).IsCliqueEdgePartition Q) :
    G.IsCliqueEdgePartition (P ∪ Q) := by
  classical
  refine ⟨?_, ?_⟩
  · intro S hS
    rcases Finset.mem_union.mp hS with hS | hS
    · exact hP.1 S hS
    · exact ⟨(hQ.1 S hS).1, ((hQ.1 S hS).2).mono (packingResidual_le G P)⟩
  · intro u v huv
    by_cases hcovered : ∃ S ∈ P, u ∈ S ∧ v ∈ S
    · obtain ⟨S, hS, hu, hv⟩ := hcovered
      refine ⟨S, ⟨Finset.mem_union_left _ hS, hu, hv⟩, ?_⟩
      rintro T ⟨hT, hTu, hTv⟩
      rcases Finset.mem_union.mp hT with hT | hT
      · exact hP.2 u v huv.ne T hT hTu hTv S hS hu hv
      · have hres := (hQ.1 T hT).2 hTu hTv huv.ne
        exact ((packingResidual_adj G P u v).mp hres).2 ⟨S, hS, hu, hv⟩ |>.elim
    · have hres := (packingResidual_adj G P u v).mpr ⟨huv, hcovered⟩
      obtain ⟨S, ⟨hS, hu, hv⟩, hunique⟩ := hQ.2 u v hres
      refine ⟨S, ⟨Finset.mem_union_right _ hS, hu, hv⟩, ?_⟩
      rintro T ⟨hT, hTu, hTv⟩
      rcases Finset.mem_union.mp hT with hT | hT
      · exact (hcovered ⟨T, hT, hTu, hTv⟩).elim
      · exact hunique T ⟨hT, hTu, hTv⟩
theorem exists_partition_extending_packing (G : SimpleGraph (Fin n)) (P : Finset (Finset (Fin n)))
    (hP : IsCliqueEdgePacking G P) :
    ∃ R : Finset (Finset (Fin n)), G.IsCliqueEdgePartition R ∧ P ⊆ R ∧
      R.card ≤ P.card + (packingResidual G P).edgeSet.ncard := by
  classical
  obtain ⟨Q, hQ, hcard⟩ := (packingResidual G P).exists_isCliqueEdgePartition_card_eq
  refine ⟨P ∪ Q, packing_union_partition G P Q hP hQ, Finset.subset_union_left, ?_⟩
  have hcount : Q.card = (packingResidual G P).edgeSet.ncard := by
    rw [hcard, ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  rw [← hcount]
  exact Finset.card_union_le _ _
theorem cliquePartitionNumber_le_packing_cost (G : SimpleGraph (Fin n)) (P : Finset (Finset (Fin n)))
    (hP : IsCliqueEdgePacking G P) :
    cliquePartitionNumber G ≤ P.card + (packingResidual G P).edgeSet.ncard := by
  obtain ⟨R, hR, _, hcard⟩ := exists_partition_extending_packing G P hP
  exact (cliquePartitionNumber_le_iff G).mpr ⟨R, hR, hcard⟩
end Erdos1017
end
end
-- CliquePackingAccounting
section
noncomputable section
namespace Erdos1017
open scoped BigOperators
open FractionalGraph
variable {n : ℕ}
theorem partition_indicator_feasible (G : SimpleGraph (Fin n)) (P : Finset (Finset (Fin n)))
    (hP : G.IsCliqueEdgePartition P) :
    SubsetFeasible G (fun S => if S ∈ P then 1 else 0) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro S
    dsimp
    split_ifs <;> norm_num
  · intro S hS
    have hmem : S ∈ P := by by_contra h; simp [h] at hS
    exact hP.1 S hmem
  · intro u v huv
    obtain ⟨S, ⟨hS, hu, hv⟩, huniq⟩ := hP.2 u v huv
    unfold pairLoad
    rw [Finset.sum_eq_single S]
    · simp [hS, hu, hv]
    · intro T _ hTS
      by_cases hT : T ∈ P
      · have hnot : ¬(u ∈ T ∧ v ∈ T) := by
          intro h
          exact hTS (huniq T ⟨hT, h⟩)
        simp [hnot]
      · simp [hT]
    · simp
theorem partition_pair_count (G : SimpleGraph (Fin n)) (P : Finset (Finset (Fin n)))
    (hP : G.IsCliqueEdgePartition P) : (∑ S ∈ P, S.card.choose 2) = G.edgeSet.ncard := by
  classical
  have h := subset_pair_mass G (fun S => if S ∈ P then 1 else 0) (partition_indicator_feasible G P hP)
  simp only [ite_mul, one_mul, zero_mul, ← Finset.sum_filter,
    Finset.filter_mem_eq_inter, Finset.univ_inter] at h
  exact_mod_cast h
theorem packing_disjoint_residual_partition (G : SimpleGraph (Fin n))
    (P Q : Finset (Finset (Fin n))) (hP : IsCliqueEdgePacking G P)
    (hQ : (packingResidual G P).IsCliqueEdgePartition Q) : Disjoint P Q := by
  classical
  apply Finset.disjoint_left.mpr
  intro S hSP hSQ
  obtain ⟨u, hu, v, hv, huv⟩ := (Finset.one_lt_card (s := S)).mp (by have := (hP.1 S hSP).1; omega)
  have hres := (hQ.1 S hSQ).2 hu hv huv
  exact ((packingResidual_adj G P u v).mp hres).2 ⟨S, hSP, hu, hv⟩
theorem packing_residual_pair_count (G : SimpleGraph (Fin n)) (P : Finset (Finset (Fin n)))
    (hP : IsCliqueEdgePacking G P) :
    (∑ S ∈ P, S.card.choose 2) + (packingResidual G P).edgeSet.ncard = G.edgeSet.ncard := by
  classical
  obtain ⟨Q, hQ, _⟩ := (packingResidual G P).exists_isCliqueEdgePartition_card_eq
  have hcount := partition_pair_count G (P ∪ Q) (packing_union_partition G P Q hP hQ)
  rw [Finset.sum_union (packing_disjoint_residual_partition G P Q hP hQ),
    partition_pair_count _ Q hQ] at hcount
  exact hcount
theorem cliquePartitionNumber_le_edge_savings (G : SimpleGraph (Fin n))
    (P : Finset (Finset (Fin n))) (hP : IsCliqueEdgePacking G P) :
    (cliquePartitionNumber G : ℝ) ≤ (G.edgeSet.ncard : ℝ) -
      ∑ S ∈ P, ((S.card.choose 2 : ℝ) - 1) := by
  have hcost := cliquePartitionNumber_le_packing_cost G P hP
  have hcount := packing_residual_pair_count G P hP
  have hcost' : (cliquePartitionNumber G : ℝ) ≤ P.card + (packingResidual G P).edgeSet.ncard := by
    exact_mod_cast hcost
  have hcount' : (∑ S ∈ P, (S.card.choose 2 : ℝ)) + (packingResidual G P).edgeSet.ncard =
      (G.edgeSet.ncard : ℝ) := by exact_mod_cast hcount
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
  linarith
end Erdos1017
end
end
-- CliquePackingSampling
section
noncomputable section
namespace Erdos1017.CliqueSampling
open scoped BigOperators
variable {α : Type*} [Fintype α] [DecidableEq α]
def weight (p : α → ℝ) (X : α → Bool) : ℝ :=
  ∏ i, if X i then p i else 1 - p i
theorem bernoulli_product_expectation (p : α → ℝ)
    (h : α → Bool → ℝ) :
    (∑ X : α → Bool, weight p X * ∏ i, h i (X i)) =
      ∏ i, ((1 - p i) * h i false + p i * h i true) := by
  simp only [weight, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i (b : Bool) => (if b then p i else 1 - p i) * h i b)]
  simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte]
  apply Finset.prod_congr rfl
  intro i _
  ring
theorem bernoulli_moment (p : α → ℝ) (S : Finset α) :
    (∑ X : α → Bool, weight p X * ∏ i ∈ S, Selector.bit (X i)) = ∏ i ∈ S, p i := by
  have h := bernoulli_product_expectation p (fun i b => if i ∈ S then Selector.bit b else 1)
  have hfactor : ∀ i : α,
      (1 - p i) * (if i ∈ S then Selector.bit false else 1) +
        p i * (if i ∈ S then Selector.bit true else 1) = if i ∈ S then p i else 1 := by
    intro i
    by_cases hi : i ∈ S <;> simp [hi, Selector.bit]
  simp only [hfactor] at h
  simpa only [Finset.prod_ite, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.prod_const_one, mul_one] using h
theorem bernoulli_total (p : α → ℝ) :
    ∑ X : α → Bool, weight p X = 1 := by
  simpa using bernoulli_moment p ∅
theorem bernoulli_first_moment (p : α → ℝ) (i : α) :
    (∑ X : α → Bool, weight p X * Selector.bit (X i)) = p i := by
  simpa using bernoulli_moment p {i}
theorem bernoulli_pair_moment (p : α → ℝ) (i j : α) (hij : i ≠ j) :
    (∑ X : α → Bool, weight p X * (Selector.bit (X i) * Selector.bit (X j))) = p i * p j := by
  simpa [hij] using bernoulli_moment p {i, j}
omit [DecidableEq α] in
theorem weight_nonneg (p : α → ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (X : α → Bool) : 0 ≤ weight p X := by
  apply Finset.prod_nonneg
  intro i _
  split_ifs
  · exact (hp i).1
  · exact sub_nonneg.mpr (hp i).2
end Erdos1017.CliqueSampling
end
end
-- FractionalMultipartiteComparison
section
noncomputable section
namespace Erdos1017.Multipartite
open scoped BigOperators
theorem exists_primal_feasible {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) : ∃ w, PrimalFeasible a w := by
  classical
  let M := 1 + ∑ i, a i
  have hM : 0 < M := by
    have hsum : 0 ≤ ∑ i, a i := Finset.sum_nonneg (fun i _ => ha i)
    dsimp [M]
    linarith
  let p := fun i => a i / M
  have hp (i : ι) : 0 ≤ p i ∧ p i ≤ 1 := by
    refine ⟨div_nonneg (ha i) hM.le, (div_le_one hM).mpr ?_⟩
    have hi := Finset.single_le_sum (fun i _ => ha i) (Finset.mem_univ i)
    dsimp [M]
    linarith
  let w := fun X : Selection ι => if Nontrivial X then M ^ 2 * CliqueSampling.weight p X else 0
  refine ⟨w, ?_, ?_, ?_⟩
  · intro X
    dsimp [w]
    split_ifs
    · exact mul_nonneg (sq_nonneg _) (CliqueSampling.weight_nonneg p hp X)
    · rfl
  · intro X hX
    simp [w, hX]
  · intro i j hij
    have hterm (X : Selection ι) : w X * (Selector.bit (X i) * Selector.bit (X j)) =
        M ^ 2 * (CliqueSampling.weight p X * (Selector.bit (X i) * Selector.bit (X j))) := by
      by_cases hX : Nontrivial X
      · simp only [w, hX, ite_true]
        ring
      · have hbits : Selector.bit (X i) * Selector.bit (X j) = 0 := by
          cases hi : X i <;> cases hj : X j <;> norm_num [Selector.bit]
          exact False.elim (hX ⟨i, j, hij, hi, hj⟩)
        simp only [w, hX, ite_false, hbits, mul_zero]
    simp_rw [hterm, ← Finset.mul_sum]
    rw [CliqueSampling.bernoulli_pair_moment p i j hij]
    dsimp [p]
    field_simp
end Erdos1017.Multipartite
namespace Erdos1017.FractionalMultipartite
open scoped BigOperators
variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
abbrev ClassVertices (π : Fin n → ι) (i : ι) := {v : Fin n // π v = i}
def classMass (π : Fin n → ι) (i : ι) : ℝ := Fintype.card (ClassVertices π i)
def uniformWeight (π : Fin n → ι) (_f : ∀ i, ClassVertices π i) : ℝ :=
  ∏ i, (classMass π i)⁻¹
theorem uniformWeight_nonneg (π : Fin n → ι) (f : ∀ i, ClassVertices π i) :
    0 ≤ uniformWeight π f := by
  unfold uniformWeight classMass
  positivity
theorem uniform_product_expectation (π : Fin n → ι)
    (h : ∀ i, ClassVertices π i → ℝ) :
    (∑ f : ∀ i, ClassVertices π i, uniformWeight π f * ∏ i, h i (f i)) =
      ∏ i, (classMass π i)⁻¹ * ∑ v, h i v := by
  simp only [uniformWeight, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i (v : ClassVertices π i) => (classMass π i)⁻¹ * h i v)]
  simp only [← Finset.mul_sum]
theorem uniform_total (π : Fin n → ι) (hπ : Function.Surjective π) :
    ∑ f : ∀ i, ClassVertices π i, uniformWeight π f = 1 := by
  have hmass (i : ι) : classMass π i ≠ 0 := by
    obtain ⟨v, hv⟩ := hπ i
    let _ : Nonempty (ClassVertices π i) := ⟨⟨v, hv⟩⟩
    dsimp [classMass]
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (ClassVertices π i)).ne'
  have h := uniform_product_expectation π (fun _ _ => 1)
  have hprod : (∏ i, (classMass π i)⁻¹ * ∑ _v : ClassVertices π i, (1 : ℝ)) = 1 := by
    apply Finset.prod_eq_one
    intro i _
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    change (classMass π i)⁻¹ * classMass π i = 1
    exact inv_mul_cancel₀ (hmass i)
  simpa only [Finset.prod_const_one, mul_one] using h.trans hprod
omit [Fintype ι] in
theorem classMass_pos (π : Fin n → ι) (hπ : Function.Surjective π) (i : ι) :
    0 < classMass π i := by
  obtain ⟨v, hv⟩ := hπ i
  let _ : Nonempty (ClassVertices π i) := ⟨⟨v, hv⟩⟩
  dsimp [classMass]
  exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (ClassVertices π i))
omit [Fintype ι] in
theorem class_indicator_sum (π : Fin n → ι) (i : ι) (a : Fin n) (ha : π a = i) :
    (∑ v : ClassVertices π i, if v.val = a then (1 : ℝ) else 0) = 1 := by
  have heq (v : ClassVertices π i) : v.val = a ↔ v = ⟨a, ha⟩ :=
    ⟨fun hv => Subtype.ext hv, fun hv => congrArg Subtype.val hv⟩
  simp only [heq]
  simp
theorem uniform_pair_probability (π : Fin n → ι) (hπ : Function.Surjective π)
    (i j : ι) (hij : i ≠ j) (a b : Fin n) (ha : π a = i) (hb : π b = j) :
    (∑ f : ∀ k, ClassVertices π k, uniformWeight π f *
      (if (f i).val = a ∧ (f j).val = b then (1 : ℝ) else 0)) =
        (classMass π i)⁻¹ * (classMass π j)⁻¹ := by
  classical
  let h := fun (k : ι) (v : ClassVertices π k) =>
    (if k = i then (if v.val = a then (1 : ℝ) else 0) else 1) *
      (if k = j then (if v.val = b then (1 : ℝ) else 0) else 1)
  have hprod (f : ∀ k, ClassVertices π k) :
      (∏ k, h k (f k)) = if (f i).val = a ∧ (f j).val = b then (1 : ℝ) else 0 := by
    dsimp only [h]
    rw [Finset.prod_mul_distrib]
    simp only [Finset.prod_ite_eq', Finset.mem_univ, ite_true]
    by_cases hi : (f i).val = a <;> by_cases hj : (f j).val = b <;> simp [hi, hj]
  have hfactor (k : ι) : (classMass π k)⁻¹ * (∑ v, h k v) =
      (if k = i then (classMass π i)⁻¹ else 1) *
        (if k = j then (classMass π j)⁻¹ else 1) := by
    by_cases hki : k = i
    · subst k
      simp only [h, ite_true, ite_false, hij, mul_one]
      rw [class_indicator_sum π i a ha]
      ring
    · by_cases hkj : k = j
      · subst k
        simp only [h, hki, ite_false, ite_true, one_mul]
        rw [class_indicator_sum π j b hb]
        ring
      · simp only [h, hki, hkj, ite_false, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul, mul_one]
        change (classMass π k)⁻¹ * classMass π k = 1
        exact inv_mul_cancel₀ (classMass_pos π hπ k).ne'
  have hmean := uniform_product_expectation π h
  simp_rw [hprod, hfactor] at hmean
  rw [Finset.prod_mul_distrib] at hmean
  simpa only [Finset.prod_ite_eq', Finset.mem_univ, ite_true] using hmean
def transversalVertices (π : Fin n → ι) (X : Multipartite.Selection ι)
    (f : ∀ i, ClassVertices π i) : Finset (Fin n) :=
  (Finset.univ.filter (fun i => X i = true)).image (fun i => (f i).val)
omit [DecidableEq ι] in
theorem mem_transversalVertices (π : Fin n → ι) (X : Multipartite.Selection ι)
    (f : ∀ i, ClassVertices π i) (a : Fin n) :
    a ∈ transversalVertices π X f ↔ X (π a) = true ∧ (f (π a)).val = a := by
  simp only [transversalVertices, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi, hia⟩
    have hiπ : i = π a := (f i).property.symm.trans (congrArg π hia)
    subst i
    exact ⟨hi, hia⟩
  · rintro ⟨hX, hf⟩
    exact ⟨π a, hX, hf⟩
omit [DecidableEq ι] in
theorem transversalVertices_isClique (G : SimpleGraph (Fin n)) (π : Fin n → ι)
    (hgraph : ∀ a b, G.Adj a b ↔ π a ≠ π b)
    (X : Multipartite.Selection ι) (f : ∀ i, ClassVertices π i) :
    G.IsClique (transversalVertices π X f : Set (Fin n)) := by
  intro a ha b hb hab
  obtain ⟨_, hfa⟩ := (mem_transversalVertices π X f a).mp ha
  obtain ⟨_, hfb⟩ := (mem_transversalVertices π X f b).mp hb
  apply (hgraph a b).mpr
  intro hsame
  have hfb' : (f (π a)).val = b := (congrArg (fun i => (f i).val) hsame).trans hfb
  exact hab (hfa.symm.trans hfb')
omit [DecidableEq ι] in
theorem transversal_pair_indicator (π : Fin n → ι) (X : Multipartite.Selection ι)
    (f : ∀ i, ClassVertices π i) (a b : Fin n) :
    (if a ∈ transversalVertices π X f ∧ b ∈ transversalVertices π X f then (1 : ℝ) else 0) =
      (Selector.bit (X (π a)) * Selector.bit (X (π b))) *
        (if (f (π a)).val = a ∧ (f (π b)).val = b then (1 : ℝ) else 0) := by
  simp only [mem_transversalVertices]
  cases ha : X (π a) <;> cases hb : X (π b) <;> simp [Selector.bit]
theorem value_le_cost_of_primal (G : SimpleGraph (Fin n)) (π : Fin n → ι)
    (hπ : Function.Surjective π) (hgraph : ∀ a b, G.Adj a b ↔ π a ≠ π b)
    (w : Multipartite.Selection ι → ℝ) (hw : Multipartite.PrimalFeasible (classMass π) w) :
    FractionalGraph.value G ≤ Multipartite.cost w := by
  classical
  let μ := fun ω : Multipartite.Selection ι × (∀ i, ClassVertices π i) => w ω.1 * uniformWeight π ω.2
  let F := fun ω : Multipartite.Selection ι × (∀ i, ClassVertices π i) => transversalVertices π ω.1 ω.2
  have hμ (ω : Multipartite.Selection ι × (∀ i, ClassVertices π i)) : 0 ≤ μ ω :=
    mul_nonneg (hw.1 _) (uniformWeight_nonneg π _)
  have hfeasible : FractionalGraph.SubsetFeasible G (FractionalGraph.sampleWeights μ F) := by
    refine ⟨FractionalGraph.sampleWeights_nonneg μ F hμ,
      FractionalGraph.sampleWeights_supported G μ F (fun ω => transversalVertices_isClique G π hgraph ω.1 ω.2), ?_⟩
    intro a b hab
    have hij : π a ≠ π b := (hgraph a b).mp hab
    rw [FractionalGraph.sampleWeights_pairLoad μ F a b hab.ne, Fintype.sum_prod_type]
    have hinner (X : Multipartite.Selection ι) :
        (∑ f : ∀ i, ClassVertices π i, μ (X, f) *
          (if a ∈ F (X, f) ∧ b ∈ F (X, f) then (1 : ℝ) else 0)) =
          w X * (Selector.bit (X (π a)) * Selector.bit (X (π b))) *
            ((classMass π (π a))⁻¹ * (classMass π (π b))⁻¹) := by
      dsimp only [μ, F]
      simp_rw [transversal_pair_indicator]
      rw [show (∑ f : ∀ i, ClassVertices π i,
          (w X * uniformWeight π f) * ((Selector.bit (X (π a)) * Selector.bit (X (π b))) *
            (if (f (π a)).val = a ∧ (f (π b)).val = b then (1 : ℝ) else 0))) =
          (w X * (Selector.bit (X (π a)) * Selector.bit (X (π b)))) *
            (∑ f : ∀ i, ClassVertices π i, uniformWeight π f *
              (if (f (π a)).val = a ∧ (f (π b)).val = b then (1 : ℝ) else 0)) from by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro f _
        ring]
      rw [uniform_pair_probability π hπ (π a) (π b) hij a b rfl rfl]
    simp_rw [hinner, ← Finset.sum_mul, hw.2.2 (π a) (π b) hij]
    field_simp [(classMass_pos π hπ (π a)).ne', (classMass_pos π hπ (π b)).ne']
  have hcost : (∑ ω, μ ω) = Multipartite.cost w := by
    rw [Fintype.sum_prod_type]
    dsimp only [μ]
    simp_rw [← Finset.mul_sum, uniform_total π hπ, mul_one]
    rfl
  exact (FractionalGraph.value_le_subset_cost G _ hfeasible).trans
    ((FractionalGraph.sampleWeights_cost_le μ F hμ).trans_eq hcost)
theorem value_le_multipartite_of_partMap (G : SimpleGraph (Fin n)) (π : Fin n → ι)
    (hπ : Function.Surjective π) (hgraph : ∀ a b, G.Adj a b ↔ π a ≠ π b) :
    FractionalGraph.value G ≤ Multipartite.value (classMass π) := by
  obtain ⟨w, hw⟩ := Multipartite.exists_primal_feasible (classMass π) (by intro i; unfold classMass; positivity)
  apply le_csInf (s := {c | ∃ v, Multipartite.PrimalFeasible (classMass π) v ∧ Multipartite.cost v = c})
    ⟨Multipartite.cost w, w, hw, rfl⟩
  rintro c ⟨v, hv, rfl⟩
  exact value_le_cost_of_primal G π hπ hgraph v hv
theorem sum_class_function (π : Fin n → ι) (f : ι → ℝ) :
    (∑ v : Fin n, f (π v)) = ∑ i, classMass π i * f i := by
  symm
  calc
    _ = ∑ i, ∑ v : ClassVertices π i, f (π v) := by
      apply Finset.sum_congr rfl
      intro i _
      have hpoint (v : ClassVertices π i) : f (π v) = f i := congrArg f v.property
      simp_rw [hpoint]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, classMass]
    _ = _ := Fintype.sum_fiberwise π (fun v => f (π v))
theorem sum_class_pair_function (π : Fin n → ι) (f : ι → ι → ℝ) :
    (∑ v : Fin n, ∑ w : Fin n, f (π v) (π w)) =
      ∑ i, ∑ j, classMass π i * classMass π j * f i j := by
  rw [sum_class_function π (fun i => ∑ w : Fin n, f i (π w))]
  simp_rw [sum_class_function π]
  simp only [Finset.mul_sum, mul_assoc]
theorem classMass_sum (π : Fin n → ι) : ∑ i, classMass π i = (n : ℝ) := by
  simpa only [mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
    (sum_class_function π (fun _ => 1)).symm
theorem edge_count_eq_class_squares (G : SimpleGraph (Fin n)) (π : Fin n → ι)
    (hgraph : ∀ a b, G.Adj a b ↔ π a ≠ π b) :
    (G.edgeSet.ncard : ℝ) = ((n : ℝ) ^ 2 - ∑ i, (classMass π i) ^ 2) / 2 := by
  classical
  have hcount : (∑ a : Fin n, ∑ b : Fin n, if G.Adj a b then (1 : ℝ) else 0) =
      2 * (G.edgeSet.ncard : ℝ) := by exact_mod_cast FractionalGraph.ordered_edge_count G
  have hclasses : (∑ a : Fin n, ∑ b : Fin n, if G.Adj a b then (1 : ℝ) else 0) =
      (n : ℝ) ^ 2 - ∑ i, (classMass π i) ^ 2 := by
    simp_rw [hgraph]
    rw [sum_class_pair_function π (fun i j => if i ≠ j then (1 : ℝ) else 0)]
    have hterm (i j : ι) : classMass π i * classMass π j * (if i ≠ j then (1 : ℝ) else 0) =
        classMass π i * classMass π j - (if j = i then (classMass π i) ^ 2 else 0) := by
      by_cases hij : i = j
      · subst j; simp [pow_two]
      · simp [hij, Ne.symm hij]
    simp_rw [hterm, Finset.sum_sub_distrib]
    have htotal : (∑ i, ∑ j, classMass π i * classMass π j) = (n : ℝ) ^ 2 := by
      simp_rw [← Finset.mul_sum, classMass_sum]
      rw [← Finset.sum_mul, classMass_sum]
      ring
    simp only [htotal, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  linarith
theorem normalized_density_eq_class_squares (G : SimpleGraph (Fin n)) (π : Fin n → ι)
    (hn : 0 < n) (hgraph : ∀ a b, G.Adj a b ↔ π a ≠ π b) :
    (G.edgeSet.ncard : ℝ) / (n : ℝ) ^ 2 =
      (1 - ∑ i, (classMass π i / n) ^ 2) / 2 := by
  have hnreal : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [edge_count_eq_class_squares G π hgraph]
  simp_rw [div_pow, ← Finset.sum_div]
  field_simp
theorem normalized_value_le_multipartite_of_partMap (G : SimpleGraph (Fin n)) (π : Fin n → ι)
    (hn : 0 < n) (hπ : Function.Surjective π) (hgraph : ∀ a b, G.Adj a b ↔ π a ≠ π b) :
    FractionalGraph.value G / (n : ℝ) ^ 2 ≤ Multipartite.value (fun i => classMass π i / n) := by
  have hnreal : 0 < (n : ℝ) := by exact_mod_cast hn
  let a := fun i => classMass π i / n
  have ha : ∀ i, 0 ≤ a i := by intro i; dsimp [a, classMass]; positivity
  obtain ⟨w, hw⟩ := Multipartite.exists_primal_feasible a ha
  apply le_csInf (s := {c | ∃ v, Multipartite.PrimalFeasible a v ∧ Multipartite.cost v = c})
    ⟨Multipartite.cost w, w, hw, rfl⟩
  rintro c ⟨v, hv, rfl⟩
  have hscaled := Multipartite.scale_feasible a v hv (n : ℝ)
  have hmass : (fun i => (n : ℝ) * a i) = classMass π := by
    funext i
    dsimp [a]
    field_simp
  rw [hmass] at hscaled
  have hcost := value_le_cost_of_primal G π hπ hgraph _ hscaled
  rw [Multipartite.scale_cost] at hcost
  apply (div_le_iff₀ (sq_pos_of_pos hnreal)).mpr
  nlinarith
theorem exists_actual_class_model (G : SimpleGraph (Fin n)) (hn : 0 < n)
    (hG : G.IsCompleteMultipartite) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (a : ι → ℝ),
      (∀ i, 0 ≤ a i) ∧ (∑ i, a i = 1) ∧
      (G.edgeSet.ncard : ℝ) / (n : ℝ) ^ 2 = (1 - ∑ i, (a i) ^ 2) / 2 ∧
      FractionalGraph.value G / (n : ℝ) ^ 2 ≤ Multipartite.value a := by
  classical
  let Q := Quotient hG.setoid
  let π : Fin n → Q := Quotient.mk hG.setoid
  have hπ : Function.Surjective π := Quotient.mk_surjective
  have hgraph (a b : Fin n) : G.Adj a b ↔ π a ≠ π b := by
    change G.Adj a b ↔ ¬(Quotient.mk hG.setoid a = Quotient.mk hG.setoid b)
    rw [Quotient.eq]
    change G.Adj a b ↔ ¬¬G.Adj a b
    tauto
  let a := fun i : Q => classMass π i / n
  have hnonneg : ∀ i, 0 ≤ a i := by intro i; dsimp [a, classMass]; positivity
  have hnreal : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hsum : ∑ i, a i = 1 := by
    dsimp only [a]
    rw [← Finset.sum_div, classMass_sum, div_self hnreal]
  exact ⟨Q, inferInstance, inferInstance, a, hnonneg, hsum,
    normalized_density_eq_class_squares G π hn hgraph,
    normalized_value_le_multipartite_of_partMap G π hn hπ hgraph⟩
theorem normalized_value_le_benchmark (G : SimpleGraph (Fin n)) (hn : 0 < n)
    (hG : G.IsCompleteMultipartite) :
    FractionalGraph.value G / (n : ℝ) ^ 2 ≤
      benchmark ((G.edgeSet.ncard : ℝ) / (n : ℝ) ^ 2) := by
  obtain ⟨ι, hι, hdec, a, ha, hsum, hdensity, hvalue⟩ := exists_actual_class_model G hn hG
  rw [hdensity]
  exact hvalue.trans (Multipartite.value_le_benchmark a ha hsum)
theorem value_le_benchmark_mul_sq (G : SimpleGraph (Fin n)) (hn : 0 < n)
    (hG : G.IsCompleteMultipartite) :
    FractionalGraph.value G ≤
      benchmark ((G.edgeSet.ncard : ℝ) / (n : ℝ) ^ 2) * (n : ℝ) ^ 2 := by
  have hnreal : 0 < (n : ℝ) := by exact_mod_cast hn
  exact (div_le_iff₀ (sq_pos_of_pos hnreal)).mp (normalized_value_le_benchmark G hn hG)
end Erdos1017.FractionalMultipartite
end
end
-- NonnegativeDualBound
section
noncomputable section
namespace Erdos1017.WeightedGraph
open scoped BigOperators
variable {n : ℕ}
private def combined (G : SimpleGraph (Fin n)) (y : Fin n → Fin n → ℝ) :
    Fin n → Fin n → ℝ := fun i j => adjacencyMatrix G i j + y i j
private def support (w : Fin n → ℝ) : Finset (Fin n) :=
  Finset.univ.filter fun i => w i ≠ 0
private def squareMass (w : Fin n → ℝ) : ℝ := ∑ i, w i ^ 2
private def direction (u v : Fin n) (i : Fin n) : ℝ :=
  if i = u then 1 else if i = v then -1 else 0
private def transfer (w : Fin n → ℝ) (u v : Fin n) (t : ℝ) : Fin n → ℝ :=
  fun i => w i + t * direction u v i
private theorem transfer_at_left (w : Fin n → ℝ) (u v : Fin n) (t : ℝ) :
    transfer w u v t u = w u + t := by
  simp [transfer, direction]
private theorem transfer_at_right (w : Fin n → ℝ) (u v : Fin n) (t : ℝ)
    (huv : u ≠ v) : transfer w u v t v = w v - t := by
  simp [transfer, direction, huv.symm]
  ring
private theorem transfer_at_other (w : Fin n → ℝ) (u v i : Fin n) (t : ℝ)
    (hiu : i ≠ u) (hiv : i ≠ v) : transfer w u v t i = w i := by
  simp [transfer, direction, hiu, hiv]
private theorem transfer_sum (w : Fin n → ℝ) (u v : Fin n) (t : ℝ)
    (huv : u ≠ v) : ∑ i, transfer w u v t i = ∑ i, w i := by
  simp only [transfer, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hshift : (∑ i : Fin n, direction u v i) = 0 := by
    have hcard : (Finset.univ.filter (· = u)).card = 1 := by
      have heq : Finset.univ.filter (· = u) = {u} := by ext i; simp
      rw [heq]
      simp
    simp [direction, Finset.sum_ite, huv.symm, hcard]
  rw [hshift]
  ring
private theorem objective_transfer_barycentric (c : Fin n → Fin n → ℝ)
    (w : Fin n → ℝ) (u v : Fin n)
    (hzero : ∀ i j, c i j * direction u v i * direction u v j = 0) :
    w u * objective (transfer w u v (w v)) c +
      w v * objective (transfer w u v (-w u)) c =
        (w u + w v) * objective w c := by
  have hterm (i j : Fin n) :
      w u * (c i j * (transfer w u v (w v) i * transfer w u v (w v) j)) +
        w v * (c i j * (transfer w u v (-w u) i * transfer w u v (-w u) j)) =
          (w u + w v) * (c i j * (w i * w j)) := by
    unfold transfer
    calc
      _ = (w u + w v) * (c i j * (w i * w j)) +
          w u * w v * (w u + w v) *
            (c i j * direction u v i * direction u v j) := by ring
      _ = _ := by rw [hzero i j]; ring
  have hsum :
      w u * (∑ i, ∑ j, c i j * (transfer w u v (w v) i * transfer w u v (w v) j)) +
        w v * (∑ i, ∑ j, c i j * (transfer w u v (-w u) i * transfer w u v (-w u) j)) =
          (w u + w v) * (∑ i, ∑ j, c i j * (w i * w j)) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    exact hterm i j
  unfold objective
  calc
    _ = (w u * (∑ i, ∑ j, c i j * (transfer w u v (w v) i * transfer w u v (w v) j)) +
          w v * (∑ i, ∑ j, c i j * (transfer w u v (-w u) i * transfer w u v (-w u) j))) / 2 := by ring
    _ = _ := by rw [hsum]; ring
private theorem combined_zero_of_nonadjacent (G : SimpleGraph (Fin n))
    (y : Fin n → Fin n → ℝ) (hy : DualFeasible G y)
    (u v : Fin n) (hno : ¬G.Adj u v) (i j : Fin n) :
    combined G y i j * direction u v i * direction u v j = 0 := by
  have hdiag (a : Fin n) : combined G y a a = 0 := by
    have hno' : ¬G.Adj a a := fun h => G.irrefl h
    simp [combined, adjacencyMatrix, hy.2.1 a a hno']
  have huv : combined G y u v = 0 := by
    simp [combined, adjacencyMatrix, hno, hy.2.1 u v hno]
  have hvu : combined G y v u = 0 := by
    have hno' : ¬G.Adj v u := fun h => hno h.symm
    simp [combined, adjacencyMatrix, hno', hy.2.1 v u hno']
  by_cases hiu : i = u
  · subst i
    by_cases hju : j = u
    · subst j
      simp [hdiag]
    · by_cases hjv : j = v
      · subst j
        simp [huv]
      · simp [direction, hju, hjv]
  · by_cases hiv : i = v
    · subst i
      by_cases hju : j = u
      · subst j
        simp [hvu]
      · by_cases hjv : j = v
        · subst j
          simp [hdiag]
        · simp [direction, hju, hjv]
    · simp [direction, hiu, hiv]
private theorem transfer_left_nonneg (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (u v : Fin n) (huv : u ≠ v) :
    ∀ i, 0 ≤ transfer w u v (w v) i := by
  intro i
  by_cases hiu : i = u
  · subst i
    rw [transfer_at_left w u v (w v)]
    exact add_nonneg (hw u) (hw v)
  · by_cases hiv : i = v
    · subst i
      rw [transfer_at_right w u v (w v) huv]
      simp
    · rw [transfer_at_other w u v i (w v) hiu hiv]
      exact hw i
private theorem transfer_right_nonneg (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (u v : Fin n) (huv : u ≠ v) :
    ∀ i, 0 ≤ transfer w u v (-w u) i := by
  intro i
  by_cases hiu : i = u
  · subst i
    rw [transfer_at_left w u v (-w u)]
    simp
  · by_cases hiv : i = v
    · subst i
      rw [transfer_at_right w u v (-w u) huv]
      linarith [hw u, hw v]
    · rw [transfer_at_other w u v i (-w u) hiu hiv]
      exact hw i
private theorem support_transfer_left_ssubset (w : Fin n → ℝ)
    (u v : Fin n) (huv : u ≠ v) (hu : w u ≠ 0) (hv : w v ≠ 0) :
    support (transfer w u v (w v)) ⊂ support w := by
  have hsub : support (transfer w u v (w v)) ⊆ support w := by
    intro i hi
    simp only [support, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    by_cases hiu : i = u
    · simpa [hiu] using hu
    · by_cases hiv : i = v
      · subst i
        rw [transfer_at_right w u v (w v) huv] at hi
        exact (by simp at hi)
      · rwa [transfer_at_other w u v i (w v) hiu hiv] at hi
  apply (Finset.ssubset_iff_of_subset hsub).mpr
  refine ⟨v, ?_, ?_⟩
  · simpa [support] using hv
  · simp [support, transfer_at_right w u v (w v) huv]
private theorem support_transfer_right_ssubset (w : Fin n → ℝ)
    (u v : Fin n) (hu : w u ≠ 0) (hv : w v ≠ 0) :
    support (transfer w u v (-w u)) ⊂ support w := by
  have hsub : support (transfer w u v (-w u)) ⊆ support w := by
    intro i hi
    simp only [support, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    by_cases hiu : i = u
    · subst i
      rw [transfer_at_left w u v (-w u)] at hi
      exact (by simp at hi)
    · by_cases hiv : i = v
      · simpa [hiv] using hv
      · rwa [transfer_at_other w u v i (-w u) hiu hiv] at hi
  apply (Finset.ssubset_iff_of_subset hsub).mpr
  refine ⟨u, ?_, ?_⟩
  · simpa [support] using hu
  · simp [support, transfer_at_left w u v (-w u)]
private theorem objective_combined (G : SimpleGraph (Fin n))
    (y : Fin n → Fin n → ℝ) (w : Fin n → ℝ) :
    objective w (combined G y) = objective w y + density G w := by
  change objective w (combined G y) = objective w y + objective w (adjacencyMatrix G)
  unfold objective combined
  simp only [add_mul, Finset.sum_add_distrib]
  ring
private theorem exists_nonedge_transfer (G : SimpleGraph (Fin n))
    (y : Fin n → Fin n → ℝ) (hy : DualFeasible G y)
    (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (u v : Fin n) (huv : u ≠ v) (hno : ¬G.Adj u v)
    (hu : 0 < w u) (hv : 0 < w v) :
    ∃ w' : Fin n → ℝ, (∀ i, 0 ≤ w' i) ∧ (∑ i, w' i = 1) ∧
      (support w').card < (support w).card ∧
      objective w (combined G y) ≤ objective w' (combined G y) := by
  let w₁ := transfer w u v (w v)
  let w₂ := transfer w u v (-w u)
  have hbar := objective_transfer_barycentric (combined G y) w u v
    (combined_zero_of_nonadjacent G y hy u v hno)
  by_cases hleft : objective w (combined G y) ≤ objective w₁ (combined G y)
  · refine ⟨w₁, transfer_left_nonneg w hw u v huv,
      (transfer_sum w u v (w v) huv).trans hsum, ?_, hleft⟩
    exact Finset.card_lt_card (support_transfer_left_ssubset w u v huv hu.ne' hv.ne')
  · have hright : objective w (combined G y) ≤ objective w₂ (combined G y) := by
      by_contra hnot
      have h₁ := mul_lt_mul_of_pos_left (lt_of_not_ge hleft) hu
      have h₂ := mul_lt_mul_of_pos_left (lt_of_not_ge hnot) hv
      dsimp only [w₁, w₂] at h₁ h₂
      linarith
    refine ⟨w₂, transfer_right_nonneg w hw u v huv,
      (transfer_sum w u v (-w u) huv).trans hsum, ?_, hright⟩
    exact Finset.card_lt_card (support_transfer_right_ssubset w u v hu.ne' hv.ne')
private theorem pair_product_le_half_squareMass (w : Fin n → ℝ)
    (i j : Fin n) (hij : i ≠ j) : w i * w j ≤ squareMass w / 2 := by
  have hpair : w i ^ 2 + w j ^ 2 ≤ squareMass w := by
    have h := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ ({i, j} : Finset (Fin n)))
      (fun k _ _ => sq_nonneg (w k))
    simpa [Finset.sum_pair hij, squareMass] using h
  nlinarith [sq_nonneg (w i - w j)]
private theorem objective_le_half_squareMass (G : SimpleGraph (Fin n))
    (y : Fin n → Fin n → ℝ) (hy : DualFeasible G y)
    (hy_nonneg : ∀ i j, 0 ≤ y i j)
    (w : Fin n → ℝ) (hclique : G.IsClique (support w : Set (Fin n))) :
    objective w y ≤ squareMass w / 2 := by
  let S := support w
  let Q := squareMass w
  have hQ : 0 ≤ Q := Finset.sum_nonneg (fun i _ => sq_nonneg (w i))
  have hterm (i j : Fin n) :
      y i j * (w i * w j) ≤
        (Q / 2) * (if i ∈ S ∧ j ∈ S then y i j else 0) := by
    by_cases hi : i ∈ S
    · by_cases hj : j ∈ S
      · simp only [hi, hj, and_self, ite_true]
        by_cases hij : i = j
        · subst j
          have hdiag : y i i = 0 := hy.2.1 i i (fun h => G.irrefl h)
          simp [hdiag]
        · have hbound := pair_product_le_half_squareMass w i j hij
          have hmul := mul_le_mul_of_nonneg_left hbound (hy_nonneg i j)
          dsimp only [Q] at *
          nlinarith
      · have hz : w j = 0 := by
          by_contra h
          exact hj (by simp [S, support, h])
        simp [hz, hj]
    · have hz : w i = 0 := by
        by_contra h
        exact hi (by simp [S, support, h])
      simp [hz, hi]
  have hsum : (∑ i : Fin n, ∑ j : Fin n, y i j * (w i * w j)) ≤
      (Q / 2) * (∑ i : Fin n, ∑ j : Fin n,
        if i ∈ S ∧ j ∈ S then y i j else 0) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    exact hterm i j
  have hcharge : charge y S ≤ 1 := hy.2.2 S hclique
  have hscaled : (Q / 2) * charge y S ≤ Q / 2 :=
    by simpa only [mul_one] using mul_le_mul_of_nonneg_left hcharge (div_nonneg hQ (by norm_num))
  unfold objective charge at *
  dsimp only [Q] at *
  nlinarith only [hsum, hscaled]
private theorem density_eq_half_complement_squareMass (G : SimpleGraph (Fin n))
    (w : Fin n → ℝ) (hsum : ∑ i, w i = 1)
    (hclique : G.IsClique (support w : Set (Fin n))) :
    density G w = (1 - squareMass w) / 2 := by
  let S := support w
  have hterm (i j : Fin n) :
      adjacencyMatrix G i j * (w i * w j) =
        w i * w j - if i = j then w i ^ 2 else 0 := by
    by_cases hij : i = j
    · subst j
      simp [adjacencyMatrix, pow_two]
    · by_cases hi : i ∈ S
      · by_cases hj : j ∈ S
        · have hadj : G.Adj i j := hclique hi hj hij
          simp [adjacencyMatrix, hadj, hij]
        · have hz : w j = 0 := by
            by_contra h
            exact hj (by simp [S, support, h])
          simp [hz, hij]
      · have hz : w i = 0 := by
          by_contra h
          exact hi (by simp [S, support, h])
        simp [hz, hij]
  have hprod : (∑ i : Fin n, ∑ j : Fin n, w i * w j) = (∑ i, w i) ^ 2 := by
    simp only [← Finset.mul_sum, ← Finset.sum_mul]
    ring
  have hdiag : (∑ i : Fin n, ∑ j : Fin n, if i = j then w i ^ 2 else 0) = squareMass w := by
    simp [squareMass]
  have htotal : (∑ i : Fin n, ∑ j : Fin n,
      adjacencyMatrix G i j * (w i * w j)) = 1 - squareMass w := by
    simp_rw [hterm]
    simp only [Finset.sum_sub_distrib]
    rw [hprod, hdiag, hsum]
    ring
  change (∑ i : Fin n, ∑ j : Fin n,
    adjacencyMatrix G i j * (w i * w j)) / 2 = _
  rw [htotal]
theorem nonnegative_dual_objective_add_density_le_half (G : SimpleGraph (Fin n))
    (y : Fin n → Fin n → ℝ) (hy : DualFeasible G y)
    (hy_nonneg : ∀ i j, 0 ≤ y i j)
    (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1) :
    objective w y + density G w ≤ 1 / 2 := by
  have hbound : ∀ k : ℕ, ∀ v : Fin n → ℝ,
      (support v).card = k → (∀ i, 0 ≤ v i) → (∑ i, v i = 1) →
        objective v (combined G y) ≤ 1 / 2 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro v hcard hv hsumv
      by_cases hclique : G.IsClique (support v : Set (Fin n))
      · have hybound := objective_le_half_squareMass G y hy hy_nonneg v hclique
        have hden := density_eq_half_complement_squareMass G v hsumv hclique
        rw [objective_combined, hden]
        linarith
      · have hex : ∃ u ∈ support v, ∃ z ∈ support v, u ≠ z ∧ ¬G.Adj u z := by
          simp only [SimpleGraph.IsClique, Set.Pairwise] at hclique
          push Not at hclique
          simpa only [Finset.mem_coe] using hclique
        obtain ⟨u, hu, z, hz, huz, hno⟩ := hex
        have hupos : 0 < v u := by
          have hne : v u ≠ 0 := by simpa [support] using hu
          exact lt_of_le_of_ne (hv u) (Ne.symm hne)
        have hzpos : 0 < v z := by
          have hne : v z ≠ 0 := by simpa [support] using hz
          exact lt_of_le_of_ne (hv z) (Ne.symm hne)
        obtain ⟨v', hv', hsum', hsmall, hobj⟩ :=
          exists_nonedge_transfer G y hy v hv hsumv u z huz hno hupos hzpos
        exact hobj.trans (ih (support v').card (by simpa [← hcard] using hsmall)
          v' rfl hv' hsum')
  have h := hbound (support w).card w rfl hw hsum
  rwa [objective_combined] at h
end Erdos1017.WeightedGraph
end
end
-- FullNonnegativeBound
section
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators Topology
namespace Erdos1017.CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
theorem ae_sampled_all_subclique_tests (W : Model Ω μ)
    (hW : ∀ r, Feasible r W) (n : ℕ) :
    ∀ᵐ c ∂(sampledColorLaw W n : Measure (CliquePair n → CappedColor)),
      ∀ k, 2 ≤ k → k ≤ n → ∀ e : Fin k ↪o Fin n,
        violation (fun p => c (pairEmbedding e p)) = 0 := by
  simp only [ae_all_iff]
  intro k hk hkn e
  have hrestr : Continuous (fun c : CliquePair n → CappedColor =>
      fun p : CliquePair k => c (pairEmbedding e p)) :=
    continuous_pi (fun p => continuous_apply (pairEmbedding e p))
  have hmeas : MeasurableSet {c : CliquePair n → CappedColor |
      violation (fun p => c (pairEmbedding e p)) = 0} :=
    measurableSet_eq_fun ((continuous_violation k).comp hrestr).measurable measurable_const
  apply Measure.ae_comp_of_ae_ae hmeas
  filter_upwards [ae_all_subclique_tests W (hW n) n] with x hx
  filter_upwards [hx] with c hc
  exact hc k hk hkn e
set_option maxHeartbeats 1200000 in
theorem ae_sampled_charge_nonneg (W : Model Ω μ)
    (hcharge : ∀ᵐ p ∂μ.prod μ, ∀ᵐ z ∂W.kernel p, 0 ≤ CappedColor.charge z)
    (n : ℕ) :
    ∀ᵐ c ∂(sampledColorLaw W n : Measure (CliquePair n → CappedColor)),
      ∀ e : CliquePair n, 0 ≤ CappedColor.charge (c e) := by
  simp only [ae_all_iff]
  intro e
  have hpair :=
    (DecoratedCounting.measurePreserving_pairProjection (μ := μ) e.val.1 e.val.2
      e.property.ne).quasiMeasurePreserving.ae hcharge
  have hmeas : MeasurableSet {c : CliquePair n → CappedColor |
      0 ≤ CappedColor.charge (c e)} :=
    (isClosed_le continuous_const
      (CappedColor.continuous_charge.comp (continuous_apply e))).measurableSet
  apply Measure.ae_comp_of_ae_ae hmeas
  filter_upwards [hpair] with x hx
  change ∀ᵐ c ∂Measure.pi (fun p : CliquePair n =>
    W.kernel (x p.val.1, x p.val.2)), 0 ≤ CappedColor.charge (c e)
  exact (measurePreserving_eval (fun p : CliquePair n =>
    W.kernel (x p.val.1, x p.val.2)) e).quasiMeasurePreserving.ae hx
theorem chargeMatrix_nonneg_of_all {n : ℕ} (c : CliquePair n → CappedColor)
    (hc : ∀ e, 0 ≤ CappedColor.charge (c e)) (i j : Fin n) :
    0 ≤ chargeMatrix c i j := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [chargeMatrix, pairColor_lt c i j hij]
    exact hc _
  · rw [chargeMatrix_self]
  · rw [chargeMatrix_symm, chargeMatrix, pairColor_lt c j i hji]
    exact hc _
theorem ae_sampled_configuration_dualFeasible (W : Model Ω μ)
    (hW : ∀ r, Feasible r W) (n : ℕ) :
    ∀ᵐ c ∂(sampledColorLaw W n : Measure (CliquePair n → CappedColor)),
      WeightedGraph.DualFeasible (configurationGraph c) (chargeMatrix c) := by
  filter_upwards [ae_sampled_all_subclique_tests W hW n] with c hc
  exact configuration_dualFeasible c hc
theorem sampleCharge_eq_uniform_objective {n : ℕ} (c : CliquePair n → CappedColor) :
    sampleCharge c = WeightedGraph.objective (fun _ : Fin n => (1 : ℝ) / n)
      (chargeMatrix c) := by
  rw [WeightedGraph.objective_div, chargeMatrix_objective]
  rfl
theorem sampleDensity_eq_uniform_density {n : ℕ} (c : CliquePair n → CappedColor) :
    sampleDensity c = WeightedGraph.density (configurationGraph c)
      (fun _ : Fin n => (1 : ℝ) / n) := by
  rw [WeightedGraph.density, WeightedGraph.objective_div,
    WeightedGraph.adjacency_objective, ← configuration_adjacency_sum]
  rfl
theorem sampleCharge_add_sampleDensity_le_half {n : ℕ}
    (c : CliquePair n → CappedColor) (hn : 0 < n)
    (hdual : WeightedGraph.DualFeasible (configurationGraph c) (chargeMatrix c))
    (hcharge : ∀ e, 0 ≤ CappedColor.charge (c e)) :
    sampleCharge c + sampleDensity c ≤ 1 / 2 := by
  have hnreal : (0 : ℝ) < n := by exact_mod_cast hn
  have hw : ∀ i : Fin n, 0 ≤ (1 : ℝ) / n := fun _ => div_nonneg (by norm_num) hnreal.le
  have hsum : (∑ _ : Fin n, (1 : ℝ) / n) = 1 := by
    simp [div_eq_mul_inv, hnreal.ne']
  rw [sampleCharge_eq_uniform_objective, sampleDensity_eq_uniform_density]
  exact WeightedGraph.nonnegative_dual_objective_add_density_le_half
    (configurationGraph c) (chargeMatrix c) hdual
    (chargeMatrix_nonneg_of_all c hcharge) _ hw hsum
theorem sampled_nonnegative_bound (W : Model Ω μ)
    (hW : ∀ r, Feasible r W)
    (hcharge : ∀ᵐ p ∂μ.prod μ, ∀ᵐ z ∂W.kernel p, 0 ≤ CappedColor.charge z)
    (n : ℕ) (hn : 0 < n) :
    (1 - 1 / (n : ℝ)) * (objective W + density W) ≤ 1 / 2 := by
  let C : C(CliquePair n → CappedColor, ℝ) :=
    ⟨sampleCharge, by unfold sampleCharge CappedColor.charge; fun_prop⟩
  let A : C(CliquePair n → CappedColor, ℝ) :=
    ⟨sampleDensity, by unfold sampleDensity CappedColor.adjacency; fun_prop⟩
  have hC : Integrable C (sampledColorLaw W n : Measure _) :=
    Integrable.of_bound C.continuous.aestronglyMeasurable ‖C‖
      (Eventually.of_forall fun c => C.norm_coe_le_norm c)
  have hA : Integrable A (sampledColorLaw W n : Measure _) :=
    Integrable.of_bound A.continuous.aestronglyMeasurable ‖A‖
      (Eventually.of_forall fun c => A.norm_coe_le_norm c)
  have hsample : ∀ᵐ c ∂(sampledColorLaw W n : Measure (CliquePair n → CappedColor)),
      C c + A c ≤ 1 / 2 := by
    filter_upwards [ae_sampled_configuration_dualFeasible W hW n,
      ae_sampled_charge_nonneg W hcharge n] with c hdual hnonneg
    exact sampleCharge_add_sampleDensity_le_half c hn hdual hnonneg
  have h := integral_mono_ae (hC.add hA) (integrable_const _) hsample
  change (∫ c, C c + A c ∂(sampledColorLaw W n : Measure
    (CliquePair n → CappedColor))) ≤ _ at h
  rw [integral_add hC hA] at h
  change (∫ c, sampleCharge c ∂(sampledColorLaw W n : Measure
      (CliquePair n → CappedColor))) +
    (∫ c, sampleDensity c ∂(sampledColorLaw W n : Measure
      (CliquePair n → CappedColor))) ≤ _ at h
  rw [integral_sampleCharge W n hn, integral_sampleDensity W n hn] at h
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at h
  nlinarith
theorem full_nonnegative_objective_add_density_le_half (W : Model Ω μ)
    (hW : ∀ r, Feasible r W)
    (hcharge : ∀ᵐ p ∂μ.prod μ, ∀ᵐ z ∂W.kernel p, 0 ≤ CappedColor.charge z) :
    objective W + density W ≤ 1 / 2 := by
  have hlim : Tendsto (fun n : ℕ =>
      (1 - 1 / ((n + 1 : ℕ) : ℝ)) * (objective W + density W)) atTop
      (𝓝 (objective W + density W)) := by
    have hzero : Tendsto (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
      simpa only [Nat.cast_add, Nat.cast_one] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hone : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    simpa only [sub_zero, one_mul] using
      (hone.sub hzero).mul_const (objective W + density W)
  apply le_of_tendsto hlim
  exact Eventually.of_forall (fun n =>
    sampled_nonnegative_bound W hW hcharge (n + 1) (Nat.succ_pos n))
theorem full_moment_nonnegative_objective_add_density_le_half (W : Model Ω μ)
    (hW : ∀ r, Feasible r W)
    (hcharge : ∀ᵐ p ∂μ.prod μ, 0 ≤ W.moment CappedColor.charge p) :
    objective W + density W ≤ 1 / 2 := by
  have hconditional : ∀ᵐ p ∂μ.prod μ, 0 ≤ conditionalCharge W p := by
    filter_upwards [hcharge] with p hp
    exact div_nonneg hp (adjacency_moment_mem W p).1
  have hcolors : ∀ᵐ p ∂μ.prod μ,
      ∀ᵐ c ∂(averaged W).kernel p, 0 ≤ CappedColor.charge c := by
    filter_upwards [hconditional] with p hp
    filter_upwards [averaged_deterministic W p] with c hc
    rw [hc]
    exact mul_nonneg hp (CappedColor.adjacency_mem c).1
  have h := full_nonnegative_objective_add_density_le_half (averaged W)
    (fun r => feasible_averaged W (hW r)) hcolors
  rwa [objective_averaged, density_averaged] at h
end Erdos1017.CappedModel
end
end
