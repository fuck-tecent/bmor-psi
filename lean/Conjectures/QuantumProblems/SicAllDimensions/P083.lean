import Conjectures.QuantumProblems.SicAllDimensions.P074
import Conjectures.QuantumProblems.SicAllDimensions.P079
import Conjectures.QuantumProblems.SicAllDimensions.P080
import Conjectures.QuantumProblems.SicAllDimensions.P082

/- Upstream marozols SIC-existence commit 91e3a438beb8dd4f580fd56195479981f0db49bd Apache-2.0 -/

section
noncomputable section
open Complex Filter MeasureTheory Set
open scoped Topology MatrixGroups
namespace SIC
set_option maxHeartbeats 600000 in
private theorem principalFiveTerm_crossed_rates (d : ℕ) (hd : 3 < d)
    (u₁ u₂ v₁ v₂ : ℤ)
    (hu : principalFiveTermLatticeIndex d u₁ u₂ < principalFiveTermUpperIndexBound d)
    (huNonneg : 0 ≤ principalFiveTermLatticeIndex d u₁ u₂)
    (hv : 1 ≤ principalFiveTermLatticeIndex d v₁ v₂) :
    0 < principalFiveTermUpperRate d (u₁ + 1)
        (principalFiveTermLatticeArgument d u₁ u₂) ∧
      principalFiveTermLowerRate d (u₁ + 1) v₁
        (principalFiveTermLatticeArgument d u₁ u₂)
        (principalFiveTermLatticeArgument d v₁ v₂) < 0 := by
  constructor
  · rw [principalFiveTermUpperRate_latticeArgument d hd]
    exact sub_pos.mpr ((principalFiveTermLatticeRate_lt_one_iff d hd u₁ u₂).2
      (by omega))
  · rw [principalFiveTermLowerRate_latticeArgument d hd]
    have hsum : 0 < principalFiveTermLatticeIndex d u₁ u₂ +
        principalFiveTermLatticeIndex d v₁ v₂ := by omega
    exact neg_lt_zero.mpr ((principalFiveTermLatticeRates_add_pos_iff d hd u₁ u₂ v₁ v₂).2
      hsum)
set_option maxHeartbeats 600000 in
private theorem principalFiveTerm_crossed_shiftedRegular (d : ℕ) (hd : 3 < d)
    (y x : ℝ)
    (hx : IsRegularPeriodLatticeCrossing (principalRoot d) y x) :
    IsRegularPeriodLatticeCrossing (principalRoot d)
      (principalFiveTermShiftedParameter d y) x := by
  refine ⟨hx.base, ?_⟩
  have h := (isPeriodLatticePoint_add_int_mul_add_int_iff
    (principalRoot d : ℂ) ((x : ℂ) + y) ((principalA d) 0 0) ((principalA d) 0 1)).not.mpr
      hx.shifted
  rw [principalFiveTermShiftedParameter_eq d hd y]
  simpa only [add_assoc] using h
set_option maxHeartbeats 600000 in
private theorem principalFiveTerm_crossed_leftBound (d : ℕ) (hd : 3 < d)
    (v₁ m : ℤ) (y x : ℝ)
    (hx : -((v₁ : ℝ) * principalRoot d ^ 3 / ((principalA d) 1 0 : ℝ) + y) < x) :
    (-((m + (v₁ - (principalA d) 0 0) : ℤ) : ℝ) * principalRoot d ^ 3 - 1) /
        ((principalA d) 1 0 : ℝ) - principalFiveTermShiftedParameter d y <
      x - (m : ℝ) * principalRoot d ^ 3 / ((principalA d) 1 0 : ℝ) := by
  have hc : ((principalA d) 1 0 : ℝ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (principalA_lowerLeft_pos d hd))
  have hident :
      (-((m + (v₁ - (principalA d) 0 0) : ℤ) : ℝ) * principalRoot d ^ 3 - 1) /
          ((principalA d) 1 0 : ℝ) - principalFiveTermShiftedParameter d y =
        -((v₁ : ℝ) * principalRoot d ^ 3 / ((principalA d) 1 0 : ℝ) + y) -
          (m : ℝ) * principalRoot d ^ 3 / ((principalA d) 1 0 : ℝ) := by
    dsimp [principalFiveTermShiftedParameter]
    push_cast
    field_simp [hc]
    ring
  rw [hident]
  linarith
set_option maxHeartbeats 600000 in
private theorem principalFiveTerm_crossed_latticeCoefficient (d : ℕ) (hd : 3 < d)
    (v₁ v₂ : ℤ) :
    principalFiveTermRationalCharacteristic d v₁ v₂ 1 =
      -(v₁ : ℚ) - (principalFiveTermLatticeIndex d v₁ v₂ : ℚ) /
        (principalFiveTermUpperIndexBound d : ℚ) := by
  have hd3 : (d : ℚ) - 3 ≠ 0 := by
    exact_mod_cast (by omega : (d : ℤ) - 3 ≠ 0)
  simp [principalFiveTermRationalCharacteristic, latticeCharacteristicLift, coe_principalA,
    principalDilogOrder, principalFiveTermLatticeIndex, principalFiveTermUpperIndexBound,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.adjugate_fin_two,
    Nat.cast_sub (by omega : 3 ≤ d)]
  field_simp [hd3]
  ring
set_option maxHeartbeats 600000 in
private theorem principalFiveTerm_crossed_latticeSecond (d : ℕ) (hd : 3 < d)
    (v₁ v₂ : ℤ) :
    -((principalA d) 1 0 : ℚ) * principalFiveTermRationalCharacteristic d v₁ v₂ 0 +
      ((d : ℚ) - 1) * principalFiveTermRationalCharacteristic d v₁ v₂ 1 =
        (principalFiveTermLatticeIndex d v₁ v₂ : ℚ) /
          (principalFiveTermUpperIndexBound d : ℚ) := by
  have hrow := congrFun
    (ratVecAction_rationalCharacteristic_sub d hd v₁ v₂) 1
  simp only [Pi.sub_apply, ratVecAction, Matrix.mulVec_fin_two,
    Matrix.cons_val_one, Matrix.cons_val_fin_one] at hrow
  rw [principalFiveTerm_crossed_latticeCoefficient d hd v₁ v₂] at *
  simp [coe_principalA] at hrow ⊢
  linear_combination -hrow
set_option maxHeartbeats 600000 in
private theorem principalFiveTerm_crossed_denominator_rat
    (d : ℕ) (hd : 3 < d) (v₁ v₂ m j k l : ℤ)
    (hpoint : (j : ℂ) / (((principalA d) 1 0 : ℤ) : ℂ) -
        (m : ℂ) * (principalRoot d : ℂ) ^ 3 / (((principalA d) 1 0 : ℤ) : ℂ) +
          (principalFiveTermShiftedParameter d
            (principalFiveTermLatticeArgument d v₁ v₂) : ℂ) =
        (k : ℂ) * (principalRoot d : ℂ) + l) :
    let A : ℚ := principalFiveTermRationalCharacteristic d v₁ v₂ 1
    let B : ℚ := principalFiveTermRationalCharacteristic d v₁ v₂ 0
    let a : ℤ := (principalA d) 0 0
    let b : ℤ := (principalA d) 0 1
    let c : ℤ := (principalA d) 1 0
    A + a - m - k = 0 ∧
      (l : ℚ) - ((j : ℚ) + m * ((d : ℚ) - 1)) / c + B - b = 0 := by
  dsimp
  let A : ℚ := principalFiveTermRationalCharacteristic d v₁ v₂ 1
  let B : ℚ := principalFiveTermRationalCharacteristic d v₁ v₂ 0
  let a : ℤ := (principalA d) 0 0
  let b : ℤ := (principalA d) 0 1
  let c : ℤ := (principalA d) 1 0
  have hc : (c : ℝ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (principalA_lowerLeft_pos d hd))
  have hε : principalRoot d ^ 3 = (c : ℝ) * principalRoot d + (1 - (d : ℝ)) := by
    simpa [c, coe_principalA] using principalRoot_pow_three_eq d hd
  have hy : principalFiveTermLatticeArgument d v₁ v₂ =
      (A : ℝ) * principalRoot d - (B : ℝ) := by
    simpa only [A, B, fracSymplecticFormRat] using
      (fracSymplecticFormRat_rationalCharacteristic d hd v₁ v₂).symm
  have hshift : principalFiveTermShiftedParameter d
      (principalFiveTermLatticeArgument d v₁ v₂) =
        principalFiveTermLatticeArgument d v₁ v₂ +
          (a : ℝ) * principalRoot d + b := by
    have hs := congrArg Complex.re
      (principalFiveTermShiftedParameter_eq d hd
        (principalFiveTermLatticeArgument d v₁ v₂))
    simpa only [a, b, Complex.ofReal_re, Complex.intCast_re, Complex.mul_re,
      Complex.ofReal_im, Complex.intCast_im, mul_zero, sub_zero, zero_mul, add_zero,
      Complex.add_re, add_assoc] using hs
  have hreal : (j : ℝ) / c - (m : ℝ) * principalRoot d ^ 3 / c +
      principalFiveTermShiftedParameter d
        (principalFiveTermLatticeArgument d v₁ v₂) =
        (k : ℝ) * principalRoot d + l := by
    exact_mod_cast hpoint
  have hcoord : (j : ℝ) / c - (m : ℝ) * principalRoot d ^ 3 / c +
      principalFiveTermShiftedParameter d
        (principalFiveTermLatticeArgument d v₁ v₂) =
        ((A + a - m : ℚ) : ℝ) * principalRoot d +
          (((j : ℚ) + m * ((d : ℚ) - 1)) / c - B + b : ℚ) := by
    rw [hshift, hy, hε]
    push_cast
    field_simp [hc]
    ring
  have hrel : (((A + a - m - k : ℚ) : ℝ) * principalRoot d) =
      (((l : ℚ) - ((j : ℚ) + m * ((d : ℚ) - 1)) / c + B - b : ℚ) : ℝ) := by
    have h := hcoord.symm.trans hreal
    push_cast at h ⊢
    linear_combination h
  have hcoeff : (A + a - m - k : ℚ) = 0 := by
    exact (ratCast_eq_zero_of_irrational_mul (principalRoot_irrational d hd) hrel).1
  have hconstant : (l : ℚ) - ((j : ℚ) + m * ((d : ℚ) - 1)) / c + B - b = 0 := by
    exact (ratCast_eq_zero_of_irrational_mul (principalRoot_irrational d hd) hrel).2
  exact ⟨hcoeff, hconstant⟩
set_option maxHeartbeats 600000 in
private theorem principalFiveTerm_crossed_denominator_coordinates
    (d : ℕ) (hd : 3 < d) (v₁ v₂ m j k l : ℤ)
    (hv : 1 ≤ principalFiveTermLatticeIndex d v₁ v₂ ∧
      principalFiveTermLatticeIndex d v₁ v₂ ≤ principalFiveTermUpperIndexBound d)
    (hpoint : (j : ℂ) / (((principalA d) 1 0 : ℤ) : ℂ) -
        (m : ℂ) * (principalRoot d : ℂ) ^ 3 / (((principalA d) 1 0 : ℤ) : ℂ) +
          (principalFiveTermShiftedParameter d
            (principalFiveTermLatticeArgument d v₁ v₂) : ℂ) =
        (k : ℂ) * (principalRoot d : ℂ) + l) :
    principalFiveTermLatticeIndex d v₁ v₂ = principalFiveTermUpperIndexBound d ∧
      (1 - (d : ℤ)) * k - (principalA d) 1 0 * l = -j := by
  let A : ℚ := principalFiveTermRationalCharacteristic d v₁ v₂ 1
  let B : ℚ := principalFiveTermRationalCharacteristic d v₁ v₂ 0
  let a : ℤ := (principalA d) 0 0
  let b : ℤ := (principalA d) 0 1
  let c : ℤ := (principalA d) 1 0
  let S : ℤ := principalFiveTermLatticeIndex d v₁ v₂
  let H : ℤ := principalFiveTermUpperIndexBound d
  have hH : 0 < H := principalFiveTermUpperIndexBound_pos d hd
  obtain ⟨hcoeff, hconstant⟩ :=
    principalFiveTerm_crossed_denominator_rat d hd v₁ v₂ m j k l hpoint
  change A + a - m - k = 0 at hcoeff
  change (l : ℚ) - ((j : ℚ) + m * ((d : ℚ) - 1)) / c + B - b = 0 at hconstant
  have hA := principalFiveTerm_crossed_latticeCoefficient d hd v₁ v₂
  have hB := principalFiveTerm_crossed_latticeSecond d hd v₁ v₂
  change A = -(v₁ : ℚ) - (S : ℚ) / H at hA
  change -(c : ℚ) * B + ((d : ℚ) - 1) * A = (S : ℚ) / H at hB
  have hHQ : (0 : ℚ) < H := by exact_mod_cast hH
  have hSQ : (0 : ℚ) < S := by exact_mod_cast hv.1
  have hSleQ : (S : ℚ) ≤ H := by exact_mod_cast hv.2
  have hratio : (S : ℚ) / H = ((a - m - k - v₁ : ℤ) : ℚ) := by
    push_cast
    linear_combination hA - hcoeff
  have hunit : a - m - k - v₁ = 1 := by
    have hpos : (0 : ℚ) < (a - m - k - v₁ : ℤ) := by
      rw [← hratio]
      exact div_pos hSQ hHQ
    have hle : ((a - m - k - v₁ : ℤ) : ℚ) ≤ 1 := by
      rw [← hratio]
      exact (div_le_one hHQ).2 hSleQ
    have hposInt : 0 < a - m - k - v₁ := by exact_mod_cast hpos
    have hleInt : a - m - k - v₁ ≤ 1 := by exact_mod_cast hle
    omega
  have hS : S = H := by
    have hr : (S : ℚ) / H = 1 := by rw [hratio, hunit]; norm_num
    exact_mod_cast (div_eq_one_iff_eq hHQ.ne').mp hr
  have hcQ : (c : ℚ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (principalA_lowerLeft_pos d hd))
  have hdet : (a : ℚ) * (1 - (d : ℚ)) - (b : ℚ) * c = 1 := by
    simp [a, b, c, coe_principalA]
    ring
  have hcoordQ : ((1 - (d : ℚ)) * k - (c : ℚ) * l) = -(j : ℚ) := by
    rw [hS] at hB
    have hratio' : (H : ℚ) / H = 1 := by field_simp [hHQ.ne']
    rw [hratio'] at hB
    field_simp [hcQ] at hconstant
    linear_combination -(1 - (d : ℚ)) * hcoeff - hconstant - hB + hdet
  exact ⟨hS, by exact_mod_cast hcoordQ⟩
set_option maxHeartbeats 600000 in
private theorem principalFiveTerm_crossed_denominator_nonpos
    (d : ℕ) (hd : 3 < d) (v₁ v₂ m j : ℤ)
    (hv : 1 ≤ principalFiveTermLatticeIndex d v₁ v₂ ∧
      principalFiveTermLatticeIndex d v₁ v₂ ≤ principalFiveTermUpperIndexBound d)
    (hj : 0 ≤ j) :
    meromorphicOrderAt (principalFaddeev d
      (m + v₁ - (principalA d) 0 0) 0)
        ((j : ℂ) / (((principalA d) 1 0 : ℤ) : ℂ) -
          (m : ℂ) * (principalRoot d : ℂ) ^ 3 /
            (((principalA d) 1 0 : ℤ) : ℂ) +
          (principalFiveTermShiftedParameter d
            (principalFiveTermLatticeArgument d v₁ v₂) : ℂ)) ≤ 0 := by
  let z : ℂ := (j : ℂ) / (((principalA d) 1 0 : ℤ) : ℂ) -
    (m : ℂ) * (principalRoot d : ℂ) ^ 3 /
      (((principalA d) 1 0 : ℤ) : ℂ) +
    (principalFiveTermShiftedParameter d
      (principalFiveTermLatticeArgument d v₁ v₂) : ℂ)
  by_cases hlat : IsPeriodLatticePoint (principalRoot d : ℂ) z
  · obtain ⟨l, k, hpoint⟩ := hlat
    apply le_of_not_gt
    intro hpos
    have hpos' : 0 < meromorphicOrderAt
        (principalFaddeev d (m + v₁ - (principalA d) 0 0) 0)
        ((k : ℂ) * (principalRoot d : ℂ) + l) := by
      change 0 < meromorphicOrderAt
        (principalFaddeev d (m + v₁ - (principalA d) 0 0) 0) z at hpos
      rw [hpoint] at hpos
      simpa only [add_comm] using hpos
    obtain ⟨_, hdiv⟩ :=
      (meromorphicOrderAt_principalFaddeev_pos_iff d hd
        (m + v₁ - (principalA d) 0 0) 0 k l).mp hpos'
    have hcoords := (principalFiveTerm_crossed_denominator_coordinates
      d hd v₁ v₂ m j k l hv (by simpa only [z, add_comm] using hpoint)).2
    rw [show (principalA d) 1 0 = (d : ℤ) * ((d : ℤ) - 2) by simp [coe_principalA]]
      at hcoords
    omega
  · rw [meromorphicOrderAt_principalFaddeev_eq_zero
      d hd _ _ z hlat]
set_option maxHeartbeats 600000 in
private theorem principalFiveTerm_crossed_numerator_coordinates
    (d : ℕ) (hd : 3 < d) (m j k l : ℤ)
    (hpoint : (j : ℂ) / (((principalA d) 1 0 : ℤ) : ℂ) -
        (m : ℂ) * (principalRoot d : ℂ) ^ 3 /
          (((principalA d) 1 0 : ℤ) : ℂ) =
        (k : ℂ) * (principalRoot d : ℂ) + l) :
    k = -m ∧ (principalA d) 1 0 * l = j + m * ((d : ℤ) - 1) := by
  let c : ℤ := (principalA d) 1 0
  have hc : (c : ℝ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (principalA_lowerLeft_pos d hd))
  have hε : principalRoot d ^ 3 = (c : ℝ) * principalRoot d + (1 - (d : ℝ)) := by
    simpa [c, coe_principalA] using principalRoot_pow_three_eq d hd
  have hreal : (j : ℝ) / c - (m : ℝ) * principalRoot d ^ 3 / c =
      (k : ℝ) * principalRoot d + l := by
    exact_mod_cast hpoint
  have hrel : (((m + k : ℤ) : ℚ) : ℝ) * principalRoot d =
      ((((j + m * ((d : ℤ) - 1) - c * l : ℤ) : ℚ) / c : ℚ) : ℝ) := by
    push_cast at *
    field_simp [hc] at hreal ⊢
    linear_combination -hreal - (m : ℝ) * hε
  obtain ⟨hfirst, hsecond⟩ :=
    ratCast_eq_zero_of_irrational_mul (principalRoot_irrational d hd) hrel
  have hk : k = -m := by
    have h : m + k = 0 := by exact_mod_cast hfirst
    omega
  have hl : c * l = j + m * ((d : ℤ) - 1) := by
    have h : j + m * ((d : ℤ) - 1) - c * l = 0 := by
      have hcQ : (c : ℚ) ≠ 0 := by exact_mod_cast hc
      have hnum : ((j + m * ((d : ℤ) - 1) - c * l : ℤ) : ℚ) = 0 :=
        ((div_eq_zero_iff).mp hsecond).resolve_right hcQ
      exact_mod_cast hnum
    omega
  exact ⟨hk, hl⟩
set_option maxHeartbeats 600000 in
private theorem principalFiveTerm_crossed_kernel_order_ge_neg_one
    (d : ℕ) (hd : 3 < d) (ℓ v₁ v₂ m j : ℤ) (w : ℝ)
    (hv : 1 ≤ principalFiveTermLatticeIndex d v₁ v₂ ∧
      principalFiveTermLatticeIndex d v₁ v₂ ≤ principalFiveTermUpperIndexBound d)
    (hj : 0 ≤ j) :
    (-1 : WithTop ℤ) ≤ meromorphicOrderAt
      (principalFiveTermKernel d ℓ (v₁ - (principalA d) 0 0) w
        (principalFiveTermShiftedParameter d
          (principalFiveTermLatticeArgument d v₁ v₂)) m)
        ((j : ℂ) / (((principalA d) 1 0 : ℤ) : ℂ) -
          (m : ℂ) * (principalRoot d : ℂ) ^ 3 /
            (((principalA d) 1 0 : ℤ) : ℂ)) := by
  let z : ℂ := (j : ℂ) / (((principalA d) 1 0 : ℤ) : ℂ) -
    (m : ℂ) * (principalRoot d : ℂ) ^ 3 /
      (((principalA d) 1 0 : ℤ) : ℂ)
  let y' := principalFiveTermShiftedParameter d
    (principalFiveTermLatticeArgument d v₁ v₂)
  rw [meromorphicOrderAt_principalFiveTermKernel d hd]
  have hN := meromorphicOrderAt_principalFaddeev_ge_neg_one d hd (m + 1) 0 z
  have hD := principalFiveTerm_crossed_denominator_nonpos d hd v₁ v₂ m j hv hj
  rw [meromorphicOrderAt_fun_comp_add_const_eq_meromorphicOrderAt]
  have hD' : meromorphicOrderAt
      (principalFaddeev d (m + (v₁ - (principalA d) 0 0)) 0)
        (z + (y' : ℂ)) ≤ 0 := by
    simpa only [z, y', sub_eq_add_neg, add_assoc] using hD
  have hneg : 0 ≤ -(meromorphicOrderAt
      (principalFaddeev d (m + (v₁ - (principalA d) 0 0)) 0)
        (z + (y' : ℂ))) := by
    rcases lt_or_eq_of_le hD' with hlt | heq
    · exact le_of_lt ((LinearOrderedAddCommGroupWithTop.neg_pos).2 (Or.inl hlt))
    · rw [heq]
      simp
  rw [sub_eq_add_neg]
  exact hN.trans (le_add_of_nonneg_right hneg)
set_option maxHeartbeats 600000 in
private theorem principalFiveTerm_crossed_kernel_order_nonneg
    (d : ℕ) (hd : 3 < d) (ℓ v₁ v₂ m j : ℤ) (w : ℝ)
    (hv : 1 ≤ principalFiveTermLatticeIndex d v₁ v₂ ∧
      principalFiveTermLatticeIndex d v₁ v₂ ≤ principalFiveTermUpperIndexBound d)
    (hj : 0 ≤ j)
    (hlat : ¬ IsPeriodLatticePoint (principalRoot d : ℂ)
      ((j : ℂ) / (((principalA d) 1 0 : ℤ) : ℂ) -
        (m : ℂ) * (principalRoot d : ℂ) ^ 3 /
          (((principalA d) 1 0 : ℤ) : ℂ))) :
    0 ≤ meromorphicOrderAt
      (principalFiveTermKernel d ℓ (v₁ - (principalA d) 0 0) w
        (principalFiveTermShiftedParameter d
          (principalFiveTermLatticeArgument d v₁ v₂)) m)
        ((j : ℂ) / (((principalA d) 1 0 : ℤ) : ℂ) -
          (m : ℂ) * (principalRoot d : ℂ) ^ 3 /
            (((principalA d) 1 0 : ℤ) : ℂ)) := by
  rw [meromorphicOrderAt_principalFiveTermKernel d hd,
    meromorphicOrderAt_principalFaddeev_eq_zero d hd _ _ _ hlat,
    meromorphicOrderAt_fun_comp_add_const_eq_meromorphicOrderAt]
  have hD := principalFiveTerm_crossed_denominator_nonpos d hd v₁ v₂ m j hv hj
  have hD' : meromorphicOrderAt
      (principalFaddeev d (m + (v₁ - (principalA d) 0 0)) 0)
        ((j : ℂ) / (((principalA d) 1 0 : ℤ) : ℂ) -
          (m : ℂ) * (principalRoot d : ℂ) ^ 3 /
            (((principalA d) 1 0 : ℤ) : ℂ) +
          (principalFiveTermShiftedParameter d
            (principalFiveTermLatticeArgument d v₁ v₂) : ℂ)) ≤ 0 := by
    simpa only [sub_eq_add_neg, add_assoc] using hD
  have hneg : 0 ≤ -(meromorphicOrderAt
      (principalFaddeev d (m + (v₁ - (principalA d) 0 0)) 0)
        ((j : ℂ) / (((principalA d) 1 0 : ℤ) : ℂ) -
          (m : ℂ) * (principalRoot d : ℂ) ^ 3 /
            (((principalA d) 1 0 : ℤ) : ℂ) +
          (principalFiveTermShiftedParameter d
            (principalFiveTermLatticeArgument d v₁ v₂) : ℂ))) := by
    rcases lt_or_eq_of_le hD' with hlt | heq
    · exact le_of_lt ((LinearOrderedAddCommGroupWithTop.neg_pos).2 (Or.inl hlt))
    · rw [heq]
      simp
  simpa only [sub_eq_add_neg, zero_add] using hneg
set_option maxHeartbeats 600000 in
private theorem principalFiveTerm_crossed_rightPole_of_lattice
    (d : ℕ) (hd : 3 < d) (m j : ℤ) (hj : 0 ≤ j)
    (hlat : IsPeriodLatticePoint (principalRoot d : ℂ)
      ((j : ℂ) / (((principalA d) 1 0 : ℤ) : ℂ) -
        (m : ℂ) * (principalRoot d : ℂ) ^ 3 /
          (((principalA d) 1 0 : ℤ) : ℂ))) :
    ∃ k : ℤ,
      faddeevModularUHPIndex (principalA d) m k j.toNat = 0 ∧
        faddeevModularUHPPole (principalA d) (principalRoot d) k j.toNat =
          (j : ℂ) / (((principalA d) 1 0 : ℤ) : ℂ) -
            (m : ℂ) * (principalRoot d : ℂ) ^ 3 /
              (((principalA d) 1 0 : ℤ) : ℂ) := by
  obtain ⟨l, K, hp⟩ := hlat
  have hl := (principalFiveTerm_crossed_numerator_coordinates d hd m j K l
    (by simpa only [add_comm] using hp)).2
  let a : ℤ := (principalA d) 0 0
  let b : ℤ := (principalA d) 0 1
  let c : ℤ := (principalA d) 1 0
  let k : ℤ := a * l + b * m
  have hdet : a * (1 - (d : ℤ)) - b * c = 1 := by
    simp [a, b, c, coe_principalA]
    ring
  have hjcast : ((j.toNat : ℕ) : ℤ) = j := by omega
  have hjC : (j.toNat : ℂ) = (j : ℂ) := by exact_mod_cast hjcast
  have hN : faddeevModularUHPIndex (principalA d) m k j.toNat = 0 := by
    simp only [faddeevModularUHPIndex, hjcast, k, a, b]
    linear_combination ((principalA d) 0 0) * hl - m * hdet
  refine ⟨k, hN, ?_⟩
  have hc : (c : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (principalA_lowerLeft_pos d hd))
  have hε : fltDenominator (principalA d : (Matrix (Fin 2) (Fin 2) ℤ)) (principalRoot d : ℂ) =
      (principalRoot d : ℂ) ^ 3 :=
    fltDenominator_principalA_principalRoot_complex d hd
  have hlin := faddeevModularUHPPole_linear (principalA d)
    (principalRoot d : ℂ) (by rw [hε]; exact pow_ne_zero _ (ofReal_principalRoot_ne_zero d hd))
    m k j.toNat
  rw [hε, hN] at hlin
  have hlin' : (c : ℂ) *
      faddeevModularUHPPole (principalA d) (principalRoot d) k j.toNat +
        (principalRoot d : ℂ) ^ 3 * m = j := by
    simpa only [c, hjC, Int.cast_zero, mul_zero, zero_add] using hlin
  calc
    _ = ((j : ℂ) - (m : ℂ) * (principalRoot d : ℂ) ^ 3) / (c : ℂ) := by
      apply (eq_div_iff hc).2
      linear_combination hlin'
    _ = _ := by ring
set_option maxHeartbeats 600000 in
private theorem principalFiveTerm_crossed_rightPole_zeroIndex
    (d : ℕ) (hd : 3 < d) (m k : ℤ) (j : ℕ) (x : ℝ)
    (hx : x < principalRoot d ^ 3 / ((principalA d) 1 0 : ℝ))
    (hN : 0 ≤ faddeevModularUHPIndex (principalA d) m k j)
    (hleft : (faddeevModularUHPPole (principalA d) (principalRoot d) k j).re <
      x - (m : ℝ) * principalRoot d ^ 3 / ((principalA d) 1 0 : ℝ)) :
    faddeevModularUHPIndex (principalA d) m k j = 0 ∧
      faddeevModularUHPPole (principalA d) (principalRoot d) k j +
        (m : ℂ) * (principalRoot d : ℂ) ^ 3 /
          (((principalA d) 1 0 : ℤ) : ℂ) =
        (j : ℂ) / (((principalA d) 1 0 : ℤ) : ℂ) := by
  let N := faddeevModularUHPIndex (principalA d) m k j
  let c : ℝ := ((principalA d) 1 0 : ℝ)
  let ε := principalRoot d ^ 3
  have hc : 0 < c := by
    dsimp [c]
    exact_mod_cast principalA_lowerLeft_pos d hd
  have hε : 0 < ε := pow_pos (principalRoot_pos d hd) _
  have hreal := re_faddeevModularUHPPole (principalA d)
    (principalA_lowerLeft_pos d hd) (principalRoot d : ℂ)
    (fltDenominator_principalA_principalRoot_ne_zero d hd) m k j
  have hreal' : (faddeevModularUHPPole (principalA d) (principalRoot d) k j).re =
      (((N : ℝ) - m) * ε + j) / c := by
    simpa only [N, c, ε, fltDenominator_principalA_principalRoot_complex d hd,
      ← Complex.ofReal_pow, Complex.ofReal_re] using hreal
  have hbound : (N : ℝ) * ε + j < c * x := by
    rw [hreal'] at hleft
    change (((N : ℝ) - m) * ε + j) / c < x - (m : ℝ) * ε / c at hleft
    have hmul := (div_lt_iff₀ hc).mp hleft
    have hcan : (m : ℝ) * ε / c * c = (m : ℝ) * ε :=
      div_mul_cancel₀ _ hc.ne'
    nlinarith [hmul]
  have hcx : c * x < ε := by
    simpa only [c, ε, mul_comm] using (lt_div_iff₀ hc).mp hx
  have hN0 : N = 0 := by
    by_contra hne
    have hN1 : (1 : ℤ) ≤ N := by omega
    have hN1r : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    have hmul := mul_le_mul_of_nonneg_right hN1r hε.le
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg _
    nlinarith
  refine ⟨hN0, ?_⟩
  have hlin := faddeevModularUHPPole_linear (principalA d)
    (principalRoot d : ℂ) (fltDenominator_principalA_principalRoot_ne_zero d hd)
    m k j
  have hN0' : faddeevModularUHPIndex (principalA d) m k j = 0 := hN0
  rw [fltDenominator_principalA_principalRoot_complex d hd, hN0'] at hlin
  have hcC : ((((principalA d) 1 0 : ℤ) : ℂ)) ≠ 0 := by
    exact_mod_cast (ne_of_gt (principalA_lowerLeft_pos d hd))
  field_simp [hcC]
  simp only [Int.cast_zero, mul_zero, zero_add] at hlin
  linear_combination hlin
set_option maxHeartbeats 600000 in
private theorem principalFiveTerm_crossed_differenceSum_germ
    (d : ℕ) (hd : 3 < d) (ℓ p : ℤ) (w y : ℝ) (z : ℂ) :
    principalFiveTermDifferenceSum d ℓ p w y =ᶠ[𝓝[≠] z]
      (fun ζ => (1 - Complex.exp (2 * Real.pi * I *
        ((y : ℂ) + p * (principalRoot d : ℂ)))) *
          ∑ m : FiveTermIndex (principalA d),
            principalFiveTermKernel d ℓ (p - (principalA d) 0 0) w
              (principalFiveTermShiftedParameter d y) ((m : ℕ) : ℤ)
              (ζ - ((m : ℕ) : ℂ) * (principalRoot d : ℂ) ^ 3 /
                ((principalA d) 1 0 : ℂ))) := by
  have hEach (m : FiveTermIndex (principalA d)) :
      (fun ζ => principalFiveTermDifferenceKernel d ℓ p w y ((m : ℕ) : ℤ)
        (ζ - ((m : ℕ) : ℂ) * (principalRoot d : ℂ) ^ 3 /
          ((principalA d) 1 0 : ℂ))) =ᶠ[𝓝[≠] z]
      (fun ζ => (1 - Complex.exp (2 * Real.pi * I *
        ((y : ℂ) + p * (principalRoot d : ℂ)))) *
        principalFiveTermKernel d ℓ (p - (principalA d) 0 0) w
          (principalFiveTermShiftedParameter d y) ((m : ℕ) : ℤ)
          (ζ - ((m : ℕ) : ℂ) * (principalRoot d : ℂ) ^ 3 /
            ((principalA d) 1 0 : ℂ))) := by
    let v : ℂ := ((m : ℕ) : ℂ) * (principalRoot d : ℂ) ^ 3 /
      ((principalA d) 1 0 : ℂ)
    have ht : Tendsto (fun ζ : ℂ => ζ - v) (𝓝[≠] z) (𝓝[≠] (z - v)) := by
      simpa only [sub_eq_add_neg] using tendsto_add_const_nhdsNE (-v) z
    simpa only [v, Function.comp_def] using
      (principalFiveTermDifferenceKernel_eventuallyEq d hd ℓ p w y
        ((m : ℕ) : ℤ) (z - v)).comp_tendsto ht
  filter_upwards [Filter.eventually_all.mpr hEach] with ζ hζ
  simp only [principalFiveTermDifferenceSum, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun m _ => hζ m)
set_option maxHeartbeats 600000 in
private theorem principalFiveTerm_crossed_Gposition
    (d : ℕ) (hd : 3 < d) (m : FiveTermIndex (principalA d))
    (kj : ℤ × ℕ) (x : ℝ)
    (hx : x < principalRoot d ^ 3 / ((principalA d) 1 0 : ℝ))
    (hG : 0 ≤ faddeevModularUHPIndex (principalA d) ((m : ℕ) : ℤ) kj.1 kj.2 ∧
      (faddeevModularUHPPole (principalA d) (principalRoot d) kj.1 kj.2).re <
        x - ((m : ℕ) : ℝ) * principalRoot d ^ 3 / ((principalA d) 1 0 : ℝ)) :
    faddeevModularUHPIndex (principalA d) ((m : ℕ) : ℤ) kj.1 kj.2 = 0 ∧
      faddeevModularUHPPole (principalA d) (principalRoot d) kj.1 kj.2 +
        ((m : ℕ) : ℂ) * (principalRoot d : ℂ) ^ 3 /
          (((principalA d) 1 0 : ℤ) : ℂ) =
        (kj.2 : ℂ) / (((principalA d) 1 0 : ℤ) : ℂ) :=
  principalFiveTerm_crossed_rightPole_zeroIndex d hd ((m : ℕ) : ℤ)
    kj.1 kj.2 x hx hG.1 hG.2
set_option maxHeartbeats 600000 in
private theorem principalFiveTerm_crossed_rightPole_mem_F
    (d : ℕ) (x : ℝ) (F : Finset ℤ)
    (hF : ∀ j : ℤ, 0 ≤ j →
      (j : ℝ) / ((principalA d) 1 0 : ℝ) < x → j ∈ F)
    (m : ℤ) (kj : ℤ × ℕ)
    (hpos : faddeevModularUHPPole (principalA d) (principalRoot d) kj.1 kj.2 +
      (m : ℂ) * (principalRoot d : ℂ) ^ 3 /
        (((principalA d) 1 0 : ℤ) : ℂ) =
      (kj.2 : ℂ) / (((principalA d) 1 0 : ℤ) : ℂ))
    (hleft : (faddeevModularUHPPole (principalA d) (principalRoot d) kj.1 kj.2).re <
      x - (m : ℝ) * principalRoot d ^ 3 / ((principalA d) 1 0 : ℝ)) :
    (kj.2 : ℤ) ∈ F := by
  let ε := principalRoot d ^ 3
  let c : ℝ := ((principalA d) 1 0 : ℝ)
  have hpos' :
      faddeevModularUHPPole (principalA d) (principalRoot d) kj.1 kj.2 +
        (((m : ℝ) * ε / c : ℝ) : ℂ) = (((kj.2 : ℝ) / c : ℝ) : ℂ) := by
    simpa only [ε, c, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_intCast, Complex.ofReal_natCast] using hpos
  have hre :
      (faddeevModularUHPPole (principalA d) (principalRoot d) kj.1 kj.2).re +
        (m : ℝ) * ε / c = (kj.2 : ℝ) / c := by
    simpa only [Complex.add_re, Complex.ofReal_re] using congrArg Complex.re hpos'
  apply hF _ (by exact_mod_cast Nat.zero_le kj.2)
  push_cast
  linarith
set_option maxHeartbeats 600000 in
private theorem principalFiveTerm_crossed_Gposition_mem_F
    (d : ℕ) (hd : 3 < d) (x : ℝ) (F : Finset ℤ)
    (hx : x < principalRoot d ^ 3 / ((principalA d) 1 0 : ℝ))
    (hF : ∀ j : ℤ, 0 ≤ j →
      (j : ℝ) / ((principalA d) 1 0 : ℝ) < x → j ∈ F)
    (m : FiveTermIndex (principalA d)) (kj : ℤ × ℕ)
    (hG : 0 ≤ faddeevModularUHPIndex (principalA d) ((m : ℕ) : ℤ) kj.1 kj.2 ∧
      (faddeevModularUHPPole (principalA d) (principalRoot d) kj.1 kj.2).re <
        x - ((m : ℕ) : ℝ) * principalRoot d ^ 3 / ((principalA d) 1 0 : ℝ)) :
    (kj.2 : ℤ) ∈ F := by
  obtain ⟨_, hpos⟩ := principalFiveTerm_crossed_Gposition d hd m kj x hx hG
  exact principalFiveTerm_crossed_rightPole_mem_F d x F hF
    ((m : ℕ) : ℤ) kj hpos hG.2
set_option maxHeartbeats 600000 in
private theorem principalFiveTerm_crossed_column_left
    (d : ℕ) (m : FiveTermIndex (principalA d))
    (j : ℤ) (x : ℝ)
    (hjx : (j : ℝ) / ((principalA d) 1 0 : ℝ) < x) (k : ℤ)
    (hpole : faddeevModularUHPPole (principalA d) (principalRoot d) k j.toNat =
      (j : ℂ) / (((principalA d) 1 0 : ℤ) : ℂ) -
        ((m : ℕ) : ℂ) * (principalRoot d : ℂ) ^ 3 /
          (((principalA d) 1 0 : ℤ) : ℂ)) :
    (faddeevModularUHPPole (principalA d) (principalRoot d) k j.toNat).re <
      x - ((m : ℕ) : ℝ) * principalRoot d ^ 3 / ((principalA d) 1 0 : ℝ) := by
  let ε := principalRoot d ^ 3
  let c : ℝ := ((principalA d) 1 0 : ℝ)
  have hpole' : faddeevModularUHPPole (principalA d) (principalRoot d) k j.toNat =
      (((j : ℝ) / c - ((m : ℕ) : ℝ) * ε / c : ℝ) : ℂ) := by
    simpa only [ε, c, Complex.ofReal_sub, Complex.ofReal_div,
      Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_intCast,
      Complex.ofReal_natCast, Int.cast_natCast] using hpole
  have hre := congrArg Complex.re hpole'
  simp only [Complex.ofReal_re] at hre
  dsimp [ε, c] at hre
  linarith
set_option maxHeartbeats 600000 in
private theorem principalFiveTerm_crossed_column_unique
    (d : ℕ) (hd : 3 < d) (m : FiveTermIndex (principalA d))
    (j : ℤ) (hj : 0 ≤ j) (k : ℤ) (kj : ℤ × ℕ)
    (hpole : faddeevModularUHPPole (principalA d) (principalRoot d) k j.toNat =
      (j : ℂ) / (((principalA d) 1 0 : ℤ) : ℂ) -
        ((m : ℕ) : ℂ) * (principalRoot d : ℂ) ^ 3 /
          (((principalA d) 1 0 : ℤ) : ℂ))
    (hpos : faddeevModularUHPPole (principalA d) (principalRoot d) kj.1 kj.2 +
        ((m : ℕ) : ℂ) * (principalRoot d : ℂ) ^ 3 /
          (((principalA d) 1 0 : ℤ) : ℂ) =
        (kj.2 : ℂ) / (((principalA d) 1 0 : ℤ) : ℂ))
    (hcol : kj.2 = j.toNat) : kj = (k, j.toNat) := by
  have hjcast : (j.toNat : ℂ) = (j : ℂ) := by
    exact_mod_cast Int.toNat_of_nonneg hj
  have heq : faddeevModularUHPPole (principalA d) (principalRoot d)
      kj.1 kj.2 =
        faddeevModularUHPPole (principalA d) (principalRoot d) k j.toNat := by
    rw [hcol, hjcast] at hpos
    rw [hcol]
    calc
      _ = (j : ℂ) / (((principalA d) 1 0 : ℤ) : ℂ) -
          ((m : ℕ) : ℂ) * (principalRoot d : ℂ) ^ 3 /
            (((principalA d) 1 0 : ℤ) : ℂ) := by
        linear_combination hpos
      _ = _ := hpole.symm
  exact (faddeevModularUHPPole_ofReal_injective (principalA d)
    (principalRoot d) (principalRoot_irrational d hd)
    (fltDenominator_principalA_principalRoot_ne_zero d hd)) heq
set_option maxHeartbeats 600000 in
private theorem principalFiveTerm_crossed_column_square
    (d : ℕ) (hd : 3 < d) (ℓ v₁ v₂ : ℤ) (w x : ℝ)
    (G : FiveTermIndex (principalA d) → Finset (ℤ × ℕ))
    (hv : 1 ≤ principalFiveTermLatticeIndex d v₁ v₂ ∧
      principalFiveTermLatticeIndex d v₁ v₂ ≤ principalFiveTermUpperIndexBound d)
    (m : FiveTermIndex (principalA d)) (j : ℤ) (hj : 0 ≤ j) :
    let ε := principalRoot d ^ 3
    let c : ℝ := ((principalA d) 1 0 : ℝ)
    let y' := principalFiveTermShiftedParameter d
      (principalFiveTermLatticeArgument d v₁ v₂)
    let x' : FiveTermIndex (principalA d) → ℝ :=
      fun m => x - ((m : ℕ) : ℝ) * ε / c
    x < ε / c →
    (∀ (m : FiveTermIndex (principalA d)) (kj : ℤ × ℕ),
      kj ∈ G m ↔ 0 ≤ faddeevModularUHPIndex (principalA d) ((m : ℕ) : ℤ) kj.1 kj.2 ∧
        (faddeevModularUHPPole (principalA d) (principalRoot d) kj.1 kj.2).re < x' m) →
    (j : ℝ) / c < x →
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      rectBoundaryIntegral
        (fun ζ => principalFiveTermKernel d ℓ
          (v₁ - (principalA d) 0 0) w y' ((m : ℕ) : ℤ)
          (ζ - ((m : ℕ) : ℂ) * (principalRoot d : ℂ) ^ 3 /
            ((principalA d) 1 0 : ℂ)))
        ((j : ℂ) / (c : ℂ) - (r + r * I))
        ((j : ℂ) / (c : ℂ) + (r + r * I)) =
      ∑ kj ∈ G m,
        if kj.2 = j.toNat then
          rectBoundaryIntegral (principalFiveTermKernel d ℓ
            (v₁ - (principalA d) 0 0) w y' ((m : ℕ) : ℤ))
            (faddeevModularUHPPole (principalA d) (principalRoot d) kj.1 kj.2 -
              (r + r * I))
            (faddeevModularUHPPole (principalA d) (principalRoot d) kj.1 kj.2 +
              (r + r * I))
        else 0 := by
  dsimp
  intro hxε hG hjx
  let ε := principalRoot d ^ 3
  let c : ℝ := ((principalA d) 1 0 : ℝ)
  let y' := principalFiveTermShiftedParameter d
    (principalFiveTermLatticeArgument d v₁ v₂)
  let x' : FiveTermIndex (principalA d) → ℝ :=
    fun m => x - ((m : ℕ) : ℝ) * ε / c
  let p : ℂ := (j : ℂ) / (c : ℂ)
  let v : ℂ := ((m : ℕ) : ℂ) * (principalRoot d : ℂ) ^ 3 /
    ((principalA d) 1 0 : ℂ)
  let z : ℂ := p - v
  let K : ℂ → ℂ := principalFiveTermKernel d ℓ
    (v₁ - (principalA d) 0 0) w y' ((m : ℕ) : ℤ)
  have hGposition (kj : ℤ × ℕ) (hkj : kj ∈ G m) :=
    (principalFiveTerm_crossed_Gposition d hd m kj x hxε ((hG m kj).mp hkj)).2
  have hMer : MeromorphicAt K z := by
    exact meromorphicAt_principalFiveTermKernel d hd _ _ _ _ _ _
  have hOrd : (-1 : WithTop ℤ) ≤ meromorphicOrderAt K z := by
    convert principalFiveTerm_crossed_kernel_order_ge_neg_one d hd
      ℓ v₁ v₂ ((m : ℕ) : ℤ) j w hv hj using 1
  have hTrans := eventually_rectBoundaryIntegral_square_translate K p v hMer hOrd
  by_cases hlat : IsPeriodLatticePoint (principalRoot d : ℂ) z
  · obtain ⟨k, hN, hpole⟩ := principalFiveTerm_crossed_rightPole_of_lattice
      d hd ((m : ℕ) : ℤ) j hj (by simpa only [z, p, v, c,
        Complex.ofReal_intCast, Int.cast_natCast] using hlat)
    have hmem : (k, j.toNat) ∈ G m := by
      apply (hG m (k, j.toNat)).2
      exact ⟨by simp only [hN, le_refl],
        principalFiveTerm_crossed_column_left d m j x hjx k hpole⟩
    have hUnique (kj : ℤ × ℕ) (hkj : kj ∈ G m)
        (hcol : kj.2 = j.toNat) : kj = (k, j.toNat) :=
      principalFiveTerm_crossed_column_unique d hd m j hj k kj hpole
        (hGposition kj hkj) hcol
    filter_upwards [hTrans] with r htrans
    change rectBoundaryIntegral (fun ζ => K (ζ - v))
      (p - (r + r * I)) (p + (r + r * I)) = _
    rw [htrans]
    have hsum := FiniteFiveTerm.unique_column_sum (G m) j k hmem hUnique
      (fun kj => rectBoundaryIntegral K
        (faddeevModularUHPPole (principalA d) (principalRoot d) kj.1 kj.2 - (r + r * I))
        (faddeevModularUHPPole (principalA d) (principalRoot d) kj.1 kj.2 + (r + r * I)))
    rw [hsum]
    simp only [hpole, p, v, c, Complex.ofReal_intCast, Int.cast_natCast]
  · have hOrd0 : 0 ≤ meromorphicOrderAt K z := by
      apply principalFiveTerm_crossed_kernel_order_nonneg
        d hd ℓ v₁ v₂ ((m : ℕ) : ℤ) j w hv hj
      simpa only [z, p, v, c, Complex.ofReal_intCast, Int.cast_natCast] using hlat
    have hNo (kj : ℤ × ℕ) (hkj : kj ∈ G m) : kj.2 ≠ j.toNat := by
      intro hcol
      have hp := hGposition kj hkj
      have hjcast : (j.toNat : ℂ) = (j : ℂ) := by
        exact_mod_cast Int.toNat_of_nonneg hj
      have hpole :
          faddeevModularUHPPole (principalA d) (principalRoot d) kj.1 kj.2 = z := by
        rw [hcol, hjcast] at hp
        unfold z p v
        simp only [c, Complex.ofReal_intCast]
        rw [hcol]
        linear_combination hp
      apply hlat
      rw [← hpole]
      exact isPeriodLatticePoint_faddeevModularUHPPole (principalA d)
        (principalRoot d) (fltDenominator_principalA_principalRoot_ne_zero d hd)
        kj.1 kj.2
    filter_upwards [hTrans, eventually_rectBoundaryIntegral_square_eq_zero K z hMer hOrd0]
      with r htrans hzero
    change rectBoundaryIntegral (fun ζ => K (ζ - v))
      (p - (r + r * I)) (p + (r + r * I)) = _
    rw [htrans, hzero]
    symm
    apply Finset.sum_eq_zero
    intro kj hkj
    simp [hNo kj hkj]
set_option maxHeartbeats 600000 in
private theorem principalFiveTerm_crossed_local_square
    (d : ℕ) (hd : 3 < d) (ℓ v₁ v₂ : ℤ) (w : ℝ) (j : ℤ)
    (hv : 1 ≤ principalFiveTermLatticeIndex d v₁ v₂ ∧
      principalFiveTermLatticeIndex d v₁ v₂ ≤ principalFiveTermUpperIndexBound d)
    (hj : 0 ≤ j) :
    let c : ℝ := ((principalA d) 1 0 : ℝ)
    let y := principalFiveTermLatticeArgument d v₁ v₂
    let y' := principalFiveTermShiftedParameter d y
    let P : ℂ := 1 - Complex.exp (2 * Real.pi * I * ((y : ℂ) + v₁ * (principalRoot d : ℂ)))
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      rectBoundaryIntegral (principalFiveTermDifferenceSum d ℓ v₁ w y)
        ((j : ℂ) / (c : ℂ) - (r + r * I))
        ((j : ℂ) / (c : ℂ) + (r + r * I)) =
        P * ∑ m : FiveTermIndex (principalA d),
          rectBoundaryIntegral
            (fun ζ => principalFiveTermKernel d ℓ
              (v₁ - (principalA d) 0 0) w y' ((m : ℕ) : ℤ)
              (ζ - ((m : ℕ) : ℂ) * (principalRoot d : ℂ) ^ 3 /
                ((principalA d) 1 0 : ℂ)))
            ((j : ℂ) / (c : ℂ) - (r + r * I))
            ((j : ℂ) / (c : ℂ) + (r + r * I)) := by
  dsimp
  let c : ℝ := ((principalA d) 1 0 : ℝ)
  let y := principalFiveTermLatticeArgument d v₁ v₂
  let y' := principalFiveTermShiftedParameter d y
  let P : ℂ := 1 - Complex.exp (2 * Real.pi * I * ((y : ℂ) + v₁ * (principalRoot d : ℂ)))
  let p : ℂ := (j : ℂ) / (c : ℂ)
  let f : FiveTermIndex (principalA d) → ℂ → ℂ := fun m ζ =>
    principalFiveTermKernel d ℓ (v₁ - (principalA d) 0 0) w y'
      ((m : ℕ) : ℤ)
      (ζ - ((m : ℕ) : ℂ) * (principalRoot d : ℂ) ^ 3 /
        ((principalA d) 1 0 : ℂ))
  have hMer (m : FiveTermIndex (principalA d)) : MeromorphicAt (f m) p := by
    change MeromorphicAt
      ((principalFiveTermKernel d ℓ
        (v₁ - (principalA d) 0 0) w y' ((m : ℕ) : ℤ)) ∘
          (fun ζ : ℂ => ζ - ((m : ℕ) : ℂ) * (principalRoot d : ℂ) ^ 3 /
            ((principalA d) 1 0 : ℂ))) p
    apply (meromorphicAt_comp_sub_const_iff_meromorphicAt).2
    exact meromorphicAt_principalFiveTermKernel d hd ℓ
      (v₁ - (principalA d) 0 0) ((m : ℕ) : ℤ) w y' _
  have hOrd (m : FiveTermIndex (principalA d)) :
      (-1 : WithTop ℤ) ≤ meromorphicOrderAt (f m) p := by
    rw [meromorphicOrderAt_fun_comp_sub_const_eq_meromorphicOrderAt]
    convert principalFiveTerm_crossed_kernel_order_ge_neg_one d hd
      ℓ v₁ v₂ ((m : ℕ) : ℤ) j w ⟨hv.1, hv.2⟩ hj using 1
  have hEq : principalFiveTermDifferenceSum d ℓ v₁ w y =ᶠ[𝓝[≠] p]
      (fun ζ => P * ∑ m, f m ζ) := by
    simpa only [P, f, p] using
      principalFiveTerm_crossed_differenceSum_germ d hd ℓ v₁ w y p
  simpa only [p, f, c, y, y', P, Complex.ofReal_intCast] using
    eventually_rectBoundaryIntegral_square_mul_sum
      (principalFiveTermDifferenceSum d ℓ v₁ w y) f P p hEq hMer hOrd
set_option maxHeartbeats 600000 in
private theorem principalFiveTerm_crossed_squares_eq
    (d : ℕ) (hd : 3 < d) (ℓ v₁ v₂ : ℤ) (w x : ℝ)
    (F : Finset ℤ) (G : FiveTermIndex (principalA d) → Finset (ℤ × ℕ))
    (hv : 1 ≤ principalFiveTermLatticeIndex d v₁ v₂ ∧
      principalFiveTermLatticeIndex d v₁ v₂ ≤ principalFiveTermUpperIndexBound d) :
    let ε := principalRoot d ^ 3
    let c : ℝ := ((principalA d) 1 0 : ℝ)
    let y := principalFiveTermLatticeArgument d v₁ v₂
    let y' := principalFiveTermShiftedParameter d y
    let x' : FiveTermIndex (principalA d) → ℝ :=
      fun m => x - ((m : ℕ) : ℝ) * ε / c
    let P : ℂ := 1 - Complex.exp (2 * Real.pi * I * ((y : ℂ) + v₁ * (principalRoot d : ℂ)));
    -((v₁ : ℝ) * ε / c + y) < x →
    x < ε / c →
    (∀ j : ℤ, j ∈ F ↔ 0 ≤ j ∧ (j : ℝ) / c < -((v₁ : ℝ) * ε / c + y)) →
    (∀ j : ℤ, 0 ≤ j →
      ((j : ℝ) / c < x ↔ (j : ℝ) / c < -((v₁ : ℝ) * ε / c + y))) →
    (∀ (m : FiveTermIndex (principalA d)) (kj : ℤ × ℕ),
      kj ∈ G m ↔ 0 ≤ faddeevModularUHPIndex (principalA d) ((m : ℕ) : ℤ) kj.1 kj.2 ∧
        (faddeevModularUHPPole (principalA d) (principalRoot d) kj.1 kj.2).re < x' m) →
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      (∑ j ∈ F, rectBoundaryIntegral
        (principalFiveTermDifferenceSum d ℓ v₁ w y)
          ((j : ℂ) / (c : ℂ) - (r + r * I))
          ((j : ℂ) / (c : ℂ) + (r + r * I))) =
        P * (∑ m : FiveTermIndex (principalA d), ∑ kj ∈ G m,
          rectBoundaryIntegral (principalFiveTermKernel d ℓ
            (v₁ - (principalA d) 0 0) w y' ((m : ℕ) : ℤ))
            (faddeevModularUHPPole (principalA d) (principalRoot d) kj.1 kj.2 -
              (r + r * I))
            (faddeevModularUHPPole (principalA d) (principalRoot d) kj.1 kj.2 +
              (r + r * I))) := by
  dsimp
  intro hxβ hxε hF hxF hG
  let ε := principalRoot d ^ 3
  let c : ℝ := ((principalA d) 1 0 : ℝ)
  let y := principalFiveTermLatticeArgument d v₁ v₂
  let y' := principalFiveTermShiftedParameter d y
  let x' : FiveTermIndex (principalA d) → ℝ :=
    fun m => x - ((m : ℕ) : ℝ) * ε / c
  let P : ℂ := 1 - Complex.exp (2 * Real.pi * I * ((y : ℂ) + v₁ * (principalRoot d : ℂ)))
  have hLocal (j : ℤ) (hjF : j ∈ F) :=
    principalFiveTerm_crossed_local_square d hd ℓ v₁ v₂ w j hv ((hF j).mp hjF).1
  have hLocalAll := (F.eventually_all).2 (fun j hj => hLocal j hj)
  have hColumn (m : FiveTermIndex (principalA d)) (j : ℤ) (hjF : j ∈ F) :=
    principalFiveTerm_crossed_column_square d hd ℓ v₁ v₂ w x G hv m j
      ((hF j).mp hjF).1 hxε hG (lt_trans ((hF j).mp hjF).2 hxβ)
  let A (r : ℝ) (j : ℤ) (m : FiveTermIndex (principalA d)) : ℂ :=
    rectBoundaryIntegral
      (fun ζ => principalFiveTermKernel d ℓ
        (v₁ - (principalA d) 0 0) w y' ((m : ℕ) : ℤ)
        (ζ - ((m : ℕ) : ℂ) * (principalRoot d : ℂ) ^ 3 /
          ((principalA d) 1 0 : ℂ)))
      ((j : ℂ) / (c : ℂ) - (r + r * I))
      ((j : ℂ) / (c : ℂ) + (r + r * I))
  let B (r : ℝ) (m : FiveTermIndex (principalA d)) (kj : ℤ × ℕ) : ℂ :=
    rectBoundaryIntegral (principalFiveTermKernel d ℓ
      (v₁ - (principalA d) 0 0) w y' ((m : ℕ) : ℤ))
      (faddeevModularUHPPole (principalA d) (principalRoot d) kj.1 kj.2 -
        (r + r * I))
      (faddeevModularUHPPole (principalA d) (principalRoot d) kj.1 kj.2 +
        (r + r * I))
  have hColumnAll := (F.eventually_all).2 (fun j hj =>
    Filter.eventually_all.mpr (fun m => hColumn m j hj))
  filter_upwards [hLocalAll, hColumnAll] with r hlocal hcolumn
  have hReorder : ∑ j ∈ F, ∑ m : FiveTermIndex (principalA d), A r j m =
      ∑ m : FiveTermIndex (principalA d), ∑ kj ∈ G m, B r m kj := by
    classical
    have hFnonneg : ∀ j ∈ F, 0 ≤ j := fun j hj => ((hF j).mp hj).1
    have hFpole : ∀ (m : FiveTermIndex (principalA d)) (kj : ℤ × ℕ),
        kj ∈ G m → (kj.2 : ℤ) ∈ F :=
      fun m kj hkj => (principalFiveTerm_crossed_Gposition_mem_F d hd x F hxε
        (fun j hj hjx => (hF j).2 ⟨hj, (hxF j hj).mp hjx⟩)
        m kj ((hG m kj).mp hkj))
    calc
      _ = ∑ j ∈ F, ∑ m : FiveTermIndex (principalA d), ∑ kj ∈ G m,
            if kj.2 = j.toNat then B r m kj else 0 := by
        apply Finset.sum_congr rfl
        intro j hj
        apply Finset.sum_congr rfl
        intro m _
        simpa only [A, B] using hcolumn j hj m
      _ = _ := FiniteFiveTerm.column_sum F G (B r) hFnonneg hFpole
  calc
    _ = ∑ j ∈ F, P * ∑ m : FiveTermIndex (principalA d), A r j m := by
      apply Finset.sum_congr rfl
      intro j hj
      exact hlocal j hj
    _ = P * ∑ j ∈ F, ∑ m : FiveTermIndex (principalA d), A r j m := by
      rw [Finset.mul_sum]
    _ = P * ∑ m : FiveTermIndex (principalA d), ∑ kj ∈ G m, B r m kj := by
      rw [hReorder]
    _ = _ := rfl
set_option maxHeartbeats 600000 in
theorem integral_principalFiveTermDifferenceSum_of_crossed
    (d : ℕ) (hd : 3 < d) (u₁ u₂ v₁ v₂ : ℤ)
    (hu : 0 ≤ principalFiveTermLatticeIndex d u₁ u₂ ∧
      principalFiveTermLatticeIndex d u₁ u₂ < principalFiveTermUpperIndexBound d)
    (hv : 1 ≤ principalFiveTermLatticeIndex d v₁ v₂ ∧
      principalFiveTermLatticeIndex d v₁ v₂ ≤ principalFiveTermUpperIndexBound d)
    (hv0 : principalFiveTermCharacteristicResidue d v₁ v₂ ≠ 0)
    (huZero : principalFiveTermCharacteristicResidue d u₁ u₂ = 0 → u₁ = 0 ∧ u₂ = 0)
    (huvZero : principalFiveTermCharacteristicResidue d (u₁ + v₁) (u₂ + v₂) = 0 →
      u₁ + v₁ = (principalA d) 0 0 - 1 ∧ u₂ + v₂ = (principalA d) 0 1) :
    let ε := principalRoot d ^ 3
    let c : ℝ := ((principalA d) 1 0 : ℝ)
    let w := principalFiveTermLatticeArgument d u₁ u₂
    let y := principalFiveTermLatticeArgument d v₁ v₂
    let β := -((v₁ : ℝ) * ε / c + y)
    let J := principalFiveTermDifferenceSum d (u₁ + 1) v₁ w y
    ∀ (x : ℝ) (F : Finset ℤ),
      β < x → x < ε / c →
      (∀ j : ℤ, j ∈ F ↔ 0 ≤ j ∧ (j : ℝ) / c < β) →
      (∀ j : ℤ, 0 ≤ j → ((j : ℝ) / c < x ↔ (j : ℝ) / c < β)) →
      (∀ m : FiveTermIndex (principalA d),
        IsPrincipalFiveTermResidueCrossing d ((m : ℕ) : ℤ) y
          (x - ((m : ℕ) : ℝ) * ε / c)) →
      ∀ᶠ r : ℝ in 𝓝[>] 0,
        IsRegularPeriodLatticeCrossing (principalRoot d) (principalFiveTermShiftedParameter d y) r →
        IsRegularPeriodLatticeCrossing (principalRoot d) (principalFiveTermShiftedParameter d y)
          (-r) →
        (∫ t : ℝ, J ((x : ℂ) + t * I) * I) -
          (∑ j ∈ F, rectBoundaryIntegral J
            ((j : ℂ) / (c : ℂ) - (r + r * I))
            ((j : ℂ) / (c : ℂ) + (r + r * I))) =
        (Real.sqrt ε : ℂ) *
          principalDilogE d (principalFiveTermCharacteristicResidue d (u₁ + v₁) (u₂ + v₂)) /
            (principalDilogEMinus d (principalFiveTermCharacteristicResidue d u₁ u₂) *
              principalDilogEMinus d (principalFiveTermCharacteristicResidue d v₁ v₂)) := by
  dsimp
  intro x F hxβ hxε hF hxF hreg
  let ε := principalRoot d ^ 3
  let c : ℝ := ((principalA d) 1 0 : ℝ)
  let w := principalFiveTermLatticeArgument d u₁ u₂
  let y := principalFiveTermLatticeArgument d v₁ v₂
  let y' := principalFiveTermShiftedParameter d y
  let x' : FiveTermIndex (principalA d) → ℝ :=
    fun m => x - ((m : ℕ) : ℝ) * ε / c
  let P : ℂ := 1 - Complex.exp (2 * Real.pi * I * ((y : ℂ) + v₁ * (principalRoot d : ℂ)))
  let Q : ℂ := (Real.sqrt ε : ℂ) *
    principalDilogE d (principalFiveTermCharacteristicResidue d (u₁ + v₁) (u₂ + v₂)) /
      (principalDilogEMinus d (principalFiveTermCharacteristicResidue d u₁ u₂) *
        principalDilogEMinus d (principalFiveTermCharacteristicResidue d v₁ v₂))
  have hP : P ≠ 0 := principalFiveTerm_shifted_factor_ne_zero d hd v₁ v₂ hv0
  obtain ⟨hupper, hlower⟩ := principalFiveTerm_crossed_rates d hd u₁ u₂ v₁ v₂
    hu.2 hu.1 hv.1
  have hlower' := principalFiveTermLowerRate_shifted_neg d hd (u₁ + 1) v₁ w y hlower
  have hreg' (m : FiveTermIndex (principalA d)) :
      IsRegularPeriodLatticeCrossing (principalRoot d) y' (x' m) :=
    principalFiveTerm_crossed_shiftedRegular d hd y (x' m) (hreg m).lattice
  have hleft (m : FiveTermIndex (principalA d)) :
      (-((((m : ℕ) : ℤ) + (v₁ - (principalA d) 0 0) : ℤ) : ℝ) * ε - 1) / c - y' <
        x' m :=
    principalFiveTerm_crossed_leftBound d hd v₁ ((m : ℕ) : ℤ) y x hxβ
  have hInt (m : FiveTermIndex (principalA d)) :
      Integrable (fun t : ℝ =>
        principalFiveTermKernel d (u₁ + 1) (v₁ - (principalA d) 0 0) w y'
          ((m : ℕ) : ℤ) ((x' m : ℂ) + t * I)) :=
    integrable_principalFiveTermKernel d hd (u₁ + 1)
      (v₁ - (principalA d) 0 0) ((m : ℕ) : ℤ) w y' (x' m)
      (hreg' m).base (hreg' m).shifted hupper hlower'
  have he : 0 < (fltDenominator (principalA d : (Matrix (Fin 2) (Fin 2) ℤ)) (principalRoot d : ℂ)).re := by
    simpa only [fltDenominator_principalA_principalRoot_complex d hd,
      ← Complex.ofReal_pow, Complex.ofReal_re] using pow_pos (principalRoot_pos d hd) 3
  choose G hG using (fun m : FiveTermIndex (principalA d) =>
    exists_finset_fiveTermPoles_re_lt (principalA d)
      (principalA_lowerLeft_pos d hd) ((m : ℕ) : ℤ) (principalRoot d : ℂ)
      he (x' m))
  have hcross := principalFiveTermIntegralSum_eq_of_tendsto
    d hd (u₁ + 1) (v₁ - (principalA d) 0 0) w y'
    (not_isPeriodLatticePoint_shiftedParameter d hd v₁ v₂ hv0) (Q / P)
    (tendsto_closedFormUHPContinued_principalA_shifted
      d hd u₁ u₂ v₁ v₂ hv0 huZero huvZero)
    x' hleft hreg' hupper hlower' G hG
  have hIntegral :
      (∫ t : ℝ, principalFiveTermDifferenceSum d (u₁ + 1) v₁ w y
        ((x : ℂ) + t * I) * I) =
        P * principalFiveTermIntegralSum d (u₁ + 1)
          (v₁ - (principalA d) 0 0) w y' x' := by
    simpa only [P, x', ε, c, y', y, w] using
      integral_principalFiveTermDifferenceSum_eq d hd (u₁ + 1) v₁ w y x hInt
  have hSquares := principalFiveTerm_crossed_squares_eq d hd (u₁ + 1) v₁ v₂
    w x F G hv hxβ hxε hF hxF hG
  filter_upwards [hcross, hSquares] with r hcrossR hSquaresR hrpos hrneg
  have hsum := hcrossR hrpos hrneg
  have hSquaresR' :
      (∑ j ∈ F, rectBoundaryIntegral
        (principalFiveTermDifferenceSum d (u₁ + 1) v₁ w y)
          ((j : ℂ) / (((principalA d) 1 0 : ℤ) : ℂ) - (r + r * I))
          ((j : ℂ) / (((principalA d) 1 0 : ℤ) : ℂ) + (r + r * I))) =
        P * (∑ m : FiveTermIndex (principalA d), ∑ kj ∈ G m,
          rectBoundaryIntegral (principalFiveTermKernel d (u₁ + 1)
            (v₁ - (principalA d) 0 0) w y' ((m : ℕ) : ℤ))
            (faddeevModularUHPPole (principalA d) (principalRoot d) kj.1 kj.2 -
              (r + r * I))
            (faddeevModularUHPPole (principalA d) (principalRoot d) kj.1 kj.2 +
              (r + r * I))) := by
    simpa only [c, Complex.ofReal_intCast] using hSquaresR
  simp only [w, y] at hSquaresR'
  rw [hIntegral, hsum, mul_add, hSquaresR']
  change P * (Q / P) + _ - _ = Q
  field_simp [hP]
  ring
end SIC
end
end

section
noncomputable section
open Complex MeasureTheory
namespace SIC
private def principalFiveTermBadPoint (d : ℕ) (y y' : ℝ)
    (q : FiveTermIndex (principalA d) × (Fin 4 × (ℤ × ℤ))) : ℝ :=
  let s := ((q.1 : ℕ) : ℝ) * principalRoot d ^ 3 / ((principalA d) 1 0 : ℝ)
  let z := (q.2.2.1 : ℝ) + (q.2.2.2 : ℝ) * principalRoot d
  if q.2.1 = 0 then s + z else
    if q.2.1 = 1 then s + z - y else
      if q.2.1 = 2 then s + z - y' else
        s + principalFiveTermLatticeArgument d ((q.1 : ℕ) : ℤ) q.2.2.1
private def principalFiveTermCrossingAvoids (d : ℕ) (y y' x : ℝ) : Prop :=
  ∀ m : FiveTermIndex (principalA d),
    (∀ n k : ℤ, x - ((m : ℕ) : ℝ) * principalRoot d ^ 3 /
      ((principalA d) 1 0 : ℝ) ≠ (n : ℝ) + (k : ℝ) * principalRoot d) ∧
    (∀ n k : ℤ, x - ((m : ℕ) : ℝ) * principalRoot d ^ 3 /
      ((principalA d) 1 0 : ℝ) + y ≠ (n : ℝ) + (k : ℝ) * principalRoot d) ∧
    (∀ n k : ℤ, x - ((m : ℕ) : ℝ) * principalRoot d ^ 3 /
      ((principalA d) 1 0 : ℝ) + y' ≠ (n : ℝ) + (k : ℝ) * principalRoot d) ∧
    (∀ k : ℤ, x - ((m : ℕ) : ℝ) * principalRoot d ^ 3 /
      ((principalA d) 1 0 : ℝ) ≠
        principalFiveTermLatticeArgument d ((m : ℕ) : ℤ) k)
set_option maxHeartbeats 600000 in
private theorem principalFiveTermCrossingAvoids_of_not_mem (d : ℕ) (y y' x : ℝ)
    (hx : x ∉ Set.range (principalFiveTermBadPoint d y y')) :
    principalFiveTermCrossingAvoids d y y' x := by
  intro m
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n k h
    apply hx
    refine ⟨(m, (0, (n, k))), ?_⟩
    dsimp [principalFiveTermBadPoint]
    linarith
  · intro n k h
    apply hx
    refine ⟨(m, (1, (n, k))), ?_⟩
    dsimp [principalFiveTermBadPoint]
    linarith
  · intro n k h
    apply hx
    refine ⟨(m, (2, (n, k))), ?_⟩
    dsimp [principalFiveTermBadPoint]
    linarith
  · intro k h
    apply hx
    refine ⟨(m, (3, (k, 0))), ?_⟩
    dsimp [principalFiveTermBadPoint]
    linarith
set_option maxHeartbeats 600000 in
private theorem exists_principalFiveTerm_avoiding_between (d : ℕ) (y y' a b : ℝ)
    (hab : a < b) :
    ∃ x : ℝ, a < x ∧ x < b ∧
      principalFiveTermCrossingAvoids d y y' x ∧
        principalFiveTermCrossingAvoids d y y'
          (x + (principalRoot d ^ 3 - 1) / ((principalA d) 1 0 : ℝ)) := by
  have hne : (Set.Ioo a b).Nonempty := ⟨(a + b) / 2, by constructor <;> linarith⟩
  let bad := Set.range (principalFiveTermBadPoint d y y')
  let bad' := Set.range (fun q => principalFiveTermBadPoint d y y' q -
    (principalRoot d ^ 3 - 1) / ((principalA d) 1 0 : ℝ))
  have hcount : (bad ∪ bad').Countable :=
    (Set.countable_range _).union (Set.countable_range _)
  obtain ⟨x, hxBad, hxI⟩ := (hcount.dense_compl ℝ).exists_mem_open isOpen_Ioo hne
  have hxBad₁ : x ∉ bad := fun h => hxBad (Set.mem_union_left _ h)
  have hxBad₂ : x + (principalRoot d ^ 3 - 1) / ((principalA d) 1 0 : ℝ) ∉ bad := by
    intro ⟨q, hq⟩
    apply hxBad (Set.mem_union_right _ _)
    refine ⟨q, ?_⟩
    dsimp [bad']
    linarith
  exact ⟨x, hxI.1, hxI.2,
    principalFiveTermCrossingAvoids_of_not_mem d y y' x hxBad₁,
    principalFiveTermCrossingAvoids_of_not_mem d y y' _ hxBad₂⟩
set_option maxHeartbeats 600000 in
private theorem principalFiveTermCrossingAvoids_regular (d : ℕ) (y y' x : ℝ)
    (havoid : principalFiveTermCrossingAvoids d y y' x) :
    (∀ m : FiveTermIndex (principalA d),
      IsPrincipalFiveTermResidueCrossing d ((m : ℕ) : ℤ) y
        (x - ((m : ℕ) : ℝ) * principalRoot d ^ 3 / ((principalA d) 1 0 : ℝ))) ∧
    (∀ m : FiveTermIndex (principalA d),
      IsRegularPeriodLatticeCrossing (principalRoot d) y'
        (x - ((m : ℕ) : ℝ) * principalRoot d ^ 3 / ((principalA d) 1 0 : ℝ))) := by
  constructor
  · intro m
    obtain ⟨hbase, hshift, _, hpole⟩ := havoid m
    refine ⟨⟨?_, ?_⟩, hpole⟩
    · rintro ⟨n, k, h⟩
      apply hbase n k
      apply Complex.ofReal_injective
      simpa only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_intCast] using h
    · rintro ⟨n, k, h⟩
      apply hshift n k
      apply Complex.ofReal_injective
      simpa only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_intCast] using h
  · intro m
    obtain ⟨hbase, _, hshift, _⟩ := havoid m
    refine ⟨?_, ?_⟩
    · rintro ⟨n, k, h⟩
      apply hbase n k
      apply Complex.ofReal_injective
      simpa only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_intCast] using h
    · rintro ⟨n, k, h⟩
      apply hshift n k
      apply Complex.ofReal_injective
      simpa only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_intCast] using h
set_option maxHeartbeats 600000 in
private theorem principalFiveTerm_source_rates (d : ℕ) (hd : 3 < d)
    (u₁ u₂ v₁ v₂ : ℤ)
    (hu : principalFiveTermLatticeIndex d u₁ u₂ < principalFiveTermUpperIndexBound d)
    (huv : 0 < principalFiveTermLatticeIndex d u₁ u₂ + principalFiveTermLatticeIndex d v₁ v₂) :
    (principalRoot d ^ 3)⁻¹ <
        principalFiveTermUpperRate d (u₁ + 1) (principalFiveTermLatticeArgument d u₁ u₂) ∧
      0 < principalFiveTermUpperRate d (u₁ + 1)
        (principalFiveTermLatticeArgument d u₁ u₂) ∧
      principalFiveTermLowerRate d (u₁ + 1) v₁
        (principalFiveTermLatticeArgument d u₁ u₂)
        (principalFiveTermLatticeArgument d v₁ v₂) < 0 := by
  have hstrong : (principalRoot d ^ 3)⁻¹ <
      principalFiveTermUpperRate d (u₁ + 1) (principalFiveTermLatticeArgument d u₁ u₂) := by
    rw [principalFiveTermUpperRate_latticeArgument d hd]
    have h := (principalFiveTermLatticeRate_lt_one_sub_inv_iff d hd u₁ u₂).mpr hu
    linarith
  refine ⟨hstrong, ?_, ?_⟩
  · have hε : 0 < (principalRoot d ^ 3)⁻¹ := by
      apply inv_pos.mpr
      exact pow_pos (lt_trans zero_lt_one (one_lt_principalRoot d hd)) _
    exact lt_trans hε hstrong
  · rw [principalFiveTermLowerRate_latticeArgument d hd]
    have h := (principalFiveTermLatticeRates_add_pos_iff d hd u₁ u₂ v₁ v₂).mpr huv
    linarith
set_option maxHeartbeats 600000 in
private theorem principalFiveTermResidue_prefactor_eq (d : ℕ) (hd : 3 < d) :
    -(2 * Real.pi * I) *
        ((principalRoot d : ℂ) ^ 3 /
          (2 * Real.pi * I * (1 - (principalRoot d : ℂ) ^ 3))) =
      (Real.sqrt (principalRoot d ^ 3) : ℂ) /
        (Real.sqrt (principalDilogOrder d) : ℂ) := by
  let ε : ℝ := principalRoot d ^ 3
  let s : ℝ := Real.sqrt ε
  let n : ℝ := Real.sqrt (principalDilogOrder d)
  have hε : 1 < ε := one_lt_principalRoot_pow_three d hd
  have hn0 : n ≠ 0 := (Real.sqrt_ne_zero').mpr (by exact_mod_cast principalDilogOrder_pos d hd)
  have hsq : s ^ 2 = ε := Real.sq_sqrt (by linarith)
  have hrel : ε - 1 = n * s := principalRoot_pow_three_sub_one_eq_sqrt_mul d hd
  have hA : (2 * (Real.pi : ℂ) * I) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) I_ne_zero
  have hε0 : ((ε : ℂ) - 1) ≠ 0 := by exact_mod_cast (ne_of_gt (by linarith : 0 < ε - 1))
  have hOne : 1 - (ε : ℂ) ≠ 0 :=
    sub_ne_zero.mpr (sub_ne_zero.mp hε0).symm
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn0
  suffices h : -(2 * Real.pi * I) * ((ε : ℂ) / (2 * Real.pi * I * (1 - (ε : ℂ)))) =
      (s : ℂ) / (n : ℂ) by
    simpa only [ε, s, n, Complex.ofReal_pow] using h
  calc
    _ = (ε : ℂ) / ((ε : ℂ) - 1) := by field_simp [hA, hOne, hε0]; ring
    _ = (s : ℂ) / (n : ℂ) := by
      apply (div_eq_div_iff hε0 hnC).mpr
      have hsqC : (s : ℂ) ^ 2 = (ε : ℂ) := by exact_mod_cast hsq
      have hrelC : (ε : ℂ) - 1 = (n : ℂ) * s := by exact_mod_cast hrel
      calc
        (ε : ℂ) * n = (s : ℂ) ^ 2 * n := by rw [hsqC]
        _ = (s : ℂ) * ((ε : ℂ) - 1) := by rw [hrelC]; ring
set_option maxHeartbeats 600000 in
private theorem principalFiveTerm_line_shift (d : ℕ) (x t : ℝ) :
    ((x : ℂ) + t * I) +
        ((principalRoot d : ℂ) ^ 3 - 1) / ((principalA d) 1 0 : ℂ) =
      ((x + (principalRoot d ^ 3 - 1) / ((principalA d) 1 0 : ℝ) : ℝ) : ℂ) + t * I := by
  push_cast
  ring
set_option maxHeartbeats 600000 in
private theorem principalFiveTerm_integral_telescope (d : ℕ) (hd : 3 < d)
    (ℓ p : ℤ) (w y x : ℝ)
    (hreg : ∀ m : FiveTermIndex (principalA d),
      IsPrincipalFiveTermResidueCrossing d ((m : ℕ) : ℤ) y
        (x - ((m : ℕ) : ℝ) * principalRoot d ^ 3 / ((principalA d) 1 0 : ℝ)))
    (hregRight : ∀ m : FiveTermIndex (principalA d),
      IsPrincipalFiveTermResidueCrossing d ((m : ℕ) : ℤ) y
        (x + (principalRoot d ^ 3 - 1) / ((principalA d) 1 0 : ℝ) -
          ((m : ℕ) : ℝ) * principalRoot d ^ 3 / ((principalA d) 1 0 : ℝ)))
    (hupper : (principalRoot d ^ 3)⁻¹ < principalFiveTermUpperRate d ℓ w)
    (hlower : principalFiveTermLowerRate d ℓ p w y < 0)
    (hw : Complex.exp (2 * Real.pi * I * ((w : ℂ) / (principalRoot d : ℂ) ^ 3)) =
      Complex.exp (2 * Real.pi * I * ((w : ℂ) + ((ℓ : ℂ) - 1) * (principalRoot d : ℂ))))
    (hy : Complex.exp (2 * Real.pi * I * ((y : ℂ) / (principalRoot d : ℂ) ^ 3)) =
      Complex.exp (2 * Real.pi * I * ((y : ℂ) + (p : ℂ) * (principalRoot d : ℂ)))) :
    (∫ t : ℝ, principalFiveTermDifferenceSum d ℓ p w y ((x : ℂ) + t * I) * I) =
      (∫ t : ℝ, principalFiveTermResidueSum d ℓ p w y ((x : ℂ) + t * I) * I) -
        (∫ t : ℝ, principalFiveTermResidueSum d ℓ p w y
          (((x + (principalRoot d ^ 3 - 1) / ((principalA d) 1 0 : ℝ) : ℝ) : ℂ) + t * I) * I) := by
  let L := principalFiveTermResidueSum d ℓ p w y
  have hleft := integrable_principalFiveTermResidueSum d hd ℓ p w y x hreg hupper hlower
  have hright := integrable_principalFiveTermResidueSum d hd ℓ p w y
    (x + (principalRoot d ^ 3 - 1) / ((principalA d) 1 0 : ℝ)) hregRight hupper hlower
  have hrightShift : Integrable (fun t : ℝ => L (((x : ℂ) + t * I) +
      ((principalRoot d : ℂ) ^ 3 - 1) / ((principalA d) 1 0 : ℂ))) volume := by
    convert hright using 1
    funext t
    exact congrArg L (principalFiveTerm_line_shift d x t)
  have hae := ae_principalFiveTermResidueSum_sub_shift_eq d hd ℓ p w y hw hy x
  calc
    _ = ∫ t : ℝ, (L ((x : ℂ) + t * I) -
        L (((x : ℂ) + t * I) +
          ((principalRoot d : ℂ) ^ 3 - 1) / ((principalA d) 1 0 : ℂ))) * I := by
      apply integral_congr_ae
      filter_upwards [hae] with t ht
      rw [ht]
    _ = _ := by
      simp_rw [sub_mul]
      rw [integral_sub (hleft.mul_const I) (hrightShift.mul_const I)]
      have heq : (∫ t : ℝ, L (((x : ℂ) + t * I) +
          ((principalRoot d : ℂ) ^ 3 - 1) / ((principalA d) 1 0 : ℂ)) * I) =
          (∫ t : ℝ, L
            (((x + (principalRoot d ^ 3 - 1) / ((principalA d) 1 0 : ℝ) : ℝ) : ℂ) +
              t * I) * I) := by
        apply integral_congr_ae
        filter_upwards [] with t
        rw [principalFiveTerm_line_shift d x t]
      exact congrArg₂ (· - ·) rfl heq
set_option maxHeartbeats 600000 in
private theorem principalFiveTerm_exponential_parameters (d : ℕ) (hd : 3 < d)
    (u₁ u₂ v₁ v₂ : ℤ) :
    Complex.exp (2 * Real.pi * I *
        ((principalFiveTermLatticeArgument d u₁ u₂ : ℂ) / (principalRoot d : ℂ) ^ 3)) =
        Complex.exp (2 * Real.pi * I *
          ((principalFiveTermLatticeArgument d u₁ u₂ : ℂ) +
            (((u₁ + 1 : ℤ) : ℂ) - 1) * (principalRoot d : ℂ))) ∧
      Complex.exp (2 * Real.pi * I *
        ((principalFiveTermLatticeArgument d v₁ v₂ : ℂ) / (principalRoot d : ℂ) ^ 3)) =
        Complex.exp (2 * Real.pi * I *
          ((principalFiveTermLatticeArgument d v₁ v₂ : ℂ) +
            (v₁ : ℂ) * (principalRoot d : ℂ))) := by
  constructor
  · convert (principalFiveTermLatticeArgument_exp_lower d hd u₁ u₂).symm using 1
    push_cast
    ring_nf
  · convert (principalFiveTermLatticeArgument_exp_lower d hd v₁ v₂).symm using 1
    ring_nf
set_option maxHeartbeats 600000 in
private theorem principalFiveTerm_normalize (d : ℕ) (hd : 3 < d) (A B S : ℂ)
    (h : (Real.sqrt (principalRoot d ^ 3) : ℂ) * A / B =
      ((Real.sqrt (principalRoot d ^ 3) : ℂ) /
        (Real.sqrt (principalDilogOrder d) : ℂ)) * S) :
    (1 / (Real.sqrt (principalDilogOrder d) : ℂ)) * S = A / B := by
  have hs0 : (Real.sqrt (principalRoot d ^ 3) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_ne_zero'.mpr (pow_pos (principalRoot_pos d hd) 3))
  have hcancel : (Real.sqrt (principalRoot d ^ 3) : ℂ) * (A / B) =
      (Real.sqrt (principalRoot d ^ 3) : ℂ) *
        ((1 / (Real.sqrt (principalDilogOrder d) : ℂ)) * S) := by
    calc
      _ = (Real.sqrt (principalRoot d ^ 3) : ℂ) * A / B := by ring
      _ = ((Real.sqrt (principalRoot d ^ 3) : ℂ) /
        (Real.sqrt (principalDilogOrder d) : ℂ)) * S := h
      _ = _ := by ring
  exact (mul_left_cancel₀ hs0 hcancel).symm
set_option maxHeartbeats 600000 in
private theorem principalFiveTerm_crossed_beta_eq (d : ℕ) (hd : 3 < d) (v₁ v₂ : ℤ) :
    -((v₁ : ℝ) * principalRoot d ^ 3 / ((principalA d) 1 0 : ℝ) +
        principalFiveTermLatticeArgument d v₁ v₂) =
      (principalRoot d ^ 3 - 1) * (principalFiveTermLatticeIndex d v₁ v₂ : ℝ) /
        (((principalA d) 1 0 : ℝ) * (principalFiveTermUpperIndexBound d : ℝ)) := by
  linear_combination -(principalFiveTermLatticeArgument_add_mul_eq d hd v₁ v₂)
set_option maxHeartbeats 600000 in
private theorem principalFiveTerm_crossed_beta_ne_grid (d : ℕ) (hd : 3 < d)
    (v₁ v₂ : ℤ) (hv : 1 ≤ principalFiveTermLatticeIndex d v₁ v₂) (j : ℤ) :
    -((v₁ : ℝ) * principalRoot d ^ 3 / ((principalA d) 1 0 : ℝ) +
        principalFiveTermLatticeArgument d v₁ v₂) ≠
      (j : ℝ) / ((principalA d) 1 0 : ℝ) := by
  let ε : ℝ := principalRoot d ^ 3
  let c : ℝ := ((principalA d) 1 0 : ℝ)
  let H : ℝ := (principalFiveTermUpperIndexBound d : ℝ)
  let S : ℤ := principalFiveTermLatticeIndex d v₁ v₂
  have hc : c ≠ 0 := by
    dsimp [c]
    exact_mod_cast (principalA_lowerLeft_pos d hd).ne'
  have hH : H ≠ 0 := by
    dsimp [H]
    exact_mod_cast (principalFiveTermUpperIndexBound_pos d hd).ne'
  have hirrε : Irrational (ε - 1) := principalRoot_pow_three_sub_one_irrational d hd
  have hirrS : Irrational ((ε - 1) * (S : ℝ)) :=
    hirrε.mul_intCast (by omega : S ≠ 0)
  intro hj
  rw [principalFiveTerm_crossed_beta_eq d hd] at hj
  have hmul := (div_eq_div_iff (mul_ne_zero hc hH) hc).1 hj
  have hmul' : c * ((ε - 1) * (S : ℝ)) = c * ((j : ℝ) * H) := by
    nlinarith [hmul]
  have hEq : (ε - 1) * (S : ℝ) = ((j * principalFiveTermUpperIndexBound d : ℤ) : ℝ) := by
    have hcancel := mul_left_cancel₀ hc hmul'
    simpa only [H, Int.cast_mul] using hcancel
  exact hirrS.ne_int _ hEq
set_option maxHeartbeats 600000 in
private theorem principalFiveTerm_crossed_beta_data (d : ℕ) (hd : 3 < d)
    (v₁ v₂ : ℤ)
    (hv : 1 ≤ principalFiveTermLatticeIndex d v₁ v₂ ∧
      principalFiveTermLatticeIndex d v₁ v₂ ≤ principalFiveTermUpperIndexBound d) :
    let ε := principalRoot d ^ 3
    let c : ℝ := ((principalA d) 1 0 : ℝ)
    let y := principalFiveTermLatticeArgument d v₁ v₂
    let β := -((v₁ : ℝ) * ε / c + y)
    0 < β ∧ β ≤ (ε - 1) / c ∧ ∀ j : ℤ, β ≠ (j : ℝ) / c := by
  let ε : ℝ := principalRoot d ^ 3
  let c : ℝ := ((principalA d) 1 0 : ℝ)
  let H : ℝ := (principalFiveTermUpperIndexBound d : ℝ)
  let S : ℤ := principalFiveTermLatticeIndex d v₁ v₂
  let y := principalFiveTermLatticeArgument d v₁ v₂
  let β := -((v₁ : ℝ) * ε / c + y)
  have hc : 0 < c := by
    dsimp [c]
    exact_mod_cast principalA_lowerLeft_pos d hd
  have hH : 0 < H := by
    dsimp [H]
    exact_mod_cast principalFiveTermUpperIndexBound_pos d hd
  have hε : 0 < ε - 1 := sub_pos.mpr (one_lt_principalRoot_pow_three d hd)
  have hS : 0 < (S : ℝ) := by exact_mod_cast hv.1
  have hSle : (S : ℝ) ≤ H := by
    dsimp [S, H]
    exact_mod_cast hv.2
  have hβ : β = (ε - 1) * (S : ℝ) / (c * H) :=
    principalFiveTerm_crossed_beta_eq d hd v₁ v₂
  change 0 < β ∧ β ≤ (ε - 1) / c ∧ ∀ j : ℤ, β ≠ (j : ℝ) / c
  refine ⟨?_, ?_, ?_⟩
  · rw [hβ]
    exact div_pos (mul_pos hε hS) (mul_pos hc hH)
  · rw [hβ]
    apply (div_le_div_iff₀ (mul_pos hc hH) hc).2
    nlinarith [mul_nonneg (mul_nonneg hε.le hc.le) (sub_nonneg.mpr hSle)]
  · exact principalFiveTerm_crossed_beta_ne_grid d hd v₁ v₂ hv.1
set_option maxHeartbeats 600000 in
private theorem exists_principalFiveTerm_regular_radius (d : ℕ) (hd : 3 < d)
    (y b : ℝ) (hb : 0 < b) :
    ∃ r : ℝ, 0 < r ∧ r < b ∧
      IsRegularPeriodLatticeCrossing (principalRoot d) y r ∧
      IsRegularPeriodLatticeCrossing (principalRoot d) y (-r) := by
  let bad := Set.range (principalFiveTermBadPoint d y y)
  let badNeg := Set.range (fun q => -principalFiveTermBadPoint d y y q)
  have hcount : (bad ∪ badNeg).Countable :=
    (Set.countable_range _).union (Set.countable_range _)
  have hne : (Set.Ioo (0 : ℝ) b).Nonempty := ⟨b / 2, by constructor <;> linarith⟩
  obtain ⟨r, hrBad, hrI⟩ := (hcount.dense_compl ℝ).exists_mem_open isOpen_Ioo hne
  have hrPlus : r ∉ bad := fun h => hrBad (Set.mem_union_left _ h)
  have hrMinus : -r ∉ bad := by
    intro ⟨q, hq⟩
    apply hrBad (Set.mem_union_right _ _)
    refine ⟨q, ?_⟩
    dsimp [badNeg] at hq ⊢
    linarith
  have hc : 0 < ((principalA d) 1 0).toNat := by
    have h := principalA_lowerLeft_pos d hd
    omega
  let m : FiveTermIndex (principalA d) := ⟨0, hc⟩
  have hplus := (principalFiveTermCrossingAvoids_regular d y y r
    (principalFiveTermCrossingAvoids_of_not_mem d y y r hrPlus)).2 m
  have hminus := (principalFiveTermCrossingAvoids_regular d y y (-r)
    (principalFiveTermCrossingAvoids_of_not_mem d y y (-r) hrMinus)).2 m
  exact ⟨r, hrI.1, hrI.2, by simpa [m] using hplus, by simpa [m] using hminus⟩
set_option maxHeartbeats 600000 in
private theorem principalFiveTerm_crossed_prefactor_eq (d : ℕ) (hd : 3 < d) :
    ((principalRoot d ^ 3 : ℝ) : ℂ) / (((principalRoot d ^ 3 : ℝ) : ℂ) - 1) =
      (Real.sqrt (principalRoot d ^ 3) : ℂ) /
        (Real.sqrt (principalDilogOrder d) : ℂ) := by
  simp only [Complex.ofReal_pow]
  have hA : (2 * (Real.pi : ℂ) * I) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num)
      (by exact_mod_cast Real.pi_ne_zero)) I_ne_zero
  have hε0 : (principalRoot d : ℂ) ^ 3 - 1 ≠ 0 := by
    exact_mod_cast (ne_of_gt (sub_pos.mpr (one_lt_principalRoot_pow_three d hd)))
  have hOne : 1 - (principalRoot d : ℂ) ^ 3 ≠ 0 :=
    sub_ne_zero.mpr (sub_ne_zero.mp hε0).symm
  calc
    _ = -(2 * Real.pi * I) *
        ((principalRoot d : ℂ) ^ 3 /
          (2 * Real.pi * I * (1 - (principalRoot d : ℂ) ^ 3))) := by
        field_simp [hA, hε0, hOne]
        ring
    _ = _ := principalFiveTermResidue_prefactor_eq d hd
set_option maxHeartbeats 600000 in
private theorem exists_principalFiveTerm_crossed_interval (d : ℕ) (hd : 3 < d)
    (v₁ v₂ : ℤ)
    (hv : 1 ≤ principalFiveTermLatticeIndex d v₁ v₂ ∧
      principalFiveTermLatticeIndex d v₁ v₂ ≤ principalFiveTermUpperIndexBound d) :
    let ε := principalRoot d ^ 3
    let c : ℝ := ((principalA d) 1 0 : ℝ)
    let H : ℝ := (principalFiveTermUpperIndexBound d : ℝ)
    let δ := (ε - 1) / c
    let y := principalFiveTermLatticeArgument d v₁ v₂
    let β := -((v₁ : ℝ) * ε / c + y)
    ∃ x : ℝ, β < x ∧ x < β + δ / H ∧ x < ε / c ∧
      x < (⌈c * β⌉ : ℝ) / c ∧
      principalFiveTermCrossingAvoids d y (principalFiveTermShiftedParameter d y) x ∧
      principalFiveTermCrossingAvoids d y (principalFiveTermShiftedParameter d y) (x + δ) := by
  let ε : ℝ := principalRoot d ^ 3
  let c : ℝ := ((principalA d) 1 0 : ℝ)
  let H : ℝ := (principalFiveTermUpperIndexBound d : ℝ)
  let δ : ℝ := (ε - 1) / c
  let y := principalFiveTermLatticeArgument d v₁ v₂
  let β := -((v₁ : ℝ) * ε / c + y)
  have hc : 0 < c := by dsimp [c]; exact_mod_cast principalA_lowerLeft_pos d hd
  have hH : 0 < H := by dsimp [H]; exact_mod_cast principalFiveTermUpperIndexBound_pos d hd
  have hε : 0 < ε - 1 := sub_pos.mpr (one_lt_principalRoot_pow_three d hd)
  obtain ⟨_, hβle, hβgrid⟩ := principalFiveTerm_crossed_beta_data d hd v₁ v₂ hv
  have hβeps : β < ε / c := by
    have hδlt : δ < ε / c := by
      dsimp [δ]
      apply (div_lt_div_iff₀ hc hc).2
      nlinarith [hc]
    exact lt_of_le_of_lt hβle hδlt
  have hβnext : β < (⌈c * β⌉ : ℝ) / c := by
    have hceil : c * β ≤ (⌈c * β⌉ : ℝ) := Int.le_ceil _
    have hne : c * β ≠ (⌈c * β⌉ : ℝ) := by
      intro heq
      apply hβgrid ⌈c * β⌉
      apply (eq_div_iff hc.ne').2
      nlinarith [heq]
    exact (lt_div_iff₀ hc).2 (by nlinarith [lt_of_le_of_ne hceil hne])
  have hδH : 0 < δ / H := div_pos (div_pos hε hc) hH
  let b := min (β + δ / H) (min (ε / c) ((⌈c * β⌉ : ℝ) / c))
  have hβb : β < b := lt_min (by linarith) (lt_min hβeps hβnext)
  obtain ⟨x, hβx, hxb, havoid, havoidRight⟩ :=
    exists_principalFiveTerm_avoiding_between d y (principalFiveTermShiftedParameter d y) β b hβb
  change ∃ x : ℝ, β < x ∧ x < β + δ / H ∧ x < ε / c ∧
    x < (⌈c * β⌉ : ℝ) / c ∧
    principalFiveTermCrossingAvoids d y (principalFiveTermShiftedParameter d y) x ∧
    principalFiveTermCrossingAvoids d y (principalFiveTermShiftedParameter d y) (x + δ)
  exact ⟨x, hβx, lt_of_lt_of_le hxb (min_le_left _ _),
    lt_of_lt_of_le hxb ((min_le_right _ _).trans (min_le_left _ _)),
    lt_of_lt_of_le hxb ((min_le_right _ _).trans (min_le_right _ _)),
    havoid, by simpa [δ, ε, c] using havoidRight⟩
set_option maxHeartbeats 600000 in
private theorem exists_principalFiveTerm_crossed_line (d : ℕ) (hd : 3 < d)
    (v₁ v₂ : ℤ)
    (hv : 1 ≤ principalFiveTermLatticeIndex d v₁ v₂ ∧
      principalFiveTermLatticeIndex d v₁ v₂ ≤ principalFiveTermUpperIndexBound d) :
    let ε := principalRoot d ^ 3
    let c : ℝ := ((principalA d) 1 0 : ℝ)
    let H : ℝ := (principalFiveTermUpperIndexBound d : ℝ)
    let δ := (ε - 1) / c
    let y := principalFiveTermLatticeArgument d v₁ v₂
    let β := -((v₁ : ℝ) * ε / c + y)
    ∃ (x : ℝ) (F : Finset ℤ),
      β < x ∧ x < β + δ / H ∧ x < ε / c ∧
      (∀ j : ℤ, j ∈ F ↔ 0 ≤ j ∧ (j : ℝ) / c < β) ∧
      (∀ j : ℤ, 0 ≤ j → ((j : ℝ) / c < x ↔ (j : ℝ) / c < β)) ∧
      (∀ m : FiveTermIndex (principalA d),
        IsPrincipalFiveTermResidueCrossing d ((m : ℕ) : ℤ) y
          (x - ((m : ℕ) : ℝ) * ε / c)) ∧
      (∀ m : FiveTermIndex (principalA d),
        IsPrincipalFiveTermResidueCrossing d ((m : ℕ) : ℤ) y
          (x + δ - ((m : ℕ) : ℝ) * ε / c)) := by
  let ε : ℝ := principalRoot d ^ 3
  let c : ℝ := ((principalA d) 1 0 : ℝ)
  let H : ℝ := (principalFiveTermUpperIndexBound d : ℝ)
  let δ : ℝ := (ε - 1) / c
  let y := principalFiveTermLatticeArgument d v₁ v₂
  let y' := principalFiveTermShiftedParameter d y
  let β := -((v₁ : ℝ) * ε / c + y)
  have hc : 0 < c := by dsimp [c]; exact_mod_cast principalA_lowerLeft_pos d hd
  obtain ⟨x, hβx, hxδ, hxε, hxnext, havoid, havoidRight⟩ :=
    exists_principalFiveTerm_crossed_interval d hd v₁ v₂ hv
  let F : Finset ℤ := Finset.Ico 0 ⌈c * β⌉
  have hF : ∀ j : ℤ, j ∈ F ↔ 0 ≤ j ∧ (j : ℝ) / c < β := by
    intro j
    change j ∈ Finset.Ico 0 ⌈c * β⌉ ↔ 0 ≤ j ∧ (j : ℝ) / c < β
    rw [Finset.mem_Ico, Int.lt_ceil]
    constructor
    · rintro ⟨hj0, hj⟩
      exact ⟨hj0, (div_lt_iff₀ hc).2 (by nlinarith [hj])⟩
    · rintro ⟨hj0, hj⟩
      exact ⟨hj0, (div_lt_iff₀ hc).1 hj |>.trans_eq (mul_comm β c)⟩
  have hstable : ∀ j : ℤ, 0 ≤ j → ((j : ℝ) / c < x ↔ (j : ℝ) / c < β) := by
    intro j _
    constructor
    · intro hjx
      have hjcx : (j : ℝ) < x * c := (div_lt_iff₀ hc).1 hjx
      have hxceil : x * c < (⌈c * β⌉ : ℝ) := (lt_div_iff₀ hc).1 hxnext
      have hjceil : j < ⌈c * β⌉ := by exact_mod_cast lt_trans hjcx hxceil
      exact (div_lt_iff₀ hc).2 ((Int.lt_ceil.1 hjceil).trans_eq (mul_comm c β))
    · intro hjβ
      exact lt_trans hjβ hβx
  have hreg := (principalFiveTermCrossingAvoids_regular d y y' x havoid).1
  have hregRight := (principalFiveTermCrossingAvoids_regular d y y' (x + δ) havoidRight).1
  change ∃ (x : ℝ) (F : Finset ℤ), β < x ∧ x < β + δ / H ∧ x < ε / c ∧
    (∀ j : ℤ, j ∈ F ↔ 0 ≤ j ∧ (j : ℝ) / c < β) ∧
    (∀ j : ℤ, 0 ≤ j → ((j : ℝ) / c < x ↔ (j : ℝ) / c < β)) ∧
    (∀ m : FiveTermIndex (principalA d),
      IsPrincipalFiveTermResidueCrossing d ((m : ℕ) : ℤ) y
        (x - ((m : ℕ) : ℝ) * ε / c)) ∧
    (∀ m : FiveTermIndex (principalA d),
      IsPrincipalFiveTermResidueCrossing d ((m : ℕ) : ℤ) y
        (x + δ - ((m : ℕ) : ℝ) * ε / c))
  exact ⟨x, F, hβx, hxδ, hxε, hF, hstable, hreg, hregRight⟩
set_option maxHeartbeats 600000 in
theorem principalDilogFiveTerm_of_ne_zero_right (d : ℕ) (hd : 3 < d)
    [NeZero (principalDilogOrder d)]
    {u v : Fin 2 → ZMod (principalDilogOrder d)}
    (hu : u ∈ principalDilogGroup d) (hv : v ∈ principalDilogGroup d) (hv0 : v ≠ 0) :
    (1 / (Real.sqrt (principalDilogOrder d) : ℂ)) *
        ∑ x : principalDilogGroup d,
          principalDilogBicharacter d x u *
            (principalDilogE d x / principalDilogEMinus d (x + v)) =
      principalDilogE d (u + v) / (principalDilogEMinus d u * principalDilogEMinus d v) := by
  obtain ⟨u₁, u₂, v₁, v₂, huEq, hvEq, huBound, hvBound, huZero, huvZero⟩ :=
    exists_principalFiveTerm_positive_representatives d hd hu hv hv0
  have hvNonzero : principalFiveTermCharacteristicResidue d v₁ v₂ ≠ 0 := by
    simpa only [hvEq] using hv0
  have huZero' : principalFiveTermCharacteristicResidue d u₁ u₂ = 0 →
      u₁ = 0 ∧ u₂ = 0 := by
    intro h
    exact huZero (by simpa only [huEq] using h)
  have huvZero' : principalFiveTermCharacteristicResidue d (u₁ + v₁) (u₂ + v₂) = 0 →
      u₁ + v₁ = (principalA d) 0 0 - 1 ∧ u₂ + v₂ = (principalA d) 0 1 := by
    intro h
    apply huvZero
    simpa only [principalFiveTermCharacteristicResidue_add, huEq, hvEq] using h
  have huvPos : 0 < principalFiveTermLatticeIndex d u₁ u₂ +
      principalFiveTermLatticeIndex d v₁ v₂ := by omega
  obtain ⟨hupper, _, hlower⟩ :=
    principalFiveTerm_source_rates d hd u₁ u₂ v₁ v₂ huBound.2 huvPos
  let w := principalFiveTermLatticeArgument d u₁ u₂
  let y := principalFiveTermLatticeArgument d v₁ v₂
  let y' := principalFiveTermShiftedParameter d y
  obtain ⟨x, F, hβx, hxδ, hxε, hF, hstable, hreg, hregRight⟩ :=
    exists_principalFiveTerm_crossed_line d hd v₁ v₂ hvBound
  obtain ⟨hw, hy⟩ := principalFiveTerm_exponential_parameters d hd u₁ u₂ v₁ v₂
  have hbridge := principalFiveTerm_integral_telescope d hd (u₁ + 1) v₁ w y x
    hreg hregRight hupper hlower hw hy
  have hstrip := integral_principalFiveTermResidueSum_of_crossed
    d hd u₁ u₂ v₁ v₂ huBound hvBound hvNonzero x F hβx hxδ hxε hF hstable hreg
  have hshift := integral_principalFiveTermDifferenceSum_of_crossed
    d hd u₁ u₂ v₁ v₂ huBound hvBound hvNonzero huZero' huvZero'
      x F hβx hxε hF hstable hreg
  obtain ⟨b, hb, hbsub⟩ :=
    (mem_nhdsGT_iff_exists_Ioo_subset).1 (hstrip.and hshift)
  obtain ⟨r, hr0, hrb, hrplus, hrminus⟩ :=
    exists_principalFiveTerm_regular_radius d hd y' b hb
  obtain ⟨hstripR, hshiftR⟩ := hbsub ⟨hr0, hrb⟩
  have hshiftR := hshiftR hrplus hrminus
  rw [← hbridge] at hstripR
  have hmain := hshiftR.symm.trans hstripR
  rw [principalFiveTerm_crossed_prefactor_eq d hd] at hmain
  have hresult := principalFiveTerm_normalize d hd _ _ _ hmain
  rw [principalFiveTermCharacteristicResidue_add, huEq, hvEq] at hresult
  exact hresult
end SIC
end
end
