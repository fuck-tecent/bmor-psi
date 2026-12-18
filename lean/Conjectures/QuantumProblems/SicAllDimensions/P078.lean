import Conjectures.QuantumProblems.SicAllDimensions.P028
import Conjectures.QuantumProblems.SicAllDimensions.P032
import Conjectures.QuantumProblems.SicAllDimensions.P072
import Conjectures.QuantumProblems.SicAllDimensions.P073
import Conjectures.QuantumProblems.SicAllDimensions.P077

/- Upstream marozols SIC-existence commit 91e3a438beb8dd4f580fd56195479981f0db49bd Apache-2.0 -/

section
noncomputable section
open scoped MatrixGroups
namespace SIC
abbrev principalFiveTermCharacteristicResidue (d : ℕ) (u₁ u₂ : ℤ) :
    Fin 2 → ZMod (principalDilogOrder d) :=
  principalDilogOfLattice d ![-u₂, u₁]
def principalFiveTermRationalCharacteristic (d : ℕ) (u₁ u₂ : ℤ) : Fin 2 → ℚ :=
  latticeCharacteristicLift (principalA d) (principalDilogOrder d) ![-u₂, u₁]
set_option maxHeartbeats 1000000 in
theorem principalFiveTermCharacteristicResidue_add (d : ℕ) (u₁ u₂ v₁ v₂ : ℤ) :
    principalFiveTermCharacteristicResidue d (u₁ + v₁) (u₂ + v₂) =
      principalFiveTermCharacteristicResidue d u₁ u₂ +
        principalFiveTermCharacteristicResidue d v₁ v₂ := by
  funext i
  fin_cases i <;>
    simp only [principalFiveTermCharacteristicResidue, principalDilogOfLattice_apply,
      Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  all_goals push_cast; ring
set_option maxHeartbeats 1000000 in
theorem principalFiveTermCharacteristicResidue_sub (d : ℕ) (m k m' k' : ℤ) :
    principalFiveTermCharacteristicResidue d (m - m') (k - k') =
      principalFiveTermCharacteristicResidue d m k -
        principalFiveTermCharacteristicResidue d m' k' := by
  funext i
  fin_cases i <;>
    simp only [principalFiveTermCharacteristicResidue, principalDilogOfLattice_apply,
      Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  all_goals push_cast; ring
set_option maxHeartbeats 1000000 in
theorem principalFiveTermLatticeArgument_add (d : ℕ) (u₁ u₂ v₁ v₂ : ℤ) :
    principalFiveTermLatticeArgument d (u₁ + v₁) (u₂ + v₂) =
      principalFiveTermLatticeArgument d u₁ u₂ + principalFiveTermLatticeArgument d v₁ v₂ := by
  unfold principalFiveTermLatticeArgument
  push_cast
  ring
set_option maxHeartbeats 1000000 in
theorem principalFiveTermCharacteristicResidue_mem (d : ℕ) (hd : 3 < d) (u₁ u₂ : ℤ) :
    principalFiveTermCharacteristicResidue d u₁ u₂ ∈ principalDilogGroup d := by
  exact principalDilogOfLattice_mem d hd ![-u₂, u₁]
set_option maxHeartbeats 1000000 in
theorem exists_characteristicResidue_eq (d : ℕ) (hd : 3 < d)
    {x : Fin 2 → ZMod (principalDilogOrder d)} (hx : x ∈ principalDilogGroup d) :
    ∃ u₁ u₂ : ℤ, principalFiveTermCharacteristicResidue d u₁ u₂ = x := by
  let _ : NeZero (principalDilogOrder d) := principalDilogOrder_neZero d hd
  obtain ⟨k, hk⟩ := exists_latticeCharacteristic_eq
    (principalA d) (principalDilogOrder d) (det_principalA_sub_one d hd) hx
  refine ⟨k 1, -k 0, ?_⟩
  rw [principalFiveTermCharacteristicResidue, show ![-(-k 0), k 1] = k by
    funext i
    fin_cases i <;> simp]
  exact hk
set_option maxHeartbeats 1000000 in
theorem ratVecAction_rationalCharacteristic_sub (d : ℕ) (hd : 3 < d) (u₁ u₂ : ℤ) :
    ratVecAction (principalA d : (Matrix (Fin 2) (Fin 2) ℤ)) (principalFiveTermRationalCharacteristic d u₁ u₂) -
      principalFiveTermRationalCharacteristic d u₁ u₂ = fun i => (![(-u₂ : ℤ), u₁] i : ℚ) := by
  let _ : NeZero (principalDilogOrder d) := principalDilogOrder_neZero d hd
  exact ratVecAction_latticeCharacteristicLift_sub
    (principalA d) (principalDilogOrder d) (det_principalA_sub_one d hd) ![-u₂, u₁]
set_option maxHeartbeats 1000000 in
theorem principalA_mem_gammaSubgroup_characteristic
    (d : ℕ) (hd : 3 < d) (u₁ u₂ : ℤ) :
    principalA d ∈ gammaSubgroup (principalFiveTermRationalCharacteristic d u₁ u₂) := by
  apply mem_gammaSubgroup_of_isIntegralIndex
  rw [ratVecAction_rationalCharacteristic_sub d hd]
  intro i
  exact ⟨![-u₂, u₁] i, rfl⟩
set_option maxHeartbeats 1000000 in
theorem isIntegralIndex_characteristicResidue_sub
    (d : ℕ) (hd : 3 < d) (u₁ u₂ : ℤ) :
    IsIntegralIndex
      (zmodCharacteristic (principalDilogOrder d) (principalFiveTermCharacteristicResidue d u₁ u₂) -
        principalFiveTermRationalCharacteristic d u₁ u₂) := by
  let _ : NeZero (principalDilogOrder d) := principalDilogOrder_neZero d hd
  exact isIntegralIndex_latticeCharacteristic_sub_lift
    (principalA d) (principalDilogOrder d) ![-u₂, u₁]
set_option maxHeartbeats 1000000 in
theorem nQPInt_principalFiveTermRationalCharacteristic (d : ℕ) (hd : 3 < d) (u₁ u₂ : ℤ) :
    nQPInt (principalFiveTermRationalCharacteristic d u₁ u₂) (principalA d : (Matrix (Fin 2) (Fin 2) ℤ)) = -u₁ := by
  have hcast := nQPInt_cast_of_mem
    (principalA_mem_gammaSubgroup_characteristic d hd u₁ u₂)
  have hcoord := congrFun (ratVecAction_rationalCharacteristic_sub d hd u₁ u₂) 1
  simp only [Pi.sub_apply] at hcoord
  have hnq : nQP (principalFiveTermRationalCharacteristic d u₁ u₂) (principalA d : (Matrix (Fin 2) (Fin 2) ℤ)) =
      -(ratVecAction (principalA d : (Matrix (Fin 2) (Fin 2) ℤ))
          (principalFiveTermRationalCharacteristic d u₁ u₂) 1 -
        principalFiveTermRationalCharacteristic d u₁ u₂ 1) := by
    simp [nQP, ratVecAction, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  rw [hnq, hcoord] at hcast
  have hcast' :
      ((nQPInt (principalFiveTermRationalCharacteristic d u₁ u₂)
        (principalA d : (Matrix (Fin 2) (Fin 2) ℤ)) : ℤ) : ℚ) =
        ((-u₁ : ℤ) : ℚ) := by
    simpa only [Matrix.cons_val_one, Matrix.cons_val_fin_one, Int.cast_neg] using hcast
  exact (Int.cast_injective : Function.Injective (fun z : ℤ => (z : ℚ))) hcast'
set_option maxHeartbeats 1000000 in
theorem principalFiveTermRationalCharacteristic_transport (d : ℕ) (hd : 3 < d) (u₁ u₂ k : ℤ) :
    principalFiveTermRationalCharacteristic d (u₁ - (d : ℤ) * k) (u₂ + (d : ℤ) * k) =
      principalFiveTermRationalCharacteristic d u₁ u₂ +
        fun i => (![k, ((d : ℤ) - 1) * k] i : ℚ) := by
  have hd3 : (d : ℚ) - 3 ≠ 0 := by
    exact_mod_cast (by omega : (d : ℤ) - 3 ≠ 0)
  funext i
  fin_cases i <;>
    simp [principalFiveTermRationalCharacteristic, latticeCharacteristicLift, coe_principalA,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.adjugate_fin_two,
      principalDilogOrder, Nat.cast_sub (by omega : 3 ≤ d)] <;>
    field_simp [hd3] <;> ring
set_option maxHeartbeats 1000000 in
theorem fracSymplecticFormRat_rationalCharacteristic
    (d : ℕ) (hd : 3 < d) (u₁ u₂ : ℤ) :
    fracSymplecticFormRat (principalFiveTermRationalCharacteristic d u₁ u₂) (principalRoot d) =
      principalFiveTermLatticeArgument d u₁ u₂ := by
  have hden : fltDenominator (principalA d : (Matrix (Fin 2) (Fin 2) ℤ)) (principalRoot d) ≠ 0 := by
    rw [fltDenominator_principalA_principalRoot]
    exact (principalJacobiFactor_pos d hd).ne'
  have hscale := fracSymplecticFormRat_ratVecAction_of_flt_eq_self hden
    (flt_principalA_principalRoot d hd) (principalFiveTermRationalCharacteristic d u₁ u₂)
  rw [fltDenominator_principalA_principalRoot,
    principalJacobiFactor_eq_principalRoot_pow_three d hd] at hscale
  have hpair := congrArg
    (fun r : Fin 2 → ℚ => fracSymplecticFormRat r (principalRoot d))
    (ratVecAction_rationalCharacteristic_sub d hd u₁ u₂)
  rw [fracSymplecticFormRat_sub, hscale] at hpair
  simp only [fracSymplecticFormRat, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Matrix.cons_val_zero] at hpair
  norm_num at hpair
  have hε : 1 < principalRoot d ^ 3 :=
    one_lt_principalRoot_pow_three d hd
  have hne : (principalRoot d ^ 3)⁻¹ - 1 ≠ 0 := by
    exact ne_of_lt (sub_neg.mpr ((inv_lt_one₀ (lt_trans zero_lt_one hε)).2 hε))
  rw [principalFiveTermLatticeArgument, eq_div_iff hne]
  unfold fracSymplecticFormRat
  rw [mul_sub, mul_one, ← div_eq_mul_inv]
  exact hpair
set_option maxHeartbeats 1000000 in
theorem not_isPeriodLatticePoint_latticeArgument_iff
    (d : ℕ) (hd : 3 < d) (u₁ u₂ : ℤ) :
    ¬ IsPeriodLatticePoint (principalRoot d : ℂ)
        (principalFiveTermLatticeArgument d u₁ u₂ : ℂ) ↔
      principalFiveTermCharacteristicResidue d u₁ u₂ ≠ 0 := by
  let _ : NeZero (principalDilogOrder d) := principalDilogOrder_neZero d hd
  have harg := congrArg (fun z : ℝ => (z : ℂ))
    (fracSymplecticFormRat_rationalCharacteristic d hd u₁ u₂)
  rw [ofReal_fracSymplecticFormRat] at harg
  have hsub :=
    isIntegralIndex_characteristicResidue_sub d hd u₁ u₂
  rw [← harg, isPeriodLatticePoint_fracSymplecticFormRat_iff
    (principalRoot_irrational d hd),
    (isIntegralIndex_iff_of_isIntegralIndex_sub hsub).symm,
    isIntegralIndex_zmodCharacteristic_iff]
set_option maxHeartbeats 1000000 in
theorem principalDilogE_characteristicResidue (d : ℕ) (hd : 3 < d) (u₁ u₂ : ℤ)
    (hu : principalFiveTermCharacteristicResidue d u₁ u₂ ≠ 0) :
    principalDilogE d (principalFiveTermCharacteristicResidue d u₁ u₂) =
      etaMultiplier (principalA d) *
        principalFaddeev d u₁ 0
          (principalFiveTermLatticeArgument d u₁ u₂) := by
  let _ : NeZero (principalDilogOrder d) := principalDilogOrder_neZero d hd
  have hA := principalA_mem_gammaSubgroup_characteristic d hd u₁ u₂
  have hsub :=
    isIntegralIndex_characteristicResidue_sub d hd u₁ u₂
  have hr : ¬ IsIntegralIndex (principalFiveTermRationalCharacteristic d u₁ u₂) := by
    intro hr
    apply hu
    exact (isIntegralIndex_zmodCharacteristic_iff _ _).mp
      ((isIntegralIndex_iff_of_isIntegralIndex_sub hsub).mpr hr)
  have harg := congrArg (fun z : ℝ => (z : ℂ))
    (fracSymplecticFormRat_rationalCharacteristic d hd u₁ u₂)
  rw [ofReal_fracSymplecticFormRat] at harg
  calc
    principalDilogE d (principalFiveTermCharacteristicResidue d u₁ u₂) =
        principalDilogValue d (zmodCharacteristic (principalDilogOrder d)
          (principalFiveTermCharacteristicResidue d u₁ u₂)) := rfl
    _ = principalDilogValue d (principalFiveTermRationalCharacteristic d u₁ u₂) :=
      principalDilogValue_congr d hd hA hsub
    _ = _ := by
      rw [principalDilogValue_eq_etaMultiplier_mul
        d hd hr hA, nQPInt_principalFiveTermRationalCharacteristic d hd, harg]
      simp
set_option maxHeartbeats 1000000 in
theorem principalFiveTermCharacteristicResidue_transport (d : ℕ) (hd : 3 < d) (u₁ u₂ k : ℤ) :
    principalFiveTermCharacteristicResidue d (u₁ - (d : ℤ) * k) (u₂ + (d : ℤ) * k) =
      principalFiveTermCharacteristicResidue d u₁ u₂ := by
  let _ : NeZero (principalDilogOrder d) := principalDilogOrder_neZero d hd
  apply eq_of_isIntegralIndex_zmodCharacteristic_sub (principalDilogOrder d)
  have hnew := isIntegralIndex_characteristicResidue_sub d hd
    (u₁ - (d : ℤ) * k) (u₂ + (d : ℤ) * k)
  have hold :=
    isIntegralIndex_characteristicResidue_sub d hd u₁ u₂
  have hshift : IsIntegralIndex
      (principalFiveTermRationalCharacteristic d (u₁ - (d : ℤ) * k) (u₂ + (d : ℤ) * k) -
        principalFiveTermRationalCharacteristic d u₁ u₂) := by
    rw [principalFiveTermRationalCharacteristic_transport d hd]
    intro i
    exact ⟨![k, ((d : ℤ) - 1) * k] i, by simp⟩
  have h := isIntegralIndex_sub (isIntegralIndex_add hnew hshift) hold
  convert h using 1
  funext i
  simp only [Pi.add_apply, Pi.sub_apply]
  ring
set_option maxHeartbeats 1000000 in
theorem principalFiveTermLatticeIndex_transport (d : ℕ) (u₁ u₂ k : ℤ) :
    principalFiveTermLatticeIndex d (u₁ - (d : ℤ) * k) (u₂ + (d : ℤ) * k) =
      principalFiveTermLatticeIndex d u₁ u₂ +
        principalFiveTermUpperIndexBound d * k := by
  simp only [principalFiveTermLatticeIndex, principalFiveTermUpperIndexBound]
  ring
end SIC
end
end

section
noncomputable section
open Complex Filter Topology
open scoped MatrixGroups
namespace SIC
def principalFiveTermDiagonalRatio (d : ℕ) (j : ℤ) (w : ℂ) : ℂ :=
  if 0 ≤ j then
    ∏ i ∈ Finset.range j.toNat,
      (1 - Complex.exp (2 * Real.pi * I *
          (w / (principalRoot d : ℂ) ^ 3 + i * (principalRoot d : ℂ)))) /
        (1 - Complex.exp (2 * Real.pi * I * (w + i * (principalRoot d : ℂ))))
  else
    ∏ i ∈ Finset.range (-j).toNat,
      (1 - Complex.exp (2 * Real.pi * I * (w - ((i : ℂ) + 1) * (principalRoot d : ℂ)))) /
        (1 - Complex.exp (2 * Real.pi * I *
          (w / (principalRoot d : ℂ) ^ 3 - ((i : ℂ) + 1) * (principalRoot d : ℂ))))
private def principalDiagonalNumerator (d : ℕ) (i : ℤ) (w : ℂ) : ℂ :=
  1 - Complex.exp (2 * Real.pi * I *
    (w / (principalRoot d : ℂ) ^ 3 + i * (principalRoot d : ℂ)))
private def principalDiagonalDenominator (d : ℕ) (i : ℤ) (w : ℂ) : ℂ :=
  1 - Complex.exp (2 * Real.pi * I * (w + i * (principalRoot d : ℂ)))
set_option maxHeartbeats 1000000 in
private lemma principalFaddeev_diag_step_eventuallyEq (d : ℕ) (hd : 3 < d)
    (i : ℤ) (z : ℂ) :
    principalFaddeev d (i + 1) (i + 1) =ᶠ[𝓝[≠] z]
      (fun w => principalFaddeev d i i w *
        (principalDiagonalNumerator d i w / principalDiagonalDenominator d i w)) := by
  have hleft := principalFaddeev_index_add_one_left_eventuallyEq d hd i (i + 1) z
  have hright := principalFaddeev_index_add_one_right_eventuallyEq d hd i i z
  have hden : ∀ᶠ w in 𝓝[≠] z,
      1 - Complex.exp (2 * Real.pi * I * (w + i * (principalRoot d : ℂ))) ≠ 0 := by
    filter_upwards [eventually_exp_affine_ne_nhdsNE (2 * Real.pi * I)
      ((2 * Real.pi * I) * (i * (principalRoot d : ℂ))) 1 z
      Complex.two_pi_I_ne_zero] with w hw
    exact sub_ne_zero.mpr (by simpa only [mul_add] using hw.symm)
  filter_upwards [hleft, hright, hden] with w hl hr hne
  have hl' : principalFaddeev d (i + 1) (i + 1) w *
      principalDiagonalDenominator d i w = principalFaddeev d i (i + 1) w := hl
  have hr' : principalFaddeev d i (i + 1) w =
      principalDiagonalNumerator d i w * principalFaddeev d i i w := by
    simpa only [principalDiagonalNumerator, principalJacobiFactor_eq_principalRoot_pow_three d hd,
      Complex.ofReal_pow] using hr
  have hne' : principalDiagonalDenominator d i w ≠ 0 := hne
  apply mul_right_cancel₀ hne'
  calc
    principalFaddeev d (i + 1) (i + 1) w * principalDiagonalDenominator d i w =
        principalDiagonalNumerator d i w * principalFaddeev d i i w := hl'.trans hr'
    _ = (principalFaddeev d i i w *
        (principalDiagonalNumerator d i w / principalDiagonalDenominator d i w)) *
          principalDiagonalDenominator d i w := by field_simp [hne]
set_option maxHeartbeats 1000000 in
private lemma principalFiveTermDiagonalRatio_succ_nat (d i : ℕ) (w : ℂ) :
    principalFiveTermDiagonalRatio d ((i : ℤ) + 1) w =
      principalFiveTermDiagonalRatio d i w *
        (principalDiagonalNumerator d i w / principalDiagonalDenominator d i w) := by
  simp only [principalFiveTermDiagonalRatio, Int.toNat_natCast_add_one,
    Finset.prod_range_succ, neg_add_rev, Int.reduceNeg, Nat.cast_nonneg, ↓reduceIte,
    Int.toNat_natCast, principalDiagonalNumerator, Int.cast_natCast,
    principalDiagonalDenominator, ite_eq_left_iff, not_le]
  intro h
  omega
set_option maxHeartbeats 1000000 in
private lemma principalFiveTermDiagonalRatio_pred_nat (d i : ℕ) (w : ℂ) :
    principalFiveTermDiagonalRatio d (-((i : ℤ) + 1)) w =
      principalFiveTermDiagonalRatio d (-(i : ℤ)) w *
        (principalDiagonalDenominator d (-((i : ℤ) + 1)) w /
          principalDiagonalNumerator d (-((i : ℤ) + 1)) w) := by
  by_cases hi : i = 0
  · subst i
    simp [principalFiveTermDiagonalRatio, principalDiagonalNumerator,
      principalDiagonalDenominator, sub_eq_add_neg]
  · rw [principalFiveTermDiagonalRatio, if_neg (by omega),
      principalFiveTermDiagonalRatio, if_neg (by omega), neg_neg, neg_neg,
      Int.toNat_natCast_add_one, Int.toNat_natCast, Finset.prod_range_succ]
    simp only [principalDiagonalDenominator, principalDiagonalNumerator,
      Int.cast_neg, Int.cast_add, Int.cast_natCast, Int.cast_one, neg_mul, sub_eq_add_neg]
set_option maxHeartbeats 1000000 in
private lemma principalDiagonalNumerator_eventually_ne_zero (d : ℕ) (hd : 3 < d)
    (i : ℤ) (z : ℂ) : ∀ᶠ w in 𝓝[≠] z, principalDiagonalNumerator d i w ≠ 0 := by
  let ε : ℂ := (principalRoot d : ℂ) ^ 3
  have hε : ε ≠ 0 := pow_ne_zero 3 (ofReal_principalRoot_ne_zero d hd)
  have hb : (2 * Real.pi * I : ℂ) / ε ≠ 0 :=
    div_ne_zero Complex.two_pi_I_ne_zero hε
  have heq : principalDiagonalNumerator d i =
      fun w => 1 - Complex.exp (((2 * Real.pi * I : ℂ) / ε) *
        (w + i * (principalRoot d : ℂ) * ε)) := by
    funext w
    simp only [principalDiagonalNumerator]
    have harg : 2 * Real.pi * I * (w / ε + i * (principalRoot d : ℂ)) =
        ((2 * Real.pi * I : ℂ) / ε) * (w + i * (principalRoot d : ℂ) * ε) := by
      field_simp [hε]
    rw [harg]
  rw [heq]
  filter_upwards [eventually_exp_affine_ne_nhdsNE
    ((2 * Real.pi * I : ℂ) / ε) (((2 * Real.pi * I : ℂ) / ε) *
      (i * (principalRoot d : ℂ) * ε)) 1 z hb] with w hw
  exact sub_ne_zero.mpr (by simpa only [mul_add] using hw.symm)
set_option maxHeartbeats 1000000 in
private lemma principalFaddeev_diag_step_rev_eventuallyEq (d : ℕ) (hd : 3 < d)
    (i : ℤ) (z : ℂ) :
    principalFaddeev d i i =ᶠ[𝓝[≠] z]
      (fun w => principalFaddeev d (i + 1) (i + 1) w *
        (principalDiagonalDenominator d i w / principalDiagonalNumerator d i w)) := by
  have hden : ∀ᶠ w in 𝓝[≠] z,
      1 - Complex.exp (2 * Real.pi * I * (w + i * (principalRoot d : ℂ))) ≠ 0 := by
    filter_upwards [eventually_exp_affine_ne_nhdsNE (2 * Real.pi * I)
      ((2 * Real.pi * I) * (i * (principalRoot d : ℂ))) 1 z
      Complex.two_pi_I_ne_zero] with w hw
    exact sub_ne_zero.mpr (by simpa only [mul_add] using hw.symm)
  filter_upwards [principalFaddeev_diag_step_eventuallyEq d hd i z,
    principalDiagonalNumerator_eventually_ne_zero d hd i z, hden] with w hs hne hd'
  rw [hs]
  change principalDiagonalDenominator d i w ≠ 0 at hd'
  field_simp [hne, hd']
set_option maxHeartbeats 1000000 in
theorem principalFaddeev_add_lattice_eventuallyEq (d : ℕ) (hd : 3 < d)
    (m n K L : ℤ) (z : ℂ) :
    (fun w => principalFaddeev d m n (w + ((K : ℂ) * (principalRoot d : ℂ) + L)))
      =ᶠ[𝓝[≠] z]
      (fun w => principalFaddeev d (m + K)
        (n + K * (1 - (d : ℤ)) - (d : ℤ) * ((d : ℤ) - 2) * L) w) := by
  let F : (ℤ × ℤ) → ℂ → ℂ := fun p => principalFaddeev d p.1 p.2
  let C : ℤ := (d : ℤ) * ((d : ℤ) - 2)
  have hunit : ∀ p z, (fun w => F p (w + 1)) =ᶠ[𝓝[≠] z] F (p + (0, -C)) := by
    intro p z
    simpa [F, C, sub_eq_add_neg] using
      principalFaddeev_add_one_eventuallyEq d hd p.1 p.2 z
  have hroot : ∀ p z, (fun w => F p (w + (principalRoot d : ℂ))) =ᶠ[𝓝[≠] z]
      F (p + (1, 1 - (d : ℤ))) := by
    intro p z
    convert principalFaddeev_add_principalRoot_eventuallyEq d hd p.1 p.2 z using 1
    ext w
    simp [F, Prod.fst_add, Prod.snd_add]
    ring_nf
  have hL := eventuallyEq_comp_add_const_nhdsNE (c := (K : ℂ) * principalRoot d)
    (eventuallyEq_add_int_mul_of_add F 1 (0, -C) hunit L (m, n)
      (z + (K : ℂ) * principalRoot d))
  have hK := eventuallyEq_add_int_mul_of_add F (principalRoot d : ℂ)
    (1, 1 - (d : ℤ)) hroot K ((m, n) + L • (0, -C)) z
  have ht := hL.trans hK
  simpa [F, C, Prod.fst_add, Prod.snd_add, add_mul, mul_comm, add_assoc, add_left_comm, add_comm, sub_eq_add_neg] using ht
set_option maxHeartbeats 1000000 in
theorem principalFaddeev_add_lattice_of_notMem
    (d : ℕ) (hd : 3 < d) (m n K L : ℤ) (z : ℂ)
    (hz : ¬ IsPeriodLatticePoint (principalRoot d : ℂ) z) :
    principalFaddeev d m n
        (z + ((K : ℂ) * (principalRoot d : ℂ) + L)) =
      principalFaddeev d (m + K)
        (n + K * (1 - (d : ℤ)) - (d : ℤ) * ((d : ℤ) - 2) * L) z := by
  have hz' : ¬ IsPeriodLatticePoint (principalRoot d : ℂ)
      (z + ((K : ℂ) * (principalRoot d : ℂ) + L)) := by
    simpa only [add_assoc] using
      (isPeriodLatticePoint_add_int_mul_add_int_iff
        (principalRoot d : ℂ) z K L).not.mpr hz
  have ht : ContinuousAt
      (fun w : ℂ => w + ((K : ℂ) * (principalRoot d : ℂ) + L)) z := by
    exact continuousAt_id.add continuousAt_const
  have hf : ContinuousAt (fun w : ℂ => principalFaddeev d m n
      (w + ((K : ℂ) * (principalRoot d : ℂ) + L))) z := by
    exact ContinuousAt.comp
      (f := fun w : ℂ => w + ((K : ℂ) * (principalRoot d : ℂ) + L))
      (g := principalFaddeev d m n)
      (analyticAt_principalFaddeev d hd m n _
        (principalFaddeevGammaRegular_of_notMem d hd m n _ hz')).continuousAt
      ht
  have hg : ContinuousAt (principalFaddeev d (m + K)
      (n + K * (1 - (d : ℤ)) - (d : ℤ) * ((d : ℤ) - 2) * L)) z := by
    exact (analyticAt_principalFaddeev d hd _ _ _
      (principalFaddeevGammaRegular_of_notMem d hd _ _ _ hz)).continuousAt
  exact eq_of_eventuallyEq_nhdsNE_of_continuousAt hf hg
    (principalFaddeev_add_lattice_eventuallyEq d hd m n K L z)
set_option maxHeartbeats 1000000 in
theorem principalFaddeev_diag_eventuallyEq (d : ℕ) (hd : 3 < d) (j : ℤ) (z : ℂ) :
    principalFaddeev d j j =ᶠ[𝓝[≠] z]
      (fun w => principalFaddeev d 0 0 w * principalFiveTermDiagonalRatio d j w) := by
  induction j using Int.induction_on with
  | zero => simp [principalFiveTermDiagonalRatio]
  | succ i hi =>
    filter_upwards [principalFaddeev_diag_step_eventuallyEq d hd i z, hi]
      with w hs hiw
    rw [hs, hiw, principalFiveTermDiagonalRatio_succ_nat]
    ring
  | pred i hi =>
    have hrev := principalFaddeev_diag_step_rev_eventuallyEq d hd
      (-((i : ℤ) + 1)) z
    filter_upwards [hrev, hi] with w hr hiw
    have hindex : -((i : ℤ) + 1) + 1 = -(i : ℤ) := by omega
    rw [hindex, hiw] at hr
    have hr' : principalFaddeev d (-((i : ℤ) + 1)) (-((i : ℤ) + 1)) w =
        principalFaddeev d 0 0 w *
          principalFiveTermDiagonalRatio d (-((i : ℤ) + 1)) w := by
      rw [hr, principalFiveTermDiagonalRatio_pred_nat]
      ring
    simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using hr'
set_option maxHeartbeats 1000000 in
private lemma principalDiagonalDenominator_zero_ne (d : ℕ) (hd : 3 < d)
    (i : ℤ) (hi : i ≠ 0) : principalDiagonalDenominator d i 0 ≠ 0 := by
  have hreal : ∀ n : ℤ, (i : ℝ) * principalRoot d ≠ n := by
    intro n hn
    have hrel : (((i : ℤ) : ℚ) : ℝ) * principalRoot d = (((n : ℤ) : ℚ) : ℝ) := by
      simpa using hn
    exact hi (by exact_mod_cast (ratCast_eq_zero_of_irrational_mul
      (principalRoot_irrational d hd) hrel).1)
  simpa [principalDiagonalDenominator] using
    one_sub_exp_two_pi_I_ne_zero_of_forall_ne_int
      ((i : ℝ) * principalRoot d) hreal
set_option maxHeartbeats 1000000 in
private lemma tendsto_diagonalQuotient_of_ne_zero (d : ℕ) (hd : 3 < d)
    (i : ℤ) (hi : i ≠ 0) :
    Tendsto (fun w => principalDiagonalNumerator d i w / principalDiagonalDenominator d i w)
      (𝓝[≠] 0) (𝓝 1) := by
  have hA : ContinuousAt (principalDiagonalNumerator d i) 0 := by
    unfold principalDiagonalNumerator
    fun_prop
  have hB : ContinuousAt (principalDiagonalDenominator d i) 0 := by
    unfold principalDiagonalDenominator
    fun_prop
  have heq : principalDiagonalNumerator d i 0 = principalDiagonalDenominator d i 0 := by
    simp [principalDiagonalNumerator, principalDiagonalDenominator]
  have hne := principalDiagonalDenominator_zero_ne d hd i hi
  convert (hA.tendsto.mono_left nhdsWithin_le_nhds).div
    (hB.tendsto.mono_left nhdsWithin_le_nhds) hne using 1
  simp [heq, hne]
set_option maxHeartbeats 1000000 in
private lemma tendsto_diagonalQuotient_inv_of_ne_zero
    (d : ℕ) (hd : 3 < d) (i : ℤ) (hi : i ≠ 0) :
    Tendsto (fun w => principalDiagonalDenominator d i w / principalDiagonalNumerator d i w)
      (𝓝[≠] 0) (𝓝 1) := by
  have hA : ContinuousAt (principalDiagonalNumerator d i) 0 := by
    unfold principalDiagonalNumerator
    fun_prop
  have hB : ContinuousAt (principalDiagonalDenominator d i) 0 := by
    unfold principalDiagonalDenominator
    fun_prop
  have heq : principalDiagonalNumerator d i 0 = principalDiagonalDenominator d i 0 := by
    simp [principalDiagonalNumerator, principalDiagonalDenominator]
  have hne := principalDiagonalDenominator_zero_ne d hd i hi
  convert (hB.tendsto.mono_left nhdsWithin_le_nhds).div
    (hA.tendsto.mono_left nhdsWithin_le_nhds) (heq.symm ▸ hne) using 1
  simp [heq, hne]
set_option maxHeartbeats 1000000 in
private lemma tendsto_diagonalQuotient_zero (d : ℕ) (hd : 3 < d) :
    Tendsto (fun w => principalDiagonalNumerator d 0 w /
      principalDiagonalDenominator d 0 w) (𝓝[≠] 0)
      (𝓝 (((principalRoot d : ℂ) ^ 3)⁻¹)) := by
  let ε : ℂ := (principalRoot d : ℂ) ^ 3
  have hε : ε ≠ 0 := pow_ne_zero 3 (ofReal_principalRoot_ne_zero d hd)
  have hlim := tendsto_one_sub_exp_mul_div ((2 * Real.pi * I) / ε)
    (2 * Real.pi * I) Complex.two_pi_I_ne_zero
  convert hlim using 1
  · funext w
    simp only [principalDiagonalNumerator, principalDiagonalDenominator,
      Int.cast_zero, zero_mul, add_zero, ε]
    rw [show 2 * Real.pi * I * (w / (principalRoot d : ℂ) ^ 3) =
        2 * Real.pi * I / (principalRoot d : ℂ) ^ 3 * w by ring]
  · dsimp only [ε]
    field_simp [Complex.two_pi_I_ne_zero, hε]
set_option maxHeartbeats 1000000 in
private lemma tendsto_principalFiveTermDiagonalRatio_succ_nat
    (d : ℕ) (hd : 3 < d) (i : ℕ)
    (hi : Tendsto (principalFiveTermDiagonalRatio d i) (𝓝[≠] 0)
      (𝓝 (if 1 ≤ (i : ℤ) then ((principalRoot d : ℂ) ^ 3)⁻¹ else 1))) :
    Tendsto (principalFiveTermDiagonalRatio d ((i : ℤ) + 1)) (𝓝[≠] 0)
      (𝓝 (if 1 ≤ (i : ℤ) + 1 then ((principalRoot d : ℂ) ^ 3)⁻¹ else 1)) := by
  have hfun : principalFiveTermDiagonalRatio d ((i : ℤ) + 1) =
      fun w => principalFiveTermDiagonalRatio d i w *
        (principalDiagonalNumerator d i w / principalDiagonalDenominator d i w) :=
    funext (principalFiveTermDiagonalRatio_succ_nat d i)
  rw [hfun]
  by_cases hi0 : i = 0
  · subst i
    have h := hi.mul (tendsto_diagonalQuotient_zero d hd)
    simpa using h
  · have hfactor := tendsto_diagonalQuotient_of_ne_zero
      d hd i (by exact_mod_cast hi0)
    have h := hi.mul hfactor
    have hipos : (1 : ℤ) ≤ i := by omega
    have hjpos : (1 : ℤ) ≤ (i : ℤ) + 1 := by omega
    simpa [hipos, hjpos] using h
set_option maxHeartbeats 1000000 in
private lemma tendsto_principalFiveTermDiagonalRatio_pred_nat
    (d : ℕ) (hd : 3 < d) (i : ℕ)
    (hi : Tendsto (principalFiveTermDiagonalRatio d (-(i : ℤ))) (𝓝[≠] 0)
      (𝓝 (if 1 ≤ -(i : ℤ) then ((principalRoot d : ℂ) ^ 3)⁻¹ else 1))) :
    Tendsto (principalFiveTermDiagonalRatio d (-(i : ℤ) - 1)) (𝓝[≠] 0)
      (𝓝 (if 1 ≤ -(i : ℤ) - 1 then ((principalRoot d : ℂ) ^ 3)⁻¹ else 1)) := by
  have hfun : principalFiveTermDiagonalRatio d (-((i : ℤ) + 1)) =
      fun w => principalFiveTermDiagonalRatio d (-(i : ℤ)) w *
        (principalDiagonalDenominator d (-((i : ℤ) + 1)) w /
          principalDiagonalNumerator d (-((i : ℤ) + 1)) w) :=
    funext (principalFiveTermDiagonalRatio_pred_nat d i)
  have hindex : -((i : ℤ) + 1) ≠ 0 := by omega
  have hfactor := tendsto_diagonalQuotient_inv_of_ne_zero
    d hd (-((i : ℤ) + 1)) hindex
  have h := hi.mul hfactor
  have hneg : ¬(1 : ℤ) ≤ -((i : ℤ) + 1) := by omega
  have hineg : ¬(1 : ℤ) ≤ -(i : ℤ) := by omega
  have heq : -(i : ℤ) - 1 = -((i : ℤ) + 1) := by omega
  rw [heq, hfun]
  simpa only [ite_eq_right hneg, ite_eq_right hineg, one_mul] using h
set_option maxHeartbeats 1000000 in
theorem tendsto_principalFiveTermDiagonalRatio_zero (d : ℕ) (hd : 3 < d) (j : ℤ) :
    Tendsto (principalFiveTermDiagonalRatio d j) (𝓝[≠] 0)
      (𝓝 (if 1 ≤ j then ((principalRoot d : ℂ) ^ 3)⁻¹ else 1)) := by
  induction j using Int.induction_on with
  | zero =>
    change Tendsto (fun _ : ℂ => (1 : ℂ)) (𝓝[≠] 0) (𝓝 1)
    exact tendsto_const_nhds
  | succ i hi => exact tendsto_principalFiveTermDiagonalRatio_succ_nat d hd i hi
  | pred i hi => exact tendsto_principalFiveTermDiagonalRatio_pred_nat d hd i hi
set_option maxHeartbeats 1000000 in
private lemma analyticAt_continued_diag_zero
    (d : ℕ) (hd : 3 < d) (j : ℤ) :
    AnalyticAt ℂ (principalFaddeevContinued d j j) 0 := by
  have ho : meromorphicOrderAt (principalFaddeev d j j) 0 = 0 := by
    simpa using meromorphicOrderAt_principalFaddeev_real_lattice d hd j j 0 0
  apply (principalFaddeevContinued_meromorphicNFAt d hd j j 0
    |>.meromorphicOrderAt_nonneg_iff_analyticAt).mp
  rw [meromorphicOrderAt_principalFaddeevContinued d hd, ho]
set_option maxHeartbeats 1000000 in
theorem principalFaddeevContinued_diag_zero (d : ℕ) (hd : 3 < d) (j : ℤ) :
    principalFaddeevContinued d j j 0 =
      (if 1 ≤ j then ((principalRoot d : ℂ) ^ 3)⁻¹ else 1) *
        ((Real.sqrt (principalRoot d ^ 3) : ℂ) / etaMultiplier (principalA d)) := by
  have hbase : Tendsto (principalFaddeev d 0 0) (𝓝[≠] 0)
      (𝓝 ((Real.sqrt (principalRoot d ^ 3) : ℂ) / etaMultiplier (principalA d))) := by
    rw [← principalFaddeev_zero_eq_etaMultiplier d hd]
    exact (analyticAt_principalFaddeev d hd 0 0 0
      (principalFaddeevGammaRegular_zero d hd)).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
  have hraw : Tendsto (principalFaddeev d j j) (𝓝[≠] 0)
      (𝓝 ((if 1 ≤ j then ((principalRoot d : ℂ) ^ 3)⁻¹ else 1) *
        ((Real.sqrt (principalRoot d ^ 3) : ℂ) / etaMultiplier (principalA d)))) := by
    convert (hbase.mul (tendsto_principalFiveTermDiagonalRatio_zero d hd j)).congr'
      (principalFaddeev_diag_eventuallyEq d hd j 0).symm using 1
    ring_nf
  have hcont := (analyticAt_continued_diag_zero d hd j).continuousAt
  apply tendsto_nhds_unique (l := 𝓝[≠] (0 : ℂ))
  · exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  · exact hraw.congr'
      (principalFaddeev_eventuallyEq_continued d hd j j 0)
set_option maxHeartbeats 1000000 in
private lemma k_eq_of_characteristic_eq
    (d : ℕ) (hd : 3 < d) (m k K L : ℤ)
    (hrK : (principalFiveTermRationalCharacteristic d m k) 1 = (K : ℚ))
    (hrL : (principalFiveTermRationalCharacteristic d m k) 0 = -(L : ℚ)) :
    k = (((d : ℤ) - 1) * ((d : ℤ) ^ 2 - 2 * d - 1) - 1) * L +
      ((d : ℤ) * ((d : ℤ) - 2)) * K := by
  let r := principalFiveTermRationalCharacteristic d m k
  change r 1 = (K : ℚ) at hrK
  change r 0 = -(L : ℚ) at hrL
  have hrow₀ := congrFun
    (ratVecAction_rationalCharacteristic_sub d hd m k) 0
  simp only [Pi.sub_apply, Matrix.cons_val_zero] at hrow₀
  change ratVecAction (principalA d : (Matrix (Fin 2) (Fin 2) ℤ)) r 0 - r 0 = (-(k : ℤ) : ℚ) at hrow₀
  have hk' : (k : ℚ) =
      (((d : ℚ) - 1) * ((d : ℚ) ^ 2 - 2 * d - 1) - 1) * L +
        ((d : ℚ) * ((d : ℚ) - 2)) * K := by
    simp [ratVecAction, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      coe_principalA, hrK, hrL] at hrow₀
    linear_combination hrow₀
  exact_mod_cast hk'
set_option maxHeartbeats 1000000 in
private lemma m_eq_and_latticeIndex_eq_of_characteristic_eq
    (d : ℕ) (hd : 3 < d) (m k K L : ℤ)
    (hrK : (principalFiveTermRationalCharacteristic d m k) 1 = (K : ℚ))
    (hrL : (principalFiveTermRationalCharacteristic d m k) 0 = -(L : ℚ)) :
    m = -((d : ℤ) * ((d : ℤ) - 2)) * L - (d : ℤ) * K ∧
      principalFiveTermLatticeIndex d m k =
        -(principalFiveTermUpperIndexBound d) * (m + K) := by
  let r := principalFiveTermRationalCharacteristic d m k
  change r 1 = (K : ℚ) at hrK
  change r 0 = -(L : ℚ) at hrL
  have hrow := congrFun
    (ratVecAction_rationalCharacteristic_sub d hd m k) 1
  simp only [Pi.sub_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hrow
  change ratVecAction (principalA d : (Matrix (Fin 2) (Fin 2) ℤ)) r 1 - r 1 = (m : ℚ) at hrow
  have hm : m = -((d : ℤ) * ((d : ℤ) - 2)) * L - (d : ℤ) * K := by
    have hrow' : (m : ℚ) = -((d : ℚ) * ((d : ℚ) - 2)) * L - (d : ℚ) * K := by
      simp [ratVecAction, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        coe_principalA, hrK, hrL] at hrow
      linear_combination hrow.symm
    exact_mod_cast hrow'
  refine ⟨hm, ?_⟩
  simp only [principalFiveTermLatticeIndex, principalFiveTermUpperIndexBound]
  rw [k_eq_of_characteristic_eq d hd m k K L hrK hrL, hm]
  ring
set_option maxHeartbeats 1000000 in
theorem exists_lattice_coordinates_of_residue_eq_zero
    (d : ℕ) (hd : 3 < d) (m k : ℤ)
    (h : principalFiveTermCharacteristicResidue d m k = 0) :
    ∃ K L : ℤ,
      (principalFiveTermLatticeArgument d m k : ℂ) = (K : ℂ) * (principalRoot d : ℂ) + L ∧
      m = -((d : ℤ) * ((d : ℤ) - 2)) * L - (d : ℤ) * K ∧
      principalFiveTermLatticeIndex d m k = -(principalFiveTermUpperIndexBound d) * (m + K) := by
  have hlattice : IsPeriodLatticePoint (principalRoot d : ℂ)
      (principalFiveTermLatticeArgument d m k : ℂ) := by
    by_contra hn
    exact ((not_isPeriodLatticePoint_latticeArgument_iff
      d hd m k).mp hn) h
  obtain ⟨L, K, hz⟩ := hlattice
  let r := principalFiveTermRationalCharacteristic d m k
  have harg := congrArg (fun x : ℝ => (x : ℂ))
    (fracSymplecticFormRat_rationalCharacteristic d hd m k)
  have hreal : (r 1 : ℝ) * principalRoot d - (r 0 : ℝ) =
      (L : ℝ) + (K : ℝ) * principalRoot d := by
    simpa [r, fracSymplecticFormRat] using congrArg Complex.re (harg.trans hz)
  have hrel : ((r 1 - (K : ℚ) : ℚ) : ℝ) * principalRoot d =
      ((r 0 + (L : ℚ) : ℚ) : ℝ) := by
    push_cast
    linear_combination hreal
  obtain ⟨hK, hL⟩ := ratCast_eq_zero_of_irrational_mul
    (principalRoot_irrational d hd) hrel
  have hrK : r 1 = (K : ℚ) := sub_eq_zero.mp hK
  have hrL : r 0 = -(L : ℚ) := add_eq_zero_iff_eq_neg.mp hL
  obtain ⟨hm, hS⟩ := m_eq_and_latticeIndex_eq_of_characteristic_eq
    d hd m k K L hrK hrL
  exact ⟨K, L, by simpa [add_comm, mul_comm] using hz, hm, hS⟩
set_option maxHeartbeats 1000000 in
private lemma continued_eq_of_shift_eventuallyEq
    (d : ℕ) (hd : 3 < d) (m n m' n' : ℤ) (z : ℂ)
    (hshift : (fun w => principalFaddeev d m n (w + z)) =ᶠ[𝓝[≠] 0]
      principalFaddeev d m' n')
    (ha : AnalyticAt ℂ (principalFaddeevContinued d m n) z)
    (hb : AnalyticAt ℂ (principalFaddeevContinued d m' n') 0) :
    principalFaddeevContinued d m n z =
      principalFaddeevContinued d m' n' 0 := by
  have ht : Tendsto (fun w : ℂ => w + z) (𝓝[≠] 0) (𝓝 z) := by
    convert ((tendsto_id.add_const z).mono_left nhdsWithin_le_nhds) using 1 <;> simp
  have hleft : Tendsto (fun w => principalFaddeev d m n (w + z))
      (𝓝[≠] 0) (𝓝 (principalFaddeevContinued d m n z)) := by
    have hc := ha.continuousAt.tendsto.comp ht
    have heq := eventuallyEq_comp_add_const_nhdsNE (z := 0) (c := z)
      (show principalFaddeev d m n =ᶠ[𝓝[≠] (0 + z)]
        principalFaddeevContinued d m n by
          simpa only [zero_add] using
            principalFaddeev_eventuallyEq_continued
              d hd m n z)
    exact hc.congr' heq.symm
  have hright : Tendsto (principalFaddeev d m' n') (𝓝[≠] 0)
      (𝓝 (principalFaddeevContinued d m' n' 0)) := by
    exact (hb.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
      (principalFaddeev_eventuallyEq_continued
        d hd m' n' 0).symm
  exact tendsto_nhds_unique (hright.congr' hshift.symm) hleft |>.symm
set_option maxHeartbeats 1000000 in
private lemma analyticAt_continued_latticeArgument
    (d : ℕ) (hd : 3 < d) (m k j : ℤ) :
    AnalyticAt ℂ (principalFaddeevContinued d (m + j) j)
      (principalFiveTermLatticeArgument d m k) := by
  have h' := analyticAt_principalFaddeevContinued_characteristic d hd
    (principalFiveTermRationalCharacteristic d m k) j
  rw [nQPInt_principalFiveTermRationalCharacteristic d hd m k,
    ← ofReal_fracSymplecticFormRat,
    fracSymplecticFormRat_rationalCharacteristic d hd m k] at h'
  simpa using h'
set_option maxHeartbeats 1000000 in
private lemma upperIndexBound_mul_le_latticeIndex_iff
    (d : ℕ) (hd : 3 < d) (m k K j : ℤ)
    (hS : principalFiveTermLatticeIndex d m k =
      -(principalFiveTermUpperIndexBound d) * (m + K)) :
    (principalFiveTermUpperIndexBound d * j ≤ principalFiveTermLatticeIndex d m k) ↔
      ¬1 ≤ m + K + j := by
  have hH : 0 < principalFiveTermUpperIndexBound d :=
    principalFiveTermUpperIndexBound_pos d hd
  rw [hS, show -(principalFiveTermUpperIndexBound d) * (m + K) =
    principalFiveTermUpperIndexBound d * (-(m + K)) by ring,
    mul_le_mul_iff_right₀ hH]
  omega
set_option maxHeartbeats 1000000 in
private lemma continued_indices_add_of_residue_eq_zero
    (d : ℕ) (hd : 3 < d) (m k j : ℤ)
    (h : principalFiveTermCharacteristicResidue d m k = 0) :
    principalFaddeevContinued d (m + j) j
        (principalFiveTermLatticeArgument d m k) =
      (if principalFiveTermUpperIndexBound d * j ≤ principalFiveTermLatticeIndex d m k
        then 1 else ((principalRoot d : ℂ) ^ 3)⁻¹) *
        ((Real.sqrt (principalRoot d ^ 3) : ℂ) / etaMultiplier (principalA d)) := by
  obtain ⟨K, L, hz, hm, hS⟩ :=
    exists_lattice_coordinates_of_residue_eq_zero d hd m k h
  let t : ℤ := m + K + j
  have hidx : j + K * (1 - (d : ℤ)) -
      (d : ℤ) * ((d : ℤ) - 2) * L = t := by
    dsimp only [t]
    rw [hm]
    ring
  have hshift := principalFaddeev_add_lattice_eventuallyEq d hd (m + j) j K L 0
  rw [hidx] at hshift
  rw [← hz] at hshift
  have hshift' : (fun w => principalFaddeev d (m + j) j
      (w + (principalFiveTermLatticeArgument d m k : ℂ))) =ᶠ[𝓝[≠] 0]
      principalFaddeev d t t := by
    simpa [t, add_assoc, add_left_comm, add_comm] using hshift
  have hval := continued_eq_of_shift_eventuallyEq
    d hd (m + j) j t t _ hshift'
      (analyticAt_continued_latticeArgument d hd m k j)
      (analyticAt_continued_diag_zero d hd t)
  rw [hval, principalFaddeevContinued_diag_zero d hd t]
  have hsign : (principalFiveTermUpperIndexBound d * j ≤
      principalFiveTermLatticeIndex d m k) ↔ ¬1 ≤ t :=
    upperIndexBound_mul_le_latticeIndex_iff d hd m k K j hS
  by_cases hs : principalFiveTermUpperIndexBound d * j ≤
      principalFiveTermLatticeIndex d m k
  · have ht := hsign.mp hs
    simp [hs, ht]
  · have ht : 1 ≤ t := by
      by_contra hj
      exact hs (hsign.mpr hj)
    simp [hs, ht]
set_option maxHeartbeats 1000000 in
private lemma principalFaddeev_shifted_zero_value
    (d : ℕ) (hd : 3 < d) (m k j : ℤ)
    (h : principalFiveTermCharacteristicResidue d m k = 0) :
    etaMultiplier (principalA d) *
        principalFaddeevContinued d (m + j) j
          (principalFiveTermLatticeArgument d m k) =
      if principalFiveTermUpperIndexBound d * j ≤ principalFiveTermLatticeIndex d m k
        then principalDilogE d 0
      else principalDilogEMinus d 0 := by
  rw [continued_indices_add_of_residue_eq_zero
      d hd m k j h,
    principalDilogE_zero, principalDilogEMinus_zero,
    principalJacobiFactor_eq_principalRoot_pow_three d hd]
  have hε : (principalRoot d : ℂ) ^ 3 ≠ 0 :=
    pow_ne_zero 3 (ofReal_principalRoot_ne_zero d hd)
  have hμ := etaMultiplier_ne_zero (principalA d)
  have hsq : ((Real.sqrt (principalRoot d ^ 3) : ℂ)) ^ 2 =
      (principalRoot d : ℂ) ^ 3 := by
    exact_mod_cast Real.sq_sqrt (pow_nonneg (le_of_lt (principalRoot_pos d hd)) 3)
  have hs : (Real.sqrt (principalRoot d ^ 3) : ℂ) ≠ 0 := by
    intro hz
    rw [hz, zero_pow (by norm_num)] at hsq
    exact hε hsq.symm
  split_ifs
  · field_simp [hμ]
  · rw [Complex.ofReal_inv]
    field_simp [hμ, hε, hs]
    rw [hsq]
    exact div_self hε
set_option maxHeartbeats 1000000 in
private lemma principalFaddeev_indices_add_of_residue_ne_zero
    (d : ℕ) (hd : 3 < d) (m k j : ℤ)
    (h : principalFiveTermCharacteristicResidue d m k ≠ 0) :
    principalFaddeev d (m + j) j (principalFiveTermLatticeArgument d m k) =
      principalFaddeev d m 0 (principalFiveTermLatticeArgument d m k) := by
  have hz := (not_isPeriodLatticePoint_latticeArgument_iff d hd m k).2 h
  have hphase : Complex.exp (2 * Real.pi * I *
        ((principalFiveTermLatticeArgument d m k : ℂ) + m * (principalRoot d : ℂ))) =
      Complex.exp (2 * Real.pi * I *
        ((principalFiveTermLatticeArgument d m k : ℂ) /
          (principalJacobiFactor d : ℂ) + ((0 : ℤ) : ℂ) * (principalRoot d : ℂ))) := by
    simpa [principalJacobiFactor_eq_principalRoot_pow_three d hd, add_comm] using
      (principalFiveTermLatticeArgument_exp_lower d hd m k)
  have h₀ := (principalFaddeevGammaRegular_of_notMem d hd
    (m + max j 0) 0 _ hz).last
  have h₂ := (principalFaddeevGammaRegular_of_notMem d hd
    m (min j 0) _ hz).first
  simpa using principalFaddeev_indices_add d hd m 0 j
    (principalFiveTermLatticeArgument d m k) hphase h₀
    (by simpa only [zero_add] using h₂)
set_option maxHeartbeats 1000000 in
theorem etaMultiplier_mul_principalFaddeevContinued_indices_add
    (d : ℕ) (hd : 3 < d) (m k j : ℤ) :
    etaMultiplier (principalA d) *
        principalFaddeevContinued d (m + j) j
          (principalFiveTermLatticeArgument d m k) =
      if principalFiveTermUpperIndexBound d * j ≤ principalFiveTermLatticeIndex d m k then
        principalDilogE d (principalFiveTermCharacteristicResidue d m k)
      else principalDilogEMinus d (principalFiveTermCharacteristicResidue d m k) := by
  by_cases h : principalFiveTermCharacteristicResidue d m k = 0
  · simpa only [h] using
      principalFaddeev_shifted_zero_value
        d hd m k j h
  · have hz := (not_isPeriodLatticePoint_latticeArgument_iff d hd m k).2 h
    rw [principalFaddeevContinued_eq_of_notMem d hd _ _ _ hz,
      principalFaddeev_indices_add_of_residue_ne_zero d hd m k j h,
      principalDilogEMinus_of_ne_zero d hd h]
    simp only [ite_self]
    exact (principalDilogE_characteristicResidue d hd m k h).symm
end SIC
end
end

section
noncomputable section
open Complex Filter Topology
open scoped MatrixGroups
namespace SIC
set_option maxHeartbeats 1000000 in
private theorem principalFiveTermPoleDenom_ne_zero (d : ℕ) (hd : 3 < d) :
    ((principalRoot d : ℂ) ^ 3)⁻¹ - 1 ≠ 0 := by
  have hpow : 1 < principalRoot d ^ 3 :=
    one_lt_principalRoot_pow_three d hd
  have h : (principalRoot d ^ 3)⁻¹ - 1 ≠ 0 := by
    have hi : (principalRoot d ^ 3)⁻¹ < 1 :=
      (inv_lt_one₀ (by positivity)).2 hpow
    exact ne_of_lt (sub_neg.mpr hi)
  exact_mod_cast h
def principalFiveTermPoleFactor (d : ℕ) (m : ℤ) (z : ℂ) : ℂ :=
  Complex.exp (2 * Real.pi * I * (z / (principalRoot d : ℂ) ^ 3)) -
    Complex.exp (2 * Real.pi * I * (z + m * (principalRoot d : ℂ)))
set_option maxHeartbeats 1000000 in
theorem principalFiveTermPoleFactor_eq_zero_iff (d : ℕ) (hd : 3 < d) (m : ℤ) (z : ℂ) :
    principalFiveTermPoleFactor d m z = 0 ↔
      ∃ k : ℤ, z = (principalFiveTermLatticeArgument d m k : ℂ) := by
  have hc : (2 * (Real.pi : ℂ) * I) ≠ 0 := by simp
  have hden := principalFiveTermPoleDenom_ne_zero d hd
  constructor
  · intro h
    rw [principalFiveTermPoleFactor, sub_eq_zero,
      Complex.exp_eq_exp_iff_exists_int] at h
    obtain ⟨k, hk⟩ := h
    have heq : z / (principalRoot d : ℂ) ^ 3 =
        z + m * (principalRoot d : ℂ) + k := by
      apply mul_left_cancel₀ hc
      calc
        (2 * Real.pi * I) * (z / (principalRoot d : ℂ) ^ 3) =
            (2 * Real.pi * I) * (z + m * (principalRoot d : ℂ)) +
              (k : ℂ) * (2 * Real.pi * I) := hk
        _ = _ := by ring
    refine ⟨k, ?_⟩
    have hcast : (principalFiveTermLatticeArgument d m k : ℂ) =
        ((m : ℂ) * (principalRoot d : ℂ) + k) /
          (((principalRoot d : ℂ) ^ 3)⁻¹ - 1) := by
      simp [principalFiveTermLatticeArgument]
    rw [hcast, eq_div_iff hden]
    rw [div_eq_mul_inv] at heq
    linear_combination heq
  · rintro ⟨k, rfl⟩
    unfold principalFiveTermPoleFactor
    rw [sub_eq_zero]
    convert (principalFiveTermLatticeArgument_exp_lower d hd m k).symm using 1
    congr 1
    ring
set_option maxHeartbeats 1000000 in
theorem hasDerivAt_principalFiveTermPoleFactor (d : ℕ) (m : ℤ) (z : ℂ) :
    HasDerivAt (principalFiveTermPoleFactor d m)
      (2 * Real.pi * I *
        (Complex.exp (2 * Real.pi * I * (z / (principalRoot d : ℂ) ^ 3)) /
            (principalRoot d : ℂ) ^ 3 -
          Complex.exp (2 * Real.pi * I * (z + m * (principalRoot d : ℂ))))) z := by
  unfold principalFiveTermPoleFactor
  have h₁ := ((hasDerivAt_id z).div_const ((principalRoot d : ℂ) ^ 3) |>.const_mul
    (2 * Real.pi * I) |>.cexp)
  have h₂ := ((hasDerivAt_id z).add_const (m * (principalRoot d : ℂ)) |>.const_mul
    (2 * Real.pi * I) |>.cexp)
  convert h₁.sub h₂ using 1
  · funext x
    rfl
  · simp only [id_eq, mul_one]
    ring
set_option maxHeartbeats 1000000 in
theorem deriv_principalFiveTermPoleFactor_latticeArgument (d : ℕ) (hd : 3 < d) (m k : ℤ) :
    deriv (principalFiveTermPoleFactor d m) (principalFiveTermLatticeArgument d m k) =
      2 * Real.pi * I *
        Complex.exp (2 * Real.pi * I *
          ((principalFiveTermLatticeArgument d m k : ℂ) / (principalRoot d : ℂ) ^ 3)) *
        (((principalRoot d : ℂ) ^ 3)⁻¹ - 1) := by
  rw [(hasDerivAt_principalFiveTermPoleFactor d m _).deriv]
  have hzero : principalFiveTermPoleFactor d m
      (principalFiveTermLatticeArgument d m k) = 0 :=
    (principalFiveTermPoleFactor_eq_zero_iff d hd m _).2 ⟨k, rfl⟩
  have he := sub_eq_zero.mp hzero
  rw [← he]
  ring
set_option maxHeartbeats 1000000 in
private theorem principalFiveTermPoleInverse_algebra (ε z : ℂ)
    (hε : ε ≠ 0) :
    (2 * Real.pi * I * Complex.exp (2 * Real.pi * I * (z / ε)) * (ε⁻¹ - 1))⁻¹ =
      ε * Complex.exp (2 * Real.pi * I * (-z / ε)) /
        (2 * Real.pi * I * (1 - ε)) := by
  have hexp : Complex.exp (2 * Real.pi * I * (-z / ε)) =
      (Complex.exp (2 * Real.pi * I * (z / ε)))⁻¹ := by
    rw [← Complex.exp_neg]
    congr 1
    ring
  rw [hexp]
  field_simp
set_option maxHeartbeats 1000000 in
private theorem principalFiveTermPoleFactor_deriv_form
    (d : ℕ) (hd : 3 < d) (m k : ℤ) :
    let z₀ : ℂ := principalFiveTermLatticeArgument d m k
    let ε : ℂ := (principalRoot d : ℂ) ^ 3
    let e : ℂ := Complex.exp (2 * Real.pi * I * (z₀ / ε))
    2 * Real.pi * I *
      (Complex.exp (2 * Real.pi * I * (z₀ / (principalRoot d : ℂ) ^ 3)) /
          (principalRoot d : ℂ) ^ 3 -
        Complex.exp (2 * Real.pi * I * (z₀ + m * (principalRoot d : ℂ)))) =
      2 * Real.pi * I * e * (ε⁻¹ - 1) := by
  dsimp only
  calc
    _ = deriv (principalFiveTermPoleFactor d m)
        (principalFiveTermLatticeArgument d m k) :=
      (hasDerivAt_principalFiveTermPoleFactor d m _).deriv.symm
    _ = _ := deriv_principalFiveTermPoleFactor_latticeArgument d hd m k
set_option maxHeartbeats 1000000 in
theorem tendsto_sub_div_principalFiveTermPoleFactor (d : ℕ) (hd : 3 < d) (m k : ℤ) :
    Tendsto (fun z : ℂ => (z - principalFiveTermLatticeArgument d m k) /
        principalFiveTermPoleFactor d m z)
      (𝓝[≠] (principalFiveTermLatticeArgument d m k : ℂ))
      (𝓝 ((principalRoot d : ℂ) ^ 3 *
        Complex.exp (2 * Real.pi * I *
          (-(principalFiveTermLatticeArgument d m k : ℂ) / (principalRoot d : ℂ) ^ 3)) /
        (2 * Real.pi * I * (1 - (principalRoot d : ℂ) ^ 3)))) := by
  let z₀ : ℂ := principalFiveTermLatticeArgument d m k
  let ε : ℂ := (principalRoot d : ℂ) ^ 3
  let e : ℂ := Complex.exp (2 * Real.pi * I * (z₀ / ε))
  have hε : ε ≠ 0 := by
    dsimp [ε]
    exact pow_ne_zero _ (Complex.ofReal_ne_zero.mpr
      (ne_of_gt (lt_trans zero_lt_one (one_lt_principalRoot d hd))))
  have hden : ε⁻¹ - 1 ≠ 0 := principalFiveTermPoleDenom_ne_zero d hd
  have hcoef : (2 * (Real.pi : ℂ) * I) ≠ 0 := by simp
  have he : e ≠ 0 := Complex.exp_ne_zero _
  have hzero : principalFiveTermPoleFactor d m z₀ = 0 :=
    (principalFiveTermPoleFactor_eq_zero_iff d hd m z₀).2 ⟨k, rfl⟩
  have hderiv := principalFiveTermPoleFactor_deriv_form d hd m k
  have hslope := (hasDerivAt_principalFiveTermPoleFactor d m z₀).tendsto_slope
  rw [slope_fun_def_field, hzero] at hslope
  rw [hderiv] at hslope
  have hinv := hslope.inv₀ (mul_ne_zero (mul_ne_zero hcoef he) hden)
  have hvalue := principalFiveTermPoleInverse_algebra ε z₀ hε
  rw [hvalue] at hinv
  convert hinv using 1
  funext z
  simp only [inv_div, sub_zero, z₀]
def principalFiveTermResidueKernel (d : ℕ) (ℓ p : ℤ) (w y : ℝ) (m : ℤ) (z : ℂ) : ℂ :=
  principalFiveTermKernel d ℓ p w y m z *
    (1 - Complex.exp (2 * Real.pi * I * (z + m * (principalRoot d : ℂ)))) /
      principalFiveTermPoleFactor d m z
def principalFiveTermKernelResidue (d : ℕ) (ℓ p : ℤ) (w y : ℝ) (m : ℤ) (z : ℂ) : ℂ :=
  (principalRoot d : ℂ) ^ 3 / (2 * Real.pi * I * (1 - (principalRoot d : ℂ) ^ 3)) *
    Complex.exp (2 * Real.pi * I *
      (-z / (principalRoot d : ℂ) ^ 3 + principalFiveTermPhase d ℓ w m z)) *
    (principalFaddeevContinued d m 0 z /
      principalFaddeevContinued d (m + p) 0 (z + y))
set_option maxHeartbeats 1000000 in
theorem principalFiveTermResidueKernel_eventuallyEq (d : ℕ) (hd : 3 < d) (ℓ p : ℤ)
    (w y : ℝ) (m : ℤ) (z : ℂ) :
    principalFiveTermResidueKernel d ℓ p w y m =ᶠ[𝓝[≠] z]
      (fun ζ => principalFaddeev d m 0 ζ / principalFaddeev d (m + p) 0 (ζ + y) *
        Complex.exp (2 * Real.pi * I * principalFiveTermPhase d ℓ w m ζ) /
          principalFiveTermPoleFactor d m ζ) := by
  filter_upwards [principalFaddeev_index_add_one_left_eventuallyEq d hd m 0 z]
    with ζ hζ
  unfold principalFiveTermResidueKernel principalFiveTermKernel
  calc
    _ = (principalFaddeev d (m + 1) 0 ζ *
          (1 - Complex.exp (2 * Real.pi * I * (ζ + m * (principalRoot d : ℂ))))) /
        principalFaddeev d (m + p) 0 (ζ + y) *
          Complex.exp (2 * Real.pi * I * principalFiveTermPhase d ℓ w m ζ) /
        principalFiveTermPoleFactor d m ζ := by ring
    _ = _ := by rw [hζ]
set_option maxHeartbeats 1000000 in
private theorem tendsto_principalFaddeev_latticeArgument (d : ℕ) (hd : 3 < d)
    (m k : ℤ) :
    Tendsto (principalFaddeev d m 0)
      (𝓝[≠] (principalFiveTermLatticeArgument d m k : ℂ))
      (𝓝 (principalFaddeevContinued d m 0
        (principalFiveTermLatticeArgument d m k))) := by
  have harg := congrArg (fun z : ℝ => (z : ℂ))
    (fracSymplecticFormRat_rationalCharacteristic d hd m k)
  rw [ofReal_fracSymplecticFormRat] at harg
  have ht := tendsto_principalFaddeev_continued_characteristic d hd
    (principalFiveTermRationalCharacteristic d m k) 0
  rw [nQPInt_principalFiveTermRationalCharacteristic d hd m k, neg_neg, add_zero, harg] at ht
  exact ht
set_option maxHeartbeats 1000000 in
private theorem tendsto_add_principalFiveTermLatticeArgument (d : ℕ)
    (m k v₁ v₂ : ℤ) :
    Tendsto (fun z : ℂ => z + (principalFiveTermLatticeArgument d v₁ v₂ : ℂ))
      (𝓝[≠] (principalFiveTermLatticeArgument d m k : ℂ))
      (𝓝[≠] (principalFiveTermLatticeArgument d (m + v₁) (k + v₂) : ℂ)) := by
  have hadd : (principalFiveTermLatticeArgument d m k : ℂ) +
      (principalFiveTermLatticeArgument d v₁ v₂ : ℂ) =
      (principalFiveTermLatticeArgument d (m + v₁) (k + v₂) : ℂ) := by
    exact_mod_cast (principalFiveTermLatticeArgument_add d m k v₁ v₂).symm
  simpa only [hadd] using
    tendsto_add_const_nhdsNE (principalFiveTermLatticeArgument d v₁ v₂ : ℂ)
      (principalFiveTermLatticeArgument d m k : ℂ)
set_option maxHeartbeats 1000000 in
private theorem continued_ne_zero_latticeArgument (d : ℕ)
    (hd : 3 < d) (m k : ℤ) :
    principalFaddeevContinued d m 0
      (principalFiveTermLatticeArgument d m k) ≠ 0 := by
  have harg := congrArg (fun z : ℝ => (z : ℂ))
    (fracSymplecticFormRat_rationalCharacteristic d hd m k)
  rw [ofReal_fracSymplecticFormRat] at harg
  have h := principalFaddeevContinued_characteristic_ne_zero d hd
    (principalFiveTermRationalCharacteristic d m k) 0
  rw [nQPInt_principalFiveTermRationalCharacteristic d hd m k, neg_neg, add_zero, harg] at h
  exact h
set_option maxHeartbeats 1000000 in
private theorem tendsto_principalFaddeev_div_latticeArgument (d : ℕ)
    (hd : 3 < d) (m k v₁ v₂ : ℤ) :
    Tendsto (fun z : ℂ => principalFaddeev d m 0 z /
        principalFaddeev d (m + v₁) 0
          (z + principalFiveTermLatticeArgument d v₁ v₂))
      (𝓝[≠] (principalFiveTermLatticeArgument d m k : ℂ))
      (𝓝 (principalFaddeevContinued d m 0
          (principalFiveTermLatticeArgument d m k) /
        principalFaddeevContinued d (m + v₁) 0
          (principalFiveTermLatticeArgument d m k +
            principalFiveTermLatticeArgument d v₁ v₂))) := by
  have hadd : (principalFiveTermLatticeArgument d m k : ℂ) +
      (principalFiveTermLatticeArgument d v₁ v₂ : ℂ) =
      (principalFiveTermLatticeArgument d (m + v₁) (k + v₂) : ℂ) := by
    exact_mod_cast (principalFiveTermLatticeArgument_add d m k v₁ v₂).symm
  have hn := tendsto_principalFaddeev_latticeArgument d hd m k
  have hs := tendsto_add_principalFiveTermLatticeArgument d m k v₁ v₂
  have hd₀ := (tendsto_principalFaddeev_latticeArgument d hd
    (m + v₁) (k + v₂)).comp hs
  have hd₁ := hd₀
  rw [Function.comp_def, ← hadd] at hd₁
  have hdn := continued_ne_zero_latticeArgument d hd
    (m + v₁) (k + v₂)
  rw [← hadd] at hdn
  exact hn.div hd₁ hdn
set_option maxHeartbeats 1000000 in
theorem tendsto_sub_mul_principalFiveTermResidueKernel (d : ℕ) (hd : 3 < d)
    (ℓ : ℤ) (w : ℝ) (m k v₁ v₂ : ℤ) :
    Tendsto (fun z : ℂ => (z - principalFiveTermLatticeArgument d m k) *
        principalFiveTermResidueKernel d ℓ v₁ w (principalFiveTermLatticeArgument d v₁ v₂) m z)
      (𝓝[≠] (principalFiveTermLatticeArgument d m k : ℂ))
      (𝓝 (principalFiveTermKernelResidue d ℓ v₁ w (principalFiveTermLatticeArgument d v₁ v₂) m
        (principalFiveTermLatticeArgument d m k))) := by
  let z₀ : ℂ := principalFiveTermLatticeArgument d m k
  let y : ℝ := principalFiveTermLatticeArgument d v₁ v₂
  have hq := tendsto_principalFaddeev_div_latticeArgument d hd m k v₁ v₂
  have hp : Tendsto (fun z : ℂ => Complex.exp
      (2 * Real.pi * I * principalFiveTermPhase d ℓ w m z)) (𝓝[≠] z₀)
      (𝓝 (Complex.exp (2 * Real.pi * I * principalFiveTermPhase d ℓ w m z₀))) := by
    have hc : ContinuousAt (fun z : ℂ => Complex.exp
        (2 * Real.pi * I * principalFiveTermPhase d ℓ w m z)) z₀ := by
      unfold principalFiveTermPhase
      fun_prop
    exact hc.tendsto.mono_left nhdsWithin_le_nhds
  have hr := tendsto_sub_div_principalFiveTermPoleFactor d hd m k
  have ht := (hq.mul hp).mul hr
  have heq := principalFiveTermResidueKernel_eventuallyEq d hd ℓ v₁ w y m z₀
  have hevent : (fun z : ℂ => (z - z₀) *
      principalFiveTermResidueKernel d ℓ v₁ w y m z) =ᶠ[𝓝[≠] z₀]
      (fun z => (principalFaddeev d m 0 z /
          principalFaddeev d (m + v₁) 0 (z + y) *
            Complex.exp (2 * Real.pi * I * principalFiveTermPhase d ℓ w m z)) *
              ((z - z₀) / principalFiveTermPoleFactor d m z)) := by
    filter_upwards [heq] with z hz
    rw [hz]
    ring
  have hval : principalFiveTermKernelResidue d ℓ v₁ w y m z₀ =
      (principalFaddeevContinued d m 0 z₀ / principalFaddeevContinued d (m + v₁) 0 (z₀ + y) *
        Complex.exp (2 * Real.pi * I * principalFiveTermPhase d ℓ w m z₀)) *
      ((principalRoot d : ℂ) ^ 3 * Complex.exp (2 * Real.pi * I *
        (-z₀ / (principalRoot d : ℂ) ^ 3)) /
        (2 * Real.pi * I * (1 - (principalRoot d : ℂ) ^ 3))) := by
    unfold principalFiveTermKernelResidue
    rw [mul_add, Complex.exp_add]
    ring
  rw [hval]
  exact ht.congr' hevent.symm
set_option maxHeartbeats 1000000 in
private theorem principalFiveTermBicharacter_eq_theta_rational (d : ℕ) (hd : 3 < d)
    (m k u₁ u₂ : ℤ) :
    principalDilogBicharacter d (principalFiveTermCharacteristicResidue d m k)
        (principalFiveTermCharacteristicResidue d u₁ u₂) =
      thetaBicharacter (principalFiveTermRationalCharacteristic d m k)
        (principalFiveTermRationalCharacteristic d u₁ u₂) (principalA d : (Matrix (Fin 2) (Fin 2) ℤ)) := by
  let r := principalFiveTermRationalCharacteristic d m k
  let s := principalFiveTermRationalCharacteristic d u₁ u₂
  let r' := zmodCharacteristic (principalDilogOrder d)
    (principalFiveTermCharacteristicResidue d m k)
  let s' := zmodCharacteristic (principalDilogOrder d)
    (principalFiveTermCharacteristicResidue d u₁ u₂)
  have hr := principalA_mem_gammaSubgroup_characteristic d hd m k
  have hs := principalA_mem_gammaSubgroup_characteristic d hd u₁ u₂
  have her := isIntegralIndex_characteristicResidue_sub
    d hd m k
  have hes := isIntegralIndex_characteristicResidue_sub
    d hd u₁ u₂
  have hr' : r + (r' - r) = r' := by abel
  have hs' : s + (s' - s) = s' := by abel
  have hgs' : principalA d ∈ gammaSubgroup s' := by
    exact mem_gammaSubgroup_of_isIntegralIndex_sub hes hs
  have hfirst := thetaBicharacter_add_of_isIntegralIndex_left (principalA d) hr hgs' her
  rw [hr'] at hfirst
  have hsecond := thetaBicharacter_add_of_isIntegralIndex_left (principalA d) hs hr hes
  rw [hs'] at hsecond
  change thetaBicharacter r' s' (principalA d : (Matrix (Fin 2) (Fin 2) ℤ)) = _
  calc
    _ = thetaBicharacter r s' (principalA d : (Matrix (Fin 2) (Fin 2) ℤ)) := hfirst
    _ = thetaBicharacter s' r (principalA d : (Matrix (Fin 2) (Fin 2) ℤ)) := thetaBicharacter_comm _ _ _
    _ = thetaBicharacter s r (principalA d : (Matrix (Fin 2) (Fin 2) ℤ)) := hsecond
    _ = _ := thetaBicharacter_comm _ _ _
set_option maxHeartbeats 1000000 in
private theorem principalFiveTermBicharacter_eq_exp_rational (d : ℕ) (hd : 3 < d)
    (m k u₁ u₂ : ℤ) :
    principalDilogBicharacter d (principalFiveTermCharacteristicResidue d m k)
        (principalFiveTermCharacteristicResidue d u₁ u₂) =
      Complex.exp (2 * Real.pi * I *
        (((-(k : ℚ)) * (principalFiveTermRationalCharacteristic d u₁ u₂) 1 -
          (m : ℚ) * (principalFiveTermRationalCharacteristic d u₁ u₂) 0 : ℚ) : ℂ)) := by
  let r := principalFiveTermRationalCharacteristic d m k
  let s := principalFiveTermRationalCharacteristic d u₁ u₂
  have hrow := ratVecAction_rationalCharacteristic_sub d hd m k
  have hk₁ : ((principalA d 0 0 : ℚ) - 1) * r 0 +
      (principalA d 0 1 : ℚ) * r 1 = (-k : ℤ) := by
    have h := congrFun hrow 0
    simp only [Pi.sub_apply, ratVecAction, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.map_apply] at h
    linear_combination h
  have hk₂ : (principalA d 1 0 : ℚ) * r 0 +
      ((principalA d 1 1 : ℚ) - 1) * r 1 = m := by
    have h := congrFun hrow 1
    simp only [Pi.sub_apply, ratVecAction, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.map_apply] at h
    linear_combination h
  rw [principalFiveTermBicharacter_eq_theta_rational d hd m k u₁ u₂,
    thetaBicharacter_eq_exp (principalA d) hk₁ hk₂
      (principalA_mem_gammaSubgroup_characteristic d hd u₁ u₂)]
  rfl
set_option maxHeartbeats 1000000 in
private theorem principalFiveTermRationalCharacteristic_second (d : ℕ) (hd : 3 < d)
    (u₁ u₂ : ℤ) :
    (u₁ : ℂ) = (d : ℂ) * ((d : ℂ) - 2) *
        (principalFiveTermRationalCharacteristic d u₁ u₂ 0 : ℂ) -
      (d : ℂ) * (principalFiveTermRationalCharacteristic d u₁ u₂ 1 : ℂ) := by
  have h := congrFun (ratVecAction_rationalCharacteristic_sub d hd u₁ u₂) 1
  simp only [ratVecAction, coe_principalA, neg_mul, Matrix.mulVec_fin_two,
    Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Matrix.map_apply, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one, Int.cast_mul,
    Int.cast_sub, Int.cast_natCast, Int.cast_one, Int.cast_pow, Int.cast_ofNat,
    Matrix.cons_val_one, Int.cast_neg, Pi.sub_apply] at h
  have hq : (u₁ : ℚ) = (d : ℚ) * ((d : ℚ) - 2) *
      principalFiveTermRationalCharacteristic d u₁ u₂ 0 -
      (d : ℚ) * principalFiveTermRationalCharacteristic d u₁ u₂ 1 := by
    linear_combination -h
  exact_mod_cast hq
set_option maxHeartbeats 1000000 in
private theorem rationalCharacteristic_argument_complex (d : ℕ)
    (hd : 3 < d) (u₁ u₂ : ℤ) :
    (principalFiveTermLatticeArgument d u₁ u₂ : ℂ) =
      (principalFiveTermRationalCharacteristic d u₁ u₂ 1 : ℂ) *
        (principalRoot d : ℂ) -
      (principalFiveTermRationalCharacteristic d u₁ u₂ 0 : ℂ) := by
  have h := (fracSymplecticFormRat_rationalCharacteristic
    d hd u₁ u₂).symm
  simp only [fracSymplecticFormRat] at h
  exact_mod_cast h
set_option maxHeartbeats 1000000 in
theorem principalFiveTermResiduePhase_eq_bicharacter (d : ℕ) (hd : 3 < d) (m k u₁ u₂ : ℤ) :
    Complex.exp (2 * Real.pi * I *
        (-(principalFiveTermLatticeArgument d m k : ℂ) / (principalRoot d : ℂ) ^ 3 +
          principalFiveTermPhase d (u₁ + 1) (principalFiveTermLatticeArgument d u₁ u₂) m
            (principalFiveTermLatticeArgument d m k))) =
      principalDilogBicharacter d (principalFiveTermCharacteristicResidue d m k)
        (principalFiveTermCharacteristicResidue d u₁ u₂) := by
  let ρ : ℂ := principalRoot d
  let ε : ℂ := ρ ^ 3
  let c : ℂ := (d : ℂ) * ((d : ℂ) - 2)
  let z : ℂ := principalFiveTermLatticeArgument d m k
  let w : ℝ := principalFiveTermLatticeArgument d u₁ u₂
  let s := principalFiveTermRationalCharacteristic d u₁ u₂
  have hε : ε ≠ 0 := pow_ne_zero 3 (ofReal_principalRoot_ne_zero d hd)
  have hz : z / ε - z = (m : ℂ) * ρ + k := by
    dsimp [z, ε, ρ]
    exact_mod_cast principalFiveTermLatticeArgument_div_sub_self d hd m k
  have halg := FiniteFiveTerm.residuePhase_algebra
    ρ ε c (1 - (d : ℂ)) z (w : ℂ)
    (s 0 : ℂ) (s 1 : ℂ) m k u₁ hε hz
    (rationalCharacteristic_argument_complex d hd u₁ u₂)
    (by
      rw [principalFiveTermRationalCharacteristic_second d hd u₁ u₂]
      ring)
    (by
      simpa [ε, c, ρ, sub_eq_add_neg, add_assoc] using
        congrArg Complex.ofReal (principalRoot_pow_three_eq d hd))
  have hphase : -z / ε + principalFiveTermPhase d (u₁ + 1) w m z =
        (-(k : ℂ) * (s 1 : ℂ) - (m : ℂ) * (s 0 : ℂ)) -
          (k : ℂ) * ((u₁ : ℂ) + 1) := by
    simpa [principalFiveTermPhase, z, w, ε, c, ρ, add_assoc] using halg
  rw [principalFiveTermBicharacter_eq_exp_rational d hd m k u₁ u₂]
  apply exp_two_pi_I_eq_of_sub_intCast _ _ (-(k * (u₁ + 1)))
  change (-z / ε + principalFiveTermPhase d (u₁ + 1) w m z) -
    (((-(k : ℚ)) * s 1 - (m : ℚ) * s 0 : ℚ) : ℂ) = _
  rw [hphase]
  push_cast
  ring
set_option maxHeartbeats 1000000 in
private theorem principalFiveTermKernelResidue_eq_of_values (d : ℕ) (hd : 3 < d)
    (m k u₁ u₂ v₁ v₂ : ℤ) (num den : ℂ)
    (hnum : etaMultiplier (principalA d) *
      principalFaddeevContinued d m 0 (principalFiveTermLatticeArgument d m k) =
        num)
    (hden : etaMultiplier (principalA d) *
      principalFaddeevContinued d (m + v₁) 0
        (principalFiveTermLatticeArgument d (m + v₁) (k + v₂)) =
          den) :
    principalFiveTermKernelResidue d (u₁ + 1) v₁
        (principalFiveTermLatticeArgument d u₁ u₂)
        (principalFiveTermLatticeArgument d v₁ v₂) m
        (principalFiveTermLatticeArgument d m k) =
      (principalRoot d : ℂ) ^ 3 / (2 * Real.pi * I * (1 - (principalRoot d : ℂ) ^ 3)) *
        principalDilogBicharacter d (principalFiveTermCharacteristicResidue d m k)
          (principalFiveTermCharacteristicResidue d u₁ u₂) *
        (num / den) := by
  have hadd : (principalFiveTermLatticeArgument d m k : ℂ) +
      (principalFiveTermLatticeArgument d v₁ v₂ : ℂ) =
      (principalFiveTermLatticeArgument d (m + v₁) (k + v₂) : ℂ) := by
    exact_mod_cast (principalFiveTermLatticeArgument_add d m k v₁ v₂).symm
  have hq : principalFaddeevContinued d m 0
        (principalFiveTermLatticeArgument d m k) /
      principalFaddeevContinued d (m + v₁) 0
        (principalFiveTermLatticeArgument d (m + v₁) (k + v₂)) =
      num / den := by
    calc
      _ = (etaMultiplier (principalA d) * _ : ℂ) /
          (etaMultiplier (principalA d) * _) :=
        (mul_div_mul_left _ _ (etaMultiplier_ne_zero (principalA d))).symm
      _ = _ := by rw [hnum, hden]
  unfold principalFiveTermKernelResidue
  rw [hadd, principalFiveTermResiduePhase_eq_bicharacter d hd m k u₁ u₂, hq]
set_option maxHeartbeats 1000000 in
theorem principalFiveTermKernelResidue_eq_of_types (d : ℕ) (hd : 3 < d)
    (m k u₁ u₂ v₁ v₂ : ℤ) :
    principalFiveTermKernelResidue d (u₁ + 1) v₁
        (principalFiveTermLatticeArgument d u₁ u₂)
        (principalFiveTermLatticeArgument d v₁ v₂) m
        (principalFiveTermLatticeArgument d m k) =
      (principalRoot d : ℂ) ^ 3 / (2 * Real.pi * I * (1 - (principalRoot d : ℂ) ^ 3)) *
        principalDilogBicharacter d (principalFiveTermCharacteristicResidue d m k)
          (principalFiveTermCharacteristicResidue d u₁ u₂) *
        ((if 0 ≤ principalFiveTermLatticeIndex d m k then
            principalDilogE d (principalFiveTermCharacteristicResidue d m k) else
            principalDilogEMinus d (principalFiveTermCharacteristicResidue d m k)) /
          (if 0 ≤ principalFiveTermLatticeIndex d (m + v₁) (k + v₂) then
            principalDilogE d (principalFiveTermCharacteristicResidue d (m + v₁) (k + v₂)) else
            principalDilogEMinus d
              (principalFiveTermCharacteristicResidue d (m + v₁) (k + v₂)))) := by
  apply principalFiveTermKernelResidue_eq_of_values d hd m k u₁ u₂ v₁ v₂
  · simpa using
      (etaMultiplier_mul_principalFaddeevContinued_indices_add
        d hd m k 0)
  · simpa using
      (etaMultiplier_mul_principalFaddeevContinued_indices_add
        d hd (m + v₁) (k + v₂) 0)
end SIC
end
end

section
noncomputable section
open Filter Topology
open scoped MatrixGroups
namespace SIC
set_option maxHeartbeats 1000000 in
private lemma continuousAt_complex_zero_of_re_pos
    (d : ℕ) (tau : ℂ) (hre₀ : 0 < tau.re)
    (hre₁ : 0 < (flt (principalU d : (Matrix (Fin 2) (Fin 2) ℤ)) tau).re)
    (hre₂ : 0 < (flt (principalU d : (Matrix (Fin 2) (Fin 2) ℤ))
      (flt (principalU d : (Matrix (Fin 2) (Fin 2) ℤ)) tau)).re) :
    ContinuousAt (fun z : ℂ => principalFaddeevComplex d 0 0 z tau) 0 := by
  let U : (Matrix (Fin 2) (Fin 2) ℤ) := principalU d
  let tau₁ := flt U tau
  let tau₂ := flt U tau₁
  have h₂ := continuousAt_faddeevS_zero_of_re_pos (by simpa [tau₂, tau₁, U] using hre₂)
  have h₁ := continuousAt_faddeevS_zero_of_re_pos (by simpa [tau₁, U] using hre₁)
  have h₀ := continuousAt_faddeevS_zero_of_re_pos hre₀
  have ha₂ : ContinuousAt (fun z : ℂ => z / tau / tau₁) 0 :=
    continuousAt_id.div_const tau |>.div_const tau₁
  have ha₁ : ContinuousAt (fun z : ℂ => z / tau) 0 :=
    continuousAt_id.div_const tau
  have hf₂ : ContinuousAt (fun z : ℂ => faddeevS (z / tau / tau₁) tau₂) 0 :=
    h₂.comp_of_eq ha₂ (by simp)
  have hf₁ : ContinuousAt (fun z : ℂ => faddeevS (z / tau) tau₁) 0 :=
    h₁.comp_of_eq ha₁ (by simp)
  have heq : (fun z : ℂ => principalFaddeevComplex d 0 0 z tau) =
      ((fun z : ℂ => faddeevS (z / tau / tau₁) tau₂) *
        (fun z : ℂ => faddeevS (z / tau) tau₁)) *
        (fun z : ℂ => faddeevS z tau) := by
    funext z
    simp [principalFaddeevComplex, U, tau₁, tau₂]
  rw [heq]
  exact (hf₂.mul hf₁).mul h₀
set_option maxHeartbeats 1000000 in
theorem eventually_faddeevModularUHPOriginValue_principalA
    (d : ℕ) (hd : 3 < d) :
    ∀ᶠ tau : ℂ in 𝓝[{τ : ℂ | 0 < τ.im}] (principalRoot d : ℂ),
      faddeevModularUHPOriginValue (principalA d) tau =
        principalFaddeevComplex d 0 0 0 tau := by
  have hpos : ∀ᶠ tau : ℂ in 𝓝[{τ : ℂ | 0 < τ.im}] (principalRoot d : ℂ),
      0 < tau.re ∧
        0 < (flt (principalU d : (Matrix (Fin 2) (Fin 2) ℤ)) tau).re ∧
        0 < (flt (principalU d : (Matrix (Fin 2) (Fin 2) ℤ))
          (flt (principalU d : (Matrix (Fin 2) (Fin 2) ℤ)) tau)).re :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds
      (eventually_principalFaddeevPeriods_re_pos d hd)
  filter_upwards [self_mem_nhdsWithin, hpos] with tau htau hpos
  have hproduct : Tendsto (fun z : ℂ => principalFaddeevComplex d 0 0 z tau)
      (𝓝[≠] 0) (𝓝 (principalFaddeevComplex d 0 0 0 tau)) :=
    (continuousAt_complex_zero_of_re_pos
      d tau hpos.1 hpos.2.1 hpos.2.2).tendsto.mono_left nhdsWithin_le_nhds
  exact tendsto_nhds_unique_of_eventuallyEq
    (tendsto_faddeevModularUHP_zero (principalA d) tau htau)
    hproduct
    (faddeevModularUHP_principalA_eventuallyEq_complex
      d 0 0 0 tau htau)
def principalFiveTermClosedFormComplex
    (d : ℕ) (ℓ p : ℤ) (w y τ : ℂ) : ℂ :=
  principalFaddeevComplex d 0 0 0 τ *
    (principalFaddeevComplex d (p + ℓ) 0 (w + y) τ /
      (principalFaddeevComplex d p 0 y τ *
        principalFaddeevComplex d ℓ 1 w τ))
def principalFiveTermClosedForm (d : ℕ) (ℓ p : ℤ) (w y : ℂ) : ℂ :=
  principalFaddeev d 0 0 0 *
    (principalFaddeev d (p + ℓ) 0 (w + y) /
      (principalFaddeev d p 0 y * principalFaddeev d ℓ 1 w))
set_option maxHeartbeats 1000000 in
theorem principalFiveTermClosedForm_eq_etaMultiplier
    (d : ℕ) (hd : 3 < d) (ℓ p : ℤ) (w y : ℂ) :
    principalFiveTermClosedForm d ℓ p w y =
      (Real.sqrt (principalRoot d ^ 3) : ℂ) / etaMultiplier (principalA d) *
        (principalFaddeev d (p + ℓ) 0 (w + y) /
          (principalFaddeev d p 0 y * principalFaddeev d ℓ 1 w)) := by
  simp only [principalFiveTermClosedForm,
    principalFaddeev_zero_eq_etaMultiplier d hd]
set_option maxHeartbeats 1000000 in
theorem principalFiveTermClosedFormComplex_principalRoot
    (d : ℕ) (hd : 3 < d) (ℓ p : ℤ) (w y : ℂ) :
    principalFiveTermClosedFormComplex d ℓ p w y (principalRoot d) =
      principalFiveTermClosedForm d ℓ p w y := by
  simp only [principalFiveTermClosedFormComplex,
    principalFiveTermClosedForm,
    principalFaddeevComplex_principalRoot d hd]
set_option maxHeartbeats 1000000 in
theorem fiveTermClosedFormUHPContinued_principalA
    (d : ℕ) (ℓ p : ℤ) (w y τ : ℂ) (hτ : 0 < τ.im)
    (hscalar : faddeevModularUHPOriginValue (principalA d) τ =
      principalFaddeevComplex d 0 0 0 τ)
    (hyEq : faddeevModularUHP (principalA d) p 0 y τ =
      principalFaddeevComplex d p 0 y τ)
    (hnum : AnalyticAt ℂ
      (fun v => principalFaddeevComplex d (p + ℓ) 0 v τ) (w + y))
    (hyne : principalFaddeevComplex d p 0 y τ ≠ 0)
    (hwne : principalFaddeevComplex d ℓ 1 w τ ≠ 0) :
    fiveTermClosedFormUHPContinued (principalA d) ℓ p y τ w =
      principalFiveTermClosedFormComplex d ℓ p w y τ := by
  let f : ℂ → ℂ := fun v => principalFaddeevComplex d 0 0 0 τ *
    (principalFaddeevComplex d (p + ℓ) 0 (v + y) τ /
      (principalFaddeevComplex d p 0 y τ *
        principalFaddeevComplex d ℓ 1 v τ))
  have hden := analyticAt_principalFaddeevComplex_of_ne_zero
    d ℓ 1 w τ hτ hwne
  have hf : AnalyticAt ℂ f w := by
    change AnalyticAt ℂ
      ((fun _ : ℂ => principalFaddeevComplex d 0 0 0 τ) *
        ((fun v : ℂ => principalFaddeevComplex d (p + ℓ) 0 (v + y) τ) /
          ((fun _ : ℂ => principalFaddeevComplex d p 0 y τ) *
            (fun v : ℂ => principalFaddeevComplex d ℓ 1 v τ)))) w
    simpa only [Function.comp_def] using analyticAt_const.mul
      ((hnum.comp (f := fun v : ℂ => v + y) (by fun_prop)).div
        (analyticAt_const.mul hden) (mul_ne_zero hyne hwne))
  have hnumEq :=
    (faddeevModularUHP_principalA_eventuallyEq_complex
      d (p + ℓ) 0 (w + y) τ hτ).comp_tendsto
        (Filter.map_add_right_nhdsNE (c := y) (a := w)).le
  have hdenEq := faddeevModularUHP_principalA_eventuallyEq_complex
    d ℓ 1 w τ hτ
  have heq : fiveTermClosedFormUHP (principalA d) ℓ p y τ =ᶠ[𝓝[≠] w] f := by
    filter_upwards [hnumEq, hdenEq] with v hvnum hvden
    simp only [Function.comp_def] at hvnum
    simp only [fiveTermClosedFormUHP, f]
    rw [hscalar, hyEq, hvnum, hvden]
  simpa only [f, principalFiveTermClosedFormComplex] using
    fiveTermClosedFormUHPContinued_eq_of_nhdsNE
      (principalA d) ℓ p y τ w hf heq
set_option maxHeartbeats 1000000 in
private lemma continuousAt_complex_period_of_gammaRegular
    (d : ℕ) (hd : 3 < d) (m n : ℤ) (z : ℂ)
    (hz : PrincipalFaddeevGammaRegular d m n z) :
    ContinuousAt (fun τ => principalFaddeevComplex d m n z τ)
      (principalRoot d : ℂ) := by
  have hpair : ContinuousAt (fun τ : ℂ => (z, τ)) (principalRoot d : ℂ) :=
    continuousAt_const.prodMk continuousAt_id
  simpa only [Function.comp_def] using
    (continuousAt_principalFaddeevComplex_of_gammaRegular
      d hd m n z hz).comp (f := fun τ : ℂ => (z, τ)) hpair
set_option maxHeartbeats 1000000 in
private lemma eventually_complex_ne_zero_period
    (d : ℕ) (hd : 3 < d) (m n : ℤ) (z : ℂ)
    (hz : ¬ IsPeriodLatticePoint (principalRoot d) z) :
    ∀ᶠ τ : ℂ in 𝓝 (principalRoot d : ℂ),
      principalFaddeevComplex d m n z τ ≠ 0 := by
  have hpair : Tendsto (fun τ : ℂ => (z, τ))
      (𝓝 (principalRoot d : ℂ)) (𝓝 (z, (principalRoot d : ℂ))) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  simpa only [] using hpair.eventually
    (eventually_principalFaddeevComplex_ne_zero_of_notMem
      d hd m n z hz)
set_option maxHeartbeats 1000000 in
private lemma principalFiveTerm_numerator_gammaRegular
    (d : ℕ) (hd : 3 < d) (ℓ p : ℤ) (w y : ℂ)
    (hwy : ¬ IsPeriodLatticePoint (principalRoot d) (w + y) ∨
      (w + y = 0 ∧ p + ℓ = 0)) :
    PrincipalFaddeevGammaRegular d (p + ℓ) 0 (w + y) := by
  rcases hwy with hwy | ⟨hwy, hpℓ⟩
  · exact principalFaddeevGammaRegular_of_notMem
      d hd (p + ℓ) 0 (w + y) hwy
  · simpa only [hwy, hpℓ] using principalFaddeevGammaRegular_zero d hd
set_option maxHeartbeats 1000000 in
theorem eventually_closedFormUHPContinued_principalA_of_gammaRegular
    (d : ℕ) (hd : 3 < d) (ℓ p : ℤ) (w y : ℝ)
    (hw : ¬ IsPeriodLatticePoint (principalRoot d) (w : ℂ))
    (hy : ¬ IsPeriodLatticePoint (principalRoot d) (y : ℂ))
    (hnum : PrincipalFaddeevGammaRegular d (p + ℓ) 0 ((w : ℂ) + y)) :
    ∀ᶠ τ : ℂ in 𝓝[{τ : ℂ | 0 < τ.im}] (principalRoot d : ℂ),
      fiveTermClosedFormUHPContinued (principalA d) ℓ p y τ w =
        principalFiveTermClosedFormComplex d ℓ p w y τ := by
  have hyEq := eventually_faddeevModularUHP_principalA
    d hd p 0 y hy
  have hnumAnalytic :=
    eventually_analyticAt_principalFaddeevComplex
      d hd (p + ℓ) 0 ((w : ℂ) + y) hnum
  have hyne := eventually_complex_ne_zero_period d hd p 0 y hy
  have hwne := eventually_complex_ne_zero_period d hd ℓ 1 w hw
  have hnum' : ∀ᶠ τ : ℂ in 𝓝[{τ : ℂ | 0 < τ.im}] (principalRoot d : ℂ),
      AnalyticAt ℂ (fun v => principalFaddeevComplex d (p + ℓ) 0 v τ)
        ((w : ℂ) + y) := Filter.Eventually.filter_mono nhdsWithin_le_nhds hnumAnalytic
  have hyne' : ∀ᶠ τ : ℂ in 𝓝[{τ : ℂ | 0 < τ.im}] (principalRoot d : ℂ),
      principalFaddeevComplex d p 0 y τ ≠ 0 :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds hyne
  have hwne' : ∀ᶠ τ : ℂ in 𝓝[{τ : ℂ | 0 < τ.im}] (principalRoot d : ℂ),
      principalFaddeevComplex d ℓ 1 w τ ≠ 0 :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds hwne
  filter_upwards [self_mem_nhdsWithin,
    eventually_faddeevModularUHPOriginValue_principalA d hd,
    hyEq, hnum', hyne', hwne'] with τ hτ hscalar hyEqτ hnumτ hyneτ hwneτ
  exact fiveTermClosedFormUHPContinued_principalA
    d ℓ p w y τ hτ hscalar hyEqτ hnumτ hyneτ hwneτ
set_option maxHeartbeats 1000000 in
theorem continuousAt_principalFiveTermClosedFormComplex
    (d : ℕ) (hd : 3 < d) (ℓ p : ℤ) (w y : ℂ)
    (hw : ¬ IsPeriodLatticePoint (principalRoot d) w)
    (hy : ¬ IsPeriodLatticePoint (principalRoot d) y)
    (hnum : PrincipalFaddeevGammaRegular d (p + ℓ) 0 (w + y)) :
    ContinuousAt (fun τ => principalFiveTermClosedFormComplex d ℓ p w y τ)
      (principalRoot d : ℂ) := by
  have hscalar := continuousAt_complex_period_of_gammaRegular
    d hd 0 0 0 (principalFaddeevGammaRegular_zero d hd)
  have hnumCont := continuousAt_complex_period_of_gammaRegular
    d hd (p + ℓ) 0 (w + y) hnum
  have hycont := continuousAt_complex_period_of_gammaRegular
    d hd p 0 y (principalFaddeevGammaRegular_of_notMem d hd p 0 y hy)
  have hwcont := continuousAt_complex_period_of_gammaRegular
    d hd ℓ 1 w (principalFaddeevGammaRegular_of_notMem d hd ℓ 1 w hw)
  have hyne : principalFaddeevComplex d p 0 y (principalRoot d) ≠ 0 := by
    rw [principalFaddeevComplex_principalRoot d hd]
    exact principalFaddeev_ne_zero_of_notMem d hd p 0 y hy
  have hwne : principalFaddeevComplex d ℓ 1 w (principalRoot d) ≠ 0 := by
    rw [principalFaddeevComplex_principalRoot d hd]
    exact principalFaddeev_ne_zero_of_notMem d hd ℓ 1 w hw
  unfold principalFiveTermClosedFormComplex
  exact hscalar.mul (hnumCont.div (hycont.mul hwcont) (mul_ne_zero hyne hwne))
set_option maxHeartbeats 1000000 in
theorem tendsto_closedFormUHPContinued_principalA_of_gammaRegular
    (d : ℕ) (hd : 3 < d) (ℓ p : ℤ) (w y : ℝ)
    (hw : ¬ IsPeriodLatticePoint (principalRoot d) (w : ℂ))
    (hy : ¬ IsPeriodLatticePoint (principalRoot d) (y : ℂ))
    (hnum : PrincipalFaddeevGammaRegular d (p + ℓ) 0 ((w : ℂ) + y)) :
    Tendsto (fun τ : ℂ =>
      fiveTermClosedFormUHPContinued (principalA d) ℓ p y τ w)
      (𝓝[{τ : ℂ | 0 < τ.im}] (principalRoot d : ℂ))
      (𝓝 (principalFiveTermClosedForm d ℓ p w y)) := by
  have hcomplex : Tendsto
      (fun τ : ℂ => principalFiveTermClosedFormComplex d ℓ p w y τ)
      (𝓝[{τ : ℂ | 0 < τ.im}] (principalRoot d : ℂ))
      (𝓝 (principalFiveTermClosedFormComplex d ℓ p w y (principalRoot d))) :=
    (continuousAt_principalFiveTermClosedFormComplex
      d hd ℓ p w y hw hy hnum).tendsto.mono_left nhdsWithin_le_nhds
  have hlimit : Tendsto
      (fun τ : ℂ => principalFiveTermClosedFormComplex d ℓ p w y τ)
      (𝓝[{τ : ℂ | 0 < τ.im}] (principalRoot d : ℂ))
      (𝓝 (principalFiveTermClosedForm d ℓ p w y)) := by
    simpa only [principalFiveTermClosedFormComplex_principalRoot d hd] using hcomplex
  exact hlimit.congr'
    ((eventually_closedFormUHPContinued_principalA_of_gammaRegular
      d hd ℓ p w y hw hy hnum).mono fun _ h => h.symm)
set_option maxHeartbeats 1000000 in
theorem tendsto_closedFormUHPContinued_principalA
    (d : ℕ) (hd : 3 < d) (ℓ p : ℤ) (w y : ℝ)
    (hw : ¬ IsPeriodLatticePoint (principalRoot d) (w : ℂ))
    (hy : ¬ IsPeriodLatticePoint (principalRoot d) (y : ℂ))
    (hwy : ¬ IsPeriodLatticePoint (principalRoot d) ((w : ℂ) + y) ∨
      ((w : ℂ) + y = 0 ∧ p + ℓ = 0)) :
    Tendsto (fun τ : ℂ =>
      fiveTermClosedFormUHPContinued (principalA d) ℓ p y τ w)
      (𝓝[{τ : ℂ | 0 < τ.im}] (principalRoot d : ℂ))
      (𝓝 (principalFiveTermClosedForm d ℓ p w y)) :=
  tendsto_closedFormUHPContinued_principalA_of_gammaRegular
    d hd ℓ p w y hw hy
      (principalFiveTerm_numerator_gammaRegular d hd ℓ p w y hwy)
set_option maxHeartbeats 1000000 in
theorem tendsto_closedFormUHPContinued_principalA_zero_left
    (d : ℕ) (hd : 3 < d) (p : ℤ) (y : ℝ)
    (hy : ¬ IsPeriodLatticePoint (principalRoot d) (y : ℂ)) :
    Tendsto (fun τ : ℂ =>
      fiveTermClosedFormUHPContinued (principalA d) 1 p y τ 0)
      (𝓝[{τ : ℂ | 0 < τ.im}] (principalRoot d : ℂ))
      (𝓝 ((principalRoot d : ℂ) ^ 3 *
        principalFaddeev d (p + 1) 0 y / principalFaddeev d p 0 y)) := by
  have hyint : ∀ n : ℤ, y ≠ n := by
    intro n hyn
    apply hy
    exact ⟨n, 0, by simp [hyn]⟩
  have heq : ∀ᶠ τ : ℂ in 𝓝[{τ : ℂ | 0 < τ.im}] (principalRoot d : ℂ),
      fiveTermClosedFormUHPContinued (principalA d) 1 p y τ 0 =
        fltDenominator (principalA d : (Matrix (Fin 2) (Fin 2) ℤ)) τ *
          principalFaddeevComplex d (p + 1) 0 y τ /
            principalFaddeevComplex d p 0 y τ := by
    filter_upwards [self_mem_nhdsWithin,
      eventually_faddeevModularUHP_principalA
        d hd (p + 1) 0 y hy,
      eventually_faddeevModularUHP_principalA
        d hd p 0 y hy] with τ hτ hnum hden
    rw [fiveTermClosedFormUHPContinued_zero_left (principalA d) p y τ hτ
      (not_isPeriodLatticePoint_ofReal τ hτ.ne' y hyint), hnum, hden]
  have hpair : ContinuousAt (fun τ : ℂ => ((y : ℂ), τ))
      (principalRoot d : ℂ) := continuousAt_const.prodMk continuousAt_id
  have hnum : Tendsto
      (fun τ : ℂ => principalFaddeevComplex d (p + 1) 0 y τ)
      (𝓝[{τ : ℂ | 0 < τ.im}] (principalRoot d : ℂ))
      (𝓝 (principalFaddeevComplex d (p + 1) 0 y (principalRoot d))) := by
    exact ((continuousAt_principalFaddeevComplex_of_notMem
      d hd (p + 1) 0 y hy).comp hpair).tendsto.mono_left nhdsWithin_le_nhds
  have hden : Tendsto
      (fun τ : ℂ => principalFaddeevComplex d p 0 y τ)
      (𝓝[{τ : ℂ | 0 < τ.im}] (principalRoot d : ℂ))
      (𝓝 (principalFaddeevComplex d p 0 y (principalRoot d))) := by
    exact ((continuousAt_principalFaddeevComplex_of_notMem
      d hd p 0 y hy).comp hpair).tendsto.mono_left nhdsWithin_le_nhds
  have hdenne : principalFaddeevComplex d p 0 y (principalRoot d) ≠ 0 := by
    rw [principalFaddeevComplex_principalRoot d hd]
    exact principalFaddeev_ne_zero_of_notMem d hd p 0 y hy
  have hscalar : Tendsto
      (fun τ : ℂ => fltDenominator (principalA d : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
      (𝓝[{τ : ℂ | 0 < τ.im}] (principalRoot d : ℂ))
      (𝓝 (fltDenominator (principalA d : (Matrix (Fin 2) (Fin 2) ℤ)) (principalRoot d : ℂ))) :=
    (fltDenominator_tendsto _ tendsto_id).mono_left nhdsWithin_le_nhds
  have hlimit := (hscalar.mul hnum).div hden hdenne
  simpa only [fltDenominator_principalA_principalRoot_complex d hd,
    principalFaddeevComplex_principalRoot d hd] using
    hlimit.congr' (heq.mono fun _ h => h.symm)
end SIC
end
end
