import Conjectures.QuantumProblems.SicAllDimensions.P028
import Conjectures.QuantumProblems.SicAllDimensions.P029
import Conjectures.QuantumProblems.SicAllDimensions.P072

/- Upstream marozols SIC-existence commit 91e3a438beb8dd4f580fd56195479981f0db49bd Apache-2.0 -/

section
noncomputable section
open scoped MatrixGroups
namespace SIC
set_option maxHeartbeats 1000000 in
private lemma principalFiveTermUpperParameter_re_principalRoot
    (d : ℕ) (hd : 3 < d) (ℓ : ℤ) (w : ℝ) :
    (((((principalA d) 1 0 : ℤ) : ℂ) * (w : ℂ) /
      fltDenominator (principalA d : (Matrix (Fin 2) (Fin 2) ℤ)) (principalRoot d : ℂ) + ℓ)).re =
        principalFiveTermUpperRate d ℓ w := by
  rw [fltDenominator_principalA_principalRoot_complex d hd]
  simp [principalFiveTermUpperRate, coe_principalA, ← Complex.ofReal_pow]
set_option maxHeartbeats 1000000 in
private lemma principalFiveTermLowerParameter_re_principalRoot
    (d : ℕ) (hd : 3 < d) (ℓ p : ℤ) (w y : ℝ) :
    (((((principalA d) 1 0 : ℤ) : ℂ) * ((w : ℂ) + y) /
      fltDenominator (principalA d : (Matrix (Fin 2) (Fin 2) ℤ)) (principalRoot d : ℂ) + ℓ + p - 1)).re =
        principalFiveTermLowerRate d ℓ p w y := by
  rw [fltDenominator_principalA_principalRoot_complex d hd]
  simp [principalFiveTermLowerRate, coe_principalA, ← Complex.ofReal_pow]
set_option maxHeartbeats 1000000 in
theorem mem_fiveTermParameterStrip_principalRoot
    (d : ℕ) (hd : 3 < d) (ℓ p : ℤ) (w y : ℝ) :
    (w : ℂ) ∈ fiveTermParameterStrip (principalA d) ℓ p y (principalRoot d) ↔
      0 < principalFiveTermUpperRate d ℓ w ∧
        principalFiveTermLowerRate d ℓ p w y < 0 := by
  rw [mem_fiveTermParameterStrip,
    principalFiveTermUpperParameter_re_principalRoot d hd,
    principalFiveTermLowerParameter_re_principalRoot d hd]
end SIC
end
end

section
noncomputable section
open Complex
namespace SIC
def principalFiveTermLatticeArgument (d : ℕ) (u₁ u₂ : ℤ) : ℝ :=
  ((u₁ : ℝ) * principalRoot d + u₂) / ((principalRoot d ^ 3)⁻¹ - 1)
def principalFiveTermLatticeIndex (d : ℕ) (u₁ u₂ : ℤ) : ℤ :=
  u₁ + ((d : ℤ) - 2) * u₂
def principalFiveTermUpperIndexBound (d : ℕ) : ℤ :=
  (d : ℤ) * ((d : ℤ) - 3)
set_option maxHeartbeats 1000000 in
theorem principalFiveTermUpperIndexBound_pos (d : ℕ) (hd : 3 < d) :
    0 < principalFiveTermUpperIndexBound d := by
  simp only [principalFiveTermUpperIndexBound]
  exact mul_pos (by omega) (by omega)
def principalFiveTermLatticeRate (d : ℕ) (u₁ u₂ : ℤ) : ℝ :=
  ((d : ℝ) * u₁ + (d : ℝ) * ((d : ℝ) - 2) * u₂) /
    (principalRoot d ^ 3 - 1)
set_option maxHeartbeats 1000000 in
@[simp]
theorem principalFiveTermLatticeIndex_add (d : ℕ) (u₁ u₂ v₁ v₂ : ℤ) :
    principalFiveTermLatticeIndex d (u₁ + v₁) (u₂ + v₂) =
      principalFiveTermLatticeIndex d u₁ u₂ +
        principalFiveTermLatticeIndex d v₁ v₂ := by
  simp only [principalFiveTermLatticeIndex]
  ring
set_option maxHeartbeats 1000000 in
theorem principalFiveTermLatticeRate_eq_index (d : ℕ) (u₁ u₂ : ℤ) :
    principalFiveTermLatticeRate d u₁ u₂ =
      (d : ℝ) * (principalFiveTermLatticeIndex d u₁ u₂ : ℝ) /
        (principalRoot d ^ 3 - 1) := by
  simp only [principalFiveTermLatticeRate, principalFiveTermLatticeIndex]
  push_cast
  ring
set_option maxHeartbeats 1000000 in
private lemma principalRoot_pow_three_inv_bounds (d : ℕ) (hd : 3 < d) :
    0 < (principalRoot d ^ 3)⁻¹ ∧ (principalRoot d ^ 3)⁻¹ < 1 := by
  have hε : 1 < principalRoot d ^ 3 := one_lt_principalRoot_pow_three d hd
  exact ⟨inv_pos.mpr (lt_trans zero_lt_one hε),
    (inv_lt_one₀ (lt_trans zero_lt_one hε)).2 hε⟩
set_option maxHeartbeats 1000000 in
private lemma principalRoot_pow_three_sub_one_bounds (d : ℕ) (hd : 3 < d) :
    (d : ℝ) ^ 2 * ((d : ℝ) - 3) < principalRoot d ^ 3 - 1 ∧
      principalRoot d ^ 3 - 1 < (d : ℝ) ^ 2 * ((d : ℝ) - 3) + 1 := by
  have hsum := principalJacobiFactor_add_inv d hd
  rw [principalJacobiFactor_eq_principalRoot_pow_three d hd] at hsum
  obtain ⟨hinvpos, hinvlt⟩ := principalRoot_pow_three_inv_bounds d hd
  constructor <;> nlinarith
set_option maxHeartbeats 1000000 in
private lemma principalFiveTermLatticeArgument_eq (d : ℕ) (hd : 3 < d) (u₁ u₂ : ℤ) :
    principalFiveTermLatticeArgument d u₁ u₂ =
      -(principalRoot d ^ 3 * ((u₁ : ℝ) * principalRoot d + u₂)) /
        (principalRoot d ^ 3 - 1) := by
  have hε0 : principalRoot d ^ 3 ≠ 0 :=
    ne_of_gt (lt_trans zero_lt_one (one_lt_principalRoot_pow_three d hd))
  have hε1 : principalRoot d ^ 3 - 1 ≠ 0 :=
    ne_of_gt (sub_pos.mpr (one_lt_principalRoot_pow_three d hd))
  have hinv : (principalRoot d ^ 3)⁻¹ - 1 =
      -(principalRoot d ^ 3 - 1) / principalRoot d ^ 3 := by
    calc
      (principalRoot d ^ 3)⁻¹ - 1 =
          (1 - principalRoot d ^ 3) / (principalRoot d ^ 3 * 1) := by
        simpa using inv_sub_inv hε0 one_ne_zero
      _ = _ := by ring
  simp only [principalFiveTermLatticeArgument]
  rw [hinv]
  field_simp [hε0, hε1]
set_option maxHeartbeats 1000000 in
theorem principalFiveTermLatticeArgument_baseRate
    (d : ℕ) (hd : 3 < d) (u₁ u₂ : ℤ) :
    (d : ℝ) * ((d : ℝ) - 2) * principalFiveTermLatticeArgument d u₁ u₂ /
        principalRoot d ^ 3 + u₁ =
      -principalFiveTermLatticeRate d u₁ u₂ := by
  have hε : 1 < principalRoot d ^ 3 := one_lt_principalRoot_pow_three d hd
  have hρ0 : principalRoot d ≠ 0 := (principalRoot_pos d hd).ne'
  have hε0 : principalRoot d ^ 3 ≠ 0 := ne_of_gt (lt_trans zero_lt_one hε)
  have hε1 : principalRoot d ^ 3 - 1 ≠ 0 := ne_of_gt (sub_pos.mpr hε)
  have hc := principalRoot_pow_three_eq d hd
  rw [principalFiveTermLatticeArgument_eq d hd]
  simp only [principalFiveTermLatticeRate]
  field_simp [hρ0, hε0, hε1]
  linear_combination (u₁ : ℝ) * hc
set_option maxHeartbeats 1000000 in
theorem principalFiveTermUpperRate_latticeArgument
    (d : ℕ) (hd : 3 < d) (u₁ u₂ : ℤ) :
    principalFiveTermUpperRate d (u₁ + 1)
        (principalFiveTermLatticeArgument d u₁ u₂) =
      1 - principalFiveTermLatticeRate d u₁ u₂ := by
  have h := principalFiveTermLatticeArgument_baseRate d hd u₁ u₂
  simp only [principalFiveTermUpperRate]
  push_cast
  linarith
set_option maxHeartbeats 1000000 in
theorem principalFiveTermLowerRate_latticeArgument
    (d : ℕ) (hd : 3 < d) (u₁ u₂ v₁ v₂ : ℤ) :
    principalFiveTermLowerRate d (u₁ + 1) v₁
        (principalFiveTermLatticeArgument d u₁ u₂)
        (principalFiveTermLatticeArgument d v₁ v₂) =
      -(principalFiveTermLatticeRate d u₁ u₂ +
        principalFiveTermLatticeRate d v₁ v₂) := by
  have hu := principalFiveTermLatticeArgument_baseRate d hd u₁ u₂
  have hv := principalFiveTermLatticeArgument_baseRate d hd v₁ v₂
  simp only [principalFiveTermLowerRate]
  push_cast
  linear_combination hu + hv
set_option maxHeartbeats 1000000 in
theorem principalFiveTermLatticeRate_lt_one_iff
    (d : ℕ) (hd : 3 < d) (u₁ u₂ : ℤ) :
    principalFiveTermLatticeRate d u₁ u₂ < 1 ↔
      principalFiveTermLatticeIndex d u₁ u₂ ≤ principalFiveTermUpperIndexBound d := by
  have hden : 0 < principalRoot d ^ 3 - 1 :=
    sub_pos.mpr (one_lt_principalRoot_pow_three d hd)
  have hdreal : 0 ≤ (d : ℝ) := Nat.cast_nonneg d
  have hdthree : (3 : ℝ) < d := by exact_mod_cast hd
  obtain ⟨hlower, hupper⟩ := principalRoot_pow_three_sub_one_bounds d hd
  rw [principalFiveTermLatticeRate_eq_index, div_lt_one hden]
  constructor
  · intro hrate
    by_contra hle
    have hstepInt : principalFiveTermUpperIndexBound d + 1 ≤
        principalFiveTermLatticeIndex d u₁ u₂ := by omega
    have hstep : (principalFiveTermUpperIndexBound d : ℝ) + 1 ≤
        (principalFiveTermLatticeIndex d u₁ u₂ : ℝ) := by exact_mod_cast hstepInt
    have hmul := mul_le_mul_of_nonneg_left hstep hdreal
    simp only [principalFiveTermUpperIndexBound, Int.cast_mul, Int.cast_natCast,
      Int.cast_sub, Int.cast_ofNat] at hmul
    nlinarith
  · intro hindex
    have hindexReal : (principalFiveTermLatticeIndex d u₁ u₂ : ℝ) ≤
        (principalFiveTermUpperIndexBound d : ℝ) := by exact_mod_cast hindex
    have hmul := mul_le_mul_of_nonneg_left hindexReal hdreal
    simp only [principalFiveTermUpperIndexBound, Int.cast_mul, Int.cast_natCast,
      Int.cast_sub, Int.cast_ofNat] at hmul
    nlinarith
set_option maxHeartbeats 1000000 in
theorem principalFiveTermLatticeRate_lt_one_sub_inv_iff
    (d : ℕ) (hd : 3 < d) (u₁ u₂ : ℤ) :
    principalFiveTermLatticeRate d u₁ u₂ < 1 - (principalRoot d ^ 3)⁻¹ ↔
      principalFiveTermLatticeIndex d u₁ u₂ < principalFiveTermUpperIndexBound d := by
  have hε : 1 < principalRoot d ^ 3 := one_lt_principalRoot_pow_three d hd
  have hε0 : principalRoot d ^ 3 ≠ 0 := ne_of_gt (zero_lt_one.trans hε)
  have hden : 0 < principalRoot d ^ 3 - 1 := sub_pos.mpr hε
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (lt_trans (by norm_num) hd)
  have hsum := principalJacobiFactor_add_inv d hd
  rw [principalJacobiFactor_eq_principalRoot_pow_three d hd] at hsum
  have hfactor : (1 - (principalRoot d ^ 3)⁻¹) * (principalRoot d ^ 3 - 1) =
      (d : ℝ) * (principalFiveTermUpperIndexBound d : ℝ) := by
    have hunit : principalRoot d ^ 3 * (principalRoot d ^ 3)⁻¹ = 1 :=
      mul_inv_cancel₀ hε0
    simp only [principalFiveTermUpperIndexBound, Int.cast_mul, Int.cast_natCast,
      Int.cast_sub, Int.cast_ofNat]
    nlinarith
  rw [principalFiveTermLatticeRate_eq_index, div_lt_iff₀ hden, hfactor]
  constructor
  · intro h
    exact_mod_cast lt_of_mul_lt_mul_left h hdpos.le
  · intro h
    exact mul_lt_mul_of_pos_left (by exact_mod_cast h) hdpos
set_option maxHeartbeats 1000000 in
theorem principalFiveTermLatticeRates_add_pos_iff
    (d : ℕ) (hd : 3 < d) (u₁ u₂ v₁ v₂ : ℤ) :
    0 < principalFiveTermLatticeRate d u₁ u₂ +
        principalFiveTermLatticeRate d v₁ v₂ ↔
      0 < principalFiveTermLatticeIndex d u₁ u₂ +
        principalFiveTermLatticeIndex d v₁ v₂ := by
  have hdpos : 0 < (d : ℝ) := by exact_mod_cast (lt_trans (by norm_num) hd)
  have hden : 0 < principalRoot d ^ 3 - 1 :=
    sub_pos.mpr (one_lt_principalRoot_pow_three d hd)
  have hfactor : 0 < (d : ℝ) / (principalRoot d ^ 3 - 1) := div_pos hdpos hden
  rw [principalFiveTermLatticeRate_eq_index, principalFiveTermLatticeRate_eq_index]
  have heq :
      (d : ℝ) * (principalFiveTermLatticeIndex d u₁ u₂ : ℝ) /
          (principalRoot d ^ 3 - 1) +
        (d : ℝ) * (principalFiveTermLatticeIndex d v₁ v₂ : ℝ) /
          (principalRoot d ^ 3 - 1) =
      ((d : ℝ) / (principalRoot d ^ 3 - 1)) *
        ((principalFiveTermLatticeIndex d u₁ u₂ +
          principalFiveTermLatticeIndex d v₁ v₂ : ℤ) : ℝ) := by
    push_cast
    ring
  rw [heq]
  constructor
  · intro h
    have hcast : 0 < ((principalFiveTermLatticeIndex d u₁ u₂ +
        principalFiveTermLatticeIndex d v₁ v₂ : ℤ) : ℝ) :=
      pos_of_mul_pos_left (by simpa [mul_comm] using h) hfactor.le
    exact_mod_cast hcast
  · intro h
    have hcast : 0 < ((principalFiveTermLatticeIndex d u₁ u₂ +
        principalFiveTermLatticeIndex d v₁ v₂ : ℤ) : ℝ) := by exact_mod_cast h
    exact mul_pos hfactor hcast
set_option maxHeartbeats 1000000 in
theorem principalFiveTermLatticeArgument_div_sub_self
    (d : ℕ) (hd : 3 < d) (u₁ u₂ : ℤ) :
    principalFiveTermLatticeArgument d u₁ u₂ / principalRoot d ^ 3 -
        principalFiveTermLatticeArgument d u₁ u₂ =
      (u₁ : ℝ) * principalRoot d + u₂ := by
  have hε : 1 < principalRoot d ^ 3 := one_lt_principalRoot_pow_three d hd
  have hinv : (principalRoot d ^ 3)⁻¹ < 1 :=
    (inv_lt_one₀ (lt_trans zero_lt_one hε)).2 hε
  have hne : (principalRoot d ^ 3)⁻¹ - 1 ≠ 0 := ne_of_lt (sub_neg.mpr hinv)
  rw [principalFiveTermLatticeArgument, div_eq_mul_inv]
  calc
    (((u₁ : ℝ) * principalRoot d + u₂) / ((principalRoot d ^ 3)⁻¹ - 1)) *
          (principalRoot d ^ 3)⁻¹ -
        ((u₁ : ℝ) * principalRoot d + u₂) / ((principalRoot d ^ 3)⁻¹ - 1) =
        (((u₁ : ℝ) * principalRoot d + u₂) / ((principalRoot d ^ 3)⁻¹ - 1)) *
          ((principalRoot d ^ 3)⁻¹ - 1) := by ring
    _ = _ := div_mul_cancel₀ _ hne
set_option maxHeartbeats 1000000 in
theorem principalFiveTermLatticeArgument_exp_lower
    (d : ℕ) (hd : 3 < d) (u₁ u₂ : ℤ) :
    Complex.exp (2 * Real.pi * I *
        ((u₁ : ℂ) * (principalRoot d : ℂ) +
          (principalFiveTermLatticeArgument d u₁ u₂ : ℂ))) =
      Complex.exp (2 * Real.pi * I *
        ((principalFiveTermLatticeArgument d u₁ u₂ : ℂ) /
          (principalRoot d : ℂ) ^ 3)) := by
  apply exp_two_pi_I_eq_of_sub_intCast _ _ (-u₂)
  have h := principalFiveTermLatticeArgument_div_sub_self d hd u₁ u₂
  have hc :
      (principalFiveTermLatticeArgument d u₁ u₂ : ℂ) /
          (principalRoot d : ℂ) ^ 3 -
          (principalFiveTermLatticeArgument d u₁ u₂ : ℂ) =
        (u₁ : ℂ) * (principalRoot d : ℂ) + u₂ := by
    exact_mod_cast h
  push_cast
  linear_combination -hc
end SIC
end
end

section
noncomputable section
open Filter Topology
open scoped MatrixGroups
namespace SIC
def principalFaddeevComplex (d : ℕ) (m n : ℤ) (z τ : ℂ) : ℂ :=
  let τ₁ := flt (principalU d : (Matrix (Fin 2) (Fin 2) ℤ)) τ
  let τ₂ := flt (principalU d : (Matrix (Fin 2) (Fin 2) ℤ)) τ₁
  faddeevS (z / τ / τ₁ - n) τ₂ *
    faddeevS (z / τ) τ₁ * faddeevS (z + m * τ) τ
structure PrincipalFaddeevPeriodsSlitPlane (d : ℕ) (τ : ℂ) : Prop where
  base : τ ∈ Complex.slitPlane
  once : flt (principalU d : (Matrix (Fin 2) (Fin 2) ℤ)) τ ∈ Complex.slitPlane
  twice : flt (principalU d : (Matrix (Fin 2) (Fin 2) ℤ))
    (flt (principalU d : (Matrix (Fin 2) (Fin 2) ℤ)) τ) ∈ Complex.slitPlane
structure PrincipalFaddeevComplexGammaRegular
    (d : ℕ) (m n : ℤ) (z τ : ℂ) : Prop where
  first : barnesDoubleGammaInv
    (flt (principalU d : (Matrix (Fin 2) (Fin 2) ℤ)) (flt (principalU d : (Matrix (Fin 2) (Fin 2) ℤ)) τ) -
      (z / τ / flt (principalU d : (Matrix (Fin 2) (Fin 2) ℤ)) τ - n)) 1
    (flt (principalU d : (Matrix (Fin 2) (Fin 2) ℤ)) (flt (principalU d : (Matrix (Fin 2) (Fin 2) ℤ)) τ)) ≠ 0
  middle : barnesDoubleGammaInv
    (flt (principalU d : (Matrix (Fin 2) (Fin 2) ℤ)) τ - z / τ) 1
    (flt (principalU d : (Matrix (Fin 2) (Fin 2) ℤ)) τ) ≠ 0
  last : barnesDoubleGammaInv (τ - (z + m * τ)) 1 τ ≠ 0
set_option maxHeartbeats 1000000 in
theorem principalFaddeevComplex_principalRoot (d : ℕ) (hd : 3 < d)
    (m n : ℤ) (z : ℂ) :
    principalFaddeevComplex d m n z (principalRoot d) =
      principalFaddeev d m n z := by
  have hρ := ofReal_principalRoot_ne_zero d hd
  have hdiv : z / (principalRoot d : ℂ) / (principalRoot d : ℂ) =
      z / (principalRoot d : ℂ) ^ 2 := by field_simp [hρ]
  simp only [principalFaddeevComplex, principalFaddeev,
    flt_principalU_principalRoot_complex d hd, hdiv]
set_option maxHeartbeats 1000000 in
theorem principalFaddeevPeriodsSlitPlane_of_im_pos (d : ℕ) {τ : ℂ} (hτ : 0 < τ.im) :
    PrincipalFaddeevPeriodsSlitPlane d τ := by
  have honce : 0 < (flt (principalU d : (Matrix (Fin 2) (Fin 2) ℤ)) τ).im :=
    flt_im_pos (principalU d) hτ
  have htwice : 0 < (flt (principalU d : (Matrix (Fin 2) (Fin 2) ℤ))
      (flt (principalU d : (Matrix (Fin 2) (Fin 2) ℤ)) τ)).im := flt_im_pos (principalU d) honce
  exact ⟨Complex.mem_slitPlane_iff.mpr (Or.inr hτ.ne'),
    Complex.mem_slitPlane_iff.mpr (Or.inr honce.ne'),
    Complex.mem_slitPlane_iff.mpr (Or.inr htwice.ne')⟩
set_option maxHeartbeats 1000000 in
theorem principalFaddeevComplexGammaRegular_of_ne_zero
    (d : ℕ) (m n : ℤ) (z τ : ℂ)
    (hz : principalFaddeevComplex d m n z τ ≠ 0) :
    PrincipalFaddeevComplexGammaRegular d m n z τ := by
  rw [principalFaddeevComplex] at hz
  rcases mul_ne_zero_iff.mp hz with ⟨hfirstMiddle, hlast⟩
  rcases mul_ne_zero_iff.mp hfirstMiddle with ⟨hfirst, hmiddle⟩
  exact ⟨faddeevS_denominator_ne_zero_of_ne_zero hfirst,
    faddeevS_denominator_ne_zero_of_ne_zero hmiddle,
    faddeevS_denominator_ne_zero_of_ne_zero hlast⟩
set_option maxHeartbeats 1000000 in
private lemma continuousAt_principalU_period (d : ℕ) (hd : 3 < d) :
    ContinuousAt (fun τ : ℂ => flt (principalU d : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
      (principalRoot d : ℂ) := by
  have hρ : (principalRoot d : ℂ) ≠ 0 := ofReal_principalRoot_ne_zero d hd
  have hc : ContinuousAt (fun τ : ℂ => (((d : ℂ) - 1) * τ - 1) / τ)
      (principalRoot d : ℂ) :=
    ((continuousAt_const.mul continuousAt_id).sub continuousAt_const).div
      continuousAt_id hρ
  simpa [flt, coe_principalU, sub_eq_add_neg] using hc
set_option maxHeartbeats 1000000 in
lemma continuousAt_principalU_periods (d : ℕ) (hd : 3 < d) :
    ContinuousAt (fun τ : ℂ => flt (principalU d : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
        (principalRoot d : ℂ) ∧
      ContinuousAt (fun τ : ℂ =>
        flt (principalU d : (Matrix (Fin 2) (Fin 2) ℤ)) (flt (principalU d : (Matrix (Fin 2) (Fin 2) ℤ)) τ))
        (principalRoot d : ℂ) := by
  let U : (Matrix (Fin 2) (Fin 2) ℤ) := principalU d
  let ρ : ℂ := principalRoot d
  have hperiod : ContinuousAt (flt U) ρ := continuousAt_principalU_period d hd
  have houter : ContinuousAt (flt U) (flt U ρ) := by
    rw [flt_principalU_principalRoot_complex d hd]
    exact hperiod
  have hperiod₂ : ContinuousAt (fun τ : ℂ => flt U (flt U τ)) ρ :=
    houter.comp (f := flt U) hperiod
  exact ⟨hperiod, hperiod₂⟩
set_option maxHeartbeats 1000000 in
lemma eventually_principalFaddeevPeriods_re_pos (d : ℕ) (hd : 3 < d) :
    ∀ᶠ τ : ℂ in 𝓝 (principalRoot d : ℂ),
      0 < τ.re ∧
        0 < (flt (principalU d : (Matrix (Fin 2) (Fin 2) ℤ)) τ).re ∧
        0 < (flt (principalU d : (Matrix (Fin 2) (Fin 2) ℤ))
          (flt (principalU d : (Matrix (Fin 2) (Fin 2) ℤ)) τ)).re := by
  let ρ : ℂ := principalRoot d
  let l : Filter ℂ := 𝓝 ρ
  have hbase : Tendsto (fun τ : ℂ => τ) l (𝓝 ρ) := tendsto_id
  have hρ : 0 < ρ.re := by simpa [ρ] using principalRoot_pos d hd
  have hperiods := continuousAt_principalU_periods d hd
  have hperiod₁ : Tendsto (fun τ : ℂ => flt (principalU d : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
      l (𝓝 ρ) := by
    simpa only [Function.comp_def, ρ, flt_principalU_principalRoot_complex d hd] using
      hperiods.1.tendsto
  have hperiod₂ : Tendsto (fun τ : ℂ => flt (principalU d : (Matrix (Fin 2) (Fin 2) ℤ))
      (flt (principalU d : (Matrix (Fin 2) (Fin 2) ℤ)) τ)) l (𝓝 ρ) := by
    simpa only [Function.comp_def, ρ, flt_principalU_principalRoot_complex d hd] using
      hperiods.2.tendsto
  have h₀ := (Complex.continuous_re.continuousAt.tendsto.comp hbase).eventually_const_lt hρ
  have h₁ := (Complex.continuous_re.continuousAt.tendsto.comp hperiod₁).eventually_const_lt hρ
  have h₂ := (Complex.continuous_re.continuousAt.tendsto.comp hperiod₂).eventually_const_lt hρ
  exact h₀.and (h₁.and h₂)
set_option maxHeartbeats 1000000 in
theorem eventually_principalFaddeevPeriodsSlitPlane (d : ℕ) (hd : 3 < d) :
    ∀ᶠ τ : ℂ in 𝓝 (principalRoot d : ℂ), PrincipalFaddeevPeriodsSlitPlane d τ := by
  filter_upwards [eventually_principalFaddeevPeriods_re_pos d hd] with τ hτ
  exact ⟨Complex.mem_slitPlane_iff.mpr (Or.inl hτ.1),
    Complex.mem_slitPlane_iff.mpr (Or.inl hτ.2.1),
    Complex.mem_slitPlane_iff.mpr (Or.inl hτ.2.2)⟩
set_option maxHeartbeats 1000000 in
lemma eventually_principalU_periods_ne_zero (d : ℕ) (hd : 3 < d) :
    ∀ᶠ τ : ℂ in 𝓝 (principalRoot d : ℂ),
      τ ≠ 0 ∧ flt (principalU d : (Matrix (Fin 2) (Fin 2) ℤ)) τ ≠ 0 ∧
        flt (principalU d : (Matrix (Fin 2) (Fin 2) ℤ))
          (flt (principalU d : (Matrix (Fin 2) (Fin 2) ℤ)) τ) ≠ 0 := by
  filter_upwards [eventually_principalFaddeevPeriods_re_pos d hd] with τ hτ
  refine ⟨?_, ?_, ?_⟩
  · apply ne_of_apply_ne Complex.re
    simpa using ne_of_gt hτ.1
  · apply ne_of_apply_ne Complex.re
    simpa using ne_of_gt hτ.2.1
  · apply ne_of_apply_ne Complex.re
    simpa using ne_of_gt hτ.2.2
set_option maxHeartbeats 1000000 in
lemma exists_principalU_periods_ne_zero (d : ℕ) (hd : 3 < d) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ τ : ℂ, ‖τ - (principalRoot d : ℂ)‖ ≤ ε →
      τ ≠ 0 ∧ flt (principalU d : (Matrix (Fin 2) (Fin 2) ℤ)) τ ≠ 0 ∧
        flt (principalU d : (Matrix (Fin 2) (Fin 2) ℤ))
          (flt (principalU d : (Matrix (Fin 2) (Fin 2) ℤ)) τ) ≠ 0 := by
  have hnear := eventually_principalU_periods_ne_zero d hd
  rw [Metric.eventually_nhds_iff] at hnear
  obtain ⟨δ, hδ, hperiods⟩ := hnear
  refine ⟨δ / 2, half_pos hδ, fun τ hτ => hperiods ?_⟩
  rw [dist_eq_norm]
  exact hτ.trans_lt (by linarith)
set_option maxHeartbeats 1000000 in
private lemma continuousAt_principalFaddeevFactor (d : ℕ) (hd : 3 < d)
    (z : ℂ) (a b : ℂ × ℂ → ℂ) (ha : ContinuousAt a (z, (principalRoot d : ℂ)))
    (hb : ContinuousAt b (z, (principalRoot d : ℂ)))
    (hbρ : b (z, (principalRoot d : ℂ)) = principalRoot d)
    (hden : barnesDoubleGammaInv
      ((principalRoot d : ℂ) - a (z, (principalRoot d : ℂ))) 1 (principalRoot d) ≠ 0) :
    ContinuousAt (fun p => faddeevS (a p) (b p)) (z, (principalRoot d : ℂ)) := by
  have hg : ContinuousAt (fun p : ℂ × ℂ => faddeevS p.1 p.2)
      (a (z, (principalRoot d : ℂ)), b (z, (principalRoot d : ℂ))) := by
    simpa only [hbρ] using
      (continuousAt_faddeevS (ofReal_principalRoot_mem_slitPlane d hd) hden)
  simpa only [Function.comp_def] using
    hg.comp (f := fun p : ℂ × ℂ => (a p, b p)) (ha.prodMk hb)
set_option maxHeartbeats 1000000 in
private lemma continuousAt_principalFaddeevArguments (d : ℕ) (hd : 3 < d)
    (m n : ℤ) (z : ℂ) :
    ContinuousAt (fun p : ℂ × ℂ => p.1 / p.2 /
      flt (principalU d : (Matrix (Fin 2) (Fin 2) ℤ)) p.2 - n) (z, (principalRoot d : ℂ)) ∧
    ContinuousAt (fun p : ℂ × ℂ => p.1 / p.2) (z, (principalRoot d : ℂ)) ∧
    ContinuousAt (fun p : ℂ × ℂ => p.1 + m * p.2) (z, (principalRoot d : ℂ)) := by
  let ρ : ℂ := principalRoot d
  let U : (Matrix (Fin 2) (Fin 2) ℤ) := principalU d
  have hρ : ρ ≠ 0 := ofReal_principalRoot_ne_zero d hd
  have hfix : flt U ρ = ρ := flt_principalU_principalRoot_complex d hd
  have hτ₁ : ContinuousAt (fun p : ℂ × ℂ => flt U p.2) (z, ρ) := by
    simpa only [Function.comp_def, U] using
      (continuousAt_principalU_periods d hd).1.comp
        (f := fun p : ℂ × ℂ => p.2) (x := (z, ρ)) continuousAt_snd
  have ha₁ : ContinuousAt (fun p : ℂ × ℂ => p.1 / p.2) (z, ρ) :=
    continuousAt_fst.div continuousAt_snd hρ
  have ha₂ : ContinuousAt (fun p : ℂ × ℂ => p.1 / p.2 / flt U p.2 - n)
      (z, ρ) := ((ha₁.div hτ₁ (by change flt U ρ ≠ 0; rw [hfix]; exact hρ)).sub
        continuousAt_const)
  have ha₀ : ContinuousAt (fun p : ℂ × ℂ => p.1 + m * p.2) (z, ρ) :=
    continuousAt_fst.add (continuousAt_const.mul continuousAt_snd)
  exact ⟨ha₂, ha₁, ha₀⟩
set_option maxHeartbeats 1000000 in
private lemma continuousAt_principalFaddeevPeriodMaps (d : ℕ) (hd : 3 < d) (z : ℂ) :
    ContinuousAt (fun p : ℂ × ℂ =>
      flt (principalU d : (Matrix (Fin 2) (Fin 2) ℤ)) p.2) (z, (principalRoot d : ℂ)) ∧
    ContinuousAt (fun p : ℂ × ℂ => flt (principalU d : (Matrix (Fin 2) (Fin 2) ℤ))
      (flt (principalU d : (Matrix (Fin 2) (Fin 2) ℤ)) p.2)) (z, (principalRoot d : ℂ)) := by
  obtain ⟨hperiod₁, hperiod₂⟩ := continuousAt_principalU_periods d hd
  constructor
  · simpa only [Function.comp_def] using
      hperiod₁.comp (f := fun p : ℂ × ℂ => p.2) (x := (z, (principalRoot d : ℂ)))
        continuousAt_snd
  · simpa only [Function.comp_def] using
      hperiod₂.comp (f := fun p : ℂ × ℂ => p.2) (x := (z, (principalRoot d : ℂ)))
        continuousAt_snd
set_option maxHeartbeats 1000000 in
theorem continuousAt_principalFaddeevComplex_of_gammaRegular
    (d : ℕ) (hd : 3 < d) (m n : ℤ) (z : ℂ)
    (hz : PrincipalFaddeevGammaRegular d m n z) :
    ContinuousAt (fun p : ℂ × ℂ => principalFaddeevComplex d m n p.1 p.2)
      (z, (principalRoot d : ℂ)) := by
  let ρ : ℂ := principalRoot d
  let U : (Matrix (Fin 2) (Fin 2) ℤ) := principalU d
  have hρ : ρ ≠ 0 := ofReal_principalRoot_ne_zero d hd
  have hfix : flt U ρ = ρ := flt_principalU_principalRoot_complex d hd
  obtain ⟨ha₂, ha₁, ha₀⟩ := continuousAt_principalFaddeevArguments d hd m n z
  obtain ⟨hτ₁, hτ₂⟩ := continuousAt_principalFaddeevPeriodMaps d hd z
  have hdiv : z / ρ / ρ = z / ρ ^ 2 := by field_simp [hρ]
  have hf₂ : ContinuousAt (fun p : ℂ × ℂ => faddeevS (p.1 / p.2 / flt U p.2 - n)
      (flt U (flt U p.2))) (z, ρ) := by
    apply continuousAt_principalFaddeevFactor d hd z _ _ ha₂ hτ₂
    · change flt U (flt U ρ) = ρ
      rw [hfix, hfix]
    · change barnesDoubleGammaInv (ρ - (z / ρ / flt U ρ - n)) 1 ρ ≠ 0
      rw [hfix]
      simpa only [hdiv] using hz.first
  have hf₁ : ContinuousAt (fun p : ℂ × ℂ => faddeevS (p.1 / p.2) (flt U p.2))
      (z, ρ) := by
    exact continuousAt_principalFaddeevFactor d hd z _ _ ha₁ hτ₁ hfix hz.middle
  have hf₀ : ContinuousAt (fun p : ℂ × ℂ => faddeevS (p.1 + m * p.2) p.2)
      (z, ρ) := by
    exact continuousAt_principalFaddeevFactor d hd z _ _ ha₀ continuousAt_snd rfl hz.last
  exact (hf₂.mul hf₁).mul hf₀
set_option maxHeartbeats 1000000 in
theorem analyticAt_principalFaddeevComplex_of_gammaRegular
    (d : ℕ) (m n : ℤ) (z τ : ℂ)
    (hperiods : PrincipalFaddeevPeriodsSlitPlane d τ)
    (hz : PrincipalFaddeevComplexGammaRegular d m n z τ) :
    AnalyticAt ℂ (fun v => principalFaddeevComplex d m n v τ) z := by
  have hf₂ : AnalyticAt ℂ (fun v : ℂ => faddeevS
      (v / τ / flt (principalU d : (Matrix (Fin 2) (Fin 2) ℤ)) τ - n)
      (flt (principalU d : (Matrix (Fin 2) (Fin 2) ℤ)) (flt (principalU d : (Matrix (Fin 2) (Fin 2) ℤ)) τ))) z := by
    simpa only [Function.comp_def] using
      (analyticAt_faddeevS _ _ hperiods.twice hz.first).comp
      (f := fun v : ℂ => v / τ / flt (principalU d : (Matrix (Fin 2) (Fin 2) ℤ)) τ - n)
      (by fun_prop)
  have hf₁ : AnalyticAt ℂ (fun v : ℂ =>
      faddeevS (v / τ) (flt (principalU d : (Matrix (Fin 2) (Fin 2) ℤ)) τ)) z := by
    simpa only [Function.comp_def] using
      (analyticAt_faddeevS _ _ hperiods.once hz.middle).comp
      (f := fun v : ℂ => v / τ) (by fun_prop)
  have hf₀ : AnalyticAt ℂ (fun v : ℂ => faddeevS (v + m * τ) τ) z := by
    simpa only [Function.comp_def] using (analyticAt_faddeevS _ _ hperiods.base hz.last).comp
      (f := fun v : ℂ => v + m * τ) (by fun_prop)
  change AnalyticAt ℂ
    (((fun v : ℂ => faddeevS
      (v / τ / flt (principalU d : (Matrix (Fin 2) (Fin 2) ℤ)) τ - n)
      (flt (principalU d : (Matrix (Fin 2) (Fin 2) ℤ)) (flt (principalU d : (Matrix (Fin 2) (Fin 2) ℤ)) τ))) *
      (fun v : ℂ => faddeevS (v / τ) (flt (principalU d : (Matrix (Fin 2) (Fin 2) ℤ)) τ))) *
      (fun v : ℂ => faddeevS (v + m * τ) τ)) z
  exact (hf₂.mul hf₁).mul hf₀
set_option maxHeartbeats 1000000 in
theorem analyticAt_principalFaddeevComplex_of_ne_zero
    (d : ℕ) (m n : ℤ) (z τ : ℂ) (hτ : 0 < τ.im)
    (hz : principalFaddeevComplex d m n z τ ≠ 0) :
    AnalyticAt ℂ (fun v => principalFaddeevComplex d m n v τ) z :=
  analyticAt_principalFaddeevComplex_of_gammaRegular d m n z τ
    (principalFaddeevPeriodsSlitPlane_of_im_pos d hτ)
    (principalFaddeevComplexGammaRegular_of_ne_zero d m n z τ hz)
set_option maxHeartbeats 1000000 in
private lemma eventually_principalFaddeevDenominator_ne_zero
    (d : ℕ) (hd : 3 < d) (z : ℂ) (a b : ℂ × ℂ → ℂ)
    (ha : ContinuousAt a (z, (principalRoot d : ℂ)))
    (hb : ContinuousAt b (z, (principalRoot d : ℂ)))
    (hbρ : b (z, (principalRoot d : ℂ)) = principalRoot d)
    (hden : barnesDoubleGammaInv
      ((principalRoot d : ℂ) - a (z, (principalRoot d : ℂ)))
      1 (principalRoot d) ≠ 0) :
    ∀ᶠ τ : ℂ in 𝓝 (principalRoot d : ℂ),
      barnesDoubleGammaInv (b (z, τ) - a (z, τ)) 1 (b (z, τ)) ≠ 0 := by
  have hc : ContinuousAt (fun p : ℂ × ℂ =>
      barnesDoubleGammaInv (b p - a p) 1 (b p))
      (z, (principalRoot d : ℂ)) := by
    have hg := continuousAt_barnesDoubleGammaInv
      (z := (principalRoot d : ℂ) - a (z, (principalRoot d : ℂ)))
      (ofReal_principalRoot_mem_slitPlane d hd)
    have hg' : ContinuousAt (fun p : ℂ × ℂ => barnesDoubleGammaInv p.1 1 p.2)
        (b (z, (principalRoot d : ℂ)) - a (z, (principalRoot d : ℂ)),
          b (z, (principalRoot d : ℂ))) := by
      simpa only [hbρ] using hg
    have hab : ContinuousAt (fun p : ℂ × ℂ => (b p - a p, b p))
        (z, (principalRoot d : ℂ)) := by
      simpa only [Pi.sub_apply] using (hb.sub ha).prodMk hb
    simpa only [Function.comp_def] using
      hg'.comp (f := fun p : ℂ × ℂ => (b p - a p, b p)) hab
  have hpair : Tendsto (fun τ : ℂ => (z, τ))
      (𝓝 (principalRoot d : ℂ)) (𝓝 (z, (principalRoot d : ℂ))) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  exact (hc.tendsto.comp hpair).eventually_ne (by simpa only [hbρ] using hden)
set_option maxHeartbeats 1000000 in
theorem eventually_principalFaddeevComplexGammaRegular
    (d : ℕ) (hd : 3 < d) (m n : ℤ) (z : ℂ)
    (hz : PrincipalFaddeevGammaRegular d m n z) :
    ∀ᶠ τ : ℂ in 𝓝 (principalRoot d : ℂ),
      PrincipalFaddeevComplexGammaRegular d m n z τ := by
  let ρ : ℂ := principalRoot d
  let U : (Matrix (Fin 2) (Fin 2) ℤ) := principalU d
  have hρ : ρ ≠ 0 := ofReal_principalRoot_ne_zero d hd
  have hfix : flt U ρ = ρ := flt_principalU_principalRoot_complex d hd
  obtain ⟨ha₂, ha₁, ha₀⟩ := continuousAt_principalFaddeevArguments d hd m n z
  obtain ⟨hτ₁, hτ₂⟩ := continuousAt_principalFaddeevPeriodMaps d hd z
  have hdiv : z / ρ / ρ = z / ρ ^ 2 := by field_simp [hρ]
  have hd₂ := eventually_principalFaddeevDenominator_ne_zero d hd z _ _ ha₂ hτ₂
    (by change flt U (flt U ρ) = ρ; rw [hfix, hfix])
    (by
      change barnesDoubleGammaInv (ρ - (z / ρ / flt U ρ - n)) 1 ρ ≠ 0
      rw [hfix]
      simpa only [hdiv] using hz.first)
  have hd₁ := eventually_principalFaddeevDenominator_ne_zero d hd z _ _ ha₁ hτ₁ hfix hz.middle
  have hd₀ := eventually_principalFaddeevDenominator_ne_zero d hd z _ _ ha₀
    continuousAt_snd rfl hz.last
  filter_upwards [hd₂, hd₁, hd₀] with τ h₂τ h₁τ h₀τ
  exact ⟨h₂τ, h₁τ, h₀τ⟩
set_option maxHeartbeats 1000000 in
theorem eventually_analyticAt_principalFaddeevComplex
    (d : ℕ) (hd : 3 < d) (m n : ℤ) (z : ℂ)
    (hz : PrincipalFaddeevGammaRegular d m n z) :
    ∀ᶠ τ : ℂ in 𝓝 (principalRoot d : ℂ),
      AnalyticAt ℂ (fun v => principalFaddeevComplex d m n v τ) z := by
  filter_upwards [eventually_principalFaddeevPeriodsSlitPlane d hd,
    eventually_principalFaddeevComplexGammaRegular d hd m n z hz]
    with τ hperiods hgamma
  exact analyticAt_principalFaddeevComplex_of_gammaRegular d m n z τ
    hperiods hgamma
set_option maxHeartbeats 1000000 in
theorem continuousAt_principalFaddeevComplex_of_notMem
    (d : ℕ) (hd : 3 < d) (m n : ℤ) (z : ℂ)
    (hz : ¬ IsPeriodLatticePoint (principalRoot d) z) :
    ContinuousAt (fun p : ℂ × ℂ => principalFaddeevComplex d m n p.1 p.2)
      (z, (principalRoot d : ℂ)) := by
  exact continuousAt_principalFaddeevComplex_of_gammaRegular
    d hd m n z (principalFaddeevGammaRegular_of_notMem d hd m n z hz)
set_option maxHeartbeats 1000000 in
theorem eventually_principalFaddeevComplex_ne_zero_of_notMem
    (d : ℕ) (hd : 3 < d) (m n : ℤ) (z : ℂ)
    (hz : ¬ IsPeriodLatticePoint (principalRoot d) z) :
    ∀ᶠ q : ℂ × ℂ in 𝓝 (z, (principalRoot d : ℂ)),
      principalFaddeevComplex d m n q.1 q.2 ≠ 0 := by
  have hnonzero : principalFaddeevComplex d m n z (principalRoot d) ≠ 0 := by
    rw [principalFaddeevComplex_principalRoot d hd]
    exact principalFaddeev_ne_zero_of_notMem d hd m n z hz
  exact (continuousAt_principalFaddeevComplex_of_notMem
    d hd m n z hz).eventually_ne hnonzero
set_option maxHeartbeats 1000000 in
private theorem eventually_principalFaddeev_qRegular
    (m n : ℤ) (τ τ₁ τ₂ z : ℂ)
    (hτ : 0 < τ.im) (hτ₁ : 0 < τ₁.im) (hτ₂ : 0 < τ₂.im) :
    ∀ᶠ w : ℂ in 𝓝[≠] z,
      qPochhammer (w / (τ₁ * τ)) τ₂ ≠ 0 ∧
      qPochhammer (w / τ) τ₁ ≠ 0 ∧
      qPochhammer ((w / τ / τ₁ - n) / τ₂) (-1 / τ₂) ≠ 0 ∧
      qPochhammer ((w / τ) / τ₁) (-1 / τ₁) ≠ 0 ∧
      qPochhammer ((w + m * τ) / τ) (-1 / τ) ≠ 0 := by
  have hτ0 : τ ≠ 0 := fun h => by simp [h] at hτ
  have hτ₁0 : τ₁ ≠ 0 := fun h => by simp [h] at hτ₁
  have hτ₂0 : τ₂ ≠ 0 := fun h => by simp [h] at hτ₂
  have hq₂ : ∀ᶠ w : ℂ in 𝓝[≠] z, qPochhammer (w / (τ₁ * τ)) τ₂ ≠ 0 := by
    simpa only [add_zero] using eventually_qPochhammer_div_add_ne_zero
      (τ₁ * τ) 0 τ₂ z (mul_ne_zero hτ₁0 hτ0) hτ₂
  have hq₁ : ∀ᶠ w : ℂ in 𝓝[≠] z, qPochhammer (w / τ) τ₁ ≠ 0 := by
    simpa only [add_zero] using eventually_qPochhammer_div_add_ne_zero
      τ 0 τ₁ z hτ0 hτ₁
  have harg₂ (w : ℂ) : (w / τ / τ₁ - n) / τ₂ =
      w / (τ * τ₁ * τ₂) - n / τ₂ := by
    field_simp
  have hL₂ : ∀ᶠ w : ℂ in 𝓝[≠] z,
      qPochhammer ((w / τ / τ₁ - n) / τ₂) (-1 / τ₂) ≠ 0 := by
    have hq := eventually_qPochhammer_div_add_ne_zero
      (τ * τ₁ * τ₂) (-n / τ₂) (-1 / τ₂) z
      (mul_ne_zero (mul_ne_zero hτ0 hτ₁0) hτ₂0) (neg_one_div_im_pos τ₂ hτ₂)
    filter_upwards [hq] with w hw
    rw [harg₂ w]
    simpa only [sub_eq_add_neg, neg_div] using hw
  have hL₁ : ∀ᶠ w : ℂ in 𝓝[≠] z,
      qPochhammer ((w / τ) / τ₁) (-1 / τ₁) ≠ 0 := by
    have harg (w : ℂ) : w / τ / τ₁ = w / (τ * τ₁) := by
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    simpa only [harg, add_zero] using eventually_qPochhammer_div_add_ne_zero
      (τ * τ₁) 0 (-1 / τ₁) z (mul_ne_zero hτ0 hτ₁0) (neg_one_div_im_pos τ₁ hτ₁)
  have hL₀ : ∀ᶠ w : ℂ in 𝓝[≠] z,
      qPochhammer ((w + m * τ) / τ) (-1 / τ) ≠ 0 := by
    have harg (w : ℂ) : (w + m * τ) / τ = w / τ + m := by
      field_simp
    simpa only [harg] using eventually_qPochhammer_div_add_ne_zero
      τ m (-1 / τ) z hτ0 (neg_one_div_im_pos τ hτ)
  filter_upwards [hq₂, hq₁, hL₂, hL₁, hL₀] with w hw₂ hw₁ hwL₂ hwL₁ hwL₀
  exact ⟨hw₂, hw₁, hwL₂, hwL₁, hwL₀⟩
set_option maxHeartbeats 1000000 in
private theorem faddeevModularUHP_principalA_cocycle (d : ℕ) (m n : ℤ) (w τ : ℂ) (hτ : 0 < τ.im)
    (hq₂ : qPochhammer
      (w / (flt (principalU d : (Matrix (Fin 2) (Fin 2) ℤ)) τ * τ))
      (flt (principalU d : (Matrix (Fin 2) (Fin 2) ℤ)) (flt (principalU d : (Matrix (Fin 2) (Fin 2) ℤ)) τ)) ≠ 0)
    (hq₁ : qPochhammer (w / τ) (flt (principalU d : (Matrix (Fin 2) (Fin 2) ℤ)) τ) ≠ 0) :
    faddeevModularUHP (principalA d) m n w τ =
      faddeevModularUHP (principalU d) 0 n
          (w / τ / flt (principalU d : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
          (flt (principalU d : (Matrix (Fin 2) (Fin 2) ℤ)) (flt (principalU d : (Matrix (Fin 2) (Fin 2) ℤ)) τ)) *
        (faddeevModularUHP (principalU d) 0 0 (w / τ)
            (flt (principalU d : (Matrix (Fin 2) (Fin 2) ℤ)) τ) *
          faddeevModularUHP (principalU d) m 0 w τ) := by
  let U : SL(2, ℤ) := principalU d
  let τ₁ : ℂ := flt (U : (Matrix (Fin 2) (Fin 2) ℤ)) τ
  let τ₂ : ℂ := flt (U : (Matrix (Fin 2) (Fin 2) ℤ)) τ₁
  change qPochhammer (w / (τ₁ * τ)) τ₂ ≠ 0 at hq₂
  change qPochhammer (w / τ) τ₁ ≠ 0 at hq₁
  change faddeevModularUHP (principalA d) m n w τ =
    faddeevModularUHP U 0 n (w / τ / τ₁) τ₂ *
      (faddeevModularUHP U 0 0 (w / τ) τ₁ * faddeevModularUHP U m 0 w τ)
  have hτ0 : τ ≠ 0 := fun h => by simp [h] at hτ
  have hA : principalA d = U * (U * U) := by
    simpa only [U, principalU_eq_T_zpow_mul_S, mul_assoc] using
      principalA_eq_T_zpow_mul_S_word d
  have hdenU (x : ℂ) : fltDenominator (U : (Matrix (Fin 2) (Fin 2) ℤ)) x = x := by
    simpa only [U, principalU_eq_T_zpow_mul_S] using
      fltDenominator_T_zpow_mul_S ((d : ℤ) - 1) x
  have hdenUU : fltDenominator ((U * U : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) τ = τ₁ * τ := by
    rw [Matrix.SpecialLinearGroup.coe_mul, fltDenominator_mul _ _ τ
      (by rw [hdenU]; exact hτ0), hdenU, hdenU]
  have hperUU : flt ((U * U : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) τ = τ₂ := by
    rw [Matrix.SpecialLinearGroup.coe_mul,
      flt_mul _ _ τ (by rw [hdenU]; exact hτ0)]
  have hargUU : w / (τ₁ * τ) = w / τ / τ₁ := by
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  rw [hA, faddeevModularUHP_mul U (U * U) m 0 n w τ hτ (by
    simpa only [hdenUU, hperUU, Int.cast_zero, zero_mul, add_zero] using hq₂)]
  rw [hdenUU, hperUU, hargUU]
  rw [faddeevModularUHP_mul U U m 0 0 w τ hτ (by
    simpa only [hdenU, Int.cast_zero, zero_mul, add_zero] using hq₁)]
  simp only [hdenU, τ₁]
set_option maxHeartbeats 1000000 in
theorem faddeevModularUHP_principalA_eventuallyEq_complex
    (d : ℕ) (m n : ℤ) (z τ : ℂ) (hτ : 0 < τ.im) :
    (fun w => faddeevModularUHP (principalA d) m n w τ) =ᶠ[𝓝[≠] z]
      (fun w => principalFaddeevComplex d m n w τ) := by
  let U : SL(2, ℤ) := principalU d
  let τ₁ : ℂ := flt (U : (Matrix (Fin 2) (Fin 2) ℤ)) τ
  let τ₂ : ℂ := flt (U : (Matrix (Fin 2) (Fin 2) ℤ)) τ₁
  have hτ₁ : 0 < τ₁.im := flt_im_pos U hτ
  have hτ₂ : 0 < τ₂.im := flt_im_pos U hτ₁
  filter_upwards [eventually_principalFaddeev_qRegular m n τ τ₁ τ₂ z hτ hτ₁ hτ₂]
    with w hw
  rcases hw with ⟨hw₂, hw₁, hwL₂, hwL₁, hwL₀⟩
  have hletter₂ : faddeevModularUHP U 0 n (w / τ / τ₁) τ₂ =
      faddeevS (w / τ / τ₁ - n) τ₂ := by
    simpa only [U, principalU_eq_T_zpow_mul_S, Int.cast_zero, zero_mul, add_zero] using
      faddeevModularUHP_letter ((d : ℤ) - 1) 0 n (w / τ / τ₁) τ₂ hτ₂
        (by simpa only [Int.cast_zero, zero_mul, add_zero] using hwL₂)
  have hletter₁ : faddeevModularUHP U 0 0 (w / τ) τ₁ = faddeevS (w / τ) τ₁ := by
    simpa only [U, principalU_eq_T_zpow_mul_S, Int.cast_zero, zero_mul, add_zero,
      sub_zero] using
      faddeevModularUHP_letter ((d : ℤ) - 1) 0 0 (w / τ) τ₁ hτ₁
        (by simpa only [Int.cast_zero, zero_mul, add_zero, sub_zero] using hwL₁)
  have hletter₀ : faddeevModularUHP U m 0 w τ = faddeevS (w + m * τ) τ := by
    simpa only [U, principalU_eq_T_zpow_mul_S, Int.cast_zero, sub_zero] using
      faddeevModularUHP_letter ((d : ℤ) - 1) m 0 w τ hτ
        (by simpa only [Int.cast_zero, sub_zero] using hwL₀)
  calc
    faddeevModularUHP (principalA d) m n w τ =
        faddeevModularUHP U 0 n (w / τ / τ₁) τ₂ *
          (faddeevModularUHP U 0 0 (w / τ) τ₁ * faddeevModularUHP U m 0 w τ) := by
      exact faddeevModularUHP_principalA_cocycle d m n w τ hτ hw₂ hw₁
    _ = principalFaddeevComplex d m n w τ := by
      rw [hletter₂, hletter₁, hletter₀]
      simp only [principalFaddeevComplex, U, τ₁, τ₂, mul_assoc]
set_option maxHeartbeats 1000000 in
theorem eventually_faddeevModularUHP_principalA_of_gammaRegular
    (d : ℕ) (hd : 3 < d) (m n : ℤ) (y : ℝ) (hy : ∀ k : ℤ, y ≠ k)
    (hgamma : PrincipalFaddeevGammaRegular d m n y) :
    ∀ᶠ τ : ℂ in 𝓝[{τ : ℂ | 0 < τ.im}] (principalRoot d : ℂ),
      faddeevModularUHP (principalA d) m n y τ =
        principalFaddeevComplex d m n y τ := by
  have hproduct : ∀ᶠ τ : ℂ in 𝓝[{τ : ℂ | 0 < τ.im}] (principalRoot d : ℂ),
      AnalyticAt ℂ (fun v => principalFaddeevComplex d m n v τ) y :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds
      (eventually_analyticAt_principalFaddeevComplex
        d hd m n y hgamma)
  filter_upwards [self_mem_nhdsWithin, hproduct] with τ hτ hprod
  have hyτ := not_isPeriodLatticePoint_ofReal τ hτ.ne' y hy
  have hmodular := analyticAt_faddeevModularUHP_of_not_mem_lattice
    (principalA d) m n y τ hτ hyτ
  exact tendsto_nhds_unique_of_eventuallyEq
    (hmodular.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (hprod.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (faddeevModularUHP_principalA_eventuallyEq_complex
      d m n y τ hτ)
set_option maxHeartbeats 1000000 in
theorem eventually_faddeevModularUHP_principalA
    (d : ℕ) (hd : 3 < d) (m n : ℤ) (y : ℝ)
    (hy : ¬ IsPeriodLatticePoint (principalRoot d) (y : ℂ)) :
    ∀ᶠ τ : ℂ in 𝓝[{τ : ℂ | 0 < τ.im}] (principalRoot d : ℂ),
      faddeevModularUHP (principalA d) m n y τ =
        principalFaddeevComplex d m n y τ := by
  have hyint : ∀ k : ℤ, y ≠ k := by
    intro k hyk
    apply hy
    exact ⟨k, 0, by simp [hyk]⟩
  exact eventually_faddeevModularUHP_principalA_of_gammaRegular
    d hd m n y hyint
      (principalFaddeevGammaRegular_of_notMem d hd m n y hy)
set_option maxHeartbeats 1000000 in
theorem ae_faddeevModularUHP_principalA
    (d : ℕ) (m n : ℤ) (τ a b : ℂ) (hτ : 0 < τ.im) (ha : a ≠ 0) :
    ∀ᵐ t : ℝ, faddeevModularUHP (principalA d) m n (a * (t : ℂ) + b) τ =
      principalFaddeevComplex d m n (a * (t : ℂ) + b) τ :=
  ae_eq_comp_affine_of_forall_eventuallyEq_nhdsNE
    (fun z => faddeevModularUHP_principalA_eventuallyEq_complex d m n z τ hτ) a b ha
end SIC
end
end

section
noncomputable section
open Complex
open scoped Topology MatrixGroups
namespace SIC
def principalFaddeevLowerExponentComplex (d : ℕ) (m n : ℤ) (z τ : ℂ) : ℂ :=
  let τ₁ := flt (principalU d : (Matrix (Fin 2) (Fin 2) ℤ)) τ
  let τ₂ := flt (principalU d : (Matrix (Fin 2) (Fin 2) ℤ)) τ₁
  let P := fun v t : ℂ => v ^ 2 / t - (1 - t⁻¹) * v + (t + t⁻¹) / 6 - 1 / 2
  (-Real.pi * I) * (P (z / τ / τ₁ - n) τ₂ + P (z / τ) τ₁ + P (z + m * τ) τ)
set_option maxHeartbeats 1000000 in
theorem continuousAt_principalFaddeevLowerExponentComplex (d : ℕ) (hd : 3 < d)
    (m n : ℤ) (z : ℂ) :
    ContinuousAt (fun τ : ℂ => principalFaddeevLowerExponentComplex d m n z τ)
      (principalRoot d : ℂ) := by
  let U : (Matrix (Fin 2) (Fin 2) ℤ) := principalU d
  let ρ : ℂ := principalRoot d
  have hρ : ρ ≠ 0 := ofReal_principalRoot_ne_zero d hd
  have hfix : flt U ρ = ρ := by
    simpa only [U, ρ] using flt_principalU_principalRoot_complex d hd
  have hUρ : flt U ρ ≠ 0 := hfix.symm ▸ hρ
  have hU₂ρ : flt U (flt U ρ) ≠ 0 := by rw [hfix, hfix]; exact hρ
  obtain ⟨hU, hU₂⟩ := continuousAt_principalU_periods d hd
  have hU' : ContinuousAt (flt U) ρ := by simpa only [U, ρ] using hU
  have hU₂' : ContinuousAt (fun τ : ℂ => flt U (flt U τ)) ρ := by
    simpa only [U, ρ] using hU₂
  change ContinuousAt (fun τ : ℂ =>
    let τ₁ := flt U τ
    let τ₂ := flt U τ₁
    let P := fun v t : ℂ => v ^ 2 / t - (1 - t⁻¹) * v + (t + t⁻¹) / 6 - 1 / 2
    (-Real.pi * I) * (P (z / τ / τ₁ - n) τ₂ + P (z / τ) τ₁ + P (z + m * τ) τ)) ρ
  dsimp only
  fun_prop
set_option maxHeartbeats 1000000 in
private lemma continuousAt_principal_first_coefficient (d : ℕ) (hd : 3 < d) :
    ContinuousAt (fun τ : ℂ => (1 : ℂ) / τ /
      flt (principalU d : (Matrix (Fin 2) (Fin 2) ℤ)) τ) (principalRoot d : ℂ) := by
  let U : (Matrix (Fin 2) (Fin 2) ℤ) := principalU d
  let ρ : ℂ := principalRoot d
  have hρ : ρ ≠ 0 := ofReal_principalRoot_ne_zero d hd
  have hτ₁ : ContinuousAt (flt U) ρ := by
    simpa only [U, ρ] using (continuousAt_principalU_periods d hd).1
  have hfix : flt U ρ = ρ := by
    simpa only [U, ρ] using flt_principalU_principalRoot_complex d hd
  apply (continuousAt_const.div continuousAt_id hρ).div hτ₁
  change flt U ρ ≠ 0
  rw [hfix]
  exact hρ
set_option maxHeartbeats 1000000 in
private lemma principal_first_coefficient_at_root (d : ℕ) (hd : 3 < d) :
    (1 : ℂ) / (principalRoot d : ℂ) /
      flt (principalU d : (Matrix (Fin 2) (Fin 2) ℤ)) (principalRoot d : ℂ) =
        ((1 / principalRoot d ^ 2 : ℝ) : ℂ) := by
  rw [flt_principalU_principalRoot_complex d hd]
  push_cast
  ring
set_option maxHeartbeats 1000000 in
private lemma principal_first_affine_data (d : ℕ) (hd : 3 < d) (n : ℤ) :
    ContinuousAt (fun τ : ℂ => (1 : ℂ) / τ /
      flt (principalU d : (Matrix (Fin 2) (Fin 2) ℤ)) τ) (principalRoot d : ℂ) ∧
    ContinuousAt (fun _ : ℂ => -(n : ℂ)) (principalRoot d : ℂ) ∧
    ContinuousAt (fun τ : ℂ => flt (principalU d : (Matrix (Fin 2) (Fin 2) ℤ))
      (flt (principalU d : (Matrix (Fin 2) (Fin 2) ℤ)) τ)) (principalRoot d : ℂ) ∧
    (1 : ℂ) / (principalRoot d : ℂ) /
      flt (principalU d : (Matrix (Fin 2) (Fin 2) ℤ)) (principalRoot d : ℂ) =
        ((1 / principalRoot d ^ 2 : ℝ) : ℂ) ∧
    flt (principalU d : (Matrix (Fin 2) (Fin 2) ℤ))
      (flt (principalU d : (Matrix (Fin 2) (Fin 2) ℤ)) (principalRoot d : ℂ)) =
        (principalRoot d : ℂ) := by
  have hperiod := continuousAt_principalU_periods d hd
  have hfix := flt_principalU_principalRoot_complex d hd
  exact ⟨continuousAt_principal_first_coefficient d hd, continuousAt_const, hperiod.2,
    principal_first_coefficient_at_root d hd, by rw [hfix, hfix]⟩
set_option maxHeartbeats 1000000 in
private lemma principal_middle_affine_data (d : ℕ) (hd : 3 < d) :
    ContinuousAt (fun τ : ℂ => (1 : ℂ) / τ) (principalRoot d : ℂ) ∧
    ContinuousAt (fun _ : ℂ => (0 : ℂ)) (principalRoot d : ℂ) ∧
    ContinuousAt (fun τ : ℂ => flt (principalU d : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
      (principalRoot d : ℂ) ∧
    (1 : ℂ) / (principalRoot d : ℂ) = (((principalRoot d)⁻¹ : ℝ) : ℂ) ∧
    flt (principalU d : (Matrix (Fin 2) (Fin 2) ℤ)) (principalRoot d : ℂ) =
      (principalRoot d : ℂ) := by
  have hρ : (principalRoot d : ℂ) ≠ 0 := ofReal_principalRoot_ne_zero d hd
  exact ⟨continuousAt_const.div continuousAt_id hρ, continuousAt_const,
    (continuousAt_principalU_periods d hd).1, by simp [div_eq_mul_inv],
    flt_principalU_principalRoot_complex d hd⟩
set_option maxHeartbeats 1000000 in
private lemma principal_last_affine_data (d : ℕ) (m : ℤ) :
    ContinuousAt (fun _ : ℂ => (1 : ℂ)) (principalRoot d : ℂ) ∧
    ContinuousAt (fun τ : ℂ => (m : ℂ) * τ) (principalRoot d : ℂ) ∧
    ContinuousAt (id : ℂ → ℂ) (principalRoot d : ℂ) ∧
    (1 : ℂ) = ((1 : ℝ) : ℂ) ∧
    (id : ℂ → ℂ) (principalRoot d : ℂ) = (principalRoot d : ℂ) := by
  exact ⟨continuousAt_const, continuousAt_const.mul continuousAt_id,
    continuousAt_id, by norm_num, rfl⟩
set_option maxHeartbeats 1000000 in
private lemma exists_norm_first_factor_sub_one_le
    (d : ℕ) (hd : 3 < d) (n : ℤ) (K : ℝ) :
    ∃ ε C κ R : ℝ, 0 < ε ∧ 0 < C ∧ 0 < κ ∧ 0 < R ∧
      ∀ (τ z : ℂ), ‖τ - (principalRoot d : ℂ)‖ ≤ ε →
        |z.re| ≤ K * z.im → R ≤ z.im →
        ‖faddeevS (z / τ / flt (principalU d : (Matrix (Fin 2) (Fin 2) ℤ)) τ - n)
          (flt (principalU d : (Matrix (Fin 2) (Fin 2) ℤ))
            (flt (principalU d : (Matrix (Fin 2) (Fin 2) ℤ)) τ)) - 1‖ ≤
          C * Real.exp (-κ * z.im) := by
  obtain ⟨ha, hb, ht, haρ, htρ⟩ := principal_first_affine_data d hd n
  obtain ⟨ε, C, κ, R, hε, hC, hκ, hR, hbound⟩ :=
    exists_norm_faddeevS_affine_sub_one_le ha hb ht haρ htρ
      (one_div_pos.mpr (sq_pos_of_pos (principalRoot_pos d hd)))
      (principalRoot_pos d hd) K
  refine ⟨ε, C, κ, R, hε, hC, hκ, hR, fun τ z hτ hz hy => ?_⟩
  have harg : ((1 : ℂ) / τ / flt (principalU d : (Matrix (Fin 2) (Fin 2) ℤ)) τ) * z + -(n : ℂ) =
      z / τ / flt (principalU d : (Matrix (Fin 2) (Fin 2) ℤ)) τ - n := by ring
  simpa only [harg] using hbound τ z hτ hz hy
set_option maxHeartbeats 1000000 in
private lemma exists_norm_middle_factor_sub_one_le
    (d : ℕ) (hd : 3 < d) (K : ℝ) :
    ∃ ε C κ R : ℝ, 0 < ε ∧ 0 < C ∧ 0 < κ ∧ 0 < R ∧
      ∀ (τ z : ℂ), ‖τ - (principalRoot d : ℂ)‖ ≤ ε →
        |z.re| ≤ K * z.im → R ≤ z.im →
        ‖faddeevS (z / τ) (flt (principalU d : (Matrix (Fin 2) (Fin 2) ℤ)) τ) - 1‖ ≤
          C * Real.exp (-κ * z.im) := by
  obtain ⟨ha, hb, ht, haρ, htρ⟩ := principal_middle_affine_data d hd
  obtain ⟨ε, C, κ, R, hε, hC, hκ, hR, hbound⟩ :=
    exists_norm_faddeevS_affine_sub_one_le ha hb ht haρ htρ
      (inv_pos.mpr (principalRoot_pos d hd)) (principalRoot_pos d hd) K
  refine ⟨ε, C, κ, R, hε, hC, hκ, hR, fun τ z hτ hz hy => ?_⟩
  have harg : ((1 : ℂ) / τ) * z + 0 = z / τ := by ring
  simpa only [harg] using hbound τ z hτ hz hy
set_option maxHeartbeats 1000000 in
private lemma exists_norm_last_factor_sub_one_le
    (d : ℕ) (hd : 3 < d) (m : ℤ) (K : ℝ) :
    ∃ ε C κ R : ℝ, 0 < ε ∧ 0 < C ∧ 0 < κ ∧ 0 < R ∧
      ∀ (τ z : ℂ), ‖τ - (principalRoot d : ℂ)‖ ≤ ε →
        |z.re| ≤ K * z.im → R ≤ z.im →
        ‖faddeevS (z + m * τ) τ - 1‖ ≤ C * Real.exp (-κ * z.im) := by
  obtain ⟨ha, hb, ht, haρ, htρ⟩ := principal_last_affine_data d m
  obtain ⟨ε, C, κ, R, hε, hC, hκ, hR, hbound⟩ :=
    exists_norm_faddeevS_affine_sub_one_le ha hb ht haρ htρ
      (by norm_num) (principalRoot_pos d hd) K
  refine ⟨ε, C, κ, R, hε, hC, hκ, hR, fun τ z hτ hz hy => ?_⟩
  simpa [mul_comm] using hbound τ z hτ hz hy
set_option maxHeartbeats 1000000 in
private lemma exists_norm_first_factor_div_exp_sub_one_le
    (d : ℕ) (hd : 3 < d) (n : ℤ) (K : ℝ) :
    ∃ ε C κ R : ℝ, 0 < ε ∧ 0 < C ∧ 0 < κ ∧ 0 < R ∧
      ∀ (τ z : ℂ), ‖τ - (principalRoot d : ℂ)‖ ≤ ε →
        |z.re| ≤ K * (-z.im) → R ≤ -z.im →
        let τ₁ := flt (principalU d : (Matrix (Fin 2) (Fin 2) ℤ)) τ
        let τ₂ := flt (principalU d : (Matrix (Fin 2) (Fin 2) ℤ)) τ₁
        let v := z / τ / τ₁ - n
        ‖faddeevS v τ₂ / Complex.exp (-Real.pi * I *
          (v ^ 2 / τ₂ - (1 - τ₂⁻¹) * v + (τ₂ + τ₂⁻¹) / 6 - 1 / 2)) - 1‖ ≤
            C * Real.exp (-κ * (-z.im)) := by
  obtain ⟨ha, hb, ht, haρ, htρ⟩ := principal_first_affine_data d hd n
  obtain ⟨ε, C, κ, R, hε, hC, hκ, hR, hbound⟩ :=
    exists_norm_faddeevS_affine_div_exp_sub_one_le
      ha hb ht haρ htρ (one_div_pos.mpr (sq_pos_of_pos (principalRoot_pos d hd)))
      (principalRoot_pos d hd) K
  refine ⟨ε, C, κ, R, hε, hC, hκ, hR, fun τ z hτ hz hy => ?_⟩
  dsimp only
  have harg : ((1 : ℂ) / τ / flt (principalU d : (Matrix (Fin 2) (Fin 2) ℤ)) τ) * z + -(n : ℂ) =
      z / τ / flt (principalU d : (Matrix (Fin 2) (Fin 2) ℤ)) τ - n := by ring
  simpa only [harg] using hbound τ z hτ hz hy
set_option maxHeartbeats 1000000 in
private lemma exists_norm_middle_factor_div_exp_sub_one_le
    (d : ℕ) (hd : 3 < d) (K : ℝ) :
    ∃ ε C κ R : ℝ, 0 < ε ∧ 0 < C ∧ 0 < κ ∧ 0 < R ∧
      ∀ (τ z : ℂ), ‖τ - (principalRoot d : ℂ)‖ ≤ ε →
        |z.re| ≤ K * (-z.im) → R ≤ -z.im →
        let τ₁ := flt (principalU d : (Matrix (Fin 2) (Fin 2) ℤ)) τ
        let v := z / τ
        ‖faddeevS v τ₁ / Complex.exp (-Real.pi * I *
          (v ^ 2 / τ₁ - (1 - τ₁⁻¹) * v + (τ₁ + τ₁⁻¹) / 6 - 1 / 2)) - 1‖ ≤
            C * Real.exp (-κ * (-z.im)) := by
  obtain ⟨ha, hb, ht, haρ, htρ⟩ := principal_middle_affine_data d hd
  obtain ⟨ε, C, κ, R, hε, hC, hκ, hR, hbound⟩ :=
    exists_norm_faddeevS_affine_div_exp_sub_one_le
      ha hb ht haρ htρ (inv_pos.mpr (principalRoot_pos d hd))
      (principalRoot_pos d hd) K
  refine ⟨ε, C, κ, R, hε, hC, hκ, hR, fun τ z hτ hz hy => ?_⟩
  dsimp only
  have harg : ((1 : ℂ) / τ) * z + 0 = z / τ := by ring
  simpa only [harg] using hbound τ z hτ hz hy
set_option maxHeartbeats 1000000 in
private lemma exists_norm_last_factor_div_exp_sub_one_le
    (d : ℕ) (hd : 3 < d) (m : ℤ) (K : ℝ) :
    ∃ ε C κ R : ℝ, 0 < ε ∧ 0 < C ∧ 0 < κ ∧ 0 < R ∧
      ∀ (τ z : ℂ), ‖τ - (principalRoot d : ℂ)‖ ≤ ε →
        |z.re| ≤ K * (-z.im) → R ≤ -z.im →
        let v := z + m * τ
        ‖faddeevS v τ / Complex.exp (-Real.pi * I *
          (v ^ 2 / τ - (1 - τ⁻¹) * v + (τ + τ⁻¹) / 6 - 1 / 2)) - 1‖ ≤
          C * Real.exp (-κ * (-z.im)) := by
  obtain ⟨ha, hb, ht, haρ, htρ⟩ := principal_last_affine_data d m
  obtain ⟨ε, C, κ, R, hε, hC, hκ, hR, hbound⟩ :=
    exists_norm_faddeevS_affine_div_exp_sub_one_le
      ha hb ht haρ htρ (by norm_num) (principalRoot_pos d hd) K
  refine ⟨ε, C, κ, R, hε, hC, hκ, hR, fun τ z hτ hz hy => ?_⟩
  dsimp only
  simpa [mul_comm] using hbound τ z hτ hz hy
set_option maxHeartbeats 1000000 in
private lemma faddeevComplex_div_exp_eq_normalized_factors
    (d : ℕ) (m n : ℤ) (z τ : ℂ) :
    let U : (Matrix (Fin 2) (Fin 2) ℤ) := principalU d
    let τ₁ := flt U τ
    let τ₂ := flt U τ₁
    let P := fun v t : ℂ => v ^ 2 / t - (1 - t⁻¹) * v + (t + t⁻¹) / 6 - 1 / 2
    principalFaddeevComplex d m n z τ /
        Complex.exp (principalFaddeevLowerExponentComplex d m n z τ) =
      (faddeevS (z / τ / τ₁ - n) τ₂ /
          Complex.exp (-Real.pi * I * P (z / τ / τ₁ - n) τ₂)) *
        (faddeevS (z / τ) τ₁ / Complex.exp (-Real.pi * I * P (z / τ) τ₁)) *
        (faddeevS (z + m * τ) τ /
          Complex.exp (-Real.pi * I * P (z + m * τ) τ)) := by
  dsimp only
  let U : (Matrix (Fin 2) (Fin 2) ℤ) := principalU d
  let τ₁ := flt U τ
  let τ₂ := flt U τ₁
  let P := fun v t : ℂ => v ^ 2 / t - (1 - t⁻¹) * v + (t + t⁻¹) / 6 - 1 / 2
  let E₂ := -Real.pi * I * P (z / τ / τ₁ - n) τ₂
  let E₁ := -Real.pi * I * P (z / τ) τ₁
  let E₀ := -Real.pi * I * P (z + m * τ) τ
  change principalFaddeevComplex d m n z τ /
      Complex.exp (principalFaddeevLowerExponentComplex d m n z τ) =
    (faddeevS (z / τ / τ₁ - n) τ₂ / Complex.exp E₂) *
      (faddeevS (z / τ) τ₁ / Complex.exp E₁) *
      (faddeevS (z + m * τ) τ / Complex.exp E₀)
  have hE : principalFaddeevLowerExponentComplex d m n z τ = E₂ + E₁ + E₀ := by
    unfold principalFaddeevLowerExponentComplex
    change -Real.pi * I *
      (P (z / τ / τ₁ - n) τ₂ + P (z / τ) τ₁ + P (z + m * τ) τ) = E₂ + E₁ + E₀
    dsimp only [E₂, E₁, E₀]
    ring
  rw [hE]
  change (faddeevS (z / τ / τ₁ - n) τ₂ * faddeevS (z / τ) τ₁ *
      faddeevS (z + m * τ) τ) / Complex.exp (E₂ + E₁ + E₀) = _
  rw [Complex.exp_add, Complex.exp_add]
  field_simp [Complex.exp_ne_zero]
set_option maxHeartbeats 1000000 in
theorem exists_norm_principalFaddeevComplex_sub_one_le
    (d : ℕ) (hd : 3 < d) (m n : ℤ) (K : ℝ) :
    ∃ ε C κ R : ℝ, 0 < ε ∧ 0 < C ∧ 0 < κ ∧ 0 < R ∧
      ∀ (τ z : ℂ), ‖τ - (principalRoot d : ℂ)‖ ≤ ε →
        |z.re| ≤ K * z.im → R ≤ z.im →
        ‖principalFaddeevComplex d m n z τ - 1‖ ≤
          C * Real.exp (-κ * z.im) := by
  obtain ⟨ε₂, C₂, κ₂, R₂, hε₂, hC₂, hκ₂, hR₂, h₂⟩ :=
    exists_norm_first_factor_sub_one_le d hd n K
  obtain ⟨ε₁, C₁, κ₁, R₁, hε₁, hC₁, hκ₁, hR₁, h₁⟩ :=
    exists_norm_middle_factor_sub_one_le d hd K
  obtain ⟨ε₀, C₀, κ₀, R₀, hε₀, hC₀, hκ₀, hR₀, h₀⟩ :=
    exists_norm_last_factor_sub_one_le d hd m K
  let ε := min ε₂ (min ε₁ ε₀)
  let C₂₁ := (1 + C₂) * C₁ + C₂
  let C := (1 + C₂₁) * C₀ + C₂₁
  let κ₂₁ := min κ₂ κ₁
  let κ := min κ₂₁ κ₀
  let R := max R₂ (max R₁ R₀)
  refine ⟨ε, C, κ, R, (by dsimp [ε]; positivity), (by dsimp [C, C₂₁]; positivity),
    (by dsimp [κ, κ₂₁]; positivity), (by dsimp [R]; positivity), ?_⟩
  intro τ z hτ hz hy
  have hy0 : 0 ≤ z.im := by
    have : R₂ ≤ z.im := (le_max_left R₂ (max R₁ R₀)).trans hy
    linarith
  have h₂' := h₂ τ z (hτ.trans (min_le_left _ _)) hz
    ((le_max_left R₂ (max R₁ R₀)).trans hy)
  have h₁' := h₁ τ z (hτ.trans ((min_le_right _ _).trans (min_le_left _ _))) hz
    ((le_max_left R₁ R₀).trans (le_max_right R₂ (max R₁ R₀)) |>.trans hy)
  have h₀' := h₀ τ z (hτ.trans ((min_le_right _ _).trans (min_le_right _ _))) hz
    ((le_max_right R₁ R₀).trans (le_max_right R₂ (max R₁ R₀)) |>.trans hy)
  have h₂₁ := norm_mul_sub_one_le_of_exponential_bounds _ _ hκ₂.le hy0 h₂' h₁'
  have h₂₁₀ := norm_mul_sub_one_le_of_exponential_bounds _ _
    (le_min hκ₂.le hκ₁.le) hy0 h₂₁ h₀'
  simpa [principalFaddeevComplex, ε, C, C₂₁, κ, κ₂₁, R] using h₂₁₀
set_option maxHeartbeats 1000000 in
theorem exists_norm_principalFaddeev_sub_one_le
    (d : ℕ) (hd : 3 < d) (m n : ℤ) (K : ℝ) :
    ∃ C κ R : ℝ, 0 < C ∧ 0 < κ ∧ 0 < R ∧
      ∀ z : ℂ, |z.re| ≤ K * z.im → R ≤ z.im →
        ‖principalFaddeev d m n z - 1‖ ≤ C * Real.exp (-κ * z.im) := by
  obtain ⟨ε, C, κ, R, hε, hC, hκ, hR, hbound⟩ :=
    exists_norm_principalFaddeevComplex_sub_one_le d hd m n K
  refine ⟨C, κ, R, hC, hκ, hR, fun z hz hy => ?_⟩
  simpa only [principalFaddeevComplex_principalRoot d hd] using
    hbound (principalRoot d) z (by simpa using hε.le) hz hy
set_option maxHeartbeats 1000000 in
theorem exists_norm_principalFaddeevComplex_div_exp_sub_one_le
    (d : ℕ) (hd : 3 < d) (m n : ℤ) (K : ℝ) :
    ∃ ε C κ R : ℝ, 0 < ε ∧ 0 < C ∧ 0 < κ ∧ 0 < R ∧
      ∀ (τ z : ℂ), ‖τ - (principalRoot d : ℂ)‖ ≤ ε →
        |z.re| ≤ K * (-z.im) → R ≤ -z.im →
        ‖principalFaddeevComplex d m n z τ /
          Complex.exp (principalFaddeevLowerExponentComplex d m n z τ) - 1‖ ≤
            C * Real.exp (-κ * (-z.im)) := by
  obtain ⟨ε₂, C₂, κ₂, R₂, hε₂, hC₂, hκ₂, hR₂, h₂⟩ :=
    exists_norm_first_factor_div_exp_sub_one_le d hd n K
  obtain ⟨ε₁, C₁, κ₁, R₁, hε₁, hC₁, hκ₁, hR₁, h₁⟩ :=
    exists_norm_middle_factor_div_exp_sub_one_le d hd K
  obtain ⟨ε₀, C₀, κ₀, R₀, hε₀, hC₀, hκ₀, hR₀, h₀⟩ :=
    exists_norm_last_factor_div_exp_sub_one_le d hd m K
  let ε := min ε₂ (min ε₁ ε₀)
  let C₂₁ := (1 + C₂) * C₁ + C₂
  let C := (1 + C₂₁) * C₀ + C₂₁
  let κ₂₁ := min κ₂ κ₁
  let κ := min κ₂₁ κ₀
  let R := max R₂ (max R₁ R₀)
  refine ⟨ε, C, κ, R, (by dsimp [ε]; positivity), (by dsimp [C, C₂₁]; positivity),
    (by dsimp [κ, κ₂₁]; positivity), (by dsimp [R]; positivity), ?_⟩
  intro τ z hτ hz hy
  have hy0 : 0 ≤ -z.im := by
    linarith [hR₂, (le_max_left R₂ (max R₁ R₀)).trans hy]
  have h₂' := h₂ τ z (hτ.trans (min_le_left _ _)) hz
    ((le_max_left R₂ (max R₁ R₀)).trans hy)
  have h₁' := h₁ τ z (hτ.trans ((min_le_right _ _).trans (min_le_left _ _))) hz
    ((le_max_left R₁ R₀).trans (le_max_right R₂ (max R₁ R₀)) |>.trans hy)
  have h₀' := h₀ τ z (hτ.trans ((min_le_right _ _).trans (min_le_right _ _))) hz
    ((le_max_right R₁ R₀).trans (le_max_right R₂ (max R₁ R₀)) |>.trans hy)
  have h₂₁ := norm_mul_sub_one_le_of_exponential_bounds _ _ hκ₂.le hy0 h₂' h₁'
  have h₂₁₀ := norm_mul_sub_one_le_of_exponential_bounds _ _
    (le_min hκ₂.le hκ₁.le) hy0 h₂₁ h₀'
  rw [faddeevComplex_div_exp_eq_normalized_factors]
  simpa only [C, C₂₁, κ, κ₂₁] using h₂₁₀
set_option maxHeartbeats 1000000 in
theorem exists_norm_principalFaddeev_div_exp_sub_one_le
    (d : ℕ) (hd : 3 < d) (m n : ℤ) (K : ℝ) :
    ∃ C κ R : ℝ, 0 < C ∧ 0 < κ ∧ 0 < R ∧
      ∀ z : ℂ, |z.re| ≤ K * (-z.im) → R ≤ -z.im →
        ‖principalFaddeev d m n z /
          Complex.exp (principalFaddeevLowerExponentComplex d m n z (principalRoot d)) - 1‖ ≤
            C * Real.exp (-κ * (-z.im)) := by
  obtain ⟨ε, C, κ, R, hε, hC, hκ, hR, hbound⟩ :=
    exists_norm_principalFaddeevComplex_div_exp_sub_one_le d hd m n K
  refine ⟨C, κ, R, hC, hκ, hR, fun z hz hy => ?_⟩
  simpa only [principalFaddeevComplex_principalRoot d hd] using
    hbound (principalRoot d) z (by simpa using hε.le) hz hy
end SIC
end
end

section
noncomputable section
open Complex Filter Topology
open scoped MatrixGroups
namespace SIC
def principalFiveTermPhaseComplex (d : ℕ) (ℓ : ℤ) (w : ℂ) (m : ℤ)
    (z τ : ℂ) : ℂ :=
  2 * Real.pi * I *
    (((((principalA d) 1 0 : ℤ) : ℂ) * z +
          fltDenominator (principalA d : (Matrix (Fin 2) (Fin 2) ℤ)) τ * m) * w /
        fltDenominator (principalA d : (Matrix (Fin 2) (Fin 2) ℤ)) τ + ℓ * (z + m * τ))
def principalFiveTermReflectedPhaseComplex (d : ℕ) (ℓ p m : ℤ) (w y z τ : ℂ) : ℂ :=
  principalFaddeevLowerExponentComplex d (m + 1) 0 z τ -
    principalFaddeevLowerExponentComplex d (m + p) 0 (z + y) τ +
      principalFiveTermPhaseComplex d ℓ w m z τ
def principalFiveTermPhaseCoeffComplex (d : ℕ) (ℓ : ℤ) (w τ : ℂ) : ℂ :=
  2 * Real.pi * I *
    ((((principalA d) 1 0 : ℤ) : ℂ) * w /
      fltDenominator (principalA d : (Matrix (Fin 2) (Fin 2) ℤ)) τ + ℓ)
def principalFiveTermReflectedPhaseCoeffComplex (d : ℕ) (ℓ p : ℤ)
    (w y τ : ℂ) : ℂ :=
  2 * Real.pi * I *
    ((((principalA d) 1 0 : ℤ) : ℂ) * (w + y) /
      fltDenominator (principalA d : (Matrix (Fin 2) (Fin 2) ℤ)) τ + ℓ + p - 1)
set_option maxHeartbeats 1000000 in
lemma principalFiveTermReflectedPhaseCoeffComplex_eq (d : ℕ) (ℓ p : ℤ)
    (w y τ : ℂ) :
    principalFiveTermReflectedPhaseCoeffComplex d ℓ p w y τ =
      principalFiveTermPhaseCoeffComplex d ℓ (w + y) τ +
        2 * Real.pi * I * (p - 1) := by
  simp only [principalFiveTermReflectedPhaseCoeffComplex,
    principalFiveTermPhaseCoeffComplex]
  ring
set_option maxHeartbeats 1000000 in
theorem principalFiveTermPhaseComplex_eq_affine (d : ℕ) (ℓ m : ℤ) (w z τ : ℂ) :
    principalFiveTermPhaseComplex d ℓ w m z τ =
      principalFiveTermPhaseCoeffComplex d ℓ w τ * z +
        principalFiveTermPhaseComplex d ℓ w m 0 τ := by
  simp only [principalFiveTermPhaseComplex, principalFiveTermPhaseCoeffComplex]
  ring
set_option maxHeartbeats 1000000 in
lemma fltDenominator_principalA_eq_period_product (d : ℕ) (τ : ℂ)
    (hτ : τ ≠ 0)
    (hτ₁ : flt (principalU d : (Matrix (Fin 2) (Fin 2) ℤ)) τ ≠ 0) :
    fltDenominator (principalA d : (Matrix (Fin 2) (Fin 2) ℤ)) τ =
      τ * flt (principalU d : (Matrix (Fin 2) (Fin 2) ℤ)) τ *
        flt (principalU d : (Matrix (Fin 2) (Fin 2) ℤ))
          (flt (principalU d : (Matrix (Fin 2) (Fin 2) ℤ)) τ) := by
  let U : (Matrix (Fin 2) (Fin 2) ℤ) := principalU d
  have hUden (q : ℂ) : fltDenominator U q = q := by
    simp [U, fltDenominator, coe_principalU]
  have hUUden : fltDenominator (U * U) τ = flt U τ * τ := by
    rw [fltDenominator_mul U U τ (by simpa [hUden] using hτ)]
    simp only [hUden]
  have hUUden_ne : fltDenominator (U * U) τ ≠ 0 := by
    rw [hUUden]
    exact mul_ne_zero hτ₁ hτ
  have hUUact : flt (U * U) τ = flt U (flt U τ) :=
    flt_mul U U τ (by simpa [hUden] using hτ)
  have hA : (principalA d : (Matrix (Fin 2) (Fin 2) ℤ)) = U * (U * U) := by
    simp [principalA, U, pow_succ]
    constructor <;> ring
  rw [hA, fltDenominator_mul U (U * U) τ hUUden_ne, hUUden, hUUact, hUden]
  ring
private def principalFaddeevLowerQuadraticCoeffComplex (d : ℕ) (τ : ℂ) : ℂ :=
  let τ₁ := flt (principalU d : (Matrix (Fin 2) (Fin 2) ℤ)) τ
  let τ₂ := flt (principalU d : (Matrix (Fin 2) (Fin 2) ℤ)) τ₁
  (1 / τ / τ₁) ^ 2 / τ₂ + (1 / τ) ^ 2 / τ₁ + 1 / τ
set_option maxHeartbeats 1000000 in
private lemma mul_flt_principalU (d : ℕ) (τ : ℂ) (hτ : τ ≠ 0) :
    τ * flt (principalU d : (Matrix (Fin 2) (Fin 2) ℤ)) τ = ((d : ℂ) - 1) * τ - 1 := by
  simp [flt, coe_principalU]
  field_simp [hτ]
  ring
set_option maxHeartbeats 1000000 in
private lemma lowerQuadraticCoeffComplex_eq (d : ℕ) (τ : ℂ)
    (hτ : τ ≠ 0)
    (hτ₁ : flt (principalU d : (Matrix (Fin 2) (Fin 2) ℤ)) τ ≠ 0)
    (hτ₂ : flt (principalU d : (Matrix (Fin 2) (Fin 2) ℤ))
      (flt (principalU d : (Matrix (Fin 2) (Fin 2) ℤ)) τ) ≠ 0) :
    principalFaddeevLowerQuadraticCoeffComplex d τ =
      (((principalA d) 1 0 : ℤ) : ℂ) /
        fltDenominator (principalA d : (Matrix (Fin 2) (Fin 2) ℤ)) τ := by
  let τ₁ := flt (principalU d : (Matrix (Fin 2) (Fin 2) ℤ)) τ
  let τ₂ := flt (principalU d : (Matrix (Fin 2) (Fin 2) ℤ)) τ₁
  have hτ₁ne : τ₁ ≠ 0 := by simpa only [τ₁] using hτ₁
  have hτ₂ne : τ₂ ≠ 0 := by simpa only [τ₂, τ₁] using hτ₂
  have hprod := fltDenominator_principalA_eq_period_product d τ hτ hτ₁
  have hprod' : fltDenominator (principalA d : (Matrix (Fin 2) (Fin 2) ℤ)) τ = τ * τ₁ * τ₂ := by
    simpa only [τ₁, τ₂] using hprod
  have hc : (((principalA d) 1 0 : ℤ) : ℂ) =
      (d : ℂ) * ((d : ℂ) - 2) := by simp [coe_principalA]
  have hrel₁ : τ * τ₁ = ((d : ℂ) - 1) * τ - 1 := mul_flt_principalU d τ hτ
  have hrel₂ : τ₁ * τ₂ = ((d : ℂ) - 1) * τ₁ - 1 := mul_flt_principalU d τ₁ hτ₁ne
  change (1 / τ / τ₁) ^ 2 / τ₂ + (1 / τ) ^ 2 / τ₁ + 1 / τ =
    (((principalA d) 1 0 : ℤ) : ℂ) /
      fltDenominator (principalA d : (Matrix (Fin 2) (Fin 2) ℤ)) τ
  rw [hprod', hc]
  field_simp [hτ, hτ₁ne, hτ₂ne]
  calc
    1 + τ₁ * τ₂ + τ * τ₁ ^ 2 * τ₂ =
        1 + τ₁ * τ₂ + (τ * τ₁) * (τ₁ * τ₂) := by ring
    _ = 1 + (((d : ℂ) - 1) * τ₁ - 1) +
        (((d : ℂ) - 1) * τ - 1) * (((d : ℂ) - 1) * τ₁ - 1) := by
      rw [hrel₁, hrel₂]
    _ = τ * τ₁ * (d : ℂ) * ((d : ℂ) - 2) := by
      linear_combination hrel₁
set_option maxHeartbeats 1000000 in
private lemma principalFaddeevLowerExponentComplex_sub_eq_affine (d : ℕ) (p m : ℤ)
    (y z τ : ℂ) (hτ : τ ≠ 0)
    (hτ₁ : flt (principalU d : (Matrix (Fin 2) (Fin 2) ℤ)) τ ≠ 0)
    (hτ₂ : flt (principalU d : (Matrix (Fin 2) (Fin 2) ℤ))
      (flt (principalU d : (Matrix (Fin 2) (Fin 2) ℤ)) τ) ≠ 0) :
    principalFaddeevLowerExponentComplex d (m + 1) 0 z τ -
        principalFaddeevLowerExponentComplex d (m + p) 0 (z + y) τ =
      (2 * Real.pi * I *
          (principalFaddeevLowerQuadraticCoeffComplex d τ * y + p - 1)) * z +
        (principalFaddeevLowerExponentComplex d (m + 1) 0 0 τ -
          principalFaddeevLowerExponentComplex d (m + p) 0 y τ) := by
  simp only [principalFaddeevLowerExponentComplex,
    principalFaddeevLowerQuadraticCoeffComplex]
  push_cast
  field_simp [hτ, hτ₁, hτ₂]
  ring
set_option maxHeartbeats 1000000 in
theorem principalFiveTermReflectedPhaseComplex_eq_affine (d : ℕ) (ℓ p m : ℤ)
    (w y z τ : ℂ) (hτ : τ ≠ 0)
    (hτ₁ : flt (principalU d : (Matrix (Fin 2) (Fin 2) ℤ)) τ ≠ 0)
    (hτ₂ : flt (principalU d : (Matrix (Fin 2) (Fin 2) ℤ))
      (flt (principalU d : (Matrix (Fin 2) (Fin 2) ℤ)) τ) ≠ 0) :
    principalFiveTermReflectedPhaseComplex d ℓ p m w y z τ =
      principalFiveTermReflectedPhaseCoeffComplex d ℓ p w y τ * z +
        principalFiveTermReflectedPhaseComplex d ℓ p m w y 0 τ := by
  rw [principalFiveTermReflectedPhaseComplex,
    principalFaddeevLowerExponentComplex_sub_eq_affine d p m y z τ hτ hτ₁ hτ₂,
    principalFiveTermPhaseComplex_eq_affine,
    lowerQuadraticCoeffComplex_eq d τ hτ hτ₁ hτ₂]
  simp only [principalFiveTermReflectedPhaseCoeffComplex,
    principalFiveTermPhaseCoeffComplex, principalFiveTermReflectedPhaseComplex]
  ring_nf
set_option maxHeartbeats 1000000 in
theorem principalFiveTermPhaseCoeffComplex_principalRoot (d : ℕ) (hd : 3 < d)
    (ℓ : ℤ) (w : ℝ) :
    principalFiveTermPhaseCoeffComplex d ℓ w (principalRoot d) =
      2 * Real.pi * I * (principalFiveTermUpperRate d ℓ w : ℂ) := by
  rw [principalFiveTermPhaseCoeffComplex, principalFiveTermUpperRate,
    fltDenominator_principalA_principalRoot_complex d hd]
  simp [coe_principalA]
set_option maxHeartbeats 1000000 in
theorem principalFiveTermReflectedPhaseCoeffComplex_principalRoot
    (d : ℕ) (hd : 3 < d) (ℓ p : ℤ) (w y : ℝ) :
    principalFiveTermReflectedPhaseCoeffComplex d ℓ p w y (principalRoot d) =
      2 * Real.pi * I * (principalFiveTermLowerRate d ℓ p w y : ℂ) := by
  rw [principalFiveTermReflectedPhaseCoeffComplex_eq, ← Complex.ofReal_add,
    principalFiveTermPhaseCoeffComplex_principalRoot d hd ℓ (w + y)]
  simp [principalFiveTermUpperRate, principalFiveTermLowerRate]
  ring
set_option maxHeartbeats 1000000 in
theorem continuousAt_principalFiveTermPhaseCoeffComplex (d : ℕ) (hd : 3 < d)
    (ℓ : ℤ) (w : ℂ) :
    ContinuousAt (principalFiveTermPhaseCoeffComplex d ℓ w)
      (principalRoot d : ℂ) := by
  have hJ := fltDenominator_principalA_principalRoot_ne_zero d hd
  unfold principalFiveTermPhaseCoeffComplex fltDenominator at hJ ⊢
  fun_prop
set_option maxHeartbeats 1000000 in
theorem continuousAt_principalFiveTermReflectedPhaseCoeffComplex
    (d : ℕ) (hd : 3 < d) (ℓ p : ℤ) (w y : ℂ) :
    ContinuousAt (principalFiveTermReflectedPhaseCoeffComplex d ℓ p w y)
      (principalRoot d : ℂ) := by
  have hconst : ContinuousAt (fun _ : ℂ => 2 * Real.pi * I * (p - 1 : ℂ))
      (principalRoot d : ℂ) := continuousAt_const
  apply ((continuousAt_principalFiveTermPhaseCoeffComplex d hd ℓ (w + y)).add
    hconst).congr
  exact Filter.Eventually.of_forall fun τ =>
    (principalFiveTermReflectedPhaseCoeffComplex_eq d ℓ p w y τ).symm
set_option maxHeartbeats 1000000 in
theorem continuousAt_principalFiveTermPhaseComplex_zero (d : ℕ) (hd : 3 < d)
    (ℓ m : ℤ) (w : ℂ) :
    ContinuousAt (fun τ : ℂ => principalFiveTermPhaseComplex d ℓ w m 0 τ)
      (principalRoot d : ℂ) := by
  have hJ := fltDenominator_principalA_principalRoot_ne_zero d hd
  unfold principalFiveTermPhaseComplex fltDenominator at hJ ⊢
  fun_prop
set_option maxHeartbeats 1000000 in
theorem continuousAt_principalFiveTermReflectedPhaseComplex_zero
    (d : ℕ) (hd : 3 < d) (ℓ p m : ℤ) (w y : ℂ) :
    ContinuousAt
      (fun τ : ℂ => principalFiveTermReflectedPhaseComplex d ℓ p m w y 0 τ)
      (principalRoot d : ℂ) := by
  apply (((continuousAt_principalFaddeevLowerExponentComplex d hd (m + 1) 0 0).sub
    (continuousAt_principalFaddeevLowerExponentComplex d hd (m + p) 0 y)).add
      (continuousAt_principalFiveTermPhaseComplex_zero d hd ℓ m w)).congr
  exact Filter.Eventually.of_forall fun τ => by
    simp [principalFiveTermReflectedPhaseComplex]
set_option maxHeartbeats 1000000 in
theorem exists_norm_exp_principalFiveTermPhaseComplex_le
    (d : ℕ) (hd : 3 < d) (ℓ m : ℤ) (w x : ℝ)
    (hRate : 0 < principalFiveTermUpperRate d ℓ w) :
    ∃ ε C κ : ℝ, 0 < ε ∧ 0 < C ∧ 0 < κ ∧
      ∀ τ : ℂ, ‖τ - (principalRoot d : ℂ)‖ ≤ ε → ∀ t : ℝ, 0 ≤ t →
        ‖Complex.exp
          (principalFiveTermPhaseComplex d ℓ w m ((x : ℂ) + t * I) τ)‖ ≤
            C * Real.exp (-κ * t) := by
  have hIm : 0 < (principalFiveTermPhaseCoeffComplex d ℓ w
      (principalRoot d : ℂ)).im := by
    rw [principalFiveTermPhaseCoeffComplex_principalRoot d hd]
    simp [Complex.mul_im]
    nlinarith [Real.pi_pos]
  obtain ⟨ε, C, κ, hε, hC, hκ, hbound⟩ :=
    exists_norm_exp_affine_vertical_le
      (continuousAt_principalFiveTermPhaseCoeffComplex d hd ℓ w)
      (continuousAt_principalFiveTermPhaseComplex_zero d hd ℓ m w) hIm x
  refine ⟨ε, C, κ, hε, hC, hκ, fun τ hτ t ht => ?_⟩
  rw [principalFiveTermPhaseComplex_eq_affine]
  exact hbound τ hτ t ht
set_option maxHeartbeats 1000000 in
theorem exists_norm_exp_principalFiveTermReflectedPhaseComplex_le
    (d : ℕ) (hd : 3 < d) (ℓ p m : ℤ) (w y x : ℝ)
    (hRate : principalFiveTermLowerRate d ℓ p w y < 0) :
    ∃ ε C κ : ℝ, 0 < ε ∧ 0 < C ∧ 0 < κ ∧
      ∀ τ : ℂ, ‖τ - (principalRoot d : ℂ)‖ ≤ ε → ∀ t : ℝ, t ≤ 0 →
        ‖Complex.exp
          (principalFiveTermReflectedPhaseComplex d ℓ p m w y
            ((x : ℂ) + t * I) τ)‖ ≤ C * Real.exp (κ * t) := by
  have hIm : (principalFiveTermReflectedPhaseCoeffComplex d ℓ p w y
      (principalRoot d : ℂ)).im < 0 := by
    rw [principalFiveTermReflectedPhaseCoeffComplex_principalRoot d hd]
    simp [Complex.mul_im]
    nlinarith [Real.pi_pos]
  obtain ⟨ε₁, C, κ, hε₁, hC, hκ, hbound⟩ :=
    exists_norm_exp_affine_vertical_le_of_im_neg
      (continuousAt_principalFiveTermReflectedPhaseCoeffComplex d hd ℓ p w y)
      (continuousAt_principalFiveTermReflectedPhaseComplex_zero d hd ℓ p m w y) hIm x
  obtain ⟨ε₂, hε₂, hperiods⟩ := exists_principalU_periods_ne_zero d hd
  refine ⟨min ε₁ ε₂, C, κ, lt_min hε₁ hε₂, hC, hκ, fun τ hτ t ht => ?_⟩
  obtain ⟨hτ₀, hτ₁, hτ₂⟩ := hperiods τ (hτ.trans (min_le_right _ _))
  rw [principalFiveTermReflectedPhaseComplex_eq_affine d ℓ p m w y _ τ hτ₀ hτ₁ hτ₂]
  exact hbound τ (hτ.trans (min_le_left _ _)) t ht
end SIC
end
end
