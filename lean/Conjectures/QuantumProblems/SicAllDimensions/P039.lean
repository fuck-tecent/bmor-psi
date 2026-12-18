import Conjectures.QuantumProblems.SicAllDimensions.P028
import Conjectures.QuantumProblems.SicAllDimensions.P031
import Conjectures.QuantumProblems.SicAllDimensions.P033
import Conjectures.QuantumProblems.SicAllDimensions.P034
import Conjectures.QuantumProblems.SicAllDimensions.P036
import Conjectures.QuantumProblems.SicAllDimensions.P038

/- Upstream marozols SIC-existence commit 91e3a438beb8dd4f580fd56195479981f0db49bd Apache-2.0 -/

section
noncomputable section
open Complex Filter MeasureTheory
open scoped Topology MatrixGroups
namespace SIC
def fiveTermShiftedParameter (γ : SL(2, ℤ)) (τ y : ℝ) : ℝ :=
  y + ((γ 0 0 : ℝ) * τ + γ 0 1)
theorem fiveTermWordDifferenceKernel_eventuallyEq {bs : List ℤ} {τ : ℝ}
    (h : IsLetterWordFixedPoint bs τ) (ℓ p : ℤ) (w y : ℝ) (m : ℤ) (z : ℂ) :
    fiveTermWordDifferenceKernel bs ℓ p w y τ m =ᶠ[𝓝[≠] z]
      (fun ζ => (1 - Complex.exp (2 * Real.pi * I * ((y : ℂ) + p * (τ : ℂ)))) *
        fiveTermWordKernel bs ℓ (p - letterWord bs 0 0) w
          (fiveTermShiftedParameter (letterWord bs) τ y) τ m ζ) := by
  have ht : Tendsto (fun ζ : ℂ => ζ + (y : ℂ)) (𝓝[≠] z) (𝓝[≠] (z + y)) := by
    simpa only [Function.id_def] using
      ((hasDerivAt_id z).add_const (y : ℂ)).tendsto_nhdsNE one_ne_zero
  have hshift := (faddeevWord_add_lattice_eventuallyEq bs h.ne_nil
    (m + p - letterWord bs 0 0) 0 (letterWord bs 0 0) (letterWord bs 0 1)
    h.periodsPos.slitPlane (z + y)).comp_tendsto ht
  have hdet : letterWord bs 0 0 * letterWord bs 1 1 -
      letterWord bs 0 1 * letterWord bs 1 0 = 1 := by
    have hd := Matrix.SpecialLinearGroup.det_coe (letterWord bs)
    rwa [Matrix.det_fin_two] at hd
  filter_upwards [hshift] with ζ hζ
  have hden : faddeevWord bs (m + p - letterWord bs 0 0) 0
      (ζ + (fiveTermShiftedParameter (letterWord bs) τ y : ℂ)) τ =
      faddeevWord bs (m + p) 1 (ζ + y) τ := by
    convert hζ using 1 <;> simp [fiveTermShiftedParameter, hdet, add_assoc]
  simp only [fiveTermWordDifferenceKernel, fiveTermWordKernel]
  rw [show m + (p - letterWord bs 0 0) = m + p - letterWord bs 0 0 by omega,
    ← hden]
  ring
private theorem ae_fiveTermWordDifferenceSum_shifted {bs : List ℤ} {τ : ℝ}
    (h : IsLetterWordFixedPoint bs τ) (ℓ p : ℤ) (w y x : ℝ) :
    ∀ᵐ t : ℝ,
      fiveTermWordDifferenceSum bs ℓ p w y τ ((x : ℂ) + t * I) =
        (1 - Complex.exp (2 * Real.pi * I * ((y : ℂ) + p * (τ : ℂ)))) *
          ∑ m : FiveTermIndex (letterWord bs),
            fiveTermWordKernel bs ℓ (p - letterWord bs 0 0) w
              (fiveTermShiftedParameter (letterWord bs) τ y) τ ((m : ℕ) : ℤ)
              (((x - ((m : ℕ) : ℝ) * fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ /
                (letterWord bs 1 0 : ℝ) : ℝ) : ℂ) + t * I) := by
  have h_each (m : FiveTermIndex (letterWord bs)) :
      ∀ᵐ t : ℝ, fiveTermWordDifferenceKernel bs ℓ p w y τ ((m : ℕ) : ℤ)
          (((x : ℂ) + t * I) -
            ((m : ℕ) : ℂ) * fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) /
              (letterWord bs 1 0 : ℂ)) =
        (1 - Complex.exp (2 * Real.pi * I * ((y : ℂ) + p * (τ : ℂ)))) *
          fiveTermWordKernel bs ℓ (p - letterWord bs 0 0) w
            (fiveTermShiftedParameter (letterWord bs) τ y) τ ((m : ℕ) : ℤ)
            (((x - ((m : ℕ) : ℝ) * fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ /
              (letterWord bs 1 0 : ℝ) : ℝ) : ℂ) + t * I) := by
    have h := ae_eq_comp_affine_of_forall_eventuallyEq_nhdsNE
      (fun z => fiveTermWordDifferenceKernel_eventuallyEq h ℓ p w y
        ((m : ℕ) : ℤ) z) I
      (x - ((m : ℕ) : ℝ) * fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ /
        (letterWord bs 1 0 : ℝ)) I_ne_zero
    filter_upwards [h] with t ht
    convert ht using 1 <;> (try simp only [← ofReal_fltDenominator]) <;> push_cast <;> ring_nf
  filter_upwards [Filter.eventually_all.mpr h_each] with t ht
  simp only [fiveTermWordDifferenceSum]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  exact ht m
theorem integral_fiveTermWordDifferenceSum_eq {bs : List ℤ} {τ : ℝ}
    (h : IsLetterWordFixedPoint bs τ) (ℓ p : ℤ) (w y x : ℝ)
    (hInt : ∀ m : FiveTermIndex (letterWord bs),
      Integrable (fun t : ℝ =>
        fiveTermWordKernel bs ℓ (p - letterWord bs 0 0) w
          (fiveTermShiftedParameter (letterWord bs) τ y) τ ((m : ℕ) : ℤ)
          (((x - ((m : ℕ) : ℝ) * fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ /
            (letterWord bs 1 0 : ℝ) : ℝ) : ℂ) + t * I))) :
    (∫ t : ℝ, fiveTermWordDifferenceSum bs ℓ p w y τ ((x : ℂ) + t * I) * I) =
      (1 - Complex.exp (2 * Real.pi * I * ((y : ℂ) + p * (τ : ℂ)))) *
        fiveTermWordIntegralSum bs ℓ (p - letterWord bs 0 0) w
          (fiveTermShiftedParameter (letterWord bs) τ y) τ
          (fun m => x - ((m : ℕ) : ℝ) * fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ /
            (letterWord bs 1 0 : ℝ)) := by
  have hAE := ae_fiveTermWordDifferenceSum_shifted h ℓ p w y x
  calc
    _ = ∫ t : ℝ,
        ((1 - Complex.exp (2 * Real.pi * I * ((y : ℂ) + p * (τ : ℂ)))) *
          ∑ m : FiveTermIndex (letterWord bs),
            fiveTermWordKernel bs ℓ (p - letterWord bs 0 0) w
              (fiveTermShiftedParameter (letterWord bs) τ y) τ ((m : ℕ) : ℤ)
              (((x - ((m : ℕ) : ℝ) * fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ /
                (letterWord bs 1 0 : ℝ) : ℝ) : ℂ) + t * I)) * I :=
      integral_congr_ae (hAE.mono fun t ht => congrArg (· * I) ht)
    _ = _ := by
      rw [integral_mul_const, integral_const_mul,
        MeasureTheory.integral_finsetSum Finset.univ (by intro m hm; exact hInt m)]
      rw [fiveTermWordIntegralSum_def, mul_assoc, Finset.sum_mul]
      congr 1
      apply Finset.sum_congr rfl
      intro m hm
      ring
theorem fiveTermLowerRate_shifted_neg {bs : List ℤ} {τ : ℝ}
    (h : IsLetterWordFixedPoint bs τ) (ℓ p : ℤ) (w y : ℝ)
    (hlower : fiveTermLowerRate (letterWord bs) ℓ p w y τ < 0) :
    fiveTermLowerRate (letterWord bs) ℓ (p - letterWord bs 0 0) w
      (fiveTermShiftedParameter (letterWord bs) τ y) τ < 0 := by
  have hε : 0 < fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ :=
    h.fixedPoint.fltDenominator_pos
  have hc : (letterWord bs 1 0 : ℝ) ≠ 0 := by
    exact_mod_cast (ne_of_gt h.fixedPoint.lowerLeft_pos)
  have hdet : (letterWord bs 0 0 : ℝ) * letterWord bs 1 1 -
      letterWord bs 0 1 * letterWord bs 1 0 = 1 := by
    have hd := Matrix.SpecialLinearGroup.det_coe (letterWord bs)
    rw [Matrix.det_fin_two] at hd
    exact_mod_cast hd
  have hunit : (letterWord bs 1 0 : ℝ) *
      ((letterWord bs 0 0 : ℝ) * τ + letterWord bs 0 1) =
      (letterWord bs 0 0 : ℝ) * fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ - 1 := by
    dsimp [fltDenominator]
    nlinarith [hdet]
  have hshift : (letterWord bs 1 0 : ℝ) *
      ((letterWord bs 0 0 : ℝ) * τ + letterWord bs 0 1) /
        fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ -
      (letterWord bs 0 0 : ℝ) =
      -1 / fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ := by
    apply (sub_eq_iff_eq_add).2
    field_simp
    linarith [hunit]
  have hr : fiveTermLowerRate (letterWord bs) ℓ (p - letterWord bs 0 0) w
      (fiveTermShiftedParameter (letterWord bs) τ y) τ =
      fiveTermLowerRate (letterWord bs) ℓ p w y τ -
        1 / fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ := by
    simp only [fiveTermLowerRate, fiveTermShiftedParameter, Int.cast_sub]
    linear_combination hshift
  rw [hr]
  have : 0 < 1 / fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ :=
    one_div_pos.mpr hε
  linarith
theorem not_isPeriodLatticePoint_fiveTermShiftedParameter {γ : SL(2, ℤ)} {τ : ℝ}
    (h : IsAttractiveFixedPoint γ τ) (v₁ v₂ : ℤ)
    (hv : fiveTermCharacteristicResidue γ v₁ v₂ ≠ 0) :
    ¬ IsPeriodLatticePoint (τ : ℂ)
      (fiveTermShiftedParameter γ τ (fiveTermLatticeArgument γ τ v₁ v₂) : ℂ) := by
  simp only [fiveTermShiftedParameter]
  push_cast
  rw [show (fiveTermLatticeArgument γ τ v₁ v₂ : ℂ) +
      ((γ 0 0 : ℂ) * (τ : ℂ) + (γ 0 1 : ℂ)) =
      (fiveTermLatticeArgument γ τ v₁ v₂ : ℂ) +
        (γ 0 0 : ℤ) * (τ : ℂ) + (γ 0 1 : ℤ) by ring,
    isPeriodLatticePoint_add_int_mul_add_int_iff]
  exact (not_isPeriodLatticePoint_fiveTermLatticeArgument_iff h v₁ v₂).2 hv
theorem fiveTerm_shifted_factor_ne_zero {γ : SL(2, ℤ)} {τ : ℝ}
    (h : IsAttractiveFixedPoint γ τ) (v₁ v₂ : ℤ)
    (hv : fiveTermCharacteristicResidue γ v₁ v₂ ≠ 0) :
    (1 : ℂ) - Complex.exp (2 * Real.pi * I *
      ((fiveTermLatticeArgument γ τ v₁ v₂ : ℂ) + v₁ * (τ : ℂ))) ≠ 0 := by
  have hlat : SigmaSLatticeFree τ (fiveTermLatticeArgument γ τ v₁ v₂) :=
    (sigmaSLatticeFree_iff_not_isPeriodLatticePoint _ _).2
      ((not_isPeriodLatticePoint_fiveTermLatticeArgument_iff h v₁ v₂).2 hv)
  exact hlat.one_sub_exp_ne_zero v₁
private theorem faddeevWord_shifted_matrix {bs : List ℤ} {τ : ℝ}
    (h : IsLetterWordFixedPoint bs τ) (m : ℤ) (z : ℂ)
    (hz : ¬ IsPeriodLatticePoint (τ : ℂ) z) :
    faddeevWord bs (m - letterWord bs 0 0) 0
        (z + (letterWord bs 0 0 : ℂ) * (τ : ℂ) + (letterWord bs 0 1 : ℂ)) τ =
      faddeevWord bs m 1 z τ := by
  have hdet : letterWord bs 0 0 * letterWord bs 1 1 -
      letterWord bs 0 1 * letterWord bs 1 0 = 1 := by
    have hd := Matrix.SpecialLinearGroup.det_coe (letterWord bs)
    rwa [Matrix.det_fin_two] at hd
  have hs := faddeevWord_add_lattice bs h.ne_nil (m - letterWord bs 0 0) 0
    (letterWord bs 0 0) (letterWord bs 0 1) h.periodsPos.slitPlane hz
  simpa only [sub_add_cancel, zero_add, hdet] using hs
private theorem faddeevWord_source_indices_one {bs : List ℤ} {τ : ℝ}
    (h : IsLetterWordFixedPoint bs τ) (u₁ u₂ : ℤ)
    (hu : fiveTermCharacteristicResidue (letterWord bs) u₁ u₂ ≠ 0) :
    faddeevWord bs (u₁ + 1) 1 (fiveTermLatticeArgument (letterWord bs) τ u₁ u₂) τ =
      faddeevWord bs u₁ 0 (fiveTermLatticeArgument (letterWord bs) τ u₁ u₂) τ := by
  have hz := (not_isPeriodLatticePoint_fiveTermLatticeArgument_iff
    h.fixedPoint u₁ u₂).2 hu
  have hfix : flt (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) = τ := by
    rw [← ofReal_flt]
    exact congrArg (fun x : ℝ => (x : ℂ)) h.fixedPoint.flt_eq
  have hsource : (fiveTermLatticeArgument (letterWord bs) τ u₁ u₂ : ℂ) /
      fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) -
        (fiveTermLatticeArgument (letterWord bs) τ u₁ u₂ : ℂ) =
      u₁ * (τ : ℂ) + u₂ := by
    rw [← ofReal_fltDenominator]
    exact_mod_cast fiveTermLatticeArgument_div_sub_self h.fixedPoint u₁ u₂
  have hphase : Complex.exp (2 * Real.pi * I *
        ((fiveTermLatticeArgument (letterWord bs) τ u₁ u₂ : ℂ) + u₁ * (τ : ℂ))) =
      Complex.exp (2 * Real.pi * I *
        ((fiveTermLatticeArgument (letterWord bs) τ u₁ u₂ : ℂ) /
          fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) + 0 * (τ : ℂ))) := by
    apply exp_two_pi_I_eq_of_sub_intCast _ _ (-u₂)
    push_cast
    linear_combination -hsource
  simpa only [add_zero, zero_add] using
    faddeevWord_indices_add bs h.ne_nil u₁ 0 1 h.periodsPos.slitPlane hfix hz
      (by simpa only [Int.cast_zero] using hphase)
private theorem faddeevWord_shifted_factor_div {bs : List ℤ} {τ : ℝ}
    (h : IsLetterWordFixedPoint bs τ) (v₁ v₂ : ℤ)
    (hv : fiveTermCharacteristicResidue (letterWord bs) v₁ v₂ ≠ 0) :
    (1 - Complex.exp (2 * Real.pi * I *
      ((fiveTermLatticeArgument (letterWord bs) τ v₁ v₂ : ℂ) + v₁ * (τ : ℂ)))) /
        faddeevWord bs v₁ 1 (fiveTermLatticeArgument (letterWord bs) τ v₁ v₂) τ =
      1 / faddeevWord bs v₁ 0
        (fiveTermLatticeArgument (letterWord bs) τ v₁ v₂) τ := by
  have hz := (not_isPeriodLatticePoint_fiveTermLatticeArgument_iff
    h.fixedPoint v₁ v₂).2 hv
  have hs := faddeevWord_index_add_one_left bs h.ne_nil v₁ 1
    h.periodsPos.slitPlane hz
  rw [faddeevWord_source_indices_one h v₁ v₂ hv] at hs
  apply (div_eq_div_iff
    (faddeevWord_ne_zero_of_notMem bs v₁ 1 h.periodsPos.slitPlane hz)
    (faddeevWord_ne_zero_of_notMem bs v₁ 0 h.periodsPos.slitPlane hz)).2
  simpa [mul_comm] using hs
private theorem fiveTerm_shifted_sum_argument (γ : SL(2, ℤ)) (τ : ℝ)
    (u₁ u₂ v₁ v₂ : ℤ) :
    (fiveTermLatticeArgument γ τ u₁ u₂ : ℂ) +
      (fiveTermShiftedParameter γ τ (fiveTermLatticeArgument γ τ v₁ v₂) : ℂ) =
      (fiveTermLatticeArgument γ τ (u₁ + v₁) (u₂ + v₂) : ℂ) +
        (γ 0 0 : ℂ) * (τ : ℂ) + (γ 0 1 : ℂ) := by
  have hadd : (fiveTermLatticeArgument γ τ u₁ u₂ : ℂ) +
      (fiveTermLatticeArgument γ τ v₁ v₂ : ℂ) =
        (fiveTermLatticeArgument γ τ (u₁ + v₁) (u₂ + v₂) : ℂ) := by
    exact_mod_cast (fiveTermLatticeArgument_add γ τ u₁ u₂ v₁ v₂).symm
  simp only [fiveTermShiftedParameter]
  push_cast
  rw [← hadd]
  ring
private theorem fiveTerm_shifted_sum_origin {bs : List ℤ} {τ : ℝ}
    (h : IsLetterWordFixedPoint bs τ) (u₁ u₂ v₁ v₂ : ℤ)
    (h₁ : u₁ + v₁ = letterWord bs 0 0 - 1)
    (h₂ : u₂ + v₂ = letterWord bs 0 1) :
    (fiveTermLatticeArgument (letterWord bs) τ u₁ u₂ : ℂ) +
      (fiveTermShiftedParameter (letterWord bs) τ
        (fiveTermLatticeArgument (letterWord bs) τ v₁ v₂) : ℂ) = 0 := by
  let γ := letterWord bs
  let ε := fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ
  have hε : ε ≠ 0 := h.fixedPoint.fltDenominator_pos.ne'
  have hε1 : ε - 1 ≠ 0 := ne_of_gt (by
    dsimp [ε]
    linarith [h.fixedPoint.one_lt_fltDenominator])
  have hfp : flt (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ = τ := h.fixedPoint.flt_eq
  have hfix := fltDenominator_mul_intCast_add_intCast_mul γ τ hε 0 1
  rw [hfp] at hfix
  simp only [Int.cast_zero, Int.cast_one, zero_add, one_mul, zero_mul] at hfix
  change ε * τ = (γ 0 1 : ℝ) + (γ 0 0 : ℝ) * τ at hfix
  have hpair : (((γ 0 0 - 1 : ℤ) : ℝ) * τ + γ 0 1) = (ε - 1) * τ := by
    push_cast
    linear_combination -hfix
  have harg : fiveTermLatticeArgument γ τ (γ 0 0 - 1) (γ 0 1) =
      -((γ 0 0 : ℝ) * τ + γ 0 1) := by
    rw [fiveTermLatticeArgument_eq h.fixedPoint, hpair]
    change -(ε * ((ε - 1) * τ)) / (ε - 1) =
      -((γ 0 0 : ℝ) * τ + γ 0 1)
    rw [show (γ 0 0 : ℝ) * τ + γ 0 1 = ε * τ by linear_combination -hfix]
    field_simp [hε1]
  rw [fiveTerm_shifted_sum_argument γ τ u₁ u₂ v₁ v₂, h₁, h₂, harg]
  push_cast
  ring
private theorem fiveTerm_shifted_sum_admissible {bs : List ℤ} {τ : ℝ}
    (h : IsLetterWordFixedPoint bs τ) (u₁ u₂ v₁ v₂ : ℤ)
    (huvZero : fiveTermCharacteristicResidue (letterWord bs) (u₁ + v₁) (u₂ + v₂) = 0 →
      u₁ + v₁ = letterWord bs 0 0 - 1 ∧ u₂ + v₂ = letterWord bs 0 1) :
    ¬ IsPeriodLatticePoint (τ : ℂ)
        ((fiveTermLatticeArgument (letterWord bs) τ u₁ u₂ : ℂ) +
          (fiveTermShiftedParameter (letterWord bs) τ
            (fiveTermLatticeArgument (letterWord bs) τ v₁ v₂) : ℂ)) ∨
      ((fiveTermLatticeArgument (letterWord bs) τ u₁ u₂ : ℂ) +
          (fiveTermShiftedParameter (letterWord bs) τ
            (fiveTermLatticeArgument (letterWord bs) τ v₁ v₂) : ℂ) = 0 ∧
        (v₁ - letterWord bs 0 0) + (u₁ + 1) = 0) := by
  by_cases hzero : fiveTermCharacteristicResidue (letterWord bs)
      (u₁ + v₁) (u₂ + v₂) = 0
  · obtain ⟨h₁, h₂⟩ := huvZero hzero
    exact Or.inr ⟨fiveTerm_shifted_sum_origin h u₁ u₂ v₁ v₂ h₁ h₂, by omega⟩
  · left
    rw [fiveTerm_shifted_sum_argument]
    rw [show (fiveTermLatticeArgument (letterWord bs) τ (u₁ + v₁) (u₂ + v₂) : ℂ) +
        (letterWord bs 0 0 : ℂ) * (τ : ℂ) + (letterWord bs 0 1 : ℂ) =
        (fiveTermLatticeArgument (letterWord bs) τ (u₁ + v₁) (u₂ + v₂) : ℂ) +
          (letterWord bs 0 0 : ℤ) * (τ : ℂ) + (letterWord bs 0 1 : ℤ) by norm_cast,
      isPeriodLatticePoint_add_int_mul_add_int_iff]
    exact (not_isPeriodLatticePoint_fiveTermLatticeArgument_iff h.fixedPoint _ _).2 hzero
private theorem faddeevWord_shifted_source {bs : List ℤ} {τ : ℝ}
    (h : IsLetterWordFixedPoint bs τ) (m v₁ v₂ : ℤ)
    (hv : fiveTermCharacteristicResidue (letterWord bs) v₁ v₂ ≠ 0) :
    faddeevWord bs (m - letterWord bs 0 0) 0
        (fiveTermShiftedParameter (letterWord bs) τ
          (fiveTermLatticeArgument (letterWord bs) τ v₁ v₂)) τ =
      faddeevWord bs m 1 (fiveTermLatticeArgument (letterWord bs) τ v₁ v₂) τ := by
  have hz := (not_isPeriodLatticePoint_fiveTermLatticeArgument_iff
    h.fixedPoint v₁ v₂).2 hv
  have hs := faddeevWord_shifted_matrix h m _ hz
  convert hs using 1
  simp [fiveTermShiftedParameter, add_assoc]
private theorem faddeevWord_shifted_source_sum {bs : List ℤ} {τ : ℝ}
    (h : IsLetterWordFixedPoint bs τ) (u₁ u₂ v₁ v₂ : ℤ)
    (huv : fiveTermCharacteristicResidue (letterWord bs) (u₁ + v₁) (u₂ + v₂) ≠ 0) :
    faddeevWord bs ((v₁ - letterWord bs 0 0) + (u₁ + 1)) 0
        ((fiveTermLatticeArgument (letterWord bs) τ u₁ u₂ : ℂ) +
          (fiveTermShiftedParameter (letterWord bs) τ
            (fiveTermLatticeArgument (letterWord bs) τ v₁ v₂) : ℂ)) τ =
      faddeevWord bs (u₁ + v₁ + 1) 1
        (fiveTermLatticeArgument (letterWord bs) τ (u₁ + v₁) (u₂ + v₂)) τ := by
  rw [fiveTerm_shifted_sum_argument]
  have hz := (not_isPeriodLatticePoint_fiveTermLatticeArgument_iff
    h.fixedPoint (u₁ + v₁) (u₂ + v₂)).2 huv
  simpa only [show (v₁ - letterWord bs 0 0) + (u₁ + 1) =
    (u₁ + v₁ + 1) - letterWord bs 0 0 by omega] using
      faddeevWord_shifted_matrix h (u₁ + v₁ + 1) _ hz
private theorem fiveTerm_shifted_value_nonzero {bs : List ℤ} {τ : ℝ}
    (h : IsLetterWordFixedPoint bs τ) (u₁ u₂ v₁ v₂ : ℤ)
    (hu : fiveTermCharacteristicResidue (letterWord bs) u₁ u₂ ≠ 0)
    (hv : fiveTermCharacteristicResidue (letterWord bs) v₁ v₂ ≠ 0)
    (huv : fiveTermCharacteristicResidue (letterWord bs) (u₁ + v₁) (u₂ + v₂) ≠ 0) :
    (1 - Complex.exp (2 * Real.pi * I *
      ((fiveTermLatticeArgument (letterWord bs) τ v₁ v₂ : ℂ) + v₁ * (τ : ℂ)))) *
      fiveTermWordClosedForm bs (u₁ + 1) (v₁ - letterWord bs 0 0)
        (fiveTermLatticeArgument (letterWord bs) τ u₁ u₂)
        (fiveTermShiftedParameter (letterWord bs) τ
          (fiveTermLatticeArgument (letterWord bs) τ v₁ v₂)) τ =
      (Real.sqrt (fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ) : ℂ) *
        finiteDilogE (letterWord bs) τ
          (fiveTermCharacteristicResidue (letterWord bs) (u₁ + v₁) (u₂ + v₂)) /
          (finiteDilogEMinus (letterWord bs) τ
              (fiveTermCharacteristicResidue (letterWord bs) u₁ u₂) *
            finiteDilogEMinus (letterWord bs) τ
              (fiveTermCharacteristicResidue (letterWord bs) v₁ v₂)) := by
  let γ := letterWord bs
  let R : ℂ := (Real.sqrt (fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ) : ℂ)
  let M : ℂ := etaMultiplier γ
  let U : ℂ := faddeevWord bs u₁ 0 (fiveTermLatticeArgument γ τ u₁ u₂) τ
  let V : ℂ := faddeevWord bs v₁ 0 (fiveTermLatticeArgument γ τ v₁ v₂) τ
  let W : ℂ := faddeevWord bs (u₁ + v₁) 0
    (fiveTermLatticeArgument γ τ (u₁ + v₁) (u₂ + v₂)) τ
  have hμ : M ≠ 0 := etaMultiplier_ne_zero γ
  have hU : U ≠ 0 := faddeevWord_ne_zero_of_notMem bs u₁ 0 h.periodsPos.slitPlane
    ((not_isPeriodLatticePoint_fiveTermLatticeArgument_iff h.fixedPoint u₁ u₂).2 hu)
  have hV : V ≠ 0 := faddeevWord_ne_zero_of_notMem bs v₁ 0 h.periodsPos.slitPlane
    ((not_isPeriodLatticePoint_fiveTermLatticeArgument_iff h.fixedPoint v₁ v₂).2 hv)
  have hshiftNum := faddeevWord_shifted_source_sum h u₁ u₂ v₁ v₂ huv
  have hshiftDen := faddeevWord_shifted_source h v₁ v₁ v₂ hv
  have hdiagNum := faddeevWord_source_indices_one h (u₁ + v₁) (u₂ + v₂) huv
  have hdiagDen := faddeevWord_source_indices_one h u₁ u₂ hu
  have hfactor := faddeevWord_shifted_factor_div h v₁ v₂ hv
  have hEu := etaMultiplier_mul_faddeevWord_latticeArgument h u₁ u₂ hu
  have hEv := etaMultiplier_mul_faddeevWord_latticeArgument h v₁ v₂ hv
  have hEw := etaMultiplier_mul_faddeevWord_latticeArgument h (u₁ + v₁) (u₂ + v₂) huv
  calc
    _ = (R / M) * (W / (V * U)) := by
      rw [fiveTermWordClosedForm, faddeevWord_zero_eq_etaMultiplier h.ne_nil
        h.two_le h.fixedPoint, hshiftNum, hshiftDen, hdiagNum, hdiagDen]
      exact FiniteFiveTerm.closedForm_algebra _ _ _ _ _ _ _ hfactor
    _ = _ := by
      rw [finiteDilogEMinus_of_ne_zero h.fixedPoint hu,
        finiteDilogEMinus_of_ne_zero h.fixedPoint hv,
        ← hEu, ← hEv, ← hEw]
      change R / M * (W / (V * U)) = R * (M * W) / ((M * U) * (M * V))
      field_simp [hμ, hU, hV]
private theorem fiveTerm_shifted_value_zero_left {bs : List ℤ} {τ : ℝ}
    (h : IsLetterWordFixedPoint bs τ) (v₁ v₂ : ℤ)
    (hv : fiveTermCharacteristicResidue (letterWord bs) v₁ v₂ ≠ 0) :
    (1 - Complex.exp (2 * Real.pi * I *
      ((fiveTermLatticeArgument (letterWord bs) τ v₁ v₂ : ℂ) + v₁ * (τ : ℂ)))) *
      (fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) *
        faddeevWord bs (v₁ - letterWord bs 0 0 + 1) 0
          (fiveTermShiftedParameter (letterWord bs) τ
            (fiveTermLatticeArgument (letterWord bs) τ v₁ v₂)) τ /
        faddeevWord bs (v₁ - letterWord bs 0 0) 0
          (fiveTermShiftedParameter (letterWord bs) τ
            (fiveTermLatticeArgument (letterWord bs) τ v₁ v₂)) τ) =
      (Real.sqrt (fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ) : ℂ) *
        finiteDilogE (letterWord bs) τ
          (fiveTermCharacteristicResidue (letterWord bs) v₁ v₂) /
          (finiteDilogEMinus (letterWord bs) τ 0 *
            finiteDilogEMinus (letterWord bs) τ
              (fiveTermCharacteristicResidue (letterWord bs) v₁ v₂)) := by
  have hz := (not_isPeriodLatticePoint_fiveTermLatticeArgument_iff
    h.fixedPoint v₁ v₂).2 hv
  have hV : faddeevWord bs v₁ 0
      (fiveTermLatticeArgument (letterWord bs) τ v₁ v₂) τ ≠ 0 :=
    faddeevWord_ne_zero_of_notMem bs v₁ 0 h.periodsPos.slitPlane hz
  have hshiftNum := faddeevWord_shifted_source h (v₁ + 1) v₁ v₂ hv
  have hshiftDen := faddeevWord_shifted_source h v₁ v₁ v₂ hv
  have hdiag := faddeevWord_source_indices_one h v₁ v₂ hv
  have hfactor := faddeevWord_shifted_factor_div h v₁ v₂ hv
  have hs : (Real.sqrt (fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ) : ℂ) ≠ 0 := by
    exact_mod_cast Real.sqrt_ne_zero'.mpr h.fixedPoint.fltDenominator_pos
  have hE : finiteDilogE (letterWord bs) τ
      (fiveTermCharacteristicResidue (letterWord bs) v₁ v₂) ≠ 0 :=
    finiteDilogE_ne_zero h.fixedPoint
      (fiveTermCharacteristicResidue_mem h.fixedPoint v₁ v₂)
  have hsq : (Real.sqrt (fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ) : ℂ) ^ 2 =
      fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) := by
    rw [← ofReal_fltDenominator]
    exact_mod_cast Real.sq_sqrt h.fixedPoint.fltDenominator_pos.le
  rw [show v₁ - letterWord bs 0 0 + 1 = (v₁ + 1) - letterWord bs 0 0 by omega,
    hshiftNum, hshiftDen, hdiag]
  calc
    _ = fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) *
        faddeevWord bs v₁ 0 (fiveTermLatticeArgument (letterWord bs) τ v₁ v₂) τ *
        ((1 - Complex.exp (2 * Real.pi * I *
          ((fiveTermLatticeArgument (letterWord bs) τ v₁ v₂ : ℂ) + v₁ * (τ : ℂ)))) /
          faddeevWord bs v₁ 1
            (fiveTermLatticeArgument (letterWord bs) τ v₁ v₂) τ) := by ring
    _ = fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) := by
      rw [hfactor]
      field_simp [hV]
    _ = _ := by
      rw [finiteDilogEMinus_zero, finiteDilogEMinus_of_ne_zero h.fixedPoint hv]
      field_simp [hs, hE]
      rw [← hsq]
      push_cast
      field_simp [hs]
private theorem fiveTerm_shifted_value_zero_sum {bs : List ℤ} {τ : ℝ}
    (h : IsLetterWordFixedPoint bs τ) (u₁ u₂ v₁ v₂ : ℤ)
    (hu : fiveTermCharacteristicResidue (letterWord bs) u₁ u₂ ≠ 0)
    (hv : fiveTermCharacteristicResidue (letterWord bs) v₁ v₂ ≠ 0)
    (hzero : fiveTermCharacteristicResidue (letterWord bs) (u₁ + v₁) (u₂ + v₂) = 0)
    (h₁ : u₁ + v₁ = letterWord bs 0 0 - 1)
    (h₂ : u₂ + v₂ = letterWord bs 0 1) :
    (1 - Complex.exp (2 * Real.pi * I *
      ((fiveTermLatticeArgument (letterWord bs) τ v₁ v₂ : ℂ) + v₁ * (τ : ℂ)))) *
      fiveTermWordClosedForm bs (u₁ + 1) (v₁ - letterWord bs 0 0)
        (fiveTermLatticeArgument (letterWord bs) τ u₁ u₂)
        (fiveTermShiftedParameter (letterWord bs) τ
          (fiveTermLatticeArgument (letterWord bs) τ v₁ v₂)) τ =
      (Real.sqrt (fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ) : ℂ) *
        finiteDilogE (letterWord bs) τ
          (fiveTermCharacteristicResidue (letterWord bs) (u₁ + v₁) (u₂ + v₂)) /
          (finiteDilogEMinus (letterWord bs) τ
              (fiveTermCharacteristicResidue (letterWord bs) u₁ u₂) *
            finiteDilogEMinus (letterWord bs) τ
              (fiveTermCharacteristicResidue (letterWord bs) v₁ v₂)) := by
  let γ := letterWord bs
  let R : ℂ := (Real.sqrt (fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ) : ℂ)
  let M : ℂ := etaMultiplier γ
  let U : ℂ := faddeevWord bs u₁ 0 (fiveTermLatticeArgument γ τ u₁ u₂) τ
  let V : ℂ := faddeevWord bs v₁ 0 (fiveTermLatticeArgument γ τ v₁ v₂) τ
  have hμ : M ≠ 0 := etaMultiplier_ne_zero γ
  have hU : U ≠ 0 := faddeevWord_ne_zero_of_notMem bs u₁ 0 h.periodsPos.slitPlane
    ((not_isPeriodLatticePoint_fiveTermLatticeArgument_iff h.fixedPoint u₁ u₂).2 hu)
  have hV : V ≠ 0 := faddeevWord_ne_zero_of_notMem bs v₁ 0 h.periodsPos.slitPlane
    ((not_isPeriodLatticePoint_fiveTermLatticeArgument_iff h.fixedPoint v₁ v₂).2 hv)
  have harg := fiveTerm_shifted_sum_origin h u₁ u₂ v₁ v₂ h₁ h₂
  have hidx : (v₁ - γ 0 0) + (u₁ + 1) = 0 := by
    change (v₁ - letterWord bs 0 0) + (u₁ + 1) = 0
    omega
  have hshiftDen := faddeevWord_shifted_source h v₁ v₁ v₂ hv
  have hdiagDen := faddeevWord_source_indices_one h u₁ u₂ hu
  have hfactor := faddeevWord_shifted_factor_div h v₁ v₂ hv
  have hEu := etaMultiplier_mul_faddeevWord_latticeArgument h u₁ u₂ hu
  have hEv := etaMultiplier_mul_faddeevWord_latticeArgument h v₁ v₂ hv
  calc
    _ = (R / M) * ((R / M) / (V * U)) := by
      rw [fiveTermWordClosedForm, hidx, harg,
        faddeevWord_zero_eq_etaMultiplier h.ne_nil h.two_le h.fixedPoint,
        hshiftDen, hdiagDen]
      exact FiniteFiveTerm.closedForm_algebra _ _ _ _ _ _ _ hfactor
    _ = _ := by
      rw [hzero, finiteDilogE_zero, finiteDilogEMinus_of_ne_zero h.fixedPoint hu,
        finiteDilogEMinus_of_ne_zero h.fixedPoint hv, ← hEu, ← hEv]
      change R / M * ((R / M) / (V * U)) = R * R / ((M * U) * (M * V))
      field_simp [hμ, hU, hV]
theorem tendsto_closedFormUHPContinued_letterWord_shifted {bs : List ℤ} {τ : ℝ}
    (h : IsLetterWordFixedPoint bs τ) (u₁ u₂ v₁ v₂ : ℤ)
    (hv0 : fiveTermCharacteristicResidue (letterWord bs) v₁ v₂ ≠ 0)
    (huZero : fiveTermCharacteristicResidue (letterWord bs) u₁ u₂ = 0 → u₁ = 0 ∧ u₂ = 0)
    (huvZero : fiveTermCharacteristicResidue (letterWord bs) (u₁ + v₁) (u₂ + v₂) = 0 →
      u₁ + v₁ = letterWord bs 0 0 - 1 ∧ u₂ + v₂ = letterWord bs 0 1) :
    Tendsto (fun τ' : ℂ => fiveTermClosedFormUHPContinued (letterWord bs)
        (u₁ + 1) (v₁ - letterWord bs 0 0)
        (fiveTermShiftedParameter (letterWord bs) τ
          (fiveTermLatticeArgument (letterWord bs) τ v₁ v₂)) τ'
        (fiveTermLatticeArgument (letterWord bs) τ u₁ u₂))
      (𝓝[{τ' : ℂ | 0 < τ'.im}] (τ : ℂ))
      (𝓝 (((Real.sqrt (fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ) : ℂ) *
          finiteDilogE (letterWord bs) τ
            (fiveTermCharacteristicResidue (letterWord bs) (u₁ + v₁) (u₂ + v₂)) /
          (finiteDilogEMinus (letterWord bs) τ
              (fiveTermCharacteristicResidue (letterWord bs) u₁ u₂) *
            finiteDilogEMinus (letterWord bs) τ
              (fiveTermCharacteristicResidue (letterWord bs) v₁ v₂))) /
        (1 - Complex.exp (2 * Real.pi * I *
          ((fiveTermLatticeArgument (letterWord bs) τ v₁ v₂ : ℂ) + v₁ * (τ : ℂ)))))) := by
  let γ := letterWord bs
  let P : ℂ := 1 - Complex.exp (2 * Real.pi * I *
    ((fiveTermLatticeArgument γ τ v₁ v₂ : ℂ) + v₁ * (τ : ℂ)))
  let Q : ℂ := (Real.sqrt (fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ) : ℂ) *
    finiteDilogE γ τ (fiveTermCharacteristicResidue γ (u₁ + v₁) (u₂ + v₂)) /
      (finiteDilogEMinus γ τ (fiveTermCharacteristicResidue γ u₁ u₂) *
        finiteDilogEMinus γ τ (fiveTermCharacteristicResidue γ v₁ v₂))
  change Tendsto _ _ (𝓝 (Q / P))
  have hP : P ≠ 0 := fiveTerm_shifted_factor_ne_zero h.fixedPoint v₁ v₂ hv0
  have hy := not_isPeriodLatticePoint_fiveTermShiftedParameter h.fixedPoint v₁ v₂ hv0
  by_cases hu : fiveTermCharacteristicResidue γ u₁ u₂ = 0
  · obtain ⟨hu₁, hu₂⟩ := huZero hu
    subst u₁
    subst u₂
    have hzero : fiveTermCharacteristicResidue γ 0 0 = 0 := by
      funext i
      fin_cases i <;>
        simp [fiveTermCharacteristicResidue, latticeCharacteristic, Matrix.mulVec,
          dotProduct, Fin.sum_univ_two]
    have hvalue : fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) *
        faddeevWord bs (v₁ - γ 0 0 + 1) 0
          (fiveTermShiftedParameter γ τ (fiveTermLatticeArgument γ τ v₁ v₂)) τ /
        faddeevWord bs (v₁ - γ 0 0) 0
          (fiveTermShiftedParameter γ τ (fiveTermLatticeArgument γ τ v₁ v₂)) τ =
          Q / P := by
      apply (eq_div_iff hP).2
      simpa only [P, Q, zero_add, hzero, mul_comm] using
        fiveTerm_shifted_value_zero_left h v₁ v₂ hv0
    have hlim := tendsto_closedFormUHPContinued_letterWord_zero_left
      bs h.ne_nil h.periodsPos (v₁ - γ 0 0)
      (fiveTermShiftedParameter γ τ (fiveTermLatticeArgument γ τ v₁ v₂)) hy
    rw [hvalue] at hlim
    simpa [γ, fiveTermLatticeArgument] using hlim
  · have hw := (not_isPeriodLatticePoint_fiveTermLatticeArgument_iff
      h.fixedPoint u₁ u₂).2 hu
    have hlim := tendsto_closedFormUHPContinued_letterWord bs h.ne_nil h.periodsPos
      (u₁ + 1) (v₁ - γ 0 0)
      (fiveTermLatticeArgument γ τ u₁ u₂)
      (fiveTermShiftedParameter γ τ (fiveTermLatticeArgument γ τ v₁ v₂))
      hw hy (fiveTerm_shifted_sum_admissible h u₁ u₂ v₁ v₂ huvZero)
    have hvalue : fiveTermWordClosedForm bs (u₁ + 1) (v₁ - γ 0 0)
        (fiveTermLatticeArgument γ τ u₁ u₂)
        (fiveTermShiftedParameter γ τ (fiveTermLatticeArgument γ τ v₁ v₂)) τ =
          Q / P := by
      apply (eq_div_iff hP).2
      by_cases huv : fiveTermCharacteristicResidue γ (u₁ + v₁) (u₂ + v₂) = 0
      · obtain ⟨h₁, h₂⟩ := huvZero huv
        simpa only [P, Q, mul_comm] using
          fiveTerm_shifted_value_zero_sum h u₁ u₂ v₁ v₂ hu hv0 huv h₁ h₂
      · simpa only [P, Q, mul_comm] using
          fiveTerm_shifted_value_nonzero h u₁ u₂ v₁ v₂ hu hv0 huv
    rw [hvalue] at hlim
    exact hlim
end SIC
end
end

section
noncomputable section
open Complex Filter MeasureTheory Set
open scoped Topology MatrixGroups
namespace SIC
private lemma aestronglyMeasurable_fiveTermWordKernel_affine (bs : List ℤ) (hbs : bs ≠ [])
    (ℓ p m : ℤ) (w y τ c b : ℂ) (hτ : 0 < τ.im) (hc : c ≠ 0) :
    AEStronglyMeasurable (fun t : ℝ =>
      fiveTermWordKernel bs ℓ p w y τ m (c * t + b)) := by
  have hz : Measurable (fun t : ℝ => c * (t : ℂ) + b) := by fun_prop
  have hk : Measurable (fun t : ℝ =>
      fiveTermKernelUHP (letterWord bs) ℓ p w y τ m (c * t + b)) :=
    (measurable_fiveTermKernelUHP (letterWord bs) ℓ p w y τ hτ m).comp hz
  exact hk.aestronglyMeasurable.congr
    (ae_fiveTermKernelUHP_eq_fiveTermWordKernel bs hbs ℓ p m w y τ c b hτ hc)
theorem aestronglyMeasurable_fiveTermWordKernel (bs : List ℤ) (hbs : bs ≠ [])
    (ℓ p m : ℤ) (w y τ : ℂ) (hτ : 0 < τ.im) (x : ℝ) :
    AEStronglyMeasurable (fun t : ℝ =>
      fiveTermWordKernel bs ℓ p w y τ m ((x : ℂ) + t * I)) := by
  have h := aestronglyMeasurable_fiveTermWordKernel_affine
    bs hbs ℓ p m w y τ I x hτ Complex.I_ne_zero
  have harg (t : ℝ) : I * (t : ℂ) + x = (x : ℂ) + t * I := by ring
  simpa only [harg] using h
private lemma intervalIntegral_fiveTermKernelUHP_eq_word_affine (bs : List ℤ) (hbs : bs ≠ [])
    (ℓ p m : ℤ) (w y τ c b k : ℂ) (s₁ s₂ : ℝ)
    (hτ : 0 < τ.im) (hc : c ≠ 0) :
    (∫ t in s₁..s₂,
      fiveTermKernelUHP (letterWord bs) ℓ p w y τ m (c * t + b) * k) =
      ∫ t in s₁..s₂,
        fiveTermWordKernel bs ℓ p w y τ m (c * t + b) * k := by
  apply intervalIntegral.integral_congr_ae
  filter_upwards [ae_fiveTermKernelUHP_eq_fiveTermWordKernel
    bs hbs ℓ p m w y τ c b hτ hc] with t ht _
  rw [ht]
private theorem tendsto_intervalIntegral_kernelUHP_letterWord (bs : List ℤ) (hbs : bs ≠ [])
    {τ₀ : ℝ} (hτ₀ : FaddeevWordPeriodsPos bs τ₀) (ℓ p m : ℤ) (w y x a b : ℝ)
    (hx : IsRegularPeriodLatticeCrossing τ₀ y x) :
    Tendsto (fun τ : ℂ => ∫ t in a..b,
        fiveTermKernelUHP (letterWord bs) ℓ p w y τ m ((x : ℂ) + t * I) * I)
      (𝓝[{τ : ℂ | 0 < τ.im}] (τ₀ : ℂ))
      (𝓝 (∫ t in a..b, fiveTermWordKernel bs ℓ p w y τ₀ m ((x : ℂ) + t * I) * I)) := by
  let U : Set ℂ := {τ | 0 < τ.im}
  have hf : ∀ t ∈ Set.uIcc a b, ContinuousAt
      (fun q : ℝ × ℂ =>
        fiveTermWordKernel bs ℓ p w y q.2 m (x + q.1 * I) * I)
      (t, (τ₀ : ℂ)) := by
    intro t _
    exact (continuousAt_fiveTermWordKernel_vertical bs hτ₀ ℓ p m w y x t hx).mul
      continuousAt_const
  have hmeas : ∀ᶠ τ in 𝓝[U] (τ₀ : ℂ),
      AEStronglyMeasurable (fun t : ℝ =>
        fiveTermWordKernel bs ℓ p w y τ m (x + t * I) * I)
        (volume.restrict (Set.uIoc a b)) := by
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    exact ((aestronglyMeasurable_fiveTermWordKernel bs hbs ℓ p m w y τ hτ x).mul_const I)
      |>.restrict
  have hlim := tendsto_intervalIntegral_of_continuousAt_prod
    nhdsWithin_le_nhds a b hf hmeas
  have heq : (fun τ : ℂ => ∫ t in a..b,
      fiveTermKernelUHP (letterWord bs) ℓ p w y τ m (x + t * I) * I) =ᶠ[
      𝓝[U] (τ₀ : ℂ)] (fun τ : ℂ => ∫ t in a..b,
      fiveTermWordKernel bs ℓ p w y τ m (x + t * I) * I) := by
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    have h := intervalIntegral_fiveTermKernelUHP_eq_word_affine
      bs hbs ℓ p m w y τ I x I a b hτ Complex.I_ne_zero
    have harg (t : ℝ) : I * (t : ℂ) + x = (x : ℂ) + t * I := by ring
    simpa only [harg] using h
  exact hlim.congr' heq.symm
private lemma continuousAt_fiveTermWordKernel_horizontal (bs : List ℤ) {τ₀ : ℝ}
    (hτ₀ : FaddeevWordPeriodsPos bs τ₀) (ℓ p m : ℤ)
    (w y a s : ℝ) (ha : a ≠ 0) :
    ContinuousAt (fun q : ℝ × ℂ =>
      fiveTermWordKernel bs ℓ p w y q.2 m (q.1 + a * I)) (s, (τ₀ : ℂ)) := by
  have hz_im : (((s : ℂ) + a * I)).im = a := by simp
  have hzy_im : ((((s : ℂ) + a * I) + y)).im = a := by simp
  have hz_nonzero : (((s : ℂ) + a * I)).im ≠ 0 := by
    rw [hz_im]
    exact ha
  have hzy_nonzero : ((((s : ℂ) + a * I) + y)).im ≠ 0 := by
    rw [hzy_im]
    exact ha
  have hz := not_isPeriodLatticePoint_of_im_ne_zero
    ((s : ℂ) + a * I) τ₀ hz_nonzero
  have hzy := not_isPeriodLatticePoint_of_im_ne_zero
    (((s : ℂ) + a * I) + y) τ₀ hzy_nonzero
  have h := continuousAt_fiveTermWordKernel bs hτ₀ ℓ p m w y ((s : ℂ) + a * I) hz hzy
  have harg : ContinuousAt (fun q : ℝ × ℂ =>
      ((q.1 : ℂ) + a * I, q.2)) (s, (τ₀ : ℂ)) := by fun_prop
  simpa only [Function.comp_def] using h.comp_of_eq harg rfl
private theorem tendsto_intervalIntegral_kernelUHP_letterWord_horizontal (bs : List ℤ)
    (hbs : bs ≠ []) {τ₀ : ℝ} (hτ₀ : FaddeevWordPeriodsPos bs τ₀) (ℓ p m : ℤ)
    (w y a s₁ s₂ : ℝ) (ha : a ≠ 0) :
    Tendsto (fun τ : ℂ => ∫ s in s₁..s₂,
        fiveTermKernelUHP (letterWord bs) ℓ p w y τ m ((s : ℂ) + a * I))
      (𝓝[{τ : ℂ | 0 < τ.im}] (τ₀ : ℂ))
      (𝓝 (∫ s in s₁..s₂, fiveTermWordKernel bs ℓ p w y τ₀ m ((s : ℂ) + a * I))) := by
  let U : Set ℂ := {τ | 0 < τ.im}
  have hf : ∀ s ∈ Set.uIcc s₁ s₂, ContinuousAt
      (fun q : ℝ × ℂ =>
        fiveTermWordKernel bs ℓ p w y q.2 m (q.1 + a * I))
      (s, (τ₀ : ℂ)) := by
    intro s _
    exact continuousAt_fiveTermWordKernel_horizontal bs hτ₀ ℓ p m w y a s ha
  have hmeas : ∀ᶠ τ in 𝓝[U] (τ₀ : ℂ),
      AEStronglyMeasurable (fun s : ℝ =>
        fiveTermWordKernel bs ℓ p w y τ m (s + a * I))
        (volume.restrict (Set.uIoc s₁ s₂)) := by
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    have h := aestronglyMeasurable_fiveTermWordKernel_affine
      bs hbs ℓ p m w y τ 1 (a * I) hτ one_ne_zero
    simpa only [one_mul] using (h.restrict (s := Set.uIoc s₁ s₂))
  have hlim := tendsto_intervalIntegral_of_continuousAt_prod
    nhdsWithin_le_nhds s₁ s₂ hf hmeas
  have heq : (fun τ : ℂ => ∫ s in s₁..s₂,
      fiveTermKernelUHP (letterWord bs) ℓ p w y τ m (s + a * I)) =ᶠ[
      𝓝[U] (τ₀ : ℂ)] (fun τ : ℂ => ∫ s in s₁..s₂,
      fiveTermWordKernel bs ℓ p w y τ m (s + a * I)) := by
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    have h := intervalIntegral_fiveTermKernelUHP_eq_word_affine
      bs hbs ℓ p m w y τ 1 (a * I) 1 s₁ s₂ hτ one_ne_zero
    simpa only [one_mul, mul_one] using h
  exact hlim.congr' heq.symm
theorem tendsto_rectBoundaryIntegral_kernelUHP_letterWord (bs : List ℤ)
    (hbs : bs ≠ []) {τ₀ : ℝ} (hτ₀ : FaddeevWordPeriodsPos bs τ₀) (ℓ p m : ℤ) (w y : ℝ)
    (z₁ z₂ : ℂ) (h₁ : z₁.im ≠ 0) (h₂ : z₂.im ≠ 0)
    (hx₁ : IsRegularPeriodLatticeCrossing τ₀ y z₁.re)
    (hx₂ : IsRegularPeriodLatticeCrossing τ₀ y z₂.re) :
    Tendsto (fun τ : ℂ =>
        rectBoundaryIntegral (fiveTermKernelUHP (letterWord bs) ℓ p w y τ m) z₁ z₂)
      (𝓝[{τ : ℂ | 0 < τ.im}] (τ₀ : ℂ))
      (𝓝 (rectBoundaryIntegral (fiveTermWordKernel bs ℓ p w y τ₀ m) z₁ z₂)) := by
  have hbottom := tendsto_intervalIntegral_kernelUHP_letterWord_horizontal
    bs hbs hτ₀ ℓ p m w y z₁.im z₁.re z₂.re h₁
  have htop := tendsto_intervalIntegral_kernelUHP_letterWord_horizontal
    bs hbs hτ₀ ℓ p m w y z₂.im z₁.re z₂.re h₂
  have hright := tendsto_intervalIntegral_kernelUHP_letterWord
    bs hbs hτ₀ ℓ p m w y z₂.re z₁.im z₂.im hx₂
  have hleft := tendsto_intervalIntegral_kernelUHP_letterWord
    bs hbs hτ₀ ℓ p m w y z₁.re z₁.im z₂.im hx₁
  simp only [intervalIntegral.integral_mul_const] at hright hleft
  simpa only [rectBoundaryIntegral, smul_eq_mul, mul_comm I] using
    ((hbottom.sub htop).add hright).sub hleft
end SIC
end
end

section
noncomputable section
open Complex Filter Topology MeasureTheory Set
open scoped MatrixGroups
namespace SIC
private lemma eventually_aestronglyMeasurable_fiveTermWordKernel
    (bs : List ℤ) (hbs : bs ≠ []) (ℓ p m : ℤ) (w y x : ℝ) {τ₀ : ℝ} :
    ∀ᶠ τ in 𝓝[{q : ℂ | 0 < q.im}] (τ₀ : ℂ),
      AEStronglyMeasurable (fun t : ℝ =>
        fiveTermWordKernel bs ℓ p w y τ m ((x : ℂ) + t * I)) := by
  filter_upwards [self_mem_nhdsWithin] with τ hτ
  exact aestronglyMeasurable_fiveTermWordKernel bs hbs ℓ p m w y τ hτ x
private lemma exists_eventually_upperTail_fiveTermWordKernel
    (bs : List ℤ) {τ₀ : ℝ} (hτ₀ : FaddeevWordPeriodsPos bs τ₀)
    (ℓ p m : ℤ) (w y x : ℝ)
    (hRate : 0 < fiveTermUpperRate (letterWord bs) ℓ w τ₀) :
    ∃ C κ T : ℝ, 0 < κ ∧
      ∀ᶠ τ in 𝓝[{q : ℂ | 0 < q.im}] (τ₀ : ℂ), ∀ t : ℝ, T ≤ t →
        ‖fiveTermWordKernel bs ℓ p w y τ m ((x : ℂ) + t * I)‖ ≤
          C * Real.exp (-κ * t) := by
  obtain ⟨ε, C, κ, T, hε, _, hκ, _, hbound⟩ :=
    exists_norm_fiveTermWordKernel_upper bs hτ₀ ℓ p m w y x hRate
  exact ⟨C, κ, T, hκ, eventually_tail_bound_of_uniform hε
    (fun τ t => fiveTermWordKernel bs ℓ p w y τ m ((x : ℂ) + t * I))
    (fun t => T ≤ t) (fun t => C * Real.exp (-κ * t)) hbound⟩
private lemma exists_eventually_lowerTail_fiveTermWordKernel
    (bs : List ℤ) (hbs : bs ≠ []) {τ₀ : ℝ}
    (hτ₀ : FaddeevWordPeriodsPos bs τ₀) (ℓ p m : ℤ) (w y x : ℝ)
    (hRate : fiveTermLowerRate (letterWord bs) ℓ p w y τ₀ < 0) :
    ∃ C κ T : ℝ, 0 < κ ∧
      ∀ᶠ τ in 𝓝[{q : ℂ | 0 < q.im}] (τ₀ : ℂ), ∀ t : ℝ, t ≤ -T →
        ‖fiveTermWordKernel bs ℓ p w y τ m ((x : ℂ) + t * I)‖ ≤
          C * Real.exp (κ * t) := by
  obtain ⟨ε, C, κ, T, hε, _, hκ, _, hbound⟩ :=
    exists_norm_fiveTermWordKernel_lower bs hbs hτ₀ ℓ p m w y x hRate
  exact ⟨C, κ, T, hκ, eventually_tail_bound_of_uniform hε
    (fun τ t => fiveTermWordKernel bs ℓ p w y τ m ((x : ℂ) + t * I))
    (fun t => t ≤ -T) (fun t => C * Real.exp (κ * t)) hbound⟩
private lemma fiveTermWordKernel_convergence_data
    (bs : List ℤ) (hbs : bs ≠ []) {τ₀ : ℝ}
    (hτ₀ : FaddeevWordPeriodsPos bs τ₀) (ℓ p m : ℤ) (w y x : ℝ)
    (hx : IsRegularPeriodLatticeCrossing τ₀ y x)
    (hupper : 0 < fiveTermUpperRate (letterWord bs) ℓ w τ₀)
    (hlower : fiveTermLowerRate (letterWord bs) ℓ p w y τ₀ < 0) :
    (∀ t, ContinuousAt (fun q : ℝ × ℂ =>
      fiveTermWordKernel bs ℓ p w y q.2 m ((x : ℂ) + q.1 * I)) (t, (τ₀ : ℂ))) ∧
    (∀ᶠ τ in 𝓝[{q : ℂ | 0 < q.im}] (τ₀ : ℂ),
      AEStronglyMeasurable (fun t : ℝ =>
        fiveTermWordKernel bs ℓ p w y τ m ((x : ℂ) + t * I))) ∧
    (∃ C κ T : ℝ, 0 < κ ∧
      ∀ᶠ τ in 𝓝[{q : ℂ | 0 < q.im}] (τ₀ : ℂ), ∀ t : ℝ, T ≤ t →
        ‖fiveTermWordKernel bs ℓ p w y τ m ((x : ℂ) + t * I)‖ ≤
          C * Real.exp (-κ * t)) ∧
    (∃ C κ T : ℝ, 0 < κ ∧
      ∀ᶠ τ in 𝓝[{q : ℂ | 0 < q.im}] (τ₀ : ℂ), ∀ t : ℝ, t ≤ -T →
        ‖fiveTermWordKernel bs ℓ p w y τ m ((x : ℂ) + t * I)‖ ≤
          C * Real.exp (κ * t)) := by
  exact ⟨(fun t => continuousAt_fiveTermWordKernel_vertical bs hτ₀ ℓ p m w y x t hx),
    eventually_aestronglyMeasurable_fiveTermWordKernel bs hbs ℓ p m w y x,
    exists_eventually_upperTail_fiveTermWordKernel bs hτ₀ ℓ p m w y x hupper,
    exists_eventually_lowerTail_fiveTermWordKernel bs hbs hτ₀ ℓ p m w y x hlower⟩
private theorem tendsto_integral_fiveTermWordKernel (bs : List ℤ) (hbs : bs ≠ []) {τ₀ : ℝ}
    (hτ₀ : FaddeevWordPeriodsPos bs τ₀) (ℓ p m : ℤ) (w y x : ℝ)
    (hx : IsRegularPeriodLatticeCrossing τ₀ y x)
    (hupper : 0 < fiveTermUpperRate (letterWord bs) ℓ w τ₀)
    (hlower : fiveTermLowerRate (letterWord bs) ℓ p w y τ₀ < 0) :
    Tendsto (fun τ : ℂ => ∫ t : ℝ, fiveTermWordKernel bs ℓ p w y τ m ((x : ℂ) + t * I))
      (𝓝[{q : ℂ | 0 < q.im}] (τ₀ : ℂ))
      (𝓝 (∫ t : ℝ, fiveTermWordKernel bs ℓ p w y τ₀ m ((x : ℂ) + t * I))) := by
  obtain ⟨hcont, hmeas, hu, hl⟩ :=
    fiveTermWordKernel_convergence_data bs hbs hτ₀ ℓ p m w y x hx hupper hlower
  exact tendsto_integral_of_exp_tails
    (f := fun q : ℝ × ℂ => fiveTermWordKernel bs ℓ p w y q.2 m ((x : ℂ) + q.1 * I))
    nhdsWithin_le_nhds hcont hmeas hu hl
private lemma tendsto_integral_fiveTermKernelUHP_letterWord_bare
    (bs : List ℤ) (hbs : bs ≠ []) {τ₀ : ℝ}
    (hτ₀ : FaddeevWordPeriodsPos bs τ₀) (ℓ p m : ℤ) (w y x : ℝ)
    (hx : IsRegularPeriodLatticeCrossing τ₀ y x)
    (hupper : 0 < fiveTermUpperRate (letterWord bs) ℓ w τ₀)
    (hlower : fiveTermLowerRate (letterWord bs) ℓ p w y τ₀ < 0) :
    Tendsto (fun τ : ℂ => ∫ t : ℝ,
        fiveTermKernelUHP (letterWord bs) ℓ p w y τ m ((x : ℂ) + t * I))
      (𝓝[{q : ℂ | 0 < q.im}] (τ₀ : ℂ))
      (𝓝 (∫ t : ℝ, fiveTermWordKernel bs ℓ p w y τ₀ m ((x : ℂ) + t * I))) := by
  have heq : (fun τ : ℂ => ∫ t : ℝ,
      fiveTermKernelUHP (letterWord bs) ℓ p w y τ m ((x : ℂ) + t * I)) =ᶠ[
      𝓝[{q : ℂ | 0 < q.im}] (τ₀ : ℂ)] (fun τ : ℂ => ∫ t : ℝ,
        fiveTermWordKernel bs ℓ p w y τ m ((x : ℂ) + t * I)) := by
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    apply integral_congr_ae
    change ∀ᵐ t : ℝ,
      fiveTermKernelUHP (letterWord bs) ℓ p w y τ m ((x : ℂ) + t * I) =
        fiveTermWordKernel bs ℓ p w y τ m ((x : ℂ) + t * I)
    simpa only [mul_comm, add_comm] using
      (ae_fiveTermKernelUHP_eq_fiveTermWordKernel bs hbs ℓ p m w y τ I x hτ I_ne_zero)
  exact (tendsto_integral_fiveTermWordKernel
    bs hbs hτ₀ ℓ p m w y x hx hupper hlower).congr' heq.symm
private theorem tendsto_integral_fiveTermKernelUHP_letterWord (bs : List ℤ) (hbs : bs ≠ []) {τ₀ : ℝ}
    (hτ₀ : FaddeevWordPeriodsPos bs τ₀) (ℓ p m : ℤ) (w y x : ℝ)
    (hx : IsRegularPeriodLatticeCrossing τ₀ y x)
    (hupper : 0 < fiveTermUpperRate (letterWord bs) ℓ w τ₀)
    (hlower : fiveTermLowerRate (letterWord bs) ℓ p w y τ₀ < 0) :
    Tendsto (fun τ : ℂ => ∫ t : ℝ,
        fiveTermKernelUHP (letterWord bs) ℓ p w y τ m ((x : ℂ) + t * I) * I)
      (𝓝[{q : ℂ | 0 < q.im}] (τ₀ : ℂ))
      (𝓝 (∫ t : ℝ, fiveTermWordKernel bs ℓ p w y τ₀ m ((x : ℂ) + t * I) * I)) := by
  simpa only [integral_mul_const] using
    (tendsto_integral_fiveTermKernelUHP_letterWord_bare
      bs hbs hτ₀ ℓ p m w y x hx hupper hlower).mul_const I
theorem tendsto_fiveTermIntegralSumUHP_letterWord (bs : List ℤ) (hbs : bs ≠ []) {τ₀ : ℝ}
    (hτ₀ : FaddeevWordPeriodsPos bs τ₀) (ℓ p : ℤ) (w y : ℝ)
    (x : FiveTermIndex (letterWord bs) → ℝ)
    (hx : ∀ m, IsRegularPeriodLatticeCrossing τ₀ y (x m))
    (hupper : 0 < fiveTermUpperRate (letterWord bs) ℓ w τ₀)
    (hlower : fiveTermLowerRate (letterWord bs) ℓ p w y τ₀ < 0) :
    Tendsto (fun τ : ℂ => fiveTermIntegralSumUHP (letterWord bs) ℓ p y τ x w)
      (𝓝[{q : ℂ | 0 < q.im}] (τ₀ : ℂ))
      (𝓝 (fiveTermWordIntegralSum bs ℓ p w y τ₀ x)) := by
  simpa only [fiveTermIntegralSumUHP_def, fiveTermWordIntegralSum_def] using
    tendsto_finsetSum (Finset.univ : Finset (FiveTermIndex (letterWord bs)))
      (fun m _ => by
        simpa only [integral_mul_const, mul_comm I] using
          tendsto_integral_fiveTermKernelUHP_letterWord
            bs hbs hτ₀ ℓ p ((m : ℕ) : ℤ) w y (x m) (hx m) hupper hlower)
end SIC
end
end

section
noncomputable section
open Complex Filter MeasureTheory Set
open scoped Topology MatrixGroups
namespace SIC
private theorem neBot_real_upperHalfPlane (τ₀ : ℝ) :
    NeBot (𝓝[{τ : ℂ | 0 < τ.im}] (τ₀ : ℂ)) := by
  have hclosure : (τ₀ : ℂ) ∈ closure {τ : ℂ | 0 < τ.im} := by
    rw [show {τ : ℂ | 0 < τ.im} = Complex.im ⁻¹' Ioi 0 by rfl,
      Complex.closure_preimage_im]
    simp
  exact mem_closure_iff_nhdsWithin_neBot.mp hclosure
private theorem regular_fiveTerm_square_crossings
    (γ : SL(2, ℤ)) (τ₀ y r : ℝ)
    (hε : fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) (τ₀ : ℂ) ≠ 0)
    (hneg : IsRegularPeriodLatticeCrossing τ₀ y (-r))
    (hpos : IsRegularPeriodLatticeCrossing τ₀ y r)
    (k : ℤ) (j : ℕ) :
    IsRegularPeriodLatticeCrossing τ₀ y
      (faddeevModularUHPPole γ τ₀ k j - (r + r * I)).re ∧
    IsRegularPeriodLatticeCrossing τ₀ y
      (faddeevModularUHPPole γ τ₀ k j + (r + r * I)).re := by
  let K : ℤ := k * γ 1 0 - (j : ℤ) * γ 0 0
  let L : ℤ := k * γ 1 1 - (j : ℤ) * γ 0 1
  let P := faddeevModularUHPPole γ (τ₀ : ℂ) k j
  have hP : P = (K : ℂ) * (τ₀ : ℂ) + L :=
    faddeevModularUHPPole_eq γ τ₀ hε k j
  have hPre : P.re = (K : ℝ) * τ₀ + L := by
    rw [hP]
    simp
  have hleft : (P - (r + r * I)).re = -r + (K : ℝ) * τ₀ + L := by
    simp [hPre]
    ring
  have hright : (P + (r + r * I)).re = r + (K : ℝ) * τ₀ + L := by
    simp [hPre]
    ring
  change IsRegularPeriodLatticeCrossing τ₀ y (P - (r + r * I)).re ∧
    IsRegularPeriodLatticeCrossing τ₀ y (P + (r + r * I)).re
  rw [hleft, hright]
  exact ⟨IsRegularPeriodLatticeCrossing.add_int_mul_add_int τ₀ y (-r) K L hneg,
    IsRegularPeriodLatticeCrossing.add_int_mul_add_int τ₀ y r K L hpos⟩
private theorem tendsto_fiveTermWord_crossed_corrections
    (bs : List ℤ) (hbs : bs ≠ []) {τ₀ : ℝ} (hτ₀ : FaddeevWordPeriodsPos bs τ₀)
    (ℓ p : ℤ) (w y r : ℝ) (hr : 0 < r)
    (hpos : IsRegularPeriodLatticeCrossing τ₀ y r)
    (hneg : IsRegularPeriodLatticeCrossing τ₀ y (-r))
    (F : FiveTermIndex (letterWord bs) → Finset (ℤ × ℕ)) :
    Tendsto (fun τ : ℂ =>
      ∑ m : FiveTermIndex (letterWord bs), ∑ kj ∈ F m,
        rectBoundaryIntegral
          (fiveTermKernelUHP (letterWord bs) ℓ p w y τ ((m : ℕ) : ℤ))
          (faddeevModularUHPPole (letterWord bs) (τ₀ : ℂ) kj.1 kj.2 - (r + r * I))
          (faddeevModularUHPPole (letterWord bs) (τ₀ : ℂ) kj.1 kj.2 + (r + r * I)))
      (𝓝[{τ : ℂ | 0 < τ.im}] (τ₀ : ℂ))
      (𝓝 (∑ m : FiveTermIndex (letterWord bs), ∑ kj ∈ F m,
        rectBoundaryIntegral (fiveTermWordKernel bs ℓ p w y τ₀ ((m : ℕ) : ℤ))
          (faddeevModularUHPPole (letterWord bs) (τ₀ : ℂ) kj.1 kj.2 - (r + r * I))
          (faddeevModularUHPPole (letterWord bs) (τ₀ : ℂ) kj.1 kj.2 +
            (r + r * I)))) := by
  apply tendsto_finsetSum
  intro m _
  apply tendsto_finsetSum
  intro kj _
  let P := faddeevModularUHPPole (letterWord bs) (τ₀ : ℂ) kj.1 kj.2
  have hPim : P.im = 0 :=
    im_faddeevModularUHPPole_ofReal (letterWord bs) τ₀ kj.1 kj.2
  have hleft : (P - (r + r * I)).im ≠ 0 := by
    have heq : (P - (r + r * I)).im = -r := by simp [hPim]
    rw [heq]
    exact neg_ne_zero.mpr (ne_of_gt hr)
  have hright : (P + (r + r * I)).im ≠ 0 := by
    have heq : (P + (r + r * I)).im = r := by simp [hPim]
    rw [heq]
    exact ne_of_gt hr
  have hε : fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ₀ : ℂ) ≠ 0 := by
    apply Complex.ne_zero_of_re_pos
    simpa only [← ofReal_fltDenominator, Complex.ofReal_re] using
      hτ₀.fltDenominator_pos hbs
  obtain ⟨hregLeft, hregRight⟩ :=
    regular_fiveTerm_square_crossings (letterWord bs) τ₀ y r hε hneg hpos kj.1 kj.2
  exact tendsto_rectBoundaryIntegral_kernelUHP_letterWord
    bs hbs hτ₀ ℓ p ((m : ℕ) : ℤ) w y (P - (r + r * I)) (P + (r + r * I))
      hleft hright hregLeft hregRight
theorem fiveTermWordIntegralSum_eq_of_tendsto (bs : List ℤ)
    (hc : 0 < letterWord bs 1 0) {τ₀ : ℝ} (hirr : Irrational τ₀)
    (hτ₀ : FaddeevWordPeriodsPos bs τ₀) (ℓ p : ℤ) (w y : ℝ)
    (hy : ¬ IsPeriodLatticePoint τ₀ (y : ℂ)) (L : ℂ)
    (hClosed : Tendsto (fun τ : ℂ => fiveTermClosedFormUHPContinued (letterWord bs) ℓ p y τ w)
      (𝓝[{τ : ℂ | 0 < τ.im}] (τ₀ : ℂ)) (𝓝 L))
    (x : FiveTermIndex (letterWord bs) → ℝ)
    (hxL : ∀ m : FiveTermIndex (letterWord bs),
      (-((((m : ℕ) : ℤ) + p : ℤ) : ℝ) * fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ₀ - 1) /
        (letterWord bs 1 0 : ℝ) - y < x m)
    (hx : ∀ m : FiveTermIndex (letterWord bs), IsRegularPeriodLatticeCrossing τ₀ y (x m))
    (hupper : 0 < fiveTermUpperRate (letterWord bs) ℓ w τ₀)
    (hlower : fiveTermLowerRate (letterWord bs) ℓ p w y τ₀ < 0)
    (F : FiveTermIndex (letterWord bs) → Finset (ℤ × ℕ))
    (hF : ∀ (m : FiveTermIndex (letterWord bs)) (kj : ℤ × ℕ), kj ∈ F m ↔
      0 ≤ faddeevModularUHPIndex (letterWord bs) ((m : ℕ) : ℤ) kj.1 kj.2 ∧
        (faddeevModularUHPPole (letterWord bs) (τ₀ : ℂ) kj.1 kj.2).re < x m) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, IsRegularPeriodLatticeCrossing τ₀ y r →
      IsRegularPeriodLatticeCrossing τ₀ y (-r) →
      fiveTermWordIntegralSum bs ℓ p w y τ₀ x =
        L + ∑ m : FiveTermIndex (letterWord bs), ∑ kj ∈ F m,
          rectBoundaryIntegral (fiveTermWordKernel bs ℓ p w y τ₀ ((m : ℕ) : ℤ))
            (faddeevModularUHPPole (letterWord bs) (τ₀ : ℂ) kj.1 kj.2 - (r + r * I))
            (faddeevModularUHPPole (letterWord bs) (τ₀ : ℂ) kj.1 kj.2 + (r + r * I)) := by
  have hbs : bs ≠ [] := by
    intro h
    subst bs
    simp [letterWord_nil] at hc
  let l : Filter ℂ := 𝓝[{τ : ℂ | 0 < τ.im}] (τ₀ : ℂ)
  have he : 0 < (fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ₀ : ℂ)).re := by
    simpa only [← ofReal_fltDenominator, Complex.ofReal_re] using
      hτ₀.fltDenominator_pos hbs
  have hxL' : ∀ m : FiveTermIndex (letterWord bs),
      (-((((m : ℕ) : ℤ) + p : ℤ) : ℝ) *
        (fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ₀ : ℂ)).re - 1) /
        (letterWord bs 1 0 : ℝ) - y < x m := by
    intro m
    simpa only [← ofReal_fltDenominator, Complex.ofReal_re] using hxL m
  have hNear := eventually_fiveTermIntegralSumUHP_eq_add
    (letterWord bs) hc ℓ p (w : ℂ) y τ₀ hirr he hy
      ((mem_fiveTermParameterStrip_ofReal_iff (letterWord bs) ℓ p w y τ₀).mpr
        ⟨hupper, hlower⟩) x (fun m => (hx m).base) hxL' F hF
  let _ : NeBot l := neBot_real_upperHalfPlane τ₀
  filter_upwards [hNear, self_mem_nhdsWithin] with r hNearR hrIoi
  have hr : 0 < r := hrIoi
  intro hpos hneg
  have hIntegral := tendsto_fiveTermIntegralSumUHP_letterWord
    bs hbs hτ₀ ℓ p w y x hx hupper hlower
  have hCorr := tendsto_fiveTermWord_crossed_corrections
    bs hbs hτ₀ ℓ p w y r hr hpos hneg F
  exact tendsto_nhds_unique hIntegral
    ((hClosed.add hCorr).congr' (hNearR.mono fun _ h => h.symm))
end SIC
end
end

section
noncomputable section
open scoped MatrixGroups
namespace SIC
variable {K : Type*} [Field K] [NumberField K] [NumberField.IsTotallyReal K]
variable {F : RealQuadraticFieldData K}
structure IsQuotientTransversal (I J : Submodule ℤ K) (T : Finset K) : Prop where
  mem : ∀ t ∈ T, t ∈ J
  eq_of_sub_mem : ∀ t ∈ T, ∀ t' ∈ T, t - t' ∈ I → t = t'
  exists_mem : ∀ y ∈ J, ∃ t ∈ T, y - t ∈ I
structure IsOrbitTransversal (I J : Submodule ℤ K) (ε x : K) (Y : Finset K) (m : K → ℕ+) :
    Prop where
  sub_mem : ∀ y ∈ Y, y - x ∈ J
  period : ∀ y ∈ Y, ε ^ (m y : ℕ) * y - y ∈ I
  exists_pow : ∀ z, z - x ∈ J → ∃ y ∈ Y, ∃ j < (m y : ℕ), z - ε ^ j * y ∈ I
  pow_injective : ∀ y ∈ Y, ∀ y' ∈ Y, ∀ j < (m y : ℕ), ∀ j' < (m y' : ℕ),
    ε ^ j * y - ε ^ j' * y' ∈ I → y = y' ∧ j = j'
namespace PseudolatticeBasis
def basis (B : PseudolatticeBasis F) :
    Module.Basis (Fin 2) ℤ B.submodule := by
  let v : Fin 2 → K := ![B.scale * B.tau, B.scale]
  have hv : LinearIndependent ℤ v := by
    apply (Fintype.linearIndependent_iff).2
    intro g hg i
    have hsum : (g 0 : K) * (B.scale * B.tau) + (g 1 : K) * B.scale = 0 := by
      simpa [v, Fin.sum_univ_two, zsmul_eq_mul] using hg
    have hlin : (g 0 : K) * B.tau + (g 1 : K) = 0 := by
      have hh : B.scale * ((g 0 : K) * B.tau + (g 1 : K)) = 0 := by
        convert hsum using 1; ring
      exact (mul_eq_zero.mp hh).resolve_left B.scale_ne_zero
    have hf := congrArg (realEmbeddingAt K F.place) hlin
    have ho := congrArg (realEmbeddingAt K F.otherPlace) hlin
    simp only [map_add, map_mul, map_intCast, map_zero] at hf ho
    have hg0R : (g 0 : ℝ) = 0 := by
      have hmul : (g 0 : ℝ) *
          (realEmbeddingAt K F.place B.tau - realEmbeddingAt K F.otherPlace B.tau) = 0 := by
        nlinarith [hf, ho]
      exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr B.other_lt.ne')
    have hg0 : g 0 = 0 := by exact_mod_cast hg0R
    have hg1 : g 1 = 0 := by
      simp only [hg0, Int.cast_zero, zero_mul, zero_add] at hlin
      exact_mod_cast hlin
    fin_cases i
    · exact hg0
    · exact hg1
  have hrange : Set.range v = {B.scale * B.tau, B.scale} := by
    ext x
    simp [v, or_comm]
  change Module.Basis (Fin 2) ℤ (Submodule.span ℤ {B.scale * B.tau, B.scale})
  rw [← hrange]
  exact Module.Basis.span hv
omit [NumberField K] [NumberField.IsTotallyReal K] in
private theorem basis_cast_coe {S T : Submodule ℤ K} (h : S = T)
    (b : Module.Basis (Fin 2) ℤ T) (i : Fin 2) :
    ((Eq.mpr (congrArg (fun U : Submodule ℤ K => Module.Basis (Fin 2) ℤ U) h) b i : S) : K) =
      (b i : K) := by
  cases h
  rfl
theorem coe_basis (B : PseudolatticeBasis F) (i : Fin 2) :
    (B.basis i : K) = ![B.scale * B.tau, B.scale] i := by
  let v : Fin 2 → K := ![B.scale * B.tau, B.scale]
  have hrange : Set.range v = {B.scale * B.tau, B.scale} := by
    ext x
    simp [v, or_comm]
  have hspan : B.submodule = Submodule.span ℤ (Set.range v) := by
    rw [hrange]
    rfl
  unfold PseudolatticeBasis.basis
  dsimp only [id]
  apply Eq.trans (basis_cast_coe hspan _ i)
  simp only [Module.Basis.coe_span_apply]
theorem exists_isQuotientTransversal {B B' : PseudolatticeBasis F}
    (hle : B.submodule ≤ B'.submodule) :
    ∃ T : Finset K, IsQuotientTransversal B.submodule B'.submodule T := by
  classical
  let N : Submodule ℤ B'.submodule := B.submodule.comap B'.submodule.subtype
  have hrank : Module.finrank ℤ N = Module.finrank ℤ B'.submodule := by
    calc
      _ = Module.finrank ℤ B.submodule :=
        (Submodule.comapSubtypeEquivOfLe hle).finrank_eq
      _ = 2 := by simpa using (Module.finrank_eq_card_basis (basis B))
      _ = _ := by simpa using (Module.finrank_eq_card_basis (basis B')).symm
  have : Module.Free ℤ B'.submodule := Module.Free.of_basis (basis B')
  have : Module.Finite ℤ B'.submodule := Module.Finite.of_basis (basis B')
  have : Finite (B'.submodule ⧸ N) := Submodule.finiteQuotientOfFreeOfRankEq N hrank
  let : Fintype (B'.submodule ⧸ N) := Fintype.ofFinite _
  let rep (q : B'.submodule ⧸ N) : K := (Quotient.out q).val
  let T : Finset K := Finset.univ.image rep
  refine ⟨T, ?_⟩
  constructor
  · intro t ht
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp ht
    exact (Quotient.out q).property
  · intro t ht t' ht' hsub
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨q', _, rfl⟩ := Finset.mem_image.mp ht'
    have hN : (Quotient.out q : B'.submodule) - Quotient.out q' ∈ N := by
      simpa [N, rep] using hsub
    have hq : q = q' := by
      have heq := (Submodule.Quotient.eq N).mpr hN
      simpa only [Submodule.Quotient.mk_out] using heq
    simp [hq]
  · intro y hy
    let q : B'.submodule ⧸ N := Submodule.Quotient.mk ⟨y, hy⟩
    refine ⟨rep q, Finset.mem_image.mpr ⟨q, Finset.mem_univ _, rfl⟩, ?_⟩
    have hq : (Submodule.Quotient.mk (Quotient.out q) : B'.submodule ⧸ N) =
        Submodule.Quotient.mk (⟨y, hy⟩ : B'.submodule) := by
      exact Submodule.Quotient.mk_out q
    have hN : (⟨y, hy⟩ : B'.submodule) - Quotient.out q ∈ N :=
      (Submodule.Quotient.eq N).mp hq.symm
    simpa [N, rep] using hN
omit [NumberField K] [NumberField.IsTotallyReal K] in
private theorem pairMap_adjugate {τ τ' j : K} {A : (Matrix (Fin 2) (Fin 2) ℤ)}
    (hj : j ≠ 0) (hA : IsPairMap A τ j τ') :
    IsPairMap A.adjugate τ' ((A.det : K) / j) τ := by
  have h0 := hA.first_row
  have h1 := hA.denominator_eq
  unfold IsPairMap fltDenominator at *
  rw [Matrix.adjugate_fin_two, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  constructor
  · field_simp [hj]
    push_cast
    linear_combination -(A 1 1 : K) * h0 + (A 0 1 : K) * h1
  · field_simp [hj]
    push_cast
    linear_combination (A 1 0 : K) * h0 - (A 0 0 : K) * h1
theorem exists_inclusionMatrix {B B' : PseudolatticeBasis F}
    (hle : B.submodule ≤ B'.submodule) :
    ∃ M : (Matrix (Fin 2) (Fin 2) ℤ), 0 < M.det ∧
      IsPairMap M B.tau ((M.det : K) * B'.scale / B.scale) B'.tau := by
  have hfirst : B.scale * B.tau ∈ B'.submodule :=
    hle (Submodule.subset_span (by simp : B.scale * B.tau ∈ {B.scale * B.tau, B.scale}))
  have hsecond : B.scale ∈ B'.submodule :=
    hle (Submodule.subset_span (by simp : B.scale ∈ {B.scale * B.tau, B.scale}))
  obtain ⟨A, hA⟩ := exists_pairMap_of_mem_span B'.scale_ne_zero hfirst hsecond
  have hjf : 0 < realEmbeddingAt K F.place (B.scale / B'.scale) := by
    rw [map_div₀]
    exact div_pos B.scale_pos.1 B'.scale_pos.1
  have hjg : 0 < realEmbeddingAt K F.otherPlace (B.scale / B'.scale) := by
    rw [map_div₀]
    exact div_pos B.scale_pos.2 B'.scale_pos.2
  have hdR : 0 < (A.det : ℝ) := by
    have horient := hA.det_mul_sub_eq F
    have hprod : 0 < (A.det : ℝ) *
        (realEmbeddingAt K F.place B'.tau - realEmbeddingAt K F.otherPlace B'.tau) := by
      rw [horient]
      exact mul_pos (mul_pos hjf hjg) (sub_pos.mpr B.other_lt)
    exact (mul_pos_iff_of_pos_right (sub_pos.mpr B'.other_lt)).mp hprod
  have hd : 0 < A.det := by exact_mod_cast hdR
  have hAdj : A.adjugate.det = A.det := by
    simpa using (Matrix.det_adjugate A)
  refine ⟨A.adjugate, hAdj ▸ hd, ?_⟩
  rw [hAdj]
  convert pairMap_adjugate (div_ne_zero B.scale_ne_zero B'.scale_ne_zero) hA using 1
  field_simp [B.scale_ne_zero, B'.scale_ne_zero]
variable {B B' : PseudolatticeBasis F} {M : (Matrix (Fin 2) (Fin 2) ℤ)}
theorem characteristic_eq_ratVecAction_of_inclusion (hdet : 0 < M.det)
    (hM : IsPairMap M B.tau ((M.det : K) * B'.scale / B.scale) B'.tau) (x : K) :
    B'.characteristic x = ratVecAction M (B.characteristic x) := by
  apply B'.characteristic_eq_of_eq
  have hd : (M.det : K) ≠ 0 := by exact_mod_cast hdet.ne'
  have hj : (M.det : K) * B'.scale / B.scale ≠ 0 :=
    div_ne_zero (mul_ne_zero hd B'.scale_ne_zero) B.scale_ne_zero
  have hcov := fracSymplecticFormRat_ratVecAction M
    (B.characteristic x) B.tau (hM.denominator_eq.symm ▸ hj)
  rw [hM.flt_eq hj, hM.denominator_eq,
    B.fracSymplecticFormRat_characteristic] at hcov
  calc
    _ = (M.det : K) * (x / B.scale) / ((M.det : K) * B'.scale / B.scale) := hcov
    _ = x / B'.scale := by field_simp [hd, B.scale_ne_zero, B'.scale_ne_zero]
theorem beta_eq_flt_of_inclusion (hdet : 0 < M.det)
    (hM : IsPairMap M B.tau ((M.det : K) * B'.scale / B.scale) B'.tau) :
    B'.beta = flt M B.beta := by
  have hj : (M.det : K) * B'.scale / B.scale ≠ 0 := by
    exact div_ne_zero (mul_ne_zero (by exact_mod_cast hdet.ne') B'.scale_ne_zero)
      B.scale_ne_zero
  have hf := congrArg (realEmbeddingAt K F.place) (hM.flt_eq hj)
  simpa only [PseudolatticeBasis.beta, map_flt] using hf.symm
theorem fltDenominator_pos_of_inclusion (hdet : 0 < M.det)
    (hM : IsPairMap M B.tau ((M.det : K) * B'.scale / B.scale) B'.tau) :
    0 < fltDenominator M B.beta := by
  change 0 < fltDenominator M (realEmbeddingAt K F.place B.tau)
  rw [← map_fltDenominator, hM.denominator_eq, map_div₀, map_mul]
  have hd : 0 < (realEmbeddingAt K F.place) (M.det : K) := by
    simpa only [map_intCast] using (show (0 : ℝ) < (M.det : ℝ) from by exact_mod_cast hdet)
  exact div_pos (mul_pos hd B'.scale_pos.1) B.scale_pos.1
theorem IsPeriod.inclusionMatrix_mul {ε : K} (h : B.IsPeriod ε) (h' : B'.IsPeriod ε)
    (hM : IsPairMap M B.tau ((M.det : K) * B'.scale / B.scale) B'.tau) :
    M * (h.matrix : (Matrix (Fin 2) (Fin 2) ℤ)) = (h'.matrix : (Matrix (Fin 2) (Fin 2) ℤ)) * M := by
  exact (IsPairMap.conj B.beta_irrational hM h.isPairMap_matrix
    h'.isPairMap_matrix).symm
theorem IsPeriod.of_le {ε : K} (h : B.IsPeriod ε) (hle : B.submodule ≤ B'.submodule)
    (hJ : ∀ y ∈ B'.submodule, (ε - 1) * y ∈ B.submodule) : B'.IsPeriod ε := by
  have hmul (y : K) (hy : y ∈ B'.submodule) : ε * y ∈ B'.submodule := by
    have hdiff := hle (hJ y hy)
    convert B'.submodule.add_mem hy hdiff using 1; ring
  exact h.of_mul_mem hmul
private theorem exists_integralBasis_of_sandwich {J : Submodule ℤ K}
    (hle : B.submodule ≤ J) {n : ℕ} (hn : n ≠ 0)
    (hJ : ∀ y ∈ J, (n : K) * y ∈ B.submodule) :
    Nonempty (Module.Basis (Fin 2) ℤ J) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hc : F.IsTotallyPositive ((n : K)⁻¹) := by
    constructor <;> simpa only [map_inv₀, map_natCast] using inv_pos.mpr hnpos
  let S := B.smul ((n : K)⁻¹) hc
  have hJsuper : J ≤ S.submodule := by
    intro y hy
    apply (B.mem_smul_submodule_iff hc y).mpr
    refine ⟨(n : K) * y, hJ y hy, ?_⟩
    field_simp [show (n : K) ≠ 0 from by exact_mod_cast hn]
  obtain ⟨m, bJ⟩ := Submodule.basisOfPidOfLE hJsuper (basis S)
  have hJfinite : Module.Finite ℤ J := Module.Finite.of_basis bJ
  have hSfinite : Module.Finite ℤ S.submodule := Module.Finite.of_basis (basis S)
  have hrank : Module.finrank ℤ J = 2 := by
    have hlow := Submodule.finrank_mono hle
    have hup := Submodule.finrank_mono hJsuper
    have hBrank : Module.finrank ℤ B.submodule = 2 := by
      simpa using (Module.finrank_eq_card_basis (basis B))
    have hSrank : Module.finrank ℤ S.submodule = 2 := by
      simpa using (Module.finrank_eq_card_basis (basis S))
    omega
  have hm : m = 2 := by
    have hb := Module.finrank_eq_card_basis bJ
    simpa [hrank] using hb.symm
  subst m
  exact ⟨bJ⟩
omit [NumberField K] [NumberField.IsTotallyReal K] in
private theorem unimodular_basis_combo {J : Submodule ℤ K}
    (bJ : Module.Basis (Fin 2) ℤ J) (a b α β : ℤ)
    (hcoeff : a * α + b * β = 1) :
    Module.IsUnimodular ℤ (a • bJ 0 + b • bJ 1) := by
  let w : J := a • bJ 0 + b • bJ 1
  let φ : J →ₗ[ℤ] ℤ :=
    α • ((LinearMap.proj (R := ℤ) (φ := fun _ : Fin 2 => ℤ) 0).comp
      bJ.equivFun.toLinearMap) +
    β • ((LinearMap.proj (R := ℤ) (φ := fun _ : Fin 2 => ℤ) 1).comp
      bJ.equivFun.toLinearMap)
  have hwcoords : bJ.equivFun w = ![a, b] := by
    have hwsum : w = ∑ i : Fin 2, (![a, b] i) • bJ i := by
      simp [w, Fin.sum_univ_two]
    rw [hwsum, Module.Basis.equivFun_apply, bJ.repr_sum_self]
  have hφw : φ w = 1 := by
    simp only [φ, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      LinearMap.proj_apply, LinearEquiv.coe_coe, hwcoords]
    simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      smul_eq_mul, mul_comm] using hcoeff
  exact ⟨φ, hφw⟩
private theorem totallyPositive_of_nsmul {J : Submodule ℤ K} {v w : J} {d : ℕ}
    (hd : d ≠ 0) (hvw : v = (d : ℤ) • w)
    (hvpos : F.IsTotallyPositive (v : K)) : F.IsTotallyPositive (w : K) := by
  have hwval : (v : K) = (d : K) * (w : K) := by
    have := congrArg Subtype.val hvw
    simpa [zsmul_eq_mul] using this
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hd
  constructor
  · have hh := hvpos.1
    rw [hwval, map_mul, map_natCast] at hh
    exact (mul_pos_iff_of_pos_left hdpos).mp hh
  · have hh := hvpos.2
    rw [hwval, map_mul, map_natCast] at hh
    exact (mul_pos_iff_of_pos_left hdpos).mp hh
private theorem exists_positive_primitive {J : Submodule ℤ K}
    (bJ : Module.Basis (Fin 2) ℤ J) (v : J)
    (hvpos : F.IsTotallyPositive (v : K)) :
    ∃ w : J, F.IsTotallyPositive (w : K) ∧ Module.IsUnimodular ℤ w := by
  let a : ℤ := (bJ.repr v) 0
  let b : ℤ := (bJ.repr v) 1
  let d : ℕ := a.gcd b
  have hd : d ≠ 0 := by
    intro hd
    obtain ⟨ha, hb⟩ := Int.gcd_eq_zero_iff.mp hd
    have hz : bJ.repr v = 0 := by
      ext i
      fin_cases i
      · exact ha
      · exact hb
    have hv : v = 0 := bJ.repr.injective (by simpa using hz)
    apply hvpos.ne_zero
    exact congrArg Subtype.val hv
  have hdI : (d : ℤ) ≠ 0 := by exact_mod_cast hd
  obtain ⟨a', ha'⟩ := Int.gcd_dvd_left a b
  obtain ⟨b', hb'⟩ := Int.gcd_dvd_right a b
  let w : J := a' • bJ 0 + b' • bJ 1
  have hvw : v = (d : ℤ) • w := by
    have hvrepr := bJ.sum_repr v
    simp only [Fin.sum_univ_two] at hvrepr
    calc
      v = a • bJ 0 + b • bJ 1 := hvrepr.symm
      _ = (d : ℤ) • w := by
        simpa only [w, smul_add, ← mul_smul] using
          congrArg₂ (fun x y : ℤ => x • bJ 0 + y • bJ 1) ha' hb'
  have hwpos : F.IsTotallyPositive (w : K) := totallyPositive_of_nsmul hd hvw hvpos
  have hcoeff : a' * a.gcdA b + b' * a.gcdB b = 1 := by
    apply mul_left_cancel₀ hdI
    calc
      (d : ℤ) * (a' * a.gcdA b + b' * a.gcdB b) =
          a * a.gcdA b + b * a.gcdB b := by linear_combination -(a.gcdA b) * ha' - (a.gcdB b) * hb'
      _ = (d : ℤ) := (Int.gcd_eq_gcd_ab a b).symm
      _ = (d : ℤ) * 1 := by ring
  have hwunimodular : Module.IsUnimodular ℤ w :=
    unimodular_basis_combo bJ a' b' (a.gcdA b) (a.gcdB b) hcoeff
  exact ⟨w, hwpos, hwunimodular⟩
omit [NumberField K] [NumberField.IsTotallyReal K] in
private theorem span_eq_of_basis {J : Submodule ℤ K} (e : Module.Basis (Fin 2) ℤ J) :
    Submodule.span ℤ {(e 1 : K), (e 0 : K)} = J := by
  let p : K := (e 0 : J).val
  let q : K := (e 1 : J).val
  change Submodule.span ℤ {q, p} = J
  apply le_antisymm
  · apply Submodule.span_le.mpr
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · exact (e 1).property
    · rw [Set.mem_singleton_iff.mp hx]
      exact (e 0).property
  · intro y hy
    let yy : J := ⟨y, hy⟩
    have hh := e.sum_repr yy
    simp only [Fin.sum_univ_two] at hh
    apply Submodule.mem_span_pair.mpr
    refine ⟨(e.repr yy) 1, (e.repr yy) 0, ?_⟩
    have hv := congrArg Subtype.val hh
    simpa [q, p, yy, zsmul_eq_mul, add_comm] using hv
private theorem orientation_ne_zero_of_positive_basis {J : Submodule ℤ K}
    (hle : B.submodule ≤ J) {p q : K} (hppos : F.IsTotallyPositive p)
    (hspan : Submodule.span ℤ {q, p} = J) :
    realEmbeddingAt K F.place (q / p) - realEmbeddingAt K F.otherPlace (q / p) ≠ 0 := by
  have hp0 : p ≠ 0 := hppos.ne_zero
  have hpair : Submodule.span ℤ {p * (q / p), p} = J := by
    simpa [mul_div_cancel₀ q hp0] using hspan
  have hfirst : B.scale * B.tau ∈ Submodule.span ℤ {p * (q / p), p} := by
    rw [hpair]
    exact hle (Submodule.subset_span (by simp :
      B.scale * B.tau ∈ {B.scale * B.tau, B.scale}))
  have hsecond : B.scale ∈ Submodule.span ℤ {p * (q / p), p} := by
    rw [hpair]
    exact hle (Submodule.subset_span (by simp :
      B.scale ∈ {B.scale * B.tau, B.scale}))
  obtain ⟨A, hA⟩ := exists_pairMap_of_mem_span hp0 hfirst hsecond
  have hOri := hA.det_mul_sub_eq F
  have hjf : 0 < realEmbeddingAt K F.place (B.scale / p) := by
    rw [map_div₀]
    exact div_pos B.scale_pos.1 hppos.1
  have hjg : 0 < realEmbeddingAt K F.otherPlace (B.scale / p) := by
    rw [map_div₀]
    exact div_pos B.scale_pos.2 hppos.2
  have hpos : 0 < (A.det : ℝ) *
      (realEmbeddingAt K F.place (q / p) - realEmbeddingAt K F.otherPlace (q / p)) := by
    rw [hOri]
    exact mul_pos (mul_pos hjf hjg) (sub_pos.mpr B.other_lt)
  intro hz
  have hzero : (A.det : ℝ) *
      (realEmbeddingAt K F.place (q / p) - realEmbeddingAt K F.otherPlace (q / p)) = 0 := by
    rw [hz, mul_zero]
  exact (not_lt_of_ge (le_of_eq hzero)) hpos
private theorem exists_admissible_of_positive_basis {J : Submodule ℤ K}
    (hle : B.submodule ≤ J) (bJ : Module.Basis (Fin 2) ℤ J) {w : J}
    (hwpos : F.IsTotallyPositive (w : K))
    (hwunimodular : Module.IsUnimodular ℤ w) :
    ∃ B'' : PseudolatticeBasis F, B''.submodule = J := by
  have hrank : Module.finrank ℤ J = 2 := by
    simpa using (Module.finrank_eq_card_basis bJ)
  have hJfree : Module.Free ℤ J := Module.Free.of_basis bJ
  obtain ⟨e, he0⟩ := Module.IsUnimodular.exists_basis_zero_eq hrank hwunimodular
  let p : K := (e 0 : J).val
  let q : K := (e 1 : J).val
  have hppos : F.IsTotallyPositive p := by simpa only [p, he0] using hwpos
  have hp0 : p ≠ 0 := hppos.ne_zero
  have hspan : Submodule.span ℤ {q, p} = J := span_eq_of_basis e
  have hpair : Submodule.span ℤ {p * (q / p), p} = J := by
    simpa [mul_div_cancel₀ q hp0] using hspan
  let δ : ℝ := realEmbeddingAt K F.place (q / p) -
    realEmbeddingAt K F.otherPlace (q / p)
  have hδ : δ ≠ 0 := orientation_ne_zero_of_positive_basis hle hppos hspan
  by_cases hδpos : 0 < δ
  · refine ⟨⟨q / p, p, ?_, hppos⟩, ?_⟩
    · exact sub_pos.mp hδpos
    · change Submodule.span ℤ {p * (q / p), p} = J
      exact hpair
  · have hδneg : δ < 0 := lt_of_le_of_ne (le_of_not_gt hδpos) hδ
    have hspanneg : Submodule.span ℤ {-q, p} = J := by
      rw [span_pair_neg_left_eq, hspan]
    refine ⟨⟨(-q) / p, p, ?_, hppos⟩, ?_⟩
    · have hsign : realEmbeddingAt K F.place ((-q) / p) -
          realEmbeddingAt K F.otherPlace ((-q) / p) = -δ := by
        simp only [neg_div, map_neg]
        ring
      exact sub_pos.mp (by rw [hsign]; exact neg_pos.mpr hδneg)
    · change Submodule.span ℤ {p * ((-q) / p), p} = J
      simpa only [mul_div_cancel₀ (-q) hp0] using hspanneg
theorem exists_submodule_eq {J : Submodule ℤ K} (hle : B.submodule ≤ J) {n : ℕ} (hn : n ≠ 0)
    (hJ : ∀ y ∈ J, (n : K) * y ∈ B.submodule) :
    ∃ B'' : PseudolatticeBasis F, B''.submodule = J := by
  obtain ⟨bJ⟩ := exists_integralBasis_of_sandwich hle hn hJ
  let v : J := ⟨B.scale, hle (Submodule.subset_span
    (by simp : B.scale ∈ {B.scale * B.tau, B.scale}))⟩
  obtain ⟨w, hwpos, hwunimodular⟩ :=
    exists_positive_primitive bJ v (by simpa only [v] using B.scale_pos)
  exact exists_admissible_of_positive_basis hle bJ hwpos hwunimodular
end PseudolatticeBasis
end SIC
end
end
