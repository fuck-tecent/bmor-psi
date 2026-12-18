import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Conjectures.QuantumProblems.SicAllDimensions.P028
import Conjectures.QuantumProblems.SicAllDimensions.P036
import Conjectures.QuantumProblems.SicAllDimensions.P037

/- Upstream marozols SIC-existence commit 91e3a438beb8dd4f580fd56195479981f0db49bd Apache-2.0 -/

section
noncomputable section
open Complex Filter MeasureTheory
open scoped Topology MatrixGroups Fin.IntCast
namespace SIC
private def fiveTermBracket (γ : SL(2, ℤ)) (τ : ℝ) (p : ℤ) (y : ℂ) (m : ℤ) (z : ℂ) : ℂ :=
  (1 - Complex.exp (2 * Real.pi * I * (z / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ)))) *
      (1 - Complex.exp (2 * Real.pi * I * (z + y + (m + p) * (τ : ℂ)))) /
    ((1 - Complex.exp (2 * Real.pi * I * (z + m * (τ : ℂ)))) *
      (1 - Complex.exp (2 * Real.pi * I * ((z + y) / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ)))))
def fiveTermWordDifferenceKernel (bs : List ℤ) (ℓ p : ℤ) (w y : ℂ) (τ : ℝ) (m : ℤ) (z : ℂ) :
    ℂ :=
  (1 - Complex.exp (2 * Real.pi * I * (y + p * (τ : ℂ)))) *
    (faddeevWord bs (m + 1) 0 z τ / faddeevWord bs (m + p) 1 (z + y) τ) *
      Complex.exp (2 * Real.pi * I *
        ((((letterWord bs 1 0 : ℤ) : ℂ) * z +
            fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) * m) * w /
          fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) + ℓ * (z + m * (τ : ℂ))))
def fiveTermWordResidueSum (bs : List ℤ) (ℓ p : ℤ) (w y : ℂ) (τ : ℝ) (z : ℂ) : ℂ :=
  ∑ m : FiveTermIndex (letterWord bs),
    fiveTermWordResidueKernel bs ℓ p w y τ ((m : ℕ) : ℤ)
      (z - ((m : ℕ) : ℂ) * fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) /
        ((letterWord bs 1 0 : ℤ) : ℂ))
def fiveTermWordDifferenceSum (bs : List ℤ) (ℓ p : ℤ) (w y : ℂ) (τ : ℝ) (z : ℂ) : ℂ :=
  ∑ m : FiveTermIndex (letterWord bs),
    fiveTermWordDifferenceKernel bs ℓ p w y τ ((m : ℕ) : ℤ)
      (z - ((m : ℕ) : ℂ) * fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) /
        ((letterWord bs 1 0 : ℤ) : ℂ))
private def wordPhase (bs : List ℤ) (ℓ m : ℤ) (w : ℂ) (τ : ℝ) (z : ℂ) : ℂ :=
  ((((letterWord bs 1 0 : ℤ) : ℂ) * z +
      fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) * m) * w /
    fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) + ℓ * (z + m * (τ : ℂ)))
private lemma eventually_wordBracket_den_ne {bs : List ℤ} {τ : ℝ}
    (h : IsLetterWordFixedPoint bs τ) (m : ℤ) (y z : ℂ) :
    ∀ᶠ ζ in 𝓝[≠] z,
      (1 - Complex.exp (2 * Real.pi * I * (ζ + m * (τ : ℂ))) ≠ 0) ∧
      (1 - Complex.exp (2 * Real.pi * I *
        ((ζ + y) / fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ))) ≠ 0) := by
  let ε : ℂ := fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ)
  have hε : ε ≠ 0 := by
    rw [show ε = (fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ : ℂ) by
      simp [ε, fltDenominator]]
    rw [← ofReal_fltDenominator]; exact_mod_cast h.fixedPoint.fltDenominator_pos.ne'
  have hB := eventually_exp_two_pi_I_affine_ne_one_nhdsNE 1
    (m * (τ : ℂ)) z one_ne_zero
  have hF := eventually_exp_two_pi_I_affine_ne_one_nhdsNE ((1 : ℂ) / ε)
    (y / ε) z (div_ne_zero one_ne_zero hε)
  filter_upwards [hB, hF] with ζ hBζ hFζ
  constructor
  · exact sub_ne_zero.mpr (by simpa only [one_mul] using hBζ.symm)
  · apply sub_ne_zero.mpr
    convert hFζ.symm using 2; ring
private lemma eventually_wordPoleFactor_ne_zero {bs : List ℤ} {τ : ℝ}
    (h : IsLetterWordFixedPoint bs τ) (m : ℤ) (z : ℂ) :
    ∀ᶠ ζ in 𝓝[≠] z, fiveTermPoleFactor (letterWord bs) τ m ζ ≠ 0 := by
  let ε : ℂ := fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ)
  have hεcast : ε = (fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ : ℂ) := by
    simp [ε, fltDenominator]
  have hε0 : ε ≠ 0 := by rw [hεcast]; rw [← ofReal_fltDenominator]; exact_mod_cast h.fixedPoint.fltDenominator_pos.ne'
  have hε1 : ε ≠ 1 := by
    rw [hεcast]
    rw [← ofReal_fltDenominator]; exact_mod_cast (ne_of_gt h.fixedPoint.one_lt_fltDenominator)
  have hA : (1 : ℂ) / ε - 1 ≠ 0 := by
    intro h'
    exact hε1 (((div_eq_one_iff_eq hε0).mp (sub_eq_zero.mp h')).symm)
  have he := eventually_exp_two_pi_I_affine_ne_one_nhdsNE ((1 : ℂ) / ε - 1)
    (-(m : ℂ) * (τ : ℂ)) z hA
  filter_upwards [he] with ζ hζ
  intro hz
  apply hζ
  have hexp : Complex.exp (2 * Real.pi * I *
      (((1 : ℂ) / ε - 1) * ζ + -(m : ℂ) * (τ : ℂ))) =
      Complex.exp (2 * Real.pi * I * (ζ / ε)) /
        Complex.exp (2 * Real.pi * I * (ζ + m * (τ : ℂ))) := by
    rw [← Complex.exp_sub]
    congr 1
    ring
  rw [hexp]
  have heq : Complex.exp (2 * Real.pi * I * (ζ / ε)) =
      Complex.exp (2 * Real.pi * I * (ζ + m * (τ : ℂ))) := sub_eq_zero.mp hz
  rw [heq, div_self (Complex.exp_ne_zero _)]
private lemma wordBracket_exp_product (bs : List ℤ) (τ : ℝ) (m p : ℤ) (y z : ℂ)
    (hy : Complex.exp (2 * Real.pi * I *
        (y / fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ))) =
      Complex.exp (2 * Real.pi * I * (y + p * (τ : ℂ)))) :
    Complex.exp (2 * Real.pi * I * (z + y + (m + p) * (τ : ℂ))) =
        Complex.exp (2 * Real.pi * I * (z + m * (τ : ℂ))) *
          Complex.exp (2 * Real.pi * I * (y + p * (τ : ℂ))) ∧
      Complex.exp (2 * Real.pi * I *
          ((z + y) / fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ))) =
        Complex.exp (2 * Real.pi * I *
          (z / fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ))) *
          Complex.exp (2 * Real.pi * I * (y + p * (τ : ℂ))) := by
  constructor
  · rw [← Complex.exp_add]
    congr 1
    ring
  · rw [← hy, ← Complex.exp_add]
    congr 1
    ring
private lemma fiveTermWordResidueKernel_mul_one_sub_bracket {bs : List ℤ} {τ : ℝ}
    (h : IsLetterWordFixedPoint bs τ) (ℓ p : ℤ) (w y : ℂ)
    (hy : Complex.exp (2 * Real.pi * I *
        (y / fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ))) =
      Complex.exp (2 * Real.pi * I * (y + p * (τ : ℂ))))
    (m : ℤ) (z : ℂ) :
    (fun ζ => fiveTermWordResidueKernel bs ℓ p w y τ m ζ *
        (1 - fiveTermBracket (letterWord bs) τ p y m ζ)) =ᶠ[𝓝[≠] z]
      fiveTermWordDifferenceKernel bs ℓ p w y τ m := by
  have hp := (h.periodsPos).slitPlane
  have ht := tendsto_add_const_nhdsNE y z
  have hV := ht.eventually (eventually_faddeevWord_ne_zero bs (m + p) 0 hp (z + y))
  have hW := (faddeevWord_index_add_one_right_eventuallyEq bs h.ne_nil
    (m + p) 0 hp (z + y)).comp_tendsto ht
  have hAB := eventually_wordPoleFactor_ne_zero h m z
  have hden := eventually_wordBracket_den_ne h m y z
  filter_upwards [hV, hW, hAB, hden] with ζ hVζ hWζ hABζ hdenζ
  let ε : ℂ := fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ)
  let A := Complex.exp (2 * Real.pi * I * (ζ / ε))
  let B := Complex.exp (2 * Real.pi * I * (ζ + m * (τ : ℂ)))
  let C := Complex.exp (2 * Real.pi * I * (y + p * (τ : ℂ)))
  let D := Complex.exp (2 * Real.pi * I * (ζ + y + (m + p) * (τ : ℂ)))
  let F := Complex.exp (2 * Real.pi * I * ((ζ + y) / ε))
  let U := faddeevWord bs (m + 1) 0 ζ τ
  let V := faddeevWord bs (m + p) 0 (ζ + y) τ
  let W := faddeevWord bs (m + p) 1 (ζ + y) τ
  let E := Complex.exp (2 * Real.pi * I * wordPhase bs ℓ m w τ ζ)
  change ((U / V * E) * (1 - B) / (A - B)) *
    (1 - ((1 - A) * (1 - D) / ((1 - B) * (1 - F)))) = (1 - C) * (U / W) * E
  obtain ⟨hD, hF⟩ := wordBracket_exp_product bs τ m p y ζ hy
  exact FiniteFiveTerm.bracket_algebra A B C D F U V W E hABζ hdenζ.1 hdenζ.2
    hVζ (by simpa only [Int.cast_zero, zero_mul, add_zero, Function.comp_def,
      zero_add] using hWζ) hD hF
private lemma wordFixed_numerator {bs : List ℤ} {τ : ℝ}
    (h : IsLetterWordFixedPoint bs τ) :
    ((letterWord bs 0 0 : ℤ) : ℂ) * (τ : ℂ) + ((letterWord bs 0 1 : ℤ) : ℂ) =
      (τ : ℂ) * fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) := by
  have hfix : flt (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) = (τ : ℂ) := by
    rw [← ofReal_flt]; exact congrArg (fun x : ℝ => (x : ℂ)) h.fixedPoint.flt_eq
  have hε : fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) ≠ 0 := by
    rw [← ofReal_fltDenominator]; exact_mod_cast h.fixedPoint.fltDenominator_pos.ne'
  exact (div_eq_iff hε).mp hfix
private lemma wordFixed_inverse {bs : List ℤ} {τ : ℝ}
    (h : IsLetterWordFixedPoint bs τ) :
    ((letterWord bs 0 0 : ℤ) : ℂ) -
        ((letterWord bs 1 0 : ℤ) : ℂ) * (τ : ℂ) =
      1 / fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) := by
  have hε : fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) ≠ 0 := by
    rw [← ofReal_fltDenominator]; exact_mod_cast h.fixedPoint.fltDenominator_pos.ne'
  have hi := inv_fltDenominator_eq (letterWord bs) (τ : ℂ) hε
  rw [show flt (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) = (τ : ℂ) by
    rw [← ofReal_flt]; exact congrArg (fun x : ℝ => (x : ℂ)) h.fixedPoint.flt_eq] at hi
  simpa only [one_div] using hi.symm
private def wordContourShift (bs : List ℤ) (τ : ℝ) (M : ℤ) : ℂ :=
  ((letterWord bs 0 0 : ℤ) : ℂ) * (τ : ℂ) + ((letterWord bs 0 1 : ℤ) : ℂ) -
    M * fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ)
private lemma wordProduct_add_contourShift_eventuallyEq {bs : List ℤ} {τ : ℝ}
    (h : IsLetterWordFixedPoint bs τ) (r M : ℤ) (z : ℂ) :
    (fun ζ => faddeevWord bs r 0 (ζ + wordContourShift bs τ M) τ) =ᶠ[𝓝[≠] z]
      (fun ζ => faddeevWord bs
        (r + letterWord bs 0 0 - M * letterWord bs 1 0) 1 ζ τ) := by
  let γ := letterWord bs
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = (1 : ℤ) := by
    simpa only [Matrix.det_fin_two] using Matrix.SpecialLinearGroup.det_coe γ
  have hidx : (0 : ℤ) + (γ 0 0 - M * γ 1 0) * γ 1 1 -
      (γ 0 1 - M * γ 1 1) * γ 1 0 = 1 := by
    linear_combination hdet
  have hshift : wordContourShift bs τ M =
      (((γ 0 0 - M * γ 1 0 : ℤ) : ℂ) * (τ : ℂ) +
        ((γ 0 1 - M * γ 1 1 : ℤ) : ℂ)) := by
    simp only [wordContourShift, fltDenominator]
    push_cast
    ring
  have hs := faddeevWord_add_lattice_eventuallyEq bs h.ne_nil r 0
    (γ 0 0 - M * γ 1 0) (γ 0 1 - M * γ 1 1) (h.periodsPos).slitPlane z
  dsimp [γ] at hidx hshift hs
  have hr : r + (letterWord bs 0 0 - M * letterWord bs 1 0) =
      r + letterWord bs 0 0 - M * letterWord bs 1 0 := by omega
  simpa only [hshift, hidx, hr, add_assoc] using hs
private lemma wordContourShift_div_argument {bs : List ℤ} {τ : ℝ}
    (h : IsLetterWordFixedPoint bs τ) (M : ℤ) (z : ℂ) :
    (z + wordContourShift bs τ M) /
        fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) -
      (z / fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) + (τ : ℂ)) =
        -(M : ℂ) := by
  let ε : ℂ := fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ)
  have hε0 : ε ≠ 0 := by
    rw [show ε = (fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ : ℂ) by
      simp [ε, fltDenominator]]
    rw [← ofReal_fltDenominator]; exact_mod_cast h.fixedPoint.fltDenominator_pos.ne'
  have hS : wordContourShift bs τ M = ((τ : ℂ) - M) * ε := by
    dsimp [wordContourShift, ε]
    rw [wordFixed_numerator h]
    ring
  rw [hS]
  change (z + ((τ : ℂ) - M) * ε) / ε - (z / ε + (τ : ℂ)) = -(M : ℂ)
  field_simp [hε0]
  ring
private lemma wordContourShift_add_argument {bs : List ℤ} {τ : ℝ}
    (_h : IsLetterWordFixedPoint bs τ) (m m' M : ℤ)
    (hm : m + letterWord bs 0 0 - M * letterWord bs 1 0 = m' + 1) (z : ℂ) :
    (z + wordContourShift bs τ M + m * (τ : ℂ)) -
      (z + (m' + 1) * (τ : ℂ)) =
        ((letterWord bs 0 1 - M * letterWord bs 1 1 : ℤ) : ℂ) := by
  have hmC : (m : ℂ) + ((letterWord bs 0 0 : ℤ) : ℂ) -
      M * ((letterWord bs 1 0 : ℤ) : ℂ) = (m' : ℂ) + 1 := by exact_mod_cast hm
  dsimp [wordContourShift, fltDenominator]
  push_cast
  linear_combination (τ : ℂ) * hmC
private lemma wordContourShift_phase_coefficient {bs : List ℤ} {τ : ℝ}
    (h : IsLetterWordFixedPoint bs τ) (m m' M : ℤ)
    (hm : m + letterWord bs 0 0 - M * letterWord bs 1 0 = m' + 1) :
    ((letterWord bs 1 0 : ℤ) : ℂ) * wordContourShift bs τ M /
        fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) + (m : ℂ) - m' =
      1 - 1 / fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) := by
  let ε : ℂ := fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ)
  let a : ℂ := letterWord bs 0 0
  let c : ℂ := letterWord bs 1 0
  have hε0 : ε ≠ 0 := by
    rw [show ε = (fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ : ℂ) by
      simp [ε, fltDenominator]]
    rw [← ofReal_fltDenominator]; exact_mod_cast h.fixedPoint.fltDenominator_pos.ne'
  have hac : a - c * (τ : ℂ) = 1 / ε := wordFixed_inverse h
  have hS : wordContourShift bs τ M = ((τ : ℂ) - M) * ε := by
    dsimp [wordContourShift, ε]
    rw [wordFixed_numerator h]
    ring
  have hmC : (m : ℂ) + a - M * c = (m' : ℂ) + 1 := by
    dsimp [a, c]
    exact_mod_cast hm
  change c * wordContourShift bs τ M / ε + (m : ℂ) - m' = 1 - 1 / ε
  calc
    c * wordContourShift bs τ M / ε + (m : ℂ) - m' =
        c * ((τ : ℂ) - M) + (m : ℂ) - m' := by
      rw [hS, show c * (((τ : ℂ) - M) * ε) = (c * ((τ : ℂ) - M)) * ε by ring,
        mul_div_cancel_right₀ _ hε0]
    _ = 1 - (a - c * (τ : ℂ)) := by linear_combination hmC
    _ = 1 - 1 / ε := by rw [hac]
private lemma wordContourShift_phase_sum {bs : List ℤ} {τ : ℝ}
    (h : IsLetterWordFixedPoint bs τ) (m m' M : ℤ)
    (hm : m + letterWord bs 0 0 - M * letterWord bs 1 0 = m' + 1) :
    wordContourShift bs τ M + ((m : ℂ) - m') * (τ : ℂ) =
      (τ : ℂ) + ((letterWord bs 0 1 - M * letterWord bs 1 1 : ℤ) : ℂ) := by
  have hs := wordContourShift_add_argument h m m' M hm 0
  linear_combination hs
private lemma wordPhase_shift_linear {bs : List ℤ} {τ : ℝ}
    (h : IsLetterWordFixedPoint bs τ) (ℓ m m' : ℤ) (w S z : ℂ) :
    wordPhase bs ℓ m w τ (z + S) - wordPhase bs ℓ m' w τ z =
      (((letterWord bs 1 0 : ℤ) : ℂ) * S /
        fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) + (m : ℂ) - m') * w +
        ℓ * (S + ((m : ℂ) - m') * (τ : ℂ)) := by
  have hε0 : fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) ≠ 0 := by
    rw [← ofReal_fltDenominator]; exact_mod_cast h.fixedPoint.fltDenominator_pos.ne'
  simp only [wordPhase]
  field_simp [hε0]
  ring
private lemma wordPhase_exp_add_contourShift {bs : List ℤ} {τ : ℝ}
    (h : IsLetterWordFixedPoint bs τ) (ℓ m m' M : ℤ) (w : ℂ)
    (hw : Complex.exp (2 * Real.pi * I *
        (w / fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ))) =
      Complex.exp (2 * Real.pi * I * (w + (ℓ - 1) * (τ : ℂ))))
    (hm : m + letterWord bs 0 0 - M * letterWord bs 1 0 = m' + 1)
    (z : ℂ) :
    Complex.exp (2 * Real.pi * I *
      wordPhase bs ℓ m w τ (z + wordContourShift bs τ M)) =
      Complex.exp (2 * Real.pi * I * (τ : ℂ)) *
        Complex.exp (2 * Real.pi * I * wordPhase bs ℓ m' w τ z) := by
  let ε : ℂ := fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ)
  let k : ℤ := letterWord bs 0 1 - M * letterWord bs 1 1
  let S : ℂ := wordContourShift bs τ M
  have hcoeff := wordContourShift_phase_coefficient h m m' M hm
  have hsum := wordContourShift_phase_sum h m m' M hm
  have hlinear := wordPhase_shift_linear h ℓ m m' w S z
  have hphase : wordPhase bs ℓ m w τ (z + S) =
      wordPhase bs ℓ m' w τ z + (w - w / ε + ℓ * ((τ : ℂ) + k)) := by
    dsimp [ε, S, k] at hcoeff hsum ⊢
    rw [hcoeff, hsum] at hlinear
    linear_combination hlinear
  have hbase : Complex.exp (2 * Real.pi * I * (w - w / ε + ℓ * (τ : ℂ))) =
      Complex.exp (2 * Real.pi * I * (τ : ℂ)) := by
    have h₁ : Complex.exp (2 * Real.pi * I * (w - w / ε + ℓ * (τ : ℂ))) *
        Complex.exp (2 * Real.pi * I * (w / ε)) =
        Complex.exp (2 * Real.pi * I * (w + ℓ * (τ : ℂ))) := by
      rw [← Complex.exp_add]
      congr 1
      ring
    have h₂ : Complex.exp (2 * Real.pi * I * (τ : ℂ)) *
        Complex.exp (2 * Real.pi * I * (w + (ℓ - 1) * (τ : ℂ))) =
        Complex.exp (2 * Real.pi * I * (w + ℓ * (τ : ℂ))) := by
      rw [← Complex.exp_add]
      congr 1
      ring
    rw [hw] at h₁
    exact mul_right_cancel₀ (Complex.exp_ne_zero _) (h₁.trans h₂.symm)
  have hint : Complex.exp (2 * Real.pi * I * (w - w / ε + ℓ * ((τ : ℂ) + k))) =
      Complex.exp (2 * Real.pi * I * (w - w / ε + ℓ * (τ : ℂ))) := by
    apply exp_two_pi_I_eq_of_sub_intCast _ _ (ℓ * k)
    push_cast
    ring
  change Complex.exp (2 * Real.pi * I * wordPhase bs ℓ m w τ (z + S)) = _
  rw [hphase, show 2 * Real.pi * I *
      (wordPhase bs ℓ m' w τ z + (w - w / ε + ℓ * ((τ : ℂ) + k))) =
      2 * Real.pi * I * wordPhase bs ℓ m' w τ z +
        2 * Real.pi * I * (w - w / ε + ℓ * ((τ : ℂ) + k)) by ring,
    Complex.exp_add, hint, hbase]
  ring
private lemma wordPoleFactor_add_contourShift {bs : List ℤ} {τ : ℝ}
    (h : IsLetterWordFixedPoint bs τ) (m m' M : ℤ)
    (hm : m + letterWord bs 0 0 - M * letterWord bs 1 0 = m' + 1) (z : ℂ) :
    fiveTermPoleFactor (letterWord bs) τ m (z + wordContourShift bs τ M) =
      Complex.exp (2 * Real.pi * I * (τ : ℂ)) *
        fiveTermPoleFactor (letterWord bs) τ m' z := by
  let ε : ℂ := fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ)
  let T : ℂ := z + wordContourShift bs τ M
  have he1 : Complex.exp (2 * Real.pi * I * (T / ε)) =
      Complex.exp (2 * Real.pi * I * (z / ε + (τ : ℂ))) :=
    exp_two_pi_I_eq_of_sub_intCast _ _ (-M)
      (by simpa [T, ε] using wordContourShift_div_argument h M z)
  have he2 : Complex.exp (2 * Real.pi * I * (T + m * (τ : ℂ))) =
      Complex.exp (2 * Real.pi * I * (z + (m' + 1) * (τ : ℂ))) :=
    exp_two_pi_I_eq_of_sub_intCast _ _
      (letterWord bs 0 1 - M * letterWord bs 1 1)
      (by simpa [T] using wordContourShift_add_argument h m m' M hm z)
  have hmul1 : Complex.exp (2 * Real.pi * I * (z / ε + (τ : ℂ))) =
      Complex.exp (2 * Real.pi * I * (τ : ℂ)) *
        Complex.exp (2 * Real.pi * I * (z / ε)) := by
    rw [show 2 * Real.pi * I * (z / ε + (τ : ℂ)) =
      2 * Real.pi * I * (τ : ℂ) + 2 * Real.pi * I * (z / ε) by ring,
      Complex.exp_add]
  have hmul2 : Complex.exp (2 * Real.pi * I * (z + (m' + 1) * (τ : ℂ))) =
      Complex.exp (2 * Real.pi * I * (τ : ℂ)) *
        Complex.exp (2 * Real.pi * I * (z + m' * (τ : ℂ))) := by
    rw [show 2 * Real.pi * I * (z + (m' + 1) * (τ : ℂ)) =
      2 * Real.pi * I * (τ : ℂ) + 2 * Real.pi * I * (z + m' * (τ : ℂ)) by ring,
      Complex.exp_add]
  change fiveTermPoleFactor (letterWord bs) τ m T = _
  simp only [fiveTermPoleFactor]
  rw [he1, he2, hmul1, hmul2]
  ring
private lemma wordResidueKernel_shift_factor_eventuallyEq {bs : List ℤ} {τ : ℝ}
    (h : IsLetterWordFixedPoint bs τ) (ℓ p : ℤ) (w y : ℂ)
    (hw : Complex.exp (2 * Real.pi * I *
        (w / fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ))) =
      Complex.exp (2 * Real.pi * I * (w + (ℓ - 1) * (τ : ℂ))))
    (m m' M : ℤ) (hm : m + letterWord bs 0 0 - M * letterWord bs 1 0 = m' + 1)
    (z : ℂ) :
    (fun ζ => fiveTermWordResidueKernel bs ℓ p w y τ m
      (ζ + wordContourShift bs τ M)) =ᶠ[𝓝[≠] z]
      (fun ζ => faddeevWord bs (m' + 1) 1 ζ τ /
        faddeevWord bs (m' + p + 1) 1 (ζ + y) τ *
          (Complex.exp (2 * Real.pi * I * (τ : ℂ)) *
            Complex.exp (2 * Real.pi * I * wordPhase bs ℓ m' w τ ζ)) /
            (Complex.exp (2 * Real.pi * I * (τ : ℂ)) *
              fiveTermPoleFactor (letterWord bs) τ m' ζ)) := by
  let S := wordContourShift bs τ M
  have htS := tendsto_add_const_nhdsNE S z
  have htY := tendsto_add_const_nhdsNE y z
  have hK := (fiveTermWordResidueKernel_eventuallyEq h ℓ p w y m (z + S))
    |>.comp_tendsto htS
  have hN := wordProduct_add_contourShift_eventuallyEq h m M z
  have hD := (wordProduct_add_contourShift_eventuallyEq h (m + p) M (z + y))
    |>.comp_tendsto htY
  filter_upwards [hK, hN, hD] with ζ hKζ hNζ hDζ
  simp only [Function.comp_def] at hKζ hDζ
  have hpole := wordPoleFactor_add_contourShift h m m' M hm ζ
  have hphase := wordPhase_exp_add_contourShift h ℓ m m' M w hw hm ζ
  have harg : (ζ + S) + y = (ζ + y) + S := by abel
  change fiveTermWordResidueKernel bs ℓ p w y τ m (ζ + S) = _
  change fiveTermWordResidueKernel bs ℓ p w y τ m (ζ + S) =
    faddeevWord bs m 0 (ζ + S) τ /
      faddeevWord bs (m + p) 0 ((ζ + S) + y) τ *
        Complex.exp (2 * Real.pi * I * wordPhase bs ℓ m w τ (ζ + S)) /
          fiveTermPoleFactor (letterWord bs) τ m (ζ + S) at hKζ
  have hN' : faddeevWord bs m 0 (ζ + S) τ =
      faddeevWord bs (m' + 1) 1 ζ τ := by
    simpa only [S, hm] using hNζ
  have hD' : faddeevWord bs (m + p) 0 ((ζ + S) + y) τ =
      faddeevWord bs (m' + p + 1) 1 (ζ + y) τ := by
    rw [harg]
    simpa only [S, show m + p + letterWord bs 0 0 - M * letterWord bs 1 0 =
      m' + p + 1 by omega] using hDζ
  rw [hKζ, hN', hD', hpole, hphase]
private lemma wordShiftedFactor_mul_bracket_eventuallyEq {bs : List ℤ} {τ : ℝ}
    (h : IsLetterWordFixedPoint bs τ) (ℓ p : ℤ) (w y : ℂ) (m : ℤ) (z : ℂ) :
    (fun ζ => faddeevWord bs (m + 1) 1 ζ τ /
      faddeevWord bs (m + p + 1) 1 (ζ + y) τ *
        (Complex.exp (2 * Real.pi * I * (τ : ℂ)) *
          Complex.exp (2 * Real.pi * I * wordPhase bs ℓ m w τ ζ)) /
          (Complex.exp (2 * Real.pi * I * (τ : ℂ)) *
            fiveTermPoleFactor (letterWord bs) τ m ζ)) =ᶠ[𝓝[≠] z]
      (fun ζ => fiveTermWordResidueKernel bs ℓ p w y τ m ζ *
        fiveTermBracket (letterWord bs) τ p y m ζ) := by
  have hp := (h.periodsPos).slitPlane
  have ht := tendsto_add_const_nhdsNE y z
  have hK := fiveTermWordResidueKernel_eventuallyEq h ℓ p w y m z
  have hU := faddeevWord_index_add_one_left_eventuallyEq bs h.ne_nil m 0 hp z
  have hV := (faddeevWord_index_add_one_left_eventuallyEq bs h.ne_nil
    (m + p) 0 hp (z + y)).comp_tendsto ht
  have hU1 := faddeevWord_index_add_one_right_eventuallyEq bs h.ne_nil (m + 1) 0 hp z
  have hV1 := (faddeevWord_index_add_one_right_eventuallyEq bs h.ne_nil
    (m + p + 1) 0 hp (z + y)).comp_tendsto ht
  have hVne := ht.eventually (eventually_faddeevWord_ne_zero bs (m + p) 0 hp (z + y))
  have hAB := eventually_wordPoleFactor_ne_zero h m z
  have hden := eventually_wordBracket_den_ne h m y z
  filter_upwards [hK, hU, hV, hU1, hV1, hVne, hAB, hden]
    with ζ hKζ hUζ hVζ hU1ζ hV1ζ hVneζ hABζ hdenζ
  let ε : ℂ := fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ)
  let A := Complex.exp (2 * Real.pi * I * (ζ / ε))
  let B := Complex.exp (2 * Real.pi * I * (ζ + m * (τ : ℂ)))
  let D := Complex.exp (2 * Real.pi * I * (ζ + y + (m + p) * (τ : ℂ)))
  let F := Complex.exp (2 * Real.pi * I * ((ζ + y) / ε))
  let Q := Complex.exp (2 * Real.pi * I * (τ : ℂ))
  let U := faddeevWord bs m 0 ζ τ
  let V := faddeevWord bs (m + p) 0 (ζ + y) τ
  let U1 := faddeevWord bs (m + 1) 0 ζ τ
  let V1 := faddeevWord bs (m + p + 1) 0 (ζ + y) τ
  let U11 := faddeevWord bs (m + 1) 1 ζ τ
  let V11 := faddeevWord bs (m + p + 1) 1 (ζ + y) τ
  let E := Complex.exp (2 * Real.pi * I * wordPhase bs ℓ m w τ ζ)
  have halg := FiniteFiveTerm.shift_algebra A B D F Q U V U1 V1 U11 V11 E
    (Complex.exp_ne_zero _) hABζ hdenζ.1 hdenζ.2 hVneζ hUζ.symm
    (by simpa only [Function.comp_def, Int.cast_add] using hVζ.symm)
    (by simpa only [Int.cast_zero, zero_mul, add_zero, zero_add] using hU1ζ)
    (by simpa only [Function.comp_def, Int.cast_zero, zero_mul, add_zero, zero_add]
      using hV1ζ)
  change U11 / V11 * (Q * E) / (Q * (A - B)) =
    fiveTermWordResidueKernel bs ℓ p w y τ m ζ *
      fiveTermBracket (letterWord bs) τ p y m ζ
  rw [hKζ]
  exact halg
private lemma wordResidueKernel_shift_eventuallyEq {bs : List ℤ} {τ : ℝ}
    (h : IsLetterWordFixedPoint bs τ) (ℓ p : ℤ) (w y : ℂ)
    (hw : Complex.exp (2 * Real.pi * I *
        (w / fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ))) =
      Complex.exp (2 * Real.pi * I * (w + (ℓ - 1) * (τ : ℂ))))
    (m m' M : ℤ) (hm : m + letterWord bs 0 0 - M * letterWord bs 1 0 = m' + 1)
    (z : ℂ) :
    (fun ζ => fiveTermWordResidueKernel bs ℓ p w y τ m
      (ζ + wordContourShift bs τ M)) =ᶠ[𝓝[≠] z]
      (fun ζ => fiveTermWordResidueKernel bs ℓ p w y τ m' ζ *
        fiveTermBracket (letterWord bs) τ p y m' ζ) :=
  (wordResidueKernel_shift_factor_eventuallyEq h ℓ p w y hw m m' M hm z).trans
    (wordShiftedFactor_mul_bracket_eventuallyEq h ℓ p w y m' z)
private def wordReindex {bs : List ℤ} {τ : ℝ} (h : IsLetterWordFixedPoint bs τ) :
    FiveTermIndex (letterWord bs) ≃ FiveTermIndex (letterWord bs) :=
  letI : NeZero (letterWord bs 1 0).toNat :=
    ⟨by have := h.fixedPoint.lowerLeft_pos; omega⟩
  Equiv.addRight (((letterWord bs 0 0 - 1 : ℤ) : FiveTermIndex (letterWord bs)))
private lemma wordReindex_exists_quotient {bs : List ℤ} {τ : ℝ}
    (h : IsLetterWordFixedPoint bs τ) (m : FiveTermIndex (letterWord bs)) :
    ∃ M : ℤ, ((m : ℕ) : ℤ) + letterWord bs 0 0 -
        M * letterWord bs 1 0 =
      (((wordReindex h m : FiveTermIndex (letterWord bs)) : ℕ) : ℤ) + 1 := by
  let c : ℕ := (letterWord bs 1 0).toNat
  let a : ℤ := letterWord bs 0 0 - 1
  have hcpos : 0 < letterWord bs 1 0 := h.fixedPoint.lowerLeft_pos
  have hc : (c : ℤ) = letterWord bs 1 0 := by exact Int.toNat_of_nonneg hcpos.le
  have hcne : NeZero c := ⟨by omega⟩
  have heq : (wordReindex h m : Fin c) = @Fin.intCast c hcne ((m.val : ℤ) + a) := by
    change m + @Fin.intCast c hcne a = @Fin.intCast c hcne ((m.val : ℤ) + a)
    apply Fin.ext
    rw [Fin.val_add]
    have haVal : (Fin.intCast a : Fin c).val = (a % (c : ℤ)).toNat :=
      @Fin.val_intCast c hcne a
    have hsumVal : (Fin.intCast ((m.val : ℤ) + a) : Fin c).val =
        (((m.val : ℤ) + a) % (c : ℤ)).toNat :=
      @Fin.val_intCast c hcne ((m.val : ℤ) + a)
    rw [haVal, hsumVal]
    have ha0 : 0 ≤ a % (c : ℤ) := Int.emod_nonneg _ (by omega)
    have hmodZ : (((m.val + (a % (c : ℤ)).toNat) % c : ℕ) : ℤ) =
        ((m.val : ℤ) + a % (c : ℤ)) % (c : ℤ) := by
      rw [Int.natCast_emod]
      congr 1
      simp only [Nat.cast_add, Int.toNat_of_nonneg ha0]
    have hmodA : ((m.val : ℤ) + a % (c : ℤ)) % (c : ℤ) =
        ((m.val : ℤ) + a) % (c : ℤ) := by
      simpa only [add_comm] using Int.emod_add_emod a (c : ℤ) (m.val : ℤ)
    change (m.val + (a % (c : ℤ)).toNat) % c =
      (((m.val : ℤ) + a) % (c : ℤ)).toNat
    omega
  have hmod : (((wordReindex h m).val : ℕ) : ℤ) =
      ((m.val : ℤ) + a) % (c : ℤ) := by
    calc
      _ = ((@Fin.intCast c hcne ((m.val : ℤ) + a)).val : ℤ) :=
        congrArg (fun n : Fin c => (n.val : ℤ)) heq
      _ = ((((m.val : ℤ) + a) % (c : ℤ)).toNat : ℤ) :=
        congrArg (fun n : ℕ => (n : ℤ)) (@Fin.val_intCast c hcne ((m.val : ℤ) + a))
      _ = _ := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  refine ⟨((m.val : ℤ) + a) / (c : ℤ), ?_⟩
  have hdiv := Int.emod_add_mul_ediv ((m.val : ℤ) + a) (c : ℤ)
  have ha : letterWord bs 0 0 = a + 1 := by dsimp [a]; omega
  linear_combination ha + (((m.val : ℤ) + a) / (c : ℤ)) * hc - hdiv - hmod
private lemma wordContourShift_coordinate {bs : List ℤ} {τ : ℝ}
    (h : IsLetterWordFixedPoint bs τ) (m m' M : ℤ)
    (hm : m + letterWord bs 0 0 - M * letterWord bs 1 0 = m' + 1)
    (z : ℂ) :
    z + (fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) - 1) /
        ((letterWord bs 1 0 : ℤ) : ℂ) -
      (m : ℂ) * fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) /
        ((letterWord bs 1 0 : ℤ) : ℂ) =
      (z - (m' : ℂ) * fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) /
        ((letterWord bs 1 0 : ℤ) : ℂ)) + wordContourShift bs τ M := by
  let γ := letterWord bs
  let ρ : ℂ := τ
  let ε : ℂ := fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) ρ
  let a : ℂ := γ 0 0
  let b : ℂ := γ 0 1
  let c : ℂ := γ 1 0
  let d : ℂ := γ 1 1
  have hc0 : c ≠ 0 := by
    dsimp [c]
    exact_mod_cast (ne_of_gt h.fixedPoint.lowerLeft_pos)
  have hε : ε = c * ρ + d := rfl
  have hdetZ : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = (1 : ℤ) := by
    simpa only [Matrix.det_fin_two] using Matrix.SpecialLinearGroup.det_coe γ
  have hdet : a * d - b * c = 1 := by
    dsimp [a, b, c, d]
    exact_mod_cast hdetZ
  have hroot : c * (a * ρ + b) = a * ε - 1 := by
    calc
      c * (a * ρ + b) = a * (c * ρ + d) - (a * d - b * c) := by ring
      _ = a * ε - 1 := by rw [← hε, hdet]
  have hmC : (m : ℂ) + a - M * c = (m' : ℂ) + 1 := by
    dsimp [a, c]
    exact_mod_cast hm
  change z + (ε - 1) / c - m * ε / c =
    (z - m' * ε / c) + (a * ρ + b - M * ε)
  field_simp [hc0]
  linear_combination -hroot - ε * hmC
private def wordCommonResidue (bs : List ℤ) (ℓ p : ℤ) (w y : ℂ) (τ : ℝ)
    (m : FiveTermIndex (letterWord bs)) (z : ℂ) : ℂ :=
  fiveTermWordResidueKernel bs ℓ p w y τ ((m : ℕ) : ℤ)
    (z - ((m : ℕ) : ℂ) * fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) /
      ((letterWord bs 1 0 : ℤ) : ℂ))
private def wordCommonBracket (bs : List ℤ) (p : ℤ) (y : ℂ) (τ : ℝ)
    (m : FiveTermIndex (letterWord bs)) (z : ℂ) : ℂ :=
  fiveTermBracket (letterWord bs) τ p y ((m : ℕ) : ℤ)
    (z - ((m : ℕ) : ℂ) * fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) /
      ((letterWord bs 1 0 : ℤ) : ℂ))
private lemma wordResidueSum_shift_summand_eventuallyEq {bs : List ℤ} {τ : ℝ}
    (h : IsLetterWordFixedPoint bs τ) (ℓ p : ℤ) (w y : ℂ)
    (hw : Complex.exp (2 * Real.pi * I *
        (w / fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ))) =
      Complex.exp (2 * Real.pi * I * (w + (ℓ - 1) * (τ : ℂ))))
    (m : FiveTermIndex (letterWord bs)) (z : ℂ) :
    (fun ζ => wordCommonResidue bs ℓ p w y τ m
      (ζ + (fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) - 1) /
        ((letterWord bs 1 0 : ℤ) : ℂ))) =ᶠ[𝓝[≠] z]
    (fun ζ => wordCommonResidue bs ℓ p w y τ (wordReindex h m) ζ *
      wordCommonBracket bs p y τ (wordReindex h m) ζ) := by
  dsimp only [wordCommonResidue, wordCommonBracket]
  obtain ⟨M, hm⟩ := wordReindex_exists_quotient h m
  let m' := wordReindex h m
  let v : ℂ := ((m' : ℕ) : ℂ) * fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) /
    ((letterWord bs 1 0 : ℤ) : ℂ)
  have ht : Tendsto (fun ζ : ℂ => ζ - v) (𝓝[≠] z) (𝓝[≠] (z - v)) := by
    simpa only [sub_eq_add_neg] using tendsto_add_const_nhdsNE (-v) z
  have hs := (wordResidueKernel_shift_eventuallyEq h ℓ p w y hw
    ((m : ℕ) : ℤ) ((m' : ℕ) : ℤ) M hm (z - v)).comp_tendsto ht
  filter_upwards [hs] with ζ hζ
  have hcoord := wordContourShift_coordinate h ((m : ℕ) : ℤ) ((m' : ℕ) : ℤ) M hm ζ
  simp only [Int.cast_natCast] at hcoord
  simp only [Function.comp_def] at hζ
  change _ = fiveTermWordResidueKernel bs ℓ p w y τ ((m' : ℕ) : ℤ) (ζ - v) *
    fiveTermBracket (letterWord bs) τ p y ((m' : ℕ) : ℤ) (ζ - v)
  rw [hcoord]
  exact hζ
private lemma wordResidueSum_bracket_summand_eventuallyEq {bs : List ℤ} {τ : ℝ}
    (h : IsLetterWordFixedPoint bs τ) (ℓ p : ℤ) (w y : ℂ)
    (hy : Complex.exp (2 * Real.pi * I *
        (y / fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ))) =
      Complex.exp (2 * Real.pi * I * (y + p * (τ : ℂ))))
    (m : FiveTermIndex (letterWord bs)) (z : ℂ) :
    (fun ζ => fiveTermWordResidueKernel bs ℓ p w y τ ((m : ℕ) : ℤ)
      (ζ - ((m : ℕ) : ℂ) * fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) /
        ((letterWord bs 1 0 : ℤ) : ℂ)) *
        (1 - fiveTermBracket (letterWord bs) τ p y ((m : ℕ) : ℤ)
          (ζ - ((m : ℕ) : ℂ) * fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) /
            ((letterWord bs 1 0 : ℤ) : ℂ)))) =ᶠ[𝓝[≠] z]
      (fun ζ => fiveTermWordDifferenceKernel bs ℓ p w y τ ((m : ℕ) : ℤ)
        (ζ - ((m : ℕ) : ℂ) * fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) /
          ((letterWord bs 1 0 : ℤ) : ℂ))) := by
  let v : ℂ := ((m : ℕ) : ℂ) * fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) /
    ((letterWord bs 1 0 : ℤ) : ℂ)
  have ht : Tendsto (fun ζ : ℂ => ζ - v) (𝓝[≠] z) (𝓝[≠] (z - v)) := by
    simpa only [sub_eq_add_neg] using tendsto_add_const_nhdsNE (-v) z
  simpa only [Function.comp_def] using
    (fiveTermWordResidueKernel_mul_one_sub_bracket h ℓ p w y hy ((m : ℕ) : ℤ)
      (z - v)).comp_tendsto ht
theorem fiveTermWordResidueSum_sub_shift_eventuallyEq {bs : List ℤ} {τ : ℝ}
    (h : IsLetterWordFixedPoint bs τ) (ℓ p : ℤ) (w y : ℂ)
    (hw : Complex.exp (2 * Real.pi * I *
        (w / fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ))) =
      Complex.exp (2 * Real.pi * I * (w + (ℓ - 1) * (τ : ℂ))))
    (hy : Complex.exp (2 * Real.pi * I *
        (y / fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ))) =
      Complex.exp (2 * Real.pi * I * (y + p * (τ : ℂ))))
    (z : ℂ) :
    (fun ζ => fiveTermWordResidueSum bs ℓ p w y τ ζ -
        fiveTermWordResidueSum bs ℓ p w y τ
          (ζ + (fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) - 1) /
            ((letterWord bs 1 0 : ℤ) : ℂ))) =ᶠ[𝓝[≠] z]
      fiveTermWordDifferenceSum bs ℓ p w y τ := by
  let e := wordReindex h
  have hs := Filter.eventually_all.mpr (fun m : FiveTermIndex (letterWord bs) =>
    wordResidueSum_shift_summand_eventuallyEq h ℓ p w y hw m z)
  have hb := Filter.eventually_all.mpr (fun m : FiveTermIndex (letterWord bs) =>
    wordResidueSum_bracket_summand_eventuallyEq h ℓ p w y hy m z)
  filter_upwards [hs, hb] with ζ hsζ hbζ
  let f : FiveTermIndex (letterWord bs) → ℂ := fun m =>
    fiveTermWordResidueKernel bs ℓ p w y τ ((m : ℕ) : ℤ)
      (ζ - ((m : ℕ) : ℂ) * fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) /
        ((letterWord bs 1 0 : ℤ) : ℂ))
  let b : FiveTermIndex (letterWord bs) → ℂ := fun m =>
    fiveTermBracket (letterWord bs) τ p y ((m : ℕ) : ℤ)
      (ζ - ((m : ℕ) : ℂ) * fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) /
        ((letterWord bs 1 0 : ℤ) : ℂ))
  let g : FiveTermIndex (letterWord bs) → ℂ := fun m =>
    fiveTermWordDifferenceKernel bs ℓ p w y τ ((m : ℕ) : ℤ)
      (ζ - ((m : ℕ) : ℂ) * fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) /
        ((letterWord bs 1 0 : ℤ) : ℂ))
  have hsum : (∑ m : FiveTermIndex (letterWord bs),
      fiveTermWordResidueKernel bs ℓ p w y τ ((m : ℕ) : ℤ)
        (ζ + (fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) - 1) /
          ((letterWord bs 1 0 : ℤ) : ℂ) -
          ((m : ℕ) : ℂ) * fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) /
            ((letterWord bs 1 0 : ℤ) : ℂ))) =
      ∑ m, f (e m) * b (e m) := by
    exact Finset.sum_congr rfl (fun m hm => hsζ m)
  change (∑ m, f m) - (∑ m : FiveTermIndex (letterWord bs),
    fiveTermWordResidueKernel bs ℓ p w y τ ((m : ℕ) : ℤ)
      (ζ + (fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) - 1) /
        ((letterWord bs 1 0 : ℤ) : ℂ) -
        ((m : ℕ) : ℂ) * fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) /
          ((letterWord bs 1 0 : ℤ) : ℂ))) =
    ∑ m, g m
  rw [hsum]
  exact FiniteFiveTerm.finite_telescope e f b g (fun m => hbζ m)
theorem ae_fiveTermWordResidueSum_sub_shift_eq {bs : List ℤ} {τ : ℝ}
    (h : IsLetterWordFixedPoint bs τ) (ℓ p : ℤ) (w y : ℂ)
    (hw : Complex.exp (2 * Real.pi * I *
        (w / fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ))) =
      Complex.exp (2 * Real.pi * I * (w + (ℓ - 1) * (τ : ℂ))))
    (hy : Complex.exp (2 * Real.pi * I *
        (y / fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ))) =
      Complex.exp (2 * Real.pi * I * (y + p * (τ : ℂ))))
    (x : ℝ) :
    ∀ᵐ t : ℝ,
      fiveTermWordResidueSum bs ℓ p w y τ ((x : ℂ) + t * I) -
        fiveTermWordResidueSum bs ℓ p w y τ
          ((x : ℂ) + t * I + (fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) - 1) /
            ((letterWord bs 1 0 : ℤ) : ℂ)) =
      fiveTermWordDifferenceSum bs ℓ p w y τ ((x : ℂ) + t * I) := by
  have ht := ae_eq_comp_affine_of_forall_eventuallyEq_nhdsNE
    (fun z => fiveTermWordResidueSum_sub_shift_eventuallyEq h ℓ p w y hw hy z)
    I (x : ℂ) Complex.I_ne_zero
  simpa only [mul_comm I, add_comm] using ht
end SIC
end
end

section
noncomputable section
open Complex Filter MeasureTheory Set
open scoped Topology MatrixGroups
namespace SIC
def fiveTermWordPhase (bs : List ℤ) (ℓ : ℤ) (w : ℂ) (m : ℤ)
    (z τ : ℂ) : ℂ :=
  2 * Real.pi * I *
    ((((letterWord bs 1 0 : ℤ) : ℂ) * z +
        fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ * m) * w /
      fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ + ℓ * (z + m * τ))
private def fiveTermWordPhaseCoeff (bs : List ℤ) (ℓ : ℤ) (w τ : ℂ) : ℂ :=
  2 * Real.pi * I *
    (((letterWord bs 1 0 : ℤ) : ℂ) * w /
      fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ + ℓ)
def fiveTermWordReflectedPhase (bs : List ℤ) (ℓ p m : ℤ)
    (w y z τ : ℂ) : ℂ :=
  2 * Real.pi * I *
      (faddeevReflectionExponent (letterWord bs) (-(m + 1)) 0 (-z) τ -
        faddeevReflectionExponent (letterWord bs) (-(m + p)) 0 (-(z + y)) τ) +
    fiveTermWordPhase bs ℓ w m z τ
private def fiveTermWordReflectedPhaseCoeff (bs : List ℤ) (ℓ p : ℤ)
    (w y τ : ℂ) : ℂ :=
  2 * Real.pi * I *
    (((letterWord bs 1 0 : ℤ) : ℂ) * (w + y) /
      fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ + ℓ + p - 1)
lemma fiveTermWordPhase_eq_affine (bs : List ℤ) (ℓ m : ℤ)
    (w z τ : ℂ) :
    fiveTermWordPhase bs ℓ w m z τ =
      fiveTermWordPhaseCoeff bs ℓ w τ * z + fiveTermWordPhase bs ℓ w m 0 τ := by
  simp only [fiveTermWordPhase, fiveTermWordPhaseCoeff]
  ring
lemma fiveTermWordReflectedPhase_eq_affine (bs : List ℤ) (ℓ p m : ℤ)
    (w y z τ : ℂ) :
    fiveTermWordReflectedPhase bs ℓ p m w y z τ =
      fiveTermWordReflectedPhaseCoeff bs ℓ p w y τ * z +
        fiveTermWordReflectedPhase bs ℓ p m w y 0 τ := by
  simp only [fiveTermWordReflectedPhase, fiveTermWordReflectedPhaseCoeff,
    fiveTermWordPhase, faddeevReflectionExponent]
  push_cast
  ring
private lemma fiveTermWordDenominator_ne_zero (bs : List ℤ)
    {τ₀ : ℝ} (hτ₀ : FaddeevWordPeriodsPos bs τ₀) :
    fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ₀ : ℂ) ≠ 0 := by
  by_cases hbs : bs = []
  · subst bs
    simp [letterWord, fltDenominator]
  have h := hτ₀.fltDenominator_pos hbs
  have hc : (fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ₀ : ℂ) ≠ 0 := by
    rw [← ofReal_fltDenominator]
    exact_mod_cast h.ne'
  simpa [fltDenominator] using hc
lemma fiveTermWordPhaseCoeff_atReal (bs : List ℤ) (ℓ : ℤ)
    (w τ₀ : ℝ) :
    fiveTermWordPhaseCoeff bs ℓ w τ₀ =
      2 * Real.pi * I * (fiveTermUpperRate (letterWord bs) ℓ w τ₀ : ℂ) := by
  simp only [fiveTermWordPhaseCoeff, fiveTermUpperRate]
  congr 1
  simp only [← ofReal_fltDenominator]
  norm_cast
lemma fiveTermWordReflectedPhaseCoeff_atReal (bs : List ℤ) (ℓ p : ℤ)
    (w y τ₀ : ℝ) :
    fiveTermWordReflectedPhaseCoeff bs ℓ p w y τ₀ =
      2 * Real.pi * I * (fiveTermLowerRate (letterWord bs) ℓ p w y τ₀ : ℂ) := by
  simp only [fiveTermWordReflectedPhaseCoeff, fiveTermLowerRate]
  congr 1
  simp only [← ofReal_fltDenominator]
  norm_cast
private lemma continuousAt_fiveTermWordPhaseCoeff (bs : List ℤ)
    {τ₀ : ℝ} (hτ₀ : FaddeevWordPeriodsPos bs τ₀) (ℓ : ℤ) (w : ℂ) :
    ContinuousAt (fiveTermWordPhaseCoeff bs ℓ w) (τ₀ : ℂ) := by
  have hJ := fiveTermWordDenominator_ne_zero bs hτ₀
  unfold fiveTermWordPhaseCoeff fltDenominator at hJ ⊢
  fun_prop
private lemma continuousAt_fiveTermWordReflectedPhaseCoeff (bs : List ℤ)
    {τ₀ : ℝ} (hτ₀ : FaddeevWordPeriodsPos bs τ₀)
    (ℓ p : ℤ) (w y : ℂ) :
    ContinuousAt (fiveTermWordReflectedPhaseCoeff bs ℓ p w y) (τ₀ : ℂ) := by
  have hJ := fiveTermWordDenominator_ne_zero bs hτ₀
  unfold fiveTermWordReflectedPhaseCoeff fltDenominator at hJ ⊢
  fun_prop
private lemma continuousAt_fiveTermWordPhase_zero (bs : List ℤ)
    {τ₀ : ℝ} (hτ₀ : FaddeevWordPeriodsPos bs τ₀) (ℓ m : ℤ) (w : ℂ) :
    ContinuousAt (fun τ : ℂ => fiveTermWordPhase bs ℓ w m 0 τ) (τ₀ : ℂ) := by
  have hJ := fiveTermWordDenominator_ne_zero bs hτ₀
  unfold fiveTermWordPhase fltDenominator at hJ ⊢
  fun_prop
private lemma continuousAt_fiveTermWordReflectedPhase_zero (bs : List ℤ)
    {τ₀ : ℝ} (hτ₀ : FaddeevWordPeriodsPos bs τ₀)
    (ℓ p m : ℤ) (w y : ℂ) :
    ContinuousAt (fun τ : ℂ => fiveTermWordReflectedPhase bs ℓ p m w y 0 τ)
      (τ₀ : ℂ) := by
  have hJ := fiveTermWordDenominator_ne_zero bs hτ₀
  unfold fiveTermWordReflectedPhase faddeevReflectionExponent fiveTermWordPhase flt
  unfold fltDenominator at hJ ⊢
  fun_prop
private lemma exists_norm_exp_fiveTermWordPhase_le (bs : List ℤ) {τ₀ : ℝ}
    (hτ₀ : FaddeevWordPeriodsPos bs τ₀) (ℓ m : ℤ) (w x : ℝ)
    (hRate : 0 < fiveTermUpperRate (letterWord bs) ℓ w τ₀) :
    ∃ ε C κ : ℝ, 0 < ε ∧ 0 < C ∧ 0 < κ ∧
      ∀ τ : ℂ, ‖τ - (τ₀ : ℂ)‖ ≤ ε → ∀ t : ℝ, 0 ≤ t →
        ‖Complex.exp (fiveTermWordPhase bs ℓ w m ((x : ℂ) + t * I) τ)‖ ≤
          C * Real.exp (-κ * t) := by
  have hIm : 0 < (fiveTermWordPhaseCoeff bs ℓ w (τ₀ : ℂ)).im := by
    rw [fiveTermWordPhaseCoeff_atReal]
    simp [Complex.mul_im]
    nlinarith [Real.pi_pos]
  obtain ⟨ε, C, κ, hε, hC, hκ, hbound⟩ :=
    exists_norm_exp_affine_vertical_le
      (continuousAt_fiveTermWordPhaseCoeff bs hτ₀ ℓ w)
      (continuousAt_fiveTermWordPhase_zero bs hτ₀ ℓ m w) hIm x
  refine ⟨ε, C, κ, hε, hC, hκ, fun τ hτ t ht => ?_⟩
  rw [fiveTermWordPhase_eq_affine]
  exact hbound τ hτ t ht
private lemma exists_norm_exp_fiveTermWordReflectedPhase_le (bs : List ℤ)
    {τ₀ : ℝ} (hτ₀ : FaddeevWordPeriodsPos bs τ₀) (ℓ p m : ℤ)
    (w y x : ℝ) (hRate : fiveTermLowerRate (letterWord bs) ℓ p w y τ₀ < 0) :
    ∃ ε C κ : ℝ, 0 < ε ∧ 0 < C ∧ 0 < κ ∧
      ∀ τ : ℂ, ‖τ - (τ₀ : ℂ)‖ ≤ ε → ∀ t : ℝ, t ≤ 0 →
        ‖Complex.exp (fiveTermWordReflectedPhase bs ℓ p m w y
          ((x : ℂ) + t * I) τ)‖ ≤ C * Real.exp (κ * t) := by
  have hIm : (fiveTermWordReflectedPhaseCoeff bs ℓ p w y (τ₀ : ℂ)).im < 0 := by
    rw [fiveTermWordReflectedPhaseCoeff_atReal]
    simp [Complex.mul_im]
    nlinarith [Real.pi_pos]
  obtain ⟨ε, C, κ, hε, hC, hκ, hbound⟩ :=
    exists_norm_exp_affine_vertical_le_of_im_neg
      (continuousAt_fiveTermWordReflectedPhaseCoeff bs hτ₀ ℓ p w y)
      (continuousAt_fiveTermWordReflectedPhase_zero bs hτ₀ ℓ p m w y) hIm x
  refine ⟨ε, C, κ, hε, hC, hκ, fun τ hτ t ht => ?_⟩
  rw [fiveTermWordReflectedPhase_eq_affine]
  exact hbound τ hτ t ht
def fiveTermWordReflectionFactor (bs : List ℤ) (k : ℤ) (z τ : ℂ) : ℂ :=
  (-1 : ℂ) ^ k * Complex.exp (2 * Real.pi * I *
      faddeevReflectionExponent (letterWord bs) (-k) 0 (-z) τ) *
    Complex.exp (-(Real.pi : ℂ) * I *
      (((bs.sum : ℤ) : ℂ) - 3 * bs.length) / 6)
private lemma fiveTermWordReflectionFactor_ne_zero (bs : List ℤ) (k : ℤ)
    (z τ : ℂ) : fiveTermWordReflectionFactor bs k z τ ≠ 0 := by
  unfold fiveTermWordReflectionFactor
  exact mul_ne_zero (mul_ne_zero (zpow_ne_zero k (by norm_num))
    (Complex.exp_ne_zero _)) (Complex.exp_ne_zero _)
private lemma exists_norm_fiveTermWord_normalized_sub_one_le
    (bs : List ℤ) (lower : Bool) (hbs : lower = true → bs ≠ []) {τ₀ : ℝ}
    (hτ₀ : FaddeevWordPeriodsPos bs τ₀) (k : ℤ) (K : ℝ) :
    ∃ ε C κ R : ℝ, 0 < ε ∧ 0 < C ∧ 0 < κ ∧ 0 < R ∧
      ∀ τ z : ℂ, ‖τ - (τ₀ : ℂ)‖ ≤ ε →
        |z.re| ≤ K * (if lower then -z.im else z.im) →
        R ≤ (if lower then -z.im else z.im) →
        ‖(if lower then faddeevWord bs k 0 z τ /
            fiveTermWordReflectionFactor bs k z τ
          else faddeevWord bs k 0 z τ) - 1‖ ≤
            C * Real.exp (-κ * (if lower then -z.im else z.im)) := by
  cases lower with
  | false =>
      simpa using exists_norm_faddeevWord_sub_one_le bs hτ₀ k 0 K
  | true =>
      simpa [fiveTermWordReflectionFactor] using
        exists_norm_faddeevWord_div_reflection_sub_one_le bs (hbs rfl) hτ₀ k 0 K
private lemma exists_norm_fiveTermWord_ratio_sector
    (bs : List ℤ) (lower : Bool) (hbs : lower = true → bs ≠ []) {τ₀ : ℝ}
    (hτ₀ : FaddeevWordPeriodsPos bs τ₀) (p m : ℤ) (y K : ℝ) :
    ∃ ε R : ℝ, 0 < ε ∧ 0 < R ∧
      ∀ τ : ℂ, ‖τ - (τ₀ : ℂ)‖ ≤ ε → ∀ z : ℂ,
        |z.re| ≤ K * (if lower then -z.im else z.im) →
        R ≤ (if lower then -z.im else z.im) →
        ‖(if lower then faddeevWord bs (m + 1) 0 z τ /
              fiveTermWordReflectionFactor bs (m + 1) z τ
            else faddeevWord bs (m + 1) 0 z τ) /
          (if lower then faddeevWord bs (m + p) 0 (z + y) τ /
              fiveTermWordReflectionFactor bs (m + p) (z + y) τ
            else faddeevWord bs (m + p) 0 (z + y) τ)‖ ≤ 3 := by
  let K' := max K 0 + |y|
  obtain ⟨ε₁, C₁, κ₁, R₁, hε₁, _, hκ₁, _, h₁⟩ :=
    exists_norm_fiveTermWord_normalized_sub_one_le bs lower hbs hτ₀ (m + 1) K'
  obtain ⟨ε₂, C₂, κ₂, R₂, hε₂, _, hκ₂, _, h₂⟩ :=
    exists_norm_fiveTermWord_normalized_sub_one_le bs lower hbs hτ₀ (m + p) K'
  let R := max 1 (max R₁ (max R₂ (max (2 * C₁ / κ₁) (2 * C₂ / κ₂))))
  let ε := min ε₁ ε₂
  refine ⟨ε, R, lt_min hε₁ hε₂,
    lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun τ hτ z hz ht => ?_⟩
  let s := if lower then -z.im else z.im
  have hs : 1 ≤ s := (le_max_left _ _).trans ht
  have hle (a : ℝ) (ha : a ≤ R) : a ≤ s := ha.trans ht
  have hsShift : (if lower then -(z + y).im else (z + y).im) = s := by
    simp [s]
  have h₁' := h₁ τ z (hτ.trans (by simp [ε]))
    (abs_re_le_widened_sector z y K s (zero_le_one.trans hs) hz)
    (hle R₁ (by simp [R]))
  have h₂' := h₂ τ (z + y) (hτ.trans (by simp [ε]))
    (by rw [hsShift]; exact abs_re_add_ofReal_le_widened_sector z y K s hs hz)
    (by rw [hsShift]; exact hle R₂ (by simp [R]))
  have hC₁ : 2 * C₁ ≤ κ₁ * s := by
    have h := (div_le_iff₀ hκ₁).mp (hle (2 * C₁ / κ₁) (by simp [R]))
    nlinarith
  have hC₂ : 2 * C₂ ≤ κ₂ * s := by
    have h := (div_le_iff₀ hκ₂).mp (hle (2 * C₂ / κ₂) (by simp [R]))
    nlinarith
  apply norm_div_le_three_of_exponential_bounds _ _ hC₁ hC₂
  · exact h₁'
  · simpa only [hsShift] using h₂'
lemma exists_norm_fiveTermWord_ratio_upper_sector (bs : List ℤ) {τ₀ : ℝ}
    (hτ₀ : FaddeevWordPeriodsPos bs τ₀) (p m : ℤ) (y K : ℝ) :
    ∃ ε R : ℝ, 0 < ε ∧ 0 < R ∧
      ∀ τ : ℂ, ‖τ - (τ₀ : ℂ)‖ ≤ ε → ∀ z : ℂ, |z.re| ≤ K * z.im → R ≤ z.im →
      ‖faddeevWord bs (m + 1) 0 z τ /
        faddeevWord bs (m + p) 0 (z + y) τ‖ ≤ 3 := by
  simpa using exists_norm_fiveTermWord_ratio_sector bs false (by simp) hτ₀ p m y K
lemma exists_norm_fiveTermWord_ratio_lower_sector (bs : List ℤ) (hbs : bs ≠ []) {τ₀ : ℝ}
    (hτ₀ : FaddeevWordPeriodsPos bs τ₀) (p m : ℤ) (y K : ℝ) :
    ∃ ε R : ℝ, 0 < ε ∧ 0 < R ∧
      ∀ τ : ℂ, ‖τ - (τ₀ : ℂ)‖ ≤ ε → ∀ z : ℂ, |z.re| ≤ K * -z.im → R ≤ -z.im →
      ‖(faddeevWord bs (m + 1) 0 z τ /
          fiveTermWordReflectionFactor bs (m + 1) z τ) /
        (faddeevWord bs (m + p) 0 (z + y) τ /
          fiveTermWordReflectionFactor bs (m + p) (z + y) τ)‖ ≤ 3 := by
  simpa using exists_norm_fiveTermWord_ratio_sector bs true (by simpa) hτ₀ p m y K
private lemma exists_norm_fiveTermWord_ratio_vertical
    (bs : List ℤ) (lower : Bool) (hbs : lower = true → bs ≠ []) {τ₀ : ℝ}
    (hτ₀ : FaddeevWordPeriodsPos bs τ₀) (p m : ℤ) (y x : ℝ) :
    ∃ ε T : ℝ, 0 < ε ∧ 0 < T ∧
      ∀ τ : ℂ, ‖τ - (τ₀ : ℂ)‖ ≤ ε → ∀ t : ℝ,
        (if lower then t ≤ -T else T ≤ t) →
        ‖(if lower then faddeevWord bs (m + 1) 0 ((x : ℂ) + t * I) τ /
              fiveTermWordReflectionFactor bs (m + 1) ((x : ℂ) + t * I) τ
            else faddeevWord bs (m + 1) 0 ((x : ℂ) + t * I) τ) /
          (if lower then faddeevWord bs (m + p) 0 (((x : ℂ) + t * I) + y) τ /
              fiveTermWordReflectionFactor bs (m + p) (((x : ℂ) + t * I) + y) τ
            else faddeevWord bs (m + p) 0 (((x : ℂ) + t * I) + y) τ)‖ ≤ 3 := by
  obtain ⟨ε, R, hε, hR, hbound⟩ :=
    exists_norm_fiveTermWord_ratio_sector bs lower hbs hτ₀ p m y 1
  refine ⟨ε, max R |x|, hε, lt_of_lt_of_le hR (le_max_left _ _),
    fun τ hτ t ht => ?_⟩
  have hs : |x| ≤ (if lower then -t else t) := by
    cases lower <;> dsimp at ht ⊢
    all_goals linarith [le_max_right R |x|]
  have hR' : R ≤ (if lower then -t else t) := by
    cases lower <;> dsimp at ht ⊢
    all_goals linarith [le_max_left R |x|]
  apply hbound τ hτ _
  · simpa using hs
  · simpa using hR'
private lemma exists_norm_fiveTermWord_ratio_upper (bs : List ℤ) {τ₀ : ℝ}
    (hτ₀ : FaddeevWordPeriodsPos bs τ₀) (p m : ℤ) (y x : ℝ) :
    ∃ ε T : ℝ, 0 < ε ∧ 0 < T ∧
      ∀ τ : ℂ, ‖τ - (τ₀ : ℂ)‖ ≤ ε → ∀ t : ℝ, T ≤ t →
        ‖faddeevWord bs (m + 1) 0 ((x : ℂ) + t * I) τ /
          faddeevWord bs (m + p) 0 (((x : ℂ) + t * I) + y) τ‖ ≤ 3 := by
  simpa using exists_norm_fiveTermWord_ratio_vertical bs false (by simp) hτ₀ p m y x
private lemma exists_norm_fiveTermWord_ratio_lower (bs : List ℤ) (hbs : bs ≠ [])
    {τ₀ : ℝ} (hτ₀ : FaddeevWordPeriodsPos bs τ₀) (p m : ℤ) (y x : ℝ) :
    ∃ ε T : ℝ, 0 < ε ∧ 0 < T ∧
      ∀ τ : ℂ, ‖τ - (τ₀ : ℂ)‖ ≤ ε → ∀ t : ℝ, t ≤ -T →
        ‖(faddeevWord bs (m + 1) 0 ((x : ℂ) + t * I) τ /
            fiveTermWordReflectionFactor bs (m + 1) ((x : ℂ) + t * I) τ) /
          (faddeevWord bs (m + p) 0 (((x : ℂ) + t * I) + y) τ /
            fiveTermWordReflectionFactor bs (m + p) (((x : ℂ) + t * I) + y) τ)‖ ≤ 3 := by
  simpa using exists_norm_fiveTermWord_ratio_vertical bs true (by simpa) hτ₀ p m y x
lemma fiveTermWordKernel_eq_lower_normalized (bs : List ℤ) (ℓ p m : ℤ)
    (w y τ z : ℂ) :
    fiveTermWordKernel bs ℓ p w y τ m z =
      (faddeevWord bs (m + 1) 0 z τ /
          fiveTermWordReflectionFactor bs (m + 1) z τ) /
        (faddeevWord bs (m + p) 0 (z + y) τ /
          fiveTermWordReflectionFactor bs (m + p) (z + y) τ) *
        (fiveTermWordReflectionFactor bs (m + 1) z τ /
          fiveTermWordReflectionFactor bs (m + p) (z + y) τ *
          Complex.exp (fiveTermWordPhase bs ℓ w m z τ)) := by
  let N := faddeevWord bs (m + 1) 0 z τ
  let D := faddeevWord bs (m + p) 0 (z + y) τ
  let A := fiveTermWordReflectionFactor bs (m + 1) z τ
  let B := fiveTermWordReflectionFactor bs (m + p) (z + y) τ
  let P := Complex.exp (fiveTermWordPhase bs ℓ w m z τ)
  change N / D * P = (N / A) / (D / B) * ((A / B) * P)
  rw [div_div_div_comm, ← mul_assoc,
    div_mul_cancel₀ _ (div_ne_zero
      (fiveTermWordReflectionFactor_ne_zero bs (m + 1) z τ)
      (fiveTermWordReflectionFactor_ne_zero bs (m + p) (z + y) τ))]
lemma norm_fiveTermWord_reflection_phase (bs : List ℤ) (ℓ p m : ℤ)
    (w y τ z : ℂ) :
    ‖fiveTermWordReflectionFactor bs (m + 1) z τ /
        fiveTermWordReflectionFactor bs (m + p) (z + y) τ *
        Complex.exp (fiveTermWordPhase bs ℓ w m z τ)‖ =
      ‖Complex.exp (fiveTermWordReflectedPhase bs ℓ p m w y z τ)‖ := by
  let E₁ := 2 * Real.pi * I *
    faddeevReflectionExponent (letterWord bs) (-(m + 1)) 0 (-z) τ
  let E₂ := 2 * Real.pi * I *
    faddeevReflectionExponent (letterWord bs) (-(m + p)) 0 (-(z + y)) τ
  let K := Complex.exp (-(Real.pi : ℂ) * I *
    (((bs.sum : ℤ) : ℂ) - 3 * bs.length) / 6)
  have hK : K ≠ 0 := Complex.exp_ne_zero _
  have hE₂ : Complex.exp E₂ ≠ 0 := Complex.exp_ne_zero _
  have hS₂ : (-1 : ℂ) ^ (m + p) ≠ 0 := zpow_ne_zero _ (by norm_num)
  have hfact :
      fiveTermWordReflectionFactor bs (m + 1) z τ /
          fiveTermWordReflectionFactor bs (m + p) (z + y) τ =
        (((-1 : ℂ) ^ (m + 1)) / ((-1 : ℂ) ^ (m + p))) *
          (Complex.exp E₁ / Complex.exp E₂) := by
    change (((-1 : ℂ) ^ (m + 1)) * Complex.exp E₁ * K) /
        (((-1 : ℂ) ^ (m + p)) * Complex.exp E₂ * K) = _
    field_simp [hK, hE₂, hS₂]
  rw [hfact, fiveTermWordReflectedPhase,
    show 2 * Real.pi * I *
      (faddeevReflectionExponent (letterWord bs) (-(m + 1)) 0 (-z) τ -
        faddeevReflectionExponent (letterWord bs) (-(m + p)) 0 (-(z + y)) τ) +
        fiveTermWordPhase bs ℓ w m z τ =
        E₁ - E₂ + fiveTermWordPhase bs ℓ w m z τ by dsimp [E₁, E₂]; ring,
    Complex.exp_add, Complex.exp_sub]
  simp [mul_assoc]
theorem exists_norm_fiveTermWordKernel_upper (bs : List ℤ) {τ₀ : ℝ}
    (hτ₀ : FaddeevWordPeriodsPos bs τ₀) (ℓ p m : ℤ) (w y x : ℝ)
    (hRate : 0 < fiveTermUpperRate (letterWord bs) ℓ w τ₀) :
    ∃ ε C κ T : ℝ, 0 < ε ∧ 0 < C ∧ 0 < κ ∧ 0 < T ∧
      ∀ τ : ℂ, ‖τ - (τ₀ : ℂ)‖ ≤ ε → ∀ t : ℝ, T ≤ t →
        ‖fiveTermWordKernel bs ℓ p w y τ m ((x : ℂ) + t * I)‖ ≤ C * Real.exp (-κ * t) := by
  obtain ⟨ε₁, T, hε₁, hT, hratio⟩ :=
    exists_norm_fiveTermWord_ratio_upper bs hτ₀ p m y x
  obtain ⟨ε₂, C, κ, hε₂, hC, hκ, hphase⟩ :=
    exists_norm_exp_fiveTermWordPhase_le bs hτ₀ ℓ m w x hRate
  let ε := min ε₁ ε₂
  refine ⟨ε, 3 * C, κ, T, lt_min hε₁ hε₂, mul_pos (by norm_num) hC, hκ, hT,
    fun τ hτ t ht => ?_⟩
  have hratio' := hratio τ (hτ.trans (by simp [ε])) t ht
  have hphase' := hphase τ (hτ.trans (by simp [ε])) t (hT.le.trans ht)
  change ‖faddeevWord bs (m + 1) 0 ((x : ℂ) + t * I) τ /
      faddeevWord bs (m + p) 0 (((x : ℂ) + t * I) + y) τ *
        Complex.exp (fiveTermWordPhase bs ℓ w m ((x : ℂ) + t * I) τ)‖ ≤ _
  rw [norm_mul]
  calc
    _ ≤ 3 * (C * Real.exp (-κ * t)) :=
      mul_le_mul hratio' hphase' (norm_nonneg _) (by norm_num)
    _ = (3 * C) * Real.exp (-κ * t) := by ring
theorem exists_norm_fiveTermWordKernel_lower (bs : List ℤ) (hbs : bs ≠ []) {τ₀ : ℝ}
    (hτ₀ : FaddeevWordPeriodsPos bs τ₀) (ℓ p m : ℤ) (w y x : ℝ)
    (hRate : fiveTermLowerRate (letterWord bs) ℓ p w y τ₀ < 0) :
    ∃ ε C κ T : ℝ, 0 < ε ∧ 0 < C ∧ 0 < κ ∧ 0 < T ∧
      ∀ τ : ℂ, ‖τ - (τ₀ : ℂ)‖ ≤ ε → ∀ t : ℝ, t ≤ -T →
        ‖fiveTermWordKernel bs ℓ p w y τ m ((x : ℂ) + t * I)‖ ≤ C * Real.exp (κ * t) := by
  obtain ⟨ε₁, T, hε₁, hT, hratio⟩ :=
    exists_norm_fiveTermWord_ratio_lower bs hbs hτ₀ p m y x
  obtain ⟨ε₂, C, κ, hε₂, hC, hκ, hphase⟩ :=
    exists_norm_exp_fiveTermWordReflectedPhase_le bs hτ₀ ℓ p m w y x hRate
  let ε := min ε₁ ε₂
  refine ⟨ε, 3 * C, κ, T, lt_min hε₁ hε₂, mul_pos (by norm_num) hC, hκ, hT,
    fun τ hτ t ht => ?_⟩
  have hratio' := hratio τ (hτ.trans (by simp [ε])) t ht
  have hphase' := hphase τ (hτ.trans (by simp [ε])) t
    (ht.trans (neg_nonpos.mpr hT.le))
  rw [fiveTermWordKernel_eq_lower_normalized, norm_mul,
    norm_fiveTermWord_reflection_phase]
  calc
    _ ≤ 3 * (C * Real.exp (κ * t)) :=
      mul_le_mul hratio' hphase' (norm_nonneg _) (by norm_num)
    _ = (3 * C) * Real.exp (κ * t) := by ring
private lemma continuous_fiveTermWordKernel_vertical (bs : List ℤ) {τ₀ : ℝ}
    (hτ₀ : FaddeevWordPeriodsPos bs τ₀) (ℓ p m : ℤ) (w y x : ℝ)
    (hx : IsRegularPeriodLatticeCrossing τ₀ y x) :
    Continuous (fun t : ℝ => fiveTermWordKernel bs ℓ p w y τ₀ m ((x : ℂ) + t * I)) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  have h := continuousAt_fiveTermWordKernel_vertical bs hτ₀ ℓ p m w y x t hx
  have harg : ContinuousAt (fun s : ℝ => (s, (τ₀ : ℂ))) t := by fun_prop
  simpa only [Function.comp_def] using h.comp_of_eq harg rfl
theorem integrable_fiveTermWordKernel (bs : List ℤ) (hbs : bs ≠ []) {τ₀ : ℝ}
    (hτ₀ : FaddeevWordPeriodsPos bs τ₀) (ℓ p m : ℤ) (w y x : ℝ)
    (hx : IsRegularPeriodLatticeCrossing τ₀ y x)
    (hupper : 0 < fiveTermUpperRate (letterWord bs) ℓ w τ₀)
    (hlower : fiveTermLowerRate (letterWord bs) ℓ p w y τ₀ < 0) :
    Integrable (fun t : ℝ => fiveTermWordKernel bs ℓ p w y τ₀ m ((x : ℂ) + t * I)) := by
  let f : ℝ → ℂ := fun t => fiveTermWordKernel bs ℓ p w y τ₀ m ((x : ℂ) + t * I)
  have hf : Continuous f := continuous_fiveTermWordKernel_vertical bs hτ₀ ℓ p m w y x hx
  obtain ⟨ε₁, C₁, κ₁, T₁, hε₁, _, hκ₁, _, hbound₁⟩ :=
    exists_norm_fiveTermWordKernel_upper bs hτ₀ ℓ p m w y x hupper
  obtain ⟨ε₂, C₂, κ₂, T₂, hε₂, _, hκ₂, _, hbound₂⟩ :=
    exists_norm_fiveTermWordKernel_lower bs hbs hτ₀ ℓ p m w y x hlower
  have hupperT : IntegrableOn f (Ioi T₁) := by
    apply Integrable.mono' ((integrableOn_exp_mul_Ioi
      (by linarith : -κ₁ < 0) T₁).const_mul C₁) hf.aestronglyMeasurable
    exact (ae_restrict_mem measurableSet_Ioi).mono (fun t ht =>
      hbound₁ τ₀ (by simp [hε₁.le]) t ht.le)
  have hlowerT : IntegrableOn f (Iio (-T₂)) := by
    have hi : IntegrableOn (fun t : ℝ => C₂ * Real.exp (κ₂ * t))
        (Iic (-T₂)) := (integrableOn_exp_mul_Iic hκ₂ (-T₂)).const_mul C₂
    apply Integrable.mono' (hi.mono_set Iio_subset_Iic_self) hf.aestronglyMeasurable
    exact (ae_restrict_mem measurableSet_Iio).mono (fun t ht =>
      hbound₂ τ₀ (by simp [hε₂.le]) t ht.le)
  let a := min (-T₂) T₁
  let b := max (-T₂) T₁
  have ha : IntegrableOn f (Iio a) :=
    hlowerT.mono_set (Iio_subset_Iio (min_le_left _ _))
  have hb : IntegrableOn f (Ioi b) :=
    hupperT.mono_set (Ioi_subset_Ioi (le_max_right _ _))
  have hm : IntegrableOn f (Icc a b) := hf.continuousOn.integrableOn_Icc
  have hab : a ≤ b := (min_le_left _ _).trans (le_max_left _ _)
  change Integrable f
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := b),
    ← Set.Iio_union_Icc_eq_Iic hab]
  exact (ha.union hm).union hb
end SIC
end
end

section
noncomputable section
open Complex Filter MeasureTheory Set
open scoped Topology MatrixGroups
namespace SIC
private lemma norm_fiveTermPoleFactor_slow_term (γ : SL(2, ℤ)) (τ : ℝ) (z : ℂ) :
    ‖Complex.exp (2 * Real.pi * I * (z / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ)))‖ =
      Real.exp (-2 * Real.pi * z.im / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ) := by
  rw [norm_exp_two_pi_I_mul]
  have him : (z / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ)).im =
      z.im / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ := by
    simpa [fltDenominator] using
      (Complex.div_ofReal_im z ((γ 1 0 : ℝ) * τ + (γ 1 1 : ℝ)))
  rw [him]
  congr 1
  ring_nf
private lemma norm_fiveTermPoleFactor_fast_term (m : ℤ) (τ : ℝ) (z : ℂ) :
    ‖Complex.exp (2 * Real.pi * I * (z + m * (τ : ℂ)))‖ =
      Real.exp (-2 * Real.pi * z.im) := by
  rw [norm_exp_two_pi_I_mul]
  simp [Complex.add_im, Complex.mul_im]
private lemma exists_norm_div_fiveTermPoleFactor_upper {γ : SL(2, ℤ)} {τ : ℝ}
    (h : IsAttractiveFixedPoint γ τ) (m : ℤ) :
    ∃ T : ℝ, ∀ z : ℂ, T ≤ z.im →
      ‖(1 - Complex.exp (2 * Real.pi * I * (z + m * (τ : ℂ)))) /
          fiveTermPoleFactor γ τ m z‖ ≤
        4 * Real.exp (2 * Real.pi * z.im / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ) := by
  let r := fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ
  let T := max 0 (Real.log 2 / (2 * Real.pi * (r - 1) / r))
  have hr : 1 < r := h.one_lt_fltDenominator
  refine ⟨T, fun z hz => ?_⟩
  let a := Complex.exp (2 * Real.pi * I * (z / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ)))
  let b := Complex.exp (2 * Real.pi * I * (z + m * (τ : ℂ)))
  have ha : ‖a‖ = Real.exp (-2 * Real.pi * z.im / r) := by
    simpa only [a, r] using norm_fiveTermPoleFactor_slow_term γ τ z
  have hb : ‖b‖ = Real.exp (-2 * Real.pi * z.im) := by
    simpa only [b] using norm_fiveTermPoleFactor_fast_term m τ z
  have hba : ‖b‖ ≤ ‖a‖ / 2 := by
    rw [ha, hb]
    exact exp_neg_two_pi_le_half_exp_div r z.im hr ((le_max_right _ _).trans hz)
  have hb1 : ‖b‖ ≤ 1 := by
    rw [hb, Real.exp_le_one_iff]
    have ht : 0 ≤ z.im := (le_max_left _ _).trans hz
    nlinarith [Real.pi_pos]
  have hquot := norm_one_sub_div_le_four_div_of_first_dominates a b
    (by rw [ha]; positivity) hb1 hba
  rw [ha] at hquot
  have hright : 4 / Real.exp (-2 * Real.pi * z.im / r) =
      4 * Real.exp (2 * Real.pi * z.im / r) := by
    rw [div_eq_mul_inv, ← Real.exp_neg]
    congr 1
    ring_nf
  rw [hright] at hquot
  simpa only [fiveTermPoleFactor, a, b, r] using hquot
private lemma exists_norm_div_fiveTermPoleFactor_lower {γ : SL(2, ℤ)} {τ : ℝ}
    (h : IsAttractiveFixedPoint γ τ) (m : ℤ) :
    ∃ T : ℝ, ∀ z : ℂ, z.im ≤ -T →
      ‖(1 - Complex.exp (2 * Real.pi * I * (z + m * (τ : ℂ)))) /
          fiveTermPoleFactor γ τ m z‖ ≤ 4 := by
  let r := fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ
  let T := max 0 (Real.log 2 / (2 * Real.pi * (r - 1) / r))
  have hr : 1 < r := h.one_lt_fltDenominator
  refine ⟨T, fun z hz => ?_⟩
  let a := Complex.exp (2 * Real.pi * I * (z / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ)))
  let b := Complex.exp (2 * Real.pi * I * (z + m * (τ : ℂ)))
  have ha : ‖a‖ = Real.exp (-2 * Real.pi * z.im / r) := by
    simpa only [a, r] using norm_fiveTermPoleFactor_slow_term γ τ z
  have hb : ‖b‖ = Real.exp (-2 * Real.pi * z.im) := by
    simpa only [b] using norm_fiveTermPoleFactor_fast_term m τ z
  have hab : ‖a‖ ≤ ‖b‖ / 2 := by
    rw [ha, hb]
    have hT : Real.log 2 / (2 * Real.pi * (r - 1) / r) ≤ T := le_max_right _ _
    exact exp_div_le_half_exp_neg_two_pi r z.im hr (by linarith)
  have hb1 : 1 ≤ ‖b‖ := by
    rw [hb, Real.one_le_exp_iff]
    have hT : 0 ≤ T := le_max_left _ _
    have ht : z.im ≤ 0 := by linarith
    nlinarith [Real.pi_pos]
  simpa only [fiveTermPoleFactor, a, b] using
    norm_one_sub_div_le_four_of_second_dominates a b hb1 hab
private lemma norm_exp_fiveTermWordPhase_real (bs : List ℤ) (ℓ m : ℤ)
    (w τ : ℝ) (z : ℂ) :
    ‖Complex.exp (fiveTermWordPhase bs ℓ w m z τ)‖ =
      ‖Complex.exp (fiveTermWordPhase bs ℓ w m 0 τ)‖ *
        Real.exp (-2 * Real.pi * fiveTermUpperRate (letterWord bs) ℓ w τ * z.im) := by
  rw [fiveTermWordPhase_eq_affine, fiveTermWordPhaseCoeff_atReal,
    Complex.exp_add, norm_mul, Complex.norm_exp]
  have hre : (2 * (Real.pi : ℂ) * I *
      (fiveTermUpperRate (letterWord bs) ℓ w τ : ℂ) * z).re =
      -2 * Real.pi * fiveTermUpperRate (letterWord bs) ℓ w τ * z.im := by
    simp [Complex.mul_re]
  rw [hre]
  ring_nf
private lemma norm_exp_fiveTermWordReflectedPhase_real (bs : List ℤ) (ℓ p m : ℤ)
    (w y τ : ℝ) (z : ℂ) :
    ‖Complex.exp (fiveTermWordReflectedPhase bs ℓ p m w y z τ)‖ =
      ‖Complex.exp (fiveTermWordReflectedPhase bs ℓ p m w y 0 τ)‖ *
        Real.exp ((-2 * Real.pi * fiveTermLowerRate (letterWord bs) ℓ p w y τ) * z.im) := by
  rw [fiveTermWordReflectedPhase_eq_affine,
    fiveTermWordReflectedPhaseCoeff_atReal, Complex.exp_add, norm_mul, Complex.norm_exp]
  have hre : (2 * (Real.pi : ℂ) * I *
      (fiveTermLowerRate (letterWord bs) ℓ p w y τ : ℂ) * z).re =
      (-2 * Real.pi * fiveTermLowerRate (letterWord bs) ℓ p w y τ) * z.im := by
    simp [Complex.mul_re]
  rw [hre]
  ring_nf
theorem exists_norm_fiveTermWordResidueKernel_upper {bs : List ℤ} {τ : ℝ}
    (h : IsLetterWordFixedPoint bs τ) (ℓ p m : ℤ) (w y K : ℝ)
    (hRate : (fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ)⁻¹ <
      fiveTermUpperRate (letterWord bs) ℓ w τ) :
    ∃ C κ R : ℝ, 0 < κ ∧ ∀ z : ℂ, |z.re| ≤ K * z.im → R ≤ z.im →
      ‖fiveTermWordResidueKernel bs ℓ p w y τ m z‖ ≤ C * Real.exp (-κ * z.im) := by
  obtain ⟨ε₁, R₁, hε₁, hR₁, hratio⟩ :=
    exists_norm_fiveTermWord_ratio_upper_sector bs h.periodsPos p m y K
  obtain ⟨R₂, hpole⟩ :=
    exists_norm_div_fiveTermPoleFactor_upper h.fixedPoint m
  let r := fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ
  let A := ‖Complex.exp (fiveTermWordPhase bs ℓ w m 0 τ)‖
  let κ := 2 * Real.pi * (fiveTermUpperRate (letterWord bs) ℓ w τ - r⁻¹)
  have hκ : 0 < κ := mul_pos (by positivity) (sub_pos.mpr hRate)
  refine ⟨12 * A, κ, max R₁ R₂, hκ, fun z hz ht => ?_⟩
  have hratio' := hratio τ (by simpa using hε₁.le) z hz ((le_max_left _ _).trans ht)
  have hpole' := hpole z ((le_max_right _ _).trans ht)
  have hphase := norm_exp_fiveTermWordPhase_real bs ℓ m w τ z
  have hk : ‖fiveTermWordKernel bs ℓ p w y τ m z‖ ≤
      3 * (A * Real.exp ((-2 * Real.pi * fiveTermUpperRate (letterWord bs) ℓ w τ) * z.im)) := by
    change ‖faddeevWord bs (m + 1) 0 z τ /
      faddeevWord bs (m + p) 0 (z + y) τ *
        Complex.exp (fiveTermWordPhase bs ℓ w m z τ)‖ ≤ _
    rw [norm_mul, hphase]
    exact mul_le_mul_of_nonneg_right hratio' (by positivity)
  rw [fiveTermWordResidueKernel, mul_div_assoc, norm_mul]
  calc
    _ ≤ (3 * (A * Real.exp ((-2 * Real.pi * fiveTermUpperRate (letterWord bs) ℓ w τ) * z.im))) *
        (4 * Real.exp (2 * Real.pi * z.im / r)) :=
      mul_le_mul hk hpole' (norm_nonneg _) (by positivity)
    _ = 12 * A * (Real.exp (-2 * Real.pi * fiveTermUpperRate
          (letterWord bs) ℓ w τ * z.im) * Real.exp (2 * Real.pi * z.im / r)) := by ring_nf
    _ = 12 * A * Real.exp (-κ * z.im) := by
      rw [← Real.exp_add]
      congr 1
      dsimp [κ]
      rw [inv_eq_one_div]
      ring_nf
theorem exists_norm_fiveTermWordResidueKernel_lower {bs : List ℤ} {τ : ℝ}
    (h : IsLetterWordFixedPoint bs τ) (ℓ p m : ℤ) (w y K : ℝ)
    (hRate : fiveTermLowerRate (letterWord bs) ℓ p w y τ < 0) :
    ∃ C κ R : ℝ, 0 < κ ∧ ∀ z : ℂ, |z.re| ≤ K * -z.im → R ≤ -z.im →
      ‖fiveTermWordResidueKernel bs ℓ p w y τ m z‖ ≤ C * Real.exp (-κ * -z.im) := by
  obtain ⟨ε₁, R₁, hε₁, hR₁, hratio⟩ :=
    exists_norm_fiveTermWord_ratio_lower_sector bs h.ne_nil h.periodsPos p m y K
  obtain ⟨R₂, hpole⟩ :=
    exists_norm_div_fiveTermPoleFactor_lower h.fixedPoint m
  let A := ‖Complex.exp (fiveTermWordReflectedPhase bs ℓ p m w y 0 τ)‖
  let κ := -2 * Real.pi * fiveTermLowerRate (letterWord bs) ℓ p w y τ
  have hκ : 0 < κ := by
    dsimp [κ]
    nlinarith [mul_pos Real.pi_pos (neg_pos.mpr hRate)]
  refine ⟨12 * A, κ, max R₁ R₂, hκ, fun z hz ht => ?_⟩
  have hratio' := hratio τ (by simpa using hε₁.le) z hz ((le_max_left _ _).trans ht)
  have hpole' := hpole z (by linarith [le_max_right R₁ R₂])
  have hk : ‖fiveTermWordKernel bs ℓ p w y τ m z‖ ≤
      3 * (A * Real.exp (κ * z.im)) := by
    rw [fiveTermWordKernel_eq_lower_normalized, norm_mul,
      norm_fiveTermWord_reflection_phase,
      norm_exp_fiveTermWordReflectedPhase_real]
    exact mul_le_mul_of_nonneg_right hratio' (by positivity)
  rw [fiveTermWordResidueKernel, mul_div_assoc, norm_mul]
  calc
    _ ≤ (3 * (A * Real.exp (κ * z.im))) * 4 :=
      mul_le_mul hk hpole' (norm_nonneg _) (by positivity)
    _ = 12 * A * Real.exp (-κ * -z.im) := by ring_nf
structure IsFiveTermResidueCrossing (γ : SL(2, ℤ)) (τ : ℝ) (m : ℤ) (y x : ℝ) : Prop where
  lattice : IsRegularPeriodLatticeCrossing τ y x
  pole : ∀ k : ℤ, x ≠ fiveTermLatticeArgument γ τ m k
private lemma fiveTermPoleFactor_vertical_ne_zero {bs : List ℤ} {τ : ℝ}
    (h : IsLetterWordFixedPoint bs τ) (m : ℤ) (y x t : ℝ)
    (hx : IsFiveTermResidueCrossing (letterWord bs) τ m y x) :
    fiveTermPoleFactor (letterWord bs) τ m ((x : ℂ) + t * I) ≠ 0 := by
  intro hzero
  obtain ⟨k, hk⟩ := (fiveTermPoleFactor_eq_zero_iff h.fixedPoint m _).mp hzero
  have him : t = 0 := by
    have h' := congrArg Complex.im hk
    simpa using h'
  have hreal : x = fiveTermLatticeArgument (letterWord bs) τ m k := by
    have h' := congrArg Complex.re hk
    simpa [him] using h'
  exact hx.pole k hreal
private theorem continuous_fiveTermWordResidueKernel_vertical {bs : List ℤ} {τ : ℝ}
    (h : IsLetterWordFixedPoint bs τ) (ℓ p m : ℤ) (w y x : ℝ)
    (hx : IsFiveTermResidueCrossing (letterWord bs) τ m y x) :
    Continuous (fun t : ℝ => fiveTermWordResidueKernel bs ℓ p w y τ m ((x : ℂ) + t * I)) := by
  have hk : Continuous (fun t : ℝ =>
      fiveTermWordKernel bs ℓ p w y τ m ((x : ℂ) + t * I)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    have hcont := continuousAt_fiveTermWordKernel_vertical bs h.periodsPos
      ℓ p m w y x t hx.lattice
    have harg : ContinuousAt (fun s : ℝ => (s, (τ : ℂ))) t := by fun_prop
    simpa only [Function.comp_def] using hcont.comp_of_eq harg rfl
  have hnum : Continuous (fun t : ℝ =>
      (1 : ℂ) - Complex.exp (2 * Real.pi * I *
        (((x : ℂ) + t * I) + m * (τ : ℂ)))) := by fun_prop
  have hden : Continuous (fun t : ℝ =>
      fiveTermPoleFactor (letterWord bs) τ m ((x : ℂ) + t * I)) := by
    unfold fiveTermPoleFactor
    fun_prop
  have hdiv := hnum.div hden (fun t =>
    fiveTermPoleFactor_vertical_ne_zero h m y x t hx)
  have hres : Continuous (fun t : ℝ =>
      fiveTermWordKernel bs ℓ p w y τ m ((x : ℂ) + t * I) *
        ((1 - Complex.exp (2 * Real.pi * I *
          (((x : ℂ) + t * I) + m * (τ : ℂ)))) /
          fiveTermPoleFactor (letterWord bs) τ m ((x : ℂ) + t * I))) := by
    convert hk.mul hdiv using 1
  simpa only [fiveTermWordResidueKernel, mul_div_assoc] using hres
private lemma integrableOn_fiveTermWordResidueKernel_upper {bs : List ℤ} {τ : ℝ}
    (h : IsLetterWordFixedPoint bs τ) (ℓ p m : ℤ) (w y x : ℝ)
    (hx : IsFiveTermResidueCrossing (letterWord bs) τ m y x)
    (hupper : (fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ)⁻¹ <
      fiveTermUpperRate (letterWord bs) ℓ w τ) :
    ∃ T : ℝ, IntegrableOn
      (fun t : ℝ => fiveTermWordResidueKernel bs ℓ p w y τ m ((x : ℂ) + t * I))
      (Ioi T) := by
  obtain ⟨C, κ, R, hκ, hbound⟩ :=
    exists_norm_fiveTermWordResidueKernel_upper h ℓ p m w y 1 hupper
  let T := max R |x|
  have hf := continuous_fiveTermWordResidueKernel_vertical h ℓ p m w y x hx
  refine ⟨T, ?_⟩
  apply Integrable.mono' ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hκ) T).const_mul C)
    hf.aestronglyMeasurable
  apply (ae_restrict_mem measurableSet_Ioi).mono
  intro t ht
  have hsector : |(((x : ℂ) + t * I).re)| ≤
      (1 : ℝ) * (((x : ℂ) + t * I).im) := by
    simpa using (le_max_right R |x|).trans ht.le
  have hR : R ≤ (((x : ℂ) + t * I).im) := by
    simpa using (le_max_left R |x|).trans ht.le
  simpa using hbound _ hsector hR
private lemma integrableOn_fiveTermWordResidueKernel_lower {bs : List ℤ} {τ : ℝ}
    (h : IsLetterWordFixedPoint bs τ) (ℓ p m : ℤ) (w y x : ℝ)
    (hx : IsFiveTermResidueCrossing (letterWord bs) τ m y x)
    (hlower : fiveTermLowerRate (letterWord bs) ℓ p w y τ < 0) :
    ∃ T : ℝ, IntegrableOn
      (fun t : ℝ => fiveTermWordResidueKernel bs ℓ p w y τ m ((x : ℂ) + t * I))
      (Iio (-T)) := by
  obtain ⟨C, κ, R, hκ, hbound⟩ :=
    exists_norm_fiveTermWordResidueKernel_lower h ℓ p m w y 1 hlower
  let T := max R |x|
  have hf := continuous_fiveTermWordResidueKernel_vertical h ℓ p m w y x hx
  refine ⟨T, ?_⟩
  have hi : IntegrableOn (fun t : ℝ => C * Real.exp (κ * t)) (Iic (-T)) :=
    (integrableOn_exp_mul_Iic hκ (-T)).const_mul C
  apply Integrable.mono' (hi.mono_set Iio_subset_Iic_self) hf.aestronglyMeasurable
  apply (ae_restrict_mem measurableSet_Iio).mono
  intro t ht
  have hheight : T ≤ -t := by
    change t < -T at ht
    linarith
  have hsector : |(((x : ℂ) + t * I).re)| ≤
      (1 : ℝ) * -(((x : ℂ) + t * I).im) := by
    simpa using (le_max_right R |x|).trans hheight
  have hR : R ≤ -(((x : ℂ) + t * I).im) := by
    simpa using (le_max_left R |x|).trans hheight
  simpa using hbound _ hsector hR
private theorem integrable_fiveTermWordResidueKernel {bs : List ℤ} {τ : ℝ}
    (h : IsLetterWordFixedPoint bs τ) (ℓ p m : ℤ) (w y x : ℝ)
    (hx : IsFiveTermResidueCrossing (letterWord bs) τ m y x)
    (hupper : (fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ)⁻¹ <
      fiveTermUpperRate (letterWord bs) ℓ w τ)
    (hlower : fiveTermLowerRate (letterWord bs) ℓ p w y τ < 0) :
    Integrable (fun t : ℝ => fiveTermWordResidueKernel bs ℓ p w y τ m ((x : ℂ) + t * I)) := by
  let f : ℝ → ℂ := fun t =>
    fiveTermWordResidueKernel bs ℓ p w y τ m ((x : ℂ) + t * I)
  obtain ⟨T₁, hupperT⟩ :=
    integrableOn_fiveTermWordResidueKernel_upper h ℓ p m w y x hx hupper
  obtain ⟨T₂, hlowerT⟩ :=
    integrableOn_fiveTermWordResidueKernel_lower h ℓ p m w y x hx hlower
  let a := min (-T₂) T₁
  let b := max (-T₂) T₁
  have ha : IntegrableOn f (Iio a) :=
    hlowerT.mono_set (Iio_subset_Iio (min_le_left _ _))
  have hb : IntegrableOn f (Ioi b) :=
    hupperT.mono_set (Ioi_subset_Ioi (le_max_right _ _))
  have hm : IntegrableOn f (Icc a b) :=
    (continuous_fiveTermWordResidueKernel_vertical h ℓ p m w y x hx).continuousOn
      |>.integrableOn_Icc
  have hab : a ≤ b := (min_le_left _ _).trans (le_max_left _ _)
  change Integrable f
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := b),
    ← Set.Iio_union_Icc_eq_Iic hab]
  exact (ha.union hm).union hb
theorem integrable_fiveTermWordResidueSum {bs : List ℤ} {τ : ℝ}
    (h : IsLetterWordFixedPoint bs τ) (ℓ p : ℤ) (w y x : ℝ)
    (hx : ∀ m : FiveTermIndex (letterWord bs),
      IsFiveTermResidueCrossing (letterWord bs) τ ((m : ℕ) : ℤ) y
        (x - ((m : ℕ) : ℝ) * fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ /
          (letterWord bs 1 0 : ℝ)))
    (hupper : (fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ)⁻¹ <
      fiveTermUpperRate (letterWord bs) ℓ w τ)
    (hlower : fiveTermLowerRate (letterWord bs) ℓ p w y τ < 0) :
    Integrable (fun t : ℝ => fiveTermWordResidueSum bs ℓ p w y τ ((x : ℂ) + t * I)) := by
  let f : FiveTermIndex (letterWord bs) → ℝ → ℂ := fun m t =>
    fiveTermWordResidueKernel bs ℓ p w y τ ((m : ℕ) : ℤ)
      (((x : ℂ) + t * I) -
        ((m : ℕ) : ℂ) * fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) /
          ((letterWord bs 1 0 : ℤ) : ℂ))
  have hterm : ∀ m : FiveTermIndex (letterWord bs), Integrable (f m) := by
    intro m
    have h := integrable_fiveTermWordResidueKernel h ℓ p ((m : ℕ) : ℤ)
      w y (x - ((m : ℕ) : ℝ) * fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ /
        (letterWord bs 1 0 : ℝ)) (hx m) hupper hlower
    convert h using 1
    funext t
    dsimp [f]
    simp only [← ofReal_fltDenominator]
    congr 1
    push_cast
    ring_nf
  simpa only [fiveTermWordResidueSum, f] using
    (integrable_finsetSum Finset.univ (fun m _ => hterm m))
end SIC
end
end
