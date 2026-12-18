import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Algebra.Module.Cardinality
import Conjectures.QuantumProblems.SicAllDimensions.P003
import Conjectures.QuantumProblems.SicAllDimensions.P009
import Conjectures.QuantumProblems.SicAllDimensions.P010
import Conjectures.QuantumProblems.SicAllDimensions.P015

/- Upstream marozols SIC-existence commit 91e3a438beb8dd4f580fd56195479981f0db49bd Apache-2.0 -/

section
noncomputable section
open ModularGroup MatrixGroups
open scoped MatrixGroups
namespace SIC
theorem sfModularCocycleReal_mul_neg {r : Fin 2 → ℚ} {M : SL(2, ℤ)} {τ : ℝ}
    (hτ : Irrational τ) (hM : M ∈ gammaSubgroup r)
    (h0 : 0 ≤ M 1 0) (hjac : 0 < fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
    (hlat : SigmaSLatticeFree τ (fracSymplecticFormRat r τ)) :
    sfModularCocycleReal r M hM h0 τ *
          sfModularCocycleReal (-r) M (neg_mem_gammaSubgroup hM) h0 τ *
        ((1 - Complex.exp (-(2 * Real.pi * Complex.I *
            ((fracSymplecticFormRat r τ : ℝ) : ℂ)))) *
          ((-1 : ℂ) ^ nQPInt r (M : (Matrix (Fin 2) (Fin 2) ℤ)) *
            Complex.exp (2 * Real.pi * Complex.I *
              ((nQPInt r (M : (Matrix (Fin 2) (Fin 2) ℤ)) : ℂ) *
                  ((fracSymplecticFormRat r τ /
                    fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ : ℝ) : ℂ) +
                (nQPInt r (M : (Matrix (Fin 2) (Fin 2) ℤ)) : ℂ) *
                  ((nQPInt r (M : (Matrix (Fin 2) (Fin 2) ℤ)) : ℂ) + 1) / 2 *
                  ((flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ : ℝ) : ℂ))) *
            (1 - Complex.exp (2 * Real.pi * Complex.I *
              ((fracSymplecticFormRat r τ /
                fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ : ℝ) : ℂ))))) =
      (1 - Complex.exp (-(2 * Real.pi * Complex.I *
          ((fracSymplecticFormRat r τ /
            fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ : ℝ) : ℂ)))) *
        Complex.exp (2 * wordSfExpArg (fracSymplecticFormRat r τ) τ M h0) *
        (1 - Complex.exp (2 * Real.pi * Complex.I *
          (((fracSymplecticFormRat r τ /
              fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ : ℝ) : ℂ) +
            (nQPInt r (M : (Matrix (Fin 2) (Fin 2) ℤ)) : ℂ) *
              ((flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ : ℝ) : ℂ)))) := by
  set z : ℝ := fracSymplecticFormRat r τ with hz
  set J : ℝ := fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ with hJ
  set μ : ℝ := flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ with hμ
  set n : ℤ := nQPInt r (M : (Matrix (Fin 2) (Fin 2) ℤ)) with hn
  set x : ℝ := z / J with hx
  have hJ0 : J ≠ 0 := hjac.ne'
  have hxC : ((x : ℝ) : ℂ) = ((z : ℝ) : ℂ) / ((J : ℝ) : ℂ) := by rw [hx]; push_cast; ring
  have hlatx : SigmaSLatticeFree μ x := hlat.div_fltDenominator hJ0
  have hfac : ∀ j : ℤ,
      (1 : ℂ) - Complex.exp (2 * Real.pi * Complex.I *
        (((x : ℝ) : ℂ) + (j : ℂ) * ((μ : ℝ) : ℂ))) ≠ 0 :=
    fun j => hlatx.one_sub_exp_ne_zero j
  have hfacneg : ∀ j : ℤ,
      (1 : ℂ) - Complex.exp (2 * Real.pi * Complex.I *
        (-((x : ℝ) : ℂ) + (j : ℂ) * ((μ : ℝ) : ℂ))) ≠ 0 := by
    intro j
    have h := hlatx.neg.one_sub_exp_ne_zero j
    rwa [Complex.ofReal_neg] at h
  have hP : qPochhammerFin n ((x : ℝ) : ℂ) ((μ : ℝ) : ℂ) ≠ 0 :=
    qPochhammerFin_ne_zero_of_forall_factor_ne_zero _ _ _ hfac
  have hQ : qPochhammerFin (-n) (-((x : ℝ) : ℂ)) ((μ : ℝ) : ℂ) ≠ 0 :=
    qPochhammerFin_ne_zero_of_forall_factor_ne_zero _ _ _ hfacneg
  have hword := wordSigmaS_mul_neg hτ z hlat M h0 hjac
  have hrefl := qPochhammerFin_mul_neg_reflect n ((x : ℝ) : ℂ) ((μ : ℝ) : ℂ) hfac
  have hr : ¬ IsIntegralIndex r := by
    intro h
    obtain ⟨a, ha⟩ := h 1
    obtain ⟨b, hb⟩ := h 0
    apply hlat a (-b)
    simp [z, fracSymplecticFormRat, ha, hb, sub_eq_add_neg]
  rw [sfModularCocycleReal_eq_of_not_isIntegralIndex hr,
    sfModularCocycleReal_eq_of_not_isIntegralIndex (hr ∘ (isIntegralIndex_neg_iff r).mp),
    fracSymplecticFormRat_neg,
    nQPInt_neg, ← hz, ← hJ, ← hμ, ← hn, ← hxC,
    show ((-z : ℝ) : ℂ) / ((J : ℝ) : ℂ) = -((x : ℝ) : ℂ) from by rw [hxC]; push_cast; ring,
    div_mul_div_comm, div_mul_eq_mul_div, div_eq_iff (mul_ne_zero hP hQ)]
  rw [← hxC] at hword
  calc
    wordSigmaS z τ M h0 * wordSigmaS (-z) τ M h0 *
        ((1 - Complex.exp (-(2 * Real.pi * Complex.I * ((z : ℝ) : ℂ)))) *
          ((-1 : ℂ) ^ n *
            Complex.exp (2 * Real.pi * Complex.I *
              ((n : ℂ) * ((x : ℝ) : ℂ) + (n : ℂ) * ((n : ℂ) + 1) / 2 * ((μ : ℝ) : ℂ))) *
            (1 - Complex.exp (2 * Real.pi * Complex.I * ((x : ℝ) : ℂ)))))
        = (wordSigmaS z τ M h0 * wordSigmaS (-z) τ M h0 *
            (1 - Complex.exp (-(2 * Real.pi * Complex.I * ((z : ℝ) : ℂ))))) *
          ((-1 : ℂ) ^ n *
            Complex.exp (2 * Real.pi * Complex.I *
              ((n : ℂ) * ((x : ℝ) : ℂ) + (n : ℂ) * ((n : ℂ) + 1) / 2 * ((μ : ℝ) : ℂ))) *
            (1 - Complex.exp (2 * Real.pi * Complex.I * ((x : ℝ) : ℂ)))) := by ring
    _ = ((1 - Complex.exp (-(2 * Real.pi * Complex.I * ((x : ℝ) : ℂ)))) *
          Complex.exp (2 * wordSfExpArg z τ M h0)) *
        (qPochhammerFin n ((x : ℝ) : ℂ) ((μ : ℝ) : ℂ) *
          qPochhammerFin (-n) (-((x : ℝ) : ℂ)) ((μ : ℝ) : ℂ) *
          (1 - Complex.exp (2 * Real.pi * Complex.I *
            (((x : ℝ) : ℂ) + (n : ℂ) * ((μ : ℝ) : ℂ))))) := by
        rw [hword, ← hrefl]
    _ = _ := by ring
theorem sfModularCocycleReal_mul_neg_of_flt_eq_self {r : Fin 2 → ℚ} {M : SL(2, ℤ)} {τ : ℝ}
    (hτ : Irrational τ) (hM : M ∈ gammaSubgroup r)
    (h0 : 0 ≤ M 1 0) (hjac : 0 < fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
    (hfix : flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ = τ)
    (hlat : SigmaSLatticeFree τ (fracSymplecticFormRat r τ)) :
    sfModularCocycleReal r M hM h0 τ *
        sfModularCocycleReal (-r) M (neg_mem_gammaSubgroup hM) h0 τ =
      (-1 : ℂ) ^ nQPInt r (M : (Matrix (Fin 2) (Fin 2) ℤ)) *
        (Complex.exp (2 * Real.pi * Complex.I * ((fracSymplecticFormRat r τ : ℝ) : ℂ)) *
          Complex.exp (-(2 * Real.pi * Complex.I *
            ((fracSymplecticFormRat r τ /
              fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ : ℝ) : ℂ))) *
          Complex.exp (-(2 * Real.pi * Complex.I *
            ((nQPInt r (M : (Matrix (Fin 2) (Fin 2) ℤ)) : ℂ) *
                ((fracSymplecticFormRat r τ /
                  fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ : ℝ) : ℂ) +
              (nQPInt r (M : (Matrix (Fin 2) (Fin 2) ℤ)) : ℂ) *
                ((nQPInt r (M : (Matrix (Fin 2) (Fin 2) ℤ)) : ℂ) + 1) / 2 * (τ : ℂ))))) *
        Complex.exp (2 * wordSfExpArg (fracSymplecticFormRat r τ) τ M h0) := by
  set z : ℝ := fracSymplecticFormRat r τ with hz
  set J : ℝ := fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ with hJdef
  set x : ℝ := z / J with hxdef
  set n : ℤ := nQPInt r (M : (Matrix (Fin 2) (Fin 2) ℤ)) with hn
  set A : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((z : ℝ) : ℂ)) with hA
  set Am : ℂ := Complex.exp (-(2 * Real.pi * Complex.I * ((z : ℝ) : ℂ))) with hAm
  set B : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((x : ℝ) : ℂ)) with hB
  set Bm : ℂ := Complex.exp (-(2 * Real.pi * Complex.I * ((x : ℝ) : ℂ))) with hBm
  set C : ℂ := Complex.exp (2 * Real.pi * Complex.I *
    ((n : ℂ) * ((x : ℝ) : ℂ) + (n : ℂ) * ((n : ℂ) + 1) / 2 * (τ : ℂ))) with hC
  set Cm : ℂ := Complex.exp (-(2 * Real.pi * Complex.I *
    ((n : ℂ) * ((x : ℝ) : ℂ) + (n : ℂ) * ((n : ℂ) + 1) / 2 * (τ : ℂ)))) with hCm
  set E : ℂ := Complex.exp (2 * wordSfExpArg z τ M h0) with hE
  set P : ℂ := sfModularCocycleReal r M hM h0 τ *
    sfModularCocycleReal (-r) M (neg_mem_gammaSubgroup hM) h0 τ with hP
  have hinv : ∀ w : ℂ, Complex.exp (-w) * Complex.exp w = 1 := by
    intro w; rw [← Complex.exp_add]; simp
  have hAmA : Am * A = 1 := hinv _
  have hBmB : Bm * B = 1 := hinv _
  have hCmC : Cm * C = 1 := hinv _
  have hsq : ((-1 : ℂ) ^ n) * ((-1 : ℂ) ^ n) = 1 := by
    rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
    exact Even.neg_one_zpow ⟨n, by ring⟩
  have hreflA : (1 : ℂ) - Am = -Am * (1 - A) := by
    rw [hAm, hA]; linear_combination -hinv (2 * Real.pi * Complex.I * ((z : ℝ) : ℂ))
  have hreflB : (1 : ℂ) - Bm = -Bm * (1 - B) := by
    rw [hBm, hB]; linear_combination -hinv (2 * Real.pi * Complex.I * ((x : ℝ) : ℂ))
  have hlatx : SigmaSLatticeFree (flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ) x :=
    hlat.div_fltDenominator hjac.ne'
  rw [hfix] at hlatx
  have hA1 : (1 : ℂ) - A ≠ 0 := by
    have h := hlat.one_sub_exp_ne_zero (j := 0)
    rw [hA]
    simpa using h
  have hB1 : (1 : ℂ) - B ≠ 0 := by
    have h := hlatx.one_sub_exp_ne_zero (j := 0)
    rw [hB]
    simpa using h
  obtain ⟨m, hm⟩ := div_fltDenominator_add_nQPInt_mul hM hfix hjac.ne'
  have hend : Complex.exp (2 * Real.pi * Complex.I *
      (((x : ℝ) : ℂ) + (n : ℂ) * (τ : ℂ))) = A := by
    have hmC : ((x : ℝ) : ℂ) + (n : ℂ) * (τ : ℂ) = ((z : ℝ) : ℂ) + (m : ℂ) := by
      rw [← hxdef, ← hn] at hm
      exact_mod_cast congrArg (fun t : ℝ => (t : ℂ)) hm
    rw [hmC, hA,
      show (2 : ℂ) * Real.pi * Complex.I * (((z : ℝ) : ℂ) + (m : ℂ)) =
        2 * Real.pi * Complex.I * ((z : ℝ) : ℂ) + (m : ℂ) * (2 * Real.pi * Complex.I) from by ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hbig := sfModularCocycleReal_mul_neg hτ hM h0 hjac hlat
  rw [← hz, ← hJdef, ← hn, hfix] at hbig
  rw [← hxdef, hend, ← hAm, ← hB, ← hBm, ← hC, ← hE] at hbig
  have hcan : P * Am * ((-1 : ℂ) ^ n * C) = Bm * E := by
    refine mul_right_cancel₀ (mul_ne_zero hA1 hB1) ?_
    rw [hreflA, hreflB] at hbig
    linear_combination -hbig
  calc P = P * (Am * A) * (Cm * C) * (((-1 : ℂ) ^ n) * ((-1 : ℂ) ^ n)) := by
        rw [hAmA, hCmC, hsq]; ring
    _ = P * Am * ((-1 : ℂ) ^ n * C) * (A * Cm * (-1 : ℂ) ^ n) := by ring
    _ = Bm * E * (A * Cm * (-1 : ℂ) ^ n) := by rw [hcan]
    _ = (-1 : ℂ) ^ n * (A * Bm * Cm) * E := by ring
theorem norm_sfModularCocycleReal_mul_neg_of_flt_eq_self {r : Fin 2 → ℚ} {M : SL(2, ℤ)}
    {τ : ℝ} (hτ : Irrational τ) (hM : M ∈ gammaSubgroup r)
    (h0 : 0 ≤ M 1 0) (hjac : 0 < fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
    (hfix : flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ = τ)
    (hlat : SigmaSLatticeFree τ (fracSymplecticFormRat r τ)) :
    ‖sfModularCocycleReal r M hM h0 τ *
        sfModularCocycleReal (-r) M (neg_mem_gammaSubgroup hM) h0 τ‖ = 1 := by
  have hphase : ∀ x : ℝ, ‖Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))‖ = 1 := by
    intro x
    rw [Complex.norm_exp]
    simp
  have hphase' : ∀ x : ℝ, ‖Complex.exp (-(2 * Real.pi * Complex.I * (x : ℂ)))‖ = 1 := by
    intro x
    rw [Complex.norm_exp]
    simp
  rw [sfModularCocycleReal_mul_neg_of_flt_eq_self hτ hM h0 hjac hfix hlat]
  simp only [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, hphase, hphase',
    norm_exp_two_wordSfExpArg_of_flt_eq_self hτ _ M h0 hjac hfix]
  rw [show (2 : ℂ) * Real.pi * Complex.I *
        ((nQPInt r (M : (Matrix (Fin 2) (Fin 2) ℤ)) : ℂ) *
            ((fracSymplecticFormRat r τ /
              fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ : ℝ) : ℂ) +
          (nQPInt r (M : (Matrix (Fin 2) (Fin 2) ℤ)) : ℂ) *
            ((nQPInt r (M : (Matrix (Fin 2) (Fin 2) ℤ)) : ℂ) + 1) / 2 * (τ : ℂ)) =
      2 * Real.pi * Complex.I *
        (((nQPInt r (M : (Matrix (Fin 2) (Fin 2) ℤ)) : ℝ) *
            (fracSymplecticFormRat r τ /
              fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ) +
          (nQPInt r (M : (Matrix (Fin 2) (Fin 2) ℤ)) : ℝ) *
            ((nQPInt r (M : (Matrix (Fin 2) (Fin 2) ℤ)) : ℝ) + 1) / 2 * τ : ℝ) : ℂ) from by
      push_cast; ring,
    hphase']
  ring
end SIC
end
end

section
noncomputable section
open scoped MatrixGroups
namespace SIC
theorem quadratic_of_flt_eq_self {M : (Matrix (Fin 2) (Fin 2) ℤ)} {τ : ℝ}
    (hden : fltDenominator M τ ≠ 0) (hfix : flt M τ = τ) :
    (M 1 0 : ℝ) * τ ^ 2 + ((M 1 1 : ℝ) - M 0 0) * τ - M 0 1 = 0 := by
  have hj0 : (M 1 0 : ℝ) * τ + (M 1 1 : ℝ) ≠ 0 := by simpa only [fltDenominator] using hden
  have hnum : (M 0 0 : ℝ) * τ + (M 0 1 : ℝ) = τ * ((M 1 0 : ℝ) * τ + (M 1 1 : ℝ)) := by
    unfold flt at hfix
    rw [div_eq_iff hj0] at hfix
    exact hfix
  linear_combination -hnum
private lemma nQPInt_cast_eq_neg {r : Fin 2 → ℚ} {M : SL(2, ℤ)}
    (hM : M ∈ gammaSubgroup r) :
    ((nQPInt r (M : (Matrix (Fin 2) (Fin 2) ℤ)) : ℤ) : ℝ) =
      -((M 1 0 : ℝ) * r 0 + ((M 1 1 : ℝ) - 1) * r 1) := by
  have h : ((nQPInt r (M : (Matrix (Fin 2) (Fin 2) ℤ)) : ℤ) : ℚ) =
      -((M 1 0 : ℚ) * r 0 + ((M 1 1 : ℚ) - 1) * r 1) := by
    rw [nQPInt_cast_of_mem hM]
    unfold nQP
    ring
  exact_mod_cast h
theorem fracSymplecticFormRat_div_fltDenominator {M : SL(2, ℤ)} {τ : ℝ}
    (hden : fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ ≠ 0)
    (hfix : flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ = τ) (r : Fin 2 → ℚ) :
    fracSymplecticFormRat r τ / fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ =
      ((M 1 0 : ℝ) * r 0 + (M 1 1 : ℝ) * r 1) * τ - ((M 0 0 : ℝ) * r 0 + (M 0 1 : ℝ) * r 1) := by
  rw [← fracSymplecticFormRat_ratVecAction_of_flt_eq_self hden hfix r]
  unfold fracSymplecticFormRat ratVecAction
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply]
  push_cast
  ring
private lemma fixedPointCharacter_exponent_identity
    (a b c d k₁ k₂ : ℝ) (r₁ r₂ τ x z n : ℝ)
    (hdet : a * d - b * c = 1) (hquad : c * τ ^ 2 + (d - a) * τ - b = 0)
    (hk₁ : (a - 1) * r₁ + b * r₂ = k₁) (hk₂ : c * r₁ + (d - 1) * r₂ = k₂)
    (hn : n = -k₂) (hx : x = (c * r₁ + d * r₂) * τ - (a * r₁ + b * r₂))
    (hz : z = r₂ * τ - r₁) :
    n / 2 + z - x - n * x - n * (n + 1) * τ / 2 + c * z * x / 2 + (x - z) / 2 -
      (k₁ + k₂ + k₁ * k₂ + k₁ * r₂ - k₂ * r₁) / 2 = -(k₁ * k₂ + k₂) := by
  rw [hn, hx, hz]
  linear_combination
    (r₂ * (c * r₁ + d * r₂) / 2) * hquad +
    (-(r₂ * (r₁ - r₂ * τ)) / 2) * hdet +
    ((-k₂ + r₂ + 1) / 2) * hk₁ +
    ((a * r₁ + b * r₂ - c * r₁ * τ - d * r₂ * τ + k₂ * τ - r₂ * τ - τ) / 2) * hk₂
theorem sfModularCocycleReal_mul_neg_eq_character {r : Fin 2 → ℚ} {M : SL(2, ℤ)}
    {τ : ℝ} (hτ : Irrational τ) (hr : ¬ IsIntegralIndex r)
    (hM : M ∈ gammaSubgroup r) (h0 : 0 ≤ M 1 0)
    (hjac : 0 < fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
    (hfix : flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ = τ) :
    sfModularCocycleReal r M hM h0 τ *
        sfModularCocycleReal (-r) M (neg_mem_gammaSubgroup hM) h0 τ =
      etaMultiplierSq M * thetaCharacter r (M : (Matrix (Fin 2) (Fin 2) ℤ)) := by
  obtain ⟨k₁, hk₁⟩ := hM 0
  obtain ⟨k₂, hk₂⟩ := hM 1
  rw [Fin.sum_univ_two] at hk₁ hk₂
  norm_num at hk₁ hk₂
  have hquad := quadratic_of_flt_eq_self hjac.ne' hfix
  have htr := trace_pos_of_flt_eq_self hfix hjac
  have hW := wordRademacher_eq_rademacherInvariant M h0
    (topLeft_pos_of_lowerLeft_eq_zero hjac) htr
  set z : ℝ := fracSymplecticFormRat r τ with hz
  set J : ℝ := fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ with hJ
  set x : ℝ := z / J with hx
  have hxval := fracSymplecticFormRat_div_fltDenominator hjac.ne' hfix r
  rw [← hz, ← hJ, ← hx] at hxval
  have hE := fixedPointCharacter_exponent_identity
    (M 0 0 : ℝ) (M 0 1 : ℝ) (M 1 0 : ℝ) (M 1 1 : ℝ)
    k₁ k₂ (r 0) (r 1) τ x z (nQPInt r (M : (Matrix (Fin 2) (Fin 2) ℤ)))
    (det_fin_two_cast_eq_one M) hquad (by exact_mod_cast hk₁) (by exact_mod_cast hk₂)
    (by rw [nQPInt_cast_eq_neg hM]; exact_mod_cast congrArg (fun q : ℚ => -q) hk₂) hxval hz
  have hrefl := sfModularCocycleReal_mul_neg_of_flt_eq_self hτ hM h0 hjac hfix
    (sigmaSLatticeFree_fracSymplecticFormRat hτ hr)
  rw [← hz, ← hJ, ← hx] at hrefl
  have hxC : (z : ℂ) / (J : ℂ) = (x : ℂ) := by exact_mod_cast hx.symm
  have hword := wordSfExpArg_eq hτ z M h0 hjac
  rw [← hJ, hfix, show (((wordRademacher M h0 : ℤ) : ℂ)) = ((rademacherInvariant M : ℚ) : ℂ) by
    exact_mod_cast hW, show Real.pi * Complex.I * (M 1 0 : ℂ) * (z : ℂ) ^ 2 / (J : ℂ) =
      Real.pi * Complex.I * (M 1 0 : ℂ) * (z : ℂ) * (x : ℂ) by rw [← hxC]; ring,
    show Real.pi * Complex.I * (z : ℂ) * (1 / (J : ℂ) - 1) =
      Real.pi * Complex.I * ((x : ℂ) - (z : ℂ)) by rw [← hxC]; ring] at hword
  have hneg : (-1 : ℂ) ^ nQPInt r (M : (Matrix (Fin 2) (Fin 2) ℤ)) =
      Complex.exp (Real.pi * Complex.I * (nQPInt r (M : (Matrix (Fin 2) (Fin 2) ℤ)) : ℂ)) := by
    rw [mul_comm, Complex.exp_int_mul, Complex.exp_pi_mul_I]
  rw [hrefl, hneg, hword, thetaCharacter_eq_exp M hk₁ hk₂]
  rw [etaMultiplierSq_eq_of_trace_pos htr]
  simp only [← Complex.exp_add]
  apply Complex.exp_eq_exp_iff_exists_int.mpr
  refine ⟨-(k₁ * k₂ + k₂), ?_⟩
  have hEC := congrArg (fun y : ℝ ↦ (y : ℂ)) hE
  push_cast at hEC ⊢
  linear_combination (2 * Real.pi * Complex.I) * hEC
theorem sfModularCocycleRealTotal_mul_neg_eq_character {r : Fin 2 → ℚ}
    {M : SL(2, ℤ)} {τ : ℝ} (hτ : Irrational τ) (hr : ¬ IsIntegralIndex r)
    (hM : M ∈ gammaSubgroup r) (h0 : 0 ≤ M 1 0)
    (hjac : 0 < fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
    (hfix : flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ = τ) :
    sfModularCocycleRealTotal r M hM τ *
        sfModularCocycleRealTotal (-r) M (neg_mem_gammaSubgroup hM) τ =
      etaMultiplierSq M * thetaCharacter r (M : (Matrix (Fin 2) (Fin 2) ℤ)) := by
  rw [sfModularCocycleRealTotal_of_nonneg hM h0, sfModularCocycleRealTotal_of_nonneg _ h0]
  exact sfModularCocycleReal_mul_neg_eq_character hτ hr hM h0 hjac hfix
private lemma wordSigmaS_zero_base {τ : ℝ} (M : SL(2, ℤ)) (h0 : 0 ≤ M 1 0)
    (hz : M 1 0 = 0)
    (hjac : 0 < fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ) :
    wordSigmaS 0 τ M h0 =
      Complex.exp (wordSfExpArg 0 τ M h0) /
        ((Real.sqrt (fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ) : ℝ) : ℂ) := by
  rw [wordSigmaS_of_lowerLeft_eq_zero _ _ _ _ hz,
    wordSfExpArg_of_lowerLeft_eq_zero _ _ _ _ hz,
    fltDenominator_eq_one_of_lowerLeft_eq_zero hz hjac]
  norm_num
theorem wordSigmaS_zero_eq {τ : ℝ} (hτ : Irrational τ) (M : SL(2, ℤ)) (h0 : 0 ≤ M 1 0)
    (hjac : 0 < fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ) :
    wordSigmaS 0 τ M h0 =
      Complex.exp (wordSfExpArg 0 τ M h0) /
        ((Real.sqrt (fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ) : ℝ) : ℂ) := by
  induction M, h0 using wordSigmaS.induct with
  | case1 M h0 hz _ => exact wordSigmaS_zero_base M h0 hz hjac
  | case2 M h0 hz hpos h0N _ _ ih =>
      obtain ⟨hνpos, hJpos⟩ := flt_and_fltDenominator_pos_of_hjStep M τ hτ hpos hjac
      have hds : doubleSine' (0 + 1)
          (flt ((hjStep M).2 : (Matrix (Fin 2) (Fin 2) ℤ)) τ) =
          Real.sqrt (flt ((hjStep M).2 : (Matrix (Fin 2) (Fin 2) ℤ)) τ) := by
        change doubleSine (0 + 1) _ 1 = _
        norm_num
        exact doubleSine_one _ hνpos
      rw [wordSigmaS_step 0 τ h0 hz rfl h0N,
        wordSfExpArg_step 0 τ h0 hz rfl h0N, zero_div,
        sigmaSHonest_zero, sigmaSBase_eq_exp_div, hds,
        ih hJpos, fltDenominator_hjStep M τ hτ, Real.sqrt_mul hνpos.le, Complex.exp_add]
      push_cast
      ring
theorem sfModularCocycleReal_zero_of_flt_eq_self {M : SL(2, ℤ)} {τ : ℝ} (hτ : Irrational τ)
    (hM : M ∈ gammaSubgroup 0) (h0 : 0 ≤ M 1 0)
    (hjac : 0 < fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
    (hfix : flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ = τ) :
    sfModularCocycleReal 0 M hM h0 τ =
      Complex.exp (Real.pi * Complex.I / 12 * ((rademacherInvariant M : ℚ) : ℂ)) /
        ((Real.sqrt (fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ) : ℝ) : ℂ) := by
  have htr := trace_pos_of_flt_eq_self hfix hjac
  have hW := wordRademacher_eq_rademacherInvariant M h0
    (topLeft_pos_of_lowerLeft_eq_zero hjac) htr
  have hword := wordSfExpArg_eq hτ 0 M h0 hjac
  rw [hfix, show (((wordRademacher M h0 : ℤ) : ℂ)) =
      ((rademacherInvariant M : ℚ) : ℂ) by exact_mod_cast hW] at hword
  norm_num at hword
  have hX : wordSfExpArg 0 τ M h0 =
      Real.pi * Complex.I / 12 * ((rademacherInvariant M : ℚ) : ℂ) := by
    linear_combination (1 / 2) * hword
  rw [sfModularCocycleReal_zero, wordSigmaS_zero_eq hτ M h0 hjac, hX]
private lemma zero_character_phase_inv (M : SL(2, ℤ)) :
    Complex.exp (Real.pi * Complex.I / 12 * ((rademacherInvariant M⁻¹ : ℚ) : ℂ)) =
      (Complex.exp (Real.pi * Complex.I / 12 * ((rademacherInvariant M : ℚ) : ℂ)))⁻¹ := by
  rw [rademacherInvariant_inv, ← Complex.exp_neg]
  congr 1
  push_cast
  ring
theorem sfModularCocycleRealTotal_zero_of_flt_eq_self {M : SL(2, ℤ)} {τ : ℝ} (hτ : Irrational τ)
    (hM : M ∈ gammaSubgroup 0)
    (hjac : 0 < fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
    (hfix : flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ = τ) :
    sfModularCocycleRealTotal 0 M hM τ =
      Complex.exp (Real.pi * Complex.I / 12 * ((rademacherInvariant M : ℚ) : ℂ)) /
        ((Real.sqrt (fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ) : ℝ) : ℂ) := by
  by_cases h0 : 0 ≤ M 1 0
  · rw [sfModularCocycleRealTotal_of_nonneg hM h0]
    exact sfModularCocycleReal_zero_of_flt_eq_self hτ hM h0 hjac hfix
  · have h0inv : 0 ≤ (M⁻¹) 1 0 := by rw [SL2Z.lowerLeft_inv]; omega
    have hfixinv := flt_inv_of_flt_eq_self hjac.ne' hfix
    have hprod := fltDenominator_inv_mul_self_of_flt_eq_self hjac.ne' hfix
    have hJinv : fltDenominator ((M⁻¹ : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) τ =
        (fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ)⁻¹ :=
      (mul_eq_one_iff_eq_inv₀ hjac.ne').mp hprod
    have hJinvpos :
        0 < fltDenominator ((M⁻¹ : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) τ := by
      rw [hJinv]
      exact inv_pos.mpr hjac
    have hinv := sfModularCocycleReal_zero_of_flt_eq_self hτ
      (inv_mem_gammaSubgroup hM) h0inv hJinvpos hfixinv
    unfold sfModularCocycleRealTotal
    rw [dite_eq_right h0, hfix, hinv, inv_div, zero_character_phase_inv, hJinv,
      Real.sqrt_inv]
    push_cast
    rw [div_inv_eq_mul]
    ring
private lemma sfModularCocycleRealTotal_integral_correction
    {r : Fin 2 → ℚ} {M : SL(2, ℤ)} {τ : ℝ} (hr : IsIntegralIndex r)
    (hM : M ∈ gammaSubgroup r)
    (hM0 : M ∈ gammaSubgroup 0)
    (hden : fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ ≠ 0)
    (hfix : flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ = τ) :
    sfModularCocycleRealTotal r M hM τ = sfModularCocycleRealTotal 0 M hM0 τ *
      (if 0 < r 1 then (fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ : ℂ) else 1) := by
  by_cases h0 : 0 ≤ M 1 0
  · rw [sfModularCocycleRealTotal_of_nonneg hM h0,
      sfModularCocycleRealTotal_of_nonneg hM0 h0,
      sfModularCocycleReal_integral_of_flt_eq_self hr hM h0 hfix,
      sfModularCocycleReal_zero]
  · have h0inv : 0 ≤ (M⁻¹) 1 0 := by rw [SL2Z.lowerLeft_inv]; omega
    have hfixinv := flt_inv_of_flt_eq_self hden hfix
    have hJinv := eq_inv_of_mul_eq_one_left
      (fltDenominator_inv_mul_self_of_flt_eq_self hden hfix)
    rw [sfModularCocycleRealTotal, dite_eq_right h0, hfix,
      sfModularCocycleReal_integral_of_flt_eq_self hr
        (inv_mem_gammaSubgroup hM) h0inv hfixinv,
      sfModularCocycleRealTotal, dite_eq_right h0, hfix, sfModularCocycleReal_zero]
    simp only [← ofReal_fltDenominator, hJinv, Complex.ofReal_inv]
    split_ifs <;> simp [mul_comm]
theorem sfModularCocycleRealTotal_integral_of_flt_eq_self
    {r : Fin 2 → ℚ} {M : SL(2, ℤ)} {τ : ℝ} (hτ : Irrational τ) (hr : IsIntegralIndex r)
    (hM : M ∈ gammaSubgroup r)
    (hjac : 0 < fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
    (hfix : flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ = τ) :
    sfModularCocycleRealTotal r M hM τ =
      if 0 < r 1 then
        Complex.exp (Real.pi * Complex.I / 12 * ((rademacherInvariant M : ℚ) : ℂ)) *
          ((Real.sqrt (fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ) : ℝ) : ℂ)
      else
        Complex.exp (Real.pi * Complex.I / 12 * ((rademacherInvariant M : ℚ) : ℂ)) /
          ((Real.sqrt (fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ) : ℝ) : ℂ) := by
  have hM0 : M ∈ gammaSubgroup 0 :=
    fun _ => ⟨0, by simp⟩
  rw [sfModularCocycleRealTotal_integral_correction hr hM hM0 hjac.ne' hfix,
    sfModularCocycleRealTotal_zero_of_flt_eq_self hτ hM0 hjac hfix]
  split_ifs
  · have hs : ((Real.sqrt (fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr hjac).ne'
    have hsq : ((Real.sqrt (fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ) : ℝ) : ℂ) ^ 2 =
        (fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ : ℂ) := by
      norm_num [← Complex.ofReal_pow, Real.sq_sqrt hjac.le]
    rw [← hsq, sq, ← mul_assoc, div_mul_cancel₀ _ hs]
  · exact mul_one _
theorem sfModularCocycleRealTotal_integral_ne_zero
    {r : Fin 2 → ℚ} {M : SL(2, ℤ)} {τ : ℝ} (hτ : Irrational τ) (hr : IsIntegralIndex r)
    (hM : M ∈ gammaSubgroup r)
    (hjac : 0 < fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
    (hfix : flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ = τ) :
    sfModularCocycleRealTotal r M hM τ ≠ 0 := by
  rw [sfModularCocycleRealTotal_integral_of_flt_eq_self hτ hr hM hjac hfix]
  have hs : ((Real.sqrt (fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr hjac).ne'
  split_ifs
  · exact mul_ne_zero (Complex.exp_ne_zero _) hs
  · exact div_ne_zero (Complex.exp_ne_zero _) hs
end SIC
end
end

section
noncomputable section
open scoped MatrixGroups
namespace SIC
structure IsAttractiveFixedPoint (A : SL(2, ℤ)) (τ : ℝ) : Prop where
  irrational : Irrational τ
  flt_eq : flt (A : (Matrix (Fin 2) (Fin 2) ℤ)) τ = τ
  one_lt_fltDenominator : 1 < fltDenominator (A : (Matrix (Fin 2) (Fin 2) ℤ)) τ
  lowerLeft_pos : 0 < (A : (Matrix (Fin 2) (Fin 2) ℤ)) 1 0
namespace IsAttractiveFixedPoint
variable {A : SL(2, ℤ)} {τ : ℝ}
theorem fltDenominator_pos (h : IsAttractiveFixedPoint A τ) :
    0 < fltDenominator (A : (Matrix (Fin 2) (Fin 2) ℤ)) τ :=
  zero_lt_one.trans h.one_lt_fltDenominator
theorem lowerLeft_nonneg (h : IsAttractiveFixedPoint A τ) : 0 ≤ (A : (Matrix (Fin 2) (Fin 2) ℤ)) 1 0 :=
  h.lowerLeft_pos.le
theorem fltDenominator_sq (h : IsAttractiveFixedPoint A τ) :
    fltDenominator (A : (Matrix (Fin 2) (Fin 2) ℤ)) τ ^ 2 -
      ((A : (Matrix (Fin 2) (Fin 2) ℤ)) 0 0 + (A : (Matrix (Fin 2) (Fin 2) ℤ)) 1 1 : ℝ) * fltDenominator (A : (Matrix (Fin 2) (Fin 2) ℤ)) τ + 1 =
        0 := by
  have hquad := quadratic_of_flt_eq_self h.fltDenominator_pos.ne' h.flt_eq
  have hdetZ : (A : (Matrix (Fin 2) (Fin 2) ℤ)).det = 1 := Matrix.SpecialLinearGroup.det_coe A
  rw [Matrix.det_fin_two] at hdetZ
  have hdet : (A 0 0 : ℝ) * A 1 1 - (A 0 1 : ℝ) * A 1 0 = 1 := by
    exact_mod_cast hdetZ
  unfold fltDenominator
  linear_combination (A 1 0 : ℝ) * hquad - hdet
theorem trace_eq (h : IsAttractiveFixedPoint A τ) :
    ((A : (Matrix (Fin 2) (Fin 2) ℤ)) 0 0 + (A : (Matrix (Fin 2) (Fin 2) ℤ)) 1 1 : ℝ) =
      fltDenominator (A : (Matrix (Fin 2) (Fin 2) ℤ)) τ + (fltDenominator (A : (Matrix (Fin 2) (Fin 2) ℤ)) τ)⁻¹ := by
  have hne := h.fltDenominator_pos.ne'
  have hinv := mul_inv_cancel₀ hne
  have hroot := h.fltDenominator_sq
  apply (mul_right_cancel₀ hne)
  nlinarith
theorem two_lt_trace (h : IsAttractiveFixedPoint A τ) :
    2 < (A : (Matrix (Fin 2) (Fin 2) ℤ)) 0 0 + (A : (Matrix (Fin 2) (Fin 2) ℤ)) 1 1 := by
  let ε := fltDenominator (A : (Matrix (Fin 2) (Fin 2) ℤ)) τ
  have hε : 1 < ε := h.one_lt_fltDenominator
  have hεpos : 0 < ε := zero_lt_one.trans hε
  have hεsq : 0 < (ε - 1) ^ 2 := sq_pos_of_pos (sub_pos.mpr hε)
  have hεeq : ε + ε⁻¹ - 2 = (ε - 1) ^ 2 / ε := by
    field_simp
    ring
  have hreal : (2 : ℝ) < ((A : (Matrix (Fin 2) (Fin 2) ℤ)) 0 0 + (A : (Matrix (Fin 2) (Fin 2) ℤ)) 1 1 : ℝ) := by
    rw [h.trace_eq, ← sub_pos, hεeq]
    exact div_pos hεsq hεpos
  exact_mod_cast hreal
theorem trace_pos (h : IsAttractiveFixedPoint A τ) :
    0 < (A : (Matrix (Fin 2) (Fin 2) ℤ)) 0 0 + (A : (Matrix (Fin 2) (Fin 2) ℤ)) 1 1 :=
  lt_trans (by norm_num) h.two_lt_trace
end IsAttractiveFixedPoint
def finiteDilogOrder (A : SL(2, ℤ)) : ℕ :=
  ((A : (Matrix (Fin 2) (Fin 2) ℤ)) 0 0 + (A : (Matrix (Fin 2) (Fin 2) ℤ)) 1 1 - 2).toNat
theorem finiteDilogOrder_conj (A R : SL(2, ℤ)) :
    finiteDilogOrder (R * A * R⁻¹) = finiteDilogOrder A := by
  have htr : ((R * A * R⁻¹ : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)).trace =
      (A : (Matrix (Fin 2) (Fin 2) ℤ)).trace := by
    simp only [Matrix.SpecialLinearGroup.coe_mul]
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
    rw [Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul,
      ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel]
    simp
  unfold finiteDilogOrder
  congr 1
  simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_two] using htr
theorem finiteDilogOrder_pos {A : SL(2, ℤ)} {τ : ℝ} (h : IsAttractiveFixedPoint A τ) :
    0 < finiteDilogOrder A := by
  have htrace := h.two_lt_trace
  unfold finiteDilogOrder
  omega
theorem finiteDilogOrder_neZero {A : SL(2, ℤ)} {τ : ℝ} (h : IsAttractiveFixedPoint A τ) :
    NeZero (finiteDilogOrder A) :=
  ⟨(finiteDilogOrder_pos h).ne'⟩
theorem cast_finiteDilogOrder {A : SL(2, ℤ)} {τ : ℝ} (h : IsAttractiveFixedPoint A τ) :
    (finiteDilogOrder A : ℤ) = (A : (Matrix (Fin 2) (Fin 2) ℤ)) 0 0 + (A : (Matrix (Fin 2) (Fin 2) ℤ)) 1 1 - 2 := by
  have htrace := h.two_lt_trace
  change ((A 0 0 + A 1 1 - 2 : ℤ).toNat : ℤ) = A 0 0 + A 1 1 - 2
  exact Int.toNat_of_nonneg (by omega : 0 ≤ A 0 0 + A 1 1 - 2)
theorem cast_finiteDilogOrder_eq {A : SL(2, ℤ)} {τ : ℝ} (h : IsAttractiveFixedPoint A τ) :
    (finiteDilogOrder A : ℝ) =
      fltDenominator (A : (Matrix (Fin 2) (Fin 2) ℤ)) τ + (fltDenominator (A : (Matrix (Fin 2) (Fin 2) ℤ)) τ)⁻¹ - 2 := by
  have hcast := cast_finiteDilogOrder h
  have hreal : (finiteDilogOrder A : ℝ) =
      ((A : (Matrix (Fin 2) (Fin 2) ℤ)) 0 0 + (A : (Matrix (Fin 2) (Fin 2) ℤ)) 1 1 : ℝ) - 2 := by
    exact_mod_cast hcast
  rw [hreal, h.trace_eq]
theorem IsAttractiveFixedPoint.denominator_sub_one_sq {A : SL(2, ℤ)} {τ : ℝ}
    (h : IsAttractiveFixedPoint A τ) :
    (fltDenominator (A : (Matrix (Fin 2) (Fin 2) ℤ)) τ - 1) ^ 2 =
      (finiteDilogOrder A : ℝ) * fltDenominator (A : (Matrix (Fin 2) (Fin 2) ℤ)) τ := by
  have hε : fltDenominator (A : (Matrix (Fin 2) (Fin 2) ℤ)) τ ≠ 0 :=
    h.fltDenominator_pos.ne'
  rw [cast_finiteDilogOrder_eq h]
  nlinarith [mul_inv_cancel₀ hε]
theorem det_sub_one_eq_neg_finiteDilogOrder {A : SL(2, ℤ)} {τ : ℝ}
    (h : IsAttractiveFixedPoint A τ) :
    ((A : (Matrix (Fin 2) (Fin 2) ℤ)) - 1).det = -(finiteDilogOrder A : ℤ) := by
  have hdet : (A : (Matrix (Fin 2) (Fin 2) ℤ)).det = 1 := Matrix.SpecialLinearGroup.det_coe A
  rw [Matrix.det_fin_two] at hdet
  rw [Matrix.det_fin_two]
  simp only [Matrix.sub_apply, Matrix.one_apply]
  norm_num
  rw [cast_finiteDilogOrder h]
  nlinarith
theorem sqrt_finiteDilogOrder_eq {A : SL(2, ℤ)} {τ : ℝ} (h : IsAttractiveFixedPoint A τ) :
    Real.sqrt (finiteDilogOrder A) =
      Real.sqrt (fltDenominator (A : (Matrix (Fin 2) (Fin 2) ℤ)) τ) -
        (Real.sqrt (fltDenominator (A : (Matrix (Fin 2) (Fin 2) ℤ)) τ))⁻¹ := by
  let ε := fltDenominator (A : (Matrix (Fin 2) (Fin 2) ℤ)) τ
  let s := Real.sqrt ε
  have hε : 1 < ε := h.one_lt_fltDenominator
  have hspos : 0 < s := Real.sqrt_pos.2 (zero_lt_one.trans hε)
  have hsq : s ^ 2 = ε := Real.sq_sqrt (zero_lt_one.trans hε).le
  have hdiffpos : 0 ≤ s - s⁻¹ := by
    have hsqgt : 0 < s ^ 2 - 1 := by rw [hsq]; linarith
    have hdiff : s - s⁻¹ = (s ^ 2 - 1) / s := by
      field_simp
    rw [hdiff]
    exact (div_pos hsqgt hspos).le
  apply (Real.sqrt_eq_iff_eq_sq (Nat.cast_nonneg _) hdiffpos).2
  rw [cast_finiteDilogOrder_eq h]
  have hinv_sq : (s⁻¹) ^ 2 = ε⁻¹ := by rw [inv_pow, hsq]
  have hsinv : s * s⁻¹ = 1 := mul_inv_cancel₀ hspos.ne'
  nlinarith
abbrev finiteDilogGroup (A : SL(2, ℤ)) : AddSubgroup (Fin 2 → ZMod (finiteDilogOrder A)) :=
  fixedCharacteristics (A : (Matrix (Fin 2) (Fin 2) ℤ)) (finiteDilogOrder A)
def finiteDilogGroup_conjAddEquiv (A R : SL(2, ℤ)) :
    finiteDilogGroup A ≃+ finiteDilogGroup (R * A * R⁻¹) :=
  (fixedCharacteristics_conjAddEquiv A R (finiteDilogOrder A)).trans
    (fixedCharacteristics_congrModulus _ (finiteDilogOrder_conj A R).symm)
private theorem finiteDilogGroup_conjAddEquiv_apply (A R : SL(2, ℤ))
    (x : finiteDilogGroup A) :
    ((finiteDilogGroup_conjAddEquiv A R x : finiteDilogGroup (R * A * R⁻¹)) :
        Fin 2 → ZMod (finiteDilogOrder (R * A * R⁻¹))) =
      fun i => ZMod.ringEquivCongr (finiteDilogOrder_conj A R).symm
        (residueMulVec R (finiteDilogOrder A) x i) := by
  simp [finiteDilogGroup_conjAddEquiv, fixedCharacteristics_conjAddEquiv,
    fixedCharacteristics_congrModulus_apply]
theorem zmodCharacteristic_conjAddEquiv (A R : SL(2, ℤ)) (x : finiteDilogGroup A) :
    zmodCharacteristic (finiteDilogOrder (R * A * R⁻¹))
      (finiteDilogGroup_conjAddEquiv A R x :
        Fin 2 → ZMod (finiteDilogOrder (R * A * R⁻¹))) =
      zmodCharacteristic (finiteDilogOrder A)
        (residueMulVec R (finiteDilogOrder A) x) := by
  rw [finiteDilogGroup_conjAddEquiv_apply]
  funext i
  simp only [zmodCharacteristic, ZMod.ringEquivCongr_val, finiteDilogOrder_conj]
theorem finiteDilogGroup_conj_bichar (A R : SL(2, ℤ))
    [NeZero (finiteDilogOrder A)] (x y : finiteDilogGroup A) :
    fixedBicharacter (R * A * R⁻¹) (finiteDilogOrder (R * A * R⁻¹))
      (finiteDilogGroup_conjAddEquiv A R x) (finiteDilogGroup_conjAddEquiv A R y) =
        fixedBicharacter A (finiteDilogOrder A) x y := by
  change thetaBicharacter
    (zmodCharacteristic (finiteDilogOrder (R * A * R⁻¹))
      (finiteDilogGroup_conjAddEquiv A R x :
        Fin 2 → ZMod (finiteDilogOrder (R * A * R⁻¹))))
    (zmodCharacteristic (finiteDilogOrder (R * A * R⁻¹))
      (finiteDilogGroup_conjAddEquiv A R y :
        Fin 2 → ZMod (finiteDilogOrder (R * A * R⁻¹))))
    (R * A * R⁻¹ : SL(2, ℤ)) =
      fixedBicharacter A (finiteDilogOrder A) x y
  rw [zmodCharacteristic_conjAddEquiv, zmodCharacteristic_conjAddEquiv]
  exact fixedBicharacter_conj A R (finiteDilogOrder A) x.property y.property
theorem mem_finiteDilogGroup_iff {A : SL(2, ℤ)} {τ : ℝ} (h : IsAttractiveFixedPoint A τ)
    (x : Fin 2 → ZMod (finiteDilogOrder A)) :
    x ∈ finiteDilogGroup A ↔
      A ∈ gammaSubgroup (zmodCharacteristic (finiteDilogOrder A) x) := by
  have : NeZero (finiteDilogOrder A) := finiteDilogOrder_neZero h
  exact mem_fixedCharacteristics_iff A (finiteDilogOrder A) x
theorem exists_latticeCharacteristic_eq_of_mem {A : SL(2, ℤ)} {τ : ℝ}
    (h : IsAttractiveFixedPoint A τ) {x : Fin 2 → ZMod (finiteDilogOrder A)}
    (hx : x ∈ finiteDilogGroup A) :
    ∃ k : Fin 2 → ℤ, latticeCharacteristic A (finiteDilogOrder A) k = x := by
  have : NeZero (finiteDilogOrder A) := finiteDilogOrder_neZero h
  exact exists_latticeCharacteristic_eq A (finiteDilogOrder A)
    (det_sub_one_eq_neg_finiteDilogOrder h) hx
private theorem fixedBicharacter_eq_gaussian_div (M : SL(2, ℤ)) (N : ℕ) [NeZero N]
    {x y : Fin 2 → ZMod N}
    (hx : x ∈ fixedCharacteristics (M : (Matrix (Fin 2) (Fin 2) ℤ)) N)
    (hy : y ∈ fixedCharacteristics (M : (Matrix (Fin 2) (Fin 2) ℤ)) N) :
    fixedGaussian M N (x + y) / (fixedGaussian M N x * fixedGaussian M N y) =
      fixedBicharacter M N x y := by
  rw [fixedGaussian_add M N hx hy]
  exact mul_div_cancel_left₀ _
    (mul_ne_zero (fixedGaussian_ne_zero M N x) (fixedGaussian_ne_zero M N y))
private theorem fixedBicharacter_add_right_div (M : SL(2, ℤ)) (N : ℕ) [NeZero N]
    (x y z : fixedCharacteristics (M : (Matrix (Fin 2) (Fin 2) ℤ)) N) :
    fixedGaussian M N (x + (y + z)) / (fixedGaussian M N x * fixedGaussian M N (y + z)) =
      fixedGaussian M N (x + y) / (fixedGaussian M N x * fixedGaussian M N y) *
        (fixedGaussian M N (x + z) / (fixedGaussian M N x * fixedGaussian M N z)) := by
  rw [fixedBicharacter_eq_gaussian_div M N x.property
      (AddSubgroup.add_mem _ y.property z.property),
    fixedBicharacter_eq_gaussian_div M N x.property y.property,
    fixedBicharacter_eq_gaussian_div M N x.property z.property]
  exact fixedBicharacter_add_right M N x.property y.property z.property
private theorem fixedBicharacter_nondegenerate_div (M : SL(2, ℤ)) (N : ℕ) [NeZero N]
    (hdet : ((M : (Matrix (Fin 2) (Fin 2) ℤ)) - 1).det = -(N : ℤ))
    (x : fixedCharacteristics (M : (Matrix (Fin 2) (Fin 2) ℤ)) N)
    (hx : ∀ y : fixedCharacteristics (M : (Matrix (Fin 2) (Fin 2) ℤ)) N,
      fixedGaussian M N (x + y) / (fixedGaussian M N x * fixedGaussian M N y) = 1) :
    x = 0 := by
  apply Subtype.ext
  apply (fixedBicharacter_eq_one_forall_iff M N hdet x.property).mp
  intro y
  rw [fixedBicharacter_comm]
  exact (fixedBicharacter_eq_gaussian_div M N x.property y.property).symm.trans (hx y)
def fixedMetricGroup (M : SL(2, ℤ)) (N : ℕ) [NeZero N]
    (hdet : ((M : (Matrix (Fin 2) (Fin 2) ℤ)) - 1).det = -(N : ℤ)) :
    MetricGroup (fixedCharacteristics (M : (Matrix (Fin 2) (Fin 2) ℤ)) N) ℂ where
  gaussian x := fixedGaussian M N x
  gaussian_ne_zero x := fixedGaussian_ne_zero M N x
  gaussian_neg x := fixedGaussian_neg M N x.property
  bichar_add_right' x y z := fixedBicharacter_add_right_div M N x y z
  nondegenerate x hx := fixedBicharacter_nondegenerate_div M N hdet x hx
  sqrtCard := (Real.sqrt N : ℂ)
  sqrtCard_sq := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg N), card_fixedCharacteristics M N hdet]
    norm_cast
  sqrtCard_ne_zero := by
    exact_mod_cast (Real.sqrt_ne_zero').mpr (Nat.cast_pos.mpr (NeZero.pos N))
@[simp]
theorem fixedMetricGroup_gaussian (M : SL(2, ℤ)) (N : ℕ) [NeZero N]
    (hdet : ((M : (Matrix (Fin 2) (Fin 2) ℤ)) - 1).det = -(N : ℤ)) (x : fixedCharacteristics (M : (Matrix (Fin 2) (Fin 2) ℤ)) N) :
    (fixedMetricGroup M N hdet).gaussian x = fixedGaussian M N x :=
  rfl
@[simp]
theorem fixedMetricGroup_bichar (M : SL(2, ℤ)) (N : ℕ) [NeZero N]
    (hdet : ((M : (Matrix (Fin 2) (Fin 2) ℤ)) - 1).det = -(N : ℤ)) (x y : fixedCharacteristics (M : (Matrix (Fin 2) (Fin 2) ℤ)) N) :
    (fixedMetricGroup M N hdet).bichar x y = fixedBicharacter M N x y := by
  exact fixedBicharacter_eq_gaussian_div M N x.property y.property
@[simp]
theorem fixedMetricGroup_sqrtCard (M : SL(2, ℤ)) (N : ℕ) [NeZero N]
    (hdet : ((M : (Matrix (Fin 2) (Fin 2) ℤ)) - 1).det = -(N : ℤ)) :
    (fixedMetricGroup M N hdet).sqrtCard = (Real.sqrt N : ℂ) :=
  rfl
end SIC
end
end

section
open Filter Topology Set MeasureTheory
namespace SIC
theorem eqOn_of_differentiableOn_of_eqOn_real {f g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hUc : IsPreconnected U) (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g U)
    {x₀ : ℝ} (hx₀ : (x₀ : ℂ) ∈ U) (h : ∀ x : ℝ, (x : ℂ) ∈ U → f x = g x) :
    Set.EqOn f g U := by
  have hofReal : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[≠] x₀) (𝓝[≠] (x₀ : ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · exact Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      simpa using hx
  have hUreal : ∀ᶠ x : ℝ in 𝓝 x₀, (x : ℂ) ∈ U :=
    Complex.continuous_ofReal.continuousAt (hU.mem_nhds hx₀)
  have heq : ∀ᶠ x : ℝ in 𝓝[≠] x₀, f (x : ℂ) = g (x : ℂ) := by
    filter_upwards [hUreal.filter_mono nhdsWithin_le_nhds] with x hx
    exact h x hx
  have hfreq : ∃ᶠ z in 𝓝[≠] (x₀ : ℂ), f z = g z :=
    hofReal.frequently (Eventually.frequently heq)
  exact (hf.analyticOnNhd hU).eqOn_of_preconnected_of_frequently_eq
    (hg.analyticOnNhd hU) hUc hx₀ hfreq
theorem MeromorphicOn.eventuallyEq_nhdsNE_of_isPreconnected {f g : ℂ → ℂ}
    {U : Set ℂ} {x y : ℂ} (hf : MeromorphicOn f U) (hg : MeromorphicOn g U)
    (hU : IsPreconnected U) (hx : x ∈ U) (hy : y ∈ U)
    (hfg : f =ᶠ[𝓝[≠] x] g) : f =ᶠ[𝓝[≠] y] g := by
  apply eventuallyEq_iff_sub.mpr
  apply meromorphicOrderAt_eq_top_iff.mp
  exact (hf.sub hg).meromorphicOrderAt_eq_top_of_isPreconnected hU hx hy
    (meromorphicOrderAt_eq_top_iff.mpr hfg.sub_eq)
theorem Set.Countable.frequently_notMem_nhdsNE {S : Set ℂ} (hS : S.Countable) (z : ℂ) :
    ∃ᶠ w in 𝓝[≠] z, w ∉ S := by
  change ∃ᶠ w in 𝓝[≠] z, w ∈ Sᶜ
  apply mem_closure_ne_iff_frequently_within.mp
  have hdense := (hS.union (Set.countable_singleton z)).dense_compl ℂ
  simpa only [compl_union, compl_singleton_eq, inter_comm, Set.sdiff_eq] using hdense z
theorem MeromorphicAt.eventuallyEq_nhdsNE_of_countable {f g : ℂ → ℂ} {z : ℂ} {S : Set ℂ}
    (hf : MeromorphicAt f z) (hg : MeromorphicAt g z) (hS : S.Countable)
    (hfg : ∀ w ∉ S, f w = g w) : f =ᶠ[𝓝[≠] z] g := by
  apply (hf.frequently_eq_iff_eventuallyEq hg).mp
  exact (Set.Countable.frequently_notMem_nhdsNE hS z).mono fun w hw => hfg w hw
theorem AnalyticAt.toMeromorphicNFAt_eventuallyEq {F G : ℂ → ℂ} {x : ℂ}
    (hG : AnalyticAt ℂ G x) (h : F =ᶠ[𝓝[≠] x] G) : toMeromorphicNFAt F x =ᶠ[𝓝 x] G := by
  have h1 : toMeromorphicNFAt F x =ᶠ[𝓝 x] toMeromorphicNFAt G x :=
    toMeromorphicNFAt_eventuallyEq_nhds_congr h
  rwa [toMeromorphicNFAt_eq_self.mpr hG.meromorphicNFAt] at h1
theorem toMeromorphicNFAt_self_eq {F G : ℂ → ℂ} {x : ℂ} (hG : AnalyticAt ℂ G x)
    (h : F =ᶠ[𝓝[≠] x] G) : toMeromorphicNFAt F x x = G x :=
  (AnalyticAt.toMeromorphicNFAt_eventuallyEq hG h).eq_of_nhds
theorem countable_setOf_ne_of_forall_eventuallyEq_nhdsNE {f g : ℂ → ℂ}
    (h : ∀ z : ℂ, f =ᶠ[𝓝[≠] z] g) : {z : ℂ | f z ≠ g z}.Countable := by
  have hdiscrete : IsDiscrete {z : ℂ | f z ≠ g z} := by
    rw [isDiscrete_iff_nhdsNE]
    intro z hz
    rw [Filter.inf_principal_eq_bot]
    filter_upwards [h z] with w hw
    simpa only [mem_compl_iff, mem_ofPred_eq, not_ne_iff] using hw
  exact (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete hdiscrete
theorem ae_eq_comp_affine_of_forall_eventuallyEq_nhdsNE {f g : ℂ → ℂ}
    (h : ∀ z : ℂ, f =ᶠ[𝓝[≠] z] g) (a b : ℂ) (ha : a ≠ 0) :
    ∀ᵐ t : ℝ, f (a * t + b) = g (a * t + b) := by
  have hinj : Function.Injective (fun t : ℝ => a * (t : ℂ) + b) := by
    intro x y hxy
    exact Complex.ofReal_injective (mul_left_cancel₀ ha (add_right_cancel hxy))
  have hcount : {t : ℝ | f (a * t + b) ≠ g (a * t + b)}.Countable := by
    change ((fun t : ℝ => a * (t : ℂ) + b) ⁻¹' {z : ℂ | f z ≠ g z}).Countable
    exact (countable_setOf_ne_of_forall_eventuallyEq_nhdsNE h).preimage hinj
  simpa only [Set.mem_ofPred_eq, not_ne_iff] using
    (hcount.ae_notMem (MeasureTheory.MeasureSpace.volume : MeasureTheory.Measure ℝ))
end SIC
end

section
namespace SIC
lemma rpow_le_add_of_le {a p p₁ p₂ : ℝ} (ha : 0 < a) (h₁ : p₁ ≤ p) (h₂ : p ≤ p₂) :
    a ^ p ≤ a ^ p₁ + a ^ p₂ := by
  rcases le_total 1 a with ha1 | ha1
  · exact (Real.rpow_le_rpow_of_exponent_le ha1 h₂).trans
      (le_add_of_nonneg_left (Real.rpow_nonneg ha.le _))
  · exact (Real.rpow_le_rpow_of_exponent_ge ha ha1 h₁).trans
      (le_add_of_nonneg_right (Real.rpow_nonneg ha.le _))
end SIC
end

section
noncomputable section
open Complex Real MeasureTheory Set Filter Asymptotics
namespace SIC
private noncomputable def gammaSeqKernel (n : ℕ) (x : ℝ) : ℝ :=
  max (1 - x / n) 0 ^ n
private lemma gammaSeqKernel_eq_of_mem_Icc {n : ℕ} {x : ℝ}
    (hx : x ∈ Icc 0 (n : ℝ)) :
    gammaSeqKernel n x = (1 - x / n) ^ n := by
  unfold gammaSeqKernel
  rw [max_eq_left]
  exact sub_nonneg.mpr (div_le_one_of_le₀ hx.2 (Nat.cast_nonneg n))
private lemma gammaSeqKernel_eq_zero_of_natCast_le {n : ℕ} (hn : n ≠ 0) {x : ℝ}
    (hx : (n : ℝ) ≤ x) :
    gammaSeqKernel n x = 0 := by
  unfold gammaSeqKernel
  rw [max_eq_right, zero_pow]
  · exact hn
  · exact sub_nonpos.mpr
      ((one_le_div₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))).mpr hx)
private lemma gammaSeqKernel_le_exp_neg {n : ℕ} (hn : n ≠ 0) {x : ℝ} (hx : 0 ≤ x) :
    gammaSeqKernel n x ≤ Real.exp (-x) := by
  by_cases hxn : x ≤ n
  · rw [gammaSeqKernel_eq_of_mem_Icc ⟨hx, hxn⟩]
    exact one_sub_div_pow_le_exp_neg hxn
  · rw [gammaSeqKernel_eq_zero_of_natCast_le hn (le_of_lt (lt_of_not_ge hxn))]
    exact Real.exp_pos (-x) |>.le
private lemma gammaSeqKernel_nonneg (n : ℕ) (x : ℝ) :
    0 ≤ gammaSeqKernel n x := by
  unfold gammaSeqKernel
  exact pow_nonneg (le_max_right (1 - x / n) (0 : ℝ)) n
private lemma tendsto_gammaSeqKernel (x : ℝ) (hx : 0 ≤ x) :
    Tendsto (fun n : ℕ => gammaSeqKernel (n + 1) x) atTop (nhds (Real.exp (-x))) := by
  apply Tendsto.congr'
  · filter_upwards [eventually_ge_atTop ⌈x⌉₊] with n hn
    have hxn : x ≤ (n + 1 : ℕ) := by
      rw [Nat.ceil_le] at hn
      exact hn.trans (by exact_mod_cast Nat.le_add_right n 1)
    rw [gammaSeqKernel_eq_of_mem_Icc ⟨hx, hxn⟩]
  · convert (Real.tendsto_one_add_div_pow_exp (-x)).comp (tendsto_add_atTop_nat 1) using 1
    ext n
    simp only [Function.comp_apply, neg_div, sub_eq_add_neg]
private noncomputable def gammaSeqStripWeight (a b x : ℝ) : ℝ :=
  x ^ (a - 1) + x ^ (b - 1)
private lemma norm_cpow_le_gammaSeqStripWeight {a b x : ℝ} {z : ℂ}
    (hx : 0 < x) (ha : a ≤ z.re) (hb : z.re ≤ b) :
    ‖(x : ℂ) ^ (z - 1)‖ ≤ gammaSeqStripWeight a b x := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hx]
  simp only [Complex.sub_re, Complex.one_re]
  unfold gammaSeqStripWeight
  exact rpow_le_add_of_le hx (by linarith) (by linarith)
private noncomputable def gammaSeqStripError (a b : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  |gammaSeqKernel (n + 1) x - Real.exp (-x)| * gammaSeqStripWeight a b x
private noncomputable def gammaSeqStripBound (a b : ℝ) (x : ℝ) : ℝ :=
  2 * Real.exp (-x) * gammaSeqStripWeight a b x
private lemma integrableOn_gammaSeqStripBound (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (gammaSeqStripBound a b) (Ioi (0 : ℝ)) := by
  have haInt := Real.GammaIntegral_convergent ha
  have hbInt := Real.GammaIntegral_convergent hb
  unfold gammaSeqStripBound gammaSeqStripWeight
  simp only [mul_add]
  change Integrable _ (volume.restrict (Ioi (0 : ℝ)))
  apply ((haInt.const_mul 2).add (hbInt.const_mul 2)).congr
  filter_upwards with x
  simp only [Pi.add_apply]
  ring
private lemma gammaSeqStripError_aestronglyMeasurable (a b : ℝ) (n : ℕ) :
    AEStronglyMeasurable (gammaSeqStripError a b n)
      (volume.restrict (Ioi (0 : ℝ))) := by
  apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
  apply ContinuousOn.mul
  · apply Continuous.continuousOn
    have hk : Continuous (fun x : ℝ => gammaSeqKernel (n + 1) x) :=
      ((continuous_const.sub (continuous_id.div_const ((n + 1 : ℕ) : ℝ))).max
        continuous_const).pow (n + 1)
    exact (hk.sub (Real.continuous_exp.comp continuous_id.neg)).abs
  · apply ContinuousOn.add
    · exact continuousOn_id.rpow_const fun x hx => Or.inl (ne_of_gt hx)
    · exact continuousOn_id.rpow_const fun x hx => Or.inl (ne_of_gt hx)
private lemma gammaSeqStripError_norm_le_bound (a b : ℝ) (n : ℕ) :
    ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)),
      ‖gammaSeqStripError a b n x‖ ≤ gammaSeqStripBound a b x := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hk0 := gammaSeqKernel_nonneg (n + 1) x
  have hke := gammaSeqKernel_le_exp_neg (Nat.add_one_ne_zero n) hx.le
  have hw0 : 0 ≤ gammaSeqStripWeight a b x := by
    unfold gammaSeqStripWeight
    exact add_nonneg (Real.rpow_nonneg hx.le _) (Real.rpow_nonneg hx.le _)
  unfold gammaSeqStripError gammaSeqStripBound
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) hw0)]
  rw [abs_of_nonpos (sub_nonpos.mpr hke)]
  nlinarith [Real.exp_pos (-x)]
private lemma tendsto_integral_gammaSeqStripError (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun n : ℕ => ∫ x in Ioi (0 : ℝ), gammaSeqStripError a b n x)
      atTop (nhds 0) := by
  have hlim : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)),
      Tendsto (fun n : ℕ => gammaSeqStripError a b n x) atTop (nhds 0) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    unfold gammaSeqStripError
    convert (((tendsto_gammaSeqKernel x hx.le).sub tendsto_const_nhds).abs.mul_const
      (gammaSeqStripWeight a b x)) using 1
    simp
  have h := tendsto_integral_of_dominated_convergence (gammaSeqStripBound a b)
    (gammaSeqStripError_aestronglyMeasurable a b)
    (integrableOn_gammaSeqStripBound a b ha hb)
    (gammaSeqStripError_norm_le_bound a b) hlim
  simpa using h
private lemma gammaSeq_eq_integral_kernel (z : ℂ) (hz : 0 < z.re) (n : ℕ) (hn : n ≠ 0) :
    Complex.GammaSeq z n =
      ∫ x in Ioi (0 : ℝ), (gammaSeqKernel n x : ℂ) * (x : ℂ) ^ (z - 1) := by
  rw [Complex.GammaSeq_eq_approx_Gamma_integral hz hn,
    intervalIntegral.integral_of_le (Nat.cast_nonneg n)]
  calc
    (∫ x in Ioc (0 : ℝ) n,
        (((1 - x / n) ^ n : ℝ) : ℂ) * (x : ℂ) ^ (z - 1)) =
        ∫ x in Ioc (0 : ℝ) n,
          (gammaSeqKernel n x : ℂ) * (x : ℂ) ^ (z - 1) := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro x hx
      change ((((1 - x / n) ^ n : ℝ) : ℂ) * (x : ℂ) ^ (z - 1)) =
        (gammaSeqKernel n x : ℂ) * (x : ℂ) ^ (z - 1)
      rw [gammaSeqKernel_eq_of_mem_Icc ⟨hx.1.le, hx.2⟩]
    _ = ∫ x in Ioi (0 : ℝ),
          (gammaSeqKernel n x : ℂ) * (x : ℂ) ^ (z - 1) := by
      symm
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
        Ioc_subset_Ioi_self
      intro x hx
      have hnx : ¬x ≤ (n : ℝ) := fun h => hx.2 ⟨hx.1, h⟩
      rw [gammaSeqKernel_eq_zero_of_natCast_le hn (le_of_not_ge hnx)]
      simp
lemma gammaSeq_tendstoUniformlyOn_strip (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    TendstoUniformlyOn (fun n z => Complex.GammaSeq z (n + 1)) Complex.Gamma atTop
      {z : ℂ | a ≤ z.re ∧ z.re ≤ b} := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have herror : ∀ᶠ n : ℕ in atTop,
      ∫ x in Ioi (0 : ℝ), gammaSeqStripError a b n x < ε :=
    (tendsto_order.1 (tendsto_integral_gammaSeqStripError a b ha hb)).2 ε hε
  filter_upwards [herror] with n hn
  intro z hz
  have hzpos : 0 < z.re := ha.trans_le hz.1
  let f : ℝ → ℂ := fun x =>
    (gammaSeqKernel (n + 1) x : ℂ) * (x : ℂ) ^ (z - 1)
  let g : ℝ → ℂ := fun x =>
    (Real.exp (-x) : ℂ) * (x : ℂ) ^ (z - 1)
  have hg : IntegrableOn g (Ioi (0 : ℝ)) := by
    simpa [g] using Complex.GammaIntegral_convergent hzpos
  have hfmeas : AEStronglyMeasurable f (volume.restrict (Ioi (0 : ℝ))) := by
    apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
    apply ContinuousOn.mul
    · apply Continuous.continuousOn
      unfold gammaSeqKernel
      fun_prop
    · apply continuousOn_of_forall_continuousAt
      intro x hx
      have hpow : ContinuousAt (fun w : ℂ => w ^ (z - 1)) (x : ℂ) :=
        continuousAt_cpow_const <| ofReal_mem_slitPlane.2 hx
      exact hpow.comp continuous_ofReal.continuousAt
  have hf : IntegrableOn f (Ioi (0 : ℝ)) := by
    change Integrable g (volume.restrict (Ioi (0 : ℝ))) at hg
    change Integrable f (volume.restrict (Ioi (0 : ℝ)))
    apply hg.norm.mono' hfmeas
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hk0 := gammaSeqKernel_nonneg (n + 1) x
    have hke := gammaSeqKernel_le_exp_neg (Nat.add_one_ne_zero n) hx.le
    dsimp [f, g]
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hk0,
      abs_of_pos (Real.exp_pos (-x))]
    exact mul_le_mul_of_nonneg_right hke (norm_nonneg _)
  have herr : IntegrableOn (gammaSeqStripError a b n) (Ioi (0 : ℝ)) :=
    (integrableOn_gammaSeqStripBound a b ha hb).mono'
      (gammaSeqStripError_aestronglyMeasurable a b n)
      (gammaSeqStripError_norm_le_bound a b n)
  rw [dist_eq_norm, Complex.Gamma_eq_integral hzpos,
    gammaSeq_eq_integral_kernel z hzpos (n + 1) (Nat.add_one_ne_zero n)]
  unfold Complex.GammaIntegral
  change ‖(∫ x in Ioi (0 : ℝ), g x) - ∫ x in Ioi (0 : ℝ), f x‖ < ε
  rw [← integral_sub hg hf]
  refine (norm_integral_le_of_norm_le herr ?_).trans_lt hn
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  unfold f g
  rw [← sub_mul, norm_mul, ← ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    abs_sub_comm]
  exact mul_le_mul_of_nonneg_left
    (norm_cpow_le_gammaSeqStripWeight hx hz.1 hz.2) (abs_nonneg _)
private lemma add_nat_ne_zero_of_re_pos (z : ℂ) (hz : 0 < z.re) (j : ℕ) :
    z + j ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  simp only [Complex.add_re, Complex.natCast_re, Complex.zero_re] at hre
  have hj : 0 ≤ (j : ℝ) := Nat.cast_nonneg j
  linarith
private lemma gammaSeq_ne_zero_of_re_pos (z : ℂ) (n : ℕ) (hn : n ≠ 0)
    (hz : 0 < z.re) :
    Complex.GammaSeq z n ≠ 0 := by
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  unfold Complex.GammaSeq
  exact div_ne_zero
    (mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl hnC))
      (by exact_mod_cast Nat.factorial_ne_zero n))
    (Finset.prod_ne_zero_iff.mpr fun j _ => add_nat_ne_zero_of_re_pos z hz j)
noncomputable def gammaSeqLogDeriv (z : ℂ) (n : ℕ) : ℂ :=
  Complex.log n - ∑ j ∈ Finset.range (n + 1), (z + j)⁻¹
def gammaSeqTrigamma (z : ℂ) (n : ℕ) : ℂ :=
  ∑ j ∈ Finset.range (n + 1), (z + j)⁻¹ ^ 2
lemma gammaSeqLogDeriv_add_one (z : ℂ) (n : ℕ) :
    gammaSeqLogDeriv (z + 1) n =
      gammaSeqLogDeriv z n + z⁻¹ - (z + (n + 1 : ℕ))⁻¹ := by
  have hsum :
      (∑ j ∈ Finset.range (n + 1), ((z + 1) + j)⁻¹) =
        (∑ j ∈ Finset.range (n + 1), (z + j)⁻¹) - z⁻¹ +
          (z + (n + 1 : ℕ))⁻¹ := by
    calc
      (∑ j ∈ Finset.range (n + 1), ((z + 1) + j)⁻¹) =
          (∑ j ∈ Finset.range n, ((z + 1) + j)⁻¹) +
            ((z + 1) + n)⁻¹ := Finset.sum_range_succ _ n
      _ = (∑ j ∈ Finset.range n, (z + (j + 1 : ℕ))⁻¹) +
            (z + (n + 1 : ℕ))⁻¹ := by
          congr 1
          · apply Finset.sum_congr rfl
            intro j hj
            apply congrArg Inv.inv
            push_cast
            ring
          · apply congrArg Inv.inv
            push_cast
            ring
      _ = (z⁻¹ + ∑ j ∈ Finset.range n, (z + (j + 1 : ℕ))⁻¹) - z⁻¹ +
            (z + (n + 1 : ℕ))⁻¹ := by ring
      _ = (∑ j ∈ Finset.range (n + 1), (z + j)⁻¹) - z⁻¹ +
            (z + (n + 1 : ℕ))⁻¹ := by
          rw [Finset.sum_range_succ']
          simp
  unfold gammaSeqLogDeriv
  rw [hsum]
  ring
lemma gammaSeqTrigamma_add_one (z : ℂ) (n : ℕ) :
    gammaSeqTrigamma (z + 1) n =
      gammaSeqTrigamma z n - z⁻¹ ^ 2 + (z + (n + 1 : ℕ))⁻¹ ^ 2 := by
  have hsum :
      (∑ j ∈ Finset.range (n + 1), (((z + 1) + j)⁻¹ ^ 2)) =
        (∑ j ∈ Finset.range (n + 1), ((z + j)⁻¹ ^ 2)) - z⁻¹ ^ 2 +
          (z + (n + 1 : ℕ))⁻¹ ^ 2 := by
    calc
      (∑ j ∈ Finset.range (n + 1), (((z + 1) + j)⁻¹ ^ 2)) =
          (∑ j ∈ Finset.range n, (((z + 1) + j)⁻¹ ^ 2)) +
            ((z + 1) + n)⁻¹ ^ 2 := Finset.sum_range_succ _ n
      _ = (∑ j ∈ Finset.range n, ((z + (j + 1 : ℕ))⁻¹ ^ 2)) +
            (z + (n + 1 : ℕ))⁻¹ ^ 2 := by
          congr 1
          · apply Finset.sum_congr rfl
            intro j hj
            apply congrArg (fun w : ℂ => w⁻¹ ^ 2)
            push_cast
            ring
          · apply congrArg (fun w : ℂ => w⁻¹ ^ 2)
            push_cast
            ring
      _ = (z⁻¹ ^ 2 + ∑ j ∈ Finset.range n, ((z + (j + 1 : ℕ))⁻¹ ^ 2)) -
            z⁻¹ ^ 2 + (z + (n + 1 : ℕ))⁻¹ ^ 2 := by ring
      _ = (∑ j ∈ Finset.range (n + 1), ((z + j)⁻¹ ^ 2)) - z⁻¹ ^ 2 +
            (z + (n + 1 : ℕ))⁻¹ ^ 2 := by
          rw [Finset.sum_range_succ']
          simp
  unfold gammaSeqTrigamma
  exact hsum
lemma hasDerivAt_gammaSeq (z : ℂ) (n : ℕ) (hn : n ≠ 0)
    (hz : ∀ j ∈ Finset.range (n + 1), z + j ≠ 0) :
    HasDerivAt (fun w => Complex.GammaSeq w n)
      (Complex.GammaSeq z n * gammaSeqLogDeriv z n) z := by
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hpow : (n : ℂ) ^ z ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hnC)
  have hfac : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hden : ∏ j ∈ Finset.range (n + 1), (z + j) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr hz
  have hdiffPow : DifferentiableAt ℂ (fun w : ℂ => (n : ℂ) ^ w) z :=
    differentiableAt_id.const_cpow (Or.inl hnC)
  have hdiffDen : DifferentiableAt ℂ
      (fun w : ℂ => ∏ j ∈ Finset.range (n + 1), (w + j)) z := by
    fun_prop
  have hdiff : DifferentiableAt ℂ (fun w => Complex.GammaSeq w n) z := by
    unfold Complex.GammaSeq
    exact (hdiffPow.mul_const (n.factorial : ℂ)).div hdiffDen hden
  have hnonzero : Complex.GammaSeq z n ≠ 0 := by
    unfold Complex.GammaSeq
    exact div_ne_zero (mul_ne_zero hpow hfac) hden
  have hlogPow : logDeriv (fun w : ℂ => (n : ℂ) ^ w) z = Complex.log n := by
    rw [logDeriv_apply, (hasStrictDerivAt_const_cpow (x := (n : ℂ))
      (y := z) (Or.inl hnC)).hasDerivAt.deriv]
    exact mul_div_cancel_left₀ _ hpow
  have hlogDen : logDeriv
      (fun w : ℂ => ∏ j ∈ Finset.range (n + 1), (w + j)) z =
        ∑ j ∈ Finset.range (n + 1), (z + j)⁻¹ := by
    have hprod := logDeriv_prod (s := Finset.range (n + 1))
      (f := fun (j : ℕ) (w : ℂ) => w + j) (x := z) hz (by
        intro j hj
        fun_prop)
    have hfun : (fun w : ℂ => ∏ j ∈ Finset.range (n + 1), (w + j)) =
        ∏ j ∈ Finset.range (n + 1), fun w : ℂ => w + j := by
      funext w
      simp
    rw [hfun, hprod]
    apply Finset.sum_congr rfl
    intro j hj
    rw [logDeriv_apply]
    simp only [deriv_add_const, deriv_id'', one_div]
  have hlog : logDeriv (fun w => Complex.GammaSeq w n) z =
      gammaSeqLogDeriv z n := by
    unfold Complex.GammaSeq gammaSeqLogDeriv
    change logDeriv
      ((fun w : ℂ => (n : ℂ) ^ w * (n.factorial : ℂ)) /
        (fun w : ℂ => ∏ j ∈ Finset.range (n + 1), (w + j))) z = _
    rw [logDeriv_div (f := fun w : ℂ => (n : ℂ) ^ w * (n.factorial : ℂ))
      (g := fun w : ℂ => ∏ j ∈ Finset.range (n + 1), (w + j)) z
      (mul_ne_zero hpow hfac) hden
      (hdiffPow.mul_const (n.factorial : ℂ)) hdiffDen,
      logDeriv_mul_const (f := fun w : ℂ => (n : ℂ) ^ w) z
        (n.factorial : ℂ) hfac,
      hlogPow, hlogDen]
  refine hdiff.hasDerivAt.congr_deriv ?_
  rw [← hlog, logDeriv_apply]
  field_simp
lemma logDeriv_gammaSeq (z : ℂ) (n : ℕ) (hn : n ≠ 0) (hz : 0 < z.re) :
    logDeriv (fun w => Complex.GammaSeq w n) z = gammaSeqLogDeriv z n := by
  rw [logDeriv_apply,
    (hasDerivAt_gammaSeq z n hn fun j _ => add_nat_ne_zero_of_re_pos z hz j).deriv]
  exact mul_div_cancel_left₀ _ (gammaSeq_ne_zero_of_re_pos z n hn hz)
lemma hasDerivAt_gammaSeqLogDeriv (z : ℂ) (n : ℕ)
    (hz : ∀ j ∈ Finset.range (n + 1), z + j ≠ 0) :
    HasDerivAt (fun w => gammaSeqLogDeriv w n)
      (gammaSeqTrigamma z n) z := by
  unfold gammaSeqLogDeriv gammaSeqTrigamma
  have hsum : HasDerivAt (fun w : ℂ =>
      ∑ j ∈ Finset.range (n + 1), (w + j)⁻¹)
      (∑ j ∈ Finset.range (n + 1), -((z + j)⁻¹ ^ 2)) z := by
    apply HasDerivAt.fun_sum
    intro j hj
    have hadd : HasDerivAt (fun w : ℂ => w + (j : ℂ)) 1 z :=
      (hasDerivAt_id z).add_const (j : ℂ)
    simpa only [Function.comp_def, inv_pow, mul_one] using
      (hasDerivAt_inv (hz j hj)).comp z hadd
  refine ((hasDerivAt_const z (Complex.log n)).sub hsum).congr_deriv ?_
  simp only [zero_sub, Finset.sum_neg_distrib, neg_neg]
theorem gammaSeqLogDeriv_tendstoLocallyUniformlyOn_strip
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    TendstoLocallyUniformlyOn (fun n z => gammaSeqLogDeriv z (n + 1))
      Complex.digamma atTop {z : ℂ | a < z.re ∧ z.re < b} := by
  let s : Set ℂ := {z | a < z.re ∧ z.re < b}
  have hs : IsOpen s := by
    change IsOpen ({z : ℂ | a < z.re} ∩ {z : ℂ | z.re < b})
    exact (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have hGammaUniform :
      TendstoUniformlyOn (fun n z => Complex.GammaSeq z (n + 1)) Complex.Gamma atTop s :=
    (gammaSeq_tendstoUniformlyOn_strip a b ha hb).mono fun _ hz => ⟨hz.1.le, hz.2.le⟩
  have hGammaLocal := hGammaUniform.tendstoLocallyUniformlyOn
  have hGammaSeqDiff : ∀ n : ℕ,
      DifferentiableOn ℂ (fun z => Complex.GammaSeq z (n + 1)) s := by
    intro n z hz
    have hzpos : 0 < z.re := ha.trans hz.1
    exact (hasDerivAt_gammaSeq z (n + 1) (Nat.add_one_ne_zero n)
      fun j _ => add_nat_ne_zero_of_re_pos z hzpos j).differentiableAt.differentiableWithinAt
  have hGammaDerivLocal := hGammaLocal.deriv
    (Filter.Eventually.of_forall hGammaSeqDiff) hs
  have hGammaCont : ContinuousOn Complex.Gamma s :=
    hGammaLocal.continuousOn <| Filter.Frequently.of_forall fun n =>
      (hGammaSeqDiff n).continuousOn
  have hGammaSeqDerivCont : ∀ n : ℕ,
      ContinuousOn (deriv (fun z => Complex.GammaSeq z (n + 1))) s := by
    intro n
    have hprodDiff : DifferentiableOn ℂ (fun z =>
        Complex.GammaSeq z (n + 1) * gammaSeqLogDeriv z (n + 1)) s := by
      intro z hz
      have hzpos : 0 < z.re := ha.trans hz.1
      exact ((hasDerivAt_gammaSeq z (n + 1) (Nat.add_one_ne_zero n)
        fun j _ => add_nat_ne_zero_of_re_pos z hzpos j).mul
          (hasDerivAt_gammaSeqLogDeriv z (n + 1)
            fun j _ => add_nat_ne_zero_of_re_pos z hzpos j)).differentiableAt.differentiableWithinAt
    refine hprodDiff.continuousOn.congr fun z hz => ?_
    have hzpos : 0 < z.re := ha.trans hz.1
    exact (hasDerivAt_gammaSeq z (n + 1) (Nat.add_one_ne_zero n)
      fun j _ => add_nat_ne_zero_of_re_pos z hzpos j).deriv
  have hGammaDerivCont : ContinuousOn (deriv Complex.Gamma) s :=
    hGammaDerivLocal.continuousOn <| Filter.Frequently.of_forall fun n => by
      simpa only [Function.comp_apply] using hGammaSeqDerivCont n
  have hquot := hGammaDerivLocal.div₀ hGammaLocal hGammaDerivCont hGammaCont
    (fun z hz => Complex.Gamma_ne_zero_of_re_pos (ha.trans hz.1))
  have hfinite : TendstoLocallyUniformlyOn
      (fun n z => gammaSeqLogDeriv z (n + 1))
      (deriv Complex.Gamma / Complex.Gamma) atTop s := by
    apply hquot.congr
    intro n z hz
    change deriv (fun w => Complex.GammaSeq w (n + 1)) z /
        Complex.GammaSeq z (n + 1) = gammaSeqLogDeriv z (n + 1)
    rw [← logDeriv_apply,
      logDeriv_gammaSeq z (n + 1) (Nat.add_one_ne_zero n) (ha.trans hz.1)]
  exact hfinite.congr_right fun z _ => by
    rw [Pi.div_apply, Complex.digamma_def, logDeriv_apply]
theorem gammaSeqTrigamma_tendstoLocallyUniformlyOn_strip
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    TendstoLocallyUniformlyOn (fun n z => gammaSeqTrigamma z (n + 1))
      (deriv Complex.digamma) atTop {z : ℂ | a < z.re ∧ z.re < b} := by
  let s : Set ℂ := {z | a < z.re ∧ z.re < b}
  have hs : IsOpen s := by
    change IsOpen ({z : ℂ | a < z.re} ∩ {z : ℂ | z.re < b})
    exact (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have hdiff : ∀ᶠ n : ℕ in atTop,
      DifferentiableOn ℂ (fun z => gammaSeqLogDeriv z (n + 1)) s := by
    apply Filter.Eventually.of_forall
    intro n z hz
    have h := hasDerivAt_gammaSeqLogDeriv z (n + 1)
      fun j _ => add_nat_ne_zero_of_re_pos z (ha.trans hz.1) j
    exact h.differentiableAt.differentiableWithinAt
  have hderiv :=
    (gammaSeqLogDeriv_tendstoLocallyUniformlyOn_strip a b ha hb).deriv hdiff hs
  apply hderiv.congr
  intro n z hz
  simp only [Function.comp_apply]
  exact (hasDerivAt_gammaSeqLogDeriv z (n + 1)
    fun j _ => add_nat_ne_zero_of_re_pos z (ha.trans hz.1) j).deriv
theorem tendsto_gammaSeqLogDeriv (z : ℂ) (hz : 0 < z.re) :
    Tendsto (fun n : ℕ => gammaSeqLogDeriv z (n + 1)) atTop
      (nhds (Complex.digamma z)) := by
  let a : ℝ := z.re / 2
  let b : ℝ := z.re + 1
  have ha : 0 < a := by
    dsimp [a]
    linarith
  have hb : 0 < b := by
    dsimp [b]
    linarith
  have hzs : z ∈ {w : ℂ | a < w.re ∧ w.re < b} := by
    change a < z.re ∧ z.re < b
    dsimp [a, b]
    constructor <;> linarith
  exact (gammaSeqLogDeriv_tendstoLocallyUniformlyOn_strip a b ha hb).tendsto_at hzs
theorem tendsto_gammaSeqTrigamma (z : ℂ) (hz : 0 < z.re) :
    Tendsto (fun n : ℕ => gammaSeqTrigamma z (n + 1)) atTop
      (nhds (deriv Complex.digamma z)) := by
  let a : ℝ := z.re / 2
  let b : ℝ := z.re + 1
  have ha : 0 < a := by
    dsimp [a]
    linarith
  have hb : 0 < b := by
    dsimp [b]
    linarith
  have hzs : z ∈ {w : ℂ | a < w.re ∧ w.re < b} := by
    change a < z.re ∧ z.re < b
    dsimp [a, b]
    constructor <;> linarith
  exact (gammaSeqTrigamma_tendstoLocallyUniformlyOn_strip a b ha hb).tendsto_at hzs
theorem hasSum_trigamma_series (z : ℂ) (hz : 0 < z.re) :
    HasSum (fun n : ℕ => (z + n)⁻¹ ^ 2) (deriv Complex.digamma z) := by
  have hbound := (Real.summable_one_div_nat_add_rpow z.re 2).mpr (by norm_num)
  have hsum : Summable (fun n : ℕ => (z + n)⁻¹ ^ 2) := by
    apply hbound.of_norm_bounded
    intro n
    have hn : 0 < (n : ℝ) + z.re := by positivity
    rw [norm_pow, norm_inv, Real.rpow_two, abs_of_pos hn, one_div, ← inv_pow]
    gcongr
    simpa [add_comm] using Complex.re_le_norm (z + n)
  rw [hsum.hasSum_iff_tendsto_nat]
  apply (tendsto_add_atTop_iff_nat 2).mp
  simpa only [gammaSeqTrigamma, Nat.add_assoc] using tendsto_gammaSeqTrigamma z hz
theorem deriv_digamma_add_one_of_re_pos (z : ℂ) (hz : 0 < z.re) :
    deriv Complex.digamma (z + 1) = deriv Complex.digamma z - z⁻¹ ^ 2 := by
  have ht := (hasSum_nat_add_iff' 1).mpr (hasSum_trigamma_series z hz)
  have hs := hasSum_trigamma_series (z + 1) (by simp; linarith)
  apply hs.unique
  simpa [Nat.cast_add, add_assoc, add_comm, add_left_comm] using ht
private lemma tendsto_inv_add_nat (z : ℂ) :
    Tendsto (fun n : ℕ => (z + (n : ℂ))⁻¹) atTop (nhds 0) := by
  apply tendsto_inv₀_cobounded.comp
  exact (tendsto_const_add_cobounded z).comp tendsto_natCast_atTop_cobounded
private lemma tendsto_gammaSeqLogDeriv_of_add_one (z : ℂ)
    (hz : ∀ m : ℕ, z ≠ -m)
    (h : Tendsto (fun n : ℕ => gammaSeqLogDeriv (z + 1) (n + 1)) atTop
      (nhds (Complex.digamma (z + 1)))) :
    Tendsto (fun n : ℕ => gammaSeqLogDeriv z (n + 1)) atTop
      (nhds (Complex.digamma z)) := by
  have hend : Tendsto (fun n : ℕ => (z + ((n + 2 : ℕ) : ℂ))⁻¹) atTop (nhds 0) := by
    simpa [Function.comp_def, Nat.cast_add] using
      (tendsto_inv_add_nat z).comp (tendsto_add_atTop_nat 2)
  have hrec := h.sub_const z⁻¹ |>.add hend
  convert hrec using 1
  · ext n
    rw [gammaSeqLogDeriv_add_one z (n + 1)]
    simp only [Nat.cast_add, Nat.cast_one]
    ring
  · rw [Complex.digamma_apply_add_one z hz]
    ring_nf
theorem tendsto_gammaSeqLogDeriv_of_im_ne_zero (z : ℂ) (hz : z.im ≠ 0) :
    Tendsto (fun n : ℕ => gammaSeqLogDeriv z (n + 1)) atTop
      (nhds (Complex.digamma z)) := by
  obtain ⟨k : ℕ, hk⟩ := exists_nat_gt (-z.re)
  have hbase : Tendsto
      (fun n : ℕ => gammaSeqLogDeriv (z + k) (n + 1)) atTop
      (nhds (Complex.digamma (z + k))) := by
    apply tendsto_gammaSeqLogDeriv
    simp only [Complex.add_re, Complex.natCast_re]
    linarith
  have hshift : ∀ k : ℕ,
      Tendsto (fun n : ℕ => gammaSeqLogDeriv (z + k) (n + 1)) atTop
          (nhds (Complex.digamma (z + k))) →
        Tendsto (fun n : ℕ => gammaSeqLogDeriv z (n + 1)) atTop
          (nhds (Complex.digamma z)) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
        intro hj
        apply ih
        apply tendsto_gammaSeqLogDeriv_of_add_one (z + j)
        · intro m hm
          have him := congrArg Complex.im hm
          simp only [Complex.add_im, Complex.natCast_im, add_zero, neg_im, Complex.natCast_im,
            neg_zero] at him
          exact hz him
        · convert hj using 1 <;> push_cast <;> ring_nf
  exact hshift k hbase
private lemma digamma_add_nat_of_im_ne_zero (z : ℂ) (hz : z.im ≠ 0) (k : ℕ) :
    Complex.digamma (z + k) = Complex.digamma z +
      ∑ j ∈ Finset.range k, (z + j)⁻¹ := by
  apply Complex.digamma_apply_add_nat
  intro m hm
  exact hz (by simpa using congrArg Complex.im hm)
private lemma continuousAt_digamma_of_re_pos (z : ℂ) (hz : 0 < z.re) :
    ContinuousAt Complex.digamma z := by
  let a : ℝ := z.re / 2
  let b : ℝ := z.re + 1
  let s : Set ℂ := {w | a < w.re ∧ w.re < b}
  have ha : 0 < a := by dsimp [a]; linarith
  have hb : 0 < b := by dsimp [b]; linarith
  have hs : IsOpen s := by
    change IsOpen ({w : ℂ | a < w.re} ∩ {w : ℂ | w.re < b})
    exact (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have hzs : z ∈ s := by
    change a < z.re ∧ z.re < b
    dsimp [a, b]
    constructor <;> linarith
  have hcont : ContinuousOn Complex.digamma s :=
    (gammaSeqLogDeriv_tendstoLocallyUniformlyOn_strip a b ha hb).continuousOn <|
      Filter.Frequently.of_forall fun n => by
        intro w hw
        have hwpos : 0 < w.re := ha.trans hw.1
        exact (hasDerivAt_gammaSeqLogDeriv w (n + 1) fun j _ hzero => by
          have hre := congrArg Complex.re hzero
          simp only [Complex.add_re, Complex.natCast_re, Complex.zero_re] at hre
          have hj : 0 ≤ (j : ℝ) := Nat.cast_nonneg j
          linarith).continuousAt.continuousWithinAt
  exact hcont.continuousAt (hs.mem_nhds hzs)
theorem analyticAt_digamma_of_re_pos (z : ℂ) (hz : 0 < z.re) :
    AnalyticAt ℂ Complex.digamma z :=
  (Complex.meromorphic_digamma z).analyticAt (continuousAt_digamma_of_re_pos z hz)
private lemma continuousAt_digamma_of_im_ne_zero (z : ℂ) (hz : z.im ≠ 0) :
    ContinuousAt Complex.digamma z := by
  obtain ⟨k : ℕ, hk⟩ := exists_nat_gt (-z.re)
  have hzk : 0 < (z + k).re := by
    simp only [Complex.add_re, Complex.natCast_re]
    linarith
  have hcomp : ContinuousAt (fun w : ℂ => Complex.digamma (w + k)) z := by
    have h := ContinuousAt.comp (f := fun w : ℂ => w + (k : ℂ))
      (g := Complex.digamma) (continuousAt_digamma_of_re_pos (z + k) hzk)
      (continuousAt_id.add_const (k : ℂ))
    change ContinuousAt (fun w : ℂ => Complex.digamma (w + k)) z at h
    exact h
  have hsum : ContinuousAt (fun w : ℂ => ∑ j ∈ Finset.range k, (w + j)⁻¹) z := by
    have hdiff : DifferentiableAt ℂ
        (fun w : ℂ => ∑ j ∈ Finset.range k, (w + j)⁻¹) z := by
      apply DifferentiableAt.fun_sum
      intro j hj
      apply HasDerivAt.differentiableAt
      exact (hasDerivAt_inv fun hzero => by
        change z + (j : ℂ) = 0 at hzero
        have him := congrArg Complex.im hzero
        simp only [Complex.add_im, Complex.natCast_im, add_zero, Complex.zero_im] at him
        exact hz him).comp z ((hasDerivAt_id z).add_const (j : ℂ))
    exact hdiff.continuousAt
  apply (hcomp.sub hsum).congr_of_eventuallyEq
  filter_upwards [(isOpen_ne_fun Complex.continuous_im continuous_const).mem_nhds hz] with w hw
  change Complex.digamma w = Complex.digamma (w + k) -
    ∑ j ∈ Finset.range k, (w + j)⁻¹
  rw [digamma_add_nat_of_im_ne_zero w hw k]
  ring
private lemma differentiableAt_digamma_of_im_ne_zero (z : ℂ) (hz : z.im ≠ 0) :
    DifferentiableAt ℂ Complex.digamma z :=
  (Complex.meromorphic_digamma z).analyticAt
    (continuousAt_digamma_of_im_ne_zero z hz) |>.differentiableAt
private lemma deriv_digamma_add_one_of_im_ne_zero (z : ℂ) (hz : z.im ≠ 0) :
    deriv Complex.digamma (z + 1) = deriv Complex.digamma z - z⁻¹ ^ 2 := by
  have hne : z ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    simp only [Complex.zero_im] at him
    exact hz him
  have hleft := (differentiableAt_digamma_of_im_ne_zero (z + 1)
    (by simpa using hz)).hasDerivAt.comp z ((hasDerivAt_id z).add_const 1)
  have hright := (differentiableAt_digamma_of_im_ne_zero z hz).hasDerivAt.add
    (hasDerivAt_inv hne)
  have heq : (Complex.digamma ∘ fun w : ℂ => id w + 1) =ᶠ[nhds z]
      Complex.digamma + fun w : ℂ => w⁻¹ := by
    filter_upwards [(isOpen_ne_fun Complex.continuous_im continuous_const).mem_nhds hz] with w hw
    change Complex.digamma (w + 1) = Complex.digamma w + w⁻¹
    apply Complex.digamma_apply_add_one
    intro m hm
    have him := congrArg Complex.im hm
    simp only [neg_im, Complex.natCast_im, neg_zero] at him
    exact hw him
  have hder := hleft.unique (hright.congr_of_eventuallyEq heq)
  simpa only [mul_one, inv_pow, sub_eq_add_neg] using hder
private lemma tendsto_gammaSeqTrigamma_of_add_one (z : ℂ) (hz : z.im ≠ 0)
    (h : Tendsto (fun n : ℕ => gammaSeqTrigamma (z + 1) (n + 1)) atTop
      (nhds (deriv Complex.digamma (z + 1)))) :
    Tendsto (fun n : ℕ => gammaSeqTrigamma z (n + 1)) atTop
      (nhds (deriv Complex.digamma z)) := by
  have hend : Tendsto (fun n : ℕ => (z + ((n + 2 : ℕ) : ℂ))⁻¹ ^ 2) atTop (nhds 0) := by
    simpa using (show Tendsto (fun n : ℕ => (z + ((n + 2 : ℕ) : ℂ))⁻¹) atTop
        (nhds 0) by
      simpa [Function.comp_def, Nat.cast_add] using
        (tendsto_inv_add_nat z).comp (tendsto_add_atTop_nat 2)).pow 2
  have hrec := h.add_const (z⁻¹ ^ 2) |>.sub hend
  convert hrec using 1
  · ext n
    rw [gammaSeqTrigamma_add_one z (n + 1)]
    simp only [Nat.cast_add, Nat.cast_one]
    ring
  · rw [deriv_digamma_add_one_of_im_ne_zero z hz]
    ring_nf
theorem tendsto_gammaSeqTrigamma_of_im_ne_zero (z : ℂ) (hz : z.im ≠ 0) :
    Tendsto (fun n : ℕ => gammaSeqTrigamma z (n + 1)) atTop
      (nhds (deriv Complex.digamma z)) := by
  obtain ⟨k : ℕ, hk⟩ := exists_nat_gt (-z.re)
  have hbase : Tendsto
      (fun n : ℕ => gammaSeqTrigamma (z + k) (n + 1)) atTop
      (nhds (deriv Complex.digamma (z + k))) := by
    apply tendsto_gammaSeqTrigamma
    simp only [Complex.add_re, Complex.natCast_re]
    linarith
  have hshift : ∀ k : ℕ,
      Tendsto (fun n : ℕ => gammaSeqTrigamma (z + k) (n + 1)) atTop
          (nhds (deriv Complex.digamma (z + k))) →
        Tendsto (fun n : ℕ => gammaSeqTrigamma z (n + 1)) atTop
          (nhds (deriv Complex.digamma z)) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
        intro hj
        apply ih
        apply tendsto_gammaSeqTrigamma_of_add_one (z + j)
        · simpa using hz
        · convert hj using 1 <;> push_cast <;> ring_nf
  exact hshift k hbase
theorem tendsto_gammaSeqLogDeriv_of_mem_slitPlane (z : ℂ) (hz : z ∈ Complex.slitPlane) :
    Tendsto (fun n : ℕ => gammaSeqLogDeriv z (n + 1)) atTop
      (nhds (Complex.digamma z)) := by
  rcases hz with hz | hz
  · exact tendsto_gammaSeqLogDeriv z hz
  · exact tendsto_gammaSeqLogDeriv_of_im_ne_zero z hz
theorem tendsto_gammaSeqTrigamma_of_mem_slitPlane (z : ℂ) (hz : z ∈ Complex.slitPlane) :
    Tendsto (fun n : ℕ => gammaSeqTrigamma z (n + 1)) atTop
      (nhds (deriv Complex.digamma z)) := by
  rcases hz with hz | hz
  · exact tendsto_gammaSeqTrigamma z hz
  · exact tendsto_gammaSeqTrigamma_of_im_ne_zero z hz
theorem analyticAt_digamma_of_mem_slitPlane (z : ℂ) (hz : z ∈ Complex.slitPlane) :
    AnalyticAt ℂ Complex.digamma z := by
  rcases hz with hz | hz
  · exact analyticAt_digamma_of_re_pos z hz
  · exact (Complex.meromorphic_digamma z).analyticAt
      (continuousAt_digamma_of_im_ne_zero z hz)
end SIC
end
end
