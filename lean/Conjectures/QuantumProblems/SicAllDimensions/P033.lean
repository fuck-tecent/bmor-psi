import Conjectures.QuantumProblems.SicAllDimensions.P007
import Conjectures.QuantumProblems.SicAllDimensions.P010
import Conjectures.QuantumProblems.SicAllDimensions.P011
import Conjectures.QuantumProblems.SicAllDimensions.P012
import Conjectures.QuantumProblems.SicAllDimensions.P016
import Conjectures.QuantumProblems.SicAllDimensions.P024
import Conjectures.QuantumProblems.SicAllDimensions.P031
import Conjectures.QuantumProblems.SicAllDimensions.P032

/- Upstream marozols SIC-existence commit 91e3a438beb8dd4f580fd56195479981f0db49bd Apache-2.0 -/

section
noncomputable section
open Complex Real Filter Set MeasureTheory
open scoped Topology MatrixGroups
namespace SIC
private def fiveTermCorrectedIntegralSumUHP
    (γ : SL(2, ℤ)) (ℓ p : ℤ) (y τ : ℂ)
    (x : FiveTermIndex γ → ℝ)
    (F : FiveTermIndex γ → Finset (ℤ × ℕ)) (w : ℂ) : ℂ :=
  fiveTermIntegralSumUHP γ ℓ p y τ x w -
    2 * π * I * fiveTermResidueSumUHP γ ℓ p w y τ F
private theorem differentiableOn_fiveTermIntegralSumUHP
    (γ : SL(2, ℤ)) (hc : 0 < γ 1 0) (ℓ p : ℤ) (y τ : ℂ)
    (hτ : 0 < τ.im) (he : 0 < (fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ).re)
    (x : FiveTermIndex γ → ℝ)
    (hxP : ∀ m : FiveTermIndex γ,
      ∀ u ∈ faddeevModularUHPPoles γ (((m : ℕ) : ℤ) + 1) τ, u.re ≠ x m)
    (hxL : ∀ m : FiveTermIndex γ, (-((((m : ℕ) : ℤ) + p : ℤ) : ℝ) *
      (fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ).re - 1) /
      (γ 1 0 : ℝ) - y.re < x m) :
    DifferentiableOn ℂ (fiveTermIntegralSumUHP γ ℓ p y τ x)
      (fiveTermParameterStrip γ ℓ p y τ) := by
  unfold fiveTermIntegralSumUHP
  apply DifferentiableOn.fun_sum
  intro m _
  exact (differentiableOn_integral_fiveTermKernelUHP_of_regular γ hc ℓ p
    ((m : ℕ) : ℤ) y τ hτ he (x m) (hxP m) (hxL m)).const_mul I
private theorem differentiableOn_correctedIntegralSum
    (γ : SL(2, ℤ)) (hc : 0 < γ 1 0) (ℓ p : ℤ) (y τ : ℂ)
    (hτ : 0 < τ.im) (he : 0 < (fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ).re)
    (x : FiveTermIndex γ → ℝ)
    (hxP : ∀ m : FiveTermIndex γ,
      ∀ u ∈ faddeevModularUHPPoles γ (((m : ℕ) : ℤ) + 1) τ, u.re ≠ x m)
    (hxL : ∀ m : FiveTermIndex γ, (-((((m : ℕ) : ℤ) + p : ℤ) : ℝ) *
      (fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ).re - 1) /
      (γ 1 0 : ℝ) - y.re < x m)
    (F : FiveTermIndex γ → Finset (ℤ × ℕ)) :
    DifferentiableOn ℂ (fiveTermCorrectedIntegralSumUHP γ ℓ p y τ x F)
      (fiveTermParameterStrip γ ℓ p y τ) := by
  change DifferentiableOn ℂ (fun w => fiveTermIntegralSumUHP γ ℓ p y τ x w -
    2 * π * I * fiveTermResidueSumUHP γ ℓ p w y τ F) _
  exact (differentiableOn_fiveTermIntegralSumUHP γ hc ℓ p y τ hτ he x hxP hxL).sub
    ((differentiable_fiveTermResidueSumUHP γ ℓ p y τ F).differentiableOn.const_mul _)
private theorem closedForm_eventuallyEq_correctedIntegralSum
    (γ : SL(2, ℤ)) (hc : 0 < γ 1 0) (ℓ p : ℤ) (v y τ : ℂ)
    (hτ : 0 < τ.im) (he : 0 < (fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ).re)
    (hvStrip : v ∈ fiveTermParameterStrip γ ℓ p y τ)
    (hu : 0 < ((ℓ : ℂ) * τ + v).im)
    (hv : 0 < ((y + v) / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ).im)
    (ha : qPochhammer ((p : ℂ) * τ + y) τ ≠ 0)
    (x : FiveTermIndex γ → ℝ)
    (hxP : ∀ m : FiveTermIndex γ,
      ∀ u ∈ faddeevModularUHPPoles γ (((m : ℕ) : ℤ) + 1) τ, u.re ≠ x m)
    (hxL : ∀ m : FiveTermIndex γ, (-((((m : ℕ) : ℤ) + p : ℤ) : ℝ) *
      (fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ).re - 1) /
      (γ 1 0 : ℝ) - y.re < x m)
    (F : FiveTermIndex γ → Finset (ℤ × ℕ))
    (hF : ∀ (m : FiveTermIndex γ) (kj : ℤ × ℕ), kj ∈ F m ↔
      0 ≤ faddeevModularUHPIndex γ ((m : ℕ) : ℤ) kj.1 kj.2 ∧
        (faddeevModularUHPPole γ τ kj.1 kj.2).re < x m) :
    fiveTermClosedFormUHP γ ℓ p y τ =ᶠ[𝓝 v]
      fiveTermCorrectedIntegralSumUHP γ ℓ p y τ x F := by
  have hOpenU := isOpen_fiveTermParameterStrip γ ℓ p y τ
  have hOpenu : IsOpen {z : ℂ | 0 < ((ℓ : ℂ) * τ + z).im} :=
    isOpen_lt (by fun_prop) (by fun_prop)
  have hOpenv : IsOpen {z : ℂ |
      0 < ((y + z) / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ).im} :=
    isOpen_lt (by fun_prop) (by fun_prop)
  filter_upwards [hOpenU.mem_nhds hvStrip, hOpenu.mem_nhds hu,
    hOpenv.mem_nhds hv] with z hzStrip hzu hzv
  obtain ⟨hLam, hMu⟩ := (mem_fiveTermParameterStrip γ ℓ p y τ z).mp hzStrip
  have hres : fiveTermIntegralSumUHP γ ℓ p y τ x z =
      fiveTermClosedFormUHP γ ℓ p y τ z +
        2 * π * I * fiveTermResidueSumUHP γ ℓ p z y τ F := by
    simpa only [fiveTermIntegralSumUHP_def, fiveTermClosedFormUHP] using
      sum_integral_fiveTermKernelUHP_of_im_pos_of_crossed γ hc ℓ p z y τ
        hτ he hLam hMu hzu hzv ha x hxP hxL F hF
  change fiveTermClosedFormUHP γ ℓ p y τ z =
    fiveTermIntegralSumUHP γ ℓ p y τ x z -
      2 * π * I * fiveTermResidueSumUHP γ ℓ p z y τ F
  rw [hres]
  ring
theorem sum_integral_fiveTermKernelUHP_of_crossed
    (γ : SL(2, ℤ)) (hc : 0 < γ 1 0) (ℓ p : ℤ) (w y τ : ℂ)
    (hτ : 0 < τ.im)
    (he : 0 < (fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ).re)
    (hLam : 0 < ((((γ 1 0 : ℤ) : ℂ) * w /
      fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ + ℓ)).re)
    (hMu : ((((γ 1 0 : ℤ) : ℂ) * (w + y) /
      fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ + ℓ + p - 1)).re < 0)
    (ha : qPochhammer ((p : ℂ) * τ + y) τ ≠ 0)
    (x : FiveTermIndex γ → ℝ)
    (hxP : ∀ m : FiveTermIndex γ,
      ∀ u ∈ faddeevModularUHPPoles γ (((m : ℕ) : ℤ) + 1) τ, u.re ≠ x m)
    (hxL : ∀ m : FiveTermIndex γ, (-((((m : ℕ) : ℤ) + p : ℤ) : ℝ) *
      (fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ).re - 1) /
      (γ 1 0 : ℝ) - y.re < x m)
    (F : FiveTermIndex γ → Finset (ℤ × ℕ))
    (hF : ∀ (m : FiveTermIndex γ) (kj : ℤ × ℕ), kj ∈ F m ↔
      0 ≤ faddeevModularUHPIndex γ ((m : ℕ) : ℤ) kj.1 kj.2 ∧
        (faddeevModularUHPPole γ τ kj.1 kj.2).re < x m) :
    (∑ m : FiveTermIndex γ, I * (∫ t : ℝ,
      fiveTermKernelUHP γ ℓ p w y τ ((m : ℕ) : ℤ) ((x m : ℂ) + t * I))) =
      fiveTermClosedFormUHPContinued γ ℓ p y τ w +
        2 * π * I * fiveTermResidueSumUHP γ ℓ p w y τ F := by
  let U := fiveTermParameterStrip γ ℓ p y τ
  have hw : w ∈ U := (mem_fiveTermParameterStrip γ ℓ p y τ w).mpr ⟨hLam, hMu⟩
  obtain ⟨v, hvU, hu, hv⟩ :=
    exists_mem_fiveTermParameterStrip_im_pos γ ℓ p y τ w he hw
  have hL : DifferentiableOn ℂ
      (fiveTermCorrectedIntegralSumUHP γ ℓ p y τ x F) U :=
    differentiableOn_correctedIntegralSum γ hc ℓ p y τ
      hτ he x hxP hxL F
  have hR : MeromorphicOn (fiveTermClosedFormUHP γ ℓ p y τ) U :=
    (meromorphic_fiveTermClosedFormUHP γ ℓ p y τ hτ).meromorphicOn
  have hlocal : fiveTermClosedFormUHP γ ℓ p y τ =ᶠ[𝓝[≠] v]
      fiveTermCorrectedIntegralSumUHP γ ℓ p y τ x F :=
    (closedForm_eventuallyEq_correctedIntegralSum γ hc ℓ p v y τ
      hτ he hvU hu hv ha x hxP hxL F hF).filter_mono nhdsWithin_le_nhds
  have hgerm := SIC.MeromorphicOn.eventuallyEq_nhdsNE_of_isPreconnected hR
    (hL.analyticOnNhd (isOpen_fiveTermParameterStrip γ ℓ p y τ)).meromorphicOn
    (convex_fiveTermParameterStrip γ ℓ p y τ).isPreconnected hvU hw hlocal
  have hvalue := fiveTermClosedFormUHPContinued_eq_of_nhdsNE
    γ ℓ p y τ w (hL.analyticAt
      ((isOpen_fiveTermParameterStrip γ ℓ p y τ).mem_nhds hw)) hgerm
  rw [hvalue, fiveTermCorrectedIntegralSumUHP, fiveTermIntegralSumUHP_def]
  ring
private theorem eventually_fiveTerm_crossedPolesStable
    (γ : SL(2, ℤ)) (hc : 0 < γ 1 0) (τ₀ : ℝ)
    (he : 0 < (fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) (τ₀ : ℂ)).re)
    (x : FiveTermIndex γ → ℝ)
    (hxP : ∀ m : FiveTermIndex γ, ¬ IsPeriodLatticePoint τ₀ (x m : ℂ)) :
    ∀ᶠ τ : ℂ in 𝓝[{τ : ℂ | 0 < τ.im}] (τ₀ : ℂ),
      ∀ m : FiveTermIndex γ, ∀ kj : ℤ × ℕ,
        0 ≤ faddeevModularUHPIndex γ ((m : ℕ) : ℤ) kj.1 kj.2 →
          (faddeevModularUHPPole γ τ kj.1 kj.2).re ≠ x m ∧
            ((faddeevModularUHPPole γ τ kj.1 kj.2).re < x m ↔
              (faddeevModularUHPPole γ (τ₀ : ℂ) kj.1 kj.2).re < x m) := by
  have hε : fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) (τ₀ : ℂ) ≠ 0 :=
    Complex.ne_zero_of_re_pos he
  have hx (m : FiveTermIndex γ) (kj : ℤ × ℕ) :
      (faddeevModularUHPPole γ (τ₀ : ℂ) kj.1 kj.2).re ≠ x m :=
    re_faddeevModularUHPPole_ofReal_ne γ τ₀ hε (x m) (hxP m) kj.1 kj.2
  apply Filter.eventually_all.mpr
  intro m
  exact Filter.Eventually.filter_mono nhdsWithin_le_nhds
    (eventually_fiveTermPoles_re_lt_iff γ hc ((m : ℕ) : ℤ) (τ₀ : ℂ)
      he (x m) (fun kj _ => hx m kj))
private theorem eventually_fiveTerm_crossedConditions
    (γ : SL(2, ℤ)) (hc : 0 < γ 1 0) (ℓ p : ℤ) (w : ℂ) (y τ₀ : ℝ)
    (he : 0 < (fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) (τ₀ : ℂ)).re)
    (hw : w ∈ fiveTermParameterStrip γ ℓ p y τ₀)
    (x : FiveTermIndex γ → ℝ)
    (hxP : ∀ m : FiveTermIndex γ, ¬ IsPeriodLatticePoint τ₀ (x m : ℂ))
    (hxL : ∀ m : FiveTermIndex γ, (-((((m : ℕ) : ℤ) + p : ℤ) : ℝ) *
      (fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) (τ₀ : ℂ)).re - 1) / (γ 1 0 : ℝ) - y < x m) :
    ∀ᶠ τ : ℂ in 𝓝[{τ : ℂ | 0 < τ.im}] (τ₀ : ℂ),
      0 < τ.im ∧ 0 < (fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ).re ∧
        w ∈ fiveTermParameterStrip γ ℓ p y τ ∧
        (∀ m : FiveTermIndex γ, (-((((m : ℕ) : ℤ) + p : ℤ) : ℝ) *
          (fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ).re - 1) /
          (γ 1 0 : ℝ) - (y : ℂ).re < x m) ∧
        (∀ m : FiveTermIndex γ, ∀ kj : ℤ × ℕ,
          0 ≤ faddeevModularUHPIndex γ ((m : ℕ) : ℤ) kj.1 kj.2 →
            (faddeevModularUHPPole γ τ kj.1 kj.2).re ≠ x m ∧
              ((faddeevModularUHPPole γ τ kj.1 kj.2).re < x m ↔
                (faddeevModularUHPPole γ (τ₀ : ℂ) kj.1 kj.2).re < x m)) := by
  have hε : fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) (τ₀ : ℂ) ≠ 0 :=
    Complex.ne_zero_of_re_pos he
  have hDen : ∀ᶠ τ : ℂ in 𝓝 (τ₀ : ℂ),
      0 < (fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ).re :=
    ((Complex.continuous_re.continuousAt.tendsto.comp
      (fltDenominator_tendsto (γ : (Matrix (Fin 2) (Fin 2) ℤ)) tendsto_id)).eventually_const_lt he)
  have hBounds : ∀ᶠ τ : ℂ in 𝓝 (τ₀ : ℂ),
      ∀ m : FiveTermIndex γ, (-((((m : ℕ) : ℤ) + p : ℤ) : ℝ) *
        (fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ).re - 1) /
        (γ 1 0 : ℝ) - (y : ℂ).re < x m := by
    apply Filter.eventually_all.mpr
    intro m
    exact eventually_fiveTerm_leftBound_lt γ ((m : ℕ) : ℤ) p
      (y : ℂ) (τ₀ : ℂ) (x m) (by simpa using hxL m)
  filter_upwards [self_mem_nhdsWithin,
    Filter.Eventually.filter_mono nhdsWithin_le_nhds hDen,
    Filter.Eventually.filter_mono nhdsWithin_le_nhds
      (eventually_mem_fiveTermParameterStrip γ ℓ p y w τ₀ hε hw),
    Filter.Eventually.filter_mono nhdsWithin_le_nhds hBounds,
    eventually_fiveTerm_crossedPolesStable γ hc τ₀ he x hxP]
    with τ hτ hDen hStrip hBounds hPoles
  exact ⟨hτ, hDen, hStrip, hBounds, hPoles⟩
private theorem eventually_fiveTerm_squareResidueTerms
    (γ : SL(2, ℤ)) (hc : 0 < γ 1 0) (ℓ p : ℤ) (w : ℂ) (y τ₀ : ℝ)
    (hτ₀ : Irrational τ₀) (he : 0 < (fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) (τ₀ : ℂ)).re)
    (hy : ¬ IsPeriodLatticePoint τ₀ (y : ℂ))
    (F : FiveTermIndex γ → Finset (ℤ × ℕ))
    (hN : ∀ (m : FiveTermIndex γ) (kj : ℤ × ℕ), kj ∈ F m →
      0 ≤ faddeevModularUHPIndex γ ((m : ℕ) : ℤ) kj.1 kj.2) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ᶠ τ : ℂ in 𝓝[{τ : ℂ | 0 < τ.im}] (τ₀ : ℂ),
      ∀ m : FiveTermIndex γ, ∀ kj ∈ F m,
        rectBoundaryIntegral (fiveTermKernelUHP γ ℓ p w y τ ((m : ℕ) : ℤ))
            (faddeevModularUHPPole γ (τ₀ : ℂ) kj.1 kj.2 - (r + r * I))
            (faddeevModularUHPPole γ (τ₀ : ℂ) kj.1 kj.2 + (r + r * I)) =
          2 * π * I * fiveTermResidueUHP γ ℓ p w y τ
            (faddeevModularUHPIndex γ ((m : ℕ) : ℤ) kj.1 kj.2) kj.2 := by
  have hEach (m : FiveTermIndex γ) (kj : ℤ × ℕ) (hkj : kj ∈ F m) :=
    eventually_rectBoundaryIntegral_fiveTermKernelUHP γ hc ℓ p
      ((m : ℕ) : ℤ) w y τ₀ hτ₀ he hy kj.1 kj.2 (hN m kj hkj)
  have hr : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ m : FiveTermIndex γ, ∀ kj ∈ F m,
      ∀ᶠ τ : ℂ in 𝓝[{τ : ℂ | 0 < τ.im}] (τ₀ : ℂ),
        rectBoundaryIntegral (fiveTermKernelUHP γ ℓ p w y τ ((m : ℕ) : ℤ))
            (faddeevModularUHPPole γ (τ₀ : ℂ) kj.1 kj.2 - (r + r * I))
            (faddeevModularUHPPole γ (τ₀ : ℂ) kj.1 kj.2 + (r + r * I)) =
          2 * π * I * fiveTermResidueUHP γ ℓ p w y τ
            (faddeevModularUHPIndex γ ((m : ℕ) : ℤ) kj.1 kj.2) kj.2 := by
    apply Filter.eventually_all.mpr
    intro m
    apply (Finset.eventually_all (F m)).mpr
    exact hEach m
  filter_upwards [hr] with r hr
  apply Filter.eventually_all.mpr
  intro m
  apply (Finset.eventually_all (F m)).mpr
  exact hr m
private theorem fiveTermResidueSumUHP_eq_squareSum
    (γ : SL(2, ℤ)) (ℓ p : ℤ) (w : ℂ) (y τ₀ : ℝ) (τ : ℂ) (r : ℝ)
    (F : FiveTermIndex γ → Finset (ℤ × ℕ))
    (hSquares : ∀ m : FiveTermIndex γ, ∀ kj ∈ F m,
      rectBoundaryIntegral (fiveTermKernelUHP γ ℓ p w y τ ((m : ℕ) : ℤ))
          (faddeevModularUHPPole γ (τ₀ : ℂ) kj.1 kj.2 - (r + r * I))
          (faddeevModularUHPPole γ (τ₀ : ℂ) kj.1 kj.2 + (r + r * I)) =
        2 * π * I * fiveTermResidueUHP γ ℓ p w y τ
          (faddeevModularUHPIndex γ ((m : ℕ) : ℤ) kj.1 kj.2) kj.2) :
    2 * π * I * fiveTermResidueSumUHP γ ℓ p w y τ F =
      ∑ m : FiveTermIndex γ, ∑ kj ∈ F m,
        rectBoundaryIntegral (fiveTermKernelUHP γ ℓ p w y τ ((m : ℕ) : ℤ))
          (faddeevModularUHPPole γ (τ₀ : ℂ) kj.1 kj.2 - (r + r * I))
          (faddeevModularUHPPole γ (τ₀ : ℂ) kj.1 kj.2 + (r + r * I)) := by
  unfold fiveTermResidueSumUHP
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro kj hkj
  exact (hSquares m kj hkj).symm
private theorem fiveTerm_crossedPoleIndexSets
    (γ : SL(2, ℤ)) (τ₀ : ℝ) (τ : ℂ) (x : FiveTermIndex γ → ℝ)
    (F : FiveTermIndex γ → Finset (ℤ × ℕ))
    (hF : ∀ (m : FiveTermIndex γ) (kj : ℤ × ℕ), kj ∈ F m ↔
      0 ≤ faddeevModularUHPIndex γ ((m : ℕ) : ℤ) kj.1 kj.2 ∧
        (faddeevModularUHPPole γ (τ₀ : ℂ) kj.1 kj.2).re < x m)
    (hStable : ∀ m : FiveTermIndex γ, ∀ kj : ℤ × ℕ,
      0 ≤ faddeevModularUHPIndex γ ((m : ℕ) : ℤ) kj.1 kj.2 →
        ((faddeevModularUHPPole γ τ kj.1 kj.2).re < x m ↔
          (faddeevModularUHPPole γ (τ₀ : ℂ) kj.1 kj.2).re < x m)) :
    ∀ (m : FiveTermIndex γ) (kj : ℤ × ℕ), kj ∈ F m ↔
      0 ≤ faddeevModularUHPIndex γ ((m : ℕ) : ℤ) kj.1 kj.2 ∧
        (faddeevModularUHPPole γ τ kj.1 kj.2).re < x m := by
  intro m kj
  constructor
  · intro hkj
    obtain ⟨hN, hlt⟩ := (hF m kj).mp hkj
    exact ⟨hN, (hStable m kj hN).mpr hlt⟩
  · rintro ⟨hN, hlt⟩
    exact (hF m kj).mpr ⟨hN, (hStable m kj hN).mp hlt⟩
theorem eventually_fiveTermIntegralSumUHP_eq_add
    (γ : SL(2, ℤ)) (hc : 0 < γ 1 0) (ℓ p : ℤ) (w : ℂ) (y τ₀ : ℝ)
    (hτ₀ : Irrational τ₀) (he : 0 < (fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) (τ₀ : ℂ)).re)
    (hy : ¬ IsPeriodLatticePoint τ₀ (y : ℂ))
    (hw : w ∈ fiveTermParameterStrip γ ℓ p y τ₀)
    (x : FiveTermIndex γ → ℝ)
    (hxP : ∀ m : FiveTermIndex γ, ¬ IsPeriodLatticePoint τ₀ (x m : ℂ))
    (hxL : ∀ m : FiveTermIndex γ, (-((((m : ℕ) : ℤ) + p : ℤ) : ℝ) *
      (fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) (τ₀ : ℂ)).re - 1) / (γ 1 0 : ℝ) - y < x m)
    (F : FiveTermIndex γ → Finset (ℤ × ℕ))
    (hF : ∀ (m : FiveTermIndex γ) (kj : ℤ × ℕ), kj ∈ F m ↔
      0 ≤ faddeevModularUHPIndex γ ((m : ℕ) : ℤ) kj.1 kj.2 ∧
        (faddeevModularUHPPole γ (τ₀ : ℂ) kj.1 kj.2).re < x m) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ᶠ τ : ℂ in 𝓝[{τ : ℂ | 0 < τ.im}] (τ₀ : ℂ),
      fiveTermIntegralSumUHP γ ℓ p y τ x w =
        fiveTermClosedFormUHPContinued γ ℓ p y τ w +
          ∑ m : FiveTermIndex γ, ∑ kj ∈ F m,
            rectBoundaryIntegral (fiveTermKernelUHP γ ℓ p w y τ ((m : ℕ) : ℤ))
              (faddeevModularUHPPole γ (τ₀ : ℂ) kj.1 kj.2 - (r + r * I))
              (faddeevModularUHPPole γ (τ₀ : ℂ) kj.1 kj.2 + (r + r * I)) := by
  have hConditions := eventually_fiveTerm_crossedConditions γ hc ℓ p w y τ₀
    he hw x hxP hxL
  have hSquares := eventually_fiveTerm_squareResidueTerms γ hc ℓ p w y τ₀
    hτ₀ he hy F (fun m kj hkj => ((hF m kj).mp hkj).1)
  filter_upwards [hSquares] with r hSquares
  filter_upwards [hConditions, hSquares] with τ hData hSquares
  obtain ⟨hτ, heτ, hStrip, hxLτ, hStable⟩ := hData
  obtain ⟨hLam, hMu⟩ :=
    (mem_fiveTermParameterStrip γ ℓ p y τ w).mp hStrip
  have ha := qPochhammer_intCast_mul_add_ofReal_ne_zero τ hτ p y
    ((sigmaSLatticeFree_iff_not_isPeriodLatticePoint τ₀ y).mpr hy).ne_intCast
  have hxPτ (m : FiveTermIndex γ) :
      ∀ u ∈ faddeevModularUHPPoles γ (((m : ℕ) : ℤ) + 1) τ, u.re ≠ x m := by
    intro u hu
    obtain ⟨k, j, rfl, hN⟩ :=
      (mem_faddeevModularUHPPoles_iff γ ((m : ℕ) : ℤ) hτ).mp hu
    exact (hStable m (k, j) hN).1
  have hFτ : ∀ (m : FiveTermIndex γ) (kj : ℤ × ℕ), kj ∈ F m ↔
      0 ≤ faddeevModularUHPIndex γ ((m : ℕ) : ℤ) kj.1 kj.2 ∧
        (faddeevModularUHPPole γ τ kj.1 kj.2).re < x m :=
    fiveTerm_crossedPoleIndexSets γ τ₀ τ x F hF
      (fun m kj hN => (hStable m kj hN).2)
  have hIdentity := sum_integral_fiveTermKernelUHP_of_crossed γ hc ℓ p w y τ
    hτ heτ hLam hMu ha x hxPτ hxLτ F hFτ
  rw [fiveTermIntegralSumUHP_def]
  rw [← fiveTermResidueSumUHP_eq_squareSum γ ℓ p w y τ₀ τ r F hSquares]
  exact hIdentity
end SIC
end
end

section
open ModularGroup MatrixGroups
open scoped MatrixGroups
namespace SIC
def hjReduceChar (r : Fin 2 → ℚ) : Fin 2 → ℚ :=
  fun i => Int.fract (r i) - (if i = 0 then 1 else 0)
@[simp] theorem hjReduceChar_apply_zero (r : Fin 2 → ℚ) :
    hjReduceChar r 0 = Int.fract (r 0) - 1 := by
  simp [hjReduceChar]
@[simp] theorem hjReduceChar_apply_one (r : Fin 2 → ℚ) : hjReduceChar r 1 = Int.fract (r 1) := by
  simp [hjReduceChar]
theorem hjReduceChar_sub_intVec (r : Fin 2 → ℚ) (i : Fin 2) :
    ∃ m : ℤ, hjReduceChar r i - r i = (m : ℚ) := by
  refine ⟨-⌊r i⌋ - (if i = 0 then 1 else 0), ?_⟩
  simp only [hjReduceChar, Int.fract]
  split <;> push_cast <;> ring
theorem neg_one_le_hjReduceChar_apply_zero (r : Fin 2 → ℚ) : -1 ≤ hjReduceChar r 0 := by
  rw [hjReduceChar_apply_zero]
  linarith [Int.fract_nonneg (r 0)]
theorem hjReduceChar_apply_zero_neg (r : Fin 2 → ℚ) : hjReduceChar r 0 < 0 := by
  rw [hjReduceChar_apply_zero]
  linarith [Int.fract_lt_one (r 0)]
theorem hjReduceChar_apply_one_nonneg (r : Fin 2 → ℚ) : 0 ≤ hjReduceChar r 1 := by
  rw [hjReduceChar_apply_one]
  exact Int.fract_nonneg (r 1)
theorem hjReduceChar_apply_one_lt_one (r : Fin 2 → ℚ) : hjReduceChar r 1 < 1 := by
  rw [hjReduceChar_apply_one]
  exact Int.fract_lt_one (r 1)
theorem hjReduceChar_congr {r s : Fin 2 → ℚ} (h : ∀ i, ∃ m : ℤ, r i - s i = (m : ℚ)) :
    hjReduceChar r = hjReduceChar s := by
  funext i
  obtain ⟨m, hm⟩ := h i
  simp only [hjReduceChar]
  rw [show r i = s i + (m : ℚ) by linarith, Int.fract_add_intCast]
@[simp] theorem hjReduceChar_hjReduceChar (r : Fin 2 → ℚ) :
    hjReduceChar (hjReduceChar r) = hjReduceChar r :=
  hjReduceChar_congr (hjReduceChar_sub_intVec r)
theorem isIntegralIndex_hjReduceChar_iff (r : Fin 2 → ℚ) :
    IsIntegralIndex (hjReduceChar r) ↔ IsIntegralIndex r := by
  constructor
  · intro h i
    obtain ⟨m, hm⟩ := h i
    obtain ⟨k, hk⟩ := hjReduceChar_sub_intVec r i
    refine ⟨m - k, ?_⟩
    push_cast
    linarith
  · intro h i
    obtain ⟨m, hm⟩ := h i
    obtain ⟨k, hk⟩ := hjReduceChar_sub_intVec r i
    refine ⟨m + k, ?_⟩
    push_cast
    linarith
noncomputable def hjChar (r : Fin 2 → ℚ) (β : ℝ) (n : ℕ) : Fin 2 → ℚ :=
  hjReduceChar
    (ratVecAction (((hjCycleMatrix β n)⁻¹ : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) r)
noncomputable def hjShintaniArg (r : Fin 2 → ℚ) (β : ℝ) (n : ℕ) : ℝ :=
  fracSymplecticFormRat (hjChar r β n) (hjPeriod β n)
noncomputable def hjShintaniArgCompanion (r : Fin 2 → ℚ) (β : ℝ) (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  fracSymplecticFormRat (hjChar r β n) (x n)
theorem hjShintaniArg_eq_hjShintaniArgCompanion (r : Fin 2 → ℚ) (β : ℝ) (n : ℕ) :
    hjShintaniArg r β n = hjShintaniArgCompanion r β (hjPeriod β) n :=
  rfl
@[simp] theorem hjChar_zero (r : Fin 2 → ℚ) (β : ℝ) : hjChar r β 0 = hjReduceChar r := by
  simp [hjChar, Matrix.SpecialLinearGroup.coe_one]
theorem not_isIntegralIndex_hjChar {r : Fin 2 → ℚ} (hr : ¬ IsIntegralIndex r) (β : ℝ) (n : ℕ) :
    ¬ IsIntegralIndex (hjChar r β n) := by
  intro h
  apply hr
  apply (isIntegralIndex_ratVecAction_iff ((hjCycleMatrix β n)⁻¹)).mp
  exact (isIntegralIndex_hjReduceChar_iff _).mp h
theorem fracSymplecticFormRat_hjReduceChar_pos (s : Fin 2 → ℚ) {τ : ℝ} (hτ : 0 < τ) :
    0 < fracSymplecticFormRat (hjReduceChar s) τ := by
  have hzero : (hjReduceChar s 0 : ℝ) < 0 := by
    exact_mod_cast hjReduceChar_apply_zero_neg s
  have hone : 0 ≤ (hjReduceChar s 1 : ℝ) := by
    exact_mod_cast hjReduceChar_apply_one_nonneg s
  unfold fracSymplecticFormRat
  nlinarith
theorem fracSymplecticFormRat_hjReduceChar_lt_add_one (s : Fin 2 → ℚ) {τ : ℝ} (hτ : 0 < τ) :
    fracSymplecticFormRat (hjReduceChar s) τ < τ + 1 := by
  have hzero : (-1 : ℝ) ≤ hjReduceChar s 0 := by
    exact_mod_cast neg_one_le_hjReduceChar_apply_zero s
  have hone : (hjReduceChar s 1 : ℝ) < 1 := by
    exact_mod_cast hjReduceChar_apply_one_lt_one s
  unfold fracSymplecticFormRat
  nlinarith
theorem fracSymplecticFormRat_eq_hjReduceChar_add (s : Fin 2 → ℚ) (τ : ℝ) :
    fracSymplecticFormRat s τ =
      (fracSymplecticFormRat (hjReduceChar s) τ - 1) + (⌊s 1⌋ : ℝ) * τ +
        ((-⌊s 0⌋ : ℤ) : ℝ) := by
  unfold fracSymplecticFormRat
  simp only [hjReduceChar_apply_zero, hjReduceChar_apply_one, Int.fract]
  push_cast
  ring
private lemma ratVecAction_sub_intVec {v w : Fin 2 → ℚ} (M : SL(2, ℤ))
    (h : ∀ i, ∃ m : ℤ, v i - w i = (m : ℚ)) :
    ∀ i, ∃ m : ℤ,
      ratVecAction (M : (Matrix (Fin 2) (Fin 2) ℤ)) v i -
        ratVecAction (M : (Matrix (Fin 2) (Fin 2) ℤ)) w i = (m : ℚ) := by
  have hint : IsIntegralIndex (v - w) := by
    intro i
    simpa only [Pi.sub_apply] using h i
  have himage := isIntegralIndex_ratVecAction (M : (Matrix (Fin 2) (Fin 2) ℤ)) hint
  rw [ratVecAction_sub] at himage
  exact himage
theorem hjChar_succ_left (r : Fin 2 → ℚ) (β : ℝ) (n : ℕ) :
    hjChar r β (n + 1) =
      hjChar (ratVecAction (((T ^ hjLetter β * S)⁻¹ : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) r)
        (hjRotate β) n := by
  unfold hjChar
  rw [hjCycleMatrix_succ, mul_inv_rev, Matrix.SpecialLinearGroup.coe_mul,
    ratVecAction_mul]
theorem hjShintaniArgCompanion_succ_left (r : Fin 2 → ℚ) (β : ℝ) (x : ℕ → ℝ) (n : ℕ) :
    hjShintaniArgCompanion r β x (n + 1) =
      hjShintaniArgCompanion
        (ratVecAction (((T ^ hjLetter β * S)⁻¹ : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) r)
        (hjRotate β) (fun k => x (k + 1)) n := by
  unfold hjShintaniArgCompanion
  rw [hjChar_succ_left]
theorem ratVecAction_T_zpow_mul_S_apply_zero (b : ℤ) (u : Fin 2 → ℚ) :
    ratVecAction ((T ^ b * S : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) u 0 =
      b * u 0 - u 1 := by
  rw [coe_T_zpow_mul_S]
  simp [ratVecAction, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply]
  ring
theorem ratVecAction_T_zpow_mul_S_apply_one (b : ℤ) (u : Fin 2 → ℚ) :
    ratVecAction ((T ^ b * S : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) u 1 = u 0 := by
  rw [coe_T_zpow_mul_S]
  simp [ratVecAction, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply]
theorem fracSymplecticFormRat_ratVecAction_hjCompanion {β : ℝ}
    {x : ℕ → ℝ} (hx : IsHJCompanion β x) (n : ℕ) (u : Fin 2 → ℚ) :
    fracSymplecticFormRat
        (ratVecAction ((T ^ hjLetter (hjPeriod β n) * S : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ))
          u) (x n) =
      fracSymplecticFormRat u (x (n + 1)) / x (n + 1) := by
  have hxnext : x (n + 1) ≠ 0 := (hx n).1
  have hflt : flt
      ((T ^ hjLetter (hjPeriod β n) * S : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ))
      (x (n + 1)) = x n := by
    rw [flt_T_zpow_mul_S _ hxnext, ← (hx n).2]
  have h := fracSymplecticFormRat_ratVecAction
    ((T ^ hjLetter (hjPeriod β n) * S : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) u
    (x (n + 1)) (by rw [fltDenominator_T_zpow_mul_S]; exact hxnext)
  rw [hflt, fltDenominator_T_zpow_mul_S] at h
  simpa [(T ^ hjLetter (hjPeriod β n) * S : SL(2, ℤ)).2] using h
private lemma hjChar_eq_hjReduceChar_ratVecAction_succ (r : Fin 2 → ℚ) (β : ℝ) (n : ℕ) :
    hjChar r β n = hjReduceChar (ratVecAction
      ((T ^ hjLetter (hjPeriod β n) * S : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ))
      (ratVecAction (((hjCycleMatrix β (n + 1))⁻¹ : SL(2, ℤ)) :
        (Matrix (Fin 2) (Fin 2) ℤ)) r)) := by
  let B : SL(2, ℤ) := T ^ hjLetter (hjPeriod β n) * S
  let A : SL(2, ℤ) := hjCycleMatrix β n
  have hcycle : hjCycleMatrix β (n + 1) = A * B := hjCycleMatrix_succ_right β n
  have haction : ratVecAction (B : (Matrix (Fin 2) (Fin 2) ℤ))
      (ratVecAction (((hjCycleMatrix β (n + 1))⁻¹ : SL(2, ℤ)) :
        (Matrix (Fin 2) (Fin 2) ℤ)) r) =
      ratVecAction ((A⁻¹ : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) r := by
    rw [← ratVecAction_mul, ← Matrix.SpecialLinearGroup.coe_mul, hcycle]
    group
  unfold hjChar
  rw [haction]
theorem hjChar_succ_apply_zero (r : Fin 2 → ℚ) (β : ℝ) (n : ℕ) :
    hjChar r β (n + 1) 0 = hjChar r β n 1 - 1 := by
  rw [hjChar_eq_hjReduceChar_ratVecAction_succ r β n]
  simp only [hjChar, hjReduceChar_apply_zero, hjReduceChar_apply_one]
  rw [ratVecAction_T_zpow_mul_S_apply_one]
theorem hjChar_congr {r r' : Fin 2 → ℚ} (h : ∀ i, ∃ m : ℤ, r i - r' i = (m : ℚ)) (β : ℝ)
    (n : ℕ) : hjChar r β n = hjChar r' β n := by
  unfold hjChar
  exact hjReduceChar_congr (ratVecAction_sub_intVec _ h)
theorem hjChar_of_mem_gammaSubgroup {r : Fin 2 → ℚ} {β : ℝ} {N : ℕ}
    (hA : (hjCycleMatrix β N : SL(2, ℤ)) ∈ gammaSubgroup r) :
    hjChar r β N = hjReduceChar r := by
  unfold hjChar
  exact hjReduceChar_congr
    (ratVecAction_sub_intVec_of_mem_gammaSubgroup (inv_mem_gammaSubgroup hA))
theorem hjShintaniArgCompanion_congr {r r' : Fin 2 → ℚ} (h : ∀ i, ∃ m : ℤ, r i - r' i = (m : ℚ))
    (β : ℝ) (x : ℕ → ℝ) (n : ℕ) :
    hjShintaniArgCompanion r β x n = hjShintaniArgCompanion r' β x n := by
  unfold hjShintaniArgCompanion
  rw [hjChar_congr h]
theorem hjShintaniArgCompanion_of_mem_gammaSubgroup {r : Fin 2 → ℚ} {β : ℝ} {N : ℕ}
    (hA : (hjCycleMatrix β N : SL(2, ℤ)) ∈ gammaSubgroup r)
    {x : ℕ → ℝ} (hxN : x N = x 0) :
    hjShintaniArgCompanion r β x N = hjShintaniArgCompanion r β x 0 := by
  unfold hjShintaniArgCompanion
  rw [hjChar_of_mem_gammaSubgroup hA, hjChar_zero, hxN]
private lemma fracSymplecticFormRat_hjReduceChar_sub_one_div
    (u v : Fin 2 → ℚ) (x y : ℝ) (b : ℤ) (hx : x ≠ 0)
    (hcov : fracSymplecticFormRat v y = fracSymplecticFormRat u x / x)
    (hvone : v 1 = u 0) (hrecip : x⁻¹ = (b : ℝ) - y) :
    ∃ k : ℤ, (fracSymplecticFormRat (hjReduceChar u) x - 1) / x =
      fracSymplecticFormRat (hjReduceChar v) y - 1 + k := by
  have hrawNext := fracSymplecticFormRat_eq_hjReduceChar_add u x
  have hrawNow := fracSymplecticFormRat_eq_hjReduceChar_add v y
  rw [hvone] at hrawNow
  refine ⟨-⌊u 1⌋ + ⌊u 0⌋ * b - ⌊v 0⌋, ?_⟩
  push_cast at hrawNext hrawNow ⊢
  rw [hrawNext, hrawNow] at hcov
  have hxy : ((b : ℝ) - y) * x = 1 := by
    rw [← hrecip]
    exact inv_mul_cancel₀ hx
  field_simp [hx] at hcov ⊢
  linear_combination -hcov - (⌊u 0⌋ : ℝ) * hxy
theorem hjShintaniArgCompanion_succ_sub_one_div (r : Fin 2 → ℚ) {β : ℝ} {x : ℕ → ℝ}
    (hx : IsHJCompanion β x) (n : ℕ) :
    ∃ k : ℤ, (hjShintaniArgCompanion r β x (n + 1) - 1) / x (n + 1) =
      hjShintaniArgCompanion r β x n - 1 + k := by
  let xNext := x (n + 1)
  let xNow := x n
  let b := hjLetter (hjPeriod β n)
  let B : SL(2, ℤ) := T ^ b * S
  let u : Fin 2 → ℚ := ratVecAction
    (((hjCycleMatrix β (n + 1))⁻¹ : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) r
  let v : Fin 2 → ℚ := ratVecAction (B : (Matrix (Fin 2) (Fin 2) ℤ)) u
  have hcov : fracSymplecticFormRat v xNow = fracSymplecticFormRat u xNext / xNext := by
    simpa only [v, B, b, xNow, xNext] using
      fracSymplecticFormRat_ratVecAction_hjCompanion hx n u
  have hcharNext : hjChar r β (n + 1) = hjReduceChar u := by rfl
  have hcharNow : hjChar r β n = hjReduceChar v := by
    simpa only [B, b, u, v] using hjChar_eq_hjReduceChar_ratVecAction_succ r β n
  have hvone : v 1 = u 0 := ratVecAction_T_zpow_mul_S_apply_one b u
  have hrecip : xNext⁻¹ = (b : ℝ) - xNow := by
    simp only [xNext, xNow, b, ← one_div]
    linarith [(hx n).2]
  simpa only [hjShintaniArgCompanion, hcharNext, hcharNow, xNext, xNow] using
    fracSymplecticFormRat_hjReduceChar_sub_one_div
      u v xNext xNow b (hx n).1 hcov hvone hrecip
theorem hjReduceChar_neg_apply_zero (u : Fin 2 → ℚ) :
    hjReduceChar (-u) 0 = if hjReduceChar u 0 = -1 then -1 else -1 - hjReduceChar u 0 := by
  by_cases h : Int.fract (u 0) = 0
  · have hn : Int.fract (-u 0) = 0 := Int.fract_neg_eq_zero.mpr h
    simp [hjReduceChar_apply_zero, h, hn]
  · rw [hjReduceChar_apply_zero, Pi.neg_apply, Int.fract_neg h,
      hjReduceChar_apply_zero]
    simp [h]
    ring
theorem hjReduceChar_neg_apply_one (u : Fin 2 → ℚ) :
    hjReduceChar (-u) 1 = if hjReduceChar u 1 = 0 then 0 else 1 - hjReduceChar u 1 := by
  by_cases h : Int.fract (u 1) = 0
  · have hn : Int.fract (-u 1) = 0 := Int.fract_neg_eq_zero.mpr h
    simp [hjReduceChar_apply_one, h, hn]
  · rw [hjReduceChar_apply_one, Pi.neg_apply, Int.fract_neg h,
      hjReduceChar_apply_one]
    simp [h]
theorem hjChar_neg (r : Fin 2 → ℚ) (β : ℝ) (n : ℕ) :
    hjChar (-r) β n = hjReduceChar (-(hjChar r β n)) := by
  unfold hjChar
  rw [show ratVecAction
      (((hjCycleMatrix β n)⁻¹ : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) (-r) =
      -(ratVecAction (((hjCycleMatrix β n)⁻¹ : SL(2, ℤ)) :
        (Matrix (Fin 2) (Fin 2) ℤ)) r) by
    simp only [ratVecAction, Matrix.mulVec_neg]]
  apply hjReduceChar_congr
  intro i
  obtain ⟨m, hm⟩ := hjReduceChar_sub_intVec
    (ratVecAction (((hjCycleMatrix β n)⁻¹ : SL(2, ℤ)) :
      (Matrix (Fin 2) (Fin 2) ℤ)) r) i
  refine ⟨m, ?_⟩
  simp only [Pi.neg_apply]
  linarith
noncomputable def hjLambda (r : Fin 2 → ℚ) (β : ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.range N,
    (hjPeriod β n - hjShintaniArg r β n) * (1 - hjShintaniArg r β n) / hjPeriod β n
theorem hjChar_succ_apply_one_of_apply_one_eq_zero {r : Fin 2 → ℚ}
    (hr : ¬ IsIntegralIndex r) (β : ℝ) (n : ℕ) (hone : hjChar r β n 1 = 0) :
    hjChar r β (n + 1) 1 = -hjChar r β n 0 := by
  let b := hjLetter (hjPeriod β n)
  let B : SL(2, ℤ) := T ^ b * S
  let u : Fin 2 → ℚ := ratVecAction
    (((hjCycleMatrix β (n + 1))⁻¹ : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) r
  have hnext : hjChar r β (n + 1) = hjReduceChar u := rfl
  have hnow : hjChar r β n = hjReduceChar
      (ratVecAction (B : (Matrix (Fin 2) (Fin 2) ℤ)) u) := by
    simpa only [B, b, u] using hjChar_eq_hjReduceChar_ratVecAction_succ r β n
  have hu0fract : Int.fract (u 0) = 0 := by
    rw [hnow, hjReduceChar_apply_one,
      ratVecAction_T_zpow_mul_S_apply_one] at hone
    exact hone
  have hu0 : u 0 = (⌊u 0⌋ : ℚ) := by
    unfold Int.fract at hu0fract
    linarith
  have hu1fract : Int.fract (u 1) ≠ 0 := by
    intro hu1
    apply not_isIntegralIndex_hjChar hr β (n + 1)
    apply isIntegralIndex_of_coords
    · refine ⟨-1, ?_⟩
      rw [hjChar_succ_apply_zero, hone]
      norm_num
    · refine ⟨0, ?_⟩
      rw [hnext, hjReduceChar_apply_one, hu1]
      norm_num
  have hnowZero : hjChar r β n 0 = Int.fract (-u 1) - 1 := by
    rw [hnow, hjReduceChar_apply_zero,
      ratVecAction_T_zpow_mul_S_apply_zero]
    have harg : (b : ℚ) * u 0 - u 1 = -u 1 + ((b * ⌊u 0⌋ : ℤ) : ℚ) := by
      nth_rewrite 1 [hu0]
      push_cast
      ring
    rw [harg, Int.fract_add_intCast]
  rw [hnext, hjReduceChar_apply_one, hnowZero, Int.fract_neg hu1fract]
  ring
private noncomputable def hjLambdaCorrection (r : Fin 2 → ℚ) (β : ℝ) (n : ℕ) : ℝ :=
  if hjChar r β n 0 = -1 then 1 - 2 * (hjChar r β n 1 : ℝ) else 0
private lemma hjLambda_summand_neg_sub {r : Fin 2 → ℚ} (hr : ¬ IsIntegralIndex r)
    {β : ℝ} (hβ : Irrational β) (n : ℕ) :
    (hjPeriod β n - hjShintaniArg (-r) β n) *
          (1 - hjShintaniArg (-r) β n) / hjPeriod β n -
        (hjPeriod β n - hjShintaniArg r β n) *
          (1 - hjShintaniArg r β n) / hjPeriod β n =
      hjLambdaCorrection r β n - hjLambdaCorrection r β (n + 1) := by
  have hx : hjPeriod β n ≠ 0 := (irrational_hjPeriod hβ n).ne_zero
  have hneg0 := congrFun (hjChar_neg r β n) 0
  have hneg1 := congrFun (hjChar_neg r β n) 1
  rw [hjReduceChar_neg_apply_zero] at hneg0
  rw [hjReduceChar_neg_apply_one] at hneg1
  have hred : hjReduceChar (hjChar r β n) = hjChar r β n := by
    unfold hjChar
    rw [hjReduceChar_hjReduceChar]
  rw [hred] at hneg0 hneg1
  have hnext0 := hjChar_succ_apply_zero r β n
  by_cases h0 : hjChar r β n 0 = -1
  · by_cases h1 : hjChar r β n 1 = 0
    · exfalso
      apply not_isIntegralIndex_hjChar hr β n
      apply isIntegralIndex_of_coords
      · exact ⟨-1, h0⟩
      · exact ⟨0, h1⟩
    · have hn0 : hjChar r β (n + 1) 0 ≠ -1 := by
        rw [hnext0]
        intro h
        apply h1
        linarith
      unfold hjShintaniArg fracSymplecticFormRat
      rw [hneg0, hneg1]
      simp only [hjLambdaCorrection, ite_eq_left h0, ite_eq_right h1, ite_eq_right hn0]
      field_simp [hx]
      push_cast
      rw [h0]
      ring
  · by_cases h1 : hjChar r β n 1 = 0
    · have hn0 : hjChar r β (n + 1) 0 = -1 := by
        rw [hnext0, h1]
        norm_num
      have hnext1 := hjChar_succ_apply_one_of_apply_one_eq_zero hr β n h1
      unfold hjShintaniArg fracSymplecticFormRat
      rw [hneg0, hneg1]
      simp only [hjLambdaCorrection, ite_eq_right h0, ite_eq_left h1, ite_eq_left hn0]
      field_simp [hx]
      rw [h1, hnext1]
      push_cast
      ring
    · have hn0 : hjChar r β (n + 1) 0 ≠ -1 := by
        rw [hnext0]
        intro h
        apply h1
        linarith
      unfold hjShintaniArg fracSymplecticFormRat
      rw [hneg0, hneg1]
      simp only [hjLambdaCorrection, ite_eq_right h0, ite_eq_right h1, ite_eq_right hn0]
      field_simp [hx]
      push_cast
      ring
theorem hjLambda_neg {r : Fin 2 → ℚ} (hr : ¬ IsIntegralIndex r) {β : ℝ} (hβ : Irrational β)
    {N : ℕ} (hA : (hjCycleMatrix β N : SL(2, ℤ)) ∈ gammaSubgroup r) :
    hjLambda (-r) β N = hjLambda r β N := by
  have hchar : hjChar r β N = hjChar r β 0 := by
    rw [hjChar_of_mem_gammaSubgroup hA, hjChar_zero]
  have hcorrection : hjLambdaCorrection r β N = hjLambdaCorrection r β 0 := by
    unfold hjLambdaCorrection
    rw [hchar]
  rw [← sub_eq_zero]
  unfold hjLambda
  rw [← Finset.sum_sub_distrib]
  simp_rw [hjLambda_summand_neg_sub hr hβ]
  rw [Finset.sum_range_sub']
  exact sub_eq_zero.mpr hcorrection.symm
end SIC
end

section
noncomputable section
open ModularGroup MatrixGroups Complex Real
open scoped MatrixGroups
namespace SIC
def starkTangedalYamamoto (r : Fin 2 → ℚ) (β : ℝ) (N : ℕ) : ℝ :=
  ∏ n ∈ Finset.range N, doubleSine' (hjShintaniArg r β n) (hjPeriod β n)
theorem starkTangedalYamamoto_pos (r : Fin 2 → ℚ) (β : ℝ) (N : ℕ) :
    0 < starkTangedalYamamoto r β N := by
  exact Finset.prod_pos fun n _ ↦ doubleSine_pos _ _ _
def starkTangedalYamamotoConj (r : Fin 2 → ℚ) (β : ℝ) (x : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∏ n ∈ Finset.range N, doubleSine' (hjShintaniArgCompanion r β x n) (x n)
theorem sfExpArg_sub_one (w τ : ℝ) (hτ : τ ≠ 0) :
    sfExpArg (w - 1) τ =
      2 * π * I * (((τ - 3 + τ⁻¹) / 24 + (τ - w) * (1 - w) / (4 * τ) : ℝ) : ℂ) := by
  unfold sfExpArg
  have hτC : (τ : ℂ) ≠ 0 := by exact_mod_cast hτ
  push_cast
  exact faddeevSExpArg_sub_one (w : ℂ) (τ : ℂ) hτC
theorem sigmaSHonest_fracSymplecticFormRat {τ : ℝ} (hτ : Irrational τ) (hτ0 : 0 < τ)
    {s : Fin 2 → ℚ} (hs : ¬ IsIntegralIndex s) :
    sigmaSHonest (fracSymplecticFormRat s τ) τ =
      sigmaS (fracSymplecticFormRat (hjReduceChar s) τ - 1) τ ⌊s 1⌋ (-⌊s 0⌋) := by
  apply sigmaSHonest_eq_sigmaS _ _ _ _ _ hτ0
  · linarith [fracSymplecticFormRat_hjReduceChar_pos s hτ0]
  · linarith [fracSymplecticFormRat_hjReduceChar_lt_add_one s hτ0]
  · have hlat := sigmaSLatticeFree_fracSymplecticFormRat hτ
      ((isIntegralIndex_hjReduceChar_iff s).not.mpr hs)
    simpa [sub_eq_add_neg] using hlat.add 0 (-1)
  · exact (fracSymplecticFormRat_eq_hjReduceChar_add s τ).symm
theorem sigmaSLatticeFree_hjShintaniArgCompanion_sub_one {r : Fin 2 → ℚ}
    (hr : ¬ IsIntegralIndex r) (β : ℝ) {x : ℕ → ℝ} {n : ℕ} (hxn : Irrational (x n)) :
    SigmaSLatticeFree (x n) (hjShintaniArgCompanion r β x n - 1) := by
  have hlat := sigmaSLatticeFree_fracSymplecticFormRat hxn (not_isIntegralIndex_hjChar hr β n)
  simpa [hjShintaniArgCompanion, sub_eq_add_neg] using hlat.add 0 (-1)
private lemma ratVecAction_hjGenerator_inv_of_eq (b : ℤ) {u r : Fin 2 → ℚ}
    (h : ratVecAction (((T ^ b * S : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ))) u = r) :
    ratVecAction ((((T ^ b * S)⁻¹ : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ))) r = u := by
  rw [← h, ratVecAction_inv_ratVecAction]
private lemma qPochhammerFin_hjCycle_dual {β : ℝ} {x : ℕ → ℝ} (hx : IsHJCompanion β x)
    (r u : Fin 2 → ℚ)
    (hru : ratVecAction
      (((T ^ hjLetter β * S : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ))) u = r) :
    qPochhammerFin ⌊u 0⌋
        (((hjShintaniArgCompanion r β x 1 - 1) / x 1 : ℝ) : ℂ)
        (((-1 / x 1 : ℝ) : ℂ)) =
      qPochhammerFin ⌊r 1⌋ ((hjShintaniArgCompanion r β x 0 - 1 : ℝ) : ℂ) (x 0 : ℂ) := by
  have hi : ⌊u 0⌋ = ⌊r 1⌋ := by
    have hu : u 0 = r 1 := by
      rw [← congrFun hru 1]
      exact (ratVecAction_T_zpow_mul_S_apply_one (hjLetter β) u).symm
    rw [hu]
  obtain ⟨k, hk⟩ := hjShintaniArgCompanion_succ_sub_one_div r hx 0
  have hm : -1 / x 1 = x 0 + (-(hjLetter β) : ℤ) := by
    have hrec := (hx 0).2
    rw [hjPeriod_zero] at hrec
    norm_num at hrec
    rw [div_eq_mul_inv, neg_one_mul]
    calc
      -(x 1)⁻¹ = x 0 - (hjLetter β : ℝ) := by linarith
      _ = x 0 + (-(hjLetter β) : ℤ) := by push_cast; ring
  rw [hi]
  calc
    qPochhammerFin ⌊r 1⌋
        (((hjShintaniArgCompanion r β x 1 - 1) / x 1 : ℝ) : ℂ) (((-1 / x 1 : ℝ) : ℂ)) =
        qPochhammerFin ⌊r 1⌋ (((hjShintaniArgCompanion r β x 0 - 1 : ℝ) : ℂ) + k)
          (((-1 / x 1 : ℝ) : ℂ)) := by congr 2; exact_mod_cast hk
    _ = qPochhammerFin ⌊r 1⌋ ((hjShintaniArgCompanion r β x 0 - 1 : ℝ) : ℂ)
          (((-1 / x 1 : ℝ) : ℂ)) := qPochhammerFin_add_intCast _ _ _ _
    _ = qPochhammerFin ⌊r 1⌋ ((hjShintaniArgCompanion r β x 0 - 1 : ℝ) : ℂ)
          (x 0 : ℂ) := by
      rw [show (((-1 / x 1 : ℝ) : ℂ)) = (x 0 : ℂ) + (-(hjLetter β) : ℤ) by
        exact_mod_cast hm]
      exact qPochhammerFin_tau_add_intCast _ _ _ _
private lemma sigmaSHonest_hjCycle_peel {β : ℝ} {x : ℕ → ℝ} (hx : IsHJCompanion β x)
    (hx0 : Irrational (x 0)) (hxpos : ∀ n, 0 < x n)
    {s : Fin 2 → ℚ} (hs : ¬ IsIntegralIndex s) (N : ℕ) {u : Fin 2 → ℚ}
    (hu : ratVecAction (hjCycleMatrix β N : SL(2, ℤ)) s = u) :
    sigmaSHonest
        (fracSymplecticFormRat s (x N) /
          fltDenominator (hjCycleMatrix β N : SL(2, ℤ)) (x N))
        (flt (hjCycleMatrix β N : SL(2, ℤ)) (x N)) =
      qPochhammerFin ⌊u 1⌋ ((hjShintaniArgCompanion u β x 0 - 1 : ℝ) : ℂ) (x 0 : ℂ) /
          qPochhammerFin ⌊u 0⌋ (((hjShintaniArgCompanion u β x 0 - 1) / x 0 : ℝ) : ℂ)
            (((-1 / x 0 : ℝ) : ℂ)) *
        sigmaSBase (hjShintaniArgCompanion u β x 0 - 1) (x 0) := by
  subst hu
  have hden : fltDenominator
      (hjCycleMatrix β N : SL(2, ℤ)) (x N) ≠ 0 := by
    rw [hx.fltDenominator_hjCycleMatrix]
    exact (Finset.prod_pos fun i _ ↦ hxpos (i + 1)).ne'
  have hfrac : fracSymplecticFormRat s (x N) /
      fltDenominator (hjCycleMatrix β N : SL(2, ℤ)) (x N) =
      fracSymplecticFormRat
        (ratVecAction (hjCycleMatrix β N : SL(2, ℤ)) s) (x 0) := by
    have h := fracSymplecticFormRat_ratVecAction
      (hjCycleMatrix β N : SL(2, ℤ)) s (x N) hden
    rw [hx.flt_hjCycleMatrix] at h
    simpa using h.symm
  have hsu : ¬ IsIntegralIndex
      (ratVecAction (hjCycleMatrix β N : SL(2, ℤ)) s) :=
    (isIntegralIndex_ratVecAction_iff (hjCycleMatrix β N)).not.mpr hs
  rw [hx.flt_hjCycleMatrix, hfrac,
    sigmaSHonest_fracSymplecticFormRat hx0 (hxpos 0) hsu]
  simp only [hjShintaniArgCompanion, hjChar_zero]
  rw [sigmaS]
  simp only [neg_neg]
  push_cast
  rfl
theorem wordSigmaS_hjCycleMatrix_mul_qPochhammerFin {β : ℝ} (hβ : Irrational β) {x : ℕ → ℝ}
    (hx : IsHJCompanion β x) (hxirr : ∀ n, Irrational (x n)) (hxpos : ∀ n, 0 < x n)
    {s : Fin 2 → ℚ} (hs : ¬ IsIntegralIndex s) (N : ℕ) {r : Fin 2 → ℚ}
    (hr : ratVecAction (hjCycleMatrix β N : SL(2, ℤ)) s = r)
    (h0 : 0 ≤ (hjCycleMatrix β N) 1 0) :
    wordSigmaS (fracSymplecticFormRat s (x N)) (x N) (hjCycleMatrix β N) h0 *
        qPochhammerFin ⌊r 1⌋ ((hjShintaniArgCompanion r β x 0 - 1 : ℝ) : ℂ) (x 0 : ℂ) =
      qPochhammerFin ⌊s 1⌋ ((hjShintaniArgCompanion r β x N - 1 : ℝ) : ℂ) (x N : ℂ) *
        ∏ m ∈ Finset.range N,
          sigmaSBase (hjShintaniArgCompanion r β x (m + 1) - 1) (x (m + 1)) := by
  induction N generalizing β x r with
  | zero =>
      rw [hjCycleMatrix_zero, Matrix.SpecialLinearGroup.coe_one, ratVecAction_one] at hr
      subst r
      rw [wordSigmaS_of_lowerLeft_eq_zero _ _ _ h0 (by simp)]
      simp
  | succ N ih =>
      let β' := hjRotate β
      let x' : ℕ → ℝ := fun n ↦ x (n + 1)
      let A' := hjCycleMatrix β' N
      let u := ratVecAction ((A' : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) s
      have hβ' : Irrational β' := irrational_hjRotate hβ
      have hx' : IsHJCompanion β' x' := hx.shift
      have h0' : 0 ≤ A' 1 0 := lowerLeft_hjCycleMatrix_nonneg hβ' N
      have hru : ratVecAction
          (((T ^ hjLetter β * S : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ))) u = r := by
        simpa [u, A', β', hjCycleMatrix_succ, Matrix.SpecialLinearGroup.coe_mul,
          ratVecAction_mul] using hr
      have hu : ratVecAction
          ((((T ^ hjLetter β * S)⁻¹ : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ))) r = u :=
        ratVecAction_hjGenerator_inv_of_eq (hjLetter β) hru
      have hw (m : ℕ) : hjShintaniArgCompanion r β x (m + 1) =
          hjShintaniArgCompanion u β' x' m := by
        rw [hjShintaniArgCompanion_succ_left, hu]
      have hwalk := wordSigmaS_step
        (fracSymplecticFormRat s (x (N + 1))) (x (N + 1)) h0
        (lowerLeft_hjCycleMatrix_pos hβ (Nat.succ_ne_zero N)).ne'
        (congrArg Prod.snd (hjStep_hjCycleMatrix hβ N)) h0'
      have hsig := sigmaSHonest_hjCycle_peel hx' (hxirr 1) (fun n ↦ hxpos (n + 1))
        hs N (u := u) rfl
      have hdual : qPochhammerFin ⌊u 0⌋
          (((hjShintaniArgCompanion u β' x' 0 - 1) / x' 0 : ℝ) : ℂ)
          (((-1 / x' 0 : ℝ) : ℂ)) =
          qPochhammerFin ⌊r 1⌋ ((hjShintaniArgCompanion r β x 0 - 1 : ℝ) : ℂ) (x 0 : ℂ) := by
        have hd := qPochhammerFin_hjCycle_dual hx r u hru
        rw [hw 0] at hd
        exact hd
      have hrr : ¬ IsIntegralIndex r :=
        hru ▸ (isIntegralIndex_ratVecAction_iff (T ^ hjLetter β * S)).not.mpr
          ((isIntegralIndex_ratVecAction_iff (A' : SL(2, ℤ))).not.mpr hs)
      have hqp : qPochhammerFin ⌊r 1⌋
          ((hjShintaniArgCompanion r β x 0 - 1 : ℝ) : ℂ) (x 0 : ℂ) ≠ 0 :=
        qPochhammerFin_ne_zero_of_forall_factor_ne_zero _ _ _
          (sigmaSLatticeFree_hjShintaniArgCompanion_sub_one hrr β (hxirr 0)).one_sub_exp_ne_zero
      have hih := ih hβ' hx' (fun n ↦ hxirr (n + 1)) (fun n ↦ hxpos (n + 1))
        (r := u) rfl h0'
      rw [hwalk, hsig, hdual]
      have hcancel :
          (qPochhammerFin ⌊u 1⌋
                ((hjShintaniArgCompanion u β' x' 0 - 1 : ℝ) : ℂ) (x' 0 : ℂ) /
              qPochhammerFin ⌊r 1⌋
                ((hjShintaniArgCompanion r β x 0 - 1 : ℝ) : ℂ) (x 0 : ℂ) *
              sigmaSBase (hjShintaniArgCompanion u β' x' 0 - 1) (x' 0)) *
                wordSigmaS (fracSymplecticFormRat s (x' N)) (x' N) A' h0' *
              qPochhammerFin ⌊r 1⌋
                ((hjShintaniArgCompanion r β x 0 - 1 : ℝ) : ℂ) (x 0 : ℂ) =
            (wordSigmaS (fracSymplecticFormRat s (x' N)) (x' N) A' h0' *
                qPochhammerFin ⌊u 1⌋
                  ((hjShintaniArgCompanion u β' x' 0 - 1 : ℝ) : ℂ) (x' 0 : ℂ)) *
              sigmaSBase (hjShintaniArgCompanion u β' x' 0 - 1) (x' 0) := by
        field_simp
      rw [hcancel, hih, Finset.prod_range_succ']
      simp_rw [hw]
      simp [x']
      ring
private lemma floor_ratVecAction_add_nQPInt {r : Fin 2 → ℚ}
    {A : SL(2, ℤ)} (hA : A ∈ gammaSubgroup r) :
    ⌊ratVecAction (A : (Matrix (Fin 2) (Fin 2) ℤ)) r 1⌋ +
        nQPInt r (A : (Matrix (Fin 2) (Fin 2) ℤ)) = ⌊r 1⌋ := by
  have heq : r 1 = ratVecAction (A : (Matrix (Fin 2) (Fin 2) ℤ)) r 1 +
      (nQPInt r (A : (Matrix (Fin 2) (Fin 2) ℤ)) : ℚ) := by
    rw [nQPInt_cast_of_mem hA]
    simp only [nQP, ratVecAction, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.map_apply]
    ring
  rw [heq, Int.floor_add_intCast]
private lemma qPochhammerFin_hjCycle_boundary {β : ℝ} {x : ℕ → ℝ} (hx : IsHJCompanion β x)
    (hx0 : Irrational (x 0)) {N : ℕ} (hxN : x N = x 0) {r : Fin 2 → ℚ}
    (hr : ¬ IsIntegralIndex r)
    (hA : (hjCycleMatrix β N : SL(2, ℤ)) ∈
      gammaSubgroup r) :
    let A := hjCycleMatrix β N
    let r' := ratVecAction ((A : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) r
    qPochhammerFin ⌊r' 1⌋ ((hjShintaniArgCompanion r β x 0 - 1 : ℝ) : ℂ) (x 0 : ℂ) *
        qPochhammerFin (nQPInt r ((A : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)))
          (((fracSymplecticFormRat r (x 0) : ℝ) : ℂ) /
            ((fltDenominator ((A : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) (x 0) : ℝ) : ℂ))
          ((flt ((A : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) (x 0) : ℝ) : ℂ) =
      qPochhammerFin ⌊r 1⌋ ((hjShintaniArgCompanion r β x 0 - 1 : ℝ) : ℂ) (x 0 : ℂ) := by
  dsimp only
  let A := hjCycleMatrix β N
  let r' := ratVecAction ((A : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) r
  have hfix : flt ((A : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) (x 0) = x 0 :=
    hx.flt_hjCycleMatrix_of_eq hxN
  have hden : fltDenominator
      ((A : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) (x 0) ≠ 0 := by
    rw [hx.fltDenominator_hjCycleMatrix_of_eq hxN, Finset.prod_ne_zero_iff]
    intro i _
    exact (hx i).1
  have htrans : fracSymplecticFormRat r (x 0) /
      fltDenominator ((A : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) (x 0) =
        fracSymplecticFormRat r' (x 0) := by
    have h := fracSymplecticFormRat_ratVecAction
      (((A : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ))) r (x 0) hden
    rw [hfix] at h
    simpa [r'] using h.symm
  have hred : hjReduceChar r' = hjReduceChar r :=
    hjReduceChar_congr (ratVecAction_sub_intVec_of_mem_gammaSubgroup hA)
  have harg : ((fracSymplecticFormRat r (x 0) : ℝ) : ℂ) /
        ((fltDenominator ((A : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) (x 0) : ℝ) : ℂ) =
      ((hjShintaniArgCompanion r β x 0 - 1 : ℝ) : ℂ) + (⌊r' 1⌋ : ℂ) * (x 0 : ℂ) +
        ((-⌊r' 0⌋ : ℤ) : ℂ) := by
    exact_mod_cast (htrans.trans (by
      rw [fracSymplecticFormRat_eq_hjReduceChar_add, hred]
      simp only [hjShintaniArgCompanion, hjChar_zero]))
  rw [hfix, harg]
  rw [qPochhammerFin_add_intCast]
  rw [← qPochhammerFin_add]
  · rw [floor_ratVecAction_add_nQPInt hA]
  · exact (sigmaSLatticeFree_hjShintaniArgCompanion_sub_one hr β hx0).one_sub_exp_ne_zero
private lemma prod_range_succ_eq_of_last_eq_first {f : ℕ → ℂ} {N : ℕ} (h0 : f 0 ≠ 0)
    (hN : f N = f 0) :
    (∏ n ∈ Finset.range N, f (n + 1)) = ∏ n ∈ Finset.range N, f n := by
  apply mul_left_cancel₀ h0
  calc
    f 0 * ∏ n ∈ Finset.range N, f (n + 1) =
        (∏ n ∈ Finset.range N, f (n + 1)) * f 0 := by ring
    _ = ∏ n ∈ Finset.range (N + 1), f n := (Finset.prod_range_succ' f N).symm
    _ = (∏ n ∈ Finset.range N, f n) * f N := Finset.prod_range_succ f N
    _ = f 0 * ∏ n ∈ Finset.range N, f n := by rw [hN]; ring
private lemma wordSigmaS_hjCycleMatrix_closed {β : ℝ} (hβ : Irrational β) {x : ℕ → ℝ}
    (hx : IsHJCompanion β x) (hxirr : ∀ n, Irrational (x n)) (hxpos : ∀ n, 0 < x n)
    {N : ℕ} (hxN : x N = x 0) {r : Fin 2 → ℚ} (hr : ¬ IsIntegralIndex r)
    (hA : (hjCycleMatrix β N : SL(2, ℤ)) ∈
      gammaSubgroup r) (h0 : 0 ≤ (hjCycleMatrix β N) 1 0) :
    let r' := ratVecAction
      (hjCycleMatrix β N : SL(2, ℤ)) r
    wordSigmaS (fracSymplecticFormRat r (x 0)) (x 0) (hjCycleMatrix β N) h0 *
        qPochhammerFin ⌊r' 1⌋
          ((hjShintaniArgCompanion r β x 0 - 1 : ℝ) : ℂ) (x 0 : ℂ) =
      qPochhammerFin ⌊r 1⌋
          ((hjShintaniArgCompanion r β x 0 - 1 : ℝ) : ℂ) (x 0 : ℂ) *
        ∏ n ∈ Finset.range N,
          sigmaSBase (hjShintaniArgCompanion r β x n - 1) (x n) := by
  dsimp only
  let r' := ratVecAction
    (hjCycleMatrix β N : SL(2, ℤ)) r
  have hw (n : ℕ) : hjShintaniArgCompanion r' β x n =
      hjShintaniArgCompanion r β x n :=
    hjShintaniArgCompanion_congr (ratVecAction_sub_intVec_of_mem_gammaSubgroup hA) β x n
  have h := wordSigmaS_hjCycleMatrix_mul_qPochhammerFin hβ hx hxirr hxpos hr N
    (r := r') rfl h0
  rw [hxN] at h
  simp_rw [hw] at h
  rw [hjShintaniArgCompanion_of_mem_gammaSubgroup hA hxN] at h
  let f : ℕ → ℂ := fun n ↦
    sigmaSBase (hjShintaniArgCompanion r β x n - 1) (x n)
  have hf0 : f 0 ≠ 0 := by
    change sigmaSBase (hjShintaniArgCompanion r β x 0 - 1) (x 0) ≠ 0
    rw [sigmaSBase_eq_exp_div]
    exact div_ne_zero (Complex.exp_ne_zero _)
      (by rw [sub_add_cancel]; exact_mod_cast
        doubleSine_ne_zero (hjShintaniArgCompanion r β x 0) (x 0) 1)
  have hfN : f N = f 0 := by
    simp only [f]
    rw [hjShintaniArgCompanion_of_mem_gammaSubgroup hA hxN, hxN]
  rw [prod_range_succ_eq_of_last_eq_first hf0 hfN] at h
  exact h
private lemma div_eq_of_boundary_products {w d l b p : ℂ} (hl : l ≠ 0) (hd : d ≠ 0)
    (hwalk : w * l = b * p) (hboundary : l * d = b) : w / d = p := by
  rw [div_eq_iff hd]
  apply mul_right_cancel₀ hl
  rw [mul_assoc, hwalk, ← hboundary]
  ring
theorem sfModularCocycleReal_hjCycleMatrix_eq_prod {β : ℝ} (hβ : Irrational β)
    {x : ℕ → ℝ} (hx : IsHJCompanion β x) (hxirr : ∀ n, Irrational (x n))
    (hxpos : ∀ n, 0 < x n) {N : ℕ} (hxN : x N = x 0) {r : Fin 2 → ℚ}
    (hr : ¬ IsIntegralIndex r)
    (hA : (hjCycleMatrix β N : SL(2, ℤ)) ∈ gammaSubgroup r)
    (h0 : 0 ≤ (hjCycleMatrix β N) 1 0) :
    sfModularCocycleReal r (hjCycleMatrix β N) hA h0 (x 0) =
      ∏ n ∈ Finset.range N, sigmaSBase (hjShintaniArgCompanion r β x n - 1) (x n) := by
  let A := hjCycleMatrix β N
  let r' := ratVecAction ((A : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) r
  have hwalk := wordSigmaS_hjCycleMatrix_closed hβ hx hxirr hxpos hxN hr hA h0
  dsimp only at hwalk
  have hboundary : qPochhammerFin ⌊r' 1⌋
          ((hjShintaniArgCompanion r β x 0 - 1 : ℝ) : ℂ) (x 0 : ℂ) *
        qPochhammerFin
          (nQPInt r ((A : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)))
          (((fracSymplecticFormRat r (x 0) : ℝ) : ℂ) /
            ((fltDenominator ((A : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) (x 0) : ℝ) : ℂ))
          ((flt ((A : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) (x 0) : ℝ) : ℂ) =
      qPochhammerFin ⌊r 1⌋
        ((hjShintaniArgCompanion r β x 0 - 1 : ℝ) : ℂ) (x 0 : ℂ) := by
    simpa only [A, r'] using qPochhammerFin_hjCycle_boundary hx (hxirr 0) hxN hr hA
  have hleft : qPochhammerFin ⌊r' 1⌋
      ((hjShintaniArgCompanion r β x 0 - 1 : ℝ) : ℂ) (x 0 : ℂ) ≠ 0 :=
    qPochhammerFin_ne_zero_of_forall_factor_ne_zero _ _ _
      (sigmaSLatticeFree_hjShintaniArgCompanion_sub_one hr β (hxirr 0)).one_sub_exp_ne_zero
  have hden : fltDenominator
      ((A : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) (x 0) ≠ 0 := by
    rw [hx.fltDenominator_hjCycleMatrix_of_eq hxN]
    exact (Finset.prod_pos fun i _ ↦ hxpos (i + 1)).ne'
  have hdenqp := qPochhammerFin_nQPInt_ne_zero_of_irrational hr
    (((A : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ))) (hxirr 0) hden
  rw [sfModularCocycleReal_eq_of_not_isIntegralIndex hr]
  change wordSigmaS (fracSymplecticFormRat r (x 0)) (x 0) A h0 / _ = _
  exact div_eq_of_boundary_products hleft hdenqp hwalk hboundary
theorem starkTangedalYamamotoConj_mul_sfModularCocycleReal {β : ℝ} (hβ : Irrational β)
    {x : ℕ → ℝ} (hx : IsHJCompanion β x) (hxirr : ∀ n, Irrational (x n))
    (hxpos : ∀ n, 0 < x n) {N : ℕ} (hxN : x N = x 0) {r : Fin 2 → ℚ}
    (hr : ¬ IsIntegralIndex r)
    (hA : (hjCycleMatrix β N : SL(2, ℤ)) ∈ gammaSubgroup r)
    (h0 : 0 ≤ (hjCycleMatrix β N) 1 0) :
    (starkTangedalYamamotoConj r β x N : ℂ) *
        sfModularCocycleReal r (hjCycleMatrix β N) hA h0 (x 0) =
      Complex.exp (2 * π * I * ((∑ n ∈ Finset.range N,
        ((x n - 3 + (x n)⁻¹) / 24 +
          (x n - hjShintaniArgCompanion r β x n) * (1 - hjShintaniArgCompanion r β x n) /
            (4 * x n)) : ℝ) : ℂ)) := by
  rw [sfModularCocycleReal_hjCycleMatrix_eq_prod hβ hx hxirr hxpos hxN hr hA h0]
  rw [starkTangedalYamamotoConj, Complex.ofReal_prod, ← Finset.prod_mul_distrib]
  have hfactor (n : ℕ) :
      (doubleSine' (hjShintaniArgCompanion r β x n) (x n) : ℂ) *
          sigmaSBase (hjShintaniArgCompanion r β x n - 1) (x n) =
        Complex.exp (sfExpArg (hjShintaniArgCompanion r β x n - 1) (x n)) := by
    rw [sigmaSBase_eq_exp_div, sub_add_cancel]
    field_simp [doubleSine_ne_zero]
  simp_rw [hfactor]
  rw [← Complex.exp_sum]
  congr 1
  simp_rw [sfExpArg_sub_one _ _ (hxpos _).ne']
  rw [← Finset.mul_sum, ← Complex.ofReal_sum]
theorem starkTangedalYamamoto_mul_sfModularCocycleReal {β : ℝ} (hβ : Irrational β) (hβ1 : 1 < β)
    {N : ℕ} (hN : hjPeriod β N = β) {r : Fin 2 → ℚ} (hr : ¬ IsIntegralIndex r)
    (hA : (hjCycleMatrix β N : SL(2, ℤ)) ∈ gammaSubgroup r)
    (h0 : 0 ≤ (hjCycleMatrix β N) 1 0) :
    (starkTangedalYamamoto r β N : ℂ) * sfModularCocycleReal r (hjCycleMatrix β N) hA h0 β =
      Complex.exp (2 * π * I * ((hjGamma β N / 24 + hjLambda r β N / 4 : ℝ) : ℂ)) := by
  have h := starkTangedalYamamotoConj_mul_sfModularCocycleReal hβ (isHJCompanion_hjPeriod hβ)
    (irrational_hjPeriod hβ) (fun n => zero_lt_one.trans (one_lt_hjPeriod hβ hβ1 n)) hN hr hA h0
  rw [hjPeriod_zero] at h
  have hU : starkTangedalYamamotoConj r β (hjPeriod β) N = starkTangedalYamamoto r β N := rfl
  rw [hU] at h
  rw [h]
  congr 3
  unfold hjGamma hjLambda
  rw [Finset.sum_add_distrib, Finset.sum_div]
  congr 1
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro n _
  simp only [hjShintaniArg_eq_hjShintaniArgCompanion]
  ring
theorem hjGamma_eq_rademacherInvariant {β : ℝ} (hβ : Irrational β) {N : ℕ}
    (hN : hjPeriod β N = β) :
    hjGamma β N = (rademacherInvariant (hjCycleMatrix β N) : ℝ) := by
  have h0 := lowerLeft_hjCycleMatrix_nonneg hβ N
  have hterm : (hjCycleMatrix β N) 1 0 = 0 → 0 < (hjCycleMatrix β N) 0 0 := by
    intro hz
    have hN0 : N = 0 := by
      by_contra hn
      have hp := lowerLeft_hjCycleMatrix_pos hβ hn
      rw [hz] at hp
      omega
    subst N
    simp
  have htr := trace_pos_of_flt_eq_self (flt_hjCycleMatrix_of_hjPeriod_eq hβ hN)
    (fltDenominator_hjCycleMatrix_pos_of_hjPeriod_eq hβ hN)
  calc
    hjGamma β N = (wordRademacher (hjCycleMatrix β N) h0 : ℝ) :=
      hjGamma_eq_wordRademacher hβ hN h0
    _ = (rademacherInvariant (hjCycleMatrix β N) : ℝ) := by
      exact_mod_cast wordRademacher_eq_rademacherInvariant
        (hjCycleMatrix β N) h0 hterm htr
theorem starkTangedalYamamoto_mul_neg {β : ℝ} (hβ : Irrational β) (hβ1 : 1 < β) {N : ℕ}
    (hN : hjPeriod β N = β) {r : Fin 2 → ℚ} (hr : ¬ IsIntegralIndex r)
    (hA : (hjCycleMatrix β N : SL(2, ℤ)) ∈ gammaSubgroup r) :
    starkTangedalYamamoto r β N * starkTangedalYamamoto (-r) β N = 1 := by
  let A := hjCycleMatrix β N
  have h0 : 0 ≤ A 1 0 := lowerLeft_hjCycleMatrix_nonneg hβ N
  have hrneg : ¬ IsIntegralIndex (-r) := (isIntegralIndex_neg_iff r).not.mpr hr
  have hpos : 0 < starkTangedalYamamoto r β N * starkTangedalYamamoto (-r) β N :=
    mul_pos (starkTangedalYamamoto_pos r β N) (starkTangedalYamamoto_pos (-r) β N)
  have hcocycle : ‖sfModularCocycleReal r A hA h0 β *
      sfModularCocycleReal (-r) A (neg_mem_gammaSubgroup hA) h0 β‖ = 1 :=
    norm_sfModularCocycleReal_mul_neg_of_flt_eq_self hβ hA h0
      (fltDenominator_hjCycleMatrix_pos_of_hjPeriod_eq hβ hN)
      (flt_hjCycleMatrix_of_hjPeriod_eq hβ hN)
      (sigmaSLatticeFree_fracSymplecticFormRat hβ hr)
  have hmul :
      ((starkTangedalYamamoto r β N * starkTangedalYamamoto (-r) β N : ℝ) : ℂ) *
          (sfModularCocycleReal r A hA h0 β *
            sfModularCocycleReal (-r) A (neg_mem_gammaSubgroup hA) h0 β) =
        Complex.exp (2 * π * I * ((hjGamma β N / 24 + hjLambda r β N / 4 : ℝ) : ℂ)) *
          Complex.exp (2 * π * I * ((hjGamma β N / 24 + hjLambda (-r) β N / 4 : ℝ) : ℂ)) := by
    rw [← starkTangedalYamamoto_mul_sfModularCocycleReal hβ hβ1 hN hr hA h0,
      ← starkTangedalYamamoto_mul_sfModularCocycleReal hβ hβ1 hN hrneg
        (neg_mem_gammaSubgroup hA) h0]
    push_cast
    ring
  have hnorm := congrArg norm hmul
  rw [norm_mul, hcocycle, mul_one, Complex.norm_real, Real.norm_of_nonneg hpos.le] at hnorm
  simpa [norm_mul, Complex.norm_exp] using hnorm
theorem sfModularCocycleReal_mul_neg_hjCycleMatrix {β : ℝ} (hβ : Irrational β) (hβ1 : 1 < β)
    {N : ℕ} (hN : hjPeriod β N = β) {r : Fin 2 → ℚ} (hr : ¬ IsIntegralIndex r)
    (hA : (hjCycleMatrix β N : SL(2, ℤ)) ∈ gammaSubgroup r)
    (h0 : 0 ≤ (hjCycleMatrix β N) 1 0) :
    sfModularCocycleReal r (hjCycleMatrix β N) hA h0 β *
        sfModularCocycleReal (-r) (hjCycleMatrix β N) (neg_mem_gammaSubgroup hA) h0 β =
      Complex.exp (2 * π * I * ((hjGamma β N / 12 + hjLambda r β N / 2 : ℝ) : ℂ)) := by
  have hrneg : ¬ IsIntegralIndex (-r) := (isIntegralIndex_neg_iff r).not.mpr hr
  have hpos := starkTangedalYamamoto_mul_sfModularCocycleReal
    hβ hβ1 hN hr hA h0
  have hneg := starkTangedalYamamoto_mul_sfModularCocycleReal
    hβ hβ1 hN hrneg (neg_mem_gammaSubgroup hA) h0
  have hunit := starkTangedalYamamoto_mul_neg hβ hβ1 hN hr hA
  calc
    sfModularCocycleReal r (hjCycleMatrix β N) hA h0 β *
        sfModularCocycleReal (-r) (hjCycleMatrix β N) (neg_mem_gammaSubgroup hA) h0 β =
      (((starkTangedalYamamoto r β N * starkTangedalYamamoto (-r) β N : ℝ) : ℂ) *
        (sfModularCocycleReal r (hjCycleMatrix β N) hA h0 β *
          sfModularCocycleReal (-r) (hjCycleMatrix β N)
            (neg_mem_gammaSubgroup hA) h0 β)) := by rw [hunit]; simp
    _ = ((starkTangedalYamamoto r β N : ℂ) *
            sfModularCocycleReal r (hjCycleMatrix β N) hA h0 β) *
          ((starkTangedalYamamoto (-r) β N : ℂ) *
            sfModularCocycleReal (-r) (hjCycleMatrix β N)
              (neg_mem_gammaSubgroup hA) h0 β) := by
      push_cast
      ring
    _ = Complex.exp
          (2 * π * I * ((hjGamma β N / 24 + hjLambda r β N / 4 : ℝ) : ℂ)) *
        Complex.exp
          (2 * π * I * ((hjGamma β N / 24 + hjLambda (-r) β N / 4 : ℝ) : ℂ)) := by
      rw [hpos, hneg]
    _ = Complex.exp
        (2 * π * I * ((hjGamma β N / 24 + hjLambda r β N / 4 : ℝ) : ℂ) +
          2 * π * I * ((hjGamma β N / 24 + hjLambda (-r) β N / 4 : ℝ) : ℂ)) := by
      rw [Complex.exp_add]
    _ = Complex.exp
        (2 * π * I * ((hjGamma β N / 12 + hjLambda r β N / 2 : ℝ) : ℂ)) := by
      rw [hjLambda_neg hr hβ hA]
      push_cast
      ring_nf
theorem sfModularCocycleReal_div_neg_hjCycleMatrix {β : ℝ} (hβ : Irrational β) (hβ1 : 1 < β)
    {N : ℕ} (hN : hjPeriod β N = β) {r : Fin 2 → ℚ} (hr : ¬ IsIntegralIndex r)
    (hA : (hjCycleMatrix β N : SL(2, ℤ)) ∈ gammaSubgroup r)
    (h0 : 0 ≤ (hjCycleMatrix β N) 1 0) :
    sfModularCocycleReal r (hjCycleMatrix β N) hA h0 β /
        sfModularCocycleReal (-r) (hjCycleMatrix β N) (neg_mem_gammaSubgroup hA) h0 β =
      (((starkTangedalYamamoto r β N ^ 2)⁻¹ : ℝ) : ℂ) := by
  let U := starkTangedalYamamoto r β N
  let Uneg := starkTangedalYamamoto (-r) β N
  let phase := Complex.exp (2 * π * I * ((hjGamma β N / 24 + hjLambda r β N / 4 : ℝ) : ℂ))
  have hpos : (U : ℂ) * sfModularCocycleReal r (hjCycleMatrix β N) hA h0 β = phase :=
    starkTangedalYamamoto_mul_sfModularCocycleReal hβ hβ1 hN hr hA h0
  have hneg : (Uneg : ℂ) *
      sfModularCocycleReal (-r) (hjCycleMatrix β N) (neg_mem_gammaSubgroup hA) h0 β = phase := by
    rw [starkTangedalYamamoto_mul_sfModularCocycleReal hβ hβ1 hN
      ((isIntegralIndex_neg_iff r).not.mpr hr) (neg_mem_gammaSubgroup hA) h0,
      hjLambda_neg hr hβ hA]
  have hunitC : (U : ℂ) * (Uneg : ℂ) = 1 := by
    exact_mod_cast starkTangedalYamamoto_mul_neg hβ hβ1 hN hr hA
  have hU : (U : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (starkTangedalYamamoto_pos _ _ _).ne'
  have hUneg : (Uneg : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (starkTangedalYamamoto_pos _ _ _).ne'
  have hvpos : sfModularCocycleReal r (hjCycleMatrix β N) hA h0 β = phase / (U : ℂ) := by
    apply (eq_div_iff hU).2
    simpa [mul_comm] using hpos
  have hvneg : sfModularCocycleReal (-r) (hjCycleMatrix β N) (neg_mem_gammaSubgroup hA) h0 β =
      phase / (Uneg : ℂ) := by
    apply (eq_div_iff hUneg).2
    simpa [mul_comm] using hneg
  have hUneg_eq : (Uneg : ℂ) = (U : ℂ)⁻¹ := eq_inv_of_mul_eq_one_right hunitC
  have hphase : phase ≠ 0 := Complex.exp_ne_zero _
  rw [hvpos, hvneg]
  calc
    (phase / (U : ℂ)) / (phase / (Uneg : ℂ)) = (Uneg : ℂ) / (U : ℂ) := by
      field_simp [hU, hUneg, hphase]
    _ = ((U : ℂ) ^ 2)⁻¹ := by rw [hUneg_eq]; simp [div_eq_mul_inv, pow_two]
    _ = (((U ^ 2)⁻¹ : ℝ) : ℂ) := by rw [Complex.ofReal_inv, Complex.ofReal_pow]
end SIC
end
end

section
noncomputable section
open scoped MatrixGroups
namespace SIC
variable {K : Type*} [Field K] [NumberField K] [NumberField.IsTotallyReal K]
variable {F : RealQuadraticFieldData K}
private theorem exists_zpow_hjCycleMatrix_of_reduced_pair {x y : ℝ} {t n : ℚ}
    (hx : x ^ 2 = t * x - n) (hy : y ^ 2 = t * y - n)
    (hirr : Irrational x) (hx1 : 1 < x) (hy01 : y ∈ Set.Ioo 0 1)
    {B : SL(2, ℤ)} (hfix : flt (B : (Matrix (Fin 2) (Fin 2) ℤ)) x = x)
    (hj : 0 < fltDenominator (B : (Matrix (Fin 2) (Fin 2) ℤ)) x) :
    ∃ m : ℤ, B = hjCycleMatrix x (Function.minimalPeriod hjRotate x) ^ m := by
  have hxy : x ≠ y := ne_of_gt (hy01.2.trans hx1)
  have hfix' := flt_eq_self_of_flt_eq_self_of_sq_eq hx hy hxy hirr hfix
  have hj' : 0 < fltDenominator (B : (Matrix (Fin 2) (Fin 2) ℤ)) y := by
    nlinarith [fltDenominator_mul_fltDenominator_eq_one_of_sq_eq hx hy hxy hirr hfix]
  exact BinaryQF.exists_zpow_eq_of_flt_eq_self_of_sq_eq
    hx hy hirr hx1 hy01 hfix hfix' hj hj'
private theorem exists_hjCycleMatrix_eq_of_zpow {x : ℝ} (hirr : Irrational x)
    (hx1 : 1 < x) {ℓ : ℕ} (hℓpos : 0 < ℓ) (hℓ : hjPeriod x ℓ = x)
    {B : SL(2, ℤ)} {m : ℤ}
    (hm : B = hjCycleMatrix x ℓ ^ m)
    (hjB : 1 < fltDenominator (B : (Matrix (Fin 2) (Fin 2) ℤ)) x) :
    ∃ N : ℕ, 0 < N ∧ hjPeriod x N = x ∧ B = hjCycleMatrix x N := by
  let P := hjCycleMatrix x ℓ
  have hPden : 1 < fltDenominator (P : (Matrix (Fin 2) (Fin 2) ℤ)) x :=
    one_lt_fltDenominator_hjCycleMatrix_of_hjPeriod_eq hirr hx1 hℓpos hℓ
  have hmpos : 0 < m := by
    by_contra hn
    have hle := zpow_le_one_of_nonpos₀ hPden.le (le_of_not_gt hn)
    have hPfix : flt (P : (Matrix (Fin 2) (Fin 2) ℤ)) x = x :=
      flt_hjCycleMatrix_of_hjPeriod_eq hirr hℓ
    rw [hm, fltDenominator_zpow_of_flt_eq_self (zero_lt_one.trans hPden).ne' hPfix]
      at hjB
    exact (not_le_of_gt hjB) hle
  let k := m.toNat
  have hk : 0 < k := by dsimp [k]; omega
  have hmk : m = (k : ℤ) := by dsimp [k]; omega
  rw [hmk, zpow_natCast] at hm
  refine ⟨ℓ * k, Nat.mul_pos hℓpos hk, hjPeriod_mul_of_hjPeriod_eq hℓ k, ?_⟩
  rw [hjCycleMatrix_mul_of_hjPeriod_eq hℓ]
  exact hm
theorem exists_hjCycleMatrix_conj {τ : K}
    (hτ : realEmbeddingAt K F.otherPlace τ ≠ realEmbeddingAt K F.place τ) {A : SL(2, ℤ)}
    (hfix : flt (A : (Matrix (Fin 2) (Fin 2) ℤ)) (realEmbeddingAt K F.place τ) = realEmbeddingAt K F.place τ)
    (hjA : 1 < fltDenominator (A : (Matrix (Fin 2) (Fin 2) ℤ)) (realEmbeddingAt K F.place τ)) :
    ∃ (R : SL(2, ℤ)) (N : ℕ), 0 < N ∧
      0 < fltDenominator (R : (Matrix (Fin 2) (Fin 2) ℤ)) (realEmbeddingAt K F.place τ) ∧
      1 < flt (R : (Matrix (Fin 2) (Fin 2) ℤ)) (realEmbeddingAt K F.place τ) ∧
      hjPeriod (flt (R : (Matrix (Fin 2) (Fin 2) ℤ)) (realEmbeddingAt K F.place τ)) N =
        flt (R : (Matrix (Fin 2) (Fin 2) ℤ)) (realEmbeddingAt K F.place τ) ∧
      R * A * R⁻¹ = hjCycleMatrix (flt (R : (Matrix (Fin 2) (Fin 2) ℤ)) (realEmbeddingAt K F.place τ)) N := by
  let β := realEmbeddingAt K F.place τ
  obtain ⟨R, hRx, hRy, hjR⟩ := F.exists_flt_reduced hτ
  let τ' := flt (R : (Matrix (Fin 2) (Fin 2) ℤ)) τ
  let x := flt (R : (Matrix (Fin 2) (Fin 2) ℤ)) β
  let y := realEmbeddingAt K F.otherPlace τ'
  have hx1 : 1 < x := by simpa only [x, β, τ', map_flt] using hRx
  have hy01 : y ∈ Set.Ioo 0 1 := hRy
  have hirr : Irrational x := by
    have hne : realEmbeddingAt K F.otherPlace τ' ≠ realEmbeddingAt K F.place τ' :=
      ne_of_lt (hy01.2.trans hRx)
    simpa only [x, β, τ', map_flt] using
      (irrational_realEmbeddingAt_of_ne hne.symm)
  have hperiodic : x ∈ Function.periodicPts hjRotate := by
    simpa only [x, β, τ', map_flt] using F.mem_periodicPts_hjRotate hRx hRy
  let ℓ := Function.minimalPeriod hjRotate x
  have hℓpos : 0 < ℓ := Function.minimalPeriod_pos_of_mem_periodicPts hperiodic
  have hℓ : hjPeriod x ℓ = x := hjPeriod_minimalPeriod x
  let B := R * A * R⁻¹
  have hjA0 : 0 < fltDenominator (A : (Matrix (Fin 2) (Fin 2) ℤ)) β :=
    zero_lt_one.trans hjA
  have hBfix : flt (B : (Matrix (Fin 2) (Fin 2) ℤ)) x = x :=
    flt_mul_mul_inv_of_flt_eq_self R hjR.ne' hjA0.ne' hfix
  have hBden : 1 < fltDenominator (B : (Matrix (Fin 2) (Fin 2) ℤ)) x := by
    rw [fltDenominator_mul_mul_inv_of_flt_eq_self R hjR.ne' hjA0.ne' hfix]
    exact hjA
  have hx := map_sq_eq_trace_mul_sub_norm F.finrank_eq_two
    (realEmbeddingAt K F.place) τ'
  have hy := map_sq_eq_trace_mul_sub_norm F.finrank_eq_two
    (realEmbeddingAt K F.otherPlace) τ'
  have hx' : x ^ 2 = ((Algebra.trace ℚ K τ' : ℚ) : ℝ) * x -
      ((Algebra.norm ℚ τ' : ℚ) : ℝ) := by simpa only [x, β, τ', map_flt] using hx
  have hy' : y ^ 2 = ((Algebra.trace ℚ K τ' : ℚ) : ℝ) * y -
      ((Algebra.norm ℚ τ' : ℚ) : ℝ) := hy
  obtain ⟨m, hm⟩ := exists_zpow_hjCycleMatrix_of_reduced_pair
    hx' hy' hirr hx1 hy01 hBfix (zero_lt_one.trans hBden)
  obtain ⟨N, hNpos, hN, hBN⟩ := exists_hjCycleMatrix_eq_of_zpow
    hirr hx1 hℓpos hℓ hm hBden
  exact ⟨R, N, hNpos, hjR, hx1, hN, hBN⟩
private theorem hjGamma_mul_of_hjPeriod_eq {β : ℝ} {N : ℕ}
    (hN : hjPeriod β N = β) (n : ℕ) :
    hjGamma β (N * n) = n * hjGamma β N := by
  have hadd (m : ℕ) (hm : hjPeriod β m = β) :
      hjGamma β (m + N) = hjGamma β m + hjGamma β N := by
    unfold hjGamma
    rw [Finset.sum_range_add]
    simp only [hjPeriod_add_of_hjPeriod_eq hm]
  induction n with
  | zero => simp [hjGamma]
  | succ n ih =>
      rw [Nat.mul_succ, hadd (N * n) (hjPeriod_mul_of_hjPeriod_eq hN n), ih]
      push_cast
      ring
theorem rademacherInvariant_pow_of_flt_eq_self {τ : K}
    (hτ : realEmbeddingAt K F.otherPlace τ ≠ realEmbeddingAt K F.place τ) {A : SL(2, ℤ)}
    (hfix : flt (A : (Matrix (Fin 2) (Fin 2) ℤ)) (realEmbeddingAt K F.place τ) = realEmbeddingAt K F.place τ)
    (hjA : 1 < fltDenominator (A : (Matrix (Fin 2) (Fin 2) ℤ)) (realEmbeddingAt K F.place τ)) (n : ℕ) :
    rademacherInvariant (A ^ n) = n * rademacherInvariant A := by
  obtain ⟨R, N, _, _, _, hN, hconj⟩ := exists_hjCycleMatrix_conj hτ hfix hjA
  let β := realEmbeddingAt K F.place τ
  let x := flt (R : (Matrix (Fin 2) (Fin 2) ℤ)) β
  have hirr : Irrational x := Irrational.flt (irrational_realEmbeddingAt_of_ne hτ.symm) R
  have hperiod : hjPeriod x (N * n) = x := hjPeriod_mul_of_hjPeriod_eq hN n
  have hgamma : (rademacherInvariant (hjCycleMatrix x (N * n)) : ℝ) =
      (n : ℝ) * (rademacherInvariant (hjCycleMatrix x N) : ℝ) := by
    rw [← hjGamma_eq_rademacherInvariant hirr hperiod,
      ← hjGamma_eq_rademacherInvariant hirr hN,
      hjGamma_mul_of_hjPeriod_eq hN]
  calc
    rademacherInvariant (A ^ n) = rademacherInvariant (R * A ^ n * R⁻¹) :=
      (rademacherInvariant_conj R (A ^ n)).symm
    _ = rademacherInvariant (hjCycleMatrix x (N * n)) := by
      rw [← conj_pow, hconj, hjCycleMatrix_mul_of_hjPeriod_eq hN]
    _ = n * rademacherInvariant (hjCycleMatrix x N) := by exact_mod_cast hgamma
    _ = n * rademacherInvariant A := by rw [← hconj, rademacherInvariant_conj]
theorem etaMultiplier_pow_of_flt_eq_self {τ : K}
    (hτ : realEmbeddingAt K F.otherPlace τ ≠ realEmbeddingAt K F.place τ) {A : SL(2, ℤ)}
    (hfix : flt (A : (Matrix (Fin 2) (Fin 2) ℤ)) (realEmbeddingAt K F.place τ) = realEmbeddingAt K F.place τ)
    (hjA : 1 < fltDenominator (A : (Matrix (Fin 2) (Fin 2) ℤ)) (realEmbeddingAt K F.place τ)) (n : ℕ) :
    etaMultiplier (A ^ n) = etaMultiplier A ^ n := by
  unfold etaMultiplier
  rw [rademacherInvariant_pow_of_flt_eq_self hτ hfix hjA]
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring
private theorem sfModularCocycleReal_conj_mul_neg_hjCycleMatrix {β : ℝ}
    (hβ : Irrational β) (hβ1 : 1 < β) {N : ℕ} (hN : hjPeriod β N = β)
    {r : Fin 2 → ℚ} (hr : ¬ IsIntegralIndex r)
    (hA : (hjCycleMatrix β N : SL(2, ℤ)) ∈ gammaSubgroup r)
    (h0 : 0 ≤ (hjCycleMatrix β N) 1 0) :
    starRingEnd ℂ (sfModularCocycleReal r (hjCycleMatrix β N) hA h0 β) *
      sfModularCocycleReal (-r) (hjCycleMatrix β N)
        (neg_mem_gammaSubgroup hA) h0 β = 1 := by
  let U := starkTangedalYamamoto r β N
  let Uneg := starkTangedalYamamoto (-r) β N
  let phase := Complex.exp (2 * Real.pi * Complex.I *
    ((hjGamma β N / 24 + hjLambda r β N / 4 : ℝ) : ℂ))
  have hpos : (U : ℂ) * sfModularCocycleReal r (hjCycleMatrix β N) hA h0 β = phase :=
    starkTangedalYamamoto_mul_sfModularCocycleReal hβ hβ1 hN hr hA h0
  have hneg : (Uneg : ℂ) * sfModularCocycleReal (-r) (hjCycleMatrix β N)
      (neg_mem_gammaSubgroup hA) h0 β = phase := by
    rw [starkTangedalYamamoto_mul_sfModularCocycleReal hβ hβ1 hN
      ((isIntegralIndex_neg_iff r).not.mpr hr) (neg_mem_gammaSubgroup hA) h0,
      hjLambda_neg hr hβ hA]
  have hunit : (U : ℂ) * (Uneg : ℂ) = 1 := by
    exact_mod_cast starkTangedalYamamoto_mul_neg hβ hβ1 hN hr hA
  have hstar : (U : ℂ) *
      starRingEnd ℂ (sfModularCocycleReal r (hjCycleMatrix β N) hA h0 β) =
        starRingEnd ℂ phase := by
    have h := congrArg (starRingEnd ℂ) hpos
    simpa only [map_mul, Complex.conj_ofReal] using h
  have hphase : starRingEnd ℂ phase * phase = 1 := by
    have hc : starRingEnd ℂ phase = phase⁻¹ := by
      dsimp [phase]
      rw [← Complex.exp_conj, ← Complex.exp_neg]
      simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
      ring_nf
    rw [hc, inv_mul_cancel₀ (Complex.exp_ne_zero _)]
  calc
    _ = ((U : ℂ) * (Uneg : ℂ)) *
        (starRingEnd ℂ (sfModularCocycleReal r (hjCycleMatrix β N) hA h0 β) *
          sfModularCocycleReal (-r) (hjCycleMatrix β N)
            (neg_mem_gammaSubgroup hA) h0 β) := by rw [hunit, one_mul]
    _ = ((U : ℂ) * starRingEnd ℂ (sfModularCocycleReal r
          (hjCycleMatrix β N) hA h0 β)) *
        ((Uneg : ℂ) * sfModularCocycleReal (-r) (hjCycleMatrix β N)
          (neg_mem_gammaSubgroup hA) h0 β) := by ring
    _ = starRingEnd ℂ phase * phase := by rw [hstar, hneg]
    _ = 1 := hphase
theorem sfModularCocycleRealTotal_conj_mul_neg {τ : K}
    (hτ : realEmbeddingAt K F.otherPlace τ ≠ realEmbeddingAt K F.place τ) {r : Fin 2 → ℚ}
    {A : SL(2, ℤ)} (hA : A ∈ gammaSubgroup r) (hr : ¬ IsIntegralIndex r)
    (hfix : flt (A : (Matrix (Fin 2) (Fin 2) ℤ)) (realEmbeddingAt K F.place τ) = realEmbeddingAt K F.place τ)
    (hjA : 1 < fltDenominator (A : (Matrix (Fin 2) (Fin 2) ℤ)) (realEmbeddingAt K F.place τ)) :
    starRingEnd ℂ (sfModularCocycleRealTotal r A hA (realEmbeddingAt K F.place τ)) *
        sfModularCocycleRealTotal (-r) A (neg_mem_gammaSubgroup hA)
          (realEmbeddingAt K F.place τ) = 1 := by
  obtain ⟨R, N, _, hjR, hx1, hN, hconj⟩ := exists_hjCycleMatrix_conj hτ hfix hjA
  let β := realEmbeddingAt K F.place τ
  let x := flt (R : (Matrix (Fin 2) (Fin 2) ℤ)) β
  let s := ratVecAction (R : (Matrix (Fin 2) (Fin 2) ℤ)) r
  have hirr : Irrational β := irrational_realEmbeddingAt_of_ne hτ.symm
  have hirr' : Irrational x := Irrational.flt hirr R
  have hs : ¬ IsIntegralIndex s := (isIntegralIndex_ratVecAction_iff R).not.mpr hr
  have hB : R * A * R⁻¹ ∈ gammaSubgroup s :=
    mul_mul_inv_mem_gammaSubgroup_ratVecAction hA R
  have hP : (hjCycleMatrix x N : SL(2, ℤ)) ∈ gammaSubgroup s := by
    rw [← hconj]
    exact hB
  have h0 : 0 ≤ (hjCycleMatrix x N) 1 0 := lowerLeft_hjCycleMatrix_nonneg hirr' N
  have hcycle := sfModularCocycleReal_conj_mul_neg_hjCycleMatrix hirr' hx1 hN hs hP h0
  have hpos := sfModularCocycleRealTotal_mul_mul_inv hA R hirr hr hfix
    (zero_lt_one.trans hjA) hjR
  have hneg := sfModularCocycleRealTotal_mul_mul_inv (neg_mem_gammaSubgroup hA) R hirr
    ((isIntegralIndex_neg_iff r).not.mpr hr) hfix (zero_lt_one.trans hjA) hjR
  rw [sfModularCocycleRealTotal_congr_index (ratVecAction_neg _ r) _
    (neg_mem_gammaSubgroup hB)] at hneg
  have hpos' : sfModularCocycleRealTotal s (hjCycleMatrix x N) hP x =
      sfModularCocycleRealTotal r A hA β := by
    simpa only [s, x, hconj] using hpos
  have hneg' : sfModularCocycleRealTotal (-s) (hjCycleMatrix x N)
      (neg_mem_gammaSubgroup hP) x =
        sfModularCocycleRealTotal (-r) A (neg_mem_gammaSubgroup hA) β := by
    simpa only [s, x, hconj] using hneg
  rw [← hpos', ← hneg',
    sfModularCocycleRealTotal_of_nonneg hP h0,
    sfModularCocycleRealTotal_of_nonneg (neg_mem_gammaSubgroup hP) h0]
  exact hcycle
theorem rademacherInvariant_eq_neg_of_mul_reflectionMatrix {A A' : SL(2, ℤ)}
    (h : (A' : (Matrix (Fin 2) (Fin 2) ℤ)) * reflectionMatrix = reflectionMatrix * (A : (Matrix (Fin 2) (Fin 2) ℤ))) :
    rademacherInvariant A' = -rademacherInvariant A := by
  have h00 : A' 0 0 = A 0 0 := by
    have h' := congrArg (fun M : (Matrix (Fin 2) (Fin 2) ℤ) => M 0 0) h
    simpa [reflectionMatrix, Matrix.mul_apply, Fin.sum_univ_two] using h'
  have h01 : A' 0 1 = -A 0 1 := by
    have h' := congrArg (fun M : (Matrix (Fin 2) (Fin 2) ℤ) => M 0 1) h
    simpa [reflectionMatrix, Matrix.mul_apply, Fin.sum_univ_two] using h'
  have h10 : A' 1 0 = -A 1 0 := by
    have h' := congrArg (fun M : (Matrix (Fin 2) (Fin 2) ℤ) => M 1 0) h
    have h'' : -A' 1 0 = A 1 0 := by
      simpa [reflectionMatrix, Matrix.mul_apply, Fin.sum_univ_two] using h'
    omega
  have h11 : A' 1 1 = A 1 1 := by
    have h' := congrArg (fun M : (Matrix (Fin 2) (Fin 2) ℤ) => M 1 1) h
    simpa [reflectionMatrix, Matrix.mul_apply, Fin.sum_univ_two] using h'
  by_cases hc : A 1 0 = 0
  · unfold rademacherInvariant
    simp only [h01, h10, h11, hc, neg_zero, ne_eq, not_true_eq_false, ↓reduceIte,
      Int.cast_neg, neg_div]
  · rw [rademacherInvariant_of_lowerLeft_ne_zero A' (by simpa [h10] using hc),
      rademacherInvariant_of_lowerLeft_ne_zero A hc]
    rw [h00, h10, h11, dedekindSum_neg_right]
    have hsign : -(A 1 0) * (A 0 0 + A 1 1) =
        -(A 1 0 * (A 0 0 + A 1 1)) := by ring
    rw [hsign, Int.sign_neg]
    push_cast
    simp only [Int.sign_neg, Int.cast_neg]
    ring
theorem etaMultiplier_eq_inv_of_mul_reflectionMatrix {A A' : SL(2, ℤ)}
    (h : (A' : (Matrix (Fin 2) (Fin 2) ℤ)) * reflectionMatrix = reflectionMatrix * (A : (Matrix (Fin 2) (Fin 2) ℤ))) :
    etaMultiplier A' = (etaMultiplier A)⁻¹ := by
  unfold etaMultiplier
  rw [rademacherInvariant_eq_neg_of_mul_reflectionMatrix h]
  simp only [Rat.cast_neg, mul_neg, Complex.exp_neg]
end SIC
end
end
