import Mathlib
import Conjectures.TwinPrimes.GouRatiosFixedShifts.ExtractKernels
import Conjectures.TwinPrimes.GouRatiosFixedShifts.ExtractionAux1

/- Adapted from Conjectures.Goldbach.GouRatiosLegendreChebyshev.Extraction in Goldbach-Proofs, revision a072e191a. -/

namespace GouLegendre

open Complex MeasureTheory Metric

noncomputable section

/-- The extraction operator applied to a bound for the three pieces of the ratios hypothesis
on the torus of radius `η / 2`. -/
theorem extraction_core (hRH : RiemannHypothesis) {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 50)
    (Q r B : ℝ)
    (hB : ∀ u v : ℂ, ‖u‖ ≤ η / 2 → ‖v‖ ≤ η / 2 →
      ‖Jint Q (η : ℂ) ((η : ℂ) + (r : ℂ) * I) u v -
          (Q : ℂ) * Yker ((η : ℂ) + u) ((η : ℂ) + (r : ℂ) * I + v) (η : ℂ)
            ((η : ℂ) + (r : ℂ) * I) -
          Yker (-((η : ℂ) + (r : ℂ) * I) - v) (-(η : ℂ) - u) (η : ℂ) ((η : ℂ) + (r : ℂ) * I) *
            Gint Q (η : ℂ) ((η : ℂ) + (r : ℂ) * I) u v‖ ≤ B) :
    ‖(∫ x in (0 : ℝ)..Q, Zl (1 / 2 + (η : ℂ) + (x : ℂ) * I) *
          Zl (1 / 2 + ((η : ℂ) + (r : ℂ) * I) + ((-x : ℝ) : ℂ) * I)) -
        (Q : ℂ) * Pfun (((2 * η : ℝ) : ℂ) + (r : ℂ) * I) -
        Cfun (((2 * η : ℝ) : ℂ) + (r : ℂ) * I) *
          Gint Q (η : ℂ) ((η : ℂ) + (r : ℂ) * I) 0 0‖ ≤ B / (η / 2) ^ 2 := by
  have hρ : (0 : ℝ) < η / 2 := by positivity
  have hρ' : η / 2 < 3 * η / 4 := by linarith
  have hne : ∀ s ∈ strip, riemannZeta s ≠ 0 := by
    intro s hs
    refine zeta_ne_zero_of_RH hRH hs.1 ?_
    rintro rfl
    have h := hs.2
    simp at h
  have ha : ((η : ℂ)).re = η := Complex.ofReal_re η
  have hb : ((η : ℂ) + (r : ℂ) * I).re = η := by simp
  have hsph : ∀ v ∈ sphere (0 : ℂ) (η / 2), ‖v‖ < 3 * η / 4 := by
    intro v hv
    rw [mem_sphere_zero_iff_norm] at hv
    linarith
  have hJ := extr_eq_of_deriv hρ hρ'
    (F := fun u v => Jint Q (η : ℂ) ((η : ℂ) + (r : ℂ) * I) u v)
    (F₁ := fun v => J1int Q (η : ℂ) ((η : ℂ) + (r : ℂ) * I) v)
    (fun v hv => Jint_differentiableOn hne hη hη' ha hb Q (hsph v hv))
    (fun v hv => Jint_deriv_zero hne hη hη' ha hb Q (hsph v hv))
    (J1int_differentiableOn hne hη hη' ha hb Q)
    (J1int_deriv_zero hne hη hη' ha hb Q)
  have hY1 := extr_Y1 hη hη' r
  have hQY1 := extr_const_mul hρ (Q : ℂ) hY1.1
  have hY2 := extr_Y2 hRH hη hη' r
    (fun u v => Gint Q (η : ℂ) ((η : ℂ) + (r : ℂ) * I) u v)
    (fun v hv => Gint_differentiableOn_left hη hη' ha hb Q (mem_ball_zero_iff.mp hv))
    (Gint_differentiableOn_right hη hη' ha hb Q)
  have h1 := extr_sub hρ hJ.1 hQY1.1
  have h2 := extr_sub hρ h1.1 hY2.1
  have hE := h2.2
  rw [h1.2, hQY1.2, hJ.2, hY1.2, hY2.2] at hE
  have hbound := extr_norm_le hρ
    (F := fun u v => Jint Q (η : ℂ) ((η : ℂ) + (r : ℂ) * I) u v -
          (Q : ℂ) * Yker ((η : ℂ) + u) ((η : ℂ) + (r : ℂ) * I + v) (η : ℂ)
            ((η : ℂ) + (r : ℂ) * I) -
          Yker (-((η : ℂ) + (r : ℂ) * I) - v) (-(η : ℂ) - u) (η : ℂ) ((η : ℂ) + (r : ℂ) * I) *
            Gint Q (η : ℂ) ((η : ℂ) + (r : ℂ) * I) u v) (B := B)
    (fun u hu v hv => hB u v (le_of_eq (mem_sphere_zero_iff_norm.mp hu))
      (le_of_eq (mem_sphere_zero_iff_norm.mp hv)))
  rw [hE] at hbound
  exact hbound

/-- Differentiating the ratios hypothesis in the numerator shifts (Cauchy extraction). -/
theorem extraction {ω : ℝ} (hRC : RC ω) (hRH : RiemannHypothesis) {η ε : ℝ} (hη : 0 < η)
    (hη' : η ≤ 1 / 50) (hε : 0 < ε) :
    ∃ C Q₀ : ℝ, 0 < C ∧ 2 ≤ Q₀ ∧ ∀ Q r : ℝ, Q₀ ≤ Q → |r| ≤ Q ^ (1 / 2 : ℝ) →
      ‖(∫ x in (0 : ℝ)..Q, Zl (((1 / 2 + η : ℝ) : ℂ) + (x : ℂ) * I) *
            Zl (((1 / 2 + η : ℝ) : ℂ) + (r : ℂ) * I - (x : ℂ) * I)) -
          (Q : ℂ) * Pfun (((2 * η : ℝ) : ℂ) + (r : ℂ) * I) -
          Cfun (((2 * η : ℝ) : ℂ) + (r : ℂ) * I) *
            ∫ x in (0 : ℝ)..Q, chi (((1 / 2 + η : ℝ) : ℂ) + (x : ℂ) * I) *
              chi (((1 / 2 + η : ℝ) : ℂ) + (r : ℂ) * I - (x : ℂ) * I)‖ ≤
        C * Q ^ (1 - ω + ε) := by
  obtain ⟨CR, Q₁, hCR, hQ₁, hR⟩ := hRC ε hε
  refine ⟨4 * CR / η ^ 2, max Q₁ (Real.exp (1 / η)), by positivity,
    le_max_of_le_left hQ₁, ?_⟩
  intro Q r hQ hr
  have hQ1 : Q₁ ≤ Q := (le_max_left _ _).trans hQ
  have hQe : Real.exp (1 / η) ≤ Q := (le_max_right _ _).trans hQ
  have hQpos : 0 < Q := lt_of_lt_of_le (Real.exp_pos _) hQe
  have hlog : 1 / η ≤ Real.log Q := (Real.le_log_iff_exp_le hQpos).mpr hQe
  have hlog' : 1 / Real.log Q ≤ η := by
    have h1 : 0 < 1 / η := by positivity
    have h2 : 1 / Real.log Q ≤ 1 / (1 / η) := one_div_le_one_div_of_le h1 hlog
    rwa [one_div_one_div] at h2
  have ha : ((η : ℂ)).re = η := Complex.ofReal_re η
  have hb : ((η : ℂ) + (r : ℂ) * I).re = η := by simp
  have hai : ((η : ℂ)).im = 0 := Complex.ofReal_im η
  have hbi : ((η : ℂ) + (r : ℂ) * I).im = r := by simp
  have hmin : min (1 / 100 : ℝ) (min (η / 2) (η / 2)) = η / 2 := by
    rw [min_self, min_eq_right (by linarith)]
  have hcore := extraction_core hRH hη hη' Q r (CR * Q ^ (1 - ω + ε)) (by
    intro u v hu hv
    exact (hR Q hQ1 (η : ℂ) ((η : ℂ) + (r : ℂ) * I) u v
      (by rw [ha]; exact hlog') (by rw [ha]; linarith)
      (by rw [hb]; exact hlog') (by rw [hb]; linarith)
      (by rw [hai, hbi, abs_zero, max_eq_right (abs_nonneg r)]; exact hr)
      (by rw [ha, hb, hmin]; exact hu) (by rw [ha, hb, hmin]; exact hv)).2)
  have e1 : (∫ x in (0 : ℝ)..Q, Zl (1 / 2 + (η : ℂ) + (x : ℂ) * I) *
        Zl (1 / 2 + ((η : ℂ) + (r : ℂ) * I) + ((-x : ℝ) : ℂ) * I)) =
      ∫ x in (0 : ℝ)..Q, Zl (((1 / 2 + η : ℝ) : ℂ) + (x : ℂ) * I) *
        Zl (((1 / 2 + η : ℝ) : ℂ) + (r : ℂ) * I - (x : ℂ) * I) := by
    refine intervalIntegral.integral_congr (fun x _ => ?_)
    have hA : (1 / 2 + (η : ℂ) + (x : ℂ) * I) = ((1 / 2 + η : ℝ) : ℂ) + (x : ℂ) * I := by
      push_cast
      ring
    have hB : (1 / 2 + ((η : ℂ) + (r : ℂ) * I) + ((-x : ℝ) : ℂ) * I) =
        ((1 / 2 + η : ℝ) : ℂ) + (r : ℂ) * I - (x : ℂ) * I := by
      push_cast
      ring
    simp only [hA, hB]
  have e2 : Gint Q (η : ℂ) ((η : ℂ) + (r : ℂ) * I) 0 0 =
      ∫ x in (0 : ℝ)..Q, chi (((1 / 2 + η : ℝ) : ℂ) + (x : ℂ) * I) *
        chi (((1 / 2 + η : ℝ) : ℂ) + (r : ℂ) * I - (x : ℂ) * I) := by
    unfold Gint
    refine intervalIntegral.integral_congr (fun x _ => ?_)
    have hA : (1 / 2 + (η : ℂ) + 0 + (x : ℂ) * I) = ((1 / 2 + η : ℝ) : ℂ) + (x : ℂ) * I := by
      push_cast
      ring
    have hB : (1 / 2 + ((η : ℂ) + (r : ℂ) * I) + 0 - (x : ℂ) * I) =
        ((1 / 2 + η : ℝ) : ℂ) + (r : ℂ) * I - (x : ℂ) * I := by
      push_cast
      ring
    simp only [hA, hB]
  rw [e1, e2] at hcore
  calc _ ≤ CR * Q ^ (1 - ω + ε) / (η / 2) ^ 2 := hcore
    _ = 4 * CR / η ^ 2 * Q ^ (1 - ω + ε) := by
      field_simp
      ring

end

end GouLegendre
