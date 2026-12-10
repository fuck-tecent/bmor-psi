import Mathlib
import Conjectures.TwinPrimes.GouRatiosFixedShifts.Extraction
import Conjectures.TwinPrimes.GouRatiosFixedShifts.Stirling
import Conjectures.TwinPrimes.GouRatiosFixedShifts.PCfun

/- Adapted from Conjectures.Goldbach.GouRatiosLegendreChebyshev.PairFormula in Goldbach-Proofs, revision a072e191a. -/

namespace GouLegendre

open Complex MeasureTheory

noncomputable section

theorem Zl_pair_continuous (hRH : RiemannHypothesis) {d : ℝ} (hd : 1 / 2 < d) (hd1 : d < 1)
    (r : ℝ) :
    Continuous fun t : ℝ => Zl ((d : ℂ) + (t : ℂ) * I) * Zl ((d : ℂ) + (r : ℂ) * I - (t : ℂ) * I) := by
  have h1 := Zl_line_continuous hRH hd hd1
  have h2 : Continuous fun t : ℝ => Zl ((d : ℂ) + (((r - t : ℝ)) : ℂ) * I) :=
    h1.comp (continuous_const.sub continuous_id)
  have h3 : (fun t : ℝ => Zl ((d : ℂ) + (r : ℂ) * I - (t : ℂ) * I)) =
      fun t : ℝ => Zl ((d : ℂ) + (((r - t : ℝ)) : ℂ) * I) := by
    funext t
    congr 1
    push_cast
    ring
  rw [← h3] at h2
  exact h1.mul h2

/-- The differentiated ratios formula on a block, with the power form of the swap term. -/
theorem pair_formula {ω : ℝ} (hω2 : ω ≤ 1) (hRC : RC ω) (hRH : RiemannHypothesis) {η ε : ℝ}
    (hη : 0 < η) (hη' : η ≤ 1 / 50) (hε : 0 < ε) :
    ∃ C Q₀ : ℝ, 0 < C ∧ 8 ≤ Q₀ ∧ ∀ H₁ H₂ r : ℝ, Q₀ ≤ H₁ → H₁ ≤ H₂ → H₂ ≤ 2 * H₁ →
      |r| ≤ H₁ ^ (1 / 2 : ℝ) →
      ‖(∫ t in H₁..H₂, Zl (((1 / 2 + η : ℝ) : ℂ) + (t : ℂ) * I) *
            Zl (((1 / 2 + η : ℝ) : ℂ) + (r : ℂ) * I - (t : ℂ) * I)) -
          Kmain H₁ H₂ (((2 * η : ℝ) : ℂ) + (r : ℂ) * I)‖ ≤
        C * H₂ ^ (1 - ω + ε) + C * (1 + |r|) ^ (1 + ε) := by
  obtain ⟨C₁, Q₁, hC₁, hQ₁, hE⟩ := extraction hRC hRH hη hη' hε
  obtain ⟨C₂, hC₂, hS⟩ := chi_pair_integral hη hη'
  obtain ⟨C₃, hC₃, hPC⟩ := PC_line_bound hRH (x₀ := 2 * η) (ε := ε) (by positivity) (by linarith) hε
  refine ⟨2 * C₁ + C₂ * C₃, max Q₁ 8, by positivity, le_max_right _ _, ?_⟩
  intro H₁ H₂ r hH₁ hH₁₂ hH₂ hr
  have hQ1 : Q₁ ≤ H₁ := le_trans (le_max_left _ _) hH₁
  have h8 : (8 : ℝ) ≤ H₁ := le_trans (le_max_right _ _) hH₁
  have hH₁pos : 0 < H₁ := by linarith
  have hH₂pos : 0 < H₂ := by linarith
  have hd : (1 / 2 : ℝ) < 1 / 2 + η := by linarith
  have hd1 : (1 / 2 + η : ℝ) < 1 := by linarith
  have hr2 : |r| ≤ H₂ ^ (1 / 2 : ℝ) :=
    le_trans hr (Real.rpow_le_rpow hH₁pos.le hH₁₂ (by norm_num))
  have hE1 := hE H₁ r hQ1 hr
  have hE2 := hE H₂ r (le_trans hQ1 hH₁₂) hr2
  have hS1 := hS H₁ H₂ r h8 hH₁₂ hH₂ hr
  obtain ⟨-, hCf⟩ := hPC r
  set f : ℝ → ℂ := fun t => Zl (((1 / 2 + η : ℝ) : ℂ) + (t : ℂ) * I) *
    Zl (((1 / 2 + η : ℝ) : ℂ) + (r : ℂ) * I - (t : ℂ) * I) with hf
  set g : ℝ → ℂ := fun x => chi (((1 / 2 + η : ℝ) : ℂ) + (x : ℂ) * I) *
    chi (((1 / 2 + η : ℝ) : ℂ) + (r : ℂ) * I - (x : ℂ) * I) with hg
  set z : ℂ := ((2 * η : ℝ) : ℂ) + (r : ℂ) * I with hz
  have hfc : Continuous f := Zl_pair_continuous hRH hd hd1 r
  have hgc : Continuous g := chi_pair_continuous (by linarith) hd1 r
  have hfI : ∀ a b : ℝ, IntervalIntegrable f volume a b := fun a b => hfc.intervalIntegrable a b
  have hgI : ∀ a b : ℝ, IntervalIntegrable g volume a b := fun a b => hgc.intervalIntegrable a b
  have hfsplit : (∫ t in H₁..H₂, f t) = (∫ t in (0 : ℝ)..H₂, f t) - ∫ t in (0 : ℝ)..H₁, f t :=
    (intervalIntegral.integral_interval_sub_left (hfI 0 H₂) (hfI 0 H₁)).symm
  have hgsplit : (∫ t in H₁..H₂, g t) = (∫ t in (0 : ℝ)..H₂, g t) - ∫ t in (0 : ℝ)..H₁, g t :=
    (intervalIntegral.integral_interval_sub_left (hgI 0 H₂) (hgI 0 H₁)).symm
  -- algebraic identity
  have hid : (∫ t in H₁..H₂, f t) - Kmain H₁ H₂ z =
      ((∫ x in (0 : ℝ)..H₂, f x) - (H₂ : ℂ) * Pfun z - Cfun z * ∫ x in (0 : ℝ)..H₂, g x) -
      ((∫ x in (0 : ℝ)..H₁, f x) - (H₁ : ℂ) * Pfun z - Cfun z * ∫ x in (0 : ℝ)..H₁, g x) +
      Cfun z * ((∫ x in H₁..H₂, g x) - Wfun H₁ H₂ z) := by
    rw [hfsplit, hgsplit]
    unfold Kmain
    push_cast
    ring
  rw [hid]
  have hpow : H₁ ^ (1 - ω + ε) ≤ H₂ ^ (1 - ω + ε) :=
    Real.rpow_le_rpow hH₁pos.le hH₁₂ (by linarith)
  have h1r : (0 : ℝ) ≤ 1 + |r| := by positivity
  have hmulr : (1 + |r|) ^ ε * (1 + |r|) = (1 + |r|) ^ (1 + ε) := by
    rw [add_comm 1 ε, Real.rpow_add_one (by positivity)]
  calc ‖((∫ x in (0 : ℝ)..H₂, f x) - (H₂ : ℂ) * Pfun z - Cfun z * ∫ x in (0 : ℝ)..H₂, g x) -
          ((∫ x in (0 : ℝ)..H₁, f x) - (H₁ : ℂ) * Pfun z - Cfun z * ∫ x in (0 : ℝ)..H₁, g x) +
          Cfun z * ((∫ x in H₁..H₂, g x) - Wfun H₁ H₂ z)‖
      ≤ ‖(∫ x in (0 : ℝ)..H₂, f x) - (H₂ : ℂ) * Pfun z - Cfun z * ∫ x in (0 : ℝ)..H₂, g x‖ +
          ‖(∫ x in (0 : ℝ)..H₁, f x) - (H₁ : ℂ) * Pfun z - Cfun z * ∫ x in (0 : ℝ)..H₁, g x‖ +
          ‖Cfun z‖ * ‖(∫ x in H₁..H₂, g x) - Wfun H₁ H₂ z‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul]
        gcongr
        exact norm_sub_le _ _
    _ ≤ C₁ * H₂ ^ (1 - ω + ε) + C₁ * H₁ ^ (1 - ω + ε) + (C₃ * (1 + |r|) ^ ε) * (C₂ * (1 + |r|)) := by
        gcongr
    _ ≤ C₁ * H₂ ^ (1 - ω + ε) + C₁ * H₂ ^ (1 - ω + ε) + (C₃ * (1 + |r|) ^ ε) * (C₂ * (1 + |r|)) := by
        gcongr
    _ = (2 * C₁) * H₂ ^ (1 - ω + ε) + (C₂ * C₃) * (1 + |r|) ^ (1 + ε) := by
        rw [← hmulr]; ring
    _ ≤ (2 * C₁ + C₂ * C₃) * H₂ ^ (1 - ω + ε) + (2 * C₁ + C₂ * C₃) * (1 + |r|) ^ (1 + ε) := by
        have hp1 : 0 ≤ H₂ ^ (1 - ω + ε) := Real.rpow_nonneg hH₂pos.le _
        have hp2 : 0 ≤ (1 + |r|) ^ (1 + ε) := Real.rpow_nonneg h1r _
        have hc1 : 0 ≤ C₂ * C₃ := by positivity
        have hc2 : 0 ≤ 2 * C₁ := by positivity
        nlinarith [mul_nonneg hc1 hp1, mul_nonneg hc2 hp2]

end

end GouLegendre
