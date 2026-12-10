import Mathlib
import Conjectures.Goldbach.GouRatiosLegendreChebyshev.ZetaBounds
import Conjectures.Goldbach.GouRatiosLegendreChebyshev.BlockEdge

namespace GouLegendre

open Complex MeasureTheory

noncomputable section

/-- The logarithmic derivative on the vertical line `Re s = d`. -/
def gline (d : ℝ) (t : ℝ) : ℂ := Zl ((d : ℂ) + (t : ℂ) * I)

theorem Bfun_eq_blockT (d H₁ H₂ τ : ℝ) : Bfun d H₁ H₂ τ = blockT (gline d) H₁ H₂ τ := rfl

theorem blockT_continuous {g : ℝ → ℂ} (hg : Continuous g) (a b : ℝ) :
    Continuous fun τ : ℝ => blockT g a b τ := by
  unfold blockT
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
  · fun_prop
  · exact continuous_const

theorem Wfun_norm_le_blk {H₁ H₂ : ℝ} (hH₁ : 8 ≤ H₁) (h12 : H₁ ≤ H₂) {z : ℂ} (hz : 0 ≤ z.re) :
    ‖Wfun H₁ H₂ z‖ ≤ H₂ - H₁ := by
  unfold Wfun
  have hb : ∀ x ∈ Set.uIoc H₁ H₂, ‖((x / (2 * Real.pi) : ℝ) : ℂ) ^ (-z)‖ ≤ 1 := by
    intro x hx
    rw [Set.uIoc_of_le h12] at hx
    have hpi : 0 < 2 * Real.pi := by positivity
    have hx1 : 1 ≤ x / (2 * Real.pi) := by
      rw [le_div_iff₀ hpi]
      have := Real.pi_le_four
      linarith [hx.1]
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
    apply Real.rpow_le_one_of_one_le_of_nonpos hx1
    simpa using hz
  have := intervalIntegral.norm_integral_le_of_norm_le_const hb
  rw [abs_of_nonneg (by linarith)] at this
  linarith [this]

theorem Kmain_line_bound {H₁ H₂ : ℝ} (hH₁ : 8 ≤ H₁) (h12 : H₁ ≤ H₂) {x₀ : ℝ} (hx₀ : 0 ≤ x₀)
    {r B : ℝ}
    (hP : ‖Pfun ((x₀ : ℂ) + (r : ℂ) * I)‖ ≤ B) (hC : ‖Cfun ((x₀ : ℂ) + (r : ℂ) * I)‖ ≤ B) :
    ‖Kmain H₁ H₂ ((x₀ : ℂ) + (r : ℂ) * I)‖ ≤ 2 * (H₂ - H₁) * B := by
  unfold Kmain
  have hB : 0 ≤ B := le_trans (norm_nonneg _) hP
  have hW : ‖Wfun H₁ H₂ ((x₀ : ℂ) + (r : ℂ) * I)‖ ≤ H₂ - H₁ :=
    Wfun_norm_le_blk hH₁ h12 (by simpa using hx₀)
  have h1 : ‖((H₂ - H₁ : ℝ) : ℂ)‖ = H₂ - H₁ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  calc ‖((H₂ - H₁ : ℝ) : ℂ) * Pfun ((x₀ : ℂ) + (r : ℂ) * I) +
        Cfun ((x₀ : ℂ) + (r : ℂ) * I) * Wfun H₁ H₂ ((x₀ : ℂ) + (r : ℂ) * I)‖
      ≤ ‖((H₂ - H₁ : ℝ) : ℂ)‖ * ‖Pfun ((x₀ : ℂ) + (r : ℂ) * I)‖ +
        ‖Cfun ((x₀ : ℂ) + (r : ℂ) * I)‖ * ‖Wfun H₁ H₂ ((x₀ : ℂ) + (r : ℂ) * I)‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul]
    _ ≤ (H₂ - H₁) * B + B * (H₂ - H₁) := by
        rw [h1]
        gcongr
    _ = 2 * (H₂ - H₁) * B := by ring

theorem gline_conj_shift (d t r : ℝ) :
    (starRingEnd ℂ) (gline d (t - r)) = Zl ((d : ℂ) + (r : ℂ) * I - (t : ℂ) * I) := by
  unfold gline
  rw [← Zl_conj]
  congr 1
  simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring


/-- Core estimate for a block: windowed mean square bounded by tested main term plus errors.
All analytic inputs are passed as hypotheses. -/
theorem block_core {d x₀ ω ε₁ C₁ C₃ Ck A K M H₁ H₂ τ₀ Bmain : ℝ}
    (hx₀ : 0 ≤ x₀) (hε₁ : 0 ≤ ε₁) (hε₁' : ε₁ ≤ 1)
    (hC₁ : 0 ≤ C₁) (hC₃ : 0 ≤ C₃) (hA0 : 0 ≤ A) (hK0 : 0 ≤ K)
    (hM : 1 ≤ M) (hH₁ : 8 ≤ H₁) (h12 : H₁ ≤ H₂)
    (hgc : Continuous (gline d))
    (hpair : ∀ r : ℝ, |r| ≤ 2 * M →
      ‖(∫ t in H₁..H₂, Zl ((d : ℂ) + (t : ℂ) * I) * Zl ((d : ℂ) + (r : ℂ) * I - (t : ℂ) * I)) -
        Kmain H₁ H₂ ((x₀ : ℂ) + (r : ℂ) * I)‖ ≤
        C₁ * H₂ ^ (1 - ω + ε₁) + C₁ * (1 + |r|) ^ (1 + ε₁))
    (hPC : ∀ r : ℝ, ‖Pfun ((x₀ : ℂ) + (r : ℂ) * I)‖ ≤ C₃ * (1 + |r|) ^ ε₁ ∧
      ‖Cfun ((x₀ : ℂ) + (r : ℂ) * I)‖ ≤ C₃ * (1 + |r|) ^ ε₁)
    (hA : ∀ t ∈ Set.Icc H₁ H₂, ‖gline d t‖ ≤ A)
    (hK : ∀ r : ℝ, |r| ≤ 2 * M → ∀ t ∈ Set.Icc H₁ H₂, ‖gline d (t - r)‖ ≤ K)
    (hKint : Integrable fun r : ℝ => phiM M (r : ℂ) * Complex.exp (I * (r : ℂ) * (τ₀ : ℂ)) *
      Kmain H₁ H₂ ((x₀ : ℂ) + (r : ℂ) * I))
    (hmainb : ‖∫ r : ℝ, phiM M (r : ℂ) * Complex.exp (I * (r : ℂ) * (τ₀ : ℂ)) *
      Kmain H₁ H₂ ((x₀ : ℂ) + (r : ℂ) * I)‖ ≤ Bmain)
    (hmom : ∀ a : ℝ, 0 ≤ a → a ≤ 2 →
      (∫ s : ℝ, phiR M s * (1 + |s|) ^ a ≤ Ck * M ^ (1 + a)) ∧
      (∫ s in {s : ℝ | 2 * M < |s|}, phiR M s * (1 + |s|) ^ a ≤
        Ck * M ^ (1 + a) * Real.exp (-M ^ 2 / 2))) :
    ∫ v in (τ₀ - 1 / M)..(τ₀ + 1 / M), ‖Bfun d H₁ H₂ v‖ ^ 2 ≤
      6 / M * (2 * Real.pi * (Bmain +
        ((2 * (A * K) + C₁) * (Ck * M ^ (1 + (1 + ε₁))) +
          C₁ * H₂ ^ (1 - ω + ε₁) * (Ck * M ^ (1 + (0 : ℝ))) +
          ((H₂ - H₁) * (A * A) + 2 * (H₂ - H₁) * C₃) *
            (Ck * M ^ (1 + ε₁) * Real.exp (-M ^ 2 / 2))))) := by
  have hM0 : 0 < M := by linarith
  set g : ℝ → ℂ := gline d with hg
  -- Step 1: restrict to the window
  have hBc : Continuous fun v : ℝ => ‖blockT g H₁ H₂ (τ₀ + v)‖ ^ 2 :=
    ((blockT_continuous hgc H₁ H₂).comp (continuous_const.add continuous_id)).norm.pow 2
  have hwin := window_integrable hM0 hgc h12 τ₀
  have hshift : (∫ v in (τ₀ - 1 / M)..(τ₀ + 1 / M), ‖Bfun d H₁ H₂ v‖ ^ 2) =
      ∫ v in (-(1 / M))..(1 / M), ‖blockT g H₁ H₂ (τ₀ + v)‖ ^ 2 := by
    rw [intervalIntegral.integral_comp_add_left (fun v => ‖blockT g H₁ H₂ v‖ ^ 2) τ₀]
    rw [← sub_eq_add_neg]
    rfl
  have hInv : (0 : ℝ) < 1 / M := by positivity
  have hstep1 : (M / 6) * (∫ v in (-(1 / M))..(1 / M), ‖blockT g H₁ H₂ (τ₀ + v)‖ ^ 2) ≤
      ∫ v : ℝ, PhiK M v * ‖blockT g H₁ H₂ (τ₀ + v)‖ ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    have hle : (-(1 / M)) ≤ 1 / M := by linarith
    calc (∫ v in (-(1 / M))..(1 / M), M / 6 * ‖blockT g H₁ H₂ (τ₀ + v)‖ ^ 2)
        ≤ ∫ v in (-(1 / M))..(1 / M), PhiK M v * ‖blockT g H₁ H₂ (τ₀ + v)‖ ^ 2 := by
          apply intervalIntegral.integral_mono_on hle
          · exact (continuous_const.mul hBc).intervalIntegrable _ _
          · exact ((PhiK_continuous hM0).mul hBc).intervalIntegrable _ _
          · intro v hv
            have hv' : |v| ≤ 1 / M := abs_le.mpr ⟨hv.1, hv.2⟩
            exact mul_le_mul_of_nonneg_right (PhiK_lower hM hv') (by positivity)
      _ = ∫ v in Set.Ioc (-(1 / M)) (1 / M), PhiK M v * ‖blockT g H₁ H₂ (τ₀ + v)‖ ^ 2 :=
          intervalIntegral.integral_of_le hle
      _ ≤ ∫ v : ℝ, PhiK M v * ‖blockT g H₁ H₂ (τ₀ + v)‖ ^ 2 := by
          apply setIntegral_le_integral hwin
          exact Filter.Eventually.of_forall (fun v => mul_nonneg (PhiK_nonneg hM0 v) (by positivity))
  -- Step 2: the positivity identity
  set Ψ : ℝ → ℂ := fun r => phiM M (r : ℂ) * Complex.exp (I * (r : ℂ) * (τ₀ : ℂ)) *
    autoC g H₁ H₂ r with hΨ
  set ΨK : ℝ → ℂ := fun r => phiM M (r : ℂ) * Complex.exp (I * (r : ℂ) * (τ₀ : ℂ)) *
    Kmain H₁ H₂ ((x₀ : ℂ) + (r : ℂ) * I) with hΨK
  have hΨint : Integrable Ψ := autoC_integrable hM0 hgc h12 τ₀
  have hident := window_identity hM0 hgc h12 τ₀
  have hW0 : 0 ≤ ∫ v : ℝ, PhiK M v * ‖blockT g H₁ H₂ (τ₀ + v)‖ ^ 2 :=
    integral_nonneg (fun v => mul_nonneg (PhiK_nonneg hM0 v) (by positivity))
  have hstep2 : (∫ v : ℝ, PhiK M v * ‖blockT g H₁ H₂ (τ₀ + v)‖ ^ 2) =
      2 * Real.pi * ‖∫ r : ℝ, Ψ r‖ := by
    have h1 : ‖((∫ v : ℝ, PhiK M v * ‖blockT g H₁ H₂ (τ₀ + v)‖ ^ 2 : ℝ) : ℂ)‖ =
        ∫ v : ℝ, PhiK M v * ‖blockT g H₁ H₂ (τ₀ + v)‖ ^ 2 := by
      rw [Complex.norm_real, Real.norm_of_nonneg hW0]
    rw [← h1, hident, norm_mul, norm_mul]
    have h2 : ‖(2 : ℂ)‖ * ‖(Real.pi : ℂ)‖ = 2 * Real.pi := by
      rw [Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
      norm_num
    rw [h2]
  -- Step 3: compare autoC with Kmain pointwise
  set T : Set ℝ := {s : ℝ | 2 * M < |s|} with hT
  have hTm : MeasurableSet T := by
    apply measurableSet_lt measurable_const
    exact measurable_norm
  set c₁ : ℝ := 2 * (A * K) + C₁ with hc₁
  set c₂ : ℝ := (H₂ - H₁) * (A * A) + 2 * (H₂ - H₁) * C₃ with hc₂
  have hc₁0 : 0 ≤ c₁ := by positivity
  have hH21 : 0 ≤ H₂ - H₁ := by linarith
  have hc₂0 : 0 ≤ c₂ := by positivity
  have hH₂0 : 0 < H₂ := by linarith
  have hpt : ∀ r : ℝ, ‖autoC g H₁ H₂ r - Kmain H₁ H₂ ((x₀ : ℂ) + (r : ℂ) * I)‖ ≤
      c₁ * (1 + |r|) ^ (1 + ε₁) + C₁ * H₂ ^ (1 - ω + ε₁) * (1 + |r|) ^ (0 : ℝ) +
        c₂ * Set.indicator T (fun s : ℝ => (1 + |s|) ^ ε₁) r := by
    intro r
    have h1r : (1 : ℝ) ≤ 1 + |r| := by linarith [abs_nonneg r]
    have hp1 : (1 : ℝ) ≤ (1 + |r|) ^ ε₁ := Real.one_le_rpow h1r hε₁
    have hp2 : 1 + |r| ≤ (1 + |r|) ^ (1 + ε₁) := by
      have := Real.rpow_le_rpow_of_exponent_le h1r (show (1 : ℝ) ≤ 1 + ε₁ by linarith)
      rwa [Real.rpow_one] at this
    have hpz : (1 + |r|) ^ (0 : ℝ) = 1 := Real.rpow_zero _
    have hHp : 0 ≤ H₂ ^ (1 - ω + ε₁) := Real.rpow_nonneg hH₂0.le _
    by_cases hr : |r| ≤ 2 * M
    · have hnT : r ∉ T := by
        simp only [hT, Set.mem_ofPred_eq, not_lt]
        exact hr
      rw [Set.indicator_of_notMem hnT, mul_zero, add_zero, hpz, mul_one]
      have hedge := edge_bound hgc hgc (r := r) h12 hA (hK r hr) hA0 hK0
      have hcongr : (∫ t in H₁..H₂, g t * (starRingEnd ℂ) (g (t - r))) =
          ∫ t in H₁..H₂, Zl ((d : ℂ) + (t : ℂ) * I) * Zl ((d : ℂ) + (r : ℂ) * I - (t : ℂ) * I) := by
        apply intervalIntegral.integral_congr
        intro t _
        simp only [hg]
        rw [gline_conj_shift]
        rfl
      rw [hcongr] at hedge
      have hp := hpair r hr
      have hsplit : autoC g H₁ H₂ r - Kmain H₁ H₂ ((x₀ : ℂ) + (r : ℂ) * I) =
          ((∫ t in H₁..H₂, Zl ((d : ℂ) + (t : ℂ) * I) *
              Zl ((d : ℂ) + (r : ℂ) * I - (t : ℂ) * I)) -
            Kmain H₁ H₂ ((x₀ : ℂ) + (r : ℂ) * I)) -
          ((∫ t in H₁..H₂, Zl ((d : ℂ) + (t : ℂ) * I) *
              Zl ((d : ℂ) + (r : ℂ) * I - (t : ℂ) * I)) -
            ∫ t in H₁..H₂, g t * (starRingEnd ℂ) (Set.indicator (Set.Ioc H₁ H₂) g (t - r))) := by
        unfold autoC
        ring
      rw [hsplit]
      have hAK : 0 ≤ A * K := mul_nonneg hA0 hK0
      calc _ ≤ (C₁ * H₂ ^ (1 - ω + ε₁) + C₁ * (1 + |r|) ^ (1 + ε₁)) + 2 * |r| * (A * K) :=
            (norm_sub_le _ _).trans (add_le_add hp hedge)
        _ ≤ c₁ * (1 + |r|) ^ (1 + ε₁) + C₁ * H₂ ^ (1 - ω + ε₁) := by
            have h3 : 2 * |r| * (A * K) ≤ 2 * (A * K) * (1 + |r|) ^ (1 + ε₁) := by
              have : |r| ≤ (1 + |r|) ^ (1 + ε₁) := by linarith
              nlinarith
            simp only [hc₁]
            linarith
    · rw [not_le] at hr
      have hrT : r ∈ T := hr
      rw [Set.indicator_of_mem hrT, hpz, mul_one]
      have ha := autoC_norm_le hgc h12 hA hA0 r
      have hk := Kmain_line_bound hH₁ h12 hx₀ (hPC r).1 (hPC r).2
      have hpos1 : 0 ≤ c₁ * (1 + |r|) ^ (1 + ε₁) :=
        mul_nonneg hc₁0 (Real.rpow_nonneg (by linarith) _)
      have hpos2 : 0 ≤ C₁ * H₂ ^ (1 - ω + ε₁) := mul_nonneg hC₁ hHp
      calc _ ≤ ‖autoC g H₁ H₂ r‖ + ‖Kmain H₁ H₂ ((x₀ : ℂ) + (r : ℂ) * I)‖ := norm_sub_le _ _
        _ ≤ (H₂ - H₁) * (A * A) + 2 * (H₂ - H₁) * (C₃ * (1 + |r|) ^ ε₁) := add_le_add ha hk
        _ ≤ c₂ * (1 + |r|) ^ ε₁ := by
            simp only [hc₂]
            have hAA : 0 ≤ (H₂ - H₁) * (A * A) := by positivity
            nlinarith
        _ ≤ _ := by linarith
  -- Step 4: integrate the pointwise bound against phiR
  have hphi_norm : ∀ r : ℝ, ‖phiM M (r : ℂ) * Complex.exp (I * (r : ℂ) * (τ₀ : ℂ))‖ = phiR M r := by
    intro r
    rw [norm_mul, phiM_ofReal hM0, Complex.norm_real, Real.norm_of_nonneg (phiR_nonneg hM0 r)]
    have : ‖Complex.exp (I * (r : ℂ) * (τ₀ : ℂ))‖ = 1 := by
      rw [Complex.norm_exp]
      simp
    rw [this, mul_one]
  have hI1 := phiR_moment_integrable (M := M) (a := 1 + ε₁) hM0 (by linarith) (by linarith)
  have hI0 := phiR_moment_integrable (M := M) (a := 0) hM0 (by norm_num) (by norm_num)
  have hIe := phiR_moment_integrable (M := M) (a := ε₁) hM0 (by linarith) (by linarith)
  set R : ℝ → ℝ := fun r => c₁ * (phiR M r * (1 + |r|) ^ (1 + ε₁)) +
    C₁ * H₂ ^ (1 - ω + ε₁) * (phiR M r * (1 + |r|) ^ (0 : ℝ)) +
    c₂ * Set.indicator T (fun s : ℝ => phiR M s * (1 + |s|) ^ ε₁) r with hR
  have hRint : Integrable R :=
    ((hI1.const_mul c₁).add (hI0.const_mul _)).add ((hIe.indicator hTm).const_mul c₂)
  have hdiff_int : Integrable fun r => Ψ r - ΨK r := hΨint.sub hKint
  have hdiff_le : ∀ r : ℝ, ‖Ψ r - ΨK r‖ ≤ R r := by
    intro r
    have he : Ψ r - ΨK r = phiM M (r : ℂ) * Complex.exp (I * (r : ℂ) * (τ₀ : ℂ)) *
        (autoC g H₁ H₂ r - Kmain H₁ H₂ ((x₀ : ℂ) + (r : ℂ) * I)) := by
      simp only [hΨ, hΨK]
      ring
    rw [he, norm_mul, hphi_norm]
    have hb := mul_le_mul_of_nonneg_left (hpt r) (phiR_nonneg hM0 r)
    refine hb.trans (le_of_eq ?_)
    simp only [hR]
    by_cases hrT : r ∈ T
    · rw [Set.indicator_of_mem hrT, Set.indicator_of_mem hrT]
      ring
    · rw [Set.indicator_of_notMem hrT, Set.indicator_of_notMem hrT]
      ring
  have hRval : ∫ r : ℝ, R r ≤ c₁ * (Ck * M ^ (1 + (1 + ε₁))) +
      C₁ * H₂ ^ (1 - ω + ε₁) * (Ck * M ^ (1 + (0 : ℝ))) +
      c₂ * (Ck * M ^ (1 + ε₁) * Real.exp (-M ^ 2 / 2)) := by
    have hf₁ : Integrable (fun r : ℝ => c₁ * (phiR M r * (1 + |r|) ^ (1 + ε₁))) :=
      hI1.const_mul c₁
    have hf₂ : Integrable
        (fun r : ℝ => C₁ * H₂ ^ (1 - ω + ε₁) * (phiR M r * (1 + |r|) ^ (0 : ℝ))) :=
      hI0.const_mul _
    have hf₃ : Integrable
        (fun r : ℝ => c₂ * Set.indicator T (fun s : ℝ => phiR M s * (1 + |s|) ^ ε₁) r) :=
      (hIe.indicator hTm).const_mul c₂
    have hsplit3 : (∫ r : ℝ, R r) =
        (∫ r : ℝ, c₁ * (phiR M r * (1 + |r|) ^ (1 + ε₁))) +
        (∫ r : ℝ, C₁ * H₂ ^ (1 - ω + ε₁) * (phiR M r * (1 + |r|) ^ (0 : ℝ))) +
        ∫ r : ℝ, c₂ * Set.indicator T (fun s : ℝ => phiR M s * (1 + |s|) ^ ε₁) r := by
      have hA' := integral_add (hf₁.add hf₂) hf₃
      have hB' := integral_add hf₁ hf₂
      simp only [Pi.add_apply] at hA'
      rw [hB'] at hA'
      exact hA'
    rw [hsplit3, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_indicator hTm]
    have m1 := (hmom (1 + ε₁) (by linarith) (by linarith)).1
    have m0 := (hmom 0 (by norm_num) (by norm_num)).1
    have me := (hmom ε₁ hε₁ (by linarith)).2
    have hHp : 0 ≤ C₁ * H₂ ^ (1 - ω + ε₁) := mul_nonneg hC₁ (Real.rpow_nonneg hH₂0.le _)
    have k1 := mul_le_mul_of_nonneg_left m1 hc₁0
    have k0 := mul_le_mul_of_nonneg_left m0 hHp
    have ke := mul_le_mul_of_nonneg_left me hc₂0
    exact add_le_add (add_le_add k1 k0) ke
  have hstep3 : ‖∫ r : ℝ, Ψ r‖ ≤ Bmain + (c₁ * (Ck * M ^ (1 + (1 + ε₁))) +
      C₁ * H₂ ^ (1 - ω + ε₁) * (Ck * M ^ (1 + (0 : ℝ))) +
      c₂ * (Ck * M ^ (1 + ε₁) * Real.exp (-M ^ 2 / 2))) := by
    have hsum : (∫ r : ℝ, Ψ r) = (∫ r : ℝ, ΨK r) + ∫ r : ℝ, (Ψ r - ΨK r) := by
      rw [← integral_add hKint hdiff_int]
      congr 1
      funext r
      ring
    rw [hsum]
    refine (norm_add_le _ _).trans (add_le_add hmainb ?_)
    calc ‖∫ r : ℝ, (Ψ r - ΨK r)‖ ≤ ∫ r : ℝ, ‖Ψ r - ΨK r‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ r : ℝ, R r := integral_mono hdiff_int.norm hRint hdiff_le
      _ ≤ _ := hRval
  -- conclusion
  rw [hshift]
  have hfin : (M / 6) * (∫ v in (-(1 / M))..(1 / M), ‖blockT g H₁ H₂ (τ₀ + v)‖ ^ 2) ≤
      2 * Real.pi * (Bmain + (c₁ * (Ck * M ^ (1 + (1 + ε₁))) +
      C₁ * H₂ ^ (1 - ω + ε₁) * (Ck * M ^ (1 + (0 : ℝ))) +
      c₂ * (Ck * M ^ (1 + ε₁) * Real.exp (-M ^ 2 / 2)))) := by
    refine hstep1.trans ?_
    rw [hstep2]
    exact mul_le_mul_of_nonneg_left hstep3 (by positivity)
  have h6 : (∫ v in (-(1 / M))..(1 / M), ‖blockT g H₁ H₂ (τ₀ + v)‖ ^ 2) =
      6 / M * ((M / 6) * (∫ v in (-(1 / M))..(1 / M), ‖blockT g H₁ H₂ (τ₀ + v)‖ ^ 2)) := by
    field_simp
  rw [h6]
  exact mul_le_mul_of_nonneg_left hfin (by positivity)

end

end GouLegendre
