import Mathlib
import Main
import Conjectures.Goldbach.KcDeviationWindowPowerManyPairs

/-!
Uniform sup-norm bound for the smoothed prime sum minus its major-arc model,
with an arbitrary arc level `Q` and arc radius `1 / (4 Q^2)`.
-/

open Complex Real MeasureTheory Set Filter Finset
open Conjectures.Goldbach.MajorFixed144_aux.GoldbachMajorArc (phase unitMean coefficient)
open scoped BigOperators

noncomputable section

namespace KcSqrtPair

open KcWPM

/-- Arc radius attached to the arc level `Q`. -/
def tauQ (Q : ℕ) : ℝ := 1 / (4 * (Q : ℝ) ^ 2)

lemma tauQ_pos {Q : ℕ} (hQ : 1 ≤ Q) : 0 < tauQ Q := by
  have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  unfold tauQ
  positivity

lemma tauQ_sep {Q : ℕ} (hQ : 1 ≤ Q) : 2 * tauQ Q * (Q : ℝ) ^ 2 < 1 := by
  have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hQ2 : (0 : ℝ) < (Q : ℝ) ^ 2 := by positivity
  have h : 2 * tauQ Q * (Q : ℝ) ^ 2 = 1 / 2 := by
    unfold tauQ
    field_simp
    ring
  rw [h]
  norm_num

lemma tauQ_le_quarter {Q : ℕ} (hQ : 1 ≤ Q) : tauQ Q ≤ 1 / 4 := by
  have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hQ2 : (1 : ℝ) ≤ (Q : ℝ) ^ 2 := one_le_pow₀ hQ1
  unfold tauQ
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

/-- The arc radius is at most `1 / (q Q)` for every `q ≤ Q`. -/
lemma tauQ_le_inv {Q q : ℕ} (hq : 1 ≤ q) (hqQ : q ≤ Q) :
    tauQ Q ≤ 1 / ((q : ℝ) * (Q : ℝ)) := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hqQ' : (q : ℝ) ≤ Q := by exact_mod_cast hqQ
  have hQ1 : (1 : ℝ) ≤ Q := le_trans hq1 hqQ'
  unfold tauQ
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- The off-diagonal factor of the rational approximation error. -/
lemma sqrt_mul_eta_le {q Q : ℕ} {M W η : ℝ} (hq : 1 ≤ q) (hQ : 1 ≤ Q) (hM : 0 < M)
    (hη : |η| ≤ 1 / ((q : ℝ) * (Q : ℝ))) :
    Real.sqrt ((q : ℝ) * M) * (|η| * W ^ 2 / M) ≤ W ^ 2 / ((Q : ℝ) * Real.sqrt M) := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hsM : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM
  have hsq : 0 < Real.sqrt (q : ℝ) := Real.sqrt_pos.mpr (by linarith)
  have hMeq : Real.sqrt M * Real.sqrt M = M := Real.mul_self_sqrt hM.le
  have hqeq : Real.sqrt (q : ℝ) * Real.sqrt (q : ℝ) = q := Real.mul_self_sqrt (by linarith)
  have hsplit : Real.sqrt ((q : ℝ) * M) = Real.sqrt (q : ℝ) * Real.sqrt M :=
    Real.sqrt_mul (by linarith) M
  have hW2 : 0 ≤ W ^ 2 := sq_nonneg W
  have hsq1 : 1 ≤ Real.sqrt (q : ℝ) := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt hq1
  calc Real.sqrt ((q : ℝ) * M) * (|η| * W ^ 2 / M)
      ≤ Real.sqrt ((q : ℝ) * M) * ((1 / ((q : ℝ) * (Q : ℝ))) * W ^ 2 / M) := by
        gcongr
    _ = W ^ 2 / ((Q : ℝ) * Real.sqrt M) * (1 / Real.sqrt (q : ℝ)) := by
        rw [hsplit]
        set a := Real.sqrt (q : ℝ) with ha
        set b := Real.sqrt M with hb
        have hq' : (q : ℝ) = a * a := hqeq.symm
        have hM' : M = b * b := hMeq.symm
        rw [hq', hM']
        field_simp
    _ ≤ W ^ 2 / ((Q : ℝ) * Real.sqrt M) * 1 := by
        gcongr
        rw [div_le_one hsq]
        exact hsq1
    _ = W ^ 2 / ((Q : ℝ) * Real.sqrt M) := mul_one _

/-- The full error factor in the smoothed rational approximation, bounded uniformly in `q ≤ Q`. -/
lemma approx_err_le {C : ℝ} (hC : 0 < C) {q Q : ℕ} {M W η : ℝ} (hq : 1 ≤ q) (hqQ : q ≤ Q)
    (hM : 1 ≤ M) (hqM : (q : ℝ) ≤ M) (hη : |η| ≤ 1 / ((q : ℝ) * (Q : ℝ))) :
    C * Real.sqrt ((q : ℝ) * M) * (1 + |η| * W ^ 2 / M) * (Real.log ((q : ℝ) * M) + 1) ≤
      C * (Real.sqrt ((Q : ℝ) * M) + W ^ 2 / ((Q : ℝ) * Real.sqrt M)) * (2 * Real.log M + 1) := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hqQ' : (q : ℝ) ≤ Q := by exact_mod_cast hqQ
  have hQ : 1 ≤ Q := le_trans hq hqQ
  have hM0 : 0 < M := by linarith
  have hqM1 : 1 ≤ (q : ℝ) * M := by nlinarith
  have hlog : Real.log ((q : ℝ) * M) + 1 ≤ 2 * Real.log M + 1 := by
    have h1 : Real.log ((q : ℝ) * M) ≤ Real.log (M * M) :=
      Real.log_le_log (by positivity) (by nlinarith)
    rw [Real.log_mul hM0.ne' hM0.ne'] at h1
    linarith
  have hlog0 : 0 ≤ Real.log ((q : ℝ) * M) + 1 := by
    have := Real.log_nonneg hqM1
    linarith
  have hs1 : Real.sqrt ((q : ℝ) * M) ≤ Real.sqrt ((Q : ℝ) * M) :=
    Real.sqrt_le_sqrt (by nlinarith)
  have hs2 := sqrt_mul_eta_le (W := W) hq hQ hM0 hη
  have hsum : Real.sqrt ((q : ℝ) * M) * (1 + |η| * W ^ 2 / M) ≤
      Real.sqrt ((Q : ℝ) * M) + W ^ 2 / ((Q : ℝ) * Real.sqrt M) := by
    rw [mul_add, mul_one]
    linarith
  have hpos : 0 ≤ Real.sqrt ((Q : ℝ) * M) + W ^ 2 / ((Q : ℝ) * Real.sqrt M) := by positivity
  calc C * Real.sqrt ((q : ℝ) * M) * (1 + |η| * W ^ 2 / M) * (Real.log ((q : ℝ) * M) + 1)
      = C * (Real.sqrt ((q : ℝ) * M) * (1 + |η| * W ^ 2 / M)) * (Real.log ((q : ℝ) * M) + 1) := by
        ring
    _ ≤ C * (Real.sqrt ((Q : ℝ) * M) + W ^ 2 / ((Q : ℝ) * Real.sqrt M)) * (2 * Real.log M + 1) := by
        gcongr

/-- Uniform bound for `WΦ - QmodΦ` on the whole circle, for arc level `Q`. -/
theorem sup_dev : ∃ C : ℝ, 0 < C ∧ ∀ (M Q : ℕ) (W α : ℝ), Even M → 32 ≤ (M : ℝ) →
    Real.sqrt ((M : ℝ) / 2) ≤ W → W ≤ (M : ℝ) / 10 → 1 ≤ Q → (Q : ℝ) ≤ (M : ℝ) / 2 →
    ‖WΦ M W α - QmodΦ M W Q (tauQ Q) α‖ ≤
      32 * (Q : ℝ) ^ 2 +
        C * (Real.sqrt ((Q : ℝ) * M) + W ^ 2 / ((Q : ℝ) * Real.sqrt M)) * (2 * Real.log M + 1) := by
  obtain ⟨C_exp, hC_exp, hrat⟩ := smoothed_rational_approx
  refine ⟨C_exp, hC_exp, ?_⟩
  intro M Q W α hMeven hM32 hWsq hWx hQ1 hQM
  set m : ℝ := (M : ℝ) with hm_def
  have hm0 : 0 < m := by linarith
  have hm1 : 1 ≤ m := by linarith
  have hsq4 : (4 : ℝ) ≤ Real.sqrt (m / 2) := by
    rw [show (4 : ℝ) = Real.sqrt 16 by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have hW1 : 1 ≤ W := by linarith
  have hWM : W + 2 ≤ m / 2 := by linarith
  set τ : ℝ := tauQ Q with hτ_def
  have hτ_pos : 0 < τ := tauQ_pos hQ1
  have hsep : 2 * τ * (Q : ℝ) ^ 2 < 1 := tauQ_sep hQ1
  have hτ_half : τ ≤ 1 / 2 := (tauQ_le_quarter hQ1).trans (by norm_num)
  have hQr : (1 : ℝ) ≤ Q := by exact_mod_cast hQ1
  set E : ℝ := C_exp * (Real.sqrt ((Q : ℝ) * m) + W ^ 2 / ((Q : ℝ) * Real.sqrt m)) *
    (2 * Real.log m + 1) with hE_def
  have hE0 : 0 ≤ E := by
    have hlog : 0 ≤ Real.log m := Real.log_nonneg hm1
    rw [hE_def]
    positivity
  by_cases hon : KcNPS.onArcs Q τ α
  · -- On a major arc: the model removes the main term exactly.
    obtain ⟨q, hq, a, ha, hdz⟩ := hon
    obtain ⟨hq1, hqQ⟩ := Finset.mem_Icc.mp hq
    obtain ⟨hal, hac⟩ := Finset.mem_filter.mp ha
    have haq : a < q := Finset.mem_range.mp hal
    unfold QmodΦ
    rw [KcNPS.majorP_arcSum_single (VΦ M W) hsep hq1 hqQ haq hac hdz]
    set k : ℤ := round (α - (a : ℝ) / q)
    set η : ℝ := α - (a : ℝ) / q - (k : ℝ) with hη_def
    have hη_le : |η| ≤ τ := hdz
    have hη_half : |η| ≤ 1 / 2 := hη_le.trans hτ_half
    have hW_eq : WΦ M W α = WΦ M W ((a : ℝ) / q + η) := by
      rw [show α = ((a : ℝ) / q + η) + (k : ℝ) by rw [hη_def]; ring, WΦ_add_int]
    have hV_eq : VΦ M W (α - (a : ℝ) / q) = VΦ M W η := by
      rw [show α - (a : ℝ) / q = η + (k : ℝ) by rw [hη_def]; ring, VΦ_add_int]
    rw [hW_eq, hV_eq]
    have hqQr : (q : ℝ) ≤ Q := by exact_mod_cast hqQ
    have hqm2 : (q : ℝ) ≤ m / 2 := hqQr.trans hQM
    have hbound := hrat M q a W η hMeven hM32 hWsq hWx hq1 hqm2 haq hη_half
    have hη_inv : |η| ≤ 1 / ((q : ℝ) * (Q : ℝ)) := hη_le.trans (tauQ_le_inv hq1 hqQ)
    have herr := approx_err_le (W := W) hC_exp hq1 hqQ hm1 (by linarith) hη_inv
    have : ‖WΦ M W ((a : ℝ) / q + η) - unitMean q a * VΦ M W η‖ ≤ E := hbound.trans herr
    have hQ2 : (0 : ℝ) ≤ 32 * (Q : ℝ) ^ 2 := by positivity
    linarith
  · -- Off the major arcs: Dirichlet approximation at level Q.
    unfold QmodΦ
    rw [KcNPS.majorP_arcSum_zero _ hon, sub_zero]
    obtain ⟨⟨q, a⟩, hqa, η, he, hη_bd⟩ :=
      GoldbachDensityCircle.exists_rational_arc_approximation ((α : ℝ) : AddCircle (1 : ℝ)) Q
        (by omega)
    obtain ⟨hq1, hqQ, haq, hac⟩ := GoldbachDensityCircle.mem_majorArcIndices.mp hqa
    dsimp only at hq1 hqQ haq hac hη_bd
    have hq1' : 1 ≤ q := hq1
    have hqr : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
    have hqQr : (q : ℝ) ≤ Q := by exact_mod_cast hqQ
    have hqm2 : (q : ℝ) ≤ m / 2 := hqQr.trans hQM
    have hη_inv : |η| ≤ 1 / ((q : ℝ) * (Q : ℝ)) := by
      refine hη_bd.trans (one_div_le_one_div_of_le (by positivity) ?_)
      nlinarith
    have hη_half : |η| ≤ 1 / 2 := by
      refine hη_bd.trans ?_
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have hW_eq : WΦ M W α = WΦ M W ((a : ℝ) / q + η) := by
      apply WΦ_eq_of_addCircle_eq M W α ((a : ℝ) / q + η)
      simpa only [GoldbachDensityCircle.arcCenter, add_comm] using he
    rw [hW_eq]
    have hbound := hrat M q a W η hMeven hM32 hWsq hWx hq1 hqm2 haq hη_half
    have herr := approx_err_le (W := W) hC_exp hq1 hqQ hm1 (by linarith) hη_inv
    have herr' : ‖WΦ M W ((a : ℝ) / q + η) - unitMean q a * VΦ M W η‖ ≤ E := hbound.trans herr
    -- The main term is small since alpha is off the arcs.
    have hη_gt : τ < |η| := by
      by_contra hle
      push Not at hle
      have hdz : KcNPS.dZ (α - (a : ℝ) / q) ≤ τ :=
        (KcNPS.majorP_dZ_le α η q a he).trans hle
      exact hon ⟨q, Finset.mem_Icc.mpr ⟨hq1, hqQ⟩, a,
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr haq, hac⟩, hdz⟩
    have hηne : η ≠ 0 := by
      intro h0
      rw [h0, abs_zero] at hη_gt
      linarith
    have hVdec := norm_VΦ_decay hMeven hW1 hWM hηne hη_half
    have hmain : ‖unitMean q a * VΦ M W η‖ ≤ 32 * (Q : ℝ) ^ 2 := by
      rw [norm_mul]
      have hum : ‖unitMean q a‖ ≤ 1 := KcNPS.supD_unitMean_norm q a hq1
      have hV : ‖VΦ M W η‖ ≤ 32 * (Q : ℝ) ^ 2 := by
        refine hVdec.trans ?_
        have h1 : 8 / |η| ≤ 8 / τ := div_le_div_of_nonneg_left (by norm_num) hτ_pos hη_gt.le
        refine h1.trans (le_of_eq ?_)
        rw [hτ_def]
        unfold tauQ
        field_simp
        ring
      calc ‖unitMean q a‖ * ‖VΦ M W η‖ ≤ 1 * (32 * (Q : ℝ) ^ 2) :=
            mul_le_mul hum hV (norm_nonneg _) zero_le_one
        _ = 32 * (Q : ℝ) ^ 2 := one_mul _
    have htri := norm_add_le (WΦ M W ((a : ℝ) / q + η) - unitMean q a * VΦ M W η)
      (unitMean q a * VΦ M W η)
    rw [sub_add_cancel] at htri
    linarith

end KcSqrtPair
