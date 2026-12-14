import Mathlib
import Conjectures.Goldbach.Chen1978GoldbachUpperBoundConstant39171.TwoPrimeEvalGrid

/-!
# Grid-Level Helpers and Rectangle Two-Prime Engine for Wu (2004) Lemma 5.2

Provides the fixed-level (`s_hi_fix`) and variable-level (`s_hi_var`) grid exponents,
outer integral shift stability (`outer_shift_le`), and the unified rectangle two-prime
upper-bound engine (`sum_twoPrime_rect_engine`) for `Gamma6` and `Gamma8`.
-/

open scoped BigOperators Classical
open Finset Filter Topology MeasureTheory

namespace Chen1978

/-! ### 1. Grid-Level `s_hi` Definitions and Bounds -/

noncomputable def s_hi_fix (k N : ℕ) (Vbar a₁ a₂ s' : ℝ) (j m : ℕ) : ℝ :=
  s' * (1 - (Real.log (gridAlphaA N Vbar a₁ (j - 1)) +
             Real.log (gridAlphaA N Vbar a₂ (m - 1))) /
            (Real.log Vbar + (k : ℝ) * Real.log (Δgrid N)))

noncomputable def s_hi_var (k N : ℕ) (Vbar a₁ a₂ : ℝ) (j m : ℕ) : ℝ :=
  (Real.log Vbar + (k : ℝ) * Real.log (Δgrid N) -
    Real.log (gridAlphaA N Vbar a₁ (j - 1)) -
    Real.log (gridAlphaA N Vbar a₂ (m - 1))) /
  Real.log (gridAlphaA N Vbar a₁ (j - 1))

lemma s_hi_fix_bounds {k N : ℕ} {a₁ b₁ a₂ b₂ s' δ : ℝ}
    (hN2 : 2 ≤ N) (ha₁ : 1 / 5 ≤ a₁) (hab₁ : a₁ < b₁) (ha₂ : 1 / 5 ≤ a₂) (hab₂ : a₂ < b₂)
    (hs'0 : 0 < s') (hs'5 : s' ≤ 5) (h1_lo : 1 ≤ s' * (1 - b₁ - b₂))
    (spec : FactorSpec k N) (hgr : GridReady2 k N spec a₁ b₁ a₂ b₂ δ)
    {j m : ℕ}
    (hj : j ∈ Finset.Icc 1 (gridTopIdxA N (Qlevel N / spec.Vs.prod) a₁ b₁))
    (hm : m ∈ Finset.Icc 1 (gridTopIdxA N (Qlevel N / spec.Vs.prod) a₂ b₂)) :
    1 ≤ s_hi_fix k N (Qlevel N / spec.Vs.prod) a₁ a₂ s' j m ∧
      s_hi_fix k N (Qlevel N / spec.Vs.prod) a₁ a₂ s' j m ≤ 10 := by
  set Vbar := Qlevel N / spec.Vs.prod
  have hV1 : 1 < Vbar := hgr.hV_gt1
  have hlogV : 0 < Real.log Vbar := Real.log_pos hV1
  have hlogΔ : 0 < Real.log (Δgrid N) := Real.log_pos (Δgrid_gt_one hN2)
  have hden_pos : 0 < Real.log Vbar + (k : ℝ) * Real.log (Δgrid N) := by positivity
  rcases Finset.mem_Icc.mp hj with ⟨hj1, hjr⟩
  rcases Finset.mem_Icc.mp hm with ⟨hm1, hmr⟩
  have hα_ge1 : 1 ≤ gridAlphaA N Vbar a₁ (j - 1) := by
    have h4 := hgr.hα0_ge4.trans
      ((gridAlphaA_strictMono hN2 (by linarith)).monotone (Nat.zero_le (j - 1)))
    linarith
  have hβ_ge1 : 1 ≤ gridAlphaA N Vbar a₂ (m - 1) := by
    have h4 := hgr.hβ0_ge4.trans
      ((gridAlphaA_strictMono hN2 (by linarith)).monotone (Nat.zero_le (m - 1)))
    linarith
  have hα_le : gridAlphaA N Vbar a₁ (j - 1) ≤ Vbar ^ b₁ :=
    ((gridAlphaA_strictMono hN2 (by linarith)).monotone ((Nat.sub_le j 1).trans hjr)).trans hgr.hαr_le_V
  have hβ_le : gridAlphaA N Vbar a₂ (m - 1) ≤ Vbar ^ b₂ :=
    ((gridAlphaA_strictMono hN2 (by linarith)).monotone ((Nat.sub_le m 1).trans hmr)).trans hgr.hβr_le_V
  have hL₁_le : Real.log (gridAlphaA N Vbar a₁ (j - 1)) ≤ b₁ * Real.log Vbar := by
    calc Real.log (gridAlphaA N Vbar a₁ (j - 1))
        ≤ Real.log (Vbar ^ b₁) := Real.log_le_log (by linarith) hα_le
      _ = b₁ * Real.log Vbar := Real.log_rpow (by linarith) b₁
  have hL₂_le : Real.log (gridAlphaA N Vbar a₂ (m - 1)) ≤ b₂ * Real.log Vbar := by
    calc Real.log (gridAlphaA N Vbar a₂ (m - 1))
        ≤ Real.log (Vbar ^ b₂) := Real.log_le_log (by linarith) hβ_le
      _ = b₂ * Real.log Vbar := Real.log_rpow (by linarith) b₂
  have hL₁_nn : 0 ≤ Real.log (gridAlphaA N Vbar a₁ (j - 1)) := Real.log_nonneg hα_ge1
  have hL₂_nn : 0 ≤ Real.log (gridAlphaA N Vbar a₂ (m - 1)) := Real.log_nonneg hβ_ge1
  have hfrac_le : (Real.log (gridAlphaA N Vbar a₁ (j - 1)) +
      Real.log (gridAlphaA N Vbar a₂ (m - 1))) /
      (Real.log Vbar + (k : ℝ) * Real.log (Δgrid N)) ≤ b₁ + b₂ := by
    rw [div_le_iff₀ hden_pos]
    have hb_nn : 0 ≤ b₁ + b₂ := by linarith
    have hkD_nn : 0 ≤ (k : ℝ) * Real.log (Δgrid N) := by positivity
    nlinarith
  have hfrac_nn : 0 ≤ (Real.log (gridAlphaA N Vbar a₁ (j - 1)) +
      Real.log (gridAlphaA N Vbar a₂ (m - 1))) /
      (Real.log Vbar + (k : ℝ) * Real.log (Δgrid N)) := div_nonneg (by linarith) hden_pos.le
  unfold s_hi_fix
  refine ⟨?_, ?_⟩
  · have : s' * (1 - b₁ - b₂) ≤ s' * (1 - (Real.log (gridAlphaA N Vbar a₁ (j - 1)) +
        Real.log (gridAlphaA N Vbar a₂ (m - 1))) /
        (Real.log Vbar + (k : ℝ) * Real.log (Δgrid N))) :=
      mul_le_mul_of_nonneg_left (by linarith) hs'0.le
    linarith
  · have : s' * (1 - (Real.log (gridAlphaA N Vbar a₁ (j - 1)) +
        Real.log (gridAlphaA N Vbar a₂ (m - 1))) /
        (Real.log Vbar + (k : ℝ) * Real.log (Δgrid N))) ≤ s' * 1 :=
      mul_le_mul_of_nonneg_left (by linarith) hs'0.le
    linarith

lemma s_hi_fix_cutoff_le {k N d p₁ p₂ : ℕ} {a₁ b₁ a₂ b₂ s' δ : ℝ}
    (hN2 : 2 ≤ N) (ha₁ : 1 / 5 ≤ a₁) (hab₁ : a₁ < b₁) (ha₂ : 1 / 5 ≤ a₂) (hab₂ : a₂ < b₂)
    (hs'0 : 0 < s') (hs'5 : s' ≤ 5) (h1_lo : 1 ≤ s' * (1 - b₁ - b₂))
    (spec : FactorSpec k N) (hgr : GridReady2 k N spec a₁ b₁ a₂ b₂ δ)
    (hd : d ∈ Finset.Icc 1 N) (hw : sigmaWeight N spec.Vs d ≠ 0)
    {j m : ℕ}
    (hj : j ∈ Finset.Icc 1 (gridTopIdxA N (Qlevel N / spec.Vs.prod) a₁ b₁))
    (hm : m ∈ Finset.Icc 1 (gridTopIdxA N (Qlevel N / spec.Vs.prod) a₂ b₂))
    (hp₁ : p₁ ∈ primeBand N (gridAlphaA N (Qlevel N / spec.Vs.prod) a₁ j / Δgrid N)
        (gridAlphaA N (Qlevel N / spec.Vs.prod) a₁ j))
    (hp₂ : p₂ ∈ primeBand N (gridAlphaA N (Qlevel N / spec.Vs.prod) a₂ m / Δgrid N)
        (gridAlphaA N (Qlevel N / spec.Vs.prod) a₂ m)) :
    (dBar N (d * p₁ * p₂)) ^ (1 / s_hi_fix k N (Qlevel N / spec.Vs.prod) a₁ a₂ s' j m) ≤
      (dBar N d) ^ (1 / s') := by
  set Vbar := Qlevel N / spec.Vs.prod
  have hV1 : 1 < Vbar := hgr.hV_gt1
  have hdb := spec.dBar_bounds hN2 hw
  have hdBar_gt1 : 1 < dBar N d := lt_of_lt_of_le hV1 hdb.1
  have hlogd : 0 < Real.log (dBar N d) := Real.log_pos hdBar_gt1
  have hlogd_le : Real.log (dBar N d) ≤ Real.log Vbar + (k : ℝ) * Real.log (Δgrid N) := by
    calc Real.log (dBar N d) ≤ Real.log (Vbar * (Δgrid N) ^ k) :=
          Real.log_le_log (by linarith) hdb.2
      _ = Real.log Vbar + (k : ℝ) * Real.log (Δgrid N) := by
          rw [Real.log_mul (by linarith) (pow_pos (Δgrid_pos hN2) k).ne', Real.log_pow]
  rcases Finset.mem_Icc.mp hj with ⟨hj1, _⟩
  rcases Finset.mem_Icc.mp hm with ⟨hm1, _⟩
  rcases Finset.mem_filter.mp hp₁ with ⟨_, hp₁P, _, _, hp₁lo, _⟩
  rcases Finset.mem_filter.mp hp₂ with ⟨_, hp₂P, _, _, hp₂lo, _⟩
  have hp₁lo' : gridAlphaA N Vbar a₁ (j - 1) ≤ (p₁ : ℝ) := by
    rwa [show j = (j - 1) + 1 by omega, gridAlphaA_div_Δ N hN2] at hp₁lo
  have hp₂lo' : gridAlphaA N Vbar a₂ (m - 1) ≤ (p₂ : ℝ) := by
    rwa [show m = (m - 1) + 1 by omega, gridAlphaA_div_Δ N hN2] at hp₂lo
  have hα_ge1 : 1 ≤ gridAlphaA N Vbar a₁ (j - 1) := by
    have h4 := hgr.hα0_ge4.trans
      ((gridAlphaA_strictMono hN2 (by linarith)).monotone (Nat.zero_le (j - 1)))
    linarith
  have hβ_ge1 : 1 ≤ gridAlphaA N Vbar a₂ (m - 1) := by
    have h4 := hgr.hβ0_ge4.trans
      ((gridAlphaA_strictMono hN2 (by linarith)).monotone (Nat.zero_le (m - 1)))
    linarith
  have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
  have hdBar12_pos : 0 < dBar N (d * p₁ * p₂) := by
    unfold dBar; exact div_pos (Qlevel_pos (by omega)) (by positivity)
  have hshi_ge1 := (s_hi_fix_bounds hN2 ha₁ hab₁ ha₂ hab₂ hs'0 hs'5 h1_lo spec hgr hj hm).1
  rw [← Real.log_le_log_iff (Real.rpow_pos_of_pos hdBar12_pos _)
    (Real.rpow_pos_of_pos (by linarith) _),
    Real.log_rpow hdBar12_pos, Real.log_rpow (by linarith), one_div_mul_eq_div, one_div_mul_eq_div,
    div_le_div_iff₀ (by linarith) hs'0]
  have hlog12 : Real.log (dBar N (d * p₁ * p₂)) =
      Real.log (dBar N d) - Real.log (p₁ : ℝ) - Real.log (p₂ : ℝ) := by
    have h1 : dBar N (d * p₁ * p₂) = dBar N d / ((p₁ : ℝ) * (p₂ : ℝ)) := by
      unfold dBar; rw [Nat.cast_mul, Nat.cast_mul, div_div, mul_assoc]
    rw [h1, Real.log_div (by linarith) (by positivity),
      Real.log_mul (by positivity) (by positivity)]
    ring
  rw [hlog12]
  have hL₁_le : Real.log (gridAlphaA N Vbar a₁ (j - 1)) ≤ Real.log (p₁ : ℝ) :=
    Real.log_le_log (by linarith) hp₁lo'
  have hL₂_le : Real.log (gridAlphaA N Vbar a₂ (m - 1)) ≤ Real.log (p₂ : ℝ) :=
    Real.log_le_log (by linarith) hp₂lo'
  have hfrac : (Real.log (gridAlphaA N Vbar a₁ (j - 1)) +
      Real.log (gridAlphaA N Vbar a₂ (m - 1))) /
      (Real.log Vbar + (k : ℝ) * Real.log (Δgrid N)) ≤
      (Real.log (p₁ : ℝ) + Real.log (p₂ : ℝ)) / Real.log (dBar N d) :=
    div_le_div₀ (by linarith [Real.log_nonneg hα_ge1, Real.log_nonneg hβ_ge1])
      (by linarith) hlogd hlogd_le
  have h1 : s' * (1 - (Real.log (p₁ : ℝ) + Real.log (p₂ : ℝ)) / Real.log (dBar N d)) ≤
      s_hi_fix k N Vbar a₁ a₂ s' j m := by
    unfold s_hi_fix
    exact mul_le_mul_of_nonneg_left (by linarith) hs'0.le
  have h2 := mul_le_mul_of_nonneg_left h1 hlogd.le
  have h3 : Real.log (dBar N d) *
      (s' * (1 - (Real.log (p₁ : ℝ) + Real.log (p₂ : ℝ)) / Real.log (dBar N d))) =
      (Real.log (dBar N d) - Real.log (p₁ : ℝ) - Real.log (p₂ : ℝ)) * s' := by
    field_simp [hlogd.ne']; ring
  linarith

lemma s_hi_fix_gap_le {k N d p₁ p₂ : ℕ} {a₁ b₁ a₂ b₂ s' δ : ℝ}
    (hN2 : 2 ≤ N) (hb12 : b₁ + b₂ ≤ 4 / 5) (hs'0 : 0 < s') (hs'5 : s' ≤ 5)
    (spec : FactorSpec k N) (hgr : GridReady2 k N spec a₁ b₁ a₂ b₂ δ)
    (hw : sigmaWeight N spec.Vs d ≠ 0)
    {j m : ℕ}
    (hj : j ∈ Finset.Icc 1 (gridTopIdxA N (Qlevel N / spec.Vs.prod) a₁ b₁))
    (hm : m ∈ Finset.Icc 1 (gridTopIdxA N (Qlevel N / spec.Vs.prod) a₂ b₂))
    (hp₁ : p₁ ∈ primeBand N (gridAlphaA N (Qlevel N / spec.Vs.prod) a₁ j / Δgrid N)
        (gridAlphaA N (Qlevel N / spec.Vs.prod) a₁ j))
    (hp₂ : p₂ ∈ primeBand N (gridAlphaA N (Qlevel N / spec.Vs.prod) a₂ m / Δgrid N)
        (gridAlphaA N (Qlevel N / spec.Vs.prod) a₂ m)) :
    s_hi_fix k N (Qlevel N / spec.Vs.prod) a₁ a₂ s' j m ≤
      s' * (1 - Real.log (p₁ : ℝ) / Real.log (dBar N d) -
        Real.log (p₂ : ℝ) / Real.log (dBar N d)) + δ := by
  set Vbar := Qlevel N / spec.Vs.prod
  have hV1 : 1 < Vbar := hgr.hV_gt1
  have hlogV : 0 < Real.log Vbar := Real.log_pos hV1
  have hlogΔ : 0 < Real.log (Δgrid N) := Real.log_pos (Δgrid_gt_one hN2)
  have hdb := spec.dBar_bounds hN2 hw
  have hdBar_gt1 : 1 < dBar N d := lt_of_lt_of_le hV1 hdb.1
  have hlogd : 0 < Real.log (dBar N d) := Real.log_pos hdBar_gt1
  have hlogV_le_d : Real.log Vbar ≤ Real.log (dBar N d) := Real.log_le_log (by linarith) hdb.1
  rcases Finset.mem_Icc.mp hj with ⟨hj1, hjr⟩
  rcases Finset.mem_Icc.mp hm with ⟨hm1, hmr⟩
  rcases Finset.mem_filter.mp hp₁ with ⟨_, hp₁P, _, _, _, hp₁hi⟩
  rcases Finset.mem_filter.mp hp₂ with ⟨_, hp₂P, _, _, _, hp₂hi⟩
  set L₁ := Real.log (gridAlphaA N Vbar a₁ (j - 1))
  set L₂ := Real.log (gridAlphaA N Vbar a₂ (m - 1))
  set D := Real.log (Δgrid N)
  have hα_ge1 : 1 ≤ gridAlphaA N Vbar a₁ (j - 1) := by
    have h4 := hgr.hα0_ge4.trans
      ((gridAlphaA_strictMono hN2 (by linarith)).monotone (Nat.zero_le (j - 1)))
    linarith
  have hβ_ge1 : 1 ≤ gridAlphaA N Vbar a₂ (m - 1) := by
    have h4 := hgr.hβ0_ge4.trans
      ((gridAlphaA_strictMono hN2 (by linarith)).monotone (Nat.zero_le (m - 1)))
    linarith
  have hL₁_nn : 0 ≤ L₁ := Real.log_nonneg hα_ge1
  have hL₂_nn : 0 ≤ L₂ := Real.log_nonneg hβ_ge1
  have hL12_le : L₁ + L₂ ≤ Real.log Vbar := by
    have h1 : L₁ ≤ b₁ * Real.log Vbar := by
      calc L₁ ≤ Real.log (Vbar ^ b₁) := Real.log_le_log (by linarith)
            (((gridAlphaA_strictMono hN2 (by linarith)).monotone ((Nat.sub_le j 1).trans hjr)).trans hgr.hαr_le_V)
        _ = b₁ * Real.log Vbar := Real.log_rpow (by linarith) b₁
    have h2 : L₂ ≤ b₂ * Real.log Vbar := by
      calc L₂ ≤ Real.log (Vbar ^ b₂) := Real.log_le_log (by linarith)
            (((gridAlphaA_strictMono hN2 (by linarith)).monotone ((Nat.sub_le m 1).trans hmr)).trans hgr.hβr_le_V)
        _ = b₂ * Real.log Vbar := Real.log_rpow (by linarith) b₂
    nlinarith
  have hlogp₁_le : Real.log (p₁ : ℝ) ≤ L₁ + D := by
    have h1 : (p₁ : ℝ) ≤ gridAlphaA N Vbar a₁ (j - 1) * Δgrid N := by
      rw [← gridAlphaA_succ, show j - 1 + 1 = j by omega]; exact hp₁hi.le
    have h2 := Real.log_le_log (by exact_mod_cast hp₁P.pos) h1
    rwa [Real.log_mul (by linarith) (Δgrid_pos hN2).ne'] at h2
  have hlogp₂_le : Real.log (p₂ : ℝ) ≤ L₂ + D := by
    have h1 : (p₂ : ℝ) ≤ gridAlphaA N Vbar a₂ (m - 1) * Δgrid N := by
      rw [← gridAlphaA_succ, show m - 1 + 1 = m by omega]; exact hp₂hi.le
    have h2 := Real.log_le_log (by exact_mod_cast hp₂P.pos) h1
    rwa [Real.log_mul (by linarith) (Δgrid_pos hN2).ne'] at h2
  have hden_pos : 0 < Real.log Vbar + (k : ℝ) * D := by positivity
  have hstep1 : (Real.log (p₁ : ℝ) + Real.log (p₂ : ℝ)) / Real.log (dBar N d) ≤
      (L₁ + L₂ + 2 * D) / Real.log Vbar :=
    div_le_div₀ (by linarith) (by linarith) hlogV hlogV_le_d
  have hstep2 : (L₁ + L₂ + 2 * D) / Real.log Vbar - (L₁ + L₂) / (Real.log Vbar + (k : ℝ) * D) ≤
      ((k : ℝ) + 2) * D / Real.log Vbar := by
    have hrew : (L₁ + L₂ + 2 * D) / Real.log Vbar - (L₁ + L₂) / (Real.log Vbar + (k : ℝ) * D) =
        ((L₁ + L₂) * ((k : ℝ) * D)) / (Real.log Vbar * (Real.log Vbar + (k : ℝ) * D)) +
        2 * D / Real.log Vbar := by
      field_simp [hlogV.ne', hden_pos.ne']; ring
    rw [hrew]
    have ht1 : ((L₁ + L₂) * ((k : ℝ) * D)) / (Real.log Vbar * (Real.log Vbar + (k : ℝ) * D)) ≤
        (k : ℝ) * D / Real.log Vbar := by
      calc _ ≤ (Real.log Vbar * ((k : ℝ) * D)) / (Real.log Vbar * Real.log Vbar) :=
            div_le_div₀ (by positivity)
              (mul_le_mul_of_nonneg_right hL12_le (by positivity))
              (mul_pos hlogV hlogV)
              (mul_le_mul_of_nonneg_left (by linarith [mul_nonneg (Nat.cast_nonneg k) hlogΔ.le])
                hlogV.le)
        _ = (k : ℝ) * D / Real.log Vbar := by field_simp [hlogV.ne']
    have hsum : (k : ℝ) * D / Real.log Vbar + 2 * D / Real.log Vbar =
        ((k : ℝ) + 2) * D / Real.log Vbar := by ring
    linarith
  have hdiff_eq : s_hi_fix k N Vbar a₁ a₂ s' j m -
      s' * (1 - Real.log (p₁ : ℝ) / Real.log (dBar N d) -
        Real.log (p₂ : ℝ) / Real.log (dBar N d)) =
      s' * ((Real.log (p₁ : ℝ) + Real.log (p₂ : ℝ)) / Real.log (dBar N d) -
        (L₁ + L₂) / (Real.log Vbar + (k : ℝ) * D)) := by
    unfold s_hi_fix; dsimp only [L₁, L₂, D]; ring
  have hmul : s' * (((k : ℝ) + 2) * D / Real.log Vbar) ≤
      10 * ((k : ℝ) + 12) * D / Real.log Vbar := by
    rw [show s' * (((k : ℝ) + 2) * D / Real.log Vbar) =
        s' * ((k : ℝ) + 2) * D / Real.log Vbar by ring]
    refine div_le_div_of_nonneg_right ?_ hlogV.le
    refine mul_le_mul_of_nonneg_right ?_ hlogΔ.le
    nlinarith only [hs'0, hs'5, Nat.cast_nonneg (α := ℝ) k]
  have hle1 : s' * ((Real.log (p₁ : ℝ) + Real.log (p₂ : ℝ)) / Real.log (dBar N d) -
      (L₁ + L₂) / (Real.log Vbar + (k : ℝ) * D)) ≤ s' * (((k : ℝ) + 2) * D / Real.log Vbar) :=
    mul_le_mul_of_nonneg_left (by linarith) hs'0.le
  linarith [hgr.hlog_ratio]

lemma s_hi_var_bounds {k N : ℕ} {a₁ b₁ a₂ b₂ δ : ℝ}
    (hN2 : 2 ≤ N) (ha₁ : 1 / 5 ≤ a₁) (hab₁ : a₁ < b₁) (h1_lo : 1 ≤ (1 - b₁ - b₂) / b₁)
    (hδ1 : δ ≤ 1 / 4)
    (spec : FactorSpec k N) (hgr : GridReady2 k N spec a₁ b₁ a₂ b₂ δ)
    {j m : ℕ}
    (hj : j ∈ Finset.Icc 1 (gridTopIdxA N (Qlevel N / spec.Vs.prod) a₁ b₁))
    (hm : m ∈ Finset.Icc 1 (gridTopIdxA N (Qlevel N / spec.Vs.prod) a₂ b₂)) :
    1 ≤ s_hi_var k N (Qlevel N / spec.Vs.prod) a₁ a₂ j m ∧
      s_hi_var k N (Qlevel N / spec.Vs.prod) a₁ a₂ j m ≤ 10 := by
  set Vbar := Qlevel N / spec.Vs.prod
  have hV1 : 1 < Vbar := hgr.hV_gt1
  have hlogV : 0 < Real.log Vbar := Real.log_pos hV1
  have hlogΔ : 0 < Real.log (Δgrid N) := Real.log_pos (Δgrid_gt_one hN2)
  rcases Finset.mem_Icc.mp hj with ⟨hj1, hjr⟩
  rcases Finset.mem_Icc.mp hm with ⟨hm1, hmr⟩
  set L₁ := Real.log (gridAlphaA N Vbar a₁ (j - 1))
  set L₂ := Real.log (gridAlphaA N Vbar a₂ (m - 1))
  have hα_ge : Vbar ^ a₁ ≤ gridAlphaA N Vbar a₁ (j - 1) := by
    rw [← gridAlphaA_zero N Vbar a₁]
    exact (gridAlphaA_strictMono hN2 (by linarith)).monotone (Nat.zero_le (j - 1))
  have hα_le : gridAlphaA N Vbar a₁ (j - 1) ≤ Vbar ^ b₁ :=
    ((gridAlphaA_strictMono hN2 (by linarith)).monotone ((Nat.sub_le j 1).trans hjr)).trans hgr.hαr_le_V
  have hβ_le : gridAlphaA N Vbar a₂ (m - 1) ≤ Vbar ^ b₂ :=
    ((gridAlphaA_strictMono hN2 (by linarith)).monotone ((Nat.sub_le m 1).trans hmr)).trans hgr.hβr_le_V
  have hL₁_ge : a₁ * Real.log Vbar ≤ L₁ := by
    calc a₁ * Real.log Vbar = Real.log (Vbar ^ a₁) := (Real.log_rpow (by linarith) a₁).symm
      _ ≤ L₁ := Real.log_le_log (Real.rpow_pos_of_pos (by linarith) a₁) hα_ge
  have hL₁_pos : 0 < L₁ := lt_of_lt_of_le (mul_pos (by linarith) hlogV) hL₁_ge
  have hL₁_le : L₁ ≤ b₁ * Real.log Vbar := by
    calc L₁ ≤ Real.log (Vbar ^ b₁) := Real.log_le_log (gridAlphaA_pos hN2 (by linarith) _) hα_le
      _ = b₁ * Real.log Vbar := Real.log_rpow (by linarith) b₁
  have hL₂_le : L₂ ≤ b₂ * Real.log Vbar := by
    calc L₂ ≤ Real.log (Vbar ^ b₂) := Real.log_le_log (gridAlphaA_pos hN2 (by linarith) _) hβ_le
      _ = b₂ * Real.log Vbar := Real.log_rpow (by linarith) b₂
  have hL₂_nn : 0 ≤ L₂ := Real.log_nonneg (by
    have h4 := hgr.hβ0_ge4.trans
      ((gridAlphaA_strictMono hN2 (by linarith)).monotone (Nat.zero_le (m - 1)))
    linarith)
  unfold s_hi_var
  refine ⟨?_, ?_⟩
  · rw [one_le_div hL₁_pos]
    have hb : b₁ ≤ 1 - b₁ - b₂ := (one_le_div (by linarith)).mp h1_lo
    have hkD : 0 ≤ (k : ℝ) * Real.log (Δgrid N) := by positivity
    nlinarith
  · rw [div_le_iff₀ hL₁_pos]
    have hL1_5 : (1 / 5 : ℝ) * Real.log Vbar ≤ L₁ := by nlinarith
    have hkD_le : (k : ℝ) * Real.log (Δgrid N) ≤ Real.log Vbar := by
      have hrat := (div_le_iff₀ hlogV).mp hgr.hlog_ratio
      nlinarith [hlogΔ, Nat.cast_nonneg (α := ℝ) k]
    nlinarith

lemma s_hi_var_cutoff_le {k N d p₁ p₂ : ℕ} {a₁ b₁ a₂ b₂ δ : ℝ}
    (hN2 : 2 ≤ N) (ha₁ : 1 / 5 ≤ a₁) (hab₁ : a₁ < b₁) (h1_lo : 1 ≤ (1 - b₁ - b₂) / b₁)
    (hδ1 : δ ≤ 1 / 4)
    (spec : FactorSpec k N) (hgr : GridReady2 k N spec a₁ b₁ a₂ b₂ δ)
    (hd : d ∈ Finset.Icc 1 N) (hw : sigmaWeight N spec.Vs d ≠ 0)
    {j m : ℕ}
    (hj : j ∈ Finset.Icc 1 (gridTopIdxA N (Qlevel N / spec.Vs.prod) a₁ b₁))
    (hm : m ∈ Finset.Icc 1 (gridTopIdxA N (Qlevel N / spec.Vs.prod) a₂ b₂))
    (hp₁ : p₁ ∈ primeBand N (gridAlphaA N (Qlevel N / spec.Vs.prod) a₁ j / Δgrid N)
        (gridAlphaA N (Qlevel N / spec.Vs.prod) a₁ j))
    (hp₂ : p₂ ∈ primeBand N (gridAlphaA N (Qlevel N / spec.Vs.prod) a₂ m / Δgrid N)
        (gridAlphaA N (Qlevel N / spec.Vs.prod) a₂ m)) :
    (dBar N (d * p₁ * p₂)) ^ (1 / s_hi_var k N (Qlevel N / spec.Vs.prod) a₁ a₂ j m) ≤
      (p₁ : ℝ) := by
  set Vbar := Qlevel N / spec.Vs.prod
  have hV1 : 1 < Vbar := hgr.hV_gt1
  have hdb := spec.dBar_bounds hN2 hw
  have hdBar_gt1 : 1 < dBar N d := lt_of_lt_of_le hV1 hdb.1
  have hlogd_le : Real.log (dBar N d) ≤ Real.log Vbar + (k : ℝ) * Real.log (Δgrid N) := by
    calc Real.log (dBar N d) ≤ Real.log (Vbar * (Δgrid N) ^ k) :=
          Real.log_le_log (by linarith) hdb.2
      _ = Real.log Vbar + (k : ℝ) * Real.log (Δgrid N) := by
          rw [Real.log_mul (by linarith) (pow_pos (Δgrid_pos hN2) k).ne', Real.log_pow]
  rcases Finset.mem_Icc.mp hj with ⟨hj1, _⟩
  rcases Finset.mem_Icc.mp hm with ⟨hm1, _⟩
  rcases Finset.mem_filter.mp hp₁ with ⟨_, hp₁P, _, _, hp₁lo, _⟩
  rcases Finset.mem_filter.mp hp₂ with ⟨_, hp₂P, _, _, hp₂lo, _⟩
  have hp₁lo' : gridAlphaA N Vbar a₁ (j - 1) ≤ (p₁ : ℝ) := by
    rwa [show j = (j - 1) + 1 by omega, gridAlphaA_div_Δ N hN2] at hp₁lo
  have hp₂lo' : gridAlphaA N Vbar a₂ (m - 1) ≤ (p₂ : ℝ) := by
    rwa [show m = (m - 1) + 1 by omega, gridAlphaA_div_Δ N hN2] at hp₂lo
  have hα_gt1 : 1 < gridAlphaA N Vbar a₁ (j - 1) := by
    have h4 := hgr.hα0_ge4.trans
      ((gridAlphaA_strictMono hN2 (by linarith)).monotone (Nat.zero_le (j - 1)))
    linarith
  have hL₁_pos : 0 < Real.log (gridAlphaA N Vbar a₁ (j - 1)) := Real.log_pos hα_gt1
  have hL₁_le : Real.log (gridAlphaA N Vbar a₁ (j - 1)) ≤ Real.log (p₁ : ℝ) :=
    Real.log_le_log (by linarith) hp₁lo'
  have hL₂_le : Real.log (gridAlphaA N Vbar a₂ (m - 1)) ≤ Real.log (p₂ : ℝ) :=
    Real.log_le_log (gridAlphaA_pos hN2 (by linarith) _) hp₂lo'
  have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
  have hdBar12_pos : 0 < dBar N (d * p₁ * p₂) := by
    unfold dBar; exact div_pos (Qlevel_pos (by omega)) (by positivity)
  have hshi_ge1 := (s_hi_var_bounds hN2 ha₁ hab₁ h1_lo hδ1 spec hgr hj hm).1
  rw [← Real.log_le_log_iff (Real.rpow_pos_of_pos hdBar12_pos _) (by exact_mod_cast hp₁P.pos),
    Real.log_rpow hdBar12_pos, one_div_mul_eq_div, div_le_iff₀ (by linarith)]
  have hlog12 : Real.log (dBar N (d * p₁ * p₂)) =
      Real.log (dBar N d) - Real.log (p₁ : ℝ) - Real.log (p₂ : ℝ) := by
    have h1 : dBar N (d * p₁ * p₂) = dBar N d / ((p₁ : ℝ) * (p₂ : ℝ)) := by
      unfold dBar; rw [Nat.cast_mul, Nat.cast_mul, div_div, mul_assoc]
    rw [h1, Real.log_div (by linarith) (by positivity),
      Real.log_mul (by positivity) (by positivity)]
    ring
  rw [hlog12]
  have hmul_le : Real.log (gridAlphaA N Vbar a₁ (j - 1)) *
      s_hi_var k N Vbar a₁ a₂ j m ≤ Real.log (p₁ : ℝ) * s_hi_var k N Vbar a₁ a₂ j m :=
    mul_le_mul_of_nonneg_right hL₁_le (by linarith)
  have hcancel : Real.log (gridAlphaA N Vbar a₁ (j - 1)) * s_hi_var k N Vbar a₁ a₂ j m =
      Real.log Vbar + (k : ℝ) * Real.log (Δgrid N) -
        Real.log (gridAlphaA N Vbar a₁ (j - 1)) - Real.log (gridAlphaA N Vbar a₂ (m - 1)) := by
    unfold s_hi_var; exact mul_div_cancel₀ _ hL₁_pos.ne'
  linarith

lemma s_hi_var_gap_le {k N d p₁ p₂ : ℕ} {a₁ b₁ a₂ b₂ δ : ℝ}
    (hN2 : 2 ≤ N) (ha₁ : 1 / 5 ≤ a₁) (hb2 : b₂ ≤ 1)
    (spec : FactorSpec k N) (hgr : GridReady2 k N spec a₁ b₁ a₂ b₂ δ)
    (hw : sigmaWeight N spec.Vs d ≠ 0)
    {j m : ℕ}
    (hj : j ∈ Finset.Icc 1 (gridTopIdxA N (Qlevel N / spec.Vs.prod) a₁ b₁))
    (hm : m ∈ Finset.Icc 1 (gridTopIdxA N (Qlevel N / spec.Vs.prod) a₂ b₂))
    (hp₁ : p₁ ∈ primeBand N (gridAlphaA N (Qlevel N / spec.Vs.prod) a₁ j / Δgrid N)
        (gridAlphaA N (Qlevel N / spec.Vs.prod) a₁ j))
    (hp₂ : p₂ ∈ primeBand N (gridAlphaA N (Qlevel N / spec.Vs.prod) a₂ m / Δgrid N)
        (gridAlphaA N (Qlevel N / spec.Vs.prod) a₂ m)) :
    s_hi_var k N (Qlevel N / spec.Vs.prod) a₁ a₂ j m ≤
      (1 - Real.log (p₁ : ℝ) / Real.log (dBar N d) -
        Real.log (p₂ : ℝ) / Real.log (dBar N d)) /
        (Real.log (p₁ : ℝ) / Real.log (dBar N d)) + δ := by
  set Vbar := Qlevel N / spec.Vs.prod
  have hV1 : 1 < Vbar := hgr.hV_gt1
  have hlogV : 0 < Real.log Vbar := Real.log_pos hV1
  have hlogΔ : 0 < Real.log (Δgrid N) := Real.log_pos (Δgrid_gt_one hN2)
  have hdb := spec.dBar_bounds hN2 hw
  have hdBar_gt1 : 1 < dBar N d := lt_of_lt_of_le hV1 hdb.1
  have hlogd : 0 < Real.log (dBar N d) := Real.log_pos hdBar_gt1
  have hlogV_le_d : Real.log Vbar ≤ Real.log (dBar N d) := Real.log_le_log (by linarith) hdb.1
  rcases Finset.mem_Icc.mp hj with ⟨hj1, _⟩
  rcases Finset.mem_Icc.mp hm with ⟨hm1, hmr⟩
  rcases Finset.mem_filter.mp hp₁ with ⟨_, hp₁P, _, _, hp₁lo, hp₁hi⟩
  rcases Finset.mem_filter.mp hp₂ with ⟨_, hp₂P, _, _, _, hp₂hi⟩
  set L₁ := Real.log (gridAlphaA N Vbar a₁ (j - 1))
  set L₂ := Real.log (gridAlphaA N Vbar a₂ (m - 1))
  set D := Real.log (Δgrid N)
  have hα_ge : Vbar ^ a₁ ≤ gridAlphaA N Vbar a₁ (j - 1) := by
    rw [← gridAlphaA_zero N Vbar a₁]
    exact (gridAlphaA_strictMono hN2 (by linarith)).monotone (Nat.zero_le (j - 1))
  have hL₁_ge : (1 / 5 : ℝ) * Real.log Vbar ≤ L₁ := by
    calc (1 / 5 : ℝ) * Real.log Vbar ≤ a₁ * Real.log Vbar := by nlinarith
      _ = Real.log (Vbar ^ a₁) := (Real.log_rpow (by linarith) a₁).symm
      _ ≤ L₁ := Real.log_le_log (Real.rpow_pos_of_pos (by linarith) a₁) hα_ge
  have hL₁_pos : 0 < L₁ := by linarith
  have hL₂_nn : 0 ≤ L₂ := Real.log_nonneg (by
    have h4 := hgr.hβ0_ge4.trans
      ((gridAlphaA_strictMono hN2 (by linarith)).monotone (Nat.zero_le (m - 1)))
    linarith)
  have hp₁lo' : gridAlphaA N Vbar a₁ (j - 1) ≤ (p₁ : ℝ) := by
    rwa [show j = (j - 1) + 1 by omega, gridAlphaA_div_Δ N hN2] at hp₁lo
  have hlogp₁_pos : 0 < Real.log (p₁ : ℝ) :=
    lt_of_lt_of_le hL₁_pos (Real.log_le_log (gridAlphaA_pos hN2 (by linarith) _) hp₁lo')
  have hlogp₁_le : Real.log (p₁ : ℝ) ≤ L₁ + D := by
    have h1 : (p₁ : ℝ) ≤ gridAlphaA N Vbar a₁ (j - 1) * Δgrid N := by
      rw [← gridAlphaA_succ, show j - 1 + 1 = j by omega]; exact hp₁hi.le
    have h2 := Real.log_le_log (by exact_mod_cast hp₁P.pos) h1
    rwa [Real.log_mul (gridAlphaA_pos hN2 (by linarith) _).ne' (Δgrid_pos hN2).ne'] at h2
  have hlogp₂_le : Real.log (p₂ : ℝ) ≤ L₂ + D := by
    have h1 : (p₂ : ℝ) ≤ gridAlphaA N Vbar a₂ (m - 1) * Δgrid N := by
      rw [← gridAlphaA_succ, show m - 1 + 1 = m by omega]; exact hp₂hi.le
    have h2 := Real.log_le_log (by exact_mod_cast hp₂P.pos) h1
    rwa [Real.log_mul (gridAlphaA_pos hN2 (by linarith) _).ne' (Δgrid_pos hN2).ne'] at h2
  have hL₁_D_pos : 0 < L₁ + D := by linarith
  have hrhs_eq : (1 - Real.log (p₁ : ℝ) / Real.log (dBar N d) -
      Real.log (p₂ : ℝ) / Real.log (dBar N d)) / (Real.log (p₁ : ℝ) / Real.log (dBar N d)) =
      (Real.log (dBar N d) - Real.log (p₂ : ℝ)) / Real.log (p₁ : ℝ) - 1 := by
    field_simp [hlogd.ne', hlogp₁_pos.ne']; ring
  have hlhs_eq : s_hi_var k N Vbar a₁ a₂ j m = (Real.log Vbar + (k : ℝ) * D - L₂) / L₁ - 1 := by
    have hne : Real.log (gridAlphaA N Vbar a₁ (j - 1)) ≠ 0 := hL₁_pos.ne'
    unfold s_hi_var; dsimp only [L₁, L₂, D]; field_simp [hne]; ring
  have hnum_ge : Real.log Vbar - L₂ - D ≤ Real.log (dBar N d) - Real.log (p₂ : ℝ) := by linarith
  have hfrac_ge : (Real.log Vbar - L₂ - D) / (L₁ + D) ≤
      (Real.log (dBar N d) - Real.log (p₂ : ℝ)) / Real.log (p₁ : ℝ) := by
    by_cases hnn : 0 ≤ Real.log Vbar - L₂ - D
    · exact div_le_div₀ (by linarith) hnum_ge hlogp₁_pos hlogp₁_le
    · push Not at hnn
      have h1 : (Real.log Vbar - L₂ - D) / (L₁ + D) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg hnn.le hL₁_D_pos.le
      have hp₂_le_V : (p₂ : ℝ) ≤ Vbar ^ b₂ :=
        hp₂hi.le.trans (((gridAlphaA_strictMono hN2 (by linarith)).monotone hmr).trans hgr.hβr_le_V)
      have hlogp₂_lt : Real.log (p₂ : ℝ) ≤ Real.log Vbar := by
        calc Real.log (p₂ : ℝ) ≤ Real.log (Vbar ^ b₂) :=
              Real.log_le_log (by exact_mod_cast hp₂P.pos) hp₂_le_V
          _ = b₂ * Real.log Vbar := Real.log_rpow (by linarith) b₂
          _ ≤ Real.log Vbar := by nlinarith [hlogV, hb2]
      have h2 : 0 ≤ (Real.log (dBar N d) - Real.log (p₂ : ℝ)) / Real.log (p₁ : ℝ) :=
        div_nonneg (by linarith) hlogp₁_pos.le
      linarith
  have hdiff_id : (Real.log Vbar + (k : ℝ) * D - L₂) / L₁ -
      (Real.log Vbar - L₂ - D) / (L₁ + D) =
      ((Real.log Vbar - L₂) * D) / (L₁ * (L₁ + D)) + (k : ℝ) * D / L₁ + D / (L₁ + D) := by
    field_simp [hL₁_pos.ne', hL₁_D_pos.ne']; ring
  have h1_L₁ : 1 / L₁ ≤ 5 / Real.log Vbar := by
    rw [div_le_div_iff₀ hL₁_pos hlogV]; linarith
  have ht1 : ((Real.log Vbar - L₂) * D) / (L₁ * (L₁ + D)) ≤ 25 * D / Real.log Vbar := by
    have hprod_ge : (1 / 25 : ℝ) * (Real.log Vbar) ^ 2 ≤ L₁ * (L₁ + D) := by nlinarith
    calc ((Real.log Vbar - L₂) * D) / (L₁ * (L₁ + D))
        ≤ (Real.log Vbar * D) / ((1 / 25 : ℝ) * (Real.log Vbar) ^ 2) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right (by linarith) hlogΔ.le)
            (by positivity) hprod_ge
      _ = 25 * D / Real.log Vbar := by field_simp [hlogV.ne']
  have ht2 : (k : ℝ) * D / L₁ ≤ 5 * (k : ℝ) * D / Real.log Vbar := by
    calc (k : ℝ) * D / L₁ = ((k : ℝ) * D) * (1 / L₁) := by ring
      _ ≤ ((k : ℝ) * D) * (5 / Real.log Vbar) := mul_le_mul_of_nonneg_left h1_L₁ (by positivity)
      _ = 5 * (k : ℝ) * D / Real.log Vbar := by ring
  have ht3 : D / (L₁ + D) ≤ 5 * D / Real.log Vbar := by
    calc D / (L₁ + D) ≤ D / L₁ := div_le_div_of_nonneg_left hlogΔ.le hL₁_pos (by linarith)
      _ = D * (1 / L₁) := by ring
      _ ≤ D * (5 / Real.log Vbar) := mul_le_mul_of_nonneg_left h1_L₁ hlogΔ.le
      _ = 5 * D / Real.log Vbar := by ring
  have hsum_le : 25 * D / Real.log Vbar + 5 * (k : ℝ) * D / Real.log Vbar + 5 * D / Real.log Vbar ≤
      10 * ((k : ℝ) + 12) * D / Real.log Vbar := by
    rw [show 25 * D / Real.log Vbar + 5 * (k : ℝ) * D / Real.log Vbar + 5 * D / Real.log Vbar =
        (5 * (k : ℝ) + 30) * D / Real.log Vbar by ring]
    refine div_le_div_of_nonneg_right ?_ hlogV.le
    refine mul_le_mul_of_nonneg_right ?_ hlogΔ.le
    linarith [Nat.cast_nonneg (α := ℝ) k]
  linarith [hgr.hlog_ratio]

lemma outer_shift_le {a₁ b₁ E : ℝ} {I_δ I_0 : ℝ → ℝ}
    (ha₁ : 1 / 5 ≤ a₁) (hab₁ : a₁ < b₁) (hb₁ : b₁ ≤ 4 / 5) (hE : 0 ≤ E)
    (hc_δ : ContinuousOn I_δ (Set.Icc a₁ b₁)) (hc_0 : ContinuousOn I_0 (Set.Icc a₁ b₁))
    (hle : ∀ t ∈ Set.Icc a₁ b₁, I_δ t ≤ I_0 t + E) :
    ∫ t in a₁..b₁, (1 / t) * I_δ t ≤ (∫ t in a₁..b₁, (1 / t) * I_0 t) + 2 * E := by
  have h1t : ContinuousOn (fun t : ℝ => 1 / t) (Set.Icc a₁ b₁) :=
    continuousOn_const.div continuousOn_id fun t ht => by change t ≠ 0; linarith [ha₁, ht.1]
  have hi_δ : IntervalIntegrable (fun t => (1 / t) * I_δ t) volume a₁ b₁ :=
    (h1t.mul hc_δ).intervalIntegrable_of_Icc hab₁.le
  have hi_0 : IntervalIntegrable (fun t => (1 / t) * I_0 t) volume a₁ b₁ :=
    (h1t.mul hc_0).intervalIntegrable_of_Icc hab₁.le
  have hi_E : IntervalIntegrable (fun t => (1 / t) * E) volume a₁ b₁ :=
    (h1t.mul continuousOn_const).intervalIntegrable_of_Icc hab₁.le
  have hmono := intervalIntegral.integral_mono_on hab₁.le hi_δ (hi_0.add hi_E) fun t ht => by
    change (1 / t) * I_δ t ≤ (1 / t) * I_0 t + (1 / t) * E
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (hle t ht) (div_nonneg zero_le_one (by linarith [ha₁, ht.1]))
  rw [intervalIntegral.integral_add hi_0 hi_E, intervalIntegral.integral_mul_const,
    integral_one_div_eq_log_div_1978 (by linarith) hab₁.le] at hmono
  have hlog : Real.log (b₁ / a₁) ≤ 2 := by
    have hdiv : b₁ / a₁ ≤ 4 := by rw [div_le_iff₀ (by linarith)]; linarith
    exact (Real.log_le_log (div_pos (by linarith) (by linarith)) hdiv).trans log_four_lt_two.le
  have hmul : Real.log (b₁ / a₁) * E ≤ 2 * E := mul_le_mul_of_nonneg_right hlog hE
  linarith

lemma A_sub_H_eq_one_sub_H (n N₀ : ℕ) {s : ℝ} (hs1 : 1 ≤ s) (hs3 : s ≤ 3) :
    A_sieve s - H_kN n N₀ s = 1 - H_kN n N₀ s := by
  have hA : A_sieve s = 1 := BjsBridge.u_F_on_zero_three (by linarith) hs3
  rw [hA]

/-! ### 2. Unified Rectangle Two-Prime Engine (`Γ₆, Γ₈`) -/

private lemma rect_engine_split {k N : ℕ} {a₁ b₁ a₂ b₂ δ ε : ℝ}
    (hN4 : 4 ≤ N) (ha₁ : 1 / 5 ≤ a₁) (hab₁ : a₁ < b₁) (ha₂ : 1 / 5 ≤ a₂) (hab₂ : a₂ < b₂)
    (hb12 : b₁ + b₂ ≤ 4 / 5) (hε : 0 < ε)
    (spec : FactorSpec k N) (hgr : GridReady2 k N spec a₁ b₁ a₂ b₂ δ)
    (z_fn : ℕ → ℕ → ℕ → ℝ)
    (hrec_d : ∀ Y a b : ℝ, (N : ℝ) ^ (δ₀ ^ (1 + k)) ≤ Y → 1 / 5 ≤ a → a ≤ b → b ≤ 4 / 5 →
      ∑ p ∈ primeBinY Y a b, (1 : ℝ) / (p : ℝ) ≤ 3)
    (hts1 : ∑ p ∈ (Finset.Ico (Nat.ceil (gridAlphaA N (Qlevel N / spec.Vs.prod) a₁
        (gridTopIdxA N (Qlevel N / spec.Vs.prod) a₁ b₁)))
        (Nat.ceil (gridAlphaA N (Qlevel N / spec.Vs.prod) a₁
          (gridTopIdxA N (Qlevel N / spec.Vs.prod) a₁ b₁) * (Δgrid N) ^ (k + 1)))).filter Nat.Prime,
        (1 : ℝ) / (p : ℝ) ≤ (ε / 48) / (Real.log (N : ℝ)) ^ 2)
    (hts2 : ∑ p ∈ (Finset.Ico (Nat.ceil (gridAlphaA N (Qlevel N / spec.Vs.prod) a₂
        (gridTopIdxA N (Qlevel N / spec.Vs.prod) a₂ b₂)))
        (Nat.ceil (gridAlphaA N (Qlevel N / spec.Vs.prod) a₂
          (gridTopIdxA N (Qlevel N / spec.Vs.prod) a₂ b₂) * (Δgrid N) ^ (k + 1)))).filter Nat.Prime,
        (1 : ℝ) / (p : ℝ) ≤ (ε / 48) / (Real.log (N : ℝ)) ^ 2) :
    let Vbar := Qlevel N / spec.Vs.prod
    let α := gridAlphaA N Vbar a₁
    let β := gridAlphaA N Vbar a₂
    let r₁ := gridTopIdxA N Vbar a₁ b₁
    let r₂ := gridTopIdxA N Vbar a₂ b₂
    ∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d *
      (∑ p₁ ∈ siftBand N d ((dBar N d) ^ a₁) ((dBar N d) ^ b₁),
        ∑ p₂ ∈ siftBand N d ((dBar N d) ^ a₂) ((dBar N d) ^ b₂),
          siftCount N (d * p₁ * p₂) (z_fn N d p₁)) ≤
    (∑ j ∈ Finset.Icc 1 r₁, ∑ m ∈ Finset.Icc 1 r₂,
      ∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d *
        ∑ p₁ ∈ primeBand N (α j / Δgrid N) (α j),
          ∑ p₂ ∈ primeBand N (β m / Δgrid N) (β m),
            siftCount N (d * p₁ * p₂) (z_fn N d p₁)) +
    (ε / 8) * Theta N spec.Vs := by
  intro Vbar α β r₁ r₂
  have hN2 : 2 ≤ N := by omega
  have hr₁_ge : k + 2 ≤ r₁ := hgr.hr₁_ge
  have hr₂_ge : k + 2 ≤ r₂ := hgr.hr₂_ge
  have hr₁_ge1 : 1 ≤ r₁ := by omega
  have hr₂_ge1 : 1 ≤ r₂ := by omega
  have hαr_le_N : α r₁ ≤ (N : ℝ) :=
    (le_mul_of_one_le_right (gridAlphaA_pos hN2 (by linarith [hgr.hV_gt1]) _).le
      (one_le_pow₀ (Δgrid_gt_one hN2).le)).trans hgr.hαr_mul_le_N
  have hβr_le_N : β r₂ ≤ (N : ℝ) :=
    (le_mul_of_one_le_right (gridAlphaA_pos hN2 (by linarith [hgr.hV_gt1]) _).le
      (one_le_pow₀ (Δgrid_gt_one hN2).le)).trans hgr.hβr_mul_le_N
  have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith [hgr.hlogN_ge4]
  have hper_d : ∀ d ∈ Finset.Icc 1 N,
      sigmaWeight N spec.Vs d *
        (∑ p₁ ∈ siftBand N d ((dBar N d) ^ a₁) ((dBar N d) ^ b₁),
          ∑ p₂ ∈ siftBand N d ((dBar N d) ^ a₂) ((dBar N d) ^ b₂),
            siftCount N (d * p₁ * p₂) (z_fn N d p₁)) ≤
      sigmaWeight N spec.Vs d *
        (∑ j ∈ Finset.Icc 1 r₁, ∑ m ∈ Finset.Icc 1 r₂,
          ∑ p₁ ∈ primeBand N (α j / Δgrid N) (α j),
            ∑ p₂ ∈ primeBand N (β m / Δgrid N) (β m),
              siftCount N (d * p₁ * p₂) (z_fn N d p₁)) +
      (ε / 8) * (sigmaWeight N spec.Vs d * ThetaTerm N d) := fun d hd => by
    by_cases hw : sigmaWeight N spec.Vs d = 0
    · simp [hw]
    · have hw_nn : 0 ≤ sigmaWeight N spec.Vs d := sigmaWeight_nonneg N spec.Vs d
      have hdb := spec.dBar_bounds hN2 hw
      have hdBar_ge_N : (N : ℝ) ^ (δ₀ ^ (1 + k)) ≤ dBar N d := hgr.hV_ge_N.trans hdb.1
      obtain ⟨hα0_d, _, _, _, hd_αr_hi⟩ :=
        dBar_gridA_bands hN2 ha₁ hab₁ (by linarith) spec hgr.hV_gt1 hr₁_ge hw
      obtain ⟨hβ0_d, _, _, _, hd_βr_hi⟩ :=
        dBar_gridA_bands hN2 ha₂ hab₂ (by linarith) spec hgr.hV_gt1 hr₂_ge hw
      have hsp := twoPrime_split_rect_siftCount (d := d)
        (hi₁ := (dBar N d) ^ b₁) (hi₂ := (dBar N d) ^ b₂)
        hN2 (by linarith [hgr.hV_gt1]) hr₁_ge1 hr₂_ge1
        hα0_d hαr_le_N hβ0_d hβr_le_N (fun p₁ _ => z_fn N d p₁)
      have hT_nn : 0 ≤ ThetaTerm N d := ThetaTerm_nonneg hN2 spec hw
      have hrec_d1 : ∑ p ∈ siftBand N d ((dBar N d) ^ a₁) ((dBar N d) ^ b₁), (1 : ℝ) / (p : ℝ) ≤ 3 :=
        (Finset.sum_le_sum_of_subset_of_nonneg siftBand_subset_primeBinY fun _ _ _ => by positivity).trans
          (hrec_d (dBar N d) a₁ b₁ hdBar_ge_N ha₁ hab₁.le (by linarith))
      have hrec_d2 : ∑ p ∈ siftBand N d ((dBar N d) ^ a₂) ((dBar N d) ^ b₂), (1 : ℝ) / (p : ℝ) ≤ 3 :=
        (Finset.sum_le_sum_of_subset_of_nonneg siftBand_subset_primeBinY fun _ _ _ => by positivity).trans
          (hrec_d (dBar N d) a₂ b₂ hdBar_ge_N ha₂ hab₂.le (by linarith))
      have ht1 : ∑ p₁ ∈ siftBand N d (α r₁) ((dBar N d) ^ b₁),
          ∑ p₂ ∈ siftBand N d ((dBar N d) ^ a₂) ((dBar N d) ^ b₂),
            siftCount N (d * p₁ * p₂) (z_fn N d p₁) ≤ (ε / 16) * ThetaTerm N d := by
        have h1 := sum_rect_siftCount_le
          (S₁ := siftBand N d (α r₁) ((dBar N d) ^ b₁))
          (S₂ := siftBand N d ((dBar N d) ^ a₂) ((dBar N d) ^ b₂))
          (fun p₁ _ => z_fn N d p₁) hN4 spec hd hw
          (fun p hp => (mem_siftBand.mp hp).1) (fun p hp => (mem_siftBand.mp hp).1)
        have hst : ∑ p ∈ siftBand N d (α r₁) ((dBar N d) ^ b₁), (1 : ℝ) / (p : ℝ) ≤
            (ε / 48) / (Real.log (N : ℝ)) ^ 2 :=
          (Finset.sum_le_sum_of_subset_of_nonneg (siftBand_subset_Ico_primes hd_αr_hi)
            fun _ _ _ => by positivity).trans hts1
        calc _ ≤ (Real.log (N : ℝ)) ^ 2 * ThetaTerm N d * (((ε / 48) / (Real.log (N : ℝ)) ^ 2) * 3) :=
              h1.trans (mul_le_mul_of_nonneg_left
                (mul_le_mul hst hrec_d2 (Finset.sum_nonneg fun _ _ => by positivity) (by positivity))
                (mul_nonneg (sq_nonneg _) hT_nn))
          _ = (ε / 16) * ThetaTerm N d := by field_simp [hlogN_pos.ne']; ring
      have ht2 : ∑ p₁ ∈ siftBand N d ((dBar N d) ^ a₁) ((dBar N d) ^ b₁),
          ∑ p₂ ∈ siftBand N d (β r₂) ((dBar N d) ^ b₂),
            siftCount N (d * p₁ * p₂) (z_fn N d p₁) ≤ (ε / 16) * ThetaTerm N d := by
        have h1 := sum_rect_siftCount_le
          (S₁ := siftBand N d ((dBar N d) ^ a₁) ((dBar N d) ^ b₁))
          (S₂ := siftBand N d (β r₂) ((dBar N d) ^ b₂))
          (fun p₁ _ => z_fn N d p₁) hN4 spec hd hw
          (fun p hp => (mem_siftBand.mp hp).1) (fun p hp => (mem_siftBand.mp hp).1)
        have hst : ∑ p ∈ siftBand N d (β r₂) ((dBar N d) ^ b₂), (1 : ℝ) / (p : ℝ) ≤
            (ε / 48) / (Real.log (N : ℝ)) ^ 2 :=
          (Finset.sum_le_sum_of_subset_of_nonneg (siftBand_subset_Ico_primes hd_βr_hi)
            fun _ _ _ => by positivity).trans hts2
        calc _ ≤ (Real.log (N : ℝ)) ^ 2 * ThetaTerm N d * (3 * ((ε / 48) / (Real.log (N : ℝ)) ^ 2)) :=
              h1.trans (mul_le_mul_of_nonneg_left
                (mul_le_mul hrec_d1 hst (Finset.sum_nonneg fun _ _ => by positivity) (by norm_num))
                (mul_nonneg (sq_nonneg _) hT_nn))
          _ = (ε / 16) * ThetaTerm N d := by field_simp [hlogN_pos.ne']; ring
      dsimp only at hsp
      have hcomb :
          ∑ p₁ ∈ siftBand N d ((dBar N d) ^ a₁) ((dBar N d) ^ b₁),
            ∑ p₂ ∈ siftBand N d ((dBar N d) ^ a₂) ((dBar N d) ^ b₂),
              siftCount N (d * p₁ * p₂) (z_fn N d p₁) ≤
          (∑ j ∈ Finset.Icc 1 r₁, ∑ m ∈ Finset.Icc 1 r₂,
            ∑ p₁ ∈ primeBand N (α j / Δgrid N) (α j),
              ∑ p₂ ∈ primeBand N (β m / Δgrid N) (β m),
                siftCount N (d * p₁ * p₂) (z_fn N d p₁)) +
          (ε / 8) * ThetaTerm N d := by linarith
      have hmul := mul_le_mul_of_nonneg_left hcomb hw_nn
      linarith
  refine (Finset.sum_le_sum hper_d).trans_eq ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Theta_eq_sum_ThetaTerm]
  congr 1
  have hswap1 :
      ∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d *
        ∑ j ∈ Finset.Icc 1 r₁, ∑ m ∈ Finset.Icc 1 r₂,
          ∑ p₁ ∈ primeBand N (α j / Δgrid N) (α j),
            ∑ p₂ ∈ primeBand N (β m / Δgrid N) (β m),
              siftCount N (d * p₁ * p₂) (z_fn N d p₁) =
      ∑ d ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 r₁, ∑ m ∈ Finset.Icc 1 r₂,
        sigmaWeight N spec.Vs d *
          ∑ p₁ ∈ primeBand N (α j / Δgrid N) (α j),
            ∑ p₂ ∈ primeBand N (β m / Δgrid N) (β m),
              siftCount N (d * p₁ * p₂) (z_fn N d p₁) := by
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => Finset.mul_sum _ _ _
  rw [hswap1, Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_comm

private lemma rect_engine_sieve {k N₀_ref N : ℕ} {a₁ b₁ a₂ b₂ : ℝ}
    (hN2 : 2 ≤ N) (hN_ref : N₀_ref ≤ N) (hEven : Even N)
    (ha₁ : 1 / 5 ≤ a₁) (hab₁ : a₁ < b₁) (ha₂ : 1 / 5 ≤ a₂) (hab₂ : a₂ < b₂)
    (hb12 : b₁ + b₂ ≤ 4 / 5) (spec : FactorSpec k N)
    (hTh_pos : ∀ spec'' : FactorSpec (k + 2) N, 0 < Theta N spec''.Vs)
    (z_fn : ℕ → ℕ → ℕ → ℝ) (s_hi : ℕ → ℕ → ℝ)
    (hs_bd : ∀ j ∈ Finset.Icc 1 (gridTopIdxA N (Qlevel N / spec.Vs.prod) a₁ b₁),
      ∀ m ∈ Finset.Icc 1 (gridTopIdxA N (Qlevel N / spec.Vs.prod) a₂ b₂),
        1 ≤ s_hi j m ∧ s_hi j m ≤ 10)
    (hz_le : ∀ d p₁ p₂ : ℕ, d ∈ Finset.Icc 1 N → sigmaWeight N spec.Vs d ≠ 0 →
      ∀ j ∈ Finset.Icc 1 (gridTopIdxA N (Qlevel N / spec.Vs.prod) a₁ b₁),
      ∀ m ∈ Finset.Icc 1 (gridTopIdxA N (Qlevel N / spec.Vs.prod) a₂ b₂),
        p₁ ∈ primeBand N (gridAlphaA N (Qlevel N / spec.Vs.prod) a₁ j / Δgrid N)
          (gridAlphaA N (Qlevel N / spec.Vs.prod) a₁ j) →
        p₂ ∈ primeBand N (gridAlphaA N (Qlevel N / spec.Vs.prod) a₂ m / Δgrid N)
          (gridAlphaA N (Qlevel N / spec.Vs.prod) a₂ m) →
        (dBar N (d * p₁ * p₂)) ^ (1 / s_hi j m) ≤ z_fn N d p₁) :
    let Vbar := Qlevel N / spec.Vs.prod
    let α := gridAlphaA N Vbar a₁
    let β := gridAlphaA N Vbar a₂
    let r₁ := gridTopIdxA N Vbar a₁ b₁
    let r₂ := gridTopIdxA N Vbar a₂ b₂
    ∑ j ∈ Finset.Icc 1 r₁, ∑ m ∈ Finset.Icc 1 r₂,
      ∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d *
        ∑ p₁ ∈ primeBand N (α j / Δgrid N) (α j),
          ∑ p₂ ∈ primeBand N (β m / Δgrid N) (β m),
            siftCount N (d * p₁ * p₂) (z_fn N d p₁) ≤
    ∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d *
      ∑ jm ∈ Finset.Icc 1 r₁ ×ˢ Finset.Icc 1 r₂,
        ∑ p₁ ∈ primeBand N (α jm.1 / Δgrid N) (α jm.1),
          ∑ p₂ ∈ primeBand N (β jm.2 / Δgrid N) (β jm.2),
            (A_sieve (s_hi jm.1 jm.2) - H_kN (k + 2) N₀_ref (s_hi jm.1 jm.2)) *
              ThetaTerm N (d * p₁ * p₂) := by
  intro Vbar α β r₁ r₂
  have hcell : ∀ j ∈ Finset.Icc 1 r₁, ∀ m ∈ Finset.Icc 1 r₂,
      ∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d *
        ∑ p₁ ∈ primeBand N (α j / Δgrid N) (α j),
          ∑ p₂ ∈ primeBand N (β m / Δgrid N) (β m),
            siftCount N (d * p₁ * p₂) (z_fn N d p₁) ≤
      ∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d *
        ∑ p₁ ∈ primeBand N (α j / Δgrid N) (α j),
          ∑ p₂ ∈ primeBand N (β m / Δgrid N) (β m),
            (A_sieve (s_hi j m) - H_kN (k + 2) N₀_ref (s_hi j m)) *
              ThetaTerm N (d * p₁ * p₂) := fun j hj m hm => by
    have hjr : j ≤ r₁ := (Finset.mem_Icc.mp hj).2
    have hmr : m ≤ r₂ := (Finset.mem_Icc.mp hm).2
    have hα_W := gridAlphaA_ge_W_succ hN2 spec ha₁ j
    have hβ_W := gridAlphaA_ge_W_succ2 hN2 spec ha₂ m
    have hα_prod := gridAlphaA_insertOne_prod_le hN2 spec hab₁ (by linarith) hjr
    have hαβ_prod := gridAlphaA_insertTwo_prod_le hN2 spec hab₁ hab₂ hb12 hjr hmr
    have hanti :
        ∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d *
          ∑ p₁ ∈ primeBand N (α j / Δgrid N) (α j),
            ∑ p₂ ∈ primeBand N (β m / Δgrid N) (β m),
              siftCount N (d * p₁ * p₂) (z_fn N d p₁) ≤
        Phi N (β m :: α j :: spec.Vs) (s_hi j m) := by
      rw [Phi_cons2_unfold spec (α j) (β m) (s_hi j m) hN2 hα_W hβ_W hα_prod hαβ_prod]
      refine Finset.sum_le_sum fun d hd => ?_
      by_cases hw : sigmaWeight N spec.Vs d = 0
      · simp [hw]
      · refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p₁ hp₁ =>
          Finset.sum_le_sum fun p₂ hp₂ =>
            siftCount_antitone_z _ _ (hz_le d p₁ p₂ hd hw j hj m hm hp₁ hp₂))
          (sigmaWeight_nonneg N spec.Vs d)
    have hs := hs_bd j hj m hm
    have hΘ_pos : 0 < Theta N (β m :: α j :: spec.Vs) :=
      Theta_cons2_pos_of_insert hN2 spec (α j) (β m) hα_W hβ_W hα_prod hαβ_prod hTh_pos
    have hPhi_le := Phi_cons2_le_of_H_kN hs.1 hs.2 hN2 hN_ref hEven spec
      hα_W hβ_W hα_prod hαβ_prod hΘ_pos
    refine (hanti.trans hPhi_le).trans_eq ?_
    rw [Theta_cons2_unfold spec (α j) (β m) hN2 hα_W hβ_W hα_prod hαβ_prod, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [mul_left_comm]
    congr 1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun p₁ _ => Finset.mul_sum _ _ _
  refine (Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun m hm => hcell j hj m hm).trans_eq ?_
  have hswap :
      ∑ j ∈ Finset.Icc 1 r₁, ∑ m ∈ Finset.Icc 1 r₂,
        ∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d *
          ∑ p₁ ∈ primeBand N (α j / Δgrid N) (α j),
            ∑ p₂ ∈ primeBand N (β m / Δgrid N) (β m),
              (A_sieve (s_hi j m) - H_kN (k + 2) N₀_ref (s_hi j m)) * ThetaTerm N (d * p₁ * p₂) =
      ∑ d ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 r₁, ∑ m ∈ Finset.Icc 1 r₂,
        sigmaWeight N spec.Vs d *
          ∑ p₁ ∈ primeBand N (α j / Δgrid N) (α j),
            ∑ p₂ ∈ primeBand N (β m / Δgrid N) (β m),
              (A_sieve (s_hi j m) - H_kN (k + 2) N₀_ref (s_hi j m)) * ThetaTerm N (d * p₁ * p₂) := by
    have h1 : ∀ j ∈ Finset.Icc 1 r₁,
        ∑ m ∈ Finset.Icc 1 r₂, ∑ d ∈ Finset.Icc 1 N,
          sigmaWeight N spec.Vs d *
            ∑ p₁ ∈ primeBand N (α j / Δgrid N) (α j),
              ∑ p₂ ∈ primeBand N (β m / Δgrid N) (β m),
                (A_sieve (s_hi j m) - H_kN (k + 2) N₀_ref (s_hi j m)) * ThetaTerm N (d * p₁ * p₂) =
        ∑ d ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 r₂,
          sigmaWeight N spec.Vs d *
            ∑ p₁ ∈ primeBand N (α j / Δgrid N) (α j),
              ∑ p₂ ∈ primeBand N (β m / Δgrid N) (β m),
                (A_sieve (s_hi j m) - H_kN (k + 2) N₀_ref (s_hi j m)) * ThetaTerm N (d * p₁ * p₂) :=
      fun _ _ => Finset.sum_comm
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  rw [hswap]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.sum_product, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm

theorem sum_twoPrime_rect_engine (k N₀_ref : ℕ)
    {a₁ b₁ a₂ b₂ C_sh ε : ℝ}
    (ha₁ : 1 / 5 ≤ a₁) (hab₁ : a₁ < b₁) (ha₂ : 1 / 5 ≤ a₂) (hab₂ : a₂ < b₂)
    (hb1a2 : b₁ ≤ a₂) (hb12 : b₁ + b₂ ≤ 4 / 5) (hC_sh : 0 < C_sh) (hε : 0 < ε)
    (z_fn : ℕ → ℕ → ℕ → ℝ) (s_eff : ℝ → ℝ → ℝ) (s_hi : ℕ → ℝ → ℕ → ℕ → ℝ)
    (hs_eff_range : ∀ t ∈ Set.Icc a₁ b₁, ∀ u ∈ Set.Icc a₂ b₂, 1 ≤ s_eff t u ∧ s_eff t u ≤ 3)
    (hs_eff_anti_t : ∀ u ∈ Set.Icc a₂ b₂, AntitoneOn (fun t => s_eff t u) (Set.Icc a₁ b₁))
    (hs_eff_anti_u : ∀ t ∈ Set.Icc a₁ b₁, AntitoneOn (fun u => s_eff t u) (Set.Icc a₂ b₂))
    (hs_hi_bounds : ∀ N : ℕ, 4 ≤ N → ∀ spec : FactorSpec k N, ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 10 →
      GridReady2 k N spec a₁ b₁ a₂ b₂ δ →
      ∀ j ∈ Finset.Icc 1 (gridTopIdxA N (Qlevel N / spec.Vs.prod) a₁ b₁),
      ∀ m ∈ Finset.Icc 1 (gridTopIdxA N (Qlevel N / spec.Vs.prod) a₂ b₂),
        1 ≤ s_hi N (Qlevel N / spec.Vs.prod) j m ∧ s_hi N (Qlevel N / spec.Vs.prod) j m ≤ 10)
    (hz_le : ∀ N d p₁ p₂ : ℕ, 4 ≤ N → ∀ spec : FactorSpec k N, ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 10 →
      GridReady2 k N spec a₁ b₁ a₂ b₂ δ → d ∈ Finset.Icc 1 N → sigmaWeight N spec.Vs d ≠ 0 →
      ∀ j ∈ Finset.Icc 1 (gridTopIdxA N (Qlevel N / spec.Vs.prod) a₁ b₁),
      ∀ m ∈ Finset.Icc 1 (gridTopIdxA N (Qlevel N / spec.Vs.prod) a₂ b₂),
        p₁ ∈ primeBand N (gridAlphaA N (Qlevel N / spec.Vs.prod) a₁ j / Δgrid N)
          (gridAlphaA N (Qlevel N / spec.Vs.prod) a₁ j) →
        p₂ ∈ primeBand N (gridAlphaA N (Qlevel N / spec.Vs.prod) a₂ m / Δgrid N)
          (gridAlphaA N (Qlevel N / spec.Vs.prod) a₂ m) →
        (dBar N (d * p₁ * p₂)) ^ (1 / s_hi N (Qlevel N / spec.Vs.prod) j m) ≤ z_fn N d p₁)
    (hs_hi_gap : ∀ N d p₁ p₂ : ℕ, 4 ≤ N → ∀ spec : FactorSpec k N, ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 10 →
      GridReady2 k N spec a₁ b₁ a₂ b₂ δ → sigmaWeight N spec.Vs d ≠ 0 →
      ∀ j ∈ Finset.Icc 1 (gridTopIdxA N (Qlevel N / spec.Vs.prod) a₁ b₁),
      ∀ m ∈ Finset.Icc 1 (gridTopIdxA N (Qlevel N / spec.Vs.prod) a₂ b₂),
        p₁ ∈ primeBand N (gridAlphaA N (Qlevel N / spec.Vs.prod) a₁ j / Δgrid N)
          (gridAlphaA N (Qlevel N / spec.Vs.prod) a₁ j) →
        p₂ ∈ primeBand N (gridAlphaA N (Qlevel N / spec.Vs.prod) a₂ m / Δgrid N)
          (gridAlphaA N (Qlevel N / spec.Vs.prod) a₂ m) →
        s_hi N (Qlevel N / spec.Vs.prod) j m ≤
          s_eff (Real.log (p₁ : ℝ) / Real.log (dBar N d))
            (Real.log (p₂ : ℝ) / Real.log (dBar N d)) + δ)
    (hcont : ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 / 10 →
      ContinuousOn (fun t => ∫ u in a₂..b₂,
        (A_sieve (s_eff t u + δ) - H_kN (k + 2) N₀_ref (s_eff t u + δ)) / (u * (1 - t - u)))
        (Set.Icc a₁ b₁))
    (hshift : ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 10 → ∀ t ∈ Set.Icc a₁ b₁,
      ∫ u in a₂..b₂,
        (A_sieve (s_eff t u + δ) - H_kN (k + 2) N₀_ref (s_eff t u + δ)) / (u * (1 - t - u)) ≤
      (∫ u in a₂..b₂,
        (A_sieve (s_eff t u) - H_kN (k + 2) N₀_ref (s_eff t u)) / (u * (1 - t - u))) +
        C_sh * (A_sieve 10 - H_kN (k + 2) N₀_ref 10 + 1) * δ) :
    ∃ N₁ : ℕ, 4 ≤ N₁ ∧ ∀ N : ℕ, N₁ ≤ N → Even N → ∀ spec : FactorSpec k N,
      ∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d *
        (∑ p₁ ∈ siftBand N d ((dBar N d) ^ a₁) ((dBar N d) ^ b₁),
          ∑ p₂ ∈ siftBand N d ((dBar N d) ^ a₂) ((dBar N d) ^ b₂),
            siftCount N (d * p₁ * p₂) (z_fn N d p₁)) ≤
      ((∫ t in a₁..b₁, (1 / t) *
          ∫ u in a₂..b₂, (1 - H_kN (k + 2) N₀_ref (s_eff t u)) / (u * (1 - t - u))) + ε) *
        Theta N spec.Vs := by
  let f : ℝ → ℝ := fun s => A_sieve s - H_kN (k + 2) N₀_ref s
  have hf_mono : MonotoneOn f (Set.Icc 1 10) := A_sub_H_kN_monotoneOn (k + 2) N₀_ref
  have hf_nn : ∀ s ∈ Set.Icc (1 : ℝ) 10, 0 ≤ f s := fun _ hs =>
    A_sub_H_kN_nonneg (k + 2) N₀_ref hs.1 hs.2
  set M : ℝ := f 10 + 1
  have hM : 0 < M := by have := hf_nn 10 ⟨by norm_num, le_rfl⟩; linarith
  have hf_bd : ∀ s ∈ Set.Icc (1 : ℝ) 10, 0 ≤ f s ∧ f s ≤ M := fun s hs =>
    ⟨hf_nn s hs, by have := hf_mono hs ⟨by norm_num, le_rfl⟩ hs.2; linarith⟩
  set δ : ℝ := min (1 / 10) (ε / (16 * C_sh * M))
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ10 : δ ≤ 1 / 10 := min_le_left _ _
  have hδ1 : δ ≤ 1 / 4 := hδ10.trans (by norm_num)
  have hδ_sh : 2 * (C_sh * M * δ) ≤ ε / 8 := by
    have h1 : δ ≤ ε / (16 * C_sh * M) := min_le_right _ _
    have h2 : 2 * (C_sh * M * δ) ≤ 2 * (C_sh * M * (ε / (16 * C_sh * M))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by positivity)) (by norm_num)
    have h3 : 2 * (C_sh * M * (ε / (16 * C_sh * M))) = ε / 8 := by
      field_simp [hC_sh.ne', hM.ne']; ring
    linarith
  set α_w : ℝ := δ₀ ^ (1 + k)
  have hαw_pos : 0 < α_w := pow_pos δ₀_pos _
  set α_p : ℝ := α_w / 10
  have hαp_pos : 0 < α_p := by dsimp [α_p]; positivity
  obtain ⟨N_Th, hNTh4, hTh_pos⟩ := Theta_pos_of_lower (k + 2)
  obtain ⟨N_gr, hNgr4, hgr_all⟩ := exists_gridReady2 k ha₁ hab₁ ha₂ hab₂ hb12 hδ0 hδ1
  obtain ⟨N_rec, hNrec4, hrec_all⟩ := primeBinY_recip_le_three hαw_pos
  obtain ⟨N_ts, hNts4, hts_all⟩ := thin_strip_prime_recip_le hαp_pos (k + 1) (by positivity : 0 < ε / 48)
  obtain ⟨N_low, hNlow4, hlow_all⟩ := thin_strip_prime_recip_le hαp_pos k (by positivity : 0 < ε / (1920 * M))
  obtain ⟨N_2d, hN2d4, h2d_all⟩ := twoPrime_sum_rect_upper hαw_pos ha₁ hab₁ ha₂ hab₂ hb12 hM
    (by positivity : 0 < ε / 4)
  set N_dvd : ℕ := max 4 (Nat.ceil ((1920 * M * ((k : ℝ) + 1) / ε) ^ (α_p⁻¹)))
  set N₁ : ℕ := max (max (max N_Th N₀_ref) (max N_gr N_rec))
    (max (max N_ts N_low) (max N_2d N_dvd))
  have hN₁4 : 4 ≤ N₁ := le_trans hNTh4 (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
  refine ⟨N₁, hN₁4, fun N hN hEven spec => ?_⟩
  have hN4 : 4 ≤ N := hN₁4.trans hN
  have hN2 : 2 ≤ N := by omega
  have hN_Th : N_Th ≤ N := (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hN))
  have hN_ref : N₀_ref ≤ N := (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hN))
  have hN_gr : N_gr ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hN))
  have hN_rec : N_rec ≤ N := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hN))
  have hN_ts : N_ts ≤ N := (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hN))
  have hN_low : N_low ≤ N := (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hN))
  have hN_2d : N_2d ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
  have hN_dvd : N_dvd ≤ N := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
  have hgr := hgr_all N hN_gr spec
  set Vbar := Qlevel N / spec.Vs.prod
  set α := gridAlphaA N Vbar a₁
  set β := gridAlphaA N Vbar a₂
  set r₁ := gridTopIdxA N Vbar a₁ b₁
  set r₂ := gridTopIdxA N Vbar a₂ b₂
  have hr₁_ge : k + 2 ≤ r₁ := hgr.hr₁_ge
  have hr₂_ge : k + 2 ≤ r₂ := hgr.hr₂_ge
  have hrec1 : ∑ p ∈ primeBand N (α 0) (α r₁), (1 : ℝ) / (p : ℝ) ≤ 3 :=
    (Finset.sum_le_sum_of_subset_of_nonneg
      (primeBand_subset_primeBinY (by dsimp only [α]; rw [gridAlphaA_zero]) hgr.hαr_le_V)
      fun _ _ _ => by positivity).trans (hrec_all N hN_rec Vbar a₁ b₁ hgr.hV_ge_N ha₁ hab₁.le (by linarith))
  have hrec2 : ∑ p ∈ primeBand N (β 0) (β r₂), (1 : ℝ) / (p : ℝ) ≤ 3 :=
    (Finset.sum_le_sum_of_subset_of_nonneg
      (primeBand_subset_primeBinY (by dsimp only [β]; rw [gridAlphaA_zero]) hgr.hβr_le_V)
      fun _ _ _ => by positivity).trans (hrec_all N hN_rec Vbar a₂ b₂ hgr.hV_ge_N ha₂ hab₂.le (by linarith))
  have hαr_ge_N : (N : ℝ) ^ α_p ≤ α r₁ :=
    hgr.hα0_ge_N.trans ((gridAlphaA_strictMono hN2 (by linarith [hgr.hV_gt1])).monotone (Nat.zero_le r₁))
  have hβr_ge_N : (N : ℝ) ^ α_p ≤ β r₂ :=
    hgr.hβ0_ge_N.trans ((gridAlphaA_strictMono hN2 (by linarith [hgr.hV_gt1])).monotone (Nat.zero_le r₂))
  have hts1 := hts_all N hN_ts (α r₁) hαr_ge_N hgr.hαr_mul_le_N
  have hts2 := hts_all N hN_ts (β r₂) hβr_ge_N hgr.hβr_mul_le_N
  have hlow1 := hlow_all N hN_low (α 0) hgr.hα0_ge_N hgr.hα0_mul_le_N
  have hlow2 := hlow_all N hN_low (β 0) hgr.hβ0_ge_N hgr.hβ0_mul_le_N
  have hstep_split := rect_engine_split hN4 ha₁ hab₁ ha₂ hab₂ hb12 hε spec hgr z_fn
    (hrec_all N hN_rec) hts1 hts2
  have hstep_sieve := rect_engine_sieve (N₀_ref := N₀_ref) hN2 hN_ref hEven ha₁ hab₁ ha₂ hab₂ hb12
    spec (hTh_pos N hN_Th) z_fn (s_hi N Vbar)
    (hs_hi_bounds N hN4 spec δ hδ0 hδ10 hgr)
    (fun d p₁ p₂ hd hw j hj m hm hp₁ hp₂ =>
      hz_le N d p₁ p₂ hN4 spec δ hδ0 hδ10 hgr hd hw j hj m hm hp₁ hp₂)
  let g_δ : ℝ → ℝ → ℝ := fun t u => f (s_eff t u + δ)
  have hg_bd : ∀ t ∈ Set.Icc a₁ b₁, ∀ u ∈ Set.Icc a₂ b₂, 0 ≤ g_δ t u ∧ g_δ t u ≤ M :=
    fun t ht u hu => hf_bd _ ⟨by linarith [(hs_eff_range t ht u hu).1], by linarith [(hs_eff_range t ht u hu).2]⟩
  have hg_t : ∀ u ∈ Set.Icc a₂ b₂, AntitoneOn (fun t => g_δ t u) (Set.Icc a₁ b₁) :=
    fun u hu t₁ ht₁ t₂ ht₂ h12 => hf_mono
      ⟨by linarith [(hs_eff_range t₂ ht₂ u hu).1], by linarith [(hs_eff_range t₂ ht₂ u hu).2]⟩
      ⟨by linarith [(hs_eff_range t₁ ht₁ u hu).1], by linarith [(hs_eff_range t₁ ht₁ u hu).2]⟩
      (by linarith [hs_eff_anti_t u hu ht₁ ht₂ h12])
  have hg_u : ∀ t ∈ Set.Icc a₁ b₁, AntitoneOn (fun u => g_δ t u) (Set.Icc a₂ b₂) :=
    fun t ht u₁ hu₁ u₂ hu₂ h12 => hf_mono
      ⟨by linarith [(hs_eff_range t ht u₂ hu₂).1], by linarith [(hs_eff_range t ht u₂ hu₂).2]⟩
      ⟨by linarith [(hs_eff_range t ht u₁ hu₁).1], by linarith [(hs_eff_range t ht u₁ hu₁).2]⟩
      (by linarith [hs_eff_anti_u t ht hu₁ hu₂ h12])
  have hB_low_le : (ε / (1920 * M)) / (Real.log (N : ℝ)) ^ 2 ≤ ε / (1920 * M) :=
    div_le_self (by positivity) (by nlinarith [hgr.hlogN_ge4])
  have hk_Nα_le : (k : ℝ) / (N : ℝ) ^ α_p ≤ ε / (1920 * M) := by
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have h1 : (1920 * M * ((k : ℝ) + 1) / ε) ^ (α_p⁻¹) ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hN_dvd)
    have h2 : 1920 * M * ((k : ℝ) + 1) / ε ≤ (N : ℝ) ^ α_p := by
      calc 1920 * M * ((k : ℝ) + 1) / ε
          = ((1920 * M * ((k : ℝ) + 1) / ε) ^ (α_p⁻¹)) ^ α_p := by
            rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hαp_pos.ne', Real.rpow_one]
        _ ≤ (N : ℝ) ^ α_p := Real.rpow_le_rpow (by positivity) h1 hαp_pos.le
    rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hNpos α_p) (by positivity)]
    have h3 := (div_le_iff₀ hε).mp h2
    nlinarith only [h3, hM]
  have hbad_coeff : 120 * M * ((k : ℝ) / (N : ℝ) ^ α_p + (ε / (1920 * M)) / (Real.log (N : ℝ)) ^ 2) ≤
      ε / 8 := by
    have h1 : (k : ℝ) / (N : ℝ) ^ α_p + (ε / (1920 * M)) / (Real.log (N : ℝ)) ^ 2 ≤
        2 * (ε / (1920 * M)) := by linarith
    calc _ ≤ 120 * M * (2 * (ε / (1920 * M))) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = ε / 8 := by field_simp [hM.ne']; ring
  have hint_sh :
      ∫ t in a₁..b₁, (1 / t) * ∫ u in a₂..b₂, g_δ t u / (u * (1 - t - u)) ≤
      (∫ t in a₁..b₁, (1 / t) *
        ∫ u in a₂..b₂, (1 - H_kN (k + 2) N₀_ref (s_eff t u)) / (u * (1 - t - u))) + ε / 8 := by
    have hsh1 := outer_shift_le ha₁ hab₁ (by linarith) (by positivity)
      (hcont δ hδ0.le hδ10) (by simpa using hcont 0 le_rfl (by norm_num))
      (fun t ht => hshift δ hδ0 hδ10 t ht)
    have heq_int : (∫ t in a₁..b₁, (1 / t) * ∫ u in a₂..b₂,
          (A_sieve (s_eff t u) - H_kN (k + 2) N₀_ref (s_eff t u)) / (u * (1 - t - u))) =
        ∫ t in a₁..b₁, (1 / t) * ∫ u in a₂..b₂,
          (1 - H_kN (k + 2) N₀_ref (s_eff t u)) / (u * (1 - t - u)) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le hab₁.le] at ht
      congr 1
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le hab₂.le] at hu
      rw [A_sub_H_eq_one_sub_H (k + 2) N₀_ref (hs_eff_range t ht u hu).1 (hs_eff_range t ht u hu).2]
    rw [heq_int] at hsh1
    linarith
  have hstep_eval :
      ∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d *
        ∑ jm ∈ Finset.Icc 1 r₁ ×ˢ Finset.Icc 1 r₂,
          ∑ p₁ ∈ primeBand N (α jm.1 / Δgrid N) (α jm.1),
            ∑ p₂ ∈ primeBand N (β jm.2 / Δgrid N) (β jm.2),
              f (s_hi N Vbar jm.1 jm.2) * ThetaTerm N (d * p₁ * p₂) ≤
      ((∫ t in a₁..b₁, (1 / t) *
          ∫ u in a₂..b₂, (1 - H_kN (k + 2) N₀_ref (s_eff t u)) / (u * (1 - t - u))) +
        5 * ε / 8) * Theta N spec.Vs := by
    rw [Theta_eq_sum_ThetaTerm, Finset.mul_sum]
    refine Finset.sum_le_sum fun d hd => ?_
    by_cases hw : sigmaWeight N spec.Vs d = 0
    · simp [hw]
    · rw [mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ (sigmaWeight_nonneg N spec.Vs d)
      have hdb := spec.dBar_bounds hN2 hw
      have hdBar_gt1 : 1 < dBar N d := lt_of_lt_of_le hgr.hV_gt1 hdb.1
      have hJ_lt : ∀ jm ∈ Finset.Icc 1 r₁ ×ˢ Finset.Icc 1 r₂,
          ∀ p₁ ∈ primeBand N (α jm.1 / Δgrid N) (α jm.1),
          ∀ p₂ ∈ primeBand N (β jm.2 / Δgrid N) (β jm.2), p₁ < p₂ := fun jm hjm p₁ hp₁ p₂ hp₂ => by
        rcases Finset.mem_product.mp hjm with ⟨hj, hm⟩
        rcases Finset.mem_Icc.mp hj with ⟨_, hjr⟩
        rcases Finset.mem_Icc.mp hm with ⟨hm1, _⟩
        have hp₁_hi : (p₁ : ℝ) < Vbar ^ b₁ :=
          lt_of_lt_of_le (Finset.mem_filter.mp hp₁).2.2.2.2.2
            (((gridAlphaA_strictMono hN2 (by linarith [hgr.hV_gt1])).monotone hjr).trans hgr.hαr_le_V)
        have hp₂_lo : Vbar ^ a₂ ≤ (p₂ : ℝ) := by
          have h1 := (Finset.mem_filter.mp hp₂).2.2.2.2.1
          have h2 : β (jm.2 - 1) ≤ (p₂ : ℝ) := by
            dsimp only [β] at h1 ⊢
            rwa [show jm.2 = (jm.2 - 1) + 1 by omega, gridAlphaA_div_Δ N hN2] at h1
          have h3 : Vbar ^ a₂ ≤ β (jm.2 - 1) := by
            dsimp only [β]; rw [← gridAlphaA_zero N Vbar a₂]
            exact (gridAlphaA_strictMono hN2 (by linarith [hgr.hV_gt1])).monotone (Nat.zero_le (jm.2 - 1))
          exact h3.trans h2
        have hVb : Vbar ^ b₁ ≤ Vbar ^ a₂ := Real.rpow_le_rpow_of_exponent_le hgr.hV_gt1.le hb1a2
        exact_mod_cast lt_of_lt_of_le hp₁_hi (hVb.trans hp₂_lo)
      have hgrid := twoPrime_Theta_grid_le hN2 ha₁ hab₁ ha₂ hab₂ hb12 hM spec hgr hd hw
        (Finset.Icc 1 r₁ ×ˢ Finset.Icc 1 r₂) subset_rfl hJ_lt
        (fun j m => f (s_hi N Vbar j m))
        (fun jm hjm => hf_bd _ (hs_hi_bounds N hN4 spec δ hδ0 hδ10 hgr jm.1
          (Finset.mem_product.mp hjm).1 jm.2 (Finset.mem_product.mp hjm).2))
        g_δ
        (fun p₁ hp₁ p₂ hp₂ _ => by
          have ht := log_div_log_mem_Ico_of_mem_primeBinY hdBar_gt1 (siftBand_subset_primeBinY hp₁)
          have hu := log_div_log_mem_Ico_of_mem_primeBinY hdBar_gt1 (siftBand_subset_primeBinY hp₂)
          exact (hg_bd _ ⟨ht.1, ht.2.le⟩ _ ⟨hu.1, hu.2.le⟩).1)
        (fun jm hjm p₁ hp₁ p₂ hp₂ _ _ hlo1 hlo2 => by
          rcases Finset.mem_product.mp hjm with ⟨hj, hm⟩
          have hs_bd := hs_hi_bounds N hN4 spec δ hδ0 hδ10 hgr jm.1 hj jm.2 hm
          have hgap := hs_hi_gap N d p₁ p₂ hN4 spec δ hδ0 hδ10 hgr hw jm.1 hj jm.2 hm hp₁ hp₂
          have h1 := dBar_gridA_bands hN2 ha₁ hab₁ (by linarith) spec hgr.hV_gt1 hr₁_ge hw
          have h2 := dBar_gridA_bands hN2 ha₂ hab₂ (by linarith) spec hgr.hV_gt1 hr₂_ge hw
          have hp₁_hi : (p₁ : ℝ) < (dBar N d) ^ b₁ :=
            lt_of_lt_of_le (Finset.mem_filter.mp hp₁).2.2.2.2.2
              (((gridAlphaA_strictMono hN2 (by linarith [hgr.hV_gt1])).monotone (Finset.mem_Icc.mp hj).2).trans h1.2.2.2.1)
          have hp₂_hi : (p₂ : ℝ) < (dBar N d) ^ b₂ :=
            lt_of_lt_of_le (Finset.mem_filter.mp hp₂).2.2.2.2.2
              (((gridAlphaA_strictMono hN2 (by linarith [hgr.hV_gt1])).monotone (Finset.mem_Icc.mp hm).2).trans h2.2.2.2.1)
          have hp₁B : p₁ ∈ primeBinY (dBar N d) a₁ b₁ :=
            mem_primeBinY_iff.mpr ⟨(Finset.mem_filter.mp hp₁).2.1, hlo1, hp₁_hi⟩
          have hp₂B : p₂ ∈ primeBinY (dBar N d) a₂ b₂ :=
            mem_primeBinY_iff.mpr ⟨(Finset.mem_filter.mp hp₂).2.1, hlo2, hp₂_hi⟩
          have ht := log_div_log_mem_Ico_of_mem_primeBinY hdBar_gt1 hp₁B
          have hu := log_div_log_mem_Ico_of_mem_primeBinY hdBar_gt1 hp₂B
          have hsr := hs_eff_range _ ⟨ht.1, ht.2.le⟩ _ ⟨hu.1, hu.2.le⟩
          exact hf_mono hs_bd ⟨by linarith [hsr.1], by linarith [hsr.2]⟩ hgap)
        hrec1 hrec2 hlow1 hlow2
      have hfilt_eq : ∀ p₁ ∈ siftBand N d ((dBar N d) ^ a₁) ((dBar N d) ^ b₁),
          (siftBand N d ((dBar N d) ^ a₂) ((dBar N d) ^ b₂)).filter (p₁ < ·) =
            siftBand N d ((dBar N d) ^ a₂) ((dBar N d) ^ b₂) := fun p₁ hp₁ => by
        refine Finset.filter_true_of_mem fun p₂ hp₂ => ?_
        have h1 : (p₁ : ℝ) < (dBar N d) ^ b₁ := (mem_siftBand.mp hp₁).2.2.2.2
        have h2 : (dBar N d) ^ a₂ ≤ (p₂ : ℝ) := (mem_siftBand.mp hp₂).2.2.2.1
        have h3 : (dBar N d) ^ b₁ ≤ (dBar N d) ^ a₂ :=
          Real.rpow_le_rpow_of_exponent_le hdBar_gt1.le hb1a2
        exact_mod_cast lt_of_lt_of_le h1 (h3.trans h2)
      have h2d := h2d_all N d (dBar N d) g_δ hN_2d (Finset.mem_Icc.mp hd).1 (Finset.mem_Icc.mp hd).2
        (hgr.hV_ge_N.trans hdb.1)
        (by unfold dBar; exact (div_le_self (Qlevel_pos (by omega)).le (by exact_mod_cast (Finset.mem_Icc.mp hd).1)).trans (Qlevel_le_self (by omega)))
        hg_bd hg_t hg_u (hcont δ hδ0.le hδ10)
      have hT_nn : 0 ≤ ThetaTerm N d := ThetaTerm_nonneg hN2 spec hw
      have hrew_sum :
          ∑ p₁ ∈ siftBand N d ((dBar N d) ^ a₁) ((dBar N d) ^ b₁),
            ∑ p₂ ∈ (siftBand N d ((dBar N d) ^ a₂) ((dBar N d) ^ b₂)).filter (p₁ < ·),
              g_δ (Real.log (p₁ : ℝ) / Real.log (dBar N d))
                  (Real.log (p₂ : ℝ) / Real.log (dBar N d)) /
                (((p₁ : ℝ) - 2) * ((p₂ : ℝ) - 2) *
                  (1 - Real.log (p₁ : ℝ) / Real.log (dBar N d) -
                    Real.log (p₂ : ℝ) / Real.log (dBar N d))) =
          ∑ p₁ ∈ siftBand N d ((dBar N d) ^ a₁) ((dBar N d) ^ b₁),
            ∑ p₂ ∈ siftBand N d ((dBar N d) ^ a₂) ((dBar N d) ^ b₂),
              g_δ (Real.log (p₁ : ℝ) / Real.log (dBar N d))
                  (Real.log (p₂ : ℝ) / Real.log (dBar N d)) /
                (((p₁ : ℝ) - 2) * ((p₂ : ℝ) - 2) *
                  (1 - Real.log (p₁ : ℝ) / Real.log (dBar N d) -
                    Real.log (p₂ : ℝ) / Real.log (dBar N d))) :=
        Finset.sum_congr rfl fun p₁ hp₁ => by rw [hfilt_eq p₁ hp₁]
      rw [hrew_sum] at hgrid
      have h2d_sh :
          ∑ p₁ ∈ siftBand N d ((dBar N d) ^ a₁) ((dBar N d) ^ b₁),
            ∑ p₂ ∈ siftBand N d ((dBar N d) ^ a₂) ((dBar N d) ^ b₂),
              g_δ (Real.log (p₁ : ℝ) / Real.log (dBar N d))
                  (Real.log (p₂ : ℝ) / Real.log (dBar N d)) /
                (((p₁ : ℝ) - 2) * ((p₂ : ℝ) - 2) *
                  (1 - Real.log (p₁ : ℝ) / Real.log (dBar N d) -
                    Real.log (p₂ : ℝ) / Real.log (dBar N d))) ≤
          (∫ t in a₁..b₁, (1 / t) *
            ∫ u in a₂..b₂, (1 - H_kN (k + 2) N₀_ref (s_eff t u)) / (u * (1 - t - u))) +
          3 * ε / 8 := by linarith [h2d, hint_sh]
      have hmul1 := mul_le_mul_of_nonneg_right h2d_sh hT_nn
      have hmul2 := mul_le_mul_of_nonneg_right hbad_coeff hT_nn
      dsimp only at hgrid
      dsimp only [α_p, α_w] at hmul2
      have hsum_le :
          ((∫ t in a₁..b₁, (1 / t) *
              ∫ u in a₂..b₂, (1 - H_kN (k + 2) N₀_ref (s_eff t u)) / (u * (1 - t - u))) +
            3 * ε / 8) * ThetaTerm N d + (ε / 8) * ThetaTerm N d ≤
          ((∫ t in a₁..b₁, (1 / t) *
              ∫ u in a₂..b₂, (1 - H_kN (k + 2) N₀_ref (s_eff t u)) / (u * (1 - t - u))) +
            5 * ε / 8) * ThetaTerm N d := by nlinarith only [hε, hT_nn]
      linarith [hgrid, hmul1, hmul2, hsum_le]
  have hTh_nn : 0 ≤ Theta N spec.Vs := Theta_nonneg hN2 spec
  have hfin : (ε / 8) * Theta N spec.Vs +
      ((∫ t in a₁..b₁, (1 / t) *
          ∫ u in a₂..b₂, (1 - H_kN (k + 2) N₀_ref (s_eff t u)) / (u * (1 - t - u))) +
        5 * ε / 8) * Theta N spec.Vs ≤
      ((∫ t in a₁..b₁, (1 / t) *
          ∫ u in a₂..b₂, (1 - H_kN (k + 2) N₀_ref (s_eff t u)) / (u * (1 - t - u))) + ε) *
        Theta N spec.Vs := by
    nlinarith only [hε, hTh_nn]
  linarith

end Chen1978
