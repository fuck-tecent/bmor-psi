import Conjectures.Goldbach.MrtTaoTeravainen2018LiouvilleThreePointSignPatterns.GrhRoughModelExpScale

/-!
# GRH Rough Model Core (Pure Mathlib, Parameterized on GRH + Minor-Arc Hypotheses)

Combines major-arc asymptotics (`major_arc_vonMangoldt_err`, `major_arc_lambdaQ_err`),
minor-arc estimates (`HelfgottMinorArcBound`, `minor_arc_lambdaQ_upper_err`), and the
Fundamental Lemma (`lambdaQ_fl_approx`) to prove `grh_lambda_sub_lambdaQ_exp_sum_core`.
Transitively exports `primorial`, `lambdaQ`, `lambdaQW`, `lambdaQ_fl_approx`,
`u3BoxPow8`, `u3GowersPow8`, `lambdaQ_U3_small`, and `lambdaQ_U3_gowers_small`.
-/

namespace MrtTt2018

open Finset Real Complex
open scoped ArithmeticFunction.Moebius

noncomputable section

set_option maxHeartbeats 800000 in
/-- Core GRH exponential-sum bound for `Λ - Λ_Q`, pure Mathlib (no Main dependency). -/
theorem grh_lambda_sub_lambdaQ_exp_sum_core
    (hGRH : GrhProgressionErrorConc) (hMin : HelfgottMinorArcBound) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧
      ∀ (N : ℕ), 16 ≤ N → ∀ (α : ℝ),
        ‖((N : ℝ) : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
            (((ArithmeticFunction.vonMangoldt n - lambdaQ (roughQ N) n : ℝ) : ℂ) *
              Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((α * (n : ℝ)) : ℝ) : ℂ)))‖ ≤
          C * Real.exp (-c * (Real.log (N : ℝ)) ^ (1 / 10 : ℝ)) := by
  obtain ⟨C_grh, hCgrh_pos, hgrh⟩ := hGRH
  obtain ⟨C_min, hCmin_pos, hmin⟩ := hMin
  obtain ⟨c_fl, hcfl_pos, C_fl, hCfl_pos, hfl⟩ := lambdaQ_fl_approx
  obtain ⟨N₁, hN₁16, hscale⟩ := expSum_scale_threshold
  let c : ℝ := min c_fl (1 / 800)
  have hc_pos : 0 < c := lt_min hcfl_pos (by norm_num)
  have hlogN₁_nn : 0 ≤ Real.log (N₁ : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N₁))
  let C_big : ℝ := (C_grh + 2) + C_min + C_fl + 4
  let C_small : ℝ := ((Real.log 4 + 4) + Real.exp 8 * (Real.log (N₁ : ℝ)) ^ 3) *
    Real.exp (c * (Real.log (N₁ : ℝ)) ^ (1 / 10 : ℝ))
  let C : ℝ := max C_big C_small
  have hC_pos : 0 < C := lt_of_lt_of_le (by dsimp only [C_big]; positivity) (le_max_left _ _)
  refine ⟨c, hc_pos, C, hC_pos, fun N hN16 α => ?_⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  set Q := roughQ N; set D := sieveD N; set S := (Finset.Icc 1 Q).filter Nat.Prime
  set k := brunK Q D; set L := Real.log (N : ℝ)
  have hQ2 : 2 ≤ Q := roughQ_ge_two hN16
  have hSQ : ∀ p ∈ S, p.Prime ∧ p ≤ Q := fun _ hp => ⟨(mem_filter.mp hp).2, (mem_Icc.mp (mem_filter.mp hp).1).2⟩
  have hMle : ((primorial Q : ℝ) / (Nat.totient (primorial Q) : ℝ)) ≤ Real.exp 8 * (Real.log (Q : ℝ)) ^ 3 :=
    prod_primes_div_totient_le hQ2 hSQ
  have hphase_eq :
      ∑ n ∈ Finset.Icc 1 N,
        (((ArithmeticFunction.vonMangoldt n - lambdaQ Q n : ℝ) : ℂ) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((α * (n : ℝ)) : ℝ) : ℂ))) =
      (∑ n ∈ Finset.Icc 1 N, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ee (α * (n : ℝ))) -
      (∑ n ∈ Finset.Icc 1 N, ((lambdaQ Q n : ℝ) : ℂ) * ee (α * (n : ℝ))) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun n _ => by unfold ee; push_cast; ring
  rw [hphase_eq, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hNpos]
  by_cases hbig : N₁ ≤ N
  · obtain ⟨hQ₁2, hQ₁Q, hNQ₁_1, hDN, hbk1, hωq, hQ₁_ge, hNQ₁_ge, h8Q₁D,
      htail_brun, hmaj_grh, hmaj_lamQ, hmin_vM, hmin_lamQ⟩ := hscale N hbig
    obtain ⟨_, _, hsand, hfl_avg⟩ := hfl N hN16
    -- Replace `lambdaQ` by its Brun upper approximant `sieveTypeI S (brunWtUpper S k)`
    have hfl_exp :
        (N : ℝ)⁻¹ * ‖(∑ n ∈ Finset.Icc 1 N, ((sieveTypeI S (brunWtUpper S k) n : ℝ) : ℂ) * ee (α * (n : ℝ))) -
          (∑ n ∈ Finset.Icc 1 N, ((lambdaQ Q n : ℝ) : ℂ) * ee (α * (n : ℝ)))‖ ≤
        C_fl * Real.exp (-c * L ^ (1 / 10 : ℝ)) := by
      have h1 : ‖(∑ n ∈ Finset.Icc 1 N, ((sieveTypeI S (brunWtUpper S k) n : ℝ) : ℂ) * ee (α * (n : ℝ))) -
          (∑ n ∈ Finset.Icc 1 N, ((lambdaQ Q n : ℝ) : ℂ) * ee (α * (n : ℝ)))‖ ≤
          ∑ n ∈ Finset.Icc 1 N, (sieveTypeI S (brunWtUpper S k) n - sieveTypeI S (brunWtLower S k) n) := by
        rw [← Finset.sum_sub_distrib]
        calc _ ≤ ∑ n ∈ Finset.Icc 1 N, ‖((sieveTypeI S (brunWtUpper S k) n : ℝ) : ℂ) * ee (α * (n : ℝ)) -
                ((lambdaQ Q n : ℝ) : ℂ) * ee (α * (n : ℝ))‖ := norm_sum_le _ _
          _ ≤ ∑ n ∈ Finset.Icc 1 N, (sieveTypeI S (brunWtUpper S k) n - sieveTypeI S (brunWtLower S k) n) := by
              refine Finset.sum_le_sum fun n _ => ?_
              rw [← sub_mul, ← Complex.ofReal_sub, norm_mul, norm_ee, mul_one, Complex.norm_real,
                Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hsand n).2)]
              linarith only [(hsand n).1]
      have hc_le : c ≤ c_fl := min_le_left _ _
      have hexp_le : Real.exp (-c_fl * L ^ (1 / 10 : ℝ)) ≤ Real.exp (-c * L ^ (1 / 10 : ℝ)) := by
        refine Real.exp_le_exp.mpr ?_
        have hLp : 0 ≤ L ^ (1 / 10 : ℝ) := Real.rpow_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))) _
        nlinarith only [hc_le, hLp]
      calc _ ≤ (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
              (sieveTypeI S (brunWtUpper S k) n - sieveTypeI S (brunWtLower S k) n) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ C_fl * Real.exp (-c_fl * L ^ (1 / 10 : ℝ)) := hfl_avg
        _ ≤ C_fl * Real.exp (-c * L ^ (1 / 10 : ℝ)) := mul_le_mul_of_nonneg_left hexp_le hCfl_pos.le
    have hexp_800 : Real.exp (-(1 / 800 : ℝ) * L ^ (1 / 10 : ℝ)) ≤ Real.exp (-c * L ^ (1 / 10 : ℝ)) := by
      refine Real.exp_le_exp.mpr ?_
      have hc_le : c ≤ 1 / 800 := min_le_right _ _
      have hLp : 0 ≤ L ^ (1 / 10 : ℝ) := Real.rpow_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))) _
      nlinarith only [hc_le, hLp]
    -- Dirichlet approximation at level `R := N / Q₁`
    set Q₁ := arcQ1 N
    set R := N / Q₁
    obtain ⟨a, q, hq1, hqR, hcop, hαR⟩ := grh_dirichlet_approx α hNQ₁_1
    have hαq2 : |α - (a : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2 := by
      refine hαR.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_)
      have hqR_R : (q : ℝ) ≤ (R : ℝ) := by exact_mod_cast hqR
      rw [sq]; exact mul_le_mul_of_nonneg_left hqR_R (Nat.cast_nonneg q)
    have htri_fl :
        (N : ℝ)⁻¹ * ‖(∑ n ∈ Finset.Icc 1 N, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ee (α * (n : ℝ))) -
          (∑ n ∈ Finset.Icc 1 N, ((lambdaQ Q n : ℝ) : ℂ) * ee (α * (n : ℝ)))‖ ≤
        (N : ℝ)⁻¹ * ‖(∑ n ∈ Finset.Icc 1 N, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ee (α * (n : ℝ))) -
          (∑ n ∈ Finset.Icc 1 N, ((sieveTypeI S (brunWtUpper S k) n : ℝ) : ℂ) * ee (α * (n : ℝ)))‖ +
        (N : ℝ)⁻¹ * ‖(∑ n ∈ Finset.Icc 1 N, ((sieveTypeI S (brunWtUpper S k) n : ℝ) : ℂ) * ee (α * (n : ℝ))) -
          (∑ n ∈ Finset.Icc 1 N, ((lambdaQ Q n : ℝ) : ℂ) * ee (α * (n : ℝ)))‖ := by
      have h := norm_sub_le_norm_sub_add_norm_sub
        (∑ n ∈ Finset.Icc 1 N, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ee (α * (n : ℝ)))
        (∑ n ∈ Finset.Icc 1 N, ((sieveTypeI S (brunWtUpper S k) n : ℝ) : ℂ) * ee (α * (n : ℝ)))
        (∑ n ∈ Finset.Icc 1 N, ((lambdaQ Q n : ℝ) : ℂ) * ee (α * (n : ℝ)))
      rw [← mul_add]; exact mul_le_mul_of_nonneg_left h (by positivity)
    by_cases hmaj : q ≤ Q₁
    · -- Major arc: `q ≤ Q₁`, common main term `(μ q / φ q) ∑ e(β n)` cancels identically!
      set β := α - (a : ℝ) / (q : ℝ)
      have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
      have hQ₁pos : (0 : ℝ) < (Q₁ : ℝ) := by exact_mod_cast (by omega : 0 < Q₁)
      have hβ_le : |β| ≤ 2 * (Q₁ : ℝ) / ((q : ℝ) * (N : ℝ)) := by
        have hRge : (1 / 2 : ℝ) * ((N : ℝ) / (Q₁ : ℝ)) ≤ (R : ℝ) := hNQ₁_ge
        calc |β| ≤ 1 / ((q : ℝ) * (R : ℝ)) := hαR
          _ ≤ 1 / ((q : ℝ) * ((1 / 2 : ℝ) * ((N : ℝ) / (Q₁ : ℝ)))) :=
              div_le_div_of_nonneg_left (by norm_num) (by positivity)
                (mul_le_mul_of_nonneg_left hRge hqpos.le)
          _ = 2 * (Q₁ : ℝ) / ((q : ℝ) * (N : ℝ)) := by field_simp [hqpos.ne', hNpos.ne', hQ₁pos.ne']
      have hNβ : (N : ℝ) * |β| ≤ 2 * (Q₁ : ℝ) := by
        have hq1R : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
        calc (N : ℝ) * |β| ≤ (N : ℝ) * (2 * (Q₁ : ℝ) / ((q : ℝ) * (N : ℝ))) :=
              mul_le_mul_of_nonneg_left hβ_le hNpos.le
          _ = 2 * (Q₁ : ℝ) / (q : ℝ) := by field_simp [hNpos.ne', hqpos.ne']
          _ ≤ 2 * (Q₁ : ℝ) := div_le_self (by positivity) hq1R
      have hβ_small : 2 * (q : ℝ) * (D : ℝ) * |β| ≤ 1 / 2 := by
        have h1 : 2 * (q : ℝ) * (D : ℝ) * |β| ≤ 4 * (Q₁ : ℝ) * (D : ℝ) / (N : ℝ) := by
          calc _ ≤ 2 * (q : ℝ) * (D : ℝ) * (2 * (Q₁ : ℝ) / ((q : ℝ) * (N : ℝ))) := by gcongr
            _ = 4 * (Q₁ : ℝ) * (D : ℝ) / (N : ℝ) := by field_simp [hqpos.ne', hNpos.ne']; ring
        refine h1.trans ((div_le_iff₀ hNpos).mpr (by linarith only [h8Q₁D]))
      have hvM := major_arc_vonMangoldt_err hCgrh_pos hgrh hN16 hq1 hcop α
      have hlam := major_arc_lambdaQ_err hN16 hq1 (hmaj.trans hQ₁Q) hcop (hωq q hq1 hmaj) hβ_small
      dsimp only at hvM hlam
      have hqR_le : (q : ℝ) ≤ (Q₁ : ℝ) := by exact_mod_cast hmaj
      have hcancel :
          ‖(∑ n ∈ Finset.Icc 1 N, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ee (α * (n : ℝ))) -
            (∑ n ∈ Finset.Icc 1 N, ((sieveTypeI S (brunWtUpper S k) n : ℝ) : ℂ) * ee (α * (n : ℝ)))‖ ≤
          ‖(∑ n ∈ Finset.Icc 1 N, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ee (α * (n : ℝ))) -
            (((μ q : ℤ) : ℂ) / ((Nat.totient q : ℝ) : ℂ)) * (∑ n ∈ Finset.Icc 1 N, ee (β * (n : ℝ)))‖ +
          ‖(∑ n ∈ Finset.Icc 1 N, ((sieveTypeI S (brunWtUpper S k) n : ℝ) : ℂ) * ee (α * (n : ℝ))) -
            (((μ q : ℤ) : ℂ) / ((Nat.totient q : ℝ) : ℂ)) * (∑ n ∈ Finset.Icc 1 N, ee (β * (n : ℝ)))‖ := by
        have h := norm_sub_le_norm_sub_add_norm_sub
          (∑ n ∈ Finset.Icc 1 N, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ee (α * (n : ℝ)))
          ((((μ q : ℤ) : ℂ) / ((Nat.totient q : ℝ) : ℂ)) * (∑ n ∈ Finset.Icc 1 N, ee (β * (n : ℝ))))
          (∑ n ∈ Finset.Icc 1 N, ((sieveTypeI S (brunWtUpper S k) n : ℝ) : ℂ) * ee (α * (n : ℝ)))
        rwa [norm_sub_rev ((((μ q : ℤ) : ℂ) / ((Nat.totient q : ℝ) : ℂ)) * _)] at h
      have hvM_norm :
          (N : ℝ)⁻¹ * ((q : ℝ) * L + (q : ℝ) * (1 + 2 * Real.pi * (N : ℝ) * |β|) * (C_grh + 2) *
            Real.sqrt (N : ℝ) * (Real.log (2 * (q : ℝ) * (N : ℝ))) ^ 2) ≤
          (C_grh + 2) * Real.exp (-(1 / 800 : ℝ) * L ^ (1 / 10 : ℝ)) := by
        have hlogq : Real.log (2 * (q : ℝ) * (N : ℝ)) ≤ Real.log (2 * (Q₁ : ℝ) * (N : ℝ)) :=
          Real.log_le_log (by positivity) (by gcongr)
        have hlogq_nn : 0 ≤ Real.log (2 * (q : ℝ) * (N : ℝ)) := by
          refine Real.log_nonneg ?_
          have h1' : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
          have h2' : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
          nlinarith only [h1', h2']
        have hlogsq : (Real.log (2 * (q : ℝ) * (N : ℝ))) ^ 2 ≤ (Real.log (2 * (Q₁ : ℝ) * (N : ℝ))) ^ 2 :=
          pow_le_pow_left₀ hlogq_nn hlogq 2
        have h1 : (q : ℝ) * L + (q : ℝ) * (1 + 2 * Real.pi * (N : ℝ) * |β|) * (C_grh + 2) *
            Real.sqrt (N : ℝ) * (Real.log (2 * (q : ℝ) * (N : ℝ))) ^ 2 ≤
            (C_grh + 2) * ((Q₁ : ℝ) * L + (Q₁ : ℝ) * (1 + 8 * Real.pi * (Q₁ : ℝ)) *
              Real.sqrt (N : ℝ) * (Real.log (2 * (Q₁ : ℝ) * (N : ℝ))) ^ 2) := by
          have ha : (q : ℝ) * L ≤ (C_grh + 2) * ((Q₁ : ℝ) * L) := by
            have hqL : (q : ℝ) * L ≤ (Q₁ : ℝ) * L :=
              mul_le_mul_of_nonneg_right hqR_le (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N)))
            have hC1 : (1 : ℝ) ≤ C_grh + 2 := by linarith only [hCgrh_pos]
            have hQLnn : 0 ≤ (Q₁ : ℝ) * L := mul_nonneg (Nat.cast_nonneg _)
              (Real.log_nonneg (show (1 : ℝ) ≤ (N : ℝ) by exact_mod_cast (by omega : 1 ≤ N)))
            nlinarith only [hqL, hC1, hQLnn]
          have hb : (q : ℝ) * (1 + 2 * Real.pi * (N : ℝ) * |β|) ≤ (Q₁ : ℝ) * (1 + 8 * Real.pi * (Q₁ : ℝ)) := by
            have hpi : 2 * Real.pi * (N : ℝ) * |β| ≤ 8 * Real.pi * (Q₁ : ℝ) := by
              have hmul : 2 * Real.pi * ((N : ℝ) * |β|) ≤ 2 * Real.pi * (2 * (Q₁ : ℝ)) :=
                mul_le_mul_of_nonneg_left hNβ (by positivity)
              nlinarith only [hmul, Real.pi_pos, hQ₁pos]
            exact mul_le_mul hqR_le (by linarith only [hpi]) (by positivity) (Nat.cast_nonneg _)
          have hc : (q : ℝ) * (1 + 2 * Real.pi * (N : ℝ) * |β|) * Real.sqrt (N : ℝ) *
              (Real.log (2 * (q : ℝ) * (N : ℝ))) ^ 2 ≤
              (Q₁ : ℝ) * (1 + 8 * Real.pi * (Q₁ : ℝ)) * Real.sqrt (N : ℝ) *
              (Real.log (2 * (Q₁ : ℝ) * (N : ℝ))) ^ 2 := by gcongr
          nlinarith only [ha, hc, hCgrh_pos]
        calc _ ≤ (N : ℝ)⁻¹ * ((C_grh + 2) * ((Q₁ : ℝ) * L + (Q₁ : ℝ) * (1 + 8 * Real.pi * (Q₁ : ℝ)) *
                Real.sqrt (N : ℝ) * (Real.log (2 * (Q₁ : ℝ) * (N : ℝ))) ^ 2)) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = (C_grh + 2) * (((Q₁ : ℝ) * L + (Q₁ : ℝ) * (1 + 8 * Real.pi * (Q₁ : ℝ)) *
                Real.sqrt (N : ℝ) * (Real.log (2 * (Q₁ : ℝ) * (N : ℝ))) ^ 2) / (N : ℝ)) := by ring
          _ ≤ (C_grh + 2) * Real.exp (-(1 / 800 : ℝ) * L ^ (1 / 10 : ℝ)) :=
              mul_le_mul_of_nonneg_left hmaj_grh (by positivity)
      have hlam_norm :
          (N : ℝ)⁻¹ * (((primorial Q : ℝ) / (Nat.totient (primorial Q) : ℝ)) *
            ((D : ℝ) * ((q : ℝ) + 2 * Real.pi * (N : ℝ) * |β| + 1) +
              (N : ℝ) * Real.exp (Real.exp 1 * (6 + 3 * Real.log (Real.log (Q : ℝ))) - (k : ℝ)))) ≤
          2 * Real.exp (-(1 / 800 : ℝ) * L ^ (1 / 10 : ℝ)) := by
        have hpi : 2 * Real.pi * (N : ℝ) * |β| ≤ 8 * Real.pi * (Q₁ : ℝ) := by
          have hmul := mul_le_mul_of_nonneg_left hNβ (show 0 ≤ 2 * Real.pi by positivity)
          nlinarith only [hmul, Real.pi_pos, hQ₁pos]
        have hsplit : (N : ℝ)⁻¹ * (((primorial Q : ℝ) / (Nat.totient (primorial Q) : ℝ)) *
            ((D : ℝ) * ((q : ℝ) + 2 * Real.pi * (N : ℝ) * |β| + 1) +
              (N : ℝ) * Real.exp (Real.exp 1 * (6 + 3 * Real.log (Real.log (Q : ℝ))) - (k : ℝ)))) =
            ((primorial Q : ℝ) / (Nat.totient (primorial Q) : ℝ)) *
              ((D : ℝ) * ((q : ℝ) + 2 * Real.pi * (N : ℝ) * |β| + 1) / (N : ℝ)) +
            ((primorial Q : ℝ) / (Nat.totient (primorial Q) : ℝ)) *
              Real.exp (Real.exp 1 * (6 + 3 * Real.log (Real.log (Q : ℝ))) - (k : ℝ)) := by
          field_simp [hNpos.ne']
        rw [hsplit]
        have ht1 : ((primorial Q : ℝ) / (Nat.totient (primorial Q) : ℝ)) *
            ((D : ℝ) * ((q : ℝ) + 2 * Real.pi * (N : ℝ) * |β| + 1) / (N : ℝ)) ≤
            Real.exp (-(1 / 800 : ℝ) * L ^ (1 / 10 : ℝ)) := by
          refine (mul_le_mul hMle (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (by linarith only [hqR_le, hpi]) (Nat.cast_nonneg D)) hNpos.le)
            (by positivity) (by positivity)).trans hmaj_lamQ
        have ht2 : ((primorial Q : ℝ) / (Nat.totient (primorial Q) : ℝ)) *
            Real.exp (Real.exp 1 * (6 + 3 * Real.log (Real.log (Q : ℝ))) - (k : ℝ)) ≤
            Real.exp (-(1 / 800 : ℝ) * L ^ (1 / 10 : ℝ)) :=
          (mul_le_mul_of_nonneg_right hMle (Real.exp_pos _).le).trans htail_brun
        linarith only [ht1, ht2]
      have hCbig : (C_grh + 2) + 2 + C_fl ≤ C :=
        (show (C_grh + 2) + 2 + C_fl ≤ C_big by dsimp only [C_big]; linarith only [hCmin_pos]).trans (le_max_left _ _)
      have htot : (N : ℝ)⁻¹ * ‖(∑ n ∈ Finset.Icc 1 N, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ee (α * (n : ℝ))) -
          (∑ n ∈ Finset.Icc 1 N, ((sieveTypeI S (brunWtUpper S k) n : ℝ) : ℂ) * ee (α * (n : ℝ)))‖ ≤
          ((C_grh + 2) + 2) * Real.exp (-c * L ^ (1 / 10 : ℝ)) := by
        have h1 : (N : ℝ)⁻¹ * ‖(∑ n ∈ Finset.Icc 1 N, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ee (α * (n : ℝ))) -
            (∑ n ∈ Finset.Icc 1 N, ((sieveTypeI S (brunWtUpper S k) n : ℝ) : ℂ) * ee (α * (n : ℝ)))‖ ≤
            ((C_grh + 2) + 2) * Real.exp (-(1 / 800 : ℝ) * L ^ (1 / 10 : ℝ)) := by
          have hvM' : (N : ℝ)⁻¹ * ‖(∑ n ∈ Finset.Icc 1 N, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ee (α * (n : ℝ))) -
              (((μ q : ℤ) : ℂ) / ((Nat.totient q : ℝ) : ℂ)) * (∑ n ∈ Finset.Icc 1 N, ee (β * (n : ℝ)))‖ ≤
              (C_grh + 2) * Real.exp (-(1 / 800 : ℝ) * L ^ (1 / 10 : ℝ)) :=
            (mul_le_mul_of_nonneg_left hvM (inv_nonneg.mpr hNpos.le)).trans hvM_norm
          have hlam' : (N : ℝ)⁻¹ * ‖(∑ n ∈ Finset.Icc 1 N, ((sieveTypeI S (brunWtUpper S k) n : ℝ) : ℂ) * ee (α * (n : ℝ))) -
              (((μ q : ℤ) : ℂ) / ((Nat.totient q : ℝ) : ℂ)) * (∑ n ∈ Finset.Icc 1 N, ee (β * (n : ℝ)))‖ ≤
              2 * Real.exp (-(1 / 800 : ℝ) * L ^ (1 / 10 : ℝ)) :=
            (mul_le_mul_of_nonneg_left hlam (inv_nonneg.mpr hNpos.le)).trans hlam_norm
          calc _ ≤ (N : ℝ)⁻¹ * (‖(∑ n ∈ Finset.Icc 1 N, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ee (α * (n : ℝ))) -
                  (((μ q : ℤ) : ℂ) / ((Nat.totient q : ℝ) : ℂ)) * (∑ n ∈ Finset.Icc 1 N, ee (β * (n : ℝ)))‖ +
                ‖(∑ n ∈ Finset.Icc 1 N, ((sieveTypeI S (brunWtUpper S k) n : ℝ) : ℂ) * ee (α * (n : ℝ))) -
                  (((μ q : ℤ) : ℂ) / ((Nat.totient q : ℝ) : ℂ)) * (∑ n ∈ Finset.Icc 1 N, ee (β * (n : ℝ)))‖) :=
                mul_le_mul_of_nonneg_left hcancel (inv_nonneg.mpr hNpos.le)
            _ = (N : ℝ)⁻¹ * ‖(∑ n ∈ Finset.Icc 1 N, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ee (α * (n : ℝ))) -
                  (((μ q : ℤ) : ℂ) / ((Nat.totient q : ℝ) : ℂ)) * (∑ n ∈ Finset.Icc 1 N, ee (β * (n : ℝ)))‖ +
                (N : ℝ)⁻¹ * ‖(∑ n ∈ Finset.Icc 1 N, ((sieveTypeI S (brunWtUpper S k) n : ℝ) : ℂ) * ee (α * (n : ℝ))) -
                  (((μ q : ℤ) : ℂ) / ((Nat.totient q : ℝ) : ℂ)) * (∑ n ∈ Finset.Icc 1 N, ee (β * (n : ℝ)))‖ := mul_add _ _ _
            _ ≤ (C_grh + 2) * Real.exp (-(1 / 800 : ℝ) * L ^ (1 / 10 : ℝ)) +
                2 * Real.exp (-(1 / 800 : ℝ) * L ^ (1 / 10 : ℝ)) := add_le_add hvM' hlam'
            _ = ((C_grh + 2) + 2) * Real.exp (-(1 / 800 : ℝ) * L ^ (1 / 10 : ℝ)) := by ring
        exact h1.trans (mul_le_mul_of_nonneg_left hexp_800 (by linarith only [hCgrh_pos]))
      calc _ ≤ ((C_grh + 2) + 2) * Real.exp (-c * L ^ (1 / 10 : ℝ)) + C_fl * Real.exp (-c * L ^ (1 / 10 : ℝ)) :=
            htri_fl.trans (add_le_add htot hfl_exp)
        _ = ((C_grh + 2) + 2 + C_fl) * Real.exp (-c * L ^ (1 / 10 : ℝ)) := by ring
        _ ≤ C * Real.exp (-c * L ^ (1 / 10 : ℝ)) := mul_le_mul_of_nonneg_right hCbig (Real.exp_pos _).le
    · -- Minor arc: `Q₁ < q ≤ N / Q₁`
      push Not at hmaj
      have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
      have hQ₁pos : (0 : ℝ) < (Q₁ : ℝ) := by exact_mod_cast (by omega : 0 < Q₁)
      have hQ₁_lt_q : (Q₁ : ℝ) ≤ (q : ℝ) := by exact_mod_cast hmaj.le
      have hq_le_NQ₁ : (q : ℝ) ≤ (N : ℝ) / (Q₁ : ℝ) := by
        have h1 : (q : ℝ) ≤ ((N / Q₁ : ℕ) : ℝ) := by exact_mod_cast hqR
        have h2 : ((N / Q₁ : ℕ) : ℝ) ≤ (N : ℝ) / (Q₁ : ℝ) := by
          rw [le_div_iff₀ hQ₁pos]; exact_mod_cast (by rw [mul_comm]; exact Nat.mul_div_le N Q₁)
        exact h1.trans h2
      -- Part A: `vonMangoldt` minor-arc bound via `HelfgottMinorArcBound`
      have hvM_min :
          (N : ℝ)⁻¹ * ‖∑ n ∈ Finset.Icc 1 N, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ee (α * (n : ℝ))‖ ≤
          C_min * Real.exp (-(1 / 800 : ℝ) * L ^ (1 / 10 : ℝ)) := by
        have hm := hmin (N : ℝ) α a q (by exact_mod_cast (by omega : 3 ≤ N)) hq1 hcop hαq2
        rw [Nat.floor_natCast] at hm
        have hterm1 : (q : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (Q₁ : ℝ) ^ (-(1 / 2 : ℝ)) := by
          rw [Real.rpow_neg hqpos.le, Real.rpow_neg hQ₁pos.le]
          exact inv_anti₀ (by positivity) (Real.rpow_le_rpow hQ₁pos.le hQ₁_lt_q (by norm_num))
        have hterm3 : (N : ℝ) ^ (-(1 / 2 : ℝ)) * (q : ℝ) ^ (1 / 2 : ℝ) ≤ (Q₁ : ℝ) ^ (-(1 / 2 : ℝ)) := by
          have h1 : (q : ℝ) ^ (1 / 2 : ℝ) ≤ ((N : ℝ) / (Q₁ : ℝ)) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow hqpos.le hq_le_NQ₁ (by norm_num)
          rw [Real.div_rpow hNpos.le hQ₁pos.le] at h1
          calc (N : ℝ) ^ (-(1 / 2 : ℝ)) * (q : ℝ) ^ (1 / 2 : ℝ)
              ≤ (N : ℝ) ^ (-(1 / 2 : ℝ)) * ((N : ℝ) ^ (1 / 2 : ℝ) / (Q₁ : ℝ) ^ (1 / 2 : ℝ)) := by gcongr
            _ = ((N : ℝ) ^ (-(1 / 2 : ℝ)) * (N : ℝ) ^ (1 / 2 : ℝ)) / (Q₁ : ℝ) ^ (1 / 2 : ℝ) := by ring
            _ = (Q₁ : ℝ) ^ (-(1 / 2 : ℝ)) := by
                rw [← Real.rpow_add hNpos, neg_add_cancel, Real.rpow_zero, one_div, Real.rpow_neg hQ₁pos.le]
        have hdiv :
            (N : ℝ)⁻¹ * ((N : ℝ) * (q : ℝ) ^ (-(1 / 2 : ℝ)) + (N : ℝ) ^ (4 / 5 : ℝ) +
              (N : ℝ) ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ)) =
            (q : ℝ) ^ (-(1 / 2 : ℝ)) + (N : ℝ) ^ (-(1 / 5 : ℝ)) + (N : ℝ) ^ (-(1 / 2 : ℝ)) * (q : ℝ) ^ (1 / 2 : ℝ) := by
          have h45 : (N : ℝ)⁻¹ * (N : ℝ) ^ (4 / 5 : ℝ) = (N : ℝ) ^ (-(1 / 5 : ℝ)) := by
            rw [show (N : ℝ)⁻¹ = (N : ℝ) ^ (-(1 : ℝ)) by rw [Real.rpow_neg_one], ← Real.rpow_add hNpos]; norm_num
          have h12 : (N : ℝ)⁻¹ * (N : ℝ) ^ (1 / 2 : ℝ) = (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
            rw [show (N : ℝ)⁻¹ = (N : ℝ) ^ (-(1 : ℝ)) by rw [Real.rpow_neg_one], ← Real.rpow_add hNpos]; norm_num
          rw [mul_add, mul_add, ← mul_assoc, inv_mul_cancel₀ hNpos.ne', one_mul, h45, ← mul_assoc, h12]
        calc (N : ℝ)⁻¹ * ‖∑ n ∈ Finset.Icc 1 N, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ee (α * (n : ℝ))‖
            ≤ (N : ℝ)⁻¹ * (C_min * L ^ 4 * ((N : ℝ) * (q : ℝ) ^ (-(1 / 2 : ℝ)) + (N : ℝ) ^ (4 / 5 : ℝ) +
                (N : ℝ) ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ))) :=
              mul_le_mul_of_nonneg_left hm (by positivity)
          _ = C_min * (L ^ 4 * ((N : ℝ)⁻¹ * ((N : ℝ) * (q : ℝ) ^ (-(1 / 2 : ℝ)) + (N : ℝ) ^ (4 / 5 : ℝ) +
                (N : ℝ) ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ)))) := by ring
          _ ≤ C_min * (L ^ 4 * (2 * (Q₁ : ℝ) ^ (-(1 / 2 : ℝ)) + (N : ℝ) ^ (-(1 / 5 : ℝ)))) := by
              rw [hdiv]
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (by linarith only [hterm1, hterm3]) (by positivity)) hCmin_pos.le
          _ ≤ C_min * Real.exp (-(1 / 800 : ℝ) * L ^ (1 / 10 : ℝ)) :=
              mul_le_mul_of_nonneg_left hmin_vM hCmin_pos.le
      -- Part B: Brun upper `lambdaQ` minor-arc bound via `minor_arc_lambdaQ_upper_err`
      have hlam_min :
          (N : ℝ)⁻¹ * ‖∑ n ∈ Finset.Icc 1 N, ((sieveTypeI S (brunWtUpper S k) n : ℝ) : ℂ) * ee (α * (n : ℝ))‖ ≤
          Real.exp (-(1 / 800 : ℝ) * L ^ (1 / 10 : ℝ)) := by
        have hu := minor_arc_lambdaQ_upper_err hN16 hDN hq1 hcop hαq2
        dsimp only at hu
        have hqN : (q : ℝ) ≤ (N : ℝ) := hq_le_NQ₁.trans (div_le_self hNpos.le (by exact_mod_cast (by omega : 1 ≤ Q₁)))
        have hlogq : Real.log (q : ℝ) ≤ L := Real.log_le_log hqpos hqN
        have hL_nn : 0 ≤ L := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
        have hdiv :
            (N : ℝ)⁻¹ * (4 * (N : ℝ) * (1 + L) / (q : ℝ) + (4 * (q : ℝ) + 8 * (D : ℝ)) * (1 + Real.log (q : ℝ))) ≤
            8 * (1 + L) / (Q₁ : ℝ) + 8 * (D : ℝ) * (1 + L) / (N : ℝ) := by
          have h1 : (N : ℝ)⁻¹ * (4 * (N : ℝ) * (1 + L) / (q : ℝ)) ≤ 4 * (1 + L) / (Q₁ : ℝ) := by
            rw [show (N : ℝ)⁻¹ * (4 * (N : ℝ) * (1 + L) / (q : ℝ)) = 4 * (1 + L) / (q : ℝ) by field_simp [hNpos.ne', hqpos.ne']]
            exact div_le_div_of_nonneg_left (by positivity) hQ₁pos hQ₁_lt_q
          have h2 : (N : ℝ)⁻¹ * (4 * (q : ℝ) * (1 + Real.log (q : ℝ))) ≤ 4 * (1 + L) / (Q₁ : ℝ) := by
            calc (N : ℝ)⁻¹ * (4 * (q : ℝ) * (1 + Real.log (q : ℝ)))
                ≤ (N : ℝ)⁻¹ * (4 * ((N : ℝ) / (Q₁ : ℝ)) * (1 + L)) := by gcongr
              _ = 4 * (1 + L) / (Q₁ : ℝ) := by field_simp [hNpos.ne', hQ₁pos.ne']
          have h3 : (N : ℝ)⁻¹ * (8 * (D : ℝ) * (1 + Real.log (q : ℝ))) ≤ 8 * (D : ℝ) * (1 + L) / (N : ℝ) := by
            rw [div_eq_inv_mul]; gcongr
          calc (N : ℝ)⁻¹ * (4 * (N : ℝ) * (1 + L) / (q : ℝ) + (4 * (q : ℝ) + 8 * (D : ℝ)) * (1 + Real.log (q : ℝ)))
              = (N : ℝ)⁻¹ * (4 * (N : ℝ) * (1 + L) / (q : ℝ)) +
                (N : ℝ)⁻¹ * (4 * (q : ℝ) * (1 + Real.log (q : ℝ))) +
                (N : ℝ)⁻¹ * (8 * (D : ℝ) * (1 + Real.log (q : ℝ))) := by ring
            _ ≤ 4 * (1 + L) / (Q₁ : ℝ) + 4 * (1 + L) / (Q₁ : ℝ) + 8 * (D : ℝ) * (1 + L) / (N : ℝ) := by linarith only [h1, h2, h3]
            _ = 8 * (1 + L) / (Q₁ : ℝ) + 8 * (D : ℝ) * (1 + L) / (N : ℝ) := by ring
        calc _ ≤ (N : ℝ)⁻¹ * (((primorial Q : ℝ) / (Nat.totient (primorial Q) : ℝ)) *
              (4 * (N : ℝ) * (1 + L) / (q : ℝ) + (4 * (q : ℝ) + 8 * (D : ℝ)) * (1 + Real.log (q : ℝ)))) :=
              mul_le_mul_of_nonneg_left hu (by positivity)
          _ = ((primorial Q : ℝ) / (Nat.totient (primorial Q) : ℝ)) *
              ((N : ℝ)⁻¹ * (4 * (N : ℝ) * (1 + L) / (q : ℝ) + (4 * (q : ℝ) + 8 * (D : ℝ)) * (1 + Real.log (q : ℝ)))) := by ring
          _ ≤ (Real.exp 8 * (Real.log (Q : ℝ)) ^ 3) * (8 * (1 + L) / (Q₁ : ℝ) + 8 * (D : ℝ) * (1 + L) / (N : ℝ)) :=
              mul_le_mul hMle hdiv (by positivity) (by positivity)
          _ ≤ Real.exp (-(1 / 800 : ℝ) * L ^ (1 / 10 : ℝ)) := hmin_lamQ
      have htri_min :
          (N : ℝ)⁻¹ * ‖(∑ n ∈ Finset.Icc 1 N, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ee (α * (n : ℝ))) -
            (∑ n ∈ Finset.Icc 1 N, ((sieveTypeI S (brunWtUpper S k) n : ℝ) : ℂ) * ee (α * (n : ℝ)))‖ ≤
          (C_min + 1) * Real.exp (-c * L ^ (1 / 10 : ℝ)) := by
        have h1 := norm_sub_le
          (∑ n ∈ Finset.Icc 1 N, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ee (α * (n : ℝ)))
          (∑ n ∈ Finset.Icc 1 N, ((sieveTypeI S (brunWtUpper S k) n : ℝ) : ℂ) * ee (α * (n : ℝ)))
        have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hNpos.le)
        rw [mul_add] at h2
        have h3 : (N : ℝ)⁻¹ * ‖(∑ n ∈ Finset.Icc 1 N, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ee (α * (n : ℝ))) -
            (∑ n ∈ Finset.Icc 1 N, ((sieveTypeI S (brunWtUpper S k) n : ℝ) : ℂ) * ee (α * (n : ℝ)))‖ ≤
            (C_min + 1) * Real.exp (-(1 / 800 : ℝ) * L ^ (1 / 10 : ℝ)) := by
          calc _ ≤ (N : ℝ)⁻¹ * ‖∑ n ∈ Finset.Icc 1 N, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ee (α * (n : ℝ))‖ +
                (N : ℝ)⁻¹ * ‖∑ n ∈ Finset.Icc 1 N, ((sieveTypeI S (brunWtUpper S k) n : ℝ) : ℂ) * ee (α * (n : ℝ))‖ := h2
            _ ≤ C_min * Real.exp (-(1 / 800 : ℝ) * L ^ (1 / 10 : ℝ)) +
                Real.exp (-(1 / 800 : ℝ) * L ^ (1 / 10 : ℝ)) := add_le_add hvM_min hlam_min
            _ = (C_min + 1) * Real.exp (-(1 / 800 : ℝ) * L ^ (1 / 10 : ℝ)) := by ring
        exact h3.trans (mul_le_mul_of_nonneg_left hexp_800 (by linarith only [hCmin_pos]))
      have hCbig : (C_min + 1) + C_fl ≤ C :=
        (show (C_min + 1) + C_fl ≤ C_big by dsimp only [C_big]; linarith only [hCgrh_pos]).trans (le_max_left _ _)
      calc _ ≤ (C_min + 1) * Real.exp (-c * L ^ (1 / 10 : ℝ)) + C_fl * Real.exp (-c * L ^ (1 / 10 : ℝ)) :=
            htri_fl.trans (add_le_add htri_min hfl_exp)
        _ = ((C_min + 1) + C_fl) * Real.exp (-c * L ^ (1 / 10 : ℝ)) := by ring
        _ ≤ C * Real.exp (-c * L ^ (1 / 10 : ℝ)) := mul_le_mul_of_nonneg_right hCbig (Real.exp_pos _).le
  · -- Small `16 ≤ N < N₁`: trivial Chebyshev + Mertens bound absorbed into `C_small`
    have hsmall : N ≤ N₁ := le_of_not_ge hbig
    have hvM_triv : ‖∑ n ∈ Finset.Icc 1 N, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ee (α * (n : ℝ))‖ ≤
        (Real.log 4 + 4) * (N : ℝ) := by
      have hset : Finset.Icc 1 N = Finset.Ioc 0 ⌊(N : ℝ)⌋₊ := by
        ext n; simp only [mem_Icc, mem_Ioc, Nat.floor_natCast]; omega
      calc _ ≤ ∑ n ∈ Finset.Icc 1 N, ‖((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ee (α * (n : ℝ))‖ := norm_sum_le _ _
        _ = Chebyshev.psi (N : ℝ) := by
            rw [hset]; unfold Chebyshev.psi
            refine Finset.sum_congr rfl fun n _ => ?_
            rw [norm_mul, norm_ee, mul_one, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        _ ≤ (Real.log 4 + 4) * (N : ℝ) := Chebyshev.psi_le_const_mul_self hNpos.le
    have hlam_triv : ‖∑ n ∈ Finset.Icc 1 N, ((lambdaQ Q n : ℝ) : ℂ) * ee (α * (n : ℝ))‖ ≤
        (N : ℝ) * (Real.exp 8 * (Real.log (N₁ : ℝ)) ^ 3) := by
      have hQleN₁ : (Q : ℝ) ≤ (N₁ : ℝ) := by
        have hlog1 : (1 : ℝ) ≤ L := by
          have he : Real.exp 1 ≤ (N : ℝ) := exp_one_le_four.trans (by exact_mod_cast (by omega : 4 ≤ N))
          simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) he
        have h1 : (Q : ℝ) ≤ (N : ℝ) := (Nat.floor_le (Real.exp_pos _).le).trans
          ((Real.exp_le_exp.mpr (by simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hlog1 (by norm_num : (1 / 10 : ℝ) ≤ 1))).trans_eq (Real.exp_log hNpos))
        exact h1.trans (by exact_mod_cast hsmall)
      have hlQ : Real.log (Q : ℝ) ≤ Real.log (N₁ : ℝ) :=
        Real.log_le_log (by exact_mod_cast (by omega : 0 < Q)) hQleN₁
      have hlQ_nn : 0 ≤ Real.log (Q : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Q))
      have hM_N₁ : ((primorial Q : ℝ) / (Nat.totient (primorial Q) : ℝ)) ≤ Real.exp 8 * (Real.log (N₁ : ℝ)) ^ 3 :=
        hMle.trans (by gcongr)
      calc _ ≤ ∑ n ∈ Finset.Icc 1 N, ‖((lambdaQ Q n : ℝ) : ℂ) * ee (α * (n : ℝ))‖ := norm_sum_le _ _
        _ ≤ ∑ _n ∈ Finset.Icc 1 N, (Real.exp 8 * (Real.log (N₁ : ℝ)) ^ 3) := by
            refine Finset.sum_le_sum fun n _ => ?_
            rw [norm_mul, norm_ee, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (lambdaQ_nonneg Q n)]
            unfold lambdaQ; split_ifs
            · exact hM_N₁
            · positivity
        _ = (N : ℝ) * (Real.exp 8 * (Real.log (N₁ : ℝ)) ^ 3) := by simp [Nat.card_Icc]
    have hL_le : L ^ (1 / 10 : ℝ) ≤ (Real.log (N₁ : ℝ)) ^ (1 / 10 : ℝ) :=
      Real.rpow_le_rpow (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N)))
        (Real.log_le_log hNpos (by exact_mod_cast hsmall)) (by norm_num)
    have hexp_ge : 1 ≤ Real.exp (c * (Real.log (N₁ : ℝ)) ^ (1 / 10 : ℝ)) * Real.exp (-c * L ^ (1 / 10 : ℝ)) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith only [hc_pos, hL_le])
    have htriv :
        (N : ℝ)⁻¹ * ‖(∑ n ∈ Finset.Icc 1 N, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ee (α * (n : ℝ))) -
          (∑ n ∈ Finset.Icc 1 N, ((lambdaQ Q n : ℝ) : ℂ) * ee (α * (n : ℝ)))‖ ≤
        (Real.log 4 + 4) + Real.exp 8 * (Real.log (N₁ : ℝ)) ^ 3 := by
      have h1 := (norm_sub_le _ _).trans (add_le_add hvM_triv hlam_triv)
      have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hNpos.le)
      refine h2.trans_eq ?_; field_simp [hNpos.ne']
    have hCsm : C_small ≤ C := le_max_right _ _
    have hnn : 0 ≤ (Real.log 4 + 4) + Real.exp 8 * (Real.log (N₁ : ℝ)) ^ 3 := by
      have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num); positivity
    calc _ ≤ ((Real.log 4 + 4) + Real.exp 8 * (Real.log (N₁ : ℝ)) ^ 3) *
            (Real.exp (c * (Real.log (N₁ : ℝ)) ^ (1 / 10 : ℝ)) * Real.exp (-c * L ^ (1 / 10 : ℝ))) :=
          htriv.trans (le_mul_of_one_le_right hnn hexp_ge)
      _ = C_small * Real.exp (-c * L ^ (1 / 10 : ℝ)) := by dsimp only [C_small]; ring
      _ ≤ C * Real.exp (-c * L ^ (1 / 10 : ℝ)) := mul_le_mul_of_nonneg_right hCsm (Real.exp_pos _).le

end

end MrtTt2018
