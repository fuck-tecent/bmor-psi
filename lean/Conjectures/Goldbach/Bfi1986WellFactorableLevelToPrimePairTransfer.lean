import Mathlib
import Conjectures.Goldbach.Iwaniec1980WellFactorableSimplexPartition
import Conjectures.Goldbach.Dyadic2kLitRiNarrowStripSieve.RI.RosserUpperDensity
import Conjectures.Goldbach.Dyadic2kLitRiNarrowStripSieve.RI.WholeRosser
import Conjectures.Goldbach.Dyadic2kLitRiNarrowStripSieve.RI.FullDensity
import Conjectures.Goldbach.Dyadic2kLitRiNarrowStripSieve.RI.PresievedRosser
import Conjectures.Goldbach.Dyadic2kLitRiNarrowStripSieve.RI.RosserProfiles
import Conjectures.Goldbach.Bfi1986WellFactorableLevelToPrimePairTransfer.Helpers

open Filter Finset ArithmeticFunction
open scoped BigOperators Topology
open Dyadic2k.RI
open Dyadic2k.P3star (twinDefect twinFactor twinConstant twinFactor_pos twinFactor_le_one
  twinFactor_multipliable twinConstant_pos)


set_option maxHeartbeats 2000000 in
theorem Conjectures.Goldbach.Bfi1986WellFactorableLevelToPrimePairTransfer : (letI := Classical.propDecidable;
∀ (θ : ℝ) (h : ℕ),
  0 < θ → θ ≤ 1 → 1 ≤ h →
  (∀ (η A : ℝ), 0 < η → η < θ / 2 → 0 < A →
    ∃ (C_eq : ℝ), 0 < C_eq ∧
      ∀ (X Q : ℝ) (lam : ℕ → ℝ),
        4 ≤ X → 1 ≤ Q → Q ≤ (X ^ (θ - η)) →
        (∀ q : ℕ, (q = 0 ∨ Q < (q : ℝ)) → lam q = 0) →
        (∀ (Q₁ Q₂ : ℝ), 1 ≤ Q₁ → 1 ≤ Q₂ → Q₁ * Q₂ = Q →
          ∃ (γ₁ γ₂ : ℕ → ℝ),
            (∀ d : ℕ, |γ₁ d| ≤ 1 ∧ ((d = 0 ∨ Q₁ < (d : ℝ)) → γ₁ d = 0)) ∧
            (∀ d : ℕ, |γ₂ d| ≤ 1 ∧ ((d = 0 ∨ Q₂ < (d : ℝ)) → γ₂ d = 0)) ∧
            (∀ q : ℕ, 1 ≤ q → lam q = ∑ d ∈ q.divisors, γ₁ d * γ₂ (q / d))) →
        |∑ q ∈ (Finset.Icc 1 ⌊Q⌋₊).filter (fun q : ℕ => Nat.Coprime q (2 * h)),
          lam q *
            ((∑ n ∈ (Finset.Icc 1 ⌊X⌋₊).filter
                (fun n : ℕ => ((q : ℤ) ∣ ((n : ℤ) + (2 * (h : ℤ))))),
                ArithmeticFunction.vonMangoldt n) -
             (1 / (Nat.totient q : ℝ)) *
               (∑ n ∈ (Finset.Icc 1 ⌊X⌋₊).filter (fun n : ℕ => Nat.Coprime n q),
                 ArithmeticFunction.vonMangoldt n))| ≤
          C_eq * X / ((Real.log X) ^ A)) →
  ∀ (ε : ℝ), 0 < ε →
    ∃ (X₀ : ℕ), 16 ≤ X₀ ∧
      ∀ (X : ℕ), X₀ ≤ X →
        (((Finset.Icc 2 X).filter (fun p : ℕ => Nat.Prime p ∧ Nat.Prime (p + 2 * h))).card : ℝ) ≤
          (((2 : ℝ) / θ) + ε) * 2 *
            (∏ p ∈ (Finset.Icc 3 X).filter Nat.Prime,
              (1 - 1 / (((p : ℝ) - 1) ^ 2))) *
            (∏ p ∈ (Finset.Icc 3 (2 * h)).filter (fun p : ℕ => Nat.Prime p ∧ (p ∣ h)),
              (((p : ℝ) - 1) / ((p : ℝ) - 2))) *
            (X : ℝ) / ((Real.log (X : ℝ)) ^ 2)) := by
  classical
  intro θ h hθ0 hθ1 hh H_wf ε hε
  let γ := Real.eulerMascheroniConstant
  let K_fn : ℝ → ℝ := fun t =>
    ((1 + t) ^ 2 * Real.exp t * (Real.exp γ + t) * Real.exp (-γ)) /
      ((1 - t) * ((θ - 2 * t) / 2 - t))
  have hK_cont : ContinuousAt K_fn 0 := by
    have hnum : ContinuousAt (fun t : ℝ => (1 + t) ^ 2 * Real.exp t * (Real.exp γ + t) * Real.exp (-γ)) 0 := by
      fun_prop
    have hden : ContinuousAt (fun t : ℝ => (1 - t) * ((θ - 2 * t) / 2 - t)) 0 := by
      fun_prop
    have hden0 : (1 - (0 : ℝ)) * ((θ - 2 * (0 : ℝ)) / 2 - 0) ≠ 0 := by
      simp [hθ0.ne']
    exact hnum.div hden hden0
  have hK0 : K_fn 0 = 2 / θ := by
    dsimp only [K_fn]
    have h1 : Real.exp γ * Real.exp (-γ) = 1 := by rw [← Real.exp_add]; simp
    simp only [add_zero, sub_zero, mul_zero, Real.exp_zero, one_pow, one_mul, mul_one]
    rw [h1]
    field_simp [hθ0.ne']
  have hK_ev := (hK_cont.tendsto.eventually (eventually_lt_nhds (show K_fn 0 < 2 / θ + ε / 2 by linarith)))
  obtain ⟨r₀, hr₀, hK_near⟩ := Metric.eventually_nhds_iff.mp hK_ev
  let t := min (r₀ / 2) (min (1 / 2 : ℝ) (θ / 8))
  have ht_pos : 0 < t := lt_min (by linarith) (lt_min (by norm_num) (by linarith))
  have ht_r0 : dist t 0 < r₀ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    exact (min_le_left _ _).trans_lt (by linarith)
  have ht_half : t ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have ht_th : t ≤ θ / 8 := (min_le_right _ _).trans (min_le_right _ _)
  have hK_lt : K_fn t < 2 / θ + ε / 2 := hK_near ht_r0
  let η : ℝ := t
  let η₁ : ℝ := t
  let e : ℝ := t
  let ε_R : ℝ := t
  let δ : ℝ := t
  have hη : 0 < η := ht_pos
  have hη_half : η < θ / 2 := by dsimp [η]; linarith
  have hη₁ : 0 < η₁ := ht_pos
  have hθ_rem : 0 < θ - η - η₁ := by dsimp [η, η₁]; linarith
  have h_gap_pos : 0 < (θ - η - η₁) / 2 - δ := by dsimp [η, η₁, δ]; linarith
  obtain ⟨M_brun, hM_pos, hBrun⟩ :=
    Bfi1986WfTransfer.exists_smallPrime_sieve_weights_coprime h e ht_pos
  let η₀ : ℝ := η₁ / (M_brun : ℝ)
  have hM_posR : (0 : ℝ) < M_brun := by exact_mod_cast hM_pos
  have hη₀ : 0 < η₀ := div_pos hη₁ hM_posR
  have hη₀_le : η₀ ≤ η₁ := div_le_self hη₁.le (by exact_mod_cast hM_pos)
  let R : ℕ := ⌈1 / η₀⌉₊
  let A_wf : ℝ := (R ^ 2 + 2 * R + 5 : ℕ)
  have hA_wf : 0 < A_wf := by dsimp [A_wf]; positivity
  obtain ⟨C_eq, hCeq, H_wf_at⟩ := H_wf η A_wf hη hη_half hA_wf
  let C_poly : ℝ := (R + 1 : ℝ) * (R.factorial : ℝ) ^ 2 * (2 : ℝ) ^ R * 3 ^ R * (15 : ℝ) ^ (1 + R + R ^ 2)
  have hCpoly : 0 ≤ C_poly := by dsimp [C_poly]; positivity
  -- Asymptotic helpers in X : ℕ
  let Qfn (X : ℕ) : ℝ := (X : ℝ) ^ (θ - η)
  let ufn (X : ℕ) : ℕ := ⌊(X : ℝ) ^ η₁⌋₊
  let Dfn (X : ℕ) : ℕ := ⌊Qfn X / ((ufn X : ℝ) * (2 : ℝ) ^ (R + 2))⌋₊
  let z₀fn (X : ℕ) : ℕ := ⌊(X : ℝ) ^ η₀⌋₊
  let zfn (X : ℕ) : ℕ := ⌈(Dfn X : ℝ) ^ (1 / 2 : ℝ)⌉₊
  let Yfn (X : ℕ) : ℕ := ⌊(X : ℝ) / (Real.log (X : ℝ)) ^ 3⌋₊
  have hX_cast : Tendsto (fun X : ℕ => (X : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hQ_tendsto : Tendsto Qfn atTop atTop := (tendsto_rpow_atTop (by linarith)).comp hX_cast
  have hu_tendsto : Tendsto (fun X : ℕ => (ufn X : ℝ)) atTop atTop := by
    have hpow := (tendsto_rpow_atTop hη₁).comp hX_cast
    refine tendsto_atTop.2 (fun B => ?_)
    filter_upwards [hpow.eventually_ge_atTop (max 1 (2 * B))] with X hX
    dsimp only [Function.comp_def] at hX
    have h1 : (1 : ℝ) ≤ (X : ℝ) ^ η₁ := (le_max_left 1 (2 * B)).trans hX
    have h2 : B ≤ (X : ℝ) ^ η₁ / 2 := by linarith [(le_max_right 1 (2 * B)).trans hX]
    exact h2.trans (half_le_nat_floor h1)
  have hu_le_rpow (X : ℕ) : (ufn X : ℝ) ≤ (X : ℝ) ^ η₁ :=
    Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg X) _)
  have hQ_ratio_tendsto : Tendsto (fun X : ℕ => Qfn X / ((ufn X : ℝ) * (2 : ℝ) ^ (R + 2))) atTop atTop := by
    have hpow := (tendsto_rpow_atTop hθ_rem).comp hX_cast
    have hdiv := hpow.atTop_div_const (by positivity : (0 : ℝ) < (2 : ℝ) ^ (R + 2))
    refine tendsto_atTop.2 (fun B => ?_)
    filter_upwards [hdiv.eventually_ge_atTop B, eventually_ge_atTop (1 : ℕ)] with X hX hX1
    have hXpos : (0 : ℝ) < X := by exact_mod_cast hX1
    have hu1 : (1 : ℝ) ≤ ufn X := by
      have h1 : (1 : ℝ) ≤ (X : ℝ) ^ η₁ := Real.one_le_rpow (by exact_mod_cast hX1) hη₁.le
      exact_mod_cast (Nat.le_floor_iff (by positivity)).mpr h1
    have hmul : (ufn X : ℝ) * (2 : ℝ) ^ (R + 2) ≤ (X : ℝ) ^ η₁ * (2 : ℝ) ^ (R + 2) :=
      mul_le_mul_of_nonneg_right (hu_le_rpow X) (by positivity)
    have hpow_eq : (X : ℝ) ^ (θ - η) = (X : ℝ) ^ (θ - η - η₁) * (X : ℝ) ^ η₁ := by
      rw [← Real.rpow_add hXpos]
      congr 1; ring
    have hle : (X : ℝ) ^ (θ - η - η₁) / (2 : ℝ) ^ (R + 2) ≤
        Qfn X / ((ufn X : ℝ) * (2 : ℝ) ^ (R + 2)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      dsimp only [Qfn]
      rw [hpow_eq]
      calc
        (X : ℝ) ^ (θ - η - η₁) * ((ufn X : ℝ) * (2 : ℝ) ^ (R + 2))
            ≤ (X : ℝ) ^ (θ - η - η₁) * ((X : ℝ) ^ η₁ * (2 : ℝ) ^ (R + 2)) :=
          mul_le_mul_of_nonneg_left hmul (by positivity)
        _ = (X : ℝ) ^ (θ - η - η₁) * (X : ℝ) ^ η₁ * (2 : ℝ) ^ (R + 2) := by ring
    exact hX.trans hle
  have hD_tendsto : Tendsto Dfn atTop atTop := by
    refine tendsto_atTop.2 (fun B => ?_)
    filter_upwards [hQ_ratio_tendsto.eventually_ge_atTop (max 1 (2 * (B : ℝ)))] with X hX
    have hhalf := half_le_nat_floor ((le_max_left 1 (2 * (B : ℝ))).trans hX)
    have hB : (B : ℝ) ≤ (Dfn X : ℝ) := by linarith [(le_max_right 1 (2 * (B : ℝ))).trans hX]
    exact_mod_cast hB
  have hz_tendsto : Tendsto zfn atTop atTop := by
    refine tendsto_atTop.2 (fun B => ?_)
    filter_upwards [((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
      (tendsto_natCast_atTop_atTop.comp hD_tendsto)).eventually_ge_atTop (B : ℝ)] with X hX
    dsimp only [Function.comp_def] at hX
    exact_mod_cast hX.trans (Nat.le_ceil _)
  have hz0_tendsto : Tendsto z₀fn atTop atTop := by
    have hpow := (tendsto_rpow_atTop hη₀).comp hX_cast
    refine tendsto_atTop.2 (fun B => ?_)
    filter_upwards [hpow.eventually_ge_atTop (max 1 (2 * (B : ℝ)))] with X hX
    dsimp only [Function.comp_def] at hX
    have hhalf := half_le_nat_floor ((le_max_left 1 (2 * (B : ℝ))).trans hX)
    have hB : (B : ℝ) ≤ (z₀fn X : ℝ) := by linarith [(le_max_right 1 (2 * (B : ℝ))).trans hX]
    exact_mod_cast hB
  have hlogX_tendsto : Tendsto (fun X : ℕ => Real.log (X : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp hX_cast
  have hY_lower : ∀ᶠ X : ℕ in atTop, (X : ℝ) / (2 * (Real.log (X : ℝ)) ^ 3) ≤ (Yfn X : ℝ) := by
    have hlog_div : ∀ X : ℕ, Real.log (X : ℝ) ≤ 12 * (X : ℝ) ^ (1 / 12 : ℝ) := by
      intro X
      have h := Real.log_le_rpow_div (Nat.cast_nonneg X) (by norm_num : (0 : ℝ) < 1 / 12)
      linarith
    filter_upwards [((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 4)).comp hX_cast).eventually_ge_atTop
      (3456 : ℝ), eventually_ge_atTop (2 : ℕ)] with X hX hX2
    have hXpos : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
    have hlogpos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
    have hcube : 2 * (Real.log (X : ℝ)) ^ 3 ≤ 3456 * (X : ℝ) ^ (1 / 4 : ℝ) := by
      calc
        2 * (Real.log (X : ℝ)) ^ 3 ≤ 2 * (12 * (X : ℝ) ^ (1 / 12 : ℝ)) ^ 3 := by
          gcongr; exact hlog_div X
        _ = 3456 * ((X : ℝ) ^ (1 / 12 : ℝ)) ^ 3 := by ring
        _ = 3456 * (X : ℝ) ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_natCast ((X : ℝ) ^ (1 / 12 : ℝ)) 3, ← Real.rpow_mul hXpos.le]
          norm_num
    have hXeq : (X : ℝ) = (X : ℝ) ^ (3 / 4 : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_add hXpos]; norm_num
    have hge1 : 1 ≤ (X : ℝ) / (Real.log (X : ℝ)) ^ 3 := by
      rw [one_le_div (by positivity)]
      calc
        (Real.log (X : ℝ)) ^ 3 ≤ 2 * (Real.log (X : ℝ)) ^ 3 := by linarith [pow_pos hlogpos 3]
        _ ≤ 3456 * (X : ℝ) ^ (1 / 4 : ℝ) := hcube
        _ ≤ (X : ℝ) ^ (3 / 4 : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ) := by
          gcongr
          simpa [Function.comp_def] using hX
        _ = (X : ℝ) := hXeq.symm
    have hhalf := half_le_nat_floor hge1
    calc
      (X : ℝ) / (2 * (Real.log (X : ℝ)) ^ 3) = ((X : ℝ) / (Real.log (X : ℝ)) ^ 3) / 2 := by ring
      _ ≤ (Yfn X : ℝ) := hhalf
  have hY_tendsto : Tendsto Yfn atTop atTop := by
    refine tendsto_atTop.2 (fun B => ?_)
    filter_upwards [hY_lower, ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 4)).comp hX_cast).eventually_ge_atTop
      (3456 * max (B : ℝ) 1), eventually_ge_atTop (2 : ℕ)] with X hYl hX hX2
    have hXpos : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
    have hlogpos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
    have hlog_div : Real.log (X : ℝ) ≤ 12 * (X : ℝ) ^ (1 / 12 : ℝ) := by
      have h := Real.log_le_rpow_div (Nat.cast_nonneg X) (by norm_num : (0 : ℝ) < 1 / 12)
      linarith
    have hcube : 2 * (Real.log (X : ℝ)) ^ 3 ≤ 3456 * (X : ℝ) ^ (1 / 4 : ℝ) := by
      calc
        2 * (Real.log (X : ℝ)) ^ 3 ≤ 2 * (12 * (X : ℝ) ^ (1 / 12 : ℝ)) ^ 3 := by gcongr
        _ = 3456 * ((X : ℝ) ^ (1 / 12 : ℝ)) ^ 3 := by ring
        _ = 3456 * (X : ℝ) ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_natCast ((X : ℝ) ^ (1 / 12 : ℝ)) 3, ← Real.rpow_mul hXpos.le]; norm_num
    have hXeq : (X : ℝ) = (X : ℝ) ^ (3 / 4 : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_add hXpos]; norm_num
    have hBY : (B : ℝ) ≤ (Yfn X : ℝ) := by
      refine le_trans ?_ hYl
      rw [le_div_iff₀ (by positivity)]
      calc
        (B : ℝ) * (2 * (Real.log (X : ℝ)) ^ 3) ≤ max (B : ℝ) 1 * (3456 * (X : ℝ) ^ (1 / 4 : ℝ)) :=
          mul_le_mul (le_max_left _ _) hcube (by positivity) (by positivity)
        _ = (3456 * max (B : ℝ) 1) * (X : ℝ) ^ (1 / 4 : ℝ) := by ring
        _ ≤ (X : ℝ) ^ (3 / 4 : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ) := by
          gcongr
          exact hX
        _ = (X : ℝ) := hXeq.symm
    exact_mod_cast hBY
  have hlog_Y : ∀ᶠ X : ℕ in atTop, (1 - δ) * Real.log (X : ℝ) ≤ Real.log (Yfn X : ℝ) := by
    have hloglog : ∀ᶠ X : ℕ in atTop, 3 * Real.log (Real.log (X : ℝ)) + Real.log 2 ≤ δ * Real.log (X : ℝ) := by
      have hL := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hlogX_tendsto
      filter_upwards [hL.eventually_ge_atTop (12 / δ),
        hlogX_tendsto.eventually_ge_atTop (max 1 (2 * Real.log 2 / δ)),
        eventually_ge_atTop (3 : ℕ)] with X hL1 hX1 hX3
      have hlogpos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
      have h1 : Real.log (Real.log (X : ℝ)) ≤ 2 * (Real.log (X : ℝ)) ^ (1 / 2 : ℝ) := by
        have h := Real.log_le_rpow_div hlogpos.le (by norm_num : (0 : ℝ) < 1 / 2)
        linarith
      have h2 : (Real.log (X : ℝ)) ^ (1 / 2 : ℝ) ≤ (δ / 12) * Real.log (X : ℝ) := by
        have hsq : (Real.log (X : ℝ)) = (Real.log (X : ℝ)) ^ (1 / 2 : ℝ) * (Real.log (X : ℝ)) ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_add hlogpos]; norm_num
        have h3 : 12 / δ ≤ (Real.log (X : ℝ)) ^ (1 / 2 : ℝ) := by simpa [Function.comp_def] using hL1
        have h4 : 1 ≤ (δ / 12) * (Real.log (X : ℝ)) ^ (1 / 2 : ℝ) := by
          have hmul := mul_le_mul_of_nonneg_left h3 (show 0 ≤ δ / 12 by positivity)
          have hcancel : (δ / 12) * (12 / δ) = 1 := by field_simp [show δ ≠ 0 by positivity]
          linarith
        calc
          (Real.log (X : ℝ)) ^ (1 / 2 : ℝ) = 1 * (Real.log (X : ℝ)) ^ (1 / 2 : ℝ) := (one_mul _).symm
          _ ≤ ((δ / 12) * (Real.log (X : ℝ)) ^ (1 / 2 : ℝ)) * (Real.log (X : ℝ)) ^ (1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_right h4 (by positivity)
          _ = (δ / 12) * Real.log (X : ℝ) := by rw [mul_assoc, ← hsq]
      have h3 : Real.log 2 ≤ (δ / 2) * Real.log (X : ℝ) := by
        have hx := (le_max_right 1 (2 * Real.log 2 / δ)).trans hX1
        have := (div_le_iff₀ (by positivity : 0 < δ)).mp hx
        linarith
      linarith
    filter_upwards [hY_lower, hloglog, eventually_ge_atTop (3 : ℕ)] with X hYl hll hX3
    have hXpos : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
    have hlogpos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
    have hden_pos : 0 < 2 * (Real.log (X : ℝ)) ^ 3 := by positivity
    calc
      (1 - δ) * Real.log (X : ℝ)
          ≤ Real.log (X : ℝ) - (3 * Real.log (Real.log (X : ℝ)) + Real.log 2) := by linarith
      _ = Real.log ((X : ℝ) / (2 * (Real.log (X : ℝ)) ^ 3)) := by
          rw [Real.log_div hXpos.ne' hden_pos.ne', Real.log_mul (by norm_num) (pow_ne_zero 3 hlogpos.ne'),
            Real.log_pow]
          push_cast; ring
      _ ≤ Real.log (Yfn X : ℝ) := Real.log_le_log (div_pos hXpos hden_pos) hYl
  have hz_lower_rpow : ∀ᶠ X : ℕ in atTop,
      (X : ℝ) ^ ((θ - η - η₁) / 2) / (2 : ℝ) ^ (((R + 5 : ℕ) : ℝ) / 2) ≤ ((zfn X - 1 : ℕ) : ℝ) := by
    filter_upwards [hD_tendsto.eventually_ge_atTop 4, eventually_ge_atTop (1 : ℕ)] with X hD4 hX1
    have hXpos : (0 : ℝ) < X := by exact_mod_cast hX1
    have hD_pos : (0 : ℝ) < Dfn X := by exact_mod_cast (by omega : 0 < Dfn X)
    have hu1 : (1 : ℝ) ≤ ufn X := by
      exact_mod_cast (Nat.le_floor_iff (by positivity)).mpr
        (Real.one_le_rpow (by exact_mod_cast hX1) hη₁.le)
    have hu_pos : (0 : ℝ) < ufn X := by linarith
    have hratio1 : (1 : ℝ) ≤ Qfn X / ((ufn X : ℝ) * (2 : ℝ) ^ (R + 2)) := by
      have : (4 : ℝ) ≤ Dfn X := by exact_mod_cast hD4
      exact (by norm_num : (1 : ℝ) ≤ 4).trans (this.trans (Nat.floor_le (by positivity)))
    have hD_lo : (X : ℝ) ^ (θ - η - η₁) / (2 : ℝ) ^ (R + 3) ≤ (Dfn X : ℝ) := by
      have h1 := half_le_nat_floor hratio1
      have hpow_eq : (X : ℝ) ^ (θ - η) = (X : ℝ) ^ (θ - η - η₁) * (X : ℝ) ^ η₁ := by
        rw [← Real.rpow_add hXpos]; congr 1; ring
      have h2 : (X : ℝ) ^ (θ - η - η₁) / (2 : ℝ) ^ (R + 2) ≤ Qfn X / ((ufn X : ℝ) * (2 : ℝ) ^ (R + 2)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        dsimp only [Qfn]
        rw [hpow_eq]
        have := mul_le_mul_of_nonneg_right (hu_le_rpow X) (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (R + 2))
        nlinarith [Real.rpow_pos_of_pos hXpos (θ - η - η₁)]
      calc
        (X : ℝ) ^ (θ - η - η₁) / (2 : ℝ) ^ (R + 3)
            = ((X : ℝ) ^ (θ - η - η₁) / (2 : ℝ) ^ (R + 2)) / 2 := by rw [pow_succ]; ring
        _ ≤ (Qfn X / ((ufn X : ℝ) * (2 : ℝ) ^ (R + 2))) / 2 := by linarith
        _ ≤ (Dfn X : ℝ) := h1
    have hsqrt_ge2 : (2 : ℝ) ≤ (Dfn X : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow, Real.le_sqrt (by norm_num) hD_pos.le]
      exact_mod_cast hD4
    have hz_ge2 : 2 ≤ zfn X := by exact_mod_cast (hsqrt_ge2.trans (Nat.le_ceil _))
    have hz1 : ((zfn X - 1 : ℕ) : ℝ) = (zfn X : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hz_half : (Dfn X : ℝ) ^ (1 / 2 : ℝ) / 2 ≤ ((zfn X - 1 : ℕ) : ℝ) := by
      rw [hz1]
      have := Nat.le_ceil ((Dfn X : ℝ) ^ (1 / 2 : ℝ))
      linarith
    have hpow_half : (X : ℝ) ^ ((θ - η - η₁) / 2) / (2 : ℝ) ^ (((R + 3 : ℕ) : ℝ) / 2) ≤
        (Dfn X : ℝ) ^ (1 / 2 : ℝ) := by
      have h1 := Real.rpow_le_rpow (by positivity) hD_lo (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [Real.div_rpow (by positivity) (by positivity),
        ← Real.rpow_mul hXpos.le, show (θ - η - η₁) * (1 / 2 : ℝ) = (θ - η - η₁) / 2 by ring,
        ← Real.rpow_natCast (2 : ℝ) (R + 3), ← Real.rpow_mul (by norm_num)] at h1
      simpa only [mul_one_div] using h1
    have h2pow : (2 : ℝ) ^ (((R + 5 : ℕ) : ℝ) / 2) = (2 : ℝ) ^ (((R + 3 : ℕ) : ℝ) / 2) * 2 := by
      have hsum : (((R + 5 : ℕ) : ℝ) / 2) = (((R + 3 : ℕ) : ℝ) / 2) + 1 := by push_cast; ring
      rw [hsum, Real.rpow_add (by norm_num), Real.rpow_one]
    calc
      (X : ℝ) ^ ((θ - η - η₁) / 2) / (2 : ℝ) ^ (((R + 5 : ℕ) : ℝ) / 2)
          = ((X : ℝ) ^ ((θ - η - η₁) / 2) / (2 : ℝ) ^ (((R + 3 : ℕ) : ℝ) / 2)) / 2 := by
            rw [h2pow, div_div]
      _ ≤ (Dfn X : ℝ) ^ (1 / 2 : ℝ) / 2 := by linarith
      _ ≤ ((zfn X - 1 : ℕ) : ℝ) := hz_half
  have hlog_z : ∀ᶠ X : ℕ in atTop,
      ((θ - η - η₁) / 2 - δ) * Real.log (X : ℝ) ≤ Real.log ((zfn X - 1 : ℕ) : ℝ) := by
    let C_z : ℝ := (((R + 5 : ℕ) : ℝ) / 2) * Real.log 2
    filter_upwards [hz_lower_rpow, hlogX_tendsto.eventually_ge_atTop (max 1 (C_z / δ)),
      eventually_ge_atTop (2 : ℕ)] with X hzr hlogX hX2
    have hXpos : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
    have hCz : C_z ≤ δ * Real.log (X : ℝ) := by
      have := (le_max_right 1 (C_z / δ)).trans hlogX
      linarith [(div_le_iff₀ (by positivity : 0 < δ)).mp this]
    have hden : (0 : ℝ) < (2 : ℝ) ^ (((R + 5 : ℕ) : ℝ) / 2) := by positivity
    calc
      ((θ - η - η₁) / 2 - δ) * Real.log (X : ℝ)
          ≤ ((θ - η - η₁) / 2) * Real.log (X : ℝ) - C_z := by linarith
      _ = Real.log ((X : ℝ) ^ ((θ - η - η₁) / 2) / (2 : ℝ) ^ (((R + 5 : ℕ) : ℝ) / 2)) := by
          rw [Real.log_div (Real.rpow_pos_of_pos hXpos _).ne' hden.ne',
            Real.log_rpow hXpos, Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
      _ ≤ Real.log ((zfn X - 1 : ℕ) : ℝ) := Real.log_le_log (div_pos (Real.rpow_pos_of_pos hXpos _) hden) hzr
  have hz_le_Y : ∀ᶠ X : ℕ in atTop, zfn X ≤ Yfn X := by
    filter_upwards [hY_lower, ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp hX_cast).eventually_ge_atTop 7000,
      eventually_ge_atTop (4 : ℕ), hD_tendsto.eventually_ge_atTop 1] with X hYl hX14 hX4 hD1
    have hXpos : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
    have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast (by omega : 1 ≤ X)
    have hu1 : (1 : ℝ) ≤ ufn X := by
      exact_mod_cast (Nat.le_floor_iff (by positivity)).mpr (Real.one_le_rpow hX1 hη₁.le)
    have hD_le_X : (Dfn X : ℝ) ≤ (X : ℝ) ^ (θ - η) := by
      have hfl := Nat.floor_le (show 0 ≤ Qfn X / ((ufn X : ℝ) * (2 : ℝ) ^ (R + 2)) by positivity)
      have hden : (1 : ℝ) ≤ (ufn X : ℝ) * (2 : ℝ) ^ (R + 2) := by
        calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
          _ ≤ (ufn X : ℝ) * (2 : ℝ) ^ (R + 2) := mul_le_mul hu1 (one_le_pow₀ (by norm_num)) (by norm_num) (by positivity)
      exact hfl.trans (div_le_self (Real.rpow_nonneg hXpos.le _) hden)
    have hD_le_X1 : (Dfn X : ℝ) ≤ (X : ℝ) := hD_le_X.trans (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith) |>.trans_eq (Real.rpow_one _))
    have hz_upper : (zfn X : ℝ) ≤ (X : ℝ) ^ (1 / 2 : ℝ) + 1 := by
      have hsq : (Dfn X : ℝ) ^ (1 / 2 : ℝ) ≤ (X : ℝ) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hD_le_X1 (by norm_num)
      have hceil := Nat.ceil_lt_add_one (Real.rpow_nonneg (Nat.cast_nonneg (Dfn X)) (1 / 2 : ℝ))
      linarith
    have hlog_div : Real.log (X : ℝ) ≤ 12 * (X : ℝ) ^ (1 / 12 : ℝ) := by
      have h := Real.log_le_rpow_div hXpos.le (by norm_num : (0 : ℝ) < 1 / 12)
      linarith
    have hX12 : (X : ℝ) ^ (1 / 2 : ℝ) + 1 ≤ 2 * (X : ℝ) ^ (1 / 2 : ℝ) := by
      have : (1 : ℝ) ≤ (X : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow hX1 (by norm_num)
      linarith
    have hXeq : (X : ℝ) = (X : ℝ) ^ (1 / 4 : ℝ) * ((X : ℝ) ^ (1 / 2 : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ)) := by
      rw [← Real.rpow_add hXpos, ← Real.rpow_add hXpos]; norm_num
    have hcube : 2 * (Real.log (X : ℝ)) ^ 3 ≤ 3456 * (X : ℝ) ^ (1 / 4 : ℝ) := by
      have hlogpos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
      calc
        2 * (Real.log (X : ℝ)) ^ 3 ≤ 2 * (12 * (X : ℝ) ^ (1 / 12 : ℝ)) ^ 3 := by gcongr
        _ = 3456 * ((X : ℝ) ^ (1 / 12 : ℝ)) ^ 3 := by ring
        _ = 3456 * (X : ℝ) ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_natCast ((X : ℝ) ^ (1 / 12 : ℝ)) 3, ← Real.rpow_mul hXpos.le]; norm_num
    have hcmp : (zfn X : ℝ) ≤ (X : ℝ) / (2 * (Real.log (X : ℝ)) ^ 3) := by
      refine hz_upper.trans (hX12.trans ?_)
      have hlogpos : 0 < Real.log (X : ℝ) := Real.log_pos (show (1 : ℝ) < X by exact_mod_cast (by omega : 1 < X))
      rw [le_div_iff₀ (by positivity)]
      dsimp only [Function.comp_def] at hX14
      calc
        2 * (X : ℝ) ^ (1 / 2 : ℝ) * (2 * (Real.log (X : ℝ)) ^ 3)
            ≤ 2 * (X : ℝ) ^ (1 / 2 : ℝ) * (3456 * (X : ℝ) ^ (1 / 4 : ℝ)) := by gcongr
        _ = 6912 * ((X : ℝ) ^ (1 / 2 : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ)) := by ring
        _ ≤ (X : ℝ) ^ (1 / 4 : ℝ) * ((X : ℝ) ^ (1 / 2 : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ)) := by
          apply mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = (X : ℝ) := hXeq.symm
    exact_mod_cast hcmp.trans hYl
  have hz0_lt_z : ∀ᶠ X : ℕ in atTop, z₀fn X < zfn X := by
    have hdiff : 0 < (θ - η - η₁) / 2 - η₀ := by
      dsimp [η, η₁]; linarith [hη₀_le, ht_th]
    filter_upwards [hz_lower_rpow,
      ((tendsto_rpow_atTop hdiff).comp hX_cast).eventually_gt_atTop ((2 : ℝ) ^ (((R + 5 : ℕ) : ℝ) / 2)),
      eventually_ge_atTop (1 : ℕ), hz_tendsto.eventually_ge_atTop 2] with X hzr hbig hX1 hz2
    have hXpos : (0 : ℝ) < X := by exact_mod_cast hX1
    have hz0_le : (z₀fn X : ℝ) ≤ (X : ℝ) ^ η₀ := Nat.floor_le (by positivity)
    have hpow_eq : (X : ℝ) ^ ((θ - η - η₁) / 2) =
        (X : ℝ) ^ ((θ - η - η₁) / 2 - η₀) * (X : ℝ) ^ η₀ := by
      rw [← Real.rpow_add hXpos]; congr 1; ring
    have hlt : (X : ℝ) ^ η₀ < ((zfn X - 1 : ℕ) : ℝ) := by
      dsimp only [Function.comp_def] at hbig
      have h1 : (2 : ℝ) ^ (((R + 5 : ℕ) : ℝ) / 2) * (X : ℝ) ^ η₀ < (X : ℝ) ^ ((θ - η - η₁) / 2) := by
        rw [hpow_eq]
        exact mul_lt_mul_of_pos_right hbig (Real.rpow_pos_of_pos hXpos _)
      have h2 := (lt_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (((R + 5 : ℕ) : ℝ) / 2))).mpr
        (by linarith : (X : ℝ) ^ η₀ * (2 : ℝ) ^ (((R + 5 : ℕ) : ℝ) / 2) < (X : ℝ) ^ ((θ - η - η₁) / 2))
      exact h2.trans_le hzr
    have hz1 : ((zfn X - 1 : ℕ) : ℝ) = (zfn X : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have : (z₀fn X : ℝ) < (zfn X : ℝ) := by linarith
    exact_mod_cast this
  have hRosser2 : ∀ᶠ X : ℕ in atTop, ∀ P : Finset ℕ,
      (∀ p ∈ P, p.Prime ∧ 2 < p) → (∀ p ∈ P, p < zfn X) →
      oddTotientMass (Dfn X) (rosserArithmeticWeight P (Dfn X) true) ≤
        rosserDensityProduct P * (Real.exp γ + ε_R) := by
    filter_upwards [hD_tendsto.eventually (Bfi1986WfTransfer.rosser_upper_density_two ht_pos)] with X hD P hPr hcut
    exact hD P hPr hcut
  have hEuler_lim : ∀ᶠ X : ℕ in atTop,
      Real.log ((zfn X - 1 : ℕ) : ℝ) * goldbachEulerProduct (zfn X - 1) ≤
        (1 + δ) * (2 * Real.exp (-γ) * twinConstant) := by
    have hzm : Tendsto (fun X : ℕ => zfn X - 1) atTop atTop :=
      tendsto_atTop.2 (fun B => (hz_tendsto.eventually_ge_atTop (B + 1)).mono (fun X hX => by omega))
    have hlim := (Dyadic2k.RI.goldbachEulerProduct_log_tendsto.comp hzm).eventually
      (eventually_lt_nhds (show 2 * Real.exp (-γ) * twinConstant < (1 + δ) * (2 * Real.exp (-γ) * twinConstant) by
        have hpos : 0 < 2 * Real.exp (-γ) * twinConstant :=
          mul_pos (mul_pos (by norm_num) (Real.exp_pos _)) twinConstant_pos
        nlinarith))
    exact hlim.mono (fun X hX => le_of_lt hX)
  have hErr_small : ∀ᶠ X : ℕ in atTop,
      (X : ℝ) / (Real.log (X : ℝ)) ^ 3 +
        (C_poly * C_eq * (X : ℝ) / (Real.log (X : ℝ)) ^ 4 +
          (X : ℝ) ^ (θ - η) * (3 * Real.log (X : ℝ)) ^ 3) / ((1 - δ) * Real.log (X : ℝ)) ≤
        (ε / 2) * 2 * twinConstant * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
    let target := (ε / 2) * 2 * twinConstant
    have htarget : 0 < target := mul_pos (mul_pos (by linarith) (by norm_num)) twinConstant_pos
    have hlog1 : ∀ᶠ X : ℕ in atTop, 1 / Real.log (X : ℝ) ≤ target / 3 :=
      (tendsto_const_nhds.div_atTop hlogX_tendsto).eventually (eventually_le_nhds (by positivity : (0 : ℝ) < target / 3))
    have hlog2 : ∀ᶠ X : ℕ in atTop, C_poly * C_eq / ((1 - δ) * (Real.log (X : ℝ)) ^ 3) ≤ target / 3 := by
      have hpow3 : Tendsto (fun X : ℕ => (1 - δ) * (Real.log (X : ℝ)) ^ 3) atTop atTop :=
        (tendsto_pow_atTop (by norm_num : 3 ≠ 0) |>.comp hlogX_tendsto).const_mul_atTop (by dsimp [δ]; linarith)
      exact (tendsto_const_nhds.div_atTop hpow3).eventually (eventually_le_nhds (by positivity : (0 : ℝ) < target / 3))
    have hpow3_neg : ∀ᶠ X : ℕ in atTop,
        27 * (X : ℝ) ^ (θ - η - 1) * (Real.log (X : ℝ)) ^ 4 / (1 - δ) ≤ target / 3 := by
      let c_e : ℝ := η / 8
      have hce : 0 < c_e := by dsimp [c_e]; linarith
      have hpow_neg : Tendsto (fun X : ℕ => (27 * (8 / η) ^ 4 / (1 - δ)) * (X : ℝ) ^ (-(η / 2))) atTop (𝓝 0) := by
        simpa using (tendsto_rpow_neg_atTop (by linarith : 0 < η / 2) |>.comp hX_cast).const_mul
          (27 * (8 / η) ^ 4 / (1 - δ))
      filter_upwards [hpow_neg.eventually (eventually_le_nhds (by positivity : (0 : ℝ) < target / 3)),
        eventually_ge_atTop (2 : ℕ)] with X hX hX2
      have hXpos : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
      have hlogpos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
      have hlog_le : Real.log (X : ℝ) ≤ (8 / η) * (X : ℝ) ^ c_e := by
        have h := Real.log_le_rpow_div hXpos.le hce
        calc Real.log (X : ℝ) ≤ (X : ℝ) ^ c_e / c_e := h
          _ = (8 / η) * (X : ℝ) ^ c_e := by dsimp [c_e]; ring
      have hlog4 : (Real.log (X : ℝ)) ^ 4 ≤ (8 / η) ^ 4 * (X : ℝ) ^ (η / 2) := by
        calc
          (Real.log (X : ℝ)) ^ 4 ≤ ((8 / η) * (X : ℝ) ^ c_e) ^ 4 := pow_le_pow_left₀ hlogpos.le hlog_le 4
          _ = (8 / η) ^ 4 * ((X : ℝ) ^ c_e) ^ 4 := by ring
          _ = (8 / η) ^ 4 * (X : ℝ) ^ (η / 2) := by
            rw [← Real.rpow_natCast ((X : ℝ) ^ c_e) 4, ← Real.rpow_mul hXpos.le]
            congr 2; dsimp [c_e]; ring
      have hprod : (X : ℝ) ^ (θ - η - 1) * (X : ℝ) ^ (η / 2) ≤ (X : ℝ) ^ (-(η / 2)) := by
        rw [← Real.rpow_add hXpos]
        exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ X)) (by linarith)
      have h1d : 0 < 1 - δ := by dsimp [δ]; linarith
      calc
        27 * (X : ℝ) ^ (θ - η - 1) * (Real.log (X : ℝ)) ^ 4 / (1 - δ)
            ≤ 27 * (X : ℝ) ^ (θ - η - 1) * ((8 / η) ^ 4 * (X : ℝ) ^ (η / 2)) / (1 - δ) := by
              gcongr
        _ = (27 * (8 / η) ^ 4 / (1 - δ)) * ((X : ℝ) ^ (θ - η - 1) * (X : ℝ) ^ (η / 2)) := by ring
        _ ≤ (27 * (8 / η) ^ 4 / (1 - δ)) * (X : ℝ) ^ (-(η / 2)) := by gcongr
        _ ≤ target / 3 := hX
    filter_upwards [hlog1, hlog2, hpow3_neg, eventually_ge_atTop (3 : ℕ)] with X h1 h2 h3 hX3
    have hXpos : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
    have hlogpos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
    have h1d : 0 < 1 - δ := by dsimp [δ]; linarith
    have hpow_sub : (X : ℝ) ^ (θ - η) = (X : ℝ) * (X : ℝ) ^ (θ - η - 1) := by
      have h1 : (X : ℝ) = (X : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      calc (X : ℝ) ^ (θ - η) = (X : ℝ) ^ (1 + (θ - η - 1)) := by congr 1; ring
        _ = (X : ℝ) ^ (1 : ℝ) * (X : ℝ) ^ (θ - η - 1) := Real.rpow_add hXpos _ _
        _ = (X : ℝ) * (X : ℝ) ^ (θ - η - 1) := by rw [Real.rpow_one]
    have hsum :
        1 / Real.log (X : ℝ) + C_poly * C_eq / ((1 - δ) * (Real.log (X : ℝ)) ^ 3) +
          27 * (X : ℝ) ^ (θ - η - 1) * (Real.log (X : ℝ)) ^ 4 / (1 - δ) ≤ target := by linarith
    have hmul := mul_le_mul_of_nonneg_right hsum (div_nonneg hXpos.le (sq_nonneg (Real.log (X : ℝ))))
    calc
      (X : ℝ) / (Real.log (X : ℝ)) ^ 3 +
          (C_poly * C_eq * (X : ℝ) / (Real.log (X : ℝ)) ^ 4 +
            (X : ℝ) ^ (θ - η) * (3 * Real.log (X : ℝ)) ^ 3) / ((1 - δ) * Real.log (X : ℝ))
          = (1 / Real.log (X : ℝ) + C_poly * C_eq / ((1 - δ) * (Real.log (X : ℝ)) ^ 3) +
              27 * (X : ℝ) ^ (θ - η - 1) * (Real.log (X : ℝ)) ^ 4 / (1 - δ)) *
              ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) := by
            rw [hpow_sub]
            field_simp [hlogpos.ne', h1d.ne']
            ring
      _ ≤ target * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) := hmul
      _ = target * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by ring
  have hev : ∀ᶠ X : ℕ in atTop,
      (((Finset.Icc 2 X).filter (fun p : ℕ => Nat.Prime p ∧ Nat.Prime (p + 2 * h))).card : ℝ) ≤
        (((2 : ℝ) / θ) + ε) * 2 *
          (∏ p ∈ (Finset.Icc 3 X).filter Nat.Prime, (1 - 1 / (((p : ℝ) - 1) ^ 2))) *
          (∏ p ∈ (Finset.Icc 3 (2 * h)).filter (fun p : ℕ => Nat.Prime p ∧ (p ∣ h)),
            (((p : ℝ) - 1) / ((p : ℝ) - 2))) *
          (X : ℝ) / ((Real.log (X : ℝ)) ^ 2) := by
    filter_upwards [eventually_ge_atTop (max 16 (R + 5)),
      hQ_tendsto.eventually_ge_atTop 1,
      hD_tendsto.eventually_ge_atTop 2,
      hz_tendsto.eventually_ge_atTop (2 * h + 1),
      hz0_tendsto.eventually_ge_atTop 2,
      hY_tendsto.eventually_ge_atTop 3,
      hY_lower,
      hlog_Y,
      hlog_z,
      hz_le_Y,
      hz0_lt_z,
      hRosser2,
      hEuler_lim,
      Bfi1986WfTransfer.tendsto_psi_le δ ht_pos,
      hErr_small] with
        X hX_min hQ1 hD2 hz_h hz0_2 hY3 hYl hlogY hlogz hzY hz0z hRos hEul hPsi hErr
    have hX16 : 16 ≤ X := (le_max_left 16 (R + 5)).trans hX_min
    have hXR : R + 5 ≤ X := (le_max_right 16 (R + 5)).trans hX_min
    have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast (by omega : 1 ≤ X)
    have hXpos : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
    have hlogX_ge1 : (1 : ℝ) ≤ Real.log (X : ℝ) := by
      have h3 : Real.exp 1 ≤ (X : ℝ) :=
        (Real.exp_one_lt_d9.trans (by norm_num : (2.7182818286 : ℝ) < 16)).le.trans (by exact_mod_cast hX16)
      simpa using Real.log_le_log (Real.exp_pos 1) h3
    have hlogX_pos : 0 < Real.log (X : ℝ) := by linarith
    have hQX : Qfn X ≤ (X : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)).trans_eq (Real.rpow_one _)
    have hu1 : 1 ≤ ufn X :=
      (Nat.le_floor_iff (by positivity)).mpr (Real.one_le_rpow hX1 hη₁.le)
    have hu2 : (ufn X : ℝ) ^ 2 ≤ Qfn X := by
      have h1 : (ufn X : ℝ) ^ 2 ≤ ((X : ℝ) ^ η₁) ^ 2 := pow_le_pow_left₀ (by positivity) (hu_le_rpow X) 2
      have h2 : ((X : ℝ) ^ η₁) ^ 2 = (X : ℝ) ^ (2 * η₁) := by
        rw [← Real.rpow_natCast ((X : ℝ) ^ η₁) 2, ← Real.rpow_mul hXpos.le]; push_cast; ring
      have h3 : (X : ℝ) ^ (2 * η₁) ≤ Qfn X :=
        Real.rpow_le_rpow_of_exponent_le hX1 (by dsimp [η, η₁]; linarith)
      exact h1.trans (h2 ▸ h3)
    have hlevel : (ufn X : ℝ) * (2 : ℝ) ^ (R + 2) * (Dfn X : ℝ) ≤ Qfn X := by
      have hfl := Nat.floor_le (show 0 ≤ Qfn X / ((ufn X : ℝ) * (2 : ℝ) ^ (R + 2)) by positivity)
      have hden_pos : 0 < (ufn X : ℝ) * (2 : ℝ) ^ (R + 2) := by positivity
      calc
        (ufn X : ℝ) * (2 : ℝ) ^ (R + 2) * (Dfn X : ℝ)
            ≤ (ufn X : ℝ) * (2 : ℝ) ^ (R + 2) * (Qfn X / ((ufn X : ℝ) * (2 : ℝ) ^ (R + 2))) :=
          mul_le_mul_of_nonneg_left hfl hden_pos.le
        _ = Qfn X := mul_div_cancel₀ _ hden_pos.ne'
    have hDuQ : (ufn X : ℝ) * (Dfn X : ℝ) ≤ Qfn X := by
      calc
        (ufn X : ℝ) * (Dfn X : ℝ) ≤ (ufn X : ℝ) * (2 : ℝ) ^ (R + 2) * (Dfn X : ℝ) := by
          have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (R + 2) := one_le_pow₀ (by norm_num)
          nlinarith [show (0 : ℝ) ≤ (ufn X : ℝ) * (Dfn X : ℝ) by positivity]
        _ ≤ Qfn X := hlevel
    have huD_floor : ufn X * Dfn X ≤ ⌊Qfn X⌋₊ :=
      (Nat.le_floor_iff (by positivity)).mpr (by exact_mod_cast hDuQ)
    have hD_le_X : Dfn X ≤ X := by
      have : (Dfn X : ℝ) ≤ (X : ℝ) := by
        calc (Dfn X : ℝ) ≤ (ufn X : ℝ) * (Dfn X : ℝ) := by
              have : (1 : ℝ) ≤ (ufn X : ℝ) := by exact_mod_cast hu1
              nlinarith [show (0 : ℝ) ≤ (Dfn X : ℝ) by positivity]
          _ ≤ Qfn X := hDuQ
          _ ≤ (X : ℝ) := hQX
      exact_mod_cast this
    have hz_bound : z₀fn X ^ M_brun ≤ ufn X := by
      have h1 : (z₀fn X : ℝ) ^ M_brun ≤ ((X : ℝ) ^ η₀) ^ M_brun :=
        pow_le_pow_left₀ (by positivity) (Nat.floor_le (by positivity)) M_brun
      have h2 : ((X : ℝ) ^ η₀) ^ M_brun = (X : ℝ) ^ η₁ := by
        rw [← Real.rpow_natCast ((X : ℝ) ^ η₀) M_brun, ← Real.rpow_mul hXpos.le]
        congr 1; dsimp [η₀]; field_simp [hM_posR.ne']
      exact (Nat.le_floor_iff (by positivity)).mpr (by exact_mod_cast h1.trans_eq h2)
    obtain ⟨sU, hsUsupp, hsU1, hsUP, hsUpt, hsUmass, hsU0⟩ := hBrun (z₀fn X) (ufn X) hz0_2 hz_bound
    let P_small := (oddPrimesUpTo (z₀fn X)).filter (fun p => ¬ p ∣ h)
    let P_large := ((oddPrimesUpTo (zfn X - 1)) \ oddPrimesUpTo (z₀fn X)).filter (fun p => ¬ p ∣ h)
    let P_all := (oddPrimesUpTo (zfn X - 1)).filter (fun p => ¬ p ∣ h)
    have hDisj : Disjoint P_small P_large := by
      rw [disjoint_left]
      intro p hp1 hp2
      exact (mem_sdiff.mp (mem_filter.mp hp2).1).2 (mem_filter.mp hp1).1
    have hSub_small : oddPrimesUpTo (z₀fn X) ⊆ oddPrimesUpTo (zfn X - 1) := by
      intro p hp
      obtain ⟨hr, hpr⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨mem_range.mpr (by have := mem_range.mp hr; omega), hpr⟩
    have hUnion : P_small ∪ P_large = P_all := by
      ext p
      simp only [P_small, P_large, P_all, mem_union, mem_filter, Finset.mem_sdiff]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨⟨h1, _⟩, h2⟩)
        · exact ⟨hSub_small h1, h2⟩
        · exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        by_cases hs : p ∈ oddPrimesUpTo (z₀fn X)
        · exact Or.inl ⟨hs, h2⟩
        · exact Or.inr ⟨⟨h1, hs⟩, h2⟩
    have hPlarge_mem : ∀ p ∈ P_large, p.Prime ∧ (X : ℝ) ^ η₀ ≤ (p : ℝ) ∧ p ≤ X := by
      intro p hp
      have h1 := mem_sdiff.mp (mem_filter.mp hp).1
      have hpr := (mem_filter.mp h1.1).2.1
      have hodd := (mem_filter.mp h1.1).2.2
      have hlt : p < zfn X := by
        have := mem_range.mp (mem_filter.mp h1.1).1
        omega
      have hgt : z₀fn X < p := by
        by_contra! hle
        exact h1.2 (mem_filter.mpr ⟨mem_range.mpr (by omega), hpr, hodd⟩)
      have hp_rpow : (X : ℝ) ^ η₀ ≤ (p : ℝ) := by
        have hfl := Nat.lt_floor_add_one ((X : ℝ) ^ η₀)
        have hle : z₀fn X + 1 ≤ p := hgt
        have hle' : (z₀fn X : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hle
        linarith
      have hpX : p ≤ X := by
        have hY_le_X : Yfn X ≤ X := by
          refine Nat.floor_le_of_le ?_
          exact div_le_self hXpos.le (by nlinarith [hlogX_ge1, sq_nonneg (Real.log (X : ℝ))])
        omega
      exact ⟨hpr, hp_rpow, hpX⟩
    have hPlarge_2 : ∀ p ∈ P_large, p.Prime ∧ 2 < p := by
      intro p hp
      have h1 := (mem_sdiff.mp (mem_filter.mp hp).1).1
      have hpr := (mem_filter.mp h1).2.1
      have hodd := (mem_filter.mp h1).2.2
      have := hpr.two_le
      rcases hpr.eq_two_or_odd with h2 | _
      · exact ((by decide : ¬ Odd (2 : ℕ)) (h2 ▸ hodd)).elim
      · exact ⟨hpr, by omega⟩
    have hPlarge_cut : ∀ p ∈ P_large, p < zfn X := by
      intro p hp
      have h1 := (mem_sdiff.mp (mem_filter.mp hp).1).1
      have := mem_range.mp (mem_filter.mp h1).1
      omega
    have hPlarge_D : ∀ p ∈ P_large, p < Dfn X := by
      intro p hp
      have h1 := hPlarge_cut p hp
      have hD_le : zfn X ≤ Dfn X := by
        have hsq : (Dfn X : ℝ) ^ (1 / 2 : ℝ) ≤ (Dfn X : ℝ) := by
          have : (1 : ℝ) ≤ Dfn X := by exact_mod_cast (by omega : 1 ≤ Dfn X)
          calc (Dfn X : ℝ) ^ (1 / 2 : ℝ) ≤ (Dfn X : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le this (by norm_num)
            _ = (Dfn X : ℝ) := Real.rpow_one _
        exact Nat.ceil_le.mpr hsq
      omega
    let Rwt := rosserArithmeticWeight P_large (Dfn X) true
    let W_tot := presievedUpper sU Rwt
    have hRwt_P : HasPrimeSupport P_large Rwt :=
      fun n hn => (rosserArithmeticWeight_support P_large (Dfn X) true
        (fun p hp => ⟨(hPlarge_2 p hp).1, Nat.odd_iff.mpr ((hPlarge_2 p hp).1.eq_two_or_odd.resolve_left (by have := (hPlarge_2 p hp).2; omega))⟩) hn).2.2.2
    have hRwt_supp : ∀ n, ¬ (Odd n ∧ n ≤ Dfn X) → Rwt n = 0 := by
      intro n hn
      by_contra hnz
      have hs := rosserArithmeticWeight_support P_large (Dfn X) true
        (fun p hp => ⟨(hPlarge_2 p hp).1, Nat.odd_iff.mpr ((hPlarge_2 p hp).1.eq_two_or_odd.resolve_left (by have := (hPlarge_2 p hp).2; omega))⟩) hnz
      exact hn ⟨hs.2.1, hs.2.2.1.le⟩
    have hWtot_supp : ∀ n, ¬ (Odd n ∧ n ≤ ⌊Qfn X⌋₊) → W_tot n = 0 :=
      oddSupport_convolution huD_floor hsUsupp hRwt_supp
    have hWtot_P : HasPrimeSupport P_all W_tot := by
      intro n hn p hp
      rw [← hUnion]
      change (sU * Rwt) n ≠ 0 at hn
      rw [convolution_apply] at hn
      obtain ⟨d, hd, hprod⟩ := exists_ne_zero_of_sum_ne_zero hn
      have hdm := (Nat.mem_divisors.mp hd).1
      have hn0 : n ≠ 0 := (Nat.mem_divisors.mp hd).2
      have hmul : d * (n / d) = n := Nat.mul_div_cancel' hdm
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hpn : p ∣ n := Nat.dvd_of_mem_primeFactors hp
      rw [← hmul] at hpn
      rcases hpr.dvd_mul.mp hpn with hpd | hpn'
      · exact mem_union_left _ (hsUP d (left_ne_zero_of_mul hprod)
          (Nat.mem_primeFactors.mpr ⟨hpr, hpd, by rintro rfl; simp at hprod⟩))
      · exact mem_union_right _ (hRwt_P (n / d) (right_ne_zero_of_mul hprod)
          (Nat.mem_primeFactors.mpr ⟨hpr, hpn', by intro h0; simp [h0] at hprod⟩))
    have hWtot_cop : ∀ n, W_tot n ≠ 0 → Nat.Coprime n (2 * h) := by
      intro n hn
      apply Nat.coprime_of_dvd
      intro p hp hpn hp2h
      have hmem := hWtot_P n hn (Nat.mem_primeFactors.mpr ⟨hp, hpn, by rintro rfl; simp at hn⟩)
      obtain ⟨h1, h2⟩ := mem_filter.mp hmem
      have hpodd := (mem_filter.mp h1).2.2
      rcases hp.dvd_mul.mp hp2h with hp2 | hph
      · have : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp2
        exact (by decide : ¬ Odd (2 : ℕ)) (this ▸ hpodd)
      · exact h2 hph
    have hWtot_abs1 : ∀ n, |W_tot n| ≤ 1 := fun n => by
      simpa [W_tot, presievedUpper] using
        Bfi1986WfTransfer.abs_convolution_le_bound_of_disjoint hDisj hsUP hRwt_P
          zero_le_one zero_le_one hsU1 (rosserArithmeticWeight_abs_le_one _ _ _) n
    have hWtot_pt : ∀ m, m ≠ 0 → sieveSetIndicator P_all m ≤ divisorSum W_tot m := by
      intro m hm
      have hl := (rosser_divisor_sum_sandwich P_large (Dfn X) hm
        (fun p hp => (hPlarge_2 p hp).1) hPlarge_D (by omega)).2
      have h0_supp : ∀ S : Finset ℕ, HasPrimeSupport S (0 : ArithmeticFunction ℝ) :=
        fun _ _ hn => (hn rfl).elim
      have h0_le : ∀ S : Finset ℕ, divisorSum (0 : ArithmeticFunction ℝ) m ≤ sieveSetIndicator S m := by
        intro S
        simp only [divisorSum, zero_apply, sum_const_zero]
        unfold sieveSetIndicator; split_ifs <;> norm_num
      rw [← hUnion]
      exact (presievedRosser_pointwise hDisj 0 sU 0 Rwt (h0_supp _) hsUP (h0_supp _) hRwt_P hm
        ⟨h0_le _, hsUpt m hm⟩ ⟨h0_le _, hl⟩).2
    -- Main term totient mass bound
    have hMass_eq : oddTotientMass ⌊Qfn X⌋₊ W_tot =
        oddTotientMass (ufn X) sU * oddTotientMass (Dfn X) Rwt :=
      oddTotientMass_convolution huD_floor hsUsupp hRwt_supp
        (fun _ _ => coprime_of_disjoint_prime_support hDisj hsUP hRwt_P)
    have hRwt_mass := hRos P_large hPlarge_2 hPlarge_cut
    have hV_nn : ∀ S : Finset ℕ, (∀ p ∈ S, 2 < p) → 0 ≤ rosserDensityProduct S := by
      intro S hS
      unfold rosserDensityProduct
      apply Finset.prod_nonneg
      intro p hp
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by have := hS p hp; omega : 2 ≤ p)
      have hle : 1 / ((p : ℝ) - 1) ≤ 1 := by
        simpa using one_div_le_one_div_of_le (by positivity : (0 : ℝ) < 1) (by linarith : (1 : ℝ) ≤ (p : ℝ) - 1)
      linarith
    have hV_small0 : 0 ≤ rosserDensityProduct P_small :=
      hV_nn _ (fun p hp => by
        have h := (mem_filter.mp (mem_filter.mp hp).1).2
        have := h.1.two_le
        rcases h.1.eq_two_or_odd with h2 | _
        · exact ((by decide : ¬ Odd (2 : ℕ)) (h2 ▸ h.2)).elim
        · omega)
    have hV_large0 : 0 ≤ rosserDensityProduct P_large :=
      hV_nn _ (fun p hp => (hPlarge_2 p hp).2)
    have hV_prod : rosserDensityProduct P_small * rosserDensityProduct P_large =
        rosserDensityProduct P_all := by
      unfold rosserDensityProduct
      rw [← hUnion, prod_union hDisj]
    have hMass_ub : oddTotientMass ⌊Qfn X⌋₊ W_tot ≤
        rosserDensityProduct P_all * Real.exp e * (Real.exp γ + ε_R) := by
      rw [hMass_eq]
      calc
        oddTotientMass (ufn X) sU * oddTotientMass (Dfn X) Rwt
            ≤ oddTotientMass (ufn X) sU * (rosserDensityProduct P_large * (Real.exp γ + ε_R)) :=
              mul_le_mul_of_nonneg_left hRwt_mass hsU0
        _ ≤ (rosserDensityProduct P_small * Real.exp e) *
              (rosserDensityProduct P_large * (Real.exp γ + ε_R)) :=
              mul_le_mul_of_nonneg_right hsUmass (mul_nonneg hV_large0 (by positivity))
        _ = rosserDensityProduct P_all * Real.exp e * (Real.exp γ + ε_R) := by
              rw [← hV_prod]; ring
    let Qset := (Finset.Icc 1 ⌊Qfn X⌋₊).filter (fun q : ℕ => Nat.Coprime q (2 * h))
    have hRem_wf :=
      Bfi1986WfTransfer.rosser_remainder_bound_from_wf (θ := θ) (η₁ := η₁) hh hη₀ (le_refl R) C_eq hCeq X
        (by omega) hXR (Qfn X) hQ1 hQX (ufn X) (Dfn X) hD2 hD_le_X hu1 hu2 hlevel
        P_small P_large hDisj hPlarge_mem sU hsUsupp hsU1 hsUP
        (fun lam h1 h2 => by convert H_wf_at (X : ℝ) (Qfn X) lam (by exact_mod_cast (by omega : 4 ≤ X)) hQ1 le_rfl h1 h2)
    have hRem : |∑ q ∈ Qset, W_tot q *
        ((∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => q ∣ n + 2 * h),
            ArithmeticFunction.vonMangoldt n) -
         (1 / (Nat.totient q : ℝ)) *
           (∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => Nat.Coprime n q),
             ArithmeticFunction.vonMangoldt n))| ≤
        C_poly * C_eq * (X : ℝ) / (Real.log (X : ℝ)) ^ 4 := by
      exact hRem_wf.trans_eq (by dsimp only [C_poly]; ring)
    -- Connect S_pairs to vonMangoldt-weighted sifted sum
    let S_pairs := (Finset.Icc 2 X).filter (fun p : ℕ => Nat.Prime p ∧ Nat.Prime (p + 2 * h))
    let S_lo := S_pairs.filter (fun p => p ≤ Yfn X)
    let S_hi := S_pairs.filter (fun p => ¬ p ≤ Yfn X)
    have hS_split : (S_pairs.card : ℝ) = (S_lo.card : ℝ) + (S_hi.card : ℝ) := by
      exact_mod_cast (Finset.card_filter_add_card_filter_not (s := S_pairs) (fun p => p ≤ Yfn X)).symm
    have hSlo_le : (S_lo.card : ℝ) ≤ (X : ℝ) / (Real.log (X : ℝ)) ^ 3 := by
      have hsub : S_lo ⊆ Finset.Icc 1 (Yfn X) := by
        intro p hp
        have hp' := mem_filter.mp hp
        have hpI := mem_Icc.mp (mem_filter.mp hp'.1).1
        exact mem_Icc.mpr ⟨by omega, hp'.2⟩
      have hcard : S_lo.card ≤ Yfn X := (card_le_card hsub).trans (by simp [Nat.card_Icc])
      exact (Nat.cast_le.mpr hcard).trans (Nat.floor_le (by positivity))
    have hShi_mul : (S_hi.card : ℝ) * Real.log (Yfn X : ℝ) ≤
        ∑ n ∈ Finset.Icc 1 X, ArithmeticFunction.vonMangoldt n * divisorSum W_tot (n + 2 * h) := by
      have hShi_sub : S_hi ⊆ Finset.Icc 1 X := by
        intro p hp
        have hpI := mem_Icc.mp (mem_filter.mp (mem_filter.mp hp).1).1
        exact mem_Icc.mpr ⟨by omega, hpI.2⟩
      have hterm : ∀ p ∈ S_hi,
          Real.log (Yfn X : ℝ) ≤ ArithmeticFunction.vonMangoldt p * divisorSum W_tot (p + 2 * h) := by
        intro p hp
        obtain ⟨hpP, hnotle⟩ := mem_filter.mp hp
        obtain ⟨_, hp_pr, hp2h_pr⟩ := mem_filter.mp hpP
        have hYp : Yfn X < p := Nat.lt_of_not_ge hnotle
        have hlogp : Real.log (Yfn X : ℝ) ≤ ArithmeticFunction.vonMangoldt p := by
          rw [ArithmeticFunction.vonMangoldt_apply_prime hp_pr]
          exact Real.log_le_log (by exact_mod_cast (by omega : 0 < Yfn X)) (by exact_mod_cast hYp.le)
        have hind1 : sieveSetIndicator P_all (p + 2 * h) = 1 := by
          unfold sieveSetIndicator
          rw [ite_eq_left]
          intro q hq hdvd
          have hq_mem := mem_filter.mp (mem_filter.mp hq).1
          have hq_pr := hq_mem.2.1
          have hq_lt : q < zfn X := by have := mem_range.mp hq_mem.1; omega
          have hq_lt_p2h : q < p + 2 * h := by omega
          have heq : q = p + 2 * h := (hp2h_pr.eq_one_or_self_of_dvd q hdvd).resolve_left hq_pr.ne_one
          omega
        have hle_wt : (1 : ℝ) ≤ divisorSum W_tot (p + 2 * h) := by
          rw [← hind1]
          exact hWtot_pt (p + 2 * h) (by omega)
        calc
          Real.log (Yfn X : ℝ) = Real.log (Yfn X : ℝ) * 1 := (mul_one _).symm
          _ ≤ ArithmeticFunction.vonMangoldt p * divisorSum W_tot (p + 2 * h) :=
            mul_le_mul hlogp hle_wt zero_le_one (ArithmeticFunction.vonMangoldt_nonneg)
      have hall_nn : ∀ n ∈ Finset.Icc 1 X,
          0 ≤ ArithmeticFunction.vonMangoldt n * divisorSum W_tot (n + 2 * h) := by
        intro n hn
        have hn0 : n + 2 * h ≠ 0 := by omega
        have hs0 : 0 ≤ sieveSetIndicator P_all (n + 2 * h) := by
          unfold sieveSetIndicator; split_ifs <;> norm_num
        exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (hs0.trans (hWtot_pt _ hn0))
      calc
        (S_hi.card : ℝ) * Real.log (Yfn X : ℝ) = ∑ _p ∈ S_hi, Real.log (Yfn X : ℝ) := by
          simp [sum_const, nsmul_eq_mul]
        _ ≤ ∑ p ∈ S_hi, ArithmeticFunction.vonMangoldt p * divisorSum W_tot (p + 2 * h) :=
          sum_le_sum hterm
        _ ≤ ∑ n ∈ Finset.Icc 1 X, ArithmeticFunction.vonMangoldt n * divisorSum W_tot (n + 2 * h) :=
          sum_le_sum_of_subset_of_nonneg hShi_sub (fun n hn _ => hall_nn n hn)
    have hSwap :
        (∑ n ∈ Finset.Icc 1 X, ArithmeticFunction.vonMangoldt n * divisorSum W_tot (n + 2 * h)) =
          ∑ q ∈ Qset, W_tot q * ∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => q ∣ n + 2 * h),
            ArithmeticFunction.vonMangoldt n := by
      calc
        _ = ∑ n ∈ Finset.Icc 1 X, ∑ q ∈ (n + 2 * h).divisors,
              W_tot q * ArithmeticFunction.vonMangoldt n := by
            apply sum_congr rfl
            intro n _
            unfold divisorSum
            rw [mul_comm, sum_mul]
        _ = ∑ n ∈ Finset.Icc 1 X, ∑ q ∈ Qset,
              (if q ∣ n + 2 * h then W_tot q * ArithmeticFunction.vonMangoldt n else 0) := by
            apply sum_congr rfl
            intro n hn
            have hn2h : n + 2 * h ≠ 0 := by omega
            have h1 : (∑ q ∈ (n + 2 * h).divisors ∩ Qset, W_tot q * ArithmeticFunction.vonMangoldt n) =
                ∑ q ∈ (n + 2 * h).divisors, W_tot q * ArithmeticFunction.vonMangoldt n := by
              apply sum_subset inter_subset_left
              intro q hq hnot
              by_cases hWq : W_tot q = 0
              · simp [hWq]
              · exfalso
                apply hnot
                refine mem_inter.mpr ⟨hq, mem_filter.mpr ⟨mem_Icc.mpr ⟨?_, ?_⟩, hWtot_cop q hWq⟩⟩
                · by_contra! hle
                  have : q = 0 := by omega
                  subst q
                  exact hWq (hWtot_supp 0 (by simp))
                · by_contra! hgt
                  exact hWq (hWtot_supp q (fun hh => by omega))
            have h2 : (∑ q ∈ (n + 2 * h).divisors ∩ Qset, W_tot q * ArithmeticFunction.vonMangoldt n) =
                ∑ q ∈ Qset, if q ∣ n + 2 * h then W_tot q * ArithmeticFunction.vonMangoldt n else 0 := by
              rw [← sum_filter]
              apply sum_congr _ (fun _ _ => rfl)
              ext q
              simp only [mem_inter, Nat.mem_divisors, mem_filter]
              tauto
            exact h1.symm.trans h2
        _ = ∑ q ∈ Qset, ∑ n ∈ Finset.Icc 1 X,
              (if q ∣ n + 2 * h then W_tot q * ArithmeticFunction.vonMangoldt n else 0) := sum_comm
        _ = _ := by
            apply sum_congr rfl
            intro q _
            rw [← sum_filter, mul_sum]
    have hQset_tot : (∑ q ∈ Qset, W_tot q / (Nat.totient q : ℝ)) = oddTotientMass ⌊Qfn X⌋₊ W_tot := by
      unfold oddTotientMass oddModuli
      have hsub : Qset ⊆ (Finset.Icc 1 ⌊Qfn X⌋₊).filter Odd := by
        intro q hq
        obtain ⟨hqI, hcop⟩ := mem_filter.mp hq
        refine mem_filter.mpr ⟨hqI, ?_⟩
        rw [← Nat.not_even_iff_odd]
        intro hev
        have h2q : 2 ∣ q := even_iff_two_dvd.mp hev
        have h2h : 2 ∣ 2 * h := dvd_mul_right 2 h
        have h21 : 2 ∣ 1 := Nat.dvd_trans (Nat.dvd_gcd h2q h2h) (by rw [hcop])
        omega
      apply sum_subset hsub
      intro q hq hnot
      have hWq : W_tot q = 0 := by
        by_contra hnz
        exact hnot (mem_filter.mpr ⟨(mem_filter.mp hq).1, hWtot_cop q hnz⟩)
      simp [hWq]
    have hQ_le_X : ⌊Qfn X⌋₊ ≤ X := by exact_mod_cast (Nat.floor_le (by positivity)).trans hQX
    have hnatlog_le : (Nat.log 2 X : ℝ) ^ 2 * Real.log (X : ℝ) ≤ (3 * Real.log (X : ℝ)) ^ 3 := by
      have hpow2 : (2 : ℝ) ^ Nat.log 2 X ≤ (X : ℝ) :=
        by exact_mod_cast Nat.pow_log_le_self 2 (by omega : X ≠ 0)
      have hlog2 : (Nat.log 2 X : ℝ) * Real.log 2 ≤ Real.log (X : ℝ) := by
        rw [← Real.log_pow]
        exact Real.log_le_log (by positivity) hpow2
      have h12 : (1 : ℝ) / 2 ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
      have hnl : (Nat.log 2 X : ℝ) ≤ 2 * Real.log (X : ℝ) := by nlinarith
      calc
        (Nat.log 2 X : ℝ) ^ 2 * Real.log (X : ℝ) ≤ (2 * Real.log (X : ℝ)) ^ 2 * Real.log (X : ℝ) := by gcongr
        _ = 4 * (Real.log (X : ℝ)) ^ 3 := by ring
        _ ≤ 27 * (Real.log (X : ℝ)) ^ 3 := by gcongr; norm_num
        _ = (3 * Real.log (X : ℝ)) ^ 3 := by ring
    let psiX := ∑ n ∈ Finset.Icc 1 X, ArithmeticFunction.vonMangoldt n
    have hCop_main :
        (∑ q ∈ Qset, W_tot q * ((1 / (Nat.totient q : ℝ)) *
          ∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => Nat.Coprime n q),
            ArithmeticFunction.vonMangoldt n)) ≤
          psiX * oddTotientMass ⌊Qfn X⌋₊ W_tot + (X : ℝ) ^ (θ - η) * (3 * Real.log (X : ℝ)) ^ 3 := by
      have hterm : ∀ q ∈ Qset,
          W_tot q * ((1 / (Nat.totient q : ℝ)) *
            ∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => Nat.Coprime n q),
              ArithmeticFunction.vonMangoldt n) ≤
            (W_tot q / (Nat.totient q : ℝ)) * psiX + (3 * Real.log (X : ℝ)) ^ 3 := by
        intro q hq
        have hqI := mem_Icc.mp (mem_filter.mp hq).1
        have hdiff := Bfi1986WfTransfer.coprime_vonMangoldt_sum_diff X q (by omega) hqI.1 (hqI.2.trans hQ_le_X)
        let d_q := psiX - ∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => Nat.Coprime n q),
          ArithmeticFunction.vonMangoldt n
        have htot_ge1 : (1 : ℝ) ≤ (Nat.totient q : ℝ) := by
          exact_mod_cast Nat.totient_pos.mpr hqI.1
        have htot_pos : (0 : ℝ) < (Nat.totient q : ℝ) := by linarith
        have hcoef_abs : |W_tot q / (Nat.totient q : ℝ)| ≤ 1 := by
          rw [abs_div, abs_of_pos htot_pos]
          exact (div_le_one htot_pos).mpr ((hWtot_abs1 q).trans htot_ge1)
        have hrew : W_tot q * ((1 / (Nat.totient q : ℝ)) *
            ∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => Nat.Coprime n q),
              ArithmeticFunction.vonMangoldt n) =
            (W_tot q / (Nat.totient q : ℝ)) * psiX - (W_tot q / (Nat.totient q : ℝ)) * d_q := by
          dsimp only [d_q]; ring
        have hneg : -(W_tot q / (Nat.totient q : ℝ)) * d_q ≤ (3 * Real.log (X : ℝ)) ^ 3 := by
          calc
            -(W_tot q / (Nat.totient q : ℝ)) * d_q ≤ |-(W_tot q / (Nat.totient q : ℝ)) * d_q| := le_abs_self _
            _ = |W_tot q / (Nat.totient q : ℝ)| * |d_q| := by rw [abs_mul, abs_neg]
            _ ≤ 1 * ((Nat.log 2 X : ℝ) ^ 2 * Real.log (X : ℝ)) := by
              apply mul_le_mul hcoef_abs _ (abs_nonneg _) zero_le_one
              rw [abs_of_nonneg hdiff.1]
              exact hdiff.2
            _ ≤ (3 * Real.log (X : ℝ)) ^ 3 := by linarith [hnatlog_le]
        linarith
      calc
        _ ≤ ∑ q ∈ Qset, ((W_tot q / (Nat.totient q : ℝ)) * psiX + (3 * Real.log (X : ℝ)) ^ 3) :=
          sum_le_sum hterm
        _ = (∑ q ∈ Qset, W_tot q / (Nat.totient q : ℝ)) * psiX + (Qset.card : ℝ) * (3 * Real.log (X : ℝ)) ^ 3 := by
          rw [sum_add_distrib, ← sum_mul, sum_const, nsmul_eq_mul]
        _ ≤ psiX * oddTotientMass ⌊Qfn X⌋₊ W_tot + (X : ℝ) ^ (θ - η) * (3 * Real.log (X : ℝ)) ^ 3 := by
          rw [hQset_tot, mul_comm (oddTotientMass ⌊Qfn X⌋₊ W_tot) psiX]
          have hcardQ : (Qset.card : ℝ) ≤ (X : ℝ) ^ (θ - η) := by
            have h1 : Qset.card ≤ ⌊Qfn X⌋₊ :=
              (card_filter_le _ _).trans (by simp [Nat.card_Icc])
            exact (Nat.cast_le.mpr h1).trans (Nat.floor_le (by positivity))
          gcongr
    have hSum_split :
        (∑ n ∈ Finset.Icc 1 X, ArithmeticFunction.vonMangoldt n * divisorSum W_tot (n + 2 * h)) ≤
          psiX * oddTotientMass ⌊Qfn X⌋₊ W_tot +
            (C_poly * C_eq * (X : ℝ) / (Real.log (X : ℝ)) ^ 4 +
              (X : ℝ) ^ (θ - η) * (3 * Real.log (X : ℝ)) ^ 3) := by
      rw [hSwap]
      have hid : (∑ q ∈ Qset, W_tot q * ∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => q ∣ n + 2 * h),
            ArithmeticFunction.vonMangoldt n) =
          (∑ q ∈ Qset, W_tot q *
            ((∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => q ∣ n + 2 * h), ArithmeticFunction.vonMangoldt n) -
              (1 / (Nat.totient q : ℝ)) *
                (∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => Nat.Coprime n q),
                  ArithmeticFunction.vonMangoldt n))) +
          (∑ q ∈ Qset, W_tot q * ((1 / (Nat.totient q : ℝ)) *
            ∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => Nat.Coprime n q),
              ArithmeticFunction.vonMangoldt n)) := by
        rw [← sum_add_distrib]
        apply sum_congr rfl
        intro q _; ring
      rw [hid]
      have h1 := (le_abs_self _).trans hRem
      linarith
    -- Main term bound via PNT, Euler product, and log ratios
    let twinProdX := ∏ p ∈ (Finset.Icc 3 X).filter Nat.Prime, (1 - 1 / (((p : ℝ) - 1) ^ 2))
    let H_prod := ∏ p ∈ (Finset.Icc 3 (2 * h)).filter (fun p : ℕ => Nat.Prime p ∧ (p ∣ h)),
      (((p : ℝ) - 1) / ((p : ℝ) - 2))
    have hH_ge1 : 1 ≤ H_prod := Bfi1986WfTransfer.H_primes_prod_ge_one h
    have hTwin_ge : twinConstant ≤ twinProdX := Bfi1986WfTransfer.twinProduct_ge_twinConstant X
    have hPsi_nn : 0 ≤ psiX := sum_nonneg (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    have hMass_ub_nn : 0 ≤ rosserDensityProduct P_all * Real.exp e * (Real.exp γ + ε_R) := by
      have hP_all0 : 0 ≤ rosserDensityProduct P_all := by rw [← hV_prod]; exact mul_nonneg hV_small0 hV_large0
      positivity
    have hMain_psi :
        psiX * oddTotientMass ⌊Qfn X⌋₊ W_tot ≤
          ((1 + δ) * (X : ℝ)) * (rosserDensityProduct P_all * Real.exp e * (Real.exp γ + ε_R)) := by
      by_cases hm : 0 ≤ oddTotientMass ⌊Qfn X⌋₊ W_tot
      · exact mul_le_mul hPsi hMass_ub hm (by positivity)
      · have hle0 : psiX * oddTotientMass ⌊Qfn X⌋₊ W_tot ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hPsi_nn (le_of_not_ge hm)
        exact hle0.trans (mul_nonneg (by positivity) hMass_ub_nn)
    have hEul_prod := Bfi1986WfTransfer.euler_product_coprime_split h (zfn X) hh hz_h
    have hP_all_eq : rosserDensityProduct P_all = goldbachEulerProduct (zfn X - 1) * H_prod :=
      hEul_prod
    have hzm_ge1 : (2 : ℝ) ≤ ((zfn X - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ zfn X - 1)
    have hlogzm_pos : 0 < Real.log ((zfn X - 1 : ℕ) : ℝ) := Real.log_pos (by linarith)
    have hGold_le : goldbachEulerProduct (zfn X - 1) ≤
        ((1 + δ) * (2 * Real.exp (-γ) * twinConstant)) / Real.log ((zfn X - 1 : ℕ) : ℝ) :=
      (le_div_iff₀ hlogzm_pos).mpr (by linarith [hEul])
    have hlogz_pos : 0 < ((θ - η - η₁) / 2 - δ) * Real.log (X : ℝ) := mul_pos h_gap_pos hlogX_pos
    have hinv_z : 1 / Real.log ((zfn X - 1 : ℕ) : ℝ) ≤
        1 / (((θ - η - η₁) / 2 - δ) * Real.log (X : ℝ)) :=
      one_div_le_one_div_of_le hlogz_pos hlogz
    have hP_all_le : rosserDensityProduct P_all ≤
        ((1 + δ) * 2 * Real.exp (-γ) * twinProdX * H_prod) /
          (((θ - η - η₁) / 2 - δ) * Real.log (X : ℝ)) := by
      rw [hP_all_eq]
      have hH_nn : 0 ≤ H_prod := by linarith
      have hTwin_nn : 0 ≤ twinProdX := twinConstant_pos.le.trans hTwin_ge
      calc
        goldbachEulerProduct (zfn X - 1) * H_prod
            ≤ (((1 + δ) * (2 * Real.exp (-γ) * twinConstant)) / Real.log ((zfn X - 1 : ℕ) : ℝ)) * H_prod :=
              mul_le_mul_of_nonneg_right hGold_le hH_nn
        _ ≤ (((1 + δ) * (2 * Real.exp (-γ) * twinProdX)) / Real.log ((zfn X - 1 : ℕ) : ℝ)) * H_prod := by
              gcongr
        _ = ((1 + δ) * 2 * Real.exp (-γ) * twinProdX * H_prod) * (1 / Real.log ((zfn X - 1 : ℕ) : ℝ)) := by
              ring
        _ ≤ ((1 + δ) * 2 * Real.exp (-γ) * twinProdX * H_prod) *
              (1 / (((θ - η - η₁) / 2 - δ) * Real.log (X : ℝ))) :=
              mul_le_mul_of_nonneg_left hinv_z (by positivity)
        _ = _ := by ring
    have hMain_bound :
        psiX * oddTotientMass ⌊Qfn X⌋₊ W_tot ≤
          ((1 + δ) ^ 2 * Real.exp e * (Real.exp γ + ε_R) * Real.exp (-γ) /
            ((θ - η - η₁) / 2 - δ)) * 2 * twinProdX * H_prod * (X : ℝ) / Real.log (X : ℝ) := by
      refine hMain_psi.trans ?_
      calc
        ((1 + δ) * (X : ℝ)) * (rosserDensityProduct P_all * Real.exp e * (Real.exp γ + ε_R))
            ≤ ((1 + δ) * (X : ℝ)) * ((((1 + δ) * 2 * Real.exp (-γ) * twinProdX * H_prod) /
                (((θ - η - η₁) / 2 - δ) * Real.log (X : ℝ))) * Real.exp e * (Real.exp γ + ε_R)) := by
              gcongr
        _ = _ := by
              field_simp [h_gap_pos.ne', hlogX_pos.ne']
    have hlogY_pos : 0 < (1 - δ) * Real.log (X : ℝ) := mul_pos (by dsimp [δ]; linarith) hlogX_pos
    have hlogY_ge : (1 - δ) * Real.log (X : ℝ) ≤ Real.log (Yfn X : ℝ) := hlogY
    have hShi_le : (S_hi.card : ℝ) ≤
        K_fn t * 2 * twinProdX * H_prod * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 +
          (C_poly * C_eq * (X : ℝ) / (Real.log (X : ℝ)) ^ 4 +
            (X : ℝ) ^ (θ - η) * (3 * Real.log (X : ℝ)) ^ 3) / ((1 - δ) * Real.log (X : ℝ)) := by
      have hsum_bd : (S_hi.card : ℝ) * Real.log (Yfn X : ℝ) ≤
          ((1 + δ) ^ 2 * Real.exp e * (Real.exp γ + ε_R) * Real.exp (-γ) /
            ((θ - η - η₁) / 2 - δ)) * 2 * twinProdX * H_prod * (X : ℝ) / Real.log (X : ℝ) +
          (C_poly * C_eq * (X : ℝ) / (Real.log (X : ℝ)) ^ 4 +
            (X : ℝ) ^ (θ - η) * (3 * Real.log (X : ℝ)) ^ 3) :=
        by linarith [hShi_mul, hSum_split, hMain_bound]
      have hdiv_Y : (S_hi.card : ℝ) ≤
          (((1 + δ) ^ 2 * Real.exp e * (Real.exp γ + ε_R) * Real.exp (-γ) /
              ((θ - η - η₁) / 2 - δ)) * 2 * twinProdX * H_prod * (X : ℝ) / Real.log (X : ℝ) +
            (C_poly * C_eq * (X : ℝ) / (Real.log (X : ℝ)) ^ 4 +
              (X : ℝ) ^ (θ - η) * (3 * Real.log (X : ℝ)) ^ 3)) / ((1 - δ) * Real.log (X : ℝ)) := by
        rw [le_div_iff₀ hlogY_pos]
        have h1 : (S_hi.card : ℝ) * ((1 - δ) * Real.log (X : ℝ)) ≤ (S_hi.card : ℝ) * Real.log (Yfn X : ℝ) :=
          mul_le_mul_of_nonneg_left hlogY_ge (Nat.cast_nonneg _)
        exact h1.trans hsum_bd
      refine hdiv_Y.trans_eq ?_
      rw [add_div]
      congr 1
      dsimp only [K_fn, η, η₁, e, ε_R, δ, γ]
      have h1t : 1 - t ≠ 0 := by linarith
      have hgt : (θ - 2 * t) / 2 - t ≠ 0 := by linarith
      field_simp [hlogX_pos.ne', h1t, hgt]
      ring
    have hK_prod : K_fn t * 2 * twinProdX * H_prod * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 ≤
        (2 / θ + ε / 2) * 2 * twinProdX * H_prod * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
      have hTwin_nn : 0 ≤ twinProdX := twinConstant_pos.le.trans hTwin_ge
      have hH_nn : 0 ≤ H_prod := by linarith
      gcongr
    have hErr_prod : (ε / 2) * 2 * twinConstant * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 ≤
        (ε / 2) * 2 * twinProdX * H_prod * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
      have h1 : twinConstant ≤ twinProdX * H_prod := by
        calc
          twinConstant = twinConstant * 1 := (mul_one _).symm
          _ ≤ twinProdX * H_prod := mul_le_mul hTwin_ge hH_ge1 zero_le_one (twinConstant_pos.le.trans hTwin_ge)
      rw [mul_assoc ((ε / 2) * 2) twinProdX H_prod]
      gcongr
    change (S_pairs.card : ℝ) ≤
      (((2 : ℝ) / θ) + ε) * 2 * twinProdX * H_prod * (X : ℝ) / ((Real.log (X : ℝ)) ^ 2)
    calc
      (S_pairs.card : ℝ) = (S_lo.card : ℝ) + (S_hi.card : ℝ) := hS_split
      _ ≤ (X : ℝ) / (Real.log (X : ℝ)) ^ 3 +
            (K_fn t * 2 * twinProdX * H_prod * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 +
              (C_poly * C_eq * (X : ℝ) / (Real.log (X : ℝ)) ^ 4 +
                (X : ℝ) ^ (θ - η) * (3 * Real.log (X : ℝ)) ^ 3) / ((1 - δ) * Real.log (X : ℝ))) :=
            (add_le_add hSlo_le hShi_le)
      _ = K_fn t * 2 * twinProdX * H_prod * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 +
            ((X : ℝ) / (Real.log (X : ℝ)) ^ 3 +
              (C_poly * C_eq * (X : ℝ) / (Real.log (X : ℝ)) ^ 4 +
                (X : ℝ) ^ (θ - η) * (3 * Real.log (X : ℝ)) ^ 3) / ((1 - δ) * Real.log (X : ℝ))) := by ring
      _ ≤ (2 / θ + ε / 2) * 2 * twinProdX * H_prod * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 +
            (ε / 2) * 2 * twinProdX * H_prod * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 :=
            (add_le_add hK_prod (hErr.trans hErr_prod))
      _ = (((2 : ℝ) / θ) + ε) * 2 * twinProdX * H_prod * (X : ℝ) / ((Real.log (X : ℝ)) ^ 2) := by ring
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp hev
  refine ⟨max 16 X₀, le_max_left _ _, fun X hX => ?_⟩
  convert hX₀ X ((le_max_right 16 X₀).trans hX)


