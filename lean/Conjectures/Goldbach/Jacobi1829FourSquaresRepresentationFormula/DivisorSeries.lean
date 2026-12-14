import Conjectures.Goldbach.Jacobi1829FourSquaresRepresentationFormula.Transforms
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.IsolatedZeros

namespace GoldbachJacobiFourSquares

open Complex Filter Function.Periodic UpperHalfPlane EisensteinSeries
open scoped BigOperators Topology ArithmeticFunction.sigma Real

noncomputable def divisorCoefficient (n : ℕ) : ℂ :=
  if n = 0 then 1 else 8 * ↑(∑ d ∈ n.divisors.filter (fun d => ¬ 4 ∣ d), d)

private theorem excludedDivisors (n : ℕ) (hn : n ≠ 0) :
    ∑ d ∈ n.divisors.filter (fun d => 4 ∣ d), d =
      if 4 ∣ n then 4 * (∑ d ∈ (n / 4).divisors, d) else 0 := by
  classical
  split_ifs with h
  · have hh : n / 4 ≠ 0 := by
      have hmul := Nat.mul_div_cancel' h
      omega
    let e : ℕ ↪ ℕ := ⟨fun d => 4 * d, fun a b hab => by change 4 * a = 4 * b at hab; omega⟩
    have hm : n.divisors.filter (fun d => 4 ∣ d) = (n / 4).divisors.map e := by
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_map]
      constructor
      · rintro ⟨hd, ⟨b, rfl⟩⟩
        refine ⟨b, ⟨?_, hh⟩, rfl⟩
        rw [← mul_dvd_mul_iff_left (by decide : (4 : ℕ) ≠ 0), Nat.mul_div_cancel' h]
        exact hd.1
      · rintro ⟨b, hb, rfl⟩
        refine ⟨⟨?_, hn⟩, dvd_mul_right _ _⟩
        rw [← Nat.mul_div_cancel' h]
        exact Nat.mul_dvd_mul_left _ hb.1
    rw [hm, Finset.sum_map, Finset.mul_sum]
    rfl
  · apply Finset.sum_eq_zero
    intro d hd
    rw [Finset.mem_filter, Nat.mem_divisors] at hd
    exact (h (hd.2.trans hd.1.1)).elim

private theorem qParam_half (z : ℍ) : qParam 1 (half z) = qParam 2 z := by
  unfold qParam
  congr 1
  change (2 * Real.pi * Complex.I * (((1 / 2 : ℝ) : ℂ) * z) / 1 : ℂ) = _
  push_cast
  ring

private theorem qParam_twice (z : ℍ) : qParam 1 (twice z) = qParam 2 z ^ 4 := by
  unfold qParam
  rw [← Complex.exp_nat_mul]
  congr 1
  change (2 * Real.pi * Complex.I * ((2 : ℂ) * z) / 1 : ℂ) = _
  ring_nf
  norm_num
  ring

set_option maxHeartbeats 1000000 in
theorem hasSum_divisorCoefficient (z : ℍ) :
    HasSum (fun n => divisorCoefficient n * qParam 2 z ^ n) (eisensteinCombination z) := by
  classical
  let q := qParam 2 z
  let c : ℕ → ℂ := fun n => if n = 0 then 1 else -24 * σ 1 n
  have hhalf : HasSum (fun n => c n * q ^ n) (E2 (half z)) := by
    have e (w : ℍ) : cexp (2 * π * Complex.I * w) = qParam 1 w := by simp [qParam]
    simpa only [c, q, ← qParam_half z, e, smul_eq_mul] using hasSum_qExpansion_E2 (half z)
  have htwice : HasSum (fun n => c n * q ^ (4 * n)) (E2 (twice z)) := by
    have e (w : ℍ) : cexp (2 * π * Complex.I * w) = qParam 1 w := by simp [qParam]
    simpa only [c, q, e, qParam_twice z, smul_eq_mul, pow_mul] using hasSum_qExpansion_E2 (twice z)
  let b : ℕ → ℂ := fun n => if 4 ∣ n then c (n / 4) * q ^ n else 0
  let f : ℕ → ℕ := fun n => 4 * n
  have hf : Function.Injective f := fun a b h => by dsimp [f] at h; omega
  have hb : HasSum b (E2 (twice z)) := by
    apply (hf.hasSum_iff (fun n hn => ?_)).mp
    · apply htwice.congr_fun
      intro n
      simp [b, f, Nat.mul_comm 4]
    · have hd : ¬ 4 ∣ n := by
        rintro ⟨l, rfl⟩
        exact hn ⟨l, rfl⟩
      simp [b, hd]
  have h := (((hb.mul_left 4).sub hhalf).mul_left (3 : ℂ)⁻¹)
  change HasSum (fun n => (3 : ℂ)⁻¹ * (4 * b n - c n * q ^ n))
    ((3 : ℂ)⁻¹ * (4 * E2 (twice z) - E2 (half z))) at h
  rw [← div_eq_inv_mul] at h
  apply h.congr_fun
  intro n
  by_cases hn : n = 0
  · subst n
    norm_num [divisorCoefficient, b, c]
  · have hs := Finset.sum_filter_add_sum_filter_not n.divisors (fun d => 4 ∣ d) (fun d => d)
    have he := excludedDivisors n hn
    by_cases hd : 4 ∣ n
    · have ht : n / 4 ≠ 0 := by have := Nat.mul_div_cancel' hd; omega
      simp only [divisorCoefficient, hn, ite_false, b, hd, ite_true, c, ht,
        ArithmeticFunction.sigma_one_apply]
      simp only [hd, ite_true] at he
      rw [← hs, he]
      push_cast
      ring
    · simp only [divisorCoefficient, hn, ite_false, b, hd, c, ArithmeticFunction.sigma_one_apply]
      simp only [hd, ite_false] at he
      rw [← hs, he, zero_add]
      ring

theorem coefficients_unique_qParam_two {u v : ℕ → ℂ} {f : ℍ → ℂ}
    (hu : ∀ z : ℍ, HasSum (fun n => u n * qParam 2 z ^ n) (f z))
    (hv : ∀ z : ℍ, HasSum (fun n => v n * qParam 2 z ^ n) (f z)) :
    u = v := by
  let F : ℂ → ℂ := fun q => ∑' n, u n * q ^ n
  have euc : HasFPowerSeriesAt F (FormalMultilinearSeries.ofScalars ℂ u) 0 := by
    rw [hasFPowerSeriesAt_iff]
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1)] with q hq
    rw [Metric.mem_ball, dist_zero_right] at hq
    by_cases h0 : q = 0
    · subst q
      have hzero : HasSum (fun n => u n * (0 : ℂ) ^ n) (u 0) := by
        simpa only [smul_eq_mul, mul_comm] using HasSum.hasSum_at_zero (𝕜 := ℂ) u
      simpa [F, hzero.tsum_eq, mul_comm, FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul]
        using hzero
    · let z : ℍ := ⟨invQParam 2 q, im_invQParam_pos_of_norm_lt_one (by norm_num) hq h0⟩
      have hz : qParam 2 z = q := qParam_right_inv (by norm_num) h0
      have ha := hu z
      rw [hz] at ha
      simpa [F, ha.tsum_eq, FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul, mul_comm]
        using ha
  have hp : F =ᶠ[𝓝[≠] (0 : ℂ)] (fun q => ∑' n, v n * q ^ n) := by
    rw [Filter.eventuallyEq_iff_exists_mem]
    refine ⟨Metric.ball 0 1 ∩ {0}ᶜ, ?_, ?_⟩
    · exact inter_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds _ zero_lt_one)) self_mem_nhdsWithin
    · intro q hq
      have hn : ‖q‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hq.1
      have h0 : q ≠ 0 := hq.2
      let z : ℍ := ⟨invQParam 2 q, im_invQParam_pos_of_norm_lt_one (by norm_num) hn h0⟩
      have hz : qParam 2 z = q := qParam_right_inv (by norm_num) h0
      simpa [F, hz] using (hu z).tsum_eq.trans (hv z).tsum_eq.symm
  have evc : HasFPowerSeriesAt (fun q => ∑' n, v n * q ^ n)
      (FormalMultilinearSeries.ofScalars ℂ v) 0 := by
    rw [hasFPowerSeriesAt_iff]
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1)] with q hq
    rw [Metric.mem_ball, dist_zero_right] at hq
    by_cases h0 : q = 0
    · subst q
      have hzero : HasSum (fun n => v n * (0 : ℂ) ^ n) (v 0) := by
        simpa only [smul_eq_mul, mul_comm] using HasSum.hasSum_at_zero (𝕜 := ℂ) v
      simpa [hzero.tsum_eq, mul_comm, FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul]
        using hzero
    · let z : ℍ := ⟨invQParam 2 q, im_invQParam_pos_of_norm_lt_one (by norm_num) hq h0⟩
      have hz : qParam 2 z = q := qParam_right_inv (by norm_num) h0
      have ha := hv z
      rw [hz] at ha
      simpa [ha.tsum_eq, FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul, mul_comm]
        using ha
  have h0 : F 0 = ∑' n, v n * (0 : ℂ) ^ n := by
    have ha := euc.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds :
      𝓝[≠] (0 : ℂ) ≤ 𝓝 0)
    have hb := evc.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds :
      𝓝[≠] (0 : ℂ) ≤ 𝓝 0)
    exact tendsto_nhds_unique (ha.congr' hp) hb
  have hall : F =ᶠ[𝓝 (0 : ℂ)] (fun q => ∑' n, v n * q ^ n) := by
    have hp' : ∀ᶠ q : ℂ in 𝓝 (0 : ℂ), q ∈ ({0}ᶜ : Set ℂ) →
        F q = ∑' n, v n * q ^ n := eventually_nhdsWithin_iff.mp hp
    filter_upwards [hp'] with q hq
    by_cases h : q = 0
    · simpa [h] using h0
    · exact hq h
  exact FormalMultilinearSeries.ofScalars_series_injective ℂ ℂ
    (HasFPowerSeriesAt.eq_formalMultilinearSeries_of_eventually euc evc hall)

end GoldbachJacobiFourSquares
