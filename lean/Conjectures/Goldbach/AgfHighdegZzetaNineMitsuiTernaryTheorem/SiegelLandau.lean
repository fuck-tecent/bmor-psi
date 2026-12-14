import Conjectures.Goldbach.AgfHighdegZzetaNineMitsuiTernaryTheorem.SiegelTaylor
import Conjectures.Goldbach.AgfHighdegZzetaNineMitsuiTernaryTheorem.SiegelOrbits
import Conjectures.Goldbach.AgfHighdegZzetaNineMitsuiTernaryTheorem.Hecke

/- Adapted from zc635, QGold5Siegel1, Apache-2.0.
Taylor positivity gives a uniform upper bound at one half. On square
ideals the logarithmic coefficients dominate those of the zeta function
at one, which is incompatible with its pole. -/

open NumberField Filter Topology Finset
open scoped Classical
noncomputable section
namespace CMGoldNine

open scoped ComplexOrder in
private lemma landau_series_half_bound {b : ℕ → ℂ} (hb_nn : ∀ n : ℕ, 0 ≤ b n)
    (hb_absc : LSeries.abscissaOfAbsConv b < (2 : ℝ)) {F : ℂ → ℂ}
    (hF_diff : DifferentiableOn ℂ F {s : ℂ | 0 < s.re})
    (hF_exp : F =ᶠ[𝓝 (2 : ℂ)] fun s => Complex.exp (LSeries b s)) :
    ∃ M : ℝ, ∀ S : Finset ℕ, 0 ∉ S →
      ∑ n ∈ S, (b n).re * (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ M := by
  have hG_an : AnalyticAt ℂ (LSeries b) 2 := LSeries_analyticOnNhd b 2 (by simpa using hb_absc)
  have hG_nn : ∀ n : ℕ, 0 ≤ (-1 : ℂ) ^ n * iteratedDeriv n (LSeries b) 2 :=
    fun n => LSeries.iteratedDeriv_alternating hb_nn hb_absc n
  have hexp_ge := signedTaylorCoeff_exp_ge hG_an hG_nn
  have hF_coeff_ge : ∀ m : ℕ,
      OAI.LargePrimeGaps.signedTaylorCoeff (LSeries b) m ≤
        OAI.LargePrimeGaps.signedTaylorCoeff F m := by
    intro m
    have heq : OAI.LargePrimeGaps.signedTaylorCoeff F m =
        OAI.LargePrimeGaps.signedTaylorCoeff (fun s => Complex.exp (LSeries b s)) m := by
      unfold OAI.LargePrimeGaps.signedTaylorCoeff
      rw [hF_exp.iteratedDeriv_eq]
    rw [heq]
    exact hexp_ge.2.2 m
  have hF_coeff_nn : ∀ m : ℕ, 0 ≤ OAI.LargePrimeGaps.signedTaylorCoeff F m := fun m =>
    (OAI.LargePrimeGaps.signedTaylorCoeff_LSeries_nonneg hb_nn hb_absc m).trans (hF_coeff_ge m)
  have hball_sub : Metric.ball (2 : ℂ) 2 ⊆ {s : ℂ | 0 < s.re} := by
    intro s hs
    have hdist : ‖s - 2‖ < 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hs
    have h := Complex.re_le_norm (2 - s)
    rw [Complex.sub_re, norm_sub_rev] at h
    simp only [Complex.re_ofNat] at h
    show 0 < s.re
    linarith only [h, hdist]
  have hhasSum := OAI.LargePrimeGaps.signedTaylorCoeff_hasSum
    (hF_diff.mono hball_sub) (z := (3 / 2 : ℝ)) (by norm_num)
  have hval_bound : ∀ M : ℕ,
      ∑ m ∈ Finset.range M, OAI.LargePrimeGaps.signedTaylorCoeff F m * (3 / 2 : ℝ) ^ m ≤
        (F ((2 - 3 / 2 : ℝ) : ℂ)).re := fun M =>
    (hhasSum.summable.sum_le_tsum _ fun m _ =>
      mul_nonneg (hF_coeff_nn m) (by positivity)).trans_eq hhasSum.tsum_eq
  have hS_bound : ∀ S : Finset ℕ, 0 ∉ S →
      ∑ n ∈ S, (b n).re * (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (F ((2 - 3 / 2 : ℝ) : ℂ)).re := by
    intro S hS0
    have hstep : ∀ M : ℕ,
        ∑ n ∈ S, (b n).re * (n : ℝ) ^ (-2 : ℝ) *
          (∑ m ∈ Finset.range M, ((3 / 2 : ℝ) * Real.log (n : ℝ)) ^ m / (m.factorial : ℝ)) ≤
          (F ((2 - 3 / 2 : ℝ) : ℂ)).re := by
      intro M
      have hswap : ∑ n ∈ S, (b n).re * (n : ℝ) ^ (-2 : ℝ) *
            (∑ m ∈ Finset.range M, ((3 / 2 : ℝ) * Real.log (n : ℝ)) ^ m / (m.factorial : ℝ)) =
          ∑ m ∈ Finset.range M,
            (∑ n ∈ S, (b n).re * (Real.log (n : ℝ)) ^ m / ((m.factorial : ℝ) * (n : ℝ) ^ 2)) *
              (3 / 2 : ℝ) ^ m := by
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n hn => ?_
        have hn_pos : (0 : ℝ) < n := by
          have : n ≠ 0 := fun h => hS0 (h ▸ hn)
          exact_mod_cast Nat.pos_of_ne_zero this
        rw [mul_pow, show (n : ℝ) ^ (-2 : ℝ) = ((n : ℝ) ^ 2)⁻¹ by
          rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hn_pos.le, Real.rpow_natCast]]
        ring
      rw [hswap]
      refine (Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_right
        ((finite_sum_le_signedTaylorCoeff_LSeries hb_nn hb_absc m S hS0).trans (hF_coeff_ge m))
        (by positivity)).trans (hval_bound M)
    have htend : Tendsto (fun M : ℕ => ∑ n ∈ S, (b n).re * (n : ℝ) ^ (-2 : ℝ) *
          (∑ m ∈ Finset.range M, ((3 / 2 : ℝ) * Real.log (n : ℝ)) ^ m / (m.factorial : ℝ)))
        atTop (𝓝 (∑ n ∈ S, (b n).re * (n : ℝ) ^ (-(1 / 2 : ℝ)))) := by
      refine tendsto_sum_finset S fun n hn => ?_
      have hn_pos : (0 : ℝ) < n := by
        have : n ≠ 0 := fun h => hS0 (h ▸ hn)
        exact_mod_cast Nat.pos_of_ne_zero this
      have hexp_n : Tendsto (fun M : ℕ => ∑ m ∈ Finset.range M,
            ((3 / 2 : ℝ) * Real.log (n : ℝ)) ^ m / (m.factorial : ℝ))
          atTop (𝓝 (Real.exp ((3 / 2 : ℝ) * Real.log (n : ℝ)))) := by
        have hhs := NormedSpace.expSeries_div_hasSum_exp ((3 / 2 : ℝ) * Real.log (n : ℝ))
        rw [Real.exp_eq_exp_ℝ]
        exact hhs.tendsto_sum_nat
      have hmul := hexp_n.const_mul ((b n).re * (n : ℝ) ^ (-2 : ℝ))
      convert hmul using 2
      rw [mul_comm (3 / 2 : ℝ), ← Real.rpow_def_of_pos hn_pos, mul_assoc, ← Real.rpow_add hn_pos]
      congr 2; ring
    exact le_of_tendsto htend (Eventually.of_forall hstep)
  exact ⟨_,hS_bound⟩

variable {K : Type} [Field K] [NumberField K] {ξ : Ideal (𝓞 K) →*₀ ℂ}

private lemma vm_square_ge (I : Ideal (𝓞 K)) : vm I ≤ vm (I ^ 2) := by
  by_cases h : IsPrimePow I
  · obtain ⟨P,k,hp,hk,rfl⟩ := h
    rw [← pow_mul, vm_prime_pow hp hk, vm_prime_pow hp (Nat.mul_pos hk (by decide))]
  · rw [vm, dite_eq_right h]
    exact vm_nonneg _

private lemma qLogCoeff_idealOne_eq {n : ℕ} (hn : 1 < n) :
    qLogCoeff (idealOne K) n =
      (((∑ I ∈ idealLayer K n, vm I) / Real.log (n : ℝ) : ℝ) : ℂ) := by
  rw [qLogCoeff, ite_eq_right hn.not_ge, qPrimeCoeff, Complex.ofReal_div, Complex.ofReal_sum]
  congr 1
  exact Finset.sum_congr rfl fun I hI => by rw [idealOne_apply (mem_idealLayer.mp hI).1, mul_one]

private lemma qLogCoeff_pair_eq (hval : ∀ I, ξ I = 0 ∨ ξ I = 1 ∨ ξ I = -1)
    {n : ℕ} (hn : 1 < n) :
    (qLogCoeff (idealOne K) + qLogCoeff ξ) n =
      (((∑ I ∈ idealLayer K n, vm I * (1 + (ξ I).re)) / Real.log (n : ℝ) : ℝ) : ℂ) := by
  rw [Pi.add_apply, qLogCoeff, qLogCoeff, ite_eq_right hn.not_ge, ite_eq_right hn.not_ge,
    ← add_div, qPrimeCoeff, qPrimeCoeff, ← Finset.sum_add_distrib,
    Complex.ofReal_div, Complex.ofReal_sum]
  congr 1
  refine Finset.sum_congr rfl fun I hI => ?_
  rw [idealOne_apply (mem_idealLayer.mp hI).1, ← mul_add, Complex.ofReal_mul, Complex.ofReal_add,
    Complex.ofReal_one]
  rcases hval I with h | h | h <;> simp [h]

private lemma vm_pair_nonneg (hval : ∀ I, ξ I = 0 ∨ ξ I = 1 ∨ ξ I = -1)
    (I : Ideal (𝓞 K)) : 0 ≤ vm I * (1 + (ξ I).re) := by
  refine mul_nonneg (vm_nonneg _) ?_
  rcases hval I with h | h | h <;> simp [h]

open scoped ComplexOrder in
private lemma qLogCoeff_pair_nonneg (hval : ∀ I, ξ I = 0 ∨ ξ I = 1 ∨ ξ I = -1)
    (n : ℕ) : 0 ≤ (qLogCoeff (idealOne K) + qLogCoeff ξ) n := by
  by_cases hn : 1 < n
  · rw [qLogCoeff_pair_eq hval hn, Complex.nonneg_iff, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨div_nonneg (sum_nonneg fun I _ => vm_pair_nonneg hval I)
      (Real.log_nonneg (by exact_mod_cast hn.le)), rfl⟩
  · simp [qLogCoeff, le_of_not_gt hn]

variable [IsPrincipalIdealRing (𝓞 K)]

private lemma vm_layer_square_le (hval : ∀ I, ξ I = 0 ∨ ξ I = 1 ∨ ξ I = -1) (n : ℕ) :
    ∑ I ∈ idealLayer K n, vm I ≤
      ∑ J ∈ idealLayer K (n ^ 2), vm J * (1 + (ξ J).re) := by
  have hsub : (idealLayer K n).image (fun I => I ^ 2) ⊆ idealLayer K (n ^ 2) := by
    intro J hJ
    obtain ⟨I,hI,rfl⟩ := Finset.mem_image.mp hJ
    obtain ⟨hi,hn⟩ := mem_idealLayer.mp hI
    exact mem_idealLayer.mpr ⟨pow_ne_zero _ hi, by rw [map_pow,hn]⟩
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun I _ _ => vm_pair_nonneg hval I))
  rw [Finset.sum_image (ideal_square_injective K).injOn]
  refine Finset.sum_le_sum fun I _ => (vm_square_ge I).trans ?_
  refine le_mul_of_one_le_right (vm_nonneg _) ?_
  rw [map_pow]
  rcases hval I with h | h | h <;> simp [h]

private lemma qLogCoeff_square_le (hval : ∀ I, ξ I = 0 ∨ ξ I = 1 ∨ ξ I = -1) (n : ℕ) :
    ‖qLogCoeff (idealOne K) n‖ ≤
      2 * ((qLogCoeff (idealOne K) + qLogCoeff ξ) (n ^ 2)).re := by
  by_cases hn : 1 < n
  · have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
    rw [qLogCoeff_idealOne_eq hn,
      Complex.norm_of_nonneg (div_nonneg (sum_nonneg fun I _ => vm_nonneg I) hlog.le),
      qLogCoeff_pair_eq hval (one_lt_pow₀ hn (by decide)), Complex.ofReal_re,
      Nat.cast_pow, Real.log_pow, Nat.cast_ofNat]
    refine (div_le_div_of_nonneg_right (vm_layer_square_le hval n) hlog.le).trans_eq ?_
    field_simp
  · have h := (Complex.nonneg_iff.mp (qLogCoeff_pair_nonneg hval (n ^ 2))).1
    rw [qLogCoeff, ite_eq_left (le_of_not_gt hn), norm_zero]
    exact mul_nonneg (by norm_num) h

private lemma term_square_le (hval : ∀ I, ξ I = 0 ∨ ξ I = 1 ∨ ξ I = -1)
    {s : ℂ} (hs : 1 < s.re) {n : ℕ} (hn : n ≠ 0) :
    ‖LSeries.term (qLogCoeff (idealOne K)) s n‖ ≤
      2 * (((qLogCoeff (idealOne K) + qLogCoeff ξ) (n ^ 2)).re *
        ((n ^ 2 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) := by
  have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have hpow : (n : ℝ) ≤ (n : ℝ) ^ s.re := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn' hs.le
  rw [LSeries.norm_term_eq, ite_eq_right hn, Nat.cast_pow, Real.rpow_neg (by positivity),
    ← Real.sqrt_eq_rpow, Real.sqrt_sq (Nat.cast_nonneg _), ← mul_assoc, ← div_eq_mul_inv]
  exact (div_le_div_of_nonneg_left (norm_nonneg _) (zero_lt_one.trans_le hn') hpow).trans
    (div_le_div_of_nonneg_right (qLogCoeff_square_le hval n) (Nat.cast_nonneg _))

private lemma zeta_log_bound (hval : ∀ I, ξ I = 0 ∨ ξ I = 1 ∨ ξ I = -1)
    {M : ℝ} (hM : ∀ S : Finset ℕ, 0 ∉ S →
      ∑ n ∈ S, ((qLogCoeff (idealOne K) + qLogCoeff ξ) n).re *
        (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ M)
    {s : ℂ} (hs : 1 < s.re) : ‖LSeries (qLogCoeff (idealOne K)) s‖ ≤ 2 * M := by
  have hsum := (LSeriesSummable_qLogCoeff (norm_idealOne_le_one (K := K)) hs).norm
  refine (norm_tsum_le_tsum_norm hsum).trans (hsum.tsum_le_of_sum_le fun S => ?_)
  have hzero : ‖LSeries.term (qLogCoeff (idealOne K)) s 0‖ = 0 := by
    rw [LSeries.term_zero,norm_zero]
  rw [← Finset.sum_erase S hzero]
  have hS : 0 ∉ (S.erase 0).image (fun n => n ^ 2) := by
    intro h
    obtain ⟨n,hn,hne⟩ := Finset.mem_image.mp h
    exact pow_ne_zero 2 (Finset.mem_erase.mp hn).1 hne
  have h := hM _ hS
  rw [Finset.sum_image (Nat.pow_left_injective (by decide : 2 ≠ 0)).injOn] at h
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2))
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun _ hn => term_square_le hval hs (Finset.mem_erase.mp hn).1

/-- If an ideal character takes only quadratic values, holomorphy of the
product of its series and the zeta series would bound the latter at one. -/
lemma landau_ideal_bound (hξ : ∀ I, ‖ξ I‖ ≤ 1)
    (hval : ∀ I, ξ I = 0 ∨ ξ I = 1 ∨ ξ I = -1)
    {F : ℂ → ℂ} (hF_diff : DifferentiableOn ℂ F {s : ℂ | 0 < s.re})
    (hF : ∀ s : ℂ, 1 < s.re → F s =
      LSeries (qDirCoeff (idealOne K)) s * LSeries (qDirCoeff ξ) s) :
    ∃ M : ℝ, ∀ s : ℂ, 1 < s.re → ‖LSeries (qDirCoeff (idealOne K)) s‖ ≤ M := by
  let b := qLogCoeff (idealOne K) + qLogCoeff ξ
  have h1 := norm_idealOne_le_one (K := K)
  have hb_absc : LSeries.abscissaOfAbsConv b < (2 : ℝ) := by
    have hle : LSeries.abscissaOfAbsConv b ≤ 1 := by
      refine LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun s hs => ?_
      exact (LSeriesSummable_qLogCoeff h1 (s := s) hs).add
        (LSeriesSummable_qLogCoeff hξ (s := s) hs)
    exact lt_of_le_of_lt hle (by exact_mod_cast (by norm_num : (1 : ℝ) < 2))
  have hF_exp : F =ᶠ[𝓝 (2 : ℂ)] fun s => Complex.exp (LSeries b s) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (2 : ℂ) ∈ {z : ℂ | (1 : ℝ) < z.re} by norm_num)] with s hs
    rw [hF s hs, LSeries_qDirCoeff_eq_exp_qLogCoeff h1 hs,
      LSeries_qDirCoeff_eq_exp_qLogCoeff hξ hs, ← Complex.exp_add]
    congr 1
    exact (LSeries_add (LSeriesSummable_qLogCoeff h1 hs)
      (LSeriesSummable_qLogCoeff hξ hs)).symm
  obtain ⟨M,hM⟩ := landau_series_half_bound (qLogCoeff_pair_nonneg hval) hb_absc hF_diff hF_exp
  refine ⟨Real.exp (2 * M), fun s hs => ?_⟩
  rw [LSeries_qDirCoeff_eq_exp_qLogCoeff h1 hs, Complex.norm_exp, Real.exp_le_exp]
  exact (Complex.re_le_norm _).trans (zeta_log_bound hval hM hs)

end CMGoldNine
end
