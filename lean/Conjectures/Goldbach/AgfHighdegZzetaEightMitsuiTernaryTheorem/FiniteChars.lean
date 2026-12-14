import Conjectures.Goldbach.AgfHighdegZzetaEightMitsuiTernaryTheorem.ModePNT
import Conjectures.Goldbach.AgfHighdegZzetaEightMitsuiTernaryTheorem.CycloPNT
import Mathlib
import Conjectures.Goldbach.CosetLograngeAp
import Conjectures.Goldbach.AgfHighdegZzetaEightMitsuiTernaryTheorem.QCharBasic

section

/- Adapted for conductor eight from Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.SWPrincipal (Apache-2.0). -/

/-! The principal character omits the powers of prime ideals over the modulus.
All such powers of norm at most X divide one fixed power of the modulus ideal. -/

open NumberField Finset Filter
open scoped Classical
noncomputable section
namespace CMGold

variable (K : Type) [Field K] [NumberField K]

private lemma bad_prime_power_dvd {P : Ideal (𝓞 K)} (hP : Prime P) {k X : ℕ}
    (hx : Ideal.absNorm (P ^ k) ≤ X) {d : 𝓞 K} (hn : ¬ IsCoprime (P ^ k) (spanI d)) :
    P ^ k ∣ spanI d ^ ⌊Real.log (X : ℝ) / Real.log 2⌋₊ := by
  have hne : P ⊔ spanI d ≠ ⊤ := fun e => hn (Ideal.isCoprime_iff_sup_eq.mpr e).pow_left
  have he : P = P ⊔ spanI d :=
    ((Ideal.isPrime_of_prime hP).isMaximal hP.ne_zero).eq_of_le hne le_sup_left
  have hd : P ∣ spanI d := Ideal.dvd_iff_le.mpr (le_sup_right.trans_eq he.symm)
  have h2k : 2 ^ k ≤ X := by
    rw [map_pow] at hx
    exact (Nat.pow_le_pow_left (two_le_absNorm_of_prime hP) k).trans hx
  refine (pow_dvd_pow_of_dvd hd k).trans (pow_dvd_pow _ (Nat.le_floor ?_))
  rw [le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2)), ← Real.log_pow]
  exact Real.log_le_log (by positivity) (by exact_mod_cast h2k)

lemma vm_not_coprime_le_log (X : ℕ) (hX : 2 ≤ X) (d : 𝓞 K) (hd : d ≠ 0) :
    (∑ I ∈ (idealBall K X).filter (fun I => ¬ IsCoprime I (spanI d)), vm I) ≤
      Real.log (X : ℝ) / Real.log 2 * (nrm d : ℝ) := by
  let S := (idealBall K X).filter (fun I => ¬ IsCoprime I (spanI d))
  let m := ⌊Real.log (X : ℝ) / Real.log 2⌋₊
  have hm : spanI d ^ m ≠ 0 := pow_ne_zero _ (mt spanI_eq_zero.mp hd)
  have hsub : S.filter IsPrimePow ⊆ idealDivisors (spanI d ^ m) := by
    intro I hI
    obtain ⟨hi, hp⟩ := Finset.mem_filter.mp hI
    obtain ⟨P, k, hP, _, rfl⟩ := hp
    obtain ⟨hball, hbad⟩ := Finset.mem_filter.mp hi
    exact (mem_idealDivisors hm).mpr
      (bad_prime_power_dvd K hP (mem_idealBall.mp hball).2 hbad)
  have hsupport : ∀ I ∈ S, vm I ≠ 0 → IsPrimePow I := by
    intro I _ hv
    by_contra h
    exact hv (by rw [vm, dite_eq_right h])
  rw [← Finset.sum_filter_of_ne hsupport]
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun I _ _ => vm_nonneg I)).trans ?_
  rw [sum_idealDivisors_vm hm, map_pow, absNorm_spanI, Nat.cast_pow, Real.log_pow]
  have hl : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg
    (by exact_mod_cast (show 1 ≤ X by omega))
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact (mul_le_mul_of_nonneg_left (Real.log_le_self (Nat.cast_nonneg _))
    (Nat.cast_nonneg m)).trans
      (mul_le_mul_of_nonneg_right (Nat.floor_le (div_nonneg hl hl2.le)) (Nat.cast_nonneg _))

private lemma log_over_log_two_bound (B : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      |Real.log (X : ℝ) / Real.log 2| ≤ C * X / (Real.log (X : ℝ)) ^ B := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine extend_log_bound (fun X => Real.log (X : ℝ) / Real.log 2) B
    (M := 1 / Real.log 2) (by positivity) ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (OAI.LargePrimeGaps.eventually_log_rpow_le_rpow (B + 1) zero_lt_one),
    eventually_ge_atTop (2 : ℕ)] with X h hX
  have hl := Real.log_pos (by exact_mod_cast (show 1 < X from hX) : 1 < (X : ℝ))
  rw [Real.rpow_one, Real.rpow_add_one hl.ne'] at h
  rw [abs_of_pos (div_pos hl hl2), le_div_iff₀ (Real.rpow_pos_of_pos hl B)]
  calc
    _ = (1 / Real.log 2) * (Real.log (X : ℝ) ^ B * Real.log (X : ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)

theorem not_coprime_error (B : ℝ) (_hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X → ∀ d : 𝓞 K, d ≠ 0 →
      (∑ I ∈ (idealBall K X).filter (fun I => ¬ IsCoprime I (spanI d)), vm I) ≤
        C * nrm d * X / (Real.log (X : ℝ)) ^ B := by
  obtain ⟨C, hc, hlog⟩ := log_over_log_two_bound B
  refine ⟨C, hc, fun X hX d hd => (vm_not_coprime_le_log K X hX d hd).trans ?_⟩
  refine (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hlog X hX))
    (Nat.cast_nonneg (nrm d))).trans ?_
  exact le_of_eq (by ring)

private lemma principal_vm_sum (X : ℕ) (d : 𝓞 K) (ξ : Ideal (𝓞 K) → ℂ)
    (hξ : ∀ I, I ≠ 0 → ξ I = if IsCoprime I (spanI d) then 1 else 0) :
    (∑ I ∈ idealBall K X, (vm I : ℂ) * ξ I) - (X : ℂ) =
      ((((∑ I ∈ idealBall K X, vm I) - (X : ℝ)) -
        ∑ I ∈ (idealBall K X).filter (fun I => ¬ IsCoprime I (spanI d)), vm I : ℝ) : ℂ) := by
  have he : (∑ I ∈ idealBall K X, (vm I : ℂ) * ξ I) =
      ((∑ I ∈ (idealBall K X).filter (fun I => IsCoprime I (spanI d)), vm I : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun I hI => ?_
    rw [hξ I (mem_idealBall.mp hI).1]
    split <;> simp
  rw [he, ← Finset.sum_filter_add_sum_filter_not (idealBall K X)
    (fun I => IsCoprime I (spanI d)) vm, Complex.ofReal_sub, Complex.ofReal_sub,
    Complex.ofReal_natCast, Complex.ofReal_add]
  ring

variable (p : ℕ) [hp : Fact (p = 8)] [NeZero p] [hK : IsCyclotomicExtension {p} ℚ K]

include hp hK in
theorem cyclo_siegel_walfisz_principal : SWPrincipalEstimate K := by
  intro B hB
  obtain ⟨A, ha, hpit⟩ := cyclo_prime_ideal_theorem K p B hB
  obtain ⟨C, hc, hbad⟩ := not_coprime_error K B hB
  refine ⟨A + C, add_pos ha hc, fun X hX d hd ξ hξ => ?_⟩
  have hn : 1 ≤ (nrm d : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (nrm_eq_zero.not.mpr hd)
  have hl := Real.log_pos (by exact_mod_cast (show 1 < X from hX) : 1 < (X : ℝ))
  have hmain := (hpit X hX).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right ha.le hn) (Nat.cast_nonneg X))
    (Real.rpow_pos_of_pos hl B).le)
  rw [principal_vm_sum K X d ξ hξ, Complex.norm_real]
  refine (norm_sub_le _ _).trans ?_
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun I _ => vm_nonneg I)]
  refine (add_le_add hmain (hbad X hX d hd)).trans ?_
  exact le_of_eq (by ring)

end CMGold
end

end

section

/- Adapted for conductor eight from Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.SiegelTaylor (Apache-2.0). -/

/- Adapted from zc635, QGold5Siegel1, Apache-2.0. General Taylor estimates. -/
open Complex Real Filter Topology Set Finset MeasureTheory
open scoped BigOperators
noncomputable section
namespace CMGold

open scoped ComplexOrder in
/-- Exponential Taylor-coefficient positivity transfer around s = 2. -/
lemma signedTaylorCoeff_exp_ge {G : ℂ → ℂ} (hG : AnalyticAt ℂ G 2)
    (hG_nn : ∀ n : ℕ, 0 ≤ (-1 : ℂ) ^ n * iteratedDeriv n G 2) :
    (1 ≤ (Complex.exp (G 2)).re ∧ (Complex.exp (G 2)).im = 0) ∧
    (∀ n : ℕ, 0 ≤ (-1 : ℂ) ^ n * iteratedDeriv n (fun s => Complex.exp (G s)) 2) ∧
    (∀ n : ℕ, OAI.LargePrimeGaps.signedTaylorCoeff G n ≤
      OAI.LargePrimeGaps.signedTaylorCoeff (fun s => Complex.exp (G s)) n) := by
  let F : ℂ → ℂ := fun s => Complex.exp (G s)
  have hG2_nn : 0 ≤ (G 2).re ∧ (G 2).im = 0 := by
    have h0 := hG_nn 0
    simp only [pow_zero, one_mul, iteratedDeriv_zero] at h0
    have h0' := Complex.nonneg_iff.1 h0
    exact ⟨h0'.1, h0'.2.symm⟩
  have hF2 : 1 ≤ (F 2).re ∧ (F 2).im = 0 := by
    dsimp [F]
    rw [Complex.exp_re, Complex.exp_im, hG2_nn.2, Real.cos_zero, Real.sin_zero, mul_one, mul_zero]
    exact ⟨Real.one_le_exp hG2_nn.1, rfl⟩
  have hderiv_ev : deriv F =ᶠ[𝓝 (2 : ℂ)] fun s => deriv G s * F s := by
    filter_upwards [hG.eventually_analyticAt] with s hs
    have hd : HasDerivAt F (Complex.exp (G s) * deriv G s) s :=
      hs.differentiableAt.hasDerivAt.cexp
    rw [hd.deriv]; dsimp [F]; ring
  have hF_nn : ∀ n : ℕ, 0 ≤ (-1 : ℂ) ^ n * iteratedDeriv n F 2 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      cases n with
      | zero =>
        simp only [pow_zero, one_mul, iteratedDeriv_zero]
        exact Complex.nonneg_iff.2 ⟨by linarith only [hF2.1], hF2.2.symm⟩
      | succ m =>
        rw [iteratedDeriv_succ' (f := F), hderiv_ev.iteratedDeriv_eq]
        have hdg_cd : ContDiffAt ℂ m (deriv G) 2 := (hG.deriv.contDiffAt).of_le le_top
        have hF_cd : ContDiffAt ℂ m F 2 := ((hG.cexp).contDiffAt).of_le le_top
        change 0 ≤ (-1 : ℂ) ^ (m + 1) * iteratedDeriv m (deriv G * F) 2
        rw [iteratedDeriv_mul hdg_cd hF_cd, Finset.mul_sum]
        refine Finset.sum_nonneg fun i hi => ?_
        have him : i ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        have hpow : (-1 : ℂ) ^ (m + 1) = (-1 : ℂ) ^ (i + 1) * (-1 : ℂ) ^ (m - i) := by
          rw [← pow_add]; congr 1; omega
        have hterm : (-1 : ℂ) ^ (m + 1) *
            ((m.choose i : ℂ) * iteratedDeriv i (deriv G) 2 * iteratedDeriv (m - i) F 2) =
            (m.choose i : ℂ) *
              ((-1 : ℂ) ^ (i + 1) * iteratedDeriv (i + 1) G 2) *
              ((-1 : ℂ) ^ (m - i) * iteratedDeriv (m - i) F 2) := by
          rw [hpow, ← iteratedDeriv_succ']; ring
        rw [hterm]
        have hch : (0 : ℂ) ≤ (m.choose i : ℂ) :=
          Complex.nonneg_iff.2 ⟨Nat.cast_nonneg _, by simp⟩
        exact mul_nonneg (mul_nonneg hch (hG_nn (i + 1))) (ih (m - i) (by omega))
  refine ⟨hF2, hF_nn, fun n => ?_⟩
  cases n with
  | zero =>
    unfold OAI.LargePrimeGaps.signedTaylorCoeff
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, iteratedDeriv_zero]
    rw [Complex.exp_re, hG2_nn.2, Real.cos_zero, mul_one]
    linarith only [Real.add_one_le_exp (G 2).re]
  | succ m =>
    unfold OAI.LargePrimeGaps.signedTaylorCoeff
    have hfac_pos : (0 : ℝ) < ((m + 1).factorial : ℝ)⁻¹ := by positivity
    have hre_eq : ∀ H : ℂ → ℂ,
        (((-1 : ℂ) ^ (m + 1) * (((m + 1).factorial : ℂ)⁻¹) * iteratedDeriv (m + 1) H 2)).re =
        (((m + 1).factorial : ℝ)⁻¹) * ((-1 : ℂ) ^ (m + 1) * iteratedDeriv (m + 1) H 2).re := by
      intro H
      have : (-1 : ℂ) ^ (m + 1) * (((m + 1).factorial : ℂ)⁻¹) * iteratedDeriv (m + 1) H 2 =
          ((((m + 1).factorial : ℝ)⁻¹ : ℝ) : ℂ) * ((-1 : ℂ) ^ (m + 1) * iteratedDeriv (m + 1) H 2) := by
        push_cast; ring
      rw [this, Complex.re_ofReal_mul]
    rw [hre_eq G, hre_eq F]
    refine mul_le_mul_of_nonneg_left ?_ hfac_pos.le
    rw [iteratedDeriv_succ' (f := F), hderiv_ev.iteratedDeriv_eq]
    have hdg_cd : ContDiffAt ℂ m (deriv G) 2 := (hG.deriv.contDiffAt).of_le le_top
    have hF_cd : ContDiffAt ℂ m F 2 := ((hG.cexp).contDiffAt).of_le le_top
    change ((-1 : ℂ) ^ (m + 1) * iteratedDeriv (m + 1) G 2).re ≤
      ((-1 : ℂ) ^ (m + 1) * iteratedDeriv m (deriv G * F) 2).re
    rw [iteratedDeriv_mul hdg_cd hF_cd, Finset.mul_sum, Complex.re_sum]
    have hmem : m ∈ Finset.range (m + 1) := Finset.mem_range.2 (Nat.lt_succ_self m)
    have hterm_nn : ∀ i ∈ Finset.range (m + 1),
        0 ≤ ((-1 : ℂ) ^ (m + 1) *
          ((m.choose i : ℂ) * iteratedDeriv i (deriv G) 2 * iteratedDeriv (m - i) F 2)).re := by
      intro i hi
      have him : i ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      have hpow : (-1 : ℂ) ^ (m + 1) = (-1 : ℂ) ^ (i + 1) * (-1 : ℂ) ^ (m - i) := by
        rw [← pow_add]; congr 1; omega
      have hterm : (-1 : ℂ) ^ (m + 1) *
          ((m.choose i : ℂ) * iteratedDeriv i (deriv G) 2 * iteratedDeriv (m - i) F 2) =
          (m.choose i : ℂ) *
            ((-1 : ℂ) ^ (i + 1) * iteratedDeriv (i + 1) G 2) *
            ((-1 : ℂ) ^ (m - i) * iteratedDeriv (m - i) F 2) := by
        rw [hpow, ← iteratedDeriv_succ']; ring
      rw [hterm]
      have hch : (0 : ℂ) ≤ (m.choose i : ℂ) :=
        Complex.nonneg_iff.2 ⟨Nat.cast_nonneg _, by simp⟩
      exact (Complex.nonneg_iff.1 (mul_nonneg (mul_nonneg hch (hG_nn (i + 1))) (hF_nn (m - i)))).1
    have hsingle := Finset.single_le_sum hterm_nn hmem
    refine le_trans ?_ hsingle
    simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, iteratedDeriv_zero,
      ← iteratedDeriv_succ']
    have hreG : (0 : ℝ) ≤ ((-1 : ℂ) ^ (m + 1) * iteratedDeriv (m + 1) G 2).re :=
      (Complex.nonneg_iff.1 (hG_nn (m + 1))).1
    have himG : ((-1 : ℂ) ^ (m + 1) * iteratedDeriv (m + 1) G 2).im = 0 :=
      (Complex.nonneg_iff.1 (hG_nn (m + 1))).2.symm
    have hmul_eq : ((-1 : ℂ) ^ (m + 1) * (iteratedDeriv (m + 1) G 2 * F 2)).re =
        ((-1 : ℂ) ^ (m + 1) * iteratedDeriv (m + 1) G 2).re * (F 2).re := by
      rw [← mul_assoc, Complex.mul_re, himG, hF2.2, mul_zero, sub_zero]
    rw [hmul_eq]
    nlinarith only [hreG, hF2.1]

open scoped ComplexOrder in
lemma finite_sum_le_signedTaylorCoeff_LSeries {b : ℕ → ℂ}
    (hb : ∀ n, 0 ≤ b n) (hc : LSeries.abscissaOfAbsConv b < (2 : ℝ))
    (m : ℕ) (S : Finset ℕ) (hS0 : 0 ∉ S) :
    ∑ n ∈ S, (b n).re * (Real.log (n : ℝ)) ^ m / ((m.factorial : ℝ) * (n : ℝ) ^ 2) ≤
      OAI.LargePrimeGaps.signedTaylorCoeff (LSeries b) m := by
  have hc2 : LSeries.abscissaOfAbsConv b < (2 : ℂ).re := by simpa using hc
  unfold OAI.LargePrimeGaps.signedTaylorCoeff
  rw [LSeries_iteratedDeriv m hc2]
  have hsign : (-1 : ℂ) ^ m * (m.factorial : ℂ)⁻¹ * ((-1 : ℂ) ^ m * LSeries (LSeries.logMul^[m] b) 2) =
      (((m.factorial : ℝ)⁻¹ : ℝ) : ℂ) * LSeries (LSeries.logMul^[m] b) 2 := by
    have h1 : (-1 : ℂ) ^ m * (-1 : ℂ) ^ m = 1 := by rw [← mul_pow]; simp
    calc (-1 : ℂ) ^ m * (m.factorial : ℂ)⁻¹ * ((-1 : ℂ) ^ m * LSeries (LSeries.logMul^[m] b) 2)
        = ((-1 : ℂ) ^ m * (-1 : ℂ) ^ m) * ((m.factorial : ℂ)⁻¹ * LSeries (LSeries.logMul^[m] b) 2) := by ring
      _ = (((m.factorial : ℝ)⁻¹ : ℝ) : ℂ) * LSeries (LSeries.logMul^[m] b) 2 := by rw [h1, one_mul]; push_cast; ring
  rw [hsign, Complex.re_ofReal_mul]
  have hs_log : LSeriesSummable (LSeries.logMul^[m] b) 2 := by
    apply LSeriesSummable_of_abscissaOfAbsConv_lt_re
    rw [LSeries.abscissaOfAbsConv_logPowMul]
    exact hc2
  rw [LSeries, Complex.re_tsum hs_log]
  have hterm_re : ∀ n : ℕ, (LSeries.term (LSeries.logMul^[m] b) 2 n).re =
      if n = 0 then 0 else (b n).re * (Real.log (n : ℝ)) ^ m / (n : ℝ) ^ 2 := by
    intro n
    by_cases hn : n = 0
    · subst hn; simp [LSeries.term]
    · simp only [LSeries.term_of_ne_zero hn, ite_eq_right hn]
      have hiter : ∀ k : ℕ, (LSeries.logMul^[k] b) n = (((Real.log (n : ℝ)) ^ k : ℝ) : ℂ) * b n := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Function.iterate_succ_apply', LSeries.logMul, ih,
            ← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg n)]
          push_cast; ring
      have hb_im : (b n).im = 0 := (Complex.nonneg_iff.1 (hb n)).2.symm
      have hb_real : b n = ((b n).re : ℂ) := Complex.ext rfl (by simp [hb_im])
      have hpow2 : (n : ℂ) ^ (2 : ℂ) = (((n : ℝ) ^ 2 : ℝ) : ℂ) := by
        rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]; push_cast; rfl
      rw [hiter m, hb_real, hpow2, ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.ofReal_re]
      simp only [Complex.ofReal_re]
      ring
  have hsum_le : ∑ n ∈ S, (LSeries.term (LSeries.logMul^[m] b) 2 n).re ≤
      ∑' n : ℕ, (LSeries.term (LSeries.logMul^[m] b) 2 n).re := by
    refine (Complex.reCLM.hasSum hs_log.hasSum).summable.sum_le_tsum S fun n _ => ?_
    rw [hterm_re n]
    split_ifs with hn
    · exact le_rfl
    · have hb_re : 0 ≤ (b n).re := (Complex.nonneg_iff.1 (hb n)).1
      have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn)
      positivity
  calc ∑ n ∈ S, (b n).re * (Real.log (n : ℝ)) ^ m / ((m.factorial : ℝ) * (n : ℝ) ^ 2)
      = (m.factorial : ℝ)⁻¹ * ∑ n ∈ S, (LSeries.term (LSeries.logMul^[m] b) 2 n).re := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n hn => ?_
        have hn0 : n ≠ 0 := fun h => hS0 (h ▸ hn)
        rw [hterm_re n, ite_eq_right hn0]
        field_simp
    _ ≤ (m.factorial : ℝ)⁻¹ * ∑' n : ℕ, (LSeries.term (LSeries.logMul^[m] b) 2 n).re :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)

lemma tendsto_sum_finset {ι : Type*} [DecidableEq ι] (S : Finset ι) {f : ι → ℕ → ℝ} {l : ι → ℝ}
    (h : ∀ i ∈ S, Tendsto (f i) atTop (𝓝 (l i))) :
    Tendsto (fun M => ∑ i ∈ S, f i M) atTop (𝓝 (∑ i ∈ S, l i)) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

end CMGold
end

end

section

/- Adapted for conductor eight from Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.SiegelResidue (Apache-2.0). -/

/- Adapted from zc635, QGold5Siegel2, Apache-2.0.
The Taylor disk has variable radius to accommodate arbitrary extension degrees. -/
open scoped BigOperators Classical
open Complex Real MeasureTheory Filter Topology
noncomputable section
namespace CMGold

private lemma residue_polynomial_lower {a : ℕ → ℝ} {R A Q z ε τ : ℝ}
    (hτ : 0 < τ) (hτ1 : τ ≤ 1 / 16)
    (hA : 0 ≤ A) (hQ : 2 ≤ Q) (hQA : 2 * (A / τ) ≤ Q)
    (hz : 1 < z) (hz1 : z ≤ 1 + 2 * τ) (hzε : (5 / τ) * (z - 1) ≤ ε)
    (hb : ∀ n, |a n| ≤ (A * Q ^ 2) / (1 + 4 * τ) ^ n)
    (ha0 : 1 - R ≤ a 0) (ha : ∀ n, -R ≤ a n)
    (hv : (∑' n : ℕ, a n * z ^ n) ≤ R / (z - 1)) :
    ((z - 1) / (2 * z)) * Q ^ (-ε) ≤ R := by
  have hQ0 : 0 < Q := by linarith only [hQ]
  have hlogQ : 0 < Real.log Q := Real.log_pos (by linarith only [hQ])
  have hz0 : 0 < z := by linarith only [hz]
  let N : ℕ := ⌈(5 / τ) * Real.log Q⌉₊
  have hNlo : (5 / τ) * Real.log Q ≤ (N : ℝ) := Nat.le_ceil _
  have hNhi : (N : ℝ) < (5 / τ) * Real.log Q + 1 := Nat.ceil_lt_add_one (by positivity)
  have hN1 : 1 ≤ N := by
    have : 0 < (N : ℝ) := lt_of_lt_of_le (by positivity) hNlo
    exact Nat.one_le_iff_ne_zero.2 (by exact_mod_cast this.ne')
  have hρ : 0 < z / (1 + 4 * τ) := by positivity
  have hρ1 : z / (1 + 4 * τ) ≤ 1 - τ := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [hz1, hτ1, hτ]
  have hlogρ : Real.log (z / (1 + 4 * τ)) ≤ -τ := by
    linarith only [Real.log_le_sub_one_of_pos hρ, hρ1]
  have hdecay : (z / (1 + 4 * τ)) ^ N ≤ Q ^ (-5 : ℝ) := by
    calc (z / (1 + 4 * τ)) ^ N
        = Real.exp (Real.log (z / (1 + 4 * τ)) * (N : ℝ)) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos hρ]
      _ ≤ Real.exp ((-τ) * ((5 / τ) * Real.log Q)) := by
          apply Real.exp_le_exp.2
          exact (mul_le_mul_of_nonneg_right hlogρ (Nat.cast_nonneg _)).trans
            (mul_le_mul_of_nonpos_left hNlo (neg_nonpos.mpr hτ.le))
      _ = Q ^ (-5 : ℝ) := by
          rw [Real.rpow_def_of_pos hQ0]
          congr 1
          field_simp
  have htail : (A * Q ^ 2) * (z / (1 + 4 * τ)) ^ N / (1 - z / (1 + 4 * τ)) ≤ 1 / 2 := by
    have hden : τ ≤ 1 - z / (1 + 4 * τ) := by linarith only [hρ1]
    have hQ5 : Q ^ (-5 : ℝ) = (Q ^ 5)⁻¹ := by
      rw [show (-5 : ℝ) = -((5 : ℕ) : ℝ) by norm_num, Real.rpow_neg hQ0.le, Real.rpow_natCast]
    calc (A * Q ^ 2) * (z / (1 + 4 * τ)) ^ N / (1 - z / (1 + 4 * τ))
        ≤ (A * Q ^ 2) * Q ^ (-5 : ℝ) / τ :=
          div_le_div₀ (by positivity)
            (mul_le_mul_of_nonneg_left hdecay (by positivity)) hτ hden
      _ = (A / τ) / Q ^ 3 := by rw [hQ5]; field_simp [hQ0.ne']
      _ ≤ (Q / 2) / Q ^ 3 := div_le_div_of_nonneg_right (by linarith only [hQA]) (by positivity)
      _ ≤ 1 / 2 := by
          rw [div_le_iff₀ (pow_pos hQ0 3)]
          have : 1 ≤ Q ^ 2 := by nlinarith only [hQ]
          nlinarith only [hQ0, this]
  have hres := OAI.LargePrimeGaps.residue_lower_bound_of_taylor
    (by positivity : 0 ≤ A * Q ^ 2) (by positivity : (0 : ℝ) < 1 + 4 * τ) hz
    (by linarith only [hz1, hτ]) hb ha0 ha hN1 hv htail
  have hzN : z ^ N ≤ z * Q ^ ε := by
    have hlogz : Real.log z ≤ z - 1 := Real.log_le_sub_one_of_pos hz0
    have hlogz_pos : 0 < Real.log z := Real.log_pos hz
    calc z ^ N
        = Real.exp (Real.log z * (N : ℝ)) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos hz0]
      _ ≤ Real.exp (Real.log z * ((5 / τ) * Real.log Q + 1)) :=
          Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hNhi.le hlogz_pos.le)
      _ = Real.exp (Real.log z) * Real.exp ((5 / τ) * Real.log z * Real.log Q) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ z * Real.exp (ε * Real.log Q) := by
          rw [Real.exp_log hz0]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hz0.le
          exact mul_le_mul_of_nonneg_right
            ((mul_le_mul_of_nonneg_left hlogz (by positivity : 0 ≤ 5 / τ)).trans hzε) hlogQ.le
      _ = z * Q ^ ε := by rw [Real.rpow_def_of_pos hQ0, mul_comm (Real.log Q) ε]
  have hR_nn : 0 ≤ R := by
    have : 0 < (z - 1) / 2 := by linarith only [hz]
    have : 0 < R * z ^ N := lt_of_lt_of_le this hres
    exact le_of_lt (pos_of_mul_pos_left this (pow_nonneg hz0.le N))
  have hQeps_pos : 0 < Q ^ ε := Real.rpow_pos_of_pos hQ0 ε
  rw [Real.rpow_neg hQ0.le]
  calc ((z - 1) / (2 * z)) * (Q ^ ε)⁻¹
      = ((z - 1) / 2) / (z * Q ^ ε) := by field_simp [hz0.ne', hQeps_pos.ne']
    _ ≤ (R * z ^ N) / (z * Q ^ ε) := div_le_div_of_nonneg_right hres (by positivity)
    _ ≤ (R * (z * Q ^ ε)) / (z * Q ^ ε) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hzN hR_nn) (by positivity)
    _ = R := mul_div_cancel_right₀ R (by positivity)


/-- Regularize the product at its simple pole and control its boundary values. -/
private lemma regularized_bound {F P : ℂ → ℂ} {B L τ : ℝ}
    (hτ : 0 < τ) (hτ1 : τ ≤ 1 / 16)
    (hF : Differentiable ℂ F)
    (hL : 0 ≤ L) (hf : ∀ s ∈ Metric.closedBall (2 : ℂ) (7 / 4 : ℝ), ‖F s‖ ≤ L)
    (hP : DifferentiableOn ℂ P {s : ℂ | 1 - 8 * τ < s.re}) (_hB : 0 ≤ B)
    (hb : ∀ s ∈ Metric.closedBall (2 : ℂ) (1 + 4 * τ), ‖P s‖ ≤ B) :
    let Q : ℂ → ℂ := fun s => F s * P s
    let H : ℂ → ℂ := OAI.LargePrimeGaps.regularizedZetaProduct Q
    DiffContOnCl ℂ H (Metric.ball 2 (1 + 4 * τ)) ∧
      ∀ s ∈ Metric.sphere (2 : ℂ) (1 + 4 * τ), ‖H s‖ ≤ (17 * L + (2 * L) / (4 * τ)) * B := by
  intro Q H
  have hQ_diff : DifferentiableOn ℂ Q {s : ℂ | 1 - 8 * τ < s.re} :=
    hF.differentiableOn.mul hP
  have hball_sub_re : ∀ s ∈ Metric.closedBall (2 : ℂ) (1 + 4 * τ), 1 - 8 * τ < s.re := by
    intro s hs
    have hdist : ‖s - 2‖ ≤ 1 + 4 * τ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hs
    have h := Complex.re_le_norm (2 - s)
    rw [Complex.sub_re, norm_sub_rev] at h
    simp only [Complex.re_ofNat] at h
    linarith only [h, hdist, hτ]
  have hsub : Metric.closedBall (2 : ℂ) (1 + 4 * τ) ⊆ Metric.closedBall (2 : ℂ) (7 / 4 : ℝ) :=
    Metric.closedBall_subset_closedBall (by linarith only [hτ1])
  have hH_diff : DifferentiableOn ℂ H {s : ℂ | 1 - 8 * τ < s.re} := by
    have hs1 : {s : ℂ | 1 - 8 * τ < s.re} ∈ 𝓝 (1 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (show (1 : ℂ) ∈ {z : ℂ | 1 - 8 * τ < z.re} by simp; linarith only [hτ])
    have hd := (Complex.differentiableOn_dslope hs1).2 hQ_diff
    have hz : DifferentiableOn ℂ OAI.LargePrimeGaps.zetaRegular {s : ℂ | 1 - 8 * τ < s.re} :=
      fun s hs => by
        change 1 - 8 * τ < s.re at hs
        exact (OAI.LargePrimeGaps.zetaRegular_differentiableAt
          (by linarith only [hs, hτ1])).differentiableWithinAt
    exact (hz.mul hQ_diff).add hd
  refine ⟨?_, ?_⟩
  · apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ (by positivity : (1 + 4 * τ) ≠ 0)]
    exact hH_diff.mono fun s hs => hball_sub_re s hs
  · intro s hs
    have hs_cb : s ∈ Metric.closedBall (2 : ℂ) (1 + 4 * τ) := Metric.sphere_subset_closedBall hs
    have hs_dist2 : ‖s - 2‖ = 1 + 4 * τ := by simpa [Metric.mem_sphere, dist_eq_norm] using hs
    have hs_dist1 : 4 * τ ≤ ‖s - 1‖ := by
      have htri := norm_add_le (s - 1) (-1 : ℂ)
      rw [show (s - 1) + (-1 : ℂ) = s - 2 by ring, norm_neg, norm_one] at htri
      linarith only [htri, hs_dist2]
    have hs1 : s ≠ 1 := fun h => by
      rw [h, sub_self, norm_zero] at hs_dist1
      linarith only [hτ, hs_dist1]
    have h1 : (1 : ℂ) ∈ Metric.closedBall (2 : ℂ) (1 + 4 * τ) := by
      norm_num [Metric.mem_closedBall, dist_eq_norm]
      linarith only [hτ]
    have hQs : ‖Q s‖ ≤ L * B := by
      dsimp [Q]; rw [norm_mul]
      exact mul_le_mul (hf s (hsub hs_cb)) (hb s hs_cb) (norm_nonneg _) hL
    have hQ1 : ‖Q 1‖ ≤ L * B := by
      dsimp [Q]; rw [norm_mul]
      exact mul_le_mul (hf 1 (hsub h1)) (hb 1 h1) (norm_nonneg _) hL
    have hzeta : ‖OAI.LargePrimeGaps.zetaRegular s‖ ≤ 17 :=
      OAI.LargePrimeGaps.zetaRegular_norm_le_seventeen (hsub hs_cb)
    have hdslope : ‖dslope Q 1 s‖ ≤ (2 * L) / (4 * τ) * B := by
      rw [dslope_of_ne Q hs1, slope_def_field, norm_div]
      calc ‖Q s - Q 1‖ / ‖s - 1‖
          ≤ (‖Q s‖ + ‖Q 1‖) / (4 * τ) :=
            div_le_div₀ (by positivity) (norm_sub_le _ _) (by positivity) hs_dist1
        _ ≤ (L * B + L * B) / (4 * τ) :=
            div_le_div_of_nonneg_right (add_le_add hQs hQ1) (by positivity)
        _ = (2 * L) / (4 * τ) * B := by ring
    dsimp [H, OAI.LargePrimeGaps.regularizedZetaProduct]
    calc ‖OAI.LargePrimeGaps.zetaRegular s * Q s + dslope Q 1 s‖
        ≤ ‖OAI.LargePrimeGaps.zetaRegular s‖ * ‖Q s‖ + ‖dslope Q 1 s‖ := by
          rw [← norm_mul]; exact norm_add_le _ _
      _ ≤ 17 * (L * B) + (2 * L) / (4 * τ) * B :=
          (add_le_add (mul_le_mul hzeta hQs (norm_nonneg _) (by norm_num)) hdslope)
      _ = (17 * L + (2 * L) / (4 * τ)) * B := by ring

set_option maxHeartbeats 600000 in
/-- Master residue lower bound for Z * P = exp(LSeries b) with P(β) ≥ 0. -/
lemma siegel_residue_lower {Z F P : ℂ → ℂ} {b : ℕ → ℂ} {A Q β β0 η L τ : ℝ}
    (hZ : ∀ s, Z s = riemannZeta s * F s) (hF : Differentiable ℂ F)
    (hF1 : (F 1).im = 0) (hτ : 0 < τ) (hτ1 : τ ≤ 1 / 16)
    (hL : 0 ≤ L) (hf : ∀ s ∈ Metric.closedBall (2 : ℂ) (7 / 4 : ℝ), ‖F s‖ ≤ L)
    (hβ0_neg : ∀ x : ℝ, β0 ≤ x → x < 1 → (Z (x : ℂ)).im = 0 ∧ (Z (x : ℂ)).re < 0)
    (hP_diff : DifferentiableOn ℂ P {s : ℂ | 1 - 8 * τ < s.re})
    (hP_bnd : ∀ s ∈ Metric.closedBall (2 : ℂ) (1 + 4 * τ), ‖P s‖ ≤ A * Q ^ 2)
    (hP_im : ∀ x : ℝ, 1 - 8 * τ < x → (P (x : ℂ)).im = 0)
    (hF_exp : ∀ s : ℂ, 1 < s.re → Z s * P s = Complex.exp (LSeries b s))
    (hb_nn : ∀ n : ℕ, 0 ≤ (b n).re ∧ (b n).im = 0)
    (hb_absc : LSeries.abscissaOfAbsConv b < (2 : ℝ))
    (hA : 0 ≤ A) (hQ : 2 ≤ Q) (hQA : 2 * (((17 * L + (2 * L) / (4 * τ)) * A) / τ) ≤ Q)
    (hβ_lo : max (1 - 2 * τ) β0 ≤ β) (hβ_lt1 : β < 1) (hβη : (5 / τ) * (1 - β) ≤ η)
    (hPβ : 0 ≤ (P (β : ℂ)).re) :
    ((1 - β) / (2 * (2 - β))) * Q ^ (-η) ≤ (F 1).re * (P 1).re := by
  let R0 : ℝ := (F 1).re
  let Qfun : ℂ → ℂ := fun s => F s * P s
  let H : ℂ → ℂ := OAI.LargePrimeGaps.regularizedZetaProduct Qfun
  let R : ℝ := R0 * (P 1).re
  have hQ1_eq : Qfun 1 = (R : ℂ) := by
    have hc : F 1 = ((F 1).re : ℂ) :=
      Complex.ext rfl (by simp [hF1])
    have hp_im1 : (P 1).im = 0 := by simpa using hP_im 1 (by linarith only [hτ])
    have hp : P 1 = ((P 1).re : ℂ) := Complex.ext rfl (by simp [hp_im1])
    dsimp [Qfun, R, R0]
    rw [Complex.ofReal_mul, ← hc, ← hp]
  have hH_bnd := regularized_bound hτ hτ1 hF hL hf hP_diff (by positivity : 0 ≤ A * Q ^ 2) hP_bnd
  have ha_bnd : ∀ n : ℕ, |OAI.LargePrimeGaps.signedTaylorCoeff H n| ≤
      (((17 * L + (2 * L) / (4 * τ)) * A) * Q ^ 2) / (1 + 4 * τ) ^ n := by
    intro n
    have h := OAI.LargePrimeGaps.signedTaylorCoeff_norm_bound
      (by positivity : (0 : ℝ) < 1 + 4 * τ) hH_bnd.1 hH_bnd.2 n
    simpa only [mul_assoc] using h
  open scoped ComplexOrder in
  have hb_co : ∀ n : ℕ, 0 ≤ b n := fun n => Complex.nonneg_iff.2 ⟨(hb_nn n).1, (hb_nn n).2.symm⟩
  have hG_an : AnalyticAt ℂ (LSeries b) 2 := LSeries_analyticOnNhd b 2 (by simpa using hb_absc)
  open scoped ComplexOrder in
  have hG_nn : ∀ n : ℕ, 0 ≤ (-1 : ℂ) ^ n * iteratedDeriv n (LSeries b) 2 :=
    fun n => LSeries.iteratedDeriv_alternating hb_co hb_absc n
  have hexp_ge := signedTaylorCoeff_exp_ge hG_an hG_nn
  have hH_ev : H =ᶠ[𝓝 (2 : ℂ)] fun s => Complex.exp (LSeries b s) - (R : ℂ) / (s - 1) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (2 : ℂ) ∈ {z : ℂ | (1 : ℝ) < z.re} by norm_num)] with s hs
    have hs0 : 0 < s.re := by linarith only [hs]
    have hs1 : s ≠ 1 := fun h => by rw [h] at hs; norm_num at hs
    rw [show H s = riemannZeta s * Qfun s - Qfun 1 / (s - 1) from
      OAI.LargePrimeGaps.regularizedZetaProduct_eq hs0 hs1, hQ1_eq]
    have hmul : riemannZeta s * Qfun s = Z s * P s := by dsimp [Qfun]; rw [hZ]; ring
    rw [hmul, hF_exp s hs]
  have hP_pole_an : AnalyticAt ℂ (fun s : ℂ => (R : ℂ) / (s - 1)) 2 :=
    analyticAt_const.div (analyticAt_id.sub analyticAt_const) (by norm_num)
  have ha0 : 1 - R ≤ OAI.LargePrimeGaps.signedTaylorCoeff H 0 := by
    unfold OAI.LargePrimeGaps.signedTaylorCoeff
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, iteratedDeriv_zero]
    rw [hH_ev.self_of_nhds]
    simp only [show (2 : ℂ) - 1 = 1 by norm_num, div_one, Complex.sub_re, Complex.ofReal_re]
    linarith only [hexp_ge.1.1]
  have ha_ge : ∀ n : ℕ, -R ≤ OAI.LargePrimeGaps.signedTaylorCoeff H n := by
    intro n
    have heq : OAI.LargePrimeGaps.signedTaylorCoeff H n =
        OAI.LargePrimeGaps.signedTaylorCoeff (fun s => Complex.exp (LSeries b s) - (R : ℂ) / (s - 1)) n := by
      unfold OAI.LargePrimeGaps.signedTaylorCoeff
      rw [hH_ev.iteratedDeriv_eq]
    have hexp_an : AnalyticAt ℂ (fun s => Complex.exp (LSeries b s)) 2 := hG_an.cexp
    rw [heq, OAI.LargePrimeGaps.signedTaylorCoeff_sub hexp_an hP_pole_an,
      OAI.LargePrimeGaps.signedTaylorCoeff_pole]
    have hnn : 0 ≤ OAI.LargePrimeGaps.signedTaylorCoeff (fun s => Complex.exp (LSeries b s)) n :=
      (OAI.LargePrimeGaps.signedTaylorCoeff_LSeries_nonneg hb_co hb_absc n).trans (hexp_ge.2.2 n)
    linarith only [hnn]
  let z : ℝ := 2 - β
  have hz1 : 1 < z := by dsimp [z]; linarith only [hβ_lt1]
  have hz_up : z ≤ 1 + 2 * τ := by dsimp [z]; linarith only [le_max_left (1 - 2 * τ) β0, hβ_lo]
  have hz_sub : z - 1 = 1 - β := by dsimp [z]; ring
  have hsum := OAI.LargePrimeGaps.signedTaylorCoeff_hasSum hH_bnd.1.differentiableOn
    (z := z) (by rw [abs_of_pos (by linarith only [hz1])]; linarith only [hz_up, hτ])
  have hval : ∑' n : ℕ, OAI.LargePrimeGaps.signedTaylorCoeff H n * z ^ n ≤ R / (z - 1) := by
    rw [hsum.tsum_eq, show (2 - z : ℝ) = β by dsimp [z]; ring]
    have hβ0' : 0 < (β : ℂ).re := by simp; linarith only [le_max_left (1 - 2 * τ) β0, hβ_lo, hτ1]
    have hβ1' : (β : ℂ) ≠ 1 := by exact_mod_cast hβ_lt1.ne
    have hreg_eq : OAI.LargePrimeGaps.regularizedZetaProduct Qfun (β : ℂ) =
        riemannZeta (β : ℂ) * Qfun (β : ℂ) - Qfun 1 / ((β : ℂ) - 1) :=
      OAI.LargePrimeGaps.regularizedZetaProduct_eq hβ0' hβ1'
    change (OAI.LargePrimeGaps.regularizedZetaProduct Qfun (β : ℂ)).re ≤ R / (z - 1)
    rw [hreg_eq, hQ1_eq]
    have hqz_re := hβ0_neg β ((le_max_right (1 - 2 * τ) β0).trans hβ_lo) hβ_lt1
    have hprod_re : (riemannZeta (β : ℂ) * Qfun (β : ℂ)).re ≤ 0 := by
      have hmul : riemannZeta (β : ℂ) * Qfun (β : ℂ) = Z (β : ℂ) * P (β : ℂ) := by
        dsimp [Qfun]; rw [hZ]; ring
      rw [hmul, Complex.mul_re, hqz_re.1, hP_im β (by linarith only [le_max_left (1 - 2 * τ) β0, hβ_lo, hτ]),
        mul_zero, sub_zero]
      exact mul_nonpos_of_nonpos_of_nonneg hqz_re.2.le hPβ
    have hpole_re : ((R : ℂ) / ((β : ℂ) - 1)).re = -(R / (z - 1)) := by
      have : (R : ℂ) / ((β : ℂ) - 1) = ((-(R / (z - 1)) : ℝ) : ℂ) := by
        rw [hz_sub]; push_cast
        have hne : (β : ℂ) - 1 ≠ 0 := sub_ne_zero.2 hβ1'
        have hne' : (1 : ℂ) - (β : ℂ) ≠ 0 := by intro h; exact hne (by linear_combination -h)
        field_simp [hne, hne']; ring
      rw [this, Complex.ofReal_re]
    rw [Complex.sub_re, hpole_re]
    linarith only [hprod_re]
  have hres := residue_polynomial_lower (ε := η) hτ hτ1 (by positivity : 0 ≤ (17 * L + (2 * L) / (4 * τ)) * A) hQ hQA hz1 hz_up
    (by rw [hz_sub]; exact hβη) ha_bnd ha0 ha_ge hval
  simpa only [hz_sub, z, R, R0] using hres

end CMGold
end

end

section

/- Adapted for conductor eight from Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.FiniteChars (Apache-2.0). -/

/- Adapted from zc635, QGold5Characters and QGold5Siegel2 (Apache-2.0).
Generalized to rings of integers. The unit lifting argument only needs
a finite source ring. -/
open NumberField
open scoped BigOperators Classical
open Complex Real Finset
noncomputable section
namespace CMGold

variable {K : Type} [Field K] [NumberField K]

/-- A positive power of an element of a finite ring is idempotent. -/
private lemma qIdempotentPower {R : Type} [CommRing R] [Finite R] (x : R) :
    ∃ n : ℕ, 0 < n ∧ x ^ n * x ^ n = x ^ n := by
  obtain ⟨a,b,hne,heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun i : ℕ => x ^ (2 ^ i))
  obtain ⟨i,j,hij,hij'⟩ : ∃ i j : ℕ, i < j ∧ x ^ (2 ^ i) = x ^ (2 ^ j) := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨a,b,h,heq⟩
    · exact ⟨b,a,h,heq.symm⟩
  have h2 : (2 : ℕ) ^ i * 2 ≤ 2 ^ j := by
    rw [← pow_succ]
    exact Nat.pow_le_pow_right (by norm_num) hij
  let n := (2 : ℕ) ^ j - 2 ^ i
  have hn : (2 : ℕ) ^ i ≤ n := by dsimp [n]; omega
  have hpos : (0 : ℕ) < 2 ^ i := by positivity
  refine ⟨n, hpos.trans_le hn, ?_⟩
  have hfix : x ^ (2 ^ i) * x ^ n = x ^ (2 ^ i) := by
    rw [← pow_add, show (2 : ℕ) ^ i + n = 2 ^ j by dsimp [n]; omega, ← hij']
  obtain ⟨t,ht⟩ := pow_dvd_pow x hn
  calc
    _ = (x ^ (2 ^ i) * x ^ n) * t := by rw [ht]; ring
    _ = _ := by rw [hfix, ← ht]

/-- A surjective homomorphism from a finite commutative ring induces a
surjection on units. On the complement of the idempotent, lift by one. -/
lemma qUnitsMap_surjective_of_finite {R S : Type} [CommRing R] [CommRing S] [Finite R]
    (f : R →+* S) (hf : Function.Surjective f) :
    Function.Surjective (Units.map (f : R →* S)) := by
  intro u
  obtain ⟨x,hx⟩ := hf (u : S)
  obtain ⟨n,hn,hpow⟩ := qIdempotentPower x
  let e := x ^ n
  have he : e * e = e := hpow
  have he1 : f e = 1 := by
    have hu : IsUnit (f e) := by rw [show e = x ^ n from rfl, map_pow, hx]; exact u.isUnit.pow n
    apply hu.mul_right_inj.mp
    rw [mul_one, ← map_mul, he]
  obtain ⟨t,ht⟩ : x ∣ e := dvd_pow_self x hn.ne'
  have hunit : IsUnit (1 - e + e * x) := by
    refine isUnit_iff_exists_inv.mpr ⟨1 - e + e * t, ?_⟩
    linear_combination (e + 2 - x - t) * he - e ^ 2 * ht
  refine ⟨hunit.unit, Units.ext ?_⟩
  change f (1 - e + e * x) = (u : S)
  rw [map_add, map_sub, map_one, map_mul, he1, hx, sub_self, zero_add, one_mul]

lemma qModUnitsMap_surjective {d1 d2 : 𝓞 K} (hd2 : d2 ≠ 0) (h : d1 ∣ d2) :
    Function.Surjective (Units.map (qModMap h : QMod d2 →* QMod d1)) := by
  have : Finite (QMod d2) := finite_qMod hd2
  exact qUnitsMap_surjective_of_finite (qModMap h) (qModMap_surjective h)

lemma qChangeLevel_injective {d1 d2 : 𝓞 K} (hd2 : d2 ≠ 0) (h : d1 ∣ d2) :
    Function.Injective (qChangeLevel h) := by
  intro χ1 χ2 heq
  ext v
  obtain ⟨u, hu⟩ := qModUnitsMap_surjective hd2 h v
  have h1 := congrArg (fun (η : QChar d2) => η (u : QMod d2)) heq
  rw [qChangeLevel_apply_of_isUnit h χ1 u.isUnit, qChangeLevel_apply_of_isUnit h χ2 u.isUnit] at h1
  have hv : qModMap h (u : QMod d2) = (v : QMod d1) := congrArg Units.val hu
  rwa [hv] at h1

/-- `χ mod d` factors through `e` if `e ∣ d` and `χ = qChangeLevel h ψ` for some `ψ mod e`. -/
def qFactorsThrough {d : 𝓞 K} (χ : QChar d) (e : 𝓞 K) : Prop :=
  ∃ h : e ∣ d, ∃ ψ : QChar e, χ = qChangeLevel h ψ

/-- Primitivity excludes all proper divisors up to multiplication by a unit. -/
def qIsPrimitive {d : 𝓞 K} (χ : QChar d) : Prop :=
  d ≠ 0 ∧ ∀ e, qFactorsThrough χ e → Associated e d

lemma qFactorsThrough_iff_ker {d e : 𝓞 K} (hd : d ≠ 0) (h : e ∣ d) (χ : QChar d) :
    qFactorsThrough χ e ↔
      ∀ u : (QMod d)ˣ, Units.map (qModMap h : QMod d →* QMod e) u = 1 → χ (u : QMod d) = 1 := by
  constructor
  · rintro ⟨h', ψ, rfl⟩ u hu
    rw [qChangeLevel_apply_of_isUnit h' ψ u.isUnit]
    have hmap : qModMap h' (u : QMod d) = 1 := by
      have := congrArg Units.val hu
      simpa using this
    rw [hmap, map_one]
  · intro hker
    have hsurj := qModUnitsMap_surjective hd h
    let f : (QMod d)ˣ →* (QMod e)ˣ := Units.map (qModMap h : QMod d →* QMod e)
    have hwell : ∀ u1 u2 : (QMod d)ˣ, f u1 = f u2 → χ.toUnitHom u1 = χ.toUnitHom u2 := by
      intro u1 u2 heq
      have hker' : f (u1 * u2⁻¹) = 1 := by rw [map_mul, map_inv, heq, mul_inv_cancel]
      have hval : χ ((u1 * u2⁻¹ : (QMod d)ˣ) : QMod d) = 1 := hker _ hker'
      have hu : χ.toUnitHom (u1 * u2⁻¹) = 1 := by
        apply Units.ext
        rw [MulChar.coe_toUnitHom, hval, Units.val_one]
      rw [map_mul, map_inv, mul_inv_eq_one] at hu
      exact hu
    let φ : (QMod e)ˣ →* ℂˣ :=
      { toFun := fun v => χ.toUnitHom (Classical.choose (hsurj v))
        map_one' := by
          have h1 : f (Classical.choose (hsurj 1)) = f 1 := by
            rw [Classical.choose_spec (hsurj 1), map_one]
          rw [hwell _ _ h1, map_one]
        map_mul' := fun v1 v2 => by
          have hmul : f (Classical.choose (hsurj (v1 * v2))) =
              f (Classical.choose (hsurj v1) * Classical.choose (hsurj v2)) := by
            rw [Classical.choose_spec (hsurj (v1 * v2)), map_mul,
              Classical.choose_spec (hsurj v1), Classical.choose_spec (hsurj v2)]
          rw [hwell _ _ hmul, map_mul] }
    refine ⟨h, MulChar.ofUnitHom φ, ?_⟩
    ext u
    rw [qChangeLevel_apply_of_isUnit h (MulChar.ofUnitHom φ) u.isUnit]
    have hu_eq : ((f u : (QMod e)ˣ) : QMod e) = qModMap h (u : QMod d) := rfl
    rw [← hu_eq, ← MulChar.coe_toUnitHom (MulChar.ofUnitHom φ) (f u)]
    have hφ : MulChar.toUnitHom (MulChar.ofUnitHom φ) = φ :=
      MulChar.equivToUnitHom.apply_symm_apply φ
    rw [hφ]
    change χ (u : QMod d) = ((χ.toUnitHom (Classical.choose (hsurj (f u))) : ℂˣ) : ℂ)
    rw [MulChar.coe_toUnitHom]
    have h1 : f (Classical.choose (hsurj (f u))) = f u := Classical.choose_spec (hsurj (f u))
    have h2 := congrArg Units.val (hwell _ _ h1)
    exact (by simpa [MulChar.coe_toUnitHom] using h2.symm)

/-- The absolute norm does not increase on divisors of a nonzero element. -/
lemma nrm_le_of_dvd {d e : 𝓞 K} (hd : d ≠ 0) (h : e ∣ d) : nrm e ≤ nrm d := by
  refine Nat.le_of_dvd (Nat.pos_of_ne_zero (mt nrm_eq_zero.mp hd)) ?_
  obtain ⟨c, hc⟩ := h
  rw [hc, nrm_mul]
  exact dvd_mul_right _ _

private lemma qAssociated_of_dvd_of_nrm_ge {d e : 𝓞 K} (hd : d ≠ 0)
    (h : e ∣ d) (hle : nrm d ≤ nrm e) : Associated e d := by
  have heq := hle.antisymm (nrm_le_of_dvd hd h)
  have hdpos : 0 < nrm d := Nat.pos_of_ne_zero (mt nrm_eq_zero.mp hd)
  obtain ⟨c, hc⟩ := h
  have hn : nrm c = 1 := by
    have hm := congrArg nrm hc
    rw [nrm_mul, ← heq] at hm
    exact Nat.eq_of_mul_eq_mul_left hdpos (hm.symm.trans (mul_one _).symm)
  have hu : IsUnit c := by
    rw [← absNorm_spanI, Ideal.absNorm_eq_one_iff, spanI, Ideal.span_singleton_eq_top] at hn
    exact hn
  exact ⟨hu.unit, hc.symm⟩

section
variable [IsPrincipalIdealRing (𝓞 K)]

/-- A fixed generator for each nonzero principal ideal, to keep bounded moduli finite. -/
def qStandard (d : 𝓞 K) : Prop :=
  d ≠ 0 ∧ Submodule.IsPrincipal.generator (spanI d) = d

lemma qStandard_finite (K : Type) [Field K] [NumberField K] [IsPrincipalIdealRing (𝓞 K)] (N : ℕ) :
    {d : 𝓞 K | qStandard d ∧ nrm d ≤ N}.Finite := by
  refine ((idealBall K N).finite_toSet.image (fun I : Ideal (𝓞 K) =>
    Submodule.IsPrincipal.generator I)).subset ?_
  rintro d ⟨⟨hd, heq⟩, hN⟩
  exact ⟨spanI d, mem_idealBall.mpr
    ⟨mt spanI_eq_zero.mp hd, (absNorm_spanI d).trans_le hN⟩, heq⟩

omit [NumberField K] in
lemma qStandard.eq_of_associated {d e : 𝓞 K} (hd : qStandard d) (he : qStandard e)
    (h : Associated d e) : d = e := by
  have hs : spanI d = spanI e := Ideal.span_singleton_eq_span_singleton.mpr h
  exact hd.2.symm.trans ((congrArg (fun I : Ideal (𝓞 K) =>
    Submodule.IsPrincipal.generator I) hs).trans he.2)

private lemma qConductor_exists {d : 𝓞 K} (hd : d ≠ 0) (χ : QChar d) :
    ∃ c : 𝓞 K, qStandard c ∧ qFactorsThrough χ c ∧
      ∀ e : 𝓞 K, qFactorsThrough χ e → nrm c ≤ nrm e := by
  have hself : qFactorsThrough χ d := ⟨dvd_refl d, χ, (qChangeLevel_self χ).symm⟩
  obtain ⟨b, hb⟩ := exists_minimalFor_of_wellFoundedLT (qFactorsThrough χ) nrm ⟨d, hself⟩
  let c := Submodule.IsPrincipal.generator (spanI b)
  have hcb : spanI c = spanI b := Ideal.span_singleton_generator (spanI b)
  have hass : Associated c b := Ideal.span_singleton_eq_span_singleton.mp hcb
  have hdiv : c ∣ b := hass.dvd
  have hnorm : nrm c = nrm b := by rw [← absNorm_spanI, hcb, absNorm_spanI]
  obtain ⟨hbd, ψ, hψ⟩ := hb.prop
  have hcd := hdiv.trans hbd
  have hc0 : c ≠ 0 := fun hc => hd (zero_dvd_iff.mp (hc ▸ hcd))
  have hgen : Submodule.IsPrincipal.generator (spanI c) = c := by rw [hcb]
  refine ⟨c, ⟨hc0, hgen⟩, ⟨hcd, qChangeLevel hass.symm.dvd ψ, ?_⟩,
    fun _ he => hnorm.trans_le (hb.le he)⟩
  rw [qChangeLevel_trans, ← hψ]

/-- Canonical generator of a minimal norm modulus inducing the character. -/
def qConductor {d : 𝓞 K} (hd : d ≠ 0) (χ : QChar d) : 𝓞 K :=
  (qConductor_exists hd χ).choose

lemma qConductor_standard {d : 𝓞 K} (hd : d ≠ 0) (χ : QChar d) :
    qStandard (qConductor hd χ) :=
  (qConductor_exists hd χ).choose_spec.1

lemma qConductor_ne_zero {d : 𝓞 K} (hd : d ≠ 0) (χ : QChar d) :
    qConductor hd χ ≠ 0 :=
  (qConductor_standard hd χ).1

lemma qConductor_factorsThrough {d : 𝓞 K} (hd : d ≠ 0) (χ : QChar d) :
    qFactorsThrough χ (qConductor hd χ) :=
  (qConductor_exists hd χ).choose_spec.2.1

lemma qConductor_dvd {d : 𝓞 K} (hd : d ≠ 0) (χ : QChar d) :
    qConductor hd χ ∣ d :=
  (qConductor_factorsThrough hd χ).choose

lemma qConductor_nrm_min {d : 𝓞 K} (hd : d ≠ 0) (χ : QChar d) {e : 𝓞 K}
    (hfac : qFactorsThrough χ e) : nrm (qConductor hd χ) ≤ nrm e :=
  (qConductor_exists hd χ).choose_spec.2.2 e hfac

lemma qConductor_nrm_le {d : 𝓞 K} (hd : d ≠ 0) (χ : QChar d) :
    nrm (qConductor hd χ) ≤ nrm d :=
  nrm_le_of_dvd hd (qConductor_dvd hd χ)

/-- Primitive character inducing the given finite character. -/
def qPrimitiveChar {d : 𝓞 K} (hd : d ≠ 0) (χ : QChar d) : QChar (qConductor hd χ) :=
  (qConductor_factorsThrough hd χ).2.choose

lemma eq_qChangeLevel_qPrimitiveChar {d : 𝓞 K} (hd : d ≠ 0) (χ : QChar d) :
    χ = qChangeLevel (qConductor_dvd hd χ) (qPrimitiveChar hd χ) :=
  (qConductor_factorsThrough hd χ).2.choose_spec

lemma qPrimitiveChar_isPrimitive {d : 𝓞 K} (hd : d ≠ 0) (χ : QChar d) :
    qIsPrimitive (qPrimitiveChar hd χ) := by
  refine ⟨qConductor_ne_zero hd χ, fun e hfac => ?_⟩
  obtain ⟨hef, ψ, hψ⟩ := hfac
  have hfd := qConductor_dvd hd χ
  have hfac_d : qFactorsThrough χ e := by
    refine ⟨hef.trans hfd, ψ, ?_⟩
    conv_lhs => rw [eq_qChangeLevel_qPrimitiveChar hd χ, hψ, qChangeLevel_trans]
  exact qAssociated_of_dvd_of_nrm_ge (qConductor_ne_zero hd χ) hef
    (qConductor_nrm_min hd χ hfac_d)

lemma qPrimitiveChar_eval_of_isCoprime {d : 𝓞 K} (hd : d ≠ 0) (χ : QChar d)
    {a : 𝓞 K} (ha : IsCoprime a d) :
    qCharEval χ a = qCharEval (qPrimitiveChar hd χ) a := by
  conv_lhs => rw [eq_qChangeLevel_qPrimitiveChar hd χ]
  exact qChangeLevel_eval_of_isCoprime (qConductor_dvd hd χ) (qPrimitiveChar hd χ) ha

lemma qPrimitiveChar_ne_one {d : 𝓞 K} (hd : d ≠ 0) {χ : QChar d} (hχ : χ ≠ 1) :
    qPrimitiveChar hd χ ≠ 1 := by
  intro h1
  apply hχ
  rw [eq_qChangeLevel_qPrimitiveChar hd χ, h1, qChangeLevel_one]

/-- A primitive finite character with an inverse character at a second
modulus must have modulus dividing that second modulus. -/
private lemma qPrimitive_dvd_of_product_eq_one {a b : 𝓞 K}
    {ψa : QChar a} {ψb : QChar b} (hprima : qIsPrimitive ψa)
    (htriv : ∀ z : 𝓞 K, IsCoprime z (a * b) → qCharEval ψa z * qCharEval ψb z = 1) :
    a ∣ b := by
  let e := IsBezout.gcd a b
  have hea : e ∣ a := IsBezout.gcd_dvd_left a b
  have heb : e ∣ b := IsBezout.gcd_dvd_right a b
  suffices hfac : qFactorsThrough ψa e from (hprima.2 e hfac).symm.dvd.trans heb
  rw [qFactorsThrough_iff_ker hprima.1 hea]
  intro u hu
  obtain ⟨x, hx⟩ := qModMk_surjective a (u : QMod a)
  have hmk_e : qModMk e x = 1 := by
    have h1 : qModMap hea (u : QMod a) = 1 := by
      have := congrArg Units.val hu
      simpa using this
    rw [← hx, qModMap_mk] at h1
    exact h1
  have hdiv : e ∣ x - 1 := qModMk_eq_iff.mp (by rw [hmk_e, map_one])
  obtain ⟨t, ht⟩ := hdiv
  obtain ⟨v,w,hv⟩ : ∃ v w, v * a + w * b = e := IsBezout.gcd_eq_sum a b
  let z := 1 + t * (w * b)
  have hza : a ∣ z - x := by
    refine ⟨-t * v, ?_⟩
    dsimp [z]
    rw [← hv] at ht
    linear_combination -ht
  have hzb : b ∣ z - 1 := ⟨t * w, by dsimp [z]; ring⟩
  have hza' : qModMk a z = (u : QMod a) := (qModMk_eq_iff.mpr hza).trans hx
  have hzb' : qModMk b z = 1 := (qModMk_eq_iff.mpr hzb).trans (map_one _)
  have hca : IsCoprime z a := isUnit_qModMk_iff.mp (hza'.symm ▸ u.isUnit)
  have hcb : IsCoprime z b := by
    rw [← isUnit_qModMk_iff, hzb']
    exact isUnit_one
  have h1 := htriv z (hca.mul_right hcb)
  rwa [qCharEval, qCharEval, hza', hzb', map_one, mul_one] at h1

/-- Primitive characters at nonassociated moduli have nontrivial product. -/
lemma qProdChar_ne_one {d1 d2 : 𝓞 K} {χ1 : QChar d1} {χ2 : QChar d2}
    (hprim1 : qIsPrimitive χ1) (hprim2 : qIsPrimitive χ2)
    (hne : ¬ Associated d1 d2) :
    qChangeLevel (dvd_mul_right d1 d2) χ1 * qChangeLevel (dvd_mul_left d2 d1) χ2 ≠ 1 := by
  intro hprod
  have htriv : ∀ z : 𝓞 K, IsCoprime z (d1 * d2) →
      qCharEval χ1 z * qCharEval χ2 z = 1 := by
    intro z hz
    have h := congrArg (fun χ : QChar (d1 * d2) => qCharEval χ z) hprod
    have hmul (χ ψ : QChar (d1 * d2)) :
        qCharEval (χ * ψ) z = qCharEval χ z * qCharEval ψ z :=
      MulChar.mul_apply _ _ _
    rwa [hmul, qChangeLevel_eval_of_isCoprime _ _ hz, qChangeLevel_eval_of_isCoprime _ _ hz,
      qCharEval_one_apply, ite_eq_left hz] at h
  apply hne
  refine associated_of_dvd_dvd (qPrimitive_dvd_of_product_eq_one hprim1 htriv)
    (qPrimitive_dvd_of_product_eq_one (ψb := χ1) hprim2 ?_)
  intro z hz
  rw [mul_comm]
  exact htriv z (mul_comm d2 d1 ▸ hz)

end

end CMGold
end

end
