import Mathlib
import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.CosetLograngeAp

-- Apache-2.0. Adapted for the ternary theorem in discriminant -23.
-- Based on gfhdhytghd, goldbach-proofs, AntCycloOddPrimePidMitsuiTernary,
-- revision 6e2fb3b128feca4ab03224dd2d7a03832891534b.

open Complex Real Filter Topology Set Finset MeasureTheory
open scoped BigOperators
noncomputable section
namespace CMGold

open scoped ComplexOrder in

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
