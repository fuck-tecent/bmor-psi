import Mathlib
import Conjectures.Goldbach.CosetLograngeAp
import Conjectures.Goldbach.AgfHighdegShanksSevenHinzTpChenTheorem.CMPart1

/-
Bundled number-field lattice, character, and Hecke L-function helpers
from Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary in
https://github.com/CGandGameEngineLearner/goldbach-proofs (Apache-2.0).
Modules included: SiegelTaylor, SiegelResidue, SiegelDiff, Boxes, Coordinates, ArchLattice, SiegelLattice, Units.
-/

section
-- Bundled module SiegelTaylor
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
-- Bundled module SiegelResidue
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
-- Bundled module SiegelDiff
/- Mixed differences over a finite family of translations. The loss
from each translation is bounded independently of the base point. -/

open Filter Set Finset
open scoped ContDiff
noncomputable section
namespace CMGold

variable {E : Type*} [NormedAddCommGroup E]
variable {ι : Type*} [Fintype ι]

/-- Unnormalized sum of differences over a finite family of shifts. -/
def shiftDiff (u : ι → E) (f : E → ℂ) (x : E) : ℂ :=
  ∑ i, (f x - f (x + u i))

/-- Iteration reduces the derivative order needed for a power bound. -/
def manyDiff (u : ι → E) : ℕ → (E → ℂ) → E → ℂ
  | 0, f => f
  | n + 1, f => manyDiff u n (shiftDiff u f)

theorem differentiable_manyDiff (u : ι → E) (n : ℕ)
    {g : ℂ → E → ℂ} (hd : ∀ x, Differentiable ℂ fun s => g s x) (x : E) :
    Differentiable ℂ fun s => manyDiff u n (g s) x := by
  induction n generalizing g with
  | zero => exact hd x
  | succ n ih =>
    exact ih (g := fun s => shiftDiff u (g s)) fun y =>
      Differentiable.fun_sum fun i _ => (hd y).sub (hd (y + u i))

private lemma translated_rpow_bound {r : ℝ} (hr : r ≤ 0) {x y v : E}
    (hy : y ∈ Metric.closedBall x ‖v‖) :
    (1 + ‖y‖) ^ r ≤ (1 + ‖v‖) ^ (-r) * (1 + ‖x‖) ^ r := by
  have hyx : ‖x - y‖ ≤ ‖v‖ := by
    rw [norm_sub_rev, ← dist_eq_norm_sub]; exact Metric.mem_closedBall.mp hy
  have hxy : (1 + ‖x‖) / (1 + ‖v‖) ≤ 1 + ‖y‖ := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [hyx, norm_le_norm_sub_add x y, mul_nonneg (norm_nonneg y) (norm_nonneg v)]
  refine (Real.rpow_le_rpow_of_nonpos (by positivity) hxy hr).trans_eq ?_
  rw [Real.div_rpow (by positivity) (by positivity), Real.rpow_neg (by positivity),
    div_eq_mul_inv, mul_comm]

variable [NormedSpace ℝ E]

private lemma diff_derivative_bound {r C : ℝ} {n : ℕ} {f : E → ℂ}
    (hr : r ≤ 0) (hC : 0 ≤ C) (hf : ContDiff ℝ ∞ f)
    (hbound : ∀ x : E, ‖iteratedFDeriv ℝ (n + 1) f x‖ ≤ C * (1 + ‖x‖) ^ r)
    (v x : E) :
    ‖iteratedFDeriv ℝ n (fun z => f z - f (z + v)) x‖ ≤
      (C * (1 + ‖v‖) ^ (-r) * ‖v‖) * (1 + ‖x‖) ^ r := by
  have hfn : ContDiff ℝ n f := hf.of_le (by simp)
  have hfv : ContDiff ℝ n (fun z => f (z + v)) := hfn.comp (contDiff_id.add contDiff_const)
  rw [fun_iteratedFDeriv_sub_apply hfn.contDiffAt hfv.contDiffAt,
    iteratedFDeriv_comp_add_right, norm_sub_rev]
  have hdiff : Differentiable ℝ (iteratedFDeriv ℝ n f) :=
    hf.differentiable_iteratedFDeriv (mod_cast ENat.natCast_lt_top n)
  have hb : ∀ y ∈ Metric.closedBall x ‖v‖, ‖fderiv ℝ (iteratedFDeriv ℝ n f) y‖ ≤
      C * ((1 + ‖v‖) ^ (-r) * (1 + ‖x‖) ^ r) := by
    intro y hy
    rw [norm_fderiv_iteratedFDeriv]
    exact (hbound y).trans (mul_le_mul_of_nonneg_left (translated_rpow_bound hr hy) hC)
  refine ((convex_closedBall x ‖v‖).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hdiff z) hb (Metric.mem_closedBall_self (norm_nonneg v))
    (show x + v ∈ Metric.closedBall x ‖v‖ by simp [Metric.mem_closedBall])).trans_eq ?_
  rw [add_sub_cancel_left]
  ring

private lemma shiftDiff_smooth {f : E → ℂ} (hf : ContDiff ℝ ∞ f) (u : ι → E) :
    ContDiff ℝ ∞ (shiftDiff u f) := by
  unfold shiftDiff
  exact ContDiff.sum fun i _ => hf.sub (hf.comp (contDiff_id.add contDiff_const))

private lemma shiftDiff_bound {r C : ℝ} {n : ℕ} {f : E → ℂ}
    (hr : r ≤ 0) (hC : 0 ≤ C) (hf : ContDiff ℝ ∞ f)
    (hbound : ∀ x : E, ‖iteratedFDeriv ℝ (n + 1) f x‖ ≤ C * (1 + ‖x‖) ^ r)
    (u : ι → E) (x : E) :
    ‖iteratedFDeriv ℝ n (shiftDiff u f) x‖ ≤
      (∑ i, C * (1 + ‖u i‖) ^ (-r) * ‖u i‖) * (1 + ‖x‖) ^ r := by
  have hfn : ContDiff ℝ n f := hf.of_le (by simp)
  have hu : ∀ i ∈ (univ : Finset ι), ContDiffAt ℝ n (fun z => f z - f (z + u i)) x :=
    fun i _ => (hfn.sub (hfn.comp (contDiff_id.add contDiff_const))).contDiffAt
  unfold shiftDiff
  rw [iteratedFDeriv_fun_sum_apply hu, Finset.sum_mul]
  exact (norm_sum_le _ _).trans
    (Finset.sum_le_sum fun i _ => diff_derivative_bound hr hC hf hbound (u i) x)

/-- A uniform bound for a derivative of order n gives the same decay for
an iterated sum of differences of order n. -/
theorem manyDiff_bound (u : ι → E) (n : ℕ) {r C : ℝ} (hr : r ≤ 0) (hC : 0 ≤ C) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ f : E → ℂ, ContDiff ℝ ∞ f →
      (∀ x, ‖iteratedFDeriv ℝ n f x‖ ≤ C * (1 + ‖x‖) ^ r) →
      ∀ x, ‖manyDiff u n f x‖ ≤ B * (1 + ‖x‖) ^ r := by
  induction n generalizing C with
  | zero =>
    refine ⟨C, hC, fun f _ hf x => ?_⟩
    simpa only [manyDiff, norm_iteratedFDeriv_zero] using hf x
  | succ n ih =>
    let C' : ℝ := ∑ i, C * (1 + ‖u i‖) ^ (-r) * ‖u i‖
    have hc' : 0 ≤ C' := Finset.sum_nonneg fun _ _ => by positivity
    obtain ⟨B,hB,h⟩ := ih hc'
    exact ⟨B, hB, fun f hf hb => h (shiftDiff u f) (shiftDiff_smooth hf u)
      (shiftDiff_bound hr hC hf hb u)⟩

end CMGold
end
end

section
-- Bundled module Boxes
open NumberField
open scoped Classical
noncomputable section
namespace CMGold

variable {K : Type} [Field K] [NumberField K]

def cube (K : Type) [Field K] [NumberField K] (X : ℕ) : Finset (𝓞 K) :=
  (Fintype.piFinset fun _ : Idx K => Finset.Icc (-(X : ℤ)) (X : ℤ)).image
    (RingOfIntegers.basis K).equivFun.symm

def center (K : Type) [Field K] [NumberField K] (c : ℤ) (X : ℕ) : 𝓞 K :=
  c * (X : 𝓞 K)

def box (K : Type) [Field K] [NumberField K] (c : ℤ) (X : ℕ) : Finset (𝓞 K) :=
  (cube K X).image (fun x => center K c X + x)

def bump (c : ℤ) (X : ℕ) (x : 𝓞 K) : ℝ :=
  max 0 (1 - ht (x - center K c X) / (X : ℝ))

def expSum (f : 𝓞 K → ℝ) (c : ℤ) (X : ℕ) (t : Fr K) : ℂ :=
  ∑ x ∈ box K c X, ((f x * bump c X x : ℝ) : ℂ) * wave t x

def vSum (c : ℤ) (X : ℕ) (t : Fr K) : ℂ := expSum wt c X t

def uSum (c : ℤ) (X : ℕ) (t : Fr K) : ℂ := expSum (fun _ => 1) c X t

def pwt (x : 𝓞 K) : ℝ := if Prime x then Real.log (nrm x) else 0

def pSum (c : ℤ) (X : ℕ) (t : Fr K) : ℂ := expSum pwt c X t

def scale (A X : ℕ) : ℕ := ⌊Real.log (X : ℝ) ^ A⌋₊

def major (Q X : ℕ) (t : Fr K) : Prop :=
  ∃ r : Fr K, 0 < addOrderOf r ∧ addOrderOf r ≤ Q ∧ width (t - r) ≤ (Q : ℝ) / X

def near (Q X : ℕ) (t : Fr K) : Prop :=
  width t ≤ (Q : ℝ) / X

def skipBound (K : Type) [Field K] [NumberField K] (B X : ℕ) : ℝ :=
  (X : ℝ) ^ deg K / Real.log (X : ℝ) ^ B

def MinorEstimate (K : Type) [Field K] [NumberField K] (c : ℤ) : Prop :=
  ∀ B : ℕ, ∃ A : ℕ, ∀ᶠ X : ℕ in Filter.atTop, ∀ t : Fr K,
    ¬ major (scale A X) X t → ‖vSum c X t‖ ≤ skipBound K B X

end CMGold
end
end

section
-- Bundled module Coordinates
open NumberField
open scoped Classical
noncomputable section
namespace CMGold

variable {K : Type} [Field K] [NumberField K]


lemma coord_add (x y : 𝓞 K) (i : Idx K) : coord (x+y) i = coord x i + coord y i := by
  simp [coord]

lemma coord_sub (x y : 𝓞 K) (i : Idx K) : coord (x-y) i = coord x i - coord y i := by
  simp [coord]

@[simp] lemma coord_zero (i : Idx K) : coord 0 i = 0 := by simp [coord]

lemma coord_neg (x : 𝓞 K) (i : Idx K) : coord (-x) i = -coord x i := by
  simp [coord]

lemma coord_zsmul (n : ℤ) (x : 𝓞 K) (i : Idx K) : coord (n • x) i = n * coord x i := by
  exact ((RingOfIntegers.basis K).coord i).map_smul n x

lemma coord_basis (i j : Idx K) : coord (RingOfIntegers.basis K i) j = if i = j then 1 else 0 :=
  (RingOfIntegers.basis K).repr_self_apply _ _

lemma sum_coord_basis (x : 𝓞 K) : ∑ i, coord x i • RingOfIntegers.basis K i = x :=
  (RingOfIntegers.basis K).sum_repr x

lemma coord_ext {x y : 𝓞 K} (h : ∀ i, coord x i = coord y i) : x = y :=
  (RingOfIntegers.basis K).repr.injective (Finsupp.ext h)

lemma ht_nonneg (x : 𝓞 K) : 0 ≤ ht x := norm_nonneg _

@[simp] lemma ht_zero : ht (0 : 𝓞 K) = 0 := by simp [ht]

lemma ht_neg (x : 𝓞 K) : ht (-x) = ht x := by
  have he : (fun i => (coord (-x) i : ℝ)) = -(fun i => (coord x i : ℝ)) := by
    ext i
    simp [coord_neg]
  rw [ht,he,norm_neg]
  rfl

lemma ht_add_le (x y : 𝓞 K) : ht (x+y) ≤ ht x + ht y := by
  have he : (fun i => (coord (x+y) i : ℝ)) =
      (fun i => (coord x i : ℝ)) + fun i => (coord y i : ℝ) := by
    ext i
    simp [coord_add]
  unfold ht
  rw [he]
  exact norm_add_le _ _

lemma ht_sub_le (x y : 𝓞 K) : ht (x-y) ≤ ht x + ht y := by
  simpa only [sub_eq_add_neg,ht_neg] using ht_add_le x (-y)

lemma ht_zsmul (n : ℤ) (x : 𝓞 K) : ht (n • x) = |(n:ℝ)| * ht x := by
  have he : (fun i => (coord (n • x) i : ℝ)) = (n:ℝ) • (fun i => (coord x i : ℝ)) := by
    ext i
    simp only [coord_zsmul,Int.cast_mul, Pi.smul_apply, smul_eq_mul]
  unfold ht
  rw [he,norm_smul,Real.norm_eq_abs]

lemma abs_coord_le_ht (x : 𝓞 K) (i : Idx K) : |(coord x i : ℝ)| ≤ ht x := by
  rw [←Real.norm_eq_abs]
  exact norm_le_pi_norm (fun j => (coord x j : ℝ)) i

lemma ht_le_iff {x : 𝓞 K} {r : ℝ} (hr : 0 ≤ r) :
    ht x ≤ r ↔ ∀ i, |(coord x i : ℝ)| ≤ r := by
  simp only [ht,pi_norm_le_iff_of_nonneg hr,Real.norm_eq_abs]

lemma ht_basis (i : Idx K) : ht (RingOfIntegers.basis K i) = 1 := by
  apply le_antisymm
  · rw [ht_le_iff (by norm_num)]
    intro j
    rw [coord_basis]
    split <;> norm_num
  · simpa [coord_basis] using abs_coord_le_ht (RingOfIntegers.basis K i) i

lemma abs_ht_sub_le (x y : 𝓞 K) : |ht x - ht y| ≤ ht (x-y) := by
  have he : (fun i => (coord (x-y) i : ℝ)) =
      (fun i => (coord x i : ℝ)) - fun i => (coord y i : ℝ) := by
    ext i
    simp [coord_sub]
  unfold ht
  rw [he]
  exact abs_norm_sub_norm_le _ _

lemma ht_eq_zero {x : 𝓞 K} : ht x = 0 ↔ x = 0 := by
  constructor
  · intro h
    apply coord_ext
    intro i
    have hi := abs_coord_le_ht x i
    rw [h,abs_nonpos_iff] at hi
    rw [coord_zero]
    exact_mod_cast hi
  · rintro rfl
    exact ht_zero

lemma one_le_ht {x : 𝓞 K} (hx : x ≠ 0) : 1 ≤ ht x := by
  obtain ⟨i,hi⟩ : ∃ i, coord x i ≠ 0 := by
    by_contra! h
    exact hx (coord_ext (by intro i; rw [h i,coord_zero]))
  have h : (1:ℤ) ≤ |coord x i| := by have := abs_pos.mpr hi; omega
  exact le_trans (by exact_mod_cast h) (abs_coord_le_ht x i)

lemma mem_cube {x : 𝓞 K} {X : ℕ} : x ∈ cube K X ↔ ht x ≤ X := by
  let e := (RingOfIntegers.basis K).equivFun
  have he : x ∈ cube K X ↔ ∀ i, coord x i ∈ Finset.Icc (-(X:ℤ)) X := by
    rw [cube,Finset.mem_image]
    constructor
    · rintro ⟨f,hf,rfl⟩
      change ∀ i, e (e.symm f) i ∈ _
      rw [e.apply_symm_apply]
      exact Fintype.mem_piFinset.mp hf
    · intro h
      exact ⟨e x,Fintype.mem_piFinset.mpr h,e.symm_apply_apply x⟩
  rw [he,ht_le_iff (by positivity)]
  apply forall_congr'
  intro i
  rw [Finset.mem_Icc,←abs_le]
  norm_cast

lemma mem_box {x : 𝓞 K} {c : ℤ} {X : ℕ} :
    x ∈ box K c X ↔ ht (x - center K c X) ≤ X := by
  rw [box,Finset.mem_image,←mem_cube]
  constructor
  · rintro ⟨y,hy,rfl⟩
    simpa using hy
  · intro h
    exact ⟨_,h,add_sub_cancel _ _⟩

lemma card_cube (K : Type) [Field K] [NumberField K] (X : ℕ) :
    (cube K X).card = (2*X+1)^deg K := by
  rw [cube,Finset.card_image_of_injective _ (RingOfIntegers.basis K).equivFun.symm.injective,
    Fintype.card_piFinset,Finset.prod_const,Finset.card_univ,Int.card_Icc]
  have h : ((X:ℤ) + 1 - -(X:ℤ)).toNat = 2*X+1 := by omega
  rw [h]

lemma card_box (K : Type) [Field K] [NumberField K] (c : ℤ) (X : ℕ) :
    (box K c X).card = (2*X+1)^deg K := by
  rw [box,Finset.card_image_of_injective _ (fun _ _ h => add_left_cancel h),card_cube]

lemma ht_center (K : Type) [Field K] [NumberField K] (c : ℤ) (X : ℕ) :
    ht (center K c X) = |(c:ℝ)| * X * ht (1:𝓞 K) := by
  have h : center K c X = (c * (X:ℤ)) • (1:𝓞 K) := by simp [center,zsmul_eq_mul]
  rw [h,ht_zsmul,Int.cast_mul,Int.cast_natCast,abs_mul,abs_of_nonneg (Nat.cast_nonneg X : (0:ℝ) ≤ X)]

lemma ht_le_of_mem_box {x : 𝓞 K} {c : ℤ} {X : ℕ} (hx : x ∈ box K c X) :
    ht x ≤ (1 + |(c:ℝ)| * ht (1:𝓞 K)) * X := by
  have h := ht_add_le (x - center K c X) (center K c X)
  rw [sub_add_cancel,ht_center] at h
  linarith only [h,mem_box.mp hx]

lemma bump_nonneg (c : ℤ) (X : ℕ) (x : 𝓞 K) : 0 ≤ bump c X x := le_max_left _ _

lemma bump_le_one (c : ℤ) (X : ℕ) (x : 𝓞 K) : bump c X x ≤ 1 := by
  unfold bump
  exact max_le zero_le_one (sub_le_self _ (div_nonneg (ht_nonneg _) (Nat.cast_nonneg _)))

lemma bump_lipschitz (c : ℤ) (X : ℕ) (x y : 𝓞 K) :
    |bump c X x - bump c X y| ≤ ht (x-y) / X := by
  unfold bump
  rw [max_comm 0,max_comm 0]
  apply (abs_max_sub_max_le_abs _ _ 0).trans
  rw [sub_sub_sub_cancel_left,abs_sub_comm,←sub_div,abs_div,
    abs_of_nonneg (Nat.cast_nonneg X : (0:ℝ) ≤ X)]
  have h := abs_ht_sub_le (x-center K c X) (y-center K c X)
  rw [sub_sub_sub_cancel_right] at h
  exact div_le_div_of_nonneg_right h (Nat.cast_nonneg _)

lemma bump_eq_zero_of_notMem_box {x : 𝓞 K} {c : ℤ} {X : ℕ}
    (hX : 0 < X) (hx : x ∉ box K c X) : bump c X x = 0 := by
  rw [mem_box] at hx
  exact max_eq_left (sub_nonpos.mpr ((one_le_div (Nat.cast_pos.mpr hX)).mpr (not_le.mp hx).le))

end CMGold
end
end

section
-- Bundled module ArchLattice
open NumberField
open scoped Classical
noncomputable section
namespace CMGold

variable {K : Type} [Field K] [NumberField K]


lemma emb_mul (x y : 𝓞 K) : emb (x*y) = emb x * emb y := by
  funext v
  exact v.embedding.map_mul (x : K) (y : K)

lemma emb_add (x y : 𝓞 K) : emb (x+y) = emb x + emb y := by
  funext v
  exact v.embedding.map_add (x : K) (y : K)

lemma emb_sub (x y : 𝓞 K) : emb (x-y) = emb x - emb y := by
  funext v
  exact map_sub v.embedding (x : K) (y : K)

lemma emb_neg (x : 𝓞 K) : emb (-x) = -emb x := by
  funext v
  exact map_neg v.embedding (x : K)

@[simp] lemma emb_zero : emb (0 : 𝓞 K) = 0 := by
  funext v
  exact v.embedding.map_zero

@[simp] lemma emb_one : emb (1 : 𝓞 K) = 1 := by
  funext v
  exact v.embedding.map_one

lemma emb_ne_zero {x : 𝓞 K} (hx : x ≠ 0) (v : InfinitePlace K) : emb x v ≠ 0 :=
  (map_ne_zero v.embedding).mpr (RingOfIntegers.coe_ne_zero_iff.mpr hx)

lemma emb_center (K : Type) [Field K] [NumberField K] (c : ℤ) (X : ℕ)
    (v : InfinitePlace K) : emb (center K c X) v = (c:ℂ) * X := by
  change v.embedding (algebraMap (𝓞 K) K ((c : 𝓞 K) * X)) = _
  rw [map_mul,map_intCast,map_natCast,map_mul,map_intCast,map_natCast]

lemma norm_emb_center (K : Type) [Field K] [NumberField K] (c : ℤ) (X : ℕ)
    (v : InfinitePlace K) : ‖emb (center K c X) v‖ = |(c:ℝ)| * X := by
  rw [emb_center,norm_mul,Complex.norm_intCast,Complex.norm_natCast]

lemma prod_norm_emb (x : 𝓞 K) : ∏ v, ‖emb x v‖ ^ v.mult = (nrm x : ℝ) := by
  simp only [emb,InfinitePlace.norm_embedding_eq]
  rw [InfinitePlace.prod_eq_abs_norm,←Algebra.coe_norm_int,nrm,Nat.cast_natAbs]
  norm_cast

lemma nrm_upper_of_emb_le {x : 𝓞 K} {r : ℝ} (_hr : 0 ≤ r)
    (hx : ∀ v, ‖emb x v‖ ≤ r) : (nrm x : ℝ) ≤ r ^ deg K := by
  rw [←prod_norm_emb,deg_eq,←InfinitePlace.sum_mult_eq,←Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod₀ (fun _ _ => by positivity)
    (fun v _ => pow_le_pow_left₀ (norm_nonneg _) (hx v) _)

lemma nrm_lower_of_le_emb {x : 𝓞 K} {r : ℝ} (hr : 0 ≤ r)
    (hx : ∀ v, r ≤ ‖emb x v‖) : r ^ deg K ≤ (nrm x : ℝ) := by
  rw [←prod_norm_emb,deg_eq,←InfinitePlace.sum_mult_eq,←Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod₀ (fun _ _ => by positivity)
    (fun v _ => pow_le_pow_left₀ hr (hx v) _)

lemma two_mul_card_inf (K : Type) [Field K] [NumberField K] [IsTotallyComplex K] :
    2 * Fintype.card (InfinitePlace K) = deg K := by
  rw [deg_eq,←InfinitePlace.sum_mult_eq]
  simp_rw [fun v : InfinitePlace K => (IsTotallyComplex.isComplex v).mult_eq_two]
  rw [Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_comm]

lemma prod_norm_emb_sq [IsTotallyComplex K] (x : 𝓞 K) :
    ∏ v, ‖emb x v‖ ^ 2 = (nrm x : ℝ) := by
  rw [←prod_norm_emb]
  exact Finset.prod_congr rfl (fun v _ => by rw [(IsTotallyComplex.isComplex v).mult_eq_two])

/- The mixed embedding identifies the real span of the integral
lattice with its coordinate space. -/
def mixedCoord (K : Type) [Field K] [NumberField K] :
    mixedEmbedding.mixedSpace K ≃L[ℝ] (Idx K → ℝ) :=
  (mixedEmbedding.latticeBasis K).equivFunL

lemma mixedCoord_apply (x : 𝓞 K) :
    mixedCoord K (mixedEmbedding K (x : K)) = fun i => (coord x i : ℝ) := by
  funext i
  change (mixedEmbedding.latticeBasis K).repr
    (mixedEmbedding K (algebraMap (𝓞 K) K x)) i = _
  rw [mixedEmbedding.latticeBasis_repr_apply,integralBasis_repr_apply]
  simp [coord]

lemma norm_mixedEmbedding_eq (x : 𝓞 K) : ‖mixedEmbedding K (x : K)‖ = ‖emb x‖ := by
  apply le_antisymm
  · rw [mixedEmbedding.norm_eq_sup'_normAtPlace]
    apply Finset.sup'_le
    intro v _
    rw [mixedEmbedding.normAtPlace_apply,←InfinitePlace.norm_embedding_eq]
    exact norm_le_pi_norm (emb x) v
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro v
    rw [mixedEmbedding.norm_eq_sup'_normAtPlace]
    refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ v))
    rw [mixedEmbedding.normAtPlace_apply]
    exact (InfinitePlace.norm_embedding_eq v (x : K)).le

section ComplexPlaces

variable [IsTotallyComplex K]

private def mixedArch (K : Type) [Field K] [NumberField K] [IsTotallyComplex K] :
    mixedEmbedding.mixedSpace K ≃ₗ[ℝ] Arch K where
  toFun x := fun v => x.2 ⟨v,IsTotallyComplex.isComplex v⟩
  invFun f := (0,fun v => f v.val)
  left_inv x := by
    apply Prod.ext
    · funext v
      exact ((InfinitePlace.not_isReal_iff_isComplex.mpr
        (IsTotallyComplex.isComplex v.val)) v.property).elim
    · rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def archFw (K : Type) [Field K] [NumberField K] [IsTotallyComplex K] :
    (Idx K → ℝ) ≃L[ℝ] Arch K :=
  (mixedCoord K).symm.trans (mixedArch K).toContinuousLinearEquiv

def archInv (K : Type) [Field K] [NumberField K] [IsTotallyComplex K] :
    Arch K ≃L[ℝ] (Idx K → ℝ) := (archFw K).symm

lemma archFw_coord (x : 𝓞 K) : archFw K (fun i => (coord x i : ℝ)) = emb x := by
  rw [←mixedCoord_apply]
  change mixedArch K ((mixedCoord K).symm (mixedCoord K (mixedEmbedding K (x : K)))) = _
  rw [ContinuousLinearEquiv.symm_apply_apply]
  rfl

lemma archInv_emb (x : 𝓞 K) : archInv K (emb x) = fun i => (coord x i : ℝ) := by
  rw [←archFw_coord,archInv,ContinuousLinearEquiv.symm_apply_apply]

lemma archFw_archInv (x : Arch K) : archFw K (archInv K x) = x :=
  (archFw K).apply_symm_apply _

lemma archInv_archFw (x : Idx K → ℝ) : archInv K (archFw K x) = x :=
  (archFw K).symm_apply_apply _

end ComplexPlaces
end CMGold
end
end

section
-- Bundled module SiegelLattice
/- A zero mean character annihilates the sum of all translations over
a complete system of residues. Repeating the identity as often as the
degree gives enough decay for local normal convergence. -/

open NumberField Filter Topology Finset
open scoped ContDiff Classical
noncomputable section
namespace CMGold

variable {K : Type} [Field K] [NumberField K]

/-- The mixed embedding lattice has rank equal to the degree. -/
lemma summable_one_add_norm_emb_rpow (K : Type) [Field K] [NumberField K] {r : ℝ}
    (hr : r < -(deg K : ℝ)) :
    Summable (fun x : 𝓞 K => (1 + ‖emb x‖) ^ r) := by
  let j : 𝓞 K → mixedEmbedding.integerLattice K :=
    fun x => ⟨mixedEmbedding K (x : K), x, rfl⟩
  have hj : Function.Injective j := by
    intro x y h
    exact RingOfIntegers.coe_injective (mixedEmbedding_injective K (congrArg Subtype.val h))
  have h0 : r < - (Module.finrank ℤ (mixedEmbedding.integerLattice K) : ℝ) := by
    rw [ZLattice.rank ℝ, mixedEmbedding.finrank, ← deg_eq]
    exact hr
  refine Summable.of_norm_bounded_eventually
    ((ZLattice.summable_norm_rpow (mixedEmbedding.integerLattice K) r h0).comp_injective hj) ?_
  filter_upwards [Filter.eventually_cofinite_ne (0 : 𝓞 K)] with x hx
  have hn : 0 < ‖emb x‖ := by
    obtain ⟨v⟩ := (inferInstance : Nonempty (InfinitePlace K))
    exact (norm_pos_iff.mpr (emb_ne_zero hx v)).trans_le (norm_le_pi_norm _ v)
  change ‖(1 + ‖emb x‖) ^ r‖ ≤ ‖mixedEmbedding K (x : K)‖ ^ r
  rw [norm_mixedEmbedding_eq, Real.norm_of_nonneg (by positivity)]
  exact Real.rpow_le_rpow_of_nonpos hn (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) (deg K)])

variable {d : 𝓞 K}

private lemma summable_char_factor (hd : d ≠ 0) (χ : QChar d)
    {f : 𝓞 K → ℂ} (hf : Summable f) :
    Summable fun x : 𝓞 K => qCharEval χ x * f x := by
  refine Summable.of_norm_bounded hf.norm fun x => ?_
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (norm_qCharEval_le_one hd χ x)

omit [NumberField K] in
private lemma zero_sum_translated (χ : QChar d) [Fintype (QMod d)] (hχ : χ ≠ 1)
    (rep : QMod d → 𝓞 K) (hrep : ∀ i, qModMk d (rep i) = i) (x : 𝓞 K) :
    ∑ i, qCharEval χ (x - rep i) = 0 := by
  refine (Fintype.sum_equiv (Equiv.subLeft (qModMk d x)) _ (fun j => χ j) ?_).trans
    (sum_qChar_apply_eq_zero_of_ne_one hχ)
  intro i
  simp only [qCharEval, map_sub, hrep, Equiv.subLeft_apply]

private lemma sum_translates_zero (hd : d ≠ 0) (χ : QChar d) [Fintype (QMod d)]
    (hχ : χ ≠ 1) (rep : QMod d → 𝓞 K) (hrep : ∀ i, qModMk d (rep i) = i)
    {f : 𝓞 K → ℂ} (hf : Summable f) :
    ∑ i, ∑' x : 𝓞 K, qCharEval χ x * f (x + rep i) = 0 := by
  have he (i : QMod d) :
      ∑' x : 𝓞 K, qCharEval χ x * f (x + rep i) =
      ∑' x : 𝓞 K, qCharEval χ (x - rep i) * f x := by
    simpa using
      (Equiv.addRight (rep i)).tsum_eq (fun x => qCharEval χ (x - rep i) * f x)
  have hs (i : QMod d) : Summable fun x => qCharEval χ (x - rep i) * f x := by
    refine Summable.of_norm_bounded hf.norm fun x => ?_
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (norm_qCharEval_le_one hd χ _)
  simp_rw [he]
  rw [← Summable.tsum_finsetSum fun i _ => hs i]
  simp_rw [← Finset.sum_mul, zero_sum_translated χ hχ rep hrep, zero_mul, tsum_zero]

private lemma sum_shiftDiff (hd : d ≠ 0) (χ : QChar d) [Fintype (QMod d)] (hχ : χ ≠ 1)
    (rep : QMod d → 𝓞 K) (hrep : ∀ i, qModMk d (rep i) = i)
    {g : Arch K → ℂ} (hg : Summable (fun x => g (emb x))) :
    Summable (fun x => shiftDiff (fun i => emb (rep i)) g (emb x)) ∧
    ∑' x, qCharEval χ x * shiftDiff (fun i => emb (rep i)) g (emb x) =
      (Fintype.card (QMod d) : ℂ) * ∑' x, qCharEval χ x * g (emb x) := by
  have hs (i : QMod d) : Summable fun x => g (emb (x + rep i)) :=
    hg.comp_injective (Equiv.addRight (rep i)).injective
  simp only [shiftDiff, ← emb_add]
  refine ⟨summable_sum fun i _ => hg.sub (hs i), ?_⟩
  have hc := summable_char_factor hd χ hg
  have hc' (i : QMod d) := summable_char_factor hd χ (hs i)
  simp_rw [Finset.mul_sum, mul_sub]
  rw [Summable.tsum_finsetSum fun i _ => hc.sub (hc' i)]
  simp_rw [fun i => hc.tsum_sub (hc' i)]
  rw [Finset.sum_sub_distrib, sum_translates_zero hd χ hχ rep hrep hg, sub_zero,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private lemma sum_manyDiff (hd : d ≠ 0) (χ : QChar d) [Fintype (QMod d)] (hχ : χ ≠ 1)
    (rep : QMod d → 𝓞 K) (hrep : ∀ i, qModMk d (rep i) = i)
    {g : Arch K → ℂ} (hg : Summable (fun x => g (emb x))) (n : ℕ) :
    ∑' x, qCharEval χ x * manyDiff (fun i => emb (rep i)) n g (emb x) =
      (Fintype.card (QMod d) : ℂ) ^ n * ∑' x, qCharEval χ x * g (emb x) := by
  induction n generalizing g with
  | zero => simp [manyDiff]
  | succ n ih =>
    obtain ⟨hs,he⟩ := sum_shiftDiff hd χ hχ rep hrep hg
    rw [manyDiff, ih hs, he, pow_succ, mul_assoc]

/-- A smooth holomorphic family on the archimedean vector space gives
a holomorphic continuation of the lattice sum against a nontrivial character.
Only a bound on the derivative of order equal to the degree is required
outside the half-plane of absolute convergence. -/
theorem analytic_lattice_sum (hd : d ≠ 0) {χ : QChar d} (hχ : χ ≠ 1)
    (g : ℂ → Arch K → ℂ) (hhol : ∀ x, Differentiable ℂ fun s => g s x)
    (hsm : ∀ s, ContDiff ℝ ∞ (g s))
    (hbound : ∀ S : Set ℂ, IsCompact S → (∀ s ∈ S, 0 < s.re) →
      ∃ C σ : ℝ, 0 < C ∧ 0 < σ ∧ ∀ s ∈ S, ∀ x : Arch K,
        ‖iteratedFDeriv ℝ (deg K) (g s) x‖ ≤ C * (1 + ‖x‖)^(-(deg K : ℝ) - σ))
    (hsum : ∀ s : ℂ, 1 < s.re → Summable (fun z : 𝓞 K => g s (emb z))) :
    ∃ Lext : ℂ → ℂ, DifferentiableOn ℂ Lext {s : ℂ | 0 < s.re} ∧
      ∀ s : ℂ, 1 < s.re → Lext s = ∑' z : 𝓞 K, qCharEval χ z * g s (emb z) := by
  let : Fintype (QMod d) := fintypeQMod hd
  choose rep hrep using (qModMk_surjective d)
  let u : QMod d → Arch K := fun i => emb (rep i)
  let N := (Fintype.card (QMod d) : ℂ) ^ deg K
  have hN : N ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')
  let term : 𝓞 K → ℂ → ℂ := fun z s => qCharEval χ z * manyDiff u (deg K) (g s) (emb z)
  have hterm (z : 𝓞 K) : Differentiable ℂ (term z) :=
    (differentiable_const _).mul (differentiable_manyDiff u (deg K) hhol (emb z))
  have hdiff : DifferentiableOn ℂ (fun s => ∑' z, term z s) {s : ℂ | 0 < s.re} := by
    intro s₀ hs₀
    change 0 < s₀.re at hs₀
    let S := Metric.closedBall s₀ (s₀.re / 2)
    have hS : ∀ s ∈ S, 0 < s.re := by
      intro s hs
      have h := Complex.re_le_norm (s₀ - s)
      rw [Complex.sub_re, norm_sub_rev, ← dist_eq_norm_sub] at h
      linarith only [h, Metric.mem_closedBall.mp hs, hs₀]
    obtain ⟨C,σ,hC,hσ,hb⟩ := hbound S (isCompact_closedBall _ _) hS
    have hr : -(deg K : ℝ) - σ < -(deg K : ℝ) := by linarith only [hσ]
    obtain ⟨B,_,hB⟩ := manyDiff_bound u (deg K)
      (hr.le.trans (neg_nonpos.mpr (Nat.cast_nonneg _))) hC.le
    let U := Metric.ball s₀ (s₀.re / 2)
    have hu : IsOpen U := Metric.isOpen_ball
    have hsumB := (summable_one_add_norm_emb_rpow K hr).mul_left B
    have hle : ∀ z : 𝓞 K, ∀ s ∈ U, ‖term z s‖ ≤ B * (1 + ‖emb z‖) ^ (-(deg K : ℝ) - σ) := by
      intro z s hs
      dsimp only [term]
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (norm_qCharEval_le_one hd χ z)).trans
        (hB _ (hsm s) (hb s (Metric.ball_subset_closedBall hs)) (emb z))
    have H := Complex.differentiableOn_tsum_of_summable_norm hsumB
      (fun z => (hterm z).differentiableOn) hu hle
    exact (H.differentiableAt (Metric.ball_mem_nhds _ (half_pos hs₀))).differentiableWithinAt
  refine ⟨fun s => N⁻¹ * ∑' z, term z s, (differentiableOn_const _).mul hdiff, ?_⟩
  intro s hs
  have he : ∑' z, term z s = N * ∑' z : 𝓞 K, qCharEval χ z * g s (emb z) :=
    sum_manyDiff hd χ hχ rep hrep (hsum s hs) (deg K)
  exact (congrArg (N⁻¹ * ·) he).trans (inv_mul_cancel_left₀ hN _)

end CMGold
end
end

section
-- Bundled module Units
open NumberField
open scoped Classical
noncomputable section
namespace CMGold

variable {K : Type} [Field K] [NumberField K]

open NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone

/-- Only finitely many units lie in a fixed archimedean ball. -/
theorem finite_bounded_units (K : Type) [Field K] [NumberField K] (B : ℝ) :
    Set.Finite {u : (𝓞 K)ˣ | ∀ v, ‖emb (u : 𝓞 K) v‖ ≤ B} := by
  refine Set.Finite.of_finite_image ?_ (NumberField.Units.coe_injective K).injOn
  refine (Embeddings.finite_of_norm_le K ℂ B).subset ?_
  rintro _ ⟨u, hu, rfl⟩
  refine ⟨u.val.prop, (InfinitePlace.le_iff_le _ _).mp ?_⟩
  intro v
  simpa only [emb, InfinitePlace.norm_embedding_eq] using hu v

private theorem norm_mixed_int (x : 𝓞 K) :
    mixedEmbedding.norm (mixedEmbedding K (x : K)) = (nrm x : ℝ) := by
  rw [nrm, Nat.cast_natAbs, ← Rat.cast_intCast, Int.cast_abs, Algebra.coe_norm_int,
    mixedEmbedding.norm_eq_norm]

section PID

variable [IsPrincipalIdealRing (𝓞 K)]

private theorem exists_cone_generator (I : Ideal (𝓞 K)) :
    ∃ x : 𝓞 K, spanI x = I ∧
      (x ≠ 0 → mixedEmbedding K (x : K) ∈ fundamentalCone K) := by
  let y := Submodule.IsPrincipal.generator I
  have hy : spanI y = I := Submodule.IsPrincipal.span_singleton_generator I
  by_cases h : y = 0
  · exact ⟨y, hy, fun hn => (hn h).elim⟩
  have hn : mixedEmbedding.norm (mixedEmbedding K (y : K)) ≠ 0 := by
    rw [norm_mixed_int, Nat.cast_ne_zero]
    exact mt nrm_eq_zero.mp h
  obtain ⟨u, hu⟩ := exists_unit_smul_mem hn
  refine ⟨y * (u : 𝓞 K), ?_, fun _ => ?_⟩
  · exact (Ideal.span_singleton_eq_span_singleton.mpr (show Associated y (y * (u : 𝓞 K))
      from ⟨u, rfl⟩)).symm.trans hy
  · have he : u • mixedEmbedding K (y : K) = mixedEmbedding K ((y * (u : 𝓞 K) : 𝓞 K) : K) :=
      unit_smul_eq_iff_mul_eq.mpr (mul_comm _ _)
    exact he ▸ hu

/-- Fix a generator in the fundamental cone, with zero for the zero ideal. -/
def gen (I : Ideal (𝓞 K)) : 𝓞 K := Classical.choose (exists_cone_generator I)

theorem spanI_gen (I : Ideal (𝓞 K)) : spanI (gen I) = I :=
  (Classical.choose_spec (exists_cone_generator I)).1

theorem gen_injective : Function.Injective (gen (K := K)) :=
  Function.LeftInverse.injective spanI_gen

theorem nrm_gen (I : Ideal (𝓞 K)) : nrm (gen I) = Ideal.absNorm I := by
  rw [← absNorm_spanI, spanI_gen]

theorem gen_eq_zero {I : Ideal (𝓞 K)} : gen I = 0 ↔ I = 0 := by
  rw [← spanI_eq_zero, spanI_gen]

theorem gen_ne_zero {I : Ideal (𝓞 K)} (h : I ≠ 0) : gen I ≠ 0 :=
  mt gen_eq_zero.mp h

theorem gen_span (x : 𝓞 K) : Associated (gen (spanI x)) x :=
  Ideal.span_singleton_eq_span_singleton.mp (spanI_gen _)

theorem spanI_eq_iff_exists_unit {x : 𝓞 K} {I : Ideal (𝓞 K)} :
    spanI x = I ↔ ∃ u : (𝓞 K)ˣ, x = gen I * (u : 𝓞 K) := by
  constructor
  · rintro rfl
    obtain ⟨u, hu⟩ := gen_span x
    exact ⟨u, hu.symm⟩
  · rintro ⟨u, rfl⟩
    exact (Ideal.span_singleton_eq_span_singleton.mpr (show Associated (gen I) (gen I * (u : 𝓞 K))
      from ⟨u, rfl⟩)).symm.trans (spanI_gen I)

end PID

/-- On the compact norm one slice, each individual absolute value stays
bounded and bounded away from zero. -/
private theorem slice_bound (K : Type) [Field K] [NumberField K] :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x ∈ fundamentalCone K, mixedEmbedding.norm x = 1 →
      ∀ v, normAtPlace v x ≤ C ∧ (normAtPlace v x)⁻¹ ≤ C := by
  let S := closure (normLeOne K) ∩ {x : mixedSpace K | mixedEmbedding.norm x = 1}
  have hS : IsCompact S := (isBounded_normLeOne K).isCompact_closure.inter_right
    (isClosed_eq (mixedEmbedding.continuous_norm K) continuous_const)
  have hbound (v : InfinitePlace K) : ∃ B : ℝ, ∀ x ∈ S,
      normAtPlace v x ≤ B ∧ (normAtPlace v x)⁻¹ ≤ B := by
    have hn : ∀ x ∈ S, normAtPlace v x ≠ 0 := by
      intro x hx
      have he : mixedEmbedding.norm x = 1 := hx.2
      exact mixedEmbedding.norm_ne_zero_iff.mp (ne_zero_of_eq_one he) v
    have hc : ContinuousOn (normAtPlace v) S := (continuous_normAtPlace v).continuousOn
    obtain ⟨B, hB⟩ := hS.exists_bound_of_continuousOn hc
    obtain ⟨D, hD⟩ := hS.exists_bound_of_continuousOn (hc.inv₀ hn)
    refine ⟨max B D, fun x hx => ?_⟩
    exact ⟨((le_abs_self _).trans (hB x hx)).trans (le_max_left _ _),
      ((le_abs_self _).trans (hD x hx)).trans (le_max_right _ _)⟩
  choose C hC using hbound
  obtain ⟨B, hB⟩ := (Set.finite_range C).bddAbove
  refine ⟨max 1 B, le_max_left _ _, fun x hx he v => ?_⟩
  have hxS : x ∈ S := ⟨subset_closure (mem_normLeOne.mpr ⟨hx, he.le⟩), he⟩
  have hv : C v ≤ max 1 B := (hB (Set.mem_range_self v)).trans (le_max_right _ _)
  exact ⟨(hC v x hxS).1.trans hv, (hC v x hxS).2.trans hv⟩

private theorem cone_bound (K : Type) [Field K] [NumberField K] :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x ∈ fundamentalCone K, ∀ v,
      (mixedEmbedding.norm x) ^ (1 / (deg K : ℝ)) / C ≤ normAtPlace v x ∧
      normAtPlace v x ≤ C * (mixedEmbedding.norm x) ^ (1 / (deg K : ℝ)) := by
  obtain ⟨C, hC, hslice⟩ := slice_bound K
  refine ⟨C, hC, fun x hx v => ?_⟩
  let t := (mixedEmbedding.norm x) ^ (1 / (deg K : ℝ))
  have hp := norm_pos_of_mem hx
  have ht : 0 < t := Real.rpow_pos_of_pos hp _
  have ht' : t ^ deg K = mixedEmbedding.norm x := by
    rw [show t = (mixedEmbedding.norm x) ^ (deg K : ℝ)⁻¹ by rw [← one_div]]
    exact Real.rpow_inv_natCast_pow hp.le (deg_pos K).ne'
  have hy := smul_mem_of_mem hx (inv_ne_zero ht.ne')
  have he : mixedEmbedding.norm (t⁻¹ • x) = 1 := by
    rw [mixedEmbedding.norm_smul, abs_of_pos (inv_pos.mpr ht), ← deg_eq, inv_pow, ht',
      inv_mul_cancel₀ hp.ne']
  obtain ⟨hu, hl⟩ := hslice _ hy he v
  have hlow := (inv_le_iff_one_le_mul₀ (normAtPlace_pos_of_mem hy v)).mp hl
  rw [normAtPlace_smul, abs_of_pos (inv_pos.mpr ht)] at hu hlow
  constructor
  · apply (div_le_iff₀ (zero_lt_one.trans_le hC)).mpr
    calc
      t = t * 1 := (mul_one _).symm
      _ ≤ t * (C * (t⁻¹ * normAtPlace v x)) := mul_le_mul_of_nonneg_left hlow ht.le
      _ = normAtPlace v x * C := by field_simp
  · rw [mul_comm C]
    exact (inv_mul_le_iff₀ ht).mp hu

/-- The chosen generators are simultaneously comparable at every place to
the positive degree root of the ideal norm. -/
theorem gen_emb_bounds (K : Type) [Field K] [NumberField K] [IsPrincipalIdealRing (𝓞 K)] :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (I : Ideal (𝓞 K)) (v : InfinitePlace K),
      (Ideal.absNorm I : ℝ) ^ (1 / (deg K : ℝ)) / C ≤ ‖emb (gen I) v‖ ∧
      ‖emb (gen I) v‖ ≤ C * (Ideal.absNorm I : ℝ) ^ (1 / (deg K : ℝ)) := by
  obtain ⟨C, hC, hf⟩ := cone_bound K
  refine ⟨C, hC, fun I v => ?_⟩
  by_cases h : gen I = 0
  · have hn : Ideal.absNorm I = 0 := by rw [← nrm_gen, nrm_eq_zero]; exact h
    simp [h, hn, emb]
  · have hx := (Classical.choose_spec (exists_cone_generator I)).2 h
    have hv := hf _ hx v
    change (mixedEmbedding.norm (mixedEmbedding K (gen I : K))) ^ (1 / (deg K : ℝ)) / C ≤
      normAtPlace v (mixedEmbedding K (gen I : K)) ∧
      normAtPlace v (mixedEmbedding K (gen I : K)) ≤
        C * (mixedEmbedding.norm (mixedEmbedding K (gen I : K))) ^ (1 / (deg K : ℝ)) at hv
    rw [norm_mixed_int, nrm_gen, normAtPlace_apply] at hv
    simpa only [emb, InfinitePlace.norm_embedding_eq] using hv

/-- Act by a single unit to balance all nonzero components of an
archimedean vector. Only their absolute values enter this assertion. -/
theorem balance_arch (K : Type) [Field K] [NumberField K] :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x : Arch K, (∀ v, x v ≠ 0) →
      ∃ ε : (𝓞 K)ˣ, ∀ i j,
        ‖emb (ε : 𝓞 K) i * x i‖ ≤ C * ‖emb (ε : 𝓞 K) j * x j‖ := by
  obtain ⟨C, hC, hf⟩ := cone_bound K
  refine ⟨C * C, one_le_mul_of_one_le_of_one_le hC hC, fun x hx => ?_⟩
  let y : mixedSpace K := mixedSpaceOfRealSpace fun v => ‖x v‖
  have hy (v : InfinitePlace K) : normAtPlace v y = ‖x v‖ :=
    normAtPlace_mixedSpaceOfRealSpace (x := fun w => ‖x w‖) (norm_nonneg _)
  have hn : mixedEmbedding.norm y ≠ 0 := by
    rw [mixedEmbedding.norm_ne_zero_iff]
    intro v
    rw [hy]
    exact norm_ne_zero_iff.mpr (hx v)
  obtain ⟨ε, hε⟩ := exists_unit_smul_mem hn
  have he (v : InfinitePlace K) :
      ‖emb (ε : 𝓞 K) v * x v‖ = normAtPlace v (ε • y) := by
    rw [unitSMul_smul, map_mul, hy, normAtPlace_apply, norm_mul, emb,
      InfinitePlace.norm_embedding_eq]
  refine ⟨ε, fun i j => ?_⟩
  rw [he, he, mul_assoc]
  have hCp := zero_lt_one.trans_le hC
  refine (hf _ hε i).2.trans (mul_le_mul_of_nonneg_left ?_ hCp.le)
  rw [mul_comm]
  exact (div_le_iff₀ hCp).mp (hf _ hε j).1

end CMGold
end
end
