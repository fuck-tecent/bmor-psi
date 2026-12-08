import Conjectures.Goldbach.MertensGuinandWeilAndLittlewoodS.AnalyticToolsGammaDigammaRealPart
import Conjectures.Goldbach.MertensGuinandWeilAndLittlewoodS.AnalyticToolsGammaStirling
import Conjectures.Goldbach.MertensGuinandWeilAndLittlewoodS.RiemannZetaZeroCounting
import Conjectures.Goldbach.MertensGuinandWeilAndLittlewoodS.AnalyticToolsEntireFunctionsCenteredPoleTranslation
-- Ported from AnalyticNumberTheory.AnalyticTools.EntireFunctions.LocalPoleWindow in the trusted Migrated/lixiang90 snapshot (author lixiang90); comments stripped, imports renamed.

section


noncomputable section

open Complex
open AnalyticNumberTheory.AnalyticTools.Gamma

namespace AnalyticNumberTheory.RiemannZeta

theorem poissonMass_sub_re_logDeriv_estimate (hRH : RiemannHypothesisProp) :
    ∃ C > 0, ∀ (Z : ZetaZeroEnumeration) {s : ℂ}, 0 < s.re → s.re ≤ 2 → 2 ≤ |s.im| →
      riemannZeta s ≠ 0 →
      |Z.poissonMass s - (deriv riemannZeta s / riemannZeta s).re -
        (1/2) * Real.log (|s.im|/(2*Real.pi))| ≤ C / |s.im| := by
  obtain ⟨D, hD, H⟩ := abs_re_digamma_sub_log_height_le 2 (by norm_num)
  refine ⟨1+D, by positivity, ?_⟩
  intro Z s hs hs₂ ht hζ
  have ht₀ : 0 < |s.im| := two_pos.trans_le ht
  have hs₀ : s ≠ 0 := fun he => by simp [he] at hs
  have hs₁ : s ≠ 1 := fun he => by rw [he, Complex.one_im, abs_zero] at ht; linarith
  let z : ℂ := s/2+1
  have hzre : z.re = s.re/2+1 := by simp [z]
  have hzim : |z.im| = |s.im|/2 := by simp [z, abs_div]
  have hgz := H z (by rw [hzre, abs_of_nonneg (by linarith)]; linarith)
    (by rw [hzim]; linarith)
  rw [hzim] at hgz
  have hp : |((1 : ℂ)/(s-1)).re| ≤ 1/|s.im| := by
    apply (Complex.abs_re_le_norm _).trans
    rw [norm_div, norm_one]
    apply one_div_le_one_div_of_le ht₀
    simpa only [Complex.sub_im, Complex.one_im, sub_zero] using Complex.abs_im_le_norm (s-1)
  have hlog : Real.log (|s.im|/(2*Real.pi)) = Real.log (|s.im|/2) - Real.log Real.pi := by
    rw [← Real.log_div (div_pos ht₀ two_pos).ne' Real.pi_ne_zero]
    congr 1
    ring
  have he : Z.poissonMass s - (deriv riemannZeta s / riemannZeta s).re -
      (1/2) * Real.log (|s.im|/(2*Real.pi)) =
      ((1 : ℂ)/(s-1)).re + (1/2) * ((AnalyticTools.Gamma.digamma z).re - Real.log (|s.im|/2)) := by
    rw [← Z.re_logDeriv_xi_eq_poissonMass hRH hs₀ (fun hz => hζ (xi_eq_zero_iff.mp hz).1),
      xi_logDeriv_eq_parts hs hs₁ hζ, hlog]
    change _ = _ + (1/2) * ((AnalyticTools.Gamma.digamma (s/2+1)).re - _)
    simp only [Complex.add_re, Complex.sub_re]
    norm_num [Complex.mul_re]
    ring
  rw [he]
  calc
    _ ≤ |((1 : ℂ)/(s-1)).re| + |(1/2 : ℝ) * ((AnalyticTools.Gamma.digamma z).re - Real.log (|s.im|/2))| := abs_add_le ..
    _ ≤ 1/|s.im| + (1/2) * (D/(|s.im|/2)) := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1/2)]
      exact add_le_add hp (mul_le_mul_of_nonneg_left hgz (by norm_num))
    _ = (1+D) / |s.im| := by ring

end AnalyticNumberTheory.RiemannZeta

end

end

section


noncomputable section

open Complex Filter
open AnalyticNumberTheory.RiemannZeta

namespace AnalyticNumberTheory.PrimeDistribution

theorem selberg_poissonMass_and_logDeriv_le (hRH : RiemannHypothesisProp) :
    ∃ B > 0, ∀ (Z : ZetaZeroEnumeration) {s : ℂ} {u : ℝ},
      1/2 < s.re → s.re ≤ 2 → 2 ≤ |s.im| → 1 ≤ u → 2 ≤ (s.re-1/2)*u →
      Z.poissonMass s ≤ B * (Real.exp (u+u) + Real.log (|s.im|)) ∧
      ‖deriv riemannZeta s / riemannZeta s‖ ≤
        B * (Real.exp (u+u) + Real.exp (-((s.re-1/2)*u)) * Real.log (|s.im|)) := by
  obtain ⟨C, hC, HC⟩ := poissonMass_sub_re_logDeriv_estimate hRH
  let A := Real.log 4 + 8
  have hA : 0 < A := by dsimp [A]; positivity
  let B := 2*(A+C+1)
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨A+B, by positivity, ?_⟩
  intro Z s u hs hs₂ ht hu hδu
  let X := Real.exp (u+u)
  let L := Real.log (|s.im|)
  let q := Real.exp (-((s.re-1/2)*u))
  let D := deriv riemannZeta s / riemannZeta s
  have hL : 0 ≤ L := Real.log_nonneg (one_le_two.trans ht)
  have hX : 1 ≤ X := Real.one_le_exp_iff.mpr (by linarith)
  have hx₀ : 0 ≤ X := zero_le_one.trans hX
  have hq₀ : 0 ≤ q := (Real.exp_pos _).le
  have hq : q ≤ 1/2 := by
    dsimp only [q]
    rw [Real.exp_neg, ← one_div]
    apply one_div_le_one_div_of_le two_pos
    linarith [Real.add_one_le_exp ((s.re-1/2)*u)]
  have hF₀ : 0 ≤ Z.poissonMass s :=
    mul_nonneg (sub_nonneg.mpr hs.le) (tsum_nonneg fun _ => inv_nonneg.mpr (sq_nonneg _))
  have hD : ‖D‖ ≤ A*X + q*Z.poissonMass s :=
    norm_logDeriv_selberg_le Z hRH hs (one_le_two.trans ht) hu hδu
  have hζ := riemannHypothesisProp_iff_ne_zero_of_half_lt_re.mp hRH s hs
  have hP := (le_abs_self _).trans (HC Z (by linarith) hs₂ ht hζ)
  have ht₀ := two_pos.trans_le ht
  have hlog : Real.log (|s.im|/(2*Real.pi)) ≤ L := by
    apply Real.log_le_log (div_pos ht₀ (mul_pos two_pos Real.pi_pos))
    exact div_le_self ht₀.le (by linarith [Real.two_le_pi])
  have hC₁ := (div_le_self hC.le (one_le_two.trans ht)).trans (le_mul_of_one_le_right hC.le hX)
  have hF : Z.poissonMass s ≤ B*(X+L) := by
    calc
      _ ≤ (2*(A+C))*X + 2*L := by
        change Z.poissonMass s - D.re - _ ≤ _ at hP
        linarith [Complex.re_le_norm D, mul_le_mul_of_nonneg_right hq hF₀]
      _ ≤ B*X + B*L := add_le_add
        (mul_le_mul_of_nonneg_right (by dsimp [B]; linarith) hx₀)
        (mul_le_mul_of_nonneg_right (by dsimp [B]; linarith) hL)
      _ = _ := (mul_add ..).symm
  constructor
  · exact hF.trans (mul_le_mul_of_nonneg_right (by linarith) (add_nonneg hx₀ hL))
  · change ‖D‖ ≤ (A+B)*(X+q*L)
    calc
      _ ≤ A*X + q*(B*(X+L)) := hD.trans (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hF hq₀))
      _ = A*X + B*(q*X) + B*(q*L) := by ring
      _ ≤ A*X + B*X + (A+B)*(q*L) := by
        have hqx := mul_le_of_le_one_left hx₀ (show q ≤ 1 by linarith)
        exact add_le_add (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hqx hB.le))
          (mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hq₀ hL))
      _ = _ := by ring

end AnalyticNumberTheory.PrimeDistribution

end

end

section


noncomputable section

open Complex
open AnalyticNumberTheory.AnalyticTools.Gamma

namespace AnalyticNumberTheory.RiemannZeta

theorem norm_logDeriv_xi_sub_zeta_le :
    ∃ C > 0, ∀ {s : ℂ}, -1 ≤ s.re → s.re ≤ 2 → 4 ≤ |s.im| → riemannZeta s ≠ 0 →
      ‖deriv xi s / xi s - deriv riemannZeta s / riemannZeta s‖ ≤ Real.log (|s.im|) + C := by
  let P := (1/2 : ℂ) * (Real.log Real.pi : ℂ)
  let G : ℝ := Real.log (1 + (max |(0:ℝ)| |(2:ℝ)|)^2)/2 + Real.pi +
    (1/2 + (1+8*((max |(0:ℝ)| |(2:ℝ)|)^2+1)^(3/2 : ℝ))/12)
  refine ⟨1 + ‖P‖ + |G|, by positivity, ?_⟩
  intro s hs hs₂ ht hζ
  have ht₀ : 0 < |s.im| := by linarith
  have hs₁ : s ≠ 1 := fun he => by rw [he, Complex.one_im, abs_zero] at ht; linarith
  let z : ℂ := s/2+1
  have hr : z.re = s.re/2+1 := by simp [z]
  have hi : |z.im| = |s.im|/2 := by simp [z, abs_div]
  have hstrip := norm_digamma_strip_le (σ₁ := 0) (σ₂ := 2) (σ := z.re) (t := z.im)
    ⟨by rw [hr]; linarith, by rw [hr]; linarith⟩ (by rw [hi]; linarith)
  rw [Complex.re_add_im, hi] at hstrip
  have hlog := Real.log_le_log (div_pos ht₀ two_pos) (div_le_self ht₀.le (by norm_num : (1 : ℝ) ≤ 2))
  have hgam : ‖AnalyticTools.Gamma.digamma z‖ ≤ Real.log (|s.im|) + G := by
    dsimp only [G]
    linarith only [hstrip, hlog]
  have hhalf : ‖(1/2 : ℂ)*AnalyticTools.Gamma.digamma z‖ ≤ (Real.log (|s.im|) + |G|)/2 := by
    rw [norm_mul, show ‖(1/2 : ℂ)‖ = (1/2 : ℝ) by norm_num]
    linarith only [hgam, le_abs_self G]
  have hp : ‖(1 : ℂ)/(s-1)‖ ≤ 1 := by
    rw [norm_div, norm_one]
    exact div_le_self zero_le_one (by
      have h := Complex.abs_im_le_norm (s-1)
      rw [Complex.sub_im, Complex.one_im, sub_zero] at h
      linarith)
  have htriv (m : ℕ) : s ≠ -2*(m : ℂ) := by
    intro he
    have him := congrArg Complex.im he
    simp [Complex.mul_im] at him
    rw [him, abs_zero] at ht
    linarith
  rw [xi_logDeriv_eq_parts_of_ne_neg_even htriv hs₁ hζ, add_sub_cancel_right]
  change ‖1/(s-1) - P + (1/2 : ℂ)*AnalyticTools.Gamma.digamma z‖ ≤ _
  exact (norm_add_le _ _).trans ((add_le_add (norm_sub_le _ _) hhalf).trans
    (by linarith [Real.log_nonneg (show 1 ≤ |s.im| by linarith), abs_nonneg G]))

end AnalyticNumberTheory.RiemannZeta

end

end

section


noncomputable section

open Complex Finset

namespace AnalyticNumberTheory.AnalyticTools.EntireFunctions

theorem norm_centeredPole_sub_window_le (a : ℕ → ℂ) (S : Finset ℕ) {s w : ℂ} {K : ℝ}
    (ha : ∀ n, a n ≠ 0) (hs : ∀ n, s ≠ a n) (hw : ∀ n, w ≠ a n)
    (hS : Summable fun n => centeredPole (a n) s) (hW : Summable fun n => centeredPole (a n) w)
    (h₂ : Summable fun n => (‖a n-w‖^2)⁻¹)
    (hin : ∀ n ∈ S, ‖w-a n‖ ≤ K)
    (hout : ∀ n ∉ S, ‖w-s‖ * ‖w-a n‖ ≤ K * ‖s-a n‖) :
    ‖(∑' n, centeredPole (a n) s) - (∑' n, centeredPole (a n) w) -
      ∑ n ∈ S, 1/(s-a n)‖ ≤ K * ∑' n, (‖a n-w‖^2)⁻¹ := by
  let g (n : ℕ) : ℂ := if n ∈ S then 1/(s-a n) else 0
  have hg : HasSum g (∑ n ∈ S, 1/(s-a n)) := by
    have hsupport (n : ℕ) (hn : n ∉ S) : g n = 0 := by simp [g, hn]
    have h := hasSum_sum_of_ne_finset_zero (L := .unconditional ℕ) hsupport
    have he : (∑ n ∈ S, g n) = ∑ n ∈ S, 1/(s-a n) := sum_congr rfl (fun n hn => by simp [g, hn])
    exact he ▸ h
  have H := (hS.hasSum.sub hW.hasSum).sub hg
  rw [← H.tsum_eq]
  apply tsum_of_norm_bounded (h₂.hasSum.mul_left K)
  intro n
  dsimp only [Pi.sub_apply, g]
  rw [centeredPole_eq (ha n) (hs n), centeredPole_eq (ha n) (hw n), add_sub_add_right_eq_sub, norm_sub_rev (a n) w, ← div_eq_mul_inv]
  have hwp := norm_pos_iff.mpr (sub_ne_zero.mpr (hw n))
  have hsp := norm_pos_iff.mpr (sub_ne_zero.mpr (hs n))
  by_cases hn : n ∈ S
  · rw [ite_eq_left hn, show 1/(s-a n)-1/(w-a n)-1/(s-a n) = -(1/(w-a n)) by ring,
      norm_neg, norm_div, norm_one, div_le_div_iff₀ hwp (sq_pos_of_pos hwp)]
    nlinarith only [mul_le_mul_of_nonneg_right (hin n hn) hwp.le]
  · rw [ite_eq_right hn, sub_zero, one_div, one_div, inv_sub_inv (sub_ne_zero.mpr (hs n)) (sub_ne_zero.mpr (hw n)),
      sub_sub_sub_cancel_right, norm_div, norm_mul,
      div_le_div_iff₀ (mul_pos hsp hwp) (sq_pos_of_pos hwp)]
    nlinarith only [mul_le_mul_of_nonneg_right (hout n hn) hwp.le]

end AnalyticNumberTheory.AnalyticTools.EntireFunctions

end

end
