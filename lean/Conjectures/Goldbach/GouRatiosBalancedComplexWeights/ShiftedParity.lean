import Mathlib
import Conjectures.Goldbach.GouRatiosBalancedComplexWeights.ShiftedGamma
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.IntegratedRatios

open scoped Topology Classical
open Complex Real Set Metric Filter MeasureTheory
open GouMainAnalytic GouMainParity GouParityRecovery GouDoubleMellin GouMellinUniform
open GouWeightedParity GouParityError GouDirectKernelBound GouReflectedKernel GouLogDerivative
open GouWeightedDecay GouIntegratedRatios

namespace GouComplexWeights
noncomputable section

theorem weighted_inverse_eq_W {q : ℕ} [NeZero q] {a b s t α β : ℂ}
    (ha : 0 < a.re) (hb : 0 < b.re) (hs : 0 < (s - α).re) (ht : 0 < (t - β).re) :
    doubleMellin (s - α) (t - β) / (h q 0 a b - h q 1 a b) =
      (Complex.Gamma (s - α) / Complex.Gamma a) * (Complex.Gamma (t - β) / Complex.Gamma b) *
        arch q a b * mixing ((s - α) + (t - β)) / Complex.cos ((Real.pi : ℂ) * (a + b) / 2) := by
  rw [doubleMellin_eq_mixing hs ht, parity_denominator a b ha hb,
    Complex.Gammaℂ_def, Complex.Gammaℂ_def]
  have hp : (2 * Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (mul_pos (by norm_num) Real.pi_pos))
  have hga := Complex.Gamma_ne_zero_of_re_pos ha
  have hgb := Complex.Gamma_ne_zero_of_re_pos hb
  have hpow : (2 * Real.pi : ℂ) ^ (-a) * (2 * Real.pi : ℂ) ^ (-b) =
      (2 * Real.pi : ℂ) ^ (-(a + b)) := by
    rw [← Complex.cpow_add _ _ hp]
    congr 1
    ring
  have hid : (q : ℂ) ^ (a + b - 1) * (2 * (2 * Real.pi : ℂ) ^ (-a) * Complex.Gamma a) *
      (2 * (2 * Real.pi : ℂ) ^ (-b) * Complex.Gamma b) =
      4 * (q : ℂ) ^ (a + b - 1) * (2 * Real.pi : ℂ) ^ (-(a + b)) *
        Complex.Gamma a * Complex.Gamma b := by
    calc
      _ = 4 * (q : ℂ) ^ (a + b - 1) * ((2 * Real.pi : ℂ) ^ (-a) * (2 * Real.pi : ℂ) ^ (-b)) *
          Complex.Gamma a * Complex.Gamma b := by ring
      _ = _ := by rw [hpow]
  rw [hid, Complex.cpow_neg]
  unfold arch
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  field_simp

theorem weighted_inverse_bound_W {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 16) :
    ∃ K : ℝ, 0 < K ∧ ∀ (q : ℕ) [NeZero q],
      ∀ a b s t α β : ℂ,
        1 / 8 ≤ a.re → a.re ≤ 7 / 8 → 1 / 8 ≤ b.re → b.re ≤ 7 / 8 →
        s.re = 1 / 2 + η → t.re = 1 / 2 + η →
        0 ≤ α.re → α.re ≤ 1 / 2 → 0 ≤ β.re → β.re ≤ 1 / 2 → α.im + β.im = 0 →
        1 + η ≤ a.re + b.re → a.re + b.re ≤ 2 - η → |a.im - s.im| ≤ 1 → |b.im - t.im| ≤ 1 →
        ‖doubleMellin (s - α) (t - β) / (h q 0 a b - h q 1 a b)‖ ≤
          K * xiWeight α.im * (1 + |s.im|) ^ 2 * (1 + |t.im|) ^ 2 := by
  obtain ⟨KG, hKG, hG⟩ := gamma_shifted_ratio_bound hη hη1
  obtain ⟨KC, hKC, hCos⟩ := GouCosineBounds.cos_inverse_bound η hη
  refine ⟨KG ^ 2 * (2 * Real.pi) ^ 2 * Real.exp 20 * KC * Real.exp Real.pi, by positivity, ?_⟩
  intro q _ a b s t α β ha0 ha1 hb0 hb1 hs ht hα0 hα1 hβ0 hβ1 him hlo hhi hai hbi
  have hsa : 0 < (s - α).re := by simp only [Complex.sub_re, hs]; linarith
  have htb : 0 < (t - β).re := by simp only [Complex.sub_re, ht]; linarith
  have hsum_re : 0 ≤ ((s - α) + (t - β)).re := by simp only [Complex.add_re]; linarith
  have hsum_im : ((s - α) + (t - β)).im = (s + t).im := by
    simp only [Complex.add_im, Complex.sub_im]; linarith
  have hβim : |β.im| = |α.im| := by
    have : β.im = -α.im := by linarith
    rw [this, abs_neg]
  rw [weighted_inverse_eq_W (by linarith) (by linarith) hsa htb, div_eq_mul_inv]
  simp only [norm_mul]
  have hGa := hG s a α hs hα0 hα1 ha0 ha1 hai
  have hGb := hG t b β ht hβ0 hβ1 hb0 hb1 hbi
  rw [hβim] at hGb
  have hA := arch_bound q a b (by linarith) (by linarith)
  have hJ := mixing_bound hsum_re
  rw [hsum_im] at hJ
  have hC := hCos (a + b) (by rwa [Complex.add_re]) (by rwa [Complex.add_re])
  have he : Real.exp (Real.pi / 6 * |(s + t).im|) * Real.exp (-(Real.pi / 2) * |(a + b).im|) ≤
      Real.exp Real.pi := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hh := sum_im_close hai hbi
    nlinarith [Real.pi_pos, abs_nonneg (a + b).im]
  have hexp_xi : Real.exp (Real.pi / 2 * |α.im|) * Real.exp (Real.pi / 2 * |α.im|) =
      Real.exp (Real.pi * |α.im|) := by
    rw [← Real.exp_add]; congr 1; ring
  calc
    _ ≤ (KG * (1 + |α.im|) * Real.exp (Real.pi / 2 * |α.im|) * (1 + |s.im|) ^ 2) *
        (KG * (1 + |α.im|) * Real.exp (Real.pi / 2 * |α.im|) * (1 + |t.im|) ^ 2) *
        (2 * Real.pi) ^ 2 * (Real.exp 20 * Real.exp (Real.pi / 6 * |(s + t).im|)) *
        (KC * Real.exp (-(Real.pi / 2) * |(a + b).im|)) := by gcongr
    _ = KG ^ 2 * (2 * Real.pi) ^ 2 * Real.exp 20 * KC *
        ((1 + |α.im|) ^ 2 * (Real.exp (Real.pi / 2 * |α.im|) * Real.exp (Real.pi / 2 * |α.im|))) *
        (1 + |s.im|) ^ 2 * (1 + |t.im|) ^ 2 *
        (Real.exp (Real.pi / 6 * |(s + t).im|) * Real.exp (-(Real.pi / 2) * |(a + b).im|)) := by
        ring
    _ = KG ^ 2 * (2 * Real.pi) ^ 2 * Real.exp 20 * KC * xiWeight α.im *
        (1 + |s.im|) ^ 2 * (1 + |t.im|) ^ 2 *
        (Real.exp (Real.pi / 6 * |(s + t).im|) * Real.exp (-(Real.pi / 2) * |(a + b).im|)) := by
        rw [hexp_xi]; unfold xiWeight; ring
    _ ≤ KG ^ 2 * (2 * Real.pi) ^ 2 * Real.exp 20 * KC * xiWeight α.im *
        (1 + |s.im|) ^ 2 * (1 + |t.im|) ^ 2 * Real.exp Real.pi :=
        mul_le_mul_of_nonneg_left he (by positivity [xiWeight_pos α.im])
    _ = _ := by ring

theorem weighted_sum_bound_W {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 16) :
    ∃ K : ℝ, 0 < K ∧ ∀ (q : ℕ) [NeZero q],
      ∀ a b s t α β : ℂ,
        0 < a.re → 0 < b.re →
        s.re = 1 / 2 + η → t.re = 1 / 2 + η →
        0 ≤ α.re → α.re ≤ 1 / 2 → 0 ≤ β.re → β.re ≤ 1 / 2 → α.im + β.im = 0 →
        1 + η ≤ a.re + b.re → a.re + b.re ≤ 2 - η → |a.im - s.im| ≤ 1 → |b.im - t.im| ≤ 1 →
        ‖doubleMellin (s - α) (t - β) * (h q 0 a b + h q 1 a b) / (h q 0 a b - h q 1 a b)‖ ≤
          K * xiWeight α.im * (1 + |s.im|) * (1 + |t.im|) := by
  obtain ⟨KG, hKG, hG⟩ := gamma_strip_upper hη (show η ≤ 1 / 2 + η by linarith) (by linarith)
  obtain ⟨KC, hKC, hCos⟩ := GouCosineBounds.cos_inverse_bound η hη
  refine ⟨KG ^ 2 * Real.exp 20 * KC * Real.exp (2 * Real.pi), by positivity, ?_⟩
  intro q _ a b s t α β ha hb hs ht hα0 hα1 hβ0 hβ1 him hlo hhi hai hbi
  have hsa : η ≤ (s - α).re ∧ (s - α).re ≤ 1 / 2 + η := by
    simp only [Complex.sub_re, hs]; constructor <;> linarith
  have htb : η ≤ (t - β).re ∧ (t - β).re ≤ 1 / 2 + η := by
    simp only [Complex.sub_re, ht]; constructor <;> linarith
  have hβim : β.im = -α.im := by linarith
  have hsum_re : 0 ≤ ((s - α) + (t - β)).re := by simp only [Complex.add_re]; linarith [hsa.1, htb.1]
  have hsum_im : ((s - α) + (t - β)).im = (s + t).im := by
    simp only [Complex.add_im, Complex.sub_im]; linarith
  rw [mul_div_assoc, parity_quotient ha hb,
    doubleMellin_eq_mixing (by linarith [hsa.1]) (by linarith [htb.1]), div_eq_mul_inv]
  simp only [norm_mul]
  have hGs := hG (s - α) hsa.1 hsa.2
  have hGt := hG (t - β) htb.1 htb.2
  rw [Complex.sub_im] at hGs hGt
  rw [hβim, sub_neg_eq_add] at hGt
  have hJ := mixing_bound hsum_re
  rw [hsum_im] at hJ
  have hC := hCos (a + b) (by rwa [Complex.add_re]) (by rwa [Complex.add_re])
  have hD : ‖Complex.cos ((Real.pi : ℂ) * (a - b) / 2)‖ ≤
      Real.exp (Real.pi / 2 * |(a - b).im|) := by
    have hh := GouCosineBounds.cos_norm_upper ((Real.pi : ℂ) * (a - b) / 2)
    have he : |((Real.pi : ℂ) * (a - b) / 2).im| = Real.pi / 2 * |(a - b).im| := by
      simp [Complex.mul_im, abs_div, abs_mul, abs_of_pos Real.pi_pos]
      ring
    rwa [he] at hh
  have hdiff : |(a - b).im| ≤ |s.im| + |t.im| + 2 := by
    rw [Complex.sub_im]
    have h1 := abs_add_le s.im (a.im - s.im)
    have h2 := abs_add_le t.im (b.im - t.im)
    have he1 : s.im + (a.im - s.im) = a.im := by ring
    have he2 : t.im + (b.im - t.im) = b.im := by ring
    rw [he1] at h1
    rw [he2] at h2
    linarith [abs_sub a.im b.im]
  have htri1 : |s.im| - |α.im| ≤ |s.im - α.im| := by
    have hh := abs_add_le (s.im - α.im) α.im
    have he : s.im - α.im + α.im = s.im := by ring
    rw [he] at hh; linarith
  have htri2 : |t.im| - |α.im| ≤ |t.im + α.im| := by
    have hh := abs_add_le (t.im + α.im) (-α.im)
    have he : t.im + α.im + -α.im = t.im := by ring
    rw [he, abs_neg] at hh; linarith
  have hp1 : 1 + |s.im - α.im| ≤ (1 + |α.im|) * (1 + |s.im|) := by
    nlinarith [abs_sub s.im α.im, abs_nonneg s.im, abs_nonneg α.im]
  have hp2 : 1 + |t.im + α.im| ≤ (1 + |α.im|) * (1 + |t.im|) := by
    nlinarith [abs_add_le t.im α.im, abs_nonneg t.im, abs_nonneg α.im]
  have hexp : Real.exp (-(Real.pi / 2) * |s.im - α.im|) *
      Real.exp (-(Real.pi / 2) * |t.im + α.im|) *
      Real.exp (Real.pi / 6 * |(s + t).im|) *
      Real.exp (Real.pi / 2 * |(a - b).im|) *
      Real.exp (-(Real.pi / 2) * |(a + b).im|) ≤
      Real.exp (Real.pi * |α.im|) * Real.exp (2 * Real.pi) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hh := sum_im_close hai hbi
    nlinarith [Real.pi_pos, abs_nonneg (a + b).im]
  calc
    _ ≤ (KG * (1 + |s.im - α.im|) * Real.exp (-(Real.pi / 2) * |s.im - α.im|)) *
        (KG * (1 + |t.im + α.im|) * Real.exp (-(Real.pi / 2) * |t.im + α.im|)) *
        (Real.exp 20 * Real.exp (Real.pi / 6 * |(s + t).im|)) *
        (Real.exp (Real.pi / 2 * |(a - b).im|) * (KC * Real.exp (-(Real.pi / 2) * |(a + b).im|))) := by
        gcongr
    _ = KG ^ 2 * Real.exp 20 * KC * (1 + |s.im - α.im|) * (1 + |t.im + α.im|) *
        (Real.exp (-(Real.pi / 2) * |s.im - α.im|) *
          Real.exp (-(Real.pi / 2) * |t.im + α.im|) *
          Real.exp (Real.pi / 6 * |(s + t).im|) *
          Real.exp (Real.pi / 2 * |(a - b).im|) *
          Real.exp (-(Real.pi / 2) * |(a + b).im|)) := by ring
    _ ≤ KG ^ 2 * Real.exp 20 * KC * ((1 + |α.im|) * (1 + |s.im|)) * ((1 + |α.im|) * (1 + |t.im|)) *
        (Real.exp (Real.pi * |α.im|) * Real.exp (2 * Real.pi)) := by gcongr
    _ = _ := by unfold xiWeight; ring

def weightedErrorW (q : ℕ) [NeZero q] (a b s t W : ℂ) : ℂ :=
  2 * (W / (h q 0 a b - h q 1 a b)) * GouParityError.error q (1 - b) (1 - a) s t -
    (W * (h q 0 a b + h q 1 a b) / (h q 0 a b - h q 1 a b)) * GouParityError.error q a b s t

def directWeightedW (q : ℕ) [NeZero q] (a b s t W : ℂ) : ℂ :=
  W * ((Me q 0 : ℂ) - (Me q 1 : ℂ)) * directPiece q a b s t

def residualW (q : ℕ) [NeZero q] (a b s t W : ℂ) : ℂ :=
  weightedErrorW q a b s t W + directWeightedW q a b s t W

def mixedResidualW (q : ℕ) [NeZero q] (s t W : ℂ) : ℂ :=
  deriv (fun v : ℂ => deriv (fun u : ℂ => residualW q (s + u) (t + v) s t W) 0) 0

theorem weighted_error_eq_W (q : ℕ) [NeZero q] (hq : 1 < q) (a b s t W : ℂ)
    (ha : 0 < a.re) (ha1 : a.re < 1) (hb : 0 < b.re) (hb1 : b.re < 1)
    (hlo : 1 < a.re + b.re) (hhi : a.re + b.re < 2) :
    weightedErrorW q a b s t W = W * (parityRatio q a b s t - parityMain q a b s t) := by
  have hg : ∀ χ ∈ GouParityRecovery.prim q, χ.gammaFactor a ≠ 0 ∧ χ.gammaFactor b ≠ 0 := by
    intro χ _
    have hga (z : ℂ) (hz : 0 < z.re) : χ.gammaFactor z ≠ 0 := by
      rw [GouParityRecovery.gamma_parity χ z]
      unfold GouParityRecovery.gamma
      apply Complex.Gammaℝ_ne_zero_of_re_pos
      rw [Complex.add_re, Complex.natCast_re]
      have he : (0 : ℝ) ≤ (if χ.Even then (0 : ℕ) else 1) := Nat.cast_nonneg _
      linarith
    exact ⟨hga a ha, hga b hb⟩
  rw [parity_recovery (by omega) a b s t hg (parity_denominator_ne ha hb hlo hhi),
    ← recovered_main q a b s t ha ha1 hb hb1 hlo hhi]
  unfold weightedErrorW GouParityError.error
  ring

theorem residual_eq_W (q : ℕ) [NeZero q] (hq : 1 < q) (a b s t W : ℂ)
    (ha : 0 < a.re) (ha1 : a.re < 1) (hb : 0 < b.re) (hb1 : b.re < 1)
    (hlo : 1 < a.re + b.re) (hhi : a.re + b.re < 2) :
    residualW q a b s t W = W * (parityRatio q a b s t -
      signedH q a b * Z q (2 - a - b) * B q (1 - b) (1 - a) s t) := by
  rw [residualW, weighted_error_eq_W q hq a b s t W ha ha1 hb hb1 hlo hhi]
  unfold directWeightedW directPiece parityMain
  ring

theorem weighted_curve_diff_W (hGRH : GouRatioBounds.GRH) (q : ℕ) [NeZero q] (hq : 1 < q)
    {U : Set ℂ} (hU : IsOpen U) {a b : ℂ → ℂ} (ha : DifferentiableOn ℂ a U) (hb : DifferentiableOn ℂ b U)
    (haR : ∀ z ∈ U, 1 / 4 < (a z).re ∧ (a z).re < 3 / 4)
    (hbR : ∀ z ∈ U, 1 / 4 < (b z).re ∧ (b z).re < 3 / 4)
    (hab : ∀ z ∈ U, 1 < (a z).re + (b z).re) (s t W : ℂ) (hs : 1 / 2 < s.re) (ht : 1 / 2 < t.re) :
    DifferentiableOn ℂ (fun z => weightedErrorW q (a z) (b z) s t W) U := by
  have habn : ∀ z ∈ U, a z + b z ≠ 1 := by
    intro z hz he
    have hh := congrArg Complex.re he
    simp only [Complex.add_re, Complex.one_re] at hh
    linarith [hab z hz]
  have he := error_curve_diff hGRH q hq hU ha hb haR hbR habn s t hs ht
  have her : DifferentiableOn ℂ (fun z => GouParityError.error q (1 - b z) (1 - a z) s t) U := by
    apply error_curve_diff hGRH q hq hU ((differentiableOn_const 1).sub hb)
      ((differentiableOn_const 1).sub ha)
    · intro z hz; simp only [Pi.sub_apply, Complex.sub_re, Complex.one_re]
      constructor <;> linarith [(hbR z hz).1, (hbR z hz).2]
    · intro z hz; simp only [Pi.sub_apply, Complex.sub_re, Complex.one_re]
      constructor <;> linarith [(haR z hz).1, (haR z hz).2]
    · intro z hz hh; simp only [Pi.sub_apply] at hh; apply habn z hz; linear_combination -hh
    · exact hs
    · exact ht
  have hcos : ∀ z ∈ U, Complex.cos ((Real.pi : ℂ) * (a z + b z) / 2) ≠ 0 := by
    intro z hz heq
    have hd := parity_denominator_ne (q := q) (a := a z) (b := b z)
      (by linarith [(haR z hz).1]) (by linarith [(hbR z hz).1]) (hab z hz)
      (by linarith [(haR z hz).2, (hbR z hz).2])
    rw [parity_denominator _ _ (by linarith [(haR z hz).1]) (by linarith [(hbR z hz).1]),
      heq, mul_zero] at hd
    exact hd rfl
  have hc : DifferentiableOn ℂ (fun z => Complex.cos ((Real.pi : ℂ) * (a z + b z) / 2)) U :=
    Complex.differentiable_cos.comp_differentiableOn (((ha.add hb).const_mul _).div_const 2)
  have hci := hc.inv hcos
  have hpow : DifferentiableOn ℂ (fun z => (q : ℂ) ^ (-(a z + b z - 1))) U :=
    (((ha.add hb).sub_const 1).neg).const_cpow (Or.inl (by exact_mod_cast NeZero.ne q))
  have hga := Complex.differentiable_Gammaℂ_inv.comp_differentiableOn ha
  have hgb := Complex.differentiable_Gammaℂ_inv.comp_differentiableOn hb
  have hInv : DifferentiableOn ℂ (fun z => W / (h q 0 (a z) (b z) - h q 1 (a z) (b z))) U := by
    have hh := (((hpow.mul hga).mul hgb).mul hci).const_mul W
    apply hh.congr
    intro z hz
    dsimp only [Pi.mul_apply, Function.comp_apply, Pi.inv_apply]
    rw [parity_denominator _ _ (by linarith [(haR z hz).1]) (by linarith [(hbR z hz).1]),
      Complex.cpow_neg]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  have hSum : DifferentiableOn ℂ (fun z => W * (h q 0 (a z) (b z) + h q 1 (a z) (b z)) /
      (h q 0 (a z) (b z) - h q 1 (a z) (b z))) U := by
    have hnum := Complex.differentiable_cos.comp_differentiableOn
      (((ha.sub hb).const_mul (Real.pi : ℂ)).div_const 2)
    have hh := (hnum.mul hci).const_mul W
    apply hh.congr
    intro z hz
    rw [mul_div_assoc, parity_quotient (by linarith [(haR z hz).1]) (by linarith [(hbR z hz).1])]
    rfl
  exact ((hInv.const_mul 2).mul her).sub (hSum.mul he)

theorem direct_curve_diff_W (hGRH : GouRatioBounds.GRH) (q : ℕ) [NeZero q]
    {U : Set ℂ} (hU : IsOpen U) {a b : ℂ → ℂ} (ha : DifferentiableOn ℂ a U) (hb : DifferentiableOn ℂ b U)
    (haR : ∀ z ∈ U, 1 / 4 < (a z).re ∧ (a z).re < 3 / 4)
    (hbR : ∀ z ∈ U, 1 / 4 < (b z).re ∧ (b z).re < 3 / 4)
    (hab : ∀ z ∈ U, 1 < (a z).re + (b z).re) (s t W : ℂ) (hs : 1 / 2 < s.re) (ht : 1 / 2 < t.re) :
    DifferentiableOn ℂ (fun z => directWeightedW q (a z) (b z) s t W) U := by
  have hZ : DifferentiableOn ℂ (fun z => Z q (a z + b z)) U := by
    intro z hz
    have hn : a z + b z ≠ 1 := by
      intro he; have hh := congrArg Complex.re he
      simp only [Complex.add_re, Complex.one_re] at hh; linarith [hab z hz]
    exact ((differentiableAt_riemannZeta hn).mul
      (GouReciprocalKernel.finiteEuler_diff q _)).comp_differentiableWithinAt z
      ((ha z hz).add (hb z hz))
  have hB := B_curve_diff hGRH q hU ha hb (c := s) (d := t)
    (by intro z hz; rw [Complex.add_re]; linarith [(haR z hz).1])
    (by intro z hz; rw [Complex.add_re]; linarith [(hbR z hz).1])
    (by rw [Complex.add_re]; linarith)
  exact (hZ.mul hB).const_mul _

theorem residual_curve_diff_W (hGRH : GouRatioBounds.GRH) (q : ℕ) [NeZero q] (hq : 1 < q)
    {U : Set ℂ} (hU : IsOpen U) {a b : ℂ → ℂ} (ha : DifferentiableOn ℂ a U) (hb : DifferentiableOn ℂ b U)
    (haR : ∀ z ∈ U, 1 / 4 < (a z).re ∧ (a z).re < 3 / 4)
    (hbR : ∀ z ∈ U, 1 / 4 < (b z).re ∧ (b z).re < 3 / 4)
    (hab : ∀ z ∈ U, 1 < (a z).re + (b z).re) (s t W : ℂ) (hs : 1 / 2 < s.re) (ht : 1 / 2 < t.re) :
    DifferentiableOn ℂ (fun z => residualW q (a z) (b z) s t W) U :=
  (weighted_curve_diff_W hGRH q hq hU ha hb haR hbR hab s t W hs ht).add
    (direct_curve_diff_W hGRH q hU ha hb haR hbR hab s t W hs ht)

theorem mixed_identity_W (hGRH : GouRatioBounds.GRH) (q : ℕ) [NeZero q] (hq : 1 < q)
    {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 16) (s t W : ℂ) (hs : s.re = 1 / 2 + η) (ht : t.re = 1 / 2 + η) :
    mixedResidualW q s t W = W * (logRatioSum q s t - signedH q s t * kernel q s t) := by
  have hh := ((parity_mixed_hasDerivAt q hq s t).sub
    (reflected_mixed_hasDerivAt q hη hη1 s t hs ht)).const_mul W
  have heq : (fun v : ℂ => deriv (fun u : ℂ => residualW q (s + u) (t + v) s t W) 0) =ᶠ[𝓝 0]
      (fun v : ℂ => W * (deriv (fun u : ℂ => parityRatio q (s + u) (t + v) s t) 0 -
        deriv (fun u : ℂ => GouResidualIdentification.reflectedPiece q (s + u) (t + v) s t) 0)) := by
    filter_upwards [ball_mem_nhds (0 : ℂ) (show 0 < η / 4 by positivity)] with v hv
    have hvn : ‖v‖ ≤ η / 4 := (by simpa only [mem_ball, dist_zero_right] using hv : ‖v‖ < η / 4).le
    have heqU : (fun u : ℂ => residualW q (s + u) (t + v) s t W) =ᶠ[𝓝 0]
        (fun u : ℂ => W * (parityRatio q (s + u) (t + v) s t -
          GouResidualIdentification.reflectedPiece q (s + u) (t + v) s t)) := by
      filter_upwards [ball_mem_nhds (0 : ℂ) (show 0 < η / 4 by positivity)] with u hu
      have hun : ‖u‖ ≤ η / 4 := (by simpa only [mem_ball, dist_zero_right] using hu : ‖u‖ < η / 4).le
      have hsu := GouDiskBounds.shift_geometry hη hη1 hs hun
      have htv := GouDiskBounds.shift_geometry hη hη1 ht hvn
      exact residual_eq_W q hq (s + u) (t + v) s t W
        (by linarith [hsu.1.1]) (by linarith [hsu.1.2])
        (by linarith [htv.1.1]) (by linarith [htv.1.2])
        (by linarith [hsu.2.1.1, htv.2.1.1]) (by linarith [hsu.2.1.2, htv.2.1.2])
    rw [heqU.deriv_eq]
    have hp : DifferentiableAt ℂ (fun u : ℂ => parityRatio q (s + u) (t + v) s t) 0 :=
      (parity_curve_diff q hq (U := univ) ((differentiableOn_const s).add differentiableOn_id)
        (differentiableOn_const (t + v)) s t).differentiableAt (by simp)
    have hr : DifferentiableAt ℂ
        (fun u : ℂ => GouResidualIdentification.reflectedPiece q (s + u) (t + v) s t) 0 := by
      have hd : DifferentiableOn ℂ
          (fun u : ℂ => GouResidualIdentification.reflectedPiece q (s + u) (t + v) s t)
          (ball 0 (η / 4)) := by
        apply GouResidualIdentification.reflected_curve_diff hGRH q hη hη1 isOpen_ball
          ((differentiableOn_const s).add differentiableOn_id) (differentiableOn_const (t + v))
        · intro u hu
          exact (GouDiskBounds.shift_geometry hη hη1 hs
            (by simpa only [mem_ball, dist_zero_right] using hu : ‖u‖ < η / 4).le).2.1
        · intro u hu
          exact (GouDiskBounds.shift_geometry hη hη1 ht hvn).2.1
        · exact hs
        · exact ht
      exact hd.differentiableAt (ball_mem_nhds _ (by positivity))
    exact ((hp.hasDerivAt.sub hr.hasDerivAt).const_mul _).deriv
  exact (hh.congr_of_eventuallyEq heq).deriv

theorem mixed_from_disk_bound_W (hGRH : GouRatioBounds.GRH) (q : ℕ) [NeZero q] (hq : 1 < q)
    {η C : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 16) (hC : 0 ≤ C) (s t W : ℂ)
    (hs : s.re = 1 / 2 + η) (ht : t.re = 1 / 2 + η)
    (hb : ∀ u v : ℂ, ‖u‖ ≤ η / 4 → ‖v‖ ≤ η / 4 → ‖residualW q (s + u) (t + v) s t W‖ ≤ C) :
    ‖mixedResidualW q s t W‖ ≤ 4 * C / (η / 4) ^ 2 := by
  apply GouMixedCauchy.mixed_bound (by positivity) hC
  · intro v hv
    have hvn : ‖v‖ ≤ η / 4 := (by simpa only [mem_ball, dist_zero_right] using hv : ‖v‖ < η / 4).le
    apply residual_curve_diff_W hGRH q hq isOpen_ball
      ((differentiableOn_const s).add differentiableOn_id) (differentiableOn_const (t + v))
    · intro u hu
      exact (GouDiskBounds.shift_geometry hη hη1 hs
        (by simpa only [mem_ball, dist_zero_right] using hu : ‖u‖ < η / 4).le).1
    · intro u _
      exact (GouDiskBounds.shift_geometry hη hη1 ht hvn).1
    · intro u hu
      have hun : ‖u‖ ≤ η / 4 := (by simpa only [mem_ball, dist_zero_right] using hu : ‖u‖ < η / 4).le
      have hsu := GouDiskBounds.shift_geometry hη hη1 hs hun
      have htv := GouDiskBounds.shift_geometry hη hη1 ht hvn
      change 1 < (s + u).re + (t + v).re
      linarith [hsu.2.1.1, htv.2.1.1]
    · rw [hs]; linarith
    · rw [ht]; linarith
  · intro u hu
    have hun : ‖u‖ ≤ η / 4 := (by simpa only [mem_ball, dist_zero_right] using hu : ‖u‖ < η / 4).le
    apply residual_curve_diff_W hGRH q hq isOpen_ball
      (differentiableOn_const (s + u)) ((differentiableOn_const t).add differentiableOn_id)
    · intro v _
      exact (GouDiskBounds.shift_geometry hη hη1 hs hun).1
    · intro v hv
      exact (GouDiskBounds.shift_geometry hη hη1 ht
        (by simpa only [mem_ball, dist_zero_right] using hv : ‖v‖ < η / 4).le).1
    · intro v hv
      have hvn : ‖v‖ ≤ η / 4 := (by simpa only [mem_ball, dist_zero_right] using hv : ‖v‖ < η / 4).le
      have hsu := GouDiskBounds.shift_geometry hη hη1 hs hun
      have htv := GouDiskBounds.shift_geometry hη hη1 ht hvn
      change 1 < (s + u).re + (t + v).re
      linarith [hsu.2.1.1, htv.2.1.1]
    · rw [hs]; linarith
    · rw [ht]; linarith
  · intro u hu v hv
    exact hb u v (by simpa only [mem_ball, dist_zero_right] using hu : ‖u‖ < η / 4).le
      (by simpa only [mem_ball, dist_zero_right] using hv : ‖v‖ < η / 4).le

theorem direct_disk_bound_W (hGRH : GouRatioBounds.GRH) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 16) :
    ∃ K : ℝ, 0 < K ∧ ∀ (q : ℕ) [NeZero q], ∀ s t α β : ℂ,
      s.re = 1 / 2 + η → t.re = 1 / 2 + η →
      0 ≤ α.re → α.re ≤ 1 / 2 → 0 ≤ β.re → β.re ≤ 1 / 2 → α.im + β.im = 0 →
      ∀ u v : ℂ, ‖u‖ ≤ η / 4 → ‖v‖ ≤ η / 4 →
        ‖directWeightedW q (s + u) (t + v) s t (doubleMellin (s - α) (t - β))‖ ≤
          K * xiWeight α.im * (1 + |s.im|) ^ 3 * (1 + |t.im|) ^ 3 := by
  obtain ⟨KD, hKD, hDir⟩ := direct_bound hGRH hη
  obtain ⟨KM, hKM, hMel⟩ := doubleMellin_shifted_decay hη hη1
  refine ⟨8 * KM * KD, by positivity, ?_⟩
  intro q _ s t α β hs ht hα0 hα1 hβ0 hβ1 him u v hu hv
  have hsu := GouDiskBounds.shift_geometry hη hη1 hs hu
  have htv := GouDiskBounds.shift_geometry hη hη1 ht hv
  have hdir := hDir q (s + u) (t + v) s t
    (by rw [Complex.add_re]; linarith [hsu.2.1.1, htv.2.1.1])
    (by rw [Complex.add_re, hs, ht]; linarith)
    (by rw [Complex.add_re, ht]; linarith [hsu.2.1.1])
    (by rw [Complex.add_re, hs]; linarith [htv.2.1.1])
  have h1 : 1 + |((s + u) + t).im| ≤ 2 * (1 + |s.im|) * (1 + |t.im|) := by
    have hi : |u.im| ≤ 1 := (Complex.abs_im_le_norm u).trans (by linarith)
    simp only [Complex.add_im]
    nlinarith [abs_add_le s.im u.im, abs_add_le (s.im + u.im) t.im,
      abs_nonneg s.im, abs_nonneg t.im, mul_nonneg (abs_nonneg s.im) (abs_nonneg t.im)]
  have h2 : 1 + |((t + v) + s).im| ≤ 2 * (1 + |s.im|) * (1 + |t.im|) := by
    have hi : |v.im| ≤ 1 := (Complex.abs_im_le_norm v).trans (by linarith)
    simp only [Complex.add_im]
    nlinarith [abs_add_le t.im v.im, abs_add_le (t.im + v.im) s.im,
      abs_nonneg s.im, abs_nonneg t.im, mul_nonneg (abs_nonneg s.im) (abs_nonneg t.im)]
  have hm := hMel s t α β hs ht hα0 hα1 hβ0 hβ1 him
  have hexp1 : Real.exp (-(Real.pi / 3) * (|s.im| + |t.im|)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, abs_nonneg s.im, abs_nonneg t.im])
  have hxi := xiWeight_pos α.im
  have hm' : ‖doubleMellin (s - α) (t - β)‖ ≤ KM * xiWeight α.im * (1 + |s.im|) * (1 + |t.im|) :=
    hm.trans (mul_le_of_le_one_right (by positivity) hexp1)
  rw [directWeightedW, norm_mul, norm_mul]
  calc
    _ ≤ (KM * xiWeight α.im * (1 + |s.im|) * (1 + |t.im|)) * 2 *
        (KD * (2 * (1 + |s.im|) * (1 + |t.im|)) * (2 * (1 + |s.im|) * (1 + |t.im|))) := by
      apply mul_le_mul (mul_le_mul hm' (GouDelta.parity_bound q) (norm_nonneg _) (by positivity))
        (hdir.trans (by gcongr)) (norm_nonneg _) (by positivity)
    _ = _ := by ring

theorem residualW_disk_bound (hGRH : GouRatioBounds.GRH) {ω η₀ Bexp : ℝ} (hω : ω ≤ 1 / 2)
    (hB : 0 ≤ Bexp)
    (hin : ∀ η : ℝ, 0 < η → η < η₀ → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ (q : ℕ) [NeZero q], 1 < q → ∀ a b s t : ℂ, GouRatiosInput.box q η a b s t → ∃ V : ℂ,
        GouRatiosInput.mainValue q a b s t V ∧ ‖GouParityRecovery.ratio q a b s t - V‖ ≤
          C * (q : ℝ) ^ (1 - ω + ε) * (1 + max (max |a.im| |b.im|) (max |s.im| |t.im|)) ^ Bexp)
    {η ε : ℝ} (hη : 0 < η) (hηorig : η < η₀) (hη16 : η ≤ 1 / 16) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q], 3 ≤ q → ∀ s t α β : ℂ,
      s.re = 1 / 2 + η → t.re = 1 / 2 + η →
      0 ≤ α.re → α.re ≤ 1 / 2 → 0 ≤ β.re → β.re ≤ 1 / 2 → α.im + β.im = 0 →
      |s.im| ≤ 5 * Real.log (2 * (q : ℝ)) → |t.im| ≤ 5 * Real.log (2 * (q : ℝ)) →
      ∀ u v : ℂ, ‖u‖ ≤ η / 4 → ‖v‖ ≤ η / 4 →
        ‖residualW q (s + u) (t + v) s t (doubleMellin (s - α) (t - β))‖ ≤
          C * xiWeight α.im * (q : ℝ) ^ (1 - ω + 105 * η + ε) * (1 + |s.im|) ^ 3 * (1 + |t.im|) ^ 3 := by
  obtain ⟨C1, hC1, hPair⟩ :=
    GouContinuedPair.continued_pair hGRH hω hB hin hη hηorig (by linarith) hε
  obtain ⟨K1, hK1, hInv⟩ := weighted_inverse_bound_W hη hη16
  obtain ⟨K2, hK2, hSum⟩ := weighted_sum_bound_W hη hη16
  obtain ⟨Cd, hCd, hDirect⟩ := direct_disk_bound_W hGRH hη hη16
  let Cw : ℝ := (2 * K1 + K2) * C1
  refine ⟨Cw + Cd, by positivity, ?_⟩
  intro q _ hq s t α β hs ht hα0 hα1 hβ0 hβ1 him hS hT u v hu hv
  let W : ℂ := doubleMellin (s - α) (t - β)
  let E : ℝ := (q : ℝ) ^ (1 - ω + 105 * η + ε)
  have hE1 : 1 ≤ E := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ q by omega)) (by nlinarith)
  have hExp : (q : ℝ) ^ (1 - ω + 10 * η * (10 + ω) + ε) ≤ E :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ q by omega)) (by nlinarith)
  have hxi : 0 < xiWeight α.im := xiWeight_pos α.im
  have hsu := GouDiskBounds.shift_geometry hη hη16 hs hu
  have htv := GouDiskBounds.shift_geometry hη hη16 ht hv
  have hA := GouDiskBounds.shifted_height hq hη16 hS hu
  have hB' := GouDiskBounds.shifted_height hq hη16 hT hv
  have hlog : 0 ≤ Real.log (2 * (q : ℝ)) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2 * q by omega))
  have hS' : |s.im| ≤ 10 * Real.log (2 * (q : ℝ)) := by linarith
  have hT' : |t.im| ≤ 10 * Real.log (2 * (q : ℝ)) := by linarith
  have hsum : 5 * η / 4 ≤ |(s + u).re + (t + v).re - 1| := by
    apply le_trans _ (le_abs_self _)
    linarith [hsu.2.1.1, htv.2.1.1]
  have hδ : 0 < 5 * η / 4 := by positivity
  have hδ1 : 5 * η / 4 ≤ 1 / 8 := by linarith
  have he := hPair q hq (5 * η / 4) hδ hδ1 (s + u) (t + v) s t
    hsu.2.2.1 htv.2.2.1 hsum hs ht hA hB' hS' hT'
  have har : |(1 - (t + v)).re - 1 / 2| ≤ 5 * η / 4 := by
    simp only [Complex.sub_re, Complex.one_re]
    rw [show 1 - (t + v).re - 1 / 2 = -((t + v).re - 1 / 2) by ring, abs_neg]
    exact htv.2.2.1
  have hbr : |(1 - (s + u)).re - 1 / 2| ≤ 5 * η / 4 := by
    simp only [Complex.sub_re, Complex.one_re]
    rw [show 1 - (s + u).re - 1 / 2 = -((s + u).re - 1 / 2) by ring, abs_neg]
    exact hsu.2.2.1
  have hsumr : 5 * η / 4 ≤ |(1 - (t + v)).re + (1 - (s + u)).re - 1| := by
    simp only [Complex.sub_re, Complex.one_re]
    rw [show (1 - (t + v).re) + (1 - (s + u).re) - 1 = -((s + u).re + (t + v).re - 1) by ring,
      abs_neg]
    exact hsum
  have harI : |(1 - (t + v)).im| ≤ 10 * Real.log (2 * (q : ℝ)) := by
    simpa only [Complex.sub_im, Complex.one_im, zero_sub, abs_neg] using hB'
  have hbrI : |(1 - (s + u)).im| ≤ 10 * Real.log (2 * (q : ℝ)) := by
    simpa only [Complex.sub_im, Complex.one_im, zero_sub, abs_neg] using hA
  have her := hPair q hq (5 * η / 4) hδ hδ1 (1 - (t + v)) (1 - (s + u)) s t
    har hbr hsumr hs ht harI hbrI hS' hT'
  have hexp_eq : 1 - ω + 8 * (5 * η / 4) * (10 + ω) + ε = 1 - ω + 10 * η * (10 + ω) + ε := by
    ring
  rw [hexp_eq] at he her
  have heE : ‖GouParityError.error q (s + u) (t + v) s t‖ ≤ C1 * E :=
    he.trans (mul_le_mul_of_nonneg_left hExp hC1.le)
  have herE : ‖GouParityError.error q (1 - (t + v)) (1 - (s + u)) s t‖ ≤ C1 * E :=
    her.trans (mul_le_mul_of_nonneg_left hExp hC1.le)
  have hinv := hInv q (s + u) (t + v) s t α β
    (by linarith [hsu.1.1]) (by linarith [hsu.1.2])
    (by linarith [htv.1.1]) (by linarith [htv.1.2])
    hs ht hα0 hα1 hβ0 hβ1 him
    (by linarith [hsu.2.1.1, htv.2.1.1]) (by linarith [hsu.2.1.2, htv.2.1.2])
    hsu.2.2.2 htv.2.2.2
  have hsumW := hSum q (s + u) (t + v) s t α β
    (by linarith [hsu.1.1]) (by linarith [htv.1.1])
    hs ht hα0 hα1 hβ0 hβ1 him
    (by linarith [hsu.2.1.1, htv.2.1.1]) (by linarith [hsu.2.1.2, htv.2.1.2])
    hsu.2.2.2 htv.2.2.2
  have hpS2 : 1 + |s.im| ≤ (1 + |s.im|) ^ 2 := by nlinarith only [abs_nonneg s.im]
  have hpT2 : 1 + |t.im| ≤ (1 + |t.im|) ^ 2 := by nlinarith only [abs_nonneg t.im]
  have hpS3 : (1 + |s.im|) ^ 2 ≤ (1 + |s.im|) ^ 3 :=
    pow_le_pow_right₀ (by linarith only [abs_nonneg s.im]) (by omega)
  have hpT3 : (1 + |t.im|) ^ 2 ≤ (1 + |t.im|) ^ 3 :=
    pow_le_pow_right₀ (by linarith only [abs_nonneg t.im]) (by omega)
  have hw : ‖weightedErrorW q (s + u) (t + v) s t W‖ ≤
      Cw * xiWeight α.im * E * (1 + |s.im|) ^ 3 * (1 + |t.im|) ^ 3 := by
    unfold weightedErrorW
    apply (norm_sub_le _ _).trans
    simp only [norm_mul, show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num]
    calc
      _ ≤ 2 * (K1 * xiWeight α.im * (1 + |s.im|) ^ 2 * (1 + |t.im|) ^ 2) * (C1 * E) +
          (K2 * xiWeight α.im * (1 + |s.im|) * (1 + |t.im|)) * (C1 * E) := by gcongr
      _ ≤ 2 * (K1 * xiWeight α.im * (1 + |s.im|) ^ 3 * (1 + |t.im|) ^ 3) * (C1 * E) +
          (K2 * xiWeight α.im * (1 + |s.im|) ^ 3 * (1 + |t.im|) ^ 3) * (C1 * E) := by
        gcongr
        · exact hpS2.trans hpS3
        · exact hpT2.trans hpT3
      _ = _ := by dsimp [Cw]; ring
  have hd : ‖directWeightedW q (s + u) (t + v) s t W‖ ≤
      Cd * xiWeight α.im * E * (1 + |s.im|) ^ 3 * (1 + |t.im|) ^ 3 := by
    have hh := hDirect q s t α β hs ht hα0 hα1 hβ0 hβ1 him u v hu hv
    have hmul : Cd * xiWeight α.im ≤ Cd * xiWeight α.im * E :=
      le_mul_of_one_le_right (by positivity) hE1
    exact hh.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmul (by positivity))
      (by positivity))
  exact (norm_add_le _ _).trans ((add_le_add hw hd).trans_eq (by ring))

theorem weighted_log_error_from_RC_W (hGRH : GouRatioBounds.GRH) {ω : ℝ} (hω : ω ≤ 1 / 2)
    (hRC : GouRatiosInput.RC ω) :
    ∃ η₁ : ℝ, 0 < η₁ ∧ ∀ η : ℝ, 0 < η → η < η₁ → ∀ ε : ℝ, 0 < ε →
      ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q], 3 ≤ q → ∀ s t α β : ℂ,
        s.re = 1 / 2 + η → t.re = 1 / 2 + η →
        0 ≤ α.re → α.re ≤ 1 / 2 → 0 ≤ β.re → β.re ≤ 1 / 2 → α.im + β.im = 0 →
        |s.im| ≤ 5 * Real.log (2 * (q : ℝ)) → |t.im| ≤ 5 * Real.log (2 * (q : ℝ)) →
        ‖doubleMellin (s - α) (t - β) * (logRatioSum q s t - signedH q s t * kernel q s t)‖ ≤
          C * xiWeight α.im * (q : ℝ) ^ (1 - ω + 105 * η + ε) * (1 + |s.im|) ^ 3 * (1 + |t.im|) ^ 3 := by
  obtain ⟨η₀, hη₀, Bexp, hB, hin⟩ := hRC
  refine ⟨min η₀ (1 / 16), lt_min hη₀ (by norm_num), ?_⟩
  intro η hη hη1 ε hε
  have hηorig : η < η₀ := lt_of_lt_of_le hη1 (min_le_left _ _)
  have hη16 : η ≤ 1 / 16 := (lt_of_lt_of_le hη1 (min_le_right _ _)).le
  obtain ⟨C, hC, hDisk⟩ := residualW_disk_bound hGRH hω hB hin hη hηorig hη16 hε
  refine ⟨64 * C / η ^ 2, by positivity, ?_⟩
  intro q _ hq s t α β hs ht hα0 hα1 hβ0 hβ1 him hS hT
  have hxi := xiWeight_pos α.im
  rw [← mixed_identity_W hGRH q (by omega) hη hη16 s t (doubleMellin (s - α) (t - β)) hs ht]
  have hh := mixed_from_disk_bound_W hGRH q (by omega) hη hη16
    (by positivity : 0 ≤ C * xiWeight α.im * (q : ℝ) ^ (1 - ω + 105 * η + ε) *
      (1 + |s.im|) ^ 3 * (1 + |t.im|) ^ 3)
    s t (doubleMellin (s - α) (t - β)) hs ht (hDisk q hq s t α β hs ht hα0 hα1 hβ0 hβ1 him hS hT)
  refine hh.trans_eq ?_
  field_simp [hη.ne']
  ring

theorem weighted_delta_bound_W {η ε : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 16) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q], ∀ s t α β : ℂ,
      s.re = 1 / 2 + η → t.re = 1 / 2 + η →
      0 ≤ α.re → α.re ≤ 1 / 2 → 0 ≤ β.re → β.re ≤ 1 / 2 → α.im + β.im = 0 →
      ‖doubleMellin (s - α) (t - β) * deltaMain q s t‖ ≤
        C * xiWeight α.im * (q : ℝ) ^ ε * Real.exp (-(|s.im| + |t.im|)) := by
  obtain ⟨A, hA, hM⟩ := doubleMellin_shifted_decay hη hη1
  obtain ⟨B, hB, hX⟩ := X_products
  obtain ⟨C, hC, hK⟩ := GouKernelUniform.kernel_bound hη hη1 hε
  obtain ⟨J, hJ, hD⟩ := GouExpEnvelope.pair_decay 6 (c := Real.pi / 3) (b := 1)
    (by linarith [Real.pi_gt_three])
  refine ⟨A * B * C * J, by positivity, ?_⟩
  intro q _ s t α β hs ht hα0 hα1 hβ0 hβ1 him
  have hq := NeZero.pos q
  have hd : ‖((Me q 0 : ℂ) - (Me q 1 : ℂ)) / 2‖ ≤ 1 := by
    rw [norm_div]
    norm_num only [Complex.norm_ofNat]
    linarith [GouDelta.parity_bound q]
  have hx : ‖sumX q s t‖ ≤ B * (1 + |s.im|) ^ 2 * (1 + |t.im|) ^ 2 :=
    (hX q hq s t (by linarith) (by linarith) (by linarith) (by linarith)).1
  have hk : ‖kernel q s t‖ ≤ C * (q : ℝ) ^ ε * ((1 + |s.im|) * (1 + |t.im|)) ^ 3 :=
    (hK q hq s t hs ht).trans (by gcongr; exact height_product s t)
  have hxi := xiWeight_pos α.im
  rw [deltaMain, norm_mul, norm_mul, norm_mul]
  calc
    _ ≤ (A * xiWeight α.im * (1 + |s.im|) * (1 + |t.im|) *
          Real.exp (-(Real.pi / 3) * (|s.im| + |t.im|))) *
        (1 * (B * (1 + |s.im|) ^ 2 * (1 + |t.im|) ^ 2) *
          (C * (q : ℝ) ^ ε * ((1 + |s.im|) * (1 + |t.im|)) ^ 3)) := by
      gcongr
      exact hM s t α β hs ht hα0 hα1 hβ0 hβ1 him
    _ = A * B * C * xiWeight α.im * (q : ℝ) ^ ε *
        ((1 + |s.im|) ^ 6 * (1 + |t.im|) ^ 6 * Real.exp (-(Real.pi / 3) * (|s.im| + |t.im|))) := by
        ring
    _ ≤ A * B * C * xiWeight α.im * (q : ℝ) ^ ε * (J * Real.exp (-(|s.im| + |t.im|))) :=
      mul_le_mul_of_nonneg_left (by simpa only [neg_one_mul] using hD s.im t.im) (by positivity)
    _ = _ := by ring

theorem weighted_signed_bound_W {η ε : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 16) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q], ∀ s t α β : ℂ,
      s.re = 1 / 2 + η → t.re = 1 / 2 + η →
      0 ≤ α.re → α.re ≤ 1 / 2 → 0 ≤ β.re → β.re ≤ 1 / 2 → α.im + β.im = 0 →
      ‖doubleMellin (s - α) (t - β) * (signedH q s t * kernel q s t)‖ ≤
        C * xiWeight α.im * (q : ℝ) ^ (1 + ε) * Real.exp (-(|s.im| + |t.im|)) := by
  obtain ⟨A, hA, hM⟩ := doubleMellin_shifted_decay hη hη1
  obtain ⟨B, hB, hX⟩ := X_products
  obtain ⟨C, hC, hK⟩ := GouKernelUniform.kernel_bound hη hη1 hε
  obtain ⟨J, hJ, hD⟩ := GouExpEnvelope.pair_decay 6 (c := Real.pi / 3) (b := 1)
    (by linarith [Real.pi_gt_three])
  refine ⟨A * B * C * J, by positivity, ?_⟩
  intro q _ s t α β hs ht hα0 hα1 hβ0 hβ1 him
  have hq := NeZero.pos q
  have hx : ‖signedH q s t‖ ≤ B * (q : ℝ) * (1 + |s.im|) ^ 2 * (1 + |t.im|) ^ 2 :=
    (hX q hq s t (by linarith) (by linarith) (by linarith) (by linarith)).2
  have hk : ‖kernel q s t‖ ≤ C * (q : ℝ) ^ ε * ((1 + |s.im|) * (1 + |t.im|)) ^ 3 :=
    (hK q hq s t hs ht).trans (by gcongr; exact height_product s t)
  have hxi := xiWeight_pos α.im
  rw [norm_mul, norm_mul]
  calc
    _ ≤ (A * xiWeight α.im * (1 + |s.im|) * (1 + |t.im|) *
          Real.exp (-(Real.pi / 3) * (|s.im| + |t.im|))) *
        ((B * (q : ℝ) * (1 + |s.im|) ^ 2 * (1 + |t.im|) ^ 2) *
          (C * (q : ℝ) ^ ε * ((1 + |s.im|) * (1 + |t.im|)) ^ 3)) := by
      gcongr
      exact hM s t α β hs ht hα0 hα1 hβ0 hβ1 him
    _ = A * B * C * xiWeight α.im * ((q : ℝ) * (q : ℝ) ^ ε) *
        ((1 + |s.im|) ^ 6 * (1 + |t.im|) ^ 6 * Real.exp (-(Real.pi / 3) * (|s.im| + |t.im|))) := by
        ring
    _ ≤ A * B * C * xiWeight α.im * ((q : ℝ) * (q : ℝ) ^ ε) *
        (J * Real.exp (-(|s.im| + |t.im|))) :=
      mul_le_mul_of_nonneg_left (by simpa only [neg_one_mul] using hD s.im t.im) (by positivity)
    _ = _ := by rw [Real.rpow_add (by positivity : 0 < (q : ℝ)), Real.rpow_one]; ring

theorem weighted_actual_bound_W (hGRH : GouRatioBounds.GRH) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 16) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q], ∀ s t α β : ℂ,
      s.re = 1 / 2 + η → t.re = 1 / 2 + η →
      0 ≤ α.re → α.re ≤ 1 / 2 → 0 ≤ β.re → β.re ≤ 1 / 2 → α.im + β.im = 0 →
      ‖doubleMellin (s - α) (t - β) * logRatioSum q s t‖ ≤
        C * xiWeight α.im * (q : ℝ) ^ 3 * Real.exp (-(|s.im| + |t.im|)) := by
  obtain ⟨A, hA, hM⟩ := doubleMellin_shifted_decay hη hη1
  obtain ⟨B, hB, hL⟩ := log_sum_bound hGRH hη hη1
  obtain ⟨J, hJ, hD⟩ := GouExpEnvelope.pair_decay 2 (c := Real.pi / 3) (b := 1)
    (by linarith [Real.pi_gt_three])
  refine ⟨A * B * J, by positivity, ?_⟩
  intro q _ s t α β hs ht hα0 hα1 hβ0 hβ1 him
  have hxi := xiWeight_pos α.im
  rw [norm_mul]
  calc
    _ ≤ (A * xiWeight α.im * (1 + |s.im|) * (1 + |t.im|) *
          Real.exp (-(Real.pi / 3) * (|s.im| + |t.im|))) *
        (B * (q : ℝ) ^ 3 * (1 + |s.im|) * (1 + |t.im|)) :=
      mul_le_mul (hM s t α β hs ht hα0 hα1 hβ0 hβ1 him) (hL q s t hs ht)
        (norm_nonneg _) (by positivity)
    _ = A * B * xiWeight α.im * (q : ℝ) ^ 3 *
        ((1 + |s.im|) ^ 2 * (1 + |t.im|) ^ 2 * Real.exp (-(Real.pi / 3) * (|s.im| + |t.im|))) := by
        ring
    _ ≤ A * B * xiWeight α.im * (q : ℝ) ^ 3 * (J * Real.exp (-(|s.im| + |t.im|))) :=
      mul_le_mul_of_nonneg_left (by simpa only [neg_one_mul] using hD s.im t.im) (by positivity)
    _ = _ := by ring

def errorW (q : ℕ) [NeZero q] (η : ℝ) (α β : ℂ) (p : ℝ × ℝ) : ℂ :=
  doubleMellin (point η p.1 - α) (point η p.2 - β) *
    (logRatioSum q (point η p.1) (point η p.2) -
      signedH q (point η p.1) (point η p.2) * kernel q (point η p.1) (point η p.2))

def deltaW (q : ℕ) [NeZero q] (η : ℝ) (α β : ℂ) (p : ℝ × ℝ) : ℂ :=
  doubleMellin (point η p.1 - α) (point η p.2 - β) *
    deltaMain q (point η p.1) (point η p.2)

theorem errorW_global (hGRH : GouRatioBounds.GRH) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 16) :
    ∃ J : ℝ, 0 < J ∧ ∀ (q : ℕ) [NeZero q], ∀ α β : ℂ,
      0 ≤ α.re → α.re ≤ 1 / 2 → 0 ≤ β.re → β.re ≤ 1 / 2 → α.im + β.im = 0 →
      ∀ u v : ℝ, ‖errorW q η α β (u, v)‖ ≤ J * xiWeight α.im * (q : ℝ) ^ 3 * Real.exp (-(|u| + |v|)) := by
  obtain ⟨A, hA, ha⟩ := weighted_actual_bound_W hGRH hη hη1
  obtain ⟨B, hB, hb⟩ := weighted_signed_bound_W hη hη1 (by norm_num : (0 : ℝ) < 1)
  refine ⟨A + B, by positivity, ?_⟩
  intro q _ α β hα0 hα1 hβ0 hβ1 him u v
  have hh := ha q (point η u) (point η v) α β (point_re _ _) (point_re _ _) hα0 hα1 hβ0 hβ1 him
  have hj := hb q (point η u) (point η v) α β (point_re _ _) (point_re _ _) hα0 hα1 hβ0 hβ1 him
  simp only [point_im] at hh hj
  norm_num only [show (1 : ℝ) + 1 = 2 by norm_num, Real.rpow_two] at hj
  have hq : 1 ≤ (q : ℝ) := by exact_mod_cast (NeZero.one_le : 1 ≤ q)
  have hqpow : (q : ℝ) ^ 2 ≤ (q : ℝ) ^ 3 := by nlinarith
  have hxi := xiWeight_pos α.im
  unfold errorW
  rw [mul_sub]
  have hjj : ‖doubleMellin (point η u - α) (point η v - β) *
      (signedH q (point η u) (point η v) * kernel q (point η u) (point η v))‖ ≤
      B * xiWeight α.im * (q : ℝ) ^ 3 * Real.exp (-(|u| + |v|)) :=
    hj.trans (by gcongr)
  exact (norm_sub_le _ _).trans ((add_le_add hh hjj).trans_eq (by ring))

theorem integrated_RC_W (hGRH : GouRatioBounds.GRH) {ω : ℝ} (hω : ω ≤ 1 / 2)
    (hRC : GouRatiosInput.RC ω) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η < η₀ → ∀ ε : ℝ, 0 < ε →
      ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q], 3 ≤ q → ∀ α β : ℂ,
        0 ≤ α.re → α.re ≤ 1 / 2 → 0 ≤ β.re → β.re ≤ 1 / 2 → α.im + β.im = 0 →
        (∫ p : ℝ × ℝ, ‖errorW q η α β p‖) ≤ C * xiWeight α.im * (q : ℝ) ^ (1 - ω + 105 * η + ε) := by
  obtain ⟨a, ha, hb⟩ := weighted_log_error_from_RC_W hGRH hω hRC
  refine ⟨min a (1 / 16), lt_min ha (by norm_num), ?_⟩
  intro η hη hηa ε hε
  have hη1 : η ≤ 1 / 16 := (hηa.trans_le (min_le_right _ _)).le
  obtain ⟨A, hA, hcentral⟩ := hb η hη (hηa.trans_le (min_le_left _ _)) (ε / 2) (by positivity)
  obtain ⟨J, hJ, hglobal⟩ := errorW_global hGRH hη hη1
  obtain ⟨K, hK, hint⟩ := GouIntegratedEnvelope.integral_bound hA hJ (show 0 < ε / 2 by positivity)
  refine ⟨K, hK, ?_⟩
  intro q _ hq α β hα0 hα1 hβ0 hβ1 him
  have hxi : 0 < xiWeight α.im := xiWeight_pos α.im
  let f : ℝ × ℝ → ℂ := fun p => ((xiWeight α.im)⁻¹ : ℂ) * errorW q η α β p
  have hfnorm (p : ℝ × ℝ) : ‖f p‖ = (xiWeight α.im)⁻¹ * ‖errorW q η α β p‖ := by
    dsimp [f]
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hxi]
  have hh := hint (q : ℝ) (1 - ω + 105 * η + ε / 2) (by exact_mod_cast (show 1 ≤ q by omega))
    (by linarith) f
    (fun u v hu hv => by
      rw [hfnorm]
      have h := hcentral q hq (point η u) (point η v) α β (point_re _ _) (point_re _ _)
        hα0 hα1 hβ0 hβ1 him (by simpa only [point_im] using hu) (by simpa only [point_im] using hv)
      simp only [point_im] at h
      calc
        (xiWeight α.im)⁻¹ * ‖errorW q η α β (u, v)‖
            ≤ (xiWeight α.im)⁻¹ * (A * xiWeight α.im * (q : ℝ) ^ (1 - ω + 105 * η + ε / 2) *
              (1 + |u|) ^ 3 * (1 + |v|) ^ 3) :=
          mul_le_mul_of_nonneg_left h (inv_pos.mpr hxi).le
        _ = _ := by field_simp [hxi.ne'])
    (fun u v => by
      rw [hfnorm]
      have h := hglobal q α β hα0 hα1 hβ0 hβ1 him u v
      calc
        (xiWeight α.im)⁻¹ * ‖errorW q η α β (u, v)‖
            ≤ (xiWeight α.im)⁻¹ * (J * xiWeight α.im * (q : ℝ) ^ 3 * Real.exp (-(|u| + |v|))) :=
          mul_le_mul_of_nonneg_left h (inv_pos.mpr hxi).le
        _ = _ := by field_simp [hxi.ne'])
  have hint_eq : (∫ p : ℝ × ℝ, ‖f p‖) = (xiWeight α.im)⁻¹ * ∫ p : ℝ × ℝ, ‖errorW q η α β p‖ := by
    simp_rw [hfnorm, integral_const_mul]
  rw [hint_eq] at hh
  have hmul := mul_le_mul_of_nonneg_left hh hxi.le
  rw [← mul_assoc, mul_inv_cancel₀ hxi.ne', one_mul] at hmul
  rw [show 1 - ω + 105 * η + ε / 2 + ε / 2 = 1 - ω + 105 * η + ε by ring] at hmul
  linarith

theorem integrated_delta_W {η ε : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 16) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q], ∀ α β : ℂ,
      0 ≤ α.re → α.re ≤ 1 / 2 → 0 ≤ β.re → β.re ≤ 1 / 2 → α.im + β.im = 0 →
      (∫ p : ℝ × ℝ, ‖deltaW q η α β p‖) ≤ C * xiWeight α.im * (q : ℝ) ^ ε := by
  obtain ⟨A, hA, hb⟩ := weighted_delta_bound_W hη hη1 hε
  let g : ℝ × ℝ → ℝ := fun p => Real.exp (-(|p.1| + |p.2|))
  have hg : Integrable g := by
    simpa only [neg_one_mul] using GouExpEnvelope.pair_integrable (by norm_num : (0 : ℝ) < 1)
  refine ⟨A * (1 + |∫ p, g p|), by positivity, ?_⟩
  intro q _ α β hα0 hα1 hβ0 hβ1 him
  have hxi := xiWeight_pos α.im
  calc
    _ ≤ ∫ p : ℝ × ℝ, A * xiWeight α.im * (q : ℝ) ^ ε * g p :=
      integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) (hg.const_mul _)
        (Eventually.of_forall fun p => by
          simpa only [deltaW, point_im] using
            hb q (point η p.1) (point η p.2) α β (point_re _ _) (point_re _ _) hα0 hα1 hβ0 hβ1 him)
    _ = A * xiWeight α.im * (q : ℝ) ^ ε * (∫ p, g p) := integral_const_mul _ _
    _ ≤ A * xiWeight α.im * (q : ℝ) ^ ε * (1 + |∫ p, g p|) :=
      mul_le_mul_of_nonneg_left (by linarith [le_abs_self (∫ p, g p)]) (by positivity)
    _ = _ := by ring

end
end GouComplexWeights
