import Conjectures.NegMoments.ZetaSingleLineMoment
import Conjectures.TriangleLogSaving.SM24.Borel
import Conjectures.TriangleLogSaving.SM24.Scales

open Real Filter Finset SingleLineMass SingleLinePrime SingleLineWeight

namespace Mesh24

/-- We retain the square-root denominator in the Guinand–Weil sum, adapting
the termwise argument from ZetaSingleLineMoment (Anon, Visio-Vanitas/neg-moments-grh,
Apache-2.0). This improves the length bound from exp h to exp (h/2). -/
private theorem sqrt_bound {η h : ℝ} (hη : 0 < η) (hη2 : η ≤ 2) (hh : 0 < h) (t : ℝ) :
    -(full η h t).re ≤ (4+18*H (η*h)) * (2*√(exp h)) := by
  let S := Finset.Icc 2 ⌊exp h⌋₊
  let B := 4+18*H (η*h)
  have hL := SingleLineMass.Hpos (mul_pos hη hh)
  have hB : 0 ≤ B := by dsimp [B]; linarith
  have hterm (n : ℕ) (hn : n ∈ S) :
      ‖(term η h n : ℂ)*wave n t‖ ≤ B * (1 / √(n:ℝ)) := by
    obtain ⟨hn2,hnH⟩ := mem_Icc.mp hn
    have hn1 : (1:ℝ)<n := by exact_mod_cast (show 1<n by omega)
    have hp : (0:ℝ)<n := by linarith
    let y := log (n : ℝ)
    have hy : 0 < y := log_pos hn1
    have hyh : y ≤ h := (log_le_iff_le_exp hp).mpr ((Nat.cast_le.mpr hnH).trans (Nat.floor_le (exp_pos _).le))
    have hv := weight_bound hh hy hyh hη hη2
    have he : exp (-(η*y)) ≤ 1 := exp_le_one_iff.mpr (by nlinarith [mul_pos hη hy])
    have hcor := mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (y/h-1/2)] : y/h*(1-y/h) ≤ 1) hL
    have hb : weight η h y ≤ B := by dsimp [B]; linear_combination hv + 4*he + 18*hcor
    have hlog : ArithmeticFunction.vonMangoldt n ≤ y := ArithmeticFunction.vonMangoldt_le_log
    have hnw := weight_nonneg hy.le hyh hη
    have hpos : 0 ≤ term η h n := div_nonneg (mul_nonneg hnw ArithmeticFunction.vonMangoldt_nonneg) (mul_nonneg hy.le (sqrt_nonneg _))
    have hphase : ‖wave n t‖ = 1 := by
      unfold wave
      rw [← Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos hp]; simp
    rw [norm_mul, hphase, mul_one, Complex.norm_real, Real.norm_of_nonneg hpos]
    apply (div_le_iff₀ (mul_pos hy (sqrt_pos.mpr hp))).mpr
    apply (mul_le_mul hb hlog ArithmeticFunction.vonMangoldt_nonneg hB).trans_eq
    have hp' := sqrt_pos.mpr hp
    field_simp
  apply le_trans ((neg_le_abs _).trans (Complex.abs_re_le_norm _))
  apply le_trans (norm_sum_le ..)
  apply le_trans (Finset.sum_le_sum hterm)
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ hB
  apply (sum_half _).trans
  exact mul_le_mul_of_nonneg_left (sqrt_le_sqrt (Nat.floor_le (exp_pos h).le)) (by norm_num)

theorem gw_lower (rh : RiemannHypothesis) : ∀ᶠ q : ℝ in atTop,
    ∀ (u η : ℝ), 10 ≤ u → 2*q^16 ≤ log u → log u ≤ 2*q^16+5 →
    1/q^22 ≤ η → η ≤ 1/10000 →
    exp (-(1.44*q^16)) ≤ ‖riemannZeta (((1/2+η:ℝ):ℂ)+(u:ℂ)*Complex.I)‖ := by
  obtain ⟨A, _, hgw⟩ := SingleLineMass.gw rh
  filter_upwards [gw_scales A] with q hq
  obtain ⟨hq, hl, hlen, hprod⟩ := hq
  intro u η hu hu' hu'' hη hη'
  have hη0 : 0 < η :=
    (show 0 < 1/q^22 from one_div_pos.mpr (pow_pos (by linarith) _)).trans_le hη
  let h := 31*log q
  have hh1 : 1 ≤ h := by unfold h; linarith
  have hh : 0 < h := zero_lt_one.trans_le hh1
  have hw := hgw hη0 (hη'.trans (by norm_num)) hh (hlen.trans hu') hu
    (le_refl u) (by linarith) (K := 1) le_rfl (inv_le_one_of_one_le₀ hh1)
  rw [one_pow, mul_one] at hw
  have hh' := hprod (log u) (H (η*h)) (log_nonneg (by linarith)) hu''
    (SingleLineMass.Hpos (mul_pos hη0 hh)) (log_deficit (by linarith : 1 ≤ q) hη hh1)
  have hsum := sqrt_bound hη0 (hη'.trans (by norm_num)) hh u
  have hz : riemannZeta (((1/2+η:ℝ):ℂ)+(u:ℂ)*Complex.I) ≠ 0 := by
    intro he
    have hc := zeta_re rh _ he (by simp; linarith)
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im] at hc
    linarith
  rw [← log_le_log_iff (exp_pos _) (norm_pos_iff.mpr hz), log_exp]
  dsimp only [SingleLineMass.Y] at hw
  unfold h at hh' hsum
  linarith only [hw, hh', hsum]

end Mesh24
