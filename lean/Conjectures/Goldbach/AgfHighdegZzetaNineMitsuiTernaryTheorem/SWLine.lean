import Conjectures.Goldbach.AgfHighdegZzetaNineMitsuiTernaryTheorem.Siegel2

/- Adapted from zc635, QGold5SiegelWalfisz1, Apache-2.0.
Uniform lower bounds at the edge of the convergence half-plane.
The square of a character may be replaced by the full principal series on the primes
of bad reduction when applying the positivity inequality. -/

open NumberField Complex Real MeasureTheory Filter Topology
open scoped Classical
noncomputable section
namespace CMGoldNine

/-- The two cases for the square are handled on distinct levels. -/
structure LineReady {K : Type} [Field K] [NumberField K] [IsPrincipalIdealRing (𝓞 K)]
    (δ D : ℝ) (ξ : Ideal (𝓞 K) →*₀ ℂ) : Prop where
  one_le : 1 ≤ D
  norm_le : ∀ I, ‖ξ I‖ ≤ 1
  bound : DirBound ξ δ D
  square : (∃ ξ₂ : Ideal (𝓞 K) →*₀ ℂ, (∀ I, ‖ξ₂ I‖ ≤ 1) ∧
    (∀ I, ξ₂ I = ξ I ^ 2) ∧ DirBound ξ₂ δ D) ∨
    ∃ r : RealRay K, r.Primitive ∧ r.size ≤ D ∧ ξ = r.ξ

private def PoleBound (g : ℂ → ℂ) (t R : ℝ) : Prop :=
  ∀ s : ℂ, 1 < s.re → ‖s‖ + 2 ≤ 4 * (|t| + 2) →
    ‖g s‖ ≤ R * (1 + 1 / ‖s - 1‖)

private structure LineBounds (f g Z : ℂ → ℂ) (t R : ℝ) : Prop where
  diff : ∀ s : ℂ, 1 ≤ s.re → DifferentiableAt ℂ f s
  deriv_le : ∀ s : ℂ, 1 ≤ s.re → ‖s‖ + 2 ≤ 4 * (|t| + 2) → ‖deriv f s‖ ≤ R
  first : PoleBound Z t R
  second : PoleBound g t R
  product : ∀ σ : ℝ, 1 < σ →
    1 ≤ ‖Z (σ : ℂ)‖ ^ 3 * ‖f ((σ : ℂ) + I * t)‖ ^ 4 * ‖g ((σ : ℂ) + 2 * I * t)‖

private lemma PoleBound.eval {g : ℂ → ℂ} {t R u δ : ℝ} (hb : PoleBound g t R)
    (hR : 0 < R) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hu : |u| ≤ 2 * |t|) :
    ‖g (((1 + δ : ℝ) : ℂ) + I * u)‖ ≤ 2 * R / δ := by
  have hcast : ((1 + δ : ℝ) : ℂ) + I * u = (1 : ℂ) + δ + I * u := by push_cast; ring
  rw [hcast]
  have hs : 1 < ((1 : ℂ) + δ + I * u).re := by simp; linarith only [hδ]
  have hn : δ ≤ ‖(1 : ℂ) + δ + I * u - 1‖ := by
    simpa using Complex.re_le_norm ((1 : ℂ) + δ + I * u - 1)
  have hfrac : 1 / ‖(1 : ℂ) + δ + I * u - 1‖ ≤ 1 / δ :=
    div_le_div_of_nonneg_left zero_le_one hδ hn
  have h12 : 1 + 1 / δ ≤ 2 / δ := by
    rw [le_div_iff₀ hδ, add_mul, one_mul, one_div_mul_cancel hδ.ne']; linarith only [hδ1]
  refine (hb _ hs (OAI.LargePrimeGaps.line_sample_norm hδ.le hδ1 hu)).trans ?_
  exact (mul_le_mul_of_nonneg_left ((add_le_add le_rfl hfrac).trans h12) hR.le).trans_eq
    (by ring)

private lemma qLine_lipschitz {f : ℂ → ℂ} {t D : ℝ}
    (hf : ∀ s : ℂ, 1 ≤ s.re → DifferentiableAt ℂ f s)
    (hb : ∀ s : ℂ, 1 ≤ s.re → ‖s‖ + 2 ≤ 4 * (|t| + 2) → ‖deriv f s‖ ≤ D)
    {z w : ℂ} (hz : 1 ≤ z.re) (hw : 1 ≤ w.re)
    (hzn : ‖z‖ + 2 ≤ 4 * (|t| + 2)) (hwn : ‖w‖ + 2 ≤ 4 * (|t| + 2)) :
    ‖f z - f w‖ ≤ D * ‖z - w‖ := by
  let S : Set ℂ := {s : ℂ | 1 ≤ s.re} ∩ Metric.closedBall 0 (4 * (|t| + 2) - 2)
  have hS : Convex ℝ S := (convex_halfSpace_re_ge 1).inter (convex_closedBall 0 _)
  refine Convex.norm_image_sub_le_of_norm_deriv_le (s := S) (fun s hs => hf s hs.1) ?_ hS
    ⟨hw, by simp [Metric.mem_closedBall, dist_zero_right]; linarith only [hwn]⟩
    ⟨hz, by simp [Metric.mem_closedBall, dist_zero_right]; linarith only [hzn]⟩
  intro s hs
  exact hb s hs.1 (by have := hs.2; simp only [Metric.mem_closedBall, dist_zero_right] at this; linarith only [this])


set_option maxHeartbeats 500000 in
private lemma qNonprincipal_line_lower_aux {f g Z : ℂ → ℂ} {t c K P : ℝ}
    (hc : 0 < c) (hK : 1 ≤ K) (hP : 1 ≤ P)
    (hb : LineBounds f g Z t (K * P))
    (hsi : c / P ≤ ‖f 1‖ ∨
      ∀ s : ℂ, 1 < s.re → ‖s‖ + 2 ≤ 4 * (|t| + 2) → ‖g s‖ ≤ K * P) :
    min (c / 2) (1 / (256 * K ^ 6 * (K + K ^ 2 / c))) / P ^ 9 ≤ ‖f (1 + I * t)‖ := by
  have hK0 : 0 < K := by linarith only [hK]
  have hP0 : 0 < P := by linarith only [hP]
  have hKP : 1 ≤ K * P := one_le_mul_of_one_le_of_one_le hK hP
  have hn0 : ‖(1 : ℂ) + I * t‖ + 2 ≤ 4 * (|t| + 2) := by
    simpa using OAI.LargePrimeGaps.line_sample_norm (t := t) (u := t) (δ := 0) le_rfl zero_le_one
      (by linarith only [abs_nonneg t])
  have hn1 : ‖(1 : ℂ)‖ + 2 ≤ 4 * (|t| + 2) := by norm_num; linarith only [abs_nonneg t]
  by_cases hsmall : c / P ≤ ‖f 1‖ ∧ |t| ≤ c / (2 * K * P ^ 2)
  · have hdiff := qLine_lipschitz hb.diff hb.deriv_le (z := 1) (w := 1 + I * t)
      (by simp) (by simp) hn1 hn0
    have hnorm : ‖(1 : ℂ) - (1 + I * t)‖ = |t| := by
      rw [show (1 : ℂ) - (1 + I * t) = -(I * t) by ring, norm_neg, norm_mul, Complex.norm_I,
        one_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm] at hdiff
    have hdiff' : ‖f 1 - f (1 + I * t)‖ ≤ c / (2 * P) := by
      calc ‖f 1 - f (1 + I * t)‖
          ≤ K * P * |t| := hdiff
        _ ≤ K * P * (c / (2 * K * P ^ 2)) := mul_le_mul_of_nonneg_left hsmall.2 (by positivity)
        _ = c / (2 * P) := by field_simp [hK0.ne', hP0.ne']
    have hval : c / (2 * P) ≤ ‖f (1 + I * t)‖ := by
      have htri := norm_add_le (f 1 - f (1 + I * t)) (f (1 + I * t))
      rw [sub_add_cancel] at htri
      have hsi' := hsmall.1
      have heq : c / P = 2 * (c / (2 * P)) := by ring
      rw [heq] at hsi'
      linarith only [htri, hdiff', hsi']
    have hP9 : P ≤ P ^ 9 := by simpa using pow_le_pow_right₀ hP (show (1 : ℕ) ≤ 9 by norm_num)
    calc min (c / 2) (1 / (256 * K ^ 6 * (K + K ^ 2 / c))) / P ^ 9
        ≤ (c / 2) / P ^ 9 := div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)
      _ ≤ (c / 2) / P := div_le_div_of_nonneg_left (by positivity) hP0 hP9
      _ = c / (2 * P) := by ring
      _ ≤ ‖f (1 + I * t)‖ := hval
  · have hE_ge1 : 1 ≤ (K + K ^ 2 / c) * P ^ 3 :=
      one_le_mul_of_one_le_of_one_le (by linarith only [hK, div_pos (pow_pos hK0 2) hc]) (one_le_pow₀ hP)
    have hLo : 1 / (256 * (K * P) ^ 6 * ((K + K ^ 2 / c) * P ^ 3)) ≤ ‖f (1 + I * t)‖ := by
      refine OAI.LargePrimeGaps.three_four_one_lower (norm_nonneg _) hKP hE_ge1 fun δ hδ hδ1 => ?_
      have hrδ : ((1 : ℂ) + δ + I * t).re = 1 + δ := by simp
      have hrδ2 : ((1 : ℂ) + δ + 2 * I * t).re = 1 + δ := by simp
      have hnδ := OAI.LargePrimeGaps.line_sample_norm hδ.le hδ1 (t := t) (u := t)
        (by linarith only [abs_nonneg t])
      have hnδ2 : ‖(1 : ℂ) + δ + 2 * I * t‖ + 2 ≤ 4 * (|t| + 2) := by
        simpa only [show I * ((2 * t : ℝ) : ℂ) = 2 * I * t by push_cast; ring] using
          OAI.LargePrimeGaps.line_sample_norm hδ.le hδ1 (t := t) (u := 2 * t) (by rw [abs_mul]; norm_num)
      have hL0 : ‖Z ((1 + δ : ℝ) : ℂ)‖ ≤ 2 * (K * P) / δ := by
        simpa using hb.first.eval (u := 0) (zero_lt_one.trans_le hKP) hδ hδ1 (by simp)
      have hLχ : ‖f (((1 + δ : ℝ) : ℂ) + I * t)‖ ≤
          ‖f (1 + I * t)‖ + (K * P) * δ := by
        have hcast : ((1 + δ : ℝ) : ℂ) + I * t = (1 : ℂ) + δ + I * t := by push_cast; ring
        rw [hcast]
        have hl := qLine_lipschitz hb.diff hb.deriv_le (z := 1 + δ + I * t) (w := 1 + I * t)
          (by rw [hrδ]; linarith only [hδ]) (by simp) hnδ hn0
        have hden : ‖(1 : ℂ) + δ + I * t - (1 + I * t)‖ = δ := by
          rw [show (1 : ℂ) + δ + I * t - (1 + I * t) = (δ : ℂ) by ring,
            Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ]
        rw [hden] at hl
        have ht := norm_add_le (f (1 + δ + I * t) - f (1 + I * t))
          (f (1 + I * t))
        rw [sub_add_cancel] at ht
        linarith only [ht, hl]
      have hL2 : ‖g (((1 + δ : ℝ) : ℂ) + 2 * I * t)‖ ≤
          (K + K ^ 2 / c) * P ^ 3 := by
        have hcast : ((1 + δ : ℝ) : ℂ) + 2 * I * t = (1 : ℂ) + δ + 2 * I * t := by push_cast; ring
        rw [hcast]
        have hP3 : P ≤ P ^ 3 := by simpa using pow_le_pow_right₀ hP (show (1 : ℕ) ≤ 3 by norm_num)
        rcases hsi with hχ2 | hsec
        · have ht : c / (2 * K * P ^ 2) < |t| := lt_of_not_ge fun ht => hsmall ⟨hχ2, ht⟩
          have ht0 : 0 < |t| := lt_trans (by positivity : 0 < c / (2 * K * P ^ 2)) ht
          have h1 := hb.second (1 + δ + 2 * I * t) (by rw [hrδ2]; linarith only [hδ]) hnδ2
          have hn : 2 * |t| ≤ ‖(1 : ℂ) + δ + 2 * I * t - 1‖ := by
            have h := Complex.abs_im_le_norm ((1 : ℂ) + δ + 2 * I * t - 1)
            simpa [abs_mul] using h
          have hfrac : 1 / ‖(1 : ℂ) + δ + 2 * I * t - 1‖ ≤ K * P ^ 2 / c := by
            refine (div_le_div_of_nonneg_left zero_le_one (by positivity : 0 < 2 * |t|) hn).trans ?_
            rw [div_le_iff₀ (by positivity : 0 < 2 * |t|)]
            have ht' := (div_lt_iff₀ (by positivity : 0 < 2 * K * P ^ 2)).1 ht
            rw [div_mul_eq_mul_div, le_div_iff₀ hc]
            nlinarith only [ht', hc]
          calc ‖g (1 + δ + 2 * I * t)‖
              ≤ K * P * (1 + 1 / ‖(1 : ℂ) + δ + 2 * I * t - 1‖) := h1
            _ ≤ K * P * (1 + K * P ^ 2 / c) :=
                mul_le_mul_of_nonneg_left (add_le_add le_rfl hfrac) (by positivity)
            _ = K * P + (K ^ 2 / c) * P ^ 3 := by ring
            _ ≤ K * P ^ 3 + (K ^ 2 / c) * P ^ 3 :=
                (add_le_add (mul_le_mul_of_nonneg_left hP3 hK0.le) le_rfl)
            _ = (K + K ^ 2 / c) * P ^ 3 := by ring
        · have h1 := hsec (1 + δ + 2 * I * t) (by rw [hrδ2]; linarith only [hδ]) hnδ2
          have hKc_nn : 0 ≤ (K ^ 2 / c) * P ^ 3 := by positivity
          have hKP3 : K * P ≤ K * P ^ 3 := mul_le_mul_of_nonneg_left hP3 hK0.le
          linarith only [h1, hKP3, hKc_nn]
      have hprod := hb.product (1 + δ) (by linarith only [hδ])
      exact hprod.trans (by gcongr)
    calc min (c / 2) (1 / (256 * K ^ 6 * (K + K ^ 2 / c))) / P ^ 9
        ≤ (1 / (256 * K ^ 6 * (K + K ^ 2 / c))) / P ^ 9 :=
          div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = 1 / (256 * (K * P) ^ 6 * ((K + K ^ 2 / c) * P ^ 3)) := by
            field_simp [hK0.ne', hP0.ne', hc.ne']
      _ ≤ ‖f (1 + I * t)‖ := hLo


private lemma qInterior_lower {f g Z : ℂ → ℂ} {t K P δ : ℝ} (hK : 1 ≤ K) (hP : 1 ≤ P)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hb : LineBounds f g Z t (K * P)) :
    δ / (2 * K * P) ≤ ‖f (1 + δ + I * t)‖ := by
  have hKP : 1 ≤ K * P := one_le_mul_of_one_le_of_one_le hK hP
  have hKP0 := zero_lt_one.trans_le hKP
  have h0 : ‖Z ((1 + δ : ℝ) : ℂ)‖ ≤ 2 * K * P / δ := by
    simpa only [Complex.ofReal_zero, mul_zero, add_zero, mul_assoc] using
      hb.first.eval (u := 0) hKP0 hδ hδ1 (by simp)
  have h2 : ‖g (((1 + δ : ℝ) : ℂ) + 2 * I * t)‖ ≤ 2 * K * P / δ := by
    rw [mul_assoc (2 : ℝ) K P]
    simpa only [show I * ((2 * t : ℝ) : ℂ) = 2 * I * t by push_cast; ring] using
      hb.second.eval (u := 2 * t) hKP0 hδ hδ1 (by rw [abs_mul]; norm_num)
  have hprod := hb.product (1 + δ) (by linarith only [hδ])
  have hcast : ((1 + δ : ℝ) : ℂ) + I * t = (1 : ℂ) + δ + I * t := by push_cast; ring
  rw [hcast] at hprod
  have hu : 1 ≤ (2 * K * P / δ) ^ 3 * ‖f (1 + δ + I * t)‖ ^ 4 * (2 * K * P / δ) :=
    hprod.trans (by gcongr)
  have hp : (1 : ℝ) ^ 4 ≤ ((2 * K * P / δ) * ‖f (1 + δ + I * t)‖) ^ 4 := by
    convert hu using 1 <;> ring
  have hv := le_of_pow_le_pow_left₀ (by norm_num : (4 : ℕ) ≠ 0) (by positivity) hp
  rw [div_le_iff₀ (by positivity : 0 < 2 * K * P)]
  have heq : (2 * K * P / δ) * ‖f (1 + δ + I * t)‖ =
      ‖f (1 + δ + I * t)‖ * (2 * K * P) / δ := by ring
  rw [heq] at hv
  simpa only [one_mul] using (le_div_iff₀ hδ).1 hv


private lemma qNonprincipal_strip_lower_aux {f g Z : ℂ → ℂ} {t c K P δ : ℝ}
    (hc : 0 < c) (hK : 1 ≤ K) (hP : 1 ≤ P) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hb : LineBounds f g Z t (K * P)) (hl : c / P ≤ ‖f (1 + I * t)‖) :
    (c / (4 * K ^ 2)) / P ^ 3 ≤ ‖f (1 + δ + I * t)‖ := by
  have hK0 : 0 < K := by linarith only [hK]
  have hP0 : 0 < P := by linarith only [hP]
  by_cases hnear : δ ≤ c / (2 * K * P ^ 2)
  · have hn0 : ‖(1 : ℂ) + I * t‖ + 2 ≤ 4 * (|t| + 2) := by
      simpa using OAI.LargePrimeGaps.line_sample_norm (t := t) (u := t) (δ := 0) le_rfl zero_le_one
        (by linarith only [abs_nonneg t])
    have hnδ := OAI.LargePrimeGaps.line_sample_norm hδ hδ1 (t := t) (u := t)
      (by linarith only [abs_nonneg t])
    have hdif := qLine_lipschitz hb.diff hb.deriv_le
      (z := 1 + I * t) (w := 1 + δ + I * t) (by simp) (by simp; linarith only [hδ]) hn0 hnδ
    have hnorm : ‖(1 : ℂ) + I * t - (1 + δ + I * t)‖ = δ := by
      rw [show (1 : ℂ) + I * t - (1 + δ + I * t) = -(δ : ℂ) by ring, norm_neg,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hδ]
    rw [hnorm] at hdif
    have hdb : ‖f (1 + I * t) - f (1 + δ + I * t)‖ ≤ c / (2 * P) := by
      calc ‖f (1 + I * t) - f (1 + δ + I * t)‖
          ≤ K * P * δ := hdif
        _ ≤ K * P * (c / (2 * K * P ^ 2)) := mul_le_mul_of_nonneg_left hnear (by positivity)
        _ = c / (2 * P) := by field_simp [hK0.ne', hP0.ne']
    have htri := norm_add_le (f (1 + I * t) - f (1 + δ + I * t))
      (f (1 + δ + I * t))
    rw [sub_add_cancel] at htri
    have hva : c / (2 * P) ≤ ‖f (1 + δ + I * t)‖ := by
      have heq : c / P = 2 * (c / (2 * P)) := by ring
      rw [heq] at hl
      linarith only [htri, hdb, hl]
    refine le_trans ?_ hva
    rw [div_div]
    refine div_le_div_of_nonneg_left hc.le (by positivity) ?_
    have hP3 : P ≤ P ^ 3 := by simpa using pow_le_pow_right₀ hP (show (1 : ℕ) ≤ 3 by norm_num)
    have hK2 : 1 ≤ K ^ 2 := one_le_pow₀ hK
    have h1 : 2 * P ≤ 4 * K ^ 2 * P := by nlinarith only [hK2, hP0]
    have h2 : 4 * K ^ 2 * P ≤ 4 * K ^ 2 * P ^ 3 :=
      mul_le_mul_of_nonneg_left hP3 (by positivity)
    linarith only [h1, h2]
  · have hδ0 : 0 < δ := lt_trans (by positivity : 0 < c / (2 * K * P ^ 2)) (lt_of_not_ge hnear)
    refine le_trans ?_ (qInterior_lower hK hP hδ0 hδ1 hb)
    calc (c / (4 * K ^ 2)) / P ^ 3 = (c / (2 * K * P ^ 2)) / (2 * K * P) := by
          field_simp [hK0.ne', hP0.ne']; ring
      _ ≤ δ / (2 * K * P) := div_le_div_of_nonneg_right (le_of_not_ge hnear) (by positivity)

private lemma principal_upper (p : ℕ) [Fact p.Prime] {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) :
    ∃ B : ℝ, 0 < B ∧ ∀ s : ℂ, 1 < s.re →
      ‖qZeta p s‖ ≤ B * (‖s‖ + 2) ^ ε * (1 + 1 / ‖s - 1‖) := by
  obtain ⟨B, hB, hb⟩ := cycloFactor_norm_small_power p (ε := ε / 2)
    (by positivity) (by linarith only [hε'])
  obtain ⟨Z, hZ, hz⟩ := OAI.LargePrimeGaps.zetaRegular_bounds (ε := ε / 4)
    (by positivity) (by linarith only [hε'])
  have hZpos := zero_lt_one.trans_le hZ
  refine ⟨Z * B, by positivity, ?_⟩
  intro s hs
  have hs1 : s ≠ 1 := by rintro rfl; norm_num at hs
  have hreg := (hz s (by linarith only [hs, hε])).1
  rw [show 2 * (ε / 4) = ε / 2 by ring] at hreg
  have hge : 1 ≤ Z * (‖s‖ + 2) ^ (ε / 2) :=
    one_le_mul_of_one_le_of_one_le hZ
      (Real.one_le_rpow (by linarith only [norm_nonneg s]) (by positivity))
  have hζ : ‖riemannZeta s‖ ≤ Z * (‖s‖ + 2) ^ (ε / 2) * (1 + 1 / ‖s - 1‖) := by
    rw [show riemannZeta s = OAI.LargePrimeGaps.zetaRegular s + 1 / (s - 1) from by
      have h := OAI.LargePrimeGaps.zetaRegular_eq (zero_lt_one.trans hs) hs1
      linear_combination -h]
    refine (norm_add_le _ _).trans ?_
    rw [norm_div, norm_one, mul_add, mul_one]
    exact add_le_add hreg (le_mul_of_one_le_left (by positivity) hge)
  rw [qZeta, norm_mul]
  refine (mul_le_mul hζ (hb s hs.le) (norm_nonneg _) (by positivity)).trans_eq ?_
  calc Z * (‖s‖ + 2) ^ (ε / 2) * (1 + 1 / ‖s - 1‖) * (B * (‖s‖ + 2) ^ (ε / 2))
      = Z * B * ((‖s‖ + 2) ^ (ε / 2) * (‖s‖ + 2) ^ (ε / 2)) * (1 + 1 / ‖s - 1‖) := by ring
    _ = _ := by rw [← Real.rpow_add (by positivity), add_halves]

private lemma sample_scale {D ε : ℝ} (hD : 1 ≤ D) (hε : 0 < ε) (t : ℝ) {s : ℂ}
    (hn : ‖s‖ + 2 ≤ 4 * (|t| + 2)) :
    (D * (‖s‖ + 2)) ^ ε ≤ (4 : ℝ) ^ ε * (D * (|t| + 2)) ^ ε := by
  have hD0 := zero_lt_one.trans_le hD
  rw [← Real.mul_rpow (by positivity) (by positivity)]
  apply Real.rpow_le_rpow (by positivity) _ hε.le
  exact (mul_le_mul_of_nonneg_left hn hD0.le).trans_eq (by ring)

private lemma qLine_upper_bounds (K : Type) [Field K] [NumberField K]
    (p : ℕ) [Fact p.Prime] {δ ε : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2)
    (hε : 0 < ε) (hε' : ε ≤ 1) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ D : ℝ, 1 ≤ D → ∀ t : ℝ,
      (∀ ξ : Ideal (𝓞 K) →*₀ ℂ, (∀ I, ‖ξ I‖ ≤ 1) → DirBound ξ δ D →
        ∀ s : ℂ, 1 ≤ s.re → ‖s‖ + 2 ≤ 4 * (|t| + 2) →
          ‖qLFunction ξ s‖ ≤ A * (D * (|t| + 2)) ^ ε ∧
          ‖deriv (qLFunction ξ) s‖ ≤ A * (D * (|t| + 2)) ^ ε) ∧
      PoleBound (qZeta p) t (A * (D * (|t| + 2)) ^ ε) := by
  obtain ⟨U, η, hU, hη, hu⟩ := deriv_qLFunction_norm_small_power K hδ hδ' hε hε'
  obtain ⟨B, hB, hb⟩ := principal_upper p hε hε'
  let A := max 1 (max (U * 4 ^ ε) (B * 4 ^ ε))
  refine ⟨A, le_max_left _ _, ?_⟩
  intro D hD t
  have hD0 := zero_lt_one.trans_le hD
  have ha {W : ℝ} (hW : 0 < W) (hW' : W * 4 ^ ε ≤ A) {s : ℂ}
      (hn : ‖s‖ + 2 ≤ 4 * (|t| + 2)) :
      W * (D * (‖s‖ + 2)) ^ ε ≤ A * (D * (|t| + 2)) ^ ε := by
    refine (mul_le_mul_of_nonneg_left (sample_scale hD hε t hn) hW.le).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hW' (by positivity)
  constructor
  · intro ξ hξ hd s hs hn
    have h := hu ξ hξ hD hd s (by linarith only [hs, hη])
    have h' := ha hU ((le_max_left _ _).trans (le_max_right _ _)) hn
    exact ⟨h.1.trans h', h.2.trans h'⟩
  · intro s hs hn
    refine (hb s hs).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    refine le_trans ?_ (ha hB ((le_max_right _ _).trans (le_max_right _ _)) hn)
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
      (le_mul_of_one_le_left (by positivity) hD) hε.le) hB.le

private lemma three_four_one (p : ℕ) [Fact p.Prime]
    {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {p ^ 2} ℚ K]
    {ξ ξ₂ : Ideal (𝓞 K) →*₀ ℂ} (hξ : ∀ I, ‖ξ I‖ ≤ 1) (hξ₂ : ∀ I, ‖ξ₂ I‖ ≤ 1)
    (hsq : ∀ I, ξ I ≠ 0 → ξ₂ I = ξ I ^ 2) (t σ : ℝ) (hσ : 1 < σ) :
    1 ≤ ‖qZeta p (σ : ℂ)‖ ^ 3 * ‖qLFunction ξ ((σ : ℂ) + I * t)‖ ^ 4 *
      ‖LSeries (qDirCoeff ξ₂) ((σ : ℂ) + 2 * I * t)‖ := by
  rw [← LSeries_qRepCount_eq_qZeta K p (by simpa using hσ),
    qLFunction_eq_LSeries hξ (by simp; linarith only [hσ])]
  exact qLSeries_three_four_one hξ hξ₂ hsq hσ t

private lemma sample_one_le {D : ℝ} (hD : 1 ≤ D) (t : ℝ) : 1 ≤ D * (|t| + 2) :=
  one_le_mul_of_one_le_of_one_le hD (by linarith only [abs_nonneg t])

private lemma qLine_family (K : Type) [Field K] [NumberField K] [IsTotallyComplex K]
    [IsPrincipalIdealRing (𝓞 K)] (p : ℕ) [Fact p.Prime] [IsCyclotomicExtension {p ^ 2} ℚ K]
    {δ C ε : ℝ} {M : ℕ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) (hC : 1 ≤ C)
    (hray : RayBound K δ C M) (hε : 0 < ε) (hε' : ε ≤ 1) :
    ∃ A c : ℝ, 1 ≤ A ∧ 0 < c ∧ ∀ D ξ, LineReady (K := K) δ D ξ → ∀ t : ℝ,
      ∃ g : ℂ → ℂ, LineBounds (qLFunction ξ) g (qZeta p) t (A * (D * (|t| + 2)) ^ ε) ∧
      (c / (D * (|t| + 2)) ^ ε ≤ ‖qLFunction ξ 1‖ ∨
        ∀ s : ℂ, 1 < s.re → ‖s‖ + 2 ≤ 4 * (|t| + 2) →
          ‖g s‖ ≤ A * (D * (|t| + 2)) ^ ε) := by
  obtain ⟨A, hA, hup⟩ := qLine_upper_bounds K p hδ hδ' hε hε'
  obtain ⟨c, hc, hl⟩ := RealRay.qLFunction_quadratic_siegel K p hδ hδ' hC hray hε hε'
  refine ⟨A, c, hA, hc, ?_⟩
  intro D ξ h t
  have hD := h.one_le
  have hX := sample_one_le hD t
  have hXpos := zero_lt_one.trans_le hX
  have hApos := zero_lt_one.trans_le hA
  obtain ⟨hmode, hpr⟩ := hup D hD t
  have hdiff : ∀ s : ℂ, 1 ≤ s.re → DifferentiableAt ℂ (qLFunction ξ) s :=
    fun _ hs => qLFunction_differentiableAt hδ hδ' hD h.bound (by linarith only [hs, hδ])
  have hderiv : ∀ s : ℂ, 1 ≤ s.re → ‖s‖ + 2 ≤ 4 * (|t| + 2) →
      ‖deriv (qLFunction ξ) s‖ ≤ A * (D * (|t| + 2)) ^ ε :=
    fun s hs hn => (hmode ξ h.norm_le h.bound s hs hn).2
  rcases h.square with ⟨ξ₂, hξ₂, hsq, hb₂⟩ | ⟨r, hr, hsize, rfl⟩
  · have hsec : ∀ s : ℂ, 1 < s.re → ‖s‖ + 2 ≤ 4 * (|t| + 2) →
        ‖LSeries (qDirCoeff ξ₂) s‖ ≤ A * (D * (|t| + 2)) ^ ε := by
      intro s hs hn
      rw [← qLFunction_eq_LSeries hξ₂ hs]
      exact (hmode ξ₂ hξ₂ hb₂ s hs.le hn).1
    refine ⟨LSeries (qDirCoeff ξ₂), ⟨hdiff, hderiv, hpr, ?_,
      three_four_one p h.norm_le hξ₂ (fun I _ => hsq I) t⟩, Or.inr hsec⟩
    intro s hs hn
    exact (hsec s hs hn).trans (le_mul_of_one_le_right (by positivity)
      (le_add_of_nonneg_right (by positivity)))
  · have hsq : ∀ I, r.ξ I ≠ 0 → idealOne K I = r.ξ I ^ 2 := by
      intro I hI
      have hn : I ≠ 0 := fun he => hI (he ▸ map_zero _)
      rw [idealOne_apply hn]
      rcases r.values I with he | he | he
      · exact (hI he).elim
      · rw [he, one_pow]
      · rw [he, neg_sq, one_pow]
    refine ⟨qZeta p, ⟨hdiff, hderiv, hpr, hpr, ?_⟩, Or.inl ?_⟩
    · intro σ hσ
      have h3 := three_four_one p r.norm_le_one (norm_idealOne_le_one (K := K)) hsq t σ hσ
      rw [qDirCoeff_idealOne, LSeries_qRepCount_eq_qZeta K p (by simp; linarith only [hσ])] at h3
      exact h3
    · have hsize' := hsize.trans (le_mul_of_one_le_right (zero_lt_one.trans_le hD).le
        (by linarith only [abs_nonneg t] : 1 ≤ |t| + 2))
      rw [div_eq_mul_inv, ← Real.rpow_neg hXpos.le]
      exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos r.size_pos
        hsize' (neg_nonpos.mpr hε.le)) hc.le).trans (hl r hr)

/-- Lower bound on the vertical line through one. -/
lemma qLFunction_line_lower (K : Type) [Field K] [NumberField K] [IsTotallyComplex K]
    [IsPrincipalIdealRing (𝓞 K)] (p : ℕ) [Fact p.Prime] [IsCyclotomicExtension {p ^ 2} ℚ K]
    {δ C ε : ℝ} {M : ℕ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) (hC : 1 ≤ C)
    (hray : RayBound K δ C M) (hε : 0 < ε) (hε' : ε ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ D ξ, LineReady (K := K) δ D ξ → ∀ t : ℝ,
      c * (D * (|t| + 2)) ^ (-ε) ≤ ‖qLFunction ξ (1 + I * t)‖ := by
  obtain ⟨A, c, hA, hc, hb⟩ := qLine_family K p hδ hδ' hC hray (ε := ε / 9)
    (by positivity) (by linarith only [hε'])
  have hApos := zero_lt_one.trans_le hA
  refine ⟨min (c / 2) (1 / (256 * A ^ 6 * (A + A ^ 2 / c))), by positivity, ?_⟩
  intro D ξ h t
  obtain ⟨g, hg, hsi⟩ := hb D ξ h t
  have hX := sample_one_le h.one_le t
  have hXpos := zero_lt_one.trans_le hX
  have hp : 1 ≤ (D * (|t| + 2)) ^ (ε / 9) := Real.one_le_rpow hX (by positivity)
  have hl := qNonprincipal_line_lower_aux hc hA hp hg hsi
  have heq : ((D * (|t| + 2)) ^ (ε / 9)) ^ 9 = (D * (|t| + 2)) ^ ε := by
    rw [← Real.rpow_mul_natCast hXpos.le]
    congr 1; push_cast; ring
  rw [heq] at hl
  simpa only [Real.rpow_neg hXpos.le, div_eq_mul_inv] using hl

/-- Uniform lower bound on the closed strip from one to two. -/
theorem qLFunction_strip_lower (K : Type) [Field K] [NumberField K] [IsTotallyComplex K]
    [IsPrincipalIdealRing (𝓞 K)] (p : ℕ) [Fact p.Prime] [IsCyclotomicExtension {p ^ 2} ℚ K]
    {δ C ε : ℝ} {M : ℕ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) (hC : 1 ≤ C)
    (hray : RayBound K δ C M) (hε : 0 < ε) (hε' : ε ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ D ξ, LineReady (K := K) δ D ξ → ∀ σ t : ℝ, 1 ≤ σ → σ ≤ 2 →
      c * (D * (|t| + 2)) ^ (-ε) ≤ ‖qLFunction ξ ((σ : ℂ) + I * t)‖ := by
  obtain ⟨A, _, hA, _, hb⟩ := qLine_family K p hδ hδ' hC hray (ε := ε / 3)
    (by positivity) (by linarith only [hε'])
  obtain ⟨c, hc, hline⟩ := qLFunction_line_lower K p hδ hδ' hC hray (ε := ε / 3)
    (by positivity) (by linarith only [hε'])
  have hApos := zero_lt_one.trans_le hA
  refine ⟨c / (4 * A ^ 2), by positivity, ?_⟩
  intro D ξ h σ t hσ hσ'
  obtain ⟨g, hg, _⟩ := hb D ξ h t
  have hX := sample_one_le h.one_le t
  have hXpos := zero_lt_one.trans_le hX
  have hp : 1 ≤ (D * (|t| + 2)) ^ (ε / 3) := Real.one_le_rpow hX (by positivity)
  have hl : c / (D * (|t| + 2)) ^ (ε / 3) ≤ ‖qLFunction ξ (1 + I * t)‖ := by
    simpa only [Real.rpow_neg hXpos.le, div_eq_mul_inv] using hline D ξ h t
  have haux := qNonprincipal_strip_lower_aux hc hA hp (δ := σ - 1)
    (by linarith only [hσ]) (by linarith only [hσ']) hg hl
  have heq : ((D * (|t| + 2)) ^ (ε / 3)) ^ 3 = (D * (|t| + 2)) ^ ε := by
    rw [← Real.rpow_mul_natCast hXpos.le]
    congr 1; push_cast; ring
  have hs : (1 : ℂ) + ((σ - 1 : ℝ) : ℂ) + I * t = (σ : ℂ) + I * t := by push_cast; ring
  rw [heq, hs] at haux
  simpa only [Real.rpow_neg hXpos.le, div_eq_mul_inv] using haux

end CMGoldNine
end
