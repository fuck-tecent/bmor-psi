import Conjectures.Goldbach.RedBGouRatiosTruePrimePairFloor.MellinAux5

/-!
Helpers for the MELLIN family, part 6: the special case (3.13) of the first Barnes lemma.

With `P(s) = Γ(s) Γ(1-s) Γ(s-z) Γ(1+z-s)` (which has period 1) and
`Q(s) = s Γ(s) Γ(2-s) Γ(s-z) Γ(2+z-s)` (holomorphic on `1/2+η ≤ Re s ≤ 3/2+η`), one has
`s P(s) = Q(s)/((s-1)(s-1-z)) = (Q(s)/z) (1/(s-1-z) - 1/(s-1))`, so two applications of
`vertical_shift_pole` give `∫ (s+1) P(s) - ∫ s P(s) = 2π (Q(1+z) - Q(1))/z = 2π Γ(1+z) Γ(1-z)`.
-/

namespace GouB2

open MeasureTheory Set Filter

theorem zl_re (η w : ℝ) : (zl η w).re = 2 * η := by simp [zl]

/-- `Q(s) = s Γ(s) Γ(2-s) Γ(s-z) Γ(2+z-s)`. -/
noncomputable def mel_Q (z s : ℂ) : ℂ :=
  s * Complex.Gamma s * Complex.Gamma (2 - s) * Complex.Gamma (s - z) * Complex.Gamma (2 + z - s)

/-- `P(s) = Γ(s) Γ(1-s) Γ(s-z) Γ(1+z-s)`. -/
noncomputable def mel_P (z s : ℂ) : ℂ :=
  Complex.Gamma s * Complex.Gamma (1 - s) * (Complex.Gamma (s - z) * Complex.Gamma (1 + z - s))

theorem mel_Q_differentiableAt (η : ℝ) (hη : 0 < η) (hη' : η < 1 / 4) (z : ℂ)
    (hz : z.re = 2 * η) {s : ℂ} (h1 : 1 / 2 + η ≤ s.re) (h2 : s.re ≤ 3 / 2 + η) :
    DifferentiableAt ℂ (mel_Q z) s := by
  have r2 : 0 < (2 - s).re := by
    rw [Complex.sub_re, Complex.re_ofNat]
    linarith
  have r3 : 0 < (s - z).re := by
    rw [Complex.sub_re, hz]
    linarith
  have r4 : 0 < (2 + z - s).re := by
    rw [Complex.sub_re, Complex.add_re, Complex.re_ofNat, hz]
    linarith
  have d1 : DifferentiableAt ℂ Complex.Gamma s := mel_gamma_differentiableAt (by linarith)
  have d2 : DifferentiableAt ℂ (fun u : ℂ => Complex.Gamma (2 - u)) s :=
    (mel_gamma_differentiableAt r2).comp s (differentiableAt_id.const_sub 2)
  have d3 : DifferentiableAt ℂ (fun u : ℂ => Complex.Gamma (u - z)) s :=
    (mel_gamma_differentiableAt r3).comp s (differentiableAt_id.sub_const z)
  have d4 : DifferentiableAt ℂ (fun u : ℂ => Complex.Gamma (2 + z - u)) s :=
    (mel_gamma_differentiableAt r4).comp s (differentiableAt_id.const_sub (2 + z))
  unfold mel_Q
  exact (((differentiableAt_id.mul d1).mul d2).mul d3).mul d4

theorem mel_Q_bound (η : ℝ) (hη : 0 < η) (hη' : η < 1 / 4) (z : ℂ) (hz : z.re = 2 * η) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 1 / 2 + η ≤ s.re → s.re ≤ 3 / 2 + η →
      ‖mel_Q z s‖ ≤ C * ((1 + |s.im|) ^ 5 * Real.exp (-(Real.pi * |s.im|))) := by
  obtain ⟨C, hC, hg⟩ := mel_gamma_strip (1 / 4) 2 (by norm_num) (by norm_num)
  obtain ⟨K₀, hK₀, hk⟩ := mel_exp_poly (Real.pi / 2) (by positivity) 2
  refine ⟨2 * C ^ 4 * K₀ ^ 2, by positivity, fun s h1 h2 => ?_⟩
  have ht : 0 ≤ |s.im| := abs_nonneg _
  have g1 := hg s (by linarith) (by linarith)
  have g2 := hg (2 - s) (by rw [Complex.sub_re, Complex.re_ofNat]; linarith)
    (by rw [Complex.sub_re, Complex.re_ofNat]; linarith)
  rw [Complex.sub_im, Complex.im_ofNat, zero_sub, abs_neg] at g2
  have g3 := hg (s - z) (by rw [Complex.sub_re, hz]; linarith) (by rw [Complex.sub_re, hz]; linarith)
  have g4 := hg (2 + z - s)
    (by rw [Complex.sub_re, Complex.add_re, Complex.re_ofNat, hz]; linarith)
    (by rw [Complex.sub_re, Complex.add_re, Complex.re_ofNat, hz]; linarith)
  have b3 : ‖Complex.Gamma (s - z)‖ ≤ C * K₀ := by
    have h := hk |(s - z).im| (abs_nonneg _)
    rw [neg_mul] at g3
    calc ‖Complex.Gamma (s - z)‖
        ≤ C * (1 + |(s - z).im|) ^ 2 * Real.exp (-(Real.pi / 2 * |(s - z).im|)) := g3
      _ = C * ((1 + |(s - z).im|) ^ 2 * Real.exp (-(Real.pi / 2 * |(s - z).im|))) := by ring
      _ ≤ C * K₀ := mul_le_mul_of_nonneg_left h hC.le
  have b4 : ‖Complex.Gamma (2 + z - s)‖ ≤ C * K₀ := by
    have h := hk |(2 + z - s).im| (abs_nonneg _)
    rw [neg_mul] at g4
    calc ‖Complex.Gamma (2 + z - s)‖
        ≤ C * (1 + |(2 + z - s).im|) ^ 2 * Real.exp (-(Real.pi / 2 * |(2 + z - s).im|)) := g4
      _ = C * ((1 + |(2 + z - s).im|) ^ 2 *
            Real.exp (-(Real.pi / 2 * |(2 + z - s).im|))) := by ring
      _ ≤ C * K₀ := mul_le_mul_of_nonneg_left h hC.le
  have b0 : ‖s‖ ≤ 2 * (1 + |s.im|) := by
    have h := Complex.norm_le_abs_re_add_abs_im s
    have h3 : |s.re| ≤ 2 := by
      rw [abs_le]
      constructor <;> linarith
    linarith
  have hsplit : Real.exp (-(Real.pi * |s.im|)) =
      Real.exp (-(Real.pi / 2) * |s.im|) * Real.exp (-(Real.pi / 2) * |s.im|) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hE : 0 ≤ Real.exp (-(Real.pi / 2) * |s.im|) := (Real.exp_pos _).le
  unfold mel_Q
  rw [norm_mul, norm_mul, norm_mul, norm_mul, hsplit]
  calc ‖s‖ * ‖Complex.Gamma s‖ * ‖Complex.Gamma (2 - s)‖ * ‖Complex.Gamma (s - z)‖ *
        ‖Complex.Gamma (2 + z - s)‖
      ≤ (2 * (1 + |s.im|)) * (C * (1 + |s.im|) ^ 2 * Real.exp (-(Real.pi / 2) * |s.im|)) *
          (C * (1 + |s.im|) ^ 2 * Real.exp (-(Real.pi / 2) * |s.im|)) * (C * K₀) * (C * K₀) :=
        mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul b0 g1 (norm_nonneg _) (by positivity)) g2
          (norm_nonneg _) (by positivity)) b3 (norm_nonneg _) (by positivity)) b4 (norm_nonneg _)
          (by positivity)
    _ = 2 * C ^ 4 * K₀ ^ 2 * ((1 + |s.im|) ^ 5 *
          (Real.exp (-(Real.pi / 2) * |s.im|) * Real.exp (-(Real.pi / 2) * |s.im|))) := by ring

set_option maxHeartbeats 1000000 in
theorem barnes_special_aux (η : ℝ) (hη : 0 < η) (hη' : η < 1 / 4) (w : ℝ) :
    ∫ x : ℝ, Complex.Gamma (sg η x) * Complex.Gamma (1 - sg η x) *
        (Complex.Gamma (sg η x - zl η w) * Complex.Gamma (1 + zl η w - sg η x)) =
      2 * (Real.pi : ℂ) * (Complex.Gamma (1 + zl η w) * Complex.Gamma (1 - zl η w)) := by
  obtain ⟨z, hzdef⟩ : ∃ z : ℂ, z = zl η w := ⟨_, rfl⟩
  rw [← hzdef]
  have hzre : z.re = 2 * η := by rw [hzdef, zl_re]
  have hz0 : z ≠ 0 := by
    intro h
    rw [h, Complex.zero_re] at hzre
    linarith
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  obtain ⟨C₀, hC₀, hQb⟩ := mel_Q_bound η hη hη' z hzre
  obtain ⟨K, hK, hKb⟩ := mel_exp_poly Real.pi Real.pi_pos 6
  obtain ⟨G, hG⟩ : ∃ G : ℂ → ℂ, G = fun s => mel_Q z s / z := ⟨_, rfl⟩
  have hGa : ∀ s, G s = mel_Q z s / z := by
    intro s
    rw [hG]
  have hGd : ∀ s : ℂ, 1 / 2 + η ≤ s.re → s.re ≤ 3 / 2 + η → DifferentiableAt ℂ G s := by
    intro s h1 h2
    rw [hG]
    exact (mel_Q_differentiableAt η hη hη' z hzre h1 h2).div_const z
  have hGb0 : ∀ s : ℂ, 1 / 2 + η ≤ s.re → s.re ≤ 3 / 2 + η →
      ‖G s‖ ≤ C₀ / ‖z‖ * ((1 + |s.im|) ^ 5 * Real.exp (-(Real.pi * |s.im|))) := by
    intro s h1 h2
    rw [hGa, norm_div, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (hQb s h1 h2) (norm_nonneg z)
  have hGb : ∀ s : ℂ, 1 / 2 + η ≤ s.re → s.re ≤ 3 / 2 + η →
      ‖G s‖ ≤ C₀ / ‖z‖ * K / (1 + |s.im|) := by
    intro s h1 h2
    have hpos : 0 < 1 + |s.im| := by positivity
    rw [le_div_iff₀ hpos]
    calc ‖G s‖ * (1 + |s.im|)
        ≤ C₀ / ‖z‖ * ((1 + |s.im|) ^ 5 * Real.exp (-(Real.pi * |s.im|))) * (1 + |s.im|) :=
          mul_le_mul_of_nonneg_right (hGb0 s h1 h2) hpos.le
      _ = C₀ / ‖z‖ * ((1 + |s.im|) ^ 6 * Real.exp (-(Real.pi * |s.im|))) := by ring
      _ ≤ C₀ / ‖z‖ * K := mul_le_mul_of_nonneg_left (hKb |s.im| (abs_nonneg _)) (by positivity)
  have key1 := vertical_shift_pole G (1 + z) (1 / 2 + η) (3 / 2 + η) (C₀ / ‖z‖ * K)
    (by rw [Complex.add_re, Complex.one_re, hzre]; linarith)
    (by rw [Complex.add_re, Complex.one_re, hzre]; linarith) hGd hGb
  have key2 := vertical_shift_pole G 1 (1 / 2 + η) (3 / 2 + η) (C₀ / ‖z‖ * K)
    (by rw [Complex.one_re]; linarith) (by rw [Complex.one_re]; linarith) hGd hGb
  -- integrability of the four line integrands
  have hint : ∀ (σ : ℝ) (p : ℂ), 1 / 2 + η ≤ σ → σ ≤ 3 / 2 + η → 1 / 4 ≤ |σ - p.re| →
      Integrable (fun y : ℝ => G (vln σ y) / (vln σ y - p)) := by
    intro σ p h1 h2 hd
    have hden : ∀ y : ℝ, 1 / 4 ≤ ‖vln σ y - p‖ := by
      intro y
      have h := Complex.abs_re_le_norm (vln σ y - p)
      rw [Complex.sub_re, vln_re] at h
      linarith
    have hne : ∀ y : ℝ, vln σ y - p ≠ 0 := by
      intro y h
      have h3 := hden y
      rw [h, norm_zero] at h3
      linarith
    have hGc : Continuous (fun y : ℝ => G (vln σ y)) :=
      continuous_iff_continuousAt.mpr fun y =>
        ((hGd (vln σ y) (by rw [vln_re]; exact h1) (by rw [vln_re]; exact h2)).continuousAt).comp_of_eq
          (continuous_vln σ).continuousAt rfl
    have hc : Continuous (fun y : ℝ => G (vln σ y) / (vln σ y - p)) :=
      hGc.div₀ ((continuous_vln σ).sub continuous_const) hne
    refine ((mel_g_integrable 5 Real.pi Real.pi_pos).const_mul (4 * (C₀ / ‖z‖))).mono'
      hc.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    have hb := hGb0 (vln σ y) (by rw [vln_re]; exact h1) (by rw [vln_re]; exact h2)
    rw [vln_im] at hb
    have h3 := hden y
    rw [norm_div, div_le_iff₀ (by linarith)]
    have hB : 0 ≤ C₀ / ‖z‖ * ((1 + |y|) ^ 5 * Real.exp (-(Real.pi * |y|))) := by positivity
    nlinarith [mul_nonneg hB (sub_nonneg.mpr h3)]
  have hA₂ := hint (3 / 2 + η) (1 + z) (by linarith) le_rfl (by
    rw [Complex.add_re, Complex.one_re, hzre, abs_of_nonneg (by linarith)]
    linarith)
  have hB₂ := hint (3 / 2 + η) 1 (by linarith) le_rfl (by
    rw [Complex.one_re, abs_of_nonneg (by linarith)]
    linarith)
  have hA₁ := hint (1 / 2 + η) (1 + z) le_rfl (by linarith) (by
    rw [Complex.add_re, Complex.one_re, hzre, abs_of_nonpos (by linarith)]
    linarith)
  have hB₁ := hint (1 / 2 + η) 1 le_rfl (by linarith) (by
    rw [Complex.one_re, abs_of_nonpos (by linarith)]
    linarith)
  -- the integrands on the two lines in terms of `P`
  have hs : ∀ y : ℝ, sg η y ≠ 0 ∧ sg η y - z ≠ 0 ∧ sg η y - 1 ≠ 0 ∧ sg η y - (1 + z) ≠ 0 := by
    intro y
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h
      have h' := congrArg Complex.re h
      rw [sg_re, Complex.zero_re] at h'
      linarith
    · intro h
      have h' := congrArg Complex.re h
      rw [Complex.sub_re, sg_re, hzre, Complex.zero_re] at h'
      linarith
    · intro h
      have h' := congrArg Complex.re h
      rw [Complex.sub_re, sg_re, Complex.one_re, Complex.zero_re] at h'
      linarith
    · intro h
      have h' := congrArg Complex.re h
      rw [Complex.sub_re, sg_re, Complex.add_re, Complex.one_re, hzre, Complex.zero_re] at h'
      linarith
  have hid₂ : ∀ y : ℝ, G (vln (3 / 2 + η) y) / (vln (3 / 2 + η) y - (1 + z)) -
      G (vln (3 / 2 + η) y) / (vln (3 / 2 + η) y - 1) = (sg η y + 1) * mel_P z (sg η y) := by
    intro y
    obtain ⟨h0, hsz, -, -⟩ := hs y
    have hv : vln (3 / 2 + η) y = sg η y + 1 := by
      unfold vln sg
      push_cast
      ring
    obtain ⟨s, hsdef⟩ : ∃ s : ℂ, s = sg η y := ⟨_, rfl⟩
    rw [hv, ← hsdef]
    rw [← hsdef] at h0 hsz
    have e1 := Complex.Gamma_add_one s h0
    have e3 := Complex.Gamma_add_one (s - z) hsz
    have hQ : mel_Q z (s + 1) = (s + 1) * s * (s - z) * mel_P z s := by
      unfold mel_Q mel_P
      have r1 : 2 - (s + 1) = 1 - s := by ring
      have r2 : s + 1 - z = s - z + 1 := by ring
      have r3 : 2 + z - (s + 1) = 1 + z - s := by ring
      rw [r1, r2, r3, e1, e3]
      ring
    have d1 : s + 1 - (1 + z) = s - z := by ring
    have d2 : s + 1 - 1 = s := by ring
    rw [hGa, hQ, d1, d2]
    field_simp
    ring
  have hid₁ : ∀ y : ℝ, G (vln (1 / 2 + η) y) / (vln (1 / 2 + η) y - (1 + z)) -
      G (vln (1 / 2 + η) y) / (vln (1 / 2 + η) y - 1) = sg η y * mel_P z (sg η y) := by
    intro y
    obtain ⟨-, -, hs1, hs1z⟩ := hs y
    have hv : vln (1 / 2 + η) y = sg η y := rfl
    obtain ⟨s, hsdef⟩ : ∃ s : ℂ, s = sg η y := ⟨_, rfl⟩
    rw [hv, ← hsdef]
    rw [← hsdef] at hs1 hs1z
    have n1 : 1 - s ≠ 0 := by
      intro h
      apply hs1
      rw [← neg_sub, h, neg_zero]
    have n2 : 1 + z - s ≠ 0 := by
      intro h
      apply hs1z
      rw [← neg_sub, h, neg_zero]
    have e1 := Complex.Gamma_add_one (1 - s) n1
    have e3 := Complex.Gamma_add_one (1 + z - s) n2
    have hQ : mel_Q z s = s * (s - 1) * (s - (1 + z)) * mel_P z s := by
      unfold mel_Q mel_P
      have r1 : 2 - s = 1 - s + 1 := by ring
      have r2 : 2 + z - s = 1 + z - s + 1 := by ring
      rw [r1, r2, e1, e3]
      ring
    rw [hGa, hQ]
    field_simp
    ring
  have hI₂int : Integrable (fun y : ℝ => (sg η y + 1) * mel_P z (sg η y)) :=
    (hA₂.sub hB₂).congr (Eventually.of_forall hid₂)
  have hI₁int : Integrable (fun y : ℝ => sg η y * mel_P z (sg η y)) :=
    (hA₁.sub hB₁).congr (Eventually.of_forall hid₁)
  have hI₂ : (∫ y : ℝ, (sg η y + 1) * mel_P z (sg η y)) =
      (∫ y : ℝ, G (vln (3 / 2 + η) y) / (vln (3 / 2 + η) y - (1 + z))) -
        ∫ y : ℝ, G (vln (3 / 2 + η) y) / (vln (3 / 2 + η) y - 1) := by
    rw [← integral_sub hA₂ hB₂]
    exact integral_congr_ae (Eventually.of_forall fun y => (hid₂ y).symm)
  have hI₁ : (∫ y : ℝ, sg η y * mel_P z (sg η y)) =
      (∫ y : ℝ, G (vln (1 / 2 + η) y) / (vln (1 / 2 + η) y - (1 + z))) -
        ∫ y : ℝ, G (vln (1 / 2 + η) y) / (vln (1 / 2 + η) y - 1) := by
    rw [← integral_sub hA₁ hB₁]
    exact integral_congr_ae (Eventually.of_forall fun y => (hid₁ y).symm)
  have hP : (∫ y : ℝ, mel_P z (sg η y)) =
      (∫ y : ℝ, (sg η y + 1) * mel_P z (sg η y)) - ∫ y : ℝ, sg η y * mel_P z (sg η y) := by
    rw [← integral_sub hI₂int hI₁int]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only
    ring
  have hQ1 : mel_Q z 1 = Complex.Gamma (1 + z) * Complex.Gamma (1 - z) := by
    unfold mel_Q
    have r1 : (2 : ℂ) - 1 = 1 := by ring
    have r2 : 2 + z - 1 = 1 + z := by ring
    rw [r1, r2, Complex.Gamma_one]
    ring
  have hQ2 : mel_Q z (1 + z) = (1 + z) * (Complex.Gamma (1 + z) * Complex.Gamma (1 - z)) := by
    unfold mel_Q
    have r1 : 2 - (1 + z) = 1 - z := by ring
    have r2 : 1 + z - z = 1 := by ring
    have r3 : 2 + z - (1 + z) = 1 := by ring
    rw [r1, r2, r3, Complex.Gamma_one]
    ring
  have key1' : (∫ y : ℝ, G (vln (3 / 2 + η) y) / (vln (3 / 2 + η) y - (1 + z))) -
      (∫ y : ℝ, G (vln (1 / 2 + η) y) / (vln (1 / 2 + η) y - (1 + z))) =
        2 * (Real.pi : ℂ) * G (1 + z) := key1
  have key2' : (∫ y : ℝ, G (vln (3 / 2 + η) y) / (vln (3 / 2 + η) y - 1)) -
      (∫ y : ℝ, G (vln (1 / 2 + η) y) / (vln (1 / 2 + η) y - 1)) =
        2 * (Real.pi : ℂ) * G 1 := key2
  show (∫ x : ℝ, mel_P z (sg η x)) = _
  rw [hP, hI₂, hI₁]
  have hfin : 2 * (Real.pi : ℂ) * G (1 + z) - 2 * (Real.pi : ℂ) * G 1 =
      2 * (Real.pi : ℂ) * (Complex.Gamma (1 + z) * Complex.Gamma (1 - z)) := by
    rw [hGa, hGa, hQ1, hQ2]
    field_simp
    ring
  rw [← hfin, ← key1', ← key2']
  ring

end GouB2
