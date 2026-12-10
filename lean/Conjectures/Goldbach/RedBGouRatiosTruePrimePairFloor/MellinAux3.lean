import Conjectures.Goldbach.RedBGouRatiosTruePrimePairFloor.MellinAux2

/-!
Helpers for the MELLIN family, part 3: the shift of the line of integration from `Re s = 2` to
`Re s = 1/2 + η` across the possible pole at `s = 1` (`Psi_mellin`).
-/

namespace GouB2

open MeasureTheory Set Filter

theorem mel_zeta_ne_zero (hGRH : GRH) {w : ℂ} (hw : 1 / 2 < w.re) : riemannZeta w ≠ 0 := by
  rcases le_or_gt 1 w.re with h | h
  · exact riemannZeta_ne_zero_of_one_le_re h
  · intro h0
    have h1 := hGRH 1 (1 : DirichletCharacter ℂ 1) w (by linarith) h
      (by rw [DirichletCharacter.LFunction_modOne_eq]; exact h0)
    linarith

/-- `(z-1) L'/L(z,χ)` with the removable singularity at `z = 1` (for `q = 1`) filled in. -/
noncomputable def mel_H {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ) : ℂ :=
  (z - 1) * (deriv (Lreg χ) z / Lreg χ z) - (if q = 1 then 1 else 0)

theorem mel_H_differentiableAt (hGRH : GRH) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : q ≠ 1 → χ ≠ 1) {z : ℂ} (hz : 1 / 2 < z.re) : DifferentiableAt ℂ (mel_H χ) z := by
  have hd := differentiable_Lreg χ hχ
  have hd' : DifferentiableAt ℂ (deriv (Lreg χ)) z := (hd.analyticAt z).deriv.differentiableAt
  have h1 : DifferentiableAt ℂ (fun w : ℂ => w - 1) z := differentiableAt_id.sub_const 1
  have h2 : DifferentiableAt ℂ (fun w : ℂ => deriv (Lreg χ) w / Lreg χ w) z :=
    hd'.div (hd z) (Lreg_ne_zero hGRH χ hχ hz)
  unfold mel_H
  exact (h1.mul h2).sub_const _

theorem mel_H_eq (hGRH : GRH) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {z : ℂ}
    (hz : 1 / 2 < z.re) (h1 : z ≠ 1) : mel_H χ z = (z - 1) * LD χ z := by
  unfold mel_H
  by_cases hq : q = 1
  · subst hq
    have hs1' : z - 1 ≠ 0 := sub_ne_zero.mpr h1
    have hζ : riemannZeta z ≠ 0 := mel_zeta_ne_zero hGRH hz
    have hLD : LD χ z = deriv Z1 z / Z1 z - 1 / (z - 1) := by
      unfold LD
      rw [DirichletCharacter.LFunction_modOne_eq, Z1_of_ne_one h1,
        deriv_Z1 h1, eq_sub_iff_add_eq, div_add_div _ _ hζ hs1',
        div_eq_div_iff (mul_ne_zero hζ hs1') (mul_ne_zero hs1' hζ)]
      ring
    rw [hLD, Lreg_of_eq χ rfl, ite_eq_left rfl]
    field_simp
  · rw [Lreg_of_ne χ hq, ite_eq_right hq, sub_zero]
    rfl

theorem mel_LD_eq (hGRH : GRH) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {z : ℂ}
    (hz : 1 / 2 < z.re) (h1 : z ≠ 1) : LD χ z = mel_H χ z / (z - 1) := by
  rw [mel_H_eq hGRH χ hz h1, mul_div_cancel_left₀ _ (sub_ne_zero.mpr h1)]

theorem mel_H_one {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    mel_H χ 1 = -(if q = 1 then 1 else 0) := by
  unfold mel_H
  rw [sub_self, zero_mul, zero_sub]

theorem mel_H_bound (hGRH : GRH) (η : ℝ) (hη : 0 < η) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, 1 / 2 + η ≤ z.re → z.re ≤ 2 →
      ‖mel_H χ z‖ ≤ C * (1 + |z.im|) ^ 2 := by
  have hχ1 := primitive_ne_one χ hχ
  obtain ⟨C₁, hC₁, hL⟩ := logDeriv_LFunction_bound hGRH η hη
  have hcont : ContinuousOn (mel_H χ) (Metric.closedBall (1 : ℂ) (1 / 4)) := by
    intro w hw
    have hre : 1 / 2 < w.re := by
      rw [Metric.mem_closedBall, dist_eq_norm] at hw
      have h1 := Complex.abs_re_le_norm (w - 1)
      rw [Complex.sub_re, Complex.one_re] at h1
      have h2 := neg_abs_le (w.re - 1)
      linarith
    exact (mel_H_differentiableAt hGRH χ hχ1 hre).continuousAt.continuousWithinAt
  obtain ⟨C₂, hC₂⟩ := (isCompact_closedBall (1 : ℂ) (1 / 4)).exists_bound_of_continuousOn hcont
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hP : 0 ≤ C₁ * (q : ℝ) := mul_nonneg hC₁.le hq0
  refine ⟨2 * (C₁ * (q : ℝ)) + |C₂| + 1, by positivity, fun z hz1 hz2 => ?_⟩
  have ht : 0 ≤ |z.im| := abs_nonneg _
  have h1t : (1 : ℝ) ≤ (1 + |z.im|) ^ 2 := by nlinarith
  by_cases hfar : 1 / 4 ≤ ‖z - 1‖
  · have hz1' : z ≠ 1 := by
      intro h
      rw [h, sub_self, norm_zero] at hfar
      linarith
    rw [mel_H_eq hGRH χ (by linarith) hz1', norm_mul]
    have hLD := hL q χ hχ z hz1 (Or.inr hfar)
    have hlog : Real.log ((q : ℝ) * (2 + |z.im|)) ≤ (q : ℝ) * (2 + |z.im|) :=
      Real.log_le_self (by positivity)
    have hn : ‖z - 1‖ ≤ 1 + |z.im| := by
      have h := Complex.norm_le_abs_re_add_abs_im (z - 1)
      rw [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero] at h
      have h2 : |z.re - 1| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith
      linarith
    have hLD2 : ‖LD χ z‖ ≤ C₁ * ((q : ℝ) * (2 + |z.im|)) :=
      hLD.trans (mul_le_mul_of_nonneg_left hlog hC₁.le)
    calc ‖z - 1‖ * ‖LD χ z‖ ≤ (1 + |z.im|) * (C₁ * ((q : ℝ) * (2 + |z.im|))) :=
          mul_le_mul hn hLD2 (norm_nonneg _) (by positivity)
      _ ≤ 2 * (C₁ * (q : ℝ)) * (1 + |z.im|) ^ 2 := by
          nlinarith [mul_nonneg (mul_nonneg hP (by linarith : (0 : ℝ) ≤ 1 + |z.im|)) ht]
      _ ≤ (2 * (C₁ * (q : ℝ)) + |C₂| + 1) * (1 + |z.im|) ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith [abs_nonneg C₂]) (by positivity)
  · rw [not_le] at hfar
    have h := hC₂ z (by rw [Metric.mem_closedBall, dist_eq_norm]; exact hfar.le)
    calc ‖mel_H χ z‖ ≤ C₂ := h
      _ ≤ |C₂| := le_abs_self _
      _ ≤ (2 * (C₁ * (q : ℝ)) + |C₂| + 1) * 1 := by linarith
      _ ≤ (2 * (C₁ * (q : ℝ)) + |C₂| + 1) * (1 + |z.im|) ^ 2 :=
          mul_le_mul_of_nonneg_left h1t (by positivity)

/-- Strip bound for `Γ(z) δ^(-z) (z-1) L'/L(z,χ)`, with the dependence on `δ` explicit. -/
theorem mel_GH_bound (hGRH : GRH) (η : ℝ) (hη : 0 < η) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) :
    ∃ C : ℝ, 0 < C ∧ ∀ (δ : ℂ), 0 < δ.re → ∀ z : ℂ, 1 / 2 + η ≤ z.re → z.re ≤ 2 →
      ‖mel_gk δ z * mel_H χ z‖ ≤ C * ‖δ‖ ^ (-z.re) *
        ((1 + |z.im|) ^ 4 * Real.exp (-((Real.pi / 2 - |Complex.arg δ|) * |z.im|))) := by
  obtain ⟨C₁, hC₁, hg⟩ := mel_gk_bound (1 / 2 + η) 2 (by linarith) (by norm_num)
  obtain ⟨C₂, hC₂, hH⟩ := mel_H_bound hGRH η hη χ hχ
  refine ⟨C₁ * C₂, by positivity, fun δ hδ z hz1 hz2 => ?_⟩
  have h1 := hg δ hδ z hz1 hz2
  have h2 := hH z hz1 hz2
  have hpos : 0 ≤ ‖δ‖ ^ (-z.re) := Real.rpow_nonneg (norm_nonneg _) _
  rw [norm_mul]
  calc ‖mel_gk δ z‖ * ‖mel_H χ z‖
      ≤ (C₁ * ‖δ‖ ^ (-z.re) * ((1 + |z.im|) ^ 2 *
          Real.exp (-((Real.pi / 2 - |Complex.arg δ|) * |z.im|)))) * (C₂ * (1 + |z.im|) ^ 2) :=
        mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    _ = C₁ * C₂ * ‖δ‖ ^ (-z.re) * ((1 + |z.im|) ^ 4 *
          Real.exp (-((Real.pi / 2 - |Complex.arg δ|) * |z.im|))) := by ring

theorem mel_sg_sub_one (η : ℝ) (hη' : η < 1 / 4) (y : ℝ) :
    sg η y ≠ 1 ∧ 1 / 4 ≤ ‖sg η y - 1‖ := by
  have h1 := Complex.abs_re_le_norm (sg η y - 1)
  rw [Complex.sub_re, Complex.one_re, sg_re] at h1
  have h2 := neg_abs_le (1 / 2 + η - 1)
  have h3 : 1 / 4 ≤ ‖sg η y - 1‖ := by linarith
  refine ⟨?_, h3⟩
  intro h
  rw [h, sub_self, norm_zero] at h3
  linarith

/-- Bound on the line `Re s = 1/2 + η`, uniform in `δ`. -/
theorem mel_line_bound (hGRH : GRH) (η : ℝ) (hη : 0 < η) (hη' : η < 1 / 4) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) :
    ∃ C : ℝ, 0 < C ∧ ∀ (δ : ℂ), 0 < δ.re → ∀ y : ℝ,
      ‖mel_gk δ (sg η y) * LD χ (sg η y)‖ ≤ C * ‖δ‖ ^ (-(1 / 2 + η)) *
        ((1 + |y|) ^ 4 * Real.exp (-((Real.pi / 2 - |Complex.arg δ|) * |y|))) := by
  obtain ⟨C, hC, hb⟩ := mel_GH_bound hGRH η hη χ hχ
  refine ⟨4 * C, by positivity, fun δ hδ y => ?_⟩
  obtain ⟨hne, hfar⟩ := mel_sg_sub_one η hη' y
  have h1 := hb δ hδ (sg η y) (by rw [sg_re]) (by rw [sg_re]; linarith)
  rw [sg_re, sg_im] at h1
  rw [mel_LD_eq hGRH χ (by rw [sg_re]; linarith) hne, ← mul_div_assoc, norm_div]
  have hpos : 0 ≤ ‖δ‖ ^ (-(1 / 2 + η)) := Real.rpow_nonneg (norm_nonneg _) _
  have hB : 0 ≤ C * ‖δ‖ ^ (-(1 / 2 + η)) *
      ((1 + |y|) ^ 4 * Real.exp (-((Real.pi / 2 - |Complex.arg δ|) * |y|))) := by positivity
  rw [div_le_iff₀ (by linarith)]
  nlinarith

theorem mel_line_continuous (hGRH : GRH) (η : ℝ) (hη : 0 < η) (hη' : η < 1 / 4) {q : ℕ}
    [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) :
    Continuous (fun y : ℝ => LD χ (sg η y)) := by
  have hχ1 := primitive_ne_one χ hχ
  have hsg : Continuous (fun y : ℝ => sg η y) := continuous_vln (1 / 2 + η)
  have hH : Continuous (fun y : ℝ => mel_H χ (sg η y)) := by
    refine continuous_iff_continuousAt.mpr fun y => ?_
    exact ((mel_H_differentiableAt hGRH χ hχ1 (z := sg η y)
      (by rw [sg_re]; linarith)).continuousAt).comp_of_eq hsg.continuousAt rfl
  have heq : (fun y : ℝ => LD χ (sg η y)) = fun y : ℝ => mel_H χ (sg η y) / (sg η y - 1) := by
    funext y
    exact mel_LD_eq hGRH χ (by rw [sg_re]; linarith) (mel_sg_sub_one η hη' y).1
  rw [heq]
  exact hH.div₀ (hsg.sub continuous_const)
    (fun y => sub_ne_zero.mpr (mel_sg_sub_one η hη' y).1)

theorem mel_line_integrable (hGRH : GRH) (η : ℝ) (hη : 0 < η) (hη' : η < 1 / 4) {q : ℕ}
    [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (δ : ℂ) (hδ : 0 < δ.re) :
    Integrable (fun y : ℝ => mel_gk δ (sg η y) * LD χ (sg η y)) := by
  obtain ⟨C, hC, hb⟩ := mel_line_bound hGRH η hη hη' χ hχ
  have ha : 0 < Real.pi / 2 - |Complex.arg δ| := by linarith [mel_abs_arg_lt hδ]
  have hc : Continuous (fun y : ℝ => mel_gk δ (sg η y) * LD χ (sg η y)) :=
    (mel_gk_continuous (1 / 2 + η) (by linarith) δ (mel_re_pos_ne_zero hδ)).mul
      (mel_line_continuous hGRH η hη hη' χ hχ)
  exact ((mel_g_integrable 4 _ ha).const_mul (C * ‖δ‖ ^ (-(1 / 2 + η)))).mono'
    hc.aestronglyMeasurable (Eventually.of_forall fun y => hb δ hδ y)

theorem Psi_mellin_aux (hGRH : GRH) (η : ℝ) (hη : 0 < η) (hη' : η < 1 / 4) (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (δ : ℂ) (hδ : 0 < δ.re) :
    MeasureTheory.Integrable
        (fun y : ℝ => Complex.Gamma (sg η y) * δ ^ (-(sg η y)) * LD χ (sg η y)) ∧
      Psi χ δ = (if q = 1 then 1 / δ else 0) -
        (1 / (2 * (Real.pi : ℂ))) *
          ∫ y : ℝ, Complex.Gamma (sg η y) * δ ^ (-(sg η y)) * LD χ (sg η y) := by
  have hχ1 := primitive_ne_one χ hχ
  have hδ0 : δ ≠ 0 := mel_re_pos_ne_zero hδ
  have hint := mel_line_integrable hGRH η hη hη' χ hχ δ hδ
  refine ⟨hint, ?_⟩
  have ha : 0 < Real.pi / 2 - |Complex.arg δ| := by linarith [mel_abs_arg_lt hδ]
  obtain ⟨C, hC, hb⟩ := mel_GH_bound hGRH η hη χ hχ
  obtain ⟨K, hK, hKb⟩ := mel_exp_poly _ ha 5
  obtain ⟨bδ, hbδ⟩ : ∃ bδ : ℝ, bδ = max (‖δ‖ ^ (-(1 / 2 + η))) (‖δ‖ ^ (-(2 : ℝ))) := ⟨_, rfl⟩
  have hnδ : 0 < ‖δ‖ := norm_pos_iff.mpr hδ0
  have hbδ0 : 0 < bδ := by
    rw [hbδ]
    exact lt_of_lt_of_le (Real.rpow_pos_of_pos hnδ _) (le_max_left _ _)
  obtain ⟨G, hG⟩ : ∃ G : ℂ → ℂ, G = fun z => mel_gk δ z * mel_H χ z := ⟨_, rfl⟩
  have hGd : ∀ z : ℂ, 1 / 2 + η ≤ z.re → z.re ≤ 2 → DifferentiableAt ℂ G z := by
    intro z hz1 hz2
    rw [hG]
    exact (mel_gk_differentiableAt hδ0 (by linarith)).mul
      (mel_H_differentiableAt hGRH χ hχ1 (by linarith))
  have hGb : ∀ z : ℂ, 1 / 2 + η ≤ z.re → z.re ≤ 2 → ‖G z‖ ≤ C * bδ * K / (1 + |z.im|) := by
    intro z hz1 hz2
    have h1 := hb δ hδ z hz1 hz2
    have e : ‖δ‖ ^ (-z.re) ≤ bδ := by
      rw [hbδ]
      rcases le_total 1 ‖δ‖ with hN | hN
      · exact (Real.rpow_le_rpow_of_exponent_le hN (neg_le_neg hz1)).trans (le_max_left _ _)
      · exact (Real.rpow_le_rpow_of_exponent_ge hnδ hN (neg_le_neg hz2)).trans (le_max_right _ _)
    have ht : 0 ≤ |z.im| := abs_nonneg _
    have h2 := hKb |z.im| ht
    have hpos : 0 < 1 + |z.im| := by linarith
    have hE : 0 < Real.exp (-((Real.pi / 2 - |Complex.arg δ|) * |z.im|)) := Real.exp_pos _
    rw [hG]
    dsimp only
    rw [le_div_iff₀ hpos]
    calc ‖mel_gk δ z * mel_H χ z‖ * (1 + |z.im|)
        ≤ (C * ‖δ‖ ^ (-z.re) * ((1 + |z.im|) ^ 4 *
            Real.exp (-((Real.pi / 2 - |Complex.arg δ|) * |z.im|)))) * (1 + |z.im|) :=
          mul_le_mul_of_nonneg_right h1 hpos.le
      _ = C * ‖δ‖ ^ (-z.re) * ((1 + |z.im|) ^ 5 *
            Real.exp (-((Real.pi / 2 - |Complex.arg δ|) * |z.im|))) := by ring
      _ ≤ C * bδ * K :=
          mul_le_mul (mul_le_mul_of_nonneg_left e hC.le) h2 (by positivity) (by positivity)
  have key := vertical_shift_pole G 1 (1 / 2 + η) 2 (C * bδ * K)
    (by rw [Complex.one_re]; linarith) (by rw [Complex.one_re]; norm_num) hGd hGb
  have e2 : ∀ y : ℝ, G (((2 : ℝ) : ℂ) + (y : ℂ) * Complex.I) /
      (((2 : ℝ) : ℂ) + (y : ℂ) * Complex.I - 1) = mel_gk δ (vln 2 y) * LD χ (vln 2 y) := by
    intro y
    have hne : vln 2 y ≠ 1 := by
      intro h
      have h' := congrArg Complex.re h
      rw [vln_re, Complex.one_re] at h'
      norm_num at h'
    rw [mel_LD_eq hGRH χ (by rw [vln_re]; norm_num) hne, hG, mul_div_assoc]
    rfl
  have e1 : ∀ y : ℝ, G (((1 / 2 + η : ℝ) : ℂ) + (y : ℂ) * Complex.I) /
      (((1 / 2 + η : ℝ) : ℂ) + (y : ℂ) * Complex.I - 1) =
        Complex.Gamma (sg η y) * δ ^ (-(sg η y)) * LD χ (sg η y) := by
    intro y
    rw [mel_LD_eq hGRH χ (by rw [sg_re]; linarith) (mel_sg_sub_one η hη' y).1, hG, mul_div_assoc]
    rfl
  simp_rw [e1, e2] at key
  have hright := mel_psi_right χ hδ
  have hneg : (∫ t : ℝ, (-LD χ (vln 2 t)) * mel_gk δ (vln 2 t)) =
      -∫ t : ℝ, mel_gk δ (vln 2 t) * LD χ (vln 2 t) := by
    rw [← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only
    ring
  have hG1 : G 1 = -(if q = 1 then 1 / δ else 0) := by
    rw [hG]
    simp only
    rw [mel_H_one]
    unfold mel_gk
    rw [Complex.Gamma_one, Complex.cpow_neg_one]
    split_ifs <;> simp
  rw [hright, hneg, Complex.real_smul]
  rw [hG1] at key
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hcast : ((1 / (2 * Real.pi) : ℝ) : ℂ) = 1 / (2 * (Real.pi : ℂ)) := by
    push_cast
    ring
  rw [hcast]
  have hkey2 : (∫ y : ℝ, mel_gk δ (vln 2 y) * LD χ (vln 2 y)) =
      (∫ y : ℝ, Complex.Gamma (sg η y) * δ ^ (-(sg η y)) * LD χ (sg η y)) +
        2 * (Real.pi : ℂ) * -(if q = 1 then 1 / δ else 0) := by
    rw [← key]
    ring
  rw [hkey2]
  field_simp
  ring

end GouB2
