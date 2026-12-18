import Conjectures.TriangleLogSaving.Ix3.Helpers

private lemma ix3_setIntegral_mono_add3 {s : Set ℝ} (hs : MeasurableSet s) {f g₁ g₂ g₃ : ℝ → ℝ}
    (hf : MeasureTheory.IntegrableOn f s) (hg₁ : MeasureTheory.IntegrableOn g₁ s)
    (hg₂ : MeasureTheory.IntegrableOn g₂ s) (hg₃ : MeasureTheory.IntegrableOn g₃ s)
    (hle : ∀ x ∈ s, f x ≤ g₁ x + g₂ x + g₃ x) :
    (∫ x in s, f x) ≤ (∫ x in s, g₁ x) + (∫ x in s, g₂ x) + (∫ x in s, g₃ x) := by
  have h1 := ix3_setIntegral_mono_add hs hf (hg₁.add hg₂) hg₃ (fun x hx => by
    have := hle x hx; simpa [Pi.add_apply] using this)
  have h2 : (∫ x in s, (g₁ + g₂) x) = (∫ x in s, g₁ x) + (∫ x in s, g₂ x) :=
    MeasureTheory.integral_add hg₁ hg₂
  linarith

set_option maxHeartbeats 600000 in
lemma ix3_extend_by_hS
    (N : ℕ) (hN1 : 1 ≤ N) (E E₁ : ℝ) (hE0 : 0 ≤ E) (hE₁_def : E₁ = 4 * (N : ℝ) ^ 2 * E)
    (G : ℝ → ℂ) (z₀ : ℂ) (hS : ℝ) (WS : ℂ)
    (hG_norm : ∀ x ∈ Set.Icc 0 (Real.log (5 / 4 : ℝ)), ‖G x‖ = 1)
    (hG_cont : ContinuousOn G (Set.Icc 0 (Real.log (5 / 4 : ℝ))))
    (hG_shift : ∀ h ∈ Set.Icc (0 : ℝ) (1 / 100),
      (∫ t in Set.Icc (1 / 25 : ℝ) (Real.log (5 / 4 : ℝ) - 1 / 25),
        ‖G (t + h) - G t‖ ^ 2) ≤ 300000 * E₁)
    (hz₀_int0 : (∫ t in Set.Icc (1 / 25 : ℝ) (1 / 20), ‖G t - z₀‖ ^ 2) ≤ 1500000 * E₁)
    (hhS_Icc : hS ∈ Set.Icc (1 / 100 : ℝ) (1 / 50))
    (hG_hS_W : (∫ t in Set.Icc 0 (Real.log (5 / 4 : ℝ) - hS), ‖G (t + hS) - WS * G t‖ ^ 2) ≤ E) :
    (∫ t in Set.Icc 0 (Real.log (5 / 4 : ℝ)), ‖G t - z₀‖ ^ 2) ≤
      ((4 : ℝ) ^ 19 + (4 : ℝ) ^ 4) * (60000000 * E₁) := by
  obtain ⟨L, hL_def⟩ : ∃ L : ℝ, L = Real.log (5 / 4 : ℝ) := ⟨_, rfl⟩
  rw [← hL_def] at hG_norm hG_cont hG_shift hG_hS_W ⊢
  have hL_ge : (1 / 5 : ℝ) ≤ L := by
    rw [hL_def]
    have h1 : Real.log (4 / 5 : ℝ) ≤ (4 / 5 : ℝ) - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    have h2 : Real.log (5 / 4 : ℝ) = -Real.log (4 / 5 : ℝ) := by rw [← Real.log_inv]; norm_num
    linarith
  have hL_le : L ≤ 1 / 4 := by
    rw [hL_def]
    have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5 / 4)
    linarith
  set J : Set ℝ := Set.Icc (1 / 25 : ℝ) (L - 1 / 25)
  have hE₁0 : 0 ≤ E₁ := by rw [hE₁_def]; positivity
  have hcont_G_z₀ : ContinuousOn (fun t : ℝ => ‖G t - z₀‖ ^ 2) (Set.Icc 0 L) :=
    ((hG_cont.sub continuousOn_const).norm).pow 2
  have hz₀_int_04_06 : (∫ t in Set.Icc (1 / 25 : ℝ) (3 / 50), ‖G t - z₀‖ ^ 2) ≤ 5100000 * E₁ := by
    rw [ix3_setIntegral_Icc_split (1 / 25 : ℝ) (1 / 20) (3 / 50) (by norm_num) (by norm_num)
      (hcont_G_z₀.mono (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩))]
    have hshift_05_06 : (∫ t in Set.Icc (1 / 20 : ℝ) (3 / 50), ‖G t - z₀‖ ^ 2) ≤ 3600000 * E₁ := by
      have hcomp := ix3_setIntegral_comp_add_right (1 / 25 : ℝ) (1 / 20) (1 / 100) (by norm_num)
        (fun t => ‖G t - z₀‖ ^ 2)
      have ha : (1 / 25 : ℝ) + 1 / 100 = 1 / 20 := by norm_num
      have hb : (1 / 20 : ℝ) + 1 / 100 = 3 / 50 := by norm_num
      rw [ha, hb] at hcomp
      rw [← hcomp]
      have hcont_l : ContinuousOn (fun t : ℝ => ‖G (t + 1 / 100) - z₀‖ ^ 2) (Set.Icc (1 / 25 : ℝ) (1 / 20)) :=
        hcont_G_z₀.comp (continuousOn_id.add continuousOn_const) (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      have hcont_s : ContinuousOn (fun t : ℝ => ‖G (t + 1 / 100) - G t‖ ^ 2) (Set.Icc (1 / 25 : ℝ) (1 / 20)) := by
        have h1 : ContinuousOn (fun t : ℝ => G (t + 1 / 100)) (Set.Icc (1 / 25 : ℝ) (1 / 20)) :=
          hG_cont.comp (continuousOn_id.add continuousOn_const) (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
        have h2 : ContinuousOn (fun t : ℝ => G t) (Set.Icc (1 / 25 : ℝ) (1 / 20)) :=
          hG_cont.mono (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
        exact ((h1.sub h2).norm).pow 2
      have hpw : ∀ t ∈ Set.Icc (1 / 25 : ℝ) (1 / 20),
          ‖G (t + 1 / 100) - z₀‖ ^ 2 ≤ 2 * ‖G (t + 1 / 100) - G t‖ ^ 2 + 2 * ‖G t - z₀‖ ^ 2 := by
        intro t _
        have htri : ‖G (t + 1 / 100) - z₀‖ ≤ ‖G (t + 1 / 100) - G t‖ + ‖G t - z₀‖ := by
          have : G (t + 1 / 100) - z₀ = (G (t + 1 / 100) - G t) + (G t - z₀) := by ring
          rw [this]; exact norm_add_le _ _
        exact ix3_sq_le_two_sq_add (norm_nonneg _) htri
      have hmono := ix3_setIntegral_mono_add measurableSet_Icc hcont_l.integrableOn_Icc
        (hcont_s.integrableOn_Icc.const_mul 2)
        ((hcont_G_z₀.mono (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)).integrableOn_Icc.const_mul 2) hpw
      rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at hmono
      have hcont_sJ : ContinuousOn (fun t : ℝ => ‖G (t + 1 / 100) - G t‖ ^ 2) J := by
        have h1 : ContinuousOn (fun t : ℝ => G (t + 1 / 100)) J :=
          hG_cont.comp (continuousOn_id.add continuousOn_const) (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
        have h2 : ContinuousOn (fun t : ℝ => G t) J :=
          hG_cont.mono (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
        exact ((h1.sub h2).norm).pow 2
      have hsub : Set.Icc (1 / 25 : ℝ) (1 / 20) ⊆ J := fun t ht => ⟨ht.1, by linarith [ht.2]⟩
      have hs_le := le_trans (MeasureTheory.setIntegral_mono_set hcont_sJ.integrableOn_Icc
        (Filter.Eventually.of_forall (fun _ => sq_nonneg _)) (Filter.Eventually.of_forall hsub))
        (hG_shift (1 / 100) ⟨by norm_num, le_refl _⟩)
      linarith
    linarith
  have hG_hS_shift : (∫ t in Set.Icc 0 (L - hS), ‖G (t + hS) - G t‖ ^ 2) ≤ 20000000 * E₁ := by
    set J2 : Set ℝ := Set.Icc (1 / 25 : ℝ) (L - 3 / 50)
    have hJ2_len : (1 / 10 : ℝ) ≤ (L - 3 / 50) - (1 / 25) := by linarith
    have hh2_mem : hS / 2 ∈ Set.Icc (0 : ℝ) (1 / 100) := ⟨by linarith [hhS_Icc.1], by linarith [hhS_Icc.2]⟩
    have hcont_WS : ContinuousOn (fun t : ℝ => ‖G (t + hS) - WS * G t‖ ^ 2) (Set.Icc 0 (L - hS)) := by
      have h1 : ContinuousOn (fun t : ℝ => G (t + hS)) (Set.Icc 0 (L - hS)) :=
        hG_cont.comp (continuousOn_id.add continuousOn_const) (fun t ht => ⟨by linarith [ht.1, hhS_Icc.1], by linarith [ht.2]⟩)
      have h2 : ContinuousOn (fun t : ℝ => WS * G t) (Set.Icc 0 (L - hS)) :=
        continuousOn_const.mul (hG_cont.mono (fun t ht => ⟨ht.1, by linarith [ht.2, hhS_Icc.1]⟩))
      exact ((h1.sub h2).norm).pow 2
    have hcont_half : ContinuousOn (fun t : ℝ => ‖G (t + hS / 2) - G t‖ ^ 2) J := by
      have h1 : ContinuousOn (fun t : ℝ => G (t + hS / 2)) J :=
        hG_cont.comp (continuousOn_id.add continuousOn_const) (fun t ht => ⟨by linarith [ht.1, hhS_Icc.1], by linarith [ht.2, hhS_Icc.2]⟩)
      have h2 : ContinuousOn (fun t : ℝ => G t) J :=
        hG_cont.mono (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      exact ((h1.sub h2).norm).pow 2
    have hJ2_sub_full : J2 ⊆ Set.Icc 0 (L - hS) := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2, hhS_Icc.2]⟩
    have hJ2_sub_J : J2 ⊆ J := fun t ht => ⟨ht.1, by linarith [ht.2]⟩
    have hWS_sub_one : ‖WS - 1‖ ^ 2 ≤ 30000000 * E₁ := by
      have hpw : ∀ t ∈ J2, ‖WS - 1‖ ^ 2 ≤
          3 * ‖G (t + hS) - WS * G t‖ ^ 2 +
          3 * ‖G (t + hS / 2 + hS / 2) - G (t + hS / 2)‖ ^ 2 +
          3 * ‖G (t + hS / 2) - G t‖ ^ 2 := by
        intro t ht
        have htI : t ∈ Set.Icc 0 L := ⟨by linarith [ht.1], by linarith [ht.2]⟩
        have hnorm_eq : ‖WS - 1‖ = ‖(WS - 1) * G t‖ := by rw [norm_mul, hG_norm t htI, mul_one]
        rw [hnorm_eq]
        have hrew : (WS - 1) * G t = -(G (t + hS) - WS * G t) +
            (G (t + hS / 2 + hS / 2) - G (t + hS / 2)) + (G (t + hS / 2) - G t) := by
          have : t + hS / 2 + hS / 2 = t + hS := by ring
          rw [this]; ring
        rw [hrew]
        set a := ‖G (t + hS) - WS * G t‖
        set b := ‖G (t + hS / 2 + hS / 2) - G (t + hS / 2)‖
        set c := ‖G (t + hS / 2) - G t‖
        have htri : ‖-(G (t + hS) - WS * G t) + (G (t + hS / 2 + hS / 2) - G (t + hS / 2)) +
            (G (t + hS / 2) - G t)‖ ≤ a + b + c := by
          have h1 := norm_add_le (-(G (t + hS) - WS * G t) + (G (t + hS / 2 + hS / 2) - G (t + hS / 2)))
            (G (t + hS / 2) - G t)
          have h2 := norm_add_le (-(G (t + hS) - WS * G t)) (G (t + hS / 2 + hS / 2) - G (t + hS / 2))
          rw [norm_neg] at h2
          linarith
        nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a),
          norm_nonneg (-(G (t + hS) - WS * G t) + (G (t + hS / 2 + hS / 2) - G (t + hS / 2)) +
            (G (t + hS / 2) - G t))]
      have hcont_h2 : ContinuousOn (fun t : ℝ => ‖G (t + hS / 2 + hS / 2) - G (t + hS / 2)‖ ^ 2) J2 :=
        hcont_half.comp (continuousOn_id.add continuousOn_const) (fun t ht => ⟨by linarith [ht.1, hhS_Icc.1], by linarith [ht.2, hhS_Icc.2]⟩)
      have hint1 : (∫ t in J2, ‖G (t + hS) - WS * G t‖ ^ 2) ≤ E₁ := by
        have hE_le : E ≤ E₁ := by
          rw [hE₁_def]
          have : (1 : ℝ) ≤ (N : ℝ) ^ 2 := by exact_mod_cast (by nlinarith : 1 ≤ N ^ 2)
          nlinarith
        exact le_trans (MeasureTheory.setIntegral_mono_set hcont_WS.integrableOn_Icc
          (Filter.Eventually.of_forall (fun _ => sq_nonneg _)) (Filter.Eventually.of_forall hJ2_sub_full))
          (le_trans hG_hS_W hE_le)
      have hint2 : (∫ t in J2, ‖G (t + hS / 2 + hS / 2) - G (t + hS / 2)‖ ^ 2) ≤ 300000 * E₁ := by
        rw [ix3_setIntegral_comp_add_right (1 / 25 : ℝ) (L - 3 / 50) (hS / 2) (by linarith)
          (fun y => ‖G (y + hS / 2) - G y‖ ^ 2)]
        have hsub : Set.Icc (1 / 25 + hS / 2) (L - 3 / 50 + hS / 2) ⊆ J := fun y hy =>
          ⟨by linarith [hy.1, hhS_Icc.1], by linarith [hy.2, hhS_Icc.2]⟩
        exact le_trans (MeasureTheory.setIntegral_mono_set hcont_half.integrableOn_Icc
          (Filter.Eventually.of_forall (fun _ => sq_nonneg _)) (Filter.Eventually.of_forall hsub))
          (hG_shift (hS / 2) hh2_mem)
      have hint3 : (∫ t in J2, ‖G (t + hS / 2) - G t‖ ^ 2) ≤ 300000 * E₁ :=
        le_trans (MeasureTheory.setIntegral_mono_set hcont_half.integrableOn_Icc
          (Filter.Eventually.of_forall (fun _ => sq_nonneg _)) (Filter.Eventually.of_forall hJ2_sub_J))
          (hG_shift (hS / 2) hh2_mem)
      have hmono := ix3_setIntegral_mono_add3 measurableSet_Icc
        (MeasureTheory.integrableOn_const (by rw [Real.volume_Icc]; simp))
        ((hcont_WS.mono hJ2_sub_full).integrableOn_Icc.const_mul 3)
        (hcont_h2.integrableOn_Icc.const_mul 3)
        ((hcont_half.mono hJ2_sub_J).integrableOn_Icc.const_mul 3) hpw
      rw [ix3_setIntegral_Icc_const (1 / 25 : ℝ) (L - 3 / 50) _ (by linarith),
        MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at hmono
      nlinarith [sq_nonneg ‖WS - 1‖]
    have hcont_l : ContinuousOn (fun t : ℝ => ‖G (t + hS) - G t‖ ^ 2) (Set.Icc 0 (L - hS)) := by
      have h1 : ContinuousOn (fun t : ℝ => G (t + hS)) (Set.Icc 0 (L - hS)) :=
        hG_cont.comp (continuousOn_id.add continuousOn_const) (fun t ht => ⟨by linarith [ht.1, hhS_Icc.1], by linarith [ht.2]⟩)
      have h2 : ContinuousOn (fun t : ℝ => G t) (Set.Icc 0 (L - hS)) :=
        hG_cont.mono (fun t ht => ⟨ht.1, by linarith [ht.2, hhS_Icc.1]⟩)
      exact ((h1.sub h2).norm).pow 2
    have hpw : ∀ t ∈ Set.Icc 0 (L - hS), ‖G (t + hS) - G t‖ ^ 2 ≤
        2 * ‖G (t + hS) - WS * G t‖ ^ 2 + 2 * ‖WS - 1‖ ^ 2 := by
      intro t ht
      have htri : ‖G (t + hS) - G t‖ ≤ ‖G (t + hS) - WS * G t‖ + ‖WS - 1‖ := by
        have hrew : G (t + hS) - G t = (G (t + hS) - WS * G t) + (WS - 1) * G t := by ring
        rw [hrew]
        have h1 := norm_add_le (G (t + hS) - WS * G t) ((WS - 1) * G t)
        rw [norm_mul, hG_norm t ⟨ht.1, by linarith [ht.2, hhS_Icc.1]⟩, mul_one] at h1
        exact h1
      exact ix3_sq_le_two_sq_add (norm_nonneg _) htri
    have hmono := ix3_setIntegral_mono_add measurableSet_Icc hcont_l.integrableOn_Icc
      (hcont_WS.integrableOn_Icc.const_mul 2)
      (MeasureTheory.integrableOn_const (by rw [Real.volume_Icc]; simp)) hpw
    rw [MeasureTheory.integral_const_mul,
      ix3_setIntegral_Icc_const 0 (L - hS) (2 * ‖WS - 1‖ ^ 2) (by linarith [hhS_Icc.2])] at hmono
    have hE_le : E ≤ E₁ := by
      rw [hE₁_def]
      have : (1 : ℝ) ≤ (N : ℝ) ^ 2 := by exact_mod_cast (by nlinarith : 1 ≤ N ^ 2)
      nlinarith
    have hL_hS : L - hS - 0 ≤ 1 / 4 := by linarith [hhS_Icc.1]
    nlinarith [sq_nonneg ‖WS - 1‖]
  have hstep_right : ∀ (a b : ℝ), 0 ≤ a → a ≤ b → b + hS ≤ L →
      (∫ t in Set.Icc (a + hS) (b + hS), ‖G t - z₀‖ ^ 2) ≤
        2 * (∫ t in Set.Icc a b, ‖G t - z₀‖ ^ 2) + 2 * (20000000 * E₁) := by
    intro a b ha0 hab hbL
    rw [← ix3_setIntegral_comp_add_right a b hS hab (fun t => ‖G t - z₀‖ ^ 2)]
    have hcont_l : ContinuousOn (fun t : ℝ => ‖G (t + hS) - z₀‖ ^ 2) (Set.Icc a b) :=
      hcont_G_z₀.comp (continuousOn_id.add continuousOn_const) (fun t ht => ⟨by linarith [ht.1, hhS_Icc.1], by linarith [ht.2]⟩)
    have hcont_s : ContinuousOn (fun t : ℝ => ‖G (t + hS) - G t‖ ^ 2) (Set.Icc 0 (L - hS)) := by
      have h1 : ContinuousOn (fun t : ℝ => G (t + hS)) (Set.Icc 0 (L - hS)) :=
        hG_cont.comp (continuousOn_id.add continuousOn_const) (fun t ht => ⟨by linarith [ht.1, hhS_Icc.1], by linarith [ht.2]⟩)
      have h2 : ContinuousOn (fun t : ℝ => G t) (Set.Icc 0 (L - hS)) :=
        hG_cont.mono (fun t ht => ⟨ht.1, by linarith [ht.2, hhS_Icc.1]⟩)
      exact ((h1.sub h2).norm).pow 2
    have hsub1 : Set.Icc a b ⊆ Set.Icc 0 (L - hS) := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hsub2 : Set.Icc a b ⊆ Set.Icc 0 L := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2, hhS_Icc.1]⟩
    have hpw : ∀ t ∈ Set.Icc a b, ‖G (t + hS) - z₀‖ ^ 2 ≤
        2 * ‖G t - z₀‖ ^ 2 + 2 * ‖G (t + hS) - G t‖ ^ 2 := by
      intro t _
      have htri : ‖G (t + hS) - z₀‖ ≤ ‖G t - z₀‖ + ‖G (t + hS) - G t‖ := by
        have : G (t + hS) - z₀ = (G t - z₀) + (G (t + hS) - G t) := by ring
        rw [this]; exact norm_add_le _ _
      exact ix3_sq_le_two_sq_add (norm_nonneg _) htri
    have hmono := ix3_setIntegral_mono_add measurableSet_Icc hcont_l.integrableOn_Icc
      ((hcont_G_z₀.mono hsub2).integrableOn_Icc.const_mul 2)
      ((hcont_s.mono hsub1).integrableOn_Icc.const_mul 2) hpw
    rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at hmono
    have hs_le := le_trans (MeasureTheory.setIntegral_mono_set hcont_s.integrableOn_Icc
      (Filter.Eventually.of_forall (fun _ => sq_nonneg _)) (Filter.Eventually.of_forall hsub1)) hG_hS_shift
    linarith
  have hstep_left : ∀ (a b : ℝ), 0 ≤ a → a ≤ b → b + hS ≤ L →
      (∫ t in Set.Icc a b, ‖G t - z₀‖ ^ 2) ≤
        2 * (∫ t in Set.Icc (a + hS) (b + hS), ‖G t - z₀‖ ^ 2) + 2 * (20000000 * E₁) := by
    intro a b ha0 hab hbL
    rw [← ix3_setIntegral_comp_add_right a b hS hab (fun t => ‖G t - z₀‖ ^ 2)]
    have hcont_r : ContinuousOn (fun t : ℝ => ‖G (t + hS) - z₀‖ ^ 2) (Set.Icc a b) :=
      hcont_G_z₀.comp (continuousOn_id.add continuousOn_const) (fun t ht => ⟨by linarith [ht.1, hhS_Icc.1], by linarith [ht.2]⟩)
    have hcont_s : ContinuousOn (fun t : ℝ => ‖G (t + hS) - G t‖ ^ 2) (Set.Icc 0 (L - hS)) := by
      have h1 : ContinuousOn (fun t : ℝ => G (t + hS)) (Set.Icc 0 (L - hS)) :=
        hG_cont.comp (continuousOn_id.add continuousOn_const) (fun t ht => ⟨by linarith [ht.1, hhS_Icc.1], by linarith [ht.2]⟩)
      have h2 : ContinuousOn (fun t : ℝ => G t) (Set.Icc 0 (L - hS)) :=
        hG_cont.mono (fun t ht => ⟨ht.1, by linarith [ht.2, hhS_Icc.1]⟩)
      exact ((h1.sub h2).norm).pow 2
    have hsub1 : Set.Icc a b ⊆ Set.Icc 0 (L - hS) := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hsub2 : Set.Icc a b ⊆ Set.Icc 0 L := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2, hhS_Icc.1]⟩
    have hpw : ∀ t ∈ Set.Icc a b, ‖G t - z₀‖ ^ 2 ≤
        2 * ‖G (t + hS) - z₀‖ ^ 2 + 2 * ‖G (t + hS) - G t‖ ^ 2 := by
      intro t _
      have htri : ‖G t - z₀‖ ≤ ‖G (t + hS) - z₀‖ + ‖G (t + hS) - G t‖ := by
        have : G t - z₀ = (G (t + hS) - z₀) - (G (t + hS) - G t) := by ring
        rw [this]; exact norm_sub_le _ _
      exact ix3_sq_le_two_sq_add (norm_nonneg _) htri
    have hmono := ix3_setIntegral_mono_add measurableSet_Icc (hcont_G_z₀.mono hsub2).integrableOn_Icc
      (hcont_r.integrableOn_Icc.const_mul 2)
      ((hcont_s.mono hsub1).integrableOn_Icc.const_mul 2) hpw
    rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at hmono
    have hs_le := le_trans (MeasureTheory.setIntegral_mono_set hcont_s.integrableOn_Icc
      (Filter.Eventually.of_forall (fun _ => sq_nonneg _)) (Filter.Eventually.of_forall hsub1)) hG_hS_shift
    linarith
  have hgrow_right : ∀ n : ℕ,
      (∫ t in Set.Icc (1 / 25 : ℝ) (min L (3 / 50 + (n : ℝ) * hS)), ‖G t - z₀‖ ^ 2) ≤
        (4 : ℝ) ^ n * (60000000 * E₁) := by
    intro n
    induction n with
    | zero =>
      have hmin : min L (3 / 50 + ((0 : ℕ) : ℝ) * hS) = 3 / 50 := by
        simp only [Nat.cast_zero, zero_mul, add_zero]
        exact min_eq_right (by linarith)
      rw [hmin]
      simp only [pow_zero, one_mul]
      linarith
    | succ n ih =>
      set c := min L (3 / 50 + (n : ℝ) * hS)
      set d := min L (3 / 50 + ((n + 1 : ℕ) : ℝ) * hS)
      have hc_ge : 1 / 25 ≤ c := by
        dsimp [c]; exact le_min (by linarith) (by linarith [mul_nonneg (Nat.cast_nonneg n) (show 0 ≤ hS by linarith [hhS_Icc.1])])
      have hcd : c ≤ d := by
        dsimp [c, d]
        apply min_le_min_left
        push_cast; linarith [hhS_Icc.1]
      have hd_le_L : d ≤ L := min_le_left _ _
      rw [ix3_setIntegral_Icc_split (1 / 25 : ℝ) c d hc_ge hcd
        (hcont_G_z₀.mono (fun t ht => ⟨by linarith [ht.1], le_trans ht.2 hd_le_L⟩))]
      have htail : (∫ t in Set.Icc c d, ‖G t - z₀‖ ^ 2) ≤
          2 * (∫ t in Set.Icc (1 / 25 : ℝ) c, ‖G t - z₀‖ ^ 2) + 2 * (20000000 * E₁) := by
        have hstep := hstep_right (c - hS) (d - hS)
          (by
            have h1 : 3 / 50 ≤ c := le_min (by linarith) (by linarith [mul_nonneg (Nat.cast_nonneg n) (show 0 ≤ hS by linarith [hhS_Icc.1])])
            linarith [hhS_Icc.2])
          (by linarith)
          (by linarith)
        have ha : c - hS + hS = c := by ring
        have hb : d - hS + hS = d := by ring
        rw [ha, hb] at hstep
        have hsub : Set.Icc (c - hS) (d - hS) ⊆ Set.Icc (1 / 25 : ℝ) c := by
          intro t ht
          have h1 : 3 / 50 ≤ c := le_min (by linarith) (by linarith [mul_nonneg (Nat.cast_nonneg n) (show 0 ≤ hS by linarith [hhS_Icc.1])])
          have h2 : d - hS ≤ c := by
            dsimp [c, d]
            by_cases hL1 : L ≤ 3 / 50 + (n : ℝ) * hS
            · rw [min_eq_left hL1, min_eq_left (by push_cast; linarith [hhS_Icc.1])]; linarith [hhS_Icc.1]
            · push Not at hL1
              rw [min_eq_right (le_of_lt hL1)]
              have : min L (3 / 50 + ((n + 1 : ℕ) : ℝ) * hS) ≤ 3 / 50 + ((n + 1 : ℕ) : ℝ) * hS := min_le_right _ _
              push_cast at this ⊢; linarith
          exact ⟨by linarith [ht.1, hhS_Icc.2], le_trans ht.2 h2⟩
        have hsub_c : Set.Icc (1 / 25 : ℝ) c ⊆ Set.Icc 0 L :=
          fun t ht => ⟨by linarith [ht.1], le_trans ht.2 (le_trans hcd hd_le_L)⟩
        have hmono := MeasureTheory.setIntegral_mono_set
          ((hcont_G_z₀.mono hsub_c).integrableOn_Icc (μ := MeasureTheory.volume))
          (Filter.Eventually.of_forall (fun _ => sq_nonneg _)) (Filter.Eventually.of_forall hsub)
        linarith
      have hpow_ge1 : (1 : ℝ) ≤ (4 : ℝ) ^ n := one_le_pow₀ (by norm_num)
      rw [pow_succ]
      nlinarith only [ih, htail, hpow_ge1, hE₁0]
  have hgrow_left : ∀ n : ℕ,
      (∫ t in Set.Icc (max 0 (1 / 25 - (n : ℝ) * hS)) (3 / 50), ‖G t - z₀‖ ^ 2) ≤
        (4 : ℝ) ^ n * (60000000 * E₁) := by
    intro n
    induction n with
    | zero =>
      have hmax : max (0 : ℝ) (1 / 25 - ((0 : ℕ) : ℝ) * hS) = 1 / 25 := by
        simp only [Nat.cast_zero, zero_mul, sub_zero]
        exact max_eq_right (by norm_num)
      rw [hmax]
      simp only [pow_zero, one_mul]
      linarith
    | succ n ih =>
      set c := max (0 : ℝ) (1 / 25 - (n : ℝ) * hS)
      set a := max (0 : ℝ) (1 / 25 - ((n + 1 : ℕ) : ℝ) * hS)
      have ha_nn : 0 ≤ a := le_max_left _ _
      have hac : a ≤ c := by
        dsimp [a, c]
        apply max_le_max_left
        push_cast; linarith [hhS_Icc.1]
      have hc_le : c ≤ 3 / 50 := max_le (by norm_num) (by linarith [mul_nonneg (Nat.cast_nonneg n) (show 0 ≤ hS by linarith [hhS_Icc.1])])
      rw [ix3_setIntegral_Icc_split a c (3 / 50) hac hc_le
        (hcont_G_z₀.mono (fun t ht => ⟨le_trans ha_nn ht.1, by linarith [ht.2]⟩))]
      have hhead : (∫ t in Set.Icc a c, ‖G t - z₀‖ ^ 2) ≤
          2 * (∫ t in Set.Icc c (3 / 50), ‖G t - z₀‖ ^ 2) + 2 * (20000000 * E₁) := by
        have hstep := hstep_left a c ha_nn hac (by linarith [hhS_Icc.2])
        have hsub : Set.Icc (a + hS) (c + hS) ⊆ Set.Icc c (3 / 50) := by
          intro t ht
          have h1 : c ≤ a + hS := by
            dsimp [a, c]
            by_cases h0 : 1 / 25 - (n : ℝ) * hS ≤ 0
            · rw [max_eq_left h0, max_eq_left (by push_cast; linarith [hhS_Icc.1])]; linarith [hhS_Icc.1]
            · push Not at h0
              rw [max_eq_right (le_of_lt h0)]
              have : 1 / 25 - ((n + 1 : ℕ) : ℝ) * hS ≤ max 0 (1 / 25 - ((n + 1 : ℕ) : ℝ) * hS) := le_max_right _ _
              push_cast at this ⊢; linarith
          have h2 : c + hS ≤ 3 / 50 := by
            have : c ≤ 1 / 25 := max_le (by norm_num) (by linarith [mul_nonneg (Nat.cast_nonneg n) (show 0 ≤ hS by linarith [hhS_Icc.1])])
            linarith [hhS_Icc.2]
          exact ⟨le_trans h1 ht.1, le_trans ht.2 h2⟩
        have hsub_c : Set.Icc c (3 / 50) ⊆ Set.Icc 0 L :=
          fun t ht => ⟨le_trans (le_trans ha_nn hac) ht.1, by linarith [ht.2]⟩
        have hmono := MeasureTheory.setIntegral_mono_set
          ((hcont_G_z₀.mono hsub_c).integrableOn_Icc (μ := MeasureTheory.volume))
          (Filter.Eventually.of_forall (fun _ => sq_nonneg _)) (Filter.Eventually.of_forall hsub)
        linarith
      have hpow_ge1 : (1 : ℝ) ≤ (4 : ℝ) ^ n := one_le_pow₀ (by norm_num)
      rw [pow_succ]
      nlinarith only [ih, hhead, hpow_ge1, hE₁0]
  have hright_full : (∫ t in Set.Icc (1 / 25 : ℝ) L, ‖G t - z₀‖ ^ 2) ≤ (4 : ℝ) ^ 19 * (60000000 * E₁) := by
    have h := hgrow_right 19
    have hmin : min L (3 / 50 + ((19 : ℕ) : ℝ) * hS) = L := by
      apply min_eq_left
      push_cast; linarith [hhS_Icc.1]
    rwa [hmin] at h
  have hleft_full : (∫ t in Set.Icc (0 : ℝ) (1 / 25), ‖G t - z₀‖ ^ 2) ≤ (4 : ℝ) ^ 4 * (60000000 * E₁) := by
    have h := hgrow_left 4
    have hmax : max (0 : ℝ) (1 / 25 - ((4 : ℕ) : ℝ) * hS) = 0 := by
      apply max_eq_left
      push_cast; linarith [hhS_Icc.1]
    rw [hmax] at h
    have hsub : Set.Icc (0 : ℝ) (1 / 25) ⊆ Set.Icc (0 : ℝ) (3 / 50) := Set.Icc_subset_Icc_right (by norm_num)
    have hsub_0 : Set.Icc (0 : ℝ) (3 / 50) ⊆ Set.Icc 0 L := fun t ht => ⟨ht.1, by linarith [ht.2]⟩
    exact le_trans (MeasureTheory.setIntegral_mono_set
      ((hcont_G_z₀.mono hsub_0).integrableOn_Icc (μ := MeasureTheory.volume))
      (Filter.Eventually.of_forall (fun _ => sq_nonneg _)) (Filter.Eventually.of_forall hsub)) h
  have hfull_G : (∫ t in Set.Icc 0 L, ‖G t - z₀‖ ^ 2) ≤ ((4 : ℝ) ^ 19 + (4 : ℝ) ^ 4) * (60000000 * E₁) := by
    rw [ix3_setIntegral_Icc_split 0 (1 / 25) L (by norm_num) (by linarith) hcont_G_z₀]
    linarith
  exact hfull_G
