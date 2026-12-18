import Conjectures.TriangleLogSaving.Ix3.Helpers

lemma ix3_build_Z
    (S : Set ℝ) (hSsub : S ⊆ Set.Icc (1 / 100 : ℝ) (1 / 50))
    (N : ℕ) (hN1 : 1 ≤ N)
    (hIx2S : ∀ h ∈ Set.Icc (0 : ℝ) (1 / 100),
      ∃ u v : ℕ → ℝ, (∀ j < N, u j ∈ S ∧ v j ∈ S) ∧
        (∑ j ∈ Finset.range N, (u j - v j)) = h ∧
        (∀ r ≤ N, |∑ j ∈ Finset.range r, (u j - v j)| ≤ 1 / 50))
    (E : ℝ) (hE0 : 0 ≤ E)
    (F : ℝ → ℂ)
    (hFcont : ContinuousOn F (Set.Icc 0 (Real.log (5 / 4 : ℝ))))
    (hFtrans : ∀ h ∈ S, ∃ z : ℂ, ‖z‖ = 1 ∧
      (∫ t in Set.Icc 0 (Real.log (5 / 4 : ℝ) - h), ‖F (t + h) - z * F t‖ ^ 2) ≤ E) :
    ∃ Z : ℝ → ℂ, (∀ h, ‖Z h‖ = 1) ∧
      (∀ h ∈ Set.Icc (0 : ℝ) (1 / 100),
        (∫ t in Set.Icc (1 / 25 : ℝ) (Real.log (5 / 4 : ℝ) - 1 / 25),
          ‖F (t + h) - Z h * F t‖ ^ 2) ≤ 4 * (N : ℝ) ^ 2 * E) := by
  set L : ℝ := Real.log (5 / 4 : ℝ)
  have hL_ge : (1 / 5 : ℝ) ≤ L := by
    have h1 : Real.log (4 / 5 : ℝ) ≤ (4 / 5 : ℝ) - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    have h2 : Real.log (5 / 4 : ℝ) = -Real.log (4 / 5 : ℝ) := by rw [← Real.log_inv]; norm_num
    linarith
  have hL_le : L ≤ 1 / 4 := by
    have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5 / 4)
    linarith
  set E₁ : ℝ := 4 * (N : ℝ) ^ 2 * E
  set J : Set ℝ := Set.Icc (1 / 25 : ℝ) (L - 1 / 25)
  have hZ_exists : ∀ h ∈ Set.Icc (0 : ℝ) (1 / 100),
      ∃ z : ℂ, ‖z‖ = 1 ∧ (∫ t in J, ‖F (t + h) - z * F t‖ ^ 2) ≤ E₁ := by
    intro h hh
    obtain ⟨u, v, huvS, hsumN, hpart⟩ := hIx2S h hh
    have hchoose : ∀ j : ℕ, ∃ zu zv : ℂ, ‖zu‖ = 1 ∧ ‖zv‖ = 1 ∧
        (j < N →
          (∫ t in Set.Icc 0 (L - u j), ‖F (t + u j) - zu * F t‖ ^ 2) ≤ E ∧
          (∫ t in Set.Icc 0 (L - v j), ‖F (t + v j) - zv * F t‖ ^ 2) ≤ E) := by
      intro j
      by_cases hj : j < N
      · obtain ⟨zu, hzu1, hzuE⟩ := hFtrans (u j) (huvS j hj).1
        obtain ⟨zv, hzv1, hzvE⟩ := hFtrans (v j) (huvS j hj).2
        exact ⟨zu, zv, hzu1, hzv1, fun _ => ⟨hzuE, hzvE⟩⟩
      · exact ⟨1, 1, norm_one, norm_one, fun h0 => absurd h0 hj⟩
    choose zu zv hzu1 hzv1 hzuE using hchoose
    let w : ℕ → ℂ := fun j => zu j / zv j
    have hw1 : ∀ j, ‖w j‖ = 1 := by
      intro j; dsimp [w]; rw [norm_div, hzu1 j, hzv1 j, div_one]
    let s : ℕ → ℝ := fun r => ∑ j ∈ Finset.range r, (u j - v j)
    let Z : ℕ → ℂ := fun r => ∏ j ∈ Finset.range r, w j
    have hZ1 : ∀ r, ‖Z r‖ = 1 := by
      intro r
      dsimp [Z]
      rw [norm_prod]
      simp [hw1]
    have hstep_int : ∀ j < N, (∫ t in J, ‖F (t + s (j + 1)) - w j * F (t + s j)‖ ^ 2) ≤ 4 * E := by
      intro j hj
      have hsj : |s j| ≤ 1 / 50 := hpart j (by omega)
      have hsj1 : |s (j + 1)| ≤ 1 / 50 := hpart (j + 1) (by omega)
      have hujI : u j ∈ Set.Icc (1 / 100 : ℝ) (1 / 50) := hSsub (huvS j hj).1
      have hvjI : v j ∈ Set.Icc (1 / 100 : ℝ) (1 / 50) := hSsub (huvS j hj).2
      have hshift_eq : ∀ t : ℝ, t + s (j + 1) + v j = t + s j + u j := by
        intro t
        have : s (j + 1) = s j + (u j - v j) := by
          dsimp [s]; rw [Finset.sum_range_succ]
        linarith
      have hint_u : (∫ t in J, ‖F (t + s j + u j) - zu j * F (t + s j)‖ ^ 2) ≤ E := by
        have hcomp := ix3_setIntegral_comp_add_right (1 / 25 : ℝ) (L - 1 / 25) (s j) (by linarith)
          (fun y => ‖F (y + u j) - zu j * F y‖ ^ 2)
        have hsub : Set.Icc (1 / 25 + s j) (L - 1 / 25 + s j) ⊆ Set.Icc 0 (L - u j) := by
          intro y hy
          have hsj' := abs_le.mp hsj
          constructor <;> linarith [hy.1, hy.2, hujI.1, hujI.2]
        have hcont : ContinuousOn (fun y : ℝ => ‖F (y + u j) - zu j * F y‖ ^ 2) (Set.Icc 0 (L - u j)) := by
          have h1 : ContinuousOn (fun y : ℝ => F (y + u j)) (Set.Icc 0 (L - u j)) :=
            hFcont.comp (continuousOn_id.add continuousOn_const) (fun y hy => ⟨by linarith [hy.1, hujI.1], by linarith [hy.2]⟩)
          have h2 : ContinuousOn (fun y : ℝ => zu j * F y) (Set.Icc 0 (L - u j)) :=
            continuousOn_const.mul (hFcont.mono (Set.Icc_subset_Icc_right (by linarith [hujI.1])))
          exact ((h1.sub h2).norm).pow 2
        have hmono : (∫ y in Set.Icc (1 / 25 + s j) (L - 1 / 25 + s j), ‖F (y + u j) - zu j * F y‖ ^ 2) ≤
            ∫ y in Set.Icc 0 (L - u j), ‖F (y + u j) - zu j * F y‖ ^ 2 :=
          MeasureTheory.setIntegral_mono_set hcont.integrableOn_Icc
            (Filter.Eventually.of_forall (fun _ => sq_nonneg _)) (Filter.Eventually.of_forall hsub)
        rw [hcomp]
        exact le_trans hmono (hzuE j hj).1
      have hint_v : (∫ t in J, ‖F (t + s (j + 1) + v j) - zv j * F (t + s (j + 1))‖ ^ 2) ≤ E := by
        have hcomp := ix3_setIntegral_comp_add_right (1 / 25 : ℝ) (L - 1 / 25) (s (j + 1)) (by linarith)
          (fun y => ‖F (y + v j) - zv j * F y‖ ^ 2)
        have hsub : Set.Icc (1 / 25 + s (j + 1)) (L - 1 / 25 + s (j + 1)) ⊆ Set.Icc 0 (L - v j) := by
          intro y hy
          have hsj1' := abs_le.mp hsj1
          constructor <;> linarith [hy.1, hy.2, hvjI.1, hvjI.2]
        have hcont : ContinuousOn (fun y : ℝ => ‖F (y + v j) - zv j * F y‖ ^ 2) (Set.Icc 0 (L - v j)) := by
          have h1 : ContinuousOn (fun y : ℝ => F (y + v j)) (Set.Icc 0 (L - v j)) :=
            hFcont.comp (continuousOn_id.add continuousOn_const) (fun y hy => ⟨by linarith [hy.1, hvjI.1], by linarith [hy.2]⟩)
          have h2 : ContinuousOn (fun y : ℝ => zv j * F y) (Set.Icc 0 (L - v j)) :=
            continuousOn_const.mul (hFcont.mono (Set.Icc_subset_Icc_right (by linarith [hvjI.1])))
          exact ((h1.sub h2).norm).pow 2
        have hmono : (∫ y in Set.Icc (1 / 25 + s (j + 1)) (L - 1 / 25 + s (j + 1)), ‖F (y + v j) - zv j * F y‖ ^ 2) ≤
            ∫ y in Set.Icc 0 (L - v j), ‖F (y + v j) - zv j * F y‖ ^ 2 :=
          MeasureTheory.setIntegral_mono_set hcont.integrableOn_Icc
            (Filter.Eventually.of_forall (fun _ => sq_nonneg _)) (Filter.Eventually.of_forall hsub)
        rw [hcomp]
        exact le_trans hmono (hzuE j hj).2
      have hpw : ∀ t : ℝ, ‖F (t + s (j + 1)) - w j * F (t + s j)‖ ^ 2 ≤
          2 * ‖F (t + s j + u j) - zu j * F (t + s j)‖ ^ 2 +
            2 * ‖F (t + s (j + 1) + v j) - zv j * F (t + s (j + 1))‖ ^ 2 := by
        intro t
        have hzv_ne : zv j ≠ 0 := by
          intro h0; have := hzv1 j; rw [h0, norm_zero] at this; norm_num at this
        have hnorm_eq : ‖F (t + s (j + 1)) - w j * F (t + s j)‖ =
            ‖zv j * F (t + s (j + 1)) - zu j * F (t + s j)‖ := by
          have hfac : zv j * (F (t + s (j + 1)) - w j * F (t + s j)) =
              zv j * F (t + s (j + 1)) - zu j * F (t + s j) := by
            dsimp [w]; field_simp [hzv_ne]
          rw [← hfac, norm_mul, hzv1 j, one_mul]
        rw [hnorm_eq]
        have htri : ‖zv j * F (t + s (j + 1)) - zu j * F (t + s j)‖ ≤
            ‖F (t + s j + u j) - zu j * F (t + s j)‖ +
              ‖F (t + s (j + 1) + v j) - zv j * F (t + s (j + 1))‖ := by
          have hrew : zv j * F (t + s (j + 1)) - zu j * F (t + s j) =
              (F (t + s j + u j) - zu j * F (t + s j)) -
                (F (t + s (j + 1) + v j) - zv j * F (t + s (j + 1))) := by
            rw [hshift_eq t]; ring
          rw [hrew]
          exact norm_sub_le _ _
        nlinarith [norm_nonneg (zv j * F (t + s (j + 1)) - zu j * F (t + s j)),
          sq_nonneg (‖F (t + s j + u j) - zu j * F (t + s j)‖ -
            ‖F (t + s (j + 1) + v j) - zv j * F (t + s (j + 1))‖)]
      have hcont_l : ContinuousOn (fun t : ℝ => ‖F (t + s (j + 1)) - w j * F (t + s j)‖ ^ 2) J := by
        have hsj' := abs_le.mp hsj
        have hsj1' := abs_le.mp hsj1
        have h1 : ContinuousOn (fun t : ℝ => F (t + s (j + 1))) J :=
          hFcont.comp (continuousOn_id.add continuousOn_const) (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
        have h2 : ContinuousOn (fun t : ℝ => w j * F (t + s j)) J :=
          continuousOn_const.mul (hFcont.comp (continuousOn_id.add continuousOn_const)
            (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩))
        exact ((h1.sub h2).norm).pow 2
      have hcont_u : ContinuousOn (fun t : ℝ => ‖F (t + s j + u j) - zu j * F (t + s j)‖ ^ 2) J := by
        have hsj' := abs_le.mp hsj
        have h1 : ContinuousOn (fun t : ℝ => F (t + s j + u j)) J :=
          hFcont.comp ((continuousOn_id.add continuousOn_const).add continuousOn_const)
            (fun t ht => ⟨by linarith [ht.1, hujI.1], by linarith [ht.2, hujI.2]⟩)
        have h2 : ContinuousOn (fun t : ℝ => zu j * F (t + s j)) J :=
          continuousOn_const.mul (hFcont.comp (continuousOn_id.add continuousOn_const)
            (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩))
        exact ((h1.sub h2).norm).pow 2
      have hcont_v : ContinuousOn (fun t : ℝ => ‖F (t + s (j + 1) + v j) - zv j * F (t + s (j + 1))‖ ^ 2) J := by
        have hsj1' := abs_le.mp hsj1
        have h1 : ContinuousOn (fun t : ℝ => F (t + s (j + 1) + v j)) J :=
          hFcont.comp ((continuousOn_id.add continuousOn_const).add continuousOn_const)
            (fun t ht => ⟨by linarith [ht.1, hvjI.1], by linarith [ht.2, hvjI.2]⟩)
        have h2 : ContinuousOn (fun t : ℝ => zv j * F (t + s (j + 1))) J :=
          continuousOn_const.mul (hFcont.comp (continuousOn_id.add continuousOn_const)
            (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩))
        exact ((h1.sub h2).norm).pow 2
      have hmono := ix3_setIntegral_mono_add measurableSet_Icc hcont_l.integrableOn_Icc
        (hcont_u.integrableOn_Icc.const_mul 2) (hcont_v.integrableOn_Icc.const_mul 2) (fun t _ => hpw t)
      rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at hmono
      linarith
    refine ⟨Z N, hZ1 N, ?_⟩
    have htelescope : ∀ r : ℕ, ∀ t : ℝ,
        ‖F (t + s r) - Z r * F t‖ ≤ ∑ j ∈ Finset.range r, ‖F (t + s (j + 1)) - w j * F (t + s j)‖ := by
      intro r t
      induction r with
      | zero => simp [s, Z]
      | succ r ih =>
        rw [Finset.sum_range_succ]
        have hZsucc : Z (r + 1) = w r * Z r := by
          dsimp [Z]; rw [Finset.prod_range_succ]; ring
        have hdecomp : F (t + s (r + 1)) - Z (r + 1) * F t =
            (F (t + s (r + 1)) - w r * F (t + s r)) + w r * (F (t + s r) - Z r * F t) := by
          rw [hZsucc]; ring
        rw [hdecomp]
        have htri := norm_add_le (F (t + s (r + 1)) - w r * F (t + s r)) (w r * (F (t + s r) - Z r * F t))
        rw [norm_mul, hw1 r, one_mul] at htri
        linarith
    have hpwN : ∀ t : ℝ, ‖F (t + h) - Z N * F t‖ ^ 2 ≤
        (N : ℝ) * ∑ j ∈ Finset.range N, ‖F (t + s (j + 1)) - w j * F (t + s j)‖ ^ 2 := by
      intro t
      have h1 := htelescope N t
      have hsN : s N = h := hsumN
      rw [hsN] at h1
      have h2 : ‖F (t + h) - Z N * F t‖ ^ 2 ≤
          (∑ j ∈ Finset.range N, ‖F (t + s (j + 1)) - w j * F (t + s j)‖) ^ 2 := by
        nlinarith [norm_nonneg (F (t + h) - Z N * F t)]
      exact le_trans h2 (ix3_sq_sum_le N _)
    have hcont_lhs : ContinuousOn (fun t : ℝ => ‖F (t + h) - Z N * F t‖ ^ 2) J := by
      have h1 : ContinuousOn (fun t : ℝ => F (t + h)) J :=
        hFcont.comp (continuousOn_id.add continuousOn_const) (fun t ht => ⟨by linarith [ht.1, hh.1], by linarith [ht.2, hh.2]⟩)
      have h2 : ContinuousOn (fun t : ℝ => Z N * F t) J :=
        continuousOn_const.mul (hFcont.mono (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩))
      exact ((h1.sub h2).norm).pow 2
    have hcont_term : ∀ j ∈ Finset.range N,
        ContinuousOn (fun t : ℝ => ‖F (t + s (j + 1)) - w j * F (t + s j)‖ ^ 2) J := by
      intro j hj
      have hjN : j < N := Finset.mem_range.mp hj
      have hsj' := abs_le.mp (hpart j (by omega))
      have hsj1' := abs_le.mp (hpart (j + 1) (by omega))
      have h1 : ContinuousOn (fun t : ℝ => F (t + s (j + 1))) J :=
        hFcont.comp (continuousOn_id.add continuousOn_const) (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      have h2 : ContinuousOn (fun t : ℝ => w j * F (t + s j)) J :=
        continuousOn_const.mul (hFcont.comp (continuousOn_id.add continuousOn_const)
          (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩))
      exact ((h1.sub h2).norm).pow 2
    have hint_rhs : MeasureTheory.IntegrableOn
        (fun t : ℝ => (N : ℝ) * ∑ j ∈ Finset.range N, ‖F (t + s (j + 1)) - w j * F (t + s j)‖ ^ 2) J := by
      apply MeasureTheory.Integrable.const_mul
      exact ix3_integrableOn_finset_sum _ (fun j hj => (hcont_term j hj).integrableOn_Icc)
    have hmono := MeasureTheory.setIntegral_mono_on hcont_lhs.integrableOn_Icc hint_rhs
      measurableSet_Icc (fun t _ => hpwN t)
    rw [MeasureTheory.integral_const_mul, ix3_setIntegral_finset_sum _ (fun j hj => (hcont_term j hj).integrableOn_Icc)] at hmono
    have hsum_le : ∑ j ∈ Finset.range N, (∫ t in J, ‖F (t + s (j + 1)) - w j * F (t + s j)‖ ^ 2) ≤
        (N : ℝ) * (4 * E) := by
      calc ∑ j ∈ Finset.range N, (∫ t in J, ‖F (t + s (j + 1)) - w j * F (t + s j)‖ ^ 2)
          ≤ ∑ _j ∈ Finset.range N, (4 * E) :=
            Finset.sum_le_sum (fun j hj => hstep_int j (Finset.mem_range.mp hj))
        _ = (N : ℝ) * (4 * E) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hmul := mul_le_mul_of_nonneg_left hsum_le (Nat.cast_nonneg N)
    dsimp [E₁]
    nlinarith
  have hZ_choice : ∀ h : ℝ, ∃ z : ℂ, ‖z‖ = 1 ∧
      (h ∈ Set.Icc (0 : ℝ) (1 / 100) → (∫ t in J, ‖F (t + h) - z * F t‖ ^ 2) ≤ E₁) := by
    intro h
    by_cases hh : h ∈ Set.Icc (0 : ℝ) (1 / 100)
    · obtain ⟨z, hz1, hzE⟩ := hZ_exists h hh
      exact ⟨z, hz1, fun _ => hzE⟩
    · exact ⟨1, norm_one, fun h0 => absurd h0 hh⟩
  choose Z hZ_norm hZ_int using hZ_choice
  exact ⟨Z, hZ_norm, hZ_int⟩

set_option maxHeartbeats 800000 in
lemma ix3_A_stability
    (B E₁ : ℝ) (hB1 : 1 ≤ B) (hE₁0 : 0 ≤ E₁) (hE_big : E₁ < 1 / (10 ^ 8 : ℝ))
    (K : ℕ) (hK_pos : 0 < K) (δ : ℝ) (hδ_pos : 0 < δ) (h2Kδ : (2 : ℝ) ^ K * δ = 1 / 100)
    (G : ℝ → ℂ) (W : ℝ → ℂ)
    (hG_norm : ∀ x ∈ Set.Icc 0 (Real.log (5 / 4 : ℝ)), ‖G x‖ = 1)
    (hG_lip : ∀ x ∈ Set.Icc 0 (Real.log (5 / 4 : ℝ)), ∀ y ∈ Set.Icc 0 (Real.log (5 / 4 : ℝ)),
      ‖G x - G y‖ ≤ 601 * B * |x - y|)
    (hG_cont : ContinuousOn G (Set.Icc 0 (Real.log (5 / 4 : ℝ))))
    (hW_norm : ∀ h, ‖W h‖ = 1)
    (hG_int : ∀ h ∈ Set.Icc (0 : ℝ) (1 / 100),
      (∫ t in Set.Icc (1 / 25 : ℝ) (Real.log (5 / 4 : ℝ) - 1 / 25),
        ‖G (t + h) - W h * G t‖ ^ 2) ≤ E₁)
    (hW_dyadic : ∀ m ≤ K, ‖W ((2 : ℝ) ^ m * δ) - 1‖ ≤ 2 * (10 * Real.sqrt E₁))
    (hW_hom : ∀ h₁ h₂ : ℝ, 0 ≤ h₁ → 0 ≤ h₂ → h₁ + h₂ ≤ 1 / 100 →
      ‖W (h₁ + h₂) - W h₁ * W h₂‖ ≤ 10 * Real.sqrt E₁)
    (hW_small_δ : ∀ h ∈ Set.Icc (0 : ℝ) δ, ‖W h - 1‖ ≤ 1 / 50 + 1 / 20) :
    ∀ h ∈ Set.Icc (0 : ℝ) (1 / 100),
      (∫ t in Set.Icc (1 / 25 : ℝ) (Real.log (5 / 4 : ℝ) - 1 / 25),
        ‖G (t + h) - G t‖ ^ 2) ≤ 300000 * E₁ := by
  obtain ⟨L, hL_def⟩ : ∃ L : ℝ, L = Real.log (5 / 4 : ℝ) := ⟨_, rfl⟩
  rw [← hL_def] at hG_norm hG_lip hG_cont hG_int ⊢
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
  have hJ_len_ge : (1 / 10 : ℝ) ≤ (L - 1 / 25) - (1 / 25) := by linarith
  obtain ⟨ε, hε_def⟩ : ∃ ε : ℝ, ε = 10 * Real.sqrt E₁ := ⟨_, rfl⟩
  rw [← hε_def] at hW_dyadic hW_hom
  have hε0 : 0 ≤ ε := by rw [hε_def]; positivity
  have hε_small : ε ≤ 1 / 1000 := by
    rw [hε_def]
    have h1 : Real.sqrt E₁ ≤ 1 / 10000 := by
      rw [Real.sqrt_le_left (by norm_num)]
      linarith
    linarith
  obtain ⟨lenJ, hlenJ_def⟩ : ∃ lenJ : ℝ, lenJ = (L - 1 / 25) - (1 / 25) := ⟨_, rfl⟩
  have hlenJ_pos : 0 < lenJ := by linarith
  obtain ⟨A, hA_def⟩ : ∃ A : ℝ → ℂ, A = fun h => (lenJ⁻¹ : ℝ) • ∫ t in J, G (t + h) * star (G t) := ⟨_, rfl⟩
  have hA_norm_le : ∀ h ∈ Set.Icc (0 : ℝ) (1 / 100), ‖A h‖ ≤ 1 := by
    intro h hh
    rw [hA_def]
    dsimp only
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hlenJ_pos))]
    have hint_le : ‖∫ t in J, G (t + h) * star (G t)‖ ≤ ∫ _t in J, (1 : ℝ) := by
      refine le_trans (MeasureTheory.norm_integral_le_integral_norm _) ?_
      apply MeasureTheory.setIntegral_mono_on
      · have h1 : ContinuousOn (fun t : ℝ => G (t + h)) J :=
          hG_cont.comp (continuousOn_id.add continuousOn_const) (fun t ht => ⟨by linarith [ht.1, hh.1], by linarith [ht.2, hh.2]⟩)
        have h2 : ContinuousOn (fun t : ℝ => star (G t)) J :=
          continuous_star.comp_continuousOn (hG_cont.mono (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩))
        exact ((h1.mul h2).norm).integrableOn_Icc
      · exact MeasureTheory.integrableOn_const (by rw [Real.volume_Icc]; simp)
      · exact measurableSet_Icc
      · intro t ht
        rw [norm_mul, norm_star, hG_norm (t + h) ⟨by linarith [ht.1, hh.1], by linarith [ht.2, hh.2]⟩,
          hG_norm t ⟨by linarith [ht.1], by linarith [ht.2]⟩, mul_one]
    rw [ix3_setIntegral_Icc_const (1 / 25 : ℝ) (L - 1 / 25) 1 (by linarith), mul_one, ← hlenJ_def] at hint_le
    have hmul := mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr (le_of_lt hlenJ_pos))
    rwa [inv_mul_cancel₀ (ne_of_gt hlenJ_pos)] at hmul
  have hA_near_W : ∀ h ∈ Set.Icc (0 : ℝ) (1 / 100), ‖A h - W h‖ ≤ ε := by
    intro h hh
    have hcont_diff : ContinuousOn (fun t : ℝ => (G (t + h) - W h * G t) * star (G t)) J := by
      have h1 : ContinuousOn (fun t : ℝ => G (t + h)) J :=
        hG_cont.comp (continuousOn_id.add continuousOn_const) (fun t ht => ⟨by linarith [ht.1, hh.1], by linarith [ht.2, hh.2]⟩)
      have h2 : ContinuousOn (fun t : ℝ => G t) J :=
        hG_cont.mono (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      exact (h1.sub (continuousOn_const.mul h2)).mul (continuous_star.comp_continuousOn h2)
    have hW_int : (lenJ⁻¹ : ℝ) • (∫ t in J, (W h * G t) * star (G t)) = W h := by
      have hpw : ∀ t ∈ J, (W h * G t) * star (G t) = W h := by
        intro t ht
        have hmul : G t * star (G t) = (1 : ℂ) := by
          rw [mul_comm, Complex.star_def, Complex.conj_mul', hG_norm t ⟨by linarith [ht.1], by linarith [ht.2]⟩]
          norm_num
        rw [mul_assoc, hmul, mul_one]
      rw [MeasureTheory.setIntegral_congr_fun measurableSet_Icc hpw, MeasureTheory.setIntegral_const,
        MeasureTheory.Measure.real_def, Real.volume_Icc, ← hlenJ_def, ENNReal.toReal_ofReal (le_of_lt hlenJ_pos),
        smul_smul, inv_mul_cancel₀ (ne_of_gt hlenJ_pos), one_smul]
    have hdiff_eq : A h - W h = (lenJ⁻¹ : ℝ) • ∫ t in J, (G (t + h) - W h * G t) * star (G t) := by
      rw [hA_def]
      dsimp only
      conv_lhs => rw [← hW_int]
      rw [← smul_sub, ← MeasureTheory.integral_sub]
      · congr 1; congr 1; ext t; ring
      · have h1 : ContinuousOn (fun t : ℝ => G (t + h)) J :=
          hG_cont.comp (continuousOn_id.add continuousOn_const) (fun t ht => ⟨by linarith [ht.1, hh.1], by linarith [ht.2, hh.2]⟩)
        have h2 : ContinuousOn (fun t : ℝ => star (G t)) J :=
          continuous_star.comp_continuousOn (hG_cont.mono (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩))
        exact (h1.mul h2).integrableOn_Icc
      · have h2 : ContinuousOn (fun t : ℝ => G t) J :=
          hG_cont.mono (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
        exact ((continuousOn_const.mul h2).mul (continuous_star.comp_continuousOn h2)).integrableOn_Icc
    rw [hdiff_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hlenJ_pos))]
    have hnorm_le : ‖∫ t in J, (G (t + h) - W h * G t) * star (G t)‖ ≤
        ∫ t in J, ‖G (t + h) - W h * G t‖ := by
      refine le_trans (MeasureTheory.norm_integral_le_integral_norm _) ?_
      apply le_of_eq
      apply MeasureTheory.setIntegral_congr_fun measurableSet_Icc
      intro t ht
      dsimp only
      rw [norm_mul, norm_star, hG_norm t ⟨by linarith [ht.1], by linarith [ht.2]⟩, mul_one]
    have hcs : ∀ α : ℝ, 0 < α → (∫ t in J, ‖G (t + h) - W h * G t‖) ≤
        (α / 2) * lenJ + (1 / (2 * α)) * E₁ := by
      intro α hα
      have hcont_n : ContinuousOn (fun t : ℝ => ‖G (t + h) - W h * G t‖) J := by
        have h1 : ContinuousOn (fun t : ℝ => G (t + h)) J :=
          hG_cont.comp (continuousOn_id.add continuousOn_const) (fun t ht => ⟨by linarith [ht.1, hh.1], by linarith [ht.2, hh.2]⟩)
        have h2 : ContinuousOn (fun t : ℝ => W h * G t) J :=
          continuousOn_const.mul (hG_cont.mono (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩))
        exact (h1.sub h2).norm
      have hpw : ∀ t ∈ J, ‖G (t + h) - W h * G t‖ ≤ α / 2 + (1 / (2 * α)) * ‖G (t + h) - W h * G t‖ ^ 2 := by
        intro t _
        have hsq : 0 ≤ (α - ‖G (t + h) - W h * G t‖) ^ 2 / (2 * α) := by positivity
        have h1 : (α - ‖G (t + h) - W h * G t‖) ^ 2 / (2 * α) =
            α / 2 - ‖G (t + h) - W h * G t‖ + (1 / (2 * α)) * ‖G (t + h) - W h * G t‖ ^ 2 := by
          field_simp [ne_of_gt hα]; ring
        linarith
      have hmono := ix3_setIntegral_mono_add measurableSet_Icc hcont_n.integrableOn_Icc
        (MeasureTheory.integrableOn_const (by rw [Real.volume_Icc]; simp))
        ((hcont_n.pow 2).integrableOn_Icc.const_mul (1 / (2 * α))) hpw
      rw [ix3_setIntegral_Icc_const (1 / 25 : ℝ) (L - 1 / 25) (α / 2) (by linarith),
        MeasureTheory.integral_const_mul] at hmono
      have h2 := hG_int h hh
      have h3 : (1 / (2 * α)) * (∫ t in J, ‖G (t + h) - W h * G t‖ ^ 2) ≤ (1 / (2 * α)) * E₁ :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      simp only [Pi.pow_apply] at hmono
      rw [← hlenJ_def] at hmono
      linarith
    by_cases hE₁_zero : E₁ = 0
    · have h0 : ∫ t in J, ‖G (t + h) - W h * G t‖ ≤ 0 := by
        by_contra hpos
        push Not at hpos
        set I := ∫ t in J, ‖G (t + h) - W h * G t‖
        have h1 := hcs (I / lenJ) (div_pos hpos hlenJ_pos)
        rw [hE₁_zero, mul_zero, add_zero] at h1
        have h2 : I / lenJ / 2 * lenJ = I / 2 := by field_simp [ne_of_gt hlenJ_pos]
        linarith
      have h0' : ‖∫ t in J, (G (t + h) - W h * G t) * star (G t)‖ = 0 :=
        le_antisymm (le_trans hnorm_le h0) (norm_nonneg _)
      rw [h0', mul_zero]
      exact hε0
    · have hE₁_pos : 0 < E₁ := lt_of_le_of_ne hE₁0 (Ne.symm hE₁_zero)
      set α : ℝ := Real.sqrt (E₁ / lenJ)
      have hα_pos : 0 < α := Real.sqrt_pos.mpr (div_pos hE₁_pos hlenJ_pos)
      have h1 := hcs α hα_pos
      have h2 : (α / 2) * lenJ + (1 / (2 * α)) * E₁ = Real.sqrt (E₁ * lenJ) := by
        have hsq : α * α = E₁ / lenJ := Real.mul_self_sqrt (by positivity)
        have hsq2 : α * lenJ = Real.sqrt (E₁ * lenJ) := by
          conv_lhs => rw [← Real.sqrt_sq (le_of_lt hlenJ_pos)]
          rw [← Real.sqrt_mul (by positivity)]
          congr 1; field_simp [ne_of_gt hlenJ_pos]
        have h3 : (1 / (2 * α)) * E₁ = (α / 2) * lenJ := by
          field_simp [ne_of_gt hα_pos, ne_of_gt hlenJ_pos] at hsq ⊢
          nlinarith
        linarith
      rw [h2] at h1
      have h3 : lenJ⁻¹ * ‖∫ t in J, (G (t + h) - W h * G t) * star (G t)‖ ≤ lenJ⁻¹ * Real.sqrt (E₁ * lenJ) :=
        mul_le_mul_of_nonneg_left (le_trans hnorm_le h1) (inv_nonneg.mpr (le_of_lt hlenJ_pos))
      have h4 : lenJ⁻¹ * Real.sqrt (E₁ * lenJ) ≤ ε := by
        have hsq_le : (lenJ⁻¹ * Real.sqrt (E₁ * lenJ)) ^ 2 ≤ ε ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity), hε_def, mul_pow, Real.sq_sqrt hE₁0]
          have h1' : (lenJ⁻¹) ^ 2 * (E₁ * lenJ) = E₁ / lenJ := by
            field_simp [ne_of_gt hlenJ_pos]
          rw [h1']
          rw [div_le_iff₀ hlenJ_pos]
          nlinarith
        nlinarith [mul_nonneg (inv_nonneg.mpr (le_of_lt hlenJ_pos)) (Real.sqrt_nonneg (E₁ * lenJ))]
      exact le_trans h3 h4
  have hA_cont : ContinuousOn A (Set.Icc (0 : ℝ) (1 / 100)) := by
    intro h hh
    rw [Metric.continuousWithinAt_iff]
    intro ε' hε'
    refine ⟨ε' / (601 * B), div_pos hε' (by positivity), ?_⟩
    intro h' hh' hdist
    rw [Real.dist_eq] at hdist
    rw [dist_eq_norm]
    have hdiff : A h' - A h = (lenJ⁻¹ : ℝ) • ∫ t in J, (G (t + h') - G (t + h)) * star (G t) := by
      rw [hA_def]
      dsimp only
      rw [← smul_sub, ← MeasureTheory.integral_sub]
      · congr 1; congr 1; ext t; ring
      · have h1 : ContinuousOn (fun t : ℝ => G (t + h')) J :=
          hG_cont.comp (continuousOn_id.add continuousOn_const) (fun t ht => ⟨by linarith [ht.1, hh'.1], by linarith [ht.2, hh'.2]⟩)
        have h2 : ContinuousOn (fun t : ℝ => star (G t)) J :=
          continuous_star.comp_continuousOn (hG_cont.mono (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩))
        exact (h1.mul h2).integrableOn_Icc
      · have h1 : ContinuousOn (fun t : ℝ => G (t + h)) J :=
          hG_cont.comp (continuousOn_id.add continuousOn_const) (fun t ht => ⟨by linarith [ht.1, hh.1], by linarith [ht.2, hh.2]⟩)
        have h2 : ContinuousOn (fun t : ℝ => star (G t)) J :=
          continuous_star.comp_continuousOn (hG_cont.mono (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩))
        exact (h1.mul h2).integrableOn_Icc
    rw [hdiff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hlenJ_pos))]
    have hint_le : ‖∫ t in J, (G (t + h') - G (t + h)) * star (G t)‖ ≤ ∫ _t in J, (601 * B * |h' - h|) := by
      refine le_trans (MeasureTheory.norm_integral_le_integral_norm _) ?_
      apply MeasureTheory.setIntegral_mono_on
      · have h1 : ContinuousOn (fun t : ℝ => G (t + h')) J :=
          hG_cont.comp (continuousOn_id.add continuousOn_const) (fun t ht => ⟨by linarith [ht.1, hh'.1], by linarith [ht.2, hh'.2]⟩)
        have h2 : ContinuousOn (fun t : ℝ => G (t + h)) J :=
          hG_cont.comp (continuousOn_id.add continuousOn_const) (fun t ht => ⟨by linarith [ht.1, hh.1], by linarith [ht.2, hh.2]⟩)
        have h3 : ContinuousOn (fun t : ℝ => star (G t)) J :=
          continuous_star.comp_continuousOn (hG_cont.mono (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩))
        exact (((h1.sub h2).mul h3).norm).integrableOn_Icc
      · exact MeasureTheory.integrableOn_const (by rw [Real.volume_Icc]; simp)
      · exact measurableSet_Icc
      · intro t ht
        rw [norm_mul, norm_star, hG_norm t ⟨by linarith [ht.1], by linarith [ht.2]⟩, mul_one]
        have hlip := hG_lip (t + h') ⟨by linarith [ht.1, hh'.1], by linarith [ht.2, hh'.2]⟩
          (t + h) ⟨by linarith [ht.1, hh.1], by linarith [ht.2, hh.2]⟩
        have hsub : (t + h') - (t + h) = h' - h := by ring
        rwa [hsub] at hlip
    rw [ix3_setIntegral_Icc_const (1 / 25 : ℝ) (L - 1 / 25) _ (by linarith), ← hlenJ_def] at hint_le
    have hmul := mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr (le_of_lt hlenJ_pos))
    have hcancel : lenJ⁻¹ * (lenJ * (601 * B * |h' - h|)) = 601 * B * |h' - h| := by
      rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hlenJ_pos), one_mul]
    rw [hcancel] at hmul
    have hlt : 601 * B * |h' - h| < ε' := (lt_div_iff₀' (by positivity)).mp hdist
    linarith
  have hA_norm_lo : ∀ h ∈ Set.Icc (0 : ℝ) (1 / 100), 1 - ε ≤ ‖A h‖ := by
    intro h hh
    have h1 := norm_sub_norm_le (W h) (A h)
    rw [hW_norm h, norm_sub_rev] at h1
    linarith [hA_near_W h hh]
  have hA_hom : ∀ h₁ h₂ : ℝ, 0 ≤ h₁ → 0 ≤ h₂ → h₁ + h₂ ≤ 1 / 100 →
      ‖A (h₁ + h₂) - A h₁ * A h₂‖ ≤ 4 * ε := by
    intro h₁ h₂ hh1 hh2 hh12
    have hdecomp : A (h₁ + h₂) - A h₁ * A h₂ =
        (A (h₁ + h₂) - W (h₁ + h₂)) + (W (h₁ + h₂) - W h₁ * W h₂) +
        (W h₁ - A h₁) * W h₂ + A h₁ * (W h₂ - A h₂) := by ring
    rw [hdecomp]
    have h1 := norm_add_le ((A (h₁ + h₂) - W (h₁ + h₂)) + (W (h₁ + h₂) - W h₁ * W h₂) +
      (W h₁ - A h₁) * W h₂) (A h₁ * (W h₂ - A h₂))
    have h2 := norm_add_le ((A (h₁ + h₂) - W (h₁ + h₂)) + (W (h₁ + h₂) - W h₁ * W h₂))
      ((W h₁ - A h₁) * W h₂)
    have h3 := norm_add_le (A (h₁ + h₂) - W (h₁ + h₂)) (W (h₁ + h₂) - W h₁ * W h₂)
    rw [norm_mul, hW_norm h₂, mul_one, norm_sub_rev (W h₁) (A h₁)] at h2
    rw [norm_mul, norm_sub_rev (W h₂) (A h₂)] at h1
    have hA1 := hA_norm_le h₁ ⟨hh1, by linarith⟩
    have hA1_mul : ‖A h₁‖ * ‖A h₂ - W h₂‖ ≤ ε := by
      have := hA_near_W h₂ ⟨hh2, by linarith⟩
      nlinarith [norm_nonneg (A h₂ - W h₂)]
    linarith [hA_near_W (h₁ + h₂) ⟨by linarith, hh12⟩, hW_hom h₁ h₂ hh1 hh2 hh12,
      hA_near_W h₁ ⟨hh1, by linarith⟩]
  have hA_dyadic : ∀ m ≤ K, ‖A ((2 : ℝ) ^ m * δ) - 1‖ ≤ 3 * ε := by
    intro m hm
    have hmem : (2 : ℝ) ^ m * δ ∈ Set.Icc (0 : ℝ) (1 / 100) := by
      refine ⟨by positivity, ?_⟩
      have h1 : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ K := by exact_mod_cast Nat.pow_le_pow_right (by norm_num) hm
      rw [← h2Kδ]
      exact mul_le_mul_of_nonneg_right h1 (le_of_lt hδ_pos)
    have htri : ‖A ((2 : ℝ) ^ m * δ) - 1‖ ≤ ‖A ((2 : ℝ) ^ m * δ) - W ((2 : ℝ) ^ m * δ)‖ +
        ‖W ((2 : ℝ) ^ m * δ) - 1‖ := by
      have : A ((2 : ℝ) ^ m * δ) - 1 = (A ((2 : ℝ) ^ m * δ) - W ((2 : ℝ) ^ m * δ)) + (W ((2 : ℝ) ^ m * δ) - 1) := by ring
      rw [this]; exact norm_add_le _ _
    linarith [hA_near_W _ hmem, hW_dyadic m hm]
  have hA_small_δ : ∀ h ∈ Set.Icc (0 : ℝ) δ, ‖A h - 1‖ < 1 / 4 := by
    intro h hh
    have hmem : h ∈ Set.Icc (0 : ℝ) (1 / 100) :=
      ⟨hh.1, le_trans hh.2 (by rw [← h2Kδ]; nlinarith [show (1 : ℝ) ≤ (2 : ℝ) ^ K by exact_mod_cast Nat.one_le_two_pow])⟩
    have hWh := hW_small_δ h hh
    have htri : ‖A h - 1‖ ≤ ‖A h - W h‖ + ‖W h - 1‖ := by
      have : A h - 1 = (A h - W h) + (W h - 1) := by ring
      rw [this]; exact norm_add_le _ _
    linarith [hA_near_W h hmem]
  have hA_lt_quarter : ∀ h ∈ Set.Icc (0 : ℝ) (1 / 100), ‖A h - 1‖ < 1 / 4 := by
    by_contra hnot
    push Not at hnot
    let Sbad : Set ℝ := {h ∈ Set.Icc (0 : ℝ) (1 / 100) | (1 / 4 : ℝ) ≤ ‖A h - 1‖}
    have hSbad_ne : Sbad.Nonempty := by
      rcases hnot with ⟨h, hh, hge⟩
      exact ⟨h, hh, hge⟩
    have hSbad_comp : IsCompact Sbad := by
      have hcont_n : ContinuousOn (fun h => ‖A h - 1‖) (Set.Icc (0 : ℝ) (1 / 100)) :=
        (hA_cont.sub continuousOn_const).norm
      have hclosed : IsClosed Sbad :=
        hcont_n.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Ici (a := (1 / 4 : ℝ)))
      exact isCompact_Icc.of_isClosed_subset hclosed (fun x hx => hx.1)
    obtain ⟨x₀, hx₀_mem, hx₀_min⟩ := hSbad_comp.exists_isMinOn hSbad_ne continuousOn_id
    have hx₀_Icc : x₀ ∈ Set.Icc (0 : ℝ) (1 / 100) := hx₀_mem.1
    have hx₀_ge : (1 / 4 : ℝ) ≤ ‖A x₀ - 1‖ := hx₀_mem.2
    have hδ_lt_x₀ : δ < x₀ := by
      by_contra hle
      push Not at hle
      have := hA_small_δ x₀ ⟨hx₀_Icc.1, hle⟩
      linarith
    have hx₀_eq : ‖A x₀ - 1‖ = 1 / 4 := by
      by_contra hne
      have hgt : (1 / 4 : ℝ) < ‖A x₀ - 1‖ := lt_of_le_of_ne hx₀_ge (Ne.symm hne)
      have hA0 : ‖A 0 - 1‖ < 1 / 4 := hA_small_δ 0 ⟨le_refl 0, le_of_lt hδ_pos⟩
      have hcont_n : ContinuousOn (fun h => ‖A h - 1‖) (Set.Icc 0 x₀) :=
        ((hA_cont.sub continuousOn_const).norm).mono (Set.Icc_subset_Icc_right hx₀_Icc.2)
      have hmem_ivt : (1 / 4 : ℝ) ∈ Set.Icc ‖A 0 - 1‖ ‖A x₀ - 1‖ := ⟨le_of_lt hA0, le_of_lt hgt⟩
      obtain ⟨x₁, hx₁_Icc, hx₁_eq⟩ := intermediate_value_Icc hx₀_Icc.1 hcont_n hmem_ivt
      have hx₁_bad : x₁ ∈ Sbad := ⟨⟨hx₁_Icc.1, le_trans hx₁_Icc.2 hx₀_Icc.2⟩, le_of_eq hx₁_eq.symm⟩
      have hx₀_le_x₁ : x₀ ≤ x₁ := hx₀_min hx₁_bad
      have hx₁_eq_x₀ : x₁ = x₀ := le_antisymm hx₁_Icc.2 hx₀_le_x₁
      rw [hx₁_eq_x₀] at hx₁_eq
      linarith
    have hle_x₀ : ∀ x ∈ Set.Icc (0 : ℝ) x₀, ‖A x - 1‖ ≤ 1 / 4 := by
      intro x hx
      by_cases hxe : x = x₀
      · rw [hxe, hx₀_eq]
      · have hlt : x < x₀ := lt_of_le_of_ne hx.2 hxe
        by_contra hbig
        push Not at hbig
        have hx_bad : x ∈ Sbad := ⟨⟨hx.1, le_trans hx.2 hx₀_Icc.2⟩, le_of_lt hbig⟩
        have hmin : x₀ ≤ x := hx₀_min hx_bad
        linarith
    let Sm := (Finset.range K).filter (fun m => (2 : ℝ) ^ m * δ < x₀)
    have h0_Sm : 0 ∈ Sm := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hK_pos, ?_⟩
      simpa using hδ_lt_x₀
    let m := Sm.max' ⟨0, h0_Sm⟩
    have hm_mem : m ∈ Sm := Finset.max'_mem Sm ⟨0, h0_Sm⟩
    have hm_lt_K : m < K := Finset.mem_range.mp (Finset.mem_filter.mp hm_mem).1
    have h2m_lt : (2 : ℝ) ^ m * δ < x₀ := (Finset.mem_filter.mp hm_mem).2
    have hx₀_le_2m1 : x₀ ≤ (2 : ℝ) ^ (m + 1) * δ := by
      by_cases hmK : m + 1 = K
      · rw [hmK, h2Kδ]; exact hx₀_Icc.2
      · by_contra hgt
        push Not at hgt
        have hm1_Sm : m + 1 ∈ Sm := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hgt⟩
        have hle := Finset.le_max' Sm (m + 1) hm1_Sm
        omega
    set y := (2 : ℝ) ^ m * δ
    set r := x₀ - y
    have hr_pos : 0 < r := by linarith
    have h2r_le : 2 * r ≤ x₀ := by
      have : (2 : ℝ) ^ (m + 1) * δ = 2 * y := by dsimp [y]; rw [pow_succ]; ring
      linarith
    have hy_Icc : y ∈ Set.Icc (0 : ℝ) (1 / 100) := ⟨by positivity, le_trans (le_of_lt h2m_lt) hx₀_Icc.2⟩
    have hr_Icc : r ∈ Set.Icc (0 : ℝ) (1 / 100) := ⟨le_of_lt hr_pos, by linarith [hx₀_Icc.2]⟩
    have h2r_Icc : 2 * r ∈ Set.Icc (0 : ℝ) (1 / 100) := ⟨by linarith, le_trans h2r_le hx₀_Icc.2⟩
    have hy_sub : ‖A y - 1‖ ≤ 1 / 4 := hle_x₀ y ⟨by positivity, le_of_lt h2m_lt⟩
    have hr_sub : ‖A r - 1‖ ≤ 1 / 4 := hle_x₀ r ⟨le_of_lt hr_pos, by linarith⟩
    have h2r_sub : ‖A (2 * r) - 1‖ ≤ 1 / 4 := hle_x₀ (2 * r) ⟨by linarith, h2r_le⟩
    have hadd1 := ix3_arg_add_approx (A y) (A r) (A x₀) ε hε0 (by linarith)
      hy_sub hr_sub (le_of_eq hx₀_eq)
      (hA_norm_lo y hy_Icc) (hA_norm_le y hy_Icc)
      (hA_norm_lo r hr_Icc) (hA_norm_le r hr_Icc)
      (hA_norm_lo x₀ hx₀_Icc) (hA_norm_le x₀ hx₀_Icc)
      (by have : y + r = x₀ := by dsimp [r]; ring
          rw [← this]; exact hA_hom y r hy_Icc.1 hr_Icc.1 (by rw [this]; exact hx₀_Icc.2))
    have hadd2 := ix3_arg_add_approx (A r) (A r) (A (2 * r)) ε hε0 (by linarith)
      hr_sub hr_sub h2r_sub
      (hA_norm_lo r hr_Icc) (hA_norm_le r hr_Icc)
      (hA_norm_lo r hr_Icc) (hA_norm_le r hr_Icc)
      (hA_norm_lo (2 * r) h2r_Icc) (hA_norm_le (2 * r) h2r_Icc)
      (by have : r + r = 2 * r := by ring
          rw [← this]; exact hA_hom r r hr_Icc.1 hr_Icc.1 (by rw [this]; exact h2r_Icc.2))
    have harg_y : |Complex.arg (A y)| ≤ 12 * ε := by
      have h1 := ix3_abs_arg_le_of_near_one (A y) hy_sub
      have h2 := hA_dyadic m (le_of_lt hm_lt_K)
      linarith
    have harg_x₀_ge : 1 / 4 - ε ≤ |Complex.arg (A x₀)| := by
      have h := ix3_abs_arg_ge_of_norm_sub_one (A x₀) ε hε0 (by linarith) (hA_norm_lo x₀ hx₀_Icc) (hA_norm_le x₀ hx₀_Icc)
      rw [hx₀_eq] at h
      exact h
    have harg_2r_le : |Complex.arg (A (2 * r))| ≤ (4 / 3 : ℝ) * (1 / 4 + ε) := by
      have h := ix3_abs_arg_le_four_thirds (A (2 * r)) ε hε0 (by linarith) h2r_sub
        (hA_norm_lo (2 * r) h2r_Icc) (hA_norm_le (2 * r) h2r_Icc)
      linarith
    have harg_r_ge : |Complex.arg (A x₀)| - 26 * ε ≤ |Complex.arg (A r)| := by
      have h1 := abs_le.mp hadd1
      have h2 := abs_le.mp harg_y
      rcases le_or_gt 0 (Complex.arg (A x₀)) with hx | hx
      · rw [abs_of_nonneg hx]
        have hr_ge : Complex.arg (A x₀) - 26 * ε ≤ Complex.arg (A r) := by linarith
        linarith [le_abs_self (Complex.arg (A r))]
      · rw [abs_of_neg hx]
        have hr_le : Complex.arg (A r) ≤ Complex.arg (A x₀) + 26 * ε := by linarith
        linarith [neg_le_abs (Complex.arg (A r))]
    have harg_2r_ge : 2 * |Complex.arg (A r)| - 14 * ε ≤ |Complex.arg (A (2 * r))| := by
      have h1 := abs_le.mp hadd2
      rcases le_or_gt 0 (Complex.arg (A r)) with hr | hr
      · rw [abs_of_nonneg hr]
        linarith [le_abs_self (Complex.arg (A (2 * r)))]
      · rw [abs_of_neg hr]
        linarith [neg_le_abs (Complex.arg (A (2 * r)))]
    linarith
  have hA_arg_small : ∀ h ∈ Set.Icc (0 : ℝ) (1 / 100), |Complex.arg (A h)| ≤ 70 * ε := by
    have harg_cont : ContinuousOn (fun h => |Complex.arg (A h)|) (Set.Icc (0 : ℝ) (1 / 100)) := by
      have hcont_arg : ContinuousOn (fun h => Complex.arg (A h)) (Set.Icc (0 : ℝ) (1 / 100)) := by
        intro h hh
        have hlt := hA_lt_quarter h hh
        have hre : 0 < (A h).re := by
          have h1 : |(A h - 1).re| ≤ ‖A h - 1‖ := Complex.abs_re_le_norm _
          simp only [Complex.sub_re, Complex.one_re] at h1
          linarith [(abs_le.mp h1).1]
        have hslit : A h ∈ Complex.slitPlane := Or.inl hre
        exact (Complex.continuousAt_arg hslit).comp_continuousWithinAt (hA_cont h hh)
      exact hcont_arg.abs
    obtain ⟨x_max, hx_mem, hx_max⟩ :=
      isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr (by norm_num : (0 : ℝ) ≤ 1 / 100)) harg_cont
    set M := |Complex.arg (A x_max)|
    have hM_le : M ≤ 70 * ε := by
      by_cases hhalf : x_max ≤ 1 / 200
      · have h2x_mem : 2 * x_max ∈ Set.Icc (0 : ℝ) (1 / 100) := ⟨by linarith [hx_mem.1], by linarith⟩
        have hadd := ix3_arg_add_approx (A x_max) (A x_max) (A (2 * x_max)) ε hε0 (by linarith)
          (le_of_lt (hA_lt_quarter x_max hx_mem)) (le_of_lt (hA_lt_quarter x_max hx_mem))
          (le_of_lt (hA_lt_quarter (2 * x_max) h2x_mem))
          (hA_norm_lo x_max hx_mem) (hA_norm_le x_max hx_mem)
          (hA_norm_lo x_max hx_mem) (hA_norm_le x_max hx_mem)
          (hA_norm_lo (2 * x_max) h2x_mem) (hA_norm_le (2 * x_max) h2x_mem)
          (by have : x_max + x_max = 2 * x_max := by ring
              rw [← this]; exact hA_hom x_max x_max hx_mem.1 hx_mem.1 (by linarith))
        have h2M : 2 * M - 14 * ε ≤ |Complex.arg (A (2 * x_max))| := by
          have h1 := abs_le.mp hadd
          rcases le_or_gt 0 (Complex.arg (A x_max)) with h0 | h0
          · dsimp [M]; rw [abs_of_nonneg h0]; linarith [le_abs_self (Complex.arg (A (2 * x_max)))]
          · dsimp [M]; rw [abs_of_neg h0]; linarith [neg_le_abs (Complex.arg (A (2 * x_max)))]
        have hleM : |Complex.arg (A (2 * x_max))| ≤ M := hx_max h2x_mem
        linarith
      · push Not at hhalf
        set r := (1 / 100 : ℝ) - x_max
        have hr_def : r = 1 / 100 - x_max := rfl
        have hr_mem : r ∈ Set.Icc (0 : ℝ) (1 / 100) := ⟨by linarith [hx_mem.2], by linarith [hx_mem.1]⟩
        have h2r_mem : 2 * r ∈ Set.Icc (0 : ℝ) (1 / 100) := ⟨by linarith [hx_mem.2], by linarith⟩
        have h100_mem : (1 / 100 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 100) := ⟨by norm_num, le_refl _⟩
        have hadd1 := ix3_arg_add_approx (A x_max) (A r) (A (1 / 100)) ε hε0 (by linarith)
          (le_of_lt (hA_lt_quarter x_max hx_mem)) (le_of_lt (hA_lt_quarter r hr_mem))
          (le_of_lt (hA_lt_quarter (1 / 100) h100_mem))
          (hA_norm_lo x_max hx_mem) (hA_norm_le x_max hx_mem)
          (hA_norm_lo r hr_mem) (hA_norm_le r hr_mem)
          (hA_norm_lo (1 / 100) h100_mem) (hA_norm_le (1 / 100) h100_mem)
          (by have : x_max + r = 1 / 100 := by dsimp [r]; ring
              rw [← this]; exact hA_hom x_max r hx_mem.1 hr_mem.1 (by rw [this]))
        have hadd2 := ix3_arg_add_approx (A r) (A r) (A (2 * r)) ε hε0 (by linarith)
          (le_of_lt (hA_lt_quarter r hr_mem)) (le_of_lt (hA_lt_quarter r hr_mem))
          (le_of_lt (hA_lt_quarter (2 * r) h2r_mem))
          (hA_norm_lo r hr_mem) (hA_norm_le r hr_mem)
          (hA_norm_lo r hr_mem) (hA_norm_le r hr_mem)
          (hA_norm_lo (2 * r) h2r_mem) (hA_norm_le (2 * r) h2r_mem)
          (by have : r + r = 2 * r := by ring
              rw [← this]; exact hA_hom r r hr_mem.1 hr_mem.1 (by linarith [h2r_mem.2]))
        have harg_100 : |Complex.arg (A (1 / 100))| ≤ 12 * ε := by
          have h1 := ix3_abs_arg_le_of_near_one (A (1 / 100)) (le_of_lt (hA_lt_quarter (1 / 100) h100_mem))
          have h2 := hA_dyadic K (le_refl K)
          rw [h2Kδ] at h2
          linarith
        have harg_r : M - 26 * ε ≤ |Complex.arg (A r)| := by
          have h1 := abs_le.mp hadd1
          have h2 := abs_le.mp harg_100
          rcases le_or_gt 0 (Complex.arg (A x_max)) with h0 | h0
          · dsimp [M]; rw [abs_of_nonneg h0]; linarith [neg_le_abs (Complex.arg (A r))]
          · dsimp [M]; rw [abs_of_neg h0]; linarith [le_abs_self (Complex.arg (A r))]
        have harg_2r : 2 * |Complex.arg (A r)| - 14 * ε ≤ |Complex.arg (A (2 * r))| := by
          have h1 := abs_le.mp hadd2
          rcases le_or_gt 0 (Complex.arg (A r)) with h0 | h0
          · rw [abs_of_nonneg h0]; linarith [le_abs_self (Complex.arg (A (2 * r)))]
          · rw [abs_of_neg h0]; linarith [neg_le_abs (Complex.arg (A (2 * r)))]
        have hleM : |Complex.arg (A (2 * r))| ≤ M := hx_max h2r_mem
        linarith
    intro h hh
    exact le_trans (hx_max hh) hM_le
  have hW_near_one : ∀ h ∈ Set.Icc (0 : ℝ) (1 / 100), ‖W h - 1‖ ≤ 72 * ε := by
    intro h hh
    have hAn_pos : 0 < ‖A h‖ := by linarith [hA_norm_lo h hh]
    let u : ℂ := A h / (‖A h‖ : ℂ)
    have hu_norm : ‖u‖ = 1 := by
      dsimp [u]
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hAn_pos), div_self (ne_of_gt hAn_pos)]
    have hu_arg : Complex.arg u = Complex.arg (A h) := by
      dsimp [u]; rw [div_eq_mul_inv, mul_comm, ← Complex.ofReal_inv, Complex.arg_real_mul (A h) (inv_pos.mpr hAn_pos)]
    have huA : ‖u - A h‖ ≤ ε := by
      have hne : (‖A h‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hAn_pos)
      have h1 : u - A h = (1 - ‖A h‖ : ℝ) • u := by
        rw [Complex.real_smul]; dsimp [u]; field_simp [hne]; push_cast; ring
      rw [h1, norm_smul, Real.norm_eq_abs, hu_norm, mul_one, abs_of_nonneg (by linarith [hA_norm_le h hh])]
      linarith [hA_norm_lo h hh]
    have hu1 : ‖u - 1‖ ≤ 70 * ε := by
      rw [← ix3_exp_arg_of_norm_one u hu_norm]
      exact le_trans (ix3_norm_exp_sub_one_le _) (by rw [hu_arg]; exact hA_arg_small h hh)
    have htri : ‖W h - 1‖ ≤ ‖W h - A h‖ + ‖A h - u‖ + ‖u - 1‖ := by
      have : W h - 1 = (W h - A h) + (A h - u) + (u - 1) := by ring
      rw [this]
      linarith [norm_add_le ((W h - A h) + (A h - u)) (u - 1), norm_add_le (W h - A h) (A h - u)]
    rw [norm_sub_rev (W h) (A h), norm_sub_rev (A h) u] at htri
    linarith [hA_near_W h hh]
  have hG_shift : ∀ h ∈ Set.Icc (0 : ℝ) (1 / 100), (∫ t in J, ‖G (t + h) - G t‖ ^ 2) ≤ 300000 * E₁ := by
    intro h hh
    have hcont_l : ContinuousOn (fun t : ℝ => ‖G (t + h) - G t‖ ^ 2) J := by
      have h1 : ContinuousOn (fun t : ℝ => G (t + h)) J :=
        hG_cont.comp (continuousOn_id.add continuousOn_const) (fun t ht => ⟨by linarith [ht.1, hh.1], by linarith [ht.2, hh.2]⟩)
      have h2 : ContinuousOn (fun t : ℝ => G t) J :=
        hG_cont.mono (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      exact ((h1.sub h2).norm).pow 2
    have hcont_w : ContinuousOn (fun t : ℝ => ‖G (t + h) - W h * G t‖ ^ 2) J := by
      have h1 : ContinuousOn (fun t : ℝ => G (t + h)) J :=
        hG_cont.comp (continuousOn_id.add continuousOn_const) (fun t ht => ⟨by linarith [ht.1, hh.1], by linarith [ht.2, hh.2]⟩)
      have h2 : ContinuousOn (fun t : ℝ => W h * G t) J :=
        continuousOn_const.mul (hG_cont.mono (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩))
      exact ((h1.sub h2).norm).pow 2
    have hpw : ∀ t ∈ J, ‖G (t + h) - G t‖ ^ 2 ≤ 2 * ‖G (t + h) - W h * G t‖ ^ 2 + 2 * (72 * ε) ^ 2 := by
      intro t ht
      have htri : ‖G (t + h) - G t‖ ≤ ‖G (t + h) - W h * G t‖ + 72 * ε := by
        have hrew : G (t + h) - G t = (G (t + h) - W h * G t) + (W h - 1) * G t := by ring
        rw [hrew]
        have h1 := norm_add_le (G (t + h) - W h * G t) ((W h - 1) * G t)
        rw [norm_mul, hG_norm t ⟨by linarith [ht.1], by linarith [ht.2]⟩, mul_one] at h1
        linarith [hW_near_one h hh]
      exact ix3_sq_le_two_sq_add (norm_nonneg _) htri
    have hmono := ix3_setIntegral_mono_add measurableSet_Icc hcont_l.integrableOn_Icc
      (hcont_w.integrableOn_Icc.const_mul 2)
      (MeasureTheory.integrableOn_const (by rw [Real.volume_Icc]; simp)) hpw
    rw [MeasureTheory.integral_const_mul,
      ix3_setIntegral_Icc_const (1 / 25 : ℝ) (L - 1 / 25) (2 * (72 * ε) ^ 2) (by linarith)] at hmono
    have hε_sq : ε ^ 2 = 100 * E₁ := by
      rw [hε_def, mul_pow, Real.sq_sqrt hE₁0]; norm_num
    have hlen_le : (L - 1 / 25) - 1 / 25 ≤ 1 / 4 := by linarith
    have h1 := hG_int h hh
    have h2 : ((L - 1 / 25) - 1 / 25) * (2 * (72 * ε) ^ 2) ≤ (1 / 4) * (2 * (72 * ε) ^ 2) :=
      mul_le_mul_of_nonneg_right hlen_le (by positivity)
    have h3 : (1 / 4 : ℝ) * (2 * (72 * ε) ^ 2) = 259200 * E₁ := by
      have : (72 * ε) ^ 2 = 5184 * ε ^ 2 := by ring
      rw [this, hε_sq]; ring
    linarith
  exact hG_shift
