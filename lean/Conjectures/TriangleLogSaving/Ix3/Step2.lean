import Conjectures.TriangleLogSaving.Ix3.Helpers

set_option maxHeartbeats 800000 in
lemma ix3_pick_z0
    (B E₁ : ℝ) (hB1 : 1 ≤ B) (hE₁0 : 0 ≤ E₁)
    (G : ℝ → ℂ)
    (hG_norm : ∀ x ∈ Set.Icc 0 (Real.log (5 / 4 : ℝ)), ‖G x‖ = 1)
    (hG_lip : ∀ x ∈ Set.Icc 0 (Real.log (5 / 4 : ℝ)), ∀ y ∈ Set.Icc 0 (Real.log (5 / 4 : ℝ)),
      ‖G x - G y‖ ≤ 601 * B * |x - y|)
    (hG_cont : ContinuousOn G (Set.Icc 0 (Real.log (5 / 4 : ℝ))))
    (hG_shift : ∀ h ∈ Set.Icc (0 : ℝ) (1 / 100),
      (∫ t in Set.Icc (1 / 25 : ℝ) (Real.log (5 / 4 : ℝ) - 1 / 25),
        ‖G (t + h) - G t‖ ^ 2) ≤ 300000 * E₁) :
    ∃ z₀ : ℂ, ‖z₀‖ = 1 ∧
      (∫ t in Set.Icc (1 / 25 : ℝ) (1 / 20), ‖G t - z₀‖ ^ 2) ≤ 1500000 * E₁ := by
  set L : ℝ := Real.log (5 / 4 : ℝ)
  have hL_ge : (1 / 5 : ℝ) ≤ L := by
    have h1 : Real.log (4 / 5 : ℝ) ≤ (4 / 5 : ℝ) - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    have h2 : Real.log (5 / 4 : ℝ) = -Real.log (4 / 5 : ℝ) := by rw [← Real.log_inv]; norm_num
    linarith
  have hL_le : L ≤ 1 / 4 := by
    have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5 / 4)
    linarith
  set J : Set ℝ := Set.Icc (1 / 25 : ℝ) (L - 1 / 25)
  have hJ_lt : (1 / 25 : ℝ) < L - 1 / 25 := by linarith
  have hz₀_exists : ∃ z₀ : ℂ, ‖z₀‖ = 1 ∧
      (∫ t in Set.Icc (1 / 25 : ℝ) (1 / 20), ‖G t - z₀‖ ^ 2) ≤ 1500000 * E₁ := by
    by_cases hE₁_zero : E₁ = 0
    · refine ⟨G (1 / 25), hG_norm (1 / 25) ⟨by norm_num, by linarith⟩, ?_⟩
      have hG_const : ∀ t ∈ Set.Icc (1 / 25 : ℝ) (1 / 20), G t = G (1 / 25) := by
        intro t ht
        set h := t - 1 / 25
        have hh_def : h = t - 1 / 25 := rfl
        have hh : h ∈ Set.Icc (0 : ℝ) (1 / 100) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
        have hint0 : (∫ s in J, ‖G (s + h) - G s‖ ^ 2) ≤ 0 := by
          have := hG_shift h hh
          rwa [hE₁_zero, mul_zero] at this
        by_contra hne
        have hpos : 0 < ‖G (1 / 25 + h) - G (1 / 25)‖ ^ 2 := by
          have : 1 / 25 + h = t := by dsimp [h]; ring
          rw [this]
          exact sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
        have hcont : ContinuousOn (fun s : ℝ => ‖G (s + h) - G s‖ ^ 2) J := by
          have h1 : ContinuousOn (fun s : ℝ => G (s + h)) J :=
            hG_cont.comp (continuousOn_id.add continuousOn_const) (fun s hs => ⟨by linarith [hs.1, hh.1], by linarith [hs.2, hh.2]⟩)
          have h2 : ContinuousOn (fun s : ℝ => G s) J :=
            hG_cont.mono (fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩)
          exact ((h1.sub h2).norm).pow 2
        have hcw := Metric.continuousWithinAt_iff.mp (hcont (1 / 25) ⟨le_refl _, le_of_lt hJ_lt⟩)
          (‖G (1 / 25 + h) - G (1 / 25)‖ ^ 2 / 2) (by linarith)
        rcases hcw with ⟨ρ, hρ_pos, hρ⟩
        let ρ' := min (ρ / 2) ((L - 1 / 25) - 1 / 25)
        have hρ'_pos : 0 < ρ' := lt_min (by linarith) (by linarith)
        have hsub : Set.Icc (1 / 25 : ℝ) (1 / 25 + ρ') ⊆ J := fun s hs =>
          ⟨hs.1, by linarith [hs.2, min_le_right (ρ / 2) ((L - 1 / 25) - 1 / 25)]⟩
        have hge_half : ∀ s ∈ Set.Icc (1 / 25 : ℝ) (1 / 25 + ρ'),
            ‖G (1 / 25 + h) - G (1 / 25)‖ ^ 2 / 2 ≤ ‖G (s + h) - G s‖ ^ 2 := by
          intro s hs
          have hdist : dist s (1 / 25) < ρ := by
            rw [Real.dist_eq, abs_of_nonneg (by linarith [hs.1])]
            linarith [hs.2, min_le_left (ρ / 2) ((L - 1 / 25) - 1 / 25)]
          have hval := hρ (hsub hs) hdist
          rw [Real.dist_eq] at hval
          linarith [(abs_lt.mp hval).1]
        have hmono1 := MeasureTheory.setIntegral_mono_on
          (MeasureTheory.integrableOn_const (by rw [Real.volume_Icc]; simp))
          ((hcont.mono hsub).integrableOn_Icc) measurableSet_Icc hge_half
        rw [ix3_setIntegral_Icc_const (1 / 25 : ℝ) (1 / 25 + ρ') _ (by linarith)] at hmono1
        have hmono2 := MeasureTheory.setIntegral_mono_set (hcont.integrableOn_Icc (μ := MeasureTheory.volume))
          (Filter.Eventually.of_forall (fun _ => sq_nonneg _)) (Filter.Eventually.of_forall hsub)
        nlinarith
      have h0 : (∫ t in Set.Icc (1 / 25 : ℝ) (1 / 20), ‖G t - G (1 / 25)‖ ^ 2) = 0 := by
        rw [MeasureTheory.setIntegral_congr_fun measurableSet_Icc (fun t ht => by rw [hG_const t ht, sub_self, norm_zero, zero_pow (by norm_num)])]
        simp
      rw [h0, hE₁_zero, mul_zero]
    · have hE₁_pos : 0 < E₁ := lt_of_le_of_ne hE₁0 (Ne.symm hE₁_zero)
      obtain ⟨M, hM_def⟩ : ∃ M : ℕ, M = Nat.ceil (10 * B / Real.sqrt E₁) + 1 := ⟨_, rfl⟩
      have hM1 : 1 ≤ M := by omega
      have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
      obtain ⟨δ', hδ'_def⟩ : ∃ δ' : ℝ, δ' = (1 / 100 : ℝ) / (M : ℝ) := ⟨_, rfl⟩
      have hδ'_pos : 0 < δ' := by rw [hδ'_def]; positivity
      have hMδ' : (M : ℝ) * δ' = 1 / 100 := by
        rw [hδ'_def]; field_simp [ne_of_gt hM_pos]
      have hlip_δ' : (601 * B * δ') ^ 2 ≤ E₁ := by
        have h1 : 10 * B / Real.sqrt E₁ ≤ (M : ℝ) := by
          have hc := Nat.le_ceil (10 * B / Real.sqrt E₁)
          have : (Nat.ceil (10 * B / Real.sqrt E₁) : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : Nat.ceil (10 * B / Real.sqrt E₁) ≤ M)
          linarith
        have h2 : 10 * B ≤ (M : ℝ) * Real.sqrt E₁ := (div_le_iff₀ (Real.sqrt_pos.mpr hE₁_pos)).mp h1
        have h3 : 601 * B * δ' ≤ Real.sqrt E₁ := by
          rw [hδ'_def, mul_div_assoc', div_le_iff₀ hM_pos]
          nlinarith [Real.sqrt_nonneg E₁]
        have h4 : (601 * B * δ') ^ 2 ≤ (Real.sqrt E₁) ^ 2 := by
          nlinarith [show 0 ≤ 601 * B * δ' by positivity, Real.sqrt_nonneg E₁]
        rwa [Real.sq_sqrt hE₁0] at h4
      have hcont_pair : ∀ i ∈ Finset.range M, ∀ j ∈ Finset.range M,
          ContinuousOn (fun u : ℝ => ‖G (1 / 25 + (j : ℝ) * δ' + u) - G (1 / 25 + (i : ℝ) * δ' + u)‖ ^ 2)
            (Set.Icc 0 δ') := by
        intro i hi j hj
        have hiM : (i : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast (Finset.mem_range.mp hi)
        have hjM : (j : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast (Finset.mem_range.mp hj)
        have h1 : ContinuousOn (fun u : ℝ => G (1 / 25 + (j : ℝ) * δ' + u)) (Set.Icc 0 δ') :=
          hG_cont.comp (continuousOn_const.add continuousOn_id)
            (fun u hu => ⟨by linarith [hu.1, mul_nonneg (Nat.cast_nonneg j) (le_of_lt hδ'_pos)], by nlinarith [hu.2]⟩)
        have h2 : ContinuousOn (fun u : ℝ => G (1 / 25 + (i : ℝ) * δ' + u)) (Set.Icc 0 δ') :=
          hG_cont.comp (continuousOn_const.add continuousOn_id)
            (fun u hu => ⟨by linarith [hu.1, mul_nonneg (Nat.cast_nonneg i) (le_of_lt hδ'_pos)], by nlinarith [hu.2]⟩)
        exact ((h1.sub h2).norm).pow 2
      have hdiag_bound : ∀ d ∈ Finset.range M,
          (∑ i ∈ Finset.range (M - d), ∫ u in Set.Icc 0 δ',
            ‖G (1 / 25 + ((i + d : ℕ) : ℝ) * δ' + u) - G (1 / 25 + (i : ℝ) * δ' + u)‖ ^ 2) ≤
            300000 * E₁ := by
        intro d hd
        have hdM : d < M := Finset.mem_range.mp hd
        set h := (d : ℝ) * δ'
        have hh : h ∈ Set.Icc (0 : ℝ) (1 / 100) := by
          refine ⟨by positivity, ?_⟩
          have : (d : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_of_lt hdM
          nlinarith
        have hterm_eq : ∀ i ∈ Finset.range (M - d),
            (∫ u in Set.Icc 0 δ',
              ‖G (1 / 25 + ((i + d : ℕ) : ℝ) * δ' + u) - G (1 / 25 + (i : ℝ) * δ' + u)‖ ^ 2) =
            ∫ t in Set.Icc (1 / 25 + (i : ℝ) * δ') (1 / 25 + ((i + 1 : ℕ) : ℝ) * δ'),
              ‖G (t + h) - G t‖ ^ 2 := by
          intro i _
          have h1 := ix3_setIntegral_comp_add_right 0 δ' (1 / 25 + (i : ℝ) * δ') (le_of_lt hδ'_pos)
            (fun t => ‖G (t + h) - G t‖ ^ 2)
          have ha : 0 + (1 / 25 + (i : ℝ) * δ') = 1 / 25 + (i : ℝ) * δ' := by ring
          have hb : δ' + (1 / 25 + (i : ℝ) * δ') = 1 / 25 + ((i + 1 : ℕ) : ℝ) * δ' := by push_cast; ring
          rw [ha, hb] at h1
          rw [← h1]
          congr 1; ext u
          have harg1 : u + (1 / 25 + (i : ℝ) * δ') + h = 1 / 25 + ((i + d : ℕ) : ℝ) * δ' + u := by
            dsimp [h]; push_cast; ring
          have harg2 : u + (1 / 25 + (i : ℝ) * δ') = 1 / 25 + (i : ℝ) * δ' + u := by ring
          rw [harg1, harg2]
        rw [Finset.sum_congr rfl hterm_eq]
        have hcont_h : ContinuousOn (fun t : ℝ => ‖G (t + h) - G t‖ ^ 2) J := by
          have h1 : ContinuousOn (fun t : ℝ => G (t + h)) J :=
            hG_cont.comp (continuousOn_id.add continuousOn_const) (fun t ht => ⟨by linarith [ht.1, hh.1], by linarith [ht.2, hh.2]⟩)
          have h2 : ContinuousOn (fun t : ℝ => G t) J :=
            hG_cont.mono (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
          exact ((h1.sub h2).norm).pow 2
        have hsum_split : ∀ k ≤ M - d,
            (∑ i ∈ Finset.range k, ∫ t in Set.Icc (1 / 25 + (i : ℝ) * δ') (1 / 25 + ((i + 1 : ℕ) : ℝ) * δ'),
              ‖G (t + h) - G t‖ ^ 2) =
            ∫ t in Set.Icc (1 / 25 : ℝ) (1 / 25 + (k : ℝ) * δ'), ‖G (t + h) - G t‖ ^ 2 := by
          intro k hk
          induction k with
          | zero => simp
          | succ k ih =>
            rw [Finset.sum_range_succ, ih (by omega)]
            have hk_le : 1 / 25 + ((k + 1 : ℕ) : ℝ) * δ' ≤ L - 1 / 25 := by
              have : ((k + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : k + 1 ≤ M)
              nlinarith
            have hsub : Set.Icc (1 / 25 : ℝ) (1 / 25 + ((k + 1 : ℕ) : ℝ) * δ') ⊆ J := fun t ht =>
              ⟨ht.1, le_trans ht.2 hk_le⟩
            exact (ix3_setIntegral_Icc_split (1 / 25 : ℝ) (1 / 25 + (k : ℝ) * δ') (1 / 25 + ((k + 1 : ℕ) : ℝ) * δ')
              (by linarith [mul_nonneg (Nat.cast_nonneg k) (le_of_lt hδ'_pos)])
              (by push_cast; linarith) (hcont_h.mono hsub)).symm
        rw [hsum_split (M - d) (le_refl _)]
        have hsub : Set.Icc (1 / 25 : ℝ) (1 / 25 + ((M - d : ℕ) : ℝ) * δ') ⊆ J := by
          intro t ht
          have : ((M - d : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast (Nat.sub_le M d)
          exact ⟨ht.1, by nlinarith [ht.2]⟩
        exact le_trans (MeasureTheory.setIntegral_mono_set hcont_h.integrableOn_Icc
          (Filter.Eventually.of_forall (fun _ => sq_nonneg _)) (Filter.Eventually.of_forall hsub))
          (hG_shift h hh)
      have hdouble_sum :
          (∫ u in Set.Icc 0 δ', ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M,
            ‖G (1 / 25 + (j : ℝ) * δ' + u) - G (1 / 25 + (i : ℝ) * δ' + u)‖ ^ 2) ≤
          2 * (M : ℝ) * (300000 * E₁) := by
        rw [ix3_setIntegral_finset_sum _ (fun i hi =>
          ix3_integrableOn_finset_sum _ (fun j hj => (hcont_pair i hi j hj).integrableOn_Icc))]
        have hswap : ∀ i ∈ Finset.range M,
            (∫ u in Set.Icc 0 δ', ∑ j ∈ Finset.range M,
              ‖G (1 / 25 + (j : ℝ) * δ' + u) - G (1 / 25 + (i : ℝ) * δ' + u)‖ ^ 2) =
            ∑ j ∈ Finset.range M, ∫ u in Set.Icc 0 δ',
              ‖G (1 / 25 + (j : ℝ) * δ' + u) - G (1 / 25 + (i : ℝ) * δ' + u)‖ ^ 2 := fun i hi =>
          ix3_setIntegral_finset_sum _ (fun j hj => (hcont_pair i hi j hj).integrableOn_Icc)
        rw [Finset.sum_congr rfl hswap]
        let f : ℕ → ℕ → ℝ := fun i j => ∫ u in Set.Icc 0 δ',
          ‖G (1 / 25 + (j : ℝ) * δ' + u) - G (1 / 25 + (i : ℝ) * δ' + u)‖ ^ 2
        have hfsym : ∀ i j, f i j = f j i := by
          intro i j; dsimp [f]; congr 1; ext u; rw [norm_sub_rev]
        have hfnn : ∀ i j, 0 ≤ f i j := fun i j =>
          MeasureTheory.integral_nonneg (fun _ => sq_nonneg _)
        have hsplit_ij : (∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M, f i j) ≤
            2 * ∑ d ∈ Finset.range M, ∑ i ∈ Finset.range (M - d), f i (i + d) := by
          have h1 : (∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M, f i j) ≤
              (∑ i ∈ Finset.range M, ∑ j ∈ (Finset.range M).filter (fun j => i ≤ j), f i j) +
              (∑ i ∈ Finset.range M, ∑ j ∈ (Finset.range M).filter (fun j => j ≤ i), f i j) := by
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_le_sum
            intro i _
            have hsub : Finset.range M ⊆ (Finset.range M).filter (fun j => i ≤ j) ∪
                (Finset.range M).filter (fun j => j ≤ i) := by
              intro j hj
              simp only [Finset.mem_union, Finset.mem_filter]
              rcases le_total i j with hle | hle
              · exact Or.inl ⟨hj, hle⟩
              · exact Or.inr ⟨hj, hle⟩
            have h1' := Finset.sum_le_sum_of_subset_of_nonneg (f := f i) hsub (fun j _ _ => hfnn i j)
            have h2' := Finset.sum_union_inter (s₁ := (Finset.range M).filter (fun j => i ≤ j))
              (s₂ := (Finset.range M).filter (fun j => j ≤ i)) (f := f i)
            have h3' : 0 ≤ ∑ x ∈ (Finset.range M).filter (fun j => i ≤ j) ∩
                (Finset.range M).filter (fun j => j ≤ i), f i x :=
              Finset.sum_nonneg (fun _ _ => hfnn _ _)
            linarith
          have hupper : (∑ i ∈ Finset.range M, ∑ j ∈ (Finset.range M).filter (fun j => i ≤ j), f i j) =
              ∑ d ∈ Finset.range M, ∑ i ∈ Finset.range (M - d), f i (i + d) := by
            trans ∑ i ∈ Finset.range M, ∑ d ∈ Finset.range (M - i), f i (i + d)
            · apply Finset.sum_congr rfl
              intro i hi
              apply Finset.sum_nbij' (fun j => j - i) (fun d => i + d)
              · intro j hj
                simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢; omega
              · intro d hd
                simp only [Finset.mem_filter, Finset.mem_range] at hd ⊢; omega
              · intro j hj
                simp only [Finset.mem_filter, Finset.mem_range] at hj; omega
              · intro d _
                omega
              · intro j hj
                simp only [Finset.mem_filter, Finset.mem_range] at hj
                have : i + (j - i) = j := by omega
                rw [this]
            · rw [Finset.sum_sigma', Finset.sum_sigma']
              apply Finset.sum_nbij' (fun p => ⟨p.2, p.1⟩) (fun q => ⟨q.2, q.1⟩)
              · intro p hp
                simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢; omega
              · intro q hq
                simp only [Finset.mem_sigma, Finset.mem_range] at hq ⊢; omega
              · intro _ _; rfl
              · intro _ _; rfl
              · intro _ _; rfl
          have hlower : (∑ i ∈ Finset.range M, ∑ j ∈ (Finset.range M).filter (fun j => j ≤ i), f i j) =
              ∑ i ∈ Finset.range M, ∑ j ∈ (Finset.range M).filter (fun j => i ≤ j), f i j := by
            rw [Finset.sum_sigma', Finset.sum_sigma']
            apply Finset.sum_nbij' (fun p => ⟨p.2, p.1⟩) (fun q => ⟨q.2, q.1⟩)
            · intro p hp
              simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_range] at hp ⊢; exact ⟨hp.2.1, hp.1, hp.2.2⟩
            · intro q hq
              simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_range] at hq ⊢; exact ⟨hq.2.1, hq.1, hq.2.2⟩
            · intro _ _; rfl
            · intro _ _; rfl
            · intro p _; exact hfsym p.1 p.2
          linarith
        have hdiag_sum : (∑ d ∈ Finset.range M, ∑ i ∈ Finset.range (M - d), f i (i + d)) ≤
            (M : ℝ) * (300000 * E₁) := by
          calc ∑ d ∈ Finset.range M, ∑ i ∈ Finset.range (M - d), f i (i + d)
              ≤ ∑ _d ∈ Finset.range M, (300000 * E₁) :=
                Finset.sum_le_sum (fun d hd => hdiag_bound d hd)
            _ = (M : ℝ) * (300000 * E₁) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        linarith
      have hcont_tot : ContinuousOn (fun u : ℝ => ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M,
          ‖G (1 / 25 + (j : ℝ) * δ' + u) - G (1 / 25 + (i : ℝ) * δ' + u)‖ ^ 2) (Set.Icc 0 δ') :=
        ix3_continuousOn_finset_sum _ (fun i hi => ix3_continuousOn_finset_sum _ (fun j hj => hcont_pair i hi j hj))
      obtain ⟨u₀, hu₀_mem, hu₀_le⟩ := ix3_exists_le_avg 0 δ' (2 * (M : ℝ) * (300000 * E₁))
        hδ'_pos hcont_tot hdouble_sum
      have hu₀_bound : (∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M,
          ‖G (1 / 25 + (j : ℝ) * δ' + u₀) - G (1 / 25 + (i : ℝ) * δ' + u₀)‖ ^ 2) ≤
          (M : ℝ) * (200 * (M : ℝ) * (300000 * E₁)) := by
        have h1 : 2 * (M : ℝ) * (300000 * E₁) / (δ' - 0) = (M : ℝ) * (200 * (M : ℝ) * (300000 * E₁)) := by
          rw [hδ'_def]; field_simp [ne_of_gt hM_pos]; ring
        linarith
      have hi₀_exists : ∃ i₀ ∈ Finset.range M,
          (∑ j ∈ Finset.range M, ‖G (1 / 25 + (j : ℝ) * δ' + u₀) - G (1 / 25 + (i₀ : ℝ) * δ' + u₀)‖ ^ 2) ≤
            200 * (M : ℝ) * (300000 * E₁) := by
        by_contra hnone
        push Not at hnone
        have hlt : (M : ℝ) * (200 * (M : ℝ) * (300000 * E₁)) <
            ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M,
              ‖G (1 / 25 + (j : ℝ) * δ' + u₀) - G (1 / 25 + (i : ℝ) * δ' + u₀)‖ ^ 2 := by
          calc (M : ℝ) * (200 * (M : ℝ) * (300000 * E₁))
              = ∑ _i ∈ Finset.range M, (200 * (M : ℝ) * (300000 * E₁)) := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            _ < _ := Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr (by omega)⟩ hnone
        linarith
      obtain ⟨i₀, hi₀_mem, hi₀_le⟩ := hi₀_exists
      obtain ⟨z₀, hz₀_def⟩ : ∃ z₀ : ℂ, z₀ = G (1 / 25 + (i₀ : ℝ) * δ' + u₀) := ⟨_, rfl⟩
      rw [← hz₀_def] at hi₀_le
      have hi₀_Icc : 1 / 25 + (i₀ : ℝ) * δ' + u₀ ∈ Set.Icc 0 L := by
        have hi₀M : (i₀ : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast (Finset.mem_range.mp hi₀_mem)
        exact ⟨by linarith [hu₀_mem.1, mul_nonneg (Nat.cast_nonneg i₀) (le_of_lt hδ'_pos)], by nlinarith [hu₀_mem.2]⟩
      refine ⟨z₀, by rw [hz₀_def]; exact hG_norm _ hi₀_Icc, ?_⟩
      have hcont_z₀ : ContinuousOn (fun t : ℝ => ‖G t - z₀‖ ^ 2) (Set.Icc (1 / 25 : ℝ) (1 / 20)) :=
        (((hG_cont.mono (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)).sub continuousOn_const).norm).pow 2
      have hsplit_z₀ : ∀ k ≤ M,
          (∑ j ∈ Finset.range k, ∫ t in Set.Icc (1 / 25 + (j : ℝ) * δ') (1 / 25 + ((j + 1 : ℕ) : ℝ) * δ'),
            ‖G t - z₀‖ ^ 2) =
          ∫ t in Set.Icc (1 / 25 : ℝ) (1 / 25 + (k : ℝ) * δ'), ‖G t - z₀‖ ^ 2 := by
        intro k hk
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Finset.sum_range_succ, ih (by omega)]
          have hk_le : 1 / 25 + ((k + 1 : ℕ) : ℝ) * δ' ≤ 1 / 20 := by
            have : ((k + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hk
            nlinarith
          have hsub : Set.Icc (1 / 25 : ℝ) (1 / 25 + ((k + 1 : ℕ) : ℝ) * δ') ⊆ Set.Icc (1 / 25 : ℝ) (1 / 20) :=
            fun t ht => ⟨ht.1, le_trans ht.2 hk_le⟩
          exact (ix3_setIntegral_Icc_split (1 / 25 : ℝ) (1 / 25 + (k : ℝ) * δ') (1 / 25 + ((k + 1 : ℕ) : ℝ) * δ')
            (by linarith [mul_nonneg (Nat.cast_nonneg k) (le_of_lt hδ'_pos)])
            (by push_cast; linarith) (hcont_z₀.mono hsub)).symm
      have htop_eq : (1 / 25 : ℝ) + (M : ℝ) * δ' = 1 / 20 := by linarith [hMδ']
      rw [← htop_eq, ← hsplit_z₀ M (le_refl M)]
      have heach : ∀ j ∈ Finset.range M,
          (∫ t in Set.Icc (1 / 25 + (j : ℝ) * δ') (1 / 25 + ((j + 1 : ℕ) : ℝ) * δ'), ‖G t - z₀‖ ^ 2) ≤
          δ' * (2 * E₁ + 2 * ‖G (1 / 25 + (j : ℝ) * δ' + u₀) - z₀‖ ^ 2) := by
        intro j hj
        have hjM : (j : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast (Finset.mem_range.mp hj)
        have hsub : Set.Icc (1 / 25 + (j : ℝ) * δ') (1 / 25 + ((j + 1 : ℕ) : ℝ) * δ') ⊆ Set.Icc (1 / 25 : ℝ) (1 / 20) :=
          fun t ht => ⟨by linarith [ht.1, mul_nonneg (Nat.cast_nonneg j) (le_of_lt hδ'_pos)], by push_cast at ht; nlinarith [ht.2]⟩
        have hpw : ∀ t ∈ Set.Icc (1 / 25 + (j : ℝ) * δ') (1 / 25 + ((j + 1 : ℕ) : ℝ) * δ'),
            ‖G t - z₀‖ ^ 2 ≤ 2 * E₁ + 2 * ‖G (1 / 25 + (j : ℝ) * δ' + u₀) - z₀‖ ^ 2 := by
          intro t ht
          have htI : t ∈ Set.Icc 0 L := ⟨by linarith [(hsub ht).1], by linarith [(hsub ht).2]⟩
          have huI : 1 / 25 + (j : ℝ) * δ' + u₀ ∈ Set.Icc 0 L :=
            ⟨by linarith [hu₀_mem.1, mul_nonneg (Nat.cast_nonneg j) (le_of_lt hδ'_pos)], by nlinarith [hu₀_mem.2]⟩
          have hdist : |t - (1 / 25 + (j : ℝ) * δ' + u₀)| ≤ δ' := by
            rw [abs_le]; push_cast at ht; constructor <;> linarith [ht.1, ht.2, hu₀_mem.1, hu₀_mem.2]
          have hlip := hG_lip t htI _ huI
          have hlip_le : ‖G t - G (1 / 25 + (j : ℝ) * δ' + u₀)‖ ≤ 601 * B * δ' :=
            le_trans hlip (mul_le_mul_of_nonneg_left hdist (by positivity))
          have htri : ‖G t - z₀‖ ≤ 601 * B * δ' + ‖G (1 / 25 + (j : ℝ) * δ' + u₀) - z₀‖ := by
            have hrew : G t - z₀ = (G t - G (1 / 25 + (j : ℝ) * δ' + u₀)) + (G (1 / 25 + (j : ℝ) * δ' + u₀) - z₀) := by ring
            rw [hrew]
            linarith [norm_add_le (G t - G (1 / 25 + (j : ℝ) * δ' + u₀)) (G (1 / 25 + (j : ℝ) * δ' + u₀) - z₀)]
          have hsq2 := ix3_sq_le_two_sq_add (norm_nonneg _) htri
          linarith
        have hmono := MeasureTheory.setIntegral_mono_on (hcont_z₀.mono hsub).integrableOn_Icc
          (MeasureTheory.integrableOn_const (by rw [Real.volume_Icc]; simp)) measurableSet_Icc hpw
        rw [ix3_setIntegral_Icc_const _ _ _ (by push_cast; linarith)] at hmono
        have hlen : 1 / 25 + ((j + 1 : ℕ) : ℝ) * δ' - (1 / 25 + (j : ℝ) * δ') = δ' := by push_cast; ring
        rwa [hlen] at hmono
      have htot := Finset.sum_le_sum heach
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        ← Finset.mul_sum] at htot
      have h1 : δ' * ((M : ℝ) * (2 * E₁) + 2 * ∑ j ∈ Finset.range M, ‖G (1 / 25 + (j : ℝ) * δ' + u₀) - z₀‖ ^ 2) ≤
          δ' * ((M : ℝ) * (2 * E₁) + 2 * (200 * (M : ℝ) * (300000 * E₁))) :=
        mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hδ'_pos)
      have h2 : δ' * ((M : ℝ) * (2 * E₁) + 2 * (200 * (M : ℝ) * (300000 * E₁))) =
          (1 / 100) * (2 * E₁ + 400 * (300000 * E₁)) := by
        have : δ' * (M : ℝ) = 1 / 100 := by linarith [hMδ']
        nlinarith
      linarith
  exact hz₀_exists
