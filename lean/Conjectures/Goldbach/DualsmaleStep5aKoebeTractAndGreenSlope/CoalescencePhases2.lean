import Conjectures.Goldbach.DualsmaleStep5aKoebeTractAndGreenSlope.CoalescencePhases1

noncomputable section

namespace DualSmale.Step5a

open DualSmale DualSmale.Proofs Polynomial Complex Filter Metric Set Topology MeasureTheory
open scoped Topology BigOperators Interval Classical

theorem sum_log_one_add_le_sqrt
    (S : Multiset ℂ) {d : ℕ} {C R : ℝ} (hC : 0 ≤ C) (hR : 0 < R)
    (hpos : ∀ c ∈ S, 0 < ‖c‖)
    (hcount : ∀ s : ℝ, 0 < s → ((S.filter (fun c => ‖c‖ ≤ s)).card : ℝ) ≤ C * Real.sqrt ((d : ℝ) * s)) :
    (S.map (fun c => Real.log (1 + 2 * R / ‖c‖))).sum ≤ 40 * C * Real.sqrt ((d : ℝ) * R) := by

  have hsplit : (S.map (fun c => Real.log (1 + 2 * R / ‖c‖))).sum =
      ((S.filter (fun c => 2 * R < ‖c‖)).map (fun c => Real.log (1 + 2 * R / ‖c‖))).sum +
      ((S.filter (fun c => ¬ (2 * R < ‖c‖))).map (fun c => Real.log (1 + 2 * R / ‖c‖))).sum := by
    have h1 := Multiset.filter_add_not (fun c : ℂ => 2 * R < ‖c‖) S
    conv_lhs => rw [← h1, Multiset.map_add, Multiset.sum_add]

  have htail : ((S.filter (fun c => 2 * R < ‖c‖)).map (fun c => Real.log (1 + 2 * R / ‖c‖))).sum ≤
      10 * C * Real.sqrt ((d : ℝ) * R) := by
    have h1 : ((S.filter (fun c => 2 * R < ‖c‖)).map (fun c => Real.log (1 + 2 * R / ‖c‖))).sum ≤
        ((S.filter (fun c => 2 * R < ‖c‖)).map (fun c => 2 * R / ‖c‖)).sum :=
      Multiset.sum_map_le_sum_map _ _ (fun c _ => by
        have hx : 0 ≤ 2 * R / ‖c‖ := by positivity
        linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + 2 * R / ‖c‖ by linarith)])
    exact h1.trans (dyadic_tail_reciprocal_sum_le_sqrt S hC hR hcount)

  have hexK : ∃ K : ℕ, ∀ c ∈ S, 2 * R / (2 : ℝ) ^ K < ‖c‖ := by
    by_cases hS : S = 0
    · exact ⟨0, fun c hc => by simp [hS] at hc⟩
    · have hne : S.toFinset.Nonempty := Multiset.toFinset_nonempty.mpr hS
      obtain ⟨cm, hcm_mem, hcm⟩ := Finset.exists_min_image S.toFinset norm hne
      have hcm_pos : 0 < ‖cm‖ := hpos cm (Multiset.mem_toFinset.mp hcm_mem)
      obtain ⟨K, hK⟩ := exists_nat_gt (2 * R / ‖cm‖)
      refine ⟨K, fun c hc => ?_⟩
      have h1 : ‖cm‖ ≤ ‖c‖ := hcm c (Multiset.mem_toFinset.mpr hc)
      have hpow : (K : ℝ) < (2 : ℝ) ^ K := by exact_mod_cast Nat.lt_two_pow_self
      rw [div_lt_iff₀ (by positivity)]
      have h2 : 2 * R < (K : ℝ) * ‖cm‖ := (div_lt_iff₀ hcm_pos).mp hK
      nlinarith
  rcases hexK with ⟨K, hK⟩
  let Sin : Multiset ℂ := S.filter (fun c => ¬ (2 * R < ‖c‖))
  let shell : ℕ → Multiset ℂ := fun k =>
    S.filter (fun c => 2 * R / (2 : ℝ) ^ (k + 1) < ‖c‖ ∧ ‖c‖ ≤ 2 * R / (2 : ℝ) ^ k)

  have hsum_in_le : (Sin.map (fun c => Real.log (1 + 2 * R / ‖c‖))).sum ≤
      ∑ k ∈ Finset.range K, ((shell k).map (fun c => Real.log (1 + 2 * R / ‖c‖))).sum := by
    have hind : ∀ M : Multiset ℂ, (∀ c ∈ M, 2 * R / (2 : ℝ) ^ K < ‖c‖) →
        ((M.filter (fun c => ¬ (2 * R < ‖c‖))).map (fun c => Real.log (1 + 2 * R / ‖c‖))).sum ≤
        ∑ k ∈ Finset.range K,
          ((M.filter (fun c => 2 * R / (2 : ℝ) ^ (k + 1) < ‖c‖ ∧ ‖c‖ ≤ 2 * R / (2 : ℝ) ^ k)).map
            (fun c => Real.log (1 + 2 * R / ‖c‖))).sum := by
      intro M
      induction M using Multiset.induction_on with
      | empty => intro _; simp
      | @cons a M ih =>
        intro hbd
        have hih := ih (fun c hc => hbd c (Multiset.mem_cons_of_mem hc))
        have ha_bd := hbd a (Multiset.mem_cons_self a M)
        by_cases ha_in : ¬ (2 * R < ‖a‖)
        · have ha_le : ‖a‖ ≤ 2 * R := not_lt.mp ha_in
          have hKpos : 0 < K := by
            by_contra hK0; have : K = 0 := by omega
            subst this; simp at ha_bd; linarith
          have hexm : ∃ m : ℕ, 2 * R / (2 : ℝ) ^ (m + 1) < ‖a‖ := ⟨K - 1, by
            have : K - 1 + 1 = K := by omega
            rw [this]; exact ha_bd⟩
          let k₀ := Nat.find hexm
          have hk₀_gt : 2 * R / (2 : ℝ) ^ (k₀ + 1) < ‖a‖ := Nat.find_spec hexm
          have hk₀_ltK : k₀ < K := by
            have h1 : k₀ ≤ K - 1 := Nat.find_min' hexm (by
              have : K - 1 + 1 = K := by omega
              rw [this]; exact ha_bd)
            omega
          have hk₀_le : ‖a‖ ≤ 2 * R / (2 : ℝ) ^ k₀ := by
            cases hk₀ : k₀ with
            | zero => simpa using ha_le
            | succ m' =>
              have hnot := Nat.find_min hexm (show m' < Nat.find hexm by omega)
              push_neg at hnot; exact hnot
          have hlog_nn : 0 ≤ Real.log (1 + 2 * R / ‖a‖) := Real.log_nonneg (by linarith [show (0 : ℝ) ≤ 2 * R / ‖a‖ by positivity])
          have hterm : ∀ k ∈ Finset.range K,
              (((a ::ₘ M).filter (fun c => 2 * R / (2 : ℝ) ^ (k + 1) < ‖c‖ ∧ ‖c‖ ≤ 2 * R / (2 : ℝ) ^ k)).map
                (fun c => Real.log (1 + 2 * R / ‖c‖))).sum =
              (if 2 * R / (2 : ℝ) ^ (k + 1) < ‖a‖ ∧ ‖a‖ ≤ 2 * R / (2 : ℝ) ^ k then Real.log (1 + 2 * R / ‖a‖) else 0) +
              ((M.filter (fun c => 2 * R / (2 : ℝ) ^ (k + 1) < ‖c‖ ∧ ‖c‖ ≤ 2 * R / (2 : ℝ) ^ k)).map
                (fun c => Real.log (1 + 2 * R / ‖c‖))).sum := fun k _ => by
            split_ifs with h
            · rw [Multiset.filter_cons_of_pos (p := fun c : ℂ => 2 * R / (2 : ℝ) ^ (k + 1) < ‖c‖ ∧ ‖c‖ ≤ 2 * R / (2 : ℝ) ^ k) M h, Multiset.map_cons, Multiset.sum_cons]
            · rw [Multiset.filter_cons_of_neg (p := fun c : ℂ => 2 * R / (2 : ℝ) ^ (k + 1) < ‖c‖ ∧ ‖c‖ ≤ 2 * R / (2 : ℝ) ^ k) M h, zero_add]
          rw [Multiset.filter_cons_of_pos (p := fun c : ℂ => ¬2 * R < ‖c‖) M ha_in, Multiset.map_cons, Multiset.sum_cons,
            Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
          have hsingle : Real.log (1 + 2 * R / ‖a‖) ≤ ∑ k ∈ Finset.range K,
              if 2 * R / (2 : ℝ) ^ (k + 1) < ‖a‖ ∧ ‖a‖ ≤ 2 * R / (2 : ℝ) ^ k then Real.log (1 + 2 * R / ‖a‖) else 0 := by
            have h1 := Finset.single_le_sum
              (f := fun k => if 2 * R / (2 : ℝ) ^ (k + 1) < ‖a‖ ∧ ‖a‖ ≤ 2 * R / (2 : ℝ) ^ k then Real.log (1 + 2 * R / ‖a‖) else 0)
              (fun k _ => by split_ifs <;> [exact hlog_nn; exact le_rfl]) (Finset.mem_range.mpr hk₀_ltK)
            simpa [hk₀_gt, hk₀_le] using h1
          linarith
        · rw [Multiset.filter_cons_of_neg (p := fun c : ℂ => ¬2 * R < ‖c‖) M ha_in]
          refine hih.trans (Finset.sum_le_sum fun k _ => ?_)
          by_cases h : 2 * R / (2 : ℝ) ^ (k + 1) < ‖a‖ ∧ ‖a‖ ≤ 2 * R / (2 : ℝ) ^ k
          · rw [Multiset.filter_cons_of_pos (p := fun c : ℂ => 2 * R / (2 : ℝ) ^ (k + 1) < ‖c‖ ∧ ‖c‖ ≤ 2 * R / (2 : ℝ) ^ k) M h, Multiset.map_cons, Multiset.sum_cons]
            linarith [Real.log_nonneg (show 1 ≤ 1 + 2 * R / ‖a‖ by linarith [show (0 : ℝ) ≤ 2 * R / ‖a‖ by positivity])]
          · rw [Multiset.filter_cons_of_neg (p := fun c : ℂ => 2 * R / (2 : ℝ) ^ (k + 1) < ‖c‖ ∧ ‖c‖ ≤ 2 * R / (2 : ℝ) ^ k) M h]
    exact hind S hK

  have hshell_le : ∀ k : ℕ, ((shell k).map (fun c => Real.log (1 + 2 * R / ‖c‖))).sum ≤
      (3 / 2 : ℝ) * C * Real.sqrt ((d : ℝ) * R) * (((k : ℝ) + 2) * (3 / 4 : ℝ) ^ k) := by
    intro k
    have hitem : ∀ c ∈ shell k, Real.log (1 + 2 * R / ‖c‖) ≤ (k : ℝ) + 2 := fun c hc => by
      have hgt : 2 * R / (2 : ℝ) ^ (k + 1) < ‖c‖ := (Multiset.mem_filter.mp hc).2.1
      have hc_pos : 0 < ‖c‖ := lt_trans (by positivity) hgt
      have hdiv : 2 * R / ‖c‖ < (2 : ℝ) ^ (k + 1) := by
        rw [div_lt_iff₀ hc_pos]; have := (div_lt_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (k + 1))).mp hgt; linarith
      have hle2 : 1 + 2 * R / ‖c‖ ≤ (2 : ℝ) ^ (k + 2) := by
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := one_le_pow₀ (by norm_num)
        rw [pow_succ]; linarith
      have hlog : Real.log (1 + 2 * R / ‖c‖) ≤ ((k + 2 : ℕ) : ℝ) * Real.log 2 := by
        calc Real.log (1 + 2 * R / ‖c‖) ≤ Real.log ((2 : ℝ) ^ (k + 2)) :=
              Real.log_le_log (by positivity) hle2
          _ = ((k + 2 : ℕ) : ℝ) * Real.log 2 := Real.log_pow 2 (k + 2)
      have hlog2 : Real.log 2 ≤ 1 := by
        rw [Real.log_le_iff_le_exp (by norm_num)]; linarith [Real.add_one_le_exp (1 : ℝ)]
      have hk2_nn : (0 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := Nat.cast_nonneg _
      have := mul_le_mul_of_nonneg_left hlog2 hk2_nn
      push_cast at hlog this; linarith
    have hsum_card : ((shell k).map (fun c => Real.log (1 + 2 * R / ‖c‖))).sum ≤
        ((shell k).card : ℝ) * ((k : ℝ) + 2) := by
      have h1 := Multiset.sum_map_le_sum_map _ _ hitem
      simp only [Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul] at h1
      exact h1
    have hcard_le : ((shell k).card : ℝ) ≤ C * Real.sqrt ((d : ℝ) * (2 * R / (2 : ℝ) ^ k)) := by
      have hsub : shell k ≤ S.filter (fun c => ‖c‖ ≤ 2 * R / (2 : ℝ) ^ k) := by
        rw [Multiset.le_iff_count]; intro c; simp only [shell, Multiset.count_filter]
        split_ifs with h1 h2
        · exact le_rfl
        · exact absurd h1.2 h2
        · exact Nat.zero_le _
        · exact le_rfl
      exact (show ((shell k).card : ℝ) ≤ ((S.filter (fun c => ‖c‖ ≤ 2 * R / (2 : ℝ) ^ k)).card : ℝ) by
        exact_mod_cast Multiset.card_le_card hsub).trans (hcount _ (by positivity))
    have hsqrt_le : Real.sqrt ((d : ℝ) * (2 * R / (2 : ℝ) ^ k)) ≤
        (3 / 2 : ℝ) * Real.sqrt ((d : ℝ) * R) * (3 / 4 : ℝ) ^ k := by
      have hrew : (d : ℝ) * (2 * R / (2 : ℝ) ^ k) = 2 * ((d : ℝ) * R) * (1 / (2 : ℝ)) ^ k := by
        rw [one_div, inv_pow]; ring
      have hsqk : Real.sqrt ((1 / (2 : ℝ)) ^ k) = Real.sqrt (1 / (2 : ℝ)) ^ k := by
        calc Real.sqrt ((1 / (2 : ℝ)) ^ k)
            = Real.sqrt ((Real.sqrt (1 / (2 : ℝ)) ^ 2) ^ k) := by rw [Real.sq_sqrt (by norm_num)]
          _ = Real.sqrt ((Real.sqrt (1 / (2 : ℝ)) ^ k) ^ 2) := by rw [← pow_mul, mul_comm, pow_mul]
          _ = Real.sqrt (1 / (2 : ℝ)) ^ k := Real.sqrt_sq (by positivity)
      rw [hrew, Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num), hsqk]
      have hrt2 : Real.sqrt 2 ≤ 3 / 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      have hrt_half : Real.sqrt (1 / 2 : ℝ) ≤ 3 / 4 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      have hpow_le : Real.sqrt (1 / 2 : ℝ) ^ k ≤ (3 / 4 : ℝ) ^ k := pow_le_pow_left₀ (Real.sqrt_nonneg _) hrt_half k
      exact mul_le_mul (mul_le_mul_of_nonneg_right hrt2 (Real.sqrt_nonneg _)) hpow_le (by positivity) (by positivity)
    calc ((shell k).map (fun c => Real.log (1 + 2 * R / ‖c‖))).sum
        ≤ ((shell k).card : ℝ) * ((k : ℝ) + 2) := hsum_card
      _ ≤ (C * Real.sqrt ((d : ℝ) * (2 * R / (2 : ℝ) ^ k))) * ((k : ℝ) + 2) :=
          mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ ≤ (C * ((3 / 2 : ℝ) * Real.sqrt ((d : ℝ) * R) * (3 / 4 : ℝ) ^ k)) * ((k : ℝ) + 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt_le hC) (by positivity)
      _ = (3 / 2 : ℝ) * C * Real.sqrt ((d : ℝ) * R) * (((k : ℝ) + 2) * (3 / 4 : ℝ) ^ k) := by ring

  have hseries : ∑ k ∈ Finset.range K, ((k : ℝ) + 2) * (3 / 4 : ℝ) ^ k ≤ 20 := by
    have hexact : ∀ n : ℕ, ∑ k ∈ Finset.range n, ((k : ℝ) + 2) * (3 / 4 : ℝ) ^ k =
        20 - (4 * (n : ℝ) + 20) * (3 / 4 : ℝ) ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih, pow_succ]; push_cast; ring
    rw [hexact K]
    linarith [show (0 : ℝ) ≤ (4 * (K : ℝ) + 20) * (3 / 4 : ℝ) ^ K by positivity]
  have hinner : (Sin.map (fun c => Real.log (1 + 2 * R / ‖c‖))).sum ≤ 30 * C * Real.sqrt ((d : ℝ) * R) := by
    calc (Sin.map (fun c => Real.log (1 + 2 * R / ‖c‖))).sum
        ≤ ∑ k ∈ Finset.range K, ((shell k).map (fun c => Real.log (1 + 2 * R / ‖c‖))).sum := hsum_in_le
      _ ≤ ∑ k ∈ Finset.range K, ((3 / 2 : ℝ) * C * Real.sqrt ((d : ℝ) * R) * (((k : ℝ) + 2) * (3 / 4 : ℝ) ^ k)) :=
          Finset.sum_le_sum fun k _ => hshell_le k
      _ = (3 / 2 : ℝ) * C * Real.sqrt ((d : ℝ) * R) * ∑ k ∈ Finset.range K, ((k : ℝ) + 2) * (3 / 4 : ℝ) ^ k :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (3 / 2 : ℝ) * C * Real.sqrt ((d : ℝ) * R) * 20 :=
          mul_le_mul_of_nonneg_left hseries (by positivity)
      _ = 30 * C * Real.sqrt ((d : ℝ) * R) := by ring
  linarith

theorem integral_ball_logPos_sq_le (c : ℂ) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    (∫ z in Metric.ball (0 : ℂ) r, (logPos (s / ‖z - c‖)) ^ 2) ≤ (Real.pi / 2) * s ^ 2 := by

  have h_eps : ∀ ε : ℝ, 0 < ε → ε < s →
      (∫ z in Metric.ball (0 : ℂ) s \ Metric.closedBall (0 : ℂ) ε, (Real.log (s / ‖z‖)) ^ 2) ≤
        (Real.pi / 2) * s ^ 2 := by
    intro ε hε0 hεs

    let A : Set ℂ := Metric.ball (0 : ℂ) s \ Metric.closedBall (0 : ℂ) ε
    have hA_meas : MeasurableSet A := isOpen_ball.measurableSet.diff isClosed_closedBall.measurableSet
    rw [← integral_indicator hA_meas, ← Complex.integral_comp_polarCoord_symm]
    have htarget : polarCoord.target = Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi := rfl
    have hint_box : IntegrableOn (fun p : ℝ × ℝ => p.1 * (Real.log (s / p.1)) ^ 2)
        (Set.Ioo ε s ×ˢ Set.Ioo (-Real.pi) Real.pi) volume := by
      have hcont : ContinuousOn (fun p : ℝ × ℝ => p.1 * (Real.log (s / p.1)) ^ 2)
          (Set.Icc ε s ×ˢ Set.Icc (-Real.pi) Real.pi) :=
        continuousOn_fst.mul (((continuousOn_const.div continuousOn_fst
          (fun p (hp : p ∈ Set.Icc ε s ×ˢ Set.Icc (-Real.pi) Real.pi) => (lt_of_lt_of_le hε0 hp.1.1).ne')).log
          (fun p (hp : p ∈ Set.Icc ε s ×ˢ Set.Icc (-Real.pi) Real.pi) => (div_pos hs (lt_of_lt_of_le hε0 hp.1.1)).ne')).pow 2)
      exact (hcont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self)
    have hcongr : ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
        p.1 • A.indicator (fun z => (Real.log (s / ‖z‖)) ^ 2) (Complex.polarCoord.symm p) =
        ∫ p in Set.Ioo ε s ×ˢ Set.Ioo (-Real.pi) Real.pi, p.1 * (Real.log (s / p.1)) ^ 2 := by
      rw [← integral_indicator (measurableSet_Ioi.prod measurableSet_Ioo),
        ← integral_indicator (measurableSet_Ioo.prod measurableSet_Ioo)]
      refine integral_congr_ae (Eventually.of_forall fun ⟨ρ, θ⟩ => ?_)
      by_cases hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi
      · by_cases hρ0 : 0 < ρ
        · have hnorm : ‖Complex.polarCoord.symm (ρ, θ)‖ = ρ := by
            rw [Complex.norm_polarCoord_symm, abs_of_pos hρ0]
          by_cases hmem : ρ ∈ Set.Ioo ε s
          · have hm1 : (ρ, θ) ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi := ⟨hρ0, hθ⟩
            have hm2 : (ρ, θ) ∈ Set.Ioo ε s ×ˢ Set.Ioo (-Real.pi) Real.pi := ⟨hmem, hθ⟩
            have hA_in : Complex.polarCoord.symm (ρ, θ) ∈ A :=
              ⟨by rw [mem_ball_zero_iff, hnorm]; exact hmem.2,
               by rw [mem_closedBall_zero_iff, hnorm]; exact not_le.mpr hmem.1⟩
            rw [Set.indicator_of_mem hm1, Set.indicator_of_mem hm2, Set.indicator_of_mem hA_in, hnorm, smul_eq_mul]
          · have hm1 : (ρ, θ) ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi := ⟨hρ0, hθ⟩
            have hm2 : (ρ, θ) ∉ Set.Ioo ε s ×ˢ Set.Ioo (-Real.pi) Real.pi := fun h => hmem h.1
            have hA_out : Complex.polarCoord.symm (ρ, θ) ∉ A := by
              rintro ⟨h1, h2⟩; rw [mem_ball_zero_iff, hnorm] at h1; rw [mem_closedBall_zero_iff, hnorm] at h2
              exact hmem ⟨not_le.mp h2, h1⟩
            rw [Set.indicator_of_mem hm1, Set.indicator_of_notMem hm2, Set.indicator_of_notMem hA_out, smul_zero]
        · have h1 : (ρ, θ) ∉ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi := fun h => hρ0 h.1
          have h2 : (ρ, θ) ∉ Set.Ioo ε s ×ˢ Set.Ioo (-Real.pi) Real.pi := fun h => hρ0 (lt_trans hε0 h.1.1)
          rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
      · have h1 : (ρ, θ) ∉ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi := fun h => hθ h.2
        have h2 : (ρ, θ) ∉ Set.Ioo ε s ×ˢ Set.Ioo (-Real.pi) Real.pi := fun h => hθ h.2
        rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
    rw [htarget, hcongr, Measure.volume_eq_prod, setIntegral_prod _ hint_box]
    have hinner : ∀ ρ : ℝ, (∫ _ in Set.Ioo (-Real.pi) Real.pi, ρ * (Real.log (s / ρ)) ^ 2) =
        2 * Real.pi * (ρ * (Real.log (s / ρ)) ^ 2) := fun ρ => by
      rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo,
        ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
      ring
    simp_rw [hinner, MeasureTheory.integral_const_mul, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hεs.le]

    let F : ℝ → ℝ := fun ρ => ρ ^ 2 / 2 * (Real.log (s / ρ)) ^ 2 + ρ ^ 2 / 2 * Real.log (s / ρ) + ρ ^ 2 / 4
    have hF_deriv : ∀ ρ ∈ Set.uIcc ε s, HasDerivAt F (ρ * (Real.log (s / ρ)) ^ 2) ρ := fun ρ hρ => by
      rw [Set.uIcc_of_le hεs.le] at hρ
      have hρ0 : 0 < ρ := lt_of_lt_of_le hε0 hρ.1
      have hlogd : HasDerivAt (fun x : ℝ => Real.log (s / x)) (-ρ⁻¹) ρ := by
        have h1 : HasDerivAt (fun x : ℝ => s / x) (-s / ρ ^ 2) ρ := by
          simpa [Pi.div_def] using (hasDerivAt_const ρ s).div (hasDerivAt_id ρ) hρ0.ne'
        have h2 : HasDerivAt (fun x : ℝ => Real.log (s / x)) ((s / ρ)⁻¹ * (-s / ρ ^ 2)) ρ :=
          (Real.hasDerivAt_log (div_pos hs hρ0).ne').comp ρ h1
        exact h2.congr_deriv (by field_simp [hs.ne', hρ0.ne'])
      have hp2 : HasDerivAt (fun x : ℝ => x ^ 2 / 2) ρ ρ := by
        have := (hasDerivAt_pow 2 ρ).div_const 2; convert this using 1; ring
      have hp4 : HasDerivAt (fun x : ℝ => x ^ 2 / 4) (ρ / 2) ρ := by
        have := (hasDerivAt_pow 2 ρ).div_const 4; convert this using 1; ring
      have ht1 := hp2.mul (hlogd.pow 2)
      have ht2 := hp2.mul hlogd
      have hall : HasDerivAt F _ ρ := (ht1.add ht2).add hp4
      exact hall.congr_deriv (by simp only [Pi.pow_apply]; field_simp [hρ0.ne']; ring)
    have hcont_r : ContinuousOn (fun ρ : ℝ => ρ * (Real.log (s / ρ)) ^ 2) (Set.Icc ε s) :=
      continuousOn_id.mul (((continuousOn_const.div continuousOn_id
        (fun ρ (hρ : ρ ∈ Set.Icc ε s) => (lt_of_lt_of_le hε0 hρ.1).ne')).log
        (fun ρ (hρ : ρ ∈ Set.Icc ε s) => (div_pos hs (lt_of_lt_of_le hε0 hρ.1)).ne')).pow 2)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv (hcont_r.intervalIntegrable_of_Icc hεs.le)]
    have hFs : F s = s ^ 2 / 4 := by dsimp [F]; rw [div_self hs.ne', Real.log_one]; ring
    have hFε_nn : 0 ≤ F ε := by
      dsimp [F]
      have : ε ^ 2 / 2 * (Real.log (s / ε)) ^ 2 + ε ^ 2 / 2 * Real.log (s / ε) + ε ^ 2 / 4 =
          (ε ^ 2 / 4) * ((Real.log (s / ε)) ^ 2 + (Real.log (s / ε) + 1) ^ 2) := by ring
      rw [this]; positivity
    rw [hFs]
    nlinarith [Real.pi_pos]

  let f₀ : ℂ → ℝ := fun z => (logPos (s / ‖z‖)) ^ 2
  have hf₀_meas : Measurable f₀ := by
    unfold f₀ logPos
    exact (measurable_const.max (Real.measurable_log.comp (measurable_const.div continuous_norm.measurable))).pow_const 2

  let An : ℕ → Set ℂ := fun n => Metric.ball (0 : ℂ) s \ Metric.closedBall (0 : ℂ) (s / ((n : ℝ) + 2))
  have hAn_mono : Monotone An := fun m n hmn z hz => ⟨hz.1, fun hle => hz.2 (by
    rw [mem_closedBall_zero_iff] at hle ⊢
    have hdiv : s / ((n : ℝ) + 2) ≤ s / ((m : ℝ) + 2) :=
      div_le_div_of_nonneg_left hs.le (by positivity) (by exact_mod_cast (show m + 2 ≤ n + 2 by omega))
    exact hle.trans hdiv)⟩
  have hAn_union : (⋃ n : ℕ, An n) = Metric.ball (0 : ℂ) s \ {0} := by
    ext z
    simp only [mem_iUnion, An, mem_diff, mem_ball_zero_iff, mem_closedBall_zero_iff, mem_singleton_iff, not_le]
    constructor
    · rintro ⟨n, h1, h2⟩
      exact ⟨h1, fun h0 => by rw [h0, norm_zero] at h2; linarith [show (0 : ℝ) < s / ((n : ℝ) + 2) by positivity]⟩
    · rintro ⟨h1, hne⟩
      have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hne
      obtain ⟨n, hn⟩ := exists_nat_gt (s / ‖z‖)
      refine ⟨n, h1, ?_⟩
      rw [div_lt_iff₀ (by positivity)]
      have h2 : s < (n : ℝ) * ‖z‖ := (div_lt_iff₀ hpos).mp hn
      nlinarith
  have hAn_int_le : ∀ n : ℕ, (∫⁻ z in An n, ENNReal.ofReal (f₀ z)) ≤ ENNReal.ofReal ((Real.pi / 2) * s ^ 2) := by
    intro n
    have hε0 : 0 < s / ((n : ℝ) + 2) := by positivity
    have hεs : s / ((n : ℝ) + 2) < s := by
      rw [div_lt_iff₀ (by positivity)]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have hcongr : Set.EqOn f₀ (fun z => (Real.log (s / ‖z‖)) ^ 2) (An n) := fun z hz => by
      have hzlt : ‖z‖ < s := mem_ball_zero_iff.mp hz.1
      have hzpos : 0 < ‖z‖ := lt_trans hε0 (not_le.mp (by simpa [mem_closedBall_zero_iff] using hz.2))
      have hge1 : 1 ≤ s / ‖z‖ := (one_le_div hzpos).mpr hzlt.le
      simp [f₀, logPos, max_eq_right (Real.log_nonneg hge1)]
    have hcont_An : ContinuousOn (fun z : ℂ => (Real.log (s / ‖z‖)) ^ 2)
        (Metric.closedBall (0 : ℂ) s \ Metric.ball (0 : ℂ) (s / ((n : ℝ) + 2))) :=
      ((continuousOn_const.div continuous_norm.continuousOn
        (fun z hz => (lt_of_lt_of_le hε0 (not_lt.mp (by simpa [mem_ball_zero_iff] using hz.2))).ne')).log
        (fun z hz => (div_pos hs (lt_of_lt_of_le hε0 (not_lt.mp (by simpa [mem_ball_zero_iff] using hz.2)))).ne')).pow 2
    have hint_An : IntegrableOn f₀ (An n) volume := by
      refine ((hcont_An.integrableOn_compact ((isCompact_closedBall 0 s).diff isOpen_ball)).mono_set ?_).congr_fun
        (fun z hz => (hcongr hz).symm) (isOpen_ball.measurableSet.diff isClosed_closedBall.measurableSet)
      intro z hz
      exact ⟨ball_subset_closedBall hz.1, fun hb => hz.2 (ball_subset_closedBall hb)⟩
    rw [← ofReal_integral_eq_lintegral_ofReal hint_An (Eventually.of_forall fun _ => sq_nonneg _),
      setIntegral_congr_fun (isOpen_ball.measurableSet.diff isClosed_closedBall.measurableSet) hcongr]
    exact ENNReal.ofReal_le_ofReal (h_eps _ hε0 hεs)
  have hlint_ball : (∫⁻ z in Metric.ball (0 : ℂ) s, ENNReal.ofReal (f₀ z)) ≤
      ENNReal.ofReal ((Real.pi / 2) * s ^ 2) := by
    have hae_eq : (volume.restrict (Metric.ball (0 : ℂ) s)) = volume.restrict (Metric.ball (0 : ℂ) s \ {0}) := by
      rw [Measure.restrict_congr_set]
      exact (ae_eq_set.mpr ⟨by simp [Set.diff_diff_right_self], by
        have : (Metric.ball (0 : ℂ) s \ (Metric.ball (0 : ℂ) s \ {0})) ⊆ {0} := by intro x hx; by_contra h; exact hx.2 ⟨hx.1, h⟩
        exact measure_mono_null this (by simp)⟩).symm
    rw [hae_eq, ← hAn_union, ← lintegral_indicator (MeasurableSet.iUnion fun n => isOpen_ball.measurableSet.diff isClosed_closedBall.measurableSet)]
    have hmono_ind : Monotone (fun n z => (An n).indicator (fun w => ENNReal.ofReal (f₀ w)) z) := fun m n hmn z => by
      dsimp only
      by_cases hm : z ∈ An m
      · rw [Set.indicator_of_mem hm, Set.indicator_of_mem (hAn_mono hmn hm)]
      · rw [Set.indicator_of_notMem hm]; exact bot_le
    have hsup_eq : (⋃ n, An n).indicator (fun w => ENNReal.ofReal (f₀ w)) =
        fun z => ⨆ n, (An n).indicator (fun w => ENNReal.ofReal (f₀ w)) z := by
      ext z
      by_cases hz : z ∈ ⋃ n, An n
      · rw [Set.indicator_of_mem hz]
        rcases mem_iUnion.mp hz with ⟨n₀, hn₀⟩
        refine le_antisymm ?_ (iSup_le fun n => by by_cases h : z ∈ An n <;> simp [h])
        exact le_iSup_of_le n₀ (by rw [Set.indicator_of_mem hn₀])
      · rw [Set.indicator_of_notMem hz]
        symm
        exact iSup_eq_bot.mpr fun n => Set.indicator_of_notMem (fun h => hz (mem_iUnion.mpr ⟨n, h⟩)) _
    rw [hsup_eq]
    dsimp only
    rw [lintegral_iSup (f := fun n z => (An n).indicator (fun w => ENNReal.ofReal (f₀ w)) z)
      (fun n => (ENNReal.measurable_ofReal.comp hf₀_meas).indicator (isOpen_ball.measurableSet.diff isClosed_closedBall.measurableSet)) hmono_ind]
    refine iSup_le fun n => ?_
    rw [lintegral_indicator (isOpen_ball.measurableSet.diff isClosed_closedBall.measurableSet)]
    exact hAn_int_le n

  have hint_f₀ : IntegrableOn f₀ (Metric.ball (0 : ℂ) s) volume :=
    ⟨hf₀_meas.aestronglyMeasurable, by
      have h1 : ∫⁻ z in Metric.ball (0 : ℂ) s, ‖f₀ z‖ₑ = ∫⁻ z in Metric.ball (0 : ℂ) s, ENNReal.ofReal (f₀ z) := by
        refine setLIntegral_congr_fun isOpen_ball.measurableSet (fun z _ => ?_)
        rw [Real.enorm_eq_ofReal (sq_nonneg _)]
      rw [HasFiniteIntegral, h1]
      exact lt_of_le_of_lt hlint_ball ENNReal.ofReal_lt_top⟩
  have hshift_int : IntegrableOn (fun z => f₀ (z - c)) (Metric.ball c s) volume := by
    have h1 : Integrable ((Metric.ball (0 : ℂ) s).indicator f₀) volume :=
      (integrable_indicator_iff isOpen_ball.measurableSet).mpr hint_f₀
    have h2 : Integrable (fun z => (Metric.ball (0 : ℂ) s).indicator f₀ (z - c)) volume := h1.comp_sub_right c
    have heq : (fun z => (Metric.ball (0 : ℂ) s).indicator f₀ (z - c)) =
        (Metric.ball c s).indicator (fun z => f₀ (z - c)) := by
      ext z; by_cases hz : z ∈ Metric.ball c s
      · have hz' : z - c ∈ Metric.ball (0 : ℂ) s := by simpa [mem_ball, dist_eq_norm] using hz
        rw [Set.indicator_of_mem hz', Set.indicator_of_mem hz]
      · have hz' : z - c ∉ Metric.ball (0 : ℂ) s := by simpa [mem_ball, dist_eq_norm] using hz
        rw [Set.indicator_of_notMem hz', Set.indicator_of_notMem hz]
    exact (integrable_indicator_iff isOpen_ball.measurableSet).mp (heq ▸ h2)
  have hsub_int : IntegrableOn (fun z => f₀ (z - c)) (Metric.ball (0 : ℂ) r) volume := by
    have hzero_out : ∀ z, z ∉ Metric.ball c s → f₀ (z - c) = 0 := fun z hz => by
      have hge : s ≤ ‖z - c‖ := not_lt.mp (by simpa [mem_ball, dist_eq_norm] using hz)
      have hle1 : s / ‖z - c‖ ≤ 1 := (div_le_one (lt_of_lt_of_le hs hge)).mpr hge
      simp [f₀, logPos, max_eq_left (Real.log_nonpos (by positivity) hle1)]
    have hmeas : AEStronglyMeasurable (fun z => f₀ (z - c)) (volume.restrict (Metric.ball (0 : ℂ) r)) :=
      (hf₀_meas.comp (measurable_id.sub measurable_const)).aestronglyMeasurable
    refine ⟨hmeas, ?_⟩
    have hle : ∫⁻ z in Metric.ball (0 : ℂ) r, ‖f₀ (z - c)‖ₑ ≤ ∫⁻ z in Metric.ball c s, ‖f₀ (z - c)‖ₑ := by
      calc ∫⁻ z in Metric.ball (0 : ℂ) r, ‖f₀ (z - c)‖ₑ
          ≤ ∫⁻ z, ‖f₀ (z - c)‖ₑ := setLIntegral_le_lintegral _ _
        _ = ∫⁻ z in Metric.ball c s, ‖f₀ (z - c)‖ₑ := by
            rw [← lintegral_indicator isOpen_ball.measurableSet]
            refine lintegral_congr fun z => ?_
            by_cases hz : z ∈ Metric.ball c s
            · simp [hz]
            · simp [hz, hzero_out z hz]
    exact lt_of_le_of_lt hle hshift_int.2
  have hle_cs : (∫ z in Metric.ball (0 : ℂ) r, f₀ (z - c)) ≤ ∫ z in Metric.ball c s, f₀ (z - c) := by
    have hzero_out : ∀ z, z ∉ Metric.ball c s → f₀ (z - c) = 0 := fun z hz => by
      have hge : s ≤ ‖z - c‖ := not_lt.mp (by simpa [mem_ball, dist_eq_norm] using hz)
      have hle1 : s / ‖z - c‖ ≤ 1 := (div_le_one (lt_of_lt_of_le hs hge)).mpr hge
      simp [f₀, logPos, max_eq_left (Real.log_nonpos (by positivity) hle1)]
    calc ∫ z in Metric.ball (0 : ℂ) r, f₀ (z - c)
        = ∫ z in Metric.ball (0 : ℂ) r ∩ Metric.ball c s, f₀ (z - c) := by
          rw [← integral_indicator isOpen_ball.measurableSet, ← integral_indicator (isOpen_ball.inter isOpen_ball).measurableSet]
          refine integral_congr_ae (Eventually.of_forall fun z => ?_)
          by_cases h1 : z ∈ Metric.ball (0 : ℂ) r <;> by_cases h2 : z ∈ Metric.ball c s <;> simp [h1, h2, hzero_out]
      _ ≤ ∫ z in Metric.ball c s, f₀ (z - c) :=
          setIntegral_mono_set hshift_int (Eventually.of_forall fun _ => sq_nonneg _)
            (Eventually.of_forall Set.inter_subset_right)
  have hshift_eq : (∫ z in Metric.ball c s, f₀ (z - c)) = ∫ z in Metric.ball (0 : ℂ) s, f₀ z := by
    rw [← integral_indicator isOpen_ball.measurableSet, ← integral_indicator isOpen_ball.measurableSet,
      ← MeasureTheory.integral_sub_right_eq_self (fun z => (Metric.ball (0 : ℂ) s).indicator f₀ z) c]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    have hiff : z - c ∈ Metric.ball (0 : ℂ) s ↔ z ∈ Metric.ball c s := by simp [mem_ball, dist_eq_norm]
    by_cases h : z ∈ Metric.ball c s <;> simp [h, hiff]
  have hball_le : (∫ z in Metric.ball (0 : ℂ) s, f₀ z) ≤ (Real.pi / 2) * s ^ 2 := by
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint_ball
    rw [ENNReal.toReal_ofReal (by positivity), ← ofReal_integral_eq_lintegral_ofReal hint_f₀ (Eventually.of_forall fun _ => sq_nonneg _),
      ENNReal.toReal_ofReal (setIntegral_nonneg isOpen_ball.measurableSet (fun _ _ => sq_nonneg _))] at h1
    exact h1
  exact hle_cs.trans (hshift_eq.le.trans hball_le)

theorem poly_and_deriv_log_L2_bounds_of_sqrt_counting
    {d : ℕ} (hd : 2 ≤ d) {P_poly : ℂ[X]} (hP : IsNormalized d P_poly)
    {C R : ℝ} (hC : 0 ≤ C) (hR : 1 ≤ R)
    (hcount : ∀ s : ℝ, 0 < s →
      (((criticalCopies P_poly).filter (fun c => ‖c‖ ≤ s)).card : ℝ) ≤ C * Real.sqrt ((d : ℝ) * s)) :
    (∀ z ∈ Metric.closedBall (0 : ℂ) (2 * R),
      Real.log ‖P_poly.derivative.eval z‖ ≤ 40 * C * Real.sqrt ((d : ℝ) * R) ∧
      Real.log ‖P_poly.eval z‖ ≤ Real.log (2 * R) + 40 * C * Real.sqrt ((d : ℝ) * R)) ∧
    (∀ r : ℝ, R / 16 ≤ r → r ≤ R →
      (Real.pi * r ^ 2)⁻¹ * ∫ z in Metric.ball (0 : ℂ) r, (logNeg ‖P_poly.derivative.eval z‖) ^ 2 ≤
        (50 * C) ^ 2 * (d : ℝ) * R) := by
  have hR_pos : 0 < R := by linarith
  have hcrit_nz : ∀ c ∈ criticalCopies P_poly, c ≠ 0 := fun c hc h0 => by
    rw [h0] at hc
    have hP'_ne : P_poly.derivative ≠ 0 := by
      intro hz; have := congrArg (fun q : ℂ[X] => q.eval 0) hz; simp [hP.2.2] at this
    have := (Polynomial.mem_roots hP'_ne).mp hc
    simp [hP.2.2] at this
  have hcrit_pos : ∀ c ∈ criticalCopies P_poly, 0 < ‖c‖ := fun c hc => norm_pos_iff.mpr (hcrit_nz c hc)

  have hP'_fac : ∀ z : ℂ, P_poly.derivative.eval z = ((criticalCopies P_poly).map (fun c => 1 - z / c)).prod := by
    intro z
    have hP'_ne : P_poly.derivative ≠ 0 := by
      intro hz; have := congrArg (fun q : ℂ[X] => q.eval 0) hz; simp [hP.2.2] at this
    have hsp : P_poly.derivative.Splits := IsAlgClosed.splits _
    have heval : P_poly.derivative.eval z =
        P_poly.derivative.leadingCoeff * ((criticalCopies P_poly).map (fun c => z - c)).prod := by
      have h := congr_arg (fun q : ℂ[X] => q.eval z) hsp.eq_prod_roots
      simpa [criticalCopies, Polynomial.eval_mul, Polynomial.eval_multiset_prod,
        Multiset.map_map, Function.comp_def] using h
    have heval0 : P_poly.derivative.eval 0 =
        P_poly.derivative.leadingCoeff * ((criticalCopies P_poly).map (fun c => -c)).prod := by
      have h := congr_arg (fun q : ℂ[X] => q.eval 0) hsp.eq_prod_roots
      simpa [criticalCopies, Polynomial.eval_mul, Polynomial.eval_multiset_prod,
        Multiset.map_map, Function.comp_def] using h
    rw [hP.2.2] at heval0
    have hlead : P_poly.derivative.leadingCoeff = (((criticalCopies P_poly).map (fun c => -c)).prod)⁻¹ := by
      exact eq_inv_of_mul_eq_one_left heval0.symm
    rw [heval, hlead]
    have hratio : ∀ (M : Multiset ℂ), (∀ c ∈ M, c ≠ 0) →
        ((M.map (fun c => -c)).prod)⁻¹ * (M.map (fun c => z - c)).prod = (M.map (fun c => 1 - z / c)).prod := by
      intro M
      induction M using Multiset.induction_on with
      | empty => intro _; simp
      | @cons a M ih =>
        intro hnz
        have ha : a ≠ 0 := hnz a (Multiset.mem_cons_self a M)
        have hih := ih (fun c hc => hnz c (Multiset.mem_cons_of_mem hc))
        simp only [Multiset.map_cons, Multiset.prod_cons, mul_inv]
        have hterm : (-a)⁻¹ * (z - a) = 1 - z / a := by field_simp [ha]; ring
        calc (-a)⁻¹ * (M.map (fun c => -c)).prod⁻¹ * ((z - a) * (M.map (fun c => z - c)).prod)
            = ((-a)⁻¹ * (z - a)) * ((M.map (fun c => -c)).prod⁻¹ * (M.map (fun c => z - c)).prod) := by ring
          _ = (1 - z / a) * (M.map (fun c => 1 - z / c)).prod := by rw [hterm, hih]
    exact hratio (criticalCopies P_poly) hcrit_nz
  have hlog_sum := sum_log_one_add_le_sqrt (criticalCopies P_poly) hC hR_pos hcrit_pos hcount

  have hQ_upper : ∀ z ∈ Metric.closedBall (0 : ℂ) (2 * R),
      ‖P_poly.derivative.eval z‖ ≤ Real.exp (40 * C * Real.sqrt ((d : ℝ) * R)) := by
    intro z hz
    have hz2R : ‖z‖ ≤ 2 * R := mem_closedBall_zero_iff.mp hz
    rw [hP'_fac z]
    have hprod_le : ‖((criticalCopies P_poly).map (fun c => 1 - z / c)).prod‖ ≤
        ((criticalCopies P_poly).map (fun c => 1 + 2 * R / ‖c‖)).prod := by
      have hind : ∀ M : Multiset ℂ, ‖(M.map (fun c => 1 - z / c)).prod‖ ≤ (M.map (fun c => 1 + 2 * R / ‖c‖)).prod := by
        intro M; induction M using Multiset.induction_on with
        | empty => simp
        | cons a M ih =>
          simp only [Multiset.map_cons, Multiset.prod_cons, norm_mul]
          have h1 : ‖1 - z / a‖ ≤ 1 + 2 * R / ‖a‖ := by
            calc ‖1 - z / a‖ ≤ ‖(1 : ℂ)‖ + ‖z / a‖ := norm_sub_le _ _
              _ = 1 + ‖z‖ / ‖a‖ := by rw [norm_one, norm_div]
              _ ≤ 1 + 2 * R / ‖a‖ := by gcongr
          exact mul_le_mul h1 ih (norm_nonneg _) (by positivity)
      exact hind _
    have hexp_eq : ((criticalCopies P_poly).map (fun c => 1 + 2 * R / ‖c‖)).prod =
        Real.exp ((criticalCopies P_poly).map (fun c => Real.log (1 + 2 * R / ‖c‖))).sum := by
      have hind : ∀ M : Multiset ℂ, (M.map (fun c => 1 + 2 * R / ‖c‖)).prod =
          Real.exp (M.map (fun c => Real.log (1 + 2 * R / ‖c‖))).sum := by
        intro M; induction M using Multiset.induction_on with
        | empty => simp
        | cons a M ih =>
          simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, Real.exp_add, ← ih,
            Real.exp_log (show 0 < 1 + 2 * R / ‖a‖ by positivity)]
      exact hind _
    rw [hexp_eq] at hprod_le
    exact hprod_le.trans (Real.exp_le_exp.mpr hlog_sum)
  constructor
  · intro z hz
    have h1 : Real.log ‖P_poly.derivative.eval z‖ ≤ 40 * C * Real.sqrt ((d : ℝ) * R) := by
      by_cases h0 : ‖P_poly.derivative.eval z‖ = 0
      · rw [h0, Real.log_zero]; positivity
      · exact (Real.log_le_iff_le_exp (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))).mpr (hQ_upper z hz)

    have hP_le : ‖P_poly.eval z‖ ≤ 2 * R * Real.exp (40 * C * Real.sqrt ((d : ℝ) * R)) := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t : ℝ => P_poly.eval ((t : ℂ) * z))
        (f' := fun t : ℝ => P_poly.derivative.eval ((t : ℂ) * z) * z)
        (fun t _ => by
          have hlin : HasDerivAt (fun u : ℝ => (u : ℂ) * z) z t := by
            simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const z
          exact (P_poly.hasDerivAt ((t : ℂ) * z)).comp t hlin)
        (((P_poly.derivative.continuous.comp (Complex.continuous_ofReal.mul continuous_const)).mul continuous_const).intervalIntegrable 0 1)
      simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, hP.2.1, sub_zero] at hftc
      rw [← hftc]
      have hpt : ∀ t ∈ Set.uIoc (0 : ℝ) 1,
          ‖P_poly.derivative.eval ((t : ℂ) * z) * z‖ ≤ 2 * R * Real.exp (40 * C * Real.sqrt ((d : ℝ) * R)) := fun t ht => by
        rw [Set.uIoc_of_le zero_le_one] at ht
        have htz : (t : ℂ) * z ∈ Metric.closedBall (0 : ℂ) (2 * R) := by
          rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
          nlinarith [mem_closedBall_zero_iff.mp hz, ht.2, norm_nonneg z]
        rw [norm_mul]
        calc ‖P_poly.derivative.eval ((t : ℂ) * z)‖ * ‖z‖
            ≤ Real.exp (40 * C * Real.sqrt ((d : ℝ) * R)) * (2 * R) :=
              mul_le_mul (hQ_upper _ htz) (mem_closedBall_zero_iff.mp hz) (norm_nonneg z) (Real.exp_pos _).le
          _ = 2 * R * Real.exp (40 * C * Real.sqrt ((d : ℝ) * R)) := by ring
      simpa using intervalIntegral.norm_integral_le_of_norm_le_const hpt
    have h2 : Real.log ‖P_poly.eval z‖ ≤ Real.log (2 * R) + 40 * C * Real.sqrt ((d : ℝ) * R) := by
      by_cases h0 : ‖P_poly.eval z‖ = 0
      · rw [h0, Real.log_zero]; linarith [Real.log_nonneg (show 1 ≤ 2 * R by linarith),
          show 0 ≤ 40 * C * Real.sqrt ((d : ℝ) * R) by positivity]
      · rw [← Real.log_exp (40 * C * Real.sqrt ((d : ℝ) * R)), ← Real.log_mul (by positivity) (Real.exp_pos _).ne']
        exact Real.log_le_log (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)) hP_le
    exact ⟨h1, h2⟩

  · intro r hr_lo hr_hi
    have hr_pos : 0 < r := by linarith

    let Sin : Multiset ℂ := (criticalCopies P_poly).filter (fun c => ‖c‖ ≤ 2 * R)
    let Sout : Multiset ℂ := (criticalCopies P_poly).filter (fun c => 2 * R < ‖c‖)

    have hpt_le : ∀ z ∈ Metric.ball (0 : ℂ) r,
        logNeg ‖P_poly.derivative.eval z‖ ≤
          10 * C * Real.sqrt ((d : ℝ) * R) + (Sin.map (fun c => logPos (2 * R / ‖z - c‖))).sum := by
      intro z hz
      have hzr : ‖z‖ < r := mem_ball_zero_iff.mp hz
      have hzR : ‖z‖ ≤ R := hzr.le.trans hr_hi
      by_cases hQz0 : P_poly.derivative.eval z = 0
      ·
        simp [hQz0, logNeg]
        exact add_nonneg (by positivity) (Multiset.sum_nonneg fun x hx => by
          rcases Multiset.mem_map.mp hx with ⟨_, _, rfl⟩; exact le_max_left _ _)
      · have hP'_pos : 0 < ‖P_poly.derivative.eval z‖ := norm_pos_iff.mpr hQz0

        have hsum_neg : -Real.log ‖P_poly.derivative.eval z‖ ≤
            ((criticalCopies P_poly).map (fun c => logNeg ‖1 - z / c‖)).sum := by
          rw [hP'_fac z]
          have hind : ∀ M : Multiset ℂ, (M.map (fun c => 1 - z / c)).prod ≠ 0 →
              -Real.log ‖(M.map (fun c => 1 - z / c)).prod‖ ≤ (M.map (fun c => logNeg ‖1 - z / c‖)).sum := by
            intro M
            induction M using Multiset.induction_on with
            | empty => intro _; simp
            | cons a M ih =>
              intro hne
              simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, norm_mul] at hne ⊢
              have ha_ne : 1 - z / a ≠ 0 := left_ne_zero_of_mul hne
              have hM_ne : (M.map (fun c => 1 - z / c)).prod ≠ 0 := right_ne_zero_of_mul hne
              rw [Real.log_mul (norm_pos_iff.mpr ha_ne).ne' (norm_pos_iff.mpr hM_ne).ne']
              have h1 : -Real.log ‖1 - z / a‖ ≤ logNeg ‖1 - z / a‖ := le_max_right _ _
              linarith [ih hM_ne]
          exact hind _ (by rw [← hP'_fac z]; exact hQz0)

        have hpart : (criticalCopies P_poly) = Sout + Sin := by
          have h1 := Multiset.filter_add_not (fun c : ℂ => 2 * R < ‖c‖) (criticalCopies P_poly)
          have h2 : (criticalCopies P_poly).filter (fun c => ¬ (2 * R < ‖c‖)) = Sin := by
            dsimp [Sin]; congr 1; ext c; exact not_lt
          rw [h2] at h1; exact h1.symm

        have hout_le : (Sout.map (fun c => logNeg ‖1 - z / c‖)).sum ≤ 10 * C * Real.sqrt ((d : ℝ) * R) := by
          have h1 : (Sout.map (fun c => logNeg ‖1 - z / c‖)).sum ≤ (Sout.map (fun c => 2 * R / ‖c‖)).sum := by
            refine Multiset.sum_map_le_sum_map _ _ fun c hc => ?_
            have hc2R : 2 * R < ‖c‖ := (Multiset.mem_filter.mp hc).2
            have hc_pos : 0 < ‖c‖ := lt_trans (by positivity) hc2R
            have hq : ‖z‖ / ‖c‖ ≤ 1 / 2 := by rw [div_le_div_iff₀ hc_pos (by norm_num)]; linarith
            have h1mq : 1 / 2 ≤ 1 - ‖z‖ / ‖c‖ := by linarith
            have hlow : 1 - ‖z‖ / ‖c‖ ≤ ‖1 - z / c‖ := by
              have := norm_sub_norm_le (1 : ℂ) (z / c); rwa [norm_one, norm_div] at this
            have hlog : -Real.log ‖1 - z / c‖ ≤ 2 * (‖z‖ / ‖c‖) := by
              have hle := Real.log_le_log (by linarith : 0 < 1 - ‖z‖ / ‖c‖) hlow
              have hinv := Real.log_le_sub_one_of_pos (div_pos one_pos (by linarith : 0 < 1 - ‖z‖ / ‖c‖))
              rw [Real.log_div one_ne_zero (by linarith : 1 - ‖z‖ / ‖c‖ ≠ 0), Real.log_one, zero_sub] at hinv
              have hstep : 1 / (1 - ‖z‖ / ‖c‖) - 1 ≤ 2 * (‖z‖ / ‖c‖) := by
                rw [sub_le_iff_le_add, div_le_iff₀ (by linarith)]
                nlinarith [div_nonneg (norm_nonneg z) hc_pos.le]
              linarith
            have h2z : 2 * (‖z‖ / ‖c‖) ≤ 2 * R / ‖c‖ := by
              rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (by linarith) hc_pos.le
            exact max_le (by positivity) (hlog.trans h2z)
          exact h1.trans (dyadic_tail_reciprocal_sum_le_sqrt (criticalCopies P_poly) hC hR_pos hcount)

        have hin_le : (Sin.map (fun c => logNeg ‖1 - z / c‖)).sum ≤
            (Sin.map (fun c => logPos (2 * R / ‖z - c‖))).sum := by
          refine Multiset.sum_map_le_sum_map _ _ fun c hc => ?_
          have hc_mem : c ∈ criticalCopies P_poly := (Multiset.mem_filter.mp hc).1
          have hc_le : ‖c‖ ≤ 2 * R := (Multiset.mem_filter.mp hc).2
          have hc_pos : 0 < ‖c‖ := hcrit_pos c hc_mem
          have hzc_ne : z - c ≠ 0 := by
            intro h0; apply hQz0
            have : z = c := sub_eq_zero.mp h0
            rw [this]; exact (Polynomial.mem_roots (by intro hz; have := congrArg (fun q : ℂ[X] => q.eval 0) hz; simp [hP.2.2] at this)).mp hc_mem
          have hnorm_eq : ‖1 - z / c‖ = ‖z - c‖ / ‖c‖ := by
            have heq : 1 - z / c = -(z - c) / c := by field_simp [hcrit_nz c hc_mem]; ring
            rw [heq, norm_div, norm_neg]
          rw [hnorm_eq]
          have hlog_eq : -Real.log (‖z - c‖ / ‖c‖) = Real.log (‖c‖ / ‖z - c‖) := by
            rw [Real.log_div (norm_pos_iff.mpr hzc_ne).ne' hc_pos.ne',
              Real.log_div hc_pos.ne' (norm_pos_iff.mpr hzc_ne).ne']; ring
          unfold logNeg logPos; rw [hlog_eq]
          exact max_le_max_left 0 (Real.log_le_log (div_pos hc_pos (norm_pos_iff.mpr hzc_ne))
            (div_le_div_of_nonneg_right hc_le (norm_nonneg _)))
        rw [hpart, Multiset.map_add, Multiset.sum_add] at hsum_neg
        exact max_le (add_nonneg (by positivity) (Multiset.sum_nonneg fun x hx => by
          rcases Multiset.mem_map.mp hx with ⟨_, _, rfl⟩; exact le_max_left _ _)) (by linarith)

    set A₀ : ℝ := 10 * C * Real.sqrt ((d : ℝ) * R)
    set vol : ℝ := Real.pi * r ^ 2
    have hvol_pos : 0 < vol := by positivity
    have hvol_eq : volume.real (Metric.ball (0 : ℂ) r) = vol := by
      rw [Measure.real, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
        ENNReal.toReal_ofReal hr_pos.le, ENNReal.coe_toReal, NNReal.coe_real_pi]; ring
    have hvol_lt_top : volume (Metric.ball (0 : ℂ) r) < ⊤ := by
      rw [Complex.volume_ball]; exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) ENNReal.coe_lt_top
    haveI : IsFiniteMeasure (volume.restrict (Metric.ball (0 : ℂ) r)) := ⟨by simpa using hvol_lt_top⟩

    let fc : ℂ → ℂ → ℝ := fun c z => logPos (2 * R / ‖z - c‖)
    have hfc_sq_le : ∀ c : ℂ, (∫ z in Metric.ball (0 : ℂ) r, (fc c z) ^ 2) ≤ 2 * Real.pi * R ^ 2 := fun c => by
      have h1 := integral_ball_logPos_sq_le c hr_pos (show 0 < 2 * R by positivity)
      linarith

    have hfc_int2 : ∀ c : ℂ, IntegrableOn (fun z => (fc c z) ^ 2) (Metric.ball (0 : ℂ) r) volume := by
      intro c

      have hmeas : Measurable (fun z => (fc c z) ^ 2) := by
        unfold fc logPos
        exact (measurable_const.max (Real.measurable_log.comp
          (measurable_const.div (continuous_norm.comp (continuous_id.sub continuous_const)).measurable))).pow_const 2
      refine ⟨hmeas.aestronglyMeasurable, ?_⟩

      have hdom : ∀ z : ℂ, (fc c z) ^ 2 ≤ 16 * (2 * R) ^ (1 / 2 : ℝ) *
          (Metric.ball c (2 * R)).indicator (fun w => ‖w - c‖ ^ (-(1 / 2 : ℝ))) z := by
        intro z
        by_cases hz : z ∈ Metric.ball c (2 * R)
        · rw [Set.indicator_of_mem hz]
          by_cases hzc : z = c
          · simp [hzc, fc, logPos]
          · have hpos : 0 < ‖z - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzc)
            have hlt : ‖z - c‖ < 2 * R := by simpa [mem_ball, dist_eq_norm] using hz
            have hu1 : 1 ≤ 2 * R / ‖z - c‖ := (one_le_div hpos).mpr hlt.le
            have h2R_pos : 0 < 2 * R := by linarith
            have hlog_le : Real.log (2 * R / ‖z - c‖) ≤ 4 * (2 * R / ‖z - c‖) ^ (1 / 4 : ℝ) := by
              have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (div_pos h2R_pos hpos) (1 / 4 : ℝ))
              rw [Real.log_rpow (div_pos h2R_pos hpos)] at h1; linarith
            have hsq : (Real.log (2 * R / ‖z - c‖)) ^ 2 ≤ 16 * (2 * R / ‖z - c‖) ^ (1 / 2 : ℝ) := by
              have h1 := pow_le_pow_left₀ (Real.log_nonneg hu1) hlog_le 2
              rw [mul_pow, ← Real.rpow_natCast ((2 * R / ‖z - c‖) ^ (1 / 4 : ℝ)) 2,
                ← Real.rpow_mul (div_pos h2R_pos hpos).le] at h1
              norm_num at h1; exact h1
            have hrpow : (2 * R / ‖z - c‖) ^ (1 / 2 : ℝ) = (2 * R) ^ (1 / 2 : ℝ) * ‖z - c‖ ^ (-(1 / 2 : ℝ)) := by
              rw [Real.div_rpow h2R_pos.le hpos.le, Real.rpow_neg hpos.le, div_eq_mul_inv]
            dsimp [fc, logPos]; rw [max_eq_right (Real.log_nonneg hu1)]; rw [hrpow] at hsq; linarith
        · rw [Set.indicator_of_notMem hz, mul_zero]
          have hge : 2 * R ≤ ‖z - c‖ := not_lt.mp (by simpa [mem_ball, dist_eq_norm] using hz)
          have hle1 : 2 * R / ‖z - c‖ ≤ 1 := (div_le_one (lt_of_lt_of_le (by positivity) hge)).mpr hge
          simp [fc, logPos, max_eq_left (Real.log_nonpos (by positivity) hle1)]
      have hint_rpow : IntegrableOn (fun w : ℂ => ‖w - c‖ ^ (-(1 / 2 : ℝ))) (Metric.ball c (2 * R)) volume := by

        have hshift : IntegrableOn (fun w : ℂ => ‖w‖ ^ (-(1 / 2 : ℝ))) (Metric.ball (0 : ℂ) (2 * R)) volume := by
          have hfin : (∫⁻ w in Metric.ball (0 : ℂ) (2 * R), ‖‖w‖ ^ (-(1 / 2 : ℝ))‖ₑ) < ⊤ := by
            rw [← lintegral_indicator isOpen_ball.measurableSet, ← Complex.lintegral_comp_polarCoord_symm]
            have hle : (∫⁻ p in polarCoord.target, ENNReal.ofReal p.1 *
                (Metric.ball (0 : ℂ) (2 * R)).indicator (fun w => ‖‖w‖ ^ (-(1 / 2 : ℝ))‖ₑ) (Complex.polarCoord.symm p)) ≤
                ENNReal.ofReal (2 * Real.pi * (2 * R) ^ (3 / 2 : ℝ)) := by
              have hpt : ∀ p ∈ polarCoord.target, ENNReal.ofReal p.1 *
                  (Metric.ball (0 : ℂ) (2 * R)).indicator (fun w => ‖‖w‖ ^ (-(1 / 2 : ℝ))‖ₑ) (Complex.polarCoord.symm p) ≤
                  (Set.Ioo 0 (2 * R) ×ˢ Set.Ioo (-Real.pi) Real.pi).indicator
                    (fun _ => ENNReal.ofReal ((2 * R) ^ (1 / 2 : ℝ))) p := by
                rintro ⟨ρ, θ⟩ ⟨hρ0, hθ⟩
                have hnorm : ‖Complex.polarCoord.symm (ρ, θ)‖ = ρ := by rw [Complex.norm_polarCoord_symm, abs_of_pos hρ0]
                by_cases hρ2R : ρ < 2 * R
                · have hmem1 : Complex.polarCoord.symm (ρ, θ) ∈ Metric.ball (0 : ℂ) (2 * R) := by
                    rw [mem_ball_zero_iff, hnorm]; exact hρ2R
                  have hmem2 : (ρ, θ) ∈ Set.Ioo 0 (2 * R) ×ˢ Set.Ioo (-Real.pi) Real.pi := ⟨⟨hρ0, hρ2R⟩, hθ⟩
                  rw [Set.indicator_of_mem hmem1, Set.indicator_of_mem hmem2, hnorm,
                    Real.enorm_eq_ofReal (Real.rpow_nonneg hρ0.le _), ← ENNReal.ofReal_mul hρ0.le]
                  apply ENNReal.ofReal_le_ofReal
                  have hprod : ρ * ρ ^ (-(1 / 2 : ℝ)) = ρ ^ (1 / 2 : ℝ) := by
                    conv_lhs => arg 1; rw [← Real.rpow_one ρ]
                    rw [← Real.rpow_add hρ0]; norm_num
                  rw [hprod]; exact Real.rpow_le_rpow hρ0.le hρ2R.le (by norm_num)
                · have hnot1 : Complex.polarCoord.symm (ρ, θ) ∉ Metric.ball (0 : ℂ) (2 * R) := by
                    rw [mem_ball_zero_iff, hnorm]; exact hρ2R
                  rw [Set.indicator_of_notMem hnot1, mul_zero]; exact bot_le
              have hptgt : polarCoord.target = Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi := rfl
              rw [hptgt]
              refine (setLIntegral_mono' (measurableSet_Ioi.prod measurableSet_Ioo) hpt).trans ?_
              rw [setLIntegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo),
                Set.inter_eq_left.mpr (Set.prod_mono Set.Ioo_subset_Ioi_self Subset.rfl),
                setLIntegral_const, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo,
                sub_zero, sub_neg_eq_add, ← two_mul, ← ENNReal.ofReal_mul (by positivity),
                ← ENNReal.ofReal_mul (by positivity)]
              apply ENNReal.ofReal_le_ofReal
              have : (2 * R) ^ (1 / 2 : ℝ) * (2 * R * (2 * Real.pi)) = 2 * Real.pi * (2 * R) ^ (3 / 2 : ℝ) := by
                have h32 : (2 * R) ^ (1 / 2 : ℝ) * (2 * R) = (2 * R) ^ (3 / 2 : ℝ) := by
                  conv_lhs => arg 2; rw [← Real.rpow_one (2 * R)]
                  rw [← Real.rpow_add (by positivity : 0 < 2 * R)]; norm_num
                linear_combination 2 * Real.pi * h32
              linarith
            exact lt_of_le_of_lt hle ENNReal.ofReal_lt_top
          exact ⟨(continuous_norm.measurable.pow_const _).aestronglyMeasurable, hfin⟩
        have h1 : Integrable ((Metric.ball (0 : ℂ) (2 * R)).indicator (fun w : ℂ => ‖w‖ ^ (-(1 / 2 : ℝ)))) volume :=
          (integrable_indicator_iff isOpen_ball.measurableSet).mpr hshift
        have h2 := h1.comp_sub_right c
        have heq : (fun z => (Metric.ball (0 : ℂ) (2 * R)).indicator (fun w : ℂ => ‖w‖ ^ (-(1 / 2 : ℝ))) (z - c)) =
            (Metric.ball c (2 * R)).indicator (fun w : ℂ => ‖w - c‖ ^ (-(1 / 2 : ℝ))) := by
          ext z; by_cases hz : z ∈ Metric.ball c (2 * R)
          · have hz' : z - c ∈ Metric.ball (0 : ℂ) (2 * R) := by simpa [mem_ball, dist_eq_norm] using hz
            rw [Set.indicator_of_mem hz', Set.indicator_of_mem hz]
          · have hz' : z - c ∉ Metric.ball (0 : ℂ) (2 * R) := by simpa [mem_ball, dist_eq_norm] using hz
            rw [Set.indicator_of_notMem hz', Set.indicator_of_notMem hz]
        exact (integrable_indicator_iff isOpen_ball.measurableSet).mp (heq ▸ h2)
      have hdom_int : Integrable (fun z => 16 * (2 * R) ^ (1 / 2 : ℝ) *
          (Metric.ball c (2 * R)).indicator (fun w => ‖w - c‖ ^ (-(1 / 2 : ℝ))) z) volume :=
        (hint_rpow.integrable_indicator isOpen_ball.measurableSet).const_mul _
      exact (hdom_int.mono' (hmeas.aestronglyMeasurable) (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hdom z)).integrableOn.2

    have hfc_lp : ∀ c : ℂ, MemLp (fc c) 2 (volume.restrict (Metric.ball (0 : ℂ) r)) := fun c => by
      rw [memLp_two_iff_integrable_sq (by
        unfold fc logPos
        exact (measurable_const.max (Real.measurable_log.comp
          (measurable_const.div (continuous_norm.comp (continuous_id.sub continuous_const)).measurable))).aestronglyMeasurable)]
      exact hfc_int2 c
    have hfc_int1 : ∀ c : ℂ, IntegrableOn (fc c) (Metric.ball (0 : ℂ) r) volume := fun c =>
      (hfc_lp c).integrable one_le_two
    have hfc_prod_int : ∀ c₁ c₂ : ℂ, IntegrableOn (fun z => fc c₁ z * fc c₂ z) (Metric.ball (0 : ℂ) r) volume := fun c₁ c₂ =>
      (hfc_lp c₁).integrable_mul (hfc_lp c₂)

    have hcs_prod : ∀ c₁ c₂ : ℂ, (∫ z in Metric.ball (0 : ℂ) r, fc c₁ z * fc c₂ z) ≤ 2 * Real.pi * R ^ 2 := by
      intro c₁ c₂
      have hpt : ∀ z, fc c₁ z * fc c₂ z ≤ ((fc c₁ z) ^ 2 + (fc c₂ z) ^ 2) / 2 := fun z => by
        nlinarith [sq_nonneg (fc c₁ z - fc c₂ z)]
      have h1 := setIntegral_mono_on (hfc_prod_int c₁ c₂)
        (show IntegrableOn (fun z => ((fc c₁ z) ^ 2 + (fc c₂ z) ^ 2) / 2) (Metric.ball (0 : ℂ) r) volume from
          ((hfc_int2 c₁).add (hfc_int2 c₂)).div_const 2) isOpen_ball.measurableSet (fun z _ => hpt z)
      rw [integral_div, integral_add (hfc_int2 c₁) (hfc_int2 c₂)] at h1
      linarith [hfc_sq_le c₁, hfc_sq_le c₂]
    have hcs_single : ∀ c : ℂ, (∫ z in Metric.ball (0 : ℂ) r, fc c z) ≤
        Real.sqrt vol * Real.sqrt (2 * Real.pi * R ^ 2) := by
      intro c
      set B := Real.sqrt (2 * Real.pi * R ^ 2)
      set V := Real.sqrt vol
      have hB_pos : 0 < B := Real.sqrt_pos.mpr (by positivity)
      have hV_pos : 0 < V := Real.sqrt_pos.mpr hvol_pos
      have hpt : ∀ z, fc c z ≤ (B / (2 * V)) + (V / (2 * B)) * (fc c z) ^ 2 := fun z => by
        have hsq : 0 ≤ (Real.sqrt (B / (2 * V)) - Real.sqrt (V / (2 * B)) * fc c z) ^ 2 := sq_nonneg _
        have hprod : Real.sqrt (B / (2 * V)) * Real.sqrt (V / (2 * B)) = 1 / 2 := by
          rw [← Real.sqrt_mul (by positivity)]
          have : B / (2 * V) * (V / (2 * B)) = (1 / 2) ^ 2 := by field_simp [hB_pos.ne', hV_pos.ne']
          rw [this, Real.sqrt_sq (by norm_num)]
        have h1 : Real.sqrt (B / (2 * V)) ^ 2 = B / (2 * V) := Real.sq_sqrt (by positivity)
        have h2 : Real.sqrt (V / (2 * B)) ^ 2 = V / (2 * B) := Real.sq_sqrt (by positivity)
        have hexp : (Real.sqrt (B / (2 * V)) - Real.sqrt (V / (2 * B)) * fc c z) ^ 2 =
            B / (2 * V) - fc c z + (V / (2 * B)) * (fc c z) ^ 2 := by
          linear_combination h1 + (fc c z) ^ 2 * h2 - 2 * fc c z * hprod
        linarith
      have hc_int : IntegrableOn (fun _ : ℂ => B / (2 * V)) (Metric.ball (0 : ℂ) r) volume :=
        integrableOn_const hvol_lt_top.ne
      have h1 := setIntegral_mono_on (hfc_int1 c)
        (show IntegrableOn (fun z => (B / (2 * V)) + (V / (2 * B)) * (fc c z) ^ 2) (Metric.ball (0 : ℂ) r) volume from
          hc_int.add ((hfc_int2 c).const_mul _))
        isOpen_ball.measurableSet (fun z _ => hpt z)
      rw [integral_add hc_int ((hfc_int2 c).const_mul _),
        setIntegral_const, smul_eq_mul, hvol_eq, integral_const_mul] at h1
      have hV2 : V ^ 2 = vol := Real.sq_sqrt hvol_pos.le
      have hB2 : B ^ 2 = 2 * Real.pi * R ^ 2 := Real.sq_sqrt (by positivity)
      have hstep : vol * (B / (2 * V)) + (V / (2 * B)) * (2 * Real.pi * R ^ 2) = V * B := by
        rw [← hV2, ← hB2]; field_simp [hV_pos.ne', hB_pos.ne']; ring
      have h2 := mul_le_mul_of_nonneg_left (hfc_sq_le c) (show (0 : ℝ) ≤ V / (2 * B) by positivity)
      linarith

    have hsum_lp : MemLp (fun z => (Sin.map (fun c => fc c z)).sum) 2 (volume.restrict (Metric.ball (0 : ℂ) r)) := by
      have hind : ∀ M : Multiset ℂ, MemLp (fun z => (M.map (fun c => fc c z)).sum) 2
          (volume.restrict (Metric.ball (0 : ℂ) r)) := by
        intro M; induction M using Multiset.induction_on with
        | empty => simpa using (memLp_const (0 : ℝ))
        | cons a M ih => simpa [Pi.add_def] using (hfc_lp a).add ih
      exact hind Sin
    have hrhs_int : IntegrableOn (fun z => (A₀ + (Sin.map (fun c => fc c z)).sum) ^ 2)
        (Metric.ball (0 : ℂ) r) volume :=
      (memLp_two_iff_integrable_sq ((memLp_const A₀).add hsum_lp).aestronglyMeasurable).mp
        ((memLp_const A₀).add hsum_lp)
    have hlhs_int : IntegrableOn (fun z => (logNeg ‖P_poly.derivative.eval z‖) ^ 2)
        (Metric.ball (0 : ℂ) r) volume := by
      have hmeas : AEStronglyMeasurable (fun z => (logNeg ‖P_poly.derivative.eval z‖) ^ 2)
          (volume.restrict (Metric.ball (0 : ℂ) r)) := by
        unfold logNeg
        exact ((measurable_const.max (Real.measurable_log.comp
          (continuous_norm.comp P_poly.derivative.continuous).measurable).neg).pow_const 2).aestronglyMeasurable
      refine hrhs_int.mono' hmeas ?_
      filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with z hz
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (le_max_left _ _) (hpt_le z hz) 2
    have hmono := setIntegral_mono_on hlhs_int hrhs_int isOpen_ball.measurableSet (fun z hz =>
      pow_le_pow_left₀ (le_max_left _ _) (hpt_le z hz) 2)

    have hexpand : (∫ z in Metric.ball (0 : ℂ) r, (A₀ + (Sin.map (fun c => fc c z)).sum) ^ 2) ≤
        (A₀ * Real.sqrt vol + (Sin.card : ℝ) * Real.sqrt (2 * Real.pi * R ^ 2)) ^ 2 := by
      have h1 : ∀ M : Multiset ℂ,
          (∫ z in Metric.ball (0 : ℂ) r, (M.map (fun c => fc c z)).sum) ≤
            (M.card : ℝ) * (Real.sqrt vol * Real.sqrt (2 * Real.pi * R ^ 2)) := by
        intro M; induction M using Multiset.induction_on with
        | empty => simp
        | cons a M ih =>
          have hM_int : IntegrableOn (fun z => (M.map (fun c => fc c z)).sum) (Metric.ball (0 : ℂ) r) volume := by
            have hind : ∀ N : Multiset ℂ, IntegrableOn (fun z => (N.map (fun c => fc c z)).sum)
                (Metric.ball (0 : ℂ) r) volume := by
              intro N; induction N using Multiset.induction_on with
              | empty => simp
              | cons b N ihN => simpa [Pi.add_def] using (hfc_int1 b).add ihN
            exact hind M
          simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add, Nat.cast_one]
          rw [integral_add (hfc_int1 a) hM_int]
          linarith [hcs_single a]
      have h2 : ∀ M : Multiset ℂ,
          (∫ z in Metric.ball (0 : ℂ) r, ((M.map (fun c => fc c z)).sum) ^ 2) ≤
            ((M.card : ℝ) ^ 2) * (2 * Real.pi * R ^ 2) := by
        intro M; induction M using Multiset.induction_on with
        | empty => simp
        | cons a M ih =>
          have hM_lp : MemLp (fun z => (M.map (fun c => fc c z)).sum) 2 (volume.restrict (Metric.ball (0 : ℂ) r)) := by
            have hind : ∀ N : Multiset ℂ, MemLp (fun z => (N.map (fun c => fc c z)).sum) 2
                (volume.restrict (Metric.ball (0 : ℂ) r)) := by
              intro N; induction N using Multiset.induction_on with
              | empty => simpa using (memLp_const (0 : ℝ))
              | cons b N ihN => simpa [Pi.add_def] using (hfc_lp b).add ihN
            exact hind M
          have hM2_int : IntegrableOn (fun z => ((M.map (fun c => fc c z)).sum) ^ 2) (Metric.ball (0 : ℂ) r) volume :=
            (memLp_two_iff_integrable_sq hM_lp.aestronglyMeasurable).mp hM_lp
          have hcross_int : IntegrableOn (fun z => fc a z * (M.map (fun c => fc c z)).sum) (Metric.ball (0 : ℂ) r) volume :=
            (hfc_lp a).integrable_mul hM_lp
          have hcross_le : (∫ z in Metric.ball (0 : ℂ) r, fc a z * (M.map (fun c => fc c z)).sum) ≤
              (M.card : ℝ) * (2 * Real.pi * R ^ 2) := by
            have hind : ∀ N : Multiset ℂ,
                (∫ z in Metric.ball (0 : ℂ) r, fc a z * (N.map (fun c => fc c z)).sum) ≤
                  (N.card : ℝ) * (2 * Real.pi * R ^ 2) := by
              intro N; induction N using Multiset.induction_on with
              | empty => simp
              | cons b N ihN =>
                have hN_lp : MemLp (fun z => (N.map (fun c => fc c z)).sum) 2 (volume.restrict (Metric.ball (0 : ℂ) r)) := by
                  have h' : ∀ K : Multiset ℂ, MemLp (fun z => (K.map (fun c => fc c z)).sum) 2
                      (volume.restrict (Metric.ball (0 : ℂ) r)) := by
                    intro K; induction K using Multiset.induction_on with
                    | empty => simpa using (memLp_const (0 : ℝ))
                    | cons c K ihK => simpa [Pi.add_def] using (hfc_lp c).add ihK
                  exact h' N
                simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add, Nat.cast_one, mul_add]
                have hN_prod : IntegrableOn (fun z => fc a z * (N.map (fun c => fc c z)).sum) (Metric.ball (0 : ℂ) r) volume :=
                  (hfc_lp a).integrable_mul hN_lp
                rw [integral_add (hfc_prod_int a b) hN_prod]
                linarith [hcs_prod a b]
            exact hind M
          simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add, Nat.cast_one]
          have hsq_eq : (fun z => (fc a z + (M.map (fun c => fc c z)).sum) ^ 2) =
              fun z => (fc a z) ^ 2 + 2 * (fc a z * (M.map (fun c => fc c z)).sum) +
                ((M.map (fun c => fc c z)).sum) ^ 2 := by ext z; ring
          have h12_int : IntegrableOn (fun z => (fc a z) ^ 2 + 2 * (fc a z * (M.map (fun c => fc c z)).sum))
              (Metric.ball (0 : ℂ) r) volume := (hfc_int2 a).add (hcross_int.const_mul 2)
          rw [hsq_eq, integral_add h12_int hM2_int,
            integral_add (hfc_int2 a) (hcross_int.const_mul 2), integral_const_mul]
          linarith [hfc_sq_le a]
      have hSin1 : IntegrableOn (fun z => (Sin.map (fun c => fc c z)).sum) (Metric.ball (0 : ℂ) r) volume :=
        hsum_lp.integrable one_le_two
      have hSin2 : IntegrableOn (fun z => ((Sin.map (fun c => fc c z)).sum) ^ 2) (Metric.ball (0 : ℂ) r) volume :=
        (memLp_two_iff_integrable_sq hsum_lp.aestronglyMeasurable).mp hsum_lp
      have hsq_eq : (fun z => (A₀ + (Sin.map (fun c => fc c z)).sum) ^ 2) =
          fun z => A₀ ^ 2 + (2 * A₀) * (Sin.map (fun c => fc c z)).sum +
            ((Sin.map (fun c => fc c z)).sum) ^ 2 := by ext z; ring
      have hA_int : IntegrableOn (fun _ : ℂ => A₀ ^ 2) (Metric.ball (0 : ℂ) r) volume :=
        integrableOn_const hvol_lt_top.ne
      have hA1_int : IntegrableOn (fun z => A₀ ^ 2 + (2 * A₀) * (Sin.map (fun c => fc c z)).sum)
          (Metric.ball (0 : ℂ) r) volume := hA_int.add (hSin1.const_mul _)
      rw [hsq_eq, integral_add hA1_int hSin2,
        integral_add hA_int (hSin1.const_mul _),
        setIntegral_const, smul_eq_mul, hvol_eq, integral_const_mul]
      have hV2 : Real.sqrt vol ^ 2 = vol := Real.sq_sqrt hvol_pos.le
      have hB2 : Real.sqrt (2 * Real.pi * R ^ 2) ^ 2 = 2 * Real.pi * R ^ 2 := Real.sq_sqrt (by positivity)
      have hm1 := mul_le_mul_of_nonneg_left (h1 Sin) (show (0 : ℝ) ≤ 2 * A₀ by positivity)
      have hm2 := h2 Sin
      nlinarith

    have hcard_Sin : (Sin.card : ℝ) ≤ C * Real.sqrt ((d : ℝ) * (2 * R)) := hcount (2 * R) (by positivity)
    have hratio : Real.sqrt (2 * Real.pi * R ^ 2) / Real.sqrt vol ≤ 23 := by
      rw [div_le_iff₀ (Real.sqrt_pos.mpr hvol_pos), Real.sqrt_le_left (by positivity)]
      rw [mul_pow, Real.sq_sqrt hvol_pos.le]
      have hr2 : (R / 16) ^ 2 ≤ r ^ 2 := by nlinarith
      dsimp [vol]; nlinarith [Real.pi_pos]
    have hA_plus : A₀ + (Sin.card : ℝ) * (Real.sqrt (2 * Real.pi * R ^ 2) / Real.sqrt vol) ≤
        50 * C * Real.sqrt ((d : ℝ) * R) := by
      have hrt2 : Real.sqrt ((d : ℝ) * (2 * R)) ≤ (3 / 2 : ℝ) * Real.sqrt ((d : ℝ) * R) := by
        have hrew : (d : ℝ) * (2 * R) = 2 * ((d : ℝ) * R) := by ring
        rw [hrew, Real.sqrt_mul (by norm_num)]
        have : Real.sqrt 2 ≤ 3 / 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
        exact mul_le_mul_of_nonneg_right this (Real.sqrt_nonneg _)
      have h1 : (Sin.card : ℝ) * (Real.sqrt (2 * Real.pi * R ^ 2) / Real.sqrt vol) ≤
          (C * ((3 / 2 : ℝ) * Real.sqrt ((d : ℝ) * R))) * 23 :=
        mul_le_mul (hcard_Sin.trans (mul_le_mul_of_nonneg_left hrt2 hC)) hratio (by positivity) (by positivity)
      have hnn : 0 ≤ C * Real.sqrt ((d : ℝ) * R) := by positivity
      dsimp [A₀]; linarith
    have hfinal : vol⁻¹ * ∫ z in Metric.ball (0 : ℂ) r, (logNeg ‖P_poly.derivative.eval z‖) ^ 2 ≤
        (50 * C * Real.sqrt ((d : ℝ) * R)) ^ 2 := by
      have hdiv : vol⁻¹ * (A₀ * Real.sqrt vol + (Sin.card : ℝ) * Real.sqrt (2 * Real.pi * R ^ 2)) ^ 2 =
          (A₀ + (Sin.card : ℝ) * (Real.sqrt (2 * Real.pi * R ^ 2) / Real.sqrt vol)) ^ 2 := by
        have hV2 : Real.sqrt vol ^ 2 = vol := Real.sq_sqrt hvol_pos.le
        have hVne : Real.sqrt vol ≠ 0 := (Real.sqrt_pos.mpr hvol_pos).ne'
        conv_lhs => arg 1; arg 1; rw [← hV2]
        field_simp [hVne]
      calc vol⁻¹ * ∫ z in Metric.ball (0 : ℂ) r, (logNeg ‖P_poly.derivative.eval z‖) ^ 2
          ≤ vol⁻¹ * (A₀ * Real.sqrt vol + (Sin.card : ℝ) * Real.sqrt (2 * Real.pi * R ^ 2)) ^ 2 :=
            mul_le_mul_of_nonneg_left (hmono.trans hexpand) (inv_nonneg.mpr hvol_pos.le)
        _ = (A₀ + (Sin.card : ℝ) * (Real.sqrt (2 * Real.pi * R ^ 2) / Real.sqrt vol)) ^ 2 := hdiv
        _ ≤ (50 * C * Real.sqrt ((d : ℝ) * R)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hA_plus 2
    rw [mul_pow, Real.sq_sqrt (by positivity)] at hfinal
    linarith

end DualSmale.Step5a
end
