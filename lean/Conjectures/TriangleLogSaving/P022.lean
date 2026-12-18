import Mathlib

theorem Conjectures.TriangleLogSaving.P022 : (∀ (U : Set ℕ) (σ : ℝ),
  0 < σ → σ < 1 / 4 →
  (∀ p ∈ U, Nat.Prime p ∧ 2 < p) →
  Summable (fun p : U => Real.rpow (p.1 : ℝ) (-σ)) →
  ∀ s : ℂ, σ ≤ s.re →
    let Hp : ℕ → ℂ := fun p =>
      ((1 - (((p + 1 : ℕ) : ℂ) ^ (-s))) * (1 + ((p : ℂ) ^ (-s))))⁻¹
    (∀ p : U, Hp p.1 ≠ 0) ∧
    Summable (fun p : U => ‖Hp p.1 - 1‖) ∧
    Multipliable (fun p : U => Hp p.1) ∧
    (∏' p : U, Hp p.1) ≠ 0) := by
  intro U σ hσ_pos _ hU hsum s hs Hp
  set q : ℝ := Real.rpow (3 : ℝ) (-σ) with hq_def
  have hq_lt_one : q < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 3) (neg_lt_zero.mpr hσ_pos)
  set c : ℝ := 1 - q with hc_def
  have hc_pos : 0 < c := sub_pos.mpr hq_lt_one
  have hterm : ∀ p : U,
      Hp p.1 ≠ 0 ∧ ‖Hp p.1 - 1‖ ≤ (3 / c ^ 2) * Real.rpow (p.1 : ℝ) (-σ) := by
    intro p
    have hp2 : 2 < p.1 := (hU p.1 p.2).2
    have hp3 : (3 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hp2)
    have hp_rpos : (0 : ℝ) < (p.1 : ℝ) := by linarith
    have hp1_rpos : (0 : ℝ) < ((p.1 + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hp_ge_one : (1 : ℝ) ≤ (p.1 : ℝ) := by linarith
    have hp1_ge_one : (1 : ℝ) ≤ ((p.1 + 1 : ℕ) : ℝ) := by push_cast; linarith
    set a : ℂ := (((p.1 + 1 : ℕ) : ℂ) ^ (-s)) with ha_def
    set b : ℂ := ((p.1 : ℂ) ^ (-s)) with hb_def
    have ha_norm : ‖a‖ = Real.rpow ((p.1 + 1 : ℕ) : ℝ) (-s.re) := by
      rw [ha_def, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp1_rpos]
      simp
    have hb_norm : ‖b‖ = Real.rpow (p.1 : ℝ) (-s.re) := by
      rw [hb_def, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp_rpos]
      simp
    have hb_le : ‖b‖ ≤ Real.rpow (p.1 : ℝ) (-σ) := by
      rw [hb_norm]
      exact Real.rpow_le_rpow_of_exponent_le hp_ge_one (neg_le_neg hs)
    have ha_le : ‖a‖ ≤ Real.rpow (p.1 : ℝ) (-σ) := by
      rw [ha_norm]
      calc Real.rpow ((p.1 + 1 : ℕ) : ℝ) (-s.re)
          ≤ Real.rpow ((p.1 + 1 : ℕ) : ℝ) (-σ) :=
            Real.rpow_le_rpow_of_exponent_le hp1_ge_one (neg_le_neg hs)
        _ ≤ Real.rpow (p.1 : ℝ) (-σ) :=
            Real.rpow_le_rpow_of_nonpos hp_rpos (by push_cast; linarith) (by linarith)
    have hrpow_le_q : Real.rpow (p.1 : ℝ) (-σ) ≤ q :=
      Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 3) hp3 (by linarith)
    have ha_le_q : ‖a‖ ≤ q := ha_le.trans hrpow_le_q
    have hb_le_q : ‖b‖ ≤ q := hb_le.trans hrpow_le_q
    have h1a_ge : c ≤ ‖(1 : ℂ) - a‖ := by
      have htri : ‖(1 : ℂ)‖ - ‖a‖ ≤ ‖(1 : ℂ) - a‖ := norm_sub_norm_le 1 a
      rw [norm_one] at htri
      linarith
    have h1b_ge : c ≤ ‖(1 : ℂ) + b‖ := by
      have htri : ‖(1 : ℂ)‖ - ‖-b‖ ≤ ‖(1 : ℂ) - (-b)‖ := norm_sub_norm_le 1 (-b)
      rw [norm_one, norm_neg, sub_neg_eq_add] at htri
      linarith
    set D : ℂ := (1 - a) * (1 + b) with hD_def
    have hD_norm : c ^ 2 ≤ ‖D‖ := by
      rw [hD_def, norm_mul, sq]
      exact mul_le_mul h1a_ge h1b_ge (le_of_lt hc_pos) (norm_nonneg _)
    have hD_norm_pos : 0 < ‖D‖ := lt_of_lt_of_le (pow_pos hc_pos 2) hD_norm
    have hD_ne : D ≠ 0 := norm_pos_iff.mp hD_norm_pos
    have hHp_eq : Hp p.1 = D⁻¹ := rfl
    have hHp_ne : Hp p.1 ≠ 0 := by
      rw [hHp_eq]
      exact inv_ne_zero hD_ne
    refine ⟨hHp_ne, ?_⟩
    have hsub : Hp p.1 - 1 = (1 - D) / D := by
      rw [hHp_eq, sub_div, one_div, div_self hD_ne]
    rw [hsub, norm_div]
    have h1D : 1 - D = a - b + a * b := by
      rw [hD_def]
      ring
    have h1D_le : ‖1 - D‖ ≤ 3 * Real.rpow (p.1 : ℝ) (-σ) := by
      rw [h1D]
      have htri1 : ‖a - b + a * b‖ ≤ ‖a - b‖ + ‖a * b‖ := norm_add_le _ _
      have htri2 : ‖a - b‖ ≤ ‖a‖ + ‖b‖ := norm_sub_le _ _
      have hab_le : ‖a * b‖ ≤ Real.rpow (p.1 : ℝ) (-σ) := by
        rw [norm_mul]
        have hb_le_one : ‖b‖ ≤ 1 := le_of_lt (hb_le_q.trans_lt hq_lt_one)
        calc ‖a‖ * ‖b‖ ≤ Real.rpow (p.1 : ℝ) (-σ) * 1 :=
              mul_le_mul ha_le hb_le_one (norm_nonneg _) (Real.rpow_nonneg (le_of_lt hp_rpos) _)
          _ = Real.rpow (p.1 : ℝ) (-σ) := mul_one _
      linarith
    have h3_nonneg : 0 ≤ 3 * Real.rpow (p.1 : ℝ) (-σ) :=
      mul_nonneg (by norm_num) (Real.rpow_nonneg (le_of_lt hp_rpos) _)
    have hdiv_le : ‖1 - D‖ / ‖D‖ ≤ (3 * Real.rpow (p.1 : ℝ) (-σ)) / c ^ 2 := by
      calc ‖1 - D‖ / ‖D‖
          ≤ (3 * Real.rpow (p.1 : ℝ) (-σ)) / ‖D‖ :=
            div_le_div_of_nonneg_right h1D_le (le_of_lt hD_norm_pos)
        _ ≤ (3 * Real.rpow (p.1 : ℝ) (-σ)) / c ^ 2 :=
            div_le_div_of_nonneg_left h3_nonneg (pow_pos hc_pos 2) hD_norm
    calc ‖1 - D‖ / ‖D‖
        ≤ (3 * Real.rpow (p.1 : ℝ) (-σ)) / c ^ 2 := hdiv_le
      _ = (3 / c ^ 2) * Real.rpow (p.1 : ℝ) (-σ) := by ring
  have hHp_ne : ∀ p : U, Hp p.1 ≠ 0 := fun p => (hterm p).1
  have hsum_Hp : Summable (fun p : U => ‖Hp p.1 - 1‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => (hterm p).2)
      (hsum.mul_left (3 / c ^ 2))
  refine ⟨hHp_ne, hsum_Hp, ?_, ?_⟩
  · have hM : Multipliable (fun p : U => 1 + (Hp p.1 - 1)) :=
      multipliable_one_add_of_summable hsum_Hp
    simpa using hM
  · have hne : (∏' p : U, (1 + (Hp p.1 - 1))) ≠ 0 :=
      tprod_one_add_ne_zero_of_summable (by simpa using hHp_ne) hsum_Hp
    simpa using hne
