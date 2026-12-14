import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.DispersionPart1
namespace Conjectures.Goldbach.Maynard11over21
open Finset Filter Topology
open scoped BigOperators Classical
noncomputable section
section Dispersion2
lemma dvd_mul_sub_iff_dvd_sub_inv {a : ℤ} {d m n : ℕ} (hd : 1 ≤ d) (hcop : Nat.Coprime n d) :
    (d : ℤ) ∣ ((m * n : ℕ) : ℤ) - a ↔
      (d : ℤ) ∣ (m : ℤ) - a * ((((n : ZMod d)⁻¹).val : ℕ) : ℤ) := by
  have : NeZero d := ⟨by omega⟩
  have hu : IsUnit ((n : ℕ) : ZMod d) := (ZMod.isUnit_iff_coprime n d).mpr hcop
  have hmul_inv : ((n : ℕ) : ZMod d) * ((n : ℕ) : ZMod d)⁻¹ = 1 := ZMod.mul_inv_of_unit _ hu
  have hinv_mul : ((n : ℕ) : ZMod d)⁻¹ * ((n : ℕ) : ZMod d) = 1 := by rw [mul_comm]; exact hmul_inv
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [ZMod.natCast_zmod_val, sub_eq_zero, sub_eq_zero]
  constructor
  · intro h
    calc (m : ZMod d) = (m : ZMod d) * (((n : ℕ) : ZMod d) * ((n : ℕ) : ZMod d)⁻¹) := by rw [hmul_inv, mul_one]
      _ = ((m : ZMod d) * (n : ZMod d)) * ((n : ℕ) : ZMod d)⁻¹ := (mul_assoc ..).symm
      _ = (a : ZMod d) * ((n : ℕ) : ZMod d)⁻¹ := by rw [h]
  · intro h
    calc (m : ZMod d) * (n : ZMod d)
        = ((a : ZMod d) * ((n : ℕ) : ZMod d)⁻¹) * (n : ZMod d) := by rw [h]
      _ = (a : ZMod d) * (((n : ℕ) : ZMod d)⁻¹ * (n : ZMod d)) := mul_assoc ..
      _ = (a : ZMod d) := by rw [hinv_mul, mul_one]


lemma log_pow_le_rpow {A δ : ℝ} (hA : 0 < A) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 16 ≤ x → (Real.log x) ^ A ≤ C * x ^ δ := by
  have ho : Tendsto (fun x : ℝ => (Real.log x) ^ A / x ^ δ) atTop (𝓝 0) := by
    have h1 := (isLittleO_log_rpow_atTop (show (0 : ℝ) < δ / A by positivity)).tendsto_div_nhds_zero
    have h2 : Tendsto (fun x : ℝ => (Real.log x / x ^ (δ / A)) ^ A) atTop (𝓝 ((0 : ℝ) ^ A)) :=
      Tendsto.rpow_const h1 (Or.inr hA.le)
    rw [Real.zero_rpow hA.ne'] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop (16 : ℝ)] with x hx
    rw [Real.div_rpow (Real.log_nonneg (by linarith)) (Real.rpow_nonneg (by linarith) _),
        ← Real.rpow_mul (by linarith), div_mul_cancel₀ _ hA.ne']
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp (ho.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)))
  refine ⟨max 1 ((Real.log (max 16 X₀)) ^ A), by positivity, ?_⟩
  intro x hx
  by_cases hbig : max 16 X₀ ≤ x
  · have hlt := hX₀ x ((le_max_right 16 X₀).trans hbig)
    have h1 := ((div_lt_one (Real.rpow_pos_of_pos (by linarith) δ)).mp hlt).le
    exact h1.trans (le_mul_of_one_le_left (Real.rpow_nonneg (by linarith) _) (le_max_left _ _))
  · have hxle : x ≤ max 16 X₀ := (not_le.mp hbig).le
    have hlog := Real.rpow_le_rpow (Real.log_nonneg (by linarith)) (Real.log_le_log (by linarith) hxle) hA.le
    have hxe : 1 ≤ x ^ δ := Real.one_le_rpow (by linarith) hδ.le
    exact hlog.trans ((le_max_right _ _).trans (le_mul_of_one_le_right (by positivity) hxe))


lemma one_add_log_le_four_log {x : ℝ} (hx : 16 ≤ x) {Y : ℕ} (hY1 : 1 ≤ Y) (hYle : (Y : ℝ) ≤ 6 * x) :
    1 + Real.log (Y : ℝ) ≤ 4 * Real.log x := by
  have hx0 : 0 < x := by linarith
  have hlogx_gt1 : 1 < Real.log x := by
    have h1 : Real.exp 1 < 16 := by have := Real.exp_one_lt_d9; linarith
    simpa using Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le h1 hx)
  have h6 : Real.log 6 ≤ 2 := by
    have h6lt : (6 : ℝ) < Real.exp 2 := by
      have := Real.exp_one_gt_d9
      have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith
    simpa using (Real.log_lt_log (by norm_num) h6lt).le
  have h1 : Real.log (Y : ℝ) ≤ Real.log (6 * x) := Real.log_le_log (by exact_mod_cast hY1) hYle
  rw [Real.log_mul (by norm_num) hx0.ne'] at h1
  linarith


private def dispersionS2Drop (a : ℤ) (Q R M N : ℝ) (lam : ℕ → ℕ → ℂ) (α : ℕ → ℂ) : ℂ :=
  ∑ q ∈ (Finset.Icc 1 (⌊3 * Q⌋₊ + 1)).filter (fun q => Nat.Coprime q a.natAbs),
    ((SwitchSqrt.bumpFun ((q : ℝ) / Q) : ℝ) : ℂ) *
    ∑ r₁ ∈ (dyadicIoc R).filter (fun r₁ => Nat.Coprime r₁ a.natAbs),
      ∑ r₂ ∈ (dyadicIoc R).filter (fun r₂ => Nat.Coprime r₂ a.natAbs),
        (lam q r₁ * starRingEnd ℂ (lam q r₂) / (((q * r₂).totient : ℕ) : ℂ)) *
        ∑ n₁ ∈ (dyadicIoc N).filter (fun n₁ => Nat.Coprime n₁ (q * r₁)),
          ∑ n₂ ∈ (dyadicIoc N).filter (fun n₂ => Nat.Coprime n₂ (q * r₂)),
            α n₁ * starRingEnd ℂ (α n₂) *
            ∑ m ∈ (Finset.Icc 1 (⌊3 * M⌋₊ + 1)).filter
                (fun m => ((q * r₁ : ℕ) : ℤ) ∣ ((m * n₁ : ℕ) : ℤ) - a),
              SwitchSqrt.bumpC ((m : ℝ) / M)


private lemma dispersion2_diff_eq (a : ℤ) (Q R M N : ℝ) (lam : ℕ → ℕ → ℂ) (α : ℕ → ℂ) :
    dispersionS2 a Q R M N lam α - dispersionS2Drop a Q R M N lam α =
      -(∑ q ∈ (Finset.Icc 1 (⌊3 * Q⌋₊ + 1)).filter (fun q => Nat.Coprime q a.natAbs),
        ((SwitchSqrt.bumpFun ((q : ℝ) / Q) : ℝ) : ℂ) *
        ∑ r₁ ∈ (dyadicIoc R).filter (fun r => Nat.Coprime r a.natAbs),
          ∑ r₂ ∈ (dyadicIoc R).filter (fun r => Nat.Coprime r a.natAbs),
            (lam q r₁ * starRingEnd ℂ (lam q r₂) / (((q * r₂).totient : ℕ) : ℂ)) *
            ∑ n₁ ∈ (dyadicIoc N).filter (fun n₁ => Nat.Coprime n₁ (q * r₁)),
              ∑ n₂ ∈ (dyadicIoc N).filter (fun n₂ => Nat.Coprime n₂ (q * r₂)),
                α n₁ * starRingEnd ℂ (α n₂) *
                ∑ m ∈ (Finset.Icc 1 (⌊3 * M⌋₊ + 1)).filter
                    (fun m => ((q * r₁ : ℕ) : ℤ) ∣ ((m * n₁ : ℕ) : ℤ) - a ∧ ¬ Nat.Coprime m r₂),
                  SwitchSqrt.bumpC ((m : ℝ) / M)) := by
  unfold dispersionS2 dispersionS2Drop
  rw [← neg_sub, neg_inj, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro q _
  rw [← mul_sub]; congr 1
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro r₁ _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro r₂ _
  rw [← mul_sub]; congr 1
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro n₁ _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro n₂ _
  rw [← mul_sub]; congr 1
  have hpart := Finset.sum_filter_add_sum_filter_not
    ((Finset.Icc 1 (⌊3 * M⌋₊ + 1)).filter (fun m => ((q * r₁ : ℕ) : ℤ) ∣ ((m * n₁ : ℕ) : ℤ) - a))
    (fun m => Nat.Coprime m r₂) (fun m => SwitchSqrt.bumpC ((m : ℝ) / M))
  simp only [Finset.filter_filter] at hpart
  linear_combination -hpart


private lemma dispersion2_inner_norm_le {a : ℤ} {M N : ℝ} (hM_pos : 0 < M)
    (α : ℕ → ℂ) (q r₁ r₂ : ℕ) :
    ‖∑ n₁ ∈ (dyadicIoc N).filter (fun n₁ => Nat.Coprime n₁ (q * r₁)),
      ∑ n₂ ∈ (dyadicIoc N).filter (fun n₂ => Nat.Coprime n₂ (q * r₂)),
        α n₁ * starRingEnd ℂ (α n₂) *
        ∑ m ∈ (Finset.Icc 1 (⌊3 * M⌋₊ + 1)).filter
            (fun m => ((q * r₁ : ℕ) : ℤ) ∣ ((m * n₁ : ℕ) : ℤ) - a ∧ ¬ Nat.Coprime m r₂),
          SwitchSqrt.bumpC ((m : ℝ) / M)‖ ≤
      ∑ n₁ ∈ dyadicIoc N, ∑ m ∈ Finset.Icc 1 (⌊3 * M⌋₊ + 1),
        (∑ n₂ ∈ dyadicIoc N, ‖α n₂‖) *
          (if M / 2 < (m : ℝ) ∧ ((q * r₁ : ℕ) : ℤ) ∣ ((m * n₁ : ℕ) : ℤ) - a ∧ ¬ Nat.Coprime m r₂
           then ‖α n₁‖ else 0) := by
  let X_m : ℕ := ⌊3 * M⌋₊ + 1
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun n₁ _ => ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun n₁ _ _ => Finset.sum_nonneg fun m _ => mul_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) (by
        by_cases hc : M / 2 < (m : ℝ) ∧ ((q * r₁ : ℕ) : ℤ) ∣ ((m * n₁ : ℕ) : ℤ) - a ∧ ¬ Nat.Coprime m r₂
        · rw [ite_eq_left hc]; exact norm_nonneg _
        · rw [ite_eq_right hc]))))
  have hfac : (∑ n₂ ∈ (dyadicIoc N).filter (fun n₂ => Nat.Coprime n₂ (q * r₂)),
      α n₁ * starRingEnd ℂ (α n₂) *
        ∑ m ∈ (Finset.Icc 1 X_m).filter
            (fun m => ((q * r₁ : ℕ) : ℤ) ∣ ((m * n₁ : ℕ) : ℤ) - a ∧ ¬ Nat.Coprime m r₂),
          SwitchSqrt.bumpC ((m : ℝ) / M)) =
      (∑ n₂ ∈ (dyadicIoc N).filter (fun n₂ => Nat.Coprime n₂ (q * r₂)), starRingEnd ℂ (α n₂)) *
      (α n₁ * ∑ m ∈ (Finset.Icc 1 X_m).filter
          (fun m => ((q * r₁ : ℕ) : ℤ) ∣ ((m * n₁ : ℕ) : ℤ) - a ∧ ¬ Nat.Coprime m r₂),
        SwitchSqrt.bumpC ((m : ℝ) / M)) := by
    rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro _ _; ring
  rw [hfac, norm_mul, norm_mul]
  have hn2_bd : ‖∑ n₂ ∈ (dyadicIoc N).filter (fun n₂ => Nat.Coprime n₂ (q * r₂)), starRingEnd ℂ (α n₂)‖ ≤
      ∑ n₂ ∈ dyadicIoc N, ‖α n₂‖ :=
    (norm_sum_le _ _).trans ((Finset.sum_le_sum fun _ _ => by rw [starRingEnd_apply, norm_star]).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => norm_nonneg _)))
  have hm_bd : ‖∑ m ∈ (Finset.Icc 1 X_m).filter
        (fun m => ((q * r₁ : ℕ) : ℤ) ∣ ((m * n₁ : ℕ) : ℤ) - a ∧ ¬ Nat.Coprime m r₂),
      SwitchSqrt.bumpC ((m : ℝ) / M)‖ ≤
      ∑ m ∈ Finset.Icc 1 X_m,
        if M / 2 < (m : ℝ) ∧ ((q * r₁ : ℕ) : ℤ) ∣ ((m * n₁ : ℕ) : ℤ) - a ∧ ¬ Nat.Coprime m r₂
        then (1 : ℝ) else 0 := by
    rw [Finset.sum_filter]
    refine (norm_sum_le _ _).trans ?_
    apply Finset.sum_le_sum; intro m _
    by_cases hcond : ((q * r₁ : ℕ) : ℤ) ∣ ((m * n₁ : ℕ) : ℤ) - a ∧ ¬ Nat.Coprime m r₂
    · rw [ite_eq_left hcond]
      by_cases hbm : SwitchSqrt.bumpC ((m : ℝ) / M) = 0
      · rw [hbm, norm_zero]
        by_cases h2 : M / 2 < (m : ℝ) ∧ ((q * r₁ : ℕ) : ℤ) ∣ ((m * n₁ : ℕ) : ℤ) - a ∧ ¬ Nat.Coprime m r₂
        · rw [ite_eq_left h2]; norm_num
        · rw [ite_eq_right h2]
      · have hmlo := (bumpC_ne_zero_bounds hM_pos hbm).1
        have h2 : M / 2 < (m : ℝ) ∧ ((q * r₁ : ℕ) : ℤ) ∣ ((m * n₁ : ℕ) : ℤ) - a ∧ ¬ Nat.Coprime m r₂ := ⟨hmlo, hcond⟩
        rw [ite_eq_left h2]
        simp only [SwitchSqrt.bumpC, Complex.norm_real, Real.norm_of_nonneg (SwitchSqrt.bumpFun_nonneg _)]
        exact SwitchSqrt.bumpFun_le_one _
    · have hnc : ¬ (M / 2 < (m : ℝ) ∧ ((q * r₁ : ℕ) : ℤ) ∣ ((m * n₁ : ℕ) : ℤ) - a ∧ ¬ Nat.Coprime m r₂) :=
        fun h => hcond h.2
      rw [ite_eq_right hcond, ite_eq_right hnc, norm_zero]
  calc ‖∑ n₂ ∈ (dyadicIoc N).filter (fun n₂ => Nat.Coprime n₂ (q * r₂)), starRingEnd ℂ (α n₂)‖ *
        (‖α n₁‖ * ‖∑ m ∈ (Finset.Icc 1 X_m).filter
            (fun m => ((q * r₁ : ℕ) : ℤ) ∣ ((m * n₁ : ℕ) : ℤ) - a ∧ ¬ Nat.Coprime m r₂),
          SwitchSqrt.bumpC ((m : ℝ) / M)‖)
      ≤ (∑ n₂ ∈ dyadicIoc N, ‖α n₂‖) *
          (‖α n₁‖ * ∑ m ∈ Finset.Icc 1 X_m,
            if M / 2 < (m : ℝ) ∧ ((q * r₁ : ℕ) : ℤ) ∣ ((m * n₁ : ℕ) : ℤ) - a ∧ ¬ Nat.Coprime m r₂
            then (1 : ℝ) else 0) :=
        mul_le_mul hn2_bd (mul_le_mul_of_nonneg_left hm_bd (norm_nonneg _)) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    _ = ∑ m ∈ Finset.Icc 1 X_m, (∑ n₂ ∈ dyadicIoc N, ‖α n₂‖) *
          (if M / 2 < (m : ℝ) ∧ ((q * r₁ : ℕ) : ℤ) ∣ ((m * n₁ : ℕ) : ℤ) - a ∧ ¬ Nat.Coprime m r₂
           then ‖α n₁‖ else 0) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro m _; split_ifs <;> ring


private noncomputable def d2DropTerm (a : ℤ) (B₀ x Q M : ℝ)
    (lam : ℕ → ℕ → ℂ) (α : ℕ → ℂ) (q r₁ r₂ n₁ m : ℕ) : ℝ :=
  if M / 2 < (m : ℝ) ∧ Q / 2 < (q : ℝ) ∧ ((q * r₁ : ℕ) : ℤ) ∣ ((m * n₁ : ℕ) : ℤ) - a ∧
     ¬ Nat.Coprime m r₂ ∧ lam q r₂ ≠ 0
  then (16 * Real.log x / Q) * ‖α n₁‖ *
      ((q.divisors.card : ℝ) ^ (2 * B₀)) * ((r₁.divisors.card : ℝ) ^ B₀) *
      (((r₂.divisors.card : ℝ) ^ B₀) / (r₂.totient : ℝ))
  else 0


private lemma d2_coef_bound {B₀ x Q : ℝ} (hB₀ : 1 ≤ B₀) (hQ_pos : 0 < Q)
    (hlogx_gt1 : 1 < Real.log x) {X_q : ℕ} (hlogQ : 1 + Real.log (X_q : ℝ) ≤ 4 * Real.log x)
    {lam : ℕ → ℕ → ℂ} (hlam : LamDivisorBounded B₀ lam)
    {q r₁ r₂ : ℕ} (hq1 : 1 ≤ q) (hq_le : (q : ℝ) ≤ (X_q : ℝ)) (hqlo : Q / 2 < (q : ℝ))
    (hr₁1 : 1 ≤ r₁) (hr₂1 : 1 ≤ r₂) :
    ‖lam q r₁ * starRingEnd ℂ (lam q r₂) / (((q * r₂).totient : ℕ) : ℂ)‖ ≤
      (16 * Real.log x / Q) * ((q.divisors.card : ℝ) ^ (2 * B₀)) * ((r₁.divisors.card : ℝ) ^ B₀) *
        (((r₂.divisors.card : ℝ) ^ B₀) / (r₂.totient : ℝ)) := by
  rw [norm_div, norm_mul, starRingEnd_apply, norm_star, Complex.norm_natCast]
  have hnum := h5Dispersion_norm_lam_mul_le hB₀ hlam hq1 hr₁1 hr₂1
  have htot_ge : (q.totient : ℝ) * (r₂.totient : ℝ) ≤ ((q * r₂).totient : ℝ) := by
    exact_mod_cast ExceptionalModuli.totient_mul_ge q r₂
  have hqt_pos : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq1
  have hr2t_pos : (0 : ℝ) < (r₂.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hr₂1
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have hq_inv : (1 : ℝ) / (q.totient : ℝ) ≤ 16 * Real.log x / Q := by
    have hdiv := ExceptionalModuli.div_totient_le_two_mul_one_add_log q hq1
    have hlogq : 1 + Real.log (q : ℝ) ≤ 4 * Real.log x := by
      linarith [Real.log_le_log hq_pos hq_le, hlogQ]
    calc (1 : ℝ) / (q.totient : ℝ) = ((q : ℝ) / (q.totient : ℝ)) / (q : ℝ) := by field_simp [hqt_pos.ne']
      _ ≤ (2 * (1 + Real.log (q : ℝ))) / (q : ℝ) := div_le_div_of_nonneg_right hdiv hq_pos.le
      _ ≤ (8 * Real.log x) / (Q / 2) := div_le_div₀ (by linarith) (by linarith) (half_pos hQ_pos) hqlo.le
      _ = 16 * Real.log x / Q := by ring
  have hnum_nn : 0 ≤ (q.divisors.card : ℝ) ^ (2 * B₀) * (r₁.divisors.card : ℝ) ^ B₀ * (r₂.divisors.card : ℝ) ^ B₀ :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hdiv := div_le_div₀ hnum_nn hnum (mul_pos hqt_pos hr2t_pos) htot_ge
  calc ‖lam q r₁‖ * ‖lam q r₂‖ / ((q * r₂).totient : ℝ)
      ≤ ((q.divisors.card : ℝ) ^ (2 * B₀) * (r₁.divisors.card : ℝ) ^ B₀ * (r₂.divisors.card : ℝ) ^ B₀) /
          ((q.totient : ℝ) * (r₂.totient : ℝ)) := hdiv
    _ = (1 / (q.totient : ℝ)) * ((q.divisors.card : ℝ) ^ (2 * B₀)) *
          ((r₁.divisors.card : ℝ) ^ B₀) * (((r₂.divisors.card : ℝ) ^ B₀) / (r₂.totient : ℝ)) := by ring
    _ ≤ (16 * Real.log x / Q) * ((q.divisors.card : ℝ) ^ (2 * B₀)) *
          ((r₁.divisors.card : ℝ) ^ B₀) * (((r₂.divisors.card : ℝ) ^ B₀) / (r₂.totient : ℝ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hq_inv
          (Real.rpow_nonneg (Nat.cast_nonneg _) _))
          (Real.rpow_nonneg (Nat.cast_nonneg _) _))
          (div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) hr2t_pos.le)


private lemma d2_pointwise_term_le {a : ℤ} {B₀ x Q M N : ℝ}
    {lam : ℕ → ℕ → ℂ} {α : ℕ → ℂ}
    {q r₁ r₂ n₁ m : ℕ} (hqlo : Q / 2 < (q : ℝ)) (hlam2_0 : lam q r₂ ≠ 0) :
    ((16 * Real.log x / Q) * ((q.divisors.card : ℝ) ^ (2 * B₀)) * ((r₁.divisors.card : ℝ) ^ B₀) *
      (((r₂.divisors.card : ℝ) ^ B₀) / (r₂.totient : ℝ))) *
      ((∑ n₂ ∈ dyadicIoc N, ‖α n₂‖) *
        if M / 2 < (m : ℝ) ∧ ((q * r₁ : ℕ) : ℤ) ∣ ((m * n₁ : ℕ) : ℤ) - a ∧ ¬ Nat.Coprime m r₂
        then ‖α n₁‖ else 0) ≤
      (∑ n₂ ∈ dyadicIoc N, ‖α n₂‖) * d2DropTerm a B₀ x Q M lam α q r₁ r₂ n₁ m := by
  unfold d2DropTerm
  by_cases hc : M / 2 < (m : ℝ) ∧ ((q * r₁ : ℕ) : ℤ) ∣ ((m * n₁ : ℕ) : ℤ) - a ∧ ¬ Nat.Coprime m r₂
  · have hc2 : M / 2 < (m : ℝ) ∧ Q / 2 < (q : ℝ) ∧ ((q * r₁ : ℕ) : ℤ) ∣ ((m * n₁ : ℕ) : ℤ) - a ∧
        ¬ Nat.Coprime m r₂ ∧ lam q r₂ ≠ 0 := ⟨hc.1, hqlo, hc.2.1, hc.2.2, hlam2_0⟩
    rw [ite_eq_left hc, ite_eq_left hc2]
    exact le_of_eq (by ring)
  · have hnc : ¬ (M / 2 < (m : ℝ) ∧ Q / 2 < (q : ℝ) ∧
        ((q * r₁ : ℕ) : ℤ) ∣ ((m * n₁ : ℕ) : ℤ) - a ∧ ¬ Nat.Coprime m r₂ ∧ lam q r₂ ≠ 0) :=
      fun h => hc ⟨h.1, h.2.2.1, h.2.2.2.1⟩
    rw [ite_eq_right hc, ite_eq_right hnc, mul_zero, mul_zero]


private lemma dispersion2_drop_coprime_push
    {a : ℤ} {B₀ : ℝ} (hB₀ : 1 ≤ B₀)
    {x Q R M N : ℝ} (hx : 16 ≤ x) (hQ : (1 : ℝ) / 2 ≤ Q) (_hR : (1 : ℝ) / 2 ≤ R)
    (hM : 1 ≤ M) (hQx : Q ≤ x)
    {lam : ℕ → ℕ → ℂ} {α : ℕ → ℂ} (hlam : LamDivisorBounded B₀ lam) :
    ‖dispersionS2 a Q R M N lam α - dispersionS2Drop a Q R M N lam α‖ ≤
      (∑ n₂ ∈ dyadicIoc N, ‖α n₂‖) *
      ∑ m ∈ Finset.Icc 1 (⌊3 * M⌋₊ + 1), ∑ n₁ ∈ dyadicIoc N,
        ∑ q ∈ (Finset.Icc 1 (⌊3 * Q⌋₊ + 1)).filter (fun q => Nat.Coprime q a.natAbs),
          ∑ r₁ ∈ (dyadicIoc R).filter (fun r => Nat.Coprime r a.natAbs),
            ∑ r₂ ∈ (dyadicIoc R).filter (fun r => Nat.Coprime r a.natAbs),
              d2DropTerm a B₀ x Q M lam α q r₁ r₂ n₁ m := by
  have hQ_pos : 0 < Q := by linarith
  have hM_pos : 0 < M := by linarith
  have hlogx_gt1 : 1 < Real.log x := by
    have h1 : Real.exp 1 < 16 := by have := Real.exp_one_lt_d9; linarith
    simpa using Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le h1 hx)
  let X_q : ℕ := ⌊3 * Q⌋₊ + 1
  let X_m : ℕ := ⌊3 * M⌋₊ + 1
  let Qset := (Finset.Icc 1 X_q).filter (fun q => Nat.Coprime q a.natAbs)
  let Rset := (dyadicIoc R).filter (fun r => Nat.Coprime r a.natAbs)
  have hXq_le : (X_q : ℝ) ≤ 6 * x := by
    dsimp only [X_q]; push_cast
    have := Nat.floor_le (by positivity : 0 ≤ 3 * Q)
    linarith
  have hlogQ := one_add_log_le_four_log hx (by omega : 1 ≤ X_q) hXq_le
  rw [dispersion2_diff_eq, norm_neg]
  have hF_nn : ∀ q r₁ r₂ n₁ m, 0 ≤ d2DropTerm a B₀ x Q M lam α q r₁ r₂ n₁ m := fun q r₁ r₂ n₁ m => by
    unfold d2DropTerm
    by_cases hc : M / 2 < (m : ℝ) ∧ Q / 2 < (q : ℝ) ∧ ((q * r₁ : ℕ) : ℤ) ∣ ((m * n₁ : ℕ) : ℤ) - a ∧
        ¬ Nat.Coprime m r₂ ∧ lam q r₂ ≠ 0
    · rw [ite_eq_left hc]
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg (by norm_num) (by linarith)) hQ_pos.le)
        (norm_nonneg _)) (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
        (div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _))
    · rw [ite_eq_right hc]
  have h1 : ‖∑ q ∈ Qset, ((SwitchSqrt.bumpFun ((q : ℝ) / Q) : ℝ) : ℂ) *
      ∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset,
        (lam q r₁ * starRingEnd ℂ (lam q r₂) / (((q * r₂).totient : ℕ) : ℂ)) *
        ∑ n₁ ∈ (dyadicIoc N).filter (fun n₁ => Nat.Coprime n₁ (q * r₁)),
          ∑ n₂ ∈ (dyadicIoc N).filter (fun n₂ => Nat.Coprime n₂ (q * r₂)),
            α n₁ * starRingEnd ℂ (α n₂) *
            ∑ m ∈ (Finset.Icc 1 X_m).filter
                (fun m => ((q * r₁ : ℕ) : ℤ) ∣ ((m * n₁ : ℕ) : ℤ) - a ∧ ¬ Nat.Coprime m r₂),
              SwitchSqrt.bumpC ((m : ℝ) / M)‖ ≤
      ∑ q ∈ Qset, ∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset, ∑ n₁ ∈ dyadicIoc N, ∑ m ∈ Finset.Icc 1 X_m,
        (∑ n₂ ∈ dyadicIoc N, ‖α n₂‖) * d2DropTerm a B₀ x Q M lam α q r₁ r₂ n₁ m := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q hq => ?_)
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
    have hq_le : (q : ℝ) ≤ (X_q : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).2
    by_cases hbq : SwitchSqrt.bumpFun ((q : ℝ) / Q) = 0
    · rw [hbq, Complex.ofReal_zero, zero_mul, norm_zero]
      exact Finset.sum_nonneg fun r₁ _ => Finset.sum_nonneg fun r₂ _ =>
        Finset.sum_nonneg fun n₁ _ => Finset.sum_nonneg fun m _ =>
          mul_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) (hF_nn q r₁ r₂ n₁ m)
    · have hqlo : Q / 2 < (q : ℝ) := (bumpFun_ne_zero_bounds hQ_pos hbq).1
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (SwitchSqrt.bumpFun_nonneg _)]
      refine (mul_le_of_le_one_left (norm_nonneg _) (SwitchSqrt.bumpFun_le_one _)).trans ?_
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r₁ hr₁ => ?_)
      have hr₁1 : 1 ≤ r₁ := (Finset.mem_Icc.mp (dyadicIoc_subset_Icc_nonneg R (Finset.mem_filter.mp hr₁).1)).1
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r₂ hr₂ => ?_)
      have hr₂1 : 1 ≤ r₂ := (Finset.mem_Icc.mp (dyadicIoc_subset_Icc_nonneg R (Finset.mem_filter.mp hr₂).1)).1
      by_cases hlam2_0 : lam q r₂ = 0
      · conv_lhs => rw [hlam2_0, map_zero, mul_zero, zero_div, zero_mul, norm_zero]
        exact Finset.sum_nonneg fun n₁ _ => Finset.sum_nonneg fun m _ =>
          mul_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) (hF_nn q r₁ r₂ n₁ m)
      · rw [norm_mul]
        have hcoef := d2_coef_bound hB₀ hQ_pos hlogx_gt1 hlogQ hlam hq1 hq_le hqlo hr₁1 hr₂1
        have hinner := dispersion2_inner_norm_le (a := a) (N := N) hM_pos α q r₁ r₂
        have hcoef_nn : 0 ≤ (16 * Real.log x / Q) * ((q.divisors.card : ℝ) ^ (2 * B₀)) * ((r₁.divisors.card : ℝ) ^ B₀) *
            (((r₂.divisors.card : ℝ) ^ B₀) / (r₂.totient : ℝ)) :=
          mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg (by norm_num) (by linarith)) hQ_pos.le)
            (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
            (div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _))
        refine (mul_le_mul hcoef hinner (norm_nonneg _) hcoef_nn).trans ?_
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum; intro n₁ _
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum; intro m _
        exact d2_pointwise_term_le hqlo hlam2_0
  refine h1.trans_eq ?_
  have hpull : (∑ q ∈ Qset, ∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset, ∑ n₁ ∈ dyadicIoc N, ∑ m ∈ Finset.Icc 1 X_m,
        (∑ n₂ ∈ dyadicIoc N, ‖α n₂‖) * d2DropTerm a B₀ x Q M lam α q r₁ r₂ n₁ m) =
      (∑ n₂ ∈ dyadicIoc N, ‖α n₂‖) *
      ∑ q ∈ Qset, ∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset, ∑ n₁ ∈ dyadicIoc N, ∑ m ∈ Finset.Icc 1 X_m,
        d2DropTerm a B₀ x Q M lam α q r₁ r₂ n₁ m := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro _ _
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro _ _
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro _ _
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro _ _
    rw [Finset.mul_sum]
  rw [hpull, h5Dispersion_sum_swap_5]


lemma sum_divisors_rpow_div_totient_dvd_prime_le
    {B₀ x : ℝ} (hB₀ : 1 ≤ B₀) {kB N_top : ℕ} (hkB : kB = ⌈B₀⌉₊)
    (hNtop1 : 1 ≤ N_top) (hlogN : 1 + Real.log (N_top : ℝ) ≤ 4 * Real.log x)
    {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N_top) {p : ℕ} (hp : p.Prime) :
    (∑ r ∈ S.filter (fun r => p ∣ r), ((r.divisors.card : ℝ) ^ B₀) / (r.totient : ℝ)) ≤
      (2 ^ (kB + 2) / (p : ℝ)) * (4 * Real.log x) ^ (2 ^ kB + 1) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hsub_img : (S.filter (fun r => p ∣ r)).image (fun r => r / p) ⊆ Finset.Icc 1 N_top := by
    intro r' hr'
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hr'
    obtain ⟨hrS, hpr⟩ := Finset.mem_filter.mp hr
    have hrI := Finset.mem_Icc.mp (hS hrS)
    have hpos : 1 ≤ r / p := Nat.div_pos (Nat.le_of_dvd hrI.1 hpr) hp.pos
    exact Finset.mem_Icc.mpr ⟨hpos, (Nat.div_le_self r p).trans hrI.2⟩
  have hinj : Set.InjOn (fun r => r / p) (S.filter (fun r => p ∣ r) : Set ℕ) := by
    intro r₁ hr₁ r₂ hr₂ heq
    dsimp only at heq
    have h1 := (Finset.mem_filter.mp hr₁).2
    have h2 := (Finset.mem_filter.mp hr₂).2
    rw [← Nat.mul_div_cancel' h1, ← Nat.mul_div_cancel' h2, heq]
  have hpt : ∀ r ∈ S.filter (fun r => p ∣ r),
      ((r.divisors.card : ℝ) ^ B₀) / (r.totient : ℝ) ≤
        ((2 : ℝ) ^ (kB + 1) / (p : ℝ)) * ((((r / p).divisors.card : ℝ) ^ B₀) / ((r / p).totient : ℝ)) := by
    intro r hr
    obtain ⟨hrS, hpr⟩ := Finset.mem_filter.mp hr
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp (hS hrS)).1
    let r' := r / p
    have hr'_eq : p * r' = r := Nat.mul_div_cancel' hpr
    have hr'1 : 1 ≤ r' := Nat.div_pos (Nat.le_of_dvd hr1 hpr) hp.pos
    have hdiv_le : (r.divisors.card : ℝ) ≤ 2 * (r'.divisors.card : ℝ) := by
      have h1 : r.divisors.card ≤ p.divisors.card * r'.divisors.card := by
        rw [← hr'_eq]; exact card_divisors_mul_le hp.one_le hr'1
      have hp_div : p.divisors.card = 2 := by rw [hp.divisors]; simp [hp.ne_one.symm]
      rw [hp_div] at h1; exact_mod_cast h1
    have hpow_le : (r.divisors.card : ℝ) ^ B₀ ≤ (2 : ℝ) ^ kB * (r'.divisors.card : ℝ) ^ B₀ := by
      have h1 := (Real.rpow_le_rpow (Nat.cast_nonneg _) hdiv_le (by linarith : (0 : ℝ) ≤ B₀)).trans_eq
        (Real.mul_rpow (by norm_num) (Nat.cast_nonneg _))
      have h2 : (2 : ℝ) ^ B₀ ≤ (2 : ℝ) ^ kB := by
        rw [hkB, ← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil B₀)
      exact h1.trans (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    have htot_ge : ((p : ℝ) / 2) * (r'.totient : ℝ) ≤ (r.totient : ℝ) := by
      have h1 : p.totient * r'.totient ≤ r.totient := by
        rw [← hr'_eq]; exact ExceptionalModuli.totient_mul_ge p r'
      have hptot : p.totient = p - 1 := Nat.totient_prime hp
      have hp2 : 2 ≤ p := hp.two_le
      have h1R : ((p - 1 : ℕ) : ℝ) * (r'.totient : ℝ) ≤ (r.totient : ℝ) := by
        rw [← hptot]; exact_mod_cast h1
      have hp_half : (p : ℝ) / 2 ≤ ((p - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub hp.one_le, Nat.cast_one]
        have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
        linarith
      exact (mul_le_mul_of_nonneg_right hp_half (Nat.cast_nonneg _)).trans h1R
    have hr't_pos : (0 : ℝ) < (r'.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hr'1
    have hdiv_bd := div_le_div₀ (mul_nonneg (pow_nonneg (by norm_num) kB) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      hpow_le (mul_pos (half_pos hp_pos) hr't_pos) htot_ge
    dsimp only [r'] at hdiv_bd hr't_pos ⊢
    refine hdiv_bd.trans_eq ?_
    rw [pow_succ]; field_simp [hp_pos.ne', hr't_pos.ne']
  calc (∑ r ∈ S.filter (fun r => p ∣ r), ((r.divisors.card : ℝ) ^ B₀) / (r.totient : ℝ))
      ≤ ∑ r ∈ S.filter (fun r => p ∣ r),
          ((2 : ℝ) ^ (kB + 1) / (p : ℝ)) * ((((r / p).divisors.card : ℝ) ^ B₀) / ((r / p).totient : ℝ)) :=
        Finset.sum_le_sum hpt
    _ = ((2 : ℝ) ^ (kB + 1) / (p : ℝ)) *
          ∑ r ∈ S.filter (fun r => p ∣ r), (((r / p).divisors.card : ℝ) ^ B₀) / ((r / p).totient : ℝ) :=
        (Finset.mul_sum ..).symm
    _ = ((2 : ℝ) ^ (kB + 1) / (p : ℝ)) *
          ∑ r' ∈ (S.filter (fun r => p ∣ r)).image (fun r => r / p),
            ((r'.divisors.card : ℝ) ^ B₀) / (r'.totient : ℝ) := by
        rw [Finset.sum_image (f := fun r' : ℕ => ((r'.divisors.card : ℝ) ^ B₀) / (r'.totient : ℝ))
          (fun x hx y hy hxy => hinj hx hy hxy)]
    _ ≤ ((2 : ℝ) ^ (kB + 1) / (p : ℝ)) *
          ∑ r' ∈ Finset.Icc 1 N_top, ((r'.divisors.card : ℝ) ^ B₀) / (r'.totient : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub_img
          (fun _ _ _ => div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _))) (by positivity)
    _ ≤ ((2 : ℝ) ^ (kB + 1) / (p : ℝ)) * (2 * (1 + Real.log (N_top : ℝ)) ^ (2 ^ kB + 1)) := by
        rw [hkB]; exact mul_le_mul_of_nonneg_left (sum_divisors_rpow_div_totient_le (B := B₀) (by linarith) hNtop1) (by positivity)
    _ ≤ ((2 : ℝ) ^ (kB + 1) / (p : ℝ)) * (2 * (4 * Real.log x) ^ (2 ^ kB + 1)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by have := Real.log_nonneg (by exact_mod_cast hNtop1 : (1 : ℝ) ≤ (N_top : ℝ)); linarith)
            hlogN _) (by norm_num)) (by positivity)
    _ = (2 ^ (kB + 2) / (p : ℝ)) * (4 * Real.log x) ^ (2 ^ kB + 1) := by rw [pow_succ]; ring


private lemma dispersion2_drop_coprime_step
    {a : ℤ} {B₀ : ℝ} (hB₀ : 1 ≤ B₀) {kB : ℕ} (hkB : kB = ⌈B₀⌉₊)
    {x Q R M N : ℝ} (hx : 16 ≤ x) (hQ : (1 : ℝ) / 2 ≤ Q) (hR : (1 : ℝ) / 2 ≤ R)
    (hN : 1 ≤ N) (hM : 1 ≤ M) (hQx : Q ≤ x) (hRx : R ≤ x) (hMx : M ≤ x)
    (hMN_a : 2 * (a.natAbs : ℝ) < M * N)
    {lam : ℕ → ℕ → ℂ} {α : ℕ → ℂ}
    (hlam : LamDivisorBounded B₀ lam) (hlam_r : LamRoughSupported (z0Param x) lam) :
    ‖dispersionS2 a Q R M N lam α - dispersionS2Drop a Q R M N lam α‖ ≤
      ((16 * Real.log x / Q) * (∑ n₂ ∈ dyadicIoc N, ‖α n₂‖) *
        ((2 ^ (kB + 2) * (4 * Real.log x) ^ (2 ^ kB + 1)) * (8 * Real.log x / z0Param x))) *
      ∑ m ∈ Finset.Icc 1 (⌊3 * M⌋₊ + 1), ∑ n₁ ∈ dyadicIoc N,
        if ((m * n₁ : ℕ) : ℤ) ≠ a then
          ‖α n₁‖ * (((((m * n₁ : ℕ) : ℤ) - a).natAbs.divisors.card : ℝ) ^ (3 * kB + 2))
        else 0 := by
  have hQ_pos : 0 < Q := by linarith
  have hM_pos : 0 < M := by linarith
  have hN_pos : 0 < N := by linarith
  have hlogx_gt1 : 1 < Real.log x := by
    have h1 : Real.exp 1 < 16 := by have := Real.exp_one_lt_d9; linarith
    simpa using Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le h1 hx)
  have hz0_ge1 : 1 ≤ z0Param x := by
    unfold z0Param
    have hll : 0 < Real.log (Real.log x) := Real.log_pos hlogx_gt1
    exact Real.one_le_rpow (by linarith) (by positivity)
  have hz0_pos : 0 < z0Param x := by linarith
  let X_q : ℕ := ⌊3 * Q⌋₊ + 1
  let X_m : ℕ := ⌊3 * M⌋₊ + 1
  let Qset := (Finset.Icc 1 X_q).filter (fun q => Nat.Coprime q a.natAbs)
  let Rset := (dyadicIoc R).filter (fun r => Nat.Coprime r a.natAbs)
  have hXm_le : (X_m : ℝ) ≤ 4 * M := by
    dsimp only [X_m]; push_cast
    have := Nat.floor_le (by positivity : 0 ≤ 3 * M)
    linarith
  have hlogM := one_add_log_le_four_log hx (by omega : 1 ≤ X_m) (by linarith)
  have hflR1 : 1 ≤ ⌊2 * R⌋₊ := Nat.le_floor (by norm_num; linarith)
  have hlogR := one_add_log_le_four_log hx hflR1 (by linarith [Nat.floor_le (by positivity : 0 ≤ 2 * R)])
  have hr2_p_bd : ∀ p : ℕ, p.Prime →
      (∑ r₂ ∈ Rset.filter (fun r₂ => p ∣ r₂), ((r₂.divisors.card : ℝ) ^ B₀) / (r₂.totient : ℝ)) ≤
        (2 ^ (kB + 2) / (p : ℝ)) * (4 * Real.log x) ^ (2 ^ kB + 1) := fun p hp =>
    sum_divisors_rpow_div_totient_dvd_prime_le hB₀ hkB hflR1 hlogR
      ((Finset.filter_subset _ _).trans (dyadicIoc_subset_Icc_nonneg R)) hp
  let F_r2 : ℝ := (2 ^ (kB + 2) * (4 * Real.log x) ^ (2 ^ kB + 1)) * (8 * Real.log x / z0Param x)
  have hF_r2_nn : 0 ≤ F_r2 := by positivity
  have hstep_main : ‖dispersionS2 a Q R M N lam α - dispersionS2Drop a Q R M N lam α‖ ≤
      ((16 * Real.log x / Q) * (∑ n₂ ∈ dyadicIoc N, ‖α n₂‖) * F_r2) *
        ∑ m ∈ Finset.Icc 1 X_m, ∑ n₁ ∈ dyadicIoc N,
          if ((m * n₁ : ℕ) : ℤ) ≠ a then
            ‖α n₁‖ * (((((m * n₁ : ℕ) : ℤ) - a).natAbs.divisors.card : ℝ) ^ (3 * kB + 2))
          else 0 := by
    have hpush := dispersion2_drop_coprime_push hB₀ hx hQ hR hM hQx hlam (a := a) (N := N) (α := α)
    refine hpush.trans ?_
    have hcomm_out : (16 * Real.log x / Q) * (∑ n₂ ∈ dyadicIoc N, ‖α n₂‖) * F_r2 *
        (∑ m ∈ Finset.Icc 1 X_m, ∑ n₁ ∈ dyadicIoc N,
          if ((m * n₁ : ℕ) : ℤ) ≠ a then
            ‖α n₁‖ * (((((m * n₁ : ℕ) : ℤ) - a).natAbs.divisors.card : ℝ) ^ (3 * kB + 2))
          else 0) =
        (∑ n₂ ∈ dyadicIoc N, ‖α n₂‖) *
        (∑ m ∈ Finset.Icc 1 X_m, ∑ n₁ ∈ dyadicIoc N,
          if ((m * n₁ : ℕ) : ℤ) ≠ a then
            (16 * Real.log x / Q) * ‖α n₁‖ * F_r2 *
              (((((m * n₁ : ℕ) : ℤ) - a).natAbs.divisors.card : ℝ) ^ (3 * kB + 2))
          else 0) := by
      have h1 : (16 * Real.log x / Q) * F_r2 *
          (∑ m ∈ Finset.Icc 1 X_m, ∑ n₁ ∈ dyadicIoc N,
            if ((m * n₁ : ℕ) : ℤ) ≠ a then
              ‖α n₁‖ * (((((m * n₁ : ℕ) : ℤ) - a).natAbs.divisors.card : ℝ) ^ (3 * kB + 2))
            else 0) =
          ∑ m ∈ Finset.Icc 1 X_m, ∑ n₁ ∈ dyadicIoc N,
            if ((m * n₁ : ℕ) : ℤ) ≠ a then
              (16 * Real.log x / Q) * ‖α n₁‖ * F_r2 *
                (((((m * n₁ : ℕ) : ℤ) - a).natAbs.divisors.card : ℝ) ^ (3 * kB + 2))
            else 0 := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro m _
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro n₁ _
        split_ifs <;> ring
      rw [← h1]; ring
    rw [hcomm_out]
    apply mul_le_mul_of_nonneg_left _ (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    apply Finset.sum_le_sum; intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hm_le : (m : ℝ) ≤ (X_m : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hm).2
    apply Finset.sum_le_sum; intro n₁ hn₁
    have hn1_gt : N < (n₁ : ℝ) := by
      have hgt : ⌊N⌋₊ < n₁ := (Finset.mem_Ioc.mp hn₁).1
      have h1 : (⌊N⌋₊ : ℝ) + 1 ≤ (n₁ : ℝ) := by exact_mod_cast hgt
      have h2 := Nat.lt_floor_add_one N
      linarith
    by_cases hmlo : M / 2 < (m : ℝ)
    · have hmn_ne : ((m * n₁ : ℕ) : ℤ) ≠ a := by
        intro heq
        have h1 : ((m * n₁ : ℕ) : ℝ) = (a : ℝ) := by exact_mod_cast heq
        have h2 : (a : ℝ) ≤ (a.natAbs : ℝ) := by
          have := le_abs_self (a : ℝ)
          simpa [Int.cast_abs] using this
        have h3 : M * N / 2 < (m : ℝ) * (n₁ : ℝ) := by nlinarith
        push_cast at h1; linarith
      rw [ite_eq_left hmn_ne]
      let b : ℕ := (((m * n₁ : ℕ) : ℤ) - a).natAbs
      have hb_pos : 1 ≤ b := by
        have h0 : b ≠ 0 := by
          dsimp only [b]; intro hz; exact hmn_ne (sub_eq_zero.mp (Int.natAbs_eq_zero.mp hz))
        omega

      have hr2_m_bd : (∑ r₂ ∈ Rset.filter (fun r₂ => ¬ Nat.Coprime m r₂ ∧ IsRoughGt (z0Param x) r₂),
            ((r₂.divisors.card : ℝ) ^ B₀) / (r₂.totient : ℝ)) ≤ F_r2 := by
        let P_m := m.primeFactors.filter (fun p : ℕ => z0Param x < (p : ℝ))
        have hcov : ∀ r₂ ∈ Rset.filter (fun r₂ => ¬ Nat.Coprime m r₂ ∧ IsRoughGt (z0Param x) r₂),
            ∃ p ∈ P_m, p ∣ r₂ := by
          intro r₂ hr₂
          obtain ⟨_, hncop, hrough⟩ := Finset.mem_filter.mp hr₂
          let g := Nat.gcd m r₂
          have hg_ne1 : g ≠ 1 := fun h1 => hncop h1
          let p := g.minFac
          have hp : p.Prime := Nat.minFac_prime hg_ne1
          have hpg : p ∣ g := Nat.minFac_dvd g
          have hpm : p ∣ m := hpg.trans (Nat.gcd_dvd_left m r₂)
          have hpr₂ : p ∣ r₂ := hpg.trans (Nat.gcd_dvd_right m r₂)
          refine ⟨p, Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hpm, by omega⟩, hrough p hp hpr₂⟩, hpr₂⟩
        have hle_sum : (∑ r₂ ∈ Rset.filter (fun r₂ => ¬ Nat.Coprime m r₂ ∧ IsRoughGt (z0Param x) r₂),
              ((r₂.divisors.card : ℝ) ^ B₀) / (r₂.totient : ℝ)) ≤
            ∑ p ∈ P_m, ∑ r₂ ∈ Rset.filter (fun r₂ => p ∣ r₂), ((r₂.divisors.card : ℝ) ^ B₀) / (r₂.totient : ℝ) := by
          have hpt : ∀ r₂ ∈ Rset.filter (fun r₂ => ¬ Nat.Coprime m r₂ ∧ IsRoughGt (z0Param x) r₂),
              ((r₂.divisors.card : ℝ) ^ B₀) / (r₂.totient : ℝ) ≤
                ∑ p ∈ P_m, if p ∣ r₂ then ((r₂.divisors.card : ℝ) ^ B₀) / (r₂.totient : ℝ) else 0 := by
            intro r₂ hr₂
            obtain ⟨p, hpP, hpr₂⟩ := hcov r₂ hr₂
            calc ((r₂.divisors.card : ℝ) ^ B₀) / (r₂.totient : ℝ)
                = if p ∣ r₂ then ((r₂.divisors.card : ℝ) ^ B₀) / (r₂.totient : ℝ) else 0 := by simp only [hpr₂, ↓reduceIte]
              _ ≤ ∑ p' ∈ P_m, if p' ∣ r₂ then ((r₂.divisors.card : ℝ) ^ B₀) / (r₂.totient : ℝ) else 0 :=
                  Finset.single_le_sum (f := fun p' => if p' ∣ r₂ then ((r₂.divisors.card : ℝ) ^ B₀) / (r₂.totient : ℝ) else 0)
                    (fun p' _ => by
                      by_cases hp' : p' ∣ r₂
                      · simp only [hp', ↓reduceIte]; exact div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _)
                      · simp only [hp', ↓reduceIte, le_rfl]) hpP
          calc (∑ r₂ ∈ Rset.filter (fun r₂ => ¬ Nat.Coprime m r₂ ∧ IsRoughGt (z0Param x) r₂),
                ((r₂.divisors.card : ℝ) ^ B₀) / (r₂.totient : ℝ))
              ≤ ∑ r₂ ∈ Rset.filter (fun r₂ => ¬ Nat.Coprime m r₂ ∧ IsRoughGt (z0Param x) r₂),
                  ∑ p ∈ P_m, if p ∣ r₂ then ((r₂.divisors.card : ℝ) ^ B₀) / (r₂.totient : ℝ) else 0 :=
                Finset.sum_le_sum hpt
            _ = ∑ p ∈ P_m, ∑ r₂ ∈ Rset.filter (fun r₂ => ¬ Nat.Coprime m r₂ ∧ IsRoughGt (z0Param x) r₂),
                  if p ∣ r₂ then ((r₂.divisors.card : ℝ) ^ B₀) / (r₂.totient : ℝ) else 0 := Finset.sum_comm
            _ ≤ ∑ p ∈ P_m, ∑ r₂ ∈ Rset, if p ∣ r₂ then ((r₂.divisors.card : ℝ) ^ B₀) / (r₂.totient : ℝ) else 0 :=
                Finset.sum_le_sum fun p _ =>
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun r₂ _ _ => by
                    by_cases hp : p ∣ r₂
                    · rw [ite_eq_left hp]; exact div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _)
                    · rw [ite_eq_right hp])
            _ = ∑ p ∈ P_m, ∑ r₂ ∈ Rset.filter (fun r₂ => p ∣ r₂), ((r₂.divisors.card : ℝ) ^ B₀) / (r₂.totient : ℝ) := by
                apply Finset.sum_congr rfl; intro p _; conv_rhs => rw [Finset.sum_filter]
        have hpf_m : (P_m.card : ℝ) ≤ 8 * Real.log x := by
          have hc1 : P_m.card ≤ m.primeFactors.card := Finset.card_le_card (Finset.filter_subset _ _)
          have hpf := primeFactors_card_le_log hm1
          have hlog_m : Real.log (m : ℝ) ≤ Real.log (X_m : ℝ) := Real.log_le_log (by exact_mod_cast hm1) hm_le
          calc (P_m.card : ℝ) ≤ (m.primeFactors.card : ℝ) := by exact_mod_cast hc1
            _ ≤ 2 * Real.log (m : ℝ) + 1 := hpf
            _ ≤ 2 * (1 + Real.log (X_m : ℝ)) := by linarith
            _ ≤ 8 * Real.log x := by linarith
        calc (∑ r₂ ∈ Rset.filter (fun r₂ => ¬ Nat.Coprime m r₂ ∧ IsRoughGt (z0Param x) r₂),
              ((r₂.divisors.card : ℝ) ^ B₀) / (r₂.totient : ℝ))
            ≤ ∑ p ∈ P_m, (2 ^ (kB + 2) / (p : ℝ)) * (4 * Real.log x) ^ (2 ^ kB + 1) :=
              hle_sum.trans (Finset.sum_le_sum fun p hp =>
                hr2_p_bd p (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1))
          _ ≤ ∑ _p ∈ P_m, (2 ^ (kB + 2) * (4 * Real.log x) ^ (2 ^ kB + 1)) * (1 / z0Param x) := by
              apply Finset.sum_le_sum; intro p hp
              have hpz : z0Param x < (p : ℝ) := (Finset.mem_filter.mp hp).2
              have hinv : (1 : ℝ) / (p : ℝ) ≤ 1 / z0Param x := one_div_le_one_div_of_le hz0_pos hpz.le
              have hrew : (2 : ℝ) ^ (kB + 2) / (p : ℝ) * (4 * Real.log x) ^ (2 ^ kB + 1) =
                  ((2 : ℝ) ^ (kB + 2) * (4 * Real.log x) ^ (2 ^ kB + 1)) * (1 / (p : ℝ)) := by ring
              rw [hrew]; exact mul_le_mul_of_nonneg_left hinv (by positivity)
          _ = (2 ^ (kB + 2) * (4 * Real.log x) ^ (2 ^ kB + 1)) * ((P_m.card : ℝ) / z0Param x) := by
              simp only [Finset.sum_const, nsmul_eq_mul]; ring
          _ ≤ F_r2 := by
              dsimp only [F_r2]
              exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hpf_m hz0_pos.le) (by positivity)

      have hqr1_bd : (∑ q ∈ Qset, ∑ r₁ ∈ Rset,
            if ((q * r₁ : ℕ) : ℤ) ∣ ((m * n₁ : ℕ) : ℤ) - a then
              ((q.divisors.card : ℝ) ^ (2 * B₀)) * ((r₁.divisors.card : ℝ) ^ B₀)
            else 0) ≤ (b.divisors.card : ℝ) ^ (3 * kB + 2) := by
        have hsub_q : Qset.filter (fun q => q ∣ b) ⊆ b.divisors := fun q hq =>
          Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hq).2, by omega⟩
        have hsub_r : Rset.filter (fun r₁ => r₁ ∣ b) ⊆ b.divisors := fun r₁ hr₁ =>
          Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hr₁).2, by omega⟩
        calc (∑ q ∈ Qset, ∑ r₁ ∈ Rset,
              if ((q * r₁ : ℕ) : ℤ) ∣ ((m * n₁ : ℕ) : ℤ) - a then
                ((q.divisors.card : ℝ) ^ (2 * B₀)) * ((r₁.divisors.card : ℝ) ^ B₀)
              else 0)
            ≤ ∑ q ∈ Qset.filter (fun q => q ∣ b), ∑ r₁ ∈ Rset.filter (fun r₁ => r₁ ∣ b),
                ((b.divisors.card : ℝ) ^ (3 * kB)) := by
              conv_rhs => rw [Finset.sum_filter]
              apply Finset.sum_le_sum; intro q _
              by_cases hqb : q ∣ b
              · rw [ite_eq_left hqb]
                conv_rhs => rw [Finset.sum_filter]
                apply Finset.sum_le_sum; intro r₁ _
                split_ifs with hdvd hr1b
                · have hq_div : q.divisors.card ≤ b.divisors.card :=
                    Finset.card_le_card (Nat.divisors_subset_of_dvd (by omega) hqb)
                  have hr_div : r₁.divisors.card ≤ b.divisors.card :=
                    Finset.card_le_card (Nat.divisors_subset_of_dvd (by omega) hr1b)
                  have hb1R : (1 : ℝ) ≤ (b.divisors.card : ℝ) := by exact_mod_cast divisors_card_pos_of_pos hb_pos
                  have h1 : (q.divisors.card : ℝ) ^ (2 * B₀) ≤ (b.divisors.card : ℝ) ^ (2 * kB) := by
                    calc (q.divisors.card : ℝ) ^ (2 * B₀)
                        ≤ (b.divisors.card : ℝ) ^ (2 * B₀) := Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hq_div) (by linarith)
                      _ ≤ (b.divisors.card : ℝ) ^ ((2 * kB : ℕ) : ℝ) :=
                          Real.rpow_le_rpow_of_exponent_le hb1R (by push_cast; rw [hkB]; have := Nat.le_ceil B₀; linarith)
                      _ = (b.divisors.card : ℝ) ^ (2 * kB) := Real.rpow_natCast _ _
                  have h2 : (r₁.divisors.card : ℝ) ^ B₀ ≤ (b.divisors.card : ℝ) ^ kB := by
                    calc (r₁.divisors.card : ℝ) ^ B₀
                        ≤ (b.divisors.card : ℝ) ^ B₀ := Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hr_div) (by linarith)
                      _ ≤ (b.divisors.card : ℝ) ^ (kB : ℝ) :=
                          Real.rpow_le_rpow_of_exponent_le hb1R (by rw [hkB]; exact Nat.le_ceil B₀)
                      _ = (b.divisors.card : ℝ) ^ kB := Real.rpow_natCast _ _
                  exact (mul_le_mul h1 h2 (Real.rpow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg (Nat.cast_nonneg _) _)).trans_eq
                    (by rw [← pow_add]; congr 1; omega)
                · exfalso
                  apply hr1b
                  have h1 : (r₁ : ℤ) ∣ ((m * n₁ : ℕ) : ℤ) - a :=
                    (Int.natCast_dvd_natCast.mpr (dvd_mul_left r₁ q)).trans hdvd
                  exact Int.natCast_dvd.mp h1
                · exact pow_nonneg (Nat.cast_nonneg _) _
                · exact le_rfl
              · rw [ite_eq_right hqb]
                have hzero : (∑ r₁ ∈ Rset,
                    if ((q * r₁ : ℕ) : ℤ) ∣ ((m * n₁ : ℕ) : ℤ) - a then
                      ((q.divisors.card : ℝ) ^ (2 * B₀)) * ((r₁.divisors.card : ℝ) ^ B₀)
                    else 0) = 0 := by
                  apply Finset.sum_eq_zero; intro r₁ _
                  split_ifs with hdvd
                  · exfalso; apply hqb
                    exact Int.natCast_dvd.mp ((Int.natCast_dvd_natCast.mpr (dvd_mul_right q r₁)).trans hdvd)
                  · rfl
                rw [hzero]
          _ ≤ ∑ _q ∈ b.divisors, ∑ _r₁ ∈ b.divisors, ((b.divisors.card : ℝ) ^ (3 * kB)) :=
              (Finset.sum_le_sum fun _ _ => Finset.sum_le_sum_of_subset_of_nonneg hsub_r (fun _ _ _ => by positivity)).trans
                (Finset.sum_le_sum_of_subset_of_nonneg hsub_q (fun _ _ _ => by positivity))
          _ = (b.divisors.card : ℝ) ^ (3 * kB + 2) := by
              simp only [Finset.sum_const, nsmul_eq_mul]
              rw [pow_add, pow_two]; ring

      calc (∑ q ∈ Qset, ∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset, d2DropTerm a B₀ x Q M lam α q r₁ r₂ n₁ m)
          ≤ ∑ q ∈ Qset, ∑ r₁ ∈ Rset,
              ((16 * Real.log x / Q) * ‖α n₁‖ * F_r2) *
                (if ((q * r₁ : ℕ) : ℤ) ∣ ((m * n₁ : ℕ) : ℤ) - a then
                  ((q.divisors.card : ℝ) ^ (2 * B₀)) * ((r₁.divisors.card : ℝ) ^ B₀) else 0) := by
            apply Finset.sum_le_sum; intro q _
            apply Finset.sum_le_sum; intro r₁ _
            by_cases hdvd : ((q * r₁ : ℕ) : ℤ) ∣ ((m * n₁ : ℕ) : ℤ) - a
            · rw [ite_eq_left hdvd]
              have hpre_nn : 0 ≤ (16 * Real.log x / Q) * ‖α n₁‖ * ((q.divisors.card : ℝ) ^ (2 * B₀)) *
                  ((r₁.divisors.card : ℝ) ^ B₀) :=
                mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg (by norm_num) (by linarith only [hlogx_gt1])) hQ_pos.le)
                  (norm_nonneg _)) (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
              calc (∑ r₂ ∈ Rset, d2DropTerm a B₀ x Q M lam α q r₁ r₂ n₁ m)
                  ≤ ∑ r₂ ∈ Rset.filter (fun r₂ => ¬ Nat.Coprime m r₂ ∧ IsRoughGt (z0Param x) r₂),
                      ((16 * Real.log x / Q) * ‖α n₁‖ * ((q.divisors.card : ℝ) ^ (2 * B₀)) *
                        ((r₁.divisors.card : ℝ) ^ B₀)) * (((r₂.divisors.card : ℝ) ^ B₀) / (r₂.totient : ℝ)) := by
                    conv_rhs => rw [Finset.sum_filter]
                    apply Finset.sum_le_sum; intro r₂ _
                    unfold d2DropTerm
                    split_ifs with h1 h2
                    · exact le_rfl
                    · exfalso; exact h2 ⟨h1.2.2.2.1, hlam_r q r₂ h1.2.2.2.2⟩
                    · exact mul_nonneg hpre_nn (div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _))
                    · exact le_rfl
                _ = ((16 * Real.log x / Q) * ‖α n₁‖ * ((q.divisors.card : ℝ) ^ (2 * B₀)) *
                      ((r₁.divisors.card : ℝ) ^ B₀)) *
                    (∑ r₂ ∈ Rset.filter (fun r₂ => ¬ Nat.Coprime m r₂ ∧ IsRoughGt (z0Param x) r₂),
                      ((r₂.divisors.card : ℝ) ^ B₀) / (r₂.totient : ℝ)) := (Finset.mul_sum ..).symm
                _ ≤ ((16 * Real.log x / Q) * ‖α n₁‖ * ((q.divisors.card : ℝ) ^ (2 * B₀)) *
                      ((r₁.divisors.card : ℝ) ^ B₀)) * F_r2 :=
                    mul_le_mul_of_nonneg_left hr2_m_bd hpre_nn
                _ = ((16 * Real.log x / Q) * ‖α n₁‖ * F_r2) *
                      (((q.divisors.card : ℝ) ^ (2 * B₀)) * ((r₁.divisors.card : ℝ) ^ B₀)) := by ring
            · rw [ite_eq_right hdvd, mul_zero]
              have hz : (∑ r₂ ∈ Rset, d2DropTerm a B₀ x Q M lam α q r₁ r₂ n₁ m) = 0 := by
                apply Finset.sum_eq_zero; intro r₂ _
                unfold d2DropTerm
                split_ifs with h1
                · exact absurd h1.2.2.1 hdvd
                · rfl
              rw [hz]
        _ = ((16 * Real.log x / Q) * ‖α n₁‖ * F_r2) *
              (∑ q ∈ Qset, ∑ r₁ ∈ Rset,
                if ((q * r₁ : ℕ) : ℤ) ∣ ((m * n₁ : ℕ) : ℤ) - a then
                  ((q.divisors.card : ℝ) ^ (2 * B₀)) * ((r₁.divisors.card : ℝ) ^ B₀) else 0) := by
            simp_rw [← Finset.mul_sum]
        _ ≤ ((16 * Real.log x / Q) * ‖α n₁‖ * F_r2) * (b.divisors.card : ℝ) ^ (3 * kB + 2) :=
            mul_le_mul_of_nonneg_left hqr1_bd (by positivity)
    ·
      have hz : (∑ q ∈ Qset, ∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset, d2DropTerm a B₀ x Q M lam α q r₁ r₂ n₁ m) = 0 := by
        apply Finset.sum_eq_zero; intro q _
        apply Finset.sum_eq_zero; intro r₁ _
        apply Finset.sum_eq_zero; intro r₂ _
        unfold d2DropTerm
        split_ifs with h1
        · exact absurd h1.1 hmlo
        · rfl
      rw [hz]; split_ifs <;> positivity
  exact hstep_main


private lemma dispersion2_drop_coprime
    {a : ℤ} {B₀ : ℝ} (hB₀ : 1 ≤ B₀) {kB E_d2 : ℕ}
    (hkB : kB = ⌈B₀⌉₊)
    (hEd2 : E_d2 = 2 ^ (2 * (6 * kB + 4)) + 2 ^ (2 * kB) + 2 ^ kB + 2 ^ kB + 16)
    {x Q R M N : ℝ} (hx : 16 ≤ x) (hQ : (1 : ℝ) / 2 ≤ Q) (hR : (1 : ℝ) / 2 ≤ R)
    (hN : 1 ≤ N) (hM : 1 ≤ M) (hQx : Q ≤ x) (hRx : R ≤ x) (hNx : N ≤ x) (hMx : M ≤ x)
    (hMN_a : 2 * (a.natAbs : ℝ) < M * N)
    {lam : ℕ → ℕ → ℂ} {α : ℕ → ℂ}
    (hlam : LamDivisorBounded B₀ lam) (hlam_r : LamRoughSupported (z0Param x) lam)
    (hα : DivisorBounded B₀ α) :
    ‖dispersionS2 a Q R M N lam α - dispersionS2Drop a Q R M N lam α‖ ≤
      (16384 * (2 : ℝ) ^ kB * (16 : ℝ) ^ E_d2) *
        M * N ^ 2 * (Real.log x) ^ E_d2 / (Q * z0Param x) := by
  have hQ_pos : 0 < Q := by linarith
  have hM_pos : 0 < M := by linarith
  have hN_pos : 0 < N := by linarith
  have hlogx_gt1 : 1 < Real.log x := by
    have h1 : Real.exp 1 < 16 := by have := Real.exp_one_lt_d9; linarith
    simpa using Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le h1 hx)
  have hz0_ge1 : 1 ≤ z0Param x := by
    unfold z0Param
    have hll : 0 < Real.log (Real.log x) := Real.log_pos hlogx_gt1
    exact Real.one_le_rpow (by linarith) (by positivity)
  have hz0_pos : 0 < z0Param x := by linarith
  let X_m : ℕ := ⌊3 * M⌋₊ + 1
  have hXm_le : (X_m : ℝ) ≤ 4 * M := by
    dsimp only [X_m]; push_cast
    have := Nat.floor_le (by positivity : 0 ≤ 3 * M)
    linarith
  have hflN1 : 1 ≤ ⌊2 * N⌋₊ := Nat.le_floor (by norm_num; linarith)
  have hlogN := one_add_log_le_four_log hx hflN1 (by linarith [Nat.floor_le (by positivity : 0 ≤ 2 * N)])
  have hsum_α : (∑ n ∈ dyadicIoc N, ‖α n‖) ≤ 2 * N * (4 * Real.log x) ^ (2 ^ kB) := by
    have hsub := dyadicIoc_subset_Icc hN
    calc (∑ n ∈ dyadicIoc N, ‖α n‖)
        ≤ ∑ n ∈ Finset.Icc 1 ⌊2 * N⌋₊, ((n.divisors.card : ℝ) ^ B₀) :=
          (Finset.sum_le_sum fun n hn => hα n (Finset.mem_Icc.mp (hsub hn)).1).trans
            (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity))
      _ ≤ (⌊2 * N⌋₊ : ℝ) * (Real.log (⌊2 * N⌋₊ : ℝ) + 1) ^ (2 ^ kB) := by
          rw [hkB]; exact sum_divisors_rpow_le (B := B₀) (by linarith) hflN1
      _ ≤ (2 * N) * (4 * Real.log x) ^ (2 ^ kB) :=
          mul_le_mul (Nat.floor_le (by positivity))
            (pow_le_pow_left₀ (by have := Real.log_nonneg (by exact_mod_cast hflN1 : (1 : ℝ) ≤ (⌊2 * N⌋₊ : ℝ)); linarith)
              (by linarith) _) (by positivity) (by positivity)
  let F_r2 : ℝ := (2 ^ (kB + 2) * (4 * Real.log x) ^ (2 ^ kB + 1)) * (8 * Real.log x / z0Param x)
  have hF_r2_nn : 0 ≤ F_r2 := by positivity
  have hstep_main := dispersion2_drop_coprime_step hB₀ hkB hx hQ hR hN hM hQx hRx hMx hMN_a hlam hlam_r (α := α)

  let X_b : ℕ := X_m * ⌊2 * N⌋₊
  let X_max : ℕ := X_b + a.natAbs
  have hXb_pos : 1 ≤ X_b := Nat.mul_pos (by omega) hflN1
  have hXmax1 : 1 ≤ X_max := by omega
  have hXmax_le : (X_max : ℝ) ≤ 9 * M * N := by
    have hXb_le : (X_b : ℝ) ≤ 8 * M * N := by
      dsimp only [X_b]; push_cast
      have h1 := Nat.floor_le (by positivity : 0 ≤ 2 * N)
      nlinarith only [hXm_le, h1, hM_pos, hN_pos]
    dsimp only [X_max]; push_cast; linarith only [hXb_le, hMN_a]
  have hlogXmax : Real.log (X_max : ℝ) + 1 ≤ 8 * Real.log x := by
    have hMN_x2 : M * N ≤ x ^ 2 := by nlinarith only [hMx, hNx, hM_pos, hN_pos]
    have hXmax_x2 : (X_max : ℝ) ≤ 9 * x ^ 2 := by linarith only [hXmax_le, hMN_x2]
    have h9 : Real.log 9 ≤ 3 := by
      have hlt : (9 : ℝ) < Real.exp 3 := by
        have := Real.exp_one_gt_d9
        have h3 : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by
          rw [← Real.exp_add, ← Real.exp_add]; norm_num
        nlinarith
      simpa using (Real.log_lt_log (by norm_num) hlt).le
    calc Real.log (X_max : ℝ) + 1
        ≤ Real.log (9 * x ^ 2) + 1 := by linarith [Real.log_le_log (by exact_mod_cast hXmax1) hXmax_x2]
      _ = Real.log 9 + 2 * Real.log x + 1 := by rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; ring
      _ ≤ 8 * Real.log x := by linarith only [h9, hlogx_gt1]
  have hcs_rect : (∑ m ∈ Finset.Icc 1 X_m, ∑ n₁ ∈ dyadicIoc N,
      if ((m * n₁ : ℕ) : ℤ) ≠ a then
        ‖α n₁‖ * (((((m * n₁ : ℕ) : ℤ) - a).natAbs.divisors.card : ℝ) ^ (3 * kB + 2))
      else 0) ≤
      16 * M * N * (8 * Real.log x) ^ (2 ^ (2 * (6 * kB + 4)) + 2 ^ (2 * kB) + 2) := by
    rw [← Finset.sum_product']
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 X_m ×ˢ dyadicIoc N)
      (fun mn => ‖α mn.2‖)
      (fun mn => if ((mn.1 * mn.2 : ℕ) : ℤ) ≠ a then
        (((((mn.1 * mn.2 : ℕ) : ℤ) - a).natAbs.divisors.card : ℝ) ^ (3 * kB + 2)) else 0)
    have hlhs_eq : (∑ mn ∈ Finset.Icc 1 X_m ×ˢ dyadicIoc N,
        if ((mn.1 * mn.2 : ℕ) : ℤ) ≠ a then
          ‖α mn.2‖ * (((((mn.1 * mn.2 : ℕ) : ℤ) - a).natAbs.divisors.card : ℝ) ^ (3 * kB + 2))
        else 0) =
        ∑ mn ∈ Finset.Icc 1 X_m ×ˢ dyadicIoc N,
          ‖α mn.2‖ * (if ((mn.1 * mn.2 : ℕ) : ℤ) ≠ a then
            (((((mn.1 * mn.2 : ℕ) : ℤ) - a).natAbs.divisors.card : ℝ) ^ (3 * kB + 2)) else 0) := by
      apply Finset.sum_congr rfl; intro mn _; split_ifs <;> ring
    rw [hlhs_eq]
    have h1 : (∑ mn ∈ Finset.Icc 1 X_m ×ˢ dyadicIoc N, ‖α mn.2‖ ^ 2) ≤
        8 * M * N * (4 * Real.log x) ^ (2 ^ (2 * kB)) := by
      rw [Finset.sum_product]
      simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      have hα2 : (∑ n₁ ∈ dyadicIoc N, ‖α n₁‖ ^ 2) ≤ 2 * N * (4 * Real.log x) ^ (2 ^ (2 * kB)) := by
        have hsub := dyadicIoc_subset_Icc hN
        have hceil2 : ⌈2 * B₀⌉₊ ≤ 2 * kB := by
          have : 2 * B₀ ≤ ((2 * kB : ℕ) : ℝ) := by push_cast; rw [hkB]; have := Nat.le_ceil B₀; linarith
          exact Nat.ceil_le.mpr this
        calc (∑ n₁ ∈ dyadicIoc N, ‖α n₁‖ ^ 2)
            ≤ ∑ n₁ ∈ dyadicIoc N, ((n₁.divisors.card : ℝ) ^ (2 * B₀)) := by
              apply Finset.sum_le_sum; intro n₁ hn₁
              have h1 := pow_le_pow_left₀ (norm_nonneg _) (hα n₁ (Finset.mem_Icc.mp (hsub hn₁)).1) 2
              refine h1.trans_eq ?_
              rw [← Real.rpow_natCast ((n₁.divisors.card : ℝ) ^ B₀) 2, ← Real.rpow_mul (Nat.cast_nonneg _), mul_comm B₀]
              push_cast; rfl
          _ ≤ ∑ n₁ ∈ Finset.Icc 1 ⌊2 * N⌋₊, ((n₁.divisors.card : ℝ) ^ (2 * B₀)) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
          _ ≤ (⌊2 * N⌋₊ : ℝ) * (Real.log (⌊2 * N⌋₊ : ℝ) + 1) ^ (2 ^ ⌈2 * B₀⌉₊) :=
              sum_divisors_rpow_le (B := 2 * B₀) (by linarith) hflN1
          _ ≤ (2 * N) * (4 * Real.log x) ^ (2 ^ (2 * kB)) :=
              mul_le_mul (Nat.floor_le (by positivity))
                ((pow_le_pow_left₀ (by have := Real.log_nonneg (by exact_mod_cast hflN1 : (1 : ℝ) ≤ (⌊2 * N⌋₊ : ℝ)); linarith)
                  (by linarith) _).trans (pow_le_pow_right₀ (by linarith) (Nat.pow_le_pow_right (by decide) hceil2)))
                (by positivity) (by positivity)
      exact (mul_le_mul hXm_le hα2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans_eq (by ring)
    have h2 : (∑ mn ∈ Finset.Icc 1 X_m ×ˢ dyadicIoc N,
        (if ((mn.1 * mn.2 : ℕ) : ℤ) ≠ a then
          (((((mn.1 * mn.2 : ℕ) : ℤ) - a).natAbs.divisors.card : ℝ) ^ (3 * kB + 2)) else 0) ^ 2) ≤
        18 * M * N * (8 * Real.log x) ^ (2 ^ (2 * (6 * kB + 4)) + 2) := by
      rw [Finset.sum_product]
      have hsq_in : (∑ m ∈ Finset.Icc 1 X_m, ∑ n₁ ∈ dyadicIoc N,
          (if ((m * n₁ : ℕ) : ℤ) ≠ a then
            (((((m * n₁ : ℕ) : ℤ) - a).natAbs.divisors.card : ℝ) ^ (3 * kB + 2)) else 0) ^ 2) =
          ∑ m ∈ Finset.Icc 1 X_m, ∑ n₁ ∈ dyadicIoc N,
            if ((m * n₁ : ℕ) : ℤ) ≠ a then
              (((((m * n₁ : ℕ) : ℤ) - a).natAbs.divisors.card : ℝ) ^ (6 * kB + 4)) else 0 := by
        apply Finset.sum_congr rfl; intro m _
        apply Finset.sum_congr rfl; intro n₁ _
        split_ifs
        · rw [← pow_mul]; congr 1; omega
        · simp
      rw [hsq_in]
      have hmn_le : ∀ m ∈ Finset.Icc 1 X_m, ∀ n₁ ∈ dyadicIoc N, 1 ≤ m * n₁ ∧ m * n₁ ≤ X_b := by
        intro m hm n₁ hn₁
        have hmI := Finset.mem_Icc.mp hm
        have hnI := Finset.mem_Icc.mp (dyadicIoc_subset_Icc hN hn₁)
        exact ⟨Nat.mul_pos hmI.1 hnI.1, Nat.mul_le_mul hmI.2 hnI.2⟩
      have hrect := sum_shift_divisors_rect_le (a := a) hXmax1 le_rfl hmn_le (6 * kB + 4)
      refine hrect.trans ?_
      have hlog_nn : 0 ≤ Real.log (X_max : ℝ) + 1 := by
        have := Real.log_nonneg (by exact_mod_cast hXmax1 : (1 : ℝ) ≤ (X_max : ℝ)); linarith
      exact (mul_le_mul (by linarith : 2 * (X_max : ℝ) ≤ 18 * M * N)
        (pow_le_pow_left₀ hlog_nn hlogXmax _) (by positivity) (by positivity))
    have hsq_tot : (∑ mn ∈ Finset.Icc 1 X_m ×ˢ dyadicIoc N,
        ‖α mn.2‖ * (if ((mn.1 * mn.2 : ℕ) : ℤ) ≠ a then
          (((((mn.1 * mn.2 : ℕ) : ℤ) - a).natAbs.divisors.card : ℝ) ^ (3 * kB + 2)) else 0)) ^ 2 ≤
        (16 * M * N * (8 * Real.log x) ^ (2 ^ (2 * (6 * kB + 4)) + 2 ^ (2 * kB) + 2)) ^ 2 := by
      have hp := hcs.trans (mul_le_mul h1 h2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
      have h4_le_8 : (4 * Real.log x) ^ (2 ^ (2 * kB)) ≤ (8 * Real.log x) ^ (2 ^ (2 * kB)) :=
        pow_le_pow_left₀ (by positivity) (by linarith) _
      have hexp_le : 2 ^ (2 * kB) + (2 ^ (2 * (6 * kB + 4)) + 2) ≤
          2 * (2 ^ (2 * (6 * kB + 4)) + 2 ^ (2 * kB) + 2) := by
        set a₁ := 2 ^ (2 * kB)
        set a₂ := 2 ^ (2 * (6 * kB + 4))
        omega
      calc _ ≤ (8 * M * N * (8 * Real.log x) ^ (2 ^ (2 * kB))) *
              (18 * M * N * (8 * Real.log x) ^ (2 ^ (2 * (6 * kB + 4)) + 2)) :=
            hp.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4_le_8 (by positivity)) (by positivity))
        _ = 144 * (M * N) ^ 2 * (8 * Real.log x) ^ (2 ^ (2 * kB) + (2 ^ (2 * (6 * kB + 4)) + 2)) := by
            rw [pow_add]; ring
        _ ≤ 256 * (M * N) ^ 2 * (8 * Real.log x) ^ (2 * (2 ^ (2 * (6 * kB + 4)) + 2 ^ (2 * kB) + 2)) := by
            have hpow := pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ 8 * Real.log x) hexp_le
            have hnn : 0 ≤ (M * N) ^ 2 * (8 * Real.log x) ^ (2 * (2 ^ (2 * (6 * kB + 4)) + 2 ^ (2 * kB) + 2)) := by positivity
            have hmul := mul_le_mul_of_nonneg_left hpow (sq_nonneg (M * N))
            linarith only [hmul, hnn]
        _ = (16 * M * N * (8 * Real.log x) ^ (2 ^ (2 * (6 * kB + 4)) + 2 ^ (2 * kB) + 2)) ^ 2 := by
            rw [mul_pow, mul_pow, mul_pow, ← pow_mul, mul_comm _ 2]; ring
    exact le_of_sq_le_sq hsq_tot (by positivity)

  refine hstep_main.trans ?_
  have h16Q_nn : 0 ≤ 16 * Real.log x / Q := div_nonneg (mul_nonneg (by norm_num) (by linarith)) hQ_pos.le
  have hprod : ((16 * Real.log x / Q) * (∑ n₂ ∈ dyadicIoc N, ‖α n₂‖) * F_r2) *
        (∑ m ∈ Finset.Icc 1 X_m, ∑ n₁ ∈ dyadicIoc N,
          if ((m * n₁ : ℕ) : ℤ) ≠ a then
            ‖α n₁‖ * (((((m * n₁ : ℕ) : ℤ) - a).natAbs.divisors.card : ℝ) ^ (3 * kB + 2))
          else 0) ≤
      ((16 * Real.log x / Q) * (2 * N * (4 * Real.log x) ^ (2 ^ kB)) * F_r2) *
        (16 * M * N * (8 * Real.log x) ^ (2 ^ (2 * (6 * kB + 4)) + 2 ^ (2 * kB) + 2)) :=
    mul_le_mul
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_α h16Q_nn) hF_r2_nn)
      hcs_rect
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
      (mul_nonneg (mul_nonneg h16Q_nn (by positivity)) hF_r2_nn)
  refine hprod.trans ?_
  dsimp only [F_r2]
  have hrew : (16 * Real.log x / Q) * (2 * N * (4 * Real.log x) ^ (2 ^ kB)) *
        (2 ^ (kB + 2) * (4 * Real.log x) ^ (2 ^ kB + 1) * (8 * Real.log x / z0Param x)) *
        (16 * M * N * (8 * Real.log x) ^ (2 ^ (2 * (6 * kB + 4)) + 2 ^ (2 * kB) + 2)) =
      (16384 * (2 : ℝ) ^ kB) * (M * N ^ 2 / (Q * z0Param x)) *
        ((4 * Real.log x) ^ (2 ^ kB) * (4 * Real.log x) ^ (2 ^ kB + 1) * (Real.log x) ^ 2 *
          (8 * Real.log x) ^ (2 ^ (2 * (6 * kB + 4)) + 2 ^ (2 * kB) + 2)) := by
    rw [show kB + 2 = kB + 1 + 1 by omega, pow_succ, pow_succ]; ring
  rw [hrew]
  have hpow_le : (4 * Real.log x) ^ (2 ^ kB) * (4 * Real.log x) ^ (2 ^ kB + 1) * (Real.log x) ^ 2 *
      (8 * Real.log x) ^ (2 ^ (2 * (6 * kB + 4)) + 2 ^ (2 * kB) + 2) ≤
      (16 * Real.log x) ^ E_d2 := by
    have h1 : (4 * Real.log x) ^ (2 ^ kB) ≤ (16 * Real.log x) ^ (2 ^ kB) :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    have h2 : (4 * Real.log x) ^ (2 ^ kB + 1) ≤ (16 * Real.log x) ^ (2 ^ kB + 1) :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    have h3 : (Real.log x) ^ 2 ≤ (16 * Real.log x) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    have h4 : (8 * Real.log x) ^ (2 ^ (2 * (6 * kB + 4)) + 2 ^ (2 * kB) + 2) ≤
        (16 * Real.log x) ^ (2 ^ (2 * (6 * kB + 4)) + 2 ^ (2 * kB) + 2) :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    have hp := mul_le_mul (mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) h3 (by positivity) (by positivity))
      h4 (by positivity) (by positivity)
    refine hp.trans ?_
    rw [← pow_add, ← pow_add, ← pow_add]
    have hexp_le : 2 ^ kB + (2 ^ kB + 1) + 2 + (2 ^ (2 * (6 * kB + 4)) + 2 ^ (2 * kB) + 2) ≤ E_d2 := by
      rw [hEd2]
      set a₁ := 2 ^ kB
      set a₂ := 2 ^ (2 * kB)
      set a₃ := 2 ^ (2 * (6 * kB + 4))
      omega
    exact pow_le_pow_right₀ (by linarith) hexp_le
  have hmul := mul_le_mul_of_nonneg_left hpow_le (by positivity : 0 ≤ (16384 * (2 : ℝ) ^ kB) * (M * N ^ 2 / (Q * z0Param x)))
  refine hmul.trans_eq ?_
  rw [mul_pow]; ring


private noncomputable def dispersionS2Main (a : ℤ) (Q R M N : ℝ)
    (lam : ℕ → ℕ → ℂ) (α : ℕ → ℂ) : ℂ :=
  ((M : ℂ) * SwitchSqrt.bumpHat 0) *
    ∑ q ∈ (Finset.Icc 1 (⌊3 * Q⌋₊ + 1)).filter (fun q => Nat.Coprime q a.natAbs),
      ((SwitchSqrt.bumpFun ((q : ℝ) / Q) : ℝ) : ℂ) *
      ∑ r₁ ∈ (dyadicIoc R).filter (fun r => Nat.Coprime r a.natAbs),
        ∑ r₂ ∈ (dyadicIoc R).filter (fun r => Nat.Coprime r a.natAbs),
          (lam q r₁ * starRingEnd ℂ (lam q r₂) / ((((q * r₂).totient : ℕ) : ℂ) * ((q * r₁ : ℕ) : ℂ))) *
          ∑ n₁ ∈ (dyadicIoc N).filter (fun n₁ => Nat.Coprime n₁ (q * r₁)),
            ∑ n₂ ∈ (dyadicIoc N).filter (fun n₂ => Nat.Coprime n₂ (q * r₂)),
              α n₁ * starRingEnd ℂ (α n₂)


private lemma dispersion2_step2_poisson
    {a : ℤ} {δ A B₀ C_p A_xp C_xp : ℝ} {kB E_phi K_dec : ℕ}
    (hδ : 0 < δ) (hB₀ : 1 ≤ B₀) (hkB : kB = ⌈B₀⌉₊)
    (hEphi : E_phi = 2 ^ (2 * kB) + 2 ^ kB + 2 ^ kB + 2 ^ kB + 2 ^ kB + 8)
    (hKdec : K_dec = ⌈(10 : ℝ) / δ⌉₊ + 2)
    (hCp : 0 < C_p)
    (hpois : ∀ (q : ℕ), 1 ≤ q → ∀ (r : ℤ) (M : ℝ), 0 < M →
      ∀ (X_m : ℕ), 3 * M ≤ (X_m : ℝ) → ∀ (H_real : ℝ), 0 < H_real →
      1 ≤ H_real * M / (q : ℝ) →
      ‖(∑ m ∈ (Finset.Icc 1 X_m).filter (fun m : ℕ => (q : ℤ) ∣ (m : ℤ) - r),
          SwitchSqrt.bumpC ((m : ℝ) / M)) -
        ((M / (q : ℝ) : ℝ) : ℂ) *
          (SwitchSqrt.bumpHat 0 +
            ∑ h ∈ (Finset.Icc (-(⌊H_real⌋₊ : ℤ)) (⌊H_real⌋₊ : ℤ)).erase 0,
              SwitchSqrt.bumpHat ((h : ℝ) * M / (q : ℝ)) *
                SwitchSqrt.eC ((h : ℝ) * (r : ℝ) / (q : ℝ)))‖ ≤
      C_p * ((q : ℝ) / (H_real * M)) ^ K_dec)
    (hAxp : A_xp = 2 * A + (E_phi : ℝ) + 4) (hCxp : 0 < C_xp)
    (hxp_dom : ∀ x : ℝ, 16 ≤ x → (Real.log x) ^ A_xp ≤ C_xp * x ^ (1 : ℝ))
    {x Q R M N : ℝ} (hx : 16 ≤ x) (hxd : (10 : ℝ) ≤ x ^ δ)
    (hQ : (1 : ℝ) / 2 ≤ Q) (hR : (1 : ℝ) / 2 ≤ R)
    (hN : 1 ≤ N) (hM : 1 ≤ M) (hQx : Q ≤ x) (hRx : R ≤ x) (hNx : N ≤ x)
    {lam : ℕ → ℕ → ℂ} {α : ℕ → ℂ}
    (hlam : LamDivisorBounded B₀ lam) (hα : DivisorBounded B₀ α) :
    ‖dispersionS2Drop a Q R M N lam α -
        (dispersionS2Main a Q R M N lam α + (M : ℂ) * dispersionE1 a Q R M N ⌊Q * R * x ^ δ / M⌋₊ lam α)‖ ≤
      ((256 * C_p * (5 : ℝ) ^ K_dec * (4 : ℝ) ^ E_phi) * C_xp) * M * N ^ 2 / (Q * (Real.log x) ^ (2 * A)) := by
  have hx0 : 0 < x := by linarith
  have hQ_pos : 0 < Q := by linarith
  have hR_pos : 0 < R := by linarith
  have hM_pos : 0 < M := by linarith
  have hN_pos : 0 < N := by linarith
  have hlogx_gt1 : 1 < Real.log x := by
    have h1 : Real.exp 1 < 16 := by have := Real.exp_one_lt_d9; linarith
    simpa using Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le h1 hx)
  have hlogx_pos : 0 < Real.log x := by linarith
  let X_q : ℕ := ⌊3 * Q⌋₊ + 1
  let X_m : ℕ := ⌊3 * M⌋₊ + 1
  let Qset := (Finset.Icc 1 X_q).filter (fun q => Nat.Coprime q a.natAbs)
  let Rset := (dyadicIoc R).filter (fun r => Nat.Coprime r a.natAbs)
  let H₁_real : ℝ := Q * R * x ^ δ / M
  let H₁ : ℕ := ⌊H₁_real⌋₊
  have hH1_pos : 0 < H₁_real := by positivity
  have hXm_ge : 3 * M ≤ (X_m : ℝ) := by
    dsimp only [X_m]; push_cast; exact (Nat.lt_floor_add_one (3 * M)).le
  have hflN1 : 1 ≤ ⌊2 * N⌋₊ := Nat.le_floor (by norm_num; linarith)
  have hflR1 : 1 ≤ ⌊2 * R⌋₊ := Nat.le_floor (by norm_num; linarith)
  have hXq1 : 1 ≤ X_q := by omega
  have hlogN := one_add_log_le_four_log hx hflN1 (by linarith [Nat.floor_le (by positivity : 0 ≤ 2 * N)])
  have hlogR := one_add_log_le_four_log hx hflR1 (by linarith [Nat.floor_le (by positivity : 0 ≤ 2 * R)])
  have hlogQ := one_add_log_le_four_log hx hXq1 (by dsimp only [X_q]; push_cast; linarith [Nat.floor_le (by positivity : 0 ≤ 3 * Q)])
  have hsum_α : (∑ n ∈ dyadicIoc N, ‖α n‖) ≤ 2 * N * (4 * Real.log x) ^ (2 ^ kB) := by
    have hsub := dyadicIoc_subset_Icc hN
    calc (∑ n ∈ dyadicIoc N, ‖α n‖)
        ≤ ∑ n ∈ Finset.Icc 1 ⌊2 * N⌋₊, ((n.divisors.card : ℝ) ^ B₀) :=
          (Finset.sum_le_sum fun n hn => hα n (Finset.mem_Icc.mp (hsub hn)).1).trans
            (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity))
      _ ≤ (⌊2 * N⌋₊ : ℝ) * (Real.log (⌊2 * N⌋₊ : ℝ) + 1) ^ (2 ^ kB) := by
          rw [hkB]; exact sum_divisors_rpow_le (B := B₀) (by linarith) hflN1
      _ ≤ (2 * N) * (4 * Real.log x) ^ (2 ^ kB) :=
          mul_le_mul (Nat.floor_le (by positivity))
            (pow_le_pow_left₀ (by have := Real.log_nonneg (by exact_mod_cast hflN1 : (1 : ℝ) ≤ (⌊2 * N⌋₊ : ℝ)); linarith)
              (by linarith) _) (by positivity) (by positivity)
  have hsum_r2_tot : (∑ r₂ ∈ Rset, ((r₂.divisors.card : ℝ) ^ B₀) / (r₂.totient : ℝ)) ≤
      2 * (4 * Real.log x) ^ (2 ^ kB + 1) := by
    have hsub : Rset ⊆ Finset.Icc 1 ⌊2 * R⌋₊ := (Finset.filter_subset _ _).trans (dyadicIoc_subset_Icc_nonneg R)
    calc (∑ r₂ ∈ Rset, ((r₂.divisors.card : ℝ) ^ B₀) / (r₂.totient : ℝ))
        ≤ ∑ r₂ ∈ Finset.Icc 1 ⌊2 * R⌋₊, ((r₂.divisors.card : ℝ) ^ B₀) / (r₂.totient : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ 2 * (1 + Real.log (⌊2 * R⌋₊ : ℝ)) ^ (2 ^ kB + 1) := by
          rw [hkB]; exact sum_divisors_rpow_div_totient_le (B := B₀) (by linarith) hflR1
      _ ≤ 2 * (4 * Real.log x) ^ (2 ^ kB + 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀
            (by have := Real.log_nonneg (by exact_mod_cast hflR1 : (1 : ℝ) ≤ (⌊2 * R⌋₊ : ℝ)); linarith) hlogR _) (by norm_num)
  have hsum_r1_raw : (∑ r₁ ∈ Rset, ((r₁.divisors.card : ℝ) ^ B₀)) ≤ 2 * R * (4 * Real.log x) ^ (2 ^ kB) := by
    have hsub : Rset ⊆ Finset.Icc 1 ⌊2 * R⌋₊ := (Finset.filter_subset _ _).trans (dyadicIoc_subset_Icc_nonneg R)
    calc (∑ r₁ ∈ Rset, ((r₁.divisors.card : ℝ) ^ B₀))
        ≤ ∑ r₁ ∈ Finset.Icc 1 ⌊2 * R⌋₊, ((r₁.divisors.card : ℝ) ^ B₀) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ (⌊2 * R⌋₊ : ℝ) * (Real.log (⌊2 * R⌋₊ : ℝ) + 1) ^ (2 ^ kB) := by
          rw [hkB]; exact sum_divisors_rpow_le (B := B₀) (by linarith) hflR1
      _ ≤ (2 * R) * (4 * Real.log x) ^ (2 ^ kB) :=
          mul_le_mul (Nat.floor_le (by positivity))
            (pow_le_pow_left₀ (by have := Real.log_nonneg (by exact_mod_cast hflR1 : (1 : ℝ) ≤ (⌊2 * R⌋₊ : ℝ)); linarith)
              (by linarith) _) (by positivity) (by positivity)
  have hsum_q_tot : (∑ q ∈ Qset, ((q.divisors.card : ℝ) ^ (2 * B₀)) / (q.totient : ℝ)) ≤
      2 * (4 * Real.log x) ^ (2 ^ (2 * kB) + 1) := by
    have hceil2 : ⌈2 * B₀⌉₊ ≤ 2 * kB := by
      have : 2 * B₀ ≤ ((2 * kB : ℕ) : ℝ) := by push_cast; rw [hkB]; have := Nat.le_ceil B₀; linarith
      exact Nat.ceil_le.mpr this
    exact ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)).trans
      (sum_divisors_rpow_div_totient_le (B := 2 * B₀) (by linarith) hXq1)).trans
      (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀
        (by have := Real.log_nonneg (by exact_mod_cast hXq1 : (1 : ℝ) ≤ (X_q : ℝ)); linarith) hlogQ _).trans
        (pow_le_pow_right₀ (by linarith) (Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) hceil2) 1))) (by norm_num))
  have hdiff2 : dispersionS2Drop a Q R M N lam α - (dispersionS2Main a Q R M N lam α + (M : ℂ) * dispersionE1 a Q R M N H₁ lam α) =
      ∑ q ∈ Qset, ((SwitchSqrt.bumpFun ((q : ℝ) / Q) : ℝ) : ℂ) *
        ∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset,
          (lam q r₁ * starRingEnd ℂ (lam q r₂) / (((q * r₂).totient : ℕ) : ℂ)) *
          ∑ n₁ ∈ (dyadicIoc N).filter (fun n₁ => Nat.Coprime n₁ (q * r₁)),
            ∑ n₂ ∈ (dyadicIoc N).filter (fun n₂ => Nat.Coprime n₂ (q * r₂)),
              α n₁ * starRingEnd ℂ (α n₂) *
              ((∑ m ∈ (Finset.Icc 1 X_m).filter
                  (fun m => ((q * r₁ : ℕ) : ℤ) ∣ ((m * n₁ : ℕ) : ℤ) - a),
                  SwitchSqrt.bumpC ((m : ℝ) / M)) -
                ((M / ((q * r₁ : ℕ) : ℝ) : ℝ) : ℂ) *
                  (SwitchSqrt.bumpHat 0 +
                    ∑ h ∈ (Finset.Icc (-(H₁ : ℤ)) (H₁ : ℤ)).erase 0,
                      SwitchSqrt.bumpHat ((h : ℝ) * M / ((q * r₁ : ℕ) : ℝ)) *
                        SwitchSqrt.eC (((h : ℝ) * ((a * ((((n₁ : ZMod (q * r₁))⁻¹).val : ℕ) : ℤ) : ℤ) : ℝ)) /
                          ((q * r₁ : ℕ) : ℝ)))) := by
    unfold dispersionS2Drop dispersionS2Main dispersionE1
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro q _
    rw [mul_left_comm ((M : ℂ) * SwitchSqrt.bumpHat 0), mul_left_comm (M : ℂ), ← mul_add, ← mul_sub]
    congr 1
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro r₁ _
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro r₂ _
    have hpull_n1 : ∀ (c1 c2 c3 : ℂ) (f1 f2 f3 : ℕ → ℂ) (s : Finset ℕ),
        c1 * ∑ n ∈ s, f1 n - (c2 * ∑ n ∈ s, f2 n + c3 * ∑ n ∈ s, f3 n) =
        ∑ n ∈ s, (c1 * f1 n - (c2 * f2 n + c3 * f3 n)) := fun c1 c2 c3 f1 f2 f3 s => by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    rw [← mul_assoc ((M : ℂ) * SwitchSqrt.bumpHat 0), ← mul_assoc (M : ℂ), hpull_n1, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro n₁ _
    rw [hpull_n1, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro n₂ _
    have heC_congr : (∑ h ∈ (Finset.Icc (-(H₁ : ℤ)) (H₁ : ℤ)).erase 0,
          SwitchSqrt.bumpHat ((h : ℝ) * M / ((q * r₁ : ℕ) : ℝ)) *
            SwitchSqrt.eC (((h : ℝ) * ((a * ((((n₁ : ZMod (q * r₁))⁻¹).val : ℕ) : ℤ) : ℤ) : ℝ)) / ((q * r₁ : ℕ) : ℝ))) =
        ∑ h ∈ (Finset.Icc (-(H₁ : ℤ)) (H₁ : ℤ)).erase 0,
          SwitchSqrt.bumpHat ((h : ℝ) * M / ((q * r₁ : ℕ) : ℝ)) *
            SwitchSqrt.eC (((a : ℝ) * (h : ℝ) * (((n₁ : ZMod (q * r₁))⁻¹).val : ℝ)) / ((q * r₁ : ℕ) : ℝ)) := by
      apply Finset.sum_congr rfl; intro h _
      congr 2; push_cast; ring
    rw [heC_congr]
    push_cast; ring
  rw [hdiff2]
  have hx_dec : ((5 : ℝ) / x ^ δ) ^ K_dec ≤ (5 : ℝ) ^ K_dec / x ^ 10 := by
    rw [div_pow]
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    rw [← Real.rpow_natCast (x ^ δ) K_dec, ← Real.rpow_mul hx0.le, ← Real.rpow_natCast x 10]
    refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
    have hceil : (10 : ℝ) / δ ≤ (⌈(10 : ℝ) / δ⌉₊ : ℝ) := Nat.le_ceil _
    have hK_ge : (10 : ℝ) / δ ≤ (K_dec : ℝ) := by rw [hKdec]; push_cast; linarith
    have := (div_le_iff₀ hδ).mp hK_ge
    push_cast; linarith
  have htri2 : ‖∑ q ∈ Qset, ((SwitchSqrt.bumpFun ((q : ℝ) / Q) : ℝ) : ℂ) *
        ∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset,
          (lam q r₁ * starRingEnd ℂ (lam q r₂) / (((q * r₂).totient : ℕ) : ℂ)) *
          ∑ n₁ ∈ (dyadicIoc N).filter (fun n₁ => Nat.Coprime n₁ (q * r₁)),
            ∑ n₂ ∈ (dyadicIoc N).filter (fun n₂ => Nat.Coprime n₂ (q * r₂)),
              α n₁ * starRingEnd ℂ (α n₂) *
              ((∑ m ∈ (Finset.Icc 1 X_m).filter
                  (fun m => ((q * r₁ : ℕ) : ℤ) ∣ ((m * n₁ : ℕ) : ℤ) - a),
                  SwitchSqrt.bumpC ((m : ℝ) / M)) -
                ((M / ((q * r₁ : ℕ) : ℝ) : ℝ) : ℂ) *
                  (SwitchSqrt.bumpHat 0 +
                    ∑ h ∈ (Finset.Icc (-(H₁ : ℤ)) (H₁ : ℤ)).erase 0,
                      SwitchSqrt.bumpHat ((h : ℝ) * M / ((q * r₁ : ℕ) : ℝ)) *
                        SwitchSqrt.eC (((h : ℝ) * ((a * ((((n₁ : ZMod (q * r₁))⁻¹).val : ℕ) : ℤ) : ℤ) : ℝ)) /
                          ((q * r₁ : ℕ) : ℝ))))‖ ≤
      (C_p * (5 : ℝ) ^ K_dec / x ^ 10) * (∑ n ∈ dyadicIoc N, ‖α n‖) ^ 2 *
        (∑ q ∈ Qset, ((q.divisors.card : ℝ) ^ (2 * B₀)) / (q.totient : ℝ)) *
        (∑ r₁ ∈ Rset, ((r₁.divisors.card : ℝ) ^ B₀)) *
        (∑ r₂ ∈ Rset, ((r₂.divisors.card : ℝ) ^ B₀) / (r₂.totient : ℝ)) := by
    refine (norm_sum_le _ _).trans ?_
    have hfactor_out : (C_p * (5 : ℝ) ^ K_dec / x ^ 10) * (∑ n ∈ dyadicIoc N, ‖α n‖) ^ 2 *
        (∑ q ∈ Qset, ((q.divisors.card : ℝ) ^ (2 * B₀)) / (q.totient : ℝ)) *
        (∑ r₁ ∈ Rset, ((r₁.divisors.card : ℝ) ^ B₀)) *
        (∑ r₂ ∈ Rset, ((r₂.divisors.card : ℝ) ^ B₀) / (r₂.totient : ℝ)) =
        ∑ q ∈ Qset, ∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset,
          ((q.divisors.card : ℝ) ^ (2 * B₀) / (q.totient : ℝ)) *
          ((r₁.divisors.card : ℝ) ^ B₀) *
          (((r₂.divisors.card : ℝ) ^ B₀) / (r₂.totient : ℝ)) *
          (∑ n ∈ dyadicIoc N, ‖α n‖) ^ 2 * (C_p * (5 : ℝ) ^ K_dec / x ^ 10) := by
      have h3 := h5Dispersion_mul_three_sums Qset Rset Rset
        (fun q => (q.divisors.card : ℝ) ^ (2 * B₀) / (q.totient : ℝ))
        (fun r₁ => (r₁.divisors.card : ℝ) ^ B₀)
        (fun r₂ => ((r₂.divisors.card : ℝ) ^ B₀) / (r₂.totient : ℝ))
        ((C_p * (5 : ℝ) ^ K_dec / x ^ 10) * (∑ n ∈ dyadicIoc N, ‖α n‖) ^ 2)
      refine h3.trans ?_
      apply Finset.sum_congr rfl; intro _ _
      apply Finset.sum_congr rfl; intro _ _
      apply Finset.sum_congr rfl; intro _ _; ring
    rw [hfactor_out]
    apply Finset.sum_le_sum; intro q hq
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
    by_cases hbq : SwitchSqrt.bumpFun ((q : ℝ) / Q) = 0
    · rw [hbq, Complex.ofReal_zero, zero_mul, norm_zero]
      exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
    · have hqhi : (q : ℝ) < 5 / 2 * Q := (bumpFun_ne_zero_bounds hQ_pos hbq).2
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (SwitchSqrt.bumpFun_nonneg _)]
      refine (mul_le_of_le_one_left (norm_nonneg _) (SwitchSqrt.bumpFun_le_one _)).trans ?_
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r₁ hr₁ => ?_)
      have hr₁I := Finset.mem_Icc.mp (dyadicIoc_subset_Icc_nonneg R (Finset.mem_filter.mp hr₁).1)
      have hr₁1 : 1 ≤ r₁ := hr₁I.1
      have hr₁_le : (r₁ : ℝ) ≤ 2 * R := (by exact_mod_cast hr₁I.2 : (r₁ : ℝ) ≤ (⌊2 * R⌋₊ : ℝ)).trans (Nat.floor_le (by positivity))
      have hqr1_le : ((q * r₁ : ℕ) : ℝ) ≤ 5 * Q * R := by
        push_cast; nlinarith only [hqhi, hr₁_le, hQ_pos, hR_pos, (Nat.cast_nonneg q : (0 : ℝ) ≤ q), (Nat.cast_nonneg r₁ : (0 : ℝ) ≤ r₁)]
      have hqr1_pos : 1 ≤ q * r₁ := Nat.mul_pos hq1 hr₁1
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r₂ hr₂ => ?_)
      have hr₂1 : 1 ≤ r₂ := (Finset.mem_Icc.mp (dyadicIoc_subset_Icc_nonneg R (Finset.mem_filter.mp hr₂).1)).1
      rw [norm_mul]
      have hcoef : ‖lam q r₁ * starRingEnd ℂ (lam q r₂) / (((q * r₂).totient : ℕ) : ℂ)‖ ≤
          ((q.divisors.card : ℝ) ^ (2 * B₀) / (q.totient : ℝ)) *
          ((r₁.divisors.card : ℝ) ^ B₀) * (((r₂.divisors.card : ℝ) ^ B₀) / (r₂.totient : ℝ)) := by
        rw [norm_div, norm_mul, starRingEnd_apply, norm_star, Complex.norm_natCast]
        have hnum := h5Dispersion_norm_lam_mul_le hB₀ hlam hq1 hr₁1 hr₂1
        have hnum_nn : 0 ≤ (q.divisors.card : ℝ) ^ (2 * B₀) * (r₁.divisors.card : ℝ) ^ B₀ * (r₂.divisors.card : ℝ) ^ B₀ :=
          mul_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
            (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        have htot : (q.totient : ℝ) * (r₂.totient : ℝ) ≤ ((q * r₂).totient : ℝ) := by
          exact_mod_cast ExceptionalModuli.totient_mul_ge q r₂
        have hqt_pos : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq1
        have hr2t_pos : (0 : ℝ) < (r₂.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hr₂1
        refine (div_le_div₀ hnum_nn hnum (mul_pos hqt_pos hr2t_pos) htot).trans_eq ?_
        ring
      have hinner : ‖∑ n₁ ∈ (dyadicIoc N).filter (fun n₁ => Nat.Coprime n₁ (q * r₁)),
          ∑ n₂ ∈ (dyadicIoc N).filter (fun n₂ => Nat.Coprime n₂ (q * r₂)),
            α n₁ * starRingEnd ℂ (α n₂) *
              ((∑ m ∈ (Finset.Icc 1 X_m).filter (fun m => ((q * r₁ : ℕ) : ℤ) ∣ ((m * n₁ : ℕ) : ℤ) - a),
                  SwitchSqrt.bumpC ((m : ℝ) / M)) -
                ((M / ((q * r₁ : ℕ) : ℝ) : ℝ) : ℂ) *
                  (SwitchSqrt.bumpHat 0 +
                    ∑ h ∈ (Finset.Icc (-(H₁ : ℤ)) (H₁ : ℤ)).erase 0,
                      SwitchSqrt.bumpHat ((h : ℝ) * M / ((q * r₁ : ℕ) : ℝ)) *
                        SwitchSqrt.eC (((h : ℝ) * ((a * ((((n₁ : ZMod (q * r₁))⁻¹).val : ℕ) : ℤ) : ℤ) : ℝ)) /
                          ((q * r₁ : ℕ) : ℝ))))‖ ≤
          (∑ n ∈ dyadicIoc N, ‖α n‖) ^ 2 * (C_p * (5 : ℝ) ^ K_dec / x ^ 10) := by
        have hpois_in : ∀ n₁ ∈ (dyadicIoc N).filter (fun n₁ => Nat.Coprime n₁ (q * r₁)),
            ‖(∑ m ∈ (Finset.Icc 1 X_m).filter (fun m => ((q * r₁ : ℕ) : ℤ) ∣ ((m * n₁ : ℕ) : ℤ) - a),
                SwitchSqrt.bumpC ((m : ℝ) / M)) -
              ((M / ((q * r₁ : ℕ) : ℝ) : ℝ) : ℂ) *
                (SwitchSqrt.bumpHat 0 +
                  ∑ h ∈ (Finset.Icc (-(H₁ : ℤ)) (H₁ : ℤ)).erase 0,
                    SwitchSqrt.bumpHat ((h : ℝ) * M / ((q * r₁ : ℕ) : ℝ)) *
                      SwitchSqrt.eC (((h : ℝ) * ((a * ((((n₁ : ZMod (q * r₁))⁻¹).val : ℕ) : ℤ) : ℤ) : ℝ)) /
                        ((q * r₁ : ℕ) : ℝ)))‖ ≤ C_p * (5 : ℝ) ^ K_dec / x ^ 10 := by
          intro n₁ hn₁
          have hcop := (Finset.mem_filter.mp hn₁).2
          have hfilt_eq : (Finset.Icc 1 X_m).filter (fun m : ℕ => ((q * r₁ : ℕ) : ℤ) ∣ ((m * n₁ : ℕ) : ℤ) - a) =
              (Finset.Icc 1 X_m).filter
                (fun m : ℕ => ((q * r₁ : ℕ) : ℤ) ∣ (m : ℤ) - a * ((((n₁ : ZMod (q * r₁))⁻¹).val : ℕ) : ℤ)) := by
            ext m; simp only [Finset.mem_filter]
            exact and_congr_right fun _ => dvd_mul_sub_iff_dvd_sub_inv hqr1_pos hcop
          rw [hfilt_eq]
          have hcond : 1 ≤ H₁_real * M / ((q * r₁ : ℕ) : ℝ) := by
            dsimp only [H₁_real]
            rw [div_mul_cancel₀ _ hM_pos.ne', le_div_iff₀ (by exact_mod_cast hqr1_pos)]
            have hQR_pos : 0 < Q * R := mul_pos hQ_pos hR_pos
            nlinarith only [hqr1_le, hxd, hQR_pos]
          have hp_bd := hpois (q * r₁) hqr1_pos (a * ((((n₁ : ZMod (q * r₁))⁻¹).val : ℕ) : ℤ))
            M hM_pos X_m hXm_ge H₁_real hH1_pos hcond
          have hrat : ((q * r₁ : ℕ) : ℝ) / (H₁_real * M) ≤ 5 / x ^ δ := by
            dsimp only [H₁_real]
            rw [div_mul_cancel₀ _ hM_pos.ne', div_le_div_iff₀ (by positivity) (by positivity)]
            have hxd_pos : 0 < x ^ δ := by linarith only [hxd]
            nlinarith only [hqr1_le, hxd_pos]
          refine hp_bd.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hrat K_dec) hCp.le).trans ?_)
          exact (mul_le_mul_of_nonneg_left hx_dec hCp.le).trans_eq (by ring)
        calc ‖∑ n₁ ∈ (dyadicIoc N).filter (fun n₁ => Nat.Coprime n₁ (q * r₁)),
              ∑ n₂ ∈ (dyadicIoc N).filter (fun n₂ => Nat.Coprime n₂ (q * r₂)), _‖
            ≤ ∑ n₁ ∈ (dyadicIoc N).filter (fun n₁ => Nat.Coprime n₁ (q * r₁)),
                ∑ n₂ ∈ (dyadicIoc N).filter (fun n₂ => Nat.Coprime n₂ (q * r₂)),
                  ‖α n₁‖ * ‖α n₂‖ * (C_p * (5 : ℝ) ^ K_dec / x ^ 10) := by
              refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n₁ hn₁ => (norm_sum_le _ _).trans ?_)
              apply Finset.sum_le_sum; intro n₂ _
              rw [norm_mul, norm_mul, starRingEnd_apply, norm_star]
              exact mul_le_mul_of_nonneg_left (hpois_in n₁ hn₁) (by positivity)
          _ ≤ ∑ n₁ ∈ dyadicIoc N, ∑ n₂ ∈ dyadicIoc N, ‖α n₁‖ * ‖α n₂‖ * (C_p * (5 : ℝ) ^ K_dec / x ^ 10) :=
              (Finset.sum_le_sum fun _ _ => Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                (fun _ _ _ => by positivity)).trans
                (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  (fun _ _ _ => Finset.sum_nonneg fun _ _ => by positivity))
          _ = (∑ n ∈ dyadicIoc N, ‖α n‖) ^ 2 * (C_p * (5 : ℝ) ^ K_dec / x ^ 10) := by
              simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
              rw [← Finset.sum_mul, sq]
      have hcoef_nn : 0 ≤ ((q.divisors.card : ℝ) ^ (2 * B₀) / (q.totient : ℝ)) *
          ((r₁.divisors.card : ℝ) ^ B₀) * (((r₂.divisors.card : ℝ) ^ B₀) / (r₂.totient : ℝ)) :=
        mul_nonneg (mul_nonneg (div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _))
          (Real.rpow_nonneg (Nat.cast_nonneg _) _))
          (div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _))
      exact (mul_le_mul hcoef hinner (norm_nonneg _) hcoef_nn).trans_eq (by ring)
  refine htri2.trans ?_
  have hCp_nn : 0 ≤ C_p * (5 : ℝ) ^ K_dec / x ^ 10 := by positivity
  have hsq_α : (∑ n ∈ dyadicIoc N, ‖α n‖) ^ 2 ≤ (2 * N * (4 * Real.log x) ^ (2 ^ kB)) ^ 2 :=
    pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _) hsum_α 2
  have hq_nn : 0 ≤ ∑ q ∈ Qset, ((q.divisors.card : ℝ) ^ (2 * B₀)) / (q.totient : ℝ) :=
    Finset.sum_nonneg fun _ _ => div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _)
  have hr1_nn : 0 ≤ ∑ r₁ ∈ Rset, ((r₁.divisors.card : ℝ) ^ B₀) :=
    Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hr2_nn : 0 ≤ ∑ r₂ ∈ Rset, ((r₂.divisors.card : ℝ) ^ B₀) / (r₂.totient : ℝ) :=
    Finset.sum_nonneg fun _ _ => div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _)
  have hprod : (C_p * (5 : ℝ) ^ K_dec / x ^ 10) * (∑ n ∈ dyadicIoc N, ‖α n‖) ^ 2 *
        (∑ q ∈ Qset, ((q.divisors.card : ℝ) ^ (2 * B₀)) / (q.totient : ℝ)) *
        (∑ r₁ ∈ Rset, ((r₁.divisors.card : ℝ) ^ B₀)) *
        (∑ r₂ ∈ Rset, ((r₂.divisors.card : ℝ) ^ B₀) / (r₂.totient : ℝ)) ≤
      (C_p * (5 : ℝ) ^ K_dec / x ^ 10) * (2 * N * (4 * Real.log x) ^ (2 ^ kB)) ^ 2 *
        (2 * (4 * Real.log x) ^ (2 ^ (2 * kB) + 1)) * (2 * R * (4 * Real.log x) ^ (2 ^ kB)) *
        (2 * (4 * Real.log x) ^ (2 ^ kB + 1)) :=
    mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hsq_α hCp_nn)
      hsum_q_tot hq_nn (by positivity)) hsum_r1_raw hr1_nn (by positivity))
      hsum_r2_tot hr2_nn (by positivity)
  refine hprod.trans ?_
  have hpow_le : ((4 * Real.log x) ^ (2 ^ kB)) ^ 2 * (4 * Real.log x) ^ (2 ^ (2 * kB) + 1) *
      (4 * Real.log x) ^ (2 ^ kB) * (4 * Real.log x) ^ (2 ^ kB + 1) ≤ (4 * Real.log x) ^ E_phi := by
    rw [← pow_mul, mul_comm (2 ^ kB) 2, ← pow_add, ← pow_add, ← pow_add]
    exact pow_le_pow_right₀ (by linarith) (by rw [hEphi]; omega)
  have hlog_xp : (Real.log x) ^ E_phi * (Real.log x) ^ (2 * A) ≤ C_xp * x := by
    calc (Real.log x) ^ E_phi * (Real.log x) ^ (2 * A)
        = (Real.log x) ^ ((E_phi : ℝ) + 2 * A) := by rw [← Real.rpow_natCast, ← Real.rpow_add hlogx_pos]
      _ ≤ (Real.log x) ^ A_xp := Real.rpow_le_rpow_of_exponent_le hlogx_gt1.le (by linarith only [hAxp])
      _ ≤ C_xp * x ^ (1 : ℝ) := hxp_dom x hx
      _ = C_xp * x := by rw [Real.rpow_one]
  have hRQ_x : R * Q / x ^ 10 ≤ M / x := by
    have h1 : R * Q ≤ x ^ 2 := by nlinarith only [hRx, hQx, hR_pos, hQ_pos]
    have hx3 : x ^ 3 ≤ x ^ 10 := pow_le_pow_right₀ (by linarith) (by decide)
    have h2 : R * Q * x ≤ M * x ^ 10 := by
      have h3 : R * Q * x ≤ x ^ 3 := by
        calc R * Q * x ≤ x ^ 2 * x := mul_le_mul_of_nonneg_right h1 hx0.le
          _ = x ^ 3 := by ring
      have h4 : x ^ 10 ≤ M * x ^ 10 := le_mul_of_one_le_left (by positivity) hM
      linarith only [h3, hx3, h4]
    rw [div_le_div_iff₀ (by positivity) hx0]; exact h2
  have h1 : (C_p * (5 : ℝ) ^ K_dec / x ^ 10) * (2 * N * (4 * Real.log x) ^ (2 ^ kB)) ^ 2 *
        (2 * (4 * Real.log x) ^ (2 ^ (2 * kB) + 1)) * (2 * R * (4 * Real.log x) ^ (2 ^ kB)) *
        (2 * (4 * Real.log x) ^ (2 ^ kB + 1)) =
      32 * C_p * (5 : ℝ) ^ K_dec * (R / x ^ 10) * N ^ 2 *
        (((4 * Real.log x) ^ (2 ^ kB)) ^ 2 * (4 * Real.log x) ^ (2 ^ (2 * kB) + 1) *
          (4 * Real.log x) ^ (2 ^ kB) * (4 * Real.log x) ^ (2 ^ kB + 1)) := by ring
  rw [h1]
  have h2 : 32 * C_p * (5 : ℝ) ^ K_dec * (R / x ^ 10) * N ^ 2 * (4 * Real.log x) ^ E_phi ≤
      (256 * C_p * (5 : ℝ) ^ K_dec * (4 : ℝ) ^ E_phi * C_xp) * M * N ^ 2 / (Q * (Real.log x) ^ (2 * A)) := by
    rw [mul_pow, le_div_iff₀ (mul_pos hQ_pos (Real.rpow_pos_of_pos hlogx_pos _))]
    calc 32 * C_p * (5 : ℝ) ^ K_dec * (R / x ^ 10) * N ^ 2 * ((4 : ℝ) ^ E_phi * (Real.log x) ^ E_phi) *
            (Q * (Real.log x) ^ (2 * A))
        = 32 * C_p * (5 : ℝ) ^ K_dec * (4 : ℝ) ^ E_phi * N ^ 2 * (R * Q / x ^ 10) *
            ((Real.log x) ^ E_phi * (Real.log x) ^ (2 * A)) := by ring
      _ ≤ 32 * C_p * (5 : ℝ) ^ K_dec * (4 : ℝ) ^ E_phi * N ^ 2 * (M / x) * (C_xp * x) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hRQ_x (by positivity)) hlog_xp (by positivity) (by positivity)
      _ = 32 * (C_p * (5 : ℝ) ^ K_dec * (4 : ℝ) ^ E_phi * C_xp * M * N ^ 2) := by field_simp [hx0.ne']
      _ ≤ 256 * (C_p * (5 : ℝ) ^ K_dec * (4 : ℝ) ^ E_phi * C_xp * M * N ^ 2) := by
          have hnn : 0 ≤ C_p * (5 : ℝ) ^ K_dec * (4 : ℝ) ^ E_phi * C_xp * M * N ^ 2 := by positivity
          linarith only [hnn]
      _ = _ := by ring
  exact (mul_le_mul_of_nonneg_left hpow_le (by positivity)).trans h2


private lemma dispersion2_step3_phi
    {a : ℤ} {A B₀ A_z0 C_z0 : ℝ} {kB E_phi : ℕ}
    (hB₀ : 1 ≤ B₀) (hkB : kB = ⌈B₀⌉₊)
    (hEphi : E_phi = 2 ^ (2 * kB) + 2 ^ kB + 2 ^ kB + 2 ^ kB + 2 ^ kB + 8)
    (hAz0_le : (E_phi : ℝ) + 2 * A ≤ A_z0) (hCz0 : 0 < C_z0)
    (hz0_dom : ∀ x : ℝ, 16 ≤ x → (Real.log x) ^ A_z0 ≤ C_z0 * z0Param x)
    {x Q R M N : ℝ} (hx : 16 ≤ x) (hQ : (1 : ℝ) / 2 ≤ Q) (hR : (1 : ℝ) / 2 ≤ R)
    (hN : 1 ≤ N) (hM : 1 ≤ M) (hQx : Q ≤ x) (hRx : R ≤ x) (hNx : N ≤ x)
    {lam : ℕ → ℕ → ℂ} {α : ℕ → ℂ}
    (hlam : LamDivisorBounded B₀ lam) (hlam_r : LamRoughSupported (z0Param x) lam)
    (hα : DivisorBounded B₀ α) :
    ‖dispersionS2Main a Q R M N lam α - dispersionSMT a Q R M N lam α‖ ≤
      ((1024 * (4 : ℝ) ^ E_phi) * C_z0) * M * N ^ 2 / (Q * (Real.log x) ^ (2 * A)) := by
  have hx0 : 0 < x := by linarith
  have hQ_pos : 0 < Q := by linarith
  have hR_pos : 0 < R := by linarith
  have hM_pos : 0 < M := by linarith
  have hN_pos : 0 < N := by linarith
  have hlogx_gt1 : 1 < Real.log x := by
    have h1 : Real.exp 1 < 16 := by have := Real.exp_one_lt_d9; linarith
    simpa using Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le h1 hx)
  have hlogx_pos : 0 < Real.log x := by linarith
  have hz0_ge1 : 1 ≤ z0Param x := by
    unfold z0Param
    have hll : 0 < Real.log (Real.log x) := Real.log_pos hlogx_gt1
    exact Real.one_le_rpow (by linarith) (by positivity)
  have hz0_pos : 0 < z0Param x := by linarith
  let X_q : ℕ := ⌊3 * Q⌋₊ + 1
  let Qset := (Finset.Icc 1 X_q).filter (fun q => Nat.Coprime q a.natAbs)
  let Rset := (dyadicIoc R).filter (fun r => Nat.Coprime r a.natAbs)
  have hflN1 : 1 ≤ ⌊2 * N⌋₊ := Nat.le_floor (by norm_num; linarith)
  have hflR1 : 1 ≤ ⌊2 * R⌋₊ := Nat.le_floor (by norm_num; linarith)
  have hXq1 : 1 ≤ X_q := by omega
  have hlogN := one_add_log_le_four_log hx hflN1 (by linarith [Nat.floor_le (by positivity : 0 ≤ 2 * N)])
  have hlogR := one_add_log_le_four_log hx hflR1 (by linarith [Nat.floor_le (by positivity : 0 ≤ 2 * R)])
  have hlogQ := one_add_log_le_four_log hx hXq1 (by dsimp only [X_q]; push_cast; linarith [Nat.floor_le (by positivity : 0 ≤ 3 * Q)])
  have hsum_α : (∑ n ∈ dyadicIoc N, ‖α n‖) ≤ 2 * N * (4 * Real.log x) ^ (2 ^ kB) := by
    have hsub := dyadicIoc_subset_Icc hN
    calc (∑ n ∈ dyadicIoc N, ‖α n‖)
        ≤ ∑ n ∈ Finset.Icc 1 ⌊2 * N⌋₊, ((n.divisors.card : ℝ) ^ B₀) :=
          (Finset.sum_le_sum fun n hn => hα n (Finset.mem_Icc.mp (hsub hn)).1).trans
            (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity))
      _ ≤ (⌊2 * N⌋₊ : ℝ) * (Real.log (⌊2 * N⌋₊ : ℝ) + 1) ^ (2 ^ kB) := by
          rw [hkB]; exact sum_divisors_rpow_le (B := B₀) (by linarith) hflN1
      _ ≤ (2 * N) * (4 * Real.log x) ^ (2 ^ kB) :=
          mul_le_mul (Nat.floor_le (by positivity))
            (pow_le_pow_left₀ (by have := Real.log_nonneg (by exact_mod_cast hflN1 : (1 : ℝ) ≤ (⌊2 * N⌋₊ : ℝ)); linarith)
              (by linarith) _) (by positivity) (by positivity)
  have hsum_r2_tot : (∑ r₂ ∈ Rset, ((r₂.divisors.card : ℝ) ^ B₀) / (r₂.totient : ℝ)) ≤
      2 * (4 * Real.log x) ^ (2 ^ kB + 1) := by
    have hsub : Rset ⊆ Finset.Icc 1 ⌊2 * R⌋₊ := (Finset.filter_subset _ _).trans (dyadicIoc_subset_Icc_nonneg R)
    calc (∑ r₂ ∈ Rset, ((r₂.divisors.card : ℝ) ^ B₀) / (r₂.totient : ℝ))
        ≤ ∑ r₂ ∈ Finset.Icc 1 ⌊2 * R⌋₊, ((r₂.divisors.card : ℝ) ^ B₀) / (r₂.totient : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ 2 * (1 + Real.log (⌊2 * R⌋₊ : ℝ)) ^ (2 ^ kB + 1) := by
          rw [hkB]; exact sum_divisors_rpow_div_totient_le (B := B₀) (by linarith) hflR1
      _ ≤ 2 * (4 * Real.log x) ^ (2 ^ kB + 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀
            (by have := Real.log_nonneg (by exact_mod_cast hflR1 : (1 : ℝ) ≤ (⌊2 * R⌋₊ : ℝ)); linarith) hlogR _) (by norm_num)
  have hsum_r1_div : (∑ r₁ ∈ Rset, ((r₁.divisors.card : ℝ) ^ B₀) / (r₁ : ℝ)) ≤
      (4 * Real.log x) ^ (2 ^ kB) := by
    have hsub : Rset ⊆ Finset.Icc 1 ⌊2 * R⌋₊ := (Finset.filter_subset _ _).trans (dyadicIoc_subset_Icc_nonneg R)
    calc (∑ r₁ ∈ Rset, ((r₁.divisors.card : ℝ) ^ B₀) / (r₁ : ℝ))
        ≤ ∑ r₁ ∈ Finset.Icc 1 ⌊2 * R⌋₊, ((r₁.divisors.card : ℝ) ^ B₀) / (r₁ : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ (1 + Real.log (⌊2 * R⌋₊ : ℝ)) ^ (2 ^ kB) := by
          rw [hkB]; exact sum_divisors_rpow_div_le (B := B₀) (by linarith) hflR1
      _ ≤ (4 * Real.log x) ^ (2 ^ kB) :=
          pow_le_pow_left₀ (by have := Real.log_nonneg (by exact_mod_cast hflR1 : (1 : ℝ) ≤ (⌊2 * R⌋₊ : ℝ)); linarith) hlogR _
  have hsum_q_tot : (∑ q ∈ Qset, ((q.divisors.card : ℝ) ^ (2 * B₀)) / (q.totient : ℝ)) ≤
      2 * (4 * Real.log x) ^ (2 ^ (2 * kB) + 1) := by
    have hceil2 : ⌈2 * B₀⌉₊ ≤ 2 * kB := by
      have : 2 * B₀ ≤ ((2 * kB : ℕ) : ℝ) := by push_cast; rw [hkB]; have := Nat.le_ceil B₀; linarith
      exact Nat.ceil_le.mpr this
    exact ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)).trans
      (sum_divisors_rpow_div_totient_le (B := 2 * B₀) (by linarith) hXq1)).trans
      (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀
        (by have := Real.log_nonneg (by exact_mod_cast hXq1 : (1 : ℝ) ≤ (X_q : ℝ)); linarith) hlogQ _).trans
        (pow_le_pow_right₀ (by linarith) (Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) hceil2) 1))) (by norm_num))
  obtain ⟨c₀, hc₀_nn, hc₀_le2, hbh0⟩ := SwitchSqrt.bumpHat_zero_real
  have hMbh : ‖(M : ℂ) * SwitchSqrt.bumpHat 0‖ ≤ 2 * M := by
    rw [hbh0, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hM_pos.le,
      Real.norm_of_nonneg (by linarith only [hc₀_nn])]
    nlinarith only [hc₀_le2, hM_pos]
  have hdiff3 : dispersionS2Main a Q R M N lam α - dispersionSMT a Q R M N lam α =
      ((M : ℂ) * SwitchSqrt.bumpHat 0) *
        ∑ q ∈ Qset, ((SwitchSqrt.bumpFun ((q : ℝ) / Q) : ℝ) : ℂ) *
          ∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset,
            (lam q r₁ * starRingEnd ℂ (lam q r₂) / ((((q * r₂).totient : ℕ) : ℂ) * ((q * r₁ : ℕ) : ℂ))) *
            (((1 - ((q * r₁ * r₂).totient : ℝ) / (((q * r₁).totient : ℝ) * (r₂ : ℝ)) : ℝ) : ℂ)) *
            ∑ n₁ ∈ (dyadicIoc N).filter (fun n₁ => Nat.Coprime n₁ (q * r₁)),
              ∑ n₂ ∈ (dyadicIoc N).filter (fun n₂ => Nat.Coprime n₂ (q * r₂)),
                α n₁ * starRingEnd ℂ (α n₂) := by
    unfold dispersionS2Main dispersionSMT
    rw [← mul_sub]; congr 1
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro q hq
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
    rw [← mul_sub]; congr 1
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro r₁ hr₁
    have hr₁1 : 1 ≤ r₁ := (Finset.mem_Icc.mp (dyadicIoc_subset_Icc_nonneg R (Finset.mem_filter.mp hr₁).1)).1
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro r₂ hr₂
    have hr₂1 : 1 ≤ r₂ := (Finset.mem_Icc.mp (dyadicIoc_subset_Icc_nonneg R (Finset.mem_filter.mp hr₂).1)).1
    rw [← sub_mul]; congr 1
    have hqt_ne : ((((q * r₁).totient : ℕ) : ℂ)) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (Nat.mul_pos hq1 hr₁1)).ne'
    have hqt2_ne : ((((q * r₂).totient : ℕ) : ℂ)) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (Nat.mul_pos hq1 hr₂1)).ne'
    have hq_ne : ((q : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
    have hr1_ne : ((r₁ : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : r₁ ≠ 0)
    have hr2_ne : ((r₂ : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : r₂ ≠ 0)
    push_cast; field_simp [hqt_ne, hqt2_ne, hq_ne, hr1_ne, hr2_ne]
  rw [hdiff3, norm_mul]
  have hsum3_bd : ‖∑ q ∈ Qset, ((SwitchSqrt.bumpFun ((q : ℝ) / Q) : ℝ) : ℂ) *
        ∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset,
          (lam q r₁ * starRingEnd ℂ (lam q r₂) / ((((q * r₂).totient : ℕ) : ℂ) * ((q * r₁ : ℕ) : ℂ))) *
          (((1 - ((q * r₁ * r₂).totient : ℝ) / (((q * r₁).totient : ℝ) * (r₂ : ℝ)) : ℝ) : ℂ)) *
          ∑ n₁ ∈ (dyadicIoc N).filter (fun n₁ => Nat.Coprime n₁ (q * r₁)),
            ∑ n₂ ∈ (dyadicIoc N).filter (fun n₂ => Nat.Coprime n₂ (q * r₂)),
              α n₁ * starRingEnd ℂ (α n₂)‖ ≤
      (2 / Q) * (8 * Real.log x / z0Param x) * (∑ n ∈ dyadicIoc N, ‖α n‖) ^ 2 *
        (∑ q ∈ Qset, ((q.divisors.card : ℝ) ^ (2 * B₀)) / (q.totient : ℝ)) *
        (∑ r₁ ∈ Rset, ((r₁.divisors.card : ℝ) ^ B₀) / (r₁ : ℝ)) *
        (∑ r₂ ∈ Rset, ((r₂.divisors.card : ℝ) ^ B₀) / (r₂.totient : ℝ)) := by
    have hfactor_out : (2 / Q) * (8 * Real.log x / z0Param x) * (∑ n ∈ dyadicIoc N, ‖α n‖) ^ 2 *
        (∑ q ∈ Qset, ((q.divisors.card : ℝ) ^ (2 * B₀)) / (q.totient : ℝ)) *
        (∑ r₁ ∈ Rset, ((r₁.divisors.card : ℝ) ^ B₀) / (r₁ : ℝ)) *
        (∑ r₂ ∈ Rset, ((r₂.divisors.card : ℝ) ^ B₀) / (r₂.totient : ℝ)) =
        ∑ q ∈ Qset, ∑ r₁ ∈ Rset, ∑ r₂ ∈ Rset,
          ((2 / Q) * (((q.divisors.card : ℝ) ^ (2 * B₀)) / (q.totient : ℝ)) *
          (((r₁.divisors.card : ℝ) ^ B₀) / (r₁ : ℝ)) *
          (((r₂.divisors.card : ℝ) ^ B₀) / (r₂.totient : ℝ))) *
          (8 * Real.log x / z0Param x) * (∑ n ∈ dyadicIoc N, ‖α n‖) ^ 2 := by
      have h3 := h5Dispersion_mul_three_sums Qset Rset Rset
        (fun q => ((q.divisors.card : ℝ) ^ (2 * B₀)) / (q.totient : ℝ))
        (fun r₁ => ((r₁.divisors.card : ℝ) ^ B₀) / (r₁ : ℝ))
        (fun r₂ => ((r₂.divisors.card : ℝ) ^ B₀) / (r₂.totient : ℝ))
        ((2 / Q) * (8 * Real.log x / z0Param x) * (∑ n ∈ dyadicIoc N, ‖α n‖) ^ 2)
      refine h3.trans ?_
      apply Finset.sum_congr rfl; intro _ _
      apply Finset.sum_congr rfl; intro _ _
      apply Finset.sum_congr rfl; intro _ _; ring
    rw [hfactor_out]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q hq => ?_)
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
    by_cases hbq : SwitchSqrt.bumpFun ((q : ℝ) / Q) = 0
    · rw [hbq, Complex.ofReal_zero, zero_mul, norm_zero]
      exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
    · have hqlo : Q / 2 < (q : ℝ) := (bumpFun_ne_zero_bounds hQ_pos hbq).1
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (SwitchSqrt.bumpFun_nonneg _)]
      refine (mul_le_of_le_one_left (norm_nonneg _) (SwitchSqrt.bumpFun_le_one _)).trans ?_
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r₁ hr₁ => ?_)
      have hr₁1 : 1 ≤ r₁ := (Finset.mem_Icc.mp (dyadicIoc_subset_Icc_nonneg R (Finset.mem_filter.mp hr₁).1)).1
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r₂ hr₂ => ?_)
      have hr₂I := Finset.mem_Icc.mp (dyadicIoc_subset_Icc_nonneg R (Finset.mem_filter.mp hr₂).1)
      have hr₂1 : 1 ≤ r₂ := hr₂I.1
      by_cases hlam2_0 : lam q r₂ = 0
      · rw [hlam2_0, map_zero, mul_zero, zero_div, zero_mul, zero_mul, norm_zero]; positivity
      · have hrough := hlam_r q r₂ hlam2_0
        have hrat_bd := totient_mul_ratio_close_of_rough (Nat.mul_pos hq1 hr₁1) hr₂1 hz0_ge1 hrough
        have hlog_r2 : 2 * Real.log (r₂ : ℝ) + 1 ≤ 8 * Real.log x := by
          have hr2_le : (r₂ : ℝ) ≤ (⌊2 * R⌋₊ : ℝ) := by exact_mod_cast hr₂I.2
          have h1 : Real.log (r₂ : ℝ) ≤ Real.log (⌊2 * R⌋₊ : ℝ) := Real.log_le_log (by exact_mod_cast hr₂1) hr2_le
          linarith only [h1, hlogR]
        have hnorm_rat : ‖(((1 - ((q * r₁ * r₂).totient : ℝ) / (((q * r₁).totient : ℝ) * (r₂ : ℝ)) : ℝ) : ℂ))‖ ≤
            8 * Real.log x / z0Param x := by
          rw [Complex.norm_real, Real.norm_of_nonneg hrat_bd.1]
          exact hrat_bd.2.trans (div_le_div_of_nonneg_right hlog_r2 hz0_pos.le)
        have hα_bd : ‖∑ n₁ ∈ (dyadicIoc N).filter (fun n₁ => Nat.Coprime n₁ (q * r₁)),
            ∑ n₂ ∈ (dyadicIoc N).filter (fun n₂ => Nat.Coprime n₂ (q * r₂)),
              α n₁ * starRingEnd ℂ (α n₂)‖ ≤ (∑ n ∈ dyadicIoc N, ‖α n‖) ^ 2 := by
          have h1 : ‖∑ n₁ ∈ (dyadicIoc N).filter (fun n₁ => Nat.Coprime n₁ (q * r₁)),
              ∑ n₂ ∈ (dyadicIoc N).filter (fun n₂ => Nat.Coprime n₂ (q * r₂)),
                α n₁ * starRingEnd ℂ (α n₂)‖ ≤ ∑ n₁ ∈ dyadicIoc N, ∑ n₂ ∈ dyadicIoc N, ‖α n₁‖ * ‖α n₂‖ :=
            (norm_sum_le _ _).trans ((Finset.sum_le_sum fun _ _ => (norm_sum_le _ _).trans
              ((Finset.sum_le_sum fun _ _ => by rw [norm_mul, starRingEnd_apply, norm_star]).trans
                (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)))).trans
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)))
          exact h1.trans_eq (by rw [sq, Finset.sum_mul]; apply Finset.sum_congr rfl; intro _ _; rw [Finset.mul_sum])
        have hcoef : ‖lam q r₁ * starRingEnd ℂ (lam q r₂) / ((((q * r₂).totient : ℕ) : ℂ) * ((q * r₁ : ℕ) : ℂ))‖ ≤
            (2 / Q) * (((q.divisors.card : ℝ) ^ (2 * B₀)) / (q.totient : ℝ)) *
            (((r₁.divisors.card : ℝ) ^ B₀) / (r₁ : ℝ)) * (((r₂.divisors.card : ℝ) ^ B₀) / (r₂.totient : ℝ)) := by
          rw [norm_div, norm_mul, norm_mul, starRingEnd_apply, norm_star, Complex.norm_natCast, Complex.norm_natCast]
          have hnum := h5Dispersion_norm_lam_mul_le hB₀ hlam hq1 hr₁1 hr₂1
          have hnum_nn : 0 ≤ (q.divisors.card : ℝ) ^ (2 * B₀) * (r₁.divisors.card : ℝ) ^ B₀ * (r₂.divisors.card : ℝ) ^ B₀ :=
            mul_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
              (Real.rpow_nonneg (Nat.cast_nonneg _) _)
          have htot : (q.totient : ℝ) * (r₂.totient : ℝ) ≤ ((q * r₂).totient : ℝ) := by
            exact_mod_cast ExceptionalModuli.totient_mul_ge q r₂
          have hqt_pos : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq1
          have hr2t_pos : (0 : ℝ) < (r₂.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hr₂1
          have hr1_pos : (0 : ℝ) < (r₁ : ℝ) := by exact_mod_cast hr₁1
          have hqr1R : ((q * r₁ : ℕ) : ℝ) = (q : ℝ) * (r₁ : ℝ) := by push_cast; rfl
          have hden_pos : 0 < ((q.totient : ℝ) * (r₂.totient : ℝ)) * ((Q / 2) * (r₁ : ℝ)) :=
            mul_pos (mul_pos hqt_pos hr2t_pos) (mul_pos (half_pos hQ_pos) hr1_pos)
          have hden : ((q.totient : ℝ) * (r₂.totient : ℝ)) * ((Q / 2) * (r₁ : ℝ)) ≤
              ((q * r₂).totient : ℝ) * ((q * r₁ : ℕ) : ℝ) := by
            rw [hqr1R]
            exact mul_le_mul htot (mul_le_mul_of_nonneg_right hqlo.le hr1_pos.le)
              (mul_nonneg (half_pos hQ_pos).le hr1_pos.le) (Nat.cast_nonneg _)
          refine (div_le_div₀ hnum_nn hnum hden_pos hden).trans_eq ?_
          ring
        have hcoef_nn : 0 ≤ (2 / Q) * (((q.divisors.card : ℝ) ^ (2 * B₀)) / (q.totient : ℝ)) *
            (((r₁.divisors.card : ℝ) ^ B₀) / (r₁ : ℝ)) * (((r₂.divisors.card : ℝ) ^ B₀) / (r₂.totient : ℝ)) :=
          mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg (by norm_num) hQ_pos.le)
            (div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _)))
            (div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _)))
            (div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _))
        rw [norm_mul, norm_mul]
        exact mul_le_mul (mul_le_mul hcoef hnorm_rat (norm_nonneg _) hcoef_nn) hα_bd (norm_nonneg _)
          (mul_nonneg hcoef_nn (div_nonneg (mul_nonneg (by norm_num) hlogx_pos.le) hz0_pos.le))
  have hprod3 := mul_le_mul hMbh (hsum3_bd.trans (mul_le_mul (mul_le_mul (mul_le_mul
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _) hsum_α 2) (by positivity))
    hsum_q_tot (Finset.sum_nonneg fun _ _ => by positivity) (by positivity))
    hsum_r1_div (Finset.sum_nonneg fun _ _ => by positivity) (by positivity))
    hsum_r2_tot (Finset.sum_nonneg fun _ _ => by positivity) (by positivity))) (norm_nonneg _) (by positivity)
  refine hprod3.trans ?_
  have hpow_le : (Real.log x) * ((4 * Real.log x) ^ (2 ^ kB)) ^ 2 * (4 * Real.log x) ^ (2 ^ (2 * kB) + 1) *
      (4 * Real.log x) ^ (2 ^ kB) * (4 * Real.log x) ^ (2 ^ kB + 1) ≤ (4 * Real.log x) ^ E_phi := by
    have h1 : Real.log x ≤ 4 * Real.log x := by linarith
    calc Real.log x * ((4 * Real.log x) ^ (2 ^ kB)) ^ 2 * (4 * Real.log x) ^ (2 ^ (2 * kB) + 1) *
            (4 * Real.log x) ^ (2 ^ kB) * (4 * Real.log x) ^ (2 ^ kB + 1)
        ≤ (4 * Real.log x) ^ 1 * ((4 * Real.log x) ^ (2 ^ kB)) ^ 2 * (4 * Real.log x) ^ (2 ^ (2 * kB) + 1) *
            (4 * Real.log x) ^ (2 ^ kB) * (4 * Real.log x) ^ (2 ^ kB + 1) := by
          rw [pow_one]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right h1 (by positivity)) (by positivity)) (by positivity)) (by positivity)
      _ = (4 * Real.log x) ^ (1 + 2 * 2 ^ kB + (2 ^ (2 * kB) + 1) + 2 ^ kB + (2 ^ kB + 1)) := by
          rw [← pow_mul, mul_comm (2 ^ kB) 2, ← pow_add, ← pow_add, ← pow_add, ← pow_add]
      _ ≤ (4 * Real.log x) ^ E_phi := pow_le_pow_right₀ (by linarith) (by rw [hEphi]; omega)
  have hlog_z0 : (Real.log x) ^ E_phi / z0Param x ≤ C_z0 / (Real.log x) ^ (2 * A) := by
    rw [div_le_div_iff₀ hz0_pos (Real.rpow_pos_of_pos hlogx_pos _)]
    calc (Real.log x) ^ E_phi * (Real.log x) ^ (2 * A)
        = (Real.log x) ^ ((E_phi : ℝ) + 2 * A) := by rw [← Real.rpow_natCast, ← Real.rpow_add hlogx_pos]
      _ ≤ (Real.log x) ^ A_z0 := Real.rpow_le_rpow_of_exponent_le hlogx_gt1.le hAz0_le
      _ ≤ C_z0 * z0Param x := hz0_dom x hx
  have hrew : 2 * M * ((2 / Q) * (8 * Real.log x / z0Param x) * (2 * N * (4 * Real.log x) ^ (2 ^ kB)) ^ 2 *
        (2 * (4 * Real.log x) ^ (2 ^ (2 * kB) + 1)) * (4 * Real.log x) ^ (2 ^ kB) *
        (2 * (4 * Real.log x) ^ (2 ^ kB + 1))) =
      512 * (M * N ^ 2 / (Q * z0Param x)) *
        (Real.log x * ((4 * Real.log x) ^ (2 ^ kB)) ^ 2 * (4 * Real.log x) ^ (2 ^ (2 * kB) + 1) *
          (4 * Real.log x) ^ (2 ^ kB) * (4 * Real.log x) ^ (2 ^ kB + 1)) := by ring
  rw [hrew]
  calc 512 * (M * N ^ 2 / (Q * z0Param x)) *
          (Real.log x * ((4 * Real.log x) ^ (2 ^ kB)) ^ 2 * (4 * Real.log x) ^ (2 ^ (2 * kB) + 1) *
            (4 * Real.log x) ^ (2 ^ kB) * (4 * Real.log x) ^ (2 ^ kB + 1))
      ≤ 512 * (M * N ^ 2 / (Q * z0Param x)) * (4 * Real.log x) ^ E_phi :=
        mul_le_mul_of_nonneg_left hpow_le (by positivity)
    _ = 512 * (4 : ℝ) ^ E_phi * (M * N ^ 2 / Q) * ((Real.log x) ^ E_phi / z0Param x) := by rw [mul_pow]; ring
    _ ≤ 512 * (4 : ℝ) ^ E_phi * (M * N ^ 2 / Q) * (C_z0 / (Real.log x) ^ (2 * A)) :=
        mul_le_mul_of_nonneg_left hlog_z0 (by positivity)
    _ ≤ 1024 * (4 : ℝ) ^ E_phi * C_z0 * M * N ^ 2 / (Q * (Real.log x) ^ (2 * A)) := by
        have hnn : 0 ≤ (4 : ℝ) ^ E_phi * C_z0 * M * N ^ 2 / (Q * (Real.log x) ^ (2 * A)) := by positivity
        have h1 : 512 * (4 : ℝ) ^ E_phi * (M * N ^ 2 / Q) * (C_z0 / (Real.log x) ^ (2 * A)) =
            512 * ((4 : ℝ) ^ E_phi * C_z0 * M * N ^ 2 / (Q * (Real.log x) ^ (2 * A))) := by ring
        have h2 : 1024 * (4 : ℝ) ^ E_phi * C_z0 * M * N ^ 2 / (Q * (Real.log x) ^ (2 * A)) =
            1024 * ((4 : ℝ) ^ E_phi * C_z0 * M * N ^ 2 / (Q * (Real.log x) ^ (2 * A))) := by ring
        rw [h1, h2]; linarith only [hnn]




theorem dispersion_sum2
    (a : ℤ) (δ A B₀ : ℝ) (hδ : 0 < δ) (hA : 0 < A) (hB₀ : 1 ≤ B₀) :
    ∃ C_d2 : ℝ, 0 < C_d2 ∧
      ∀ (x Q R M N : ℝ), 16 ≤ x → (10 : ℝ) ≤ x ^ δ →
        (1 : ℝ) / 2 ≤ Q → (1 : ℝ) / 2 ≤ R → 1 ≤ N → 1 ≤ M →
        Q ≤ x → R ≤ x → N ≤ x → M ≤ x →
        2 * (a.natAbs : ℝ) < M * N →
        ∀ (lam : ℕ → ℕ → ℂ) (α : ℕ → ℂ),
          LamDivisorBounded B₀ lam → LamRoughSupported (z0Param x) lam →
          DivisorBounded B₀ α →
          ‖dispersionS2 a Q R M N lam α - dispersionSMT a Q R M N lam α‖ ≤
            M * ‖dispersionE1 a Q R M N ⌊Q * R * x ^ δ / M⌋₊ lam α‖ +
              C_d2 * M * N ^ 2 / (Q * (Real.log x) ^ (2 * A)) := by
  obtain ⟨kB, hkB⟩ : ∃ k : ℕ, k = ⌈B₀⌉₊ := ⟨_, rfl⟩
  obtain ⟨E_d2, hEd2_def⟩ : ∃ E : ℕ, E = 2 ^ (2 * (6 * kB + 4)) + 2 ^ (2 * kB) + 2 ^ kB + 2 ^ kB + 16 := ⟨_, rfl⟩
  obtain ⟨E_phi, hEphi_def⟩ : ∃ E : ℕ, E = 2 ^ (2 * kB) + 2 ^ kB + 2 ^ kB + 2 ^ kB + 2 ^ kB + 8 := ⟨_, rfl⟩
  obtain ⟨K_dec, hKdec_def⟩ : ∃ K : ℕ, K = ⌈(10 : ℝ) / δ⌉₊ + 2 := ⟨_, rfl⟩
  have hKdec1 : 1 ≤ K_dec := by omega
  obtain ⟨C_p, hCp, hpois⟩ := disp_poisson_ap_bump_finset_any_pow K_dec hKdec1
  obtain ⟨A_z0, hAz0_def⟩ : ∃ Az : ℝ, Az = 2 * A + (max E_d2 E_phi : ℝ) + 4 := ⟨_, rfl⟩
  have hAz0_pos : 0 < A_z0 := by rw [hAz0_def]; positivity
  obtain ⟨C_z0, hCz0, hz0_dom⟩ := log_pow_le_z0Param hAz0_pos
  obtain ⟨A_xp, hAxp_def⟩ : ∃ Ax : ℝ, Ax = 2 * A + (E_phi : ℝ) + 4 := ⟨_, rfl⟩
  have hAxp_pos : 0 < A_xp := by rw [hAxp_def]; positivity
  obtain ⟨C_xp, hCxp, hxp_dom⟩ := log_pow_le_rpow hAxp_pos (show (0 : ℝ) < 1 by norm_num)
  obtain ⟨C_d2, hCd2_def⟩ : ∃ C : ℝ, C =
      (16384 * (2 : ℝ) ^ kB * (16 : ℝ) ^ E_d2) * C_z0 +
      (256 * C_p * (5 : ℝ) ^ K_dec * (4 : ℝ) ^ E_phi) * C_xp +
      (1024 * (4 : ℝ) ^ E_phi) * C_z0 := ⟨_, rfl⟩
  have hCd2_pos : 0 < C_d2 := by rw [hCd2_def]; positivity
  refine ⟨C_d2, hCd2_pos, ?_⟩
  intro x Q R M N hx hxd hQ hR hN hM hQx hRx hNx hMx hMN_a lam α hlam hlam_r hα
  have hQ_pos : 0 < Q := by linarith
  have hM_pos : 0 < M := by linarith
  have hlogx_gt1 : 1 < Real.log x := by
    have h1 : Real.exp 1 < 16 := by have := Real.exp_one_lt_d9; linarith
    simpa using Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le h1 hx)
  have hlogx_pos : 0 < Real.log x := by linarith
  have hz0_pos : 0 < z0Param x := by
    unfold z0Param
    have hll : 0 < Real.log (Real.log x) := Real.log_pos hlogx_gt1
    exact Real.rpow_pos_of_pos (by linarith) _
  have hstep1 : ‖dispersionS2 a Q R M N lam α - dispersionS2Drop a Q R M N lam α‖ ≤
      ((16384 * (2 : ℝ) ^ kB * (16 : ℝ) ^ E_d2) * C_z0) * M * N ^ 2 / (Q * (Real.log x) ^ (2 * A)) := by
    have hraw := dispersion2_drop_coprime hB₀ hkB hEd2_def hx hQ hR hN hM hQx hRx hNx hMx hMN_a hlam hlam_r hα
    have hlog_z0 : (Real.log x) ^ E_d2 / z0Param x ≤ C_z0 / (Real.log x) ^ (2 * A) := by
      rw [div_le_div_iff₀ hz0_pos (Real.rpow_pos_of_pos hlogx_pos _)]
      calc (Real.log x) ^ E_d2 * (Real.log x) ^ (2 * A)
          = (Real.log x) ^ ((E_d2 : ℝ) + 2 * A) := by rw [← Real.rpow_natCast, ← Real.rpow_add hlogx_pos]
        _ ≤ (Real.log x) ^ A_z0 := Real.rpow_le_rpow_of_exponent_le hlogx_gt1.le (by
            have hle : (E_d2 : ℝ) ≤ (max E_d2 E_phi : ℝ) := by exact_mod_cast le_max_left E_d2 E_phi
            linarith only [hAz0_def, hle])
        _ ≤ C_z0 * z0Param x := hz0_dom x hx
    calc ‖dispersionS2 a Q R M N lam α - dispersionS2Drop a Q R M N lam α‖
        ≤ (16384 * (2 : ℝ) ^ kB * (16 : ℝ) ^ E_d2) * (M * N ^ 2 / Q) * ((Real.log x) ^ E_d2 / z0Param x) := by
          refine hraw.trans_eq ?_; ring
      _ ≤ (16384 * (2 : ℝ) ^ kB * (16 : ℝ) ^ E_d2) * (M * N ^ 2 / Q) * (C_z0 / (Real.log x) ^ (2 * A)) :=
          mul_le_mul_of_nonneg_left hlog_z0 (by positivity)
      _ = _ := by ring
  have hstep2 := dispersion2_step2_poisson (a := a) hδ hB₀ hkB hEphi_def hKdec_def hCp hpois hAxp_def hCxp hxp_dom
    hx hxd hQ hR hN hM hQx hRx hNx hlam hα
  have hAz0_phi : (E_phi : ℝ) + 2 * A ≤ A_z0 := by
    have hle : (E_phi : ℝ) ≤ (max E_d2 E_phi : ℝ) := by exact_mod_cast le_max_right E_d2 E_phi
    linarith only [hAz0_def, hle]
  have hstep3 := dispersion2_step3_phi (a := a) hB₀ hkB hEphi_def hAz0_phi hCz0 hz0_dom
    hx hQ hR hN hM hQx hRx hNx hlam hlam_r hα
  have htri_all : ‖dispersionS2 a Q R M N lam α - dispersionSMT a Q R M N lam α‖ ≤
      ‖dispersionS2 a Q R M N lam α - dispersionS2Drop a Q R M N lam α‖ +
      ‖dispersionS2Drop a Q R M N lam α -
        (dispersionS2Main a Q R M N lam α + (M : ℂ) * dispersionE1 a Q R M N ⌊Q * R * x ^ δ / M⌋₊ lam α)‖ +
      ‖dispersionS2Main a Q R M N lam α - dispersionSMT a Q R M N lam α‖ +
      M * ‖dispersionE1 a Q R M N ⌊Q * R * x ^ δ / M⌋₊ lam α‖ := by
    have hsplit : dispersionS2 a Q R M N lam α - dispersionSMT a Q R M N lam α =
        ((dispersionS2 a Q R M N lam α - dispersionS2Drop a Q R M N lam α) +
         (dispersionS2Drop a Q R M N lam α -
           (dispersionS2Main a Q R M N lam α + (M : ℂ) * dispersionE1 a Q R M N ⌊Q * R * x ^ δ / M⌋₊ lam α))) +
        ((dispersionS2Main a Q R M N lam α - dispersionSMT a Q R M N lam α) +
          (M : ℂ) * dispersionE1 a Q R M N ⌊Q * R * x ^ δ / M⌋₊ lam α) := by ring
    rw [hsplit]
    have h1 := norm_add_le
      ((dispersionS2 a Q R M N lam α - dispersionS2Drop a Q R M N lam α) +
        (dispersionS2Drop a Q R M N lam α -
          (dispersionS2Main a Q R M N lam α + (M : ℂ) * dispersionE1 a Q R M N ⌊Q * R * x ^ δ / M⌋₊ lam α)))
      ((dispersionS2Main a Q R M N lam α - dispersionSMT a Q R M N lam α) +
        (M : ℂ) * dispersionE1 a Q R M N ⌊Q * R * x ^ δ / M⌋₊ lam α)
    have h2 := norm_add_le
      (dispersionS2 a Q R M N lam α - dispersionS2Drop a Q R M N lam α)
      (dispersionS2Drop a Q R M N lam α -
        (dispersionS2Main a Q R M N lam α + (M : ℂ) * dispersionE1 a Q R M N ⌊Q * R * x ^ δ / M⌋₊ lam α))
    have h3 := norm_add_le
      (dispersionS2Main a Q R M N lam α - dispersionSMT a Q R M N lam α)
      ((M : ℂ) * dispersionE1 a Q R M N ⌊Q * R * x ^ δ / M⌋₊ lam α)
    have h4 : ‖(M : ℂ) * dispersionE1 a Q R M N ⌊Q * R * x ^ δ / M⌋₊ lam α‖ =
        M * ‖dispersionE1 a Q R M N ⌊Q * R * x ^ δ / M⌋₊ lam α‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hM_pos.le]
    linarith only [h1, h2, h3, h4]
  have hsum_C : ((16384 * (2 : ℝ) ^ kB * (16 : ℝ) ^ E_d2) * C_z0) * M * N ^ 2 / (Q * (Real.log x) ^ (2 * A)) +
      ((256 * C_p * (5 : ℝ) ^ K_dec * (4 : ℝ) ^ E_phi) * C_xp) * M * N ^ 2 / (Q * (Real.log x) ^ (2 * A)) +
      ((1024 * (4 : ℝ) ^ E_phi) * C_z0) * M * N ^ 2 / (Q * (Real.log x) ^ (2 * A)) =
      C_d2 * M * N ^ 2 / (Q * (Real.log x) ^ (2 * A)) := by
    rw [hCd2_def]; ring
  linarith only [htri_all, hstep1, hstep2, hstep3, hsum_C]

end Dispersion2

end

end Conjectures.Goldbach.Maynard11over21

