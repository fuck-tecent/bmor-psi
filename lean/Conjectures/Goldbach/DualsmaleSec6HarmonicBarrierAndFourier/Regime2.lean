import Conjectures.Goldbach.DualsmaleChebyshevMarkovAndSqrtCounting.BasicCore
import Conjectures.Goldbach.DualsmaleSec6HarmonicBarrierAndFourier.Section5And6Deep
import Conjectures.Goldbach.DualsmaleSec6HarmonicBarrierAndFourier.Sec6Inner1
import Conjectures.Goldbach.DualsmaleSec6HarmonicBarrierAndFourier.Sec6Inner2
import Conjectures.Goldbach.DualsmaleSec6HarmonicBarrierAndFourier.SplitData

noncomputable section
namespace DualSmale.Sec6

open DualSmale DualSmale.Proofs Polynomial Complex Filter Metric Set Topology MeasureTheory
open scoped Topology BigOperators Interval Classical Polynomial

set_option maxHeartbeats 1600000 in
/-- Regime 2 (`1 ≤ k ≤ 10^15`): Proposition 6.1 finite-`d` inner logarithmic divergence contradicts
    the weak-failure bound `d * ‖I‖ ≤ 1`. -/
theorem sec6_regime2_small_k
    {d : ℕ} {c : Fin (d - 1) → ℂ} {A_d u₀ : ℂ}
    (S : Sec6SplitData d c A_d u₀) (hk1 : 1 ≤ S.k) (hk_le : S.k ≤ 10 ^ 15) : False := by
  classical
  set N : ℕ := S.N
  set k : ℕ := S.k
  have hN1 : 1 ≤ N := by have := S.hN_ge2; omega
  have hN2 : 2 ≤ N := S.hN_ge2
  have hN_big : (10 : ℝ) ^ 99 ≤ (N : ℝ) := by linarith [S.hN_ge, S.hd_big]
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_leR : (k : ℝ) ≤ (10 : ℝ) ^ 15 := by exact_mod_cast hk_le
  have hkN : k ≤ N := by
    have : (k : ℝ) ≤ (N : ℝ) := by linarith
    exact_mod_cast this
  let A₀ : ℝ := 3
  have hA₀ : (1 : ℝ) ≤ A₀ := by norm_num
  let a : ℝ := 1 / 1000
  have ha0 : (0 : ℝ) < a := by norm_num
  have ha_le : a ≤ 1 / (80 * A₀ ^ 2) := by dsimp [a, A₀]; norm_num
  let c₀ : ℝ := 1 / 2
  have hc₀ : (0 : ℝ) < c₀ := by norm_num
  set r : ℝ := (7 * Real.exp (8 * (10 : ℝ) ^ 16)) / (N : ℝ)
  have hr0 : 0 < r := by dsimp [r]; positivity
  have hexp8_ge : (10 : ℝ) ^ 128 ≤ Real.exp (8 * (10 : ℝ) ^ 16) := by
    have h1 : (10 : ℝ) ^ 16 ≤ Real.exp ((10 : ℝ) ^ 16) := by linarith [Real.add_one_le_exp ((10 : ℝ) ^ 16)]
    have h8 : Real.exp (8 * (10 : ℝ) ^ 16) = (Real.exp ((10 : ℝ) ^ 16)) ^ 8 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [h8]
    calc (10 : ℝ) ^ 128 = ((10 : ℝ) ^ 16) ^ 8 := by norm_num
      _ ≤ (Real.exp ((10 : ℝ) ^ 16)) ^ 8 := pow_le_pow_left₀ (by positivity) h1 8
  set T : ℝ := ∑ i : Fin k, ‖(S.x i)⁻¹‖
  have hT_nn : 0 ≤ T := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hT_le : T ≤ (10 : ℝ)⁻¹ ^ 110 * (N : ℝ) := by
    have hterm : ∀ i : Fin k, ‖(S.x i)⁻¹‖ ≤ (N : ℝ) / (7 * Real.exp (8 * (10 : ℝ) ^ 16)) := fun i => by
      rw [norm_inv]
      have h1 : r ≤ ‖S.x i‖ := S.hx_r i
      have h2 := inv_anti₀ hr0 h1
      have hrew : r⁻¹ = (N : ℝ) / (7 * Real.exp (8 * (10 : ℝ) ^ 16)) := by dsimp [r]; rw [inv_div]
      linarith
    have hsum : T ≤ (k : ℝ) * ((N : ℝ) / (7 * Real.exp (8 * (10 : ℝ) ^ 16))) := by
      calc T ≤ ∑ _i : Fin k, ((N : ℝ) / (7 * Real.exp (8 * (10 : ℝ) ^ 16))) := Finset.sum_le_sum (fun i _ => hterm i)
        _ = (k : ℝ) * ((N : ℝ) / (7 * Real.exp (8 * (10 : ℝ) ^ 16))) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hfrac : (k : ℝ) / (7 * Real.exp (8 * (10 : ℝ) ^ 16)) ≤ (10 : ℝ)⁻¹ ^ 110 := by
      rw [div_le_iff₀ (by positivity)]
      have h1 : (10 : ℝ) ^ 15 ≤ (10 : ℝ)⁻¹ ^ 110 * (7 * (10 : ℝ) ^ 128) := by norm_num
      exact le_trans hk_leR (le_trans h1 (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hexp8_ge (by norm_num)) (by positivity)))
    calc T ≤ (k : ℝ) * ((N : ℝ) / (7 * Real.exp (8 * (10 : ℝ) ^ 16))) := hsum
      _ = ((k : ℝ) / (7 * Real.exp (8 * (10 : ℝ) ^ 16))) * (N : ℝ) := by ring
      _ ≤ (10 : ℝ)⁻¹ ^ 110 * (N : ℝ) := mul_le_mul_of_nonneg_right hfrac hN_pos.le
  -- Helper: `Real.log (2 * N) ≤ 2 * Real.sqrt N` (via `log(u) ≤ u - 1` at `u = √(2 N)`):
  have hlog_2N : Real.log (2 * (N : ℝ)) ≤ 4 * Real.sqrt (N : ℝ) := by
    have hsq : 0 < Real.sqrt (2 * (N : ℝ)) := Real.sqrt_pos.mpr (by positivity)
    have h1 := Real.log_le_sub_one_of_pos hsq
    rw [Real.log_sqrt (by positivity)] at h1
    have h2 : Real.sqrt (2 * (N : ℝ)) ≤ 2 * Real.sqrt (N : ℝ) := by
      rw [Real.sqrt_mul (by norm_num)]
      have hsq2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      exact mul_le_mul_of_nonneg_right hsq2 (Real.sqrt_nonneg (N : ℝ))
    linarith
  have hsqrtN_ge : (10 : ℝ) ^ 49 ≤ Real.sqrt (N : ℝ) := by
    rw [Real.le_sqrt (by positivity) hN_pos.le]; norm_num at hN_big ⊢; linarith
  -- Verify `hN_large` for `prop_6_1_small_site_log_lower`:
  have hTN_half : 2 * T ≤ (N : ℝ) / 2 := by linarith
  have hN_large : Real.exp (-(4 * a * (N : ℝ))) ≤ 1 / 16 ∧
      (32 * A₀ ^ 2 + 16 * T) / (N : ℝ) ≤ 3 / 16 ∧
      4 * a * (N : ℝ) * (1 + 12 * a / r) ^ k * Real.exp (-(2 * a * (N : ℝ))) ≤ 1 / 8 := by
    refine ⟨?_, ?_, ?_⟩
    · rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      have h1 := Real.add_one_le_exp (4 * a * (N : ℝ))
      dsimp [a] at h1 ⊢; linarith
    · rw [div_le_iff₀ hN_pos]; dsimp [A₀]; linarith
    · have h12r : 1 + 12 * a / r ≤ 2 * (N : ℝ) := by
        have hr_ge : (1 : ℝ) / (N : ℝ) ≤ r := by
          dsimp [r]; exact div_le_div_of_nonneg_right (by linarith) hN_pos.le
        have hdiv : 12 * a / r ≤ 12 * a * (N : ℝ) := by
          rw [div_le_iff₀ hr0]
          have h1 : (1 : ℝ) ≤ (N : ℝ) * r := by rwa [div_le_iff₀ hN_pos, mul_comm] at hr_ge
          nlinarith only [h1, ha0]
        dsimp [a] at hdiv ⊢; linarith
      have h4aN : 4 * a * (N : ℝ) ≤ 2 * (N : ℝ) := by dsimp [a]; linarith
      have hprod_le : 4 * a * (N : ℝ) * (1 + 12 * a / r) ^ k ≤ (2 * (N : ℝ)) ^ (k + 1) := by
        rw [pow_succ']
        exact mul_le_mul h4aN (pow_le_pow_left₀ (by positivity) h12r k) (by positivity) (by positivity)
      have hexp_le : (2 * (N : ℝ)) ^ (k + 1) * Real.exp (-(2 * a * (N : ℝ))) ≤ Real.exp (-((N : ℝ) / 1000)) := by
        have hpos_lhs : 0 < (2 * (N : ℝ)) ^ (k + 1) * Real.exp (-(2 * a * (N : ℝ))) := by positivity
        rw [← Real.log_le_log_iff hpos_lhs (Real.exp_pos _),
          Real.log_mul (pow_ne_zero _ (by positivity)) (Real.exp_pos _).ne',
          Real.log_pow, Real.log_exp, Real.log_exp]
        have hk1R : ((k + 1 : ℕ) : ℝ) ≤ 2 * (10 : ℝ) ^ 15 := by push_cast; linarith
        have hterm1 : ((k + 1 : ℕ) : ℝ) * Real.log (2 * (N : ℝ)) ≤ 8 * (10 : ℝ) ^ 15 * Real.sqrt (N : ℝ) := by
          have hlog_nn : 0 ≤ Real.log (2 * (N : ℝ)) := Real.log_nonneg (by linarith)
          calc ((k + 1 : ℕ) : ℝ) * Real.log (2 * (N : ℝ))
              ≤ (2 * (10 : ℝ) ^ 15) * (4 * Real.sqrt (N : ℝ)) := mul_le_mul hk1R hlog_2N hlog_nn (by positivity)
            _ = 8 * (10 : ℝ) ^ 15 * Real.sqrt (N : ℝ) := by ring
        have hsqN : 8 * (10 : ℝ) ^ 15 * Real.sqrt (N : ℝ) ≤ (N : ℝ) / 1000 := by
          have hmul : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := Real.mul_self_sqrt hN_pos.le
          have h1 : (8 * (10 : ℝ) ^ 18) * Real.sqrt (N : ℝ) ≤ Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) :=
            mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
          linarith
        dsimp [a]; linarith
      have hexp8 : Real.exp (-((N : ℝ) / 1000)) ≤ 1 / 8 := by
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
        linarith [Real.add_one_le_exp ((N : ℝ) / 1000)]
      calc 4 * a * (N : ℝ) * (1 + 12 * a / r) ^ k * Real.exp (-(2 * a * (N : ℝ)))
          ≤ (2 * (N : ℝ)) ^ (k + 1) * Real.exp (-(2 * a * (N : ℝ))) :=
            mul_le_mul_of_nonneg_right hprod_le (Real.exp_pos _).le
        _ ≤ Real.exp (-((N : ℝ) / 1000)) := hexp_le
        _ ≤ 1 / 8 := hexp8
  -- Partition inner sites into `small := {‖x i‖ ≤ a}` and `nonsmall`:
  let small : Finset (Fin k) := Finset.univ.filter (fun i => ‖S.x i‖ ≤ a)
  have hsmall_log : ∀ i ∈ small,
      Real.log ((1 / 64 : ℝ) * (N : ℝ) * ‖S.x i‖) -
        ∑ l ∈ Finset.univ.erase i, Real.log (1 + ‖S.x i‖ / ‖S.x l‖) ≤
        (N : ℝ) * ‖S.x i‖ ^ 2 * ((1 + ((N : ℝ)⁻¹) * ∑ l : Fin N, ‖S.α l - 1‖ ^ 2) / 2 - (S.x i)⁻¹.re) := by
    intro i hi
    have hxi_sm : ‖S.x i‖ ≤ a := (Finset.mem_filter.mp hi).2
    have hG_bd : (N : ℝ) * ‖factoredAntideriv S.α S.x (S.x i)‖ ≤ a := (S.hG_inner_weak i).trans hxi_sm
    exact prop_6_1_small_site_log_lower hN1 hk1 hA₀ ha0 ha_le hr0 S.α S.hmean S.hα_bdd S.x S.hx_r
      hTN_half hN_large i hxi_sm hG_bd
  have hnonsmall_re : ∀ j ∉ small, (S.x j)⁻¹.re < 3 / 4 := by
    intro j hj
    have hxj_gt : a < ‖S.x j‖ := by
      have hnot : ¬ ‖S.x j‖ ≤ a := fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
      exact lt_of_not_ge hnot
    have hxj_hi : ‖S.x j‖ ≤ 1 / (1 + c₀) := by
      have h1 : (1 / (1 + c₀) : ℝ) = 2 / 3 := by dsimp [c₀]; norm_num
      rw [h1]; exact S.hx_hi j
    have hG_bd : (N : ℝ) * ‖factoredAntideriv S.α S.x (S.x j)‖ ≤ 1 / (1 + c₀) :=
      (S.hG_inner_weak j).trans hxj_hi
    have hbase := prop_6_1_nonsmall_re_lt_three_quarters hN1 hA₀ ha0 hc₀ S.α S.hmean S.hα_bdd
      (S.hv_le.trans (by norm_num)) S.x S.hx_ne j hxj_gt.le hxj_hi hG_bd
    refine hbase (by dsimp [a]; linarith) ?_
    -- Check the 3 tiny error terms `< c₀ / (2 * (1 + c₀)) = 1 / 6`:
    have ht1 : min (1 / (4 * A₀)) (1 / 16 : ℝ) = 1 / 16 := by dsimp [A₀]; norm_num
    rw [ht1]
    have hterm1 : Real.exp (-(3 / 4 * a ^ 2 * (1 / 16) * (N : ℝ))) ≤ 1 / 100 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      have h1 := Real.add_one_le_exp (3 / 4 * a ^ 2 * (1 / 16) * (N : ℝ))
      dsimp [a] at h1 ⊢; linarith
    have hterm2 : (640 / a ^ 6 + 64 * T / a ^ 4) / (N : ℝ) ≤ 1 / 100 := by
      rw [div_le_iff₀ hN_pos]
      have h1 : 640 / a ^ 6 ≤ (1 / 200 : ℝ) * (N : ℝ) := by
        have ha6 : 640 / a ^ 6 = 640 * (10 : ℝ) ^ 18 := by dsimp [a]; norm_num
        rw [ha6]
        have hc : 640 * (10 : ℝ) ^ 18 ≤ (1 / 200 : ℝ) * (10 : ℝ) ^ 99 := by norm_num
        exact le_trans hc (mul_le_mul_of_nonneg_left hN_big (by norm_num))
      have h2 : 64 * T / a ^ 4 ≤ (1 / 200 : ℝ) * (N : ℝ) := by
        have ha4 : 64 * T / a ^ 4 = (64 * (10 : ℝ) ^ 12) * T := by dsimp [a]; ring
        rw [ha4]
        have hc : (64 * (10 : ℝ) ^ 12) * (10 : ℝ)⁻¹ ^ 110 ≤ 1 / 200 := by norm_num
        calc (64 * (10 : ℝ) ^ 12) * T
            ≤ (64 * (10 : ℝ) ^ 12) * ((10 : ℝ)⁻¹ ^ 110 * (N : ℝ)) :=
              mul_le_mul_of_nonneg_left hT_le (by positivity)
          _ = ((64 * (10 : ℝ) ^ 12) * (10 : ℝ)⁻¹ ^ 110) * (N : ℝ) := by ring
          _ ≤ (1 / 200 : ℝ) * (N : ℝ) := mul_le_mul_of_nonneg_right hc hN_pos.le
      linarith only [h1, h2]
    have hterm3 : (N : ℝ) * Real.exp (-(a ^ 2 / 8 * (1 / 16) * (N : ℝ) / 2)) ≤ 1 / 100 := by
      set u : ℝ := a ^ 2 / 8 * (1 / 16) * (N : ℝ) / 2
      have hu_pos : 0 < u := by dsimp [u, a]; positivity
      have hsq_exp : u ^ 2 / 2 ≤ Real.exp u := by
        have hsum := Real.sum_le_exp_of_nonneg hu_pos.le 3
        have hmem : 2 ∈ Finset.range 3 := Finset.mem_range.mpr (by norm_num)
        have h2 := Finset.single_le_sum (f := fun m : ℕ => u ^ m / (m.factorial : ℝ)) (fun _ _ => by positivity) hmem
        have hf : ((Nat.factorial 2 : ℕ) : ℝ) = 2 := by norm_num [Nat.factorial]
        rw [hf] at h2; linarith
      have hexp_inv : Real.exp (-u) ≤ 2 / u ^ 2 := by
        rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (Real.exp_pos _) (sq_pos_of_pos hu_pos)]; linarith
      calc (N : ℝ) * Real.exp (-u) ≤ (N : ℝ) * (2 / u ^ 2) := mul_le_mul_of_nonneg_left hexp_inv hN_pos.le
        _ ≤ 1 / 100 := by
            rw [mul_div_assoc', div_le_iff₀ (sq_pos_of_pos hu_pos)]
            have hu_eq : u = (N : ℝ) / 256000000 := by dsimp [u, a]; ring
            rw [hu_eq]
            have hN_sq : (10 : ℝ) ^ 99 * (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith only [hN_big, hN_pos]
            nlinarith only [hN_sq, hN_pos]
    dsimp [c₀]; linarith
  -- Apply `prop_6_1_inner_real_gain_algebra`!
  set v : ℝ := ((N : ℝ)⁻¹) * ∑ l : Fin N, ‖S.α l - 1‖ ^ 2
  have hv_nn : 0 ≤ v := mul_nonneg (inv_nonneg.mpr hN_pos.le) (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  set V : ℝ := ∑ i ∈ small, ‖(S.x i)⁻¹‖ ^ 2
  have hV_nn : 0 ≤ V := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hgain := prop_6_1_inner_real_gain_algebra k N hk1 hN1 a (1 / 64) r v ha0 (by norm_num) hr0
    (S.hv_le.trans (by norm_num)) S.x S.hx_r small
    (fun i hi => (Finset.mem_filter.mp hi).2)
    (fun j hj => lt_of_not_ge (fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)))
    hsmall_log hnonsmall_re
  -- Bound `T² ≤ k * (V + k / a²)` via Cauchy-Schwarz!
  have hT2 : T ^ 2 ≤ (k : ℝ) * (V + (k : ℝ) / a ^ 2) := by
    have hcs : T ^ 2 ≤ (k : ℝ) * ∑ i : Fin k, ‖(S.x i)⁻¹‖ ^ 2 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin k))
        (fun _ => (1 : ℝ)) (fun i => ‖(S.x i)⁻¹‖)
      simpa [T, Finset.card_univ, Fintype.card_fin] using h
    have hsplit : ∑ i : Fin k, ‖(S.x i)⁻¹‖ ^ 2 =
        V + ∑ i ∈ Finset.univ \ small, ‖(S.x i)⁻¹‖ ^ 2 := by
      have h1 := (Finset.sum_sdiff (Finset.subset_univ small) (f := fun i : Fin k => ‖(S.x i)⁻¹‖ ^ 2)).symm
      rw [add_comm] at h1; exact h1
    have hnon : ∑ i ∈ Finset.univ \ small, ‖(S.x i)⁻¹‖ ^ 2 ≤ (k : ℝ) / a ^ 2 := by
      have hterm : ∀ i ∈ Finset.univ \ small, ‖(S.x i)⁻¹‖ ^ 2 ≤ 1 / a ^ 2 := fun i hi => by
        have hnot : i ∉ small := (Finset.mem_sdiff.mp hi).2
        have hgt : a < ‖S.x i‖ := lt_of_not_ge (fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩))
        rw [norm_inv, inv_pow, one_div]
        exact inv_anti₀ (sq_pos_of_pos ha0) (pow_le_pow_left₀ ha0.le hgt.le 2)
      calc ∑ i ∈ Finset.univ \ small, ‖(S.x i)⁻¹‖ ^ 2
          ≤ ∑ _i ∈ Finset.univ \ small, (1 / a ^ 2) := Finset.sum_le_sum hterm
        _ = ((Finset.univ \ small).card : ℝ) * (1 / a ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (k : ℝ) * (1 / a ^ 2) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            have hc : (Finset.univ \ small).card ≤ k :=
              (Finset.card_le_card (Finset.subset_univ _)).trans_eq (by simp)
            exact_mod_cast hc
        _ = (k : ℝ) / a ^ 2 := by ring
    nlinarith only [hcs, hsplit, hnon, hk_pos]
  -- Pick outer index `j` with `1 ≤ (α j).re` and apply `prop_6_1_beta_series_secant_lower`!
  obtain ⟨j, hj_re⟩ := exists_outer_re_ge_one hN1 S.α S.hmean
  have hαj_ge1 : 1 ≤ ‖S.α j‖ := hj_re.trans (Complex.re_le_norm _)
  have hsec := prop_6_1_beta_series_secant_lower hN2 hk1 hkN hA₀ S.α S.hmean S.hα_bdd
    (S.hv_le.trans (by norm_num)) j hj_re S.x S.hx_ne (fun i => (S.hx_hi i).trans (by norm_num))
    (by dsimp [A₀]; linarith)
  have hweak_j := S.hG_outer_weak j
  -- Evaluate `log((1/64) N r) - k ≥ 7 * 10^16 ≥ 16 * k`!
  have hlog_Nr : 7 * (10 : ℝ) ^ 16 ≤ Real.log ((1 / 64 : ℝ) * (N : ℝ) * r) - (k : ℝ) := by
    have hNr : (1 / 64 : ℝ) * (N : ℝ) * r = (7 / 64 : ℝ) * Real.exp (8 * (10 : ℝ) ^ 16) := by
      dsimp [r]; field_simp [hN_pos.ne']
    rw [hNr, Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
    have hlog764 : -(10 : ℝ) ≤ Real.log (7 / 64 : ℝ) := by
      rw [← Real.log_exp (-10)]
      apply Real.log_le_log (Real.exp_pos _)
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      linarith [Real.add_one_le_exp (10 : ℝ)]
    linarith
  have h16k_le : 16 * (k : ℝ) ≤ Real.log ((1 / 64 : ℝ) * (N : ℝ) * r) - (k : ℝ) := by linarith
  -- Lower bound the bracket inside `prop_6_1_beta_series_secant_lower` by `1 + (k / 8) / N`:
  have hbracket : 1 + ((k : ℝ) / 8) / (N : ℝ) ≤
      1 + ((k : ℝ) - ∑ i : Fin k, (S.x i)⁻¹.re) / (N : ℝ) - 16 * T ^ 2 / (N : ℝ) ^ 2 := by
    have h1 : 16 * T ^ 2 / (N : ℝ) ^ 2 ≤
        (16 * (k : ℝ) * V) / (N : ℝ) ^ 2 + (16 * (k : ℝ) ^ 2 / a ^ 2) / (N : ℝ) ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left hT2 (by norm_num : (0 : ℝ) ≤ 16)
      have hd := div_le_div_of_nonneg_right hm (sq_nonneg (N : ℝ))
      exact hd.trans_eq (by ring)
    have h2 : (16 * (k : ℝ) * V) / (N : ℝ) ^ 2 ≤
        (V / (N : ℝ)) * (Real.log ((1 / 64 : ℝ) * (N : ℝ) * r) - (k : ℝ)) / (N : ℝ) := by
      have hm := mul_le_mul_of_nonneg_right h16k_le hV_nn
      have hd := div_le_div_of_nonneg_right hm (sq_nonneg (N : ℝ))
      have hrew : (V / (N : ℝ)) * (Real.log ((1 / 64 : ℝ) * (N : ℝ) * r) - (k : ℝ)) / (N : ℝ) =
          (Real.log ((1 / 64 : ℝ) * (N : ℝ) * r) - (k : ℝ)) * V / (N : ℝ) ^ 2 := by ring
      rw [hrew]; exact hd
    have h3 : (16 * (k : ℝ) ^ 2 / a ^ 2) / (N : ℝ) ^ 2 ≤ ((k : ℝ) / 8) / (N : ℝ) := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hN_pos) hN_pos]
      have ha2 : (16 * (k : ℝ) ^ 2 / a ^ 2) = 16000000 * (k : ℝ) ^ 2 := by dsimp [a]; ring
      rw [ha2]
      have hkN_small : 16000000 * (k : ℝ) ≤ (N : ℝ) / 8 := by
        have hc : 16000000 * (10 : ℝ) ^ 15 ≤ (10 : ℝ) ^ 99 / 8 := by norm_num
        calc 16000000 * (k : ℝ) ≤ 16000000 * (10 : ℝ) ^ 15 := mul_le_mul_of_nonneg_left hk_leR (by norm_num)
          _ ≤ (10 : ℝ) ^ 99 / 8 := hc
          _ ≤ (N : ℝ) / 8 := div_le_div_of_nonneg_right hN_big (by norm_num)
      calc 16000000 * (k : ℝ) ^ 2 * (N : ℝ)
          = (16000000 * (k : ℝ)) * ((k : ℝ) * (N : ℝ)) := by ring
        _ ≤ ((N : ℝ) / 8) * ((k : ℝ) * (N : ℝ)) := mul_le_mul_of_nonneg_right hkN_small (mul_nonneg hk_pos.le hN_pos.le)
        _ = (k : ℝ) / 8 * (N : ℝ) ^ 2 := by ring
    have h4 : ((k : ℝ) / 4) / (N : ℝ) + (V / (N : ℝ)) * (Real.log ((1 / 64 : ℝ) * (N : ℝ) * r) - (k : ℝ)) / (N : ℝ) ≤
        ((k : ℝ) - ∑ i : Fin k, (S.x i)⁻¹.re) / (N : ℝ) := by
      have hd := div_le_div_of_nonneg_right hgain hN_pos.le
      rwa [add_div] at hd
    have hdiv : ((k : ℝ) / 4) / (N : ℝ) = 2 * (((k : ℝ) / 8) / (N : ℝ)) := by ring
    linarith only [h1, h2, h3, h4, hdiv]
  -- Bound `C_v * v / N ≤ (1 / 32) / N` and `3 * A₀ * N * exp(-(1 / (4 A₀²)) * N) ≤ (1 / 32) / N`:
  set cdec : ℝ := 1 / (16 * A₀ ^ 2)
  set C_v : ℝ := 3 * ((16 / 3 : ℝ) * Real.exp A₀ / cdec ^ 3 + Real.exp (2 * A₀) * (24 * 256 / cdec ^ 4))
  have hCv_le : C_v ≤ (10 : ℝ) ^ 17 := by
    have he1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    have he3 : Real.exp A₀ ≤ 27 := by
      dsimp [A₀]; rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      calc (Real.exp 1) ^ 3 ≤ 3 ^ 3 := pow_le_pow_left₀ (Real.exp_pos _).le he1 3
        _ = 27 := by norm_num
    have he6 : Real.exp (2 * A₀) ≤ 729 := by
      dsimp [A₀]; rw [show 2 * (3 : ℝ) = ((6 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      calc (Real.exp 1) ^ 6 ≤ 3 ^ 6 := pow_le_pow_left₀ (Real.exp_pos _).le he1 6
        _ = 729 := by norm_num
    dsimp [C_v, cdec, A₀] at he3 he6 ⊢
    norm_num at he3 he6 ⊢; linarith
  have hCv_v : C_v * v / (N : ℝ) ≤ (1 / 32 : ℝ) / (N : ℝ) := by
    apply div_le_div_of_nonneg_right _ hN_pos.le
    have hv19 : v ≤ (10 : ℝ)⁻¹ ^ 19 := S.hv_le
    have hCv_nn : 0 ≤ C_v := by dsimp [C_v, cdec, A₀]; positivity
    have h1 := mul_le_mul hCv_le hv19 hv_nn (by positivity)
    norm_num at h1 ⊢; linarith
  have hexp_tail : 3 * A₀ * (N : ℝ) * Real.exp (-(1 / (4 * A₀ ^ 2)) * (N : ℝ)) ≤ (1 / 32 : ℝ) / (N : ℝ) := by
    set u : ℝ := (1 / (4 * A₀ ^ 2)) * (N : ℝ)
    have hu_pos : 0 < u := by dsimp [u, A₀]; positivity
    have hcube : u ^ 3 / 6 ≤ Real.exp u := by
      have hsum := Real.sum_le_exp_of_nonneg hu_pos.le 4
      have hmem : 3 ∈ Finset.range 4 := Finset.mem_range.mpr (by norm_num)
      have h3 := Finset.single_le_sum (f := fun m : ℕ => u ^ m / (m.factorial : ℝ)) (fun _ _ => by positivity) hmem
      have hf : ((Nat.factorial 3 : ℕ) : ℝ) = 6 := by norm_num [Nat.factorial]
      rw [hf] at h3; linarith
    have hexp_inv : Real.exp (-u) ≤ 6 / u ^ 3 := by
      rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (Real.exp_pos _) (pow_pos hu_pos 3)]; linarith
    have hrew : -(1 / (4 * A₀ ^ 2)) * (N : ℝ) = -u := by dsimp [u]; ring
    rw [hrew]
    calc 3 * A₀ * (N : ℝ) * Real.exp (-u)
        ≤ 3 * A₀ * (N : ℝ) * (6 / u ^ 3) := mul_le_mul_of_nonneg_left hexp_inv (by dsimp [A₀]; positivity)
      _ ≤ (1 / 32 : ℝ) / (N : ℝ) := by
          have hu_eq : u = (N : ℝ) / 36 := by dsimp [u, A₀]; ring
          rw [hu_eq, mul_div_assoc', div_le_div_iff₀ (pow_pos (by linarith only [hN_pos] : 0 < (N : ℝ) / 36) 3) hN_pos]
          have hN_sq : (10 : ℝ) ^ 99 * (N : ℝ) ^ 2 ≤ (N : ℝ) ^ 3 := by
            have : (N : ℝ) ^ 3 = (N : ℝ) * (N : ℝ) ^ 2 := by ring
            rw [this]; exact mul_le_mul_of_nonneg_right hN_big (sq_nonneg _)
          have hbig : 3 * A₀ * (N : ℝ) * 6 * (N : ℝ) ≤ (1 / 32 : ℝ) * ((N : ℝ) / 36) ^ 3 := by
            dsimp [A₀]
            have hcoef : (3 * (3 : ℝ) * 6) ≤ (1 / 32 : ℝ) / 36 ^ 3 * (10 : ℝ) ^ 99 := by norm_num
            calc 3 * (3 : ℝ) * (N : ℝ) * 6 * (N : ℝ)
                = (3 * (3 : ℝ) * 6) * (N : ℝ) ^ 2 := by ring
              _ ≤ ((1 / 32 : ℝ) / 36 ^ 3 * (10 : ℝ) ^ 99) * (N : ℝ) ^ 2 :=
                  mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
              _ = ((1 / 32 : ℝ) / 36 ^ 3) * ((10 : ℝ) ^ 99 * (N : ℝ) ^ 2) := by ring
              _ ≤ ((1 / 32 : ℝ) / 36 ^ 3) * (N : ℝ) ^ 3 := mul_le_mul_of_nonneg_left hN_sq (by norm_num)
              _ = (1 / 32 : ℝ) * ((N : ℝ) / 36) ^ 3 := by ring
          exact hbig
  have hα_mul : 1 + ((k : ℝ) / 8) / (N : ℝ) ≤
      ‖S.α j‖ * (1 + ((k : ℝ) - ∑ i : Fin k, (S.x i)⁻¹.re) / (N : ℝ) - 16 * T ^ 2 / (N : ℝ) ^ 2) := by
    have hpos_br : 0 ≤ 1 + ((k : ℝ) / 8) / (N : ℝ) := by positivity
    exact (le_mul_of_one_le_left hpos_br hαj_ge1).trans
      (mul_le_mul_of_nonneg_left hbracket (norm_nonneg _))
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  have hfinal : 1 + (1 / 16 : ℝ) / (N : ℝ) ≤ 1 := by
    have hdiv_ge : (1 / 8 : ℝ) / (N : ℝ) ≤ ((k : ℝ) / 8) / (N : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) hN_pos.le
    dsimp [C_v, cdec, v, T] at hCv_v hsec hα_mul
    have hweak_j' : ((N + k + 1 : ℕ) : ℝ) *
        ‖∫ t in (0 : ℝ)..1, outerProd S.α ((t : ℂ) * (S.α j)⁻¹) * innerProd S.x ((t : ℂ) * (S.α j)⁻¹)‖ ≤ 1 := hweak_j
    have h18 : (1 / 8 : ℝ) / (N : ℝ) - (1 / 32 : ℝ) / (N : ℝ) - (1 / 32 : ℝ) / (N : ℝ) = (1 / 16 : ℝ) / (N : ℝ) := by ring
    linarith only [hα_mul, hsec, hweak_j', hCv_v, hexp_tail, hdiv_ge, h18]
  have hpos_err : 0 < (1 / 16 : ℝ) / (N : ℝ) := by positivity
  linarith

end DualSmale.Sec6
end
