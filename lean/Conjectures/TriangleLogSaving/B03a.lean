import Mathlib

namespace Conjectures.TriangleLogSaving.B03aAux

lemma log_two_gt_half : (1 / 2 : ℝ) < Real.log 2 := by
  have h := Real.log_two_gt_d9
  linarith

lemma logb_two_le_self {t : ℝ} (ht : 0 < t) : Real.logb 2 t ≤ t := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [Real.logb, div_le_iff₀ hlog2]
  have hy : 0 ≤ t * Real.log 2 := mul_nonneg ht.le hlog2.le
  have hexp := Real.sum_le_exp_of_nonneg hy 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
    pow_zero, pow_one, div_one, zero_add] at hexp
  have h2 : (1 / 2 : ℝ) * t ≤ t * Real.log 2 := by
    have := log_two_gt_half
    nlinarith
  have ht_le : t ≤ Real.exp (t * Real.log 2) := by
    nlinarith [sq_nonneg (t - 2), sq_nonneg (t * Real.log 2 - t / 2)]
  calc Real.log t ≤ Real.log (Real.exp (t * Real.log 2)) :=
        Real.log_le_log ht ht_le
    _ = t * Real.log 2 := Real.log_exp _

lemma rpow_inv_ge_two_iff {x : ℝ} {k : ℕ} (hx : 0 < x) (hk : 1 ≤ k) :
    (2 : ℝ) ≤ x ^ (1 / (k : ℝ)) ↔ (2 : ℝ) ^ k ≤ x := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
  have hpow : (x ^ (1 / (k : ℝ))) ^ (k : ℝ) = x := by
    rw [← Real.rpow_mul hx.le, one_div_mul_cancel hk_pos.ne', Real.rpow_one]
  constructor
  · intro h
    have := Real.rpow_le_rpow (by norm_num) h hk_pos.le
    rw [hpow, Real.rpow_natCast] at this
    exact this
  · intro h
    have h' : (2 : ℝ) ^ (k : ℝ) ≤ (x ^ (1 / (k : ℝ))) ^ (k : ℝ) := by
      rw [hpow, Real.rpow_natCast]
      exact h
    exact (Real.rpow_le_rpow_iff (by norm_num) (Real.rpow_nonneg hx.le _) hk_pos).mp h'

lemma le_floor_logb_iff {x : ℝ} {k : ℕ} (hx : 2 ≤ x) :
    k ≤ ⌊Real.logb 2 x⌋₊ ↔ (2 : ℝ) ^ k ≤ x := by
  have hxpos : 0 < x := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogb_nn : 0 ≤ Real.logb 2 x :=
    Real.logb_nonneg (by norm_num) (by linarith)
  rw [Nat.le_floor_iff hlogb_nn, Real.logb, le_div_iff₀ hlog2]
  constructor
  · intro h
    have hexp := Real.exp_le_exp.mpr h
    rw [Real.exp_log hxpos] at hexp
    have h2 : Real.exp ((k : ℝ) * Real.log 2) = (2 : ℝ) ^ k := by
      rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast]
    rwa [h2] at hexp
  · intro h
    have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ k) h
    rwa [Real.log_pow] at hlog

lemma moebius_ge_neg_one (k : ℕ) : (-1 : ℤ) ≤ ArithmeticFunction.moebius k := by
  by_cases hsf : Squarefree k
  · rw [ArithmeticFunction.moebius_apply_of_squarefree hsf]
    rcases neg_one_pow_eq_or ℤ (ArithmeticFunction.cardFactors k) with h1 | h2 <;> linarith
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf]
    norm_num

lemma moebius_four : ArithmeticFunction.moebius 4 = 0 := by
  have h : ¬ Squarefree (4 : ℕ) := by
    intro hsf
    have := hsf 2 (by norm_num)
    norm_num at this
  exact ArithmeticFunction.moebius_eq_zero_of_not_squarefree h

lemma intervalIntegrable_finset_sum {ι : Type*} (s : Finset ι) (g : ι → ℝ → ℝ) (a b : ℝ)
    (hg : ∀ i ∈ s, IntervalIntegrable (g i) MeasureTheory.volume a b) :
    IntervalIntegrable (fun u => ∑ i ∈ s, g i u) MeasureTheory.volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | insert i s hi ih =>
    have h1 := hg i (Finset.mem_insert_self i s)
    have h2 := ih fun j hj => hg j (Finset.mem_insert_of_mem hj)
    have hadd := h1.add h2
    exact hadd.congr fun u _ => by simp [Finset.sum_insert hi]

lemma integral_finset_sum_interval {ι : Type*} (s : Finset ι) (g : ι → ℝ → ℝ) (a b : ℝ)
    (hg : ∀ i ∈ s, IntervalIntegrable (g i) MeasureTheory.volume a b) :
    (∫ u in a..b, ∑ i ∈ s, g i u) = ∑ i ∈ s, ∫ u in a..b, g i u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have h1 := hg i (Finset.mem_insert_self i s)
    have h2 := intervalIntegrable_finset_sum s g a b fun j hj => hg j (Finset.mem_insert_of_mem hj)
    have heq : (∫ u in a..b, ∑ j ∈ insert i s, g j u) =
        ∫ u in a..b, (g i u + ∑ j ∈ s, g j u) := by
      refine intervalIntegral.integral_congr fun u _ => by simp [Finset.sum_insert hi]
    rw [heq, intervalIntegral.integral_add h1 h2, Finset.sum_insert hi,
        ih fun j hj => hg j (Finset.mem_insert_of_mem hj)]

lemma continuousOn_finset_sum_set {ι : Type*} (s : Finset ι) (g : ι → ℝ → ℝ) (S : Set ℝ)
    (hg : ∀ i ∈ s, ContinuousOn (g i) S) :
    ContinuousOn (fun u => ∑ i ∈ s, g i u) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert i s hi ih =>
    have h1 := hg i (Finset.mem_insert_self i s)
    have h2 := ih fun j hj => hg j (Finset.mem_insert_of_mem hj)
    exact (h1.add h2).congr fun u _ => by simp [Finset.sum_insert hi]

lemma neg_tail_bound {u : ℝ} (hu : 2 ≤ u) (N : ℕ) :
    (∑ k ∈ Finset.Icc 2 N,
      if (2 : ℝ) ^ k ≤ u ∧ ArithmeticFunction.moebius k < 0 then
        (1 / (k : ℝ)) * u ^ (1 / (k : ℝ) - 1)
      else 0) ≤ 4 / 15 := by
  have hu_pos : 0 < u := by linarith
  have hu_ge1 : 1 ≤ u := by linarith
  by_cases h4 : u < 4
  · have hzero : ∀ k ∈ Finset.Icc 2 N,
        (if (2 : ℝ) ^ k ≤ u ∧ ArithmeticFunction.moebius k < 0 then
          (1 / (k : ℝ)) * u ^ (1 / (k : ℝ) - 1)
        else 0) = 0 := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      have h2k : (4 : ℝ) ≤ (2 : ℝ) ^ k := by
        calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
          _ ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk.1
      have hnot : ¬ ((2 : ℝ) ^ k ≤ u ∧ ArithmeticFunction.moebius k < 0) := by
        intro hc; linarith
      simp [hnot]
    rw [Finset.sum_eq_zero hzero]; norm_num
  have h4ge : 4 ≤ u := le_of_not_gt h4
  by_cases h8 : u < 8
  · have hsub : ∀ k ∈ Finset.Icc 2 N,
        (if (2 : ℝ) ^ k ≤ u ∧ ArithmeticFunction.moebius k < 0 then
          (1 / (k : ℝ)) * u ^ (1 / (k : ℝ) - 1)
        else 0) ≤
        if k = 2 then (1 / 4 : ℝ) else 0 := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      by_cases hk2 : k = 2
      · subst hk2
        simp only [ite_true]
        split_ifs
        · have hle : u ^ (1 / (2 : ℝ) - 1) ≤ (1 / 2 : ℝ) := by
            have h1 : u ^ (-(1 / 2 : ℝ)) ≤ (4 : ℝ) ^ (-(1 / 2 : ℝ)) :=
              Real.rpow_le_rpow_of_nonpos (by norm_num) h4ge (by norm_num)
            have h2 : (4 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 2 := by
              rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
                ← Real.rpow_mul (by norm_num)]
              norm_num
            have heq : (1 / (2 : ℝ) - 1 : ℝ) = -(1 / 2 : ℝ) := by norm_num
            rw [heq]; linarith
          push_cast
          linarith
        · norm_num
      · simp only [hk2, ite_false]
        have hk3 : 3 ≤ k := by omega
        have h2k : (8 : ℝ) ≤ (2 : ℝ) ^ k := by
          calc (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
            _ ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk3
        have hnot : ¬ ((2 : ℝ) ^ k ≤ u ∧ ArithmeticFunction.moebius k < 0) := by
          intro hc; linarith
        simp [hnot]
    calc (∑ k ∈ Finset.Icc 2 N, _) ≤ ∑ k ∈ Finset.Icc 2 N, (if k = 2 then (1 / 4 : ℝ) else 0) :=
          Finset.sum_le_sum hsub
      _ ≤ 1 / 4 := by
          rw [Finset.sum_ite_eq']
          split_ifs <;> norm_num
      _ ≤ 4 / 15 := by norm_num
  have h8ge : 8 ≤ u := le_of_not_gt h8
  by_cases h32 : u < 32
  · have hk2_bd : (1 / (2 : ℝ)) * u ^ (1 / (2 : ℝ) - 1) ≤ 5 / 28 := by
      have h1 : u ^ (-(1 / 2 : ℝ)) ≤ (8 : ℝ) ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by norm_num) h8ge (by norm_num)
      have h2 : (8 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 5 / 14 := by
        rw [Real.rpow_neg (by norm_num),
            inv_le_comm₀ (Real.rpow_pos_of_pos (by norm_num) _) (by norm_num)]
        have hsq : ((14 / 5 : ℝ)) ^ 2 ≤ ((8 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 := by
          rw [← Real.rpow_natCast ((8 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)]
          norm_num
        have hpos : 0 ≤ (8 : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (by norm_num) _
        nlinarith
      have heq : (1 / (2 : ℝ) - 1 : ℝ) = -(1 / 2 : ℝ) := by norm_num
      rw [heq]
      linarith
    have hk3_bd : (1 / (3 : ℝ)) * u ^ (1 / (3 : ℝ) - 1) ≤ 1 / 12 := by
      have h1 : u ^ (-(2 / 3 : ℝ)) ≤ (8 : ℝ) ^ (-(2 / 3 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by norm_num) h8ge (by norm_num)
      have h2 : (8 : ℝ) ^ (-(2 / 3 : ℝ)) = 1 / 4 := by
        rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) by norm_num,
          ← Real.rpow_mul (by norm_num)]
        norm_num
      have heq : (1 / (3 : ℝ) - 1 : ℝ) = -(2 / 3 : ℝ) := by norm_num
      rw [heq]
      linarith
    have hsub : ∀ k ∈ Finset.Icc 2 N,
        (if (2 : ℝ) ^ k ≤ u ∧ ArithmeticFunction.moebius k < 0 then
          (1 / (k : ℝ)) * u ^ (1 / (k : ℝ) - 1)
        else 0) ≤
        (if k = 2 then (5 / 28 : ℝ) else 0) + (if k = 3 then (1 / 12 : ℝ) else 0) := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      by_cases hk2 : k = 2
      · subst hk2; simp only [ite_true, show ¬ (2 = 3) by decide, ite_false, add_zero]
        split_ifs
        · push_cast; exact hk2_bd
        · norm_num
      · by_cases hk3 : k = 3
        · subst hk3; simp only [hk2, ite_false, ite_true, zero_add]
          split_ifs
          · push_cast; exact hk3_bd
          · norm_num
        · simp only [hk2, hk3, ite_false, add_zero]
          by_cases hk4 : k = 4
          · subst hk4
            have hnot : ¬ ((2 : ℝ) ^ 4 ≤ u ∧ ArithmeticFunction.moebius 4 < 0) := by
              intro hc; rw [moebius_four] at hc; linarith
            simp [hnot]
          · have hk5 : 5 ≤ k := by omega
            have h2k : (32 : ℝ) ≤ (2 : ℝ) ^ k := by
              calc (32 : ℝ) = (2 : ℝ) ^ 5 := by norm_num
                _ ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk5
            have hnot : ¬ ((2 : ℝ) ^ k ≤ u ∧ ArithmeticFunction.moebius k < 0) := by
              intro hc; linarith
            simp [hnot]
    calc (∑ k ∈ Finset.Icc 2 N, _)
        ≤ ∑ k ∈ Finset.Icc 2 N,
            ((if k = 2 then (5 / 28 : ℝ) else 0) + (if k = 3 then (1 / 12 : ℝ) else 0)) :=
          Finset.sum_le_sum hsub
      _ = (∑ k ∈ Finset.Icc 2 N, if k = 2 then (5 / 28 : ℝ) else 0) +
          (∑ k ∈ Finset.Icc 2 N, if k = 3 then (1 / 12 : ℝ) else 0) := Finset.sum_add_distrib
      _ ≤ 5 / 28 + 1 / 12 := by
          rw [Finset.sum_ite_eq', Finset.sum_ite_eq']
          split_ifs <;> norm_num
      _ ≤ 4 / 15 := by norm_num
  have h32ge : 32 ≤ u := le_of_not_gt h32
  have hk2_bd : (1 / (2 : ℝ)) * u ^ (1 / (2 : ℝ) - 1) ≤ 1 / 10 := by
    have h1 : u ^ (-(1 / 2 : ℝ)) ≤ (25 : ℝ) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith) (by norm_num)
    have h2 : (25 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 5 := by
      rw [show (25 : ℝ) = (5 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    have heq : (1 / (2 : ℝ) - 1 : ℝ) = -(1 / 2 : ℝ) := by norm_num
    rw [heq]
    linarith
  have hk3_bd : (1 / (3 : ℝ)) * u ^ (1 / (3 : ℝ) - 1) ≤ 1 / 24 := by
    have h1 : u ^ (-(2 / 3 : ℝ)) ≤ (32 : ℝ) ^ (-(2 / 3 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) h32ge (by norm_num)
    have h2 : (32 : ℝ) ^ (-(2 / 3 : ℝ)) ≤ 1 / 8 := by
      rw [Real.rpow_neg (by norm_num),
          inv_le_comm₀ (Real.rpow_pos_of_pos (by norm_num) _) (by norm_num)]
      have h3 : (8 : ℝ) ^ (3 : ℝ) ≤ ((32 : ℝ) ^ (2 / 3 : ℝ)) ^ (3 : ℝ) := by
        rw [← Real.rpow_mul (by norm_num)]
        norm_num
      rw [show (1 / 8 : ℝ)⁻¹ = 8 by norm_num]
      exact (Real.rpow_le_rpow_iff (z := (3 : ℝ)) (by norm_num) (Real.rpow_nonneg (by norm_num) _) (by norm_num)).mp h3
    have heq : (1 / (3 : ℝ) - 1 : ℝ) = -(2 / 3 : ℝ) := by norm_num
    rw [heq]
    linarith
  have htail5 : (∑ k ∈ Finset.Icc 2 N,
      if 5 ≤ k ∧ (2 : ℝ) ^ k ≤ u then
        (1 / (k : ℝ)) * u ^ (1 / (k : ℝ) - 1)
      else 0) ≤ 1 / 8 := by
    let M := ⌊Real.logb 2 u⌋₊
    let c : ℝ := (1 / 5 : ℝ) * u ^ (-(4 / 5 : ℝ))
    have hc_nn : 0 ≤ c := mul_nonneg (by norm_num) (Real.rpow_nonneg hu_pos.le _)
    have hterm : ∀ k ∈ Finset.Icc 2 N,
        (if 5 ≤ k ∧ (2 : ℝ) ^ k ≤ u then
          (1 / (k : ℝ)) * u ^ (1 / (k : ℝ) - 1)
        else 0) ≤
        if k ∈ Finset.Icc 1 M then c else 0 := by
      intro k hk
      by_cases hcond : 5 ≤ k ∧ (2 : ℝ) ^ k ≤ u
      · have hkM : k ∈ Finset.Icc 1 M := by
          rw [Finset.mem_Icc]
          exact ⟨by omega, (le_floor_logb_iff hu).mpr hcond.2⟩
        simp only [hcond, hkM, ite_true]
        have hk5 : (5 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hcond.1
        have h1 : 1 / (k : ℝ) ≤ 1 / 5 := one_div_le_one_div_of_le (by norm_num) hk5
        have h2 : u ^ (1 / (k : ℝ) - 1) ≤ u ^ (-(4 / 5 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hu_ge1 (by linarith)
        exact mul_le_mul h1 h2 (Real.rpow_nonneg hu_pos.le _) (by norm_num)
      · simp only [hcond, ite_false]
        split_ifs <;> linarith
    have hsum1 : (∑ k ∈ Finset.Icc 2 N, if k ∈ Finset.Icc 1 M then c else 0) ≤ (M : ℝ) * c := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hcard : ((Finset.Icc 2 N).filter (fun k => k ∈ Finset.Icc 1 M)).card ≤ M := by
        calc ((Finset.Icc 2 N).filter (fun k => k ∈ Finset.Icc 1 M)).card
            ≤ (Finset.Icc 1 M).card := Finset.card_le_card (fun k hk => (Finset.mem_filter.mp hk).2)
          _ = M := by simp
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hc_nn
    have hM_le : (M : ℝ) ≤ Real.logb 2 u :=
      Nat.floor_le (Real.logb_nonneg (by norm_num) hu_ge1)
    let t : ℝ := u ^ (1 / 5 : ℝ)
    have ht2 : 2 ≤ t := by
      have h1 : (32 : ℝ) ^ (1 / 5 : ℝ) ≤ t :=
        Real.rpow_le_rpow (by norm_num) h32ge (by norm_num)
      have h2 : (32 : ℝ) ^ (1 / 5 : ℝ) = 2 := by
        rw [show (32 : ℝ) = (2 : ℝ) ^ (5 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
        norm_num
      linarith
    have ht_pos : 0 < t := by linarith
    have hu_eq : u = t ^ (5 : ℕ) := by
      dsimp only [t]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hu_pos.le]
      norm_num
    have hlogb_eq : Real.logb 2 u = 5 * Real.logb 2 t := by
      rw [hu_eq, Real.logb_pow]
      norm_num
    have hrpow_eq : u ^ (-(4 / 5 : ℝ)) = (t ^ 4)⁻¹ := by
      dsimp only [t]
      rw [← Real.rpow_natCast (u ^ _), ← Real.rpow_mul hu_pos.le,
        ← Real.rpow_neg hu_pos.le]
      congr 1; norm_num
    calc (∑ k ∈ Finset.Icc 2 N, _)
        ≤ ∑ k ∈ Finset.Icc 2 N, (if k ∈ Finset.Icc 1 M then c else 0) := Finset.sum_le_sum hterm
      _ ≤ (M : ℝ) * c := hsum1
      _ ≤ Real.logb 2 u * c := mul_le_mul_of_nonneg_right hM_le hc_nn
      _ = Real.logb 2 t * (t ^ 4)⁻¹ := by dsimp only [c]; rw [hlogb_eq, hrpow_eq]; ring
      _ ≤ t * (t ^ 4)⁻¹ := mul_le_mul_of_nonneg_right (logb_two_le_self ht_pos) (by positivity)
      _ = (t ^ 3)⁻¹ := by field_simp
      _ ≤ (2 ^ 3 : ℝ)⁻¹ := by
          rw [inv_le_inv₀ (by positivity) (by norm_num)]
          nlinarith [sq_nonneg t]
      _ = 1 / 8 := by norm_num
  have hsub : ∀ k ∈ Finset.Icc 2 N,
      (if (2 : ℝ) ^ k ≤ u ∧ ArithmeticFunction.moebius k < 0 then
        (1 / (k : ℝ)) * u ^ (1 / (k : ℝ) - 1)
      else 0) ≤
      (if k = 2 then (1 / 10 : ℝ) else 0) +
      (if k = 3 then (1 / 24 : ℝ) else 0) +
      (if 5 ≤ k ∧ (2 : ℝ) ^ k ≤ u then (1 / (k : ℝ)) * u ^ (1 / (k : ℝ) - 1) else 0) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    by_cases hk2 : k = 2
    · subst hk2; simp only [ite_true, show ¬ (2 = 3) by decide, show ¬ (5 ≤ 2) by decide,
        false_and, ite_false, add_zero]
      split_ifs
      · push_cast; exact hk2_bd
      · norm_num
    · by_cases hk3 : k = 3
      · subst hk3; simp only [hk2, ite_false, ite_true, show ¬ (5 ≤ 3) by decide,
          false_and, zero_add, add_zero]
        split_ifs
        · push_cast; exact hk3_bd
        · norm_num
      · by_cases hk4 : k = 4
        · subst hk4
          simp only [hk2, hk3, show ¬ (5 ≤ 4) by decide, false_and, ite_false, add_zero]
          have hnot : ¬ ((2 : ℝ) ^ 4 ≤ u ∧ ArithmeticFunction.moebius 4 < 0) := by
            intro hc; rw [moebius_four] at hc; linarith
          simp [hnot]
        · have hk5 : 5 ≤ k := by omega
          simp only [hk2, hk3, ite_false, zero_add]
          split_ifs with h1 h2
          · exact le_rfl
          · exact absurd ⟨hk5, h1.1⟩ h2
          · exact mul_nonneg (by positivity) (Real.rpow_nonneg hu_pos.le _)
          · exact le_rfl
  calc (∑ k ∈ Finset.Icc 2 N, _)
      ≤ ∑ k ∈ Finset.Icc 2 N,
          ((if k = 2 then (1 / 10 : ℝ) else 0) +
           (if k = 3 then (1 / 24 : ℝ) else 0) +
           (if 5 ≤ k ∧ (2 : ℝ) ^ k ≤ u then (1 / (k : ℝ)) * u ^ (1 / (k : ℝ) - 1) else 0)) :=
        Finset.sum_le_sum hsub
    _ = (∑ k ∈ Finset.Icc 2 N, if k = 2 then (1 / 10 : ℝ) else 0) +
        (∑ k ∈ Finset.Icc 2 N, if k = 3 then (1 / 24 : ℝ) else 0) +
        (∑ k ∈ Finset.Icc 2 N, if 5 ≤ k ∧ (2 : ℝ) ^ k ≤ u then (1 / (k : ℝ)) * u ^ (1 / (k : ℝ) - 1) else 0) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    _ ≤ 1 / 10 + 1 / 24 + 1 / 8 := by
        have h1 : (∑ k ∈ Finset.Icc 2 N, if k = 2 then (1 / 10 : ℝ) else 0) ≤ 1 / 10 := by
          rw [Finset.sum_ite_eq']; split_ifs <;> norm_num
        have h2 : (∑ k ∈ Finset.Icc 2 N, if k = 3 then (1 / 24 : ℝ) else 0) ≤ 1 / 24 := by
          rw [Finset.sum_ite_eq']; split_ifs <;> norm_num
        linarith
    _ = 4 / 15 := by norm_num

lemma pi_rpow_eq_integral (f : ℝ → ℝ) (hf_cont : ContinuousOn f (Set.Ici 2))
    (k : ℕ) (hk : 1 ≤ k) (x : ℝ) (hx : 2 ≤ x) :
    (if x ^ (1 / (k : ℝ)) ≤ 2 then 0
     else ∫ t in (2 : ℝ)..(x ^ (1 / (k : ℝ))), f t / Real.log t) =
    ∫ u in (2 : ℝ)..x,
      if (2 : ℝ) ^ k ≤ u then
        f (u ^ (1 / (k : ℝ))) * u ^ (1 / (k : ℝ) - 1) / Real.log u
      else 0 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
  have h2k_ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ k := by
    calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
      _ ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk
  have h2k_pow : ((2 : ℝ) ^ k) ^ (1 / (k : ℝ)) = 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_one_div_cancel hk_pos.ne', Real.rpow_one]
  let h : ℝ → ℝ := fun u =>
    if (2 : ℝ) ^ k ≤ u then
      f (u ^ (1 / (k : ℝ))) * u ^ (1 / (k : ℝ) - 1) / Real.log u
    else 0
  have hzero_on : ∀ b : ℝ, 2 ≤ b → b ≤ (2 : ℝ) ^ k →
      IntervalIntegrable h MeasureTheory.volume 2 b ∧ (∫ u in (2 : ℝ)..b, h u) = 0 := by
    intro b hb2 hbk
    have hae : ∀ᵐ u ∂MeasureTheory.volume, u ∈ Set.uIoc 2 b → h u = 0 := by
      have hne : ∀ᵐ u ∂MeasureTheory.volume, u ≠ (2 : ℝ) ^ k := by
        rw [MeasureTheory.ae_iff]
        simp
      filter_upwards [hne] with u hu hmem
      rw [Set.uIoc_of_le hb2] at hmem
      have hlt : u < (2 : ℝ) ^ k := lt_of_le_of_ne (hmem.2.trans hbk) hu
      simp only [h, ite_eq_right_iff]
      intro hc; linarith
    have hae_restr : (fun _ : ℝ => (0 : ℝ)) =ᵐ[MeasureTheory.volume.restrict (Set.uIoc 2 b)] h := by
      rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
      exact hae.mono fun u hu hmem => (hu hmem).symm
    have hint : IntervalIntegrable h MeasureTheory.volume 2 b :=
      (intervalIntegrable_const (c := (0 : ℝ))).congr_ae hae_restr
    have hval : (∫ u in (2 : ℝ)..b, h u) = 0 := by
      rw [intervalIntegral.integral_congr_ae hae]
      simp
    exact ⟨hint, hval⟩
  by_cases hle : x ≤ (2 : ℝ) ^ k
  · have hxr : x ^ (1 / (k : ℝ)) ≤ 2 := by
      have h1 := Real.rpow_le_rpow (by linarith : 0 ≤ x) hle (by positivity : 0 ≤ 1 / (k : ℝ))
      linarith
    simp only [hxr, ite_true]
    exact (hzero_on x hx hle).2.symm
  have hgt : (2 : ℝ) ^ k < x := lt_of_not_ge hle
  have hxr_gt : 2 < x ^ (1 / (k : ℝ)) := by
    have h1 := Real.rpow_lt_rpow (by positivity : 0 ≤ (2 : ℝ) ^ k) hgt (by positivity : 0 < 1 / (k : ℝ))
    linarith
  simp only [not_le.mpr hxr_gt, ite_false]
  let φ : ℝ → ℝ := fun u => u ^ (1 / (k : ℝ))
  let φ' : ℝ → ℝ := fun u => (1 / (k : ℝ)) * u ^ (1 / (k : ℝ) - 1)
  let g : ℝ → ℝ := fun t => f t / Real.log t
  have hφ_cont : ContinuousOn φ (Set.uIcc ((2 : ℝ) ^ k) x) := by
    rw [Set.uIcc_of_le hgt.le]
    exact ContinuousOn.rpow_const continuousOn_id fun u hu => Or.inl (by linarith [hu.1])
  have hφ'_cont : ContinuousOn φ' (Set.uIcc ((2 : ℝ) ^ k) x) := by
    rw [Set.uIcc_of_le hgt.le]
    exact ContinuousOn.mul continuousOn_const
      (ContinuousOn.rpow_const continuousOn_id fun u hu => Or.inl (by linarith [hu.1]))
  have hφ_deriv : ∀ u ∈ Set.uIcc ((2 : ℝ) ^ k) x, HasDerivAt φ (φ' u) u := by
    intro u hu
    rw [Set.uIcc_of_le hgt.le] at hu
    have hu_pos : 0 < u := by linarith [hu.1]
    exact Real.hasDerivAt_rpow_const (Or.inl hu_pos.ne')
  have hg_cont : ContinuousOn g (φ '' Set.uIcc ((2 : ℝ) ^ k) x) := by
    refine ContinuousOn.div ?_ ?_ ?_
    · refine hf_cont.mono ?_
      rintro t ⟨u, hu, rfl⟩
      rw [Set.uIcc_of_le hgt.le] at hu
      exact (rpow_inv_ge_two_iff (by linarith [hu.1]) hk).mpr hu.1
    · refine Real.continuousOn_log.mono ?_
      rintro t ⟨u, hu, rfl⟩
      rw [Set.uIcc_of_le hgt.le] at hu
      have ht2 : 2 ≤ φ u := (rpow_inv_ge_two_iff (by linarith [hu.1]) hk).mpr hu.1
      exact ne_of_gt (by linarith)
    · rintro t ⟨u, hu, rfl⟩
      rw [Set.uIcc_of_le hgt.le] at hu
      have ht2 : 2 ≤ φ u := (rpow_inv_ge_two_iff (by linarith [hu.1]) hk).mpr hu.1
      exact ne_of_gt (Real.log_pos (by linarith))
  have hsubst := intervalIntegral.integral_comp_mul_deriv' hφ_deriv hφ'_cont hg_cont
  have hφ2k : φ ((2 : ℝ) ^ k) = 2 := h2k_pow
  rw [hφ2k] at hsubst
  have heq_integrand : ∀ u ∈ Set.uIcc ((2 : ℝ) ^ k) x, g (φ u) * φ' u = h u := by
    intro u hu
    rw [Set.uIcc_of_le hgt.le] at hu
    have hu_pos : 0 < u := by linarith [hu.1]
    have hlog_pos : 0 < Real.log u := Real.log_pos (by linarith [hu.1])
    simp only [g, φ, φ', h, hu.1, ite_true]
    rw [Real.log_rpow hu_pos]
    field_simp [hk_pos.ne', hlog_pos.ne']
  have hint_top : IntervalIntegrable h MeasureTheory.volume ((2 : ℝ) ^ k) x := by
    have hcont_h : ContinuousOn h (Set.uIcc ((2 : ℝ) ^ k) x) := by
      refine ContinuousOn.congr ?_ (fun u hu => (heq_integrand u hu).symm)
      exact (hg_cont.comp hφ_cont (Set.mapsTo_image _ _)).mul hφ'_cont
    exact hcont_h.intervalIntegrable
  have hbot := hzero_on ((2 : ℝ) ^ k) h2k_ge2 le_rfl
  rw [← intervalIntegral.integral_add_adjacent_intervals hbot.1 hint_top, hbot.2, zero_add]
  rw [← hsubst]
  exact intervalIntegral.integral_congr fun u hu => heq_integrand u hu

lemma h_intervalIntegrable (f : ℝ → ℝ) (hf_cont : ContinuousOn f (Set.Ici 2))
    (k : ℕ) (hk : 1 ≤ k) (a b : ℝ) (_ha : 2 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable
      (fun u => if (2 : ℝ) ^ k ≤ u then
        f (u ^ (1 / (k : ℝ))) * u ^ (1 / (k : ℝ) - 1) / Real.log u
      else 0) MeasureTheory.volume a b := by
  let h : ℝ → ℝ := fun u =>
    if (2 : ℝ) ^ k ≤ u then
      f (u ^ (1 / (k : ℝ))) * u ^ (1 / (k : ℝ) - 1) / Real.log u
    else 0
  have h2k_ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ k := by
    calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
      _ ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk
  have hcont_above : ∀ c d : ℝ, (2 : ℝ) ^ k ≤ c → c ≤ d →
      IntervalIntegrable h MeasureTheory.volume c d := by
    intro c d hc hcd
    have hcont : ContinuousOn h (Set.uIcc c d) := by
      rw [Set.uIcc_of_le hcd]
      have h1 : ContinuousOn (fun u => f (u ^ (1 / (k : ℝ))) *
          u ^ (1 / (k : ℝ) - 1) / Real.log u) (Set.Icc c d) := by
        refine ContinuousOn.div (ContinuousOn.mul ?_ ?_) ?_ ?_
        · refine hf_cont.comp (ContinuousOn.rpow_const continuousOn_id fun u hu =>
            Or.inl (by linarith [hu.1])) ?_
          intro u hu
          exact (rpow_inv_ge_two_iff (by linarith [hu.1]) hk).mpr (hc.trans hu.1)
        · exact ContinuousOn.rpow_const continuousOn_id fun u hu => Or.inl (by linarith [hu.1])
        · exact Real.continuousOn_log.mono fun u hu => ne_of_gt (by linarith [hu.1])
        · intro u hu; exact ne_of_gt (Real.log_pos (by linarith [hu.1]))
      exact h1.congr fun u hu => by simp only [h, hc.trans hu.1, ite_true]
    exact hcont.intervalIntegrable
  have hzero_below : ∀ c d : ℝ, c ≤ d → d ≤ (2 : ℝ) ^ k →
      IntervalIntegrable h MeasureTheory.volume c d := by
    intro c d hcd hdk
    have hae : ∀ᵐ u ∂MeasureTheory.volume, u ∈ Set.uIoc c d → (0 : ℝ) = h u := by
      have hne : ∀ᵐ u ∂MeasureTheory.volume, u ≠ (2 : ℝ) ^ k := by
        rw [MeasureTheory.ae_iff]; simp
      filter_upwards [hne] with u hu hmem
      rw [Set.uIoc_of_le hcd] at hmem
      have hlt : u < (2 : ℝ) ^ k := lt_of_le_of_ne (hmem.2.trans hdk) hu
      simp only [h]
      exact (ite_eq_right_iff.mpr fun hc => by linarith).symm
    have hae_restr : (fun _ : ℝ => (0 : ℝ)) =ᵐ[MeasureTheory.volume.restrict (Set.uIoc c d)] h := by
      rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
      exact hae
    exact (intervalIntegrable_const (c := (0 : ℝ))).congr_ae hae_restr
  by_cases h1 : b ≤ (2 : ℝ) ^ k
  · exact hzero_below a b hab h1
  · have h1gt : (2 : ℝ) ^ k < b := lt_of_not_ge h1
    by_cases h2 : (2 : ℝ) ^ k ≤ a
    · exact hcont_above a b h2 hab
    · have h2lt : a < (2 : ℝ) ^ k := lt_of_not_ge h2
      exact (hzero_below a ((2 : ℝ) ^ k) h2lt.le le_rfl).trans (hcont_above ((2 : ℝ) ^ k) b le_rfl h1gt.le)

lemma integrand_lower_bound (f : ℝ → ℝ)
    (hf_bd : ∀ t : ℝ, 2 ≤ t → (1 / 2 : ℝ) ≤ f t ∧ f t ≤ (3 / 2 : ℝ))
    (N : ℕ) (hN : 1 ≤ N) (u : ℝ) (hu : 2 ≤ u) :
    (1 / 10 : ℝ) / Real.log u ≤
    ∑ k ∈ Finset.Icc 1 N,
      ((ArithmeticFunction.moebius k : ℝ) / (k : ℝ)) *
        (if (2 : ℝ) ^ k ≤ u then
          f (u ^ (1 / (k : ℝ))) * u ^ (1 / (k : ℝ) - 1) / Real.log u
        else 0) := by
  have hu_pos : 0 < u := by linarith
  have hlog_pos : 0 < Real.log u := Real.log_pos (by linarith)
  have hsplit : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp)]
  have h1_term : ((ArithmeticFunction.moebius 1 : ℝ) / ((1 : ℕ) : ℝ)) *
      (if (2 : ℝ) ^ (1 : ℕ) ≤ u then
        f (u ^ (1 / ((1 : ℕ) : ℝ))) * u ^ (1 / ((1 : ℕ) : ℝ) - 1) / Real.log u
      else 0) = f u / Real.log u := by
    simp [hu, Real.rpow_one, Real.rpow_zero]
  rw [h1_term]
  have htail :
      -((3 / 2 : ℝ) * (∑ k ∈ Finset.Icc 2 N,
          if (2 : ℝ) ^ k ≤ u ∧ ArithmeticFunction.moebius k < 0 then
            (1 / (k : ℝ)) * u ^ (1 / (k : ℝ) - 1)
          else 0)) / Real.log u ≤
      ∑ k ∈ Finset.Icc 2 N,
        ((ArithmeticFunction.moebius k : ℝ) / (k : ℝ)) *
          (if (2 : ℝ) ^ k ≤ u then
            f (u ^ (1 / (k : ℝ))) * u ^ (1 / (k : ℝ) - 1) / Real.log u
          else 0) := by
    rw [show -((3 / 2 : ℝ) *
        ∑ k ∈ Finset.Icc 2 N,
          if (2 : ℝ) ^ k ≤ u ∧ ArithmeticFunction.moebius k < 0 then
            1 / (k : ℝ) * u ^ (1 / (k : ℝ) - 1)
          else 0) / Real.log u =
        ∑ k ∈ Finset.Icc 2 N,
          -((3 / 2 : ℝ) *
            (if (2 : ℝ) ^ k ≤ u ∧ ArithmeticFunction.moebius k < 0 then
              1 / (k : ℝ) * u ^ (1 / (k : ℝ) - 1)
            else 0)) / Real.log u by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.sum_div]]
    refine Finset.sum_le_sum fun k hk => ?_
    rw [Finset.mem_Icc] at hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    by_cases h2k : (2 : ℝ) ^ k ≤ u
    · have hur : 2 ≤ u ^ (1 / (k : ℝ)) :=
        (rpow_inv_ge_two_iff hu_pos (by omega)).mpr h2k
      have hfu := hf_bd _ hur
      have hrp_nn : 0 ≤ u ^ (1 / (k : ℝ) - 1) := Real.rpow_nonneg hu_pos.le _
      by_cases hneg : ArithmeticFunction.moebius k < 0
      · simp only [h2k, hneg, and_self, ite_true]
        have hmu : (-1 : ℝ) ≤ (ArithmeticFunction.moebius k : ℝ) := by
          exact_mod_cast moebius_ge_neg_one k
        have hnum : -((3 / 2 : ℝ) * (1 / (k : ℝ) * u ^ (1 / (k : ℝ) - 1))) ≤
            ((ArithmeticFunction.moebius k : ℝ) / (k : ℝ)) *
              (f (u ^ (1 / (k : ℝ))) * u ^ (1 / (k : ℝ) - 1)) := by
          have ha : f (u ^ (1 / (k : ℝ))) * u ^ (1 / (k : ℝ) - 1) ≤
              (3 / 2 : ℝ) * u ^ (1 / (k : ℝ) - 1) :=
            mul_le_mul_of_nonneg_right hfu.2 hrp_nn
          have hb : 0 ≤ f (u ^ (1 / (k : ℝ))) * u ^ (1 / (k : ℝ) - 1) :=
            mul_nonneg (by linarith [hfu.1]) hrp_nn
          have hc : (-(1 : ℝ) / (k : ℝ)) ≤ (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) :=
            div_le_div_of_nonneg_right hmu hk_pos.le
          have hd : (-(1 : ℝ) / (k : ℝ)) * ((3 / 2 : ℝ) * u ^ (1 / (k : ℝ) - 1)) ≤
              (-(1 : ℝ) / (k : ℝ)) * (f (u ^ (1 / (k : ℝ))) * u ^ (1 / (k : ℝ) - 1)) := by
            have hnegk : -(1 : ℝ) / (k : ℝ) ≤ 0 := by
              rw [neg_div]; exact neg_nonpos.mpr (by positivity)
            exact mul_le_mul_of_nonpos_left ha hnegk
          have he : (-(1 : ℝ) / (k : ℝ)) * (f (u ^ (1 / (k : ℝ))) * u ^ (1 / (k : ℝ) - 1)) ≤
              ((ArithmeticFunction.moebius k : ℝ) / (k : ℝ)) *
                (f (u ^ (1 / (k : ℝ))) * u ^ (1 / (k : ℝ) - 1)) :=
            mul_le_mul_of_nonneg_right hc hb
          have hlhs : -((3 / 2 : ℝ) * (1 / (k : ℝ) * u ^ (1 / (k : ℝ) - 1))) =
              (-(1 : ℝ) / (k : ℝ)) * ((3 / 2 : ℝ) * u ^ (1 / (k : ℝ) - 1)) := by ring
          linarith
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right hnum hlog_pos.le
      · simp only [h2k, hneg, and_false, ite_true, ite_false, mul_zero, neg_zero, zero_div]
        have hmu_nn : (0 : ℝ) ≤ (ArithmeticFunction.moebius k : ℝ) := by
          have : (0 : ℤ) ≤ ArithmeticFunction.moebius k := not_lt.mp hneg
          exact_mod_cast this
        exact mul_nonneg (div_nonneg hmu_nn hk_pos.le)
          (div_nonneg (mul_nonneg (by linarith [hfu.1]) hrp_nn) hlog_pos.le)
    · simp [h2k]
  have hnb := neg_tail_bound hu N
  have hfu := (hf_bd u hu).1
  have htop : (1 / 10 : ℝ) ≤ f u - (3 / 2 : ℝ) *
      (∑ k ∈ Finset.Icc 2 N,
        if (2 : ℝ) ^ k ≤ u ∧ ArithmeticFunction.moebius k < 0 then
          1 / (k : ℝ) * u ^ (1 / (k : ℝ) - 1)
        else 0) := by linarith
  have hdiv : (1 / 10 : ℝ) / Real.log u ≤
      f u / Real.log u +
      -((3 / 2 : ℝ) *
        (∑ k ∈ Finset.Icc 2 N,
          if (2 : ℝ) ^ k ≤ u ∧ ArithmeticFunction.moebius k < 0 then
            1 / (k : ℝ) * u ^ (1 / (k : ℝ) - 1)
          else 0)) / Real.log u := by
    rw [← add_div, ← sub_eq_add_neg]
    exact div_le_div_of_nonneg_right htop hlog_pos.le
  linarith

end Conjectures.TriangleLogSaving.B03aAux

theorem Conjectures.TriangleLogSaving.B03a : (∀ f : ℝ → ℝ,
  ContinuousOn f (Set.Ici 2) →
  (∀ t : ℝ, 2 ≤ t → (1 / 2 : ℝ) ≤ f t ∧ f t ≤ (3 / 2 : ℝ)) →
  let Pi : ℝ → ℝ := fun x =>
    if x ≤ 2 then 0 else ∫ t in (2 : ℝ)..x, f t / Real.log t
  let Ftilde : ℝ → ℝ := fun x =>
    if x < 2 then 0
    else ∑ k ∈ Finset.Icc 1 ⌊Real.logb 2 x⌋₊,
      ((ArithmeticFunction.moebius k : ℝ) / (k : ℝ)) *
        Pi (Real.rpow x (1 / (k : ℝ)))
  ContinuousOn Ftilde (Set.Ici 2) ∧
  MonotoneOn Ftilde (Set.Ici 2) ∧
  Ftilde 2 = 0 ∧
  (∀ M : ℝ, ∃ x : ℝ, 2 ≤ x ∧ M ≤ Ftilde x)) := by
  intro f hf_cont hf_bd Pi Ftilde
  have hF_trunc : ∀ (x : ℝ) (N : ℕ), 2 ≤ x → ⌊Real.logb 2 x⌋₊ ≤ N →
      Ftilde x = ∑ k ∈ Finset.Icc 1 N,
        ((ArithmeticFunction.moebius k : ℝ) / (k : ℝ)) *
          Pi (x ^ (1 / (k : ℝ))) := by
    intro x N hx hN
    simp only [Ftilde, not_lt.mpr hx, ite_false]
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right hN) fun k hk hnot => ?_
    rw [Finset.mem_Icc] at hk hnot
    have hgt : ¬ k ≤ ⌊Real.logb 2 x⌋₊ := fun h => hnot ⟨hk.1, h⟩
    have h2k : ¬ (2 : ℝ) ^ k ≤ x := fun h => hgt ((Conjectures.TriangleLogSaving.B03aAux.le_floor_logb_iff hx).mpr h)
    have hrle : x ^ (1 / (k : ℝ)) ≤ 2 := by
      by_contra hlt
      exact h2k ((Conjectures.TriangleLogSaving.B03aAux.rpow_inv_ge_two_iff (by linarith) hk.1).mp (le_of_not_ge hlt))
    have hpi0 : Pi (Real.rpow x (1 / (k : ℝ))) = 0 := by
      dsimp only [Pi]
      exact ite_eq_left_iff.mpr fun h => absurd hrle h
    rw [hpi0, mul_zero]
  let h : ℕ → ℝ → ℝ := fun k u =>
    if (2 : ℝ) ^ k ≤ u then
      f (u ^ (1 / (k : ℝ))) * u ^ (1 / (k : ℝ) - 1) / Real.log u
    else 0
  have hF_diff : ∀ (a b : ℝ) (N : ℕ), 2 ≤ a → a ≤ b → 1 ≤ N → ⌊Real.logb 2 b⌋₊ ≤ N →
      Ftilde b - Ftilde a =
      ∫ u in a..b, ∑ k ∈ Finset.Icc 1 N, ((ArithmeticFunction.moebius k : ℝ) / (k : ℝ)) * h k u := by
    intro a b N ha hab hN1 hNb
    have hb : 2 ≤ b := ha.trans hab
    have hNa : ⌊Real.logb 2 a⌋₊ ≤ N := by
      have hlog : Real.logb 2 a ≤ Real.logb 2 b :=
        Real.logb_le_logb_of_le (by norm_num) (by linarith) hab
      exact (Nat.floor_mono hlog).trans hNb
    rw [hF_trunc b N hb hNb, hF_trunc a N ha hNa, ← Finset.sum_sub_distrib]
    have hterm : ∀ k ∈ Finset.Icc 1 N,
        ((ArithmeticFunction.moebius k : ℝ) / (k : ℝ)) * Pi (b ^ (1 / (k : ℝ))) -
        ((ArithmeticFunction.moebius k : ℝ) / (k : ℝ)) * Pi (a ^ (1 / (k : ℝ))) =
        ∫ u in a..b, ((ArithmeticFunction.moebius k : ℝ) / (k : ℝ)) * h k u := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      rw [← mul_sub]
      simp only [Pi]
      rw [Conjectures.TriangleLogSaving.B03aAux.pi_rpow_eq_integral f hf_cont k hk.1 b hb,
          Conjectures.TriangleLogSaving.B03aAux.pi_rpow_eq_integral f hf_cont k hk.1 a ha]
      have hint1 := Conjectures.TriangleLogSaving.B03aAux.h_intervalIntegrable f hf_cont k hk.1 2 a le_rfl ha
      have hint2 := Conjectures.TriangleLogSaving.B03aAux.h_intervalIntegrable f hf_cont k hk.1 a b ha hab
      have hadd := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
      rw [← hadd, add_sub_cancel_left, intervalIntegral.integral_const_mul]
    rw [Finset.sum_congr rfl hterm]
    rw [Conjectures.TriangleLogSaving.B03aAux.integral_finset_sum_interval]
    intro k hk
    rw [Finset.mem_Icc] at hk
    exact (Conjectures.TriangleLogSaving.B03aAux.h_intervalIntegrable f hf_cont k hk.1 a b ha hab).const_mul _
  have hF2 : Ftilde 2 = 0 := by
    simp [Ftilde, Pi, Real.rpow_one]
  have hmono : MonotoneOn Ftilde (Set.Ici 2) := by
    intro a ha b hb hab
    let N := max 1 ⌊Real.logb 2 b⌋₊
    have hdiff := hF_diff a b N ha hab (le_max_left _ _) (le_max_right _ _)
    have hnn : 0 ≤ ∫ u in a..b, ∑ k ∈ Finset.Icc 1 N,
        ((ArithmeticFunction.moebius k : ℝ) / (k : ℝ)) * h k u := by
      refine intervalIntegral.integral_nonneg hab fun u hu => ?_
      have hlb := Conjectures.TriangleLogSaving.B03aAux.integrand_lower_bound f hf_bd N
        (le_max_left _ _) u (ha.trans hu.1)
      have hpos : 0 ≤ (1 / 10 : ℝ) / Real.log u :=
        div_nonneg (by norm_num) (Real.log_pos (by linarith [ha.trans hu.1])).le
      exact hpos.trans hlb
    linarith
  have hcont : ContinuousOn Ftilde (Set.Ici 2) := by
    intro x hx
    let R := x + 1
    let N := max 1 ⌊Real.logb 2 R⌋₊
    have hcont_sum : ContinuousOn
        (fun y => ∑ k ∈ Finset.Icc 1 N,
          ((ArithmeticFunction.moebius k : ℝ) / (k : ℝ)) *
            ∫ u in (2 : ℝ)..y, h k u) (Set.Icc 2 R) := by
      refine Conjectures.TriangleLogSaving.B03aAux.continuousOn_finset_sum_set _ _ _ fun k hk =>
        ContinuousOn.mul continuousOn_const ?_
      rw [Finset.mem_Icc] at hk
      have hint := Conjectures.TriangleLogSaving.B03aAux.h_intervalIntegrable f hf_cont k hk.1 2 R le_rfl (by dsimp only [R]; linarith [show (2 : ℝ) ≤ x from hx])
      have hprim := intervalIntegral.continuousOn_primitive_interval' hint
        (by rw [Set.uIcc_of_le (by dsimp only [R]; linarith [show (2 : ℝ) ≤ x from hx])]; exact ⟨le_rfl, by dsimp only [R]; linarith [show (2 : ℝ) ≤ x from hx]⟩)
      rwa [Set.uIcc_of_le (by dsimp only [R]; linarith [show (2 : ℝ) ≤ x from hx])] at hprim
    have heq_on : ∀ y ∈ Set.Icc 2 R, Ftilde y =
        ∑ k ∈ Finset.Icc 1 N,
          ((ArithmeticFunction.moebius k : ℝ) / (k : ℝ)) *
            ∫ u in (2 : ℝ)..y, h k u := by
      intro y hy
      have hNy : ⌊Real.logb 2 y⌋₊ ≤ N :=
        (Nat.floor_mono (Real.logb_le_logb_of_le (by norm_num) (by linarith [hy.1]) hy.2)).trans (le_max_right _ _)
      rw [hF_trunc y N hy.1 hNy]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_Icc] at hk
      simp only [Pi]
      rw [Conjectures.TriangleLogSaving.B03aAux.pi_rpow_eq_integral f hf_cont k hk.1 y hy.1]
    have hcont_F_Icc : ContinuousOn Ftilde (Set.Icc 2 R) := hcont_sum.congr heq_on
    have hx_mem : x ∈ Set.Icc 2 R := ⟨hx, by dsimp only [R]; linarith⟩
    have hnhds : Set.Icc 2 R ∈ nhdsWithin x (Set.Ici 2) := by
      rw [mem_nhdsWithin]
      refine ⟨Set.Iio R, isOpen_Iio, by show x < x + 1; linarith, ?_⟩
      intro y hy
      exact ⟨hy.2, hy.1.le⟩
    exact (hcont_F_Icc x hx_mem).mono_of_mem_nhdsWithin hnhds
  have hunbd : ∀ M : ℝ, ∃ x : ℝ, 2 ≤ x ∧ M ≤ Ftilde x := by
    intro M
    let x := max 2 (Real.exp (10 * M + Real.log 2))
    refine ⟨x, le_max_left _ _, ?_⟩
    have hx2 : 2 ≤ x := le_max_left _ _
    let N := max 1 ⌊Real.logb 2 x⌋₊
    have hdiff := hF_diff 2 x N le_rfl hx2 (le_max_left _ _) (le_max_right _ _)
    rw [hF2, sub_zero] at hdiff
    have hint_lhs : IntervalIntegrable (fun u => (1 / 10 : ℝ) / u) MeasureTheory.volume 2 x := by
      have hcont_l : ContinuousOn (fun u => (1 / 10 : ℝ) / u) (Set.uIcc 2 x) := by
        rw [Set.uIcc_of_le hx2]
        exact ContinuousOn.div continuousOn_const continuousOn_id fun u hu => ne_of_gt (by linarith [hu.1])
      exact hcont_l.intervalIntegrable
    have hint_rhs : IntervalIntegrable
        (fun u => ∑ k ∈ Finset.Icc 1 N, ((ArithmeticFunction.moebius k : ℝ) / (k : ℝ)) * h k u)
        MeasureTheory.volume 2 x := by
      refine Conjectures.TriangleLogSaving.B03aAux.intervalIntegrable_finset_sum _ _ _ _ fun k hk => ?_
      rw [Finset.mem_Icc] at hk
      exact (Conjectures.TriangleLogSaving.B03aAux.h_intervalIntegrable f hf_cont k hk.1 2 x le_rfl hx2).const_mul _
    have hle_int : (∫ u in (2 : ℝ)..x, (1 / 10 : ℝ) / u) ≤ Ftilde x := by
      rw [hdiff]
      refine intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hx2 hint_lhs hint_rhs fun u hu => ?_
      have hlog_le : Real.log u ≤ u := by
        have := Real.log_le_sub_one_of_pos (by linarith [hu.1] : 0 < u)
        linarith
      have hlog_pos : 0 < Real.log u := Real.log_pos (by linarith [hu.1])
      have h1 : (1 / 10 : ℝ) / u ≤ (1 / 10 : ℝ) / Real.log u :=
        div_le_div_of_nonneg_left (by norm_num) hlog_pos hlog_le
      exact h1.trans (Conjectures.TriangleLogSaving.B03aAux.integrand_lower_bound f hf_bd N
        (le_max_left _ _) u hu.1)
    have heval : (∫ u in (2 : ℝ)..x, (1 / 10 : ℝ) / u) = (1 / 10 : ℝ) * (Real.log x - Real.log 2) := by
      have h1 : (∫ u in (2 : ℝ)..x, (1 / 10 : ℝ) / u) =
          (1 / 10 : ℝ) * ∫ u in (2 : ℝ)..x, u⁻¹ := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun u _ => by ring
      rw [h1, integral_inv_of_pos (by norm_num) (by linarith), Real.log_div (by linarith) (by norm_num)]
    have hlogx : 10 * M + Real.log 2 ≤ Real.log x := by
      have hle_exp : Real.exp (10 * M + Real.log 2) ≤ x := le_max_right _ _
      calc 10 * M + Real.log 2 = Real.log (Real.exp (10 * M + Real.log 2)) := (Real.log_exp _).symm
        _ ≤ Real.log x := Real.log_le_log (Real.exp_pos _) hle_exp
    linarith
  exact ⟨hcont, hmono, hF2, hunbd⟩
