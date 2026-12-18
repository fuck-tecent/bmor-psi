import Conjectures.TriangleLogSaving.Is3.Tests

namespace Conjectures.TriangleLogSaving.Is3Aux

-- ============================================================================
-- Section 3: Elementary Win-Win Perturbation Construction (Increment 3A)
-- ============================================================================

noncomputable def wFn (P : ℕ → Bool) (n : ℕ) : ℝ :=
  deltaFn P n * Real.log (n : ℝ)

noncomputable def E0Fn (m : ℕ) : ℝ :=
  Chebyshev.psi (m : ℝ) - (m : ℝ)

noncomputable def LLin (w : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ a ∈ Finset.Icc 1 N, w a * E0Fn (N - a)

def QQuad (w : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ a ∈ Finset.Icc 1 N, w a * ∑ b ∈ Finset.Icc 1 (N - a), w b

lemma sum_LFn_P0_sub_one_eq_E0Fn (m : ℕ) :
    (∑ b ∈ Finset.Icc 1 m, (LFn P0 b - 1)) = E0Fn m := by
  have h1 : (∑ b ∈ Finset.Icc 1 m, (LFn P0 b - 1)) =
      (∑ b ∈ Finset.Icc 1 m, ArithmeticFunction.vonMangoldt b) -
        ∑ _b ∈ Finset.Icc 1 m, (1 : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [LFn_P0_eq_vonMangoldt]
  have hIoc : Finset.Icc 1 m = Finset.Ioc 0 m := by ext x; simp; omega
  have hpsi : Chebyshev.psi (m : ℝ) = ∑ b ∈ Finset.Icc 1 m, ArithmeticFunction.vonMangoldt b := by
    rw [Chebyshev.psi, Nat.floor_natCast, hIoc]
  rw [h1, ← hpsi, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_one]
  rfl

theorem SFn_sub_P0_eq {P : ℕ → Bool} {X0 N : ℕ}
    (hX0 : 2 ≤ X0) (hagree : ∀ m ∈ Finset.Icc 2 X0, P m = P0 m)
    (hNX : N ≤ X0 * X0) :
    SFn (LFn P) N - SFn (LFn P0) N = 2 * LLin (wFn P) N + QQuad (wFn P) N := by
  let z0 : ℕ → ℝ := fun n => LFn P0 n - 1
  have hw_eq : ∀ n ∈ Finset.Icc 1 N, LFn P n - 1 = z0 n + wFn P n := by
    intro n hn
    obtain ⟨hn1, hnN⟩ := Finset.mem_Icc.mp hn
    have hsub := LFn_sub_P0_of_agree hX0 hagree hn1 (hnN.trans hNX)
    dsimp only [z0, wFn]
    linarith
  have hSP : SFn (LFn P) N =
      ∑ a ∈ Finset.Icc 1 N, (z0 a + wFn P a) *
        ∑ b ∈ Finset.Icc 1 (N - a), (z0 b + wFn P b) := by
    unfold SFn
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [hw_eq a ha]
    congr 1
    refine Finset.sum_congr rfl fun b hb => ?_
    have hb1 := (Finset.mem_Icc.mp hb).1
    have hbN : b ≤ N := (Finset.mem_Icc.mp hb).2.trans (Nat.sub_le N a)
    exact hw_eq b (Finset.mem_Icc.mpr ⟨hb1, hbN⟩)
  have hSP0 : SFn (LFn P0) N =
      ∑ a ∈ Finset.Icc 1 N, z0 a * ∑ b ∈ Finset.Icc 1 (N - a), z0 b := rfl
  rw [hSP, hSP0, ← Finset.sum_sub_distrib]
  have hexpand : ∀ a ∈ Finset.Icc 1 N,
      (z0 a + wFn P a) * (∑ b ∈ Finset.Icc 1 (N - a), (z0 b + wFn P b)) -
        z0 a * (∑ b ∈ Finset.Icc 1 (N - a), z0 b) =
      wFn P a * (∑ b ∈ Finset.Icc 1 (N - a), z0 b) +
        (∑ b ∈ Finset.Icc 1 (N - a), z0 a * wFn P b) +
        wFn P a * (∑ b ∈ Finset.Icc 1 (N - a), wFn P b) := by
    intro a _
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  rw [Finset.sum_congr rfl hexpand, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hswap : (∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 (N - a), z0 a * wFn P b) =
      ∑ b ∈ Finset.Icc 1 N, wFn P b * ∑ a ∈ Finset.Icc 1 (N - b), z0 a := by
    have h1 : (∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 (N - a), z0 a * wFn P b) =
        ∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 N, if a + b ≤ N then z0 a * wFn P b else 0 := by
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [← Finset.sum_filter]
      congr 1; ext b; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    have h2 : (∑ b ∈ Finset.Icc 1 N, wFn P b * ∑ a ∈ Finset.Icc 1 (N - b), z0 a) =
        ∑ b ∈ Finset.Icc 1 N, ∑ a ∈ Finset.Icc 1 N, if a + b ≤ N then z0 a * wFn P b else 0 := by
      refine Finset.sum_congr rfl fun b hb => ?_
      rw [Finset.mul_sum, ← Finset.sum_filter]
      refine (Finset.sum_congr ?_ fun a _ => mul_comm (wFn P b) (z0 a))
      ext a; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    rw [h1, h2, Finset.sum_comm]
  have hL : (∑ a ∈ Finset.Icc 1 N, wFn P a * ∑ b ∈ Finset.Icc 1 (N - a), z0 b) =
      LLin (wFn P) N := by
    unfold LLin
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [sum_LFn_P0_sub_one_eq_E0Fn]
  rw [hswap, hL]
  unfold QQuad
  ring

theorem good_AFn_of_perturbation {P : ℕ → Bool} {k : ℕ} (hk : 20 ≤ k)
    (hagree : ∀ m ≤ 2 ^ (20 * k - 1), P m = P0 m)
    (hDelta : ∀ u : ℕ, |∑ g ∈ Finset.Ioc (2 ^ (20 * k - 1)) u, deltaFn P g| ≤
      ((2 ^ (3 * k) : ℕ) : ℝ)) :
    (∀ n ∈ Finset.Icc 2 (2 ^ (19 * k)), P n = true ↔ Nat.Prime n) ∧
    (∀ x : ℝ, 1 ≤ x → x ≤ ((2 ^ (21 * k) : ℕ) : ℝ) → |AFn P x - x| ≤ 100 * x ^ (1 / 5 : ℝ)) := by
  let X0 := 2 ^ (19 * k)
  let Y0 := 2 ^ (20 * k - 1)
  have hXY : X0 ≤ Y0 := Nat.pow_le_pow_right (by norm_num) (by omega)
  refine ⟨?_, ?_⟩
  · intro n hn
    have hnY : n ≤ Y0 := (Finset.mem_Icc.mp hn).2.trans hXY
    rw [hagree n hnY]
    simp [P0]
  · intro x hx1 hxM
    have hX0_ge2 : 2 ≤ X0 := by
      calc 2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ (19 * k) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hMX2 : 2 ^ (21 * k) ≤ X0 * X0 := by
      dsimp only [X0]
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have hxX2 : x ≤ (X0 * X0 : ℕ) := hxM.trans (by exact_mod_cast hMX2)
    have hbound := AFn_bound_of_delta_bound hX0_ge2 hXY
      (fun m hm => hagree m (Finset.mem_Icc.mp hm).2)
      (by positivity) hDelta hx1 hxX2
    by_cases hxY : x ≤ (Y0 : ℝ)
    · have hflY : ⌊x⌋₊ ≤ Y0 := by
        have h1 : (⌊x⌋₊ : ℝ) ≤ (Y0 : ℝ) := (Nat.floor_le (by linarith)).trans hxY
        exact_mod_cast h1
      have hdiv0 : ⌊x⌋₊ / (Y0 + 1) = 0 := Nat.div_eq_zero_iff.mpr (Or.inr (by omega))
      rw [hdiv0, Nat.cast_zero, zero_mul, add_zero] at hbound
      have hrpow1 : (1 : ℝ) ≤ x ^ (1 / 5 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
      linarith
    · have hxY' : (Y0 : ℝ) < x := lt_of_not_ge hxY
      have hflM : ⌊x⌋₊ ≤ 2 ^ (21 * k) := by
        have h1 : (⌊x⌋₊ : ℝ) ≤ ((2 ^ (21 * k) : ℕ) : ℝ) := (Nat.floor_le (by linarith)).trans hxM
        exact_mod_cast h1
      have hdiv_le : ⌊x⌋₊ / (Y0 + 1) ≤ 2 ^ (k + 1) := by
        calc ⌊x⌋₊ / (Y0 + 1)
          _ ≤ 2 ^ (21 * k) / Y0 :=
              le_trans (Nat.div_le_div_right hflM)
                (Nat.div_le_div_left (Nat.le_succ Y0) (by positivity))
          _ = 2 ^ ((20 * k - 1) + (k + 1)) / 2 ^ (20 * k - 1) := by
              dsimp only [Y0]; congr 2; omega
          _ = 2 ^ (k + 1) := by
              rw [pow_add, Nat.mul_div_cancel_left _ (by positivity)]
      have hprod_le : ((⌊x⌋₊ / (Y0 + 1) : ℕ) : ℝ) * ((2 ^ (3 * k) : ℕ) : ℝ) ≤
          2 * ((2 ^ (4 * k) : ℕ) : ℝ) := by
        have h1 : (⌊x⌋₊ / (Y0 + 1)) * 2 ^ (3 * k) ≤ 2 * 2 ^ (4 * k) := by
          calc (⌊x⌋₊ / (Y0 + 1)) * 2 ^ (3 * k)
            _ ≤ 2 ^ (k + 1) * 2 ^ (3 * k) := Nat.mul_le_mul_right _ hdiv_le
            _ = 2 ^ (1 + 4 * k) := by rw [← pow_add]; congr 1; omega
            _ = 2 * 2 ^ (4 * k) := by rw [pow_add, pow_one]
        exact_mod_cast h1
      have hpow5 : ((2 ^ (4 * k - 1) : ℕ) : ℝ) ^ (5 : ℝ) ≤ x := by
        have hnat : (2 ^ (4 * k - 1)) ^ 5 ≤ Y0 := by
          dsimp only [Y0]
          rw [← pow_mul]
          exact Nat.pow_le_pow_right (by norm_num) (by omega)
        have hreal : (((2 ^ (4 * k - 1)) ^ 5 : ℕ) : ℝ) ≤ x :=
          (by exact_mod_cast hnat : (((2 ^ (4 * k - 1)) ^ 5 : ℕ) : ℝ) ≤ (Y0 : ℝ)).trans hxY'.le
        simpa [Real.rpow_natCast] using hreal
      have hrpow_ge : ((2 ^ (4 * k - 1) : ℕ) : ℝ) ≤ x ^ (1 / 5 : ℝ) := by
        have h1 := Real.rpow_le_rpow (by positivity) hpow5 (by norm_num : (0 : ℝ) ≤ 1 / 5)
        rw [← Real.rpow_mul (by positivity), show (5 : ℝ) * (1 / 5) = 1 by norm_num,
          Real.rpow_one] at h1
        exact h1
      have h2_4k : ((2 ^ (4 * k) : ℕ) : ℝ) = 2 * ((2 ^ (4 * k - 1) : ℕ) : ℝ) := by
        have hnat : 2 ^ (4 * k) = 2 * 2 ^ (4 * k - 1) := by
          conv_lhs => rw [show 4 * k = 1 + (4 * k - 1) by omega, pow_add, pow_one]
        exact_mod_cast hnat
      have h2_pos : (1 : ℝ) ≤ ((2 ^ (4 * k - 1) : ℕ) : ℝ) := by
        exact_mod_cast (Nat.one_le_pow _ 2 (by norm_num))
      linarith

lemma log_sub_log_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Real.log b - Real.log a ≤ (b - a) / a := by
  have hba : 0 < b / a := div_pos (lt_of_lt_of_le ha hab) ha
  rw [← Real.log_div (lt_of_lt_of_le ha hab).ne' ha.ne']
  calc Real.log (b / a)
    _ ≤ b / a - 1 := Real.log_le_sub_one_of_pos hba
    _ = (b - a) / a := by field_simp [ha.ne']

lemma abs_log_sub_log_le {c a b : ℝ} (hc : 0 < c) (hca : c ≤ a) (hcb : c ≤ b) :
    |Real.log a - Real.log b| ≤ |a - b| / c := by
  rcases le_total a b with hab | hba
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log (lt_of_lt_of_le hc hca) hab)),
      abs_of_nonpos (sub_nonpos.mpr hab), neg_sub, neg_sub]
    exact (log_sub_log_le (lt_of_lt_of_le hc hca) hab).trans
      (div_le_div_of_nonneg_left (sub_nonneg.mpr hab) hc hca)
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (lt_of_lt_of_le hc hcb) hba)),
      abs_of_nonneg (sub_nonneg.mpr hba)]
    exact (log_sub_log_le (lt_of_lt_of_le hc hcb) hba).trans
      (div_le_div_of_nonneg_left (sub_nonneg.mpr hba) hc hcb)

def blockFn (L1 r : ℕ) : Finset ℕ :=
  Finset.Icc (r * L1 + 2) ((r + 1) * L1 - 2)

def heavyBlocks (k : ℕ) : Finset ℕ :=
  let K0 := 2 ^ (16 * k)
  let L1 := 2 ^ (4 * k)
  let B := 2 ^ (3 * k)
  (Finset.Ico (K0 / 2) (3 * (K0 / 2))).filter fun r =>
    2 * B ≤ ((blockFn L1 r).filter Nat.Prime).card

theorem eventually_pnt_supply :
    ∀ᶠ k : ℕ in Filter.atTop,
      20 ≤ k ∧
      2 ^ (16 * k) ≤ (heavyBlocks k).card * (42 * k) ∧
      ∀ m : ℕ, m ≤ 2 ^ (20 * k + 1) →
        |E0Fn m| ≤ (1 / 100000 : ℝ) * ((2 ^ (20 * k + 1) : ℕ) : ℝ) := by
  have hpsi_ev : ∀ᶠ x : ℝ in Filter.atTop, |Chebyshev.psi x - x| ≤ (1 / 200000 : ℝ) * x := by
    have hlim := Chebyshev.tendsto_psi_div_atTop
    have hmem : Metric.ball (1 : ℝ) (1 / 200000) ∈ nhds (1 : ℝ) :=
      Metric.ball_mem_nhds 1 (by norm_num)
    filter_upwards [hlim.eventually hmem, Filter.eventually_ge_atTop (1 : ℝ)] with x hx hx1
    rw [Real.dist_eq] at hx
    have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx1
    have heq : Chebyshev.psi x / x - 1 = (Chebyshev.psi x - x) / x := by field_simp [hx_pos.ne']
    rw [heq, abs_div, abs_of_pos hx_pos] at hx
    exact (div_le_iff₀ hx_pos).mp hx.le
  obtain ⟨M_psi, hM_psi⟩ := Filter.eventually_atTop.mp hpsi_ev
  let M0 : ℝ := max 1 M_psi
  let C_psi : ℝ := Chebyshev.psi M0 + M0
  have hE0_all : ∀ m : ℕ, |E0Fn m| ≤ C_psi + (1 / 200000 : ℝ) * (m : ℝ) := by
    intro m
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hC_nn : 0 ≤ C_psi := add_nonneg (Chebyshev.psi_nonneg M0) (le_trans zero_le_one (le_max_left _ _))
    by_cases hmM : (m : ℝ) < M0
    · have hpsi_le : Chebyshev.psi (m : ℝ) ≤ Chebyshev.psi M0 := Chebyshev.psi_mono hmM.le
      have hpsi_nn : 0 ≤ Chebyshev.psi (m : ℝ) := Chebyshev.psi_nonneg (m : ℝ)
      unfold E0Fn
      have habs : |Chebyshev.psi (m : ℝ) - (m : ℝ)| ≤ C_psi := by
        dsimp only [C_psi]
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 200000) hm_nn]
    · have hmM' : M_psi ≤ (m : ℝ) := (le_max_right 1 M_psi).trans (le_of_not_gt hmM)
      have hb := hM_psi (m : ℝ) hmM'
      unfold E0Fn
      linarith
  have htheta_hi : ∀ᶠ x : ℝ in Filter.atTop, (11 / 12 : ℝ) * x ≤ Chebyshev.theta x := by
    have hmem : Metric.ball (1 : ℝ) (1 / 12) ∈ nhds (1 : ℝ) :=
      Metric.ball_mem_nhds 1 (by norm_num)
    filter_upwards [Chebyshev.tendsto_theta_div_atTop.eventually hmem,
      Filter.eventually_ge_atTop (1 : ℝ)] with x hx hx1
    rw [Real.dist_eq] at hx
    have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx1
    have h1 := (abs_lt.mp hx).1
    exact (le_div_iff₀ hx_pos).mp (by linarith)
  have htheta_lo : ∀ᶠ x : ℝ in Filter.atTop, Chebyshev.theta x ≤ (5 / 4 : ℝ) * x := by
    have hmem : Metric.ball (1 : ℝ) (1 / 4) ∈ nhds (1 : ℝ) :=
      Metric.ball_mem_nhds 1 (by norm_num)
    filter_upwards [Chebyshev.tendsto_theta_div_atTop.eventually hmem,
      Filter.eventually_ge_atTop (1 : ℝ)] with x hx hx1
    rw [Real.dist_eq] at hx
    have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx1
    have h1 := (abs_lt.mp hx).2
    exact (div_le_iff₀ hx_pos).mp (by linarith)
  obtain ⟨X_hi, hX_hi⟩ := Filter.eventually_atTop.mp htheta_hi
  obtain ⟨X_lo, hX_lo⟩ := Filter.eventually_atTop.mp htheta_lo
  have hpow_atTop : Filter.Tendsto (fun k : ℕ => ((2 ^ (20 * k - 1) : ℕ) : ℝ))
      Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop.mpr fun B_lim => ?_
    obtain ⟨m, hm⟩ := exists_nat_gt (max 0 B_lim)
    filter_upwards [Filter.eventually_ge_atTop (m + 1)] with k hk
    have h1 : m ≤ 2 ^ (20 * k - 1) := by
      calc m ≤ 20 * k - 1 := by omega
        _ ≤ 2 ^ (20 * k - 1) := (20 * k - 1).lt_two_pow_self.le
    have h2 : (m : ℝ) ≤ ((2 ^ (20 * k - 1) : ℕ) : ℝ) := by exact_mod_cast h1
    linarith [le_max_right (0 : ℝ) B_lim]
  filter_upwards [Filter.eventually_ge_atTop 20,
    hpow_atTop.eventually (Filter.eventually_ge_atTop (max (max X_hi X_lo) (200000 * C_psi)))]
    with k hk20 hk_large
  refine ⟨hk20, ?_, ?_⟩
  · let K0 := 2 ^ (16 * k)
    let L1 := 2 ^ (4 * k)
    let B := 2 ^ (3 * k)
    let Y0 := 2 ^ (20 * k - 1)
    have hY0_eq : Y0 = (K0 / 2) * L1 := by
      dsimp only [Y0, K0, L1]
      have hK : 2 ^ (16 * k) / 2 = 2 ^ (16 * k - 1) := by
        conv_lhs => rw [show 16 * k = (16 * k - 1) + 1 by omega, pow_add, pow_one,
          Nat.mul_div_cancel _ (by norm_num)]
      rw [hK, ← pow_add]
      congr 1; omega
    have h3Y0_ge : X_hi ≤ ((3 * Y0 : ℕ) : ℝ) := by
      have h1 : X_hi ≤ (Y0 : ℝ) := (le_trans (le_max_left _ _) (le_max_left _ _)).trans hk_large
      have hY_nn : (0 : ℝ) ≤ (Y0 : ℝ) := Nat.cast_nonneg Y0
      push_cast; linarith
    have hY0_ge : X_lo ≤ (Y0 : ℝ) :=
      (le_trans (le_max_right _ _) (le_max_left _ _)).trans hk_large
    have hth_diff : ((3 : ℝ) / 2) * (Y0 : ℝ) ≤
        Chebyshev.theta ((3 * Y0 : ℕ) : ℝ) - Chebyshev.theta (Y0 : ℝ) := by
      have h1 := hX_hi ((3 * Y0 : ℕ) : ℝ) h3Y0_ge
      have h2 := hX_lo (Y0 : ℝ) hY0_ge
      push_cast at h1 ⊢
      linarith
    have hth_sum : Chebyshev.theta ((3 * Y0 : ℕ) : ℝ) - Chebyshev.theta (Y0 : ℝ) =
        ∑ p ∈ (Finset.Ioc Y0 (3 * Y0)).filter Nat.Prime, Real.log (p : ℝ) := by
      rw [Chebyshev.theta, Chebyshev.theta, Nat.floor_natCast, Nat.floor_natCast,
        Finset.sum_filter, Finset.sum_filter]
      have hsub : Finset.Ioc 0 (3 * Y0) = Finset.Ioc 0 Y0 ∪ Finset.Ioc Y0 (3 * Y0) :=
        (Finset.Ioc_union_Ioc_eq_Ioc (Nat.zero_le Y0) (by omega)).symm
      rw [hsub, Finset.sum_union (Finset.Ioc_disjoint_Ioc_of_le le_rfl), add_sub_cancel_left,
        ← Finset.sum_filter]
    have hlog_ub : ∀ p ∈ (Finset.Ioc Y0 (3 * Y0)).filter Nat.Prime,
        Real.log (p : ℝ) ≤ (21 * k : ℝ) := by
      intro p hp
      have hp_le : p ≤ 2 ^ (20 * k + 1) := by
        have hp3 : p ≤ 3 * Y0 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2
        have h4Y : 4 * Y0 = 2 ^ (20 * k + 1) := by
          dsimp only [Y0]
          calc 4 * 2 ^ (20 * k - 1) = 2 ^ 2 * 2 ^ (20 * k - 1) := by norm_num
            _ = 2 ^ (2 + (20 * k - 1)) := (pow_add 2 2 _).symm
            _ = 2 ^ (20 * k + 1) := by congr 1; omega
        omega
      have hp_pos : (0 : ℝ) < (p : ℝ) :=
        Nat.cast_pos.mpr (Finset.mem_filter.mp hp).2.pos
      calc Real.log (p : ℝ)
        _ ≤ Real.log ((2 ^ (20 * k + 1) : ℕ) : ℝ) :=
            Real.log_le_log hp_pos (by exact_mod_cast hp_le)
        _ = (20 * k + 1 : ℝ) * Real.log 2 := by
            push_cast; rw [Real.log_pow]; push_cast; rfl
        _ ≤ (21 * k : ℝ) := by
            have hl2 : Real.log 2 ≤ 1 := Real.log_two_lt_d9.le.trans (by norm_num)
            have hk_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
            nlinarith
    have hprime_cnt_lb : ((3 : ℝ) / 2) * (Y0 : ℝ) ≤
        (((Finset.Ioc Y0 (3 * Y0)).filter Nat.Prime).card : ℝ) * (21 * k : ℝ) := by
      calc ((3 : ℝ) / 2) * (Y0 : ℝ)
        _ ≤ ∑ p ∈ (Finset.Ioc Y0 (3 * Y0)).filter Nat.Prime, Real.log (p : ℝ) := by
            rwa [← hth_sum]
        _ ≤ ∑ _p ∈ (Finset.Ioc Y0 (3 * Y0)).filter Nat.Prime, (21 * k : ℝ) :=
            Finset.sum_le_sum hlog_ub
        _ = (((Finset.Ioc Y0 (3 * Y0)).filter Nat.Prime).card : ℝ) * (21 * k : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    -- Cover Ioc Y0 (3 * Y0) by blocks r ∈ Ico (K0 / 2) (3 * (K0 / 2))
    let R_all := Finset.Ico (K0 / 2) (3 * (K0 / 2))
    have h3Y0_eq : 3 * Y0 = (3 * (K0 / 2)) * L1 := by rw [hY0_eq]; ring
    have hcover : ((Finset.Ioc Y0 (3 * Y0)).filter Nat.Prime) ⊆
        R_all.biUnion (fun r => (Finset.Ioc (r * L1) ((r + 1) * L1)).filter Nat.Prime) := by
      intro p hp
      obtain ⟨hp_ioc, hpr⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_Ioc.mp hp_ioc
      let r := (p - 1) / L1
      have hL1_pos : 0 < L1 := by positivity
      have hr_lo : K0 / 2 ≤ r := by
        rw [hY0_eq] at hp1
        exact (Nat.le_div_iff_mul_le hL1_pos).mpr (by omega)
      have hr_hi : r < 3 * (K0 / 2) := by
        rw [h3Y0_eq] at hp2
        exact (Nat.div_lt_iff_lt_mul hL1_pos).mpr (by omega)
      refine Finset.mem_biUnion.mpr ⟨r, Finset.mem_Ico.mpr ⟨hr_lo, hr_hi⟩, ?_⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩, hpr⟩
      · have h1 : r * L1 ≤ p - 1 := Nat.div_mul_le_self (p - 1) L1
        omega
      · have h2 : p - 1 < (r + 1) * L1 := by
          have := Nat.lt_div_mul_add hL1_pos (a := p - 1)
          dsimp only [r]
          nlinarith
        omega
    have hblock_plus4 : ∀ r ∈ R_all,
        ((Finset.Ioc (r * L1) ((r + 1) * L1)).filter Nat.Prime).card ≤
          ((blockFn L1 r).filter Nat.Prime).card + 3 := by
      intro r _
      have hL1_ge4 : 4 ≤ L1 := by
        dsimp only [L1]
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ (4 * k) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hsub : (Finset.Ioc (r * L1) ((r + 1) * L1)).filter Nat.Prime ⊆
          (blockFn L1 r).filter Nat.Prime ∪ {r * L1 + 1, (r + 1) * L1 - 1, (r + 1) * L1} := by
        intro p hp
        obtain ⟨hp_ioc, hpr⟩ := Finset.mem_filter.mp hp
        obtain ⟨hp1, hp2⟩ := Finset.mem_Ioc.mp hp_ioc
        by_cases hmid : r * L1 + 2 ≤ p ∧ p ≤ (r + 1) * L1 - 2
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hmid, hpr⟩)
        · refine Finset.mem_union_right _ ?_
          simp only [Finset.mem_insert, Finset.mem_singleton]; omega
      calc ((Finset.Ioc (r * L1) ((r + 1) * L1)).filter Nat.Prime).card
        _ ≤ ((blockFn L1 r).filter Nat.Prime ∪
              {r * L1 + 1, (r + 1) * L1 - 1, (r + 1) * L1}).card := Finset.card_le_card hsub
        _ ≤ ((blockFn L1 r).filter Nat.Prime).card +
              ({r * L1 + 1, (r + 1) * L1 - 1, (r + 1) * L1} : Finset ℕ).card :=
            Finset.card_union_le _ _
        _ ≤ ((blockFn L1 r).filter Nat.Prime).card + 3 := by
            have hc3 : ({r * L1 + 1, (r + 1) * L1 - 1, (r + 1) * L1} : Finset ℕ).card ≤ 3 :=
              (Finset.card_insert_le _ _).trans
                (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) 1)
            omega
    have hcard_ub : ((Finset.Ioc Y0 (3 * Y0)).filter Nat.Prime).card ≤
        (heavyBlocks k).card * L1 + K0 * (2 * B + 3) := by
      have hR_card : R_all.card = K0 := by
        dsimp only [R_all]
        rw [Nat.card_Ico]
        have hK_even : 2 ∣ K0 := ⟨2 ^ (16 * k - 1), by
          dsimp only [K0]
          conv_lhs => rw [show 16 * k = 1 + (16 * k - 1) by omega, pow_add, pow_one]⟩
        obtain ⟨m, hm⟩ := hK_even
        omega
      calc ((Finset.Ioc Y0 (3 * Y0)).filter Nat.Prime).card
        _ ≤ (R_all.biUnion (fun r =>
              (Finset.Ioc (r * L1) ((r + 1) * L1)).filter Nat.Prime)).card :=
            Finset.card_le_card hcover
        _ ≤ ∑ r ∈ R_all, ((Finset.Ioc (r * L1) ((r + 1) * L1)).filter Nat.Prime).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ r ∈ R_all, (((blockFn L1 r).filter Nat.Prime).card + 3) :=
            Finset.sum_le_sum hblock_plus4
        _ ≤ ∑ r ∈ R_all, ((if r ∈ heavyBlocks k then L1 else 0) + (2 * B + 3)) := by
            refine Finset.sum_le_sum fun r hr => ?_
            by_cases hh : r ∈ heavyBlocks k
            · simp only [hh, ↓reduceIte]
              have hle_L1 : ((blockFn L1 r).filter Nat.Prime).card ≤ L1 := by
                calc ((blockFn L1 r).filter Nat.Prime).card
                  _ ≤ (blockFn L1 r).card := Finset.card_filter_le _ _
                  _ ≤ L1 := by
                      have hL1_ge4 : 4 ≤ L1 := by
                        dsimp only [L1]
                        calc 4 = 2 ^ 2 := by norm_num
                          _ ≤ 2 ^ (4 * k) := Nat.pow_le_pow_right (by norm_num) (by omega)
                      simp only [blockFn, Nat.card_Icc]
                      have hmul_add : (r + 1) * L1 = r * L1 + L1 := by ring
                      omega
              omega
            · simp only [hh, ↓reduceIte]
              have hlt : ((blockFn L1 r).filter Nat.Prime).card < 2 * B := by
                simp only [heavyBlocks, Finset.mem_filter, not_and, not_le] at hh
                exact hh hr
              omega
        _ = (heavyBlocks k).card * L1 + K0 * (2 * B + 3) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, hR_card, smul_eq_mul,
              ← Finset.sum_filter]
            have hfilt : R_all.filter (· ∈ heavyBlocks k) = heavyBlocks k := by
              ext r; simp only [Finset.mem_filter, heavyBlocks]; tauto
            rw [hfilt, Finset.sum_const, smul_eq_mul]
    -- Combine lower bound and upper bound!
    have hlight_small : 2 * (K0 * (2 * B + 3) * (42 * k)) ≤ K0 * L1 := by
      have hB_ge3 : 3 ≤ B := by
        dsimp only [B]
        calc 3 ≤ 2 ^ 2 := by norm_num
          _ ≤ 2 ^ (3 * k) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hk_pow : 252 * k ≤ 2 ^ k := by
        have hind : ∀ n : ℕ, 20 ≤ n → 256 * n ≤ 2 ^ n := by
          intro n hn
          induction n, hn using Nat.le_induction with
          | base => norm_num
          | succ m _ ih =>
            calc 256 * (m + 1) ≤ 256 * m + 256 * m := by omega
              _ = 2 * (256 * m) := by ring
              _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 ih
              _ = 2 ^ (m + 1) := by ring
        have := hind k hk20
        omega
      have hsub : 2 * ((2 * B + 3) * (42 * k)) ≤ L1 := by
        calc 2 * ((2 * B + 3) * (42 * k))
          _ ≤ 2 * ((3 * B) * (42 * k)) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ (by omega))
          _ = B * (252 * k) := by ring
          _ ≤ 2 ^ (3 * k) * 2 ^ k := Nat.mul_le_mul_left B hk_pow
          _ = L1 := by dsimp only [L1]; rw [← pow_add]; congr 1; omega
      calc 2 * (K0 * (2 * B + 3) * (42 * k))
        _ = K0 * (2 * ((2 * B + 3) * (42 * k))) := by ring
        _ ≤ K0 * L1 := Nat.mul_le_mul_left K0 hsub
    have h2Y0_eq : 2 * Y0 = K0 * L1 := by
      have hK_even : 2 * (K0 / 2) = K0 := by
        dsimp only [K0]
        conv_lhs => rw [show 16 * k = (16 * k - 1) + 1 by omega, pow_add, pow_one,
          Nat.mul_div_cancel _ (by norm_num)]
        conv_rhs => rw [show 16 * k = 1 + (16 * k - 1) by omega, pow_add, pow_one]
      rw [hY0_eq]; nlinarith
    have hnat_lb : 3 * Y0 ≤ ((Finset.Ioc Y0 (3 * Y0)).filter Nat.Prime).card * (42 * k) := by
      have hr : ((3 * Y0 : ℕ) : ℝ) ≤
          ((((Finset.Ioc Y0 (3 * Y0)).filter Nat.Prime).card * (42 * k) : ℕ) : ℝ) := by
        push_cast; linarith
      exact_mod_cast hr
    have hcomb : K0 * L1 ≤ (heavyBlocks k).card * (42 * k) * L1 := by
      have h1 : 3 * Y0 ≤ ((heavyBlocks k).card * L1 + K0 * (2 * B + 3)) * (42 * k) :=
        hnat_lb.trans (Nat.mul_le_mul_right _ hcard_ub)
      nlinarith
    exact Nat.le_of_mul_le_mul_right hcomb (by positivity : 0 < L1)
  · intro m hm
    have hC_le : 200000 * C_psi ≤ ((2 ^ (20 * k - 1) : ℕ) : ℝ) :=
      (le_max_right _ _).trans hk_large
    have hN_ge : ((2 ^ (20 * k - 1) : ℕ) : ℝ) ≤ ((2 ^ (20 * k + 1) : ℕ) : ℝ) := by
      exact_mod_cast (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hm_le : (m : ℝ) ≤ ((2 ^ (20 * k + 1) : ℕ) : ℝ) := by exact_mod_cast hm
    have hb := hE0_all m
    linarith

-- ============================================================================
-- Section 3B-1: Universal Perturbation Builder & Case 1 (Symmetric Heavy Pairs)
-- ============================================================================

def mkPerturb (Add Rem : Finset ℕ) (n : ℕ) : Bool :=
  if n ∈ Add then true else if n ∈ Rem then false else P0 n

lemma deltaFn_mkPerturb {Add Rem : Finset ℕ} (hdisj : Disjoint Add Rem)
    (hAdd : ∀ c ∈ Add, ¬ Nat.Prime c) (hRem : ∀ p ∈ Rem, Nat.Prime p) (g : ℕ) :
    deltaFn (mkPerturb Add Rem) g =
      (if g ∈ Add then (1 : ℝ) else 0) - (if g ∈ Rem then (1 : ℝ) else 0) := by
  unfold deltaFn mkPerturb P0
  by_cases hgA : g ∈ Add
  · have hgR : g ∉ Rem := Finset.disjoint_left.mp hdisj hgA
    have hnp : ¬ Nat.Prime g := hAdd g hgA
    simp [hgA, hgR, hnp]
  · by_cases hgR : g ∈ Rem
    · have hp : Nat.Prime g := hRem g hgR
      simp [hgA, hgR, hp]
    · simp [hgA, hgR]

lemma good_of_balanced_intervals {ι : Type*} [DecidableEq ι]
    {k : ℕ} (hk : 20 ≤ k)
    (Idx : Finset ι) (lo hi : ι → ℕ) (Add_i Rem_i : ι → Finset ℕ)
    (hY_lo : ∀ i ∈ Idx, 2 ^ (20 * k - 1) < lo i)
    (h_sub_A : ∀ i ∈ Idx, Add_i i ⊆ Finset.Icc (lo i) (hi i))
    (h_sub_R : ∀ i ∈ Idx, Rem_i i ⊆ Finset.Icc (lo i) (hi i))
    (h_card_A : ∀ i ∈ Idx, (Add_i i).card = 2 ^ (3 * k))
    (h_card_R : ∀ i ∈ Idx, (Rem_i i).card = 2 ^ (3 * k))
    (h_disj_AR : ∀ i ∈ Idx, Disjoint (Add_i i) (Rem_i i))
    (h_nonov : ∀ i ∈ Idx, ∀ j ∈ Idx, i ≠ j → hi i < lo j ∨ hi j < lo i)
    (h_comp : ∀ i ∈ Idx, ∀ c ∈ Add_i i, ¬ Nat.Prime c)
    (h_prime : ∀ i ∈ Idx, ∀ p ∈ Rem_i i, Nat.Prime p) :
    let P := mkPerturb (Idx.biUnion Add_i) (Idx.biUnion Rem_i)
    (∀ n ∈ Finset.Icc 2 (2 ^ (19 * k)), P n = true ↔ Nat.Prime n) ∧
    (∀ x : ℝ, 1 ≤ x → x ≤ ((2 ^ (21 * k) : ℕ) : ℝ) → |AFn P x - x| ≤ 100 * x ^ (1 / 5 : ℝ)) := by
  let Add := Idx.biUnion Add_i
  let Rem := Idx.biUnion Rem_i
  let P := mkPerturb Add Rem
  let Y0 := 2 ^ (20 * k - 1)
  let B := 2 ^ (3 * k)
  have hIcc_disj : ∀ i ∈ Idx, ∀ j ∈ Idx, i ≠ j →
      Disjoint (Finset.Icc (lo i) (hi i)) (Finset.Icc (lo j) (hi j)) := by
    intro i hi_m j hj_m hij
    rw [Finset.disjoint_left]
    intro x hxi hxj
    have h1 := Finset.mem_Icc.mp hxi
    have h2 := Finset.mem_Icc.mp hxj
    rcases h_nonov i hi_m j hj_m hij with hlt | hlt <;> omega
  have hdisj_all : Disjoint Add Rem := by
    rw [Finset.disjoint_left]
    intro x hxA hxR
    obtain ⟨i, hi_m, hxiA⟩ := Finset.mem_biUnion.mp hxA
    obtain ⟨j, hj_m, hxjR⟩ := Finset.mem_biUnion.mp hxR
    by_cases hij : i = j
    · subst hij
      exact Finset.disjoint_left.mp (h_disj_AR i hi_m) hxiA hxjR
    · exact Finset.disjoint_left.mp (hIcc_disj i hi_m j hj_m hij)
        (h_sub_A i hi_m hxiA) (h_sub_R j hj_m hxjR)
  have hAdd_np : ∀ c ∈ Add, ¬ Nat.Prime c := by
    intro c hc
    obtain ⟨i, hi_m, hci⟩ := Finset.mem_biUnion.mp hc
    exact h_comp i hi_m c hci
  have hRem_p : ∀ p ∈ Rem, Nat.Prime p := by
    intro p hp
    obtain ⟨i, hi_m, hpi⟩ := Finset.mem_biUnion.mp hp
    exact h_prime i hi_m p hpi
  refine good_AFn_of_perturbation hk ?_ ?_
  · intro m hm
    have hmA : m ∉ Add := by
      intro hmem
      obtain ⟨i, hi_m, hmi⟩ := Finset.mem_biUnion.mp hmem
      have h1 := (Finset.mem_Icc.mp (h_sub_A i hi_m hmi)).1
      have h2 := hY_lo i hi_m
      omega
    have hmR : m ∉ Rem := by
      intro hmem
      obtain ⟨i, hi_m, hmi⟩ := Finset.mem_biUnion.mp hmem
      have h1 := (Finset.mem_Icc.mp (h_sub_R i hi_m hmi)).1
      have h2 := hY_lo i hi_m
      omega
    change mkPerturb Add Rem m = P0 m
    unfold mkPerturb
    simp only [hmA, hmR, ↓reduceIte]
  · intro u
    have hsum_eq : ∑ g ∈ Finset.Ioc Y0 u, deltaFn P g =
        (((Finset.Ioc Y0 u) ∩ Add).card : ℝ) - (((Finset.Ioc Y0 u) ∩ Rem).card : ℝ) := by
      have hcongr : ∑ g ∈ Finset.Ioc Y0 u, deltaFn P g =
          ∑ g ∈ Finset.Ioc Y0 u, ((if g ∈ Add then (1 : ℝ) else 0) -
            (if g ∈ Rem then (1 : ℝ) else 0)) :=
        Finset.sum_congr rfl fun g _ => deltaFn_mkPerturb hdisj_all hAdd_np hRem_p g
      rw [hcongr, Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
      have hfA : (Finset.Ioc Y0 u).filter (· ∈ Add) = Finset.Ioc Y0 u ∩ Add := by
        ext g; simp
      have hfR : (Finset.Ioc Y0 u).filter (· ∈ Rem) = Finset.Ioc Y0 u ∩ Rem := by
        ext g; simp
      rw [hfA, hfR, Finset.sum_const, Finset.sum_const, nsmul_one, nsmul_one]
    have hcardA_sum : ((Finset.Ioc Y0 u) ∩ Add).card =
        ∑ i ∈ Idx, ((Finset.Ioc Y0 u) ∩ Add_i i).card := by
      have hbi : Finset.Ioc Y0 u ∩ Add = Idx.biUnion (fun i => Finset.Ioc Y0 u ∩ Add_i i) := by
        ext x; simp only [Add, Finset.mem_inter, Finset.mem_biUnion]; tauto
      rw [hbi, Finset.card_biUnion]
      intro i hi_m j hj_m hij
      exact Disjoint.mono inf_le_right inf_le_right
        (Disjoint.mono (h_sub_A i hi_m) (h_sub_A j hj_m) (hIcc_disj i hi_m j hj_m hij))
    have hcardR_sum : ((Finset.Ioc Y0 u) ∩ Rem).card =
        ∑ i ∈ Idx, ((Finset.Ioc Y0 u) ∩ Rem_i i).card := by
      have hbi : Finset.Ioc Y0 u ∩ Rem = Idx.biUnion (fun i => Finset.Ioc Y0 u ∩ Rem_i i) := by
        ext x; simp only [Rem, Finset.mem_inter, Finset.mem_biUnion]; tauto
      rw [hbi, Finset.card_biUnion]
      intro i hi_m j hj_m hij
      exact Disjoint.mono inf_le_right inf_le_right
        (Disjoint.mono (h_sub_R i hi_m) (h_sub_R j hj_m) (hIcc_disj i hi_m j hj_m hij))
    rw [hsum_eq, hcardA_sum, hcardR_sum, Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
    let term : ι → ℝ := fun i =>
      (((Finset.Ioc Y0 u) ∩ Add_i i).card : ℝ) - (((Finset.Ioc Y0 u) ∩ Rem_i i).card : ℝ)
    have hterm_zero : ∀ i ∈ Idx, (hi i ≤ u ∨ u < lo i) → term i = 0 := by
      intro i hi_m hcase
      dsimp only [term]
      rcases hcase with hle | hlt
      · have hA_eq : Finset.Ioc Y0 u ∩ Add_i i = Add_i i := by
          refine Finset.inter_eq_right.mpr fun x hx => ?_
          have h1 := Finset.mem_Icc.mp (h_sub_A i hi_m hx)
          have h2 := hY_lo i hi_m
          exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
        have hR_eq : Finset.Ioc Y0 u ∩ Rem_i i = Rem_i i := by
          refine Finset.inter_eq_right.mpr fun x hx => ?_
          have h1 := Finset.mem_Icc.mp (h_sub_R i hi_m hx)
          have h2 := hY_lo i hi_m
          exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
        rw [hA_eq, hR_eq, h_card_A i hi_m, h_card_R i hi_m, sub_self]
      · have hA_emp : Finset.Ioc Y0 u ∩ Add_i i = ∅ := by
          ext x; simp only [Finset.mem_inter, Finset.mem_Ioc, Finset.notMem_empty, iff_false, not_and]
          intro hxu hxA
          have h1 := (Finset.mem_Icc.mp (h_sub_A i hi_m hxA)).1
          omega
        have hR_emp : Finset.Ioc Y0 u ∩ Rem_i i = ∅ := by
          ext x; simp only [Finset.mem_inter, Finset.mem_Ioc, Finset.notMem_empty, iff_false, not_and]
          intro hxu hxR
          have h1 := (Finset.mem_Icc.mp (h_sub_R i hi_m hxR)).1
          omega
        rw [hA_emp, hR_emp]; simp
    let Straddle := Idx.filter (fun i => lo i ≤ u ∧ u < hi i)
    have hsum_strad : ∑ i ∈ Idx, term i = ∑ i ∈ Straddle, term i := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun i hi_m hnot => ?_
      simp only [Straddle, Finset.mem_filter, hi_m, true_and, not_and_or, not_le, not_lt] at hnot
      exact hterm_zero i hi_m hnot.symm
    have hstrad_card : Straddle.card ≤ 1 := by
      refine Finset.card_le_one.mpr fun i hi_s j hj_s => ?_
      by_contra hij
      obtain ⟨hi_m, h1, h2⟩ := Finset.mem_filter.mp hi_s
      obtain ⟨hj_m, h3, h4⟩ := Finset.mem_filter.mp hj_s
      rcases h_nonov i hi_m j hj_m hij with hlt | hlt <;> omega
    have hterm_le : ∀ i ∈ Straddle, |term i| ≤ (B : ℝ) := by
      intro i hi_s
      have hi_m := (Finset.mem_filter.mp hi_s).1
      have hcA : ((Finset.Ioc Y0 u) ∩ Add_i i).card ≤ B :=
        (Finset.card_le_card Finset.inter_subset_right).trans (h_card_A i hi_m).le
      have hcR : ((Finset.Ioc Y0 u) ∩ Rem_i i).card ≤ B :=
        (Finset.card_le_card Finset.inter_subset_right).trans (h_card_R i hi_m).le
      have hcA_r : (((Finset.Ioc Y0 u) ∩ Add_i i).card : ℝ) ≤ (B : ℝ) := by exact_mod_cast hcA
      have hcR_r : (((Finset.Ioc Y0 u) ∩ Rem_i i).card : ℝ) ≤ (B : ℝ) := by exact_mod_cast hcR
      have h0A : (0 : ℝ) ≤ (((Finset.Ioc Y0 u) ∩ Add_i i).card : ℝ) := Nat.cast_nonneg _
      have h0R : (0 : ℝ) ≤ (((Finset.Ioc Y0 u) ∩ Rem_i i).card : ℝ) := Nat.cast_nonneg _
      dsimp only [term]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    change |∑ i ∈ Idx, term i| ≤ (B : ℝ)
    rw [hsum_strad]
    calc |∑ i ∈ Straddle, term i|
      _ ≤ ∑ i ∈ Straddle, |term i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ Straddle, (B : ℝ) := Finset.sum_le_sum hterm_le
      _ = (Straddle.card : ℝ) * (B : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 1 * (B : ℝ) := by
          have h1 : (Straddle.card : ℝ) ≤ 1 := by exact_mod_cast hstrad_card
          exact mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (B : ℝ) := one_mul _

def primesB (k r : ℕ) : Finset ℕ :=
  let L1 := 2 ^ (4 * k)
  let B := 2 ^ (3 * k)
  let S := (blockFn L1 r).filter Nat.Prime
  if h : B ≤ S.card then
    (Finset.univ : Finset (Fin B)).image
      (fun j => S.orderEmbOfFin rfl ⟨j.val, lt_of_lt_of_le j.isLt h⟩)
  else ∅

def compsB (k r : ℕ) : Finset ℕ :=
  (primesB k r).image (· + 1)

lemma primesB_compsB_props {k r : ℕ} (hk : 20 ≤ k) (hr_lo : 1 ≤ r)
    (hheavy : 2 ^ (3 * k) ≤ ((blockFn (2 ^ (4 * k)) r).filter Nat.Prime).card) :
    let L1 := 2 ^ (4 * k)
    let B := 2 ^ (3 * k)
    primesB k r ⊆ blockFn L1 r ∧
    compsB k r ⊆ blockFn L1 r ∧
    (primesB k r).card = B ∧
    (compsB k r).card = B ∧
    Disjoint (primesB k r) (compsB k r) ∧
    (∀ p ∈ primesB k r, Nat.Prime p) ∧
    (∀ c ∈ compsB k r, ¬ Nat.Prime c) := by
  let L1 := 2 ^ (4 * k)
  let B := 2 ^ (3 * k)
  let S := (blockFn L1 r).filter Nat.Prime
  have hp_def : primesB k r = (Finset.univ : Finset (Fin B)).image
      (fun j => S.orderEmbOfFin rfl ⟨j.val, lt_of_lt_of_le j.isLt hheavy⟩) := by
    simp [primesB, L1, B, S, hheavy]
  have hp_sub_S : primesB k r ⊆ S := by
    intro x hx
    rw [hp_def] at hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
    exact S.orderEmbOfFin_mem rfl _
  have hp_sub : primesB k r ⊆ blockFn L1 r :=
    hp_sub_S.trans (Finset.filter_subset _ _)
  have hp_prime : ∀ p ∈ primesB k r, Nat.Prime p :=
    fun p hp => (Finset.mem_filter.mp (hp_sub_S hp)).2
  have hp_card : (primesB k r).card = B := by
    rw [hp_def, Finset.card_image_of_injective]
    · simp
    · intro j1 j2 hj
      have hinj := (S.orderEmbOfFin rfl).injective hj
      exact Fin.ext (Fin.mk.inj hinj)
  have hL1_even : 2 ∣ L1 := ⟨2 ^ (4 * k - 1), by
    dsimp only [L1]
    conv_lhs => rw [show 4 * k = 1 + (4 * k - 1) by omega, pow_add, pow_one]⟩
  have hL1_ge16 : 16 ≤ L1 := by
    dsimp only [L1]
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ (4 * k) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hc_not_prime : ∀ c ∈ compsB k r, ¬ Nat.Prime c := by
    intro c hc
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hc
    have hpr : Nat.Prime p := hp_prime p hp
    have hp_blk := Finset.mem_Icc.mp (hp_sub hp)
    have hp_gt2 : 2 < p := by nlinarith
    have hp_odd : ¬ 2 ∣ p := fun hd => by
      have heq := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hpr).mp hd
      omega
    have hc_even : 2 ∣ p + 1 := by omega
    intro hc_pr
    have heq := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hc_pr).mp hc_even
    omega
  have hc_sub : compsB k r ⊆ blockFn L1 r := by
    intro c hc
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hc
    have hpr : Nat.Prime p := hp_prime p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_Icc.mp (hp_sub hp)
    have hp_ne_end : p ≠ (r + 1) * L1 - 2 := by
      intro heq
      obtain ⟨m, hm⟩ := hL1_even
      have hev1 : 2 ∣ (r + 1) * L1 := ⟨(r + 1) * m, by rw [hm]; ring⟩
      have heven : 2 ∣ (r + 1) * L1 - 2 := Nat.dvd_sub hev1 ⟨1, rfl⟩
      rw [← heq] at heven
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hpr).mp heven
      nlinarith
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hc_card : (compsB k r).card = B := by
    unfold compsB
    rw [Finset.card_image_of_injective _ (fun a b hab => by omega), hp_card]
  have hdisj : Disjoint (primesB k r) (compsB k r) := by
    rw [Finset.disjoint_left]
    intro x hxp hxc
    exact hc_not_prime x hxc (hp_prime x hxp)
  exact ⟨hp_sub, hc_sub, hp_card, hc_card, hdisj, hp_prime, hc_not_prime⟩

lemma mul_add_sub_two_lt_mul_add_two {a b L1 : ℕ} (hL1 : 4 ≤ L1) (hab : a < b) :
    (a + 1) * L1 - 2 < b * L1 + 2 := by
  have hle : (a + 1) * L1 ≤ b * L1 := Nat.mul_le_mul_right L1 hab
  have hge4 : 4 ≤ (a + 1) * L1 := le_trans hL1 (Nat.le_mul_of_pos_left L1 (by omega))
  omega

lemma blockFn_disjoint_of_lt {L1 a b : ℕ} (hL1 : 4 ≤ L1) (hab : a < b) :
    Disjoint (blockFn L1 a) (blockFn L1 b) := by
  rw [Finset.disjoint_left]
  intro x hxa hxb
  have h1 := (Finset.mem_Icc.mp hxa).2
  have h2 := (Finset.mem_Icc.mp hxb).1
  have h3 := mul_add_sub_two_lt_mul_add_two hL1 hab
  omega

lemma wFn_mkPerturb_mul_sum {Add Rem S : Finset ℕ} (hdisj : Disjoint Add Rem)
    (hAdd_sub : Add ⊆ S) (hRem_sub : Rem ⊆ S)
    (hAdd : ∀ c ∈ Add, ¬ Nat.Prime c) (hRem : ∀ p ∈ Rem, Nat.Prime p)
    (g : ℕ → ℝ) :
    ∑ a ∈ S, wFn (mkPerturb Add Rem) a * g a =
      (∑ c ∈ Add, Real.log (c : ℝ) * g c) - (∑ p ∈ Rem, Real.log (p : ℝ) * g p) := by
  have hcongr : ∑ a ∈ S, wFn (mkPerturb Add Rem) a * g a =
      ∑ a ∈ S, ((if a ∈ Add then Real.log (a : ℝ) * g a else 0) -
        (if a ∈ Rem then Real.log (a : ℝ) * g a else 0)) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    unfold wFn
    rw [deltaFn_mkPerturb hdisj hAdd hRem]
    by_cases haA : a ∈ Add <;> by_cases haR : a ∈ Rem <;>
      simp [haA, haR, one_mul, zero_mul]
  rw [hcongr, Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
  have hfA : S.filter (· ∈ Add) = Add :=
    Finset.ext fun x => ⟨fun hx => (Finset.mem_filter.mp hx).2,
      fun hx => Finset.mem_filter.mpr ⟨hAdd_sub hx, hx⟩⟩
  have hfR : S.filter (· ∈ Rem) = Rem :=
    Finset.ext fun x => ⟨fun hx => (Finset.mem_filter.mp hx).2,
      fun hx => Finset.mem_filter.mpr ⟨hRem_sub hx, hx⟩⟩
  rw [hfA, hfR]

lemma case1_block_lin_diff_le {k r : ℕ} (hk : 20 ≤ k)
    (hr_lo : 2 ^ (16 * k) / 2 ≤ r) (hr_hi : r < 3 * (2 ^ (16 * k) / 2))
    (hheavy : 2 ^ (3 * k) ≤ ((blockFn (2 ^ (4 * k)) r).filter Nat.Prime).card)
    (hE0 : ∀ m : ℕ, m ≤ 2 ^ (20 * k + 1) → |E0Fn m| ≤ ((2 ^ (20 * k + 1) : ℕ) : ℝ)) :
    let N : ℕ := 2 ^ (20 * k + 1)
    let B : ℕ := 2 ^ (3 * k)
    |(∑ c ∈ compsB k r, Real.log (c : ℝ) * E0Fn (N - c)) -
      (∑ p ∈ primesB k r, Real.log (p : ℝ) * E0Fn (N - p))| ≤
      500 * (k : ℝ) ^ 2 * (B : ℝ) := by
  intro N B
  let K0 : ℕ := 2 ^ (16 * k)
  let L1 : ℕ := 2 ^ (4 * k)
  let Y0 : ℕ := 2 ^ (20 * k - 1)
  have hY0_eq : Y0 = (K0 / 2) * L1 := by
    dsimp only [Y0, K0, L1]
    have hK : 2 ^ (16 * k) / 2 = 2 ^ (16 * k - 1) := by
      conv_lhs => rw [show 16 * k = (16 * k - 1) + 1 by omega, pow_add, pow_one,
        Nat.mul_div_cancel _ (by norm_num)]
    rw [hK, ← pow_add]; congr 1; omega
  have hN_4Y : N = 4 * Y0 := by
    dsimp only [N, Y0]
    calc 2 ^ (20 * k + 1) = 2 ^ 2 * 2 ^ (20 * k - 1) := by
          rw [← pow_add]; congr 1; omega
      _ = 4 * 2 ^ (20 * k - 1) := by norm_num
  have hr1 : 1 ≤ r := by
    have : 2 ≤ K0 := by
      dsimp only [K0]
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (16 * k) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  obtain ⟨hp_sub, _, hp_card, _, _, _, _⟩ := primesB_compsB_props hk hr1 hheavy
  have hsum_img : ∑ c ∈ compsB k r, Real.log (c : ℝ) * E0Fn (N - c) =
      ∑ p ∈ primesB k r, Real.log ((p + 1 : ℕ) : ℝ) * E0Fn (N - (p + 1)) := by
    unfold compsB
    exact Finset.sum_image (fun a _ b _ hab => by omega)
  rw [hsum_img, ← Finset.sum_sub_distrib]
  have hterm_le : ∀ p ∈ primesB k r,
      |Real.log ((p + 1 : ℕ) : ℝ) * E0Fn (N - (p + 1)) - Real.log (p : ℝ) * E0Fn (N - p)| ≤
        500 * (k : ℝ) ^ 2 := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_Icc.mp (hp_sub hp)
    have hp_gt_Y0 : Y0 < p := by
      rw [hY0_eq]
      have hmul : (K0 / 2) * L1 ≤ r * L1 := Nat.mul_le_mul_right L1 hr_lo
      dsimp only [L1] at hmul ⊢
      omega
    have hp1_lt_N : p + 1 < N := by
      have h3Y0 : 3 * Y0 = (3 * (K0 / 2)) * L1 := by rw [hY0_eq]; ring
      have hr1_le : (r + 1) * L1 ≤ (3 * (K0 / 2)) * L1 := Nat.mul_le_mul_right L1 hr_hi
      have hL1_4 : 4 ≤ L1 := by
        dsimp only [L1]
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ (4 * k) := Nat.pow_le_pow_right (by norm_num) (by omega)
      dsimp only [L1] at hp2 h3Y0 hr1_le hL1_4
      omega
    have hE0_step : E0Fn (N - p) - E0Fn (N - (p + 1)) =
        ArithmeticFunction.vonMangoldt (N - p) - 1 := by
      let m := N - (p + 1)
      have hNp : N - p = m + 1 := by omega
      rw [hNp, ← sum_LFn_P0_sub_one_eq_E0Fn (m + 1), ← sum_LFn_P0_sub_one_eq_E0Fn m]
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x; simp; omega
      rw [hIcc, Finset.sum_insert (by simp), LFn_P0_eq_vonMangoldt]
      ring
    have hlogN_le : Real.log (N : ℝ) ≤ 21 * (k : ℝ) := by
      dsimp only [N]
      push_cast; rw [Real.log_pow]
      have hl2 : Real.log 2 ≤ 1 := Real.log_two_lt_d9.le.trans (by norm_num)
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
      push_cast; nlinarith
    have hstep_abs : |E0Fn (N - (p + 1)) - E0Fn (N - p)| ≤ 22 * (k : ℝ) := by
      have hvm_nn : 0 ≤ ArithmeticFunction.vonMangoldt (N - p) :=
        ArithmeticFunction.vonMangoldt_nonneg
      have hvm_le : ArithmeticFunction.vonMangoldt (N - p) ≤ 21 * (k : ℝ) := by
        calc ArithmeticFunction.vonMangoldt (N - p)
          _ ≤ Real.log ((N - p : ℕ) : ℝ) := ArithmeticFunction.vonMangoldt_le_log
          _ ≤ Real.log (N : ℝ) := Real.log_le_log (by exact_mod_cast (by omega : 0 < N - p))
                (by exact_mod_cast (Nat.sub_le N p))
          _ ≤ 21 * (k : ℝ) := hlogN_le
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
      rw [abs_sub_comm, hE0_step]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hlogp_nn : 0 ≤ Real.log (p : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
    have hlogp_le : Real.log (p : ℝ) ≤ 21 * (k : ℝ) :=
      (Real.log_le_log (by exact_mod_cast (by omega : 0 < p))
        (by exact_mod_cast (by omega : p ≤ N))).trans hlogN_le
    have hlog_diff : |Real.log ((p + 1 : ℕ) : ℝ) - Real.log (p : ℝ)| ≤ 4 / (N : ℝ) := by
      have hY0_pos : (0 : ℝ) < (Y0 : ℝ) := by positivity
      have hb := @abs_log_sub_log_le (Y0 : ℝ) ((p + 1 : ℕ) : ℝ) (p : ℝ) hY0_pos
        (by exact_mod_cast (by omega : Y0 ≤ p + 1))
        (by exact_mod_cast (by omega : Y0 ≤ p))
      have hsub1 : |((p + 1 : ℕ) : ℝ) - (p : ℝ)| = 1 := by push_cast; norm_num
      have h4Y : (N : ℝ) = 4 * (Y0 : ℝ) := by exact_mod_cast hN_4Y
      rw [hsub1] at hb
      calc |Real.log ((p + 1 : ℕ) : ℝ) - Real.log (p : ℝ)|
        _ ≤ 1 / (Y0 : ℝ) := hb
        _ = 4 / (N : ℝ) := by rw [h4Y]; field_simp [hY0_pos.ne']
    have hE0_le : |E0Fn (N - (p + 1))| ≤ (N : ℝ) := hE0 _ (Nat.sub_le N _)
    have hsplit : Real.log ((p + 1 : ℕ) : ℝ) * E0Fn (N - (p + 1)) - Real.log (p : ℝ) * E0Fn (N - p) =
        Real.log (p : ℝ) * (E0Fn (N - (p + 1)) - E0Fn (N - p)) +
          (Real.log ((p + 1 : ℕ) : ℝ) - Real.log (p : ℝ)) * E0Fn (N - (p + 1)) := by ring
    rw [hsplit]
    have hp_part1 : |Real.log (p : ℝ) * (E0Fn (N - (p + 1)) - E0Fn (N - p))| ≤
        462 * (k : ℝ) ^ 2 := by
      rw [abs_mul, abs_of_nonneg hlogp_nn]
      calc Real.log (p : ℝ) * |E0Fn (N - (p + 1)) - E0Fn (N - p)|
        _ ≤ (21 * (k : ℝ)) * (22 * (k : ℝ)) :=
            mul_le_mul hlogp_le hstep_abs (abs_nonneg _) (by positivity)
        _ = 462 * (k : ℝ) ^ 2 := by ring
    have hp_part2 : |(Real.log ((p + 1 : ℕ) : ℝ) - Real.log (p : ℝ)) * E0Fn (N - (p + 1))| ≤ 4 := by
      have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
      rw [abs_mul]
      calc |Real.log ((p + 1 : ℕ) : ℝ) - Real.log (p : ℝ)| * |E0Fn (N - (p + 1))|
        _ ≤ (4 / (N : ℝ)) * (N : ℝ) :=
            mul_le_mul hlog_diff hE0_le (abs_nonneg _) (by positivity)
        _ = 4 := div_mul_cancel₀ 4 hN_pos.ne'
    have hk1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
      nlinarith
    calc |Real.log (p : ℝ) * (E0Fn (N - (p + 1)) - E0Fn (N - p)) +
            (Real.log ((p + 1 : ℕ) : ℝ) - Real.log (p : ℝ)) * E0Fn (N - (p + 1))|
      _ ≤ |Real.log (p : ℝ) * (E0Fn (N - (p + 1)) - E0Fn (N - p))| +
            |(Real.log ((p + 1 : ℕ) : ℝ) - Real.log (p : ℝ)) * E0Fn (N - (p + 1))| :=
          abs_add_le _ _
      _ ≤ 462 * (k : ℝ) ^ 2 + 4 := add_le_add hp_part1 hp_part2
      _ ≤ 500 * (k : ℝ) ^ 2 := by linarith
  have hp_card' : (primesB k r).card = B := hp_card
  calc |∑ p ∈ primesB k r, (Real.log ((p + 1 : ℕ) : ℝ) * E0Fn (N - (p + 1)) -
          Real.log (p : ℝ) * E0Fn (N - p))|
    _ ≤ ∑ p ∈ primesB k r, |Real.log ((p + 1 : ℕ) : ℝ) * E0Fn (N - (p + 1)) -
          Real.log (p : ℝ) * E0Fn (N - p)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p ∈ primesB k r, 500 * (k : ℝ) ^ 2 := Finset.sum_le_sum hterm_le
    _ = 500 * (k : ℝ) ^ 2 * (B : ℝ) := by
        rw [Finset.sum_const, hp_card', nsmul_eq_mul]; ring

lemma sum_disjoint_Ico_lengths_le {T_tup lo_b hi_b : ℕ}
    (a b : Fin T_tup → ℕ)
    (h_bounds : ∀ t : Fin T_tup, lo_b ≤ a t ∧ a t ≤ b t ∧ b t < hi_b)
    (h_disj : ∀ s t : Fin T_tup, s ≠ t → Disjoint (Finset.Ico (a s) (b s + 1))
      (Finset.Ico (a t) (b t + 1))) :
    (∑ t : Fin T_tup, (b t + 1 - a t)) ≤ hi_b - lo_b := by
  have hcard : ∀ t : Fin T_tup, (Finset.Ico (a t) (b t + 1)).card = b t + 1 - a t :=
    fun t => Nat.card_Ico _ _
  simp_rw [← hcard]
  rw [← Finset.card_biUnion (fun s _ t _ hst => h_disj s t hst)]
  have hsub : Finset.univ.biUnion (fun t : Fin T_tup => Finset.Ico (a t) (b t + 1)) ⊆
      Finset.Ico lo_b hi_b := by
    intro x hx
    obtain ⟨t, _, hxt⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨hx1, hx2⟩ := Finset.mem_Ico.mp hxt
    obtain ⟨hb1, _, hb3⟩ := h_bounds t
    exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Ico])

lemma QQuad_four_tuple_lb {K0 L1 N B k T_tup : ℕ}
    (hN_eq : N = 2 * K0 * L1) (hL1 : 16 ≤ L1) (hk : 20 ≤ k)
    (r1 r2 r3 r4 : Fin T_tup → ℕ)
    (hr_ord : ∀ t : Fin T_tup, K0 / 2 ≤ r1 t ∧ r1 t < r2 t ∧ r2 t < r3 t ∧
      r3 t < r4 t ∧ r4 t < K0)
    (hr_step : ∀ s t : Fin T_tup, s < t → r4 s < r1 t)
    (w : ℕ → ℝ)
    (hw_supp : ∀ n : ℕ, w n ≠ 0 → ∃ t : Fin T_tup,
      n ∈ blockFn L1 (r1 t) ∨ n ∈ blockFn L1 (r3 t) ∨
      n ∈ blockFn L1 (2 * K0 - 1 - r4 t) ∨ n ∈ blockFn L1 (2 * K0 - 1 - r2 t))
    (hbs_lo_sum : (∑ t : Fin T_tup, |(∑ a ∈ blockFn L1 (r1 t), w a) +
      (∑ a ∈ blockFn L1 (r3 t), w a)|) ≤ 2 * (B : ℝ))
    (hbs_hi_sum : (∑ t : Fin T_tup, |(∑ a ∈ blockFn L1 (2 * K0 - 1 - r4 t), w a) +
      (∑ a ∈ blockFn L1 (2 * K0 - 1 - r2 t), w a)|) ≤ 2 * (B : ℝ))
    (hbs_r1_ub : ∀ t : Fin T_tup, |∑ a ∈ blockFn L1 (r1 t), w a| ≤ (B : ℝ) * (21 * (k : ℝ)))
    (hbs_diag_lb : ∀ t : Fin T_tup, ((B : ℝ) * (9 * (k : ℝ))) ^ 2 ≤
      (∑ a ∈ blockFn L1 (r3 t), w a) * (∑ a ∈ blockFn L1 (2 * K0 - 1 - r4 t), w a)) :
    2 * (T_tup : ℝ) * ((B : ℝ) * (9 * (k : ℝ))) ^ 2 - 100 * (k : ℝ) * (B : ℝ) ^ 2 ≤
      QQuad w N := by
  let r2' : Fin T_tup → ℕ := fun t => 2 * K0 - 1 - r2 t
  let r4' : Fin T_tup → ℕ := fun t => 2 * K0 - 1 - r4 t
  let blkOf : Fin 4 × Fin T_tup → ℕ := fun ⟨c, t⟩ =>
    if c.val = 0 then r1 t
    else if c.val = 1 then r3 t
    else if c.val = 2 then r4' t
    else r2' t
  have hblk_lt_2K0 : ∀ idx : Fin 4 × Fin T_tup, blkOf idx < 2 * K0 := by
    rintro ⟨⟨c, hc⟩, t⟩
    obtain ⟨h1, h2, h3, h4, h5⟩ := hr_ord t
    interval_cases c <;> simp only [blkOf, r4', r2', ↓reduceIte, Nat.reduceEqDiff] <;> omega
  have hblk_inj : Function.Injective blkOf := by
    rintro ⟨⟨c1, hc1⟩, t1⟩ ⟨⟨c2, hc2⟩, t2⟩ heq
    obtain ⟨_, h1b, h1c, h1d, h1e⟩ := hr_ord t1
    obtain ⟨_, h2b, h2c, h2d, h2e⟩ := hr_ord t2
    interval_cases c1 <;> interval_cases c2 <;>
      simp only [blkOf, r4', r2', ↓reduceIte, Nat.reduceEqDiff] at heq
    · have ht : t1 = t2 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with h | h
        · have := hr_step t1 t2 h; omega
        · have := hr_step t2 t1 h; omega
      subst ht; rfl
    · exfalso
      rcases lt_trichotomy t1 t2 with h | rfl | h
      · have := hr_step t1 t2 h; omega
      · omega
      · have := hr_step t2 t1 h; omega
    · omega
    · omega
    · exfalso
      rcases lt_trichotomy t1 t2 with h | rfl | h
      · have := hr_step t1 t2 h; omega
      · omega
      · have := hr_step t2 t1 h; omega
    · have ht : t1 = t2 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with h | h
        · have := hr_step t1 t2 h; omega
        · have := hr_step t2 t1 h; omega
      subst ht; rfl
    · omega
    · omega
    · omega
    · omega
    · have ht : t1 = t2 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with h | h
        · have := hr_step t1 t2 h; omega
        · have := hr_step t2 t1 h; omega
      subst ht; rfl
    · exfalso
      rcases lt_trichotomy t1 t2 with h | rfl | h
      · have := hr_step t1 t2 h; omega
      · omega
      · have := hr_step t2 t1 h; omega
    · omega
    · omega
    · exfalso
      rcases lt_trichotomy t1 t2 with h | rfl | h
      · have := hr_step t1 t2 h; omega
      · omega
      · have := hr_step t2 t1 h; omega
    · have ht : t1 = t2 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with h | h
        · have := hr_step t1 t2 h; omega
        · have := hr_step t2 t1 h; omega
      subst ht; rfl
  have hblk_no_refl : ∀ i j : Fin 4 × Fin T_tup, blkOf i + blkOf j ≠ 2 * K0 - 1 := by
    rintro ⟨⟨c1, hc1⟩, t1⟩ ⟨⟨c2, hc2⟩, t2⟩ heq
    obtain ⟨_, h1b, h1c, h1d, h1e⟩ := hr_ord t1
    obtain ⟨_, h2b, h2c, h2d, h2e⟩ := hr_ord t2
    interval_cases c1 <;> interval_cases c2 <;>
      simp only [blkOf, r4', r2', ↓reduceIte, Nat.reduceEqDiff] at heq
    · omega
    · omega
    · rcases lt_trichotomy t1 t2 with h | rfl | h
      · have := hr_step t1 t2 h; omega
      · omega
      · have := hr_step t2 t1 h; omega
    · rcases lt_trichotomy t1 t2 with h | rfl | h
      · have := hr_step t1 t2 h; omega
      · omega
      · have := hr_step t2 t1 h; omega
    · omega
    · omega
    · rcases lt_trichotomy t1 t2 with h | rfl | h
      · have := hr_step t1 t2 h; omega
      · omega
      · have := hr_step t2 t1 h; omega
    · rcases lt_trichotomy t1 t2 with h | rfl | h
      · have := hr_step t1 t2 h; omega
      · omega
      · have := hr_step t2 t1 h; omega
    · rcases lt_trichotomy t1 t2 with h | rfl | h
      · have := hr_step t1 t2 h; omega
      · omega
      · have := hr_step t2 t1 h; omega
    · rcases lt_trichotomy t1 t2 with h | rfl | h
      · have := hr_step t1 t2 h; omega
      · omega
      · have := hr_step t2 t1 h; omega
    · omega
    · omega
    · rcases lt_trichotomy t1 t2 with h | rfl | h
      · have := hr_step t1 t2 h; omega
      · omega
      · have := hr_step t2 t1 h; omega
    · rcases lt_trichotomy t1 t2 with h | rfl | h
      · have := hr_step t1 t2 h; omega
      · omega
      · have := hr_step t2 t1 h; omega
    · omega
    · omega
  let U_all := (Finset.univ : Finset (Fin 4 × Fin T_tup)).biUnion (fun idx => blockFn L1 (blkOf idx))
  have hU_sub_N : U_all ⊆ Finset.Icc 1 N := by
    intro x hx
    obtain ⟨idx, _, hxi⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨hx1, hx2⟩ := Finset.mem_Icc.mp hxi
    have hb2 := hblk_lt_2K0 idx
    have hle : (blkOf idx + 1) * L1 ≤ 2 * K0 * L1 := Nat.mul_le_mul_right L1 hb2
    rw [hN_eq]
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hw_in_U : ∀ n : ℕ, w n ≠ 0 → n ∈ U_all := by
    intro n hwn
    obtain ⟨t, h1 | h3 | h4' | h2'⟩ := hw_supp n hwn
    · exact Finset.mem_biUnion.mpr ⟨(⟨0, by omega⟩, t), Finset.mem_univ _, h1⟩
    · exact Finset.mem_biUnion.mpr ⟨(⟨1, by omega⟩, t), Finset.mem_univ _, h3⟩
    · exact Finset.mem_biUnion.mpr ⟨(⟨2, by omega⟩, t), Finset.mem_univ _, h4'⟩
    · exact Finset.mem_biUnion.mpr ⟨(⟨3, by omega⟩, t), Finset.mem_univ _, h2'⟩
  -- Rewrite QQuad w N as double sum over Fin 4 × Fin T_tup!
  have hQ_bi : QQuad w N =
      ∑ i : Fin 4 × Fin T_tup, ∑ j : Fin 4 × Fin T_tup,
        ∑ a ∈ blockFn L1 (blkOf i), ∑ b ∈ blockFn L1 (blkOf j),
          if a + b ≤ N then w a * w b else 0 := by
    have h1 : QQuad w N =
        ∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 N, if a + b ≤ N then w a * w b else 0 := by
      unfold QQuad
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [Finset.mul_sum, ← Finset.sum_filter]
      congr 1; ext b; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    have h2 : (∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 N, if a + b ≤ N then w a * w b else 0) =
        ∑ a ∈ U_all, ∑ b ∈ U_all, if a + b ≤ N then w a * w b else 0 := by
      symm
      refine (Finset.sum_subset hU_sub_N fun a _ haU => ?_).trans ?_
      · have hwa : w a = 0 := by by_contra h; exact haU (hw_in_U a h)
        simp [hwa]
      · refine Finset.sum_congr rfl fun a _ => Finset.sum_subset hU_sub_N fun b _ hbU => ?_
        have hwb : w b = 0 := by by_contra h; exact hbU (hw_in_U b h)
        simp [hwb]
    have hdisj_idx : ∀ i j : Fin 4 × Fin T_tup, i ≠ j →
        Disjoint (blockFn L1 (blkOf i)) (blockFn L1 (blkOf j)) := by
      intro i j hij
      have hne : blkOf i ≠ blkOf j := fun h => hij (hblk_inj h)
      rcases lt_or_gt_of_ne hne with h | h
      · exact blockFn_disjoint_of_lt (by omega) h
      · exact (blockFn_disjoint_of_lt (by omega) h).symm
    rw [h1, h2]
    dsimp only [U_all]
    rw [Finset.sum_biUnion (fun i _ j _ hij => hdisj_idx i j hij)]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hinner : ∀ a : ℕ,
        (∑ b ∈ Finset.univ.biUnion (fun idx => blockFn L1 (blkOf idx)),
          if a + b ≤ N then w a * w b else 0) =
        ∑ j : Fin 4 × Fin T_tup, ∑ b ∈ blockFn L1 (blkOf j),
          if a + b ≤ N then w a * w b else 0 :=
      fun a => Finset.sum_biUnion (fun j1 _ j2 _ hj => hdisj_idx j1 j2 hj)
    simp_rw [hinner]
    exact Finset.sum_comm
  -- Helper: when r + s < 2 * K0, every a ∈ block r, b ∈ block s has a + b ≤ N!
  -- When r + s ≥ 2 * K0, every a ∈ block r, b ∈ block s has a + b > N!
  let bs : ℕ → ℝ := fun r => ∑ a ∈ blockFn L1 r, w a
  have hpair_eval : ∀ r s : ℕ, r + s ≠ 2 * K0 - 1 →
      (∑ a ∈ blockFn L1 r, ∑ b ∈ blockFn L1 s, if a + b ≤ N then w a * w b else 0) =
        if r + s < 2 * K0 then bs r * bs s else 0 := by
    intro r s hne
    by_cases hrs : r + s < 2 * K0
    · simp only [hrs, ↓reduceIte]
      have hall : ∀ a ∈ blockFn L1 r, ∀ b ∈ blockFn L1 s, a + b ≤ N := by
        intro a ha b hb
        have ha2 := (Finset.mem_Icc.mp ha).2
        have hb2 := (Finset.mem_Icc.mp hb).2
        have hsum_le : (r + 1) * L1 + (s + 1) * L1 ≤ 2 * K0 * L1 := by
          have : (r + 1) + (s + 1) ≤ 2 * K0 := by omega
          calc (r + 1) * L1 + (s + 1) * L1 = ((r + 1) + (s + 1)) * L1 := (Nat.add_mul _ _ L1).symm
            _ ≤ (2 * K0) * L1 := Nat.mul_le_mul_right L1 this
            _ = 2 * K0 * L1 := by ring
        rw [hN_eq]
        omega
      calc (∑ a ∈ blockFn L1 r, ∑ b ∈ blockFn L1 s, if a + b ≤ N then w a * w b else 0)
        _ = ∑ a ∈ blockFn L1 r, ∑ b ∈ blockFn L1 s, w a * w b :=
            Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => by
              simp only [hall a ha b hb, ↓reduceIte]
        _ = bs r * bs s := by
            dsimp only [bs]
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
    · simp only [hrs, ↓reduceIte]
      refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb => ?_
      have ha1 := (Finset.mem_Icc.mp ha).1
      have hb1 := (Finset.mem_Icc.mp hb).1
      have hgt : ¬ (a + b ≤ N) := by
        have hsum_ge : 2 * K0 * L1 ≤ r * L1 + s * L1 := by
          calc 2 * K0 * L1 = (2 * K0) * L1 := by ring
            _ ≤ (r + s) * L1 := Nat.mul_le_mul_right L1 (by omega)
            _ = r * L1 + s * L1 := Nat.add_mul r s L1
        rw [hN_eq]
        omega
      simp only [hgt, ↓reduceIte]
  have hQ_bi' : QQuad w N =
      ∑ i : Fin 4 × Fin T_tup, ∑ j : Fin 4 × Fin T_tup,
        if blkOf i + blkOf j < 2 * K0 then bs (blkOf i) * bs (blkOf j) else 0 := by
    rw [hQ_bi]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      hpair_eval (blkOf i) (blkOf j) (hblk_no_refl i j)
  -- Expand Fin 4 sums explicitly!
  have hfin4 : ∀ f : Fin 4 → ℝ, (∑ c : Fin 4, f c) =
      f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ + f ⟨3, by omega⟩ := by
    intro f
    rw [Fin.sum_univ_four]
    rfl
  have hprod_sum : ∀ g : Fin 4 × Fin T_tup → ℝ,
      (∑ x : Fin 4 × Fin T_tup, g x) = ∑ t : Fin T_tup, ∑ c : Fin 4, g (c, t) := by
    intro g
    rw [Fintype.sum_prod_type, Finset.sum_comm]
  rw [hprod_sum] at hQ_bi'
  simp_rw [hprod_sum, hfin4] at hQ_bi'
  simp only [blkOf, ↓reduceIte, Nat.reduceEqDiff] at hQ_bi'
  -- Simplify each (t, u) 4x4 block!
  let A : Fin T_tup → ℝ := fun t => bs (r1 t) + bs (r3 t)
  let C : Fin T_tup → ℝ := fun t => bs (r4' t) + bs (r2' t)
  have htu_simp : ∀ t u : Fin T_tup,
      ((if r1 t + r1 u < 2 * K0 then bs (r1 t) * bs (r1 u) else 0) +
       (if r1 t + r3 u < 2 * K0 then bs (r1 t) * bs (r3 u) else 0) +
       (if r1 t + r4' u < 2 * K0 then bs (r1 t) * bs (r4' u) else 0) +
       (if r1 t + r2' u < 2 * K0 then bs (r1 t) * bs (r2' u) else 0)) +
      ((if r3 t + r1 u < 2 * K0 then bs (r3 t) * bs (r1 u) else 0) +
       (if r3 t + r3 u < 2 * K0 then bs (r3 t) * bs (r3 u) else 0) +
       (if r3 t + r4' u < 2 * K0 then bs (r3 t) * bs (r4' u) else 0) +
       (if r3 t + r2' u < 2 * K0 then bs (r3 t) * bs (r2' u) else 0)) +
      ((if r4' t + r1 u < 2 * K0 then bs (r4' t) * bs (r1 u) else 0) +
       (if r4' t + r3 u < 2 * K0 then bs (r4' t) * bs (r3 u) else 0) +
       (if r4' t + r4' u < 2 * K0 then bs (r4' t) * bs (r4' u) else 0) +
       (if r4' t + r2' u < 2 * K0 then bs (r4' t) * bs (r2' u) else 0)) +
      ((if r2' t + r1 u < 2 * K0 then bs (r2' t) * bs (r1 u) else 0) +
       (if r2' t + r3 u < 2 * K0 then bs (r2' t) * bs (r3 u) else 0) +
       (if r2' t + r4' u < 2 * K0 then bs (r2' t) * bs (r4' u) else 0) +
       (if r2' t + r2' u < 2 * K0 then bs (r2' t) * bs (r2' u) else 0)) =
      A t * A u +
      (if t < u then A t * C u else 0) +
      (if u < t then C t * A u else 0) +
      (if t = u then 2 * bs (r1 t) * C t + 2 * bs (r3 t) * bs (r4' t) else 0) := by
    intro t u
    obtain ⟨h1a, h1b, h1c, h1d, h1e⟩ := hr_ord t
    obtain ⟨h2a, h2b, h2c, h2d, h2e⟩ := hr_ord u
    have hc00 : r1 t + r1 u < 2 * K0 := by omega
    have hc01 : r1 t + r3 u < 2 * K0 := by omega
    have hc10 : r3 t + r1 u < 2 * K0 := by omega
    have hc11 : r3 t + r3 u < 2 * K0 := by omega
    have hc22 : ¬ (r4' t + r4' u < 2 * K0) := by dsimp only [r4']; omega
    have hc23 : ¬ (r4' t + r2' u < 2 * K0) := by dsimp only [r4', r2']; omega
    have hc32 : ¬ (r2' t + r4' u < 2 * K0) := by dsimp only [r4', r2']; omega
    have hc33 : ¬ (r2' t + r2' u < 2 * K0) := by dsimp only [r2']; omega
    simp only [hc00, hc01, hc10, hc11, hc22, hc23, hc32, hc33, ↓reduceIte]
    rcases lt_trichotomy t u with hlt | rfl | hgt
    · have hst := hr_step t u hlt
      have hn1 : ¬ u < t := asymm hlt
      have hn2 : t ≠ u := hlt.ne
      have h02 : r1 t + r4' u < 2 * K0 := by dsimp only [r4']; omega
      have h03 : r1 t + r2' u < 2 * K0 := by dsimp only [r2']; omega
      have h12 : r3 t + r4' u < 2 * K0 := by dsimp only [r4']; omega
      have h13 : r3 t + r2' u < 2 * K0 := by dsimp only [r2']; omega
      have h20 : ¬ (r4' t + r1 u < 2 * K0) := by dsimp only [r4']; omega
      have h21 : ¬ (r4' t + r3 u < 2 * K0) := by dsimp only [r4']; omega
      have h30 : ¬ (r2' t + r1 u < 2 * K0) := by dsimp only [r2']; omega
      have h31 : ¬ (r2' t + r3 u < 2 * K0) := by dsimp only [r2']; omega
      simp only [hlt, hn1, hn2, h02, h03, h12, h13, h20, h21, h30, h31, ↓reduceIte, A, C]
      ring
    · have hn : ¬ t < t := lt_irrefl t
      have h02 : r1 t + r4' t < 2 * K0 := by dsimp only [r4']; omega
      have h03 : r1 t + r2' t < 2 * K0 := by dsimp only [r2']; omega
      have h12 : r3 t + r4' t < 2 * K0 := by dsimp only [r4']; omega
      have h13 : ¬ (r3 t + r2' t < 2 * K0) := by dsimp only [r2']; omega
      have h20 : r4' t + r1 t < 2 * K0 := by dsimp only [r4']; omega
      have h21 : r4' t + r3 t < 2 * K0 := by dsimp only [r4']; omega
      have h30 : r2' t + r1 t < 2 * K0 := by dsimp only [r2']; omega
      have h31 : ¬ (r2' t + r3 t < 2 * K0) := by dsimp only [r2']; omega
      simp only [hn, h02, h03, h12, h13, h20, h21, h30, h31, ↓reduceIte, A, C]
      ring
    · have hst := hr_step u t hgt
      have hn1 : ¬ t < u := asymm hgt
      have hn2 : t ≠ u := hgt.ne'
      have h02 : ¬ (r1 t + r4' u < 2 * K0) := by dsimp only [r4']; omega
      have h03 : ¬ (r1 t + r2' u < 2 * K0) := by dsimp only [r2']; omega
      have h12 : ¬ (r3 t + r4' u < 2 * K0) := by dsimp only [r4']; omega
      have h13 : ¬ (r3 t + r2' u < 2 * K0) := by dsimp only [r2']; omega
      have h20 : r4' t + r1 u < 2 * K0 := by dsimp only [r4']; omega
      have h21 : r4' t + r3 u < 2 * K0 := by dsimp only [r4']; omega
      have h30 : r2' t + r1 u < 2 * K0 := by dsimp only [r2']; omega
      have h31 : r2' t + r3 u < 2 * K0 := by dsimp only [r2']; omega
      simp only [hgt, hn1, hn2, h02, h03, h12, h13, h20, h21, h30, h31, ↓reduceIte, A, C]
      ring
  have hQ_eq : QQuad w N =
      (∑ t : Fin T_tup, ∑ u : Fin T_tup, A t * A u) +
      (∑ t : Fin T_tup, ∑ u : Fin T_tup, if t < u then A t * C u else 0) +
      (∑ t : Fin T_tup, ∑ u : Fin T_tup, if u < t then C t * A u else 0) +
      (∑ t : Fin T_tup, (2 * bs (r1 t) * C t + 2 * bs (r3 t) * bs (r4' t))) := by
    rw [hQ_bi']
    have hrew : (∑ t : Fin T_tup,
        (((∑ u : Fin T_tup, ((if r1 t + r1 u < 2 * K0 then bs (r1 t) * bs (r1 u) else 0) +
          (if r1 t + r3 u < 2 * K0 then bs (r1 t) * bs (r3 u) else 0) +
          (if r1 t + r4' u < 2 * K0 then bs (r1 t) * bs (r4' u) else 0) +
          (if r1 t + r2' u < 2 * K0 then bs (r1 t) * bs (r2' u) else 0))) +
         (∑ u : Fin T_tup, ((if r3 t + r1 u < 2 * K0 then bs (r3 t) * bs (r1 u) else 0) +
          (if r3 t + r3 u < 2 * K0 then bs (r3 t) * bs (r3 u) else 0) +
          (if r3 t + r4' u < 2 * K0 then bs (r3 t) * bs (r4' u) else 0) +
          (if r3 t + r2' u < 2 * K0 then bs (r3 t) * bs (r2' u) else 0)))) +
        (∑ u : Fin T_tup, ((if r4' t + r1 u < 2 * K0 then bs (r4' t) * bs (r1 u) else 0) +
          (if r4' t + r3 u < 2 * K0 then bs (r4' t) * bs (r3 u) else 0) +
          (if r4' t + r4' u < 2 * K0 then bs (r4' t) * bs (r4' u) else 0) +
          (if r4' t + r2' u < 2 * K0 then bs (r4' t) * bs (r2' u) else 0))) +
        (∑ u : Fin T_tup, ((if r2' t + r1 u < 2 * K0 then bs (r2' t) * bs (r1 u) else 0) +
          (if r2' t + r3 u < 2 * K0 then bs (r2' t) * bs (r3 u) else 0) +
          (if r2' t + r4' u < 2 * K0 then bs (r2' t) * bs (r4' u) else 0) +
          (if r2' t + r2' u < 2 * K0 then bs (r2' t) * bs (r2' u) else 0))))) =
      ∑ t : Fin T_tup, ∑ u : Fin T_tup,
        (A t * A u + (if t < u then A t * C u else 0) +
          (if u < t then C t * A u else 0) +
          (if t = u then 2 * bs (r1 t) * C t + 2 * bs (r3 t) * bs (r4' t) else 0)) := by
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun u _ => htu_simp t u
    rw [hrew]
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hS_lo_nn : 0 ≤ ∑ t : Fin T_tup, ∑ u : Fin T_tup, A t * A u := by
    have hsq : (∑ t : Fin T_tup, ∑ u : Fin T_tup, A t * A u) = (∑ t : Fin T_tup, A t) ^ 2 := by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun t _ => (Finset.mul_sum _ _ _).symm
    rw [hsq]; exact sq_nonneg _
  have hS_lt_lb : -4 * (B : ℝ) ^ 2 ≤ ∑ t : Fin T_tup, ∑ u : Fin T_tup, if t < u then A t * C u else 0 := by
    have habs : |∑ t : Fin T_tup, ∑ u : Fin T_tup, if t < u then A t * C u else 0| ≤ 4 * (B : ℝ) ^ 2 := by
      calc |∑ t : Fin T_tup, ∑ u : Fin T_tup, if t < u then A t * C u else 0|
        _ ≤ ∑ t : Fin T_tup, |∑ u : Fin T_tup, if t < u then A t * C u else 0| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ t : Fin T_tup, ∑ u : Fin T_tup, |if t < u then A t * C u else 0| :=
            Finset.sum_le_sum fun t _ => Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ t : Fin T_tup, ∑ u : Fin T_tup, |A t| * |C u| := by
            refine Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun u _ => ?_
            split_ifs
            · rw [abs_mul]
            · rw [abs_zero]; positivity
        _ = (∑ t : Fin T_tup, |A t|) * (∑ u : Fin T_tup, |C u|) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun t _ => (Finset.mul_sum _ _ _).symm
        _ ≤ (2 * (B : ℝ)) * (2 * (B : ℝ)) :=
            mul_le_mul hbs_lo_sum hbs_hi_sum (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity)
        _ = 4 * (B : ℝ) ^ 2 := by ring
    linarith [(abs_le.mp habs).1]
  have hS_gt_lb : -4 * (B : ℝ) ^ 2 ≤ ∑ t : Fin T_tup, ∑ u : Fin T_tup, if u < t then C t * A u else 0 := by
    have habs : |∑ t : Fin T_tup, ∑ u : Fin T_tup, if u < t then C t * A u else 0| ≤ 4 * (B : ℝ) ^ 2 := by
      calc |∑ t : Fin T_tup, ∑ u : Fin T_tup, if u < t then C t * A u else 0|
        _ ≤ ∑ t : Fin T_tup, |∑ u : Fin T_tup, if u < t then C t * A u else 0| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ t : Fin T_tup, ∑ u : Fin T_tup, |if u < t then C t * A u else 0| :=
            Finset.sum_le_sum fun t _ => Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ t : Fin T_tup, ∑ u : Fin T_tup, |C t| * |A u| := by
            refine Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun u _ => ?_
            split_ifs
            · rw [abs_mul]
            · rw [abs_zero]; positivity
        _ = (∑ t : Fin T_tup, |C t|) * (∑ u : Fin T_tup, |A u|) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun t _ => (Finset.mul_sum _ _ _).symm
        _ ≤ (2 * (B : ℝ)) * (2 * (B : ℝ)) :=
            mul_le_mul hbs_hi_sum hbs_lo_sum (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity)
        _ = 4 * (B : ℝ) ^ 2 := by ring
    linarith [(abs_le.mp habs).1]
  have hS_r1C_lb : -84 * (k : ℝ) * (B : ℝ) ^ 2 ≤ ∑ t : Fin T_tup, 2 * bs (r1 t) * C t := by
    have habs : |∑ t : Fin T_tup, 2 * bs (r1 t) * C t| ≤ 84 * (k : ℝ) * (B : ℝ) ^ 2 := by
      calc |∑ t : Fin T_tup, 2 * bs (r1 t) * C t|
        _ ≤ ∑ t : Fin T_tup, |2 * bs (r1 t) * C t| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ t : Fin T_tup, 2 * ((B : ℝ) * (21 * (k : ℝ))) * |C t| := by
            refine Finset.sum_le_sum fun t _ => ?_
            rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hbs_r1_ub t) (by norm_num)) (abs_nonneg _)
        _ = 2 * ((B : ℝ) * (21 * (k : ℝ))) * (∑ t : Fin T_tup, |C t|) := by
            rw [← Finset.mul_sum]
        _ ≤ 2 * ((B : ℝ) * (21 * (k : ℝ))) * (2 * (B : ℝ)) :=
            mul_le_mul_of_nonneg_left hbs_hi_sum (by positivity)
        _ = 84 * (k : ℝ) * (B : ℝ) ^ 2 := by ring
    linarith [(abs_le.mp habs).1]
  have hS_diag_main : 2 * (T_tup : ℝ) * ((B : ℝ) * (9 * (k : ℝ))) ^ 2 ≤
      ∑ t : Fin T_tup, 2 * bs (r3 t) * bs (r4' t) := by
    calc 2 * (T_tup : ℝ) * ((B : ℝ) * (9 * (k : ℝ))) ^ 2
      _ = ∑ _t : Fin T_tup, 2 * ((B : ℝ) * (9 * (k : ℝ))) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ ∑ t : Fin T_tup, 2 * bs (r3 t) * bs (r4' t) := by
          refine Finset.sum_le_sum fun t _ => ?_
          linarith [hbs_diag_lb t]
  rw [hQ_eq, Finset.sum_add_distrib]
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
  have hB2_nn : 0 ≤ (B : ℝ) ^ 2 := sq_nonneg _
  nlinarith

lemma sum_wFn_pos_block {Add Rem B_set S : Finset ℕ}
    (hdisj : Disjoint Add Rem)
    (hAdd : ∀ c ∈ Add, ¬ Nat.Prime c) (hRem : ∀ p ∈ Rem, Nat.Prime p)
    (hS_sub : S ⊆ B_set)
    (hAdd_inter : ∀ x ∈ B_set, x ∈ Add ↔ x ∈ S)
    (hRem_disj : ∀ x ∈ B_set, x ∉ Rem) :
    ∑ a ∈ B_set, wFn (mkPerturb Add Rem) a = ∑ c ∈ S, Real.log (c : ℝ) := by
  have hcongr : ∑ a ∈ B_set, wFn (mkPerturb Add Rem) a =
      ∑ a ∈ B_set, if a ∈ S then Real.log (a : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun a ha => ?_
    unfold wFn
    rw [deltaFn_mkPerturb hdisj hAdd hRem]
    have haR : a ∉ Rem := hRem_disj a ha
    have haAS := hAdd_inter a ha
    by_cases haS : a ∈ S
    · have haA : a ∈ Add := haAS.mpr haS
      simp [haS, haA, haR]
    · have haA : a ∉ Add := fun h => haS (haAS.mp h)
      simp [haS, haA, haR]
  rw [hcongr, ← Finset.sum_filter]
  congr 1
  exact Finset.ext fun x => ⟨fun hx => (Finset.mem_filter.mp hx).2,
    fun hx => Finset.mem_filter.mpr ⟨hS_sub hx, hx⟩⟩

end Conjectures.TriangleLogSaving.Is3Aux
