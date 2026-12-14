import Mathlib
import Conjectures.Goldbach.Chen1978GoldbachUpperBoundConstant39171.Prop2Var

/-!
# Wu (2004) §3: Proposition 2, Corollary 1, and Fixed-Level 1-Prime Lower Bound

Imports `Prop2Var` (which transitively exports `Prop1Core`, `Prop1And2Aux`, and `Prop2Grid`:
`sigmaWeight_le_factorial`, Proposition 1, Lemma 3.2, the `H`/`h` limit API, `FactorSpec.insertAlpha`,
and `sum_siftBand_var_upper`/`sum_siftBand_var_lower`) and proves:
1. Wu (2004) Proposition 2 (`prop2_h`, `prop2_H`) and Corollary 1 (`H_lim_antitone`, `h_lim_antitone`).
2. Fixed-level 1-prime lower bound `sum_siftBand_fixed_lower` (for Lemmas 5.1 & 5.2).
-/

open scoped BigOperators Classical
open Finset Filter Topology

namespace Chen1978

/-! ### 1. Proposition 2 and Corollary 1 (Wu 2004 §3) -/

private lemma intervalIntegrable_A_div {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun t : ℝ => A_sieve t / t) MeasureTheory.volume a b :=
  ((BjsBridge.u_F_continuousOn.mono fun t ht => by
    rw [Set.uIcc_of_le hab] at ht; change (0 : ℝ) < t; linarith [ht.1]).div
    continuousOn_id fun t ht => by
    rw [Set.uIcc_of_le hab] at ht; change t ≠ 0; linarith [ht.1]).intervalIntegrable

private lemma intervalIntegrable_a_div {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun t : ℝ => a_sieve t / t) MeasureTheory.volume a b :=
  ((BjsBridge.u_f_continuousOn.mono fun t ht => by
    rw [Set.uIcc_of_le hab] at ht; change (0 : ℝ) < t; linarith [ht.1]).div
    continuousOn_id fun t ht => by
    rw [Set.uIcc_of_le hab] at ht; change t ≠ 0; linarith [ht.1]).intervalIntegrable

private lemma intervalIntegrable_H_kN_div (k N₀ : ℕ) {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 10) :
    IntervalIntegrable (fun t : ℝ => H_kN k N₀ t / t) MeasureTheory.volume a b := by
  have hA := intervalIntegrable_A_div ha hab
  have hsub : IntervalIntegrable (fun t : ℝ => (A_sieve t - H_kN k N₀ t) / t) MeasureTheory.volume a b :=
    intervalIntegrable_monotone_div (by linarith) hab
      ((A_sub_H_kN_monotoneOn k N₀).mono fun t ht => ⟨ha.trans ht.1, ht.2.trans hb⟩)
  exact (hA.sub hsub).congr fun t _ => by ring

private lemma intervalIntegrable_h_kN_div (k N₀ : ℕ) {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 10) :
    IntervalIntegrable (fun t : ℝ => h_kN k N₀ t / t) MeasureTheory.volume a b := by
  have ha_int := intervalIntegrable_a_div ha hab
  have hadd : IntervalIntegrable (fun t : ℝ => (a_sieve t + h_kN k N₀ t) / t) MeasureTheory.volume a b :=
    intervalIntegrable_monotone_div (by linarith) hab
      ((a_add_h_kN_monotoneOn k N₀).mono fun t ht => ⟨ha.trans ht.1, ht.2.trans hb⟩)
  exact (hadd.sub ha_int).congr fun t _ => by ring

private lemma intervalIntegrable_H_k_div (k : ℕ) {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 10) :
    IntervalIntegrable (fun t : ℝ => H_k k t / t) MeasureTheory.volume a b := by
  have hA := intervalIntegrable_A_div ha hab
  have hsub : IntervalIntegrable (fun t : ℝ => (A_sieve t - H_k k t) / t) MeasureTheory.volume a b :=
    intervalIntegrable_monotone_div (by linarith) hab
      ((A_sub_H_k_monotoneOn k).mono fun t ht => ⟨ha.trans ht.1, ht.2.trans hb⟩)
  exact (hA.sub hsub).congr fun t _ => by ring

private lemma intervalIntegrable_h_k_div (k : ℕ) {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 10) :
    IntervalIntegrable (fun t : ℝ => h_k k t / t) MeasureTheory.volume a b := by
  have ha_int := intervalIntegrable_a_div ha hab
  have hadd : IntervalIntegrable (fun t : ℝ => (a_sieve t + h_k k t) / t) MeasureTheory.volume a b :=
    intervalIntegrable_monotone_div (by linarith) hab
      ((a_add_h_k_monotoneOn k).mono fun t ht => ⟨ha.trans ht.1, ht.2.trans hb⟩)
  exact (hadd.sub ha_int).congr fun t _ => by ring

private lemma intervalIntegrable_H_lim_div {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 10) :
    IntervalIntegrable (fun t : ℝ => H_lim t / t) MeasureTheory.volume a b := by
  have hA := intervalIntegrable_A_div ha hab
  have hsub : IntervalIntegrable (fun t : ℝ => (A_sieve t - H_lim t) / t) MeasureTheory.volume a b :=
    intervalIntegrable_monotone_div (by linarith) hab
      (A_sub_H_lim_monotoneOn.mono fun t ht => ⟨ha.trans ht.1, ht.2.trans hb⟩)
  exact (hA.sub hsub).congr fun t _ => by ring

private lemma intervalIntegrable_h_lim_div {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 10) :
    IntervalIntegrable (fun t : ℝ => h_lim t / t) MeasureTheory.volume a b := by
  have ha_int := intervalIntegrable_a_div ha hab
  have hadd : IntervalIntegrable (fun t : ℝ => (a_sieve t + h_lim t) / t) MeasureTheory.volume a b :=
    intervalIntegrable_monotone_div (by linarith) hab
      (a_add_h_lim_monotoneOn.mono fun t ht => ⟨ha.trans ht.1, ht.2.trans hb⟩)
  exact (hadd.sub ha_int).congr fun t _ => by ring

private lemma tendsto_integral_H_kN_div (k : ℕ) {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 10) :
    Tendsto (fun N₀ : ℕ => ∫ t in a..b, H_kN k N₀ t / t) atTop (𝓝 (∫ t in a..b, H_k k t / t)) := by
  simp_rw [intervalIntegral.integral_of_le hab]
  set C : ℝ := max 10 (|H_kN k 0 10| + 10)
  refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ => C)
    (fun N₀ => (intervalIntegrable_H_kN_div k N₀ ha hab hb).1.aestronglyMeasurable)
    (MeasureTheory.integrableOn_const (by simp))
    (fun N₀ => ?_) ?_
  · refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun t ht => ?_)
    have ht_ge1 : 1 ≤ t := by linarith [ht.1]
    have ht_pos : 0 < t := by linarith
    have ht_mem : t ∈ Set.Icc (1 : ℝ) 10 := ⟨ht_ge1, by linarith [ht.2]⟩
    have hhi : H_kN k N₀ t ≤ 10 :=
      (H_kN_le_A k N₀ ht_mem.1 ht_mem.2).trans ((BjsBridge.u_F_le_self ht_mem.1).trans ht_mem.2)
    have hlo : -C ≤ H_kN k N₀ t := by
      have h1 := A_sub_H_kN_monotoneOn k N₀ ht_mem ⟨by norm_num, le_rfl⟩ ht_mem.2
      have h2 := H_kN_mono_N0 k (Nat.zero_le N₀) (by norm_num : (1 : ℝ) ≤ 10) le_rfl
      have hA_nn : 0 ≤ A_sieve t := BjsBridge.u_F_nonneg (by linarith [ht_mem.1])
      have hA10 : A_sieve 10 ≤ 10 := BjsBridge.u_F_le_self (by norm_num)
      have hC_ge : |H_kN k 0 10| + 10 ≤ C := le_max_right _ _
      have habs := (abs_le.mp (le_refl |H_kN k 0 10|)).1
      linarith
    have hC10 : 10 ≤ C := le_max_left _ _
    rw [Real.norm_eq_abs, abs_div, abs_of_pos ht_pos]
    exact (div_le_self (abs_nonneg _) ht_ge1).trans (abs_le.mpr ⟨hlo, hhi.trans hC10⟩)
  · refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun t ht => ?_)
    exact (tendsto_H_kN_atTop k (by linarith [ht.1]) (by linarith [ht.2])).div_const t

private lemma tendsto_integral_h_kN_div (k : ℕ) {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 10) :
    Tendsto (fun N₀ : ℕ => ∫ t in a..b, h_kN k N₀ t / t) atTop (𝓝 (∫ t in a..b, h_k k t / t)) := by
  simp_rw [intervalIntegral.integral_of_le hab]
  refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ => (10 : ℝ))
    (fun N₀ => (intervalIntegrable_h_kN_div k N₀ ha hab hb).1.aestronglyMeasurable)
    (MeasureTheory.integrableOn_const (by simp))
    (fun N₀ => ?_) ?_
  · refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun t ht => ?_)
    have ht_ge1 : 1 ≤ t := by linarith [ht.1]
    have ht_pos : 0 < t := by linarith
    have ht_mem : t ∈ Set.Icc (1 : ℝ) 10 := ⟨ht_ge1, by linarith [ht.2]⟩
    have hhi : h_kN k N₀ t ≤ 10 := by
      have h1 := h_kN_le_A_sub_a k N₀ ht_mem.1 ht_mem.2
      have h2 : A_sieve t ≤ 10 := (BjsBridge.u_F_le_self ht_mem.1).trans ht_mem.2
      have h3 : 0 ≤ a_sieve t := BjsBridge.u_f_nonneg t
      linarith
    have hlo : -10 ≤ h_kN k N₀ t := by
      have h1 := a_add_h_kN_nonneg k N₀ t
      have h2 : a_sieve t ≤ 10 := (BjsBridge.u_f_le_self ht_mem.1).trans ht_mem.2
      linarith
    rw [Real.norm_eq_abs, abs_div, abs_of_pos ht_pos]
    exact (div_le_self (abs_nonneg _) ht_ge1).trans (abs_le.mpr ⟨hlo, hhi⟩)
  · refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun t ht => ?_)
    exact (tendsto_h_kN_atTop k (by linarith [ht.1]) (by linarith [ht.2])).div_const t

private lemma Phi_buchstab_identity {k N : ℕ} (hN : 2 ≤ N) (spec : FactorSpec k N)
    {s s' : ℝ} (hs : 0 < s) (hss' : s ≤ s') :
    Phi N spec.Vs s = Phi N spec.Vs s' -
      ∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d *
        ∑ p ∈ siftBand N d ((dBar N d) ^ (1 / s')) ((dBar N d) ^ (1 / s)),
          siftCount N (d * p) (p : ℝ) := by
  unfold Phi
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  by_cases hw : sigmaWeight N spec.Vs d = 0
  · simp [hw]
  · have hdBar1 : 1 ≤ dBar N d := (Wlevel_ge_one k (by omega)).trans (dBar_ge_W hN spec hw)
    have hz : (dBar N d) ^ (1 / s') ≤ (dBar N d) ^ (1 / s) :=
      Real.rpow_le_rpow_of_exponent_le hdBar1 (one_div_le_one_div_of_le hs hss')
    rw [buchstab_step N d hz]; ring

/-- Wu (2004) Proposition 2 (first inequality):
`h_lim s' + ∫ t in (s - 1)..(s' - 1), H_lim t / t ≤ h_lim s` for `2 ≤ s ≤ s' ≤ 10`. -/
theorem prop2_h {s s' : ℝ} (hs : 2 ≤ s) (hss' : s ≤ s') (hs' : s' ≤ 10) :
    h_lim s' + ∫ t in (s - 1)..(s' - 1), H_lim t / t ≤ h_lim s := by
  rcases eq_or_lt_of_le hss' with rfl | hlt
  · simp
  have hstep_k : ∀ k : ℕ, h_k k s' + ∫ t in (s - 1)..(s' - 1), H_k (k + 1) t / t ≤ h_k k s := fun k => by
    have hstep_N0 : ∀ N₀ : ℕ, h_kN k N₀ s' + ∫ t in (s - 1)..(s' - 1), H_kN (k + 1) N₀ t / t ≤ h_k k s :=
      fun N₀ => by
        refine le_of_forall_pos_le_add fun ε hε => ?_
        obtain ⟨N₁, hN₁4, hS_ub⟩ := sum_siftBand_var_upper k N₀ hs hlt hs' hε
        set N₂ : ℕ := max N₀ N₁
        have h_inf : h_kN k N₀ s' + (∫ t in (s - 1)..(s' - 1), H_kN (k + 1) N₀ t / t) - ε ≤
            h_kN k N₂ s := by
          conv_rhs => unfold h_kN
          refine le_csInf ⟨Phi (2 * (N₂ + 2)) [] s / Theta (2 * (N₂ + 2)) [] - a_sieve s,
            2 * (N₂ + 2), by omega, ⟨N₂ + 2, by omega⟩, FactorSpec.empty k _,
            Theta_empty_pos (by omega), rfl⟩ ?_
          rintro r ⟨N, hN, hEven, spec, hΘ, rfl⟩
          have hN_N₀ : N₀ ≤ N := (le_max_left _ _).trans hN
          have hN_N₁ : N₁ ≤ N := (le_max_right _ _).trans hN
          have hN4 : 4 ≤ N := hN₁4.trans hN_N₁
          have hbuch := Phi_buchstab_identity (by omega) spec (by linarith) hlt.le
          have hPhi_s' := Phi_ge_of_h_kN hN_N₀ hEven spec hΘ (s := s')
          have hS := hS_ub N hN_N₁ hEven spec
          have huf : a_sieve s' - a_sieve s = ∫ t in (s - 1)..(s' - 1), A_sieve t / t := by
            have h1 := BjsBridge.u_f_integral_eq hs hlt.le
            have h2 := intervalIntegral.integral_comp_sub_right (fun u : ℝ => A_sieve u / u) (1 : ℝ)
              (a := s) (b := s')
            change a_sieve s' - a_sieve s = ∫ t in s..s', A_sieve (t - 1) / (t - 1) at h1
            linarith
          have hA_int := intervalIntegrable_A_div (a := s - 1) (b := s' - 1) (by linarith) (by linarith)
          have hH_int := intervalIntegrable_H_kN_div (k + 1) N₀ (a := s - 1) (b := s' - 1)
            (by linarith) (by linarith) (by linarith)
          have hint_split : (∫ t in (s - 1)..(s' - 1), (A_sieve t - H_kN (k + 1) N₀ t) / t) =
              (∫ t in (s - 1)..(s' - 1), A_sieve t / t) -
              ∫ t in (s - 1)..(s' - 1), H_kN (k + 1) N₀ t / t := by
            rw [← intervalIntegral.integral_sub hA_int hH_int]
            exact intervalIntegral.integral_congr fun t _ => by ring
          have hPhi_lb : (a_sieve s + (h_kN k N₀ s' +
                (∫ t in (s - 1)..(s' - 1), H_kN (k + 1) N₀ t / t) - ε)) * Theta N spec.Vs ≤
              Phi N spec.Vs s := by
            rw [hbuch]
            have hcoeff : a_sieve s + (h_kN k N₀ s' +
                  (∫ t in (s - 1)..(s' - 1), H_kN (k + 1) N₀ t / t) - ε) =
                (a_sieve s' + h_kN k N₀ s') -
                  ((∫ t in (s - 1)..(s' - 1), (A_sieve t - H_kN (k + 1) N₀ t) / t) + ε) := by
              linarith
            rw [hcoeff, sub_mul]; linarith
          have hdiv := (le_div_iff₀ hΘ).mpr hPhi_lb
          linarith
        have hle_hk := h_kN_le_h_k k N₂ (by linarith : 1 ≤ s) (by linarith : s ≤ 10)
        linarith
    exact le_of_tendsto ((tendsto_h_kN_atTop k (by linarith) hs').add
      (tendsto_integral_H_kN_div (k + 1) (by linarith) (by linarith) (by linarith)))
      (Eventually.of_forall hstep_N0)
  conv_rhs => unfold h_lim
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨k, rfl⟩
  have h1 : h_lim s' ≤ h_k k s' := h_lim_le_h_k k (by linarith) hs'
  have h2 : ∫ t in (s - 1)..(s' - 1), H_lim t / t ≤ ∫ t in (s - 1)..(s' - 1), H_k (k + 1) t / t :=
    intervalIntegral.integral_mono_on (by linarith)
      (intervalIntegrable_H_lim_div (by linarith) (by linarith) (by linarith))
      (intervalIntegrable_H_k_div (k + 1) (by linarith) (by linarith) (by linarith))
      fun t ht => div_le_div_of_nonneg_right
        (H_lim_le_H_k (k + 1) (by linarith [ht.1]) (by linarith [ht.2])) (by linarith [ht.1])
  linarith [hstep_k k]

/-- Wu (2004) Proposition 2 (second inequality):
`H_lim s' + ∫ t in (s - 1)..(s' - 1), h_lim t / t ≤ H_lim s` for `2 ≤ s ≤ s' ≤ 10`. -/
theorem prop2_H {s s' : ℝ} (hs : 2 ≤ s) (hss' : s ≤ s') (hs' : s' ≤ 10) :
    H_lim s' + ∫ t in (s - 1)..(s' - 1), h_lim t / t ≤ H_lim s := by
  rcases eq_or_lt_of_le hss' with rfl | hlt
  · simp
  have hstep_k : ∀ k : ℕ, H_k k s' + ∫ t in (s - 1)..(s' - 1), h_k (k + 1) t / t ≤ H_k k s := fun k => by
    have hstep_N0 : ∀ N₀ : ℕ, H_kN k N₀ s' + ∫ t in (s - 1)..(s' - 1), h_kN (k + 1) N₀ t / t ≤ H_k k s :=
      fun N₀ => by
        refine le_of_forall_pos_le_add fun ε hε => ?_
        obtain ⟨N₁, hN₁4, hS_lb⟩ := sum_siftBand_var_lower k N₀ hs hlt hs' hε
        set N₂ : ℕ := max N₀ N₁
        have h_inf : H_kN k N₀ s' + (∫ t in (s - 1)..(s' - 1), h_kN (k + 1) N₀ t / t) - ε ≤
            H_kN k N₂ s := by
          conv_rhs => unfold H_kN
          refine le_csInf ⟨A_sieve s - Phi (2 * (N₂ + 2)) [] s / Theta (2 * (N₂ + 2)) [],
            2 * (N₂ + 2), by omega, ⟨N₂ + 2, by omega⟩, FactorSpec.empty k _,
            Theta_empty_pos (by omega), rfl⟩ ?_
          rintro r ⟨N, hN, hEven, spec, hΘ, rfl⟩
          have hN_N₀ : N₀ ≤ N := (le_max_left _ _).trans hN
          have hN_N₁ : N₁ ≤ N := (le_max_right _ _).trans hN
          have hN4 : 4 ≤ N := hN₁4.trans hN_N₁
          have hbuch := Phi_buchstab_identity (by omega) spec (by linarith) hlt.le
          have hPhi_s' := Phi_le_of_H_kN (by linarith) hs' hN_N₀ hEven spec hΘ
          have hS := hS_lb N hN_N₁ hEven spec
          have huF : A_sieve s' - A_sieve s = ∫ t in (s - 1)..(s' - 1), a_sieve t / t := by
            have h1 := BjsBridge.u_F_integral_eq hs hlt.le
            have h2 := intervalIntegral.integral_comp_sub_right (fun u : ℝ => a_sieve u / u) (1 : ℝ)
              (a := s) (b := s')
            change A_sieve s' - A_sieve s = ∫ t in s..s', a_sieve (t - 1) / (t - 1) at h1
            linarith
          have ha_int := intervalIntegrable_a_div (a := s - 1) (b := s' - 1) (by linarith) (by linarith)
          have hh_int := intervalIntegrable_h_kN_div (k + 1) N₀ (a := s - 1) (b := s' - 1)
            (by linarith) (by linarith) (by linarith)
          have hint_split : (∫ t in (s - 1)..(s' - 1), (a_sieve t + h_kN (k + 1) N₀ t) / t) =
              (∫ t in (s - 1)..(s' - 1), a_sieve t / t) +
              ∫ t in (s - 1)..(s' - 1), h_kN (k + 1) N₀ t / t := by
            rw [← intervalIntegral.integral_add ha_int hh_int]
            exact intervalIntegral.integral_congr fun t _ => by ring
          have hPhi_ub : Phi N spec.Vs s ≤
              (A_sieve s - (H_kN k N₀ s' +
                (∫ t in (s - 1)..(s' - 1), h_kN (k + 1) N₀ t / t) - ε)) * Theta N spec.Vs := by
            rw [hbuch]
            have hcoeff : A_sieve s - (H_kN k N₀ s' +
                  (∫ t in (s - 1)..(s' - 1), h_kN (k + 1) N₀ t / t) - ε) =
                (A_sieve s' - H_kN k N₀ s') -
                  ((∫ t in (s - 1)..(s' - 1), (a_sieve t + h_kN (k + 1) N₀ t) / t) - ε) := by
              linarith
            rw [hcoeff, sub_mul]; linarith
          have hdiv := (div_le_iff₀ hΘ).mpr hPhi_ub
          linarith
        have hle_Hk := H_kN_le_H_k k N₂ (by linarith : 1 ≤ s) (by linarith : s ≤ 10)
        linarith
    exact le_of_tendsto ((tendsto_H_kN_atTop k (by linarith) hs').add
      (tendsto_integral_h_kN_div (k + 1) (by linarith) (by linarith) (by linarith)))
      (Eventually.of_forall hstep_N0)
  conv_rhs => unfold H_lim
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨k, rfl⟩
  have h1 : H_lim s' ≤ H_k k s' := H_lim_le_H_k k (by linarith) hs'
  have h2 : ∫ t in (s - 1)..(s' - 1), h_lim t / t ≤ ∫ t in (s - 1)..(s' - 1), h_k (k + 1) t / t :=
    intervalIntegral.integral_mono_on (by linarith)
      (intervalIntegrable_h_lim_div (by linarith) (by linarith) (by linarith))
      (intervalIntegrable_h_k_div (k + 1) (by linarith) (by linarith) (by linarith))
      fun t ht => div_le_div_of_nonneg_right
        (h_lim_le_h_k (k + 1) (by linarith [ht.1]) (by linarith [ht.2])) (by linarith [ht.1])
  linarith [hstep_k k]

/-- Wu (2004) Corollary 1: `h_lim` is antitone on `[2, 10]`. -/
theorem h_lim_antitone : AntitoneOn h_lim (Set.Icc 2 10) := by
  intro s hs s' hs' hss'
  have h1 := prop2_h hs.1 hss' hs'.2
  have hnn : 0 ≤ ∫ t in (s - 1)..(s' - 1), H_lim t / t :=
    intervalIntegral.integral_nonneg (by linarith) fun t ht =>
      div_nonneg (H_lim_nonneg (by linarith [ht.1, hs.1]) (by linarith [ht.2, hs'.2]))
        (by linarith [ht.1, hs.1])
  linarith

/-- Wu (2004) Corollary 1: `H_lim` is antitone on `[1, 10]`. -/
theorem H_lim_antitone : AntitoneOn H_lim (Set.Icc 1 10) := by
  have h13 : AntitoneOn H_lim (Set.Icc 1 3) := fun s hs s' hs' hss' => by
    have hmono := A_sub_H_lim_monotoneOn ⟨hs.1, by linarith [hs.2]⟩ ⟨hs'.1, by linarith [hs'.2]⟩ hss'
    have hAs : A_sieve s = 1 := BjsBridge.u_F_on_zero_three (by linarith [hs.1]) hs.2
    have hAs' : A_sieve s' = 1 := BjsBridge.u_F_on_zero_three (by linarith [hs'.1]) hs'.2
    linarith
  have h210 : AntitoneOn H_lim (Set.Icc 2 10) := fun s hs s' hs' hss' => by
    have h1 := prop2_H hs.1 hss' hs'.2
    have hnn : 0 ≤ ∫ t in (s - 1)..(s' - 1), h_lim t / t :=
      intervalIntegral.integral_nonneg (by linarith) fun t ht =>
        div_nonneg (h_lim_nonneg (by linarith [ht.1, hs.1]) (by linarith [ht.2, hs'.2]))
          (by linarith [ht.1, hs.1])
    linarith
  intro s hs s' hs' hss'
  rcases le_or_gt s' 3 with hs'3 | hs'3
  · exact h13 ⟨hs.1, hss'.trans hs'3⟩ ⟨hs'.1, hs'3⟩ hss'
  · rcases le_or_gt 2 s with hs2 | hs2
    · exact h210 ⟨hs2, hs.2⟩ ⟨hs2.trans hss', hs'.2⟩ hss'
    · exact (h210 ⟨le_rfl, by norm_num⟩ ⟨by linarith, hs'.2⟩ (by linarith)).trans
        (h13 ⟨hs.1, by linarith⟩ ⟨by norm_num, by norm_num⟩ hs2.le)

/-! ### 2. Fixed-Level 1-Prime Lower Bound for Lemmas 5.1 & 5.2 (`Ω₂, Γ₂, Γ₃, Γ₄`) -/

private lemma fixed_dBar_bands {k N d : ℕ} {s s' δ : ℝ}
    (hN2 : 2 ≤ N) (hs : 2 ≤ s) (hss' : s < s')
    (spec : FactorSpec k N) (hgr : GridReady k N spec s s' δ)
    (hw : sigmaWeight N spec.Vs d ≠ 0) :
    let Vbar := Qlevel N / spec.Vs.prod
    let α := gridAlpha N Vbar s'
    let r := gridTopIdx N Vbar s s'
    α 0 ≤ (dBar N d) ^ (1 / s') ∧ (dBar N d) ^ (1 / s') ≤ α k ∧
    α k ≤ α r ∧ α r ≤ (dBar N d) ^ (1 / s) ∧ (dBar N d) ^ (1 / s) ≤ α r * (Δgrid N) ^ (k + 1) := by
  intro Vbar α r
  have hV_gt1 : 1 < Vbar := hgr.hV_gt1
  have hdb := spec.dBar_bounds hN2 hw
  have hΔk1 : 1 ≤ (Δgrid N) ^ k := one_le_pow₀ (Δgrid_gt_one hN2).le
  have hr_ge : k + 2 ≤ r := hgr.hr_ge
  have hs'_nn : 0 ≤ 1 / s' := div_nonneg zero_le_one (by linarith)
  have hs_nn : 0 ≤ 1 / s := div_nonneg zero_le_one (by linarith)
  have hαr_nn : 0 ≤ α r :=
    mul_nonneg (Real.rpow_nonneg (by linarith) _) (pow_nonneg (Δgrid_pos hN2).le _)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [α]; rw [gridAlpha_zero]
    exact Real.rpow_le_rpow (by linarith) hdb.1 hs'_nn
  · calc (dBar N d) ^ (1 / s')
        ≤ (Vbar * (Δgrid N) ^ k) ^ (1 / s') :=
          Real.rpow_le_rpow (by linarith [hdb.1]) hdb.2 hs'_nn
      _ = Vbar ^ (1 / s') * ((Δgrid N) ^ k) ^ (1 / s') :=
          Real.mul_rpow (by linarith) (pow_nonneg (Δgrid_pos hN2).le _)
      _ ≤ Vbar ^ (1 / s') * (Δgrid N) ^ k :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_self_of_one_le hΔk1
            ((div_le_one (by linarith)).mpr (by linarith))) (Real.rpow_nonneg (by linarith) _)
  · exact (gridAlpha_strictMono hN2 (by linarith)).monotone (by omega)
  · exact hgr.hαr_le_V.trans (Real.rpow_le_rpow (by linarith) hdb.1 hs_nn)
  · have htop := gridAlpha_top_mul_Δ_gt hN2 hV_gt1 (by linarith) hss'
    calc (dBar N d) ^ (1 / s)
        ≤ (Vbar * (Δgrid N) ^ k) ^ (1 / s) :=
          Real.rpow_le_rpow (by linarith [hdb.1]) hdb.2 hs_nn
      _ = Vbar ^ (1 / s) * ((Δgrid N) ^ k) ^ (1 / s) :=
          Real.mul_rpow (by linarith) (pow_nonneg (Δgrid_pos hN2).le _)
      _ ≤ (α r * Δgrid N) * (Δgrid N) ^ k :=
          mul_le_mul htop.le (Real.rpow_le_self_of_one_le hΔk1
            ((div_le_one (by linarith)).mpr (by linarith)))
            (Real.rpow_nonneg (pow_nonneg (Δgrid_pos hN2).le _) _)
            (mul_nonneg hαr_nn (Δgrid_pos hN2).le)
      _ = α r * (Δgrid N) ^ (k + 1) := by rw [pow_succ']; ring

/-- Helper: Step 1 of `sum_siftBand_fixed_lower`, comparing the grid `Phi` sum against `S_fix + E_dvd`. -/
private lemma fixed_lower_Phi_le_S {k N : ℕ} {s s' δ : ℝ}
    (hN2 : 2 ≤ N) (hs : 2 ≤ s) (hss' : s < s') (hs' : s' ≤ 5)
    (spec : FactorSpec k N) (hgr : GridReady k N spec s s' δ)
    (hs_fix_bounds : ∀ j ∈ Finset.Icc (k + 1) (gridTopIdx N (Qlevel N / spec.Vs.prod) s s'),
      let Vbar := Qlevel N / spec.Vs.prod
      let α := gridAlpha N Vbar s'
      let s_fix := fun j => s' * (1 - Real.log (α j) / Real.log Vbar)
      2 ≤ s_fix j ∧ s_fix j ≤ 5) :
    let Vbar := Qlevel N / spec.Vs.prod
    let α := gridAlpha N Vbar s'
    let r := gridTopIdx N Vbar s s'
    let s_fix := fun j => s' * (1 - Real.log (α j) / Real.log Vbar)
    ∑ j ∈ Finset.Icc (k + 1) r, Phi N (α j :: spec.Vs) (s_fix j) ≤
      (∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d *
        ∑ p ∈ siftBand N d ((dBar N d) ^ (1 / s')) ((dBar N d) ^ (1 / s)),
          siftCount N (d * p) ((dBar N d) ^ (1 / s'))) +
      (∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d *
        ∑ p ∈ (primeBand N (α k) (α r)).filter (fun p => p ∣ d),
          siftCount N (d * p) ((dBar N d) ^ (1 / s'))) := by
  intro Vbar α r s_fix
  have hV_gt1 : 1 < Vbar := hgr.hV_gt1
  have hlogV_pos : 0 < Real.log Vbar := Real.log_pos hV_gt1
  have hr_ge : k + 2 ≤ r := hgr.hr_ge
  have hk1_le_r : k + 1 ≤ r := by omega
  have hlhs_eq : ∑ j ∈ Finset.Icc (k + 1) r, Phi N (α j :: spec.Vs) (s_fix j) =
      ∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d *
        ∑ j ∈ Finset.Icc (k + 1) r, ∑ p ∈ primeBand N (α j / Δgrid N) (α j),
          siftCount N (d * p) ((dBar N (d * p)) ^ (1 / s_fix j)) := by
    have h1 : ∀ j ∈ Finset.Icc (k + 1) r, Phi N (α j :: spec.Vs) (s_fix j) =
        ∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d *
          ∑ p ∈ primeBand N (α j / Δgrid N) (α j),
            siftCount N (d * p) ((dBar N (d * p)) ^ (1 / s_fix j)) := fun j hj =>
      Phi_cons_unfold spec (α j) (s_fix j) hN2
        (gridAlpha_ge_W_succ hN2 spec (by linarith) (by linarith) j)
        (gridAlpha_prod_sq_le_Q hN2 spec hs hss' (Finset.mem_Icc.mp hj).2)
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => by rw [← Finset.mul_sum]
  rw [hlhs_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun d _ => ?_
  by_cases hw : sigmaWeight N spec.Vs d = 0
  · simp [hw]
  · rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (sigmaWeight_nonneg N spec.Vs d)
    obtain ⟨_, hd_αk, _, hαr_d, _⟩ := fixed_dBar_bands hN2 hs hss' spec hgr hw
    have hsub : siftBand N d (α k) (α r) ⊆
        siftBand N d ((dBar N d) ^ (1 / s')) ((dBar N d) ^ (1 / s)) := fun p hp => by
      rcases mem_siftBand.mp hp with ⟨a, b, c, d1, d2⟩
      exact mem_siftBand.mpr ⟨a, b, c, hd_αk.trans d1, lt_of_lt_of_le d2 hαr_d⟩
    have hstep1 : ∑ j ∈ Finset.Icc (k + 1) r, ∑ p ∈ primeBand N (α j / Δgrid N) (α j),
          siftCount N (d * p) ((dBar N (d * p)) ^ (1 / s_fix j)) ≤
        ∑ j ∈ Finset.Icc (k + 1) r, ∑ p ∈ primeBand N (α j / Δgrid N) (α j),
          siftCount N (d * p) ((dBar N d) ^ (1 / s')) := by
      refine Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun p hp => ?_
      have hpb := (Finset.mem_filter.mp hp).2.2.2.2
      have hdb := spec.dBar_bounds hN2 hw
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.1.pos
      have hdBar_gt1 : 1 < dBar N d := lt_of_lt_of_le hV_gt1 hdb.1
      have hlogdBar_pos : 0 < Real.log (dBar N d) := Real.log_pos hdBar_gt1
      have hdp_eq : dBar N (d * p) = dBar N d / (p : ℝ) := by
        unfold dBar; rw [Nat.cast_mul, div_div]
      have hdp_pos : 0 < dBar N (d * p) := by rw [hdp_eq]; exact div_pos (by linarith) hp_pos
      have hsfix_pos : 0 < s_fix j := by linarith [(hs_fix_bounds j hj).1]
      have hz_le : (dBar N d) ^ (1 / s') ≤ (dBar N (d * p)) ^ (1 / s_fix j) := by
        rw [← Real.log_le_log_iff (Real.rpow_pos_of_pos (by linarith) _)
          (Real.rpow_pos_of_pos hdp_pos _), Real.log_rpow (by linarith), Real.log_rpow hdp_pos]
        rw [hdp_eq, Real.log_div (by linarith) hp_pos.ne']
        have h1 : Real.log (p : ℝ) / Real.log (dBar N d) ≤ Real.log (α j) / Real.log Vbar :=
          div_le_div₀ (Real.log_pos (lt_of_lt_of_le (by linarith [hgr.hα0_ge4])
            ((gridAlpha_strictMono hN2 (by linarith)).monotone (Nat.zero_le j)))).le
            (Real.log_le_log hp_pos hpb.2.le) hlogV_pos (Real.log_le_log (by linarith) hdb.1)
        have h2 : s_fix j ≤ s' * (1 - Real.log (p : ℝ) / Real.log (dBar N d)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        rw [one_div_mul_eq_div, one_div_mul_eq_div, div_le_div_iff₀ (by linarith) hsfix_pos]
        have h4 := mul_le_mul_of_nonneg_right h2 hlogdBar_pos.le
        have hid : s' * (1 - Real.log (p : ℝ) / Real.log (dBar N d)) * Real.log (dBar N d) =
            (Real.log (dBar N d) - Real.log (p : ℝ)) * s' := by
          field_simp [hlogdBar_pos.ne']
        linarith
      exact siftCount_antitone_z N (d * p) hz_le
    refine hstep1.trans ?_
    rw [sum_grid_primeBand_eq hN2 (by linarith) (by omega : 1 ≤ k + 1) hk1_le_r,
      Nat.add_sub_cancel, primeBand_split_dvd hgr.hαr_le_N]
    exact add_le_add
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => siftCount_nonneg _ _ _) le_rfl

/-- Helper: per-`d` lower bound in `sum_siftBand_fixed_lower`. -/
private lemma fixed_lower_per_d_Theta {k N d : ℕ} {s s' ε M δ : ℝ}
    {g : ℝ → ℝ}
    (hN2 : 2 ≤ N) (hs : 2 ≤ s) (hss' : s < s') (hs' : s' ≤ 5) (hge2 : 2 ≤ s' - s' / s)
    (hε : 0 < ε) (hM_pos : 0 < M)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4) (hδab : δ / s' ≤ ((1 - 1 / s') - (1 - 1 / s)) / 2)
    (hδM : 10 * M * δ ≤ ε / 4)
    (hg_mono : MonotoneOn g (Set.Icc 1 10))
    (hg_bd : ∀ x ∈ Set.Icc (1 : ℝ) 10, 0 ≤ g x ∧ g x ≤ M)
    (spec : FactorSpec k N) (hgr : GridReady k N spec s s' δ)
    (hd : d ∈ Finset.Icc 1 N) (hw : sigmaWeight N spec.Vs d ≠ 0)
    (hs_fix_bounds : ∀ j ∈ Finset.Icc (k + 1) (gridTopIdx N (Qlevel N / spec.Vs.prod) s s'),
      let Vbar := Qlevel N / spec.Vs.prod
      let α := gridAlpha N Vbar s'
      let s_fix := fun j => s' * (1 - Real.log (α j) / Real.log Vbar)
      2 ≤ s_fix j ∧ s_fix j ≤ 5)
    (hsum_d : ∀ g_fn φ : ℝ → ℝ,
      AntitoneOn g_fn (Set.Icc (1 / s') (1 / s)) →
      (∀ t ∈ Set.Icc (1 / s') (1 / s), 0 ≤ g_fn t ∧ g_fn t ≤ M) →
      MonotoneOn φ (Set.Icc (1 / s') (1 / s)) →
      (∀ t ∈ Set.Icc (1 / s') (1 / s), 0 ≤ φ t ∧ φ t ≤ 2) →
      |∑ p ∈ siftBand N d ((dBar N d) ^ (1 / s')) ((dBar N d) ^ (1 / s)),
          g_fn (Real.log (p : ℝ) / Real.log (dBar N d)) *
            φ (Real.log (p : ℝ) / Real.log (dBar N d)) / ((p : ℝ) - 2) -
        ∫ t in (1 / s')..(1 / s), g_fn t * φ t / t| ≤ ε / 4)
    (hstrip_r3 : ∑ p ∈ (Finset.Ico (Nat.ceil (gridAlpha N (Qlevel N / spec.Vs.prod) s' 0))
        (Nat.ceil (gridAlpha N (Qlevel N / spec.Vs.prod) s' 0 * (Δgrid N) ^ k))).filter Nat.Prime,
        (1 : ℝ) / (p : ℝ) ≤ (ε / (32 * M)) / (Real.log (N : ℝ)) ^ 2)
    (hstrip_r1 : ∑ p ∈ (Finset.Ico
        (Nat.ceil (gridAlpha N (Qlevel N / spec.Vs.prod) s' (gridTopIdx N (Qlevel N / spec.Vs.prod) s s')))
        (Nat.ceil (gridAlpha N (Qlevel N / spec.Vs.prod) s' (gridTopIdx N (Qlevel N / spec.Vs.prod) s s') *
          (Δgrid N) ^ (k + 1)))).filter Nat.Prime,
        (1 : ℝ) / (p : ℝ) ≤ (ε / (32 * M)) / (Real.log (N : ℝ)) ^ 2) :
    let Vbar := Qlevel N / spec.Vs.prod
    let α := gridAlpha N Vbar s'
    let r := gridTopIdx N Vbar s s'
    let s_fix := fun j => s' * (1 - Real.log (α j) / Real.log Vbar)
    ((∫ t in (1 - 1 / s)..(1 - 1 / s'), g (s' * t) / (t * (1 - t))) - 7 * ε / 8) * ThetaTerm N d ≤
      ∑ j ∈ Finset.Icc (k + 1) r, ∑ p ∈ primeBand N (α j / Δgrid N) (α j),
        g (s_fix j) * ThetaTerm N (d * p) := by
  intro Vbar α r s_fix
  have hV_gt1 : 1 < Vbar := hgr.hV_gt1
  have hlogV_pos : 0 < Real.log Vbar := Real.log_pos hV_gt1
  have hlogΔ_pos : 0 < Real.log (Δgrid N) := Real.log_pos (Δgrid_gt_one hN2)
  have hr_ge : k + 2 ≤ r := hgr.hr_ge
  have hk1_le_r : k + 1 ≤ r := by omega
  obtain ⟨hα0_d, hd_αk, hαk_r, hαr_d, hd_hi⟩ := fixed_dBar_bands hN2 hs hss' spec hgr hw
  have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
  have hdb := spec.dBar_bounds hN2 hw
  have hdBar_gt1 : 1 < dBar N d := lt_of_lt_of_le hV_gt1 hdb.1
  have hlogdBar_pos : 0 < Real.log (dBar N d) := Real.log_pos hdBar_gt1
  have hT_nn : 0 ≤ ThetaTerm N d := ThetaTerm_nonneg hN2 spec hw
  have hinv_s'_nn : 0 ≤ 1 / s' := div_nonneg zero_le_one (by linarith)
  set h_p : ℕ → ℝ := fun p =>
    if p ∣ d then 0
    else g (s' * (1 - Real.log (p : ℝ) / Real.log (dBar N d)) - δ) * ThetaTerm N (d * p)
  have hpw_hp : ∑ p ∈ siftBand N d (α k) (α r), h_p p ≤
      ∑ j ∈ Finset.Icc (k + 1) r, ∑ p ∈ primeBand N (α j / Δgrid N) (α j),
        g (s_fix j) * ThetaTerm N (d * p) := by
    have h1 : ∑ p ∈ siftBand N d (α k) (α r), h_p p =
        ∑ p ∈ primeBand N (α k) (α r), h_p p := by
      rw [primeBand_split_dvd hgr.hαr_le_N h_p]
      have h0 : ∑ p ∈ (primeBand N (α k) (α r)).filter (fun p => p ∣ d), h_p p = 0 :=
        Finset.sum_eq_zero fun p hp => by simp [h_p, (Finset.mem_filter.mp hp).2]
      linarith
    rw [h1, ← Nat.add_sub_cancel k 1,
      ← sum_grid_primeBand_eq hN2 (by linarith) (by omega : 1 ≤ k + 1) hk1_le_r h_p]
    refine Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun p hp => ?_
    rcases Finset.mem_Icc.mp hj with ⟨hj1, hjr⟩
    rcases Finset.mem_filter.mp hp with ⟨_, hpP, _, _, hplo, hphi⟩
    have hplo' : α (j - 1) ≤ (p : ℝ) := by
      have := hplo; dsimp only [α] at this ⊢
      rw [show j = (j - 1) + 1 by omega, gridAlpha_div_Δ N hN2] at this; exact this
    have hαj_le : α j ≤ α r := (gridAlpha_strictMono hN2 (by linarith)).monotone hjr
    have hdp_gt1 : 1 < dBar N (d * p) := by
      unfold dBar; rw [Nat.cast_mul, ← div_div, one_lt_div (by exact_mod_cast hpP.pos)]
      have hp_lt_V : (p : ℝ) < Vbar := lt_of_lt_of_le (lt_of_lt_of_le hphi hαj_le)
        (hgr.hαr_le_V.trans (Real.rpow_le_self_of_one_le hV_gt1.le
          ((div_le_one (by linarith)).mpr (by linarith))))
      have : dBar N d = Qlevel N / (d : ℝ) := rfl
      linarith [hdb.1]
    have hTdp_nn : 0 ≤ ThetaTerm N (d * p) := by
      unfold ThetaTerm
      have := PrimeBV.li2_nonneg (N : ℝ)
      have := (ChenCore.singularFactor_pos N (d * p)).le
      have := Real.log_pos hdp_gt1
      positivity
    dsimp only [h_p]
    by_cases hpd : p ∣ d
    · simp only [hpd, ↓reduceIte]
      have hsf := hs_fix_bounds j hj
      exact mul_nonneg (hg_bd (s_fix j) ⟨by linarith [hsf.1], by linarith [hsf.2]⟩).1 hTdp_nn
    · simp only [hpd, ↓reduceIte]
      refine mul_le_mul_of_nonneg_right ?_ hTdp_nn
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpP.pos
      have hα_gt1 : 1 < α (j - 1) := lt_of_lt_of_le (by linarith [hgr.hα0_ge4])
        ((gridAlpha_strictMono hN2 (by linarith)).monotone (Nat.zero_le _))
      have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (lt_of_lt_of_le hα_gt1 hplo')
      have hlogp_le_V : Real.log (p : ℝ) ≤ Real.log Vbar := by
        have hp_le_V : (p : ℝ) ≤ Vbar := (hphi.le.trans hαj_le).trans
          (hgr.hαr_le_V.trans (Real.rpow_le_self_of_one_le hV_gt1.le
            ((div_le_one (by linarith)).mpr (by linarith))))
        exact Real.log_le_log hp_pos hp_le_V
      have hlogαj_le : Real.log (α j) ≤ Real.log (p : ℝ) + Real.log (Δgrid N) := by
        have h1 : α j ≤ (p : ℝ) * Δgrid N := by
          dsimp only [α]
          rw [show j = (j - 1) + 1 by omega, gridAlpha_succ]
          exact mul_le_mul_of_nonneg_right hplo' (Δgrid_pos hN2).le
        have h2 := Real.log_le_log (lt_trans zero_lt_one (lt_of_lt_of_le hα_gt1
          ((gridAlpha_strictMono hN2 (by linarith)).monotone (by omega : j - 1 ≤ j)))) h1
        rwa [Real.log_mul hp_pos.ne' (Δgrid_pos hN2).ne'] at h2
      have hlogdBar_le : Real.log (dBar N d) ≤ Real.log Vbar + (k : ℝ) * Real.log (Δgrid N) := by
        have h1 := Real.log_le_log (by linarith) hdb.2
        rwa [Real.log_mul (by linarith) (pow_pos (Δgrid_pos hN2) k).ne', Real.log_pow] at h1
      have hdiff_le : Real.log (α j) / Real.log Vbar - Real.log (p : ℝ) / Real.log (dBar N d) ≤
          (1 + (k : ℝ)) * Real.log (Δgrid N) / Real.log Vbar := by
        have h1 : Real.log (α j) / Real.log Vbar ≤ (Real.log (p : ℝ) + Real.log (Δgrid N)) / Real.log Vbar :=
          div_le_div_of_nonneg_right hlogαj_le hlogV_pos.le
        have h2 : Real.log (p : ℝ) / (Real.log Vbar + (k : ℝ) * Real.log (Δgrid N)) ≤
            Real.log (p : ℝ) / Real.log (dBar N d) :=
          div_le_div_of_nonneg_left hlogp_pos.le hlogdBar_pos hlogdBar_le
        have hden_pos : 0 < Real.log Vbar + (k : ℝ) * Real.log (Δgrid N) := by
          exact add_pos_of_pos_of_nonneg hlogV_pos (mul_nonneg (Nat.cast_nonneg k) hlogΔ_pos.le)
        have h3 : (Real.log (p : ℝ) + Real.log (Δgrid N)) / Real.log Vbar -
            Real.log (p : ℝ) / (Real.log Vbar + (k : ℝ) * Real.log (Δgrid N)) =
            Real.log (Δgrid N) / Real.log Vbar +
              (Real.log (p : ℝ) / (Real.log Vbar + (k : ℝ) * Real.log (Δgrid N))) *
              ((k : ℝ) * Real.log (Δgrid N) / Real.log Vbar) := by
          field_simp [hlogV_pos.ne', hden_pos.ne']; ring
        have h4 : Real.log (p : ℝ) / (Real.log Vbar + (k : ℝ) * Real.log (Δgrid N)) ≤ 1 := by
          rw [div_le_one hden_pos]; linarith [mul_nonneg (Nat.cast_nonneg k) hlogΔ_pos.le]
        have h5 : (Real.log (p : ℝ) / (Real.log Vbar + (k : ℝ) * Real.log (Δgrid N))) *
            ((k : ℝ) * Real.log (Δgrid N) / Real.log Vbar) ≤
            (k : ℝ) * Real.log (Δgrid N) / Real.log Vbar :=
          mul_le_of_le_one_left (div_nonneg (mul_nonneg (Nat.cast_nonneg k) hlogΔ_pos.le) hlogV_pos.le) h4
        have h6 : Real.log (Δgrid N) / Real.log Vbar + (k : ℝ) * Real.log (Δgrid N) / Real.log Vbar =
            (1 + (k : ℝ)) * Real.log (Δgrid N) / Real.log Vbar := by ring
        linarith
      have hgap : s' * (1 - Real.log (p : ℝ) / Real.log (dBar N d)) - s_fix j ≤ δ := by
        have h1 : s' * (1 - Real.log (p : ℝ) / Real.log (dBar N d)) - s_fix j =
            s' * (Real.log (α j) / Real.log Vbar - Real.log (p : ℝ) / Real.log (dBar N d)) := by
          dsimp [s_fix]; ring
        rw [h1]
        calc s' * (Real.log (α j) / Real.log Vbar - Real.log (p : ℝ) / Real.log (dBar N d))
            ≤ s' * ((1 + (k : ℝ)) * Real.log (Δgrid N) / Real.log Vbar) :=
              mul_le_mul_of_nonneg_left hdiff_le (by linarith)
          _ = (s' * (1 + (k : ℝ))) * Real.log (Δgrid N) / Real.log Vbar := by ring
          _ ≤ 10 * ((k : ℝ) + 12) * Real.log (Δgrid N) / Real.log Vbar :=
              div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_right (by nlinarith only [hs', Nat.cast_nonneg (α := ℝ) k]) hlogΔ_pos.le)
                hlogV_pos.le
          _ ≤ δ := hgr.hlog_ratio
      have harg_ge1 : 1 ≤ s' * (1 - Real.log (p : ℝ) / Real.log (dBar N d)) - δ := by
        have h1 : (p : ℝ) ≤ (dBar N d) ^ (1 / s) := (hphi.le.trans hαj_le).trans hαr_d
        have h2 : Real.log (p : ℝ) / Real.log (dBar N d) ≤ 1 / s := by
          rw [div_le_iff₀ hlogdBar_pos]
          have := Real.log_le_log hp_pos h1
          rw [Real.log_rpow (by linarith)] at this; linarith
        have h3 : s' - s' / s ≤ s' * (1 - Real.log (p : ℝ) / Real.log (dBar N d)) := by
          have := mul_le_mul_of_nonneg_left (by linarith : 1 - 1 / s ≤ 1 - Real.log (p : ℝ) / Real.log (dBar N d))
            (by linarith : 0 ≤ s')
          linarith [show s' * (1 - 1 / s) = s' - s' / s by ring]
        linarith
      have hsf := hs_fix_bounds j hj
      exact hg_mono ⟨harg_ge1, by linarith [hsf.2]⟩ ⟨by linarith [hsf.1], by linarith [hsf.2]⟩ (by linarith)
  set g_fn : ℝ → ℝ := fun u => g (s' * (1 - u) - δ)
  set φ_fn : ℝ → ℝ := fun u => 1 / (1 - u)
  have hhp_eq_sift : ∀ a b : ℝ, (dBar N d) ^ (1 / s') ≤ a → a ≤ b → b ≤ (dBar N d) ^ (1 / s) →
      ∑ p ∈ siftBand N d a b, h_p p =
        ThetaTerm N d * ∑ p ∈ siftBand N d a b,
          g_fn (Real.log (p : ℝ) / Real.log (dBar N d)) *
            φ_fn (Real.log (p : ℝ) / Real.log (dBar N d)) / ((p : ℝ) - 2) := fun a b _ _ hb => by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    rcases mem_siftBand.mp hp with ⟨hpP, hp2, hpnd, _, hhi⟩
    have hndd : ¬ p ∣ d := fun h => hpnd (dvd_mul_of_dvd_right h N)
    have hdp_gt1 : 1 < dBar N (d * p) := by
      unfold dBar; rw [Nat.cast_mul, ← div_div, one_lt_div (by exact_mod_cast hpP.pos)]
      have hp_lt_d : (p : ℝ) < dBar N d := lt_of_lt_of_le (lt_of_lt_of_le hhi hb)
        (Real.rpow_le_self_of_one_le hdBar_gt1.le ((div_le_one (by linarith)).mpr (by linarith)))
      have : dBar N d = Qlevel N / (d : ℝ) := rfl
      linarith
    have hT_eq := ThetaTerm_mul_prime_eq hN2 hd1 hpP hp2 hpnd hdp_gt1
    simp only [h_p, hndd, ↓reduceIte, g_fn, φ_fn, hT_eq]
    simp only [div_eq_mul_inv, mul_inv]; ring
  have hfull_split :
      ∑ p ∈ siftBand N d ((dBar N d) ^ (1 / s')) ((dBar N d) ^ (1 / s)), h_p p =
        (∑ p ∈ siftBand N d ((dBar N d) ^ (1 / s')) (α k), h_p p) +
        (∑ p ∈ siftBand N d (α k) (α r), h_p p) +
        (∑ p ∈ siftBand N d (α r) ((dBar N d) ^ (1 / s)), h_p p) := by
    rw [siftBand_union N d hd_αk (hαk_r.trans hαr_d), Finset.sum_union (siftBand_disjoint N d _ _ _),
      siftBand_union N d hαk_r hαr_d, Finset.sum_union (siftBand_disjoint N d _ _ _), add_assoc]
  have hstrip_bound : ∀ a b Y : ℝ, ∀ m : ℕ, (dBar N d) ^ (1 / s') ≤ a → a ≤ b →
      b ≤ (dBar N d) ^ (1 / s) → Y ≤ a → b ≤ Y * (Δgrid N) ^ m →
      (∑ p ∈ (Finset.Ico (Nat.ceil Y) (Nat.ceil (Y * (Δgrid N) ^ m))).filter Nat.Prime,
        (1 : ℝ) / (p : ℝ)) ≤ (ε / (32 * M)) / (Real.log (N : ℝ)) ^ 2 →
      ∑ p ∈ siftBand N d a b, h_p p ≤ (ε / 8) * ThetaTerm N d := by
    intro a b Y m ha hab hb hYa hbY hst
    rw [hhp_eq_sift a b ha hab hb]
    have hsub : siftBand N d a b ⊆
        (Finset.Ico (Nat.ceil Y) (Nat.ceil (Y * (Δgrid N) ^ m))).filter Nat.Prime := fun p hp => by
      rcases mem_siftBand.mp hp with ⟨hpP, _, _, hlo, hhi⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr
        ⟨Nat.ceil_le.mpr (hYa.trans hlo), Nat.lt_ceil.mpr (lt_of_lt_of_le hhi hbY)⟩, hpP⟩
    have hsum_le : ∑ p ∈ siftBand N d a b,
          g_fn (Real.log (p : ℝ) / Real.log (dBar N d)) *
            φ_fn (Real.log (p : ℝ) / Real.log (dBar N d)) / ((p : ℝ) - 2) ≤
        4 * M * ∑ p ∈ siftBand N d a b, (1 : ℝ) / (p : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun p hp => ?_
      rcases mem_siftBand.mp hp with ⟨_, _, _, hlo, hhi⟩
      have hp4 : (4 : ℝ) ≤ (p : ℝ) := hgr.hα0_ge4.trans (hα0_d.trans (ha.trans hlo))
      have hu_hi : Real.log (p : ℝ) / Real.log (dBar N d) ≤ 1 / s := by
        rw [div_le_iff₀ hlogdBar_pos]
        have := Real.log_le_log (by linarith) (hhi.le.trans hb)
        rw [Real.log_rpow (by linarith)] at this; linarith
      have hu_lo : 1 / s' ≤ Real.log (p : ℝ) / Real.log (dBar N d) := by
        rw [le_div_iff₀ hlogdBar_pos]
        have := Real.log_le_log (Real.rpow_pos_of_pos (by linarith) _) (ha.trans hlo)
        rw [Real.log_rpow (by linarith)] at this; linarith
      have harg_lo : 1 ≤ s' * (1 - Real.log (p : ℝ) / Real.log (dBar N d)) - δ := by
        have := mul_le_mul_of_nonneg_left (by linarith : 1 - 1 / s ≤ 1 - Real.log (p : ℝ) / Real.log (dBar N d))
          (by linarith : 0 ≤ s')
        linarith [show s' * (1 - 1 / s) = s' - s' / s by ring]
      have harg_hi : s' * (1 - Real.log (p : ℝ) / Real.log (dBar N d)) - δ ≤ 10 := by
        have h1 : 0 ≤ Real.log (p : ℝ) / Real.log (dBar N d) := hinv_s'_nn.trans hu_lo
        nlinarith only [hs, hss', hs', hδ0, h1]
      have hgu := hg_bd _ ⟨harg_lo, harg_hi⟩
      have h2 : Real.log (p : ℝ) / Real.log (dBar N d) ≤ 1 / 2 :=
        hu_hi.trans (one_div_le_one_div_of_le (by norm_num) hs)
      have hφ_le2 : φ_fn (Real.log (p : ℝ) / Real.log (dBar N d)) ≤ 2 := by
        dsimp [φ_fn]; rw [div_le_iff₀ (by linarith)]; linarith
      have hφ_nn : 0 ≤ φ_fn (Real.log (p : ℝ) / Real.log (dBar N d)) :=
        div_nonneg zero_le_one (by linarith)
      have hp2_inv : 1 / ((p : ℝ) - 2) ≤ 2 / (p : ℝ) := by
        rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
      calc g_fn (Real.log (p : ℝ) / Real.log (dBar N d)) *
            φ_fn (Real.log (p : ℝ) / Real.log (dBar N d)) / ((p : ℝ) - 2)
          ≤ (M * 2) * (2 / (p : ℝ)) := by
            rw [div_eq_mul_inv, ← one_div]
            exact mul_le_mul (mul_le_mul hgu.2 hφ_le2 hφ_nn hM_pos.le) hp2_inv
              (div_nonneg zero_le_one (by linarith)) (mul_nonneg hM_pos.le (by norm_num))
        _ = 4 * M * ((1 : ℝ) / (p : ℝ)) := by ring
    have hlog1 : (1 : ℝ) ≤ (Real.log (N : ℝ)) ^ 2 := by nlinarith only [hgr.hlogN_ge4]
    calc ThetaTerm N d * ∑ p ∈ siftBand N d a b,
          g_fn (Real.log (p : ℝ) / Real.log (dBar N d)) *
            φ_fn (Real.log (p : ℝ) / Real.log (dBar N d)) / ((p : ℝ) - 2)
        ≤ ThetaTerm N d * (4 * M * ((ε / (32 * M)) / (Real.log (N : ℝ)) ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (hsum_le.trans (mul_le_mul_of_nonneg_left
              ((Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans hst)
              (by positivity))) hT_nn
      _ ≤ ThetaTerm N d * (4 * M * (ε / (32 * M))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (div_le_self (by positivity) hlog1) (by positivity)) hT_nn
      _ = (ε / 8) * ThetaTerm N d := by field_simp [hM_pos.ne']; ring
  have hstrip_lo : ∑ p ∈ siftBand N d ((dBar N d) ^ (1 / s')) (α k), h_p p ≤ (ε / 8) * ThetaTerm N d :=
    hstrip_bound _ _ (α 0) k le_rfl hd_αk (hαk_r.trans hαr_d) hα0_d
      (by simp [α, gridAlpha]) hstrip_r3
  have hstrip_hi : ∑ p ∈ siftBand N d (α r) ((dBar N d) ^ (1 / s)), h_p p ≤ (ε / 8) * ThetaTerm N d :=
    hstrip_bound _ _ (α r) (k + 1) (hd_αk.trans hαk_r) hαr_d le_rfl le_rfl hd_hi hstrip_r1
  have hmain_ge :
      ((∫ t in (1 - 1 / s)..(1 - 1 / s'), g (s' * t) / (t * (1 - t))) - ε / 2) * ThetaTerm N d ≤
        ∑ p ∈ siftBand N d ((dBar N d) ^ (1 / s')) ((dBar N d) ^ (1 / s)), h_p p := by
    rw [hhp_eq_sift _ _ le_rfl (hd_αk.trans (hαk_r.trans hαr_d)) le_rfl]
    have hmem_arg : ∀ u ∈ Set.Icc (1 / s') (1 / s), s' * (1 - u) - δ ∈ Set.Icc (1 : ℝ) 10 := fun u hu => by
      have h1 : s' * (1 - 1 / s) ≤ s' * (1 - u) := mul_le_mul_of_nonneg_left (by linarith [hu.2]) (by linarith)
      have h2 : s' * (1 - 1 / s) = s' - s' / s := by ring
      have h3 : 0 ≤ u := hinv_s'_nn.trans hu.1
      exact ⟨by linarith, by nlinarith only [hs, hss', hs', hδ0, h3]⟩
    have hg_anti : AntitoneOn g_fn (Set.Icc (1 / s') (1 / s)) := fun u₁ hu₁ u₂ hu₂ h12 =>
      hg_mono (hmem_arg u₂ hu₂) (hmem_arg u₁ hu₁) (by nlinarith only [hs, hss', h12])
    have hg_fn_bd : ∀ u ∈ Set.Icc (1 / s') (1 / s), 0 ≤ g_fn u ∧ g_fn u ≤ M := fun u hu =>
      hg_bd _ (hmem_arg u hu)
    have hφ_mono : MonotoneOn φ_fn (Set.Icc (1 / s') (1 / s)) := fun u₁ _ u₂ hu₂ h12 => by
      have h2 : u₂ ≤ 1 / 2 := hu₂.2.trans (one_div_le_one_div_of_le (by norm_num) hs)
      exact one_div_le_one_div_of_le (by linarith) (by linarith)
    have hφ_bd : ∀ u ∈ Set.Icc (1 / s') (1 / s), 0 ≤ φ_fn u ∧ φ_fn u ≤ 2 := fun u hu => by
      have h2 : u ≤ 1 / 2 := hu.2.trans (one_div_le_one_div_of_le (by norm_num) hs)
      exact ⟨div_nonneg zero_le_one (by linarith), by dsimp [φ_fn]; rw [div_le_iff₀ (by linarith)]; linarith⟩
    have hasymp := (abs_le.mp (hsum_d g_fn φ_fn hg_anti hg_fn_bd hφ_mono hφ_bd)).1
    have hint_sub : ∫ u in (1 / s')..(1 / s), g_fn u * φ_fn u / u =
        ∫ t in (1 - 1 / s)..(1 - 1 / s'), g (s' * t - δ) / (t * (1 - t)) := by
      have hcongr : ∫ u in (1 / s')..(1 / s), g_fn u * φ_fn u / u =
          ∫ u in (1 / s')..(1 / s), g (s' * (1 - u) - δ) / (u * (1 - u)) :=
        intervalIntegral.integral_congr fun u _ => by
          dsimp [g_fn, φ_fn]; simp only [div_eq_mul_inv, mul_inv]; ring
      rw [hcongr]
      exact integral_one_sub_eq hs hss' (fun x => g (x - δ))
    have hshift := integral_shift_fixed_ge hs hss' hs' hge2 hδ0 hδ1 hδab hg_mono hg_bd
    have hge : (∫ t in (1 - 1 / s)..(1 - 1 / s'), g (s' * t) / (t * (1 - t))) - ε / 2 ≤
        ∑ p ∈ siftBand N d ((dBar N d) ^ (1 / s')) ((dBar N d) ^ (1 / s)),
          g_fn (Real.log (p : ℝ) / Real.log (dBar N d)) *
            φ_fn (Real.log (p : ℝ) / Real.log (dBar N d)) / ((p : ℝ) - 2) := by linarith
    have hmul := mul_le_mul_of_nonneg_left hge hT_nn
    linarith
  have hεT : 0 ≤ ε * ThetaTerm N d := mul_nonneg hε.le hT_nn
  linarith only [hpw_hp, hfull_split, hstrip_lo, hstrip_hi, hmain_ge, hεT]

/-- Uniform 1-prime weighted sieve lower bound with fixed sifting level `d̄^{1/s'}`. -/
theorem sum_siftBand_fixed_lower (k N₀_ref : ℕ) {s s' ε : ℝ}
    (hs : 2 ≤ s) (hss' : s < s') (hs' : s' ≤ 5) (hge2 : 2 ≤ s' - s' / s) (hε : 0 < ε) :
    ∃ N₁ : ℕ, 4 ≤ N₁ ∧ ∀ N : ℕ, N₁ ≤ N → Even N → ∀ spec : FactorSpec k N,
      ((∫ t in (1 - 1 / s)..(1 - 1 / s'),
          (a_sieve (s' * t) + h_kN (k + 1) N₀_ref (s' * t)) / (t * (1 - t))) - ε) *
        Theta N spec.Vs ≤
      ∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d *
        ∑ p ∈ siftBand N d ((dBar N d) ^ (1 / s')) ((dBar N d) ^ (1 / s)),
          siftCount N (d * p) ((dBar N d) ^ (1 / s')) := by
  set g : ℝ → ℝ := fun x => a_sieve x + h_kN (k + 1) N₀_ref x
  have hg_mono : MonotoneOn g (Set.Icc 1 10) := a_add_h_kN_monotoneOn (k + 1) N₀_ref
  set M : ℝ := g 10 + 1
  have hg_bd : ∀ x ∈ Set.Icc (1 : ℝ) 10, 0 ≤ g x ∧ g x ≤ M := fun x hx =>
    ⟨a_add_h_kN_nonneg (k + 1) N₀_ref x,
      (hg_mono hx ⟨by norm_num, le_rfl⟩ hx.2).trans (by dsimp [M]; linarith)⟩
  have hM_pos : 0 < M := lt_of_le_of_lt (a_add_h_kN_nonneg (k + 1) N₀_ref 10) (by dsimp [M]; linarith)
  have hdiff_pos : 0 < (1 - 1 / s') - (1 - 1 / s) := by
    have := one_div_lt_one_div_of_lt (by linarith : 0 < s) hss'; linarith
  set δ : ℝ := min (min (1 / 4) (s' * (((1 - 1 / s') - (1 - 1 / s)) / 2))) (ε / (40 * M))
  have hδ0 : 0 < δ := lt_min (lt_min (by norm_num) (mul_pos (by linarith) (half_pos hdiff_pos))) (by positivity)
  have hδ1 : δ ≤ 1 / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hδab : δ / s' ≤ ((1 - 1 / s') - (1 - 1 / s)) / 2 :=
    (div_le_iff₀ (by linarith : 0 < s')).mpr (by
      have : δ ≤ s' * (((1 - 1 / s') - (1 - 1 / s)) / 2) := (min_le_left _ _).trans (min_le_right _ _)
      linarith)
  have hδM : 10 * M * δ ≤ ε / 4 := by
    have h1 : δ ≤ ε / (40 * M) := min_le_right _ _
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 10 * M)
    have h3 : 10 * M * (ε / (40 * M)) = ε / 4 := by field_simp [hM_pos.ne']; ring
    linarith
  set α_w : ℝ := δ₀ ^ (1 + k)
  have hαw_pos : 0 < α_w := pow_pos δ₀_pos _
  set α_p : ℝ := α_w / 10
  have hαp_pos : 0 < α_p := by dsimp [α_p]; positivity
  obtain ⟨N_Th, hNTh4, hTh_pos⟩ := Theta_pos_of_lower (k + 1)
  obtain ⟨N_sum, _, hsum_asymp⟩ := prime_weighted_sum_asymp_anti_mul_mono
    (α := α_w) (a := 1 / s') (b := 1 / s) (Mg := M) (Mφ := 2) (ε := ε / 4)
    hαw_pos (div_pos one_pos (by linarith)) (one_div_lt_one_div_of_lt (by linarith) hss')
    ((div_le_one (by linarith)).mpr (by linarith)) hM_pos.le (by norm_num) (by positivity)
  obtain ⟨N_r1, _, hr1⟩ := thin_strip_prime_recip_le hαp_pos (k + 1) (ε := ε / (32 * M)) (by positivity)
  obtain ⟨N_r3, _, hr3⟩ := thin_strip_prime_recip_le hαp_pos k (ε := ε / (32 * M)) (by positivity)
  obtain ⟨N_dvd, _, hNdvd⟩ := SieveDirect.exists_nat_log_pow_le_rpow
    (c := ε / (8 * ((k : ℝ) + 1))) (α := α_p) (by positivity) hαp_pos 2
  obtain ⟨N_grid, _, hgrid⟩ := exists_gridReady k hs hss' (by linarith : s' ≤ 10) hδ0 hδ1
  set N₁ : ℕ := max (max N₀_ref N_Th) (max (max N_sum N_r1) (max (max N_r3 N_dvd) N_grid))
  refine ⟨N₁, le_trans hNTh4 ((le_max_right _ _).trans (le_max_left _ _)), fun N hN hEven spec => ?_⟩
  have hN_ref : N₀_ref ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
  have hN_Th : N_Th ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
  have hN_sum : N_sum ≤ N := ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hN
  have hN_r1 : N_r1 ≤ N := ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hN
  have hN_r3 : N_r3 ≤ N :=
    ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hN
  have hN_dvd : N_dvd ≤ N :=
    ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hN
  have hN_grid : N_grid ≤ N := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hN
  have hN4 : 4 ≤ N := hNTh4.trans hN_Th
  have hN1 : 1 ≤ N := by omega
  have hN2 : 2 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hgr := hgrid N hN_grid spec
  set Vbar : ℝ := Qlevel N / spec.Vs.prod
  set α : ℕ → ℝ := gridAlpha N Vbar s'
  set r : ℕ := gridTopIdx N Vbar s s'
  have hV_gt1 : 1 < Vbar := hgr.hV_gt1
  have hlogV_pos : 0 < Real.log Vbar := Real.log_pos hV_gt1
  have hαk_ge_N : (N : ℝ) ^ α_p ≤ α k :=
    hgr.hα0_ge_N.trans ((gridAlpha_strictMono hN2 (by linarith)).monotone (Nat.zero_le k))
  set s_fix : ℕ → ℝ := fun j => s' * (1 - Real.log (α j) / Real.log Vbar)
  have hs_fix_bounds : ∀ j ∈ Finset.Icc (k + 1) r, 2 ≤ s_fix j ∧ s_fix j ≤ 5 := fun j hj => by
    rcases Finset.mem_Icc.mp hj with ⟨_, hjr⟩
    have hα_le : α j ≤ Vbar ^ (1 / s) := gridAlpha_le_of_le_top hN2 hV_gt1 (by linarith) hss' hjr
    have hα_gt1 : 1 < α j := lt_of_lt_of_le (by linarith [hgr.hα0_ge4])
      ((gridAlpha_strictMono hN2 (by linarith)).monotone (Nat.zero_le j))
    have hlogα_le : Real.log (α j) / Real.log Vbar ≤ 1 / s := by
      rw [div_le_iff₀ hlogV_pos]
      have := Real.log_le_log (by linarith) hα_le
      rw [Real.log_rpow (by linarith)] at this; linarith
    have hlogα_nn : 0 ≤ Real.log (α j) / Real.log Vbar := div_nonneg (Real.log_pos hα_gt1).le hlogV_pos.le
    constructor
    · dsimp [s_fix]
      have h1 : s' * (1 - 1 / s) ≤ s' * (1 - Real.log (α j) / Real.log Vbar) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have h2 : s' * (1 - 1 / s) = s' - s' / s := by ring
      linarith
    · dsimp [s_fix]; nlinarith only [hs, hss', hs', hlogα_nn]
  set E_dvd : ℝ := ∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d *
    ∑ p ∈ (primeBand N (α k) (α r)).filter (fun p => p ∣ d),
      siftCount N (d * p) ((dBar N d) ^ (1 / s'))
  have hEdvd_le : E_dvd ≤ (ε / 8) * Theta N spec.Vs := by
    rw [Theta_eq_sum_ThetaTerm, Finset.mul_sum]
    refine Finset.sum_le_sum fun d hd => ?_
    by_cases hw : sigmaWeight N spec.Vs d = 0
    · simp [hw]
    · rw [← mul_assoc, mul_comm (ε / 8), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (sigmaWeight_nonneg N spec.Vs d)
      have h1 := sum_dvd_siftCount_le_ThetaTerm (hi := α r) hN4 spec hd hw hαk_ge_N
        (fun _ => (dBar N d) ^ (1 / s'))
      have h2 := hNdvd N hN_dvd
      have hNα_pos : 0 < (N : ℝ) ^ α_p := Real.rpow_pos_of_pos hNpos α_p
      have h3 : (k : ℝ) * (Real.log (N : ℝ)) ^ 2 / (N : ℝ) ^ α_p ≤ ε / 8 := by
        rw [div_le_iff₀ hNα_pos]
        have h4 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ (k : ℝ) + 1)
        have hid : ((k : ℝ) + 1) * (ε / (8 * ((k : ℝ) + 1)) * (N : ℝ) ^ α_p) = (ε / 8) * (N : ℝ) ^ α_p := by
          field_simp [(show (k : ℝ) + 1 ≠ 0 by positivity)]
        have h5 : (k : ℝ) * (Real.log (N : ℝ)) ^ 2 ≤ ((k : ℝ) + 1) * (Real.log (N : ℝ)) ^ 2 := by
          nlinarith only [sq_nonneg (Real.log (N : ℝ))]
        linarith
      exact h1.trans (mul_le_mul_of_nonneg_right h3 (ThetaTerm_nonneg hN2 spec hw))
  have hPhi_le_S := fixed_lower_Phi_le_S hN2 hs hss' hs' spec hgr hs_fix_bounds
  have hTheta_lb :
      ((∫ t in (1 - 1 / s)..(1 - 1 / s'), g (s' * t) / (t * (1 - t))) - 7 * ε / 8) *
          Theta N spec.Vs ≤
        ∑ j ∈ Finset.Icc (k + 1) r, g (s_fix j) * Theta N (α j :: spec.Vs) := by
    have hunfold : ∑ j ∈ Finset.Icc (k + 1) r, g (s_fix j) * Theta N (α j :: spec.Vs) =
        ∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d *
          ∑ j ∈ Finset.Icc (k + 1) r, ∑ p ∈ primeBand N (α j / Δgrid N) (α j),
            g (s_fix j) * ThetaTerm N (d * p) := by
      have h1 : ∀ j ∈ Finset.Icc (k + 1) r, g (s_fix j) * Theta N (α j :: spec.Vs) =
          ∑ d ∈ Finset.Icc 1 N, sigmaWeight N spec.Vs d *
            ∑ p ∈ primeBand N (α j / Δgrid N) (α j), g (s_fix j) * ThetaTerm N (d * p) := fun j hj => by
        rw [Theta_cons_unfold spec (α j) hN2
          (gridAlpha_ge_W_succ hN2 spec (by linarith) (by linarith) j)
          (gridAlpha_prod_sq_le_Q hN2 spec hs hss' (Finset.mem_Icc.mp hj).2), Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ => by rw [mul_left_comm, Finset.mul_sum]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => by rw [← Finset.mul_sum]
    rw [hunfold, Theta_eq_sum_ThetaTerm, Finset.mul_sum]
    refine Finset.sum_le_sum fun d hd => ?_
    by_cases hw : sigmaWeight N spec.Vs d = 0
    · simp [hw]
    · rw [← mul_assoc,
        mul_comm ((∫ t in (1 - 1 / s)..(1 - 1 / s'), g (s' * t) / (t * (1 - t))) - 7 * ε / 8),
        mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (sigmaWeight_nonneg N spec.Vs d)
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
      have hdN : d ≤ N := (Finset.mem_Icc.mp hd).2
      have hdBar_ge_N : (N : ℝ) ^ α_w ≤ dBar N d := dBar_ge_W hN2 spec hw
      have hdBar_leN : dBar N d ≤ (N : ℝ) := by
        unfold dBar
        exact (div_le_self (Qlevel_pos hN1).le (by exact_mod_cast hd1)).trans (Qlevel_le_self hN1)
      exact fixed_lower_per_d_Theta hN2 hs hss' hs' hge2 hε hM_pos hδ0 hδ1 hδab hδM hg_mono hg_bd
        spec hgr hd hw hs_fix_bounds
        (fun g_fn φ hg1 hg2 hφ1 hφ2 =>
          hsum_asymp N d (dBar N d) g_fn φ hN_sum hd1 hdN hdBar_ge_N hdBar_leN hg1 hg2 hφ1 hφ2)
        (hr3 N hN_r3 (α 0) hgr.hα0_ge_N hgr.hα0_mul_le_N)
        (hr1 N hN_r1 (α r)
          (hgr.hα0_ge_N.trans ((gridAlpha_strictMono hN2 (by linarith)).monotone (Nat.zero_le r)))
          hgr.hαr_mul_le_N)
  have hTheta_le_Phi : ∑ j ∈ Finset.Icc (k + 1) r, g (s_fix j) * Theta N (α j :: spec.Vs) ≤
      ∑ j ∈ Finset.Icc (k + 1) r, Phi N (α j :: spec.Vs) (s_fix j) :=
    Finset.sum_le_sum fun j hj => by
      have hαW := gridAlpha_ge_W_succ hN2 spec (s' := s') (by linarith) (by linarith) j
      have hαsq := gridAlpha_prod_sq_le_Q hN2 spec hs hss' (Finset.mem_Icc.mp hj).2
      have hThj : 0 < Theta N (α j :: spec.Vs) :=
        Theta_cons_pos_of_insert hN2 spec (α j) hαW hαsq (hTh_pos N hN_Th)
      exact Phi_cons_ge_of_h_kN hN2 hN_ref hEven spec hαW hαsq hThj
  linarith

end Chen1978
