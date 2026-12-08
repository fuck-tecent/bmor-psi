import Mathlib
import Conjectures.Goldbach.CentralSieveUpper
import Conjectures.Goldbach.SingleNSquareShiftFiveHalvesGrh
import Conjectures.Goldbach.SingleNQuadraticPolyShiftGrh.SingularTail
import Conjectures.Goldbach.SingleNQuadraticPolyShiftGrh.PolySieveL2
import Conjectures.Goldbach.SingleNQuadraticPolyShiftGrh.CircleMethod

/-
GRH asymptotic and positive-proportion Goldbach shifts for general quadratic
polynomials P(m) = a m^2 + b m + c (a >= 1), proving
Conjectures.Goldbach.SingleNQuadraticPolyShiftGrh.
-/

open scoped BigOperators
open MeasureTheory Filter Topology
open Conjectures.Goldbach
open Conjectures.Goldbach.SingleNQuadraticPolyShiftGrh.SingularTail
open Conjectures.Goldbach.SingleNQuadraticPolyShiftGrh.PolySieveL2
open Conjectures.Goldbach.SingleNQuadraticPolyShiftGrh.CircleMethod

namespace Conjectures.Goldbach.SingleNQuadraticPolyShiftGrhAux

noncomputable section

private def W_narrow_bump : ContDiffBump (1 / 2 : ℝ) :=
  ⟨1 / 20, 1 / 10, by norm_num, by norm_num⟩

private def W_narrow : ℝ → ℝ := W_narrow_bump

private lemma W_narrow_contDiff (j : ℕ) : ContDiff ℝ j W_narrow := W_narrow_bump.contDiff
private lemma W_narrow_nonneg (x : ℝ) : 0 ≤ W_narrow x := W_narrow_bump.nonneg
private lemma W_narrow_le_one (x : ℝ) : W_narrow x ≤ 1 := W_narrow_bump.le_one

private lemma W_narrow_support_narrow : Function.support W_narrow ⊆ Set.Icc (2 / 5 : ℝ) (3 / 5) := by
  intro x hx
  have hball : x ∈ Metric.ball (1 / 2 : ℝ) (1 / 10) := by
    have := W_narrow_bump.support_eq
    change x ∈ Function.support W_narrow_bump at hx
    rwa [this] at hx
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hball
  exact ⟨by linarith, by linarith⟩

private lemma W_narrow_support : Function.support W_narrow ⊆ Set.Icc (1 / 5 : ℝ) (4 / 5) :=
  W_narrow_support_narrow.trans (Set.Icc_subset_Icc (by norm_num) (by norm_num))

private lemma W_narrow_cW_ge :
    (1 / 10 : ℝ) ≤ intervalIntegral (fun u : ℝ => W_narrow u * W_narrow (1 - u)) 0 1 volume := by
  let f : ℝ → ℝ := fun u => W_narrow u * W_narrow (1 - u)
  have hf_cont : Continuous f :=
    (W_narrow_contDiff 0).continuous.mul ((W_narrow_contDiff 0).continuous.comp (continuous_const.sub continuous_id))
  have hf_nn : ∀ u : ℝ, 0 ≤ f u := fun u => mul_nonneg (W_narrow_nonneg u) (W_narrow_nonneg (1 - u))
  have hs1 := intervalIntegral.integral_add_adjacent_intervals
    (hf_cont.intervalIntegrable (0 : ℝ) (9 / 20) (μ := volume))
    (hf_cont.intervalIntegrable (9 / 20 : ℝ) (11 / 20) (μ := volume))
  have hs2 := intervalIntegral.integral_add_adjacent_intervals
    (hf_cont.intervalIntegrable (0 : ℝ) (11 / 20) (μ := volume))
    (hf_cont.intervalIntegrable (11 / 20 : ℝ) 1 (μ := volume))
  have h1 : 0 ≤ intervalIntegral f 0 (9 / 20) volume :=
    intervalIntegral.integral_nonneg (by norm_num) fun u _ => hf_nn u
  have h3 : 0 ≤ intervalIntegral f (11 / 20) 1 volume :=
    intervalIntegral.integral_nonneg (by norm_num) fun u _ => hf_nn u
  have hmid : intervalIntegral f (9 / 20) (11 / 20) volume = 1 / 10 := by
    have hcongr : intervalIntegral f (9 / 20) (11 / 20) volume =
        intervalIntegral (fun _ : ℝ => (1 : ℝ)) (9 / 20) (11 / 20) volume := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le (by norm_num : (9 / 20 : ℝ) ≤ 11 / 20)] at hu
      have hu1 : u ∈ Metric.closedBall (1 / 2 : ℝ) (1 / 20) := by
        rw [Metric.mem_closedBall, Real.dist_eq, abs_le]; constructor <;> linarith [hu.1, hu.2]
      have hu2 : 1 - u ∈ Metric.closedBall (1 / 2 : ℝ) (1 / 20) := by
        rw [Metric.mem_closedBall, Real.dist_eq, abs_le]; constructor <;> linarith [hu.1, hu.2]
      have hw1 : W_narrow u = 1 := W_narrow_bump.one_of_mem_closedBall hu1
      have hw2 : W_narrow (1 - u) = 1 := W_narrow_bump.one_of_mem_closedBall hu2
      change W_narrow u * W_narrow (1 - u) = 1
      rw [hw1, hw2, mul_one]
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]; norm_num
  linarith

private lemma phi_fn_sum_ge {M : ℕ} (hM : 32 ≤ M) :
    (M : ℝ) / 16 ≤ ∑ m ∈ Finset.Icc 1 M, SingleNSquareShiftFiveHalvesGrhAux.phi_fn ((m : ℝ) / (M : ℝ)) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  set lo : ℕ := ⌈(11 : ℝ) * (M : ℝ) / 16⌉₊
  set hi : ℕ := ⌊(13 : ℝ) * (M : ℝ) / 16⌋₊
  have hlo1 : 1 ≤ lo := Nat.one_le_iff_ne_zero.mpr (by
    intro h0
    have h : (11 : ℝ) * (M : ℝ) / 16 ≤ (lo : ℝ) := Nat.le_ceil _
    rw [h0, Nat.cast_zero] at h; linarith)
  have hhiM : hi ≤ M := Nat.floor_le_of_le (by linarith)
  have hlo_lt : (lo : ℝ) < 11 * (M : ℝ) / 16 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hhi_gt : 13 * (M : ℝ) / 16 - 1 < (hi : ℝ) := Nat.sub_one_lt_floor _
  have hlo_le_hi : lo ≤ hi := by
    have hMR : (32 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have h1 : (lo : ℝ) < (hi : ℝ) := by linarith
    exact_mod_cast h1.le
  have hsub : Finset.Icc lo hi ⊆ Finset.Icc 1 M := fun m hm => by
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hm
    exact Finset.mem_Icc.mpr ⟨hlo1.trans h1, h2.trans hhiM⟩
  have hone : ∀ m ∈ Finset.Icc lo hi,
      SingleNSquareShiftFiveHalvesGrhAux.phi_fn ((m : ℝ) / (M : ℝ)) = 1 := by
    intro m hm
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hm
    have hm_lo : 11 * (M : ℝ) / 16 ≤ (m : ℝ) :=
      (Nat.le_ceil _).trans (show (lo : ℝ) ≤ (m : ℝ) from by exact_mod_cast h1)
    have hm_hi : (m : ℝ) ≤ 13 * (M : ℝ) / 16 := (by exact_mod_cast h2 : (m : ℝ) ≤ (hi : ℝ)).trans (Nat.floor_le (by positivity))
    have hball : (m : ℝ) / (M : ℝ) ∈ Metric.closedBall (3 / 4 : ℝ) (1 / 16) := by
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
      constructor
      · have : (11 / 16 : ℝ) ≤ (m : ℝ) / (M : ℝ) := (le_div_iff₀ hMpos).mpr (by linarith)
        linarith
      · have : (m : ℝ) / (M : ℝ) ≤ (13 / 16 : ℝ) := (div_le_iff₀ hMpos).mpr (by linarith)
        linarith
    exact SingleNSquareShiftFiveHalvesGrhAux.phi_bump.one_of_mem_closedBall hball
  calc (M : ℝ) / 16
      ≤ ((hi + 1 - lo : ℕ) : ℝ) := by
        have hMR : (32 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
        rw [Nat.cast_sub (by omega : lo ≤ hi + 1)]; push_cast; linarith
    _ = ((Finset.Icc lo hi).card : ℝ) := by rw [Nat.card_Icc]
    _ = ∑ _m ∈ Finset.Icc lo hi, (1 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    _ = ∑ m ∈ Finset.Icc lo hi, SingleNSquareShiftFiveHalvesGrhAux.phi_fn ((m : ℝ) / (M : ℝ)) :=
        Finset.sum_congr rfl fun m hm => (hone m hm).symm
    _ ≤ ∑ m ∈ Finset.Icc 1 M, SingleNSquareShiftFiveHalvesGrhAux.phi_fn ((m : ℝ) / (M : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ => SingleNSquareShiftFiveHalvesGrhAux.phi_fn_nonneg _

private lemma eventually_five_halves_M {C₀ : ℝ} (hC₀ : 1 ≤ C₀) :
    ∃ N_ev : ℕ, ∀ N : ℕ, N_ev ≤ N →
      let M : ℕ := ⌊C₀ * (Real.log (N : ℝ)) ^ ((5 : ℝ) / 2)⌋₊
      32 ≤ M ∧
      C₀ * (Real.log (N : ℝ)) ^ ((5 : ℝ) / 2) / 2 ≤ (M : ℝ) ∧
      (Real.log (N : ℝ)) ^ 2 ≤ (M : ℝ) ∧
      (M : ℝ) ^ 4 ≤ (N : ℝ) := by
  have ht_log : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ht_log10 : Tendsto (fun N : ℕ => (Real.log (N : ℝ)) ^ 10 / (N : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => (Real.log x) ^ 10 / x) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 10 (by norm_num : (1 : ℝ) ≠ 0)
    exact h1.comp tendsto_natCast_atTop_atTop
  have hC4_pos : 0 < C₀ ^ 4 := by positivity
  have hev : ∀ᶠ N : ℕ in atTop,
      (64 : ℝ) ≤ Real.log (N : ℝ) ∧
      (Real.log (N : ℝ)) ^ 10 / (N : ℝ) < 1 / C₀ ^ 4 ∧
      1 ≤ N := by
    filter_upwards [ht_log.eventually (eventually_ge_atTop (64 : ℝ)),
      ht_log10.eventually (gt_mem_nhds (div_pos one_pos hC4_pos)),
      eventually_ge_atTop 1] with N h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨N_ev, hN_ev⟩ := eventually_atTop.mp hev
  refine ⟨N_ev, fun N hN => ?_⟩
  obtain ⟨hlog64, hlog10, hN1⟩ := hN_ev N hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hlog_pos : 0 < Real.log (N : ℝ) := by linarith
  set L52 : ℝ := (Real.log (N : ℝ)) ^ ((5 : ℝ) / 2)
  have hL52_eq : L52 = (Real.log (N : ℝ)) ^ 2 * Real.sqrt (Real.log (N : ℝ)) := by
    dsimp only [L52]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (Real.log (N : ℝ)) 2, ← Real.rpow_add hlog_pos]; norm_num
  have hsqrt_ge8 : (8 : ℝ) ≤ Real.sqrt (Real.log (N : ℝ)) := by
    rw [show (8 : ℝ) = Real.sqrt 64 by norm_num]; exact Real.sqrt_le_sqrt hlog64
  have hL52_ge : 8 * (Real.log (N : ℝ)) ^ 2 ≤ L52 := by
    rw [hL52_eq]; nlinarith [sq_nonneg (Real.log (N : ℝ))]
  have hC0L52_ge : 64 ≤ C₀ * L52 := by
    have h1 : (64 : ℝ) ≤ (Real.log (N : ℝ)) ^ 2 := by nlinarith
    have h2 : (64 : ℝ) ≤ L52 := by linarith
    nlinarith
  set M : ℕ := ⌊C₀ * L52⌋₊
  have hM_gt : C₀ * L52 - 1 < (M : ℝ) := Nat.sub_one_lt_floor _
  have hM_le : (M : ℝ) ≤ C₀ * L52 := Nat.floor_le (by positivity)
  have hM_half : C₀ * L52 / 2 ≤ (M : ℝ) := by linarith
  have hM32 : 32 ≤ M := by
    have h1 : (32 : ℝ) ≤ (M : ℝ) := by linarith
    exact_mod_cast h1
  have hMlo : (Real.log (N : ℝ)) ^ 2 ≤ (M : ℝ) := by
    have h1 : 4 * (Real.log (N : ℝ)) ^ 2 ≤ C₀ * L52 / 2 := by nlinarith
    linarith [sq_nonneg (Real.log (N : ℝ))]
  have hM4 : (M : ℝ) ^ 4 ≤ (N : ℝ) := by
    have hL52_pow4 : L52 ^ 4 = (Real.log (N : ℝ)) ^ 10 := by
      dsimp only [L52]
      rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hlog_pos.le]
      norm_num
    have h1 : (M : ℝ) ^ 4 ≤ (C₀ * L52) ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg M) hM_le 4
    have h2 : (C₀ * L52) ^ 4 = C₀ ^ 4 * (Real.log (N : ℝ)) ^ 10 := by rw [mul_pow, hL52_pow4]
    have h3 : (Real.log (N : ℝ)) ^ 10 < (N : ℝ) / C₀ ^ 4 := by
      have := (div_lt_iff₀ hNpos).mp hlog10
      have h4 : (1 / C₀ ^ 4) * (N : ℝ) = (N : ℝ) / C₀ ^ 4 := by ring
      linarith
    have h4 : C₀ ^ 4 * (Real.log (N : ℝ)) ^ 10 < (N : ℝ) := by
      have := (lt_div_iff₀ hC4_pos).mp h3
      linarith
    linarith
  exact ⟨hM32, hM_half, hMlo, hM4⟩

private lemma R_W_narrow_le_central {N v : ℕ} (hN10 : 10 ≤ N)
    (hv_lo : 9 * N < 10 * v) (hv_hi : 10 * v < 11 * N) :
    let θw : ℕ → ℝ := fun n => if Nat.Prime n then Real.log (n : ℝ) else 0
    Finset.sum (Finset.range (v + 1)) (fun p =>
      (W_narrow ((p : ℝ) / (N : ℝ)) * θw p) * (W_narrow (((v - p : ℕ) : ℝ) / (N : ℝ)) * θw (v - p))) ≤
    ∑ p ∈ (Finset.range (v + 1)).filter (fun p => v ≤ 3 * p ∧ 3 * p ≤ 2 * v), θw p * θw (v - p) := by
  intro θw
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hθ_nn : ∀ n : ℕ, 0 ≤ θw n := fun n => by
    dsimp only [θw]; split_ifs with hp
    · exact Real.log_nonneg (by exact_mod_cast hp.one_le)
    · exact le_rfl
  rw [Finset.sum_filter]
  refine Finset.sum_le_sum fun p _ => ?_
  by_cases hW0 : W_narrow ((p : ℝ) / (N : ℝ)) = 0
  · rw [hW0, zero_mul, zero_mul]
    split_ifs
    · exact mul_nonneg (hθ_nn p) (hθ_nn (v - p))
    · exact le_rfl
  · have hmem := W_narrow_support_narrow (Function.mem_support.mpr hW0)
    have hlo : 2 * N ≤ 5 * p := by
      have h1 := (le_div_iff₀ hNpos).mp hmem.1
      have h2 : 2 * (N : ℝ) ≤ 5 * (p : ℝ) := by linarith
      exact_mod_cast h2
    have hhi : 5 * p ≤ 3 * N := by
      have h1 := (div_le_iff₀ hNpos).mp hmem.2
      have h2 : 5 * (p : ℝ) ≤ 3 * (N : ℝ) := by linarith
      exact_mod_cast h2
    have hcent : v ≤ 3 * p ∧ 3 * p ≤ 2 * v := ⟨by omega, by omega⟩
    rw [if_pos hcent]
    have h1 : W_narrow ((p : ℝ) / (N : ℝ)) * θw p ≤ θw p :=
      mul_le_of_le_one_left (hθ_nn p) (W_narrow_le_one _)
    have h2 : W_narrow (((v - p : ℕ) : ℝ) / (N : ℝ)) * θw (v - p) ≤ θw (v - p) :=
      mul_le_of_le_one_left (hθ_nn (v - p)) (W_narrow_le_one _)
    exact mul_le_mul h1 h2 (mul_nonneg (W_narrow_nonneg _) (hθ_nn _)) (hθ_nn p)

private lemma poly_val_abs_bound_root (a : ℕ) (b c_poly : ℤ) {M : ℕ} (hM1 : 1 ≤ M) :
    ∀ m ∈ Finset.Icc 1 M,
      |polyVal a b c_poly m| ≤ ((a + b.natAbs + c_poly.natAbs + 1 : ℕ) : ℤ) * (M : ℤ) ^ 2 := by
  intro m hm
  have hmM : m ≤ M := (Finset.mem_Icc.mp hm).2
  unfold polyVal
  have hab1 := abs_add_le ((a : ℤ) * (m : ℤ) ^ 2 + b * (m : ℤ)) c_poly
  have hab2 := abs_add_le ((a : ℤ) * (m : ℤ) ^ 2) (b * (m : ℤ))
  have hab : |(a : ℤ) * (m : ℤ) ^ 2 + b * (m : ℤ) + c_poly| ≤
      |(a : ℤ) * (m : ℤ) ^ 2| + |b * (m : ℤ)| + |c_poly| := by linarith
  have ha_abs : |(a : ℤ) * (m : ℤ) ^ 2| = (a : ℤ) * (m : ℤ) ^ 2 := abs_of_nonneg (by positivity)
  have hb_abs : |b * (m : ℤ)| = (b.natAbs : ℤ) * (m : ℤ) := by
    rw [abs_mul, Int.abs_eq_natAbs, abs_of_nonneg (Int.natCast_nonneg m)]
  have hc_abs : |c_poly| = (c_poly.natAbs : ℤ) := Int.abs_eq_natAbs c_poly
  have hm_le : (m : ℤ) ≤ (M : ℤ) := by exact_mod_cast hmM
  have hM1z : (1 : ℤ) ≤ (M : ℤ) := by omega
  have hm2_le : (m : ℤ) ^ 2 ≤ (M : ℤ) ^ 2 := by nlinarith
  have hm_le_M2 : (m : ℤ) ≤ (M : ℤ) ^ 2 := by nlinarith
  have h1_le_M2 : (1 : ℤ) ≤ (M : ℤ) ^ 2 := by nlinarith
  have ha_t : (a : ℤ) * (m : ℤ) ^ 2 ≤ (a : ℤ) * (M : ℤ) ^ 2 :=
    mul_le_mul_of_nonneg_left hm2_le (Int.natCast_nonneg a)
  have hb_t : (b.natAbs : ℤ) * (m : ℤ) ≤ (b.natAbs : ℤ) * (M : ℤ) ^ 2 :=
    mul_le_mul_of_nonneg_left hm_le_M2 (Int.natCast_nonneg b.natAbs)
  have hc_t : (c_poly.natAbs : ℤ) ≤ (c_poly.natAbs : ℤ) * (M : ℤ) ^ 2 :=
    le_mul_of_one_le_right (Int.natCast_nonneg c_poly.natAbs) h1_le_M2
  have hM2_nn : (0 : ℤ) ≤ (M : ℤ) ^ 2 := sq_nonneg _
  have hcast : ((a + b.natAbs + c_poly.natAbs + 1 : ℕ) : ℤ) =
      (a : ℤ) + (b.natAbs : ℤ) + (c_poly.natAbs : ℤ) + 1 := by push_cast; ring
  rw [hcast]
  linarith [hab, ha_abs, hb_abs, hc_abs, ha_t, hb_t, hc_t, hM2_nn]

open scoped Classical in
theorem poly_shift_five_halves_grh
    (hGRH : ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ), 0 < s.re → s.re < 1 →
      DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2)
    (a : ℕ) (b c_poly : ℤ) (ha : 1 ≤ a) :
    let P : ℕ → ℤ := fun m => (a : ℤ) * (m : ℤ) ^ 2 + b * (m : ℤ) + c_poly
    ∃ C₀ c₁ : ℝ, 0 < C₀ ∧ 0 < c₁ ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      let M : ℕ := ⌊C₀ * (Real.log (N : ℝ)) ^ ((5 : ℝ) / 2)⌋₊
      c₁ * (M : ℝ) ≤
        (((Finset.Icc 1 M).filter (fun m => ∃ p₁ p₂ : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧
          (p₁ : ℤ) + (p₂ : ℤ) + 2 * P m = (N : ℤ))).card : ℝ) := by
  intro P
  obtain ⟨C_asym, hCasym_pos, N₁, hAsym⟩ :=
    poly_shift_asymptotic_grh hGRH a b c_poly ha
      W_narrow SingleNSquareShiftFiveHalvesGrhAux.phi_fn
      W_narrow_contDiff W_narrow_nonneg W_narrow_support
      SingleNSquareShiftFiveHalvesGrhAux.phi_fn_contDiff
      SingleNSquareShiftFiveHalvesGrhAux.phi_fn_nonneg
      SingleNSquareShiftFiveHalvesGrhAux.phi_fn_support
  obtain ⟨K_sieve, hKsieve_pos, X_sieve, hSieve⟩ := Conjectures.Goldbach.CentralSieveUpper
  obtain ⟨C_L2, hCL2_pos, N₂, _, hL2⟩ := poly_sum_singular_sq_le a b c_poly ha
  have hC2_pos : 0 < C2_val := C2_val_pos
  set C₀ : ℝ := max 1 (2 * (160 * C_asym / C2_val) ^ 2 + 1)
  have hC₀_ge1 : 1 ≤ C₀ := le_max_left _ _
  have hC₀_pos : 0 < C₀ := by linarith
  set c₁ : ℝ := (C2_val / (320 * K_sieve)) ^ 2 / C_L2
  have hc₁_pos : 0 < c₁ := by positivity
  obtain ⟨N_ev, hN_ev⟩ := eventually_five_halves_M hC₀_ge1
  let B_P : ℕ := a + b.natAbs + c_poly.natAbs + 1
  refine ⟨C₀, c₁, hC₀_pos, hc₁_pos,
    max N_ev (max N₁ (max N₂ (max (2 * X_sieve) (max 10000 ((40 * B_P) ^ 2))))), ?_⟩
  intro N hN hEven
  have hN_ev' : N_ev ≤ N := le_trans (le_max_left _ _) hN
  have hN₁ : N₁ ≤ N := le_trans (le_max_left _ _) ((le_max_right _ _).trans hN)
  have hN₂ : N₂ ≤ N := le_trans (le_max_left _ _) ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
  have hN_X : 2 * X_sieve ≤ N :=
    le_trans (le_max_left _ _) ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN)))
  have hN10000 : 10000 ≤ N :=
    le_trans (le_max_left _ _) ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN))))
  have hN_BP : (40 * B_P) ^ 2 ≤ N :=
    le_trans (le_max_right _ _) ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN))))
  obtain ⟨hM32, hM_half, hMlo, hM4⟩ := hN_ev N hN_ev'
  set M : ℕ := ⌊C₀ * (Real.log (N : ℝ)) ^ ((5 : ℝ) / 2)⌋₊
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hM2_le_sqrtN : (M : ℝ) ^ 2 ≤ Real.sqrt (N : ℝ) := by
    have h1 : ((M : ℝ) ^ 2) ^ 2 = (M : ℝ) ^ 4 := by ring
    have h2 : Real.sqrt (N : ℝ) ^ 2 = (N : ℝ) := Real.sq_sqrt hNpos.le
    nlinarith [h1, h2, hM4, Real.sqrt_nonneg (N : ℝ)]
  have h10P : ∀ m ∈ Finset.Icc 1 M, 10 * |2 * polyVal a b c_poly m| < (N : ℤ) := by
    intro m hm
    have hBP_sq : 40 * (B_P : ℝ) ≤ Real.sqrt (N : ℝ) := by
      have h1 : (40 * (B_P : ℝ)) ^ 2 ≤ (N : ℝ) := by exact_mod_cast hN_BP
      have h2 := Real.sqrt_le_sqrt h1
      rwa [Real.sqrt_sq (by positivity)] at h2
    have h40 : 40 * (B_P : ℝ) * (M : ℝ) ^ 2 ≤ (N : ℝ) := by
      have hmul := mul_le_mul hBP_sq hM2_le_sqrtN (by positivity) (Real.sqrt_nonneg _)
      rw [Real.mul_self_sqrt hNpos.le] at hmul
      linarith
    have h40z : 40 * (B_P : ℤ) * (M : ℤ) ^ 2 ≤ (N : ℤ) := by exact_mod_cast h40
    have h20 : 10 * |2 * polyVal a b c_poly m| = 20 * |polyVal a b c_poly m| := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 2)]; ring
    have hpm := poly_val_abs_bound_root a b c_poly (by omega : 1 ≤ M) m hm
    have hpos_BM : (0 : ℤ) < (B_P : ℤ) * (M : ℤ) ^ 2 := by
      have : 1 ≤ B_P := by omega
      positivity
    linarith
  let θw : ℕ → ℝ := fun n => if Nat.Prime n then Real.log (n : ℝ) else 0
  let R_W : ℕ → ℝ := fun v => Finset.sum (Finset.range (v + 1)) (fun p =>
    (W_narrow ((p : ℝ) / (N : ℝ)) * θw p) * (W_narrow (((v - p : ℕ) : ℝ) / (N : ℝ)) * θw (v - p)))
  let c_W : ℝ := intervalIntegral (fun u : ℝ => W_narrow u * W_narrow (1 - u)) 0 1 volume
  -- Step 1: Lower bound on ∑ φ(m/M) R_W(v_m) from Part 1 asymptotic
  have hAsym_N := hAsym N M hN₁ hEven hMlo hM4
  dsimp only at hAsym_N
  have hmain_lo : (C2_val / 80) * (N : ℝ) * (M : ℝ) ≤
      c_W * (N : ℝ) * ∑ m ∈ Finset.Icc 1 M,
        SingleNSquareShiftFiveHalvesGrhAux.phi_fn ((m : ℝ) / (M : ℝ)) *
          S_gold_fn (((N : ℤ) - 2 * P m).toNat) := by
    have hsum_sg : (2 * C2_val) * ((M : ℝ) / 16) ≤
        ∑ m ∈ Finset.Icc 1 M, SingleNSquareShiftFiveHalvesGrhAux.phi_fn ((m : ℝ) / (M : ℝ)) *
          S_gold_fn (((N : ℤ) - 2 * P m).toNat) := by
      calc (2 * C2_val) * ((M : ℝ) / 16)
          ≤ (2 * C2_val) * ∑ m ∈ Finset.Icc 1 M, SingleNSquareShiftFiveHalvesGrhAux.phi_fn ((m : ℝ) / (M : ℝ)) :=
            mul_le_mul_of_nonneg_left (phi_fn_sum_ge hM32) (by positivity)
        _ = ∑ m ∈ Finset.Icc 1 M, SingleNSquareShiftFiveHalvesGrhAux.phi_fn ((m : ℝ) / (M : ℝ)) * (2 * C2_val) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ ∑ m ∈ Finset.Icc 1 M, SingleNSquareShiftFiveHalvesGrhAux.phi_fn ((m : ℝ) / (M : ℝ)) *
              S_gold_fn (((N : ℤ) - 2 * P m).toNat) :=
            Finset.sum_le_sum fun m _ =>
              mul_le_mul_of_nonneg_left (S_gold_fn_ge_two_C2 _) (SingleNSquareShiftFiveHalvesGrhAux.phi_fn_nonneg _)
    calc (C2_val / 80) * (N : ℝ) * (M : ℝ)
        = ((1 / 10 : ℝ) * (N : ℝ)) * ((2 * C2_val) * ((M : ℝ) / 16)) := by ring
      _ ≤ (c_W * (N : ℝ)) * ∑ m ∈ Finset.Icc 1 M,
            SingleNSquareShiftFiveHalvesGrhAux.phi_fn ((m : ℝ) / (M : ℝ)) *
              S_gold_fn (((N : ℤ) - 2 * P m).toNat) :=
          mul_le_mul (mul_le_mul_of_nonneg_right W_narrow_cW_ge hNpos.le) hsum_sg (by positivity) (by
            have := W_narrow_cW_ge; positivity)
  have herr_hi : C_asym * (N : ℝ) * (Real.log (N : ℝ)) ^ ((5 : ℝ) / 4) * Real.sqrt (M : ℝ) ≤
      (C2_val / 160) * (N : ℝ) * (M : ℝ) := by
    have hC0_lo : 2 * (160 * C_asym / C2_val) ^ 2 ≤ C₀ := by
      have : 2 * (160 * C_asym / C2_val) ^ 2 + 1 ≤ C₀ := le_max_right _ _
      linarith
    have hlog_sq : ((Real.log (N : ℝ)) ^ ((5 : ℝ) / 4)) ^ 2 = (Real.log (N : ℝ)) ^ ((5 : ℝ) / 2) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hlog_pos.le]; norm_num
    have hratio : (160 * C_asym / C2_val) * (Real.log (N : ℝ)) ^ ((5 : ℝ) / 4) ≤ Real.sqrt (M : ℝ) := by
      have hsq : ((160 * C_asym / C2_val) * (Real.log (N : ℝ)) ^ ((5 : ℝ) / 4)) ^ 2 ≤ (M : ℝ) := by
        rw [mul_pow, hlog_sq]
        have h1 : (160 * C_asym / C2_val) ^ 2 ≤ C₀ / 2 := by linarith
        have h2 : (160 * C_asym / C2_val) ^ 2 * (Real.log (N : ℝ)) ^ ((5 : ℝ) / 2) ≤
            (C₀ / 2) * (Real.log (N : ℝ)) ^ ((5 : ℝ) / 2) :=
          mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hlog_pos.le _)
        have h3 : (C₀ / 2) * (Real.log (N : ℝ)) ^ ((5 : ℝ) / 2) =
            C₀ * (Real.log (N : ℝ)) ^ ((5 : ℝ) / 2) / 2 := by ring
        linarith
      have h := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (by positivity)] at h
    have hmul := mul_le_mul_of_nonneg_right hratio (Real.sqrt_nonneg (M : ℝ))
    rw [Real.mul_self_sqrt hMpos.le] at hmul
    have hmul2 := mul_le_mul_of_nonneg_left hmul (show (0 : ℝ) ≤ (C2_val / 160) * (N : ℝ) by positivity)
    have hlhs : (C2_val / 160) * (N : ℝ) * ((160 * C_asym / C2_val) * (Real.log (N : ℝ)) ^ ((5 : ℝ) / 4) * Real.sqrt (M : ℝ)) =
        C_asym * (N : ℝ) * (Real.log (N : ℝ)) ^ ((5 : ℝ) / 4) * Real.sqrt (M : ℝ) := by
      field_simp [hC2_pos.ne']
    linarith
  have hsum_lo : (C2_val / 160) * (N : ℝ) * (M : ℝ) ≤
      ∑ m ∈ Finset.Icc 1 M, SingleNSquareShiftFiveHalvesGrhAux.phi_fn ((m : ℝ) / (M : ℝ)) *
        R_W (((N : ℤ) - 2 * P m).toNat) := by
    have h1 := (abs_le.mp hAsym_N).1
    change -_ ≤ (∑ m ∈ Finset.Icc 1 M, SingleNSquareShiftFiveHalvesGrhAux.phi_fn ((m : ℝ) / (M : ℝ)) *
        R_W (((N : ℤ) - 2 * P m).toNat)) -
      c_W * (N : ℝ) * (∑ m ∈ Finset.Icc 1 M, SingleNSquareShiftFiveHalvesGrhAux.phi_fn ((m : ℝ) / (M : ℝ)) *
        S_gold_fn (((N : ℤ) - 2 * P m).toNat)) at h1
    linarith
  -- Step 2: Restrict sum to good m and bound R_W by CentralSieveUpper
  let good : Finset ℕ := (Finset.Icc 1 M).filter (fun m =>
    ∃ p₁ p₂ : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ (p₁ : ℤ) + (p₂ : ℤ) + 2 * P m = (N : ℤ))
  have hsum_good : ∑ m ∈ Finset.Icc 1 M, SingleNSquareShiftFiveHalvesGrhAux.phi_fn ((m : ℝ) / (M : ℝ)) *
        R_W (((N : ℤ) - 2 * P m).toNat) ≤
      ∑ m ∈ good, (2 * K_sieve * (N : ℝ)) * CentralSelberg.singular (((N : ℤ) - 2 * P m).toNat) := by
    have hzero_bad : ∀ m ∈ Finset.Icc 1 M, m ∉ good →
        SingleNSquareShiftFiveHalvesGrhAux.phi_fn ((m : ℝ) / (M : ℝ)) * R_W (((N : ℤ) - 2 * P m).toNat) = 0 := by
      intro m hm hnot
      have h10b := h10P m hm
      have h1 : 2 * P m ≤ |2 * P m| := le_abs_self _
      set v : ℕ := ((N : ℤ) - 2 * P m).toNat
      have hv_z : (v : ℤ) = (N : ℤ) - 2 * P m := Int.toNat_of_nonneg (by dsimp only [P, polyVal] at h10b h1 ⊢; omega)
      have hRW0 : R_W v = 0 := by
        refine Finset.sum_eq_zero fun p hp => ?_
        have hpv : p ≤ v := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
        by_cases hp1 : p.Prime
        · by_cases hp2 : (v - p).Prime
          · exfalso; apply hnot
            refine Finset.mem_filter.mpr ⟨hm, p, v - p, hp1, hp2, ?_⟩
            have hadd : (p : ℤ) + ((v - p : ℕ) : ℤ) = (v : ℤ) := by exact_mod_cast Nat.add_sub_of_le hpv
            omega
          · simp [θw, hp2]
        · simp [θw, hp1]
      rw [hRW0, mul_zero]
    rw [← Finset.sum_subset (Finset.filter_subset _ _) hzero_bad]
    refine Finset.sum_le_sum fun m hm => ?_
    have hm_Icc : m ∈ Finset.Icc 1 M := (Finset.mem_filter.mp hm).1
    have h10b : 10 * |2 * P m| < (N : ℤ) := h10P m hm_Icc
    have h1 : 2 * P m ≤ |2 * P m| := le_abs_self _
    have h2 : -(2 * P m) ≤ |2 * P m| := neg_le_abs _
    set v : ℕ := ((N : ℤ) - 2 * P m).toNat
    have hv_z : (v : ℤ) = (N : ℤ) - 2 * P m := Int.toNat_of_nonneg (by omega)
    have hv_lo : 9 * N < 10 * v := by omega
    have hv_hi : 10 * v < 11 * N := by omega
    have hv_X : X_sieve ≤ v := by omega
    have hv_even : Even v := by
      obtain ⟨K, hK⟩ := hEven
      have hN2K : (N : ℤ) = 2 * (K : ℤ) := by omega
      have hK_nn : 0 ≤ (K : ℤ) - P m := by omega
      refine ⟨((K : ℤ) - P m).toNat, ?_⟩
      have hu_z : (((K : ℤ) - P m).toNat : ℤ) = (K : ℤ) - P m := Int.toNat_of_nonneg hK_nn
      omega
    have hv_le2N : (v : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : v ≤ 2 * N)
    have hθ_nn : ∀ n : ℕ, 0 ≤ θw n := fun n => by
      dsimp only [θw]
      split_ifs with hp
      · exact Real.log_nonneg (by exact_mod_cast hp.one_le)
      · exact le_rfl
    have hRW_nn : 0 ≤ R_W v := Finset.sum_nonneg fun p _ =>
      mul_nonneg (mul_nonneg (W_narrow_nonneg _) (hθ_nn p)) (mul_nonneg (W_narrow_nonneg _) (hθ_nn (v - p)))
    have hRW_le_C := R_W_narrow_le_central (by omega : 10 ≤ N) hv_lo hv_hi
    have hC_le := hSieve v hv_X hv_even
    have hsing_nn : 0 ≤ CentralSelberg.singular v := le_trans (by norm_num) (CentralSelberg.singular_one_le v)
    calc SingleNSquareShiftFiveHalvesGrhAux.phi_fn ((m : ℝ) / (M : ℝ)) * R_W v
        ≤ 1 * R_W v := mul_le_mul_of_nonneg_right (SingleNSquareShiftFiveHalvesGrhAux.phi_fn_le_one _) hRW_nn
      _ = R_W v := one_mul _
      _ ≤ ∑ p ∈ (Finset.range (v + 1)).filter (fun p => v ≤ 3 * p ∧ 3 * p ≤ 2 * v), θw p * θw (v - p) := hRW_le_C
      _ ≤ K_sieve * (v : ℝ) * CentralSelberg.singular v := hC_le
      _ ≤ K_sieve * (2 * (N : ℝ)) * CentralSelberg.singular v :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv_le2N hKsieve_pos.le) hsing_nn
      _ = (2 * K_sieve * (N : ℝ)) * CentralSelberg.singular v := by ring
  -- Step 3: Cauchy-Schwarz + L2 bound on singular series
  have hS2 : ∑ m ∈ good, (CentralSelberg.singular (((N : ℤ) - 2 * P m).toNat)) ^ 2 ≤ C_L2 * (M : ℝ) := by
    calc ∑ m ∈ good, (CentralSelberg.singular (((N : ℤ) - 2 * P m).toNat)) ^ 2
        ≤ ∑ m ∈ Finset.Icc 1 M, (CentralSelberg.singular (((N : ℤ) - 2 * P m).toNat)) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
      _ ≤ C_L2 * (M : ℝ) := hL2 N M hN₂ hEven hMlo hM4
  have hCS_raw := Finset.sum_mul_sq_le_sq_mul_sq good
    (fun _ => (1 : ℝ)) (fun m => CentralSelberg.singular (((N : ℤ) - 2 * P m).toNat))
  have hCS : (∑ m ∈ good, CentralSelberg.singular (((N : ℤ) - 2 * P m).toNat)) ^ 2 ≤
      (good.card : ℝ) * (C_L2 * (M : ℝ)) := by
    have h1 : (∑ m ∈ good, (1 : ℝ) * CentralSelberg.singular (((N : ℤ) - 2 * P m).toNat)) =
        ∑ m ∈ good, CentralSelberg.singular (((N : ℤ) - 2 * P m).toNat) := by simp
    have h2 : ∑ _m ∈ good, (1 : ℝ) ^ 2 = (good.card : ℝ) := by simp
    rw [h1, h2] at hCS_raw
    exact hCS_raw.trans (mul_le_mul_of_nonneg_left hS2 (Nat.cast_nonneg _))
  have hsum_comb : (C2_val / 160) * (N : ℝ) * (M : ℝ) ≤
      (2 * K_sieve * (N : ℝ)) * ∑ m ∈ good, CentralSelberg.singular (((N : ℤ) - 2 * P m).toNat) := by
    rw [Finset.mul_sum]; exact hsum_lo.trans hsum_good
  have hsum_div : (C2_val / (320 * K_sieve)) * (M : ℝ) ≤
      ∑ m ∈ good, CentralSelberg.singular (((N : ℤ) - 2 * P m).toNat) := by
    have hpos2K : 0 < 2 * K_sieve * (N : ℝ) := by positivity
    have heq : (C2_val / 160) * (N : ℝ) * (M : ℝ) =
        (2 * K_sieve * (N : ℝ)) * ((C2_val / (320 * K_sieve)) * (M : ℝ)) := by
      field_simp [hKsieve_pos.ne', hNpos.ne']; ring
    rw [heq] at hsum_comb
    exact le_of_mul_le_mul_left hsum_comb hpos2K
  have hsq := pow_le_pow_left₀ (by positivity) hsum_div 2
  have hsq2 : ((C2_val / (320 * K_sieve)) ^ 2 * (M : ℝ)) * (M : ℝ) ≤ ((good.card : ℝ) * C_L2) * (M : ℝ) := by
    have h1 : ((C2_val / (320 * K_sieve)) * (M : ℝ)) ^ 2 = ((C2_val / (320 * K_sieve)) ^ 2 * (M : ℝ)) * (M : ℝ) := by ring
    have h2 : (good.card : ℝ) * (C_L2 * (M : ℝ)) = ((good.card : ℝ) * C_L2) * (M : ℝ) := by ring
    linarith [hsq.trans hCS]
  have hcancel : (C2_val / (320 * K_sieve)) ^ 2 * (M : ℝ) ≤ (good.card : ℝ) * C_L2 :=
    le_of_mul_le_mul_right hsq2 hMpos
  dsimp only [c₁]
  have hdiv := (div_le_iff₀ hCL2_pos).mpr hcancel
  have heq : (C2_val / (320 * K_sieve)) ^ 2 * (M : ℝ) / C_L2 =
      (C2_val / (320 * K_sieve)) ^ 2 / C_L2 * (M : ℝ) := by ring
  linarith

end

end Conjectures.Goldbach.SingleNQuadraticPolyShiftGrhAux

theorem Conjectures.Goldbach.SingleNQuadraticPolyShiftGrh : (by
  classical
  exact (∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ), 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) → ∀ (a : ℕ) (b c : ℤ), 1 ≤ a → let P : ℕ → ℤ := fun m => (a : ℤ) * (m : ℤ) ^ 2 + b * (m : ℤ) + c; (∀ W φ : ℝ → ℝ, (∀ j : ℕ, ContDiff ℝ j W) → (∀ x : ℝ, 0 ≤ W x) → Function.support W ⊆ Set.Icc (1 / 5 : ℝ) (4 / 5) → (∀ j : ℕ, ContDiff ℝ j φ) → (∀ x : ℝ, 0 ≤ φ x) → Function.support φ ⊆ Set.Icc (1 / 2 : ℝ) 1 → ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N M : ℕ, N₀ ≤ N → Even N → (Real.log (N : ℝ)) ^ 2 ≤ (M : ℝ) → (M : ℝ) ^ 4 ≤ (N : ℝ) → let θw : ℕ → ℝ := fun n => if Nat.Prime n then Real.log (n : ℝ) else 0; let R_W : ℕ → ℝ := fun v => Finset.sum (Finset.range (v + 1)) (fun p => (W ((p : ℝ) / (N : ℝ)) * θw p) * (W (((v - p : ℕ) : ℝ) / (N : ℝ)) * θw (v - p))); let c_W : ℝ := intervalIntegral (fun u : ℝ => W u * W (1 - u)) 0 1 MeasureTheory.volume; let C₂ : ℝ := tprod (fun p : ℕ => if Nat.Prime p ∧ 2 < p then (1 - 1 / ((p : ℝ) - 1) ^ 2) else 1); let S_gold : ℕ → ℝ := fun v => 2 * C₂ * Finset.prod (v.primeFactors.filter (fun p => 2 < p)) (fun p => ((p : ℝ) - 1) / ((p : ℝ) - 2)); |Finset.sum (Finset.Icc 1 M) (fun m => φ ((m : ℝ) / (M : ℝ)) * R_W (((N : ℤ) - 2 * P m).toNat)) - c_W * (N : ℝ) * Finset.sum (Finset.Icc 1 M) (fun m => φ ((m : ℝ) / (M : ℝ)) * S_gold (((N : ℤ) - 2 * P m).toNat))| ≤ C * (N : ℝ) * (Real.log (N : ℝ)) ^ ((5 : ℝ) / 4) * Real.sqrt (M : ℝ)) ∧ (∃ C₀ c₁ : ℝ, 0 < C₀ ∧ 0 < c₁ ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N → let M : ℕ := ⌊C₀ * (Real.log (N : ℝ)) ^ ((5 : ℝ) / 2)⌋₊; c₁ * (M : ℝ) ≤ (((Finset.Icc 1 M).filter (fun m => ∃ p₁ p₂ : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ (p₁ : ℤ) + (p₂ : ℤ) + 2 * P m = (N : ℤ))).card : ℝ))) := by
  intro hGRH a b c ha
  exact ⟨Conjectures.Goldbach.SingleNQuadraticPolyShiftGrh.CircleMethod.poly_shift_asymptotic_grh hGRH a b c ha,
    Conjectures.Goldbach.SingleNQuadraticPolyShiftGrhAux.poly_shift_five_halves_grh hGRH a b c ha⟩
