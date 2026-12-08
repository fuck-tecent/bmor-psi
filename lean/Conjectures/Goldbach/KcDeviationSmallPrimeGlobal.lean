import Mathlib
import Conjectures.Goldbach.KcDeviationSmallPrimeExistence

namespace KcSpg

open Real Finset Filter Topology
open scoped BigOperators Classical

private lemma kw_nonneg (m : ℕ) : 0 ≤ KcSpe.kw m := by
  unfold KcSpe.kw
  split_ifs
  · exact Real.log_natCast_nonneg m
  · exact le_rfl

private lemma kRm_mono {H1 H2 : ℕ} (hH : H1 ≤ H2) (n : ℕ) :
    KcSpe.kRm H1 n ≤ KcSpe.kRm H2 n := by
  unfold KcSpe.kRm
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hH)
    fun t _ _ => mul_nonneg (kw_nonneg t) (kw_nonneg (n - t))

private lemma kRp_mono {H1 H2 : ℕ} (hH : H1 ≤ H2) (n : ℕ) :
    KcSpe.kRp H1 n ≤ KcSpe.kRp H2 n := by
  unfold KcSpe.kRp
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hH)
    fun t _ _ => mul_nonneg (kw_nonneg t) (kw_nonneg (n + t))

private lemma kP_mono {H1 H2 : ℕ} (hH : H1 ≤ H2) : KcSpe.kP H1 ≤ KcSpe.kP H2 := by
  unfold KcSpe.kP
  exact Nat.pow_le_pow_left (Nat.log_mono_right (by omega)) 20

private lemma kz_mono {P1 P2 : ℕ} (hP : P1 ≤ P2) : KcSpe.kz P1 ≤ KcSpe.kz P2 := by
  unfold KcSpe.kz
  exact Nat.log_mono_right hP

private lemma exists_grid_bracket (f : ℕ → ℕ) (K x : ℕ) (hK : 1 ≤ K)
    (hmono : ∀ j, j < K → f j ≤ f (j + 1)) (hlo : f 0 ≤ x) (hhi : x ≤ f K) :
    ∃ j < K, f j ≤ x ∧ x ≤ f (j + 1) := by
  induction K with
  | zero => omega
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0
      exact ⟨0, Nat.zero_lt_one, hlo, hhi⟩
    · by_cases hle : x ≤ f m
      · obtain ⟨j, hj, h1, h2⟩ := ih (by omega) (fun j hj => hmono j (by omega)) hle
        exact ⟨j, by omega, h1, h2⟩
      · exact ⟨m, Nat.lt_succ_self m, by omega, hhi⟩

private lemma grid_step_le (Hlo D K j : ℕ) (hK : 0 < K) :
    (Hlo + (j + 1) * D / K) - (Hlo + j * D / K) ≤ D / K + 1 := by
  have h1 : (j + 1) * D = j * D + D := by ring
  rw [h1]
  have hdiv : (j * D + D) / K ≤ j * D / K + D / K + 1 := by
    have ha := Nat.div_add_mod (j * D) K
    have hb := Nat.div_add_mod D K
    have hma := Nat.mod_lt (j * D) hK
    have hmb := Nat.mod_lt D hK
    have hlt : j * D + D < K * (j * D / K + D / K + 2) := by nlinarith
    have hle : (j * D + D) / K < j * D / K + D / K + 2 :=
      (Nat.div_lt_iff_lt_mul hK).mpr (by linarith)
    omega
  rw [Nat.add_sub_add_left]
  exact Nat.sub_le_iff_le_add.mpr (by linarith only [hdiv])

private lemma singular_close_two_sided (n P z : ℕ) (ϑ : ℝ)
    (hn : 0 < n) (he : Even n) (hz : 3 ≤ z) (hzP : 4 ^ z ≤ P)
    (hϑ0 : 0 < ϑ) (hϑ1 : ϑ ≤ 1) (hzϑ : 32 / ϑ ≤ (z : ℝ))
    (hD : ∏ p ∈ GoldbachDensity.primesThrough P, (1 + |GoldbachDensity.localTerm n p|) -
        ∏ p ∈ GoldbachDensity.primesThrough z, (1 + |GoldbachDensity.localTerm n p|) ≤ ϑ / 16)
    (hf : ∑ p ∈ (n.primeFactors.filter (fun p => 2 < p)).filter (fun p => z < p),
        1 / ((p : ℝ) - 2) ≤ ϑ / 32) :
    |GoldbachDensity.truncatedSingular n P - KcSq.kS n| ≤ (ϑ / 4) * KcSq.kS n := by
  have hz4 : z ≤ P := le_trans (Nat.lt_pow_self (by norm_num)).le hzP
  have hclose := KcSpe.singular_trunc_close n P z (le_trans (primorial_le_four_pow z) hzP) hz4
  have hE := KcSq.finite_singular_identity n z hn he (by omega)
  set E := ∏ p ∈ GoldbachDensity.primesThrough z, (1 + GoldbachDensity.localTerm n p) with hEdef
  set F := n.primeFactors.filter (fun p => 2 < p) with hF
  have hF2 : ∀ p ∈ F, 2 < p := fun p hp => (Finset.mem_filter.mp hp).2
  set A := ∏ p ∈ F.filter (fun p => p ≤ z), ((p : ℝ) - 1) / ((p : ℝ) - 2) with hA
  set B := ∏ p ∈ F.filter (fun p => z < p), ((p : ℝ) - 1) / ((p : ℝ) - 2) with hBdef
  have hA1 : 1 ≤ A := KcSpe.singular_ratio_ge_one _ (fun p hp => hF2 p (Finset.mem_filter.mp hp).1)
  have hB1 : 1 ≤ B := KcSpe.singular_ratio_ge_one _ (fun p hp => hF2 p (Finset.mem_filter.mp hp).1)
  have hS : KcSq.kS n = 2 * KcSq.kC2 * (B * A) := by
    unfold KcSq.kS
    rw [← Finset.prod_filter_mul_prod_filter_not F (fun p => z < p)]
    have hc : F.filter (fun p => ¬ z < p) = F.filter (fun p => p ≤ z) :=
      Finset.filter_congr (fun p _ => not_lt)
    rw [hc]
  have hCP_le : KcSq.kC2 ≤ KcSq.kC2P z := KcSq.kC2_le_kC2P z
  have hCP_mul : KcSq.kC2P z * (1 - 2 / (z : ℝ)) ≤ KcSq.kC2 := KcSq.kC2P_mul_le_kC2 z (by omega)
  have hCP0 : 0 < KcSq.kC2P z := KcSq.kC2P_pos z
  have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (show 0 < z by omega)
  have h2z_le : 2 / (z : ℝ) ≤ ϑ / 16 := by
    rw [div_le_iff₀ hz_pos]
    have h1 : 32 ≤ (z : ℝ) * ϑ := (div_le_iff₀ hϑ0).mp hzϑ
    linarith only [h1]
  have hC2P_ub : KcSq.kC2P z ≤ (1 + ϑ / 8) * KcSq.kC2 := by
    have hfac : (1 : ℝ) ≤ (1 + ϑ / 8) * (1 - 2 / (z : ℝ)) := by nlinarith only [hϑ0, hϑ1, h2z_le]
    have h1 : KcSq.kC2P z * (1 - 2 / (z : ℝ)) ≤ KcSq.kC2 := hCP_mul
    have h2 : (1 + ϑ / 8) * (KcSq.kC2P z * (1 - 2 / (z : ℝ))) ≤ (1 + ϑ / 8) * KcSq.kC2 :=
      mul_le_mul_of_nonneg_left h1 (by linarith only [hϑ0])
    have h3 : KcSq.kC2P z ≤ (1 + ϑ / 8) * (KcSq.kC2P z * (1 - 2 / (z : ℝ))) := by
      have : (1 + ϑ / 8) * (KcSq.kC2P z * (1 - 2 / (z : ℝ))) =
          KcSq.kC2P z * ((1 + ϑ / 8) * (1 - 2 / (z : ℝ))) := by ring
      rw [this]
      exact le_mul_of_one_le_right hCP0.le hfac
    linarith only [h2, h3]
  have hB_le : B ≤ 1 + ϑ / 16 := by
    have hBexp : B ≤ Real.exp (∑ p ∈ F.filter (fun p => z < p), 1 / ((p : ℝ) - 2)) :=
      KcSpe.singular_ratio_le_exp _ (fun p hp => hF2 p (Finset.mem_filter.mp hp).1)
    have hexp_le : Real.exp (∑ p ∈ F.filter (fun p => z < p), 1 / ((p : ℝ) - 2)) ≤ Real.exp (ϑ / 32) :=
      Real.exp_le_exp.mpr hf
    have hexp_lin : Real.exp (ϑ / 32) ≤ 1 + ϑ / 16 := by
      have hsub : 1 - ϑ / 32 ≤ Real.exp (-(ϑ / 32)) := by
        linarith only [Real.add_one_le_exp (-(ϑ / 32))]
      have hmul : Real.exp (ϑ / 32) * Real.exp (-(ϑ / 32)) = 1 := by
        rw [← Real.exp_add]; simp
      have hpos : 0 < Real.exp (ϑ / 32) := Real.exp_pos _
      have h1 : Real.exp (ϑ / 32) * (1 - ϑ / 32) ≤ 1 := by
        nlinarith only [hsub, hmul, hpos]
      nlinarith only [h1, hϑ0, hϑ1, hpos]
    exact hBexp.trans (hexp_le.trans hexp_lin)
  have h2C2_pos : 0 < 2 * KcSq.kC2 := by
    have := KcSpe.singular_two_kC2; linarith only [this]
  have hS_ge1 : 1 ≤ KcSq.kS n := KcSpe.kS_ge_one n
  have hE_ub : E ≤ (1 + ϑ / 8) * KcSq.kS n := by
    rw [hE, hS]
    have h1 : 2 * KcSq.kC2P z * A ≤ 2 * ((1 + ϑ / 8) * KcSq.kC2) * A := by
      nlinarith only [hC2P_ub, hA1]
    have h2 : 2 * ((1 + ϑ / 8) * KcSq.kC2) * A ≤ (1 + ϑ / 8) * (2 * KcSq.kC2 * (B * A)) := by
      have hA_nn : 0 ≤ A := by linarith only [hA1]
      have hB_nn : (1 : ℝ) ≤ B := hB1
      have : (1 + ϑ / 8) * (2 * KcSq.kC2 * (B * A)) - 2 * ((1 + ϑ / 8) * KcSq.kC2) * A =
          (1 + ϑ / 8) * (2 * KcSq.kC2) * A * (B - 1) := by ring
      have hprod : 0 ≤ (1 + ϑ / 8) * (2 * KcSq.kC2) * A * (B - 1) := by
        have : 0 ≤ B - 1 := by linarith only [hB_nn]
        have : 0 ≤ 1 + ϑ / 8 := by linarith only [hϑ0]
        positivity
      linarith only [this, hprod]
    linarith only [h1, h2]
  have hE_lb : (1 - ϑ / 16) * KcSq.kS n ≤ E := by
    rw [hE, hS]
    have h1 : 2 * KcSq.kC2 * A ≤ 2 * KcSq.kC2P z * A := by nlinarith only [hCP_le, hA1]
    have h2 : (1 - ϑ / 16) * B ≤ 1 := by nlinarith only [hB_le, hϑ0, hϑ1]
    have h3 : (1 - ϑ / 16) * (2 * KcSq.kC2 * (B * A)) ≤ 2 * KcSq.kC2 * A := by
      have : 2 * KcSq.kC2 * A - (1 - ϑ / 16) * (2 * KcSq.kC2 * (B * A)) =
          (2 * KcSq.kC2) * A * (1 - (1 - ϑ / 16) * B) := by ring
      have hprod : 0 ≤ (2 * KcSq.kC2) * A * (1 - (1 - ϑ / 16) * B) := by
        have : 0 ≤ 1 - (1 - ϑ / 16) * B := by linarith only [h2]
        have : 0 ≤ A := by linarith only [hA1]
        positivity
      linarith only [this, hprod]
    linarith only [h1, h3]
  have htr_close : |GoldbachDensity.truncatedSingular n P - E| ≤ ϑ / 16 := hclose.trans hD
  have htr_ab := abs_le.mp htr_close
  have hϑS : ϑ / 16 ≤ (ϑ / 16) * KcSq.kS n := by nlinarith only [hϑ0, hS_ge1]
  have hϑS_nn : 0 ≤ ϑ * KcSq.kS n := mul_nonneg hϑ0.le (by linarith only [hS_ge1])
  rw [abs_le]
  constructor
  · linarith only [htr_ab.1, hE_lb, hϑS, hϑS_nn]
  · linarith only [htr_ab.2, hE_ub, hϑS, hϑS_nn]

private lemma variance_band (θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ Cv : ℝ, 0 < Cv ∧ ∃ N0 : ℝ, 16 ≤ N0 ∧ ∀ N : ℝ, N0 ≤ N →
      ∀ H : ℕ, KcSpe.kH θ N ≤ H → H ≤ Nat.ceil ((2 * N) ^ θ) →
        1 ≤ KcSpe.kP H ∧ 2 ≤ H ∧ 10 * H ≤ Nat.floor N ∧ 3 ≤ KcSpe.kz (KcSpe.kP H) ∧
        Real.log (Real.log N) ≤ (KcSpe.kz (KcSpe.kP H) : ℝ) ∧
        Real.log (Real.log N) ≤ Real.log (KcSpe.kX N : ℝ) ∧
        (∫ α in (0 : ℝ)..1, ‖KcSpe.kA H α‖ ^ 2 *
            ‖KcSpe.kY (KcSpe.kX N) α - KcSpe.kYr (KcSpe.kP H) (KcSpe.kX N) α‖ ^ 2) ≤
          Cv * (KcSpe.kX N : ℝ) * (H : ℝ) ^ 2 / Real.log (KcSpe.kX N : ℝ) := by
  obtain ⟨H0, hH0⟩ := KcSpe.minor_pointwise
  obtain ⟨C1, _, hC1⟩ := KcSpe.kYr_minor
  obtain ⟨C2, _, hC2⟩ := KcSpe.kYr_major
  obtain ⟨C3, hC3, X0, hX0⟩ := KcSpe.major_arc
  let K : ℝ := (H0 : ℝ) + (X0 : ℝ) + 1000
  have hKpos : 0 < K := by dsimp [K]; positivity
  obtain ⟨Np, hNp⟩ := KcSpe.params θ hθ0 hθ1 K hKpos
  have hev_hi : ∀ᶠ N : ℝ in atTop,
      (Nat.ceil ((2 * N) ^ θ) : ℝ) ≤ (KcSpe.kH θ (4 * N) : ℝ) ∧
      (KcSpe.kH θ (4 * N) : ℝ) ≤ 8 * (KcSpe.kH θ N : ℝ) ∧
      (KcSpe.kX (4 * N) : ℝ) ≤ 5 * (KcSpe.kX N : ℝ) ∧
      (Nat.floor (4 * N) : ℝ) ≤ 5 * (Nat.floor N : ℝ) := by
    have h42 : (0 : ℝ) < (4 : ℝ) ^ θ - (2 : ℝ) ^ θ := by
      have : (2 : ℝ) ^ θ < (4 : ℝ) ^ θ := Real.rpow_lt_rpow (by norm_num) (by norm_num) hθ0
      linarith only [this]
    filter_upwards [Filter.eventually_ge_atTop (16 : ℝ),
      (tendsto_rpow_atTop hθ0).eventually_ge_atTop (4 / ((4 : ℝ) ^ θ - (2 : ℝ) ^ θ) + 4)] with N hN16 hNth
    have hNpos : 0 < N := by linarith only [hN16]
    have h4pow : (4 * N) ^ θ = (4 : ℝ) ^ θ * N ^ θ := Real.mul_rpow (by norm_num) hNpos.le
    have h2pow : (2 * N) ^ θ = (2 : ℝ) ^ θ * N ^ θ := Real.mul_rpow (by norm_num) hNpos.le
    have hdiff : 4 ≤ ((4 : ℝ) ^ θ - (2 : ℝ) ^ θ) * N ^ θ := by
      have h1 : 4 / ((4 : ℝ) ^ θ - (2 : ℝ) ^ θ) ≤ N ^ θ := by linarith only [hNth]
      rw [mul_comm]; exact (div_le_iff₀ h42).mp h1
    have hceil_lt : (Nat.ceil ((2 * N) ^ θ) : ℝ) < (2 * N) ^ θ + 1 :=
      Nat.ceil_lt_add_one (Real.rpow_nonneg (by positivity) _)
    have hfl_gt : (4 * N) ^ θ - 1 < (KcSpe.kH θ (4 * N) : ℝ) :=
      Nat.sub_one_lt_floor ((4 * N) ^ θ)
    have hfl_le : (KcSpe.kH θ (4 * N) : ℝ) ≤ (4 * N) ^ θ :=
      Nat.floor_le (Real.rpow_nonneg (by positivity) _)
    have hlo_gt : N ^ θ - 1 < (KcSpe.kH θ N : ℝ) := Nat.sub_one_lt_floor (N ^ θ)
    have hNth_ge4 : 4 ≤ N ^ θ := by
      have : 0 ≤ 4 / ((4 : ℝ) ^ θ - (2 : ℝ) ^ θ) := by positivity
      linarith only [hNth, this]
    have h4le4 : (4 : ℝ) ^ θ ≤ 4 := by
      have : (4 : ℝ) ^ θ ≤ (4 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hθ1.le
      simpa using this
    have hX4 : (KcSpe.kX (4 * N) : ℝ) = 4 * (Nat.floor (4 * N) : ℝ) := by simp [KcSpe.kX]
    have hXN : (KcSpe.kX N : ℝ) = 4 * (Nat.floor N : ℝ) := by simp [KcSpe.kX]
    have hflN_gt : N - 1 < (Nat.floor N : ℝ) := Nat.sub_one_lt_floor N
    have hfl4N_le : (Nat.floor (4 * N) : ℝ) ≤ 4 * N := Nat.floor_le (by positivity)
    refine ⟨?_, ?_, ?_, ?_⟩
    · have : (2 * N) ^ θ + 2 ≤ (4 * N) ^ θ := by rw [h4pow, h2pow]; linarith only [hdiff]
      linarith only [hceil_lt, hfl_gt, this]
    · have : (4 * N) ^ θ ≤ 4 * N ^ θ := by rw [h4pow]; nlinarith only [h4le4, hNth_ge4]
      linarith only [hfl_le, hlo_gt, hNth_ge4, this]
    · rw [hX4, hXN]; linarith only [hfl4N_le, hflN_gt, hN16]
    · linarith only [hfl4N_le, hflN_gt, hN16]
  obtain ⟨N1, hN1⟩ := eventually_atTop.mp hev_hi
  have hg : 0 < Real.log 4 := Real.log_pos (by norm_num)
  let Cv : ℝ := 2 * Real.log 4 + 2 * C1 ^ 2 * Real.log 4 + 4 * Real.log 4 ^ 2 * C3 +
    8 * Real.log 4 ^ 2 * C2 ^ 2
  refine ⟨Cv, by dsimp [Cv]; positivity, max (max Np N1) 16, le_max_right _ _, ?_⟩
  intro N hN H hH_lo hH_hi
  have hNpN : Np ≤ N := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hN)
  have hNp4N : Np ≤ 4 * N := by
    have : 16 ≤ N := le_trans (le_max_right _ _) hN
    linarith only [hNpN, this]
  have hN1N : N1 ≤ N := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hN)
  have hN16 : 16 ≤ N := le_trans (le_max_right _ _) hN
  obtain ⟨pa1, _, _, pd1, _, _, _, ph1, pi1, pj1⟩ := hNp N hNpN
  obtain ⟨_, pb4, _, _, pe4, pf4, pg4, _, _, _⟩ := hNp (4 * N) hNp4N
  obtain ⟨hceil_le, hhi_le_8lo, hX4_le, hfl4_le⟩ := hN1 N hN1N
  have hH_le_H4 : H ≤ KcSpe.kH θ (4 * N) := by
    have : (H : ℝ) ≤ (KcSpe.kH θ (4 * N) : ℝ) :=
      le_trans (by exact_mod_cast hH_hi) hceil_le
    exact_mod_cast this
  have hHlo_le_H : (KcSpe.kH θ N : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH_lo
  have hH_le_H4R : (H : ℝ) ≤ (KcSpe.kH θ (4 * N) : ℝ) := by exact_mod_cast hH_le_H4
  have hP_lo_le : (KcSpe.kP (KcSpe.kH θ N) : ℝ) ≤ (KcSpe.kP H : ℝ) := by
    exact_mod_cast kP_mono hH_lo
  have hP_le_hi : (KcSpe.kP H : ℝ) ≤ (KcSpe.kP (KcSpe.kH θ (4 * N)) : ℝ) := by
    exact_mod_cast kP_mono hH_le_H4
  have hK1000 : 1000 ≤ K := by
    dsimp [K]; have := Nat.cast_nonneg (α := ℝ) H0; have := Nat.cast_nonneg (α := ℝ) X0; linarith
  have hKH0 : (H0 : ℝ) ≤ K := by
    dsimp [K]; have := Nat.cast_nonneg (α := ℝ) X0; linarith
  have hKX0 : (X0 : ℝ) ≤ K := by
    dsimp [K]; have := Nat.cast_nonneg (α := ℝ) H0; linarith
  have hH_ge_K : K ≤ (H : ℝ) := le_trans pa1 hHlo_le_H
  have hH2 : 2 ≤ H := by
    have : (2 : ℝ) ≤ (H : ℝ) := by linarith only [hH_ge_K, hK1000]
    exact_mod_cast this
  have hH1 : 1 ≤ H := by omega
  have hHH0 : H0 ≤ H := by
    have : (H0 : ℝ) ≤ (H : ℝ) := le_trans hKH0 hH_ge_K
    exact_mod_cast this
  have hHpos : (0 : ℝ) < (H : ℝ) := by linarith only [hH_ge_K, hK1000]
  have hP1 : 1 ≤ KcSpe.kP H := by
    unfold KcSpe.kP
    exact Nat.one_le_pow _ _ (Nat.log_pos (by norm_num) (by omega))
  have hP1r : (1 : ℝ) ≤ (KcSpe.kP H : ℝ) := by exact_mod_cast hP1
  have h10H_fl : 10 * (H : ℝ) ≤ (Nat.floor N : ℝ) := by
    have h1 : 1000 * (KcSpe.kH θ (4 * N) : ℝ) ≤ (Nat.floor (4 * N) : ℝ) := by
      nlinarith only [pg4, hK1000, hHpos, hH_le_H4R]
    linarith only [h1, hfl4_le, hH_le_H4R]
  have h10Hn : 10 * H ≤ Nat.floor N := by exact_mod_cast h10H_fl
  have hz3 : 3 ≤ KcSpe.kz (KcSpe.kP H) := by
    have h1 : (KcSpe.kz (KcSpe.kP (KcSpe.kH θ N)) : ℝ) ≤ (KcSpe.kz (KcSpe.kP H) : ℝ) := by
      exact_mod_cast kz_mono (kP_mono hH_lo)
    have : (3 : ℝ) ≤ (KcSpe.kz (KcSpe.kP H) : ℝ) := by linarith only [ph1, hK1000, h1]
    exact_mod_cast this
  have hz_ll : Real.log (Real.log N) ≤ (KcSpe.kz (KcSpe.kP H) : ℝ) := by
    have h1 : (KcSpe.kz (KcSpe.kP (KcSpe.kH θ N)) : ℝ) ≤ (KcSpe.kz (KcSpe.kP H) : ℝ) := by
      exact_mod_cast kz_mono (kP_mono hH_lo)
    linarith only [pi1, h1]
  have hXN_eq : (KcSpe.kX N : ℝ) = 4 * (Nat.floor N : ℝ) := by simp [KcSpe.kX]
  have hflN_ge16 : (16 : ℝ) ≤ (Nat.floor N : ℝ) := by
    have : 16 ≤ Nat.floor N := Nat.le_floor hN16
    exact_mod_cast this
  have hXpos : (0 : ℝ) < (KcSpe.kX N : ℝ) := by rw [hXN_eq]; linarith only [hflN_ge16]
  have hX1 : 1 ≤ KcSpe.kX N := by
    have : (1 : ℝ) ≤ (KcSpe.kX N : ℝ) := by rw [hXN_eq]; linarith only [hflN_ge16]
    exact_mod_cast this
  have hHX : (H : ℝ) ≤ (KcSpe.kX N : ℝ) := by rw [hXN_eq]; linarith only [h10H_fl, hHpos]
  have hXX0 : X0 ≤ KcSpe.kX N := by
    have h1 : (X0 : ℝ) ≤ (H : ℝ) := le_trans hKX0 hH_ge_K
    have : (X0 : ℝ) ≤ (KcSpe.kX N : ℝ) := le_trans h1 hHX
    exact_mod_cast this
  have hXN_le_X4 : (KcSpe.kX N : ℝ) ≤ (KcSpe.kX (4 * N) : ℝ) := by
    have hfl : Nat.floor N ≤ Nat.floor (4 * N) := Nat.floor_mono (by linarith only [hN16])
    have : KcSpe.kX N ≤ KcSpe.kX (4 * N) := Nat.mul_le_mul_left 4 hfl
    exact_mod_cast this
  have hlX_le : Real.log (KcSpe.kX N : ℝ) ≤ Real.log (KcSpe.kX (4 * N) : ℝ) :=
    Real.log_le_log hXpos hXN_le_X4
  have hl1 : 1 ≤ Real.log (KcSpe.kX N : ℝ) := by
    rw [Real.le_log_iff_exp_le hXpos]
    have := Real.exp_one_lt_d9
    rw [hXN_eq]; linarith only [this, hflN_ge16]
  have hHl : 0 < Real.log (H : ℝ) := Real.log_pos (by linarith only [hH_ge_K, hK1000])
  have hml : Real.log (H : ℝ) ≤ Real.log (KcSpe.kX N : ℝ) := Real.log_le_log hHpos hHX
  have hd : Real.log (KcSpe.kX N : ℝ) ^ 2 ≤ Real.log (H : ℝ) ^ 4 := by
    have h1 : Real.log (KcSpe.kX N : ℝ) ^ 2 ≤ K * Real.log (KcSpe.kX N : ℝ) ^ 2 :=
      le_mul_of_one_le_left (sq_nonneg _) (by linarith only [hK1000])
    have h2 : Real.log (KcSpe.kH θ N : ℝ) ≤ Real.log (H : ℝ) :=
      Real.log_le_log (by linarith only [pa1, hK1000]) hHlo_le_H
    have h3 : Real.log (KcSpe.kH θ N : ℝ) ^ 4 ≤ Real.log (H : ℝ) ^ 4 :=
      pow_le_pow_left₀ (Real.log_nonneg (by linarith only [pa1, hK1000])) h2 4
    linarith only [h1, pd1, h3]
  have hb : (KcSpe.kP H : ℝ) ^ 3 * Real.log (KcSpe.kX N : ℝ) ^ 3 ≤ (H : ℝ) := by
    have h1 : (KcSpe.kP H : ℝ) ^ 3 * Real.log (KcSpe.kX N : ℝ) ^ 3 ≤
        (KcSpe.kP (KcSpe.kH θ (4 * N)) : ℝ) ^ 3 * Real.log (KcSpe.kX (4 * N) : ℝ) ^ 3 :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) hP_le_hi 3)
        (pow_le_pow_left₀ (by linarith only [hl1]) hlX_le 3) (by positivity) (by positivity)
    have h2 : 8 * ((KcSpe.kP (KcSpe.kH θ (4 * N)) : ℝ) ^ 3 * Real.log (KcSpe.kX (4 * N) : ℝ) ^ 3) ≤
        (KcSpe.kH θ (4 * N) : ℝ) := by
      have : (0 : ℝ) ≤ (KcSpe.kP (KcSpe.kH θ (4 * N)) : ℝ) ^ 3 * Real.log (KcSpe.kX (4 * N) : ℝ) ^ 3 := by
        positivity
      nlinarith only [pb4, hK1000, this]
    linarith only [h1, h2, hhi_le_8lo, hHlo_le_H]
  have h2P3 : 2 * (KcSpe.kP H : ℝ) ^ 3 ≤ (H : ℝ) := by
    have h1 : (KcSpe.kP H : ℝ) ^ 3 ≤ (KcSpe.kP H : ℝ) ^ 3 * Real.log (KcSpe.kX N : ℝ) ^ 3 :=
      le_mul_of_one_le_right (by positivity) (one_le_pow₀ hl1)
    have h2 : 2 * (KcSpe.kP H : ℝ) ^ 3 ≤
        2 * ((KcSpe.kP (KcSpe.kH θ (4 * N)) : ℝ) ^ 3 * Real.log (KcSpe.kX (4 * N) : ℝ) ^ 3) := by
      have ha : (KcSpe.kP H : ℝ) ^ 3 ≤ (KcSpe.kP (KcSpe.kH θ (4 * N)) : ℝ) ^ 3 :=
        pow_le_pow_left₀ (by positivity) hP_le_hi 3
      have hb' : (1 : ℝ) ≤ Real.log (KcSpe.kX (4 * N) : ℝ) ^ 3 := one_le_pow₀ (by linarith only [hl1, hlX_le])
      have hnn : (0 : ℝ) ≤ (KcSpe.kP H : ℝ) ^ 3 := by positivity
      nlinarith only [ha, hb', hnn]
    have h3 : 16 * ((KcSpe.kP (KcSpe.kH θ (4 * N)) : ℝ) ^ 3 * Real.log (KcSpe.kX (4 * N) : ℝ) ^ 3) ≤
        (KcSpe.kH θ (4 * N) : ℝ) := by
      have : (0 : ℝ) ≤ (KcSpe.kP (KcSpe.kH θ (4 * N)) : ℝ) ^ 3 * Real.log (KcSpe.kX (4 * N) : ℝ) ^ 3 := by
        positivity
      nlinarith only [pb4, hK1000, this]
    linarith only [h2, h3, hhi_le_8lo, hHlo_le_H]
  have hPH : KcSpe.kP H ≤ H := by
    have : (KcSpe.kP H : ℝ) ≤ (KcSpe.kP H : ℝ) ^ 3 := le_self_pow₀ hP1r (by norm_num)
    exact_mod_cast (show (KcSpe.kP H : ℝ) ≤ (H : ℝ) by linarith only [this, h2P3])
  have hP4X : (KcSpe.kP H : ℝ) ^ 4 ≤ (KcSpe.kX N : ℝ) := by
    have h1 : (KcSpe.kP H : ℝ) ^ 4 ≤ (KcSpe.kP (KcSpe.kH θ (4 * N)) : ℝ) ^ 4 :=
      pow_le_pow_left₀ (by positivity) hP_le_hi 4
    have h2 : 5 * (KcSpe.kP (KcSpe.kH θ (4 * N)) : ℝ) ^ 4 ≤ (KcSpe.kX (4 * N) : ℝ) := by
      have : (0 : ℝ) ≤ (KcSpe.kP (KcSpe.kH θ (4 * N)) : ℝ) ^ 4 := by positivity
      nlinarith only [pf4, hK1000, this]
    linarith only [h1, h2, hX4_le]
  have hP4Xn : (KcSpe.kP H) ^ 4 ≤ KcSpe.kX N := by exact_mod_cast hP4X
  have he : (KcSpe.kP H : ℝ) ^ 4 * (H : ℝ) ^ 3 * Real.log (KcSpe.kX N : ℝ) ^ 2 ≤ (KcSpe.kX N : ℝ) ^ 3 := by
    have h1 : (KcSpe.kP H : ℝ) ^ 4 * (H : ℝ) ^ 3 * Real.log (KcSpe.kX N : ℝ) ^ 2 ≤
        (KcSpe.kP (KcSpe.kH θ (4 * N)) : ℝ) ^ 4 * (KcSpe.kH θ (4 * N) : ℝ) ^ 3 *
          Real.log (KcSpe.kX (4 * N) : ℝ) ^ 2 := by
      gcongr
    have h2 : 125 * ((KcSpe.kP (KcSpe.kH θ (4 * N)) : ℝ) ^ 4 * (KcSpe.kH θ (4 * N) : ℝ) ^ 3 *
        Real.log (KcSpe.kX (4 * N) : ℝ) ^ 2) ≤ (KcSpe.kX (4 * N) : ℝ) ^ 3 := by
      have : (0 : ℝ) ≤ (KcSpe.kP (KcSpe.kH θ (4 * N)) : ℝ) ^ 4 * (KcSpe.kH θ (4 * N) : ℝ) ^ 3 *
          Real.log (KcSpe.kX (4 * N) : ℝ) ^ 2 := by positivity
      nlinarith only [pe4, hK1000, this]
    have h3 : (KcSpe.kX (4 * N) : ℝ) ^ 3 ≤ 125 * (KcSpe.kX N : ℝ) ^ 3 := by
      have := pow_le_pow_left₀ (by positivity) hX4_le 3
      linarith only [this, show (5 * (KcSpe.kX N : ℝ)) ^ 3 = 125 * (KcSpe.kX N : ℝ) ^ 3 by ring]
    linarith only [h1, h2, h3]
  refine ⟨hP1, hH2, h10Hn, hz3, hz_ll, pj1, ?_⟩
  have hcore := KcSpe.variance_core H (KcSpe.kX N) (KcSpe.kP H) C1 C2 C3 hH1 hX1 hC3.le h2P3
    (fun α h0 h1 hm => hH0 H hHH0 α h0 h1 hm)
    (fun α h0 h1 hm => hC1 (KcSpe.kP H) (KcSpe.kX N) H α hX1 hH1 hPH h0 h1 hm)
    (fun q a β hq1 hqP ha hc hbb => hC2 (KcSpe.kP H) (KcSpe.kX N) q a β hX1 hq1 hqP ha hc hbb)
    (fun q hq1 hqP => by
      have hqr : (1 : ℝ) ≤ q := by exact_mod_cast hq1
      have hqP' : (q : ℝ) ≤ (KcSpe.kP H : ℝ) := by exact_mod_cast hqP
      apply hX0 (KcSpe.kX N) q _ hXX0 hq1
      · exact le_trans (Nat.pow_le_pow_left hqP 4) hP4Xn
      · rw [div_le_div_iff₀ hXpos (by positivity)]
        have : (q : ℝ) * (H : ℝ) ≤ (KcSpe.kP H : ℝ) * (KcSpe.kX N : ℝ) :=
          mul_le_mul hqP' hHX hHpos.le (by positivity)
        linarith only [this]
      · rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hP2 : 2 * (KcSpe.kP H : ℝ) ≤ (H : ℝ) := by
          have : (KcSpe.kP H : ℝ) ≤ (KcSpe.kP H : ℝ) ^ 3 := le_self_pow₀ hP1r (by norm_num)
          linarith only [this, h2P3]
        have h1 : (KcSpe.kP H : ℝ) * (2 * (q : ℝ)) = (q : ℝ) * (2 * (KcSpe.kP H : ℝ)) := by ring
        have h2 : (q : ℝ) * (2 * (KcSpe.kP H : ℝ)) ≤ (q : ℝ) * (H : ℝ) :=
          mul_le_mul_of_nonneg_left hP2 (by positivity)
        linarith only [h1, h2])
  refine le_trans hcore ?_
  exact KcSpe.variance_arith (H : ℝ) (KcSpe.kX N : ℝ) (KcSpe.kP H : ℝ)
    (Real.log (KcSpe.kX N : ℝ)) (Real.log (H : ℝ)) (Real.log 4)
    C1 C2 C3 hHpos hXpos hP1r hl1 hHl hd hml hb hP4X he hg.le hC3.le

private lemma model_band_err (θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ < 1) (Cm : ℝ) (hCm : 0 < Cm) :
    ∃ N0 : ℝ, 16 ≤ N0 ∧ ∀ N : ℝ, N0 ≤ N →
      ∀ H : ℕ, KcSpe.kH θ N ≤ H → H ≤ Nat.ceil ((2 * N) ^ θ) →
        Cm * (KcSpe.kP H : ℝ) ^ 2 * Real.sqrt (H : ℝ) *
            (Real.log (2 * (KcSpe.kP H : ℝ) * (H : ℝ))) ^ 2 * (Real.log (Real.log N)) ≤
          (H : ℝ) / 1024 := by
  have hev : ∀ᶠ N : ℝ in atTop,
      16 ≤ N ∧
      4 ≤ N ^ θ ∧
      (Nat.ceil ((2 * N) ^ θ) : ℝ) + 2 ≤ N ^ 2 ∧
      (2 * (3 * Real.log N) ^ 20 * N ^ 2) ≤ N ^ 4 ∧
      (1024 * Cm * 3 ^ 40 * 16) * (Real.log N) ^ 43 ≤ N ^ (θ / 2) / 2 := by
    have hpoly := KcSpe.params_poly 43 (2 * (1024 * Cm * 3 ^ 40 * 16)) (θ / 2) (by positivity)
    have hpoly20 := KcSpe.params_poly 20 (2 * 3 ^ 20) 2 (by norm_num)
    filter_upwards [Filter.eventually_ge_atTop (16 : ℝ),
      (tendsto_rpow_atTop hθ0).eventually_ge_atTop 4,
      hpoly, hpoly20] with N h16 h4 hp43 hp20
    have hNpos : 0 < N := by linarith only [h16]
    have h2N : (2 * N) ^ θ ≤ 2 * N := by
      have : (2 * N) ^ θ ≤ (2 * N) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith only [h16]) hθ1.le
      simpa using this
    have hceil : (Nat.ceil ((2 * N) ^ θ) : ℝ) < (2 * N) ^ θ + 1 :=
      Nat.ceil_lt_add_one (Real.rpow_nonneg (by positivity) _)
    refine ⟨h16, h4, ?_, ?_, ?_⟩
    · nlinarith only [hceil, h2N, h16]
    · have h20 : (2 * 3 ^ 20) * Real.log N ^ 20 ≤ N ^ 2 := by
        have hcast : N ^ (2 : ℝ) = N ^ (2 : ℕ) := Real.rpow_natCast N 2
        rwa [hcast] at hp20
      have hmul : 2 * (3 * Real.log N) ^ 20 * N ^ 2 = ((2 * 3 ^ 20) * Real.log N ^ 20) * N ^ 2 := by ring
      rw [hmul]
      have : ((2 * 3 ^ 20) * Real.log N ^ 20) * N ^ 2 ≤ N ^ 2 * N ^ 2 :=
        mul_le_mul_of_nonneg_right h20 (sq_nonneg N)
      linarith only [this, show N ^ 2 * N ^ 2 = N ^ 4 by ring]
    · linarith only [hp43]
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp hev
  refine ⟨max N0 16, le_max_right _ _, ?_⟩
  intro N hN H hH_lo hH_hi
  obtain ⟨h16, h4, hH2N2, h2PH, hL43⟩ := hN0 N (le_trans (le_max_left _ _) hN)
  have hNpos : 0 < N := by linarith only [h16]
  have hLpos : 0 < Real.log N := Real.log_pos (by linarith only [h16])
  have hH_gt : N ^ θ - 1 < (H : ℝ) := lt_of_lt_of_le (Nat.sub_one_lt_floor (N ^ θ)) (by exact_mod_cast hH_lo)
  have hH_half : N ^ θ / 2 ≤ (H : ℝ) := by linarith only [hH_gt, h4]
  have hHpos : (0 : ℝ) < (H : ℝ) := by linarith only [hH_half, h4]
  have hH_le_N2 : (H : ℝ) + 2 ≤ N ^ 2 := by
    have : (H : ℝ) ≤ (Nat.ceil ((2 * N) ^ θ) : ℝ) := by exact_mod_cast hH_hi
    linarith only [this, hH2N2]
  have hP_le : (KcSpe.kP H : ℝ) ≤ (3 * Real.log N) ^ 20 := by
    let m : ℕ := Nat.log 2 (H + 2)
    have hP_eq : (KcSpe.kP H : ℝ) = (m : ℝ) ^ 20 := by simp [KcSpe.kP, m]
    have h2m : (2 : ℝ) ^ m ≤ (H : ℝ) + 2 := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : H + 2 ≠ 0)
    have hm_log : (m : ℝ) * Real.log 2 ≤ 2 * Real.log N := by
      calc (m : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ m) := by rw [Real.log_pow]
        _ ≤ Real.log (N ^ 2) := Real.log_le_log (by positivity) (h2m.trans hH_le_N2)
        _ = 2 * Real.log N := by rw [Real.log_pow]; push_cast; ring
    have hl2 := Real.log_two_gt_d9
    have hm_le : (m : ℝ) ≤ 3 * Real.log N := by
      nlinarith only [hm_log, hl2, Nat.cast_nonneg (α := ℝ) m]
    rw [hP_eq]
    exact pow_le_pow_left₀ (Nat.cast_nonneg m) hm_le 20
  have hlog2PH : Real.log (2 * (KcSpe.kP H : ℝ) * (H : ℝ)) ≤ 4 * Real.log N := by
    have h1 : 2 * (KcSpe.kP H : ℝ) * (H : ℝ) ≤ 2 * (3 * Real.log N) ^ 20 * N ^ 2 := by
      have hH_le_N2' : (H : ℝ) ≤ N ^ 2 := by linarith only [hH_le_N2]
      have hmul1 : 2 * (KcSpe.kP H : ℝ) ≤ 2 * (3 * Real.log N) ^ 20 := by linarith only [hP_le]
      exact mul_le_mul hmul1 hH_le_N2' hHpos.le (by positivity)
    have hP1 : (1 : ℝ) ≤ (KcSpe.kP H : ℝ) := by
      have : 1 ≤ KcSpe.kP H := by
        unfold KcSpe.kP
        exact Nat.one_le_pow _ _ (Nat.log_pos (by norm_num) (by
          have : (2 : ℝ) ≤ (H : ℝ) := by linarith only [hH_half, h4]
          have : 2 ≤ H := by exact_mod_cast this
          omega))
      exact_mod_cast this
    calc Real.log (2 * (KcSpe.kP H : ℝ) * (H : ℝ))
        ≤ Real.log (N ^ 4) := Real.log_le_log (by positivity) (h1.trans h2PH)
      _ = 4 * Real.log N := by rw [Real.log_pow]; push_cast; ring
  have hll_le : Real.log (Real.log N) ≤ Real.log N := by
    linarith only [Real.log_le_sub_one_of_pos hLpos]
  have hll_nn : 0 ≤ Real.log (Real.log N) := (KcSpe.loglog_pos h16).le
  have hsqrtH_ge : N ^ (θ / 2) / 2 ≤ Real.sqrt (H : ℝ) := by
    have h1 : N ^ (θ / 2) / Real.sqrt 2 ≤ Real.sqrt (H : ℝ) := by
      have h2 := Real.sqrt_le_sqrt hH_half
      rw [Real.sqrt_div (Real.rpow_nonneg hNpos.le θ), Real.sqrt_eq_rpow (N ^ θ),
        ← Real.rpow_mul hNpos.le, show θ * (1 / 2 : ℝ) = θ / 2 by ring] at h2
      exact h2
    have hsq2_le2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
    have hdiv : N ^ (θ / 2) / 2 ≤ N ^ (θ / 2) / Real.sqrt 2 :=
      div_le_div_of_nonneg_left (Real.rpow_nonneg hNpos.le _) (Real.sqrt_pos.mpr (by norm_num)) hsq2_le2
    exact hdiv.trans h1
  have hlog2PH_nn : 0 ≤ Real.log (2 * (KcSpe.kP H : ℝ) * (H : ℝ)) := by
    apply Real.log_nonneg
    have hP1 : (1 : ℝ) ≤ (KcSpe.kP H : ℝ) := by
      have : 1 ≤ KcSpe.kP H := by
        unfold KcSpe.kP
        exact Nat.one_le_pow _ _ (Nat.log_pos (by norm_num) (by
          have : (2 : ℝ) ≤ (H : ℝ) := by linarith only [hH_half, h4]
          have : 2 ≤ H := by exact_mod_cast this
          omega))
      exact_mod_cast this
    have : (2 : ℝ) ≤ (H : ℝ) := by linarith only [hH_half, h4]
    nlinarith only [hP1, this]
  have hfac : 1024 * Cm * (KcSpe.kP H : ℝ) ^ 2 *
      (Real.log (2 * (KcSpe.kP H : ℝ) * (H : ℝ))) ^ 2 * Real.log (Real.log N) ≤ Real.sqrt (H : ℝ) := by
    have hA : (KcSpe.kP H : ℝ) ^ 2 ≤ 3 ^ 40 * (Real.log N) ^ 40 := by
      have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) hP_le 2
      refine h1.trans_eq ?_; ring
    have hB : (Real.log (2 * (KcSpe.kP H : ℝ) * (H : ℝ))) ^ 2 ≤ 16 * (Real.log N) ^ 2 := by
      have h1 := pow_le_pow_left₀ hlog2PH_nn hlog2PH 2
      refine h1.trans_eq ?_; ring
    calc
      1024 * Cm * (KcSpe.kP H : ℝ) ^ 2 *
          (Real.log (2 * (KcSpe.kP H : ℝ) * (H : ℝ))) ^ 2 * Real.log (Real.log N)
          ≤ 1024 * Cm * (3 ^ 40 * (Real.log N) ^ 40) * (16 * (Real.log N) ^ 2) * Real.log N := by
            gcongr
      _ = (1024 * Cm * 3 ^ 40 * 16) * (Real.log N) ^ 43 := by ring
      _ ≤ N ^ (θ / 2) / 2 := hL43
      _ ≤ Real.sqrt (H : ℝ) := hsqrtH_ge
  have hmul := mul_le_mul_of_nonneg_right hfac (Real.sqrt_nonneg (H : ℝ))
  have hsqH : Real.sqrt (H : ℝ) * Real.sqrt (H : ℝ) = (H : ℝ) := Real.mul_self_sqrt hHpos.le
  rw [hsqH] at hmul
  linarith only [hmul]

private lemma dyadic_bound (θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ Cdyad N0 : ℝ, 0 < Cdyad ∧ 16 ≤ N0 ∧ ∀ (N ϑ : ℝ), N0 ≤ N → 0 < ϑ → ϑ ≤ 1 →
      1 / ϑ ^ 3 ≤ 2 * Real.log (Real.log N) →
      (((Finset.Icc (Nat.floor N + 1) (Nat.floor (2 * N))).filter (fun n : ℕ => Even n ∧
        (|KcSpe.kRm (Nat.floor ((n : ℝ) ^ θ)) n - (n : ℝ) ^ θ * KcSq.kS n| > ϑ * (n : ℝ) ^ θ * KcSq.kS n ∨
         |KcSpe.kRp (Nat.floor ((n : ℝ) ^ θ)) n - (n : ℝ) ^ θ * KcSq.kS n| > ϑ * (n : ℝ) ^ θ * KcSq.kS n))).card : ℝ) ≤
        Cdyad * (1 / ϑ ^ 3) * N / Real.log (Real.log N) := by
  obtain ⟨Cv, hCv, Nv, hNv16, hvar⟩ := variance_band θ hθ0 hθ1
  obtain ⟨Cm, hCm, hmod⟩ := KcSpe.model_pointwise
  obtain ⟨Nm, hNm16, hmod_err⟩ := model_band_err θ hθ0 hθ1 Cm hCm
  obtain ⟨C1, hC1, hT⟩ := KcSpe.trunc_tail_avg
  have hev_N : ∀ᶠ N : ℝ in atTop,
      256 ≤ Real.log (Real.log N) ∧
      256 * Real.log (Real.log N) ≤ N ^ θ ∧
      (Nat.ceil ((2 * N) ^ θ) : ℝ) ≤ 3 * N ^ θ := by
    have hpoly := KcSpe.params_poly 1 256 θ hθ0
    filter_upwards [Filter.eventually_ge_atTop (16 : ℝ),
      (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop 256,
      (tendsto_rpow_atTop hθ0).eventually_ge_atTop 4,
      hpoly] with N h16 h256 h4 hp1
    have hLpos : 0 < Real.log N := Real.log_pos (by linarith only [h16])
    have hll_le : Real.log (Real.log N) ≤ Real.log N := by linarith only [Real.log_le_sub_one_of_pos hLpos]
    have h2N : (2 * N) ^ θ ≤ 2 * N ^ θ := by
      rw [Real.mul_rpow (by norm_num) (by linarith only [h16])]
      have : (2 : ℝ) ^ θ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hθ1.le
      simp only [Real.rpow_one] at this
      nlinarith only [this, h4]
    have hceil : (Nat.ceil ((2 * N) ^ θ) : ℝ) < (2 * N) ^ θ + 1 :=
      Nat.ceil_lt_add_one (Real.rpow_nonneg (by positivity) _)
    refine ⟨h256, ?_, ?_⟩
    · have hp1' : 256 * Real.log N ≤ N ^ θ := by simpa using hp1
      linarith only [hp1', hll_le]
    · linarith only [hceil, h2N, h4]
  obtain ⟨Ne, hNe⟩ := eventually_atTop.mp hev_N
  let N0 : ℝ := max (max Nv Nm) (max Ne 16)
  let Cdyad : ℝ := 66 * (2048 * Cv + 32 * C1) + 256
  refine ⟨Cdyad, N0, by dsimp [Cdyad]; positivity, le_trans (le_max_right _ _) (le_max_right _ _), ?_⟩
  intro N ϑ hN hϑ0 hϑ1 hϑ_big
  have hNvN : Nv ≤ N := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hN)
  have hNmN : Nm ≤ N := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hN)
  have hNeN : Ne ≤ N := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN)
  have hN16 : 16 ≤ N := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN)
  obtain ⟨hll256, hll_Nth, hceil3⟩ := hNe N hNeN
  have hll_pos : 0 < Real.log (Real.log N) := by linarith only [hll256]
  have hNpos : 0 < N := by linarith only [hN16]
  -- 1/ϑ ≤ 2 * log log N and 32/ϑ ≤ log log N
  have hinv_le_ll : 1 / ϑ ≤ 2 * Real.log (Real.log N) := by
    have h1 : 1 ≤ 1 / ϑ := (one_le_div hϑ0).mpr hϑ1
    have h2 : 1 / ϑ ≤ (1 / ϑ) ^ 3 := le_self_pow₀ h1 (by norm_num)
    have h3 : (1 / ϑ) ^ 3 = 1 / ϑ ^ 3 := by rw [one_div_pow]
    linarith only [h2, h3, hϑ_big]
  have h32_le_ll : 32 / ϑ ≤ Real.log (Real.log N) := by
    have hcub : (32 / ϑ) ^ 3 ≤ (Real.log (Real.log N)) ^ 3 := by
      have h1 : (32 / ϑ) ^ 3 = 32768 * (1 / ϑ ^ 3) := by ring
      have h2 : 32768 * (1 / ϑ ^ 3) ≤ 65536 * Real.log (Real.log N) := by linarith only [hϑ_big]
      have h3 : 65536 ≤ (Real.log (Real.log N)) ^ 2 := by nlinarith only [hll256]
      have h4 : 65536 * Real.log (Real.log N) ≤ (Real.log (Real.log N)) ^ 3 := by
        have := mul_le_mul_of_nonneg_right h3 hll_pos.le
        linarith only [this, show (Real.log (Real.log N)) ^ 2 * Real.log (Real.log N) =
          (Real.log (Real.log N)) ^ 3 by ring]
      linarith only [h1, h2, h4]
    by_contra hlt
    push Not at hlt
    have hstrict : (Real.log (Real.log N)) ^ 3 < (32 / ϑ) ^ 3 :=
      pow_lt_pow_left₀ hlt hll_pos.le (by norm_num : 3 ≠ 0)
    linarith only [hcub, hstrict]
  let Nn : ℕ := Nat.floor N
  let X : ℕ := KcSpe.kX N
  have hXeq : X = 4 * Nn := rfl
  have hNn_le : (Nn : ℝ) ≤ N := Nat.floor_le hNpos.le
  have hNn_gt : N - 1 < (Nn : ℝ) := Nat.sub_one_lt_floor N
  have hNn1 : 1 ≤ Nn := by
    have : (1 : ℝ) ≤ (Nn : ℝ) := by linarith only [hNn_gt, hN16]
    exact_mod_cast this
  have hX_le4N : (X : ℝ) ≤ 4 * N := by
    have : (X : ℝ) = 4 * (Nn : ℝ) := by simp [X, KcSpe.kX, Nn]
    linarith only [this, hNn_le]
  let I : Finset ℕ := Finset.Icc (Nn + 1) (2 * Nn + 1)
  let Hlo : ℕ := KcSpe.kH θ N
  let Hmax : ℕ := Nat.ceil ((2 * N) ^ θ)
  have hHlo_le_Hmax : Hlo ≤ Hmax := by
    have h1 : (Hlo : ℝ) ≤ N ^ θ := Nat.floor_le (Real.rpow_nonneg hNpos.le θ)
    have h2 : N ^ θ ≤ (2 * N) ^ θ := Real.rpow_le_rpow hNpos.le (by linarith only [hN16]) hθ0.le
    have h3 : (2 * N) ^ θ ≤ (Hmax : ℝ) := Nat.le_ceil _
    exact_mod_cast (h1.trans (h2.trans h3))
  let K : ℕ := Nat.ceil (64 / ϑ)
  have hK_ge : 64 / ϑ ≤ (K : ℝ) := Nat.le_ceil (64 / ϑ)
  have hK_le : (K : ℝ) ≤ 65 / ϑ := by
    have h1 : (K : ℝ) < 64 / ϑ + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : 1 ≤ 1 / ϑ := (one_le_div hϑ0).mpr hϑ1
    have h3 : 64 / ϑ + 1 / ϑ = 65 / ϑ := by ring
    linarith only [h1, h2, h3]
  have hK1 : 1 ≤ K := by
    have : (1 : ℝ) ≤ (K : ℝ) := by
      have : (64 : ℝ) ≤ 64 / ϑ := by rw [le_div_iff₀ hϑ0]; linarith only [hϑ1]
      linarith only [hK_ge, this]
    exact_mod_cast this
  let grid (j : ℕ) : ℕ := Hlo + j * (Hmax - Hlo) / K
  have hgrid_in : ∀ j ≤ K, Hlo ≤ grid j ∧ grid j ≤ Hmax := by
    intro j hj
    refine ⟨Nat.le_add_right _ _, ?_⟩
    have h1 : j * (Hmax - Hlo) / K ≤ K * (Hmax - Hlo) / K :=
      Nat.div_le_div_right (Nat.mul_le_mul_right _ hj)
    rw [Nat.mul_div_cancel_left _ (by omega : 0 < K)] at h1
    dsimp [grid]; omega
  have hgrid_K : grid K = Hmax := by
    dsimp [grid]
    rw [Nat.mul_div_cancel_left _ (by omega : 0 < K)]
    omega
  -- Per-gridpoint bad sets
  let badRm (j : ℕ) : Finset ℕ :=
    I.filter (fun n => (ϑ / 16) * (grid j : ℝ) < ‖(KcSpe.kRm (grid j) n : ℂ) - KcSpe.kMm (KcSpe.kP (grid j)) (grid j) n‖)
  let badRp (j : ℕ) : Finset ℕ :=
    I.filter (fun n => (ϑ / 16) * (grid j : ℝ) < ‖(KcSpe.kRp (grid j) n : ℂ) - KcSpe.kMp (KcSpe.kP (grid j)) (grid j) n‖)
  let badD (j : ℕ) : Finset ℕ :=
    I.filter (fun n => ϑ / 16 <
      ∏ p ∈ GoldbachDensity.primesThrough (KcSpe.kP (grid j)), (1 + |GoldbachDensity.localTerm n p|) -
      ∏ p ∈ GoldbachDensity.primesThrough (KcSpe.kz (KcSpe.kP (grid j))), (1 + |GoldbachDensity.localTerm n p|))
  let z0 : ℕ := KcSpe.kz (KcSpe.kP Hlo)
  let badF : Finset ℕ :=
    I.filter (fun n => ϑ / 32 <
      ∑ p ∈ (n.primeFactors.filter (fun p => 2 < p)).filter (fun p => z0 < p), 1 / ((p : ℝ) - 2))
  have hbad_j_bound : ∀ j ∈ Finset.range (K + 1),
      ((badRm j).card : ℝ) + ((badRp j).card : ℝ) + ((badD j).card : ℝ) ≤
        (2048 * Cv + 32 * C1) * (1 / ϑ ^ 2) * N / Real.log (Real.log N) := by
    intro j hj
    have hjK : j ≤ K := by have := Finset.mem_range.mp hj; omega
    obtain ⟨hHj_lo, hHj_hi⟩ := hgrid_in j hjK
    set Hj : ℕ := grid j
    set Pj : ℕ := KcSpe.kP Hj
    set zj : ℕ := KcSpe.kz Pj
    obtain ⟨hPj1, hHj2, h10Hj, hzj3, hzj_ll, hll_logX, hVj⟩ := hvar N hNvN Hj hHj_lo hHj_hi
    have hHj_pos : (0 : ℝ) < (Hj : ℝ) := by exact_mod_cast (show 0 < Hj by omega)
    have hlogX_pos : 0 < Real.log (X : ℝ) := lt_of_lt_of_le hll_pos hll_logX
    have hRm_cnt : ((badRm j).card : ℝ) ≤ 1024 * Cv * (1 / ϑ ^ 2) * N / Real.log (Real.log N) := by
      have hm := KcSpe.final_markov I
        (fun n => ‖(KcSpe.kRm Hj n : ℂ) - KcSpe.kMm Pj Hj n‖)
        ((ϑ / 16) * (Hj : ℝ)) (Cv * (X : ℝ) * (Hj : ℝ) ^ 2 / Real.log (X : ℝ))
        (by positivity) ((KcSpe.final_sum_minus Hj X Pj Nn hXeq h10Hj hNn1).trans hVj)
      have hdiv_pos : 0 < ((ϑ / 16) * (Hj : ℝ)) ^ 2 := by positivity
      have h1 : ((badRm j).card : ℝ) ≤
          (Cv * (X : ℝ) * (Hj : ℝ) ^ 2 / Real.log (X : ℝ)) / (((ϑ / 16) * (Hj : ℝ)) ^ 2) :=
        (le_div_iff₀ hdiv_pos).mpr hm
      have h2 : (Cv * (X : ℝ) * (Hj : ℝ) ^ 2 / Real.log (X : ℝ)) / (((ϑ / 16) * (Hj : ℝ)) ^ 2) =
          256 * Cv * (1 / ϑ ^ 2) * (X : ℝ) / Real.log (X : ℝ) := by
        field_simp [hlogX_pos.ne', hϑ0.ne', hHj_pos.ne']; ring
      rw [h2] at h1
      have h3 : 256 * Cv * (1 / ϑ ^ 2) * (X : ℝ) / Real.log (X : ℝ) ≤
          256 * Cv * (1 / ϑ ^ 2) * (4 * N) / Real.log (Real.log N) := by
        calc
          256 * Cv * (1 / ϑ ^ 2) * (X : ℝ) / Real.log (X : ℝ)
              ≤ 256 * Cv * (1 / ϑ ^ 2) * (4 * N) / Real.log (X : ℝ) :=
                div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hX_le4N (by positivity)) hlogX_pos.le
          _ ≤ 256 * Cv * (1 / ϑ ^ 2) * (4 * N) / Real.log (Real.log N) :=
                div_le_div_of_nonneg_left (by positivity) hll_pos hll_logX
      have h4 : 256 * Cv * (1 / ϑ ^ 2) * (4 * N) / Real.log (Real.log N) =
          1024 * Cv * (1 / ϑ ^ 2) * N / Real.log (Real.log N) := by ring
      linarith only [h1, h3, h4]
    have hRp_cnt : ((badRp j).card : ℝ) ≤ 1024 * Cv * (1 / ϑ ^ 2) * N / Real.log (Real.log N) := by
      have hm := KcSpe.final_markov I
        (fun n => ‖(KcSpe.kRp Hj n : ℂ) - KcSpe.kMp Pj Hj n‖)
        ((ϑ / 16) * (Hj : ℝ)) (Cv * (X : ℝ) * (Hj : ℝ) ^ 2 / Real.log (X : ℝ))
        (by positivity) ((KcSpe.final_sum_plus Hj X Pj Nn hXeq h10Hj hNn1).trans hVj)
      have hdiv_pos : 0 < ((ϑ / 16) * (Hj : ℝ)) ^ 2 := by positivity
      have h1 : ((badRp j).card : ℝ) ≤
          (Cv * (X : ℝ) * (Hj : ℝ) ^ 2 / Real.log (X : ℝ)) / (((ϑ / 16) * (Hj : ℝ)) ^ 2) :=
        (le_div_iff₀ hdiv_pos).mpr hm
      have h2 : (Cv * (X : ℝ) * (Hj : ℝ) ^ 2 / Real.log (X : ℝ)) / (((ϑ / 16) * (Hj : ℝ)) ^ 2) =
          256 * Cv * (1 / ϑ ^ 2) * (X : ℝ) / Real.log (X : ℝ) := by
        field_simp [hlogX_pos.ne', hϑ0.ne', hHj_pos.ne']; ring
      rw [h2] at h1
      have h3 : 256 * Cv * (1 / ϑ ^ 2) * (X : ℝ) / Real.log (X : ℝ) ≤
          256 * Cv * (1 / ϑ ^ 2) * (4 * N) / Real.log (Real.log N) := by
        calc
          256 * Cv * (1 / ϑ ^ 2) * (X : ℝ) / Real.log (X : ℝ)
              ≤ 256 * Cv * (1 / ϑ ^ 2) * (4 * N) / Real.log (X : ℝ) :=
                div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hX_le4N (by positivity)) hlogX_pos.le
          _ ≤ 256 * Cv * (1 / ϑ ^ 2) * (4 * N) / Real.log (Real.log N) :=
                div_le_div_of_nonneg_left (by positivity) hll_pos hll_logX
      have h4 : 256 * Cv * (1 / ϑ ^ 2) * (4 * N) / Real.log (Real.log N) =
          1024 * Cv * (1 / ϑ ^ 2) * N / Real.log (Real.log N) := by ring
      linarith only [h1, h3, h4]
    have hD_cnt : ((badD j).card : ℝ) ≤ 32 * C1 * (1 / ϑ ^ 2) * N / Real.log (Real.log N) := by
      have hzj_le_Pj : zj ≤ Pj := le_trans (Nat.lt_pow_self (by norm_num)).le (Nat.pow_log_le_self 4 (by omega))
      have hDsum := hT Nn Pj zj (by change 3 ≤ zj at hzj3; omega) hzj_le_Pj
      set Dfun : ℕ → ℝ := fun n =>
        ∏ p ∈ GoldbachDensity.primesThrough Pj, (1 + |GoldbachDensity.localTerm n p|) -
        ∏ p ∈ GoldbachDensity.primesThrough zj, (1 + |GoldbachDensity.localTerm n p|)
      have hmark : ((badD j).card : ℝ) * (ϑ / 16) ≤ ∑ n ∈ I, Dfun n := by
        calc
          ((badD j).card : ℝ) * (ϑ / 16) = ∑ _n ∈ badD j, (ϑ / 16) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ n ∈ badD j, Dfun n := Finset.sum_le_sum fun n hn => (Finset.mem_filter.mp hn).2.le
          _ ≤ ∑ n ∈ I, Dfun n :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  fun n _ _ => KcSpe.singular_D_nonneg n Pj zj hzj_le_Pj
      have h1 : ((badD j).card : ℝ) ≤ (16 / ϑ) * (C1 * ((Nn : ℝ) + 1) / (zj : ℝ)) := by
        have hle := hmark.trans hDsum
        have hpos : 0 < ϑ / 16 := by positivity
        have h2 := (le_div_iff₀ hpos).mpr hle
        refine h2.trans_eq ?_; field_simp [hϑ0.ne']
      have hNn1_le2N : (Nn : ℝ) + 1 ≤ 2 * N := by linarith only [hNn_le, hN16]
      have h1ϑ_le : 1 / ϑ ≤ 1 / ϑ ^ 2 := by
        have : 1 ≤ 1 / ϑ := (one_le_div hϑ0).mpr hϑ1
        have : 1 / ϑ ≤ (1 / ϑ) ^ 2 := le_self_pow₀ this (by norm_num)
        rwa [one_div_pow] at this
      have h2 : (16 / ϑ) * (C1 * ((Nn : ℝ) + 1) / (zj : ℝ)) ≤
          32 * C1 * (1 / ϑ ^ 2) * N / Real.log (Real.log N) := by
        have hz_pos : (0 : ℝ) < (zj : ℝ) := lt_of_lt_of_le hll_pos hzj_ll
        calc
          (16 / ϑ) * (C1 * ((Nn : ℝ) + 1) / (zj : ℝ))
              ≤ (16 / ϑ) * (C1 * (2 * N) / Real.log (Real.log N)) := by
                apply mul_le_mul_of_nonneg_left _ (by positivity)
                calc
                  C1 * ((Nn : ℝ) + 1) / (zj : ℝ)
                      ≤ C1 * (2 * N) / (zj : ℝ) :=
                        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hNn1_le2N hC1.le) hz_pos.le
                  _ ≤ C1 * (2 * N) / Real.log (Real.log N) :=
                        div_le_div_of_nonneg_left (by positivity) hll_pos hzj_ll
          _ = 32 * C1 * (1 / ϑ) * N / Real.log (Real.log N) := by ring
          _ ≤ 32 * C1 * (1 / ϑ ^ 2) * N / Real.log (Real.log N) := by gcongr
      exact h1.trans h2
    have hsum_eq : (2048 * Cv + 32 * C1) * (1 / ϑ ^ 2) * N / Real.log (Real.log N) =
        1024 * Cv * (1 / ϑ ^ 2) * N / Real.log (Real.log N) +
        1024 * Cv * (1 / ϑ ^ 2) * N / Real.log (Real.log N) +
        32 * C1 * (1 / ϑ ^ 2) * N / Real.log (Real.log N) := by ring
    linarith only [hRm_cnt, hRp_cnt, hD_cnt, hsum_eq]
  -- Bound on badF
  have hbadF_cnt : ((badF).card : ℝ) ≤ 256 * (1 / ϑ ^ 3) * N / Real.log (Real.log N) := by
    obtain ⟨_, _, _, hz03, hz0_ll, _, _⟩ := hvar N hNvN Hlo le_rfl hHlo_le_Hmax
    have hws := KcSpe.singular_weight_sum Nn z0 hz03
    set ffun : ℕ → ℝ := fun n =>
      ∑ p ∈ (n.primeFactors.filter (fun p => 2 < p)).filter (fun p => z0 < p), 1 / ((p : ℝ) - 2)
    have hfnn : ∀ n, 0 ≤ ffun n := fun n => Finset.sum_nonneg fun p hp => by
      have hp2 : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
      apply div_nonneg zero_le_one; linarith only [hp2]
    have hmark : ((badF).card : ℝ) * (ϑ / 32) ≤ ∑ n ∈ I, ffun n := by
      calc
        ((badF).card : ℝ) * (ϑ / 32) = ∑ _n ∈ badF, (ϑ / 32) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ n ∈ badF, ffun n := Finset.sum_le_sum fun n hn => (Finset.mem_filter.mp hn).2.le
        _ ≤ ∑ n ∈ I, ffun n := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun n _ _ => hfnn n
    have h1 : ((badF).card : ℝ) ≤ (32 / ϑ) * (4 * ((Nn : ℝ) + 1) / (z0 : ℝ)) := by
      have hle := hmark.trans hws
      have hpos : 0 < ϑ / 32 := by positivity
      have h2 := (le_div_iff₀ hpos).mpr hle
      refine h2.trans_eq ?_; field_simp [hϑ0.ne']
    have hNn1_le2N : (Nn : ℝ) + 1 ≤ 2 * N := by linarith only [hNn_le, hN16]
    have h1ϑ3 : 1 / ϑ ≤ 1 / ϑ ^ 3 := by
      have : 1 ≤ 1 / ϑ := (one_le_div hϑ0).mpr hϑ1
      have : 1 / ϑ ≤ (1 / ϑ) ^ 3 := le_self_pow₀ this (by norm_num)
      rwa [one_div_pow] at this
    have hz0_pos : (0 : ℝ) < (z0 : ℝ) := lt_of_lt_of_le hll_pos hz0_ll
    calc
      ((badF).card : ℝ) ≤ (32 / ϑ) * (4 * ((Nn : ℝ) + 1) / (z0 : ℝ)) := h1
      _ ≤ (32 / ϑ) * (4 * (2 * N) / Real.log (Real.log N)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            calc
              4 * ((Nn : ℝ) + 1) / (z0 : ℝ) ≤ 4 * (2 * N) / (z0 : ℝ) :=
                div_le_div_of_nonneg_right (by linarith only [hNn1_le2N]) hz0_pos.le
              _ ≤ 4 * (2 * N) / Real.log (Real.log N) :=
                div_le_div_of_nonneg_left (by positivity) hll_pos hz0_ll
      _ = 256 * (1 / ϑ) * N / Real.log (Real.log N) := by ring
      _ ≤ 256 * (1 / ϑ ^ 3) * N / Real.log (Real.log N) := by gcongr
  -- Union of all bad sets
  let BadAll : Finset ℕ := ((Finset.range (K + 1)).biUnion (fun j => badRm j ∪ badRp j ∪ badD j)) ∪ badF
  have hBadAll_card : (BadAll.card : ℝ) ≤ Cdyad * (1 / ϑ ^ 3) * N / Real.log (Real.log N) := by
    have hnat : BadAll.card ≤
        (∑ j ∈ Finset.range (K + 1), ((badRm j).card + (badRp j).card + (badD j).card)) + badF.card := by
      calc
        BadAll.card ≤ ((Finset.range (K + 1)).biUnion (fun j => badRm j ∪ badRp j ∪ badD j)).card + badF.card :=
          Finset.card_union_le _ _
        _ ≤ (∑ j ∈ Finset.range (K + 1), (badRm j ∪ badRp j ∪ badD j).card) + badF.card :=
          Nat.add_le_add_right Finset.card_biUnion_le _
        _ ≤ _ := Nat.add_le_add_right (Finset.sum_le_sum fun j _ =>
            (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _
    have hR : (BadAll.card : ℝ) ≤
        (∑ j ∈ Finset.range (K + 1), (((badRm j).card : ℝ) + ((badRp j).card : ℝ) + ((badD j).card : ℝ))) +
          ((badF).card : ℝ) := by exact_mod_cast hnat
    have hsum_le :
        (∑ j ∈ Finset.range (K + 1), (((badRm j).card : ℝ) + ((badRp j).card : ℝ) + ((badD j).card : ℝ))) ≤
        ((K : ℝ) + 1) * ((2048 * Cv + 32 * C1) * (1 / ϑ ^ 2) * N / Real.log (Real.log N)) := by
      calc
        _ ≤ ∑ _j ∈ Finset.range (K + 1), ((2048 * Cv + 32 * C1) * (1 / ϑ ^ 2) * N / Real.log (Real.log N)) :=
              Finset.sum_le_sum hbad_j_bound
        _ = ((K + 1 : ℕ) : ℝ) * ((2048 * Cv + 32 * C1) * (1 / ϑ ^ 2) * N / Real.log (Real.log N)) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ = ((K : ℝ) + 1) * _ := by push_cast; rfl
    have hK1_le : (K : ℝ) + 1 ≤ 66 / ϑ := by
      have h1 : (K : ℝ) < 64 / ϑ + 1 := Nat.ceil_lt_add_one (by positivity)
      have h2 : 1 ≤ 1 / ϑ := (one_le_div hϑ0).mpr hϑ1
      have h3 : 64 / ϑ + 2 * (1 / ϑ) = 66 / ϑ := by ring
      linarith only [h1, h2, h3]
    have hK1_mul :
        ((K : ℝ) + 1) * ((2048 * Cv + 32 * C1) * (1 / ϑ ^ 2) * N / Real.log (Real.log N)) ≤
        66 * (2048 * Cv + 32 * C1) * (1 / ϑ ^ 3) * N / Real.log (Real.log N) := by
      have h1 : ((K : ℝ) + 1) * ((2048 * Cv + 32 * C1) * (1 / ϑ ^ 2) * N / Real.log (Real.log N)) ≤
          (66 / ϑ) * ((2048 * Cv + 32 * C1) * (1 / ϑ ^ 2) * N / Real.log (Real.log N)) :=
        mul_le_mul_of_nonneg_right hK1_le (by positivity)
      refine h1.trans_eq ?_; ring
    have hCeq : Cdyad * (1 / ϑ ^ 3) * N / Real.log (Real.log N) =
        66 * (2048 * Cv + 32 * C1) * (1 / ϑ ^ 3) * N / Real.log (Real.log N) +
        256 * (1 / ϑ ^ 3) * N / Real.log (Real.log N) := by dsimp [Cdyad]; ring
    linarith only [hR, hsum_le, hK1_mul, hbadF_cnt, hCeq]
  -- Show target set ⊆ BadAll
  have hsub : (Finset.Icc (Nn + 1) (Nat.floor (2 * N))).filter (fun n : ℕ => Even n ∧
      (|KcSpe.kRm (Nat.floor ((n : ℝ) ^ θ)) n - (n : ℝ) ^ θ * KcSq.kS n| > ϑ * (n : ℝ) ^ θ * KcSq.kS n ∨
       |KcSpe.kRp (Nat.floor ((n : ℝ) ^ θ)) n - (n : ℝ) ^ θ * KcSq.kS n| > ϑ * (n : ℝ) ^ θ * KcSq.kS n)) ⊆
      BadAll := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hnIcc, heven, hdev⟩
    have hn_in_I : n ∈ I := by
      rcases Finset.mem_Icc.mp hnIcc with ⟨h1, h2⟩
      have hfl2 : Nat.floor (2 * N) ≤ 2 * Nn + 1 := by
        have a1 : (Nat.floor (2 * N) : ℝ) ≤ 2 * N := Nat.floor_le (by positivity)
        have a2 : (Nat.floor (2 * N) : ℝ) < 2 * (Nn : ℝ) + 2 := by linarith only [a1, hNn_gt]
        have a3 : Nat.floor (2 * N) < 2 * Nn + 2 := by exact_mod_cast a2
        omega
      exact Finset.mem_Icc.mpr ⟨h1, by omega⟩
    have hn_gt_N : N < (n : ℝ) := by
      have h1 : Nn + 1 ≤ n := (Finset.mem_Icc.mp hnIcc).1
      have h2 : (Nn : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h1
      linarith only [hNn_gt, h2]
    have hn_le_2N : (n : ℝ) ≤ 2 * N := by
      have h1 : n ≤ Nat.floor (2 * N) := (Finset.mem_Icc.mp hnIcc).2
      exact (Nat.cast_le.mpr h1).trans (Nat.floor_le (by positivity))
    have hn_pos : 0 < n := by
      have : (0 : ℝ) < (n : ℝ) := by linarith only [hn_gt_N, hNpos]
      exact_mod_cast this
    have hNth_le_nth : N ^ θ ≤ (n : ℝ) ^ θ := Real.rpow_le_rpow hNpos.le hn_gt_N.le hθ0.le
    have hnth_le_2Nth : (n : ℝ) ^ θ ≤ (2 * N) ^ θ := Real.rpow_le_rpow (by linarith only [hn_gt_N, hNpos]) hn_le_2N hθ0.le
    have hnth_pos : 0 < (n : ℝ) ^ θ := Real.rpow_pos_of_pos (by linarith only [hn_gt_N, hNpos]) θ
    have hHlo_le_fn : Hlo ≤ Nat.floor ((n : ℝ) ^ θ) := Nat.floor_mono hNth_le_nth
    have hfn_le_Hmax : Nat.floor ((n : ℝ) ^ θ) ≤ Hmax := by
      have : (Nat.floor ((n : ℝ) ^ θ) : ℝ) ≤ (Hmax : ℝ) :=
        (Nat.floor_le hnth_pos.le).trans (hnth_le_2Nth.trans (Nat.le_ceil _))
      exact_mod_cast this
    have hgrid_mono : ∀ j, j < K → grid j ≤ grid (j + 1) := fun j _ =>
      Nat.add_le_add_left (Nat.div_le_div_right (Nat.mul_le_mul_right _ (by omega))) Hlo
    obtain ⟨j, hjK, hlo_j, hhi_j⟩ := exists_grid_bracket grid K (Nat.floor ((n : ℝ) ^ θ)) hK1
      hgrid_mono (by simpa [grid] using hHlo_le_fn) (by simpa [hgrid_K] using hfn_le_Hmax)
    by_contra hnBad
    have hnot_j : ∀ i ≤ K, n ∉ badRm i ∧ n ∉ badRp i ∧ n ∉ badD i := by
      intro i hi
      have hnot_u : n ∉ badRm i ∪ badRp i ∪ badD i := fun hm =>
        hnBad (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr (by omega), hm⟩))
      simp only [Finset.mem_union, not_or] at hnot_u
      exact ⟨hnot_u.1.1, hnot_u.1.2, hnot_u.2⟩
    have hnotF : n ∉ badF := fun hm => hnBad (Finset.mem_union_right _ hm)
    have hf_le : ∑ p ∈ (n.primeFactors.filter (fun p => 2 < p)).filter (fun p => z0 < p), 1 / ((p : ℝ) - 2) ≤ ϑ / 32 := by
      by_contra hlt; exact hnotF (Finset.mem_filter.mpr ⟨hn_in_I, lt_of_not_ge hlt⟩)
    -- Helper: at any grid index i ≤ K, kRm/kRp is close to (grid i) * kS n
    have hgood_i : ∀ i ≤ K,
        |KcSpe.kRm (grid i) n - (grid i : ℝ) * KcSq.kS n| ≤ (3 * ϑ / 8) * (grid i : ℝ) * KcSq.kS n ∧
        |KcSpe.kRp (grid i) n - (grid i : ℝ) * KcSq.kS n| ≤ (3 * ϑ / 8) * (grid i : ℝ) * KcSq.kS n := by
      intro i hi
      obtain ⟨hHi_lo, hHi_hi⟩ := hgrid_in i hi
      set Hi : ℕ := grid i
      set Pi : ℕ := KcSpe.kP Hi
      set zi : ℕ := KcSpe.kz Pi
      obtain ⟨hPi1, hHi2, h10Hi, hzi3, hzi_ll, _, _⟩ := hvar N hNvN Hi hHi_lo hHi_hi
      obtain ⟨hnm, hnp, hnd⟩ := hnot_j i hi
      have hrm : ‖(KcSpe.kRm Hi n : ℂ) - KcSpe.kMm Pi Hi n‖ ≤ (ϑ / 16) * (Hi : ℝ) := by
        by_contra hlt; exact hnm (Finset.mem_filter.mpr ⟨hn_in_I, lt_of_not_ge hlt⟩)
      have hrp : ‖(KcSpe.kRp Hi n : ℂ) - KcSpe.kMp Pi Hi n‖ ≤ (ϑ / 16) * (Hi : ℝ) := by
        by_contra hlt; exact hnp (Finset.mem_filter.mpr ⟨hn_in_I, lt_of_not_ge hlt⟩)
      have hdi : ∏ p ∈ GoldbachDensity.primesThrough Pi, (1 + |GoldbachDensity.localTerm n p|) -
          ∏ p ∈ GoldbachDensity.primesThrough zi, (1 + |GoldbachDensity.localTerm n p|) ≤ ϑ / 16 := by
        by_contra hlt; exact hnd (Finset.mem_filter.mpr ⟨hn_in_I, lt_of_not_ge hlt⟩)
      have hHi_lt_n : Hi < n := by
        have : Nn + 1 ≤ n := (Finset.mem_Icc.mp hnIcc).1
        omega
      obtain ⟨hmm, hmp⟩ := hmod Pi Hi n hPi1 hHi2 hHi_lt_n
      have herr_mod := hmod_err N hNmN Hi hHi_lo hHi_hi
      have hmod_le : Cm * (Pi : ℝ) ^ 2 * Real.sqrt (Hi : ℝ) * (Real.log (2 * (Pi : ℝ) * (Hi : ℝ))) ^ 2 ≤
          (ϑ / 16) * (Hi : ℝ) := by
        have h1 : Cm * (Pi : ℝ) ^ 2 * Real.sqrt (Hi : ℝ) * (Real.log (2 * (Pi : ℝ) * (Hi : ℝ))) ^ 2 * (1 / ϑ) ≤
            (Hi : ℝ) / 512 := by
          have hnn : 0 ≤ Cm * (Pi : ℝ) ^ 2 * Real.sqrt (Hi : ℝ) * (Real.log (2 * (Pi : ℝ) * (Hi : ℝ))) ^ 2 := by
            positivity
          have h2 := mul_le_mul_of_nonneg_left hinv_le_ll hnn
          linarith only [h2, herr_mod]
        have h3 := mul_le_mul_of_nonneg_right h1 hϑ0.le
        have h4 : (1 / ϑ) * ϑ = 1 := by field_simp [hϑ0.ne']
        have h5 : Cm * (Pi : ℝ) ^ 2 * Real.sqrt (Hi : ℝ) * (Real.log (2 * (Pi : ℝ) * (Hi : ℝ))) ^ 2 * (1 / ϑ) * ϑ =
            Cm * (Pi : ℝ) ^ 2 * Real.sqrt (Hi : ℝ) * (Real.log (2 * (Pi : ℝ) * (Hi : ℝ))) ^ 2 := by
          rw [mul_assoc, h4, mul_one]
        rw [h5] at h3
        have : 0 ≤ ϑ * (Hi : ℝ) := by positivity
        linarith only [h3, this]
      have hz0_le_zi : z0 ≤ zi := kz_mono (kP_mono hHi_lo)
      have hfi : ∑ p ∈ (n.primeFactors.filter (fun p => 2 < p)).filter (fun p => zi < p), 1 / ((p : ℝ) - 2) ≤ ϑ / 32 := by
        refine le_trans ?_ hf_le
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro p hp
          simp only [Finset.mem_filter] at hp ⊢
          exact ⟨hp.1, by omega⟩
        · intro p hp _
          have hp2 : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
          apply div_nonneg zero_le_one; linarith only [hp2]
      have h4zi_le_Pi : 4 ^ zi ≤ Pi := Nat.pow_log_le_self 4 (by omega)
      have htr_i := singular_close_two_sided n Pi zi ϑ hn_pos heven hzi3 h4zi_le_Pi hϑ0 hϑ1
        (h32_le_ll.trans hzi_ll) hdi hfi
      rw [← KcSpe.sp_eq_truncated Pi n hn_pos] at htr_i
      have hS1 : 1 ≤ KcSq.kS n := KcSpe.kS_ge_one n
      have hHi_nn : (0 : ℝ) ≤ (Hi : ℝ) := Nat.cast_nonneg Hi
      have hstep_re : ∀ (Rval : ℝ) (Mval : ℂ),
          ‖(Rval : ℂ) - Mval‖ ≤ (ϑ / 16) * (Hi : ℝ) →
          ‖Mval - (Hi : ℂ) * KcSpe.kSp Pi n‖ ≤ (ϑ / 16) * (Hi : ℝ) →
          |Rval - (Hi : ℝ) * KcSq.kS n| ≤ (3 * ϑ / 8) * (Hi : ℝ) * KcSq.kS n := by
        intro Rval Mval h1 h2
        have htri : ‖(Rval : ℂ) - (Hi : ℂ) * KcSpe.kSp Pi n‖ ≤ (ϑ / 8) * (Hi : ℝ) := by
          have : (Rval : ℂ) - (Hi : ℂ) * KcSpe.kSp Pi n =
              ((Rval : ℂ) - Mval) + (Mval - (Hi : ℂ) * KcSpe.kSp Pi n) := by ring
          rw [this]
          exact (norm_add_le _ _).trans (by linarith only [h1, h2])
        have hre : |Rval - (Hi : ℝ) * (KcSpe.kSp Pi n).re| ≤ (ϑ / 8) * (Hi : ℝ) := by
          have heq : ((Rval : ℂ) - (Hi : ℂ) * KcSpe.kSp Pi n).re = Rval - (Hi : ℝ) * (KcSpe.kSp Pi n).re := by
            simp
          rw [← heq]
          exact (Complex.abs_re_le_norm _).trans htri
        have h2' : |(Hi : ℝ) * (KcSpe.kSp Pi n).re - (Hi : ℝ) * KcSq.kS n| ≤ (ϑ / 4) * (Hi : ℝ) * KcSq.kS n := by
          rw [← mul_sub, abs_mul, abs_of_nonneg hHi_nn]
          have := mul_le_mul_of_nonneg_left htr_i hHi_nn
          linarith only [this]
        have h3' : |Rval - (Hi : ℝ) * KcSq.kS n| ≤
            |Rval - (Hi : ℝ) * (KcSpe.kSp Pi n).re| + |(Hi : ℝ) * (KcSpe.kSp Pi n).re - (Hi : ℝ) * KcSq.kS n| :=
          abs_sub_le _ _ _
        have hϑHi : (ϑ / 8) * (Hi : ℝ) ≤ (ϑ / 8) * (Hi : ℝ) * KcSq.kS n := by
          have : 0 ≤ (ϑ / 8) * (Hi : ℝ) := by positivity
          nlinarith only [this, hS1]
        linarith only [h3', hre, h2', hϑHi]
      exact ⟨hstep_re _ _ hrm (hmm.trans hmod_le), hstep_re _ _ hrp (hmp.trans hmod_le)⟩
    -- Bracket size
    have hstep_gap : (grid (j + 1) : ℝ) - (grid j : ℝ) ≤ (ϑ / 16) * (n : ℝ) ^ θ := by
      have hnat : grid (j + 1) - grid j ≤ (Hmax - Hlo) / K + 1 := grid_step_le Hlo (Hmax - Hlo) K j (by omega)
      have hle_j : grid j ≤ grid (j + 1) := hgrid_mono j hjK
      have hsubR : (grid (j + 1) : ℝ) - (grid j : ℝ) ≤ (((Hmax - Hlo) / K : ℕ) : ℝ) + 1 := by
        have hnat2 : grid (j + 1) ≤ grid j + ((Hmax - Hlo) / K + 1) := by omega
        have hR2 : (grid (j + 1) : ℝ) ≤ (grid j : ℝ) + (((Hmax - Hlo) / K : ℕ) : ℝ) + 1 := by
          have := Nat.cast_le (α := ℝ).mpr hnat2
          push_cast at this
          linarith only [this]
        linarith only [hR2]
      have hdivR : (((Hmax - Hlo) / K : ℕ) : ℝ) ≤ (Hmax - Hlo : ℝ) / (K : ℝ) := by
        rw [le_div_iff₀ (by exact_mod_cast (show 0 < K by omega))]
        have hmul : (Hmax - Hlo) / K * K ≤ Hmax - Hlo := Nat.div_mul_le_self _ _
        have hcast : (((Hmax - Hlo) / K : ℕ) : ℝ) * (K : ℝ) ≤ ((Hmax - Hlo : ℕ) : ℝ) := by exact_mod_cast hmul
        rwa [Nat.cast_sub hHlo_le_Hmax] at hcast
      have hdiff_le : (Hmax : ℝ) - (Hlo : ℝ) ≤ 3 * N ^ θ := by
        have h0 : (0 : ℝ) ≤ (Hlo : ℝ) := Nat.cast_nonneg Hlo
        linarith only [hceil3, h0]
      have hdiv_le : (Hmax - Hlo : ℝ) / (K : ℝ) ≤ (3 / 64) * ϑ * N ^ θ := by
        have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
        calc
          (Hmax - Hlo : ℝ) / (K : ℝ) ≤ (3 * N ^ θ) / (K : ℝ) := div_le_div_of_nonneg_right hdiff_le hKpos.le
          _ ≤ (3 * N ^ θ) / (64 / ϑ) := div_le_div_of_nonneg_left (by positivity) (by positivity) hK_ge
          _ = (3 / 64) * ϑ * N ^ θ := by field_simp [hϑ0.ne']
      have h1_le : (1 : ℝ) ≤ (1 / 64) * ϑ * N ^ θ := by
        have h1 : 64 / ϑ ≤ 128 * Real.log (Real.log N) := by
          have heq : 64 / ϑ = 64 * (1 / ϑ) := by ring
          linarith only [hinv_le_ll, heq]
        have h2 : 64 / ϑ ≤ N ^ θ := by linarith only [h1, hll_Nth, hll_pos]
        have h3 := (div_le_iff₀ hϑ0).mp h2
        linarith only [h3]
      have hN_le_n : (ϑ / 16) * N ^ θ ≤ (ϑ / 16) * (n : ℝ) ^ θ :=
        mul_le_mul_of_nonneg_left hNth_le_nth (by positivity)
      linarith only [hsubR, hdivR, hdiv_le, h1_le, hN_le_n]
    have h1_le_nth : (1 : ℝ) ≤ (ϑ / 16) * (n : ℝ) ^ θ := by
      have h1 : 16 / ϑ ≤ 32 * Real.log (Real.log N) := by
        have heq : 16 / ϑ = 16 * (1 / ϑ) := by ring
        linarith only [hinv_le_ll, heq]
      have h2 : 16 / ϑ ≤ N ^ θ := by linarith only [h1, hll_Nth, hll_pos]
      have h3 := (div_le_iff₀ hϑ0).mp (h2.trans hNth_le_nth)
      linarith only [h3]
    have hgj_le_nth : (grid j : ℝ) ≤ (n : ℝ) ^ θ :=
      (Nat.cast_le.mpr hlo_j).trans (Nat.floor_le hnth_pos.le)
    have hnth_le_gj1 : (n : ℝ) ^ θ - 1 < (grid (j + 1) : ℝ) :=
      lt_of_lt_of_le (Nat.sub_one_lt_floor ((n : ℝ) ^ θ)) (Nat.cast_le.mpr hhi_j)
    have hgj1_ub : (grid (j + 1) : ℝ) ≤ (1 + ϑ / 16) * (n : ℝ) ^ θ := by linarith only [hgj_le_nth, hstep_gap]
    have hgj_lb : (1 - ϑ / 8) * (n : ℝ) ^ θ ≤ (grid j : ℝ) := by linarith only [hnth_le_gj1, hstep_gap, h1_le_nth]
    obtain ⟨hm_lo, hp_lo⟩ := hgood_i j (by omega)
    obtain ⟨hm_hi, hp_hi⟩ := hgood_i (j + 1) (by omega)
    have hSpos : 0 < KcSq.kS n := lt_of_lt_of_le zero_lt_one (KcSpe.kS_ge_one n)
    have hsandwich : ∀ (Rmid Rlo Rhi : ℝ), Rlo ≤ Rmid → Rmid ≤ Rhi →
        |Rlo - (grid j : ℝ) * KcSq.kS n| ≤ (3 * ϑ / 8) * (grid j : ℝ) * KcSq.kS n →
        |Rhi - (grid (j + 1) : ℝ) * KcSq.kS n| ≤ (3 * ϑ / 8) * (grid (j + 1) : ℝ) * KcSq.kS n →
        |Rmid - (n : ℝ) ^ θ * KcSq.kS n| ≤ ϑ * (n : ℝ) ^ θ * KcSq.kS n := by
      intro Rmid Rlo Rhi h1 h2 hloB hhiB
      have hub : Rmid ≤ (1 + ϑ) * (n : ℝ) ^ θ * KcSq.kS n := by
        have ha := (abs_le.mp hhiB).2
        have hb : Rhi ≤ (1 + 3 * ϑ / 8) * (grid (j + 1) : ℝ) * KcSq.kS n := by linarith only [ha]
        have hc : (1 + 3 * ϑ / 8) * (grid (j + 1) : ℝ) ≤ (1 + 3 * ϑ / 8) * ((1 + ϑ / 16) * (n : ℝ) ^ θ) :=
          mul_le_mul_of_nonneg_left hgj1_ub (by linarith only [hϑ0])
        have hd : (1 + 3 * ϑ / 8) * (1 + ϑ / 16) ≤ 1 + ϑ := by nlinarith only [hϑ0, hϑ1]
        have he : (1 + 3 * ϑ / 8) * ((1 + ϑ / 16) * (n : ℝ) ^ θ) ≤ (1 + ϑ) * (n : ℝ) ^ θ := by
          have := mul_le_mul_of_nonneg_right hd hnth_pos.le
          linarith only [this]
        have hf := mul_le_mul_of_nonneg_right (hc.trans he) hSpos.le
        linarith only [h2, hb, hf]
      have hlb : (1 - ϑ) * (n : ℝ) ^ θ * KcSq.kS n ≤ Rmid := by
        have ha := (abs_le.mp hloB).1
        have hb : (1 - 3 * ϑ / 8) * (grid j : ℝ) * KcSq.kS n ≤ Rlo := by linarith only [ha]
        have hc : (1 - 3 * ϑ / 8) * ((1 - ϑ / 8) * (n : ℝ) ^ θ) ≤ (1 - 3 * ϑ / 8) * (grid j : ℝ) :=
          mul_le_mul_of_nonneg_left hgj_lb (by linarith only [hϑ1])
        have hd : 1 - ϑ ≤ (1 - 3 * ϑ / 8) * (1 - ϑ / 8) := by nlinarith only [hϑ0, hϑ1]
        have he : (1 - ϑ) * (n : ℝ) ^ θ ≤ (1 - 3 * ϑ / 8) * ((1 - ϑ / 8) * (n : ℝ) ^ θ) := by
          have := mul_le_mul_of_nonneg_right hd hnth_pos.le
          linarith only [this]
        have hf := mul_le_mul_of_nonneg_right (he.trans hc) hSpos.le
        linarith only [h1, hb, hf]
      rw [abs_le]; constructor <;> linarith only [hub, hlb]
    rcases hdev with hdm | hdp
    · have := hsandwich _ _ _ (kRm_mono hlo_j n) (kRm_mono hhi_j n) hm_lo hm_hi
      linarith only [this, hdm]
    · have := hsandwich _ _ _ (kRp_mono hlo_j n) (kRp_mono hhi_j n) hp_lo hp_hi
      linarith only [this, hdp]
  exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans hBadAll_card

theorem main_theorem : (by
  classical
  exact
    let w := fun p : ℕ => if Nat.Prime p then Real.log (p : ℝ) else 0; let twin := fun p : ℕ => if Nat.Prime p ∧ 2 < p then 1 - 1/((p : ℝ)-1)^2 else 1; let C2 := ∏' p : ℕ, twin p; let S := fun n : ℕ => 2 * C2 * ∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p : ℝ)-1)/((p : ℝ)-2); ∀ θ : ℝ, 1/6 < θ → θ < 1 → ∃ C : ℝ, 0 < C ∧ ∀ (ϑ X : ℝ), 0 < ϑ → ϑ ≤ 1 → 16 ≤ X → (((Finset.Icc 4 (Nat.floor X)).filter (fun n : ℕ => Even n ∧ (|(∑ t ∈ Finset.Icc 1 (Nat.floor ((n : ℝ) ^ θ)), w t * w (n - t)) - (n : ℝ) ^ θ * S n| > ϑ * (n : ℝ) ^ θ * S n ∨ |(∑ t ∈ Finset.Icc 1 (Nat.floor ((n : ℝ) ^ θ)), w t * w (n + t)) - (n : ℝ) ^ θ * S n| > ϑ * (n : ℝ) ^ θ * S n))).card : ℝ) ≤ C * (1 / ϑ ^ 3) * X / Real.log (Real.log X)) := by
  classical
  dsimp only
  intro θ hθ1 hθ2
  obtain ⟨Cdyad, N0, hCdyad, hN0_16, hdyad⟩ := dyadic_bound θ (by linarith only [hθ1]) hθ2
  have hev_X : ∀ᶠ X : ℝ in atTop,
      16 ≤ X ∧
      2 * N0 ≤ Real.sqrt X ∧
      2 * Real.log (Real.log X) ≤ Real.sqrt X ∧
      4 * Real.log 2 ≤ Real.log (Real.log X) := by
    have hsq := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).tendsto_div_nhds_zero
    have hev_ll : ∀ᶠ X : ℝ in atTop, 2 * Real.log (Real.log X) ≤ Real.sqrt X := by
      filter_upwards [hsq.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)),
        Filter.eventually_ge_atTop (16 : ℝ)] with X hX h16
      have hLpos : 0 < Real.log X := Real.log_pos (by linarith only [h16])
      have hll : Real.log (Real.log X) ≤ Real.log X := by linarith only [Real.log_le_sub_one_of_pos hLpos]
      have hsq_pos : 0 < Real.sqrt X := Real.sqrt_pos.mpr (by linarith only [h16])
      rw [← Real.sqrt_eq_rpow] at hX
      have h1 := (div_lt_iff₀ hsq_pos).mp hX
      linarith only [h1, hll]
    filter_upwards [Filter.eventually_ge_atTop (max 16 ((2 * N0) ^ 2)), hev_ll,
      (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop (4 * Real.log 2)] with X hX hll h2l2
    have h16 : 16 ≤ X := le_trans (le_max_left _ _) hX
    have hsqN0 : 2 * N0 ≤ Real.sqrt X := by
      rw [Real.le_sqrt (by linarith only [hN0_16]) (by linarith only [h16])]
      exact le_trans (le_max_right _ _) hX
    exact ⟨h16, hsqN0, hll, h2l2⟩
  obtain ⟨X0, hX0⟩ := eventually_atTop.mp hev_X
  let X_thr : ℝ := max X0 16
  let C : ℝ := max (2 * Cdyad + 2) (Real.log (Real.log X_thr) + 2)
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro ϑ X hϑ0 hϑ1 hX16
  have hllX_pos : 0 < Real.log (Real.log X) := KcSpe.loglog_pos hX16
  have h1ϑ3_ge1 : (1 : ℝ) ≤ 1 / ϑ ^ 3 := (one_le_div (pow_pos hϑ0 3)).mpr (pow_le_one₀ hϑ0.le hϑ1)
  let Target : Finset ℕ := (Finset.Icc 4 (Nat.floor X)).filter (fun n : ℕ => Even n ∧
    (|KcSpe.kRm (Nat.floor ((n : ℝ) ^ θ)) n - (n : ℝ) ^ θ * KcSq.kS n| > ϑ * (n : ℝ) ^ θ * KcSq.kS n ∨
     |KcSpe.kRp (Nat.floor ((n : ℝ) ^ θ)) n - (n : ℝ) ^ θ * KcSq.kS n| > ϑ * (n : ℝ) ^ θ * KcSq.kS n))
  change (Target.card : ℝ) ≤ C * (1 / ϑ ^ 3) * X / Real.log (Real.log X)
  have hTarget_le_X : (Target.card : ℝ) ≤ X := by
    have hnat : Target.card ≤ Nat.floor X := by
      calc Target.card ≤ (Finset.Icc 4 (Nat.floor X)).card := Finset.card_le_card (Finset.filter_subset _ _)
        _ ≤ Nat.floor X := by rw [Nat.card_Icc]; omega
    exact (Nat.cast_le.mpr hnat).trans (Nat.floor_le (by linarith only [hX16]))
  -- Case 1: small X ≤ X_thr
  by_cases hXbig : X_thr ≤ X
  · -- Case 2: tiny ϑ with Real.log (Real.log X) ≤ 1 / ϑ ^ 3
    by_cases hϑ_tiny : Real.log (Real.log X) ≤ 1 / ϑ ^ 3
    · have hC_ge1 : 1 ≤ C := le_trans (by linarith only [hCdyad]) (le_max_left _ _)
      have h1 : 1 ≤ (1 / ϑ ^ 3) / Real.log (Real.log X) := (one_le_div hllX_pos).mpr hϑ_tiny
      have h2 : X ≤ (1 / ϑ ^ 3) * X / Real.log (Real.log X) := by
        have := mul_le_mul_of_nonneg_right h1 (by linarith only [hX16] : 0 ≤ X)
        linarith only [this, show (1 / ϑ ^ 3) / Real.log (Real.log X) * X =
          (1 / ϑ ^ 3) * X / Real.log (Real.log X) by ring]
      have h3 : (1 / ϑ ^ 3) * X / Real.log (Real.log X) ≤ C * (1 / ϑ ^ 3) * X / Real.log (Real.log X) := by
        have : 0 ≤ (1 / ϑ ^ 3) * X / Real.log (Real.log X) := by positivity
        calc _ = 1 * ((1 / ϑ ^ 3) * X / Real.log (Real.log X)) := (one_mul _).symm
          _ ≤ C * ((1 / ϑ ^ 3) * X / Real.log (Real.log X)) := mul_le_mul_of_nonneg_right hC_ge1 this
          _ = C * (1 / ϑ ^ 3) * X / Real.log (Real.log X) := by ring
      exact hTarget_le_X.trans (h2.trans h3)
    · -- Case 3: main dyadic decomposition
      push Not at hϑ_tiny
      obtain ⟨_, hsqN0, h2ll_sq, h2l2⟩ := hX0 X (le_trans (le_max_left _ _) hXbig)
      have hXpos : 0 < X := by linarith only [hX16]
      let L : ℕ := Nat.log 2 (Nat.ceil (Real.log (Real.log X))) + 1
      have h2L_ge : Real.log (Real.log X) ≤ (2 : ℝ) ^ L := by
        have h1 : Nat.ceil (Real.log (Real.log X)) < 2 ^ L := Nat.lt_pow_succ_log_self (by norm_num) _
        exact (Nat.le_ceil _).trans (by exact_mod_cast h1.le)
      have h2L_le : (2 : ℝ) ^ L ≤ 4 * Real.log (Real.log X) := by
        have h1 : 2 ^ (Nat.log 2 (Nat.ceil (Real.log (Real.log X)))) ≤ Nat.ceil (Real.log (Real.log X)) :=
          Nat.pow_log_le_self 2 (Nat.ceil_pos.mpr hllX_pos).ne'
        have h2 : (Nat.ceil (Real.log (Real.log X)) : ℝ) < Real.log (Real.log X) + 1 :=
          Nat.ceil_lt_add_one hllX_pos.le
        have h3 : (2 : ℝ) ^ L = 2 * ((2 ^ (Nat.log 2 (Nat.ceil (Real.log (Real.log X)))) : ℕ) : ℝ) := by
          dsimp [L]; rw [pow_succ]; push_cast; ring
        have h4 : 1 ≤ Real.log (Real.log X) := by linarith only [h2l2, Real.log_two_gt_d9]
        have h5 : ((2 ^ (Nat.log 2 (Nat.ceil (Real.log (Real.log X)))) : ℕ) : ℝ) ≤ (Nat.ceil (Real.log (Real.log X)) : ℝ) := by
          exact_mod_cast h1
        linarith only [h3, h5, h2, h4]
      let Small : Finset ℕ := Finset.Icc 4 (Nat.floor (X / (2 : ℝ) ^ L))
      let Block (k : ℕ) : Finset ℕ :=
        (Finset.Icc (Nat.floor (X / (2 : ℝ) ^ (k + 1)) + 1) (Nat.floor (2 * (X / (2 : ℝ) ^ (k + 1))))).filter
          (fun n : ℕ => Even n ∧
            (|KcSpe.kRm (Nat.floor ((n : ℝ) ^ θ)) n - (n : ℝ) ^ θ * KcSq.kS n| > ϑ * (n : ℝ) ^ θ * KcSq.kS n ∨
             |KcSpe.kRp (Nat.floor ((n : ℝ) ^ θ)) n - (n : ℝ) ^ θ * KcSq.kS n| > ϑ * (n : ℝ) ^ θ * KcSq.kS n))
      have hcover : Target ⊆ Small ∪ (Finset.range L).biUnion Block := by
        intro n hn
        rcases Finset.mem_filter.mp hn with ⟨hnI, hev, hdev⟩
        rcases Finset.mem_Icc.mp hnI with ⟨hn4, hnX⟩
        by_cases hsm : n ≤ Nat.floor (X / (2 : ℝ) ^ L)
        · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨hn4, hsm⟩)
        · push Not at hsm
          have hsub_ex : ∀ m : ℕ, 1 ≤ m → Nat.floor (X / (2 : ℝ) ^ m) < n → n ≤ Nat.floor X →
              ∃ k < m, Nat.floor (X / (2 : ℝ) ^ (k + 1)) + 1 ≤ n ∧
                n ≤ Nat.floor (2 * (X / (2 : ℝ) ^ (k + 1))) := by
            intro m
            induction m with
            | zero => intro h0; omega
            | succ r ih =>
              intro _ hgt hle
              by_cases hr0 : r = 0
              · subst hr0
                refine ⟨0, Nat.zero_lt_one, by omega, ?_⟩
                have heq0 : 2 * (X / (2 : ℝ) ^ (0 + 1)) = X := by ring
                rw [heq0]; exact hle
              · by_cases hmid : n ≤ Nat.floor (X / (2 : ℝ) ^ r)
                · refine ⟨r, Nat.lt_succ_self r, by omega, ?_⟩
                  have heq : 2 * (X / (2 : ℝ) ^ (r + 1)) = X / (2 : ℝ) ^ r := by
                    rw [pow_succ]; field_simp
                  rw [heq]; exact hmid
                · obtain ⟨k, hk, h1, h2⟩ := ih (by omega) (by omega) hle
                  exact ⟨k, by omega, h1, h2⟩
          have hL1 : 1 ≤ L := Nat.succ_le_succ (Nat.zero_le _)
          obtain ⟨k, hkL, h1, h2⟩ := hsub_ex L hL1 hsm hnX
          exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr hkL,
            Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1, h2⟩, hev, hdev⟩⟩)
      have hBlock_bound : ∀ k ∈ Finset.range L,
          ((Block k).card : ℝ) ≤ (2 * Cdyad) * (1 / ϑ ^ 3) * (X / (2 : ℝ) ^ (k + 1)) / Real.log (Real.log X) := by
        intro k hk
        have hkL : k < L := Finset.mem_range.mp hk
        let Nk : ℝ := X / (2 : ℝ) ^ (k + 1)
        have h2k_le : (2 : ℝ) ^ (k + 1) ≤ (2 : ℝ) ^ L := pow_le_pow_right₀ (by norm_num) (by omega)
        have hNk_ge_sq : Real.sqrt X / 2 ≤ Nk := by
          have h1 : X / (2 : ℝ) ^ L ≤ Nk :=
            div_le_div_of_nonneg_left hXpos.le (by positivity) h2k_le
          have h2 : X / (4 * Real.log (Real.log X)) ≤ X / (2 : ℝ) ^ L :=
            div_le_div_of_nonneg_left hXpos.le (by positivity) h2L_le
          have h3 : Real.sqrt X / 2 ≤ X / (4 * Real.log (Real.log X)) := by
            rw [div_le_div_iff₀ (by norm_num) (by positivity)]
            have hsqX : Real.sqrt X * Real.sqrt X = X := Real.mul_self_sqrt hXpos.le
            nlinarith only [h2ll_sq, hsqX, Real.sqrt_nonneg X]
          exact h3.trans (h2.trans h1)
        have hNk_ge_N0 : N0 ≤ Nk := by linarith only [hNk_ge_sq, hsqN0]
        have hNk_ge_sq4 : Real.sqrt X / 2 ≤ Nk := hNk_ge_sq
        have hll_Nk : Real.log (Real.log X) / 2 ≤ Real.log (Real.log Nk) := by
          have hlog_Nk : Real.log X / 2 - Real.log 2 ≤ Real.log Nk := by
            have h1 : Real.log (Real.sqrt X / 2) ≤ Real.log Nk :=
              Real.log_le_log (by positivity) hNk_ge_sq
            rw [Real.log_div (Real.sqrt_pos.mpr hXpos).ne' (by norm_num), Real.log_sqrt hXpos.le] at h1
            linarith only [h1]
          have hlog_Nk_ge : Real.log X / 4 ≤ Real.log Nk := by
            have hlogX_ge : 4 * Real.log 2 ≤ Real.log X := by
              have h1 : 2 * Real.log 2 ≤ Real.log (Real.log X) := by
                linarith only [h2l2, Real.log_pos (by norm_num : (1 : ℝ) < 2)]
              have h2 : Real.log (Real.log X) ≤ Real.log X := by
                linarith only [Real.log_le_sub_one_of_pos (Real.log_pos (by linarith only [hX16]))]
              have h3 : (2 : ℝ) * Real.log 2 ≤ Real.log (Real.log X) := h1
              have h4 : 0 < Real.log 2 := Real.log_pos (by norm_num)
              -- actually exp(2 * log 2) = 4 ≤ log X directly from h2l2!
              have h5 : Real.exp (2 * Real.log 2) ≤ Real.log X :=
                (Real.le_log_iff_exp_le (Real.log_pos (by linarith only [hX16]))).mp h1
              have h6 : Real.exp (2 * Real.log 2) = 4 := by
                rw [show (2 : ℝ) * Real.log 2 = Real.log (2 ^ 2) by rw [Real.log_pow]; push_cast; ring,
                  Real.exp_log (by norm_num)]; norm_num
              have h7 := Real.log_two_lt_d9
              linarith only [h5, h6, h7]
            linarith only [hlog_Nk, hlogX_ge]
          have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith only [hX16])
          have h1 : Real.log (Real.log X / 4) ≤ Real.log (Real.log Nk) :=
            Real.log_le_log (by positivity) hlog_Nk_ge
          rw [Real.log_div hlogX_pos.ne' (by norm_num),
            show Real.log (4 : ℝ) = 2 * Real.log 2 by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num] at h1
          linarith only [h1, h2l2]
        have hϑ_Nk : 1 / ϑ ^ 3 ≤ 2 * Real.log (Real.log Nk) := by linarith only [hϑ_tiny, hll_Nk]
        have hbd := hdyad Nk ϑ hNk_ge_N0 hϑ0 hϑ1 hϑ_Nk
        refine hbd.trans ?_
        have h1 : Cdyad * (1 / ϑ ^ 3) * Nk / Real.log (Real.log Nk) ≤
            Cdyad * (1 / ϑ ^ 3) * Nk / (Real.log (Real.log X) / 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hll_Nk
        refine h1.trans_eq ?_; ring
      have hSmall_bound : (Small.card : ℝ) ≤ (1 / ϑ ^ 3) * X / Real.log (Real.log X) := by
        have hnat : Small.card ≤ Nat.floor (X / (2 : ℝ) ^ L) := by
          dsimp [Small]; rw [Nat.card_Icc]; omega
        have h1 : (Small.card : ℝ) ≤ X / (2 : ℝ) ^ L :=
          (Nat.cast_le.mpr hnat).trans (Nat.floor_le (by positivity))
        have h2 : X / (2 : ℝ) ^ L ≤ X / Real.log (Real.log X) :=
          div_le_div_of_nonneg_left hXpos.le hllX_pos h2L_ge
        have h3 : X / Real.log (Real.log X) ≤ (1 / ϑ ^ 3) * X / Real.log (Real.log X) := by
          have := mul_le_mul_of_nonneg_right h1ϑ3_ge1 (div_nonneg hXpos.le hllX_pos.le)
          linarith only [this, show (1 / ϑ ^ 3) * (X / Real.log (Real.log X)) =
            (1 / ϑ ^ 3) * X / Real.log (Real.log X) by ring]
        exact h1.trans (h2.trans h3)
      have hgeom : (∑ k ∈ Finset.range L, (X / (2 : ℝ) ^ (k + 1))) ≤ X := by
        have h1 : ∀ m : ℕ, (∑ k ∈ Finset.range m, ((1 / 2 : ℝ) ^ (k + 1))) = 1 - (1 / 2 : ℝ) ^ m := by
          intro m
          induction m with
          | zero => simp
          | succ r ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
        have h2 : (∑ k ∈ Finset.range L, (X / (2 : ℝ) ^ (k + 1))) =
            X * ∑ k ∈ Finset.range L, (1 / 2 : ℝ) ^ (k + 1) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k _; rw [one_div_pow]; ring
        rw [h2, h1 L]
        have : 0 ≤ (1 / 2 : ℝ) ^ L := by positivity
        nlinarith only [this, hXpos]
      have hTarget_sum : (Target.card : ℝ) ≤ (Small.card : ℝ) + ∑ k ∈ Finset.range L, ((Block k).card : ℝ) := by
        have hnat : Target.card ≤ Small.card + ∑ k ∈ Finset.range L, (Block k).card :=
          (Finset.card_le_card hcover).trans ((Finset.card_union_le _ _).trans
            (Nat.add_le_add_left Finset.card_biUnion_le _))
        exact_mod_cast hnat
      have hBlocks_tot :
          (∑ k ∈ Finset.range L, ((Block k).card : ℝ)) ≤
          (2 * Cdyad) * (1 / ϑ ^ 3) * X / Real.log (Real.log X) := by
        calc
          _ ≤ ∑ k ∈ Finset.range L,
                ((2 * Cdyad) * (1 / ϑ ^ 3) * (X / (2 : ℝ) ^ (k + 1)) / Real.log (Real.log X)) :=
                Finset.sum_le_sum hBlock_bound
          _ = ((2 * Cdyad) * (1 / ϑ ^ 3) / Real.log (Real.log X)) *
                ∑ k ∈ Finset.range L, (X / (2 : ℝ) ^ (k + 1)) := by
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro k _; ring
          _ ≤ ((2 * Cdyad) * (1 / ϑ ^ 3) / Real.log (Real.log X)) * X :=
                mul_le_mul_of_nonneg_left hgeom (by positivity)
          _ = (2 * Cdyad) * (1 / ϑ ^ 3) * X / Real.log (Real.log X) := by ring
      have hC_ge : 2 * Cdyad + 1 ≤ C := le_trans (by linarith only [hCdyad]) (le_max_left _ _)
      have hcomb : (Target.card : ℝ) ≤ (2 * Cdyad + 1) * (1 / ϑ ^ 3) * X / Real.log (Real.log X) := by
        have heq : (2 * Cdyad + 1) * (1 / ϑ ^ 3) * X / Real.log (Real.log X) =
            (1 / ϑ ^ 3) * X / Real.log (Real.log X) +
            (2 * Cdyad) * (1 / ϑ ^ 3) * X / Real.log (Real.log X) := by ring
        linarith only [hTarget_sum, hSmall_bound, hBlocks_tot, heq]
      refine hcomb.trans ?_
      have hnn : 0 ≤ (1 / ϑ ^ 3) * X / Real.log (Real.log X) := by positivity
      calc
        (2 * Cdyad + 1) * (1 / ϑ ^ 3) * X / Real.log (Real.log X)
            = (2 * Cdyad + 1) * ((1 / ϑ ^ 3) * X / Real.log (Real.log X)) := by ring
        _ ≤ C * ((1 / ϑ ^ 3) * X / Real.log (Real.log X)) := mul_le_mul_of_nonneg_right hC_ge hnn
        _ = C * (1 / ϑ ^ 3) * X / Real.log (Real.log X) := by ring
  · -- Small X < X_thr
    have hXle : X ≤ X_thr := le_of_not_ge hXbig
    have hll_le : Real.log (Real.log X) ≤ Real.log (Real.log X_thr) :=
      Real.log_le_log (Real.log_pos (by linarith only [hX16])) (Real.log_le_log (by linarith only [hX16]) hXle)
    have hC_ge : Real.log (Real.log X_thr) ≤ C := le_trans (by linarith) (le_max_right _ _)
    have hratio : 1 ≤ C / Real.log (Real.log X) := (one_le_div hllX_pos).mpr (hll_le.trans hC_ge)
    have h1 : X ≤ C * (1 / ϑ ^ 3) * X / Real.log (Real.log X) := by
      have ha : X ≤ (C / Real.log (Real.log X)) * X := by
        simpa using mul_le_mul_of_nonneg_right hratio (by linarith only [hX16] : 0 ≤ X)
      have hb : (C / Real.log (Real.log X)) * X ≤ (1 / ϑ ^ 3) * ((C / Real.log (Real.log X)) * X) :=
        le_mul_of_one_le_left (by positivity) h1ϑ3_ge1
      refine (ha.trans hb).trans_eq ?_; ring
    exact hTarget_le_X.trans h1

end KcSpg

theorem Conjectures.Goldbach.KcDeviationSmallPrimeGlobal : (by
  classical
  exact
    let w := fun p : ℕ => if Nat.Prime p then Real.log (p : ℝ) else 0; let twin := fun p : ℕ => if Nat.Prime p ∧ 2 < p then 1 - 1/((p : ℝ)-1)^2 else 1; let C2 := ∏' p : ℕ, twin p; let S := fun n : ℕ => 2 * C2 * ∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p : ℝ)-1)/((p : ℝ)-2); ∀ θ : ℝ, 1/6 < θ → θ < 1 → ∃ C : ℝ, 0 < C ∧ ∀ (ϑ X : ℝ), 0 < ϑ → ϑ ≤ 1 → 16 ≤ X → (((Finset.Icc 4 (Nat.floor X)).filter (fun n : ℕ => Even n ∧ (|(∑ t ∈ Finset.Icc 1 (Nat.floor ((n : ℝ) ^ θ)), w t * w (n - t)) - (n : ℝ) ^ θ * S n| > ϑ * (n : ℝ) ^ θ * S n ∨ |(∑ t ∈ Finset.Icc 1 (Nat.floor ((n : ℝ) ^ θ)), w t * w (n + t)) - (n : ℝ) ^ θ * S n| > ϑ * (n : ℝ) ^ θ * S n))).card : ℝ) ≤ C * (1 / ϑ ^ 3) * X / Real.log (Real.log X)) := by
  exact KcSpg.main_theorem
