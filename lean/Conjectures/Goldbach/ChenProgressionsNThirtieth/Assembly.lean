import Mathlib
import Conjectures.Goldbach.ChenProgressionsNThirtieth.Core
import Conjectures.Goldbach.ChenProgressionsNThirtieth.BjsBridge
import Conjectures.Goldbach.ChenProgressionsNThirtieth.ExceptionalModuli
import Conjectures.Goldbach.ChenProgressionsNThirtieth.PrimeBV
import Conjectures.Goldbach.ChenProgressionsNThirtieth.SwitchBoxes
import Conjectures.Goldbach.ChenProgressionsNThirtieth.SieveDirect
import Conjectures.Goldbach.ChenProgressionsNThirtieth.SieveEval
import Conjectures.Goldbach.ChenProgressionsNThirtieth.CoarseAnalyticBridge

open scoped BigOperators Classical

namespace ChenAssembly

/-- Exceptional moduli `d ≤ N^{1/30}` failing the Chen progression lower bound with constant `c`. -/
noncomputable def badModuli (N : ℕ) (c : ℝ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun d : ℕ => d ^ (30 : ℕ) ≤ N ∧
    ∃ a : ℕ, a < d ∧ Nat.Coprime a d ∧ Nat.Coprime (N - a) d ∧
      (ChenCore.goodCount N d a : ℝ) <
        c * (N : ℝ) / ((d.totient : ℝ) * (Real.log (N : ℝ)) ^ 2))

private lemma prod_floor_le_floor_σBV {N : ℕ} (hN : 1 ≤ N) :
    ⌊(N : ℝ) ^ (1 / 30 : ℝ)⌋₊ * ⌊(N : ℝ) ^ ChenCore.θ⌋₊ ≤ ⌊(N : ℝ) ^ ChenCore.σBV⌋₊ := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  refine Nat.le_floor ?_
  rw [Nat.cast_mul]
  calc (⌊(N : ℝ) ^ (1 / 30 : ℝ)⌋₊ : ℝ) * (⌊(N : ℝ) ^ ChenCore.θ⌋₊ : ℝ)
      ≤ (N : ℝ) ^ (1 / 30 : ℝ) * (N : ℝ) ^ ChenCore.θ :=
        mul_le_mul (Nat.floor_le (by positivity)) (Nat.floor_le (by positivity))
          (Nat.cast_nonneg _) (by positivity)
    _ = (N : ℝ) ^ ((1 / 30 : ℝ) + ChenCore.θ) := (Real.rpow_add hNpos _ _).symm
    _ ≤ (N : ℝ) ^ ChenCore.σBV :=
        Real.rpow_le_rpow_of_exponent_le hN1 (by unfold ChenCore.θ ChenCore.σBV; norm_num)

private lemma rpow_neg_nine_eq_div {x : ℝ} (hx : 0 < x) :
    x ^ (-(9 : ℝ)) = 1 / x ^ (9 : ℕ) := by
  rw [Real.rpow_neg hx.le, one_div, show (9 : ℝ) = ((9 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

private lemma total_rem_sum_bound {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) :
    ∃ C : ℝ, 0 < C ∧ ∃ N_bv : ℕ, 4 ≤ N_bv ∧ ∀ N : ℕ, N_bv ≤ N →
      ∑ d ∈ Finset.Icc 1 ⌊(N : ℝ) ^ (1 / 30 : ℝ)⌋₊,
        (C₁ * SieveDirect.directRemError N d + C₂ * SieveEval.switchRemError N d) ≤
      C * (N : ℝ) / (Real.log (N : ℝ)) ^ 9 := by
  have hσ : ChenCore.σBV < 1 / 2 := by unfold ChenCore.σBV; norm_num
  obtain ⟨C_p, hCp, hBVp⟩ := PrimeBV.max_prime_bv_weighted ChenCore.σBV hσ 4 9 (by norm_num)
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp hBVp
  obtain ⟨C_s, hCs, hBVs⟩ := SwitchBoxes.switch_box_conv_bv_sum ChenCore.σBV hσ 1 9 (by norm_num)
  obtain ⟨N_s, hNs⟩ := Filter.eventually_atTop.mp hBVs
  refine ⟨C₁ * C_p + C₂ * C_s, by positivity, max 4 (max (Nat.ceil X₀) N_s), le_max_left _ _, ?_⟩
  intro N hN
  have hN4 : 4 ≤ N := (le_max_left _ _).trans hN
  have hN_X : X₀ ≤ (N : ℝ) :=
    (Nat.le_ceil X₀).trans (by exact_mod_cast ((le_max_left _ _).trans (le_max_right _ _)).trans hN)
  have hN_s : N_s ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hprod_le : ⌊(N : ℝ) ^ (1 / 30 : ℝ)⌋₊ * ⌊(N : ℝ) ^ ChenCore.θ⌋₊ ≤
      ⌊(N : ℝ) ^ ChenCore.σBV⌋₊ := prod_floor_le_floor_σBV (by omega)
  have hsub : Finset.Icc 1 (⌊(N : ℝ) ^ (1 / 30 : ℝ)⌋₊ * ⌊(N : ℝ) ^ ChenCore.θ⌋₊) ⊆
      Finset.Icc 1 ⌊(N : ℝ) ^ ChenCore.σBV⌋₊ :=
    Finset.Icc_subset_Icc_right hprod_le
  have hdir_sum :
      ∑ d ∈ Finset.Icc 1 ⌊(N : ℝ) ^ (1 / 30 : ℝ)⌋₊, SieveDirect.directRemError N d ≤
        C_p * (N : ℝ) / (Real.log (N : ℝ)) ^ 9 := by
    have hreg := ExceptionalModuli.regroup_modulus_errors_tau
      ⌊(N : ℝ) ^ (1 / 30 : ℝ)⌋₊ ⌊(N : ℝ) ^ ChenCore.θ⌋₊ 3
      (fun m => ChenCore.maxPrimeAPError (N : ℝ) m)
      (fun m => PrimeBV.maxPrimeAPError_nonneg (N : ℝ) m)
    have hmono :
        ∑ m ∈ Finset.Icc 1 (⌊(N : ℝ) ^ (1 / 30 : ℝ)⌋₊ * ⌊(N : ℝ) ^ ChenCore.θ⌋₊),
          ((m.divisors.card : ℝ) ^ 4) * ChenCore.maxPrimeAPError (N : ℝ) m ≤
        ∑ m ∈ Finset.Icc 1 ⌊(N : ℝ) ^ ChenCore.σBV⌋₊,
          ((m.divisors.card : ℝ) ^ 4) * ChenCore.maxPrimeAPError (N : ℝ) m :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ =>
        mul_nonneg (by positivity) (PrimeBV.maxPrimeAPError_nonneg (N : ℝ) m)
    have hbv := hX₀ (N : ℝ) hN_X
    rw [rpow_neg_nine_eq_div hlog_pos, mul_one_div] at hbv
    exact (hreg.trans hmono).trans hbv
  have hsw_sum :
      ∑ d ∈ Finset.Icc 1 ⌊(N : ℝ) ^ (1 / 30 : ℝ)⌋₊, SieveEval.switchRemError N d ≤
        C_s * (N : ℝ) / (Real.log (N : ℝ)) ^ 9 := by
    have hrew :
        ∑ d ∈ Finset.Icc 1 ⌊(N : ℝ) ^ (1 / 30 : ℝ)⌋₊, SieveEval.switchRemError N d =
        ∑ d ∈ Finset.Icc 1 ⌊(N : ℝ) ^ (1 / 30 : ℝ)⌋₊,
          ∑ k ∈ Finset.Icc 1 ⌊(N : ℝ) ^ ChenCore.θ⌋₊,
            ((k.divisors.card : ℝ) ^ 0) * SwitchBoxes.switchBoxErrorSum N (d * k) := by
      unfold SieveEval.switchRemError
      refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun k _ => by simp
    rw [hrew]
    have hreg := ExceptionalModuli.regroup_modulus_errors_tau
      ⌊(N : ℝ) ^ (1 / 30 : ℝ)⌋₊ ⌊(N : ℝ) ^ ChenCore.θ⌋₊ 0
      (fun m => SwitchBoxes.switchBoxErrorSum N m)
      (fun m => SwitchBoxes.switchBoxErrorSum_nonneg N m)
    have hmono :
        ∑ m ∈ Finset.Icc 1 (⌊(N : ℝ) ^ (1 / 30 : ℝ)⌋₊ * ⌊(N : ℝ) ^ ChenCore.θ⌋₊),
          ((m.divisors.card : ℝ) ^ 1) * SwitchBoxes.switchBoxErrorSum N m ≤
        ∑ m ∈ Finset.Icc 1 ⌊(N : ℝ) ^ ChenCore.σBV⌋₊,
          ((m.divisors.card : ℝ) ^ 1) * SwitchBoxes.switchBoxErrorSum N m :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ =>
        mul_nonneg (by positivity) (SwitchBoxes.switchBoxErrorSum_nonneg N m)
    have hbv := hNs N hN_s
    rw [rpow_neg_nine_eq_div hlog_pos, mul_one_div] at hbv
    exact (hreg.trans hmono).trans hbv
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have h1 := mul_le_mul_of_nonneg_left hdir_sum hC₁.le
  have h2 := mul_le_mul_of_nonneg_left hsw_sum hC₂.le
  have hring : C₁ * (C_p * (N : ℝ) / (Real.log (N : ℝ)) ^ 9) +
      C₂ * (C_s * (N : ℝ) / (Real.log (N : ℝ)) ^ 9) =
      (C₁ * C_p + C₂ * C_s) * (N : ℝ) / (Real.log (N : ℝ)) ^ 9 := by ring
  linarith only [h1, h2, hring]

/-- Final Chen 1/30 theorem in arithmetic progressions (Track 4 assembly). -/
theorem chen_progressions_n_thirtieth :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ N₀ : ℕ, 4 ≤ N₀ ∧
      ∀ N : ℕ, N₀ ≤ N → Even N →
        ((badModuli N c).card : ℝ) ≤
          C * Real.rpow (N : ℝ) (1 / 30) / (Real.log (N : ℝ)) ^ 5 := by
  obtain ⟨C₁, hC₁, N₁, hDirect⟩ := SieveDirect.direct_sieve_lower_bound (1 / 200) (by norm_num)
  obtain ⟨C₂, hC₂, N₂, hSwitch⟩ := SieveEval.switched_sieve_upper_bound (1 / 200) (by norm_num)
  obtain ⟨N₃, hNonSq⟩ := SieveDirect.nonSquarefree_rough_small (1 / 200) (by norm_num)
  obtain ⟨C_tot, hCtot, N_bv, hNbv4, hRemSum⟩ := total_rem_sum_bound hC₁ hC₂
  obtain ⟨I_D, hID⟩ : ∃ x : ℝ, x = BjsBridge.realDirectIntegral := ⟨_, rfl⟩
  obtain ⟨I_S, hIS⟩ : ∃ x : ℝ, x = BjsBridge.realSwitchIntegral := ⟨_, rfl⟩
  have hmargin : (41 / 1000 : ℝ) ≤ I_D - I_S := by
    rw [hID, hIS]
    exact CoarseAnalyticBridge.real_margin_ge
  let N_log : ℕ := Nat.ceil (Real.exp 20)
  let N₀ : ℕ := max (max N_bv N_log) (max (max N₁ N₂) N₃)
  refine ⟨1 / 200, C_tot, by norm_num, hCtot, N₀,
    le_trans hNbv4 ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro N hN hEven
  have hN_bv : N_bv ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
  have hN_log : N_log ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
  have hN₁ : N₁ ≤ N := ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hN
  have hN₂ : N₂ ≤ N := ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hN
  have hN₃ : N₃ ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  have hN4 : 4 ≤ N := hNbv4.trans hN_bv
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlog20 : (20 : ℝ) ≤ Real.log (N : ℝ) := by
    have hNe : Real.exp 20 ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hN_log)
    have h := Real.log_le_log (Real.exp_pos 20) hNe
    rwa [Real.log_exp] at h
  have hlog_pos : 0 < Real.log (N : ℝ) := by linarith
  let R : ℕ → ℝ := fun d => C₁ * SieveDirect.directRemError N d + C₂ * SieveEval.switchRemError N d
  let D : Finset ℕ := Finset.Icc 1 ⌊(N : ℝ) ^ (1 / 30 : ℝ)⌋₊
  let B : Finset ℕ := D.filter (fun d : ℕ => (N : ℝ) / ((d : ℝ) * (Real.log (N : ℝ)) ^ 4) < R d)
  have hB_card : (B.card : ℝ) ≤ C_tot * Real.rpow (N : ℝ) (1 / 30) / (Real.log (N : ℝ)) ^ 5 := by
    have hD : ∀ d ∈ D, 0 < (d : ℝ) ∧ (d : ℝ) ≤ Real.rpow (N : ℝ) (1 / 30) := by
      intro d hd
      rcases Finset.mem_Icc.mp hd with ⟨hd1, hdT⟩
      refine ⟨by exact_mod_cast (by omega : 0 < d), ?_⟩
      exact (by exact_mod_cast hdT : (d : ℝ) ≤ (⌊(N : ℝ) ^ (1 / 30 : ℝ)⌋₊ : ℝ)).trans
        (Nat.floor_le (by positivity))
    have hR : ∀ d ∈ D, 0 ≤ R d := fun d _ => by
      dsimp only [R]
      exact (add_nonneg (mul_nonneg hC₁.le (SieveDirect.directRemError_nonneg N d))
        (mul_nonneg hC₂.le (SieveEval.switchRemError_nonneg N d)))
    exact ExceptionalModuli.card_bad_moduli_le D R (Real.rpow (N : ℝ) (1 / 30)) (N : ℝ)
      (Real.log (N : ℝ)) C_tot hD hNpos hlog_pos (Real.rpow_pos_of_pos hNpos _) hR (hRemSum N hN_bv)
  have hsub : badModuli N (1 / 200) ⊆ B := by
    intro d hd
    have hd_mem := Finset.mem_filter.mp hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd_mem.1).1
    obtain ⟨hd30, a, ha, hcop1, hcop2, hbad_lt⟩ := hd_mem.2
    have hdD : d ∈ D := Finset.mem_Icc.mpr ⟨hd1, Nat.le_floor (SieveDirect.d_le_rpow_thirtieth hd30)⟩
    refine Finset.mem_filter.mpr ⟨hdD, ?_⟩
    by_contra hnot
    have hRle : R d ≤ (N : ℝ) / ((d : ℝ) * (Real.log (N : ℝ)) ^ 4) := not_lt.mp hnot
    have hpw := ChenCore.pointwise_chen_weight_ineq hEven hN4 hd1 hd30 ha hcop1 hcop2
    have hdir := hDirect N d a hN₁ hEven hd1 hd30 ha hcop1 hcop2
    have hsw := hSwitch N d a hN₂ hEven hd1 hd30 ha hcop1 hcop2
    have hnsq := hNonSq N d a hN₃ hd1 hd30 ha hcop1 hcop2
    rw [← hID] at hdir
    rw [← hIS] at hsw
    have hms_pos : 0 < ChenCore.mainScale N d := SieveDirect.mainScale_pos (by omega) hd1
    have hring_ms : (I_D - 1 / 200) * ChenCore.mainScale N d -
        (I_S + 1 / 200) * ChenCore.mainScale N d - (1 / 200) * ChenCore.mainScale N d =
        (I_D - I_S - 3 / 200) * ChenCore.mainScale N d := by ring
    have hcoef_ge : (26 / 1000 : ℝ) * ChenCore.mainScale N d ≤
        (I_D - I_S - 3 / 200) * ChenCore.mainScale N d :=
      mul_le_mul_of_nonneg_right (by linarith only [hmargin]) hms_pos.le
    have hring_split : (1 / 50 : ℝ) * ChenCore.mainScale N d +
        (6 / 1000 : ℝ) * ChenCore.mainScale N d = (26 / 1000 : ℝ) * ChenCore.mainScale N d := by ring
    have hgood_ge1 : (1 / 50 : ℝ) * ChenCore.mainScale N d +
        (6 / 1000 : ℝ) * ChenCore.mainScale N d - R d ≤ 2 * (ChenCore.goodCount N d a : ℝ) := by
      dsimp only [R]
      linarith only [hpw, hdir, hsw, hnsq, hring_ms, hcoef_ge, hring_split]
    have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    have hRem_le_ms : (N : ℝ) / ((d : ℝ) * (Real.log (N : ℝ)) ^ 4) ≤
        (6 / 1000 : ℝ) * ChenCore.mainScale N d := by
      have hlogsq : (400 : ℝ) ≤ (Real.log (N : ℝ)) ^ 2 := by nlinarith only [hlog20]
      have hstep1 : (N : ℝ) / ((d : ℝ) * (Real.log (N : ℝ)) ^ 4) ≤
          (1 / 400 : ℝ) * ((N : ℝ) / ((d : ℝ) * (Real.log (N : ℝ)) ^ 2)) := by
        have hrew : (N : ℝ) / ((d : ℝ) * (Real.log (N : ℝ)) ^ 4) =
            ((N : ℝ) / ((d : ℝ) * (Real.log (N : ℝ)) ^ 2)) / (Real.log (N : ℝ)) ^ 2 := by
          field_simp [hdpos.ne', hlog_pos.ne']
        rw [hrew, div_eq_mul_inv, mul_comm _ ((Real.log (N : ℝ)) ^ 2)⁻¹]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [one_div]
        exact inv_anti₀ (by norm_num) hlogsq
      have hms_div := SieveDirect.mainScale_ge_div (by omega : 2 ≤ N) hd1
      have hstep2 : (1 / 400 : ℝ) * ((N : ℝ) / ((d : ℝ) * (Real.log (N : ℝ)) ^ 2)) ≤
          (6 / 1000 : ℝ) * ((1 / 2 : ℝ) * (N : ℝ) / ((d : ℝ) * (Real.log (N : ℝ)) ^ 2)) := by
        have hnn : 0 ≤ (N : ℝ) / ((d : ℝ) * (Real.log (N : ℝ)) ^ 2) := by positivity
        have hrew : (6 / 1000 : ℝ) * ((1 / 2 : ℝ) * (N : ℝ) / ((d : ℝ) * (Real.log (N : ℝ)) ^ 2)) =
            (3 / 1000 : ℝ) * ((N : ℝ) / ((d : ℝ) * (Real.log (N : ℝ)) ^ 2)) := by ring
        rw [hrew]
        exact mul_le_mul_of_nonneg_right (by norm_num) hnn
      exact hstep1.trans (hstep2.trans (mul_le_mul_of_nonneg_left hms_div (by norm_num)))
    have hgood_ge2 : (1 / 50 : ℝ) * ChenCore.mainScale N d ≤ 2 * (ChenCore.goodCount N d a : ℝ) := by
      linarith only [hgood_ge1, hRle, hRem_le_ms]
    have hms_tot : (1 / 2 : ℝ) * (N : ℝ) / ((d.totient : ℝ) * (Real.log (N : ℝ)) ^ 2) ≤
        ChenCore.mainScale N d := by
      unfold ChenCore.mainScale
      have hphi_pos : 0 < (d.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (ChenCore.singularFactor_ge_half N d) hNpos.le)
        (by positivity)
    have hgood_final : (1 / 200 : ℝ) * (N : ℝ) / ((d.totient : ℝ) * (Real.log (N : ℝ)) ^ 2) ≤
        (ChenCore.goodCount N d a : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hms_tot (by norm_num : (0 : ℝ) ≤ 1 / 50)
      have h2 : (1 / 50 : ℝ) * ((1 / 2 : ℝ) * (N : ℝ) / ((d.totient : ℝ) * (Real.log (N : ℝ)) ^ 2)) =
          2 * ((1 / 200 : ℝ) * (N : ℝ) / ((d.totient : ℝ) * (Real.log (N : ℝ)) ^ 2)) := by ring
      linarith only [hgood_ge2, h1, h2]
    linarith only [hbad_lt, hgood_final]
  have hcard : ((badModuli N (1 / 200)).card : ℝ) ≤ (B.card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  exact hcard.trans hB_card

end ChenAssembly
