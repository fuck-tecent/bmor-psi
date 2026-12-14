import Mathlib
import Main
import Conjectures.Goldbach.GrhProgressionError
import Conjectures.Goldbach.Pillai1929Erdos1935TotientValueDistribution.Core

noncomputable section

namespace PillaiErdosTotient

open Finset Filter Real Topology

/-! ### Prime Chebyshev sum in arithmetic progressions p ≡ 1 (mod d) via GRH -/

def thetaAP (X d : ℕ) : ℝ :=
  ∑ p ∈ (Finset.Icc 1 X).filter (fun p => Nat.Prime p ∧ d ∣ (p - 1)), Real.log (p : ℝ)

private lemma mod_eq_one_mod_iff_dvd_pred {p d : ℕ} (hp : 1 ≤ p) (hd : 1 ≤ d) :
    p % d = 1 % d ↔ d ∣ (p - 1) := by
  by_cases hd1 : d = 1
  · subst hd1; simp [Nat.mod_one]
  · have h1mod : 1 % d = 1 := Nat.mod_eq_of_lt (by omega)
    rw [h1mod]
    constructor
    · intro h
      have hdiv := Nat.div_add_mod p d
      have : p - 1 = d * (p / d) := by omega
      exact ⟨p / d, this⟩
    · rintro ⟨k, hk⟩
      have hp_eq : p = 1 + d * k := by omega
      rw [hp_eq, Nat.add_mul_mod_self_left, h1mod]

lemma exists_thetaAP_error :
    ∃ C_θ : ℝ, 0 < C_θ ∧ ∀ d X : ℕ, 1 ≤ d → 3 ≤ X →
      |thetaAP X d - (X : ℝ) / (Nat.totient d : ℝ)| ≤
        C_θ * Real.sqrt (X : ℝ) * (Real.log (2 * (d : ℝ) * (X : ℝ))) ^ 2 := by
  obtain ⟨C_G, hCG, hAP⟩ := Conjectures.Goldbach.GrhProgressionError LFunction_eq_zero_re
  refine ⟨C_G + 4, by linarith, fun d X hd hX => ?_⟩
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have h2dX : (6 : ℝ) ≤ 2 * (d : ℝ) * (X : ℝ) := by
    have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have : (3 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
    nlinarith
  have hlog2dX_ge1 : (1 : ℝ) ≤ Real.log (2 * (d : ℝ) * (X : ℝ)) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have hlogX_le : Real.log (X : ℝ) ≤ Real.log (2 * (d : ℝ) * (X : ℝ)) :=
    Real.log_le_log hXpos (by nlinarith [show (1 : ℝ) ≤ (d : ℝ) by exact_mod_cast hd])
  have hgrh := hAP d 1 X (by omega) (Nat.coprime_one_left d) (by omega)
  -- Relate ψ(X; d, 1) and thetaAP X d
  set S_all := (Finset.range (X + 1)).filter (fun k => k % d = 1 % d)
  set S_p := S_all.filter Nat.Prime
  set S_np := S_all.filter (fun k => ¬Nat.Prime k)
  have hsplit : (∑ k ∈ S_all, ArithmeticFunction.vonMangoldt k) =
      (∑ k ∈ S_p, ArithmeticFunction.vonMangoldt k) +
      (∑ k ∈ S_np, ArithmeticFunction.vonMangoldt k) :=
    (Finset.sum_filter_add_sum_filter_not S_all Nat.Prime _).symm
  have hSp_eq : (∑ k ∈ S_p, ArithmeticFunction.vonMangoldt k) = thetaAP X d := by
    unfold thetaAP
    have hset : S_p = (Finset.Icc 1 X).filter (fun p => Nat.Prime p ∧ d ∣ (p - 1)) := by
      ext p
      simp only [S_p, S_all, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨hpX, hmod⟩, hpr⟩
        exact ⟨⟨hpr.pos, by omega⟩, hpr, (mod_eq_one_mod_iff_dvd_pred hpr.pos hd).mp hmod⟩
      · rintro ⟨⟨hp1, hpX⟩, hpr, hdvd⟩
        exact ⟨⟨by omega, (mod_eq_one_mod_iff_dvd_pred hp1 hd).mpr hdvd⟩, hpr⟩
    rw [hset]
    refine Finset.sum_congr rfl fun p hp => ?_
    exact ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2.1
  -- Non-prime contribution is bounded by ψ(X) - θ(X) ≤ 2 √X + 2 X^(1/3) log X ≤ 4 √X (log (2 d X))^2
  have hnp_nn : 0 ≤ ∑ k ∈ S_np, ArithmeticFunction.vonMangoldt k :=
    Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
  have hnp_le : (∑ k ∈ S_np, ArithmeticFunction.vonMangoldt k) ≤
      4 * Real.sqrt (X : ℝ) * (Real.log (2 * (d : ℝ) * (X : ℝ))) ^ 2 := by
    have hdiff := (Conjectures.Goldbach.ExplicitPsiSubTheta (X : ℝ) (by exact_mod_cast (by omega : 2 ≤ X))).2
    dsimp only at hdiff
    rw [Nat.floor_natCast] at hdiff
    have hpsi_sub_theta : (∑ k ∈ (Finset.Icc 1 X).filter (fun k => ¬Nat.Prime k),
          ArithmeticFunction.vonMangoldt k) =
        (∑ k ∈ Finset.Icc 1 X, ArithmeticFunction.vonMangoldt k) -
          ∑ p ∈ (Finset.Icc 1 X).filter Nat.Prime, Real.log (p : ℝ) := by
      have hsp := (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 X) Nat.Prime
        (fun k => ArithmeticFunction.vonMangoldt k)).symm
      have hp_eq : (∑ p ∈ (Finset.Icc 1 X).filter Nat.Prime, ArithmeticFunction.vonMangoldt p) =
          ∑ p ∈ (Finset.Icc 1 X).filter Nat.Prime, Real.log (p : ℝ) :=
        Finset.sum_congr rfl fun p hp => ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2
      linarith
    have hSnp_sub : (∑ k ∈ S_np, ArithmeticFunction.vonMangoldt k) ≤
        ∑ k ∈ (Finset.Icc 1 X).filter (fun k => ¬Nat.Prime k), ArithmeticFunction.vonMangoldt k := by
      have hsub : S_np.erase 0 ⊆ (Finset.Icc 1 X).filter (fun k => ¬Nat.Prime k) := by
        intro k hk
        have hke := Finset.mem_erase.mp hk
        have hkf := Finset.mem_filter.mp hke.2
        have hka := Finset.mem_filter.mp hkf.1
        have hkr := Finset.mem_range.mp hka.1
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hkf.2⟩
      have her : (∑ k ∈ S_np, ArithmeticFunction.vonMangoldt k) =
          ∑ k ∈ S_np.erase 0, ArithmeticFunction.vonMangoldt k := by
        by_cases h0 : 0 ∈ S_np
        · rw [← Finset.add_sum_erase S_np _ h0, ArithmeticFunction.map_zero, zero_add]
        · rw [Finset.erase_eq_of_notMem h0]
      rw [her]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg
    have hcbrt_le_sqrt : (X : ℝ) ^ (1 / 3 : ℝ) ≤ Real.sqrt (X : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ X)) (by norm_num)
    have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
    have hlog4 : Real.log 4 ≤ 2 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have h2 : Real.exp (2 : ℝ) = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h2]; nlinarith [Real.exp_one_gt_d9]
    have hterm1 : Real.log 4 * Real.sqrt (X : ℝ) ≤ 2 * Real.sqrt (X : ℝ) * (Real.log (2 * (d : ℝ) * (X : ℝ))) ^ 2 := by
      have hsq : 1 ≤ (Real.log (2 * (d : ℝ) * (X : ℝ))) ^ 2 := by nlinarith
      nlinarith [Real.sqrt_nonneg (X : ℝ)]
    have hterm2 : 2 * (X : ℝ) ^ (1 / 3 : ℝ) * Real.log (X : ℝ) ≤
        2 * Real.sqrt (X : ℝ) * (Real.log (2 * (d : ℝ) * (X : ℝ))) ^ 2 := by
      have hlog_sq : Real.log (X : ℝ) ≤ (Real.log (2 * (d : ℝ) * (X : ℝ))) ^ 2 := by nlinarith
      have h1 : (X : ℝ) ^ (1 / 3 : ℝ) * Real.log (X : ℝ) ≤
          Real.sqrt (X : ℝ) * (Real.log (2 * (d : ℝ) * (X : ℝ))) ^ 2 :=
        mul_le_mul hcbrt_le_sqrt hlog_sq hlogX_nn (Real.sqrt_nonneg _)
      linarith
    linarith [hSnp_sub, hpsi_sub_theta, hdiff, hterm1, hterm2]
  have htri : |thetaAP X d - (X : ℝ) / (Nat.totient d : ℝ)| ≤
      |(∑ k ∈ S_all, ArithmeticFunction.vonMangoldt k) - (X : ℝ) / (Nat.totient d : ℝ)| +
      |∑ k ∈ S_np, ArithmeticFunction.vonMangoldt k| := by
    have heq : thetaAP X d - (X : ℝ) / (Nat.totient d : ℝ) =
        ((∑ k ∈ S_all, ArithmeticFunction.vonMangoldt k) - (X : ℝ) / (Nat.totient d : ℝ)) -
        (∑ k ∈ S_np, ArithmeticFunction.vonMangoldt k) := by
      linarith [hsplit, hSp_eq]
    rw [heq]
    exact abs_sub _ _
  rw [abs_of_nonneg hnp_nn] at htri
  have hfinal : C_G * Real.sqrt (X : ℝ) * (Real.log (2 * (d : ℝ) * (X : ℝ))) ^ 2 +
      4 * Real.sqrt (X : ℝ) * (Real.log (2 * (d : ℝ) * (X : ℝ))) ^ 2 =
      (C_G + 4) * Real.sqrt (X : ℝ) * (Real.log (2 * (d : ℝ) * (X : ℝ))) ^ 2 := by ring
  linarith [htri, hgrh, hnp_le, hfinal]

/-! ### Growth helper: (log X)^k / X^α → 0 -/

lemma exists_log_pow_le_rpow {α : ℝ} (hα : 0 < α) (k : ℕ) (A : ℝ) :
    ∃ X0 : ℕ, 16 ≤ X0 ∧ ∀ X : ℕ, X0 ≤ X →
      A * (Real.log (X : ℝ)) ^ k ≤ (X : ℝ) ^ α := by
  have htend : Tendsto (fun x : ℝ => (Real.log x) ^ k / x ^ α) atTop (𝓝 0) := by
    have h0 := (isLittleO_log_rpow_rpow_atTop (k : ℝ) hα).tendsto_div_nhds_zero
    refine h0.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    rw [Real.rpow_natCast]
  have hpos : (0 : ℝ) < 1 / (max A 1) := by positivity
  have hev := htend.eventually (Iio_mem_nhds hpos)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨R, hR⟩ := hev
  refine ⟨max 16 ⌈R⌉₊, le_max_left _ _, fun X hX => ?_⟩
  have hXR : R ≤ (X : ℝ) := (Nat.le_ceil R).trans (by exact_mod_cast (le_trans (le_max_right 16 _) hX))
  have hlt := hR (X : ℝ) hXR
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hXp : (0 : ℝ) < (X : ℝ) ^ α := Real.rpow_pos_of_pos hXpos α
  have hA1 : 0 < max A 1 := by positivity
  have h1 : (Real.log (X : ℝ)) ^ k < (X : ℝ) ^ α / max A 1 := by
    have := (div_lt_iff₀ hXp).mp hlt
    linarith [show (1 / max A 1) * (X : ℝ) ^ α = (X : ℝ) ^ α / max A 1 by ring]
  have h2 : max A 1 * (Real.log (X : ℝ)) ^ k ≤ (X : ℝ) ^ α := by
    have := (lt_div_iff₀ hA1).mp h1
    linarith
  have hlog_nn : 0 ≤ (Real.log (X : ℝ)) ^ k :=
    pow_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))) k
  have hAle : A ≤ max A 1 := le_max_left A 1
  nlinarith

/-! ### Lower bound of Pillai–Erdős: V(X) ≥ X / (log X)^(1 + ε) -/

lemma lower_bound_totient_values (ε : ℝ) (hε : 0 < ε) :
    letI := Classical.propDecidable
    ∃ X0 : ℕ, 3 ≤ X0 ∧ ∀ X : ℕ, X0 ≤ X →
      ((X : ℝ) / ((Real.log (X : ℝ)) ^ (1 + ε))) ≤
        (((Finset.Icc 1 X).filter (fun m : ℕ => ∃ n : ℕ, 1 ≤ n ∧ Nat.totient n = m)).card : ℝ) := by
  classical
  obtain ⟨C_θ, hCθ, hθ⟩ := exists_thetaAP_error
  obtain ⟨X1, hX1, hgrow⟩ := exists_log_pow_le_rpow (α := (1 / 2 : ℝ)) (by norm_num) 2 (8 * C_θ)
  let R2 : ℝ := Real.exp ((2 : ℝ) ^ (1 / ε))
  let X0 : ℕ := max X1 (max 16 (⌈R2⌉₊ + 1))
  refine ⟨X0, by dsimp [X0]; omega, fun X hX => ?_⟩
  have hX16 : 16 ≤ X := le_trans (le_trans (le_max_left 16 _) (le_max_right X1 _)) hX
  have hXX1 : X1 ≤ X := le_trans (le_max_left X1 _) hX
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hXge2 : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 2 ≤ X)
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hlog2X : Real.log (2 * (X : ℝ)) ≤ 2 * Real.log (X : ℝ) := by
    have h1 : 2 * (X : ℝ) ≤ (X : ℝ) ^ 2 := by nlinarith
    have h2 := Real.log_le_log (by linarith) h1
    rw [Real.log_pow] at h2
    simpa using h2
  have herr : C_θ * Real.sqrt (X : ℝ) * (Real.log (2 * (X : ℝ))) ^ 2 ≤ (X : ℝ) / 2 := by
    have hg := hgrow X hXX1
    have hsq : (Real.log (2 * (X : ℝ))) ^ 2 ≤ 4 * (Real.log (X : ℝ)) ^ 2 := by
      have h0 : 0 ≤ Real.log (2 * (X : ℝ)) := Real.log_nonneg (by linarith)
      nlinarith
    have hmul : C_θ * Real.sqrt (X : ℝ) * (Real.log (2 * (X : ℝ))) ^ 2 ≤
        (1 / 2 : ℝ) * Real.sqrt (X : ℝ) * (8 * C_θ * (Real.log (X : ℝ)) ^ 2) := by
      have h1 : C_θ * (Real.log (2 * (X : ℝ))) ^ 2 ≤
          (1 / 2 : ℝ) * (8 * C_θ * (Real.log (X : ℝ)) ^ 2) := by
        have heq : (1 / 2 : ℝ) * (8 * C_θ * (Real.log (X : ℝ)) ^ 2) = C_θ * (4 * (Real.log (X : ℝ)) ^ 2) := by ring
        rw [heq]; exact mul_le_mul_of_nonneg_left hsq hCθ.le
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg (X : ℝ))
      linarith
    have hrt : Real.sqrt (X : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ) = (X : ℝ) := by
      rw [← Real.sqrt_eq_rpow, Real.mul_self_sqrt hXpos.le]
    have h2 := mul_le_mul_of_nonneg_left hg (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) * Real.sqrt (X : ℝ))
    linarith [hmul, h2, hrt]
  have hθ1 := hθ 1 X le_rfl (by omega)
  simp only [Nat.cast_one, mul_one, Nat.totient_one, div_one] at hθ1
  have hθ_ge : (X : ℝ) / 2 ≤ thetaAP X 1 := by
    have := (abs_sub_le_iff.mp hθ1).2
    linarith
  -- Upper bound thetaAP X 1 ≤ (count of primes in [1, X]) * log X
  set P := (Finset.Icc 1 X).filter Nat.Prime
  have hθ_le : thetaAP X 1 ≤ (P.card : ℝ) * Real.log (X : ℝ) := by
    unfold thetaAP
    have hset : (Finset.Icc 1 X).filter (fun p => Nat.Prime p ∧ 1 ∣ (p - 1)) = P := by
      ext p; simp [P]
    rw [hset]
    calc (∑ p ∈ P, Real.log (p : ℝ))
        ≤ ∑ _p ∈ P, Real.log (X : ℝ) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hpf := Finset.mem_filter.mp hp
          exact Real.log_le_log (by exact_mod_cast hpf.2.pos) (by exact_mod_cast (Finset.mem_Icc.mp hpf.1).2)
      _ = (P.card : ℝ) * Real.log (X : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
  -- Embed P into totient values via p ↦ p - 1
  set V := (Finset.Icc 1 X).filter (fun m : ℕ => ∃ n : ℕ, 1 ≤ n ∧ Nat.totient n = m)
  have hPV : P.card ≤ V.card := by
    have himg : P.image (fun p => p - 1) ⊆ V := by
      intro m hm
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hm
      have hpf := Finset.mem_filter.mp hp
      have hpIcc := Finset.mem_Icc.mp hpf.1
      have hp2 : 2 ≤ p := hpf.2.two_le
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
        ⟨p, hpf.2.pos, Nat.totient_prime hpf.2⟩⟩
    have hinj : Set.InjOn (fun p : ℕ => p - 1) (P : Set ℕ) := by
      intro a ha b hb hab
      dsimp only at hab
      have ha2 : 2 ≤ a := (Finset.mem_filter.mp ha).2.two_le
      have hb2 : 2 ≤ b := (Finset.mem_filter.mp hb).2.two_le
      omega
    rw [← Finset.card_image_of_injOn hinj]
    exact Finset.card_le_card himg
  have hPV_R : (P.card : ℝ) ≤ (V.card : ℝ) := by exact_mod_cast hPV
  have hP_ge : (X : ℝ) / (2 * Real.log (X : ℝ)) ≤ (P.card : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    linarith [hθ_ge, hθ_le]
  -- Finally show (log X)^ε ≥ 2 so X / (log X)^(1 + ε) ≤ X / (2 log X)
  have hlog_eps : (2 : ℝ) ≤ (Real.log (X : ℝ)) ^ ε := by
    have hXR2 : R2 ≤ (X : ℝ) := by
      have h1 : ⌈R2⌉₊ ≤ X :=
        le_trans (Nat.le_succ _) (le_trans (le_max_right 16 (⌈R2⌉₊ + 1)) (le_trans (le_max_right X1 _) hX))
      exact (Nat.le_ceil R2).trans (by exact_mod_cast h1)
    have hlog_ge : (2 : ℝ) ^ (1 / ε) ≤ Real.log (X : ℝ) := by
      have h := Real.log_le_log (Real.exp_pos _) hXR2
      rwa [Real.log_exp] at h
    have hpow := Real.rpow_le_rpow (by positivity) hlog_ge hε.le
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), one_div_mul_cancel hε.ne', Real.rpow_one] at hpow
    exact hpow
  have hden_le : 2 * Real.log (X : ℝ) ≤ (Real.log (X : ℝ)) ^ (1 + ε) := by
    rw [Real.rpow_add hlogX_pos, Real.rpow_one]
    nlinarith
  have hfrac_le : (X : ℝ) / (Real.log (X : ℝ)) ^ (1 + ε) ≤ (X : ℝ) / (2 * Real.log (X : ℝ)) :=
    div_le_div_of_nonneg_left hXpos.le (by positivity) hden_le
  exact hfrac_le.trans (hP_ge.trans hPV_R)

/-! ### Turán variance inequality for ω_Z(p - 1) over primes p ≤ X -/

private lemma turan_shifted_prime_variance_core (X Z : ℕ) (E : ℝ) (hE_nn : 0 ≤ E) (hZ1 : 1 ≤ Z)
    (hθ_unif : ∀ d : ℕ, 1 ≤ d → d ≤ Z * Z →
      |thetaAP X d - (X : ℝ) / (Nat.totient d : ℝ)| ≤ E) :
    let PX := (Finset.Icc 1 X).filter Nat.Prime
    let PZ := (Finset.Icc 2 Z).filter Nat.Prime
    let MZ := ∑ q ∈ PZ, (1 : ℝ) / ((q : ℝ) - 1)
    let wZ : ℕ → ℝ := fun p => ((PZ.filter (fun q => q ∣ (p - 1))).card : ℝ)
    (∑ p ∈ PX, Real.log (p : ℝ) * (wZ p - MZ) ^ 2) ≤
      (X : ℝ) * MZ + ((Z : ℝ) ^ 2 + (1 + 2 * MZ) * (Z : ℝ) + MZ ^ 2) * E := by
  classical
  intro PX PZ MZ wZ
  have hXnn : (0 : ℝ) ≤ (X : ℝ) := Nat.cast_nonneg X
  have hMZ_nn : 0 ≤ MZ := Finset.sum_nonneg fun q hq => by
    have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hq).2.two_le
    exact div_nonneg zero_le_one (by linarith)
  have hwZ_eq : ∀ p : ℕ, wZ p = ∑ q ∈ PZ, if q ∣ (p - 1) then (1 : ℝ) else 0 := by
    intro p; simp [wZ, Finset.sum_boole]
  have hmom0 : thetaAP X 1 ≤ (X : ℝ) + E := by
    have h := hθ_unif 1 le_rfl (by nlinarith)
    simp only [Nat.totient_one, Nat.cast_one, div_one] at h
    linarith only [(abs_sub_le_iff.mp h).1]
  have hmom0_eq : (∑ p ∈ PX, Real.log (p : ℝ)) = thetaAP X 1 := by
    unfold thetaAP
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext p; simp [PX]
  have hmom1_eq : (∑ p ∈ PX, Real.log (p : ℝ) * wZ p) = ∑ q ∈ PZ, thetaAP X q := by
    calc (∑ p ∈ PX, Real.log (p : ℝ) * wZ p)
        = ∑ p ∈ PX, ∑ q ∈ PZ, if q ∣ (p - 1) then Real.log (p : ℝ) else 0 := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [hwZ_eq p, Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ => by split_ifs <;> ring
      _ = ∑ q ∈ PZ, ∑ p ∈ PX, if q ∣ (p - 1) then Real.log (p : ℝ) else 0 := Finset.sum_comm
      _ = ∑ q ∈ PZ, thetaAP X q := by
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [← Finset.sum_filter]
          unfold thetaAP
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext p; simp [PX, and_assoc]
  have hPZ_card : PZ.card ≤ Z :=
    (Finset.card_filter_le _ _).trans (by rw [Nat.card_Icc]; omega)
  have hmom1_err : |(∑ q ∈ PZ, thetaAP X q) - (X : ℝ) * MZ| ≤ (Z : ℝ) * E := by
    have hMZ_mul : (X : ℝ) * MZ = ∑ q ∈ PZ, (X : ℝ) / (Nat.totient q : ℝ) := by
      dsimp [MZ]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q hq => ?_
      have hqp := (Finset.mem_filter.mp hq).2
      rw [Nat.totient_prime hqp, Nat.cast_sub hqp.pos, Nat.cast_one]
      ring
    rw [hMZ_mul, ← Finset.sum_sub_distrib]
    calc |∑ q ∈ PZ, (thetaAP X q - (X : ℝ) / (Nat.totient q : ℝ))|
        ≤ ∑ q ∈ PZ, |thetaAP X q - (X : ℝ) / (Nat.totient q : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _q ∈ PZ, E := by
          refine Finset.sum_le_sum fun q hq => ?_
          have hqI := Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1
          exact hθ_unif q (by omega) (by nlinarith)
      _ = (PZ.card : ℝ) * E := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Z : ℝ) * E := mul_le_mul_of_nonneg_right (by exact_mod_cast hPZ_card) hE_nn
  have hmom2_eq : (∑ p ∈ PX, Real.log (p : ℝ) * (wZ p) ^ 2) =
      (∑ q ∈ PZ, thetaAP X q) + ∑ q1 ∈ PZ, ∑ q2 ∈ PZ.erase q1, thetaAP X (q1 * q2) := by
    have hsq : ∀ p : ℕ, (wZ p) ^ 2 =
        (∑ q ∈ PZ, if q ∣ (p - 1) then (1 : ℝ) else 0) +
        ∑ q1 ∈ PZ, ∑ q2 ∈ PZ.erase q1, if (q1 * q2) ∣ (p - 1) then (1 : ℝ) else 0 := by
      intro p
      rw [hwZ_eq p, sq, Finset.sum_mul_sum]
      have hsplit : ∀ q1 ∈ PZ,
          (∑ q2 ∈ PZ, (if q1 ∣ (p - 1) then (1 : ℝ) else 0) * (if q2 ∣ (p - 1) then (1 : ℝ) else 0)) =
          (if q1 ∣ (p - 1) then (1 : ℝ) else 0) +
          ∑ q2 ∈ PZ.erase q1, if (q1 * q2) ∣ (p - 1) then (1 : ℝ) else 0 := by
        intro q1 hq1
        rw [← Finset.add_sum_erase PZ _ hq1]
        congr 1
        · split_ifs <;> norm_num
        · refine Finset.sum_congr rfl fun q2 hq2 => ?_
          have hne : q2 ≠ q1 := (Finset.mem_erase.mp hq2).1
          have hp1 := (Finset.mem_filter.mp hq1).2
          have hp2 := (Finset.mem_filter.mp (Finset.mem_erase.mp hq2).2).2
          have hcop : Nat.Coprime q1 q2 := (Nat.coprime_primes hp1 hp2).mpr hne.symm
          by_cases h1 : q1 ∣ (p - 1) <;> by_cases h2 : q2 ∣ (p - 1)
          · have hm : (q1 * q2) ∣ (p - 1) := hcop.mul_dvd_of_dvd_of_dvd h1 h2
            simp [h1, h2, hm]
          · have hm : ¬(q1 * q2) ∣ (p - 1) := fun h => h2 (dvd_trans (dvd_mul_left q2 q1) h)
            simp [h1, h2, hm]
          · have hm : ¬(q1 * q2) ∣ (p - 1) := fun h => h1 (dvd_trans (dvd_mul_right q1 q2) h)
            simp [h1, h2, hm]
          · have hm : ¬(q1 * q2) ∣ (p - 1) := fun h => h1 (dvd_trans (dvd_mul_right q1 q2) h)
            simp [h1, h2, hm]
      rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    have hdouble : (∑ p ∈ PX, ∑ q1 ∈ PZ, ∑ q2 ∈ PZ.erase q1,
          if (q1 * q2) ∣ (p - 1) then Real.log (p : ℝ) else 0) =
        ∑ q1 ∈ PZ, ∑ q2 ∈ PZ.erase q1, thetaAP X (q1 * q2) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q1 _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q2 _ => ?_
      rw [← Finset.sum_filter]
      unfold thetaAP
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext p; simp [PX, and_assoc]
    calc (∑ p ∈ PX, Real.log (p : ℝ) * (wZ p) ^ 2)
        = (∑ p ∈ PX, Real.log (p : ℝ) * wZ p) +
          ∑ p ∈ PX, ∑ q1 ∈ PZ, ∑ q2 ∈ PZ.erase q1,
            if (q1 * q2) ∣ (p - 1) then Real.log (p : ℝ) else 0 := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [hsq p, mul_add, ← hwZ_eq p]
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun q1 _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun q2 _ => by split_ifs <;> ring
      _ = (∑ q ∈ PZ, thetaAP X q) + ∑ q1 ∈ PZ, ∑ q2 ∈ PZ.erase q1, thetaAP X (q1 * q2) := by
          rw [hmom1_eq, hdouble]
  have hmom2_offdiag : (∑ q1 ∈ PZ, ∑ q2 ∈ PZ.erase q1, thetaAP X (q1 * q2)) ≤
      (X : ℝ) * MZ ^ 2 + (Z : ℝ) ^ 2 * E := by
    have h1 : (∑ q1 ∈ PZ, ∑ q2 ∈ PZ.erase q1, thetaAP X (q1 * q2)) ≤
        ∑ q1 ∈ PZ, ∑ q2 ∈ PZ.erase q1, ((X : ℝ) / (((q1 : ℝ) - 1) * ((q2 : ℝ) - 1)) + E) := by
      refine Finset.sum_le_sum fun q1 hq1 => Finset.sum_le_sum fun q2 hq2 => ?_
      have hne : q2 ≠ q1 := (Finset.mem_erase.mp hq2).1
      have hq1f := Finset.mem_filter.mp hq1
      have hq2f := Finset.mem_filter.mp (Finset.mem_erase.mp hq2).2
      have hp1 := hq1f.2
      have hp2 := hq2f.2
      have hq1I := Finset.mem_Icc.mp hq1f.1
      have hq2I := Finset.mem_Icc.mp hq2f.1
      have hcop : Nat.Coprime q1 q2 := (Nat.coprime_primes hp1 hp2).mpr hne.symm
      have hphi : (Nat.totient (q1 * q2) : ℝ) = ((q1 : ℝ) - 1) * ((q2 : ℝ) - 1) := by
        rw [Nat.totient_mul hcop, Nat.totient_prime hp1, Nat.totient_prime hp2,
          Nat.cast_mul, Nat.cast_sub hp1.pos, Nat.cast_sub hp2.pos, Nat.cast_one]
      have hb := hθ_unif (q1 * q2) (Nat.mul_pos hp1.pos hp2.pos) (Nat.mul_le_mul hq1I.2 hq2I.2)
      rw [hphi] at hb
      linarith only [(abs_sub_le_iff.mp hb).1]
    have h2 : (∑ q1 ∈ PZ, ∑ q2 ∈ PZ.erase q1, (X : ℝ) / (((q1 : ℝ) - 1) * ((q2 : ℝ) - 1))) ≤
        (X : ℝ) * MZ ^ 2 := by
      have hsq : (X : ℝ) * MZ ^ 2 =
          ∑ q1 ∈ PZ, ∑ q2 ∈ PZ, (X : ℝ) / (((q1 : ℝ) - 1) * ((q2 : ℝ) - 1)) := by
        dsimp [MZ]
        rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q1 hq1 => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q2 hq2 => ?_
        have hq1p : (2 : ℝ) ≤ (q1 : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hq1).2.two_le
        have hq2p : (2 : ℝ) ≤ (q2 : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hq2).2.two_le
        field_simp [(show (q1 : ℝ) - 1 ≠ 0 by linarith), (show (q2 : ℝ) - 1 ≠ 0 by linarith)]
      rw [hsq]
      refine Finset.sum_le_sum fun q1 hq1 => Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.erase_subset q1 PZ) fun q2 hq2 _ => by
          have hq1p : (2 : ℝ) ≤ (q1 : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hq1).2.two_le
          have hq2p : (2 : ℝ) ≤ (q2 : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hq2).2.two_le
          exact div_nonneg hXnn (by nlinarith)
    have h3 : (∑ q1 ∈ PZ, ∑ _q2 ∈ PZ.erase q1, E) ≤ (Z : ℝ) ^ 2 * E := by
      have hcR : (PZ.card : ℝ) ≤ (Z : ℝ) := by exact_mod_cast hPZ_card
      have hle : (∑ q1 ∈ PZ, ∑ _q2 ∈ PZ.erase q1, E) ≤ ∑ _q1 ∈ PZ, (Z : ℝ) * E := by
        refine Finset.sum_le_sum fun q1 _ => ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        have he : ((PZ.erase q1).card : ℝ) ≤ (Z : ℝ) := by
          exact_mod_cast ((Finset.card_erase_le).trans hPZ_card)
        exact mul_le_mul_of_nonneg_right he hE_nn
      rw [Finset.sum_const, nsmul_eq_mul] at hle
      have hZnn : (0 : ℝ) ≤ (Z : ℝ) := Nat.cast_nonneg Z
      have hmul : (PZ.card : ℝ) * ((Z : ℝ) * E) ≤ (Z : ℝ) * ((Z : ℝ) * E) :=
        mul_le_mul_of_nonneg_right hcR (mul_nonneg hZnn hE_nn)
      have heq : (Z : ℝ) * ((Z : ℝ) * E) = (Z : ℝ) ^ 2 * E := by ring
      linarith only [hle, hmul, heq]
    have hsplit : (∑ q1 ∈ PZ, ∑ q2 ∈ PZ.erase q1, ((X : ℝ) / (((q1 : ℝ) - 1) * ((q2 : ℝ) - 1)) + E)) =
        (∑ q1 ∈ PZ, ∑ q2 ∈ PZ.erase q1, (X : ℝ) / (((q1 : ℝ) - 1) * ((q2 : ℝ) - 1))) +
        (∑ q1 ∈ PZ, ∑ _q2 ∈ PZ.erase q1, E) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q1 _ => Finset.sum_add_distrib
    calc (∑ q1 ∈ PZ, ∑ q2 ∈ PZ.erase q1, thetaAP X (q1 * q2))
        ≤ ∑ q1 ∈ PZ, ∑ q2 ∈ PZ.erase q1, ((X : ℝ) / (((q1 : ℝ) - 1) * ((q2 : ℝ) - 1)) + E) := h1
      _ = (∑ q1 ∈ PZ, ∑ q2 ∈ PZ.erase q1, (X : ℝ) / (((q1 : ℝ) - 1) * ((q2 : ℝ) - 1))) +
          (∑ q1 ∈ PZ, ∑ _q2 ∈ PZ.erase q1, E) := hsplit
      _ ≤ (X : ℝ) * MZ ^ 2 + (Z : ℝ) ^ 2 * E := add_le_add h2 h3
  have hexpand : (∑ p ∈ PX, Real.log (p : ℝ) * (wZ p - MZ) ^ 2) =
      (∑ p ∈ PX, Real.log (p : ℝ) * (wZ p) ^ 2) -
      2 * MZ * (∑ p ∈ PX, Real.log (p : ℝ) * wZ p) +
      MZ ^ 2 * (∑ p ∈ PX, Real.log (p : ℝ)) := by
    rw [Finset.mul_sum (s := PX), Finset.mul_sum (s := PX),
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => by ring
  have hm1_up : (∑ q ∈ PZ, thetaAP X q) ≤ (X : ℝ) * MZ + (Z : ℝ) * E := by
    linarith only [(abs_sub_le_iff.mp hmom1_err).1]
  have hm1_lo : (X : ℝ) * MZ - (Z : ℝ) * E ≤ (∑ q ∈ PZ, thetaAP X q) := by
    linarith only [(abs_sub_le_iff.mp hmom1_err).2]
  have h1 : MZ ^ 2 * thetaAP X 1 ≤ MZ ^ 2 * ((X : ℝ) + E) :=
    mul_le_mul_of_nonneg_left hmom0 (sq_nonneg MZ)
  have h2 : 2 * MZ * ((X : ℝ) * MZ - (Z : ℝ) * E) ≤ 2 * MZ * (∑ q ∈ PZ, thetaAP X q) :=
    mul_le_mul_of_nonneg_left hm1_lo (by linarith only [hMZ_nn])
  rw [hexpand, hmom2_eq, hmom1_eq, hmom0_eq]
  nlinarith only [hmom2_offdiag, hm1_up, h1, h2]

lemma card_bad_shifted_primes_le :
    ∃ X0 : ℕ, 16 ≤ X0 ∧ ∀ X : ℕ, X0 ≤ X →
      ((((Finset.Ioc (Nat.sqrt X) X).filter (fun p =>
          Nat.Prime p ∧ (bigOmega (p - 1) : ℝ) ≤ (1 / 3 : ℝ) * Real.log (Real.log (X : ℝ)))).card : ℝ)) ≤
        24 * (X : ℝ) / (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ))) := by
  classical
  obtain ⟨C_θ, hCθ, hθ⟩ := exists_thetaAP_error
  obtain ⟨C_L, hCL, hML⟩ := exists_mertens_recip_lower
  obtain ⟨C_M, hCM, hMU⟩ := exists_mertens_recip_upper
  -- Growth threshold so that error term in Turan variance ≤ X
  obtain ⟨X1, hX1, hgrow1⟩ := exists_log_pow_le_rpow (α := (3 / 10 : ℝ)) (by norm_num) 4
    (100 * C_θ * (C_M + 10) ^ 2 + 100 * C_θ)
  -- Threshold so that Z = ⌊X^(1/10)⌋ ≥ 3 and log(log Z) - C_L ≥ (2/3) log(log X)
  let B : ℝ := max (Real.exp (3 * (C_L + Real.log 20))) (Real.exp (C_M + 10))
  let X2 : ℕ := max (⌈Real.exp B⌉₊ + 1) (⌈(4 : ℝ) ^ (10 : ℝ)⌉₊ + 1)
  let X0 : ℕ := max X1 (max X2 1000)
  refine ⟨X0, by dsimp [X0]; omega, fun X hX => ?_⟩
  have hX1000 : 1000 ≤ X := le_trans (le_trans (le_max_right X2 1000) (le_max_right X1 _)) hX
  have hXX1 : X1 ≤ X := le_trans (le_max_left X1 _) hX
  have hXX2 : X2 ≤ X := le_trans (le_trans (le_max_left X2 1000) (le_max_right X1 _)) hX
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hlogX_ge_B : B ≤ Real.log (X : ℝ) := by
    have h1 : Real.exp B ≤ (X : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_trans (Nat.le_succ _) (le_trans (le_max_left _ _) hXX2) :
        ⌈Real.exp B⌉₊ ≤ X))
    have h2 := Real.log_le_log (Real.exp_pos B) h1
    rwa [Real.log_exp] at h2
  have hlogX_ge1 : (1 : ℝ) ≤ Real.log (X : ℝ) := by
    have hB1 : (1 : ℝ) ≤ B := by
      dsimp [B]
      have : (1 : ℝ) ≤ Real.exp (C_M + 10) := Real.one_le_exp (by linarith)
      exact this.trans (le_max_right _ _)
    linarith
  have hllX_ge : max (3 * (C_L + Real.log 20)) (C_M + 10) ≤ Real.log (Real.log (X : ℝ)) := by
    have h1 : Real.log B ≤ Real.log (Real.log (X : ℝ)) :=
      Real.log_le_log (by dsimp [B]; positivity) hlogX_ge_B
    have h2 : max (3 * (C_L + Real.log 20)) (C_M + 10) ≤ Real.log B := by
      dsimp [B]
      rw [max_le_iff]
      constructor
      · have := Real.log_le_log (Real.exp_pos _)
          (le_max_left (Real.exp (3 * (C_L + Real.log 20))) (Real.exp (C_M + 10)))
        rwa [Real.log_exp] at this
      · have := Real.log_le_log (Real.exp_pos _)
          (le_max_right (Real.exp (3 * (C_L + Real.log 20))) (Real.exp (C_M + 10)))
        rwa [Real.log_exp] at this
    linarith
  have hllX_pos : 0 < Real.log (Real.log (X : ℝ)) := by
    have : C_M + 10 ≤ Real.log (Real.log (X : ℝ)) := (le_max_right _ _).trans hllX_ge
    linarith
  -- Define Z = ⌊X^(1/10)⌋₊
  set Z : ℕ := ⌊(X : ℝ) ^ (1 / 10 : ℝ)⌋₊
  have hZ_real_ge4 : (4 : ℝ) ≤ (X : ℝ) ^ (1 / 10 : ℝ) := by
    have h1 : (4 : ℝ) ^ (10 : ℝ) ≤ (X : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) hXX2) :
        ⌈(4 : ℝ) ^ (10 : ℝ)⌉₊ ≤ X))
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 10)
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)] at h2
    norm_num at h2
    exact h2
  have hZ_ge3 : 3 ≤ Z := by
    have : 4 ≤ Z := Nat.le_floor hZ_real_ge4
    omega
  have hZ_le_rpow : (Z : ℝ) ≤ (X : ℝ) ^ (1 / 10 : ℝ) := Nat.floor_le (by positivity)
  have hZ_ge_half : (1 / 2 : ℝ) * (X : ℝ) ^ (1 / 10 : ℝ) ≤ (Z : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((X : ℝ) ^ (1 / 10 : ℝ))
    linarith
  have hlogZ_ge : (1 / 20 : ℝ) * Real.log (X : ℝ) ≤ Real.log (Z : ℝ) := by
    have h1 := Real.log_le_log (by positivity) hZ_ge_half
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hXpos] at h1
    have hlog_half : -(1 / 20 : ℝ) * Real.log (X : ℝ) ≤ Real.log (1 / 2 : ℝ) := by
      have hl2 : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
      rw [hl2]
      have hlogX20 : (20 : ℝ) ≤ Real.log (X : ℝ) := by
        have h1 : Real.exp (C_M + 10) ≤ B := le_max_right _ _
        have h2 : (20 : ℝ) ≤ Real.exp (10 : ℝ) := by
          have : (20 : ℝ) ≤ (2 : ℝ) ^ 10 := by norm_num
          have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          have hp := pow_le_pow_left₀ (by norm_num) h2e 10
          rw [← Real.exp_nat_mul] at hp
          norm_num at hp
          linarith
        have h3 : Real.exp (10 : ℝ) ≤ Real.exp (C_M + 10) := Real.exp_le_exp.mpr (by linarith)
        linarith
      linarith [Real.log_two_lt_d9]
    linarith
  have hlogZ_le : Real.log (Z : ℝ) ≤ Real.log (X : ℝ) := by
    have hZleX : (Z : ℝ) ≤ (X : ℝ) := hZ_le_rpow.trans
      (Real.rpow_le_self_of_one_le (by exact_mod_cast (by omega : 1 ≤ X)) (by norm_num))
    exact Real.log_le_log (by exact_mod_cast (by omega : 0 < Z)) hZleX
  -- Define P_Z, M_Z, and ω_Z
  set PZ : Finset ℕ := (Finset.Icc 2 Z).filter Nat.Prime
  set MZ : ℝ := ∑ q ∈ PZ, (1 : ℝ) / ((q : ℝ) - 1)
  have hMZ_ge : (2 / 3 : ℝ) * Real.log (Real.log (X : ℝ)) ≤ MZ := by
    have h1 : (∑ q ∈ PZ, (1 : ℝ) / (q : ℝ)) ≤ MZ := by
      refine Finset.sum_le_sum fun q hq => ?_
      have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hq).2.two_le
      exact div_le_div_of_nonneg_left zero_le_one (by linarith) (by linarith)
    have h2 := hML Z hZ_ge3
    have h3 : Real.log (Real.log (X : ℝ)) - Real.log 20 ≤ Real.log (Real.log (Z : ℝ)) := by
      have h := Real.log_le_log (by positivity) hlogZ_ge
      rw [Real.log_mul (by norm_num) hlogX_pos.ne', one_div, Real.log_inv] at h
      linarith
    have h4 : 3 * (C_L + Real.log 20) ≤ Real.log (Real.log (X : ℝ)) := (le_max_left _ _).trans hllX_ge
    linarith
  have hMZ_le : MZ ≤ 2 * Real.log (Real.log (X : ℝ)) := by
    have h1 := sum_recip_prime_sub_one_le Z
    have h2 := hMU Z hZ_ge3
    have h3 : Real.log (Real.log (Z : ℝ)) ≤ Real.log (Real.log (X : ℝ)) :=
      Real.log_le_log (Real.log_pos (by exact_mod_cast (by omega : 1 < Z))) hlogZ_le
    have h4 : C_M + 10 ≤ Real.log (Real.log (X : ℝ)) := (le_max_right _ _).trans hllX_ge
    linarith
  have hMZ_pos : 0 < MZ := by linarith
  -- Uniform error bound E for all d ∈ [1, Z^2]
  have hZ2_le : ((Z * Z : ℕ) : ℝ) ≤ (X : ℝ) ^ (1 / 5 : ℝ) := by
    push_cast
    have h1 : (Z : ℝ) * (Z : ℝ) ≤ (X : ℝ) ^ (1 / 10 : ℝ) * (X : ℝ) ^ (1 / 10 : ℝ) :=
      mul_le_mul hZ_le_rpow hZ_le_rpow (Nat.cast_nonneg Z) (by positivity)
    rw [← Real.rpow_add hXpos] at h1
    norm_num at h1
    exact h1
  set E : ℝ := 4 * C_θ * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2
  have hE_nn : 0 ≤ E := by dsimp [E]; positivity
  have hθ_unif : ∀ d : ℕ, 1 ≤ d → d ≤ Z * Z →
      |thetaAP X d - (X : ℝ) / (Nat.totient d : ℝ)| ≤ E := by
    intro d hd1 hdZ2
    have h := hθ d X hd1 (by omega)
    have hd_le_X : (d : ℝ) ≤ (X : ℝ) ^ (1 / 5 : ℝ) :=
      (by exact_mod_cast hdZ2 : (d : ℝ) ≤ ((Z * Z : ℕ) : ℝ)).trans hZ2_le
    have h2dX_le : 2 * (d : ℝ) * (X : ℝ) ≤ (X : ℝ) ^ 2 := by
      have h1 : 2 * (d : ℝ) ≤ (X : ℝ) := by
        have hX5 : (X : ℝ) ^ (1 / 5 : ℝ) ≤ (X : ℝ) / 2 := by
          have h2le : (2 : ℝ) ≤ (X : ℝ) ^ (4 / 5 : ℝ) := by
            have : (16 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 16 ≤ X)
            have hp := Real.rpow_le_rpow (by positivity) this (by norm_num : (0 : ℝ) ≤ 4 / 5)
            have h16 : (2 : ℝ) ≤ (16 : ℝ) ^ (4 / 5 : ℝ) := by
              rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
              have : (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
              conv_lhs => rw [this]
              exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            linarith
          have hmul : (X : ℝ) ^ (1 / 5 : ℝ) * (X : ℝ) ^ (4 / 5 : ℝ) = (X : ℝ) := by
            rw [← Real.rpow_add hXpos]; norm_num
          nlinarith [Real.rpow_pos_of_pos hXpos (1 / 5 : ℝ)]
        linarith
      nlinarith
    have hlog_le : Real.log (2 * (d : ℝ) * (X : ℝ)) ≤ 2 * Real.log (X : ℝ) := by
      have h1 := Real.log_le_log (by positivity) h2dX_le
      rw [Real.log_pow] at h1
      simpa using h1
    have hlog_nn : 0 ≤ Real.log (2 * (d : ℝ) * (X : ℝ)) := by
      apply Real.log_nonneg
      have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
      have : (3 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 3 ≤ X)
      nlinarith
    have hsq : (Real.log (2 * (d : ℝ) * (X : ℝ))) ^ 2 ≤ 4 * (Real.log (X : ℝ)) ^ 2 := by nlinarith
    have hmul : C_θ * Real.sqrt (X : ℝ) * (Real.log (2 * (d : ℝ) * (X : ℝ))) ^ 2 ≤ E := by
      dsimp [E]
      have hnn : 0 ≤ C_θ * Real.sqrt (X : ℝ) := by positivity
      nlinarith
    exact h.trans hmul
  -- Assemble the variance inequality via turan_shifted_prime_variance_core
  set PX : Finset ℕ := (Finset.Icc 1 X).filter Nat.Prime
  let wZ : ℕ → ℝ := fun p => ((PZ.filter (fun q => q ∣ (p - 1))).card : ℝ)
  have hvar : (∑ p ∈ PX, Real.log (p : ℝ) * (wZ p - MZ) ^ 2) ≤ 2 * (X : ℝ) * MZ := by
    have hcomb := turan_shifted_prime_variance_core X Z E hE_nn (by omega) hθ_unif
    dsimp only at hcomb
    -- Show error ≤ X * MZ using hgrow1
    have herr_le : ((Z : ℝ) ^ 2 + (1 + 2 * MZ) * (Z : ℝ) + MZ ^ 2) * E ≤ (X : ℝ) * MZ := by
      have hZ_ge1 : (1 : ℝ) ≤ (Z : ℝ) := by exact_mod_cast (by omega : 1 ≤ Z)
      have hMZ_le_log : MZ ≤ 2 * Real.log (X : ℝ) := by
        have hll : Real.log (Real.log (X : ℝ)) ≤ Real.log (X : ℝ) :=
          (Real.log_le_sub_one_of_pos hlogX_pos).trans (by linarith only)
        linarith only [hMZ_le, hll]
      have hcoeff : (Z : ℝ) ^ 2 + (1 + 2 * MZ) * (Z : ℝ) + MZ ^ 2 ≤
          25 * (X : ℝ) ^ (1 / 5 : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
        have hZ2 : (Z : ℝ) ^ 2 ≤ (X : ℝ) ^ (1 / 5 : ℝ) := by
          have h := hZ2_le; rw [Nat.cast_mul] at h; nlinarith only [h]
        have hZ1 : (Z : ℝ) ≤ (X : ℝ) ^ (1 / 5 : ℝ) := by nlinarith only [hZ2, hZ_ge1]
        have h1le : (1 : ℝ) ≤ (X : ℝ) ^ (1 / 5 : ℝ) :=
          Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ X)) (by norm_num)
        have hlog_sq : (1 : ℝ) ≤ (Real.log (X : ℝ)) ^ 2 := by nlinarith only [hlogX_ge1]
        have ht1 : (Z : ℝ) ^ 2 ≤ (X : ℝ) ^ (1 / 5 : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
          nlinarith only [hZ2, hlog_sq, h1le]
        have ht2 : (1 + 2 * MZ) * (Z : ℝ) ≤ 5 * (X : ℝ) ^ (1 / 5 : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
          have h12 : 1 + 2 * MZ ≤ 5 * Real.log (X : ℝ) := by linarith only [hMZ_le_log, hlogX_ge1]
          have h12' : 1 + 2 * MZ ≤ 5 * (Real.log (X : ℝ)) ^ 2 := by nlinarith only [h12, hlogX_ge1]
          nlinarith only [hZ1, hZ_ge1, h12', hMZ_pos, h1le]
        have ht3 : MZ ^ 2 ≤ 4 * (X : ℝ) ^ (1 / 5 : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
          have hsq : MZ ^ 2 ≤ 4 * (Real.log (X : ℝ)) ^ 2 := by nlinarith only [hMZ_pos, hMZ_le_log]
          nlinarith only [hsq, h1le]
        have hpos : 0 ≤ (X : ℝ) ^ (1 / 5 : ℝ) * (Real.log (X : ℝ)) ^ 2 := by positivity
        linarith only [ht1, ht2, ht3, hpos]
      have hprod : ((Z : ℝ) ^ 2 + (1 + 2 * MZ) * (Z : ℝ) + MZ ^ 2) * E ≤
          (100 * C_θ * (Real.log (X : ℝ)) ^ 4) * (X : ℝ) ^ (7 / 10 : ℝ) := by
        have h1 := mul_le_mul_of_nonneg_right hcoeff hE_nn
        dsimp [E] at h1
        have hpow : (X : ℝ) ^ (1 / 5 : ℝ) * Real.sqrt (X : ℝ) = (X : ℝ) ^ (7 / 10 : ℝ) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_add hXpos]; norm_num
        have heq : 25 * (X : ℝ) ^ (1 / 5 : ℝ) * (Real.log (X : ℝ)) ^ 2 *
            (4 * C_θ * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2) =
            (100 * C_θ * (Real.log (X : ℝ)) ^ 4) * ((X : ℝ) ^ (1 / 5 : ℝ) * Real.sqrt (X : ℝ)) := by ring
        rw [heq, hpow] at h1
        exact h1
      have hg := hgrow1 X hXX1
      have h100 : 100 * C_θ * (Real.log (X : ℝ)) ^ 4 ≤ (X : ℝ) ^ (3 / 10 : ℝ) := by
        have h0 : 0 ≤ 100 * C_θ * (C_M + 10) ^ 2 * (Real.log (X : ℝ)) ^ 4 := by positivity
        linarith only [hg, h0]
      have hmul : (100 * C_θ * (Real.log (X : ℝ)) ^ 4) * (X : ℝ) ^ (7 / 10 : ℝ) ≤ (X : ℝ) := by
        have h1 := mul_le_mul_of_nonneg_right h100 (by positivity : (0 : ℝ) ≤ (X : ℝ) ^ (7 / 10 : ℝ))
        rw [← Real.rpow_add hXpos] at h1
        norm_num at h1
        exact h1
      have hMZ_ge1 : (1 : ℝ) ≤ MZ := by
        have hcm : C_M + 10 ≤ Real.log (Real.log (X : ℝ)) := (le_max_right _ _).trans hllX_ge
        linarith only [hMZ_ge, hcm, hCM]
      nlinarith only [hprod, hmul, hMZ_ge1, hXpos]
    linarith only [hcomb, herr_le]
  -- Apply Chebyshev's inequality to bad primes in (√X, X]
  set Bad := (Finset.Ioc (Nat.sqrt X) X).filter (fun p =>
    Nat.Prime p ∧ (bigOmega (p - 1) : ℝ) ≤ (1 / 3 : ℝ) * Real.log (Real.log (X : ℝ)))
  have hBad_sub : Bad ⊆ PX := by
    intro p hp
    have hpf := Finset.mem_filter.mp hp
    have hpI := Finset.mem_Ioc.mp hpf.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hpI.2⟩, hpf.2.1⟩
  have hBad_lower : ((1 / 8 : ℝ) * Real.log (X : ℝ) * MZ ^ 2) * (Bad.card : ℝ) ≤
      ∑ p ∈ PX, Real.log (p : ℝ) * (wZ p - MZ) ^ 2 := by
    calc ((1 / 8 : ℝ) * Real.log (X : ℝ) * MZ ^ 2) * (Bad.card : ℝ)
        = ∑ _p ∈ Bad, ((1 / 8 : ℝ) * Real.log (X : ℝ) * MZ ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ p ∈ Bad, Real.log (p : ℝ) * (wZ p - MZ) ^ 2 := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hpf := Finset.mem_filter.mp hp
          have hpI := Finset.mem_Ioc.mp hpf.1
          have hpp := hpf.2.1
          have hOm := hpf.2.2
          have hlogp : (1 / 2 : ℝ) * Real.log (X : ℝ) ≤ Real.log (p : ℝ) := by
            have h1 : X < p ^ 2 := by
              have hle1 : Nat.sqrt X + 1 ≤ p := hpI.1
              have h2 := Nat.lt_succ_sqrt X
              nlinarith only [hle1, h2]
            have h1R : (X : ℝ) < (p : ℝ) ^ 2 := by exact_mod_cast h1
            have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpp.pos
            have hlt : Real.sqrt (X : ℝ) < (p : ℝ) := (Real.sqrt_lt' hppos).mpr h1R
            have hlg := Real.log_le_log (Real.sqrt_pos.mpr hXpos) hlt.le
            rw [Real.log_sqrt hXpos.le] at hlg
            linarith only [hlg]
          have hwZ_le : wZ p ≤ (1 / 2 : ℝ) * MZ := by
            have hsub : PZ.filter (fun q => q ∣ (p - 1)) ⊆ (p - 1).primeFactors := by
              intro q hq
              have hqf := Finset.mem_filter.mp hq
              have hqp := (Finset.mem_filter.mp hqf.1).2
              exact Nat.mem_primeFactors.mpr ⟨hqp, hqf.2, by have := hpp.two_le; omega⟩
            have hc1 : (PZ.filter (fun q => q ∣ (p - 1))).card ≤ bigOmega (p - 1) :=
              (Finset.card_le_card hsub).trans (card_primeFactors_le_bigOmega (by have := hpp.two_le; omega))
            have hc1R : wZ p ≤ (bigOmega (p - 1) : ℝ) := by dsimp [wZ]; exact_mod_cast hc1
            linarith only [hc1R, hOm, hMZ_ge]
          have hdiff_sq : (1 / 4 : ℝ) * MZ ^ 2 ≤ (wZ p - MZ) ^ 2 := by nlinarith only [hwZ_le, hMZ_pos]
          have hmul := mul_le_mul hlogp hdiff_sq (by positivity) (by positivity)
          have heq : ((1 / 2 : ℝ) * Real.log (X : ℝ)) * ((1 / 4 : ℝ) * MZ ^ 2) =
            (1 / 8 : ℝ) * Real.log (X : ℝ) * MZ ^ 2 := by ring
          linarith only [hmul, heq]
      _ ≤ ∑ p ∈ PX, Real.log (p : ℝ) * (wZ p - MZ) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hBad_sub fun p hp _ =>
            mul_nonneg (Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.pos)) (sq_nonneg _)
  have h1 : (Bad.card : ℝ) * (Real.log (X : ℝ) * MZ) ≤ 16 * (X : ℝ) := by
    have hle := hBad_lower.trans hvar
    have hmul : MZ * ((Bad.card : ℝ) * (Real.log (X : ℝ) * MZ)) ≤ MZ * (16 * (X : ℝ)) := by
      linarith only [hle]
    exact le_of_mul_le_mul_left hmul hMZ_pos
  have h2 : (Bad.card : ℝ) * (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ))) ≤ 24 * (X : ℝ) := by
    have hmul : (2 / 3 : ℝ) * (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ))) ≤
        Real.log (X : ℝ) * MZ := by nlinarith only [hMZ_ge, hlogX_pos]
    have hcard_nn : (0 : ℝ) ≤ (Bad.card : ℝ) := Nat.cast_nonneg _
    nlinarith only [h1, hmul, hcard_nn]
  rw [le_div_iff₀ (mul_pos hlogX_pos hllX_pos)]
  exact h2

/-! ### Harmonic sum bound and o(log log Q) bound for ∑_{p ≤ Q} exp(-η Ω(p - 1)) / (p - 1) -/

private lemma harmonic_sum_le_log_add_one (M : ℕ) (hM : 1 ≤ M) :
    (∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ)) ≤ Real.log (M : ℝ) + 1 := by
  induction M, hM using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hI : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hn : m + 1 ∉ Finset.Icc 1 m := by simp only [Finset.mem_Icc]; omega
    rw [hI, Finset.sum_insert hn]
    have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hm1pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hstep : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hmpos hm1pos)
      rw [Real.log_div hmpos.ne' hm1pos.ne'] at h1
      have hident : (m : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 = -((1 : ℝ) / ((m + 1 : ℕ) : ℝ)) := by
        push_cast; field_simp [hm1pos.ne']; ring
      rw [hident] at h1
      linarith
    linarith

private lemma dyadic_block_exp_bound {η γ : ℝ} (hη : 0 < η) (hγ : 0 < γ)
    {k : ℕ} (hk16 : 16 ≤ k)
    (hkR2 : (32 / γ) ^ (4 / η) ≤ (k : ℝ))
    (hkR3 : 2 * Real.exp (384 / γ) ≤ (k : ℝ))
    (hbadY :
      ((((Finset.Ioc (Nat.sqrt (2 ^ (k + 1))) (2 ^ (k + 1))).filter (fun p =>
          Nat.Prime p ∧ (bigOmega (p - 1) : ℝ) ≤ (1 / 3 : ℝ) * Real.log (Real.log ((2 ^ (k + 1) : ℕ) : ℝ)))).card : ℝ)) ≤
        24 * ((2 ^ (k + 1) : ℕ) : ℝ) / (Real.log ((2 ^ (k + 1) : ℕ) : ℝ) * Real.log (Real.log ((2 ^ (k + 1) : ℕ) : ℝ)))) :
    (∑ p ∈ (Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime,
      Real.exp (-η * (bigOmega (p - 1) : ℝ)) / ((p : ℝ) - 1)) ≤
    (γ / 2) * (1 / (k : ℝ)) := by
  classical
  set Bk := (Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime
  let g : ℕ → ℝ := fun p => Real.exp (-η * (bigOmega (p - 1) : ℝ)) / ((p : ℝ) - 1)
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  set Y := 2 ^ (k + 1)
  have hYpos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (pow_pos (by decide : 0 < 2) (k + 1))
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogY_eq : Real.log (Y : ℝ) = ((k + 1 : ℕ) : ℝ) * Real.log 2 := by
    dsimp [Y]; rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have hlogY_ge : (1 / 2 : ℝ) * (k : ℝ) ≤ Real.log (Y : ℝ) := by
    rw [hlogY_eq]; push_cast; nlinarith
  have hllY_ge : (3 / 4 : ℝ) * Real.log (k : ℝ) ≤ Real.log (Real.log (Y : ℝ)) := by
    have h1 := Real.log_le_log (by positivity) hlogY_ge
    rw [Real.log_mul (by norm_num) hkpos.ne', one_div, Real.log_inv] at h1
    have hlogk : 4 * Real.log 2 ≤ Real.log (k : ℝ) := by
      have h16le : (16 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk16
      have h := Real.log_le_log (by positivity) h16le
      rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow] at h
      simpa using h
    linarith
  let pred : ℕ → Prop := fun p => (bigOmega (p - 1) : ℝ) ≤ (1 / 3 : ℝ) * Real.log (Real.log (Y : ℝ))
  have hsplit : (∑ p ∈ Bk, g p) =
      (∑ p ∈ Bk.filter pred, g p) + (∑ p ∈ Bk.filter (fun p => ¬pred p), g p) :=
    (Finset.sum_filter_add_sum_filter_not Bk pred g).symm
  have hBad_block : (∑ p ∈ Bk.filter pred, g p) ≤ (γ / 4) * (1 / (k : ℝ)) := by
    have hsub : Bk.filter pred ⊆ (Finset.Ioc (Nat.sqrt Y) Y).filter (fun p =>
        Nat.Prime p ∧ (bigOmega (p - 1) : ℝ) ≤ (1 / 3 : ℝ) * Real.log (Real.log (Y : ℝ))) := by
      intro p hp
      have h1 := Finset.mem_filter.mp hp
      have h2 := Finset.mem_filter.mp h1.1
      have hI := Finset.mem_Ioc.mp h2.1
      have hsqrt_le : Nat.sqrt Y ≤ 2 ^ k := by
        have hle : Y ≤ (2 ^ k) ^ 2 := by
          dsimp [Y]
          have h2le : 2 ≤ 2 ^ k := by
            calc 2 = 2 ^ 1 := (pow_one 2).symm
              _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
          rw [pow_succ, sq]
          exact Nat.mul_le_mul_left (2 ^ k) h2le
        exact (Nat.sqrt_le_sqrt hle).trans_eq (Nat.sqrt_eq' (2 ^ k))
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, hI.2⟩, h2.2, h1.2⟩
    have hcard_bad : ((Bk.filter pred).card : ℝ) ≤
        24 * (Y : ℝ) / (Real.log (Y : ℝ) * Real.log (Real.log (Y : ℝ))) :=
      (by exact_mod_cast Finset.card_le_card hsub : ((Bk.filter pred).card : ℝ) ≤ _).trans hbadY
    have hllY_ge_gamma : 384 / γ ≤ Real.log (Real.log (Y : ℝ)) := by
      have h1 : Real.exp (384 / γ) ≤ Real.log (Y : ℝ) := by linarith
      have h2 := Real.log_le_log (Real.exp_pos _) h1
      rwa [Real.log_exp] at h2
    have hllY_pos : 0 < Real.log (Real.log (Y : ℝ)) := by
      have : 0 < 384 / γ := by positivity
      linarith
    have hterm_le : ∀ p ∈ Bk.filter pred, g p ≤ 1 / ((2 ^ k : ℕ) : ℝ) := by
      intro p hp
      have h2 := Finset.mem_filter.mp (Finset.mem_filter.mp hp).1
      have hI := Finset.mem_Ioc.mp h2.1
      have hp_ge : ((2 ^ k : ℕ) : ℝ) ≤ (p : ℝ) - 1 := by
        have : 2 ^ k ≤ p - 1 := by omega
        have h1 : 1 ≤ p := by omega
        rw [← Nat.cast_one, ← Nat.cast_sub h1]
        exact_mod_cast this
      dsimp [g]
      have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast h2.2.two_le
        linarith
      have hexp : Real.exp (-η * (bigOmega (p - 1) : ℝ)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) (bigOmega (p - 1))])
      calc Real.exp (-η * (bigOmega (p - 1) : ℝ)) / ((p : ℝ) - 1)
          ≤ 1 / ((p : ℝ) - 1) := div_le_div_of_nonneg_right hexp hp1_pos.le
        _ ≤ 1 / ((2 ^ k : ℕ) : ℝ) := div_le_div_of_nonneg_left zero_le_one (by positivity) hp_ge
    have hsum1 : (∑ p ∈ Bk.filter pred, g p) ≤ ((Bk.filter pred).card : ℝ) / ((2 ^ k : ℕ) : ℝ) := by
      calc (∑ p ∈ Bk.filter pred, g p)
          ≤ ∑ _p ∈ Bk.filter pred, (1 / ((2 ^ k : ℕ) : ℝ)) := Finset.sum_le_sum hterm_le
        _ = ((Bk.filter pred).card : ℝ) / ((2 ^ k : ℕ) : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
    have hY_eq : (Y : ℝ) = 2 * ((2 ^ k : ℕ) : ℝ) := by
      dsimp [Y]; rw [pow_succ]; push_cast; ring
    have hden_ge : (1 / 2 : ℝ) * (k : ℝ) * (384 / γ) ≤ Real.log (Y : ℝ) * Real.log (Real.log (Y : ℝ)) :=
      mul_le_mul hlogY_ge hllY_ge_gamma (by positivity) (by positivity)
    have hfrac : 24 * (Y : ℝ) / (Real.log (Y : ℝ) * Real.log (Real.log (Y : ℝ))) / ((2 ^ k : ℕ) : ℝ) ≤
        (γ / 4) * (1 / (k : ℝ)) := by
      have h2kpos : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
      have hlhs : 24 * (Y : ℝ) / (Real.log (Y : ℝ) * Real.log (Real.log (Y : ℝ))) / ((2 ^ k : ℕ) : ℝ) =
          48 / (Real.log (Y : ℝ) * Real.log (Real.log (Y : ℝ))) := by
        rw [div_div, mul_comm (Real.log (Y : ℝ) * Real.log (Real.log (Y : ℝ))), ← div_div]
        congr 1
        rw [hY_eq]; field_simp [h2kpos.ne']; ring
      rw [hlhs, show (γ / 4) * (1 / (k : ℝ)) = 48 / ((1 / 2 : ℝ) * (k : ℝ) * (384 / γ)) by
        field_simp [hγ.ne', hkpos.ne']; ring]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hden_ge
    exact hsum1.trans ((div_le_div_of_nonneg_right hcard_bad (by positivity)).trans hfrac)
  have hGood_block : (∑ p ∈ Bk.filter (fun p => ¬pred p), g p) ≤ (γ / 4) * (1 / (k : ℝ)) := by
    have hcard_block : (Bk.card : ℝ) ≤ 8 * ((2 ^ k : ℕ) : ℝ) / (k : ℝ) := by
      have h1 : ((k : ℝ) * (1 / 2 : ℝ)) * (Bk.card : ℝ) ≤ Chebyshev.theta (Y : ℝ) := by
        rw [Chebyshev.theta, Nat.floor_natCast]
        have hsub : Bk ⊆ (Finset.Ioc 0 Y).filter Nat.Prime := by
          intro p hp
          have hpf := Finset.mem_filter.mp hp
          have hpI := Finset.mem_Ioc.mp hpf.1
          exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, hpI.2⟩, hpf.2⟩
        calc ((k : ℝ) * (1 / 2 : ℝ)) * (Bk.card : ℝ)
            = ∑ _p ∈ Bk, ((k : ℝ) * (1 / 2 : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
          _ ≤ ∑ p ∈ Bk, Real.log (p : ℝ) := by
              refine Finset.sum_le_sum fun p hp => ?_
              have hpI := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
              have hge : (2 : ℝ) ^ k ≤ (p : ℝ) := by exact_mod_cast hpI.1.le
              have hlg := Real.log_le_log (by positivity) hge
              rw [Real.log_pow] at hlg
              nlinarith
          _ ≤ ∑ p ∈ (Finset.Ioc 0 Y).filter Nat.Prime, Real.log (p : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ =>
                Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.pos)
      have hth := Chebyshev.theta_le_log4_mul_x hYpos.le
      have hlog4 : Real.log 4 ≤ 2 := by
        rw [Real.log_le_iff_le_exp (by norm_num)]
        have h2 : Real.exp (2 : ℝ) = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
        rw [h2]; nlinarith [Real.exp_one_gt_d9]
      have hY_eq : (Y : ℝ) = 2 * ((2 ^ k : ℕ) : ℝ) := by
        dsimp [Y]; rw [pow_succ]; push_cast; ring
      rw [le_div_iff₀ hkpos]
      nlinarith [h1, hth, hlog4, hY_eq]
    have hterm_good : ∀ p ∈ Bk.filter (fun p => ¬pred p),
        g p ≤ (k : ℝ) ^ (-η / 4) / ((2 ^ k : ℕ) : ℝ) := by
      intro p hp
      have h1 := Finset.mem_filter.mp hp
      have h2 := Finset.mem_filter.mp h1.1
      have hI := Finset.mem_Ioc.mp h2.1
      have hgt : (1 / 3 : ℝ) * Real.log (Real.log (Y : ℝ)) < (bigOmega (p - 1) : ℝ) := by
        dsimp [pred] at h1; linarith
      have hOm_ge : (1 / 4 : ℝ) * Real.log (k : ℝ) ≤ (bigOmega (p - 1) : ℝ) := by linarith
      have hexp_le : Real.exp (-η * (bigOmega (p - 1) : ℝ)) ≤ (k : ℝ) ^ (-η / 4) := by
        rw [Real.rpow_def_of_pos hkpos]
        apply Real.exp_le_exp.mpr
        nlinarith
      have hp_ge : ((2 ^ k : ℕ) : ℝ) ≤ (p : ℝ) - 1 := by
        have : 2 ^ k ≤ p - 1 := by omega
        have h1p : 1 ≤ p := by omega
        rw [← Nat.cast_one, ← Nat.cast_sub h1p]
        exact_mod_cast this
      dsimp [g]
      have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast h2.2.two_le
        linarith
      calc Real.exp (-η * (bigOmega (p - 1) : ℝ)) / ((p : ℝ) - 1)
          ≤ (k : ℝ) ^ (-η / 4) / ((p : ℝ) - 1) := div_le_div_of_nonneg_right hexp_le hp1_pos.le
        _ ≤ (k : ℝ) ^ (-η / 4) / ((2 ^ k : ℕ) : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hp_ge
    have hsum_good : (∑ p ∈ Bk.filter (fun p => ¬pred p), g p) ≤
        (Bk.card : ℝ) * ((k : ℝ) ^ (-η / 4) / ((2 ^ k : ℕ) : ℝ)) := by
      calc (∑ p ∈ Bk.filter (fun p => ¬pred p), g p)
          ≤ ∑ _p ∈ Bk.filter (fun p => ¬pred p), ((k : ℝ) ^ (-η / 4) / ((2 ^ k : ℕ) : ℝ)) :=
            Finset.sum_le_sum hterm_good
        _ = ((Bk.filter (fun p => ¬pred p)).card : ℝ) * ((k : ℝ) ^ (-η / 4) / ((2 ^ k : ℕ) : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (Bk.card : ℝ) * ((k : ℝ) ^ (-η / 4) / ((2 ^ k : ℕ) : ℝ)) := by
            have hc : ((Bk.filter (fun p => ¬pred p)).card : ℝ) ≤ (Bk.card : ℝ) := by
              exact_mod_cast Finset.card_filter_le _ _
            exact mul_le_mul_of_nonneg_right hc (by positivity)
    have hk_pow : 8 * (k : ℝ) ^ (-η / 4) ≤ γ / 4 := by
      have hp := Real.rpow_le_rpow (by positivity) hkR2 (by positivity : (0 : ℝ) ≤ η / 4)
      rw [← Real.rpow_mul (by positivity)] at hp
      have hmul : (4 / η) * (η / 4) = 1 := by field_simp [hη.ne']
      rw [hmul, Real.rpow_one] at hp
      have hinv : (k : ℝ) ^ (-η / 4) = ((k : ℝ) ^ (η / 4))⁻¹ := by
        rw [show -η / 4 = -(η / 4) by ring, Real.rpow_neg hkpos.le]
      rw [hinv]
      have hle : ((k : ℝ) ^ (η / 4))⁻¹ ≤ (32 / γ)⁻¹ :=
        (inv_le_inv₀ (by positivity) (by positivity)).mpr hp
      rw [inv_div] at hle
      linarith
    have h2kpos : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
    have h1 := mul_le_mul_of_nonneg_right hcard_block (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ (-η / 4) / ((2 ^ k : ℕ) : ℝ))
    have heq : 8 * ((2 ^ k : ℕ) : ℝ) / (k : ℝ) * ((k : ℝ) ^ (-η / 4) / ((2 ^ k : ℕ) : ℝ)) =
        (8 * (k : ℝ) ^ (-η / 4)) * (1 / (k : ℝ)) := by
      field_simp [h2kpos.ne', hkpos.ne']
    rw [heq] at h1
    have h2 : (8 * (k : ℝ) ^ (-η / 4)) * (1 / (k : ℝ)) ≤ (γ / 4) * (1 / (k : ℝ)) :=
      mul_le_mul_of_nonneg_right hk_pow (by positivity)
    exact hsum_good.trans (h1.trans h2)
  linarith only [hsplit, hBad_block, hGood_block]

lemma sum_exp_neg_bigOmega_pred_le {η γ : ℝ} (hη : 0 < η) (hγ : 0 < γ) :
    ∃ Q0 : ℕ, 16 ≤ Q0 ∧ ∀ Q : ℕ, Q0 ≤ Q →
      (∑ p ∈ (Finset.Icc 2 Q).filter Nat.Prime,
        Real.exp (-η * (bigOmega (p - 1) : ℝ)) / ((p : ℝ) - 1)) ≤
      γ * Real.log (Real.log (Q : ℝ)) := by
  classical
  obtain ⟨X0, hX016, hbad⟩ := card_bad_shifted_primes_le
  let K1 : ℕ := max 16 (Nat.log 2 X0 + 2)
  let K2 : ℕ := ⌈(32 / γ) ^ (4 / η)⌉₊ + 1
  let K3 : ℕ := ⌈2 * Real.exp (384 / γ)⌉₊ + 1
  let K0 : ℕ := max K1 (max K2 K3)
  have hK0_16 : 16 ≤ K0 := le_trans (le_max_left 16 _) (le_max_left K1 _)
  let Q0 : ℕ := max 16 (max (2 ^ K0) (⌈Real.exp (Real.exp (2 * ((2 ^ K0 : ℕ) : ℝ) / γ + 4))⌉₊ + 1))
  refine ⟨Q0, le_max_left _ _, fun Q hQ => ?_⟩
  have hQ16 : 16 ≤ Q := le_trans (le_max_left 16 _) hQ
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  have hlogQ_pos : 0 < Real.log (Q : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < Q))
  set M := Nat.log 2 Q
  have hMK0 : K0 ≤ M := by
    have h2K : 2 ^ K0 ≤ Q := le_trans (le_trans (le_max_left _ _) (le_max_right 16 _)) hQ
    exact (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega)).mpr h2K
  set Head := (Finset.Icc 2 (2 ^ K0)).filter Nat.Prime
  let Block (k : ℕ) : Finset ℕ := (Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime
  let g : ℕ → ℝ := fun p => Real.exp (-η * (bigOmega (p - 1) : ℝ)) / ((p : ℝ) - 1)
  have hg_nn : ∀ p : ℕ, 2 ≤ p → 0 ≤ g p := fun p hp => by
    dsimp [g]
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    exact div_nonneg (Real.exp_nonneg _) (by linarith)
  have hcover : (Finset.Icc 2 Q).filter Nat.Prime ⊆
      Head ∪ (Finset.Icc K0 M).biUnion Block := by
    intro p hp
    have hpf := Finset.mem_filter.mp hp
    have hpI := Finset.mem_Icc.mp hpf.1
    rw [Finset.mem_union]
    by_cases hsmall : p ≤ 2 ^ K0
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpI.1, hsmall⟩, hpf.2⟩)
    · right
      let k := Nat.log 2 (p - 1)
      have hp_gt : 2 ^ K0 < p := by omega
      have h2k_le : 2 ^ k ≤ p - 1 := Nat.pow_log_le_self 2 (by omega)
      have hp1_lt : p - 1 < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (p - 1)
      have hk_ge : K0 ≤ k := (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega)).mpr (by omega)
      have hk_le : k ≤ M := Nat.log_mono_right (by omega)
      exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk_ge, hk_le⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, hpf.2⟩⟩
  have hHead_le : (∑ p ∈ Head, g p) ≤ ((2 ^ K0 : ℕ) : ℝ) := by
    calc (∑ p ∈ Head, g p)
        ≤ ∑ _p ∈ Head, (1 : ℝ) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
          dsimp [g]
          rw [div_le_one (by linarith)]
          have hexp : Real.exp (-η * (bigOmega (p - 1) : ℝ)) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) (bigOmega (p - 1))])
          linarith
      _ = (Head.card : ℝ) := by simp
      _ ≤ ((2 ^ K0 : ℕ) : ℝ) := by
          have hc : Head.card ≤ 2 ^ K0 := by
            have h1 := Finset.card_filter_le (Finset.Icc 2 (2 ^ K0)) Nat.Prime
            rw [Nat.card_Icc] at h1
            have h2 : 2 ^ K0 + 1 - 2 ≤ 2 ^ K0 := by
              have hge : 1 ≤ 2 ^ K0 := Nat.one_le_pow K0 2 (by decide)
              exact Nat.sub_le_of_le_add (by linarith)
            exact h1.trans h2
          exact_mod_cast hc
  have hBlock_le : ∀ k ∈ Finset.Icc K0 M, (∑ p ∈ Block k, g p) ≤ (γ / 2) * (1 / (k : ℝ)) := by
    intro k hk
    have hkK0 := (Finset.mem_Icc.mp hk).1
    have hk16 : 16 ≤ k := le_trans hK0_16 hkK0
    have hY_ge_X0 : X0 ≤ 2 ^ (k + 1) := by
      have hkX : Nat.log 2 X0 + 2 ≤ k := le_trans (le_trans (le_max_right 16 _) (le_max_left K1 _)) hkK0
      have hlt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) X0
      have hpow : 2 ^ (Nat.log 2 X0 + 1) ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hkK2 : K2 ≤ k := le_trans (le_trans (le_max_left K2 K3) (le_max_right K1 _)) hkK0
    have hkR2 : (32 / γ) ^ (4 / η) ≤ (k : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_trans (Nat.le_succ _) hkK2 : ⌈(32 / γ) ^ (4 / η)⌉₊ ≤ k))
    have hkK3 : K3 ≤ k := le_trans (le_trans (le_max_right K2 K3) (le_max_right K1 _)) hkK0
    have hkR3 : 2 * Real.exp (384 / γ) ≤ (k : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_trans (Nat.le_succ _) hkK3 : ⌈2 * Real.exp (384 / γ)⌉₊ ≤ k))
    exact dyadic_block_exp_bound hη hγ hk16 hkR2 hkR3 (hbad (2 ^ (k + 1)) hY_ge_X0)
  -- Sum over Head and all dyadic blocks
  have hbiUnion_le : ∀ (S : Finset ℕ) (t : ℕ → Finset ℕ) (h : ℕ → ℝ),
      (∀ x ∈ S.biUnion t, 0 ≤ h x) → (∑ x ∈ S.biUnion t, h x) ≤ ∑ k ∈ S, ∑ x ∈ t k, h x := by
    intro S t h
    induction S using Finset.induction_on with
    | empty => intro _; simp
    | insert a s ha ih =>
      intro hh
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      have hu := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := h)
      have hi : 0 ≤ ∑ x ∈ t a ∩ s.biUnion t, h x :=
        Finset.sum_nonneg fun x hx => hh x (Finset.mem_biUnion.mpr ⟨a, Finset.mem_insert_self a s,
          (Finset.mem_inter.mp hx).1⟩)
      have hs : ∀ x ∈ s.biUnion t, 0 ≤ h x := fun x hx => by
        obtain ⟨k, hk, hxk⟩ := Finset.mem_biUnion.mp hx
        exact hh x (Finset.mem_biUnion.mpr ⟨k, Finset.mem_insert_of_mem hk, hxk⟩)
      linarith [ih hs]
  have htotal : (∑ p ∈ (Finset.Icc 2 Q).filter Nat.Prime, g p) ≤
      ((2 ^ K0 : ℕ) : ℝ) + (γ / 2) * (Real.log (Real.log (Q : ℝ)) + 2) := by
    have hnn_u : ∀ p ∈ Head ∪ (Finset.Icc K0 M).biUnion Block, 0 ≤ g p := by
      intro p hp
      rcases Finset.mem_union.mp hp with h1 | h2
      · exact hg_nn p (Finset.mem_filter.mp h1).2.two_le
      · obtain ⟨k, _, hpk⟩ := Finset.mem_biUnion.mp h2
        exact hg_nn p (Finset.mem_filter.mp hpk).2.two_le
    have h1 : (∑ p ∈ (Finset.Icc 2 Q).filter Nat.Prime, g p) ≤
        (∑ p ∈ Head, g p) + ∑ p ∈ (Finset.Icc K0 M).biUnion Block, g p := by
      have ha := Finset.sum_le_sum_of_subset_of_nonneg hcover (fun p hp _ => hnn_u p hp)
      have hu := Finset.sum_union_inter (s₁ := Head) (s₂ := (Finset.Icc K0 M).biUnion Block) (f := g)
      have hi : 0 ≤ ∑ p ∈ Head ∩ (Finset.Icc K0 M).biUnion Block, g p :=
        Finset.sum_nonneg fun p hp => hnn_u p (Finset.mem_union_left _ (Finset.mem_inter.mp hp).1)
      linarith only [ha, hu, hi]
    have h2 : (∑ p ∈ (Finset.Icc K0 M).biUnion Block, g p) ≤
        (γ / 2) * ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ) := by
      calc (∑ p ∈ (Finset.Icc K0 M).biUnion Block, g p)
          ≤ ∑ k ∈ Finset.Icc K0 M, ∑ p ∈ Block k, g p :=
            hbiUnion_le _ _ _ fun p hp => by
              obtain ⟨k, _, hpk⟩ := Finset.mem_biUnion.mp hp
              exact hg_nn p (Finset.mem_filter.mp hpk).2.two_le
        _ ≤ ∑ k ∈ Finset.Icc K0 M, (γ / 2) * (1 / (k : ℝ)) := Finset.sum_le_sum hBlock_le
        _ = (γ / 2) * ∑ k ∈ Finset.Icc K0 M, (1 : ℝ) / (k : ℝ) := by rw [← Finset.mul_sum]
        _ ≤ (γ / 2) * ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) (fun _ _ _ => by positivity)
            have hkI := Finset.mem_Icc.mp hk
            exact Finset.mem_Icc.mpr ⟨le_trans (le_trans (by decide : 1 ≤ 16) hK0_16) hkI.1, hkI.2⟩
    have hM1 : 1 ≤ M := le_trans (by decide : 1 ≤ 16) (le_trans hK0_16 hMK0)
    have hharm := harmonic_sum_le_log_add_one M hM1
    have hlogM : Real.log (M : ℝ) ≤ Real.log (Real.log (Q : ℝ)) + 1 := by
      have h2M : (2 : ℝ) ^ M ≤ (Q : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0 < 16) hQ16))
      have h1 := Real.log_le_log (by positivity) h2M
      rw [Real.log_pow] at h1
      have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
      have hMle : (M : ℝ) ≤ 2 * Real.log (Q : ℝ) := by
        have hMnn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
        nlinarith only [h1, hlog2, hMnn]
      have h2 := Real.log_le_log (by exact_mod_cast hM1) hMle
      rw [Real.log_mul (by norm_num) hlogQ_pos.ne'] at h2
      linarith only [h2, Real.log_two_lt_d9]
    have h3 : (γ / 2) * ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ) ≤
        (γ / 2) * (Real.log (Real.log (Q : ℝ)) + 2) :=
      mul_le_mul_of_nonneg_left (by linarith only [hharm, hlogM]) (by positivity)
    linarith only [h1, hHead_le, h2, h3]
  -- Finally Q ≥ Q0 gives (2^K0) + γ ≤ (γ/2) * log(log Q)
  have hQ_ll : 2 * ((2 ^ K0 : ℕ) : ℝ) / γ + 4 ≤ Real.log (Real.log (Q : ℝ)) := by
    have hQge : ⌈Real.exp (Real.exp (2 * ((2 ^ K0 : ℕ) : ℝ) / γ + 4))⌉₊ ≤ Q :=
      le_trans (Nat.le_succ _) (le_trans (le_max_right (2 ^ K0) _) (le_trans (le_max_right 16 _) hQ))
    have hR : Real.exp (Real.exp (2 * ((2 ^ K0 : ℕ) : ℝ) / γ + 4)) ≤ (Q : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hQge)
    have h1 := Real.log_le_log (Real.exp_pos _) hR
    rw [Real.log_exp] at h1
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at h2
  have hmul : ((2 ^ K0 : ℕ) : ℝ) + 2 * γ ≤ (γ / 2) * Real.log (Real.log (Q : ℝ)) := by
    have h := mul_le_mul_of_nonneg_left hQ_ll (by positivity : (0 : ℝ) ≤ γ / 2)
    have heq : (γ / 2) * (2 * ((2 ^ K0 : ℕ) : ℝ) / γ + 4) = ((2 ^ K0 : ℕ) : ℝ) + 2 * γ := by
      field_simp [hγ.ne']; ring
    linarith
  linarith [htotal, hmul]

end PillaiErdosTotient
