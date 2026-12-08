import Mathlib
import Conjectures.Goldbach.ExplicitPsiSubTheta
import Conjectures.Goldbach.GrhProgressionError
import Conjectures.Goldbach.RhShortIntervalLarge
import Conjectures.Erdos.P374.Arithmetic

/-!
CLEAN-ROOM PROOF COMPONENT FOR ERDOS PROBLEM 374 (ANALYTIC RH/GRH AND SELBERG L2 BOUNDS).

ATTRIBUTION (CC BY 4.0):
MATHEMATICAL FRAMEWORK ADAPTED FROM FEDIR YUDIN,
SQUARE PRODUCTS OF FACTORIALS AND A CONJECTURE OF ERDOS AND GRAHAM,
ARXIV:2610.01899V1 (SUBMITTED 1 OCT 2026),
LICENSED UNDER CREATIVE COMMONS ATTRIBUTION 4.0 INTERNATIONAL (CC BY 4.0),
HTTPS://CREATIVECOMMONS.ORG/LICENSES/BY/4.0/ .
DEEP UNCONDITIONAL PRIME ESTIMATES ARE SIMPLIFIED USING VERIFIED COMMUNITY
MODULES EXPLICITPSISUBTHETA, GRHPROGRESSIONERROR, AND RHSHORTINTERVALLARGE
(OUTSIDE CLOSURE = 3), PARAMETERIZED EXPLICITLY OVER RIEMANN HYPOTHESIS AND GRH.
-/

namespace Conjectures.Erdos.P374Aux

open Finset Real MeasureTheory Set Filter
open scoped BigOperators Topology ENNReal

private lemma integrable_finset_sum' {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    have heq : (fun x => ∑ i ∈ insert a t, f i x) = fun x => f a x + ∑ i ∈ t, f i x := by
      funext x; exact Finset.sum_insert hat
    rw [heq]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum' {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    have heq : (fun x => ∑ i ∈ insert a t, f i x) = fun x => f a x + ∑ i ∈ t, f i x := by
      funext x; exact Finset.sum_insert hat
    rw [heq, Finset.sum_insert hat,
      MeasureTheory.integral_add (hf a (Finset.mem_insert_self a t))
        (integrable_finset_sum' t f fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

/-- Dirichlet GRH on the critical strip, matching `Statements.DirichletLZerosOnLine`. -/
abbrev GRHProp : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2

section PointwiseTheta

/-- Pointwise RH/GRH error bound for Chebyshev `theta` from `GrhProgressionError`
(at `q = 1, a = 1`) and `ExplicitPsiSubTheta`. -/
theorem theta_rh_error (hGRH : GRHProp) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x : ℝ, 2 ≤ x →
      |Chebyshev.theta x - x| ≤ C * Real.sqrt x * (Real.log x) ^ 2 := by
  obtain ⟨Cψ, hCψ_pos, hprog⟩ := Conjectures.Goldbach.GrhProgressionError hGRH
  refine ⟨4 * Cψ + 12, by linarith, ?_⟩
  intro x hx
  have hx_pos : 0 < x := by linarith
  set N : ℕ := ⌊x⌋₊ with hN_def
  have hN2 : 2 ≤ N := Nat.le_floor (by exact_mod_cast hx)
  have hNx : (N : ℝ) ≤ x := Nat.floor_le hx_pos.le
  have hxN1 : x < (N : ℝ) + 1 := Nat.lt_floor_add_one x
  have hprog1 := hprog 1 1 N Nat.one_pos (Nat.coprime_one_left 1) hN2
  have hfilt : (Finset.range (N + 1)).filter (fun k => k % 1 = 1 % 1) = Finset.range (N + 1) := by
    apply Finset.filter_true_of_mem
    intro k _; omega
  have hpsi_eq : ∑ k ∈ Finset.range (N + 1), ArithmeticFunction.vonMangoldt k =
      Chebyshev.psi x := by
    rw [Chebyshev.psi, ← hN_def]
    have hsplit : Finset.range (N + 1) = insert 0 (Finset.Ioc 0 N) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioc]; omega
    rw [hsplit, Finset.sum_insert (by simp), ArithmeticFunction.map_zero, zero_add]
  rw [hfilt, hpsi_eq, Nat.totient_one, Nat.cast_one, div_one] at hprog1
  have hlog2 : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  have hlog_ge : (1 / 2 : ℝ) ≤ Real.log x := by linarith [Real.log_two_gt_d9]
  have hlog2N : Real.log (2 * (1 : ℝ) * (N : ℝ)) ≤ 2 * Real.log x := by
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    calc Real.log (2 * (1 : ℝ) * (N : ℝ))
        = Real.log (2 * (N : ℝ)) := by ring_nf
      _ = Real.log 2 + Real.log (N : ℝ) := Real.log_mul (by norm_num) hNpos.ne'
      _ ≤ Real.log x + Real.log x := by gcongr
      _ = 2 * Real.log x := by ring
  have hlog2N_nn : 0 ≤ Real.log (2 * (1 : ℝ) * (N : ℝ)) :=
    Real.log_nonneg (by have h2N : (2 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN2; linarith)
  have hpsi_N : |Chebyshev.psi x - (N : ℝ)| ≤ 4 * Cψ * Real.sqrt x * (Real.log x) ^ 2 := by
    calc |Chebyshev.psi x - (N : ℝ)|
        ≤ Cψ * Real.sqrt (N : ℝ) * (Real.log (2 * (1 : ℝ) * (N : ℝ))) ^ 2 := hprog1
      _ ≤ Cψ * Real.sqrt x * (2 * Real.log x) ^ 2 := by
          gcongr
      _ = 4 * Cψ * Real.sqrt x * (Real.log x) ^ 2 := by ring
  have hbase_ge : (1 : ℝ) ≤ 4 * Real.sqrt x * (Real.log x) ^ 2 := by
    have hsq1 : (1 : ℝ) ≤ Real.sqrt x := by
      rw [Real.le_sqrt (by norm_num) hx_pos.le]; linarith
    have hl2 : (1 / 4 : ℝ) ≤ (Real.log x) ^ 2 := by nlinarith
    nlinarith
  have hdiff_pt := Conjectures.Goldbach.ExplicitPsiSubTheta x hx
  dsimp only at hdiff_pt
  rw [Conjectures.Goldbach.ExplicitPsiSubTheta_aux.psi_sum_eq_chebyshev,
    Conjectures.Goldbach.ExplicitPsiSubTheta_aux.theta_sum_eq_chebyshev] at hdiff_pt
  have hpt_le : Chebyshev.psi x - Chebyshev.theta x ≤ 10 * Real.sqrt x * (Real.log x) ^ 2 := by
    have hlog4 : Real.log 4 ≤ 3 / 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      linarith [Real.log_two_lt_d9]
    have hx13 : x ^ (1 / 3 : ℝ) ≤ Real.sqrt x := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have hsq_nn : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
    have hlog_nn : 0 ≤ Real.log x := by linarith
    have h1 : Real.log 4 * Real.sqrt x ≤ 6 * Real.sqrt x * (Real.log x) ^ 2 := by
      have : (1 / 4 : ℝ) ≤ (Real.log x) ^ 2 := by nlinarith
      nlinarith
    have h2 : 2 * x ^ (1 / 3 : ℝ) * Real.log x ≤ 4 * Real.sqrt x * (Real.log x) ^ 2 := by
      have hl : Real.log x ≤ 2 * (Real.log x) ^ 2 := by nlinarith
      calc 2 * x ^ (1 / 3 : ℝ) * Real.log x
          ≤ 2 * Real.sqrt x * Real.log x := by gcongr
        _ ≤ 2 * Real.sqrt x * (2 * (Real.log x) ^ 2) := by gcongr
        _ = 4 * Real.sqrt x * (Real.log x) ^ 2 := by ring
    linarith [hdiff_pt.2]
  have hxN_abs : |(N : ℝ) - x| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith
  have htri1 : |Chebyshev.theta x - x| ≤
      |Chebyshev.theta x - Chebyshev.psi x| + |Chebyshev.psi x - (N : ℝ)| + |(N : ℝ) - x| := by
    have h1 := abs_sub_le (Chebyshev.theta x) (Chebyshev.psi x) x
    have h2 := abs_sub_le (Chebyshev.psi x) (N : ℝ) x
    linarith
  have habs_pt : |Chebyshev.theta x - Chebyshev.psi x| = Chebyshev.psi x - Chebyshev.theta x := by
    rw [abs_sub_comm, abs_of_nonneg hdiff_pt.1]
  rw [habs_pt] at htri1
  have h1_le : (1 : ℝ) ≤ 2 * Real.sqrt x * (Real.log x) ^ 2 := by
    have hsq2 : (1.4 : ℝ) ≤ Real.sqrt x := by
      rw [Real.le_sqrt (by norm_num) hx_pos.le]; norm_num; linarith
    have hl6 : (0.65 : ℝ) ≤ Real.log x := by linarith [Real.log_two_gt_d9]
    nlinarith
  linarith

/-- Helper: `C * sqrt y * (log y)^2 <= eps * y` for all sufficiently large `y`. -/
lemma sqrt_log_sq_le_eps_mul (C ε : ℝ) (hC : 0 < C) (hε : 0 < ε) :
    ∃ Y₀ : ℝ, 100 ≤ Y₀ ∧ ∀ y : ℝ, Y₀ ≤ y →
      C * Real.sqrt y * (Real.log y) ^ 2 ≤ ε * y := by
  let K : ℝ := 64 * C / ε
  have hK : 0 < K := by positivity
  refine ⟨max 100 (K ^ 4), le_max_left _ _, ?_⟩
  intro y hy
  have hy100 : 100 ≤ y := le_trans (le_max_left _ _) hy
  have hy_pos : 0 < y := by linarith
  have hlog : Real.log y ≤ 8 * y ^ (1 / 8 : ℝ) := by
    have := log_le_rpow_div hy_pos (show (0 : ℝ) < 1 / 8 by norm_num)
    linarith
  have hlog_nn : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  have hlog_sq : (Real.log y) ^ 2 ≤ 64 * y ^ (1 / 4 : ℝ) := by
    calc (Real.log y) ^ 2 ≤ (8 * y ^ (1 / 8 : ℝ)) ^ 2 := pow_le_pow_left₀ hlog_nn hlog 2
      _ = 64 * (y ^ (1 / 8 : ℝ)) ^ 2 := by ring
      _ = 64 * y ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hy_pos.le]; norm_num
  have hK_le : K ≤ y ^ (1 / 4 : ℝ) := by
    have h1 : K ^ 4 ≤ y := le_trans (le_max_right _ _) hy
    have h2 := Real.rpow_le_rpow (by positivity) (by rwa [← Real.rpow_natCast] at h1 : K ^ (4 : ℝ) ≤ y)
      (show (0 : ℝ) ≤ 1 / 4 by norm_num)
    rw [← Real.rpow_mul hK.le] at h2
    norm_num at h2
    exact h2
  have hsplit : y ^ (1 / 4 : ℝ) * (y ^ (1 / 2 : ℝ) * y ^ (1 / 4 : ℝ)) = y := by
    rw [← Real.rpow_add hy_pos, ← Real.rpow_add hy_pos]; norm_num
  have hfac_nn : 0 ≤ y ^ (1 / 2 : ℝ) * y ^ (1 / 4 : ℝ) := by positivity
  calc C * Real.sqrt y * (Real.log y) ^ 2
      ≤ C * y ^ (1 / 2 : ℝ) * (64 * y ^ (1 / 4 : ℝ)) := by
          rw [Real.sqrt_eq_rpow]; gcongr
    _ = ε * (K * (y ^ (1 / 2 : ℝ) * y ^ (1 / 4 : ℝ))) := by
          dsimp only [K]; field_simp [hε.ne']
    _ ≤ ε * (y ^ (1 / 4 : ℝ) * (y ^ (1 / 2 : ℝ) * y ^ (1 / 4 : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hK_le hfac_nn) hε.le
    _ = ε * y := by rw [hsplit]

/-- Existence of a prime in `(x - h, x]` once `h >= 5 * C * sqrt x * (log x)^2`. -/
lemma exists_prime_in_short_interval {C x h : ℝ} (hC : 0 < C)
    (herr : ∀ t : ℝ, 2 ≤ t → |Chebyshev.theta t - t| ≤ C * Real.sqrt t * (Real.log t) ^ 2)
    (hx : 4 ≤ x) (hh_lo : 5 * C * Real.sqrt x * (Real.log x) ^ 2 ≤ h) (hh_hi : h ≤ x / 2) :
    ∃ q : ℕ, q.Prime ∧ x - h < (q : ℝ) ∧ (q : ℝ) ≤ x := by
  have hx2 : 2 ≤ x := by linarith
  have hxh2 : 2 ≤ x - h := by linarith
  have h1 := (abs_le.mp (herr x hx2)).1
  have h2 := (abs_le.mp (herr (x - h) hxh2)).2
  have hmono_err : C * Real.sqrt (x - h) * (Real.log (x - h)) ^ 2 ≤
      C * Real.sqrt x * (Real.log x) ^ 2 := by
    have hlog_nn : 0 ≤ Real.log (x - h) := Real.log_nonneg (by linarith)
    have hh_nn : 0 ≤ h := by
      have : 0 ≤ C * Real.sqrt x * (Real.log x) ^ 2 := by positivity
      linarith
    have hsq : Real.sqrt (x - h) ≤ Real.sqrt x := Real.sqrt_le_sqrt (by linarith)
    have hlg : Real.log (x - h) ≤ Real.log x := Real.log_le_log (by linarith) (by linarith)
    have hlg2 : (Real.log (x - h)) ^ 2 ≤ (Real.log x) ^ 2 := pow_le_pow_left₀ hlog_nn hlg 2
    exact mul_le_mul (mul_le_mul_of_nonneg_left hsq hC.le) hlg2 (sq_nonneg _) (by positivity)
  have hpos_err : 0 < C * Real.sqrt x * (Real.log x) ^ 2 := by
    have : 0 < Real.log x := Real.log_pos (by linarith)
    positivity
  have hdiff_pos : 0 < Chebyshev.theta x - Chebyshev.theta (x - h) := by linarith
  rw [theta_eq_sum_ite, theta_eq_sum_ite] at hdiff_pos
  have hfl_le : ⌊x - h⌋₊ ≤ ⌊x⌋₊ := Nat.floor_mono (by linarith [hpos_err])
  have hsplit : Finset.Ioc 0 ⌊x⌋₊ = Finset.Ioc 0 ⌊x - h⌋₊ ∪ Finset.Ioc ⌊x - h⌋₊ ⌊x⌋₊ := by
    ext k; simp only [Finset.mem_Ioc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Ioc 0 ⌊x - h⌋₊) (Finset.Ioc ⌊x - h⌋₊ ⌊x⌋₊) := by
    rw [Finset.disjoint_left]; intro k a b; simp only [Finset.mem_Ioc] at a b; omega
  rw [hsplit, Finset.sum_union hdisj, add_sub_cancel_left] at hdiff_pos
  by_contra hnone
  push Not at hnone
  have hsum0 : ∑ k ∈ Finset.Ioc ⌊x - h⌋₊ ⌊x⌋₊,
      (if k.Prime then Real.log (k : ℝ) else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    have hm := Finset.mem_Ioc.mp hk
    have hlt : x - h < (k : ℝ) := (Nat.floor_lt (by linarith)).mp hm.1
    have hle : (k : ℝ) ≤ x := (Nat.le_floor_iff (by linarith)).mp hm.2
    simp [show ¬k.Prime from fun hp => not_lt.mpr hle (hnone k hp hlt)]
  linarith

/-- Dyadic lower bound `theta(y) - theta(y/2) >= y/4` for all large `y`. -/
theorem theta_dyadic_lower (hGRH : GRHProp) :
    ∃ X₁ : ℕ, 100 ≤ X₁ ∧ ∀ y : ℝ, (X₁ : ℝ) ≤ y →
      y / 4 ≤ Chebyshev.theta y - Chebyshev.theta (y / 2) := by
  obtain ⟨C, hC1, herr⟩ := theta_rh_error hGRH
  obtain ⟨Y₀, hY₀, hsmall⟩ := sqrt_log_sq_le_eps_mul C (1 / 8) (by linarith) (by norm_num)
  refine ⟨max 100 (Nat.ceil (2 * Y₀)), le_max_left _ _, ?_⟩
  intro y hy
  have hy_ge : 2 * Y₀ ≤ y :=
    (Nat.le_ceil _).trans ((Nat.cast_le.mpr (le_max_right 100 (Nat.ceil (2 * Y₀)))).trans hy)
  have h1 := (abs_le.mp (herr y (by linarith))).1
  have h2 := (abs_le.mp (herr (y / 2) (by linarith))).2
  have hs1 := hsmall y (by linarith)
  have hs2 := hsmall (y / 2) (by linarith)
  linarith

/-- Prime count lower bound on `(y/10, y]` for all large `y`. -/
theorem prime_count_tenth_lower (hGRH : GRHProp) :
    ∃ X₁ : ℕ, 100 ≤ X₁ ∧ ∀ y : ℝ, (X₁ : ℝ) ≤ y →
      y / (2 * Real.log y) ≤
        (((Finset.Icc 1 ⌊y⌋₊).filter (fun p : ℕ => p.Prime ∧ y / 10 < (p : ℝ))).card : ℝ) := by
  obtain ⟨C, hC1, herr⟩ := theta_rh_error hGRH
  obtain ⟨Y₀, hY₀, hsmall⟩ := sqrt_log_sq_le_eps_mul C (1 / 10) (by linarith) (by norm_num)
  refine ⟨max 100 (Nat.ceil (10 * Y₀)), le_max_left _ _, ?_⟩
  intro y hy
  have hy_ge : 10 * Y₀ ≤ y :=
    (Nat.le_ceil _).trans ((Nat.cast_le.mpr (le_max_right 100 (Nat.ceil (10 * Y₀)))).trans hy)
  have hy_pos : 0 < y := by linarith
  have hlog_pos : 0 < Real.log y := Real.log_pos (by linarith)
  have h1 := (abs_le.mp (herr y (by linarith))).1
  have h2 := (abs_le.mp (herr (y / 10) (by linarith))).2
  have hs1 := hsmall y (by linarith)
  have hs2 := hsmall (y / 10) (by linarith)
  have hth : y / 2 ≤ Chebyshev.theta y - Chebyshev.theta (y / 10) := by linarith
  let Q := (Finset.Icc 1 ⌊y⌋₊).filter (fun p : ℕ => p.Prime ∧ y / 10 < (p : ℝ))
  have hdiff_eq : Chebyshev.theta y - Chebyshev.theta (y / 10) = ∑ p ∈ Q, Real.log (p : ℝ) := by
    rw [theta_eq_sum_ite, theta_eq_sum_ite]
    have hfl : ⌊y / 10⌋₊ ≤ ⌊y⌋₊ := Nat.floor_mono (by linarith)
    have hsplit : Finset.Ioc 0 ⌊y⌋₊ = Finset.Ioc 0 ⌊y / 10⌋₊ ∪ Finset.Ioc ⌊y / 10⌋₊ ⌊y⌋₊ := by
      ext k; simp only [Finset.mem_Ioc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Ioc 0 ⌊y / 10⌋₊) (Finset.Ioc ⌊y / 10⌋₊ ⌊y⌋₊) := by
      rw [Finset.disjoint_left]; intro k a b; simp only [Finset.mem_Ioc] at a b; omega
    rw [hsplit, Finset.sum_union hdisj, add_sub_cancel_left]
    rw [← Finset.sum_filter]
    congr 1
    ext p
    simp only [Q, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hlo, hhi⟩, hp⟩
      exact ⟨⟨by omega, hhi⟩, hp, (Nat.floor_lt (by linarith)).mp hlo⟩
    · rintro ⟨⟨_, hhi⟩, hp, hgt⟩
      exact ⟨⟨(Nat.floor_lt (by linarith)).mpr hgt, hhi⟩, hp⟩
  have hsum_ub : ∑ p ∈ Q, Real.log (p : ℝ) ≤ (Q.card : ℝ) * Real.log y := by
    calc ∑ p ∈ Q, Real.log (p : ℝ)
        ≤ ∑ _p ∈ Q, Real.log y := by
            apply Finset.sum_le_sum; intro p hp
            have hm := Finset.mem_filter.mp hp
            have hpy : (p : ℝ) ≤ y := (Nat.le_floor_iff hy_pos.le).mp (Finset.mem_Icc.mp hm.1).2
            exact Real.log_le_log (by exact_mod_cast hm.2.1.pos) hpy
      _ = (Q.card : ℝ) * Real.log y := by rw [Finset.sum_const, nsmul_eq_mul]
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- Mertens interval lower bound `sum_{X^0.08 < q <= X^0.86} log q / q >= 0.75 * log X`. -/
theorem mertens_interval_lower (hGRH : GRHProp) :
    ∃ X₁ : ℕ, 100 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X →
      (75 / 100 : ℝ) * Real.log (X : ℝ) ≤
        ∑ q ∈ (Finset.Icc 1 X).filter (fun q : ℕ =>
          q.Prime ∧ (X : ℝ) ^ (8 / 100 : ℝ) < (q : ℝ) ∧ (q : ℝ) ≤ (X : ℝ) ^ (86 / 100 : ℝ)),
          Real.log (q : ℝ) / (q : ℝ) := by
  obtain ⟨C, hC1, herr⟩ := theta_rh_error hGRH
  obtain ⟨Y₀, hY₀, hsmall⟩ := sqrt_log_sq_le_eps_mul C (1 / 100) (by linarith) (by norm_num)
  let X₁ : ℕ := max (max 100 (Nat.ceil (Real.exp 60))) (Nat.ceil ((2 * Y₀) ^ 13))
  refine ⟨X₁, le_trans (le_max_left _ _) (le_max_left _ _), ?_⟩
  intro X hX
  have hX100 : 100 ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
  have hXpos : (0 : ℝ) < (X : ℝ) := by positivity
  have hlogX60 : (60 : ℝ) ≤ Real.log (X : ℝ) := by
    have h1 : Real.exp 60 ≤ (X : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX)
    have h2 := Real.log_le_log (Real.exp_pos 60) h1
    rwa [Real.log_exp] at h2
  have hA_ge : 2 * Y₀ ≤ (X : ℝ) ^ (8 / 100 : ℝ) := by
    have h1 : (2 * Y₀) ^ 13 ≤ (X : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right _ _) hX)
    have h2 := Real.rpow_le_rpow (by positivity)
      (by rwa [← Real.rpow_natCast] at h1 : (2 * Y₀) ^ (13 : ℝ) ≤ (X : ℝ))
      (show (0 : ℝ) ≤ 1 / 13 by norm_num)
    rw [← Real.rpow_mul (by positivity)] at h2
    norm_num at h2
    exact h2.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ X))
      (by norm_num))
  set A : ℝ := (X : ℝ) ^ (8 / 100 : ℝ)
  set B : ℝ := (X : ℝ) ^ (86 / 100 : ℝ)
  have hApos : 0 < A := Real.rpow_pos_of_pos hXpos _
  have hBpos : 0 < B := Real.rpow_pos_of_pos hXpos _
  have hBX : B ≤ (X : ℝ) := by
    calc B = (X : ℝ) ^ (86 / 100 : ℝ) := rfl
      _ ≤ (X : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ X)) (by norm_num)
      _ = (X : ℝ) := Real.rpow_one _
  set M₁ : ℕ := ⌊A⌋₊
  set M₂ : ℕ := ⌊B⌋₊
  have hM₁_ge : Y₀ ≤ (M₁ : ℝ) := by
    have := Nat.lt_floor_add_one A
    linarith
  have hA_lt_B : 2 * A ≤ B := by
    have h1 : (2 : ℝ) ≤ (X : ℝ) ^ (78 / 100 : ℝ) := by
      have hlog : Real.log 2 ≤ (78 / 100 : ℝ) * Real.log (X : ℝ) := by
        linarith [Real.log_two_lt_d9]
      calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
        _ ≤ Real.exp ((78 / 100 : ℝ) * Real.log (X : ℝ)) := Real.exp_le_exp.mpr hlog
        _ = (X : ℝ) ^ (78 / 100 : ℝ) := by rw [Real.rpow_def_of_pos hXpos]; congr 1; ring
    calc 2 * A ≤ (X : ℝ) ^ (78 / 100 : ℝ) * (X : ℝ) ^ (8 / 100 : ℝ) :=
            mul_le_mul_of_nonneg_right h1 hApos.le
      _ = B := by dsimp only [B]; rw [← Real.rpow_add hXpos]; norm_num
  have hM₁_lt_M₂ : M₁ + 1 ≤ M₂ := by
    have h1 : (M₁ : ℝ) ≤ A := Nat.floor_le hApos.le
    have h2 : (M₁ + 1 : ℕ) ≤ M₂ := by
      apply Nat.le_floor
      push_cast
      linarith
    exact h2
  have hM₂_le_X : M₂ ≤ X := Nat.floor_le_of_le (by exact_mod_cast hBX)
  let f (k : ℕ) : ℝ := if k.Prime then Real.log (k : ℝ) else 0
  have hS_eq : ∀ k : ℕ, ∑ j ∈ Finset.Icc 1 k, f j = Chebyshev.theta (k : ℝ) := fun k => by
    rw [theta_eq_sum_ite, Nat.floor_natCast,
      show Finset.Ioc 0 k = Finset.Icc 1 k from (Finset.Icc_succ_left_eq_Ioc 0 k).symm]
  have hsum_eq : ∑ q ∈ (Finset.Icc 1 X).filter (fun q : ℕ => q.Prime ∧ A < (q : ℝ) ∧ (q : ℝ) ≤ B),
      Real.log (q : ℝ) / (q : ℝ) = ∑ k ∈ Finset.Icc (M₁ + 1) M₂, f k / (k : ℝ) := by
    have hset : (Finset.Icc 1 X).filter (fun q : ℕ => q.Prime ∧ A < (q : ℝ) ∧ (q : ℝ) ≤ B) =
        (Finset.Icc (M₁ + 1) M₂).filter Nat.Prime := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨_, hqp, hqA, hqB⟩
        exact ⟨⟨Nat.succ_le_of_lt ((Nat.floor_lt hApos.le).mpr hqA),
          (Nat.le_floor_iff hBpos.le).mpr hqB⟩, hqp⟩
      · rintro ⟨⟨hlo, hhi⟩, hqp⟩
        exact ⟨⟨by omega, hhi.trans hM₂_le_X⟩, hqp,
          (Nat.floor_lt hApos.le).mp (by omega), (Nat.le_floor_iff hBpos.le).mp hhi⟩
    rw [hset, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k _; dsimp only [f]; split_ifs <;> simp
  rw [hsum_eq, abel_sum_inv f hM₁_lt_M₂]
  have hS_bounds : ∀ k : ℕ, M₁ ≤ k →
      (99 / 100 : ℝ) * (k : ℝ) ≤ Chebyshev.theta (k : ℝ) ∧
        Chebyshev.theta (k : ℝ) ≤ (101 / 100 : ℝ) * (k : ℝ) := by
    intro k hk
    have hky : Y₀ ≤ (k : ℝ) := hM₁_ge.trans (by exact_mod_cast hk)
    have he := abs_le.mp (herr (k : ℝ) (by linarith))
    have hs := hsmall (k : ℝ) hky
    constructor <;> linarith
  have ht1 : (99 / 100 : ℝ) ≤ (∑ j ∈ Finset.Icc 1 M₂, f j) / (M₂ : ℝ) := by
    rw [hS_eq, le_div_iff₀ (Nat.cast_pos.mpr (by omega))]
    exact (hS_bounds M₂ (by omega)).1
  have ht2 : (∑ j ∈ Finset.Icc 1 M₁, f j) / ((M₁ : ℝ) + 1) ≤ 101 / 100 := by
    rw [hS_eq, div_le_iff₀ (by positivity)]
    have h := (hS_bounds M₁ le_rfl).2
    linarith
  have ht3 : (99 / 100 : ℝ) * (Real.log ((M₂ : ℝ) + 1) - Real.log ((M₁ : ℝ) + 2)) ≤
      ∑ k ∈ Finset.Icc (M₁ + 1) (M₂ - 1),
        (∑ j ∈ Finset.Icc 1 k, f j) / ((k : ℝ) * ((k : ℝ) + 1)) := by
    calc (99 / 100 : ℝ) * (Real.log ((M₂ : ℝ) + 1) - Real.log ((M₁ : ℝ) + 2))
        ≤ (99 / 100 : ℝ) * ∑ k ∈ Finset.Icc (M₁ + 1) (M₂ - 1), (1 : ℝ) / ((k : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left (log_le_sum_inv_succ hM₁_lt_M₂) (by norm_num)
      _ = ∑ k ∈ Finset.Icc (M₁ + 1) (M₂ - 1), (99 / 100 : ℝ) * (1 / ((k : ℝ) + 1)) :=
            Finset.mul_sum ..
      _ ≤ _ := by
            apply Finset.sum_le_sum; intro k hk
            have hk_ge : M₁ ≤ k := by have := (Finset.mem_Icc.mp hk).1; omega
            have hk_pos : (0 : ℝ) < (k : ℝ) := by
              have : 1 ≤ k := by have := (Finset.mem_Icc.mp hk).1; omega
              positivity
            have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
            rw [hS_eq, le_div_iff₀ (mul_pos hk_pos hk1_pos)]
            have heq : (99 / 100 : ℝ) * (1 / ((k : ℝ) + 1)) * ((k : ℝ) * ((k : ℝ) + 1)) =
                (99 / 100 : ℝ) * (k : ℝ) := by field_simp [hk1_pos.ne']
            linarith [(hS_bounds k hk_ge).1]
  have hlog_diff : (78 / 100 : ℝ) * Real.log (X : ℝ) - Real.log 2 ≤
      Real.log ((M₂ : ℝ) + 1) - Real.log ((M₁ : ℝ) + 2) := by
    have hB_lt : B ≤ (M₂ : ℝ) + 1 := (Nat.lt_floor_add_one B).le
    have hM1_le : (M₁ : ℝ) + 2 ≤ 2 * A := by
      have := Nat.floor_le hApos.le
      linarith
    have hlogB : Real.log B ≤ Real.log ((M₂ : ℝ) + 1) := Real.log_le_log hBpos hB_lt
    have hlogA : Real.log ((M₁ : ℝ) + 2) ≤ Real.log (2 * A) := Real.log_le_log (by positivity) hM1_le
    rw [Real.log_rpow hXpos] at hlogB
    rw [Real.log_mul (by norm_num) hApos.ne', Real.log_rpow hXpos] at hlogA
    linarith
  have hl2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  nlinarith

end PointwiseTheta

section SelbergMeanSquare

open GoldbachShortInterval

/-- General-`delta` Selberg L2 moment for `psi((1 + delta) * y) - psi(y) - delta * y`
derived directly from the public theorems of `Conjectures.Goldbach.RhShortIntervalLarge`. -/
theorem psi_moment_general_delta (hRH : RiemannHypothesis) {Y δ : ℝ}
    (hY : 1100000000000000000 ≤ Y)
    (hδ_lo : (Real.log Y) ^ 2 / Y ≤ δ)
    (hδ_hi : δ ≤ 1 / 10000000000000) :
    (∫ y : ℝ in Y / 100..Y,
      (Chebyshev.psi ((1 + δ) * y) - Chebyshev.psi y - δ * y) ^ 2) ≤
      5 * δ * Y ^ 2 * (Real.log Y) ^ 2 := by
  have hY_pos : 0 < Y := by linarith
  have hlogY_ge2 : (2 : ℝ) ≤ Real.log Y := by
    have hexp2 : Real.exp 2 ≤ Y := by
      have he : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      have hp : (Real.exp 1) ^ 2 ≤ (3 : ℝ) ^ 2 := pow_le_pow_left₀ (Real.exp_pos 1).le he 2
      rw [← Real.exp_nat_mul] at hp
      norm_num at hp; linarith
    have := Real.log_le_log (Real.exp_pos 2) hexp2
    rwa [Real.log_exp] at this
  have hlogY_pos : 0 < Real.log Y := by linarith
  have hδ_pos : 0 < δ := lt_of_lt_of_le (by positivity) hδ_lo
  have hδ_mul_Y : (Real.log Y) ^ 2 ≤ δ * Y := (div_le_iff₀ hY_pos).mp hδ_lo
  have hlog_cmp : Real.log (2.0001 / δ) ≤ Real.log Y := by
    apply Real.log_le_log (by positivity)
    rw [div_le_iff₀ hδ_pos]
    nlinarith
  have hlog_lo : 30 ≤ Real.log (2.0001 / δ) := spectral_log_lower hδ_pos hδ_hi
  obtain ⟨u, v, hul, hvl, hu, hv, hsafe, hH⟩ := exists_smoothed_contour_heights hRH
  let S (n : ℕ) : Finset ℂ := smoothedZeroCut (u n) (v n)
  let η : ℝ := 1 / (4 * Y)
  have hη_pos : 0 < η := by dsimp only [η]; positivity
  have hη_hi : η ≤ 1 / 1000 := by
    dsimp only [η]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  let P (n : ℕ) (y : ℝ) : ℂ := smoothedZeroPolynomial (S n) δ η y
  let L (y : ℝ) : ℂ := smoothedZeroLimit η δ y
  have hP_cont : ∀ n, Continuous (P n) := fun n =>
    smoothedZeroPolynomial_continuous (S n) δ η (fun _ hz => (mem_smoothedZeroCut.mp hz).1)
  have hP_energy : ∀ n, (∫ y : ℝ in (1 : ℝ)..Y, ‖P n y‖ ^ 2) ≤
      2.23 * δ * (Real.log Y) ^ 2 * Y ^ 2 := by
    intro n
    have hS_valid : ∀ ρ ∈ S n, 0 < ρ.re ∧ ρ.re < 1 ∧ riemannZeta ρ = 0 := by
      intro ρ hρ
      obtain ⟨hr, _, _, hz⟩ := mem_smoothedZeroCut.mp hρ
      exact ⟨by linarith, by linarith, hz⟩
    let C := zetaZeroCopies (S n)
    let a (i : (_ : ℂ) × ℕ) : ℂ := zeroIncrementWeight δ i.1 * perronSmoothingFactor η i.1
    let w (i : (_ : ℂ) × ℕ) : ℝ := ∑ j ∈ C, zeroPoissonKernel (i.1.im - j.1.im)
    let A (i : (_ : ℂ) × ℕ) : ℝ := zeroIncrementMajorant δ i.1.im
    have hrC : ∀ i ∈ C, i.1.re = 1 / 2 := fun i hi =>
      (mem_smoothedZeroCut.mp (Finset.mem_sigma.mp hi).1).1
    have heq : ∀ y : ℝ, P n y = ∑ i ∈ C, a i * (y : ℂ) ^ i.1 := fun y => by
      dsimp only [P, a, C]
      change smoothedZeroPolynomial (S n) δ η y =
        ∑ i ∈ zetaZeroCopies (S n),
          (fun ρ => zeroIncrementWeight δ ρ * perronSmoothingFactor η ρ * (y : ℂ) ^ ρ) i.1
      rw [sum_zetaZeroCopies (S n)
        (fun ρ => zeroIncrementWeight δ ρ * perronSmoothingFactor η ρ * (y : ℂ) ^ ρ)]
      simp only [nsmul_eq_mul, smoothedZeroPolynomial]
    have hφ := critical_line_physical_energy_le C a (fun i => i.1) hrC (by linarith : 1 ≤ Y)
    simp_rw [← heq] at hφ
    have hW : ∀ i, 0 ≤ w i := fun i => Finset.sum_nonneg fun j _ => zeroPoissonKernel_nonneg _
    have hsmall : δ ≤ (10 : ℝ) ^ (-13 : ℤ) := by norm_num at hδ_hi ⊢; exact hδ_hi
    have ha : ∀ i ∈ C, ‖a i‖ ^ 2 ≤ 1.001 ^ 2 * A i ^ 2 := by
      intro i hi
      have h1 := zeroIncrementWeight_norm_le hδ_pos.le hsmall (hrC i hi)
      have h2 := critical_smoothingFactor_norm hη_pos hη_hi (hrC i hi)
      have hm := mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)
      change ‖zeroIncrementWeight δ i.1 * perronSmoothingFactor η i.1‖ ^ 2 ≤ _
      rw [norm_mul, ← mul_pow, mul_comm (1.001 : ℝ)]
      exact pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hm 2
    -- Apply public spectral_increment_majorant_le_cumulative + spectral_layer_total
    let T : ℝ := 2.0001 / δ
    have hT_pos : 0 < T := by dsimp only [T]; positivity
    have hT_ge : 2 * 10 ^ 13 ≤ T := (le_div_iff₀ hδ_pos).2 (by linarith)
    let Pcum (k : ℕ) : ℝ := ((2 : ℝ) ^ (k + 1) * T / 3) * (Real.log ((2 : ℝ) ^ (k + 1) * T)) ^ 2
    have hPcum : ∀ k : ℕ,
        (∑ i ∈ C.filter (fun i => |i.1.im| ≤ (2 : ℝ) ^ (k + 1) * T), w i) ≤ Pcum k := by
      intro k
      apply poisson_weighted_count_from_rows C (fun i => i.1.im)
        (fun _ hU _ ht => riemannZeta_copies_poisson_row hRH (S n) hS_valid hU ht)
      exact hT_ge.trans (le_mul_of_one_le_left hT_pos.le (one_le_pow₀ (by norm_num)))
    have hser : Summable (fun k : ℕ => (1 / 4 : ℝ) ^ k * Pcum k) := by
      have heqn : (fun k : ℕ => (1 / 4 : ℝ) ^ k * Pcum k) = layerMajorant T := by
        funext k; simp only [Pcum, layerMajorant, mul_assoc]
      rw [heqn]
      exact layerMajorant_summable hT_pos hlog_lo
    have hspec : (∑ i ∈ C, A i ^ 2 * w i) ≤ 2.22 * δ * (Real.log T) ^ 2 := by
      apply (spectral_increment_majorant_le_cumulative C (fun i => i.1.im) w hδ_pos hT_pos
        (by dsimp only [T]; field_simp [hδ_pos.ne']) (fun i _ => hW i) Pcum hPcum hser).trans
      simpa only [Pcum, layerMajorant, mul_assoc, T] using spectral_layer_total hδ_pos hδ_hi
    have hb : (∑ i ∈ C, ‖a i‖ ^ 2 * w i) ≤ 1.001 ^ 2 * (2.22 * δ * (Real.log Y) ^ 2) := calc
      ∑ i ∈ C, ‖a i‖ ^ 2 * w i
          ≤ ∑ i ∈ C, 1.001 ^ 2 * (A i ^ 2 * w i) := Finset.sum_le_sum fun i hi => by
              rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (ha i hi) (hW i)
      _ = 1.001 ^ 2 * ∑ i ∈ C, A i ^ 2 * w i := (Finset.mul_sum ..).symm
      _ ≤ 1.001 ^ 2 * (2.22 * δ * (Real.log Y) ^ 2) :=
          mul_le_mul_of_nonneg_left
            (hspec.trans (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (by linarith) hlog_cmp 2) (by positivity)))
            (by positivity)
    change (∫ y : ℝ in (1 : ℝ)..Y, ‖P n y‖ ^ 2) ≤ Y ^ 2 * ∑ i ∈ C, ‖a i‖ ^ 2 * w i at hφ
    apply hφ.trans ((mul_le_mul_of_nonneg_left hb (sq_nonneg Y)).trans ?_)
    nlinarith [mul_nonneg (mul_nonneg hδ_pos.le (sq_nonneg (Real.log Y))) (sq_nonneg Y)]
  have hlocal := smoothedZeroPolynomial_ae_input hRH hY hδ_pos.le (by linarith : δ ≤ 1)
    hul hvl hu hv hsafe zeta_logDeriv_left_bound
    (fun y hy => (hH hη_pos hδ_pos.le (show 1 ≤ y by linarith [hy.1])).1)
    (fun y hy => (hH hη_pos hδ_pos.le (show 1 ≤ y by linarith [hy.1])).2)
  -- Fatou's lemma on Ioc (Y/100) Y
  let t : ℝ := Y / 100
  have ht1 : 1 ≤ t := by dsimp only [t]; linarith
  have htY : t ≤ Y := by dsimp only [t]; linarith
  let μ : Measure ℝ := volume.restrict (Set.Ioc t Y)
  let E (y : ℝ) : ℝ := Chebyshev.psi ((1 + δ) * y) - Chebyshev.psi y - δ * y
  let err : ℝ := 0.5 * (Real.log Y) ^ 2
  let G (n : ℕ) (y : ℝ) : ℝ := 2 * ‖P n y‖ ^ 2 + 2 * err ^ 2
  let Bnd : ℝ := 5 * δ * Y ^ 2 * (Real.log Y) ^ 2
  have hBnd_nn : 0 ≤ Bnd := by dsimp only [Bnd]; positivity
  have hG_cont : ∀ n, Continuous (G n) := fun n => by
    dsimp only [G]; exact ((hP_cont n).norm.pow 2 |>.const_mul 2).add continuous_const
  have hG_int : ∀ n, ∫ y, G n y ∂μ ≤ Bnd := by
    intro n
    change (∫ y in Set.Ioc t Y, G n y) ≤ Bnd
    rw [← intervalIntegral.integral_of_le htY]
    have hi1 : IntervalIntegrable (fun y => 2 * ‖P n y‖ ^ 2) volume t Y :=
      (((hP_cont n).norm.pow 2).const_mul 2).intervalIntegrable t Y
    have hi2 : IntervalIntegrable (fun _ => 2 * err ^ 2) volume t Y := intervalIntegrable_const
    dsimp only [G]
    rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul]
    have hdom : (∫ y in t..Y, ‖P n y‖ ^ 2) ≤ 2.23 * δ * (Real.log Y) ^ 2 * Y ^ 2 :=
      (intervalIntegral.integral_mono_interval ht1 htY le_rfl
        (Eventually.of_forall fun _ => sq_nonneg _)
        (((hP_cont n).norm.pow 2).intervalIntegrable 1 Y)).trans (hP_energy n)
    have hpen : (Y - t) * (2 * err ^ 2) ≤ 0.5 * δ * Y ^ 2 * (Real.log Y) ^ 2 := by
      have h1 : (Y - t) * (2 * err ^ 2) ≤ Y * (0.5 * (Real.log Y) ^ 4) := by
        dsimp only [err, t]; nlinarith [sq_nonneg ((Real.log Y) ^ 2)]
      have h2 : Y * (0.5 * (Real.log Y) ^ 4) = 0.5 * ((Real.log Y) ^ 2) * (Y * (Real.log Y) ^ 2) := by
        ring
      have h3 : 0.5 * ((Real.log Y) ^ 2) * (Y * (Real.log Y) ^ 2) ≤
          0.5 * (δ * Y) * (Y * (Real.log Y) ^ 2) := by
        gcongr
      nlinarith
    dsimp only [Bnd]
    nlinarith [mul_nonneg (mul_nonneg hδ_pos.le (sq_nonneg Y)) (sq_nonneg (Real.log Y))]
  have hae : ∀ᵐ y ∂μ, ENNReal.ofReal (E y ^ 2) ≤
      Filter.liminf (fun n => ENNReal.ofReal (G n y)) atTop := by
    rw [← restrict_Ioc_eq_restrict_Icc] at hlocal
    filter_upwards [hlocal] with y hy
    have htend : Tendsto (fun n => ENNReal.ofReal (G n y)) atTop
        (𝓝 (ENNReal.ofReal (2 * ‖L y‖ ^ 2 + 2 * err ^ 2))) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (((hy.1.norm.pow 2).const_mul 2).add_const _)
    rw [htend.liminf_eq]
    apply ENNReal.ofReal_le_ofReal
    have htri : |E y| ≤ ‖L y‖ + err := calc
      |E y| = ‖((E y : ℝ) : ℂ)‖ := by simp
      _ = ‖(((E y : ℝ) : ℂ) + L y) - L y‖ := by rw [add_sub_cancel_right]
      _ ≤ ‖((E y : ℝ) : ℂ) + L y‖ + ‖L y‖ := norm_sub_le _ _
      _ ≤ err + ‖L y‖ := by
        have h2 : ‖((E y : ℝ) : ℂ) + L y‖ ≤ err := hy.2
        linarith
      _ = ‖L y‖ + err := by ring
    have hsq := pow_le_pow_left₀ (abs_nonneg _) htri 2
    rw [sq_abs] at hsq
    nlinarith [sq_nonneg (‖L y‖ - err)]
  have hlint_le : ∫⁻ y, ENNReal.ofReal (E y ^ 2) ∂μ ≤ ENNReal.ofReal Bnd := by
    calc ∫⁻ y, ENNReal.ofReal (E y ^ 2) ∂μ
        ≤ ∫⁻ y, Filter.liminf (fun n => ENNReal.ofReal (G n y)) atTop ∂μ :=
            MeasureTheory.lintegral_mono_ae hae
      _ ≤ Filter.liminf (fun n => ∫⁻ y, ENNReal.ofReal (G n y) ∂μ) atTop :=
            MeasureTheory.lintegral_liminf_le fun n =>
              (ENNReal.continuous_ofReal.comp (hG_cont n)).measurable
      _ ≤ ENNReal.ofReal Bnd := by
            apply Filter.liminf_le_of_le ⟨0, Eventually.of_forall fun _ => bot_le⟩
            intro b hb
            obtain ⟨n, hn⟩ := hb.exists
            refine hn.trans ?_
            rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal
              ((hG_cont n).intervalIntegrable t Y).1
              (Eventually.of_forall fun _ => by dsimp only [G]; positivity)]
            exact ENNReal.ofReal_le_ofReal (hG_int n)
  have hE_int : Integrable (fun y => E y ^ 2) μ :=
    (psi_increment_sq_intervalIntegrable δ t Y).1
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hE_int
    (Eventually.of_forall fun _ => sq_nonneg _)] at hlint_le
  rw [intervalIntegral.integral_of_le htY]
  exact (ENNReal.ofReal_le_ofReal_iff hBnd_nn).mp hlint_le

/-- L1 bound for the non-prime-power difference `(psi - theta)` increment on `[Y / 2, Y]`. -/
private lemma nonprime_diff_bound {Y δ : ℝ} (hY : 1100000000000000000 ≤ Y)
    (hδ_pos : 0 < δ) (hδ_le1 : δ ≤ 1) :
    ∃ D : ℝ → ℝ, Integrable D (volume.restrict (Set.Ioc (Y / 2) Y)) ∧
      (∀ y : ℝ, 0 ≤ D y) ∧
      (∀ y ∈ Set.Icc (Y / 2) Y, D y =
        (Chebyshev.psi ((1 + δ) * y) - Chebyshev.psi y) -
          (Chebyshev.theta ((1 + δ) * y) - Chebyshev.theta y)) ∧
      (∫ y in Set.Ioc (Y / 2) Y, D y) ≤ 8 * δ * Y * Real.sqrt Y := by
  let Snp := (Finset.Icc 1 ⌊2 * Y⌋₊).filter (fun k => ¬ k.Prime)
  let gk (k : ℕ) (y : ℝ) : ℝ :=
    (Set.Ico ((k : ℝ) / (1 + δ)) (k : ℝ)).indicator (fun _ => ArithmeticFunction.vonMangoldt k) y
  let D (y : ℝ) : ℝ := ∑ k ∈ Snp, gk k y
  have hgk_int : ∀ k : ℕ, Integrable (gk k) (volume.restrict (Set.Ioc (Y / 2) Y)) := fun k => by
    dsimp only [gk]
    exact (integrableOn_const (hs := measure_Ioc_lt_top.ne)).indicator measurableSet_Ico
  have hD_int_able : Integrable D (volume.restrict (Set.Ioc (Y / 2) Y)) :=
    integrable_finset_sum' Snp gk fun k _ => hgk_int k
  have hD_eq : ∀ y ∈ Set.Icc (Y / 2) Y,
      D y = (Chebyshev.psi ((1 + δ) * y) - Chebyshev.psi y) -
        (Chebyshev.theta ((1 + δ) * y) - Chebyshev.theta y) := by
    intro y hy
    have hy0 : 0 ≤ y := by linarith [hy.1]
    have h1y_le : (1 + δ) * y ≤ 2 * Y := by nlinarith [hy.2]
    have hfl_le : ⌊(1 + δ) * y⌋₊ ≤ ⌊2 * Y⌋₊ := Nat.floor_mono h1y_le
    have hfl_mono : ⌊y⌋₊ ≤ ⌊(1 + δ) * y⌋₊ := Nat.floor_mono (by nlinarith [hy.1])
    have hpsi_diff : Chebyshev.psi ((1 + δ) * y) - Chebyshev.psi y =
        ∑ k ∈ Finset.Ioc ⌊y⌋₊ ⌊(1 + δ) * y⌋₊, ArithmeticFunction.vonMangoldt k := by
      rw [Chebyshev.psi, Chebyshev.psi]
      have hs : Finset.Ioc 0 ⌊(1 + δ) * y⌋₊ =
          Finset.Ioc 0 ⌊y⌋₊ ∪ Finset.Ioc ⌊y⌋₊ ⌊(1 + δ) * y⌋₊ := by
        ext k; simp only [Finset.mem_Ioc, Finset.mem_union]; omega
      have hd : Disjoint (Finset.Ioc 0 ⌊y⌋₊) (Finset.Ioc ⌊y⌋₊ ⌊(1 + δ) * y⌋₊) := by
        rw [Finset.disjoint_left]; intro k a b; simp only [Finset.mem_Ioc] at a b; omega
      rw [hs, Finset.sum_union hd, add_sub_cancel_left]
    have htheta_diff : Chebyshev.theta ((1 + δ) * y) - Chebyshev.theta y =
        ∑ k ∈ Finset.Ioc ⌊y⌋₊ ⌊(1 + δ) * y⌋₊,
          if k.Prime then Real.log (k : ℝ) else 0 := by
      rw [theta_eq_sum_ite, theta_eq_sum_ite]
      have hs : Finset.Ioc 0 ⌊(1 + δ) * y⌋₊ =
          Finset.Ioc 0 ⌊y⌋₊ ∪ Finset.Ioc ⌊y⌋₊ ⌊(1 + δ) * y⌋₊ := by
        ext k; simp only [Finset.mem_Ioc, Finset.mem_union]; omega
      have hd : Disjoint (Finset.Ioc 0 ⌊y⌋₊) (Finset.Ioc ⌊y⌋₊ ⌊(1 + δ) * y⌋₊) := by
        rw [Finset.disjoint_left]; intro k a b; simp only [Finset.mem_Ioc] at a b; omega
      rw [hs, Finset.sum_union hd, add_sub_cancel_left]
    rw [hpsi_diff, htheta_diff, ← Finset.sum_sub_distrib]
    have hsub_term : ∀ k : ℕ,
        ArithmeticFunction.vonMangoldt k - (if k.Prime then Real.log (k : ℝ) else 0) =
          if ¬ k.Prime then ArithmeticFunction.vonMangoldt k else 0 := fun k => by
      by_cases hp : k.Prime
      · simp [hp, ArithmeticFunction.vonMangoldt_apply_prime hp]
      · simp [hp]
    simp_rw [hsub_term, ← Finset.sum_filter]
    dsimp only [D, gk]
    have hgk_ite : ∀ k ∈ Snp,
        (Set.Ico ((k : ℝ) / (1 + δ)) (k : ℝ)).indicator
          (fun _ => ArithmeticFunction.vonMangoldt k) y =
        if k ∈ (Finset.Ioc ⌊y⌋₊ ⌊(1 + δ) * y⌋₊).filter (fun k => ¬ k.Prime) then
          ArithmeticFunction.vonMangoldt k else 0 := by
      intro k hk
      have hknp : ¬ k.Prime := (Finset.mem_filter.mp hk).2
      rw [Set.indicator_apply]
      congr 1
      apply propext
      simp only [Set.mem_Ico, Finset.mem_filter, Finset.mem_Ioc]
      have h1d_pos : 0 < 1 + δ := by linarith
      have h1y_nn : 0 ≤ (1 + δ) * y := mul_nonneg h1d_pos.le hy0
      constructor
      · rintro ⟨h1, h2⟩
        have hk_le : (k : ℝ) ≤ (1 + δ) * y := by
          have := (div_le_iff₀ h1d_pos).mp h1; linarith
        exact ⟨⟨(Nat.floor_lt hy0).mpr h2, (Nat.le_floor_iff h1y_nn).mpr hk_le⟩, hknp⟩
      · rintro ⟨⟨h1, h2⟩, _⟩
        have hk_le : (k : ℝ) ≤ (1 + δ) * y := (Nat.le_floor_iff h1y_nn).mp h2
        exact ⟨(div_le_iff₀ h1d_pos).mpr (by linarith), (Nat.floor_lt hy0).mp h1⟩
    rw [Finset.sum_congr rfl hgk_ite, ← Finset.sum_filter]
    congr 1
    ext k
    simp only [Snp, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    constructor
    · rintro ⟨_, h1, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨⟨hlo, hhi⟩, hnp⟩; exact ⟨⟨⟨by omega, hhi.trans hfl_le⟩, hnp⟩, ⟨hlo, hhi⟩, hnp⟩
  have hD_int : (∫ y in Set.Ioc (Y / 2) Y, D y) ≤ 8 * δ * Y * Real.sqrt Y := by
    have hpt_sum : ∑ k ∈ Snp, ArithmeticFunction.vonMangoldt k =
        Chebyshev.psi (2 * Y) - Chebyshev.theta (2 * Y) := by
      rw [Chebyshev.psi, theta_eq_sum_ite, ← Finset.sum_sub_distrib,
        show Finset.Ioc 0 ⌊2 * Y⌋₊ = Finset.Icc 1 ⌊2 * Y⌋₊ from
          (Finset.Icc_succ_left_eq_Ioc 0 _).symm]
      rw [show Snp = (Finset.Icc 1 ⌊2 * Y⌋₊).filter (fun k => ¬ k.Prime) from rfl,
        Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro k _
      by_cases hp : k.Prime
      · simp [hp, ArithmeticFunction.vonMangoldt_apply_prime hp]
      · simp [hp]
    have hpt_ub : Chebyshev.psi (2 * Y) - Chebyshev.theta (2 * Y) ≤ 4 * Real.sqrt Y := by
      have hpt := Conjectures.Goldbach.ExplicitPsiSubTheta (2 * Y) (by linarith)
      dsimp only at hpt
      rw [Conjectures.Goldbach.ExplicitPsiSubTheta_aux.psi_sum_eq_chebyshev,
        Conjectures.Goldbach.ExplicitPsiSubTheta_aux.theta_sum_eq_chebyshev] at hpt
      have h2Y_pos : 0 < 2 * Y := by linarith
      have hlog : Real.log (2 * Y) ≤ 12 * (2 * Y) ^ (1 / 12 : ℝ) := by
        have := log_le_rpow_div h2Y_pos (show (0 : ℝ) < 1 / 12 by norm_num)
        linarith
      have h24 : (24 : ℝ) ≤ (2 * Y) ^ (1 / 12 : ℝ) := by
        have h1 : (24 : ℝ) ^ (12 : ℝ) ≤ 2 * Y := by norm_num; linarith
        have h2 := Real.rpow_le_rpow (by positivity) h1 (show (0 : ℝ) ≤ 1 / 12 by norm_num)
        rw [← Real.rpow_mul (by positivity)] at h2
        norm_num at h2
        exact h2
      have hterm2 : 2 * (2 * Y) ^ (1 / 3 : ℝ) * Real.log (2 * Y) ≤ Real.sqrt (2 * Y) := by
        calc 2 * (2 * Y) ^ (1 / 3 : ℝ) * Real.log (2 * Y)
            ≤ 2 * (2 * Y) ^ (1 / 3 : ℝ) * (12 * (2 * Y) ^ (1 / 12 : ℝ)) := by gcongr
          _ = 24 * (2 * Y) ^ (5 / 12 : ℝ) := by
              rw [show 2 * (2 * Y) ^ (1 / 3 : ℝ) * (12 * (2 * Y) ^ (1 / 12 : ℝ)) =
                24 * ((2 * Y) ^ (1 / 3 : ℝ) * (2 * Y) ^ (1 / 12 : ℝ)) by ring,
                ← Real.rpow_add h2Y_pos]; norm_num
          _ ≤ (2 * Y) ^ (1 / 12 : ℝ) * (2 * Y) ^ (5 / 12 : ℝ) := by gcongr
          _ = Real.sqrt (2 * Y) := by
              rw [← Real.rpow_add h2Y_pos, Real.sqrt_eq_rpow]; norm_num
      have hlog4 : Real.log 4 ≤ 1.4 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
        linarith [Real.log_two_lt_d9]
      have hsq2 : Real.sqrt (2 * Y) ≤ 1.5 * Real.sqrt Y := by
        rw [Real.sqrt_mul (by norm_num)]
        have : Real.sqrt 2 ≤ 1.5 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
        nlinarith [Real.sqrt_nonneg Y]
      nlinarith [hpt.2, Real.sqrt_nonneg (2 * Y)]
    dsimp only [D]
    rw [integral_finset_sum' Snp gk fun k _ => hgk_int k]
    calc ∑ k ∈ Snp, ∫ y in Set.Ioc (Y / 2) Y, gk k y
        ≤ ∑ k ∈ Snp, ArithmeticFunction.vonMangoldt k * (2 * δ * Y) := by
            apply Finset.sum_le_sum; intro k hk
            have hk_le : (k : ℝ) ≤ 2 * Y :=
              (Nat.le_floor_iff (by linarith)).mp (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).2
            have hvk_nn : 0 ≤ ArithmeticFunction.vonMangoldt k :=
              ArithmeticFunction.vonMangoldt_nonneg
            have hgle : ∫ y in Set.Ioc (Y / 2) Y, gk k y ≤
                ∫ y, gk k y := by
              apply MeasureTheory.setIntegral_le_integral
              · dsimp only [gk]
                exact (integrableOn_const (hs := by
                  rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)).integrable_indicator
                  measurableSet_Ico
              · exact Eventually.of_forall fun y =>
                  Set.indicator_nonneg (fun _ _ => hvk_nn) y
            have hfull : ∫ y, gk k y =
                ((k : ℝ) - (k : ℝ) / (1 + δ)) * ArithmeticFunction.vonMangoldt k := by
              dsimp only [gk]
              rw [MeasureTheory.integral_indicator measurableSet_Ico,
                MeasureTheory.setIntegral_const, smul_eq_mul,
                Measure.real, Real.volume_Ico, ENNReal.toReal_ofReal (by
                  have hkn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
                  have : (k : ℝ) / (1 + δ) ≤ (k : ℝ) := div_le_self hkn (by linarith)
                  linarith)]
            have hlen : (k : ℝ) - (k : ℝ) / (1 + δ) ≤ 2 * δ * Y := by
              have h1 : (k : ℝ) - (k : ℝ) / (1 + δ) = (k : ℝ) * δ / (1 + δ) := by
                field_simp [(show (1 : ℝ) + δ ≠ 0 by linarith)]; ring
              rw [h1]
              calc (k : ℝ) * δ / (1 + δ) ≤ (k : ℝ) * δ :=
                    div_le_self (by positivity) (by linarith)
                _ ≤ (2 * Y) * δ := by gcongr
                _ = 2 * δ * Y := by ring
            calc ∫ y in Set.Ioc (Y / 2) Y, gk k y ≤ ∫ y, gk k y := hgle
              _ = ((k : ℝ) - (k : ℝ) / (1 + δ)) * ArithmeticFunction.vonMangoldt k := hfull
              _ ≤ (2 * δ * Y) * ArithmeticFunction.vonMangoldt k := by gcongr
              _ = ArithmeticFunction.vonMangoldt k * (2 * δ * Y) := mul_comm _ _
      _ = (∑ k ∈ Snp, ArithmeticFunction.vonMangoldt k) * (2 * δ * Y) :=
            (Finset.sum_mul ..).symm
      _ ≤ (4 * Real.sqrt Y) * (2 * δ * Y) := by rw [hpt_sum]; gcongr
      _ = 8 * δ * Y * Real.sqrt Y := by ring
  have hD_nn : ∀ y : ℝ, 0 ≤ D y := fun y => Finset.sum_nonneg fun k _ =>
    Set.indicator_nonneg (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg) y
  exact ⟨D, hD_int_able, hD_nn, hD_eq, hD_int⟩

/-- Single dyadic prime-poor measure bound on `[Y / 2, Y]`. -/
lemma bad_short_interval_measure_dyadic (hRH : RiemannHypothesis) {Y h : ℝ}
    (hY : 1100000000000000000 ≤ Y)
    (hh_lo : (Real.log Y) ^ 2 ≤ h)
    (hh_hi : h ≤ Y / 10000000000000)
    {U : Set ℝ} (hUm : MeasurableSet U) (hUsub : U ⊆ Set.Icc (Y / 2) Y)
    (hUbad : ∀ y ∈ U, Chebyshev.theta (y + h) - Chebyshev.theta y < h / 4) :
    (volume U).toReal ≤ 64 * Real.sqrt Y + 320 * Y * (Real.log Y) ^ 2 / h := by
  have hY_pos : 0 < Y := by linarith
  have hlogY_pos : 0 < Real.log Y := Real.log_pos (by linarith)
  have hh_pos : 0 < h := lt_of_lt_of_le (sq_pos_of_pos hlogY_pos) hh_lo
  set δ : ℝ := h / Y with hδ_def
  have hδ_pos : 0 < δ := div_pos hh_pos hY_pos
  have hδ_lo : (Real.log Y) ^ 2 / Y ≤ δ := div_le_div_of_nonneg_right hh_lo hY_pos.le
  have hδ_hi : δ ≤ 1 / 10000000000000 := by
    rw [hδ_def, div_le_div_iff₀ hY_pos (by norm_num)]; linarith
  have hδ_le1 : δ ≤ 1 := by linarith
  have hδY : δ * Y = h := div_mul_cancel₀ h hY_pos.ne'
  -- Step 1: L2 bound for E(y) = psi((1+δ)y) - psi(y) - δ y on Ioc (Y/2) Y
  let E (y : ℝ) : ℝ := Chebyshev.psi ((1 + δ) * y) - Chebyshev.psi y - δ * y
  have hE_int_full : (∫ y in Y / 100..Y, E y ^ 2) ≤ 5 * δ * Y ^ 2 * (Real.log Y) ^ 2 :=
    psi_moment_general_delta hRH hY hδ_lo hδ_hi
  have hE_int : (∫ y in Set.Ioc (Y / 2) Y, E y ^ 2) ≤ 5 * δ * Y ^ 2 * (Real.log Y) ^ 2 := by
    rw [← intervalIntegral.integral_of_le (by linarith : Y / 2 ≤ Y)]
    exact (intervalIntegral.integral_mono_interval (by linarith : Y / 100 ≤ Y / 2)
      (by linarith : Y / 2 ≤ Y) le_rfl (Eventually.of_forall fun _ => sq_nonneg _)
      (psi_increment_sq_intervalIntegrable δ (Y / 100) Y)).trans hE_int_full
  -- Step 2: L1 bound for non-prime-power difference D(y) on Ioc (Y/2) Y
  obtain ⟨D, hD_int_able, hD_nn_all, hD_eq, hD_int⟩ := nonprime_diff_bound hY hδ_pos hδ_le1
  -- Step 3: Combined Markov via indicator inequality on U ∩ Ioc (Y/2) Y
  have hvol_eq : volume U = volume (U ∩ Set.Ioc (Y / 2) Y) := by
    apply le_antisymm
    · have hsub : U ⊆ (U ∩ Set.Ioc (Y / 2) Y) ∪ {Y / 2} := by
        intro y hy
        rcases eq_or_lt_of_le (hUsub hy).1 with rfl | hgt
        · exact Or.inr rfl
        · exact Or.inl ⟨hy, hgt, (hUsub hy).2⟩
      calc volume U ≤ volume ((U ∩ Set.Ioc (Y / 2) Y) ∪ {Y / 2}) := measure_mono hsub
        _ ≤ volume (U ∩ Set.Ioc (Y / 2) Y) + volume ({Y / 2} : Set ℝ) := measure_union_le _ _
        _ = volume (U ∩ Set.Ioc (Y / 2) Y) := by simp
    · exact measure_mono Set.inter_subset_left
  have hpt_markov : ∀ y ∈ Set.Ioc (Y / 2) Y,
      U.indicator (fun _ => (1 : ℝ)) y ≤
        (8 / h) * D y + (64 / h ^ 2) * E y ^ 2 := by
    intro y hy
    have hD_nn : 0 ≤ D y := hD_nn_all y
    have hE_nn : 0 ≤ E y ^ 2 := sq_nonneg _
    by_cases hyU : y ∈ U
    · rw [Set.indicator_of_mem hyU]
      have hbad := hUbad y hyU
      have h1y : (1 + δ) * y ≤ y + h := by nlinarith [hy.2, hδY]
      have hth_δ : Chebyshev.theta ((1 + δ) * y) - Chebyshev.theta y < h / 4 := by
        have := Chebyshev.theta_mono h1y
        linarith
      have hδy : h / 2 ≤ δ * y := by nlinarith [hy.1, hδY]
      have hDy := hD_eq y ⟨hy.1.le, hy.2⟩
      by_cases hcase : h / 8 ≤ D y
      · have h1 : (1 : ℝ) ≤ (8 / h) * D y := by
          rw [show (8 / h) * D y = D y / (h / 8) by ring]
          exact (one_le_div (by positivity)).mpr hcase
        have h2 : 0 ≤ (64 / h ^ 2) * E y ^ 2 := by positivity
        linarith
      · have hE_neg : E y ≤ -(h / 8) := by
          dsimp only [E]; linarith
        have hE_sq : (h / 8) ^ 2 ≤ E y ^ 2 := by nlinarith
        have h2 : (1 : ℝ) ≤ (64 / h ^ 2) * E y ^ 2 := by
          have : (64 / h ^ 2) * (h / 8) ^ 2 = 1 := by rw [show (64 / h ^ 2) * (h / 8) ^ 2 = (h / h) ^ 2 by ring, div_self hh_pos.ne', one_pow]
          nlinarith [show 0 ≤ 64 / h ^ 2 by positivity]
        have h1 : 0 ≤ (8 / h) * D y := by positivity
        linarith
    · rw [Set.indicator_of_notMem hyU]; positivity
  have hind_int : Integrable (U.indicator (fun _ => (1 : ℝ)))
      (volume.restrict (Set.Ioc (Y / 2) Y)) :=
    (integrableOn_const (hs := measure_Ioc_lt_top.ne)).indicator hUm
  have hrhs_int : Integrable (fun y => (8 / h) * D y + (64 / h ^ 2) * E y ^ 2)
      (volume.restrict (Set.Ioc (Y / 2) Y)) :=
    (hD_int_able.const_mul (8 / h)).add
      ((psi_increment_sq_intervalIntegrable δ (Y / 2) Y).1.const_mul (64 / h ^ 2))
  have hmono := MeasureTheory.integral_mono_ae hind_int hrhs_int
    ((ae_restrict_mem measurableSet_Ioc).mono hpt_markov)
  rw [MeasureTheory.integral_indicator hUm, Measure.restrict_restrict hUm,
    MeasureTheory.setIntegral_const, smul_eq_mul, mul_one, Measure.real,
    ← hvol_eq] at hmono
  rw [MeasureTheory.integral_add (hD_int_able.const_mul _)
    ((psi_increment_sq_intervalIntegrable δ (Y / 2) Y).1.const_mul _),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at hmono
  have ht1 : (8 / h) * ∫ y in Set.Ioc (Y / 2) Y, D y ≤ 64 * Real.sqrt Y := by
    calc (8 / h) * ∫ y in Set.Ioc (Y / 2) Y, D y
        ≤ (8 / h) * (8 * δ * Y * Real.sqrt Y) :=
            mul_le_mul_of_nonneg_left hD_int (by positivity)
      _ = 64 * Real.sqrt Y := by
          have hh0 : h ≠ 0 := hh_pos.ne'
          calc (8 / h) * (8 * δ * Y * Real.sqrt Y) = 64 * (δ * Y / h) * Real.sqrt Y := by ring
            _ = 64 * (h / h) * Real.sqrt Y := by rw [hδY]
            _ = 64 * Real.sqrt Y := by rw [div_self hh0, mul_one]
  have ht2 : (64 / h ^ 2) * ∫ y in Set.Ioc (Y / 2) Y, E y ^ 2 ≤
      320 * Y * (Real.log Y) ^ 2 / h := by
    calc (64 / h ^ 2) * ∫ y in Set.Ioc (Y / 2) Y, E y ^ 2
        ≤ (64 / h ^ 2) * (5 * δ * Y ^ 2 * (Real.log Y) ^ 2) :=
            mul_le_mul_of_nonneg_left hE_int (by positivity)
      _ = 320 * Y * (Real.log Y) ^ 2 / h := by
            have hh0 : h ≠ 0 := hh_pos.ne'
            calc (64 / h ^ 2) * (5 * δ * Y ^ 2 * (Real.log Y) ^ 2)
                = 320 * ((δ * Y) / h) * Y * (Real.log Y) ^ 2 / h := by ring
              _ = 320 * (h / h) * Y * (Real.log Y) ^ 2 / h := by rw [hδY]
              _ = 320 * Y * (Real.log Y) ^ 2 / h := by rw [div_self hh0, mul_one]
  linarith

/-- Full-range prime-poor measure bound on `[A, B]` by dyadic induction. -/
theorem bad_short_interval_measure (hRH : RiemannHypothesis) {A B h : ℝ}
    (hA : 1100000000000000000 ≤ A) (hAB : A ≤ B)
    (hh_lo : (Real.log B) ^ 2 ≤ h) (hh_hi : h ≤ A / 10000000000000)
    {U : Set ℝ} (hUm : MeasurableSet U) (hUsub : U ⊆ Set.Icc A B)
    (hUbad : ∀ y ∈ U, Chebyshev.theta (y + h) - Chebyshev.theta y < h / 4) :
    (volume U).toReal ≤ 256 * Real.sqrt B + 640 * B * (Real.log B) ^ 2 / h := by
  have haux : ∀ (k : ℕ) (B : ℝ), A ≤ B → B ≤ (2 : ℝ) ^ k * A →
      (Real.log B) ^ 2 ≤ h →
      ∀ (U : Set ℝ), MeasurableSet U → U ⊆ Set.Icc A B →
        (∀ y ∈ U, Chebyshev.theta (y + h) - Chebyshev.theta y < h / 4) →
        (volume U).toReal ≤ 256 * Real.sqrt B + 640 * B * (Real.log B) ^ 2 / h := by
    intro k
    induction k with
    | zero =>
      intro B hAB' hBA hlogB U _ hUs _
      have hBeq : B = A := by norm_num at hBA; linarith
      subst B
      have hvol0 : volume U = 0 :=
        measure_mono_null hUs (by rw [Set.Icc_self, Real.volume_singleton])
      rw [hvol0, ENNReal.toReal_zero]
      have hh_pos : 0 < h :=
        lt_of_lt_of_le (sq_pos_of_pos (Real.log_pos (by linarith))) hlogB
      positivity
    | succ k ih =>
      intro B hAB' hBk hlogB U hUm' hUs hUb
      have hB_ge : 1100000000000000000 ≤ B := hA.trans hAB'
      have hh_hi_B : h ≤ B / 10000000000000 := hh_hi.trans (by linarith)
      by_cases hsmall : B ≤ 2 * A
      · have hsub_dy : U ⊆ Set.Icc (B / 2) B := fun y hy =>
          ⟨by linarith [(hUs hy).1], (hUs hy).2⟩
        have hdy := bad_short_interval_measure_dyadic hRH hB_ge hlogB hh_hi_B hUm' hsub_dy hUb
        have h1 : 0 ≤ Real.sqrt B := Real.sqrt_nonneg B
        have hh_pos : 0 < h := lt_of_lt_of_le (sq_pos_of_pos (Real.log_pos (by linarith))) hlogB
        have h2 : 0 ≤ B * (Real.log B) ^ 2 / h := by positivity
        have h3 : 320 * B * (Real.log B) ^ 2 / h = 320 * (B * (Real.log B) ^ 2 / h) := by ring
        have h4 : 640 * B * (Real.log B) ^ 2 / h = 640 * (B * (Real.log B) ^ 2 / h) := by ring
        linarith
      · have h2AB : 2 * A < B := lt_of_not_ge hsmall
        let U₁ := U ∩ Set.Icc A (B / 2)
        let U₂ := U ∩ Set.Icc (B / 2) B
        have hU₁_m : MeasurableSet U₁ := hUm'.inter measurableSet_Icc
        have hU₂_m : MeasurableSet U₂ := hUm'.inter measurableSet_Icc
        have hcov : U ⊆ U₁ ∪ U₂ := fun y hy => by
          by_cases hmid : y ≤ B / 2
          · exact Or.inl ⟨hy, (hUs hy).1, hmid⟩
          · exact Or.inr ⟨hy, le_of_not_ge hmid, (hUs hy).2⟩
        have hfin₁ : volume U₁ ≠ ⊤ :=
          (measure_mono Set.inter_subset_right).trans_lt measure_Icc_lt_top |>.ne
        have hfin₂ : volume U₂ ≠ ⊤ :=
          (measure_mono Set.inter_subset_right).trans_lt measure_Icc_lt_top |>.ne
        have hvol_sum : (volume U).toReal ≤ (volume U₁).toReal + (volume U₂).toReal := by
          rw [← ENNReal.toReal_add hfin₁ hfin₂]
          exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin₁, hfin₂⟩)
            ((measure_mono hcov).trans (measure_union_le U₁ U₂))
        have hlog_half : Real.log (B / 2) ≤ Real.log B :=
          Real.log_le_log (by linarith) (by linarith)
        have hlog_half_nn : 0 ≤ Real.log (B / 2) := Real.log_nonneg (by linarith)
        have hlog_half_sq : (Real.log (B / 2)) ^ 2 ≤ (Real.log B) ^ 2 :=
          pow_le_pow_left₀ hlog_half_nn hlog_half 2
        have hBk' : B / 2 ≤ (2 : ℝ) ^ k * A := by
          rw [pow_succ'] at hBk; linarith
        have h1 := ih (B / 2) (by linarith) hBk' (hlog_half_sq.trans hlogB)
          U₁ hU₁_m Set.inter_subset_right (fun y hy => hUb y hy.1)
        have h2 := bad_short_interval_measure_dyadic hRH hB_ge hlogB hh_hi_B
          hU₂_m Set.inter_subset_right (fun y hy => hUb y hy.1)
        have hsqrt_comb : 256 * Real.sqrt (B / 2) + 64 * Real.sqrt B ≤ 256 * Real.sqrt B := by
          have hsq : 256 * Real.sqrt (B / 2) ≤ 192 * Real.sqrt B := by
            have hB0 : 0 ≤ B := by linarith
            rw [Real.sqrt_div hB0]
            have hinv : (256 : ℝ) / Real.sqrt 2 ≤ 192 := by
              rw [div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
              have : (4 / 3 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt (by norm_num) (by norm_num) |>.mpr
                (by norm_num)
              linarith
            calc 256 * (Real.sqrt B / Real.sqrt 2)
                = (256 / Real.sqrt 2) * Real.sqrt B := by ring
              _ ≤ 192 * Real.sqrt B := mul_le_mul_of_nonneg_right hinv (Real.sqrt_nonneg B)
          linarith
        have hh_pos : 0 < h := lt_of_lt_of_le (sq_pos_of_pos (Real.log_pos (by linarith))) hlogB
        have hmain_comb : 640 * (B / 2) * (Real.log (B / 2)) ^ 2 / h +
            320 * B * (Real.log B) ^ 2 / h ≤ 640 * B * (Real.log B) ^ 2 / h := by
          have hle : 640 * (B / 2) * (Real.log (B / 2)) ^ 2 / h ≤
              320 * B * (Real.log B) ^ 2 / h := by
            have hmul : 640 * (B / 2) = 320 * B := by ring
            rw [hmul]; gcongr
          have hadd : 320 * B * (Real.log B) ^ 2 / h + 320 * B * (Real.log B) ^ 2 / h = 640 * B * (Real.log B) ^ 2 / h := by ring
          linarith
        linarith
  have hApos : 0 < A := by linarith
  let k : ℕ := ⌊B / A⌋₊ + 1
  have hBk : B ≤ (2 : ℝ) ^ k * A := by
    have h1 : B / A < (k : ℝ) := by dsimp only [k]; push_cast; exact Nat.lt_floor_add_one (B / A)
    have h2 : (k : ℝ) ≤ (2 : ℝ) ^ k := by
      exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
    have h3 : B / A ≤ (2 : ℝ) ^ k := h1.le.trans h2
    exact (div_le_iff₀ hApos).mp h3
  exact haux k B hAB hBk hh_lo U hUm hUsub hUbad

/-- Cardinality bound for pairwise disjoint length-`w` bad half-open intervals in `[A, B]`. -/
theorem disjoint_Ico_card_bound (hRH : RiemannHypothesis) {ι : Type*}
    (S : Finset ι) (f : ι → ℝ) {w A B h : ℝ} (hw : 0 < w)
    (hA : 1100000000000000000 ≤ A) (hAB : A ≤ B)
    (hh_lo : (Real.log B) ^ 2 ≤ h) (hh_hi : h ≤ A / 10000000000000)
    (hsub : ∀ i ∈ S, A ≤ f i ∧ f i + w ≤ B)
    (hdisj : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → f i + w ≤ f j ∨ f j + w ≤ f i)
    (hbad : ∀ i ∈ S, ∀ y ∈ Set.Ico (f i) (f i + w),
      Chebyshev.theta (y + h) - Chebyshev.theta y < h / 4) :
    (S.card : ℝ) * w ≤ 256 * Real.sqrt B + 640 * B * (Real.log B) ^ 2 / h := by
  let U : Set ℝ := ⋃ i ∈ S, Set.Ico (f i) (f i + w)
  have hUm : MeasurableSet U := Finset.measurableSet_biUnion S fun _ _ => measurableSet_Ico
  have hUsub : U ⊆ Set.Icc A B := by
    intro y hy
    rcases Set.mem_iUnion₂.mp hy with ⟨i, hi, hyi⟩
    exact ⟨(hsub i hi).1.trans hyi.1, hyi.2.le.trans (hsub i hi).2⟩
  have hUbad : ∀ y ∈ U, Chebyshev.theta (y + h) - Chebyshev.theta y < h / 4 := by
    intro y hy
    rcases Set.mem_iUnion₂.mp hy with ⟨i, hi, hyi⟩
    exact hbad i hi y hyi
  have hpw : Set.PairwiseDisjoint (S : Set ι) (fun i => Set.Ico (f i) (f i + w)) := by
    intro i hi j hj hne
    rw [Function.onFun, Set.disjoint_left]
    intro y hyi hyj
    rcases hdisj i hi j hj hne with h1 | h2 <;> linarith [hyi.1, hyi.2, hyj.1, hyj.2]
  have hvol : volume U = ∑ i ∈ S, volume (Set.Ico (f i) (f i + w)) :=
    MeasureTheory.measure_biUnion_finset hpw fun _ _ => measurableSet_Ico
  have hvol_eq : (volume U).toReal = (S.card : ℝ) * w := by
    rw [hvol]
    have hterm : ∀ i ∈ S, volume (Set.Ico (f i) (f i + w)) = ENNReal.ofReal w := fun i _ => by
      rw [Real.volume_Ico, show f i + w - f i = w by ring]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
      ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal hw.le]
  rw [← hvol_eq]
  exact bad_short_interval_measure hRH hA hAB hh_lo hh_hi hUm hUsub hUbad

end SelbergMeanSquare

end Conjectures.Erdos.P374Aux
