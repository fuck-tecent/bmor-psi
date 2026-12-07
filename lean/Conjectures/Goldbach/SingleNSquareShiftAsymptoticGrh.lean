import Mathlib
import Conjectures.Goldbach.SingleNSmoothQuadraticPoisson
import Conjectures.Goldbach.SingleNGallagherMajorArcGrh
import Conjectures.Goldbach.SingleNMajorMainAndSieveL2
import Conjectures.Goldbach.SingleNSquareShiftFiveHalvesGrh

/-!
# GRH Asymptotic for Single-N Smooth Quadratic-Shift Goldbach Averages

Proves `Conjectures.Goldbach.SingleNSquareShiftAsymptoticGrh`:
under GRH, for arbitrary smooth nonnegative compactly-supported weights `W` on `[1/5, 4/5]`
and `φ` on `[1/2, 1]`, uniformly for even `N ≥ N₀` and `(log N)^2 ≤ M ≤ N^(1/4)`,
  `|∑_{m=1}^M φ(m/M) R_W(N - 2 m^2) - c_W N ∑_{m=1}^M φ(m/M) S_gold(N - 2 m^2)| ≤ C N (log N)^(5/4) √M`.

Proof outline:
1. Choose major-arc cutoff `R₀ = ⌊M / (10 √(log N))⌋₊` and decompose the circle integral
   `∫₀¹ P_W(α)^2 S_φ(2α) e(-Nα) dα` into major-arc main term, major-arc replacement error,
   and minor-arc error using `SingleNSquareShiftFiveHalvesGrhAux.major_minor_integral_split`.
2. Minor arc: Dirichlet approximation + `SingleNSmoothQuadraticPoisson` + Parseval gives
   `O(N (log N)^(5/4) √M)`.
3. Major-arc replacement: quadratic term via `SingleNGallagherMajorArcGrh` gives
   `O(N (log N)^(5/4) √M)`; cross term split at `Δ₁ = M / N` using
   `SingleNMajorMainAndSieveSingleNMajorMainAndSieveL2Aux.norm_V_le` gives `O(N (log N) √M)`.
4. Major-arc main term: `major_arc_rc_sum_eq` + `major_arc_repl_err_le` + Lipschitz Riemann
   sum `|J₀ - c_W N| ≤ 2 KW0 KW1` reduces to the truncated singular series `S_{R₀}(N - 2 m^2)`.
5. Singular-series tail `r > R₀`: exact Euler product convergence to `S_gold(N - 2 m^2)` and
   uniform finite-`Y` tail bound using Rankin (`g ≤ M`) plus a squarefree divisor lemma in
   `(M^(2/3), M]` (`g > M`), yielding `O(N (log N) √M)`.
-/

open scoped BigOperators
open Complex MeasureTheory Filter Topology
open Conjectures.Goldbach

namespace Conjectures.Goldbach.SingleNSquareShiftAsymptoticGrhAux

noncomputable section

/-! ## Section 1: Generic Parseval, circle identity, and three-way split -/

private lemma parseval_P_W_le {W : ℝ → ℝ} {KW0 : ℝ} (hKW0 : 0 ≤ KW0)
    (hWbdd : ∀ x : ℝ, |W x| ≤ KW0) (N : ℕ) (hN : 2 ≤ N) :
    intervalIntegral (fun α : ℝ => ‖SingleNSquareShiftFiveHalvesGrhAux.P_sum W N α‖ ^ 2) 0 1 volume ≤
      2 * KW0 ^ 2 * (N : ℝ) * Real.log (N : ℝ) := by
  have hpar := SingleNSquareShiftFiveHalvesGrhAux.parseval_trig_sum N (fun n => W ((n : ℝ) / (N : ℝ)) * SingleNSquareShiftFiveHalvesGrhAux.θw n)
  have hsum : ∑ n ∈ Finset.Icc 1 N, (W ((n : ℝ) / (N : ℝ)) * SingleNSquareShiftFiveHalvesGrhAux.θw n) ^ 2 ≤
      KW0 ^ 2 * (Real.log (N : ℝ) * ∑ n ∈ Finset.Icc 1 N, SingleNSquareShiftFiveHalvesGrhAux.θw n) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn => ?_
    have hnN : n ≤ N := (Finset.mem_Icc.mp hn).2
    have hθnn : 0 ≤ SingleNSquareShiftFiveHalvesGrhAux.θw n := by
      unfold SingleNSquareShiftFiveHalvesGrhAux.θw; split_ifs with hp
      · exact Real.log_nonneg (by exact_mod_cast hp.one_le)
      · exact le_rfl
    have hθle : SingleNSquareShiftFiveHalvesGrhAux.θw n ≤ Real.log (N : ℝ) := by
      unfold SingleNSquareShiftFiveHalvesGrhAux.θw; split_ifs with hp
      · exact Real.log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast hnN)
      · exact Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
    have hWsq : W ((n : ℝ) / (N : ℝ)) ^ 2 ≤ KW0 ^ 2 := by
      have h1 := hWbdd ((n : ℝ) / (N : ℝ))
      nlinarith [abs_nonneg (W ((n : ℝ) / (N : ℝ))), sq_abs (W ((n : ℝ) / (N : ℝ)))]
    have hθsq : SingleNSquareShiftFiveHalvesGrhAux.θw n ^ 2 ≤ Real.log (N : ℝ) * SingleNSquareShiftFiveHalvesGrhAux.θw n := by
      rw [sq]; exact mul_le_mul_of_nonneg_right hθle hθnn
    calc (W ((n : ℝ) / (N : ℝ)) * SingleNSquareShiftFiveHalvesGrhAux.θw n) ^ 2
        = W ((n : ℝ) / (N : ℝ)) ^ 2 * SingleNSquareShiftFiveHalvesGrhAux.θw n ^ 2 := by ring
      _ ≤ KW0 ^ 2 * (Real.log (N : ℝ) * SingleNSquareShiftFiveHalvesGrhAux.θw n) :=
          mul_le_mul hWsq hθsq (sq_nonneg _) (sq_nonneg _)
  have hlog : ∑ n ∈ Finset.Icc 1 N, SingleNSquareShiftFiveHalvesGrhAux.θw n ≤ 2 * (N : ℝ) := by
    have h1 := SingleNSquareShiftFiveHalvesGrhAux.sum_log_primes_le N
    have heq : ∑ n ∈ Finset.Icc 1 N, SingleNSquareShiftFiveHalvesGrhAux.θw n =
        ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log (p : ℝ) := by
      rw [Finset.sum_filter]; rfl
    rw [heq]; exact h1
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  calc intervalIntegral (fun α : ℝ => ‖SingleNSquareShiftFiveHalvesGrhAux.P_sum W N α‖ ^ 2) 0 1 volume
      = ∑ n ∈ Finset.Icc 1 N, (W ((n : ℝ) / (N : ℝ)) * SingleNSquareShiftFiveHalvesGrhAux.θw n) ^ 2 := hpar
    _ ≤ KW0 ^ 2 * (Real.log (N : ℝ) * ∑ n ∈ Finset.Icc 1 N, SingleNSquareShiftFiveHalvesGrhAux.θw n) := hsum
    _ ≤ KW0 ^ 2 * (Real.log (N : ℝ) * (2 * (N : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog hlogN_nn) (sq_nonneg _)
    _ = 2 * KW0 ^ 2 * (N : ℝ) * Real.log (N : ℝ) := by ring

private lemma parseval_Marc_W_le {W : ℝ → ℝ} {KW0 : ℝ} (hKW0 : 0 ≤ KW0)
    (hWbdd : ∀ x : ℝ, |W x| ≤ KW0) (N q : ℕ) (hq : 1 ≤ q)
    (Δ : ℝ) (hΔ0 : 0 ≤ Δ) (hΔhalf : Δ ≤ 1 / 2) :
    intervalIntegral (fun β : ℝ => ‖SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q β‖ ^ 2) (-Δ) Δ volume ≤
      KW0 ^ 2 * (N : ℝ) / (Nat.totient q : ℝ) ^ 2 := by
  have hphi_pos : (0 : ℝ) < (Nat.totient q : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  have hmu_le : |((ArithmeticFunction.moebius q : ℤ) : ℝ)| ≤ 1 := by
    by_cases hsq : Squarefree q
    · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]; push_cast
      rw [abs_pow, abs_neg, abs_one, one_pow]
    · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]; simp
  have hVpar : intervalIntegral (fun β : ℝ =>
      ‖∑ n ∈ Finset.Icc 1 N, (W ((n : ℝ) / (N : ℝ)) : ℂ) * SingleNSquareShiftFiveHalvesGrhAux.e ((n : ℝ) * β)‖ ^ 2)
      0 1 volume = ∑ n ∈ Finset.Icc 1 N, W ((n : ℝ) / (N : ℝ)) ^ 2 := by
    simpa [Complex.ofReal_mul] using SingleNSquareShiftFiveHalvesGrhAux.parseval_trig_sum N (fun n => W ((n : ℝ) / (N : ℝ)))
  have hVper : Function.Periodic (fun β : ℝ =>
      ‖∑ n ∈ Finset.Icc 1 N, (W ((n : ℝ) / (N : ℝ)) : ℂ) * SingleNSquareShiftFiveHalvesGrhAux.e ((n : ℝ) * β)‖ ^ 2) 1 := by
    intro β
    refine congrArg (· ^ 2) (congrArg norm (Finset.sum_congr rfl fun n _ => ?_))
    have : (n : ℝ) * (β + 1) = (n : ℝ) * β + ((n : ℤ) : ℝ) := by push_cast; ring
    rw [this, SingleNSquareShiftFiveHalvesGrhAux.e_add_int]
  have hVcont : Continuous (fun β : ℝ =>
      ‖∑ n ∈ Finset.Icc 1 N, (W ((n : ℝ) / (N : ℝ)) : ℂ) * SingleNSquareShiftFiveHalvesGrhAux.e ((n : ℝ) * β)‖ ^ 2) := by
    refine (continuous_norm.comp ?_).pow 2
    exact SingleNSquareShiftFiveHalvesGrhAux.cont_finset_sum _ fun n _ =>
      continuous_const.mul (SingleNSquareShiftFiveHalvesGrhAux.e_continuous.comp (continuous_const.mul continuous_id))
  have hV_half : intervalIntegral (fun β : ℝ =>
      ‖∑ n ∈ Finset.Icc 1 N, (W ((n : ℝ) / (N : ℝ)) : ℂ) * SingleNSquareShiftFiveHalvesGrhAux.e ((n : ℝ) * β)‖ ^ 2)
      (-Δ) Δ volume ≤ KW0 ^ 2 * (N : ℝ) := by
    have hshift := hVper.intervalIntegral_add_eq (-1 / 2 : ℝ) 0
    have h1 : intervalIntegral (fun β : ℝ =>
        ‖∑ n ∈ Finset.Icc 1 N, (W ((n : ℝ) / (N : ℝ)) : ℂ) * SingleNSquareShiftFiveHalvesGrhAux.e ((n : ℝ) * β)‖ ^ 2)
        (-1 / 2) (1 / 2) volume = ∑ n ∈ Finset.Icc 1 N, W ((n : ℝ) / (N : ℝ)) ^ 2 := by
      have : (-1 / 2 : ℝ) + 1 = 1 / 2 := by ring
      rw [← this, hshift, zero_add, hVpar]
    have hle1 : intervalIntegral (fun β : ℝ =>
        ‖∑ n ∈ Finset.Icc 1 N, (W ((n : ℝ) / (N : ℝ)) : ℂ) * SingleNSquareShiftFiveHalvesGrhAux.e ((n : ℝ) * β)‖ ^ 2)
        (-Δ) Δ volume ≤
      intervalIntegral (fun β : ℝ =>
        ‖∑ n ∈ Finset.Icc 1 N, (W ((n : ℝ) / (N : ℝ)) : ℂ) * SingleNSquareShiftFiveHalvesGrhAux.e ((n : ℝ) * β)‖ ^ 2)
        (-1 / 2) (1 / 2) volume := by
      have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
        (hVcont.intervalIntegrable (-1 / 2) (-Δ) (μ := volume)) (hVcont.intervalIntegrable (-Δ) Δ (μ := volume))
      have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
        (hVcont.intervalIntegrable (-1 / 2) Δ (μ := volume)) (hVcont.intervalIntegrable Δ (1 / 2) (μ := volume))
      have ha : 0 ≤ intervalIntegral (fun β : ℝ =>
          ‖∑ n ∈ Finset.Icc 1 N, (W ((n : ℝ) / (N : ℝ)) : ℂ) * SingleNSquareShiftFiveHalvesGrhAux.e ((n : ℝ) * β)‖ ^ 2)
          (-1 / 2) (-Δ) volume := intervalIntegral.integral_nonneg (by linarith) fun _ _ => sq_nonneg _
      have hb : 0 ≤ intervalIntegral (fun β : ℝ =>
          ‖∑ n ∈ Finset.Icc 1 N, (W ((n : ℝ) / (N : ℝ)) : ℂ) * SingleNSquareShiftFiveHalvesGrhAux.e ((n : ℝ) * β)‖ ^ 2)
          Δ (1 / 2) volume := intervalIntegral.integral_nonneg (by linarith) fun _ _ => sq_nonneg _
      linarith
    have hWsum : ∑ n ∈ Finset.Icc 1 N, W ((n : ℝ) / (N : ℝ)) ^ 2 ≤ KW0 ^ 2 * (N : ℝ) := by
      calc ∑ n ∈ Finset.Icc 1 N, W ((n : ℝ) / (N : ℝ)) ^ 2
          ≤ ∑ _n ∈ Finset.Icc 1 N, KW0 ^ 2 := Finset.sum_le_sum fun n _ => by
            have h := hWbdd ((n : ℝ) / (N : ℝ))
            nlinarith [abs_nonneg (W ((n : ℝ) / (N : ℝ))), sq_abs (W ((n : ℝ) / (N : ℝ)))]
        _ = KW0 ^ 2 * (N : ℝ) := by simp [Nat.card_Icc, mul_comm]
    linarith
  have hpt : ∀ β : ℝ, ‖SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q β‖ ^ 2 ≤
      (1 / (Nat.totient q : ℝ) ^ 2) *
        ‖∑ n ∈ Finset.Icc 1 N, (W ((n : ℝ) / (N : ℝ)) : ℂ) * SingleNSquareShiftFiveHalvesGrhAux.e ((n : ℝ) * β)‖ ^ 2 := by
    intro β
    unfold SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hphi_pos, mul_pow, div_pow]
    have hmsq : |((ArithmeticFunction.moebius q : ℤ) : ℝ)| ^ 2 ≤ 1 := by
      nlinarith [abs_nonneg ((ArithmeticFunction.moebius q : ℤ) : ℝ)]
    have hfrac : |((ArithmeticFunction.moebius q : ℤ) : ℝ)| ^ 2 / (Nat.totient q : ℝ) ^ 2 ≤
        1 / (Nat.totient q : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right hmsq (sq_nonneg _)
    exact mul_le_mul_of_nonneg_right hfrac (sq_nonneg _)
  have hMcont : Continuous (fun β : ℝ => ‖SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q β‖ ^ 2) :=
    (continuous_norm.comp (SingleNSquareShiftFiveHalvesGrhAux.M_arc_continuous W N q)).pow 2
  calc intervalIntegral (fun β : ℝ => ‖SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q β‖ ^ 2) (-Δ) Δ volume
      ≤ intervalIntegral (fun β : ℝ => (1 / (Nat.totient q : ℝ) ^ 2) *
          ‖∑ n ∈ Finset.Icc 1 N, (W ((n : ℝ) / (N : ℝ)) : ℂ) * SingleNSquareShiftFiveHalvesGrhAux.e ((n : ℝ) * β)‖ ^ 2)
          (-Δ) Δ volume :=
        intervalIntegral.integral_mono_on (by linarith) (hMcont.intervalIntegrable _ _)
          ((continuous_const.mul hVcont).intervalIntegrable _ _) fun β _ => hpt β
    _ = (1 / (Nat.totient q : ℝ) ^ 2) * intervalIntegral (fun β : ℝ =>
          ‖∑ n ∈ Finset.Icc 1 N, (W ((n : ℝ) / (N : ℝ)) : ℂ) * SingleNSquareShiftFiveHalvesGrhAux.e ((n : ℝ) * β)‖ ^ 2)
          (-Δ) Δ volume := intervalIntegral.integral_const_mul _ _
    _ ≤ (1 / (Nat.totient q : ℝ) ^ 2) * (KW0 ^ 2 * (N : ℝ)) :=
        mul_le_mul_of_nonneg_left hV_half (by positivity)
    _ = KW0 ^ 2 * (N : ℝ) / (Nat.totient q : ℝ) ^ 2 := by ring

private lemma circle_identity_W (W φ : ℝ → ℝ) (N M : ℕ) (hMN : 2 * M ^ 2 < N) :
    (intervalIntegral (fun α : ℝ =>
      SingleNSquareShiftFiveHalvesGrhAux.P_sum W N α ^ 2 * SingleNSquareShiftFiveHalvesGrhAux.S_phi_fn φ M (2 * α) * SingleNSquareShiftFiveHalvesGrhAux.e (-(N : ℝ) * α))
      0 1 volume).re =
    ∑ m ∈ Finset.Icc 1 M, φ ((m : ℝ) / (M : ℝ)) * SingleNSquareShiftFiveHalvesGrhAux.R_W_fn W N (N - 2 * m ^ 2) := by
  let a : ℕ → ℝ := fun n => W ((n : ℝ) / (N : ℝ)) * SingleNSquareShiftFiveHalvesGrhAux.θw n
  have ha0 : a 0 = 0 := by simp [a, SingleNSquareShiftFiveHalvesGrhAux.θw]
  have hexpand : ∀ α : ℝ,
      SingleNSquareShiftFiveHalvesGrhAux.P_sum W N α ^ 2 * SingleNSquareShiftFiveHalvesGrhAux.S_phi_fn φ M (2 * α) * SingleNSquareShiftFiveHalvesGrhAux.e (-(N : ℝ) * α) =
      ∑ m ∈ Finset.Icc 1 M, ∑ n₁ ∈ Finset.Icc 1 N, ∑ n₂ ∈ Finset.Icc 1 N,
        ((φ ((m : ℝ) / (M : ℝ)) * (a n₁ * a n₂) : ℝ) : ℂ) *
          SingleNSquareShiftFiveHalvesGrhAux.e ((((n₁ : ℤ) + (n₂ : ℤ) + 2 * (m : ℤ) ^ 2 - (N : ℤ) : ℤ) : ℝ) * α) := by
    intro α
    unfold SingleNSquareShiftFiveHalvesGrhAux.P_sum SingleNSquareShiftFiveHalvesGrhAux.S_phi_fn
    rw [sq]
    have hstep1 :
        (∑ n₁ ∈ Finset.Icc 1 N, (a n₁ : ℂ) * SingleNSquareShiftFiveHalvesGrhAux.e ((n₁ : ℝ) * α)) *
        (∑ n₂ ∈ Finset.Icc 1 N, (a n₂ : ℂ) * SingleNSquareShiftFiveHalvesGrhAux.e ((n₂ : ℝ) * α)) *
        (∑ m ∈ Finset.Icc 1 M, (φ ((m : ℝ) / (M : ℝ)) : ℂ) * SingleNSquareShiftFiveHalvesGrhAux.e ((m : ℝ) ^ 2 * (2 * α))) *
        SingleNSquareShiftFiveHalvesGrhAux.e (-(N : ℝ) * α) =
        ∑ m ∈ Finset.Icc 1 M,
          ((∑ n₁ ∈ Finset.Icc 1 N, (a n₁ : ℂ) * SingleNSquareShiftFiveHalvesGrhAux.e ((n₁ : ℝ) * α)) *
           (∑ n₂ ∈ Finset.Icc 1 N, (a n₂ : ℂ) * SingleNSquareShiftFiveHalvesGrhAux.e ((n₂ : ℝ) * α))) *
          ((φ ((m : ℝ) / (M : ℝ)) : ℂ) * SingleNSquareShiftFiveHalvesGrhAux.e ((m : ℝ) ^ 2 * (2 * α))) *
          SingleNSquareShiftFiveHalvesGrhAux.e (-(N : ℝ) * α) := by
      rw [Finset.mul_sum, Finset.sum_mul]
    rw [hstep1]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n₁ _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n₂ _ => ?_
    have heq : SingleNSquareShiftFiveHalvesGrhAux.e ((n₁ : ℝ) * α) * SingleNSquareShiftFiveHalvesGrhAux.e ((n₂ : ℝ) * α) *
          SingleNSquareShiftFiveHalvesGrhAux.e ((m : ℝ) ^ 2 * (2 * α)) * SingleNSquareShiftFiveHalvesGrhAux.e (-(N : ℝ) * α) =
        SingleNSquareShiftFiveHalvesGrhAux.e ((((n₁ : ℤ) + (n₂ : ℤ) + 2 * (m : ℤ) ^ 2 - (N : ℤ) : ℤ) : ℝ) * α) := by
      rw [← SingleNSquareShiftFiveHalvesGrhAux.e_add, ← SingleNSquareShiftFiveHalvesGrhAux.e_add, ← SingleNSquareShiftFiveHalvesGrhAux.e_add]; congr 1; push_cast; ring
    calc ((a n₁ : ℂ) * SingleNSquareShiftFiveHalvesGrhAux.e ((n₁ : ℝ) * α)) * ((a n₂ : ℂ) * SingleNSquareShiftFiveHalvesGrhAux.e ((n₂ : ℝ) * α)) *
            ((φ ((m : ℝ) / (M : ℝ)) : ℂ) * SingleNSquareShiftFiveHalvesGrhAux.e ((m : ℝ) ^ 2 * (2 * α))) *
            SingleNSquareShiftFiveHalvesGrhAux.e (-(N : ℝ) * α)
        = ((φ ((m : ℝ) / (M : ℝ)) : ℂ) * ((a n₁ : ℂ) * (a n₂ : ℂ))) *
            (SingleNSquareShiftFiveHalvesGrhAux.e ((n₁ : ℝ) * α) * SingleNSquareShiftFiveHalvesGrhAux.e ((n₂ : ℝ) * α) *
              SingleNSquareShiftFiveHalvesGrhAux.e ((m : ℝ) ^ 2 * (2 * α)) * SingleNSquareShiftFiveHalvesGrhAux.e (-(N : ℝ) * α)) := by ring
      _ = ((φ ((m : ℝ) / (M : ℝ)) * (a n₁ * a n₂) : ℝ) : ℂ) *
            SingleNSquareShiftFiveHalvesGrhAux.e ((((n₁ : ℤ) + (n₂ : ℤ) + 2 * (m : ℤ) ^ 2 - (N : ℤ) : ℤ) : ℝ) * α) := by
          rw [heq]; push_cast; ring
  have hC :
      intervalIntegral (fun α : ℝ =>
        SingleNSquareShiftFiveHalvesGrhAux.P_sum W N α ^ 2 * SingleNSquareShiftFiveHalvesGrhAux.S_phi_fn φ M (2 * α) * SingleNSquareShiftFiveHalvesGrhAux.e (-(N : ℝ) * α))
        0 1 volume =
      ((∑ m ∈ Finset.Icc 1 M, φ ((m : ℝ) / (M : ℝ)) * SingleNSquareShiftFiveHalvesGrhAux.R_W_fn W N (N - 2 * m ^ 2) : ℝ) : ℂ) := by
    rw [intervalIntegral.integral_congr (fun α _ => hexpand α)]
    have hcont3 : ∀ (m n₁ n₂ : ℕ), Continuous (fun α : ℝ =>
        ((φ ((m : ℝ) / (M : ℝ)) * (a n₁ * a n₂) : ℝ) : ℂ) *
          SingleNSquareShiftFiveHalvesGrhAux.e ((((n₁ : ℤ) + (n₂ : ℤ) + 2 * (m : ℤ) ^ 2 - (N : ℤ) : ℤ) : ℝ) * α)) :=
      fun _ _ _ => continuous_const.mul (SingleNSquareShiftFiveHalvesGrhAux.e_continuous.comp (continuous_const.mul continuous_id))
    rw [SingleNSquareShiftFiveHalvesGrhAux.int_finset_sum]
    · rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm2 : 2 * m ^ 2 < N := by
        have := Nat.pow_le_pow_left (Finset.mem_Icc.mp hm).2 2; omega
      set v : ℕ := N - 2 * m ^ 2
      rw [SingleNSquareShiftFiveHalvesGrhAux.int_finset_sum]
      · have hstep : ∀ n₁ ∈ Finset.Icc 1 N,
            intervalIntegral (fun α : ℝ => ∑ n₂ ∈ Finset.Icc 1 N,
              ((φ ((m : ℝ) / (M : ℝ)) * (a n₁ * a n₂) : ℝ) : ℂ) *
                SingleNSquareShiftFiveHalvesGrhAux.e ((((n₁ : ℤ) + (n₂ : ℤ) + 2 * (m : ℤ) ^ 2 - (N : ℤ) : ℤ) : ℝ) * α))
              0 1 volume =
            if n₁ < v then ((φ ((m : ℝ) / (M : ℝ)) * (a n₁ * a (v - n₁)) : ℝ) : ℂ) else 0 := by
          intro n₁ hn₁
          rw [SingleNSquareShiftFiveHalvesGrhAux.int_finset_sum]
          · have hev : ∀ n₂ ∈ Finset.Icc 1 N,
                intervalIntegral (fun α : ℝ =>
                  ((φ ((m : ℝ) / (M : ℝ)) * (a n₁ * a n₂) : ℝ) : ℂ) *
                    SingleNSquareShiftFiveHalvesGrhAux.e ((((n₁ : ℤ) + (n₂ : ℤ) + 2 * (m : ℤ) ^ 2 - (N : ℤ) : ℤ) : ℝ) * α))
                  0 1 volume =
                if n₁ + n₂ = v then ((φ ((m : ℝ) / (M : ℝ)) * (a n₁ * a n₂) : ℝ) : ℂ) else 0 := by
              intro n₂ _
              rw [intervalIntegral.integral_const_mul, SingleNSquareShiftFiveHalvesGrhAux.integral_e_int]
              have hiff : ((n₁ : ℤ) + (n₂ : ℤ) + 2 * (m : ℤ) ^ 2 - (N : ℤ) = 0) ↔ n₁ + n₂ = v := by
                have hm2_le : m ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left (Finset.mem_Icc.mp hm).2 2
                have h2m2 : 2 * m ^ 2 ≤ N := by omega
                have hv_add : v + 2 * m ^ 2 = N := Nat.sub_add_cancel h2m2
                have hv_z : (v : ℤ) + 2 * (m : ℤ) ^ 2 = (N : ℤ) := by exact_mod_cast hv_add
                constructor <;> intro h <;> omega
              by_cases h : n₁ + n₂ = v
              · simp [hiff.mpr h, h]
              · simp [mt hiff.mp h, h]
            rw [Finset.sum_congr rfl hev]
            by_cases hlt : n₁ < v
            · simp only [hlt, ite_true]
              have hmem : v - n₁ ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
              rw [Finset.sum_eq_single (v - n₁)]
              · simp [show n₁ + (v - n₁) = v by omega]
              · intro n₂ _ hne; simp [show n₁ + n₂ ≠ v by omega]
              · intro hnot; exact absurd hmem hnot
            · simp only [hlt, ite_false]
              refine Finset.sum_eq_zero fun n₂ hn₂ => ?_
              have hn₂1 : 1 ≤ n₂ := (Finset.mem_Icc.mp hn₂).1
              simp [show n₁ + n₂ ≠ v by omega]
          · exact fun n₂ _ => (hcont3 m n₁ n₂).intervalIntegrable 0 1
        rw [Finset.sum_congr rfl hstep, ← Finset.sum_filter]
        have hfilt : (Finset.Icc 1 N).filter (fun n₁ => n₁ < v) = Finset.Ico 1 v := by
          ext n₁; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]; omega
        rw [hfilt]
        have hR : SingleNSquareShiftFiveHalvesGrhAux.R_W_fn W N v = ∑ n₁ ∈ Finset.Ico 1 v, a n₁ * a (v - n₁) := by
          unfold SingleNSquareShiftFiveHalvesGrhAux.R_W_fn
          have hsub : Finset.Ico 1 v ⊆ Finset.range (v + 1) := fun n₁ hn₁ =>
            Finset.mem_range.mpr (by have := (Finset.mem_Ico.mp hn₁).2; omega)
          rw [← Finset.sum_subset hsub]
          intro n₁ hn₁ hnot
          have hlt : n₁ < v + 1 := Finset.mem_range.mp hn₁
          by_cases h0 : n₁ = 0
          · subst h0; simp [SingleNSquareShiftFiveHalvesGrhAux.θw]
          · have hv_eq : n₁ = v := by
              simp only [Finset.mem_Ico, not_and, not_lt] at hnot
              omega
            subst hv_eq; simp [SingleNSquareShiftFiveHalvesGrhAux.θw]
        rw [hR, Finset.mul_sum, Complex.ofReal_sum]
      · exact fun n₁ _ => (SingleNSquareShiftFiveHalvesGrhAux.cont_finset_sum _ fun n₂ _ => hcont3 m n₁ n₂).intervalIntegrable 0 1
    · exact fun m _ =>
        (SingleNSquareShiftFiveHalvesGrhAux.cont_finset_sum _ fun n₁ _ => SingleNSquareShiftFiveHalvesGrhAux.cont_finset_sum _ fun n₂ _ => hcont3 m n₁ n₂).intervalIntegrable 0 1
  rw [hC, Complex.ofReal_re]

private lemma circle_split_W (W φ : ℝ → ℝ) {N M R₀ : ℕ} (hR₀ : 1 ≤ R₀) (h10 : 10 * R₀ ≤ M) :
    intervalIntegral (fun α : ℝ =>
      SingleNSquareShiftFiveHalvesGrhAux.P_sum W N α ^ 2 * SingleNSquareShiftFiveHalvesGrhAux.S_phi_fn φ M (2 * α) * SingleNSquareShiftFiveHalvesGrhAux.e (-(N : ℝ) * α))
      0 1 volume =
    (∑ r ∈ Finset.Icc 1 R₀,
      ∑ c ∈ (Finset.Icc 1 r).filter (fun c => Nat.Coprime c r),
        let q₁ : ℕ := (2 * r) / Nat.gcd c (2 * r)
        let q₂ : ℕ := (2 * r) / Nat.gcd (c + r) (2 * r)
        let rad : ℝ := SingleNSquareShiftFiveHalvesGrhAux.arcRad M R₀ r
        intervalIntegral (fun β : ℝ =>
          (SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q₁ β ^ 2 * SingleNSquareShiftFiveHalvesGrhAux.e (-(N : ℝ) * ((c : ℝ) / (2 * (r : ℝ)) + β)) +
            SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q₂ β ^ 2 * SingleNSquareShiftFiveHalvesGrhAux.e (-(N : ℝ) * (((c : ℝ) + (r : ℝ)) / (2 * (r : ℝ)) + β))) *
            SingleNSquareShiftFiveHalvesGrhAux.S_phi_fn φ M ((c : ℝ) / (r : ℝ) + 2 * β))
          (-rad) rad volume) +
    (∑ r ∈ Finset.Icc 1 R₀,
      ∑ c ∈ (Finset.Icc 1 r).filter (fun c => Nat.Coprime c r),
        let q₁ : ℕ := (2 * r) / Nat.gcd c (2 * r)
        let q₂ : ℕ := (2 * r) / Nat.gcd (c + r) (2 * r)
        let rad : ℝ := SingleNSquareShiftFiveHalvesGrhAux.arcRad M R₀ r
        intervalIntegral (fun β : ℝ =>
          ((SingleNSquareShiftFiveHalvesGrhAux.P_sum W N ((c : ℝ) / (2 * (r : ℝ)) + β) ^ 2 - SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q₁ β ^ 2) *
              SingleNSquareShiftFiveHalvesGrhAux.e (-(N : ℝ) * ((c : ℝ) / (2 * (r : ℝ)) + β)) +
            (SingleNSquareShiftFiveHalvesGrhAux.P_sum W N (((c : ℝ) + (r : ℝ)) / (2 * (r : ℝ)) + β) ^ 2 - SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q₂ β ^ 2) *
              SingleNSquareShiftFiveHalvesGrhAux.e (-(N : ℝ) * (((c : ℝ) + (r : ℝ)) / (2 * (r : ℝ)) + β))) *
            SingleNSquareShiftFiveHalvesGrhAux.S_phi_fn φ M ((c : ℝ) / (r : ℝ) + 2 * β))
          (-rad) rad volume) +
    ∫ α in (Set.Icc ((R₀ : ℝ) / (4 * (M : ℝ) ^ 2)) ((R₀ : ℝ) / (4 * (M : ℝ) ^ 2) + 1) \
      ⋃ x ∈ SingleNSquareShiftFiveHalvesGrhAux.arcIndex R₀, SingleNSquareShiftFiveHalvesGrhAux.arcSet M R₀ x.1 x.2.1 x.2.2),
      SingleNSquareShiftFiveHalvesGrhAux.P_sum W N α ^ 2 * SingleNSquareShiftFiveHalvesGrhAux.S_phi_fn φ M (2 * α) * SingleNSquareShiftFiveHalvesGrhAux.e (-(N : ℝ) * α) := by
  let F : ℝ → ℂ := fun α => SingleNSquareShiftFiveHalvesGrhAux.P_sum W N α ^ 2 * SingleNSquareShiftFiveHalvesGrhAux.S_phi_fn φ M (2 * α) * SingleNSquareShiftFiveHalvesGrhAux.e (-(N : ℝ) * α)
  have hFcont : Continuous F :=
    (((SingleNSquareShiftFiveHalvesGrhAux.P_sum_continuous W N).pow 2).mul
      ((SingleNSquareShiftFiveHalvesGrhAux.S_phi_continuous φ M).comp (continuous_const.mul continuous_id))).mul
      (SingleNSquareShiftFiveHalvesGrhAux.e_continuous.comp (continuous_const.mul continuous_id))
  have hFper : Function.Periodic F 1 := by
    intro α; dsimp only [F]
    rw [SingleNSquareShiftFiveHalvesGrhAux.P_sum_periodic W N α]
    have h2 : 2 * (α + 1) = (2 * α + 1) + 1 := by ring
    rw [h2, SingleNSquareShiftFiveHalvesGrhAux.S_phi_periodic φ M (2 * α + 1), SingleNSquareShiftFiveHalvesGrhAux.S_phi_periodic φ M (2 * α)]
    have he : -(N : ℝ) * (α + 1) = -(N : ℝ) * α + ((-(N : ℤ) : ℤ) : ℝ) := by push_cast; ring
    rw [he, SingleNSquareShiftFiveHalvesGrhAux.e_add_int]
  have hsplit := SingleNSquareShiftFiveHalvesGrhAux.major_minor_integral_split hR₀ h10 F hFcont hFper
  dsimp only at hsplit
  rw [hsplit]
  congr 1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hrad_cont1 : Continuous (fun β : ℝ =>
      (SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N ((2 * r) / Nat.gcd c (2 * r)) β ^ 2 *
          SingleNSquareShiftFiveHalvesGrhAux.e (-(N : ℝ) * ((c : ℝ) / (2 * (r : ℝ)) + β)) +
        SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N ((2 * r) / Nat.gcd (c + r) (2 * r)) β ^ 2 *
          SingleNSquareShiftFiveHalvesGrhAux.e (-(N : ℝ) * (((c : ℝ) + (r : ℝ)) / (2 * (r : ℝ)) + β))) *
        SingleNSquareShiftFiveHalvesGrhAux.S_phi_fn φ M ((c : ℝ) / (r : ℝ) + 2 * β)) :=
    ((((SingleNSquareShiftFiveHalvesGrhAux.M_arc_continuous W N _).pow 2).mul
      (SingleNSquareShiftFiveHalvesGrhAux.e_continuous.comp (continuous_const.mul (continuous_const.add continuous_id)))).add
      (((SingleNSquareShiftFiveHalvesGrhAux.M_arc_continuous W N _).pow 2).mul
      (SingleNSquareShiftFiveHalvesGrhAux.e_continuous.comp (continuous_const.mul (continuous_const.add continuous_id))))).mul
      ((SingleNSquareShiftFiveHalvesGrhAux.S_phi_continuous φ M).comp (continuous_const.add (continuous_const.mul continuous_id)))
  have hrad_cont2 : Continuous (fun β : ℝ =>
      ((SingleNSquareShiftFiveHalvesGrhAux.P_sum W N ((c : ℝ) / (2 * (r : ℝ)) + β) ^ 2 -
          SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N ((2 * r) / Nat.gcd c (2 * r)) β ^ 2) *
          SingleNSquareShiftFiveHalvesGrhAux.e (-(N : ℝ) * ((c : ℝ) / (2 * (r : ℝ)) + β)) +
        (SingleNSquareShiftFiveHalvesGrhAux.P_sum W N (((c : ℝ) + (r : ℝ)) / (2 * (r : ℝ)) + β) ^ 2 -
          SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N ((2 * r) / Nat.gcd (c + r) (2 * r)) β ^ 2) *
          SingleNSquareShiftFiveHalvesGrhAux.e (-(N : ℝ) * (((c : ℝ) + (r : ℝ)) / (2 * (r : ℝ)) + β))) *
        SingleNSquareShiftFiveHalvesGrhAux.S_phi_fn φ M ((c : ℝ) / (r : ℝ) + 2 * β)) :=
    (((((SingleNSquareShiftFiveHalvesGrhAux.P_sum_continuous W N).comp (continuous_const.add continuous_id)).pow 2 |>.sub
        ((SingleNSquareShiftFiveHalvesGrhAux.M_arc_continuous W N _).pow 2)).mul
      (SingleNSquareShiftFiveHalvesGrhAux.e_continuous.comp (continuous_const.mul (continuous_const.add continuous_id)))).add
      ((((SingleNSquareShiftFiveHalvesGrhAux.P_sum_continuous W N).comp (continuous_const.add continuous_id)).pow 2 |>.sub
        ((SingleNSquareShiftFiveHalvesGrhAux.M_arc_continuous W N _).pow 2)).mul
      (SingleNSquareShiftFiveHalvesGrhAux.e_continuous.comp (continuous_const.mul (continuous_const.add continuous_id))))).mul
      ((SingleNSquareShiftFiveHalvesGrhAux.S_phi_continuous φ M).comp (continuous_const.add (continuous_const.mul continuous_id)))
  rw [← intervalIntegral.integral_add (hrad_cont1.intervalIntegrable _ _) (hrad_cont2.intervalIntegrable _ _)]
  refine intervalIntegral.integral_congr fun β _ => ?_
  have hrpos : (r : ℝ) ≠ 0 := by
    have : 1 ≤ r := (Finset.mem_Icc.mp (by assumption)).1
    exact_mod_cast (by omega : r ≠ 0)
  dsimp only [F, SingleNSquareShiftFiveHalvesGrhAux.arcCenter]
  have h1 : 2 * ((c : ℝ) / (2 * (r : ℝ)) + β) = (c : ℝ) / (r : ℝ) + 2 * β := by
    field_simp [hrpos]
  have h2 : 2 * (((c : ℝ) + (r : ℝ)) / (2 * (r : ℝ)) + β) = ((c : ℝ) / (r : ℝ) + 2 * β) + 1 := by
    field_simp [hrpos]; ring
  rw [h1, h2, SingleNSquareShiftFiveHalvesGrhAux.S_phi_periodic φ M]
  ring

/-! ## Section 2: Generic minor-arc bound -/

private lemma minor_S_phi_bound_gen {φ : ℝ → ℝ} {C_pois : ℝ} (hCpois : 0 < C_pois)
    (hPois : ∀ (M q : ℕ) (a : ℤ) (θ : ℝ), 2 ≤ M → 1 ≤ q → q ≤ M → Int.gcd a q = 1 →
      let β : ℝ := θ - (a : ℝ) / (q : ℝ)
      (|β| ≤ 1 / ((q : ℝ) * (M : ℝ)) →
        ‖SingleNSquareShiftFiveHalvesGrhAux.S_phi_fn φ M θ‖ ≤
          C_pois * ((M : ℝ) / Real.sqrt ((q : ℝ) * (1 + (M : ℝ) ^ 2 * |β|)) + Real.sqrt (M : ℝ))) ∧
      (10 * q ≤ M → |β| ≤ 1 / (8 * (q : ℝ) * (M : ℝ)) →
        ‖SingleNSquareShiftFiveHalvesGrhAux.S_phi_fn φ M θ‖ ≤
          C_pois * ((M : ℝ) / (Real.sqrt (q : ℝ) * (1 + (M : ℝ) ^ 2 * |β|) ^ 2))))
    {M R₀ : ℕ} (hR₀ : 1 ≤ R₀) (h10 : 10 * R₀ ≤ M)
    {α : ℝ}
    (hα_Icc : α ∈ Set.Icc ((R₀ : ℝ) / (4 * (M : ℝ) ^ 2)) ((R₀ : ℝ) / (4 * (M : ℝ) ^ 2) + 1))
    (hα_not : α ∉ ⋃ x ∈ SingleNSquareShiftFiveHalvesGrhAux.arcIndex R₀, SingleNSquareShiftFiveHalvesGrhAux.arcSet M R₀ x.1 x.2.1 x.2.2) :
    ‖SingleNSquareShiftFiveHalvesGrhAux.S_phi_fn φ M (2 * α)‖ ≤
      C_pois * (2 * (M : ℝ) / Real.sqrt (R₀ : ℝ) + Real.sqrt (M : ℝ)) := by
  have hM2 : 2 ≤ M := by omega
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hR₀pos : (0 : ℝ) < (R₀ : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨q_rat, hq_approx, hq_den⟩ :=
    Real.exists_rat_abs_sub_le_and_den_le (2 * α) (n := M) (by omega)
  set q : ℕ := q_rat.den
  set a : ℤ := q_rat.num
  have hq1 : 1 ≤ q := q_rat.pos
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq1
  have hcop : Int.gcd a q = 1 := q_rat.reduced
  have hqcast : (q_rat : ℝ) = (a : ℝ) / (q : ℝ) := Rat.cast_def q_rat
  set β : ℝ := 2 * α - (a : ℝ) / (q : ℝ)
  have hβ_le : |β| ≤ 1 / ((q : ℝ) * (M : ℝ)) := by
    have h1 : |β| ≤ 1 / (((M : ℝ) + 1) * (q : ℝ)) := by simpa [β, hqcast, q] using hq_approx
    have h2 : 1 / (((M : ℝ) + 1) * (q : ℝ)) ≤ 1 / ((q : ℝ) * (M : ℝ)) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
    exact h1.trans h2
  have hP1 := (hPois M q a (2 * α) hM2 hq1 hq_den hcop).1 hβ_le
  have hden_ge : (R₀ : ℝ) / 4 ≤ (q : ℝ) * (1 + (M : ℝ) ^ 2 * |β|) := by
    by_cases hqR : R₀ < q
    · have hqR' : (R₀ : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqR.le
      have h1 : (0 : ℝ) ≤ (M : ℝ) ^ 2 * |β| := by positivity
      nlinarith
    · push Not at hqR
      set t : ℤ := (a - 1) / (2 * (q : ℤ))
      set rem_z : ℤ := (a - 1) % (2 * (q : ℤ)) + 1
      have h2qpos : (0 : ℤ) < 2 * (q : ℤ) := by omega
      have hdiv_eq : 2 * (q : ℤ) * t + rem_z = a := by
        dsimp only [t, rem_z]
        have h := Int.mul_ediv_add_emod (a - 1) (2 * (q : ℤ))
        linarith
      have hrem_lo : 1 ≤ rem_z := by
        dsimp only [rem_z]; linarith [Int.emod_nonneg (a - 1) h2qpos.ne']
      have hrem_hi : rem_z ≤ 2 * (q : ℤ) := by
        dsimp only [rem_z]; linarith [Int.emod_lt_of_pos (a - 1) h2qpos]
      set rem : ℕ := rem_z.toNat
      have hrem_eq : (rem : ℤ) = rem_z := Int.toNat_of_nonneg (by omega)
      have hrem1 : 1 ≤ rem := by omega
      have hrem2q : rem ≤ 2 * q := by omega
      have ha_int : a = 2 * (q : ℤ) * t + (rem : ℤ) := by linarith
      have ha_eq : (a : ℝ) / (2 * (q : ℝ)) = (t : ℝ) + (rem : ℝ) / (2 * (q : ℝ)) := by
        have h1 : (a : ℝ) = 2 * (q : ℝ) * (t : ℝ) + (rem : ℝ) := by exact_mod_cast ha_int
        rw [h1]; field_simp [hqpos.ne']
      have hγ_le : |α - ((t : ℝ) + (rem : ℝ) / (2 * (q : ℝ)))| ≤ 1 / (2 * (q : ℝ) * (M : ℝ)) := by
        have heq : α - ((t : ℝ) + (rem : ℝ) / (2 * (q : ℝ))) = β / 2 := by
          rw [← ha_eq]; dsimp only [β]; ring
        rw [heq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        calc |β| / 2 ≤ (1 / ((q : ℝ) * (M : ℝ))) / 2 := by linarith
          _ = 1 / (2 * (q : ℝ) * (M : ℝ)) := by ring
      rcases Set.mem_Icc.mp hα_Icc with ⟨hα_lo, hα_hi⟩
      have h10R : 10 * (R₀ : ℝ) ≤ (M : ℝ) := by exact_mod_cast h10
      have hqR_real : (q : ℝ) ≤ (R₀ : ℝ) := by exact_mod_cast hqR
      have hβ_ge : (R₀ : ℝ) / (4 * (q : ℝ) * (M : ℝ) ^ 2) ≤ |β| := by
        by_cases ht0 : t = 0
        · have hc_exists : ∃ (c : ℕ) (j : Fin 2), (q, c, j) ∈ SingleNSquareShiftFiveHalvesGrhAux.arcIndex R₀ ∧
              SingleNSquareShiftFiveHalvesGrhAux.arcCenter q c j = (rem : ℝ) / (2 * (q : ℝ)) := by
            have hcop_rem : Nat.Coprime rem q := by
              have h1 : Int.gcd (rem : ℤ) q = 1 := by
                have h2 : a = (rem : ℤ) + (2 * t) * (q : ℤ) := by linarith
                rw [h2] at hcop; simpa [Int.gcd_add_mul_left_right] using hcop
              simpa [Int.gcd] using h1
            by_cases hle : rem ≤ q
            · refine ⟨rem, 0, ?_, by simp [SingleNSquareShiftFiveHalvesGrhAux.arcCenter]⟩
              rw [SingleNSquareShiftFiveHalvesGrhAux.mem_arcIndex]; exact ⟨hq1, hqR, hrem1, hle, hcop_rem⟩
            · refine ⟨rem - q, 1, ?_, ?_⟩
              · rw [SingleNSquareShiftFiveHalvesGrhAux.mem_arcIndex]
                have hgtq : q < rem := Nat.lt_of_not_le hle
                refine ⟨hq1, hqR, Nat.sub_pos_of_lt hgtq, Nat.sub_le_of_le_add (by linarith : rem ≤ q + q), ?_⟩
                have hsum : (rem - q) + q = rem := Nat.sub_add_cancel hgtq.le
                rw [← hsum] at hcop_rem
                simpa [Nat.coprime_add_self_right] using hcop_rem
              · have h10f : (1 : Fin 2) ≠ 0 := by decide
                simp only [SingleNSquareShiftFiveHalvesGrhAux.arcCenter, h10f, ite_false]
                have : ((rem - q : ℕ) : ℝ) + (q : ℝ) = (rem : ℝ) := by
                  rw [Nat.cast_sub (Nat.le_of_not_ge hle)]; ring
                rw [this]
          obtain ⟨c, j, hmem, hcent⟩ := hc_exists
          have hnot_arc : α ∉ SingleNSquareShiftFiveHalvesGrhAux.arcSet M R₀ q c j := fun h =>
            hα_not (Set.mem_iUnion₂.mpr ⟨(q, c, j), hmem, h⟩)
          unfold SingleNSquareShiftFiveHalvesGrhAux.arcSet at hnot_arc
          rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot_arc
          have hrad_pos : 0 < SingleNSquareShiftFiveHalvesGrhAux.arcRad M R₀ q := by
            unfold SingleNSquareShiftFiveHalvesGrhAux.arcRad; positivity
          have hgt : SingleNSquareShiftFiveHalvesGrhAux.arcRad M R₀ q < |α - SingleNSquareShiftFiveHalvesGrhAux.arcCenter q c j| := by
            rcases hnot_arc with h1 | h2
            · rw [abs_of_neg (by linarith)]; linarith
            · rw [abs_of_pos (by linarith)]; linarith
          have heq : |β| = 2 * |α - SingleNSquareShiftFiveHalvesGrhAux.arcCenter q c j| := by
            have h1 : β = 2 * (α - SingleNSquareShiftFiveHalvesGrhAux.arcCenter q c j) := by
              rw [show (t : ℝ) = 0 from by exact_mod_cast ht0, zero_add, ← hcent] at ha_eq
              dsimp only [β]
              rw [show (a : ℝ) / (q : ℝ) = 2 * ((a : ℝ) / (2 * (q : ℝ))) by ring, ha_eq]; ring
            rw [h1, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          rw [heq]
          have h2rad : (R₀ : ℝ) / (4 * (q : ℝ) * (M : ℝ) ^ 2) = 2 * SingleNSquareShiftFiveHalvesGrhAux.arcRad M R₀ q := by
            unfold SingleNSquareShiftFiveHalvesGrhAux.arcRad; ring
          linarith
        · by_cases htpos : 1 ≤ t
          · exfalso
            have htR : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast htpos
            have hremR : (1 : ℝ) ≤ (rem : ℝ) := by exact_mod_cast hrem1
            have hlo : (1 : ℝ) + 1 / (2 * (q : ℝ)) ≤ (t : ℝ) + (rem : ℝ) / (2 * (q : ℝ)) := by
              linarith [div_le_div_of_nonneg_right hremR (show (0 : ℝ) ≤ 2 * (q : ℝ) by positivity)]
            have habs := (abs_le.mp hγ_le).1
            have hgap : (R₀ : ℝ) / (4 * (M : ℝ) ^ 2) + 1 / (2 * (q : ℝ) * (M : ℝ)) < 1 / (2 * (q : ℝ)) := by
              have hM2r : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM2
              have h1 : 1 / (2 * (q : ℝ) * (M : ℝ)) ≤ 1 / (4 * (q : ℝ)) :=
                div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
              have h2 : (R₀ : ℝ) / (4 * (M : ℝ) ^ 2) < 1 / (4 * (q : ℝ)) := by
                rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
              have hhalf : 1 / (4 * (q : ℝ)) + 1 / (4 * (q : ℝ)) = 1 / (2 * (q : ℝ)) := by ring
              linarith
            linarith
          · have htneg : t ≤ -1 := by omega
            by_cases hzero : t = -1 ∧ rem = 2 * q
            · have ha0 : a = 0 := by
                rcases hzero with ⟨ht1, hrem2⟩
                rw [ht1, hrem2] at ha_int; push_cast at ha_int; linarith
              have hβeq : β = 2 * α := by dsimp only [β]; rw [ha0]; simp
              have hδnn : (0 : ℝ) ≤ (R₀ : ℝ) / (4 * (M : ℝ) ^ 2) := by positivity
              rw [hβeq, abs_of_nonneg (by linarith)]
              have h1 : (R₀ : ℝ) / (4 * (q : ℝ) * (M : ℝ) ^ 2) ≤ (R₀ : ℝ) / (2 * (M : ℝ) ^ 2) := by
                refine div_le_div_of_nonneg_left hR₀pos.le (by positivity) ?_
                have : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
                nlinarith
              have h2 : (R₀ : ℝ) / (2 * (M : ℝ) ^ 2) = 2 * ((R₀ : ℝ) / (4 * (M : ℝ) ^ 2)) := by ring
              linarith
            · exfalso
              have hiz : 2 * (q : ℤ) * t + (rem : ℤ) ≤ -1 := by
                by_cases ht1 : t = -1
                · have hne : rem ≠ 2 * q := fun h => hzero ⟨ht1, h⟩
                  have hlt : (rem : ℤ) < 2 * (q : ℤ) := by omega
                  rw [ht1]; linarith
                · have ht2 : t ≤ -2 := by omega
                  have hq0z : (1 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq1
                  have hremz : (rem : ℤ) ≤ 2 * (q : ℤ) := by exact_mod_cast hrem2q
                  nlinarith
              have hir : 2 * (q : ℝ) * (t : ℝ) + (rem : ℝ) ≤ -1 := by exact_mod_cast hiz
              have hnum_le : (t : ℝ) + (rem : ℝ) / (2 * (q : ℝ)) ≤ -(1 / (2 * (q : ℝ))) := by
                have h1 : (t : ℝ) + (rem : ℝ) / (2 * (q : ℝ)) =
                    (2 * (q : ℝ) * (t : ℝ) + (rem : ℝ)) / (2 * (q : ℝ)) := by field_simp [hqpos.ne']
                rw [h1]
                calc (2 * (q : ℝ) * (t : ℝ) + (rem : ℝ)) / (2 * (q : ℝ))
                    ≤ (-1 : ℝ) / (2 * (q : ℝ)) := div_le_div_of_nonneg_right hir (by positivity)
                  _ = -(1 / (2 * (q : ℝ))) := by ring
              have habs := (abs_le.mp hγ_le).2
              have hM2r : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM2
              have hgap : 1 / (2 * (q : ℝ) * (M : ℝ)) < 1 / (2 * (q : ℝ)) :=
                div_lt_div_of_pos_left (by norm_num) (by positivity) (by nlinarith)
              have hδ0 : (0 : ℝ) < (R₀ : ℝ) / (4 * (M : ℝ) ^ 2) := by positivity
              linarith
      calc (R₀ : ℝ) / 4
          = (q : ℝ) * ((M : ℝ) ^ 2 * ((R₀ : ℝ) / (4 * (q : ℝ) * (M : ℝ) ^ 2))) := by
            field_simp [hqpos.ne', hMpos.ne']
        _ ≤ (q : ℝ) * ((M : ℝ) ^ 2 * |β|) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hβ_ge (sq_nonneg _)) hqpos.le
        _ ≤ (q : ℝ) * (1 + (M : ℝ) ^ 2 * |β|) := by nlinarith
  have hsqrt_ge : Real.sqrt (R₀ : ℝ) / 2 ≤ Real.sqrt ((q : ℝ) * (1 + (M : ℝ) ^ 2 * |β|)) := by
    have h1 : Real.sqrt ((R₀ : ℝ) / 4) = Real.sqrt (R₀ : ℝ) / 2 := by
      rw [Real.sqrt_div hR₀pos.le]; norm_num
    rw [← h1]; exact Real.sqrt_le_sqrt hden_ge
  have hdiv_le : (M : ℝ) / Real.sqrt ((q : ℝ) * (1 + (M : ℝ) ^ 2 * |β|)) ≤
      2 * (M : ℝ) / Real.sqrt (R₀ : ℝ) := by
    have h1 := div_le_div_of_nonneg_left hMpos.le
      (by positivity : (0 : ℝ) < Real.sqrt (R₀ : ℝ) / 2) hsqrt_ge
    calc (M : ℝ) / Real.sqrt ((q : ℝ) * (1 + (M : ℝ) ^ 2 * |β|))
        ≤ (M : ℝ) / (Real.sqrt (R₀ : ℝ) / 2) := h1
      _ = 2 * (M : ℝ) / Real.sqrt (R₀ : ℝ) := by ring
  calc ‖SingleNSquareShiftFiveHalvesGrhAux.S_phi_fn φ M (2 * α)‖
      ≤ C_pois * ((M : ℝ) / Real.sqrt ((q : ℝ) * (1 + (M : ℝ) ^ 2 * |β|)) + Real.sqrt (M : ℝ)) := hP1
    _ ≤ C_pois * (2 * (M : ℝ) / Real.sqrt (R₀ : ℝ) + Real.sqrt (M : ℝ)) := by nlinarith

private lemma minor_integral_bound_gen {W φ : ℝ → ℝ} {KW0 C_pois : ℝ}
    (hKW0 : 0 ≤ KW0) (hWbdd : ∀ x : ℝ, |W x| ≤ KW0) (hCpois : 0 < C_pois)
    (hPois : ∀ (M q : ℕ) (a : ℤ) (θ : ℝ), 2 ≤ M → 1 ≤ q → q ≤ M → Int.gcd a q = 1 →
      let β : ℝ := θ - (a : ℝ) / (q : ℝ)
      (|β| ≤ 1 / ((q : ℝ) * (M : ℝ)) →
        ‖SingleNSquareShiftFiveHalvesGrhAux.S_phi_fn φ M θ‖ ≤
          C_pois * ((M : ℝ) / Real.sqrt ((q : ℝ) * (1 + (M : ℝ) ^ 2 * |β|)) + Real.sqrt (M : ℝ))) ∧
      (10 * q ≤ M → |β| ≤ 1 / (8 * (q : ℝ) * (M : ℝ)) →
        ‖SingleNSquareShiftFiveHalvesGrhAux.S_phi_fn φ M θ‖ ≤
          C_pois * ((M : ℝ) / (Real.sqrt (q : ℝ) * (1 + (M : ℝ) ^ 2 * |β|) ^ 2))))
    {N M R₀ : ℕ} (hN : 2 ≤ N) (hR₀ : 1 ≤ R₀) (h10 : 10 * R₀ ≤ M) :
    let δ₀ : ℝ := (R₀ : ℝ) / (4 * (M : ℝ) ^ 2)
    let majorSet : Set ℝ := ⋃ x ∈ SingleNSquareShiftFiveHalvesGrhAux.arcIndex R₀, SingleNSquareShiftFiveHalvesGrhAux.arcSet M R₀ x.1 x.2.1 x.2.2
    let minorSet : Set ℝ := Set.Icc δ₀ (δ₀ + 1) \ majorSet
    ‖∫ α in minorSet, SingleNSquareShiftFiveHalvesGrhAux.P_sum W N α ^ 2 * SingleNSquareShiftFiveHalvesGrhAux.S_phi_fn φ M (2 * α) * SingleNSquareShiftFiveHalvesGrhAux.e (-(N : ℝ) * α)‖ ≤
      C_pois * (2 * (M : ℝ) / Real.sqrt (R₀ : ℝ) + Real.sqrt (M : ℝ)) *
        (2 * KW0 ^ 2 * (N : ℝ) * Real.log (N : ℝ)) := by
  intro δ₀ majorSet minorSet
  set B : ℝ := C_pois * (2 * (M : ℝ) / Real.sqrt (R₀ : ℝ) + Real.sqrt (M : ℝ))
  have hBnn : 0 ≤ B := by dsimp only [B]; positivity
  have hPcont : Continuous (fun α : ℝ => ‖SingleNSquareShiftFiveHalvesGrhAux.P_sum W N α‖ ^ 2) :=
    (continuous_norm.comp (SingleNSquareShiftFiveHalvesGrhAux.P_sum_continuous W N)).pow 2
  have hFcont : Continuous (fun α : ℝ =>
      SingleNSquareShiftFiveHalvesGrhAux.P_sum W N α ^ 2 * SingleNSquareShiftFiveHalvesGrhAux.S_phi_fn φ M (2 * α) * SingleNSquareShiftFiveHalvesGrhAux.e (-(N : ℝ) * α)) :=
    (((SingleNSquareShiftFiveHalvesGrhAux.P_sum_continuous W N).pow 2).mul
      ((SingleNSquareShiftFiveHalvesGrhAux.S_phi_continuous φ M).comp (continuous_const.mul continuous_id))).mul
      (SingleNSquareShiftFiveHalvesGrhAux.e_continuous.comp (continuous_const.mul continuous_id))
  have hmin_sub : minorSet ⊆ Set.Icc δ₀ (δ₀ + 1) := Set.sdiff_subset
  have hIcc_int_P : IntegrableOn (fun α : ℝ => ‖SingleNSquareShiftFiveHalvesGrhAux.P_sum W N α‖ ^ 2)
      (Set.Icc δ₀ (δ₀ + 1)) volume :=
    hPcont.continuousOn.integrableOn_Icc
  have hmin_int_P : IntegrableOn (fun α : ℝ => ‖SingleNSquareShiftFiveHalvesGrhAux.P_sum W N α‖ ^ 2) minorSet volume :=
    hIcc_int_P.mono_set hmin_sub
  have hmin_int_F : IntegrableOn (fun α : ℝ =>
      SingleNSquareShiftFiveHalvesGrhAux.P_sum W N α ^ 2 * SingleNSquareShiftFiveHalvesGrhAux.S_phi_fn φ M (2 * α) * SingleNSquareShiftFiveHalvesGrhAux.e (-(N : ℝ) * α))
      minorSet volume :=
    hFcont.continuousOn.integrableOn_Icc.mono_set hmin_sub
  have hpt : ∀ α ∈ minorSet,
      ‖SingleNSquareShiftFiveHalvesGrhAux.P_sum W N α ^ 2 * SingleNSquareShiftFiveHalvesGrhAux.S_phi_fn φ M (2 * α) * SingleNSquareShiftFiveHalvesGrhAux.e (-(N : ℝ) * α)‖ ≤
        B * ‖SingleNSquareShiftFiveHalvesGrhAux.P_sum W N α‖ ^ 2 := by
    intro α hα
    rcases hα with ⟨hIcc, hnot⟩
    rw [norm_mul, norm_mul, norm_pow, SingleNSquareShiftFiveHalvesGrhAux.norm_e, mul_one]
    have hS := minor_S_phi_bound_gen hCpois hPois hR₀ h10 hIcc hnot
    calc ‖SingleNSquareShiftFiveHalvesGrhAux.P_sum W N α‖ ^ 2 * ‖SingleNSquareShiftFiveHalvesGrhAux.S_phi_fn φ M (2 * α)‖
        ≤ ‖SingleNSquareShiftFiveHalvesGrhAux.P_sum W N α‖ ^ 2 * B := mul_le_mul_of_nonneg_left hS (sq_nonneg _)
      _ = B * ‖SingleNSquareShiftFiveHalvesGrhAux.P_sum W N α‖ ^ 2 := mul_comm _ _
  have hPper : Function.Periodic (fun α : ℝ => ‖SingleNSquareShiftFiveHalvesGrhAux.P_sum W N α‖ ^ 2) 1 := by
    intro α; simp only [SingleNSquareShiftFiveHalvesGrhAux.P_sum_periodic W N α]
  have hIcc_eq : ∫ α in Set.Icc δ₀ (δ₀ + 1), ‖SingleNSquareShiftFiveHalvesGrhAux.P_sum W N α‖ ^ 2 =
      intervalIntegral (fun α : ℝ => ‖SingleNSquareShiftFiveHalvesGrhAux.P_sum W N α‖ ^ 2) 0 1 volume := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : δ₀ ≤ δ₀ + 1)]
    have hsh := hPper.intervalIntegral_add_eq δ₀ 0
    simpa only [zero_add] using hsh
  have hmeas_min : MeasurableSet minorSet := by
    refine measurableSet_Icc.diff ?_
    exact Finset.measurableSet_biUnion _ fun x _ => measurableSet_Icc
  calc ‖∫ α in minorSet, SingleNSquareShiftFiveHalvesGrhAux.P_sum W N α ^ 2 * SingleNSquareShiftFiveHalvesGrhAux.S_phi_fn φ M (2 * α) * SingleNSquareShiftFiveHalvesGrhAux.e (-(N : ℝ) * α)‖
      ≤ ∫ α in minorSet, ‖SingleNSquareShiftFiveHalvesGrhAux.P_sum W N α ^ 2 * SingleNSquareShiftFiveHalvesGrhAux.S_phi_fn φ M (2 * α) * SingleNSquareShiftFiveHalvesGrhAux.e (-(N : ℝ) * α)‖ :=
        MeasureTheory.norm_integral_le_integral_norm _
    _ ≤ ∫ α in minorSet, B * ‖SingleNSquareShiftFiveHalvesGrhAux.P_sum W N α‖ ^ 2 :=
        MeasureTheory.setIntegral_mono_on hmin_int_F.norm (hmin_int_P.const_mul B) hmeas_min hpt
    _ = B * ∫ α in minorSet, ‖SingleNSquareShiftFiveHalvesGrhAux.P_sum W N α‖ ^ 2 := MeasureTheory.integral_const_mul B _
    _ ≤ B * ∫ α in Set.Icc δ₀ (δ₀ + 1), ‖SingleNSquareShiftFiveHalvesGrhAux.P_sum W N α‖ ^ 2 := by
        refine mul_le_mul_of_nonneg_left ?_ hBnn
        exact MeasureTheory.setIntegral_mono_set hIcc_int_P
          (MeasureTheory.ae_of_all _ fun α => show (0 : ℝ) ≤ ‖SingleNSquareShiftFiveHalvesGrhAux.P_sum W N α‖ ^ 2 from sq_nonneg _)
          (Filter.Eventually.of_forall fun α hα => hmin_sub hα)
    _ = B * intervalIntegral (fun α : ℝ => ‖SingleNSquareShiftFiveHalvesGrhAux.P_sum W N α‖ ^ 2) 0 1 volume := by rw [hIcc_eq]
    _ ≤ B * (2 * KW0 ^ 2 * (N : ℝ) * Real.log (N : ℝ)) :=
        mul_le_mul_of_nonneg_left (parseval_P_W_le hKW0 hWbdd N hN) hBnn

/-! ## Section 3: Major-arc replacement bound with single cut at `Δ₁ = M / N` -/

private lemma integral_inv_pow4_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    intervalIntegral (fun β : ℝ => (1 : ℝ) / β ^ 4) a b volume ≤ 1 / (3 * a ^ 3) := by
  have hderiv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun t : ℝ => -(1 : ℝ) / (3 * t ^ 3)) ((1 : ℝ) / x ^ 4) x := by
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    have hxpos : 0 < x := lt_of_lt_of_le ha hx.1
    have h1 : HasDerivAt (fun t : ℝ => t ^ (3 : ℕ)) (3 * x ^ 2) x := by
      simpa using hasDerivAt_pow 3 x
    have h2 : HasDerivAt (fun t : ℝ => 3 * t ^ 3) (9 * x ^ 2) x := by
      convert h1.const_mul (3 : ℝ) using 1; ring
    have h3 := (hasDerivAt_const x (-1 : ℝ)).div h2 (by positivity : 3 * x ^ 3 ≠ 0)
    convert h3 using 1
    field_simp [hxpos.ne']; ring
  have hcont : ContinuousOn (fun β : ℝ => (1 : ℝ) / β ^ 4) (Set.uIcc a b) := by
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    have hxpos : 0 < x := lt_of_lt_of_le ha hx.1
    exact (continuousAt_const.div (continuousAt_id.pow 4) (pow_pos hxpos 4).ne').continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable)]
  have hbpos : 0 < b := lt_of_lt_of_le ha hab
  have hnn : 0 ≤ 1 / (3 * b ^ 3) := by positivity
  have hsub : -(1 : ℝ) / (3 * b ^ 3) - -(1 : ℝ) / (3 * a ^ 3) =
      1 / (3 * a ^ 3) - 1 / (3 * b ^ 3) := by ring
  linarith

private lemma outer_Marc_sq_integral_le {W : ℝ → ℝ} {KW2 : ℝ} (hKW2 : 0 ≤ KW2)
    (hWsupp : Function.support W ⊆ Set.Icc (1 / 5 : ℝ) (4 / 5))
    (hW2nd : ∀ x h : ℝ, |W (x + 2 * h) - 2 * W (x + h) + W x| ≤ KW2 * h ^ 2)
    {N q : ℕ} (hN : 20 ≤ N) (hq : 1 ≤ q) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1 / 2) :
    intervalIntegral (fun β : ℝ => ‖SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q β‖ ^ 2) a b volume ≤
      KW2 ^ 2 / (768 * (N : ℝ) ^ 2 * a ^ 3) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hphi_ge1 : (1 : ℝ) ≤ (Nat.totient q : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  have hmu_le : |((ArithmeticFunction.moebius q : ℤ) : ℝ)| ≤ 1 := by
    by_cases hsq : Squarefree q
    · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]; push_cast
      rw [abs_pow, abs_neg, abs_one, one_pow]
    · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]; simp
  have hpt : ∀ β ∈ Set.Icc a b,
      ‖SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q β‖ ^ 2 ≤ (KW2 ^ 2 / (256 * (N : ℝ) ^ 2)) * ((1 : ℝ) / β ^ 4) := by
    intro β hβ
    have hβpos : 0 < β := lt_of_lt_of_le ha hβ.1
    have hβabs : |β| ≤ 1 / 2 := by rw [abs_of_pos hβpos]; exact le_trans hβ.2 hb
    have hV := SingleNMajorMainAndSieveL2Aux.norm_V_le hKW2 hWsupp hW2nd hN hβpos.ne' hβabs
    have hM_le : ‖SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q β‖ ≤ KW2 / (16 * (N : ℝ) * β ^ 2) := by
      unfold SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn
      have hphi_pos : (0 : ℝ) < (Nat.totient q : ℝ) := by linarith
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hphi_pos]
      have hcoef : |((ArithmeticFunction.moebius q : ℤ) : ℝ)| / (Nat.totient q : ℝ) ≤ 1 := by
        rw [div_le_one hphi_pos]; linarith
      calc |((ArithmeticFunction.moebius q : ℤ) : ℝ)| / (Nat.totient q : ℝ) *
              ‖∑ n ∈ Finset.Icc 1 N, (W ((n : ℝ) / (N : ℝ)) : ℂ) * SingleNSquareShiftFiveHalvesGrhAux.e ((n : ℝ) * β)‖
          ≤ 1 * (KW2 / (16 * (N : ℝ) * β ^ 2)) :=
            mul_le_mul hcoef hV (norm_nonneg _) zero_le_one
        _ = KW2 / (16 * (N : ℝ) * β ^ 2) := one_mul _
    calc ‖SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q β‖ ^ 2
        ≤ (KW2 / (16 * (N : ℝ) * β ^ 2)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hM_le 2
      _ = (KW2 ^ 2 / (256 * (N : ℝ) ^ 2)) * ((1 : ℝ) / β ^ 4) := by ring
  have hMcont : Continuous (fun β : ℝ => ‖SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q β‖ ^ 2) :=
    (continuous_norm.comp (SingleNSquareShiftFiveHalvesGrhAux.M_arc_continuous W N q)).pow 2
  have hRcont : ContinuousOn (fun β : ℝ => (KW2 ^ 2 / (256 * (N : ℝ) ^ 2)) * ((1 : ℝ) / β ^ 4))
      (Set.uIcc a b) := by
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    have hxpos : 0 < x := lt_of_lt_of_le ha hx.1
    exact (continuousAt_const.mul (continuousAt_const.div (continuousAt_id.pow 4) (pow_pos hxpos 4).ne')).continuousWithinAt
  calc intervalIntegral (fun β : ℝ => ‖SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q β‖ ^ 2) a b volume
      ≤ intervalIntegral (fun β : ℝ => (KW2 ^ 2 / (256 * (N : ℝ) ^ 2)) * ((1 : ℝ) / β ^ 4)) a b volume :=
        intervalIntegral.integral_mono_on hab (hMcont.intervalIntegrable _ _)
          hRcont.intervalIntegrable hpt
    _ = (KW2 ^ 2 / (256 * (N : ℝ) ^ 2)) * intervalIntegral (fun β : ℝ => (1 : ℝ) / β ^ 4) a b volume :=
        intervalIntegral.integral_const_mul _ _
    _ ≤ (KW2 ^ 2 / (256 * (N : ℝ) ^ 2)) * (1 / (3 * a ^ 3)) :=
        mul_le_mul_of_nonneg_left (integral_inv_pow4_le ha hab) (by positivity)
    _ = KW2 ^ 2 / (768 * (N : ℝ) ^ 2 * a ^ 3) := by ring

private lemma outer_Marc_sq_neg_le {W : ℝ → ℝ} {KW2 : ℝ} (hKW2 : 0 ≤ KW2)
    (hWsupp : Function.support W ⊆ Set.Icc (1 / 5 : ℝ) (4 / 5))
    (hW2nd : ∀ x h : ℝ, |W (x + 2 * h) - 2 * W (x + h) + W x| ≤ KW2 * h ^ 2)
    {N q : ℕ} (hN : 20 ≤ N) (hq : 1 ≤ q) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1 / 2) :
    intervalIntegral (fun β : ℝ => ‖SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q β‖ ^ 2) (-b) (-a) volume ≤
      KW2 ^ 2 / (768 * (N : ℝ) ^ 2 * a ^ 3) := by
  have heven : ∀ β : ℝ, ‖SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q (-β)‖ = ‖SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q β‖ := by
    intro β
    have hconj : SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q (-β) = starRingEnd ℂ (SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q β) := by
      unfold SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn
      rw [map_mul, Complex.conj_ofReal, map_sum]
      refine congrArg (_ * ·) (Finset.sum_congr rfl fun n _ => ?_)
      rw [map_mul, Complex.conj_ofReal, SingleNSquareShiftFiveHalvesGrhAux.conj_e]
      exact congrArg (_ * ·) (congrArg SingleNSquareShiftFiveHalvesGrhAux.e (by ring))
    rw [hconj, Complex.norm_conj]
  have hcomp := intervalIntegral.integral_comp_neg (fun β : ℝ => ‖SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q β‖ ^ 2)
    (a := a) (b := b)
  have heq : intervalIntegral (fun β : ℝ => ‖SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q β‖ ^ 2) (-b) (-a) volume =
      intervalIntegral (fun β : ℝ => ‖SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q β‖ ^ 2) a b volume := by
    rw [← hcomp]
    exact intervalIntegral.integral_congr fun β _ => congrArg (· ^ 2) (heven β)
  rw [heq]
  exact outer_Marc_sq_integral_le hKW2 hWsupp hW2nd hN hq ha hab hb

private lemma sum_inv_sqrt_le (L : ℕ) :
    ∑ q ∈ Finset.Icc 1 L, (1 : ℝ) / Real.sqrt (q : ℝ) ≤ 2 * Real.sqrt (L : ℝ) := by
  induction L with
  | zero => simp
  | succ k ih =>
    have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
    rw [hsplit, Finset.sum_insert hnot]
    have hstep : 1 / Real.sqrt ((k + 1 : ℕ) : ℝ) ≤
        2 * Real.sqrt ((k + 1 : ℕ) : ℝ) - 2 * Real.sqrt (k : ℝ) := by
      have hk1 : (0 : ℝ) < Real.sqrt ((k + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
      have hdiff : (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ)) *
          (Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ)) = 1 := by
        have h1 : Real.sqrt ((k + 1 : ℕ) : ℝ) ^ 2 = ((k + 1 : ℕ) : ℝ) := Real.sq_sqrt (by positivity)
        have h2 : Real.sqrt (k : ℝ) ^ 2 = (k : ℝ) := Real.sq_sqrt (by positivity)
        push_cast at h1 ⊢; nlinarith
      have hsum_le : Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ) ≤
          2 * Real.sqrt ((k + 1 : ℕ) : ℝ) := by
        have : Real.sqrt (k : ℝ) ≤ Real.sqrt ((k + 1 : ℕ) : ℝ) :=
          Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ k)
        linarith
      rw [div_le_iff₀ hk1]
      nlinarith
    linarith

private lemma per_q_replacement_cut_bound {W : ℝ → ℝ} {KW0 KW2 C_gal : ℝ}
    (hKW0 : 0 ≤ KW0) (hKW2 : 0 ≤ KW2) (hCgal : 0 < C_gal)
    (hWsupp : Function.support W ⊆ Set.Icc (1 / 5 : ℝ) (4 / 5))
    (hWbdd : ∀ x : ℝ, |W x| ≤ KW0)
    (hW2nd : ∀ x h : ℝ, |W (x + 2 * h) - 2 * W (x + h) + W x| ≤ KW2 * h ^ 2)
    {N M R₀ q : ℕ} (hN20 : 20 ≤ N) (hM1 : 1 ≤ M) (hR₀ : 1 ≤ R₀) (h10 : 10 * R₀ ≤ M)
    (hM4 : (M : ℝ) ^ 4 ≤ (N : ℝ)) (hq1 : 1 ≤ q) (hq2R : q ≤ 2 * R₀)
    (hGalN : ∀ (q' : ℕ) (Δ : ℝ), 1 ≤ q' → q' ≤ 2 * R₀ → 1 / (N : ℝ) ≤ Δ → Δ ≤ 1 / (2 * (q' : ℝ)) →
      intervalIntegral (fun β : ℝ =>
        ∑ a ∈ (Finset.Icc 1 q').filter (fun a => Nat.Coprime a q'),
          ‖SingleNSquareShiftFiveHalvesGrhAux.P_sum W N ((a : ℝ) / (q' : ℝ) + β) - SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q' β‖ ^ 2)
        (-Δ) Δ volume ≤
      C_gal * (q' : ℝ) * Δ * (N : ℝ) * (Real.log (N : ℝ)) ^ 2) :
    let Δ_q : ℝ := (R₀ : ℝ) / (4 * (q : ℝ) * (M : ℝ) ^ 2)
    intervalIntegral (fun β : ℝ =>
      ∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
        ‖SingleNSquareShiftFiveHalvesGrhAux.P_sum W N ((a : ℝ) / (q : ℝ) + β) ^ 2 - SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q β ^ 2‖)
      (-Δ_q) Δ_q volume ≤
    C_gal * (R₀ : ℝ) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 / (4 * (M : ℝ) ^ 2) +
    2 * Real.sqrt C_gal * KW0 * Real.sqrt (q : ℝ) * Real.sqrt (M : ℝ) * Real.sqrt (N : ℝ) * Real.log (N : ℝ) +
    (Real.sqrt C_gal * KW2 / 8) * Real.sqrt (q : ℝ) * Real.sqrt (R₀ : ℝ) * (N : ℝ) * Real.log (N : ℝ) /
      ((M : ℝ) ^ 2 * Real.sqrt (M : ℝ)) := by
  intro Δ_q
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have hR₀pos : (0 : ℝ) < (R₀ : ℝ) := by exact_mod_cast hR₀
  have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have h10R : 10 * (R₀ : ℝ) ≤ (M : ℝ) := by exact_mod_cast h10
  have hq2Rr : (q : ℝ) ≤ 2 * (R₀ : ℝ) := by exact_mod_cast hq2R
  have hΔq_pos : 0 < Δ_q := by dsimp only [Δ_q]; positivity
  have hΔq_lo : 1 / (N : ℝ) ≤ Δ_q := by
    dsimp only [Δ_q]
    rw [div_le_div_iff₀ hNpos (by positivity)]
    have hqM : 4 * (q : ℝ) * (M : ℝ) ^ 2 ≤ (M : ℝ) ^ 3 := by nlinarith
    have hM34 : (M : ℝ) ^ 3 ≤ (M : ℝ) ^ 4 := by
      have hMge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
      nlinarith [pow_nonneg hMpos.le 3]
    have hR1 : (1 : ℝ) ≤ (R₀ : ℝ) := by exact_mod_cast hR₀
    nlinarith
  have hΔq_hi : Δ_q ≤ 1 / (2 * (q : ℝ)) := by
    dsimp only [Δ_q]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hMge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
    have hRleM2 : (R₀ : ℝ) ≤ (M : ℝ) ^ 2 := by nlinarith
    nlinarith [mul_pos hqpos hMpos]
  have hΔq_half : Δ_q ≤ 1 / 2 := le_trans hΔq_hi (by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
    linarith)
  let A_q := (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q)
  have hAcard : (A_q.card : ℝ) = (Nat.totient q : ℝ) := by exact_mod_cast SingleNSquareShiftFiveHalvesGrhAux.card_coprime_Icc q hq1
  have hphi_ge1 : (1 : ℝ) ≤ (Nat.totient q : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq1
  have hphi_le_q : (Nat.totient q : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.totient_le q
  let D2 : ℝ → ℝ := fun β => ∑ a ∈ A_q, ‖SingleNSquareShiftFiveHalvesGrhAux.P_sum W N ((a : ℝ) / (q : ℝ) + β) - SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q β‖ ^ 2
  let M2 : ℝ → ℝ := fun β => (Nat.totient q : ℝ) * ‖SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q β‖ ^ 2
  have hD2_cont : Continuous D2 := SingleNSquareShiftFiveHalvesGrhAux.cont_finset_sum _ fun a _ =>
    (continuous_norm.comp (((SingleNSquareShiftFiveHalvesGrhAux.P_sum_continuous W N).comp
      (continuous_const.add continuous_id)).sub (SingleNSquareShiftFiveHalvesGrhAux.M_arc_continuous W N q))).pow 2
  have hM2_cont : Continuous M2 :=
    continuous_const.mul ((continuous_norm.comp (SingleNSquareShiftFiveHalvesGrhAux.M_arc_continuous W N q)).pow 2)
  have hLHS_cont : Continuous (fun β : ℝ =>
      ∑ a ∈ A_q, ‖SingleNSquareShiftFiveHalvesGrhAux.P_sum W N ((a : ℝ) / (q : ℝ) + β) ^ 2 - SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q β ^ 2‖) :=
    SingleNSquareShiftFiveHalvesGrhAux.cont_finset_sum _ fun a _ =>
      continuous_norm.comp ((((SingleNSquareShiftFiveHalvesGrhAux.P_sum_continuous W N).comp
        (continuous_const.add continuous_id)).pow 2).sub ((SingleNSquareShiftFiveHalvesGrhAux.M_arc_continuous W N q).pow 2))
  -- Pointwise: ∑_a ‖P^2 - M^2‖ ≤ D2(β) + 2 √(D2(β)) √(M2(β))
  have hpw : ∀ β : ℝ,
      (∑ a ∈ A_q, ‖SingleNSquareShiftFiveHalvesGrhAux.P_sum W N ((a : ℝ) / (q : ℝ) + β) ^ 2 - SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q β ^ 2‖) ≤
      D2 β + 2 * (Real.sqrt (D2 β) * Real.sqrt (M2 β)) := by
    intro β
    have hterm : ∀ a ∈ A_q,
        ‖SingleNSquareShiftFiveHalvesGrhAux.P_sum W N ((a : ℝ) / (q : ℝ) + β) ^ 2 - SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q β ^ 2‖ ≤
        ‖SingleNSquareShiftFiveHalvesGrhAux.P_sum W N ((a : ℝ) / (q : ℝ) + β) - SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q β‖ ^ 2 +
        2 * (‖SingleNSquareShiftFiveHalvesGrhAux.P_sum W N ((a : ℝ) / (q : ℝ) + β) - SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q β‖ *
             ‖SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q β‖) := by
      intro a _
      set u := SingleNSquareShiftFiveHalvesGrhAux.P_sum W N ((a : ℝ) / (q : ℝ) + β) - SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q β
      set v := SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q β
      have hiden : SingleNSquareShiftFiveHalvesGrhAux.P_sum W N ((a : ℝ) / (q : ℝ) + β) ^ 2 - v ^ 2 = u ^ 2 + 2 * (u * v) := by
        dsimp only [u]; ring
      rw [hiden]
      calc ‖u ^ 2 + 2 * (u * v)‖
          ≤ ‖u ^ 2‖ + ‖(2 : ℂ) * (u * v)‖ := norm_add_le _ _
        _ = ‖u‖ ^ 2 + 2 * (‖u‖ * ‖v‖) := by rw [norm_pow, norm_mul, norm_mul]; norm_num
    have hcs : ∑ a ∈ A_q, ‖SingleNSquareShiftFiveHalvesGrhAux.P_sum W N ((a : ℝ) / (q : ℝ) + β) - SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q β‖ *
        ‖SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q β‖ ≤ Real.sqrt (D2 β) * Real.sqrt (M2 β) := by
      have hsq := Finset.sum_mul_sq_le_sq_mul_sq A_q
        (fun a => ‖SingleNSquareShiftFiveHalvesGrhAux.P_sum W N ((a : ℝ) / (q : ℝ) + β) - SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q β‖)
        (fun _ => ‖SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q β‖)
      have hsumM : ∑ _a ∈ A_q, ‖SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q β‖ ^ 2 = M2 β := by
        rw [Finset.sum_const, nsmul_eq_mul, hAcard]
      rw [hsumM] at hsq
      have hsqrt := Real.le_sqrt_of_sq_le hsq
      rwa [Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hsqrt
    calc ∑ a ∈ A_q, ‖SingleNSquareShiftFiveHalvesGrhAux.P_sum W N ((a : ℝ) / (q : ℝ) + β) ^ 2 - SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q β ^ 2‖
        ≤ ∑ a ∈ A_q, (‖SingleNSquareShiftFiveHalvesGrhAux.P_sum W N ((a : ℝ) / (q : ℝ) + β) - SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q β‖ ^ 2 +
            2 * (‖SingleNSquareShiftFiveHalvesGrhAux.P_sum W N ((a : ℝ) / (q : ℝ) + β) - SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q β‖ *
                 ‖SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q β‖)) := Finset.sum_le_sum hterm
      _ = D2 β + 2 * ∑ a ∈ A_q, ‖SingleNSquareShiftFiveHalvesGrhAux.P_sum W N ((a : ℝ) / (q : ℝ) + β) - SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q β‖ *
            ‖SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q β‖ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ D2 β + 2 * (Real.sqrt (D2 β) * Real.sqrt (M2 β)) := by linarith
  have hsq_int : intervalIntegral D2 (-Δ_q) Δ_q volume ≤
      C_gal * (R₀ : ℝ) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 / (4 * (M : ℝ) ^ 2) := by
    have hg := hGalN q Δ_q hq1 hq2R hΔq_lo hΔq_hi
    have heq : C_gal * (q : ℝ) * Δ_q * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 =
        C_gal * (R₀ : ℝ) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 / (4 * (M : ℝ) ^ 2) := by
      dsimp only [Δ_q]; field_simp [hqpos.ne', hMpos.ne']
    linarith
  -- Bound ∫_{-Δ_q}^{Δ_q} √(D2) √(M2) using single cut at Δ₁ = min Δ_q (M / N)
  set Δ₁ : ℝ := min Δ_q ((M : ℝ) / (N : ℝ))
  have hΔ₁_pos : 0 < Δ₁ := lt_min hΔq_pos (div_pos hMpos hNpos)
  have hΔ₁_lo : 1 / (N : ℝ) ≤ Δ₁ := le_min hΔq_lo (div_le_div_of_nonneg_right (by exact_mod_cast hM1) hNpos.le)
  have hΔ₁_le_Δq : Δ₁ ≤ Δ_q := min_le_left _ _
  have hΔ₁_le_MN : Δ₁ ≤ (M : ℝ) / (N : ℝ) := min_le_right _ _
  have hΔ₁_hi : Δ₁ ≤ 1 / (2 * (q : ℝ)) := le_trans hΔ₁_le_Δq hΔq_hi
  have hΔ₁_half : Δ₁ ≤ 1 / 2 := le_trans hΔ₁_le_Δq hΔq_half
  have hinner_cross :
      intervalIntegral (fun β => Real.sqrt (D2 β) * Real.sqrt (M2 β)) (-Δ₁) Δ₁ volume ≤
      Real.sqrt C_gal * KW0 * Real.sqrt (q : ℝ) * Real.sqrt (M : ℝ) * Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by
    have hcs := SingleNSquareShiftFiveHalvesGrhAux.integral_mul_le_sqrt_mul_sqrt (by linarith : -Δ₁ ≤ Δ₁)
      (fun β => Real.sqrt (D2 β)) (fun β => Real.sqrt (M2 β))
      (Real.continuous_sqrt.comp hD2_cont) (Real.continuous_sqrt.comp hM2_cont)
      (fun _ => Real.sqrt_nonneg _) (fun _ => Real.sqrt_nonneg _)
    have hD_sq : intervalIntegral (fun β => Real.sqrt (D2 β) ^ 2) (-Δ₁) Δ₁ volume ≤
        C_gal * (q : ℝ) * (M : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
      have heq : (fun β => Real.sqrt (D2 β) ^ 2) = D2 := by
        ext β; exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      rw [heq]
      have hg := hGalN q Δ₁ hq1 hq2R hΔ₁_lo hΔ₁_hi
      calc intervalIntegral D2 (-Δ₁) Δ₁ volume
          ≤ C_gal * (q : ℝ) * Δ₁ * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := hg
        _ ≤ C_gal * (q : ℝ) * ((M : ℝ) / (N : ℝ)) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
            gcongr
        _ = C_gal * (q : ℝ) * (M : ℝ) * (Real.log (N : ℝ)) ^ 2 := by field_simp [hNpos.ne']
    have hM_sq : intervalIntegral (fun β => Real.sqrt (M2 β) ^ 2) (-Δ₁) Δ₁ volume ≤
        KW0 ^ 2 * (N : ℝ) := by
      have heq : (fun β => Real.sqrt (M2 β) ^ 2) = M2 := by
        ext β; exact Real.sq_sqrt (by dsimp only [M2]; positivity)
      rw [heq]
      have hpm := parseval_Marc_W_le hKW0 hWbdd N q hq1 Δ₁ hΔ₁_pos.le hΔ₁_half
      have h1 : intervalIntegral M2 (-Δ₁) Δ₁ volume =
          (Nat.totient q : ℝ) * intervalIntegral (fun β => ‖SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q β‖ ^ 2) (-Δ₁) Δ₁ volume :=
        intervalIntegral.integral_const_mul _ _
      rw [h1]
      calc (Nat.totient q : ℝ) * intervalIntegral (fun β => ‖SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q β‖ ^ 2) (-Δ₁) Δ₁ volume
          ≤ (Nat.totient q : ℝ) * (KW0 ^ 2 * (N : ℝ) / (Nat.totient q : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left hpm (by positivity)
        _ = KW0 ^ 2 * (N : ℝ) / (Nat.totient q : ℝ) := by field_simp [(by linarith : (Nat.totient q : ℝ) ≠ 0)]
        _ ≤ KW0 ^ 2 * (N : ℝ) := div_le_self (by positivity) hphi_ge1
    have hsq1 : Real.sqrt (intervalIntegral (fun β => Real.sqrt (D2 β) ^ 2) (-Δ₁) Δ₁ volume) ≤
        Real.sqrt C_gal * Real.sqrt (q : ℝ) * Real.sqrt (M : ℝ) * Real.log (N : ℝ) := by
      calc Real.sqrt _
          ≤ Real.sqrt (C_gal * (q : ℝ) * (M : ℝ) * (Real.log (N : ℝ)) ^ 2) := Real.sqrt_le_sqrt hD_sq
        _ = Real.sqrt C_gal * Real.sqrt (q : ℝ) * Real.sqrt (M : ℝ) * Real.log (N : ℝ) := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
              Real.sqrt_mul (by positivity), Real.sqrt_sq hlogN]
    have hsq2 : Real.sqrt (intervalIntegral (fun β => Real.sqrt (M2 β) ^ 2) (-Δ₁) Δ₁ volume) ≤
        KW0 * Real.sqrt (N : ℝ) := by
      calc Real.sqrt _
          ≤ Real.sqrt (KW0 ^ 2 * (N : ℝ)) := Real.sqrt_le_sqrt hM_sq
        _ = KW0 * Real.sqrt (N : ℝ) := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hKW0]
    calc intervalIntegral (fun β => Real.sqrt (D2 β) * Real.sqrt (M2 β)) (-Δ₁) Δ₁ volume
        ≤ Real.sqrt (intervalIntegral (fun β => Real.sqrt (D2 β) ^ 2) (-Δ₁) Δ₁ volume) *
          Real.sqrt (intervalIntegral (fun β => Real.sqrt (M2 β) ^ 2) (-Δ₁) Δ₁ volume) := hcs
      _ ≤ (Real.sqrt C_gal * Real.sqrt (q : ℝ) * Real.sqrt (M : ℝ) * Real.log (N : ℝ)) *
          (KW0 * Real.sqrt (N : ℝ)) :=
          mul_le_mul hsq1 hsq2 (Real.sqrt_nonneg _) (by positivity)
      _ = Real.sqrt C_gal * KW0 * Real.sqrt (q : ℝ) * Real.sqrt (M : ℝ) * Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by
          ring
  have houter_cross :
      intervalIntegral (fun β => Real.sqrt (D2 β) * Real.sqrt (M2 β)) (-Δ_q) (-Δ₁) volume +
      intervalIntegral (fun β => Real.sqrt (D2 β) * Real.sqrt (M2 β)) Δ₁ Δ_q volume ≤
      (Real.sqrt C_gal * KW2 / 16) * Real.sqrt (q : ℝ) * Real.sqrt (R₀ : ℝ) * (N : ℝ) * Real.log (N : ℝ) /
        ((M : ℝ) ^ 2 * Real.sqrt (M : ℝ)) := by
    by_cases hcut : Δ_q ≤ (M : ℝ) / (N : ℝ)
    · have hΔeq : Δ₁ = Δ_q := min_eq_left hcut
      rw [hΔeq, intervalIntegral.integral_same, intervalIntegral.integral_same, add_zero]
      positivity
    · push Not at hcut
      have hΔeq : Δ₁ = (M : ℝ) / (N : ℝ) := min_eq_right hcut.le
      have hD_pos_sub : intervalIntegral D2 Δ₁ Δ_q volume ≤
          C_gal * (R₀ : ℝ) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 / (4 * (M : ℝ) ^ 2) := by
        have h1 := intervalIntegral.integral_add_adjacent_intervals
          (hD2_cont.intervalIntegrable (-Δ_q) Δ₁ (μ := volume))
          (hD2_cont.intervalIntegrable Δ₁ Δ_q (μ := volume))
        have h2 : 0 ≤ intervalIntegral D2 (-Δ_q) Δ₁ volume :=
          intervalIntegral.integral_nonneg (by linarith only [hΔ₁_pos, hΔq_pos]) fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
        linarith only [h1, h2, hsq_int]
      have hD_neg_sub : intervalIntegral D2 (-Δ_q) (-Δ₁) volume ≤
          C_gal * (R₀ : ℝ) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 / (4 * (M : ℝ) ^ 2) := by
        have h1 := intervalIntegral.integral_add_adjacent_intervals
          (hD2_cont.intervalIntegrable (-Δ_q) (-Δ₁) (μ := volume))
          (hD2_cont.intervalIntegrable (-Δ₁) Δ_q (μ := volume))
        have h2 : 0 ≤ intervalIntegral D2 (-Δ₁) Δ_q volume :=
          intervalIntegral.integral_nonneg (by linarith only [hΔ₁_pos, hΔq_pos]) fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
        linarith only [h1, h2, hsq_int]
      have hM_pos_sub : intervalIntegral M2 Δ₁ Δ_q volume ≤
          (q : ℝ) * KW2 ^ 2 * (N : ℝ) / (768 * (M : ℝ) ^ 3) := by
        have h1 : intervalIntegral M2 Δ₁ Δ_q volume =
            (Nat.totient q : ℝ) * intervalIntegral (fun β => ‖SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q β‖ ^ 2) Δ₁ Δ_q volume :=
          intervalIntegral.integral_const_mul _ _
        rw [h1]
        have hout : intervalIntegral (fun β => ‖SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q β‖ ^ 2) Δ₁ Δ_q volume ≤
            KW2 ^ 2 / (768 * (N : ℝ) ^ 2 * ((M : ℝ) / (N : ℝ)) ^ 3) := by
          have ho := outer_Marc_sq_integral_le hKW2 hWsupp hW2nd hN20 hq1 hΔ₁_pos hΔ₁_le_Δq hΔq_half
          rwa [← hΔeq]
        calc (Nat.totient q : ℝ) * intervalIntegral (fun β => ‖SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q β‖ ^ 2) Δ₁ Δ_q volume
            ≤ (q : ℝ) * (KW2 ^ 2 / (768 * (N : ℝ) ^ 2 * ((M : ℝ) / (N : ℝ)) ^ 3)) :=
              mul_le_mul hphi_le_q hout (intervalIntegral.integral_nonneg hΔ₁_le_Δq fun _ _ => sq_nonneg _)
                hqpos.le
          _ = (q : ℝ) * KW2 ^ 2 * (N : ℝ) / (768 * (M : ℝ) ^ 3) := by
              field_simp [hNpos.ne', hMpos.ne']
      have hM_neg_sub : intervalIntegral M2 (-Δ_q) (-Δ₁) volume ≤
          (q : ℝ) * KW2 ^ 2 * (N : ℝ) / (768 * (M : ℝ) ^ 3) := by
        have h1 : intervalIntegral M2 (-Δ_q) (-Δ₁) volume =
            (Nat.totient q : ℝ) * intervalIntegral (fun β => ‖SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q β‖ ^ 2) (-Δ_q) (-Δ₁) volume :=
          intervalIntegral.integral_const_mul _ _
        rw [h1]
        have hout : intervalIntegral (fun β => ‖SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q β‖ ^ 2) (-Δ_q) (-Δ₁) volume ≤
            KW2 ^ 2 / (768 * (N : ℝ) ^ 2 * ((M : ℝ) / (N : ℝ)) ^ 3) := by
          have ho := outer_Marc_sq_neg_le hKW2 hWsupp hW2nd hN20 hq1 hΔ₁_pos hΔ₁_le_Δq hΔq_half
          rwa [← hΔeq]
        calc (Nat.totient q : ℝ) * intervalIntegral (fun β => ‖SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q β‖ ^ 2) (-Δ_q) (-Δ₁) volume
            ≤ (q : ℝ) * (KW2 ^ 2 / (768 * (N : ℝ) ^ 2 * ((M : ℝ) / (N : ℝ)) ^ 3)) :=
              mul_le_mul hphi_le_q hout (intervalIntegral.integral_nonneg (by linarith only [hΔ₁_le_Δq]) fun _ _ => sq_nonneg _)
                hqpos.le
          _ = (q : ℝ) * KW2 ^ 2 * (N : ℝ) / (768 * (M : ℝ) ^ 3) := by
              field_simp [hNpos.ne', hMpos.ne']
      have hone_side : ∀ {u v : ℝ}, u ≤ v →
          intervalIntegral D2 u v volume ≤ C_gal * (R₀ : ℝ) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 / (4 * (M : ℝ) ^ 2) →
          intervalIntegral M2 u v volume ≤ (q : ℝ) * KW2 ^ 2 * (N : ℝ) / (768 * (M : ℝ) ^ 3) →
          intervalIntegral (fun β => Real.sqrt (D2 β) * Real.sqrt (M2 β)) u v volume ≤
            (Real.sqrt C_gal * KW2 / 32) * Real.sqrt (q : ℝ) * Real.sqrt (R₀ : ℝ) * (N : ℝ) * Real.log (N : ℝ) /
              ((M : ℝ) ^ 2 * Real.sqrt (M : ℝ)) := by
        intro u v huv hDu hMu
        have hcs := SingleNSquareShiftFiveHalvesGrhAux.integral_mul_le_sqrt_mul_sqrt huv
          (fun β => Real.sqrt (D2 β)) (fun β => Real.sqrt (M2 β))
          (Real.continuous_sqrt.comp hD2_cont) (Real.continuous_sqrt.comp hM2_cont)
          (fun _ => Real.sqrt_nonneg _) (fun _ => Real.sqrt_nonneg _)
        have hDsq : (fun β => Real.sqrt (D2 β) ^ 2) = D2 := by
          ext β; exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        have hMsq : (fun β => Real.sqrt (M2 β) ^ 2) = M2 := by
          ext β; exact Real.sq_sqrt (by dsimp only [M2]; positivity)
        rw [hDsq, hMsq] at hcs
        have hprod :
            (C_gal * (R₀ : ℝ) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 / (4 * (M : ℝ) ^ 2)) *
            ((q : ℝ) * KW2 ^ 2 * (N : ℝ) / (768 * (M : ℝ) ^ 3)) ≤
            ((Real.sqrt C_gal * KW2 / 32) * Real.sqrt (q : ℝ) * Real.sqrt (R₀ : ℝ) * (N : ℝ) * Real.log (N : ℝ) /
              ((M : ℝ) ^ 2 * Real.sqrt (M : ℝ))) ^ 2 := by
          have hrhs :
              ((Real.sqrt C_gal * KW2 / 32) * Real.sqrt (q : ℝ) * Real.sqrt (R₀ : ℝ) * (N : ℝ) * Real.log (N : ℝ) /
                ((M : ℝ) ^ 2 * Real.sqrt (M : ℝ))) ^ 2 =
              (C_gal * KW2 ^ 2 * (q : ℝ) * (R₀ : ℝ) * (N : ℝ) ^ 2 * (Real.log (N : ℝ)) ^ 2) /
                (1024 * (M : ℝ) ^ 5) := by
            rw [div_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, div_pow, mul_pow,
              Real.sq_sqrt hCgal.le, Real.sq_sqrt hqpos.le, Real.sq_sqrt hR₀pos.le,
              Real.sq_sqrt hMpos.le]
            ring
          have hlhs :
              (C_gal * (R₀ : ℝ) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 / (4 * (M : ℝ) ^ 2)) *
              ((q : ℝ) * KW2 ^ 2 * (N : ℝ) / (768 * (M : ℝ) ^ 3)) =
              (C_gal * KW2 ^ 2 * (q : ℝ) * (R₀ : ℝ) * (N : ℝ) ^ 2 * (Real.log (N : ℝ)) ^ 2) /
                (3072 * (M : ℝ) ^ 5) := by ring
          rw [hlhs, hrhs]
          exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith [pow_pos hMpos 5])
        exact le_trans hcs (by
          rw [← Real.sqrt_mul (intervalIntegral.integral_nonneg huv fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
          calc Real.sqrt (intervalIntegral D2 u v volume * intervalIntegral M2 u v volume)
              ≤ Real.sqrt (((Real.sqrt C_gal * KW2 / 32) * Real.sqrt (q : ℝ) * Real.sqrt (R₀ : ℝ) *
                  (N : ℝ) * Real.log (N : ℝ) / ((M : ℝ) ^ 2 * Real.sqrt (M : ℝ))) ^ 2) :=
                Real.sqrt_le_sqrt ((mul_le_mul hDu hMu
                  (intervalIntegral.integral_nonneg huv fun _ _ => mul_nonneg (by positivity) (sq_nonneg _))
                  (by positivity)).trans hprod)
            _ = _ := Real.sqrt_sq (by positivity))
      have hp1 := hone_side hΔ₁_le_Δq hD_pos_sub hM_pos_sub
      have hp2 := hone_side (by linarith only [hΔ₁_le_Δq] : -Δ_q ≤ -Δ₁) hD_neg_sub hM_neg_sub
      have hsum2 : (Real.sqrt C_gal * KW2 / 32) * Real.sqrt (q : ℝ) * Real.sqrt (R₀ : ℝ) * (N : ℝ) * Real.log (N : ℝ) /
          ((M : ℝ) ^ 2 * Real.sqrt (M : ℝ)) +
        (Real.sqrt C_gal * KW2 / 32) * Real.sqrt (q : ℝ) * Real.sqrt (R₀ : ℝ) * (N : ℝ) * Real.log (N : ℝ) /
          ((M : ℝ) ^ 2 * Real.sqrt (M : ℝ)) =
        (Real.sqrt C_gal * KW2 / 16) * Real.sqrt (q : ℝ) * Real.sqrt (R₀ : ℝ) * (N : ℝ) * Real.log (N : ℝ) /
          ((M : ℝ) ^ 2 * Real.sqrt (M : ℝ)) := by ring
      linarith only [hp1, hp2, hsum2]
  have hcross_tot :
      intervalIntegral (fun β => Real.sqrt (D2 β) * Real.sqrt (M2 β)) (-Δ_q) Δ_q volume ≤
      Real.sqrt C_gal * KW0 * Real.sqrt (q : ℝ) * Real.sqrt (M : ℝ) * Real.sqrt (N : ℝ) * Real.log (N : ℝ) +
      (Real.sqrt C_gal * KW2 / 16) * Real.sqrt (q : ℝ) * Real.sqrt (R₀ : ℝ) * (N : ℝ) * Real.log (N : ℝ) /
        ((M : ℝ) ^ 2 * Real.sqrt (M : ℝ)) := by
    have hcontC : Continuous (fun β => Real.sqrt (D2 β) * Real.sqrt (M2 β)) :=
      (Real.continuous_sqrt.comp hD2_cont).mul (Real.continuous_sqrt.comp hM2_cont)
    have hs1 := intervalIntegral.integral_add_adjacent_intervals
      (hcontC.intervalIntegrable (-Δ_q) (-Δ₁) (μ := volume)) (hcontC.intervalIntegrable (-Δ₁) Δ₁ (μ := volume))
    have hs2 := intervalIntegral.integral_add_adjacent_intervals
      (hcontC.intervalIntegrable (-Δ_q) Δ₁ (μ := volume)) (hcontC.intervalIntegrable Δ₁ Δ_q (μ := volume))
    linarith only [hs1, hs2, hinner_cross, houter_cross]
  have hcontRHS : Continuous (fun β => D2 β + 2 * (Real.sqrt (D2 β) * Real.sqrt (M2 β))) :=
    hD2_cont.add (continuous_const.mul ((Real.continuous_sqrt.comp hD2_cont).mul (Real.continuous_sqrt.comp hM2_cont)))
  have hint_mono :
      intervalIntegral (fun β : ℝ =>
        ∑ a ∈ A_q, ‖SingleNSquareShiftFiveHalvesGrhAux.P_sum W N ((a : ℝ) / (q : ℝ) + β) ^ 2 - SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q β ^ 2‖)
        (-Δ_q) Δ_q volume ≤
      intervalIntegral D2 (-Δ_q) Δ_q volume +
      2 * intervalIntegral (fun β => Real.sqrt (D2 β) * Real.sqrt (M2 β)) (-Δ_q) Δ_q volume := by
    calc intervalIntegral _ (-Δ_q) Δ_q volume
        ≤ intervalIntegral (fun β => D2 β + 2 * (Real.sqrt (D2 β) * Real.sqrt (M2 β))) (-Δ_q) Δ_q volume :=
          intervalIntegral.integral_mono_on (by linarith) (hLHS_cont.intervalIntegrable _ _)
            (hcontRHS.intervalIntegrable _ _) fun β _ => hpw β
      _ = intervalIntegral D2 (-Δ_q) Δ_q volume +
          2 * intervalIntegral (fun β => Real.sqrt (D2 β) * Real.sqrt (M2 β)) (-Δ_q) Δ_q volume := by
          have h2cont : Continuous (fun β => (2 : ℝ) * (Real.sqrt (D2 β) * Real.sqrt (M2 β))) :=
            continuous_const.mul ((Real.continuous_sqrt.comp hD2_cont).mul (Real.continuous_sqrt.comp hM2_cont))
          rw [intervalIntegral.integral_add (hD2_cont.intervalIntegrable (-Δ_q) Δ_q (μ := volume))
            (h2cont.intervalIntegrable (-Δ_q) Δ_q (μ := volume)),
            intervalIntegral.integral_const_mul]
  have h2x : 2 * ((Real.sqrt C_gal * KW2 / 16) * Real.sqrt (q : ℝ) * Real.sqrt (R₀ : ℝ) * (N : ℝ) * Real.log (N : ℝ) /
      ((M : ℝ) ^ 2 * Real.sqrt (M : ℝ))) =
      (Real.sqrt C_gal * KW2 / 8) * Real.sqrt (q : ℝ) * Real.sqrt (R₀ : ℝ) * (N : ℝ) * Real.log (N : ℝ) /
      ((M : ℝ) ^ 2 * Real.sqrt (M : ℝ)) := by ring
  linarith only [hint_mono, hsq_int, hcross_tot, h2x]


private lemma major_arc_replacement_bound_gen {W φ : ℝ → ℝ} {KW0 KW2 C_pois C_gal : ℝ}
    (hKW0 : 0 ≤ KW0) (hKW2 : 0 ≤ KW2) (hCpois : 0 < C_pois) (hCgal : 0 < C_gal)
    (hWsupp : Function.support W ⊆ Set.Icc (1 / 5 : ℝ) (4 / 5))
    (hWbdd : ∀ x : ℝ, |W x| ≤ KW0)
    (hW2nd : ∀ x h : ℝ, |W (x + 2 * h) - 2 * W (x + h) + W x| ≤ KW2 * h ^ 2)
    (hPois : ∀ (M q : ℕ) (a : ℤ) (θ : ℝ), 2 ≤ M → 1 ≤ q → q ≤ M → Int.gcd a q = 1 →
      let β : ℝ := θ - (a : ℝ) / (q : ℝ)
      (|β| ≤ 1 / ((q : ℝ) * (M : ℝ)) →
        ‖SingleNSquareShiftFiveHalvesGrhAux.S_phi_fn φ M θ‖ ≤
          C_pois * ((M : ℝ) / Real.sqrt ((q : ℝ) * (1 + (M : ℝ) ^ 2 * |β|)) + Real.sqrt (M : ℝ))) ∧
      (10 * q ≤ M → |β| ≤ 1 / (8 * (q : ℝ) * (M : ℝ)) →
        ‖SingleNSquareShiftFiveHalvesGrhAux.S_phi_fn φ M θ‖ ≤
          C_pois * ((M : ℝ) / (Real.sqrt (q : ℝ) * (1 + (M : ℝ) ^ 2 * |β|) ^ 2))))
    {N M R₀ : ℕ} (hN20 : 20 ≤ N) (hM1 : 1 ≤ M) (hR₀ : 1 ≤ R₀) (h10 : 10 * R₀ ≤ M)
    (hM4 : (M : ℝ) ^ 4 ≤ (N : ℝ))
    (hGalN : ∀ (q' : ℕ) (Δ : ℝ), 1 ≤ q' → q' ≤ 2 * R₀ → 1 / (N : ℝ) ≤ Δ → Δ ≤ 1 / (2 * (q' : ℝ)) →
      intervalIntegral (fun β : ℝ =>
        ∑ a ∈ (Finset.Icc 1 q').filter (fun a => Nat.Coprime a q'),
          ‖SingleNSquareShiftFiveHalvesGrhAux.P_sum W N ((a : ℝ) / (q' : ℝ) + β) - SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q' β‖ ^ 2)
        (-Δ) Δ volume ≤
      C_gal * (q' : ℝ) * Δ * (N : ℝ) * (Real.log (N : ℝ)) ^ 2) :
    ‖∑ r ∈ Finset.Icc 1 R₀,
      ∑ c ∈ (Finset.Icc 1 r).filter (fun c => Nat.Coprime c r),
        let q₁ : ℕ := (2 * r) / Nat.gcd c (2 * r)
        let q₂ : ℕ := (2 * r) / Nat.gcd (c + r) (2 * r)
        let rad : ℝ := SingleNSquareShiftFiveHalvesGrhAux.arcRad M R₀ r
        intervalIntegral (fun β : ℝ =>
          ((SingleNSquareShiftFiveHalvesGrhAux.P_sum W N ((c : ℝ) / (2 * (r : ℝ)) + β) ^ 2 - SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q₁ β ^ 2) *
              SingleNSquareShiftFiveHalvesGrhAux.e (-(N : ℝ) * ((c : ℝ) / (2 * (r : ℝ)) + β)) +
            (SingleNSquareShiftFiveHalvesGrhAux.P_sum W N (((c : ℝ) + (r : ℝ)) / (2 * (r : ℝ)) + β) ^ 2 - SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q₂ β ^ 2) *
              SingleNSquareShiftFiveHalvesGrhAux.e (-(N : ℝ) * (((c : ℝ) + (r : ℝ)) / (2 * (r : ℝ)) + β))) *
            SingleNSquareShiftFiveHalvesGrhAux.S_phi_fn φ M ((c : ℝ) / (r : ℝ) + 2 * β))
          (-rad) rad volume‖ ≤
      C_pois * C_gal * (R₀ : ℝ) * Real.sqrt (R₀ : ℝ) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 / (M : ℝ) +
      4 * Real.sqrt 2 * C_pois * Real.sqrt C_gal * KW0 * (R₀ : ℝ) * (M : ℝ) * Real.sqrt (M : ℝ) *
        Real.sqrt (N : ℝ) * Real.log (N : ℝ) +
      (Real.sqrt 2 / 4) * C_pois * Real.sqrt C_gal * KW2 * (R₀ : ℝ) * Real.sqrt (R₀ : ℝ) * (N : ℝ) *
        Real.log (N : ℝ) / ((M : ℝ) * Real.sqrt (M : ℝ)) := by
  have hM2 : 2 ≤ M := by omega
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
  have hR₀pos : (0 : ℝ) < (R₀ : ℝ) := by exact_mod_cast hR₀
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have h10R : 10 * (R₀ : ℝ) ≤ (M : ℝ) := by exact_mod_cast h10
  let arcTerm : ℕ × ℕ × Fin 2 → ℂ := fun x =>
    let r := x.1
    let c := x.2.1
    let j := x.2.2
    let q := (SingleNSquareShiftFiveHalvesGrhAux.arcRed x).1
    intervalIntegral (fun β : ℝ =>
      (SingleNSquareShiftFiveHalvesGrhAux.P_sum W N (SingleNSquareShiftFiveHalvesGrhAux.arcCenter r c j + β) ^ 2 - SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q β ^ 2) *
        SingleNSquareShiftFiveHalvesGrhAux.e (-(N : ℝ) * (SingleNSquareShiftFiveHalvesGrhAux.arcCenter r c j + β)) *
        SingleNSquareShiftFiveHalvesGrhAux.S_phi_fn φ M ((c : ℝ) / (r : ℝ) + 2 * β))
      (-SingleNSquareShiftFiveHalvesGrhAux.arcRad M R₀ r) (SingleNSquareShiftFiveHalvesGrhAux.arcRad M R₀ r) volume
  -- Rewrite the double sum over (r, c) as a sum over arcIndex R₀
  have hrew : (∑ r ∈ Finset.Icc 1 R₀,
      ∑ c ∈ (Finset.Icc 1 r).filter (fun c => Nat.Coprime c r),
        let q₁ : ℕ := (2 * r) / Nat.gcd c (2 * r)
        let q₂ : ℕ := (2 * r) / Nat.gcd (c + r) (2 * r)
        let rad : ℝ := SingleNSquareShiftFiveHalvesGrhAux.arcRad M R₀ r
        intervalIntegral (fun β : ℝ =>
          ((SingleNSquareShiftFiveHalvesGrhAux.P_sum W N ((c : ℝ) / (2 * (r : ℝ)) + β) ^ 2 - SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q₁ β ^ 2) *
              SingleNSquareShiftFiveHalvesGrhAux.e (-(N : ℝ) * ((c : ℝ) / (2 * (r : ℝ)) + β)) +
            (SingleNSquareShiftFiveHalvesGrhAux.P_sum W N (((c : ℝ) + (r : ℝ)) / (2 * (r : ℝ)) + β) ^ 2 - SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q₂ β ^ 2) *
              SingleNSquareShiftFiveHalvesGrhAux.e (-(N : ℝ) * (((c : ℝ) + (r : ℝ)) / (2 * (r : ℝ)) + β))) *
            SingleNSquareShiftFiveHalvesGrhAux.S_phi_fn φ M ((c : ℝ) / (r : ℝ) + 2 * β))
          (-rad) rad volume) = ∑ x ∈ SingleNSquareShiftFiveHalvesGrhAux.arcIndex R₀, arcTerm x := by
    unfold SingleNSquareShiftFiveHalvesGrhAux.arcIndex
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_image (by intro a _ b _ h; simpa using h)]
        rw [Fin.sum_univ_two]
        dsimp only [arcTerm, SingleNSquareShiftFiveHalvesGrhAux.arcCenter, SingleNSquareShiftFiveHalvesGrhAux.arcRed]
        simp only [Fin.isValue, ite_true, Fin.one_eq_zero_iff, Nat.reduceEqDiff, ite_false]
        have hcont0 : Continuous (fun β : ℝ =>
            (SingleNSquareShiftFiveHalvesGrhAux.P_sum W N ((c : ℝ) / (2 * (r : ℝ)) + β) ^ 2 -
              SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N ((2 * r) / Nat.gcd c (2 * r)) β ^ 2) *
              SingleNSquareShiftFiveHalvesGrhAux.e (-(N : ℝ) * ((c : ℝ) / (2 * (r : ℝ)) + β)) *
              SingleNSquareShiftFiveHalvesGrhAux.S_phi_fn φ M ((c : ℝ) / (r : ℝ) + 2 * β)) :=
          ((((SingleNSquareShiftFiveHalvesGrhAux.P_sum_continuous W N).comp (continuous_const.add continuous_id)).pow 2).sub
            ((SingleNSquareShiftFiveHalvesGrhAux.M_arc_continuous W N _).pow 2)).mul
            (SingleNSquareShiftFiveHalvesGrhAux.e_continuous.comp (continuous_const.mul (continuous_const.add continuous_id))) |>.mul
            ((SingleNSquareShiftFiveHalvesGrhAux.S_phi_continuous φ M).comp (continuous_const.add (continuous_const.mul continuous_id)))
        have hcont1 : Continuous (fun β : ℝ =>
            (SingleNSquareShiftFiveHalvesGrhAux.P_sum W N (((c : ℝ) + (r : ℝ)) / (2 * (r : ℝ)) + β) ^ 2 -
              SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N ((2 * r) / Nat.gcd (c + r) (2 * r)) β ^ 2) *
              SingleNSquareShiftFiveHalvesGrhAux.e (-(N : ℝ) * (((c : ℝ) + (r : ℝ)) / (2 * (r : ℝ)) + β)) *
              SingleNSquareShiftFiveHalvesGrhAux.S_phi_fn φ M ((c : ℝ) / (r : ℝ) + 2 * β)) :=
          ((((SingleNSquareShiftFiveHalvesGrhAux.P_sum_continuous W N).comp (continuous_const.add continuous_id)).pow 2).sub
            ((SingleNSquareShiftFiveHalvesGrhAux.M_arc_continuous W N _).pow 2)).mul
            (SingleNSquareShiftFiveHalvesGrhAux.e_continuous.comp (continuous_const.mul (continuous_const.add continuous_id))) |>.mul
            ((SingleNSquareShiftFiveHalvesGrhAux.S_phi_continuous φ M).comp (continuous_const.add (continuous_const.mul continuous_id)))
        rw [← intervalIntegral.integral_add (hcont0.intervalIntegrable _ _) (hcont1.intervalIntegrable _ _)]
        refine intervalIntegral.integral_congr fun β _ => ?_
        ring
      · intro c₁ _ c₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        rw [Finset.mem_image] at hx₁ hx₂
        rcases hx₁ with ⟨j₁, _, rfl⟩
        rcases hx₂ with ⟨j₂, _, h2⟩
        exact hne (by simpa using (congrArg (fun t => t.2.1) h2).symm)
    · intro r₁ _ r₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      rw [Finset.mem_biUnion] at hx₁ hx₂
      rcases hx₁ with ⟨c₁, _, h1⟩
      rcases hx₂ with ⟨c₂, _, h2⟩
      rw [Finset.mem_image] at h1 h2
      rcases h1 with ⟨j₁, _, rfl⟩
      rcases h2 with ⟨j₂, _, he⟩
      exact hne (by simpa using (congrArg Prod.fst he).symm)
  -- Bound each arcTerm x by majorant indexed by arcRed x = (q, a)
  let qaBound : ℕ × ℕ → ℝ := fun p =>
    let Δ_q := (R₀ : ℝ) / (4 * (p.1 : ℝ) * (M : ℝ) ^ 2)
    (Real.sqrt 2 * C_pois * (M : ℝ) / Real.sqrt (p.1 : ℝ)) *
      intervalIntegral (fun β : ℝ =>
        ‖SingleNSquareShiftFiveHalvesGrhAux.P_sum W N ((p.2 : ℝ) / (p.1 : ℝ) + β) ^ 2 - SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N p.1 β ^ 2‖)
        (-Δ_q) Δ_q volume
  have hsingle : ∀ x ∈ SingleNSquareShiftFiveHalvesGrhAux.arcIndex R₀, ‖arcTerm x‖ ≤ qaBound (SingleNSquareShiftFiveHalvesGrhAux.arcRed x) := by
    intro x hx
    rcases x with ⟨r, c, j⟩
    have hx' := SingleNSquareShiftFiveHalvesGrhAux.mem_arcIndex.mp hx
    have hrp := SingleNSquareShiftFiveHalvesGrhAux.arcRed_props hx
    dsimp only [arcTerm, qaBound] at hx' hrp ⊢
    set q := (SingleNSquareShiftFiveHalvesGrhAux.arcRed (r, c, j)).1
    set a := (SingleNSquareShiftFiveHalvesGrhAux.arcRed (r, c, j)).2
    have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hx'.1
    have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hrp.1
    have hrad0 : 0 ≤ SingleNSquareShiftFiveHalvesGrhAux.arcRad M R₀ r := by unfold SingleNSquareShiftFiveHalvesGrhAux.arcRad; positivity
    have hrad_le : SingleNSquareShiftFiveHalvesGrhAux.arcRad M R₀ r ≤ (R₀ : ℝ) / (4 * (q : ℝ) * (M : ℝ) ^ 2) := by
      unfold SingleNSquareShiftFiveHalvesGrhAux.arcRad
      have hq2r : (q : ℝ) ≤ 2 * (r : ℝ) := by exact_mod_cast hrp.2.2.2.2.2.1
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : 0 < (R₀ : ℝ) * (M : ℝ) ^ 2 := by positivity
      nlinarith
    have hsqrt_r : 1 / Real.sqrt (r : ℝ) ≤ Real.sqrt 2 / Real.sqrt (q : ℝ) := by
      have hq2r : (q : ℝ) ≤ 2 * (r : ℝ) := by exact_mod_cast hrp.2.2.2.2.2.1
      have h1 : Real.sqrt (q : ℝ) ≤ Real.sqrt 2 * Real.sqrt (r : ℝ) := by
        rw [← Real.sqrt_mul (by norm_num)]; exact Real.sqrt_le_sqrt hq2r
      rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hrpos) (Real.sqrt_pos.mpr hqpos)]; linarith
    have hpt : ∀ β ∈ Set.Icc (-SingleNSquareShiftFiveHalvesGrhAux.arcRad M R₀ r) (SingleNSquareShiftFiveHalvesGrhAux.arcRad M R₀ r),
        ‖(SingleNSquareShiftFiveHalvesGrhAux.P_sum W N (SingleNSquareShiftFiveHalvesGrhAux.arcCenter r c j + β) ^ 2 - SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q β ^ 2) *
          SingleNSquareShiftFiveHalvesGrhAux.e (-(N : ℝ) * (SingleNSquareShiftFiveHalvesGrhAux.arcCenter r c j + β)) *
          SingleNSquareShiftFiveHalvesGrhAux.S_phi_fn φ M ((c : ℝ) / (r : ℝ) + 2 * β)‖ ≤
        (Real.sqrt 2 * C_pois * (M : ℝ) / Real.sqrt (q : ℝ)) *
          ‖SingleNSquareShiftFiveHalvesGrhAux.P_sum W N ((a : ℝ) / (q : ℝ) + β) ^ 2 - SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q β ^ 2‖ := by
      intro β hβ
      rw [norm_mul, norm_mul, SingleNSquareShiftFiveHalvesGrhAux.norm_e, mul_one, hrp.2.2.2.2.2.2.2.1]
      have hgcd : Int.gcd (c : ℤ) r = 1 := by simpa [Int.gcd] using hx'.2.2.2.2
      have h10r : 10 * r ≤ M := by omega
      have hβ2_le : |2 * β| ≤ 1 / (8 * (r : ℝ) * (M : ℝ)) := by
        have hβabs : |β| ≤ SingleNSquareShiftFiveHalvesGrhAux.arcRad M R₀ r := abs_le.mpr hβ
        have h2b : |2 * β| = 2 * |β| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        rw [h2b]
        calc 2 * |β| ≤ 2 * SingleNSquareShiftFiveHalvesGrhAux.arcRad M R₀ r := by linarith
          _ = (R₀ : ℝ) / (4 * (r : ℝ) * (M : ℝ) ^ 2) := by unfold SingleNSquareShiftFiveHalvesGrhAux.arcRad; ring
          _ ≤ 1 / (8 * (r : ℝ) * (M : ℝ)) := by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              nlinarith [mul_pos hrpos hMpos]
      have hS := (hPois M r (c : ℤ) ((c : ℝ) / (r : ℝ) + 2 * β) hM2 hx'.1 (by omega) hgcd).2
        h10r (by simpa [add_sub_cancel_left] using hβ2_le)
      have hden_ge : 1 ≤ (1 + (M : ℝ) ^ 2 * |((c : ℝ) / (r : ℝ) + 2 * β) - (c : ℝ) / (r : ℝ)|) ^ 2 := by
        have : 0 ≤ (M : ℝ) ^ 2 * |((c : ℝ) / (r : ℝ) + 2 * β) - (c : ℝ) / (r : ℝ)| := by positivity
        nlinarith
      have hS_le : ‖SingleNSquareShiftFiveHalvesGrhAux.S_phi_fn φ M ((c : ℝ) / (r : ℝ) + 2 * β)‖ ≤
          Real.sqrt 2 * C_pois * (M : ℝ) / Real.sqrt (q : ℝ) := by
        calc ‖SingleNSquareShiftFiveHalvesGrhAux.S_phi_fn φ M ((c : ℝ) / (r : ℝ) + 2 * β)‖
            ≤ C_pois * ((M : ℝ) / (Real.sqrt (r : ℝ) *
                (1 + (M : ℝ) ^ 2 * |((c : ℝ) / (r : ℝ) + 2 * β) - (c : ℝ) / (r : ℝ)|) ^ 2)) := hS
          _ ≤ C_pois * ((M : ℝ) / (Real.sqrt (r : ℝ) * 1)) := by
              gcongr
          _ = C_pois * (M : ℝ) * (1 / Real.sqrt (r : ℝ)) := by ring
          _ ≤ C_pois * (M : ℝ) * (Real.sqrt 2 / Real.sqrt (q : ℝ)) :=
              mul_le_mul_of_nonneg_left hsqrt_r (by positivity)
          _ = Real.sqrt 2 * C_pois * (M : ℝ) / Real.sqrt (q : ℝ) := by ring
      calc ‖SingleNSquareShiftFiveHalvesGrhAux.P_sum W N ((a : ℝ) / (q : ℝ) + β) ^ 2 - SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q β ^ 2‖ *
              ‖SingleNSquareShiftFiveHalvesGrhAux.S_phi_fn φ M ((c : ℝ) / (r : ℝ) + 2 * β)‖
          ≤ ‖SingleNSquareShiftFiveHalvesGrhAux.P_sum W N ((a : ℝ) / (q : ℝ) + β) ^ 2 - SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q β ^ 2‖ *
              (Real.sqrt 2 * C_pois * (M : ℝ) / Real.sqrt (q : ℝ)) :=
            mul_le_mul_of_nonneg_left hS_le (norm_nonneg _)
        _ = (Real.sqrt 2 * C_pois * (M : ℝ) / Real.sqrt (q : ℝ)) *
              ‖SingleNSquareShiftFiveHalvesGrhAux.P_sum W N ((a : ℝ) / (q : ℝ) + β) ^ 2 - SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q β ^ 2‖ := mul_comm _ _
    have hFcont : Continuous (fun β : ℝ =>
        (SingleNSquareShiftFiveHalvesGrhAux.P_sum W N (SingleNSquareShiftFiveHalvesGrhAux.arcCenter r c j + β) ^ 2 - SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q β ^ 2) *
          SingleNSquareShiftFiveHalvesGrhAux.e (-(N : ℝ) * (SingleNSquareShiftFiveHalvesGrhAux.arcCenter r c j + β)) *
          SingleNSquareShiftFiveHalvesGrhAux.S_phi_fn φ M ((c : ℝ) / (r : ℝ) + 2 * β)) :=
      ((((SingleNSquareShiftFiveHalvesGrhAux.P_sum_continuous W N).comp (continuous_const.add continuous_id)).pow 2).sub
        ((SingleNSquareShiftFiveHalvesGrhAux.M_arc_continuous W N q).pow 2)).mul
        (SingleNSquareShiftFiveHalvesGrhAux.e_continuous.comp (continuous_const.mul (continuous_const.add continuous_id))) |>.mul
        ((SingleNSquareShiftFiveHalvesGrhAux.S_phi_continuous φ M).comp (continuous_const.add (continuous_const.mul continuous_id)))
    have hDcont : Continuous (fun β : ℝ =>
        ‖SingleNSquareShiftFiveHalvesGrhAux.P_sum W N ((a : ℝ) / (q : ℝ) + β) ^ 2 - SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q β ^ 2‖) :=
      continuous_norm.comp ((((SingleNSquareShiftFiveHalvesGrhAux.P_sum_continuous W N).comp (continuous_const.add continuous_id)).pow 2).sub
        ((SingleNSquareShiftFiveHalvesGrhAux.M_arc_continuous W N q).pow 2))
    have hmono_int :
        intervalIntegral (fun β : ℝ =>
          ‖SingleNSquareShiftFiveHalvesGrhAux.P_sum W N ((a : ℝ) / (q : ℝ) + β) ^ 2 - SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q β ^ 2‖)
          (-SingleNSquareShiftFiveHalvesGrhAux.arcRad M R₀ r) (SingleNSquareShiftFiveHalvesGrhAux.arcRad M R₀ r) volume ≤
        intervalIntegral (fun β : ℝ =>
          ‖SingleNSquareShiftFiveHalvesGrhAux.P_sum W N ((a : ℝ) / (q : ℝ) + β) ^ 2 - SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q β ^ 2‖)
          (-((R₀ : ℝ) / (4 * (q : ℝ) * (M : ℝ) ^ 2))) ((R₀ : ℝ) / (4 * (q : ℝ) * (M : ℝ) ^ 2)) volume := by
      set r1 := SingleNSquareShiftFiveHalvesGrhAux.arcRad M R₀ r
      set r2 := (R₀ : ℝ) / (4 * (q : ℝ) * (M : ℝ) ^ 2)
      have hs1 := intervalIntegral.integral_add_adjacent_intervals
        (hDcont.intervalIntegrable (-r2) (-r1) (μ := volume)) (hDcont.intervalIntegrable (-r1) r1 (μ := volume))
      have hs2 := intervalIntegral.integral_add_adjacent_intervals
        (hDcont.intervalIntegrable (-r2) r1 (μ := volume)) (hDcont.intervalIntegrable r1 r2 (μ := volume))
      have hn1 : 0 ≤ intervalIntegral (fun β => ‖SingleNSquareShiftFiveHalvesGrhAux.P_sum W N ((a : ℝ) / (q : ℝ) + β) ^ 2 - SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q β ^ 2‖) (-r2) (-r1) volume :=
        intervalIntegral.integral_nonneg (by linarith) fun _ _ => norm_nonneg _
      have hn2 : 0 ≤ intervalIntegral (fun β => ‖SingleNSquareShiftFiveHalvesGrhAux.P_sum W N ((a : ℝ) / (q : ℝ) + β) ^ 2 - SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q β ^ 2‖) r1 r2 volume :=
        intervalIntegral.integral_nonneg hrad_le fun _ _ => norm_nonneg _
      linarith
    calc ‖intervalIntegral (fun β : ℝ =>
            (SingleNSquareShiftFiveHalvesGrhAux.P_sum W N (SingleNSquareShiftFiveHalvesGrhAux.arcCenter r c j + β) ^ 2 - SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q β ^ 2) *
              SingleNSquareShiftFiveHalvesGrhAux.e (-(N : ℝ) * (SingleNSquareShiftFiveHalvesGrhAux.arcCenter r c j + β)) *
              SingleNSquareShiftFiveHalvesGrhAux.S_phi_fn φ M ((c : ℝ) / (r : ℝ) + 2 * β))
            (-SingleNSquareShiftFiveHalvesGrhAux.arcRad M R₀ r) (SingleNSquareShiftFiveHalvesGrhAux.arcRad M R₀ r) volume‖
        ≤ intervalIntegral (fun β : ℝ =>
            ‖(SingleNSquareShiftFiveHalvesGrhAux.P_sum W N (SingleNSquareShiftFiveHalvesGrhAux.arcCenter r c j + β) ^ 2 - SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q β ^ 2) *
              SingleNSquareShiftFiveHalvesGrhAux.e (-(N : ℝ) * (SingleNSquareShiftFiveHalvesGrhAux.arcCenter r c j + β)) *
              SingleNSquareShiftFiveHalvesGrhAux.S_phi_fn φ M ((c : ℝ) / (r : ℝ) + 2 * β)‖)
            (-SingleNSquareShiftFiveHalvesGrhAux.arcRad M R₀ r) (SingleNSquareShiftFiveHalvesGrhAux.arcRad M R₀ r) volume :=
          intervalIntegral.norm_integral_le_integral_norm (by linarith)
      _ ≤ intervalIntegral (fun β : ℝ =>
            (Real.sqrt 2 * C_pois * (M : ℝ) / Real.sqrt (q : ℝ)) *
              ‖SingleNSquareShiftFiveHalvesGrhAux.P_sum W N ((a : ℝ) / (q : ℝ) + β) ^ 2 - SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q β ^ 2‖)
            (-SingleNSquareShiftFiveHalvesGrhAux.arcRad M R₀ r) (SingleNSquareShiftFiveHalvesGrhAux.arcRad M R₀ r) volume :=
          intervalIntegral.integral_mono_on (by linarith)
            ((continuous_norm.comp hFcont).intervalIntegrable _ _)
            ((continuous_const.mul hDcont).intervalIntegrable _ _) hpt
      _ = (Real.sqrt 2 * C_pois * (M : ℝ) / Real.sqrt (q : ℝ)) *
            intervalIntegral (fun β : ℝ =>
              ‖SingleNSquareShiftFiveHalvesGrhAux.P_sum W N ((a : ℝ) / (q : ℝ) + β) ^ 2 - SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q β ^ 2‖)
              (-SingleNSquareShiftFiveHalvesGrhAux.arcRad M R₀ r) (SingleNSquareShiftFiveHalvesGrhAux.arcRad M R₀ r) volume :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ (Real.sqrt 2 * C_pois * (M : ℝ) / Real.sqrt (q : ℝ)) *
            intervalIntegral (fun β : ℝ =>
              ‖SingleNSquareShiftFiveHalvesGrhAux.P_sum W N ((a : ℝ) / (q : ℝ) + β) ^ 2 - SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q β ^ 2‖)
              (-((R₀ : ℝ) / (4 * (q : ℝ) * (M : ℝ) ^ 2))) ((R₀ : ℝ) / (4 * (q : ℝ) * (M : ℝ) ^ 2)) volume :=
          mul_le_mul_of_nonneg_left hmono_int (by positivity)
  -- Group into full set of reduced pairs (q, a) with 1 ≤ q ≤ 2 R₀, 1 ≤ a ≤ q, gcd(a,q) = 1
  let qaAll : Finset (ℕ × ℕ) :=
    (Finset.Icc 1 (2 * R₀)).biUnion fun q =>
      ((Finset.Icc 1 q).filter (fun a => Nat.Coprime a q)).image (fun a => (q, a))
  have himg_sub : (SingleNSquareShiftFiveHalvesGrhAux.arcIndex R₀).image SingleNSquareShiftFiveHalvesGrhAux.arcRed ⊆ qaAll := by
    intro p hp
    rw [Finset.mem_image] at hp
    rcases hp with ⟨x, hx, rfl⟩
    have hrp := SingleNSquareShiftFiveHalvesGrhAux.arcRed_props hx
    dsimp only [qaAll]
    rw [Finset.mem_biUnion]
    refine ⟨(SingleNSquareShiftFiveHalvesGrhAux.arcRed x).1, Finset.mem_Icc.mpr ⟨hrp.1, hrp.2.1⟩, ?_⟩
    rw [Finset.mem_image]
    exact ⟨(SingleNSquareShiftFiveHalvesGrhAux.arcRed x).2, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hrp.2.2.1, hrp.2.2.2.1⟩, hrp.2.2.2.2.1⟩, rfl⟩
  have hqa_nn : ∀ p ∈ qaAll, 0 ≤ qaBound p := by
    intro p hp
    dsimp only [qaAll] at hp
    rw [Finset.mem_biUnion] at hp
    rcases hp with ⟨q, hq, ha⟩
    rw [Finset.mem_image] at ha
    rcases ha with ⟨a, _, rfl⟩
    dsimp only [qaBound]
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    have hΔnn : 0 ≤ (R₀ : ℝ) / (4 * (q : ℝ) * (M : ℝ) ^ 2) := by positivity
    exact mul_nonneg (by positivity)
      (intervalIntegral.integral_nonneg (by linarith) fun _ _ => norm_nonneg _)
  have hsum_qaAll : ∑ p ∈ qaAll, qaBound p =
      ∑ q ∈ Finset.Icc 1 (2 * R₀),
        (Real.sqrt 2 * C_pois * (M : ℝ) / Real.sqrt (q : ℝ)) *
          intervalIntegral (fun β : ℝ =>
            ∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
              ‖SingleNSquareShiftFiveHalvesGrhAux.P_sum W N ((a : ℝ) / (q : ℝ) + β) ^ 2 - SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q β ^ 2‖)
            (-((R₀ : ℝ) / (4 * (q : ℝ) * (M : ℝ) ^ 2))) ((R₀ : ℝ) / (4 * (q : ℝ) * (M : ℝ) ^ 2)) volume := by
    dsimp only [qaAll]
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.sum_image (by intro a _ b _ h; simpa using h)]
      dsimp only [qaBound]
      rw [← Finset.mul_sum]
      congr 1
      rw [← SingleNSquareShiftFiveHalvesGrhAux.int_finset_sum]
      intro a _
      exact (continuous_norm.comp ((((SingleNSquareShiftFiveHalvesGrhAux.P_sum_continuous W N).comp
        (continuous_const.add continuous_id)).pow 2).sub
        ((SingleNSquareShiftFiveHalvesGrhAux.M_arc_continuous W N q).pow 2))).intervalIntegrable _ _
    · intro q₁ _ q₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      rw [Finset.mem_image] at hp1 hp2
      rcases hp1 with ⟨a₁, _, rfl⟩
      rcases hp2 with ⟨a₂, _, h2⟩
      exact hne (by simpa using (congrArg Prod.fst h2).symm)
  -- Sum per_q_replacement_cut_bound over q ∈ Icc 1 (2 * R₀)
  have hper_q_sum :
      ∑ q ∈ Finset.Icc 1 (2 * R₀),
        (Real.sqrt 2 * C_pois * (M : ℝ) / Real.sqrt (q : ℝ)) *
          intervalIntegral (fun β : ℝ =>
            ∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
              ‖SingleNSquareShiftFiveHalvesGrhAux.P_sum W N ((a : ℝ) / (q : ℝ) + β) ^ 2 - SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q β ^ 2‖)
            (-((R₀ : ℝ) / (4 * (q : ℝ) * (M : ℝ) ^ 2))) ((R₀ : ℝ) / (4 * (q : ℝ) * (M : ℝ) ^ 2)) volume ≤
      C_pois * C_gal * (R₀ : ℝ) * Real.sqrt (R₀ : ℝ) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 / (M : ℝ) +
      4 * Real.sqrt 2 * C_pois * Real.sqrt C_gal * KW0 * (R₀ : ℝ) * (M : ℝ) * Real.sqrt (M : ℝ) *
        Real.sqrt (N : ℝ) * Real.log (N : ℝ) +
      (Real.sqrt 2 / 4) * C_pois * Real.sqrt C_gal * KW2 * (R₀ : ℝ) * Real.sqrt (R₀ : ℝ) * (N : ℝ) *
        Real.log (N : ℝ) / ((M : ℝ) * Real.sqrt (M : ℝ)) := by
    have hstep : ∀ q ∈ Finset.Icc 1 (2 * R₀),
        (Real.sqrt 2 * C_pois * (M : ℝ) / Real.sqrt (q : ℝ)) *
          intervalIntegral (fun β : ℝ =>
            ∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
              ‖SingleNSquareShiftFiveHalvesGrhAux.P_sum W N ((a : ℝ) / (q : ℝ) + β) ^ 2 - SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q β ^ 2‖)
            (-((R₀ : ℝ) / (4 * (q : ℝ) * (M : ℝ) ^ 2))) ((R₀ : ℝ) / (4 * (q : ℝ) * (M : ℝ) ^ 2)) volume ≤
        (Real.sqrt 2 * C_pois * C_gal * (R₀ : ℝ) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 / (4 * (M : ℝ))) *
          (1 / Real.sqrt (q : ℝ)) +
        (2 * Real.sqrt 2 * C_pois * Real.sqrt C_gal * KW0 * (M : ℝ) * Real.sqrt (M : ℝ) *
          Real.sqrt (N : ℝ) * Real.log (N : ℝ)) +
        ((Real.sqrt 2 / 8) * C_pois * Real.sqrt C_gal * KW2 * Real.sqrt (R₀ : ℝ) * (N : ℝ) *
          Real.log (N : ℝ) / ((M : ℝ) * Real.sqrt (M : ℝ))) := by
      intro q hq
      have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
      have hq2R : q ≤ 2 * R₀ := (Finset.mem_Icc.mp hq).2
      have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
      have hsqq : Real.sqrt (q : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hqpos).ne'
      have hcut := per_q_replacement_cut_bound hKW0 hKW2 hCgal hWsupp hWbdd hW2nd hN20 hM1 hR₀ h10 hM4 hq1 hq2R hGalN
      dsimp only at hcut
      calc (Real.sqrt 2 * C_pois * (M : ℝ) / Real.sqrt (q : ℝ)) * _
          ≤ (Real.sqrt 2 * C_pois * (M : ℝ) / Real.sqrt (q : ℝ)) *
              (C_gal * (R₀ : ℝ) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 / (4 * (M : ℝ) ^ 2) +
               2 * Real.sqrt C_gal * KW0 * Real.sqrt (q : ℝ) * Real.sqrt (M : ℝ) * Real.sqrt (N : ℝ) * Real.log (N : ℝ) +
               (Real.sqrt C_gal * KW2 / 8) * Real.sqrt (q : ℝ) * Real.sqrt (R₀ : ℝ) * (N : ℝ) * Real.log (N : ℝ) /
                 ((M : ℝ) ^ 2 * Real.sqrt (M : ℝ))) :=
            mul_le_mul_of_nonneg_left hcut (by positivity)
        _ = (Real.sqrt 2 * C_pois * C_gal * (R₀ : ℝ) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 / (4 * (M : ℝ))) *
              (1 / Real.sqrt (q : ℝ)) +
            (2 * Real.sqrt 2 * C_pois * Real.sqrt C_gal * KW0 * (M : ℝ) * Real.sqrt (M : ℝ) *
              Real.sqrt (N : ℝ) * Real.log (N : ℝ)) +
            ((Real.sqrt 2 / 8) * C_pois * Real.sqrt C_gal * KW2 * Real.sqrt (R₀ : ℝ) * (N : ℝ) *
              Real.log (N : ℝ) / ((M : ℝ) * Real.sqrt (M : ℝ))) := by
            have hMsq : Real.sqrt (M : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hMpos).ne'
            field_simp [hsqq, hMpos.ne', hMsq]
    calc ∑ q ∈ Finset.Icc 1 (2 * R₀), _
        ≤ ∑ q ∈ Finset.Icc 1 (2 * R₀),
            ((Real.sqrt 2 * C_pois * C_gal * (R₀ : ℝ) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 / (4 * (M : ℝ))) *
              (1 / Real.sqrt (q : ℝ)) +
            (2 * Real.sqrt 2 * C_pois * Real.sqrt C_gal * KW0 * (M : ℝ) * Real.sqrt (M : ℝ) *
              Real.sqrt (N : ℝ) * Real.log (N : ℝ)) +
            ((Real.sqrt 2 / 8) * C_pois * Real.sqrt C_gal * KW2 * Real.sqrt (R₀ : ℝ) * (N : ℝ) *
              Real.log (N : ℝ) / ((M : ℝ) * Real.sqrt (M : ℝ)))) := Finset.sum_le_sum hstep
      _ = (Real.sqrt 2 * C_pois * C_gal * (R₀ : ℝ) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 / (4 * (M : ℝ))) *
            (∑ q ∈ Finset.Icc 1 (2 * R₀), (1 : ℝ) / Real.sqrt (q : ℝ)) +
          ((2 * R₀ : ℕ) : ℝ) * (2 * Real.sqrt 2 * C_pois * Real.sqrt C_gal * KW0 * (M : ℝ) * Real.sqrt (M : ℝ) *
            Real.sqrt (N : ℝ) * Real.log (N : ℝ)) +
          ((2 * R₀ : ℕ) : ℝ) * ((Real.sqrt 2 / 8) * C_pois * Real.sqrt C_gal * KW2 * Real.sqrt (R₀ : ℝ) * (N : ℝ) *
            Real.log (N : ℝ) / ((M : ℝ) * Real.sqrt (M : ℝ))) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
            Finset.sum_const, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, nsmul_eq_mul]
      _ ≤ (Real.sqrt 2 * C_pois * C_gal * (R₀ : ℝ) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 / (4 * (M : ℝ))) *
            (2 * Real.sqrt ((2 * R₀ : ℕ) : ℝ)) +
          (2 * (R₀ : ℝ)) * (2 * Real.sqrt 2 * C_pois * Real.sqrt C_gal * KW0 * (M : ℝ) * Real.sqrt (M : ℝ) *
            Real.sqrt (N : ℝ) * Real.log (N : ℝ)) +
          (2 * (R₀ : ℝ)) * ((Real.sqrt 2 / 8) * C_pois * Real.sqrt C_gal * KW2 * Real.sqrt (R₀ : ℝ) * (N : ℝ) *
            Real.log (N : ℝ) / ((M : ℝ) * Real.sqrt (M : ℝ))) := by
          have hinv := sum_inv_sqrt_le (2 * R₀)
          have h1 := mul_le_mul_of_nonneg_left hinv (by positivity :
            0 ≤ Real.sqrt 2 * C_pois * C_gal * (R₀ : ℝ) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 / (4 * (M : ℝ)))
          have hcast : ((2 * R₀ : ℕ) : ℝ) = 2 * (R₀ : ℝ) := by push_cast; ring
          rw [hcast] at h1 ⊢
          linarith only [h1]
      _ = C_pois * C_gal * (R₀ : ℝ) * Real.sqrt (R₀ : ℝ) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 / (M : ℝ) +
          4 * Real.sqrt 2 * C_pois * Real.sqrt C_gal * KW0 * (R₀ : ℝ) * (M : ℝ) * Real.sqrt (M : ℝ) *
            Real.sqrt (N : ℝ) * Real.log (N : ℝ) +
          (Real.sqrt 2 / 4) * C_pois * Real.sqrt C_gal * KW2 * (R₀ : ℝ) * Real.sqrt (R₀ : ℝ) * (N : ℝ) *
            Real.log (N : ℝ) / ((M : ℝ) * Real.sqrt (M : ℝ)) := by
          have h2R : Real.sqrt ((2 * R₀ : ℕ) : ℝ) = Real.sqrt 2 * Real.sqrt (R₀ : ℝ) := by
            push_cast; exact Real.sqrt_mul (by norm_num) (R₀ : ℝ)
          rw [h2R]
          have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
          have hterm1 : (Real.sqrt 2 * C_pois * C_gal * (R₀ : ℝ) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 / (4 * (M : ℝ))) *
              (2 * (Real.sqrt 2 * Real.sqrt (R₀ : ℝ))) =
              C_pois * C_gal * (R₀ : ℝ) * Real.sqrt (R₀ : ℝ) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 / (M : ℝ) := by
            have : Real.sqrt 2 * (Real.sqrt 2 * Real.sqrt (R₀ : ℝ)) = 2 * Real.sqrt (R₀ : ℝ) := by
              rw [← mul_assoc, hsq2]
            calc (Real.sqrt 2 * C_pois * C_gal * (R₀ : ℝ) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 / (4 * (M : ℝ))) *
                  (2 * (Real.sqrt 2 * Real.sqrt (R₀ : ℝ)))
                = (Real.sqrt 2 * (Real.sqrt 2 * Real.sqrt (R₀ : ℝ))) *
                    (2 * C_pois * C_gal * (R₀ : ℝ) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 / (4 * (M : ℝ))) := by ring
              _ = (2 * Real.sqrt (R₀ : ℝ)) *
                    (2 * C_pois * C_gal * (R₀ : ℝ) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 / (4 * (M : ℝ))) := by rw [this]
              _ = C_pois * C_gal * (R₀ : ℝ) * Real.sqrt (R₀ : ℝ) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 / (M : ℝ) := by ring
          rw [hterm1]; ring
  rw [hrew]
  calc ‖∑ x ∈ SingleNSquareShiftFiveHalvesGrhAux.arcIndex R₀, arcTerm x‖
      ≤ ∑ x ∈ SingleNSquareShiftFiveHalvesGrhAux.arcIndex R₀, ‖arcTerm x‖ := norm_sum_le _ _
    _ ≤ ∑ x ∈ SingleNSquareShiftFiveHalvesGrhAux.arcIndex R₀, qaBound (SingleNSquareShiftFiveHalvesGrhAux.arcRed x) := Finset.sum_le_sum hsingle
    _ = ∑ p ∈ (SingleNSquareShiftFiveHalvesGrhAux.arcIndex R₀).image SingleNSquareShiftFiveHalvesGrhAux.arcRed, qaBound p :=
        (Finset.sum_image (fun x hx y hy h => SingleNSquareShiftFiveHalvesGrhAux.arcRed_injOn hx hy h)).symm
    _ ≤ ∑ p ∈ qaAll, qaBound p := Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun p hp _ => hqa_nn p hp
    _ = _ := hsum_qaAll
    _ ≤ _ := hper_q_sum

/-! ## Section 4: Major-arc main term reduction to truncated singular series -/

private lemma J0_diff_cW_le {W : ℝ → ℝ} {KW0 KW1 : ℝ} (hKW0 : 0 ≤ KW0) (hKW1 : 0 ≤ KW1)
    (hWcont : Continuous W)
    (hWbdd : ∀ x : ℝ, |W x| ≤ KW0) (hWlip : ∀ x y : ℝ, |W x - W y| ≤ KW1 * |x - y|)
    {N : ℕ} (hN : 1 ≤ N) :
    |(∑ n ∈ Finset.Icc 1 N, W ((n : ℝ) / (N : ℝ)) * W (((N - n : ℕ) : ℝ) / (N : ℝ))) -
      (intervalIntegral (fun u : ℝ => W u * W (1 - u)) 0 1 volume) * (N : ℝ)| ≤
      2 * KW0 * KW1 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  let f : ℝ → ℝ := fun u => W u * W (1 - u)
  have hfcont : Continuous f := hWcont.mul (hWcont.comp (continuous_const.sub continuous_id))
  have hsplit : intervalIntegral f 0 1 volume =
      ∑ k ∈ Finset.range N, intervalIntegral f ((k : ℝ) / (N : ℝ)) (((k + 1 : ℕ) : ℝ) / (N : ℝ)) volume := by
    have h := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
      (a := fun k : ℕ => (k : ℝ) / (N : ℝ)) (n := N)
      (fun k _ => hfcont.intervalIntegrable _ _)
    simpa [div_self hNpos.ne'] using h.symm
  have hJ0_rew : (∑ n ∈ Finset.Icc 1 N, W ((n : ℝ) / (N : ℝ)) * W (((N - n : ℕ) : ℝ) / (N : ℝ))) =
      ∑ k ∈ Finset.range N, f (((k + 1 : ℕ) : ℝ) / (N : ℝ)) := by
    refine Finset.sum_bij (fun n _ => n - 1) ?_ ?_ ?_ ?_
    · intro n hn; simp only [Finset.mem_Icc] at hn; exact Finset.mem_range.mpr (by omega)
    · intro n₁ hn₁ n₂ hn₂ heq
      simp only [Finset.mem_Icc] at hn₁ hn₂; omega
    · intro k hk
      refine ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩, by omega⟩
    · intro n hn
      have hn' := Finset.mem_Icc.mp hn
      have h1 : n - 1 + 1 = n := by omega
      rw [h1]
      dsimp only [f]
      congr 2
      have hsub : ((N - n : ℕ) : ℝ) = (N : ℝ) - (n : ℝ) := Nat.cast_sub hn'.2
      rw [hsub, sub_div, div_self hNpos.ne']
  have hmul : (intervalIntegral f 0 1 volume) * (N : ℝ) =
      ∑ k ∈ Finset.range N, (intervalIntegral f ((k : ℝ) / (N : ℝ)) (((k + 1 : ℕ) : ℝ) / (N : ℝ)) volume) * (N : ℝ) := by
    rw [hsplit, Finset.sum_mul]
  rw [hJ0_rew, hmul, ← Finset.sum_sub_distrib]
  have hterm : ∀ k ∈ Finset.range N,
      |f (((k + 1 : ℕ) : ℝ) / (N : ℝ)) -
        (intervalIntegral f ((k : ℝ) / (N : ℝ)) (((k + 1 : ℕ) : ℝ) / (N : ℝ)) volume) * (N : ℝ)| ≤
      2 * KW0 * KW1 / (N : ℝ) := by
    intro k _
    set a : ℝ := (k : ℝ) / (N : ℝ)
    set b : ℝ := ((k + 1 : ℕ) : ℝ) / (N : ℝ)
    have hba : b - a = 1 / (N : ℝ) := by
      dsimp only [a, b]; push_cast; field_simp [hNpos.ne']; ring
    have hab : a ≤ b := by linarith [div_pos one_pos hNpos]
    have hconst : f b = (intervalIntegral (fun _ => f b) a b volume) * (N : ℝ) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, hba]
      field_simp [hNpos.ne']
    have hdiff_eq : f b - (intervalIntegral f a b volume) * (N : ℝ) =
        (intervalIntegral (fun u => f b - f u) a b volume) * (N : ℝ) := by
      rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable a b) (hfcont.intervalIntegrable a b),
        sub_mul, ← hconst]
    rw [hdiff_eq, abs_mul, abs_of_pos hNpos]
    have hpt : ∀ u ∈ Set.Icc a b, |f b - f u| ≤ 2 * KW0 * KW1 / (N : ℝ) := by
      intro u hu
      have hub : |b - u| ≤ 1 / (N : ℝ) := by
        rw [abs_of_nonneg (by linarith [hu.2])]; linarith [hu.1, hba]
      have h1 : f b - f u = W b * (W (1 - b) - W (1 - u)) + W (1 - u) * (W b - W u) := by
        dsimp only [f]; ring
      rw [h1]
      calc |W b * (W (1 - b) - W (1 - u)) + W (1 - u) * (W b - W u)|
          ≤ |W b * (W (1 - b) - W (1 - u))| + |W (1 - u) * (W b - W u)| := abs_add_le _ _
        _ = |W b| * |W (1 - b) - W (1 - u)| + |W (1 - u)| * |W b - W u| := by rw [abs_mul, abs_mul]
        _ ≤ KW0 * (KW1 * |(1 - b) - (1 - u)|) + KW0 * (KW1 * |b - u|) := by
            have hA := mul_le_mul (hWbdd b) (hWlip (1 - b) (1 - u)) (abs_nonneg _) hKW0
            have hB := mul_le_mul (hWbdd (1 - u)) (hWlip b u) (abs_nonneg _) hKW0
            linarith
        _ = 2 * KW0 * KW1 * |b - u| := by
            have heq : |(1 - b) - (1 - u)| = |b - u| := by
              have : (1 - b) - (1 - u) = -(b - u) := by ring
              rw [this, abs_neg]
            rw [heq]; ring
        _ ≤ 2 * KW0 * KW1 * (1 / (N : ℝ)) :=
            mul_le_mul_of_nonneg_left hub (by positivity)
        _ = 2 * KW0 * KW1 / (N : ℝ) := by ring
    have hint : |intervalIntegral (fun u => f b - f u) a b volume| ≤
        (2 * KW0 * KW1 / (N : ℝ)) * (1 / (N : ℝ)) := by
      calc |intervalIntegral (fun u => f b - f u) a b volume|
          ≤ intervalIntegral (fun u => |f b - f u|) a b volume :=
            intervalIntegral.abs_integral_le_integral_abs hab
        _ ≤ intervalIntegral (fun _ => 2 * KW0 * KW1 / (N : ℝ)) a b volume :=
            intervalIntegral.integral_mono_on hab
              ((continuous_abs.comp (continuous_const.sub hfcont)).intervalIntegrable a b)
              (continuous_const.intervalIntegrable a b) hpt
        _ = (2 * KW0 * KW1 / (N : ℝ)) * (1 / (N : ℝ)) := by
            rw [intervalIntegral.integral_const, smul_eq_mul, hba, mul_comm]
    calc |intervalIntegral (fun u => f b - f u) a b volume| * (N : ℝ)
        ≤ ((2 * KW0 * KW1 / (N : ℝ)) * (1 / (N : ℝ))) * (N : ℝ) :=
          mul_le_mul_of_nonneg_right hint hNpos.le
      _ = 2 * KW0 * KW1 / (N : ℝ) := by field_simp [hNpos.ne']
  calc |∑ k ∈ Finset.range N, (f (((k + 1 : ℕ) : ℝ) / (N : ℝ)) -
          (intervalIntegral f ((k : ℝ) / (N : ℝ)) (((k + 1 : ℕ) : ℝ) / (N : ℝ)) volume) * (N : ℝ))|
      ≤ ∑ k ∈ Finset.range N, |f (((k + 1 : ℕ) : ℝ) / (N : ℝ)) -
          (intervalIntegral f ((k : ℝ) / (N : ℝ)) (((k + 1 : ℕ) : ℝ) / (N : ℝ)) volume) * (N : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.range N, (2 * KW0 * KW1 / (N : ℝ)) := Finset.sum_le_sum hterm
    _ = (N : ℝ) * (2 * KW0 * KW1 / (N : ℝ)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = 2 * KW0 * KW1 := by field_simp [hNpos.ne']

/-- Exact singular-series coefficient `a_u(r)` for odd `r ≥ 1` and shift `u = K - m^2`. -/
private def singTerm (u r : ℕ) : ℝ :=
  if ¬ 2 ∣ r then
    2 * (((ArithmeticFunction.moebius r : ℤ) : ℝ) / (Nat.totient r : ℝ)) ^ 2 *
      (∑ d ∈ r.divisors, (ArithmeticFunction.moebius (r / d) : ℝ) *
        (if d ∣ u then (d : ℝ) else 0))
  else 0

private lemma major_arc_main_to_trunc {W φ : ℝ → ℝ} {KW0 KW1 KW2 Kφ0 : ℝ}
    (hKW0 : 0 ≤ KW0) (hKW1 : 0 ≤ KW1) (hKW2 : 0 ≤ KW2) (hKφ0 : 0 ≤ Kφ0)
    (hWsupp : Function.support W ⊆ Set.Icc (1 / 5 : ℝ) (4 / 5))
    (hWbdd : ∀ x, |W x| ≤ KW0) (hWlip : ∀ x y, |W x - W y| ≤ KW1 * |x - y|)
    (hW2nd : ∀ x h : ℝ, |W (x + 2 * h) - 2 * W (x + h) + W x| ≤ KW2 * h ^ 2)
    (hφbdd : ∀ x, |φ x| ≤ Kφ0)
    {N M R₀ K : ℕ} (hN100 : 100 ≤ N) (hKeq : N = 2 * K) (hM1 : 1 ≤ M)
    (hR₀ : 1 ≤ R₀) (h10 : 10 * R₀ ≤ M) (hM4 : (M : ℝ) ^ 4 ≤ (N : ℝ)) (h2M2_lt : 5 * (2 * M ^ 2) < N) :
    let J0 : ℝ := ∑ n ∈ Finset.Icc 1 N, W ((n : ℝ) / (N : ℝ)) * W (((N - n : ℕ) : ℝ) / (N : ℝ))
    let mainArcSum : ℂ :=
      ∑ r ∈ Finset.Icc 1 R₀,
        ∑ c ∈ (Finset.Icc 1 r).filter (fun c => Nat.Coprime c r),
          let q₁ : ℕ := (2 * r) / Nat.gcd c (2 * r)
          let q₂ : ℕ := (2 * r) / Nat.gcd (c + r) (2 * r)
          let rad : ℝ := SingleNSquareShiftFiveHalvesGrhAux.arcRad M R₀ r
          intervalIntegral (fun β : ℝ =>
            (SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q₁ β ^ 2 * SingleNSquareShiftFiveHalvesGrhAux.e (-(N : ℝ) * ((c : ℝ) / (2 * (r : ℝ)) + β)) +
              SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q₂ β ^ 2 * SingleNSquareShiftFiveHalvesGrhAux.e (-(N : ℝ) * (((c : ℝ) + (r : ℝ)) / (2 * (r : ℝ)) + β))) *
              SingleNSquareShiftFiveHalvesGrhAux.S_phi_fn φ M ((c : ℝ) / (r : ℝ) + 2 * β))
            (-rad) rad volume
    |mainArcSum.re -
      J0 * ∑ m ∈ Finset.Icc 1 M, φ ((m : ℝ) / (M : ℝ)) *
        ∑ r ∈ Finset.Icc 1 R₀, singTerm (K - m ^ 2) r| ≤
      (4 * KW0 * KW1 * Kφ0 * (N : ℝ) ^ (3 / 4 : ℝ) +
        (2 * Kφ0 * KW2 ^ 2 * 512 / 384) * (N : ℝ) ^ (-(1 / 4 : ℝ))) * (M : ℝ) := by
  intro J0 mainArcSum
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
  have hM2K : M ^ 2 ≤ K := by omega
  have hM2_le_sqrt : (M : ℝ) ^ 2 ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
    have h1 : ((M : ℝ) ^ 2) ^ 2 = (M : ℝ) ^ 4 := by ring
    have h2 : ((N : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = (N : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; norm_num
    nlinarith [sq_nonneg ((M : ℝ) ^ 2), Real.rpow_nonneg hNpos.le (1 / 2 : ℝ)]
  have hM_le_N14 : (M : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 : (M : ℝ) = ((M : ℝ) ^ 4) ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hMpos.le]; norm_num
    rw [h1]
    exact Real.rpow_le_rpow (by positivity) hM4 (by norm_num)
  -- Rewrite mainArcSum via SingleNMajorMainAndSieveL2Aux.major_arc_rc_sum_eq
  let V : ℝ → ℂ := fun β => ∑ n ∈ Finset.Icc 1 N, (W ((n : ℝ) / (N : ℝ)) : ℂ) * SingleNMajorMainAndSieveL2Aux.e ((n : ℝ) * β)
  let totalC : ℂ :=
    ∑ r ∈ (Finset.Icc 1 R₀).filter (fun r => ¬ 2 ∣ r),
      ((2 * (((ArithmeticFunction.moebius r : ℤ) : ℝ) / (Nat.totient r : ℝ)) ^ 2 : ℝ) : ℂ) *
        ∑ m ∈ Finset.Icc 1 M, (φ ((m : ℝ) / (M : ℝ)) : ℂ) *
          (∑ c ∈ (Finset.Icc 1 r).filter (fun c => Nat.Coprime c r),
            SingleNMajorMainAndSieveL2Aux.e (-(((K - m ^ 2 : ℕ) : ℝ) * (c : ℝ) / (r : ℝ)))) *
          intervalIntegral (fun β : ℝ => V β ^ 2 * SingleNMajorMainAndSieveL2Aux.e (-(((N - 2 * m ^ 2 : ℕ) : ℝ) * β)))
            (-((R₀ : ℝ) / (8 * (r : ℝ) * (M : ℝ) ^ 2)))
            ((R₀ : ℝ) / (8 * (r : ℝ) * (M : ℝ) ^ 2)) volume
  let mainC : ℂ :=
    ∑ r ∈ (Finset.Icc 1 R₀).filter (fun r => ¬ 2 ∣ r),
      ((2 * (((ArithmeticFunction.moebius r : ℤ) : ℝ) / (Nat.totient r : ℝ)) ^ 2 : ℝ) : ℂ) *
        ∑ m ∈ Finset.Icc 1 M, (φ ((m : ℝ) / (M : ℝ)) : ℂ) *
          (∑ c ∈ (Finset.Icc 1 r).filter (fun c => Nat.Coprime c r),
            SingleNMajorMainAndSieveL2Aux.e (-(((K - m ^ 2 : ℕ) : ℝ) * (c : ℝ) / (r : ℝ)))) * (J0 : ℂ)
  have hmainArc_eq : mainArcSum = totalC := by
    dsimp only [mainArcSum, totalC]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    have hrc := SingleNMajorMainAndSieveL2Aux.major_arc_rc_sum_eq W φ N M R₀ K r hKeq hM2K hr1
    exact hrc
  -- Apply SingleNMajorMainAndSieveL2Aux.major_arc_repl_err_le with free cW, cφ = 1
  let cW_aux : ℝ := 12 * (4 * KW0 * KW1 * Kφ0 * (N : ℝ) ^ (-(1 / 4 : ℝ)) +
    (2 * Kφ0 * KW2 ^ 2 * 512 / 384) * (N : ℝ) ^ (-(5 / 4 : ℝ)))
  have hpow_err : 4 * KW0 * KW1 * Kφ0 * (N : ℝ) ^ (3 / 4 : ℝ) +
      (2 * Kφ0 * KW2 ^ 2 * 512 / 384) * (N : ℝ) ^ (-(1 / 4 : ℝ)) ≤ (cW_aux * 1 / 12) * (N : ℝ) := by
    dsimp only [cW_aux]
    have h1 : (N : ℝ) ^ (-(1 / 4 : ℝ)) * (N : ℝ) = (N : ℝ) ^ (3 / 4 : ℝ) := by
      conv_lhs => arg 2; rw [← Real.rpow_one (N : ℝ)]
      rw [← Real.rpow_add hNpos]; norm_num
    have h2 : (N : ℝ) ^ (-(5 / 4 : ℝ)) * (N : ℝ) = (N : ℝ) ^ (-(1 / 4 : ℝ)) := by
      conv_lhs => arg 2; rw [← Real.rpow_one (N : ℝ)]
      rw [← Real.rpow_add hNpos]; norm_num
    have heq : (12 * (4 * KW0 * KW1 * Kφ0 * (N : ℝ) ^ (-(1 / 4 : ℝ)) +
        (2 * Kφ0 * KW2 ^ 2 * 512 / 384) * (N : ℝ) ^ (-(5 / 4 : ℝ))) * 1 / 12) * (N : ℝ) =
        4 * KW0 * KW1 * Kφ0 * ((N : ℝ) ^ (-(1 / 4 : ℝ)) * (N : ℝ)) +
        (2 * Kφ0 * KW2 ^ 2 * 512 / 384) * ((N : ℝ) ^ (-(5 / 4 : ℝ)) * (N : ℝ)) := by ring
    rw [heq, h1, h2]
  have hrepl := SingleNMajorMainAndSieveL2Aux.major_arc_repl_err_le (cW := cW_aux) (cφ := 1) (K := K)
    hKW0 hKW1 hKW2 hKφ0 hWsupp hWbdd hWlip hW2nd hφbdd
    hN100 hM1 h10 hR₀ hM2_le_sqrt hM_le_N14 h2M2_lt hpow_err
  -- Identify mainC.re as J0 * ∑ m, φ(m/M) * ∑ r, singTerm (K - m^2) r
  have hmainC_eq : mainC = ((J0 * ∑ m ∈ Finset.Icc 1 M, φ ((m : ℝ) / (M : ℝ)) *
      ∑ r ∈ Finset.Icc 1 R₀, singTerm (K - m ^ 2) r : ℝ) : ℂ) := by
    dsimp only [mainC]
    have h1 : ∑ r ∈ (Finset.Icc 1 R₀).filter (fun r => ¬ 2 ∣ r),
        ((2 * (((ArithmeticFunction.moebius r : ℤ) : ℝ) / (Nat.totient r : ℝ)) ^ 2 : ℝ) : ℂ) *
          ∑ m ∈ Finset.Icc 1 M, (φ ((m : ℝ) / (M : ℝ)) : ℂ) *
            (∑ c ∈ (Finset.Icc 1 r).filter (fun c => Nat.Coprime c r),
              SingleNMajorMainAndSieveL2Aux.e (-(((K - m ^ 2 : ℕ) : ℝ) * (c : ℝ) / (r : ℝ)))) * (J0 : ℂ) =
        ((∑ r ∈ Finset.Icc 1 R₀, ∑ m ∈ Finset.Icc 1 M,
            J0 * φ ((m : ℝ) / (M : ℝ)) * singTerm (K - m ^ 2) r : ℝ) : ℂ) := by
      rw [Finset.sum_filter]
      have hcast_sum : ((∑ r ∈ Finset.Icc 1 R₀, ∑ m ∈ Finset.Icc 1 M,
            J0 * φ ((m : ℝ) / (M : ℝ)) * singTerm (K - m ^ 2) r : ℝ) : ℂ) =
          ∑ r ∈ Finset.Icc 1 R₀, ∑ m ∈ Finset.Icc 1 M,
            ((J0 * φ ((m : ℝ) / (M : ℝ)) * singTerm (K - m ^ 2) r : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hcast_sum]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
      by_cases hodd : ¬ 2 ∣ r
      · rw [if_pos hodd, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [SingleNMajorMainAndSieveL2Aux.ramanujan_sum_eq r (K - m ^ 2) hr1]
        dsimp only [singTerm]
        rw [if_pos hodd]
        push_cast; ring
      · rw [if_neg hodd]
        symm
        refine Finset.sum_eq_zero fun m _ => ?_
        dsimp only [singTerm]
        rw [if_neg hodd]
        simp
    rw [h1]
    congr 1
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => by ring
  have hre_le : |mainArcSum.re -
      J0 * ∑ m ∈ Finset.Icc 1 M, φ ((m : ℝ) / (M : ℝ)) *
        ∑ r ∈ Finset.Icc 1 R₀, singTerm (K - m ^ 2) r| ≤ ‖totalC - mainC‖ := by
    rw [hmainArc_eq, hmainC_eq]
    have hdiff : (totalC - ((J0 * ∑ m ∈ Finset.Icc 1 M, φ ((m : ℝ) / (M : ℝ)) *
        ∑ r ∈ Finset.Icc 1 R₀, singTerm (K - m ^ 2) r : ℝ) : ℂ)).re =
        totalC.re - J0 * ∑ m ∈ Finset.Icc 1 M, φ ((m : ℝ) / (M : ℝ)) *
          ∑ r ∈ Finset.Icc 1 R₀, singTerm (K - m ^ 2) r := by simp
    rw [← hdiff]
    exact Complex.abs_re_le_norm _
  have hrhs_eq : (cW_aux * 1 / 12) * ((M : ℝ) * (N : ℝ)) =
      (4 * KW0 * KW1 * Kφ0 * (N : ℝ) ^ (3 / 4 : ℝ) +
        (2 * Kφ0 * KW2 ^ 2 * 512 / 384) * (N : ℝ) ^ (-(1 / 4 : ℝ))) * (M : ℝ) := by
    dsimp only [cW_aux]
    have h1 : (N : ℝ) ^ (-(1 / 4 : ℝ)) * (N : ℝ) = (N : ℝ) ^ (3 / 4 : ℝ) := by
      conv_lhs => arg 2; rw [← Real.rpow_one (N : ℝ)]
      rw [← Real.rpow_add hNpos]; norm_num
    have h2 : (N : ℝ) ^ (-(5 / 4 : ℝ)) * (N : ℝ) = (N : ℝ) ^ (-(1 / 4 : ℝ)) := by
      conv_lhs => arg 2; rw [← Real.rpow_one (N : ℝ)]
      rw [← Real.rpow_add hNpos]; norm_num
    calc (12 * (4 * KW0 * KW1 * Kφ0 * (N : ℝ) ^ (-(1 / 4 : ℝ)) +
          (2 * Kφ0 * KW2 ^ 2 * 512 / 384) * (N : ℝ) ^ (-(5 / 4 : ℝ))) * 1 / 12) * ((M : ℝ) * (N : ℝ))
        = (4 * KW0 * KW1 * Kφ0 * ((N : ℝ) ^ (-(1 / 4 : ℝ)) * (N : ℝ)) +
          (2 * Kφ0 * KW2 ^ 2 * 512 / 384) * ((N : ℝ) ^ (-(5 / 4 : ℝ)) * (N : ℝ))) * (M : ℝ) := by ring
      _ = _ := by rw [h1, h2]
  exact hre_le.trans (hrepl.trans_eq hrhs_eq)


/-! ## Section 5: Exact Euler product convergence of the singular series -/

private def C2_val : ℝ :=
  tprod (fun p : ℕ => if Nat.Prime p ∧ 2 < p then (1 - 1 / ((p : ℝ) - 1) ^ 2) else 1)

private def S_gold_fn (v : ℕ) : ℝ :=
  2 * C2_val * Finset.prod (v.primeFactors.filter (fun p => 2 < p)) (fun p => ((p : ℝ) - 1) / ((p : ℝ) - 2))

private def oddPrimeFactor (u p : ℕ) : ℝ :=
  if p ∣ u then 1 / ((p : ℝ) - 1) else -(1 / ((p : ℝ) - 1) ^ 2)

private def oddPrimes (z : ℕ) : Finset ℕ :=
  (Finset.Icc 1 z).filter (fun p => p.Prime ∧ 2 < p)

private lemma prod_le_prod_real {ι : Type*} [DecidableEq ι] {s : Finset ι} {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.prod_insert hat]
    have ha0 := hf a (Finset.mem_insert_self a t)
    have hag := hfg a (Finset.mem_insert_self a t)
    have ht0 : ∀ i ∈ t, 0 ≤ f i := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have htg : ∀ i ∈ t, f i ≤ g i := fun i hi => hfg i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul hag (ih ht0 htg) (Finset.prod_nonneg ht0) (le_trans ha0 hag)

private lemma prod_le_one_real {ι : Type*} [DecidableEq ι] {s : Finset ι} {f : ι → ℝ}
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hf1 : ∀ i ∈ s, f i ≤ 1) :
    ∏ i ∈ s, f i ≤ 1 := by
  simpa using prod_le_prod_real hf0 hf1

private lemma prod_one_add_eq_sum_powerset (s : Finset ℕ) (f : ℕ → ℝ) :
    ∏ p ∈ s, (1 + f p) = ∑ S ∈ s.powerset, ∏ p ∈ S, f p := by
  have h := Finset.prod_add f (fun _ => (1 : ℝ)) s
  have h1 : ∏ p ∈ s, (1 + f p) = ∏ p ∈ s, (f p + 1) :=
    Finset.prod_congr rfl fun p _ => add_comm _ _
  rw [h1, h]
  refine Finset.sum_congr rfl fun S _ => by simp

private lemma prod_one_add_le_exp_sum {s : Finset ℕ} {f : ℕ → ℝ} (hf : ∀ p ∈ s, 0 ≤ f p) :
    ∏ p ∈ s, (1 + f p) ≤ Real.exp (∑ p ∈ s, f p) := by
  rw [Real.exp_sum]
  exact prod_le_prod_real (fun p hp => by linarith [hf p hp]) (fun p _ => by linarith [Real.add_one_le_exp (f p)])

private lemma sum_inv_k_sqrt_k_le (L : ℕ) :
    ∑ k ∈ Finset.Icc 2 L, (1 : ℝ) / ((k : ℝ) * Real.sqrt (k : ℝ)) ≤ 2 := by
  have htel : ∀ n : ℕ, 1 ≤ n →
      ∑ k ∈ Finset.Icc 2 n, (1 : ℝ) / ((k : ℝ) * Real.sqrt (k : ℝ)) ≤
        2 * (1 - 1 / Real.sqrt (n : ℝ)) := by
    intro n hn
    induction n with
    | zero => omega
    | succ m ih =>
      by_cases hm0 : m = 0
      · subst hm0; simp
      · have hm1 : 1 ≤ m := by omega
        have hsplit : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot : m + 1 ∉ Finset.Icc 2 m := by simp
        rw [hsplit, Finset.sum_insert hnot]
        have ihm := ih hm1
        have hstep : (1 : ℝ) / (((m + 1 : ℕ) : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ)) ≤
            2 * (1 / Real.sqrt (m : ℝ) - 1 / Real.sqrt ((m + 1 : ℕ) : ℝ)) := by
          have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
          have hm1pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
          set x : ℝ := Real.sqrt ((m + 1 : ℕ) : ℝ)
          set y : ℝ := Real.sqrt (m : ℝ)
          have hxpos : 0 < x := Real.sqrt_pos.mpr hm1pos
          have hypos : 0 < y := Real.sqrt_pos.mpr hmpos
          have hyx : y ≤ x := Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ m)
          have hdiff : (x - y) * (x + y) = 1 := by
            have hx2 : x ^ 2 = (m : ℝ) + 1 := by dsimp only [x]; rw [Real.sq_sqrt hm1pos.le]; push_cast; ring
            have hy2 : y ^ 2 = (m : ℝ) := Real.sq_sqrt hmpos.le
            nlinarith
          have hxm : ((m + 1 : ℕ) : ℝ) * x = x ^ 3 := by
            have hx2 : x ^ 2 = ((m + 1 : ℕ) : ℝ) := Real.sq_sqrt hm1pos.le
            nlinarith
          rw [hxm]
          have hrhs : 2 * (1 / y - 1 / x) = 2 * (x - y) / (x * y) := by field_simp [hxpos.ne', hypos.ne']
          rw [hrhs, div_le_div_iff₀ (pow_pos hxpos 3) (mul_pos hxpos hypos)]
          have hxy : y * (x + y) ≤ 2 * x ^ 2 := by nlinarith
          have h1 : 1 * (x * y) = x * y * ((x - y) * (x + y)) := by rw [hdiff, mul_one, one_mul]
          have h2 : 2 * (x - y) * x ^ 3 - x * y * ((x - y) * (x + y)) =
              x * (x - y) * (2 * x ^ 2 - y * (x + y)) := by ring
          nlinarith [mul_nonneg hxpos.le (sub_nonneg.mpr hyx)]
        linarith
  by_cases hL : 1 ≤ L
  · have h := htel L hL
    have hnn : 0 ≤ 1 / Real.sqrt (L : ℝ) := by positivity
    linarith
  · have hL0 : L = 0 := by omega
    subst hL0; simp

private lemma sum_sqrt_div_sub_one_sq_le (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ 2 < p) :
    ∑ p ∈ P, Real.sqrt (p : ℝ) / ((p : ℝ) - 1) ^ 2 ≤ 4 := by
  let L := P.sup id
  have himg : P.image (fun p => p - 1) ⊆ Finset.Icc 2 L := by
    intro k hk
    rw [Finset.mem_image] at hk
    rcases hk with ⟨p, hp, rfl⟩
    have hp3 : 3 ≤ p := (hP p hp).2
    have hpL : p ≤ L := Finset.le_sup (f := id) hp
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hinj : Set.InjOn (fun p : ℕ => p - 1) (P : Set ℕ) := by
    intro p₁ hp₁ p₂ hp₂ heq
    dsimp only at heq
    have h1 : 3 ≤ p₁ := (hP p₁ hp₁).2
    have h2 : 3 ≤ p₂ := (hP p₂ hp₂).2
    omega
  have hpt : ∀ p ∈ P, Real.sqrt (p : ℝ) / ((p : ℝ) - 1) ^ 2 ≤
      2 * ((1 : ℝ) / (((p - 1 : ℕ) : ℝ) * Real.sqrt ((p - 1 : ℕ) : ℝ))) := by
    intro p hp
    have hp3 : 3 ≤ p := (hP p hp).2
    have hp1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := Nat.cast_sub (by omega)
    rw [hp1]
    have hpm1 : (0 : ℝ) < (p : ℝ) - 1 := by
      have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
      linarith
    have hsqrt_le : Real.sqrt (p : ℝ) ≤ 2 * Real.sqrt ((p : ℝ) - 1) := by
      rw [show (2 : ℝ) * Real.sqrt ((p : ℝ) - 1) = Real.sqrt (4 * ((p : ℝ) - 1)) by
        rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num]]
      exact Real.sqrt_le_sqrt (by
        have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
        linarith)
    have hsq : Real.sqrt ((p : ℝ) - 1) ^ 2 = (p : ℝ) - 1 := Real.sq_sqrt hpm1.le
    calc Real.sqrt (p : ℝ) / ((p : ℝ) - 1) ^ 2
        ≤ (2 * Real.sqrt ((p : ℝ) - 1)) / ((p : ℝ) - 1) ^ 2 :=
          div_le_div_of_nonneg_right hsqrt_le (sq_nonneg _)
      _ = 2 * (1 / (((p : ℝ) - 1) * Real.sqrt ((p : ℝ) - 1))) := by
          have hsne : Real.sqrt ((p : ℝ) - 1) ≠ 0 := (Real.sqrt_pos.mpr hpm1).ne'
          field_simp [hpm1.ne', hsne]
          nlinarith [hsq]
  calc ∑ p ∈ P, Real.sqrt (p : ℝ) / ((p : ℝ) - 1) ^ 2
      ≤ ∑ p ∈ P, 2 * ((1 : ℝ) / (((p - 1 : ℕ) : ℝ) * Real.sqrt ((p - 1 : ℕ) : ℝ))) :=
        Finset.sum_le_sum hpt
    _ = 2 * ∑ p ∈ P, (1 : ℝ) / (((p - 1 : ℕ) : ℝ) * Real.sqrt ((p - 1 : ℕ) : ℝ)) := by rw [← Finset.mul_sum]
    _ = 2 * ∑ k ∈ P.image (fun p : ℕ => p - 1), (1 : ℝ) / ((k : ℝ) * Real.sqrt (k : ℝ)) := by
        rw [Finset.sum_image hinj]
    _ ≤ 2 * ∑ k ∈ Finset.Icc 2 L, (1 : ℝ) / ((k : ℝ) * Real.sqrt (k : ℝ)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ => by positivity) (by norm_num)
    _ ≤ 2 * 2 := mul_le_mul_of_nonneg_left (sum_inv_k_sqrt_k_le L) (by norm_num)
    _ = 4 := by norm_num

private lemma totient_prod_primes {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    (Nat.totient (∏ p ∈ s, p) : ℝ) = ∏ p ∈ s, ((p : ℝ) - 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p t hpt ih =>
    have hp : p.Prime := hs p (Finset.mem_insert_self p t)
    have ht : ∀ q ∈ t, q.Prime := fun q hq => hs q (Finset.mem_insert_of_mem hq)
    have hcop : p.Coprime (∏ q ∈ t, q) := Nat.Coprime.prod_right fun q hq =>
      hp.coprime_iff_not_dvd.mpr fun hdvd =>
        hpt ((Nat.prime_dvd_prime_iff_eq hp (ht q hq)).mp hdvd ▸ hq)
    rw [Finset.prod_insert hpt, Finset.prod_insert hpt, Nat.totient_mul hcop,
      Nat.totient_prime hp, Nat.cast_mul, Nat.cast_sub hp.one_le, Nat.cast_one, ih ht]

private lemma ramanujan_sum_prod_primes (u : ℕ) {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    ∑ d ∈ (∏ p ∈ s, p).divisors, ((ArithmeticFunction.moebius ((∏ p ∈ s, p) / d) : ℤ) : ℝ) *
        (if d ∣ u then (d : ℝ) else 0) =
    ∏ p ∈ s, (if p ∣ u then (p : ℝ) - 1 else -1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p t hpt ih =>
    have hp : p.Prime := hs p (Finset.mem_insert_self p t)
    have ht : ∀ q ∈ t, q.Prime := fun q hq => hs q (Finset.mem_insert_of_mem hq)
    set m : ℕ := ∏ q ∈ t, q
    have hmpos : 0 < m := Finset.prod_pos fun q hq => (ht q hq).pos
    have hcop : p.Coprime m := Nat.Coprime.prod_right fun q hq =>
      hp.coprime_iff_not_dvd.mpr fun hdvd =>
        hpt ((Nat.prime_dvd_prime_iff_eq hp (ht q hq)).mp hdvd ▸ hq)
    rw [Finset.prod_insert hpt, Finset.prod_insert hpt]
    have hdiv_eq : (p * m).divisors = m.divisors ∪ m.divisors.image (p * ·) := by
      ext d
      simp only [Nat.mem_divisors, Finset.mem_union, Finset.mem_image, ne_eq, mul_eq_zero, not_or]
      constructor
      · rintro ⟨hd, hp0, hm0⟩
        by_cases hpd : p ∣ d
        · rcases hpd with ⟨e, rfl⟩
          right
          refine ⟨e, ⟨?_, hm0⟩, rfl⟩
          exact (Nat.mul_dvd_mul_iff_left hp.pos).mp hd
        · left
          exact ⟨(hp.coprime_iff_not_dvd.mpr hpd).symm.dvd_of_dvd_mul_left hd, hm0⟩
      · rintro (⟨hd, hm0⟩ | ⟨e, ⟨he, hm0⟩, rfl⟩)
        · exact ⟨dvd_mul_of_dvd_right hd p, hp.ne_zero, hm0⟩
        · exact ⟨Nat.mul_dvd_mul_left p he, hp.ne_zero, hm0⟩
    have hdisj : Disjoint m.divisors (m.divisors.image (p * ·)) := by
      rw [Finset.disjoint_left]
      intro d hd1 hd2
      rw [Finset.mem_image] at hd2
      rcases hd2 with ⟨e, _, rfl⟩
      have hpm : p ∣ m := dvd_trans ⟨e, rfl⟩ (Nat.dvd_of_mem_divisors hd1)
      exact hp.not_dvd_one (hcop.dvd_of_dvd_mul_right (by simpa using hpm))
    rw [hdiv_eq, Finset.sum_union hdisj,
      Finset.sum_image (by intro a _ b _ h; exact Nat.eq_of_mul_eq_mul_left hp.pos h)]
    have hpart1 : ∑ d ∈ m.divisors, ((ArithmeticFunction.moebius ((p * m) / d) : ℤ) : ℝ) *
        (if d ∣ u then (d : ℝ) else 0) =
        -(∑ d ∈ m.divisors, ((ArithmeticFunction.moebius (m / d) : ℤ) : ℝ) *
          (if d ∣ u then (d : ℝ) else 0)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hdm : d ∣ m := Nat.dvd_of_mem_divisors hd
      have hdiv : (p * m) / d = p * (m / d) := Nat.mul_div_assoc p hdm
      have hcop_d : p.Coprime (m / d) := hcop.coprime_dvd_right (Nat.div_dvd_of_dvd hdm)
      rw [hdiv, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_d,
        ArithmeticFunction.moebius_apply_prime hp]
      push_cast; ring
    have hpart2 : ∑ e ∈ m.divisors, ((ArithmeticFunction.moebius ((p * m) / (p * e)) : ℤ) : ℝ) *
        (if p * e ∣ u then ((p * e : ℕ) : ℝ) else 0) =
        (if p ∣ u then (p : ℝ) else 0) *
          (∑ e ∈ m.divisors, ((ArithmeticFunction.moebius (m / e) : ℤ) : ℝ) *
            (if e ∣ u then (e : ℝ) else 0)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e he => ?_
      have hem : e ∣ m := Nat.dvd_of_mem_divisors he
      have hcope : p.Coprime e := hcop.coprime_dvd_right hem
      rw [Nat.mul_div_mul_left m e hp.pos]
      have hdvd_iff : p * e ∣ u ↔ p ∣ u ∧ e ∣ u :=
        ⟨fun h => ⟨dvd_trans (dvd_mul_right p e) h, dvd_trans (dvd_mul_left e p) h⟩,
         fun ⟨hp', he'⟩ => hcope.mul_dvd_of_dvd_of_dvd hp' he'⟩
      by_cases hpu : p ∣ u <;> by_cases heu : e ∣ u
      · simp [hdvd_iff, hpu, heu]; ring
      · simp [hdvd_iff, hpu, heu]
      · simp [hdvd_iff, hpu, heu]
      · simp [hdvd_iff, hpu, heu]
    rw [hpart1, hpart2, ih ht]
    by_cases hpu : p ∣ u
    · simp [hpu]; ring
    · simp [hpu]

private lemma singTerm_eq_prod_primes (u r : ℕ) :
    singTerm u r =
      if ¬ 2 ∣ r ∧ Squarefree r then
        2 * ∏ p ∈ r.primeFactors, oddPrimeFactor u p
      else 0 := by
  by_cases hodd : ¬ 2 ∣ r
  · by_cases hsq : Squarefree r
    · rw [if_pos ⟨hodd, hsq⟩]
      unfold singTerm
      rw [if_pos hodd]
      have hreq : ∏ p ∈ r.primeFactors, p = r := Nat.prod_primeFactors_of_squarefree hsq
      have hpr : ∀ p ∈ r.primeFactors, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
      have hmu : ((ArithmeticFunction.moebius r : ℤ) : ℝ) ^ 2 = 1 := by
        rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]; push_cast
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      have htot : (Nat.totient r : ℝ) = ∏ p ∈ r.primeFactors, ((p : ℝ) - 1) := by
        conv_lhs => rw [← hreq]
        exact totient_prod_primes hpr
      have hram : ∑ d ∈ r.divisors, ((ArithmeticFunction.moebius (r / d) : ℤ) : ℝ) *
          (if d ∣ u then (d : ℝ) else 0) =
          ∏ p ∈ r.primeFactors, (if p ∣ u then (p : ℝ) - 1 else -1) := by
        conv_lhs => rw [← hreq]
        exact ramanujan_sum_prod_primes u hpr
      rw [div_pow, hmu, htot, hram, ← Finset.prod_pow]
      have hmul : 2 * (1 / ∏ p ∈ r.primeFactors, ((p : ℝ) - 1) ^ 2) *
          ∏ p ∈ r.primeFactors, (if p ∣ u then (p : ℝ) - 1 else -1) =
          2 * ∏ p ∈ r.primeFactors, ((if p ∣ u then (p : ℝ) - 1 else -1) / ((p : ℝ) - 1) ^ 2) := by
        rw [Finset.prod_div_distrib]; ring
      rw [hmul]
      congr 1
      refine Finset.prod_congr rfl fun p hp => ?_
      have hp2 : 2 ≤ p := (hpr p hp).two_le
      have hpm1 : (p : ℝ) - 1 ≠ 0 := by
        have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
        linarith
      dsimp only [oddPrimeFactor]
      by_cases hpu : p ∣ u
      · rw [if_pos hpu, if_pos hpu]; field_simp [hpm1]
      · rw [if_neg hpu, if_neg hpu]; ring
    · rw [if_neg (fun h => hsq h.2)]
      unfold singTerm
      rw [if_pos hodd, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]; simp
  · rw [if_neg (fun h => hodd h.1)]
    unfold singTerm; rw [if_neg hodd]

private lemma odd_sqf_primeFactors_mem_oddPrimes {r Y : ℕ} (hrY : r ≤ Y)
    (hodd : ¬ 2 ∣ r) (hsq : Squarefree r) :
    r.primeFactors ∈ (oddPrimes Y).powerset.filter (fun S => ∏ p ∈ S, p ≤ Y) := by
  rw [Finset.mem_filter, Finset.mem_powerset]
  refine ⟨?_, ?_⟩
  · intro p hp
    have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpdvd : p ∣ r := Nat.dvd_of_mem_primeFactors hp
    have hpne2 : p ≠ 2 := fun h => hodd (h ▸ hpdvd)
    have hp2lt : 2 < p := lt_of_le_of_ne hpr.two_le hpne2.symm
    have hrpos : 0 < r := Nat.pos_of_ne_zero hsq.ne_zero
    have hpY : p ≤ Y := le_trans (Nat.le_of_dvd hrpos hpdvd) hrY
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hpY⟩, hpr, hp2lt⟩
  · rw [Nat.prod_primeFactors_of_squarefree hsq]; exact hrY

private lemma sum_singTerm_eq_powerset_filter (u Y : ℕ) :
    ∑ r ∈ Finset.Icc 1 Y, singTerm u r =
      2 * ∑ S ∈ (oddPrimes Y).powerset.filter (fun S => ∏ p ∈ S, p ≤ Y),
        ∏ p ∈ S, oddPrimeFactor u p := by
  have h1 : ∑ r ∈ Finset.Icc 1 Y, singTerm u r =
      ∑ r ∈ (Finset.Icc 1 Y).filter (fun r => ¬ 2 ∣ r ∧ Squarefree r),
        2 * ∏ p ∈ r.primeFactors, oddPrimeFactor u p := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun r _ => singTerm_eq_prod_primes u r
  rw [h1, ← Finset.mul_sum]
  congr 1
  refine Finset.sum_bij (fun r _ => r.primeFactors) ?_ ?_ ?_ ?_
  · intro r hr
    have hr' := Finset.mem_filter.mp hr
    exact odd_sqf_primeFactors_mem_oddPrimes (Finset.mem_Icc.mp hr'.1).2 hr'.2.1 hr'.2.2
  · intro r₁ hr₁ r₂ hr₂ heq
    have hsq1 : Squarefree r₁ := (Finset.mem_filter.mp hr₁).2.2
    have hsq2 : Squarefree r₂ := (Finset.mem_filter.mp hr₂).2.2
    rw [← Nat.prod_primeFactors_of_squarefree hsq1, ← Nat.prod_primeFactors_of_squarefree hsq2, heq]
  · intro S hS
    rw [Finset.mem_filter, Finset.mem_powerset] at hS
    have hpr : ∀ p ∈ S, p.Prime := fun p hp => (Finset.mem_filter.mp (hS.1 hp)).2.1
    have hgt2 : ∀ p ∈ S, 2 < p := fun p hp => (Finset.mem_filter.mp (hS.1 hp)).2.2
    refine ⟨∏ p ∈ S, p, ?_, SingleNMajorMainAndSieveL2Aux.primeFactors_prod_primes hpr⟩
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨Finset.prod_pos fun p hp => (hpr p hp).pos, hS.2⟩, ?_,
      SingleNMajorMainAndSieveL2Aux.squarefree_prod_primes hpr⟩
    intro h2dvd
    rw [SingleNMajorMainAndSieveL2Aux.prime_dvd_finset_prod_iff Nat.prime_two] at h2dvd
    rcases h2dvd with ⟨p, hpS, h2p⟩
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two (hpr p hpS)).mp h2p
    have := hgt2 p hpS; omega
  · intro r _; rfl

private lemma tendsto_C2_prod :
    Tendsto (fun n : ℕ => ∏ p ∈ Finset.range n,
      (if Nat.Prime p ∧ 2 < p then (1 - 1 / ((p : ℝ) - 1) ^ 2) else 1)) atTop (𝓝 C2_val) := by
  let f : ℕ → ℝ := fun p => if Nat.Prime p ∧ 2 < p then -(1 / ((p : ℝ) - 1) ^ 2) else 0
  have hsum : Summable f := by
    have hdom : Summable (fun p : ℕ => (4 : ℝ) * (1 / (p : ℝ) ^ 2)) :=
      (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).mul_left 4
    refine Summable.of_norm_bounded hdom fun p => ?_
    dsimp only [f]
    by_cases hp : Nat.Prime p ∧ 2 < p
    · rw [if_pos hp, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / ((p : ℝ) - 1) ^ 2)]
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.2
      have h1 : (p : ℝ) ≤ 2 * ((p : ℝ) - 1) := by linarith
      have hpm1 : (0 : ℝ) < ((p : ℝ) - 1) ^ 2 := sq_pos_of_pos (by linarith)
      have hp2 : (0 : ℝ) < (p : ℝ) ^ 2 := sq_pos_of_pos (by linarith)
      rw [mul_one_div, div_le_div_iff₀ hpm1 hp2]
      nlinarith
    · rw [if_neg hp, norm_zero]; positivity
  have hmult : Multipliable (fun p : ℕ => if Nat.Prime p ∧ 2 < p then (1 - 1 / ((p : ℝ) - 1) ^ 2) else 1) := by
    have heq : (fun p : ℕ => if Nat.Prime p ∧ 2 < p then (1 - 1 / ((p : ℝ) - 1) ^ 2) else 1) =
        (fun p : ℕ => 1 + f p) := by
      ext p; dsimp only [f]; by_cases hp : Nat.Prime p ∧ 2 < p <;> simp [hp, sub_eq_add_neg]
    rw [heq]
    exact Real.multipliable_one_add_of_summable hsum
  exact hmult.hasProd.tendsto_prod_nat

private lemma tendsto_singular_trunc_sum {u : ℕ} (hu : 1 ≤ u) :
    Tendsto (fun Y : ℕ => ∑ r ∈ Finset.Icc 1 Y, singTerm u r) atTop (𝓝 (S_gold_fn (2 * u))) := by
  have hprime_2u : (2 * u).primeFactors.filter (fun p => 2 < p) =
      u.primeFactors.filter (fun p => 2 < p) := by
    ext p
    simp only [Finset.mem_filter, Nat.mem_primeFactors, ne_eq, mul_eq_zero, not_or]
    constructor
    · rintro ⟨⟨hp, hdvd, _, hu0⟩, h2p⟩
      refine ⟨⟨hp, ?_, hu0⟩, h2p⟩
      exact (hp.dvd_mul.mp hdvd).resolve_left fun h => by
        have := Nat.le_of_dvd (by norm_num) h; omega
    · rintro ⟨⟨hp, hdvd, hu0⟩, h2p⟩
      exact ⟨⟨hp, dvd_mul_of_dvd_right hdvd 2, by norm_num, hu0⟩, h2p⟩
  -- For Y ≥ u, 2 * ∏_{p ∈ oddPrimes Y} (1 + oddPrimeFactor u p) matches the Euler product
  have hprod_eq : ∀ Y : ℕ, u ≤ Y →
      2 * ∏ p ∈ oddPrimes Y, (1 + oddPrimeFactor u p) =
      2 * (∏ p ∈ Finset.range (Y + 1), (if Nat.Prime p ∧ 2 < p then (1 - 1 / ((p : ℝ) - 1) ^ 2) else 1)) *
        (∏ p ∈ (2 * u).primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
    intro Y hYu
    rw [hprime_2u]
    have hsplit : ∀ p ∈ oddPrimes Y,
        1 + oddPrimeFactor u p =
        (1 - 1 / ((p : ℝ) - 1) ^ 2) * (if p ∣ u then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1) := by
      intro p hp
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.2
      have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
      have h2 : (p : ℝ) - 2 ≠ 0 := by linarith
      dsimp only [oddPrimeFactor]
      by_cases hpu : p ∣ u
      · simp only [hpu, ite_true]; field_simp [h1, h2]; ring
      · simp only [hpu, ite_false]; ring
    rw [Finset.prod_congr rfl hsplit, Finset.prod_mul_distrib]
    have hA : ∏ p ∈ oddPrimes Y, (1 - 1 / ((p : ℝ) - 1) ^ 2) =
        ∏ p ∈ Finset.range (Y + 1), (if Nat.Prime p ∧ 2 < p then (1 - 1 / ((p : ℝ) - 1) ^ 2) else 1) := by
      rw [← Finset.prod_filter]
      refine Finset.prod_congr ?_ fun _ _ => rfl
      ext p; simp only [oddPrimes, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
      constructor
      · rintro ⟨⟨_, hle⟩, hpr, hgt⟩; exact ⟨by omega, hpr, hgt⟩
      · rintro ⟨hlt, hpr, hgt⟩; exact ⟨⟨by omega, by omega⟩, hpr, hgt⟩
    have hB : ∏ p ∈ oddPrimes Y, (if p ∣ u then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1) =
        ∏ p ∈ u.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
      rw [← Finset.prod_filter]
      refine Finset.prod_congr ?_ fun _ _ => rfl
      ext p
      simp only [oddPrimes, Finset.mem_filter, Finset.mem_Icc, Nat.mem_primeFactors, ne_eq]
      constructor
      · rintro ⟨⟨_, hp, h2p⟩, hpu⟩; exact ⟨⟨hp, hpu, by omega⟩, h2p⟩
      · rintro ⟨⟨hp, hpu, _⟩, h2p⟩
        have hple : p ≤ u := Nat.le_of_dvd (by omega) hpu
        exact ⟨⟨⟨by omega, le_trans hple hYu⟩, hp, h2p⟩, hpu⟩
    rw [hA, hB]; ring
  -- Euler product tends to S_gold_fn (2 * u)
  have htend_prod : Tendsto (fun Y : ℕ => 2 * ∏ p ∈ oddPrimes Y, (1 + oddPrimeFactor u p))
      atTop (𝓝 (S_gold_fn (2 * u))) := by
    have h1 : Tendsto (fun Y : ℕ =>
        2 * (∏ p ∈ Finset.range (Y + 1), (if Nat.Prime p ∧ 2 < p then (1 - 1 / ((p : ℝ) - 1) ^ 2) else 1)) *
          (∏ p ∈ (2 * u).primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)))
        atTop (𝓝 (S_gold_fn (2 * u))) := by
      unfold S_gold_fn
      exact ((tendsto_C2_prod.comp (tendsto_add_atTop_nat 1)).const_mul 2).mul_const _
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop u] with Y hYu
    exact (hprod_eq Y hYu).symm
  -- Difference between Euler product and truncated sum tends to 0
  set Cu : ℝ := ∑ p ∈ u.primeFactors, Real.sqrt (p : ℝ)
  have hdiff_le : ∀ Y : ℕ, 1 ≤ Y →
      |2 * ∏ p ∈ oddPrimes Y, (1 + oddPrimeFactor u p) - ∑ r ∈ Finset.Icc 1 Y, singTerm u r| ≤
        (2 * Real.exp (Cu + 4)) / Real.sqrt (Y : ℝ) := by
    intro Y hY1
    have hYpos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY1
    have hexpand : ∏ p ∈ oddPrimes Y, (1 + oddPrimeFactor u p) =
        ∑ S ∈ (oddPrimes Y).powerset, ∏ p ∈ S, oddPrimeFactor u p :=
      prod_one_add_eq_sum_powerset (oddPrimes Y) (oddPrimeFactor u)
    rw [sum_singTerm_eq_powerset_filter, hexpand, ← mul_sub]
    have hsplit : ∑ S ∈ (oddPrimes Y).powerset, ∏ p ∈ S, oddPrimeFactor u p -
        ∑ S ∈ (oddPrimes Y).powerset.filter (fun S => ∏ p ∈ S, p ≤ Y), ∏ p ∈ S, oddPrimeFactor u p =
        ∑ S ∈ (oddPrimes Y).powerset.filter (fun S => Y < ∏ p ∈ S, p), ∏ p ∈ S, oddPrimeFactor u p := by
      have hpart := Finset.sum_filter_add_sum_filter_not (oddPrimes Y).powerset
        (fun S => ∏ p ∈ S, p ≤ Y) (fun S => ∏ p ∈ S, oddPrimeFactor u p)
      have heq : (oddPrimes Y).powerset.filter (fun S => ¬ ∏ p ∈ S, p ≤ Y) =
          (oddPrimes Y).powerset.filter (fun S => Y < ∏ p ∈ S, p) := by
        ext S; simp only [Finset.mem_filter, not_le]
      rw [heq] at hpart; linarith
    rw [hsplit, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have htail : |∑ S ∈ (oddPrimes Y).powerset.filter (fun S => Y < ∏ p ∈ S, p),
        ∏ p ∈ S, oddPrimeFactor u p| ≤ Real.exp (Cu + 4) / Real.sqrt (Y : ℝ) := by
      have hrank : ∀ S ∈ (oddPrimes Y).powerset.filter (fun S => Y < ∏ p ∈ S, p),
          |∏ p ∈ S, oddPrimeFactor u p| ≤
            (1 / Real.sqrt (Y : ℝ)) * ∏ p ∈ S, (|oddPrimeFactor u p| * Real.sqrt (p : ℝ)) := by
        intro S hS
        have hYlt : (Y : ℝ) < ((∏ p ∈ S, p : ℕ) : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hS).2
        have hsq_prod : Real.sqrt ((∏ p ∈ S, p : ℕ) : ℝ) = ∏ p ∈ S, Real.sqrt (p : ℝ) := by
          rw [Nat.cast_prod]
          exact Real.sqrt_prod S (fun p _ => Nat.cast_nonneg p)
        have h1le : 1 ≤ (1 / Real.sqrt (Y : ℝ)) * ∏ p ∈ S, Real.sqrt (p : ℝ) := by
          rw [← hsq_prod, one_div_mul_eq_div, one_le_div (Real.sqrt_pos.mpr hYpos)]
          exact Real.sqrt_le_sqrt hYlt.le
        rw [Finset.abs_prod, Finset.prod_mul_distrib]
        calc ∏ p ∈ S, |oddPrimeFactor u p|
            = (∏ p ∈ S, |oddPrimeFactor u p|) * 1 := (mul_one _).symm
          _ ≤ (∏ p ∈ S, |oddPrimeFactor u p|) * ((1 / Real.sqrt (Y : ℝ)) * ∏ p ∈ S, Real.sqrt (p : ℝ)) :=
              mul_le_mul_of_nonneg_left h1le (Finset.prod_nonneg fun _ _ => abs_nonneg _)
          _ = (1 / Real.sqrt (Y : ℝ)) * ((∏ p ∈ S, |oddPrimeFactor u p|) * ∏ p ∈ S, Real.sqrt (p : ℝ)) := by ring
      have hsum_exp : ∑ p ∈ oddPrimes Y, |oddPrimeFactor u p| * Real.sqrt (p : ℝ) ≤ Cu + 4 := by
        have hsplit_p := Finset.sum_filter_add_sum_filter_not (oddPrimes Y) (fun p => p ∣ u)
          (fun p => |oddPrimeFactor u p| * Real.sqrt (p : ℝ))
        have hpartA : ∑ p ∈ (oddPrimes Y).filter (fun p => p ∣ u),
            |oddPrimeFactor u p| * Real.sqrt (p : ℝ) ≤ Cu := by
          have hsub : (oddPrimes Y).filter (fun p => p ∣ u) ⊆ u.primeFactors := by
            intro p hp
            rw [Finset.mem_filter] at hp
            exact Nat.mem_primeFactors.mpr ⟨(Finset.mem_filter.mp hp.1).2.1, hp.2, by omega⟩
          calc ∑ p ∈ (oddPrimes Y).filter (fun p => p ∣ u), |oddPrimeFactor u p| * Real.sqrt (p : ℝ)
              ≤ ∑ p ∈ (oddPrimes Y).filter (fun p => p ∣ u), Real.sqrt (p : ℝ) := by
                refine Finset.sum_le_sum fun p hp => ?_
                have hpu : p ∣ u := (Finset.mem_filter.mp hp).2
                have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.2
                dsimp only [oddPrimeFactor]; rw [if_pos hpu]
                rw [abs_of_pos (div_pos one_pos (by linarith))]
                have hle1 : 1 / ((p : ℝ) - 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
                nlinarith [Real.sqrt_nonneg (p : ℝ)]
            _ ≤ ∑ p ∈ u.primeFactors, Real.sqrt (p : ℝ) :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Real.sqrt_nonneg _
        have hpartB : ∑ p ∈ (oddPrimes Y).filter (fun p => ¬ p ∣ u),
            |oddPrimeFactor u p| * Real.sqrt (p : ℝ) ≤ 4 := by
          have heqB : ∑ p ∈ (oddPrimes Y).filter (fun p => ¬ p ∣ u),
              |oddPrimeFactor u p| * Real.sqrt (p : ℝ) =
              ∑ p ∈ (oddPrimes Y).filter (fun p => ¬ p ∣ u), Real.sqrt (p : ℝ) / ((p : ℝ) - 1) ^ 2 := by
            refine Finset.sum_congr rfl fun p hp => ?_
            have hnpu : ¬ p ∣ u := (Finset.mem_filter.mp hp).2
            dsimp only [oddPrimeFactor]; simp only [hnpu, ite_false, abs_neg]
            rw [abs_of_nonneg (by positivity)]; ring
          rw [heqB]
          exact sum_sqrt_div_sub_one_sq_le _ fun p hp =>
            (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
        linarith
      calc |∑ S ∈ (oddPrimes Y).powerset.filter (fun S => Y < ∏ p ∈ S, p), ∏ p ∈ S, oddPrimeFactor u p|
          ≤ ∑ S ∈ (oddPrimes Y).powerset.filter (fun S => Y < ∏ p ∈ S, p), |∏ p ∈ S, oddPrimeFactor u p| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ S ∈ (oddPrimes Y).powerset.filter (fun S => Y < ∏ p ∈ S, p),
              (1 / Real.sqrt (Y : ℝ)) * ∏ p ∈ S, (|oddPrimeFactor u p| * Real.sqrt (p : ℝ)) :=
            Finset.sum_le_sum hrank
        _ ≤ ∑ S ∈ (oddPrimes Y).powerset,
              (1 / Real.sqrt (Y : ℝ)) * ∏ p ∈ S, (|oddPrimeFactor u p| * Real.sqrt (p : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
              mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))
        _ = (1 / Real.sqrt (Y : ℝ)) * ∑ S ∈ (oddPrimes Y).powerset,
              ∏ p ∈ S, (|oddPrimeFactor u p| * Real.sqrt (p : ℝ)) := by rw [← Finset.mul_sum]
        _ = (1 / Real.sqrt (Y : ℝ)) * ∏ p ∈ oddPrimes Y, (1 + |oddPrimeFactor u p| * Real.sqrt (p : ℝ)) := by
            congr 1; exact (prod_one_add_eq_sum_powerset (oddPrimes Y) _).symm
        _ ≤ (1 / Real.sqrt (Y : ℝ)) * Real.exp (∑ p ∈ oddPrimes Y, |oddPrimeFactor u p| * Real.sqrt (p : ℝ)) :=
            mul_le_mul_of_nonneg_left (prod_one_add_le_exp_sum fun _ _ => mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) (by positivity)
        _ ≤ (1 / Real.sqrt (Y : ℝ)) * Real.exp (Cu + 4) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsum_exp) (by positivity)
        _ = Real.exp (Cu + 4) / Real.sqrt (Y : ℝ) := by ring
    calc 2 * |∑ S ∈ (oddPrimes Y).powerset.filter (fun S => Y < ∏ p ∈ S, p), ∏ p ∈ S, oddPrimeFactor u p|
        ≤ 2 * (Real.exp (Cu + 4) / Real.sqrt (Y : ℝ)) := mul_le_mul_of_nonneg_left htail (by norm_num)
      _ = (2 * Real.exp (Cu + 4)) / Real.sqrt (Y : ℝ) := by ring
  have hdiff_zero : Tendsto (fun Y : ℕ =>
      2 * ∏ p ∈ oddPrimes Y, (1 + oddPrimeFactor u p) - ∑ r ∈ Finset.Icc 1 Y, singTerm u r)
      atTop (𝓝 0) := by
    have hupper : Tendsto (fun Y : ℕ => (2 * Real.exp (Cu + 4)) / Real.sqrt (Y : ℝ)) atTop (𝓝 0) := by
      have hsqrt_top : Tendsto (fun Y : ℕ => Real.sqrt (Y : ℝ)) atTop atTop :=
        Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
      have h0 : Tendsto (fun Y : ℕ => (2 * Real.exp (Cu + 4)) * (Real.sqrt (Y : ℝ))⁻¹) atTop (𝓝 ((2 * Real.exp (Cu + 4)) * 0)) :=
        (tendsto_inv_atTop_zero.comp hsqrt_top).const_mul (2 * Real.exp (Cu + 4))
      simpa only [div_eq_mul_inv, mul_zero] using h0
    refine squeeze_zero_norm' ?_ hupper
    filter_upwards [Filter.eventually_ge_atTop 1] with Y hY1
    exact hdiff_le Y hY1
  have hrew : (fun Y : ℕ => ∑ r ∈ Finset.Icc 1 Y, singTerm u r) =
      (fun Y : ℕ => (2 * ∏ p ∈ oddPrimes Y, (1 + oddPrimeFactor u p)) -
        (2 * ∏ p ∈ oddPrimes Y, (1 + oddPrimeFactor u p) - ∑ r ∈ Finset.Icc 1 Y, singTerm u r)) := by
    ext Y; ring
  rw [hrew]
  simpa only [sub_zero] using htend_prod.sub hdiff_zero


/-! ## Section 6: Uniform finite-`Y` singular-series tail bound -/

private lemma sum_inv_k_fourth_root_le (L : ℕ) :
    ∑ k ∈ Finset.Icc 2 L, (1 : ℝ) / ((k : ℝ) * Real.sqrt (Real.sqrt (k : ℝ))) ≤ 4 := by
  have htel : ∀ n : ℕ, 1 ≤ n →
      ∑ k ∈ Finset.Icc 2 n, (1 : ℝ) / ((k : ℝ) * Real.sqrt (Real.sqrt (k : ℝ))) ≤
        4 * (1 - 1 / Real.sqrt (Real.sqrt (n : ℝ))) := by
    intro n hn
    induction n with
    | zero => omega
    | succ m ih =>
      by_cases hm0 : m = 0
      · subst hm0; simp
      · have hm1 : 1 ≤ m := by omega
        have hsplit : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot : m + 1 ∉ Finset.Icc 2 m := by simp
        rw [hsplit, Finset.sum_insert hnot]
        have ihm := ih hm1
        have hstep : (1 : ℝ) / (((m + 1 : ℕ) : ℝ) * Real.sqrt (Real.sqrt ((m + 1 : ℕ) : ℝ))) ≤
            4 * (1 / Real.sqrt (Real.sqrt (m : ℝ)) - 1 / Real.sqrt (Real.sqrt ((m + 1 : ℕ) : ℝ))) := by
          have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
          have hm1pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
          set x : ℝ := Real.sqrt (Real.sqrt ((m + 1 : ℕ) : ℝ))
          set y : ℝ := Real.sqrt (Real.sqrt (m : ℝ))
          have hxpos : 0 < x := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hm1pos)
          have hypos : 0 < y := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hmpos)
          have hyx : y ≤ x := Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ m))
          have hx2 : x ^ 2 = Real.sqrt ((m + 1 : ℕ) : ℝ) := Real.sq_sqrt (Real.sqrt_nonneg _)
          have hy2 : y ^ 2 = Real.sqrt (m : ℝ) := Real.sq_sqrt (Real.sqrt_nonneg _)
          have hx4 : x ^ 4 = (m : ℝ) + 1 := by
            have : x ^ 4 = (x ^ 2) ^ 2 := by ring
            rw [this, hx2, Real.sq_sqrt hm1pos.le]; push_cast; ring
          have hy4 : y ^ 4 = (m : ℝ) := by
            have : y ^ 4 = (y ^ 2) ^ 2 := by ring
            rw [this, hy2, Real.sq_sqrt hmpos.le]
          have hdiff : (x - y) * ((x + y) * (x ^ 2 + y ^ 2)) = 1 := by
            have : (x - y) * ((x + y) * (x ^ 2 + y ^ 2)) = x ^ 4 - y ^ 4 := by ring
            linarith
          have hxm : ((m + 1 : ℕ) : ℝ) * x = x ^ 5 := by
            have hm1cast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
            rw [hm1cast, ← hx4]; ring
          rw [hxm]
          have hrhs : 4 * (1 / y - 1 / x) = 4 * (x - y) / (x * y) := by field_simp [hxpos.ne', hypos.ne']
          rw [hrhs, div_le_div_iff₀ (pow_pos hxpos 5) (mul_pos hxpos hypos)]
          have hbound1 : (x + y) * (x ^ 2 + y ^ 2) ≤ 4 * x ^ 3 := by
            have h1 : x + y ≤ 2 * x := by linarith
            have h2 : x ^ 2 + y ^ 2 ≤ 2 * x ^ 2 := by nlinarith
            nlinarith
          have hbound2 : y * ((x + y) * (x ^ 2 + y ^ 2)) ≤ 4 * x ^ 4 := by
            have hnn : 0 ≤ (x + y) * (x ^ 2 + y ^ 2) := by positivity
            calc y * ((x + y) * (x ^ 2 + y ^ 2))
                ≤ x * (4 * x ^ 3) := mul_le_mul hyx hbound1 hnn hxpos.le
              _ = 4 * x ^ 4 := by ring
          have h1 : 1 * (x * y) = x * (x - y) * (y * ((x + y) * (x ^ 2 + y ^ 2))) := by
            calc 1 * (x * y) = ((x - y) * ((x + y) * (x ^ 2 + y ^ 2))) * (x * y) := by rw [hdiff]
              _ = x * (x - y) * (y * ((x + y) * (x ^ 2 + y ^ 2))) := by ring
          have h2 : 4 * (x - y) * x ^ 5 = x * (x - y) * (4 * x ^ 4) := by ring
          rw [h1, h2]
          exact mul_le_mul_of_nonneg_left hbound2 (mul_nonneg hxpos.le (sub_nonneg.mpr hyx))
        linarith
  by_cases hL : 1 ≤ L
  · have h := htel L hL
    have hnn : 0 ≤ 1 / Real.sqrt (Real.sqrt (L : ℝ)) := by positivity
    linarith
  · have hL0 : L = 0 := by omega
    subst hL0; simp

private lemma sum_two_div_fourth_root_sub_one_le (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ 2 < p) :
    ∑ p ∈ P, (2 : ℝ) / (Real.sqrt (Real.sqrt (p : ℝ)) * ((p : ℝ) - 1)) ≤ 8 := by
  let L := P.sup id
  have himg : P.image (fun p => p - 1) ⊆ Finset.Icc 2 L := by
    intro k hk
    rw [Finset.mem_image] at hk
    rcases hk with ⟨p, hp, rfl⟩
    have hp3 : 3 ≤ p := (hP p hp).2
    have hpL : p ≤ L := Finset.le_sup (f := id) hp
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hinj : Set.InjOn (fun p : ℕ => p - 1) (P : Set ℕ) := by
    intro p₁ hp₁ p₂ hp₂ heq
    dsimp only at heq
    have h1 : 3 ≤ p₁ := (hP p₁ hp₁).2
    have h2 : 3 ≤ p₂ := (hP p₂ hp₂).2
    omega
  have hpt : ∀ p ∈ P, (2 : ℝ) / (Real.sqrt (Real.sqrt (p : ℝ)) * ((p : ℝ) - 1)) ≤
      2 * ((1 : ℝ) / (((p - 1 : ℕ) : ℝ) * Real.sqrt (Real.sqrt ((p - 1 : ℕ) : ℝ)))) := by
    intro p hp
    have hp3 : 3 ≤ p := (hP p hp).2
    have hp1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := Nat.cast_sub (by omega)
    rw [hp1]
    have hpm1 : (0 : ℝ) < (p : ℝ) - 1 := by
      have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
      linarith
    have hfr : Real.sqrt (Real.sqrt ((p : ℝ) - 1)) ≤ Real.sqrt (Real.sqrt (p : ℝ)) :=
      Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (by linarith))
    calc (2 : ℝ) / (Real.sqrt (Real.sqrt (p : ℝ)) * ((p : ℝ) - 1))
        ≤ (2 : ℝ) / (Real.sqrt (Real.sqrt ((p : ℝ) - 1)) * ((p : ℝ) - 1)) := by
          refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
          exact mul_le_mul_of_nonneg_right hfr hpm1.le
      _ = 2 * (1 / (((p : ℝ) - 1) * Real.sqrt (Real.sqrt ((p : ℝ) - 1)))) := by ring
  calc ∑ p ∈ P, (2 : ℝ) / (Real.sqrt (Real.sqrt (p : ℝ)) * ((p : ℝ) - 1))
      ≤ ∑ p ∈ P, 2 * ((1 : ℝ) / (((p - 1 : ℕ) : ℝ) * Real.sqrt (Real.sqrt ((p - 1 : ℕ) : ℝ)))) :=
        Finset.sum_le_sum hpt
    _ = 2 * ∑ p ∈ P, (1 : ℝ) / (((p - 1 : ℕ) : ℝ) * Real.sqrt (Real.sqrt ((p - 1 : ℕ) : ℝ))) := by
        rw [← Finset.mul_sum]
    _ = 2 * ∑ k ∈ P.image (fun p : ℕ => p - 1), (1 : ℝ) / ((k : ℝ) * Real.sqrt (Real.sqrt (k : ℝ))) := by
        rw [Finset.sum_image hinj]
    _ ≤ 2 * ∑ k ∈ Finset.Icc 2 L, (1 : ℝ) / ((k : ℝ) * Real.sqrt (Real.sqrt (k : ℝ))) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ => by positivity) (by norm_num)
    _ ≤ 2 * 4 := mul_le_mul_of_nonneg_left (sum_inv_k_fourth_root_le L) (by norm_num)
    _ = 8 := by norm_num

private lemma sum_two_div_sqrt_sub_one_le (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ 2 < p) :
    ∑ p ∈ P, (2 : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1)) ≤ 4 := by
  let L := P.sup id
  have himg : P.image (fun p => p - 1) ⊆ Finset.Icc 2 L := by
    intro k hk
    rw [Finset.mem_image] at hk
    rcases hk with ⟨p, hp, rfl⟩
    have hp3 : 3 ≤ p := (hP p hp).2
    have hpL : p ≤ L := Finset.le_sup (f := id) hp
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hinj : Set.InjOn (fun p : ℕ => p - 1) (P : Set ℕ) := by
    intro p₁ hp₁ p₂ hp₂ heq
    dsimp only at heq
    have h1 : 3 ≤ p₁ := (hP p₁ hp₁).2
    have h2 : 3 ≤ p₂ := (hP p₂ hp₂).2
    omega
  have hpt : ∀ p ∈ P, (2 : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1)) ≤
      2 * ((1 : ℝ) / (((p - 1 : ℕ) : ℝ) * Real.sqrt ((p - 1 : ℕ) : ℝ))) := by
    intro p hp
    have hp3 : 3 ≤ p := (hP p hp).2
    have hp1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := Nat.cast_sub (by omega)
    rw [hp1]
    have hpm1 : (0 : ℝ) < (p : ℝ) - 1 := by
      have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
      linarith
    have hsr : Real.sqrt ((p : ℝ) - 1) ≤ Real.sqrt (p : ℝ) := Real.sqrt_le_sqrt (by linarith)
    calc (2 : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))
        ≤ (2 : ℝ) / (Real.sqrt ((p : ℝ) - 1) * ((p : ℝ) - 1)) := by
          refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
          exact mul_le_mul_of_nonneg_right hsr hpm1.le
      _ = 2 * (1 / (((p : ℝ) - 1) * Real.sqrt ((p : ℝ) - 1))) := by ring
  calc ∑ p ∈ P, (2 : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))
      ≤ ∑ p ∈ P, 2 * ((1 : ℝ) / (((p - 1 : ℕ) : ℝ) * Real.sqrt ((p - 1 : ℕ) : ℝ))) :=
        Finset.sum_le_sum hpt
    _ = 2 * ∑ p ∈ P, (1 : ℝ) / (((p - 1 : ℕ) : ℝ) * Real.sqrt ((p - 1 : ℕ) : ℝ)) := by rw [← Finset.mul_sum]
    _ = 2 * ∑ k ∈ P.image (fun p : ℕ => p - 1), (1 : ℝ) / ((k : ℝ) * Real.sqrt (k : ℝ)) := by
        rw [Finset.sum_image hinj]
    _ ≤ 2 * ∑ k ∈ Finset.Icc 2 L, (1 : ℝ) / ((k : ℝ) * Real.sqrt (k : ℝ)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ => by positivity) (by norm_num)
    _ ≤ 2 * 2 := mul_le_mul_of_nonneg_left (sum_inv_k_sqrt_k_le L) (by norm_num)
    _ = 4 := by norm_num

private lemma sum_inv_k_mul_k_sub_one_le (a b : ℕ) (ha : 1 ≤ a) :
    ∑ k ∈ Finset.Icc (a + 1) b, (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) ≤ 1 / (a : ℝ) := by
  have htel : ∀ n : ℕ, a ≤ n →
      ∑ k ∈ Finset.Icc (a + 1) n, (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) = 1 / (a : ℝ) - 1 / (n : ℝ) := by
    intro n hn
    induction n with
    | zero => omega
    | succ m ih =>
      by_cases hma : m < a
      · have hmeq : m + 1 = a := by omega
        rw [hmeq]; simp
      · have hage : a ≤ m := by omega
        have hsplit : Finset.Icc (a + 1) (m + 1) = insert (m + 1) (Finset.Icc (a + 1) m) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot : m + 1 ∉ Finset.Icc (a + 1) m := by simp
        rw [hsplit, Finset.sum_insert hnot, ih hage]
        have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
        have hm1pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
        have hsub : ((m + 1 : ℕ) : ℝ) - 1 = (m : ℝ) := by push_cast; ring
        rw [hsub]
        field_simp [hmpos.ne', hm1pos.ne']; push_cast; ring
  by_cases hab : a ≤ b
  · rw [htel b hab]
    have : (0 : ℝ) ≤ 1 / (b : ℝ) := by positivity
    linarith
  · have hemp : Finset.Icc (a + 1) b = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]; positivity

private lemma prod_q_div_q_sub_one_le (s : Finset ℕ) (hs : ∀ q ∈ s, 2 ≤ q) :
    ∏ q ∈ s, ((q : ℝ) / ((q : ℝ) - 1)) ≤ (s.card : ℝ) + 1 := by
  classical
  have haux : ∀ n : ℕ, ∀ t : Finset ℕ, t.card = n → (∀ q ∈ t, 2 ≤ q) →
      ∏ q ∈ t, ((q : ℝ) / ((q : ℝ) - 1)) ≤ (n : ℝ) + 1 := by
    intro n
    induction n with
    | zero =>
      intro t hcard _
      rw [Finset.card_eq_zero.mp hcard]; simp
    | succ k ih =>
      intro t hcard ht
      have hne : t.Nonempty := Finset.card_pos.mp (by omega)
      set q := t.max' hne
      have hqmem : q ∈ t := Finset.max'_mem t hne
      have hsub : t ⊆ Finset.Icc 2 q := fun x hx =>
        Finset.mem_Icc.mpr ⟨ht x hx, Finset.le_max' t x hx⟩
      have hcard_le : t.card ≤ (Finset.Icc 2 q).card := Finset.card_le_card hsub
      have hIcc_card : (Finset.Icc 2 q).card = q - 1 := by
        rw [Nat.card_Icc]; have := ht q hqmem; omega
      have hq_ge : k + 2 ≤ q := by omega
      have herase_card : (t.erase q).card = k := by
        rw [Finset.card_erase_of_mem hqmem, hcard]; omega
      have hih := ih (t.erase q) herase_card (fun x hx => ht x (Finset.mem_of_mem_erase hx))
      have hq_step : (q : ℝ) / ((q : ℝ) - 1) ≤ ((k : ℝ) + 2) / ((k : ℝ) + 1) := by
        have hqR : (k : ℝ) + 2 ≤ (q : ℝ) := by exact_mod_cast hq_ge
        have h1 : (0 : ℝ) < (q : ℝ) - 1 := by linarith
        have h2 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        rw [div_le_div_iff₀ h1 h2]; nlinarith
      rw [← Finset.mul_prod_erase t _ hqmem]
      have hprod_nn : 0 ≤ ∏ x ∈ t.erase q, ((x : ℝ) / ((x : ℝ) - 1)) :=
        Finset.prod_nonneg fun x hx => by
          have : (2 : ℝ) ≤ (x : ℝ) := by exact_mod_cast ht x (Finset.mem_of_mem_erase hx)
          exact div_nonneg (by linarith) (by linarith)
      calc ((q : ℝ) / ((q : ℝ) - 1)) * ∏ x ∈ t.erase q, ((x : ℝ) / ((x : ℝ) - 1))
          ≤ (((k : ℝ) + 2) / ((k : ℝ) + 1)) * ((k : ℝ) + 1) :=
            mul_le_mul hq_step hih hprod_nn (by positivity)
        _ = ((k + 1 : ℕ) : ℝ) + 1 := by
            have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
            field_simp [hk1]; push_cast; ring
  exact haux s.card s rfl hs

private lemma primeFactors_card_le_two_log {u N : ℕ} (hu1 : 1 ≤ u) (huN : u ≤ N) :
    (u.primeFactors.card : ℝ) ≤ 2 * Real.log (N : ℝ) := by
  have h2pow : 2 ^ u.primeFactors.card ≤ u := by
    calc 2 ^ u.primeFactors.card
        = ∏ _p ∈ u.primeFactors, 2 := by rw [Finset.prod_const]
      _ ≤ ∏ p ∈ u.primeFactors, p :=
          Finset.prod_le_prod fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
      _ ≤ u := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd u)
  have h2powN : ((2 : ℝ) ^ u.primeFactors.card) ≤ (N : ℝ) := by
    exact_mod_cast le_trans h2pow huN
  have hlog_le : (u.primeFactors.card : ℝ) * Real.log 2 ≤ Real.log (N : ℝ) := by
    have h1 := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ u.primeFactors.card) h2powN
    rwa [Real.log_pow] at h1
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have hexp : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have hsq : Real.exp (1 / 2 : ℝ) ^ 2 ≤ 2 ^ 2 := by
        rw [sq, ← Real.exp_add, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num]
        linarith [Real.exp_one_lt_d9]
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have h := Real.log_le_log (Real.exp_pos _) hexp
    rwa [Real.log_exp] at h
  nlinarith

private lemma S_gold_fn_le {u N : ℕ} (hu1 : 1 ≤ u) (huN : u ≤ N) (hN10 : 10 ≤ N) :
    0 ≤ S_gold_fn (2 * u) ∧ S_gold_fn (2 * u) ≤ 6 * Real.log (N : ℝ) := by
  have hC2_bounds : 0 ≤ C2_val ∧ C2_val ≤ 1 := by
    have hge : ∀ n : ℕ, 0 ≤ ∏ p ∈ Finset.range n,
        (if Nat.Prime p ∧ 2 < p then (1 - 1 / ((p : ℝ) - 1) ^ 2) else 1) := by
      intro n
      refine Finset.prod_nonneg fun p _ => ?_
      by_cases hp : Nat.Prime p ∧ 2 < p
      · rw [if_pos hp]
        have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.2
        have : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 := by rw [div_le_one (sq_pos_of_pos (by linarith))]; nlinarith
        linarith
      · rw [if_neg hp]; norm_num
    have hle : ∀ n : ℕ, ∏ p ∈ Finset.range n,
        (if Nat.Prime p ∧ 2 < p then (1 - 1 / ((p : ℝ) - 1) ^ 2) else 1) ≤ 1 := by
      intro n
      refine prod_le_one_real (fun p _ => ?_) (fun p _ => ?_)
      · by_cases hp : Nat.Prime p ∧ 2 < p
        · rw [if_pos hp]
          have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.2
          have : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 := by rw [div_le_one (sq_pos_of_pos (by linarith))]; nlinarith
          linarith
        · rw [if_neg hp]; norm_num
      · by_cases hp : Nat.Prime p ∧ 2 < p
        · rw [if_pos hp]
          have : (0 : ℝ) ≤ 1 / ((p : ℝ) - 1) ^ 2 := by positivity
          linarith
        · rw [if_neg hp]
    exact ⟨ge_of_tendsto tendsto_C2_prod (Filter.Eventually.of_forall hge),
           le_of_tendsto tendsto_C2_prod (Filter.Eventually.of_forall hle)⟩
  have hprime_2u : (2 * u).primeFactors.filter (fun p => 2 < p) =
      u.primeFactors.filter (fun p => 2 < p) := by
    ext p
    simp only [Finset.mem_filter, Nat.mem_primeFactors, ne_eq, mul_eq_zero, not_or]
    constructor
    · rintro ⟨⟨hp, hdvd, _, hu0⟩, h2p⟩
      refine ⟨⟨hp, ?_, hu0⟩, h2p⟩
      exact (hp.dvd_mul.mp hdvd).resolve_left fun h => by
        have := Nat.le_of_dvd (by norm_num) h; omega
    · rintro ⟨⟨hp, hdvd, hu0⟩, h2p⟩
      exact ⟨⟨hp, dvd_mul_of_dvd_right hdvd 2, by norm_num, hu0⟩, h2p⟩
  have hprod_nn : 0 ≤ ∏ p ∈ (2 * u).primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2) :=
    Finset.prod_nonneg fun p hp => by
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2
      exact div_nonneg (by linarith) (by linarith)
  have hprod_le : ∏ p ∈ (2 * u).primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2) ≤
      3 * Real.log (N : ℝ) := by
    rw [hprime_2u]
    let S := u.primeFactors.filter (fun p => 2 < p)
    have hinj : Set.InjOn (fun p : ℕ => p - 1) (S : Set ℕ) := by
      intro p₁ hp₁ p₂ hp₂ heq
      dsimp only at heq
      have h1 : 3 ≤ p₁ := (Finset.mem_filter.mp hp₁).2
      have h2 : 3 ≤ p₂ := (Finset.mem_filter.mp hp₂).2
      omega
    have hrew : ∏ p ∈ S, ((p : ℝ) - 1) / ((p : ℝ) - 2) =
        ∏ q ∈ S.image (fun p : ℕ => p - 1), ((q : ℝ) / ((q : ℝ) - 1)) := by
      rw [Finset.prod_image hinj]
      refine Finset.prod_congr rfl fun p hp => ?_
      have hp3 : 3 ≤ p := (Finset.mem_filter.mp hp).2
      have h1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := Nat.cast_sub (by omega)
      rw [h1]; ring
    rw [hrew]
    have hbound := prod_q_div_q_sub_one_le (S.image (fun p => p - 1)) fun q hq => by
      rw [Finset.mem_image] at hq
      rcases hq with ⟨p, hp, rfl⟩
      have hp3 : 3 ≤ p := (Finset.mem_filter.mp hp).2; omega
    have hcard : ((S.image (fun p => p - 1)).card : ℝ) ≤ (u.primeFactors.card : ℝ) := by
      exact_mod_cast le_trans Finset.card_image_le (Finset.card_le_card (Finset.filter_subset _ _))
    have hlogN1 : (1 : ℝ) ≤ Real.log (N : ℝ) := by
      have h1 : Real.exp 1 ≤ (N : ℝ) := by
        have : (10 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN10
        linarith [Real.exp_one_lt_d9]
      have h2 := Real.log_le_log (Real.exp_pos 1) h1
      rwa [Real.log_exp] at h2
    have hcard_log := primeFactors_card_le_two_log hu1 huN
    linarith
  unfold S_gold_fn
  constructor
  · exact mul_nonneg (mul_nonneg (by norm_num) hC2_bounds.1) hprod_nn
  · calc 2 * C2_val * ∏ p ∈ (2 * u).primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)
        ≤ 2 * 1 * (3 * Real.log (N : ℝ)) :=
          mul_le_mul (by linarith) hprod_le hprod_nn (by norm_num)
      _ = 6 * Real.log (N : ℝ) := by ring

private lemma sqf_divisor_in_interval {g M : ℕ} (hsq : Squarefree g) (hM1 : 1 ≤ M)
    (hgM : M < g) (hsmall : ∀ p ∈ g.primeFactors, p ^ 2 ≤ M) :
    ∃ d : ℕ, d ∣ g ∧ d ≤ M ∧ M ^ 2 < d ^ 3 := by
  classical
  let bigP := g.primeFactors.filter (fun p => M < p ^ 3)
  by_cases htwo : 2 ≤ bigP.card
  · obtain ⟨p₁, hp₁, p₂, hp₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < bigP.card)
    have hp1' := Finset.mem_filter.mp hp₁
    have hp2' := Finset.mem_filter.mp hp₂
    have hpr1 : p₁.Prime := Nat.prime_of_mem_primeFactors hp1'.1
    have hpr2 : p₂.Prime := Nat.prime_of_mem_primeFactors hp2'.1
    have hd1 : p₁ ∣ g := Nat.dvd_of_mem_primeFactors hp1'.1
    have hd2 : p₂ ∣ g := Nat.dvd_of_mem_primeFactors hp2'.1
    have hcop : p₁.Coprime p₂ := (Nat.coprime_primes hpr1 hpr2).mpr hne
    refine ⟨p₁ * p₂, hcop.mul_dvd_of_dvd_of_dvd hd1 hd2, ?_, ?_⟩
    · have hsq1 : p₁ ^ 2 ≤ M := hsmall p₁ hp1'.1
      have hsq2 : p₂ ^ 2 ≤ M := hsmall p₂ hp2'.1
      have hprod_sq : (p₁ * p₂) ^ 2 ≤ M ^ 2 := by
        calc (p₁ * p₂) ^ 2 = p₁ ^ 2 * p₂ ^ 2 := by ring
          _ ≤ M * M := Nat.mul_le_mul hsq1 hsq2
          _ = M ^ 2 := by ring
      nlinarith
    · calc M ^ 2 = M * M := by ring
        _ < p₁ ^ 3 * p₂ ^ 3 := Nat.mul_lt_mul_of_lt_of_lt hp1'.2 hp2'.2
        _ = (p₁ * p₂) ^ 3 := by ring
  · have hle1 : bigP.card ≤ 1 := by omega
    let a : ℕ := ∏ p ∈ bigP, p
    have ha_dvd : a ∣ g := by
      have hsub : bigP ⊆ g.primeFactors := Finset.filter_subset _ _
      exact dvd_trans (Finset.prod_dvd_prod_of_subset bigP g.primeFactors id hsub) (Nat.prod_primeFactors_dvd g)
    have ha_le : a ≤ M := by
      by_cases hemp : bigP = ∅
      · dsimp only [a]; rw [hemp]; simpa using hM1
      · have hcard1 : bigP.card = 1 := by
          have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hemp); omega
        obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hcard1
        dsimp only [a]; rw [hp_eq, Finset.prod_singleton]
        have hpmem : p ∈ g.primeFactors := (Finset.mem_filter.mp (hp_eq ▸ Finset.mem_singleton_self p)).1
        have hpsq : p ^ 2 ≤ M := hsmall p hpmem
        have hp1 : 1 ≤ p := (Nat.prime_of_mem_primeFactors hpmem).one_le
        nlinarith
    set b : ℕ := g / a
    have hgab : a * b = g := Nat.mul_div_cancel' ha_dvd
    have ha_pos : 0 < a := Finset.prod_pos fun p hp =>
      (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos
    have hb_pos : 0 < b := by
      by_contra h0; push Not at h0
      have hb0 : b = 0 := Nat.eq_zero_of_le_zero h0
      rw [hb0, mul_zero] at hgab
      have : 0 < g := by omega
      omega
    have hcop_ab : a.Coprime b := by
      have hsq_ab : Squarefree (a * b) := hgab.symm ▸ hsq
      exact (Nat.squarefree_mul_iff.mp hsq_ab).1
    have hb_small : ∀ p : ℕ, p.Prime → p ∣ b → p ^ 3 ≤ M := by
      intro p hp hpb
      have hpg : p ∣ g := dvd_trans hpb (hgab ▸ dvd_mul_left b a)
      have hpmem : p ∈ g.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpg, hsq.ne_zero⟩
      by_contra hbig; push Not at hbig
      have hpbig : p ∈ bigP := Finset.mem_filter.mpr ⟨hpmem, hbig⟩
      have hpa : p ∣ a := Finset.dvd_prod_of_mem id hpbig
      exact hp.not_dvd_one (hcop_ab.gcd_eq_one ▸ Nat.dvd_gcd hpa hpb)
    let S := b.divisors.filter (fun d' => a * d' ≤ M)
    have h1S : 1 ∈ S := Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨one_dvd b, hb_pos.ne'⟩, by simpa using ha_le⟩
    have hSne : S.Nonempty := ⟨1, h1S⟩
    set d' := S.max' hSne
    have hd'S : d' ∈ S := Finset.max'_mem S hSne
    have hd'b : d' ∣ b := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd'S).1
    have had'M : a * d' ≤ M := (Finset.mem_filter.mp hd'S).2
    have hd'_lt_b : d' < b := by
      have hd'le : d' ≤ b := Nat.le_of_dvd hb_pos hd'b
      by_contra hge; have hdeq : d' = b := by omega
      rw [hdeq, hgab] at had'M; omega
    have hq_ne1 : b / d' ≠ 1 := by
      intro h1
      have hmul : d' * (b / d') = b := Nat.mul_div_cancel' hd'b
      rw [h1, mul_one] at hmul; omega
    obtain ⟨p, hp, hpdiv⟩ := Nat.exists_prime_and_dvd hq_ne1
    have hdp_dvd_b : d' * p ∣ b := by
      have hmul := Nat.mul_dvd_mul_left d' hpdiv
      rwa [Nat.mul_div_cancel' hd'b] at hmul
    have hpb : p ∣ b := dvd_trans (dvd_mul_left p d') hdp_dvd_b
    have hp3 : p ^ 3 ≤ M := hb_small p hp hpb
    have hmax_gt : M < a * (d' * p) := by
      by_contra hle; push Not at hle
      have hmem : d' * p ∈ S := Finset.mem_filter.mpr
        ⟨Nat.mem_divisors.mpr ⟨hdp_dvd_b, hb_pos.ne'⟩, hle⟩
      have hle_max : d' * p ≤ d' := Finset.le_max' S (d' * p) hmem
      have hd'pos : 0 < d' := Nat.pos_of_dvd_of_pos hd'b hb_pos
      have hp2 : 2 ≤ p := hp.two_le
      nlinarith
    refine ⟨a * d', dvd_trans (Nat.mul_dvd_mul_left a hd'b) (hgab ▸ dvd_refl g), had'M, ?_⟩
    have hmul_gt : M < (a * d') * p := by simpa [mul_assoc] using hmax_gt
    have hcube1 : M ^ 3 < ((a * d') * p) ^ 3 := Nat.pow_lt_pow_left hmul_gt (by norm_num)
    have hcube2 : ((a * d') * p) ^ 3 ≤ (a * d') ^ 3 * M := by
      calc ((a * d') * p) ^ 3 = (a * d') ^ 3 * p ^ 3 := by ring
        _ ≤ (a * d') ^ 3 * M := Nat.mul_le_mul_left _ hp3
    have hM3 : M ^ 2 * M < (a * d') ^ 3 * M := by
      calc M ^ 2 * M = M ^ 3 := by ring
        _ < (a * d') ^ 3 * M := lt_of_lt_of_le hcube1 hcube2
    exact Nat.lt_of_mul_lt_mul_right hM3

private lemma abs_singTerm_factor {u r : ℕ} (hodd : ¬ 2 ∣ r) (hsq : Squarefree r) :
    let g := Nat.gcd r u
    let t := r / g
    g ∣ u ∧ r = g * t ∧ g.Coprime t ∧ ¬ 2 ∣ g ∧ Squarefree g ∧ ¬ 2 ∣ t ∧ Squarefree t ∧
      |singTerm u r| = 2 * (1 / (Nat.totient g : ℝ)) * (1 / (Nat.totient t : ℝ) ^ 2) := by
  intro g t
  have hg_dvd_r : g ∣ r := Nat.gcd_dvd_left r u
  have hg_dvd_u : g ∣ u := Nat.gcd_dvd_right r u
  have hr_eq : r = g * t := (Nat.mul_div_cancel' hg_dvd_r).symm
  have hsq_gt : Squarefree (g * t) := hr_eq ▸ hsq
  have hcop : g.Coprime t := (Nat.squarefree_mul_iff.mp hsq_gt).1
  have hsq_g : Squarefree g := (Nat.squarefree_mul_iff.mp hsq_gt).2.1
  have hsq_t : Squarefree t := (Nat.squarefree_mul_iff.mp hsq_gt).2.2
  have hodd_g : ¬ 2 ∣ g := fun h => hodd (dvd_trans h hg_dvd_r)
  have hodd_t : ¬ 2 ∣ t := fun h => hodd (dvd_trans h (hr_eq ▸ dvd_mul_left t g))
  refine ⟨hg_dvd_u, hr_eq, hcop, hodd_g, hsq_g, hodd_t, hsq_t, ?_⟩
  rw [singTerm_eq_prod_primes u r, if_pos ⟨hodd, hsq⟩]
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), Finset.abs_prod]
  have hpf : r.primeFactors = g.primeFactors ∪ t.primeFactors := by
    rw [hr_eq]; exact Nat.primeFactors_mul hsq_g.ne_zero hsq_t.ne_zero
  have hdisj : Disjoint g.primeFactors t.primeFactors := by
    rw [Finset.disjoint_left]
    intro p hpg hpt
    have hpr : p.Prime := Nat.prime_of_mem_primeFactors hpg
    exact hpr.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hpg) (Nat.dvd_of_mem_primeFactors hpt))
  rw [hpf, Finset.prod_union hdisj]
  have hprod_g : ∏ p ∈ g.primeFactors, |oddPrimeFactor u p| = 1 / (Nat.totient g : ℝ) := by
    have h1 : ∏ p ∈ g.primeFactors, |oddPrimeFactor u p| = ∏ p ∈ g.primeFactors, (1 / ((p : ℝ) - 1)) := by
      refine Finset.prod_congr rfl fun p hp => ?_
      have hpu : p ∣ u := dvd_trans (Nat.dvd_of_mem_primeFactors hp) hg_dvd_u
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      dsimp only [oddPrimeFactor]; simp only [hpu, ite_true]
      exact abs_of_pos (div_pos one_pos (by linarith))
    rw [h1, Finset.prod_div_distrib, Finset.prod_const_one]
    congr 1
    conv_rhs => rw [← Nat.prod_primeFactors_of_squarefree hsq_g]
    exact (totient_prod_primes fun p hp => Nat.prime_of_mem_primeFactors hp).symm
  have hprod_t : ∏ p ∈ t.primeFactors, |oddPrimeFactor u p| = 1 / (Nat.totient t : ℝ) ^ 2 := by
    have h1 : ∏ p ∈ t.primeFactors, |oddPrimeFactor u p| = ∏ p ∈ t.primeFactors, (1 / ((p : ℝ) - 1) ^ 2) := by
      refine Finset.prod_congr rfl fun p hp => ?_
      have hnpu : ¬ p ∣ u := by
        intro hpu
        have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
        have hpt : p ∣ t := Nat.dvd_of_mem_primeFactors hp
        have hpr_dvd : p ∣ r := dvd_trans hpt (hr_eq ▸ dvd_mul_left t g)
        have hpg : p ∣ g := Nat.dvd_gcd hpr_dvd hpu
        exact hpr.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpg hpt)
      dsimp only [oddPrimeFactor]; simp only [hnpu, ite_false, abs_neg]
      exact abs_of_nonneg (by positivity)
    rw [h1, Finset.prod_div_distrib, Finset.prod_const_one, Finset.prod_pow]
    congr 1; congr 1
    conv_rhs => rw [← Nat.prod_primeFactors_of_squarefree hsq_t]
    exact (totient_prod_primes fun p hp => Nat.prime_of_mem_primeFactors hp).symm
  rw [hprod_g, hprod_t]; ring

private lemma sum_odd_sqf_dvd_inv_totient_le {u d : ℕ} (hu : 1 ≤ u) (hdu : d ∣ u)
    (hd_odd : ¬ 2 ∣ d) (hd_sq : Squarefree d) :
    ∑ g ∈ (u.divisors).filter (fun g => ¬ 2 ∣ g ∧ Squarefree g ∧ d ∣ g),
        (1 : ℝ) / (Nat.totient g : ℝ) ≤
      (1 / (Nat.totient d : ℝ)) * ((u.primeFactors.card : ℝ) + 1) := by
  let S_u := u.primeFactors.filter (fun p => 2 < p)
  have hstep : ∀ g ∈ (u.divisors).filter (fun g => ¬ 2 ∣ g ∧ Squarefree g ∧ d ∣ g),
      (1 : ℝ) / (Nat.totient g : ℝ) =
        (1 / (Nat.totient d : ℝ)) * (∏ p ∈ (g / d).primeFactors, (1 / ((p : ℝ) - 1))) := by
    intro g hg
    have hg' := Finset.mem_filter.mp hg
    have hgd : g = d * (g / d) := (Nat.mul_div_cancel' hg'.2.2.2).symm
    have hsq_dh : Squarefree (d * (g / d)) := hgd ▸ hg'.2.2.1
    have hcop : d.Coprime (g / d) := (Nat.squarefree_mul_iff.mp hsq_dh).1
    have hsq_h : Squarefree (g / d) := (Nat.squarefree_mul_iff.mp hsq_dh).2.2
    have htot_g : (Nat.totient g : ℝ) = (Nat.totient d : ℝ) * (Nat.totient (g / d) : ℝ) := by
      conv_lhs => rw [hgd]
      rw [Nat.totient_mul hcop, Nat.cast_mul]
    have htot_h : (Nat.totient (g / d) : ℝ) = ∏ p ∈ (g / d).primeFactors, ((p : ℝ) - 1) := by
      conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hsq_h]
      exact totient_prod_primes fun p hp => Nat.prime_of_mem_primeFactors hp
    rw [htot_g, htot_h, Finset.prod_div_distrib, Finset.prod_const_one]; ring
  rw [Finset.sum_congr rfl hstep, ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hsum_inj : ∑ g ∈ (u.divisors).filter (fun g => ¬ 2 ∣ g ∧ Squarefree g ∧ d ∣ g),
      (∏ p ∈ (g / d).primeFactors, (1 / ((p : ℝ) - 1))) ≤
      ∑ T ∈ S_u.powerset, ∏ p ∈ T, (1 / ((p : ℝ) - 1)) := by
    have hinj : Set.InjOn (fun g => (g / d).primeFactors)
        (((u.divisors).filter (fun g => ¬ 2 ∣ g ∧ Squarefree g ∧ d ∣ g) : Finset ℕ) : Set ℕ) := by
      intro g₁ hg₁ g₂ hg₂ heq
      dsimp only at heq
      have h1 := Finset.mem_filter.mp hg₁
      have h2 := Finset.mem_filter.mp hg₂
      have hsq1 : Squarefree (g₁ / d) := (Nat.squarefree_mul_iff.mp ((Nat.mul_div_cancel' h1.2.2.2).symm ▸ h1.2.2.1)).2.2
      have hsq2 : Squarefree (g₂ / d) := (Nat.squarefree_mul_iff.mp ((Nat.mul_div_cancel' h2.2.2.2).symm ▸ h2.2.2.1)).2.2
      have hdiv_eq : g₁ / d = g₂ / d := by
        rw [← Nat.prod_primeFactors_of_squarefree hsq1, ← Nat.prod_primeFactors_of_squarefree hsq2, heq]
      rw [← Nat.mul_div_cancel' h1.2.2.2, ← Nat.mul_div_cancel' h2.2.2.2, hdiv_eq]
    have himg : ((u.divisors).filter (fun g => ¬ 2 ∣ g ∧ Squarefree g ∧ d ∣ g)).image
        (fun g => (g / d).primeFactors) ⊆ S_u.powerset := by
      intro T hT
      rw [Finset.mem_image] at hT
      rcases hT with ⟨g, hg, rfl⟩
      have hg' := Finset.mem_filter.mp hg
      rw [Finset.mem_powerset]
      intro p hp
      have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hpd : p ∣ g / d := Nat.dvd_of_mem_primeFactors hp
      have hpg : p ∣ g := dvd_trans hpd (Nat.div_dvd_of_dvd hg'.2.2.2)
      have hpu : p ∣ u := dvd_trans hpg (Nat.dvd_of_mem_divisors hg'.1)
      have hpne2 : p ≠ 2 := fun h => hg'.2.1 (h ▸ hpg)
      exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpr, hpu, by omega⟩, lt_of_le_of_ne hpr.two_le hpne2.symm⟩
    rw [← Finset.sum_image (f := fun T : Finset ℕ => ∏ p ∈ T, (1 / ((p : ℝ) - 1))) hinj]
    exact Finset.sum_le_sum_of_subset_of_nonneg himg fun T hT _ =>
      Finset.prod_nonneg fun p hp => by
        have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp (Finset.mem_powerset.mp hT hp)).2
        exact div_nonneg zero_le_one (by linarith)
  have hexpand : ∑ T ∈ S_u.powerset, ∏ p ∈ T, (1 / ((p : ℝ) - 1)) =
      ∏ p ∈ S_u, ((p : ℝ) / ((p : ℝ) - 1)) := by
    rw [← prod_one_add_eq_sum_powerset S_u (fun p : ℕ => 1 / ((p : ℝ) - 1))]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2
    have hne : (p : ℝ) - 1 ≠ 0 := by linarith
    field_simp [hne]; ring
  have hprod_le := prod_q_div_q_sub_one_le S_u fun p hp =>
    (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).two_le
  have hcard : (S_u.card : ℝ) ≤ (u.primeFactors.card : ℝ) := by
    exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
  linarith

private lemma sum_odd_sqf_prod_le {Y : ℕ} {f : ℕ → ℝ} (hf : ∀ p ∈ oddPrimes Y, 0 ≤ f p) :
    ∑ t ∈ (Finset.Icc 1 Y).filter (fun t => ¬ 2 ∣ t ∧ Squarefree t),
        (∏ p ∈ t.primeFactors, f p) ≤
      Real.exp (∑ p ∈ oddPrimes Y, f p) := by
  have hinj : Set.InjOn (fun t : ℕ => t.primeFactors)
      (((Finset.Icc 1 Y).filter (fun t => ¬ 2 ∣ t ∧ Squarefree t) : Finset ℕ) : Set ℕ) := by
    intro t₁ ht₁ t₂ ht₂ heq
    dsimp only at heq
    have h1 := (Finset.mem_filter.mp ht₁).2.2
    have h2 := (Finset.mem_filter.mp ht₂).2.2
    rw [← Nat.prod_primeFactors_of_squarefree h1, ← Nat.prod_primeFactors_of_squarefree h2, heq]
  have himg : ((Finset.Icc 1 Y).filter (fun t => ¬ 2 ∣ t ∧ Squarefree t)).image
      (fun t => t.primeFactors) ⊆ (oddPrimes Y).powerset := by
    intro S hS
    rw [Finset.mem_image] at hS
    rcases hS with ⟨t, ht, rfl⟩
    have ht' := Finset.mem_filter.mp ht
    exact (Finset.mem_filter.mp (odd_sqf_primeFactors_mem_oddPrimes
      (Finset.mem_Icc.mp ht'.1).2 ht'.2.1 ht'.2.2)).1
  calc ∑ t ∈ (Finset.Icc 1 Y).filter (fun t => ¬ 2 ∣ t ∧ Squarefree t), (∏ p ∈ t.primeFactors, f p)
      = ∑ S ∈ ((Finset.Icc 1 Y).filter (fun t => ¬ 2 ∣ t ∧ Squarefree t)).image (fun t => t.primeFactors),
          ∏ p ∈ S, f p := (Finset.sum_image (f := fun S : Finset ℕ => ∏ p ∈ S, f p) hinj).symm
    _ ≤ ∑ S ∈ (oddPrimes Y).powerset, ∏ p ∈ S, f p :=
        Finset.sum_le_sum_of_subset_of_nonneg himg fun S hS _ =>
          Finset.prod_nonneg fun p hp => hf p (Finset.mem_powerset.mp hS hp)
    _ = ∏ p ∈ oddPrimes Y, (1 + f p) := (prod_one_add_eq_sum_powerset (oddPrimes Y) f).symm
    _ ≤ Real.exp (∑ p ∈ oddPrimes Y, f p) := prod_one_add_le_exp_sum hf

private lemma singular_tail_caseA_bound {M R₀ K Y : ℕ} (hM1 : 1 ≤ M) (hR₀ : 1 ≤ R₀)
    (hM2K : M ^ 2 ≤ K) (hYR₀ : R₀ ≤ Y) :
    ∑ m ∈ Finset.Icc 1 M,
      ∑ r ∈ (Finset.Ioc R₀ Y).filter (fun r => ¬ 2 ∣ r ∧ Squarefree r ∧ Nat.gcd r (K - m ^ 2) ≤ M),
        |singTerm (K - m ^ 2) r| ≤
      4 * Real.exp 8 * (M : ℝ) / Real.sqrt (R₀ : ℝ) := by
  have hR₀pos : (0 : ℝ) < (R₀ : ℝ) := by exact_mod_cast hR₀
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
  let oddSqfM := (Finset.Icc 1 M).filter (fun g => ¬ 2 ∣ g ∧ Squarefree g)
  let oddSqfY := (Finset.Icc 1 Y).filter (fun t => ¬ 2 ∣ t ∧ Squarefree t)
  have hper_m : ∀ m ∈ Finset.Icc 1 M,
      ∑ r ∈ (Finset.Ioc R₀ Y).filter (fun r => ¬ 2 ∣ r ∧ Squarefree r ∧ Nat.gcd r (K - m ^ 2) ≤ M),
        |singTerm (K - m ^ 2) r| ≤
      (2 / Real.sqrt (R₀ : ℝ)) *
        (∑ g ∈ oddSqfM.filter (fun g => g ∣ K - m ^ 2), Real.sqrt (g : ℝ) / (Nat.totient g : ℝ)) *
        (∑ t ∈ oddSqfY, Real.sqrt (t : ℝ) / (Nat.totient t : ℝ) ^ 2) := by
    intro m _
    let u := K - m ^ 2
    let Rs := (Finset.Ioc R₀ Y).filter (fun r => ¬ 2 ∣ r ∧ Squarefree r ∧ Nat.gcd r u ≤ M)
    let Gt := (oddSqfM.filter (fun g => g ∣ u)) ×ˢ oddSqfY
    have hinj : Set.InjOn (fun r => (Nat.gcd r u, r / Nat.gcd r u)) (Rs : Set ℕ) := by
      intro r₁ _ r₂ _ heq
      have h1 : Nat.gcd r₁ u = Nat.gcd r₂ u := congrArg Prod.fst heq
      have h2 : r₁ / Nat.gcd r₁ u = r₂ / Nat.gcd r₂ u := congrArg Prod.snd heq
      rw [← Nat.mul_div_cancel' (Nat.gcd_dvd_left r₁ u),
          ← Nat.mul_div_cancel' (Nat.gcd_dvd_left r₂ u), h2, h1]
    have himg : Rs.image (fun r => (Nat.gcd r u, r / Nat.gcd r u)) ⊆ Gt := by
      intro p hp
      rw [Finset.mem_image] at hp
      rcases hp with ⟨r, hr, rfl⟩
      have hr' := Finset.mem_filter.mp hr
      have hrIoc := Finset.mem_Ioc.mp hr'.1
      have hfac := abs_singTerm_factor (u := u) hr'.2.1 hr'.2.2.1
      dsimp only at hfac
      have hgpos : 1 ≤ Nat.gcd r u := Nat.pos_of_ne_zero hfac.2.2.2.2.1.ne_zero
      have htpos : 1 ≤ r / Nat.gcd r u := Nat.pos_of_ne_zero hfac.2.2.2.2.2.2.1.ne_zero
      have htY : r / Nat.gcd r u ≤ Y := le_trans (Nat.div_le_self r _) hrIoc.2
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hgpos, hr'.2.2.2⟩, hfac.2.2.2.1, hfac.2.2.2.2.1⟩, hfac.1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨htpos, htY⟩, hfac.2.2.2.2.2.1, hfac.2.2.2.2.2.2.1⟩⟩
    have hpt : ∀ r ∈ Rs, |singTerm u r| ≤
        (2 / Real.sqrt (R₀ : ℝ)) *
          ((Real.sqrt ((Nat.gcd r u : ℕ) : ℝ) / (Nat.totient (Nat.gcd r u) : ℝ)) *
           (Real.sqrt ((r / Nat.gcd r u : ℕ) : ℝ) / (Nat.totient (r / Nat.gcd r u) : ℝ) ^ 2)) := by
      intro r hr
      have hr' := Finset.mem_filter.mp hr
      have hrR₀ : (R₀ : ℝ) < (r : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hr'.1).1
      have hfac := abs_singTerm_factor (u := u) hr'.2.1 hr'.2.2.1
      dsimp only at hfac
      rw [hfac.2.2.2.2.2.2.2]
      have hsqrt_gt : 1 ≤ Real.sqrt (r : ℝ) / Real.sqrt (R₀ : ℝ) := by
        rw [one_le_div (Real.sqrt_pos.mpr hR₀pos)]; exact Real.sqrt_le_sqrt hrR₀.le
      have hsqrt_mul : Real.sqrt (r : ℝ) = Real.sqrt ((Nat.gcd r u : ℕ) : ℝ) * Real.sqrt ((r / Nat.gcd r u : ℕ) : ℝ) := by
        have hrc : (r : ℝ) = ((Nat.gcd r u : ℕ) : ℝ) * ((r / Nat.gcd r u : ℕ) : ℝ) := by
          exact_mod_cast hfac.2.1
        rw [hrc, Real.sqrt_mul (Nat.cast_nonneg _)]
      calc 2 * (1 / (Nat.totient (Nat.gcd r u) : ℝ)) * (1 / (Nat.totient (r / Nat.gcd r u) : ℝ) ^ 2)
          = (2 * (1 / (Nat.totient (Nat.gcd r u) : ℝ)) * (1 / (Nat.totient (r / Nat.gcd r u) : ℝ) ^ 2)) * 1 := (mul_one _).symm
        _ ≤ (2 * (1 / (Nat.totient (Nat.gcd r u) : ℝ)) * (1 / (Nat.totient (r / Nat.gcd r u) : ℝ) ^ 2)) *
              (Real.sqrt (r : ℝ) / Real.sqrt (R₀ : ℝ)) :=
            mul_le_mul_of_nonneg_left hsqrt_gt (by positivity)
        _ = (2 / Real.sqrt (R₀ : ℝ)) *
              ((Real.sqrt ((Nat.gcd r u : ℕ) : ℝ) / (Nat.totient (Nat.gcd r u) : ℝ)) *
               (Real.sqrt ((r / Nat.gcd r u : ℕ) : ℝ) / (Nat.totient (r / Nat.gcd r u) : ℝ) ^ 2)) := by
            rw [hsqrt_mul]; ring
    calc ∑ r ∈ Rs, |singTerm u r|
        ≤ ∑ r ∈ Rs, (2 / Real.sqrt (R₀ : ℝ)) *
            ((Real.sqrt ((Nat.gcd r u : ℕ) : ℝ) / (Nat.totient (Nat.gcd r u) : ℝ)) *
             (Real.sqrt ((r / Nat.gcd r u : ℕ) : ℝ) / (Nat.totient (r / Nat.gcd r u) : ℝ) ^ 2)) :=
          Finset.sum_le_sum hpt
      _ = (2 / Real.sqrt (R₀ : ℝ)) *
            ∑ r ∈ Rs, (Real.sqrt ((Nat.gcd r u : ℕ) : ℝ) / (Nat.totient (Nat.gcd r u) : ℝ)) *
              (Real.sqrt ((r / Nat.gcd r u : ℕ) : ℝ) / (Nat.totient (r / Nat.gcd r u) : ℝ) ^ 2) := by
          rw [← Finset.mul_sum]
      _ = (2 / Real.sqrt (R₀ : ℝ)) *
            ∑ p ∈ Rs.image (fun r => (Nat.gcd r u, r / Nat.gcd r u)),
              (Real.sqrt (p.1 : ℝ) / (Nat.totient p.1 : ℝ)) * (Real.sqrt (p.2 : ℝ) / (Nat.totient p.2 : ℝ) ^ 2) := by
          rw [Finset.sum_image hinj]
      _ ≤ (2 / Real.sqrt (R₀ : ℝ)) *
            ∑ p ∈ Gt, (Real.sqrt (p.1 : ℝ) / (Nat.totient p.1 : ℝ)) *
              (Real.sqrt (p.2 : ℝ) / (Nat.totient p.2 : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ => by positivity) (by positivity)
      _ = (2 / Real.sqrt (R₀ : ℝ)) *
            (∑ g ∈ oddSqfM.filter (fun g => g ∣ u), Real.sqrt (g : ℝ) / (Nat.totient g : ℝ)) *
            (∑ t ∈ oddSqfY, Real.sqrt (t : ℝ) / (Nat.totient t : ℝ) ^ 2) := by
          dsimp only [Gt]; rw [Finset.sum_product]; dsimp only; rw [← Finset.sum_mul_sum, mul_assoc]
  -- Bound ∑ t ∈ oddSqfY, √t / φ(t)^2 ≤ exp 4
  have hsum_t : ∑ t ∈ oddSqfY, Real.sqrt (t : ℝ) / (Nat.totient t : ℝ) ^ 2 ≤ Real.exp 4 := by
    have hrew : ∀ t ∈ oddSqfY,
        Real.sqrt (t : ℝ) / (Nat.totient t : ℝ) ^ 2 =
          ∏ p ∈ t.primeFactors, (Real.sqrt (p : ℝ) / ((p : ℝ) - 1) ^ 2) := by
      intro t ht
      have hsq : Squarefree t := (Finset.mem_filter.mp ht).2.2
      have hprod_t : (t : ℝ) = ∏ p ∈ t.primeFactors, (p : ℝ) := by
        rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hsq]
      have hsqrt_t : Real.sqrt (t : ℝ) = ∏ p ∈ t.primeFactors, Real.sqrt (p : ℝ) := by
        rw [hprod_t]; exact Real.sqrt_prod _ fun _ _ => Nat.cast_nonneg _
      have htot_t : (Nat.totient t : ℝ) = ∏ p ∈ t.primeFactors, ((p : ℝ) - 1) := by
        conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hsq]
        exact totient_prod_primes fun p hp => Nat.prime_of_mem_primeFactors hp
      rw [hsqrt_t, htot_t, ← Finset.prod_pow, Finset.prod_div_distrib]
    rw [Finset.sum_congr rfl hrew]
    exact (sum_odd_sqf_prod_le (Y := Y) (f := fun p => Real.sqrt (p : ℝ) / ((p : ℝ) - 1) ^ 2)
      (fun _ _ => by positivity)).trans (Real.exp_le_exp.mpr (sum_sqrt_div_sub_one_sq_le _ fun p hp => (Finset.mem_filter.mp hp).2))
  -- Swap sum over m and g ∈ oddSqfM
  have hsum_mg : ∑ m ∈ Finset.Icc 1 M,
      ∑ g ∈ oddSqfM.filter (fun g => g ∣ K - m ^ 2), Real.sqrt (g : ℝ) / (Nat.totient g : ℝ) ≤
      2 * (M : ℝ) * Real.exp 4 := by
    have hswap : ∑ m ∈ Finset.Icc 1 M,
        ∑ g ∈ oddSqfM.filter (fun g => g ∣ K - m ^ 2), Real.sqrt (g : ℝ) / (Nat.totient g : ℝ) =
        ∑ g ∈ oddSqfM,
          (((Finset.Icc 1 M).filter (fun m => g ∣ K - m ^ 2)).card : ℝ) *
            (Real.sqrt (g : ℝ) / (Nat.totient g : ℝ)) := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [hswap]
    have hterm_g : ∀ g ∈ oddSqfM,
        (((Finset.Icc 1 M).filter (fun m => g ∣ K - m ^ 2)).card : ℝ) *
          (Real.sqrt (g : ℝ) / (Nat.totient g : ℝ)) ≤
        (2 * (M : ℝ)) * ∏ p ∈ g.primeFactors, ((2 : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) := by
      intro g hg
      have hg' := Finset.mem_filter.mp hg
      have hgIcc := Finset.mem_Icc.mp hg'.1
      have hsq : Squarefree g := hg'.2.2
      have hcard := SingleNMajorMainAndSieveL2Aux.card_Icc_quad_dvd_le_real M K g
        (by omega) hgIcc.2 hsq hM2K
      have hgpos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hgIcc.1
      have hprod_g : (2 : ℝ) ^ g.primeFactors.card * Real.sqrt (g : ℝ) / ((g : ℝ) * (Nat.totient g : ℝ)) =
          ∏ p ∈ g.primeFactors, ((2 : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) := by
        have h1 : (g : ℝ) = ∏ p ∈ g.primeFactors, (p : ℝ) := by
          rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hsq]
        have hsqrt : Real.sqrt (g : ℝ) = ∏ p ∈ g.primeFactors, Real.sqrt (p : ℝ) := by
          rw [h1]; exact Real.sqrt_prod _ fun _ _ => Nat.cast_nonneg _
        have htot : (Nat.totient g : ℝ) = ∏ p ∈ g.primeFactors, ((p : ℝ) - 1) := by
          conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hsq]
          exact totient_prod_primes fun p hp => Nat.prime_of_mem_primeFactors hp
        have h2pow : (2 : ℝ) ^ g.primeFactors.card = ∏ _p ∈ g.primeFactors, (2 : ℝ) := by
          rw [Finset.prod_const]
        have hg_sq : Real.sqrt (g : ℝ) * Real.sqrt (g : ℝ) = (g : ℝ) := Real.mul_self_sqrt hgpos.le
        have hsr_ne : Real.sqrt (g : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hgpos).ne'
        rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, ← h2pow, ← hsqrt, ← htot]
        have htot_ne : (Nat.totient g : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hgIcc.1).ne'
        field_simp [hsr_ne, htot_ne]
        rw [sq, hg_sq]
      calc (((Finset.Icc 1 M).filter (fun m => g ∣ K - m ^ 2)).card : ℝ) *
              (Real.sqrt (g : ℝ) / (Nat.totient g : ℝ))
          ≤ (2 * (M : ℝ) * (2 : ℝ) ^ g.primeFactors.card / (g : ℝ)) *
              (Real.sqrt (g : ℝ) / (Nat.totient g : ℝ)) :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = (2 * (M : ℝ)) * ((2 : ℝ) ^ g.primeFactors.card * Real.sqrt (g : ℝ) / ((g : ℝ) * (Nat.totient g : ℝ))) := by
            ring
        _ = (2 * (M : ℝ)) * ∏ p ∈ g.primeFactors, ((2 : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) := by
            rw [hprod_g]
    calc ∑ g ∈ oddSqfM, (((Finset.Icc 1 M).filter (fun m => g ∣ K - m ^ 2)).card : ℝ) *
            (Real.sqrt (g : ℝ) / (Nat.totient g : ℝ))
        ≤ ∑ g ∈ oddSqfM, (2 * (M : ℝ)) * ∏ p ∈ g.primeFactors, ((2 : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) :=
          Finset.sum_le_sum hterm_g
      _ = (2 * (M : ℝ)) * ∑ g ∈ oddSqfM, ∏ p ∈ g.primeFactors, ((2 : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) := by
          rw [← Finset.mul_sum]
      _ ≤ (2 * (M : ℝ)) * Real.exp (∑ p ∈ oddPrimes M, (2 : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) :=
          mul_le_mul_of_nonneg_left (sum_odd_sqf_prod_le fun p hp => by
            have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.2
            exact div_nonneg (by norm_num) (mul_nonneg (Real.sqrt_nonneg _) (by linarith))) (by positivity)
      _ ≤ (2 * (M : ℝ)) * Real.exp 4 :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (sum_two_div_sqrt_sub_one_le _ fun p hp => (Finset.mem_filter.mp hp).2)) (by positivity)
      _ = 2 * (M : ℝ) * Real.exp 4 := by ring
  calc ∑ m ∈ Finset.Icc 1 M,
        ∑ r ∈ (Finset.Ioc R₀ Y).filter (fun r => ¬ 2 ∣ r ∧ Squarefree r ∧ Nat.gcd r (K - m ^ 2) ≤ M),
          |singTerm (K - m ^ 2) r|
      ≤ ∑ m ∈ Finset.Icc 1 M,
          (2 / Real.sqrt (R₀ : ℝ)) *
            (∑ g ∈ oddSqfM.filter (fun g => g ∣ K - m ^ 2), Real.sqrt (g : ℝ) / (Nat.totient g : ℝ)) *
            (∑ t ∈ oddSqfY, Real.sqrt (t : ℝ) / (Nat.totient t : ℝ) ^ 2) :=
        Finset.sum_le_sum hper_m
    _ = (2 / Real.sqrt (R₀ : ℝ)) * (∑ t ∈ oddSqfY, Real.sqrt (t : ℝ) / (Nat.totient t : ℝ) ^ 2) *
          ∑ m ∈ Finset.Icc 1 M,
            ∑ g ∈ oddSqfM.filter (fun g => g ∣ K - m ^ 2), Real.sqrt (g : ℝ) / (Nat.totient g : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => by ring
    _ ≤ (2 / Real.sqrt (R₀ : ℝ)) * Real.exp 4 * (2 * (M : ℝ) * Real.exp 4) := by
        have h1 : (2 / Real.sqrt (R₀ : ℝ)) * (∑ t ∈ oddSqfY, Real.sqrt (t : ℝ) / (Nat.totient t : ℝ) ^ 2) ≤
            (2 / Real.sqrt (R₀ : ℝ)) * Real.exp 4 :=
          mul_le_mul_of_nonneg_left hsum_t (by positivity)
        exact mul_le_mul h1 hsum_mg
          (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
    _ = 4 * Real.exp 8 * (M : ℝ) / Real.sqrt (R₀ : ℝ) := by
        have h8 : Real.exp 4 * Real.exp 4 = Real.exp 8 := by rw [← Real.exp_add]; norm_num
        calc (2 / Real.sqrt (R₀ : ℝ)) * Real.exp 4 * (2 * (M : ℝ) * Real.exp 4)
            = 4 * (Real.exp 4 * Real.exp 4) * (M : ℝ) / Real.sqrt (R₀ : ℝ) := by ring
          _ = 4 * Real.exp 8 * (M : ℝ) / Real.sqrt (R₀ : ℝ) := by rw [h8]

private lemma singular_tail_caseB_bound {N M R₀ K Y : ℕ} (hN10 : 10 ≤ N) (hM1 : 1 ≤ M)
    (hM2K : M ^ 2 < K) (hKN : K ≤ N) :
    ∑ m ∈ Finset.Icc 1 M,
      ∑ r ∈ (Finset.Ioc R₀ Y).filter (fun r => ¬ 2 ∣ r ∧ Squarefree r ∧ M < Nat.gcd r (K - m ^ 2)),
        |singTerm (K - m ^ 2) r| ≤
      12 * Real.exp 4 * (Real.log (N : ℝ)) ^ 2 +
      48 * Real.exp 4 * Real.sqrt (M : ℝ) * Real.log (N : ℝ) +
      12 * Real.exp 12 * Real.sqrt (M : ℝ) * Real.log (N : ℝ) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
  have hlogN1 : (1 : ℝ) ≤ Real.log (N : ℝ) := by
    have h1 : Real.exp 1 ≤ (N : ℝ) := by
      have : (10 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN10
      linarith [Real.exp_one_lt_d9]
    have h2 := Real.log_le_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at h2
  let oddSqfY := (Finset.Icc 1 Y).filter (fun t => ¬ 2 ∣ t ∧ Squarefree t)
  -- Sum over t ∈ oddSqfY of 1 / φ(t)^2 ≤ exp 4
  have hsum_t : ∑ t ∈ oddSqfY, (1 : ℝ) / (Nat.totient t : ℝ) ^ 2 ≤ Real.exp 4 := by
    have hle : ∑ t ∈ oddSqfY, (1 : ℝ) / (Nat.totient t : ℝ) ^ 2 ≤
        ∑ t ∈ oddSqfY, Real.sqrt (t : ℝ) / (Nat.totient t : ℝ) ^ 2 := by
      refine Finset.sum_le_sum fun t ht => ?_
      have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp ht).1).1
      have hsr : 1 ≤ Real.sqrt (t : ℝ) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt ht1
      exact div_le_div_of_nonneg_right hsr (sq_nonneg _)
    have hrew : ∀ t ∈ oddSqfY,
        Real.sqrt (t : ℝ) / (Nat.totient t : ℝ) ^ 2 =
          ∏ p ∈ t.primeFactors, (Real.sqrt (p : ℝ) / ((p : ℝ) - 1) ^ 2) := by
      intro t ht
      have hsq : Squarefree t := (Finset.mem_filter.mp ht).2.2
      have hprod_t : (t : ℝ) = ∏ p ∈ t.primeFactors, (p : ℝ) := by
        rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hsq]
      have hsqrt_t : Real.sqrt (t : ℝ) = ∏ p ∈ t.primeFactors, Real.sqrt (p : ℝ) := by
        rw [hprod_t]; exact Real.sqrt_prod _ fun _ _ => Nat.cast_nonneg _
      have htot_t : (Nat.totient t : ℝ) = ∏ p ∈ t.primeFactors, ((p : ℝ) - 1) := by
        conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hsq]
        exact totient_prod_primes fun p hp => Nat.prime_of_mem_primeFactors hp
      rw [hsqrt_t, htot_t, ← Finset.prod_pow, Finset.prod_div_distrib]
    have hbound : ∑ t ∈ oddSqfY, Real.sqrt (t : ℝ) / (Nat.totient t : ℝ) ^ 2 ≤ Real.exp 4 := by
      rw [Finset.sum_congr rfl hrew]
      exact (sum_odd_sqf_prod_le (Y := Y)
        (f := fun p => Real.sqrt (p : ℝ) / ((p : ℝ) - 1) ^ 2) (fun _ _ => by positivity)).trans
        (Real.exp_le_exp.mpr (sum_sqrt_div_sub_one_sq_le _ fun p hp => (Finset.mem_filter.mp hp).2))
    exact hle.trans hbound
  -- Reduce sum over r to 2 * exp 4 * ∑ m, ∑_{g | u, odd sqf, g > M} 1/φ(g)
  have hred_m : ∀ m ∈ Finset.Icc 1 M,
      ∑ r ∈ (Finset.Ioc R₀ Y).filter (fun r => ¬ 2 ∣ r ∧ Squarefree r ∧ M < Nat.gcd r (K - m ^ 2)),
        |singTerm (K - m ^ 2) r| ≤
      2 * Real.exp 4 *
        ∑ g ∈ ((K - m ^ 2).divisors).filter (fun g => ¬ 2 ∣ g ∧ Squarefree g ∧ M < g),
          (1 : ℝ) / (Nat.totient g : ℝ) := by
    intro m hm
    let u := K - m ^ 2
    have hu1 : 1 ≤ u := by
      have hm2 : m ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left (Finset.mem_Icc.mp hm).2 2
      omega
    let Rs := (Finset.Ioc R₀ Y).filter (fun r => ¬ 2 ∣ r ∧ Squarefree r ∧ M < Nat.gcd r u)
    let Gs := u.divisors.filter (fun g => ¬ 2 ∣ g ∧ Squarefree g ∧ M < g)
    have hinj : Set.InjOn (fun r => (Nat.gcd r u, r / Nat.gcd r u)) (Rs : Set ℕ) := by
      intro r₁ _ r₂ _ heq
      have h1 : Nat.gcd r₁ u = Nat.gcd r₂ u := congrArg Prod.fst heq
      have h2 : r₁ / Nat.gcd r₁ u = r₂ / Nat.gcd r₂ u := congrArg Prod.snd heq
      rw [← Nat.mul_div_cancel' (Nat.gcd_dvd_left r₁ u),
          ← Nat.mul_div_cancel' (Nat.gcd_dvd_left r₂ u), h2, h1]
    have himg : Rs.image (fun r => (Nat.gcd r u, r / Nat.gcd r u)) ⊆ Gs ×ˢ oddSqfY := by
      intro p hp
      rw [Finset.mem_image] at hp
      rcases hp with ⟨r, hr, rfl⟩
      have hr' := Finset.mem_filter.mp hr
      have hrIoc := Finset.mem_Ioc.mp hr'.1
      have hfac := abs_singTerm_factor (u := u) hr'.2.1 hr'.2.2.1
      dsimp only at hfac
      have htpos : 1 ≤ r / Nat.gcd r u := Nat.pos_of_ne_zero hfac.2.2.2.2.2.2.1.ne_zero
      have htY : r / Nat.gcd r u ≤ Y := le_trans (Nat.div_le_self r _) hrIoc.2
      exact Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hfac.1, by omega⟩, hfac.2.2.2.1, hfac.2.2.2.2.1, hr'.2.2.2⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨htpos, htY⟩, hfac.2.2.2.2.2.1, hfac.2.2.2.2.2.2.1⟩⟩
    have hpt : ∀ r ∈ Rs, |singTerm u r| =
        2 * ((1 / (Nat.totient (Nat.gcd r u) : ℝ)) * (1 / (Nat.totient (r / Nat.gcd r u) : ℝ) ^ 2)) := by
      intro r hr
      have hr' := Finset.mem_filter.mp hr
      have hfac := abs_singTerm_factor (u := u) hr'.2.1 hr'.2.2.1
      dsimp only at hfac
      rw [hfac.2.2.2.2.2.2.2]; ring
    calc ∑ r ∈ Rs, |singTerm u r|
        = 2 * ∑ r ∈ Rs, (1 / (Nat.totient (Nat.gcd r u) : ℝ)) * (1 / (Nat.totient (r / Nat.gcd r u) : ℝ) ^ 2) := by
          rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum]
      _ = 2 * ∑ p ∈ Rs.image (fun r => (Nat.gcd r u, r / Nat.gcd r u)),
            (1 / (Nat.totient p.1 : ℝ)) * (1 / (Nat.totient p.2 : ℝ) ^ 2) := by
          rw [Finset.sum_image hinj]
      _ ≤ 2 * ∑ p ∈ Gs ×ˢ oddSqfY, (1 / (Nat.totient p.1 : ℝ)) * (1 / (Nat.totient p.2 : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ => by positivity) (by norm_num)
      _ = 2 * (∑ t ∈ oddSqfY, (1 : ℝ) / (Nat.totient t : ℝ) ^ 2) *
            ∑ g ∈ Gs, (1 : ℝ) / (Nat.totient g : ℝ) := by
          rw [Finset.sum_product]; dsimp only; rw [← Finset.sum_mul_sum]; ring
      _ ≤ 2 * Real.exp 4 * ∑ g ∈ Gs, (1 : ℝ) / (Nat.totient g : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_t (by norm_num))
            (Finset.sum_nonneg fun _ _ => by positivity)
  -- For each m, split Gs into three covering families B1 (p > M), B2 (√M < p ≤ M), B3 (d ≤ M, M^2 < d^3)
  let B2_set := (oddPrimes M).filter (fun p => M < p ^ 2)
  let B3_set := ((Finset.Icc 1 M).filter (fun d => ¬ 2 ∣ d ∧ Squarefree d ∧ M ^ 2 < d ^ 3))
  have hcover_m : ∀ m ∈ Finset.Icc 1 M,
      ∑ g ∈ ((K - m ^ 2).divisors).filter (fun g => ¬ 2 ∣ g ∧ Squarefree g ∧ M < g),
        (1 : ℝ) / (Nat.totient g : ℝ) ≤
      6 * (Real.log (N : ℝ)) ^ 2 / (M : ℝ) +
      (3 * Real.log (N : ℝ)) * (∑ p ∈ B2_set.filter (fun p => p ∣ K - m ^ 2), (1 : ℝ) / ((p : ℝ) - 1)) +
      (3 * Real.log (N : ℝ)) * (∑ d ∈ B3_set.filter (fun d => d ∣ K - m ^ 2), (1 : ℝ) / (Nat.totient d : ℝ)) := by
    intro m hm
    let u := K - m ^ 2
    have hu1 : 1 ≤ u := by
      have hm2 : m ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left (Finset.mem_Icc.mp hm).2 2
      omega
    have huN : u ≤ N := by omega
    have hu_card3 : (u.primeFactors.card : ℝ) + 1 ≤ 3 * Real.log (N : ℝ) := by
      linarith [primeFactors_card_le_two_log hu1 huN]
    let Gs := u.divisors.filter (fun g => ¬ 2 ∣ g ∧ Squarefree g ∧ M < g)
    let P1 := u.primeFactors.filter (fun p => 2 < p ∧ M < p)
    let P2 := B2_set.filter (fun p => p ∣ u)
    let D3 := B3_set.filter (fun d => d ∣ u)
    let cov1 := P1.biUnion fun p => u.divisors.filter (fun g => ¬ 2 ∣ g ∧ Squarefree g ∧ p ∣ g)
    let cov2 := P2.biUnion fun p => u.divisors.filter (fun g => ¬ 2 ∣ g ∧ Squarefree g ∧ p ∣ g)
    let cov3 := D3.biUnion fun d => u.divisors.filter (fun g => ¬ 2 ∣ g ∧ Squarefree g ∧ d ∣ g)
    have hsub : Gs ⊆ cov1 ∪ (cov2 ∪ cov3) := by
      intro g hg
      have hg' := Finset.mem_filter.mp hg
      have hgu : g ∣ u := Nat.dvd_of_mem_divisors hg'.1
      have hg_odd : ¬ 2 ∣ g := hg'.2.1
      have hg_sq : Squarefree g := hg'.2.2.1
      have hgM : M < g := hg'.2.2.2
      by_cases hbig : ∃ p ∈ g.primeFactors, M < p ^ 2
      · rcases hbig with ⟨p, hp, hp2M⟩
        have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
        have hpg : p ∣ g := Nat.dvd_of_mem_primeFactors hp
        have hpu : p ∣ u := dvd_trans hpg hgu
        have hp2lt : 2 < p := lt_of_le_of_ne hpr.two_le (fun h : 2 = p => hg_odd (h.symm ▸ hpg))
        by_cases hpM : M < p
        · apply Finset.mem_union_left
          exact Finset.mem_biUnion.mpr ⟨p,
            Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpr, hpu, by omega⟩, hp2lt, hpM⟩,
            Finset.mem_filter.mpr ⟨hg'.1, hg_odd, hg_sq, hpg⟩⟩
        · apply Finset.mem_union_right; apply Finset.mem_union_left
          exact Finset.mem_biUnion.mpr ⟨p,
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
              ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hpr, hp2lt⟩, hp2M⟩, hpu⟩,
            Finset.mem_filter.mpr ⟨hg'.1, hg_odd, hg_sq, hpg⟩⟩
      · push Not at hbig
        obtain ⟨d, hdg, hdM, hd3⟩ := sqf_divisor_in_interval hg_sq hM1 hgM hbig
        have hdu : d ∣ u := dvd_trans hdg hgu
        have hd_odd : ¬ 2 ∣ d := fun h => hg_odd (dvd_trans h hdg)
        have hd_sq : Squarefree d := hg_sq.squarefree_of_dvd hdg
        have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd_sq.ne_zero
        apply Finset.mem_union_right; apply Finset.mem_union_right
        exact Finset.mem_biUnion.mpr ⟨d,
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd1, hdM⟩, hd_odd, hd_sq, hd3⟩, hdu⟩,
          Finset.mem_filter.mpr ⟨hg'.1, hg_odd, hg_sq, hdg⟩⟩
    have hcov1 : ∑ g ∈ cov1, (1 : ℝ) / (Nat.totient g : ℝ) ≤ 6 * (Real.log (N : ℝ)) ^ 2 / (M : ℝ) := by
      have h1 := SingleNMajorMainAndSieveL2Aux.sum_biUnion_le_of_nonneg (s := P1)
        (t := fun p => u.divisors.filter (fun g => ¬ 2 ∣ g ∧ Squarefree g ∧ p ∣ g))
        (f := fun g => (1 : ℝ) / (Nat.totient g : ℝ)) (fun _ => by positivity)
      have h2 : ∀ p ∈ P1, ∑ g ∈ u.divisors.filter (fun g => ¬ 2 ∣ g ∧ Squarefree g ∧ p ∣ g),
          (1 : ℝ) / (Nat.totient g : ℝ) ≤ (3 * Real.log (N : ℝ)) / (M : ℝ) := by
        intro p hp
        have hp' := Finset.mem_filter.mp hp
        have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp'.1
        have hpu : p ∣ u := Nat.dvd_of_mem_primeFactors hp'.1
        have hpodd : ¬ 2 ∣ p := fun h => by
          have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hpr).mp h; omega
        have hb := sum_odd_sqf_dvd_inv_totient_le hu1 hpu hpodd hpr.squarefree
        have htot_p : (Nat.totient p : ℝ) = (p : ℝ) - 1 := by
          rw [Nat.totient_prime hpr, Nat.cast_sub hpr.one_le, Nat.cast_one]
        have hinv : 1 / (Nat.totient p : ℝ) ≤ 1 / (M : ℝ) := by
          rw [htot_p]
          refine div_le_div_of_nonneg_left zero_le_one hMpos ?_
          have : M + 1 ≤ p := hp'.2.2
          have : (M : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast this
          linarith
        calc ∑ g ∈ u.divisors.filter (fun g => ¬ 2 ∣ g ∧ Squarefree g ∧ p ∣ g), (1 : ℝ) / (Nat.totient g : ℝ)
            ≤ (1 / (Nat.totient p : ℝ)) * ((u.primeFactors.card : ℝ) + 1) := hb
          _ ≤ (1 / (M : ℝ)) * (3 * Real.log (N : ℝ)) :=
              mul_le_mul hinv hu_card3 (by positivity) (by positivity)
          _ = (3 * Real.log (N : ℝ)) / (M : ℝ) := by ring
      have hP1_card : (P1.card : ℝ) ≤ 2 * Real.log (N : ℝ) := by
        have hsubP : P1 ⊆ u.primeFactors := Finset.filter_subset _ _
        exact le_trans (by exact_mod_cast Finset.card_le_card hsubP) (primeFactors_card_le_two_log hu1 huN)
      calc ∑ g ∈ cov1, (1 : ℝ) / (Nat.totient g : ℝ)
          ≤ ∑ p ∈ P1, ∑ g ∈ u.divisors.filter (fun g => ¬ 2 ∣ g ∧ Squarefree g ∧ p ∣ g),
              (1 : ℝ) / (Nat.totient g : ℝ) := h1
        _ ≤ ∑ _p ∈ P1, (3 * Real.log (N : ℝ)) / (M : ℝ) := Finset.sum_le_sum h2
        _ = (P1.card : ℝ) * ((3 * Real.log (N : ℝ)) / (M : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 * Real.log (N : ℝ)) * ((3 * Real.log (N : ℝ)) / (M : ℝ)) :=
            mul_le_mul_of_nonneg_right hP1_card (by positivity)
        _ = 6 * (Real.log (N : ℝ)) ^ 2 / (M : ℝ) := by ring
    have hcov2 : ∑ g ∈ cov2, (1 : ℝ) / (Nat.totient g : ℝ) ≤
        (3 * Real.log (N : ℝ)) * ∑ p ∈ P2, (1 : ℝ) / ((p : ℝ) - 1) := by
      have h1 := SingleNMajorMainAndSieveL2Aux.sum_biUnion_le_of_nonneg (s := P2)
        (t := fun p => u.divisors.filter (fun g => ¬ 2 ∣ g ∧ Squarefree g ∧ p ∣ g))
        (f := fun g => (1 : ℝ) / (Nat.totient g : ℝ)) (fun _ => by positivity)
      have h2 : ∀ p ∈ P2, ∑ g ∈ u.divisors.filter (fun g => ¬ 2 ∣ g ∧ Squarefree g ∧ p ∣ g),
          (1 : ℝ) / (Nat.totient g : ℝ) ≤ (3 * Real.log (N : ℝ)) * ((1 : ℝ) / ((p : ℝ) - 1)) := by
        intro p hp
        have hp' := Finset.mem_filter.mp hp
        have hpr_info := (Finset.mem_filter.mp (Finset.mem_filter.mp hp'.1).1).2
        have hpodd : ¬ 2 ∣ p := fun h => by
          have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hpr_info.1).mp h; omega
        have hb := sum_odd_sqf_dvd_inv_totient_le hu1 hp'.2 hpodd hpr_info.1.squarefree
        have htot_p : (Nat.totient p : ℝ) = (p : ℝ) - 1 := by
          rw [Nat.totient_prime hpr_info.1, Nat.cast_sub hpr_info.1.one_le, Nat.cast_one]
        rw [htot_p] at hb
        calc ∑ g ∈ u.divisors.filter (fun g => ¬ 2 ∣ g ∧ Squarefree g ∧ p ∣ g), (1 : ℝ) / (Nat.totient g : ℝ)
            ≤ (1 / ((p : ℝ) - 1)) * ((u.primeFactors.card : ℝ) + 1) := hb
          _ ≤ (1 / ((p : ℝ) - 1)) * (3 * Real.log (N : ℝ)) :=
              mul_le_mul_of_nonneg_left hu_card3 (by
                have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr_info.2
                exact div_nonneg zero_le_one (by linarith))
          _ = (3 * Real.log (N : ℝ)) * (1 / ((p : ℝ) - 1)) := mul_comm _ _
      exact h1.trans ((Finset.sum_le_sum h2).trans_eq (Finset.mul_sum _ _ _).symm)
    have hcov3 : ∑ g ∈ cov3, (1 : ℝ) / (Nat.totient g : ℝ) ≤
        (3 * Real.log (N : ℝ)) * ∑ d ∈ D3, (1 : ℝ) / (Nat.totient d : ℝ) := by
      have h1 := SingleNMajorMainAndSieveL2Aux.sum_biUnion_le_of_nonneg (s := D3)
        (t := fun d => u.divisors.filter (fun g => ¬ 2 ∣ g ∧ Squarefree g ∧ d ∣ g))
        (f := fun g => (1 : ℝ) / (Nat.totient g : ℝ)) (fun _ => by positivity)
      have h2 : ∀ d ∈ D3, ∑ g ∈ u.divisors.filter (fun g => ¬ 2 ∣ g ∧ Squarefree g ∧ d ∣ g),
          (1 : ℝ) / (Nat.totient g : ℝ) ≤ (3 * Real.log (N : ℝ)) * ((1 : ℝ) / (Nat.totient d : ℝ)) := by
        intro d hd
        have hd' := Finset.mem_filter.mp hd
        have hdB := Finset.mem_filter.mp hd'.1
        have hb := sum_odd_sqf_dvd_inv_totient_le hu1 hd'.2 hdB.2.1 hdB.2.2.1
        calc ∑ g ∈ u.divisors.filter (fun g => ¬ 2 ∣ g ∧ Squarefree g ∧ d ∣ g), (1 : ℝ) / (Nat.totient g : ℝ)
            ≤ (1 / (Nat.totient d : ℝ)) * ((u.primeFactors.card : ℝ) + 1) := hb
          _ ≤ (1 / (Nat.totient d : ℝ)) * (3 * Real.log (N : ℝ)) :=
              mul_le_mul_of_nonneg_left hu_card3 (by positivity)
          _ = (3 * Real.log (N : ℝ)) * (1 / (Nat.totient d : ℝ)) := mul_comm _ _
      exact h1.trans ((Finset.sum_le_sum h2).trans_eq (Finset.mul_sum _ _ _).symm)
    have hmono := Finset.sum_le_sum_of_subset_of_nonneg (f := fun g => (1 : ℝ) / (Nat.totient g : ℝ))
      hsub fun _ _ _ => by positivity
    have hu12 := SingleNMajorMainAndSieveL2Aux.sum_union_le_of_nonneg (s := cov1) (t := cov2 ∪ cov3)
      (f := fun g => (1 : ℝ) / (Nat.totient g : ℝ)) (fun _ => by positivity)
    have hu23 := SingleNMajorMainAndSieveL2Aux.sum_union_le_of_nonneg (s := cov2) (t := cov3)
      (f := fun g => (1 : ℝ) / (Nat.totient g : ℝ)) (fun _ => by positivity)
    linarith
  -- Bound the three summed-over-m parts:
  -- Part B1: ∑_{m=1}^M 6 (log N)^2 / M = 6 (log N)^2
  have hB1 : ∑ _m ∈ Finset.Icc 1 M, 6 * (Real.log (N : ℝ)) ^ 2 / (M : ℝ) = 6 * (Real.log (N : ℝ)) ^ 2 := by
    rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    field_simp [hMpos.ne']
  -- Part B2: ∑ m, ∑_{p ∈ B2, p | K - m^2} 1/(p-1) ≤ 8 √M
  have hB2 : ∑ m ∈ Finset.Icc 1 M, ∑ p ∈ B2_set.filter (fun p => p ∣ K - m ^ 2), (1 : ℝ) / ((p : ℝ) - 1) ≤
      8 * Real.sqrt (M : ℝ) := by
    have hswap : ∑ m ∈ Finset.Icc 1 M, ∑ p ∈ B2_set.filter (fun p => p ∣ K - m ^ 2), (1 : ℝ) / ((p : ℝ) - 1) =
        ∑ p ∈ B2_set, (((Finset.Icc 1 M).filter (fun m => p ∣ K - m ^ 2)).card : ℝ) * (1 / ((p : ℝ) - 1)) := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [hswap]
    have hL1 : 1 ≤ Nat.sqrt M := Nat.sqrt_pos.mpr hM1
    have hsub_Icc : B2_set ⊆ Finset.Icc (Nat.sqrt M + 1) M := by
      intro p hp
      have hp' := Finset.mem_filter.mp hp
      have hpM := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp'.1).1).2
      have hgt : Nat.sqrt M < p := by
        by_contra hle; push Not at hle
        have hsq1 : p ^ 2 ≤ (Nat.sqrt M) ^ 2 := Nat.pow_le_pow_left hle 2
        have hsq2 : (Nat.sqrt M) ^ 2 ≤ M := by simpa [sq] using Nat.sqrt_le M
        omega
      exact Finset.mem_Icc.mpr ⟨by omega, hpM⟩
    have hpt : ∀ p ∈ B2_set,
        (((Finset.Icc 1 M).filter (fun m => p ∣ K - m ^ 2)).card : ℝ) * (1 / ((p : ℝ) - 1)) ≤
        (4 * (M : ℝ)) * (1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
      intro p hp
      have hp' := Finset.mem_filter.mp hp
      have hp_op := Finset.mem_filter.mp hp'.1
      have hpr : p.Prime := hp_op.2.1
      have hpIcc := Finset.mem_Icc.mp hp_op.1
      have hcard := SingleNMajorMainAndSieveL2Aux.card_Icc_quad_dvd_le_real M K p
        hpr.pos hpIcc.2 hpr.squarefree hM2K.le
      rw [hpr.primeFactors, Finset.card_singleton, pow_one] at hcard
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_op.2.2
      calc (((Finset.Icc 1 M).filter (fun m => p ∣ K - m ^ 2)).card : ℝ) * (1 / ((p : ℝ) - 1))
          ≤ (2 * (M : ℝ) * 2 / (p : ℝ)) * (1 / ((p : ℝ) - 1)) :=
            mul_le_mul_of_nonneg_right hcard (div_nonneg zero_le_one (by linarith))
        _ = (4 * (M : ℝ)) * (1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
            have hp0 : (p : ℝ) ≠ 0 := by linarith
            have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
            field_simp [hp0, hp1]; ring
    have hinv_sqrt : (1 : ℝ) / (Nat.sqrt M : ℝ) ≤ 2 / Real.sqrt (M : ℝ) := by
      have hLpos : (0 : ℝ) < (Nat.sqrt M : ℝ) := by exact_mod_cast hL1
      have hlt : M < (Nat.sqrt M + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt M
      have hltR : (M : ℝ) < ((Nat.sqrt M : ℝ) + 1) ^ 2 := by exact_mod_cast hlt
      have hsr : Real.sqrt (M : ℝ) ≤ (Nat.sqrt M : ℝ) + 1 := by
        have h1 := Real.sqrt_le_sqrt hltR.le
        rwa [Real.sqrt_sq (by positivity)] at h1
      have hLge1 : (1 : ℝ) ≤ (Nat.sqrt M : ℝ) := by exact_mod_cast hL1
      rw [div_le_div_iff₀ hLpos (Real.sqrt_pos.mpr hMpos)]
      nlinarith
    calc ∑ p ∈ B2_set, (((Finset.Icc 1 M).filter (fun m => p ∣ K - m ^ 2)).card : ℝ) * (1 / ((p : ℝ) - 1))
        ≤ ∑ p ∈ B2_set, (4 * (M : ℝ)) * (1 / ((p : ℝ) * ((p : ℝ) - 1))) := Finset.sum_le_sum hpt
      _ = (4 * (M : ℝ)) * ∑ p ∈ B2_set, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by rw [← Finset.mul_sum]
      _ ≤ (4 * (M : ℝ)) * ∑ k ∈ Finset.Icc (Nat.sqrt M + 1) M, (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub_Icc fun k hk _ => by
            have hk2 : (2 : ℝ) ≤ (k : ℝ) := by
              have := (Finset.mem_Icc.mp hk).1; exact_mod_cast (by omega : 2 ≤ k)
            exact div_nonneg zero_le_one (mul_nonneg (by linarith) (by linarith))) (by positivity)
      _ ≤ (4 * (M : ℝ)) * (1 / (Nat.sqrt M : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_inv_k_mul_k_sub_one_le (Nat.sqrt M) M hL1) (by positivity)
      _ ≤ (4 * (M : ℝ)) * (2 / Real.sqrt (M : ℝ)) :=
          mul_le_mul_of_nonneg_left hinv_sqrt (by positivity)
      _ = 8 * Real.sqrt (M : ℝ) := by
          have hsqM : Real.sqrt (M : ℝ) ^ 2 = (M : ℝ) := Real.sq_sqrt hMpos.le
          have hsne : Real.sqrt (M : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hMpos).ne'
          field_simp [hsne]; nlinarith [hsqM]
  -- Part B3: ∑ m, ∑_{d ∈ B3, d | K - m^2} 1/φ(d) ≤ 2 * exp 8 * √M
  have hB3 : ∑ m ∈ Finset.Icc 1 M, ∑ d ∈ B3_set.filter (fun d => d ∣ K - m ^ 2), (1 : ℝ) / (Nat.totient d : ℝ) ≤
      2 * Real.exp 8 * Real.sqrt (M : ℝ) := by
    have hswap : ∑ m ∈ Finset.Icc 1 M, ∑ d ∈ B3_set.filter (fun d => d ∣ K - m ^ 2), (1 : ℝ) / (Nat.totient d : ℝ) =
        ∑ d ∈ B3_set, (((Finset.Icc 1 M).filter (fun m => d ∣ K - m ^ 2)).card : ℝ) * (1 / (Nat.totient d : ℝ)) := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [hswap]
    have hpt : ∀ d ∈ B3_set,
        (((Finset.Icc 1 M).filter (fun m => d ∣ K - m ^ 2)).card : ℝ) * (1 / (Nat.totient d : ℝ)) ≤
        (2 * Real.sqrt (M : ℝ)) *
          ∏ p ∈ d.primeFactors, ((2 : ℝ) / (Real.sqrt (Real.sqrt (p : ℝ)) * ((p : ℝ) - 1))) := by
      intro d hd
      have hd' := Finset.mem_filter.mp hd
      have hdIcc := Finset.mem_Icc.mp hd'.1
      have hsq : Squarefree d := hd'.2.2.1
      have hd3 : M ^ 2 < d ^ 3 := hd'.2.2.2
      have hcard := SingleNMajorMainAndSieveL2Aux.card_Icc_quad_dvd_le_real M K d
        (by omega) hdIcc.2 hsq hM2K.le
      have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hdIcc.1
      have hfr_le : Real.sqrt (M : ℝ) * Real.sqrt (Real.sqrt (d : ℝ)) ≤ (d : ℝ) := by
        have hM2d3 : (M : ℝ) ^ 2 ≤ (d : ℝ) ^ 3 := by exact_mod_cast hd3.le
        have hpow4 : (Real.sqrt (M : ℝ) * Real.sqrt (Real.sqrt (d : ℝ))) ^ 4 ≤ (d : ℝ) ^ 4 := by
          have h1 : (Real.sqrt (M : ℝ) * Real.sqrt (Real.sqrt (d : ℝ))) ^ 4 =
              (Real.sqrt (M : ℝ) ^ 2) ^ 2 * ((Real.sqrt (Real.sqrt (d : ℝ)) ^ 2) ^ 2) := by ring
          rw [h1, Real.sq_sqrt hMpos.le, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt hdpos.le]
          calc (M : ℝ) ^ 2 * (d : ℝ) ≤ (d : ℝ) ^ 3 * (d : ℝ) := mul_le_mul_of_nonneg_right hM2d3 hdpos.le
            _ = (d : ℝ) ^ 4 := by ring
        have hnn1 : 0 ≤ Real.sqrt (M : ℝ) * Real.sqrt (Real.sqrt (d : ℝ)) := by positivity
        by_contra hgt; push Not at hgt
        have := pow_lt_pow_left₀ hgt hdpos.le (by norm_num : 4 ≠ 0)
        linarith
      have hM_div_d : (M : ℝ) / (d : ℝ) ≤ Real.sqrt (M : ℝ) / Real.sqrt (Real.sqrt (d : ℝ)) := by
        rw [div_le_div_iff₀ hdpos (by positivity)]
        have hsqM : Real.sqrt (M : ℝ) * Real.sqrt (M : ℝ) = (M : ℝ) := Real.mul_self_sqrt hMpos.le
        calc (M : ℝ) * Real.sqrt (Real.sqrt (d : ℝ))
            = Real.sqrt (M : ℝ) * (Real.sqrt (M : ℝ) * Real.sqrt (Real.sqrt (d : ℝ))) := by rw [← mul_assoc, hsqM]
          _ ≤ Real.sqrt (M : ℝ) * (d : ℝ) := mul_le_mul_of_nonneg_left hfr_le (Real.sqrt_nonneg _)
      have hprod_d : (2 : ℝ) ^ d.primeFactors.card / (Real.sqrt (Real.sqrt (d : ℝ)) * (Nat.totient d : ℝ)) =
          ∏ p ∈ d.primeFactors, ((2 : ℝ) / (Real.sqrt (Real.sqrt (p : ℝ)) * ((p : ℝ) - 1))) := by
        have h1 : (d : ℝ) = ∏ p ∈ d.primeFactors, (p : ℝ) := by
          rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hsq]
        have hfr_d : Real.sqrt (Real.sqrt (d : ℝ)) = ∏ p ∈ d.primeFactors, Real.sqrt (Real.sqrt (p : ℝ)) := by
          rw [h1, Real.sqrt_prod _ fun _ _ => Nat.cast_nonneg _, Real.sqrt_prod _ fun _ _ => Real.sqrt_nonneg _]
        have htot : (Nat.totient d : ℝ) = ∏ p ∈ d.primeFactors, ((p : ℝ) - 1) := by
          conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hsq]
          exact totient_prod_primes fun p hp => Nat.prime_of_mem_primeFactors hp
        have h2pow : (2 : ℝ) ^ d.primeFactors.card = ∏ _p ∈ d.primeFactors, (2 : ℝ) := by
          rw [Finset.prod_const]
        rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, ← h2pow, ← hfr_d, ← htot]
      calc (((Finset.Icc 1 M).filter (fun m => d ∣ K - m ^ 2)).card : ℝ) * (1 / (Nat.totient d : ℝ))
          ≤ (2 * (M : ℝ) * (2 : ℝ) ^ d.primeFactors.card / (d : ℝ)) * (1 / (Nat.totient d : ℝ)) :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = 2 * ((M : ℝ) / (d : ℝ)) * ((2 : ℝ) ^ d.primeFactors.card / (Nat.totient d : ℝ)) := by ring
        _ ≤ 2 * (Real.sqrt (M : ℝ) / Real.sqrt (Real.sqrt (d : ℝ))) * ((2 : ℝ) ^ d.primeFactors.card / (Nat.totient d : ℝ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM_div_d (by norm_num)) (by positivity)
        _ = (2 * Real.sqrt (M : ℝ)) * ((2 : ℝ) ^ d.primeFactors.card / (Real.sqrt (Real.sqrt (d : ℝ)) * (Nat.totient d : ℝ))) := by
            ring
        _ = (2 * Real.sqrt (M : ℝ)) * ∏ p ∈ d.primeFactors, ((2 : ℝ) / (Real.sqrt (Real.sqrt (p : ℝ)) * ((p : ℝ) - 1))) := by
            rw [hprod_d]
    have hsubM : B3_set ⊆ (Finset.Icc 1 M).filter (fun d => ¬ 2 ∣ d ∧ Squarefree d) := by
      intro d hd
      have hd' := Finset.mem_filter.mp hd
      exact Finset.mem_filter.mpr ⟨hd'.1, hd'.2.1, hd'.2.2.1⟩
    calc ∑ d ∈ B3_set, (((Finset.Icc 1 M).filter (fun m => d ∣ K - m ^ 2)).card : ℝ) * (1 / (Nat.totient d : ℝ))
        ≤ ∑ d ∈ B3_set, (2 * Real.sqrt (M : ℝ)) *
            ∏ p ∈ d.primeFactors, ((2 : ℝ) / (Real.sqrt (Real.sqrt (p : ℝ)) * ((p : ℝ) - 1))) :=
          Finset.sum_le_sum hpt
      _ = (2 * Real.sqrt (M : ℝ)) * ∑ d ∈ B3_set,
            ∏ p ∈ d.primeFactors, ((2 : ℝ) / (Real.sqrt (Real.sqrt (p : ℝ)) * ((p : ℝ) - 1))) := by
          rw [← Finset.mul_sum]
      _ ≤ (2 * Real.sqrt (M : ℝ)) * ∑ d ∈ (Finset.Icc 1 M).filter (fun d => ¬ 2 ∣ d ∧ Squarefree d),
            ∏ p ∈ d.primeFactors, ((2 : ℝ) / (Real.sqrt (Real.sqrt (p : ℝ)) * ((p : ℝ) - 1))) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsubM fun _ _ _ =>
            Finset.prod_nonneg fun p hp => by
              have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
              exact div_nonneg (by norm_num) (mul_nonneg (Real.sqrt_nonneg _) (by linarith))) (by positivity)
      _ ≤ (2 * Real.sqrt (M : ℝ)) * Real.exp (∑ p ∈ oddPrimes M, (2 : ℝ) / (Real.sqrt (Real.sqrt (p : ℝ)) * ((p : ℝ) - 1))) :=
          mul_le_mul_of_nonneg_left (sum_odd_sqf_prod_le fun p hp => by
            have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.2
            exact div_nonneg (by norm_num) (mul_nonneg (Real.sqrt_nonneg _) (by linarith))) (by positivity)
      _ ≤ (2 * Real.sqrt (M : ℝ)) * Real.exp 8 :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (sum_two_div_fourth_root_sub_one_le _ fun p hp => (Finset.mem_filter.mp hp).2)) (by positivity)
      _ = 2 * Real.exp 8 * Real.sqrt (M : ℝ) := by ring
  -- Combine all three parts
  have hsum_G : ∑ m ∈ Finset.Icc 1 M,
      ∑ g ∈ ((K - m ^ 2).divisors).filter (fun g => ¬ 2 ∣ g ∧ Squarefree g ∧ M < g),
        (1 : ℝ) / (Nat.totient g : ℝ) ≤
      6 * (Real.log (N : ℝ)) ^ 2 +
      24 * Real.sqrt (M : ℝ) * Real.log (N : ℝ) +
      6 * Real.exp 8 * Real.sqrt (M : ℝ) * Real.log (N : ℝ) := by
    calc ∑ m ∈ Finset.Icc 1 M, _
        ≤ ∑ m ∈ Finset.Icc 1 M,
            (6 * (Real.log (N : ℝ)) ^ 2 / (M : ℝ) +
             (3 * Real.log (N : ℝ)) * (∑ p ∈ B2_set.filter (fun p => p ∣ K - m ^ 2), (1 : ℝ) / ((p : ℝ) - 1)) +
             (3 * Real.log (N : ℝ)) * (∑ d ∈ B3_set.filter (fun d => d ∣ K - m ^ 2), (1 : ℝ) / (Nat.totient d : ℝ))) :=
          Finset.sum_le_sum hcover_m
      _ = (∑ _m ∈ Finset.Icc 1 M, 6 * (Real.log (N : ℝ)) ^ 2 / (M : ℝ)) +
          (3 * Real.log (N : ℝ)) * (∑ m ∈ Finset.Icc 1 M, ∑ p ∈ B2_set.filter (fun p => p ∣ K - m ^ 2), (1 : ℝ) / ((p : ℝ) - 1)) +
          (3 * Real.log (N : ℝ)) * (∑ m ∈ Finset.Icc 1 M, ∑ d ∈ B3_set.filter (fun d => d ∣ K - m ^ 2), (1 : ℝ) / (Nat.totient d : ℝ)) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ 6 * (Real.log (N : ℝ)) ^ 2 +
          (3 * Real.log (N : ℝ)) * (8 * Real.sqrt (M : ℝ)) +
          (3 * Real.log (N : ℝ)) * (2 * Real.exp 8 * Real.sqrt (M : ℝ)) := by
          rw [hB1]
          have h2 := mul_le_mul_of_nonneg_left hB2 (by linarith : 0 ≤ 3 * Real.log (N : ℝ))
          have h3 := mul_le_mul_of_nonneg_left hB3 (by linarith : 0 ≤ 3 * Real.log (N : ℝ))
          linarith
      _ = 6 * (Real.log (N : ℝ)) ^ 2 + 24 * Real.sqrt (M : ℝ) * Real.log (N : ℝ) +
          6 * Real.exp 8 * Real.sqrt (M : ℝ) * Real.log (N : ℝ) := by ring
  calc ∑ m ∈ Finset.Icc 1 M,
        ∑ r ∈ (Finset.Ioc R₀ Y).filter (fun r => ¬ 2 ∣ r ∧ Squarefree r ∧ M < Nat.gcd r (K - m ^ 2)),
          |singTerm (K - m ^ 2) r|
      ≤ ∑ m ∈ Finset.Icc 1 M,
          2 * Real.exp 4 * ∑ g ∈ ((K - m ^ 2).divisors).filter (fun g => ¬ 2 ∣ g ∧ Squarefree g ∧ M < g),
            (1 : ℝ) / (Nat.totient g : ℝ) := Finset.sum_le_sum hred_m
    _ = (2 * Real.exp 4) * ∑ m ∈ Finset.Icc 1 M,
          ∑ g ∈ ((K - m ^ 2).divisors).filter (fun g => ¬ 2 ∣ g ∧ Squarefree g ∧ M < g),
            (1 : ℝ) / (Nat.totient g : ℝ) := by rw [← Finset.mul_sum]
    _ ≤ (2 * Real.exp 4) * (6 * (Real.log (N : ℝ)) ^ 2 + 24 * Real.sqrt (M : ℝ) * Real.log (N : ℝ) +
          6 * Real.exp 8 * Real.sqrt (M : ℝ) * Real.log (N : ℝ)) :=
        mul_le_mul_of_nonneg_left hsum_G (by positivity)
    _ = 12 * Real.exp 4 * (Real.log (N : ℝ)) ^ 2 +
        48 * Real.exp 4 * Real.sqrt (M : ℝ) * Real.log (N : ℝ) +
        12 * Real.exp 12 * Real.sqrt (M : ℝ) * Real.log (N : ℝ) := by
        have h12 : Real.exp 4 * Real.exp 8 = Real.exp 12 := by rw [← Real.exp_add]; norm_num
        calc (2 * Real.exp 4) * (6 * (Real.log (N : ℝ)) ^ 2 + 24 * Real.sqrt (M : ℝ) * Real.log (N : ℝ) +
              6 * Real.exp 8 * Real.sqrt (M : ℝ) * Real.log (N : ℝ))
            = 12 * Real.exp 4 * (Real.log (N : ℝ)) ^ 2 +
              48 * Real.exp 4 * Real.sqrt (M : ℝ) * Real.log (N : ℝ) +
              12 * (Real.exp 4 * Real.exp 8) * Real.sqrt (M : ℝ) * Real.log (N : ℝ) := by ring
          _ = _ := by rw [h12]

private lemma singular_tail_bound {φ : ℝ → ℝ} {Kφ0 : ℝ} (hKφ0 : 0 ≤ Kφ0)
    (hφbdd : ∀ x, |φ x| ≤ Kφ0)
    {N M R₀ K : ℕ} (hN10 : 10 ≤ N) (hKeq : N = 2 * K) (hM1 : 1 ≤ M) (hR₀ : 1 ≤ R₀)
    (hM2K : M ^ 2 < K) :
    |∑ m ∈ Finset.Icc 1 M, φ ((m : ℝ) / (M : ℝ)) *
        ((∑ r ∈ Finset.Icc 1 R₀, singTerm (K - m ^ 2) r) - S_gold_fn (N - 2 * m ^ 2))| ≤
      Kφ0 * (4 * Real.exp 8 * (M : ℝ) / Real.sqrt (R₀ : ℝ) +
        12 * Real.exp 4 * (Real.log (N : ℝ)) ^ 2 +
        48 * Real.exp 4 * Real.sqrt (M : ℝ) * Real.log (N : ℝ) +
        12 * Real.exp 12 * Real.sqrt (M : ℝ) * Real.log (N : ℝ)) := by
  have hKN : K ≤ N := by omega
  set B : ℝ := Kφ0 * (4 * Real.exp 8 * (M : ℝ) / Real.sqrt (R₀ : ℝ) +
      12 * Real.exp 4 * (Real.log (N : ℝ)) ^ 2 +
      48 * Real.exp 4 * Real.sqrt (M : ℝ) * Real.log (N : ℝ) +
      12 * Real.exp 12 * Real.sqrt (M : ℝ) * Real.log (N : ℝ))
  have hfin : ∀ Y : ℕ, R₀ ≤ Y →
      |∑ m ∈ Finset.Icc 1 M, φ ((m : ℝ) / (M : ℝ)) *
        ((∑ r ∈ Finset.Icc 1 R₀, singTerm (K - m ^ 2) r) -
          (∑ r ∈ Finset.Icc 1 Y, singTerm (K - m ^ 2) r))| ≤ B := by
    intro Y hYR₀
    have hIcc_split : ∀ u : ℕ,
        (∑ r ∈ Finset.Icc 1 R₀, singTerm u r) - (∑ r ∈ Finset.Icc 1 Y, singTerm u r) =
        -(∑ r ∈ Finset.Ioc R₀ Y, singTerm u r) := by
      intro u
      have hdisj : Disjoint (Finset.Icc 1 R₀) (Finset.Ioc R₀ Y) := by
        rw [Finset.disjoint_left]; intro r h1 h2
        have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Ioc.mp h2).1; omega
      have hunion : Finset.Icc 1 R₀ ∪ Finset.Ioc R₀ Y = Finset.Icc 1 Y := by
        ext r; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]; omega
      have hsum := Finset.sum_union hdisj (f := singTerm u)
      rw [hunion] at hsum; linarith
    have hsplit_r : ∀ m ∈ Finset.Icc 1 M,
        ∑ r ∈ Finset.Ioc R₀ Y, |singTerm (K - m ^ 2) r| =
        (∑ r ∈ (Finset.Ioc R₀ Y).filter (fun r => ¬ 2 ∣ r ∧ Squarefree r ∧ Nat.gcd r (K - m ^ 2) ≤ M),
          |singTerm (K - m ^ 2) r|) +
        (∑ r ∈ (Finset.Ioc R₀ Y).filter (fun r => ¬ 2 ∣ r ∧ Squarefree r ∧ M < Nat.gcd r (K - m ^ 2)),
          |singTerm (K - m ^ 2) r|) := by
      intro m _
      have h0 : ∑ r ∈ Finset.Ioc R₀ Y, |singTerm (K - m ^ 2) r| =
          ∑ r ∈ (Finset.Ioc R₀ Y).filter (fun r => ¬ 2 ∣ r ∧ Squarefree r), |singTerm (K - m ^ 2) r| := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun r _ => ?_
        by_cases h : ¬ 2 ∣ r ∧ Squarefree r
        · rw [if_pos h]
        · rw [if_neg h, singTerm_eq_prod_primes, if_neg h, abs_zero]
      rw [h0]
      have hp := Finset.sum_filter_add_sum_filter_not
        ((Finset.Ioc R₀ Y).filter (fun r => ¬ 2 ∣ r ∧ Squarefree r))
        (fun r => Nat.gcd r (K - m ^ 2) ≤ M) (fun r => |singTerm (K - m ^ 2) r|)
      rw [← hp]
      congr 1
      · refine Finset.sum_congr ?_ fun _ _ => rfl
        ext r; simp only [Finset.mem_filter]; tauto
      · refine Finset.sum_congr ?_ fun _ _ => rfl
        ext r; simp only [Finset.mem_filter, not_le]; tauto
    have hA := singular_tail_caseA_bound hM1 hR₀ hM2K.le hYR₀
    have hB := singular_tail_caseB_bound (R₀ := R₀) (Y := Y) hN10 hM1 hM2K hKN
    calc |∑ m ∈ Finset.Icc 1 M, φ ((m : ℝ) / (M : ℝ)) *
            ((∑ r ∈ Finset.Icc 1 R₀, singTerm (K - m ^ 2) r) -
              (∑ r ∈ Finset.Icc 1 Y, singTerm (K - m ^ 2) r))|
        ≤ ∑ m ∈ Finset.Icc 1 M, |φ ((m : ℝ) / (M : ℝ)) *
            ((∑ r ∈ Finset.Icc 1 R₀, singTerm (K - m ^ 2) r) -
              (∑ r ∈ Finset.Icc 1 Y, singTerm (K - m ^ 2) r))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ Finset.Icc 1 M, Kφ0 * ∑ r ∈ Finset.Ioc R₀ Y, |singTerm (K - m ^ 2) r| := by
          refine Finset.sum_le_sum fun m _ => ?_
          rw [hIcc_split, abs_mul, abs_neg]
          exact mul_le_mul (hφbdd _) (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _) hKφ0
      _ = Kφ0 * ∑ m ∈ Finset.Icc 1 M, ∑ r ∈ Finset.Ioc R₀ Y, |singTerm (K - m ^ 2) r| := by
          rw [← Finset.mul_sum]
      _ = Kφ0 * ((∑ m ∈ Finset.Icc 1 M, ∑ r ∈ (Finset.Ioc R₀ Y).filter
            (fun r => ¬ 2 ∣ r ∧ Squarefree r ∧ Nat.gcd r (K - m ^ 2) ≤ M), |singTerm (K - m ^ 2) r|) +
          (∑ m ∈ Finset.Icc 1 M, ∑ r ∈ (Finset.Ioc R₀ Y).filter
            (fun r => ¬ 2 ∣ r ∧ Squarefree r ∧ M < Nat.gcd r (K - m ^ 2)), |singTerm (K - m ^ 2) r|)) := by
          rw [Finset.sum_congr rfl hsplit_r, Finset.sum_add_distrib]
      _ ≤ B := by
          dsimp only [B]
          exact mul_le_mul_of_nonneg_left (by linarith) hKφ0
  have htend_sum : ∀ (s : Finset ℕ) (f : ℕ → ℕ → ℝ) (g : ℕ → ℝ),
      (∀ m ∈ s, Tendsto (fun Y => f m Y) atTop (𝓝 (g m))) →
      Tendsto (fun Y => ∑ m ∈ s, f m Y) atTop (𝓝 (∑ m ∈ s, g m)) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => intro _ _ _; simp [tendsto_const_nhds]
    | @insert a t hat ih =>
      intro f g hfg
      have heq : (fun Y => ∑ m ∈ insert a t, f m Y) = (fun Y => f a Y + ∑ m ∈ t, f m Y) := by
        ext Y; exact Finset.sum_insert hat
      rw [heq, Finset.sum_insert hat]
      exact (hfg a (Finset.mem_insert_self a t)).add
        (ih f g fun m hm => hfg m (Finset.mem_insert_of_mem hm))
  have htend : Tendsto (fun Y : ℕ =>
      |∑ m ∈ Finset.Icc 1 M, φ ((m : ℝ) / (M : ℝ)) *
        ((∑ r ∈ Finset.Icc 1 R₀, singTerm (K - m ^ 2) r) -
          (∑ r ∈ Finset.Icc 1 Y, singTerm (K - m ^ 2) r))|)
      atTop (𝓝 |∑ m ∈ Finset.Icc 1 M, φ ((m : ℝ) / (M : ℝ)) *
        ((∑ r ∈ Finset.Icc 1 R₀, singTerm (K - m ^ 2) r) - S_gold_fn (N - 2 * m ^ 2))|) := by
    refine Filter.Tendsto.abs ?_
    refine htend_sum _ _ _ fun m hm => ?_
    have hm2 : m ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left (Finset.mem_Icc.mp hm).2 2
    have hu1 : 1 ≤ K - m ^ 2 := by omega
    have h2u : 2 * (K - m ^ 2) = N - 2 * m ^ 2 := by omega
    have ht := tendsto_singular_trunc_sum hu1
    rw [h2u] at ht
    exact (tendsto_const_nhds.sub ht).const_mul _
  exact le_of_tendsto htend (Filter.eventually_ge_atTop R₀ |>.mono hfin)

/-! ## Section 7: Final assembly and main theorem -/

private lemma repl_terms_le_err {C_pois C_gal KW0 KW2 : ℝ}
    (hCpois : 0 < C_pois) (hCgal : 0 < C_gal) (hKW0 : 0 ≤ KW0) (hKW2 : 0 ≤ KW2)
    {N M R₀ : ℕ} (hNpos : (0 : ℝ) < (N : ℝ)) (hMpos : (0 : ℝ) < (M : ℝ))
    (hlog1 : (1 : ℝ) ≤ Real.log (N : ℝ)) (hsqrtM_ge1 : (1 : ℝ) ≤ Real.sqrt (M : ℝ))
    (hM2_le_sqrtN : (M : ℝ) ^ 2 ≤ Real.sqrt (N : ℝ)) (hR₀leM : R₀ ≤ M)
    (hR₀_le_X : (R₀ : ℝ) ≤ (M : ℝ) / (10 * Real.sqrt (Real.log (N : ℝ)))) :
    let Err : ℝ := (N : ℝ) * (Real.log (N : ℝ)) ^ ((5 : ℝ) / 4) * Real.sqrt (M : ℝ)
    C_pois * C_gal * (R₀ : ℝ) * Real.sqrt (R₀ : ℝ) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 / (M : ℝ) +
    4 * Real.sqrt 2 * C_pois * Real.sqrt C_gal * KW0 * (R₀ : ℝ) * (M : ℝ) * Real.sqrt (M : ℝ) *
      Real.sqrt (N : ℝ) * Real.log (N : ℝ) +
    (Real.sqrt 2 / 4) * C_pois * Real.sqrt C_gal * KW2 * (R₀ : ℝ) * Real.sqrt (R₀ : ℝ) * (N : ℝ) *
      Real.log (N : ℝ) / ((M : ℝ) * Real.sqrt (M : ℝ)) ≤
    (C_pois * C_gal + 8 * C_pois * Real.sqrt C_gal * KW0 + C_pois * Real.sqrt C_gal * KW2) * Err := by
  intro Err
  set L14 : ℝ := Real.sqrt (Real.sqrt (Real.log (N : ℝ)))
  have hL14_pos : 0 < L14 := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by linarith only [hlog1]))
  have hL14_ge1 : 1 ≤ L14 := by
    have h1 : 1 ≤ Real.sqrt (Real.log (N : ℝ)) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hlog1
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (Real.sqrt (Real.log (N : ℝ))) := Real.sqrt_le_sqrt h1
  have hL54_eq : (Real.log (N : ℝ)) ^ ((5 : ℝ) / 4) = Real.log (N : ℝ) * L14 := by
    have hL14_rpow : L14 = (Real.log (N : ℝ)) ^ ((1 : ℝ) / 4) := by
      dsimp only [L14]
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (by linarith only [hlog1])]; norm_num
    rw [hL14_rpow]
    conv_rhs => arg 1; rw [← Real.rpow_one (Real.log (N : ℝ))]
    rw [← Real.rpow_add (by linarith only [hlog1])]; norm_num
  have hRleM : (R₀ : ℝ) ≤ (M : ℝ) := by exact_mod_cast hR₀leM
  have hlog_le : Real.log (N : ℝ) ≤ (Real.log (N : ℝ)) ^ ((5 : ℝ) / 4) := by
    rw [hL54_eq]; exact le_mul_of_one_le_right (by linarith only [hlog1]) hL14_ge1
  have hT1 : (R₀ : ℝ) * Real.sqrt (R₀ : ℝ) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 / (M : ℝ) ≤ Err := by
    have hRle : (R₀ : ℝ) ≤ (M : ℝ) / Real.sqrt (Real.log (N : ℝ)) := by
      have hXle : (M : ℝ) / (10 * Real.sqrt (Real.log (N : ℝ))) ≤ (M : ℝ) / Real.sqrt (Real.log (N : ℝ)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hpos := mul_pos hMpos (Real.sqrt_pos.mpr (by linarith only [hlog1] : 0 < Real.log (N : ℝ)))
        linarith only [hpos]
      linarith only [hR₀_le_X, hXle]
    have hsrR : Real.sqrt (R₀ : ℝ) ≤ Real.sqrt (M : ℝ) / L14 := by
      have h := Real.sqrt_le_sqrt hRle
      rwa [Real.sqrt_div hMpos.le] at h
    have hR32 : (R₀ : ℝ) * Real.sqrt (R₀ : ℝ) ≤ (M : ℝ) * Real.sqrt (M : ℝ) / (Real.sqrt (Real.log (N : ℝ)) * L14) := by
      calc (R₀ : ℝ) * Real.sqrt (R₀ : ℝ)
          ≤ ((M : ℝ) / Real.sqrt (Real.log (N : ℝ))) * (Real.sqrt (M : ℝ) / L14) :=
            mul_le_mul hRle hsrR (Real.sqrt_nonneg _) (by positivity)
        _ = (M : ℝ) * Real.sqrt (M : ℝ) / (Real.sqrt (Real.log (N : ℝ)) * L14) := by ring
    have hlog_id : Real.log (N : ℝ) ^ 2 / (Real.sqrt (Real.log (N : ℝ)) * L14) =
        Real.log (N : ℝ) * L14 := by
      have hsq1 : Real.sqrt (Real.log (N : ℝ)) ^ 2 = Real.log (N : ℝ) := Real.sq_sqrt (by linarith only [hlog1])
      have hsq2 : L14 ^ 2 = Real.sqrt (Real.log (N : ℝ)) := Real.sq_sqrt (Real.sqrt_nonneg _)
      have hne1 : Real.sqrt (Real.log (N : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr (by linarith only [hlog1])).ne'
      have hne2 : L14 ≠ 0 := hL14_pos.ne'
      field_simp [hne1, hne2]
      nlinarith only [hsq1, hsq2]
    calc (R₀ : ℝ) * Real.sqrt (R₀ : ℝ) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 / (M : ℝ)
        ≤ ((M : ℝ) * Real.sqrt (M : ℝ) / (Real.sqrt (Real.log (N : ℝ)) * L14)) *
            (N : ℝ) * (Real.log (N : ℝ)) ^ 2 / (M : ℝ) := by gcongr
      _ = (N : ℝ) * (Real.log (N : ℝ) ^ 2 / (Real.sqrt (Real.log (N : ℝ)) * L14)) * Real.sqrt (M : ℝ) := by
          field_simp [hMpos.ne']
      _ = Err := by rw [hlog_id]; dsimp only [Err]; rw [hL54_eq]
  have hT2 : 4 * Real.sqrt 2 * (R₀ : ℝ) * (M : ℝ) * Real.sqrt (M : ℝ) * Real.sqrt (N : ℝ) * Real.log (N : ℝ) ≤
      8 * Err := by
    have hRMN : (R₀ : ℝ) * (M : ℝ) * Real.sqrt (N : ℝ) ≤ (N : ℝ) := by
      have h1 : (R₀ : ℝ) * (M : ℝ) ≤ (M : ℝ) ^ 2 := by
        rw [sq]; exact mul_le_mul_of_nonneg_right hRleM hMpos.le
      have h2 : (M : ℝ) ^ 2 * Real.sqrt (N : ℝ) ≤ (N : ℝ) := by
        have hsq : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := Real.mul_self_sqrt hNpos.le
        calc (M : ℝ) ^ 2 * Real.sqrt (N : ℝ)
            ≤ Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) := mul_le_mul_of_nonneg_right hM2_le_sqrtN (Real.sqrt_nonneg _)
          _ = (N : ℝ) := hsq
      exact le_trans (mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)) h2
    have h4s2 : 4 * Real.sqrt 2 ≤ 8 := by
      have h2s : Real.sqrt 2 ≤ 2 := by rw [show (2 : ℝ) = Real.sqrt 4 by norm_num]; exact Real.sqrt_le_sqrt (by norm_num)
      linarith only [h2s]
    calc 4 * Real.sqrt 2 * (R₀ : ℝ) * (M : ℝ) * Real.sqrt (M : ℝ) * Real.sqrt (N : ℝ) * Real.log (N : ℝ)
        = (4 * Real.sqrt 2) * ((R₀ : ℝ) * (M : ℝ) * Real.sqrt (N : ℝ)) * Real.log (N : ℝ) * Real.sqrt (M : ℝ) := by ring
      _ ≤ 8 * (N : ℝ) * (Real.log (N : ℝ)) ^ ((5 : ℝ) / 4) * Real.sqrt (M : ℝ) := by
          have h1 : (4 * Real.sqrt 2) * ((R₀ : ℝ) * (M : ℝ) * Real.sqrt (N : ℝ)) ≤ 8 * (N : ℝ) :=
            mul_le_mul h4s2 hRMN (by positivity) (by norm_num)
          have h2 := mul_le_mul h1 hlog_le (by linarith only [hlog1]) (by positivity)
          exact mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _)
      _ = 8 * Err := by dsimp only [Err]; ring
  have hT3 : (Real.sqrt 2 / 4) * (R₀ : ℝ) * Real.sqrt (R₀ : ℝ) * (N : ℝ) * Real.log (N : ℝ) /
      ((M : ℝ) * Real.sqrt (M : ℝ)) ≤ Err := by
    have hratio : (R₀ : ℝ) * Real.sqrt (R₀ : ℝ) / ((M : ℝ) * Real.sqrt (M : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact mul_le_mul hRleM (Real.sqrt_le_sqrt hRleM) (Real.sqrt_nonneg _) hMpos.le
    have hs24 : Real.sqrt 2 / 4 ≤ 1 := by
      have h2s : Real.sqrt 2 ≤ 2 := by rw [show (2 : ℝ) = Real.sqrt 4 by norm_num]; exact Real.sqrt_le_sqrt (by norm_num)
      linarith only [h2s]
    calc (Real.sqrt 2 / 4) * (R₀ : ℝ) * Real.sqrt (R₀ : ℝ) * (N : ℝ) * Real.log (N : ℝ) / ((M : ℝ) * Real.sqrt (M : ℝ))
        = (Real.sqrt 2 / 4) * ((R₀ : ℝ) * Real.sqrt (R₀ : ℝ) / ((M : ℝ) * Real.sqrt (M : ℝ))) *
            ((N : ℝ) * Real.log (N : ℝ)) := by ring
      _ ≤ 1 * 1 * ((N : ℝ) * (Real.log (N : ℝ)) ^ ((5 : ℝ) / 4)) := by
          have h1 : (Real.sqrt 2 / 4) * ((R₀ : ℝ) * Real.sqrt (R₀ : ℝ) / ((M : ℝ) * Real.sqrt (M : ℝ))) ≤ 1 * 1 :=
            mul_le_mul hs24 hratio (by positivity) zero_le_one
          exact mul_le_mul h1 (mul_le_mul_of_nonneg_left hlog_le hNpos.le) (by positivity) (by norm_num)
      _ ≤ Err := by
          dsimp only [Err]
          have hnn : 0 ≤ (N : ℝ) * (Real.log (N : ℝ)) ^ ((5 : ℝ) / 4) := by rw [hL54_eq]; positivity
          simpa only [one_mul] using le_mul_of_one_le_right hnn hsqrtM_ge1
  have hA1 := mul_le_mul_of_nonneg_left hT1 (by positivity : 0 ≤ C_pois * C_gal)
  have hA2 := mul_le_mul_of_nonneg_left hT2 (by positivity : 0 ≤ C_pois * Real.sqrt C_gal * KW0)
  have hA3 := mul_le_mul_of_nonneg_left hT3 (by positivity : 0 ≤ C_pois * Real.sqrt C_gal * KW2)
  have hrew1 : C_pois * C_gal * (R₀ : ℝ) * Real.sqrt (R₀ : ℝ) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 / (M : ℝ) =
      (C_pois * C_gal) * ((R₀ : ℝ) * Real.sqrt (R₀ : ℝ) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 / (M : ℝ)) := by ring
  have hrew2 : 4 * Real.sqrt 2 * C_pois * Real.sqrt C_gal * KW0 * (R₀ : ℝ) * (M : ℝ) * Real.sqrt (M : ℝ) *
      Real.sqrt (N : ℝ) * Real.log (N : ℝ) =
      (C_pois * Real.sqrt C_gal * KW0) * (4 * Real.sqrt 2 * (R₀ : ℝ) * (M : ℝ) * Real.sqrt (M : ℝ) *
        Real.sqrt (N : ℝ) * Real.log (N : ℝ)) := by ring
  have hrew3 : (Real.sqrt 2 / 4) * C_pois * Real.sqrt C_gal * KW2 * (R₀ : ℝ) * Real.sqrt (R₀ : ℝ) * (N : ℝ) *
      Real.log (N : ℝ) / ((M : ℝ) * Real.sqrt (M : ℝ)) =
      (C_pois * Real.sqrt C_gal * KW2) * ((Real.sqrt 2 / 4) * (R₀ : ℝ) * Real.sqrt (R₀ : ℝ) * (N : ℝ) *
        Real.log (N : ℝ) / ((M : ℝ) * Real.sqrt (M : ℝ))) := by ring
  linarith only [hA1, hA2, hA3, hrew1, hrew2, hrew3]

private lemma trunc_tail_cW_bound {W φ : ℝ → ℝ} {KW0 KW1 KW2 Kφ0 : ℝ}
    (hKW0 : 0 ≤ KW0) (hKW1 : 0 ≤ KW1) (hKW2 : 0 ≤ KW2) (hKφ0 : 0 ≤ Kφ0)
    (hWcont : Continuous W) (hWsupp : Function.support W ⊆ Set.Icc (1 / 5 : ℝ) (4 / 5))
    (hWbdd : ∀ x, |W x| ≤ KW0) (hWlip : ∀ x y, |W x - W y| ≤ KW1 * |x - y|)
    (hW2nd : ∀ x h : ℝ, |W (x + 2 * h) - 2 * W (x + h) + W x| ≤ KW2 * h ^ 2)
    (hφbdd : ∀ x, |φ x| ≤ Kφ0)
    {N M R₀ K : ℕ} (hN100 : 100 ≤ N) (hKeq : N = 2 * K) (hM1 : 1 ≤ M)
    (hR₀1 : 1 ≤ R₀) (h10R₀ : 10 * R₀ ≤ M) (hMlo : (Real.log (N : ℝ)) ^ 2 ≤ (M : ℝ))
    (hM4 : (M : ℝ) ^ 4 ≤ (N : ℝ)) (h2M2_lt : 5 * (2 * M ^ 2) < N)
    (hlog1 : (1 : ℝ) ≤ Real.log (N : ℝ))
    (hM_div_sqrtR₀ : (M : ℝ) / Real.sqrt (R₀ : ℝ) ≤ 5 * Real.sqrt (M : ℝ) * Real.sqrt (Real.sqrt (Real.log (N : ℝ)))) :
    let mainArcSum : ℂ :=
      ∑ r ∈ Finset.Icc 1 R₀,
        ∑ c ∈ (Finset.Icc 1 r).filter (fun c => Nat.Coprime c r),
          let q₁ : ℕ := (2 * r) / Nat.gcd c (2 * r)
          let q₂ : ℕ := (2 * r) / Nat.gcd (c + r) (2 * r)
          let rad : ℝ := SingleNSquareShiftFiveHalvesGrhAux.arcRad M R₀ r
          intervalIntegral (fun β : ℝ =>
            (SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q₁ β ^ 2 *
                SingleNSquareShiftFiveHalvesGrhAux.e (-(N : ℝ) * ((c : ℝ) / (2 * (r : ℝ)) + β)) +
              SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q₂ β ^ 2 *
                SingleNSquareShiftFiveHalvesGrhAux.e (-(N : ℝ) * (((c : ℝ) + (r : ℝ)) / (2 * (r : ℝ)) + β))) *
              SingleNSquareShiftFiveHalvesGrhAux.S_phi_fn φ M ((c : ℝ) / (r : ℝ) + 2 * β))
            (-rad) rad volume
    let c_W : ℝ := intervalIntegral (fun u : ℝ => W u * W (1 - u)) 0 1 volume
    let Err : ℝ := (N : ℝ) * (Real.log (N : ℝ)) ^ ((5 : ℝ) / 4) * Real.sqrt (M : ℝ)
    |mainArcSum.re - c_W * (N : ℝ) * ∑ m ∈ Finset.Icc 1 M, φ ((m : ℝ) / (M : ℝ)) * S_gold_fn (N - 2 * m ^ 2)| ≤
      (4 * KW0 * KW1 * Kφ0 + 3 * Kφ0 * KW2 ^ 2 +
       KW0 ^ 2 * Kφ0 * (20 * Real.exp 8 + 60 * Real.exp 4 + 12 * Real.exp 12) +
       12 * KW0 * KW1 * Kφ0) * Err := by
  intro mainArcSum c_W Err
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
  have hMge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
  have hsqrtM_ge1 : (1 : ℝ) ≤ Real.sqrt (M : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hMge1
  have hM2K : M ^ 2 < K := by omega
  have hM_le_N14 : (M : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 : (M : ℝ) = ((M : ℝ) ^ 4) ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hMpos.le]; norm_num
    rw [h1]; exact Real.rpow_le_rpow (by positivity) hM4 (by norm_num)
  set L14 : ℝ := Real.sqrt (Real.sqrt (Real.log (N : ℝ)))
  have hL14_pos : 0 < L14 := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by linarith only [hlog1]))
  have hL14_ge1 : 1 ≤ L14 := by
    have h1 : 1 ≤ Real.sqrt (Real.log (N : ℝ)) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hlog1
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (Real.sqrt (Real.log (N : ℝ))) := Real.sqrt_le_sqrt h1
  have hL54_eq : (Real.log (N : ℝ)) ^ ((5 : ℝ) / 4) = Real.log (N : ℝ) * L14 := by
    have hL14_rpow : L14 = (Real.log (N : ℝ)) ^ ((1 : ℝ) / 4) := by
      dsimp only [L14]
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (by linarith only [hlog1])]; norm_num
    rw [hL14_rpow]
    conv_rhs => arg 1; rw [← Real.rpow_one (Real.log (N : ℝ))]
    rw [← Real.rpow_add (by linarith only [hlog1])]; norm_num
  have hlog_le_54 : Real.log (N : ℝ) ≤ (Real.log (N : ℝ)) ^ ((5 : ℝ) / 4) := by
    rw [hL54_eq]; exact le_mul_of_one_le_right (by linarith only [hlog1]) hL14_ge1
  have hL14_le_54 : L14 ≤ (Real.log (N : ℝ)) ^ ((5 : ℝ) / 4) := by
    rw [hL54_eq]; exact le_mul_of_one_le_left hL14_pos.le hlog1
  set J0 : ℝ := ∑ n ∈ Finset.Icc 1 N, W ((n : ℝ) / (N : ℝ)) * W (((N - n : ℕ) : ℝ) / (N : ℝ))
  have hmain_trunc : |mainArcSum.re - J0 * ∑ m ∈ Finset.Icc 1 M, φ ((m : ℝ) / (M : ℝ)) *
        ∑ r ∈ Finset.Icc 1 R₀, singTerm (K - m ^ 2) r| ≤
      (4 * KW0 * KW1 * Kφ0 + 3 * Kφ0 * KW2 ^ 2) * Err := by
    have hm := major_arc_main_to_trunc hKW0 hKW1 hKW2 hKφ0 hWsupp hWbdd hWlip hW2nd hφbdd
      hN100 hKeq hM1 hR₀1 h10R₀ hM4 h2M2_lt
    have hMN34 : (N : ℝ) ^ (3 / 4 : ℝ) * (M : ℝ) ≤ (N : ℝ) := by
      have h1 : (N : ℝ) ^ (3 / 4 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) = (N : ℝ) := by
        rw [← Real.rpow_add hNpos]; norm_num
      calc (N : ℝ) ^ (3 / 4 : ℝ) * (M : ℝ)
          ≤ (N : ℝ) ^ (3 / 4 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) :=
            mul_le_mul_of_nonneg_left hM_le_N14 (Real.rpow_nonneg hNpos.le _)
        _ = (N : ℝ) := h1
    have hMNm14 : (N : ℝ) ^ (-(1 / 4 : ℝ)) * (M : ℝ) ≤ 1 := by
      have h1 : (N : ℝ) ^ (-(1 / 4 : ℝ)) * (N : ℝ) ^ (1 / 4 : ℝ) = 1 := by
        rw [← Real.rpow_add hNpos]; norm_num
      calc (N : ℝ) ^ (-(1 / 4 : ℝ)) * (M : ℝ)
          ≤ (N : ℝ) ^ (-(1 / 4 : ℝ)) * (N : ℝ) ^ (1 / 4 : ℝ) :=
            mul_le_mul_of_nonneg_left hM_le_N14 (Real.rpow_nonneg hNpos.le _)
        _ = 1 := h1
    have hN_le_Err : (N : ℝ) ≤ Err := by
      dsimp only [Err]; rw [hL54_eq]
      have h1 : (1 : ℝ) ≤ Real.log (N : ℝ) * L14 :=
        le_trans hlog1 (le_mul_of_one_le_right (by linarith only [hlog1]) hL14_ge1)
      have h2 : (1 : ℝ) ≤ Real.log (N : ℝ) * L14 * Real.sqrt (M : ℝ) :=
        le_trans h1 (le_mul_of_one_le_right (by linarith only [h1]) hsqrtM_ge1)
      have h3 : (N : ℝ) * (Real.log (N : ℝ) * L14) * Real.sqrt (M : ℝ) =
          (N : ℝ) * (Real.log (N : ℝ) * L14 * Real.sqrt (M : ℝ)) := by ring
      rw [h3]; exact le_mul_of_one_le_right hNpos.le h2
    have h1_le_Err : (1 : ℝ) ≤ Err := le_trans (by exact_mod_cast (by omega : 1 ≤ N)) hN_le_Err
    calc |mainArcSum.re - J0 * ∑ m ∈ Finset.Icc 1 M, φ ((m : ℝ) / (M : ℝ)) *
            ∑ r ∈ Finset.Icc 1 R₀, singTerm (K - m ^ 2) r|
        ≤ (4 * KW0 * KW1 * Kφ0 * (N : ℝ) ^ (3 / 4 : ℝ) +
            (2 * Kφ0 * KW2 ^ 2 * 512 / 384) * (N : ℝ) ^ (-(1 / 4 : ℝ))) * (M : ℝ) := hm
      _ = (4 * KW0 * KW1 * Kφ0) * ((N : ℝ) ^ (3 / 4 : ℝ) * (M : ℝ)) +
          (8 / 3 * Kφ0 * KW2 ^ 2) * ((N : ℝ) ^ (-(1 / 4 : ℝ)) * (M : ℝ)) := by ring
      _ ≤ (4 * KW0 * KW1 * Kφ0) * Err + (3 * Kφ0 * KW2 ^ 2) * Err := by
          have h1 : (4 * KW0 * KW1 * Kφ0) * ((N : ℝ) ^ (3 / 4 : ℝ) * (M : ℝ)) ≤ (4 * KW0 * KW1 * Kφ0) * Err :=
            mul_le_mul_of_nonneg_left (hMN34.trans hN_le_Err) (by positivity)
          have h2 : (8 / 3 * Kφ0 * KW2 ^ 2) * ((N : ℝ) ^ (-(1 / 4 : ℝ)) * (M : ℝ)) ≤ (3 * Kφ0 * KW2 ^ 2) * Err := by
            have hnn : 0 ≤ Kφ0 * KW2 ^ 2 := mul_nonneg hKφ0 (sq_nonneg KW2)
            have h3 : (8 / 3 * Kφ0 * KW2 ^ 2) * ((N : ℝ) ^ (-(1 / 4 : ℝ)) * (M : ℝ)) ≤ (8 / 3 * Kφ0 * KW2 ^ 2) * 1 :=
              mul_le_mul_of_nonneg_left hMNm14 (by positivity)
            have h4 : 8 / 3 * Kφ0 * KW2 ^ 2 ≤ 3 * Kφ0 * KW2 ^ 2 := by linarith only [hnn]
            have h5 : 3 * Kφ0 * KW2 ^ 2 ≤ (3 * Kφ0 * KW2 ^ 2) * Err :=
              le_mul_of_one_le_right (by linarith only [hnn]) h1_le_Err
            linarith only [h3, h4, h5]
          linarith only [h1, h2]
      _ = (4 * KW0 * KW1 * Kφ0 + 3 * Kφ0 * KW2 ^ 2) * Err := by ring
  have hJ0_abs : |J0| ≤ KW0 ^ 2 * (N : ℝ) := by
    dsimp only [J0]
    calc |∑ n ∈ Finset.Icc 1 N, W ((n : ℝ) / (N : ℝ)) * W (((N - n : ℕ) : ℝ) / (N : ℝ))|
        ≤ ∑ n ∈ Finset.Icc 1 N, |W ((n : ℝ) / (N : ℝ)) * W (((N - n : ℕ) : ℝ) / (N : ℝ))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _n ∈ Finset.Icc 1 N, KW0 ^ 2 := by
          refine Finset.sum_le_sum fun n _ => ?_
          rw [abs_mul, sq]
          exact mul_le_mul (hWbdd _) (hWbdd _) (abs_nonneg _) hKW0
      _ = KW0 ^ 2 * (N : ℝ) := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_comm]
  have htail_J0 : |J0 * ∑ m ∈ Finset.Icc 1 M, φ ((m : ℝ) / (M : ℝ)) *
        ((∑ r ∈ Finset.Icc 1 R₀, singTerm (K - m ^ 2) r) - S_gold_fn (N - 2 * m ^ 2))| ≤
      (KW0 ^ 2 * Kφ0 * (20 * Real.exp 8 + 60 * Real.exp 4 + 12 * Real.exp 12)) * Err := by
    have ht := singular_tail_bound hKφ0 hφbdd (by omega : 10 ≤ N) hKeq hM1 hR₀1 hM2K
    have hlog_sq_le : (Real.log (N : ℝ)) ^ 2 ≤ Real.sqrt (M : ℝ) * Real.log (N : ℝ) := by
      have h1 : Real.log (N : ℝ) ≤ Real.sqrt (M : ℝ) := by
        have h := Real.sqrt_le_sqrt hMlo
        rwa [Real.sqrt_sq (by linarith only [hlog1])] at h
      rw [sq]; exact mul_le_mul_of_nonneg_right h1 (by linarith only [hlog1])
    have ht_simp : 4 * Real.exp 8 * (M : ℝ) / Real.sqrt (R₀ : ℝ) +
        12 * Real.exp 4 * (Real.log (N : ℝ)) ^ 2 +
        48 * Real.exp 4 * Real.sqrt (M : ℝ) * Real.log (N : ℝ) +
        12 * Real.exp 12 * Real.sqrt (M : ℝ) * Real.log (N : ℝ) ≤
        (20 * Real.exp 8 + 60 * Real.exp 4 + 12 * Real.exp 12) *
          (Real.log (N : ℝ)) ^ ((5 : ℝ) / 4) * Real.sqrt (M : ℝ) := by
      have h1 : 4 * Real.exp 8 * ((M : ℝ) / Real.sqrt (R₀ : ℝ)) ≤
          20 * Real.exp 8 * ((Real.log (N : ℝ)) ^ ((5 : ℝ) / 4) * Real.sqrt (M : ℝ)) := by
        calc 4 * Real.exp 8 * ((M : ℝ) / Real.sqrt (R₀ : ℝ))
            ≤ 4 * Real.exp 8 * (5 * Real.sqrt (M : ℝ) * L14) :=
              mul_le_mul_of_nonneg_left hM_div_sqrtR₀ (by positivity)
          _ = 20 * Real.exp 8 * (L14 * Real.sqrt (M : ℝ)) := by ring
          _ ≤ 20 * Real.exp 8 * ((Real.log (N : ℝ)) ^ ((5 : ℝ) / 4) * Real.sqrt (M : ℝ)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hL14_le_54 (Real.sqrt_nonneg _)) (by positivity)
      have h2 : 12 * Real.exp 4 * (Real.log (N : ℝ)) ^ 2 +
          48 * Real.exp 4 * Real.sqrt (M : ℝ) * Real.log (N : ℝ) ≤
          60 * Real.exp 4 * ((Real.log (N : ℝ)) ^ ((5 : ℝ) / 4) * Real.sqrt (M : ℝ)) := by
        have h2a : 12 * Real.exp 4 * (Real.log (N : ℝ)) ^ 2 ≤ 12 * Real.exp 4 * (Real.sqrt (M : ℝ) * Real.log (N : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog_sq_le (by positivity)
        have h2b : Real.sqrt (M : ℝ) * Real.log (N : ℝ) ≤ (Real.log (N : ℝ)) ^ ((5 : ℝ) / 4) * Real.sqrt (M : ℝ) := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_right hlog_le_54 (Real.sqrt_nonneg _)
        have h2c : 60 * Real.exp 4 * (Real.sqrt (M : ℝ) * Real.log (N : ℝ)) ≤
            60 * Real.exp 4 * ((Real.log (N : ℝ)) ^ ((5 : ℝ) / 4) * Real.sqrt (M : ℝ)) :=
          mul_le_mul_of_nonneg_left h2b (by positivity)
        have h2d : 12 * Real.exp 4 * (Real.sqrt (M : ℝ) * Real.log (N : ℝ)) +
            48 * Real.exp 4 * Real.sqrt (M : ℝ) * Real.log (N : ℝ) =
            60 * Real.exp 4 * (Real.sqrt (M : ℝ) * Real.log (N : ℝ)) := by ring
        linarith only [h2a, h2c, h2d]
      have h3 : 12 * Real.exp 12 * Real.sqrt (M : ℝ) * Real.log (N : ℝ) ≤
          12 * Real.exp 12 * ((Real.log (N : ℝ)) ^ ((5 : ℝ) / 4) * Real.sqrt (M : ℝ)) := by
        have h3a : Real.sqrt (M : ℝ) * Real.log (N : ℝ) ≤ (Real.log (N : ℝ)) ^ ((5 : ℝ) / 4) * Real.sqrt (M : ℝ) := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_right hlog_le_54 (Real.sqrt_nonneg _)
        calc 12 * Real.exp 12 * Real.sqrt (M : ℝ) * Real.log (N : ℝ)
            = 12 * Real.exp 12 * (Real.sqrt (M : ℝ) * Real.log (N : ℝ)) := by ring
          _ ≤ 12 * Real.exp 12 * ((Real.log (N : ℝ)) ^ ((5 : ℝ) / 4) * Real.sqrt (M : ℝ)) :=
              mul_le_mul_of_nonneg_left h3a (by positivity)
      have h4 : 4 * Real.exp 8 * (M : ℝ) / Real.sqrt (R₀ : ℝ) =
          4 * Real.exp 8 * ((M : ℝ) / Real.sqrt (R₀ : ℝ)) := by ring
      have h5 : 20 * Real.exp 8 * ((Real.log (N : ℝ)) ^ ((5 : ℝ) / 4) * Real.sqrt (M : ℝ)) +
          60 * Real.exp 4 * ((Real.log (N : ℝ)) ^ ((5 : ℝ) / 4) * Real.sqrt (M : ℝ)) +
          12 * Real.exp 12 * ((Real.log (N : ℝ)) ^ ((5 : ℝ) / 4) * Real.sqrt (M : ℝ)) =
          (20 * Real.exp 8 + 60 * Real.exp 4 + 12 * Real.exp 12) *
            (Real.log (N : ℝ)) ^ ((5 : ℝ) / 4) * Real.sqrt (M : ℝ) := by ring
      linarith only [h1, h2, h3, h4, h5]
    rw [abs_mul]
    calc |J0| * |∑ m ∈ Finset.Icc 1 M, φ ((m : ℝ) / (M : ℝ)) *
            ((∑ r ∈ Finset.Icc 1 R₀, singTerm (K - m ^ 2) r) - S_gold_fn (N - 2 * m ^ 2))|
        ≤ (KW0 ^ 2 * (N : ℝ)) *
            (Kφ0 * ((20 * Real.exp 8 + 60 * Real.exp 4 + 12 * Real.exp 12) *
              (Real.log (N : ℝ)) ^ ((5 : ℝ) / 4) * Real.sqrt (M : ℝ))) :=
          mul_le_mul hJ0_abs (ht.trans (mul_le_mul_of_nonneg_left ht_simp hKφ0)) (abs_nonneg _) (by positivity)
      _ = (KW0 ^ 2 * Kφ0 * (20 * Real.exp 8 + 60 * Real.exp 4 + 12 * Real.exp 12)) * Err := by
          dsimp only [Err]; ring
  have hJ0_cW : |(J0 - c_W * (N : ℝ)) * ∑ m ∈ Finset.Icc 1 M, φ ((m : ℝ) / (M : ℝ)) * S_gold_fn (N - 2 * m ^ 2)| ≤
      (12 * KW0 * KW1 * Kφ0) * Err := by
    have hJd := J0_diff_cW_le hKW0 hKW1 hWcont hWbdd hWlip (by omega : 1 ≤ N)
    have hSsum : |∑ m ∈ Finset.Icc 1 M, φ ((m : ℝ) / (M : ℝ)) * S_gold_fn (N - 2 * m ^ 2)| ≤
        6 * Kφ0 * (M : ℝ) * Real.log (N : ℝ) := by
      calc |∑ m ∈ Finset.Icc 1 M, φ ((m : ℝ) / (M : ℝ)) * S_gold_fn (N - 2 * m ^ 2)|
          ≤ ∑ m ∈ Finset.Icc 1 M, |φ ((m : ℝ) / (M : ℝ)) * S_gold_fn (N - 2 * m ^ 2)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _m ∈ Finset.Icc 1 M, Kφ0 * (6 * Real.log (N : ℝ)) := by
            refine Finset.sum_le_sum fun m hm => ?_
            have hm2 : m ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left (Finset.mem_Icc.mp hm).2 2
            have hu1 : 1 ≤ K - m ^ 2 := by omega
            have huN : K - m ^ 2 ≤ N := by omega
            have h2u : 2 * (K - m ^ 2) = N - 2 * m ^ 2 := by omega
            have hSg := S_gold_fn_le hu1 huN (by omega : 10 ≤ N)
            rw [h2u] at hSg
            rw [abs_mul, abs_of_nonneg hSg.1]
            exact mul_le_mul (hφbdd _) hSg.2 hSg.1 hKφ0
        _ = 6 * Kφ0 * (M : ℝ) * Real.log (N : ℝ) := by
            rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]; ring
    have hMlog_le : (M : ℝ) * Real.log (N : ℝ) ≤ Err := by
      have hMN : (M : ℝ) ≤ (N : ℝ) := by
        have h1 : (M : ℝ) ≤ (M : ℝ) ^ 4 := by
          have h2 : (1 : ℝ) ≤ (M : ℝ) ^ 3 := one_le_pow₀ hMge1
          have h3 : (M : ℝ) ^ 4 = (M : ℝ) * (M : ℝ) ^ 3 := by ring
          rw [h3]; exact le_mul_of_one_le_right hMpos.le h2
        linarith only [h1, hM4]
      dsimp only [Err]
      have h1 : (M : ℝ) * Real.log (N : ℝ) ≤ (N : ℝ) * (Real.log (N : ℝ)) ^ ((5 : ℝ) / 4) :=
        mul_le_mul hMN hlog_le_54 (by linarith only [hlog1]) hNpos.le
      have hnn : 0 ≤ (N : ℝ) * (Real.log (N : ℝ)) ^ ((5 : ℝ) / 4) := by rw [hL54_eq]; positivity
      exact h1.trans (le_mul_of_one_le_right hnn hsqrtM_ge1)
    rw [abs_mul]
    calc |J0 - c_W * (N : ℝ)| * |∑ m ∈ Finset.Icc 1 M, φ ((m : ℝ) / (M : ℝ)) * S_gold_fn (N - 2 * m ^ 2)|
        ≤ (2 * KW0 * KW1) * (6 * Kφ0 * (M : ℝ) * Real.log (N : ℝ)) :=
          mul_le_mul hJd hSsum (abs_nonneg _) (by positivity)
      _ = (12 * KW0 * KW1 * Kφ0) * ((M : ℝ) * Real.log (N : ℝ)) := by ring
      _ ≤ (12 * KW0 * KW1 * Kφ0) * Err := mul_le_mul_of_nonneg_left hMlog_le (by positivity)
  have hdiff_id :
      mainArcSum.re - c_W * (N : ℝ) * ∑ m ∈ Finset.Icc 1 M, φ ((m : ℝ) / (M : ℝ)) * S_gold_fn (N - 2 * m ^ 2) =
      (mainArcSum.re - J0 * ∑ m ∈ Finset.Icc 1 M, φ ((m : ℝ) / (M : ℝ)) *
          ∑ r ∈ Finset.Icc 1 R₀, singTerm (K - m ^ 2) r) +
      J0 * ∑ m ∈ Finset.Icc 1 M, φ ((m : ℝ) / (M : ℝ)) *
          ((∑ r ∈ Finset.Icc 1 R₀, singTerm (K - m ^ 2) r) - S_gold_fn (N - 2 * m ^ 2)) +
      (J0 - c_W * (N : ℝ)) * ∑ m ∈ Finset.Icc 1 M, φ ((m : ℝ) / (M : ℝ)) * S_gold_fn (N - 2 * m ^ 2) := by
    have hsub_sum : ∑ m ∈ Finset.Icc 1 M, φ ((m : ℝ) / (M : ℝ)) *
        ((∑ r ∈ Finset.Icc 1 R₀, singTerm (K - m ^ 2) r) - S_gold_fn (N - 2 * m ^ 2)) =
        (∑ m ∈ Finset.Icc 1 M, φ ((m : ℝ) / (M : ℝ)) * ∑ r ∈ Finset.Icc 1 R₀, singTerm (K - m ^ 2) r) -
        (∑ m ∈ Finset.Icc 1 M, φ ((m : ℝ) / (M : ℝ)) * S_gold_fn (N - 2 * m ^ 2)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ => by ring
    rw [hsub_sum]; ring
  rw [hdiff_id]
  have htri3 : ∀ a b c : ℝ, |a + b + c| ≤ |a| + |b| + |c| := fun a b c =>
    (abs_add_le (a + b) c).trans (by linarith only [abs_add_le a b])
  refine (htri3 _ _ _).trans ?_
  have hrhs : (4 * KW0 * KW1 * Kφ0 + 3 * Kφ0 * KW2 ^ 2 +
       KW0 ^ 2 * Kφ0 * (20 * Real.exp 8 + 60 * Real.exp 4 + 12 * Real.exp 12) +
       12 * KW0 * KW1 * Kφ0) * Err =
      (4 * KW0 * KW1 * Kφ0 + 3 * Kφ0 * KW2 ^ 2) * Err +
      (KW0 ^ 2 * Kφ0 * (20 * Real.exp 8 + 60 * Real.exp 4 + 12 * Real.exp 12)) * Err +
      (12 * KW0 * KW1 * Kφ0) * Err := by ring
  linarith only [hmain_trunc, htail_J0, hJ0_cW, hrhs]

private lemma main_theorem :
    (∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ), 0 < s.re → s.re < 1 →
      DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) →
    ∀ W φ : ℝ → ℝ,
      (∀ j : ℕ, ContDiff ℝ j W) → (∀ x : ℝ, 0 ≤ W x) → Function.support W ⊆ Set.Icc (1 / 5 : ℝ) (4 / 5) →
      (∀ j : ℕ, ContDiff ℝ j φ) → (∀ x : ℝ, 0 ≤ φ x) → Function.support φ ⊆ Set.Icc (1 / 2 : ℝ) 1 →
      ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N M : ℕ, N₀ ≤ N → Even N →
        (Real.log (N : ℝ)) ^ 2 ≤ (M : ℝ) → (M : ℝ) ^ 4 ≤ (N : ℝ) →
        let θw : ℕ → ℝ := fun n => if Nat.Prime n then Real.log (n : ℝ) else 0
        let R_W : ℕ → ℝ := fun v => Finset.sum (Finset.range (v + 1)) (fun p =>
          (W ((p : ℝ) / (N : ℝ)) * θw p) * (W (((v - p : ℕ) : ℝ) / (N : ℝ)) * θw (v - p)))
        let c_W : ℝ := intervalIntegral (fun u : ℝ => W u * W (1 - u)) 0 1 MeasureTheory.volume
        let C₂ : ℝ := tprod (fun p : ℕ => if Nat.Prime p ∧ 2 < p then (1 - 1 / ((p : ℝ) - 1) ^ 2) else 1)
        let S_gold : ℕ → ℝ := fun v => 2 * C₂ * Finset.prod (v.primeFactors.filter (fun p => 2 < p))
          (fun p => ((p : ℝ) - 1) / ((p : ℝ) - 2))
        |Finset.sum (Finset.Icc 1 M) (fun m => φ ((m : ℝ) / (M : ℝ)) * R_W (N - 2 * m ^ 2)) -
          c_W * (N : ℝ) * Finset.sum (Finset.Icc 1 M) (fun m => φ ((m : ℝ) / (M : ℝ)) * S_gold (N - 2 * m ^ 2))| ≤
          C * (N : ℝ) * (Real.log (N : ℝ)) ^ ((5 : ℝ) / 4) * Real.sqrt (M : ℝ) := by
  intro hGRH W φ hWsm hWnn hWsupp hφsm hφnn hφsupp
  have hWsupp01 : Function.support W ⊆ Set.Icc (0 : ℝ) 1 :=
    hWsupp.trans (Set.Icc_subset_Icc (by norm_num) (by norm_num))
  have hφsupp01 : Function.support φ ⊆ Set.Icc (0 : ℝ) 1 :=
    hφsupp.trans (Set.Icc_subset_Icc (by norm_num) (by norm_num))
  obtain ⟨KW0, KW1, KW2, hKW0, hKW1, hKW2, hWbdd, hWlip, hW2nd⟩ :=
    SingleNMajorMainAndSieveL2Aux.bump_bounds hWsm hWsupp01
  obtain ⟨Kφ0, _, _, hKφ0, _, _, hφbdd, _, _⟩ :=
    SingleNMajorMainAndSieveL2Aux.bump_bounds hφsm hφsupp01
  obtain ⟨C_pois, hCpois, hPois_raw⟩ :=
    Conjectures.Goldbach.SingleNSmoothQuadraticPoisson φ hφsm hφnn hφsupp
  obtain ⟨C_gal, hCgal, N_gal, _, hGal_raw⟩ :=
    Conjectures.Goldbach.SingleNGallagherMajorArcGrh hGRH W hWsm hWnn hWsupp
  set C : ℝ := 1 +
    22 * C_pois * KW0 ^ 2 +
    (C_pois * C_gal + 8 * C_pois * Real.sqrt C_gal * KW0 + C_pois * Real.sqrt C_gal * KW2) +
    (4 * KW0 * KW1 * Kφ0 + 3 * Kφ0 * KW2 ^ 2 +
     KW0 ^ 2 * Kφ0 * (20 * Real.exp 8 + 60 * Real.exp 4 + 12 * Real.exp 12) +
     12 * KW0 * KW1 * Kφ0)
  refine ⟨C, by dsimp only [C]; positivity, max N_gal (max 10000 ⌈Real.exp 25⌉₊), ?_⟩
  intro N M hN0 hNeven hMlo hM4
  have hN_gal : N_gal ≤ N := le_trans (le_max_left _ _) hN0
  have hN10000 : 10000 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN0
  have hNexp25 : (Real.exp 25 : ℝ) ≤ (N : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN0)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlog25 : (25 : ℝ) ≤ Real.log (N : ℝ) := by
    have h := Real.log_le_log (Real.exp_pos 25) hNexp25
    rwa [Real.log_exp] at h
  have hlog1 : (1 : ℝ) ≤ Real.log (N : ℝ) := by linarith only [hlog25]
  have hsqrt_log5 : (5 : ℝ) ≤ Real.sqrt (Real.log (N : ℝ)) := by
    rw [show (5 : ℝ) = Real.sqrt 25 by norm_num]; exact Real.sqrt_le_sqrt hlog25
  have hM625 : (625 : ℝ) ≤ (M : ℝ) := by nlinarith only [hlog25, hMlo]
  have hM1 : 1 ≤ M := by
    by_contra h0; push Not at h0
    have hM0 : M = 0 := by omega
    rw [hM0, Nat.cast_zero] at hM625; linarith only [hM625]
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
  have hMge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
  have hsqrtM_ge1 : (1 : ℝ) ≤ Real.sqrt (M : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hMge1
  obtain ⟨K, hKeq'⟩ := hNeven
  have hKeq : N = 2 * K := by omega
  have hM2_le_sqrtN : (M : ℝ) ^ 2 ≤ Real.sqrt (N : ℝ) := by
    have h1 : ((M : ℝ) ^ 2) ^ 2 = (M : ℝ) ^ 4 := by ring
    have h2 : Real.sqrt (N : ℝ) ^ 2 = (N : ℝ) := Real.sq_sqrt hNpos.le
    nlinarith only [h1, h2, hM4, Real.sqrt_nonneg (N : ℝ)]
  have h2M2_lt : 5 * (2 * M ^ 2) < N := by
    have hNge100 : (100 : ℝ) ≤ Real.sqrt (N : ℝ) := by
      rw [show (100 : ℝ) = Real.sqrt 10000 by norm_num]
      exact Real.sqrt_le_sqrt (by exact_mod_cast hN10000)
    have hsqN : Real.sqrt (N : ℝ) ^ 2 = (N : ℝ) := Real.sq_sqrt hNpos.le
    have h1 : 10 * (M : ℝ) ^ 2 < (N : ℝ) := by nlinarith only [hM2_le_sqrtN, hNge100, hsqN]
    exact_mod_cast (by linarith only [h1] : (5 * (2 * M ^ 2) : ℝ) < (N : ℝ))
  set X : ℝ := (M : ℝ) / (10 * Real.sqrt (Real.log (N : ℝ)))
  have hX_ge2 : 2 ≤ X := by
    dsimp only [X]
    rw [le_div_iff₀ (by positivity)]
    have hsqlog : Real.sqrt (Real.log (N : ℝ)) ^ 2 = Real.log (N : ℝ) := Real.sq_sqrt (by linarith only [hlog1])
    nlinarith only [hMlo, hlog25, hsqrt_log5, hsqlog]
  set R₀ : ℕ := ⌊X⌋₊
  have hR₀_le_X : (R₀ : ℝ) ≤ X := Nat.floor_le (by linarith only [hX_ge2])
  have hX_lt_R₀1 : X < (R₀ : ℝ) + 1 := Nat.lt_floor_add_one X
  have hR₀_ge2 : 2 ≤ R₀ := Nat.le_floor hX_ge2
  have hR₀1 : 1 ≤ R₀ := by omega
  have hR₀pos : (0 : ℝ) < (R₀ : ℝ) := by exact_mod_cast hR₀1
  have hX_half_le_R₀ : X / 2 ≤ (R₀ : ℝ) := by linarith only [hX_ge2, hX_lt_R₀1]
  have h10R₀ : 10 * R₀ ≤ M := by
    have h1 : 10 * (R₀ : ℝ) ≤ (M : ℝ) := by
      have h2 : (R₀ : ℝ) * (10 * Real.sqrt (Real.log (N : ℝ))) ≤ (M : ℝ) :=
        (le_div_iff₀ (by positivity)).mp hR₀_le_X
      nlinarith only [h2, hsqrt_log5, hR₀pos]
    exact_mod_cast h1
  set L14 : ℝ := Real.sqrt (Real.sqrt (Real.log (N : ℝ)))
  have hL14_pos : 0 < L14 := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by linarith only [hlog1]))
  have hL14_ge1 : 1 ≤ L14 := by
    have h1 : 1 ≤ Real.sqrt (Real.log (N : ℝ)) := by linarith only [hsqrt_log5]
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (Real.sqrt (Real.log (N : ℝ))) := Real.sqrt_le_sqrt h1
  have hL54_eq : (Real.log (N : ℝ)) ^ ((5 : ℝ) / 4) = Real.log (N : ℝ) * L14 := by
    have hL14_rpow : L14 = (Real.log (N : ℝ)) ^ ((1 : ℝ) / 4) := by
      dsimp only [L14]
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (by linarith only [hlog1])]; norm_num
    rw [hL14_rpow]
    conv_rhs => arg 1; rw [← Real.rpow_one (Real.log (N : ℝ))]
    rw [← Real.rpow_add (by linarith only [hlog1])]; norm_num
  set Err : ℝ := (N : ℝ) * (Real.log (N : ℝ)) ^ ((5 : ℝ) / 4) * Real.sqrt (M : ℝ)
  have hErr_pos : 0 < Err := by dsimp only [Err]; rw [hL54_eq]; positivity
  have hM_div_sqrtR₀ : (M : ℝ) / Real.sqrt (R₀ : ℝ) ≤ 5 * Real.sqrt (M : ℝ) * L14 := by
    have hR₀_lb : (M : ℝ) / (20 * Real.sqrt (Real.log (N : ℝ))) ≤ (R₀ : ℝ) := by
      have hx2 : X / 2 = (M : ℝ) / (20 * Real.sqrt (Real.log (N : ℝ))) := by dsimp only [X]; ring
      linarith only [hX_half_le_R₀, hx2]
    have hsr : Real.sqrt (M : ℝ) / (Real.sqrt 20 * L14) ≤ Real.sqrt (R₀ : ℝ) := by
      have h1 := Real.sqrt_le_sqrt hR₀_lb
      rw [Real.sqrt_div hMpos.le, Real.sqrt_mul (by norm_num)] at h1
      exact h1
    have hsr20 : Real.sqrt 20 ≤ 5 := by
      rw [show (5 : ℝ) = Real.sqrt 25 by norm_num]; exact Real.sqrt_le_sqrt (by norm_num)
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hR₀pos)]
    calc (M : ℝ)
        = (Real.sqrt (M : ℝ) * L14) * (Real.sqrt (M : ℝ) / L14) := by
          have hLne : L14 ≠ 0 := hL14_pos.ne'
          field_simp [hLne]; exact (Real.sq_sqrt hMpos.le).symm
      _ ≤ (5 * Real.sqrt (M : ℝ) * L14) * (Real.sqrt (M : ℝ) / (Real.sqrt 20 * L14)) := by
          have h1 : Real.sqrt (M : ℝ) / L14 ≤ 5 * (Real.sqrt (M : ℝ) / (Real.sqrt 20 * L14)) := by
            rw [mul_div_assoc', div_le_div_iff₀ hL14_pos (by positivity)]
            have hpos := mul_pos (Real.sqrt_pos.mpr hMpos) hL14_pos
            nlinarith only [hsr20, hpos]
          calc (Real.sqrt (M : ℝ) * L14) * (Real.sqrt (M : ℝ) / L14)
              ≤ (Real.sqrt (M : ℝ) * L14) * (5 * (Real.sqrt (M : ℝ) / (Real.sqrt 20 * L14))) :=
                mul_le_mul_of_nonneg_left h1 (by positivity)
            _ = (5 * Real.sqrt (M : ℝ) * L14) * (Real.sqrt (M : ℝ) / (Real.sqrt 20 * L14)) := by ring
      _ ≤ (5 * Real.sqrt (M : ℝ) * L14) * Real.sqrt (R₀ : ℝ) :=
          mul_le_mul_of_nonneg_left hsr (by positivity)
  have hGalN : ∀ (q' : ℕ) (Δ : ℝ), 1 ≤ q' → q' ≤ 2 * R₀ → 1 / (N : ℝ) ≤ Δ → Δ ≤ 1 / (2 * (q' : ℝ)) →
      intervalIntegral (fun β : ℝ =>
        ∑ a ∈ (Finset.Icc 1 q').filter (fun a => Nat.Coprime a q'),
          ‖SingleNSquareShiftFiveHalvesGrhAux.P_sum W N ((a : ℝ) / (q' : ℝ) + β) -
            SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q' β‖ ^ 2)
        (-Δ) Δ volume ≤
      C_gal * (q' : ℝ) * Δ * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
    intro q' Δ hq1 hq2R hΔlo hΔhi
    have hq4N : q' ^ 4 ≤ N := by
      have hqM : q' ≤ M := by omega
      have h1 : (q' : ℝ) ^ 4 ≤ (M : ℝ) ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hqM) 4
      exact_mod_cast le_trans h1 hM4
    exact hGal_raw N q' Δ hN_gal hq1 hq4N hΔlo hΔhi
  have hcirc := circle_identity_W W φ (N := N) (M := M) (by omega)
  have hsplit := circle_split_W W φ (N := N) (M := M) (R₀ := R₀) hR₀1 h10R₀
  have hminor :
      |(∫ α in (Set.Icc ((R₀ : ℝ) / (4 * (M : ℝ) ^ 2)) ((R₀ : ℝ) / (4 * (M : ℝ) ^ 2) + 1) \
          ⋃ x ∈ SingleNSquareShiftFiveHalvesGrhAux.arcIndex R₀,
            SingleNSquareShiftFiveHalvesGrhAux.arcSet M R₀ x.1 x.2.1 x.2.2),
          SingleNSquareShiftFiveHalvesGrhAux.P_sum W N α ^ 2 *
            SingleNSquareShiftFiveHalvesGrhAux.S_phi_fn φ M (2 * α) *
            SingleNSquareShiftFiveHalvesGrhAux.e (-(N : ℝ) * α)).re| ≤
      (22 * C_pois * KW0 ^ 2) * Err := by
    have hm1 := (Complex.abs_re_le_norm _).trans
      (minor_integral_bound_gen hKW0 hWbdd hCpois hPois_raw (by omega : 2 ≤ N) hR₀1 h10R₀)
    have hinner : 2 * (M : ℝ) / Real.sqrt (R₀ : ℝ) + Real.sqrt (M : ℝ) ≤
        11 * Real.sqrt (M : ℝ) * L14 := by
      have h1 : 2 * ((M : ℝ) / Real.sqrt (R₀ : ℝ)) ≤ 10 * Real.sqrt (M : ℝ) * L14 := by linarith only [hM_div_sqrtR₀]
      have h2 : Real.sqrt (M : ℝ) ≤ Real.sqrt (M : ℝ) * L14 := le_mul_of_one_le_right (Real.sqrt_nonneg _) hL14_ge1
      have h3 : 2 * (M : ℝ) / Real.sqrt (R₀ : ℝ) = 2 * ((M : ℝ) / Real.sqrt (R₀ : ℝ)) := by ring
      linarith only [h1, h2, h3]
    calc _
        ≤ C_pois * (2 * (M : ℝ) / Real.sqrt (R₀ : ℝ) + Real.sqrt (M : ℝ)) *
            (2 * KW0 ^ 2 * (N : ℝ) * Real.log (N : ℝ)) := hm1
      _ ≤ C_pois * (11 * Real.sqrt (M : ℝ) * L14) * (2 * KW0 ^ 2 * (N : ℝ) * Real.log (N : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinner hCpois.le) (by positivity)
      _ = (22 * C_pois * KW0 ^ 2) * Err := by dsimp only [Err]; rw [hL54_eq]; ring
  have hrepl := ((Complex.abs_re_le_norm _).trans
    (major_arc_replacement_bound_gen hKW0 hKW2 hCpois hCgal hWsupp hWbdd hW2nd hPois_raw
      (by omega : 20 ≤ N) hM1 hR₀1 h10R₀ hM4 hGalN)).trans
    (repl_terms_le_err hCpois hCgal hKW0 hKW2 hNpos hMpos hlog1 hsqrtM_ge1 hM2_le_sqrtN (by omega) hR₀_le_X)
  have hmain := trunc_tail_cW_bound hKW0 hKW1 hKW2 hKφ0 (hWsm 0).continuous hWsupp hWbdd hWlip hW2nd hφbdd
    (by omega : 100 ≤ N) hKeq hM1 hR₀1 h10R₀ hMlo hM4 h2M2_lt hlog1 hM_div_sqrtR₀
  dsimp only at hmain hrepl ⊢
  have hLHS_eq :
      Finset.sum (Finset.Icc 1 M) (fun m => φ ((m : ℝ) / (M : ℝ)) *
        SingleNSquareShiftFiveHalvesGrhAux.R_W_fn W N (N - 2 * m ^ 2)) -
      (intervalIntegral (fun u : ℝ => W u * W (1 - u)) 0 1 volume) * (N : ℝ) *
        Finset.sum (Finset.Icc 1 M) (fun m => φ ((m : ℝ) / (M : ℝ)) * S_gold_fn (N - 2 * m ^ 2)) =
      ((∑ r ∈ Finset.Icc 1 R₀, ∑ c ∈ (Finset.Icc 1 r).filter (fun c => Nat.Coprime c r),
          let q₁ : ℕ := (2 * r) / Nat.gcd c (2 * r)
          let q₂ : ℕ := (2 * r) / Nat.gcd (c + r) (2 * r)
          let rad : ℝ := SingleNSquareShiftFiveHalvesGrhAux.arcRad M R₀ r
          intervalIntegral (fun β : ℝ =>
            (SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q₁ β ^ 2 *
                SingleNSquareShiftFiveHalvesGrhAux.e (-(N : ℝ) * ((c : ℝ) / (2 * (r : ℝ)) + β)) +
              SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q₂ β ^ 2 *
                SingleNSquareShiftFiveHalvesGrhAux.e (-(N : ℝ) * (((c : ℝ) + (r : ℝ)) / (2 * (r : ℝ)) + β))) *
              SingleNSquareShiftFiveHalvesGrhAux.S_phi_fn φ M ((c : ℝ) / (r : ℝ) + 2 * β))
            (-rad) rad volume).re -
        (intervalIntegral (fun u : ℝ => W u * W (1 - u)) 0 1 volume) * (N : ℝ) *
          ∑ m ∈ Finset.Icc 1 M, φ ((m : ℝ) / (M : ℝ)) * S_gold_fn (N - 2 * m ^ 2)) +
      (∑ r ∈ Finset.Icc 1 R₀, ∑ c ∈ (Finset.Icc 1 r).filter (fun c => Nat.Coprime c r),
          let q₁ : ℕ := (2 * r) / Nat.gcd c (2 * r)
          let q₂ : ℕ := (2 * r) / Nat.gcd (c + r) (2 * r)
          let rad : ℝ := SingleNSquareShiftFiveHalvesGrhAux.arcRad M R₀ r
          intervalIntegral (fun β : ℝ =>
            ((SingleNSquareShiftFiveHalvesGrhAux.P_sum W N ((c : ℝ) / (2 * (r : ℝ)) + β) ^ 2 -
                SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q₁ β ^ 2) *
                SingleNSquareShiftFiveHalvesGrhAux.e (-(N : ℝ) * ((c : ℝ) / (2 * (r : ℝ)) + β)) +
              (SingleNSquareShiftFiveHalvesGrhAux.P_sum W N (((c : ℝ) + (r : ℝ)) / (2 * (r : ℝ)) + β) ^ 2 -
                SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q₂ β ^ 2) *
                SingleNSquareShiftFiveHalvesGrhAux.e (-(N : ℝ) * (((c : ℝ) + (r : ℝ)) / (2 * (r : ℝ)) + β))) *
              SingleNSquareShiftFiveHalvesGrhAux.S_phi_fn φ M ((c : ℝ) / (r : ℝ) + 2 * β))
            (-rad) rad volume).re +
      (∫ α in (Set.Icc ((R₀ : ℝ) / (4 * (M : ℝ) ^ 2)) ((R₀ : ℝ) / (4 * (M : ℝ) ^ 2) + 1) \
          ⋃ x ∈ SingleNSquareShiftFiveHalvesGrhAux.arcIndex R₀,
            SingleNSquareShiftFiveHalvesGrhAux.arcSet M R₀ x.1 x.2.1 x.2.2),
          SingleNSquareShiftFiveHalvesGrhAux.P_sum W N α ^ 2 *
            SingleNSquareShiftFiveHalvesGrhAux.S_phi_fn φ M (2 * α) *
            SingleNSquareShiftFiveHalvesGrhAux.e (-(N : ℝ) * α)).re := by
    rw [← hcirc, hsplit, Complex.add_re, Complex.add_re]; ring
  have hgoal_eq :
      |Finset.sum (Finset.Icc 1 M) (fun m => φ ((m : ℝ) / (M : ℝ)) *
          SingleNSquareShiftFiveHalvesGrhAux.R_W_fn W N (N - 2 * m ^ 2)) -
        (intervalIntegral (fun u : ℝ => W u * W (1 - u)) 0 1 volume) * (N : ℝ) *
          Finset.sum (Finset.Icc 1 M) (fun m => φ ((m : ℝ) / (M : ℝ)) * S_gold_fn (N - 2 * m ^ 2))| ≤
      C * Err := by
    rw [hLHS_eq]
    have htri3 : ∀ a b c : ℝ, |a + b + c| ≤ |a| + |b| + |c| := fun a b c =>
      (abs_add_le (a + b) c).trans (by linarith only [abs_add_le a b])
    refine (htri3 _ _ _).trans ?_
    have hC_eq : C * Err = Err + (22 * C_pois * KW0 ^ 2) * Err +
        (C_pois * C_gal + 8 * C_pois * Real.sqrt C_gal * KW0 + C_pois * Real.sqrt C_gal * KW2) * Err +
        (4 * KW0 * KW1 * Kφ0 + 3 * Kφ0 * KW2 ^ 2 +
         KW0 ^ 2 * Kφ0 * (20 * Real.exp 8 + 60 * Real.exp 4 + 12 * Real.exp 12) +
         12 * KW0 * KW1 * Kφ0) * Err := by dsimp only [C]; ring
    linarith only [hmain, hrepl, hminor, hC_eq, hErr_pos]
  exact hgoal_eq.trans_eq (by dsimp only [Err]; ring)

end

end Conjectures.Goldbach.SingleNSquareShiftAsymptoticGrhAux

theorem Conjectures.Goldbach.SingleNSquareShiftAsymptoticGrh :
  (∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ), 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) → ∀ W φ : ℝ → ℝ, (∀ j : ℕ, ContDiff ℝ j W) → (∀ x : ℝ, 0 ≤ W x) → Function.support W ⊆ Set.Icc (1 / 5 : ℝ) (4 / 5) → (∀ j : ℕ, ContDiff ℝ j φ) → (∀ x : ℝ, 0 ≤ φ x) → Function.support φ ⊆ Set.Icc (1 / 2 : ℝ) 1 → ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N M : ℕ, N₀ ≤ N → Even N → (Real.log (N : ℝ)) ^ 2 ≤ (M : ℝ) → (M : ℝ) ^ 4 ≤ (N : ℝ) → let θw : ℕ → ℝ := fun n => if Nat.Prime n then Real.log (n : ℝ) else 0; let R_W : ℕ → ℝ := fun v => Finset.sum (Finset.range (v + 1)) (fun p => (W ((p : ℝ) / (N : ℝ)) * θw p) * (W (((v - p : ℕ) : ℝ) / (N : ℝ)) * θw (v - p))); let c_W : ℝ := intervalIntegral (fun u : ℝ => W u * W (1 - u)) 0 1 MeasureTheory.volume; let C₂ : ℝ := tprod (fun p : ℕ => if Nat.Prime p ∧ 2 < p then (1 - 1 / ((p : ℝ) - 1) ^ 2) else 1); let S_gold : ℕ → ℝ := fun v => 2 * C₂ * Finset.prod (v.primeFactors.filter (fun p => 2 < p)) (fun p => ((p : ℝ) - 1) / ((p : ℝ) - 2)); |Finset.sum (Finset.Icc 1 M) (fun m => φ ((m : ℝ) / (M : ℝ)) * R_W (N - 2 * m ^ 2)) - c_W * (N : ℝ) * Finset.sum (Finset.Icc 1 M) (fun m => φ ((m : ℝ) / (M : ℝ)) * S_gold (N - 2 * m ^ 2))| ≤ C * (N : ℝ) * (Real.log (N : ℝ)) ^ ((5 : ℝ) / 4) * Real.sqrt (M : ℝ) :=
  Conjectures.Goldbach.SingleNSquareShiftAsymptoticGrhAux.main_theorem
