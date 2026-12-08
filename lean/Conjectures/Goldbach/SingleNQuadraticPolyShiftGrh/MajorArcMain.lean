import Mathlib
import Conjectures.Goldbach.SingleNMajorMainAndSieveL2
import Conjectures.Goldbach.SingleNSquareShiftFiveHalvesGrh
import Conjectures.Goldbach.SingleNQuadraticPolyShiftGrh.PolyPoisson
import Conjectures.Goldbach.SingleNQuadraticPolyShiftGrh.SingularTail

/-
Circle identity, Parseval bounds, and major-arc main term reduction to the
truncated singular series for polynomial shifts P(m) = a m^2 + b m + c (a >= 1),
adapted from Conjectures.Goldbach.SingleNSquareShiftAsymptoticGrh and
Conjectures.Goldbach.SingleNMajorMainAndSieveL2.
-/

open scoped BigOperators
open Complex MeasureTheory Filter Topology
open Conjectures.Goldbach
open Conjectures.Goldbach.SingleNQuadraticPolyShiftGrh.PolyPoisson
open Conjectures.Goldbach.SingleNQuadraticPolyShiftGrh.SingularTail

namespace Conjectures.Goldbach.SingleNQuadraticPolyShiftGrh.MajorArcMain

noncomputable section

private lemma e_eq_five_halves (t : ℝ) :
    PolyPoisson.e t = SingleNSquareShiftFiveHalvesGrhAux.e t := rfl

private lemma e_eq_major (t : ℝ) :
    PolyPoisson.e t = SingleNMajorMainAndSieveL2Aux.e t := rfl

private lemma abs_ten_mul_bounds {x : ℤ} {N : ℕ} (h : 10 * |x| < (N : ℤ)) :
    -(N : ℤ) < 10 * x ∧ 10 * x < (N : ℤ) := by
  have h1 : x ≤ |x| := le_abs_self x
  have h2 : -x ≤ |x| := neg_le_abs x
  constructor <;> linarith

lemma parseval_P_W_le {W : ℝ → ℝ} {KW0 : ℝ} (hKW0 : 0 ≤ KW0)
    (hWbdd : ∀ x : ℝ, |W x| ≤ KW0) (N : ℕ) (hN : 2 ≤ N) :
    intervalIntegral (fun α : ℝ => ‖SingleNSquareShiftFiveHalvesGrhAux.P_sum W N α‖ ^ 2) 0 1 volume ≤
      2 * KW0 ^ 2 * (N : ℝ) * Real.log (N : ℝ) := by
  have hpar := SingleNSquareShiftFiveHalvesGrhAux.parseval_trig_sum N
    (fun n => W ((n : ℝ) / (N : ℝ)) * SingleNSquareShiftFiveHalvesGrhAux.θw n)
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
    have hθsq : SingleNSquareShiftFiveHalvesGrhAux.θw n ^ 2 ≤
        Real.log (N : ℝ) * SingleNSquareShiftFiveHalvesGrhAux.θw n := by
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

lemma parseval_Marc_W_le {W : ℝ → ℝ} {KW0 : ℝ} (hKW0 : 0 ≤ KW0)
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

private lemma W_support_bounds {W : ℝ → ℝ}
    (hWsupp : Function.support W ⊆ Set.Icc (1 / 5 : ℝ) (4 / 5))
    {N n : ℕ} (hN10 : 10 ≤ N) (hWne : W ((n : ℝ) / (N : ℝ)) ≠ 0) :
    N ≤ 5 * n ∧ 5 * n ≤ 4 * N := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hmem := hWsupp (Function.mem_support.mpr hWne)
  have hlo : (N : ℝ) ≤ 5 * (n : ℝ) := by
    have h1 := (le_div_iff₀ hNpos).mp hmem.1; linarith
  have hhi : 5 * (n : ℝ) ≤ 4 * (N : ℝ) := by
    have h1 := (div_le_iff₀ hNpos).mp hmem.2; linarith
  exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩

lemma circle_identity_poly (a : ℕ) (b c : ℤ) (W φ : ℝ → ℝ)
    (hWsupp : Function.support W ⊆ Set.Icc (1 / 5 : ℝ) (4 / 5))
    (N M : ℕ) (hN10 : 10 ≤ N)
    (hP_small : ∀ m ∈ Finset.Icc 1 M, 10 * |2 * polyVal a b c m| < (N : ℤ)) :
    (intervalIntegral (fun α : ℝ =>
      SingleNSquareShiftFiveHalvesGrhAux.P_sum W N α ^ 2 *
        F_poly a b c φ M α * SingleNSquareShiftFiveHalvesGrhAux.e (-(N : ℝ) * α))
      0 1 volume).re =
    ∑ m ∈ Finset.Icc 1 M, φ ((m : ℝ) / (M : ℝ)) *
      SingleNSquareShiftFiveHalvesGrhAux.R_W_fn W N (((N : ℤ) - 2 * polyVal a b c m).toNat) := by
  let w : ℕ → ℝ := fun n => W ((n : ℝ) / (N : ℝ)) * SingleNSquareShiftFiveHalvesGrhAux.θw n
  have hw0 : w 0 = 0 := by simp [w, SingleNSquareShiftFiveHalvesGrhAux.θw]
  have hexpand : ∀ α : ℝ,
      SingleNSquareShiftFiveHalvesGrhAux.P_sum W N α ^ 2 * F_poly a b c φ M α *
        SingleNSquareShiftFiveHalvesGrhAux.e (-(N : ℝ) * α) =
      ∑ m ∈ Finset.Icc 1 M, ∑ n₁ ∈ Finset.Icc 1 N, ∑ n₂ ∈ Finset.Icc 1 N,
        ((φ ((m : ℝ) / (M : ℝ)) * (w n₁ * w n₂) : ℝ) : ℂ) *
          SingleNSquareShiftFiveHalvesGrhAux.e
            ((((n₁ : ℤ) + (n₂ : ℤ) + 2 * polyVal a b c m - (N : ℤ) : ℤ) : ℝ) * α) := by
    intro α
    unfold SingleNSquareShiftFiveHalvesGrhAux.P_sum F_poly
    rw [sq]
    have hstep1 :
        (∑ n₁ ∈ Finset.Icc 1 N, (w n₁ : ℂ) * SingleNSquareShiftFiveHalvesGrhAux.e ((n₁ : ℝ) * α)) *
        (∑ n₂ ∈ Finset.Icc 1 N, (w n₂ : ℂ) * SingleNSquareShiftFiveHalvesGrhAux.e ((n₂ : ℝ) * α)) *
        (∑ m ∈ Finset.Icc 1 M, (φ ((m : ℝ) / (M : ℝ)) : ℂ) *
          PolyPoisson.e (2 * ((a : ℝ) * (m : ℝ) ^ 2 + (b : ℝ) * (m : ℝ) + (c : ℝ)) * α)) *
        SingleNSquareShiftFiveHalvesGrhAux.e (-(N : ℝ) * α) =
        ∑ m ∈ Finset.Icc 1 M,
          ((∑ n₁ ∈ Finset.Icc 1 N, (w n₁ : ℂ) * SingleNSquareShiftFiveHalvesGrhAux.e ((n₁ : ℝ) * α)) *
           (∑ n₂ ∈ Finset.Icc 1 N, (w n₂ : ℂ) * SingleNSquareShiftFiveHalvesGrhAux.e ((n₂ : ℝ) * α))) *
          ((φ ((m : ℝ) / (M : ℝ)) : ℂ) *
            SingleNSquareShiftFiveHalvesGrhAux.e (2 * ((a : ℝ) * (m : ℝ) ^ 2 + (b : ℝ) * (m : ℝ) + (c : ℝ)) * α)) *
          SingleNSquareShiftFiveHalvesGrhAux.e (-(N : ℝ) * α) := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ => by rw [e_eq_five_halves]
    rw [hstep1]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n₁ _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n₂ _ => ?_
    have heq : SingleNSquareShiftFiveHalvesGrhAux.e ((n₁ : ℝ) * α) *
          SingleNSquareShiftFiveHalvesGrhAux.e ((n₂ : ℝ) * α) *
          SingleNSquareShiftFiveHalvesGrhAux.e (2 * ((a : ℝ) * (m : ℝ) ^ 2 + (b : ℝ) * (m : ℝ) + (c : ℝ)) * α) *
          SingleNSquareShiftFiveHalvesGrhAux.e (-(N : ℝ) * α) =
        SingleNSquareShiftFiveHalvesGrhAux.e
          ((((n₁ : ℤ) + (n₂ : ℤ) + 2 * polyVal a b c m - (N : ℤ) : ℤ) : ℝ) * α) := by
      rw [← SingleNSquareShiftFiveHalvesGrhAux.e_add, ← SingleNSquareShiftFiveHalvesGrhAux.e_add,
        ← SingleNSquareShiftFiveHalvesGrhAux.e_add]
      congr 1; unfold polyVal; push_cast; ring
    calc ((w n₁ : ℂ) * SingleNSquareShiftFiveHalvesGrhAux.e ((n₁ : ℝ) * α)) *
            ((w n₂ : ℂ) * SingleNSquareShiftFiveHalvesGrhAux.e ((n₂ : ℝ) * α)) *
            ((φ ((m : ℝ) / (M : ℝ)) : ℂ) *
              SingleNSquareShiftFiveHalvesGrhAux.e (2 * ((a : ℝ) * (m : ℝ) ^ 2 + (b : ℝ) * (m : ℝ) + (c : ℝ)) * α)) *
            SingleNSquareShiftFiveHalvesGrhAux.e (-(N : ℝ) * α)
        = ((φ ((m : ℝ) / (M : ℝ)) : ℂ) * ((w n₁ : ℂ) * (w n₂ : ℂ))) *
            (SingleNSquareShiftFiveHalvesGrhAux.e ((n₁ : ℝ) * α) *
              SingleNSquareShiftFiveHalvesGrhAux.e ((n₂ : ℝ) * α) *
              SingleNSquareShiftFiveHalvesGrhAux.e (2 * ((a : ℝ) * (m : ℝ) ^ 2 + (b : ℝ) * (m : ℝ) + (c : ℝ)) * α) *
              SingleNSquareShiftFiveHalvesGrhAux.e (-(N : ℝ) * α)) := by ring
      _ = ((φ ((m : ℝ) / (M : ℝ)) * (w n₁ * w n₂) : ℝ) : ℂ) *
            SingleNSquareShiftFiveHalvesGrhAux.e
              ((((n₁ : ℤ) + (n₂ : ℤ) + 2 * polyVal a b c m - (N : ℤ) : ℤ) : ℝ) * α) := by
          rw [heq]; push_cast; ring
  have hC :
      intervalIntegral (fun α : ℝ =>
        SingleNSquareShiftFiveHalvesGrhAux.P_sum W N α ^ 2 * F_poly a b c φ M α *
          SingleNSquareShiftFiveHalvesGrhAux.e (-(N : ℝ) * α))
        0 1 volume =
      ((∑ m ∈ Finset.Icc 1 M, φ ((m : ℝ) / (M : ℝ)) *
        SingleNSquareShiftFiveHalvesGrhAux.R_W_fn W N (((N : ℤ) - 2 * polyVal a b c m).toNat) : ℝ) : ℂ) := by
    rw [intervalIntegral.integral_congr (fun α _ => hexpand α)]
    have hcont3 : ∀ (m n₁ n₂ : ℕ), Continuous (fun α : ℝ =>
        ((φ ((m : ℝ) / (M : ℝ)) * (w n₁ * w n₂) : ℝ) : ℂ) *
          SingleNSquareShiftFiveHalvesGrhAux.e
            ((((n₁ : ℤ) + (n₂ : ℤ) + 2 * polyVal a b c m - (N : ℤ) : ℤ) : ℝ) * α)) :=
      fun _ _ _ => continuous_const.mul (SingleNSquareShiftFiveHalvesGrhAux.e_continuous.comp (continuous_const.mul continuous_id))
    rw [SingleNSquareShiftFiveHalvesGrhAux.int_finset_sum]
    · rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      have h10Pm := abs_ten_mul_bounds (hP_small m hm)
      set v : ℕ := ((N : ℤ) - 2 * polyVal a b c m).toNat
      have hv_z : (v : ℤ) = (N : ℤ) - 2 * polyVal a b c m := Int.toNat_of_nonneg (by omega)
      have hv_lo : 9 * N < 10 * v := by omega
      have hv_hi : 10 * v < 11 * N := by omega
      rw [SingleNSquareShiftFiveHalvesGrhAux.int_finset_sum]
      · have hstep : ∀ n₁ ∈ Finset.Icc 1 N,
            intervalIntegral (fun α : ℝ => ∑ n₂ ∈ Finset.Icc 1 N,
              ((φ ((m : ℝ) / (M : ℝ)) * (w n₁ * w n₂) : ℝ) : ℂ) *
                SingleNSquareShiftFiveHalvesGrhAux.e
                  ((((n₁ : ℤ) + (n₂ : ℤ) + 2 * polyVal a b c m - (N : ℤ) : ℤ) : ℝ) * α))
              0 1 volume =
            ((φ ((m : ℝ) / (M : ℝ)) * (w n₁ * w (v - n₁)) : ℝ) : ℂ) := by
          intro n₁ hn₁
          rw [SingleNSquareShiftFiveHalvesGrhAux.int_finset_sum]
          · have hev : ∀ n₂ ∈ Finset.Icc 1 N,
                intervalIntegral (fun α : ℝ =>
                  ((φ ((m : ℝ) / (M : ℝ)) * (w n₁ * w n₂) : ℝ) : ℂ) *
                    SingleNSquareShiftFiveHalvesGrhAux.e
                      ((((n₁ : ℤ) + (n₂ : ℤ) + 2 * polyVal a b c m - (N : ℤ) : ℤ) : ℝ) * α))
                  0 1 volume =
                if n₁ + n₂ = v then ((φ ((m : ℝ) / (M : ℝ)) * (w n₁ * w n₂) : ℝ) : ℂ) else 0 := by
              intro n₂ _
              rw [intervalIntegral.integral_const_mul, SingleNSquareShiftFiveHalvesGrhAux.integral_e_int]
              have hiff : ((n₁ : ℤ) + (n₂ : ℤ) + 2 * polyVal a b c m - (N : ℤ) = 0) ↔ n₁ + n₂ = v := by
                constructor <;> intro h <;> omega
              by_cases h : n₁ + n₂ = v
              · simp [hiff.mpr h, h]
              · simp [mt hiff.mp h, h]
            rw [Finset.sum_congr rfl hev]
            by_cases hWne : W ((n₁ : ℝ) / (N : ℝ)) = 0
            · have hwn : w n₁ = 0 := by simp [w, hWne]
              simp [hwn]
            · obtain ⟨hlo, hhi⟩ := W_support_bounds hWsupp hN10 hWne
              have hmem : v - n₁ ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
              rw [Finset.sum_eq_single (v - n₁)]
              · simp [show n₁ + (v - n₁) = v by omega]
              · intro n₂ _ hne; simp [show n₁ + n₂ ≠ v by omega]
              · intro hnot; exact absurd hmem hnot
          · exact fun n₂ _ => (hcont3 m n₁ n₂).intervalIntegrable 0 1
        rw [Finset.sum_congr rfl hstep]
        have hR : SingleNSquareShiftFiveHalvesGrhAux.R_W_fn W N v = ∑ n₁ ∈ Finset.Icc 1 N, w n₁ * w (v - n₁) := by
          unfold SingleNSquareShiftFiveHalvesGrhAux.R_W_fn
          have hsub1 : Finset.Icc 1 (min N (v - 1)) ⊆ Finset.range (v + 1) := fun n₁ hn₁ => by
            have := (Finset.mem_Icc.mp hn₁).2; exact Finset.mem_range.mpr (by omega)
          have hsub2 : Finset.Icc 1 (min N (v - 1)) ⊆ Finset.Icc 1 N := fun n₁ hn₁ => by
            obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hn₁
            exact Finset.mem_Icc.mpr ⟨h1, le_trans h2 (min_le_left _ _)⟩
          have hzero : ∀ n₁, n₁ ∉ Finset.Icc 1 (min N (v - 1)) → w n₁ * w (v - n₁) = 0 := by
            intro n₁ hnot
            by_cases hWne : W ((n₁ : ℝ) / (N : ℝ)) = 0
            · simp [w, hWne]
            · obtain ⟨hlo, hhi⟩ := W_support_bounds hWsupp hN10 hWne
              exfalso; apply hnot
              exact Finset.mem_Icc.mpr ⟨by omega, le_min (by omega) (by omega)⟩
          rw [← Finset.sum_subset hsub1 (fun n₁ _ hnot => hzero n₁ hnot),
            ← Finset.sum_subset hsub2 (fun n₁ _ hnot => hzero n₁ hnot)]
        rw [hR, Finset.mul_sum, Complex.ofReal_sum]
      · exact fun n₁ _ => (SingleNSquareShiftFiveHalvesGrhAux.cont_finset_sum _ fun n₂ _ => hcont3 m n₁ n₂).intervalIntegrable 0 1
    · exact fun m _ =>
        (SingleNSquareShiftFiveHalvesGrhAux.cont_finset_sum _ fun n₁ _ =>
          SingleNSquareShiftFiveHalvesGrhAux.cont_finset_sum _ fun n₂ _ => hcont3 m n₁ n₂).intervalIntegrable 0 1
  rw [hC, Complex.ofReal_re]

lemma circle_split_poly (a : ℕ) (b c : ℤ) (W φ : ℝ → ℝ) {N M R₀ : ℕ}
    (hR₀ : 1 ≤ R₀) (h10 : 10 * R₀ ≤ M) :
    intervalIntegral (fun α : ℝ =>
      SingleNSquareShiftFiveHalvesGrhAux.P_sum W N α ^ 2 *
        F_poly a b c φ M α * SingleNSquareShiftFiveHalvesGrhAux.e (-(N : ℝ) * α))
      0 1 volume =
    (∑ r ∈ Finset.Icc 1 R₀,
      ∑ k ∈ (Finset.Icc 1 r).filter (fun k => Nat.Coprime k r),
        let q₁ : ℕ := (2 * r) / Nat.gcd k (2 * r)
        let q₂ : ℕ := (2 * r) / Nat.gcd (k + r) (2 * r)
        let rad : ℝ := SingleNSquareShiftFiveHalvesGrhAux.arcRad M R₀ r
        intervalIntegral (fun β : ℝ =>
          (SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q₁ β ^ 2 *
              SingleNSquareShiftFiveHalvesGrhAux.e (-(N : ℝ) * ((k : ℝ) / (2 * (r : ℝ)) + β)) +
            SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q₂ β ^ 2 *
              SingleNSquareShiftFiveHalvesGrhAux.e (-(N : ℝ) * (((k : ℝ) + (r : ℝ)) / (2 * (r : ℝ)) + β))) *
            F_poly a b c φ M ((k : ℝ) / (2 * (r : ℝ)) + β))
          (-rad) rad volume) +
    (∑ r ∈ Finset.Icc 1 R₀,
      ∑ k ∈ (Finset.Icc 1 r).filter (fun k => Nat.Coprime k r),
        let q₁ : ℕ := (2 * r) / Nat.gcd k (2 * r)
        let q₂ : ℕ := (2 * r) / Nat.gcd (k + r) (2 * r)
        let rad : ℝ := SingleNSquareShiftFiveHalvesGrhAux.arcRad M R₀ r
        intervalIntegral (fun β : ℝ =>
          ((SingleNSquareShiftFiveHalvesGrhAux.P_sum W N ((k : ℝ) / (2 * (r : ℝ)) + β) ^ 2 -
              SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q₁ β ^ 2) *
              SingleNSquareShiftFiveHalvesGrhAux.e (-(N : ℝ) * ((k : ℝ) / (2 * (r : ℝ)) + β)) +
            (SingleNSquareShiftFiveHalvesGrhAux.P_sum W N (((k : ℝ) + (r : ℝ)) / (2 * (r : ℝ)) + β) ^ 2 -
              SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q₂ β ^ 2) *
              SingleNSquareShiftFiveHalvesGrhAux.e (-(N : ℝ) * (((k : ℝ) + (r : ℝ)) / (2 * (r : ℝ)) + β))) *
            F_poly a b c φ M ((k : ℝ) / (2 * (r : ℝ)) + β))
          (-rad) rad volume) +
    ∫ α in (Set.Icc ((R₀ : ℝ) / (4 * (M : ℝ) ^ 2)) ((R₀ : ℝ) / (4 * (M : ℝ) ^ 2) + 1) \
      ⋃ x ∈ SingleNSquareShiftFiveHalvesGrhAux.arcIndex R₀, SingleNSquareShiftFiveHalvesGrhAux.arcSet M R₀ x.1 x.2.1 x.2.2),
      SingleNSquareShiftFiveHalvesGrhAux.P_sum W N α ^ 2 * F_poly a b c φ M α *
        SingleNSquareShiftFiveHalvesGrhAux.e (-(N : ℝ) * α) := by
  let F : ℝ → ℂ := fun α => SingleNSquareShiftFiveHalvesGrhAux.P_sum W N α ^ 2 *
    F_poly a b c φ M α * SingleNSquareShiftFiveHalvesGrhAux.e (-(N : ℝ) * α)
  have hFcont : Continuous F :=
    (((SingleNSquareShiftFiveHalvesGrhAux.P_sum_continuous W N).pow 2).mul
      (F_poly_continuous a b c φ M)).mul
      (SingleNSquareShiftFiveHalvesGrhAux.e_continuous.comp (continuous_const.mul continuous_id))
  have hFper : Function.Periodic F 1 := by
    intro α; dsimp only [F]
    rw [SingleNSquareShiftFiveHalvesGrhAux.P_sum_periodic W N α, F_poly_periodic a b c φ M α]
    have he : -(N : ℝ) * (α + 1) = -(N : ℝ) * α + ((-(N : ℤ) : ℤ) : ℝ) := by push_cast; ring
    rw [he, SingleNSquareShiftFiveHalvesGrhAux.e_add_int]
  have hsplit := SingleNSquareShiftFiveHalvesGrhAux.major_minor_integral_split hR₀ h10 F hFcont hFper
  dsimp only at hsplit
  rw [hsplit]
  congr 1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hrad_cont1 : Continuous (fun β : ℝ =>
      (SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N ((2 * r) / Nat.gcd k (2 * r)) β ^ 2 *
          SingleNSquareShiftFiveHalvesGrhAux.e (-(N : ℝ) * ((k : ℝ) / (2 * (r : ℝ)) + β)) +
        SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N ((2 * r) / Nat.gcd (k + r) (2 * r)) β ^ 2 *
          SingleNSquareShiftFiveHalvesGrhAux.e (-(N : ℝ) * (((k : ℝ) + (r : ℝ)) / (2 * (r : ℝ)) + β))) *
        F_poly a b c φ M ((k : ℝ) / (2 * (r : ℝ)) + β)) :=
    ((((SingleNSquareShiftFiveHalvesGrhAux.M_arc_continuous W N _).pow 2).mul
      (SingleNSquareShiftFiveHalvesGrhAux.e_continuous.comp (continuous_const.mul (continuous_const.add continuous_id)))).add
      (((SingleNSquareShiftFiveHalvesGrhAux.M_arc_continuous W N _).pow 2).mul
      (SingleNSquareShiftFiveHalvesGrhAux.e_continuous.comp (continuous_const.mul (continuous_const.add continuous_id))))).mul
      ((F_poly_continuous a b c φ M).comp (continuous_const.add continuous_id))
  have hrad_cont2 : Continuous (fun β : ℝ =>
      ((SingleNSquareShiftFiveHalvesGrhAux.P_sum W N ((k : ℝ) / (2 * (r : ℝ)) + β) ^ 2 -
          SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N ((2 * r) / Nat.gcd k (2 * r)) β ^ 2) *
          SingleNSquareShiftFiveHalvesGrhAux.e (-(N : ℝ) * ((k : ℝ) / (2 * (r : ℝ)) + β)) +
        (SingleNSquareShiftFiveHalvesGrhAux.P_sum W N (((k : ℝ) + (r : ℝ)) / (2 * (r : ℝ)) + β) ^ 2 -
          SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N ((2 * r) / Nat.gcd (k + r) (2 * r)) β ^ 2) *
          SingleNSquareShiftFiveHalvesGrhAux.e (-(N : ℝ) * (((k : ℝ) + (r : ℝ)) / (2 * (r : ℝ)) + β))) *
        F_poly a b c φ M ((k : ℝ) / (2 * (r : ℝ)) + β)) :=
    (((((SingleNSquareShiftFiveHalvesGrhAux.P_sum_continuous W N).comp (continuous_const.add continuous_id)).pow 2 |>.sub
        ((SingleNSquareShiftFiveHalvesGrhAux.M_arc_continuous W N _).pow 2)).mul
      (SingleNSquareShiftFiveHalvesGrhAux.e_continuous.comp (continuous_const.mul (continuous_const.add continuous_id)))).add
      ((((SingleNSquareShiftFiveHalvesGrhAux.P_sum_continuous W N).comp (continuous_const.add continuous_id)).pow 2 |>.sub
        ((SingleNSquareShiftFiveHalvesGrhAux.M_arc_continuous W N _).pow 2)).mul
      (SingleNSquareShiftFiveHalvesGrhAux.e_continuous.comp (continuous_const.mul (continuous_const.add continuous_id))))).mul
      ((F_poly_continuous a b c φ M).comp (continuous_const.add continuous_id))
  rw [← intervalIntegral.integral_add (hrad_cont1.intervalIntegrable _ _) (hrad_cont2.intervalIntegrable _ _)]
  refine intervalIntegral.integral_congr fun β _ => ?_
  have hrpos : (r : ℝ) ≠ 0 := by
    have : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    exact_mod_cast (by omega : r ≠ 0)
  dsimp only [F, SingleNSquareShiftFiveHalvesGrhAux.arcCenter]
  have h2 : ((k : ℝ) + (r : ℝ)) / (2 * (r : ℝ)) + β = ((k : ℝ) / (2 * (r : ℝ)) + β) + 1 / 2 := by
    field_simp [hrpos]; ring
  rw [h2, F_poly_half_periodic a b c φ M]
  ring

lemma poly_major_arc_rc_sum_eq (a : ℕ) (b c_poly : ℤ) (W φ : ℝ → ℝ) (N M R₀ K r : ℕ)
    (hKeq : N = 2 * K) (hr1 : 1 ≤ r)
    (hpos : ∀ m ∈ Finset.Icc 1 M, 0 ≤ (K : ℤ) - polyVal a b c_poly m) :
    let V : ℝ → ℂ := fun β => ∑ n ∈ Finset.Icc 1 N, (W ((n : ℝ) / (N : ℝ)) : ℂ) * SingleNMajorMainAndSieveL2Aux.e ((n : ℝ) * β)
    ∑ k ∈ (Finset.Icc 1 r).filter (fun k => Nat.Coprime k r),
      (intervalIntegral (fun β : ℝ =>
        (SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N ((2 * r) / Nat.gcd k (2 * r)) β ^ 2 *
            SingleNSquareShiftFiveHalvesGrhAux.e (-(N : ℝ) * ((k : ℝ) / (2 * (r : ℝ)) + β)) +
          SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N ((2 * r) / Nat.gcd (k + r) (2 * r)) β ^ 2 *
            SingleNSquareShiftFiveHalvesGrhAux.e (-(N : ℝ) * (((k : ℝ) + (r : ℝ)) / (2 * (r : ℝ)) + β))) *
        F_poly a b c_poly φ M ((k : ℝ) / (2 * (r : ℝ)) + β))
        (-((R₀ : ℝ) / (8 * (r : ℝ) * (M : ℝ) ^ 2)))
        ((R₀ : ℝ) / (8 * (r : ℝ) * (M : ℝ) ^ 2)) volume) =
    if ¬ 2 ∣ r then
      ((2 * (((ArithmeticFunction.moebius r : ℤ) : ℝ) / (Nat.totient r : ℝ)) ^ 2 : ℝ) : ℂ) *
        ∑ m ∈ Finset.Icc 1 M, (φ ((m : ℝ) / (M : ℝ)) : ℂ) *
          (∑ k ∈ (Finset.Icc 1 r).filter (fun k => Nat.Coprime k r),
            SingleNMajorMainAndSieveL2Aux.e (-(((polyShiftK a b c_poly K m : ℕ) : ℝ) * (k : ℝ) / (r : ℝ)))) *
          intervalIntegral (fun β : ℝ =>
            V β ^ 2 * SingleNMajorMainAndSieveL2Aux.e (-(((((N : ℤ) - 2 * polyVal a b c_poly m).toNat : ℕ) : ℝ) * β)))
            (-((R₀ : ℝ) / (8 * (r : ℝ) * (M : ℝ) ^ 2)))
            ((R₀ : ℝ) / (8 * (r : ℝ) * (M : ℝ) ^ 2)) volume
    else 0 := by
  intro V
  have hrne : (r : ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
  have hVcont : Continuous V := SingleNMajorMainAndSieveL2Aux.continuous_sum_complex _ fun n _ =>
    continuous_const.mul (SingleNMajorMainAndSieveL2Aux.continuous_e.comp (continuous_const.mul continuous_id))
  have hinteg_eq : ∀ k ∈ (Finset.Icc 1 r).filter (fun k => Nat.Coprime k r), ∀ β : ℝ,
      (SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N ((2 * r) / Nat.gcd k (2 * r)) β ^ 2 *
          SingleNSquareShiftFiveHalvesGrhAux.e (-(N : ℝ) * ((k : ℝ) / (2 * (r : ℝ)) + β)) +
        SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N ((2 * r) / Nat.gcd (k + r) (2 * r)) β ^ 2 *
          SingleNSquareShiftFiveHalvesGrhAux.e (-(N : ℝ) * (((k : ℝ) + (r : ℝ)) / (2 * (r : ℝ)) + β))) *
      F_poly a b c_poly φ M ((k : ℝ) / (2 * (r : ℝ)) + β) =
      (if ¬ 2 ∣ r then
        ((2 * (((ArithmeticFunction.moebius r : ℤ) : ℝ) / (Nat.totient r : ℝ)) ^ 2 : ℝ) : ℂ) *
          ∑ m ∈ Finset.Icc 1 M, (φ ((m : ℝ) / (M : ℝ)) : ℂ) *
            SingleNMajorMainAndSieveL2Aux.e (-(((polyShiftK a b c_poly K m : ℕ) : ℝ) * (k : ℝ) / (r : ℝ))) *
            (V β ^ 2 * SingleNMajorMainAndSieveL2Aux.e (-(((((N : ℤ) - 2 * polyVal a b c_poly m).toNat : ℕ) : ℝ) * β)))
      else 0) := by
    intro k hk β
    have hcop : Nat.Coprime k r := (Finset.mem_filter.mp hk).2
    have he_shift : SingleNSquareShiftFiveHalvesGrhAux.e (-(N : ℝ) * (((k : ℝ) + (r : ℝ)) / (2 * (r : ℝ)) + β)) =
        SingleNSquareShiftFiveHalvesGrhAux.e (-(N : ℝ) * ((k : ℝ) / (2 * (r : ℝ)) + β)) := by
      have harg : -(N : ℝ) * (((k : ℝ) + (r : ℝ)) / (2 * (r : ℝ)) + β) =
          -(N : ℝ) * ((k : ℝ) / (2 * (r : ℝ)) + β) + ((-K : ℤ) : ℝ) := by
        have hNR : (N : ℝ) = 2 * (K : ℝ) := by exact_mod_cast hKeq
        rw [hNR]; push_cast; field_simp [hrne]; ring
      rw [harg, SingleNSquareShiftFiveHalvesGrhAux.e_add, SingleNSquareShiftFiveHalvesGrhAux.e_int, mul_one]
    rw [he_shift]
    set q₁ := (2 * r) / Nat.gcd k (2 * r)
    set q₂ := (2 * r) / Nat.gcd (k + r) (2 * r)
    have hfactor : SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q₁ β ^ 2 *
          SingleNSquareShiftFiveHalvesGrhAux.e (-(N : ℝ) * ((k : ℝ) / (2 * (r : ℝ)) + β)) +
        SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q₂ β ^ 2 *
          SingleNSquareShiftFiveHalvesGrhAux.e (-(N : ℝ) * ((k : ℝ) / (2 * (r : ℝ)) + β)) =
        (((((ArithmeticFunction.moebius q₁ : ℤ) : ℝ) / (Nat.totient q₁ : ℝ)) ^ 2 +
          (((ArithmeticFunction.moebius q₂ : ℤ) : ℝ) / (Nat.totient q₂ : ℝ)) ^ 2 : ℝ) : ℂ) *
        (V β ^ 2 * SingleNMajorMainAndSieveL2Aux.e (-(N : ℝ) * ((k : ℝ) / (2 * (r : ℝ)) + β))) := by
      unfold SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn
      dsimp only [V]
      have he_eq : SingleNSquareShiftFiveHalvesGrhAux.e = SingleNMajorMainAndSieveL2Aux.e := rfl
      rw [he_eq]
      push_cast; ring
    rw [hfactor]
    by_cases hodd : ¬ 2 ∣ r
    · rw [if_pos hodd, SingleNMajorMainAndSieveL2Aux.odd_r_arc_coeff_eq hodd hcop]
      unfold F_poly
      rw [mul_assoc]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hpm : 0 ≤ (K : ℤ) - polyVal a b c_poly m := hpos m hm
      have hu_z : (polyShiftK a b c_poly K m : ℤ) = (K : ℤ) - polyVal a b c_poly m :=
        Int.toNat_of_nonneg hpm
      have hv_z : (((N : ℤ) - 2 * polyVal a b c_poly m).toNat : ℤ) = (N : ℤ) - 2 * polyVal a b c_poly m :=
        Int.toNat_of_nonneg (by omega)
      have hu_R : ((polyShiftK a b c_poly K m : ℕ) : ℝ) =
          (K : ℝ) - ((a : ℝ) * (m : ℝ) ^ 2 + (b : ℝ) * (m : ℝ) + (c_poly : ℝ)) := by
        have h1 : (((polyShiftK a b c_poly K m : ℕ) : ℤ) : ℝ) = (((K : ℤ) - polyVal a b c_poly m : ℤ) : ℝ) := by
          exact_mod_cast hu_z
        rw [Int.cast_natCast] at h1
        rw [h1]; unfold polyVal; push_cast; ring
      have hv_R : ((((N : ℤ) - 2 * polyVal a b c_poly m).toNat : ℕ) : ℝ) =
          (N : ℝ) - 2 * ((a : ℝ) * (m : ℝ) ^ 2 + (b : ℝ) * (m : ℝ) + (c_poly : ℝ)) := by
        have h1 : (((((N : ℤ) - 2 * polyVal a b c_poly m).toNat : ℕ) : ℤ) : ℝ) =
            (((N : ℤ) - 2 * polyVal a b c_poly m : ℤ) : ℝ) := by
          exact_mod_cast hv_z
        rw [Int.cast_natCast] at h1
        rw [h1]; unfold polyVal; push_cast; ring
      have hNR : (N : ℝ) = 2 * (K : ℝ) := by exact_mod_cast hKeq
      have harg : -(N : ℝ) * ((k : ℝ) / (2 * (r : ℝ)) + β) +
            2 * ((a : ℝ) * (m : ℝ) ^ 2 + (b : ℝ) * (m : ℝ) + (c_poly : ℝ)) * ((k : ℝ) / (2 * (r : ℝ)) + β) =
          -(((polyShiftK a b c_poly K m : ℕ) : ℝ) * (k : ℝ) / (r : ℝ)) +
            -(((((N : ℤ) - 2 * polyVal a b c_poly m).toNat : ℕ) : ℝ) * β) := by
        rw [hu_R, hv_R, hNR]; field_simp [hrne]; ring
      rw [e_eq_major]
      calc V β ^ 2 * SingleNMajorMainAndSieveL2Aux.e (-(N : ℝ) * ((k : ℝ) / (2 * (r : ℝ)) + β)) *
            ((φ ((m : ℝ) / (M : ℝ)) : ℂ) *
              SingleNMajorMainAndSieveL2Aux.e (2 * ((a : ℝ) * (m : ℝ) ^ 2 + (b : ℝ) * (m : ℝ) + (c_poly : ℝ)) *
                ((k : ℝ) / (2 * (r : ℝ)) + β)))
          = (φ ((m : ℝ) / (M : ℝ)) : ℂ) *
              (SingleNMajorMainAndSieveL2Aux.e (-(N : ℝ) * ((k : ℝ) / (2 * (r : ℝ)) + β)) *
                SingleNMajorMainAndSieveL2Aux.e (2 * ((a : ℝ) * (m : ℝ) ^ 2 + (b : ℝ) * (m : ℝ) + (c_poly : ℝ)) *
                  ((k : ℝ) / (2 * (r : ℝ)) + β))) * V β ^ 2 := by ring
        _ = (φ ((m : ℝ) / (M : ℝ)) : ℂ) *
              (SingleNMajorMainAndSieveL2Aux.e (-(((polyShiftK a b c_poly K m : ℕ) : ℝ) * (k : ℝ) / (r : ℝ))) *
                SingleNMajorMainAndSieveL2Aux.e (-(((((N : ℤ) - 2 * polyVal a b c_poly m).toNat : ℕ) : ℝ) * β))) *
              V β ^ 2 := by rw [← SingleNMajorMainAndSieveL2Aux.e_add, harg, SingleNMajorMainAndSieveL2Aux.e_add]
        _ = (φ ((m : ℝ) / (M : ℝ)) : ℂ) *
              SingleNMajorMainAndSieveL2Aux.e (-(((polyShiftK a b c_poly K m : ℕ) : ℝ) * (k : ℝ) / (r : ℝ))) *
              (V β ^ 2 * SingleNMajorMainAndSieveL2Aux.e (-(((((N : ℤ) - 2 * polyVal a b c_poly m).toNat : ℕ) : ℝ) * β))) := by ring
    · rw [if_neg hodd]
      have hev : 2 ∣ r := by tauto
      rw [SingleNMajorMainAndSieveL2Aux.even_r_arc_coeff_zero hr1 hev hcop]
      simp
  by_cases hodd : ¬ 2 ∣ r
  · rw [if_pos hodd]
    have hsum1 : ∀ k ∈ (Finset.Icc 1 r).filter (fun k => Nat.Coprime k r),
        intervalIntegral (fun β : ℝ =>
          (SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N ((2 * r) / Nat.gcd k (2 * r)) β ^ 2 *
              SingleNSquareShiftFiveHalvesGrhAux.e (-(N : ℝ) * ((k : ℝ) / (2 * (r : ℝ)) + β)) +
            SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N ((2 * r) / Nat.gcd (k + r) (2 * r)) β ^ 2 *
              SingleNSquareShiftFiveHalvesGrhAux.e (-(N : ℝ) * (((k : ℝ) + (r : ℝ)) / (2 * (r : ℝ)) + β))) *
          F_poly a b c_poly φ M ((k : ℝ) / (2 * (r : ℝ)) + β))
          (-((R₀ : ℝ) / (8 * (r : ℝ) * (M : ℝ) ^ 2)))
          ((R₀ : ℝ) / (8 * (r : ℝ) * (M : ℝ) ^ 2)) volume =
        ((2 * (((ArithmeticFunction.moebius r : ℤ) : ℝ) / (Nat.totient r : ℝ)) ^ 2 : ℝ) : ℂ) *
          ∑ m ∈ Finset.Icc 1 M, (φ ((m : ℝ) / (M : ℝ)) : ℂ) *
            SingleNMajorMainAndSieveL2Aux.e (-(((polyShiftK a b c_poly K m : ℕ) : ℝ) * (k : ℝ) / (r : ℝ))) *
            intervalIntegral (fun β : ℝ =>
              V β ^ 2 * SingleNMajorMainAndSieveL2Aux.e (-(((((N : ℤ) - 2 * polyVal a b c_poly m).toNat : ℕ) : ℝ) * β)))
              (-((R₀ : ℝ) / (8 * (r : ℝ) * (M : ℝ) ^ 2)))
              ((R₀ : ℝ) / (8 * (r : ℝ) * (M : ℝ) ^ 2)) volume := by
      intro k hk
      have hcongr : intervalIntegral (fun β : ℝ =>
          (SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N ((2 * r) / Nat.gcd k (2 * r)) β ^ 2 *
              SingleNSquareShiftFiveHalvesGrhAux.e (-(N : ℝ) * ((k : ℝ) / (2 * (r : ℝ)) + β)) +
            SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N ((2 * r) / Nat.gcd (k + r) (2 * r)) β ^ 2 *
              SingleNSquareShiftFiveHalvesGrhAux.e (-(N : ℝ) * (((k : ℝ) + (r : ℝ)) / (2 * (r : ℝ)) + β))) *
          F_poly a b c_poly φ M ((k : ℝ) / (2 * (r : ℝ)) + β))
          (-((R₀ : ℝ) / (8 * (r : ℝ) * (M : ℝ) ^ 2)))
          ((R₀ : ℝ) / (8 * (r : ℝ) * (M : ℝ) ^ 2)) volume =
          intervalIntegral (fun β : ℝ =>
            ((2 * (((ArithmeticFunction.moebius r : ℤ) : ℝ) / (Nat.totient r : ℝ)) ^ 2 : ℝ) : ℂ) *
              ∑ m ∈ Finset.Icc 1 M, (φ ((m : ℝ) / (M : ℝ)) : ℂ) *
                SingleNMajorMainAndSieveL2Aux.e (-(((polyShiftK a b c_poly K m : ℕ) : ℝ) * (k : ℝ) / (r : ℝ))) *
                (V β ^ 2 * SingleNMajorMainAndSieveL2Aux.e (-(((((N : ℤ) - 2 * polyVal a b c_poly m).toNat : ℕ) : ℝ) * β))))
          (-((R₀ : ℝ) / (8 * (r : ℝ) * (M : ℝ) ^ 2)))
          ((R₀ : ℝ) / (8 * (r : ℝ) * (M : ℝ) ^ 2)) volume :=
        intervalIntegral.integral_congr fun β _ => by rw [hinteg_eq k hk β, if_pos hodd]
      rw [hcongr, intervalIntegral.integral_const_mul, SingleNMajorMainAndSieveL2Aux.integral_finset_sum_complex]
      · congr 1
        refine Finset.sum_congr rfl fun m _ => intervalIntegral.integral_const_mul _ _
      · intro m _
        have h1 : Continuous (fun β : ℝ =>
            V β ^ 2 * SingleNMajorMainAndSieveL2Aux.e (-(((((N : ℤ) - 2 * polyVal a b c_poly m).toNat : ℕ) : ℝ) * β))) :=
          (hVcont.pow 2).mul (SingleNMajorMainAndSieveL2Aux.continuous_e.comp (continuous_const.mul continuous_id).neg)
        exact (continuous_const.mul h1).intervalIntegrable _ _
    rw [Finset.sum_congr rfl hsum1, ← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun m _ => by
      rw [← Finset.sum_mul, ← Finset.mul_sum]
  · rw [if_neg hodd]
    have hzero : ∀ k ∈ (Finset.Icc 1 r).filter (fun k => Nat.Coprime k r),
        intervalIntegral (fun β : ℝ =>
          (SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N ((2 * r) / Nat.gcd k (2 * r)) β ^ 2 *
              SingleNSquareShiftFiveHalvesGrhAux.e (-(N : ℝ) * ((k : ℝ) / (2 * (r : ℝ)) + β)) +
            SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N ((2 * r) / Nat.gcd (k + r) (2 * r)) β ^ 2 *
              SingleNSquareShiftFiveHalvesGrhAux.e (-(N : ℝ) * (((k : ℝ) + (r : ℝ)) / (2 * (r : ℝ)) + β))) *
          F_poly a b c_poly φ M ((k : ℝ) / (2 * (r : ℝ)) + β))
          (-((R₀ : ℝ) / (8 * (r : ℝ) * (M : ℝ) ^ 2)))
          ((R₀ : ℝ) / (8 * (r : ℝ) * (M : ℝ) ^ 2)) volume = 0 := by
      intro k hk
      have hcongr : intervalIntegral (fun β : ℝ =>
          (SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N ((2 * r) / Nat.gcd k (2 * r)) β ^ 2 *
              SingleNSquareShiftFiveHalvesGrhAux.e (-(N : ℝ) * ((k : ℝ) / (2 * (r : ℝ)) + β)) +
            SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N ((2 * r) / Nat.gcd (k + r) (2 * r)) β ^ 2 *
              SingleNSquareShiftFiveHalvesGrhAux.e (-(N : ℝ) * (((k : ℝ) + (r : ℝ)) / (2 * (r : ℝ)) + β))) *
          F_poly a b c_poly φ M ((k : ℝ) / (2 * (r : ℝ)) + β))
          (-((R₀ : ℝ) / (8 * (r : ℝ) * (M : ℝ) ^ 2)))
          ((R₀ : ℝ) / (8 * (r : ℝ) * (M : ℝ) ^ 2)) volume =
          intervalIntegral (fun _ : ℝ => (0 : ℂ))
          (-((R₀ : ℝ) / (8 * (r : ℝ) * (M : ℝ) ^ 2)))
          ((R₀ : ℝ) / (8 * (r : ℝ) * (M : ℝ) ^ 2)) volume :=
        intervalIntegral.integral_congr fun β _ => by rw [hinteg_eq k hk β, if_neg hodd]
      rw [hcongr, intervalIntegral.integral_zero]
    rw [Finset.sum_congr rfl hzero, Finset.sum_const_zero]

private lemma integral_e_int_half (k : ℤ) :
    intervalIntegral (fun β : ℝ => SingleNMajorMainAndSieveL2Aux.e ((k : ℝ) * β))
      (-(1 / 2 : ℝ)) (1 / 2 : ℝ) volume = if k = 0 then 1 else 0 := by
  have hper : Function.Periodic (fun β : ℝ => SingleNMajorMainAndSieveL2Aux.e ((k : ℝ) * β)) 1 := by
    intro β; dsimp only
    have h1 : (k : ℝ) * (β + 1) = (k : ℝ) * β + (k : ℝ) := by ring
    rw [h1, SingleNMajorMainAndSieveL2Aux.e_add, SingleNMajorMainAndSieveL2Aux.e_int, mul_one]
  have hshift := hper.intervalIntegral_add_eq (-(1 / 2 : ℝ)) 0
  have hhalf : -(1 / 2 : ℝ) + 1 = 1 / 2 := by ring
  rw [hhalf, zero_add] at hshift
  rw [hshift]
  exact SingleNSquareShiftFiveHalvesGrhAux.integral_e_int k

private lemma full_integral_V_sq_poly {W : ℝ → ℝ}
    (hWsupp : Function.support W ⊆ Set.Icc (1 / 5 : ℝ) (4 / 5))
    {N v : ℕ} (hN10 : 10 ≤ N) (hv_lo : 9 * N < 10 * v) (hv_hi : 10 * v < 11 * N) :
    let V : ℝ → ℂ := fun β => ∑ n ∈ Finset.Icc 1 N, (W ((n : ℝ) / (N : ℝ)) : ℂ) * SingleNMajorMainAndSieveL2Aux.e ((n : ℝ) * β)
    intervalIntegral (fun β : ℝ => V β ^ 2 * SingleNMajorMainAndSieveL2Aux.e (-((v : ℝ) * β)))
      (-(1 / 2 : ℝ)) (1 / 2 : ℝ) volume =
      ((∑ n ∈ Finset.Icc 1 N, W ((n : ℝ) / (N : ℝ)) * W (((v - n : ℕ) : ℝ) / (N : ℝ)) : ℝ) : ℂ) := by
  intro V
  have hexp : ∀ β : ℝ, V β ^ 2 * SingleNMajorMainAndSieveL2Aux.e (-((v : ℝ) * β)) =
      ∑ n₁ ∈ Finset.Icc 1 N, ∑ n₂ ∈ Finset.Icc 1 N,
        ((W ((n₁ : ℝ) / (N : ℝ)) * W ((n₂ : ℝ) / (N : ℝ)) : ℝ) : ℂ) *
          SingleNMajorMainAndSieveL2Aux.e ((((n₁ : ℤ) + (n₂ : ℤ) - (v : ℤ) : ℤ) : ℝ) * β) := by
    intro β
    dsimp only [V]
    rw [sq, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n₁ _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n₂ _ => ?_
    have heq : SingleNMajorMainAndSieveL2Aux.e ((n₁ : ℝ) * β) *
          SingleNMajorMainAndSieveL2Aux.e ((n₂ : ℝ) * β) *
          SingleNMajorMainAndSieveL2Aux.e (-((v : ℝ) * β)) =
        SingleNMajorMainAndSieveL2Aux.e ((((n₁ : ℤ) + (n₂ : ℤ) - (v : ℤ) : ℤ) : ℝ) * β) := by
      rw [← SingleNMajorMainAndSieveL2Aux.e_add, ← SingleNMajorMainAndSieveL2Aux.e_add]
      congr 1; push_cast; ring
    calc ((W ((n₁ : ℝ) / (N : ℝ)) : ℂ) * SingleNMajorMainAndSieveL2Aux.e ((n₁ : ℝ) * β)) *
            ((W ((n₂ : ℝ) / (N : ℝ)) : ℂ) * SingleNMajorMainAndSieveL2Aux.e ((n₂ : ℝ) * β)) *
            SingleNMajorMainAndSieveL2Aux.e (-((v : ℝ) * β))
        = ((W ((n₁ : ℝ) / (N : ℝ)) * W ((n₂ : ℝ) / (N : ℝ)) : ℝ) : ℂ) *
            (SingleNMajorMainAndSieveL2Aux.e ((n₁ : ℝ) * β) *
              SingleNMajorMainAndSieveL2Aux.e ((n₂ : ℝ) * β) *
              SingleNMajorMainAndSieveL2Aux.e (-((v : ℝ) * β))) := by push_cast; ring
      _ = _ := by rw [heq]
  rw [intervalIntegral.integral_congr (fun β _ => hexp β)]
  have hcont2 : ∀ (n₁ n₂ : ℕ), Continuous (fun β : ℝ =>
      ((W ((n₁ : ℝ) / (N : ℝ)) * W ((n₂ : ℝ) / (N : ℝ)) : ℝ) : ℂ) *
        SingleNMajorMainAndSieveL2Aux.e ((((n₁ : ℤ) + (n₂ : ℤ) - (v : ℤ) : ℤ) : ℝ) * β)) :=
    fun _ _ => continuous_const.mul (SingleNMajorMainAndSieveL2Aux.continuous_e.comp (continuous_const.mul continuous_id))
  rw [SingleNMajorMainAndSieveL2Aux.integral_finset_sum_complex]
  · rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun n₁ hn₁ => ?_
    rw [SingleNMajorMainAndSieveL2Aux.integral_finset_sum_complex]
    · have hev : ∀ n₂ ∈ Finset.Icc 1 N,
          intervalIntegral (fun β : ℝ =>
            ((W ((n₁ : ℝ) / (N : ℝ)) * W ((n₂ : ℝ) / (N : ℝ)) : ℝ) : ℂ) *
              SingleNMajorMainAndSieveL2Aux.e ((((n₁ : ℤ) + (n₂ : ℤ) - (v : ℤ) : ℤ) : ℝ) * β))
            (-(1 / 2 : ℝ)) (1 / 2 : ℝ) volume =
          if n₁ + n₂ = v then ((W ((n₁ : ℝ) / (N : ℝ)) * W ((n₂ : ℝ) / (N : ℝ)) : ℝ) : ℂ) else 0 := by
        intro n₂ _
        rw [intervalIntegral.integral_const_mul, integral_e_int_half]
        have hiff : ((n₁ : ℤ) + (n₂ : ℤ) - (v : ℤ) = 0) ↔ n₁ + n₂ = v := by omega
        by_cases h : n₁ + n₂ = v
        · simp [hiff.mpr h, h]
        · simp [mt hiff.mp h, h]
      rw [Finset.sum_congr rfl hev]
      by_cases hW0 : W ((n₁ : ℝ) / (N : ℝ)) = 0
      · simp [hW0]
      · obtain ⟨hlo, hhi⟩ := W_support_bounds hWsupp hN10 hW0
        have hmem : v - n₁ ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        rw [Finset.sum_eq_single (v - n₁)]
        · simp [show n₁ + (v - n₁) = v by omega]
        · intro n₂ _ hne; simp [show n₁ + n₂ ≠ v by omega]
        · intro hnot; exact absurd hmem hnot
    · exact fun n₂ _ => (hcont2 n₁ n₂).intervalIntegrable _ _
  · exact fun n₁ _ => (SingleNMajorMainAndSieveL2Aux.continuous_sum_complex _ fun n₂ _ => hcont2 n₁ n₂).intervalIntegrable _ _

private lemma poly_Jm_diff_J0_le (a : ℕ) (b c : ℤ) {W : ℝ → ℝ} {KW0 KW1 : ℝ}
    (hKW0 : 0 ≤ KW0) (hKW1 : 0 ≤ KW1)
    (hWsupp : Function.support W ⊆ Set.Icc (1 / 5 : ℝ) (4 / 5))
    (hWbdd : ∀ x, |W x| ≤ KW0) (hWlip : ∀ x y, |W x - W y| ≤ KW1 * |x - y|)
    {N M : ℕ} (hN10 : 10 ≤ N) (hM2_le_sqrt : (M : ℝ) ^ 2 ≤ (N : ℝ) ^ (1 / 2 : ℝ))
    {m : ℕ} (h10Pm : 10 * |2 * polyVal a b c m| < (N : ℤ))
    (hPm_bd : |polyVal a b c m| ≤ ((a + b.natAbs + c.natAbs + 1 : ℕ) : ℤ) * (M : ℤ) ^ 2) :
    let B_P : ℕ := a + b.natAbs + c.natAbs + 1
    let v : ℕ := ((N : ℤ) - 2 * polyVal a b c m).toNat
    let Jm : ℝ := ∑ n ∈ Finset.Icc 1 N, W ((n : ℝ) / (N : ℝ)) * W (((v - n : ℕ) : ℝ) / (N : ℝ))
    let J0 : ℝ := ∑ n ∈ Finset.Icc 1 N, W ((n : ℝ) / (N : ℝ)) * W (((N - n : ℕ) : ℝ) / (N : ℝ))
    |Jm - J0| ≤ 2 * (B_P : ℝ) * KW0 * KW1 * (N : ℝ) ^ (1 / 2 : ℝ) := by
  intro B_P v Jm J0
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have h10b := abs_ten_mul_bounds h10Pm
  have hv_z : (v : ℤ) = (N : ℤ) - 2 * polyVal a b c m := Int.toNat_of_nonneg (by omega)
  have hv_lo : 9 * N < 10 * v := by omega
  dsimp only [Jm, J0]
  rw [← Finset.sum_sub_distrib]
  calc |∑ n ∈ Finset.Icc 1 N, (W ((n : ℝ) / (N : ℝ)) * W (((v - n : ℕ) : ℝ) / (N : ℝ)) -
          W ((n : ℝ) / (N : ℝ)) * W (((N - n : ℕ) : ℝ) / (N : ℝ)))|
      ≤ ∑ n ∈ Finset.Icc 1 N, |W ((n : ℝ) / (N : ℝ)) *
          (W (((v - n : ℕ) : ℝ) / (N : ℝ)) - W (((N - n : ℕ) : ℝ) / (N : ℝ)))| := by
        refine (Finset.abs_sum_le_sum_abs ..).trans_eq ?_
        refine Finset.sum_congr rfl fun _ _ => by ring_nf
    _ ≤ ∑ _n ∈ Finset.Icc 1 N, KW0 * (KW1 * (2 * (B_P : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) / (N : ℝ))) := by
        refine Finset.sum_le_sum fun n hn => ?_
        obtain ⟨hn1, hnN⟩ := Finset.mem_Icc.mp hn
        rw [abs_mul]
        by_cases hW0 : W ((n : ℝ) / (N : ℝ)) = 0
        · rw [hW0, abs_zero, zero_mul]; positivity
        · obtain ⟨_, hhi⟩ := W_support_bounds hWsupp hN10 hW0
          have hnv : n ≤ v := by omega
          apply mul_le_mul (hWbdd _) _ (abs_nonneg _) hKW0
          refine (hWlip _ _).trans (mul_le_mul_of_nonneg_left ?_ hKW1)
          have hdiff : (((v - n : ℕ) : ℝ) / (N : ℝ)) - (((N - n : ℕ) : ℝ) / (N : ℝ)) =
              -(2 * (polyVal a b c m : ℝ) / (N : ℝ)) := by
            rw [Nat.cast_sub hnv, Nat.cast_sub hnN]
            have hvR : (v : ℝ) = (N : ℝ) - 2 * (polyVal a b c m : ℝ) := by exact_mod_cast hv_z
            rw [hvR]; field_simp [hNpos.ne']; ring
          rw [hdiff, abs_neg, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hNpos]
          have hPmR : |(polyVal a b c m : ℝ)| ≤ (B_P : ℝ) * (M : ℝ) ^ 2 := by
            have h1 : (|polyVal a b c m| : ℝ) ≤ (((B_P : ℤ) * (M : ℤ) ^ 2 : ℤ) : ℝ) := by exact_mod_cast hPm_bd
            simpa [Int.cast_abs] using h1
          have h2 : 2 * |(polyVal a b c m : ℝ)| ≤ 2 * (B_P : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) := by
            have hBP_nn : (0 : ℝ) ≤ (B_P : ℝ) := by positivity
            calc 2 * |(polyVal a b c m : ℝ)|
                ≤ 2 * ((B_P : ℝ) * (M : ℝ) ^ 2) := by linarith
              _ = 2 * (B_P : ℝ) * (M : ℝ) ^ 2 := by ring
              _ ≤ 2 * (B_P : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) :=
                  mul_le_mul_of_nonneg_left hM2_le_sqrt (by positivity)
          exact div_le_div_of_nonneg_right h2 hNpos.le
    _ = 2 * (B_P : ℝ) * KW0 * KW1 * (N : ℝ) ^ (1 / 2 : ℝ) := by
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
        field_simp [hNpos.ne']

lemma J0_diff_cW_le {W : ℝ → ℝ} {KW0 KW1 : ℝ} (hKW0 : 0 ≤ KW0) (hKW1 : 0 ≤ KW1)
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
      rw [h1]; dsimp only [f]; congr 2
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
    set xa : ℝ := (k : ℝ) / (N : ℝ)
    set xb : ℝ := ((k + 1 : ℕ) : ℝ) / (N : ℝ)
    have hba : xb - xa = 1 / (N : ℝ) := by
      dsimp only [xa, xb]; push_cast; field_simp [hNpos.ne']; ring
    have hab : xa ≤ xb := by linarith [div_pos one_pos hNpos]
    have hconst : f xb = (intervalIntegral (fun _ => f xb) xa xb volume) * (N : ℝ) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, hba]
      field_simp [hNpos.ne']
    have hdiff_eq : f xb - (intervalIntegral f xa xb volume) * (N : ℝ) =
        (intervalIntegral (fun u => f xb - f u) xa xb volume) * (N : ℝ) := by
      rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable xa xb) (hfcont.intervalIntegrable xa xb),
        sub_mul, ← hconst]
    rw [hdiff_eq, abs_mul, abs_of_pos hNpos]
    have hpt : ∀ u ∈ Set.Icc xa xb, |f xb - f u| ≤ 2 * KW0 * KW1 / (N : ℝ) := by
      intro u hu
      have hub : |xb - u| ≤ 1 / (N : ℝ) := by
        rw [abs_of_nonneg (by linarith [hu.2])]; linarith [hu.1, hba]
      have h1 : f xb - f u = W xb * (W (1 - xb) - W (1 - u)) + W (1 - u) * (W xb - W u) := by
        dsimp only [f]; ring
      rw [h1]
      calc |W xb * (W (1 - xb) - W (1 - u)) + W (1 - u) * (W xb - W u)|
          ≤ |W xb * (W (1 - xb) - W (1 - u))| + |W (1 - u) * (W xb - W u)| := abs_add_le _ _
        _ = |W xb| * |W (1 - xb) - W (1 - u)| + |W (1 - u)| * |W xb - W u| := by rw [abs_mul, abs_mul]
        _ ≤ KW0 * (KW1 * |(1 - xb) - (1 - u)|) + KW0 * (KW1 * |xb - u|) := by
            have hA := mul_le_mul (hWbdd xb) (hWlip (1 - xb) (1 - u)) (abs_nonneg _) hKW0
            have hB := mul_le_mul (hWbdd (1 - u)) (hWlip xb u) (abs_nonneg _) hKW0
            linarith
        _ = 2 * KW0 * KW1 * |xb - u| := by
            have heq : |(1 - xb) - (1 - u)| = |xb - u| := by
              have : (1 - xb) - (1 - u) = -(xb - u) := by ring
              rw [this, abs_neg]
            rw [heq]; ring
        _ ≤ 2 * KW0 * KW1 * (1 / (N : ℝ)) := mul_le_mul_of_nonneg_left hub (by positivity)
        _ = 2 * KW0 * KW1 / (N : ℝ) := by ring
    have hint : |intervalIntegral (fun u => f xb - f u) xa xb volume| ≤
        (2 * KW0 * KW1 / (N : ℝ)) * (1 / (N : ℝ)) := by
      calc |intervalIntegral (fun u => f xb - f u) xa xb volume|
          ≤ intervalIntegral (fun u => |f xb - f u|) xa xb volume :=
            intervalIntegral.abs_integral_le_integral_abs hab
        _ ≤ intervalIntegral (fun _ => 2 * KW0 * KW1 / (N : ℝ)) xa xb volume :=
            intervalIntegral.integral_mono_on hab
              ((continuous_abs.comp (continuous_const.sub hfcont)).intervalIntegrable xa xb)
              (continuous_const.intervalIntegrable xa xb) hpt
        _ = (2 * KW0 * KW1 / (N : ℝ)) * (1 / (N : ℝ)) := by
            rw [intervalIntegral.integral_const, smul_eq_mul, hba, mul_comm]
    calc |intervalIntegral (fun u => f xb - f u) xa xb volume| * (N : ℝ)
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

private lemma poly_major_arc_repl_err_le (a : ℕ) (b c_poly : ℤ) {W φ : ℝ → ℝ}
    {KW0 KW1 KW2 Kφ0 : ℝ}
    (hKW0 : 0 ≤ KW0) (hKW1 : 0 ≤ KW1) (hKW2 : 0 ≤ KW2) (hKφ0 : 0 ≤ Kφ0)
    (hWsupp : Function.support W ⊆ Set.Icc (1 / 5 : ℝ) (4 / 5))
    (hWbdd : ∀ x, |W x| ≤ KW0) (hWlip : ∀ x y, |W x - W y| ≤ KW1 * |x - y|)
    (hW2nd : ∀ x h : ℝ, |W (x + 2 * h) - 2 * W (x + h) + W x| ≤ KW2 * h ^ 2)
    (hφbdd : ∀ x, |φ x| ≤ Kφ0)
    {N M R₀ K : ℕ} (hN100 : 100 ≤ N) (hM1 : 1 ≤ M) (h10R0 : 10 * R₀ ≤ M)
    (hR0_ge_1 : 1 ≤ R₀) (hM2_le_sqrt : (M : ℝ) ^ 2 ≤ (N : ℝ) ^ (1 / 2 : ℝ))
    (hM_le_N14 : (M : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ))
    (h10P : ∀ m ∈ Finset.Icc 1 M, 10 * |2 * polyVal a b c_poly m| < (N : ℤ))
    (hP_bd : ∀ m ∈ Finset.Icc 1 M, |polyVal a b c_poly m| ≤ ((a + b.natAbs + c_poly.natAbs + 1 : ℕ) : ℤ) * (M : ℤ) ^ 2) :
    let B_P : ℕ := a + b.natAbs + c_poly.natAbs + 1
    let V : ℝ → ℂ := fun β => ∑ n ∈ Finset.Icc 1 N, (W ((n : ℝ) / (N : ℝ)) : ℂ) * SingleNMajorMainAndSieveL2Aux.e ((n : ℝ) * β)
    let J0 : ℝ := ∑ n ∈ Finset.Icc 1 N, W ((n : ℝ) / (N : ℝ)) * W (((N - n : ℕ) : ℝ) / (N : ℝ))
    let totalC : ℂ :=
      ∑ r ∈ (Finset.Icc 1 R₀).filter (fun r => ¬ 2 ∣ r),
        ((2 * (((ArithmeticFunction.moebius r : ℤ) : ℝ) / (Nat.totient r : ℝ)) ^ 2 : ℝ) : ℂ) *
          ∑ m ∈ Finset.Icc 1 M, (φ ((m : ℝ) / (M : ℝ)) : ℂ) *
            (∑ k ∈ (Finset.Icc 1 r).filter (fun k => Nat.Coprime k r),
              SingleNMajorMainAndSieveL2Aux.e (-(((polyShiftK a b c_poly K m : ℕ) : ℝ) * (k : ℝ) / (r : ℝ)))) *
            intervalIntegral (fun β : ℝ =>
              V β ^ 2 * SingleNMajorMainAndSieveL2Aux.e (-(((((N : ℤ) - 2 * polyVal a b c_poly m).toNat : ℕ) : ℝ) * β)))
              (-((R₀ : ℝ) / (8 * (r : ℝ) * (M : ℝ) ^ 2)))
              ((R₀ : ℝ) / (8 * (r : ℝ) * (M : ℝ) ^ 2)) volume
    let mainC : ℂ :=
      ∑ r ∈ (Finset.Icc 1 R₀).filter (fun r => ¬ 2 ∣ r),
        ((2 * (((ArithmeticFunction.moebius r : ℤ) : ℝ) / (Nat.totient r : ℝ)) ^ 2 : ℝ) : ℂ) *
          ∑ m ∈ Finset.Icc 1 M, (φ ((m : ℝ) / (M : ℝ)) : ℂ) *
            (∑ k ∈ (Finset.Icc 1 r).filter (fun k => Nat.Coprime k r),
              SingleNMajorMainAndSieveL2Aux.e (-(((polyShiftK a b c_poly K m : ℕ) : ℝ) * (k : ℝ) / (r : ℝ)))) * (J0 : ℂ)
    ‖totalC - mainC‖ ≤
      (4 * (B_P : ℝ) * KW0 * KW1 * Kφ0 * (N : ℝ) ^ (3 / 4 : ℝ) +
        (2 * Kφ0 * KW2 ^ 2 * 512 / 384) * (N : ℝ) ^ (-(1 / 4 : ℝ))) * (M : ℝ) := by
  intro B_P V J0 totalC mainC
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  have hR0pos : (0 : ℝ) < (R₀ : ℝ) := by positivity
  have hVcont : Continuous V := SingleNMajorMainAndSieveL2Aux.continuous_sum_complex _ fun n _ =>
    continuous_const.mul (SingleNMajorMainAndSieveL2Aux.continuous_e.comp (continuous_const.mul continuous_id))
  have hInt_diff : ∀ r ∈ (Finset.Icc 1 R₀).filter (fun r => ¬ 2 ∣ r), ∀ m ∈ Finset.Icc 1 M,
      ‖intervalIntegral (fun β : ℝ =>
        V β ^ 2 * SingleNMajorMainAndSieveL2Aux.e (-(((((N : ℤ) - 2 * polyVal a b c_poly m).toNat : ℕ) : ℝ) * β)))
        (-((R₀ : ℝ) / (8 * (r : ℝ) * (M : ℝ) ^ 2)))
        ((R₀ : ℝ) / (8 * (r : ℝ) * (M : ℝ) ^ 2)) volume - (J0 : ℂ)‖ ≤
        2 * (B_P : ℝ) * KW0 * KW1 * (N : ℝ) ^ (1 / 2 : ℝ) +
          KW2 ^ 2 / (384 * (N : ℝ) ^ 2 * ((R₀ : ℝ) / (8 * (r : ℝ) * (M : ℝ) ^ 2)) ^ 3) := by
    intro r hr m hm
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).1
    set rad : ℝ := (R₀ : ℝ) / (8 * (r : ℝ) * (M : ℝ) ^ 2)
    have hrad0 : 0 < rad := by positivity
    have hrad_le : rad ≤ 1 / 2 := by
      dsimp only [rad]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have h10 : (10 : ℝ) * (R₀ : ℝ) ≤ (M : ℝ) := by exact_mod_cast h10R0
      have hr1R : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
      have hM1R : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
      nlinarith
    set v : ℕ := ((N : ℤ) - 2 * polyVal a b c_poly m).toNat
    have h10Pm := h10P m hm
    have h10b := abs_ten_mul_bounds h10Pm
    have hv_z : (v : ℤ) = (N : ℤ) - 2 * polyVal a b c_poly m := Int.toNat_of_nonneg (by omega)
    have hv_lo : 9 * N < 10 * v := by omega
    have hv_hi : 10 * v < 11 * N := by omega
    let fβ : ℝ → ℂ := fun β => V β ^ 2 * SingleNMajorMainAndSieveL2Aux.e (-((v : ℝ) * β))
    have hfcont : Continuous fβ :=
      (hVcont.pow 2).mul (SingleNMajorMainAndSieveL2Aux.continuous_e.comp (continuous_const.mul continuous_id).neg)
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
      (hfcont.intervalIntegrable (μ := volume) (-(1 / 2 : ℝ)) (-rad))
      (hfcont.intervalIntegrable (μ := volume) (-rad) rad)
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
      (hfcont.intervalIntegrable (μ := volume) (-(1 / 2 : ℝ)) rad)
      (hfcont.intervalIntegrable (μ := volume) rad (1 / 2 : ℝ))
    set Jm : ℝ := ∑ n ∈ Finset.Icc 1 N, W ((n : ℝ) / (N : ℝ)) * W (((v - n : ℕ) : ℝ) / (N : ℝ))
    have hfull := full_integral_V_sq_poly hWsupp (by omega : 10 ≤ N) hv_lo hv_hi
    have hdiff_tail : intervalIntegral fβ (-rad) rad volume - (Jm : ℂ) =
        -(intervalIntegral fβ (-(1 / 2 : ℝ)) (-rad) volume + intervalIntegral fβ rad (1 / 2 : ℝ) volume) := by
      have hJeq : (Jm : ℂ) = intervalIntegral fβ (-(1 / 2 : ℝ)) (1 / 2 : ℝ) volume := hfull.symm
      rw [hJeq, ← hsplit2, ← hsplit1]; ring
    have htail_norm : ‖intervalIntegral fβ (-rad) rad volume - (Jm : ℂ)‖ ≤
        KW2 ^ 2 / (384 * (N : ℝ) ^ 2 * rad ^ 3) := by
      rw [hdiff_tail, norm_neg]
      have htri := norm_add_le (intervalIntegral fβ (-(1 / 2 : ℝ)) (-rad) volume)
        (intervalIntegral fβ rad (1 / 2 : ℝ) volume)
      have hL : ‖intervalIntegral fβ (-(1 / 2 : ℝ)) (-rad) volume‖ ≤
          intervalIntegral (fun β => ‖V β‖ ^ 2) (-(1 / 2 : ℝ)) (-rad) volume := by
        refine (intervalIntegral.norm_integral_le_integral_norm (by linarith)).trans_eq ?_
        refine intervalIntegral.integral_congr fun β _ => ?_
        rw [norm_mul, norm_pow, SingleNMajorMainAndSieveL2Aux.norm_e, mul_one]
      have hR : ‖intervalIntegral fβ rad (1 / 2 : ℝ) volume‖ ≤
          intervalIntegral (fun β => ‖V β‖ ^ 2) rad (1 / 2 : ℝ) volume := by
        refine (intervalIntegral.norm_integral_le_integral_norm hrad_le).trans_eq ?_
        refine intervalIntegral.integral_congr fun β _ => ?_
        rw [norm_mul, norm_pow, SingleNMajorMainAndSieveL2Aux.norm_e, mul_one]
      exact htri.trans ((add_le_add hL hR).trans
        (SingleNMajorMainAndSieveL2Aux.tail_integral_V_sq_le hKW2 hWsupp hW2nd (by omega) hrad0 hrad_le))
    have hJmJ0 : ‖(Jm : ℂ) - (J0 : ℂ)‖ ≤ 2 * (B_P : ℝ) * KW0 * KW1 * (N : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact poly_Jm_diff_J0_le a b c_poly hKW0 hKW1 hWsupp hWbdd hWlip (by omega) hM2_le_sqrt h10Pm (hP_bd m hm)
    calc ‖intervalIntegral fβ (-rad) rad volume - (J0 : ℂ)‖
        = ‖(intervalIntegral fβ (-rad) rad volume - (Jm : ℂ)) + ((Jm : ℂ) - (J0 : ℂ))‖ := by ring_nf
      _ ≤ ‖intervalIntegral fβ (-rad) rad volume - (Jm : ℂ)‖ + ‖(Jm : ℂ) - (J0 : ℂ)‖ := norm_add_le ..
      _ ≤ KW2 ^ 2 / (384 * (N : ℝ) ^ 2 * rad ^ 3) + 2 * (B_P : ℝ) * KW0 * KW1 * (N : ℝ) ^ (1 / 2 : ℝ) :=
          (add_le_add htail_norm hJmJ0)
      _ = 2 * (B_P : ℝ) * KW0 * KW1 * (N : ℝ) ^ (1 / 2 : ℝ) + KW2 ^ 2 / (384 * (N : ℝ) ^ 2 * rad ^ 3) := by ring
  have hdiff_eq : totalC - mainC =
      ∑ r ∈ (Finset.Icc 1 R₀).filter (fun r => ¬ 2 ∣ r),
        ((2 * (((ArithmeticFunction.moebius r : ℤ) : ℝ) / (Nat.totient r : ℝ)) ^ 2 : ℝ) : ℂ) *
          ∑ m ∈ Finset.Icc 1 M, (φ ((m : ℝ) / (M : ℝ)) : ℂ) *
            (∑ k ∈ (Finset.Icc 1 r).filter (fun k => Nat.Coprime k r),
              SingleNMajorMainAndSieveL2Aux.e (-(((polyShiftK a b c_poly K m : ℕ) : ℝ) * (k : ℝ) / (r : ℝ)))) *
            (intervalIntegral (fun β : ℝ =>
              V β ^ 2 * SingleNMajorMainAndSieveL2Aux.e (-(((((N : ℤ) - 2 * polyVal a b c_poly m).toNat : ℕ) : ℝ) * β)))
              (-((R₀ : ℝ) / (8 * (r : ℝ) * (M : ℝ) ^ 2)))
              ((R₀ : ℝ) / (8 * (r : ℝ) * (M : ℝ) ^ 2)) volume - (J0 : ℂ)) := by
    dsimp only [totalC, mainC]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun m _ => by ring
  rw [hdiff_eq]
  have hram_triv : ∀ r : ℕ, 1 ≤ r → ∀ m : ℕ,
      ‖∑ k ∈ (Finset.Icc 1 r).filter (fun k => Nat.Coprime k r),
        SingleNMajorMainAndSieveL2Aux.e (-(((polyShiftK a b c_poly K m : ℕ) : ℝ) * (k : ℝ) / (r : ℝ)))‖ ≤
      (r.totient : ℝ) := by
    intro r hr m
    calc _ ≤ ∑ _k ∈ (Finset.Icc 1 r).filter (fun k => Nat.Coprime k r), (1 : ℝ) :=
          (norm_sum_le ..).trans (Finset.sum_le_sum fun k _ => (SingleNMajorMainAndSieveL2Aux.norm_e _).le)
      _ = (((Finset.Icc 1 r).filter (fun k => Nat.Coprime k r)).card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      _ = (r.totient : ℝ) := by
          exact_mod_cast SingleNSquareShiftFiveHalvesGrhAux.card_coprime_Icc r hr
  have hterm_r : ∀ r ∈ (Finset.Icc 1 R₀).filter (fun r => ¬ 2 ∣ r),
      ‖((2 * (((ArithmeticFunction.moebius r : ℤ) : ℝ) / (Nat.totient r : ℝ)) ^ 2 : ℝ) : ℂ) *
        ∑ m ∈ Finset.Icc 1 M, (φ ((m : ℝ) / (M : ℝ)) : ℂ) *
          (∑ k ∈ (Finset.Icc 1 r).filter (fun k => Nat.Coprime k r),
            SingleNMajorMainAndSieveL2Aux.e (-(((polyShiftK a b c_poly K m : ℕ) : ℝ) * (k : ℝ) / (r : ℝ)))) *
          (intervalIntegral (fun β : ℝ =>
            V β ^ 2 * SingleNMajorMainAndSieveL2Aux.e (-(((((N : ℤ) - 2 * polyVal a b c_poly m).toNat : ℕ) : ℝ) * β)))
            (-((R₀ : ℝ) / (8 * (r : ℝ) * (M : ℝ) ^ 2)))
            ((R₀ : ℝ) / (8 * (r : ℝ) * (M : ℝ) ^ 2)) volume - (J0 : ℂ))‖ ≤
      2 * Kφ0 * (M : ℝ) * (2 * (B_P : ℝ) * KW0 * KW1 * (N : ℝ) ^ (1 / 2 : ℝ) +
        KW2 ^ 2 * 512 * (M : ℝ) ^ 6 / (384 * (N : ℝ) ^ 2)) := by
    intro r hr
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).1
    have hrR : r ≤ R₀ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).2
    have hphi1 : (1 : ℝ) ≤ (r.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < r)
    have hmu_le : ((ArithmeticFunction.moebius r : ℤ) : ℝ) ^ 2 ≤ 1 := by
      by_cases hsq : Squarefree r
      · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]; push_cast
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]; norm_num
    have hrad_inv : KW2 ^ 2 / (384 * (N : ℝ) ^ 2 * ((R₀ : ℝ) / (8 * (r : ℝ) * (M : ℝ) ^ 2)) ^ 3) ≤
        KW2 ^ 2 * 512 * (M : ℝ) ^ 6 / (384 * (N : ℝ) ^ 2) := by
      have hrR' : (r : ℝ) ≤ (R₀ : ℝ) := by exact_mod_cast hrR
      have heq : KW2 ^ 2 / (384 * (N : ℝ) ^ 2 * ((R₀ : ℝ) / (8 * (r : ℝ) * (M : ℝ) ^ 2)) ^ 3) =
          (KW2 ^ 2 * 512 * (M : ℝ) ^ 6 / (384 * (N : ℝ) ^ 2)) * ((r : ℝ) / (R₀ : ℝ)) ^ 3 := by
        field_simp [hNpos.ne', hR0pos.ne', hMpos.ne', show (r : ℝ) ≠ 0 by positivity]; ring
      rw [heq]
      have hfrac : ((r : ℝ) / (R₀ : ℝ)) ^ 3 ≤ 1 := by
        have h1 : (r : ℝ) / (R₀ : ℝ) ≤ 1 := (div_le_one hR0pos).mpr hrR'
        exact (pow_le_pow_left₀ (by positivity) h1 3).trans_eq (one_pow 3)
      calc _ ≤ (KW2 ^ 2 * 512 * (M : ℝ) ^ 6 / (384 * (N : ℝ) ^ 2)) * 1 :=
            mul_le_mul_of_nonneg_left hfrac (by positivity)
        _ = _ := mul_one _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hsum_m : ‖∑ m ∈ Finset.Icc 1 M, (φ ((m : ℝ) / (M : ℝ)) : ℂ) *
          (∑ k ∈ (Finset.Icc 1 r).filter (fun k => Nat.Coprime k r),
            SingleNMajorMainAndSieveL2Aux.e (-(((polyShiftK a b c_poly K m : ℕ) : ℝ) * (k : ℝ) / (r : ℝ)))) *
          (intervalIntegral (fun β : ℝ =>
            V β ^ 2 * SingleNMajorMainAndSieveL2Aux.e (-(((((N : ℤ) - 2 * polyVal a b c_poly m).toNat : ℕ) : ℝ) * β)))
            (-((R₀ : ℝ) / (8 * (r : ℝ) * (M : ℝ) ^ 2)))
            ((R₀ : ℝ) / (8 * (r : ℝ) * (M : ℝ) ^ 2)) volume - (J0 : ℂ))‖ ≤
        (M : ℝ) * (Kφ0 * (r.totient : ℝ) * (2 * (B_P : ℝ) * KW0 * KW1 * (N : ℝ) ^ (1 / 2 : ℝ) +
          KW2 ^ 2 * 512 * (M : ℝ) ^ 6 / (384 * (N : ℝ) ^ 2))) := by
      calc _ ≤ ∑ m ∈ Finset.Icc 1 M,
            ‖(φ ((m : ℝ) / (M : ℝ)) : ℂ)‖ *
            ‖∑ k ∈ (Finset.Icc 1 r).filter (fun k => Nat.Coprime k r),
              SingleNMajorMainAndSieveL2Aux.e (-(((polyShiftK a b c_poly K m : ℕ) : ℝ) * (k : ℝ) / (r : ℝ)))‖ *
            ‖intervalIntegral (fun β : ℝ =>
              V β ^ 2 * SingleNMajorMainAndSieveL2Aux.e (-(((((N : ℤ) - 2 * polyVal a b c_poly m).toNat : ℕ) : ℝ) * β)))
              (-((R₀ : ℝ) / (8 * (r : ℝ) * (M : ℝ) ^ 2)))
              ((R₀ : ℝ) / (8 * (r : ℝ) * (M : ℝ) ^ 2)) volume - (J0 : ℂ)‖ :=
            (norm_sum_le ..).trans (Finset.sum_le_sum fun m _ => by rw [norm_mul, norm_mul])
        _ ≤ ∑ _m ∈ Finset.Icc 1 M,
            (Kφ0 * (r.totient : ℝ) * (2 * (B_P : ℝ) * KW0 * KW1 * (N : ℝ) ^ (1 / 2 : ℝ) +
              KW2 ^ 2 * 512 * (M : ℝ) ^ 6 / (384 * (N : ℝ) ^ 2))) := by
            refine Finset.sum_le_sum fun m hm => ?_
            have h1 : ‖(φ ((m : ℝ) / (M : ℝ)) : ℂ)‖ ≤ Kφ0 := by
              rw [Complex.norm_real, Real.norm_eq_abs]; exact hφbdd _
            have h2 := hram_triv r hr1 m
            have h3 := (hInt_diff r hr m hm).trans (add_le_add le_rfl hrad_inv)
            exact mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) hKφ0) h3 (norm_nonneg _) (by positivity)
        _ = _ := by rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    have hcoef : 2 * (((ArithmeticFunction.moebius r : ℤ) : ℝ) / (r.totient : ℝ)) ^ 2 * (r.totient : ℝ) ≤ 2 := by
      rw [div_pow]
      have hne : (r.totient : ℝ) ≠ 0 := by linarith
      have heq : 2 * (((ArithmeticFunction.moebius r : ℤ) : ℝ) ^ 2 / (r.totient : ℝ) ^ 2) * (r.totient : ℝ) =
          2 * ((ArithmeticFunction.moebius r : ℤ) : ℝ) ^ 2 / (r.totient : ℝ) := by
        field_simp [hne]
      rw [heq, div_le_iff₀ (by linarith)]
      nlinarith
    calc _ ≤ 2 * (((ArithmeticFunction.moebius r : ℤ) : ℝ) / (r.totient : ℝ)) ^ 2 *
          ((M : ℝ) * (Kφ0 * (r.totient : ℝ) * (2 * (B_P : ℝ) * KW0 * KW1 * (N : ℝ) ^ (1 / 2 : ℝ) +
            KW2 ^ 2 * 512 * (M : ℝ) ^ 6 / (384 * (N : ℝ) ^ 2)))) :=
          mul_le_mul_of_nonneg_left hsum_m (by positivity)
      _ = (2 * (((ArithmeticFunction.moebius r : ℤ) : ℝ) / (r.totient : ℝ)) ^ 2 * (r.totient : ℝ)) *
          (Kφ0 * (M : ℝ) * (2 * (B_P : ℝ) * KW0 * KW1 * (N : ℝ) ^ (1 / 2 : ℝ) +
            KW2 ^ 2 * 512 * (M : ℝ) ^ 6 / (384 * (N : ℝ) ^ 2))) := by ring
      _ ≤ 2 * (Kφ0 * (M : ℝ) * (2 * (B_P : ℝ) * KW0 * KW1 * (N : ℝ) ^ (1 / 2 : ℝ) +
            KW2 ^ 2 * 512 * (M : ℝ) ^ 6 / (384 * (N : ℝ) ^ 2))) :=
          mul_le_mul_of_nonneg_right hcoef (by positivity)
      _ = _ := by ring
  have hcard_R0 : (((Finset.Icc 1 R₀).filter (fun r => ¬ 2 ∣ r)).card : ℝ) ≤ (R₀ : ℝ) := by
    exact_mod_cast (Finset.card_le_card (Finset.filter_subset ..)).trans_eq (by rw [Nat.card_Icc]; omega)
  have hR0_le_N14 : (R₀ : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
    have : (R₀ : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : R₀ ≤ M)
    exact this.trans hM_le_N14
  have hR0N12 : (R₀ : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) ≤ (N : ℝ) ^ (3 / 4 : ℝ) := by
    calc (R₀ : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ)
        ≤ (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right hR0_le_N14 (by positivity)
      _ = (N : ℝ) ^ (3 / 4 : ℝ) := by rw [← Real.rpow_add hNpos]; norm_num
  have hR0M6 : (R₀ : ℝ) * (M : ℝ) ^ 6 / (N : ℝ) ^ 2 ≤ (N : ℝ) ^ (-(1 / 4 : ℝ)) := by
    have hM7 : (R₀ : ℝ) * (M : ℝ) ^ 6 ≤ (N : ℝ) ^ (7 / 4 : ℝ) := by
      have h1 : (M : ℝ) ^ 6 ≤ ((N : ℝ) ^ (1 / 4 : ℝ)) ^ 6 := pow_le_pow_left₀ hMpos.le hM_le_N14 6
      have h2 : ((N : ℝ) ^ (1 / 4 : ℝ)) ^ 6 = (N : ℝ) ^ (6 / 4 : ℝ) := by
        rw [← Real.rpow_natCast ((N : ℝ) ^ (1 / 4 : ℝ)) 6, ← Real.rpow_mul hNpos.le]; norm_num
      rw [h2] at h1
      calc (R₀ : ℝ) * (M : ℝ) ^ 6 ≤ (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (6 / 4 : ℝ) :=
            mul_le_mul hR0_le_N14 h1 (by positivity) (by positivity)
        _ = (N : ℝ) ^ (7 / 4 : ℝ) := by rw [← Real.rpow_add hNpos]; norm_num
    rw [div_le_iff₀ (sq_pos_of_pos hNpos)]
    have h2 : (N : ℝ) ^ (-(1 / 4 : ℝ)) * (N : ℝ) ^ 2 = (N : ℝ) ^ (7 / 4 : ℝ) := by
      rw [← Real.rpow_natCast (N : ℝ) 2, ← Real.rpow_add hNpos]; norm_num
    rw [h2]; exact hM7
  calc ‖∑ r ∈ (Finset.Icc 1 R₀).filter (fun r => ¬ 2 ∣ r), _‖
      ≤ ∑ r ∈ (Finset.Icc 1 R₀).filter (fun r => ¬ 2 ∣ r),
          2 * Kφ0 * (M : ℝ) * (2 * (B_P : ℝ) * KW0 * KW1 * (N : ℝ) ^ (1 / 2 : ℝ) +
            KW2 ^ 2 * 512 * (M : ℝ) ^ 6 / (384 * (N : ℝ) ^ 2)) :=
        (norm_sum_le ..).trans (Finset.sum_le_sum hterm_r)
    _ = (((Finset.Icc 1 R₀).filter (fun r => ¬ 2 ∣ r)).card : ℝ) *
          (2 * Kφ0 * (M : ℝ) * (2 * (B_P : ℝ) * KW0 * KW1 * (N : ℝ) ^ (1 / 2 : ℝ) +
            KW2 ^ 2 * 512 * (M : ℝ) ^ 6 / (384 * (N : ℝ) ^ 2))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (R₀ : ℝ) * (2 * Kφ0 * (M : ℝ) * (2 * (B_P : ℝ) * KW0 * KW1 * (N : ℝ) ^ (1 / 2 : ℝ) +
          KW2 ^ 2 * 512 * (M : ℝ) ^ 6 / (384 * (N : ℝ) ^ 2))) :=
        mul_le_mul_of_nonneg_right hcard_R0 (by positivity)
    _ = (4 * (B_P : ℝ) * KW0 * KW1 * Kφ0 * ((R₀ : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ)) +
          (2 * Kφ0 * KW2 ^ 2 * 512 / 384) * ((R₀ : ℝ) * (M : ℝ) ^ 6 / (N : ℝ) ^ 2)) * (M : ℝ) := by ring
    _ ≤ (4 * (B_P : ℝ) * KW0 * KW1 * Kφ0 * (N : ℝ) ^ (3 / 4 : ℝ) +
          (2 * Kφ0 * KW2 ^ 2 * 512 / 384) * (N : ℝ) ^ (-(1 / 4 : ℝ))) * (M : ℝ) :=
        mul_le_mul_of_nonneg_right
          (add_le_add (mul_le_mul_of_nonneg_left hR0N12 (by positivity))
            (mul_le_mul_of_nonneg_left hR0M6 (by positivity))) hMpos.le

lemma poly_major_arc_main_to_trunc (a : ℕ) (b c_poly : ℤ) {W φ : ℝ → ℝ}
    {KW0 KW1 KW2 Kφ0 : ℝ}
    (hKW0 : 0 ≤ KW0) (hKW1 : 0 ≤ KW1) (hKW2 : 0 ≤ KW2) (hKφ0 : 0 ≤ Kφ0)
    (hWsupp : Function.support W ⊆ Set.Icc (1 / 5 : ℝ) (4 / 5))
    (hWbdd : ∀ x, |W x| ≤ KW0) (hWlip : ∀ x y, |W x - W y| ≤ KW1 * |x - y|)
    (hW2nd : ∀ x h : ℝ, |W (x + 2 * h) - 2 * W (x + h) + W x| ≤ KW2 * h ^ 2)
    (hφbdd : ∀ x, |φ x| ≤ Kφ0)
    {N M R₀ K : ℕ} (hN100 : 100 ≤ N) (hKeq : N = 2 * K) (hM1 : 1 ≤ M)
    (hR₀ : 1 ≤ R₀) (h10 : 10 * R₀ ≤ M) (hM4 : (M : ℝ) ^ 4 ≤ (N : ℝ))
    (h10P : ∀ m ∈ Finset.Icc 1 M, 10 * |2 * polyVal a b c_poly m| < (N : ℤ))
    (hP_bd : ∀ m ∈ Finset.Icc 1 M, |polyVal a b c_poly m| ≤ ((a + b.natAbs + c_poly.natAbs + 1 : ℕ) : ℤ) * (M : ℤ) ^ 2) :
    let B_P : ℕ := a + b.natAbs + c_poly.natAbs + 1
    let J0 : ℝ := ∑ n ∈ Finset.Icc 1 N, W ((n : ℝ) / (N : ℝ)) * W (((N - n : ℕ) : ℝ) / (N : ℝ))
    let mainArcSum : ℂ :=
      ∑ r ∈ Finset.Icc 1 R₀,
        ∑ k ∈ (Finset.Icc 1 r).filter (fun k => Nat.Coprime k r),
          let q₁ : ℕ := (2 * r) / Nat.gcd k (2 * r)
          let q₂ : ℕ := (2 * r) / Nat.gcd (k + r) (2 * r)
          let rad : ℝ := SingleNSquareShiftFiveHalvesGrhAux.arcRad M R₀ r
          intervalIntegral (fun β : ℝ =>
            (SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q₁ β ^ 2 *
                SingleNSquareShiftFiveHalvesGrhAux.e (-(N : ℝ) * ((k : ℝ) / (2 * (r : ℝ)) + β)) +
              SingleNSquareShiftFiveHalvesGrhAux.M_arc_fn W N q₂ β ^ 2 *
                SingleNSquareShiftFiveHalvesGrhAux.e (-(N : ℝ) * (((k : ℝ) + (r : ℝ)) / (2 * (r : ℝ)) + β))) *
              F_poly a b c_poly φ M ((k : ℝ) / (2 * (r : ℝ)) + β))
            (-rad) rad volume
    |mainArcSum.re -
      J0 * ∑ m ∈ Finset.Icc 1 M, φ ((m : ℝ) / (M : ℝ)) *
        ∑ r ∈ Finset.Icc 1 R₀, singTerm (polyShiftK a b c_poly K m) r| ≤
      (4 * (B_P : ℝ) * KW0 * KW1 * Kφ0 * (N : ℝ) ^ (3 / 4 : ℝ) +
        (2 * Kφ0 * KW2 ^ 2 * 512 / 384) * (N : ℝ) ^ (-(1 / 4 : ℝ))) * (M : ℝ) := by
  intro B_P J0 mainArcSum
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
  have hpos : ∀ m ∈ Finset.Icc 1 M, 0 ≤ (K : ℤ) - polyVal a b c_poly m := fun m hm => by
    have := abs_ten_mul_bounds (h10P m hm); omega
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
  let V : ℝ → ℂ := fun β => ∑ n ∈ Finset.Icc 1 N, (W ((n : ℝ) / (N : ℝ)) : ℂ) * SingleNMajorMainAndSieveL2Aux.e ((n : ℝ) * β)
  let totalC : ℂ :=
    ∑ r ∈ (Finset.Icc 1 R₀).filter (fun r => ¬ 2 ∣ r),
      ((2 * (((ArithmeticFunction.moebius r : ℤ) : ℝ) / (Nat.totient r : ℝ)) ^ 2 : ℝ) : ℂ) *
        ∑ m ∈ Finset.Icc 1 M, (φ ((m : ℝ) / (M : ℝ)) : ℂ) *
          (∑ k ∈ (Finset.Icc 1 r).filter (fun k => Nat.Coprime k r),
            SingleNMajorMainAndSieveL2Aux.e (-(((polyShiftK a b c_poly K m : ℕ) : ℝ) * (k : ℝ) / (r : ℝ)))) *
          intervalIntegral (fun β : ℝ =>
            V β ^ 2 * SingleNMajorMainAndSieveL2Aux.e (-(((((N : ℤ) - 2 * polyVal a b c_poly m).toNat : ℕ) : ℝ) * β)))
            (-((R₀ : ℝ) / (8 * (r : ℝ) * (M : ℝ) ^ 2)))
            ((R₀ : ℝ) / (8 * (r : ℝ) * (M : ℝ) ^ 2)) volume
  let mainC : ℂ :=
    ∑ r ∈ (Finset.Icc 1 R₀).filter (fun r => ¬ 2 ∣ r),
      ((2 * (((ArithmeticFunction.moebius r : ℤ) : ℝ) / (Nat.totient r : ℝ)) ^ 2 : ℝ) : ℂ) *
        ∑ m ∈ Finset.Icc 1 M, (φ ((m : ℝ) / (M : ℝ)) : ℂ) *
          (∑ k ∈ (Finset.Icc 1 r).filter (fun k => Nat.Coprime k r),
            SingleNMajorMainAndSieveL2Aux.e (-(((polyShiftK a b c_poly K m : ℕ) : ℝ) * (k : ℝ) / (r : ℝ)))) * (J0 : ℂ)
  have hmainArc_eq : mainArcSum = totalC := by
    dsimp only [mainArcSum, totalC]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun r hr => ?_
    exact poly_major_arc_rc_sum_eq a b c_poly W φ N M R₀ K r hKeq (Finset.mem_Icc.mp hr).1 hpos
  have hrepl := poly_major_arc_repl_err_le a b c_poly (K := K)
    hKW0 hKW1 hKW2 hKφ0 hWsupp hWbdd hWlip hW2nd hφbdd
    hN100 hM1 h10 hR₀ hM2_le_sqrt hM_le_N14 h10P hP_bd
  have hmainC_eq : mainC = ((J0 * ∑ m ∈ Finset.Icc 1 M, φ ((m : ℝ) / (M : ℝ)) *
      ∑ r ∈ Finset.Icc 1 R₀, singTerm (polyShiftK a b c_poly K m) r : ℝ) : ℂ) := by
    dsimp only [mainC]
    have h1 : ∑ r ∈ (Finset.Icc 1 R₀).filter (fun r => ¬ 2 ∣ r),
        ((2 * (((ArithmeticFunction.moebius r : ℤ) : ℝ) / (Nat.totient r : ℝ)) ^ 2 : ℝ) : ℂ) *
          ∑ m ∈ Finset.Icc 1 M, (φ ((m : ℝ) / (M : ℝ)) : ℂ) *
            (∑ k ∈ (Finset.Icc 1 r).filter (fun k => Nat.Coprime k r),
              SingleNMajorMainAndSieveL2Aux.e (-(((polyShiftK a b c_poly K m : ℕ) : ℝ) * (k : ℝ) / (r : ℝ)))) * (J0 : ℂ) =
        ((∑ r ∈ Finset.Icc 1 R₀, ∑ m ∈ Finset.Icc 1 M,
            J0 * φ ((m : ℝ) / (M : ℝ)) * singTerm (polyShiftK a b c_poly K m) r : ℝ) : ℂ) := by
      rw [Finset.sum_filter]
      have hcast_sum : ((∑ r ∈ Finset.Icc 1 R₀, ∑ m ∈ Finset.Icc 1 M,
            J0 * φ ((m : ℝ) / (M : ℝ)) * singTerm (polyShiftK a b c_poly K m) r : ℝ) : ℂ) =
          ∑ r ∈ Finset.Icc 1 R₀, ∑ m ∈ Finset.Icc 1 M,
            ((J0 * φ ((m : ℝ) / (M : ℝ)) * singTerm (polyShiftK a b c_poly K m) r : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hcast_sum]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
      by_cases hodd : ¬ 2 ∣ r
      · rw [if_pos hodd, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [SingleNMajorMainAndSieveL2Aux.ramanujan_sum_eq r (polyShiftK a b c_poly K m) hr1]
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
        ∑ r ∈ Finset.Icc 1 R₀, singTerm (polyShiftK a b c_poly K m) r| ≤ ‖totalC - mainC‖ := by
    rw [hmainArc_eq, hmainC_eq]
    have hdiff : (totalC - ((J0 * ∑ m ∈ Finset.Icc 1 M, φ ((m : ℝ) / (M : ℝ)) *
        ∑ r ∈ Finset.Icc 1 R₀, singTerm (polyShiftK a b c_poly K m) r : ℝ) : ℂ)).re =
        totalC.re - J0 * ∑ m ∈ Finset.Icc 1 M, φ ((m : ℝ) / (M : ℝ)) *
          ∑ r ∈ Finset.Icc 1 R₀, singTerm (polyShiftK a b c_poly K m) r := by simp
    rw [← hdiff]
    exact Complex.abs_re_le_norm _
  exact hre_le.trans hrepl

end

end Conjectures.Goldbach.SingleNQuadraticPolyShiftGrh.MajorArcMain
