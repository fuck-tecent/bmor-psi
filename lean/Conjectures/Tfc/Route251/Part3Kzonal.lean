import Conjectures.Tfc.Route251.Part1Base
import Conjectures.Tfc.Route251.Part2Sphere
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.MeanInequalities

namespace TfcRoute251

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

def clampI (x : ℝ) : I :=
  ⟨max (-1) (min 1 x), ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩⟩

lemma clampI_of_mem {x : ℝ} (hx : x ∈ I) : (clampI x).val = x := by
  simp [clampI, min_eq_right hx.2, max_eq_right hx.1]

lemma continuous_clampI : Continuous clampI :=
  Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _

def Kzonal (g : I → ℝ) (t : I) : ℝ :=
  (1 / Real.pi) * ∫ φ in (0 : ℝ)..Real.pi,
    (1 + Real.cos φ) * ((1 / 2 : ℝ) *
      ∫ u in (-1 : ℝ)..1,
        g (clampI (t.val * Real.cos φ - Real.sqrt (1 - t.val ^ 2) * Real.sin φ * u)))

private lemma T_eval_cos (n : ℕ) (θ : ℝ) :
    (Polynomial.Chebyshev.T ℝ (n : ℤ)).eval (Real.cos θ) = Real.cos ((n : ℝ) * θ) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp [Polynomial.Chebyshev.T_zero]
    | 1 => simp [Polynomial.Chebyshev.T_one]
    | k + 2 =>
      have hrec := Polynomial.Chebyshev.T_add_two ℝ (k : ℤ)
      have hc2 : ((k + 2 : ℕ) : ℤ) = (k : ℤ) + 2 := by push_cast; ring
      have hc1 : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by push_cast; ring
      rw [hc2, hrec]
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
      rw [← hc1, ih (k + 1) (by omega), ih k (by omega)]
      have h1 := Real.cos_add (((k + 1 : ℕ) : ℝ) * θ) θ
      have h2 := Real.cos_sub (((k + 1 : ℕ) : ℝ) * θ) θ
      have ha : ((k + 1 : ℕ) : ℝ) * θ + θ = ((k + 2 : ℕ) : ℝ) * θ := by push_cast; ring
      have hs : ((k + 1 : ℕ) : ℝ) * θ - θ = (k : ℝ) * θ := by push_cast; ring
      rw [ha] at h1
      rw [hs] at h2
      linarith

private lemma hasDerivAt_poly_linear (P : Polynomial ℝ) (a b u : ℝ) :
    HasDerivAt (fun x : ℝ => P.eval (a - b * x))
      ((Polynomial.derivative P).eval (a - b * u) * (-b)) u := by
  have hlin : HasDerivAt (fun x : ℝ => a - b * x) (-b) u := by
    have h1 : HasDerivAt (fun x : ℝ => b * x) b u := by
      have h := (hasDerivAt_id u).const_mul b
      simpa using h
    have h2 : HasDerivAt (fun x : ℝ => a - b * x) (0 - b) u := (hasDerivAt_const u a).sub h1
    rwa [zero_sub] at h2
  exact (P.hasDerivAt (a - b * u)).comp u hlin

private lemma inner_avg_U (l : ℕ) (θ φ : ℝ) (hθ : θ ∈ Set.Icc (0 : ℝ) Real.pi)
    (hφ : φ ∈ Set.Icc (0 : ℝ) Real.pi) :
    (1 / 2 : ℝ) * ∫ u in (-1 : ℝ)..1,
      (Polynomial.Chebyshev.U ℝ (l : ℤ)).eval (Real.cos θ * Real.cos φ - Real.sin θ * Real.sin φ * u) =
      (1 / ((l : ℝ) + 1)) *
        (Polynomial.Chebyshev.U ℝ (l : ℤ)).eval (Real.cos θ) *
        (Polynomial.Chebyshev.U ℝ (l : ℤ)).eval (Real.cos φ) := by
  have hU_one : (Polynomial.Chebyshev.U ℝ (l : ℤ)).eval 1 = (l : ℝ) + 1 := by
    simp [Polynomial.Chebyshev.U_eval_one]
  have hU_neg_one : (Polynomial.Chebyshev.U ℝ (l : ℤ)).eval (-1) = (-1 : ℝ) ^ l * ((l : ℝ) + 1) := by
    simp [Polynomial.Chebyshev.U_eval_neg_one]
  have hU_neg : ∀ n : ℕ, ∀ x : ℝ, (Polynomial.Chebyshev.U ℝ (n : ℤ)).eval (-x) =
      (-1 : ℝ) ^ n * (Polynomial.Chebyshev.U ℝ (n : ℤ)).eval x := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro x
      match n with
      | 0 => simp [Polynomial.Chebyshev.U_zero]
      | 1 => simp [Polynomial.Chebyshev.U_one]
      | k + 2 =>
        have hrec := Polynomial.Chebyshev.U_add_two ℝ (k : ℤ)
        have hc2 : ((k + 2 : ℕ) : ℤ) = (k : ℤ) + 2 := by push_cast; ring
        have hc1 : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by push_cast; ring
        rw [hc2, hrec]
        simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
        rw [← hc1, ih (k + 1) (by omega) x, ih k (by omega) x]
        rw [pow_add, pow_add]; ring
  by_cases hsin : Real.sin θ * Real.sin φ = 0
  · simp only [hsin, zero_mul, sub_zero, intervalIntegral.integral_const, smul_eq_mul]
    have h2 : (1 / 2 : ℝ) * ((1 - (-1 : ℝ)) *
        (Polynomial.Chebyshev.U ℝ (l : ℤ)).eval (Real.cos θ * Real.cos φ)) =
        (Polynomial.Chebyshev.U ℝ (l : ℤ)).eval (Real.cos θ * Real.cos φ) := by ring
    rw [h2]
    rcases mul_eq_zero.mp hsin with hθ0 | hφ0
    · have hc : Real.cos θ = 1 ∨ Real.cos θ = -1 := by
        have hsq := Real.sin_sq_add_cos_sq θ
        rw [hθ0, zero_pow two_ne_zero, zero_add] at hsq
        rcases sq_eq_one_iff.mp hsq with h | h <;> [exact Or.inl h; exact Or.inr h]
      rcases hc with hc1 | hc2
      · rw [hc1, one_mul, hU_one]; field_simp
      · rw [hc2, neg_one_mul, hU_neg l, hU_neg_one]; field_simp
    · have hc : Real.cos φ = 1 ∨ Real.cos φ = -1 := by
        have hsq := Real.sin_sq_add_cos_sq φ
        rw [hφ0, zero_pow two_ne_zero, zero_add] at hsq
        rcases sq_eq_one_iff.mp hsq with h | h <;> [exact Or.inl h; exact Or.inr h]
      rcases hc with hc1 | hc2
      · rw [hc1, mul_one, hU_one]; field_simp
      · rw [hc2, mul_neg_one, hU_neg l, hU_neg_one]; field_simp
  · have hsin_θ : Real.sin θ ≠ 0 := left_ne_zero_of_mul hsin
    have hsin_φ : Real.sin φ ≠ 0 := right_ne_zero_of_mul hsin
    have hlp : ((l : ℝ) + 1) ≠ 0 := by positivity
    let a : ℝ := Real.cos θ * Real.cos φ
    let b : ℝ := Real.sin θ * Real.sin φ
    have hb : b ≠ 0 := hsin
    let pT : Polynomial ℝ := Polynomial.Chebyshev.T ℝ ((l + 1 : ℕ) : ℤ)
    let pU : Polynomial ℝ := Polynomial.Chebyshev.U ℝ (l : ℤ)
    have hder_eq : Polynomial.derivative pT = ((l + 1 : ℕ) : Polynomial ℝ) * pU := by
      dsimp only [pT, pU]
      have h := Polynomial.Chebyshev.T_derivative_eq_U (R := ℝ) ((l + 1 : ℕ) : ℤ)
      have hsub : ((l + 1 : ℕ) : ℤ) - 1 = (l : ℤ) := by push_cast; ring
      rw [hsub] at h
      simpa using h
    have hF_deriv : ∀ u ∈ Set.uIcc (-1 : ℝ) 1,
        HasDerivAt (fun x : ℝ => -(pT.eval (a - b * x)) / (((l : ℝ) + 1) * b))
          (pU.eval (a - b * u)) u := by
      intro u _
      have hcomp := ((hasDerivAt_poly_linear pT a b u).neg).div_const (((l : ℝ) + 1) * b)
      have hval : -((Polynomial.derivative pT).eval (a - b * u) * (-b)) / (((l : ℝ) + 1) * b) =
          pU.eval (a - b * u) := by
        rw [hder_eq, Polynomial.eval_mul, Polynomial.eval_natCast]
        push_cast; field_simp [hlp, hb]
      rwa [hval] at hcomp
    have hintg : IntervalIntegrable (fun u : ℝ => pU.eval (a - b * u)) volume (-1) 1 :=
      (pU.continuous.comp (continuous_const.sub (continuous_const.mul continuous_id))).intervalIntegrable (μ := volume) (-1) 1
    change (1 / 2 : ℝ) * ∫ u in (-1 : ℝ)..1, pU.eval (a - b * u) = _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hintg]
    have hadd : a - b * 1 = Real.cos (θ + φ) := by dsimp only [a, b]; rw [mul_one, Real.cos_add]
    have hsub : a - b * (-1) = Real.cos (θ - φ) := by dsimp only [a, b]; rw [Real.cos_sub]; ring
    dsimp only [pT]
    rw [hadd, hsub, T_eval_cos (l + 1) (θ + φ), T_eval_cos (l + 1) (θ - φ)]
    have htrig : Real.cos (((l + 1 : ℕ) : ℝ) * (θ - φ)) - Real.cos (((l + 1 : ℕ) : ℝ) * (θ + φ)) =
        2 * Real.sin (((l + 1 : ℕ) : ℝ) * θ) * Real.sin (((l + 1 : ℕ) : ℝ) * φ) := by
      have hc1 := Real.cos_sub (((l + 1 : ℕ) : ℝ) * θ) (((l + 1 : ℕ) : ℝ) * φ)
      have hc2 := Real.cos_add (((l + 1 : ℕ) : ℝ) * θ) (((l + 1 : ℕ) : ℝ) * φ)
      rw [show ((l + 1 : ℕ) : ℝ) * (θ - φ) = ((l + 1 : ℕ) : ℝ) * θ - ((l + 1 : ℕ) : ℝ) * φ by ring,
        show ((l + 1 : ℕ) : ℝ) * (θ + φ) = ((l + 1 : ℕ) : ℝ) * θ + ((l + 1 : ℕ) : ℝ) * φ by ring]
      linarith
    have hUθ := U_eval_cos l θ
    have hUφ := U_eval_cos l φ
    have hstep : (1 / 2 : ℝ) *
        (-Real.cos (((l + 1 : ℕ) : ℝ) * (θ + φ)) / (((l : ℝ) + 1) * b) -
          -Real.cos (((l + 1 : ℕ) : ℝ) * (θ - φ)) / (((l : ℝ) + 1) * b)) =
        (Real.sin (((l + 1 : ℕ) : ℝ) * θ) * Real.sin (((l + 1 : ℕ) : ℝ) * φ)) /
          (((l : ℝ) + 1) * b) := by
      have h1 : (-Real.cos (((l + 1 : ℕ) : ℝ) * (θ + φ)) / (((l : ℝ) + 1) * b) -
          -Real.cos (((l + 1 : ℕ) : ℝ) * (θ - φ)) / (((l : ℝ) + 1) * b)) =
          (Real.cos (((l + 1 : ℕ) : ℝ) * (θ - φ)) - Real.cos (((l + 1 : ℕ) : ℝ) * (θ + φ))) /
            (((l : ℝ) + 1) * b) := by ring
      rw [h1, htrig]; ring
    rw [hstep, ← hUθ, ← hUφ]
    dsimp only [b]
    field_simp [hlp, hsin_θ, hsin_φ]

private lemma integral_one_add_cos_mul_U (l : ℕ) :
    (1 / Real.pi) * ∫ φ in (0 : ℝ)..Real.pi,
      (1 + Real.cos φ) * (Polynomial.Chebyshev.U ℝ (l : ℤ)).eval (Real.cos φ) = 1 := by
  have hcos_int : ∀ k : ℕ, 1 ≤ k → ∫ φ in (0 : ℝ)..Real.pi, Real.cos ((k : ℝ) * φ) = 0 := by
    intro k hk
    have hkr : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hd : ∀ φ ∈ Set.uIcc (0 : ℝ) Real.pi,
        HasDerivAt (fun x : ℝ => Real.sin ((k : ℝ) * x) / (k : ℝ)) (Real.cos ((k : ℝ) * φ)) φ := by
      intro φ _
      have hm : HasDerivAt (fun x : ℝ => (k : ℝ) * x) (k : ℝ) φ := by
        simpa using (hasDerivAt_id φ).const_mul (k : ℝ)
      have hs : HasDerivAt (fun x : ℝ => Real.sin ((k : ℝ) * x) / (k : ℝ))
          (Real.cos ((k : ℝ) * φ) * (k : ℝ) / (k : ℝ)) φ :=
        ((Real.hasDerivAt_sin ((k : ℝ) * φ)).comp φ hm).div_const (k : ℝ)
      convert hs using 1; field_simp [hkr]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable (μ := volume) 0 Real.pi)]
    simp [Real.sin_nat_mul_pi]
  induction l using Nat.strong_induction_on with
  | _ l ih =>
    match l with
    | 0 =>
      simp only [Nat.cast_zero, Polynomial.Chebyshev.U_zero, Polynomial.eval_one, mul_one]
      rw [intervalIntegral.integral_add
        (continuous_const.intervalIntegrable (μ := volume) 0 Real.pi)
        (Real.continuous_cos.intervalIntegrable (μ := volume) 0 Real.pi)]
      have hc1 : ∫ φ in (0 : ℝ)..Real.pi, Real.cos φ = 0 := by
        have h := hcos_int 1 (by omega)
        simpa only [Nat.cast_one, one_mul] using h
      rw [hc1, add_zero, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
      field_simp [Real.pi_ne_zero]
    | 1 =>
      simp only [Nat.cast_one, Polynomial.Chebyshev.U_one, Polynomial.eval_mul,
        Polynomial.eval_ofNat, Polynomial.eval_X]
      have hexp : (fun φ : ℝ => (1 + Real.cos φ) * (2 * Real.cos φ)) =
          fun φ => 1 + 2 * Real.cos φ + Real.cos ((2 : ℕ) * φ) := by
        funext φ; have h := Real.cos_two_mul φ; push_cast; linarith
      rw [hexp]
      have hi1 : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 Real.pi :=
        continuous_const.intervalIntegrable (μ := volume) 0 Real.pi
      have hi2 : IntervalIntegrable (fun φ : ℝ => 2 * Real.cos φ) volume 0 Real.pi :=
        (continuous_const.mul Real.continuous_cos).intervalIntegrable (μ := volume) 0 Real.pi
      have hi3 : IntervalIntegrable (fun φ : ℝ => Real.cos ((2 : ℕ) * φ)) volume 0 Real.pi :=
        (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable (μ := volume) 0 Real.pi
      have hc1 : ∫ φ in (0 : ℝ)..Real.pi, Real.cos φ = 0 := by
        have h := hcos_int 1 (by omega)
        simpa only [Nat.cast_one, one_mul] using h
      rw [intervalIntegral.integral_add (hi1.add hi2) hi3,
        intervalIntegral.integral_add hi1 hi2,
        intervalIntegral.integral_const_mul, hc1, hcos_int 2 (by omega)]
      simp only [mul_zero, add_zero, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
      field_simp [Real.pi_ne_zero]
    | k + 2 =>
      have hdiff_id : ∀ φ : ℝ,
          (Polynomial.Chebyshev.U ℝ ((k + 2 : ℕ) : ℤ)).eval (Real.cos φ) -
            (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval (Real.cos φ) =
            2 * Real.cos (((k + 2 : ℕ) : ℝ) * φ) := by
        intro φ
        by_cases hs : Real.sin φ = 0
        · have hc : Real.cos φ = 1 ∨ Real.cos φ = -1 := by
            have hsq := Real.sin_sq_add_cos_sq φ
            rw [hs, zero_pow two_ne_zero, zero_add] at hsq
            rcases sq_eq_one_iff.mp hsq with h | h <;> [exact Or.inl h; exact Or.inr h]
          rcases hc with hc1 | hc2
          · rw [hc1, Polynomial.Chebyshev.U_eval_one, Polynomial.Chebyshev.U_eval_one]
            have hcos : Real.cos (((k + 2 : ℕ) : ℝ) * φ) = 1 := by
              rw [← T_eval_cos (k + 2) φ, hc1, Polynomial.Chebyshev.T_eval_one]
            rw [hcos]; push_cast; ring
          · have hneg : ∀ n : ℕ, (((n : ℤ).negOnePow : ℤ) : ℝ) = (-1 : ℝ) ^ n := fun n => by
              induction n with
              | zero => simp
              | succ n ih => rw [Nat.cast_succ, Int.negOnePow_succ]; push_cast; rw [ih, pow_succ]; ring
            rw [hc2, Polynomial.Chebyshev.U_eval_neg_one, Polynomial.Chebyshev.U_eval_neg_one]
            have hcos : Real.cos (((k + 2 : ℕ) : ℝ) * φ) = (-1 : ℝ) ^ (k + 2) := by
              rw [← T_eval_cos (k + 2) φ, hc2, Polynomial.Chebyshev.T_eval_neg_one, hneg]
            rw [hcos, hneg, hneg]
            push_cast; rw [pow_add]; ring
        · apply mul_right_cancel₀ hs
          rw [sub_mul, U_eval_cos (k + 2) φ, U_eval_cos k φ]
          have h1 := Real.sin_add (((k + 2 : ℕ) : ℝ) * φ) φ
          have h2 := Real.sin_sub (((k + 2 : ℕ) : ℝ) * φ) φ
          have ha : ((k + 2 : ℕ) : ℝ) * φ + φ = ((k + 3 : ℕ) : ℝ) * φ := by push_cast; ring
          have hb : ((k + 2 : ℕ) : ℝ) * φ - φ = ((k + 1 : ℕ) : ℝ) * φ := by push_cast; ring
          rw [ha] at h1; rw [hb] at h2
          linarith
      have hzero : ∫ φ in (0 : ℝ)..Real.pi,
          (1 + Real.cos φ) * (2 * Real.cos (((k + 2 : ℕ) : ℝ) * φ)) = 0 := by
        have hexp : (fun φ : ℝ => (1 + Real.cos φ) * (2 * Real.cos (((k + 2 : ℕ) : ℝ) * φ))) =
            fun φ => 2 * Real.cos (((k + 2 : ℕ) : ℝ) * φ) +
              Real.cos (((k + 3 : ℕ) : ℝ) * φ) + Real.cos (((k + 1 : ℕ) : ℝ) * φ) := by
          funext φ
          have h1 := Real.cos_add (((k + 2 : ℕ) : ℝ) * φ) φ
          have h2 := Real.cos_sub (((k + 2 : ℕ) : ℝ) * φ) φ
          have ha : ((k + 2 : ℕ) : ℝ) * φ + φ = ((k + 3 : ℕ) : ℝ) * φ := by push_cast; ring
          have hb : ((k + 2 : ℕ) : ℝ) * φ - φ = ((k + 1 : ℕ) : ℝ) * φ := by push_cast; ring
          rw [ha] at h1; rw [hb] at h2; linarith
        rw [hexp]
        have hi1 : IntervalIntegrable (fun φ : ℝ => 2 * Real.cos (((k + 2 : ℕ) : ℝ) * φ)) volume 0 Real.pi :=
          (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable (μ := volume) 0 Real.pi
        have hi2 : IntervalIntegrable (fun φ : ℝ => Real.cos (((k + 3 : ℕ) : ℝ) * φ)) volume 0 Real.pi :=
          (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable (μ := volume) 0 Real.pi
        have hi3 : IntervalIntegrable (fun φ : ℝ => Real.cos (((k + 1 : ℕ) : ℝ) * φ)) volume 0 Real.pi :=
          (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable (μ := volume) 0 Real.pi
        rw [intervalIntegral.integral_add (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2,
          intervalIntegral.integral_const_mul,
          hcos_int (k + 2) (by omega), hcos_int (k + 3) (by omega), hcos_int (k + 1) (by omega)]
        ring
      have hsplit : (fun φ : ℝ => (1 + Real.cos φ) * (Polynomial.Chebyshev.U ℝ ((k + 2 : ℕ) : ℤ)).eval (Real.cos φ)) =
          fun φ => (1 + Real.cos φ) * (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval (Real.cos φ) +
            (1 + Real.cos φ) * (2 * Real.cos (((k + 2 : ℕ) : ℝ) * φ)) := by
        funext φ
        have hm := congrArg (fun x => (1 + Real.cos φ) * x) (hdiff_id φ)
        rw [mul_sub] at hm
        linarith
      have hcA : IntervalIntegrable
          (fun φ : ℝ => (1 + Real.cos φ) * (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval (Real.cos φ))
          volume 0 Real.pi :=
        ((continuous_const.add Real.continuous_cos).mul
          ((Polynomial.Chebyshev.U ℝ (k : ℤ)).continuous.comp Real.continuous_cos)).intervalIntegrable (μ := volume) 0 Real.pi
      have hcB : IntervalIntegrable
          (fun φ : ℝ => (1 + Real.cos φ) * (2 * Real.cos (((k + 2 : ℕ) : ℝ) * φ)))
          volume 0 Real.pi :=
        ((continuous_const.add Real.continuous_cos).mul
          (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id)))).intervalIntegrable (μ := volume) 0 Real.pi
      rw [hsplit, intervalIntegral.integral_add hcA hcB, hzero, add_zero]
      exact ih k (by omega)

lemma Kzonal_U (l : ℕ) (t : I) :
    Kzonal (UFun l) t = (1 / ((l : ℝ) + 1)) * UFun l t := by
  let θ := Real.arccos t.val
  have hθ : θ ∈ Set.Icc (0 : ℝ) Real.pi := ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  have hcosθ : Real.cos θ = t.val := Real.cos_arccos t.property.1 t.property.2
  have hsinθ : Real.sin θ = Real.sqrt (1 - t.val ^ 2) := Real.sin_arccos t.val
  unfold Kzonal
  have hinner : ∀ φ ∈ Set.uIcc (0 : ℝ) Real.pi,
      (1 + Real.cos φ) * ((1 / 2 : ℝ) *
        ∫ u in (-1 : ℝ)..1,
          UFun l (clampI (t.val * Real.cos φ - Real.sqrt (1 - t.val ^ 2) * Real.sin φ * u))) =
      ((1 / ((l : ℝ) + 1)) * UFun l t) *
        ((1 + Real.cos φ) * (Polynomial.Chebyshev.U ℝ (l : ℤ)).eval (Real.cos φ)) := by
    intro φ hφ
    rw [Set.uIcc_of_le Real.pi_pos.le] at hφ
    have hclamp : ∀ u ∈ Set.uIcc (-1 : ℝ) 1,
        UFun l (clampI (t.val * Real.cos φ - Real.sqrt (1 - t.val ^ 2) * Real.sin φ * u)) =
        (Polynomial.Chebyshev.U ℝ (l : ℤ)).eval (Real.cos θ * Real.cos φ - Real.sin θ * Real.sin φ * u) := by
      intro u hu
      rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hu
      rw [← hsinθ, ← hcosθ]
      have hmem : Real.cos θ * Real.cos φ - Real.sin θ * Real.sin φ * u ∈ I := by
        have hs_nn : 0 ≤ Real.sin θ * Real.sin φ :=
          mul_nonneg (Real.sin_nonneg_of_mem_Icc hθ) (Real.sin_nonneg_of_mem_Icc hφ)
        have hlo : Real.cos (θ + φ) ≤ Real.cos θ * Real.cos φ - Real.sin θ * Real.sin φ * u := by
          rw [Real.cos_add]; nlinarith [hu.2, hs_nn]
        have hhi : Real.cos θ * Real.cos φ - Real.sin θ * Real.sin φ * u ≤ Real.cos (θ - φ) := by
          rw [Real.cos_sub]; nlinarith [hu.1, hs_nn]
        exact ⟨(Real.neg_one_le_cos _).trans hlo, hhi.trans (Real.cos_le_one _)⟩
      unfold UFun
      rw [clampI_of_mem hmem]
    rw [intervalIntegral.integral_congr hclamp, inner_avg_U l θ φ hθ hφ]
    unfold UFun
    rw [hcosθ]
    ring
  rw [intervalIntegral.integral_congr hinner, intervalIntegral.integral_const_mul,
    ← mul_assoc, mul_comm (1 / Real.pi), mul_assoc, integral_one_add_cos_mul_U l, mul_one]

lemma Kzonal_abs_le (g : Field) (t : I) : |Kzonal g t| ≤ ‖g‖ := by
  unfold Kzonal
  rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / Real.pi)]
  have h1 : |∫ φ in (0 : ℝ)..Real.pi,
      (1 + Real.cos φ) * ((1 / 2 : ℝ) *
        ∫ u in (-1 : ℝ)..1,
          g (clampI (t.val * Real.cos φ - Real.sqrt (1 - t.val ^ 2) * Real.sin φ * u)))| ≤
      ∫ φ in (0 : ℝ)..Real.pi, (1 + Real.cos φ) * ‖g‖ := by
    have hle : ∀ φ ∈ Set.Icc (0 : ℝ) Real.pi,
        |(1 + Real.cos φ) * ((1 / 2 : ℝ) *
          ∫ u in (-1 : ℝ)..1,
            g (clampI (t.val * Real.cos φ - Real.sqrt (1 - t.val ^ 2) * Real.sin φ * u)))| ≤
        (1 + Real.cos φ) * ‖g‖ := by
      intro φ _
      have h1c : 0 ≤ 1 + Real.cos φ := by linarith [Real.neg_one_le_cos φ]
      rw [abs_mul, abs_of_nonneg h1c, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      refine mul_le_mul_of_nonneg_left ?_ h1c
      have hin : |∫ u in (-1 : ℝ)..1,
          g (clampI (t.val * Real.cos φ - Real.sqrt (1 - t.val ^ 2) * Real.sin φ * u))| ≤
          ∫ _ in (-1 : ℝ)..1, ‖g‖ := by
        have hcont_u : Continuous (fun u : ℝ =>
            g (clampI (t.val * Real.cos φ - Real.sqrt (1 - t.val ^ 2) * Real.sin φ * u))) :=
          g.continuous.comp (continuous_clampI.comp
            (continuous_const.sub (continuous_const.mul continuous_id)))
        refine (intervalIntegral.abs_integral_le_integral_abs (by norm_num : (-1 : ℝ) ≤ 1)).trans ?_
        exact intervalIntegral.integral_mono_on (by norm_num : (-1 : ℝ) ≤ 1)
          (hcont_u.abs.intervalIntegrable (μ := volume) (-1) 1)
          (continuous_const.intervalIntegrable (μ := volume) (-1) 1)
          (fun u _ => ContinuousMap.norm_coe_le_norm g _)
      rw [intervalIntegral.integral_const, smul_eq_mul] at hin
      linarith
    have hcont_phi : Continuous (fun φ : ℝ =>
        (1 + Real.cos φ) * ((1 / 2 : ℝ) *
          ∫ u in (-1 : ℝ)..1,
            g (clampI (t.val * Real.cos φ - Real.sqrt (1 - t.val ^ 2) * Real.sin φ * u)))) := by
      refine (continuous_const.add Real.continuous_cos).mul (continuous_const.mul ?_)
      have hjoint : Continuous (fun p : ℝ × ℝ =>
          g (clampI (t.val * Real.cos p.1 - Real.sqrt (1 - t.val ^ 2) * Real.sin p.1 * p.2))) :=
        g.continuous.comp (continuous_clampI.comp
          ((continuous_const.mul (Real.continuous_cos.comp continuous_fst)).sub
            ((continuous_const.mul (Real.continuous_sin.comp continuous_fst)).mul continuous_snd)))
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hjoint (-1) 1
    refine (intervalIntegral.abs_integral_le_integral_abs Real.pi_pos.le).trans ?_
    exact intervalIntegral.integral_mono_on Real.pi_pos.le
      (hcont_phi.abs.intervalIntegrable (μ := volume) 0 Real.pi)
      (((continuous_const.add Real.continuous_cos).mul continuous_const).intervalIntegrable (μ := volume) 0 Real.pi)
      hle
  have hint_const : (1 / Real.pi) * ∫ φ in (0 : ℝ)..Real.pi, (1 + Real.cos φ) * ‖g‖ = ‖g‖ := by
    rw [intervalIntegral.integral_mul_const, ← mul_assoc]
    have h0 := integral_one_add_cos_mul_U 0
    simp only [Nat.cast_zero, Polynomial.Chebyshev.U_zero, Polynomial.eval_one, mul_one] at h0
    rw [h0, one_mul]
  calc (1 / Real.pi) * |∫ φ in (0 : ℝ)..Real.pi,
        (1 + Real.cos φ) * ((1 / 2 : ℝ) *
          ∫ u in (-1 : ℝ)..1,
            g (clampI (t.val * Real.cos φ - Real.sqrt (1 - t.val ^ 2) * Real.sin φ * u)))|
      ≤ (1 / Real.pi) * ∫ φ in (0 : ℝ)..Real.pi, (1 + Real.cos φ) * ‖g‖ :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = ‖g‖ := hint_const

lemma Kzonal_continuous (g : Field) : Continuous (Kzonal g) := by
  unfold Kzonal
  refine continuous_const.mul ?_
  have hinner_cont : Continuous (fun p : I × ℝ =>
      ∫ u in (-1 : ℝ)..1,
        g (clampI (p.1.val * Real.cos p.2 - Real.sqrt (1 - p.1.val ^ 2) * Real.sin p.2 * u))) := by
    have hjoint : Continuous (fun q : (I × ℝ) × ℝ =>
        g (clampI (q.1.1.val * Real.cos q.1.2 - Real.sqrt (1 - q.1.1.val ^ 2) * Real.sin q.1.2 * q.2))) :=
      g.continuous.comp (continuous_clampI.comp
        (((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).mul
          (Real.continuous_cos.comp (continuous_snd.comp continuous_fst))).sub
          (((Real.continuous_sqrt.comp (continuous_const.sub
            ((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).pow 2))).mul
            (Real.continuous_sin.comp (continuous_snd.comp continuous_fst))).mul continuous_snd)))
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hjoint (-1) 1
  have houter : Continuous (fun p : I × ℝ =>
      (1 + Real.cos p.2) * ((1 / 2 : ℝ) *
        ∫ u in (-1 : ℝ)..1,
          g (clampI (p.1.val * Real.cos p.2 - Real.sqrt (1 - p.1.val ^ 2) * Real.sin p.2 * u)))) :=
    ((continuous_const.add (Real.continuous_cos.comp continuous_snd)).mul
      (continuous_const.mul hinner_cont))
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' houter 0 Real.pi

lemma Kzonal_add (g₁ g₂ : Field) (t : I) :
    Kzonal (fun x => g₁ x + g₂ x) t = Kzonal g₁ t + Kzonal g₂ t := by
  unfold Kzonal
  have hinner : ∀ φ : ℝ,
      ∫ u in (-1 : ℝ)..1,
        (g₁ (clampI (t.val * Real.cos φ - Real.sqrt (1 - t.val ^ 2) * Real.sin φ * u)) +
         g₂ (clampI (t.val * Real.cos φ - Real.sqrt (1 - t.val ^ 2) * Real.sin φ * u))) =
      (∫ u in (-1 : ℝ)..1,
        g₁ (clampI (t.val * Real.cos φ - Real.sqrt (1 - t.val ^ 2) * Real.sin φ * u))) +
      (∫ u in (-1 : ℝ)..1,
        g₂ (clampI (t.val * Real.cos φ - Real.sqrt (1 - t.val ^ 2) * Real.sin φ * u))) := by
    intro φ
    exact intervalIntegral.integral_add
      ((g₁.continuous.comp (continuous_clampI.comp
        (continuous_const.sub (continuous_const.mul continuous_id)))).intervalIntegrable (μ := volume) (-1) 1)
      ((g₂.continuous.comp (continuous_clampI.comp
        (continuous_const.sub (continuous_const.mul continuous_id)))).intervalIntegrable (μ := volume) (-1) 1)
  simp_rw [hinner, mul_add]
  have hc : ∀ g : Field, Continuous (fun φ : ℝ =>
      (1 + Real.cos φ) * ((1 / 2 : ℝ) *
        ∫ u in (-1 : ℝ)..1,
          g (clampI (t.val * Real.cos φ - Real.sqrt (1 - t.val ^ 2) * Real.sin φ * u)))) := by
    intro g
    refine (continuous_const.add Real.continuous_cos).mul (continuous_const.mul ?_)
    have hjoint : Continuous (fun p : ℝ × ℝ =>
        g (clampI (t.val * Real.cos p.1 - Real.sqrt (1 - t.val ^ 2) * Real.sin p.1 * p.2))) :=
      g.continuous.comp (continuous_clampI.comp
        ((continuous_const.mul (Real.continuous_cos.comp continuous_fst)).sub
          ((continuous_const.mul (Real.continuous_sin.comp continuous_fst)).mul continuous_snd)))
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hjoint (-1) 1
  rw [intervalIntegral.integral_add ((hc g₁).intervalIntegrable (μ := volume) 0 Real.pi)
    ((hc g₂).intervalIntegrable (μ := volume) 0 Real.pi), mul_add]

lemma Kzonal_smul (a : ℝ) (g : Field) (t : I) :
    Kzonal (fun x => a * g x) t = a * Kzonal g t := by
  unfold Kzonal
  simp_rw [intervalIntegral.integral_const_mul]
  have h : (fun φ : ℝ => (1 + Real.cos φ) * ((1 / 2 : ℝ) * (a *
      ∫ u in (-1 : ℝ)..1,
        g (clampI (t.val * Real.cos φ - Real.sqrt (1 - t.val ^ 2) * Real.sin φ * u))))) =
      fun φ => a * ((1 + Real.cos φ) * ((1 / 2 : ℝ) *
        ∫ u in (-1 : ℝ)..1,
          g (clampI (t.val * Real.cos φ - Real.sqrt (1 - t.val ^ 2) * Real.sin φ * u)))) := by
    funext φ; ring
  rw [h, intervalIntegral.integral_const_mul]; ring

def KzonalCLM : Field →L[ℝ] Field :=
  LinearMap.mkContinuous
    { toFun := fun g => ⟨Kzonal g, Kzonal_continuous g⟩
      map_add' := fun g₁ g₂ => by ext t; exact Kzonal_add g₁ g₂ t
      map_smul' := fun a g => by ext t; exact Kzonal_smul a g t }
    1
    (fun g => by
      rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg g)]
      intro t
      simpa [Real.norm_eq_abs] using Kzonal_abs_le g t)

lemma cf_Kzonal (g : Field) (l : ℕ) :
    cf (KzonalCLM g) l = cf g l / ((l : ℝ) + 1) := by
  have hi : ∀ f : Field, Integrable (fun t : I => f t * UFun l t) μI := fun f =>
    (f.continuous.mul (UCont l).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hcf_add : ∀ f₁ f₂ : Field, cf (⇑(f₁ + f₂)) l = cf f₁ l + cf f₂ l := by
    intro f₁ f₂; unfold cf
    have heq : (fun t : I => (f₁ + f₂) t * UFun l t) = fun t => f₁ t * UFun l t + f₂ t * UFun l t := by
      funext t; rw [ContinuousMap.add_apply, add_mul]
    rw [heq]; exact integral_add (hi f₁) (hi f₂)
  have hcf_sub : ∀ f₁ f₂ : Field, cf f₁ l - cf f₂ l = cf (⇑(f₁ - f₂)) l := by
    intro f₁ f₂; unfold cf
    have heq : (fun t : I => (f₁ - f₂) t * UFun l t) = fun t => f₁ t * UFun l t - f₂ t * UFun l t := by
      funext t; rw [ContinuousMap.sub_apply, sub_mul]
    rw [heq]; exact (integral_sub (hi f₁) (hi f₂)).symm
  have hcf_sm : ∀ (a : ℝ) (f : Field), cf (⇑(a • f)) l = a * cf f l := by
    intro a f; unfold cf
    have heq : (fun t : I => (a • f) t * UFun l t) = fun t => a * (f t * UFun l t) := by
      funext t; rw [ContinuousMap.smul_apply, smul_eq_mul, mul_assoc]
    rw [heq, integral_const_mul]
  have hU : ∀ m : ℕ, cf (KzonalCLM (UCont m)) l = cf (UCont m) l / ((l : ℝ) + 1) := by
    intro m
    have hK : (KzonalCLM (UCont m) : I → ℝ) = fun t => (1 / ((m : ℝ) + 1)) * UFun m t := by
      funext t; exact Kzonal_U m t
    unfold cf
    rw [hK]
    have hmul : (fun t : I => (1 / ((m : ℝ) + 1)) * UFun m t * UFun l t) =
        fun t => (1 / ((m : ℝ) + 1)) * (UFun m t * UFun l t) := by funext t; ring
    rw [hmul, integral_const_mul, integral_U_mul_U]
    change _ = (∫ t : I, UFun m t * UFun l t ∂μI) / ((l : ℝ) + 1)
    rw [integral_U_mul_U]
    split_ifs with hml
    · subst hml; ring
    · ring
  have hpoly : ∀ P : Polynomial ℝ,
      cf (KzonalCLM (P.toContinuousMapOn I)) l = cf (P.toContinuousMapOn I) l / ((l : ℝ) + 1) := by
    intro P
    refine Submodule.span_induction ?_ ?_ ?_ ?_ (polynomial_in_span_U P)
    · rintro _ ⟨m, rfl⟩; exact hU m
    · have hz : ((0 : Polynomial ℝ).toContinuousMapOn I) = 0 := by ext t; simp
      rw [hz, map_zero]; simp [cf]
    · intro p q _ _ hp hq
      have ha : (p + q).toContinuousMapOn I = p.toContinuousMapOn I + q.toContinuousMapOn I := by
        ext t; simp
      rw [ha, map_add, hcf_add, hcf_add, hp, hq, add_div]
    · intro a p _ hp
      have hs : (a • p).toContinuousMapOn I = a • p.toContinuousMapOn I := by ext t; simp
      rw [hs, map_smul, hcf_sm, hcf_sm, hp, mul_div_assoc]
  have hcont_cf : ∀ f : Field, |cf f l| ≤ ‖f‖ * ‖UCont l‖ := by
    intro f; unfold cf
    calc |∫ t : I, f t * UFun l t ∂μI|
        ≤ ∫ t : I, |f t * UFun l t| ∂μI := abs_integral_le_integral_abs
      _ ≤ ∫ _ : I, ‖f‖ * ‖UCont l‖ ∂μI := by
          refine integral_mono
            ((f.continuous.mul (UCont l).continuous).abs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
            (integrable_const _) fun t => ?_
          rw [abs_mul]
          exact mul_le_mul (ContinuousMap.norm_coe_le_norm f t)
            (ContinuousMap.norm_coe_le_norm (UCont l) t) (abs_nonneg _) (norm_nonneg f)
      _ = ‖f‖ * ‖UCont l‖ := by simp
  by_contra hne
  let d : ℝ := |cf (KzonalCLM g) l - cf g l / ((l : ℝ) + 1)|
  have hd : 0 < d := abs_pos.mpr (sub_ne_zero.mpr hne)
  let C : ℝ := 2 * ‖UCont l‖ + 1
  have hC : 0 < C := by positivity
  obtain ⟨P, hP⟩ := exists_polynomial_near_continuousMap (-1) 1 g (d / (2 * C)) (by positivity)
  let pC : Field := P.toContinuousMapOn I
  have hdist : ‖g - pC‖ < d / (2 * C) := by rwa [norm_sub_rev]
  have hKnorm : ‖KzonalCLM (g - pC)‖ ≤ ‖g - pC‖ := by
    have h1 := KzonalCLM.le_opNorm (g - pC)
    have h2 : ‖KzonalCLM‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ (by norm_num) _
    nlinarith [norm_nonneg (g - pC)]
  have hsub : cf (KzonalCLM g) l - cf g l / ((l : ℝ) + 1) =
      cf (KzonalCLM (g - pC)) l - cf (g - pC) l / ((l : ℝ) + 1) := by
    have h1 : cf (KzonalCLM (g - pC)) l = cf (KzonalCLM g) l - cf (KzonalCLM pC) l := by
      rw [map_sub, ← hcf_sub (KzonalCLM g) (KzonalCLM pC)]
    have h2 : cf (g - pC) l = cf g l - cf pC l := (hcf_sub g pC).symm
    rw [h1, h2, hpoly P]; ring
  have h1 : d ≤ |cf (KzonalCLM (g - pC)) l| + |cf (g - pC) l| / ((l : ℝ) + 1) := by
    dsimp only [d]; rw [hsub]
    have htri := abs_sub (cf (KzonalCLM (g - pC)) l) (cf (g - pC) l / ((l : ℝ) + 1))
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (l : ℝ) + 1)] at htri
    exact htri
  have h2 : |cf (KzonalCLM (g - pC)) l| ≤ ‖g - pC‖ * ‖UCont l‖ :=
    (hcont_cf (KzonalCLM (g - pC))).trans (mul_le_mul_of_nonneg_right hKnorm (norm_nonneg _))
  have h3 : |cf (g - pC) l| / ((l : ℝ) + 1) ≤ ‖g - pC‖ * ‖UCont l‖ := by
    have hlp : (1 : ℝ) ≤ (l : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) l]
    exact (div_le_self (abs_nonneg _) hlp).trans (hcont_cf (g - pC))
  have h4 : d ≤ C * ‖g - pC‖ := by
    have : 0 ≤ ‖g - pC‖ := norm_nonneg _
    dsimp only [C]; linarith
  have h5 : C * ‖g - pC‖ < C * (d / (2 * C)) := mul_lt_mul_of_pos_left hdist hC
  have h6 : C * (d / (2 * C)) = d / 2 := by field_simp [hC.ne']
  linarith

section SphereKzonal

def pOfI (t : I) : Y4 :=
  WithLp.toLp 2 ![Real.sqrt (1 - t.val ^ 2), 0, 0, t.val]

lemma μS3_ae_sphere : ∀ᵐ s ∂μS3, s ∈ Metric.sphere (0 : Y4) 1 := by
  rw [ae_iff]
  dsimp only [μS3]
  have hmeas : MeasurableSet {s : Y4 | s ∉ Metric.sphere (0 : Y4) 1} :=
    (Metric.isClosed_sphere.measurableSet).compl
  rw [Measure.map_apply measurable_subtype_coe hmeas]
  have hpre : (Subtype.val : Metric.sphere (0 : Y4) 1 → Y4) ⁻¹' {s | s ∉ Metric.sphere (0 : Y4) 1} = ∅ := by
    ext z; simp [z.2]
  rw [hpre, measure_empty]

lemma Kzonal_lintegral_eq (g : Field) (hg : ∀ x : I, 0 ≤ g x) (t : I) :
    ENNReal.ofReal (Kzonal g t) =
      ∫⁻ s : Y4, ENNReal.ofReal (g (clampI (s 3)) / (2 * Real.pi ^ 2 * ‖pOfI t - s‖ ^ 2)) ∂μS3 := by
  have ht1 : 0 ≤ 1 - t.val ^ 2 := by nlinarith [t.property.1, t.property.2]
  have hcs : t.val ^ 2 + Real.sqrt (1 - t.val ^ 2) ^ 2 = 1 := by
    rw [Real.sq_sqrt ht1]; ring
  let R := rot03 t.val (Real.sqrt (1 - t.val ^ 2)) hcs
  have hmp : MeasurePreserving R μS3 μS3 := rot03_measurePreserving_μS3 _ _ hcs
  let e3 : Y4 := WithLp.toLp 2 ![0, 0, 0, 1]
  have hRe3 : R e3 = pOfI t := by
    ext i; fin_cases i <;> simp [R, rot03_apply, e3, pOfI]
  have hm_f : Measurable (fun s : Y4 => ENNReal.ofReal (g (clampI (s 3)) / (2 * Real.pi ^ 2 * ‖pOfI t - s‖ ^ 2))) :=
    ENNReal.measurable_ofReal.comp
      ((g.continuous.comp (continuous_clampI.comp (EuclideanSpace.proj (3 : Fin 4)).continuous)).measurable.div
        (measurable_const.mul ((continuous_const.sub continuous_id).norm.pow 2).measurable))
  rw [← hmp.lintegral_comp_emb R.toHomeomorph.toMeasurableEquiv.measurableEmbedding]
  have hae : (fun s : Y4 => ENNReal.ofReal (g (clampI ((R s) 3)) / (2 * Real.pi ^ 2 * ‖pOfI t - R s‖ ^ 2))) =ᵐ[μS3]
      fun s : Y4 => ENNReal.ofReal (g (clampI (t.val * s 3 - Real.sqrt (1 - t.val ^ 2) * s 0)) / (4 * Real.pi ^ 2 * (1 - s 3))) := by
    filter_upwards [μS3_ae_sphere] with s hs
    have hns : ‖s‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hs
    have hns2 : s 0 ^ 2 + s 1 ^ 2 + s 2 ^ 2 + s 3 ^ 2 = 1 := by rw [← norm_sq_Y4, hns, one_pow]
    have hdist : ‖pOfI t - R s‖ ^ 2 = 2 * (1 - s 3) := by
      rw [← hRe3, ← map_sub, R.norm_map, norm_sq_Y4]
      simp only [PiLp.sub_apply, e3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      linarith
    have h3 : (R s) 3 = t.val * s 3 - Real.sqrt (1 - t.val ^ 2) * s 0 := by
      simp [R, rot03_apply]; ring
    rw [hdist, h3]
    congr 2; ring
  rw [lintegral_congr_ae hae]
  let H : ℝ × ℝ → ℝ≥0∞ := fun p =>
    ENNReal.ofReal (g (clampI (t.val * p.1 - Real.sqrt (1 - t.val ^ 2) * p.2)) / (4 * Real.pi ^ 2 * (1 - p.1)))
  have hH : Measurable H :=
    ENNReal.measurable_ofReal.comp
      ((g.continuous.comp (continuous_clampI.comp
        ((continuous_const.mul continuous_fst).sub (continuous_const.mul continuous_snd)))).measurable.div
        (measurable_const.mul (continuous_const.sub continuous_fst).measurable))
  change _ = ∫⁻ s : Y4, H (s 3, s 0) ∂μS3
  rw [lintegral_μS3_marginal hH]
  -- Simplify RHS into ENNReal.ofReal (Kzonal g t)
  have hinner_eq : ∀ φ ∈ Set.Ioo (0 : ℝ) Real.pi,
      ENNReal.ofReal (Real.sin φ ^ 2) *
        ∫⁻ u in Set.Ioo (-1 : ℝ) 1, H (Real.cos φ, Real.sin φ * u) ∂volume =
      ENNReal.ofReal ((1 / (2 * Real.pi ^ 2)) * (1 + Real.cos φ) *
        ((1 / 2 : ℝ) * ∫ u in (-1 : ℝ)..1,
          g (clampI (t.val * Real.cos φ - Real.sqrt (1 - t.val ^ 2) * Real.sin φ * u)))) := by
    intro φ hφ
    have h1mc : 0 < 1 - Real.cos φ := by
      have hlt : Real.cos φ < 1 := by
        have hle := Real.cos_le_one φ
        refine lt_of_le_of_ne hle ?_
        intro heq
        have := Real.injOn_cos ⟨hφ.1.le, hφ.2.le⟩ ⟨le_rfl, Real.pi_pos.le⟩ (by rw [heq, Real.cos_zero])
        linarith [hφ.1]
      linarith
    have hcongr_u : ∀ u ∈ Set.Ioo (-1 : ℝ) 1,
        H (Real.cos φ, Real.sin φ * u) =
          ENNReal.ofReal (1 / (4 * Real.pi ^ 2 * (1 - Real.cos φ))) *
            ENNReal.ofReal (g (clampI (t.val * Real.cos φ - Real.sqrt (1 - t.val ^ 2) * Real.sin φ * u))) := by
      intro u _
      dsimp only [H]
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
    have hm_u : Measurable (fun u : ℝ =>
        ENNReal.ofReal (g (clampI (t.val * Real.cos φ - Real.sqrt (1 - t.val ^ 2) * Real.sin φ * u)))) :=
      ENNReal.measurable_ofReal.comp
        (g.continuous.comp (continuous_clampI.comp
          (continuous_const.sub (continuous_const.mul continuous_id)))).measurable
    rw [setLIntegral_congr_fun measurableSet_Ioo hcongr_u, lintegral_const_mul _ hm_u]
    have hu_cont : Continuous (fun u : ℝ =>
        g (clampI (t.val * Real.cos φ - Real.sqrt (1 - t.val ^ 2) * Real.sin φ * u))) :=
      g.continuous.comp (continuous_clampI.comp (continuous_const.sub (continuous_const.mul continuous_id)))
    have hu_int : IntegrableOn (fun u : ℝ =>
        g (clampI (t.val * Real.cos φ - Real.sqrt (1 - t.val ^ 2) * Real.sin φ * u))) (Set.Ioo (-1) 1) volume :=
      hu_cont.continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
    have hu_nn : 0 ≤ᵐ[volume.restrict (Set.Ioo (-1) 1)] fun u : ℝ =>
        g (clampI (t.val * Real.cos φ - Real.sqrt (1 - t.val ^ 2) * Real.sin φ * u)) :=
      ae_of_all _ fun u => hg _
    rw [← ofReal_integral_eq_lintegral_ofReal hu_int hu_nn,
        setIntegral_congr_set Ioo_ae_eq_Ioc,
        ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
        ← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hsin2 : Real.sin φ ^ 2 = (1 - Real.cos φ) * (1 + Real.cos φ) := by
      linarith [Real.sin_sq_add_cos_sq φ]
    rw [hsin2]
    field_simp [h1mc.ne', Real.pi_ne_zero]
    ring
  rw [setLIntegral_congr_fun measurableSet_Ioo hinner_eq]
  have hphi_cont : Continuous (fun φ : ℝ =>
      (1 / (2 * Real.pi ^ 2)) * (1 + Real.cos φ) *
        ((1 / 2 : ℝ) * ∫ u in (-1 : ℝ)..1,
          g (clampI (t.val * Real.cos φ - Real.sqrt (1 - t.val ^ 2) * Real.sin φ * u)))) := by
    refine (continuous_const.mul (continuous_const.add Real.continuous_cos)).mul (continuous_const.mul ?_)
    have hjoint : Continuous (fun p : ℝ × ℝ =>
        g (clampI (t.val * Real.cos p.1 - Real.sqrt (1 - t.val ^ 2) * Real.sin p.1 * p.2))) :=
      g.continuous.comp (continuous_clampI.comp
        ((continuous_const.mul (Real.continuous_cos.comp continuous_fst)).sub
          ((continuous_const.mul (Real.continuous_sin.comp continuous_fst)).mul continuous_snd)))
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hjoint (-1) 1
  have hphi_int : IntegrableOn (fun φ : ℝ =>
      (1 / (2 * Real.pi ^ 2)) * (1 + Real.cos φ) *
        ((1 / 2 : ℝ) * ∫ u in (-1 : ℝ)..1,
          g (clampI (t.val * Real.cos φ - Real.sqrt (1 - t.val ^ 2) * Real.sin φ * u))))
      (Set.Ioo 0 Real.pi) volume :=
    hphi_cont.continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have hphi_nn : 0 ≤ᵐ[volume.restrict (Set.Ioo 0 Real.pi)] fun φ : ℝ =>
      (1 / (2 * Real.pi ^ 2)) * (1 + Real.cos φ) *
        ((1 / 2 : ℝ) * ∫ u in (-1 : ℝ)..1,
          g (clampI (t.val * Real.cos φ - Real.sqrt (1 - t.val ^ 2) * Real.sin φ * u))) := by
    filter_upwards with φ
    have h1c : 0 ≤ 1 + Real.cos φ := by linarith [Real.neg_one_le_cos φ]
    have hin : 0 ≤ ∫ u in (-1 : ℝ)..1,
        g (clampI (t.val * Real.cos φ - Real.sqrt (1 - t.val ^ 2) * Real.sin φ * u)) :=
      intervalIntegral.integral_nonneg (by norm_num) fun u _ => hg _
    positivity
  rw [← ofReal_integral_eq_lintegral_ofReal hphi_int hphi_nn,
      setIntegral_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le Real.pi_pos.le,
      ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  unfold Kzonal
  have hrearr : (fun φ : ℝ => (1 / (2 * Real.pi ^ 2)) * (1 + Real.cos φ) *
      ((1 / 2 : ℝ) * ∫ u in (-1 : ℝ)..1,
        g (clampI (t.val * Real.cos φ - Real.sqrt (1 - t.val ^ 2) * Real.sin φ * u)))) =
      fun φ => (1 / (2 * Real.pi ^ 2)) * ((1 + Real.cos φ) *
        ((1 / 2 : ℝ) * ∫ u in (-1 : ℝ)..1,
          g (clampI (t.val * Real.cos φ - Real.sqrt (1 - t.val ^ 2) * Real.sin φ * u)))) := by
    funext φ; ring
  rw [hrearr, intervalIntegral.integral_const_mul, ← mul_assoc]
  congr 1
  field_simp [Real.pi_ne_zero]

lemma Kzonal_eq_sphere (g : Field) (t : I) :
    Kzonal g t = ∫ s : Y4, g (clampI (s 3)) / (2 * Real.pi ^ 2 * ‖pOfI t - s‖ ^ 2) ∂μS3 := by
  have hnonneg : ∀ f : Field, (∀ x : I, 0 ≤ f x) →
      Integrable (fun s : Y4 => f (clampI (s 3)) / (2 * Real.pi ^ 2 * ‖pOfI t - s‖ ^ 2)) μS3 ∧
      Kzonal f t = ∫ s : Y4, f (clampI (s 3)) / (2 * Real.pi ^ 2 * ‖pOfI t - s‖ ^ 2) ∂μS3 := by
    intro f hf
    have hlint := Kzonal_lintegral_eq f hf t
    have hm : Measurable (fun s : Y4 => f (clampI (s 3)) / (2 * Real.pi ^ 2 * ‖pOfI t - s‖ ^ 2)) :=
      (f.continuous.comp (continuous_clampI.comp (EuclideanSpace.proj (3 : Fin 4)).continuous)).measurable.div
        (measurable_const.mul ((continuous_const.sub continuous_id).norm.pow 2).measurable)
    have hnn : ∀ s : Y4, 0 ≤ f (clampI (s 3)) / (2 * Real.pi ^ 2 * ‖pOfI t - s‖ ^ 2) := fun s =>
      div_nonneg (hf _) (by positivity)
    have hint : Integrable (fun s : Y4 => f (clampI (s 3)) / (2 * Real.pi ^ 2 * ‖pOfI t - s‖ ^ 2)) μS3 := by
      refine ⟨hm.aestronglyMeasurable, ?_⟩
      unfold HasFiniteIntegral
      have heq : (fun s : Y4 => ‖f (clampI (s 3)) / (2 * Real.pi ^ 2 * ‖pOfI t - s‖ ^ 2)‖ₑ) =
          fun s => ENNReal.ofReal (f (clampI (s 3)) / (2 * Real.pi ^ 2 * ‖pOfI t - s‖ ^ 2)) := by
        funext s; rw [Real.enorm_eq_ofReal (hnn s)]
      rw [heq, ← hlint]
      exact ENNReal.ofReal_lt_top
    refine ⟨hint, ?_⟩
    have hKnn : 0 ≤ Kzonal f t := by
      unfold Kzonal
      refine mul_nonneg (by positivity) (intervalIntegral.integral_nonneg Real.pi_pos.le fun φ _ => ?_)
      have h1c : 0 ≤ 1 + Real.cos φ := by linarith [Real.neg_one_le_cos φ]
      have hin : 0 ≤ ∫ u in (-1 : ℝ)..1,
          f (clampI (t.val * Real.cos φ - Real.sqrt (1 - t.val ^ 2) * Real.sin φ * u)) :=
        intervalIntegral.integral_nonneg (by norm_num) fun u _ => hf _
      positivity
    have hof : ENNReal.ofReal (Kzonal f t) =
        ENNReal.ofReal (∫ s : Y4, f (clampI (s 3)) / (2 * Real.pi ^ 2 * ‖pOfI t - s‖ ^ 2) ∂μS3) := by
      rw [hlint, ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnn)]
    exact (ENNReal.ofReal_eq_ofReal_iff hKnn (integral_nonneg hnn)).mp hof
  let gpos : Field := ⟨fun x => max (g x) 0, g.continuous.max continuous_const⟩
  let gneg : Field := ⟨fun x => max (-g x) 0, g.continuous.neg.max continuous_const⟩
  have hsplit : g = gpos - gneg := by
    ext x; change g x = max (g x) 0 - max (-g x) 0
    rcases le_total 0 (g x) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  have h1 := hnonneg gpos (fun x => le_max_right _ _)
  have h2 := hnonneg gneg (fun x => le_max_right _ _)
  have hKsplit : Kzonal g t = Kzonal gpos t - Kzonal gneg t := by
    have := map_sub KzonalCLM gpos gneg
    have hev := congr_arg (fun f : Field => f t) this
    rw [← hsplit] at hev
    exact hev
  rw [hKsplit, h1.2, h2.2, ← integral_sub h1.1 h2.1]
  congr 1; ext s
  have hgs : g (clampI (s 3)) = gpos (clampI (s 3)) - gneg (clampI (s 3)) := by
    have := congr_arg (fun f : Field => f (clampI (s 3))) hsplit
    exact this
  rw [hgs, sub_div]

lemma Kzonal_L4_bound :
    ∃ C4 : ℝ, 0 < C4 ∧ ∀ (g : Field) (t : I),
      |Kzonal g t| ≤ C4 * (∫ x : I, |g x| ^ 4 ∂μI) ^ ((1 : ℝ) / 4) := by
  -- Kernel L^(4/3) constant: bound (sin φ)^2 * (1 - cos φ)^(-4/3) on (0, π)
  have hkern_fin : ∀ t : I,
      ∫⁻ s : Y4, (ENNReal.ofReal (1 / (2 * Real.pi ^ 2 * ‖pOfI t - s‖ ^ 2))) ^ ((4 : ℝ) / 3) ∂μS3 ≤
        ENNReal.ofReal (48 * Real.pi ^ ((1 : ℝ) / 3)) := by
    intro t
    have ht1 : 0 ≤ 1 - t.val ^ 2 := by nlinarith [t.property.1, t.property.2]
    have hcs : t.val ^ 2 + Real.sqrt (1 - t.val ^ 2) ^ 2 = 1 := by rw [Real.sq_sqrt ht1]; ring
    let R := rot03 t.val (Real.sqrt (1 - t.val ^ 2)) hcs
    have hmp := rot03_measurePreserving_μS3 _ _ hcs
    let e3 : Y4 := WithLp.toLp 2 ![0, 0, 0, 1]
    have hRe3 : R e3 = pOfI t := by ext i; fin_cases i <;> simp [R, rot03_apply, e3, pOfI]
    rw [← hmp.lintegral_comp_emb R.toHomeomorph.toMeasurableEquiv.measurableEmbedding]
    have hae : (fun s : Y4 => (ENNReal.ofReal (1 / (2 * Real.pi ^ 2 * ‖pOfI t - R s‖ ^ 2))) ^ ((4 : ℝ) / 3)) =ᵐ[μS3]
        fun s : Y4 => ENNReal.ofReal ((1 / (4 * Real.pi ^ 2 * (1 - s 3))) ^ ((4 : ℝ) / 3)) := by
      filter_upwards [μS3_ae_sphere] with s hs
      have hns : ‖s‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hs
      have hns2 : s 0 ^ 2 + s 1 ^ 2 + s 2 ^ 2 + s 3 ^ 2 = 1 := by rw [← norm_sq_Y4, hns, one_pow]
      have h1ms : 0 ≤ 1 - s 3 := by nlinarith [sq_nonneg (s 0), sq_nonneg (s 1), sq_nonneg (s 2), sq_nonneg (s 3 - 1)]
      have hdist : ‖pOfI t - R s‖ ^ 2 = 2 * (1 - s 3) := by
        rw [← hRe3, ← map_sub, R.norm_map, norm_sq_Y4]
        simp only [PiLp.sub_apply, e3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        linarith
      rw [hdist, ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
      congr 2; ring
    rw [lintegral_congr_ae hae]
    let H : ℝ × ℝ → ℝ≥0∞ := fun p => ENNReal.ofReal ((1 / (4 * Real.pi ^ 2 * (1 - p.1))) ^ ((4 : ℝ) / 3))
    have hH : Measurable H :=
      ENNReal.measurable_ofReal.comp
        ((measurable_const.div (measurable_const.mul (continuous_const.sub continuous_fst).measurable)).pow_const _)
    change ∫⁻ s : Y4, H (s 3, s 0) ∂μS3 ≤ _
    rw [lintegral_μS3_marginal hH]
    have hphi_bound : ∀ φ ∈ Set.Ioo (0 : ℝ) Real.pi,
        ENNReal.ofReal (Real.sin φ ^ 2) * ∫⁻ u in Set.Ioo (-1 : ℝ) 1, H (Real.cos φ, Real.sin φ * u) ∂volume ≤
          ENNReal.ofReal (8 / Real.pi ^ 2 * φ ^ (-(2 : ℝ) / 3)) := by
      intro φ hφ
      have hsin_half_pos : 0 < Real.sin (φ / 2) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith [hφ.1]) (by linarith [hφ.2, Real.pi_pos])
      have h1mc : 1 - Real.cos φ = 2 * Real.sin (φ / 2) ^ 2 := by
        have h := Real.cos_two_mul (φ / 2)
        have h2 : 2 * (φ / 2) = φ := by ring
        rw [h2] at h
        linarith [Real.sin_sq_add_cos_sq (φ / 2)]
      have hsin_eq : Real.sin φ = 2 * Real.sin (φ / 2) * Real.cos (φ / 2) := by
        have h := Real.sin_two_mul (φ / 2)
        have h2 : 2 * (φ / 2) = φ := by ring
        rw [h2] at h; exact h
      have hsin_lb : φ / Real.pi ≤ Real.sin (φ / 2) := by
        have h := Real.mul_le_sin (by linarith [hφ.1] : 0 ≤ φ / 2) (by linarith [hφ.2] : φ / 2 ≤ Real.pi / 2)
        linarith [show 2 / Real.pi * (φ / 2) = φ / Real.pi by field_simp [Real.pi_ne_zero]]
      have hu_const : ∫⁻ u in Set.Ioo (-1 : ℝ) 1, H (Real.cos φ, Real.sin φ * u) ∂volume =
          ENNReal.ofReal 2 * ENNReal.ofReal ((1 / (4 * Real.pi ^ 2 * (1 - Real.cos φ))) ^ ((4 : ℝ) / 3)) := by
        dsimp only [H]
        rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo]
        norm_num; rw [mul_comm]
      rw [hu_const, ← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hsin2_le : Real.sin φ ^ 2 ≤ 4 * Real.sin (φ / 2) ^ 2 := by
        rw [hsin_eq]
        have hc2 : Real.cos (φ / 2) ^ 2 ≤ 1 := by nlinarith [Real.cos_le_one (φ / 2), Real.neg_one_le_cos (φ / 2)]
        nlinarith [sq_nonneg (Real.sin (φ / 2))]
      have hφ0 : 0 < φ := hφ.1
      have hden_ge : 4 * Real.pi ^ 2 * (1 - Real.cos φ) ≥ 8 * φ ^ 2 := by
        rw [h1mc]
        have hsq_lb : (φ / Real.pi) ^ 2 ≤ Real.sin (φ / 2) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hsin_lb 2
        have h1 : 4 * Real.pi ^ 2 * (2 * (φ / Real.pi) ^ 2) = 8 * φ ^ 2 := by
          field_simp [Real.pi_ne_zero]; ring
        nlinarith [Real.pi_pos]
      have hterm1 : Real.sin φ ^ 2 * 2 * (1 / (4 * Real.pi ^ 2 * (1 - Real.cos φ))) ^ ((4 : ℝ) / 3) ≤
          8 * Real.sin (φ / 2) ^ 2 * (1 / (8 * Real.pi ^ 2 * Real.sin (φ / 2) ^ 2)) ^ ((4 : ℝ) / 3) := by
        rw [h1mc]
        have heq : 4 * Real.pi ^ 2 * (2 * Real.sin (φ / 2) ^ 2) = 8 * Real.pi ^ 2 * Real.sin (φ / 2) ^ 2 := by ring
        rw [heq]
        have hr_nn : 0 ≤ (1 / (8 * Real.pi ^ 2 * Real.sin (φ / 2) ^ 2)) ^ ((4 : ℝ) / 3) := by positivity
        nlinarith
      have h8 : (1 / (8 * Real.pi ^ 2 * Real.sin (φ / 2) ^ 2)) ^ ((4 : ℝ) / 3) =
          (1 / 8 : ℝ) ^ ((4 : ℝ) / 3) * (Real.pi ^ 2) ^ (-(4 : ℝ) / 3) * (Real.sin (φ / 2) ^ 2) ^ (-(4 : ℝ) / 3) := by
        rw [one_div, mul_inv, mul_inv, Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow (by positivity) (by positivity),
            Real.inv_rpow (by positivity), Real.inv_rpow (by positivity), Real.inv_rpow (by positivity),
            ← Real.rpow_neg (by positivity : (0 : ℝ) ≤ Real.pi ^ 2),
            ← Real.rpow_neg (by positivity : (0 : ℝ) ≤ Real.sin (φ / 2) ^ 2),
            ← Real.inv_rpow (by positivity : (0 : ℝ) ≤ 8)]
        simp only [one_div, neg_div]
      have h8_le : (1 / 8 : ℝ) ^ ((4 : ℝ) / 3) ≤ 1 :=
        Real.rpow_le_one (by norm_num) (by norm_num) (by norm_num)
      have hsin_comb : Real.sin (φ / 2) ^ 2 * (Real.sin (φ / 2) ^ 2) ^ (-(4 : ℝ) / 3) =
          Real.sin (φ / 2) ^ (-(2 : ℝ) / 3) := by
        have hs2 : Real.sin (φ / 2) ^ 2 = Real.sin (φ / 2) ^ (2 : ℝ) := (Real.rpow_two _).symm
        rw [hs2, ← Real.rpow_mul hsin_half_pos.le, ← Real.rpow_add hsin_half_pos]
        congr 1; norm_num
      have hpi_comb : (Real.pi ^ 2) ^ (-(4 : ℝ) / 3) = Real.pi ^ (-(8 : ℝ) / 3) := by
        have hp2 : Real.pi ^ 2 = Real.pi ^ (2 : ℝ) := (Real.rpow_two _).symm
        rw [hp2, ← Real.rpow_mul Real.pi_pos.le]; congr 1; norm_num
      have hsin_phi : Real.sin (φ / 2) ^ (-(2 : ℝ) / 3) ≤ (φ / Real.pi) ^ (-(2 : ℝ) / 3) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hsin_lb (by norm_num)
      have hdiv_rpow : (φ / Real.pi) ^ (-(2 : ℝ) / 3) = φ ^ (-(2 : ℝ) / 3) * Real.pi ^ ((2 : ℝ) / 3) := by
        rw [Real.div_rpow hφ0.le Real.pi_pos.le, div_eq_mul_inv, ← Real.rpow_neg Real.pi_pos.le]
        congr 2; ring
      have hpi_prod : Real.pi ^ (-(8 : ℝ) / 3) * Real.pi ^ ((2 : ℝ) / 3) = 1 / Real.pi ^ 2 := by
        rw [← Real.rpow_add Real.pi_pos]
        have hexp : -(8 : ℝ) / 3 + 2 / 3 = -2 := by norm_num
        rw [hexp, Real.rpow_neg Real.pi_pos.le, Real.rpow_two, one_div]
      calc Real.sin φ ^ 2 * 2 * (1 / (4 * Real.pi ^ 2 * (1 - Real.cos φ))) ^ ((4 : ℝ) / 3)
          ≤ 8 * Real.sin (φ / 2) ^ 2 * (1 / (8 * Real.pi ^ 2 * Real.sin (φ / 2) ^ 2)) ^ ((4 : ℝ) / 3) := hterm1
        _ = 8 * (1 / 8 : ℝ) ^ ((4 : ℝ) / 3) * Real.pi ^ (-(8 : ℝ) / 3) * Real.sin (φ / 2) ^ (-(2 : ℝ) / 3) := by
            rw [h8, hpi_comb]
            have h1 : 8 * Real.sin (φ / 2) ^ 2 *
                ((1 / 8 : ℝ) ^ ((4 : ℝ) / 3) * Real.pi ^ (-(8 : ℝ) / 3) * (Real.sin (φ / 2) ^ 2) ^ (-(4 : ℝ) / 3)) =
                8 * (1 / 8 : ℝ) ^ ((4 : ℝ) / 3) * Real.pi ^ (-(8 : ℝ) / 3) *
                  (Real.sin (φ / 2) ^ 2 * (Real.sin (φ / 2) ^ 2) ^ (-(4 : ℝ) / 3)) := by ring
            rw [h1, hsin_comb]
        _ ≤ 8 * 1 * Real.pi ^ (-(8 : ℝ) / 3) * (φ ^ (-(2 : ℝ) / 3) * Real.pi ^ ((2 : ℝ) / 3)) := by
            have hstep1 : 8 * (1 / 8 : ℝ) ^ ((4 : ℝ) / 3) ≤ 8 * 1 := by linarith
            have hstep2 : Real.sin (φ / 2) ^ (-(2 : ℝ) / 3) ≤ φ ^ (-(2 : ℝ) / 3) * Real.pi ^ ((2 : ℝ) / 3) := by
              rwa [← hdiv_rpow]
            exact mul_le_mul (mul_le_mul_of_nonneg_right hstep1 (by positivity)) hstep2 (by positivity) (by positivity)
        _ = 8 / Real.pi ^ 2 * φ ^ (-(2 : ℝ) / 3) := by
            have hrearr : 8 * 1 * Real.pi ^ (-(8 : ℝ) / 3) * (φ ^ (-(2 : ℝ) / 3) * Real.pi ^ ((2 : ℝ) / 3)) =
                8 * (Real.pi ^ (-(8 : ℝ) / 3) * Real.pi ^ ((2 : ℝ) / 3)) * φ ^ (-(2 : ℝ) / 3) := by ring
            rw [hrearr, hpi_prod]; ring
    have hint_le : ∫⁻ φ in Set.Ioo (0 : ℝ) Real.pi,
          ENNReal.ofReal (Real.sin φ ^ 2) * ∫⁻ u in Set.Ioo (-1 : ℝ) 1, H (Real.cos φ, Real.sin φ * u) ∂volume ∂volume ≤
        ∫⁻ φ in Set.Ioo (0 : ℝ) Real.pi, ENNReal.ofReal (8 / Real.pi ^ 2 * φ ^ (-(2 : ℝ) / 3)) ∂volume :=
      setLIntegral_mono_ae' measurableSet_Ioo (ae_of_all _ hphi_bound)
    have hrpow_int : IntegrableOn (fun φ : ℝ => φ ^ (-(2 : ℝ) / 3)) (Set.Ioo 0 Real.pi) volume := by
      have h := intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := Real.pi) (r := -(2 : ℝ) / 3) (by norm_num)
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le Real.pi_pos.le] at h
      exact h
    have hrpow_val : ∫⁻ φ in Set.Ioo (0 : ℝ) Real.pi, ENNReal.ofReal (8 / Real.pi ^ 2 * φ ^ (-(2 : ℝ) / 3)) ∂volume =
        ENNReal.ofReal (24 / Real.pi ^ 2 * Real.pi ^ ((1 : ℝ) / 3)) := by
      rw [← ofReal_integral_eq_lintegral_ofReal (hrpow_int.const_mul _)
        (ae_restrict_of_forall_mem measurableSet_Ioo fun φ hφ => by have := hφ.1; positivity),
        setIntegral_congr_set Ioo_ae_eq_Ioc,
        ← intervalIntegral.integral_of_le Real.pi_pos.le,
        intervalIntegral.integral_const_mul,
        integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(2 : ℝ) / 3))]
      have h0 : (0 : ℝ) ^ (-(2 : ℝ) / 3 + 1) = 0 := Real.zero_rpow (by norm_num)
      rw [h0, sub_zero]
      have hexp : -(2 : ℝ) / 3 + 1 = 1 / 3 := by norm_num
      rw [hexp]
      congr 1; ring
    calc ENNReal.ofReal (2 * Real.pi) *
          ∫⁻ φ in Set.Ioo (0 : ℝ) Real.pi,
            ENNReal.ofReal (Real.sin φ ^ 2) * ∫⁻ u in Set.Ioo (-1 : ℝ) 1, H (Real.cos φ, Real.sin φ * u) ∂volume ∂volume
        ≤ ENNReal.ofReal (2 * Real.pi) * ENNReal.ofReal (24 / Real.pi ^ 2 * Real.pi ^ ((1 : ℝ) / 3)) := by
          rw [← hrpow_val]; gcongr
      _ = ENNReal.ofReal (48 / Real.pi * Real.pi ^ ((1 : ℝ) / 3)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1; field_simp [Real.pi_ne_zero]; ring
      _ ≤ ENNReal.ofReal (48 * Real.pi ^ ((1 : ℝ) / 3)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hpi1 : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
          have hinv : 1 / Real.pi ≤ 1 := div_le_one_of_le₀ hpi1 Real.pi_pos.le
          have h1 : 48 / Real.pi * Real.pi ^ ((1 : ℝ) / 3) = (1 / Real.pi) * (48 * Real.pi ^ ((1 : ℝ) / 3)) := by ring
          rw [h1]
          nlinarith [show 0 ≤ 48 * Real.pi ^ ((1 : ℝ) / 3) by positivity]
  -- L^4 norm on S^3 equals 2 π^2 times L^4 norm on (I, μI)
  have hg4_eq : ∀ g : Field,
      ∫⁻ s : Y4, (ENNReal.ofReal |g (clampI (s 3))|) ^ (4 : ℝ) ∂μS3 =
        ENNReal.ofReal (2 * Real.pi ^ 2 * ∫ x : I, |g x| ^ 4 ∂μI) := by
    intro g
    have hpow : (fun s : Y4 => (ENNReal.ofReal |g (clampI (s 3))|) ^ (4 : ℝ)) =
        fun s => ENNReal.ofReal (|g (clampI (s 3))| ^ 4) := by
      funext s
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
          ENNReal.ofReal_pow (abs_nonneg _)]
    rw [hpow]
    let H4 : ℝ × ℝ → ℝ≥0∞ := fun p => ENNReal.ofReal (|g (clampI p.1)| ^ 4)
    have hH4 : Measurable H4 :=
      ENNReal.measurable_ofReal.comp
        (((g.continuous.comp (continuous_clampI.comp continuous_fst)).abs.pow 4).measurable)
    change ∫⁻ s : Y4, H4 (s 3, s 0) ∂μS3 = _
    rw [lintegral_μS3_marginal hH4]
    have hcongr : ∀ φ ∈ Set.Ioo (0 : ℝ) Real.pi,
        ENNReal.ofReal (Real.sin φ ^ 2) * ∫⁻ u in Set.Ioo (-1 : ℝ) 1, H4 (Real.cos φ, Real.sin φ * u) ∂volume =
          ENNReal.ofReal (2 * |g (clampI (Real.cos φ))| ^ 4 * Real.sin φ ^ 2) := by
      intro φ _
      dsimp only [H4]
      rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo]
      have h2 : ENNReal.ofReal (1 - (-1 : ℝ)) = ENNReal.ofReal 2 := by norm_num
      rw [h2, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (sq_nonneg _)]
      congr 1; ring
    rw [setLIntegral_congr_fun measurableSet_Ioo hcongr]
    have hcont : Continuous (fun φ : ℝ => 2 * |g (clampI (Real.cos φ))| ^ 4 * Real.sin φ ^ 2) :=
      (continuous_const.mul ((g.continuous.comp (continuous_clampI.comp Real.continuous_cos)).abs.pow 4)).mul
        (Real.continuous_sin.pow 2)
    rw [← ofReal_integral_eq_lintegral_ofReal
        (hcont.continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)
        (ae_of_all _ fun φ => by positivity),
        setIntegral_congr_set Ioo_ae_eq_Ioc,
        ← intervalIntegral.integral_of_le Real.pi_pos.le,
        ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    let g4ext : ℝ → ℝ := fun x => |g (clampI x)| ^ 4
    have hg4_cont : ContinuousOn g4ext I :=
      ((g.continuous.comp continuous_clampI).abs.pow 4).continuousOn
    have htrig := integral_μI_eq_trig hg4_cont
    have hμ_eq : ∫ x : I, g4ext x.val ∂μI = ∫ x : I, |g x| ^ 4 ∂μI := by
      congr 1; ext x; dsimp only [g4ext]
      have hx : clampI x.val = x := Subtype.ext (clampI_of_mem x.property)
      rw [hx]
    rw [← hμ_eq, htrig]
    have hmul : (fun φ : ℝ => 2 * |g (clampI (Real.cos φ))| ^ 4 * Real.sin φ ^ 2) =
        fun φ => 2 * (g4ext (Real.cos φ) * Real.sin φ ^ 2) := by funext φ; dsimp only [g4ext]; ring
    rw [hmul, intervalIntegral.integral_const_mul]
    field_simp [Real.pi_ne_zero]
  -- Combine via Hölder (4/3, 4)
  let C4 : ℝ := (48 * Real.pi ^ ((1 : ℝ) / 3)) ^ ((3 : ℝ) / 4) * (2 * Real.pi ^ 2) ^ ((1 : ℝ) / 4)
  refine ⟨C4, by positivity, fun g t => ?_⟩
  let gabs : Field := ⟨fun x => |g x|, g.continuous.abs⟩
  have habs_le : |Kzonal g t| ≤ Kzonal gabs t := by
    rw [Kzonal_eq_sphere g t, Kzonal_eq_sphere gabs t]
    refine (abs_integral_le_integral_abs).trans ?_
    refine le_of_eq (integral_congr_ae (ae_of_all _ fun s => ?_))
    dsimp only
    rw [abs_div, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi ^ 2 * ‖pOfI t - s‖ ^ 2)]
    rfl
  have hKnn : 0 ≤ Kzonal gabs t := by
    have := abs_nonneg (Kzonal g t); linarith
  have hlint := Kzonal_lintegral_eq gabs (fun x => abs_nonneg _) t
  have hpq : Real.HolderConjugate ((4 : ℝ) / 3) 4 := by
    constructor <;> norm_num
  have hkern_m : AEMeasurable (fun s : Y4 => ENNReal.ofReal (1 / (2 * Real.pi ^ 2 * ‖pOfI t - s‖ ^ 2))) μS3 :=
    (ENNReal.measurable_ofReal.comp
      (measurable_const.div (measurable_const.mul ((continuous_const.sub continuous_id).norm.pow 2).measurable))).aemeasurable
  have hg_m : AEMeasurable (fun s : Y4 => ENNReal.ofReal |g (clampI (s 3))|) μS3 :=
    (ENNReal.measurable_ofReal.comp
      (g.continuous.comp (continuous_clampI.comp (EuclideanSpace.proj (3 : Fin 4)).continuous)).abs.measurable).aemeasurable
  have hprod : (fun s : Y4 => ENNReal.ofReal (gabs (clampI (s 3)) / (2 * Real.pi ^ 2 * ‖pOfI t - s‖ ^ 2))) =
      fun s => ENNReal.ofReal (1 / (2 * Real.pi ^ 2 * ‖pOfI t - s‖ ^ 2)) * ENNReal.ofReal |g (clampI (s 3))| := by
    funext s
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1; simp [gabs, div_eq_inv_mul, mul_comm]
  have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq μS3 hpq hkern_m hg_m
  simp only [Pi.mul_apply] at hhold
  rw [← hprod, ← hlint] at hhold
  have h1_le : (∫⁻ s : Y4, (ENNReal.ofReal (1 / (2 * Real.pi ^ 2 * ‖pOfI t - s‖ ^ 2))) ^ ((4 : ℝ) / 3) ∂μS3) ^ (1 / ((4 : ℝ) / 3)) ≤
      (ENNReal.ofReal (48 * Real.pi ^ ((1 : ℝ) / 3))) ^ ((3 : ℝ) / 4) := by
    have hexp : 1 / ((4 : ℝ) / 3) = (3 : ℝ) / 4 := by norm_num
    rw [hexp]
    exact ENNReal.rpow_le_rpow (hkern_fin t) (by norm_num)
  rw [hg4_eq g] at hhold
  have hstep : ENNReal.ofReal (Kzonal gabs t) ≤
      ENNReal.ofReal (C4 * (∫ x : I, |g x| ^ 4 ∂μI) ^ ((1 : ℝ) / 4)) := by
    have hnn_int : 0 ≤ ∫ x : I, |g x| ^ 4 ∂μI := integral_nonneg fun _ => by positivity
    calc ENNReal.ofReal (Kzonal gabs t)
        ≤ (ENNReal.ofReal (48 * Real.pi ^ ((1 : ℝ) / 3))) ^ ((3 : ℝ) / 4) *
            (ENNReal.ofReal (2 * Real.pi ^ 2 * ∫ x : I, |g x| ^ 4 ∂μI)) ^ ((1 : ℝ) / 4) := by
          refine hhold.trans ?_; gcongr
      _ = ENNReal.ofReal ((48 * Real.pi ^ ((1 : ℝ) / 3)) ^ ((3 : ℝ) / 4)) *
            ENNReal.ofReal ((2 * Real.pi ^ 2 * ∫ x : I, |g x| ^ 4 ∂μI) ^ ((1 : ℝ) / 4)) := by
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
              ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
      _ = ENNReal.ofReal (C4 * (∫ x : I, |g x| ^ 4 ∂μI) ^ ((1 : ℝ) / 4)) := by
          rw [← ENNReal.ofReal_mul (by positivity), Real.mul_rpow (by positivity) hnn_int]
          dsimp only [C4]; congr 1; ring
  have hK_le : Kzonal gabs t ≤ C4 * (∫ x : I, |g x| ^ 4 ∂μI) ^ ((1 : ℝ) / 4) :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hstep
  exact habs_le.trans hK_le

end SphereKzonal

end

end TfcRoute251
