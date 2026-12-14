import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.Divisors
import Conjectures.Goldbach.HeathBrown1979RiemannZetaFourthMomentPowerSaving.SymmetricAFE
import Conjectures.Goldbach.Ingham1926FourthMomentRiemannZeta.DirichletSeriesOperations
import Conjectures.Goldbach.Ingham1926FourthMomentRiemannZeta.RiemannZetaFunctionalEquation

namespace HeathBrown1979

open Complex Real MeasureTheory Set Filter ArithmeticFunction
open scoped Topology ArithmeticFunction.zeta ArithmeticFunction.Moebius ArithmeticFunction.sigma
open AnalyticNumberTheory.RiemannZeta
open AnalyticNumberTheory.DirichletSeries
open AnalyticNumberTheory.AnalyticTools.Summation

noncomputable section
/-! ### 1. Dirichlet series of `d(n)^2`: `L(d^2, s) = ζ(s)^4 / ζ(2s)` -/

private lemma absMoebiusAF_mul_zeta_cube (n : ℕ) :
    (((absMoebiusAF * (ζ : ArithmeticFunction ℕ)) * (ζ : ArithmeticFunction ℕ)) *
      (ζ : ArithmeticFunction ℕ)) n = n.divisors.card ^ 2 := by
  let Z : ArithmeticFunction ℕ := ζ
  let D : ArithmeticFunction ℕ := σ 0
  have hZ : Z.IsMultiplicative := isMultiplicative_zeta
  have hD : D.IsMultiplicative := isMultiplicative_sigma
  have hL : (((absMoebiusAF * Z) * Z) * Z).IsMultiplicative :=
    ((isMultiplicative_absMoebiusAF.mul hZ).mul hZ).mul hZ
  have hR : (D.pmul D).IsMultiplicative := hD.pmul hD
  have hid : (((absMoebiusAF * Z) * Z) * Z) = D.pmul D := by
    apply (IsMultiplicative.eq_iff_eq_on_prime_powers _ hL _ hR).mpr
    intro p i hp
    have hstep (f : ArithmeticFunction ℕ) (j : ℕ) :
        (f * Z) (p ^ (j + 1)) = (f * Z) (p ^ j) + f (p ^ (j + 1)) := by
      have h1 : (f * Z) (p ^ (j + 1)) = ∑ d ∈ (p ^ (j + 1)).divisors, f d :=
        ArithmeticFunction.mul_zeta_apply (f := f) (x := p ^ (j + 1))
      have h2 : (f * Z) (p ^ j) = ∑ d ∈ (p ^ j).divisors, f d :=
        ArithmeticFunction.mul_zeta_apply (f := f) (x := p ^ j)
      rw [h1, h2, Nat.sum_divisors_prime_pow hp, Nat.sum_divisors_prime_pow hp, Finset.sum_range_succ]
    have h1 : (absMoebiusAF * Z) 1 = 1 := by
      simp [Z, absMoebiusAF_apply]
    have h2 (j : ℕ) : (absMoebiusAF * Z) (p ^ (j + 1)) = 2 := by
      induction j with
      | zero =>
        rw [hstep, pow_zero, h1, pow_one]
        simp [absMoebiusAF_apply, hp.squarefree]
      | succ j ih =>
        rw [hstep, ih]
        have hnsq : ¬ Squarefree (p ^ (j + 1 + 1)) := by
          rw [Nat.squarefree_pow_iff hp.ne_one (by omega)]
          omega
        simp [absMoebiusAF_apply, hnsq]
    have h3 (j : ℕ) : ((absMoebiusAF * Z) * Z) (p ^ j) = 2 * j + 1 := by
      induction j with
      | zero => simp [Z, absMoebiusAF_apply]
      | succ j ih => rw [hstep, ih, h2]; ring
    have h4 (j : ℕ) : (((absMoebiusAF * Z) * Z) * Z) (p ^ j) = (j + 1) ^ 2 := by
      induction j with
      | zero => simp [Z, absMoebiusAF_apply]
      | succ j ih => rw [hstep, ih, h3]; ring
    rw [h4]
    simp [D, pmul_apply, sigma_zero_apply_prime_pow hp, sq]
  have hh : (((absMoebiusAF * Z) * Z) * Z) n = (D.pmul D) n := DFunLike.congr_fun hid n
  simpa only [Z, D, pmul_apply, sigma_zero_apply, sq] using hh

lemma LSeriesSummable_divisors_sq {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n : ℕ => ((n.divisors.card : ℂ) ^ 2)) s := by
  have hZ : LSeriesSummable (fun n : ℕ => (((ζ : ArithmeticFunction ℕ) n : ℕ) : ℂ)) s := by
    simpa [ArithmeticFunction.natCoe_apply] using
      (ArithmeticFunction.LSeriesSummable_zeta_iff (s := s)).mpr hs
  have hA : LSeriesSummable (fun n : ℕ => (absMoebiusAF n : ℂ)) s := by
    refine hZ.norm.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) |> fun h =>
      Summable.of_norm h
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp only [LSeries.term_of_ne_zero hn, norm_div, absMoebiusAF_apply,
        ArithmeticFunction.zeta_apply, hn, ↓reduceIte, Nat.cast_one, norm_one]
      split_ifs <;> simp
  have h1 : LSeriesSummable (fun n : ℕ => (((absMoebiusAF * (ζ : ArithmeticFunction ℕ)) n : ℕ) : ℂ)) s := by
    simpa [ArithmeticFunction.natCoe_mul, ArithmeticFunction.natCoe_apply] using
      ArithmeticFunction.LSeriesSummable_mul (f := (absMoebiusAF : ArithmeticFunction ℂ))
        (g := (ζ : ArithmeticFunction ℂ))
        (by simpa [ArithmeticFunction.natCoe_apply] using hA)
        (by simpa [ArithmeticFunction.natCoe_apply] using hZ)
  have h2 : LSeriesSummable (fun n : ℕ =>
      ((((absMoebiusAF * (ζ : ArithmeticFunction ℕ)) * (ζ : ArithmeticFunction ℕ)) n : ℕ) : ℂ)) s := by
    simpa [ArithmeticFunction.natCoe_mul, ArithmeticFunction.natCoe_apply] using
      ArithmeticFunction.LSeriesSummable_mul
        (f := ((absMoebiusAF * (ζ : ArithmeticFunction ℕ) : ArithmeticFunction ℕ) : ArithmeticFunction ℂ))
        (g := (ζ : ArithmeticFunction ℂ))
        (by simpa [ArithmeticFunction.natCoe_apply] using h1)
        (by simpa [ArithmeticFunction.natCoe_apply] using hZ)
  have h3 : LSeriesSummable (fun n : ℕ =>
      (((((absMoebiusAF * (ζ : ArithmeticFunction ℕ)) * (ζ : ArithmeticFunction ℕ)) *
        (ζ : ArithmeticFunction ℕ)) n : ℕ) : ℂ)) s := by
    simpa [ArithmeticFunction.natCoe_mul, ArithmeticFunction.natCoe_apply] using
      ArithmeticFunction.LSeriesSummable_mul
        (f := (((absMoebiusAF * (ζ : ArithmeticFunction ℕ)) *
          (ζ : ArithmeticFunction ℕ) : ArithmeticFunction ℕ) : ArithmeticFunction ℂ))
        (g := (ζ : ArithmeticFunction ℂ))
        (by simpa [ArithmeticFunction.natCoe_apply] using h2)
        (by simpa [ArithmeticFunction.natCoe_apply] using hZ)
  refine h3.congr fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp only [LSeries.term_of_ne_zero hn, absMoebiusAF_mul_zeta_cube, Nat.cast_pow]

lemma LSeries_divisors_sq_eq {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n : ℕ => ((n.divisors.card : ℂ) ^ 2)) s =
      riemannZeta s ^ 4 / riemannZeta (2 * s) := by
  have hZ : LSeriesSummable (fun n : ℕ => (((ζ : ArithmeticFunction ℂ) n : ℂ))) s := by
    simpa [ArithmeticFunction.natCoe_apply] using
      (ArithmeticFunction.LSeriesSummable_zeta_iff (s := s)).mpr hs
  have hZval : LSeries (fun n : ℕ => (((ζ : ArithmeticFunction ℂ) n : ℂ))) s = riemannZeta s := by
    simpa [ArithmeticFunction.natCoe_apply] using ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs
  have hA : LSeriesSummable (fun n : ℕ => ((absMoebiusAF : ArithmeticFunction ℂ) n : ℂ)) s := by
    have hZ' : LSeriesSummable (fun n : ℕ => (((ζ : ArithmeticFunction ℕ) n : ℕ) : ℂ)) s := by
      simpa [ArithmeticFunction.natCoe_apply] using hZ
    have hnrm : Summable (fun n => ‖LSeries.term (fun k => (absMoebiusAF k : ℂ)) s n‖) := by
      refine hZ'.norm.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
      rcases eq_or_ne n 0 with rfl | hn
      · simp
      · simp only [LSeries.term_of_ne_zero hn, norm_div, absMoebiusAF_apply,
          ArithmeticFunction.zeta_apply, hn, ↓reduceIte, Nat.cast_one, norm_one]
        split_ifs <;> simp
    have hA' : LSeriesSummable (fun k => (absMoebiusAF k : ℂ)) s := Summable.of_norm hnrm
    simpa [ArithmeticFunction.natCoe_apply] using hA'
  have hAval : LSeries (fun n : ℕ => ((absMoebiusAF : ArithmeticFunction ℂ) n : ℂ)) s =
      riemannZeta s / riemannZeta (2 * s) := by
    simpa [ArithmeticFunction.natCoe_apply] using LSeries_absMoebius_eq hs
  have h1s := ArithmeticFunction.LSeriesSummable_mul hA hZ
  have h2s := ArithmeticFunction.LSeriesSummable_mul h1s hZ
  have hmul3 :
      LSeries (fun n : ℕ => (((((absMoebiusAF : ArithmeticFunction ℂ) * ζ) * ζ) * ζ) n : ℂ)) s =
        (riemannZeta s / riemannZeta (2 * s)) * riemannZeta s * riemannZeta s * riemannZeta s := by
    rw [ArithmeticFunction.LSeries_mul' h2s hZ, ArithmeticFunction.LSeries_mul' h1s hZ,
      ArithmeticFunction.LSeries_mul' hA hZ, hAval, hZval]
  have hcongr : LSeries (fun n : ℕ => ((n.divisors.card : ℂ) ^ 2)) s =
      LSeries (fun n : ℕ => (((((absMoebiusAF : ArithmeticFunction ℂ) * ζ) * ζ) * ζ) n : ℂ)) s := by
    refine LSeries_congr (fun {n} _ => ?_) s
    have hnat := absMoebiusAF_mul_zeta_cube n
    have hcast : ((((((absMoebiusAF * (ζ : ArithmeticFunction ℕ)) * (ζ : ArithmeticFunction ℕ)) *
        (ζ : ArithmeticFunction ℕ)) n : ℕ) : ℂ)) = (n.divisors.card : ℂ) ^ 2 := by
      rw [hnat, Nat.cast_pow]
    simpa [ArithmeticFunction.natCoe_mul, ArithmeticFunction.natCoe_apply] using hcast.symm
  rw [hcongr, hmul3]
  ring

/-! ### 2. `diagSum t` as a single vertical contour integral on `Re w = 1` -/

def diagKernel (t : ℝ) (w : ℂ) : ℂ :=
  G4 t w * Complex.exp (w ^ 2) * (riemannZeta (1 + 2 * w) ^ 4 / riemannZeta (2 + 4 * w)) / w

lemma inv_norm_zeta_re_gt_one {s0 : ℝ} (hs0 : 1 < s0) (v : ℝ) :
    ‖riemannZeta ((s0 : ℂ) + (v : ℂ) * Complex.I)‖⁻¹ ≤ s0 / (s0 - 1) := by
  let s : ℂ := (s0 : ℂ) + (v : ℂ) * Complex.I
  have hs : 1 < s.re := by simp [s, hs0]
  have hmul := LSeries_one_mul_Lseries_moebius hs
  rw [LSeries_one_eq_riemannZeta hs] at hmul
  have hinv : (riemannZeta s)⁻¹ = LSeries (fun k : ℕ => ((ArithmeticFunction.moebius k : ℤ) : ℂ)) s :=
    (eq_inv_of_mul_eq_one_right hmul).symm
  rw [← norm_inv, hinv, LSeries]
  have hsm : Summable (fun n : ℕ =>
      ‖LSeries.term (fun k : ℕ => ((ArithmeticFunction.moebius k : ℤ) : ℂ)) s n‖) :=
    ((ArithmeticFunction.LSeriesSummable_moebius_iff (s := s)).mpr hs).norm
  have hsr : Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-s0)) := by
    have h := Real.summable_one_div_nat_rpow.mpr hs0
    refine h.congr fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp [Real.zero_rpow (by linarith : s0 ≠ 0)]
    · simp [hn, one_div, Real.rpow_neg (Nat.cast_nonneg n)]
  have hle_int : ∑' n : ℕ, (if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-s0)) ≤ s0 / (s0 - 1) := by
    rw [hsr.tsum_eq_zero_add]
    simp only [↓reduceIte, zero_add]
    have h1 : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (-s0)) := by
      have := (summable_nat_add_iff 1).mpr hsr
      refine this.congr fun n => ?_
      simp [Nat.cast_add, Nat.cast_one]
    have htsum_eq : ∑' n : ℕ, (if n + 1 = 0 then (0 : ℝ) else ((n + 1 : ℕ) : ℝ) ^ (-s0)) =
        1 + ∑' n : ℕ, ((n : ℝ) + 2) ^ (-s0) := by
      have h1' : Summable (fun n : ℕ => if n + 1 = 0 then (0 : ℝ) else ((n + 1 : ℕ) : ℝ) ^ (-s0)) :=
        h1.congr fun n => by simp [Nat.cast_add, Nat.cast_one]
      rw [h1'.tsum_eq_zero_add]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.cast_one, Nat.cast_add,
        Nat.cast_zero, zero_add, Real.one_rpow]
      congr 1
      refine tsum_congr fun n => ?_
      ring_nf
    rw [htsum_eq]
    have htail : ∑' n : ℕ, ((n : ℝ) + 2) ^ (-s0) ≤ 1 / (s0 - 1) := by
      have hterm : ∀ n : ℕ, ((n : ℝ) + 2) ^ (-s0) ≤
          ∫ x in ((n : ℝ) + 1)..((n : ℝ) + 2), x ^ (-s0) := by
        intro n
        have hint : IntervalIntegrable (fun x : ℝ => x ^ (-s0)) volume ((n : ℝ) + 1) ((n : ℝ) + 2) := by
          refine ContinuousOn.intervalIntegrable ?_
          intro x hx
          rw [Set.uIcc_of_le (by linarith)] at hx
          exact (Real.continuousAt_rpow_const x (-s0) (Or.inl (by linarith [hx.1]))).continuousWithinAt
        have hconst : ((n : ℝ) + 2) ^ (-s0) =
            ∫ _ in ((n : ℝ) + 1)..((n : ℝ) + 2), ((n : ℝ) + 2) ^ (-s0) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; ring
        rw [hconst]
        refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const hint ?_
        intro x hx
        exact Real.rpow_le_rpow_of_nonpos (by linarith [hx.1]) hx.2 (by linarith)
      have hsum_le : ∀ N : ℕ, ∑ n ∈ Finset.range N, ((n : ℝ) + 2) ^ (-s0) ≤ 1 / (s0 - 1) := by
        intro N
        have h1' : ∑ n ∈ Finset.range N, ((n : ℝ) + 2) ^ (-s0) ≤
            ∑ n ∈ Finset.range N, ∫ x in ((n : ℝ) + 1)..((n : ℝ) + 2), x ^ (-s0) :=
          Finset.sum_le_sum fun n _ => hterm n
        have htel : ∑ n ∈ Finset.range N, ∫ x in ((n : ℝ) + 1)..((n : ℝ) + 2), x ^ (-s0) =
            ∫ x in (1 : ℝ)..((N : ℝ) + 1), x ^ (-s0) := by
          clear h1'
          induction N with
          | zero => simp
          | succ k ih =>
            rw [Finset.sum_range_succ, ih, Nat.cast_succ,
              show ((k : ℝ) + 1 + 1) = (k : ℝ) + 2 by ring]
            refine intervalIntegral.integral_add_adjacent_intervals ?_ ?_
            · refine ContinuousOn.intervalIntegrable fun x hx => ?_
              rw [Set.uIcc_of_le (by linarith [Nat.cast_nonneg (α := ℝ) k])] at hx
              exact (Real.continuousAt_rpow_const x (-s0) (Or.inl (by linarith [hx.1]))).continuousWithinAt
            · refine ContinuousOn.intervalIntegrable fun x hx => ?_
              rw [Set.uIcc_of_le (by linarith)] at hx
              exact (Real.continuousAt_rpow_const x (-s0) (Or.inl (by linarith [hx.1]))).continuousWithinAt
        have heval : ∫ x in (1 : ℝ)..((N : ℝ) + 1), x ^ (-s0) =
            (1 - ((N : ℝ) + 1) ^ (1 - s0)) / (s0 - 1) := by
          have hd : ∀ x ∈ Set.uIcc (1 : ℝ) ((N : ℝ) + 1),
              HasDerivAt (fun u : ℝ => u ^ (1 - s0) / (1 - s0)) (x ^ (-s0)) x := by
            intro x hx
            rw [Set.uIcc_of_le (by linarith [Nat.cast_nonneg (α := ℝ) N])] at hx
            have hx0 : 0 < x := by linarith [hx.1]
            have h := (Real.hasDerivAt_rpow_const (p := 1 - s0) (Or.inl hx0.ne')).div_const (1 - s0)
            refine h.congr_deriv ?_
            have hne : (1 - s0) ≠ 0 := by linarith
            rw [show (1 - s0) - 1 = -s0 by ring]
            field_simp [hne]
          have hi : IntervalIntegrable (fun x : ℝ => x ^ (-s0)) volume (1 : ℝ) ((N : ℝ) + 1) := by
            refine ContinuousOn.intervalIntegrable fun x hx => ?_
            rw [Set.uIcc_of_le (by linarith [Nat.cast_nonneg (α := ℝ) N])] at hx
            exact (Real.continuousAt_rpow_const x (-s0) (Or.inl (by linarith [hx.1]))).continuousWithinAt
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi, Real.one_rpow]
          have hne : (s0 - 1) ≠ 0 := by linarith
          have hne' : (1 - s0) ≠ 0 := by linarith
          field_simp [hne, hne']
          ring
        have hpos_pow : 0 ≤ ((N : ℝ) + 1) ^ (1 - s0) := Real.rpow_nonneg (by positivity) _
        have hle2 : (1 - ((N : ℝ) + 1) ^ (1 - s0)) / (s0 - 1) ≤ 1 / (s0 - 1) :=
          div_le_div_of_nonneg_right (by linarith) (by linarith)
        linarith
      have hsumm2 : Summable (fun n : ℕ => ((n : ℝ) + 2) ^ (-s0)) := by
        have := (summable_nat_add_iff 2).mpr hsr
        refine this.congr fun n => ?_
        simp [Nat.cast_add]
      exact hsumm2.tsum_le_of_sum_range_le hsum_le
    have hfinal : 1 + 1 / (s0 - 1) = s0 / (s0 - 1) := by
      have hne : s0 - 1 ≠ 0 := by linarith
      field_simp [hne]; ring
    linarith
  calc ‖∑' n : ℕ, LSeries.term (fun k : ℕ => ((ArithmeticFunction.moebius k : ℤ) : ℂ)) s n‖
      ≤ ∑' n : ℕ, ‖LSeries.term (fun k : ℕ => ((ArithmeticFunction.moebius k : ℤ) : ℂ)) s n‖ :=
        norm_tsum_le_tsum_norm hsm
    _ ≤ ∑' n : ℕ, (if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-s0)) := by
        refine hsm.tsum_le_tsum (fun n => ?_) hsr
        rcases eq_or_ne n 0 with rfl | hn
        · simp
        · simp only [LSeries.term_of_ne_zero hn, hn, ↓reduceIte, norm_div,
            Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
          have hmu : ‖((ArithmeticFunction.moebius n : ℤ) : ℂ)‖ ≤ 1 := by
            have h1 : |ArithmeticFunction.moebius n| ≤ 1 := by
              simpa using ArithmeticFunction.abs_moebius_le_one (n := n)
            rw [Complex.norm_intCast]
            exact_mod_cast h1
          rw [div_eq_mul_inv, ← Real.rpow_neg (Nat.cast_nonneg n)]
          simpa [s] using mul_le_of_le_one_left (Real.rpow_nonneg (Nat.cast_nonneg n) _) hmu
    _ ≤ s0 / (s0 - 1) := hle_int

private lemma summable_divisors_sq_rpow_three :
    Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else (n.divisors.card : ℝ) ^ 2 / (n : ℝ) ^ (3 : ℝ)) := by
  have hs := (LSeriesSummable_divisors_sq (s := (3 : ℂ)) (by norm_num)).norm
  refine hs.congr fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp only [LSeries.term_of_ne_zero hn, hn, ↓reduceIte, norm_div, norm_pow,
      Complex.norm_natCast, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
    simp

lemma diagSum_eq_contour (t : ℝ) (ht : 2 ≤ t) :
    diagSum t = 2 * ((1 / ((2 * Real.pi : ℝ) : ℂ)) *
      ∫ v : ℝ, diagKernel t ((1 : ℂ) + (v : ℂ) * Complex.I)).re := by
  unfold diagSum
  congr 1
  congr 1
  let K : ℝ → ℂ := fun v =>
    (1 / ((2 * Real.pi : ℝ) : ℂ)) *
      (G4 t ((1 : ℂ) + (v : ℂ) * Complex.I) *
        Complex.exp (((1 : ℂ) + (v : ℂ) * Complex.I) ^ 2) /
        ((1 : ℂ) + (v : ℂ) * Complex.I))
  let g : ℕ → ℝ → ℂ := fun n v =>
    if n = 0 then 0
    else K v * ((((n.divisors.card : ℝ) ^ 2 / (n : ℝ) : ℝ) : ℂ) *
      (((n * n : ℕ) : ℝ) : ℂ) ^ (-((1 : ℂ) + (v : ℂ) * Complex.I)))
  obtain ⟨CK, hCK, hKbd⟩ := norm_G4_exp_div_le (c := 1) (by norm_num) one_ne_zero
  have hKnorm : ∀ v : ℝ, ‖K v‖ ≤ (CK * t ^ 2 / (2 * Real.pi)) * Real.exp (-v ^ 2 / 2) := by
    intro v
    dsimp [K]
    rw [norm_mul, norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    have h1 := hKbd (v := v) ht
    simp only [Complex.ofReal_one, show (2 : ℝ) * 1 = (2 : ℝ) by norm_num, Real.rpow_two] at h1
    calc (1 / (2 * Real.pi)) * ‖G4 t _ * Complex.exp _ / _‖
        ≤ (1 / (2 * Real.pi)) * (CK * t ^ 2 * Real.exp (-v ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (CK * t ^ 2 / (2 * Real.pi)) * Real.exp (-v ^ 2 / 2) := by ring
  let b : ℕ → ℝ := fun n => if n = 0 then 0 else (n.divisors.card : ℝ) ^ 2 / (n : ℝ) ^ (3 : ℝ)
  have hg_norm : ∀ n : ℕ, ∀ v : ℝ,
      ‖g n v‖ ≤ (CK * t ^ 2 / (2 * Real.pi)) * b n * Real.exp (-v ^ 2 / 2) := by
    intro n v
    rcases eq_or_ne n 0 with rfl | hn
    · simp [g, b]
    · dsimp only [g, b]
      simp only [hn, ↓reduceIte]
      have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hnn0 : (0 : ℝ) < ((n * n : ℕ) : ℝ) := by positivity
      have hre : (-((1 : ℂ) + (v : ℂ) * Complex.I)).re = -1 := by simp
      have hnorm_fac : ‖((((n.divisors.card : ℝ) ^ 2 / (n : ℝ) : ℝ) : ℂ) *
          (((n * n : ℕ) : ℝ) : ℂ) ^ (-((1 : ℂ) + (v : ℂ) * Complex.I)))‖ =
          (n.divisors.card : ℝ) ^ 2 / (n : ℝ) ^ (3 : ℝ) := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (by positivity : 0 ≤ (n.divisors.card : ℝ) ^ 2 / (n : ℝ)),
          Complex.norm_cpow_eq_rpow_re_of_pos hnn0, hre, Real.rpow_neg_one,
          Nat.cast_mul, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        field_simp [hn0.ne']
      rw [norm_mul, hnorm_fac]
      have h1 := mul_le_mul_of_nonneg_right (hKnorm v) (by positivity :
        0 ≤ (n.divisors.card : ℝ) ^ 2 / (n : ℝ) ^ (3 : ℝ))
      linarith
  have hw_cont : Continuous (fun v : ℝ => (1 : ℂ) + (v : ℂ) * Complex.I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hKcont : Continuous K := by
    have h1 : Continuous (fun v : ℝ => G4 t ((1 : ℂ) + (v : ℂ) * Complex.I)) := by
      refine continuous_iff_continuousAt.mpr fun v => ?_
      exact ContinuousAt.comp (g := G4 t) (f := fun u : ℝ => (1 : ℂ) + (u : ℂ) * Complex.I)
        (differentiableAt_G4 t (by simp; norm_num)).continuousAt hw_cont.continuousAt
    have h2 : Continuous (fun v : ℝ => Complex.exp (((1 : ℂ) + (v : ℂ) * Complex.I) ^ 2)) :=
      Complex.continuous_exp.comp (hw_cont.pow 2)
    have hne : ∀ v : ℝ, (1 : ℂ) + (v : ℂ) * Complex.I ≠ 0 := fun v h => by
      have := congrArg Complex.re h; simp at this
    exact continuous_const.mul ((h1.mul h2).div hw_cont hne)
  have hg_cont : ∀ n : ℕ, Continuous (g n) := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [g]; exact continuous_const
    · dsimp [g]
      simp only [hn, ↓reduceIte]
      have hnn0 : (0 : ℝ) < ((n * n : ℕ) : ℝ) := by positivity
      have hc : Continuous (fun v : ℝ => (((n * n : ℕ) : ℝ) : ℂ) ^ (-((1 : ℂ) + (v : ℂ) * Complex.I))) :=
        Continuous.const_cpow hw_cont.neg (Or.inl (Complex.ofReal_ne_zero.mpr hnn0.ne'))
      exact hKcont.mul (continuous_const.mul hc)
  have hg_int : ∀ n : ℕ, Integrable (g n) := fun n =>
    (integrable_exp_neg_half_sq.const_mul _).mono' (hg_cont n).aestronglyMeasurable
      (Filter.Eventually.of_forall (hg_norm n))
  let I0 : ℝ := ∫ v : ℝ, Real.exp (-v ^ 2 / 2)
  have hsum_int : Summable (fun n : ℕ => ∫ v : ℝ, ‖g n v‖) := by
    refine (summable_divisors_sq_rpow_three.mul_left ((CK * t ^ 2 / (2 * Real.pi)) * I0)).of_nonneg_of_le
      (fun n => MeasureTheory.integral_nonneg (fun _ => norm_nonneg _)) (fun n => ?_)
    have hle := MeasureTheory.integral_mono (hg_int n).norm (integrable_exp_neg_half_sq.const_mul _)
      (hg_norm n)
    rw [MeasureTheory.integral_const_mul] at hle
    linarith
  have hswap : ∫ v : ℝ, ∑' n : ℕ, g n v = ∑' n : ℕ, ∫ v : ℝ, g n v :=
    MeasureTheory.integral_tsum (fun n => (hg_cont n).aestronglyMeasurable)
      (by
        have hlt : ∑' n : ℕ, ∫⁻ v : ℝ, ‖g n v‖ₑ < ⊤ := by
          have heq : ∀ n : ℕ, ∫⁻ v : ℝ, ‖g n v‖ₑ = ENNReal.ofReal (∫ v : ℝ, ‖g n v‖) := fun n =>
            (MeasureTheory.ofReal_integral_norm_eq_lintegral_eNorm (hg_int n)).symm
          simp_rw [heq]
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => MeasureTheory.integral_nonneg (fun _ => norm_nonneg _)) hsum_int]
          exact ENNReal.ofReal_lt_top
        exact hlt.ne)
  have hlhs : (∑' n : ℕ, if n = 0 then (0 : ℂ) else
      ((((n.divisors.card : ℝ) ^ 2 / (n : ℝ) : ℝ) : ℂ) * V4 1 t ((n * n : ℕ) : ℝ))) =
      ∑' n : ℕ, ∫ v : ℝ, g n v := by
    refine tsum_congr fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp [g]
    · simp only [hn, ↓reduceIte, V4, g, K]
      rw [← mul_assoc, ← MeasureTheory.integral_const_mul]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
      simp only [Complex.ofReal_one]
      ring
  rw [hlhs, ← hswap, ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
  let w : ℂ := (1 : ℂ) + (v : ℂ) * Complex.I
  have hs_re : 1 < (1 + 2 * w).re := by simp [w]
  have hL := LSeries_divisors_sq_eq hs_re
  have hterm_eq : ∀ n : ℕ, g n v = K v * LSeries.term (fun k : ℕ => ((k.divisors.card : ℂ) ^ 2)) (1 + 2 * w) n := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [g]
    · simp only [g, hn, ↓reduceIte, LSeries.term_of_ne_zero hn]
      congr 1
      have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      have hpow1 : ((((n * n : ℕ) : ℝ) : ℂ) ^ (-w)) = ((n : ℂ) ^ (2 * w))⁻¹ := by
        rw [Nat.cast_mul, Complex.ofReal_mul, Complex.cpow_neg,
          Complex.mul_cpow_ofReal_nonneg hn0.le hn0.le, Complex.ofReal_natCast,
          ← Complex.cpow_add _ _ hnC, show w + w = 2 * w by ring]
      have hpow2 : (n : ℂ) ^ (1 + 2 * w) = (n : ℂ) * (n : ℂ) ^ (2 * w) := by
        rw [Complex.cpow_add _ _ hnC, Complex.cpow_one]
      have hne_w : (n : ℂ) ^ (2 * w) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hnC)
      rw [hpow1, hpow2]
      push_cast
      field_simp [hnC, hne_w]
  simp_rw [hterm_eq]
  rw [tsum_mul_left]
  change K v * LSeries (fun k : ℕ => ((k.divisors.card : ℂ) ^ 2)) (1 + 2 * w) =
    (1 / ((2 * Real.pi : ℝ) : ℂ)) * diagKernel t w
  rw [hL]
  dsimp only [K, diagKernel]
  have h4 : 2 * (1 + 2 * w) = 2 + 4 * w := by ring
  rw [h4]
  ring

/-! ### 3. Regularized `(2 w) ζ(1 + 2 w)` and 5-fold `dslope` splitting -/

def zetaReg (w : ℂ) : ℂ :=
  if w = 0 then 1 else (2 * w) * riemannZeta (1 + 2 * w)

lemma zetaReg_zero : zetaReg 0 = 1 := by simp [zetaReg]

lemma zetaReg_of_ne_zero {w : ℂ} (hw : w ≠ 0) :
    zetaReg w = (2 * w) * riemannZeta (1 + 2 * w) := by
  simp [zetaReg, hw]

private lemma norm_zetaReg_sub_one_le {w : ℂ} (hw : ‖w‖ ≤ 1 / 4) :
    ‖zetaReg w - 1‖ ≤ 8 * ‖w‖ := by
  rcases eq_or_ne w 0 with rfl | hw0
  · simp [zetaReg]
  · rw [zetaReg_of_ne_zero hw0]
    let s : ℂ := 1 + 2 * w
    have hre_ge : (1 / 2 : ℝ) ≤ s.re := by
      have h := Complex.abs_re_le_norm w
      have h2 := (abs_le.mp (h.trans hw)).1
      simp only [s, add_re, one_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero]
      linarith
    have hs_pos : 0 < s.re := by linarith
    have hs_ne1 : s ≠ 1 := fun h => by
      have : 2 * w = 0 := by linear_combination h
      exact hw0 (by simpa using this)
    have hem := riemannZeta_eq_eulerMaclaurin_of_re_pos hs_pos hs_ne1
    have hs1 : s - 1 = 2 * w := by dsimp [s]; ring
    have hcalc : (2 * w) * riemannZeta s - 1 =
        (2 * w) * ((1 / 2 : ℂ) - s * ∫ u in Set.Ioi (1 : ℝ), (sawtooth u : ℂ) * (u : ℂ) ^ (-s - 1)) := by
      rw [hem, hs1]
      have h2w : (2 * w : ℂ) ≠ 0 := mul_ne_zero (by norm_num) hw0
      field_simp [h2w]
      ring
    change ‖(2 * w) * riemannZeta s - 1‖ ≤ 8 * ‖w‖
    rw [hcalc, norm_mul, norm_mul, Complex.norm_ofNat]
    have hs_norm : ‖s‖ ≤ 3 / 2 := by
      calc ‖(1 : ℂ) + 2 * w‖ ≤ ‖(1 : ℂ)‖ + ‖2 * w‖ := norm_add_le _ _
        _ = 1 + 2 * ‖w‖ := by simp [norm_mul]
        _ ≤ 3 / 2 := by linarith
    have hint_norm : ‖∫ u in Set.Ioi (1 : ℝ), (sawtooth u : ℂ) * (u : ℂ) ^ (-s - 1)‖ ≤ 2 := by
      have hdom : IntegrableOn (fun u : ℝ => u ^ (-(3 / 2 : ℝ))) (Set.Ioi (1 : ℝ)) :=
        integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
      have hbound : ∀ u ∈ Set.Ioi (1 : ℝ),
          ‖(sawtooth u : ℂ) * (u : ℂ) ^ (-s - 1)‖ ≤ u ^ (-(3 / 2 : ℝ)) := by
        intro u hu
        have hu1 : (1 : ℝ) ≤ u := le_of_lt hu
        have hu0 : (0 : ℝ) < u := lt_trans zero_lt_one hu
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_cpow_eq_rpow_re_of_pos hu0]
        have hsaw : |sawtooth u| ≤ 1 := by
          unfold sawtooth
          have h0 : 0 ≤ Int.fract u := Int.fract_nonneg u
          have h1 : Int.fract u < 1 := Int.fract_lt_one u
          rw [abs_le]; constructor <;> linarith
        have hre_exp : (-s - 1).re ≤ -(3 / 2 : ℝ) := by simp; linarith
        have hrpow : u ^ (-s - 1).re ≤ u ^ (-(3 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hu1 hre_exp
        calc |sawtooth u| * u ^ (-s - 1).re ≤ 1 * u ^ (-(3 / 2 : ℝ)) :=
              mul_le_mul hsaw hrpow (Real.rpow_nonneg hu0.le _) zero_le_one
          _ = u ^ (-(3 / 2 : ℝ)) := one_mul _
      have hint_val : ∫ u in Set.Ioi (1 : ℝ), u ^ (-(3 / 2 : ℝ)) = 2 := by
        rw [integral_Ioi_rpow_of_lt (by norm_num) zero_lt_one]
        norm_num
      calc ‖∫ u in Set.Ioi (1 : ℝ), (sawtooth u : ℂ) * (u : ℂ) ^ (-s - 1)‖
          ≤ ∫ u in Set.Ioi (1 : ℝ), ‖(sawtooth u : ℂ) * (u : ℂ) ^ (-s - 1)‖ :=
            MeasureTheory.norm_integral_le_integral_norm _
        _ ≤ ∫ u in Set.Ioi (1 : ℝ), u ^ (-(3 / 2 : ℝ)) := by
            refine MeasureTheory.setIntegral_mono_on ?_ hdom measurableSet_Ioi hbound
            have hmeas : AEStronglyMeasurable (fun u : ℝ => (sawtooth u : ℂ) * (u : ℂ) ^ (-s - 1))
                (volume.restrict (Set.Ioi (1 : ℝ))) := by
              have h1 : Measurable (fun u : ℝ => (sawtooth u : ℂ)) :=
                Complex.continuous_ofReal.measurable.comp
                  ((measurable_fract).sub measurable_const)
              have h2 : AEStronglyMeasurable (fun u : ℝ => (u : ℂ) ^ (-s - 1))
                  (volume.restrict (Set.Ioi (1 : ℝ))) :=
                (ContinuousOn.aestronglyMeasurable (fun u hu =>
                  ((Complex.continuousAt_ofReal_cpow_const u (-s - 1)
                    (Or.inr (lt_trans zero_lt_one hu).ne'))).continuousWithinAt)
                  measurableSet_Ioi)
              exact h1.aestronglyMeasurable.mul h2
            exact (hdom.mono' hmeas (ae_restrict_of_forall_mem measurableSet_Ioi hbound)).norm
        _ = 2 := hint_val
    have hinner : ‖(1 / 2 : ℂ) - s * ∫ u in Set.Ioi (1 : ℝ), (sawtooth u : ℂ) * (u : ℂ) ^ (-s - 1)‖ ≤ 4 := by
      calc ‖(1 / 2 : ℂ) - s * ∫ u in Set.Ioi (1 : ℝ), _‖
          ≤ ‖(1 / 2 : ℂ)‖ + ‖s‖ * ‖∫ u in Set.Ioi (1 : ℝ), _‖ := by
            simpa [norm_mul] using norm_sub_le (1 / 2 : ℂ) (s * ∫ u in Set.Ioi (1 : ℝ), _)
        _ ≤ 1 / 2 + (3 / 2) * 2 := by
            have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
            rw [hhalf]
            nlinarith [norm_nonneg s]
        _ ≤ 4 := by norm_num
    nlinarith [norm_nonneg w]

lemma analyticOnNhd_zetaReg :
    AnalyticOnNhd ℂ zetaReg {w : ℂ | -(1 / 2 : ℝ) < w.re} := by
  have hopen : IsOpen {w : ℂ | -(1 / 2 : ℝ) < w.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  refine DifferentiableOn.analyticOnNhd ?_ hopen
  have hmem : {w : ℂ | -(1 / 2 : ℝ) < w.re} ∈ 𝓝 (0 : ℂ) :=
    hopen.mem_nhds (by simp)
  rw [← Complex.differentiableOn_compl_singleton_and_continuousAt_iff hmem]
  constructor
  · intro w hw
    have hw0 : w ≠ 0 := hw.2
    have hnhd : {u : ℂ | u ≠ 0} ∈ 𝓝 w := isOpen_ne.mem_nhds hw0
    have heq : zetaReg =ᶠ[𝓝 w] fun u => (2 * u) * riemannZeta (1 + 2 * u) :=
      Filter.eventually_of_mem hnhd fun u hu => zetaReg_of_ne_zero hu
    have hne1 : (1 : ℂ) + 2 * w ≠ 1 := fun h => by
      have h2 : (2 : ℂ) * w = 0 := by linear_combination h
      exact hw0 ((mul_eq_zero.mp h2).resolve_left two_ne_zero)
    have hd : DifferentiableAt ℂ (fun u => (2 * u) * riemannZeta (1 + 2 * u)) w := by
      have hd1 : DifferentiableAt ℂ (fun u : ℂ => 2 * u) w :=
        (differentiableAt_const 2).fun_mul differentiableAt_id
      have hd2 : DifferentiableAt ℂ (fun u : ℂ => riemannZeta (1 + 2 * u)) w :=
        (differentiableAt_riemannZeta hne1).comp w ((differentiableAt_const 1).fun_add hd1)
      exact hd1.fun_mul hd2
    exact (hd.congr_of_eventuallyEq heq).differentiableWithinAt
  · rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨min (1 / 4) (ε / 16), by positivity, fun w hw => ?_⟩
    rw [dist_zero_right] at hw
    rw [dist_eq_norm, zetaReg_zero]
    have hw1 : ‖w‖ ≤ 1 / 4 := le_of_lt (lt_of_lt_of_le hw (min_le_left _ _))
    have hw2 : ‖w‖ < ε / 16 := lt_of_lt_of_le hw (min_le_right _ _)
    have hbd := norm_zetaReg_sub_one_le hw1
    linarith

def diagPsi (w : ℂ) : ℂ :=
  (1 / 16 : ℂ) * (zetaReg w) ^ 4 / riemannZeta (2 + 4 * w)

lemma diagPsi_zero : diagPsi 0 = (3 / (8 * Real.pi ^ 2) : ℝ) := by
  unfold diagPsi
  rw [zetaReg_zero, mul_zero, add_zero, riemannZeta_two]
  push_cast
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hpi]
  ring

lemma analyticOnNhd_diagPsi :
    AnalyticOnNhd ℂ diagPsi {w : ℂ | -(1 / 4 : ℝ) < w.re} := by
  intro w hw
  have hw' : -(1 / 2 : ℝ) < w.re := by linarith [show -(1 / 4 : ℝ) < w.re from hw]
  have h1 : AnalyticAt ℂ zetaReg w := analyticOnNhd_zetaReg w hw'
  have hre2 : 1 < (2 + 4 * w).re := by simp; linarith [show -(1 / 4 : ℝ) < w.re from hw]
  have hne1 : (2 : ℂ) + 4 * w ≠ 1 := fun h => by
    have := congrArg Complex.re h; simp at this; linarith [show -(1 / 4 : ℝ) < w.re from hw]
  have hne0 : riemannZeta (2 + 4 * w) ≠ 0 := riemannZeta_ne_zero_of_one_le_re hre2.le
  have h2 : AnalyticAt ℂ (fun u => riemannZeta (2 + 4 * u)) w := by
    have hopen : IsOpen {u : ℂ | -(1 / 4 : ℝ) < u.re} :=
      isOpen_lt continuous_const Complex.continuous_re
    refine DifferentiableOn.analyticAt (s := {u : ℂ | -(1 / 4 : ℝ) < u.re}) ?_ (hopen.mem_nhds hw)
    intro u hu
    have hu1 : (2 : ℂ) + 4 * u ≠ 1 := fun h => by
      have := congrArg Complex.re h; simp at this; linarith [show -(1 / 4 : ℝ) < u.re from hu]
    have hd : DifferentiableAt ℂ (fun z => riemannZeta (2 + 4 * z)) u :=
      (differentiableAt_riemannZeta hu1).comp u
        ((differentiableAt_const 2).fun_add ((differentiableAt_const 4).fun_mul differentiableAt_id))
    exact hd.differentiableWithinAt
  exact (analyticAt_const.mul (h1.pow 4)).div h2 hne0

lemma diagPsi_eq_ratio {w : ℂ} (hw : w ≠ 0) :
    diagPsi w / w ^ 5 =
      (riemannZeta (1 + 2 * w) ^ 4 / riemannZeta (2 + 4 * w)) / w := by
  unfold diagPsi
  rw [zetaReg_of_ne_zero hw]
  field_simp [hw]
  ring

lemma norm_diagPsi_strip_le {s0 : ℝ} (hs0 : -(1 / 4 : ℝ) < s0) (hs01 : s0 ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ Icc s0 1, ∀ v : ℝ,
      ‖diagPsi ((x : ℂ) + (v : ℂ) * Complex.I)‖ ≤ C * (1 + |v|) ^ 8 := by
  let δ : ℝ := s0 + 1 / 4
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hinv_bd : ∀ x ∈ Icc s0 1, ∀ v : ℝ,
      ‖riemannZeta (2 + 4 * ((x : ℂ) + (v : ℂ) * Complex.I))‖⁻¹ ≤ (1 + 4 * δ) / (4 * δ) := by
    intro x hx v
    have hre : 1 + 4 * δ ≤ 2 + 4 * x := by dsimp [δ]; linarith [hx.1]
    have h1lt : 1 < 2 + 4 * x := by linarith
    have heq : (2 : ℂ) + 4 * ((x : ℂ) + (v : ℂ) * Complex.I) =
        ((2 + 4 * x : ℝ) : ℂ) + ((4 * v : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [heq]
    have h := inv_norm_zeta_re_gt_one h1lt (4 * v)
    have hmono : (2 + 4 * x) / (2 + 4 * x - 1) ≤ (1 + 4 * δ) / (4 * δ) := by
      rw [div_le_div_iff₀ (by linarith) (by positivity)]
      nlinarith
    exact h.trans hmono
  -- Compact bound for `zetaReg` on `Icc s0 1 × Icc (-2) 2`
  let S : Set ℂ := {w : ℂ | w.re ∈ Icc s0 1 ∧ w.im ∈ Icc (-2 : ℝ) 2}
  have hScomp : IsCompact S := by
    have hEq : S = Complex.equivRealProdCLM.symm '' (Icc s0 1 ×ˢ Icc (-2 : ℝ) 2) := by
      ext z
      simp only [S, mem_ofPred_eq, mem_image, mem_prod, Prod.exists]
      constructor
      · intro ⟨hr, hi⟩; exact ⟨z.re, z.im, ⟨hr, hi⟩, by apply Complex.ext <;> simp⟩
      · rintro ⟨a, b, ⟨ha, hb⟩, rfl⟩; simp [ha, hb]
    rw [hEq]
    exact (isCompact_Icc.prod isCompact_Icc).image Complex.equivRealProdCLM.symm.continuous
  have hSne : S.Nonempty := ⟨(s0 : ℂ), by simp [S, hs01]⟩
  have hcont : ContinuousOn (fun w => ‖zetaReg w‖) S := by
    refine ContinuousOn.norm fun w hw => ?_
    have hw_re : -(1 / 2 : ℝ) < w.re := by linarith [hw.1.1]
    exact (analyticOnNhd_zetaReg w hw_re).continuousAt.continuousWithinAt
  obtain ⟨w₀, _, hmax⟩ := hScomp.exists_isMaxOn hSne hcont
  let M₀ : ℝ := max 1 ‖zetaReg w₀‖
  have hM₀ : 1 ≤ M₀ := le_max_left _ _
  have hzr_bd : ∀ x ∈ Icc s0 1, ∀ v : ℝ,
      ‖zetaReg ((x : ℂ) + (v : ℂ) * Complex.I)‖ ≤ (16 * M₀) * (1 + |v|) ^ 2 := by
    intro x hx v
    let w : ℂ := (x : ℂ) + (v : ℂ) * Complex.I
    by_cases hv : |v| ≤ 2
    · have hwS : w ∈ S := ⟨by simpa [w] using hx, by simpa [w] using abs_le.mp hv⟩
      have h1 : ‖zetaReg w‖ ≤ M₀ := (hmax hwS).trans (le_max_right _ _)
      have h2 : (1 : ℝ) ≤ (1 + |v|) ^ 2 := by nlinarith [abs_nonneg v]
      nlinarith
    · push Not at hv
      have hw0 : w ≠ 0 := fun h => by
        have him : w.im = 0 := by rw [h]; simp
        simp only [w, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
          zero_add, add_zero] at him
        rw [him, abs_zero] at hv; linarith
      rw [zetaReg_of_ne_zero hw0, norm_mul, norm_mul, Complex.norm_ofNat]
      have hs_re : (1 / 2 : ℝ) ≤ (1 + 2 * w).re := by simp [w]; linarith [hx.1]
      have hs_norm : 2 ≤ ‖1 + 2 * w‖ := by
        have him := Complex.abs_im_le_norm (1 + 2 * w)
        simp [w, abs_mul] at him
        linarith
      have hzeta := norm_riemannZeta_re_ge_half_le hs_re hs_norm
      have hw_le : ‖w‖ ≤ 1 + |v| := by
        have h := norm_add_le (x : ℂ) ((v : ℂ) * Complex.I)
        simp only [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs] at h
        have hxabs : |x| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
        linarith
      have hs_le : ‖1 + 2 * w‖ ≤ 3 * (1 + |v|) := by
        calc ‖(1 : ℂ) + 2 * w‖ ≤ ‖(1 : ℂ)‖ + ‖2 * w‖ := norm_add_le _ _
          _ = 1 + 2 * ‖w‖ := by simp
          _ ≤ 3 * (1 + |v|) := by linarith [abs_nonneg v]
      have hzeta' : ‖riemannZeta (1 + 2 * w)‖ ≤ 2 * (3 * (1 + |v|)) :=
        hzeta.trans (by linarith)
      calc 2 * ‖w‖ * ‖riemannZeta (1 + 2 * w)‖
          ≤ 2 * (1 + |v|) * (2 * (3 * (1 + |v|))) :=
            mul_le_mul (by linarith) hzeta' (norm_nonneg _) (by positivity)
        _ = 12 * (1 + |v|) ^ 2 := by ring
        _ ≤ 16 * M₀ * (1 + |v|) ^ 2 := by nlinarith [sq_nonneg (1 + |v|)]
  refine ⟨(1 / 16 : ℝ) * (16 * M₀) ^ 4 * ((1 + 4 * δ) / (4 * δ)), by positivity, ?_⟩
  intro x hx v
  unfold diagPsi
  rw [norm_div, norm_mul, norm_pow, div_eq_mul_inv]
  have h16 : ‖(1 / 16 : ℂ)‖ = 1 / 16 := by norm_num
  rw [h16]
  have hp4 := pow_le_pow_left₀ (norm_nonneg _) (hzr_bd x hx v) 4
  rw [mul_pow, ← pow_mul] at hp4
  have hi := hinv_bd x hx v
  calc (1 / 16 : ℝ) * ‖zetaReg ((x : ℂ) + (v : ℂ) * Complex.I)‖ ^ 4 *
        ‖riemannZeta (2 + 4 * ((x : ℂ) + (v : ℂ) * Complex.I))‖⁻¹
      ≤ (1 / 16 : ℝ) * ((16 * M₀) ^ 4 * (1 + |v|) ^ 8) * ((1 + 4 * δ) / (4 * δ)) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left hp4 (by norm_num)) hi (by positivity) (by positivity)
    _ = (1 / 16 : ℝ) * (16 * M₀) ^ 4 * ((1 + 4 * δ) / (4 * δ)) * (1 + |v|) ^ 8 := by ring

-- 5-fold dslope of `diagPsi` at 0
def psi1 : ℂ → ℂ := dslope diagPsi 0
def psi2 : ℂ → ℂ := dslope psi1 0
def psi3 : ℂ → ℂ := dslope psi2 0
def psi4 : ℂ → ℂ := dslope psi3 0
def psi5 : ℂ → ℂ := dslope psi4 0

lemma analyticOnNhd_psi1 : AnalyticOnNhd ℂ psi1 {w : ℂ | -(1 / 4 : ℝ) < w.re} := by
  have hopen : IsOpen {w : ℂ | -(1 / 4 : ℝ) < w.re} := isOpen_lt continuous_const Complex.continuous_re
  exact ((Complex.differentiableOn_dslope (hopen.mem_nhds (by simp))).mpr
    analyticOnNhd_diagPsi.differentiableOn).analyticOnNhd hopen

lemma analyticOnNhd_psi2 : AnalyticOnNhd ℂ psi2 {w : ℂ | -(1 / 4 : ℝ) < w.re} := by
  have hopen : IsOpen {w : ℂ | -(1 / 4 : ℝ) < w.re} := isOpen_lt continuous_const Complex.continuous_re
  exact ((Complex.differentiableOn_dslope (hopen.mem_nhds (by simp))).mpr
    analyticOnNhd_psi1.differentiableOn).analyticOnNhd hopen

lemma analyticOnNhd_psi3 : AnalyticOnNhd ℂ psi3 {w : ℂ | -(1 / 4 : ℝ) < w.re} := by
  have hopen : IsOpen {w : ℂ | -(1 / 4 : ℝ) < w.re} := isOpen_lt continuous_const Complex.continuous_re
  exact ((Complex.differentiableOn_dslope (hopen.mem_nhds (by simp))).mpr
    analyticOnNhd_psi2.differentiableOn).analyticOnNhd hopen

lemma analyticOnNhd_psi4 : AnalyticOnNhd ℂ psi4 {w : ℂ | -(1 / 4 : ℝ) < w.re} := by
  have hopen : IsOpen {w : ℂ | -(1 / 4 : ℝ) < w.re} := isOpen_lt continuous_const Complex.continuous_re
  exact ((Complex.differentiableOn_dslope (hopen.mem_nhds (by simp))).mpr
    analyticOnNhd_psi3.differentiableOn).analyticOnNhd hopen

lemma analyticOnNhd_psi5 : AnalyticOnNhd ℂ psi5 {w : ℂ | -(1 / 4 : ℝ) < w.re} := by
  have hopen : IsOpen {w : ℂ | -(1 / 4 : ℝ) < w.re} := isOpen_lt continuous_const Complex.continuous_re
  exact ((Complex.differentiableOn_dslope (hopen.mem_nhds (by simp))).mpr
    analyticOnNhd_psi4.differentiableOn).analyticOnNhd hopen

lemma diagPsi_decomp (w : ℂ) :
    diagPsi w = diagPsi 0 + psi1 0 * w + psi2 0 * w ^ 2 + psi3 0 * w ^ 3 +
      psi4 0 * w ^ 4 + w ^ 5 * psi5 w := by
  have h1 : diagPsi w = diagPsi 0 + w * psi1 w := by
    have := sub_smul_dslope diagPsi 0 w; simp only [sub_zero, smul_eq_mul] at this
    change diagPsi w = diagPsi 0 + w * dslope diagPsi 0 w; linear_combination -this
  have h2 : psi1 w = psi1 0 + w * psi2 w := by
    have := sub_smul_dslope psi1 0 w; simp only [sub_zero, smul_eq_mul] at this
    change psi1 w = psi1 0 + w * dslope psi1 0 w; linear_combination -this
  have h3 : psi2 w = psi2 0 + w * psi3 w := by
    have := sub_smul_dslope psi2 0 w; simp only [sub_zero, smul_eq_mul] at this
    change psi2 w = psi2 0 + w * dslope psi2 0 w; linear_combination -this
  have h4 : psi3 w = psi3 0 + w * psi4 w := by
    have := sub_smul_dslope psi3 0 w; simp only [sub_zero, smul_eq_mul] at this
    change psi3 w = psi3 0 + w * dslope psi3 0 w; linear_combination -this
  have h5 : psi4 w = psi4 0 + w * psi5 w := by
    have := sub_smul_dslope psi4 0 w; simp only [sub_zero, smul_eq_mul] at this
    change psi4 w = psi4 0 + w * dslope psi4 0 w; linear_combination -this
  rw [h1, h2, h3, h4, h5]; ring

lemma norm_psi5_strip_le {s0 : ℝ} (hs0 : -(1 / 4 : ℝ) < s0) (hs01 : s0 ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ Icc s0 1, ∀ v : ℝ,
      ‖psi5 ((x : ℂ) + (v : ℂ) * Complex.I)‖ ≤ C * (1 + |v|) ^ 8 := by
  obtain ⟨C0, hC0, hbd0⟩ := norm_diagPsi_strip_le hs0 hs01
  let S : Set ℂ := {w : ℂ | w.re ∈ Icc s0 1 ∧ w.im ∈ Icc (-1 : ℝ) 1}
  have hScomp : IsCompact S := by
    have hEq : S = Complex.equivRealProdCLM.symm '' (Icc s0 1 ×ˢ Icc (-1 : ℝ) 1) := by
      ext z
      simp only [S, mem_ofPred_eq, mem_image, mem_prod, Prod.exists]
      constructor
      · intro ⟨hr, hi⟩; exact ⟨z.re, z.im, ⟨hr, hi⟩, by apply Complex.ext <;> simp⟩
      · rintro ⟨a, b, ⟨ha, hb⟩, rfl⟩; simp [ha, hb]
    rw [hEq]
    exact (isCompact_Icc.prod isCompact_Icc).image Complex.equivRealProdCLM.symm.continuous
  have hSne : S.Nonempty := ⟨(s0 : ℂ), by simp [S, hs01]⟩
  have hcont : ContinuousOn (fun w => ‖psi5 w‖) S := by
    refine ContinuousOn.norm fun w hw => ?_
    have hw_re : -(1 / 4 : ℝ) < w.re := by linarith [hw.1.1]
    exact (analyticOnNhd_psi5 w hw_re).continuousAt.continuousWithinAt
  obtain ⟨w₀, _, hmax⟩ := hScomp.exists_isMaxOn hSne hcont
  let M : ℝ := max 1 ‖psi5 w₀‖ + C0 + 16 * (‖diagPsi 0‖ + ‖psi1 0‖ + ‖psi2 0‖ + ‖psi3 0‖ + ‖psi4 0‖)
  refine ⟨M, by dsimp [M]; positivity, ?_⟩
  intro x hx v
  let w : ℂ := (x : ℂ) + (v : ℂ) * Complex.I
  by_cases hv : |v| ≤ 1
  · have hwS : w ∈ S := ⟨by simpa [w] using hx, by simpa [w] using abs_le.mp hv⟩
    have h1 : ‖psi5 w‖ ≤ max 1 ‖psi5 w₀‖ := (hmax hwS).trans (le_max_right _ _)
    have h2 : (1 : ℝ) ≤ (1 + |v|) ^ 8 := by
      have : (1 : ℝ) ≤ 1 + |v| := by linarith [abs_nonneg v]
      exact one_le_pow₀ this
    have h3 : max 1 ‖psi5 w₀‖ ≤ M := by
      dsimp [M]
      have hnn : 0 ≤ C0 + 16 * (‖diagPsi 0‖ + ‖psi1 0‖ + ‖psi2 0‖ + ‖psi3 0‖ + ‖psi4 0‖) := by positivity
      linarith
    nlinarith [le_max_left (1 : ℝ) ‖psi5 w₀‖]
  · push Not at hv
    have hw_ge : 1 ≤ ‖w‖ := by
      have him := Complex.abs_im_le_norm w
      simp [w] at him; linarith
    have hw0 : w ≠ 0 := norm_pos_iff.mp (by linarith)
    have hdec := diagPsi_decomp w
    have heq : psi5 w = (diagPsi w - diagPsi 0 - psi1 0 * w - psi2 0 * w ^ 2 -
        psi3 0 * w ^ 3 - psi4 0 * w ^ 4) / w ^ 5 := by
      field_simp [pow_ne_zero 5 hw0]; linear_combination -hdec
    rw [heq, norm_div, norm_pow]
    have hpow5 : (1 : ℝ) ≤ ‖w‖ ^ 5 := one_le_pow₀ hw_ge
    have hle1 : ‖diagPsi w - diagPsi 0 - psi1 0 * w - psi2 0 * w ^ 2 -
        psi3 0 * w ^ 3 - psi4 0 * w ^ 4‖ / ‖w‖ ^ 5 ≤
        ‖diagPsi w - diagPsi 0 - psi1 0 * w - psi2 0 * w ^ 2 -
          psi3 0 * w ^ 3 - psi4 0 * w ^ 4‖ :=
      div_le_self (norm_nonneg _) hpow5
    have hw_le : ‖w‖ ≤ 1 + |v| := by
      have h := norm_add_le (x : ℂ) ((v : ℂ) * Complex.I)
      simp only [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs] at h
      have hxabs : |x| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
      linarith
    have h1v : (1 : ℝ) ≤ 1 + |v| := by linarith [abs_nonneg v]
    have hpow_le : ∀ k : ℕ, k ≤ 4 → ‖w‖ ^ k ≤ (1 + |v|) ^ 8 := fun k hk =>
      (pow_le_pow_left₀ (norm_nonneg _) hw_le k).trans (pow_le_pow_right₀ h1v (by omega))
    have htri : ‖diagPsi w - diagPsi 0 - psi1 0 * w - psi2 0 * w ^ 2 -
        psi3 0 * w ^ 3 - psi4 0 * w ^ 4‖ ≤
        ‖diagPsi w‖ + ‖diagPsi 0‖ + ‖psi1 0‖ * ‖w‖ + ‖psi2 0‖ * ‖w‖ ^ 2 +
          ‖psi3 0‖ * ‖w‖ ^ 3 + ‖psi4 0‖ * ‖w‖ ^ 4 := by
      have t1 := norm_sub_le (diagPsi w - diagPsi 0 - psi1 0 * w - psi2 0 * w ^ 2 - psi3 0 * w ^ 3) (psi4 0 * w ^ 4)
      have t2 := norm_sub_le (diagPsi w - diagPsi 0 - psi1 0 * w - psi2 0 * w ^ 2) (psi3 0 * w ^ 3)
      have t3 := norm_sub_le (diagPsi w - diagPsi 0 - psi1 0 * w) (psi2 0 * w ^ 2)
      have t4 := norm_sub_le (diagPsi w - diagPsi 0) (psi1 0 * w)
      have t5 := norm_sub_le (diagPsi w) (diagPsi 0)
      simp only [norm_mul, norm_pow] at t1 t2 t3 t4
      linarith
    have hp0 : (1 : ℝ) ≤ (1 + |v|) ^ 8 := one_le_pow₀ h1v
    have hp1 := hpow_le 1 (by omega); rw [pow_one] at hp1
    have hp2 := hpow_le 2 (by omega)
    have hp3 := hpow_le 3 (by omega)
    have hp4 := hpow_le 4 (by omega)
    have hd := hbd0 x hx v
    have hsum : ‖diagPsi w‖ + ‖diagPsi 0‖ + ‖psi1 0‖ * ‖w‖ + ‖psi2 0‖ * ‖w‖ ^ 2 +
        ‖psi3 0‖ * ‖w‖ ^ 3 + ‖psi4 0‖ * ‖w‖ ^ 4 ≤ M * (1 + |v|) ^ 8 := by
      dsimp [M]
      nlinarith [norm_nonneg (diagPsi 0), norm_nonneg (psi1 0), norm_nonneg (psi2 0),
        norm_nonneg (psi3 0), norm_nonneg (psi4 0), le_max_left (1 : ℝ) ‖psi5 w₀‖]
    linarith


end

end HeathBrown1979
