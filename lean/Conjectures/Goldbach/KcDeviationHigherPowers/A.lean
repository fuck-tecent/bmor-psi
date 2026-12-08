import Mathlib
import Main
import Conjectures.Goldbach.SingleNPrimeKthPowerGrh
import Conjectures.Goldbach.KcDeviationMomentInequality
import Conjectures.Goldbach.KcDeviationSquaresCount


-- @@ defs

open Finset Real MeasureTheory
open SingleN2sMain
open scoped BigOperators

noncomputable section

namespace KcHP

/-- Truncated singular series of the comb: local factor at the primes of q times the
coprime part of the series over squarefree moduli up to Q. -/
def Strunc (q Q n : ℕ) : ℝ :=
  localSingSeries q n *
    ∑ r ∈ (Finset.Icc 1 Q).filter (fun r => Nat.Coprime r q),
      (ArithmeticFunction.moebius r : ℝ) ^ 2 * (ramanujanSum r n).re / (Nat.totient r : ℝ) ^ 2

/-- Moment of the exponential sum of a finite set of integers (same shape as
PrimePowerShift.moment, so moment A k m = combEnergy (shifts A k) m by rfl). -/
def combEnergy (D : Finset ℤ) (m : ℕ) : ℝ :=
  ∫ α in (0:ℝ)..1, ‖∑ k ∈ D, Complex.exp (((2 * Real.pi * (k : ℝ) * α : ℝ) : ℂ) * Complex.I)‖ ^ m

/-- Sharp von Mangoldt exponential sum. -/
def PS (X : ℕ) (t : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 X, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * e ((n : ℝ) * t)

/-- Sharp model exponential sum. -/
def VS (X : ℕ) (θ : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 X, e ((n : ℝ) * θ)

/-- Sharp truncated convolution: coefficient of PS X squared at n. -/
def convX (X n : ℕ) : ℝ :=
  ∑ m₁ ∈ Finset.Icc 1 X, ∑ m₂ ∈ Finset.Icc 1 X,
    if m₁ + m₂ = n then ArithmeticFunction.vonMangoldt m₁ * ArithmeticFunction.vonMangoldt m₂ else 0

/-- Comb-averaged squared sharp prime sum. -/
def GS (X a q : ℕ) (α : ℝ) : ℂ :=
  ((1 / (q : ℝ) : ℝ) : ℂ) *
    ∑ j ∈ Finset.range q,
      PS X ((α + (j : ℝ)) / (q : ℝ)) ^ 2 * e (-((a : ℝ) * ((α + (j : ℝ)) / (q : ℝ))))

/-- Sharp major-arc model on the Farey arc (c, r) at offset β. -/
def MS (X a q c r : ℕ) (β : ℝ) : ℂ :=
  ((1 / (q : ℝ) : ℝ) : ℂ) *
    ∑ j ∈ Finset.range q,
      (((combCoef q r c j) ^ 2 : ℝ) : ℂ) * VS X (β / (q : ℝ)) ^ 2 *
        e (-((a : ℝ) * ((((c + r * j : ℕ) : ℝ) / ((q * r : ℕ) : ℝ)) + β / (q : ℝ))))

/-- Piecewise sharp major-arc function on the base period. -/
def GMSbase (X a q Q : ℕ) (α : ℝ) : ℂ :=
  ((fareyArcs Q).map fun t =>
    (Set.Ico t.2.2.1 t.2.2.2).indicator (fun x => MS X a q t.1 t.2.1 (x - (t.1 : ℝ) / (t.2.1 : ℝ))) α).sum

/-- 1-periodic sharp major-arc function. -/
def GMS (X a q Q : ℕ) (α : ℝ) : ℂ :=
  GMSbase X a q Q (α - (⌊α + 1 / ((Q : ℝ) + 1)⌋ : ℝ))

/-- Fejer-smoothed sharp error function. -/
def HS (X a q H Q : ℕ) (α : ℝ) : ℂ :=
  ∫ η in (-1 / (2 * (H : ℝ)))..(1 / (2 * (H : ℝ))),
    ((phiHat H η : ℝ) : ℂ) * (GMS X a q Q (α - η) - GS X a q (α - η))

/-- Smoothed sharp error averaged over the end point X' in [X, X + X/8) (REPAIR: averaging the
sharp cut-off point removes the end point term that a fixed X would cost in the GRH mean square). -/
def HSA (X a q H Q : ℕ) (α : ℝ) : ℂ :=
  ((1 / ((X / 8 : ℕ) : ℝ) : ℝ) : ℂ) * ∑ i ∈ Finset.range (X / 8), HS (X + i) a q H Q α

/-- The candidate primes of the statement. -/
def prsSet (d : ℕ) (Y : ℝ) : Finset ℕ :=
  (Finset.Icc 1 (Nat.floor ((2 : ℝ) ^ (1 / (d : ℝ)) * Y))).filter
    (fun r : ℕ => Y ≤ (r : ℝ) ∧ (r : ℝ) ≤ (2 : ℝ) ^ (1 / (d : ℝ)) * Y ∧ Nat.Prime r)

/-- Deviation of the Goldbach count of n from the singular series prediction. -/
abbrev devBad (τ ell : ℝ) (n : ℤ) : Prop :=
  |KcSq.kR n.toNat - (n : ℝ) * KcSq.kS n.toNat| > (n : ℝ) * ell ^ (-τ)

-- @@ ts_coeff

theorem ts_coeff_continuous_PS (X : ℕ) : Continuous (PS X) := by
  unfold PS
  exact continuous_sum_finset _ _ fun n _ =>
    continuous_const.mul (continuous_e.comp (continuous_const.mul continuous_id))

theorem ts_coeff_inner (X n m₁ : ℕ) (hnX : n ≤ X) :
    (∑ m₂ ∈ Finset.Icc 1 X,
      if m₁ + m₂ = n then ArithmeticFunction.vonMangoldt m₁ * ArithmeticFunction.vonMangoldt m₂ else 0) =
    ArithmeticFunction.vonMangoldt m₁ * ArithmeticFunction.vonMangoldt (n - m₁) := by
  by_cases h : m₁ < n
  · rw [Finset.sum_eq_single (n - m₁)]
    · rw [if_pos (by omega)]
    · intro b _ hb
      rw [if_neg (by omega)]
    · intro hm
      exact absurd (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hm
  · have h0 : n - m₁ = 0 := by omega
    rw [h0, ArithmeticFunction.map_zero, mul_zero]
    refine Finset.sum_eq_zero fun b hb => ?_
    rw [if_neg (by have := (Finset.mem_Icc.mp hb).1; omega)]

theorem ts_coeff_convX_eq (X n : ℕ) (hnX : n ≤ X) :
    convX X n = GoldbachDensityTransfer.mangoldtConvolution n := by
  unfold convX GoldbachDensityTransfer.mangoldtConvolution
  rw [Finset.sum_congr rfl fun m₁ _ => ts_coeff_inner X n m₁ hnX]
  have h1 : ∑ m ∈ Finset.Icc 1 X, ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (n - m) =
      ∑ m ∈ Finset.range (X + 1), ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (n - m) := by
    apply Finset.sum_subset
    · intro m hm
      have := Finset.mem_Icc.mp hm
      exact Finset.mem_range.mpr (by omega)
    · intro m hm hm'
      have hm0 : m = 0 := by
        by_contra hc
        exact hm' (Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hm; omega⟩)
      rw [hm0, ArithmeticFunction.map_zero, zero_mul]
  have h2 : ∑ m ∈ Finset.range (n + 1), ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (n - m) =
      ∑ m ∈ Finset.range (X + 1), ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (n - m) := by
    apply Finset.sum_subset
    · intro m hm
      exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hm; omega)
    · intro m _ hm'
      have hm0 : n - m = 0 := by
        have := Finset.mem_range.not.mp hm'
        omega
      rw [hm0, ArithmeticFunction.map_zero, mul_zero]
  rw [h1, ← h2]

/-- Exact Fourier coefficient of the sharp comb function. -/
theorem gs_coeff {X a q : ℕ} (hq : 1 ≤ q) {k : ℤ} {n : ℕ}
    (hn : (n : ℤ) = (a : ℤ) + (q : ℤ) * k) :
    ∫ α in (0 : ℝ)..1, GS X a q α * e (-((k : ℝ) * α)) = ((convX X n : ℝ) : ℂ) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hrew : ∀ α : ℝ, GS X a q α * e (-((k : ℝ) * α)) =
      ((1 / (q : ℝ) : ℝ) : ℂ) * ∑ j ∈ Finset.range q,
        PS X ((α + (j : ℝ)) / (q : ℝ)) ^ 2 * e (-((n : ℝ) * ((α + (j : ℝ)) / (q : ℝ)))) := by
    intro α; unfold GS
    rw [mul_assoc, Finset.sum_mul]
    apply congrArg (((1 / (q : ℝ) : ℝ) : ℂ) * ·)
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_assoc]
    apply congrArg (PS X ((α + (j : ℝ)) / (q : ℝ)) ^ 2 * ·)
    rw [← e_add]
    have hnR : (n : ℝ) = (a : ℝ) + (q : ℝ) * (k : ℝ) := by exact_mod_cast hn
    have harg : -((a : ℝ) * ((α + (j : ℝ)) / (q : ℝ))) + -((k : ℝ) * α) =
        -((n : ℝ) * ((α + (j : ℝ)) / (q : ℝ))) + ((k * (j : ℤ) : ℤ) : ℝ) := by
      push_cast; rw [hnR]; field_simp [hqpos.ne']; ring
    rw [harg, e_periodic]
  simp_rw [hrew]
  have hcont_j : ∀ j : ℕ, Continuous (fun α : ℝ => PS X ((α + (j : ℝ)) / (q : ℝ)) ^ 2 *
      e (-((n : ℝ) * ((α + (j : ℝ)) / (q : ℝ))))) := fun j =>
    (((ts_coeff_continuous_PS X).comp ((continuous_id.add continuous_const).div_const _)).pow 2).mul
      (continuous_e.comp (continuous_const.mul ((continuous_id.add continuous_const).div_const _)).neg)
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral_sum_finset _ _ 0 1 fun j _ => (hcont_j j).intervalIntegrable 0 1, Finset.mul_sum]
  have hsub : ∀ j : ℕ,
      ((1 / (q : ℝ) : ℝ) : ℂ) * ∫ α in (0 : ℝ)..1, PS X ((α + (j : ℝ)) / (q : ℝ)) ^ 2 *
        e (-((n : ℝ) * ((α + (j : ℝ)) / (q : ℝ)))) =
      ∫ t in ((j : ℝ) / (q : ℝ))..(((j + 1 : ℕ) : ℝ) / (q : ℝ)), PS X t ^ 2 * e (-((n : ℝ) * t)) := by
    intro j
    have hc1 := intervalIntegral.integral_comp_div
      (f := fun t : ℝ => PS X t ^ 2 * e (-((n : ℝ) * t))) (a := (j : ℝ)) (b := ((j + 1 : ℕ) : ℝ)) (c := (q : ℝ))
    have hc2 := intervalIntegral.integral_comp_add_right
      (f := fun y : ℝ => PS X (y / (q : ℝ)) ^ 2 * e (-((n : ℝ) * (y / (q : ℝ))))) (a := (0 : ℝ)) (b := 1) (j : ℝ)
    rw [zero_add, show (1 : ℝ) + (j : ℝ) = ((j + 1 : ℕ) : ℝ) by push_cast; ring] at hc2
    rw [← hc2, Complex.real_smul] at hc1
    have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hqpos.ne'
    rw [hc1 hqpos.ne', ← mul_assoc, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast,
      one_div_mul_cancel hqC, one_mul]
  rw [Finset.sum_congr rfl fun j _ => hsub j]
  have htele : ∑ j ∈ Finset.range q, ∫ t in ((j : ℝ) / (q : ℝ))..(((j + 1 : ℕ) : ℝ) / (q : ℝ)),
      PS X t ^ 2 * e (-((n : ℝ) * t)) = ∫ t in (0 : ℝ)..1, PS X t ^ 2 * e (-((n : ℝ) * t)) := by
    have hcont : Continuous (fun t : ℝ => PS X t ^ 2 * e (-((n : ℝ) * t))) :=
      ((ts_coeff_continuous_PS X).pow 2).mul (continuous_e.comp (continuous_const.mul continuous_id).neg)
    have hind : ∀ m : ℕ, ∑ j ∈ Finset.range m, ∫ t in ((j : ℝ) / (q : ℝ))..(((j + 1 : ℕ) : ℝ) / (q : ℝ)),
        PS X t ^ 2 * e (-((n : ℝ) * t)) =
          ∫ t in (0 : ℝ)..((m : ℝ) / (q : ℝ)), PS X t ^ 2 * e (-((n : ℝ) * t)) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih]
        exact intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable _ _)
          (hcont.intervalIntegrable _ _)
    rw [hind q, div_self hqpos.ne']
  rw [htele]
  let w (m : ℕ) : ℝ := ArithmeticFunction.vonMangoldt m
  have hexp : ∀ t : ℝ, PS X t ^ 2 * e (-((n : ℝ) * t)) =
      ∑ n₁ ∈ Finset.Icc 1 X, ∑ n₂ ∈ Finset.Icc 1 X,
        ((w n₁ * w n₂ : ℝ) : ℂ) * e ((((n₁ : ℤ) + (n₂ : ℤ) - (n : ℤ) : ℤ) : ℝ) * t) := fun t => by
    unfold PS; rw [sq, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n₁ _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n₂ _ => ?_
    have he : e ((n₁ : ℝ) * t) * e ((n₂ : ℝ) * t) * e (-((n : ℝ) * t)) =
        e ((((n₁ : ℤ) + (n₂ : ℤ) - (n : ℤ) : ℤ) : ℝ) * t) := by
      rw [← e_add, ← e_add]; apply congrArg e; push_cast; ring
    calc _ = ((w n₁ * w n₂ : ℝ) : ℂ) * (e ((n₁ : ℝ) * t) * e ((n₂ : ℝ) * t) * e (-((n : ℝ) * t))) := by
          dsimp only [w]; push_cast; ring
      _ = _ := by rw [he]
  have hint_term : ∀ n₁ n₂ : ℕ, IntervalIntegrable
      (fun t : ℝ => ((w n₁ * w n₂ : ℝ) : ℂ) * e ((((n₁ : ℤ) + (n₂ : ℤ) - (n : ℤ) : ℤ) : ℝ) * t))
        volume 0 1 := fun n₁ n₂ =>
    (continuous_const.mul (continuous_e.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 1
  simp_rw [hexp]
  rw [intervalIntegral_sum_finset _ _ 0 1 fun n₁ _ =>
    intervalIntegrable_sum_finset _ _ 0 1 fun n₂ _ => hint_term n₁ n₂]
  unfold convX; rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun n₁ _ => ?_
  rw [intervalIntegral_sum_finset _ _ 0 1 fun n₂ _ => hint_term n₁ n₂, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun n₂ _ => ?_
  set d : ℤ := (n₁ : ℤ) + (n₂ : ℤ) - (n : ℤ)
  have hd_eq : (fun t : ℝ => e ((((n₁ : ℤ) + (n₂ : ℤ) - (n : ℤ) : ℤ) : ℝ) * t)) =
      fun t : ℝ => e ((d : ℝ) * t) := rfl
  rw [intervalIntegral.integral_const_mul, hd_eq, integral_e_int d]
  have hiff : d = 0 ↔ n₁ + n₂ = n := by dsimp only [d]; omega
  by_cases h : n₁ + n₂ = n
  · rw [if_pos (hiff.mpr h), if_pos h, mul_one]
  · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h, mul_zero, Complex.ofReal_zero]

/-- Prime powers are negligible: the sharp convolution against the prime-only count. -/
theorem convX_kR : ∃ C : ℝ, 0 < C ∧ ∀ X n : ℕ, 1 ≤ n → n ≤ X →
    |convX X n - KcSq.kR n| ≤ C * (n : ℝ) ^ (3 / 4 : ℝ) := by
  obtain ⟨C, hC, H⟩ := KcSq.conv_sub_kR_bound
  refine ⟨C, hC, fun X n hn hnX => ?_⟩
  rw [ts_coeff_convX_eq X n hnX]
  exact H n hn

-- @@ ts_fourier

section ts_fourier_sec

open Complex Set Filter

lemma ts_fourier_continuous_PS (X : ℕ) : Continuous (PS X) := by
  unfold PS
  exact continuous_sum_finset _ _ fun n _ =>
    continuous_const.mul (continuous_e.comp (continuous_const.mul continuous_id))

lemma ts_fourier_PS_periodic (X : ℕ) (t : ℝ) (k : ℤ) : PS X (t + (k : ℝ)) = PS X t := by
  unfold PS
  refine Finset.sum_congr rfl fun n _ => ?_
  congr 1
  rw [mul_add, ← Int.cast_natCast n, ← Int.cast_mul, e_periodic]

lemma ts_fourier_integral_PS_sq_le {X : ℕ} (hX : 2 ≤ X) :
    ∫ t in (0 : ℝ)..1, ‖PS X t‖ ^ 2 ≤ 6 * (X : ℝ) * Real.log (X : ℝ) := by
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hlog_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ X by omega))
  let w (n : ℕ) : ℝ := ArithmeticFunction.vonMangoldt n
  have hexp : ∀ t : ℝ, ‖PS X t‖ ^ 2 =
      (∑ n₁ ∈ Finset.Icc 1 X, ∑ n₂ ∈ Finset.Icc 1 X,
        ((w n₁ * w n₂ : ℝ) : ℂ) * e ((((n₁ : ℤ) - (n₂ : ℤ) : ℤ) : ℝ) * t)).re := by
    intro t
    have h1 : ((‖PS X t‖ ^ 2 : ℝ) : ℂ) = PS X t * starRingEnd ℂ (PS X t) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    have hre : ‖PS X t‖ ^ 2 = (PS X t * starRingEnd ℂ (PS X t)).re := by rw [← h1, Complex.ofReal_re]
    rw [hre]
    congr 1
    unfold PS
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n₂ _ => ?_
    rw [map_mul, Complex.conj_ofReal, ← e_neg]
    have he : e ((n₁ : ℝ) * t) * e (-((n₂ : ℝ) * t)) = e ((((n₁ : ℤ) - (n₂ : ℤ) : ℤ) : ℝ) * t) := by
      rw [← e_add]; congr 1; push_cast; ring
    have hw1 : ((ArithmeticFunction.vonMangoldt n₁ : ℝ) : ℂ) = ((w n₁ : ℝ) : ℂ) := rfl
    have hw2 : ((ArithmeticFunction.vonMangoldt n₂ : ℝ) : ℂ) = ((w n₂ : ℝ) : ℂ) := rfl
    rw [hw1, hw2]
    calc (((w n₁ : ℝ) : ℂ) * e ((n₁ : ℝ) * t)) * (((w n₂ : ℝ) : ℂ) * e (-((n₂ : ℝ) * t)))
        = (((w n₁ : ℝ) : ℂ) * ((w n₂ : ℝ) : ℂ)) * (e ((n₁ : ℝ) * t) * e (-((n₂ : ℝ) * t))) := by ring
      _ = ((w n₁ * w n₂ : ℝ) : ℂ) * e ((((n₁ : ℤ) - (n₂ : ℤ) : ℤ) : ℝ) * t) := by rw [← Complex.ofReal_mul, he]
  have hparseval : ∫ t in (0 : ℝ)..1, ‖PS X t‖ ^ 2 = ∑ n ∈ Finset.Icc 1 X, (w n) ^ 2 := by
    have hintC : ∀ n₁ n₂ : ℕ, IntervalIntegrable
        (fun t : ℝ => ((w n₁ * w n₂ : ℝ) : ℂ) * e ((((n₁ : ℤ) - (n₂ : ℤ) : ℤ) : ℝ) * t)) volume 0 1 := fun n₁ n₂ =>
      (continuous_const.mul (continuous_e.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 1
    have hsum_int : IntervalIntegrable
        (fun t : ℝ => ∑ n₁ ∈ Finset.Icc 1 X, ∑ n₂ ∈ Finset.Icc 1 X,
          ((w n₁ * w n₂ : ℝ) : ℂ) * e ((((n₁ : ℤ) - (n₂ : ℤ) : ℤ) : ℝ) * t)) volume 0 1 :=
      intervalIntegrable_sum_finset _ _ 0 1 fun n₁ _ => intervalIntegrable_sum_finset _ _ 0 1 fun n₂ _ => hintC n₁ n₂
    simp_rw [hexp]
    have hclm := ContinuousLinearMap.intervalIntegral_comp_comm Complex.reCLM hsum_int
    change ∫ t in (0 : ℝ)..1, Complex.reCLM _ = _
    rw [hclm, intervalIntegral_sum_finset _ _ 0 1 (fun n₁ _ => intervalIntegrable_sum_finset _ _ 0 1 fun n₂ _ => hintC n₁ n₂)]
    have hinner : ∀ n₁ ∈ Finset.Icc 1 X,
        (∫ t in (0 : ℝ)..1, ∑ n₂ ∈ Finset.Icc 1 X,
          ((w n₁ * w n₂ : ℝ) : ℂ) * e ((((n₁ : ℤ) - (n₂ : ℤ) : ℤ) : ℝ) * t)) = (((w n₁) ^ 2 : ℝ) : ℂ) := by
      intro n₁ hn₁
      rw [intervalIntegral_sum_finset _ _ 0 1 (fun n₂ _ => hintC n₁ n₂)]
      rw [Finset.sum_eq_single n₁]
      · rw [intervalIntegral.integral_const_mul, integral_e_int ((n₁ : ℤ) - (n₁ : ℤ)), sub_self, if_pos rfl]
        simp [sq]
      · intro n₂ _ hne
        rw [intervalIntegral.integral_const_mul, integral_e_int ((n₁ : ℤ) - (n₂ : ℤ)),
          if_neg (sub_ne_zero.mpr (by exact_mod_cast hne.symm)), mul_zero]
      · intro h; exact absurd hn₁ h
    rw [Finset.sum_congr rfl hinner]
    change (∑ n ∈ Finset.Icc 1 X, (((w n) ^ 2 : ℝ) : ℂ)).re = _
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun n _ => Complex.ofReal_re _
  rw [hparseval]
  calc ∑ n ∈ Finset.Icc 1 X, (w n) ^ 2
      ≤ ∑ n ∈ Finset.Icc 1 X, (ArithmeticFunction.vonMangoldt n) ^ 2 := le_rfl
    _ ≤ ∑ n ∈ Finset.Icc 1 X, Real.log (X : ℝ) * ArithmeticFunction.vonMangoldt n := by
        refine Finset.sum_le_sum fun n hn => ?_
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
        have hnX : (n : ℝ) ≤ (X : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).2
        have hv : ArithmeticFunction.vonMangoldt n ≤ Real.log (X : ℝ) :=
          ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log (by linarith) hnX)
        have h3 : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
        nlinarith only [hv, h3]
    _ = Real.log (X : ℝ) * ∑ n ∈ Finset.Icc 1 X, ArithmeticFunction.vonMangoldt n := (Finset.mul_sum _ _ _).symm
    _ ≤ Real.log (X : ℝ) * (6 * (X : ℝ)) := mul_le_mul_of_nonneg_left (chebyshev_psi_le X) hlog_nn
    _ = 6 * (X : ℝ) * Real.log (X : ℝ) := by ring

lemma ts_fourier_continuous_GS (X a q : ℕ) : Continuous (GS X a q) := by
  unfold GS
  refine continuous_const.mul (continuous_sum_finset _ _ fun j _ => ?_)
  exact (((ts_fourier_continuous_PS X).comp ((continuous_id.add continuous_const).div_const _)).pow 2).mul
    (continuous_e.comp (continuous_const.mul ((continuous_id.add continuous_const).div_const _)).neg)

lemma ts_fourier_GS_periodic (X a q : ℕ) (hq : 1 ≤ q) (α : ℝ) : GS X a q (α + 1) = GS X a q α := by
  unfold GS; apply congrArg (((1 / (q : ℝ) : ℝ) : ℂ) * ·)
  have h1 : ∀ j : ℕ, (α + 1 + (j : ℝ)) / (q : ℝ) = (α + ((j + 1 : ℕ) : ℝ)) / (q : ℝ) := fun j => by
    push_cast; ring
  simp_rw [h1]
  have hshift := Finset.sum_range_succ' (fun j => PS X ((α + (j : ℝ)) / (q : ℝ)) ^ 2 *
    e (-((a : ℝ) * ((α + (j : ℝ)) / (q : ℝ))))) q
  have hshift2 := Finset.sum_range_succ (fun j => PS X ((α + (j : ℝ)) / (q : ℝ)) ^ 2 *
    e (-((a : ℝ) * ((α + (j : ℝ)) / (q : ℝ))))) q
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  have htop : PS X ((α + (q : ℝ)) / (q : ℝ)) ^ 2 * e (-((a : ℝ) * ((α + (q : ℝ)) / (q : ℝ)))) =
      PS X ((α + (0 : ℕ)) / (q : ℝ)) ^ 2 * e (-((a : ℝ) * ((α + (0 : ℕ)) / (q : ℝ)))) := by
    have harg : (α + (q : ℝ)) / (q : ℝ) = α / (q : ℝ) + (1 : ℤ) := by
      push_cast; field_simp [hqR]
    rw [harg, ts_fourier_PS_periodic X (α / (q : ℝ)) 1, mul_add, neg_add, e_add]
    have ha1 : e (-((a : ℝ) * (1 : ℤ))) = 1 := by
      rw [show -((a : ℝ) * ((1 : ℤ) : ℝ)) = ((-(a : ℤ) : ℤ) : ℝ) by push_cast; ring, e_int]
    rw [ha1, mul_one]; simp
  rw [htop] at hshift2
  -- Wait: hshift has ∑_{j<q} f(j+1) + f(0) = ∑_{j<q+1} f(j) = ∑_{j<q} f(j) + f(q) = ∑_{j<q} f(j) + f(0)!
  have hfin : (∑ j ∈ Finset.range q, PS X ((α + ((j + 1 : ℕ) : ℝ)) / (q : ℝ)) ^ 2 *
        e (-((a : ℝ) * ((α + ((j + 1 : ℕ) : ℝ)) / (q : ℝ))))) +
      PS X ((α + (0 : ℕ)) / (q : ℝ)) ^ 2 * e (-((a : ℝ) * ((α + (0 : ℕ)) / (q : ℝ)))) =
      (∑ j ∈ Finset.range q, PS X ((α + (j : ℝ)) / (q : ℝ)) ^ 2 *
        e (-((a : ℝ) * ((α + (j : ℝ)) / (q : ℝ))))) +
      PS X ((α + (0 : ℕ)) / (q : ℝ)) ^ 2 * e (-((a : ℝ) * ((α + (0 : ℕ)) / (q : ℝ)))) := by
    rw [← hshift, hshift2]
  exact add_right_cancel hfin

/-- `L^1` upper bound on `GS`: `∫_0^1 ‖GS X a q α‖ dα ≤ 6 X log X`. -/
lemma ts_fourier_integral_GS_norm_le {X a q : ℕ} (hX : 2 ≤ X) (hq : 1 ≤ q) :
    ∫ α in (0 : ℝ)..1, ‖GS X a q α‖ ≤ 6 * (X : ℝ) * Real.log (X : ℝ) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hpt : ∀ α : ℝ, ‖GS X a q α‖ ≤ (1 / (q : ℝ)) * ∑ j ∈ Finset.range q, ‖PS X ((α + (j : ℝ)) / (q : ℝ))‖ ^ 2 := by
    intro α; unfold GS
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)) (by positivity)
    rw [norm_mul, norm_pow, norm_e, mul_one]
  have hcont_j : ∀ j : ℕ, Continuous (fun α : ℝ => ‖PS X ((α + (j : ℝ)) / (q : ℝ))‖ ^ 2) := fun j =>
    ((ts_fourier_continuous_PS X).comp ((continuous_id.add continuous_const).div_const _)).norm.pow 2
  have hmono := intervalIntegral.integral_mono_on (zero_le_one)
    ((ts_fourier_continuous_GS X a q).norm.intervalIntegrable 0 1)
    ((intervalIntegrable_sum_finset _ _ 0 1 fun j _ => (hcont_j j).intervalIntegrable 0 1).const_mul _)
    (fun α _ => hpt α)
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral_sum_finset _ _ 0 1 fun j _ => (hcont_j j).intervalIntegrable 0 1] at hmono
  have hsub : ∀ j : ℕ,
      (1 / (q : ℝ)) * ∫ α in (0 : ℝ)..1, ‖PS X ((α + (j : ℝ)) / (q : ℝ))‖ ^ 2 =
      ∫ t in ((j : ℝ) / (q : ℝ))..(((j + 1 : ℕ) : ℝ) / (q : ℝ)), ‖PS X t‖ ^ 2 := by
    intro j
    have hc1 := intervalIntegral.integral_comp_div (f := fun t : ℝ => ‖PS X t‖ ^ 2) (a := (j : ℝ)) (b := ((j + 1 : ℕ) : ℝ)) (c := (q : ℝ))
    have hc2 := intervalIntegral.integral_comp_add_right (f := fun y : ℝ => ‖PS X (y / (q : ℝ))‖ ^ 2) (a := (0 : ℝ)) (b := 1) (j : ℝ)
    rw [zero_add, show (1 : ℝ) + (j : ℝ) = ((j + 1 : ℕ) : ℝ) by push_cast; ring] at hc2
    rw [← hc2, smul_eq_mul] at hc1
    rw [hc1 hqpos.ne', ← mul_assoc, one_div_mul_cancel hqpos.ne', one_mul]
  rw [Finset.mul_sum, Finset.sum_congr rfl fun j _ => hsub j] at hmono
  have htele : ∑ j ∈ Finset.range q, ∫ t in ((j : ℝ) / (q : ℝ))..(((j + 1 : ℕ) : ℝ) / (q : ℝ)), ‖PS X t‖ ^ 2 =
      ∫ t in (0 : ℝ)..1, ‖PS X t‖ ^ 2 := by
    have hind : ∀ m : ℕ, ∑ j ∈ Finset.range m, ∫ t in ((j : ℝ) / (q : ℝ))..(((j + 1 : ℕ) : ℝ) / (q : ℝ)), ‖PS X t‖ ^ 2 =
        ∫ t in (0 : ℝ)..((m : ℝ) / (q : ℝ)), ‖PS X t‖ ^ 2 := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih]
        exact intervalIntegral.integral_add_adjacent_intervals
          (((ts_fourier_continuous_PS X).norm.pow 2).intervalIntegrable _ _)
          (((ts_fourier_continuous_PS X).norm.pow 2).intervalIntegrable _ _)
    rw [hind q, div_self hqpos.ne']
  rw [htele] at hmono
  exact hmono.trans (ts_fourier_integral_PS_sq_le hX)

lemma ts_fourier_continuous_VS (X : ℕ) : Continuous (VS X) := by
  unfold VS e; fun_prop

lemma ts_fourier_norm_VS_le_X (X : ℕ) (θ : ℝ) : ‖VS X θ‖ ≤ (X : ℝ) := by
  unfold VS
  calc ‖∑ n ∈ Finset.Icc 1 X, e ((n : ℝ) * θ)‖
      ≤ ∑ n ∈ Finset.Icc 1 X, ‖e ((n : ℝ) * θ)‖ := norm_sum_le _ _
    _ = ∑ _n ∈ Finset.Icc 1 X, (1 : ℝ) := Finset.sum_congr rfl fun n _ => norm_e _
    _ = (X : ℝ) := by simp

lemma ts_fourier_integral_VS_sq_le (X : ℕ) :
    ∫ θ in (0 : ℝ)..1, ‖VS X θ‖ ^ 2 ≤ (X : ℝ) := by
  have hceq :
      (((∫ θ in (0 : ℝ)..1, ‖VS X θ‖ ^ 2 : ℝ) : ℂ)) =
      ∑ _n ∈ Finset.Icc 1 X, (1 : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    have hpt : ∀ θ : ℝ, ((‖VS X θ‖ ^ 2 : ℝ) : ℂ) =
        ∑ n₁ ∈ Finset.Icc 1 X, ∑ n₂ ∈ Finset.Icc 1 X,
          e (((((n₁ : ℤ) - (n₂ : ℤ) : ℤ) : ℝ)) * θ) := by
      intro θ
      rw [Complex.ofReal_pow, ← Complex.mul_conj']
      unfold VS
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n₂ _ => ?_
      rw [← e_neg, ← e_add]; congr 1; push_cast; ring
    simp_rw [hpt]
    have hint1 : ∀ n₁ ∈ Finset.Icc 1 X, IntervalIntegrable
        (fun θ : ℝ => ∑ n₂ ∈ Finset.Icc 1 X,
          e (((((n₁ : ℤ) - (n₂ : ℤ) : ℤ) : ℝ)) * θ)) volume 0 1 := fun n₁ _ =>
      (by unfold e; fun_prop : Continuous fun θ : ℝ => ∑ n₂ ∈ Finset.Icc 1 X,
          e (((((n₁ : ℤ) - (n₂ : ℤ) : ℤ) : ℝ)) * θ)).intervalIntegrable 0 1
    rw [intervalIntegral_sum_finset _ _ 0 1 hint1]
    refine Finset.sum_congr rfl fun n₁ hn₁ => ?_
    have hint2 : ∀ n₂ ∈ Finset.Icc 1 X, IntervalIntegrable
        (fun θ : ℝ => e (((((n₁ : ℤ) - (n₂ : ℤ) : ℤ) : ℝ)) * θ)) volume 0 1 := fun n₂ _ =>
      (by unfold e; fun_prop : Continuous fun θ : ℝ =>
          e (((((n₁ : ℤ) - (n₂ : ℤ) : ℤ) : ℝ)) * θ)).intervalIntegrable 0 1
    rw [intervalIntegral_sum_finset _ _ 0 1 hint2]
    simp_rw [integral_e_int]
    rw [Finset.sum_eq_single n₁]
    · simp
    · intro n₂ _ hne; rw [if_neg (by omega)]
    · intro hnot; exact absurd hn₁ hnot
  have hreal := congrArg Complex.re hceq
  simp only [Complex.ofReal_re, Complex.re_sum, Complex.one_re] at hreal
  rw [hreal]
  simp

lemma ts_fourier_continuous_MS (X a q c r : ℕ) : Continuous (MS X a q c r) := by
  unfold MS
  refine continuous_const.mul (continuous_sum_finset _ _ fun j _ => ?_)
  exact (continuous_const.mul (((ts_fourier_continuous_VS X).comp (continuous_id.div_const _)).pow 2)).mul
    (continuous_e.comp (continuous_const.mul (continuous_const.add (continuous_id.div_const _))).neg)

/-- Piecewise major-arc function on `[-1/(Q+1), 1 - 1/(Q+1))`. -/
lemma ts_fourier_GMS_periodic (X a q Q : ℕ) (α : ℝ) : GMS X a q Q (α + 1) = GMS X a q Q α := by
  unfold GMS
  have hfl : ⌊(α + 1) + 1 / ((Q : ℝ) + 1)⌋ = ⌊α + 1 / ((Q : ℝ) + 1)⌋ + 1 := by
    rw [show (α + 1) + 1 / ((Q : ℝ) + 1) = (α + 1 / ((Q : ℝ) + 1)) + (1 : ℤ) by push_cast; ring,
      Int.floor_add_intCast]
  rw [hfl]; push_cast; congr 1; ring

lemma ts_fourier_GMS_eq_base_of_mem {X a q Q : ℕ} {α : ℝ}
    (h1 : -(1 / ((Q : ℝ) + 1)) ≤ α) (h2 : α < 1 - 1 / ((Q : ℝ) + 1)) :
    GMS X a q Q α = GMSbase X a q Q α := by
  unfold GMS
  have hfl : ⌊α + 1 / ((Q : ℝ) + 1)⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨by linarith, by linarith⟩
  rw [hfl]; simp

/-- Helper: on each Farey arc `t`, `GMSbase` equals `MS` on `Set.Ico t.2.2.1 t.2.2.2`. -/
lemma ts_fourier_GMSbase_eq_on_arc {X a q Q : ℕ} (hQ : 1 ≤ Q) {t : ℕ × ℕ × ℝ × ℝ} (ht : t ∈ fareyArcs Q)
    {α : ℝ} (hα : α ∈ Set.Ico t.2.2.1 t.2.2.2) :
    GMSbase X a q Q α = MS X a q t.1 t.2.1 (α - (t.1 : ℝ) / (t.2.1 : ℝ)) := by
  have hp := fareyArcs_props hQ
  -- Because fareyArcs Q is a contiguous chain of strictly increasing intervals (R_i - L_i > 0), the Ico's are pairwise disjoint!
  have hpos_len : ∀ u ∈ fareyArcs Q, u.2.2.1 < u.2.2.2 := fun u hu => by
    have hv := hp.valid u hu
    have hu1 : (0 : ℝ) < (u.2.1 : ℝ) := by exact_mod_cast hv.1
    have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
    have h1 : (0 : ℝ) < 1 / (2 * (u.2.1 : ℝ) * (Q : ℝ)) := by positivity
    linarith [hv.2.2.2.2.1, hv.2.2.2.2.2.2.1]
  have hdisj : (fareyArcs Q).Pairwise (fun u v => u.2.2.2 ≤ v.2.2.1) := by
    have haux : ∀ L : List (ℕ × ℕ × ℝ × ℝ),
        (∀ u ∈ L, u.2.2.1 < u.2.2.2) → L.IsChain (fun u v => u.2.2.2 = v.2.2.1) →
        L.Pairwise (fun u v => u.2.2.2 ≤ v.2.2.1) := by
      intro L
      induction L with
      | nil => intro _ _; exact List.Pairwise.nil
      | cons u us ih =>
        intro hpl hc
        cases us with
        | nil => simp
        | cons v vs =>
          have hrel := List.isChain_cons_cons.mp hc
          have hpw := ih (fun w hw => hpl w (List.mem_cons_of_mem _ hw)) hrel.2
          rw [List.pairwise_cons]
          refine ⟨fun w hw => ?_, hpw⟩
          rcases List.mem_cons.mp hw with rfl | hws
          · exact le_of_eq hrel.1
          · have hvw := (List.pairwise_cons.mp hpw).1 w hws
            have hv := hpl v (List.mem_cons_of_mem _ List.mem_cons_self)
            linarith [hrel.1]
    exact haux (fareyArcs Q) hpos_len hp.chain
  -- General list sum of pairwise-disjoint indicators equals the unique matching term!
  have hsum_single : ∀ (L : List (ℕ × ℕ × ℝ × ℝ)),
      L.Pairwise (fun u v => u.2.2.2 ≤ v.2.2.1) →
      ∀ u ∈ L, α ∈ Set.Ico u.2.2.1 u.2.2.2 →
      (L.map fun v => (Set.Ico v.2.2.1 v.2.2.2).indicator (fun x => MS X a q v.1 v.2.1 (x - (v.1 : ℝ) / (v.2.1 : ℝ))) α).sum =
        MS X a q u.1 u.2.1 (α - (u.1 : ℝ) / (u.2.1 : ℝ)) := by
    intro L
    induction L with
    | nil => intro _ _ hu; simp at hu
    | cons v vs ih =>
      intro hpw u hu hαu
      have hpw_c := List.pairwise_cons.mp hpw
      simp only [List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp hu with rfl | huvs
      · rw [Set.indicator_of_mem hαu]
        have htail0 : (vs.map fun w => (Set.Ico w.2.2.1 w.2.2.2).indicator
            (fun x => MS X a q w.1 w.2.1 (x - (w.1 : ℝ) / (w.2.1 : ℝ))) α).sum = 0 := by
          refine List.sum_eq_zero fun z hz => ?_
          obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz
          have hvw := hpw_c.1 w hw
          exact Set.indicator_of_notMem (fun hmem => by linarith [hαu.2, hmem.1]) _
        rw [htail0, add_zero]
      · have hvu := hpw_c.1 u huvs
        rw [Set.indicator_of_notMem (fun hmem => by linarith [hmem.2, hαu.1]), zero_add]
        exact ih hpw_c.2 u huvs hαu
  exact hsum_single (fareyArcs Q) hdisj t ht hα

/-- `L^1` upper bound on `GMS` over a period (zero `log log q` loss!): `≤ 12 X log X`. -/
lemma ts_fourier_integral_GMS_norm_le {X a q Q : ℕ} (hX : 2 ≤ X) (hq : 1 ≤ q) (hQ : 1 ≤ Q) (hqQX : q * Q ≤ X) :
    ∫ α in (-(1 / ((Q : ℝ) + 1)))..(1 - 1 / ((Q : ℝ) + 1)), ‖GMS X a q Q α‖ ≤
      12 * (X : ℝ) * Real.log (X : ℝ) := by
  have hp := fareyArcs_props hQ
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  -- Integral of ‖GMS‖ over [-1/(Q+1), 1 - 1/(Q+1)] = sum over Farey arcs of ∫_{L_i}^{R_i} ‖MS‖!
  have harc_eq : ∀ t ∈ fareyArcs Q,
      ∫ α in t.2.2.1..t.2.2.2, ‖GMS X a q Q α‖ =
      ∫ α in t.2.2.1..t.2.2.2, ‖MS X a q t.1 t.2.1 (α - (t.1 : ℝ) / (t.2.1 : ℝ))‖ := by
    intro t ht
    have hv := hp.valid t ht
    have hlt : t.2.2.1 ≤ t.2.2.2 := by
      have : (0 : ℝ) < 1 / (2 * (t.2.1 : ℝ) * (Q : ℝ)) := by
        have : (0 : ℝ) < (t.2.1 : ℝ) := by exact_mod_cast hv.1
        have : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
        positivity
      linarith [hv.2.2.2.2.1, hv.2.2.2.2.2.2.1]
    refine intervalIntegral.integral_congr_ae ?_
    have hne : ∀ᵐ α ∂volume, α ≠ t.2.2.2 := by rw [ae_iff]; simp
    filter_upwards [hne] with α hne' hα
    rw [Set.uIoc_of_le hlt] at hα
    have hmem : α ∈ Set.Ico t.2.2.1 t.2.2.2 := ⟨hα.1.le, lt_of_le_of_ne hα.2 hne'⟩
    have hlow : -(1 / ((Q : ℝ) + 1)) ≤ α := hv.2.2.2.2.2.2.2.2.1.trans hmem.1
    have hhi : α < 1 - 1 / ((Q : ℝ) + 1) := lt_of_lt_of_le hmem.2 hv.2.2.2.2.2.2.2.2.2
    rw [ts_fourier_GMS_eq_base_of_mem hlow hhi, ts_fourier_GMSbase_eq_on_arc hQ ht hmem]
  have harc_int : ∀ t ∈ fareyArcs Q, IntervalIntegrable (fun α => ‖GMS X a q Q α‖) volume t.2.2.1 t.2.2.2 := by
    intro t ht
    have hv := hp.valid t ht
    have hlt : t.2.2.1 ≤ t.2.2.2 := by
      have : (0 : ℝ) < 1 / (2 * (t.2.1 : ℝ) * (Q : ℝ)) := by
        have : (0 : ℝ) < (t.2.1 : ℝ) := by exact_mod_cast hv.1
        have : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
        positivity
      linarith [hv.2.2.2.2.1, hv.2.2.2.2.2.2.1]
    have hcont : IntervalIntegrable (fun α => ‖MS X a q t.1 t.2.1 (α - (t.1 : ℝ) / (t.2.1 : ℝ))‖) volume t.2.2.1 t.2.2.2 :=
      (((ts_fourier_continuous_MS X a q t.1 t.2.1).comp (continuous_id.sub continuous_const)).norm).intervalIntegrable _ _
    refine hcont.congr_ae ?_
    have hne : ∀ᵐ α ∂volume, α ≠ t.2.2.2 := by rw [ae_iff]; simp
    rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [hne] with α hne' hα
    rw [Set.uIoc_of_le hlt] at hα
    have hmem : α ∈ Set.Ico t.2.2.1 t.2.2.2 := ⟨hα.1.le, lt_of_le_of_ne hα.2 hne'⟩
    rw [ts_fourier_GMS_eq_base_of_mem (hv.2.2.2.2.2.2.2.2.1.trans hmem.1) (lt_of_lt_of_le hmem.2 hv.2.2.2.2.2.2.2.2.2),
      ts_fourier_GMSbase_eq_on_arc hQ ht hmem]
  rw [integral_eq_list_sum_of_chain (fun α => ‖GMS X a q Q α‖) (fareyArcs Q) _ _
    harc_int hp.nonempty hp.head_left hp.last_right hp.chain]
  -- Bound each arc integral by (∑_{j<q} combCoef^2) * X!
  have harc_bd : ∀ t ∈ fareyArcs Q,
      ∫ α in t.2.2.1..t.2.2.2, ‖GMS X a q Q α‖ ≤
      (∑ j ∈ Finset.range q, (combCoef q t.2.1 t.1 j) ^ 2) * (X : ℝ) := by
    intro t ht
    rw [harc_eq t ht]
    have hv := hp.valid t ht
    have hL_le_R : t.2.2.1 ≤ t.2.2.2 := by
      have : (0 : ℝ) < 1 / (2 * (t.2.1 : ℝ) * (Q : ℝ)) := by
        have : (0 : ℝ) < (t.2.1 : ℝ) := by exact_mod_cast hv.1
        have : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
        positivity
      linarith [hv.2.2.2.2.1, hv.2.2.2.2.2.2.1]
    have hpt : ∀ α : ℝ, ‖MS X a q t.1 t.2.1 (α - (t.1 : ℝ) / (t.2.1 : ℝ))‖ ≤
        (1 / (q : ℝ)) * (∑ j ∈ Finset.range q, (combCoef q t.2.1 t.1 j) ^ 2) *
          ‖VS X ((α - (t.1 : ℝ) / (t.2.1 : ℝ)) / (q : ℝ))‖ ^ 2 := by
      intro α; unfold MS
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have htri : ‖∑ j ∈ Finset.range q, (((combCoef q t.2.1 t.1 j) ^ 2 : ℝ) : ℂ) *
            VS X ((α - (t.1 : ℝ) / (t.2.1 : ℝ)) / (q : ℝ)) ^ 2 *
            e (-((a : ℝ) * ((((t.1 + t.2.1 * j : ℕ) : ℝ) / ((q * t.2.1 : ℕ) : ℝ)) + (α - (t.1 : ℝ) / (t.2.1 : ℝ)) / (q : ℝ))))‖ ≤
          (∑ j ∈ Finset.range q, (combCoef q t.2.1 t.1 j) ^ 2) * ‖VS X ((α - (t.1 : ℝ) / (t.2.1 : ℝ)) / (q : ℝ))‖ ^ 2 := by
        refine (norm_sum_le _ _).trans ?_
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun j _ => ?_
        rw [norm_mul, norm_mul, norm_e, mul_one, norm_pow, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
      have hmul := mul_le_mul_of_nonneg_left htri (show (0 : ℝ) ≤ 1 / (q : ℝ) by positivity)
      linarith
    have hv_cont : Continuous (fun α : ℝ => ‖VS X ((α - (t.1 : ℝ) / (t.2.1 : ℝ)) / (q : ℝ))‖ ^ 2) :=
      ((ts_fourier_continuous_VS X).comp ((continuous_id.sub continuous_const).div_const _)).norm.pow 2
    have hmono := intervalIntegral.integral_mono_on hL_le_R
      ((((ts_fourier_continuous_MS X a q t.1 t.2.1).comp (continuous_id.sub continuous_const)).norm).intervalIntegrable t.2.2.1 t.2.2.2 (μ := volume))
      ((hv_cont.intervalIntegrable t.2.2.1 t.2.2.2 (μ := volume)).const_mul _)
      (fun α _ => hpt α)
    rw [intervalIntegral.integral_const_mul] at hmono
    -- Substitute θ = (α - c/r) / q (interval length ≤ 1 / (q * r * Q) * 2 ≤ 1!)
    have hsub : (1 / (q : ℝ)) * ∫ α in t.2.2.1..t.2.2.2, ‖VS X ((α - (t.1 : ℝ) / (t.2.1 : ℝ)) / (q : ℝ))‖ ^ 2 ≤ (X : ℝ) := by
      have hc1 := intervalIntegral.integral_comp_sub_right
        (f := fun β : ℝ => ‖VS X (β / (q : ℝ))‖ ^ 2) (a := t.2.2.1) (b := t.2.2.2) ((t.1 : ℝ) / (t.2.1 : ℝ))
      have hc2 := intervalIntegral.integral_comp_div
        (f := fun θ : ℝ => ‖VS X θ‖ ^ 2)
        (a := t.2.2.1 - (t.1 : ℝ) / (t.2.1 : ℝ)) (b := t.2.2.2 - (t.1 : ℝ) / (t.2.1 : ℝ)) (c := (q : ℝ))
      rw [hc1, hc2 hqpos.ne', smul_eq_mul, ← mul_assoc, one_div_mul_cancel hqpos.ne', one_mul]
      have hlen_le : (t.2.2.2 - (t.1 : ℝ) / (t.2.1 : ℝ)) / (q : ℝ) ≤
          (t.2.2.1 - (t.1 : ℝ) / (t.2.1 : ℝ)) / (q : ℝ) + 1 := by
        have hlen1 : t.2.2.2 - t.2.2.1 ≤ 1 := by linarith [hv.2.2.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2.2]
        have hq1R : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
        rw [show (t.2.2.1 - (t.1 : ℝ) / (t.2.1 : ℝ)) / (q : ℝ) + 1 =
          ((t.2.2.1 - (t.1 : ℝ) / (t.2.1 : ℝ)) + (q : ℝ)) / (q : ℝ) by field_simp [hqpos.ne']]
        exact div_le_div_of_nonneg_right (by linarith) hqpos.le
      have hlo_le_hi : (t.2.2.1 - (t.1 : ℝ) / (t.2.1 : ℝ)) / (q : ℝ) ≤ (t.2.2.2 - (t.1 : ℝ) / (t.2.1 : ℝ)) / (q : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) hqpos.le
      have hv_per : Function.Periodic (fun θ : ℝ => ‖VS X θ‖ ^ 2) 1 := fun θ => by
        dsimp only; apply congrArg (fun z : ℂ => ‖z‖ ^ 2); unfold VS
        refine Finset.sum_congr rfl fun n _ => by rw [mul_add, mul_one, ← Int.cast_natCast n, e_periodic]
      calc _ ≤ ∫ θ in ((t.2.2.1 - (t.1 : ℝ) / (t.2.1 : ℝ)) / (q : ℝ))..
              (((t.2.2.1 - (t.1 : ℝ) / (t.2.1 : ℝ)) / (q : ℝ)) + 1), ‖VS X θ‖ ^ 2 :=
            intervalIntegral.integral_mono_interval le_rfl hlo_le_hi hlen_le
              (Filter.Eventually.of_forall fun _ => sq_nonneg _) (((ts_fourier_continuous_VS X).norm.pow 2).intervalIntegrable _ _)
        _ = ∫ θ in (0 : ℝ)..1, ‖VS X θ‖ ^ 2 := by rw [hv_per.intervalIntegral_add_eq _ 0, zero_add]
        _ ≤ (X : ℝ) := ts_fourier_integral_VS_sq_le X
    calc _ ≤ (1 / (q : ℝ)) * (∑ j ∈ Finset.range q, (combCoef q t.2.1 t.1 j) ^ 2) *
              ∫ α in t.2.2.1..t.2.2.2, ‖VS X ((α - (t.1 : ℝ) / (t.2.1 : ℝ)) / (q : ℝ))‖ ^ 2 := hmono
      _ = (∑ j ∈ Finset.range q, (combCoef q t.2.1 t.1 j) ^ 2) *
            ((1 / (q : ℝ)) * ∫ α in t.2.2.1..t.2.2.2, ‖VS X ((α - (t.1 : ℝ) / (t.2.1 : ℝ)) / (q : ℝ))‖ ^ 2) := by ring
      _ ≤ (∑ j ∈ Finset.range q, (combCoef q t.2.1 t.1 j) ^ 2) * (X : ℝ) :=
          mul_le_mul_of_nonneg_left hsub (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  -- Sum over all Farey arcs and apply disjoint-prime injection u * r ≤ q * Q ≤ X!
  have hlist_sum_le :
      ((fareyArcs Q).map fun t => ∫ α in t.2.2.1..t.2.2.2, ‖GMS X a q Q α‖).sum ≤
      ((fareyArcs Q).map fun t => (∑ j ∈ Finset.range q, (combCoef q t.2.1 t.1 j) ^ 2) * (X : ℝ)).sum := by
    have haux : ∀ (L : List (ℕ × ℕ × ℝ × ℝ)) (f g : ℕ × ℕ × ℝ × ℝ → ℝ),
        (∀ t ∈ L, f t ≤ g t) → (L.map f).sum ≤ (L.map g).sum := by
      intro L f g hle
      induction L with
      | nil => simp
      | cons t ts ih =>
        simp only [List.map_cons, List.sum_cons]
        linarith [hle t List.mem_cons_self, ih fun u hu => hle u (List.mem_cons_of_mem _ hu)]
    exact haux (fareyArcs Q) _ _ harc_bd
  refine hlist_sum_le.trans ?_
  -- Convert list sum to Finset sum over reduced fractions (c, r) with 1 ≤ r ≤ Q, c < r, Coprime c r!
  let CR : Finset (ℕ × ℕ) := (Finset.range (Q + 1) ×ˢ Finset.Icc 1 Q).filter (fun p => p.1 < p.2 ∧ Nat.Coprime p.1 p.2)
  have hlist_to_finset :
      ((fareyArcs Q).map fun t => (∑ j ∈ Finset.range q, (combCoef q t.2.1 t.1 j) ^ 2) * (X : ℝ)).sum =
      (∑ p ∈ CR, ∑ j ∈ Finset.range q, (combCoef q p.2 p.1 j) ^ 2) * (X : ℝ) := by
    have hmap : ((fareyArcs Q).map fun t => (∑ j ∈ Finset.range q, (combCoef q t.2.1 t.1 j) ^ 2) * (X : ℝ)) =
        (((fareyArcs Q).map fun t => (t.1, t.2.1)).map fun p => (∑ j ∈ Finset.range q, (combCoef q p.2 p.1 j) ^ 2) * (X : ℝ)) := by
      rw [List.map_map]; rfl
    have htoF : ((fareyArcs Q).map fun t => (t.1, t.2.1)).toFinset = CR := by
      ext ⟨c, r⟩
      simp only [List.mem_toFinset, CR, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Icc, hp.mem_cr]
      constructor
      · rintro ⟨hr1, hrQ, hcr, hcop⟩; exact ⟨⟨by omega, ⟨hr1, hrQ⟩⟩, hcr, hcop⟩
      · rintro ⟨⟨_, hr1, hrQ⟩, hcr, hcop⟩; exact ⟨hr1, hrQ, hcr, hcop⟩
    rw [hmap, ← List.sum_toFinset _ hp.nodup_cr, htoF, ← Finset.sum_mul]
  rw [hlist_to_finset]
  have hcoef_sum_le : ∑ p ∈ CR, ∑ j ∈ Finset.range q, (combCoef q p.2 p.1 j) ^ 2 ≤ 12 * Real.log (X : ℝ) := by
    -- Fiberwise by r = p.2 ∈ Finset.Icc 1 Q!
    rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.snd) (t := Finset.Icc 1 Q) (fun p hp' =>
      (Finset.mem_product.mp (Finset.mem_filter.mp hp').1).2)]
    have hinner_r : ∀ r ∈ Finset.Icc 1 Q,
        ∑ p ∈ CR.filter (fun p => p.2 = r), ∑ j ∈ Finset.range q, (combCoef q p.2 p.1 j) ^ 2 =
        if Nat.Coprime r q then
          (((ArithmeticFunction.moebius r : ℝ) ^ 2) / (Nat.totient r : ℝ)) *
            ∑ u ∈ q.divisors, ((ArithmeticFunction.moebius u : ℝ) ^ 2) / (Nat.totient u : ℝ)
        else 0 := by
      intro r hr
      have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
      have hrQ : r ≤ Q := (Finset.mem_Icc.mp hr).2
      split_ifs with hcop
      · have hcongr : ∀ p ∈ CR.filter (fun p => p.2 = r),
            ∑ j ∈ Finset.range q, (combCoef q p.2 p.1 j) ^ 2 =
            ((ArithmeticFunction.moebius r : ℝ) ^ 2 / (Nat.totient r : ℝ) ^ 2) *
              ∑ u ∈ q.divisors, ((ArithmeticFunction.moebius u : ℝ) ^ 2) / (Nat.totient u : ℝ) := by
          intro p hp'
          have hpf := Finset.mem_filter.mp hp'
          have hcr := (Finset.mem_filter.mp hpf.1).2.2
          rw [hpf.2] at hcr ⊢
          exact comb_coef_sq_sum_coprime hq hr1 hcop.symm hcr
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
        have hcard : (CR.filter (fun p => p.2 = r)).card = Nat.totient r := by
          rw [Nat.totient_eq_card_coprime]
          refine Finset.card_bij (fun p _ => p.1) (fun p hp' => ?_) (fun a ha b hb hab => ?_) (fun c hc => ?_)
          · have hpf := Finset.mem_filter.mp hp'
            have hpC := (Finset.mem_filter.mp hpf.1).2
            rw [hpf.2] at hpC
            exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hpC.1, hpC.2.symm⟩
          · exact Prod.ext hab ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
          · have hcf := Finset.mem_filter.mp hc
            have hcr := Finset.mem_range.mp hcf.1
            exact ⟨(c, r), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
              ⟨Finset.mem_range.mpr (by omega), hr⟩, hcr, hcf.2.symm⟩, rfl⟩, rfl⟩
        rw [hcard]
        have htot_ne : (Nat.totient r : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hr1).ne'
        field_simp [htot_ne]
      · refine Finset.sum_eq_zero fun p hp' => Finset.sum_eq_zero fun j _ => ?_
        have hpf := Finset.mem_filter.mp hp'
        have hcr := (Finset.mem_filter.mp hpf.1).2.2
        rw [hpf.2] at hcr ⊢
        rw [combCoef_eq_zero_of_not_coprime hq hr1 hcr (fun hc => hcop hc.symm) j, zero_pow two_ne_zero]
    rw [Finset.sum_congr rfl hinner_r, ← Finset.sum_filter, ← Finset.sum_mul, Finset.sum_mul_sum, ← Finset.sum_product']
    -- Inject (r, u) ↦ r * u into Finset.Icc 1 X!
    calc ∑ p ∈ (Finset.Icc 1 Q).filter (fun r => Nat.Coprime r q) ×ˢ q.divisors,
          (((ArithmeticFunction.moebius p.1 : ℝ) ^ 2) / (Nat.totient p.1 : ℝ)) *
            (((ArithmeticFunction.moebius p.2 : ℝ) ^ 2) / (Nat.totient p.2 : ℝ))
        = ∑ p ∈ (Finset.Icc 1 Q).filter (fun r => Nat.Coprime r q) ×ˢ q.divisors,
          ((ArithmeticFunction.moebius (p.1 * p.2) : ℝ) ^ 2) / (Nat.totient (p.1 * p.2) : ℝ) := by
          refine Finset.sum_congr rfl fun p hp' => ?_
          have h1 := Finset.mem_product.mp hp'
          have hcop_ru : Nat.Coprime p.1 p.2 := (Finset.mem_filter.mp h1.1).2.coprime_dvd_right (Nat.mem_divisors.mp h1.2).1
          rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_ru, Nat.totient_mul hcop_ru]
          push_cast; ring
      _ = ∑ m ∈ ((Finset.Icc 1 Q).filter (fun r => Nat.Coprime r q) ×ˢ q.divisors).image (fun p => p.1 * p.2),
          ((ArithmeticFunction.moebius m : ℝ) ^ 2) / (Nat.totient m : ℝ) := by
          symm; refine Finset.sum_image fun a ha b hb hab => ?_
          have ha1 := Finset.mem_product.mp ha
          have hb1 := Finset.mem_product.mp hb
          have ha_cop := (Finset.mem_filter.mp ha1.1).2
          have hb_cop := (Finset.mem_filter.mp hb1.1).2
          have ha_dvd := (Nat.mem_divisors.mp ha1.2).1
          have hb_dvd := (Nat.mem_divisors.mp hb1.2).1
          have hg_a : Nat.gcd (a.1 * a.2) q = a.2 := by
            rw [ha_cop.gcd_mul_left_cancel a.2, Nat.gcd_eq_left ha_dvd]
          have hg_b : Nat.gcd (b.1 * b.2) q = b.2 := by
            rw [hb_cop.gcd_mul_left_cancel b.2, Nat.gcd_eq_left hb_dvd]
          have h2eq : a.2 = b.2 := by rw [← hg_a, ← hg_b, hab]
          have hpos2 : 0 < a.2 := Nat.pos_of_dvd_of_pos ha_dvd hq
          have h1eq : a.1 = b.1 := Nat.eq_of_mul_eq_mul_right hpos2 (by rwa [← h2eq] at hab)
          exact Prod.ext h1eq h2eq
      _ ≤ ∑ m ∈ Finset.Icc 1 X, ((ArithmeticFunction.moebius m : ℝ) ^ 2) / (Nat.totient m : ℝ) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => ?_) (fun _ _ _ => by positivity)
          obtain ⟨p, hp', rfl⟩ := Finset.mem_image.mp hm
          have h1 := Finset.mem_product.mp hp'
          have hrI := Finset.mem_Icc.mp (Finset.mem_filter.mp h1.1).1
          have hu_dvd := (Nat.mem_divisors.mp h1.2).1
          have hu1 : 1 ≤ p.2 := Nat.pos_of_dvd_of_pos hu_dvd hq
          have huq : p.2 ≤ q := Nat.le_of_dvd hq hu_dvd
          exact Finset.mem_Icc.mpr ⟨Nat.mul_pos hrI.1 hu1, (Nat.mul_le_mul hrI.2 huq).trans (by rw [mul_comm]; exact hqQX)⟩
      _ ≤ 12 * Real.log (X : ℝ) := sum_mu_sq_div_totient_le hX
  exact (mul_le_mul_of_nonneg_right hcoef_sum_le (Nat.cast_nonneg X)).trans_eq (by ring)

lemma ts_fourier_measurable_GMS (X a q Q : ℕ) : Measurable (GMS X a q Q) := by
  have hbase : Measurable (GMSbase X a q Q) := by
    unfold GMSbase
    have haux : ∀ L : List (ℕ × ℕ × ℝ × ℝ),
        Measurable (fun x : ℝ => (L.map fun t => (Set.Ico t.2.2.1 t.2.2.2).indicator
          (fun y => MS X a q t.1 t.2.1 (y - (t.1 : ℝ) / (t.2.1 : ℝ))) x).sum) := by
      intro L
      induction L with
      | nil => simp
      | cons t ts ih =>
        simp only [List.map_cons, List.sum_cons]
        have h1 : Measurable (fun x : ℝ => (Set.Ico t.2.2.1 t.2.2.2).indicator
            (fun y => MS X a q t.1 t.2.1 (y - (t.1 : ℝ) / (t.2.1 : ℝ))) x) :=
          ((ts_fourier_continuous_MS X a q t.1 t.2.1).comp (continuous_id.sub continuous_const)).measurable.indicator measurableSet_Ico
        exact h1.add ih
    exact haux (fareyArcs Q)
  unfold GMS
  have hshift : Measurable (fun α : ℝ => α - (⌊α + 1 / ((Q : ℝ) + 1)⌋ : ℝ)) :=
    measurable_id.sub ((measurable_from_top : Measurable (fun n : ℤ => (n : ℝ))).comp
      (Int.measurable_floor.comp (measurable_id.add measurable_const)))
  exact hbase.comp hshift

lemma ts_fourier_norm_GMS_le_const (X a q Q : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ α : ℝ, ‖GMS X a q Q α‖ ≤ B := by
  let B_arc (t : ℕ × ℕ × ℝ × ℝ) : ℝ :=
    (1 / (q : ℝ)) * ∑ j ∈ Finset.range q, (combCoef q t.2.1 t.1 j) ^ 2 * (X : ℝ) ^ 2
  refine ⟨((fareyArcs Q).map B_arc).sum, List.sum_nonneg fun x hx => ?_, fun α => ?_⟩
  · obtain ⟨t, _, rfl⟩ := List.mem_map.mp hx
    dsimp only [B_arc]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
  · unfold GMS GMSbase
    set β : ℝ := α - (⌊α + 1 / ((Q : ℝ) + 1)⌋ : ℝ)
    have haux : ∀ L : List (ℕ × ℕ × ℝ × ℝ),
        ‖(L.map fun t => (Set.Ico t.2.2.1 t.2.2.2).indicator
          (fun y => MS X a q t.1 t.2.1 (y - (t.1 : ℝ) / (t.2.1 : ℝ))) β).sum‖ ≤ (L.map B_arc).sum := by
      intro L
      induction L with
      | nil => simp
      | cons t ts ih =>
        simp only [List.map_cons, List.sum_cons]
        refine (norm_add_le _ _).trans (add_le_add ?_ ih)
        by_cases hmem : β ∈ Set.Ico t.2.2.1 t.2.2.2
        · rw [Set.indicator_of_mem hmem]
          unfold MS; dsimp only [B_arc]
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)) (by positivity)
          rw [norm_mul, norm_mul, norm_pow, norm_e, mul_one, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (ts_fourier_norm_VS_le_X X _) 2) (sq_nonneg _)
        · rw [Set.indicator_of_notMem hmem, norm_zero]
          dsimp only [B_arc]
          exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
    exact haux (fareyArcs Q)

lemma ts_fourier_norm_GS_le_const (X a q : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ α : ℝ, ‖GS X a q α‖ ≤ B := by
  let S : ℝ := ∑ n ∈ Finset.Icc 1 X, ArithmeticFunction.vonMangoldt n
  refine ⟨S ^ 2, sq_nonneg S, fun α => ?_⟩
  unfold GS
  by_cases hq0 : q = 0
  · subst hq0; simp; exact sq_nonneg S
  · have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hq0)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hP : ∀ θ : ℝ, ‖PS X θ‖ ≤ S := fun θ => by
      unfold PS
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
      rw [norm_mul, norm_e, mul_one, Complex.norm_real,
        Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    calc (1 / (q : ℝ)) * ‖∑ j ∈ Finset.range q, PS X ((α + (j : ℝ)) / (q : ℝ)) ^ 2 *
          e (-((a : ℝ) * ((α + (j : ℝ)) / (q : ℝ))))‖
        ≤ (1 / (q : ℝ)) * ∑ _j ∈ Finset.range q, S ^ 2 := by
          refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)) (by positivity)
          rw [norm_mul, norm_pow, norm_e, mul_one]
          exact pow_le_pow_left₀ (norm_nonneg _) (hP _) 2
      _ = S ^ 2 := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp [hqpos.ne']

/-- Fourier coefficient identity for `HS`:
`∫_0^1 HS(α) e(-k α) dα = phiPhys(H, k) * (∫_{-1/(Q+1)}^{1-1/(Q+1)} GMS(β) e(-k β) dβ - convX(X, n))`. -/
lemma ts_fourier_hs_fourier_clone {X a q H Q : ℕ} (hq : 1 ≤ q) (hH : 1 ≤ H)
    {k : ℤ} {n : ℕ} (hn : (n : ℤ) = (a : ℤ) + (q : ℤ) * k) :
    ∫ α in (0 : ℝ)..1, HS X a q H Q α * e (-((k : ℝ) * α)) =
      ((phiPhys H k : ℝ) : ℂ) *
        ((∫ β in (-(1 / ((Q : ℝ) + 1)))..(1 - 1 / ((Q : ℝ) + 1)), GMS X a q Q β * e (-((k : ℝ) * β))) -
          ((convX X n : ℝ) : ℂ)) := by
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
  have hlo_le_hi : (-1 / (2 * (H : ℝ))) ≤ (1 / (2 * (H : ℝ))) := by
    have : (0 : ℝ) < 1 / (2 * (H : ℝ)) := by positivity
    rw [neg_div]; linarith
  let D (β : ℝ) : ℂ := GMS X a q Q β - GS X a q β
  have hD_per : Function.Periodic D 1 := fun β => by
    dsimp only [D]; rw [ts_fourier_GMS_periodic, ts_fourier_GS_periodic X a q hq]
  have hD_meas : Measurable D := (ts_fourier_measurable_GMS X a q Q).sub (ts_fourier_continuous_GS X a q).measurable
  obtain ⟨B₁, hB₁_nn, hB₁⟩ := ts_fourier_norm_GMS_le_const X a q Q
  obtain ⟨B₂, hB₂_nn, hB₂⟩ := ts_fourier_norm_GS_le_const X a q
  have hD_bd : ∀ β : ℝ, ‖D β‖ ≤ B₁ + B₂ := fun β =>
    (norm_sub_le _ _).trans (add_le_add (hB₁ β) (hB₂ β))
  have hjoint : Integrable (Function.uncurry fun α η : ℝ =>
        ((phiHat H η : ℝ) : ℂ) * D (α - η) * e (-((k : ℝ) * α)))
      ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod
        (volume.restrict (Set.Ioc (-1 / (2 * (H : ℝ))) (1 / (2 * (H : ℝ)))))) := by
    rw [Measure.prod_restrict]
    have hm : Measurable (Function.uncurry fun α η : ℝ =>
        ((phiHat H η : ℝ) : ℂ) * D (α - η) * e (-((k : ℝ) * α))) :=
      (((Complex.continuous_ofReal.measurable.comp (phiHat_continuous H).measurable).comp measurable_snd).mul
        (hD_meas.comp (measurable_fst.sub measurable_snd))).mul
        (continuous_e.measurable.comp (measurable_const.mul measurable_fst).neg)
    have hfin : (volume.prod volume) (Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioc (-1 / (2 * (H : ℝ))) (1 / (2 * (H : ℝ)))) < ⊤ := by
      rw [Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioc]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    have : IsFiniteMeasure ((volume.prod volume).restrict (Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioc (-1 / (2 * (H : ℝ))) (1 / (2 * (H : ℝ))))) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
    refine (integrable_const (2 * (H : ℝ) * (B₁ + B₂))).mono' hm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => ?_)
    dsimp only [Function.uncurry]
    rw [norm_mul, norm_mul, norm_e, mul_one, Complex.norm_real, Real.norm_of_nonneg (phiHat_nonneg H _)]
    exact mul_le_mul (phiHat_le H _) (hD_bd _) (norm_nonneg _) (by positivity)
  have hFub :
      ∫ α in (0 : ℝ)..1, (∫ η in (-1 / (2 * (H : ℝ)))..(1 / (2 * (H : ℝ))),
        ((phiHat H η : ℝ) : ℂ) * D (α - η) * e (-((k : ℝ) * α))) =
      ∫ η in (-1 / (2 * (H : ℝ)))..(1 / (2 * (H : ℝ))), (∫ α in (0 : ℝ)..1,
        ((phiHat H η : ℝ) : ℂ) * D (α - η) * e (-((k : ℝ) * α))) := by
    simp_rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le hlo_le_hi]
    exact MeasureTheory.integral_integral_swap hjoint
  have hL : ∫ α in (0 : ℝ)..1, HS X a q H Q α * e (-((k : ℝ) * α)) =
      ∫ α in (0 : ℝ)..1, ∫ η in (-1 / (2 * (H : ℝ)))..(1 / (2 * (H : ℝ))),
        ((phiHat H η : ℝ) : ℂ) * D (α - η) * e (-((k : ℝ) * α)) := by
    refine intervalIntegral.integral_congr fun α _ => ?_
    unfold HS; rw [← intervalIntegral.integral_mul_const]
  rw [hL, hFub]
  have hinner : ∀ η : ℝ,
      (∫ α in (0 : ℝ)..1, ((phiHat H η : ℝ) : ℂ) * D (α - η) * e (-((k : ℝ) * α))) =
      (((phiHat H η : ℝ) : ℂ) * e (-((k : ℝ) * η))) * (∫ β in (0 : ℝ)..1, D β * e (-((k : ℝ) * β))) := by
    intro η
    have hfac : ∀ α : ℝ, ((phiHat H η : ℝ) : ℂ) * D (α - η) * e (-((k : ℝ) * α)) =
        (((phiHat H η : ℝ) : ℂ) * e (-((k : ℝ) * η))) * (D (α - η) * e (-((k : ℝ) * (α - η)))) := fun α => by
      have he : e (-((k : ℝ) * α)) = e (-((k : ℝ) * η)) * e (-((k : ℝ) * (α - η))) := by
        rw [← e_add]; congr 1; ring
      rw [he]; ring
    simp_rw [hfac, intervalIntegral.integral_const_mul]
    apply congrArg ((((phiHat H η : ℝ) : ℂ) * e (-((k : ℝ) * η))) * ·)
    have hcomp := intervalIntegral.integral_comp_sub_right (f := fun β => D β * e (-((k : ℝ) * β))) (d := η) (a := (0 : ℝ)) (b := 1)
    rw [hcomp]
    have hper : Function.Periodic (fun β : ℝ => D β * e (-((k : ℝ) * β))) 1 := fun β => by
      dsimp only
      rw [hD_per β, mul_add, mul_one, neg_add, e_add,
        show e (-((k : ℝ))) = e (((-k : ℤ) : ℝ)) by push_cast; rfl, e_int, mul_one]
    have hshift := hper.intervalIntegral_add_eq (0 - η) 0
    have htop : (0 - η) + 1 = 1 - η := by ring
    rw [htop, zero_add] at hshift
    exact hshift
  simp_rw [hinner, intervalIntegral.integral_mul_const]
  have hphi_neg : ∫ η in (-1 / (2 * (H : ℝ)))..(1 / (2 * (H : ℝ))), ((phiHat H η : ℝ) : ℂ) * e (-((k : ℝ) * η)) =
      ((phiPhys H k : ℝ) : ℂ) := by
    rw [phiPhys_eq_complex hH k]
    have hneg_eq : (-1 : ℝ) / (2 * (H : ℝ)) = -(1 / (2 * (H : ℝ))) := neg_div _ _
    rw [hneg_eq]
    have hcomp := intervalIntegral.integral_comp_neg
      (f := fun η : ℝ => ((phiHat H η : ℝ) : ℂ) * e (-((k : ℝ) * η)))
      (a := -(1 / (2 * (H : ℝ)))) (b := 1 / (2 * (H : ℝ)))
    have hfn : ∀ η : ℝ, ((phiHat H (-η) : ℝ) : ℂ) * e (-((k : ℝ) * -η)) =
        ((phiHat H η : ℝ) : ℂ) * e ((k : ℝ) * η) := fun η => by
      unfold phiHat; rw [abs_neg, mul_neg, neg_neg]
    simp_rw [hfn, neg_neg] at hcomp
    exact hcomp.symm
  rw [hphi_neg]
  apply congrArg (((phiPhys H k : ℝ) : ℂ) * ·)
  have hGM_int : IntervalIntegrable (fun β : ℝ => GMS X a q Q β * e (-((k : ℝ) * β))) volume 0 1 := by
    refine (intervalIntegrable_const (c := B₁)).mono_fun'
      ((ts_fourier_measurable_GMS X a q Q).mul (continuous_e.measurable.comp (measurable_const.mul measurable_id).neg)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun β => by dsimp only; rw [norm_mul, norm_e, mul_one]; exact hB₁ β)
  have hG_int : IntervalIntegrable (fun β : ℝ => GS X a q β * e (-((k : ℝ) * β))) volume 0 1 :=
    ((ts_fourier_continuous_GS X a q).mul (continuous_e.comp (continuous_const.mul continuous_id).neg)).intervalIntegrable 0 1
  have hsplit : ∀ β : ℝ, D β * e (-((k : ℝ) * β)) =
      GMS X a q Q β * e (-((k : ℝ) * β)) - GS X a q β * e (-((k : ℝ) * β)) := fun β => by
    dsimp only [D]; ring
  simp_rw [hsplit]
  rw [intervalIntegral.integral_sub hGM_int hG_int, gs_coeff hq hn]
  apply congrArg (· - ((convX X n : ℝ) : ℂ))
  have hperGM : Function.Periodic (fun β : ℝ => GMS X a q Q β * e (-((k : ℝ) * β))) 1 := fun β => by
    dsimp only
    rw [ts_fourier_GMS_periodic, mul_add, mul_one, neg_add, e_add,
      show e (-((k : ℝ))) = e (((-k : ℤ) : ℝ)) by push_cast; rfl, e_int, mul_one]
  have hsh := hperGM.intervalIntegral_add_eq 0 (-(1 / ((Q : ℝ) + 1)))
  have htop : -(1 / ((Q : ℝ) + 1)) + 1 = 1 - 1 / ((Q : ℝ) + 1) := by ring
  rw [zero_add, htop] at hsh
  exact hsh

/-- `L^1` upper bound on `HS`: `∫_0^1 ‖HS(α)‖ dα ≤ 18 X log X`. -/
lemma ts_fourier_hs_L1_clone {X a q H Q : ℕ} (hX : 2 ≤ X) (hq : 1 ≤ q) (hH : 1 ≤ H)
    (hQ : 1 ≤ Q) (hqQX : q * Q ≤ X) :
    ∫ α in (0 : ℝ)..1, ‖HS X a q H Q α‖ ≤ 18 * (X : ℝ) * Real.log (X : ℝ) := by
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
  have hlo_le_hi : (-1 / (2 * (H : ℝ))) ≤ (1 / (2 * (H : ℝ))) := by
    have : (0 : ℝ) < 1 / (2 * (H : ℝ)) := by positivity
    rw [neg_div]; linarith
  let D (β : ℝ) : ℂ := GMS X a q Q β - GS X a q β
  have hD_per : Function.Periodic D 1 := fun β => by
    dsimp only [D]; rw [ts_fourier_GMS_periodic, ts_fourier_GS_periodic X a q hq]
  have hD_meas : Measurable D := (ts_fourier_measurable_GMS X a q Q).sub (ts_fourier_continuous_GS X a q).measurable
  obtain ⟨B₁, hB₁_nn, hB₁⟩ := ts_fourier_norm_GMS_le_const X a q Q
  obtain ⟨B₂, hB₂_nn, hB₂⟩ := ts_fourier_norm_GS_le_const X a q
  have hD_bd : ∀ β : ℝ, ‖D β‖ ≤ B₁ + B₂ := fun β =>
    (norm_sub_le _ _).trans (add_le_add (hB₁ β) (hB₂ β))
  have hjoint_norm : Integrable (Function.uncurry fun α η : ℝ => phiHat H η * ‖D (α - η)‖)
      ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod
        (volume.restrict (Set.Ioc (-1 / (2 * (H : ℝ))) (1 / (2 * (H : ℝ)))))) := by
    rw [Measure.prod_restrict]
    have hm : Measurable (Function.uncurry fun α η : ℝ => phiHat H η * ‖D (α - η)‖) :=
      ((phiHat_continuous H).measurable.comp measurable_snd).mul (hD_meas.norm.comp (measurable_fst.sub measurable_snd))
    have hfin : (volume.prod volume) (Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioc (-1 / (2 * (H : ℝ))) (1 / (2 * (H : ℝ)))) < ⊤ := by
      rw [Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioc]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    have : IsFiniteMeasure ((volume.prod volume).restrict (Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioc (-1 / (2 * (H : ℝ))) (1 / (2 * (H : ℝ))))) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
    refine (integrable_const (2 * (H : ℝ) * (B₁ + B₂))).mono' hm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => ?_)
    dsimp only [Function.uncurry]
    rw [Real.norm_of_nonneg (mul_nonneg (phiHat_nonneg H _) (norm_nonneg _))]
    exact mul_le_mul (phiHat_le H _) (hD_bd _) (norm_nonneg _) (by positivity)
  have hHerr_int : IntervalIntegrable (fun α : ℝ => ‖HS X a q H Q α‖) volume 0 1 := by
    have hjoint_C : Integrable (Function.uncurry fun α η : ℝ => ((phiHat H η : ℝ) : ℂ) * D (α - η))
        ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod
          (volume.restrict (Set.Ioc (-1 / (2 * (H : ℝ))) (1 / (2 * (H : ℝ)))))) := by
      rw [Measure.prod_restrict]
      have hm : Measurable (Function.uncurry fun α η : ℝ => ((phiHat H η : ℝ) : ℂ) * D (α - η)) :=
        ((Complex.continuous_ofReal.measurable.comp (phiHat_continuous H).measurable).comp measurable_snd).mul
          (hD_meas.comp (measurable_fst.sub measurable_snd))
      have hfin : (volume.prod volume) (Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioc (-1 / (2 * (H : ℝ))) (1 / (2 * (H : ℝ)))) < ⊤ := by
        rw [Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioc]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
      have : IsFiniteMeasure ((volume.prod volume).restrict (Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioc (-1 / (2 * (H : ℝ))) (1 / (2 * (H : ℝ))))) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
      refine (integrable_const (2 * (H : ℝ) * (B₁ + B₂))).mono' hm.aestronglyMeasurable
        (Filter.Eventually.of_forall fun p => ?_)
      dsimp only [Function.uncurry]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (phiHat_nonneg H _)]
      exact mul_le_mul (phiHat_le H _) (hD_bd _) (norm_nonneg _) (by positivity)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    have h1 := hjoint_C.integral_prod_left.norm
    refine h1.congr (Filter.Eventually.of_forall fun α => ?_)
    dsimp only [Function.uncurry, HS, D]
    rw [intervalIntegral.integral_of_le hlo_le_hi]
  have hpt : ∀ α : ℝ, ‖HS X a q H Q α‖ ≤
      ∫ η in (-1 / (2 * (H : ℝ)))..(1 / (2 * (H : ℝ))), phiHat H η * ‖D (α - η)‖ := by
    intro α
    unfold HS
    have hni := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
      (f := fun η => ((phiHat H η : ℝ) : ℂ) * (GMS X a q Q (α - η) - GS X a q (α - η))) hlo_le_hi
    refine hni.trans_eq (intervalIntegral.integral_congr fun η _ => ?_)
    dsimp only [D]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (phiHat_nonneg H η)]
  have hinner_int : IntervalIntegrable
      (fun α : ℝ => ∫ η in (-1 / (2 * (H : ℝ)))..(1 / (2 * (H : ℝ))), phiHat H η * ‖D (α - η)‖) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    simp_rw [intervalIntegral.integral_of_le hlo_le_hi]
    exact hjoint_norm.integral_prod_left
  have hFub :
      ∫ α in (0 : ℝ)..1, (∫ η in (-1 / (2 * (H : ℝ)))..(1 / (2 * (H : ℝ))), phiHat H η * ‖D (α - η)‖) =
      ∫ η in (-1 / (2 * (H : ℝ)))..(1 / (2 * (H : ℝ))), (∫ α in (0 : ℝ)..1, phiHat H η * ‖D (α - η)‖) := by
    simp_rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le hlo_le_hi]
    exact MeasureTheory.integral_integral_swap hjoint_norm
  have hD_L1 : ∫ β in (0 : ℝ)..1, ‖D β‖ ≤ 18 * (X : ℝ) * Real.log (X : ℝ) := by
    have hGM_int : IntervalIntegrable (fun β : ℝ => ‖GMS X a q Q β‖) volume 0 1 :=
      (intervalIntegrable_const (c := B₁)).mono_fun' (ts_fourier_measurable_GMS X a q Q).norm.aestronglyMeasurable
        (Filter.Eventually.of_forall fun β => by dsimp only; rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hB₁ β)
    have hG_int : IntervalIntegrable (fun β : ℝ => ‖GS X a q β‖) volume 0 1 :=
      (ts_fourier_continuous_GS X a q).norm.intervalIntegrable 0 1
    have hD_int : IntervalIntegrable (fun β : ℝ => ‖D β‖) volume 0 1 :=
      (intervalIntegrable_const (c := B₁ + B₂)).mono_fun' hD_meas.norm.aestronglyMeasurable
        (Filter.Eventually.of_forall fun β => by dsimp only; rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hD_bd β)
    have hmono := intervalIntegral.integral_mono_on zero_le_one hD_int (hGM_int.add hG_int)
      (fun β _ => norm_sub_le _ _)
    rw [intervalIntegral.integral_add hGM_int hG_int] at hmono
    have hperGM : Function.Periodic (fun β : ℝ => ‖GMS X a q Q β‖) 1 := fun β => by
      dsimp only; rw [ts_fourier_GMS_periodic]
    have hGM_shift : ∫ β in (0 : ℝ)..1, ‖GMS X a q Q β‖ =
        ∫ β in (-(1 / ((Q : ℝ) + 1)))..(1 - 1 / ((Q : ℝ) + 1)), ‖GMS X a q Q β‖ := by
      have hsh := hperGM.intervalIntegral_add_eq 0 (-(1 / ((Q : ℝ) + 1)))
      have htop : -(1 / ((Q : ℝ) + 1)) + 1 = 1 - 1 / ((Q : ℝ) + 1) := by ring
      rw [zero_add, htop] at hsh
      exact hsh
    linarith [hmono, hGM_shift, ts_fourier_integral_GMS_norm_le (a := a) hX hq hQ hqQX, ts_fourier_integral_GS_norm_le (a := a) hX hq]
  have hinner_val : ∀ η : ℝ,
      (∫ α in (0 : ℝ)..1, phiHat H η * ‖D (α - η)‖) = phiHat H η * ∫ β in (0 : ℝ)..1, ‖D β‖ := by
    intro η
    rw [intervalIntegral.integral_const_mul]
    apply congrArg (phiHat H η * ·)
    rw [intervalIntegral.integral_comp_sub_right (f := fun β => ‖D β‖) (d := η)]
    have hper : Function.Periodic (fun β : ℝ => ‖D β‖) 1 := fun β => by dsimp only; rw [hD_per β]
    have hshift := hper.intervalIntegral_add_eq (0 - η) 0
    have htop : (0 - η) + 1 = 1 - η := by ring
    rw [htop, zero_add] at hshift
    exact hshift
  calc ∫ α in (0 : ℝ)..1, ‖HS X a q H Q α‖
      ≤ ∫ α in (0 : ℝ)..1, ∫ η in (-1 / (2 * (H : ℝ)))..(1 / (2 * (H : ℝ))), phiHat H η * ‖D (α - η)‖ :=
        intervalIntegral.integral_mono_on zero_le_one hHerr_int hinner_int fun α _ => hpt α
    _ = ∫ η in (-1 / (2 * (H : ℝ)))..(1 / (2 * (H : ℝ))), phiHat H η * ∫ β in (0 : ℝ)..1, ‖D β‖ := by
        rw [hFub]; exact intervalIntegral.integral_congr fun η _ => hinner_val η
    _ = (∫ η in (-1 / (2 * (H : ℝ)))..(1 / (2 * (H : ℝ))), phiHat H η) * ∫ β in (0 : ℝ)..1, ‖D β‖ :=
        intervalIntegral.integral_mul_const _ _
    _ = ∫ β in (0 : ℝ)..1, ‖D β‖ := by rw [integral_phiHat hH, one_mul]
    _ ≤ 18 * (X : ℝ) * Real.log (X : ℝ) := hD_L1

end ts_fourier_sec


/-- Fourier coefficient of the smoothed sharp error. -/
theorem hs_fourier {X a q H Q : ℕ} (hq : 1 ≤ q) (hH : 1 ≤ H)
    {k : ℤ} {n : ℕ} (hn : (n : ℤ) = (a : ℤ) + (q : ℤ) * k) :
    ∫ α in (0 : ℝ)..1, HS X a q H Q α * e (-((k : ℝ) * α)) =
      ((phiPhys H k : ℝ) : ℂ) *
        ((∫ β in (-(1 / ((Q : ℝ) + 1)))..(1 - 1 / ((Q : ℝ) + 1)), GMS X a q Q β * e (-((k : ℝ) * β))) -
          ((convX X n : ℝ) : ℂ)) :=
  ts_fourier_hs_fourier_clone hq hH hn

/-- L1 bound for the smoothed sharp error. -/
theorem hs_L1 : ∃ C : ℝ, 0 < C ∧ ∀ X a q H Q : ℕ, 2 ≤ X → 1 ≤ q → 1 ≤ H → 1 ≤ Q → q * Q ≤ X →
    ∫ α in (0 : ℝ)..1, ‖HS X a q H Q α‖ ≤ C * (X : ℝ) * Real.log (X : ℝ) :=
  ⟨18, by norm_num, fun _X _a _q _H _Q hX hq hH hQ hqQX => ts_fourier_hs_L1_clone hX hq hH hQ hqQX⟩

end KcHP
end
