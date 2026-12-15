import Mathlib
import Conjectures.Goldbach.ChowlaLiouvilleAllOrders.C002PrimeTwist
import Conjectures.Goldbach.ChowlaLiouvilleAllOrders.C007Paths

/- Ordinary Chowla correlations of all orders, by Vlado Vojdanovski and Codex.
Adapted from https://github.com/Vlado-V/ordinary-chowla at
eb022d3b81880c295389e55757edebb56e03eb8d under Apache-2.0, see LICENSE.
This 4.36 port regroups the files, revises names, instances and proofs, and
uses the half-plane theorem from the pinned Dirichlet GRH development. -/

-- Chowla.PrimeTwist.PrimeCount
/-!
# Counting primes in a real dyadic range

The GRH bridge gives the needed dyadic cardinality comparison even with
the half-open endpoint convention. An interior interval keeps endpoint
rounding out of the lower bound.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace Chowla.PrimeTwist
open ErdosGRH

open Finset

/-- Primes in the half-open dyadic range. -/
def dyadicPrimes (Q : ℝ) : Finset ℕ := (Ico ⌈Q⌉₊ ⌈2 * Q⌉₊).filter Nat.Prime

theorem mem_dyadicPrimes {Q : ℝ} {p : ℕ} :
    p ∈ dyadicPrimes Q ↔ Q ≤ p ∧ (p : ℝ) < 2 * Q ∧ p.Prime := by
  simp only [dyadicPrimes, mem_filter, mem_Ico, Nat.ceil_le, Nat.lt_ceil, and_assoc]

theorem eventually_theta_close (hGRH : DirichletLNonvanishingRightOfHalf) :
    ∀ᶠ x : ℝ in atTop, |Chebyshev.theta x - x| ≤ x / 16 := by
  obtain ⟨C, hC⟩ := chebyshev_psi_of_zeta (zetaNonvanishing_of_GRH hGRH)
  have hlim := isLittleO_log_rpow_rpow_atTop (4 : ℝ) (show (0 : ℝ) < 1 / 2 by norm_num)
  have hC0 : 0 < |C| + 2 := by positivity
  have hsmall := hlim.def (show 0 < (1 / 16 : ℝ) / (|C| + 2) by positivity)
  filter_upwards [eventually_ge_atTop 4, hsmall] with x hx hs
  have hx0 : 0 < x := by linarith
  have hlog : 1 ≤ Real.log x := by
    rw [← Real.exp_le_exp, Real.exp_log hx0]
    linarith [Real.exp_one_lt_three]
  have hlog0 : 0 ≤ Real.log x := by linarith
  have hlog4 : Real.log x ≤ Real.log x ^ 4 := by
    simpa using pow_le_pow_right₀ hlog (show 1 ≤ 4 by norm_num)
  change ‖Real.log x ^ (4 : ℝ)‖ ≤ _ * ‖x ^ ((1 : ℝ) / 2)‖ at hs
  rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hs
  have hθ := Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log (x := x) (by linarith)
  calc
    _ ≤ |Chebyshev.theta x - Chebyshev.psi x| + |Chebyshev.psi x - x| := abs_sub_le _ _ _
    _ ≤ 2 * Real.sqrt x * Real.log x ^ 4 + |C| * Real.sqrt x * Real.log x ^ 4 := by
      rw [abs_sub_comm (Chebyshev.theta x)]
      exact add_le_add (hθ.trans (mul_le_mul_of_nonneg_left hlog4 (by positivity)))
        ((hC x (by linarith)).trans (by gcongr; exact le_abs_self _))
    _ = (|C| + 2) * Real.sqrt x * Real.log x ^ 4 := by ring
    _ ≤ (|C| + 2) * Real.sqrt x * ((1 / 16 : ℝ) / (|C| + 2) * Real.sqrt x) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = x / 16 := by
      field_simp
      nlinarith [Real.sq_sqrt hx0.le]

/-- The lower bound needed to express the principal contribution using the actual
number of primes in the interval. -/
theorem eventually_dyadic_lower (hGRH : DirichletLNonvanishingRightOfHalf) :
    ∀ᶠ Q : ℝ in atTop, Q / Real.log Q ≤ 8 * (dyadicPrimes Q).card := by
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.1 (eventually_theta_close hGRH)
  filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop x₀] with Q hQ h₀
  have hQ0 : 0 < Q := by linarith
  have hlog : 0 < Real.log Q := Real.log_pos (by linarith)
  let x := 3 * Q / 2
  have hQx : Q ≤ x := by unfold x; linarith
  have hx2 : x < 2 * Q := by unfold x; linarith
  have hθ : Q / 4 ≤ Chebyshev.theta x - Chebyshev.theta Q := by
    have h₁ := (abs_le.mp (hx₀ Q h₀)).2
    have h₂ := (abs_le.mp (hx₀ x (h₀.trans hQx))).1
    unfold x at *
    linarith
  let S := (Ioc 0 ⌊Q⌋₊).filter Nat.Prime
  let T := (Ioc 0 ⌊x⌋₊).filter Nat.Prime
  have hST : S ⊆ T := by
    intro p hp
    obtain ⟨hp, hp'⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(mem_Ioc.mp hp).1,
      (mem_Ioc.mp hp).2.trans (Nat.floor_mono hQx)⟩, hp'⟩
  have hsub : T \ S ⊆ dyadicPrimes Q := by
    intro p hp
    obtain ⟨hpt, hps⟩ := mem_sdiff.mp hp
    obtain ⟨hpt, hp'⟩ := mem_filter.mp hpt
    obtain ⟨hp₀, hpx⟩ := mem_Ioc.mp hpt
    have hqp : ⌊Q⌋₊ < p := lt_of_not_ge (fun h => hps (mem_filter.mpr
      ⟨mem_Ioc.mpr ⟨hp₀, h⟩, hp'⟩))
    exact mem_dyadicPrimes.mpr ⟨(Nat.floor_lt hQ0.le |>.mp hqp).le,
      lt_of_le_of_lt ((Nat.le_floor_iff (hQ0.le.trans hQx)).mp hpx) hx2, hp'⟩
  have hu : Chebyshev.theta x - Chebyshev.theta Q ≤
      (dyadicPrimes Q).card * (2 * Real.log Q) := by
    change (∑ p ∈ T, Real.log p) - (∑ p ∈ S, Real.log p) ≤ _
    rw [← sum_sdiff_eq_sub hST, ← nsmul_eq_mul, ← sum_const]
    refine (sum_le_sum_of_subset_of_nonneg hsub (fun p hp _ =>
      Real.log_nonneg (by exact_mod_cast (mem_dyadicPrimes.mp hp).2.2.one_lt.le))).trans ?_
    refine sum_le_sum (fun p hp => ?_)
    obtain ⟨hpQ, hp₂, _⟩ := mem_dyadicPrimes.mp hp
    have hp0 : 0 < (p : ℝ) := hQ0.trans_le hpQ
    have := Real.log_le_log hp0 (show (p : ℝ) ≤ Q ^ 2 by nlinarith)
    rw [Real.log_pow] at this
    norm_num at this
    exact this
  rw [div_le_iff₀ hlog]
  linarith

end Chowla.PrimeTwist
end

-- Chowla.PrimeTwist.PrimeSum
/-!
# Uniform twisted Dirichlet character sums over dyadic prime intervals

All moduli, imprimitive characters and real frequencies are allowed.
Only a principal character contributes a main term. The logarithmic loss
in the error is cubic, including when the endpoints are sharp.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace Chowla.PrimeTwist
open ErdosGRH

open Finset

variable {N : ℕ} [NeZero N]

/-- The archimedean character times a Dirichlet character. -/
def twistedChar (χ : DirichletCharacter ℂ N) (u : ℝ) (n : ℕ) : ℂ :=
  χ n * phase u n

/-- Uniform estimate for log-weighted prefixes, with an arbitrary upper envelope. -/
theorem norm_log_prime_sum (hGRH : DirichletLNonvanishingRightOfHalf)
    (χ : DirichletCharacter ℂ N) (u : ℝ) {x : ℕ} {X : ℝ} (hx : 1 ≤ x) (hxX : (x : ℝ) ≤ X) :
    ‖∑ n ∈ Icc 1 x with n.Prime, twistedChar χ u n * (Real.log n : ℂ)‖ ≤
      (if χ = 1 then 2 * (X + 2) / (1 + |u|) else 0) +
      9000 * Real.sqrt (X + 1) * (conductorLog N u X) ^ 3 * Real.log (X + 6) := by
  have hI := bridgeInput_entireL χ (fun _ hs => entireL_ne_zero_of_GRH hGRH χ hs)
  have hx' : 1 ≤ (x : ℝ) := by exact_mod_cast hx
  have hL := two_le_conductorLog (N := N) u (hx'.trans hxX)
  have hδ : 0 < (conductorLog N u X)⁻¹ := inv_pos.mpr (by linarith)
  have hδ₂ : (conductorLog N u X)⁻¹ ≤ 1 / 2 := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hL
  have hS := norm_twisted_sum hI u hx hδ hδ₂
  let a := fun n : ℕ => χ n * (Λ n : ℂ)
  have heq : (∑ n ∈ Icc 1 x with n.Prime, twistedChar χ u n * (Real.log n : ℂ)) =
      ∑ n ∈ Icc 1 x with n.Prime, twist a u n := by
    refine sum_congr rfl (fun n hn => ?_)
    simp only [twistedChar, twist, a, ArithmeticFunction.vonMangoldt_apply_prime (mem_filter.mp hn).2]
    ring
  rw [heq]
  refine (norm_prime_sum_le_full (coeff_twist hI.coeff_le u) hx).trans ?_
  refine (add_le_add hS le_rfl).trans ?_
  rw [add_assoc]
  refine add_le_add ?_ (conductorLog_prefix u hx' hxX)
  split_ifs with hχ
  · rw [norm_one, one_mul]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  · simp

/-- Bound the square root and short logarithm after summation by parts. -/
theorem dyadic_error_le {Q : ℝ} (hQ : 2 ≤ Q) (u : ℝ) (N : ℕ) [NeZero N] :
    2 * (9000 * Real.sqrt (2 * Q + 1) * (conductorLog N u (2 * Q)) ^ 3 *
      Real.log (2 * Q + 6)) / Real.log Q ≤
      144000 * Real.sqrt Q * (conductorLog N u (2 * Q)) ^ 3 := by
  have hQ0 : 0 < Q := by linarith
  have hlog : 0 < Real.log Q := Real.log_pos (by linarith)
  have hsqrt : Real.sqrt (2 * Q + 1) ≤ 2 * Real.sqrt Q := by
    rw [← sq_le_sq₀ (by positivity) (by positivity), Real.sq_sqrt (by linarith),
      mul_pow, Real.sq_sqrt (by linarith)]
    linarith
  have hL : 0 < conductorLog N u (2 * Q) :=
    lt_of_lt_of_le (by norm_num) (two_le_conductorLog u (by linarith))
  have hlog' : 0 ≤ Real.log (2 * Q + 6) := Real.log_nonneg (by linarith)
  rw [div_le_iff₀ hlog]
  calc
    _ ≤ 2 * (9000 * (2 * Real.sqrt Q) * (conductorLog N u (2 * Q)) ^ 3 *
        (4 * Real.log Q)) := by
      gcongr
      exact dyadic_log_le hQ
    _ = _ := by ring

/-- A sharp cutoff on any nonempty subinterval of the dyadic range. -/
theorem norm_twisted_prime_interval (hGRH : DirichletLNonvanishingRightOfHalf)
    (χ : DirichletCharacter ℂ N) (u : ℝ) {Q : ℝ} (hQ : 2 ≤ Q)
    {a b : ℕ} (ha : Q ≤ (a : ℝ)) (hab : a ≤ b) (hb : (b : ℝ) ≤ 2 * Q) :
    ‖∑ p ∈ Icc a b with p.Prime, χ p * (p : ℂ) ^ ((u : ℂ) * I)‖ ≤
      (if χ = 1 then 12 * Q / (Real.log Q * (1 + |u|)) else 0) +
      144000 * Real.sqrt Q * (conductorLog N u (2 * Q)) ^ 3 := by
  have ha' : 2 ≤ a := by exact_mod_cast hQ.trans ha
  have hQ0 : 0 < Q := by linarith
  have hlog : 0 < Real.log Q := Real.log_pos (by linarith)
  have hL : 0 < conductorLog N u (2 * Q) :=
    lt_of_lt_of_le (by norm_num) (two_le_conductorLog u (by linarith))
  have hlog' : 0 ≤ Real.log (2 * Q + 6) := Real.log_nonneg (by linarith)
  let B := (if χ = 1 then 2 * (2 * Q + 2) / (1 + |u|) else 0) +
    9000 * Real.sqrt (2 * Q + 1) * (conductorLog N u (2 * Q)) ^ 3 * Real.log (2 * Q + 6)
  have hB : 0 ≤ B := by unfold B; split <;> positivity
  have h := norm_prime_sum_of_log (twistedChar χ u) (B := 2 * B) ha' hab (by
    intro n han hnb
    refine norm_prime_sum_interval (fun k => twistedChar χ u k * (Real.log k : ℂ)) ha' han ?_
    intro x hx hxn
    exact norm_log_prime_sum hGRH χ u hx
      (le_trans (by exact_mod_cast hxn.trans hnb : (x : ℝ) ≤ b) hb))
  refine h.trans ?_
  refine (div_le_div_of_nonneg_left (by positivity) hlog (Real.log_le_log (by linarith) ha)).trans ?_
  unfold B
  rw [mul_add, add_div]
  refine add_le_add ?_ (dyadic_error_le hQ u N)
  split_ifs with hχ
  · rw [← mul_div_assoc, div_div, mul_comm (1 + |u|) (Real.log Q)]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  · simp

/-- Dyadic half-open interval with real endpoints. -/
theorem norm_twisted_prime_dyadic (hGRH : DirichletLNonvanishingRightOfHalf)
    (χ : DirichletCharacter ℂ N) (u : ℝ) {Q : ℝ} (hQ : 2 ≤ Q) :
    ‖∑ p ∈ Ico ⌈Q⌉₊ ⌈2 * Q⌉₊ with p.Prime, χ p * (p : ℂ) ^ ((u : ℂ) * I)‖ ≤
      (if χ = 1 then 12 * Q / (Real.log Q * (1 + |u|)) else 0) +
      144000 * Real.sqrt Q * (conductorLog N u (2 * Q)) ^ 3 := by
  have hab : ⌈Q⌉₊ < ⌈2 * Q⌉₊ :=
    Nat.lt_ceil.mpr ((Nat.ceil_lt_add_one (by linarith : 0 ≤ Q)).trans (by linarith))
  have hb : ((⌈2 * Q⌉₊ - 1 : ℕ) : ℝ) ≤ 2 * Q :=
    (Nat.lt_ceil.mp (show ⌈2 * Q⌉₊ - 1 < ⌈2 * Q⌉₊ by omega)).le
  rw [show Ico ⌈Q⌉₊ ⌈2 * Q⌉₊ = Icc ⌈Q⌉₊ (⌈2 * Q⌉₊ - 1) by ext; simp; omega]
  exact norm_twisted_prime_interval hGRH χ u hQ (Nat.le_ceil Q) (by omega) hb

end Chowla.PrimeTwist
end

-- Chowla.PrimeTwist.Expansion
/-!
# Prime sums for the expansion argument

Uniformity holds for all polynomially bounded moduli and frequencies.
Only the prime-sum input to expansion is treated here. Its lower cutoff
on the prime scale is a 44th power of the logarithm.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace Chowla.PrimeTwist
open ErdosGRH

/-- Transfer the square-root error to a power of the actual prime count. -/
theorem error_le_card_rpow {Q L n : ℝ} (hQ : 2 ≤ Q) (hn : 0 ≤ n)
    (hnQ : Q / Real.log Q ≤ 8 * n) (hlog : Real.log Q ≤ L) (hL : L ^ 22 ≤ Q) :
    Real.sqrt Q * L ^ 3 ≤ 4 * n ^ ((2 : ℝ) / 3) := by
  have hQ0 : 0 < Q := by linarith
  have hlog0 : 0 < Real.log Q := Real.log_pos (by linarith)
  have hL0 : 0 < L := hlog0.trans_le hlog
  have hs : L ^ 11 ≤ Real.sqrt Q := Real.le_sqrt_of_sq_le (by rw [← pow_mul]; exact hL)
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3 ≠ (0 : ℕ))).mp
  calc
    _ ≤ (Q / Real.log Q) ^ 2 := by
      rw [div_pow, le_div_iff₀ (by positivity)]
      calc
        _ ≤ (Real.sqrt Q * L ^ 3) ^ 3 * L ^ 2 := by gcongr
        _ = (Real.sqrt Q) ^ 3 * L ^ 11 := by ring
        _ ≤ (Real.sqrt Q) ^ 3 * Real.sqrt Q := mul_le_mul_of_nonneg_left hs (by positivity)
        _ = Q ^ 2 := by
          rw [show (Real.sqrt Q) ^ 3 * Real.sqrt Q = ((Real.sqrt Q) ^ 2) ^ 2 by ring,
            Real.sq_sqrt hQ0.le]
    _ ≤ (8 * n) ^ 2 := by gcongr
    _ = (4 * n ^ ((2 : ℝ) / 3)) ^ 3 := by
      rw [mul_pow 4, ← Real.rpow_mul_natCast hn,
        show (2 : ℝ) / 3 * (3 : ℕ) = 2 by norm_num, Real.rpow_two]
      ring

/-- A single exponent works for any fixed polynomial height once the main scale is large. -/
theorem conductorLog_pow_le {N : ℕ} [NeZero N] {u Q Y C : ℝ} (hY : 2 ≤ Y) (hC : 0 ≤ C)
    (hYlog : 2 * C + 7 ≤ Real.log Y) (hQ : 2 ≤ Q)
    (hQmin : Real.log Y ^ 44 ≤ Q) (hQmax : Q ≤ Y)
    (hN : (N : ℝ) ≤ Y ^ C) (hu : |u| ≤ Y ^ C) :
    (conductorLog N u (2 * Q)) ^ 22 ≤ Q := by
  have hY0 : 0 < Y := by linarith
  have hQ0 : 0 < Q := by linarith
  have hN0 : 0 < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hlog0 : 0 < Real.log Y := by linarith
  have hYY : 1 ≤ Y ^ C := Real.one_le_rpow (by linarith) hC
  have h6 : 40 ≤ Y ^ 6 := by
    have : (2 : ℝ) ^ 6 ≤ Y ^ 6 := by gcongr
    linarith
  have hb : 4 * (N : ℝ) * (1 + |u|) * (2 * Q + 6) ≤ Y ^ (2 * C + 7) := by
    calc
      _ ≤ 4 * Y ^ C * (2 * Y ^ C) * (5 * Y) := by
        have h₁ : 1 + |u| ≤ 2 * Y ^ C := by linarith
        have h₂ : 2 * Q + 6 ≤ 5 * Y := by linarith
        gcongr
      _ = 40 * (Y ^ C * Y ^ C * Y) := by ring
      _ ≤ Y ^ 6 * (Y ^ C * Y ^ C * Y) := mul_le_mul_of_nonneg_right h6 (by positivity)
      _ = _ := by
        rw [show 2 * C + 7 = (↑(6 : ℕ) : ℝ) + (C + C + 1) by push_cast; ring,
          Real.rpow_add hY0, Real.rpow_natCast, Real.rpow_add hY0,
          Real.rpow_add hY0, Real.rpow_one]
  have hL : conductorLog N u (2 * Q) ≤ Real.log Y ^ 2 := by
    refine (Real.log_le_log (by positivity) hb).trans ?_
    rw [Real.log_rpow hY0, sq]
    exact mul_le_mul_of_nonneg_right hYlog hlog0.le
  have hL0 : 0 ≤ conductorLog N u (2 * Q) := by
    linarith [two_le_conductorLog (N := N) u (X := 2 * Q) (by linarith)]
  calc
    _ ≤ (Real.log Y ^ 2) ^ 22 := by gcongr
    _ ≤ Q := by rw [← pow_mul]; exact hQmin

/-- The uniform estimate in the expansion lemma with the error expressed as
the two-thirds power of the number of primes. -/
theorem eventually_norm_twisted_prime_expansion (hGRH : DirichletLNonvanishingRightOfHalf)
    (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ Y : ℝ in atTop, ∀ Q : ℝ, Real.log Y ^ 44 ≤ Q → Q ≤ Y →
      ∀ (N : ℕ) [NeZero N], (N : ℝ) ≤ Y ^ C →
      ∀ (χ : DirichletCharacter ℂ N) (u : ℝ), |u| ≤ Y ^ C →
      ‖∑ p ∈ dyadicPrimes Q, χ p * (p : ℂ) ^ ((u : ℂ) * I)‖ ≤
        (if χ = 1 then 96 * ((dyadicPrimes Q).card : ℝ) / (1 + |u|) else 0) +
        576000 * ((dyadicPrimes Q).card : ℝ) ^ ((2 : ℝ) / 3) := by
  obtain ⟨Q₀, hQ₀⟩ := eventually_atTop.1 (eventually_dyadic_lower hGRH)
  filter_upwards [eventually_ge_atTop 2,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (2 * C + 7)),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop Q₀)] with Y hY hYlog hY₀
  intro Q hQmin hQmax N _ hN χ u hu
  have hQlog : Real.log Y ≤ Q := by
    refine le_trans ?_ hQmin
    simpa using pow_le_pow_right₀ (show 1 ≤ Real.log Y by linarith) (show 1 ≤ 44 by decide)
  have hQ : 2 ≤ Q := by linarith
  have hQ0 : 0 < Q := by linarith
  have hcard := hQ₀ Q (hY₀.trans hQlog)
  have hlog : Real.log Q ≤ conductorLog N u (2 * Q) := by
    have hN₁ : (1 : ℝ) ≤ N := by exact_mod_cast NeZero.one_le
    have hNu : 4 ≤ 4 * (N : ℝ) * (1 + |u|) := by nlinarith [abs_nonneg u]
    exact Real.log_le_log hQ0 (by nlinarith)
  have hpow := conductorLog_pow_le hY hC hYlog hQ hQmin hQmax hN hu
  have herr := error_le_card_rpow hQ (by positivity) hcard hlog hpow
  refine (norm_twisted_prime_dyadic hGRH χ u hQ).trans (add_le_add ?_ ?_)
  · split_ifs with hχ
    · rw [← div_div, mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    · exact le_rfl
  · rw [mul_assoc]
    linarith

end Chowla.PrimeTwist
end

-- Chowla.PrimeTwist.Mixing
/-!
# Expansion for labelled points and primes

The discrepancy exponent in the normalized edge bound is two thirds.
Both constants are explicit. All dependence on the polynomial height
of the modulus is confined to the threshold on the ambient scale.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open ErdosGRH

/-- Constant in the secondary term of the edge estimate. -/
def discrepancyConst : ℝ := 8 * 5121 ^ 2 * 4 * 576000 ^ 2

/-- Constant in the main term of the edge estimate. -/
def arithmeticConst : ℝ := 4 * 18432 * 131072

theorem discrepancyConst_pos : 0 < discrepancyConst := by unfold discrepancyConst; positivity

theorem arithmeticConst_pos : 0 < arithmeticConst := by unfold arithmeticConst; positivity

theorem square_prime_error {n : ℝ} (hn : 0 < n) :
    (576000 * n ^ ((2 : ℝ) / 3)) ^ 2 =
    (576000 : ℝ) ^ 2 * n ^ 2 * n ^ (-(2 : ℝ) / 3) := by
  rw [mul_pow, ← Real.rpow_mul_natCast hn.le, mul_assoc, ← Real.rpow_two n,
    ← Real.rpow_add hn]
  congr 2
  norm_num

/-- Scale and frequency bounds for the chosen grid. -/
theorem grid_control {Y ε : ℝ} (hY : 1 ≤ Y) (hε₀ : Y⁻¹ ≤ ε) (hε₁ : ε ≤ 1) :
    let m := ⌈Y / ε⌉₊
    Y ≤ (m : ℝ) ∧ Y ≤ (m : ℝ) * ε ∧ (m : ℝ) * ε ≤ 2 * Y ∧
      ∀ z ∈ grid m, |time z| ≤ Y ^ 2 := by
  let m := ⌈Y / ε⌉₊
  have hY0 : 0 < Y := by linarith
  have he : 0 < ε := (inv_pos.mpr hY0).trans_le hε₀
  have hlo : Y ≤ (m : ℝ) * ε := (div_le_iff₀ he).mp (Nat.le_ceil _)
  have hhi : (m : ℝ) * ε ≤ 2 * Y := by
    have hceil : (m : ℝ) < Y / ε + 1 := Nat.ceil_lt_add_one (by positivity)
    have h := (lt_div_iff₀ he).mp (show (m : ℝ) - 1 < Y / ε by linarith)
    linarith
  have hm : Y ≤ (m : ℝ) := hlo.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) hε₁)
  have hm₂ : (m : ℝ) ≤ 2 * Y ^ 2 := by
    have h := (mul_le_mul_of_nonneg_left hε₀ (Nat.cast_nonneg m)).trans hhi
    rw [← div_eq_mul_inv, div_le_iff₀ hY0] at h
    linarith
  refine ⟨hm, hlo, hhi, ?_⟩
  intro z hz
  obtain ⟨hk, hl⟩ := mem_product.mp hz
  have hk' : (z.1 : ℝ) < m := by exact_mod_cast mem_range.mp hk
  have hl' : (z.2 : ℝ) < m := by exact_mod_cast mem_range.mp hl
  rw [time, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 128),
    div_le_iff₀ (by norm_num), abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) z.1, Nat.cast_nonneg (α := ℝ) z.2]

variable {ι κ : Type*} {S : Finset ι} {T : Finset κ} {P : Finset ℕ}
  {x : ι → ℝ} {y : κ → ℝ} {Y Q ε M : ℝ} {m : ℕ}

theorem mixing_of_prime_bound {b : ℕ} [NeZero b] (d : ℕ)
    (a : ι → ZMod b) {c : κ → ZMod b} (hc : ∀ j ∈ T, IsUnit (c j))
    (hQ : 0 < Q) (hY : 0 < Y) (hm : Y ≤ (m : ℝ))
    (hm₁ : Y ≤ (m : ℝ) * ε) (hm₂ : (m : ℝ) * ε ≤ 2 * Y)
    (hS : Configuration S x Y M) (hT : Configuration T y Y M)
    (hP : ∀ p ∈ P, Q ≤ (p : ℝ)) (hN : 0 < (P.card : ℝ))
    (h : PrimeBound b m P (576000 * (P.card : ℝ) ^ ((2 : ℝ) / 3))) :
    ((incidences S T P x y a c d Q ε).card : ℝ) / (P.card : ℝ) ^ 2 ≤
      discrepancyConst * M * (P.card : ℝ) ^ (-(2 : ℝ) / 3) *
        Real.sqrt ((S.card : ℝ) * T.card) +
      arithmeticConst * ((rootCount b d : ℝ) / b.totient) *
        (ε * S.card * T.card / Y) := by
  have hφ : 0 < (b.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos b)
  have hm₀ : 0 < (m : ℝ) := hY.trans_le hm
  have hs := spectrum_bound hY hm hS hT a c d h
  have hi := incidence_le_spectrum d a hc hQ hY hm₂ hS hT hP
  rw [div_le_iff₀ (by positivity), ← mul_le_mul_iff_of_pos_right
    (show 0 < (b.totient : ℝ) * (m : ℝ) ^ 2 by positivity)]
  refine hi.trans ((mul_le_mul_of_nonneg_left hs (by norm_num : (0 : ℝ) ≤ 4)).trans ?_)
  rw [square_prime_error hN, mul_add (4 : ℝ), add_mul _ _ ((P.card : ℝ) ^ 2),
    (add_mul) _ _ ((b.totient : ℝ) * (m : ℝ) ^ 2)]
  refine add_le_add ?_ ?_
  · unfold discrepancyConst
    exact le_of_eq (by ring)
  · let A := arithmeticConst * (rootCount b d : ℝ) * (P.card : ℝ) ^ 2 *
      S.card * T.card * m
    have hA : 0 ≤ A := by unfold A; have := arithmeticConst_pos; positivity
    calc
      _ = A * Y / Y := by rw [mul_div_cancel_right₀ _ hY.ne']; unfold A arithmeticConst; ring
      _ ≤ A * ((m : ℝ) * ε) / Y :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm₁ hA) hY.le
      _ = _ := by unfold A; field_simp

/-- The normalized edge bound. Only the second label family needs to
be explicitly unit-valued, since matching forces it for the first. -/
theorem eventually_mixing (hGRH : DirichletLNonvanishingRightOfHalf)
    (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ Y : ℝ in atTop, ∀ Q ε M : ℝ, Real.log Y ^ 44 ≤ Q → Q ≤ Y → Y⁻¹ ≤ ε → ε ≤ 1 →
      ∀ (b : ℕ) [NeZero b], (b : ℝ) ≤ Y ^ C → ∀ (d : ℕ)
        {ι κ : Type*} (S : Finset ι) (T : Finset κ) (x : ι → ℝ) (y : κ → ℝ) (a : ι → ZMod b)
        (c : κ → ZMod b), Configuration S x Y M → Configuration T y Y M →
      (∀ j ∈ T, IsUnit (c j)) →
      ((incidences S T (dyadicPrimes Q) x y a c d Q ε).card : ℝ) /
        ((dyadicPrimes Q).card : ℝ) ^ 2 ≤
      discrepancyConst * M * ((dyadicPrimes Q).card : ℝ) ^ (-(2 : ℝ) / 3) *
        Real.sqrt ((S.card : ℝ) * T.card) +
      arithmeticConst * ((rootCount b d : ℝ) / b.totient) * (ε * S.card * T.card / Y) := by
  obtain ⟨Q₀, hQ₀⟩ := eventually_atTop.mp (eventually_dyadic_lower hGRH)
  filter_upwards [eventually_ge_atTop 2,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 2),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop Q₀),
    eventually_norm_twisted_prime_expansion hGRH (max C 2) (le_max_of_le_left hC)]
    with Y hY hYlog hY₀ hprime
  intro Q ε M hQmin hQmax hε₀ hε₁ b _ hb d ι κ S T x y a c hS hT hc
  have hQlog : Real.log Y ≤ Q := by
    refine le_trans ?_ hQmin
    simpa using pow_le_pow_right₀ (show 1 ≤ Real.log Y by linarith) (show 1 ≤ 44 by decide)
  have hQ : 2 ≤ Q := hYlog.trans hQlog
  have hN : 0 < ((dyadicPrimes Q).card : ℝ) := by
    have hp : 0 < Q / Real.log Q := div_pos (by linarith) (Real.log_pos (by linarith))
    linarith [hQ₀ Q (hY₀.trans hQlog)]
  obtain ⟨hm, hm₁, hm₂, htime⟩ := grid_control (by linarith : 1 ≤ Y) hε₀ hε₁
  refine mixing_of_prime_bound d a hc (by linarith) (by linarith) hm hm₁ hm₂ hS hT
    (fun p hp => (mem_dyadicPrimes.mp hp).1) hN ?_
  intro χ z hz
  have hb' : (b : ℝ) ≤ Y ^ (max C 2) :=
    hb.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_left _ _))
  have hu : |time z| ≤ Y ^ (max C 2) := by
    refine (htime z hz).trans ?_
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_right _ _)
  exact hprime Q hQmin hQmax b hb' χ (time z) hu

end Chowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.Labels
/-!
# Edge-set versions of the expansion theorem

These statements allow an arbitrary subcollection of labelled edges,
including restrictions that depend on both endpoints. The label count
keeps multiplicities of distinct prime pairs on each edge.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open ErdosGRH

variable {ι κ : Type*} {b : ℕ} [NeZero b]

/-- Each retained edge has its two prime labels and satisfies the location constraint. -/
def Located (S : Finset ι) (T : Finset κ) (E : ι → κ → Finset (ℕ × ℕ))
    (x : ι → ℝ) (y : κ → ℝ) (Q ε : ℝ) : Prop :=
  ∀ i ∈ S, ∀ j ∈ T, ∀ ⦃p q : ℕ⦄, (p,q) ∈ E i j →
    p ∈ dyadicPrimes Q ∧ q ∈ dyadicPrimes Q ∧
      |(p : ℝ) * x i - q * y j| ≤ ε * Q

/-- Both primes are units modulo \(b\) and the power congruence holds. -/
def Compatible (S : Finset ι) (T : Finset κ) (E : ι → κ → Finset (ℕ × ℕ))
    (a : ι → ZMod b) (c : κ → ZMod b) (d : ℕ) : Prop :=
  ∀ i ∈ S, ∀ j ∈ T, ∀ ⦃p q : ℕ⦄, (p,q) ∈ E i j → Matches d (a i) (c j) p q

omit [NeZero b] in
theorem label_count_le {S : Finset ι} {T : Finset κ} {E : ι → κ → Finset (ℕ × ℕ)}
    {x : ι → ℝ} {y : κ → ℝ} {a : ι → ZMod b} {c : κ → ZMod b}
    {d : ℕ} {Q ε : ℝ} (hE : Located S T E x y Q ε) (hcon : Compatible S T E a c d) :
    (∑ i ∈ S, ∑ j ∈ T, (E i j).card) ≤ (incidences S T (dyadicPrimes Q) x y a c d Q ε).card := by
  let P := dyadicPrimes Q
  let A := fun i j => (P ×ˢ P).filter (fun e =>
    Matches d (a i) (c j) e.1 e.2 ∧ |(e.1 : ℝ) * x i - e.2 * y j| ≤ ε * Q)
  calc
    _ ≤ ∑ i ∈ S, ∑ j ∈ T, (A i j).card := by
      refine sum_le_sum fun i hi => sum_le_sum fun j hj => card_le_card ?_
      rintro ⟨p,q⟩ hpq
      obtain ⟨hp, hq, hloc⟩ := hE i hi j hj hpq
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hp, hq⟩, hcon i hi j hj hpq, hloc⟩
    _ = _ := by
      simp only [incidences, A, P, card_eq_sum_ones, sum_filter, sum_product]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm]

theorem eventually_labelled_mixing (hGRH : DirichletLNonvanishingRightOfHalf)
    (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ Y : ℝ in atTop, ∀ Q ε M : ℝ, Real.log Y ^ 44 ≤ Q → Q ≤ Y → Y⁻¹ ≤ ε → ε ≤ 1 →
      ∀ (b : ℕ) [NeZero b], (b : ℝ) ≤ Y ^ C → ∀ (d : ℕ)
        {ι κ : Type*} (S : Finset ι) (T : Finset κ) (x : ι → ℝ) (y : κ → ℝ) (a : ι → ZMod b)
        (c : κ → ZMod b) (E : ι → κ → Finset (ℕ × ℕ)),
      Configuration S x Y M → Configuration T y Y M → (∀ j ∈ T, IsUnit (c j)) →
      Located S T E x y Q ε → Compatible S T E a c d →
      ((∑ i ∈ S, ∑ j ∈ T, (E i j).card : ℕ) : ℝ) / ((dyadicPrimes Q).card : ℝ) ^ 2 ≤
      discrepancyConst * M * ((dyadicPrimes Q).card : ℝ) ^ (-(2 : ℝ) / 3) *
        Real.sqrt ((S.card : ℝ) * T.card) +
      arithmeticConst * ((rootCount b d : ℝ) / b.totient) * (ε * S.card * T.card / Y) := by
  filter_upwards [eventually_mixing hGRH C hC] with Y h
  intro Q ε M hQ₁ hQ₂ hε₁ hε₂ b _ hb d ι κ S T x y a c E hS hT hc hE hcon
  exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr (label_count_le hE hcon))
    (by positivity)).trans (h Q ε M hQ₁ hQ₂ hε₁ hε₂ b hb d S T x y a c hS hT hc)

theorem eventually_self_mixing (hGRH : DirichletLNonvanishingRightOfHalf)
    (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ Y : ℝ in atTop, ∀ Q ε M : ℝ, Real.log Y ^ 44 ≤ Q → Q ≤ Y → Y⁻¹ ≤ ε → ε ≤ 1 →
      ∀ (b : ℕ) [NeZero b], (b : ℝ) ≤ Y ^ C → ∀ (d : ℕ), 0 < d →
      ∀ {ι : Type*} (S : Finset ι) (x : ι → ℝ) (a : ι → ZMod b) (E : ι → ι → Finset (ℕ × ℕ)),
      Configuration S x Y M → (∀ i ∈ S, IsUnit (a i)) →
      Located S S E x x Q ε → Compatible S S E a a d →
      ((∑ i ∈ S, ∑ j ∈ S, (E i j).card : ℕ) : ℝ) / ((dyadicPrimes Q).card : ℝ) ^ 2 ≤
      discrepancyConst * M * ((dyadicPrimes Q).card : ℝ) ^ (-(2 : ℝ) / 3) * S.card +
      arithmeticConst * (rootLoss d / Real.sqrt b) * (ε * S.card * S.card / Y) := by
  filter_upwards [eventually_ge_atTop 1,
    eventually_labelled_mixing hGRH C hC] with Y hY h
  intro Q ε M hQ₁ hQ₂ hε₁ hε₂ b _ hb d hd ι S x a E hS ha hE hcon
  have hY₀ : 0 < Y := by linarith
  have hε : 0 < ε := (inv_pos.mpr hY₀).trans_le hε₁
  have H := h Q ε M hQ₁ hQ₂ hε₁ hε₂ b hb d S S x x a a E hS hS ha hE hcon
  rw [← sq (S.card : ℝ), Real.sqrt_sq (Nat.cast_nonneg _)] at H
  exact H.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (rootCount_ratio hd b) arithmeticConst_pos.le) (by positivity)))

theorem eventually_location_mixing (hGRH : DirichletLNonvanishingRightOfHalf) :
    ∀ᶠ Y : ℝ in atTop, ∀ Q ε M : ℝ, Real.log Y ^ 44 ≤ Q → Q ≤ Y → Y⁻¹ ≤ ε → ε ≤ 1 →
      ∀ {ι κ : Type*} (S : Finset ι) (T : Finset κ) (x : ι → ℝ) (y : κ → ℝ)
        (E : ι → κ → Finset (ℕ × ℕ)),
      Configuration S x Y M → Configuration T y Y M → Located S T E x y Q ε →
      ((∑ i ∈ S, ∑ j ∈ T, (E i j).card : ℕ) : ℝ) / ((dyadicPrimes Q).card : ℝ) ^ 2 ≤
      discrepancyConst * M * ((dyadicPrimes Q).card : ℝ) ^ (-(2 : ℝ) / 3) *
        Real.sqrt ((S.card : ℝ) * T.card) +
      arithmeticConst * (ε * S.card * T.card / Y) := by
  filter_upwards [eventually_labelled_mixing hGRH 0 le_rfl] with Y h
  intro Q ε M hQ₁ hQ₂ hε₁ hε₂ ι κ S T x y E hS hT hE
  have hcon : Compatible S T E (fun _ => (1 : ZMod 1)) (fun _ => 1) 1 := by
    intro i hi j hj p q _
    exact ⟨by rw [Subsingleton.elim (p : ZMod 1) 1]; exact isUnit_one,
      by rw [Subsingleton.elim (q : ZMod 1) 1]; exact isUnit_one, Subsingleton.elim _ _⟩
  have H := h Q ε M hQ₁ hQ₂ hε₁ hε₂ 1 (by simp) 1 S T x y (fun _ => 1)
    (fun _ => 1) E hS hT (fun _ _ => isUnit_one) hE hcon
  simpa only [rootCount_one, Nat.totient_one, Nat.cast_one, div_one, mul_one] using H

theorem eventually_location_self (hGRH : DirichletLNonvanishingRightOfHalf) :
    ∀ᶠ Y : ℝ in atTop, ∀ Q ε M : ℝ, Real.log Y ^ 44 ≤ Q → Q ≤ Y → Y⁻¹ ≤ ε → ε ≤ 1 →
      ∀ {ι : Type*} (S : Finset ι) (x : ι → ℝ) (E : ι → ι → Finset (ℕ × ℕ)),
      Configuration S x Y M → Located S S E x x Q ε →
      ((∑ i ∈ S, ∑ j ∈ S, (E i j).card : ℕ) : ℝ) / ((dyadicPrimes Q).card : ℝ) ^ 2 ≤
      discrepancyConst * M * ((dyadicPrimes Q).card : ℝ) ^ (-(2 : ℝ) / 3) * S.card +
      arithmeticConst * (ε * S.card * S.card / Y) := by
  filter_upwards [eventually_location_mixing hGRH] with Y h
  intro Q ε M hQ₁ hQ₂ hε₁ hε₂ ι S x E hS hE
  have H := h Q ε M hQ₁ hQ₂ hε₁ hε₂ S S x x E hS hS hE
  rwa [← sq (S.card : ℝ), Real.sqrt_sq (Nat.cast_nonneg _)] at H

end Chowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.PrimeKernel
/-!
# Pointwise majorization of the prescribed prime edges

For each pair of positions the grid kernel counts every retained prime
pair with positive weight. Splitting off the summable principal tail
leaves a nonnegative spectral weight controlled by the prime error.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

variable {P : Finset ℕ} {m : ℕ} {Y Q : ℝ}

/-- Spectral weight of the entire prime band. -/
def primeWeight (P : Finset ℕ) (z : ℕ × ℕ) : ℝ :=
  ‖primeSum P (1 : DirichletCharacter ℂ 1) (time z)‖ ^ 2

/-- Residual weight after removal of the summable part. -/
def residual (P : Finset ℕ) (z : ℕ × ℕ) : ℝ :=
  max (primeWeight P z - 18432 * (P.card : ℝ) ^ 2 * tailWeight (time z)) 0

theorem residual_nonneg (P : Finset ℕ) (z : ℕ × ℕ) : 0 ≤ residual P z := le_max_right _ _

theorem residual_le {E : ℝ} (h : PrimeBound 1 m P E) {z : ℕ × ℕ} (hz : z ∈ grid m) :
    residual P z ≤ 2 * E ^ 2 := by
  have hb := h.squared (1 : DirichletCharacter ℂ 1) 1 hz
  simp only [one_pow, inv_one, principalCoeff, ite_true] at hb
  exact max_le (sub_le_iff_le_add.mpr hb) (by positivity)

theorem weight_split (P : Finset ℕ) (z : ℕ × ℕ) {r : ℝ} (hr : r ≤ 1) :
    primeWeight P z * r ≤ residual P z * r + 18432 * (P.card : ℝ) ^ 2 * tailWeight (time z) := by
  have hw : 0 ≤ primeWeight P z := sq_nonneg _
  have hdiff : 0 ≤ primeWeight P z - residual P z := by
    exact sub_nonneg.mpr (max_le (sub_le_self _ (mul_nonneg (by positivity)
      (tailWeight_nonneg _))) hw)
  have ht := le_max_left (primeWeight P z - 18432 * (P.card : ℝ) ^ 2 * tailWeight (time z)) 0
  change _ ≤ residual P z at ht
  nlinarith [mul_le_of_le_one_right hdiff hr]

theorem shifted_prime_series (hP : ∀ p ∈ P, p ≠ 0) (a t : ℝ) :
    series P (fun _ => 1) (fun p => a + Real.log p) t =
      osc t a * primeSum P (1 : DirichletCharacter ℂ 1) t := by
  rw [series, primeSum, mul_sum]
  refine sum_congr rfl fun p hp => ?_
  have hu : IsUnit (p : ZMod 1) := by rw [Subsingleton.elim (p : ZMod 1) 1]; exact isUnit_one
  rw [one_mul, osc_add, osc_log_nat t (hP p hp), MulChar.one_apply hu, one_mul]

theorem prime_grid_identity (hP : ∀ p ∈ P, p ≠ 0) (m : ℕ) (a c : ℝ) :
    (∑ p ∈ P, ∑ q ∈ P, fejer m (a + Real.log p - (c + Real.log q))) =
      ∑ z ∈ grid m, primeWeight P z * (osc (time z) (a - c)).re := by
  have h := congrArg Complex.re (grid_series m P P (fun _ => 1) (fun _ => 1)
    (fun p => a + Real.log p) (fun q => c + Real.log q))
  simp only [Complex.re_sum, map_one, one_mul, ofReal_re] at h
  rw [← h]
  refine sum_congr rfl fun z _ => ?_
  rw [shifted_prime_series hP, shifted_prime_series hP, map_mul, mul_mul_mul_comm,
    ← osc_sub, Complex.mul_conj, Complex.normSq_eq_norm_sq, mul_re, ofReal_re, ofReal_im,
    mul_zero, sub_zero, primeWeight, mul_comm]

theorem prime_edge_majorant {x y : ℝ} (hQ : 0 < Q) (hY : 0 < Y) (hm : (m : ℝ) ≤ 2 * Y)
    (hx : Y / 10 ≤ x) (hy : Y / 10 ≤ y) (E : Finset (ℕ × ℕ))
    (hE : ∀ ⦃p q : ℕ⦄, (p,q) ∈ E → p ∈ dyadicPrimes Q ∧ q ∈ dyadicPrimes Q ∧
      |(p : ℝ) * x - q * y| ≤ Q) :
    (E.card : ℝ) * (m : ℝ) ^ 2 ≤ 4 * ∑ z ∈ grid m, primeWeight (dyadicPrimes Q) z *
      (osc (time z) (Real.log x - Real.log y)).re := by
  have hp₀ : ∀ p ∈ dyadicPrimes Q, p ≠ 0 := fun p hp => (mem_dyadicPrimes.mp hp).2.2.ne_zero
  have hsub : E ⊆ dyadicPrimes Q ×ˢ dyadicPrimes Q := fun _ he =>
    mem_product.mpr ⟨(hE he).1, (hE he).2.1⟩
  rw [← prime_grid_identity hp₀, ← nsmul_eq_mul, ← sum_const]
  let F := fun pq : ℕ × ℕ =>
    fejer m (Real.log x + Real.log pq.1 - (Real.log y + Real.log pq.2))
  calc
    _ ≤ 4 * ∑ pq ∈ E, F pq := by
      rw [mul_sum]
      refine sum_le_sum fun pq hpq => ?_
      obtain ⟨hp, hq, hloc⟩ := hE hpq
      exact kernel_large_on_edge hQ hY (ε := 1) (by simpa using hm) hx hy
        (mem_dyadicPrimes.mp hp).1 (mem_dyadicPrimes.mp hq).1 (by simpa using hloc)
    _ ≤ 4 * ∑ pq ∈ dyadicPrimes Q ×ˢ dyadicPrimes Q, F pq :=
      mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => fejer_nonneg _ _)) (by norm_num)
    _ = _ := by rw [sum_product]

theorem prime_edge_split {x y : ℝ} (hQ : 0 < Q) (hY : 0 < Y) (hm : (m : ℝ) ≤ 2 * Y)
    (hx : Y / 10 ≤ x) (hy : Y / 10 ≤ y) (E : Finset (ℕ × ℕ))
    (hE : ∀ ⦃p q : ℕ⦄, (p,q) ∈ E → p ∈ dyadicPrimes Q ∧ q ∈ dyadicPrimes Q ∧
      |(p : ℝ) * x - q * y| ≤ Q) :
    (E.card : ℝ) * (m : ℝ) ^ 2 ≤ 4 * ((∑ z ∈ grid m, residual (dyadicPrimes Q) z *
      (osc (time z) (Real.log x - Real.log y)).re) +
        18432 * ((dyadicPrimes Q).card : ℝ) ^ 2 * (131072 * (m : ℝ))) := by
  refine (prime_edge_majorant hQ hY hm hx hy E hE).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have hbound : ∀ z, (osc (time z) (Real.log x - Real.log y)).re ≤ 1 :=
    fun z => (Complex.re_le_norm _).trans (norm_osc _ _).le
  refine (sum_le_sum (fun z _ => weight_split (dyadicPrimes Q) z (hbound z))).trans ?_
  rw [sum_add_distrib, ← mul_sum]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (grid_tail m) (by positivity))

end Chowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.Comparison
/-!
# Spectral domination for the four-step path argument

The error matrix is the real part of a nonnegative combination of
rank-one matrices. Its quadratic form is bounded for arbitrary signed
inputs via the same grid estimate as in the expansion argument.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open Chowla.Paths
variable {ι : Type*} [Fintype ι] {P : Finset ℕ} {m : ℕ} {Y M Q : ℝ}
  {x : ι → ℝ} {E : ι → ι → Finset (ℕ × ℕ)}

/-- The kernel of the residual prime multiplier. -/
def errorMatrix (Y : ℝ) (P : Finset ℕ) (m : ℕ) (x : ι → ℝ) (i j : ι) : ℝ :=
  (4 * Y / ((m : ℝ) ^ 2 * (P.card : ℝ) ^ 2)) * gramKernel m x (residual P) i j

theorem errorMatrix_form (Y : ℝ) (P : Finset ℕ) (m : ℕ) (x f : ι → ℝ) :
    form (1 / Y) (errorMatrix Y P m x) univ univ f f =
      ((1 / Y) ^ 2 * (4 * Y / ((m : ℝ) ^ 2 * (P.card : ℝ) ^ 2))) *
        ∑ z ∈ grid m, residual P z * energy univ x f z := by
  rw [← gram_identity, form]
  simp only [avg, errorMatrix, mul_assoc, ← mul_sum]
  ring

theorem errorMatrix_small (hY : 0 < Y) (hm : Y ≤ (m : ℝ))
    (hx : Configuration univ x Y M) (hN : 0 < (P.card : ℝ))
    (h : PrimeBound 1 m P (576000 * (P.card : ℝ) ^ ((2 : ℝ) / 3))) :
    SmallForm (1 / Y) (discrepancyConst * M * (P.card : ℝ) ^ (-(2 : ℝ) / 3))
      (errorMatrix Y P m x) := by
  intro f
  have hm₀ : 0 < (m : ℝ) := hY.trans_le hm
  have hn : 0 ≤ ∑ z ∈ grid m, residual P z * energy univ x f z :=
    sum_nonneg fun z _ => mul_nonneg (residual_nonneg _ _) (energy_nonneg _ _ _ _)
  have hgrid : ∑ z ∈ grid m, residual P z * energy univ x f z ≤
      (2 * (576000 * (P.card : ℝ) ^ ((2 : ℝ) / 3)) ^ 2) *
        (((5121 * (m : ℝ)) ^ 2 * (4 * M)) * ∑ i, f i ^ 2) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_energy_le hY hm hx f) (by positivity))
    rw [mul_sum]
    exact sum_le_sum fun z hz =>
      mul_le_mul_of_nonneg_right (residual_le h hz) (energy_nonneg _ _ _ _)
  rw [errorMatrix_form, abs_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left hgrid (by positivity)).trans ?_
  rw [dot_sq, avg, square_prime_error hN]
  unfold discrepancyConst
  apply le_of_eq
  field_simp
  ring

theorem entrywise_comparison (hY : 0 < Y) (hQ : 0 < Q) (hm : Y ≤ (m : ℝ))
    (hm₂ : (m : ℝ) ≤ 2 * Y) (hx : Configuration univ x Y M)
    (hN : 0 < ((dyadicPrimes Q).card : ℝ)) (hE : Located univ univ E x x Q 1)
    (i j : ι) :
    ((E i j).card : ℝ) * Y / ((dyadicPrimes Q).card : ℝ) ^ 2 ≤
      arithmeticConst + errorMatrix Y (dyadicPrimes Q) m x i j := by
  have hm₀ : 0 < (m : ℝ) := hY.trans_le hm
  have hloc : ∀ ⦃p q : ℕ⦄, (p,q) ∈ E i j →
      p ∈ dyadicPrimes Q ∧ q ∈ dyadicPrimes Q ∧ |(p : ℝ) * x i - q * x j| ≤ Q := by
    intro p q hpq
    simpa only [one_mul] using hE i (mem_univ _) j (mem_univ _) hpq
  have h := prime_edge_split hQ hY hm₂ (hx.scale i (mem_univ _)).1
    (hx.scale j (mem_univ _)).1 (E i j) hloc
  let F := fun t : ℝ => t * Y / ((m : ℝ) ^ 2 * ((dyadicPrimes Q).card : ℝ) ^ 2)
  have hmono : Monotone F := fun _ _ hst =>
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hst hY.le) (by positivity)
  have hh := hmono h
  have hl : F (((E i j).card : ℝ) * (m : ℝ) ^ 2) =
      ((E i j).card : ℝ) * Y / ((dyadicPrimes Q).card : ℝ) ^ 2 := by
    unfold F
    field_simp
  rw [hl] at hh
  refine hh.trans ?_
  calc
    _ = arithmeticConst * (Y / m) + errorMatrix Y (dyadicPrimes Q) m x i j := by
      unfold F arithmeticConst errorMatrix gramKernel
      field_simp
      ring
    _ ≤ _ := add_le_add
      (mul_le_of_le_one_right arithmeticConst_pos.le ((div_le_one hm₀).mpr hm)) le_rfl

/-- The precise majorant used in the weighted path lemma. -/
theorem majorant_of_prime_bound (hY : 0 < Y) (hQ : 0 < Q) (hm : Y ≤ (m : ℝ))
    (hm₂ : (m : ℝ) ≤ 2 * Y) (hx : Configuration univ x Y M)
    (hN : 0 < ((dyadicPrimes Q).card : ℝ)) (hE : Located univ univ E x x Q 1)
    (h : PrimeBound 1 m (dyadicPrimes Q)
      (576000 * ((dyadicPrimes Q).card : ℝ) ^ ((2 : ℝ) / 3))) :
    Majorant (1 / Y) arithmeticConst
      (discrepancyConst * M * ((dyadicPrimes Q).card : ℝ) ^ (-(2 : ℝ) / 3))
      (fun i j => ((E i j).card : ℝ) * Y / ((dyadicPrimes Q).card : ℝ) ^ 2) := by
  have hM := hx.density.nonneg
  have hC := discrepancyConst_pos
  exact ⟨by unfold arithmeticConst; norm_num, by positivity,
    errorMatrix Y (dyadicPrimes Q) m x, entrywise_comparison hY hQ hm hm₂ hx hN hE,
    errorMatrix_small hY hm hx hN h⟩

end Chowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.FrequencyGrid
/-!
# Detecting displacement and simultaneous phases on a finite grid

A short displacement interval contributes a Fejér kernel. An arbitrary
finite set of additional frequencies contributes a squared norm. The
coefficients of its exponential sum can depend on the marked vertices.
Expansion translates the earlier grid by every frequency difference.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

variable {ι κ γ : Type*}

theorem osc_add_left (s t a : ℝ) : osc (s + t) a = osc s a * osc t a := by
  rw [osc, osc, osc, ← Complex.exp_add]
  congr 1
  push_cast
  ring

def diffTime (u : γ → ℝ) (k l : γ) (z : ℕ × ℕ) : ℝ := time z + u k - u l

def diffWeight (v : γ → ι → ℂ) (k l : γ) (i : ι) : ℂ := v k i * conj (v l i)

def markPhase (x : ι → ℝ) (y : κ → ℝ) (u : γ → ℝ) (v : γ → ι → ℂ)
    (w : γ → κ → ℂ) (k : γ) (r : ι × ℕ) (s : κ × ℕ) : ℂ :=
  (v k r.1 * osc (u k) (pairLog x r)) * conj (w k s.1 * osc (u k) (pairLog y s))

/-- Simultaneous detection of a displacement and several phase constraints. -/
def testKernel (m : ℕ) (L : Finset γ) (θ : ℝ)
    (x : ι → ℝ) (y : κ → ℝ) (u : γ → ℝ) (v : γ → ι → ℂ) (w : γ → κ → ℂ)
    (r : ι × ℕ) (s : κ × ℕ) : ℝ :=
  fejer m (pairLog x r - pairLog y s - θ) *
    ‖∑ k ∈ L, markPhase x y u v w k r s‖ ^ 2

theorem testKernel_nonneg (m : ℕ) (L : Finset γ) (θ : ℝ)
    (x : ι → ℝ) (y : κ → ℝ) (u : γ → ℝ) (v : γ → ι → ℂ) (w : γ → κ → ℂ)
    (r : ι × ℕ) (s : κ × ℕ) : 0 ≤ testKernel m L θ x y u v w r s :=
  mul_nonneg (fejer_nonneg _ _) (sq_nonneg _)

theorem testKernel_large {m : ℕ} {L : Finset γ} {θ : ℝ}
    {x : ι → ℝ} {y : κ → ℝ} {u : γ → ℝ} {v : γ → ι → ℂ} {w : γ → κ → ℂ}
    {r : ι × ℕ} {s : κ × ℕ} (hd : (m : ℝ) * |pairLog x r - pairLog y s - θ| ≤ 64)
    (hφ : ∀ k ∈ L, 1 / 2 ≤ (markPhase x y u v w k r s).re) :
    (m : ℝ) ^ 2 * (L.card : ℝ) ^ 2 ≤ 16 * testKernel m L θ x y u v w r s := by
  have hsum := sum_le_sum hφ
  rw [sum_const, nsmul_eq_mul, ← Complex.re_sum] at hsum
  have hn := hsum.trans (Complex.re_le_norm _)
  have hsq : (L.card : ℝ) ^ 2 ≤ 4 * ‖∑ k ∈ L, markPhase x y u v w k r s‖ ^ 2 := by
    nlinarith [pow_le_pow_left₀ (by positivity) hn 2]
  refine (mul_le_mul (fejer_large hd) hsq (sq_nonneg _)
    (mul_nonneg (by norm_num) (fejer_nonneg _ _))).trans ?_
  unfold testKernel
  exact le_of_eq (by ring)

theorem phase_pair_identity (θ : ℝ)
    (x : ι → ℝ) (y : κ → ℝ) (u : γ → ℝ) (v : γ → ι → ℂ) (w : γ → κ → ℂ)
    (r : ι × ℕ) (s : κ × ℕ) (k l : γ) (z : ℕ × ℕ) :
    osc (time z) (pairLog x r - pairLog y s - θ) *
      (markPhase x y u v w k r s * conj (markPhase x y u v w l r s)) =
      conj (osc (time z) θ) *
        ((diffWeight v k l r.1 * osc (diffTime u k l z) (pairLog x r)) *
        conj (diffWeight w k l s.1 * osc (diffTime u k l z) (pairLog y s))) := by
  simp only [markPhase, diffWeight, diffTime, osc_sub, osc_sub_left, osc_add_left,
    map_mul, starRingEnd_self_apply]
  ring

/-- Frequency index and grid index together. -/
def tests (L : Finset γ) (m : ℕ) := (L ×ˢ L) ×ˢ grid m

theorem testKernel_expand (m : ℕ) (L : Finset γ) (θ : ℝ)
    (x : ι → ℝ) (y : κ → ℝ) (u : γ → ℝ) (v : γ → ι → ℂ) (w : γ → κ → ℂ)
    (r : ι × ℕ) (s : κ × ℕ) :
    (testKernel m L θ x y u v w r s : ℂ) =
      ∑ t ∈ tests L m, conj (osc (time t.2) θ) *
        ((diffWeight v t.1.1 t.1.2 r.1 * osc (diffTime u t.1.1 t.1.2 t.2) (pairLog x r)) *
        conj (diffWeight w t.1.1 t.1.2 s.1 * osc (diffTime u t.1.1 t.1.2 t.2) (pairLog y s))) := by
  rw [testKernel, ofReal_mul, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum,
    sum_mul, mul_sum, tests, sum_product, sum_product]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [← grid_sum_osc, sum_mul]
  exact sum_congr rfl fun z _ => phase_pair_identity θ x y u v w r s k l z

theorem series_prime_product {P : Finset ℕ} (hP : ∀ p ∈ P, p ≠ 0)
    (S : Finset ι) (x : ι → ℝ) (v : ι → ℂ) (t : ℝ) :
    series (S ×ˢ P) (fun r => v r.1) (pairLog x) t =
      series S v (Real.log ∘ x) t * primeSum P (1 : DirichletCharacter ℂ 1) t := by
  rw [series, series, sum_product, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_assoc, ← shifted_prime_series hP]
  simp [series, pairLog, mul_sum]

theorem testKernel_sum_le {P : Finset ℕ} (hP : ∀ p ∈ P, p ≠ 0)
    (m : ℕ) (L : Finset γ) (θ : ℝ) (S : Finset ι) (T : Finset κ)
    (x : ι → ℝ) (y : κ → ℝ) (u : γ → ℝ) (v : γ → ι → ℂ) (w : γ → κ → ℂ) :
    (∑ e ∈ (S ×ˢ P) ×ˢ (T ×ˢ P), testKernel m L θ x y u v w e.1 e.2) ≤
      ∑ k ∈ L, ∑ l ∈ L, ∑ z ∈ grid m,
        ‖series S (diffWeight v k l) (Real.log ∘ x) (diffTime u k l z)‖ *
        ‖series T (diffWeight w k l) (Real.log ∘ y) (diffTime u k l z)‖ *
        ‖primeSum P (1 : DirichletCharacter ℂ 1) (diffTime u k l z)‖ ^ 2 := by
  let F := fun t : (γ × γ) × (ℕ × ℕ) =>
    ‖series S (diffWeight v t.1.1 t.1.2) (Real.log ∘ x) (diffTime u t.1.1 t.1.2 t.2)‖ *
    ‖series T (diffWeight w t.1.1 t.1.2) (Real.log ∘ y) (diffTime u t.1.1 t.1.2 t.2)‖ *
    ‖primeSum P (1 : DirichletCharacter ℂ 1) (diffTime u t.1.1 t.1.2 t.2)‖ ^ 2
  refine le_trans ?_ (le_of_eq (show ∑ t ∈ tests L m, F t = _ by
    rw [tests, sum_product, sum_product]))
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sum]
  simp_rw [testKernel_expand]
  rw [sum_comm]
  refine norm_sum_le_of_le _ fun t _ => ?_
  rw [← mul_sum, norm_mul, norm_conj, norm_osc, one_mul, sum_product]
  let τ := diffTime u t.1.1 t.1.2 t.2
  let A := fun r : ι × ℕ => diffWeight v t.1.1 t.1.2 r.1 * osc τ (pairLog x r)
  let B := fun s : κ × ℕ => diffWeight w t.1.1 t.1.2 s.1 * osc τ (pairLog y s)
  change ‖∑ r ∈ S ×ˢ P, ∑ s ∈ T ×ˢ P, A r * conj (B s)‖ ≤ F t
  simp_rw [← mul_sum, ← map_sum]
  rw [← sum_mul]
  change ‖series (S ×ˢ P) (fun r => diffWeight v t.1.1 t.1.2 r.1) (pairLog x) τ *
    conj (series (T ×ˢ P) (fun s => diffWeight w t.1.1 t.1.2 s.1) (pairLog y) τ)‖ ≤ F t
  rw [series_prime_product hP, series_prime_product hP, norm_mul, norm_conj, norm_mul, norm_mul]
  unfold F τ
  exact le_of_eq (by ring)

end Chowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.Majorant
/-!
# The spectral input to the labelled path lemma

The threshold on the ambient scale is independent of the finite type of
vertices. The estimate holds for every prescribed subset of edges.
Separation implies a unit interval multiplicity of at most two.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open ErdosGRH Chowla.Paths

theorem tendsto_dyadic_card (hGRH : DirichletLNonvanishingRightOfHalf) :
    Tendsto (fun Q : ℝ => ((dyadicPrimes Q).card : ℝ)) atTop atTop := by
  refine tendsto_atTop.mpr fun A => ?_
  let B := max A 1
  have hB : 0 < B := zero_lt_one.trans_le (le_max_right _ _)
  have hsmall := Real.isLittleO_log_id_atTop.def (show 0 < 1 / (8 * B) by positivity)
  filter_upwards [eventually_ge_atTop 2, eventually_dyadic_lower hGRH, hsmall] with Q hQ hN h
  have hQ₀ : 0 < Q := by linarith
  have hlog : 0 < Real.log Q := Real.log_pos (by linarith)
  change ‖Real.log Q‖ ≤ 1 / (8 * B) * ‖Q‖ at h
  rw [Real.norm_of_nonneg hlog.le, Real.norm_of_nonneg hQ₀.le, div_mul_eq_mul_div,
    one_mul, le_div_iff₀ (by positivity)] at h
  have hh : 8 * B ≤ Q / Real.log Q := (le_div_iff₀ hlog).mpr (by linarith)
  exact (le_max_left A 1).trans (by linarith [hh.trans hN] : B ≤ ((dyadicPrimes Q).card : ℝ))

theorem eventually_absorb_discrepancy (hGRH : DirichletLNonvanishingRightOfHalf) :
    ∀ᶠ Q : ℝ in atTop, 0 < ((dyadicPrimes Q).card : ℝ) ∧
      discrepancyConst * 2 * ((dyadicPrimes Q).card : ℝ) ^ (-(2 : ℝ) / 3) ≤
        ((dyadicPrimes Q).card : ℝ) ^ (-(1 : ℝ) / 3) := by
  have ht := tendsto_dyadic_card hGRH
  have hp := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 3 by norm_num)).comp ht
  filter_upwards [ht.eventually (eventually_gt_atTop 0),
    hp.eventually (eventually_ge_atTop (discrepancyConst * 2))] with Q hQ h
  refine ⟨hQ, ?_⟩
  let n := ((dyadicPrimes Q).card : ℝ)
  change discrepancyConst * 2 ≤ n ^ ((1 : ℝ) / 3) at h
  refine (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ n ^ (-(2 : ℝ) / 3))).trans ?_
  rw [← Real.rpow_add (show 0 < n from hQ), show (1 : ℝ) / 3 + -2 / 3 = -1 / 3 by ring]

theorem separation_localBound {ι : Type*} (S : Finset ι) {x : ι → ℝ}
    (hsep : ∀ i j, i ≠ j → 1 ≤ |x i - x j|) : LocalBound S x 2 := by
  classical
  have hhalf : ∀ a : ℝ, (S.filter fun i => a ≤ x i ∧ x i ≤ a + 1 / 2).card ≤ 1 := by
    intro a
    refine card_le_one.mpr ?_
    intro i hi j hj
    obtain ⟨_, hi₁, hi₂⟩ := mem_filter.mp hi
    obtain ⟨_, hj₁, hj₂⟩ := mem_filter.mp hj
    by_contra hij
    have hlt : |x i - x j| < 1 := by rw [abs_lt]; constructor <;> linarith
    exact (hsep i j hij).not_gt hlt
  intro a
  let L := S.filter fun i => a ≤ x i ∧ x i ≤ a + 1 / 2
  let R := S.filter fun i => a + 1 / 2 ≤ x i ∧ x i ≤ a + 1 / 2 + 1 / 2
  have hsub : S.filter (fun i => a ≤ x i ∧ x i ≤ a + 1) ⊆ L ∪ R := by
    intro i hi
    obtain ⟨hi, hi₁, hi₂⟩ := mem_filter.mp hi
    rcases le_total (x i) (a + 1 / 2) with h | h
    · exact mem_union.mpr (.inl (mem_filter.mpr ⟨hi, hi₁, h⟩))
    · exact mem_union.mpr (.inr (mem_filter.mpr ⟨hi, h, by linarith⟩))
  exact_mod_cast (card_le_card hsub).trans
    ((card_union_le L R).trans (Nat.add_le_add (hhalf a) (hhalf (a + 1 / 2))))

/-- Any one-separated configuration in the ambient band admits the prescribed
comparison. The normalization matches the kernels in the path argument. -/
theorem eventually_majorant (hGRH : DirichletLNonvanishingRightOfHalf) :
    ∀ᶠ Y : ℝ in atTop, ∀ Q : ℝ, Real.log Y ^ 44 ≤ Q → Q ≤ Y →
      ∀ {ι : Type*} [Fintype ι] (x : ι → ℝ) (E : ι → ι → Finset (ℕ × ℕ)),
      (∀ i, Y / 10 ≤ x i ∧ x i ≤ 10 * Y) →
      (∀ i j, i ≠ j → 1 ≤ |x i - x j|) →
      (∀ ⦃i j p q⦄, (p,q) ∈ E i j → p ∈ dyadicPrimes Q ∧ q ∈ dyadicPrimes Q) →
      (∀ ⦃i j p q⦄, (p,q) ∈ E i j → |(p : ℝ) * x i - q * x j| ≤ Q) →
      Majorant (1 / Y) arithmeticConst (((dyadicPrimes Q).card : ℝ) ^ (-(1 : ℝ) / 3))
        (fun i j => ((E i j).card : ℝ) * Y / ((dyadicPrimes Q).card : ℝ) ^ 2) := by
  obtain ⟨Q₀, hQ₀⟩ := eventually_atTop.mp (eventually_absorb_discrepancy hGRH)
  filter_upwards [eventually_ge_atTop 2,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 2),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop Q₀),
    eventually_norm_twisted_prime_expansion hGRH 2 (by norm_num)] with Y hY hYlog hY₀ hprime
  intro Q hQmin hQmax ι inst x E hscale hsep hl he
  have hQlog : Real.log Y ≤ Q := by
    refine le_trans ?_ hQmin
    simpa using pow_le_pow_right₀ (show 1 ≤ Real.log Y by linarith) (show 1 ≤ 44 by decide)
  have hQ : 2 ≤ Q := hYlog.trans hQlog
  obtain ⟨hN, hε⟩ := hQ₀ Q (hY₀.trans hQlog)
  have hY₁ : 1 ≤ Y := by linarith
  obtain ⟨hm, _, hm₂, htime⟩ :=
    grid_control hY₁ (show Y⁻¹ ≤ 1 by exact inv_le_one_of_one_le₀ hY₁) le_rfl
  have hx : Configuration univ x Y 2 := ⟨fun i _ => hscale i, separation_localBound _ hsep⟩
  have hE : Located univ univ E x x Q 1 := by
    intro i _ j _ p q h
    exact ⟨(hl h).1, (hl h).2, by simpa only [one_mul] using he h⟩
  have hb : PrimeBound 1 ⌈Y / 1⌉₊ (dyadicPrimes Q)
      (576000 * ((dyadicPrimes Q).card : ℝ) ^ ((2 : ℝ) / 3)) := by
    intro χ z hz
    have h₁ : ((1 : ℕ) : ℝ) ≤ Y ^ (2 : ℝ) := by
      rw [Nat.cast_one]
      exact Real.one_le_rpow hY₁ (by norm_num)
    exact hprime Q hQmin hQmax 1 h₁ χ (time z) (by rw [Real.rpow_two]; exact htime z hz)
  rw [mul_one] at hm₂
  have h := majorant_of_prime_bound (by linarith) (by linarith) hm hm₂ hx hN hE hb
  obtain ⟨A, hA, hsmall⟩ := h.error
  refine ⟨h.Cpos, by positivity, A, hA, fun f => ?_⟩
  exact (hsmall f).trans (mul_le_mul_of_nonneg_right hε
    (dot_nonneg (by positivity : 0 ≤ 1 / Y) univ f))

end Chowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.Shifted
/-!
# Uniform estimates on translated frequency grids

The mean square is unchanged after translating the grid and multiplying
the vertex coefficients by the resulting phases. Only the diagonal of
the auxiliary frequency set contributes a principal term.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

variable {ι κ γ : Type*} {S : Finset ι} {T : Finset κ} {P : Finset ℕ}
  {x : ι → ℝ} {y : κ → ℝ} {u : γ → ℝ} {v : γ → ι → ℂ} {w : γ → κ → ℂ}
  {L : Finset γ} {m : ℕ} {Y Q M B : ℝ}

theorem series_translate (S : Finset ι) (v : ι → ℂ) (x : ι → ℝ) (s t : ℝ) :
    series S v x (s + t) = series S (fun i => v i * osc t (x i)) x s := by
  refine sum_congr rfl fun i _ => ?_
  rw [osc_add_left]
  ring

theorem diffWeight_norm {k l : γ} {i : ι} (hk : ‖v k i‖ ≤ 1) (hl : ‖v l i‖ ≤ 1) :
    ‖diffWeight v k l i‖ ≤ 1 := by
  rw [diffWeight, norm_mul, norm_conj]
  exact (mul_le_of_le_one_right (norm_nonneg _) hl).trans hk

theorem shifted_product (hY : 0 < Y) (hm : Y ≤ (m : ℝ))
    (hS : Configuration S x Y M) (hT : Configuration T y Y M)
    (u : γ → ℝ) (k l : γ) (hw : ∀ i ∈ S, ‖diffWeight v k l i‖ ≤ 1)
    (hv : ∀ j ∈ T, ‖diffWeight w k l j‖ ≤ 1) :
    ∑ z ∈ grid m, ‖series S (diffWeight v k l) (Real.log ∘ x) (diffTime u k l z)‖ *
      ‖series T (diffWeight w k l) (Real.log ∘ y) (diffTime u k l z)‖ ≤
      ((5121 * (m : ℝ)) ^ 2 * (4 * M)) * Real.sqrt ((S.card : ℝ) * T.card) := by
  simp_rw [diffTime, add_sub_assoc, series_translate]
  refine mean_product hY hm hS hT ?_ ?_
  · intro i hi
    rw [norm_mul, norm_osc, mul_one]
    exact hw i hi
  · intro j hj
    rw [norm_mul, norm_osc, mul_one]
    exact hv j hj

theorem dyadic_card_le (hQ : 1 ≤ Q) : ((dyadicPrimes Q).card : ℝ) ≤ 3 * Q := by
  have hQ₀ : 0 < Q := by linarith
  have hcard : (dyadicPrimes Q).card ≤ ⌈2 * Q⌉₊ := by
    refine (card_filter_le _ _).trans ?_
    rw [Nat.card_Ico]
    exact Nat.sub_le _ _
  exact (Nat.cast_le.mpr hcard).trans ((Nat.ceil_lt_add_one (by positivity)).le.trans
    (by linarith))

def diagCoeff (P : Finset ℕ) (k l : γ) : ℝ :=
  if k = l then 18432 * (P.card : ℝ) ^ 2 else 0

theorem diagCoeff_nonneg (P : Finset ℕ) (k l : γ) : 0 ≤ diagCoeff P k l := by
  unfold diagCoeff
  split <;> positivity

def ShiftBound (P : Finset ℕ) (m : ℕ) (L : Finset γ) (u : γ → ℝ) (B : ℝ) : Prop :=
  ∀ k ∈ L, ∀ l ∈ L, ∀ z ∈ grid m,
    ‖primeSum P (1 : DirichletCharacter ℂ 1) (diffTime u k l z)‖ ^ 2 ≤
      2 * B ^ 2 + diagCoeff P k l * tailWeight (time z)

/-- Uniformity hypotheses for the translated prime sums. -/
structure FrequencyControl (m : ℕ) (L : Finset γ) (u : γ → ℝ) (Y Z : ℝ) : Prop where
  upper : ∀ k ∈ L, ∀ l ∈ L, ∀ z ∈ grid m, |diffTime u k l z| ≤ Z
  lower : ∀ k ∈ L, ∀ l ∈ L, k ≠ l → ∀ z ∈ grid m, Y ≤ |diffTime u k l z|

theorem shiftBound_of_control {Z : ℝ} (hQ : 1 ≤ Q) (hQY : Q ≤ Y)
    (hN : 0 < ((dyadicPrimes Q).card : ℝ))
    (hF : FrequencyControl m L u Y Z)
    (hp : ∀ t : ℝ, |t| ≤ Z →
      ‖primeSum (dyadicPrimes Q) (1 : DirichletCharacter ℂ 1) t‖ ≤
        96 * ((dyadicPrimes Q).card : ℝ) / (1 + |t|) +
          576000 * ((dyadicPrimes Q).card : ℝ) ^ ((2 : ℝ) / 3)) :
    ShiftBound (dyadicPrimes Q) m L u
      (600000 * ((dyadicPrimes Q).card : ℝ) ^ ((2 : ℝ) / 3)) := by
  intro k hk l hl z hz
  have h := hp _ (hF.upper k hk l hl z hz)
  let n := ((dyadicPrimes Q).card : ℝ)
  have hn : 1 ≤ n := by
    unfold n
    exact_mod_cast (show 1 ≤ (dyadicPrimes Q).card by exact_mod_cast hN)
  have hn₂ : 1 ≤ n ^ ((2 : ℝ) / 3) := Real.one_le_rpow hn (by norm_num)
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  by_cases he : k = l
  · subst l
    simp only [diffTime, add_sub_cancel_right, diagCoeff, ite_true, tailWeight]
    calc
      _ ≤ 2 * (576000 * n ^ ((2 : ℝ) / 3)) ^ 2 + 2 * (96 * n / (1 + |time z|)) ^ 2 := by
        change (96 * n / (1 + |time z|) + 576000 * n ^ ((2 : ℝ) / 3)) ^ 2 ≤ _
        nlinarith [sq_nonneg (576000 * n ^ ((2 : ℝ) / 3) - 96 * n / (1 + |time z|))]
      _ ≤ _ := by
        refine add_le_add ?_ (le_of_eq (by unfold n; rw [div_pow]; ring))
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
          (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) 2) (by norm_num)
  · have hsep := hF.lower k hk l hl he z hz
    have hmain : 96 * n / (1 + |diffTime u k l z|) ≤ 288 := by
      rw [div_le_iff₀ (by positivity)]
      unfold n
      linarith [dyadic_card_le hQ]
    simp only [diagCoeff, he, ite_false, zero_mul, add_zero]
    have hsum : 96 * n / (1 + |diffTime u k l z|) + 576000 * n ^ ((2 : ℝ) / 3) ≤
        600000 * n ^ ((2 : ℝ) / 3) := by linarith
    exact (pow_le_pow_left₀ (by positivity) hsum 2).trans
      (le_mul_of_one_le_left (sq_nonneg _) (by norm_num))

end Chowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.Detection
/-!
# Simultaneous phase detection estimate

An edge is retained if its logarithmic displacement belongs to a short
interval and each auxiliary phase is close to one. The main term is
reduced by the number of auxiliary frequencies. The error term is
uniform in that number.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

variable {ι κ γ : Type*} {S : Finset ι} {T : Finset κ} {P : Finset ℕ}
  {x : ι → ℝ} {y : κ → ℝ} {u : γ → ℝ} {v : γ → ι → ℂ} {w : γ → κ → ℂ}
  {L : Finset γ} {m : ℕ} {Y Q M B θ : ℝ} {E : Finset ((ι × ℕ) × (κ × ℕ))}

/-- Conditions on the tested edges, including membership in both vertex sets. -/
structure Detected (E : Finset ((ι × ℕ) × (κ × ℕ))) (S : Finset ι) (T : Finset κ)
    (P : Finset ℕ) (m : ℕ) (L : Finset γ) (θ : ℝ) (x : ι → ℝ) (y : κ → ℝ)
    (u : γ → ℝ) (v : γ → ι → ℂ) (w : γ → κ → ℂ) : Prop where
  sub : E ⊆ (S ×ˢ P) ×ˢ (T ×ˢ P)
  near : ∀ e ∈ E, (m : ℝ) * |pairLog x e.1 - pairLog y e.2 - θ| ≤ 64
  phase : ∀ e ∈ E, ∀ k ∈ L, 1 / 2 ≤ (markPhase x y u v w k e.1 e.2).re

/-- Estimate for one ordered pair of the auxiliary frequencies. -/
theorem grid_pair_bound (hY : 0 < Y) (hm : Y ≤ (m : ℝ))
    (hS : Configuration S x Y M) (hT : Configuration T y Y M)
    (hv : ∀ k ∈ L, ∀ i ∈ S, ‖v k i‖ ≤ 1) (hw : ∀ k ∈ L, ∀ j ∈ T, ‖w k j‖ ≤ 1)
    (h : ShiftBound P m L u B) {k l : γ} (hk : k ∈ L) (hl : l ∈ L) :
    ∑ z ∈ grid m,
      ‖series S (diffWeight v k l) (Real.log ∘ x) (diffTime u k l z)‖ *
      ‖series T (diffWeight w k l) (Real.log ∘ y) (diffTime u k l z)‖ *
      ‖primeSum P (1 : DirichletCharacter ℂ 1) (diffTime u k l z)‖ ^ 2 ≤
        2 * B ^ 2 * (((5121 * (m : ℝ)) ^ 2 * (4 * M)) * Real.sqrt ((S.card : ℝ) * T.card)) +
        diagCoeff P k l * ((S.card : ℝ) * T.card * (131072 * (m : ℝ))) := by
  have hc := diagCoeff_nonneg P k l
  have hv' : ∀ i ∈ S, ‖diffWeight v k l i‖ ≤ 1 :=
    fun i hi => diffWeight_norm (hv k hk i hi) (hv l hl i hi)
  have hw' : ∀ j ∈ T, ‖diffWeight w k l j‖ ≤ 1 :=
    fun j hj => diffWeight_norm (hw k hk j hj) (hw l hl j hj)
  let F := fun z => ‖series S (diffWeight v k l) (Real.log ∘ x) (diffTime u k l z)‖ *
    ‖series T (diffWeight w k l) (Real.log ∘ y) (diffTime u k l z)‖
  have hF : ∀ z, F z ≤ (S.card : ℝ) * T.card := fun z =>
    mul_le_mul (norm_series_le hv' _ _) (norm_series_le hw' _ _) (norm_nonneg _) (Nat.cast_nonneg _)
  calc
    _ ≤ ∑ z ∈ grid m, (2 * B ^ 2 * F z +
        diagCoeff P k l * (((S.card : ℝ) * T.card) * tailWeight (time z))) := by
      refine sum_le_sum fun z hz => ?_
      refine (mul_le_mul_of_nonneg_left (h k hk l hl z hz) (by positivity)).trans ?_
      rw [mul_add, mul_comm _ (2 * B ^ 2), mul_left_comm _ (diagCoeff P k l)]
      exact add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hF z) (tailWeight_nonneg _)) hc)
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum]
      exact add_le_add (mul_le_mul_of_nonneg_left
        (shifted_product hY hm hS hT u k l hv' hw') (by positivity))
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (grid_tail m) (by positivity)) hc)

theorem sum_diagCoeff (L : Finset γ) (P : Finset ℕ) (A D : ℝ) :
    ∑ k ∈ L, ∑ l ∈ L, (A + diagCoeff P k l * D) =
      (L.card : ℝ) ^ 2 * A + (L.card : ℝ) * (18432 * (P.card : ℝ) ^ 2) * D := by
  have h : ∀ k ∈ L, ∑ l ∈ L, (A + diagCoeff P k l * D) =
      (L.card : ℝ) * A + 18432 * (P.card : ℝ) ^ 2 * D := by
    intro k hk
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_mul]
    simp [diagCoeff, hk]
  rw [sum_congr rfl h, sum_const, nsmul_eq_mul]
  ring

theorem detected_raw (hY : 0 < Y) (hm : Y ≤ (m : ℝ))
    (hS : Configuration S x Y M) (hT : Configuration T y Y M) (hP : ∀ p ∈ P, p ≠ 0)
    (hv : ∀ k ∈ L, ∀ i ∈ S, ‖v k i‖ ≤ 1) (hw : ∀ k ∈ L, ∀ j ∈ T, ‖w k j‖ ≤ 1)
    (h : ShiftBound P m L u B) (hE : Detected E S T P m L θ x y u v w) :
    (E.card : ℝ) * ((m : ℝ) ^ 2 * (L.card : ℝ) ^ 2) ≤
      16 * ((L.card : ℝ) ^ 2 *
        (2 * B ^ 2 * (((5121 * (m : ℝ)) ^ 2 * (4 * M)) * Real.sqrt ((S.card : ℝ) * T.card))) +
        (L.card : ℝ) * (18432 * (P.card : ℝ) ^ 2) *
          ((S.card : ℝ) * T.card * (131072 * (m : ℝ)))) := by
  rw [← nsmul_eq_mul, ← sum_const]
  calc
    _ ≤ 16 * ∑ e ∈ E, testKernel m L θ x y u v w e.1 e.2 := by
      rw [mul_sum]
      exact sum_le_sum fun e he => testKernel_large (hE.near e he) (hE.phase e he)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      refine (sum_le_sum_of_subset_of_nonneg hE.sub
        (fun _ _ _ => testKernel_nonneg _ _ _ _ _ _ _ _ _ _)).trans ?_
      refine (testKernel_sum_le hP m L θ S T x y u v w).trans ?_
      rw [← sum_diagCoeff]
      exact sum_le_sum fun k hk => sum_le_sum fun l hl => grid_pair_bound hY hm hS hT hv hw h hk hl

def detectionError : ℝ := 16 * 2 * 600000 ^ 2 * 5121 ^ 2 * 4

def detectionMain : ℝ := 16 * 18432 * 131072

theorem detected_count (hY : 0 < Y) (hm : Y ≤ (m : ℝ))
    (hS : Configuration S x Y M) (hT : Configuration T y Y M) (hP : ∀ p ∈ P, p ≠ 0)
    (hN : 0 < (P.card : ℝ)) (hL : L.Nonempty)
    (hv : ∀ k ∈ L, ∀ i ∈ S, ‖v k i‖ ≤ 1) (hw : ∀ k ∈ L, ∀ j ∈ T, ‖w k j‖ ≤ 1)
    (h : ShiftBound P m L u (600000 * (P.card : ℝ) ^ ((2 : ℝ) / 3)))
    (hE : Detected E S T P m L θ x y u v w) :
    (E.card : ℝ) / (P.card : ℝ) ^ 2 ≤
      detectionError * M * (P.card : ℝ) ^ (-(2 : ℝ) / 3) * Real.sqrt ((S.card : ℝ) * T.card) +
      detectionMain * ((S.card : ℝ) * T.card) / (m * (L.card : ℝ)) := by
  have hm₀ : 0 < (m : ℝ) := hY.trans_le hm
  have hL₀ : 0 < (L.card : ℝ) := by exact_mod_cast card_pos.mpr hL
  have hsq : (600000 * (P.card : ℝ) ^ ((2 : ℝ) / 3)) ^ 2 =
      (600000 : ℝ) ^ 2 * (P.card : ℝ) ^ 2 * (P.card : ℝ) ^ (-(2 : ℝ) / 3) := by
    rw [mul_pow, ← Real.rpow_mul_natCast hN.le, mul_assoc, ← Real.rpow_two (P.card : ℝ),
      ← Real.rpow_add hN]
    congr 2
    norm_num
  rw [div_le_iff₀ (by positivity), ← mul_le_mul_iff_of_pos_right
    (show 0 < (m : ℝ) ^ 2 * (L.card : ℝ) ^ 2 by positivity)]
  refine (detected_raw hY hm hS hT hP hv hw h hE).trans (le_of_eq ?_)
  rw [hsq]
  unfold detectionError detectionMain
  field_simp

end Chowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.Displacement
/-!
# Counts in short intervals of logarithmic displacement

The frequency bounds are uniform over all vertex sets, labels, centers
and auxiliary phases. The center and vertex marks need no size bound.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open ErdosGRH

variable {ι κ γ : Type*} {S : Finset ι} {T : Finset κ}
  {x : ι → ℝ} {y : κ → ℝ} {u : γ → ℝ} {v : γ → ι → ℂ} {w : γ → κ → ℂ}
  {L : Finset γ} {m : ℕ} {Y Q M Z θ ε c : ℝ} {E : Finset ((ι × ℕ) × (κ × ℕ))}

theorem detectionMain_pos : 0 < detectionMain := by unfold detectionMain; positivity

theorem detectionError_pos : 0 < detectionError := by unfold detectionError; positivity

/-- The arithmetic parameters needed for simultaneous finite tests. -/
structure PrimeQuality (Y Q Z : ℝ) : Prop where
  one_le_Q : 1 ≤ Q
  Q_le_Y : Q ≤ Y
  pos : 0 < ((dyadicPrimes Q).card : ℝ)
  bound : ∀ t : ℝ, |t| ≤ Z →
    ‖primeSum (dyadicPrimes Q) (1 : DirichletCharacter ℂ 1) t‖ ≤
      96 * ((dyadicPrimes Q).card : ℝ) / (1 + |t|) +
        576000 * ((dyadicPrimes Q).card : ℝ) ^ ((2 : ℝ) / 3)

theorem eventually_primeQuality (hGRH : DirichletLNonvanishingRightOfHalf)
    (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ Y : ℝ in atTop, ∀ Q : ℝ, Real.log Y ^ 44 ≤ Q → Q ≤ Y → PrimeQuality Y Q (Y ^ C) := by
  obtain ⟨Q₀, hQ₀⟩ := eventually_atTop.mp
    ((tendsto_dyadic_card hGRH).eventually (eventually_gt_atTop 0))
  filter_upwards [eventually_ge_atTop 1,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop Q₀),
    eventually_norm_twisted_prime_expansion hGRH C hC] with Y hY hYlog hY₀ hprime
  intro Q hQmin hQmax
  have hQlog : Real.log Y ≤ Q := by
    refine le_trans ?_ hQmin
    simpa using pow_le_pow_right₀ hYlog (show 1 ≤ 44 by decide)
  refine ⟨hYlog.trans hQlog, hQmax, hQ₀ Q (hY₀.trans hQlog), ?_⟩
  intro t ht
  have h₁ : ((1 : ℕ) : ℝ) ≤ Y ^ C := by simpa using Real.one_le_rpow hY hC
  simpa only [primeSum, ite_true] using hprime Q hQmin hQmax 1 h₁ 1 t ht

theorem PrimeQuality.one_le_Y (hp : PrimeQuality Y Q Z) : 1 ≤ Y :=
  hp.one_le_Q.trans hp.Q_le_Y

theorem PrimeQuality.Y_pos (hp : PrimeQuality Y Q Z) : 0 < Y :=
  zero_lt_one.trans_le hp.one_le_Y

theorem PrimeQuality.detect (hp : PrimeQuality Y Q Z) (hm : Y ≤ (m : ℝ))
    (hS : Configuration S x Y M) (hT : Configuration T y Y M)
    (hL : L.Nonempty) (hF : FrequencyControl m L u Y Z)
    (hv : ∀ k ∈ L, ∀ i ∈ S, ‖v k i‖ ≤ 1) (hw : ∀ k ∈ L, ∀ j ∈ T, ‖w k j‖ ≤ 1)
    (hE : Detected E S T (dyadicPrimes Q) m L θ x y u v w) :
    (E.card : ℝ) / ((dyadicPrimes Q).card : ℝ) ^ 2 ≤
      detectionError * M * ((dyadicPrimes Q).card : ℝ) ^ (-(2 : ℝ) / 3) *
        Real.sqrt ((S.card : ℝ) * T.card) +
      detectionMain * ((S.card : ℝ) * T.card) / (m * (L.card : ℝ)) :=
  detected_count hp.Y_pos hm hS hT (fun _ h => (mem_dyadicPrimes.mp h).2.2.ne_zero)
    hp.pos hL hv hw (shiftBound_of_control hp.one_le_Q hp.Q_le_Y hp.pos hF hp.bound) hE

/-- The displacement of a quadruple of endpoints and labels. -/
def displacement (Y : ℝ) (x : ι → ℝ) (y : κ → ℝ) (e : (ι × ℕ) × (κ × ℕ)) : ℝ :=
  Y * (pairLog y e.2 - pairLog x e.1)

theorem log_near_of_displacement {e : (ι × ℕ) × (κ × ℕ)}
    (hY : 0 < Y) (hm : (m : ℝ) * ε ≤ 64 * Y)
    (hd : |displacement Y x y e - c| ≤ ε) :
    (m : ℝ) * |pairLog x e.1 - pairLog y e.2 - - (c / Y)| ≤ 64 := by
  have hid : Y * (pairLog x e.1 - pairLog y e.2 - - (c / Y)) =
      -(displacement Y x y e - c) := by
    unfold displacement
    field_simp
    ring
  have ht := congrArg abs hid
  rw [abs_mul, abs_of_pos hY, abs_neg] at ht
  rw [← mul_le_mul_iff_of_pos_right hY, mul_assoc, mul_comm _ Y, ht]
  exact (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg _)).trans hm

theorem PrimeQuality.short_interval (hp : PrimeQuality Y Q Z) (hZ : Y ^ 2 ≤ Z)
    (hS : Configuration S x Y M) (hT : Configuration T y Y M)
    (hε₀ : Y⁻¹ ≤ ε) (hε₁ : ε ≤ 1)
    (hsub : E ⊆ (S ×ˢ dyadicPrimes Q) ×ˢ (T ×ˢ dyadicPrimes Q))
    (hd : ∀ e ∈ E, |displacement Y x y e - c| ≤ ε) :
    (E.card : ℝ) / ((dyadicPrimes Q).card : ℝ) ^ 2 ≤
      detectionError * M * ((dyadicPrimes Q).card : ℝ) ^ (-(2 : ℝ) / 3) *
        Real.sqrt ((S.card : ℝ) * T.card) +
      detectionMain * ((S.card : ℝ) * T.card) * ε / Y := by
  obtain ⟨hm, hm₁, hm₂, htime⟩ := grid_control hp.one_le_Y hε₀ hε₁
  have hF : FrequencyControl ⌈Y / ε⌉₊ ({()} : Finset Unit) (fun _ => 0) Y Z := by
    refine ⟨fun k _ l _ z hz => ?_, fun k _ l _ h => (h (Subsingleton.elim _ _)).elim⟩
    simpa [diffTime] using (htime z hz).trans hZ
  have hE : Detected E S T (dyadicPrimes Q) ⌈Y / ε⌉₊ {()} (-(c / Y)) x y
      (fun _ => 0) (fun _ _ => 1) (fun _ _ => 1) := by
    refine ⟨hsub, fun e he => log_near_of_displacement hp.Y_pos
      (hm₂.trans (by linarith [hp.Y_pos])) (hd e he), ?_⟩
    intro e he k hk
    norm_num [markPhase, osc]
  refine (hp.detect hm hS hT (singleton_nonempty ()) hF
    (by intros; simp) (by intros; simp) hE).trans (add_le_add le_rfl ?_)
  simp only [card_singleton, Nat.cast_one, mul_one]
  rw [div_le_div_iff₀ (hp.Y_pos.trans_le hm) hp.Y_pos, mul_assoc _ ε, mul_comm ε]
  exact mul_le_mul_of_nonneg_left hm₁ (mul_nonneg detectionMain_pos.le (by positivity))

end Chowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.Simultaneous
/-!
# Families of simultaneous approximations

Partition fractional parts into cells and subtract one common anchor.
The multipliers remain one-separated even when different multipliers
give the same vector of integer coefficients.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

variable {α : Type*} [Fintype α] {B J : ℕ} {R a b : ℝ} {ℓ : α → ℝ}

/-- Simultaneous approximations with unit-separated multipliers. -/
structure Approximations (L : Finset ℕ) (h : ℕ → ℝ) (k : ℕ → α → ℤ)
    (ℓ : α → ℝ) (B : ℕ) (R : ℝ) : Prop where
  sep : ∀ i ∈ L, ∀ j ∈ L, i ≠ j → 1 ≤ |h i - h j|
  height : ∀ i ∈ L, |h i| ≤ R
  close : ∀ i ∈ L, ∀ t, (B : ℝ) * |h i * ℓ t - (k i t : ℝ)| ≤ 1

def fractCell (hB : 0 < B) (a : ℝ) : Fin B :=
  ⟨⌊(B : ℝ) * Int.fract a⌋₊, (Nat.floor_lt (mul_nonneg (Nat.cast_nonneg _)
    (Int.fract_nonneg _))).mpr
    (mul_lt_of_lt_one_right (by exact_mod_cast hB) (Int.fract_lt_one _))⟩

theorem fractCell_dist (hB : 0 < B) (h : fractCell hB a = fractCell hB b) :
    (B : ℝ) * |(a - b) - ((⌊a⌋ - ⌊b⌋ : ℤ) : ℝ)| ≤ 1 := by
  have h₁ : ⌊(B : ℝ) * Int.fract a⌋₊ = ⌊(B : ℝ) * Int.fract b⌋₊ := congrArg Fin.val h
  have ha := Nat.floor_le (mul_nonneg (Nat.cast_nonneg B) (Int.fract_nonneg a))
  have hb := Nat.floor_le (mul_nonneg (Nat.cast_nonneg B) (Int.fract_nonneg b))
  have ha' := Nat.lt_floor_add_one ((B : ℝ) * Int.fract a)
  have hb' := Nat.lt_floor_add_one ((B : ℝ) * Int.fract b)
  rw [h₁] at ha ha'
  have hid : (a - b) - ((⌊a⌋ - ⌊b⌋ : ℤ) : ℝ) = Int.fract a - Int.fract b := by
    rw [Int.cast_sub]
    linarith [Int.floor_add_fract a, Int.floor_add_fract b]
  rw [hid, ← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) B), ← abs_mul, abs_le]
  constructor <;> linarith

theorem exists_approximations (ℓ : α → ℝ) (hB : 0 < B) (hJ : 0 < J) :
    ∃ (L : Finset ℕ) (h : ℕ → ℝ) (k : ℕ → α → ℤ), J ≤ L.card ∧
      Approximations L h k ℓ B ((B : ℝ) ^ Fintype.card α * J) := by
  let R := B ^ Fintype.card α * J
  let f := fun n : ℕ => fun t => fractCell hB ((n : ℝ) * ℓ t)
  have hcard : (univ : Finset (α → Fin B)).card * J ≤ (range R).card := by
    simp [R]
  obtain ⟨c, _, hc⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
    (f := f) (fun n _ => mem_univ _) ⟨f 0, mem_univ _⟩ hcard
  let L := (range R).filter fun n => f n = c
  obtain ⟨n₀, hn₀⟩ := card_pos.mp (hJ.trans_le hc)
  let h := fun n : ℕ => (n : ℝ) - n₀
  let k := fun (n : ℕ) (t : α) => ⌊(n : ℝ) * ℓ t⌋ - ⌊(n₀ : ℝ) * ℓ t⌋
  refine ⟨L, h, k, hc, ?_, ?_, ?_⟩
  · intro i _ j _ hij
    unfold h
    rw [sub_sub_sub_cancel_right]
    rcases lt_or_gt_of_ne hij with h | h
    · rw [abs_sub_comm]
      have h' : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
      linarith [le_abs_self ((j : ℝ) - i)]
    · have h' : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
      linarith [le_abs_self ((i : ℝ) - j)]
  · intro i hi
    have h₀ : (n₀ : ℝ) < (R : ℝ) := by
      exact_mod_cast mem_range.mp (mem_filter.mp hn₀).1
    have h₁ : (i : ℝ) < (R : ℝ) := by
      exact_mod_cast mem_range.mp (mem_filter.mp hi).1
    unfold R at h₀ h₁
    push_cast at h₀ h₁
    unfold h
    rw [abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) n₀, Nat.cast_nonneg (α := ℝ) i]
  · intro i hi t
    have he : f i = f n₀ := (mem_filter.mp hi).2.trans (mem_filter.mp hn₀).2.symm
    unfold h k
    rw [sub_mul]
    exact fractCell_dist hB (congrFun he t)

variable {L : Finset ℕ} {h : ℕ → ℝ} {k : ℕ → α → ℤ}

omit [Fintype α] in
theorem Approximations.coord (H : Approximations L h k ℓ B R) (hB : 0 < B)
    (hℓ : ∀ t, |ℓ t| ≤ 1) {i : ℕ} (hi : i ∈ L) (t : α) :
    |(k i t : ℝ)| ≤ R + 1 := by
  have hB₁ : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hs : |h i * ℓ t - (k i t : ℝ)| ≤ 1 :=
    (le_mul_of_one_le_left (abs_nonneg _) hB₁).trans (H.close i hi t)
  have hm : |h i * ℓ t| ≤ R := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hℓ t)).trans (H.height i hi)
  rw [abs_le] at hs hm ⊢
  constructor <;> linarith

omit [Fintype α] in
theorem Approximations.same_coord (H : Approximations L h k ℓ B R) {i j : ℕ}
    (hi : i ∈ L) (hj : j ∈ L) (hij : i ≠ j) (he : k i = k j) (t : α) :
    (B : ℝ) * |ℓ t| ≤ 2 := by
  have hi' := H.close i hi t
  have hj' := H.close j hj t
  rw [he] at hi'
  have h₁ := H.sep i hi j hj hij
  calc
    _ ≤ (B : ℝ) * (|h i - h j| * |ℓ t|) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (abs_nonneg _) h₁) (Nat.cast_nonneg _)
    _ = (B : ℝ) * |(h i * ℓ t - k j t) - (h j * ℓ t - k j t)| := by
      rw [← abs_mul, sub_mul, sub_sub_sub_cancel_right]
    _ ≤ (B : ℝ) * (|h i * ℓ t - k j t| + |h j * ℓ t - k j t|) :=
      mul_le_mul_of_nonneg_left (abs_sub _ _) (Nat.cast_nonneg _)
    _ ≤ _ := by linarith

end Chowla.PrimeTwist.Spectrum
end
