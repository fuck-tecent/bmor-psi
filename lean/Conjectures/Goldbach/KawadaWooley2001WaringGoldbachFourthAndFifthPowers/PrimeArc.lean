import Mathlib
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.LogPhase

section
namespace KawadaWooley
open Finset ArithmeticFunction
noncomputable section

def classPrimeLog (q a n : ℕ) : ℝ :=
  if n.Prime ∧ n % q = a % q then Real.log n else 0

private theorem prime_powers_class_error (q a N : ℕ) :
    ‖(∑ n ∈ (Icc 1 N).filter (fun n => n % q = a % q), vonMangoldt n) -
      ∑ n ∈ Icc 0 N, classPrimeLog q a n‖ ≤ Chebyshev.psi N - Chebyshev.theta N := by
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast]
  have hs : Icc 0 N = insert 0 (Icc 1 N) := by ext n; simp; omega
  have hi : Ioc 0 N = Icc 1 N := by ext n; simp; omega
  rw [hs, sum_insert (by simp),hi]
  simp only [classPrimeLog, Nat.not_prime_zero, false_and, ↓reduceIte, zero_add,sum_filter,
    ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun n _ => ?_)
  split_ifs <;> simp_all [vonMangoldt_apply_prime,abs_of_nonneg vonMangoldt_nonneg]

/-- Removing proper prime powers and allowing a real endpoint costs at most a
square-root error and a rounding error, uniformly in the reduced residue class. -/
theorem dyadic_prime_class_error :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (P C c : ℝ) (q a : ℕ),
      6 ≤ P → 0 ≤ C → 0 ≤ c → 0 < q →
      (∀ N : ℕ, P/2 ≤ N → (N : ℝ) ≤ 2*P →
        ‖(∑ n ∈ (Icc 1 N).filter (fun n => n % q = a % q), vonMangoldt n) -
          (N : ℝ)/q.totient‖ ≤ C*N*Real.exp (-c*Real.sqrt (Real.log N))) →
      ∀ x ∈ Set.Icc P (2*P), ‖(∑ n ∈ Icc 0 ⌊x⌋₊, classPrimeLog q a n) - x/q.totient‖ ≤
        D*Real.sqrt (2*P) + C*(2*P)*Real.exp (-c*Real.sqrt (Real.log (P/2))) + 1 := by
  obtain ⟨D,hD⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  refine ⟨|D|,abs_nonneg _,?_⟩
  intro P C c q a hP hC hc hq hAP x hx
  let N := ⌊x⌋₊
  have hx0 : 0 ≤ x := by linarith [hx.1]
  have hNx : (N : ℝ) ≤ x := Nat.floor_le hx0
  have hxN : x < (N : ℝ) + 1 := Nat.lt_floor_add_one _
  have hNP : P/2 ≤ (N : ℝ) := by linarith [hx.1]
  have hN2 : (N : ℝ) ≤ 2*P := hNx.trans hx.2
  let ψN := ∑ n ∈ (Icc 1 N).filter (fun n => n % q = a % q), vonMangoldt n
  let θN := ∑ n ∈ Icc 0 N, classPrimeLog q a n
  have hpow : ‖θN-ψN‖ ≤ |D| * Real.sqrt (2*P) := by
    rw [norm_sub_rev]
    refine (prime_powers_class_error q a N).trans ((hD N).trans ?_)
    exact mul_le_mul (le_abs_self _) (Real.sqrt_le_sqrt hN2) (Real.sqrt_nonneg _) (abs_nonneg _)
  have hdis : ‖ψN - (N : ℝ)/q.totient‖ ≤ C*(2*P)*Real.exp (-c*Real.sqrt (Real.log (P/2))) := by
    refine (hAP N hNP hN2).trans ?_
    apply mul_le_mul (mul_le_mul_of_nonneg_left hN2 hC) _ (Real.exp_pos _).le (by positivity)
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
      (Real.sqrt_le_sqrt (Real.log_le_log (by linarith) hNP)) (neg_nonpos.mpr hc))
  have ht : (1:ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hr : ‖(N : ℝ)/q.totient - x/q.totient‖ ≤ 1 := by
    rw [← sub_div,Real.norm_eq_abs,abs_div,abs_of_nonpos (sub_nonpos.mpr hNx),
      abs_of_pos (zero_lt_one.trans_le ht), div_le_one (zero_lt_one.trans_le ht)]
    linarith
  have h1 := norm_sub_le_norm_sub_add_norm_sub θN ψN (x/q.totient)
  have h2 := norm_sub_le_norm_sub_add_norm_sub ψN ((N : ℝ)/q.totient) (x/q.totient)
  change ‖θN-x/q.totient‖ ≤ _
  linarith

end
end KawadaWooley
end

section
namespace KawadaWooley
open Finset ArithmeticFunction KawadaGauss
noncomputable section

def primeDyadic (P : ℝ) : Finset ℕ := (Ioc ⌊P⌋₊ ⌊2*P⌋₊).filter Nat.Prime

def modelIntegral (m : ℕ) (P β : ℝ) : ℂ := ∫ x in P..(2*P), logPhase m β x

def classSum (m q a : ℕ) (P β : ℝ) : ℂ :=
  ∑ n ∈ (primeDyadic P).filter (fun n => n % q = a % q), oscillation m β n

theorem class_sum_from_prefix (m q a : ℕ) (P β E : ℝ) (hp1 : 1 < P) (hlog : 1 ≤ Real.log P)
    (hclass : ∀ x ∈ Set.Icc P (2*P), ‖(∑ n ∈ Icc 0 ⌊x⌋₊, classPrimeLog q a n) - x/q.totient‖ ≤ E) :
    ‖classSum m q a P β - (q.totient : ℂ)⁻¹ * modelIntegral m P β‖ ≤
      E*(3 + 2*Real.pi*|β| * (m+1 : ℝ)*(2*P)^m*P) := by
  let w (n : ℕ) : ℂ := (classPrimeLog q a n : ℂ)
  have hsum : classSum m q a P β = ∑ n ∈ Ioc ⌊P⌋₊ ⌊2*P⌋₊, logPhase m β n * w n := by
    unfold classSum primeDyadic
    rw [filter_filter,sum_filter]
    apply sum_congr rfl
    intro n hn
    have hn1 : (1 : ℝ) < n := hp1.trans ((Nat.floor_lt (by linarith)).mp (mem_Ioc.mp hn).1)
    have hn0 : (Real.log n : ℂ) ≠ 0 := by exact_mod_cast (Real.log_pos hn1).ne'
    by_cases h : n.Prime ∧ n % q = a % q
    · simp only [w,classPrimeLog,logPhase,if_pos h]
      exact (div_mul_cancel₀ _ hn0).symm
    · simp [w,classPrimeLog,h]
  rw [hsum,modelIntegral]
  apply log_phase_discrepancy m hp1 hlog w _
  intro x hx
  have he : (∑ n ∈ Icc 0 ⌊x⌋₊, w n) - (q.totient : ℂ)⁻¹*x =
      ((↑((∑ n ∈ Icc 0 ⌊x⌋₊, classPrimeLog q a n) - x/q.totient) : ℂ)) := by
    push_cast
    dsimp [w]
    ring
  rw [he,Complex.norm_real]
  exact hclass x hx

end
end KawadaWooley
end
