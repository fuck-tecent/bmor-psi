import Conjectures.Goldbach.Maynard2019PrimesMissingDecimalDigit.DecimalHarmanSieveCore
import Conjectures.Goldbach.Maynard2019PrimesMissingDecimalDigit.DecimalDigitalFourier
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Sqrt
import Mathlib.NumberTheory.LSeries.WeakPNT
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Harman Sieve Lower Bound & Model Asymptotics for Maynard (2019) Base-10 Missing Digit

Model-set rough-number and prime-sum asymptotics via WeakPNT, Maynard Section 6 cutoffs
(both parameterized `(θ₁, θ₂)` and canonical `(9/25, 17/40)`), and the asymptotic Harman
sieve lower bound specialized to `digitSet10 a₀ k` at scale `X = 10^k`.
-/

namespace Maynard2019PrimesMissingDecimalDigit

open scoped BigOperators
open Finset

section ModelAsymptotics

open Filter Asymptotics
open scoped Topology

/-- Real-valued prime counting function `pi(x) = Nat.primeCounting floor(x)`. -/
noncomputable def piReal (x : ℝ) : ℝ := (Nat.primeCounting ⌊x⌋₊ : ℝ)

/-- Prime Number Theorem ratio `pi(x) * log x / x -> 1` from Mathlib WeakPNT. -/
theorem pntRatio : Tendsto (fun x : ℝ => piReal x * Real.log x / x) atTop (𝓝 1) := by
  have hne : ∀ᶠ x : ℝ in atTop, x / Real.log x ≠ 0 := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    exact div_ne_zero (by linarith) (Real.log_pos hx).ne'
  have h := (isEquivalent_iff_tendsto_one hne).mp Nat.isEquivalent_primeCounting
  refine h.congr fun x => ?_
  change piReal x / (x / Real.log x) = _
  rw [div_div_eq_mul_div]

/-- Two-sided asymptotic PNT bounds `(1 - eps) x / log x <= pi(x) <= (1 + eps) x / log x`. -/
theorem eventually_pi_bounds {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop,
      (1 - ε) * x / Real.log x ≤ piReal x ∧ piReal x ≤ (1 + ε) * x / Real.log x := by
  filter_upwards [(tendsto_order.1 pntRatio).1 (1 - ε) (by linarith),
    (tendsto_order.1 pntRatio).2 (1 + ε) (by linarith),
    eventually_gt_atTop (1 : ℝ)] with x hlo hhi hx
  have hl : 0 < Real.log x := Real.log_pos hx
  have hx' : 0 < x := by linarith
  constructor
  · rw [div_le_iff₀ hl]
    exact ((lt_div_iff₀ hx').1 hlo).le
  · rw [le_div_iff₀ hl]
    exact ((div_lt_iff₀ hx').1 hhi).le

/-- Exact discrete Abel summation for a sum over primes in `[A, B)`:
if `2 <= A < B`, then
`sum_{p in primeIco A B} f p = pi(B-1) f(B-1) - pi(A-1) f(A) + sum_{n=A}^{B-2} pi(n) (f n - f (n+1))`. -/
lemma sum_primeIco_abel {A B : ℕ} (hA : 2 ≤ A) (hAB : A < B) (f : ℕ → ℝ) :
    ∑ p ∈ primeIco A B, f p =
      (Nat.primeCounting (B - 1) : ℝ) * f (B - 1)
      - (Nat.primeCounting (A - 1) : ℝ) * f A
      + ∑ n ∈ Finset.Ico A (B - 1), (Nat.primeCounting n : ℝ) * (f n - f (n + 1)) := by
  have hstep : ∀ n : ℕ, 1 ≤ n →
      ((Nat.primeCounting n : ℝ) - (Nat.primeCounting (n - 1) : ℝ)) =
        if n.Prime then 1 else 0 := by
    intro n hn
    have hn1 : n - 1 + 1 = n := by omega
    have hcnt : Nat.primeCounting n = Nat.primeCounting (n - 1) + if n.Prime then 1 else 0 := by
      have h1 : Nat.primeCounting n = ((Finset.range (n + 1)).filter Nat.Prime).card := by
        rw [← Nat.primesLE_eq_filter_range, Nat.primesLE_card_eq_primeCounting]
      have h2 : Nat.primeCounting (n - 1) = ((Finset.range n).filter Nat.Prime).card := by
        have := (Nat.primesLE_card_eq_primeCounting (n - 1)).symm
        rw [Nat.primesLE_eq_filter_range, hn1] at this
        exact this
      rw [h1, h2, Finset.range_add_one, Finset.filter_insert]
      split_ifs with hp
      · rw [Finset.card_insert_of_notMem (by simp)]
      · simp
    rw [hcnt]
    push_cast
    split_ifs <;> ring
  have hsum_eq :
      ∑ p ∈ primeIco A B, f p =
        ∑ n ∈ Finset.Ico A B,
          ((Nat.primeCounting n : ℝ) - (Nat.primeCounting (n - 1) : ℝ)) * f n := by
    unfold primeIco
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn1 : 1 ≤ n := by have := (Finset.mem_Ico.mp hn).1; omega
    rw [hstep n hn1]
    split_ifs <;> ring
  rw [hsum_eq]
  have hsplit : ∑ n ∈ Finset.Ico A B,
      ((Nat.primeCounting n : ℝ) - (Nat.primeCounting (n - 1) : ℝ)) * f n =
      ∑ n ∈ Finset.Ico A B, (Nat.primeCounting n : ℝ) * f n -
      ∑ n ∈ Finset.Ico A B, (Nat.primeCounting (n - 1) : ℝ) * f n := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => by ring
  rw [hsplit]
  have hlast : B = (B - 1) + 1 := by omega
  have h1 : ∑ n ∈ Finset.Ico A B, (Nat.primeCounting n : ℝ) * f n =
      ∑ n ∈ Finset.Ico A (B - 1), (Nat.primeCounting n : ℝ) * f n +
      (Nat.primeCounting (B - 1) : ℝ) * f (B - 1) := by
    conv_lhs => rw [hlast]
    rw [Finset.sum_Ico_succ_top (by omega)]
  have h2 : ∑ n ∈ Finset.Ico A B, (Nat.primeCounting (n - 1) : ℝ) * f n =
      (Nat.primeCounting (A - 1) : ℝ) * f A +
      ∑ n ∈ Finset.Ico A (B - 1), (Nat.primeCounting n : ℝ) * f (n + 1) := by
    rw [Finset.sum_eq_sum_Ico_succ_bot hAB]
    congr 1
    refine Finset.sum_bij (fun n _ => n - 1) ?_ ?_ ?_ ?_
    · intro n hn
      simp only [Finset.mem_Ico] at hn ⊢
      omega
    · intro n₁ hn₁ n₂ hn₂ heq
      simp only [Finset.mem_Ico] at hn₁ hn₂
      omega
    · intro m hm
      simp only [Finset.mem_Ico] at hm
      exact ⟨m + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro n hn
      simp only [Finset.mem_Ico] at hn
      have hn1 : n - 1 + 1 = n := by omega
      rw [hn1]
  rw [h1, h2]
  have hsub : ∑ n ∈ Finset.Ico A (B - 1), (Nat.primeCounting n : ℝ) * (f n - f (n + 1)) =
      ∑ n ∈ Finset.Ico A (B - 1), (Nat.primeCounting n : ℝ) * f n -
      ∑ n ∈ Finset.Ico A (B - 1), (Nat.primeCounting n : ℝ) * f (n + 1) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => by ring
  linarith

/-- Elementary log-difference lower bound: for `n >= 1`, `1 / (n + 1) <= log (n + 1) - log n`. -/
lemma inv_succ_le_log_sub {n : ℕ} (hn : 1 ≤ n) :
    (1 : ℝ) / ((n : ℝ) + 1) ≤ Real.log ((n : ℝ) + 1) - Real.log (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have h1 : Real.log ((n : ℝ) / ((n : ℝ) + 1)) ≤ (n : ℝ) / ((n : ℝ) + 1) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_div hn_pos.ne' (by positivity)] at h1
  have h2 : 1 - (n : ℝ) / ((n : ℝ) + 1) = 1 / ((n : ℝ) + 1) := by
    field_simp [(by positivity : (n : ℝ) + 1 ≠ 0)]; ring
  linarith

/-- Elementary `log log` step bound: for `n >= 3`,
`1 / ((n + 1) * log (n + 1)) <= log (log (n + 1)) - log (log n)`. -/
lemma inv_mul_log_le_log_log_sub {n : ℕ} (hn : 3 ≤ n) :
    (1 : ℝ) / (((n : ℝ) + 1) * Real.log ((n : ℝ) + 1)) ≤
      Real.log (Real.log ((n : ℝ) + 1)) - Real.log (Real.log (n : ℝ)) := by
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hln_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn1
  have hln1_pos : 0 < Real.log ((n : ℝ) + 1) := Real.log_pos (by linarith)
  have h1 : Real.log (Real.log (n : ℝ) / Real.log ((n : ℝ) + 1)) ≤
      Real.log (n : ℝ) / Real.log ((n : ℝ) + 1) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hln_pos hln1_pos)
  rw [Real.log_div hln_pos.ne' hln1_pos.ne'] at h1
  have h2 : (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ)) / Real.log ((n : ℝ) + 1) ≤
      Real.log (Real.log ((n : ℝ) + 1)) - Real.log (Real.log (n : ℝ)) := by
    have heq : 1 - Real.log (n : ℝ) / Real.log ((n : ℝ) + 1) =
        (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ)) / Real.log ((n : ℝ) + 1) := by
      field_simp [hln1_pos.ne']
    linarith
  have h3 := inv_succ_le_log_sub (by omega : 1 ≤ n)
  have h4 : (1 : ℝ) / (((n : ℝ) + 1) * Real.log ((n : ℝ) + 1)) ≤
      (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ)) / Real.log ((n : ℝ) + 1) := by
    rw [← div_div]
    exact div_le_div_of_nonneg_right h3 hln1_pos.le
  linarith

/-- Elementary `1 / log` step bound: for `n >= 3`,
`1 / ((n + 1) * (log (n + 1))^2) <= 1 / log n - 1 / log (n + 1)`. -/
lemma inv_mul_log_sq_le_inv_log_sub {n : ℕ} (hn : 3 ≤ n) :
    (1 : ℝ) / (((n : ℝ) + 1) * (Real.log ((n : ℝ) + 1)) ^ 2) ≤
      1 / Real.log (n : ℝ) - 1 / Real.log ((n : ℝ) + 1) := by
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hln_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn1
  have hln1_pos : 0 < Real.log ((n : ℝ) + 1) := Real.log_pos (by linarith)
  have hln_le : Real.log (n : ℝ) ≤ Real.log ((n : ℝ) + 1) :=
    Real.log_le_log (by linarith) (by linarith)
  have hdiff : 1 / Real.log (n : ℝ) - 1 / Real.log ((n : ℝ) + 1) =
      (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ)) / (Real.log (n : ℝ) * Real.log ((n : ℝ) + 1)) := by
    field_simp [hln_pos.ne', hln1_pos.ne']
  rw [hdiff]
  have h3 := inv_succ_le_log_sub (by omega : 1 ≤ n)
  calc
    (1 : ℝ) / (((n : ℝ) + 1) * (Real.log ((n : ℝ) + 1)) ^ 2)
        ≤ 1 / (((n : ℝ) + 1) * (Real.log (n : ℝ) * Real.log ((n : ℝ) + 1))) := by
      apply one_div_le_one_div_of_le (by positivity)
      have hsq : Real.log (n : ℝ) * Real.log ((n : ℝ) + 1) ≤ (Real.log ((n : ℝ) + 1)) ^ 2 := by
        rw [sq]; exact mul_le_mul_of_nonneg_right hln_le hln1_pos.le
      exact mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = (1 / ((n : ℝ) + 1)) / (Real.log (n : ℝ) * Real.log ((n : ℝ) + 1)) := by
      rw [div_div]
    _ ≤ (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ)) / (Real.log (n : ℝ) * Real.log ((n : ℝ) + 1)) :=
      div_le_div_of_nonneg_right h3 (by positivity)

/-- Telescoping sum helper on `Finset.Ico A B`. -/
lemma sum_Ico_sub_eq {A B : ℕ} (hAB : A ≤ B) (g : ℕ → ℝ) :
    ∑ n ∈ Finset.Ico A B, (g (n + 1) - g n) = g B - g A := by
  induction B with
  | zero =>
    have hA0 : A = 0 := by omega
    subst hA0; simp
  | succ k ih =>
    by_cases hAk : A ≤ k
    · rw [Finset.sum_Ico_succ_top hAk, ih hAk]; ring
    · have hAeq : A = k + 1 := by omega
      subst hAeq; simp

/-- Monotonicity of `log (n + 1) / log n`: for `3 <= A <= n`,
`log (n + 1) / log n <= log (A + 1) / log A`. -/
lemma log_succ_div_log_anti {A n : ℕ} (hA : 3 ≤ A) (hn : A ≤ n) :
    Real.log ((n : ℝ) + 1) / Real.log (n : ℝ) ≤ Real.log ((A : ℝ) + 1) / Real.log (A : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hA_pos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (by omega : 0 < A)
  have hln_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hlogA_pos : 0 < Real.log (A : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < A))
  have hdiff_le : Real.log ((n : ℝ) + 1) - Real.log (n : ℝ) ≤
      Real.log ((A : ℝ) + 1) - Real.log (A : ℝ) := by
    by_cases hEq : n = A
    · subst hEq; exact le_refl _
    · have h1 : Real.log ((n : ℝ) + 1) - Real.log (n : ℝ) ≤ 1 / (n : ℝ) := by
        have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < ((n : ℝ) + 1) / (n : ℝ))
        rw [Real.log_div (by positivity) hn_pos.ne'] at this
        have heq : ((n : ℝ) + 1) / (n : ℝ) - 1 = 1 / (n : ℝ) := by
          field_simp [hn_pos.ne']; ring
        linarith
      have h2 := inv_succ_le_log_sub (by omega : 1 ≤ A)
      have hAn : (A : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (by omega : A + 1 ≤ n)
      have h3 : (1 : ℝ) / (n : ℝ) ≤ 1 / ((A : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) hAn
      linarith
  have hln_ge : Real.log (A : ℝ) ≤ Real.log (n : ℝ) :=
    Real.log_le_log hA_pos (by exact_mod_cast hn)
  have h1 : Real.log ((n : ℝ) + 1) / Real.log (n : ℝ) =
      1 + (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ)) / Real.log (n : ℝ) := by
    field_simp [hln_pos.ne']; ring
  have h2 : Real.log ((A : ℝ) + 1) / Real.log (A : ℝ) =
      1 + (Real.log ((A : ℝ) + 1) - Real.log (A : ℝ)) / Real.log (A : ℝ) := by
    field_simp [hlogA_pos.ne']; ring
  rw [h1, h2]
  have hnum_nn : 0 ≤ Real.log ((n : ℝ) + 1) - Real.log (n : ℝ) := by
    have := Real.log_le_log hn_pos (by linarith : (n : ℝ) ≤ (n : ℝ) + 1)
    linarith
  have hs1 := div_le_div_of_nonneg_left hnum_nn hlogA_pos hln_ge
  have hs2 := div_le_div_of_nonneg_right hdiff_le hlogA_pos.le
  linarith

/-- Prime reciprocal sum upper bound from PNT + Abel summation:
if `3 <= A < B` and `pi(n) <= C_pi * n / log n` for all `n in [A, B)`, then
`sum_{p in primeIco A B} 1 / p <= C_pi * (1 / log (B - 1) + (log (A + 1) / log A) * log (log (B - 1) / log A))`. -/
theorem sum_primeIco_inv_le {A B : ℕ} {C_pi : ℝ} (hA : 3 ≤ A) (hAB : A < B) (hC : 0 ≤ C_pi)
    (hpi : ∀ n : ℕ, A ≤ n → n < B → (Nat.primeCounting n : ℝ) ≤ C_pi * (n : ℝ) / Real.log (n : ℝ)) :
    ∑ p ∈ primeIco A B, (1 : ℝ) / (p : ℝ) ≤
      C_pi * (1 / Real.log ((B - 1 : ℕ) : ℝ) +
        (Real.log ((A : ℝ) + 1) / Real.log (A : ℝ)) *
          (Real.log (Real.log ((B - 1 : ℕ) : ℝ)) - Real.log (Real.log (A : ℝ)))) := by
  rw [sum_primeIco_abel (by omega) hAB (fun n => (1 : ℝ) / (n : ℝ))]
  have hpiA_nn : 0 ≤ (Nat.primeCounting (A - 1) : ℝ) * ((1 : ℝ) / (A : ℝ)) := by positivity
  have hB1_pos : (0 : ℝ) < ((B - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < B - 1)
  have hB1_gt1 : (1 : ℝ) < ((B - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < B - 1)
  have hlogB1_pos : 0 < Real.log ((B - 1 : ℕ) : ℝ) := Real.log_pos hB1_gt1
  have hlogA_pos : 0 < Real.log (A : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < A))
  have htop : (Nat.primeCounting (B - 1) : ℝ) * ((1 : ℝ) / ((B - 1 : ℕ) : ℝ)) ≤
      C_pi * (1 / Real.log ((B - 1 : ℕ) : ℝ)) := by
    have h1 := hpi (B - 1) (by omega) (by omega)
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 1 / ((B - 1 : ℕ) : ℝ))
    have heq : C_pi * ((B - 1 : ℕ) : ℝ) / Real.log ((B - 1 : ℕ) : ℝ) * (1 / ((B - 1 : ℕ) : ℝ)) =
        C_pi * (1 / Real.log ((B - 1 : ℕ) : ℝ)) := by
      field_simp [hB1_pos.ne', hlogB1_pos.ne']
    linarith
  have hlogA1_pos : 0 < Real.log ((A : ℝ) + 1) := Real.log_pos (by exact_mod_cast (by omega : 1 < A + 1))
  have hratio : ∀ n : ℕ, A ≤ n →
      Real.log ((n : ℝ) + 1) / Real.log (n : ℝ) ≤ Real.log ((A : ℝ) + 1) / Real.log (A : ℝ) :=
    fun _ hn => log_succ_div_log_anti hA hn
  have hsum_le :
      ∑ n ∈ Finset.Ico A (B - 1),
        (Nat.primeCounting n : ℝ) * ((1 : ℝ) / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ)) ≤
      C_pi * (Real.log ((A : ℝ) + 1) / Real.log (A : ℝ)) *
        (Real.log (Real.log ((B - 1 : ℕ) : ℝ)) - Real.log (Real.log (A : ℝ))) := by
    calc
      ∑ n ∈ Finset.Ico A (B - 1),
          (Nat.primeCounting n : ℝ) * ((1 : ℝ) / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ))
          ≤ ∑ n ∈ Finset.Ico A (B - 1),
              C_pi * (Real.log ((A : ℝ) + 1) / Real.log (A : ℝ)) *
                (Real.log (Real.log (((n + 1 : ℕ) : ℝ))) - Real.log (Real.log (n : ℝ))) := by
        refine Finset.sum_le_sum fun n hn => ?_
        have hn' := Finset.mem_Ico.mp hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        have hln_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
        have hln1_pos : 0 < Real.log ((n : ℝ) + 1) := Real.log_pos (by linarith)
        have hdiff_eq : (1 : ℝ) / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ) =
            1 / ((n : ℝ) * ((n : ℝ) + 1)) := by
          push_cast; field_simp [hn_pos.ne', (by positivity : (n : ℝ) + 1 ≠ 0)]; ring
        rw [hdiff_eq]
        have hpi_n := hpi n hn'.1 (by omega)
        have h1 : (Nat.primeCounting n : ℝ) * (1 / ((n : ℝ) * ((n : ℝ) + 1))) ≤
            C_pi * (n : ℝ) / Real.log (n : ℝ) * (1 / ((n : ℝ) * ((n : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_right hpi_n (by positivity)
        have h2 : C_pi * (n : ℝ) / Real.log (n : ℝ) * (1 / ((n : ℝ) * ((n : ℝ) + 1))) =
            C_pi * (Real.log ((n : ℝ) + 1) / Real.log (n : ℝ)) *
              (1 / (((n : ℝ) + 1) * Real.log ((n : ℝ) + 1))) := by
          field_simp [hn_pos.ne', hln_pos.ne', hln1_pos.ne', (by positivity : (n : ℝ) + 1 ≠ 0)]
        have h3 : C_pi * (Real.log ((n : ℝ) + 1) / Real.log (n : ℝ)) *
              (1 / (((n : ℝ) + 1) * Real.log ((n : ℝ) + 1))) ≤
            C_pi * (Real.log ((A : ℝ) + 1) / Real.log (A : ℝ)) *
              (1 / (((n : ℝ) + 1) * Real.log ((n : ℝ) + 1))) := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hratio n hn'.1) hC) (by positivity)
        have h4 := inv_mul_log_le_log_log_sub (by omega : 3 ≤ n)
        have h5 : C_pi * (Real.log ((A : ℝ) + 1) / Real.log (A : ℝ)) *
              (1 / (((n : ℝ) + 1) * Real.log ((n : ℝ) + 1))) ≤
            C_pi * (Real.log ((A : ℝ) + 1) / Real.log (A : ℝ)) *
              (Real.log (Real.log ((n : ℝ) + 1)) - Real.log (Real.log (n : ℝ))) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
        have hcast : (((n + 1 : ℕ) : ℝ)) = (n : ℝ) + 1 := by push_cast; rfl
        rw [hcast]
        linarith
      _ = C_pi * (Real.log ((A : ℝ) + 1) / Real.log (A : ℝ)) *
            ∑ n ∈ Finset.Ico A (B - 1),
              (Real.log (Real.log (((n + 1 : ℕ) : ℝ))) - Real.log (Real.log (n : ℝ))) := by
        rw [← Finset.mul_sum]
      _ = C_pi * (Real.log ((A : ℝ) + 1) / Real.log (A : ℝ)) *
            (Real.log (Real.log ((B - 1 : ℕ) : ℝ)) - Real.log (Real.log (A : ℝ))) := by
        rw [sum_Ico_sub_eq (by omega : A ≤ B - 1) (fun n => Real.log (Real.log (n : ℝ)))]
  linarith

/-- Prime `1 / (p * log p)` sum upper bound from PNT + Abel summation:
if `3 <= A < B` and `pi(n) <= C_pi * n / log n` for all `n in [A, B)`, then
`sum_{p in primeIco A B} 1 / (p * log p) <=
  C_pi * (1 / (log (B - 1))^2 + (1 + 1 / log A) * (log (A + 1) / log A)^2 * (1 / log A - 1 / log (B - 1)))`. -/
theorem sum_primeIco_inv_mul_log_le {A B : ℕ} {C_pi : ℝ} (hA : 3 ≤ A) (hAB : A < B) (hC : 0 ≤ C_pi)
    (hpi : ∀ n : ℕ, A ≤ n → n < B → (Nat.primeCounting n : ℝ) ≤ C_pi * (n : ℝ) / Real.log (n : ℝ)) :
    ∑ p ∈ primeIco A B, (1 : ℝ) / ((p : ℝ) * Real.log (p : ℝ)) ≤
      C_pi * (1 / (Real.log ((B - 1 : ℕ) : ℝ)) ^ 2 +
        (1 + 1 / Real.log (A : ℝ)) * (Real.log ((A : ℝ) + 1) / Real.log (A : ℝ)) ^ 2 *
          (1 / Real.log (A : ℝ) - 1 / Real.log ((B - 1 : ℕ) : ℝ))) := by
  rw [sum_primeIco_abel (by omega) hAB (fun n => (1 : ℝ) / ((n : ℝ) * Real.log (n : ℝ)))]
  have hlogA_pos : 0 < Real.log (A : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < A))
  have hpiA_nn : 0 ≤ (Nat.primeCounting (A - 1) : ℝ) * ((1 : ℝ) / ((A : ℝ) * Real.log (A : ℝ))) := by
    positivity
  have hB1_pos : (0 : ℝ) < ((B - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < B - 1)
  have hlogB1_pos : 0 < Real.log ((B - 1 : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < B - 1))
  have htop : (Nat.primeCounting (B - 1) : ℝ) * ((1 : ℝ) / (((B - 1 : ℕ) : ℝ) * Real.log ((B - 1 : ℕ) : ℝ))) ≤
      C_pi * (1 / (Real.log ((B - 1 : ℕ) : ℝ)) ^ 2) := by
    have h1 := hpi (B - 1) (by omega) (by omega)
    have h2 := mul_le_mul_of_nonneg_right h1
      (by positivity : (0 : ℝ) ≤ 1 / (((B - 1 : ℕ) : ℝ) * Real.log ((B - 1 : ℕ) : ℝ)))
    have heq : C_pi * ((B - 1 : ℕ) : ℝ) / Real.log ((B - 1 : ℕ) : ℝ) *
          (1 / (((B - 1 : ℕ) : ℝ) * Real.log ((B - 1 : ℕ) : ℝ))) =
        C_pi * (1 / (Real.log ((B - 1 : ℕ) : ℝ)) ^ 2) := by
      field_simp [hB1_pos.ne', hlogB1_pos.ne']
    linarith
  have hA_pos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (by omega : 0 < A)
  have hratio : ∀ n : ℕ, A ≤ n →
      Real.log ((n : ℝ) + 1) / Real.log (n : ℝ) ≤ Real.log ((A : ℝ) + 1) / Real.log (A : ℝ) :=
    fun _ hn => log_succ_div_log_anti hA hn
  let K : ℝ := C_pi * ((1 + 1 / Real.log (A : ℝ)) * (Real.log ((A : ℝ) + 1) / Real.log (A : ℝ)) ^ 2)
  have hK_nn : 0 ≤ K := by positivity
  have hsum_le :
      ∑ n ∈ Finset.Ico A (B - 1),
        (Nat.primeCounting n : ℝ) *
          ((1 : ℝ) / ((n : ℝ) * Real.log (n : ℝ)) - 1 / (((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ))) ≤
      K * (1 / Real.log (A : ℝ) - 1 / Real.log ((B - 1 : ℕ) : ℝ)) := by
    calc
      ∑ n ∈ Finset.Ico A (B - 1),
          (Nat.primeCounting n : ℝ) *
            ((1 : ℝ) / ((n : ℝ) * Real.log (n : ℝ)) - 1 / (((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ)))
          ≤ ∑ n ∈ Finset.Ico A (B - 1),
              K * (1 / Real.log (n : ℝ) - 1 / Real.log (((n + 1 : ℕ) : ℝ))) := by
        refine Finset.sum_le_sum fun n hn => ?_
        have hn' := Finset.mem_Ico.mp hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        have hln_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
        have hln1_pos : 0 < Real.log ((n : ℝ) + 1) := Real.log_pos (by linarith)
        have hcast : (((n + 1 : ℕ) : ℝ)) = (n : ℝ) + 1 := by push_cast; rfl
        rw [hcast]
        have hlog_step : Real.log ((n : ℝ) + 1) - Real.log (n : ℝ) ≤ 1 / (n : ℝ) := by
          have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < ((n : ℝ) + 1) / (n : ℝ))
          rw [Real.log_div (by positivity) (by positivity)] at this
          have heq : ((n : ℝ) + 1) / (n : ℝ) - 1 = 1 / (n : ℝ) := by
            field_simp [hn_pos.ne']; ring
          linarith
        have hdiff_le :
            (1 : ℝ) / ((n : ℝ) * Real.log (n : ℝ)) - 1 / (((n : ℝ) + 1) * Real.log ((n : ℝ) + 1)) ≤
              (1 + 1 / Real.log (n : ℝ)) / ((n : ℝ) * ((n : ℝ) + 1) * Real.log (n : ℝ)) := by
          have h1 : (1 : ℝ) / ((n : ℝ) * Real.log (n : ℝ)) -
                1 / (((n : ℝ) + 1) * Real.log ((n : ℝ) + 1)) =
              (((n : ℝ) + 1) * Real.log ((n : ℝ) + 1) - (n : ℝ) * Real.log (n : ℝ)) /
                ((n : ℝ) * ((n : ℝ) + 1) * Real.log (n : ℝ) * Real.log ((n : ℝ) + 1)) := by
            field_simp [hn_pos.ne', hln_pos.ne', hln1_pos.ne', (by positivity : (n : ℝ) + 1 ≠ 0)]
          rw [h1]
          have hnum : ((n : ℝ) + 1) * Real.log ((n : ℝ) + 1) - (n : ℝ) * Real.log (n : ℝ) ≤
              Real.log ((n : ℝ) + 1) * (1 + 1 / Real.log (n : ℝ)) := by
            have hln_le : Real.log (n : ℝ) ≤ Real.log ((n : ℝ) + 1) :=
              Real.log_le_log hn_pos (by linarith)
            have hmul : (n : ℝ) * (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ)) ≤ 1 := by
              have := mul_le_mul_of_nonneg_left hlog_step hn_pos.le
              have heq : (n : ℝ) * (1 / (n : ℝ)) = 1 := by field_simp [hn_pos.ne']
              linarith
            have h3 : (1 : ℝ) ≤ Real.log ((n : ℝ) + 1) / Real.log (n : ℝ) :=
              (one_le_div hln_pos).mpr hln_le
            have h4 : Real.log ((n : ℝ) + 1) * (1 + 1 / Real.log (n : ℝ)) =
                Real.log ((n : ℝ) + 1) + Real.log ((n : ℝ) + 1) / Real.log (n : ℝ) := by ring
            linarith
          calc
            (((n : ℝ) + 1) * Real.log ((n : ℝ) + 1) - (n : ℝ) * Real.log (n : ℝ)) /
                ((n : ℝ) * ((n : ℝ) + 1) * Real.log (n : ℝ) * Real.log ((n : ℝ) + 1))
                ≤ (Real.log ((n : ℝ) + 1) * (1 + 1 / Real.log (n : ℝ))) /
                  ((n : ℝ) * ((n : ℝ) + 1) * Real.log (n : ℝ) * Real.log ((n : ℝ) + 1)) :=
              div_le_div_of_nonneg_right hnum (by positivity)
            _ = (1 + 1 / Real.log (n : ℝ)) / ((n : ℝ) * ((n : ℝ) + 1) * Real.log (n : ℝ)) := by
              field_simp [hn_pos.ne', hln_pos.ne', hln1_pos.ne', (by positivity : (n : ℝ) + 1 ≠ 0)]
        have hpi_n := hpi n hn'.1 (by omega)
        have hdiff_nn : 0 ≤ (1 : ℝ) / ((n : ℝ) * Real.log (n : ℝ)) -
            1 / (((n : ℝ) + 1) * Real.log ((n : ℝ) + 1)) := by
          have hle : (n : ℝ) * Real.log (n : ℝ) ≤ ((n : ℝ) + 1) * Real.log ((n : ℝ) + 1) :=
            mul_le_mul (by linarith) (Real.log_le_log hn_pos (by linarith)) hln_pos.le (by positivity)
          have := one_div_le_one_div_of_le (by positivity) hle
          linarith
        have hstep1 : (Nat.primeCounting n : ℝ) *
              ((1 : ℝ) / ((n : ℝ) * Real.log (n : ℝ)) - 1 / (((n : ℝ) + 1) * Real.log ((n : ℝ) + 1))) ≤
            (C_pi * (n : ℝ) / Real.log (n : ℝ)) *
              ((1 + 1 / Real.log (n : ℝ)) / ((n : ℝ) * ((n : ℝ) + 1) * Real.log (n : ℝ))) :=
          mul_le_mul hpi_n hdiff_le hdiff_nn (by positivity)
        have hstep2 : (C_pi * (n : ℝ) / Real.log (n : ℝ)) *
              ((1 + 1 / Real.log (n : ℝ)) / ((n : ℝ) * ((n : ℝ) + 1) * Real.log (n : ℝ))) =
            C_pi * ((1 + 1 / Real.log (n : ℝ)) * (Real.log ((n : ℝ) + 1) / Real.log (n : ℝ)) ^ 2) *
              (1 / (((n : ℝ) + 1) * (Real.log ((n : ℝ) + 1)) ^ 2)) := by
          field_simp [hn_pos.ne', hln_pos.ne', hln1_pos.ne', (by positivity : (n : ℝ) + 1 ≠ 0)]
        have hinv_le : 1 + 1 / Real.log (n : ℝ) ≤ 1 + 1 / Real.log (A : ℝ) := by
          have := one_div_le_one_div_of_le hlogA_pos (Real.log_le_log hA_pos (by exact_mod_cast hn'.1 : (A : ℝ) ≤ (n : ℝ)))
          linarith
        have hrat_sq : (Real.log ((n : ℝ) + 1) / Real.log (n : ℝ)) ^ 2 ≤
            (Real.log ((A : ℝ) + 1) / Real.log (A : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (hratio n hn'.1) 2
        have hK_ge : C_pi * ((1 + 1 / Real.log (n : ℝ)) * (Real.log ((n : ℝ) + 1) / Real.log (n : ℝ)) ^ 2) ≤ K := by
          dsimp [K]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul hinv_le hrat_sq (by positivity) (by positivity)) hC
        have hstep3 := mul_le_mul_of_nonneg_right hK_ge
          (by positivity : (0 : ℝ) ≤ 1 / (((n : ℝ) + 1) * (Real.log ((n : ℝ) + 1)) ^ 2))
        have hstep4 := mul_le_mul_of_nonneg_left (inv_mul_log_sq_le_inv_log_sub (by omega : 3 ≤ n)) hK_nn
        linarith
      _ = K * ∑ n ∈ Finset.Ico A (B - 1),
            (1 / Real.log (n : ℝ) - 1 / Real.log (((n + 1 : ℕ) : ℝ))) := by
        rw [← Finset.mul_sum]
      _ = K * (1 / Real.log (A : ℝ) - 1 / Real.log ((B - 1 : ℕ) : ℝ)) := by
        have ht := sum_Ico_sub_eq (by omega : A ≤ B - 1) (fun n => -(1 / Real.log (n : ℝ)))
        have hcongr : ∑ n ∈ Finset.Ico A (B - 1),
            (1 / Real.log (n : ℝ) - 1 / Real.log (((n + 1 : ℕ) : ℝ))) =
          ∑ n ∈ Finset.Ico A (B - 1),
            (-(1 / Real.log (((n + 1 : ℕ) : ℝ))) - -(1 / Real.log (n : ℝ))) := by
          refine Finset.sum_congr rfl fun n _ => by ring
        rw [hcongr, ht]; ring
  dsimp [K] at hsum_le
  linarith

/-- Numerical constant `omegaMax = 5672 / 10000`: satisfies `(1 + log (u - 1)) / u <= omegaMax`
for all `u > 1`. -/
noncomputable def omegaMax : ℝ := 5672 / 10000

/-- Elementary Taylor lower bound `17632 / 10000 <= exp (5672 / 10000)`. -/
lemma rat_le_exp_omegaMax : (17632 : ℝ) / 10000 ≤ Real.exp omegaMax := by
  have h0 : (0 : ℝ) ≤ omegaMax := by unfold omegaMax; norm_num
  have h := Real.sum_le_exp_of_nonneg h0 6
  have hsum : ∑ i ∈ Finset.range 6, omegaMax ^ i / (Nat.factorial i : ℝ) ≥ (17632 : ℝ) / 10000 := by
    unfold omegaMax
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  linarith

/-- Uniform Buchstab upper bound on `(1, infinity)`:
for all `u > 1`, `(1 + log (u - 1)) / u <= omegaMax`. -/
theorem one_add_log_div_le_omegaMax {u : ℝ} (hu : 1 < u) :
    (1 + Real.log (u - 1)) / u ≤ omegaMax := by
  have ht_pos : 0 < u - 1 := by linarith
  have hu_pos : 0 < u := by linarith
  rw [div_le_iff₀ hu_pos]
  let t₀ : ℝ := 17632 / 10000
  have ht₀_pos : 0 < t₀ := by positivity
  have hlog_t₀ : Real.log t₀ ≤ omegaMax := by
    rw [Real.log_le_iff_le_exp ht₀_pos]
    exact rat_le_exp_omegaMax
  have hinv_t₀ : 1 / t₀ ≤ omegaMax := by
    dsimp [t₀]; unfold omegaMax; norm_num
  have hlog_step : Real.log ((u - 1) / t₀) ≤ (u - 1) / t₀ - 1 :=
    Real.log_le_sub_one_of_pos (div_pos ht_pos ht₀_pos)
  rw [Real.log_div ht_pos.ne' ht₀_pos.ne'] at hlog_step
  have h1 : 1 + Real.log (u - 1) ≤ Real.log t₀ + (u - 1) * (1 / t₀) := by
    have : (u - 1) / t₀ = (u - 1) * (1 / t₀) := by ring
    linarith
  have h2 : (u - 1) * (1 / t₀) ≤ (u - 1) * omegaMax :=
    mul_le_mul_of_nonneg_left hinv_t₀ ht_pos.le
  calc
    1 + Real.log (u - 1) ≤ Real.log t₀ + (u - 1) * (1 / t₀) := h1
    _ ≤ omegaMax + (u - 1) * omegaMax := add_le_add hlog_t₀ h2
    _ = omegaMax * u := by ring

/-- Model rough-number upper bound for `u <= 2` (`y <= z^2`):
`siftSum oneWeight y 1 z <= 1 + piReal y`. -/
lemma siftSum_oneWeight_le_pi_of_sq {y z : ℕ} (hy : y ≤ z * z) :
    siftSum oneWeight y 1 z ≤ 1 + piReal (y : ℝ) := by
  rw [siftSum_oneWeight]
  have hsub : (siftSet y 1 z).erase 1 ⊆ (Finset.range (y + 1)).filter Nat.Prime := by
    intro n hn
    have hne : n ≠ 1 := (Finset.mem_erase.mp hn).1
    have hmem := mem_siftSet.mp (Finset.mem_erase.mp hn).2
    have hn2 : 2 ≤ n := by omega
    have hprime : n.Prime := by
      by_contra hnp
      have hfac : n.minFac * n.minFac ≤ n := by
        simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
      have hge : z ≤ n.minFac := (isRough_iff_le_minFac hn2).mp hmem.2.2.2
      have hsq : z * z ≤ n.minFac * n.minFac := Nat.mul_le_mul hge hge
      omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hprime⟩
  have hcard1 : (siftSet y 1 z).card ≤ 1 + ((siftSet y 1 z).erase 1).card := by
    by_cases h1 : 1 ∈ siftSet y 1 z
    · have := Finset.card_erase_add_one h1; omega
    · rw [Finset.erase_eq_of_notMem h1]; omega
  have hcard2 : ((siftSet y 1 z).erase 1).card ≤ Nat.primeCounting y := by
    rw [← Nat.primesLE_card_eq_primeCounting, Nat.primesLE_eq_filter_range]
    exact Finset.card_le_card hsub
  have hpi : piReal (y : ℝ) = (Nat.primeCounting y : ℝ) := by
    unfold piReal; rw [Nat.floor_natCast]
  rw [hpi]
  exact_mod_cast le_trans hcard1 (Nat.add_le_add_left hcard2 1)

/-- Prime sum `sum_{p in primeIco A B} 1 / (p * log (Y / p))` bounded via `sum_primeIco_inv_le`
when `2 * B <= Y`. -/
theorem sum_primeIco_inv_mul_log_div_le {A B Y : ℕ} {C_pi : ℝ}
    (hA : 3 ≤ A) (hAB : A < B) (hBY : 2 * B ≤ Y) (hC : 0 ≤ C_pi)
    (hpi : ∀ n : ℕ, A ≤ n → n < B → (Nat.primeCounting n : ℝ) ≤ C_pi * (n : ℝ) / Real.log (n : ℝ)) :
    ∑ p ∈ primeIco A B, (1 : ℝ) / ((p : ℝ) * Real.log ((Y : ℝ) / (p : ℝ))) ≤
      (1 / Real.log ((Y : ℝ) / (B : ℝ))) *
        (C_pi * (1 / Real.log ((B - 1 : ℕ) : ℝ) +
          (Real.log ((A : ℝ) + 1) / Real.log (A : ℝ)) *
            (Real.log (Real.log ((B - 1 : ℕ) : ℝ)) - Real.log (Real.log (A : ℝ))))) := by
  have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (by omega : 0 < B)
  have hYB_gt1 : (1 : ℝ) < (Y : ℝ) / (B : ℝ) := by
    rw [one_lt_div hB_pos]
    exact_mod_cast (by omega : B < Y)
  have hlogYB_pos : 0 < Real.log ((Y : ℝ) / (B : ℝ)) := Real.log_pos hYB_gt1
  have hstep :
      ∑ p ∈ primeIco A B, (1 : ℝ) / ((p : ℝ) * Real.log ((Y : ℝ) / (p : ℝ))) ≤
        (1 / Real.log ((Y : ℝ) / (B : ℝ))) * ∑ p ∈ primeIco A B, (1 : ℝ) / (p : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    have hp' := Finset.mem_filter.mp hp
    have hpI := Finset.mem_Ico.mp hp'.1
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
    have hdiv_ge : (Y : ℝ) / (B : ℝ) ≤ (Y : ℝ) / (p : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) hp_pos (by exact_mod_cast hpI.2.le)
    have hlog_ge : Real.log ((Y : ℝ) / (B : ℝ)) ≤ Real.log ((Y : ℝ) / (p : ℝ)) :=
      Real.log_le_log (by positivity) hdiv_ge
    have h1 : (1 : ℝ) / ((p : ℝ) * Real.log ((Y : ℝ) / (p : ℝ))) ≤
        (1 : ℝ) / ((p : ℝ) * Real.log ((Y : ℝ) / (B : ℝ))) :=
      one_div_le_one_div_of_le (mul_pos hp_pos hlogYB_pos)
        (mul_le_mul_of_nonneg_left hlog_ge hp_pos.le)
    have h2 : (1 : ℝ) / ((p : ℝ) * Real.log ((Y : ℝ) / (B : ℝ))) =
        (1 / Real.log ((Y : ℝ) / (B : ℝ))) * (1 / (p : ℝ)) := by
      field_simp [hp_pos.ne', hlogYB_pos.ne']
    linarith
  exact le_trans hstep (mul_le_mul_of_nonneg_left (sum_primeIco_inv_le hA hAB hC hpi) (by positivity))

/-- Shifting a multiplier `p` out of `siftSum oneWeight y p z` gives at most
`siftSum oneWeight (y / p + 1) 1 z`. -/
lemma siftSum_oneWeight_mul_le {y p z : ℕ} (hp : 1 ≤ p) :
    siftSum oneWeight y p z ≤ siftSum oneWeight (y / p + 1) 1 z := by
  rw [siftSum_oneWeight, siftSum_oneWeight]
  have hsub : siftSet y p z ⊆ siftSet (y / p + 1) 1 z := by
    intro n hn
    have hmem := mem_siftSet.mp hn
    have hlt : n * p < y := by rw [mul_comm]; exact hmem.2.2.1
    have hle : n ≤ y / p := (Nat.le_div_iff_mul_le hp).mpr (Nat.le_of_lt hlt)
    refine mem_siftSet.mpr ⟨hmem.1, by omega, ?_, hmem.2.2.2⟩
    rw [one_mul]; omega
  exact_mod_cast Finset.card_le_card hsub

/-- One-step Buchstab upper bound for `siftSum oneWeight y 1 z` at `z <= sqrt y + 1`. -/
lemma siftSum_oneWeight_le_pi_add_sum {y z : ℕ} (hzy : z ≤ Nat.sqrt y + 1) :
    siftSum oneWeight y 1 z ≤
      1 + piReal (y : ℝ) +
        ∑ p ∈ primeIco z (Nat.sqrt y + 1), siftSum oneWeight (y / p + 1) 1 p := by
  have hb := buchstab_identity oneWeight y 1 z (Nat.sqrt y + 1) (le_refl 1) hzy
  simp only [one_mul] at hb
  have hsq : y ≤ (Nat.sqrt y + 1) * (Nat.sqrt y + 1) := by
    have := Nat.lt_succ_sqrt y
    nlinarith
  have hmain := siftSum_oneWeight_le_pi_of_sq hsq
  have hsum :
      ∑ p ∈ primeIco z (Nat.sqrt y + 1), siftSum oneWeight y p p ≤
        ∑ p ∈ primeIco z (Nat.sqrt y + 1), siftSum oneWeight (y / p + 1) 1 p := by
    refine Finset.sum_le_sum fun p hp => ?_
    exact siftSum_oneWeight_mul_le (Finset.mem_filter.mp hp).2.one_le
  change siftSum oneWeight y 1 (Nat.sqrt y + 1) =
    siftSum oneWeight y 1 z - ∑ p ∈ primeIco z (Nat.sqrt y + 1), siftSum oneWeight y p p at hb
  linarith

/-- Asymptotic lower bound for the model-set sifted count at `sqrt X + 1`:
for any `eps > 0`, eventually `(1 - eps) * X / log X <= siftSum oneWeight X 1 (Nat.sqrt X + 1)`. -/
theorem eventually_siftSum_oneWeight_sqrt_ge {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop,
      (1 - ε) * (X : ℝ) / Real.log (X : ℝ) ≤
        siftSum oneWeight X 1 (Nat.sqrt X + 1) := by
  have hpi_nat : ∀ᶠ X : ℕ in atTop,
      (1 - ε / 2) * ((X - 1 : ℕ) : ℝ) / Real.log ((X - 1 : ℕ) : ℝ) ≤
        piReal ((X - 1 : ℕ) : ℝ) := by
    have hcomp : Tendsto (fun X : ℕ => ((X - 1 : ℕ) : ℝ)) atTop atTop := by
      refine tendsto_atTop_atTop.mpr fun b => ?_
      refine ⟨Nat.ceil (max b 0) + 2, fun n hn => ?_⟩
      have h1 : (Nat.ceil (max b 0) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : Nat.ceil (max b 0) ≤ n - 1)
      have h2 : max b 0 ≤ (Nat.ceil (max b 0) : ℝ) := Nat.le_ceil _
      linarith [le_max_left b 0]
    filter_upwards [hcomp.eventually (eventually_pi_bounds (by linarith : 0 < ε / 2))] with X hX
    exact hX.1
  have hsqrt_small : ∀ᶠ X : ℕ in atTop,
      ((Nat.sqrt X : ℝ) + 2) * Real.log (X : ℝ) ≤ (ε / 4) * (X : ℝ) := by
    have ht : Tendsto (fun x : ℝ => (Real.sqrt x + 2) * Real.log x / x) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x := (8 : ℝ))).div_atTop
        (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)))
      filter_upwards [eventually_gt_atTop (16 : ℝ)] with x hx
      have hx_pos : 0 < x := by linarith
      have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
      have hlog_le : Real.log x ≤ 4 * x ^ ((1 : ℝ) / 4) := by
        have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos ((1 : ℝ) / 4))
        rw [Real.log_rpow hx_pos] at h
        linarith
      have hsqrt_eq : Real.sqrt x = x ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow x
      have h2_le : (2 : ℝ) ≤ x ^ ((1 : ℝ) / 2) := by
        rw [← hsqrt_eq, Real.le_sqrt (by norm_num) hx_pos.le]; linarith
      rw [Real.norm_of_nonneg (by positivity)]
      have hnum : (Real.sqrt x + 2) * Real.log x ≤ 8 * x ^ ((3 : ℝ) / 4) := by
        rw [hsqrt_eq]
        have hmul : (x ^ ((1 : ℝ) / 2) + 2) * Real.log x ≤
            (2 * x ^ ((1 : ℝ) / 2)) * (4 * x ^ ((1 : ℝ) / 4)) :=
          mul_le_mul (by linarith) hlog_le hlog_nn (by positivity)
        have hpow : x ^ ((1 : ℝ) / 2) * x ^ ((1 : ℝ) / 4) = x ^ ((3 : ℝ) / 4) := by
          rw [← Real.rpow_add hx_pos]; norm_num
        linarith
      have hdiv : 8 * x ^ ((3 : ℝ) / 4) / x = 8 / x ^ ((1 : ℝ) / 4) := by
        have h1 : x = x ^ ((3 : ℝ) / 4) * x ^ ((1 : ℝ) / 4) := by
          rw [← Real.rpow_add hx_pos]; norm_num
        have hp1 : x ^ ((3 : ℝ) / 4) ≠ 0 := (Real.rpow_pos_of_pos hx_pos _).ne'
        have hp2 : x ^ ((1 : ℝ) / 4) ≠ 0 := (Real.rpow_pos_of_pos hx_pos _).ne'
        calc 8 * x ^ ((3 : ℝ) / 4) / x
            = 8 * x ^ ((3 : ℝ) / 4) / (x ^ ((3 : ℝ) / 4) * x ^ ((1 : ℝ) / 4)) := by rw [← h1]
          _ = 8 / x ^ ((1 : ℝ) / 4) := by field_simp [hp1, hp2]
      calc (Real.sqrt x + 2) * Real.log x / x
          ≤ 8 * x ^ ((3 : ℝ) / 4) / x := div_le_div_of_nonneg_right hnum hx_pos.le
        _ = 8 / x ^ ((1 : ℝ) / 4) := hdiv
    have hcomp := ht.comp tendsto_natCast_atTop_atTop
    filter_upwards [(tendsto_order.1 hcomp).2 (ε / 4) (by linarith),
      eventually_ge_atTop 4] with X hX hX4
    have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
    have h1 : (Real.sqrt (X : ℝ) + 2) * Real.log (X : ℝ) < (ε / 4) * (X : ℝ) :=
      (div_lt_iff₀ hX_pos).1 hX
    have hsq : (Nat.sqrt X : ℝ) ≤ Real.sqrt (X : ℝ) := by
      rw [Real.le_sqrt (by positivity) (by positivity), sq]
      exact_mod_cast Nat.sqrt_le X
    have hlog_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
    have h2 : ((Nat.sqrt X : ℝ) + 2) * Real.log (X : ℝ) ≤
        (Real.sqrt (X : ℝ) + 2) * Real.log (X : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) hlog_nn
    linarith
  have hX_large : ∀ᶠ X : ℕ in atTop, (4 : ℝ) / ε ≤ (X : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (4 / ε))
  filter_upwards [hpi_nat, hsqrt_small, hX_large, eventually_ge_atTop 4] with X hpi hsq hXl hX4
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hlogX1_pos : 0 < Real.log ((X - 1 : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < X - 1))
  have hlog_le : Real.log ((X - 1 : ℕ) : ℝ) ≤ Real.log (X : ℝ) :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < X - 1)) (by exact_mod_cast (by omega : X - 1 ≤ X))
  have hmain := siftSum_oneWeight_sqrt_ge (by omega : 2 ≤ X)
  have hpi_eq : piReal ((X - 1 : ℕ) : ℝ) = (Nat.primeCounting (X - 1) : ℝ) := by
    unfold piReal; rw [Nat.floor_natCast]
  rw [hpi_eq] at hpi
  have hcnt_sq : (Nat.primeCounting (Nat.sqrt X) : ℝ) ≤ (Nat.sqrt X : ℝ) := by
    have hle : Nat.primeCounting (Nat.sqrt X) ≤ Nat.sqrt X := by
      rw [← Nat.primesLE_card_eq_primeCounting, Nat.primesLE_eq_filter_range]
      have hsub : (Finset.range (Nat.sqrt X + 1)).filter Nat.Prime ⊆ Finset.Icc 1 (Nat.sqrt X) := by
        intro p hp
        have hp' := Finset.mem_filter.mp hp
        have hlt := Finset.mem_range.mp hp'.1
        exact Finset.mem_Icc.mpr ⟨hp'.2.one_le, by omega⟩
      calc ((Finset.range (Nat.sqrt X + 1)).filter Nat.Prime).card
          ≤ (Finset.Icc 1 (Nat.sqrt X)).card := Finset.card_le_card hsub
        _ = Nat.sqrt X := by simp
    exact_mod_cast hle
  have hX1_cast : ((X - 1 : ℕ) : ℝ) = (X : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ X)]; simp
  rw [hX1_cast] at hpi hlogX1_pos hlog_le
  have hpi_div : (1 - ε / 2) * ((X : ℝ) - 1) / Real.log (X : ℝ) ≤
      (Nat.primeCounting (X - 1) : ℝ) := by
    by_cases h1 : 0 ≤ 1 - ε / 2
    · have hnum_nn : 0 ≤ (1 - ε / 2) * ((X : ℝ) - 1) :=
        mul_nonneg h1 (by linarith)
      have hle : (1 - ε / 2) * ((X : ℝ) - 1) / Real.log (X : ℝ) ≤
          (1 - ε / 2) * ((X : ℝ) - 1) / Real.log ((X : ℝ) - 1) :=
        div_le_div_of_nonneg_left hnum_nn hlogX1_pos hlog_le
      linarith
    · push Not at h1
      have hneg : (1 - ε / 2) * ((X : ℝ) - 1) / Real.log (X : ℝ) ≤ 0 := by
        apply div_nonpos_of_nonpos_of_nonneg
        · exact mul_nonpos_of_nonpos_of_nonneg h1.le (by linarith)
        · exact hlogX_pos.le
      have hnn : (0 : ℝ) ≤ (Nat.primeCounting (X - 1) : ℝ) := by positivity
      linarith
  have hsq_div : (Nat.sqrt X : ℝ) + 2 ≤ (ε / 4) * (X : ℝ) / Real.log (X : ℝ) := by
    rw [le_div_iff₀ hlogX_pos]; linarith
  have h1_le : (1 - ε / 2) * 1 ≤ (ε / 4) * (X : ℝ) := by
    have h4e : (4 : ℝ) ≤ (X : ℝ) * ε := (div_le_iff₀ hε).1 hXl
    nlinarith
  have h1_div : (1 - ε / 2) / Real.log (X : ℝ) ≤ (ε / 4) * (X : ℝ) / Real.log (X : ℝ) :=
    div_le_div_of_nonneg_right (by linarith) hlogX_pos.le
  have hsplit : (1 - ε / 2) * ((X : ℝ) - 1) / Real.log (X : ℝ) =
      (1 - ε / 2) * (X : ℝ) / Real.log (X : ℝ) - (1 - ε / 2) / Real.log (X : ℝ) := by ring
  have hsplit2 : (1 - ε) * (X : ℝ) / Real.log (X : ℝ) =
      (1 - ε / 2) * (X : ℝ) / Real.log (X : ℝ) -
      (ε / 4) * (X : ℝ) / Real.log (X : ℝ) -
      (ε / 4) * (X : ℝ) / Real.log (X : ℝ) := by ring
  linarith

end ModelAsymptotics

section HarmanSieveMain

open Filter Asymptotics
open scoped Topology

/-- Parameterized Maynard Section 6 cutoffs with `z₁ = floor(X^(θ₂ - θ₁))`,
`z₂ = floor(X^θ₁)`, `z₃ = floor(X^θ₂)`, `z₄ = sqrt X + 1`, `z₅ = floor(X^(1 - θ₂))`,
`z₆ = floor(X^(1 - θ₁))`. -/
noncomputable def maynardParamCutoffs (θ₁ θ₂ : ℝ)
    (hθ₁_pos : 0 < θ₁) (hθ₁₂ : θ₁ < θ₂) (hθ₂_half : θ₂ < 1 / 2)
    (hgap : θ₂ - θ₁ ≤ θ₁)
    (X : ℕ) (hX1 : 2 ≤ X)
    (hz₁_lo : (2 : ℝ) ≤ (X : ℝ) ^ (θ₂ - θ₁))
    (hz₄₅ : (Nat.sqrt X + 1 : ℝ) ≤ (X : ℝ) ^ (1 - θ₂)) : HarmanCutoffs where
  X := X
  z₁ := ⌊(X : ℝ) ^ (θ₂ - θ₁)⌋₊
  z₂ := ⌊(X : ℝ) ^ θ₁⌋₊
  z₃ := ⌊(X : ℝ) ^ θ₂⌋₊
  z₄ := Nat.sqrt X + 1
  z₅ := ⌊(X : ℝ) ^ (1 - θ₂)⌋₊
  z₆ := ⌊(X : ℝ) ^ (1 - θ₁)⌋₊
  hz₁ := Nat.le_floor hz₁_lo
  h12 := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast (by omega : 1 ≤ X)) hgap)
  h23 := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast (by omega : 1 ≤ X)) hθ₁₂.le)
  h34 := by
    have hle : (X : ℝ) ^ θ₂ ≤ Real.sqrt (X : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ X)) hθ₂_half.le
    have hfl : ⌊(X : ℝ) ^ θ₂⌋₊ ≤ ⌊Real.sqrt (X : ℝ)⌋₊ := Nat.floor_mono hle
    have hsq : ⌊Real.sqrt (X : ℝ)⌋₊ < Nat.sqrt X + 1 := by
      rw [Nat.floor_lt (Real.sqrt_nonneg _), Real.sqrt_lt' (by positivity)]
      have := Nat.lt_succ_sqrt X
      push_cast; rw [sq]
      exact_mod_cast (by nlinarith : X < (Nat.sqrt X + 1) * (Nat.sqrt X + 1))
    omega
  h45 := Nat.le_floor (by push_cast; exact hz₄₅)
  h56 := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast (by omega : 1 ≤ X)) (by linarith))
  h6X := by
    have hle : (X : ℝ) ^ (1 - θ₁) ≤ (X : ℝ) := by
      calc (X : ℝ) ^ (1 - θ₁)
          ≤ (X : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le
            (by exact_mod_cast (by omega : 1 ≤ X)) (by linarith)
        _ = (X : ℝ) := Real.rpow_one _
    have hfl : (⌊(X : ℝ) ^ (1 - θ₁)⌋₊ : ℝ) ≤ (X : ℝ) :=
      le_trans (Nat.floor_le (by positivity)) hle
    exact_mod_cast hfl
  hz₄_eq := rfl

/-- Standard Maynard (2019) Section 6 cutoffs (`z₁ = X^{13/200}`, `z₂ = X^{9/25}`,
`z₃ = X^{17/40}`, `z₄ = sqrt X + 1`, `z₅ = X^{23/40}`, `z₆ = X^{16/25}`) for `X >= 2^40`. -/
noncomputable def maynardCutoffs (X : ℕ) (hX : 2 ^ 40 ≤ X) : HarmanCutoffs :=
  maynardParamCutoffs (9 / 25) (17 / 40)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    X (by omega)
    (by
      have hbase : ((2 : ℝ) ^ (40 : ℕ)) ≤ (X : ℝ) := by exact_mod_cast hX
      have h1 : (2 : ℝ) ≤ ((2 : ℝ) ^ (40 : ℕ)) ^ ((17 : ℝ) / 40 - 9 / 25) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        have hexp : (1 : ℝ) ≤ (40 : ℝ) * ((17 : ℝ) / 40 - 9 / 25) := by norm_num
        calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
          _ ≤ (2 : ℝ) ^ ((40 : ℝ) * ((17 : ℝ) / 40 - 9 / 25)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
      have h2 : ((2 : ℝ) ^ (40 : ℕ)) ^ ((17 : ℝ) / 40 - 9 / 25) ≤
          (X : ℝ) ^ ((17 : ℝ) / 40 - 9 / 25) :=
        Real.rpow_le_rpow (by positivity) hbase (by norm_num)
      linarith)
    (by
      have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
      have hbase : ((2 : ℝ) ^ (40 : ℕ)) ≤ (X : ℝ) := by exact_mod_cast hX
      have hfac : (8 : ℝ) ≤ (X : ℝ) ^ ((3 : ℝ) / 40) := by
        have h1 : (8 : ℝ) = ((2 : ℝ) ^ (40 : ℕ)) ^ ((3 : ℝ) / 40) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          norm_num
        rw [h1]
        exact Real.rpow_le_rpow (by positivity) hbase (by norm_num)
      have hsq_ge : (1 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2) :=
        Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ X)) (by norm_num)
      have hsq_le : (Nat.sqrt X : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2) := by
        rw [← Real.sqrt_eq_rpow, Real.le_sqrt (by positivity) (by positivity), sq]
        exact_mod_cast Nat.sqrt_le X
      have hprod : (X : ℝ) ^ ((1 : ℝ) - 17 / 40) =
          (X : ℝ) ^ ((1 : ℝ) / 2) * (X : ℝ) ^ ((3 : ℝ) / 40) := by
        rw [← Real.rpow_add hX_pos]; norm_num
      nlinarith)

/-- Abstract Asymptotic Harman Sieve Lower Bound:
given sets `A k`, scales `X k -> infty`, densities `alpha k > 0` with
`alpha k * X k / log (X k) -> infty`, a model-set dropped-mass bound `c_drop`,
and Type I / Type II / boundary error bounds `eps1, eps2, eps3` satisfying
`c_drop + eps1 + eps2 + eps3 < 1`, the number of primes in `A k` below `X k`
is eventually at least `((1 - (c_drop + eps1 + eps2 + eps3)) / 2) * alpha k * X k / log (X k)`. -/
theorem harman_sieve_lower_bound
    {X : ℕ → ℕ} {A : ℕ → Finset ℕ} {α : ℕ → ℝ} {C : ℕ → HarmanCutoffs}
    {c_drop ε₁ ε₂ ε₃ : ℝ}
    (hX_top : Tendsto X atTop atTop)
    (hCX : ∀ᶠ k in atTop, (C k).X = X k)
    (hα_pos : ∀ᶠ k in atTop, 0 < α k)
    (hscale_top : Tendsto (fun k => α k * (X k : ℝ) / Real.log (X k : ℝ)) atTop atTop)
    (hdrop : ∀ᶠ k in atTop,
      harmanDroppedModelSum (C k) ≤ c_drop * (X k : ℝ) / Real.log (X k : ℝ))
    (hTypeI : ∀ᶠ k in atTop,
      |harmanTypeISum (C k) (fun n => indSet (A k) n - α k * oneWeight n)| ≤
        ε₁ * α k * (X k : ℝ) / Real.log (X k : ℝ))
    (hTypeII : ∀ᶠ k in atTop,
      |harmanTypeIISum (C k) (fun n => indSet (A k) n - α k * oneWeight n)| ≤
        ε₂ * α k * (X k : ℝ) / Real.log (X k : ℝ))
    (hBdry : ∀ᶠ k in atTop,
      |harmanBoundarySum (C k) (fun n => indSet (A k) n - α k * oneWeight n)| ≤
        ε₃ * α k * (X k : ℝ) / Real.log (X k : ℝ))
    (hmargin : c_drop + ε₁ + ε₂ + ε₃ < 1) :
    ∀ᶠ k in atTop,
      ((1 - (c_drop + ε₁ + ε₂ + ε₃)) / 2) * α k * (X k : ℝ) / Real.log (X k : ℝ) ≤
        (((A k).filter (fun p => p.Prime ∧ p < X k)).card : ℝ) := by
  set δ : ℝ := 1 - (c_drop + ε₁ + ε₂ + ε₃)
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  have hmain := hX_top.eventually (eventually_siftSum_oneWeight_sqrt_ge (by linarith : 0 < δ / 4))
  have hone := hscale_top.eventually (eventually_ge_atTop (4 / δ))
  filter_upwards [hCX, hα_pos, hmain, hdrop, hTypeI, hTypeII, hBdry, hone] with
    k hCXk hαk hmaink hdropk hI hII hB honek
  have hcomb := harman_sieve_combinatorial_lower (C k) (A k) (α k) hαk.le
  rw [hCXk] at hcomb
  have hmain_z4 : (1 - δ / 4) * (X k : ℝ) / Real.log (X k : ℝ) ≤
      siftSum oneWeight (X k) 1 (C k).z₄ := by
    rw [(C k).hz₄_eq, hCXk]
    exact hmaink
  have hdiff_model :
      (1 - δ / 4 - c_drop) * (X k : ℝ) / Real.log (X k : ℝ) ≤
        siftSum oneWeight (X k) 1 (C k).z₄ - harmanDroppedModelSum (C k) := by
    have hsplit : (1 - δ / 4 - c_drop) * (X k : ℝ) / Real.log (X k : ℝ) =
        (1 - δ / 4) * (X k : ℝ) / Real.log (X k : ℝ) - c_drop * (X k : ℝ) / Real.log (X k : ℝ) := by
      ring
    linarith
  have hmul_model :
      α k * ((1 - δ / 4 - c_drop) * (X k : ℝ) / Real.log (X k : ℝ)) ≤
        α k * (siftSum oneWeight (X k) 1 (C k).z₄ - harmanDroppedModelSum (C k)) :=
    mul_le_mul_of_nonneg_left hdiff_model hαk.le
  have hI_lo : -(ε₁ * α k * (X k : ℝ) / Real.log (X k : ℝ)) ≤
      harmanTypeISum (C k) (fun n => indSet (A k) n - α k * oneWeight n) :=
    (abs_le.mp hI).1
  have hII_lo : -(ε₂ * α k * (X k : ℝ) / Real.log (X k : ℝ)) ≤
      harmanTypeIISum (C k) (fun n => indSet (A k) n - α k * oneWeight n) :=
    (abs_le.mp hII).1
  have hB_lo : -(ε₃ * α k * (X k : ℝ) / Real.log (X k : ℝ)) ≤
      harmanBoundarySum (C k) (fun n => indSet (A k) n - α k * oneWeight n) :=
    (abs_le.mp hB).1
  have hone_le : (1 : ℝ) ≤ (δ / 4) * (α k * (X k : ℝ) / Real.log (X k : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_left honek (by linarith : 0 ≤ δ / 4)
    have heq : (δ / 4) * (4 / δ) = 1 := by field_simp [hδ_pos.ne']
    linarith
  have hident :
      α k * ((1 - δ / 4 - c_drop) * (X k : ℝ) / Real.log (X k : ℝ))
      - ε₁ * α k * (X k : ℝ) / Real.log (X k : ℝ)
      - ε₂ * α k * (X k : ℝ) / Real.log (X k : ℝ)
      - ε₃ * α k * (X k : ℝ) / Real.log (X k : ℝ)
      - (δ / 4) * (α k * (X k : ℝ) / Real.log (X k : ℝ)) =
      (δ / 2) * α k * (X k : ℝ) / Real.log (X k : ℝ) := by
    dsimp [δ]; ring
  linarith

/-- For base 10, the restricted-digit prime density scale
`(9 / 10)^k * 10^k / log (10^k) = 9^k / (k * log 10)` diverges to `+infty`. -/
lemma tendsto_digitSet10_main_scale :
    Tendsto (fun k : ℕ =>
      ((9 : ℝ) / 10) ^ k * ((10 ^ k : ℕ) : ℝ) / Real.log ((10 ^ k : ℕ) : ℝ))
      atTop atTop := by
  have hlog10_pos : 0 < Real.log (10 : ℝ) := Real.log_pos (by norm_num)
  refine tendsto_atTop_atTop.mpr fun B => ?_
  set M : ℝ := max B 1 * Real.log (10 : ℝ)
  have hM_pos : 0 < M := mul_pos (lt_of_lt_of_le zero_lt_one (le_max_right B 1)) hlog10_pos
  have hzero : Tendsto (fun k : ℕ => (k : ℝ) / (2 : ℝ) ^ k) atTop (𝓝 0) := by
    simpa using tendsto_pow_const_div_const_pow_of_one_lt (1 : ℕ) (by norm_num : (1 : ℝ) < 2)
  have hev := (tendsto_order.1 hzero).2 (1 / M) (by positivity)
  rw [eventually_atTop] at hev
  obtain ⟨K, hK⟩ := hev
  refine ⟨max K 1, fun k hk => ?_⟩
  have hk1 : 1 ≤ k := le_trans (le_max_right K 1) hk
  have hkK : K ≤ k := le_trans (le_max_left K 1) hk
  have hnum : ((9 : ℝ) / 10) ^ k * ((10 ^ k : ℕ) : ℝ) = (9 : ℝ) ^ k := by
    push_cast
    rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero k (by norm_num))]
  have hden : Real.log ((10 ^ k : ℕ) : ℝ) = (k : ℝ) * Real.log (10 : ℝ) := by
    push_cast
    rw [Real.log_pow]
  rw [hnum, hden]
  have hpow_le : (2 : ℝ) ^ k ≤ (9 : ℝ) ^ k :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) k
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hden_pos : 0 < (k : ℝ) * Real.log (10 : ℝ) := mul_pos hk_pos hlog10_pos
  have hlt : (k : ℝ) / (2 : ℝ) ^ k < 1 / M := hK k hkK
  have hM_le : M ≤ (2 : ℝ) ^ k / (k : ℝ) := by
    have h1 : (k : ℝ) * M < (2 : ℝ) ^ k := by
      have h2 := (div_lt_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ k) hM_pos).mp hlt
      linarith
    exact (le_div_iff₀ hk_pos).mpr (by linarith)
  have hB_le : B ≤ (2 : ℝ) ^ k / ((k : ℝ) * Real.log (10 : ℝ)) := by
    rw [le_div_iff₀ hden_pos]
    have h1 : B * Real.log (10 : ℝ) ≤ M :=
      mul_le_mul_of_nonneg_right (le_max_left B 1) hlog10_pos.le
    have h2 : M * (k : ℝ) ≤ (2 : ℝ) ^ k := by
      have := (le_div_iff₀ hk_pos).mp hM_le; linarith
    nlinarith
  calc B ≤ (2 : ℝ) ^ k / ((k : ℝ) * Real.log (10 : ℝ)) := hB_le
    _ ≤ (9 : ℝ) ^ k / ((k : ℝ) * Real.log (10 : ℝ)) :=
      div_le_div_of_nonneg_right hpow_le hden_pos.le

/-- Specialized Harman Sieve Lower Bound for base-10 restricted-digit sets `digitSet10 a₀ k`
at scale `X = 10^k` and density `alpha_k = (9 / 10)^k`. -/
theorem harman_sieve_lower_bound_digitSet10
    {a₀ : ℕ} {c_drop ε₁ ε₂ ε₃ : ℝ}
    (C : ℕ → HarmanCutoffs)
    (hCX : ∀ᶠ k in atTop, (C k).X = 10 ^ k)
    (hdrop : ∀ᶠ k in atTop,
      harmanDroppedModelSum (C k) ≤ c_drop * ((10 ^ k : ℕ) : ℝ) / Real.log ((10 ^ k : ℕ) : ℝ))
    (hTypeI : ∀ᶠ k in atTop,
      |harmanTypeISum (C k)
          (fun n => indSet (digitSet10 a₀ k) n - ((9 : ℝ) / 10) ^ k * oneWeight n)| ≤
        ε₁ * ((9 : ℝ) / 10) ^ k * ((10 ^ k : ℕ) : ℝ) / Real.log ((10 ^ k : ℕ) : ℝ))
    (hTypeII : ∀ᶠ k in atTop,
      |harmanTypeIISum (C k)
          (fun n => indSet (digitSet10 a₀ k) n - ((9 : ℝ) / 10) ^ k * oneWeight n)| ≤
        ε₂ * ((9 : ℝ) / 10) ^ k * ((10 ^ k : ℕ) : ℝ) / Real.log ((10 ^ k : ℕ) : ℝ))
    (hBdry : ∀ᶠ k in atTop,
      |harmanBoundarySum (C k)
          (fun n => indSet (digitSet10 a₀ k) n - ((9 : ℝ) / 10) ^ k * oneWeight n)| ≤
        ε₃ * ((9 : ℝ) / 10) ^ k * ((10 ^ k : ℕ) : ℝ) / Real.log ((10 ^ k : ℕ) : ℝ))
    (hmargin : c_drop + ε₁ + ε₂ + ε₃ < 1) :
    ∀ᶠ k in atTop,
      ((1 - (c_drop + ε₁ + ε₂ + ε₃)) / 2) *
          ((9 : ℝ) ^ k / Real.log ((10 ^ k : ℕ) : ℝ)) ≤
        (((digitSet10 a₀ k).filter (fun p => p.Prime ∧ p < 10 ^ k)).card : ℝ) := by
  have hX_top : Tendsto (fun k : ℕ => 10 ^ k) atTop atTop :=
    tendsto_atTop_atTop.mpr fun B =>
      ⟨B, fun k hk => le_trans hk (le_trans Nat.lt_two_pow_self.le
        (Nat.pow_le_pow_left (by omega : 2 ≤ 10) k))⟩
  have hα_pos : ∀ᶠ k : ℕ in atTop, 0 < ((9 : ℝ) / 10) ^ k :=
    Eventually.of_forall fun k => by positivity
  have hres := harman_sieve_lower_bound (X := fun k => 10 ^ k) (A := fun k => digitSet10 a₀ k)
    (α := fun k => ((9 : ℝ) / 10) ^ k) (C := C)
    hX_top hCX hα_pos tendsto_digitSet10_main_scale hdrop hTypeI hTypeII hBdry hmargin
  filter_upwards [hres] with k hk
  have heq :
      ((1 - (c_drop + ε₁ + ε₂ + ε₃)) / 2) *
          ((9 : ℝ) / 10) ^ k * ((10 ^ k : ℕ) : ℝ) / Real.log ((10 ^ k : ℕ) : ℝ) =
        ((1 - (c_drop + ε₁ + ε₂ + ε₃)) / 2) *
          ((9 : ℝ) ^ k / Real.log ((10 ^ k : ℕ) : ℝ)) := by
    push_cast
    rw [div_pow]
    have hmul : ((9 : ℝ) ^ k / (10 : ℝ) ^ k) * (10 : ℝ) ^ k = (9 : ℝ) ^ k :=
      div_mul_cancel₀ _ (pow_ne_zero k (by norm_num))
    calc ((1 - (c_drop + ε₁ + ε₂ + ε₃)) / 2) *
            ((9 : ℝ) ^ k / (10 : ℝ) ^ k) * (10 : ℝ) ^ k / Real.log ((10 : ℝ) ^ k)
        = ((1 - (c_drop + ε₁ + ε₂ + ε₃)) / 2) *
            (((9 : ℝ) ^ k / (10 : ℝ) ^ k) * (10 : ℝ) ^ k) / Real.log ((10 : ℝ) ^ k) := by
          ring
      _ = ((1 - (c_drop + ε₁ + ε₂ + ε₃)) / 2) * (9 : ℝ) ^ k / Real.log ((10 : ℝ) ^ k) := by
          rw [hmul]
      _ = ((1 - (c_drop + ε₁ + ε₂ + ε₃)) / 2) *
            ((9 : ℝ) ^ k / Real.log ((10 : ℝ) ^ k)) := by ring
  linarith

end HarmanSieveMain

end Maynard2019PrimesMissingDecimalDigit
