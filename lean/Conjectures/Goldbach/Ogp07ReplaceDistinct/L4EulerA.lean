import Mathlib
import Conjectures.Goldbach.Mertens1874ThreePrimeTheorems
import Conjectures.Goldbach.Ogp07ReplaceDistinct.L1Interface
import Conjectures.Goldbach.Ogp07ReplaceDistinct.L4Base
import Conjectures.Goldbach.Ogp07ReplaceDistinct.L4Model

/-!
# PROB-L4 Module 3: Unconditional Rough Pretentious-Distance Bound (`L4Pretentious`)

Proves unconditionally from `HalaszMeanValueHyp` and `Mertens1874ThreePrimeTheorems`
(with zero GRH input and zero contour integration) that in the `¬ calSmall X f` branch
of `calModel X f g`, the canonical maximizer `(q, χ, t)` satisfies
`calDistRough X f q χ t ≤ 47 * Real.log (calY X)`:
1. `mertens_bounds` and `sum_inv_prime_rpow_tail_le` (Mertens 1st & 2nd wrappers plus
   exact telescoping tail bound for `∑_{p > X} p^(-(1 + 1/log X))`).
2. `abs_log_calA_sub_sum_le`: finite Euler product convergence for `calA X f q χ v`
   and real-only `log ‖1 - z‖` estimate linking `log (calA v)` to
   `∑_{4Y < p ≤ X} Re(f p * star (χ p) * p^(-iv)) / p` up to `O(1)`.
3. `nonsmall_calDist_le`: from `¬ calSmall X f`, divisor-smooth factoring, Dirichlet
   character expansion mod `d ≤ 2Y`, and `HalaszMeanValueHyp` at `T = Y^10`, proves
   `calDist X f q χ s ≤ 46 * Real.log (calY X)`.
4. `nonsmall_calDistRough_t_le`: from `calA s ≤ calA t` (`|s| ≤ Y^10 ≤ log X`), transfers
   the bound from `s` to `t`, yielding `calDistRough X f q χ t ≤ 47 * Real.log (calY X)`.
-/

namespace Conjectures.Goldbach.Ogp07.L4

open Finset
open Conjectures.Goldbach.Ogp07.Common
open scoped BigOperators Classical

noncomputable section

/-! ### Section 1: Mertens Wrappers and Prime-Power Tail -/

/-- Wrapper around `Mertens1874ThreePrimeTheoremsAux.main` using default `Nat.decidablePrime`. -/
lemma mertens_bounds :
    ∃ M C : ℝ, 0 < C ∧ ∀ N : ℕ, 3 ≤ N →
      |(∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)) - Real.log (N : ℝ)| ≤ C ∧
      |(∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) -
        (Real.log (Real.log (N : ℝ)) + M)| ≤ C / Real.log (N : ℝ) := by
  obtain ⟨M, _γ, C, hC, _htend, hMain⟩ :=
    Conjectures.Goldbach.Mertens1874ThreePrimeTheoremsAux.main (Classical.decPred Nat.Prime)
  refine ⟨M, C, hC, fun N hN => ?_⟩
  have h1 := (hMain N hN).1
  have h2 := (hMain N hN).2.1
  have hfilt : @Finset.filter ℕ Nat.Prime (Classical.decPred Nat.Prime) (Finset.Icc 2 N) =
      (Finset.Icc 2 N).filter Nat.Prime := by
    ext p; simp [Finset.mem_filter]
  rw [hfilt] at h1 h2
  exact ⟨h1, h2⟩

/-- Real discrete Abel summation identity on `Finset.Ioc A B`. -/
private lemma sum_Ioc_sub_mul_eq (S w : ℕ → ℝ) {A B : ℕ} (hAB : A < B) :
    ∑ n ∈ Finset.Ioc A B, (S n - S (n - 1)) * w n =
      S B * w B - S A * w (A + 1) +
        ∑ m ∈ Finset.Ico (A + 1) B, S m * (w m - w (m + 1)) := by
  have hid : ∀ k : ℕ,
      ∑ n ∈ Finset.Ioc A (A + 1 + k), (S n - S (n - 1)) * w n =
        S (A + 1 + k) * w (A + 1 + k) - S A * w (A + 1) +
          ∑ m ∈ Finset.Ico (A + 1) (A + 1 + k), S m * (w m - w (m + 1)) := by
    intro k
    induction k with
    | zero =>
      have h1 : Finset.Ioc A (A + 1) = {A + 1} := by
        ext x; simp only [Finset.mem_Ioc, Finset.mem_singleton]; omega
      simp only [h1, Finset.sum_singleton, Finset.Ico_self, Finset.sum_empty,
        Nat.add_sub_cancel]
      ring
    | succ k ih =>
      have hIoc : Finset.Ioc A (A + 1 + (k + 1)) =
          insert (A + 1 + (k + 1)) (Finset.Ioc A (A + 1 + k)) := by
        ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      have hnot1 : A + 1 + (k + 1) ∉ Finset.Ioc A (A + 1 + k) := by simp
      have hIco : Finset.Ico (A + 1) (A + 1 + (k + 1)) =
          insert (A + 1 + k) (Finset.Ico (A + 1) (A + 1 + k)) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hnot2 : A + 1 + k ∉ Finset.Ico (A + 1) (A + 1 + k) := by simp
      rw [hIoc, Finset.sum_insert hnot1, ih, hIco, Finset.sum_insert hnot2]
      have hsub : A + 1 + (k + 1) - 1 = A + 1 + k := by omega
      rw [hsub]
      ring
  have hBeq : B = A + 1 + (B - A - 1) := by omega
  have hmain := hid (B - A - 1)
  rw [← hBeq] at hmain
  exact hmain

/-- Exact telescoping bound on `∑_{X < p ≤ N} p^(-(1 + 1 / log X))` from Mertens 1st. -/
lemma sum_inv_prime_rpow_tail_le {C : ℝ} (hC : 0 < C)
    (hMert1 : ∀ N : ℕ, 3 ≤ N →
      |(∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)) - Real.log (N : ℝ)| ≤ C)
    {X N : ℕ} (hX : 3 ≤ X) (hXN : X ≤ N) :
    ∑ p ∈ (Finset.Ioc X N).filter Nat.Prime, (p : ℝ) ^ (-(1 + 1 / Real.log (X : ℝ))) ≤ 1 + 2 * C := by
  by_cases hEq : X = N
  · subst hEq; simp; linarith
  have hlt : X < N := lt_of_le_of_ne hXN hEq
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hlogX_gt1 : 1 < Real.log (X : ℝ) := by
    have h1 : Real.exp 1 < (X : ℝ) :=
      lt_of_lt_of_le (Real.exp_one_lt_d9.trans (by norm_num : (2.7182818286 : ℝ) < 3))
        (by exact_mod_cast hX)
    exact (Real.lt_log_iff_exp_lt hX_pos).mpr h1
  have hlogX_pos : 0 < Real.log (X : ℝ) := by linarith
  set α : ℝ := 1 / Real.log (X : ℝ)
  have hα_pos : 0 < α := by positivity
  let a : ℕ → ℝ := fun n => if n.Prime then Real.log (n : ℝ) / (n : ℝ) else 0
  let w : ℕ → ℝ := fun n => (n : ℝ) ^ (-α) / Real.log (n : ℝ)
  let T : ℕ → ℝ := fun m => ∑ p ∈ (Finset.Icc 2 m).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)
  let E : ℕ → ℝ := fun m => T m - Real.log (m : ℝ)
  have hE_bd : ∀ m, 3 ≤ m → |E m| ≤ C := fun m hm => hMert1 m hm
  have hT_step : ∀ n : ℕ, 2 ≤ n → a n = T n - T (n - 1) := by
    intro n hn
    dsimp only [T, a]
    have hIcc : Finset.Icc 2 n = insert n (Finset.Icc 2 (n - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : n ∉ Finset.Icc 2 (n - 1) := by simp; omega
    rw [hIcc, Finset.filter_insert]
    by_cases hp : n.Prime
    · simp only [hp, ↓reduceIte]
      have hnotf : n ∉ (Finset.Icc 2 (n - 1)).filter Nat.Prime := fun h => hnot (Finset.mem_filter.mp h).1
      rw [Finset.sum_insert hnotf]; ring
    · simp only [hp, ↓reduceIte]; ring
  have hsum_rew : ∑ p ∈ (Finset.Ioc X N).filter Nat.Prime, (p : ℝ) ^ (-(1 + α)) =
      ∑ n ∈ Finset.Ioc X N, a n * w n := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hnX : X < n := (Finset.mem_Ioc.mp hn).1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlogn_pos : 0 < Real.log (n : ℝ) :=
      lt_of_lt_of_le hlogX_pos (Real.log_le_log hX_pos (by exact_mod_cast hnX.le))
    dsimp only [a, w]
    by_cases hp : n.Prime
    · simp only [hp, ↓reduceIte]
      have hrew : (n : ℝ) ^ (-(1 + α)) = (1 / (n : ℝ)) * (n : ℝ) ^ (-α) := by
        rw [one_div, ← Real.rpow_neg_one, ← Real.rpow_add hn_pos]; congr 1; ring
      rw [hrew]; field_simp [hn_pos.ne', hlogn_pos.ne']
    · simp only [hp, ↓reduceIte, zero_mul]
  rw [hsum_rew]
  have hsplit : ∑ n ∈ Finset.Ioc X N, a n * w n =
      (∑ n ∈ Finset.Ioc X N, (Real.log (n : ℝ) - Real.log ((n - 1 : ℕ) : ℝ)) * w n) +
      (∑ n ∈ Finset.Ioc X N, (E n - E (n - 1)) * w n) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn2 : 2 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
    rw [hT_step n hn2]
    dsimp only [E]; ring
  rw [hsplit]
  -- Bound S₁ by exact telescoping of (n - 1)^(-α) - n^(-α)
  have hS1 : ∑ n ∈ Finset.Ioc X N, (Real.log (n : ℝ) - Real.log ((n - 1 : ℕ) : ℝ)) * w n ≤ 1 := by
    have hterm : ∀ n ∈ Finset.Ioc X N,
        (Real.log (n : ℝ) - Real.log ((n - 1 : ℕ) : ℝ)) * w n ≤
          ((n - 1 : ℕ) : ℝ) ^ (-α) - (n : ℝ) ^ (-α) := by
      intro n hn
      have hnX : X < n := (Finset.mem_Ioc.mp hn).1
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
      have hlogn_ge : Real.log (X : ℝ) ≤ Real.log (n : ℝ) :=
        Real.log_le_log hX_pos (by exact_mod_cast hnX.le)
      have hlog_diff_nn : 0 ≤ Real.log (n : ℝ) - Real.log ((n - 1 : ℕ) : ℝ) := by
        have hle_n : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
        have := Real.log_le_log hn1_pos hle_n
        linarith
      have hw_le : w n ≤ (n : ℝ) ^ (-α) / Real.log (X : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hlogX_pos hlogn_ge
      have hexp_ge : 1 + α * (Real.log (n : ℝ) - Real.log ((n - 1 : ℕ) : ℝ)) ≤
          Real.exp (α * (Real.log (n : ℝ) - Real.log ((n - 1 : ℕ) : ℝ))) := by
        linarith [Real.add_one_le_exp (α * (Real.log (n : ℝ) - Real.log ((n - 1 : ℕ) : ℝ)))]
      have hratio : (n : ℝ) ^ (-α) * Real.exp (α * (Real.log (n : ℝ) - Real.log ((n - 1 : ℕ) : ℝ))) =
          ((n - 1 : ℕ) : ℝ) ^ (-α) := by
        rw [Real.rpow_def_of_pos hn_pos, Real.rpow_def_of_pos hn1_pos, ← Real.exp_add]
        congr 1; ring
      have h1 : (Real.log (n : ℝ) - Real.log ((n - 1 : ℕ) : ℝ)) * w n ≤
          (Real.log (n : ℝ) - Real.log ((n - 1 : ℕ) : ℝ)) * ((n : ℝ) ^ (-α) / Real.log (X : ℝ)) :=
        mul_le_mul_of_nonneg_left hw_le hlog_diff_nn
      have h2 : (Real.log (n : ℝ) - Real.log ((n - 1 : ℕ) : ℝ)) * ((n : ℝ) ^ (-α) / Real.log (X : ℝ)) =
          (n : ℝ) ^ (-α) * (α * (Real.log (n : ℝ) - Real.log ((n - 1 : ℕ) : ℝ))) := by
        dsimp only [α]; ring
      have h3 : (n : ℝ) ^ (-α) * (α * (Real.log (n : ℝ) - Real.log ((n - 1 : ℕ) : ℝ))) ≤
          ((n - 1 : ℕ) : ℝ) ^ (-α) - (n : ℝ) ^ (-α) := by
        have hm := mul_le_mul_of_nonneg_left hexp_ge (by positivity : 0 ≤ (n : ℝ) ^ (-α))
        rw [mul_add, mul_one, hratio] at hm
        linarith
      linarith
    have htele : ∀ k : ℕ, ∑ n ∈ Finset.Ioc X (X + k),
        (((n - 1 : ℕ) : ℝ) ^ (-α) - (n : ℝ) ^ (-α)) = (X : ℝ) ^ (-α) - ((X + k : ℕ) : ℝ) ^ (-α) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have hIoc : Finset.Ioc X (X + (k + 1)) = insert (X + (k + 1)) (Finset.Ioc X (X + k)) := by
          ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
        have hnot : X + (k + 1) ∉ Finset.Ioc X (X + k) := by simp
        rw [hIoc, Finset.sum_insert hnot, ih]
        have hsub : X + (k + 1) - 1 = X + k := by omega
        rw [hsub]; ring
    have hNeq : N = X + (N - X) := by omega
    calc ∑ n ∈ Finset.Ioc X N, (Real.log (n : ℝ) - Real.log ((n - 1 : ℕ) : ℝ)) * w n
        ≤ ∑ n ∈ Finset.Ioc X N, (((n - 1 : ℕ) : ℝ) ^ (-α) - (n : ℝ) ^ (-α)) :=
          Finset.sum_le_sum hterm
      _ = (X : ℝ) ^ (-α) - (N : ℝ) ^ (-α) := by
          conv_lhs => rw [hNeq]
          rw [htele (N - X), ← hNeq]
      _ ≤ (X : ℝ) ^ (-α) := by
          have : 0 ≤ (N : ℝ) ^ (-α) := by positivity
          linarith
      _ ≤ 1 := by
          rw [Real.rpow_neg hX_pos.le]
          exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ X)) hα_pos.le)
  -- Bound S₂ by real Abel summation
  have hS2 : ∑ n ∈ Finset.Ioc X N, (E n - E (n - 1)) * w n ≤ 2 * C := by
    rw [sum_Ioc_sub_mul_eq E w hlt]
    have hw_nn : ∀ m, X ≤ m → 0 ≤ w m := fun m hm => by
      dsimp only [w]
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      have hlogm_pos : 0 < Real.log (m : ℝ) :=
        lt_of_lt_of_le hlogX_pos (Real.log_le_log hX_pos (by exact_mod_cast hm))
      positivity
    have hw_anti : ∀ m, X ≤ m → w (m + 1) ≤ w m := fun m hm => by
      dsimp only [w]
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hlogm_pos : 0 < Real.log (m : ℝ) :=
        lt_of_lt_of_le hlogX_pos (Real.log_le_log hX_pos (by exact_mod_cast hm))
      have h1 : ((m + 1 : ℕ) : ℝ) ^ (-α) ≤ (m : ℝ) ^ (-α) := by
        rw [Real.rpow_neg hm1_pos.le, Real.rpow_neg hm_pos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hm_pos _)
          (Real.rpow_le_rpow hm_pos.le (by exact_mod_cast Nat.le_succ m) hα_pos.le)
      have h2 : Real.log (m : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) :=
        Real.log_le_log hm_pos (by exact_mod_cast Nat.le_succ m)
      exact (div_le_div_of_nonneg_right h1 (by linarith)).trans
        (div_le_div_of_nonneg_left (by positivity) hlogm_pos h2)
    have hw_le1 : w (X + 1) ≤ 1 := by
      dsimp only [w]
      have hX1_pos : (0 : ℝ) < ((X + 1 : ℕ) : ℝ) := by positivity
      have h1 : ((X + 1 : ℕ) : ℝ) ^ (-α) ≤ 1 := by
        rw [Real.rpow_neg hX1_pos.le]
        exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ X + 1)) hα_pos.le)
      have h2 : 1 ≤ Real.log ((X + 1 : ℕ) : ℝ) :=
        hlogX_gt1.le.trans (Real.log_le_log hX_pos (by exact_mod_cast Nat.le_succ X))
      exact (div_le_one (by linarith)).mpr (h1.trans h2)
    have htele_w : ∑ m ∈ Finset.Ico (X + 1) N, (w m - w (m + 1)) = w (X + 1) - w N := by
      have hid : ∀ k : ℕ, ∑ m ∈ Finset.Ico (X + 1) (X + 1 + k), (w m - w (m + 1)) =
          w (X + 1) - w (X + 1 + k) := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          have hIco : Finset.Ico (X + 1) (X + 1 + (k + 1)) =
              insert (X + 1 + k) (Finset.Ico (X + 1) (X + 1 + k)) := by
            ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
          have hnot : X + 1 + k ∉ Finset.Ico (X + 1) (X + 1 + k) := by simp
          rw [hIco, Finset.sum_insert hnot, ih]
          have heq : X + 1 + (k + 1) = X + 1 + k + 1 := by omega
          rw [heq]; ring
      have hNeq : N = X + 1 + (N - (X + 1)) := by omega
      conv_lhs => rw [hNeq]
      rw [hid (N - (X + 1)), ← hNeq]
    have hb1 : E N * w N ≤ C * w N := by
      have hEN : E N ≤ C := (le_abs_self _).trans (hE_bd N (by omega))
      exact mul_le_mul_of_nonneg_right hEN (hw_nn N hXN)
    have hb2 : - (E X * w (X + 1)) ≤ C * w (X + 1) := by
      have hEX : -E X ≤ C := (neg_le_abs _).trans (hE_bd X hX)
      have := mul_le_mul_of_nonneg_right hEX (hw_nn (X + 1) (by omega))
      linarith
    have hb3 : ∑ m ∈ Finset.Ico (X + 1) N, E m * (w m - w (m + 1)) ≤
        C * (w (X + 1) - w N) := by
      calc ∑ m ∈ Finset.Ico (X + 1) N, E m * (w m - w (m + 1))
          ≤ ∑ m ∈ Finset.Ico (X + 1) N, C * (w m - w (m + 1)) := by
            refine Finset.sum_le_sum fun m hm => ?_
            have hmX : X ≤ m := by have := (Finset.mem_Ico.mp hm).1; omega
            have hdiff_nn : 0 ≤ w m - w (m + 1) := sub_nonneg.mpr (hw_anti m hmX)
            exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hE_bd m (by omega))) hdiff_nn
        _ = C * ∑ m ∈ Finset.Ico (X + 1) N, (w m - w (m + 1)) := (Finset.mul_sum _ _ _).symm
        _ = C * (w (X + 1) - w N) := by rw [htele_w]
    nlinarith [hw_le1, hC]
  linarith

/-! ### Section 2: Finite Euler Product and `log (calA v)` Estimate -/

/-- Rough pretentious distance `D_R(v)` restricted to primes `4 * calY X < p ≤ X`. -/
def calDistRough (X : ℕ) (f : ℕ → ℂ) (q : ℕ) (χ : DirichletCharacter ℂ q) (v : ℝ) : ℝ :=
  ∑ p ∈ (Finset.Icc 2 X).filter (fun p : ℕ => p.Prime ∧ 4 * calY X < (p : ℝ)),
    (1 - (f p * star (χ p) * Complex.exp (-Complex.I * v * Real.log (p : ℝ))).re) / (p : ℝ)

lemma calDistRough_le_calDist (X : ℕ) {f : ℕ → ℂ} (hf : IsBoundedMult f)
    (q : ℕ) (χ : DirichletCharacter ℂ q) (v : ℝ) :
    calDistRough X f q χ v ≤ calDist X f q χ v := by
  unfold calDistRough calDist
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun p hp _ => ?_
  · intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hI, hpr, _⟩
    exact Finset.mem_filter.mpr ⟨hI, hpr⟩
  · have hpr := (Finset.mem_filter.mp hp).2
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
    have hre_le : (f p * star (χ p) * Complex.exp (-Complex.I * v * Real.log (p : ℝ))).re ≤ 1 := by
      refine (Complex.re_le_norm _).trans ?_
      rw [norm_mul, norm_mul, norm_star]
      have hexp : ‖Complex.exp (-Complex.I * (v : ℂ) * Real.log (p : ℝ))‖ = 1 := by
        have hrew : -Complex.I * (v : ℂ) * Real.log (p : ℝ) =
            ((-(v * Real.log (p : ℝ)) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [hrew, Complex.norm_exp_ofReal_mul_I]
      rw [hexp, mul_one]
      exact (mul_le_mul (hf.1 p hpr.pos) (norm_dirichletChar_le_one χ p) (norm_nonneg _)
        zero_le_one).trans (by norm_num)
    exact div_nonneg (by linarith) hp_pos.le

/-- Summand inside `calA X f q χ v`. -/
private def calATerm (X : ℕ) (f : ℕ → ℂ) (q : ℕ) (χ : DirichletCharacter ℂ q) (v : ℝ) (n : ℕ) : ℂ :=
  if 0 < n ∧ calRough X n then
    (∏ p ∈ n.primeFactors, (f p * star (χ p)) ^ (n.factorization p)) *
      Complex.exp ((-1 - 1 / (Real.log (X : ℝ) : ℂ) - Complex.I * v) * Real.log (n : ℝ))
  else 0

/-- Prime Euler factor `z_p = f(p) * star(χ(p)) * p^(-σ - iv)` for `calA`. -/
private def calAZ (X : ℕ) (f : ℕ → ℂ) (q : ℕ) (χ : DirichletCharacter ℂ q) (v : ℝ) (p : ℕ) : ℂ :=
  f p * star (χ p) *
    Complex.exp ((-1 - 1 / (Real.log (X : ℝ) : ℂ) - Complex.I * v) * Real.log (p : ℝ))

private lemma calATerm_eq_prod_calAZ (X : ℕ) (f : ℕ → ℂ) (q : ℕ) (χ : DirichletCharacter ℂ q) (v : ℝ)
    {n : ℕ} (hn : 0 < n) (hr : calRough X n) :
    calATerm X f q χ v n = ∏ p ∈ n.primeFactors, (calAZ X f q χ v p) ^ (n.factorization p) := by
  unfold calATerm calAZ
  simp only [hn, hr, and_self, ↓reduceIte]
  have hprod_nat := Nat.prod_factorization_pow_eq_self hn.ne'
  rw [Finsupp.prod, Nat.support_factorization] at hprod_nat
  have hprod_R : (n : ℝ) = ∏ p ∈ n.primeFactors, (p : ℝ) ^ (n.factorization p) := by
    have := congrArg (Nat.cast (R := ℝ)) hprod_nat
    simpa [Nat.cast_prod, Nat.cast_pow] using this.symm
  have hlog : Real.log (n : ℝ) =
      ∑ p ∈ n.primeFactors, ((n.factorization p : ℕ) : ℝ) * Real.log (p : ℝ) := by
    rw [hprod_R, Real.log_prod]
    · refine Finset.sum_congr rfl fun p _ => Real.log_pow (p : ℝ) (n.factorization p)
    · intro p hp
      exact pow_ne_zero _ (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero)
  have hexp : Complex.exp ((-1 - 1 / (Real.log (X : ℝ) : ℂ) - Complex.I * v) * Real.log (n : ℝ)) =
      ∏ p ∈ n.primeFactors,
        (Complex.exp ((-1 - 1 / (Real.log (X : ℝ) : ℂ) - Complex.I * v) * Real.log (p : ℝ))) ^
          (n.factorization p) := by
    rw [hlog, Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  rw [hexp, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p _ =>
    (mul_pow (f p * star (χ (p : ZMod q)))
      (Complex.exp ((-1 - 1 / (Real.log (X : ℝ) : ℂ) - Complex.I * (v : ℂ)) * Real.log (p : ℝ)))
      (n.factorization p)).symm

private lemma norm_calAZ_le (X : ℕ) {f : ℕ → ℂ} (hf : IsBoundedMult f)
    (q : ℕ) (χ : DirichletCharacter ℂ q) (v : ℝ) {p : ℕ} (hp : p.Prime) :
    ‖calAZ X f q χ v p‖ ≤ (p : ℝ) ^ (-(1 + 1 / Real.log (X : ℝ))) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  unfold calAZ
  rw [norm_mul, norm_mul, norm_star, Complex.norm_exp]
  have harg : ((-1 - 1 / (Real.log (X : ℝ) : ℂ) - Complex.I * (v : ℂ)) * (Real.log (p : ℝ) : ℂ)) =
      (((-(1 + 1 / Real.log (X : ℝ)) * Real.log (p : ℝ) : ℝ) : ℂ)) +
      (((-(v * Real.log (p : ℝ)) : ℝ) : ℂ)) * Complex.I := by
    push_cast; ring
  have hre : ((-1 - 1 / (Real.log (X : ℝ) : ℂ) - Complex.I * (v : ℂ)) * (Real.log (p : ℝ) : ℂ)).re =
      -(1 + 1 / Real.log (X : ℝ)) * Real.log (p : ℝ) := by
    rw [harg, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re,
      Complex.ofReal_im, Complex.I_im]; ring
  rw [hre, show -(1 + 1 / Real.log (X : ℝ)) * Real.log (p : ℝ) =
      Real.log (p : ℝ) * (-(1 + 1 / Real.log (X : ℝ))) by ring, ← Real.rpow_def_of_pos hp_pos]
  have h1 : ‖f p‖ * ‖χ (p : ZMod q)‖ ≤ 1 :=
    (mul_le_mul (hf.1 p hp.pos) (norm_dirichletChar_le_one χ p) (norm_nonneg _) zero_le_one).trans
      (by norm_num)
  calc ‖f p‖ * ‖χ (p : ZMod q)‖ * (p : ℝ) ^ (-(1 + 1 / Real.log (X : ℝ)))
      ≤ 1 * (p : ℝ) ^ (-(1 + 1 / Real.log (X : ℝ))) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = (p : ℝ) ^ (-(1 + 1 / Real.log (X : ℝ))) := one_mul _

private lemma norm_calATerm_le (X : ℕ) {f : ℕ → ℂ} (hf : IsBoundedMult f)
    (q : ℕ) (χ : DirichletCharacter ℂ q) (v : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    ‖calATerm X f q χ v n‖ ≤ (n : ℝ) ^ (-(1 + 1 / Real.log (X : ℝ))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  unfold calATerm
  by_cases hcond : 0 < n ∧ calRough X n
  · simp only [hcond.1, hcond.2, and_self, ↓reduceIte, norm_mul, Complex.norm_exp]
    have hprod_le : ‖∏ p ∈ n.primeFactors, (f p * star (χ p)) ^ (n.factorization p)‖ ≤ 1 := by
      rw [norm_prod]
      have hgen : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) →
          ∏ p ∈ S, ‖(f p * star (χ p)) ^ (n.factorization p)‖ ≤ 1 := by
        intro S
        induction S using Finset.induction_on with
        | empty => intro _; simp
        | @insert p s hps ih =>
          intro hS
          rw [Finset.prod_insert hps]
          have hp := hS p (Finset.mem_insert_self p s)
          have hp_le : ‖(f p * star (χ p)) ^ (n.factorization p)‖ ≤ 1 := by
            rw [norm_pow, norm_mul, norm_star]
            have h1 : ‖f p‖ * ‖χ (p : ZMod q)‖ ≤ 1 :=
              (mul_le_mul (hf.1 p hp.pos) (norm_dirichletChar_le_one χ p) (norm_nonneg _)
                zero_le_one).trans (by norm_num)
            exact pow_le_one₀ (by positivity) h1
          have hs_nn : 0 ≤ ∏ x ∈ s, ‖(f x * star (χ x)) ^ (n.factorization x)‖ :=
            Finset.prod_nonneg fun _ _ => norm_nonneg _
          exact (mul_le_mul hp_le (ih fun x hx => hS x (Finset.mem_insert_of_mem hx))
            hs_nn zero_le_one).trans (by norm_num)
      exact hgen n.primeFactors fun p hp => Nat.prime_of_mem_primeFactors hp
    have harg : ((-1 - 1 / (Real.log (X : ℝ) : ℂ) - Complex.I * (v : ℂ)) * (Real.log (n : ℝ) : ℂ)) =
        (((Real.log (n : ℝ) * (-(1 + 1 / Real.log (X : ℝ))) : ℝ) : ℂ)) +
        (((-(v * Real.log (n : ℝ)) : ℝ) : ℂ)) * Complex.I := by
      push_cast; ring
    have hre : ((-1 - 1 / (Real.log (X : ℝ) : ℂ) - Complex.I * (v : ℂ)) * (Real.log (n : ℝ) : ℂ)).re =
        Real.log (n : ℝ) * (-(1 + 1 / Real.log (X : ℝ))) := by
      rw [harg, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re,
        Complex.ofReal_im, Complex.I_im]; ring
    rw [hre, ← Real.rpow_def_of_pos hn_pos]
    exact (mul_le_mul_of_nonneg_right hprod_le (by positivity)).trans (by rw [one_mul])
  · simp only [hcond, ↓reduceIte, norm_zero]
    positivity

private lemma calATerm_mul_of_coprime (X : ℕ) (f : ℕ → ℂ) (q : ℕ) (χ : DirichletCharacter ℂ q)
    (v : ℝ) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hcop : Nat.Coprime a b)
    (hra : calRough X a) (hrb : calRough X b) :
    calATerm X f q χ v (a * b) = calATerm X f q χ v a * calATerm X f q χ v b := by
  have hrab : calRough X (a * b) := by
    intro p hp
    rw [Nat.primeFactors_mul ha.ne' hb.ne', Finset.mem_union] at hp
    exact hp.elim (hra p) (hrb p)
  rw [calATerm_eq_prod_calAZ X f q χ v (Nat.mul_pos ha hb) hrab,
    calATerm_eq_prod_calAZ X f q χ v ha hra,
    calATerm_eq_prod_calAZ X f q χ v hb hrb]
  have hdisj : Disjoint a.primeFactors b.primeFactors := by
    rw [Finset.disjoint_left]
    intro p hpa hpb
    have hpr := Nat.prime_of_mem_primeFactors hpa
    have hd : p ∣ Nat.gcd a b :=
      Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hpa) (Nat.dvd_of_mem_primeFactors hpb)
    rw [hcop.gcd_eq_one] at hd
    exact hpr.ne_one (Nat.dvd_one.mp hd)
  rw [Nat.primeFactors_mul ha.ne' hb.ne', Finset.prod_union hdisj]
  congr 1
  · refine Finset.prod_congr rfl fun p hp => ?_
    rw [Nat.factorization_mul ha.ne' hb.ne', Finsupp.add_apply]
    have hnot : p ∉ b.primeFactors := Finset.disjoint_left.mp hdisj hp
    have hb0 : b.factorization p = 0 := by
      by_contra hne
      exact hnot (Nat.support_factorization b ▸ Finsupp.mem_support_iff.mpr hne)
    rw [hb0, add_zero]
  · refine Finset.prod_congr rfl fun p hp => ?_
    rw [Nat.factorization_mul ha.ne' hb.ne', Finsupp.add_apply]
    have hnot : p ∉ a.primeFactors := Finset.disjoint_right.mp hdisj hp
    have ha0 : a.factorization p = 0 := by
      by_contra hne
      exact hnot (Nat.support_factorization a ▸ Finsupp.mem_support_iff.mpr hne)
    rw [ha0, zero_add]

/-- Finite truncated Euler product identity over any finite set `P` of `4Y`-rough primes. -/
private lemma exists_euler_finset (X : ℕ) (f : ℕ → ℂ) (q : ℕ) (χ : DirichletCharacter ℂ q) (v : ℝ)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ 4 * calY X < (p : ℝ)) (K : ℕ) :
    ∃ T : Finset ℕ,
      (∀ n ∈ T, 0 < n ∧ calRough X n ∧ (∀ p ∈ n.primeFactors, p ∈ P)) ∧
      (∀ n : ℕ, 0 < n → (∀ p ∈ n.primeFactors, p ∈ P) → (∀ p ∈ P, n.factorization p ≤ K) → n ∈ T) ∧
      ∏ p ∈ P, (∑ e ∈ Finset.range (K + 1), (calAZ X f q χ v p) ^ e) =
        ∑ n ∈ T, calATerm X f q χ v n := by
  induction P using Finset.induction_on with
  | empty =>
    refine ⟨{1}, ?_, ?_, ?_⟩
    · intro n hn
      rw [Finset.mem_singleton] at hn; subst hn
      exact ⟨by omega, fun p hp => by simp at hp, fun p hp => by simp at hp⟩
    · intro n hn hpf _
      rw [Finset.mem_singleton]
      by_contra hne
      have hpr := Nat.minFac_prime hne
      have hmem : n.minFac ∈ n.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hpr, Nat.minFac_dvd n, hn.ne'⟩
      exact Finset.notMem_empty _ (hpf _ hmem)
    · simp only [Finset.prod_empty, Finset.sum_singleton]
      rw [calATerm_eq_prod_calAZ X f q χ v (by omega) (fun p hp => by simp at hp)]
      simp
  | @insert p₀ S hp0S ih =>
    have hp0 : p₀.Prime ∧ 4 * calY X < (p₀ : ℝ) := hP p₀ (Finset.mem_insert_self p₀ S)
    obtain ⟨T', hT'_mem, hT'_cov, hT'_eq⟩ := ih fun p hp => hP p (Finset.mem_insert_of_mem hp)
    let ψ : ℕ × ℕ → ℕ := fun pair => p₀ ^ pair.1 * pair.2
    let T : Finset ℕ := ((Finset.range (K + 1)) ×ˢ T').image ψ
    have hψ_inj : Set.InjOn ψ (((Finset.range (K + 1)) ×ˢ T' : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
      intro x hx y hy hxy
      have hx' := Finset.mem_product.mp hx
      have hy' := Finset.mem_product.mp hy
      have hmx := hT'_mem x.2 hx'.2
      have hmy := hT'_mem y.2 hy'.2
      have hcop_x : Nat.Coprime (p₀ ^ x.1) x.2 := by
        refine Nat.Coprime.pow_left x.1 (hp0.1.coprime_iff_not_dvd.mpr fun hdvd => ?_)
        exact hp0S (hmx.2.2 p₀ (Nat.mem_primeFactors.mpr ⟨hp0.1, hdvd, hmx.1.ne'⟩))
      have hcop_y : Nat.Coprime (p₀ ^ y.1) y.2 := by
        refine Nat.Coprime.pow_left y.1 (hp0.1.coprime_iff_not_dvd.mpr fun hdvd => ?_)
        exact hp0S (hmy.2.2 p₀ (Nat.mem_primeFactors.mpr ⟨hp0.1, hdvd, hmy.1.ne'⟩))
      have hfx : (p₀ ^ x.1 * x.2).factorization p₀ = x.1 := by
        rw [Nat.factorization_mul (pow_ne_zero _ hp0.1.ne_zero) hmx.1.ne', Finsupp.add_apply,
          hp0.1.factorization_pow, Finsupp.single_eq_same]
        have hx0 : x.2.factorization p₀ = 0 := by
          by_contra hne
          exact hp0S (hmx.2.2 p₀ (Nat.support_factorization x.2 ▸ Finsupp.mem_support_iff.mpr hne))
        omega
      have hfy : (p₀ ^ y.1 * y.2).factorization p₀ = y.1 := by
        rw [Nat.factorization_mul (pow_ne_zero _ hp0.1.ne_zero) hmy.1.ne', Finsupp.add_apply,
          hp0.1.factorization_pow, Finsupp.single_eq_same]
        have hy0 : y.2.factorization p₀ = 0 := by
          by_contra hne
          exact hp0S (hmy.2.2 p₀ (Nat.support_factorization y.2 ▸ Finsupp.mem_support_iff.mpr hne))
        omega
      have hfst : x.1 = y.1 := by
        have := congrArg (fun n => n.factorization p₀) hxy
        dsimp only [ψ] at this
        rw [hfx, hfy] at this; exact this
      have hsnd : x.2 = y.2 := by
        dsimp only [ψ] at hxy
        rw [hfst] at hxy
        exact Nat.eq_of_mul_eq_mul_left (pow_pos hp0.1.pos y.1) hxy
      exact Prod.ext hfst hsnd
    refine ⟨T, ?_, ?_, ?_⟩
    · intro n hn
      rcases Finset.mem_image.mp hn with ⟨⟨e, m⟩, hpair, rfl⟩
      rcases Finset.mem_product.mp hpair with ⟨_, hm⟩
      have hm_spec := hT'_mem m hm
      have hpos : 0 < p₀ ^ e * m := Nat.mul_pos (pow_pos hp0.1.pos e) hm_spec.1
      have hpf : ∀ p ∈ (p₀ ^ e * m).primeFactors, p ∈ insert p₀ S := by
        intro p hp
        rw [Nat.primeFactors_mul (pow_ne_zero _ hp0.1.ne_zero) hm_spec.1.ne', Finset.mem_union] at hp
        rcases hp with h1 | h2
        · have hpr := Nat.prime_of_mem_primeFactors h1
          have hdvd := hpr.dvd_of_dvd_pow (Nat.dvd_of_mem_primeFactors h1)
          have heq : p = p₀ := (hp0.1.eq_one_or_self_of_dvd p hdvd).resolve_left hpr.ne_one
          rw [heq]; exact Finset.mem_insert_self p₀ S
        · exact Finset.mem_insert_of_mem (hm_spec.2.2 p h2)
      refine ⟨hpos, fun p hp => (hP p (hpf p hp)).2, hpf⟩
    · intro n hn hpf hfac
      set e := n.factorization p₀
      have heK : e ≤ K := hfac p₀ (Finset.mem_insert_self p₀ S)
      have hpdvd : p₀ ^ e ∣ n := Nat.ordProj_dvd n p₀
      set m := n / p₀ ^ e
      have hmul : p₀ ^ e * m = n := Nat.mul_div_cancel' hpdvd
      have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd hn hpdvd) (pow_pos hp0.1.pos e)
      have hm_pf : ∀ p ∈ m.primeFactors, p ∈ S := by
        intro p hp
        have hpr := Nat.prime_of_mem_primeFactors hp
        have hpm := Nat.dvd_of_mem_primeFactors hp
        have hpn : p ∈ n.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hpr, hpm.trans (Nat.div_dvd_of_dvd hpdvd), hn.ne'⟩
        rcases Finset.mem_insert.mp (hpf p hpn) with hpeq | hpS
        · exfalso
          rw [hpeq] at hpm
          exact Nat.not_dvd_ordCompl hp0.1 hn.ne' hpm
        · exact hpS
      have hm_fac : ∀ p ∈ S, m.factorization p ≤ K := by
        intro p hp
        have hmdvd : m ∣ n := ⟨p₀ ^ e, by rw [mul_comm, hmul]⟩
        exact ((Nat.factorization_le_iff_dvd hm_pos.ne' hn.ne').mpr hmdvd p).trans
          (hfac p (Finset.mem_insert_of_mem hp))
      have hm_mem : m ∈ T' := hT'_cov m hm_pos hm_pf hm_fac
      exact Finset.mem_image.mpr ⟨(e, m), Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le heK), hm_mem⟩, hmul⟩
    · rw [Finset.prod_insert hp0S, hT'_eq]
      dsimp only [T]
      rw [Finset.sum_image (f := calATerm X f q χ v) hψ_inj, Finset.sum_product]
      have hterm : ∀ e ∈ Finset.range (K + 1), ∀ m ∈ T',
          calATerm X f q χ v (ψ (e, m)) = (calAZ X f q χ v p₀) ^ e * calATerm X f q χ v m := by
        intro e _ m hm
        have hm_spec := hT'_mem m hm
        have hcop : Nat.Coprime (p₀ ^ e) m :=
          Nat.Coprime.pow_left e (hp0.1.coprime_iff_not_dvd.mpr fun hdvd =>
            hp0S (hm_spec.2.2 p₀ (Nat.mem_primeFactors.mpr ⟨hp0.1, hdvd, hm_spec.1.ne'⟩)))
        have hrp : calRough X (p₀ ^ e) := by
          intro p hp
          have hpr := Nat.prime_of_mem_primeFactors hp
          have hdvd := hpr.dvd_of_dvd_pow (Nat.dvd_of_mem_primeFactors hp)
          have heq : p = p₀ := (hp0.1.eq_one_or_self_of_dvd p hdvd).resolve_left hpr.ne_one
          rw [heq]; exact hp0.2
        dsimp only [ψ]
        rw [calATerm_mul_of_coprime X f q χ v (pow_pos hp0.1.pos e) hm_spec.1 hcop hrp hm_spec.2.1]
        congr 1
        rw [calATerm_eq_prod_calAZ X f q χ v (pow_pos hp0.1.pos e) hrp]
        cases e with
        | zero => simp
        | succ k =>
          rw [Nat.primeFactors_pow p₀ (Nat.succ_ne_zero k), hp0.1.primeFactors,
            Finset.prod_singleton, hp0.1.factorization_pow, Finsupp.single_eq_same]
      have hconv : ∑ e ∈ Finset.range (K + 1), ∑ m ∈ T', calATerm X f q χ v (ψ (e, m)) =
          ∑ e ∈ Finset.range (K + 1), ∑ m ∈ T', (calAZ X f q χ v p₀) ^ e * calATerm X f q χ v m :=
        Finset.sum_congr rfl fun e he => Finset.sum_congr rfl fun m hm => hterm e he m hm
      rw [hconv, ← Finset.sum_mul_sum]

/-- Elementary real logarithm estimate: `w ≤ -log(1 - w) ≤ w + 2 * w^2` for `|w| ≤ 1/2`. -/
private lemma neg_log_one_sub_bounds {w : ℝ} (hw : |w| ≤ 1 / 2) :
    w ≤ -Real.log (1 - w) ∧ -Real.log (1 - w) ≤ w + 2 * w ^ 2 := by
  have hw_le : w ≤ 1 / 2 := (le_abs_self w).trans hw
  have h1mw_ge : (1 / 2 : ℝ) ≤ 1 - w := by linarith
  have h1mw_pos : 0 < 1 - w := by linarith
  constructor
  · have h1 := Real.log_le_sub_one_of_pos h1mw_pos
    linarith
  · have hinv : -Real.log (1 - w) = Real.log ((1 - w)⁻¹) := (Real.log_inv (1 - w)).symm
    rw [hinv]
    have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr h1mw_pos)
    have hrew : (1 - w)⁻¹ - 1 = w + w ^ 2 / (1 - w) := by
      field_simp [h1mw_pos.ne']; ring
    have h2 : w ^ 2 / (1 - w) ≤ 2 * w ^ 2 := by
      rw [div_le_iff₀ h1mw_pos]
      nlinarith [sq_nonneg w]
    linarith

/-- Product perturbation bound: if `‖u i‖ ≤ r` on `S`, then `‖∏ (1 - u i) - 1‖ ≤ (1 + r)^#S - 1`. -/
private lemma norm_prod_one_sub_sub_one_le {ι : Type*} (S : Finset ι) (u : ι → ℂ) {r : ℝ}
    (hr : 0 ≤ r) (hu : ∀ i ∈ S, ‖u i‖ ≤ r) :
    ‖(∏ i ∈ S, (1 - u i)) - 1‖ ≤ (1 + r) ^ S.card - 1 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.prod_insert has, Finset.card_insert_of_notMem has, pow_succ]
    have ha := hu a (Finset.mem_insert_self a s)
    have ihs := ih fun i hi => hu i (Finset.mem_insert_of_mem hi)
    have hprod_le : ‖∏ i ∈ s, (1 - u i)‖ ≤ (1 + r) ^ s.card := by
      have h1 : ‖∏ i ∈ s, (1 - u i)‖ = ‖((∏ i ∈ s, (1 - u i)) - 1) + 1‖ := by ring_nf
      rw [h1]
      calc ‖((∏ i ∈ s, (1 - u i)) - 1) + 1‖
          ≤ ‖(∏ i ∈ s, (1 - u i)) - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
        _ ≤ ((1 + r) ^ s.card - 1) + 1 := by rw [norm_one]; linarith
        _ = (1 + r) ^ s.card := by ring
    have hrew : (1 - u a) * (∏ i ∈ s, (1 - u i)) - 1 =
        ((∏ i ∈ s, (1 - u i)) - 1) - u a * (∏ i ∈ s, (1 - u i)) := by ring
    rw [hrew]
    calc ‖((∏ i ∈ s, (1 - u i)) - 1) - u a * (∏ i ∈ s, (1 - u i))‖
        ≤ ‖(∏ i ∈ s, (1 - u i)) - 1‖ + ‖u a * (∏ i ∈ s, (1 - u i))‖ := norm_sub_le _ _
      _ = ‖(∏ i ∈ s, (1 - u i)) - 1‖ + ‖u a‖ * ‖∏ i ∈ s, (1 - u i)‖ := by rw [norm_mul]
      _ ≤ ((1 + r) ^ s.card - 1) + r * (1 + r) ^ s.card := by
          gcongr
      _ = (1 + r) ^ s.card * (1 + r) - 1 := by ring

/-- Key Euler-product log approximation for `calA X f q χ v` (`0 < calA` and `|log calA - S_X| ≤ C`). -/
lemma abs_log_calA_sub_sum_le {C_mert : ℝ} (hCm : 0 < C_mert)
    (hMert1 : ∀ N : ℕ, 3 ≤ N →
      |(∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)) - Real.log (N : ℝ)| ≤ C_mert)
    {X : ℕ} (hX : 16 ≤ X) (hY4 : 4 ≤ calY X)
    {f : ℕ → ℂ} (hf : IsBoundedMult f)
    (q : ℕ) (χ : DirichletCharacter ℂ q) (v : ℝ) :
    0 < calA X f q χ v ∧
    |Real.log (calA X f q χ v) -
      ∑ p ∈ (Finset.Icc 2 X).filter (fun p : ℕ => p.Prime ∧ 4 * calY X < (p : ℝ)),
        (f p * star (χ p) * Complex.exp (-Complex.I * v * Real.log (p : ℝ))).re / (p : ℝ)| ≤
      9 + 3 * C_mert := by
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hlogX_gt1 : 1 < Real.log (X : ℝ) := by
    have h1 : Real.exp 1 < (X : ℝ) :=
      lt_of_lt_of_le (Real.exp_one_lt_d9.trans (by norm_num : (2.7182818286 : ℝ) < 16))
        (by exact_mod_cast hX)
    exact (Real.lt_log_iff_exp_lt hX_pos).mpr h1
  have hlogX_pos : 0 < Real.log (X : ℝ) := by linarith
  set σ : ℝ := 1 + 1 / Real.log (X : ℝ)
  have hσ_gt1 : 1 < σ := by dsimp only [σ]; linarith [div_pos zero_lt_one hlogX_pos]
  let a : ℕ → ℂ := calATerm X f q χ v
  let z : ℕ → ℂ := calAZ X f q χ v
  have hSummNorm : Summable (fun n : ℕ => ‖a n‖) := by
    have hrpow : Summable (fun n : ℕ => ((n : ℝ) ^ σ)⁻¹) := Real.summable_nat_rpow_inv.mpr hσ_gt1
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hrpow
    cases n with
    | zero => simp [a, calATerm]; exact Real.rpow_nonneg le_rfl σ
    | succ k =>
      have h1 := norm_calATerm_le X hf q χ v (Nat.succ_pos k)
      rwa [Real.rpow_neg (by positivity)] at h1
  have hSumm : Summable a := Summable.of_norm hSummNorm
  let P : ℕ → Finset ℕ := fun N =>
    (Finset.Icc 2 N).filter (fun p : ℕ => p.Prime ∧ 4 * calY X < (p : ℝ))
  have hP_spec : ∀ N, ∀ p ∈ P N, p.Prime ∧ 4 * calY X < (p : ℝ) := fun N p hp =>
    (Finset.mem_filter.mp hp).2
  have hz_small : ∀ N, ∀ p ∈ P N, ‖z p‖ ≤ 1 / 16 := by
    intro N p hp
    have hps := hP_spec N p hp
    have h16p : (16 : ℝ) ≤ (p : ℝ) := by linarith
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
    calc ‖z p‖ ≤ (p : ℝ) ^ (-σ) := norm_calAZ_le X hf q χ v hps.1
      _ ≤ (p : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ = (p : ℝ)⁻¹ := Real.rpow_neg_one _
      _ ≤ (16 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h16p
      _ = 1 / 16 := by norm_num
  -- Convergence of ∏_{p ∈ P N} (1 - z p)⁻¹ to ∑' n, a n
  have htend_trunc : Filter.Tendsto
      (fun N => ∏ p ∈ P N, (∑ e ∈ Finset.range (N + 1), (z p) ^ e))
      Filter.atTop (nhds (∑' n, a n)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have htsum_tend : Filter.Tendsto (fun N => ∑ n ∈ Finset.range (N + 1), ‖a n‖)
        Filter.atTop (nhds (∑' n, ‖a n‖)) :=
      (hSummNorm.hasSum.tendsto_sum_nat).comp (Filter.tendsto_add_atTop_nat 1)
    rw [Metric.tendsto_atTop] at htsum_tend
    obtain ⟨N₀, hN₀⟩ := htsum_tend ε hε
    refine ⟨N₀, fun N hN => ?_⟩
    obtain ⟨T, hT_mem, hT_cov, hT_eq⟩ := exists_euler_finset X f q χ v (P N) (hP_spec N) N
    rw [dist_eq_norm, hT_eq]
    have hdiff : (∑ n ∈ T, a n) - (∑' n, a n) = -∑' n : ℕ, if n ∈ T then 0 else a n := by
      have hsplit_sum := hSumm.sum_add_tsum_compl (s := T)
      have hcompl : (∑' x : ↑((T : Set ℕ)ᶜ), a x) = ∑' n : ℕ, if n ∈ T then 0 else a n := by
        rw [← tsum_subtype_eq_of_support_subset (s := (T : Set ℕ)ᶜ)
          (f := fun n => if n ∈ T then 0 else a n)]
        · refine tsum_congr fun x => ?_
          have hx : x.1 ∉ T := x.2
          simp [hx]
        · intro n hn; simp only [Function.mem_support, ne_eq] at hn
          by_contra hmem
          have hnin : n ∈ T := by simpa using hmem
          exact hn (by simp [hnin])
      rw [← hsplit_sum, hcompl]; ring
    rw [hdiff, norm_neg]
    have hSumm_compl : Summable (fun n : ℕ => if n ∈ T then (0 : ℝ) else ‖a n‖) :=
      Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity)
        (fun n => by split_ifs <;> simp [norm_nonneg]) hSummNorm
    have hnorm_le : ‖∑' n : ℕ, if n ∈ T then 0 else a n‖ ≤
        ∑' n : ℕ, if n ∈ T then (0 : ℝ) else ‖a n‖ := by
      have hfn_eq : (fun n : ℕ => ‖if n ∈ T then (0 : ℂ) else a n‖) =
          (fun n : ℕ => if n ∈ T then (0 : ℝ) else ‖a n‖) := by
        ext n; by_cases h : n ∈ T <;> simp [h]
      have h1 := norm_tsum_le_tsum_norm (hfn_eq.symm ▸ hSumm_compl)
      rwa [hfn_eq] at h1
    have htail_le : (∑' n : ℕ, if n ∈ T then (0 : ℝ) else ‖a n‖) ≤
        (∑' n, ‖a n‖) - ∑ n ∈ Finset.range (N + 1), ‖a n‖ := by
      have h1 := hSummNorm.sum_add_tsum_compl (s := Finset.range (N + 1))
      have h2 : (∑' x : ↑((Finset.range (N + 1) : Set ℕ)ᶜ), ‖a x‖) =
          ∑' n : ℕ, if n < N + 1 then (0 : ℝ) else ‖a n‖ := by
        rw [← tsum_subtype_eq_of_support_subset (s := ((Finset.range (N + 1) : Set ℕ)ᶜ))
          (f := fun n => if n < N + 1 then (0 : ℝ) else ‖a n‖)]
        · refine tsum_congr fun x => ?_
          have hx : ¬ x.1 < N + 1 := by simpa [Finset.mem_range] using x.2
          simp [hx]
        · intro n hn; simp only [Function.mem_support, ne_eq] at hn
          by_contra hmem
          have hlt : n < N + 1 := by simpa [Finset.mem_range] using hmem
          exact hn (by simp [hlt])
      have hrem : (∑' n : ℕ, if n < N + 1 then (0 : ℝ) else ‖a n‖) =
          (∑' n, ‖a n‖) - ∑ n ∈ Finset.range (N + 1), ‖a n‖ := by linarith
      have hSumm_tail : Summable (fun n : ℕ => if n < N + 1 then (0 : ℝ) else ‖a n‖) :=
        Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity)
          (fun n => by split_ifs <;> simp [norm_nonneg]) hSummNorm
      have hle_pt : ∀ n : ℕ, (if n ∈ T then (0 : ℝ) else ‖a n‖) ≤
          (if n < N + 1 then (0 : ℝ) else ‖a n‖) := by
        intro n
        by_cases hlt : n < N + 1
        · simp only [hlt, ↓reduceIte]
          by_cases hcond : 0 < n ∧ calRough X n
          · have hnT : n ∈ T := by
              refine hT_cov n hcond.1 (fun p hp => ?_) (fun p _ => ?_)
              · have hpr := Nat.prime_of_mem_primeFactors hp
                have hple : p ≤ n := Nat.le_of_dvd hcond.1 (Nat.dvd_of_mem_primeFactors hp)
                exact Finset.mem_filter.mpr
                  ⟨Finset.mem_Icc.mpr ⟨hpr.two_le, by omega⟩, hpr, hcond.2 p hp⟩
              · by_cases hpr : p.Prime
                · have h1 : n.factorization p < 2 ^ (n.factorization p) := Nat.lt_two_pow_self
                  have h2 : 2 ^ (n.factorization p) ≤ p ^ (n.factorization p) :=
                    Nat.pow_le_pow_left hpr.two_le _
                  have h3 : p ^ (n.factorization p) ≤ n :=
                    Nat.le_of_dvd hcond.1 (Nat.ordProj_dvd n p)
                  omega
                · rw [Nat.factorization_eq_zero_of_not_prime n hpr]; omega
            simp [hnT]
          · have ha0 : a n = 0 := by dsimp only [a, calATerm]; simp [hcond]
            split_ifs <;> simp [ha0]
        · simp only [hlt, ↓reduceIte]
          split_ifs <;> simp [norm_nonneg]
      have hts := hSumm_compl.tsum_le_tsum hle_pt hSumm_tail
      linarith
    have hNbd := hN₀ N hN
    rw [Real.dist_eq, abs_of_nonpos] at hNbd
    · linarith
    · have := hSummNorm.sum_le_tsum (Finset.range (N + 1)) (fun _ _ => norm_nonneg _)
      linarith
  have htend_corr : Filter.Tendsto (fun N => ∏ p ∈ P N, (1 - (z p) ^ (N + 1)))
      Filter.atTop (nhds (1 : ℂ)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hlim : Filter.Tendsto (fun N : ℕ => (2 : ℝ) * (N : ℝ) * ((1 / 16 : ℝ) ^ (N + 1)))
        Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun N : ℕ => (N : ℝ) * ((1 / 16 : ℝ) ^ N)) Filter.atTop (nhds 0) := by
        simpa using tendsto_self_mul_const_pow_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 16)
          (by norm_num : (1 / 16 : ℝ) < 1)
      have h2 := h1.const_mul (2 * (1 / 16 : ℝ))
      simp only [mul_zero] at h2
      refine h2.congr fun N => by rw [pow_succ]; ring
    rw [Metric.tendsto_atTop] at hlim
    obtain ⟨N₁, hN₁⟩ := hlim ε hε
    refine ⟨max N₁ 4, fun N hN => ?_⟩
    have hN4 : 4 ≤ N := (le_max_right _ _).trans hN
    have hN1 : N₁ ≤ N := (le_max_left _ _).trans hN
    rw [dist_eq_norm]
    have hcard : (P N).card ≤ N := by
      have hsub : P N ⊆ Finset.Icc 2 N := Finset.filter_subset _ _
      calc (P N).card ≤ (Finset.Icc 2 N).card := Finset.card_le_card hsub
        _ = N + 1 - 2 := Nat.card_Icc 2 N
        _ ≤ N := by omega
    set r : ℝ := (1 / 16 : ℝ) ^ (N + 1)
    have hr_nn : 0 ≤ r := by positivity
    have hu : ∀ p ∈ P N, ‖(z p) ^ (N + 1)‖ ≤ r := fun p hp => by
      rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hz_small N p hp) (N + 1)
    have h1 := norm_prod_one_sub_sub_one_le (P N) (fun p => (z p) ^ (N + 1)) hr_nn hu
    have hNr_le1 : (N : ℝ) * r ≤ 1 / 2 := by
      dsimp only [r]
      have hpow : (N : ℝ) ≤ (2 : ℝ) ^ N := by exact_mod_cast (Nat.lt_two_pow_self (n := N)).le
      have h16 : ((1 / 16 : ℝ) ^ (N + 1)) = (1 / 16) * ((1 / 2 : ℝ) ^ N) * ((1 / 8 : ℝ) ^ N) := by
        rw [pow_succ, mul_assoc, ← mul_pow]; norm_num; ring
      rw [h16]
      have hprod1 : (N : ℝ) * ((1 / 2 : ℝ) ^ N) ≤ 1 := by
        calc (N : ℝ) * ((1 / 2 : ℝ) ^ N) ≤ (2 : ℝ) ^ N * ((1 / 2 : ℝ) ^ N) :=
              mul_le_mul_of_nonneg_right hpow (by positivity)
          _ = (2 * (1 / 2 : ℝ)) ^ N := (mul_pow _ _ _).symm
          _ = 1 := by norm_num
      have h8 : (1 / 8 : ℝ) ^ N ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      calc (N : ℝ) * ((1 / 16 : ℝ) * (1 / 2 : ℝ) ^ N * (1 / 8 : ℝ) ^ N)
          = (1 / 16 : ℝ) * ((N : ℝ) * (1 / 2 : ℝ) ^ N) * (1 / 8 : ℝ) ^ N := by ring
        _ ≤ (1 / 16 : ℝ) * 1 * 1 := by gcongr
        _ ≤ 1 / 2 := by norm_num
    have hexp_bd : (1 + r) ^ (P N).card - 1 ≤ 2 * (N : ℝ) * r := by
      have hle_exp : (1 + r) ^ (P N).card ≤ Real.exp ((N : ℝ) * r) := by
        calc (1 + r) ^ (P N).card ≤ (1 + r) ^ N := pow_le_pow_right₀ (by linarith) hcard
          _ ≤ (Real.exp r) ^ N := pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp r]) N
          _ = Real.exp ((N : ℝ) * r) := (Real.exp_nat_mul r N).symm
      -- For 0 ≤ y ≤ 1/2, exp(y) - 1 ≤ 2 * y (since exp(-y) ≥ 1 - y ⇒ exp(y) ≤ 1/(1-y) ≤ 1 + 2y)
      set y := (N : ℝ) * r
      have hy_nn : 0 ≤ y := by positivity
      have h1my_pos : 0 < 1 - y := by linarith
      have hexp_neg : 1 - y ≤ Real.exp (-y) := by linarith [Real.add_one_le_exp (-y)]
      have hexp_le : Real.exp y ≤ (1 - y)⁻¹ := by
        rw [le_inv_comm₀ (Real.exp_pos y) h1my_pos, ← Real.exp_neg]; exact hexp_neg
      have hinv_le : (1 - y)⁻¹ ≤ 1 + 2 * y := by
        rw [inv_le_comm₀ h1my_pos (by positivity)]
        have : (1 + 2 * y) * (1 - y) = 1 + y * (1 - 2 * y) := by ring
        have hmul_ge : 1 ≤ (1 + 2 * y) * (1 - y) := by nlinarith
        rw [inv_le_iff_one_le_mul₀' (by positivity : 0 < 1 + 2 * y)]
        linarith
      linarith
    have hbd := hN₁ N hN1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hbd
    linarith
  have htend_euler : Filter.Tendsto (fun N => ∏ p ∈ P N, (1 - z p)⁻¹)
      Filter.atTop (nhds (∑' n, a n)) := by
    have hdiv := htend_trunc.div htend_corr one_ne_zero
    rw [div_one] at hdiv
    refine hdiv.congr' (Filter.eventually_atTop.mpr ⟨0, fun N _ => ?_⟩)
    have hprod_eq : ∏ p ∈ P N, (∑ e ∈ Finset.range (N + 1), (z p) ^ e) =
        (∏ p ∈ P N, (1 - (z p) ^ (N + 1))) * (∏ p ∈ P N, (1 - z p)⁻¹) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have hz_ne : z p ≠ 1 := fun heq => by
        have := hz_small N p hp; rw [heq, norm_one] at this; norm_num at this
      rw [geom_sum_eq hz_ne, div_eq_mul_inv]
      have h1 : (z p) ^ (N + 1) - 1 = -(1 - (z p) ^ (N + 1)) := by ring
      have h2 : z p - 1 = -(1 - z p) := by ring
      rw [h1, h2, inv_neg, mul_neg, neg_mul, neg_neg]
    have hcorr_ne : ∏ p ∈ P N, (1 - (z p) ^ (N + 1)) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun p hp h0 => ?_
      have h1 : (z p) ^ (N + 1) = 1 := sub_eq_zero.mp h0 |>.symm
      have h2 : ‖(z p) ^ (N + 1)‖ = 1 := by rw [h1, norm_one]
      rw [norm_pow] at h2
      have h3 : ‖z p‖ ^ (N + 1) ≤ (1 / 16 : ℝ) ^ (N + 1) :=
        pow_le_pow_left₀ (norm_nonneg _) (hz_small N p hp) _
      have h4 : (1 / 16 : ℝ) ^ (N + 1) < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (Nat.succ_ne_zero N)
      linarith
    dsimp only [Pi.div_apply]
    rw [hprod_eq, mul_div_cancel_left₀ _ hcorr_ne]
  have htend_norm : Filter.Tendsto (fun N => ∏ p ∈ P N, ‖(1 - z p)⁻¹‖)
      Filter.atTop (nhds (calA X f q χ v)) := by
    have h1 := htend_euler.norm
    refine h1.congr fun N => ?_
    rw [norm_prod]
  -- Now bound log (∏_{p ∈ P N} ‖(1 - z p)⁻¹‖) uniformly for all N ≥ X
  set S_X : ℝ := ∑ p ∈ P X, (f p * star (χ p) * Complex.exp (-Complex.I * v * Real.log (p : ℝ))).re / (p : ℝ)
  have hlog_unif : ∀ N : ℕ, X ≤ N →
      |Real.log (∏ p ∈ P N, ‖(1 - z p)⁻¹‖) - S_X| ≤ 9 + 3 * C_mert := by
    intro N hXN
    have hpos_fac : ∀ p ∈ P N, 0 < ‖(1 - z p)⁻¹‖ := fun p hp => by
      have hz := hz_small N p hp
      have h1 : 0 < ‖1 - z p‖ := by
        have := norm_sub_norm_le (1 : ℂ) (z p); rw [norm_one] at this; linarith
      rw [norm_inv]; exact inv_pos.mpr h1
    have hlog_prod : Real.log (∏ p ∈ P N, ‖(1 - z p)⁻¹‖) = ∑ p ∈ P N, Real.log ‖(1 - z p)⁻¹‖ :=
      Real.log_prod fun p hp => (hpos_fac p hp).ne'
    rw [hlog_prod]
    -- Per-prime comparison: |log ‖(1 - z p)⁻¹‖ - (z p).re| ≤ 6 / p^2
    have hper_p : ∀ p ∈ P N, |Real.log ‖(1 - z p)⁻¹‖ - (z p).re| ≤ 6 / ((p : ℝ) ^ 2) := by
      intro p hp
      have hz := hz_small N p hp
      have hpr := (hP_spec N p hp).1
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
      have hnorm_sq : ‖1 - z p‖ ^ 2 = 1 - (2 * (z p).re - ‖z p‖ ^ 2) := by
        rw [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_one, Complex.normSq_eq_norm_sq]
        simp only [one_mul, Complex.conj_re]; ring
      set w : ℝ := 2 * (z p).re - ‖z p‖ ^ 2
      have h1mw_pos : 0 < 1 - w := by
        have hre_abs : |(z p).re| ≤ ‖z p‖ := Complex.abs_re_le_norm (z p)
        have hre_le : (z p).re ≤ 1 / 16 := (le_abs_self _).trans (hre_abs.trans hz)
        nlinarith [norm_nonneg (z p)]
      have hw_abs : |w| ≤ 1 / 2 := by
        have hre_abs : |(z p).re| ≤ 1 / 16 := (Complex.abs_re_le_norm (z p)).trans hz
        have hsq_le : ‖z p‖ ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hz 2
        dsimp only [w]
        calc |2 * (z p).re - ‖z p‖ ^ 2| ≤ |2 * (z p).re| + |‖z p‖ ^ 2| := abs_sub _ _
          _ = 2 * |(z p).re| + ‖z p‖ ^ 2 := by
              rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg (sq_nonneg ‖z p‖)]
          _ ≤ 1 / 2 := by linarith
      have hlog_eq : Real.log ‖(1 - z p)⁻¹‖ = -(1 / 2 : ℝ) * Real.log (1 - w) := by
        rw [norm_inv, Real.log_inv]
        have hsq_log : Real.log (‖1 - z p‖ ^ 2) = 2 * Real.log ‖1 - z p‖ := by
          rw [Real.log_pow]; norm_num
        rw [hnorm_sq] at hsq_log
        linarith
      obtain ⟨hlo, hhi⟩ := neg_log_one_sub_bounds hw_abs
      have hw_sq : w ^ 2 ≤ 6 * ‖z p‖ ^ 2 := by
        have hre_abs : |(z p).re| ≤ ‖z p‖ := Complex.abs_re_le_norm (z p)
        have hre_sq : (z p).re ^ 2 ≤ ‖z p‖ ^ 2 := by
          rw [← sq_abs (z p).re]; exact pow_le_pow_left₀ (abs_nonneg _) hre_abs 2
        dsimp only [w]
        have h1 : ‖z p‖ ^ 4 ≤ ‖z p‖ ^ 2 := by
          have : ‖z p‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (z p)]
          nlinarith [sq_nonneg (‖z p‖)]
        have h2 : |4 * (z p).re * ‖z p‖ ^ 2| ≤ ‖z p‖ ^ 2 := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_nonneg (sq_nonneg ‖z p‖)]
          nlinarith [norm_nonneg (z p)]
        have h3 : -(4 * (z p).re * ‖z p‖ ^ 2) ≤ ‖z p‖ ^ 2 := (neg_le_abs _).trans h2
        have h4 : (2 * (z p).re - ‖z p‖ ^ 2) ^ 2 =
            4 * (z p).re ^ 2 - 4 * (z p).re * ‖z p‖ ^ 2 + ‖z p‖ ^ 4 := by ring
        linarith
      have hz_sq_p : ‖z p‖ ^ 2 ≤ 1 / ((p : ℝ) ^ 2) := by
        have h1 : ‖z p‖ ≤ 1 / (p : ℝ) := by
          calc ‖z p‖ ≤ (p : ℝ) ^ (-σ) := norm_calAZ_le X hf q χ v hpr
            _ ≤ (p : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hpr.one_lt.le) (by linarith)
            _ = 1 / (p : ℝ) := by rw [Real.rpow_neg_one, one_div]
        calc ‖z p‖ ^ 2 ≤ (1 / (p : ℝ)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
          _ = 1 / ((p : ℝ) ^ 2) := by ring
      rw [hlog_eq]
      have hhalf_rew : -(1 / 2 : ℝ) * Real.log (1 - w) = (1 / 2 : ℝ) * (-Real.log (1 - w)) := by ring
      rw [hhalf_rew]
      have h6rew : 6 * (1 / (p : ℝ) ^ 2) = 6 / (p : ℝ) ^ 2 := by ring
      have hdiff_lo : -(6 / (p : ℝ) ^ 2) ≤ (1 / 2 : ℝ) * (-Real.log (1 - w)) - (z p).re := by
        have : (1 / 2 : ℝ) * w - (z p).re = -(1 / 2 : ℝ) * ‖z p‖ ^ 2 := by dsimp only [w]; ring
        have hnn : 0 ≤ ‖z p‖ ^ 2 := sq_nonneg _
        linarith
      have hdiff_hi : (1 / 2 : ℝ) * (-Real.log (1 - w)) - (z p).re ≤ 6 / (p : ℝ) ^ 2 := by
        have : (1 / 2 : ℝ) * (w + 2 * w ^ 2) - (z p).re = w ^ 2 - (1 / 2 : ℝ) * ‖z p‖ ^ 2 := by
          dsimp only [w]; ring
        have hnn : 0 ≤ ‖z p‖ ^ 2 := sq_nonneg _
        linarith
      exact abs_le.mpr ⟨hdiff_lo, hdiff_hi⟩
    -- Sum of 6 / p^2 ≤ 6
    have hsum_sq : ∑ p ∈ P N, 6 / ((p : ℝ) ^ 2) ≤ 6 := by
      have hsub : P N ⊆ Finset.Icc 2 (max N 2) := fun p hp => by
        have hI := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
        exact Finset.mem_Icc.mpr ⟨hI.1, hI.2.trans (le_max_left N 2)⟩
      have htele : ∀ M : ℕ, 2 ≤ M → ∑ n ∈ Finset.Icc 2 M, (1 : ℝ) / ((n : ℝ) ^ 2) ≤ 1 := by
        intro M hM
        have hle : ∀ n ∈ Finset.Icc 2 M, (1 : ℝ) / ((n : ℝ) ^ 2) ≤
            (1 : ℝ) / ((n - 1 : ℕ) : ℝ) - (1 : ℝ) / (n : ℝ) := by
          intro n hn
          have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
          have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
          have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
          have hsub_eq : (1 : ℝ) / ((n - 1 : ℕ) : ℝ) - (1 : ℝ) / (n : ℝ) =
              1 / (((n - 1 : ℕ) : ℝ) * (n : ℝ)) := by
            have hcast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ n)
            field_simp [hn_pos.ne', hn1_pos.ne']; linarith
          rw [hsub_eq, sq]
          exact one_div_le_one_div_of_le (mul_pos hn1_pos hn_pos)
            (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le n 1) hn_pos.le)
        have hsum_t : ∀ k : ℕ, ∑ n ∈ Finset.Icc 2 (2 + k),
            ((1 : ℝ) / ((n - 1 : ℕ) : ℝ) - (1 : ℝ) / (n : ℝ)) = 1 - 1 / ((2 + k : ℕ) : ℝ) := by
          intro k
          induction k with
          | zero => norm_num
          | succ k ih =>
            have hIcc : Finset.Icc 2 (2 + (k + 1)) = insert (2 + (k + 1)) (Finset.Icc 2 (2 + k)) := by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            have hnot : 2 + (k + 1) ∉ Finset.Icc 2 (2 + k) := by simp
            rw [hIcc, Finset.sum_insert hnot, ih]
            have hsub : 2 + (k + 1) - 1 = 2 + k := by omega
            rw [hsub]; ring
        have hMeq : M = 2 + (M - 2) := by omega
        calc ∑ n ∈ Finset.Icc 2 M, (1 : ℝ) / ((n : ℝ) ^ 2)
            ≤ ∑ n ∈ Finset.Icc 2 M, ((1 : ℝ) / ((n - 1 : ℕ) : ℝ) - (1 : ℝ) / (n : ℝ)) :=
              Finset.sum_le_sum hle
          _ = 1 - 1 / (M : ℝ) := by
              conv_lhs => rw [hMeq]
              rw [hsum_t (M - 2), ← hMeq]
          _ ≤ 1 := by
              have hnn : 0 ≤ (1 : ℝ) / (M : ℝ) := by positivity
              linarith
      calc ∑ p ∈ P N, 6 / ((p : ℝ) ^ 2)
          = 6 * ∑ p ∈ P N, (1 : ℝ) / ((p : ℝ) ^ 2) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ 6 * ∑ n ∈ Finset.Icc 2 (max N 2), (1 : ℝ) / ((n : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity) (by norm_num)
        _ ≤ 6 * 1 := mul_le_mul_of_nonneg_left (htele (max N 2) (le_max_right N 2)) (by norm_num)
        _ = 6 := by ring
    -- Compare ∑_{p ∈ P N} (z p).re with S_X
    have hP_split : P N = P X ∪ (Finset.Ioc X N).filter (fun p : ℕ => p.Prime ∧ 4 * calY X < (p : ℝ)) := by
      ext p; simp only [P, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
      constructor
      · rintro ⟨⟨h2, hN⟩, hrest⟩
        by_cases hle : p ≤ X
        · exact Or.inl ⟨⟨h2, hle⟩, hrest⟩
        · exact Or.inr ⟨⟨by omega, hN⟩, hrest⟩
      · rintro (⟨⟨h2, hle⟩, hrest⟩ | ⟨⟨hgt, hN⟩, hrest⟩)
        · exact ⟨⟨h2, hle.trans hXN⟩, hrest⟩
        · exact ⟨⟨by omega, hN⟩, hrest⟩
    have hP_disj : Disjoint (P X) ((Finset.Ioc X N).filter (fun p : ℕ => p.Prime ∧ 4 * calY X < (p : ℝ))) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp1).1).2
      have h2 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp2).1).1
      omega
    have htail_re : |∑ p ∈ (Finset.Ioc X N).filter (fun p : ℕ => p.Prime ∧ 4 * calY X < (p : ℝ)), (z p).re| ≤
        1 + 2 * C_mert := by
      calc |∑ p ∈ (Finset.Ioc X N).filter (fun p : ℕ => p.Prime ∧ 4 * calY X < (p : ℝ)), (z p).re|
          ≤ ∑ p ∈ (Finset.Ioc X N).filter (fun p : ℕ => p.Prime ∧ 4 * calY X < (p : ℝ)), |(z p).re| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ p ∈ (Finset.Ioc X N).filter (fun p : ℕ => p.Prime ∧ 4 * calY X < (p : ℝ)), (p : ℝ) ^ (-σ) :=
            Finset.sum_le_sum fun p hp =>
              (Complex.abs_re_le_norm (z p)).trans (norm_calAZ_le X hf q χ v (Finset.mem_filter.mp hp).2.1)
        _ ≤ ∑ p ∈ (Finset.Ioc X N).filter Nat.Prime, (p : ℝ) ^ (-σ) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) (fun _ _ _ => by positivity)
            rcases Finset.mem_filter.mp hp with ⟨hI, hpr, _⟩
            exact Finset.mem_filter.mpr ⟨hI, hpr⟩
        _ ≤ 1 + 2 * C_mert := sum_inv_prime_rpow_tail_le hCm hMert1 (by omega) hXN
    have htrunc_re : |(∑ p ∈ P X, (z p).re) - S_X| ≤ 1 + C_mert := by
      dsimp only [S_X]
      rw [← Finset.sum_sub_distrib]
      have hper : ∀ p ∈ P X,
          |(z p).re - (f p * star (χ p) * Complex.exp (-Complex.I * v * Real.log (p : ℝ))).re / (p : ℝ)| ≤
            (Real.log (p : ℝ) / (p : ℝ)) / Real.log (X : ℝ) := by
        intro p hp
        have hpr := (hP_spec X p hp).1
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
        have hz_rew : z p = ((p : ℝ) ^ (-σ) : ℝ) *
            (f p * star (χ p) * Complex.exp (-Complex.I * v * Real.log (p : ℝ))) := by
          dsimp only [z, calAZ]
          have hexp : Complex.exp ((-1 - 1 / (Real.log (X : ℝ) : ℂ) - Complex.I * v) * Real.log (p : ℝ)) =
              ((p : ℝ) ^ (-σ) : ℝ) * Complex.exp (-Complex.I * v * Real.log (p : ℝ)) := by
            rw [Real.rpow_def_of_pos hp_pos, Complex.ofReal_exp, ← Complex.exp_add]
            congr 1; dsimp only [σ]; push_cast; ring
          rw [hexp]; ring
        rw [hz_rew, Complex.re_ofReal_mul, div_eq_inv_mul, ← sub_mul, abs_mul]
        have hu_le : |(f p * star (χ p) * Complex.exp (-Complex.I * v * Real.log (p : ℝ))).re| ≤ 1 := by
          refine (Complex.abs_re_le_norm _).trans ?_
          rw [norm_mul, norm_mul, norm_star]
          have hexp : ‖Complex.exp (-Complex.I * (v : ℂ) * Real.log (p : ℝ))‖ = 1 := by
            have hrew : -Complex.I * (v : ℂ) * Real.log (p : ℝ) =
                ((-(v * Real.log (p : ℝ)) : ℝ) : ℂ) * Complex.I := by push_cast; ring
            rw [hrew, Complex.norm_exp_ofReal_mul_I]
          rw [hexp, mul_one]
          exact (mul_le_mul (hf.1 p hpr.pos) (norm_dirichletChar_le_one χ p) (norm_nonneg _)
            zero_le_one).trans (by norm_num)
        have hpow_diff : |(p : ℝ) ^ (-σ) - (p : ℝ)⁻¹| ≤ (Real.log (p : ℝ) / (p : ℝ)) / Real.log (X : ℝ) := by
          have hle : (p : ℝ) ^ (-σ) ≤ (p : ℝ)⁻¹ := by
            rw [← Real.rpow_neg_one]
            exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hpr.one_lt.le) (by linarith)
          rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
          have hfact : (p : ℝ)⁻¹ - (p : ℝ) ^ (-σ) =
              (p : ℝ)⁻¹ * (1 - Real.exp (-(Real.log (p : ℝ) / Real.log (X : ℝ)))) := by
            rw [Real.rpow_def_of_pos hp_pos, ← Real.rpow_neg_one, Real.rpow_def_of_pos hp_pos,
              mul_sub, mul_one, ← Real.exp_add]
            congr 2; dsimp only [σ]; ring
          rw [hfact]
          have h1me : 1 - Real.exp (-(Real.log (p : ℝ) / Real.log (X : ℝ))) ≤
              Real.log (p : ℝ) / Real.log (X : ℝ) := by
            linarith [Real.add_one_le_exp (-(Real.log (p : ℝ) / Real.log (X : ℝ)))]
          calc (p : ℝ)⁻¹ * (1 - Real.exp (-(Real.log (p : ℝ) / Real.log (X : ℝ))))
              ≤ (p : ℝ)⁻¹ * (Real.log (p : ℝ) / Real.log (X : ℝ)) :=
                mul_le_mul_of_nonneg_left h1me (inv_nonneg.mpr hp_pos.le)
            _ = (Real.log (p : ℝ) / (p : ℝ)) / Real.log (X : ℝ) := by ring
        calc |(p : ℝ) ^ (-σ) - (p : ℝ)⁻¹| *
              |(f p * star (χ p) * Complex.exp (-Complex.I * v * Real.log (p : ℝ))).re|
            ≤ ((Real.log (p : ℝ) / (p : ℝ)) / Real.log (X : ℝ)) * 1 :=
              mul_le_mul hpow_diff hu_le (abs_nonneg _) (by positivity)
          _ = (Real.log (p : ℝ) / (p : ℝ)) / Real.log (X : ℝ) := mul_one _
      calc |∑ p ∈ P X, ((z p).re - (f p * star (χ p) * Complex.exp (-Complex.I * v * Real.log (p : ℝ))).re / (p : ℝ))|
          ≤ ∑ p ∈ P X, |(z p).re - (f p * star (χ p) * Complex.exp (-Complex.I * v * Real.log (p : ℝ))).re / (p : ℝ)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ p ∈ P X, (Real.log (p : ℝ) / (p : ℝ)) / Real.log (X : ℝ) := Finset.sum_le_sum hper
        _ = (∑ p ∈ P X, Real.log (p : ℝ) / (p : ℝ)) / Real.log (X : ℝ) := (Finset.sum_div _ _ _).symm
        _ ≤ (∑ p ∈ (Finset.Icc 2 X).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)) / Real.log (X : ℝ) := by
            refine div_le_div_of_nonneg_right ?_ hlogX_pos.le
            refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun p hp _ => ?_
            · rcases Finset.mem_filter.mp hp with ⟨hI, hpr, _⟩
              exact Finset.mem_filter.mpr ⟨hI, hpr⟩
            · have hpr := (Finset.mem_filter.mp hp).2
              exact div_nonneg (Real.log_nonneg (by exact_mod_cast hpr.one_lt.le)) (by positivity)
        _ ≤ (Real.log (X : ℝ) + C_mert) / Real.log (X : ℝ) := by
            have hm := hMert1 X (by omega)
            have hle : ∑ p ∈ (Finset.Icc 2 X).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) ≤
                Real.log (X : ℝ) + C_mert := by linarith [(le_abs_self _).trans hm]
            exact div_le_div_of_nonneg_right hle hlogX_pos.le
        _ = 1 + C_mert / Real.log (X : ℝ) := by field_simp [hlogX_pos.ne']
        _ ≤ 1 + C_mert := by
            have : C_mert / Real.log (X : ℝ) ≤ C_mert := div_le_self hCm.le hlogX_gt1.le
            linarith
    have hlog_sum : |(∑ p ∈ P N, Real.log ‖(1 - z p)⁻¹‖) - ∑ p ∈ P N, (z p).re| ≤ 6 := by
      rw [← Finset.sum_sub_distrib]
      exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hper_p).trans hsum_sq)
    have hsplit_re : ∑ p ∈ P N, (z p).re =
        (∑ p ∈ P X, (z p).re) +
          ∑ p ∈ (Finset.Ioc X N).filter (fun p : ℕ => p.Prime ∧ 4 * calY X < (p : ℝ)), (z p).re := by
      rw [hP_split, Finset.sum_union hP_disj]
    have htri : |(∑ p ∈ P N, Real.log ‖(1 - z p)⁻¹‖) - S_X| ≤
        |(∑ p ∈ P N, Real.log ‖(1 - z p)⁻¹‖) - ∑ p ∈ P N, (z p).re| +
        |(∑ p ∈ P X, (z p).re) - S_X| +
        |∑ p ∈ (Finset.Ioc X N).filter (fun p : ℕ => p.Prime ∧ 4 * calY X < (p : ℝ)), (z p).re| := by
      have hrew : (∑ p ∈ P N, Real.log ‖(1 - z p)⁻¹‖) - S_X =
          ((∑ p ∈ P N, Real.log ‖(1 - z p)⁻¹‖) - ∑ p ∈ P N, (z p).re) +
          ((∑ p ∈ P X, (z p).re) - S_X) +
          (∑ p ∈ (Finset.Ioc X N).filter (fun p : ℕ => p.Prime ∧ 4 * calY X < (p : ℝ)), (z p).re) := by
        rw [hsplit_re]; ring
      rw [hrew]
      have ha1 := abs_add_le
        (((∑ p ∈ P N, Real.log ‖(1 - z p)⁻¹‖) - ∑ p ∈ P N, (z p).re) + ((∑ p ∈ P X, (z p).re) - S_X))
        (∑ p ∈ (Finset.Ioc X N).filter (fun p : ℕ => p.Prime ∧ 4 * calY X < (p : ℝ)), (z p).re)
      have ha2 := abs_add_le
        ((∑ p ∈ P N, Real.log ‖(1 - z p)⁻¹‖) - ∑ p ∈ P N, (z p).re) ((∑ p ∈ P X, (z p).re) - S_X)
      linarith
    linarith
  -- Pass exp bounds to the limit N → ∞
  have hlo_ev : ∀ᶠ N in Filter.atTop, Real.exp (S_X - (9 + 3 * C_mert)) ≤ ∏ p ∈ P N, ‖(1 - z p)⁻¹‖ := by
    refine Filter.eventually_atTop.mpr ⟨X, fun N hXN => ?_⟩
    have hpos : 0 < ∏ p ∈ P N, ‖(1 - z p)⁻¹‖ := Finset.prod_pos fun p hp => by
      have hz := hz_small N p hp
      have h1 : 0 < ‖1 - z p‖ := by have := norm_sub_norm_le (1 : ℂ) (z p); rw [norm_one] at this; linarith
      rw [norm_inv]; exact inv_pos.mpr h1
    have hbd := abs_le.mp (hlog_unif N hXN)
    rw [← Real.exp_log hpos]
    exact Real.exp_le_exp.mpr (by linarith)
  have hhi_ev : ∀ᶠ N in Filter.atTop, ∏ p ∈ P N, ‖(1 - z p)⁻¹‖ ≤ Real.exp (S_X + (9 + 3 * C_mert)) := by
    refine Filter.eventually_atTop.mpr ⟨X, fun N hXN => ?_⟩
    have hpos : 0 < ∏ p ∈ P N, ‖(1 - z p)⁻¹‖ := Finset.prod_pos fun p hp => by
      have hz := hz_small N p hp
      have h1 : 0 < ‖1 - z p‖ := by have := norm_sub_norm_le (1 : ℂ) (z p); rw [norm_one] at this; linarith
      rw [norm_inv]; exact inv_pos.mpr h1
    have hbd := abs_le.mp (hlog_unif N hXN)
    rw [← Real.exp_log hpos]
    exact Real.exp_le_exp.mpr (by linarith)
  have hcalA_lo : Real.exp (S_X - (9 + 3 * C_mert)) ≤ calA X f q χ v := ge_of_tendsto htend_norm hlo_ev
  have hcalA_hi : calA X f q χ v ≤ Real.exp (S_X + (9 + 3 * C_mert)) := le_of_tendsto htend_norm hhi_ev
  have hcalA_pos : 0 < calA X f q χ v := lt_of_lt_of_le (Real.exp_pos _) hcalA_lo
  refine ⟨hcalA_pos, abs_le.mpr ⟨?_, ?_⟩⟩
  · have h1 := Real.log_le_log (Real.exp_pos _) hcalA_lo
    rw [Real.log_exp] at h1; linarith
  · have h1 := Real.log_le_log hcalA_pos hcalA_hi
    rw [Real.log_exp] at h1; linarith

end

end Conjectures.Goldbach.Ogp07.L4
