import Conjectures.Goldbach.BlomerPascadi2026BilinearKloostermanExceptional.AnchoredQuarticDivisors
import Conjectures.Goldbach.BlomerPascadi2026BilinearKloostermanExceptional.MinorDivisorBounds
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Conjectures.Goldbach.BlomerPascadi2026BilinearKloostermanExceptional.AnchoredQuarticTuples
import Conjectures.Goldbach.BlomerPascadi2026BilinearKloostermanExceptional.GcdProgressionRows

section

open scoped BigOperators

namespace BlomerPascadiResearch

private theorem squarefree_divisor_count (q : ℕ) (hq : Squarefree q) :
    q.divisors.card = 2 ^ q.primeFactors.card := by
  rw [Nat.card_divisors hq.ne_zero]
  calc
    _ = ∏ _p ∈ q.primeFactors, 2 := by
      apply Finset.prod_congr rfl
      intro p hp
      rw [Nat.factorization_eq_one_of_squarefree hq (Nat.prime_of_mem_primeFactors hp)
        (Nat.dvd_of_mem_primeFactors hp)]
    _ = _ := Finset.prod_const _

/-- Complete correlations over arbitrary odd squarefree moduli, with a uniform
epsilon-loss and the exact exceptional factor from the paired primes. -/
theorem squarefree_jacobi_uniform {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ), Squarefree q → (¬ 2 ∣ q) → ∀ (h : Fin 4 → ℤ),
      |(jacobiCorrelation q h : ℝ)| ≤ C * (q : ℝ) ^ (1 + ε) * pairedFactor q h := by
  obtain ⟨C, hC, hτ⟩ :=
    Conjectures.Goldbach.LinnikK3EhOnly.BundledOutside.LinnikK3Outside.MinorDivisorBounds.divisor_card_pow_le_rpow
      (m := 4) (by decide) hε
  refine ⟨C, hC, fun q hq ho h => ?_⟩
  have hpos : 0 < q := Nat.pos_of_ne_zero hq.ne_zero
  have hdiv : (q.divisors.card : ℝ) = (2 : ℝ) ^ q.primeFactors.card := by
    exact_mod_cast squarefree_divisor_count q hq
  have hk : (10 : ℝ) ^ q.primeFactors.card ≤ (q.divisors.card : ℝ) ^ 4 := by
    rw [hdiv, ← pow_mul, Nat.mul_comm, pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num : (10 : ℝ) ≤ 2 ^ 4) _
  have hset := squarefree_jacobi_correlation_bound q hq ho h
  have hb : |(jacobiCorrelation q h : ℝ)| ≤
      (10 : ℝ) ^ q.primeFactors.card * q * pairedFactor q h := by exact_mod_cast hset
  have hq0 : 0 < (q : ℝ) := by exact_mod_cast hpos
  refine hb.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
  calc
    (10 : ℝ) ^ q.primeFactors.card * q ≤ (C * (q : ℝ) ^ ε) * q :=
      mul_le_mul_of_nonneg_right (hk.trans (hτ q hpos)) hq0.le
    _ = _ := by rw [Real.rpow_add hq0, Real.rpow_one]; ring

end BlomerPascadiResearch

end

section

open scoped BigOperators ComplexConjugate

namespace BlomerPascadiResearch

private theorem mixed_moment_bound {X A : Type*} [Fintype X] [Fintype A]
    (K : X → A → ℤ) (v : Fin 4 → A → ℂ) (hv : ∀ i a, ‖v i a‖ ≤ 1) :
    ‖∑ x : X, ∏ i, ∑ a, v i a * (K x a : ℂ)‖ ≤
      ∑ h : Fin 4 → A, |((∑ x : X, ∏ i, K x (h i) : ℤ) : ℝ)| := by
  classical
  let W (h : Fin 4 → A) := ∏ i, v i (h i)
  have hW (h : Fin 4 → A) : ‖W h‖ ≤ 1 :=
    (Finset.norm_prod_le _ _).trans (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
      (fun i _ => hv i _))
  have expand (x : X) : (∏ i, ∑ a, v i a * (K x a : ℂ)) =
      ∑ h : Fin 4 → A, W h * ∏ i, (K x (h i) : ℂ) := by
    rw [Fintype.prod_sum]
    simp only [W, Finset.prod_mul_distrib]
  have complete (h : Fin 4 → A) : (∑ x : X, ∏ i, (K x (h i) : ℂ)) =
      ((∑ x : X, ∏ i, K x (h i) : ℤ) : ℂ) := by push_cast; rfl
  simp_rw [expand]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, complete]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun h _ => ?_)
  rw [norm_mul, Complex.norm_intCast]
  exact mul_le_of_le_one_left (abs_nonneg _) (hW h)

theorem integral_fourth_moment_bound {X A : Type*} [Fintype X] [Fintype A]
    (K : X → A → ℤ) (w : A → ℂ) (hw : ∀ a, ‖w a‖ ≤ 1) :
    (∑ x : X, ‖∑ a, w a * (K x a : ℂ)‖ ^ 4) ≤
      ∑ h : Fin 4 → A, |((∑ x : X, ∏ i, K x (h i) : ℤ) : ℝ)| := by
  classical
  let u (x : X) := ∑ a, w a * (K x a : ℂ)
  let v : Fin 4 → A → ℂ := ![w, w, fun a => conj (w a), fun a => conj (w a)]
  have hv (i : Fin 4) (a : A) : ‖v i a‖ ≤ 1 := by
    fin_cases i <;> simpa [v] using hw a
  have hconj (x : X) : (∑ a, conj (w a) * (K x a : ℂ)) = conj (u x) := by
    simp only [u, map_sum, map_mul, map_intCast]
  have hprod (x : X) : (∏ i, ∑ a, v i a * (K x a : ℂ)) =
      ((‖u x‖ ^ 4 : ℝ) : ℂ) := by
    rw [Fin.prod_univ_four]
    change u x * u x * (∑ a, conj (w a) * (K x a : ℂ)) *
      (∑ a, conj (w a) * (K x a : ℂ)) = _
    rw [hconj]
    calc
      _ = (u x * conj (u x)) ^ 2 := by ring
      _ = _ := by rw [Complex.mul_conj']; push_cast; ring
  have hbase := mixed_moment_bound K v hv
  simp_rw [hprod] at hbase
  have hn : 0 ≤ ∑ x : X, ‖u x‖ ^ 4 := Finset.sum_nonneg fun _ _ => by positivity
  simpa only [← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hn]
    using hbase

end BlomerPascadiResearch

end

section

open scoped BigOperators

namespace BlomerPascadiResearch

noncomputable def progressionMoment (q d L : ℕ) [NeZero q] (a : ℤ) (w : Fin L → ℂ) : ℝ :=
  ∑ z : ZMod q × ZMod q, ‖∑ j : Fin L, w j *
    (residueJacobi q ((z.1 * ((a + d * (j.val : ℤ) : ℤ) : ZMod q) + z.2) ^ 2 - 4) : ℂ)‖ ^ 4

/-- Fourth moment on one arithmetic progression, for each odd squarefree modulus and
each step coprime to that modulus. The constant is uniform in the progression and weights. -/
theorem squarefree_progression_fourth_moment {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q], Squarefree q → (¬ 2 ∣ q) →
      ∀ (d L : ℕ), d.Coprime q → ∀ (a : ℤ) (w : Fin L → ℂ), (∀ j, ‖w j‖ ≤ 1) →
        progressionMoment q d L a w ≤ C * (q : ℝ) ^ (1 + ε) *
          (q * (L : ℝ) ^ 2 + (L : ℝ) ^ 4) := by
  let η := ε / 2
  have hη : 0 < η := half_pos hε
  obtain ⟨E, hE, hcor⟩ := squarefree_jacobi_uniform hη
  obtain ⟨D, hD, hτ⟩ :=
    Conjectures.Goldbach.LinnikK3EhOnly.BundledOutside.LinnikK3Outside.MinorDivisorBounds.divisor_card_pow_le_rpow
      (m := 3) (by decide) hη
  refine ⟨E * (3 + 32 * D), by positivity, ?_⟩
  intro q _ hq ho d L hcop a w hw
  have hpos : 0 < q := Nat.pos_of_ne_zero hq.ne_zero
  have hqpos : 0 < (q : ℝ) := by exact_mod_cast hpos
  let b (j : Fin L) := a + d * (j.val : ℤ)
  let K (z : ZMod q × ZMod q) (j : Fin L) := residueJacobi q ((z.1 * (b j : ZMod q) + z.2) ^ 2 - 4)
  have hrow := pairedFactor_tuple_sum q hpos b (2 * (q.divisors.card * L))
    (fun i => progression_gcd_row q L d hpos hcop a i)
  rw [Fintype.card_fin] at hrow
  have hsum : (∑ h : Fin 4 → Fin L, (pairedFactor q (b ∘ h) : ℝ)) ≤
      3 * (L : ℝ) ^ 2 * q + 4 * L * (2 * (q.divisors.card : ℝ) * L) ^ 3 := by
    simpa only [Nat.cast_sum, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc]
      using (Nat.cast_le (α := ℝ)).mpr hrow
  have hexp : progressionMoment q d L a w ≤
      ∑ h : Fin 4 → Fin L, |(jacobiCorrelation q (b ∘ h) : ℝ)| := by
    simpa only [jacobiCorrelation_eq_sum, jacobiRow, Function.comp_apply, progressionMoment, K, b]
      using integral_fourth_moment_bound K w hw
  let Y : ℝ := E * (q : ℝ) ^ (1 + η)
  have hY : 0 ≤ Y := mul_nonneg hE.le (Real.rpow_nonneg hqpos.le _)
  have ht := hτ q hpos
  have honeq : 1 ≤ (q : ℝ) := by exact_mod_cast hpos
  have hone : 1 ≤ (q : ℝ) ^ η := Real.one_le_rpow honeq hη.le
  have hcoarse : 3 * (L : ℝ) ^ 2 * q + 4 * L * (2 * (q.divisors.card : ℝ) * L) ^ 3 ≤
      ((3 + 32 * D) * (q : ℝ) ^ η) * (q * (L : ℝ) ^ 2 + (L : ℝ) ^ 4) := by
    have t₁ := mul_le_mul_of_nonneg_right hone (show 0 ≤ 3 * (L : ℝ) ^ 2 * q by positivity)
    have t₂ := mul_le_mul_of_nonneg_right ht (show 0 ≤ 32 * (L : ℝ) ^ 4 by positivity)
    nlinarith [mul_nonneg (mul_nonneg (show 0 ≤ 32 * D by positivity)
      (Real.rpow_nonneg hqpos.le η)) (show 0 ≤ (q : ℝ) * (L : ℝ) ^ 2 by positivity),
      mul_nonneg (show 0 ≤ 3 * (q : ℝ) ^ η by positivity) (show 0 ≤ (L : ℝ) ^ 4 by positivity)]
  calc
    _ ≤ ∑ h : Fin 4 → Fin L, Y * pairedFactor q (b ∘ h) :=
      hexp.trans (Finset.sum_le_sum fun h _ => hcor q hq ho (b ∘ h))
    _ = Y * ∑ h : Fin 4 → Fin L, (pairedFactor q (b ∘ h) : ℝ) := (Finset.mul_sum ..).symm
    _ ≤ Y * (((3 + 32 * D) * (q : ℝ) ^ η) * (q * (L : ℝ) ^ 2 + (L : ℝ) ^ 4)) :=
      mul_le_mul_of_nonneg_left (hsum.trans hcoarse) hY
    _ = _ := by
      have he : 1 + ε = (1 + η) + η := by dsimp [η]; ring
      rw [he, Real.rpow_add hqpos]
      dsimp [Y]
      ring

end BlomerPascadiResearch

end
